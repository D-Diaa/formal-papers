module

public import PaperLib.Combinatorics.SimpleGraph.OuterString.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber
public import PaperLib.Geometry.Euclidean.OrderType.Defs

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Straight-Line Graph Drawings and Planar Orientation Crossing Criteria

Specializes topological graph drawings in `ℂ` to straight-line drawings in
`EuclideanSpace ℝ (Fin 2)`, relates straight-line drawings of complete graphs to affine general
position, constructs simple straight-line drawings for every finite simple graph, and characterizes
proper open-segment crossings via 2D orientation determinants
(`PaperLib.EuclideanSpace.orientationDet`) under standard Lean axioms.

## Main declarations

- Straight-line and simple straight-line drawings:
  `SimpleGraph.IsStraightLineDrawing`, `SimpleGraph.isStraightLineDrawing_def`,
  `SimpleGraph.isStraightLineDrawing_iff`, `SimpleGraph.IsStraightLineDrawing.injective`,
  `SimpleGraph.IsStraightLineDrawing.vertex_notMem_openSegment`,
  `SimpleGraph.IsStraightLineDrawing.mono`, `SimpleGraph.IsStraightLineDrawing.comap`,
  `SimpleGraph.IsStraightLineDrawing.induce`, `SimpleGraph.IsStraightLineDrawing.isGoodDrawing`,
  `SimpleGraph.isStraightLineDrawing_completeGraph_iff_inGeneralPosition`,
  `SimpleGraph.IsSimpleStraightLineDrawing`, `SimpleGraph.isSimpleStraightLineDrawing_def`,
  `SimpleGraph.isSimpleStraightLineDrawing_iff`,
  `SimpleGraph.IsSimpleStraightLineDrawing.isStraightLineDrawing`,
  `SimpleGraph.IsSimpleStraightLineDrawing.mono`,
  `SimpleGraph.IsSimpleStraightLineDrawing.comap`,
  `SimpleGraph.IsSimpleStraightLineDrawing.induce`,
  `SimpleGraph.IsSimpleStraightLineDrawing.isSimpleDrawing`,
  `SimpleGraph.exists_isSimpleStraightLineDrawing_near`,
  `SimpleGraph.exists_isSimpleStraightLineDrawing`.
- Proper open-segment crossings and 2D orientation determinants:
  `SimpleGraph.SegmentsCrossProperly`, `SimpleGraph.segmentsCrossProperly_def`,
  `SimpleGraph.segmentsCrossProperly_iff`, `SimpleGraph.SegmentsCrossProperly.symm`,
  `SimpleGraph.SegmentsCrossProperly.swap_left`,
  `SimpleGraph.SegmentsCrossProperly.swap_right`,
  `SimpleGraph.openSegment_inter_nonempty_iff_segmentsCrossProperly`.
-/

public section

namespace SimpleGraph

open Complex Function Set Topology
open PaperLib.SimpleGraph (euclidToComplex)
open scoped unitInterval

/-! ### 1. Straight-Line Drawings and General Position -/

section StraightLineDrawings

variable {V W : Type*}

/-- A **straight-line drawing** of a simple graph `G` in `EuclideanSpace ℝ (Fin 2)` is an
injective vertex placement `ν : V → EuclideanSpace ℝ (Fin 2)` such that no placed vertex lies in
the open segment `openSegment ℝ (ν u) (ν v)` of any edge `{u, v}` of `G`. -/
@[expose] def IsStraightLineDrawing (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Injective ν ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, ν w ∉ openSegment ℝ (ν u) (ν v)

/-- Definitional expansion of `SimpleGraph.IsStraightLineDrawing`. -/
theorem isStraightLineDrawing_def (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) :
    G.IsStraightLineDrawing ν =
      (Injective ν ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, ν w ∉ openSegment ℝ (ν u) (ν v)) :=
  rfl

/-- Characterization of `SimpleGraph.IsStraightLineDrawing`. -/
@[simp, grind =]
theorem isStraightLineDrawing_iff {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)} :
    G.IsStraightLineDrawing ν ↔
      Injective ν ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, ν w ∉ openSegment ℝ (ν u) (ν v) :=
  Iff.rfl

/-- Vertex placement injectivity in a straight-line drawing. -/
theorem IsStraightLineDrawing.injective {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsStraightLineDrawing ν) : Injective ν := hD.1

/-- No placed vertex lies in the open segment of an edge in a straight-line drawing. -/
theorem IsStraightLineDrawing.vertex_notMem_openSegment {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsStraightLineDrawing ν) {u v : V}
    (h : G.Adj u v) (w : V) : ν w ∉ openSegment ℝ (ν u) (ν v) :=
  hD.2 h w

/-- Restricting a straight-line drawing of `G` to a spanning subgraph `H ≤ G`. -/
theorem IsStraightLineDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsStraightLineDrawing ν) :
    H.IsStraightLineDrawing ν :=
  ⟨hD.1, fun _ _ h w ↦ hD.2 (hle h) w⟩

/-- Pulling a straight-line drawing of `G` back along an injective map `f : W → V`. -/
theorem IsStraightLineDrawing.comap {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsStraightLineDrawing ν) {f : W → V} (hf : Injective f) :
    (G.comap f).IsStraightLineDrawing (ν ∘ f) :=
  ⟨hD.1.comp hf, fun _ _ h w ↦ hD.2 h (f w)⟩

/-- Restricting a straight-line drawing of `G` to an induced subgraph `G.induce s`. -/
theorem IsStraightLineDrawing.induce {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsStraightLineDrawing ν) (s : Set V) :
    (G.induce s).IsStraightLineDrawing (ν ∘ Subtype.val) :=
  hD.comap Subtype.val_injective

private lemma euclidToComplex_add (x y : EuclideanSpace ℝ (Fin 2)) :
    euclidToComplex (x + y) = euclidToComplex x + euclidToComplex y := by
  apply Complex.ext <;> rfl

private lemma euclidToComplex_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    euclidToComplex (r • x) = r • euclidToComplex x := by
  apply Complex.ext <;> simp [Complex.real_smul]

private lemma mem_openSegment_iff_lineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b x : E) :
    x ∈ openSegment ℝ a b ↔ ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • a + t • b = x := by
  rw [openSegment_eq_image, mem_image]

private lemma left_notMem_openSegment' {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    a ∉ openSegment ℝ a b := by
  rw [mem_openSegment_iff_lineMap]
  rintro ⟨t, ht, h⟩
  have h1 : t • (b - a) = 0 := by
    have : (1 - t) • a + t • b - a = 0 := sub_eq_zero.mpr h
    calc t • (b - a) = (1 - t) • a + t • b - a := by module
      _ = 0 := this
  rcases smul_eq_zero.mp h1 with ht0 | hba
  · exact ne_of_gt ht.1 ht0
  · exact hab (sub_eq_zero.mp hba).symm

private lemma right_notMem_openSegment' {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    b ∉ openSegment ℝ a b := by
  rw [openSegment_symm]
  exact left_notMem_openSegment' hab.symm

private lemma mem_path_segment_image_Ioo_iff (a b z : ℂ) :
    z ∈ _root_.Path.segment a b '' Ioo (0 : I) 1 ↔ z ∈ openSegment ℝ a b := by
  rw [mem_openSegment_iff_lineMap]
  exact ⟨fun ⟨t, ht, h⟩ ↦
      ⟨(t : ℝ), ⟨ht.1, ht.2⟩,
        by simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using h⟩,
    fun ⟨t, ht, h⟩ ↦
      ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩,
        by simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using h⟩⟩

private lemma euclidToComplex_mem_openSegment_iff (a b x : EuclideanSpace ℝ (Fin 2)) :
    euclidToComplex x ∈ openSegment ℝ (euclidToComplex a) (euclidToComplex b) ↔
      x ∈ openSegment ℝ a b := by
  simp only [mem_openSegment_iff_lineMap]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, euclidToComplex.injective ?_⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, ?_⟩⟩
  · simpa [euclidToComplex_add, euclidToComplex_smul] using h
  · rw [← h, euclidToComplex_add, euclidToComplex_smul, euclidToComplex_smul]

private lemma disjoint_openSegment_of_incident {a b c : EuclideanSpace ℝ (Fin 2)}
    (hbc : b ≠ c) (hb_not : b ∉ openSegment ℝ a c) (hc_not : c ∉ openSegment ℝ a b) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ a c) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_openSegment_iff_lineMap] at hx₁ hx₂
  rcases hx₁ with ⟨s, hs, hxs⟩
  rcases hx₂ with ⟨t, ht, hxt⟩
  have hst : s • (b - a) = t • (c - a) := by
    have h1 : (1 - s) • a + s • b - a = s • (b - a) := by module
    have h2 : (1 - t) • a + t • c - a = t • (c - a) := by module
    rw [← h1, ← h2, hxs, hxt]
  have hs0 : s ≠ 0 := ne_of_gt hs.1
  have ht0 : t ≠ 0 := ne_of_gt ht.1
  by_cases hle : s ≤ t
  · have hc_mem : c ∈ openSegment ℝ a b := by
      rw [mem_openSegment_iff_lineMap]
      refine ⟨s / t, ⟨div_pos hs.1 ht.1, ?_⟩, ?_⟩
      · rcases eq_or_lt_of_le hle with hst_eq | hlt
        · exfalso
          subst hst_eq
          have hba : b - a = c - a := by
            have hinv := congrArg (fun v ↦ s⁻¹ • v) hst
            simpa [smul_smul, inv_mul_cancel₀ hs0] using hinv
          have hbc_eq : b = c := by
            calc b = b - a + a := (sub_add_cancel b a).symm
              _ = c - a + a := by rw [hba]
              _ = c := sub_add_cancel c a
          exact hbc hbc_eq
        · exact (div_lt_one ht.1).mpr hlt
      · have hsmul : (s / t) • (b - a) = c - a := by
          calc (s / t) • (b - a) = (t⁻¹ * s) • (b - a) := by rw [div_eq_inv_mul, mul_comm]
            _ = t⁻¹ • (s • (b - a)) := mul_smul t⁻¹ s (b - a)
            _ = t⁻¹ • (t • (c - a)) := by rw [hst]
            _ = c - a := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
        calc (1 - s / t) • a + (s / t) • b = a + (s / t) • (b - a) := by module
          _ = a + (c - a) := by rw [hsmul]
          _ = c := add_sub_cancel a c
    exact hc_not hc_mem
  · push Not at hle
    have hb_mem : b ∈ openSegment ℝ a c := by
      rw [mem_openSegment_iff_lineMap]
      refine ⟨t / s, ⟨div_pos ht.1 hs.1, (div_lt_one hs.1).mpr hle⟩, ?_⟩
      have hsmul : (t / s) • (c - a) = b - a := by
        calc (t / s) • (c - a) = (s⁻¹ * t) • (c - a) := by rw [div_eq_inv_mul, mul_comm]
          _ = s⁻¹ • (t • (c - a)) := mul_smul s⁻¹ t (c - a)
          _ = s⁻¹ • (s • (b - a)) := by rw [← hst]
          _ = b - a := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      calc (1 - t / s) • a + (t / s) • c = a + (t / s) • (c - a) := by module
        _ = a + (b - a) := by rw [hsmul]
        _ = b := add_sub_cancel a b
    exact hb_not hb_mem

/-- Every straight-line drawing `ν` of `G` in `EuclideanSpace ℝ (Fin 2)` induces a good topological
drawing `(euclidToComplex ∘ ν, fun u v _ ↦ Path.segment ...)` of `G` in `ℂ`. -/
theorem IsStraightLineDrawing.isGoodDrawing {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsStraightLineDrawing ν) :
    G.IsGoodDrawing (euclidToComplex ∘ ν)
      (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v))) := by
  refine ⟨euclidToComplex.injective.comp hD.injective,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne
      (euclidToComplex.injective.ne (hD.injective.ne h.ne)),
    fun _ _ _ ↦ by dsimp only; rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
    fun u v h w hw ↦ ?_, fun u v u' v' h h' hne ⟨w, hw₁, hw₂⟩ ↦ ?_⟩
  · dsimp only [Function.comp_apply] at hw
    rw [mem_path_segment_image_Ioo_iff, euclidToComplex_mem_openSegment_iff] at hw
    exact hD.vertex_notMem_openSegment h w hw
  · obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hw₁
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hw₂
    have hwa : w ≠ a := fun heq ↦ by
      subst heq; exact h.ne (Sym2.mk_isDiag_iff.mp (by simp [ha]))
    have hwb : w ≠ b := fun heq ↦ by
      subst heq; exact h'.ne (Sym2.mk_isDiag_iff.mp (by simp [hb]))
    have hab : a ≠ b := fun heq ↦ hne (by rw [ha, hb, heq])
    have hadj_wa : G.Adj w a := by
      have : s(w, a) ∈ G.edgeSet := ha ▸ h
      exact this
    have hadj_wb : G.Adj w b := by
      have : s(w, b) ∈ G.edgeSet := hb ▸ h'
      exact this
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_path_segment_image_Ioo_iff] at hz₁ hz₂
    have hz₁' : euclidToComplex.symm z ∈ openSegment ℝ (ν w) (ν a) := by
      rw [← euclidToComplex_mem_openSegment_iff, Homeomorph.apply_symm_apply]
      rcases Sym2.eq_iff.mp ha with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rwa [← r1, ← r2]
      · rw [openSegment_symm]; rwa [← r1, ← r2]
    have hz₂' : euclidToComplex.symm z ∈ openSegment ℝ (ν w) (ν b) := by
      rw [← euclidToComplex_mem_openSegment_iff, Homeomorph.apply_symm_apply]
      rcases Sym2.eq_iff.mp hb with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rwa [← r1, ← r2]
      · rw [openSegment_symm]; rwa [← r1, ← r2]
    exact Set.disjoint_left.mp
      (disjoint_openSegment_of_incident (hD.injective.ne hab)
        (hD.vertex_notMem_openSegment hadj_wb a) (hD.vertex_notMem_openSegment hadj_wa b))
      hz₁' hz₂'

private lemma mem_openSegment_or_of_collinear {x y z : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcol : Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    x ∈ openSegment ℝ y z ∨ y ∈ openSegment ℝ x z ∨ z ∈ openSegment ℝ x y := by
  rw [collinear_iff_of_mem (mem_insert x _)] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv y (by simp)
  obtain ⟨r₂, hr₂⟩ := hv z (by simp)
  have hr₁_ne : r₁ ≠ 0 := by
    intro hr0; apply hxy
    have : y = x := by simpa [hr0] using hr₁
    exact this.symm
  have hr : z - x = (r₂ / r₁) • (y - x) := by
    have hyx : y - x = r₁ • v := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
    have hzx : z - x = r₂ • v := by rw [hr₂, vadd_eq_add, add_sub_cancel_right]
    rw [hyx, hzx, smul_smul, div_mul_cancel₀ _ hr₁_ne]
  set r := r₂ / r₁
  rw [mem_openSegment_iff_lineMap, mem_openSegment_iff_lineMap, mem_openSegment_iff_lineMap]
  by_cases hr0 : r < 0
  · refine Or.inl ⟨1 / (1 - r), ⟨div_pos zero_lt_one (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    have h1 : 1 - 1 / (1 - r) = -r / (1 - r) := by
      have : 1 - r ≠ 0 := by linarith
      rw [one_sub_div this]; ring
    rw [h1]
    have hz : z = x + r • (y - x) := by rw [← hr, add_sub_cancel]
    rw [hz]
    have hcoef1 : (1 / (1 - r)) * (1 - r) = 1 := by
      have : 1 - r ≠ 0 := by linarith
      exact one_div_mul_cancel this
    have hcoef2 : (-r / (1 - r)) + (1 / (1 - r)) * r = 0 := by ring
    calc (-r / (1 - r)) • y + (1 / (1 - r)) • (x + r • (y - x)) =
          ((1 / (1 - r)) * (1 - r)) • x +
            ((-r / (1 - r)) + (1 / (1 - r)) * r) • y := by module
      _ = x := by simp only [hcoef1, hcoef2, one_smul, zero_smul, add_zero]
  · push Not at hr0
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
    · exfalso; rw [← hr_eq, zero_smul] at hr; exact hxz (sub_eq_zero.mp hr).symm
    · by_cases hr1 : r < 1
      · refine Or.inr (Or.inr ⟨r, ⟨hr_pos, hr1⟩, ?_⟩)
        have hz : z = x + r • (y - x) := by rw [← hr, add_sub_cancel]
        rw [hz]; module
      · push Not at hr1
        rcases eq_or_lt_of_le hr1 with hr_eq | hr_gt1
        · exfalso; rw [← hr_eq, one_smul] at hr; exact hyz (sub_left_inj.mp hr).symm
        · refine Or.inr (Or.inl ⟨1 / r, ⟨div_pos zero_lt_one hr_pos,
            (div_lt_one hr_pos).mpr hr_gt1⟩, ?_⟩)
          have hz : z = x + r • (y - x) := by rw [← hr, add_sub_cancel]
          rw [hz]
          have hcoef : (1 / r) * r = 1 := one_div_mul_cancel (ne_of_gt hr_pos)
          calc (1 - 1 / r) • x + (1 / r) • (x + r • (y - x)) =
                x + ((1 / r) * r) • (y - x) := by module
            _ = y := by simp only [hcoef, one_smul, add_sub_cancel]

private lemma not_affineIndependent_three_iff_mem_openSegment
    {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ AffineIndependent ℝ ![x, y, z] ↔
      x ∈ openSegment ℝ y z ∨ y ∈ openSegment ℝ x z ∨ z ∈ openSegment ℝ x y := by
  refine ⟨fun hnot ↦ ?_, fun hor haff ↦ ?_⟩
  · have hcol : Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [collinear_iff_of_mem (mem_insert x _)]
      have hnot_lin : ¬ LinearIndependent ℝ ![y - x, z - x] := by
        intro hlin
        apply hnot
        rw [affineIndependent_iff_linearIndependent_vsub ℝ ![x, y, z] 0]
        have hcomp : (fun i : {i : Fin 3 // i ≠ 0} ↦ (![x, y, z] : Fin 3 → _) i.1 -ᵥ
            (![x, y, z] : Fin 3 → _) 0) = ![y - x, z - x] ∘
            (fun i : {i : Fin 3 // i ≠ 0} ↦ if i.1 = 1 then (0 : Fin 2) else 1) := by
          ext i j
          rcases i with ⟨i, hi⟩
          fin_cases i
          · exact (hi rfl).elim
          · simp
          · simp
        rw [hcomp]
        exact hlin.comp _ fun a b hab ↦ by
          rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
          fin_cases a <;> fin_cases b <;> simp at ha hb <;> simp_all
      by_cases hyx : y - x = 0
      · exact (hxy (sub_eq_zero.mp hyx).symm).elim
      · have hex_r : ∃ r : ℝ, z - x = r • (y - x) := by
          by_contra hno
          apply hnot_lin
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_two] at hg
          have hg1 : g 1 = 0 := by
            by_contra hg1
            apply hno
            refine ⟨-((g 1)⁻¹ * g 0), ?_⟩
            have h1 := congrArg (fun w ↦ (g 1)⁻¹ • w) hg
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul,
              inv_mul_cancel₀ hg1, one_smul, smul_zero] at h1
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_right h1
          have hg0 : g 0 = 0 := by
            rw [hg1, zero_smul, add_zero, Matrix.cons_val_zero, smul_eq_zero] at hg
            exact hg.resolve_right hyx
          intro i; fin_cases i <;> assumption
        rcases hex_r with ⟨r, hr⟩
        refine ⟨y - x, fun p hp ↦ ?_⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [vadd_eq_add]⟩
        · exact ⟨r, by rw [← hr, vadd_eq_add, sub_add_cancel]⟩
    exact mem_openSegment_or_of_collinear hxy hxz hyz hcol
  · simp only [mem_openSegment_iff_lineMap] at hor
    rcases hor with ⟨t, ht, htx⟩ | ⟨t, ht, hty⟩ | ⟨t, ht, htz⟩
    · have h0 := affineIndependent_iff.mp haff Finset.univ ![1, -(1 - t), -t]
        (by simp [Fin.sum_univ_three])
        (by simp [Fin.sum_univ_three, ← htx]; module) 0 (Finset.mem_univ _)
      simp at h0
    · have h0 := affineIndependent_iff.mp haff Finset.univ ![-(1 - t), 1, -t]
        (by simp [Fin.sum_univ_three])
        (by simp [Fin.sum_univ_three, ← hty]; module) 1 (Finset.mem_univ _)
      simp at h0
    · have h0 := affineIndependent_iff.mp haff Finset.univ ![-(1 - t), -t, 1]
        (by simp [Fin.sum_univ_three]; ring)
        (by simp [Fin.sum_univ_three, ← htz]; module) 2 (Finset.mem_univ _)
      simp at h0

private lemma not_affineIndependent_of_collinear_fin3 {x y z : EuclideanSpace ℝ (Fin 2)}
    (hcol : Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬ AffineIndependent ℝ ![x, y, z] := by
  by_cases hxy : x = y
  · subst hxy
    intro haff
    have h01 : (![x, x, z] : Fin 3 → _) 0 = ![x, x, z] 1 := rfl
    exact absurd (haff.injective h01) (by decide)
  by_cases hxz : x = z
  · subst hxz
    intro haff
    have h02 : (![x, y, x] : Fin 3 → _) 0 = ![x, y, x] 2 := rfl
    exact absurd (haff.injective h02) (by decide)
  by_cases hyz : y = z
  · subst hyz
    intro haff
    have h12 : (![x, y, y] : Fin 3 → _) 1 = ![x, y, y] 2 := rfl
    exact absurd (haff.injective h12) (by decide)
  rw [not_affineIndependent_three_iff_mem_openSegment hxy hxz hyz]
  exact mem_openSegment_or_of_collinear hxy hxz hyz hcol

/-- A vertex placement `ν : V → EuclideanSpace ℝ (Fin 2)` is a straight-line drawing of the
complete graph `⊤ : SimpleGraph V` if and only if `ν` is in affine general position. -/
theorem isStraightLineDrawing_completeGraph_iff_inGeneralPosition
    {ν : V → EuclideanSpace ℝ (Fin 2)} :
    (⊤ : SimpleGraph V).IsStraightLineDrawing ν ↔ EuclideanSpace.InGeneralPosition ν := by
  classical
  refine ⟨fun hD s hs ↦ ?_, fun hgp ↦ ⟨hgp.injective (by decide), fun u v huv w hw ↦ ?_⟩⟩
  · have hle3 : s.card ≤ 3 := by omega
    interval_cases hcard : s.card
    · have hemp : s = ∅ := Finset.card_eq_zero.mp hcard
      subst hemp
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      rw [affineIndependent_iff_of_fintype]
      intro g hg hsum
      have hne_sub : (⟨a, by simp⟩ : ({a, b} : Finset V)) ≠ ⟨b, by simp⟩ :=
        fun h ↦ hab (congrArg Subtype.val h)
      have huniv : (Finset.univ : Finset ({a, b} : Finset V)) = {⟨a, by simp⟩, ⟨b, by simp⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff] at hx ⊢
        exact hx
      have h0 : g ⟨a, by simp⟩ + g ⟨b, by simp⟩ = 0 := by
        rw [huniv, Finset.sum_pair hne_sub] at hg
        exact hg
      have h1 : g ⟨a, by simp⟩ • ν a + g ⟨b, by simp⟩ • ν b = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hg 0,
          huniv, Finset.weightedVSubOfPoint_apply, Finset.sum_pair hne_sub] at hsum
        simpa [vsub_eq_sub, vadd_eq_add] using hsum
      have hgb : g ⟨b, by simp⟩ = 0 := by
        by_contra hne
        have hba : ν b = ν a := by
          have : g ⟨b, by simp⟩ • (ν b - ν a) = 0 := by
            have : g ⟨a, by simp⟩ = -g ⟨b, by simp⟩ := eq_neg_of_add_eq_zero_left h0
            rw [this] at h1
            calc g ⟨b, by simp⟩ • (ν b - ν a) =
                (-g ⟨b, by simp⟩) • ν a + g ⟨b, by simp⟩ • ν b := by module
              _ = 0 := h1
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left hne)
        exact hab (hD.injective hba).symm
      intro x
      rcases x with ⟨x, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa [hgb] using h0
      · exact hgb
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      by_contra hnot
      let e : Fin 3 ≃ ({a, b, c} : Finset V) :=
        { toFun := ![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩]
          invFun := fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
          left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
          right_inv := fun x ↦ by
            rcases x with ⟨x, hx⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm] }
      have hnot3 : ¬ AffineIndependent ℝ ![ν a, ν b, ν c] := by
        intro h3
        have hcomp : (fun i : ({a, b, c} : Finset V) ↦ ν i.1) = ![ν a, ν b, ν c] ∘ e.symm := by
          ext x
          rcases x with ⟨x, hx⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [e, hab.symm, hac.symm, hbc.symm]
        rw [hcomp] at hnot
        exact hnot (h3.comp_embedding e.symm.toEmbedding)
      rcases (not_affineIndependent_three_iff_mem_openSegment
        (hD.injective.ne hab) (hD.injective.ne hac) (hD.injective.ne hbc)).mp hnot3 with
        hx | hy | hz
      · exact hD.vertex_notMem_openSegment hbc a hx
      · exact hD.vertex_notMem_openSegment hac b hy
      · exact hD.vertex_notMem_openSegment hab c hz
  · have hne : u ≠ v := huv
    have hwu : w ≠ u := fun h ↦ by
      subst h; exact left_notMem_openSegment' (hgp.injective (by decide) |>.ne hne) hw
    have hwv : w ≠ v := fun h ↦ by
      subst h; exact right_notMem_openSegment' (hgp.injective (by decide) |>.ne hne) hw
    let s : Finset V := {u, v, w}
    have hs : s.card ≤ 2 + 1 := (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    have haff := hgp s hs
    have hnot3 : ¬ AffineIndependent ℝ ![ν u, ν v, ν w] :=
      (not_affineIndependent_three_iff_mem_openSegment (hgp.injective (by decide) |>.ne hne)
        (hgp.injective (by decide) |>.ne hwu.symm)
        (hgp.injective (by decide) |>.ne hwv.symm)).mpr (Or.inr (Or.inr hw))
    let f : Fin 3 → s := ![⟨u, by simp [s]⟩, ⟨v, by simp [s]⟩, ⟨w, by simp [s]⟩]
    have hf : Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [f, hwu.symm, hwv.symm]
    have hcomp : (![ν u, ν v, ν w] : Fin 3 → EuclideanSpace ℝ (Fin 2)) =
        (fun i : s ↦ ν i.1) ∘ f := by
      ext i; fin_cases i <;> rfl
    rw [hcomp] at hnot3
    exact hnot3 (haff.comp_embedding ⟨f, hf⟩)

/-- A straight-line drawing `ν` of `G` in `EuclideanSpace ℝ (Fin 2)` is **simple** if no three
distinct edges of `G` share a common interior crossing point. -/
@[expose] def IsSimpleStraightLineDrawing (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  G.IsStraightLineDrawing ν ∧
    ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → G.Adj u₃ v₃ →
      s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        openSegment ℝ (ν u₁) (ν v₁) ∩ openSegment ℝ (ν u₂) (ν v₂) ∩
          openSegment ℝ (ν u₃) (ν v₃) = ∅

/-- Definitional expansion of `SimpleGraph.IsSimpleStraightLineDrawing`. -/
theorem isSimpleStraightLineDrawing_def (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) :
    G.IsSimpleStraightLineDrawing ν = (G.IsStraightLineDrawing ν ∧
      ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → G.Adj u₃ v₃ →
        s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
          openSegment ℝ (ν u₁) (ν v₁) ∩ openSegment ℝ (ν u₂) (ν v₂) ∩
            openSegment ℝ (ν u₃) (ν v₃) = ∅) :=
  rfl

/-- Characterization of `SimpleGraph.IsSimpleStraightLineDrawing`. -/
@[simp, grind =]
theorem isSimpleStraightLineDrawing_iff {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} :
    G.IsSimpleStraightLineDrawing ν ↔ G.IsStraightLineDrawing ν ∧
      ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → G.Adj u₃ v₃ →
        s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
          openSegment ℝ (ν u₁) (ν v₁) ∩ openSegment ℝ (ν u₂) (ν v₂) ∩
            openSegment ℝ (ν u₃) (ν v₃) = ∅ :=
  Iff.rfl

/-- Every simple straight-line drawing is a straight-line drawing. -/
theorem IsSimpleStraightLineDrawing.isStraightLineDrawing {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsSimpleStraightLineDrawing ν) :
    G.IsStraightLineDrawing ν :=
  hD.1

/-- Restricting a simple straight-line drawing of `G` to a spanning subgraph `H ≤ G`. -/
theorem IsSimpleStraightLineDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsSimpleStraightLineDrawing ν) :
    H.IsSimpleStraightLineDrawing ν :=
  ⟨hD.1.mono hle, fun _ _ _ _ _ _ h₁ h₂ h₃ ↦ hD.2 (hle h₁) (hle h₂) (hle h₃)⟩

/-- Pulling a simple straight-line drawing of `G` back along an injective map `f : W → V`. -/
theorem IsSimpleStraightLineDrawing.comap {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsSimpleStraightLineDrawing ν)
    {f : W → V} (hf : Injective f) :
    (G.comap f).IsSimpleStraightLineDrawing (ν ∘ f) := by
  refine ⟨hD.1.comap hf, fun u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
  have hmap : ∀ {a b c d : W}, s(a, b) ≠ s(c, d) → s(f a, f b) ≠ s(f c, f d) := fun h heq ↦ h (by
    rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [hf r1, hf r2]
    · rw [hf r1, hf r2, Sym2.eq_swap])
  exact hD.2 h₁ h₂ h₃ (hmap h12) (hmap h13) (hmap h23)

/-- Restricting a simple straight-line drawing of `G` to an induced subgraph `G.induce s`. -/
theorem IsSimpleStraightLineDrawing.induce {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsSimpleStraightLineDrawing ν) (s : Set V) :
    (G.induce s).IsSimpleStraightLineDrawing (ν ∘ Subtype.val) :=
  hD.comap Subtype.val_injective

private lemma openSegment_inter_subsingleton_of_ordered_endpoints
    {a b c d : EuclideanSpace ℝ (Fin 2)} {uc ud : ℝ}
    (huc_le : uc ≤ 0) (hud_ge : 1 ≤ ud)
    (hc_eq : c = (1 - uc) • a + uc • b) (hd_eq : d = (1 - ud) • a + ud • b)
    (ha_not : a ∉ openSegment ℝ c d) (hb_not : b ∉ openSegment ℝ c d) :
    uc = 0 ∧ ud = 1 := by
  have hdiff : 0 < ud - uc := by linarith
  have hne' : ud - uc ≠ 0 := ne_of_gt hdiff
  have huc_zero : uc = 0 := by
    by_contra hne
    have huc_lt : uc < 0 := lt_of_le_of_ne huc_le hne
    have ha_mem : a ∈ openSegment ℝ c d := by
      rw [mem_openSegment_iff_lineMap]
      refine ⟨-uc / (ud - uc), ⟨div_pos (by linarith) hdiff,
        (div_lt_one hdiff).mpr (by linarith)⟩, ?_⟩
      have h1 : 1 - (-uc / (ud - uc)) = ud / (ud - uc) := by field_simp; ring
      rw [h1, hc_eq, hd_eq]
      have hcoef_a : (ud / (ud - uc)) * (1 - uc) + (-uc / (ud - uc)) * (1 - ud) = 1 := by
        field_simp; ring
      have hcoef_b : (ud / (ud - uc)) * uc + (-uc / (ud - uc)) * ud = 0 := by
        field_simp; ring
      calc (ud / (ud - uc)) • ((1 - uc) • a + uc • b) +
            (-uc / (ud - uc)) • ((1 - ud) • a + ud • b) =
          ((ud / (ud - uc)) * (1 - uc) + (-uc / (ud - uc)) * (1 - ud)) • a +
            ((ud / (ud - uc)) * uc + (-uc / (ud - uc)) * ud) • b := by module
        _ = a := by simp only [hcoef_a, hcoef_b, one_smul, zero_smul, add_zero]
    exact ha_not ha_mem
  have hud_one : ud = 1 := by
    by_contra hne
    have hud_gt : 1 < ud := lt_of_le_of_ne hud_ge (Ne.symm hne)
    have hb_mem : b ∈ openSegment ℝ c d := by
      rw [mem_openSegment_iff_lineMap]
      refine ⟨(1 - uc) / (ud - uc), ⟨div_pos (by linarith) hdiff,
        (div_lt_one hdiff).mpr (by linarith)⟩, ?_⟩
      have h1 : 1 - (1 - uc) / (ud - uc) = (ud - 1) / (ud - uc) := by field_simp; ring
      rw [h1, hc_eq, hd_eq]
      have hcoef_a : ((ud - 1) / (ud - uc)) * (1 - uc) + ((1 - uc) / (ud - uc)) * (1 - ud) = 0 := by
        field_simp; ring
      have hcoef_b : ((ud - 1) / (ud - uc)) * uc + ((1 - uc) / (ud - uc)) * ud = 1 := by
        field_simp; ring
      calc ((ud - 1) / (ud - uc)) • ((1 - uc) • a + uc • b) +
            ((1 - uc) / (ud - uc)) • ((1 - ud) • a + ud • b) =
          (((ud - 1) / (ud - uc)) * (1 - uc) + ((1 - uc) / (ud - uc)) * (1 - ud)) • a +
            (((ud - 1) / (ud - uc)) * uc + ((1 - uc) / (ud - uc)) * ud) • b := by module
        _ = b := by simp only [hcoef_a, hcoef_b, one_smul, zero_smul, zero_add]
    exact hb_not hb_mem
  exact ⟨huc_zero, hud_one⟩

private lemma openSegment_inter_subsingleton_of_notMem {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hne_pair : s(a, b) ≠ s(c, d))
    (ha_not : a ∉ openSegment ℝ c d) (hb_not : b ∉ openSegment ℝ c d)
    (hc_not : c ∉ openSegment ℝ a b) (hd_not : d ∉ openSegment ℝ a b) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Subsingleton := by
  intro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
  by_contra hxy
  rw [mem_openSegment_iff_lineMap] at hx₁ hx₂ hy₁ hy₂
  rcases hx₁ with ⟨s₁, hs₁, hxs₁⟩
  rcases hy₁ with ⟨s₂, hs₂, hys₂⟩
  rcases hx₂ with ⟨t₁, ht₁, hxt₁⟩
  rcases hy₂ with ⟨t₂, ht₂, hyt₂⟩
  have hdiff₁ : y - x = (s₂ - s₁) • (b - a) := by rw [← hxs₁, ← hys₂]; module
  have hdiff₂ : y - x = (t₂ - t₁) • (d - c) := by rw [← hxt₁, ← hyt₂]; module
  have hs21 : s₂ - s₁ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr (Ne.symm hxy) (by rw [hdiff₁, h0, zero_smul])
  have ht21 : t₂ - t₁ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr (Ne.symm hxy) (by rw [hdiff₂, h0, zero_smul])
  let k : ℝ := (s₂ - s₁)⁻¹ * (t₂ - t₁)
  have hk_ne : k ≠ 0 := mul_ne_zero (inv_ne_zero hs21) ht21
  have hrel : b - a = k • (d - c) := by
    have h := congrArg (fun z ↦ (s₂ - s₁)⁻¹ • z) (hdiff₁.symm.trans hdiff₂)
    simpa [smul_smul, inv_mul_cancel₀ hs21, k] using h
  let uc : ℝ := s₁ - t₁ * k⁻¹
  let ud : ℝ := s₁ + (1 - t₁) * k⁻¹
  have hc_eq : c = (1 - uc) • a + uc • b := by
    have hdc : d - c = k⁻¹ • (b - a) := by
      rw [hrel, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
    calc c = ((1 - t₁) • c + t₁ • d) - t₁ • (d - c) := by module
      _ = ((1 - s₁) • a + s₁ • b) - t₁ • (k⁻¹ • (b - a)) := by rw [hxt₁, ← hxs₁, hdc]
      _ = (1 - uc) • a + uc • b := by simp only [uc]; module
  have hd_eq : d = (1 - ud) • a + ud • b := by
    calc d = c + k⁻¹ • (b - a) := by
          rw [hrel, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]; module
      _ = (1 - ud) • a + ud • b := by
          rw [hc_eq]; simp only [uc, ud]; module
  have hsc_le : uc ≤ 0 ∨ 1 ≤ uc := by
    by_contra hlt; push Not at hlt
    exact hc_not ((mem_openSegment_iff_lineMap _ _ _).mpr ⟨uc, ⟨hlt.1, hlt.2⟩, hc_eq.symm⟩)
  have hsd_le : ud ≤ 0 ∨ 1 ≤ ud := by
    by_contra hlt; push Not at hlt
    exact hd_not ((mem_openSegment_iff_lineMap _ _ _).mpr ⟨ud, ⟨hlt.1, hlt.2⟩, hd_eq.symm⟩)
  rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
  · have hkinv : k⁻¹ < 0 := inv_lt_zero.mpr hk_neg
    have hgt : ud < s₁ := by
      have : (1 - t₁) * k⁻¹ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr ht₁.2) hkinv
      simp only [ud]; linarith
    have hlt2 : s₁ < uc := by
      have : t₁ * k⁻¹ < 0 := mul_neg_of_pos_of_neg ht₁.1 hkinv
      simp only [uc]; linarith
    have hlo : ud ≤ 0 := hsd_le.resolve_right (by linarith [hs₁.2])
    have hhi : 1 ≤ uc := hsc_le.resolve_left (by linarith [hs₁.1])
    have ha_not' : a ∉ openSegment ℝ d c := by rwa [openSegment_symm]
    have hb_not' : b ∉ openSegment ℝ d c := by rwa [openSegment_symm]
    obtain ⟨hud0, huc1⟩ :=
      openSegment_inter_subsingleton_of_ordered_endpoints hlo hhi hd_eq hc_eq ha_not' hb_not'
    have hd_a : d = a := by rw [hd_eq, hud0]; simp
    have hc_b : c = b := by rw [hc_eq, huc1]; simp
    exact hne_pair (by rw [hc_b, hd_a, Sym2.eq_swap])
  · have hkinv : 0 < k⁻¹ := inv_pos.mpr hk_pos
    have hlt2 : uc < s₁ := by
      have : 0 < t₁ * k⁻¹ := mul_pos ht₁.1 hkinv
      simp only [uc]; linarith
    have hgt : s₁ < ud := by
      have : 0 < (1 - t₁) * k⁻¹ := mul_pos (sub_pos.mpr ht₁.2) hkinv
      simp only [ud]; linarith
    have hlo : uc ≤ 0 := hsc_le.resolve_right (by linarith [hs₁.2])
    have hhi : 1 ≤ ud := hsd_le.resolve_left (by linarith [hs₁.1])
    obtain ⟨huc0, hud1⟩ :=
      openSegment_inter_subsingleton_of_ordered_endpoints hlo hhi hc_eq hd_eq ha_not hb_not
    have hc_a : c = a := by rw [hc_eq, huc0]; simp
    have hd_b : d = b := by rw [hd_eq, hud1]; simp
    exact hne_pair (by rw [hc_a, hd_b])

/-- Every simple straight-line drawing `ν` of `G` induces a simple topological drawing of `G`
in `ℂ` with straight-line segments. -/
theorem IsSimpleStraightLineDrawing.isSimpleDrawing {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsSimpleStraightLineDrawing ν) :
    G.IsSimpleDrawing (euclidToComplex ∘ ν)
      (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v))) := by
  refine ⟨hD.1.isGoodDrawing, fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ ?_,
    fun u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
  · have hne_pair : s(ν u₁, ν v₁) ≠ s(ν u₂, ν v₂) := fun heq ↦ hne (by
      rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [hD.1.injective r1, hD.1.injective r2]
      · rw [hD.1.injective r1, hD.1.injective r2, Sym2.eq_swap])
    have hsub : (openSegment ℝ (ν u₁) (ν v₁) ∩ openSegment ℝ (ν u₂) (ν v₂)).Subsingleton :=
      openSegment_inter_subsingleton_of_notMem hne_pair
        (hD.1.vertex_notMem_openSegment h₂ u₁) (hD.1.vertex_notMem_openSegment h₂ v₁)
        (hD.1.vertex_notMem_openSegment h₁ u₂) (hD.1.vertex_notMem_openSegment h₁ v₂)
    refine (hsub.image euclidToComplex).finite.subset ?_
    intro z ⟨hz₁, hz₂⟩
    rw [mem_path_segment_image_Ioo_iff] at hz₁ hz₂
    have hz₁' : euclidToComplex.symm z ∈ openSegment ℝ (ν u₁) (ν v₁) := by
      rw [← euclidToComplex_mem_openSegment_iff, Homeomorph.apply_symm_apply]; exact hz₁
    have hz₂' : euclidToComplex.symm z ∈ openSegment ℝ (ν u₂) (ν v₂) := by
      rw [← euclidToComplex_mem_openSegment_iff, Homeomorph.apply_symm_apply]; exact hz₂
    exact ⟨euclidToComplex.symm z, ⟨hz₁', hz₂'⟩, euclidToComplex.apply_symm_apply z⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
    rw [mem_path_segment_image_Ioo_iff] at hz₁ hz₂ hz₃
    have hz₁' : euclidToComplex.symm z ∈ openSegment ℝ (ν u₁) (ν v₁) := by
      rw [← euclidToComplex_mem_openSegment_iff, Homeomorph.apply_symm_apply]; exact hz₁
    have hz₂' : euclidToComplex.symm z ∈ openSegment ℝ (ν u₂) (ν v₂) := by
      rw [← euclidToComplex_mem_openSegment_iff, Homeomorph.apply_symm_apply]; exact hz₂
    have hz₃' : euclidToComplex.symm z ∈ openSegment ℝ (ν u₃) (ν v₃) := by
      rw [← euclidToComplex_mem_openSegment_iff, Homeomorph.apply_symm_apply]; exact hz₃
    have hmem : euclidToComplex.symm z ∈
        openSegment ℝ (ν u₁) (ν v₁) ∩ openSegment ℝ (ν u₂) (ν v₂) ∩
          openSegment ℝ (ν u₃) (ν v₃) := ⟨⟨hz₁', hz₂'⟩, hz₃'⟩
    rw [hD.2 h₁ h₂ h₃ h12 h13 h23] at hmem
    exact hmem

private lemma lineMap_mem_affineSpan_pair (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (1 - t) • a + t • b ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : (1 - t) • a + t • b = t • (b -ᵥ a) +ᵥ a := by
    rw [vsub_eq_sub, vadd_eq_add]; module
  rw [h1]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ _ (by simp))
  rw [direction_affineSpan]
  exact Submodule.smul_mem _ t (vsub_mem_vectorSpan ℝ (by simp) (by simp))

private lemma exists_mem_ball_notMem_biUnion_affineSpan_pair (z₀ : EuclideanSpace ℝ (Fin 2))
    {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    ∃ y : EuclideanSpace ℝ (Fin 2), ‖y - z₀‖ < δ ∧
      ∀ p ∈ S, y ∉ affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let N : ℕ := S.card + 1
  have hden_pos : (0 : ℝ) < 4 * (N + 1 : ℝ) := by positivity
  let xcand : Fin N → ℝ := fun t ↦ z₀ 0 + ((t.1 + 1 : ℝ) / (4 * (N + 1 : ℝ))) * δ
  have hxcand_inj : Injective xcand := by
    intro a b hab
    dsimp only [xcand] at hab
    have h1 : ((a.1 + 1 : ℝ) / (4 * (N + 1 : ℝ))) * δ =
        ((b.1 + 1 : ℝ) / (4 * (N + 1 : ℝ))) * δ := by linarith
    have h2 : (a.1 + 1 : ℝ) / (4 * (N + 1 : ℝ)) =
        (b.1 + 1 : ℝ) / (4 * (N + 1 : ℝ)) := mul_right_cancel₀ hδ.ne' h1
    have h3 : (a.1 + 1 : ℝ) = (b.1 + 1 : ℝ) := (div_left_inj₀ hden_pos.ne').mp h2
    have h4 : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h4)
  have hxcard : (S.image fun p ↦ p.1 0).card < (Finset.univ.image xcand).card := by
    rw [Finset.card_image_of_injective _ hxcand_inj, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le Finset.card_image_le
  obtain ⟨x₀, hx₀_mem, hx₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hxcard
  obtain ⟨tx, -, rfl⟩ := Finset.mem_image.mp hx₀_mem
  have hx₀_ne : ∀ p ∈ S, xcand tx ≠ p.1 0 := fun p hp heq ↦
    hx₀_not (Finset.mem_image.mpr ⟨p, hp, heq.symm⟩)
  let ycand : Fin N → ℝ := fun t ↦ z₀ 1 + ((t.1 + 1 : ℝ) / (4 * (N + 1 : ℝ))) * δ
  have hycand_inj : Injective ycand := by
    intro a b hab
    dsimp only [ycand] at hab
    have h1 : ((a.1 + 1 : ℝ) / (4 * (N + 1 : ℝ))) * δ =
        ((b.1 + 1 : ℝ) / (4 * (N + 1 : ℝ))) * δ := by linarith
    have h2 : (a.1 + 1 : ℝ) / (4 * (N + 1 : ℝ)) =
        (b.1 + 1 : ℝ) / (4 * (N + 1 : ℝ)) := mul_right_cancel₀ hδ.ne' h1
    have h3 : (a.1 + 1 : ℝ) = (b.1 + 1 : ℝ) := (div_left_inj₀ hden_pos.ne').mp h2
    have h4 : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h4)
  let badY : Finset ℝ := S.image fun p ↦
    p.1 1 + ((xcand tx - p.1 0) / (p.2 0 - p.1 0)) * (p.2 1 - p.1 1)
  have hycard : badY.card < (Finset.univ.image ycand).card := by
    rw [Finset.card_image_of_injective _ hycand_inj, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le Finset.card_image_le
  obtain ⟨y₀, hy₀_mem, hy₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hycard
  obtain ⟨ty, -, rfl⟩ := Finset.mem_image.mp hy₀_mem
  let y : EuclideanSpace ℝ (Fin 2) := !₂[xcand tx, ycand ty]
  refine ⟨y, ?_, fun p hp hmem ↦ ?_⟩
  · have htx_le : (tx.1 + 1 : ℝ) ≤ (N + 1 : ℝ) := by
      have : tx.1 < N := tx.2; exact_mod_cast Nat.succ_le_succ this.le
    have hty_le : (ty.1 + 1 : ℝ) ≤ (N + 1 : ℝ) := by
      have : ty.1 < N := ty.2; exact_mod_cast Nat.succ_le_succ this.le
    have hdx_bound : |xcand tx - z₀ 0| ≤ δ / 4 := by
      have hsub : xcand tx - z₀ 0 = ((tx.1 + 1 : ℝ) / (4 * (N + 1 : ℝ))) * δ := by ring
      rw [hsub, abs_of_pos (by positivity)]
      have hdiv : (tx.1 + 1 : ℝ) / (4 * (N + 1 : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
      nlinarith
    have hdy_bound : |ycand ty - z₀ 1| ≤ δ / 4 := by
      have hsub : ycand ty - z₀ 1 = ((ty.1 + 1 : ℝ) / (4 * (N + 1 : ℝ))) * δ := by ring
      rw [hsub, abs_of_pos (by positivity)]
      have hdiv : (ty.1 + 1 : ℝ) / (4 * (N + 1 : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
      nlinarith
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(y - z₀) i‖ ^ 2 ≤ (δ / 2) ^ 2 := by
      rw [Fin.sum_univ_two]
      have hc0 : (y - z₀) 0 = xcand tx - z₀ 0 := by simp [y]
      have hc1 : (y - z₀) 1 = ycand ty - z₀ 1 := by simp [y]
      rw [hc0, hc1, Real.norm_eq_abs, Real.norm_eq_abs]
      have h0_nn : 0 ≤ |xcand tx - z₀ 0| := abs_nonneg _
      have h1_nn : 0 ≤ |ycand ty - z₀ 1| := abs_nonneg _
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_lt (by
      rw [Real.sqrt_sq (by positivity)]; linarith)
  · have hp1_mem : p.1 ∈ affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_affineSpan ℝ _ (by simp)
    have hdir : y -ᵥ p.1 ∈
        AffineSubspace.direction (affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 2)))) :=
      AffineSubspace.vsub_mem_direction hmem hp1_mem
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
    rcases hdir with ⟨t, ht⟩
    simp only [vsub_eq_sub] at ht
    have hy0 : y 0 = xcand tx := by simp [y]
    have hy1 : y 1 = ycand ty := by simp [y]
    have hcoord0 : y 0 - p.1 0 = (-t) * (p.2 0 - p.1 0) := by
      have := congr_fun (congr_arg WithLp.ofLp ht) 0
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        at this
      linarith
    have hcoord1 : y 1 - p.1 1 = (-t) * (p.2 1 - p.1 1) := by
      have := congr_fun (congr_arg WithLp.ofLp ht) 1
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        at this
      linarith
    by_cases hdx : p.2 0 = p.1 0
    · rw [hdx, sub_self, mul_zero, sub_eq_zero, hy0] at hcoord0
      exact hx₀_ne p hp hcoord0
    · have hdx' : p.2 0 - p.1 0 ≠ 0 := sub_ne_zero.mpr hdx
      have ht_eq : -t = (xcand tx - p.1 0) / (p.2 0 - p.1 0) :=
        eq_div_of_mul_eq hdx' (by linarith [hy0, hcoord0])
      rw [ht_eq, hy1] at hcoord1
      have heq_y : ycand ty =
          p.1 1 + ((xcand tx - p.1 0) / (p.2 0 - p.1 0)) * (p.2 1 - p.1 1) := by linarith
      exact hy₀_not (Finset.mem_image.mpr ⟨p, hp, heq_y.symm⟩)

/-- Every vertex placement `ν₀ : V → EuclideanSpace ℝ (Fin 2)` of a finite simple graph `G` can be
perturbed within distance `δ > 0` at every vertex into a simple straight-line drawing of `G` (even
of the complete graph on `V`). -/
theorem exists_isSimpleStraightLineDrawing_near [Finite V] (G : SimpleGraph V)
    (νTarget : V → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν : V → EuclideanSpace ℝ (Fin 2),
      G.IsSimpleStraightLineDrawing ν ∧ ∀ v : V, ‖ν v - νTarget v‖ < δ := by
  classical
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  suffices hex : ∀ (n : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin 2)) (m : ℕ) (hm : m ≤ n),
      ∃ νm : Fin m → EuclideanSpace ℝ (Fin 2),
        (⊤ : SimpleGraph (Fin m)).IsSimpleStraightLineDrawing νm ∧
          ∀ i : Fin m, ‖νm i - z ⟨i.1, i.2.trans_le hm⟩‖ < δ by
    obtain ⟨ν₀, hν₀, hnorm⟩ :=
      hex (Fintype.card V) (νTarget ∘ e.symm) (Fintype.card V) le_rfl
    refine ⟨ν₀ ∘ e, (hν₀.comap e.injective).mono (fun _ _ h ↦ e.injective.ne (G.ne_of_adj h)),
      fun v ↦ ?_⟩
    simpa [Function.comp_apply, e.symm_apply_apply] using hnorm (e v)
  intro n z m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨ν₀, ⟨hgp₀, hno3₀⟩, hnorm₀⟩ := ih (Nat.le_of_succ_le hm)
    let pairs : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      (Finset.univ : Finset (Fin m × Fin m)).image fun p ↦ (ν₀ p.1, ν₀ p.2)
    let interPts : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (Finset.univ : Finset ((Fin m × Fin m) × (Fin m × Fin m))).image fun q ↦
        if h : (openSegment ℝ (ν₀ q.1.1) (ν₀ q.1.2) ∩
          openSegment ℝ (ν₀ q.2.1) (ν₀ q.2.2)).Nonempty then Classical.choose h else 0
    let badPairs : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      pairs ∪ ((Finset.univ : Finset (Fin m)) ×ˢ interPts).image fun kp ↦ (ν₀ kp.1, kp.2)
    obtain ⟨y, hy_norm, hy⟩ :=
      exists_mem_ball_notMem_biUnion_affineSpan_pair (z ⟨m, hm⟩) hδ badPairs
    let ν : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) := Fin.snoc ν₀ y
    have hy_not_pair : ∀ i j : Fin m, y ∉ affineSpan ℝ ({ν₀ i, ν₀ j} : Set _) := fun i j ↦
      hy (ν₀ i, ν₀ j) (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
    have hgp_m : EuclideanSpace.InGeneralPosition ν₀ :=
      isStraightLineDrawing_completeGraph_iff_inGeneralPosition.mp hgp₀
    have hD_snoc : (⊤ : SimpleGraph (Fin (m + 1))).IsStraightLineDrawing ν := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
        · exact congrArg Fin.castSucc (hgp₀.injective (by simpa [ν] using hab))
        · exfalso
          exact hy_not_pair i i (by
            have hmem : ν₀ i ∈ affineSpan ℝ ({ν₀ i, ν₀ i} : Set _) :=
              subset_affineSpan ℝ _ (by simp)
            have heq : y = ν₀ i := by simpa [ν] using hab.symm
            rwa [heq])
        · exfalso
          exact hy_not_pair j j (by
            have hmem : ν₀ j ∈ affineSpan ℝ ({ν₀ j, ν₀ j} : Set _) :=
              subset_affineSpan ℝ _ (by simp)
            have heq : y = ν₀ j := by simpa [ν] using hab
            rwa [heq])
        · rfl
      · intro u v huv w hw
        rcases Fin.eq_castSucc_or_eq_last u with ⟨i, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last v with ⟨j, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last w with ⟨k, rfl⟩ | rfl
        · exact hgp₀.vertex_notMem_openSegment (fun h ↦ huv (congrArg Fin.castSucc h)) k
            (by simpa [ν] using hw)
        · exact hy_not_pair i j (by
            rw [mem_openSegment_iff_lineMap] at hw
            rcases hw with ⟨t, _, htw⟩
            simp only [ν, Fin.snoc_castSucc, Fin.snoc_last] at htw
            rw [← htw]
            exact lineMap_mem_affineSpan_pair (ν₀ i) (ν₀ j) t)
        · exact hy_not_pair i k (by
            rw [mem_openSegment_iff_lineMap] at hw
            rcases hw with ⟨t, ht, htw⟩
            have ht0 : t ≠ 0 := ne_of_gt ht.1
            have hy_eq : y = (1 - t⁻¹) • ν₀ i + t⁻¹ • ν₀ k := by
              simp only [ν, Fin.snoc_castSucc, Fin.snoc_last] at htw
              have h1 : t • y = ν₀ k - (1 - t) • ν₀ i := eq_sub_of_add_eq' htw
              have h2 := congrArg (fun w ↦ t⁻¹ • w) h1
              rw [smul_smul, inv_mul_cancel₀ ht0, one_smul] at h2
              have hcoef : -(t⁻¹ * (1 - t)) = 1 - t⁻¹ := by
                rw [mul_sub, mul_one, inv_mul_cancel₀ ht0]; ring
              calc y = t⁻¹ • (ν₀ k - (1 - t) • ν₀ i) := h2
                _ = (-(t⁻¹ * (1 - t))) • ν₀ i + t⁻¹ • ν₀ k := by module
                _ = (1 - t⁻¹) • ν₀ i + t⁻¹ • ν₀ k := by rw [hcoef]
            rw [hy_eq]
            exact lineMap_mem_affineSpan_pair (ν₀ i) (ν₀ k) t⁻¹)
        · exact right_notMem_openSegment' (by
            intro heq
            apply hy_not_pair i i
            have hmem : ν₀ i ∈ affineSpan ℝ ({ν₀ i, ν₀ i} : Set _) :=
              subset_affineSpan ℝ _ (by simp)
            have heq' : y = ν₀ i := by simpa [ν] using heq.symm
            rwa [heq']) hw
        · exact hy_not_pair j k (by
            rw [mem_openSegment_iff_lineMap] at hw
            rcases hw with ⟨t, ht, htw⟩
            have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
            have hy_eq : y = (1 - (1 - t)⁻¹) • ν₀ j + (1 - t)⁻¹ • ν₀ k := by
              simp only [ν, Fin.snoc_castSucc, Fin.snoc_last] at htw
              have h1 : (1 - t) • y = ν₀ k - t • ν₀ j := eq_sub_of_add_eq htw
              have h2 := congrArg (fun w ↦ (1 - t)⁻¹ • w) h1
              rw [smul_smul, inv_mul_cancel₀ ht1, one_smul] at h2
              have hcoef : -((1 - t)⁻¹ * t) = 1 - (1 - t)⁻¹ := by
                have : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ ht1
                linarith [show (1 - t)⁻¹ * (1 - t) = (1 - t)⁻¹ - (1 - t)⁻¹ * t by ring]
              calc y = (1 - t)⁻¹ • (ν₀ k - t • ν₀ j) := h2
                _ = (-((1 - t)⁻¹ * t)) • ν₀ j + (1 - t)⁻¹ • ν₀ k := by module
                _ = (1 - (1 - t)⁻¹) • ν₀ j + (1 - t)⁻¹ • ν₀ k := by rw [hcoef]
            rw [hy_eq]
            exact lineMap_mem_affineSpan_pair (ν₀ j) (ν₀ k) (1 - t)⁻¹)
        · exact left_notMem_openSegment' (by
            intro heq
            apply hy_not_pair j j
            have hmem : ν₀ j ∈ affineSpan ℝ ({ν₀ j, ν₀ j} : Set _) :=
              subset_affineSpan ℝ _ (by simp)
            have heq' : y = ν₀ j := by simpa [ν] using heq
            rwa [heq']) hw
        · exact absurd rfl huv
        · exact absurd rfl huv
    have hno_old_new : ∀ {a₁ b₁ a₂ b₂ k : Fin m} {w : EuclideanSpace ℝ (Fin 2)},
        a₁ ≠ b₁ → a₂ ≠ b₂ → s(a₁, b₁) ≠ s(a₂, b₂) →
        w ∈ openSegment ℝ (ν₀ a₁) (ν₀ b₁) →
        w ∈ openSegment ℝ (ν₀ a₂) (ν₀ b₂) →
        w ∉ openSegment ℝ (ν₀ k) y := by
      intro a₁ b₁ a₂ b₂ k w hab₁ hab₂ hne_e hz₁ hz₂ hzk
      have hint : (openSegment ℝ (ν₀ a₁) (ν₀ b₁) ∩ openSegment ℝ (ν₀ a₂) (ν₀ b₂)).Nonempty :=
        ⟨w, hz₁, hz₂⟩
      have hne_pair : s(ν₀ a₁, ν₀ b₁) ≠ s(ν₀ a₂, ν₀ b₂) := fun heq ↦ hne_e (by
        rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · rw [hgp₀.injective r1, hgp₀.injective r2]
        · rw [hgp₀.injective r1, hgp₀.injective r2, Sym2.eq_swap])
      have hsub : (openSegment ℝ (ν₀ a₁) (ν₀ b₁) ∩ openSegment ℝ (ν₀ a₂) (ν₀ b₂)).Subsingleton :=
        openSegment_inter_subsingleton_of_notMem hne_pair
          (hgp₀.vertex_notMem_openSegment hab₂ a₁)
          (hgp₀.vertex_notMem_openSegment hab₂ b₁)
          (hgp₀.vertex_notMem_openSegment hab₁ a₂)
          (hgp₀.vertex_notMem_openSegment hab₁ b₂)
      have hz_eq : w = Classical.choose hint := hsub ⟨hz₁, hz₂⟩ (Classical.choose_spec hint)
      have hz_mem_pts : w ∈ interPts := by
        rw [hz_eq]
        exact Finset.mem_image.mpr
          ⟨((a₁, b₁), (a₂, b₂)), Finset.mem_univ _, by simp [hint]⟩
      rw [mem_openSegment_iff_lineMap] at hzk
      rcases hzk with ⟨t, ht, htz⟩
      have ht0 : t ≠ 0 := ne_of_gt ht.1
      have hy_mem : y ∈ affineSpan ℝ ({ν₀ k, w} : Set _) := by
        have hy_eq : y = (1 - t⁻¹) • ν₀ k + t⁻¹ • w := by
          have h1 : t • y = w - (1 - t) • ν₀ k := eq_sub_of_add_eq' htz
          have h2 := congrArg (fun q ↦ t⁻¹ • q) h1
          rw [smul_smul, inv_mul_cancel₀ ht0, one_smul] at h2
          have hcoef : -(t⁻¹ * (1 - t)) = 1 - t⁻¹ := by
            rw [mul_sub, mul_one, inv_mul_cancel₀ ht0]; ring
          calc y = t⁻¹ • (w - (1 - t) • ν₀ k) := h2
            _ = (-(t⁻¹ * (1 - t))) • ν₀ k + t⁻¹ • w := by module
            _ = (1 - t⁻¹) • ν₀ k + t⁻¹ • w := by rw [hcoef]
        rw [hy_eq]
        exact lineMap_mem_affineSpan_pair (ν₀ k) w t⁻¹
      exact hy (ν₀ k, w) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(k, w), Finset.mem_product.mpr ⟨Finset.mem_univ k, hz_mem_pts⟩, rfl⟩)) hy_mem
    have h2last : ∀ {a b c d : Fin (m + 1)} {i j : Fin m},
        s(a, b) ≠ s(c, d) → s(a, b) = s(i.castSucc, Fin.last m) →
        s(c, d) = s(j.castSucc, Fin.last m) →
        Disjoint (openSegment ℝ (ν a) (ν b)) (openSegment ℝ (ν c) (ν d)) := by
      intro a b c d i j hne ha hb
      have hij : i ≠ j := fun h ↦ hne (ha.trans (by rw [h]; exact hb.symm))
      have hab_seg : openSegment ℝ (ν a) (ν b) = openSegment ℝ y (ν₀ i) := by
        rcases Sym2.eq_iff.mp ha with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · rw [r1, r2, openSegment_symm]; simp [ν]
        · rw [r1, r2]; simp [ν]
      have hcd_seg : openSegment ℝ (ν c) (ν d) = openSegment ℝ y (ν₀ j) := by
        rcases Sym2.eq_iff.mp hb with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · rw [r1, r2, openSegment_symm]; simp [ν]
        · rw [r1, r2]; simp [ν]
      rw [hab_seg, hcd_seg]
      have hnot_i : ν₀ i ∉ openSegment ℝ y (ν₀ j) := by
        have h1 := hD_snoc.vertex_notMem_openSegment (Fin.castSucc_ne_last j).symm i.castSucc
        simpa [ν] using h1
      have hnot_j : ν₀ j ∉ openSegment ℝ y (ν₀ i) := by
        have h2 := hD_snoc.vertex_notMem_openSegment (Fin.castSucc_ne_last i).symm j.castSucc
        simpa [ν] using h2
      exact disjoint_openSegment_of_incident (hgp_m.injective (by decide) |>.ne hij) hnot_i hnot_j
    have hfin_pair : ∀ {a b : Fin (m + 1)}, a ≠ b →
        (∃ i : Fin m, s(a, b) = s(i.castSucc, Fin.last m)) ∨
          ∃ i j : Fin m, i ≠ j ∧ s(a, b) = s(i.castSucc, j.castSucc) := by
      intro a b hab
      rcases Fin.eq_castSucc_or_eq_last a with ⟨i, ha⟩ | ha <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨j, hb⟩ | hb
      · exact Or.inr ⟨i, j, fun h ↦ hab (ha.trans ((congrArg Fin.castSucc h).trans hb.symm)),
          by rw [ha, hb]⟩
      · exact Or.inl ⟨i, by rw [ha, hb]⟩
      · exact Or.inl ⟨j, by rw [ha, hb, Sym2.eq_swap]⟩
      · exact (hab (ha.trans hb.symm)).elim
    have hseg_cast : ∀ {u v : Fin (m + 1)} {a b : Fin m},
        s(u, v) = s(a.castSucc, b.castSucc) →
        openSegment ℝ (ν u) (ν v) = openSegment ℝ (ν₀ a) (ν₀ b) := by
      intro u v a b heq
      rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [r1, r2]; simp [ν]
      · rw [r1, r2, openSegment_symm]; simp [ν]
    have hseg_last : ∀ {u v : Fin (m + 1)} {k : Fin m},
        s(u, v) = s(k.castSucc, Fin.last m) →
        openSegment ℝ (ν u) (ν v) = openSegment ℝ (ν₀ k) y := by
      intro u v k heq
      rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [r1, r2]; simp [ν]
      · rw [r1, r2, openSegment_symm]; simp [ν]
    have hmk_ne : ∀ {a₁ b₁ a₂ b₂ : Fin m},
        s(a₁.castSucc, b₁.castSucc) ≠ s(a₂.castSucc, b₂.castSucc) → s(a₁, b₁) ≠ s(a₂, b₂) :=
      fun h heq ↦ h (by
        rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · rw [r1, r2]
        · rw [r1, r2, Sym2.eq_swap])
    refine ⟨ν, ⟨hD_snoc, fun u₁ v₁ u₂ v₂ u₃ v₃ huv₁ huv₂ huv₃ h12 h13 h23 ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [Set.eq_empty_iff_forall_notMem]
      rintro w ⟨⟨hz₁, hz₂⟩, hz₃⟩
      rcases hfin_pair huv₁ with ⟨i₁, he₁⟩ | ⟨a₁, b₁, hab₁, he₁⟩ <;>
        rcases hfin_pair huv₂ with ⟨i₂, he₂⟩ | ⟨a₂, b₂, hab₂, he₂⟩ <;>
        rcases hfin_pair huv₃ with ⟨i₃, he₃⟩ | ⟨a₃, b₃, hab₃, he₃⟩
      · exact Set.disjoint_left.mp (h2last h12 he₁ he₂) hz₁ hz₂
      · exact Set.disjoint_left.mp (h2last h12 he₁ he₂) hz₁ hz₂
      · exact Set.disjoint_left.mp (h2last h13 he₁ he₃) hz₁ hz₃
      · rw [hseg_last he₁] at hz₁; rw [hseg_cast he₂] at hz₂; rw [hseg_cast he₃] at hz₃
        exact hno_old_new hab₂ hab₃ (hmk_ne (he₂ ▸ he₃ ▸ h23)) hz₂ hz₃ hz₁
      · exact Set.disjoint_left.mp (h2last h23 he₂ he₃) hz₂ hz₃
      · rw [hseg_cast he₁] at hz₁; rw [hseg_last he₂] at hz₂; rw [hseg_cast he₃] at hz₃
        exact hno_old_new hab₁ hab₃ (hmk_ne (he₁ ▸ he₃ ▸ h13)) hz₁ hz₃ hz₂
      · rw [hseg_cast he₁] at hz₁; rw [hseg_cast he₂] at hz₂; rw [hseg_last he₃] at hz₃
        exact hno_old_new hab₁ hab₂ (hmk_ne (he₁ ▸ he₂ ▸ h12)) hz₁ hz₂ hz₃
      · rw [hseg_cast he₁] at hz₁; rw [hseg_cast he₂] at hz₂; rw [hseg_cast he₃] at hz₃
        have hemp := hno3₀ hab₁ hab₂ hab₃
          (hmk_ne (he₁ ▸ he₂ ▸ h12)) (hmk_ne (he₁ ▸ he₃ ▸ h13)) (hmk_ne (he₂ ▸ he₃ ▸ h23))
        have hmem : w ∈ openSegment ℝ (ν₀ a₁) (ν₀ b₁) ∩ openSegment ℝ (ν₀ a₂) (ν₀ b₂) ∩
            openSegment ℝ (ν₀ a₃) (ν₀ b₃) := ⟨⟨hz₁, hz₂⟩, hz₃⟩
        rw [hemp] at hmem
        exact hmem
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa [ν] using hnorm₀ j
      · simpa [ν] using hy_norm

/-- Every finite simple graph `G` admits a simple straight-line drawing in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isSimpleStraightLineDrawing [Finite V] (G : SimpleGraph V) :
    ∃ ν : V → EuclideanSpace ℝ (Fin 2), G.IsSimpleStraightLineDrawing ν := by
  obtain ⟨ν, hD, _⟩ := G.exists_isSimpleStraightLineDrawing_near (fun _ ↦ 0) zero_lt_one
  exact ⟨ν, hD⟩

end StraightLineDrawings

/-! ### 2. Proper Open-Segment Crossings and Planar Orientation Determinants -/

section ProperSegmentCrossings

/-- Two planar segments `[a, b]` and `[c, d]` in `EuclideanSpace ℝ (Fin 2)` **cross properly** if
`c, d` lie strictly on opposite sides of the line `ab` and `a, b` lie strictly on opposite sides of
the line `cd`, measured by `PaperLib.EuclideanSpace.orientationDet`. -/
@[expose] def SegmentsCrossProperly (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  PaperLib.EuclideanSpace.orientationDet ![a, b, c] *
      PaperLib.EuclideanSpace.orientationDet ![a, b, d] < 0 ∧
    PaperLib.EuclideanSpace.orientationDet ![c, d, a] *
      PaperLib.EuclideanSpace.orientationDet ![c, d, b] < 0

/-- Definitional expansion of `SimpleGraph.SegmentsCrossProperly`. -/
theorem segmentsCrossProperly_def (a b c d : EuclideanSpace ℝ (Fin 2)) :
    SegmentsCrossProperly a b c d =
      (PaperLib.EuclideanSpace.orientationDet ![a, b, c] *
          PaperLib.EuclideanSpace.orientationDet ![a, b, d] < 0 ∧
        PaperLib.EuclideanSpace.orientationDet ![c, d, a] *
          PaperLib.EuclideanSpace.orientationDet ![c, d, b] < 0) :=
  rfl

/-- Characterization of `SimpleGraph.SegmentsCrossProperly`. -/
@[simp, grind =]
theorem segmentsCrossProperly_iff {a b c d : EuclideanSpace ℝ (Fin 2)} :
    SegmentsCrossProperly a b c d ↔
      PaperLib.EuclideanSpace.orientationDet ![a, b, c] *
          PaperLib.EuclideanSpace.orientationDet ![a, b, d] < 0 ∧
        PaperLib.EuclideanSpace.orientationDet ![c, d, a] *
          PaperLib.EuclideanSpace.orientationDet ![c, d, b] < 0 :=
  Iff.rfl

/-- Symmetry of `SimpleGraph.SegmentsCrossProperly` in the two segments. -/
theorem SegmentsCrossProperly.symm {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCrossProperly a b c d) : SegmentsCrossProperly c d a b :=
  ⟨h.2, h.1⟩

private lemma orientationDet_three_eq (p q r : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.EuclideanSpace.orientationDet ![p, q, r] =
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  rw [PaperLib.EuclideanSpace.orientationDet_eq_det_sub, Matrix.det_fin_two]
  simp [Matrix.of_apply]

private lemma orientationDet_three_neg_swap (p q r : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.EuclideanSpace.orientationDet ![q, p, r] =
      -PaperLib.EuclideanSpace.orientationDet ![p, q, r] := by
  simp only [orientationDet_three_eq]; ring

/-- Swapping the endpoints of the first segment preserves `SegmentsCrossProperly`. -/
theorem SegmentsCrossProperly.swap_left {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCrossProperly a b c d) : SegmentsCrossProperly b a c d := by
  refine ⟨?_, by rw [mul_comm]; exact h.2⟩
  rw [orientationDet_three_neg_swap a b c, orientationDet_three_neg_swap a b d, neg_mul_neg]
  exact h.1

/-- Swapping the endpoints of the second segment preserves `SegmentsCrossProperly`. -/
theorem SegmentsCrossProperly.swap_right {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCrossProperly a b c d) : SegmentsCrossProperly a b d c :=
  (h.symm.swap_left).symm

/-- **Planar segment intersection via orientation determinants**: for any four points
`a, b, c, d : EuclideanSpace ℝ (Fin 2)`, the open segments `openSegment ℝ a b` and
`openSegment ℝ c d` intersect with non-collinear endpoints if and only if
`SegmentsCrossProperly a b c d`. -/
theorem openSegment_inter_nonempty_iff_segmentsCrossProperly
    (a b c d : EuclideanSpace ℝ (Fin 2)) :
    ((openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ∧
      ¬ Collinear ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      SegmentsCrossProperly a b c d := by
  set D_abc := PaperLib.EuclideanSpace.orientationDet ![a, b, c]
  set D_abd := PaperLib.EuclideanSpace.orientationDet ![a, b, d]
  set D_cda := PaperLib.EuclideanSpace.orientationDet ![c, d, a]
  set D_cdb := PaperLib.EuclideanSpace.orientationDet ![c, d, b]
  have hdet_rel1 : (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0) = D_abd - D_abc := by
    simp only [D_abd, D_abc, orientationDet_three_eq]; ring
  have hdet_rel2 : (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0) = D_cda - D_cdb := by
    simp only [D_cda, D_cdb, orientationDet_three_eq]; ring
  refine ⟨fun ⟨⟨z, hz₁, hz₂⟩, hnotcol⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [mem_openSegment_iff_lineMap] at hz₁ hz₂
    rcases hz₁ with ⟨s, hs, hsz⟩
    rcases hz₂ with ⟨t, ht, htz⟩
    have heq_coord : ∀ i : Fin 2, (1 - s) * a i + s * b i = (1 - t) * c i + t * d i := by
      intro i
      have hi := congr_fun (congr_arg WithLp.ofLp (hsz.trans htz.symm)) i
      simpa using hi
    have heq0 := heq_coord 0
    have heq1 := heq_coord 1
    have hD_ne : D_abd - D_abc ≠ 0 := by
      intro h0
      have hpar : (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0) = 0 := by
        rw [hdet_rel1, h0]
      apply hnotcol
      rw [collinear_iff_of_mem (mem_insert a _)]
      by_cases hba : b - a = 0
      · have hab_eq : b = a := sub_eq_zero.mp hba
        refine ⟨d - c, fun p hp ↦ ?_⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hp
        have hac_eq : a = (1 - t) • c + t • d := by
          have h1 : (1 - s) • a + s • a = (1 - t) • c + t • d := by
            conv_lhs => rhs; rw [← hab_eq]
            exact hsz.trans htz.symm
          have h2 : (1 - s) • a + s • a = a := by module
          exact h2.symm.trans h1
        rcases hp with hp | hp | hp | hp <;> rw [hp]
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp [hab_eq]⟩
        · exact ⟨-t, by rw [vadd_eq_add, hac_eq]; module⟩
        · exact ⟨1 - t, by rw [vadd_eq_add, hac_eq]; module⟩
      · refine ⟨b - a, fun p hp ↦ ?_⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hp
        rcases hp with hp | hp | hp | hp <;> rw [hp]
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · have hrel_c : ∃ r : ℝ, c - a = r • (b - a) := by
            by_cases h0' : b 0 - a 0 ≠ 0
            · let k := (d 0 - c 0) / (b 0 - a 0)
              have hk0 : d 0 - c 0 = k * (b 0 - a 0) := (div_mul_cancel₀ _ h0').symm
              have hk1 : d 1 - c 1 = k * (b 1 - a 1) := by
                have : (b 0 - a 0) * (d 1 - c 1) = (b 1 - a 1) * (d 0 - c 0) := sub_eq_zero.mp hpar
                rw [hk0] at this
                have : (b 0 - a 0) * (d 1 - c 1) = (b 0 - a 0) * (k * (b 1 - a 1)) := by linarith
                exact mul_left_cancel₀ h0' this
              refine ⟨s - t * k, ?_⟩
              ext i; fin_cases i
              · simp only [Fin.zero_eta, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                linear_combination -heq0 - t * hk0
              · simp only [Fin.mk_one, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                linear_combination -heq1 - t * hk1
            · push Not at h0'
              have h1' : b 1 - a 1 ≠ 0 := fun h10 ↦ hba (by
                ext i; fin_cases i <;> simp [sub_eq_zero.mp h0', sub_eq_zero.mp h10])
              let k := (d 1 - c 1) / (b 1 - a 1)
              have hk1 : d 1 - c 1 = k * (b 1 - a 1) := (div_mul_cancel₀ _ h1').symm
              have hk0 : d 0 - c 0 = k * (b 0 - a 0) := by
                have : (b 0 - a 0) * (d 1 - c 1) = (b 1 - a 1) * (d 0 - c 0) := sub_eq_zero.mp hpar
                rw [h0', zero_mul] at this
                have hd0 : d 0 - c 0 = 0 := (mul_eq_zero.mp this.symm).resolve_left h1'
                rw [h0', hd0, mul_zero]
              refine ⟨s - t * k, ?_⟩
              ext i; fin_cases i
              · simp only [Fin.zero_eta, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                linear_combination -heq0 - t * hk0
              · simp only [Fin.mk_one, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                linear_combination -heq1 - t * hk1
          rcases hrel_c with ⟨r, hr⟩
          exact ⟨r, by rw [vadd_eq_add, ← hr]; module⟩
        · have hrel_d : ∃ r : ℝ, d - a = r • (b - a) := by
            by_cases h0' : b 0 - a 0 ≠ 0
            · let k := (d 0 - c 0) / (b 0 - a 0)
              have hk0 : d 0 - c 0 = k * (b 0 - a 0) := (div_mul_cancel₀ _ h0').symm
              have hk1 : d 1 - c 1 = k * (b 1 - a 1) := by
                have : (b 0 - a 0) * (d 1 - c 1) = (b 1 - a 1) * (d 0 - c 0) := sub_eq_zero.mp hpar
                rw [hk0] at this
                have : (b 0 - a 0) * (d 1 - c 1) = (b 0 - a 0) * (k * (b 1 - a 1)) := by linarith
                exact mul_left_cancel₀ h0' this
              refine ⟨s + (1 - t) * k, ?_⟩
              ext i; fin_cases i
              · simp only [Fin.zero_eta, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                linear_combination -heq0 + (1 - t) * hk0
              · simp only [Fin.mk_one, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                linear_combination -heq1 + (1 - t) * hk1
            · push Not at h0'
              have h1' : b 1 - a 1 ≠ 0 := fun h10 ↦ hba (by
                ext i; fin_cases i <;> simp [sub_eq_zero.mp h0', sub_eq_zero.mp h10])
              let k := (d 1 - c 1) / (b 1 - a 1)
              have hk1 : d 1 - c 1 = k * (b 1 - a 1) := (div_mul_cancel₀ _ h1').symm
              have hk0 : d 0 - c 0 = k * (b 0 - a 0) := by
                have : (b 0 - a 0) * (d 1 - c 1) = (b 1 - a 1) * (d 0 - c 0) := sub_eq_zero.mp hpar
                rw [h0', zero_mul] at this
                have hd0 : d 0 - c 0 = 0 := (mul_eq_zero.mp this.symm).resolve_left h1'
                rw [h0', hd0, mul_zero]
              refine ⟨s + (1 - t) * k, ?_⟩
              ext i; fin_cases i
              · simp only [Fin.zero_eta, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                linear_combination -heq0 + (1 - t) * hk0
              · simp only [Fin.mk_one, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                linear_combination -heq1 + (1 - t) * hk1
          rcases hrel_d with ⟨r, hr⟩
          exact ⟨r, by rw [vadd_eq_add, ← hr]; module⟩
    have hD_ne2 : D_cda - D_cdb ≠ 0 := by rw [← hdet_rel2, hdet_rel1]; exact hD_ne
    have hs_formula : s * (D_cda - D_cdb) = D_cda := by
      rw [← hdet_rel2]
      simp only [D_cda, orientationDet_three_eq]
      linear_combination (d 1 - c 1) * heq0 - (d 0 - c 0) * heq1
    have ht_formula : t * (D_abd - D_abc) = -D_abc := by
      rw [← hdet_rel1]
      simp only [D_abc, orientationDet_three_eq]
      linear_combination (b 1 - a 1) * heq0 - (b 0 - a 0) * heq1
    have hs_eq : s = D_cda / (D_cda - D_cdb) := eq_div_of_mul_eq hD_ne2 hs_formula
    have ht_eq : t = (-D_abc) / (D_abd - D_abc) := eq_div_of_mul_eq hD_ne ht_formula
    have hs_pos : 0 < D_cda / (D_cda - D_cdb) := hs_eq ▸ hs.1
    have hs_lt1 : D_cda / (D_cda - D_cdb) < 1 := hs_eq ▸ hs.2
    have ht_pos : 0 < (-D_abc) / (D_abd - D_abc) := ht_eq ▸ ht.1
    have ht_lt1 : (-D_abc) / (D_abd - D_abc) < 1 := ht_eq ▸ ht.2
    refine ⟨?_, ?_⟩
    · rcases lt_or_gt_of_ne hD_ne with hneg | hpos
      · have habc_pos : 0 < D_abc := by have := (lt_div_iff_of_neg hneg).mp ht_pos; linarith
        have habd_neg : D_abd < 0 := by have := (div_lt_iff_of_neg hneg).mp ht_lt1; linarith
        exact mul_neg_of_pos_of_neg habc_pos habd_neg
      · have habc_neg : D_abc < 0 := by have := (lt_div_iff₀ hpos).mp ht_pos; linarith
        have habd_pos : 0 < D_abd := by have := (div_lt_iff₀ hpos).mp ht_lt1; linarith
        exact mul_neg_of_neg_of_pos habc_neg habd_pos
    · rcases lt_or_gt_of_ne hD_ne2 with hneg | hpos
      · have hcda_neg : D_cda < 0 := by have := (lt_div_iff_of_neg hneg).mp hs_pos; linarith
        have hcdb_pos : 0 < D_cdb := by have := (div_lt_iff_of_neg hneg).mp hs_lt1; linarith
        exact mul_neg_of_neg_of_pos hcda_neg hcdb_pos
      · have hcda_pos : 0 < D_cda := by have := (lt_div_iff₀ hpos).mp hs_pos; linarith
        have hcdb_neg : D_cdb < 0 := by have := (div_lt_iff₀ hpos).mp hs_lt1; linarith
        exact mul_neg_of_pos_of_neg hcda_pos hcdb_neg
  · have h1' : D_abc * D_abd < 0 := h1
    have h2' : D_cda * D_cdb < 0 := h2
    have hD1_ne : D_abd - D_abc ≠ 0 := by
      intro h0; have heq : D_abd = D_abc := sub_eq_zero.mp h0; rw [heq] at h1'
      linarith [mul_self_nonneg D_abc]
    have hD2_ne : D_cda - D_cdb ≠ 0 := by
      intro h0; have heq : D_cda = D_cdb := sub_eq_zero.mp h0; rw [heq] at h2'
      linarith [mul_self_nonneg D_cdb]
    let s : ℝ := D_cda / (D_cda - D_cdb)
    let t : ℝ := (-D_abc) / (D_abd - D_abc)
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 := by
      rcases mul_neg_iff.mp h2' with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
      · have hpos : 0 < D_cda - D_cdb := by linarith
        exact ⟨div_pos ha_pos hpos, (div_lt_one hpos).mpr (by linarith)⟩
      · have hneg : D_cda - D_cdb < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg ha_neg hneg, (div_lt_iff_of_neg hneg).mpr (by linarith)⟩
    have ht_mem : t ∈ Ioo (0 : ℝ) 1 := by
      rcases mul_neg_iff.mp h1' with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
      · have hneg : D_abd - D_abc < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg (by linarith) hneg, (div_lt_iff_of_neg hneg).mpr (by linarith)⟩
      · have hpos : 0 < D_abd - D_abc := by linarith
        exact ⟨div_pos (by linarith) hpos, (div_lt_one hpos).mpr (by linarith)⟩
    have hseg_eq : (1 - s) • a + s • b = (1 - t) • c + t • d := by
      ext i
      have hs' : s * (D_cda - D_cdb) = D_cda := div_mul_cancel₀ _ hD2_ne
      have ht' : t * (D_abd - D_abc) = -D_abc := div_mul_cancel₀ _ hD1_ne
      have hdet_eq : D_cda - D_cdb = D_abd - D_abc := by rw [← hdet_rel2, hdet_rel1]
      fin_cases i
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs1 : s * (D_abd - D_abc) = D_cda := by rwa [← hdet_eq]
        have h_id : ((1 - s) * a 0 + s * b 0) * (D_abd - D_abc) -
            ((1 - t) * c 0 + t * d 0) * (D_abd - D_abc) =
            (b 0 - a 0) * (s * (D_abd - D_abc) - D_cda) -
              (d 0 - c 0) * (t * (D_abd - D_abc) + D_abc) := by
          simp only [D_abc, D_abd, D_cda, orientationDet_three_eq]; ring
        have hzero : ((1 - s) * a 0 + s * b 0) * (D_abd - D_abc) -
            ((1 - t) * c 0 + t * d 0) * (D_abd - D_abc) = 0 := by
          rw [h_id, hs1, ht']; ring
        exact mul_right_cancel₀ hD1_ne (sub_eq_zero.mp hzero)
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs1 : s * (D_abd - D_abc) = D_cda := by rwa [← hdet_eq]
        have h_id : ((1 - s) * a 1 + s * b 1) * (D_abd - D_abc) -
            ((1 - t) * c 1 + t * d 1) * (D_abd - D_abc) =
            (b 1 - a 1) * (s * (D_abd - D_abc) - D_cda) -
              (d 1 - c 1) * (t * (D_abd - D_abc) + D_abc) := by
          simp only [D_abc, D_abd, D_cda, orientationDet_three_eq]; ring
        have hzero : ((1 - s) * a 1 + s * b 1) * (D_abd - D_abc) -
            ((1 - t) * c 1 + t * d 1) * (D_abd - D_abc) = 0 := by
          rw [h_id, hs1, ht']; ring
        exact mul_right_cancel₀ hD1_ne (sub_eq_zero.mp hzero)
    refine ⟨⟨(1 - s) • a + s • b,
      (mem_openSegment_iff_lineMap _ _ _).mpr ⟨s, hs_mem, rfl⟩,
      (mem_openSegment_iff_lineMap _ _ _).mpr ⟨t, ht_mem, hseg_eq.symm⟩⟩, fun hcol ↦ ?_⟩
    have hcol3 : Collinear ℝ ({a, b, c} : Set _) :=
      hcol.subset (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
    have hnot_aff : ¬ AffineIndependent ℝ ![a, b, c] :=
      not_affineIndependent_of_collinear_fin3 hcol3
    have hD0 : D_abc = 0 := by
      by_contra hne
      exact hnot_aff (PaperLib.EuclideanSpace.orientationDet_ne_zero_iff_affineIndependent.mp hne)
    rw [hD0, zero_mul] at h1'
    exact lt_irrefl 0 h1'

end ProperSegmentCrossings

end SimpleGraph
