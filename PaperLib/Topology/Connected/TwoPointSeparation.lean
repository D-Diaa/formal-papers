module

public import PaperLib.Topology.Connected.PeanoContinuum
public import PaperLib.Topology.Connected.TopologicalTriod
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Topology.Circle.Loop

/-!
# Two-Point Separation Characterizations of Arcs and Simple Closed Curves

This module establishes the classical point-set topological characterizations of the unit interval
and the circle via cut-points and two-point separations on nondegenerate compact connected
Hausdorff second-countable spaces:

1. **Whyburn's characterization of the arc (Nadler Theorem 6.16)**: a compact, connected,
   Hausdorff, second-countable space `X` with distinct points `a ≠ b` is homeomorphic to
   `unitInterval` with endpoints `a` and `b` whenever every point `x ∈ X \ {a, b}` is a cut-point
   of `X` (`¬ IsConnected ({x}ᶜ : Set X)`).
2. **Third non-cut point corollary (Nadler Corollary 9.29)**: if `X` is a compact, connected,
   Hausdorff, second-countable space not homeomorphic to `unitInterval`, and `w ≠ z` satisfy
   `IsConnected ({w, z}ᶜ : Set X)`, then there exists a third non-cut point `y ∉ {w, z}` with
   `IsConnected ({y}ᶜ : Set X)`.
3. **Two-point separation characterization of arcs and simple closed curves (Nadler Theorem 9.31)**:
   every nondegenerate compact, connected, Hausdorff, second-countable space `X` in which every
   two-point complement `{x, y}ᶜ` (`x ≠ y`) is disconnected is homeomorphic either to
   `unitInterval` or to `Circle`.

## Main declarations

- `TopologicalSpace.exists_homeomorph_unitInterval_endpoints`,
  `TopologicalSpace.nonempty_homeomorph_unitInterval_of_forall_ne_not_isConnected_compl`,
  `TopologicalSpace.isArcBetween_univ_of_forall_ne_not_isConnected_compl`: Whyburn's
  characterization of the arc with prescribed endpoints.
- `TopologicalSpace.exists_not_isCutPoint_of_isConnected_compl_pair`: existence of a third non-cut
  point in a non-arc continuum having a pair with connected complement.
- `nonempty_homeomorph_unitInterval_or_circle_of_forall_pair_not_isConnected_compl` (in
  `TopologicalSpace`): two-point separation dichotomy characterizing arcs and simple closed
  curves.
- `TopologicalSpace.exists_homeomorph_unitInterval_endpoints_unitInterval`,
  `TopologicalSpace.nonempty_homeomorph_unitInterval_or_circle_unitInterval`,
  `TopologicalSpace.nonempty_homeomorph_unitInterval_or_circle_circle`,
  `TopologicalSpace.exists_not_isCutPoint_of_isConnected_compl_pair_topologicalTriod`: positive
  non-vacuity witnesses on `unitInterval`, `Circle`, and `TopologicalTriod`.

## References

- S. B. Nadler, Jr., *Continuum Theory: An Introduction*, Monographs and Textbooks in Pure and
  Applied Mathematics, Vol. 158, Marcel Dekker, 1992, Theorems 6.16 and 9.31, Corollary 9.29.
-/

open Set Topology Filter
open PaperLib.Topology

namespace TopologicalSpace

public section

section SeparationHelpers

variable {X : Type*} [TopologicalSpace X]

/-- Extract a separated bipartition `S = A ∪ B` into nonempty pieces from `¬ IsConnected S`. -/
private lemma exists_areSeparated_of_not_isConnected {S : Set X} (hSne : S.Nonempty)
    (hnot : ¬ IsConnected S) :
    ∃ A B : Set X, S = A ∪ B ∧ AreSeparated A B ∧ A.Nonempty ∧ B.Nonempty := by
  have hnot_pre : ¬ IsPreconnected S := fun hpre ↦ hnot ⟨hSne, hpre⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot_pre
  push Not at hnot_pre
  obtain ⟨F₁, F₂, hF₁c, hF₂c, hsub_F, hdisj_F, hnot1, hnot2⟩ := hnot_pre
  obtain ⟨x₂, hx₂S, hx₂n1⟩ := not_subset.mp hnot1
  obtain ⟨x₁, hx₁S, hx₁n2⟩ := not_subset.mp hnot2
  refine ⟨S ∩ F₁, S ∩ F₂, ?_, ?_,
    ⟨x₁, hx₁S, (hsub_F hx₁S).resolve_right hx₁n2⟩,
    ⟨x₂, hx₂S, (hsub_F hx₂S).resolve_left hx₂n1⟩⟩
  · ext z; simp only [mem_union, mem_inter_iff]
    exact ⟨fun hz ↦ (hsub_F hz).elim (fun h1 ↦ Or.inl ⟨hz, h1⟩) (fun h2 ↦ Or.inr ⟨hz, h2⟩),
      fun h ↦ h.elim And.left And.left⟩
  · refine ⟨Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_, Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
    · have hzF₁ : z ∈ F₁ := hF₁c.closure_subset_iff.mpr inter_subset_right hz1
      exact Set.eq_empty_iff_forall_notMem.mp hdisj_F z ⟨hz2.1, hzF₁, hz2.2⟩
    · have hzF₂ : z ∈ F₂ := hF₂c.closure_subset_iff.mpr inter_subset_right hz2
      exact Set.eq_empty_iff_forall_notMem.mp hdisj_F z ⟨hz1.1, hz1.2, hzF₂⟩

/-- If `S` and `C` are closed, `C ⊆ S`, and `S \ C = A ∪ B` with `AreSeparated A B`, then `C ∪ A`
is closed. -/
private lemma isClosed_union_of_areSeparated_sdiff {S C A B : Set X}
    (hSc : IsClosed S) (hCc : IsClosed C) (hCS : C ⊆ S)
    (hsdiff : S \ C = A ∪ B) (hsep : AreSeparated A B) :
    IsClosed (C ∪ A) := by
  have hCA_eq : C ∪ A = S ∩ (C ∪ closure A) := by
    ext x
    simp only [mem_union, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro (hxC | hxA)
      · exact ⟨hCS hxC, Or.inl hxC⟩
      · exact ⟨(hsdiff ▸ Or.inl hxA : x ∈ S \ C).1, Or.inr (subset_closure hxA)⟩
    · rintro ⟨hxS, hxC | hx_clA⟩
      · exact Or.inl hxC
      · by_cases hxC : x ∈ C
        · exact Or.inl hxC
        · rcases (hsdiff ▸ ⟨hxS, hxC⟩ : x ∈ A ∪ B) with hxA | hxB
          · exact Or.inr hxA
          · exact False.elim (Set.disjoint_left.mp hsep.1 hx_clA hxB)
  rw [hCA_eq]
  exact hSc.inter (hCc.union isClosed_closure)

/-- In a nontrivial connected space, `¬ (univ : Set X).IsCutPoint x` implies
`IsConnected ({x}ᶜ : Set X)`. -/
private lemma isConnected_compl_singleton_of_not_isCutPoint [ConnectedSpace X] [Nontrivial X]
    {x : X} (hnot : ¬ (univ : Set X).IsCutPoint x) : IsConnected ({x}ᶜ : Set X) := by
  rw [Set.isCutPoint_iff, ← compl_eq_univ_sdiff, not_and_or, not_and_or, not_not] at hnot
  rcases hnot with h | h | hpre
  · exact False.elim (h (mem_univ x))
  · exact False.elim (h isConnected_univ)
  · obtain ⟨y, hyx⟩ := exists_ne x
    exact ⟨⟨y, hyx⟩, hpre⟩

/-- `IsConnected ({x}ᶜ : Set X)` implies `¬ (univ : Set X).IsCutPoint x`. -/
private lemma not_isCutPoint_univ_of_isConnected_compl {x : X}
    (hconn : IsConnected ({x}ᶜ : Set X)) : ¬ (univ : Set X).IsCutPoint x := by
  rw [Set.isCutPoint_iff, ← compl_eq_univ_sdiff]
  exact fun h ↦ h.2.2 hconn.isPreconnected

end SeparationHelpers

section WhyburnArc

/-- Cantor's back-and-forth isomorphism for countable dense linear orders without endpoints. -/
private lemma exists_iso_ratIoo {α : Type*} [LinearOrder α] [Countable α] [Nonempty α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] :
    Nonempty (α ≃o ↥(Ioo (0 : ℚ) 1)) := by
  have : Nonempty ↥(Ioo (0 : ℚ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered ↥(Ioo (0 : ℚ) 1) := ⟨fun a b hab ↦
    ⟨⟨(a.1 + b.1) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩,
      by change a.1 < _; linarith [show a.1 < b.1 from hab],
      by change _ < b.1; linarith [show a.1 < b.1 from hab]⟩⟩
  have : NoMinOrder ↥(Ioo (0 : ℚ) 1) := ⟨fun a ↦
    ⟨⟨a.1 / 2, by linarith [a.2.1], by linarith [a.2.1, a.2.2]⟩,
      by change _ < a.1; linarith [a.2.1]⟩⟩
  have : NoMaxOrder ↥(Ioo (0 : ℚ) 1) := ⟨fun a ↦
    ⟨⟨(a.1 + 1) / 2, by linarith [a.2.1], by linarith [a.2.2]⟩,
      by change a.1 < _; linarith [a.2.2]⟩⟩
  exact Order.iso_of_countable_dense α ↥(Ioo (0 : ℚ) 1)

/-- Every interior cut-point `x ∉ {a, b}` in Whyburn's arc characterization separates `a` from `b`.
-/
private lemma exists_areSeparated_endpoints_of_not_isConnected_compl {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {a b : X} (hab : a ≠ b)
    (hcut : ∀ x : X, x ≠ a → x ≠ b → ¬ IsConnected ({x}ᶜ : Set X))
    {x : X} (hxa : x ≠ a) (hxb : x ≠ b) :
    ∃ A B : Set X, {x}ᶜ = A ∪ B ∧ AreSeparated A B ∧ a ∈ A ∧ b ∈ B := by
  have hx_ne : ({x}ᶜ : Set X).Nonempty := ⟨a, hxa.symm⟩
  obtain ⟨A, B, hsdiff, hsep, hAne, hBne⟩ :=
    exists_areSeparated_of_not_isConnected hx_ne (hcut x hxa hxb)
  have hsdiff' : (univ : Set X) \ {x} = A ∪ B := by
    rw [← compl_eq_univ_sdiff]; exact hsdiff
  have hend_in : ∀ {U V : Set X}, (univ : Set X) \ {x} = U ∪ V → AreSeparated U V →
      U.Nonempty → a ∈ U ∨ b ∈ U := by
    intro U V hUV hsepU hUne
    have hKU : IsContinuum ({x} ∪ U) :=
      IsContinuum.union_of_areSeparated_compl isContinuum_univ
        ⟨singleton_nonempty x, isCompact_singleton, isConnected_singleton⟩
        (subset_univ _) hUV hsepU
    have hKU_nt : ({x} ∪ U).Nontrivial := by
      obtain ⟨u, huU⟩ := hUne
      refine ⟨x, Or.inl rfl, u, Or.inr huU, fun hxu ↦ ?_⟩
      exact (hUV ▸ Or.inl huU : u ∈ (univ : Set X) \ {x}).2 hxu.symm
    obtain ⟨y, hyKU, hyx, hy_not_cut⟩ :=
      PaperLib.Topology.IsContinuum.exists_ne_and_not_isCutPoint hKU hKU_nt (Or.inl rfl)
    have hyU : y ∈ U := hyKU.resolve_left hyx
    have hy_notV : y ∉ V := fun hyV ↦ Set.disjoint_left.mp hsepU.disjoint hyU hyV
    have hKU_sdiff_conn : IsConnected (({x} ∪ U) \ {y}) := by
      rw [Set.isCutPoint_iff, not_and_or, not_and_or, not_not] at hy_not_cut
      rcases hy_not_cut with h | h | hpre
      · exact False.elim (h hyKU)
      · exact False.elim (h hKU.isConnected)
      · exact ⟨⟨x, Or.inl rfl, hyx.symm⟩, hpre⟩
    have hxV_conn : IsConnected ({x} ∪ V) :=
      IsConnected.union_of_areSeparated_compl_right isConnected_univ isConnected_singleton
        (subset_univ _) hUV hsepU
    have hunion_eq : (({x} ∪ U) \ {y}) ∪ ({x} ∪ V) = {y}ᶜ := by
      ext z
      simp only [mem_union, Set.mem_sdiff, mem_singleton_iff, mem_compl_iff]
      refine ⟨?_, ?_⟩
      · rintro (⟨_, hzy⟩ | (rfl | hzV))
        · exact hzy
        · exact hyx.symm
        · exact fun hzy ↦ hy_notV (hzy ▸ hzV)
      · intro hzy
        by_cases hzx : z = x
        · exact Or.inl ⟨Or.inl hzx, hzy⟩
        · rcases (hUV ▸ ⟨mem_univ z, hzx⟩ : z ∈ U ∪ V) with hzU | hzV
          · exact Or.inl ⟨Or.inr hzU, hzy⟩
          · exact Or.inr (Or.inr hzV)
    have hy_conn : IsConnected ({y}ᶜ : Set X) :=
      hunion_eq ▸ hKU_sdiff_conn.union ⟨x, ⟨Or.inl rfl, hyx.symm⟩, Or.inl rfl⟩ hxV_conn
    have hy_ab : y = a ∨ y = b := by
      by_contra hnot
      push Not at hnot
      exact hcut y hnot.1 hnot.2 hy_conn
    rcases hy_ab with rfl | rfl
    · exact Or.inl hyU
    · exact Or.inr hyU
  rcases hend_in hsdiff' hsep hAne with haA | hbA
  · rcases hend_in (hsdiff'.trans (union_comm A B)) hsep.symm hBne with haB | hbB
    · exact False.elim (Set.disjoint_left.mp hsep.disjoint haA haB)
    · exact ⟨A, B, hsdiff, hsep, haA, hbB⟩
  · rcases hend_in (hsdiff'.trans (union_comm A B)) hsep.symm hBne with haB | hbB
    · exact ⟨B, A, hsdiff.trans (union_comm A B), hsep.symm, haB, hbA⟩
    · exact False.elim (Set.disjoint_left.mp hsep.disjoint hbA hbB)

/-- Given a compact, connected, second-countable linear order `(X, ≤)` in the order topology with
bottom `a < b` top, construct an order isomorphism `X ≃o unitInterval` sending `a ↦ 0`, `b ↦ 1`. -/
private lemma exists_orderIso_unitInterval_of_orderTopology {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [SecondCountableTopology X]
    [LinearOrder X] [OrderTopology X] {a b : X} (hab : a < b)
    (hbot : ∀ x : X, a ≤ x) (htop : ∀ x : X, x ≤ b) :
    ∃ e : X ≃o unitInterval, e a = 0 ∧ e b = 1 := by
  have : DenselyOrdered X := ⟨by
    intro x y hxy
    by_contra hno
    push Not at hno
    have hIic_eq : Iic x = Iio y := by
      ext z
      simp only [mem_Iic, mem_Iio]
      exact ⟨fun hzx ↦ lt_of_le_of_lt hzx hxy, fun hzy ↦ le_of_not_gt fun hxz ↦
        not_le_of_gt hzy (hno z hxz)⟩
    have hclopen : IsClopen (Iic x) := ⟨isClosed_Iic, hIic_eq ▸ isOpen_Iio⟩
    have huniv : Iic x = univ := hclopen.eq_univ ⟨x, le_rfl⟩
    exact not_lt_of_ge (by change y ∈ Iic x; rw [huniv]; exact mem_univ y) hxy⟩
  obtain ⟨S, hScnt, hSdense⟩ := TopologicalSpace.exists_countable_dense X
  let D : Set X := S ∩ Ioo a b
  have hD_cnt : Countable ↥D := (hScnt.mono inter_subset_left).to_subtype
  have hD_btwn : ∀ x y : X, x < y → ∃ d : ↥D, x < d.1 ∧ d.1 < y := by
    intro x y hxy
    obtain ⟨u, hxu, huy⟩ := exists_between hxy
    obtain ⟨v, huv, hvy⟩ := exists_between huy
    obtain ⟨w, huw, hwv⟩ := exists_between huv
    obtain ⟨d, hd_mem⟩ := hSdense.inter_open_nonempty (Ioo u v) isOpen_Ioo ⟨w, huw, hwv⟩
    have hd_oo : u < d ∧ d < v := hd_mem.1
    have hda : a < d := (hbot x).trans_lt (hxu.trans hd_oo.1)
    have hdb : d < b := (hd_oo.2.trans hvy).trans_le (htop y)
    exact ⟨⟨d, hd_mem.2, hda, hdb⟩, hxu.trans hd_oo.1, hd_oo.2.trans hvy⟩
  have hD_dense : Dense D := by
    intro x
    rw [mem_closure_iff]
    intro V hVo hxV
    rcases eq_or_lt_of_le (hbot x) with rfl | hax
    · have hne_oo : (V ∩ Ioo a b).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have ha_eq : ({a} : Set X) = V \ {b} := by
          ext z
          simp only [mem_singleton_iff, Set.mem_sdiff]
          refine ⟨fun hza ↦ ⟨hza ▸ hxV, hza ▸ hab.ne⟩, fun ⟨hzV, hzb⟩ ↦ ?_⟩
          rcases eq_or_lt_of_le (hbot z) with rfl | haz
          · rfl
          · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hempty z
              ⟨hzV, haz, lt_of_le_of_ne (htop z) hzb⟩)
        have ha_open : IsOpen ({a} : Set X) := ha_eq ▸ hVo.sdiff isClosed_singleton
        have huniv : ({a} : Set X) = univ :=
          IsClopen.eq_univ ⟨isClosed_singleton, ha_open⟩ (singleton_nonempty a)
        exact hab.ne (huniv ▸ mem_univ b).symm
      obtain ⟨d, hd_mem⟩ := hSdense.inter_open_nonempty (V ∩ Ioo a b) (hVo.inter isOpen_Ioo) hne_oo
      exact ⟨d, hd_mem.1.1, hd_mem.2, hd_mem.1.2⟩
    rcases eq_or_lt_of_le (htop x) with hxb_eq | hxb
    · have hne_oo : (V ∩ Ioo a b).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hb_eq : ({b} : Set X) = V \ {a} := by
          ext z
          simp only [mem_singleton_iff, Set.mem_sdiff]
          refine ⟨fun hzb ↦ ⟨hzb ▸ (hxb_eq ▸ hxV), hzb ▸ hab.ne'⟩, fun ⟨hzV, hza⟩ ↦ ?_⟩
          rcases eq_or_lt_of_le (htop z) with hzb_eq | hzb
          · exact hzb_eq
          · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hempty z
              ⟨hzV, lt_of_le_of_ne (hbot z) (fun h ↦ hza h.symm), hzb⟩)
        have hb_open : IsOpen ({b} : Set X) := hb_eq ▸ hVo.sdiff isClosed_singleton
        have huniv : ({b} : Set X) = univ :=
          IsClopen.eq_univ ⟨isClosed_singleton, hb_open⟩ (singleton_nonempty b)
        have ha_mem : a ∈ ({b} : Set X) := by rw [huniv]; exact mem_univ a
        exact hab.ne (mem_singleton_iff.mp ha_mem)
      obtain ⟨d, hd_mem⟩ := hSdense.inter_open_nonempty (V ∩ Ioo a b) (hVo.inter isOpen_Ioo) hne_oo
      exact ⟨d, hd_mem.1.1, hd_mem.2, hd_mem.1.2⟩
    obtain ⟨d, hd_mem⟩ :=
      hSdense.inter_open_nonempty (V ∩ Ioo a b) (hVo.inter isOpen_Ioo) ⟨x, hxV, hax, hxb⟩
    exact ⟨d, hd_mem.1.1, hd_mem.2, hd_mem.1.2⟩
  have : Countable ↥D := hD_cnt
  have : Nonempty ↥D := let ⟨d, _, _⟩ := hD_btwn a b hab; ⟨d⟩
  have : DenselyOrdered ↥D := ⟨fun d₁ d₂ hlt ↦
    let ⟨d, h1, h2⟩ := hD_btwn d₁.1 d₂.1 hlt; ⟨d, h1, h2⟩⟩
  have : NoMinOrder ↥D := ⟨fun d ↦
    let ⟨d', _, h2⟩ := hD_btwn a d.1 d.2.2.1; ⟨d', h2⟩⟩
  have : NoMaxOrder ↥D := ⟨fun d ↦
    let ⟨d', h1, _⟩ := hD_btwn d.1 b d.2.2.2; ⟨d', h1⟩⟩
  obtain ⟨iso⟩ := exists_iso_ratIoo (α := ↥D)
  let f : ↥D → ℝ := fun d ↦ ((iso d).1 : ℝ)
  have hf_strict : StrictMono f := fun d₁ d₂ h ↦ by
    dsimp only [f]; exact_mod_cast (iso.strictMono h : (iso d₁).1 < (iso d₂).1)
  have hf_pos : ∀ d : ↥D, 0 < f d := fun d ↦ by dsimp only [f]; exact_mod_cast (iso d).2.1
  have hf_lt_one : ∀ d : ↥D, f d < 1 := fun d ↦ by dsimp only [f]; exact_mod_cast (iso d).2.2
  let cutSet : X → Set ℝ := fun x ↦ insert (0 : ℝ) (f '' {d : ↥D | d.1 ≤ x})
  let φR : X → ℝ := fun x ↦ sSup (cutSet x)
  have hcut_bdd : ∀ x : X, BddAbove (cutSet x) := fun _ ↦ ⟨1, by
    rintro r (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact (hf_lt_one d).le⟩
  have hφR_mem : ∀ x : X, φR x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_csSup (hcut_bdd x) (mem_insert 0 _),
      csSup_le (insert_nonempty 0 _) (by
        rintro r (rfl | ⟨d, -, rfl⟩)
        · exact zero_le_one
        · exact (hf_lt_one d).le)⟩
  let φ : X → unitInterval := fun x ↦ ⟨φR x, hφR_mem x⟩
  have hφ_a : φ a = 0 := by
    apply Subtype.ext
    change φR a = 0
    have hcut : cutSet a = {0} := by
      ext r
      simp only [cutSet, mem_insert_iff, mem_image, mem_ofPred_eq, mem_singleton_iff,
        or_iff_left_iff_imp]
      rintro ⟨d, hd, _⟩
      exact absurd hd d.2.2.1.not_ge
    rw [show φR a = sSup (cutSet a) from rfl, hcut, csSup_singleton]
  have hφ_b : φ b = 1 := by
    apply Subtype.ext
    refine le_antisymm (hφR_mem b).2 ?_
    refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨q, hmq, hq1⟩ := exists_rat_btwn (max_lt hr zero_lt_one)
    let d : ↥D := iso.symm ⟨q, by exact_mod_cast (le_max_right r 0).trans_lt hmq,
      Rat.cast_lt.mp (hq1.trans_eq Rat.cast_one.symm)⟩
    have hfd : f d = (q : ℝ) := by simp [f, d]
    exact ((le_max_left r 0).trans_lt hmq).trans_le
      (hfd ▸ le_csSup (hcut_bdd b) (Or.inr ⟨d, d.2.2.2.le, rfl⟩))
  have hφ_strict : StrictMono φ := by
    intro x y hxy
    rw [← Subtype.coe_lt_coe]
    obtain ⟨d₁, hx₁, h₁y⟩ := hD_btwn x y hxy
    obtain ⟨d₂, h₁₂, h₂y⟩ := hD_btwn d₁.1 y h₁y
    have hle₁ : φR x ≤ f d₁ := csSup_le (insert_nonempty 0 _) (by
      rintro r (rfl | ⟨d, hd, rfl⟩)
      · exact (hf_pos d₁).le
      · exact (hf_strict (Subtype.coe_lt_coe.mp (hd.trans_lt hx₁))).le)
    have hle₂ : f d₂ ≤ φR y := le_csSup (hcut_bdd y) (Or.inr ⟨d₂, h₂y.le, rfl⟩)
    exact (hle₁.trans_lt (hf_strict h₁₂)).trans_le hle₂
  have hφ_surj : Function.Surjective φ := by
    intro r
    rcases eq_or_lt_of_le r.2.1 with hr0 | hr0
    · exact ⟨a, hφ_a.trans (Subtype.ext hr0)⟩
    rcases eq_or_lt_of_le r.2.2 with hr1 | hr1
    · exact ⟨b, hφ_b.trans (Subtype.ext hr1.symm)⟩
    let L₀ : Set X := {x : X | ∃ d : ↥D, d.1 = x ∧ f d ≤ (r : ℝ)}
    let U₀ : Set X := {x : X | ∃ d : ↥D, d.1 = x ∧ (r : ℝ) ≤ f d}
    have hL₀_ne : L₀.Nonempty := by
      obtain ⟨q, h0q, hqr⟩ := exists_rat_btwn hr0
      let d : ↥D := iso.symm ⟨q, by exact_mod_cast h0q, by exact_mod_cast hqr.trans hr1⟩
      exact ⟨d.1, d, rfl, by simpa [f, d] using hqr.le⟩
    have hU₀_ne : U₀.Nonempty := by
      obtain ⟨q, hrq, hq1⟩ := exists_rat_btwn hr1
      let d : ↥D := iso.symm ⟨q, by exact_mod_cast hr0.trans hrq, by exact_mod_cast hq1⟩
      exact ⟨d.1, d, rfl, by simpa [f, d] using hrq.le⟩
    have hcov : closure L₀ ∪ closure U₀ = univ := by
      rw [← closure_union]
      refine Dense.closure_eq (hD_dense.mono ?_)
      rintro x hxD
      rcases le_total (f ⟨x, hxD⟩) (r : ℝ) with hle | hge
      · exact Or.inl ⟨⟨x, hxD⟩, rfl, hle⟩
      · exact Or.inr ⟨⟨x, hxD⟩, rfl, hge⟩
    have hinter_ne : (closure L₀ ∩ closure U₀).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp isConnected_univ.isPreconnected
          (closure L₀) (closure U₀) isClosed_closure isClosed_closure
          (univ_subset_iff.mpr hcov) (by rw [univ_inter]; exact hempty) with hsubL | hsubU
      · obtain ⟨u, huU⟩ := hU₀_ne
        exact Set.eq_empty_iff_forall_notMem.mp hempty u ⟨hsubL (mem_univ u), subset_closure huU⟩
      · obtain ⟨l, hlL⟩ := hL₀_ne
        exact Set.eq_empty_iff_forall_notMem.mp hempty l ⟨subset_closure hlL, hsubU (mem_univ l)⟩
    obtain ⟨s, hsL, hsU⟩ := hinter_ne
    have hle_s : ∀ d : ↥D, f d ≤ (r : ℝ) → d.1 ≤ s := by
      intro d hfd
      by_contra hlt
      push Not at hlt
      obtain ⟨y, hy_lt, d', rfl, hd'r⟩ := mem_closure_iff.mp hsU (Iio d.1) isOpen_Iio hlt
      have hdd' : f d' < f d := hf_strict (Subtype.coe_lt_coe.mp hy_lt)
      linarith
    have hs_le : ∀ d : ↥D, (r : ℝ) ≤ f d → s ≤ d.1 := by
      intro d hfd
      by_contra hlt
      push Not at hlt
      obtain ⟨y, hy_gt, d', rfl, hd'r⟩ := mem_closure_iff.mp hsL (Ioi d.1) isOpen_Ioi hlt
      have hdd' : f d < f d' := hf_strict (Subtype.coe_lt_coe.mp hy_gt)
      linarith
    refine ⟨s, Subtype.ext (le_antisymm ?_ ?_)⟩
    · refine csSup_le (insert_nonempty 0 _) ?_
      rintro y (rfl | ⟨d, hd, rfl⟩)
      · exact r.2.1
      · by_contra hgt
        push Not at hgt
        obtain ⟨q, hrq, hqf⟩ := exists_rat_btwn hgt
        let d₀ : ↥D := iso.symm ⟨q, by exact_mod_cast hr0.trans hrq,
          by exact_mod_cast hqf.trans (hf_lt_one d)⟩
        have hfd₀ : f d₀ = (q : ℝ) := by simp [f, d₀]
        have hd₀_lt : d₀ < d := hf_strict.lt_iff_lt.mp (hfd₀.symm ▸ hqf)
        exact not_lt_of_ge (hd.trans (hs_le d₀ (hfd₀.symm ▸ hrq.le))) hd₀_lt
    · refine le_of_forall_lt fun r' hr' ↦ ?_
      obtain ⟨q, hmq, hqr⟩ := exists_rat_btwn (max_lt hr0 hr')
      let d : ↥D := iso.symm ⟨q, by exact_mod_cast (le_max_left 0 r').trans_lt hmq,
        by exact_mod_cast hqr.trans hr1⟩
      have hfd : f d = (q : ℝ) := by simp [f, d]
      exact ((le_max_right 0 r').trans_lt hmq).trans_le
        (hfd ▸ le_csSup (hcut_bdd s) (Or.inr ⟨d, hle_s d (hfd.symm ▸ hqr.le), rfl⟩))
  exact ⟨{ toEquiv := Equiv.ofBijective φ ⟨hφ_strict.injective, hφ_surj⟩
           map_rel_iff' := hφ_strict.le_iff_le }, hφ_a, hφ_b⟩

/-- **Whyburn's characterization of the arc (Nadler Theorem 6.16)**: if `X` is a compact,
connected, Hausdorff, second-countable space and `a ≠ b` in `X` satisfy that every point
`x ∈ X \ {a, b}` has disconnected complement `{x}ᶜ`, then there exists a homeomorphism
`φ : unitInterval ≃ₜ X` with `φ 0 = a` and `φ 1 = b`. -/
theorem exists_homeomorph_unitInterval_endpoints {X : Type*} [t₁ : TopologicalSpace X]
    [hc : CompactSpace X] [hconn : ConnectedSpace X] [ht2 : T2Space X]
    [hsc : SecondCountableTopology X] {a b : X} (hab : a ≠ b)
    (hcut : ∀ x : X, x ≠ a → x ≠ b → ¬ IsConnected ({x}ᶜ : Set X)) :
    ∃ φ : unitInterval ≃ₜ X, φ 0 = a ∧ φ 1 = b := by
  have hsep_all : ∀ x : X, ∃ A B : Set X,
      {x}ᶜ = A ∪ B ∧ AreSeparated A B ∧ (x ≠ a → a ∈ A) ∧ (x ≠ b → b ∈ B) := by
    intro x
    by_cases hxa : x = a
    · rw [hxa]
      refine ⟨∅, {a}ᶜ, (empty_union _).symm, ⟨by simp, by simp⟩,
        fun h ↦ absurd rfl h, fun _ ↦ hab.symm⟩
    · by_cases hxb : x = b
      · rw [hxb]
        refine ⟨{b}ᶜ, ∅, (union_empty _).symm, ⟨by simp, by simp⟩,
          fun _ ↦ hab, fun h ↦ absurd rfl h⟩
      · obtain ⟨A, B, hsdiff, hsep, haA, hbB⟩ :=
          exists_areSeparated_endpoints_of_not_isConnected_compl hab hcut hxa hxb
        exact ⟨A, B, hsdiff, hsep, fun _ ↦ haA, fun _ ↦ hbB⟩
  choose A B hAB_eq hAB_sep haA hbB using hsep_all
  have hAB_sdiff : ∀ x : X, (univ : Set X) \ {x} = A x ∪ B x := fun x ↦ by
    rw [← compl_eq_univ_sdiff]; exact hAB_eq x
  have hA_conn : ∀ x : X, IsConnected ({x} ∪ A x) := fun x ↦
    IsConnected.union_of_areSeparated_compl isConnected_univ isConnected_singleton
      (subset_univ _) (hAB_sdiff x) (hAB_sep x)
  have hB_conn : ∀ x : X, IsConnected ({x} ∪ B x) := fun x ↦
    IsConnected.union_of_areSeparated_compl_right isConnected_univ isConnected_singleton
      (subset_univ _) (hAB_sdiff x) (hAB_sep x)
  have hB_sub_B : ∀ {x y : X}, y ∈ A x → {x} ∪ B x ⊆ B y := by
    intro x y hyA
    have hyx : y ≠ x := fun hyx ↦ (hAB_eq x ▸ Or.inl hyA : y ∈ ({x}ᶜ : Set X)) hyx
    have hy_notBx : y ∉ B x := fun hyBx ↦ Set.disjoint_left.mp (hAB_sep x).disjoint hyA hyBx
    have hsub_yc : {x} ∪ B x ⊆ A y ∪ B y := by
      rw [← hAB_eq y]
      rintro z (rfl | hzBx)
      · exact hyx.symm
      · exact fun hzy ↦ hy_notBx (hzy ▸ hzBx)
    rcases IsConnected.subset_or_subset_of_areSeparated (hB_conn x) (hAB_sep y) hsub_yc with
      h1 | h2
    · exfalso
      by_cases hxb : x = b
      · rw [hxb] at h1 hyx
        exact Set.disjoint_left.mp (hAB_sep y).disjoint (h1 (Or.inl rfl)) (hbB y hyx)
      · have hb_Ay : b ∈ A y := h1 (Or.inr (hbB x hxb))
        by_cases hyb : y = b
        · rw [hyb] at hb_Ay
          exact (hAB_eq b ▸ Or.inl hb_Ay : b ∈ ({b}ᶜ : Set X)) rfl
        · exact Set.disjoint_left.mp (hAB_sep y).disjoint hb_Ay (hbB y hyb)
    · exact h2
  have hA_sub_A : ∀ {x y : X}, y ∈ B x → {x} ∪ A x ⊆ A y := by
    intro x y hyB
    have hyx : y ≠ x := fun hyx ↦ (hAB_eq x ▸ Or.inr hyB : y ∈ ({x}ᶜ : Set X)) hyx
    have hy_notAx : y ∉ A x := fun hyAx ↦ Set.disjoint_left.mp (hAB_sep x).disjoint hyAx hyB
    have hsub_yc : {x} ∪ A x ⊆ A y ∪ B y := by
      rw [← hAB_eq y]
      rintro z (rfl | hzAx)
      · exact hyx.symm
      · exact fun hzy ↦ hy_notAx (hzy ▸ hzAx)
    rcases IsConnected.subset_or_subset_of_areSeparated (hA_conn x) (hAB_sep y) hsub_yc with
      h1 | h2
    · exact h1
    · exfalso
      by_cases hxa : x = a
      · rw [hxa] at h2 hyx
        exact Set.disjoint_left.mp (hAB_sep y).disjoint (haA y hyx) (h2 (Or.inl rfl))
      · have ha_By : a ∈ B y := h2 (Or.inr (haA x hxa))
        by_cases hya : y = a
        · rw [hya] at ha_By
          exact (hAB_eq a ▸ Or.inr ha_By : a ∈ ({a}ᶜ : Set X)) rfl
        · exact Set.disjoint_left.mp (hAB_sep y).disjoint (haA y hya) ha_By
  have hAy_iff_Bx : ∀ {x y : X}, x ≠ y → (y ∈ A x ↔ x ∈ B y) := by
    intro x y hxy
    refine ⟨fun hyA ↦ hB_sub_B hyA (Or.inl rfl), fun hxB ↦ ?_⟩
    rcases (hAB_eq x ▸ hxy.symm : y ∈ A x ∪ B x) with hyA | hyB
    · exact hyA
    · exact False.elim (Set.disjoint_left.mp (hAB_sep y).disjoint (hA_sub_A hyB (Or.inl rfl)) hxB)
  have hA_trans : ∀ {x y z : X}, z ∈ A y → y ∈ A x → z ∈ A x := by
    intro x y z hzy hyx
    have hsub := hB_sub_B hyx
    have hzy_ne : z ≠ y := fun h ↦ (hAB_eq y ▸ Or.inl hzy : z ∈ ({y}ᶜ : Set X)) h
    have hzx_ne : z ≠ x := fun h ↦ hzy_ne
      (False.elim (Set.disjoint_left.mp (hAB_sep y).disjoint hzy (h ▸ hsub (Or.inl rfl))))
    rcases (hAB_eq x ▸ hzx_ne : z ∈ A x ∪ B x) with hzA | hzB
    · exact hzA
    · exact False.elim (Set.disjoint_left.mp (hAB_sep y).disjoint hzy (hsub (Or.inr hzB)))
  have hA_open : ∀ y : X, @IsOpen X t₁ (A y) := by
    intro y
    have hcl : @IsClosed X t₁ ({y} ∪ B y) :=
      isClosed_union_of_areSeparated_sdiff isClosed_univ isClosed_singleton
        (subset_univ _) ((hAB_sdiff y).trans (union_comm (A y) (B y))) (hAB_sep y).symm
    have hcompl : ({y} ∪ B y)ᶜ = A y := by
      ext z; simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
      refine ⟨fun ⟨hzy, hzB⟩ ↦ (hAB_eq y ▸ hzy : z ∈ A y ∪ B y).resolve_right hzB,
        fun hzA ↦ ⟨fun hzy ↦ (hAB_eq y ▸ Or.inl hzA : z ∈ ({y}ᶜ : Set X)) hzy,
          fun hzB ↦ Set.disjoint_left.mp (hAB_sep y).disjoint hzA hzB⟩⟩
    exact hcompl ▸ hcl.isOpen_compl
  have hB_open : ∀ y : X, @IsOpen X t₁ (B y) := by
    intro y
    have hcl : @IsClosed X t₁ ({y} ∪ A y) :=
      isClosed_union_of_areSeparated_sdiff isClosed_univ isClosed_singleton
        (subset_univ _) (hAB_sdiff y) (hAB_sep y)
    have hcompl : ({y} ∪ A y)ᶜ = B y := by
      ext z; simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
      refine ⟨fun ⟨hzy, hzA⟩ ↦ (hAB_eq y ▸ hzy : z ∈ A y ∪ B y).resolve_left hzA,
        fun hzB ↦ ⟨fun hzy ↦ (hAB_eq y ▸ Or.inr hzB : z ∈ ({y}ᶜ : Set X)) hzy,
          fun hzA ↦ Set.disjoint_left.mp (hAB_sep y).disjoint hzA hzB⟩⟩
    exact hcompl ▸ hcl.isOpen_compl
  let instLO : LinearOrder X :=
    { le := fun x y ↦ x = y ∨ x ∈ A y
      lt := fun x y ↦ x ∈ A y
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := by
        rintro x y z (rfl | hxy) hyz
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · exact Or.inr (hA_trans hxy hyz)
      lt_iff_le_not_ge := by
        intro x y
        refine ⟨fun hxy ↦ ⟨Or.inr hxy, ?_⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
        · rintro (rfl | hyx)
          · exact (hAB_eq y ▸ Or.inl hxy : y ∈ ({y}ᶜ : Set X)) rfl
          · have hxy' : x ≠ y := fun h ↦ (hAB_eq y ▸ Or.inl hxy : x ∈ ({y}ᶜ : Set X)) h
            exact Set.disjoint_left.mp (hAB_sep y).disjoint hxy ((hAy_iff_Bx hxy').mp hyx)
        · rcases hle with rfl | hxy
          · exact False.elim (hnot (Or.inl rfl))
          · exact hxy
      le_antisymm := by
        rintro x y (rfl | hxy) hyx
        · rfl
        · rcases hyx with rfl | hyx
          · rfl
          · have hxy' : x ≠ y := fun h ↦ (hAB_eq y ▸ Or.inl hxy : x ∈ ({y}ᶜ : Set X)) h
            exact False.elim (Set.disjoint_left.mp (hAB_sep y).disjoint hxy
              ((hAy_iff_Bx hxy').mp hyx))
      le_total := by
        intro x y
        by_cases hxy : x = y
        · exact Or.inl (Or.inl hxy)
        · rcases (hAB_eq y ▸ hxy : x ∈ A y ∪ B y) with hxA | hxB
          · exact Or.inl (Or.inr hxA)
          · exact Or.inr (Or.inr ((hAy_iff_Bx hxy).mpr hxB))
      toDecidableLE := Classical.decRel _ }
  have ht_eq : t₁ = TopologicalSpace.generateFrom
      {s : Set X | ∃ y : X, s = @Ioi X instLO.toPreorder y ∨
        s = @Iio X instLO.toPreorder y} := by
    let S_gen : Set (Set X) :=
      {s : Set X | ∃ y : X, s = @Ioi X instLO.toPreorder y ∨
        s = @Iio X instLO.toPreorder y}
    let t₂ := TopologicalSpace.generateFrom S_gen
    have hIio_eq : ∀ y : X, @Iio X instLO.toPreorder y = A y := fun _ ↦ rfl
    have hIoi_eq : ∀ y : X, @Ioi X instLO.toPreorder y = B y := by
      intro y; ext x; change y ∈ A x ↔ x ∈ B y
      by_cases hxy : x = y
      · rw [hxy]
        exact ⟨fun h ↦ False.elim ((hAB_eq y ▸ Or.inl h : y ∈ ({y}ᶜ : Set X)) rfl),
          fun h ↦ False.elim ((hAB_eq y ▸ Or.inr h : y ∈ ({y}ᶜ : Set X)) rfl)⟩
      · exact hAy_iff_Bx hxy
    have ht₁_le : t₁ ≤ t₂ :=
      le_generateFrom fun s hs ↦ by
        rcases hs with ⟨y, rfl | rfl⟩
        · rw [hIoi_eq]; exact hB_open y
        · rw [hIio_eq]; exact hA_open y
    have hT2_t₂ : @T2Space X t₂ := by
      refine @T2Space.mk X t₂ fun x y hxy ↦ ?_
      have hopen_ioi : ∀ z : X, @IsOpen X t₂ (@Ioi X instLO.toPreorder z) := fun z ↦
        @isOpen_generateFrom_of_mem X _ _ ⟨z, Or.inl rfl⟩
      have hopen_iio : ∀ z : X, @IsOpen X t₂ (@Iio X instLO.toPreorder z) := fun z ↦
        @isOpen_generateFrom_of_mem X _ _ ⟨z, Or.inr rfl⟩
      rcases @lt_or_gt_of_ne X instLO x y hxy with hlt | hgt
      · by_cases hmid : ∃ z : X, instLO.lt x z ∧ instLO.lt z y
        · obtain ⟨z, hxz, hzy⟩ := hmid
          exact ⟨@Iio X instLO.toPreorder z, @Ioi X instLO.toPreorder z,
            hopen_iio z, hopen_ioi z, hxz, hzy,
            Set.disjoint_left.mpr fun _ hw1 hw2 ↦ @lt_asymm X instLO.toPreorder _ _ hw1 hw2⟩
        · exact ⟨@Iio X instLO.toPreorder y, @Ioi X instLO.toPreorder x,
            hopen_iio y, hopen_ioi x, hlt, hlt,
            Set.disjoint_left.mpr fun w hwy hxw ↦ hmid ⟨w, hxw, hwy⟩⟩
      · by_cases hmid : ∃ z : X, instLO.lt y z ∧ instLO.lt z x
        · obtain ⟨z, hyz, hzx⟩ := hmid
          exact ⟨@Ioi X instLO.toPreorder z, @Iio X instLO.toPreorder z,
            hopen_ioi z, hopen_iio z, hzx, hyz,
            Set.disjoint_left.mpr fun _ hw1 hw2 ↦ @lt_asymm X instLO.toPreorder _ _ hw2 hw1⟩
        · exact ⟨@Ioi X instLO.toPreorder y, @Iio X instLO.toPreorder x,
            hopen_ioi y, hopen_iio x, hgt, hgt,
            Set.disjoint_left.mpr fun w hyw hwx ↦ hmid ⟨w, hyw, hwx⟩⟩
    refine TopologicalSpace.ext_iff.mpr fun s ↦ ⟨fun hs₁ ↦ ?_, fun hs₂ ↦ ht₁_le s hs₂⟩
    have hcomp₁ : @IsCompact X t₁ sᶜ :=
      @IsClosed.isCompact X t₁ sᶜ hc ((@isClosed_compl_iff X t₁ s).mpr hs₁)
    have hcomp₂ : @IsCompact X t₂ sᶜ := by
      simpa using @IsCompact.image X X t₁ t₂ sᶜ id hcomp₁ (continuous_id_iff_le.mpr ht₁_le)
    exact (@isClosed_compl_iff X t₂ s).mp (@IsCompact.isClosed X t₂ hT2_t₂ sᶜ hcomp₂)
  have hOT : @OrderTopology X t₁ instLO.toPreorder := ⟨ht_eq⟩
  obtain ⟨e, hea, heb⟩ := @exists_orderIso_unitInterval_of_orderTopology X t₁ hconn hsc instLO
    hOT a b (haA b hab.symm)
    (fun x ↦ if hxa : x = a then Or.inl hxa.symm else Or.inr (haA x hxa))
    (fun x ↦ if hxb : x = b then Or.inl hxb
      else Or.inr ((hAy_iff_Bx (Ne.symm hxb)).mpr (hbB x hxb)))
  let ψ : unitInterval ≃ₜ X :=
    (@OrderIso.toHomeomorph X unitInterval instLO.toPreorder _ t₁ _ hOT _ e).symm
  refine ⟨ψ, ?_, ?_⟩
  · change e.symm 0 = a; rw [← hea, e.symm_apply_apply]
  · change e.symm 1 = b; rw [← heb, e.symm_apply_apply]

/-- Nonemptiness corollary of Whyburn's arc characterization: any compact, connected, Hausdorff,
second-countable space `X` with two points `a ≠ b` separating all other points admits a
homeomorphism `unitInterval ≃ₜ X`. -/
theorem nonempty_homeomorph_unitInterval_of_forall_ne_not_isConnected_compl {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [SecondCountableTopology X] {a b : X} (hab : a ≠ b)
    (hcut : ∀ x : X, x ≠ a → x ≠ b → ¬ IsConnected ({x}ᶜ : Set X)) :
    Nonempty (unitInterval ≃ₜ X) :=
  let ⟨φ, _⟩ := exists_homeomorph_unitInterval_endpoints hab hcut
  ⟨φ⟩

/-- Embedded-arc form of Whyburn's arc characterization: under the hypotheses of
`exists_homeomorph_unitInterval_endpoints`, `Set.univ` is an arc between `a` and `b`. -/
theorem isArcBetween_univ_of_forall_ne_not_isConnected_compl {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] [T2Space X] [SecondCountableTopology X]
    {a b : X} (hab : a ≠ b)
    (hcut : ∀ x : X, x ≠ a → x ≠ b → ¬ IsConnected ({x}ᶜ : Set X)) :
    IsArcBetween (univ : Set X) a b := by
  obtain ⟨φ, h0, h1⟩ := exists_homeomorph_unitInterval_endpoints hab hcut
  exact ⟨φ, φ.isEmbedding, φ.surjective.range_eq, h0, h1⟩

end WhyburnArc

section ThirdNonCutPoint

/-- **Nadler Corollary 9.29 (third non-cut point)**: if `X` is a compact, connected, Hausdorff,
second-countable space not homeomorphic to `unitInterval` and `w ≠ z` satisfy
`IsConnected ({w, z}ᶜ : Set X)`, then there exists a third non-cut point `y ∉ {w, z}` with
`IsConnected ({y}ᶜ : Set X)`. -/
theorem exists_not_isCutPoint_of_isConnected_compl_pair {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] [T2Space X] [SecondCountableTopology X]
    (hnarc : ¬ Nonempty (unitInterval ≃ₜ X)) {w z : X} (hwz : w ≠ z)
    (hconn : IsConnected ({w, z}ᶜ : Set X)) :
    ∃ y : X, y ≠ w ∧ y ≠ z ∧ IsConnected ({y}ᶜ : Set X) := by
  obtain ⟨x₀, _⟩ := hconn.nonempty
  have : Nontrivial X := ⟨⟨w, z, hwz⟩⟩
  obtain ⟨a, b, hab, ha_conn, hb_conn⟩ := exists_two_not_isCutPoint X
  by_cases ha_eq : a = w ∨ a = z
  · by_cases hb_eq : b = w ∨ b = z
    · by_contra hno
      push Not at hno
      refine hnarc (nonempty_homeomorph_unitInterval_of_forall_ne_not_isConnected_compl hab ?_)
      intro x hxa hxb
      have hxw : x ≠ w := by
        rcases ha_eq with rfl | ha_z
        · exact hxa
        · rcases hb_eq with rfl | hb_z
          · exact hxb
          · exact False.elim (hab (ha_z.trans hb_z.symm))
      have hxz : x ≠ z := by
        rcases ha_eq with ha_w | rfl
        · rcases hb_eq with hb_w | rfl
          · exact False.elim (hab (ha_w.trans hb_w.symm))
          · exact hxb
        · exact hxa
      exact hno x hxw hxz
    · push Not at hb_eq
      exact ⟨b, hb_eq.1, hb_eq.2, hb_conn⟩
  · push Not at ha_eq
    exact ⟨a, ha_eq.1, ha_eq.2, ha_conn⟩

end ThirdNonCutPoint

section TwoPointSeparationClassification

/-- Case 1 of Nadler Theorem 9.31: if `X` is a nondegenerate compact, connected, Hausdorff,
second-countable space in which every two-point complement `{x, y}ᶜ` (`x ≠ y`) is disconnected,
and `X` possesses a cut-point `p`, then `X` is homeomorphic to `unitInterval`. -/
private lemma exists_homeomorph_unitInterval_of_has_cutPoint_and_pair_sep {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [SecondCountableTopology X] [Nontrivial X]
    (hpair : ∀ x y : X, x ≠ y → ¬ IsConnected ({x, y}ᶜ : Set X))
    {p : X} (hpcut : ¬ IsConnected ({p}ᶜ : Set X)) :
    Nonempty (unitInterval ≃ₜ X) := by
  obtain ⟨A, B, hp_sdiff, hp_sep, hAne, hBne⟩ :=
    exists_areSeparated_of_not_isConnected ⟨(exists_ne p).choose, (exists_ne p).choose_spec⟩ hpcut
  have hp_sdiff' : (univ : Set X) \ {p} = A ∪ B := by
    rw [← compl_eq_univ_sdiff]; exact hp_sdiff
  obtain ⟨a, haA, ha_not_cut⟩ :=
    PaperLib.Topology.IsContinuum.exists_not_isCutPoint_of_sdiff_singleton_eq_union
      isContinuum_univ (mem_univ p) hp_sdiff' hAne hp_sep
  obtain ⟨b, hbB, hb_not_cut⟩ :=
    PaperLib.Topology.IsContinuum.exists_not_isCutPoint_of_sdiff_singleton_eq_union
      isContinuum_univ (mem_univ p) (hp_sdiff'.trans (union_comm A B)) hBne hp_sep.symm
  have ha_conn : IsConnected ({a}ᶜ : Set X) :=
    isConnected_compl_singleton_of_not_isCutPoint ha_not_cut
  have hb_conn : IsConnected ({b}ᶜ : Set X) :=
    isConnected_compl_singleton_of_not_isCutPoint hb_not_cut
  have hab : a ≠ b := fun hab ↦ Set.disjoint_left.mp hp_sep.disjoint haA (hab ▸ hbB)
  refine nonempty_homeomorph_unitInterval_of_forall_ne_not_isConnected_compl hab ?_
  intro x hxa hxb hx_conn
  let x₁ : X := a
  let x₂ : X := x
  let x₃ : X := b
  have hx₁₂ : x₁ ≠ x₂ := hxa.symm
  have hx₁₃ : x₁ ≠ x₃ := hab
  have hx₂₃ : x₂ ≠ x₃ := hxb
  have h_wing_conn : ∀ {u v : X} {U V : Set X}, u ≠ v → IsConnected ({u}ᶜ : Set X) →
      IsConnected ({v}ᶜ : Set X) → {u, v}ᶜ = U ∪ V → AreSeparated U V → U.Nonempty →
      IsConnected ({v} ∪ U) ∧ IsConnected ({u} ∪ U) ∧ IsConnected ({u, v} ∪ U) := by
    intro u v U V huv hu_conn hv_conn huv_sdiff hUV hUne
    have h1 : IsConnected ({v} ∪ U) := by
      have hs : ({u}ᶜ : Set X) \ {v} = U ∪ V := by
        rw [← huv_sdiff]; ext z; simp [mem_compl_iff]
      exact IsConnected.union_of_areSeparated_compl hu_conn isConnected_singleton
        (singleton_subset_iff.mpr huv.symm) hs hUV
    have h2 : IsConnected ({u} ∪ U) := by
      have hs : ({v}ᶜ : Set X) \ {u} = U ∪ V := by
        rw [← huv_sdiff]; ext z; simp [mem_compl_iff, and_comm]
      exact IsConnected.union_of_areSeparated_compl hv_conn isConnected_singleton
        (singleton_subset_iff.mpr huv) hs hUV
    obtain ⟨u₀, hu₀⟩ := hUne
    have hunion : ({u} ∪ U) ∪ ({v} ∪ U) = {u, v} ∪ U := by
      ext z; simp [mem_union]; tauto
    exact ⟨h1, h2, hunion ▸ h2.union ⟨u₀, Or.inr hu₀, Or.inr hu₀⟩ h1⟩
  obtain ⟨U₁₂, V₁₂, hs₁₂, hsep₁₂, hU₁₂_ne, _, hx₃_V₁₂⟩ :
      ∃ U V : Set X, {x₁, x₂}ᶜ = U ∪ V ∧ AreSeparated U V ∧ U.Nonempty ∧ V.Nonempty ∧
        x₃ ∈ V := by
    obtain ⟨A₀, B₀, hs, hsep, hAne₀, hBne₀⟩ :=
      exists_areSeparated_of_not_isConnected ⟨x₃, by simp [hx₁₃.symm, hx₂₃.symm]⟩
        (hpair x₁ x₂ hx₁₂)
    rcases (hs ▸ (by simp [hx₁₃.symm, hx₂₃.symm] : x₃ ∈ ({x₁, x₂}ᶜ : Set X)) :
        x₃ ∈ A₀ ∪ B₀) with hx₃A | hx₃B
    · exact ⟨B₀, A₀, hs.trans (union_comm A₀ B₀), hsep.symm, hBne₀, hAne₀, hx₃A⟩
    · exact ⟨A₀, B₀, hs, hsep, hAne₀, hBne₀, hx₃B⟩
  obtain ⟨hx₂U₁₂_conn, hx₁U₁₂_conn, hM₁₂_conn⟩ :=
    h_wing_conn hx₁₂ ha_conn hx_conn hs₁₂ hsep₁₂ hU₁₂_ne
  obtain ⟨U₁₃, V₁₃, hs₁₃, hsep₁₃, hU₁₃_ne, _, hsub_V₁₃⟩ :
      ∃ U V : Set X, {x₁, x₃}ᶜ = U ∪ V ∧ AreSeparated U V ∧ U.Nonempty ∧ V.Nonempty ∧
        {x₂} ∪ U₁₂ ⊆ V := by
    obtain ⟨A₀, B₀, hs, hsep, hAne₀, hBne₀⟩ :=
      exists_areSeparated_of_not_isConnected ⟨x₂, by simp [hx₁₂.symm, hx₂₃]⟩
        (hpair x₁ x₃ hx₁₃)
    have hsub_c : {x₂} ∪ U₁₂ ⊆ A₀ ∪ B₀ := by
      rw [← hs]
      rintro z (rfl | hzU₁₂)
      · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hx₁₂.symm, hx₂₃⟩
      · have hz₁₂ : z ∈ ({x₁, x₂}ᶜ : Set X) := hs₁₂ ▸ Or.inl hzU₁₂
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz₁₂ ⊢
        exact ⟨hz₁₂.1, fun hzx₃ ↦
          Set.disjoint_left.mp hsep₁₂.disjoint hzU₁₂ (hzx₃ ▸ hx₃_V₁₂)⟩
    rcases IsConnected.subset_or_subset_of_areSeparated hx₂U₁₂_conn hsep hsub_c with hA₀ | hB₀
    · exact ⟨B₀, A₀, hs.trans (union_comm A₀ B₀), hsep.symm, hBne₀, hAne₀, hA₀⟩
    · exact ⟨A₀, B₀, hs, hsep, hAne₀, hBne₀, hB₀⟩
  obtain ⟨_, hx₁U₁₃_conn, hM₁₃_conn⟩ :=
    h_wing_conn hx₁₃ ha_conn hb_conn hs₁₃ hsep₁₃ hU₁₃_ne
  obtain ⟨U₂₃, V₂₃, hs₂₃, hsep₂₃, hU₂₃_ne, _, hsub_V₂₃⟩ :
      ∃ U V : Set X, {x₂, x₃}ᶜ = U ∪ V ∧ AreSeparated U V ∧ U.Nonempty ∧ V.Nonempty ∧
        {x₁} ∪ U₁₂ ∪ U₁₃ ⊆ V := by
    obtain ⟨A₀, B₀, hs, hsep, hAne₀, hBne₀⟩ :=
      exists_areSeparated_of_not_isConnected ⟨x₁, by simp [hx₁₂, hx₁₃]⟩
        (hpair x₂ x₃ hx₂₃)
    have hsub₁₂ : {x₁} ∪ U₁₂ ⊆ A₀ ∪ B₀ := by
      rw [← hs]
      rintro z (rfl | hzU₁₂)
      · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hx₁₂, hx₁₃⟩
      · have hz₁₂ : z ∈ ({x₁, x₂}ᶜ : Set X) := hs₁₂ ▸ Or.inl hzU₁₂
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz₁₂ ⊢
        exact ⟨hz₁₂.2, fun hzx₃ ↦
          Set.disjoint_left.mp hsep₁₂.disjoint hzU₁₂ (hzx₃ ▸ hx₃_V₁₂)⟩
    have hsub₁₃ : {x₁} ∪ U₁₃ ⊆ A₀ ∪ B₀ := by
      rw [← hs]
      rintro z (rfl | hzU₁₃)
      · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hx₁₂, hx₁₃⟩
      · have hz₁₃ : z ∈ ({x₁, x₃}ᶜ : Set X) := hs₁₃ ▸ Or.inl hzU₁₃
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz₁₃ ⊢
        exact ⟨fun hzx₂ ↦
          Set.disjoint_left.mp hsep₁₃.disjoint hzU₁₃ (hzx₂ ▸ hsub_V₁₃ (Or.inl rfl)), hz₁₃.2⟩
    rcases (hs ▸ (by simp [hx₁₂, hx₁₃] : x₁ ∈ ({x₂, x₃}ᶜ : Set X)) :
        x₁ ∈ A₀ ∪ B₀) with hx₁A | hx₁B
    · have h1 :=
        (IsConnected.subset_or_subset_of_areSeparated hx₁U₁₂_conn hsep hsub₁₂).resolve_right
          fun h ↦ Set.disjoint_left.mp hsep.disjoint hx₁A (h (Or.inl rfl))
      have h2 :=
        (IsConnected.subset_or_subset_of_areSeparated hx₁U₁₃_conn hsep hsub₁₃).resolve_right
          fun h ↦ Set.disjoint_left.mp hsep.disjoint hx₁A (h (Or.inl rfl))
      exact ⟨B₀, A₀, hs.trans (union_comm A₀ B₀), hsep.symm, hBne₀, hAne₀, by
        rintro z ((rfl | hzU₁₂) | hzU₁₃)
        · exact hx₁A
        · exact h1 (Or.inr hzU₁₂)
        · exact h2 (Or.inr hzU₁₃)⟩
    · have h1 := (IsConnected.subset_or_subset_of_areSeparated hx₁U₁₂_conn hsep hsub₁₂).resolve_left
        fun h ↦ Set.disjoint_left.mp hsep.disjoint (h (Or.inl rfl)) hx₁B
      have h2 := (IsConnected.subset_or_subset_of_areSeparated hx₁U₁₃_conn hsep hsub₁₃).resolve_left
        fun h ↦ Set.disjoint_left.mp hsep.disjoint (h (Or.inl rfl)) hx₁B
      exact ⟨A₀, B₀, hs, hsep, hAne₀, hBne₀, by
        rintro z ((rfl | hzU₁₂) | hzU₁₃)
        · exact hx₁B
        · exact h1 (Or.inr hzU₁₂)
        · exact h2 (Or.inr hzU₁₃)⟩
  obtain ⟨_, _, hM₂₃_conn⟩ := h_wing_conn hx₂₃ hx_conn hb_conn hs₂₃ hsep₂₃ hU₂₃_ne
  let M₁₂ : Set X := {x₁, x₂} ∪ U₁₂
  let M₁₃ : Set X := {x₁, x₃} ∪ U₁₃
  let M₂₃ : Set X := {x₂, x₃} ∪ U₂₃
  have hM_conn : IsConnected ((M₁₂ ∪ M₁₃) ∪ M₂₃) :=
    (hM₁₂_conn.union ⟨x₁, Or.inl (Or.inl rfl), Or.inl (Or.inl rfl)⟩ hM₁₃_conn).union
      ⟨x₂, Or.inl (Or.inl (Or.inr rfl)), Or.inl (Or.inl rfl)⟩ hM₂₃_conn
  have hp_mem_M : p ∈ (M₁₂ ∪ M₁₃) ∪ M₂₃ := by
    by_contra hp_notM
    have hM_sub : (M₁₂ ∪ M₁₃) ∪ M₂₃ ⊆ A ∪ B := by
      rw [← hp_sdiff]; exact fun z hzM hzp ↦ hp_notM (hzp ▸ hzM)
    rcases IsConnected.subset_or_subset_of_areSeparated hM_conn hp_sep hM_sub with hA | hB
    · exact Set.disjoint_left.mp hp_sep.disjoint (hA (Or.inl (Or.inr (Or.inl (Or.inr rfl))))) hbB
    · exact Set.disjoint_left.mp hp_sep.disjoint haA (hB (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
  have hpx₁ : p ≠ x₁ := fun h ↦ (hp_sdiff ▸ Or.inl (h ▸ haA) : p ∈ ({p}ᶜ : Set X)) rfl
  have hpx₂ : p ≠ x₂ := fun h ↦ hpcut (h ▸ hx_conn)
  have hpx₃ : p ≠ x₃ := fun h ↦ (hp_sdiff ▸ Or.inr (h ▸ hbB) : p ∈ ({p}ᶜ : Set X)) rfl
  have hdisj₁₂_₁₃ : Disjoint U₁₂ U₁₃ :=
    hsep₁₃.disjoint.symm.mono_left (subset_union_right.trans hsub_V₁₃)
  have hdisj₁₃_₂₃ : Disjoint U₁₃ U₂₃ :=
    hsep₂₃.disjoint.symm.mono_left (subset_union_right.trans hsub_V₂₃)
  have havoid : ∀ {C : Set X}, IsConnected C → x₁ ∈ C → x₃ ∈ C → p ∉ C → False := by
    intro C hC hx₁C hx₃C hpC
    have hC_sub : C ⊆ A ∪ B := by rw [← hp_sdiff]; exact fun z hzC hzp ↦ hpC (hzp ▸ hzC)
    rcases IsConnected.subset_or_subset_of_areSeparated hC hp_sep hC_sub with hA | hB
    · exact Set.disjoint_left.mp hp_sep.disjoint (hA hx₃C) hbB
    · exact Set.disjoint_left.mp hp_sep.disjoint haA (hB hx₁C)
  have hp_cases : p ∈ U₁₂ ∨ p ∈ U₁₃ ∨ p ∈ U₂₃ := by
    simp only [M₁₂, M₁₃, M₂₃, mem_union, mem_insert_iff, mem_singleton_iff,
      hpx₁, hpx₂, hpx₃, false_or] at hp_mem_M
    tauto
  rcases hp_cases with hpU₁₂ | hpU₁₃ | hpU₂₃
  · refine havoid hM₁₃_conn (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) ?_
    rintro ((rfl | rfl) | hpU₁₃)
    · exact hpx₁ rfl
    · exact hpx₃ rfl
    · exact Set.disjoint_left.mp hdisj₁₂_₁₃ hpU₁₂ hpU₁₃
  · have hM₁₂_₂₃_conn : IsConnected (M₁₂ ∪ M₂₃) :=
      hM₁₂_conn.union ⟨x₂, Or.inl (Or.inr rfl), Or.inl (Or.inl rfl)⟩ hM₂₃_conn
    refine havoid hM₁₂_₂₃_conn (Or.inl (Or.inl (Or.inl rfl))) (Or.inr (Or.inl (Or.inr rfl))) ?_
    rintro (((rfl | rfl) | hpU₁₂) | ((rfl | rfl) | hpU₂₃))
    · exact hpx₁ rfl
    · exact hpx₂ rfl
    · exact Set.disjoint_left.mp hdisj₁₂_₁₃ hpU₁₂ hpU₁₃
    · exact hpx₂ rfl
    · exact hpx₃ rfl
    · exact Set.disjoint_left.mp hdisj₁₃_₂₃ hpU₁₃ hpU₂₃
  · refine havoid hM₁₃_conn (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) ?_
    rintro ((rfl | rfl) | hpU₁₃)
    · exact hpx₁ rfl
    · exact hpx₃ rfl
    · exact Set.disjoint_left.mp hdisj₁₃_₂₃ hpU₁₃ hpU₂₃

/-- Case 2 helper for Nadler Theorem 9.31: if `X` is a compact, connected, Hausdorff space with
no cut-points and every two-point complement `{u, v}ᶜ` (`u ≠ v`) is disconnected, and
`{p, q}ᶜ = A ∪ B` with `AreSeparated A B` and `B.Nonempty`, then every `x ∈ A` is a cut-point
of `{p, q} ∪ A`. -/
private lemma not_isConnected_sdiff_singleton_of_pair_sep {X : Type*} [TopologicalSpace X]
    [T2Space X]
    (h_nocut : ∀ z : X, IsConnected ({z}ᶜ : Set X))
    (hpair : ∀ u v : X, u ≠ v → ¬ IsConnected ({u, v}ᶜ : Set X))
    {p q : X} (hpq : p ≠ q) {A B : Set X}
    (hsdiff : {p, q}ᶜ = A ∪ B) (hsep : AreSeparated A B) (hBne : B.Nonempty)
    {x : X} (hxA : x ∈ A) :
    ¬ IsConnected (({p, q} ∪ A) \ {x}) := by
  have hx_pq : x ∈ ({p, q}ᶜ : Set X) := hsdiff ▸ Or.inl hxA
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx_pq
  obtain ⟨hxp, hxq⟩ := hx_pq
  obtain ⟨b₀, hb₀B⟩ := hBne
  have hb₀_pq : b₀ ∈ ({p, q}ᶜ : Set X) := hsdiff ▸ Or.inr hb₀B
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hb₀_pq
  obtain ⟨hb₀p, hb₀q⟩ := hb₀_pq
  have hxb₀ : x ≠ b₀ := fun h ↦ Set.disjoint_left.mp hsep.disjoint hxA (h ▸ hb₀B)
  obtain ⟨W_p, W_q, hxb_sdiff, hsep_xb, _, hWq_ne, hpWp⟩ :
      ∃ U V : Set X, {x, b₀}ᶜ = U ∪ V ∧ AreSeparated U V ∧ U.Nonempty ∧ V.Nonempty ∧
        p ∈ U := by
    obtain ⟨A₀, B₀, hs, hsep₀, hAne₀, hBne₀⟩ :=
      exists_areSeparated_of_not_isConnected
        ⟨p, by
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
          exact ⟨fun h ↦ hxp h.symm, fun h ↦ hb₀p h.symm⟩⟩
        (hpair x b₀ hxb₀)
    have hp_mem : p ∈ A₀ ∪ B₀ := by
      rw [← hs]; simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hxp h.symm, fun h ↦ hb₀p h.symm⟩
    rcases hp_mem with hpA₀ | hpB₀
    · exact ⟨A₀, B₀, hs, hsep₀, hAne₀, hBne₀, hpA₀⟩
    · exact ⟨B₀, A₀, hs.trans (union_comm A₀ B₀), hsep₀.symm, hBne₀, hAne₀, hpB₀⟩
  intro hconn_K₁x
  have hK₁x_sub : ({p, q} ∪ A) \ {x} ⊆ W_p ∪ W_q := by
    rw [← hxb_sdiff]
    rintro z ⟨hzK₁, hzx⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨hzx, fun hzb₀ ↦ ?_⟩
    rcases hzK₁ with (rfl | rfl) | hzA
    · exact hb₀p hzb₀.symm
    · exact hb₀q hzb₀.symm
    · exact Set.disjoint_left.mp hsep.disjoint hzA (hzb₀ ▸ hb₀B)
  have hK₁x_Wp : ({p, q} ∪ A) \ {x} ⊆ W_p :=
    (IsConnected.subset_or_subset_of_areSeparated hconn_K₁x hsep_xb hK₁x_sub).resolve_right
      fun h ↦ Set.disjoint_left.mp hsep_xb.disjoint hpWp
        (h ⟨Or.inl (Or.inl rfl), fun h ↦ hxp h.symm⟩)
  have hWq_sub_B : W_q ⊆ B := by
    intro z hzWq
    have hz_xb : z ∈ ({x, b₀}ᶜ : Set X) := hxb_sdiff ▸ Or.inr hzWq
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz_xb
    have hznWp : z ∉ W_p := fun hzWp ↦ Set.disjoint_left.mp hsep_xb.disjoint hzWp hzWq
    by_cases hzp : z = p
    · exact False.elim (hznWp (hK₁x_Wp ⟨Or.inl (Or.inl hzp), hz_xb.1⟩))
    · by_cases hzq : z = q
      · exact False.elim (hznWp (hK₁x_Wp ⟨Or.inl (Or.inr hzq), hz_xb.1⟩))
      · rcases (hsdiff ▸ (by
              simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
              exact ⟨hzp, hzq⟩ : z ∈ ({p, q}ᶜ : Set X)) : z ∈ A ∪ B) with hzA | hzB
        · exact False.elim (hznWp (hK₁x_Wp ⟨Or.inr hzA, hz_xb.1⟩))
        · exact hzB
  have hxWq_conn : IsConnected ({x} ∪ W_q) := by
    have hs : ({b₀}ᶜ : Set X) \ {x} = W_p ∪ W_q := by
      rw [← hxb_sdiff]; ext z; simp [mem_compl_iff, mem_insert_iff, and_comm]
    exact IsConnected.union_of_areSeparated_compl_right (h_nocut b₀) isConnected_singleton
      (singleton_subset_iff.mpr hxb₀) hs hsep_xb
  have hx_not_clWq : x ∉ closure W_q := fun hx_cl ↦
    Set.disjoint_left.mp hsep.2 hxA (closure_mono hWq_sub_B hx_cl)
  obtain ⟨w₀, hw₀Wq⟩ := hWq_ne
  obtain ⟨z, hz_mem, hz_left, hz_right⟩ := hxWq_conn.isPreconnected
    (closure W_q)ᶜ ({x} : Set X)ᶜ
    isClosed_closure.isOpen_compl isClosed_singleton.isOpen_compl
    (by
      rintro z (rfl | hzWq)
      · exact Or.inl hx_not_clWq
      · exact Or.inr fun hzx ↦ hx_not_clWq (hzx ▸ subset_closure hzWq))
    ⟨x, Or.inl rfl, hx_not_clWq⟩
    ⟨w₀, Or.inr hw₀Wq, fun hw₀x ↦ hx_not_clWq (hw₀x ▸ subset_closure hw₀Wq)⟩
  rcases hz_mem with rfl | hzWq
  · exact hz_right rfl
  · exact hz_left (subset_closure hzWq)

private lemma path_trans_apply_of_eq_two_mul {X : Type*} [TopologicalSpace X] {x y z : X}
    (γ₁ : Path x y) (γ₂ : Path y z) {s t : unitInterval} (h : (t : ℝ) = 2 * s) :
    (γ₁.trans γ₂) s = γ₁ t := by
  rw [Path.trans_apply]
  split_ifs with hs
  · exact congrArg γ₁ (Subtype.ext h.symm)
  · exfalso
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h2s : ¬ 2 * (s : ℝ) ≤ 1 := fun h2 ↦ hs (by linarith)
    linarith

private lemma path_trans_apply_of_eq_two_mul_sub_one {X : Type*} [TopologicalSpace X] {x y z : X}
    (γ₁ : Path x y) (γ₂ : Path y z) {s t : unitInterval} (h : (t : ℝ) = 2 * s - 1) :
    (γ₁.trans γ₂) s = γ₂ t := by
  rw [Path.trans_apply]
  split_ifs with hs
  · have h1 : (1 : ℝ) ≤ 2 * (s : ℝ) := sub_nonneg.mp (h ▸ t.2.1)
    have h2 : (2 : ℝ) * (s : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hs zero_le_two).trans_eq (by norm_num)
    have h2s_eq : (2 : ℝ) * (s : ℝ) = 1 := le_antisymm h2 h1
    have ht0 : t = 0 := Subtype.ext (by simp [h, h2s_eq])
    have hs1 : (⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ :
        unitInterval) = 1 := Subtype.ext h2s_eq
    rw [hs1, ht0, γ₁.target, γ₂.source]
  · exact congrArg γ₂ (Subtype.ext h.symm)

/-- Glue two complementary arc halves `e₁ : unitInterval ≃ₜ K₁` (`e₁ 0 = p`, `e₁ 1 = q`) and
`e₂ : unitInterval ≃ₜ K₂` (`e₂ 0 = q`, `e₂ 1 = p`) with `K₁ ∪ K₂ = univ` and `K₁ ∩ K₂ = {p, q}` in
a Hausdorff space `X` into a homeomorphism `Circle ≃ₜ X`. -/
private lemma exists_homeomorph_circle_of_two_arc_halves {X : Type*} [TopologicalSpace X]
    [T2Space X] {p q : X} {K₁ K₂ : Set X}
    (hcov : K₁ ∪ K₂ = univ) (hinter : K₁ ∩ K₂ = {p, q})
    (e₁ : unitInterval ≃ₜ K₁) (he₁0 : (e₁ 0 : X) = p) (he₁1 : (e₁ 1 : X) = q)
    (e₂ : unitInterval ≃ₜ K₂) (he₂0 : (e₂ 0 : X) = q) (he₂1 : (e₂ 1 : X) = p) :
    Nonempty (Circle ≃ₜ X) := by
  let γ₁ : Path p q :=
    ⟨⟨fun t ↦ (e₁ t : X), continuous_subtype_val.comp e₁.continuous⟩, he₁0, he₁1⟩
  let γ₂ : Path q p :=
    ⟨⟨fun t ↦ (e₂ t : X), continuous_subtype_val.comp e₂.continuous⟩, he₂0, he₂1⟩
  let γ : Path p p := γ₁.trans γ₂
  have hγ₁_inj : Function.Injective γ₁ := fun s t hst ↦ e₁.injective (Subtype.ext hst)
  have hγ₂_inj : Function.Injective γ₂ := fun s t hst ↦ e₂.injective (Subtype.ext hst)
  have hsurj : Function.Surjective γ.toCircle := by
    intro z
    rcases (hcov.symm ▸ mem_univ z : z ∈ K₁ ∪ K₂) with hz₁ | hz₂
    · let t : unitInterval := e₁.symm ⟨z, hz₁⟩
      let s : unitInterval := ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      refine ⟨TauCeti.unitToCircle s, ?_⟩
      rw [Path.toCircle_unitToCircle,
        path_trans_apply_of_eq_two_mul γ₁ γ₂ (by dsimp [s]; ring)]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨z, hz₁⟩)
    · let t : unitInterval := e₂.symm ⟨z, hz₂⟩
      by_cases ht0 : t = 0
      · have hzq : z = q := by
          have h1 := congrArg Subtype.val (e₂.apply_symm_apply ⟨z, hz₂⟩)
          have h2 : (e₂ t : X) = q := ht0 ▸ he₂0
          exact h1.symm.trans h2
        let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
        refine ⟨TauCeti.unitToCircle half, ?_⟩
        rw [Path.toCircle_unitToCircle,
          path_trans_apply_of_eq_two_mul γ₁ γ₂ (t := 1) (by dsimp [half]; norm_num)]
        exact he₁1.trans hzq.symm
      · let s : unitInterval := ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
        refine ⟨TauCeti.unitToCircle s, ?_⟩
        rw [Path.toCircle_unitToCircle,
          path_trans_apply_of_eq_two_mul_sub_one γ₁ γ₂ (by dsimp [s]; ring)]
        exact congrArg Subtype.val (e₂.apply_symm_apply ⟨z, hz₂⟩)
  have hinj : Function.Injective γ.toCircle := by
    intro c₁ c₂ hc
    obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective c₁
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective c₂
    rw [Path.toCircle_unitToCircle, Path.toCircle_unitToCircle] at hc
    change (γ₁.trans γ₂) s = (γ₁.trans γ₂) t at hc
    by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
    · let s' : unitInterval :=
        ⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩
      let t' : unitInterval :=
        ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
      rw [path_trans_apply_of_eq_two_mul γ₁ γ₂ (t := s') rfl,
        path_trans_apply_of_eq_two_mul γ₁ γ₂ (t := t') rfl] at hc
      have hst_val := congrArg Subtype.val (hγ₁_inj hc)
      dsimp [s', t'] at hst_val
      exact congrArg TauCeti.unitToCircle (Subtype.ext (by linarith))
    · let s' : unitInterval :=
        ⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩
      let t' : unitInterval :=
        ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩
      rw [path_trans_apply_of_eq_two_mul γ₁ γ₂ (t := s') rfl,
        path_trans_apply_of_eq_two_mul_sub_one γ₁ γ₂ (t := t') rfl] at hc
      have hmem : γ₁ s' ∈ K₁ ∩ K₂ := ⟨(e₁ s').2, hc ▸ (e₂ t').2⟩
      rw [hinter, mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with hp_eq | hq_eq
      · have hs0 : s = 0 := by
          have := congrArg Subtype.val (hγ₁_inj (hp_eq.trans he₁0.symm))
          exact Subtype.ext (by dsimp [s'] at this ⊢; linarith)
        have ht1 : t = 1 := by
          have := congrArg Subtype.val (hγ₂_inj (hc.symm.trans (hp_eq.trans he₂1.symm)))
          exact Subtype.ext (by dsimp [t'] at this ⊢; linarith)
        rw [hs0, ht1, TauCeti.unitToCircle_zero, TauCeti.unitToCircle_one]
      · exfalso
        have ht_half := congrArg Subtype.val (hγ₂_inj (hc.symm.trans (hq_eq.trans he₂0.symm)))
        dsimp [t'] at ht_half; linarith [not_le.mp ht]
    · let s' : unitInterval :=
        ⟨2 * (s : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.2.2⟩⟩
      let t' : unitInterval :=
        ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
      rw [path_trans_apply_of_eq_two_mul_sub_one γ₁ γ₂ (t := s') rfl,
        path_trans_apply_of_eq_two_mul γ₁ γ₂ (t := t') rfl] at hc
      have hmem : γ₁ t' ∈ K₁ ∩ K₂ := ⟨(e₁ t').2, hc.symm ▸ (e₂ s').2⟩
      rw [hinter, mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with hp_eq | hq_eq
      · have hs1 : s = 1 := by
          have := congrArg Subtype.val (hγ₂_inj (hc.trans (hp_eq.trans he₂1.symm)))
          exact Subtype.ext (by dsimp [s'] at this ⊢; linarith)
        have ht0 : t = 0 := by
          have := congrArg Subtype.val (hγ₁_inj (hp_eq.trans he₁0.symm))
          exact Subtype.ext (by dsimp [t'] at this ⊢; linarith)
        rw [hs1, ht0, TauCeti.unitToCircle_zero, TauCeti.unitToCircle_one]
      · exfalso
        have hs_half := congrArg Subtype.val (hγ₂_inj (hc.trans (hq_eq.trans he₂0.symm)))
        dsimp [s'] at hs_half; linarith [not_le.mp hs]
    · let s' : unitInterval :=
        ⟨2 * (s : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.2.2⟩⟩
      let t' : unitInterval :=
        ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩
      rw [path_trans_apply_of_eq_two_mul_sub_one γ₁ γ₂ (t := s') rfl,
        path_trans_apply_of_eq_two_mul_sub_one γ₁ γ₂ (t := t') rfl] at hc
      have hst_val := congrArg Subtype.val (hγ₂_inj hc)
      dsimp [s', t'] at hst_val
      exact congrArg TauCeti.unitToCircle (Subtype.ext (by linarith))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective γ.toCircle ⟨hinj, hsurj⟩)
    γ.toCircle.continuous⟩

/-- **Two-point separation characterization of arcs and simple closed curves
(Nadler Theorem 9.31)**: every nondegenerate compact, connected, Hausdorff, second-countable space
`X` in which every two-point complement `{x, y}ᶜ` (`x ≠ y`) is disconnected is homeomorphic either
to `unitInterval` or to `Circle`. -/
theorem nonempty_homeomorph_unitInterval_or_circle_of_forall_pair_not_isConnected_compl
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [T2Space X] [SecondCountableTopology X] [Nontrivial X]
    (hsep : ∀ x y : X, x ≠ y → ¬ IsConnected ({x, y}ᶜ : Set X)) :
    Nonempty (unitInterval ≃ₜ X) ∨ Nonempty (Circle ≃ₜ X) := by
  by_cases hex_cut : ∃ p : X, ¬ IsConnected ({p}ᶜ : Set X)
  · obtain ⟨p, hpcut⟩ := hex_cut
    exact Or.inl (exists_homeomorph_unitInterval_of_has_cutPoint_and_pair_sep hsep hpcut)
  · push Not at hex_cut
    right
    obtain ⟨p, q, hpq⟩ := exists_pair_ne X
    have hpq_ne : ({p, q}ᶜ : Set X).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hq_compl : ({q}ᶜ : Set X) = {p} := by
        ext z; simp only [mem_compl_iff, mem_singleton_iff]
        refine ⟨fun hzq ↦ ?_, fun hzp ↦ hzp ▸ hpq⟩
        by_contra hzp
        exact Set.eq_empty_iff_forall_notMem.mp hempty z (by simp [hzp, hzq])
      have huniv : ({p} : Set X) = univ :=
        IsClopen.eq_univ ⟨isClosed_singleton, hq_compl ▸ isClosed_singleton.isOpen_compl⟩
          (singleton_nonempty p)
      have hq_mem : q ∈ ({p} : Set X) := by rw [huniv]; exact mem_univ q
      exact hpq (mem_singleton_iff.mp hq_mem).symm
    obtain ⟨A, B, hsdiff, hAB_sep, hAne, hBne⟩ :=
      exists_areSeparated_of_not_isConnected hpq_ne (hsep p q hpq)
    have h_half_arc : ∀ {u v : X} {C D : Set X}, u ≠ v → {u, v}ᶜ = C ∪ D →
        AreSeparated C D → C.Nonempty → D.Nonempty →
        ∃ e : unitInterval ≃ₜ ({u, v} ∪ C : Set X),
          (e 0 : X) = u ∧ (e 1 : X) = v := by
      intro u v C D huv huv_sdiff hCD_sep hCne hDne
      let K : Set X := {u, v} ∪ C
      have hK_closed : IsClosed K :=
        isClosed_union_of_areSeparated_sdiff isClosed_univ
          (isClosed_singleton.union isClosed_singleton)
          (subset_univ _) (by rw [← compl_eq_univ_sdiff]; exact huv_sdiff) hCD_sep
      have hK_conn : IsConnected K := by
        have hs₁ : ({v}ᶜ : Set X) \ {u} = C ∪ D := by
          rw [← huv_sdiff]; ext z; simp [mem_compl_iff, mem_insert_iff, and_comm]
        have hs₂ : ({u}ᶜ : Set X) \ {v} = C ∪ D := by
          rw [← huv_sdiff]; ext z; simp [mem_compl_iff, mem_insert_iff]
        have huC := IsConnected.union_of_areSeparated_compl (hex_cut v) isConnected_singleton
          (singleton_subset_iff.mpr huv) hs₁ hCD_sep
        have hvC := IsConnected.union_of_areSeparated_compl (hex_cut u) isConnected_singleton
          (singleton_subset_iff.mpr huv.symm) hs₂ hCD_sep
        obtain ⟨c₀, hc₀⟩ := hCne
        have hunion : ({u} ∪ C) ∪ ({v} ∪ C) = K := by
          ext z; simp [K, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
        exact hunion ▸ huC.union ⟨c₀, Or.inr hc₀, Or.inr hc₀⟩ hvC
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
      have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK_conn
      let uK : K := ⟨u, Or.inl (Or.inl rfl)⟩
      let vK : K := ⟨v, Or.inl (Or.inr rfl)⟩
      have huvK : uK ≠ vK := fun h ↦ huv (congrArg Subtype.val h)
      obtain ⟨e, he0, he1⟩ := exists_homeomorph_unitInterval_endpoints huvK (fun y hyu hyv ↦ by
        have hyC : (y : X) ∈ C := by
          rcases y.2 with (h1 | h2) | hyC
          · exact False.elim (hyu (Subtype.ext h1))
          · exact False.elim (hyv (Subtype.ext h2))
          · exact hyC
        intro hy_conn
        have himg : Subtype.val '' ({y}ᶜ : Set K) = K \ {(y : X)} := by
          ext z
          simp only [mem_image, mem_compl_iff, mem_singleton_iff, Subtype.exists,
            exists_and_right, exists_eq_right, Set.mem_sdiff]
          exact ⟨fun ⟨hzK, hzy⟩ ↦ ⟨hzK, fun h ↦ hzy (Subtype.ext h)⟩,
            fun ⟨hzK, hzy⟩ ↦ ⟨hzK, fun h ↦ hzy (congrArg Subtype.val h)⟩⟩
        exact not_isConnected_sdiff_singleton_of_pair_sep hex_cut hsep huv huv_sdiff hCD_sep hDne
          hyC (himg ▸ hy_conn.image Subtype.val continuous_subtype_val.continuousOn))
      exact ⟨e, congrArg Subtype.val he0, congrArg Subtype.val he1⟩
    obtain ⟨e₁, he₁0, he₁1⟩ := h_half_arc hpq hsdiff hAB_sep hAne hBne
    obtain ⟨e₂, he₂0, he₂1⟩ := h_half_arc hpq.symm
      (by rw [pair_comm, hsdiff, union_comm]) hAB_sep.symm hBne hAne
    have hcov : ({p, q} ∪ A : Set X) ∪ ({q, p} ∪ B) = univ := by
      ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
      by_cases hzpq : z ∈ ({p, q} : Set X)
      · simp only [mem_insert_iff, mem_singleton_iff] at hzpq; tauto
      · rcases (hsdiff ▸ hzpq : z ∈ A ∪ B) with hzA | hzB <;> tauto
    have hinter : ({p, q} ∪ A : Set X) ∩ ({q, p} ∪ B) = {p, q} := by
      ext z; simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]
      refine ⟨?_, by rintro (rfl | rfl) <;> tauto⟩
      rintro ⟨(hzp | hzq) | hzA, (hzq' | hzp') | hzB⟩ <;> try tauto
      exact False.elim (Set.disjoint_left.mp hAB_sep.disjoint hzA hzB)
    exact exists_homeomorph_circle_of_two_arc_halves hcov hinter e₁ he₁0 he₁1 e₂ he₂0 he₂1

end TwoPointSeparationClassification

section Witnesses

/-- Positive non-vacuity witness for `exists_homeomorph_unitInterval_endpoints` on
`unitInterval`. -/
theorem exists_homeomorph_unitInterval_endpoints_unitInterval :
    ∃ φ : unitInterval ≃ₜ unitInterval, φ 0 = 0 ∧ φ 1 = 1 := by
  refine exists_homeomorph_unitInterval_endpoints zero_ne_one fun x hx0 hx1 hconn ↦ ?_
  have hcut : (univ : Set unitInterval).IsCutPoint x :=
    (Set.isCutPoint_univ_unitInterval_iff x).mpr
      ⟨unitInterval.pos_iff_ne_zero.mpr hx0, unitInterval.lt_one_iff_ne_one.mpr hx1⟩
  exact not_isCutPoint_univ_of_isConnected_compl hconn hcut

/-- Positive non-vacuity witness for
`nonempty_homeomorph_unitInterval_or_circle_of_forall_pair_not_isConnected_compl` on
`unitInterval`. -/
theorem nonempty_homeomorph_unitInterval_or_circle_unitInterval :
    Nonempty (unitInterval ≃ₜ unitInterval) ∨ Nonempty (Circle ≃ₜ unitInterval) :=
  Or.inl ⟨Homeomorph.refl unitInterval⟩

/-- Positive non-vacuity witness for
`nonempty_homeomorph_unitInterval_or_circle_of_forall_pair_not_isConnected_compl` on `Circle`. -/
theorem nonempty_homeomorph_unitInterval_or_circle_circle :
    Nonempty (unitInterval ≃ₜ Circle) ∨ Nonempty (Circle ≃ₜ Circle) := by
  have : Nontrivial Circle :=
    ⟨⟨1, -1, fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩⟩
  refine nonempty_homeomorph_unitInterval_or_circle_of_forall_pair_not_isConnected_compl
    fun x y hxy hconn ↦ ?_
  let rot : Circle ≃ₜ Circle := Homeomorph.mulRight x⁻¹
  let z : Circle := y * x⁻¹
  have hz1 : z ≠ 1 := fun hz ↦ hxy (mul_inv_eq_one.mp hz).symm
  have himg : rot '' ({x, y}ᶜ : Set Circle) = ({1, z}ᶜ : Set Circle) := by
    rw [image_compl_eq rot.bijective, image_pair]
    simp [rot, z]
  have hconn₁ : IsConnected ({1, z}ᶜ : Set Circle) :=
    himg ▸ hconn.image rot rot.continuous.continuousOn
  obtain ⟨t₀, ht₀⟩ := TauCeti.unitToCircle_surjective z
  have ht₀_0 : t₀ ≠ 0 := fun h ↦ hz1 (by rw [← ht₀, h, TauCeti.unitToCircle_zero])
  have ht₀_1 : t₀ ≠ 1 := fun h ↦ hz1 (by rw [← ht₀, h, TauCeti.unitToCircle_one])
  have ht₀_pos : (0 : ℝ) < t₀ := unitInterval.pos_iff_ne_zero.mpr ht₀_0
  have ht₀_lt : (t₀ : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr ht₀_1
  let K_L : Set Circle := TauCeti.unitToCircle '' Icc 0 t₀
  let K_R : Set Circle := TauCeti.unitToCircle '' Icc t₀ 1
  have hKL_closed : IsClosed K_L :=
    (isCompact_Icc.image TauCeti.unitToCircle.continuous).isClosed
  have hKR_closed : IsClosed K_R :=
    (isCompact_Icc.image TauCeti.unitToCircle.continuous).isClosed
  have hcov_circle : K_L ∪ K_R = univ := by
    rw [← image_union]
    have hIcc : Icc (0 : unitInterval) t₀ ∪ Icc t₀ 1 = univ := by
      ext s
      simp only [mem_union, mem_Icc, unitInterval.nonneg', unitInterval.le_one', true_and,
        and_true, mem_univ, iff_true]
      exact le_total s t₀
    rw [hIcc, image_univ, TauCeti.unitToCircle_surjective.range_eq]
  have hinter_circle : K_L ∩ K_R ⊆ {1, z} := by
    rintro c ⟨⟨s, hsL, rfl⟩, ⟨t, htR, hst⟩⟩
    rcases TauCeti.eq_or_of_unitToCircle_eq hst.symm with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hst₀ : s = t₀ := le_antisymm hsL.2 htR.1
      exact Or.inr (hst₀ ▸ ht₀)
    · exact Or.inl TauCeti.unitToCircle_zero
    · exact Or.inl TauCeti.unitToCircle_one
  let s₁ : unitInterval := ⟨(t₀ : ℝ) / 2, by linarith, by linarith⟩
  let s₂ : unitInterval := ⟨((t₀ : ℝ) + 1) / 2, by linarith, by linarith⟩
  have hs₁_notR : TauCeti.unitToCircle s₁ ∉ K_R := by
    rintro ⟨t, htR, hst⟩
    rcases TauCeti.eq_or_of_unitToCircle_eq hst.symm with rfl | ⟨hs0, _⟩ | ⟨hs1, _⟩
    · have : (s₁ : ℝ) < t₀ := by dsimp [s₁]; linarith
      exact not_lt_of_ge (Subtype.coe_le_coe.mpr htR.1) this
    · have : (s₁ : ℝ) = 0 := congrArg Subtype.val hs0
      dsimp [s₁] at this; linarith
    · have : (s₁ : ℝ) = 1 := congrArg Subtype.val hs1
      dsimp [s₁] at this; linarith
  have hs₂_notL : TauCeti.unitToCircle s₂ ∉ K_L := by
    rintro ⟨t, htL, hst⟩
    rcases TauCeti.eq_or_of_unitToCircle_eq hst.symm with rfl | ⟨hs0, _⟩ | ⟨hs1, _⟩
    · have : (t₀ : ℝ) < s₂ := by dsimp [s₂]; linarith
      exact not_lt_of_ge (Subtype.coe_le_coe.mpr htL.2) this
    · have : (s₂ : ℝ) = 0 := congrArg Subtype.val hs0
      dsimp [s₂] at this; linarith
    · have : (s₂ : ℝ) = 1 := congrArg Subtype.val hs1
      dsimp [s₂] at this; linarith
  obtain ⟨c, _, hcR, hcL⟩ := hconn₁.isPreconnected K_Rᶜ K_Lᶜ
    hKR_closed.isOpen_compl hKL_closed.isOpen_compl
    (fun w hw ↦ by
      by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      exact hw (hinter_circle ⟨hnot.2, hnot.1⟩))
    ⟨TauCeti.unitToCircle s₁, fun h1z ↦ by
      rcases h1z with h1 | hz
      · exact hs₁_notR ⟨1, ⟨unitInterval.le_one', le_rfl⟩, TauCeti.unitToCircle_one.trans h1.symm⟩
      · exact hs₁_notR ⟨t₀, ⟨le_rfl, unitInterval.le_one'⟩, ht₀.trans hz.symm⟩, hs₁_notR⟩
    ⟨TauCeti.unitToCircle s₂, fun h1z ↦ by
      rcases h1z with h1 | hz
      · exact hs₂_notL ⟨0, ⟨unitInterval.nonneg', unitInterval.nonneg'⟩,
          TauCeti.unitToCircle_zero.trans h1.symm⟩
      · exact hs₂_notL ⟨t₀, ⟨unitInterval.nonneg', le_rfl⟩, ht₀.trans hz.symm⟩, hs₂_notL⟩
  have hc_univ : c ∈ K_L ∪ K_R := hcov_circle ▸ mem_univ c
  exact hc_univ.elim hcL hcR

/-- Positive non-vacuity witness for `exists_not_isCutPoint_of_isConnected_compl_pair` on
`TopologicalTriod`: removing the left and right tips leaves a connected complement, so the triod
possesses a third non-cut point (the upper tip). -/
theorem exists_not_isCutPoint_of_isConnected_compl_pair_topologicalTriod :
    ∃ y : TopologicalTriod,
      y ≠ ⟨(1, 0), right_tip_mem_topologicalTriodSet⟩ ∧
      y ≠ ⟨(-1, 0), left_tip_mem_topologicalTriodSet⟩ ∧
      IsConnected ({y}ᶜ : Set TopologicalTriod) := by
  have : CompactSpace TopologicalTriod := isTopologicalGraph_topologicalTriod.compactSpace
  have : ConnectedSpace TopologicalTriod := isTopologicalGraph_topologicalTriod.connectedSpace
  have : SecondCountableTopology TopologicalTriod :=
    isTopologicalGraph_topologicalTriod.secondCountableTopology
  let w : TopologicalTriod := ⟨(1, 0), right_tip_mem_topologicalTriodSet⟩
  let z : TopologicalTriod := ⟨(-1, 0), left_tip_mem_topologicalTriodSet⟩
  let o : TopologicalTriod := ⟨(0, 0), zero_mem_topologicalTriodSet⟩
  have hwz : w ≠ z := by
    intro h
    have := congrArg (fun p : TopologicalTriod ↦ p.1.1) h
    norm_num at this
  have hnarc : ¬ Nonempty (unitInterval ≃ₜ TopologicalTriod) := by
    rintro ⟨e⟩
    exact not_isTopologicalArc_topologicalTriod ⟨e.symm⟩
  have hconn : IsConnected ({w, z}ᶜ : Set TopologicalTriod) := by
    let fR : Ico (0 : ℝ) 1 → TopologicalTriod := fun t ↦
      ⟨(t.1, 0), Or.inl (Or.inl (mem_triodArmRight_iff.mpr ⟨t.2.1, t.2.2.le, rfl⟩))⟩
    let fL : Ioc (-1 : ℝ) 0 → TopologicalTriod := fun t ↦
      ⟨(t.1, 0), Or.inl (Or.inr (mem_triodArmLeft_iff.mpr ⟨t.2.1.le, t.2.2, rfl⟩))⟩
    let fU : Icc (0 : ℝ) 1 → TopologicalTriod := fun t ↦
      ⟨(0, t.1), Or.inr (mem_triodArmUp_iff.mpr ⟨rfl, t.2.1, t.2.2⟩)⟩
    have : ConnectedSpace (Ico (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ico zero_lt_one)
    have : ConnectedSpace (Ioc (-1 : ℝ) 0) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioc (by norm_num))
    have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
    have hfR_conn : IsConnected (range fR) :=
      isConnected_range (Continuous.subtype_mk (by fun_prop) _)
    have hfL_conn : IsConnected (range fL) :=
      isConnected_range (Continuous.subtype_mk (by fun_prop) _)
    have hfU_conn : IsConnected (range fU) :=
      isConnected_range (Continuous.subtype_mk (by fun_prop) _)
    have hoR : o ∈ range fR := ⟨⟨0, le_rfl, zero_lt_one⟩, rfl⟩
    have hoL : o ∈ range fL := ⟨⟨0, by norm_num, le_rfl⟩, rfl⟩
    have hoU : o ∈ range fU := ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩
    have hcov : (range fR ∪ range fL) ∪ range fU = ({w, z}ᶜ : Set TopologicalTriod) := by
      ext p
      simp only [mem_union, mem_range, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨?_, ?_⟩
      · rintro ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
        · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have := congrArg (fun q : TopologicalTriod ↦ q.1.1) h
            dsimp [fR, w] at this; linarith [t.2.2]
          · have := congrArg (fun q : TopologicalTriod ↦ q.1.1) h
            dsimp [fR, z] at this; linarith [t.2.1]
        · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have := congrArg (fun q : TopologicalTriod ↦ q.1.1) h
            dsimp [fL, w] at this; linarith [t.2.2]
          · have := congrArg (fun q : TopologicalTriod ↦ q.1.1) h
            dsimp [fL, z] at this; linarith [t.2.1]
        · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have := congrArg (fun q : TopologicalTriod ↦ q.1.1) h
            dsimp [fU, w] at this; norm_num at this
          · have := congrArg (fun q : TopologicalTriod ↦ q.1.1) h
            dsimp [fU, z] at this; norm_num at this
      · rintro ⟨hpw, hpz⟩
        rcases p.2 with (hpR | hpL) | hpU
        · obtain ⟨h0, h1, hy⟩ := mem_triodArmRight_iff.mp hpR
          left; left
          have hlt : p.1.1 < 1 := lt_of_le_of_ne h1 fun h ↦ hpw (Subtype.ext (Prod.ext h hy))
          exact ⟨⟨p.1.1, h0, hlt⟩, Subtype.ext (Prod.ext rfl hy.symm)⟩
        · obtain ⟨hm1, h0, hy⟩ := mem_triodArmLeft_iff.mp hpL
          left; right
          have hgt : -1 < p.1.1 :=
            lt_of_le_of_ne hm1 fun h ↦ hpz (Subtype.ext (Prod.ext h.symm hy))
          exact ⟨⟨p.1.1, hgt, h0⟩, Subtype.ext (Prod.ext rfl hy.symm)⟩
        · obtain ⟨hx, h0, h1⟩ := mem_triodArmUp_iff.mp hpU
          right
          exact ⟨⟨p.1.2, h0, h1⟩, Subtype.ext (Prod.ext hx.symm rfl)⟩
    exact hcov ▸ (hfR_conn.union ⟨o, hoR, hoL⟩ hfL_conn).union ⟨o, Or.inl hoR, hoU⟩ hfU_conn
  exact exists_not_isCutPoint_of_isConnected_compl_pair hnarc hwz hconn

end Witnesses

end

end TopologicalSpace
