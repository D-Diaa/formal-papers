module

public import Mathlib.Analysis.Convex.Hull
public import PaperLib.Dynamics.Hyperbolic.NewhouseThickness.MiddleAlpha

/-!
# The Newhouse Gap Lemma, Linked Cantor Sets, and Sharpness

Intersection theory for linear Cantor sets via Newhouse thickness, following Sheldon E. Newhouse
(1970, 1979) and Jacob Palis and Floris Takens, *Hyperbolicity and Sensitive Chaotic Dynamics at
Homoclinic Bifurcations* (Cambridge University Press, 1993, Section 4.2, p. 61):

1. **Linked open intervals and linked bounded sets**: `LinkedOpenIntervals` and `LinkedSets`, with
   strict endpoint-interleaving characterizations, symmetry, affine invariance under nondegenerate
   maps $x \mapsto c x + d$ ($c \ne 0$), and equivalence with linked open convex-hull interiors
   $\mathrm{int}(\mathrm{conv}(A))$ and $\mathrm{int}(\mathrm{conv}(B))$ on bounded and compact
   subsets of $\mathbb{R}$.
2. **The Newhouse Gap Lemma**: if $K_1, K_2 \subset \mathbb{R}$ are Cantor sets satisfying
   $\tau(K_1) \tau(K_2) \ge 1$ and neither Cantor set is contained in a gap of the other
   (equivalently, their convex hulls intersect and neither is contained in a bounded gap of the
   other), then $K_1 \cap K_2 \ne \emptyset$.
3. **Linked Cantor sets corollary**: any two linked Cantor sets $K_1, K_2 \subset \mathbb{R}$ with
   $\tau(K_1) \tau(K_2) \ge 1$ intersect nontrivially, illustrated on translates of the classical
   middle-thirds Cantor set.
4. **Sharpness of the threshold $\tau(K_1) \tau(K_2) \ge 1$**: explicit disjoint linked middle-half
   Cantor sets $C_{1/2}$ and $C_{1/2} + 5/16$ of thickness product $1/4 < 1$, and general
   realization of disjoint linked Cantor sets of prescribed positive thicknesses $(t_1, t_2)$ if
   and only if $t_1 t_2 < 1$.

Formalized under standard Lean axioms.

## Main declarations

- Linked intervals & sets (`def:nt-gap-linked-sets`, `prop:nt-gap-linked-characterizations`):
  `PaperLib.Dynamics.LinkedOpenIntervals`, `PaperLib.Dynamics.linkedOpenIntervals_iff_lt`,
  `PaperLib.Dynamics.LinkedOpenIntervals.symm`,
  `PaperLib.Dynamics.linkedOpenIntervals_affine_of_pos`,
  `PaperLib.Dynamics.linkedOpenIntervals_affine_of_neg`, `PaperLib.Dynamics.LinkedSets`,
  `PaperLib.Dynamics.linkedSets_iff_lt`, `PaperLib.Dynamics.LinkedSets.symm`,
  `PaperLib.Dynamics.convexHull_eq_Icc_of_isCompact`,
  `PaperLib.Dynamics.interior_convexHull_eq_Ioo`,
  `PaperLib.Dynamics.interior_convexHull_eq_Ioo_of_isCompact`,
  `PaperLib.Dynamics.linkedSets_iff_interior_convexHull`,
  `PaperLib.Dynamics.linkedSets_iff_interior_convexHull_of_isCompact`,
  `PaperLib.Dynamics.linkedSets_affine_image_iff`.
- Newhouse Gap Lemma (`thm:nt-gap-lemma`): `PaperLib.Dynamics.forall_isCantorGap_not_subset_iff`,
  `PaperLib.Dynamics.newhouse_gap_lemma`, `PaperLib.Dynamics.newhouse_gap_lemma_of_convexHull`.
- Linked Cantor intersection (`cor:nt-gap-linked-intersection`):
  `PaperLib.Dynamics.not_subset_isCantorGap_of_linkedSets`,
  `PaperLib.Dynamics.nonempty_inter_of_linked_cantor`,
  `PaperLib.Dynamics.nonempty_inter_cantorSet_add_of_mem_Ioo`.
- Sharpness below `1` (`thm:nt-gap-sharpness`):
  `PaperLib.Dynamics.linkedSets_and_disjoint_middleAlpha_affine`,
  `PaperLib.Dynamics.linkedSets_middleAlpha_one_half_add_five_sixteenths`,
  `PaperLib.Dynamics.disjoint_middleAlpha_one_half_add_five_sixteenths`,
  `PaperLib.Dynamics.inter_middleAlpha_one_half_add_five_sixteenths_eq_empty`,
  `PaperLib.Dynamics.thickness_mul_middleAlpha_one_half_add_five_sixteenths`,
  `PaperLib.Dynamics.exists_linked_cantor_disjoint_of_mul_lt_one`,
  `PaperLib.Dynamics.exists_linked_cantor_disjoint_iff_mul_lt_one`.
-/

public section

open Filter Set Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Linked Open Intervals and Linked Bounded Sets -/

section LinkedSets

/-- Two nonempty bounded open intervals `(a₁, b₁)` and `(a₂, b₂)` in `ℝ` are **linked** if they
overlap nontrivially and neither open interval contains the other. -/
def LinkedOpenIntervals (a₁ b₁ a₂ b₂ : ℝ) : Prop :=
  a₁ < b₁ ∧ a₂ < b₂ ∧ (Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂).Nonempty ∧
    ¬ Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂ ∧ ¬ Set.Ioo a₂ b₂ ⊆ Set.Ioo a₁ b₁

@[grind =]
theorem linkedOpenIntervals_iff {a₁ b₁ a₂ b₂ : ℝ} :
    LinkedOpenIntervals a₁ b₁ a₂ b₂ ↔
      a₁ < b₁ ∧ a₂ < b₂ ∧ (Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂).Nonempty ∧
        ¬ Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂ ∧ ¬ Set.Ioo a₂ b₂ ⊆ Set.Ioo a₁ b₁ :=
  ⟨fun h ↦ h, fun h ↦ h⟩

lemma linkedOpenIntervals_def (a₁ b₁ a₂ b₂ : ℝ) :
    LinkedOpenIntervals a₁ b₁ a₂ b₂ =
      (a₁ < b₁ ∧ a₂ < b₂ ∧ (Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂).Nonempty ∧
        ¬ Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂ ∧ ¬ Set.Ioo a₂ b₂ ⊆ Set.Ioo a₁ b₁) :=
  propext linkedOpenIntervals_iff

namespace LinkedOpenIntervals

/-- First interval nondegeneracy `a₁ < b₁`. -/
lemma lt_left {a₁ b₁ a₂ b₂ : ℝ} (h : LinkedOpenIntervals a₁ b₁ a₂ b₂) : a₁ < b₁ := h.1

/-- Second interval nondegeneracy `a₂ < b₂`. -/
lemma lt_right {a₁ b₁ a₂ b₂ : ℝ} (h : LinkedOpenIntervals a₁ b₁ a₂ b₂) : a₂ < b₂ := h.2.1

/-- Nonempty overlap of linked open intervals. -/
lemma inter_nonempty {a₁ b₁ a₂ b₂ : ℝ} (h : LinkedOpenIntervals a₁ b₁ a₂ b₂) :
    (Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂).Nonempty := h.2.2.1

/-- The first open interval is not contained in the second. -/
lemma not_subset_left {a₁ b₁ a₂ b₂ : ℝ} (h : LinkedOpenIntervals a₁ b₁ a₂ b₂) :
    ¬ Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂ := h.2.2.2.1

/-- The second open interval is not contained in the first. -/
lemma not_subset_right {a₁ b₁ a₂ b₂ : ℝ} (h : LinkedOpenIntervals a₁ b₁ a₂ b₂) :
    ¬ Set.Ioo a₂ b₂ ⊆ Set.Ioo a₁ b₁ := h.2.2.2.2

/-- Symmetry of `LinkedOpenIntervals`. -/
theorem symm {a₁ b₁ a₂ b₂ : ℝ} (h : LinkedOpenIntervals a₁ b₁ a₂ b₂) :
    LinkedOpenIntervals a₂ b₂ a₁ b₁ :=
  ⟨h.2.1, h.1, Set.inter_comm (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) ▸ h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

end LinkedOpenIntervals

/-- Symmetry equivalence for `LinkedOpenIntervals`. -/
theorem linkedOpenIntervals_comm {a₁ b₁ a₂ b₂ : ℝ} :
    LinkedOpenIntervals a₁ b₁ a₂ b₂ ↔ LinkedOpenIntervals a₂ b₂ a₁ b₁ :=
  ⟨LinkedOpenIntervals.symm, LinkedOpenIntervals.symm⟩

/-- Strict endpoint-interleaving characterization of `LinkedOpenIntervals`. -/
theorem linkedOpenIntervals_iff_lt {a₁ b₁ a₂ b₂ : ℝ} :
    LinkedOpenIntervals a₁ b₁ a₂ b₂ ↔
      (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁) := by
  rw [linkedOpenIntervals_iff]
  constructor
  · rintro ⟨_, _, ⟨x, hx₁, hx₂⟩, hn₁, hn₂⟩
    have ha₂b₁ : a₂ < b₁ := hx₂.1.trans hx₁.2
    have ha₁b₂ : a₁ < b₂ := hx₁.1.trans hx₂.2
    have hor₁ : a₁ < a₂ ∨ b₂ < b₁ := by
      by_contra h
      push Not at h
      exact hn₁ fun y hy ↦ ⟨h.1.trans_lt hy.1, hy.2.trans_le h.2⟩
    have hor₂ : a₂ < a₁ ∨ b₁ < b₂ := by
      by_contra h
      push Not at h
      exact hn₂ fun y hy ↦ ⟨h.1.trans_lt hy.1, hy.2.trans_le h.2⟩
    rcases hor₁ with ha₁a₂ | hb₂b₁
    · rcases hor₂ with ha₂a₁ | hb₁b₂
      · exact absurd (ha₁a₂.trans ha₂a₁) (lt_irrefl _)
      · exact Or.inl ⟨ha₁a₂, ha₂b₁, hb₁b₂⟩
    · rcases hor₂ with ha₂a₁ | hb₁b₂
      · exact Or.inr ⟨ha₂a₁, ha₁b₂, hb₂b₁⟩
      · exact absurd (hb₂b₁.trans hb₁b₂) (lt_irrefl _)
  · rintro (⟨ha₁a₂, ha₂b₁, hb₁b₂⟩ | ⟨ha₂a₁, ha₁b₂, hb₂b₁⟩)
    · refine ⟨ha₁a₂.trans ha₂b₁, ha₂b₁.trans hb₁b₂,
        ⟨(a₂ + b₁) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        fun h ↦ ?_, fun h ↦ ?_⟩
      · have hm : (a₁ + a₂) / 2 ∈ Set.Ioo a₂ b₂ := h ⟨by linarith, by linarith⟩
        linarith [hm.1]
      · have hm : (b₁ + b₂) / 2 ∈ Set.Ioo a₁ b₁ := h ⟨by linarith, by linarith⟩
        linarith [hm.2]
    · refine ⟨ha₁b₂.trans hb₂b₁, ha₂a₁.trans ha₁b₂,
        ⟨(a₁ + b₂) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        fun h ↦ ?_, fun h ↦ ?_⟩
      · have hm : (b₂ + b₁) / 2 ∈ Set.Ioo a₂ b₂ := h ⟨by linarith, by linarith⟩
        linarith [hm.2]
      · have hm : (a₂ + a₁) / 2 ∈ Set.Ioo a₁ b₁ := h ⟨by linarith, by linarith⟩
        linarith [hm.1]

/-- Orientation-preserving affine maps `x ↦ c * x + d` (`0 < c`) preserve `LinkedOpenIntervals`. -/
theorem linkedOpenIntervals_affine_of_pos {a₁ b₁ a₂ b₂ c : ℝ} (hc : 0 < c) (d : ℝ) :
    LinkedOpenIntervals (c * a₁ + d) (c * b₁ + d) (c * a₂ + d) (c * b₂ + d) ↔
      LinkedOpenIntervals a₁ b₁ a₂ b₂ := by
  simp only [linkedOpenIntervals_iff_lt]
  have hlt : ∀ x y : ℝ, c * x + d < c * y + d ↔ x < y :=
    fun x y ↦ ⟨fun h ↦ lt_of_mul_lt_mul_left (by linarith) hc.le,
      fun h ↦ by linarith [mul_lt_mul_of_pos_left h hc]⟩
  simp only [hlt]

/-- Reflection `x ↦ -x` preserves `LinkedOpenIntervals` after reversing interval endpoints. -/
theorem linkedOpenIntervals_neg {a₁ b₁ a₂ b₂ : ℝ} :
    LinkedOpenIntervals (-b₁) (-a₁) (-b₂) (-a₂) ↔ LinkedOpenIntervals a₁ b₁ a₂ b₂ := by
  simp only [linkedOpenIntervals_iff_lt]
  constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith⟩

/-- Orientation-reversing affine maps `x ↦ c * x + d` (`c < 0`) preserve `LinkedOpenIntervals`
after reversing interval endpoints. -/
theorem linkedOpenIntervals_affine_of_neg {a₁ b₁ a₂ b₂ c : ℝ} (hc : c < 0) (d : ℝ) :
    LinkedOpenIntervals (c * b₁ + d) (c * a₁ + d) (c * b₂ + d) (c * a₂ + d) ↔
      LinkedOpenIntervals a₁ b₁ a₂ b₂ := by
  have hneg : 0 < -c := neg_pos.mpr hc
  have key := (linkedOpenIntervals_affine_of_pos (a₁ := -b₁) (b₁ := -a₁) (a₂ := -b₂) (b₂ := -a₂)
    hneg d).trans linkedOpenIntervals_neg
  convert key using 2 <;> ring

/-- Translation `x ↦ x + d` preserves `LinkedOpenIntervals`. -/
theorem linkedOpenIntervals_add_const {a₁ b₁ a₂ b₂ : ℝ} (d : ℝ) :
    LinkedOpenIntervals (a₁ + d) (b₁ + d) (a₂ + d) (b₂ + d) ↔
      LinkedOpenIntervals a₁ b₁ a₂ b₂ := by
  convert linkedOpenIntervals_affine_of_pos (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    zero_lt_one d using 2 <;> ring

/-- Two nonempty bounded subsets `A, B ⊆ ℝ` are **linked** if the open intervals `(sInf A, sSup A)`
and `(sInf B, sSup B)` spanned by their extrema are linked. -/
def LinkedSets (A B : Set ℝ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ BddBelow A ∧ BddAbove A ∧ BddBelow B ∧ BddAbove B ∧
    LinkedOpenIntervals (sInf A) (sSup A) (sInf B) (sSup B)

@[grind =]
theorem linkedSets_iff {A B : Set ℝ} :
    LinkedSets A B ↔
      A.Nonempty ∧ B.Nonempty ∧ BddBelow A ∧ BddAbove A ∧ BddBelow B ∧ BddAbove B ∧
        LinkedOpenIntervals (sInf A) (sSup A) (sInf B) (sSup B) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

lemma linkedSets_def (A B : Set ℝ) :
    LinkedSets A B =
      (A.Nonempty ∧ B.Nonempty ∧ BddBelow A ∧ BddAbove A ∧ BddBelow B ∧ BddAbove B ∧
        LinkedOpenIntervals (sInf A) (sSup A) (sInf B) (sSup B)) :=
  propext linkedSets_iff

namespace LinkedSets

/-- First set is nonempty. -/
lemma nonempty_left {A B : Set ℝ} (h : LinkedSets A B) : A.Nonempty := h.1

/-- Second set is nonempty. -/
lemma nonempty_right {A B : Set ℝ} (h : LinkedSets A B) : B.Nonempty := h.2.1

/-- First set is bounded below. -/
lemma bddBelow_left {A B : Set ℝ} (h : LinkedSets A B) : BddBelow A := h.2.2.1

/-- First set is bounded above. -/
lemma bddAbove_left {A B : Set ℝ} (h : LinkedSets A B) : BddAbove A := h.2.2.2.1

/-- Second set is bounded below. -/
lemma bddBelow_right {A B : Set ℝ} (h : LinkedSets A B) : BddBelow B := h.2.2.2.2.1

/-- Second set is bounded above. -/
lemma bddAbove_right {A B : Set ℝ} (h : LinkedSets A B) : BddAbove B := h.2.2.2.2.2.1

/-- Underlying `LinkedOpenIntervals` on `(sInf A, sSup A)` and `(sInf B, sSup B)`. -/
lemma linkedOpenIntervals {A B : Set ℝ} (h : LinkedSets A B) :
    LinkedOpenIntervals (sInf A) (sSup A) (sInf B) (sSup B) := h.2.2.2.2.2.2

/-- Symmetry of `LinkedSets`. -/
theorem symm {A B : Set ℝ} (h : LinkedSets A B) : LinkedSets B A :=
  ⟨h.nonempty_right, h.nonempty_left, h.bddBelow_right, h.bddAbove_right,
    h.bddBelow_left, h.bddAbove_left, h.linkedOpenIntervals.symm⟩

end LinkedSets

/-- Symmetry equivalence for `LinkedSets`. -/
theorem linkedSets_comm {A B : Set ℝ} : LinkedSets A B ↔ LinkedSets B A :=
  ⟨LinkedSets.symm, LinkedSets.symm⟩

/-- Strict extremal-interleaving characterization of `LinkedSets`. -/
theorem linkedSets_iff_lt {A B : Set ℝ} :
    LinkedSets A B ↔
      A.Nonempty ∧ B.Nonempty ∧ BddBelow A ∧ BddAbove A ∧ BddBelow B ∧ BddAbove B ∧
        ((sInf A < sInf B ∧ sInf B < sSup A ∧ sSup A < sSup B) ∨
          (sInf B < sInf A ∧ sInf A < sSup B ∧ sSup B < sSup A)) := by
  rw [linkedSets_iff, linkedOpenIntervals_iff_lt]

/-- The convex hull of a nonempty compact subset `A ⊆ ℝ` is `[sInf A, sSup A]`. -/
theorem convexHull_eq_Icc_of_isCompact {A : Set ℝ} (hA : IsCompact A) (hne : A.Nonempty) :
    convexHull ℝ A = Set.Icc (sInf A) (sSup A) := by
  refine Subset.antisymm
    (convexHull_min (fun x hx ↦ ⟨csInf_le hA.bddBelow hx, le_csSup hA.bddAbove hx⟩)
      (convex_Icc _ _)) ?_
  exact (convex_convexHull ℝ A).ordConnected.out
    (subset_convexHull ℝ A (hA.sInf_mem hne))
    (subset_convexHull ℝ A (hA.sSup_mem hne))

/-- The interior of the convex hull of any nonempty bounded subset `A ⊆ ℝ` is `(sInf A, sSup A)`.
-/
theorem interior_convexHull_eq_Ioo {A : Set ℝ} (hne : A.Nonempty) (hb₁ : BddBelow A)
    (hb₂ : BddAbove A) :
    interior (convexHull ℝ A) = Set.Ioo (sInf A) (sSup A) := by
  refine Subset.antisymm ?_ (fun x hx ↦ ?_)
  · calc interior (convexHull ℝ A)
        ⊆ interior (Set.Icc (sInf A) (sSup A)) :=
          interior_mono (convexHull_min (fun y hy ↦ ⟨csInf_le hb₁ hy, le_csSup hb₂ hy⟩)
            (convex_Icc _ _))
      _ = Set.Ioo (sInf A) (sSup A) := interior_Icc
  · obtain ⟨y, hyA, hyx⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨z, hzA, hxz⟩ := exists_lt_of_lt_csSup hne hx.2
    have hsub : Set.Icc y z ⊆ convexHull ℝ A :=
      (convex_convexHull ℝ A).ordConnected.out
        (subset_convexHull ℝ A hyA) (subset_convexHull ℝ A hzA)
    have hxIoo : x ∈ interior (Set.Icc y z) := by
      rw [interior_Icc]
      exact ⟨hyx, hxz⟩
    exact interior_mono hsub hxIoo

/-- For a nonempty compact subset `A ⊆ ℝ`, `interior (convexHull ℝ A) = Set.Ioo (sInf A) (sSup A)`.
-/
theorem interior_convexHull_eq_Ioo_of_isCompact {A : Set ℝ} (hA : IsCompact A) (hne : A.Nonempty) :
    interior (convexHull ℝ A) = Set.Ioo (sInf A) (sSup A) :=
  interior_convexHull_eq_Ioo hne hA.bddBelow hA.bddAbove

/-- Convex-hull interior characterization of `LinkedSets` for bounded subsets of `ℝ`. -/
theorem linkedSets_iff_interior_convexHull {A B : Set ℝ}
    (hbA₁ : BddBelow A) (hbA₂ : BddAbove A) (hbB₁ : BddBelow B) (hbB₂ : BddAbove B) :
    LinkedSets A B ↔
      (interior (convexHull ℝ A) ∩ interior (convexHull ℝ B)).Nonempty ∧
        ¬ interior (convexHull ℝ A) ⊆ interior (convexHull ℝ B) ∧
        ¬ interior (convexHull ℝ B) ⊆ interior (convexHull ℝ A) := by
  constructor
  · intro h
    rw [interior_convexHull_eq_Ioo h.nonempty_left hbA₁ hbA₂,
      interior_convexHull_eq_Ioo h.nonempty_right hbB₁ hbB₂]
    exact ⟨h.linkedOpenIntervals.inter_nonempty, h.linkedOpenIntervals.not_subset_left,
      h.linkedOpenIntervals.not_subset_right⟩
  · rintro ⟨hinter, hn₁, hn₂⟩
    have hneA : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty, interior_empty,
        Set.empty_inter] at hinter
      exact Set.not_nonempty_empty hinter
    have hneB : B.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty, interior_empty,
        Set.inter_empty] at hinter
      exact Set.not_nonempty_empty hinter
    rw [interior_convexHull_eq_Ioo hneA hbA₁ hbA₂,
      interior_convexHull_eq_Ioo hneB hbB₁ hbB₂] at hinter hn₁ hn₂
    obtain ⟨x, hxA, hxB⟩ := hinter
    exact ⟨hneA, hneB, hbA₁, hbA₂, hbB₁, hbB₂,
      hxA.1.trans hxA.2, hxB.1.trans hxB.2, ⟨x, hxA, hxB⟩, hn₁, hn₂⟩

/-- Convex-hull interior characterization of `LinkedSets` for compact subsets of `ℝ`. -/
theorem linkedSets_iff_interior_convexHull_of_isCompact {A B : Set ℝ}
    (hA : IsCompact A) (hB : IsCompact B) :
    LinkedSets A B ↔
      (interior (convexHull ℝ A) ∩ interior (convexHull ℝ B)).Nonempty ∧
        ¬ interior (convexHull ℝ A) ⊆ interior (convexHull ℝ B) ∧
        ¬ interior (convexHull ℝ B) ⊆ interior (convexHull ℝ A) :=
  linkedSets_iff_interior_convexHull hA.bddBelow hA.bddAbove hB.bddBelow hB.bddAbove

private lemma csInf_affine_pos {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    sInf ((fun x ↦ c * x + d) '' S) = c * sInf S + d := by
  have ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow ((fun x ↦ c * x + d) '' S) :=
    ⟨c * m + d, by rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hm hx) hc.le]⟩
  refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨x, hx, hxeq⟩ ↦ by
    rw [← hxeq]; linarith [mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc.le])
  have hle : (sInf ((fun x ↦ c * x + d) '' S) - d) / c ≤ sInf S := le_csInf hne fun x hx ↦ by
    rw [div_le_iff₀ hc]; linarith [csInf_le hbdd' ⟨x, hx, rfl⟩]
  rw [div_le_iff₀ hc] at hle; linarith

private lemma csSup_affine_pos {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    sSup ((fun x ↦ c * x + d) '' S) = c * sSup S + d := by
  have ⟨m, hm⟩ := hbdd
  have hbdd' : BddAbove ((fun x ↦ c * x + d) '' S) :=
    ⟨c * m + d, by rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hm hx) hc.le]⟩
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, hxeq⟩ ↦ by
    rw [← hxeq]; linarith [mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc.le]) ?_
  have hle : sSup S ≤ (sSup ((fun x ↦ c * x + d) '' S) - d) / c := csSup_le hne fun x hx ↦ by
    rw [le_div_iff₀ hc]; linarith [le_csSup hbdd' ⟨x, hx, rfl⟩]
  rw [le_div_iff₀ hc] at hle; linarith

private lemma linkedSets_affine_image_of_pos {A B : Set ℝ} {c : ℝ} (hc : 0 < c) (d : ℝ)
    (h : LinkedSets A B) :
    LinkedSets ((fun x ↦ c * x + d) '' A) ((fun x ↦ c * x + d) '' B) := by
  obtain ⟨mA, hmA⟩ := h.bddBelow_left
  obtain ⟨MA, hMA⟩ := h.bddAbove_left
  obtain ⟨mB, hmB⟩ := h.bddBelow_right
  obtain ⟨MB, hMB⟩ := h.bddAbove_right
  refine ⟨h.nonempty_left.image _, h.nonempty_right.image _,
    ⟨c * mA + d, by rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hmA hx) hc.le]⟩,
    ⟨c * MA + d, by rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hMA hx) hc.le]⟩,
    ⟨c * mB + d, by rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hmB hx) hc.le]⟩,
    ⟨c * MB + d, by rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hMB hx) hc.le]⟩,
    ?_⟩
  rw [csInf_affine_pos h.nonempty_left h.bddBelow_left hc d,
    csSup_affine_pos h.nonempty_left h.bddAbove_left hc d,
    csInf_affine_pos h.nonempty_right h.bddBelow_right hc d,
    csSup_affine_pos h.nonempty_right h.bddAbove_right hc d]
  exact (linkedOpenIntervals_affine_of_pos hc d).mpr h.linkedOpenIntervals

private lemma linkedSets_neg_image {A B : Set ℝ} (h : LinkedSets A B) :
    LinkedSets (Neg.neg '' A) (Neg.neg '' B) := by
  obtain ⟨mA, hmA⟩ := h.bddBelow_left
  obtain ⟨MA, hMA⟩ := h.bddAbove_left
  obtain ⟨mB, hmB⟩ := h.bddBelow_right
  obtain ⟨MB, hMB⟩ := h.bddAbove_right
  have hInf : ∀ {S : Set ℝ}, S.Nonempty → BddAbove S → sInf (Neg.neg '' S) = -sSup S := by
    intro S hne ⟨M, hM⟩
    have hbdd' : BddBelow (Neg.neg '' S) := ⟨-M, by rintro _ ⟨x, hx, rfl⟩; linarith [hM hx]⟩
    refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨x, hx, hxeq⟩ ↦ by
      rw [← hxeq]; linarith [le_csSup ⟨M, hM⟩ hx])
    have hle : sSup S ≤ -sInf (Neg.neg '' S) :=
      csSup_le hne fun x hx ↦ by linarith [csInf_le hbdd' ⟨x, hx, rfl⟩]
    linarith
  have hSup : ∀ {S : Set ℝ}, S.Nonempty → BddBelow S → sSup (Neg.neg '' S) = -sInf S := by
    intro S hne ⟨m, hm⟩
    have key := hInf (hne.image Neg.neg) ⟨-m, by rintro _ ⟨x, hx, rfl⟩; linarith [hm hx]⟩
    have himg : Neg.neg '' (Neg.neg '' S) = S := by ext x; simp
    rw [himg] at key; linarith
  refine ⟨h.nonempty_left.image _, h.nonempty_right.image _,
    ⟨-MA, by rintro _ ⟨x, hx, rfl⟩; linarith [hMA hx]⟩,
    ⟨-mA, by rintro _ ⟨x, hx, rfl⟩; linarith [hmA hx]⟩,
    ⟨-MB, by rintro _ ⟨x, hx, rfl⟩; linarith [hMB hx]⟩,
    ⟨-mB, by rintro _ ⟨x, hx, rfl⟩; linarith [hmB hx]⟩, ?_⟩
  rw [hInf h.nonempty_left h.bddAbove_left, hSup h.nonempty_left h.bddBelow_left,
    hInf h.nonempty_right h.bddAbove_right, hSup h.nonempty_right h.bddBelow_right]
  exact linkedOpenIntervals_neg.mpr h.linkedOpenIntervals

/-- Reflection `x ↦ -x` preserves `LinkedSets`. -/
theorem linkedSets_neg_image_iff {A B : Set ℝ} :
    LinkedSets (Neg.neg '' A) (Neg.neg '' B) ↔ LinkedSets A B := by
  refine ⟨fun h ↦ ?_, linkedSets_neg_image⟩
  have h' := linkedSets_neg_image h
  have hEq (S : Set ℝ) : Neg.neg '' (Neg.neg '' S) = S := by ext x; simp
  rwa [hEq, hEq] at h'

/-- Any nondegenerate affine map `x ↦ c * x + d` (`c ≠ 0`) preserves `LinkedSets`. -/
theorem linkedSets_affine_image_iff {A B : Set ℝ} {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    LinkedSets ((fun x ↦ c * x + d) '' A) ((fun x ↦ c * x + d) '' B) ↔ LinkedSets A B := by
  have forward : ∀ {X Y : Set ℝ} {a : ℝ}, a ≠ 0 → ∀ b : ℝ,
      LinkedSets X Y → LinkedSets ((fun x ↦ a * x + b) '' X) ((fun x ↦ a * x + b) '' Y) := by
    intro X Y a ha b hXY
    rcases lt_or_gt_of_ne ha with haneg | hapos
    · have h1 := linkedSets_affine_image_of_pos (neg_pos.mpr haneg) b (linkedSets_neg_image hXY)
      have heq : ∀ S : Set ℝ,
          (fun x ↦ -a * x + b) '' (Neg.neg '' S) = (fun x ↦ a * x + b) '' S := by
        intro S; ext y; simp [Set.mem_image]
      rwa [heq, heq] at h1
    · exact linkedSets_affine_image_of_pos hapos b hXY
  refine ⟨fun h ↦ ?_, forward hc d⟩
  have hinv := forward (inv_ne_zero hc) (-c⁻¹ * d) h
  have heq : ∀ S : Set ℝ,
      (fun x ↦ c⁻¹ * x + -c⁻¹ * d) '' ((fun x ↦ c * x + d) '' S) = S := by
    intro S; ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      convert hz using 1; field_simp [hc]; ring
    · intro hx
      refine ⟨c * x + d, ⟨x, hx, rfl⟩, ?_⟩
      field_simp [hc]; ring
  rwa [heq, heq] at hinv

/-- Translation `x ↦ x + d` preserves `LinkedSets`. -/
theorem linkedSets_add_const_image_iff {A B : Set ℝ} (d : ℝ) :
    LinkedSets ((fun x ↦ x + d) '' A) ((fun x ↦ x + d) '' B) ↔ LinkedSets A B := by
  simpa using linkedSets_affine_image_iff (A := A) (B := B) one_ne_zero d

end LinkedSets

/-! ### Section 2: The Classical Newhouse Gap Lemma -/

section GapLemma

/-- For nonempty compact subsets `K₁, K₂ ⊆ ℝ`, `K₁` is contained in no gap of `K₂` if and only if
their convex hulls intersect and `K₁` is contained in no bounded gap of `K₂`. -/
theorem forall_isCantorGap_not_subset_iff {K₁ K₂ : Set ℝ}
    (hK₁ : IsCompact K₁) (hne₁ : K₁.Nonempty) (hK₂ : IsCompact K₂) (hne₂ : K₂.Nonempty) :
    (∀ U, IsCantorGap K₂ U → ¬ K₁ ⊆ U) ↔
      (convexHull ℝ K₁ ∩ convexHull ℝ K₂).Nonempty ∧
        ∀ a b, BoundedGap K₂ a b → ¬ K₁ ⊆ Set.Ioo a b := by
  rw [convexHull_eq_Icc_of_isCompact hK₁ hne₁, convexHull_eq_Icc_of_isCompact hK₂ hne₂]
  have hm₁ : sInf K₁ ∈ K₁ := hK₁.sInf_mem hne₁
  have hM₁ : sSup K₁ ∈ K₁ := hK₁.sSup_mem hne₁
  have hm₁M₁ : sInf K₁ ≤ sSup K₁ := csInf_le hK₁.bddBelow hM₁
  have hm₂M₂ : sInf K₂ ≤ sSup K₂ := csInf_le hK₂.bddBelow (hK₂.sSup_mem hne₂)
  constructor
  · intro h
    have hIio : ¬ K₁ ⊆ Set.Iio (sInf K₂) :=
      h _ ((isCantorGap_iff_of_isCompact_nonempty hK₂ hne₂).mpr (Or.inl rfl))
    have hIoi : ¬ K₁ ⊆ Set.Ioi (sSup K₂) :=
      h _ ((isCantorGap_iff_of_isCompact_nonempty hK₂ hne₂).mpr (Or.inr (Or.inl rfl)))
    obtain ⟨x, hxK₁, hxge⟩ := Set.not_subset.mp hIio
    obtain ⟨y, hyK₁, hyle⟩ := Set.not_subset.mp hIoi
    have hm₂_le_M₁ : sInf K₂ ≤ sSup K₁ := (not_lt.mp hxge).trans (le_csSup hK₁.bddAbove hxK₁)
    have hm₁_le_M₂ : sInf K₁ ≤ sSup K₂ := (csInf_le hK₁.bddBelow hyK₁).trans (not_lt.mp hyle)
    refine ⟨⟨max (sInf K₁) (sInf K₂),
        ⟨le_max_left _ _, max_le hm₁M₁ hm₂_le_M₁⟩,
        ⟨le_max_right _ _, max_le hm₁_le_M₂ hm₂M₂⟩⟩, fun a b hgap ↦ ?_⟩
    exact h _ ((isCantorGap_iff_of_isCompact_nonempty hK₂ hne₂).mpr
      (Or.inr (Or.inr ⟨a, b, hgap, rfl⟩)))
  · rintro ⟨⟨z, hz₁, hz₂⟩, hbg⟩ U hU
    rcases (isCantorGap_iff_of_isCompact_nonempty hK₂ hne₂).mp hU with
      rfl | rfl | ⟨a, b, hgap, rfl⟩
    · intro hsub
      have hlt : sSup K₁ < sInf K₂ := hsub hM₁
      linarith [hz₁.2, hz₂.1]
    · intro hsub
      have hlt : sSup K₂ < sInf K₁ := hsub hm₁
      linarith [hz₁.1, hz₂.2]
    · exact hbg a b hgap

/-- One-sided existence of a linked bounded-gap pair when `sInf K₂ < sInf K₁ < sSup K₂` and
`Disjoint K₁ K₂`. -/
private lemma exists_linked_boundedGap_of_csInf_lt {K₁ K₂ : Set ℝ}
    (hK₁ : IsCompact K₁) (hne₁ : K₁.Nonempty) (hK₂ : IsCompact K₂) (hne₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hm : sInf K₂ < sInf K₁) (hmM : sInf K₁ < sSup K₂)
    (h₁ : ∀ a b, BoundedGap K₂ a b → ¬ K₁ ⊆ Set.Ioo a b) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, BoundedGap K₁ a₁ b₁ ∧ BoundedGap K₂ a₂ b₂ ∧
      LinkedOpenIntervals a₁ b₁ a₂ b₂ := by
  have hm₁_mem : sInf K₁ ∈ K₁ := hK₁.sInf_mem hne₁
  have hM₁_mem : sSup K₁ ∈ K₁ := hK₁.sSup_mem hne₁
  have hm₁_not : sInf K₁ ∉ K₂ := Set.disjoint_left.mp hdisj hm₁_mem
  obtain ⟨a₂, b₂, hg₂, ha₂m₁, hm₁b₂⟩ :=
    exists_boundedGap_mem_of_mem_Ioo_sdiff hK₂ hne₂ ⟨⟨hm, hmM⟩, hm₁_not⟩
  have hb₂_not : b₂ ∉ K₁ := Set.disjoint_right.mp hdisj hg₂.right_mem
  have hb₂_lt_M₁ : b₂ < sSup K₁ := by
    by_contra hle
    have hM₁_lt_b₂ : sSup K₁ < b₂ :=
      lt_of_le_of_ne (not_lt.mp hle) (fun heq ↦ hb₂_not (heq ▸ hM₁_mem))
    exact h₁ a₂ b₂ hg₂ fun x hx ↦
      ⟨ha₂m₁.trans_le (csInf_le hK₁.bddBelow hx), (le_csSup hK₁.bddAbove hx).trans_lt hM₁_lt_b₂⟩
  obtain ⟨a₁, b₁, hg₁, ha₁b₂, hb₂b₁⟩ :=
    exists_boundedGap_mem_of_mem_Ioo_sdiff hK₁ hne₁ ⟨⟨hm₁b₂, hb₂_lt_M₁⟩, hb₂_not⟩
  have hm₁_le_a₁ : sInf K₁ ≤ a₁ := csInf_le hK₁.bddBelow hg₁.left_mem
  exact ⟨a₁, b₁, a₂, b₂, hg₁, hg₂,
    linkedOpenIntervals_iff_lt.mpr (Or.inr ⟨ha₂m₁.trans_le hm₁_le_a₁, ha₁b₂, hb₂b₁⟩)⟩

/-- Core bridge step on a minimal-total-length linked bounded-gap pair ordered as
`a₁ < a₂ < b₁ < b₂`: forces `thickness K₁ * thickness K₂ < 1`. -/
private lemma thickness_mul_lt_one_of_minimal_linked_boundedGap {K₁ K₂ : Set ℝ}
    (hK₁ : Descriptive.IsCantorSet K₁) (hK₂ : Descriptive.IsCantorSet K₂)
    (hdisj : Disjoint K₁ K₂) {a₁ b₁ a₂ b₂ : ℝ}
    (hg₁ : BoundedGap K₁ a₁ b₁) (hg₂ : BoundedGap K₂ a₂ b₂)
    (hord : a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂)
    (hmin : ∀ a₁' b₁' a₂' b₂' : ℝ,
      BoundedGap K₁ a₁' b₁' → BoundedGap K₂ a₂' b₂' → LinkedOpenIntervals a₁' b₁' a₂' b₂' →
        (b₁ - a₁) + (b₂ - a₂) ≤ (b₁' - a₁') + (b₂' - a₂')) :
    thickness K₁ * thickness K₂ < 1 := by
  let c₁ : ℝ := rightBridgeEndpoint K₁ b₁ (b₁ - a₁)
  let c₂ : ℝ := leftBridgeEndpoint K₂ a₂ (b₂ - a₂)
  have hR₁ : IsRightGapEndpoint K₁ b₁ := ⟨a₁, hg₁⟩
  have hL₂ : IsLeftGapEndpoint K₂ a₂ := ⟨b₂, hg₂⟩
  have hnL₁ : ¬ IsLeftGapEndpoint K₁ b₁ := not_isLeftGapEndpoint_of_isRightGapEndpoint hK₁ hR₁
  have hnR₂ : ¬ IsRightGapEndpoint K₂ a₂ := not_isRightGapEndpoint_of_isLeftGapEndpoint hK₂ hL₂
  have hc₁_mem : c₁ ∈ K₁ :=
    rightBridgeEndpoint_mem_of_isCompact hK₁.isCompact hK₁.nonempty b₁ hg₁.sub_pos
  have hc₂_mem : c₂ ∈ K₂ :=
    leftBridgeEndpoint_mem_of_isCompact hK₂.isCompact hK₂.nonempty a₂ hg₂.sub_pos
  have hc₁_lt_b₂ : c₁ < b₂ := by
    by_contra hle
    have hb₂_not : b₂ ∉ K₁ := Set.disjoint_right.mp hdisj hg₂.right_mem
    have hb₂_lt_c₁ : b₂ < c₁ := lt_of_le_of_ne (not_lt.mp hle) (fun heq ↦ hb₂_not (heq ▸ hc₁_mem))
    have hb₂_mem_Ioo : b₂ ∈ Set.Ioo (sInf K₁) (sSup K₁) \ K₁ :=
      ⟨⟨(csInf_le hK₁.isCompact.bddBelow hg₁.left_mem).trans_lt (hg₁.lt.trans hord.2.2),
        hb₂_lt_c₁.trans_le
          (rightBridgeEndpoint_le_sSup hK₁.isCompact hK₁.nonempty b₁ (b₁ - a₁))⟩, hb₂_not⟩
    obtain ⟨a₁', b₁', hg₁', ha₁'b₂, hb₂b₁'⟩ :=
      exists_boundedGap_mem_of_mem_Ioo_sdiff hK₁.isCompact hK₁.nonempty hb₂_mem_Ioo
    have hb₁_lt_a₁' : b₁ < a₁' :=
      lt_of_boundedGap_of_mem_of_not_isLeftGapEndpoint hg₁.right_mem hnL₁ hg₁'
        (hord.2.2.trans hb₂b₁')
    have hlen₁ : b₁' - a₁' < b₁ - a₁ :=
      gap_length_lt_of_lt_rightBridgeEndpoint hK₁.isCompact hb₁_lt_a₁'
        (ha₁'b₂.trans hb₂_lt_c₁) hg₁'
    have hlink' : LinkedOpenIntervals a₁' b₁' a₂ b₂ :=
      linkedOpenIntervals_iff_lt.mpr (Or.inr ⟨hord.2.1.trans hb₁_lt_a₁', ha₁'b₂, hb₂b₁'⟩)
    linarith [hmin a₁' b₁' a₂ b₂ hg₁' hg₂ hlink']
  have ha₁_lt_c₂ : a₁ < c₂ := by
    by_contra hle
    have ha₁_not : a₁ ∉ K₂ := Set.disjoint_left.mp hdisj hg₁.left_mem
    have hc₂_lt_a₁ : c₂ < a₁ := lt_of_le_of_ne (not_lt.mp hle) (fun heq ↦ ha₁_not (heq ▸ hc₂_mem))
    have ha₁_mem_Ioo : a₁ ∈ Set.Ioo (sInf K₂) (sSup K₂) \ K₂ :=
      ⟨⟨(csInf_le_leftBridgeEndpoint hK₂.isCompact hK₂.nonempty a₂ (b₂ - a₂)).trans_lt hc₂_lt_a₁,
        hord.1.trans (hg₂.lt.trans_le (le_csSup hK₂.isCompact.bddAbove hg₂.right_mem))⟩, ha₁_not⟩
    obtain ⟨a₂', b₂', hg₂', ha₂'a₁, ha₁b₂'⟩ :=
      exists_boundedGap_mem_of_mem_Ioo_sdiff hK₂.isCompact hK₂.nonempty ha₁_mem_Ioo
    have hb₂'_lt_a₂ : b₂' < a₂ :=
      lt_of_boundedGap_of_mem_of_not_isRightGapEndpoint hg₂.left_mem hnR₂ hg₂'
        (ha₂'a₁.trans hord.1)
    have hlen₂ : b₂' - a₂' < b₂ - a₂ :=
      gap_length_lt_of_leftBridgeEndpoint_lt hK₂.isCompact hb₂'_lt_a₂
        (hc₂_lt_a₁.trans ha₁b₂') hg₂'
    have hlink' : LinkedOpenIntervals a₁ b₁ a₂' b₂' :=
      linkedOpenIntervals_iff_lt.mpr (Or.inr ⟨ha₂'a₁, ha₁b₂', hb₂'_lt_a₂.trans hord.2.1⟩)
    linarith [hmin a₁ b₁ a₂' b₂' hg₁ hg₂' hlink']
  have ht₁ : thickness K₁ < (b₂ - a₂) / (b₁ - a₁) := by
    calc thickness K₁ ≤ localThickness K₁ b₁ :=
          thickness_le_localThickness hK₁ (isBoundedGapEndpoint_iff.mpr (Or.inr hR₁))
      _ = (c₁ - b₁) / (b₁ - a₁) := localThickness_of_boundedGap_right hg₁
      _ < (b₂ - a₂) / (b₁ - a₁) := div_lt_div_of_pos_right (by linarith [hord.2.1]) hg₁.sub_pos
  have ht₂ : thickness K₂ < (b₁ - a₁) / (b₂ - a₂) := by
    calc thickness K₂ ≤ localThickness K₂ a₂ :=
          thickness_le_localThickness hK₂ (isBoundedGapEndpoint_iff.mpr (Or.inl hL₂))
      _ = (a₂ - c₂) / (b₂ - a₂) := localThickness_of_boundedGap_left_of_isCantorSet hK₂ hg₂
      _ < (b₁ - a₁) / (b₂ - a₂) := div_lt_div_of_pos_right (by linarith [hord.2.1]) hg₂.sub_pos
  have hpos₂ : 0 < (b₁ - a₁) / (b₂ - a₂) := div_pos hg₁.sub_pos hg₂.sub_pos
  calc thickness K₁ * thickness K₂
      ≤ thickness K₁ * ((b₁ - a₁) / (b₂ - a₂)) :=
        mul_le_mul_of_nonneg_left ht₂.le (thickness_nonneg hK₁)
    _ < ((b₂ - a₂) / (b₁ - a₁)) * ((b₁ - a₁) / (b₂ - a₂)) :=
        mul_lt_mul_of_pos_right ht₁ hpos₂
    _ = 1 := by field_simp [hg₁.sub_pos.ne', hg₂.sub_pos.ne']

/-- **Newhouse Gap Lemma** (Newhouse 1970, 1979; Palis–Takens 1993): if `K₁, K₂ ⊆ ℝ` are Cantor
sets with `1 ≤ thickness K₁ * thickness K₂` and neither Cantor set is contained in any gap of the
other, then `(K₁ ∩ K₂).Nonempty`. -/
theorem newhouse_gap_lemma {K₁ K₂ : Set ℝ}
    (hK₁ : Descriptive.IsCantorSet K₁) (hK₂ : Descriptive.IsCantorSet K₂)
    (htau : 1 ≤ thickness K₁ * thickness K₂)
    (h₁ : ∀ U, IsCantorGap K₂ U → ¬ K₁ ⊆ U)
    (h₂ : ∀ U, IsCantorGap K₁ U → ¬ K₂ ⊆ U) :
    (K₁ ∩ K₂).Nonempty := by
  by_contra hempty
  have hdisj : Disjoint K₁ K₂ := Set.disjoint_iff_inter_eq_empty.mpr
    (Set.not_nonempty_iff_eq_empty.mp hempty)
  obtain ⟨hconv, hbg₁⟩ :=
    (forall_isCantorGap_not_subset_iff hK₁.isCompact hK₁.nonempty hK₂.isCompact hK₂.nonempty).mp h₁
  obtain ⟨_, hbg₂⟩ :=
    (forall_isCantorGap_not_subset_iff hK₂.isCompact hK₂.nonempty hK₁.isCompact hK₁.nonempty).mp h₂
  rw [convexHull_eq_Icc_of_isCompact hK₁.isCompact hK₁.nonempty,
    convexHull_eq_Icc_of_isCompact hK₂.isCompact hK₂.nonempty] at hconv
  obtain ⟨z, hz₁, hz₂⟩ := hconv
  have hm₁_lt_M₂ : sInf K₁ < sSup K₂ := lt_of_le_of_ne (hz₁.1.trans hz₂.2)
    (fun heq ↦ Set.disjoint_left.mp hdisj (PaperLib.Descriptive.IsCantorSet.csInf_mem hK₁)
      (heq ▸ PaperLib.Descriptive.IsCantorSet.csSup_mem hK₂))
  have hm₂_lt_M₁ : sInf K₂ < sSup K₁ := lt_of_le_of_ne (hz₂.1.trans hz₁.2)
    (fun heq ↦ Set.disjoint_left.mp hdisj
      (heq ▸ PaperLib.Descriptive.IsCantorSet.csSup_mem hK₁)
      (PaperLib.Descriptive.IsCantorSet.csInf_mem hK₂))
  have hex_linked : ∃ a₁ b₁ a₂ b₂ : ℝ,
      BoundedGap K₁ a₁ b₁ ∧ BoundedGap K₂ a₂ b₂ ∧ LinkedOpenIntervals a₁ b₁ a₂ b₂ := by
    rcases lt_trichotomy (sInf K₂) (sInf K₁) with hm | heq | hm
    · exact exists_linked_boundedGap_of_csInf_lt hK₁.isCompact hK₁.nonempty
        hK₂.isCompact hK₂.nonempty hdisj hm hm₁_lt_M₂ hbg₁
    · exact absurd (heq ▸ PaperLib.Descriptive.IsCantorSet.csInf_mem hK₂)
        (Set.disjoint_left.mp hdisj (PaperLib.Descriptive.IsCantorSet.csInf_mem hK₁))
    · obtain ⟨a₂, b₂, a₁, b₁, hg₂, hg₁, hlink⟩ :=
        exists_linked_boundedGap_of_csInf_lt hK₂.isCompact hK₂.nonempty
          hK₁.isCompact hK₁.nonempty hdisj.symm hm hm₂_lt_M₁ hbg₂
      exact ⟨a₁, b₁, a₂, b₂, hg₁, hg₂, hlink.symm⟩
  let D : Set ℝ := (fun p : ℝ × ℝ ↦ |p.1 - p.2|) '' (K₁ ×ˢ K₂)
  have hD_compact : IsCompact D :=
    (hK₁.isCompact.prod hK₂.isCompact).image (continuous_fst.sub continuous_snd).abs
  have hD_ne : D.Nonempty := (hK₁.nonempty.prod hK₂.nonempty).image _
  let δ₀ : ℝ := sInf D
  have hδ₀_pos : 0 < δ₀ := by
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩ := hD_compact.sInf_mem hD_ne
    dsimp [δ₀]
    rw [← heq]
    exact abs_pos.mpr (sub_ne_zero.mpr fun hxy ↦ Set.disjoint_left.mp hdisj hx (hxy ▸ hy))
  have hδ₀_le : ∀ x ∈ K₁, ∀ y ∈ K₂, δ₀ ≤ |x - y| :=
    fun x hx y hy ↦ csInf_le hD_compact.bddBelow ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  let Lset : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | BoundedGap K₁ q.1.1 q.1.2 ∧ BoundedGap K₂ q.2.1 q.2.2 ∧
      LinkedOpenIntervals q.1.1 q.1.2 q.2.1 q.2.2}
  have hLset_ne : Lset.Nonempty := by
    obtain ⟨a₁, b₁, a₂, b₂, hg₁, hg₂, hlink⟩ := hex_linked
    exact ⟨((a₁, b₁), (a₂, b₂)), hg₁, hg₂, hlink⟩
  have hLset_fin : Lset.Finite := by
    refine ((finite_boundedGap_gt hK₁.isCompact hδ₀_pos).prod
      (finite_boundedGap_gt hK₂.isCompact hδ₀_pos)).subset ?_
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ⟨hg₁, hg₂, hlink⟩
    rcases linkedOpenIntervals_iff_lt.mp hlink with ⟨ha₁a₂, ha₂b₁, hb₁b₂⟩ | ⟨ha₂a₁, ha₁b₂, hb₂b₁⟩
    · have hsep := hδ₀_le b₁ hg₁.right_mem a₂ hg₂.left_mem
      rw [abs_of_pos (sub_pos.mpr ha₂b₁)] at hsep
      exact ⟨⟨hg₁, by linarith⟩, ⟨hg₂, by linarith⟩⟩
    · have hsep := hδ₀_le a₁ hg₁.left_mem b₂ hg₂.right_mem
      rw [abs_of_neg (sub_neg.mpr ha₁b₂)] at hsep
      exact ⟨⟨hg₁, by linarith⟩, ⟨hg₂, by linarith⟩⟩
  let sumLen : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ (q.1.2 - q.1.1) + (q.2.2 - q.2.1)
  obtain ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, ⟨hg₁, hg₂, hlink⟩, hsum_eq⟩ :=
    (hLset_ne.image sumLen).csInf_mem (hLset_fin.image sumLen)
  have hmin : ∀ a₁' b₁' a₂' b₂' : ℝ,
      BoundedGap K₁ a₁' b₁' → BoundedGap K₂ a₂' b₂' → LinkedOpenIntervals a₁' b₁' a₂' b₂' →
        (b₁ - a₁) + (b₂ - a₂) ≤ (b₁' - a₁') + (b₂' - a₂') := by
    intro a₁' b₁' a₂' b₂' hg₁' hg₂' hlink'
    have hle := csInf_le (hLset_fin.image sumLen).bddBelow
      ⟨((a₁', b₁'), (a₂', b₂')), ⟨hg₁', hg₂', hlink'⟩, rfl⟩
    simpa [sumLen, ← hsum_eq] using hle
  have hlt_one : thickness K₁ * thickness K₂ < 1 := by
    rcases linkedOpenIntervals_iff_lt.mp hlink with hord | hord
    · exact thickness_mul_lt_one_of_minimal_linked_boundedGap hK₁ hK₂ hdisj hg₁ hg₂ hord hmin
    · rw [mul_comm]
      exact thickness_mul_lt_one_of_minimal_linked_boundedGap hK₂ hK₁ hdisj.symm hg₂ hg₁ hord
        fun a₂' b₂' a₁' b₁' hg₂' hg₁' hlink' ↦ by
          linarith [hmin a₁' b₁' a₂' b₂' hg₁' hg₂' hlink'.symm]
  exact hlt_one.not_ge htau

/-- Bounded-gap and convex-hull formulation of `newhouse_gap_lemma`. -/
theorem newhouse_gap_lemma_of_convexHull {K₁ K₂ : Set ℝ}
    (hK₁ : Descriptive.IsCantorSet K₁) (hK₂ : Descriptive.IsCantorSet K₂)
    (htau : 1 ≤ thickness K₁ * thickness K₂)
    (hconv : (convexHull ℝ K₁ ∩ convexHull ℝ K₂).Nonempty)
    (h₁ : ∀ a b, BoundedGap K₂ a b → ¬ K₁ ⊆ Set.Ioo a b)
    (h₂ : ∀ a b, BoundedGap K₁ a b → ¬ K₂ ⊆ Set.Ioo a b) :
    (K₁ ∩ K₂).Nonempty :=
  newhouse_gap_lemma hK₁ hK₂ htau
    ((forall_isCantorGap_not_subset_iff hK₁.isCompact hK₁.nonempty hK₂.isCompact hK₂.nonempty).mpr
      ⟨hconv, h₁⟩)
    ((forall_isCantorGap_not_subset_iff hK₂.isCompact hK₂.nonempty hK₁.isCompact hK₁.nonempty).mpr
      ⟨Set.inter_comm (convexHull ℝ K₁) (convexHull ℝ K₂) ▸ hconv, h₂⟩)

end GapLemma

/-! ### Section 3: Linked Cantor Sets Corollary -/

section LinkedCantor

/-- If `K₁` and `K₂` are linked compact subsets of `ℝ`, then `K₁` is contained in no gap of `K₂`.
-/
theorem not_subset_isCantorGap_of_linkedSets {K₁ K₂ U : Set ℝ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hlink : LinkedSets K₁ K₂)
    (hU : IsCantorGap K₂ U) :
    ¬ K₁ ⊆ U := by
  intro hsub
  have hm₁ : sInf K₁ ∈ U := hsub (hK₁.sInf_mem hlink.nonempty_left)
  have hM₁ : sSup K₁ ∈ U := hsub (hK₁.sSup_mem hlink.nonempty_left)
  obtain ⟨x, hx₁, hx₂⟩ := hlink.linkedOpenIntervals.inter_nonempty
  rcases (isCantorGap_iff_of_isCompact_nonempty hK₂ hlink.nonempty_right).mp hU with
    rfl | rfl | ⟨a, b, hgap, rfl⟩
  · have hlt : sSup K₁ < sInf K₂ := hM₁
    linarith [hx₁.2, hx₂.1]
  · have hlt : sSup K₂ < sInf K₁ := hm₁
    linarith [hx₁.1, hx₂.2]
  · exact hlink.linkedOpenIntervals.not_subset_left fun y hy ↦
      ⟨(csInf_le hK₂.bddBelow hgap.left_mem).trans_lt (hm₁.1.trans hy.1),
        (hy.2.trans hM₁.2).trans_le (le_csSup hK₂.bddAbove hgap.right_mem)⟩

/-- Any two linked Cantor sets `K₁, K₂ ⊆ ℝ` with `1 ≤ thickness K₁ * thickness K₂` have nonempty
intersection. -/
theorem nonempty_inter_of_linked_cantor {K₁ K₂ : Set ℝ}
    (hK₁ : Descriptive.IsCantorSet K₁) (hK₂ : Descriptive.IsCantorSet K₂)
    (hlink : LinkedSets K₁ K₂) (htau : 1 ≤ thickness K₁ * thickness K₂) :
    (K₁ ∩ K₂).Nonempty :=
  newhouse_gap_lemma hK₁ hK₂ htau
    (fun _ hU ↦ not_subset_isCantorGap_of_linkedSets hK₁.isCompact hK₂.isCompact hlink hU)
    (fun _ hU ↦ not_subset_isCantorGap_of_linkedSets hK₂.isCompact hK₁.isCompact hlink.symm hU)

/-- For every shift `d ∈ (0, 1)`, the classical middle-thirds Cantor set `cantorSet` intersects its
translate `(· + d) '' cantorSet`. -/
theorem nonempty_inter_cantorSet_add_of_mem_Ioo {d : ℝ} (hd : d ∈ Set.Ioo 0 1) :
    (cantorSet ∩ ((fun x ↦ x + d) '' cantorSet)).Nonempty := by
  have hK₁ : Descriptive.IsCantorSet cantorSet := PaperLib.Descriptive.isCantorSet_cantorSet
  have hK₂ : Descriptive.IsCantorSet ((fun x ↦ x + d) '' cantorSet) :=
    (isCantorSet_add_const_image_iff d).mpr hK₁
  have hinf₂ : sInf ((fun x ↦ x + d) '' cantorSet) = d := by
    simpa [csInf_cantorSet] using
      sInf_affine_image_of_pos hK₁.isCompact hK₁.nonempty zero_lt_one d
  have hsup₂ : sSup ((fun x ↦ x + d) '' cantorSet) = 1 + d := by
    simpa [csSup_cantorSet] using
      sSup_affine_image_of_pos hK₁.isCompact hK₁.nonempty zero_lt_one d
  have hlink : LinkedSets cantorSet ((fun x ↦ x + d) '' cantorSet) := by
    rw [linkedSets_iff_lt, csInf_cantorSet, csSup_cantorSet, hinf₂, hsup₂]
    exact ⟨hK₁.nonempty, hK₂.nonempty, hK₁.isCompact.bddBelow, hK₁.isCompact.bddAbove,
      hK₂.isCompact.bddBelow, hK₂.isCompact.bddAbove, Or.inl ⟨hd.1, hd.2, by linarith [hd.1]⟩⟩
  refine nonempty_inter_of_linked_cantor hK₁ hK₂ hlink ?_
  rw [thickness_cantorSet, thickness_add_const_image hK₁ d, thickness_cantorSet]
  norm_num

end LinkedCantor

/-! ### Section 4: Threshold Sharpness Below `1` -/

section Sharpness

private lemma mem_stage_one_intervals_of_mem_middleAlphaCantorSet {α x : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hx : x ∈ middleAlphaCantorSet α) :
    (0 ≤ x ∧ x ≤ middleAlphaRatio α) ∨ (1 - middleAlphaRatio α ≤ x ∧ x ≤ 1) := by
  have hx1 : x ∈ preMiddleAlphaSet α 1 := mem_middleAlphaCantorSet_iff.mp hx 1
  have hx01 : x ∈ Set.Icc 0 1 := middleAlphaCantorSet_subset_unitInterval hx
  have hβ : 0 < middleAlphaRatio α := middleAlphaRatio_pos hα
  rw [preMiddleAlphaSet_succ, preMiddleAlphaSet_zero] at hx1
  rcases hx1 with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact Or.inl ⟨hx01.1, by
      rw [middleAlphaLeft_def]
      nlinarith [hy.2]⟩
  · exact Or.inr ⟨by
      rw [middleAlphaRight_def]
      nlinarith [hy.1], hx01.2⟩

/-- Stage-one interleaving criterion producing linked yet disjoint affine copies of symmetric
middle-`α` Cantor sets whenever `[d, d + c β₂] ⊂ (β₁, 1 - β₁)` and `[1 - β₁, 1] ⊂
(d + c β₂, d + c (1 - β₂))`. -/
theorem linkedSets_and_disjoint_middleAlpha_affine {α₁ α₂ c d : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo 0 1) (hα₂ : α₂ ∈ Set.Ioo 0 1) (hc : 0 < c)
    (hd₁ : middleAlphaRatio α₁ < d)
    (hd₂ : d + c * middleAlphaRatio α₂ < 1 - middleAlphaRatio α₁)
    (hd₃ : 1 < d + c * (1 - middleAlphaRatio α₂)) :
    LinkedSets (middleAlphaCantorSet α₁) ((fun x ↦ c * x + d) '' middleAlphaCantorSet α₂) ∧
      Disjoint (middleAlphaCantorSet α₁) ((fun x ↦ c * x + d) '' middleAlphaCantorSet α₂) := by
  let K₁ : Set ℝ := middleAlphaCantorSet α₁
  let K₂ : Set ℝ := (fun x ↦ c * x + d) '' middleAlphaCantorSet α₂
  have hK₁ : Descriptive.IsCantorSet K₁ := isCantorSet_middleAlphaCantorSet hα₁
  have hK₂₀ : Descriptive.IsCantorSet (middleAlphaCantorSet α₂) :=
    isCantorSet_middleAlphaCantorSet hα₂
  have hK₂ : Descriptive.IsCantorSet K₂ := (isCantorSet_affine_image_iff hc.ne' d).mpr hK₂₀
  have hβ₁ : 0 < middleAlphaRatio α₁ := middleAlphaRatio_pos hα₁
  have hβ₂ : 0 < middleAlphaRatio α₂ := middleAlphaRatio_pos hα₂
  have hinf₂ : sInf K₂ = d := by
    simpa [K₂, csInf_middleAlphaCantorSet] using
      sInf_affine_image_of_pos hK₂₀.isCompact hK₂₀.nonempty hc d
  have hsup₂ : sSup K₂ = c + d := by
    simpa [K₂, csSup_middleAlphaCantorSet] using
      sSup_affine_image_of_pos hK₂₀.isCompact hK₂₀.nonempty hc d
  have hlink : LinkedSets K₁ K₂ := by
    rw [linkedSets_iff_lt, csInf_middleAlphaCantorSet, csSup_middleAlphaCantorSet, hinf₂, hsup₂]
    exact ⟨hK₁.nonempty, hK₂.nonempty, hK₁.isCompact.bddBelow, hK₁.isCompact.bddAbove,
      hK₂.isCompact.bddBelow, hK₂.isCompact.bddAbove,
      Or.inl ⟨hβ₁.trans hd₁, by linarith [mul_pos hc hβ₂], by linarith [mul_pos hc hβ₂]⟩⟩
  refine ⟨hlink, Set.disjoint_left.mpr ?_⟩; rintro _ hx₁ ⟨y, hy₂, rfl⟩
  rcases mem_stage_one_intervals_of_mem_middleAlphaCantorSet hα₁ hx₁ with h1 | h1 <;>
    rcases mem_stage_one_intervals_of_mem_middleAlphaCantorSet hα₂ hy₂ with h2 | h2
  · linarith [mul_nonneg hc.le h2.1, h1.2]
  · linarith [mul_le_mul_of_nonneg_left h2.1 hc.le, h1.2]
  · linarith [mul_le_mul_of_nonneg_left h2.2 hc.le, h1.1]
  · linarith [mul_le_mul_of_nonneg_left h2.1 hc.le, h1.2]

private lemma middleAlpha_one_half_five_sixteenths_aux :
    LinkedSets (middleAlphaCantorSet (1 / 2))
      ((fun x ↦ x + 5 / 16) '' middleAlphaCantorSet (1 / 2)) ∧
    Disjoint (middleAlphaCantorSet (1 / 2))
      ((fun x ↦ x + 5 / 16) '' middleAlphaCantorSet (1 / 2)) := by
  have hβ : middleAlphaRatio (1 / 2) = 4⁻¹ := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, middleAlphaRatio_one_half]
  simpa using linkedSets_and_disjoint_middleAlpha_affine (α₁ := 1 / 2) (α₂ := 1 / 2) (c := 1)
    (d := 5 / 16) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ zero_lt_one
    (by rw [hβ]; norm_num) (by rw [hβ]; norm_num) (by rw [hβ]; norm_num)

/-- The symmetric middle-halves Cantor set `C_{1/2}` and `C_{1/2} + 5/16` are linked. -/
theorem linkedSets_middleAlpha_one_half_add_five_sixteenths :
    LinkedSets (middleAlphaCantorSet (1 / 2))
      ((fun x ↦ x + 5 / 16) '' middleAlphaCantorSet (1 / 2)) :=
  middleAlpha_one_half_five_sixteenths_aux.1

/-- The symmetric middle-halves Cantor set `C_{1/2}` and `C_{1/2} + 5/16` are disjoint. -/
theorem disjoint_middleAlpha_one_half_add_five_sixteenths :
    Disjoint (middleAlphaCantorSet (1 / 2))
      ((fun x ↦ x + 5 / 16) '' middleAlphaCantorSet (1 / 2)) :=
  middleAlpha_one_half_five_sixteenths_aux.2

/-- Intersection-empty reformulation of `disjoint_middleAlpha_one_half_add_five_sixteenths`. -/
theorem inter_middleAlpha_one_half_add_five_sixteenths_eq_empty :
    middleAlphaCantorSet (1 / 2) ∩
      ((fun x ↦ x + 5 / 16) '' middleAlphaCantorSet (1 / 2)) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp disjoint_middleAlpha_one_half_add_five_sixteenths

/-- The product of Newhouse thicknesses of `C_{1/2}` and `C_{1/2} + 5/16` equals `1 / 4 < 1`. -/
theorem thickness_mul_middleAlpha_one_half_add_five_sixteenths :
    thickness (middleAlphaCantorSet (1 / 2)) *
      thickness ((fun x ↦ x + 5 / 16) '' middleAlphaCantorSet (1 / 2)) = 1 / 4 := by
  have hK : Descriptive.IsCantorSet (middleAlphaCantorSet (1 / 2)) :=
    isCantorSet_middleAlphaCantorSet ⟨by norm_num, by norm_num⟩
  rw [thickness_add_const_image hK (5 / 16), thickness_middleAlphaCantorSet_one_half]
  norm_num

/-- **Sharpness of the Newhouse Gap Lemma below `1`**: for all positive reals `t₁, t₂ > 0` with
`t₁ * t₂ < 1`, there exist linked, disjoint Cantor sets `K₁, K₂ ⊆ ℝ` with `thickness K₁ = t₁` and
`thickness K₂ = t₂`. -/
theorem exists_linked_cantor_disjoint_of_mul_lt_one {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (htau : t₁ * t₂ < 1) :
    ∃ K₁ K₂ : Set ℝ, Descriptive.IsCantorSet K₁ ∧ Descriptive.IsCantorSet K₂ ∧
      LinkedSets K₁ K₂ ∧ thickness K₁ = t₁ ∧ thickness K₂ = t₂ ∧ Disjoint K₁ K₂ := by
  obtain ⟨hα₁, hth₁⟩ := exists_middleAlphaCantorSet_thickness_eq ht₁
  obtain ⟨hα₂, hth₂⟩ := exists_middleAlphaCantorSet_thickness_eq ht₂
  let α₁ : ℝ := 1 / (2 * t₁ + 1)
  let α₂ : ℝ := 1 / (2 * t₂ + 1)
  let β₁ : ℝ := middleAlphaRatio α₁
  let β₂ : ℝ := middleAlphaRatio α₂
  have hβ₁_pos : 0 < β₁ := middleAlphaRatio_pos hα₁
  have hβ₂_pos : 0 < β₂ := middleAlphaRatio_pos hα₂
  have hβ_eq : ∀ {t : ℝ}, 0 < t → middleAlphaRatio (1 / (2 * t + 1)) = t * (1 / (2 * t + 1)) := by
    intro t ht; rw [middleAlphaRatio_def]
    have hne : (2 * t + 1 : ℝ) ≠ 0 := by linarith
    field_simp [hne]; ring
  have hgap_ineq : β₁ / α₂ < α₁ / β₂ := by
    rw [div_lt_div_iff₀ hα₂.1 hβ₂_pos]
    change middleAlphaRatio α₁ * middleAlphaRatio α₂ < α₁ * α₂
    rw [hβ_eq ht₁, hβ_eq ht₂]
    calc (t₁ * α₁) * (t₂ * α₂) = (t₁ * t₂) * (α₁ * α₂) := by ring
      _ < 1 * (α₁ * α₂) := mul_lt_mul_of_pos_right htau (mul_pos hα₁.1 hα₂.1)
      _ = α₁ * α₂ := one_mul _
  let c : ℝ := (β₁ / α₂ + α₁ / β₂) / 2
  have hc_gt : β₁ / α₂ < c := by dsimp [c]; linarith
  have hc_lt : c < α₁ / β₂ := by dsimp [c]; linarith
  have hc_pos : 0 < c := (div_pos hβ₁_pos hα₂.1).trans hc_gt
  have hmax_lt : max β₁ (1 - c * (1 - β₂)) < (1 - β₁) - c * β₂ :=
    max_lt (by linarith [(lt_div_iff₀ hβ₂_pos).mp hc_lt, one_sub_two_mul_middleAlphaRatio α₁])
      (by
        have hcα₂ : β₁ < c * α₂ := (div_lt_iff₀ hα₂.1).mp hc_gt
        have hα₂_eq : c * (1 - β₂) - c * β₂ = c * α₂ := by
          rw [← one_sub_two_mul_middleAlphaRatio α₂]; ring
        linarith)
  let d : ℝ := (max β₁ (1 - c * (1 - β₂)) + ((1 - β₁) - c * β₂)) / 2
  have hd_gt_max : max β₁ (1 - c * (1 - β₂)) < d := by dsimp [d]; linarith
  have hd_lt : d < (1 - β₁) - c * β₂ := by dsimp [d]; linarith
  obtain ⟨hlink, hdisj⟩ := linkedSets_and_disjoint_middleAlpha_affine hα₁ hα₂ hc_pos
    ((le_max_left _ _).trans_lt hd_gt_max) (by linarith)
    (by linarith [(le_max_right _ _).trans_lt hd_gt_max])
  have hK₁ : Descriptive.IsCantorSet (middleAlphaCantorSet α₁) :=
    isCantorSet_middleAlphaCantorSet hα₁
  have hK₂₀ : Descriptive.IsCantorSet (middleAlphaCantorSet α₂) :=
    isCantorSet_middleAlphaCantorSet hα₂
  exact ⟨middleAlphaCantorSet α₁, (fun x ↦ c * x + d) '' middleAlphaCantorSet α₂,
    hK₁, (isCantorSet_affine_image_iff hc_pos.ne' d).mpr hK₂₀, hlink, hth₁,
    (thickness_affine_image hK₂₀ hc_pos.ne' d).trans hth₂, hdisj⟩

/-- Exact threshold characterization: for positive reals `t₁, t₂ > 0`, linked disjoint Cantor sets
in `ℝ` of thicknesses `t₁` and `t₂` exist if and only if `t₁ * t₂ < 1`. -/
theorem exists_linked_cantor_disjoint_iff_mul_lt_one {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (∃ K₁ K₂ : Set ℝ, Descriptive.IsCantorSet K₁ ∧ Descriptive.IsCantorSet K₂ ∧
      LinkedSets K₁ K₂ ∧ thickness K₁ = t₁ ∧ thickness K₂ = t₂ ∧ Disjoint K₁ K₂) ↔
      t₁ * t₂ < 1 := by
  refine ⟨?_, exists_linked_cantor_disjoint_of_mul_lt_one ht₁ ht₂⟩
  rintro ⟨K₁, K₂, hK₁, hK₂, hlink, rfl, rfl, hdisj⟩
  by_contra hge
  obtain ⟨x, hx⟩ := nonempty_inter_of_linked_cantor hK₁ hK₂ hlink (not_lt.mp hge)
  exact Set.disjoint_left.mp hdisj hx.1 hx.2

end Sharpness

end PaperLib.Dynamics
