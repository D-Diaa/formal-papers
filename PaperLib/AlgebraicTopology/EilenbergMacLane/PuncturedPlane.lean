module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.Topology.WedgeSum

import PaperLib.AlgebraicTopology.FundamentalGroup.FreeClassification
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.EilenbergMacLane.OneDimensional
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Eilenberg--Mac Lane Structure of Finitely Punctured Complex Planes

For any finite subset $s \subseteq \mathbb{C}$, the punctured plane $\mathbb{C} \setminus s$ is
homotopy equivalent to the wedge sum of circles $\bigvee_{p \in s} S^1$, hence is an aspherical
Eilenberg--Mac Lane space of type $K(F_s, 1)$ where $F_s$ is the free group on $s$.

When $s = \emptyset$, both $\mathbb{C} \setminus \emptyset$ and the empty bouquet are contractible.
When $s$ is nonempty with $s.\mathrm{ncard} = n + 1$, an ambient homeomorphism of $\mathbb{C}$ moves
$s$ onto $\{3k + i : 0 \le k \le n\}$. Three explicit deformations connect the punctured plane to
$\bigvee_{k=0}^n S^1$: (1) clamping onto $[-1, 3n + 1] \times [0, 2]$; (2) radial
$\ell_\infty$-retraction inside each punctured square $[3k - 1, 3k + 1] \times [0, 2]$ and cone
projection from $(3k + \tfrac{3}{2}, 3)$ inside each gap rectangle $[3k + 1, 3k + 2] \times [0, 2]$
onto the arch graph; and (3) collapsing the baseline $[-1, 3n + 1] \times \{0\}$ to the wedge point.

## Main declarations

- `TauCeti.nonempty_compl_homotopyEquiv_wedgeSum_circle`:
  $\mathbb{C} \setminus s \simeq_h \bigvee_{p \in s} S^1$ for finite $s \subseteq \mathbb{C}$
- `TauCeti.isEilenbergMacLaneSpaceOne_compl_finite_complex`,
  `TauCeti.isEilenbergMacLaneSpace_compl_finite_complex`,
  `TauCeti.isAspherical_compl_finite_complex`: $K(F_s, 1)$ and asphericity at every basepoint
- `TauCeti.not_simplyConnectedSpace_compl_finite_of_nonempty`,
  `TauCeti.simplyConnectedSpace_compl_finite_complex_iff`,
  `TauCeti.contractibleSpace_compl_finite_complex_iff`: simple-connectivity and contractibility
  dichotomies
- `TauCeti.isAspherical_compl_empty_complex`, `TauCeti.isAspherical_compl_singleton_complex`,
  `TauCeti.isAspherical_compl_pair_complex`,
  `TauCeti.not_simplyConnectedSpace_compl_singleton_complex`,
  `TauCeti.not_contractibleSpace_compl_singleton_complex`: concrete positive and negative witnesses
-/

public section

noncomputable section

open Set Topology Complex
open scoped ContinuousMap unitInterval

namespace TauCeti

/-! ### 1. Elementary clamping, boxes, pasting, and contractibility helpers -/

private def mkC (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

@[simp] private lemma mkC_re (x y : ℝ) : (mkC x y).re = x := by simp [mkC]

@[simp] private lemma mkC_im (x y : ℝ) : (mkC x y).im = y := by simp [mkC]

private def clampReal (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampReal_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    a ≤ clampReal a b x ∧ clampReal a b x ≤ b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampReal_of_mem {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) : clampReal a b x = x := by
  unfold clampReal; rw [min_eq_right hb, max_eq_right ha]

private lemma clampReal_of_le {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) : clampReal a b x = a := by
  unfold clampReal; rw [min_eq_right (le_trans hx hab), max_eq_left hx]

private lemma clampReal_of_ge {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) : clampReal a b x = b := by
  unfold clampReal; rw [min_eq_left hx, max_eq_right hab]

private lemma eq_of_convex_clampReal_eq {a b c x : ℝ} (ha : a < c) (hb : c < b) {t : ℝ}
    (ht1 : t ≤ 1) (heq : (1 - t) * x + t * clampReal a b x = c) : x = c := by
  have hab : a ≤ b := le_trans ha.le hb.le
  by_cases hxa : x ≤ a
  · rw [clampReal_of_le hab hxa] at heq; nlinarith
  · by_cases hxb : b ≤ x
    · rw [clampReal_of_ge hab hxb] at heq; nlinarith
    · push Not at hxa hxb; rw [clampReal_of_mem hxa.le hxb.le] at heq; linarith

private def radial (c : ℂ) (r : ℝ) (z : ℂ) : ℂ := c + ((1 / r : ℝ) : ℂ) * (z - c)

private lemma radial_re (c : ℂ) (r : ℝ) (z : ℂ) : (radial c r z).re = c.re + (z.re - c.re) / r := by
  simp only [radial, add_re, mul_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; ring

private lemma radial_im (c : ℂ) (r : ℝ) (z : ℂ) : (radial c r z).im = c.im + (z.im - c.im) / r := by
  simp only [radial, add_im, mul_im, sub_im, ofReal_re, ofReal_im, zero_mul, add_zero]; ring

private def box (a b c d : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

private lemma isClosed_box (a b c d : ℝ) : IsClosed (box a b c d) := by
  have h : box a b c d = ({z : ℂ | a ≤ z.re} ∩ {z | z.re ≤ b}) ∩
      ({z | c ≤ z.im} ∩ {z | z.im ≤ d}) := by ext z; simp [box, and_assoc]
  rw [h]
  exact ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le Complex.continuous_re continuous_const)).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

private lemma mem_box_convex {a b c d : ℝ} (t : I) {z w : ℂ}
    (hz : z ∈ box a b c d) (hw : w ∈ box a b c d) :
    (1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w ∈ box a b c d := by
  have hre : ((1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w).re =
      (1 - (t : ℝ)) * z.re + (t : ℝ) * w.re := by simp
  have him : ((1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w).im =
      (1 - (t : ℝ)) * z.im + (t : ℝ) * w.im := by simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hre, him] <;>
    nlinarith [t.2.1, t.2.2, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]

private lemma continuous_of_finite_closed_cover {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite ι] {F : ι → Set X} {g : X → Y}
    (hcov : ⋃ i, F i = univ) (hclosed : ∀ i, IsClosed (F i))
    (hcont : ∀ i, ContinuousOn g (F i)) : Continuous g := by
  have hlf : LocallyFinite F := fun _ ↦ ⟨univ, isOpen_univ.mem_nhds trivial, Set.toFinite _⟩
  exact hlf.continuous hcov hclosed hcont

private lemma contractibleSpace_compl_empty : ContractibleSpace ↥((∅ : Set ℂ)ᶜ) :=
  ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ ℂ)).contractibleSpace

/-! ### 2. Standard punctures, ambient rectangle, squares, gaps, and arch graph -/

private def stdPuncture (k : ℕ) : ℂ := mkC (3 * (k : ℝ)) 1

private def stdPunctures (n : ℕ) : Set ℂ := range (fun k : Fin (n + 1) ↦ stdPuncture k.val)

private def rect (n : ℕ) : Set ℂ := box (-1) (3 * (n : ℝ) + 1) 0 2

private def square (k : ℕ) : Set ℂ := box (3 * (k : ℝ) - 1) (3 * (k : ℝ) + 1) 0 2

private def gap (k : ℕ) : Set ℂ := box (3 * (k : ℝ) + 1) (3 * (k : ℝ) + 2) 0 2

private def baseSeg (n : ℕ) : Set ℂ := {z | -1 ≤ z.re ∧ z.re ≤ 3 * (n : ℝ) + 1 ∧ z.im = 0}

private def arch (k : ℕ) : Set ℂ :=
  {z | ((z.re = 3 * (k : ℝ) - 1 ∨ z.re = 3 * (k : ℝ) + 1) ∧ 0 ≤ z.im ∧ z.im ≤ 2) ∨
    (3 * (k : ℝ) - 1 ≤ z.re ∧ z.re ≤ 3 * (k : ℝ) + 1 ∧ z.im = 2)}

private def archGraph (n : ℕ) : Set ℂ := baseSeg n ∪ ⋃ k : Fin (n + 1), arch k.val

private lemma stdPuncture_injective : Function.Injective stdPuncture := fun j k h ↦ by
  have hre : 3 * (j : ℝ) = 3 * (k : ℝ) := by simpa [stdPuncture] using congrArg Complex.re h
  exact_mod_cast (by linarith : (j : ℝ) = k)

private lemma ncard_stdPunctures (n : ℕ) : (stdPunctures n).ncard = n + 1 := by
  change (range (stdPuncture ∘ Fin.val : Fin (n + 1) → ℂ)).ncard = n + 1
  rw [Set.ncard_range_of_injective (stdPuncture_injective.comp Fin.val_injective)]; simp

private lemma isClosed_baseSeg (n : ℕ) : IsClosed (baseSeg n) := by
  have h : baseSeg n = ({z : ℂ | -1 ≤ z.re} ∩ {z | z.re ≤ 3 * (n : ℝ) + 1}) ∩
      {z | z.im = 0} := by ext z; simp [baseSeg, and_assoc]
  rw [h]
  exact ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le Complex.continuous_re continuous_const)).inter
    (isClosed_eq Complex.continuous_im continuous_const)

private lemma isClosed_arch (k : ℕ) : IsClosed (arch k) := by
  have h : arch k = (({z : ℂ | z.re = 3 * (k : ℝ) - 1} ∪ {z | z.re = 3 * (k : ℝ) + 1}) ∩
      ({z | 0 ≤ z.im} ∩ {z | z.im ≤ 2})) ∪
      (({z | 3 * (k : ℝ) - 1 ≤ z.re} ∩ {z | z.re ≤ 3 * (k : ℝ) + 1}) ∩ {z | z.im = 2}) := by
    ext z; simp [arch, and_assoc]
  rw [h]
  exact (((isClosed_eq Complex.continuous_re continuous_const).union
    (isClosed_eq Complex.continuous_re continuous_const)).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))).union
    (((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      (isClosed_eq Complex.continuous_im continuous_const))

private lemma square_subset_rect {n : ℕ} (k : Fin (n + 1)) : square k.val ⊆ rect n := by
  rintro z ⟨h1, h2, h3, h4⟩
  have hk : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k.val], by linarith, h3, h4⟩

private lemma gap_subset_rect {n : ℕ} (k : Fin n) : gap k.val ⊆ rect n := by
  rintro z ⟨h1, h2, h3, h4⟩
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k.val], by linarith, h3, h4⟩

private lemma arch_subset_square (k : ℕ) : arch k ⊆ square k := by
  rintro z (⟨h | h, h0, h2⟩ | ⟨h1, h2, him⟩) <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma eq_of_mem_square_inter_square {j k : ℕ} {z : ℂ}
    (hj : z ∈ square j) (hk : z ∈ square k) : j = k := by
  have : 3 * j ≤ 3 * k + 2 := by
    exact_mod_cast (by linarith [hj.1, hk.2.1] : (3 * j : ℝ) ≤ 3 * k + 2)
  have : 3 * k ≤ 3 * j + 2 := by
    exact_mod_cast (by linarith [hk.1, hj.2.1] : (3 * k : ℝ) ≤ 3 * j + 2)
  omega

private lemma eq_of_mem_gap_inter_gap {j k : ℕ} {z : ℂ} (hj : z ∈ gap j) (hk : z ∈ gap k) :
    j = k := by
  have : 3 * j ≤ 3 * k + 1 := by
    exact_mod_cast (by linarith [hj.1, hk.2.1] : (3 * j : ℝ) ≤ 3 * k + 1)
  have : 3 * k ≤ 3 * j + 1 := by
    exact_mod_cast (by linarith [hk.1, hj.2.1] : (3 * k : ℝ) ≤ 3 * j + 1)
  omega

private lemma square_inter_gap_re {j k : ℕ} {z : ℂ} (hj : z ∈ square j) (hk : z ∈ gap k) :
    (j = k ∧ z.re = 3 * (k : ℝ) + 1) ∨ (j = k + 1 ∧ z.re = 3 * (k : ℝ) + 2) := by
  have : 3 * j ≤ 3 * k + 3 := by
    exact_mod_cast (by linarith [hj.1, hk.2.1] : (3 * j : ℝ) ≤ 3 * k + 3)
  have : 3 * k ≤ 3 * j := by exact_mod_cast (by linarith [hk.1, hj.2.1] : (3 * k : ℝ) ≤ 3 * j)
  rcases (by omega : j = k ∨ j = k + 1) with rfl | rfl
  · exact Or.inl ⟨rfl, le_antisymm hj.2.1 hk.1⟩
  · have hre1 : 3 * (k : ℝ) + 2 ≤ z.re := by have := hj.1; push_cast at this; linarith
    exact Or.inr ⟨rfl, le_antisymm hk.2.1 hre1⟩

private lemma notMem_stdPunctures_of_mem_gap {n k : ℕ} {z : ℂ} (hz : z ∈ gap k) :
    z ∉ stdPunctures n := by
  rintro ⟨j, rfl⟩
  have : 3 * k + 1 ≤ 3 * j.val := by
    exact_mod_cast (by simpa [stdPuncture] using hz.1 : (3 * k + 1 : ℝ) ≤ 3 * j.val)
  have : 3 * j.val ≤ 3 * k + 2 := by
    exact_mod_cast (by simpa [stdPuncture] using hz.2.1 : (3 * j.val : ℝ) ≤ 3 * k + 2)
  omega

private lemma notMem_stdPunctures_of_mem_square_ne {n : ℕ} {k : Fin (n + 1)} {z : ℂ}
    (hz : z ∈ square k.val) (hne : z ≠ stdPuncture k.val) : z ∉ stdPunctures n := by
  rintro ⟨j, rfl⟩
  have hj : stdPuncture j.val ∈ square j.val := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stdPuncture]
  exact hne (congrArg stdPuncture (eq_of_mem_square_inter_square hj hz))

private lemma archGraph_subset_rect_diff (n : ℕ) : archGraph n ⊆ rect n \ stdPunctures n := by
  rintro z (hb | ⟨_, ⟨k, rfl⟩, ha⟩)
  · refine ⟨⟨hb.1, hb.2.1, by linarith [hb.2.2], by linarith [hb.2.2]⟩, ?_⟩
    rintro ⟨j, rfl⟩; have := hb.2.2; simp [stdPuncture] at this
  · refine ⟨square_subset_rect k (arch_subset_square k.val ha), ?_⟩
    rintro ⟨j, rfl⟩
    rcases ha with ⟨h1 | h1, -, -⟩ | ⟨-, -, h2⟩
    · have : 3 * j.val + 1 = 3 * k.val := by
        exact_mod_cast (by simp [stdPuncture] at h1; linarith : (3 * j.val + 1 : ℝ) = 3 * k.val)
      omega
    · have : 3 * j.val = 3 * k.val + 1 := by
        exact_mod_cast (by simp [stdPuncture] at h1; linarith : (3 * j.val : ℝ) = 3 * k.val + 1)
      omega
    · simp [stdPuncture] at h2

private lemma mem_square_or_gap_of_mem_rect {n : ℕ} {z : ℂ} (hz : z ∈ rect n) :
    (∃ k : Fin (n + 1), z ∈ square k.val) ∨ (∃ k : Fin n, z ∈ gap k.val) := by
  let q : ℕ := Nat.floor ((z.re + 1) / 3)
  have hq_le : (q : ℝ) ≤ (z.re + 1) / 3 := Nat.floor_le (by linarith [hz.1])
  have hq_lt : (z.re + 1) / 3 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqn : q ≤ n := by
    have : 3 * q ≤ 3 * n + 2 := by
      exact_mod_cast (by linarith [hz.2.1] : (3 * q : ℝ) ≤ 3 * n + 2)
    omega
  by_cases hle : z.re ≤ 3 * (q : ℝ) + 1
  · exact Or.inl ⟨⟨q, Nat.lt_succ_of_le hqn⟩, by linarith, hle, hz.2.2.1, hz.2.2.2⟩
  · push Not at hle
    have hqlt : q < n := by
      have : 3 * q < 3 * n := by exact_mod_cast (by linarith [hz.2.1] : (3 * q : ℝ) < 3 * n)
      omega
    exact Or.inr ⟨⟨q, hqlt⟩, hle.le, by linarith, hz.2.2.1, hz.2.2.2⟩

private lemma continuous_on_archGraph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {proj : X → ↥(archGraph n)} (hproj : Continuous proj) {g : X → Y}
    (hb : ContinuousOn g ((fun x ↦ (proj x : ℂ)) ⁻¹' baseSeg n))
    (ha : ∀ k : Fin (n + 1), ContinuousOn g ((fun x ↦ (proj x : ℂ)) ⁻¹' arch k.val)) :
    Continuous g := by
  let F : Option (Fin (n + 1)) → Set X := fun
    | none => (fun x ↦ (proj x : ℂ)) ⁻¹' baseSeg n
    | some k => (fun x ↦ (proj x : ℂ)) ⁻¹' arch k.val
  refine continuous_of_finite_closed_cover (F := F) ?_ ?_ (Option.rec hb ha)
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    rcases (proj x).2 with h | ⟨_, ⟨k, rfl⟩, h⟩
    exacts [⟨none, h⟩, ⟨some k, h⟩]
  · rintro (_ | k)
    exacts [(isClosed_baseSeg n).preimage (continuous_subtype_val.comp hproj),
      (isClosed_arch k.val).preimage (continuous_subtype_val.comp hproj)]

/-! ### 3. Step A: Straight-line deformation retraction onto the punctured rectangle -/

private def rectClamp (n : ℕ) (z : ℂ) : ℂ :=
  mkC (clampReal (-1) (3 * (n : ℝ) + 1) z.re) (clampReal 0 2 z.im)

private lemma rectClamp_homotopy_notMem {n : ℕ} {t : I} {z : ℂ} (hz : z ∉ stdPunctures n) :
    (1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * rectClamp n z ∉ stdPunctures n := by
  rintro ⟨k, hk⟩
  have hre : (1 - (t : ℝ)) * z.re + (t : ℝ) * clampReal (-1) (3 * (n : ℝ) + 1) z.re =
      3 * (k.val : ℝ) := by simpa [rectClamp, stdPuncture] using (congrArg Complex.re hk).symm
  have him : (1 - (t : ℝ)) * z.im + (t : ℝ) * clampReal 0 2 z.im = 1 := by
    simpa [rectClamp, stdPuncture] using (congrArg Complex.im hk).symm
  have hkn : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  exact hz ⟨k, Complex.ext
    (by simp [stdPuncture, eq_of_convex_clampReal_eq (by linarith) (by linarith) t.2.2 hre])
    (by simp [stdPuncture, eq_of_convex_clampReal_eq (by linarith) (by linarith) t.2.2 him])⟩

private def homotopyEquivRectDiff (n : ℕ) :
    ↥(rect n \ stdPunctures n) ≃ₕ ↥(stdPunctures n)ᶜ := by
  refine ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction (fun _ h ↦ h.2)
    (fun p : I × ↥(stdPunctures n)ᶜ ↦
      (1 - (p.1 : ℝ) : ℂ) * (p.2 : ℂ) + ((p.1 : ℝ) : ℂ) * rectClamp n p.2)
    (by unfold rectClamp mkC clampReal; fun_prop)
    (fun p ↦ rectClamp_homotopy_notMem p.2.2) (fun _ ↦ by simp) ?_ ?_
  · rintro ⟨z, hz⟩
    refine ⟨?_, rectClamp_homotopy_notMem (t := 1) hz⟩
    have h1 := clampReal_mem (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) ≤ 3 * n + 1) z.re
    have h2 := clampReal_mem (by norm_num : (0 : ℝ) ≤ 2) z.im
    simpa [rect, box, rectClamp] using And.intro h1.1 (And.intro h1.2 h2)
  · intro t ⟨z, _⟩ hzr
    have hcl : rectClamp n z = z := Complex.ext
      (by simp [rectClamp, clampReal_of_mem hzr.1.1 hzr.1.2.1])
      (by simp [rectClamp, clampReal_of_mem hzr.1.2.2.1 hzr.1.2.2.2])
    simpa [show (1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * rectClamp n z = z by rw [hcl]; ring]
      using hzr

/-! ### 4. Step B: Retraction of the punctured rectangle onto the arch graph -/

private def sqNorm (k : ℕ) (z : ℂ) : ℝ := max |z.re - 3 * (k : ℝ)| |z.im - 1|

private def sqRetract (k : ℕ) (z : ℂ) : ℂ := radial (stdPuncture k) (sqNorm k z) z

private lemma sqNorm_pos_of_ne {k : ℕ} {z : ℂ} (hne : z ≠ stdPuncture k) : 0 < sqNorm k z := by
  by_contra h; push Not at h
  have h1 : |z.re - 3 * (k : ℝ)| = 0 := le_antisymm (le_trans (le_max_left _ _) h) (abs_nonneg _)
  have h2 : |z.im - 1| = 0 := le_antisymm (le_trans (le_max_right _ _) h) (abs_nonneg _)
  rw [abs_eq_zero, sub_eq_zero] at h1 h2
  exact hne (Complex.ext (by simp [stdPuncture, h1]) (by simp [stdPuncture, h2]))

private lemma sqNorm_le_one_of_mem {k : ℕ} {z : ℂ} (hz : z ∈ square k) : sqNorm k z ≤ 1 :=
  max_le (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩)
    (abs_le.mpr ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩)

private lemma sqRetract_eq_self_of_boundary {k : ℕ} {z : ℂ} (hz : z ∈ square k)
    (hb : z.re = 3 * (k : ℝ) - 1 ∨ z.re = 3 * (k : ℝ) + 1 ∨ z.im = 0 ∨ z.im = 2) :
    sqRetract k z = z := by
  have h1 : sqNorm k z = 1 := le_antisymm (sqNorm_le_one_of_mem hz) (by
    rcases hb with h | h | h | h
    · exact le_max_of_le_left (by rw [h]; norm_num)
    · exact le_max_of_le_left (by rw [h]; norm_num)
    · exact le_max_of_le_right (by rw [h]; norm_num)
    · exact le_max_of_le_right (by rw [h]; norm_num))
  simp [sqRetract, radial, h1]

private lemma sqRetract_mem_square {k : ℕ} {z : ℂ} (hne : z ≠ stdPuncture k) :
    sqRetract k z ∈ square k := by
  have hs := sqNorm_pos_of_ne hne
  have h1 : |z.re - 3 * (k : ℝ)| / sqNorm k z ≤ 1 := (div_le_one hs).mpr (le_max_left _ _)
  have h2 : |z.im - 1| / sqNorm k z ≤ 1 := (div_le_one hs).mpr (le_max_right _ _)
  rw [← abs_of_pos hs, ← abs_div, abs_le] at h1 h2
  have hre : (sqRetract k z).re = 3 * (k : ℝ) + (z.re - 3 * (k : ℝ)) / sqNorm k z := by
    simp [sqRetract, radial_re, stdPuncture]
  have him : (sqRetract k z).im = 1 + (z.im - 1) / sqNorm k z := by
    simp [sqRetract, radial_im, stdPuncture]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma sqRetract_mem_archGraph {n : ℕ} {k : Fin (n + 1)} {z : ℂ}
    (hne : z ≠ stdPuncture k.val) : sqRetract k.val z ∈ archGraph n := by
  have hsq := sqRetract_mem_square hne; have hs := sqNorm_pos_of_ne hne
  have hre : (sqRetract k.val z).re = 3 * (k.val : ℝ) + (z.re - 3 * (k.val : ℝ)) / sqNorm k.val z :=
    by simp [sqRetract, radial_re, stdPuncture]
  have him : (sqRetract k.val z).im = 1 + (z.im - 1) / sqNorm k.val z := by
    simp [sqRetract, radial_im, stdPuncture]
  rcases le_total |z.im - 1| |z.re - 3 * (k.val : ℝ)| with h | h
  · have hm : sqNorm k.val z = |z.re - 3 * (k.val : ℝ)| := max_eq_left h
    have h0 : z.re - 3 * (k.val : ℝ) ≠ 0 := fun e ↦ by rw [e, abs_zero] at hm; exact hs.ne' hm
    right; refine mem_iUnion.mpr ⟨k, Or.inl ⟨?_, hsq.2.2.1, hsq.2.2.2⟩⟩
    rcases le_or_gt 0 (z.re - 3 * (k.val : ℝ)) with hp | hn
    · exact Or.inr (by rw [hm, abs_of_nonneg hp, div_self h0] at hre; exact hre)
    · exact Or.inl (by rw [hm, abs_of_neg hn, div_neg, div_self h0] at hre; linarith)
  · have hm : sqNorm k.val z = |z.im - 1| := max_eq_right h
    have h0 : z.im - 1 ≠ 0 := fun e ↦ by rw [e, abs_zero] at hm; exact hs.ne' hm
    rcases le_or_gt 0 (z.im - 1) with hp | hn
    · right; refine mem_iUnion.mpr ⟨k, Or.inr ⟨hsq.1, hsq.2.1, ?_⟩⟩
      rw [hm, abs_of_nonneg hp, div_self h0] at him; linarith
    · left; refine ⟨(square_subset_rect k hsq).1, (square_subset_rect k hsq).2.1, ?_⟩
      rw [hm, abs_of_neg hn, div_neg, div_self h0] at him; linarith

private def gapNorm (k : ℕ) (z : ℂ) : ℝ :=
  max (2 * |z.re - (3 * (k : ℝ) + 3 / 2)|) ((3 - z.im) / 3)

private def gapApex (k : ℕ) : ℂ := mkC (3 * (k : ℝ) + 3 / 2) 3

private def gapRetract (k : ℕ) (z : ℂ) : ℂ := radial (gapApex k) (gapNorm k z) z

private lemma gapNorm_pos {k : ℕ} {z : ℂ} (hz : z ∈ gap k) : 0 < gapNorm k z :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (le_max_of_le_right (by linarith [hz.2.2.2]))

private lemma gapNorm_le_one {k : ℕ} {z : ℂ} (hz : z ∈ gap k) : gapNorm k z ≤ 1 := by
  have hab : |z.re - (3 * (k : ℝ) + 3 / 2)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  exact max_le (by linarith) (by linarith [hz.2.2.1])

private lemma gapRetract_eq_self_of_boundary {k : ℕ} {z : ℂ} (hz : z ∈ gap k)
    (hb : z.re = 3 * (k : ℝ) + 1 ∨ z.re = 3 * (k : ℝ) + 2 ∨ z.im = 0) : gapRetract k z = z := by
  have h1 : gapNorm k z = 1 := le_antisymm (gapNorm_le_one hz) (by
    rcases hb with h | h | h
    · exact le_max_of_le_left (by rw [h]; norm_num)
    · exact le_max_of_le_left (by rw [h]; norm_num)
    · exact le_max_of_le_right (by rw [h]; norm_num))
  simp [gapRetract, radial, h1]

private lemma gapRetract_mem_gap {k : ℕ} {z : ℂ} (hz : z ∈ gap k) : gapRetract k z ∈ gap k := by
  have hg := gapNorm_pos hz; have hgle := gapNorm_le_one hz
  have hml : 2 * |z.re - (3 * (k : ℝ) + 3 / 2)| ≤ gapNorm k z := le_max_left _ _
  have hmr : (3 - z.im) / 3 ≤ gapNorm k z := le_max_right _ _
  have h1 : |z.re - (3 * (k : ℝ) + 3 / 2)| / gapNorm k z ≤ 1 / 2 :=
    (div_le_iff₀ hg).mpr (by linarith)
  rw [← abs_of_pos hg, ← abs_div, abs_le] at h1
  have h2 : (3 - z.im) / gapNorm k z ≤ 3 := (div_le_iff₀ hg).mpr (by linarith)
  have h3 : 1 ≤ (3 - z.im) / gapNorm k z := (one_le_div hg).mpr (by linarith [hz.2.2.2])
  have hre : (gapRetract k z).re =
      (3 * (k : ℝ) + 3 / 2) + (z.re - (3 * (k : ℝ) + 3 / 2)) / gapNorm k z := by
    simp [gapRetract, radial_re, gapApex]
  have him : (gapRetract k z).im = 3 - (3 - z.im) / gapNorm k z := by
    have : (gapRetract k z).im = 3 + (z.im - 3) / gapNorm k z := by
      simp [gapRetract, radial_im, gapApex]
    linarith [show (z.im - 3) / gapNorm k z = -((3 - z.im) / gapNorm k z) by ring]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma gapRetract_mem_archGraph {n : ℕ} {k : Fin n} {z : ℂ} (hz : z ∈ gap k.val) :
    gapRetract k.val z ∈ archGraph n := by
  have hg := gapNorm_pos hz; have hm := gapRetract_mem_gap hz
  have hre : (gapRetract k.val z).re =
      (3 * (k.val : ℝ) + 3 / 2) + (z.re - (3 * (k.val : ℝ) + 3 / 2)) / gapNorm k.val z := by
    simp [gapRetract, radial_re, gapApex]
  have him : (gapRetract k.val z).im = 3 + (z.im - 3) / gapNorm k.val z := by
    simp [gapRetract, radial_im, gapApex]
  rcases le_total ((3 - z.im) / 3) (2 * |z.re - (3 * (k.val : ℝ) + 3 / 2)|) with h | h
  · have hmax : gapNorm k.val z = 2 * |z.re - (3 * (k.val : ℝ) + 3 / 2)| := max_eq_left h
    have h0 : z.re - (3 * (k.val : ℝ) + 3 / 2) ≠ 0 := fun e ↦ by
      rw [e, abs_zero, mul_zero] at hmax; exact hg.ne' hmax
    rcases le_or_gt 0 (z.re - (3 * (k.val : ℝ) + 3 / 2)) with hp | hn
    · right; refine mem_iUnion.mpr ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩,
        Or.inl ⟨Or.inl ?_, hm.2.2.1, hm.2.2.2⟩⟩
      rw [hmax, abs_of_nonneg hp, mul_comm 2, ← div_div, div_self h0] at hre; push_cast; linarith
    · right; refine mem_iUnion.mpr ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩,
        Or.inl ⟨Or.inr ?_, hm.2.2.1, hm.2.2.2⟩⟩
      rw [hmax, abs_of_neg hn, mul_neg, div_neg, mul_comm 2, ← div_div, div_self h0] at hre
      linarith
  · have hmax : gapNorm k.val z = (3 - z.im) / 3 := max_eq_right h
    have h0 : 3 - z.im ≠ 0 := by linarith [hz.2.2.2]
    left; refine ⟨(gap_subset_rect k hm).1, (gap_subset_rect k hm).2.1, ?_⟩
    rw [hmax, show (z.im - 3) / ((3 - z.im) / 3) = -3 by field_simp [h0]; ring] at him; linarith

private def retractB (n : ℕ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ k : Fin (n + 1), z ∈ square k.val then sqRetract h.choose.val z
    else if h' : ∃ k : Fin n, z ∈ gap k.val then gapRetract h'.choose.val z else z

private lemma retractB_of_mem_square {n : ℕ} {k : Fin (n + 1)} {z : ℂ} (hz : z ∈ square k.val) :
    retractB n z = sqRetract k.val z := by
  classical
  have hex : ∃ j : Fin (n + 1), z ∈ square j.val := ⟨k, hz⟩
  unfold retractB; rw [dite_eq_left hex]
  exact congrArg (fun j ↦ sqRetract j z) (eq_of_mem_square_inter_square hex.choose_spec hz)

private lemma retractB_of_mem_gap {n : ℕ} {k : Fin n} {z : ℂ} (hz : z ∈ gap k.val) :
    retractB n z = gapRetract k.val z := by
  classical
  by_cases hs : ∃ j : Fin (n + 1), z ∈ square j.val
  · rw [retractB_of_mem_square hs.choose_spec]
    rcases square_inter_gap_re hs.choose_spec hz with ⟨hjk, hre⟩ | ⟨hjk, hre⟩
    · rw [sqRetract_eq_self_of_boundary hs.choose_spec (by right; left; rw [hjk]; exact hre),
        gapRetract_eq_self_of_boundary hz (Or.inl hre)]
    · rw [sqRetract_eq_self_of_boundary hs.choose_spec (Or.inl (by rw [hjk]; push_cast; linarith)),
        gapRetract_eq_self_of_boundary hz (Or.inr (Or.inl hre))]
  · have hex : ∃ j : Fin n, z ∈ gap j.val := ⟨k, hz⟩
    unfold retractB; rw [dite_eq_right hs, dite_eq_left hex]
    exact congrArg (fun j ↦ gapRetract j z) (eq_of_mem_gap_inter_gap hex.choose_spec hz)

private lemma continuous_retractB (n : ℕ) :
    Continuous (fun z : ↥(rect n \ stdPunctures n) ↦ retractB n z) := by
  let F : Fin (n + 1) ⊕ Fin n → Set ↥(rect n \ stdPunctures n) :=
    Sum.elim (fun k ↦ Subtype.val ⁻¹' square k.val) (fun k ↦ Subtype.val ⁻¹' gap k.val)
  refine continuous_of_finite_closed_cover (F := F) ?_
    (fun i ↦ by cases i <;> exact (isClosed_box _ _ _ _).preimage continuous_subtype_val) ?_
  · ext z; simp only [mem_iUnion, mem_univ, iff_true]
    rcases mem_square_or_gap_of_mem_rect z.2.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    exacts [⟨Sum.inl k, hk⟩, ⟨Sum.inr k, hk⟩]
  · rintro (k | k)
    · refine ContinuousOn.congr ?_ (fun _ hz ↦ retractB_of_mem_square hz)
      have hne : ∀ z : ↥(rect n \ stdPunctures n), z ∈ Subtype.val ⁻¹' square k.val →
          sqNorm k.val z ≠ 0 := fun z _ ↦ (sqNorm_pos_of_ne (fun h ↦ z.2.2 ⟨k, h.symm⟩)).ne'
      exact continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.div (by unfold sqNorm; fun_prop) hne)).mul (by fun_prop))
    · refine ContinuousOn.congr ?_ (fun _ hz ↦ retractB_of_mem_gap hz)
      have hne : ∀ z : ↥(rect n \ stdPunctures n), z ∈ Subtype.val ⁻¹' gap k.val →
          gapNorm k.val z ≠ 0 := fun _ hz ↦ (gapNorm_pos hz).ne'
      exact continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.div (by unfold gapNorm; fun_prop) hne)).mul (by fun_prop))

private lemma retractB_eq_self_of_mem_archGraph {n : ℕ} {z : ℂ} (hz : z ∈ archGraph n) :
    retractB n z = z := by
  have hrect := (archGraph_subset_rect_diff n hz).1
  rcases hz with hb | ⟨_, ⟨k, rfl⟩, ha⟩
  · rcases mem_square_or_gap_of_mem_rect hrect with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [retractB_of_mem_square hk]
      exact sqRetract_eq_self_of_boundary hk (Or.inr (Or.inr (Or.inl hb.2.2)))
    · rw [retractB_of_mem_gap hk]; exact gapRetract_eq_self_of_boundary hk (Or.inr (Or.inr hb.2.2))
  · have hsq := arch_subset_square k.val ha; rw [retractB_of_mem_square hsq]
    rcases ha with ⟨h | h, -⟩ | ⟨-, -, h⟩
    exacts [sqRetract_eq_self_of_boundary hsq (Or.inl h),
      sqRetract_eq_self_of_boundary hsq (Or.inr (Or.inl h)),
      sqRetract_eq_self_of_boundary hsq (Or.inr (Or.inr (Or.inr h)))]

private def homotopyEquivArchGraphRect (n : ℕ) :
    ↥(archGraph n) ≃ₕ ↥(rect n \ stdPunctures n) := by
  have hc := continuous_retractB n
  refine ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction (archGraph_subset_rect_diff n)
    (fun p : I × ↥(rect n \ stdPunctures n) ↦
      (1 - (p.1 : ℝ) : ℂ) * (p.2 : ℂ) + ((p.1 : ℝ) : ℂ) * retractB n p.2)
    (Continuous.add (Continuous.mul (by fun_prop) (continuous_subtype_val.comp continuous_snd))
      (Continuous.mul (by fun_prop) (hc.comp continuous_snd)))
    ?_ (fun _ ↦ by simp) ?_ ?_
  · rintro ⟨t, z, hzrect, hznot⟩
    rcases mem_square_or_gap_of_mem_rect hzrect with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [retractB_of_mem_square hk]
      have hne : z ≠ stdPuncture k.val := fun h ↦ hznot ⟨k, h.symm⟩
      have hw := mem_box_convex t hk (sqRetract_mem_square hne)
      refine ⟨square_subset_rect k hw, notMem_stdPunctures_of_mem_square_ne hw fun heq ↦ ?_⟩
      have hs := sqNorm_pos_of_ne hne; have hsle := sqNorm_le_one_of_mem hk
      have hcoef : (1 - (t : ℝ)) + (t : ℝ) / sqNorm k.val z ≠ 0 := by
        linarith [(le_div_iff₀ hs).mpr (by nlinarith [t.2.1] : (t : ℝ) * sqNorm k.val z ≤ t)]
      have hdiff : (((1 - (t : ℝ)) + (t : ℝ) / sqNorm k.val z : ℝ) : ℂ) * (z - stdPuncture k.val) =
          0 := by rw [← sub_eq_zero.mpr heq]; unfold sqRetract radial; push_cast; ring
      rcases mul_eq_zero.mp hdiff with h0 | hz0
      exacts [hcoef (Complex.ofReal_eq_zero.mp h0), hne (sub_eq_zero.mp hz0)]
    · rw [retractB_of_mem_gap hk]
      have hw := mem_box_convex t hk (gapRetract_mem_gap hk)
      exact ⟨gap_subset_rect k hw, notMem_stdPunctures_of_mem_gap hw⟩
  · rintro ⟨z, hzrect, hznot⟩
    simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, ofReal_one, one_mul]
    rcases mem_square_or_gap_of_mem_rect hzrect with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [retractB_of_mem_square hk]; exact sqRetract_mem_archGraph (fun h ↦ hznot ⟨k, h.symm⟩)
    · rw [retractB_of_mem_gap hk]; exact gapRetract_mem_archGraph hk
  · intro t z hz; rw [retractB_eq_self_of_mem_archGraph hz]
    simpa [show (1 - (t : ℝ) : ℂ) * (z : ℂ) + ((t : ℝ) : ℂ) * (z : ℂ) = z by ring] using hz

/-! ### 5. Step C: Homotopy equivalence between the arch graph and a wedge of circles -/

private def archParam (k : ℕ) (s : ℝ) : ℂ :=
  mkC (3 * (k : ℝ) - 1 + 6 * clampReal 0 (1 / 3) (s - 1 / 3)) (min 2 (min (6 * s) (6 * (1 - s))))

private lemma archParam_left (k : ℕ) {s : ℝ} (hs : s ≤ 1 / 3) :
    archParam k s = mkC (3 * (k : ℝ) - 1) (6 * s) := by
  unfold archParam
  rw [clampReal_of_le (by norm_num) (by linarith), min_eq_left (by linarith : 6 * s ≤ 6 * (1 - s)),
    min_eq_right (by linarith : 6 * s ≤ 2)]; ring_nf

private lemma archParam_mid (k : ℕ) {s : ℝ} (h1 : 1 / 3 ≤ s) (h2 : s ≤ 2 / 3) :
    archParam k s = mkC (3 * (k : ℝ) - 1 + 6 * (s - 1 / 3)) 2 := by
  unfold archParam
  rw [clampReal_of_mem (by linarith) (by linarith),
    min_eq_left (le_min (by linarith) (by linarith))]

private lemma archParam_right (k : ℕ) {s : ℝ} (hs : 2 / 3 ≤ s) :
    archParam k s = mkC (3 * (k : ℝ) + 1) (6 * (1 - s)) := by
  unfold archParam
  rw [clampReal_of_ge (by norm_num) (by linarith), min_eq_right (by linarith : 6 * (1 - s) ≤ 6 * s),
    min_eq_right (by linarith : 6 * (1 - s) ≤ 2)]; congr 1; ring

private lemma archParam_mem_arch (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    archParam k s ∈ arch k := by
  by_cases h1 : s ≤ 1 / 3
  · rw [archParam_left k h1]; exact Or.inl ⟨Or.inl (by simp), by simp; linarith, by simp; linarith⟩
  · by_cases h2 : s ≤ 2 / 3
    · rw [archParam_mid k (le_of_not_ge h1) h2]
      exact Or.inr ⟨by simp; linarith, by simp; linarith, by simp⟩
    · rw [archParam_right k (le_of_not_ge h2)]
      exact Or.inl ⟨Or.inr (by simp), by simp; linarith, by simp; linarith⟩

private def archInv (k : ℕ) (z : ℂ) : ℝ := (3 + (z.re - 3 * (k : ℝ)) * (3 - z.im)) / 6

private lemma archInv_mem_Icc {k : ℕ} {z : ℂ} (hz : z ∈ arch k) :
    0 ≤ archInv k z ∧ archInv k z ≤ 1 := by
  unfold archInv
  rcases hz with ⟨h | h, h0, h2⟩ | ⟨h1, h2, him⟩ <;> [rw [h]; rw [h]; rw [him]] <;>
    constructor <;> linarith

private lemma archInv_archParam (k : ℕ) (s : ℝ) : archInv k (archParam k s) = s := by
  by_cases h1 : s ≤ 1 / 3
  · rw [archParam_left k h1]; unfold archInv; simp [mkC]
  · by_cases h2 : s ≤ 2 / 3
    · rw [archParam_mid k (le_of_not_ge h1) h2]; unfold archInv; simp [mkC]; ring
    · rw [archParam_right k (le_of_not_ge h2)]; unfold archInv; simp [mkC]; ring

private lemma archParam_archInv {k : ℕ} {z : ℂ} (hz : z ∈ arch k) :
    archParam k (archInv k z) = z := by
  rcases hz with ⟨hre | hre, h0, h2⟩ | ⟨h1, h2, him⟩
  · rw [show archInv k z = z.im / 6 by unfold archInv; rw [hre]; ring,
      archParam_left k (by linarith)]
    exact Complex.ext (by simp [hre]) (by simp; ring)
  · rw [show archInv k z = 1 - z.im / 6 by unfold archInv; rw [hre]; ring,
      archParam_right k (by linarith)]
    exact Complex.ext (by simp [hre]) (by simp; ring)
  · rw [show archInv k z = (3 + (z.re - 3 * (k : ℝ))) / 6 by unfold archInv; rw [him]; ring,
      archParam_mid k (by linarith) (by linarith)]
    exact Complex.ext (by simp; ring) (by simp [him])

private lemma arch_inter_baseSeg {k : ℕ} {z : ℂ} (ha : z ∈ arch k) (him : z.im = 0) :
    (z.re = 3 * (k : ℝ) - 1 ∧ archInv k z = 0) ∨ (z.re = 3 * (k : ℝ) + 1 ∧ archInv k z = 1) := by
  rcases ha with ⟨h | h, -⟩ | ⟨-, -, h⟩
  · exact Or.inl ⟨h, by unfold archInv; rw [h, him]; ring⟩
  · exact Or.inr ⟨h, by unfold archInv; rw [h, him]; ring⟩
  · linarith

private abbrev WedgeFin (n : ℕ) := WedgeSum (fun _ : Fin (n + 1) ↦ (1 : Circle))

private def toWedgeVal (n : ℕ) (z : ℂ) : WedgeFin n := by
  classical
  exact if h : ∃ k : Fin (n + 1), z ∈ arch k.val then
    WedgeSum.incl _ h.choose (Circle.exp (2 * Real.pi * archInv h.choose.val z))
  else WedgeSum.base _

private lemma toWedgeVal_of_mem_arch {n : ℕ} {k : Fin (n + 1)} {z : ℂ} (hz : z ∈ arch k.val) :
    toWedgeVal n z = WedgeSum.incl _ k (Circle.exp (2 * Real.pi * archInv k.val z)) := by
  classical
  have hex : ∃ j : Fin (n + 1), z ∈ arch j.val := ⟨k, hz⟩
  unfold toWedgeVal; rw [dite_eq_left hex]
  have hjk : hex.choose = k := Fin.ext <|
    eq_of_mem_square_inter_square (arch_subset_square _ hex.choose_spec) (arch_subset_square _ hz)
  rw [hjk]

private lemma toWedgeVal_of_mem_baseSeg {n : ℕ} {z : ℂ} (hz : z ∈ baseSeg n) :
    toWedgeVal n z = WedgeSum.base _ := by
  classical
  by_cases ha : ∃ k : Fin (n + 1), z ∈ arch k.val
  · obtain ⟨k, hk⟩ := ha; rw [toWedgeVal_of_mem_arch hk]
    rcases arch_inter_baseSeg hk hz.2.2 with ⟨-, hinv⟩ | ⟨-, hinv⟩ <;> simp [hinv]
  · unfold toWedgeVal; rw [dite_eq_right ha]

private def toWedge (n : ℕ) : C(↥(archGraph n), WedgeFin n) :=
  ⟨fun z ↦ toWedgeVal n z, continuous_on_archGraph continuous_id
    (continuousOn_const.congr fun _ hz ↦ toWedgeVal_of_mem_baseSeg hz) fun k ↦
    ((WedgeSum.incl _ k).continuous.comp (Circle.exp.continuous.comp
      (by unfold archInv; fun_prop))).continuousOn.congr fun _ hz ↦ toWedgeVal_of_mem_arch hz⟩

private def loopVal (k : ℕ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then ((-1 + 9 * (k : ℝ) * t : ℝ) : ℂ)
  else if t ≤ 2 / 3 then archParam k (3 * t - 1)
  else ((-1 + 3 * (1 - t) * (3 * (k : ℝ) + 2) : ℝ) : ℂ)

private lemma loopVal_le {k : ℕ} {t : ℝ} (ht : t ≤ 1 / 3) :
    loopVal k t = ((-1 + 9 * (k : ℝ) * t : ℝ) : ℂ) := by unfold loopVal; rw [ite_eq_left ht]

private lemma loopVal_mid {k : ℕ} {t : ℝ} (ht1 : 1 / 3 ≤ t) (ht2 : t ≤ 2 / 3) :
    loopVal k t = archParam k (3 * t - 1) := by
  unfold loopVal
  by_cases h : t ≤ 1 / 3
  · obtain rfl : t = 1 / 3 := le_antisymm h ht1
    rw [ite_eq_left le_rfl, show 3 * (1 / 3 : ℝ) - 1 = 0 by norm_num,
      archParam_left k (by norm_num)]
    exact Complex.ext (by simp; ring) (by simp)
  · rw [ite_eq_right h, ite_eq_left ht2]

private lemma loopVal_ge {k : ℕ} {t : ℝ} (ht : 2 / 3 ≤ t) :
    loopVal k t = ((-1 + 3 * (1 - t) * (3 * (k : ℝ) + 2) : ℝ) : ℂ) := by
  unfold loopVal; rw [ite_eq_right (by linarith : ¬ t ≤ 1 / 3)]
  by_cases h2 : t ≤ 2 / 3
  · obtain rfl : t = 2 / 3 := le_antisymm h2 ht
    rw [ite_eq_left le_rfl, show 3 * (2 / 3 : ℝ) - 1 = 1 by norm_num,
      archParam_right k (by norm_num)]
    exact Complex.ext (by simp; ring) (by simp)
  · rw [ite_eq_right h2]

@[fun_prop]
private lemma continuous_loopVal (k : ℕ) : Continuous (loopVal k) := by
  unfold loopVal
  have ha : Continuous (archParam k) := by unfold archParam mkC clampReal; fun_prop
  refine Continuous.if_le (by fun_prop)
    (Continuous.if_le (ha.comp (by fun_prop)) (by fun_prop) continuous_id continuous_const
      fun t ht ↦ by
        rw [ht, show 3 * (2 / 3 : ℝ) - 1 = 1 by norm_num, archParam_right k (by norm_num)]
        exact Complex.ext (by simp; ring) (by simp))
    continuous_id continuous_const fun t ht ↦ by
      rw [ht, ite_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3),
        show 3 * (1 / 3 : ℝ) - 1 = 0 by norm_num, archParam_left k (by norm_num)]
      exact Complex.ext (by simp; ring) (by simp)

private lemma neg_one_mem_archGraph (n : ℕ) : (-1 : ℂ) ∈ archGraph n :=
  Or.inl ⟨by simp, by simp; linarith [Nat.cast_nonneg (α := ℝ) n], by simp⟩

private lemma loopVal_mem_archGraph {n : ℕ} (k : Fin (n + 1)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : loopVal k.val t ∈ archGraph n := by
  have hkn : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  by_cases h1 : t ≤ 1 / 3
  · left; rw [loopVal_le h1]; exact ⟨by simp; nlinarith, by simp; nlinarith, by simp⟩
  · by_cases h2 : t ≤ 2 / 3
    · right; rw [loopVal_mid (le_of_not_ge h1) h2]
      exact mem_iUnion.mpr ⟨k, archParam_mem_arch k.val (by linarith) (by linarith)⟩
    · left; rw [loopVal_ge (le_of_not_ge h2)]
      exact ⟨by simp; nlinarith, by simp; nlinarith, by simp⟩

private def loopPath (n : ℕ) (k : Fin (n + 1)) :
    Path (⟨-1, neg_one_mem_archGraph n⟩ : ↥(archGraph n)) ⟨-1, neg_one_mem_archGraph n⟩ where
  toFun t := ⟨loopVal k.val t, loopVal_mem_archGraph k t.2.1 t.2.2⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by change loopVal k.val 0 = -1; rw [loopVal_le (by norm_num)]; norm_num)
  target' := Subtype.ext (by change loopVal k.val 1 = -1; rw [loopVal_ge (by norm_num)]; norm_num)

private def fromWedge (n : ℕ) : C(WedgeFin n, ↥(archGraph n)) :=
  WedgeSum.lift (fun k ↦ (loopPath n k).toCircle) ⟨-1, neg_one_mem_archGraph n⟩
    fun k ↦ (loopPath n k).toCircle_one

private def reparamReal (t : ℝ) : ℝ := clampReal 0 1 (3 * t - 1)

private lemma toWedge_fromWedge_unitToCircle (n : ℕ) (k : Fin (n + 1)) (t : I) :
    toWedge n (fromWedge n (WedgeSum.incl _ k (unitToCircle t))) =
      WedgeSum.incl _ k (Circle.exp (2 * Real.pi * reparamReal t)) := by
  have hfg : fromWedge n (WedgeSum.incl _ k (unitToCircle t)) = loopPath n k t := by
    simp only [fromWedge, WedgeSum.lift_incl, (loopPath n k).toCircle_unitToCircle]
  rw [hfg]; change toWedgeVal n (loopVal k.val t) = _
  have hkn : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  by_cases h1 : (t : ℝ) ≤ 1 / 3
  · rw [loopVal_le h1, toWedgeVal_of_mem_baseSeg ⟨by simp; nlinarith [t.2.1],
      by simp; nlinarith [t.2.1], by simp⟩,
      show reparamReal t = 0 from clampReal_of_le zero_le_one (by linarith)]; simp
  · by_cases h2 : (t : ℝ) ≤ 2 / 3
    · rw [loopVal_mid (le_of_not_ge h1) h2,
        toWedgeVal_of_mem_arch (archParam_mem_arch k.val (by linarith) (by linarith)),
        archInv_archParam k.val (3 * t - 1),
        show reparamReal t = 3 * t - 1 from clampReal_of_mem (by linarith) (by linarith)]
    · rw [loopVal_ge (le_of_not_ge h2), toWedgeVal_of_mem_baseSeg ⟨by simp; nlinarith [t.2.2],
        by simp; nlinarith [t.2.2], by simp⟩,
        show reparamReal t = 1 from clampReal_of_ge zero_le_one (by linarith)]; simp

private lemma exists_reparamCircleHomotopy :
    ∃ H : C(I × Circle, Circle), (∀ τ, H (τ, 1) = 1) ∧
      (∀ t : I, H (0, unitToCircle t) = Circle.exp (2 * Real.pi * reparamReal t)) ∧
      (∀ c, H (1, c) = c) := by
  let q : C(I × I, I × Circle) := (ContinuousMap.id I).prodMap unitToCircle
  have hq : IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous
      (Function.surjective_id.prodMap unitToCircle_surjective)
  let F : C(I × I, Circle) :=
    ⟨fun p ↦ Circle.exp (2 * Real.pi * ((1 - (p.1 : ℝ)) * reparamReal p.2 + (p.1 : ℝ) * p.2)),
      by unfold reparamReal clampReal; fun_prop⟩
  have hF0 (τ : I) : F (τ, 0) = 1 := by
    change Circle.exp (2 * Real.pi * ((1 - (τ : ℝ)) * clampReal 0 1 (3 * 0 - 1) + (τ : ℝ) * 0)) = 1
    rw [clampReal_of_le zero_le_one (by norm_num)]; simp
  have hF1 (τ : I) : F (τ, 1) = 1 := by
    change Circle.exp (2 * Real.pi * ((1 - (τ : ℝ)) * clampReal 0 1 (3 * 1 - 1) + (τ : ℝ) * 1)) = 1
    rw [clampReal_of_ge zero_le_one (by norm_num)]; simp
  have hfac : Function.FactorsThrough F q := by
    rintro ⟨τ, s⟩ ⟨τ', t⟩ h; obtain ⟨rfl, hst⟩ := Prod.ext_iff.mp h
    rcases eq_or_of_unitToCircle_eq hst with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, (hF0 τ).trans (hF1 τ).symm, (hF1 τ).trans (hF0 τ).symm]
  have hG (τ t : I) : hq.lift F hfac (τ, unitToCircle t) = F (τ, t) :=
    DFunLike.congr_fun (hq.lift_comp F hfac) (τ, t)
  refine ⟨hq.lift F hfac, fun τ ↦ ?_, fun t ↦ ?_, fun c ↦ ?_⟩
  · simpa only [unitToCircle_zero] using (hG τ 0).trans (hF0 τ)
  · exact (hG 0 t).trans (by simp [F])
  · obtain ⟨t, rfl⟩ := unitToCircle_surjective c
    exact (hG 1 t).trans (by simp [F, unitToCircle_apply])

private lemma toWedge_comp_fromWedge_homotopic (n : ℕ) :
    ((toWedge n).comp (fromWedge n)).Homotopic (ContinuousMap.id (WedgeFin n)) := by
  obtain ⟨H₀, hH1, h0, h1⟩ := exists_reparamCircleHomotopy
  let f : Fin (n + 1) → C(I × Circle, WedgeFin n) :=
    fun k ↦ (WedgeSum.incl (fun _ : Fin (n + 1) ↦ (1 : Circle)) k).comp H₀
  let hf : ∀ (k : Fin (n + 1)) (τ : I), f k (τ, 1) = ContinuousMap.const I (WedgeSum.base _) τ :=
    fun k τ ↦ by simp [f, hH1]
  let H : C(I × WedgeFin n, WedgeFin n) := WedgeSum.liftProd f (.const I (WedgeSum.base _)) hf
  refine ⟨⟨H, fun w ↦ ?_, fun w ↦ ?_⟩⟩
  · induction w using WedgeSum.ind with
    | base =>
      change H (0, WedgeSum.base _) = toWedge n (fromWedge n (WedgeSum.base _))
      rw [WedgeSum.liftProd_base f _ hf 0,
        show fromWedge n (WedgeSum.base _) = ⟨-1, neg_one_mem_archGraph n⟩ from
          WedgeSum.lift_base _ _ _]
      exact (toWedgeVal_of_mem_baseSeg ⟨by simp, by simp; linarith [Nat.cast_nonneg (α := ℝ) n],
        by simp⟩).symm
    | incl k c =>
      obtain ⟨t, rfl⟩ := unitToCircle_surjective c
      change H (0, WedgeSum.incl _ k (unitToCircle t)) = _
      rw [WedgeSum.liftProd_incl f _ hf 0 k (unitToCircle t)]
      dsimp only [f, ContinuousMap.comp_apply]
      rw [h0]
      exact (toWedge_fromWedge_unitToCircle n k t).symm
  · induction w using WedgeSum.ind with
    | base => exact WedgeSum.liftProd_base f _ hf 1
    | incl k c =>
      change H (1, WedgeSum.incl _ k c) = WedgeSum.incl _ k c
      rw [WedgeSum.liftProd_incl f _ hf 1 k c]; dsimp only [f, ContinuousMap.comp_apply]; rw [h1]

private def homotopyArchVal (n : ℕ) (τ : I) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ k : Fin (n + 1), z ∈ arch k.val then
    loopVal h.choose.val ((1 - (τ : ℝ)) * archInv h.choose.val z +
      (τ : ℝ) * ((1 + archInv h.choose.val z) / 3))
  else ((-1 + (τ : ℝ) * (z.re + 1) : ℝ) : ℂ)

private lemma homotopyArchVal_of_mem_arch {n : ℕ} (τ : I) {k : Fin (n + 1)} {z : ℂ}
    (hz : z ∈ arch k.val) :
    homotopyArchVal n τ z = loopVal k.val ((1 - (τ : ℝ)) * archInv k.val z +
      (τ : ℝ) * ((1 + archInv k.val z) / 3)) := by
  classical
  have hex : ∃ j : Fin (n + 1), z ∈ arch j.val := ⟨k, hz⟩
  unfold homotopyArchVal; rw [dite_eq_left hex]
  have hjk : hex.choose = k := Fin.ext <|
    eq_of_mem_square_inter_square (arch_subset_square _ hex.choose_spec) (arch_subset_square _ hz)
  rw [hjk]

private lemma homotopyArchVal_of_mem_baseSeg {n : ℕ} (τ : I) {z : ℂ} (hz : z ∈ baseSeg n) :
    homotopyArchVal n τ z = ((-1 + (τ : ℝ) * (z.re + 1) : ℝ) : ℂ) := by
  classical
  by_cases ha : ∃ k : Fin (n + 1), z ∈ arch k.val
  · obtain ⟨k, hk⟩ := ha; rw [homotopyArchVal_of_mem_arch τ hk]
    rcases arch_inter_baseSeg hk hz.2.2 with ⟨hre, hinv⟩ | ⟨hre, hinv⟩
    · rw [hinv, loopVal_le (by linarith [τ.2.2]), hre]; congr 1; ring
    · rw [hinv, loopVal_ge (by linarith [τ.2.2]), hre]; congr 1; ring
  · unfold homotopyArchVal; rw [dite_eq_right ha]

private lemma homotopyArchVal_mem_archGraph {n : ℕ} (τ : I) {z : ℂ} (hz : z ∈ archGraph n) :
    homotopyArchVal n τ z ∈ archGraph n := by
  rcases hz with hb | ⟨_, ⟨k, rfl⟩, ha⟩
  · left; rw [homotopyArchVal_of_mem_baseSeg τ hb]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact ⟨by simp; nlinarith [hb.1, τ.2.1, τ.2.2], by simp; nlinarith [hb.2.1, τ.2.1, τ.2.2],
      by simp⟩
  · rw [homotopyArchVal_of_mem_arch τ ha]; have hs := archInv_mem_Icc ha
    exact loopVal_mem_archGraph k (by nlinarith [τ.2.1, τ.2.2, hs.1, hs.2])
      (by nlinarith [τ.2.1, τ.2.2, hs.1, hs.2])

private lemma fromWedge_comp_toWedge_homotopic (n : ℕ) :
    ((fromWedge n).comp (toWedge n)).Homotopic (ContinuousMap.id ↥(archGraph n)) := by
  let Hfun : I × ↥(archGraph n) → ↥(archGraph n) :=
    fun p ↦ ⟨homotopyArchVal n p.1 p.2, homotopyArchVal_mem_archGraph p.1 p.2.2⟩
  have hcont : Continuous Hfun := Continuous.subtype_mk
    (continuous_on_archGraph (proj := Prod.snd) continuous_snd
      ((Continuous.continuousOn (by fun_prop)).congr fun p hp ↦
        homotopyArchVal_of_mem_baseSeg p.1 hp)
      fun k ↦ (Continuous.continuousOn ((continuous_loopVal k.val).comp
        (by unfold archInv; fun_prop))).congr fun p hp ↦ homotopyArchVal_of_mem_arch p.1 hp) _
  refine ⟨{ toFun := Hfun, continuous_toFun := hcont, map_zero_left := ?_, map_one_left := ?_ }⟩
  · rintro ⟨z, hz⟩; apply Subtype.ext
    change homotopyArchVal n 0 z = (fromWedge n (toWedge n ⟨z, hz⟩) : ℂ)
    rcases hz with hb | ⟨_, ⟨k, rfl⟩, ha⟩
    · rw [homotopyArchVal_of_mem_baseSeg 0 hb]
      have htw : toWedge n ⟨z, Or.inl hb⟩ = WedgeSum.base _ := toWedgeVal_of_mem_baseSeg hb
      rw [htw]; simp [fromWedge]
    · rw [homotopyArchVal_of_mem_arch 0 ha]
      have htw : toWedge n ⟨z, Or.inr (mem_iUnion.mpr ⟨k, ha⟩)⟩ =
          WedgeSum.incl _ k (unitToCircle ⟨archInv k.val z, archInv_mem_Icc ha⟩) := by
        change toWedgeVal n z = _; rw [toWedgeVal_of_mem_arch ha, unitToCircle_apply]
      rw [htw, fromWedge, WedgeSum.lift_incl, (loopPath n k).toCircle_unitToCircle]; simp [loopPath]
  · rintro ⟨z, hz⟩; apply Subtype.ext; change homotopyArchVal n 1 z = z
    rcases hz with hb | ⟨_, ⟨k, rfl⟩, ha⟩
    · rw [homotopyArchVal_of_mem_baseSeg 1 hb]; exact Complex.ext (by simp) (by simp [hb.2.2])
    · rw [homotopyArchVal_of_mem_arch 1 ha]; have hs := archInv_mem_Icc ha
      simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      rw [loopVal_mid (by linarith [hs.1]) (by linarith [hs.2]),
        show 3 * ((1 + archInv k.val z) / 3) - 1 = archInv k.val z by ring, archParam_archInv ha]

private def homotopyEquivWedgeSum (n : ℕ) : ↥(archGraph n) ≃ₕ WedgeFin n where
  toFun := toWedge n
  invFun := fromWedge n
  left_inv := fromWedge_comp_toWedge_homotopic n
  right_inv := toWedge_comp_fromWedge_homotopic n

/-! ### 6. Main theorems and concrete witnesses -/

/-- For every finite subset $s \subseteq \mathbb{C}$, the punctured plane $\mathbb{C} \setminus s$
is homotopy equivalent to the wedge sum of circles $\bigvee_{p \in s} S^1$. -/
theorem nonempty_compl_homotopyEquiv_wedgeSum_circle {s : Set ℂ} (hs : s.Finite) :
    Nonempty (↥(sᶜ : Set ℂ) ≃ₕ WedgeSum (fun _ : s ↦ (1 : Circle))) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : ContractibleSpace ↥((∅ : Set ℂ)ᶜ) := contractibleSpace_compl_empty
    have : IsEmpty (∅ : Set ℂ) := Set.isEmpty_coe_sort.mpr rfl
    have : ContractibleSpace (WedgeSum (fun _ : (∅ : Set ℂ) ↦ (1 : Circle))) := inferInstance
    exact ⟨{ toFun := ContinuousMap.const _ (id_nullhomotopic _).choose
             invFun := ContinuousMap.const _ (id_nullhomotopic _).choose
             left_inv := (id_nullhomotopic _).choose_spec.symm
             right_inv := (id_nullhomotopic _).choose_spec.symm }⟩
  · have hpos : s.ncard ≠ 0 := ((Set.ncard_pos hs).mpr hne).ne'
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hfin : (stdPunctures n).Finite := finite_range _
    obtain ⟨e, he⟩ := (exists_homeomorph_image_eq_iff_ncard_eq hs hfin).mpr
      (by rw [hn, ncard_stdPunctures])
    have hcompl : e '' sᶜ = (stdPunctures n)ᶜ := by rw [e.image_compl, he]
    let e₁ : ↥(sᶜ : Set ℂ) ≃ₕ ↥(stdPunctures n)ᶜ :=
      ((e.image sᶜ).trans (Homeomorph.setCongr hcompl)).toHomotopyEquiv
    let _ := hs.fintype
    let eIdx : Fin (n + 1) ≃ s :=
      (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hn)).symm
    let e₂ : WedgeFin n ≃ₕ WedgeSum (fun _ : s ↦ (1 : Circle)) :=
      (WedgeSum.reindexHomeomorph eIdx (fun _ : s ↦ (1 : Circle))).toHomotopyEquiv
    exact ⟨(((e₁.trans (homotopyEquivRectDiff n).symm).trans
      (homotopyEquivArchGraphRect n).symm).trans (homotopyEquivWedgeSum n)).trans e₂⟩

/-- **Finitely punctured complex planes are $K(F_s, 1)$ spaces**: for every finite subset
$s \subseteq \mathbb{C}$ and every basepoint $x \in \mathbb{C} \setminus s$, the punctured plane
$\mathbb{C} \setminus s$ is an Eilenberg--Mac Lane space of type $K(F_s, 1)$ for the free group
$F_s$ on $s$. -/
theorem isEilenbergMacLaneSpaceOne_compl_finite_complex {s : Set ℂ} (hs : s.Finite)
    (x : ↥(sᶜ : Set ℂ)) : IsEilenbergMacLaneSpaceOne (FreeGroup s) ↥(sᶜ : Set ℂ) x := by
  obtain ⟨e⟩ := nonempty_compl_homotopyEquiv_wedgeSum_circle hs
  exact (WedgeSum.isEilenbergMacLaneSpaceOne_circle ↥s).of_homotopyEquiv e.symm x

/-- Degree-indexed $K(F_s, 1)$ characterization of a finitely punctured complex plane
$\mathbb{C} \setminus s$ at every basepoint $x \in \mathbb{C} \setminus s$. -/
theorem isEilenbergMacLaneSpace_compl_finite_complex {s : Set ℂ} (hs : s.Finite)
    (x : ↥(sᶜ : Set ℂ)) : IsEilenbergMacLaneSpace (FreeGroup s) 1 ↥(sᶜ : Set ℂ) x :=
  isEilenbergMacLaneSpace_one_iff.mpr (isEilenbergMacLaneSpaceOne_compl_finite_complex hs x)

/-- **Finitely punctured complex planes are aspherical**: for every finite subset
$s \subseteq \mathbb{C}$ and every basepoint $x \in \mathbb{C} \setminus s$, the punctured plane
$\mathbb{C} \setminus s$ is path-connected with trivial higher homotopy groups $\pi_k$ for all
$k \ge 2$. -/
theorem isAspherical_compl_finite_complex {s : Set ℂ} (hs : s.Finite) (x : ↥(sᶜ : Set ℂ)) :
    IsAspherical ↥(sᶜ : Set ℂ) x :=
  (isEilenbergMacLaneSpaceOne_compl_finite_complex hs x).isAspherical

/-- No nonempty finite puncture of $\mathbb{C}$ is simply connected, because its fundamental group
is the nontrivial free group on $s$. -/
theorem not_simplyConnectedSpace_compl_finite_of_nonempty {s : Set ℂ} (hs : s.Finite)
    (hne : s.Nonempty) : ¬ SimplyConnectedSpace ↥(sᶜ : Set ℂ) := by
  intro _
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hx⟩ := hs.exists_notMem
  obtain ⟨φ⟩ := (isEilenbergMacLaneSpaceOne_compl_finite_complex hs
    ⟨x, hx⟩).nonempty_fundamentalGroupMulEquiv
  have : Subsingleton (FreeGroup s) := φ.toEquiv.subsingleton_congr.mp inferInstance
  have hne1 : FreeGroup.of (⟨p, hp⟩ : s) ≠ 1 := fun h ↦ by
    have hval := congrArg (FreeGroup.lift (fun _ : s ↦ Multiplicative.ofAdd (1 : ℤ))) h
    simp only [FreeGroup.lift_apply_of, map_one] at hval
    have : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective hval
    omega
  exact hne1 (Subsingleton.elim _ _)

/-- A finitely punctured complex plane $\mathbb{C} \setminus s$ is simply connected if and only if
$s = \emptyset$. -/
theorem simplyConnectedSpace_compl_finite_complex_iff {s : Set ℂ} (hs : s.Finite) :
    SimplyConnectedSpace ↥(sᶜ : Set ℂ) ↔ s = ∅ := by
  constructor
  · intro hsc; by_contra hne
    exact not_simplyConnectedSpace_compl_finite_of_nonempty hs
      (Set.nonempty_iff_ne_empty.mpr hne) hsc
  · rintro rfl
    have : ContractibleSpace ↥((∅ : Set ℂ)ᶜ) := contractibleSpace_compl_empty
    exact SimplyConnectedSpace.ofContractible _

/-- A finitely punctured complex plane $\mathbb{C} \setminus s$ is contractible if and only if
$s = \emptyset$. -/
theorem contractibleSpace_compl_finite_complex_iff {s : Set ℂ} (hs : s.Finite) :
    ContractibleSpace ↥(sᶜ : Set ℂ) ↔ s = ∅ :=
  ⟨fun _ ↦ (simplyConnectedSpace_compl_finite_complex_iff hs).mp
    (SimplyConnectedSpace.ofContractible _), fun h ↦ h ▸ contractibleSpace_compl_empty⟩

/-- Concrete positive witness: the unpunctured plane $\mathbb{C} \setminus \emptyset$ is
aspherical at every basepoint. -/
theorem isAspherical_compl_empty_complex (x : ↥((∅ : Set ℂ)ᶜ)) :
    IsAspherical ↥((∅ : Set ℂ)ᶜ) x :=
  isAspherical_compl_finite_complex finite_empty x

/-- Concrete positive witness: the once-punctured plane $\mathbb{C} \setminus \{p\}$ is aspherical
at every basepoint. -/
theorem isAspherical_compl_singleton_complex (p : ℂ) (x : ↥(({p} : Set ℂ)ᶜ)) :
    IsAspherical ↥(({p} : Set ℂ)ᶜ) x :=
  isAspherical_compl_finite_complex (finite_singleton p) x

/-- Concrete positive witness: the twice-punctured plane $\mathbb{C} \setminus \{p, q\}$ is
aspherical at every basepoint. -/
theorem isAspherical_compl_pair_complex (p q : ℂ) (x : ↥(({p, q} : Set ℂ)ᶜ)) :
    IsAspherical ↥(({p, q} : Set ℂ)ᶜ) x :=
  isAspherical_compl_finite_complex ((finite_singleton q).insert p) x

/-- Concrete negative witness: the once-punctured plane $\mathbb{C} \setminus \{p\}$ is not simply
connected. -/
theorem not_simplyConnectedSpace_compl_singleton_complex (p : ℂ) :
    ¬ SimplyConnectedSpace ↥(({p} : Set ℂ)ᶜ) :=
  not_simplyConnectedSpace_compl_finite_of_nonempty (finite_singleton p) (singleton_nonempty p)

/-- Concrete negative witness: the once-punctured plane $\mathbb{C} \setminus \{p\}$ is not
contractible. -/
theorem not_contractibleSpace_compl_singleton_complex (p : ℂ) :
    ¬ ContractibleSpace ↥(({p} : Set ℂ)ᶜ) := fun _ ↦
  not_simplyConnectedSpace_compl_singleton_complex p (SimplyConnectedSpace.ofContractible _)

end TauCeti

end
