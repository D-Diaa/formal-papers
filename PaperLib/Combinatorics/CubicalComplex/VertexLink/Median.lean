module

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Basic
public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import PaperLib.Combinatorics.CubicalComplex.Subcube.Flag
public import Mathlib.InformationTheory.Hamming

/-!
# Coordinate-Freed Extensions, Boolean Medians, and Subcube Hamming Gates

This module develops coordinate-freed subcube extensions, Boolean ternary medians, coordinatewise
hypercube medians, median-closed vertex subsets, subcube gate projections, and Hamming metric
interval characterizations over arbitrary coordinate index types `ι` (specializing to `[Fintype ι]`
solely where finite Hamming distances are evaluated).

## Main declarations

- `Bool.median3`: ternary Boolean majority operation and its algebraic identities.
- `Subcube.freeExtend`: coordinate-freed extension `ext(a, σ)` freeing coordinates in
  `σ : Finset ι`.
- `Subcube.median`, `Subcube.IsMedianClosed`: coordinatewise hypercube median and median-closed
  vertex subsets.
- `Subcube.gate`, `Subcube.hammingInterval`: subcube gate projections and Hamming metric intervals.
- `Subcube.hammingDist_eq_add_gate`, `Subcube.eq_gate_iff_forall_verts`,
  `Subcube.mem_hammingInterval_inter_iff_eq_median`: Hamming gate uniqueness and metric interval
  median characterization.
-/

@[expose] public section

namespace Bool

/-- Ternary Boolean majority operation returning the unique truth value attained by at least two of
`a`, `b`, `c`. -/
def median3 (a b c : Bool) : Bool :=
  (a && b) || (b && c) || (c && a)

/-- Definitional expansion of `Bool.median3`. -/
lemma median3_def (a b c : Bool) : median3 a b c = ((a && b) || (b && c) || (c && a)) := rfl

/-- Majority law `median3 a a b = a`. -/
@[simp, grind =] theorem median3_self_left (a b : Bool) : median3 a a b = a := by
  cases a <;> cases b <;> rfl

/-- Majority law `median3 a b b = b`. -/
@[simp, grind =] theorem median3_self_right (a b : Bool) : median3 a b b = b := by
  cases a <;> cases b <;> rfl

/-- Majority law `median3 a b a = a`. -/
@[simp, grind =] theorem median3_self_mid (a b : Bool) : median3 a b a = a := by
  cases a <;> cases b <;> rfl

/-- Swapping the first two arguments of `Bool.median3` preserves the majority value. -/
theorem median3_comm_left (a b c : Bool) : median3 a b c = median3 b a c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Swapping the last two arguments of `Bool.median3` preserves the majority value. -/
theorem median3_comm_right (a b c : Bool) : median3 a b c = median3 a c b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Cyclic rotation of the three arguments of `Bool.median3` preserves the majority value. -/
theorem median3_rotate (a b c : Bool) : median3 a b c = median3 b c a := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Ternary self-distributivity `med(a, b, med(u, v, w)) = med(med(a, b, u), med(a, b, v), w)`. -/
theorem median3_median3_distrib_right (a b u v w : Bool) :
    median3 a b (median3 u v w) = median3 (median3 a b u) (median3 a b v) w := by
  cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> rfl

/-- Full ternary self-distributivity of `Bool.median3`. -/
theorem median3_median3_distrib (a b u v w : Bool) :
    median3 a b (median3 u v w) =
      median3 (median3 a b u) (median3 a b v) (median3 a b w) := by
  cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> rfl

/-- Evaluating `median3 false true c` returns `c`. -/
@[simp] theorem median3_false_true (c : Bool) : median3 false true c = c := by
  cases c <;> rfl

/-- Evaluating `median3 true false c` returns `c`. -/
@[simp] theorem median3_true_false (c : Bool) : median3 true false c = c := by
  cases c <;> rfl

end Bool

namespace Subcube

section FreeExtend
variable {ι : Type*}

/-- Coordinate-freed extension `a.freeExtend σ` of a subcube `a` by a finite coordinate subset
`σ : Finset ι`, setting coordinates in `σ` to `none` (`*`) and keeping `a i` outside `σ`. -/
noncomputable def freeExtend (a : Subcube ι) (σ : Finset ι) : Subcube ι :=
  ⟨fun i ↦ @ite _ (i ∈ σ) (Classical.propDecidable _) none (a i)⟩

/-- Definitional expansion of `Subcube.freeExtend`. -/
lemma freeExtend_def (a : Subcube ι) (σ : Finset ι) :
    a.freeExtend σ = ⟨fun i ↦ @ite _ (i ∈ σ) (Classical.propDecidable _) none (a i)⟩ := rfl

/-- Coordinates in `σ` become free (`none`) in `a.freeExtend σ`. -/
@[simp, grind =] theorem freeExtend_apply_of_mem {a : Subcube ι} {σ : Finset ι} {i : ι}
    (hi : i ∈ σ) : a.freeExtend σ i = none := by
  rw [freeExtend_def, coe_mk, ite_eq_left hi]

/-- Coordinates outside `σ` retain their value `a i` in `a.freeExtend σ`. -/
@[simp, grind =] theorem freeExtend_apply_of_notMem {a : Subcube ι} {σ : Finset ι} {i : ι}
    (hi : i ∉ σ) : a.freeExtend σ i = a i := by
  rw [freeExtend_def, coe_mk, ite_eq_right hi]

/-- Extending `a` by the empty coordinate finset `∅` leaves `a` unchanged. -/
@[simp] theorem freeExtend_empty (a : Subcube ι) : a.freeExtend ∅ = a := by
  ext i
  simp

/-- Extending a `0`-dimensional vertex subcube `Subcube.vertex x` by `σ` recovers
`Subcube.ofVertexFinset x σ`. -/
@[simp] theorem freeExtend_vertex_eq_ofVertexFinset (x : ι → Bool) (σ : Finset ι) :
    (vertex x).freeExtend σ = ofVertexFinset x σ := by
  ext i
  by_cases hi : i ∈ σ <;> simp [hi]

/-- The free coordinate set of `a.freeExtend σ` is `a.freeSet ∪ (σ : Set ι)`. -/
@[simp] theorem freeSet_freeExtend (a : Subcube ι) (σ : Finset ι) :
    (a.freeExtend σ).freeSet = a.freeSet ∪ (σ : Set ι) := by
  ext i
  by_cases hi : i ∈ σ
  · simp [hi]
  · simp [hi]

/-- Every subcube `a` is a face of its coordinate-freed extension `a.freeExtend σ`. -/
theorem le_freeExtend (a : Subcube ι) (σ : Finset ι) : a ≤ a.freeExtend σ := by
  intro i b h
  by_cases hi : i ∈ σ
  · rw [freeExtend_apply_of_mem hi] at h
    cases h
  · rwa [freeExtend_apply_of_notMem hi] at h

/-- `a.freeExtend` is monotone in the finite set of freed coordinates. -/
theorem freeExtend_mono {a : Subcube ι} {σ τ : Finset ι} (hστ : σ ⊆ τ) :
    a.freeExtend σ ≤ a.freeExtend τ := by
  intro i b hτ
  by_cases hiτ : i ∈ τ
  · rw [freeExtend_apply_of_mem hiτ] at hτ
    cases hτ
  · have hiσ : i ∉ σ := fun h ↦ hiτ (hστ h)
    rw [freeExtend_apply_of_notMem hiτ] at hτ
    rwa [freeExtend_apply_of_notMem hiσ]

/-- For coordinate sets `σ, τ` disjoint from `a.freeSet`, `a.freeExtend σ ≤ a.freeExtend τ` holds
iff `σ ⊆ τ`. -/
theorem freeExtend_le_freeExtend_iff_of_disjoint {a : Subcube ι} {σ τ : Finset ι}
    (hσ : Disjoint (σ : Set ι) a.freeSet) :
    a.freeExtend σ ≤ a.freeExtend τ ↔ σ ⊆ τ := by
  refine ⟨fun h i hiσ ↦ ?_, freeExtend_mono⟩
  by_contra hiτ
  have hia : i ∉ a.freeSet := Set.disjoint_left.mp hσ hiσ
  rw [mem_freeSet_iff] at hia
  cases hai : a i with
  | none => exact (hia hai).elim
  | some b =>
    have hτ : a.freeExtend τ i = some b := (freeExtend_apply_of_notMem hiτ).trans hai
    have hσi := h i b hτ
    rw [freeExtend_apply_of_mem hiσ] at hσi
    cases hσi

/-- If `σ` is nonempty and disjoint from `a.freeSet`, then `a < a.freeExtend σ`. -/
theorem lt_freeExtend_of_nonempty_of_disjoint {a : Subcube ι} {σ : Finset ι}
    (hσ : σ.Nonempty) (hdisj : Disjoint (σ : Set ι) a.freeSet) :
    a < a.freeExtend σ := by
  refine lt_of_le_of_ne (a.le_freeExtend σ) fun heq ↦ ?_
  obtain ⟨i, hiσ⟩ := hσ
  have hia : i ∉ a.freeSet := Set.disjoint_left.mp hdisj hiσ
  have hi_ext : i ∈ (a.freeExtend σ).freeSet := by simp [hiσ]
  rw [← heq] at hi_ext
  exact hia hi_ext

/-- Extending a finite-dimensional subcube by a `Finset` preserves finite-dimensionality. -/
theorem IsFiniteDim.freeExtend {a : Subcube ι} (ha : a.IsFiniteDim) (σ : Finset ι) :
    (a.freeExtend σ).IsFiniteDim := by
  rw [isFiniteDim_iff, freeSet_freeExtend]
  exact ha.union σ.finite_toSet

/-- When `σ` is disjoint from `a.freeSet`, freeing `σ` increases dimension by `σ.card`. -/
theorem IsFiniteDim.dim_freeExtend_of_disjoint {a : Subcube ι} (ha : a.IsFiniteDim)
    {σ : Finset ι} (hdisj : Disjoint (σ : Set ι) a.freeSet) :
    (a.freeExtend σ).dim = a.dim + σ.card := by
  rw [dim_def, freeSet_freeExtend, Set.ncard_union_eq hdisj.symm ha σ.finite_toSet,
    ← dim_def, Set.ncard_coe_finset]

end FreeExtend

section MedianAndGates
variable {ι : Type*}

/-- Coordinatewise Boolean median (ternary majority) on `{false, true} ^ ι`. -/
def median (x y z : ι → Bool) : ι → Bool :=
  fun i ↦ Bool.median3 (x i) (y i) (z i)

/-- Definitional expansion of `Subcube.median`. -/
lemma median_def (x y z : ι → Bool) :
    median x y z = fun i ↦ Bool.median3 (x i) (y i) (z i) := rfl

/-- Coordinatewise evaluation of `Subcube.median`. -/
@[simp, grind =] theorem median_apply (x y z : ι → Bool) (i : ι) :
    median x y z i = Bool.median3 (x i) (y i) (z i) := rfl

/-- Majority law `med(x, x, y) = x` on `{false, true} ^ ι`. -/
@[simp, grind =] theorem median_self_left (x y : ι → Bool) : median x x y = x := by
  ext i
  simp

/-- Majority law `med(x, y, y) = y` on `{false, true} ^ ι`. -/
@[simp, grind =] theorem median_self_right (x y : ι → Bool) : median x y y = y := by
  ext i
  simp

/-- Majority law `med(x, y, x) = x` on `{false, true} ^ ι`. -/
@[simp, grind =] theorem median_self_mid (x y : ι → Bool) : median x y x = x := by
  ext i
  simp

/-- Symmetry of `Subcube.median` in its first two arguments. -/
theorem median_comm_left (x y z : ι → Bool) : median x y z = median y x z := by
  ext i
  exact Bool.median3_comm_left (x i) (y i) (z i)

/-- Symmetry of `Subcube.median` in its last two arguments. -/
theorem median_comm_right (x y z : ι → Bool) : median x y z = median x z y := by
  ext i
  exact Bool.median3_comm_right (x i) (y i) (z i)

/-- Cyclic symmetry `med(x, y, z) = med(y, z, x)` of `Subcube.median`. -/
theorem median_rotate (x y z : ι → Bool) : median x y z = median y z x := by
  ext i
  exact Bool.median3_rotate (x i) (y i) (z i)

/-- Right self-distributivity `med(x, y, med(u, v, w)) = med(med(x, y, u), med(x, y, v), w)`. -/
theorem median_median_distrib_right (x y u v w : ι → Bool) :
    median x y (median u v w) = median (median x y u) (median x y v) w := by
  ext i
  exact Bool.median3_median3_distrib_right (x i) (y i) (u i) (v i) (w i)

/-- Full ternary self-distributivity of `Subcube.median` on `{false, true} ^ ι`. -/
theorem median_median_distrib (x y u v w : ι → Bool) :
    median x y (median u v w) =
      median (median x y u) (median x y v) (median x y w) := by
  ext i
  exact Bool.median3_median3_distrib (x i) (y i) (u i) (v i) (w i)

/-- A subset `M ⊆ {false, true} ^ ι` is median-closed if `Subcube.median x y z ∈ M` whenever
`x, y, z ∈ M`. -/
def IsMedianClosed (M : Set (ι → Bool)) : Prop :=
  ∀ ⦃x y z : ι → Bool⦄, x ∈ M → y ∈ M → z ∈ M → median x y z ∈ M

/-- Definitional expansion of `Subcube.IsMedianClosed`. -/
lemma isMedianClosed_def (M : Set (ι → Bool)) :
    IsMedianClosed M = (∀ ⦃x y z : ι → Bool⦄, x ∈ M → y ∈ M → z ∈ M → median x y z ∈ M) := rfl

/-- Characterization of `Subcube.IsMedianClosed` by closure under ternary `Subcube.median`. -/
@[grind =] theorem isMedianClosed_iff {M : Set (ι → Bool)} :
    IsMedianClosed M ↔ ∀ ⦃x y z : ι → Bool⦄, x ∈ M → y ∈ M → z ∈ M → median x y z ∈ M := Iff.rfl

/-- The empty subset of `{false, true} ^ ι` is vacuously median-closed. -/
@[simp] theorem isMedianClosed_empty : IsMedianClosed (∅ : Set (ι → Bool)) :=
  fun _ _ _ hx _ _ ↦ hx

/-- The ambient hypercube vertex set `Set.univ` is median-closed. -/
@[simp] theorem isMedianClosed_univ : IsMedianClosed (Set.univ : Set (ι → Bool)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Intersection of two median-closed subsets of `{false, true} ^ ι` is median-closed. -/
theorem IsMedianClosed.inter {M₁ M₂ : Set (ι → Bool)}
    (h₁ : IsMedianClosed M₁) (h₂ : IsMedianClosed M₂) : IsMedianClosed (M₁ ∩ M₂) :=
  fun _ _ _ hx hy hz ↦ ⟨h₁ hx.1 hy.1 hz.1, h₂ hx.2 hy.2 hz.2⟩

/-- The vertex set `c.verts` of every subcube `c : Subcube ι` is median-closed. -/
theorem isMedianClosed_verts (c : Subcube ι) : IsMedianClosed c.verts := by
  intro x y z hx hy hz i b hci
  rw [median_apply, hx i b hci, hy i b hci, hz i b hci, Bool.median3_self_left]

/-- The subcube gate projection `c.gate z` of a vertex `z` onto `c`, fixing coordinate `i` to `b`
whenever `c i = some b` and retaining `z i` whenever `c i = none`. -/
def gate (c : Subcube ι) (z : ι → Bool) : ι → Bool :=
  fun i ↦ (c i).getD (z i)

/-- Definitional expansion of `Subcube.gate`. -/
lemma gate_def (c : Subcube ι) (z : ι → Bool) : c.gate z = fun i ↦ (c i).getD (z i) := rfl

/-- Coordinatewise evaluation of `Subcube.gate`. -/
@[simp, grind =] theorem gate_apply (c : Subcube ι) (z : ι → Bool) (i : ι) :
    c.gate z i = (c i).getD (z i) := rfl

/-- For every subcube `c` and vertex `z`, the gate `c.gate z` belongs to `c.verts`. -/
theorem gate_mem_verts (c : Subcube ι) (z : ι → Bool) : c.gate z ∈ c.verts := by
  intro i b hci
  simp [hci]

/-- The gate projection `c.gate z` fixes every vertex `z` already belonging to `c.verts`. -/
@[simp] theorem gate_eq_self_of_mem_verts {c : Subcube ι} {z : ι → Bool} (hz : z ∈ c.verts) :
    c.gate z = z := by
  ext i
  cases hci : c i with
  | none => simp [hci]
  | some b => simp [hci, hz i b hci]

/-- Every subcube gate `c.gate z` equals the Boolean median of `c.lowerVertex`, `c.upperVertex`,
and `z`. -/
theorem gate_eq_median_lower_upper (c : Subcube ι) (z : ι → Bool) :
    c.gate z = median c.lowerVertex c.upperVertex z := by
  ext i
  cases hci : c i with
  | none => simp [hci]
  | some b => simp [hci]

end MedianAndGates

section HammingGates
variable {ι : Type*} [Fintype ι]

/-- The Hamming metric interval `I_H(u, v)` between `u, v : ι → Bool`, consisting of all `w` lying
on a shortest Hamming path `hammingDist u v = hammingDist u w + hammingDist w v`. -/
def hammingInterval (u v : ι → Bool) : Set (ι → Bool) :=
  {w | hammingDist u v = hammingDist u w + hammingDist w v}

/-- Definitional expansion of `Subcube.hammingInterval`. -/
lemma hammingInterval_def (u v : ι → Bool) :
    hammingInterval u v = {w | hammingDist u v = hammingDist u w + hammingDist w v} := rfl

/-- Membership characterization for `Subcube.hammingInterval`. -/
@[simp, grind =] theorem mem_hammingInterval_iff {u v w : ι → Bool} :
    w ∈ hammingInterval u v ↔ hammingDist u v = hammingDist u w + hammingDist w v := Iff.rfl

private lemma mem_hammingInterval_iff_forall_coord {u v w : ι → Bool} :
    w ∈ hammingInterval u v ↔ ∀ i : ι, u i = v i → w i = u i := by
  classical
  let A : Finset ι := Finset.univ.filter fun i ↦ u i ≠ w i
  let B : Finset ι := Finset.univ.filter fun i ↦ w i ≠ v i
  let C : Finset ι := Finset.univ.filter fun i ↦ u i ≠ v i
  have hdist_uv : hammingDist u v = C.card := rfl
  have hdist_uw : hammingDist u w = A.card := rfl
  have hdist_wv : hammingDist w v = B.card := rfl
  have hsub : C ⊆ A ∪ B := by
    intro i hi
    simp only [C, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra hnot
    push Not at hnot
    exact hi (hnot.1.trans hnot.2)
  rw [mem_hammingInterval_iff, hdist_uv, hdist_uw, hdist_wv]
  constructor
  · intro hcard i huv
    by_contra hwu
    have hiA : i ∈ A := by simp [A, Ne.symm hwu]
    have hiB : i ∈ B := by simp [B, huv ▸ hwu]
    have hdisj : Disjoint A B := by
      have hle : C.card ≤ (A ∪ B).card := Finset.card_le_card hsub
      have hunion : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
        Finset.card_union_add_card_inter A B
      have hinter_zero : (A ∩ B).card = 0 := by omega
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter_zero)
    exact Finset.disjoint_left.mp hdisj hiA hiB
  · intro hcoord
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun i hiA hiB ↦ ?_
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
      by_cases huv : u i = v i
      · exact hiA (hcoord i huv).symm
      · cases hu : u i <;> cases hv : v i <;> cases hw : w i <;> simp_all
    have heq : C = A ∪ B := by
      refine Finset.Subset.antisymm hsub fun i hi ↦ ?_
      simp only [C, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro huv
      rcases hi with hiA | hiB
      · exact hiA (hcoord i huv).symm
      · exact hiB ((hcoord i huv).trans huv)
    rw [heq, Finset.card_union_of_disjoint hdisj]

/-- Gate identity for Hamming distance: for every `z : ι → Bool` and every vertex `y ∈ c.verts`,
`hammingDist z y = hammingDist z (c.gate z) + hammingDist (c.gate z) y`. -/
theorem hammingDist_eq_add_gate (c : Subcube ι) (z : ι → Bool) {y : ι → Bool} (hy : y ∈ c.verts) :
    hammingDist z y = hammingDist z (c.gate z) + hammingDist (c.gate z) y := by
  refine mem_hammingInterval_iff.mp (mem_hammingInterval_iff_forall_coord.mpr fun i hzy ↦ ?_)
  cases hci : c i with
  | none => simp [hci]
  | some b =>
    rw [gate_apply, hci, Option.getD_some, hzy, hy i b hci]

/-- Uniqueness of the subcube gate: `g = c.gate z` iff `g ∈ c.verts` and `g` satisfies the Hamming
gate identity against all `y ∈ c.verts`. -/
theorem eq_gate_iff_forall_verts (c : Subcube ι) (z g : ι → Bool) :
    (g ∈ c.verts ∧ ∀ y ∈ c.verts, hammingDist z y = hammingDist z g + hammingDist g y) ↔
      g = c.gate z := by
  constructor
  · rintro ⟨hg, hgate⟩
    have h1 : hammingDist z g = hammingDist z (c.gate z) + hammingDist (c.gate z) g :=
      hammingDist_eq_add_gate c z hg
    have h2 : hammingDist z (c.gate z) = hammingDist z g + hammingDist g (c.gate z) :=
      hgate (c.gate z) (c.gate_mem_verts z)
    rw [hammingDist_comm (c.gate z) g] at h1
    have hzero : hammingDist g (c.gate z) = 0 := by omega
    exact hammingDist_eq_zero.mp hzero
  · rintro rfl
    exact ⟨c.gate_mem_verts z, fun _ hy ↦ hammingDist_eq_add_gate c z hy⟩

/-- Metric interval characterization of the Boolean median: `w` belongs to all three pairwise
Hamming intervals `I_H(x, y)`, `I_H(y, z)`, `I_H(z, x)` iff `w = Subcube.median x y z`. -/
theorem mem_hammingInterval_inter_iff_eq_median (x y z w : ι → Bool) :
    (w ∈ hammingInterval x y ∧ w ∈ hammingInterval y z ∧ w ∈ hammingInterval z x) ↔
      w = median x y z := by
  simp only [mem_hammingInterval_iff_forall_coord, funext_iff, median_apply]
  refine ⟨fun ⟨hxy, hyz, hzx⟩ i ↦ ?_, fun hw ↦ ⟨?_, ?_, ?_⟩⟩
  · have h1 := hxy i
    have h2 := hyz i
    have h3 := hzx i
    cases hxi : x i <;> cases hyi : y i <;> cases hzi : z i <;> cases hwi : w i <;>
      simp_all
  · intro i hxy
    rw [hw i, hxy, Bool.median3_self_left]
  · intro i hyz
    rw [hw i, hyz, Bool.median3_self_right]
  · intro i hzx
    rw [hw i, hzx, Bool.median3_self_mid]

end HammingGates

end Subcube
