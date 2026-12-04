module

public import PaperLib.Algebra.Group.StronglyGradedMonoid.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Locally Summable Functions, Graded Convolution, and the Renewal Equation

This module develops locally summable functions (`IsLocallySummable`), graded convolution
(`gradedConv`), the unit delta function (`deltaOne`), and the discrete renewal equation
$f = \delta_1 + f * g$ (`IsRenewalSolution`, `renewalSolution`) on a strongly graded monoid
(`StronglyGradedMonoid`) with coefficients in a normed (and for existence/uniqueness, complete
normed) ring.

## Main declarations

- `PaperLib.StronglyGradedMonoid.IsLocallySummable`,
  `PaperLib.StronglyGradedMonoid.isLocallySummable_def`,
  `PaperLib.StronglyGradedMonoid.isLocallySummable_iff`: local absolute summability on every
  bounded-length sublevel `{w : M // length w ≤ n}`.
- `PaperLib.StronglyGradedMonoid.finite_sublevel_of_finite_gradeOne`,
  `PaperLib.StronglyGradedMonoid.isLocallySummable_of_finite_gradeOne`: finiteness of
  bounded-length sublevels and automatic local summability when `grade M 1` is finite.
- `PaperLib.StronglyGradedMonoid.deltaOne`, `PaperLib.StronglyGradedMonoid.deltaOne_def`,
  `PaperLib.StronglyGradedMonoid.deltaOne_one`,
  `PaperLib.StronglyGradedMonoid.deltaOne_of_ne_one`,
  `PaperLib.StronglyGradedMonoid.isLocallySummable_deltaOne`: unit delta function at `1 : M`.
- `PaperLib.StronglyGradedMonoid.gradedConv`, `PaperLib.StronglyGradedMonoid.gradedConv_def`,
  `PaperLib.StronglyGradedMonoid.gradedConv_apply`: graded convolution
  `(f * g)(w) = ∑' p : decompositions w, f p.1.1 * g p.1.2`.
- `PaperLib.StronglyGradedMonoid.properDecompositions`,
  `PaperLib.StronglyGradedMonoid.properDecompositions_def`,
  `PaperLib.StronglyGradedMonoid.mem_properDecompositions_iff`: proper decompositions
  `{(u, v) ∈ decompositions w | v ≠ w}`.
- `PaperLib.StronglyGradedMonoid.IsLocallySummable.summable_gradedConv_terms`,
  `PaperLib.StronglyGradedMonoid.IsLocallySummable.gradedConv`,
  `PaperLib.StronglyGradedMonoid.gradedConv_add_left`,
  `PaperLib.StronglyGradedMonoid.gradedConv_add_right`,
  `PaperLib.StronglyGradedMonoid.gradedConv_mul_const_left`,
  `PaperLib.StronglyGradedMonoid.gradedConv_mul_const_right`,
  `PaperLib.StronglyGradedMonoid.gradedConv_deltaOne_left`,
  `PaperLib.StronglyGradedMonoid.gradedConv_deltaOne_right`: summability, closure, bilinearity,
  and unit laws for graded convolution.
- `PaperLib.StronglyGradedMonoid.IsRenewalSolution`,
  `PaperLib.StronglyGradedMonoid.isRenewalSolution_def`,
  `PaperLib.StronglyGradedMonoid.isRenewalSolution_iff`,
  `PaperLib.StronglyGradedMonoid.existsUnique_isRenewalSolution`,
  `PaperLib.StronglyGradedMonoid.renewalSolution`,
  `PaperLib.StronglyGradedMonoid.isRenewalSolution_renewalSolution`,
  `PaperLib.StronglyGradedMonoid.renewalSolution_unique`,
  `PaperLib.StronglyGradedMonoid.renewalSolution_one`,
  `PaperLib.StronglyGradedMonoid.renewalSolution_of_length_one`,
  `PaperLib.StronglyGradedMonoid.renewalSolution_eq_sub`: existence, uniqueness, and recursive
  characterization of the renewal equation solution.

## References

* [W. Feller, *An Introduction to Probability Theory and Its Applications, Vol. 1*][feller_1968]
  (1968), Wiley.
* [C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*][nastasescu_2004] (2004),
  Springer, doi:10.1007/b94904.
* [J. Agler and J. E. McCarthy, *Pick Interpolation and Hilbert Function
  Spaces*][agler_mccarthy_2002] (2002), Graduate Studies in Mathematics 44, AMS,
  doi:10.1090/gsm/044.
-/

public section

namespace PaperLib.StronglyGradedMonoid

/-! ### Local Summability -/

section LocallySummable

variable {M 𝕜 : Type*} [Monoid M] [StronglyGradedMonoid M] [NormedAddCommGroup 𝕜]

/-- A function `f : M → 𝕜` on a strongly graded monoid is **locally summable** if its norm is
summable on every bounded-length sublevel `{w : M // length w ≤ n}`. -/
@[expose]
def IsLocallySummable (f : M → 𝕜) : Prop :=
  ∀ n : ℕ, Summable (fun x : {w : M // length w ≤ n} ↦ ‖f x.1‖)

/-- Definitional unfolding of `PaperLib.StronglyGradedMonoid.IsLocallySummable`. -/
theorem isLocallySummable_def (f : M → 𝕜) :
    IsLocallySummable f = (∀ n : ℕ, Summable (fun x : {w : M // length w ≤ n} ↦ ‖f x.1‖)) := by rfl

/-- Characterization of `PaperLib.StronglyGradedMonoid.IsLocallySummable`. -/
@[grind =]
theorem isLocallySummable_iff (f : M → 𝕜) :
    IsLocallySummable f ↔ ∀ n : ℕ, Summable (fun x : {w : M // length w ≤ n} ↦ ‖f x.1‖) := Iff.rfl

/-- Restriction of a locally summable function to any subset `S` of elements of bounded length has
summable norm. -/
theorem IsLocallySummable.summable_norm_subtype {f : M → 𝕜} (hf : IsLocallySummable f)
    {S : Set M} {n : ℕ} (hS : ∀ w ∈ S, length w ≤ n) :
    Summable (fun x : S ↦ ‖f x.1‖) := by
  let ι : S → {w : M // length w ≤ n} := fun x ↦ ⟨x.1, hS x.1 x.2⟩
  have hι : Function.Injective ι := fun x y hxy ↦
    Subtype.ext (congrArg (fun z : {w : M // length w ≤ n} ↦ z.1) hxy)
  exact (hf n).comp_injective hι

/-- Restriction of a locally summable function to a single homogeneous component `grade M n` has
summable norm. -/
theorem IsLocallySummable.summable_norm_grade {f : M → 𝕜} (hf : IsLocallySummable f) (n : ℕ) :
    Summable (fun x : grade M n ↦ ‖f x.1‖) :=
  hf.summable_norm_subtype fun _ hw ↦ le_of_eq hw

/-- Restriction of a locally summable function to `immediatePreds w` has summable norm. -/
theorem IsLocallySummable.summable_norm_immediatePreds {f : M → 𝕜} (hf : IsLocallySummable f)
    (w : M) : Summable (fun v : immediatePreds w ↦ ‖f v.1‖) :=
  hf.summable_norm_subtype fun _ hv ↦ le_of_lt (length_lt_of_mem_immediatePreds hv)

/-- Over a complete normed group, a locally summable function is summable on any subset of bounded
length. -/
theorem IsLocallySummable.summable_subtype [CompleteSpace 𝕜] {f : M → 𝕜}
    (hf : IsLocallySummable f) {S : Set M} {n : ℕ} (hS : ∀ w ∈ S, length w ≤ n) :
    Summable (fun x : S ↦ f x.1) :=
  (hf.summable_norm_subtype hS).of_norm

/-- Over a complete normed group, a locally summable function is summable on `immediatePreds w`. -/
theorem IsLocallySummable.summable_immediatePreds [CompleteSpace 𝕜] {f : M → 𝕜}
    (hf : IsLocallySummable f) (w : M) : Summable (fun v : immediatePreds w ↦ f v.1) :=
  (hf.summable_norm_immediatePreds w).of_norm

/-- The zero function is locally summable. -/
theorem isLocallySummable_zero : IsLocallySummable (0 : M → 𝕜) := fun _ ↦ by
  simp

/-- Sum of two locally summable functions is locally summable. -/
theorem IsLocallySummable.add {f g : M → 𝕜} (hf : IsLocallySummable f)
    (hg : IsLocallySummable g) : IsLocallySummable (fun w ↦ f w + g w) := by
  intro n
  exact ((hf n).add (hg n)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun x ↦ norm_add_le (f x.1) (g x.1))

/-- Negation of a locally summable function is locally summable. -/
theorem IsLocallySummable.neg {f : M → 𝕜} (hf : IsLocallySummable f) :
    IsLocallySummable (fun w ↦ -f w) := by
  intro n
  simpa using hf n

/-- Difference of two locally summable functions is locally summable. -/
theorem IsLocallySummable.sub {f g : M → 𝕜} (hf : IsLocallySummable f)
    (hg : IsLocallySummable g) : IsLocallySummable (fun w ↦ f w - g w) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- If `f` is locally summable in norm on every exact grade `grade M k` (`k ≤ n`), then `f` is
locally summable on `{w : M // length w ≤ n}`. -/
theorem summable_sublevel_of_forall_grade {f : M → 𝕜} {n : ℕ}
    (h : ∀ k ≤ n, Summable (fun x : grade M k ↦ ‖f x.1‖)) :
    Summable (fun x : {w : M // length w ≤ n} ↦ ‖f x.1‖) := by
  let e : (Σ k : Fin (n + 1), grade M k.1) ≃ {w : M // length w ≤ n} :=
    { toFun := fun p ↦ ⟨p.2.1, by have := p.2.2; rw [mem_grade_iff] at this; omega⟩
      invFun := fun x ↦ ⟨⟨length x.1, Nat.lt_succ_of_le x.2⟩, ⟨x.1, rfl⟩⟩
      left_inv := fun ⟨⟨k, hk⟩, ⟨w, hw⟩⟩ ↦ by
        rw [mem_grade_iff] at hw
        subst hw
        rfl
      right_inv := fun ⟨w, hw⟩ ↦ rfl }
  rw [← e.summable_iff]
  change Summable (fun p : Σ k : Fin (n + 1), grade M k.1 ↦ ‖f p.2.1‖)
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  exact ⟨fun k ↦ h k.1 (Nat.lt_succ_iff.mp k.2), Summable.of_finite⟩

/-- Local summability is equivalent to norm-summability on every single grade `grade M n`. -/
theorem isLocallySummable_iff_forall_grade (f : M → 𝕜) :
    IsLocallySummable f ↔ ∀ n : ℕ, Summable (fun x : grade M n ↦ ‖f x.1‖) := by
  refine ⟨fun hf n ↦ hf.summable_norm_grade n, fun h n ↦ ?_⟩
  exact summable_sublevel_of_forall_grade fun k _ ↦ h k

/-- If `grade M 1` is finite and `M` has trivial length kernel, then every grade `grade M n` is
finite. -/
theorem finite_grade_of_finite_gradeOne [HasTrivialLengthKernel M] [Finite (grade M 1)] (n : ℕ) :
    (grade M n).Finite := by
  let φ : (Fin n → grade M 1) → M := fun v ↦ (List.ofFn (fun i ↦ (v i).1)).prod
  have hsub : grade M n ⊆ Set.range φ := by
    intro w hw
    rw [mem_grade_iff] at hw
    obtain ⟨l, hlen, hl1, rfl⟩ := exists_list_prod_of_length hw
    let v : Fin n → grade M 1 := fun i ↦
      ⟨l[i.1]'(by omega), hl1 _ (List.getElem_mem _)⟩
    refine ⟨v, ?_⟩
    change (List.ofFn (fun i : Fin n ↦ l[i.1]'(by omega))).prod = l.prod
    congr 1
    exact List.ext_getElem (by simp [hlen]) (fun i h1 h2 ↦ by simp)
  exact (Set.finite_range φ).subset hsub

/-- If `grade M 1` is finite and `M` has trivial length kernel, then every bounded-length sublevel
`{w : M // length w ≤ n}` is finite. -/
theorem finite_sublevel_of_finite_gradeOne [HasTrivialLengthKernel M] [Finite (grade M 1)]
    (n : ℕ) : Finite {w : M // length w ≤ n} := by
  have hset : ({w : M | length w ≤ n} : Set M).Finite := by
    have hsub : {w : M | length w ≤ n} ⊆ ⋃ k ∈ Finset.range (n + 1), grade M k := by
      intro w hw
      simp only [Set.mem_iUnion, Finset.mem_range, mem_grade_iff]
      exact ⟨length w, Nat.lt_succ_of_le hw, rfl⟩
    exact ((Finset.finite_toSet _).biUnion fun k _ ↦ finite_grade_of_finite_gradeOne k).subset hsub
  exact hset.to_subtype

/-- If `grade M 1` is finite and `M` has trivial length kernel, every function `f : M → 𝕜` is
locally summable. -/
theorem isLocallySummable_of_finite_gradeOne [HasTrivialLengthKernel M] [Finite (grade M 1)]
    (f : M → 𝕜) : IsLocallySummable f := fun n ↦ by
  have : Finite {w : M // length w ≤ n} := finite_sublevel_of_finite_gradeOne n
  exact Summable.of_finite

/-- The finite multi-index monoid `Multiplicative (Fin d → ℕ)` has finite grade `1`. -/
instance instFiniteGradeOneMultiplicativeFin (d : ℕ) :
    Finite (grade (Multiplicative (Fin d → ℕ)) 1) := by
  have hsub : grade (Multiplicative (Fin d → ℕ)) 1 ⊆ Set.range (stdBasisFin (d := d)) := by
    intro α hα
    rw [mem_grade_iff, length_multiplicative_fin_eq_one_iff] at hα
    obtain ⟨i, rfl⟩ := hα
    exact ⟨i, rfl⟩
  exact ((Set.finite_range _).subset hsub).to_subtype

/-- When the alphabet `A` is finite, `FreeMonoid A` has finite grade `1`. -/
instance instFiniteGradeOneFreeMonoid {A : Type*} [Finite A] :
    Finite (grade (FreeMonoid A) 1) := by
  have hsub : grade (FreeMonoid A) 1 ⊆ Set.range (FreeMonoid.of (α := A)) := by
    intro w hw
    rw [mem_grade_iff, length_freeMonoid_eq_one_iff] at hw
    obtain ⟨a, rfl⟩ := hw
    exact ⟨a, rfl⟩
  exact ((Set.finite_range _).subset hsub).to_subtype

/-- Every function on `Multiplicative (Fin d → ℕ)` is locally summable. -/
theorem isLocallySummable_multiplicative_fin {d : ℕ} (f : Multiplicative (Fin d → ℕ) → 𝕜) :
    IsLocallySummable f :=
  isLocallySummable_of_finite_gradeOne f

/-- Every function on `FreeMonoid A` with finite alphabet `A` is locally summable. -/
theorem isLocallySummable_freeMonoid_of_finite {A : Type*} [Finite A] (f : FreeMonoid A → 𝕜) :
    IsLocallySummable f :=
  isLocallySummable_of_finite_gradeOne f

end LocallySummable

/-! ### Unit Delta Function and Graded Convolution -/

section DeltaAndConv

/-- The unit delta function `deltaOne M 𝕜 : M → 𝕜`, equal to `1` at `1 : M` and `0` elsewhere. -/
noncomputable def deltaOne (M : Type*) [One M] (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : M → 𝕜 :=
  fun x ↦ @ite _ (x = 1) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `StronglyGradedMonoid.deltaOne`. -/
theorem deltaOne_def (M : Type*) [One M] (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    deltaOne M 𝕜 = fun x ↦ @ite _ (x = 1) (Classical.propDecidable _) 1 0 := by rfl

/-- Evaluation of `deltaOne` at `1`. -/
@[simp, grind =]
theorem deltaOne_one (M : Type*) [One M] (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    deltaOne M 𝕜 1 = 1 := by
  simp [deltaOne]

/-- Evaluation of `deltaOne` away from `1`. -/
@[simp, grind =]
theorem deltaOne_of_ne_one {M : Type*} [One M] (𝕜 : Type*) [Zero 𝕜] [One 𝕜]
    {x : M} (hx : x ≠ 1) : deltaOne M 𝕜 x = 0 := by
  simp [deltaOne, hx]

/-- `deltaOne M 𝕜` is locally summable on every strongly graded monoid. -/
theorem isLocallySummable_deltaOne (M : Type*) [Monoid M] [StronglyGradedMonoid M]
    (𝕜 : Type*) [NormedRing 𝕜] : IsLocallySummable (deltaOne M 𝕜) := by
  intro n
  refine summable_of_ne_finset_zero (s := {⟨1, by simp⟩}) fun x hx ↦ ?_
  have hne : x.1 ≠ 1 := by
    intro h1
    apply hx
    rw [Finset.mem_singleton]
    exact Subtype.ext h1
  simp [deltaOne_of_ne_one 𝕜 hne]

/-- The graded convolution of two functions `f, g : M → 𝕜`, defined pointwise by
`(f * g)(w) = ∑' p : decompositions w, f p.1.1 * g p.1.2`. -/
noncomputable def gradedConv {M 𝕜 : Type*} [Monoid M] [AddCommMonoid 𝕜] [Mul 𝕜]
    [TopologicalSpace 𝕜] (f g : M → 𝕜) (w : M) : 𝕜 :=
  ∑' p : decompositions w, f p.1.1 * g p.1.2

/-- Definitional unfolding of `StronglyGradedMonoid.gradedConv`. -/
theorem gradedConv_def {M 𝕜 : Type*} [Monoid M] [AddCommMonoid 𝕜] [Mul 𝕜]
    [TopologicalSpace 𝕜] (f g : M → 𝕜) :
    gradedConv f g = fun w ↦ ∑' p : decompositions w, f p.1.1 * g p.1.2 := by rfl

/-- Pointwise evaluation of `StronglyGradedMonoid.gradedConv`. -/
@[simp, grind =]
theorem gradedConv_apply {M 𝕜 : Type*} [Monoid M] [AddCommMonoid 𝕜] [Mul 𝕜]
    [TopologicalSpace 𝕜] (f g : M → 𝕜) (w : M) :
    gradedConv f g w = ∑' p : decompositions w, f p.1.1 * g p.1.2 := by rfl

/-- The set of proper decompositions `{(u, v) : M × M | u * v = w ∧ v ≠ w}` of `w : M`. -/
@[expose]
def properDecompositions {M : Type*} [Monoid M] (w : M) : Set (M × M) :=
  {p : M × M | p.1 * p.2 = w ∧ p.2 ≠ w}

/-- Definitional unfolding of `StronglyGradedMonoid.properDecompositions`. -/
theorem properDecompositions_def {M : Type*} [Monoid M] (w : M) :
    properDecompositions w = {p : M × M | p.1 * p.2 = w ∧ p.2 ≠ w} := by rfl

/-- Membership in `StronglyGradedMonoid.properDecompositions`. -/
@[simp, grind =]
theorem mem_properDecompositions_iff {M : Type*} [Monoid M] {w : M} {p : M × M} :
    p ∈ properDecompositions w ↔ p.1 * p.2 = w ∧ p.2 ≠ w := Iff.rfl

section UnitLaws

variable {M 𝕜 : Type*} [Monoid M] [NormedRing 𝕜]

/-- `deltaOne M 𝕜` is a left unit for graded convolution. -/
theorem gradedConv_deltaOne_left (f : M → 𝕜) (w : M) :
    gradedConv (deltaOne M 𝕜) f w = f w := by
  rw [gradedConv_apply, tsum_eq_single (⟨(1, w), one_pair_mem_decompositions w⟩ : decompositions w)]
  · simp
  · rintro ⟨⟨u, v⟩, huv⟩ hne
    have hu : u ≠ 1 := by
      intro h1
      subst h1
      apply hne
      apply Subtype.ext
      exact Prod.ext rfl (by simpa [mem_decompositions_iff] using huv)
    simp [deltaOne_of_ne_one 𝕜 hu]

/-- `deltaOne M 𝕜` is a right unit for graded convolution. -/
theorem gradedConv_deltaOne_right (f : M → 𝕜) (w : M) :
    gradedConv f (deltaOne M 𝕜) w = f w := by
  rw [gradedConv_apply, tsum_eq_single (⟨(w, 1), pair_one_mem_decompositions w⟩ : decompositions w)]
  · simp
  · rintro ⟨⟨u, v⟩, huv⟩ hne
    have hv : v ≠ 1 := by
      intro h1
      subst h1
      apply hne
      apply Subtype.ext
      exact Prod.ext (by simpa [mem_decompositions_iff] using huv) rfl
    simp [deltaOne_of_ne_one 𝕜 hv]

end UnitLaws

section NormedRingConv

variable {M 𝕜 : Type*} [Monoid M] [StronglyGradedMonoid M] [NormedRing 𝕜]

/-- For locally summable `f, g : M → 𝕜`, the product of norms `‖f u‖ * ‖g v‖` is summable over
`{u // length u ≤ n} × {v // length v ≤ m}`. -/
private theorem summable_norm_mul_sublevel {f g : M → 𝕜} (hf : IsLocallySummable f)
    (hg : IsLocallySummable g) (n m : ℕ) :
    Summable (fun p : {u : M // length u ≤ n} × {v : M // length v ≤ m} ↦
      ‖f p.1.1‖ * ‖g p.2.1‖) :=
  (hf n).mul_of_nonneg (hg m) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)

/-- For locally summable `f, g : M → 𝕜`, the norms of convolution summands over `decompositions w`
are summable. -/
theorem IsLocallySummable.summable_norm_gradedConv_terms {f g : M → 𝕜}
    (hf : IsLocallySummable f) (hg : IsLocallySummable g) (w : M) :
    Summable (fun p : decompositions w ↦ ‖f p.1.1 * g p.1.2‖) := by
  let ι : decompositions w → {u : M // length u ≤ length w} × {v : M // length v ≤ length w} :=
    fun p ↦
      (⟨p.1.1, by have h := congrArg length p.2; rw [length_mul] at h; omega⟩,
       ⟨p.1.2, by have h := congrArg length p.2; rw [length_mul] at h; omega⟩)
  have hι : Function.Injective ι := fun p q hpq ↦ by
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z ↦ z.1.1) hpq) (congrArg (fun z ↦ z.2.1) hpq)
  have hdom : Summable (fun p : decompositions w ↦ ‖f p.1.1‖ * ‖g p.1.2‖) :=
    (summable_norm_mul_sublevel hf hg (length w) (length w)).comp_injective hι
  exact hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_mul_le (f p.1.1) (g p.1.2))

/-- Over a complete normed ring, the convolution summands over `decompositions w` are summable. -/
theorem IsLocallySummable.summable_gradedConv_terms [CompleteSpace 𝕜] {f g : M → 𝕜}
    (hf : IsLocallySummable f) (hg : IsLocallySummable g) (w : M) :
    Summable (fun p : decompositions w ↦ f p.1.1 * g p.1.2) :=
  (hf.summable_norm_gradedConv_terms hg w).of_norm

/-- The convolution of two locally summable functions is locally summable. -/
theorem IsLocallySummable.gradedConv {f g : M → 𝕜}
    (hf : IsLocallySummable f) (hg : IsLocallySummable g) :
    IsLocallySummable (gradedConv f g) := by
  intro n
  have hprod : Summable (fun p : {u : M // length u ≤ n} × {v : M // length v ≤ n} ↦
      ‖f p.1.1‖ * ‖g p.2.1‖) := summable_norm_mul_sublevel hf hg n n
  let S : Set ({u : M // length u ≤ n} × {v : M // length v ≤ n}) :=
    {p | length (p.1.1 * p.2.1) ≤ n}
  have hS : Summable (fun p : S ↦ ‖f p.1.1.1‖ * ‖g p.1.2.1‖) :=
    hprod.comp_injective Subtype.val_injective
  let e : (Σ w : {w : M // length w ≤ n}, decompositions w.1) ≃ S :=
    { toFun := fun ⟨w, p⟩ ↦
        ⟨(⟨p.1.1, by have h := congrArg length p.2; rw [length_mul] at h; have := w.2; omega⟩,
          ⟨p.1.2, by have h := congrArg length p.2; rw [length_mul] at h; have := w.2; omega⟩),
         by change length (p.1.1 * p.1.2) ≤ n; rw [p.2]; exact w.2⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨⟨p.1.1 * p.2.1, hp⟩, ⟨(p.1.1, p.2.1), rfl⟩⟩
      left_inv := fun ⟨⟨w, hw⟩, ⟨⟨u, v⟩, huv⟩⟩ ↦ by
        simp only [mem_decompositions_iff] at huv
        subst huv
        rfl
      right_inv := fun ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hp⟩ ↦ rfl }
  have hsig : Summable (fun q : Σ w : {w : M // length w ≤ n}, decompositions w.1 ↦
      ‖f q.2.1.1‖ * ‖g q.2.1.2‖) :=
    (e.summable_iff).mpr hS
  have houter : Summable (fun w : {w : M // length w ≤ n} ↦
      ∑' p : decompositions w.1, ‖f p.1.1‖ * ‖g p.1.2‖) :=
    ((summable_sigma_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsig).2
  refine houter.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun w ↦ ?_
  have hinner : Summable (fun p : decompositions w.1 ↦ ‖f p.1.1‖ * ‖g p.1.2‖) :=
    ((summable_sigma_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsig).1 w
  rw [gradedConv_apply]
  exact tsum_of_norm_bounded hinner.hasSum fun p ↦ norm_mul_le (f p.1.1) (g p.1.2)

/-- Graded convolution is additive in the left argument. -/
theorem gradedConv_add_left [CompleteSpace 𝕜] {f₁ f₂ g : M → 𝕜}
    (hf₁ : IsLocallySummable f₁) (hf₂ : IsLocallySummable f₂) (hg : IsLocallySummable g) (w : M) :
    gradedConv (fun x ↦ f₁ x + f₂ x) g w = gradedConv f₁ g w + gradedConv f₂ g w := by
  simp only [gradedConv_apply, add_mul]
  exact (hf₁.summable_gradedConv_terms hg w).tsum_add (hf₂.summable_gradedConv_terms hg w)

/-- Graded convolution is additive in the right argument. -/
theorem gradedConv_add_right [CompleteSpace 𝕜] {f g₁ g₂ : M → 𝕜}
    (hf : IsLocallySummable f) (hg₁ : IsLocallySummable g₁) (hg₂ : IsLocallySummable g₂) (w : M) :
    gradedConv f (fun x ↦ g₁ x + g₂ x) w = gradedConv f g₁ w + gradedConv f g₂ w := by
  simp only [gradedConv_apply, mul_add]
  exact (hf.summable_gradedConv_terms hg₁ w).tsum_add (hf.summable_gradedConv_terms hg₂ w)

/-- Graded convolution is left-homogeneous with respect to left multiplication by a scalar. -/
theorem gradedConv_mul_const_left [CompleteSpace 𝕜] {f g : M → 𝕜}
    (hf : IsLocallySummable f) (hg : IsLocallySummable g) (c : 𝕜) (w : M) :
    gradedConv (fun x ↦ c * f x) g w = c * gradedConv f g w := by
  simp only [gradedConv_apply, mul_assoc]
  exact (hf.summable_gradedConv_terms hg w).tsum_mul_left c

/-- Graded convolution is right-homogeneous with respect to right multiplication by a scalar. -/
theorem gradedConv_mul_const_right [CompleteSpace 𝕜] {f g : M → 𝕜}
    (hf : IsLocallySummable f) (hg : IsLocallySummable g) (c : 𝕜) (w : M) :
    gradedConv f (fun x ↦ g x * c) w = gradedConv f g w * c := by
  simp only [gradedConv_apply, ← mul_assoc]
  exact (hf.summable_gradedConv_terms hg w).tsum_mul_right c

/-- Evaluation of graded convolution at `1` under trivial length kernel. -/
theorem gradedConv_one [HasTrivialLengthKernel M] (f g : M → 𝕜) :
    gradedConv f g 1 = f 1 * g 1 := by
  rw [gradedConv_apply]
  let p0 : decompositions (1 : M) := ⟨(1, 1), one_pair_mem_decompositions 1⟩
  have hsing : ∀ p : decompositions (1 : M), p ≠ p0 → f p.1.1 * g p.1.2 = 0 := by
    rintro ⟨⟨u, v⟩, huv⟩ hne
    exfalso
    apply hne
    apply Subtype.ext
    have h1 := eq_one_of_mul_eq_one huv
    exact Prod.ext h1.1 h1.2
  exact tsum_eq_single p0 hsing

/-- Splitting `gradedConv f g w` into the `v = w` term `f 1 * g w` and the proper decompositions
`properDecompositions w`. -/
theorem gradedConv_eq_add_proper [HasTrivialLengthKernel M] [CompleteSpace 𝕜] {f g : M → 𝕜}
    (hf : IsLocallySummable f) (hg : IsLocallySummable g) (w : M) :
    gradedConv f g w =
      f 1 * g w + ∑' p : properDecompositions w, f p.1.1 * g p.1.2 := by
  classical
  let e : Unit ⊕ properDecompositions w ≃ decompositions w :=
    { toFun := fun o ↦ match o with
        | Sum.inl () => ⟨(1, w), one_pair_mem_decompositions w⟩
        | Sum.inr p => ⟨p.1, p.2.1⟩
      invFun := fun p ↦
        if h : p.1.2 = w then Sum.inl () else Sum.inr ⟨p.1, ⟨p.2, h⟩⟩
      left_inv := fun o ↦ by
        cases o with
        | inl u => cases u; simp
        | inr p => simp [p.2.2]
      right_inv := fun p ↦ by
        by_cases h : p.1.2 = w
        · simp only [h, ↓reduceDIte]
          apply Subtype.ext
          have hu : p.1.1 = 1 := by
            have hp : p.1.1 * p.1.2 = w := p.2
            rw [h] at hp
            exact eq_one_of_mul_self_right hp
          exact Prod.ext hu.symm h.symm
        · simp [h] }
  rw [gradedConv_apply, ← e.tsum_eq]
  have hsum : Summable (fun o : Unit ⊕ properDecompositions w ↦
      f (e o).1.1 * g (e o).1.2) :=
    (e.summable_iff).mpr (hf.summable_gradedConv_terms hg w)
  have h1 : Summable (fun u : Unit ↦ f (e (Sum.inl u)).1.1 * g (e (Sum.inl u)).1.2) :=
    hsum.comp_injective Sum.inl_injective
  have h2 : Summable (fun p : properDecompositions w ↦
      f (e (Sum.inr p)).1.1 * g (e (Sum.inr p)).1.2) :=
    hsum.comp_injective Sum.inr_injective
  rw [Summable.tsum_sum h1 h2]
  simp [e]

end NormedRingConv

end DeltaAndConv

/-! ### The Discrete Renewal Equation -/

section RenewalEquation

variable {M 𝕜 : Type*} [Monoid M] [StronglyGradedMonoid M] [NormedRing 𝕜]

/-- A function `g : M → 𝕜` solves the **renewal equation** for `f : M → 𝕜` if `g` is locally
summable and `f w = deltaOne M 𝕜 w + gradedConv f g w` for all `w : M`. -/
@[expose]
def IsRenewalSolution (f g : M → 𝕜) : Prop :=
  IsLocallySummable g ∧ ∀ w : M, f w = deltaOne M 𝕜 w + gradedConv f g w

/-- Definitional unfolding of `StronglyGradedMonoid.IsRenewalSolution`. -/
theorem isRenewalSolution_def (f g : M → 𝕜) :
    IsRenewalSolution f g =
      (IsLocallySummable g ∧ ∀ w : M, f w = deltaOne M 𝕜 w + gradedConv f g w) := by rfl

/-- Characterization of `PaperLib.StronglyGradedMonoid.IsRenewalSolution`. -/
@[grind =]
theorem isRenewalSolution_iff (f g : M → 𝕜) :
    IsRenewalSolution f g ↔
      IsLocallySummable g ∧ ∀ w : M, f w = deltaOne M 𝕜 w + gradedConv f g w := Iff.rfl

/-- Every solution of the renewal equation for `f` with `f 1 = 1` satisfies `g 1 = 0`. -/
theorem IsRenewalSolution.apply_one [HasTrivialLengthKernel M] {f g : M → 𝕜}
    (hg : IsRenewalSolution f g) (hf1 : f 1 = 1) : g 1 = 0 := by
  have h1 := hg.2 1
  rw [deltaOne_one, gradedConv_one, hf1, one_mul] at h1
  have : (1 : 𝕜) + g 1 = 1 + 0 := by rw [add_zero]; exact h1.symm
  exact add_left_cancel this

/-- Truncated renewal sequence up to length `n`, defined inductively by the renewal recurrence. -/
noncomputable def renewalTrunc (f : M → 𝕜) : ℕ → M → 𝕜
  | 0 => fun _ ↦ 0
  | n + 1 => fun w ↦
      @ite _ (length w ≤ n) (Classical.propDecidable _) (renewalTrunc f n w)
        (@ite _ (length w = n + 1) (Classical.propDecidable _)
          (f w - ∑' p : properDecompositions w, f p.1.1 * renewalTrunc f n p.1.2)
          0)

/-- The canonical solution of the discrete renewal equation `f = deltaOne M 𝕜 + gradedConv f g`,
defined inductively via `renewalTrunc f (length w) w`. When `f` is locally summable with
`f 1 = 1` over a complete normed ring and `M` has trivial length kernel, `renewalSolution f` is
the unique locally summable renewal solution. -/
noncomputable def renewalSolution (f : M → 𝕜) : M → 𝕜 :=
  fun w ↦ renewalTrunc f (length w) w

/-- Definitional unfolding of `StronglyGradedMonoid.renewalSolution`. -/
theorem renewalSolution_def (f : M → 𝕜) (w : M) :
    renewalSolution f w = renewalTrunc f (length w) w := by rfl

/-- `renewalSolution f 1 = 0`. -/
@[simp]
theorem renewalSolution_one (f : M → 𝕜) : renewalSolution f 1 = 0 := by
  rw [renewalSolution_def, length_one]
  rfl

private theorem renewalTrunc_eq_of_le (f : M → 𝕜) {n m : ℕ} (hnm : n ≤ m) {w : M}
    (hw : length w ≤ n) : renewalTrunc f m w = renewalTrunc f n w := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ m ih =>
    by_cases h : n ≤ m
    · rw [renewalTrunc]
      dsimp only
      rw [ite_eq_left (hw.trans h)]
      exact ih h
    · have hmn : m + 1 = n := by omega
      subst hmn; rfl

private theorem renewalTrunc_of_gt (f : M → 𝕜) {n : ℕ} {w : M} (hw : n < length w) :
    renewalTrunc f n w = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [renewalTrunc]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem renewalTrunc_eq_sub_of_length_eq (f : M → 𝕜) (n : ℕ) {w : M}
    (hw : length w = n + 1) :
    renewalTrunc f (n + 1) w =
      f w - ∑' p : properDecompositions w, f p.1.1 * renewalTrunc f n p.1.2 := by
  rw [renewalTrunc]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hw]

section RenewalExistenceUniqueness

variable [HasTrivialLengthKernel M] [CompleteSpace 𝕜]

/-- Every solution of the renewal equation for a locally summable `f` with `f 1 = 1` satisfies the
inductive equation `g w = f w - ∑' p : properDecompositions w, f p.1.1 * g p.1.2` for `w ≠ 1`. -/
theorem IsRenewalSolution.apply_eq_sub {f g : M → 𝕜} (hf : IsLocallySummable f)
    (hf1 : f 1 = 1) (hg : IsRenewalSolution f g) {w : M} (hw : w ≠ 1) :
    g w = f w - ∑' p : properDecompositions w, f p.1.1 * g p.1.2 := by
  have heq := hg.2 w
  rw [deltaOne_of_ne_one 𝕜 hw, zero_add, gradedConv_eq_add_proper hf hg.1 w, hf1, one_mul] at heq
  exact eq_sub_of_add_eq heq.symm

/-- Uniqueness of locally summable solutions to the renewal equation. -/
theorem IsRenewalSolution.unique {f g₁ g₂ : M → 𝕜} (hf : IsLocallySummable f) (hf1 : f 1 = 1)
    (h₁ : IsRenewalSolution f g₁) (h₂ : IsRenewalSolution f g₂) : g₁ = g₂ := by
  suffices h : ∀ n : ℕ, ∀ w : M, length w = n → g₁ w = g₂ w by
    funext w
    exact h (length w) w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen
    by_cases hw : w = 1
    · subst hw
      rw [h₁.apply_one hf1, h₂.apply_one hf1]
    · rw [h₁.apply_eq_sub hf hf1 hw, h₂.apply_eq_sub hf hf1 hw]
      congr 1
      refine tsum_congr fun p ↦ ?_
      have hv_lt : length p.1.2 < n := by
        have hmul : length p.1.1 + length p.1.2 = n := by
          rw [← length_mul, p.2.1, hlen]
        have hu_pos : 0 < length p.1.1 := by
          refine (length_pos_iff p.1.1).mpr fun hu1 ↦ p.2.2 ?_
          have hp := p.2.1
          rwa [hu1, one_mul] at hp
        omega
      rw [ih (length p.1.2) hv_lt p.1.2 rfl]

omit [CompleteSpace 𝕜] in
private theorem isLocallySummable_renewalTrunc {f : M → 𝕜} (hf : IsLocallySummable f) (n : ℕ) :
    IsLocallySummable (renewalTrunc f n) := by
  induction n with
  | zero => exact isLocallySummable_zero
  | succ n ih =>
    rw [isLocallySummable_iff_forall_grade]
    intro k
    by_cases hkn : k ≤ n
    · have heq : (fun x : grade M k ↦ ‖renewalTrunc f (n + 1) x.1‖) =
          (fun x : grade M k ↦ ‖renewalTrunc f n x.1‖) := by
        funext x
        rw [renewalTrunc]
        dsimp only
        rw [ite_eq_left (by have := x.2; rw [mem_grade_iff] at this; omega)]
      rw [heq]
      exact ih.summable_norm_grade k
    · by_cases hk : k = n + 1
      · subst hk
        have hprod : Summable (fun p : {u : M // length u ≤ n + 1} × {v : M // length v ≤ n} ↦
            ‖f p.1.1‖ * ‖renewalTrunc f n p.2.1‖) :=
          summable_norm_mul_sublevel hf ih (n + 1) n
        let S : Set ({u : M // length u ≤ n + 1} × {v : M // length v ≤ n}) :=
          {p | length (p.1.1 * p.2.1) = n + 1}
        have hS : Summable (fun p : S ↦ ‖f p.1.1.1‖ * ‖renewalTrunc f n p.1.2.1‖) :=
          hprod.comp_injective Subtype.val_injective
        let e : (Σ w : grade M (n + 1), properDecompositions w.1) ≃ S :=
          { toFun := fun ⟨w, ⟨⟨u, v⟩, ⟨huv, hvne⟩⟩⟩ ↦
              ⟨(⟨u, by
                  have hw : length w.1 = n + 1 := w.2
                  have hmul : length u + length v = n + 1 := by
                    rw [← length_mul, huv, hw]
                  omega⟩,
                ⟨v, by
                  have hw : length w.1 = n + 1 := w.2
                  have hmul : length u + length v = n + 1 := by
                    rw [← length_mul, huv, hw]
                  have hu : 0 < length u := (length_pos_iff u).mpr fun hu1 ↦ hvne (by
                    rwa [hu1, one_mul] at huv)
                  omega⟩),
               by change length (u * v) = n + 1; rw [huv]; exact w.2⟩
            invFun := fun ⟨⟨⟨u, _⟩, ⟨v, hv⟩⟩, hlen⟩ ↦
              ⟨⟨u * v, hlen⟩, ⟨(u, v), ⟨rfl, fun hv_eq ↦ by
                have hlen' : length (u * v) = n + 1 := hlen
                have hv_eq' : v = u * v := hv_eq
                rw [← hv_eq'] at hlen'
                omega⟩⟩⟩
            left_inv := fun ⟨⟨w, hw⟩, ⟨⟨u, v⟩, ⟨huv, hvne⟩⟩⟩ ↦ by
              change u * v = w at huv
              subst huv
              rfl
            right_inv := fun ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hlen⟩ ↦ rfl }
        have hsig : Summable (fun q : Σ w : grade M (n + 1), properDecompositions w.1 ↦
            ‖f q.2.1.1‖ * ‖renewalTrunc f n q.2.1.2‖) :=
          (e.summable_iff).mpr hS
        have houter : Summable (fun w : grade M (n + 1) ↦
            ∑' p : properDecompositions w.1, ‖f p.1.1‖ * ‖renewalTrunc f n p.1.2‖) :=
          ((summable_sigma_of_nonneg
            (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsig).2
        have hbound : Summable (fun w : grade M (n + 1) ↦
            ‖f w.1‖ + ∑' p : properDecompositions w.1, ‖f p.1.1‖ * ‖renewalTrunc f n p.1.2‖) :=
          (hf.summable_norm_grade (n + 1)).add houter
        refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun w ↦ ?_
        rw [renewalTrunc_eq_sub_of_length_eq f n w.2]
        have hinner : Summable (fun p : properDecompositions w.1 ↦
            ‖f p.1.1‖ * ‖renewalTrunc f n p.1.2‖) :=
          ((summable_sigma_of_nonneg
            (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsig).1 w
        calc
          ‖f w.1 - ∑' p : properDecompositions w.1, f p.1.1 * renewalTrunc f n p.1.2‖
            ≤ ‖f w.1‖ + ‖∑' p : properDecompositions w.1, f p.1.1 * renewalTrunc f n p.1.2‖ :=
              norm_sub_le _ _
          _ ≤ ‖f w.1‖ + ∑' p : properDecompositions w.1, ‖f p.1.1‖ * ‖renewalTrunc f n p.1.2‖ := by
              gcongr
              exact tsum_of_norm_bounded hinner.hasSum fun p ↦ norm_mul_le _ _
      · have hgt : n + 1 < k := by omega
        have heq : (fun x : grade M k ↦ ‖renewalTrunc f (n + 1) x.1‖) = 0 := by
          funext x
          rw [renewalTrunc_of_gt f (by rw [x.2]; exact hgt), norm_zero]
          rfl
        rw [heq]
        exact summable_zero

/-- `renewalSolution f` solves the renewal equation whenever `f` is locally summable and
`f 1 = 1`. -/
theorem isRenewalSolution_renewalSolution {f : M → 𝕜} (hf : IsLocallySummable f) (hf1 : f 1 = 1) :
    IsRenewalSolution f (renewalSolution f) := by
  have hg_eq : ∀ n : ℕ, ∀ w : M, length w ≤ n → renewalSolution f w = renewalTrunc f n w :=
    fun n w hw ↦ (renewalTrunc_eq_of_le f hw le_rfl).symm
  have hsumm : IsLocallySummable (renewalSolution f) := by
    intro n
    have hfun : (fun x : {w : M // length w ≤ n} ↦ ‖renewalSolution f x.1‖) =
        (fun x : {w : M // length w ≤ n} ↦ ‖renewalTrunc f n x.1‖) := by
      funext x
      rw [hg_eq n x.1 x.2]
    rw [hfun]
    exact isLocallySummable_renewalTrunc hf n n
  refine ⟨hsumm, fun w ↦ ?_⟩
  by_cases hw : w = 1
  · subst hw
    rw [deltaOne_one, gradedConv_one, hf1, renewalSolution_one, mul_zero, add_zero]
  · have hpos : 0 < length w := (length_pos_iff w).mpr hw
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    have hgw : renewalSolution f w =
        f w - ∑' p : properDecompositions w, f p.1.1 * renewalSolution f p.1.2 := by
      rw [renewalSolution_def, hn, renewalTrunc_eq_sub_of_length_eq f n hn]
      congr 1
      refine tsum_congr fun p ↦ ?_
      have hv_le : length p.1.2 ≤ n := by
        have hmul : length p.1.1 + length p.1.2 = n + 1 := by
          rw [← length_mul, p.2.1, hn]
        have hu_pos : 0 < length p.1.1 := (length_pos_iff p.1.1).mpr fun hu1 ↦ p.2.2 (by
          have hp := p.2.1
          rwa [hu1, one_mul] at hp)
        omega
      rw [← hg_eq n p.1.2 hv_le]
    rw [deltaOne_of_ne_one 𝕜 hw, zero_add, gradedConv_eq_add_proper hf hsumm w, hf1, one_mul,
      hgw, sub_add_cancel]

/-- Existence and uniqueness of the locally summable solution to the renewal equation
`f = deltaOne M 𝕜 + gradedConv f g` for any locally summable `f` with `f 1 = 1`. -/
theorem existsUnique_isRenewalSolution {f : M → 𝕜} (hf : IsLocallySummable f) (hf1 : f 1 = 1) :
    ∃! g : M → 𝕜, IsRenewalSolution f g :=
  ⟨renewalSolution f, isRenewalSolution_renewalSolution hf hf1,
    fun _ hg' ↦ hg'.unique hf hf1 (isRenewalSolution_renewalSolution hf hf1)⟩

/-- Uniqueness characterization: any locally summable renewal solution equals
`renewalSolution f`. -/
theorem renewalSolution_unique {f g : M → 𝕜} (hf : IsLocallySummable f) (hf1 : f 1 = 1)
    (hg : IsRenewalSolution f g) : g = renewalSolution f :=
  hg.unique hf hf1 (isRenewalSolution_renewalSolution hf hf1)

/-- `renewalSolution f` is locally summable whenever `f` is locally summable and `f 1 = 1`. -/
theorem isLocallySummable_renewalSolution {f : M → 𝕜} (hf : IsLocallySummable f) (hf1 : f 1 = 1) :
    IsLocallySummable (renewalSolution f) :=
  (isRenewalSolution_renewalSolution hf hf1).1

/-- The renewal equation identity for `renewalSolution f`. -/
theorem eq_deltaOne_add_gradedConv_renewalSolution {f : M → 𝕜} (hf : IsLocallySummable f)
    (hf1 : f 1 = 1) (w : M) :
    f w = deltaOne M 𝕜 w + gradedConv f (renewalSolution f) w :=
  (isRenewalSolution_renewalSolution hf hf1).2 w

/-- For `w ≠ 1`, `f w = gradedConv f (renewalSolution f) w`. -/
theorem eq_gradedConv_renewalSolution_of_ne_one {f : M → 𝕜} (hf : IsLocallySummable f)
    (hf1 : f 1 = 1) {w : M} (hw : w ≠ 1) :
    f w = gradedConv f (renewalSolution f) w := by
  have h := eq_deltaOne_add_gradedConv_renewalSolution hf hf1 w
  rwa [deltaOne_of_ne_one 𝕜 hw, zero_add] at h

/-- Inductive equation for `renewalSolution f w` at `w ≠ 1`. -/
theorem renewalSolution_eq_sub {f : M → 𝕜} (hf : IsLocallySummable f) (hf1 : f 1 = 1)
    {w : M} (hw : w ≠ 1) :
    renewalSolution f w =
      f w - ∑' p : properDecompositions w, f p.1.1 * renewalSolution f p.1.2 :=
  (isRenewalSolution_renewalSolution hf hf1).apply_eq_sub hf hf1 hw

/-- On grade-one elements, `renewalSolution f w = f w`. -/
theorem renewalSolution_of_length_one {f : M → 𝕜} (hf : IsLocallySummable f) (hf1 : f 1 = 1)
    {w : M} (hw : length w = 1) : renewalSolution f w = f w := by
  have hne : w ≠ 1 := (length_pos_iff w).mp (by omega)
  rw [renewalSolution_eq_sub hf hf1 hne]
  have hzero : (∑' p : properDecompositions w, f p.1.1 * renewalSolution f p.1.2) = 0 := by
    have hfun : ∀ p : properDecompositions w, f p.1.1 * renewalSolution f p.1.2 = 0 := by
      intro p
      have hmem : p.1 ∈ ({(1, w), (w, 1)} : Set (M × M)) := by
        rw [← decompositions_of_length_one hw]
        exact p.2.1
      rcases hmem with h1 | h2
      · exfalso
        exact p.2.2 (congrArg Prod.snd h1)
      · have hv1 : p.1.2 = 1 := congrArg Prod.snd h2
        simp [hv1]
    simp_rw [hfun, tsum_zero]
  rw [hzero, sub_zero]

end RenewalExistenceUniqueness

end RenewalEquation

end PaperLib.StronglyGradedMonoid
