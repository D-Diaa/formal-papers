module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Symmetric Interval-Union Dilation on the Real Line

Given a finite family of symmetric closed intervals $[a_i - r, a_i + r] \subseteq \mathbb{R}$
centered at $a_i \in \mathbb{R}$ and expanded around their own centers to $[a_i - R, a_i + R]$ with
$0 < r \le R$, the one-dimensional Lebesgue measure increases by at most the sharp radial factor
$R / r$. Sorting the finite set of centers reduces the union to a recursive list union
`listIntervalUnion`, where overlapping adjacent intervals split disjointly into a half-open prefix
$[x - h, y - h)$ of $h$-independent length $y - x$ and the tail union.

## Main declarations

- `listIntervalUnion`: union $\bigcup_{x \in l} [x - h, x + h] \subseteq \mathbb{R}$ of symmetric
  closed intervals of half-width $h \in \mathbb{R}$ over a list of centers $l$, with
  `listIntervalUnion_def`, `listIntervalUnion_nil`, `listIntervalUnion_cons`, and
  `mem_listIntervalUnion`.
- `measurableSet_listIntervalUnion`, `isCompact_listIntervalUnion`,
  `listIntervalUnion_cons_cons_eq_Ico_union`, `disjoint_Ico_listIntervalUnion_cons`: Borel
  measurability, compactness, and sorted adjacent-overlap decomposition into $[x - h, y - h)$ and
  the tail union.
- `volume_listIntervalUnion_le_mul`, `iUnion_Icc_eq_listIntervalUnion_sort`,
  `volume_iUnion_Icc_le_mul_of_le`, `volume_real_iUnion_Icc_le_mul_of_le`: one-dimensional Lebesgue
  $R / r$ dilation bounds for sorted lists and arbitrary finite indexed families in extended-real
  and real-measure forms, together with nontrivial membership and non-membership witnesses
  `zero_mem_listIntervalUnion_singleton`, `two_notMem_listIntervalUnion_singleton`, and
  `exists_mem_and_notMem_listIntervalUnion`.
-/

@[expose] public section

section SymmetricIntervalUnionDilation

open MeasureTheory
open scoped ENNReal

/-- The union $\bigcup_{x \in l} [x - h, x + h] \subseteq \mathbb{R}$ of symmetric closed intervals
of half-width $h \in \mathbb{R}$ centered at the entries of a list $l$. -/
def listIntervalUnion (h : ℝ) : List ℝ → Set ℝ
  | [] => ∅
  | x :: xs => Set.Icc (x - h) (x + h) ∪ listIntervalUnion h xs

lemma listIntervalUnion_def (h : ℝ) (l : List ℝ) :
    listIntervalUnion h l = l.foldr (fun x acc ↦ Set.Icc (x - h) (x + h) ∪ acc) ∅ := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listIntervalUnion, ih]

/-- Over the empty list, `listIntervalUnion` is empty. -/
@[simp, grind =]
theorem listIntervalUnion_nil (h : ℝ) : listIntervalUnion h [] = ∅ := rfl

/-- Prepending a center $x$ prefixes $[x - h, x + h]$ to `listIntervalUnion`. -/
@[simp, grind =]
theorem listIntervalUnion_cons (h x : ℝ) (xs : List ℝ) :
    listIntervalUnion h (x :: xs) = Set.Icc (x - h) (x + h) ∪ listIntervalUnion h xs := rfl

/-- A real number $t$ belongs to `listIntervalUnion` at $(h, l)$ if and only if
$t \in [x - h, x + h]$ for some center $x \in l$. -/
@[grind =]
theorem mem_listIntervalUnion {h t : ℝ} {l : List ℝ} :
    t ∈ listIntervalUnion h l ↔ ∃ x ∈ l, t ∈ Set.Icc (x - h) (x + h) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [listIntervalUnion_cons, Set.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- Every `listIntervalUnion` is Borel measurable in $\mathbb{R}$. -/
theorem measurableSet_listIntervalUnion (h : ℝ) (l : List ℝ) :
    MeasurableSet (listIntervalUnion h l) := by
  induction l with
  | nil => exact .empty
  | cons _ _ ih => exact measurableSet_Icc.union ih

/-- Every `listIntervalUnion` is compact in $\mathbb{R}$. -/
theorem isCompact_listIntervalUnion (h : ℝ) (l : List ℝ) :
    IsCompact (listIntervalUnion h l) := by
  induction l with
  | nil => exact isCompact_empty
  | cons _ _ ih => exact isCompact_Icc.union ih

/-- When $x \le y$ and the symmetric intervals around $x$ and $y$ overlap ($y - h \le x + h$),
`listIntervalUnion` on $x :: y :: ys$ decomposes as
$[x - h, y - h) \cup \mathrm{listIntervalUnion}\,h\,(y :: ys)$. -/
theorem listIntervalUnion_cons_cons_eq_Ico_union {x y h : ℝ} (ys : List ℝ) (hxy : x ≤ y)
    (hh : y - h ≤ x + h) :
    listIntervalUnion h (x :: y :: ys) =
      Set.Ico (x - h) (y - h) ∪ listIntervalUnion h (y :: ys) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro t (ht | ht)
    · rcases lt_or_ge t (y - h) with hlt | hge
      · exact Or.inl ⟨ht.1, hlt⟩
      · exact Or.inr (Or.inl ⟨hge, by linarith [ht.2]⟩)
    · exact Or.inr ht
  · rintro t (ht | ht)
    · exact Or.inl ⟨ht.1, by linarith [ht.2]⟩
    · exact Or.inr ht

/-- Whenever $y \le z$ for every $z \in y :: ys$, the half-open prefix $[x - h, y - h)$ is disjoint
from `listIntervalUnion` on $y :: ys$. -/
theorem disjoint_Ico_listIntervalUnion_cons (x h : ℝ) {y : ℝ} {ys : List ℝ}
    (hys : ∀ z ∈ y :: ys, y ≤ z) :
    Disjoint (Set.Ico (x - h) (y - h)) (listIntervalUnion h (y :: ys)) := by
  refine Set.disjoint_left.mpr fun t ht hmem ↦ ?_
  rcases mem_listIntervalUnion.mp hmem with ⟨z, hz_mem, hz_Icc⟩
  have hyz : y ≤ z := hys z hz_mem
  linarith [ht.2, hz_Icc.1]

/-- For any nondecreasing list $l$ of centers and radii $0 < r \le R$, dilating every symmetric
interval in `listIntervalUnion` from half-width $r$ to half-width $R$ multiplies its Lebesgue
measure by at most $R / r$. -/
theorem volume_listIntervalUnion_le_mul {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {l : List ℝ}
    (hsort : l.Pairwise (· ≤ ·)) :
    volume (listIntervalUnion R l) ≤
      ENNReal.ofReal (R / r) * volume (listIntervalUnion r l) := by
  match l, hsort with
  | [], _ => simp
  | [x], _ =>
    have hR : 0 ≤ R := hr.le.trans hrR
    simp only [listIntervalUnion_cons, listIntervalUnion_nil, Set.union_empty, Real.volume_Icc]
    have hsubR : x + R - (x - R) = 2 * R := by ring
    have hsubr : x + r - (x - r) = 2 * r := by ring
    rw [hsubR, hsubr, ← ENNReal.ofReal_mul (div_nonneg hR hr.le)]
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp [hr.ne']))
  | x :: y :: ys, hsort =>
    have hR : 0 ≤ R := hr.le.trans hrR
    rcases List.pairwise_cons.mp hsort with ⟨hx_le, htail⟩
    have hxy : x ≤ y := hx_le y List.mem_cons_self
    have hys : ∀ z ∈ y :: ys, y ≤ z := fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact le_rfl
      · exact (List.pairwise_cons.mp htail).1 z hzy
    have ih := volume_listIntervalUnion_le_mul hr hrR htail
    rcases lt_or_ge (x + r) (y - r) with hgap | hov
    · have hdisj_r :
          Disjoint (Set.Icc (x - r) (x + r)) (listIntervalUnion r (y :: ys)) := by
        refine Set.disjoint_left.mpr fun t ht hmem ↦ ?_
        rcases mem_listIntervalUnion.mp hmem with ⟨z, hz_mem, hz_Icc⟩
        have hyz : y ≤ z := hys z hz_mem
        linarith [ht.2, hz_Icc.1]
      rw [listIntervalUnion_cons R x (y :: ys), listIntervalUnion_cons r x (y :: ys),
        measure_union hdisj_r (measurableSet_listIntervalUnion r (y :: ys))]
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Icc, Real.volume_Icc]
      have hsubR : x + R - (x - R) = (R / r) * (x + r - (x - r)) := by
        field_simp [hr.ne']; ring
      rw [hsubR, ENNReal.ofReal_mul (div_nonneg hR hr.le), mul_add]
      exact add_le_add_right ih _
    · have hovR : y - R ≤ x + R := by linarith
      have heq_r := listIntervalUnion_cons_cons_eq_Ico_union ys hxy hov
      have heq_R := listIntervalUnion_cons_cons_eq_Ico_union ys hxy hovR
      have hdisj_r := disjoint_Ico_listIntervalUnion_cons x r hys
      have hdisj_R := disjoint_Ico_listIntervalUnion_cons x R hys
      rw [heq_R, heq_r,
        measure_union hdisj_R (measurableSet_listIntervalUnion R (y :: ys)),
        measure_union hdisj_r (measurableSet_listIntervalUnion r (y :: ys)),
        Real.volume_Ico, Real.volume_Ico, mul_add]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (R / r) := ENNReal.ofReal_one ▸
        ENNReal.ofReal_le_ofReal ((one_le_div hr).mpr hrR)
      have hlen : y - R - (x - R) = y - r - (x - r) := by ring
      have hhead :
          ENNReal.ofReal (y - R - (x - R)) ≤
            ENNReal.ofReal (R / r) * ENNReal.ofReal (y - r - (x - r)) := by
        rw [hlen]
        simpa only [one_mul] using mul_le_mul_left h1 (ENNReal.ofReal (y - r - (x - r)))
      exact add_le_add hhead ih

/-- Any finite indexed union $\bigcup_i [a_i - h, a_i + h]$ coincides with `listIntervalUnion`
over the sorted finite range of $a$. -/
theorem iUnion_Icc_eq_listIntervalUnion_sort {ι : Type*} [Finite ι] (a : ι → ℝ) (h : ℝ) :
    (⋃ i : ι, Set.Icc (a i - h) (a i + h)) =
      listIntervalUnion h ((Set.finite_range a).toFinset.sort (· ≤ ·)) := by
  ext t; rw [Set.mem_iUnion, mem_listIntervalUnion]; constructor
  · rintro ⟨i, hi⟩
    exact ⟨a i, (Finset.mem_sort (· ≤ ·)).mpr ((Set.Finite.mem_toFinset _).mpr ⟨i, rfl⟩), hi⟩
  · rintro ⟨x, hx, ht⟩
    rcases (Set.Finite.mem_toFinset _).mp ((Finset.mem_sort (· ≤ ·)).mp hx) with ⟨i, rfl⟩
    exact ⟨i, ht⟩

/-- **One-dimensional symmetric interval-union dilation inequality** (extended-real form): for
any finite family $a : \iota \to \mathbb{R}$ and radii $0 < r \le R$, dilating every closed
interval $[a_i - r, a_i + r]$ around its own center to $[a_i - R, a_i + R]$ increases Lebesgue
measure by at most the factor $R / r$. -/
theorem volume_iUnion_Icc_le_mul_of_le {ι : Type*} [Finite ι] (a : ι → ℝ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    volume (⋃ i : ι, Set.Icc (a i - R) (a i + R)) ≤
      ENNReal.ofReal (R / r) * volume (⋃ i : ι, Set.Icc (a i - r) (a i + r)) := by
  rw [iUnion_Icc_eq_listIntervalUnion_sort a R, iUnion_Icc_eq_listIntervalUnion_sort a r]
  exact volume_listIntervalUnion_le_mul hr hrR ((Set.finite_range a).toFinset.pairwise_sort _)

/-- **One-dimensional symmetric interval-union dilation inequality** (real-measure form): for any
finite family of centers $a : \iota \to \mathbb{R}$ and radii $0 < r \le R$,
$\lambda_1^{\mathbb{R}}\bigl(\bigcup_i [a_i - R, a_i + R]\bigr) \le (R / r) \cdot
\lambda_1^{\mathbb{R}}\bigl(\bigcup_i [a_i - r, a_i + r]\bigr)$. -/
theorem volume_real_iUnion_Icc_le_mul_of_le {ι : Type*} [Finite ι] (a : ι → ℝ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    volume.real (⋃ i : ι, Set.Icc (a i - R) (a i + R)) ≤
      (R / r) * volume.real (⋃ i : ι, Set.Icc (a i - r) (a i + r)) := by
  have hfin : volume (⋃ i : ι, Set.Icc (a i - r) (a i + r)) ≠ ⊤ := by
    rw [iUnion_Icc_eq_listIntervalUnion_sort a r]
    exact (isCompact_listIntervalUnion r _).measure_lt_top.ne
  have hrhs_fin : ENNReal.ofReal (R / r) * volume (⋃ i : ι, Set.Icc (a i - r) (a i + r)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have htr := ENNReal.toReal_mono hrhs_fin (volume_iUnion_Icc_le_mul_of_le a hr hrR)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (hr.le.trans hrR) hr.le),
    ← measureReal_def, ← measureReal_def] at htr

/-- Positive membership witness for `listIntervalUnion`: the center $0$ belongs to the unit-radius
singleton union `listIntervalUnion 1 [0]`. -/
theorem zero_mem_listIntervalUnion_singleton : (0 : ℝ) ∈ listIntervalUnion 1 [0] := by simp

/-- Negative non-membership witness for `listIntervalUnion`: the point $2$ lies outside the
unit-radius singleton union `listIntervalUnion 1 [0]`. -/
theorem two_notMem_listIntervalUnion_singleton : (2 : ℝ) ∉ listIntervalUnion 1 [0] := by
  simp only [listIntervalUnion_cons, listIntervalUnion_nil, Set.union_empty, Set.mem_Icc]; norm_num

/-- Nontrivial separation witness on $\mathbb{R}$ exhibiting both a point inside and a point
outside `listIntervalUnion 1 [0]`. -/
theorem exists_mem_and_notMem_listIntervalUnion :
    (∃ t : ℝ, t ∈ listIntervalUnion 1 [0]) ∧ (∃ t : ℝ, t ∉ listIntervalUnion 1 [0]) :=
  ⟨⟨0, zero_mem_listIntervalUnion_singleton⟩, ⟨2, two_notMem_listIntervalUnion_singleton⟩⟩

end SymmetricIntervalUnionDilation
