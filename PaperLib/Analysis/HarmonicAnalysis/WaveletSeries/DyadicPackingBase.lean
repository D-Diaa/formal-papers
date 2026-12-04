module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Dyadic Interval Packing and Layered Stopping-Time Decompositions

Foundational theory of one-dimensional dyadic interval families, minimal intervals and dyadic
refinement, cardinality lower bounds for high-multiplicity coverings, and single-step and iterated
stopping-time layering decompositions.

## Main definitions

* `PaperLib.MeasureTheory.oneBasedDyadicIco`, `PaperLib.MeasureTheory.oneBasedDyadicMidpoint`,
  `PaperLib.MeasureTheory.oneBasedDyadicParent`, `PaperLib.MeasureTheory.oneBasedDyadicAncestor`:
  dyadic intervals $[(j - 1) 2^{-m}, j 2^{-m})$, midpoints, parents, and iterated ancestors.
* `PaperLib.MeasureTheory.dminFinset`, `PaperLib.MeasureTheory.dmaxFinset`,
  `PaperLib.MeasureTheory.DyadicRefines`, `PaperLib.MeasureTheory.dyadicSum`:
  minimal and maximal dyadic subfamilies, refinement $U \Subset V$, and overlap counts.

## Main results

* `PaperLib.MeasureTheory.card_ge_two_pow_sub_one_of_sum_indicator_ge`: cardinality lower bound for
  dyadic interval coverings of multiplicity at least $\ell$.
* `PaperLib.MeasureTheory.volume_real_dyadicSum_eq_le`,
  `PaperLib.MeasureTheory.exists_dyadic_stopping_decomp`,
  `PaperLib.MeasureTheory.exists_dyadic_layered_decomp`: stopping-time overlap bound and
  single-step and iterated stopping-time layered decompositions of finite dyadic interval families.

## References

* B. Kashin and A. Saakyan, *Orthogonal Series*, American Mathematical Society, 2005,
  DOI `10.1090/mmono/075`.
* José García-Cuerva and José Luis Rubio de Francia, *Weighted Norm Inequalities and Related
  Topics*, Elsevier, 1985, DOI `10.1016/s0304-0208(08)x7154-3`.
* P. Wojtaszczyk, *A Mathematical Introduction to Wavelets*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511623790`.
* F. Nazarov, S. Treil, and A. Volberg, *The Bellman functions and two-weight inequalities for
  Haar multipliers*, J. Amer. Math. Soc. 12 (1999), no. 4, 909–928,
  DOI `10.1090/s0894-0347-99-00310-0`.
* David L. Donoho, *Unconditional Bases Are Optimal Bases for Data Compression and for Statistical
  Estimation*, Appl. Comput. Harmon. Anal. (1993), DOI `10.1006/acha.1993.1008`.
-/

public section

open Set
open scoped BigOperators ENNReal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Paper Dyadic Intervals, Midpoints, and Parents -/

/-- The 1D paper dyadic interval $[(j - 1) 2^{-m}, j 2^{-m})$. -/
@[expose] noncomputable def oneBasedDyadicIco (m j : ℤ) : Set ℝ := dyadicInterval1D m (j - 1)

theorem oneBasedDyadicIco_def (m j : ℤ) :
    oneBasedDyadicIco m j = dyadicInterval1D m (j - 1) := rfl

/-- Explicit `Set.Ico` form of `oneBasedDyadicIco m j`. -/
theorem oneBasedDyadicIco_eq_Ico (m j : ℤ) :
    oneBasedDyadicIco m j =
      Set.Ico (((j : ℝ) - 1) * (2 : ℝ) ^ (-m)) ((j : ℝ) * (2 : ℝ) ^ (-m)) := by
  rw [oneBasedDyadicIco_def, dyadicInterval1D_def]; push_cast; ring_nf

@[simp, grind =] theorem mem_oneBasedDyadicIco {m j : ℤ} {x : ℝ} :
    x ∈ oneBasedDyadicIco m j ↔
      ((j : ℝ) - 1) * (2 : ℝ) ^ (-m) ≤ x ∧ x < (j : ℝ) * (2 : ℝ) ^ (-m) := by
  rw [oneBasedDyadicIco_eq_Ico, Set.mem_Ico]

@[measurability] theorem measurableSet_oneBasedDyadicIco (m j : ℤ) :
    MeasurableSet (oneBasedDyadicIco m j) :=
  measurableSet_dyadicInterval1D m (j - 1)

/-- The midpoint $((j - 1/2) 2^{-m})$ of `oneBasedDyadicIco m j`. -/
@[expose] noncomputable def oneBasedDyadicMidpoint (m j : ℤ) : ℝ :=
  ((j : ℝ) - 1 / 2) * (2 : ℝ) ^ (-m)

theorem oneBasedDyadicMidpoint_def (m j : ℤ) :
    oneBasedDyadicMidpoint m j = ((j : ℝ) - 1 / 2) * (2 : ℝ) ^ (-m) := rfl

/-- Every paper dyadic interval contains its midpoint. -/
theorem oneBasedDyadicMidpoint_mem (m j : ℤ) :
    oneBasedDyadicMidpoint m j ∈ oneBasedDyadicIco m j := by
  rw [mem_oneBasedDyadicIco, oneBasedDyadicMidpoint]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-m) := zpow_pos two_pos _
  constructor <;> nlinarith

/-- Every paper dyadic interval is nonempty. -/
theorem oneBasedDyadicIco_nonempty (m j : ℤ) : (oneBasedDyadicIco m j).Nonempty :=
  ⟨oneBasedDyadicMidpoint m j, oneBasedDyadicMidpoint_mem m j⟩

/-- The Lebesgue measure of `oneBasedDyadicIco m j` is `ENNReal.ofReal (2 ^ (-m))`. -/
theorem volume_oneBasedDyadicIco (m j : ℤ) :
    volume (oneBasedDyadicIco m j) = ENNReal.ofReal ((2 : ℝ) ^ (-m)) :=
  volume_dyadicInterval1D m (j - 1)

/-- The real-valued Lebesgue volume of `oneBasedDyadicIco m j` is $2^{-m}$. -/
theorem volume_real_oneBasedDyadicIco (m j : ℤ) :
    volume.real (oneBasedDyadicIco m j) = (2 : ℝ) ^ (-m) :=
  volume_real_dyadicInterval1D m (j - 1)

/-- Distinct indices in the same scale yield disjoint paper dyadic intervals. -/
theorem disjoint_oneBasedDyadicIco_of_ne {m j₁ j₂ : ℤ} (hj : j₁ ≠ j₂) :
    Disjoint (oneBasedDyadicIco m j₁) (oneBasedDyadicIco m j₂) :=
  disjoint_dyadicInterval1D_of_ne (by omega)

/-- Injectivity of `oneBasedDyadicIco`: equal intervals have equal scale and index. -/
theorem oneBasedDyadicIco_inj {m₁ j₁ m₂ j₂ : ℤ}
    (h : oneBasedDyadicIco m₁ j₁ = oneBasedDyadicIco m₂ j₂) : m₁ = m₂ ∧ j₁ = j₂ := by
  have hvol := congrArg volume.real h
  rw [volume_real_oneBasedDyadicIco, volume_real_oneBasedDyadicIco] at hvol
  have hm : m₁ = m₂ := by
    have hpow : (-m₁ : ℤ) = (-m₂ : ℤ) :=
      StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hvol
    omega
  subst hm
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hdisj := disjoint_oneBasedDyadicIco_of_ne hne (m := m₁)
  rw [h] at hdisj
  exact (oneBasedDyadicIco_nonempty m₁ j₂).ne_empty (disjoint_self.mp hdisj)

/-- Every paper dyadic interval of scale `m₂ ≥ m₁` is a subset of or disjoint from
`oneBasedDyadicIco m₁ j₁`. -/
theorem oneBasedDyadicIco_subset_or_disjoint {m₁ m₂ j₁ j₂ : ℤ} (hm : m₁ ≤ m₂) :
    oneBasedDyadicIco m₂ j₂ ⊆ oneBasedDyadicIco m₁ j₁ ∨
      Disjoint (oneBasedDyadicIco m₂ j₂) (oneBasedDyadicIco m₁ j₁) :=
  dyadicInterval1D_subset_or_disjoint hm

/-- Any two paper dyadic intervals are either nested or disjoint. -/
theorem oneBasedDyadicIco_nested_or_disjoint (p q : ℤ × ℤ) :
    oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2 ∨
      oneBasedDyadicIco q.1 q.2 ⊆ oneBasedDyadicIco p.1 p.2 ∨
      Disjoint (oneBasedDyadicIco p.1 p.2) (oneBasedDyadicIco q.1 q.2) := by
  rcases le_total q.1 p.1 with h | h
  · rcases oneBasedDyadicIco_subset_or_disjoint (j₁ := q.2) (j₂ := p.2) h with hsub | hdisj
    · exact Or.inl hsub
    · exact Or.inr (Or.inr hdisj)
  · rcases oneBasedDyadicIco_subset_or_disjoint (j₁ := p.2) (j₂ := q.2) h with hsub | hdisj
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr hdisj.symm)

/-- If `oneBasedDyadicIco m₂ j₂ ⊆ oneBasedDyadicIco m₁ j₁`, then `m₁ ≤ m₂`. -/
theorem le_of_oneBasedDyadicIco_subset {m₁ j₁ m₂ j₂ : ℤ}
    (h : oneBasedDyadicIco m₂ j₂ ⊆ oneBasedDyadicIco m₁ j₁) : m₁ ≤ m₂ := by
  have hvol : volume.real (oneBasedDyadicIco m₂ j₂) ≤ volume.real (oneBasedDyadicIco m₁ j₁) :=
    measureReal_mono h (by rw [volume_oneBasedDyadicIco]; exact ENNReal.ofReal_ne_top)
  rw [volume_real_oneBasedDyadicIco, volume_real_oneBasedDyadicIco] at hvol
  have hle : (-m₂ : ℤ) ≤ -m₁ :=
    (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).le_iff_le.mp hvol
  omega

/-- If `m₂ ≤ m₁` and `oneBasedDyadicIco m₂ j₂ ⊆ oneBasedDyadicIco m₁ j₁`, then
`(m₂, j₂) = (m₁, j₁)`. -/
theorem eq_of_le_of_oneBasedDyadicIco_subset {p q : ℤ × ℤ} (hm : p.1 ≤ q.1)
    (hsub : oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2) : p = q := by
  have hm' : q.1 ≤ p.1 := le_of_oneBasedDyadicIco_subset hsub
  have heqm : p.1 = q.1 := le_antisymm hm hm'
  rcases oneBasedDyadicIco_subset_or_disjoint (m₁ := p.1) (m₂ := q.1)
      (j₁ := p.2) (j₂ := q.2) heqm.le with hsub' | hdisj
  · obtain ⟨hm_eq, hj_eq⟩ := oneBasedDyadicIco_inj (Set.Subset.antisymm hsub hsub')
    exact Prod.ext hm_eq hj_eq
  · exfalso
    have hbot : oneBasedDyadicIco p.1 p.2 = ∅ := by
      ext x; exact ⟨fun hx ↦ Set.disjoint_left.mp hdisj (hsub hx) hx, False.elim⟩
    exact (oneBasedDyadicIco_nonempty p.1 p.2).ne_empty hbot

/-- The left and right children of `oneBasedDyadicIco m j` are disjoint. -/
theorem disjoint_oneBasedDyadicIco_left_right (m j : ℤ) :
    Disjoint (oneBasedDyadicIco (m + 1) (2 * j - 1)) (oneBasedDyadicIco (m + 1) (2 * j)) := by
  have h := disjoint_dyadicInterval1DEven_odd m (j - 1)
  rw [dyadicInterval1DEven_def, dyadicInterval1DOdd_def] at h
  rw [oneBasedDyadicIco_def, oneBasedDyadicIco_def,
    show 2 * j - 1 - 1 = 2 * (j - 1) by ring,
    show 2 * j - 1 = 2 * (j - 1) + 1 by ring]
  exact h

/-- Every paper dyadic interval splits into the disjoint union of its two children. -/
theorem oneBasedDyadicIco_eq_even_union_odd (m j : ℤ) :
    oneBasedDyadicIco m j =
      oneBasedDyadicIco (m + 1) (2 * j - 1) ∪ oneBasedDyadicIco (m + 1) (2 * j) := by
  have h := dyadicInterval1D_eq_even_union_odd m (j - 1)
  rw [dyadicInterval1DEven_def, dyadicInterval1DOdd_def] at h
  rw [oneBasedDyadicIco_def, oneBasedDyadicIco_def, oneBasedDyadicIco_def,
    show 2 * j - 1 - 1 = 2 * (j - 1) by ring,
    show 2 * j - 1 = 2 * (j - 1) + 1 by ring]
  exact h

/-- The unique parent of paper dyadic index `(m, j)` is `(m - 1, (j + 1) / 2)`. -/
@[expose] def oneBasedDyadicParent (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - 1, (p.2 + 1) / 2)

theorem oneBasedDyadicParent_def (p : ℤ × ℤ) :
    oneBasedDyadicParent p = (p.1 - 1, (p.2 + 1) / 2) := rfl

/-- Every paper dyadic interval is contained in its parent interval. -/
theorem oneBasedDyadicIco_subset_parent (p : ℤ × ℤ) :
    oneBasedDyadicIco p.1 p.2 ⊆
      oneBasedDyadicIco (oneBasedDyadicParent p).1 (oneBasedDyadicParent p).2 := by
  rcases p with ⟨m, j⟩
  rw [oneBasedDyadicParent, oneBasedDyadicIco_eq_even_union_odd (m - 1) ((j + 1) / 2)]
  rw [show m - 1 + 1 = m by ring]
  have hmod : j = 2 * ((j + 1) / 2) - 1 ∨ j = 2 * ((j + 1) / 2) := by omega
  rcases hmod with hj | hj
  · rw [← hj]; exact Set.subset_union_left
  · rw [← hj]; exact Set.subset_union_right

/-- Uniqueness of the parent at scale `p.1 - 1` containing `oneBasedDyadicIco p.1 p.2`. -/
theorem eq_oneBasedDyadicParent_of_subset {p q : ℤ × ℤ} (hq : q.1 = p.1 - 1)
    (hsub : oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2) :
    q = oneBasedDyadicParent p := by
  have hpar := oneBasedDyadicIco_subset_parent p
  have hq' : q.1 = (oneBasedDyadicParent p).1 := by rw [hq, oneBasedDyadicParent]
  rcases oneBasedDyadicIco_nested_or_disjoint q (oneBasedDyadicParent p) with h1 | h2 | hdisj
  · exact eq_of_le_of_oneBasedDyadicIco_subset hq'.le h1
  · exact (eq_of_le_of_oneBasedDyadicIco_subset hq'.symm.le h2).symm
  · exfalso
    obtain ⟨x, hx⟩ := oneBasedDyadicIco_nonempty p.1 p.2
    exact Set.disjoint_left.mp hdisj (hsub hx) (hpar hx)

/-- If `oneBasedDyadicIco p.1 p.2 ⊂ oneBasedDyadicIco q.1 q.2`, then the parent of `p` is still
contained in `q`. -/
theorem oneBasedDyadicIco_parent_subset_of_ssubset {p q : ℤ × ℤ}
    (hssub : oneBasedDyadicIco p.1 p.2 ⊂ oneBasedDyadicIco q.1 q.2) :
    oneBasedDyadicIco (oneBasedDyadicParent p).1 (oneBasedDyadicParent p).2 ⊆
      oneBasedDyadicIco q.1 q.2 := by
  have hle : q.1 ≤ p.1 := le_of_oneBasedDyadicIco_subset hssub.subset
  have hne : q.1 ≠ p.1 := fun heq ↦
    hssub.ne (congrArg (fun r : ℤ × ℤ ↦ oneBasedDyadicIco r.1 r.2)
      (eq_of_le_of_oneBasedDyadicIco_subset heq.symm.le hssub.subset))
  have hpar_ge : q.1 ≤ (oneBasedDyadicParent p).1 := by rw [oneBasedDyadicParent]; omega
  rcases oneBasedDyadicIco_subset_or_disjoint (j₁ := q.2) (j₂ := (oneBasedDyadicParent p).2)
      hpar_ge with hsub | hdisj
  · exact hsub
  · exfalso
    obtain ⟨x, hx⟩ := oneBasedDyadicIco_nonempty p.1 p.2
    exact Set.disjoint_left.mp hdisj (oneBasedDyadicIco_subset_parent p hx) (hssub.subset hx)

/-- The `k`-th ancestor of `p`, obtained by iterating `oneBasedDyadicParent` `k` times. -/
@[expose] def oneBasedDyadicAncestor (k : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  Nat.iterate oneBasedDyadicParent k p

theorem oneBasedDyadicAncestor_zero (p : ℤ × ℤ) : oneBasedDyadicAncestor 0 p = p := rfl

theorem oneBasedDyadicAncestor_succ (k : ℕ) (p : ℤ × ℤ) :
    oneBasedDyadicAncestor (k + 1) p = oneBasedDyadicParent (oneBasedDyadicAncestor k p) := by
  rw [oneBasedDyadicAncestor, Function.iterate_succ_apply', oneBasedDyadicAncestor]

@[simp] theorem oneBasedDyadicAncestor_fst (k : ℕ) (p : ℤ × ℤ) :
    (oneBasedDyadicAncestor k p).1 = p.1 - k := by
  induction k with
  | zero => simp [oneBasedDyadicAncestor_zero]
  | succ k ih =>
    rw [oneBasedDyadicAncestor_succ, oneBasedDyadicParent, ih]; push_cast; ring

theorem oneBasedDyadicIco_subset_ancestor (k : ℕ) (p : ℤ × ℤ) :
    oneBasedDyadicIco p.1 p.2 ⊆
      oneBasedDyadicIco (oneBasedDyadicAncestor k p).1 (oneBasedDyadicAncestor k p).2 := by
  induction k with
  | zero => simp [oneBasedDyadicAncestor_zero]
  | succ k ih =>
    rw [oneBasedDyadicAncestor_succ]
    exact ih.trans (oneBasedDyadicIco_subset_parent _)

theorem eq_oneBasedDyadicAncestor_of_subset {p q : ℤ × ℤ}
    (hsub : oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2) :
    q = oneBasedDyadicAncestor (p.1 - q.1).toNat p := by
  have hm : q.1 ≤ p.1 := le_of_oneBasedDyadicIco_subset hsub
  set k := (p.1 - q.1).toNat
  have hk : q.1 = (oneBasedDyadicAncestor k p).1 := by
    rw [oneBasedDyadicAncestor_fst]; omega
  have hanc := oneBasedDyadicIco_subset_ancestor k p
  rcases oneBasedDyadicIco_nested_or_disjoint q (oneBasedDyadicAncestor k p) with h1 | h2 | hdisj
  · exact eq_of_le_of_oneBasedDyadicIco_subset hk.le h1
  · exact (eq_of_le_of_oneBasedDyadicIco_subset hk.symm.le h2).symm
  · exfalso
    obtain ⟨x, hx⟩ := oneBasedDyadicIco_nonempty p.1 p.2
    exact Set.disjoint_left.mp hdisj (hsub hx) (hanc hx)

/-! ### 2. Minimal and Maximal Intervals, Refinement, and Overlap Counts -/

/-- The minimal intervals of a finite family `U` (intervals in `U` containing no strictly smaller
interval of `U`). -/
@[expose] noncomputable def dminFinset (U : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  by classical
  exact U.filter (fun p ↦ ∀ q ∈ U, oneBasedDyadicIco q.1 q.2 ⊆ oneBasedDyadicIco p.1 p.2 → q = p)

/-- The maximal intervals of a finite family `U` (intervals in `U` contained in no strictly larger
interval of `U`). -/
@[expose] noncomputable def dmaxFinset (U : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  by classical
  exact U.filter (fun p ↦ ∀ q ∈ U, oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2 → q = p)

theorem mem_dminFinset {U : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ dminFinset U ↔
      p ∈ U ∧ ∀ q ∈ U, oneBasedDyadicIco q.1 q.2 ⊆ oneBasedDyadicIco p.1 p.2 → q = p := by
  classical
  simp [dminFinset]

theorem mem_dmaxFinset {U : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ dmaxFinset U ↔
      p ∈ U ∧ ∀ q ∈ U, oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2 → q = p := by
  classical
  simp [dmaxFinset]

theorem dminFinset_subset (U : Finset (ℤ × ℤ)) : dminFinset U ⊆ U := by
  intro p hp; exact (mem_dminFinset.mp hp).1

theorem dmaxFinset_subset (U : Finset (ℤ × ℤ)) : dmaxFinset U ⊆ U := by
  intro p hp; exact (mem_dmaxFinset.mp hp).1

/-- Distinct minimal intervals of `U` are pairwise disjoint. -/
theorem pairwiseDisjoint_dminFinset (U : Finset (ℤ × ℤ)) :
    (dminFinset U : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ oneBasedDyadicIco p.1 p.2) := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_dminFinset] at hp hq
  rcases oneBasedDyadicIco_nested_or_disjoint p q with hsub | hsub | hdisj
  · exact (hpq (hq.2 p hp.1 hsub)).elim
  · exact (hpq (hp.2 q hq.1 hsub).symm).elim
  · exact hdisj

/-- Distinct maximal intervals of `U` are pairwise disjoint. -/
theorem pairwiseDisjoint_dmaxFinset (U : Finset (ℤ × ℤ)) :
    (dmaxFinset U : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ oneBasedDyadicIco p.1 p.2) := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_dmaxFinset] at hp hq
  rcases oneBasedDyadicIco_nested_or_disjoint p q with hsub | hsub | hdisj
  · exact (hpq (hp.2 q hq.1 hsub).symm).elim
  · exact (hpq (hq.2 p hp.1 hsub)).elim
  · exact hdisj

/-- Every interval in `U` contains at least one minimal interval of `U`. -/
theorem exists_mem_dminFinset_subset (U : Finset (ℤ × ℤ)) {p : ℤ × ℤ} (hp : p ∈ U) :
    ∃ q ∈ dminFinset U, oneBasedDyadicIco q.1 q.2 ⊆ oneBasedDyadicIco p.1 p.2 := by
  classical
  let S := U.filter (fun q ↦ oneBasedDyadicIco q.1 q.2 ⊆ oneBasedDyadicIco p.1 p.2)
  have hS : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, subset_rfl⟩⟩
  obtain ⟨q, hqS, hmax⟩ := Finset.exists_max_image S (fun q ↦ q.1) hS
  rw [Finset.mem_filter] at hqS
  refine ⟨q, mem_dminFinset.mpr ⟨hqS.1, fun r hr hsub ↦ ?_⟩, hqS.2⟩
  have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr, hsub.trans hqS.2⟩
  have hle : q.1 ≤ r.1 := le_of_oneBasedDyadicIco_subset hsub
  have hge : r.1 ≤ q.1 := hmax r hrS
  exact eq_of_le_of_oneBasedDyadicIco_subset hge hsub

/-- Every interval in `U` is contained in at least one maximal interval of `U`. -/
theorem exists_mem_dmaxFinset_superset (U : Finset (ℤ × ℤ)) {p : ℤ × ℤ} (hp : p ∈ U) :
    ∃ q ∈ dmaxFinset U, oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2 := by
  classical
  let S := U.filter (fun q ↦ oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2)
  have hS : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, subset_rfl⟩⟩
  obtain ⟨q, hqS, hmin⟩ := Finset.exists_min_image S (fun q ↦ q.1) hS
  rw [Finset.mem_filter] at hqS
  refine ⟨q, mem_dmaxFinset.mpr ⟨hqS.1, fun r hr hsub ↦ ?_⟩, hqS.2⟩
  have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr, hqS.2.trans hsub⟩
  have hle : r.1 ≤ q.1 := le_of_oneBasedDyadicIco_subset hsub
  have hge : q.1 ≤ r.1 := hmin r hrS
  exact (eq_of_le_of_oneBasedDyadicIco_subset hge hsub).symm

/-- Dyadic refinement $U \Subset V$: every interval in `U` is contained in a minimal interval
of `V`. -/
@[expose] def DyadicRefines (U V : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ U, ∃ q ∈ dminFinset V, oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2

theorem dyadicRefines_def (U V : Finset (ℤ × ℤ)) :
    DyadicRefines U V ↔
      ∀ p ∈ U, ∃ q ∈ dminFinset V, oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco q.1 q.2 := Iff.rfl

theorem dyadicRefines_subset {U₁ U₂ V : Finset (ℤ × ℤ)} (hsub : U₁ ⊆ U₂)
    (h : DyadicRefines U₂ V) : DyadicRefines U₁ V :=
  fun p hp ↦ h p (hsub hp)

/-- Transitivity of `DyadicRefines`: if `U ⋐ V` and `V ⋐ W`, then `U ⋐ W`. -/
theorem DyadicRefines.trans {U V W : Finset (ℤ × ℤ)}
    (hUV : DyadicRefines U V) (hVW : DyadicRefines V W) : DyadicRefines U W := by
  intro p hp
  obtain ⟨q, hq_min, hpq⟩ := hUV p hp
  obtain ⟨r, hr_min, hqr⟩ := hVW q (dminFinset_subset V hq_min)
  exact ⟨r, hr_min, hpq.trans hqr⟩

/-- Number of intervals in `U` containing `x`. -/
@[expose] noncomputable def dyadicSum (U : Finset (ℤ × ℤ)) (x : ℝ) : ℕ :=
  by classical
  exact (U.filter (fun p ↦ x ∈ oneBasedDyadicIco p.1 p.2)).card

theorem dyadicSum_def (U : Finset (ℤ × ℤ)) (x : ℝ) :
    dyadicSum U x = by
      classical
      exact (U.filter (fun p ↦ x ∈ oneBasedDyadicIco p.1 p.2)).card := rfl

/-- Real cast of `dyadicSum U x` equals the sum of indicator functions over `U`. -/
theorem dyadicSum_coe_eq_sum_indicator (U : Finset (ℤ × ℤ)) (x : ℝ) :
    (dyadicSum U x : ℝ) = ∑ p ∈ U, (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x := by
  classical
  rw [dyadicSum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hx : x ∈ oneBasedDyadicIco p.1 p.2 <;> simp [hx]

theorem dyadicSum_mono {U V : Finset (ℤ × ℤ)} (hsub : U ⊆ V) (x : ℝ) :
    dyadicSum U x ≤ dyadicSum V x := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)

theorem dyadicSum_insert_of_notMem_of_mem {U : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∉ U)
    {x : ℝ} (hx : x ∈ oneBasedDyadicIco p.1 p.2) :
    dyadicSum (insert p U) x = dyadicSum U x + 1 := by
  classical
  simp only [dyadicSum, Finset.filter_insert]
  split_ifs
  exact Finset.card_insert_of_notMem (by simp [hp])

theorem dyadicSum_insert_of_notMem_of_notMem {U : Finset (ℤ × ℤ)} {p : ℤ × ℤ}
    {x : ℝ} (hx : x ∉ oneBasedDyadicIco p.1 p.2) :
    dyadicSum (insert p U) x = dyadicSum U x := by
  classical
  simp only [dyadicSum, Finset.filter_insert]
  split_ifs
  rfl

theorem dyadicSum_erase_of_mem_of_mem {U : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ U)
    {x : ℝ} (hx : x ∈ oneBasedDyadicIco p.1 p.2) :
    dyadicSum U x = dyadicSum (U.erase p) x + 1 := by
  have h := dyadicSum_insert_of_notMem_of_mem (Finset.notMem_erase p U) hx
  rwa [Finset.insert_erase hp] at h

theorem dyadicSum_erase_of_mem_of_notMem {U : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ U)
    {x : ℝ} (hx : x ∉ oneBasedDyadicIco p.1 p.2) :
    dyadicSum U x = dyadicSum (U.erase p) x := by
  have h := dyadicSum_insert_of_notMem_of_notMem (U := U.erase p) hx
  rwa [Finset.insert_erase hp] at h

/-- Measurability of `dyadicSum U`. -/
@[fun_prop] theorem measurable_dyadicSum (U : Finset (ℤ × ℤ)) : Measurable (dyadicSum U) := by
  classical
  have h : (dyadicSum U) =
      fun x ↦ ∑ p ∈ U, if x ∈ oneBasedDyadicIco p.1 p.2 then (1 : ℕ) else 0 := by
    ext x
    simp only [dyadicSum, Finset.card_filter]
  rw [h]
  exact Finset.measurable_sum U fun p _ ↦
    Measurable.ite (measurableSet_oneBasedDyadicIco p.1 p.2) measurable_const measurable_const

/-! ### 3. Multiplicity Lower Bound (`L0`) -/

/-- If every interval in `U` is contained in `oneBasedDyadicIco I.1 I.2` and `dyadicSum U x ≥ l`
for all `x ∈ oneBasedDyadicIco I.1 I.2`, then `2 ^ l - 1 ≤ U.card`. -/
theorem card_ge_two_pow_sub_one_of_sum_indicator_ge (U : Finset (ℤ × ℤ)) (I : ℤ × ℤ) (l : ℕ)
    (hsub : ∀ p ∈ U, oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco I.1 I.2)
    (hsum : ∀ x ∈ oneBasedDyadicIco I.1 I.2, l ≤ dyadicSum U x) :
    2 ^ l - 1 ≤ U.card := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U I l with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    let I_L : ℤ × ℤ := (I.1 + 1, 2 * I.2 - 1)
    let I_R : ℤ × ℤ := (I.1 + 1, 2 * I.2)
    have hI_split : oneBasedDyadicIco I.1 I.2 =
        oneBasedDyadicIco I_L.1 I_L.2 ∪ oneBasedDyadicIco I_R.1 I_R.2 :=
      oneBasedDyadicIco_eq_even_union_odd I.1 I.2
    have hLR_disj : Disjoint (oneBasedDyadicIco I_L.1 I_L.2) (oneBasedDyadicIco I_R.1 I_R.2) :=
      disjoint_oneBasedDyadicIco_left_right I.1 I.2
    have hL_sub : oneBasedDyadicIco I_L.1 I_L.2 ⊆ oneBasedDyadicIco I.1 I.2 := by
      rw [hI_split]; exact Set.subset_union_left
    have hR_sub : oneBasedDyadicIco I_R.1 I_R.2 ⊆ oneBasedDyadicIco I.1 I.2 := by
      rw [hI_split]; exact Set.subset_union_right
    have child_assign : ∀ {V : Finset (ℤ × ℤ)} {J : ℤ × ℤ},
        (∀ p ∈ V, oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco I.1 I.2) → I ∉ V →
        J.1 = I.1 + 1 → oneBasedDyadicIco J.1 J.2 ⊆ oneBasedDyadicIco I.1 I.2 →
        ∀ x ∈ oneBasedDyadicIco J.1 J.2,
          dyadicSum V x = dyadicSum (V.filter (fun p ↦ oneBasedDyadicIco p.1 p.2 ⊆
            oneBasedDyadicIco J.1 J.2)) x := by
      intro V J hVsub hI_not hJ1 hJsub x hxJ
      simp only [dyadicSum]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hpV, hxp⟩ ↦ ⟨⟨hpV, ?_⟩, hxp⟩, fun ⟨⟨hpV, _⟩, hxp⟩ ↦ ⟨hpV, hxp⟩⟩
      have hpI : oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco I.1 I.2 := hVsub p hpV
      have hle : I.1 ≤ p.1 := le_of_oneBasedDyadicIco_subset hpI
      have hne : I.1 ≠ p.1 := fun heq ↦
        hI_not ((eq_of_le_of_oneBasedDyadicIco_subset heq.ge hpI).symm ▸ hpV)
      have hJp : J.1 ≤ p.1 := by omega
      rcases oneBasedDyadicIco_subset_or_disjoint (j₁ := J.2) (j₂ := p.2) hJp with hsub' | hdisj
      · exact hsub'
      · exact (Set.disjoint_left.mp hdisj hxp hxJ).elim
    by_cases hI : I ∈ U
    · let U' := U.erase I
      let U_L := U'.filter (fun p ↦ oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco I_L.1 I_L.2)
      let U_R := U'.filter (fun p ↦ oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco I_R.1 I_R.2)
      have hU'_sub : ∀ p ∈ U', oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco I.1 I.2 :=
        fun p hp ↦ hsub p (Finset.erase_subset I U hp)
      have hsum_L : ∀ x ∈ oneBasedDyadicIco I_L.1 I_L.2, l - 1 ≤ dyadicSum U_L x := by
        intro x hx
        have hU'_eq := child_assign hU'_sub (Finset.notMem_erase I U) rfl hL_sub x hx
        have hxI : x ∈ oneBasedDyadicIco I.1 I.2 := hL_sub hx
        have hsum_x := hsum x hxI
        rw [dyadicSum_erase_of_mem_of_mem hI hxI] at hsum_x
        change _ ≤ dyadicSum U_L x
        rw [← hU'_eq]
        exact Nat.sub_le_sub_right hsum_x 1
      have hsum_R : ∀ x ∈ oneBasedDyadicIco I_R.1 I_R.2, l - 1 ≤ dyadicSum U_R x := by
        intro x hx
        have hU'_eq := child_assign hU'_sub (Finset.notMem_erase I U) rfl hR_sub x hx
        have hxI : x ∈ oneBasedDyadicIco I.1 I.2 := hR_sub hx
        have hsum_x := hsum x hxI
        rw [dyadicSum_erase_of_mem_of_mem hI hxI] at hsum_x
        change _ ≤ dyadicSum U_R x
        rw [← hU'_eq]
        exact Nat.sub_le_sub_right hsum_x 1
      have hU'_card : U'.card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hI
      have hL_card_lt : U_L.card < n := (Finset.card_filter_le _ _).trans_lt hU'_card
      have hR_card_lt : U_R.card < n := (Finset.card_filter_le _ _).trans_lt hU'_card
      have ih_L := ih U_L.card hL_card_lt U_L I_L (l - 1)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) hsum_L rfl
      have ih_R := ih U_R.card hR_card_lt U_R I_R (l - 1)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) hsum_R rfl
      have hLR_fin_disj : Disjoint U_L U_R := by
        rw [Finset.disjoint_left]
        intro p hpL hpR
        rw [Finset.mem_filter] at hpL hpR
        obtain ⟨x, hx⟩ := oneBasedDyadicIco_nonempty p.1 p.2
        exact Set.disjoint_left.mp hLR_disj (hpL.2 hx) (hpR.2 hx)
      have h_union_le : U_L.card + U_R.card ≤ U'.card := by
        rw [← Finset.card_union_of_disjoint hLR_fin_disj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨I, hI⟩
      have hU'_eq_card : U'.card = U.card - 1 := Finset.card_erase_of_mem hI
      have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
        simp [pow_succ']
      have hpow_pos : 1 ≤ 2 ^ (l - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    · let U_L := U.filter (fun p ↦ oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco I_L.1 I_L.2)
      let U_R := U.filter (fun p ↦ oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco I_R.1 I_R.2)
      have hsum_L : ∀ x ∈ oneBasedDyadicIco I_L.1 I_L.2, l ≤ dyadicSum U_L x := by
        intro x hx
        rw [← child_assign hsub hI rfl hL_sub x hx]
        exact hsum x (hL_sub hx)
      have hsum_R : ∀ x ∈ oneBasedDyadicIco I_R.1 I_R.2, l ≤ dyadicSum U_R x := by
        intro x hx
        rw [← child_assign hsub hI rfl hR_sub x hx]
        exact hsum x (hR_sub hx)
      have hL_ne : U_L.Nonempty := by
        obtain ⟨x, hx⟩ := oneBasedDyadicIco_nonempty I_L.1 I_L.2
        have hpos : 0 < dyadicSum U_L x := lt_of_lt_of_le hl (hsum_L x hx)
        rw [dyadicSum, Finset.card_pos] at hpos
        obtain ⟨p, hp⟩ := hpos
        exact ⟨p, (Finset.mem_filter.mp hp).1⟩
      have hR_ne : U_R.Nonempty := by
        obtain ⟨x, hx⟩ := oneBasedDyadicIco_nonempty I_R.1 I_R.2
        have hpos : 0 < dyadicSum U_R x := lt_of_lt_of_le hl (hsum_R x hx)
        rw [dyadicSum, Finset.card_pos] at hpos
        obtain ⟨p, hp⟩ := hpos
        exact ⟨p, (Finset.mem_filter.mp hp).1⟩
      have hLR_fin_disj : Disjoint U_L U_R := by
        rw [Finset.disjoint_left]
        intro p hpL hpR
        rw [Finset.mem_filter] at hpL hpR
        obtain ⟨x, hx⟩ := oneBasedDyadicIco_nonempty p.1 p.2
        exact Set.disjoint_left.mp hLR_disj (hpL.2 hx) (hpR.2 hx)
      have h_union_le : U_L.card + U_R.card ≤ U.card := by
        rw [← Finset.card_union_of_disjoint hLR_fin_disj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have hL_card_lt : U_L.card < n := by
        rw [← hcard]; have := Finset.card_pos.mpr hR_ne; omega
      have hR_card_lt : U_R.card < n := by
        rw [← hcard]; have := Finset.card_pos.mpr hL_ne; omega
      have ih_L := ih U_L.card hL_card_lt U_L I_L l
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) hsum_L rfl
      have ih_R := ih U_R.card hR_card_lt U_R I_R l
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) hsum_R rfl
      omega

/-! ### 4. Stopping-Time Decomposition (`L1`) -/

private lemma measureReal_biUnion_finset_eq' {α : Type*} (S : Finset α) (f : α → Set ℝ)
    (hmeas : ∀ a ∈ S, MeasurableSet (f a)) (hf : ∀ a ∈ S, volume (f a) ≠ ⊤)
    (hdisj : (S : Set α).PairwiseDisjoint f) :
    volume.real (⋃ a ∈ S, f a) = ∑ a ∈ S, volume.real (f a) := by
  rw [measureReal_def, measure_biUnion_finset hdisj (fun a ha ↦ hmeas a ha),
    ENNReal.toReal_sum hf]
  rfl

/-- Measure bound on the saturation set `{x | dyadicSum V x = 2 * n}` for any family `V` with
`V.card ≤ 2 ^ n` and `dyadicSum V x ≤ 2 * n` everywhere. -/
theorem volume_real_dyadicSum_eq_le {n : ℕ} (hn : 1 ≤ n) (V : Finset (ℤ × ℤ))
    (hcard : V.card ≤ 2 ^ n) (hle : ∀ x, dyadicSum V x ≤ 2 * n) :
    volume.real {x : ℝ | dyadicSum V x = 2 * n} ≤
      (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real {x : ℝ | dyadicSum V x ≠ 0} := by
  classical
  let A : Set ℝ := {x : ℝ | dyadicSum V x = 2 * n}
  let B : Set ℝ := {x : ℝ | dyadicSum V x ≠ 0}
  change volume.real A ≤ (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real B
  rcases V.eq_empty_or_nonempty with rfl | hV
  · have hA : A = ∅ := by
      ext x; simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have : dyadicSum ∅ x = 0 := by simp [dyadicSum]
      omega
    rw [hA, measureReal_empty]
    positivity
  have hAB : A ⊆ B := fun x hx ↦ by
    change dyadicSum V x ≠ 0
    change dyadicSum V x = 2 * n at hx
    omega
  have hB_eq : B = ⋃ p ∈ V, oneBasedDyadicIco p.1 p.2 := by
    ext x
    simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, ne_eq, dyadicSum,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_forall, not_not]
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact Finset.measurableSet_biUnion V fun p _ ↦ measurableSet_oneBasedDyadicIco p.1 p.2
  have hB_ne_top : volume B ≠ ⊤ := by
    rw [hB_eq]
    exact (measure_biUnion_lt_top (Finset.finite_toSet V) fun p _ ↦ by
      rw [volume_oneBasedDyadicIco]; exact ENNReal.ofReal_lt_top).ne
  obtain ⟨p_min, _, hp_min⟩ := Finset.exists_min_image V (fun p ↦ p.1) hV
  let m₀ : ℤ := p_min.1 - (V.card : ℤ)
  have hB_lt : volume.real B < (2 : ℝ) ^ (-m₀) := by
    have hB_le_sum : volume.real B ≤ ∑ p ∈ V, volume.real (oneBasedDyadicIco p.1 p.2) := by
      rw [hB_eq]
      exact measureReal_biUnion_finset_le V (fun p ↦ oneBasedDyadicIco p.1 p.2)
    have hsum_le : ∑ p ∈ V, volume.real (oneBasedDyadicIco p.1 p.2) ≤
        (V.card : ℝ) * (2 : ℝ) ^ (-p_min.1) := by
      calc ∑ p ∈ V, volume.real (oneBasedDyadicIco p.1 p.2)
          = ∑ p ∈ V, (2 : ℝ) ^ (-p.1) :=
            Finset.sum_congr rfl fun p _ ↦ volume_real_oneBasedDyadicIco p.1 p.2
        _ ≤ ∑ _p ∈ V, (2 : ℝ) ^ (-p_min.1) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            exact zpow_le_zpow_right₀ (by norm_num) (by linarith [hp_min p hp])
        _ = (V.card : ℝ) * (2 : ℝ) ^ (-p_min.1) := by simp
    have hcard_lt : (V.card : ℝ) < (2 : ℝ) ^ V.card := by
      exact_mod_cast Nat.lt_two_pow_self (n := V.card)
    have hpow_eq : (2 : ℝ) ^ (-m₀) = (2 : ℝ) ^ V.card * (2 : ℝ) ^ (-p_min.1) := by
      rw [show -m₀ = (V.card : ℤ) + (-p_min.1) by simp only [m₀]; ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [hpow_eq]
    exact (hB_le_sum.trans hsum_le).trans_lt
      (mul_lt_mul_of_pos_right hcard_lt (zpow_pos two_pos _))
  have hm₀_lt : ∀ J : ℤ × ℤ, oneBasedDyadicIco J.1 J.2 ⊆ A → m₀ < J.1 := by
    intro J hJA
    have hJB : oneBasedDyadicIco J.1 J.2 ⊆ B := hJA.trans hAB
    have hvol : (2 : ℝ) ^ (-J.1) ≤ volume.real B := by
      rw [← volume_real_oneBasedDyadicIco J.1 J.2]
      exact measureReal_mono hJB hB_ne_top
    have hlt : (2 : ℝ) ^ (-J.1) < (2 : ℝ) ^ (-m₀) := hvol.trans_lt hB_lt
    have hneg : -J.1 < -m₀ :=
      (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).lt_iff_lt.mp hlt
    omega
  let V_A := V.filter (fun p ↦ oneBasedDyadicIco p.1 p.2 ⊆ A)
  have hA_cov : ∀ x ∈ A, ∃ p ∈ V_A, x ∈ oneBasedDyadicIco p.1 p.2 := by
    intro x hx
    have hpos : 0 < dyadicSum V x := by change dyadicSum V x = 2 * n at hx; omega
    rw [dyadicSum, Finset.card_pos] at hpos
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun q ↦ q.1) hpos
    rw [Finset.mem_filter] at hp
    refine ⟨p, Finset.mem_filter.mpr ⟨hp.1, fun y hy ↦ ?_⟩, hp.2⟩
    change dyadicSum V y = 2 * n
    have hsub_ge : 2 * n ≤ dyadicSum V y := by
      rw [← hx]
      refine Finset.card_le_card fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq ⊢
      have hqp : q.1 ≤ p.1 := hmax q (Finset.mem_filter.mpr hq)
      rcases oneBasedDyadicIco_subset_or_disjoint (j₁ := q.2) (j₂ := p.2) hqp with hsub' | hdisj
      · exact ⟨hq.1, hsub' hy⟩
      · exact (Set.disjoint_left.mp hdisj hp.2 hq.2).elim
    exact le_antisymm (hle y) hsub_ge
  let T : Finset (ℤ × ℤ) := V_A.biUnion fun p ↦
    ((Finset.range ((p.1 - m₀).toNat + 1)).image (fun k ↦ oneBasedDyadicAncestor k p)).filter
      (fun J ↦ oneBasedDyadicIco J.1 J.2 ⊆ A)
  let M : Finset (ℤ × ℤ) := dmaxFinset T
  have hT_sub : ∀ J ∈ T, oneBasedDyadicIco J.1 J.2 ⊆ A := by
    intro J hJ
    rw [Finset.mem_biUnion] at hJ
    obtain ⟨p, _, hJ'⟩ := hJ
    exact (Finset.mem_filter.mp hJ').2
  have hA_eq_M : A = ⋃ J ∈ M, oneBasedDyadicIco J.1 J.2 := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨J, hJM, hxJ⟩ ↦ hT_sub J (dmaxFinset_subset T hJM) hxJ⟩
    obtain ⟨p, hpVA, hxp⟩ := hA_cov x hx
    have hpA : oneBasedDyadicIco p.1 p.2 ⊆ A := (Finset.mem_filter.mp hpVA).2
    have hpT : p ∈ T := by
      rw [Finset.mem_biUnion]
      refine ⟨p, hpVA, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, ?_, rfl⟩, hpA⟩⟩
      exact Finset.mem_range.mpr (Nat.zero_lt_succ _)
    obtain ⟨J, hJM, hpJ⟩ := exists_mem_dmaxFinset_superset T hpT
    exact ⟨J, hJM, hpJ hxp⟩
  have hA_vol : volume.real A = ∑ J ∈ M, volume.real (oneBasedDyadicIco J.1 J.2) := by
    rw [hA_eq_M]
    exact measureReal_biUnion_finset_eq' M (fun J ↦ oneBasedDyadicIco J.1 J.2)
      (fun J _ ↦ measurableSet_oneBasedDyadicIco J.1 J.2)
      (fun J _ ↦ by rw [volume_oneBasedDyadicIco]; exact ENNReal.ofReal_ne_top)
      (pairwiseDisjoint_dmaxFinset T)
  let above (J : ℤ × ℤ) : Finset (ℤ × ℤ) :=
    V.filter (fun p ↦ oneBasedDyadicIco J.1 J.2 ⊂ oneBasedDyadicIco p.1 p.2)
  let below (J : ℤ × ℤ) : Finset (ℤ × ℤ) :=
    V.filter (fun p ↦ oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco J.1 J.2)
  have habove_lt : ∀ J ∈ M, (above J).card < 2 * n := by
    intro J hJM
    have hJT : J ∈ T := dmaxFinset_subset T hJM
    by_contra hge
    push Not at hge
    let P := oneBasedDyadicParent J
    have hP_sub : oneBasedDyadicIco P.1 P.2 ⊆ A := by
      intro y hy
      change dyadicSum V y = 2 * n
      have hy_ge : 2 * n ≤ dyadicSum V y := by
        refine hge.trans (Finset.card_le_card fun p hp ↦ ?_)
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, oneBasedDyadicIco_parent_subset_of_ssubset hp.2 hy⟩
      exact le_antisymm (hle y) hy_ge
    have hm₀_P : m₀ < P.1 := hm₀_lt P hP_sub
    rw [Finset.mem_biUnion] at hJT
    obtain ⟨p, hpVA, hJ'⟩ := hJT
    rw [Finset.mem_filter, Finset.mem_image] at hJ'
    obtain ⟨⟨k, hk, rfl⟩, _⟩ := hJ'
    have hP_anc : P = oneBasedDyadicAncestor (k + 1) p := (oneBasedDyadicAncestor_succ k p).symm
    have hk1 : k + 1 < (p.1 - m₀).toNat + 1 := by
      have hP1 : P.1 = p.1 - (k + 1 : ℕ) := by rw [hP_anc, oneBasedDyadicAncestor_fst]
      omega
    have hPT : P ∈ T := by
      rw [Finset.mem_biUnion]
      refine ⟨p, hpVA, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk1, hP_anc.symm⟩, hP_sub⟩⟩
    have hJP : oneBasedDyadicIco (oneBasedDyadicAncestor k p).1 (oneBasedDyadicAncestor k p).2 ⊆
        oneBasedDyadicIco P.1 P.2 := oneBasedDyadicIco_subset_parent _
    have hEq := (mem_dmaxFinset.mp hJM).2 P hPT hJP
    have h1 := congrArg Prod.fst hEq
    dsimp only [P] at h1
    rw [oneBasedDyadicParent, oneBasedDyadicAncestor_fst] at h1
    omega
  have hvol_above : ∀ J ∈ M,
      (2 : ℝ) ^ (above J).card * volume.real (oneBasedDyadicIco J.1 J.2) ≤ volume.real B := by
    intro J hJM
    have hJA : oneBasedDyadicIco J.1 J.2 ⊆ A := hT_sub J (dmaxFinset_subset T hJM)
    rcases Nat.eq_zero_or_pos (above J).card with h0 | hpos
    · rw [h0, pow_zero, one_mul]
      exact measureReal_mono (hJA.trans hAB) hB_ne_top
    · have hne_ab : (above J).Nonempty := Finset.card_pos.mp hpos
      obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
        Finset.exists_min_image (above J) (fun p ↦ p.1) hne_ab
      have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ p.1) (above J) := by
        intro p hp q hq hpq
        rw [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
        rcases oneBasedDyadicIco_nested_or_disjoint p q with hsub | hsub | hdisj
        · exact eq_of_le_of_oneBasedDyadicIco_subset (le_of_eq hpq) hsub
        · exact (eq_of_le_of_oneBasedDyadicIco_subset (le_of_eq hpq.symm) hsub).symm
        · exfalso
          obtain ⟨x, hx⟩ := oneBasedDyadicIco_nonempty J.1 J.2
          exact Set.disjoint_left.mp hdisj (hp.2.subset hx) (hq.2.subset hx)
      have hcard_le : (above J).card ≤ (J.1 - p_min.1).toNat := by
        rw [← Finset.card_image_of_injOn hinj]
        refine (Finset.card_le_card (t := Finset.Ico p_min.1 J.1) fun m hm ↦ ?_).trans_eq
          (Int.card_Ico p_min.1 J.1)
        rw [Finset.mem_image] at hm
        obtain ⟨p, hp, rfl⟩ := hm
        rw [Finset.mem_Ico]
        refine ⟨hp_min p hp, ?_⟩
        have hssub := (Finset.mem_filter.mp hp).2
        have hle := le_of_oneBasedDyadicIco_subset hssub.subset
        have hne : p.1 ≠ J.1 := fun heq ↦
          hssub.ne (congrArg (fun r : ℤ × ℤ ↦ oneBasedDyadicIco r.1 r.2)
            (eq_of_le_of_oneBasedDyadicIco_subset heq.symm.le hssub.subset))
        omega
      have hp_min_lt : p_min.1 < J.1 := by
        have hssub := (Finset.mem_filter.mp hp_min_mem).2
        have hle := le_of_oneBasedDyadicIco_subset hssub.subset
        have hne : p_min.1 ≠ J.1 := fun heq ↦
          hssub.ne (congrArg (fun r : ℤ × ℤ ↦ oneBasedDyadicIco r.1 r.2)
            (eq_of_le_of_oneBasedDyadicIco_subset heq.symm.le hssub.subset))
        omega
      have hpow_le : (2 : ℝ) ^ (above J).card * (2 : ℝ) ^ (-J.1) ≤ (2 : ℝ) ^ (-p_min.1) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hp_min_V : p_min ∈ V := (Finset.mem_filter.mp hp_min_mem).1
      have hp_min_B : oneBasedDyadicIco p_min.1 p_min.2 ⊆ B := by
        intro x hx; rw [hB_eq]; exact Set.mem_biUnion hp_min_V hx
      rw [volume_real_oneBasedDyadicIco]
      calc (2 : ℝ) ^ (above J).card * (2 : ℝ) ^ (-J.1)
          ≤ (2 : ℝ) ^ (-p_min.1) := hpow_le
        _ = volume.real (oneBasedDyadicIco p_min.1 p_min.2) :=
            (volume_real_oneBasedDyadicIco p_min.1 p_min.2).symm
        _ ≤ volume.real B := measureReal_mono hp_min_B hB_ne_top
  have hbelow_card : ∀ J ∈ M, 2 ^ (2 * n - (above J).card - 1) ≤ (below J).card := by
    intro J hJM
    have hJA : oneBasedDyadicIco J.1 J.2 ⊆ A := hT_sub J (dmaxFinset_subset T hJM)
    have hsum_below : ∀ x ∈ oneBasedDyadicIco J.1 J.2,
        2 * n - (above J).card ≤ dyadicSum (below J) x := by
      intro x hxJ
      have hxA : dyadicSum V x = 2 * n := hJA hxJ
      have hsplit : V.filter (fun p ↦ x ∈ oneBasedDyadicIco p.1 p.2) =
          (below J).filter (fun p ↦ x ∈ oneBasedDyadicIco p.1 p.2) ∪ above J := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, below, above]
        refine ⟨fun ⟨hpV, hxp⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases oneBasedDyadicIco_nested_or_disjoint p J with h1 | h2 | hdisj
          · exact Or.inl ⟨⟨hpV, h1⟩, hxp⟩
          · by_cases heq : oneBasedDyadicIco p.1 p.2 = oneBasedDyadicIco J.1 J.2
            · exact Or.inl ⟨⟨hpV, heq.subset⟩, hxp⟩
            · exact Or.inr ⟨hpV, ⟨h2, fun h' ↦ heq (Set.Subset.antisymm h' h2)⟩⟩
          · exact (Set.disjoint_left.mp hdisj hxp hxJ).elim
        · rcases h with ⟨⟨hpV, _⟩, hxp⟩ | ⟨hpV, hssub⟩
          · exact ⟨hpV, hxp⟩
          · exact ⟨hpV, hssub.subset hxJ⟩
      have hdisj_ab : Disjoint ((below J).filter (fun p ↦ x ∈ oneBasedDyadicIco p.1 p.2))
          (above J) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_filter] at hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1.1).2
        exact hp2.2.ne (Set.Subset.antisymm hp2.2.subset h1)
      have hcard_eq := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint hdisj_ab] at hcard_eq
      change dyadicSum V x = dyadicSum (below J) x + (above J).card at hcard_eq
      omega
    have hL0 := card_ge_two_pow_sub_one_of_sum_indicator_ge (below J) J
      (2 * n - (above J).card) (fun p hp ↦ (Finset.mem_filter.mp hp).2) hsum_below
    have hl_pos : 1 ≤ 2 * n - (above J).card := by have := habove_lt J hJM; omega
    have hpow_ge : 2 ^ (2 * n - (above J).card - 1) ≤ 2 ^ (2 * n - (above J).card) - 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * n - (above J).card ≠ 0)
      rw [hk, Nat.succ_sub_one, pow_succ']
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    exact hpow_ge.trans hL0
  have hbelow_disj : (M : Set (ℤ × ℤ)).PairwiseDisjoint below := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    rw [Finset.mem_coe] at hJ₁ hJ₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_filter] at hp₁ hp₂
    obtain ⟨x, hx⟩ := oneBasedDyadicIco_nonempty p.1 p.2
    exact Set.disjoint_left.mp (pairwiseDisjoint_dmaxFinset T hJ₁ hJ₂ hne) (hp₁.2 hx) (hp₂.2 hx)
  have hsum_below_le : ∑ J ∈ M, 2 ^ (2 * n - (above J).card - 1) ≤ 2 ^ n := by
    calc ∑ J ∈ M, 2 ^ (2 * n - (above J).card - 1)
        ≤ ∑ J ∈ M, (below J).card := Finset.sum_le_sum fun J hJ ↦ hbelow_card J hJ
      _ = (M.biUnion below).card := (Finset.card_biUnion hbelow_disj).symm
      _ ≤ V.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun J _ ↦
          Finset.filter_subset _ _)
      _ ≤ 2 ^ n := hcard
  have hsum_inv_le : ∑ J ∈ M, ((2 : ℝ) ^ (above J).card)⁻¹ ≤ (2 : ℝ) ^ (1 - (n : ℤ)) := by
    have hnat_real : ∑ J ∈ M, (2 : ℝ) ^ (2 * n - (above J).card - 1) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast hsum_below_le
    have hterm : ∀ J ∈ M,
        ((2 : ℝ) ^ (above J).card)⁻¹ =
          (2 : ℝ) ^ (1 - (2 * (n : ℤ))) * (2 : ℝ) ^ (2 * n - (above J).card - 1) := by
      intro J hJM
      have hlt := habove_lt J hJM
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    calc (2 : ℝ) ^ (1 - 2 * (n : ℤ)) * ∑ J ∈ M, (2 : ℝ) ^ (2 * n - (above J).card - 1)
        ≤ (2 : ℝ) ^ (1 - 2 * (n : ℤ)) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hnat_real (zpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ (1 - (n : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
  calc volume.real A
      = ∑ J ∈ M, volume.real (oneBasedDyadicIco J.1 J.2) := hA_vol
    _ ≤ ∑ J ∈ M, ((2 : ℝ) ^ (above J).card)⁻¹ * volume.real B := by
        refine Finset.sum_le_sum fun J hJ ↦ ?_
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (above J).card := pow_pos zero_lt_two _
        rw [inv_mul_eq_div, le_div_iff₀' hpos]
        exact hvol_above J hJ
    _ = (∑ J ∈ M, ((2 : ℝ) ^ (above J).card)⁻¹) * volume.real B := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real B :=
        mul_le_mul_of_nonneg_right hsum_inv_le measureReal_nonneg

private noncomputable def greedySelect (n : ℕ) :
    List (ℤ × ℤ) → Finset (ℤ × ℤ) → Finset (ℤ × ℤ)
  | [], acc => acc
  | p :: rest, acc =>
      if dyadicSum acc (oneBasedDyadicMidpoint p.1 p.2) < 2 * n then
        greedySelect n rest (insert p acc)
      else
        greedySelect n rest acc

private lemma dyadicSum_eq_midpoint_of_le {acc : Finset (ℤ × ℤ)} {p : ℤ × ℤ}
    (hle : ∀ a ∈ acc, a.1 ≤ p.1) {x : ℝ} (hx : x ∈ oneBasedDyadicIco p.1 p.2) :
    dyadicSum acc x = dyadicSum acc (oneBasedDyadicMidpoint p.1 p.2) := by
  classical
  simp only [dyadicSum]
  congr 1
  ext a
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro ha
  rcases oneBasedDyadicIco_subset_or_disjoint (j₁ := a.2) (j₂ := p.2) (hle a ha) with
      hsub | hdisj
  · simp [hsub hx, hsub (oneBasedDyadicMidpoint_mem p.1 p.2)]
  · have h1 : x ∉ oneBasedDyadicIco a.1 a.2 := Set.disjoint_left.mp hdisj hx
    have h2 : oneBasedDyadicMidpoint p.1 p.2 ∉ oneBasedDyadicIco a.1 a.2 :=
      Set.disjoint_left.mp hdisj (oneBasedDyadicMidpoint_mem p.1 p.2)
    simp [h1, h2]

private lemma greedySelect_spec (n : ℕ) (rest : List (ℤ × ℤ)) (acc : Finset (ℤ × ℤ))
    (hnodup : rest.Nodup) (hdisj : ∀ a ∈ acc, a ∉ rest)
    (hord_acc : ∀ a ∈ acc, ∀ p ∈ rest, a.1 ≤ p.1)
    (hord_rest : rest.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (hbound : ∀ x, dyadicSum acc x ≤ 2 * n) :
    let res := greedySelect n rest acc
    acc ⊆ res ∧
      res ⊆ acc ∪ rest.toFinset ∧
      (∀ x, dyadicSum res x ≤ 2 * n) ∧
      (∀ p ∈ rest, p ∉ res →
        (∀ x ∈ oneBasedDyadicIco p.1 p.2, dyadicSum res x = 2 * n) ∧
        (∀ q ∈ res, (oneBasedDyadicIco p.1 p.2 ∩ oneBasedDyadicIco q.1 q.2).Nonempty →
          q.1 ≤ p.1)) ∧
      (∀ r ∈ res, r ∈ rest →
        (∃ x₀ ∈ oneBasedDyadicIco r.1 r.2,
          dyadicSum res x₀ = 2 * n ∧
          ∀ s ∈ res, x₀ ∈ oneBasedDyadicIco s.1 s.2 → s.1 ≤ r.1) →
        ∀ q ∈ res, oneBasedDyadicIco q.1 q.2 ⊆ oneBasedDyadicIco r.1 r.2 → q = r) := by
  induction rest generalizing acc with
  | nil =>
    simp [greedySelect, hbound]
  | cons p rest ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.pairwise_cons] at hord_rest
    have hdisj' : ∀ a ∈ acc, a ∉ rest := fun a ha hmem ↦ hdisj a ha (List.mem_cons_of_mem p hmem)
    have hord_acc' : ∀ a ∈ acc, ∀ q ∈ rest, a.1 ≤ q.1 :=
      fun a ha q hq ↦ hord_acc a ha q (List.mem_cons_of_mem p hq)
    by_cases hlt : dyadicSum acc (oneBasedDyadicMidpoint p.1 p.2) < 2 * n
    · have hp_not_acc : p ∉ acc := fun h ↦ hdisj p h List.mem_cons_self
      have hdisj_ins : ∀ a ∈ insert p acc, a ∉ rest := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hnodup.1
        · exact hdisj' a ha
      have hord_ins : ∀ a ∈ insert p acc, ∀ q ∈ rest, a.1 ≤ q.1 := by
        intro a ha q hq
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hord_rest.1 q hq
        · exact hord_acc' a ha q hq
      have hbound_ins : ∀ x, dyadicSum (insert p acc) x ≤ 2 * n := by
        intro x
        by_cases hx : x ∈ oneBasedDyadicIco p.1 p.2
        · rw [dyadicSum_insert_of_notMem_of_mem hp_not_acc hx]
          have hconst := dyadicSum_eq_midpoint_of_le
            (fun a ha ↦ hord_acc a ha p List.mem_cons_self) hx
          omega
        · rw [dyadicSum_insert_of_notMem_of_notMem hx]
          exact hbound x
      obtain ⟨hsub1, hsub2, hbd, hrej, hmin⟩ :=
        ih (insert p acc) hnodup.2 hdisj_ins hord_ins hord_rest.2 hbound_ins
      have hres_eq : greedySelect n (p :: rest) acc = greedySelect n rest (insert p acc) := by
        simp [greedySelect, hlt]
      dsimp only at hsub1 hsub2 hbd hrej hmin ⊢
      rw [hres_eq]
      refine ⟨(Finset.subset_insert p acc).trans hsub1, ?_, hbd, ?_, ?_⟩
      · refine hsub2.trans ?_
        intro q hq
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hq ⊢
        rcases hq with (rfl | hq) | hq
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hq
        · exact Or.inr (Or.inr hq)
      · intro q hq hq_not
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact (hq_not (hsub1 (Finset.mem_insert_self q acc))).elim
        · exact hrej q hq hq_not
      · intro r hr_res hr_mem ⟨x₀, hx₀r, hx₀_sum, hx₀_max⟩ q hq_res hqr
        rw [List.mem_cons] at hr_mem
        rcases hr_mem with rfl | hr_rest
        · set greedy_res := greedySelect n rest (insert r acc)
          have hconst_x₀ : dyadicSum (insert r acc) x₀ = dyadicSum greedy_res x₀ := by
            classical
            have hfilt : (insert r acc).filter (fun s ↦ x₀ ∈ oneBasedDyadicIco s.1 s.2) =
                greedy_res.filter (fun s ↦ x₀ ∈ oneBasedDyadicIco s.1 s.2) := by
              ext s
              simp only [Finset.mem_filter]
              refine ⟨fun ⟨hs, hxs⟩ ↦ ⟨hsub1 hs, hxs⟩, fun ⟨hs, hxs⟩ ↦ ⟨?_, hxs⟩⟩
              by_contra hs_not
              have hs_rest : s ∈ rest := by
                have := hsub2 hs
                rw [Finset.mem_union, List.mem_toFinset] at this
                exact this.resolve_left hs_not
              have hle1 : r.1 ≤ s.1 := hord_rest.1 s hs_rest
              have hle2 : s.1 ≤ r.1 := hx₀_max s hs hxs
              have heq_s : s = r := by
                have hle_eq : s.1 = r.1 := le_antisymm hle2 hle1
                rcases oneBasedDyadicIco_subset_or_disjoint (j₁ := r.2) (j₂ := s.2) hle_eq.ge with
                    hsub_sr | hdisj_sr
                · exact eq_of_le_of_oneBasedDyadicIco_subset hle_eq.le hsub_sr
                · exact (Set.disjoint_left.mp hdisj_sr hxs hx₀r).elim
              exact hs_not (heq_s ▸ Finset.mem_insert_self r acc)
            simp only [dyadicSum, hfilt]
          have hall_2n : ∀ y ∈ oneBasedDyadicIco r.1 r.2,
              dyadicSum (insert r acc) y = 2 * n := by
            intro y hy
            have h1 := dyadicSum_eq_midpoint_of_le (fun a ha ↦ by
              rcases Finset.mem_insert.mp ha with rfl | ha
              · exact le_rfl
              · exact hord_acc a ha r List.mem_cons_self) hy
            have h2 := dyadicSum_eq_midpoint_of_le (fun a ha ↦ by
              rcases Finset.mem_insert.mp ha with rfl | ha
              · exact le_rfl
              · exact hord_acc a ha r List.mem_cons_self) hx₀r
            rw [h1, ← h2, hconst_x₀, hx₀_sum]
          have hq_in_ins : q ∈ insert r acc := by
            by_contra hq_not
            obtain ⟨y, hy⟩ := oneBasedDyadicIco_nonempty q.1 q.2
            have hyr : y ∈ oneBasedDyadicIco r.1 r.2 := hqr hy
            have hsum_ins := hall_2n y hyr
            have h_ins_erase : insert q (insert r acc) ⊆ greedy_res :=
              Finset.insert_subset_iff.mpr ⟨hq_res, hsub1⟩
            have hge : dyadicSum (insert q (insert r acc)) y ≤ dyadicSum greedy_res y :=
              dyadicSum_mono h_ins_erase y
            rw [dyadicSum_insert_of_notMem_of_mem hq_not hy, hsum_ins] at hge
            have hle_bd := hbd y
            omega
          rcases Finset.mem_insert.mp hq_in_ins with rfl | hq_acc
          · rfl
          · exact eq_of_le_of_oneBasedDyadicIco_subset
              (hord_acc q hq_acc r List.mem_cons_self) hqr
        · exact hmin r hr_res hr_rest ⟨x₀, hx₀r, hx₀_sum, hx₀_max⟩ q hq_res hqr
    · have hconst_all : ∀ x ∈ oneBasedDyadicIco p.1 p.2, dyadicSum acc x = 2 * n := by
        intro x hx
        rw [dyadicSum_eq_midpoint_of_le (fun a ha ↦ hord_acc a ha p List.mem_cons_self) hx]
        have hle_mid := hbound (oneBasedDyadicMidpoint p.1 p.2)
        omega
      obtain ⟨hsub1, hsub2, hbd, hrej, hmin⟩ :=
        ih acc hnodup.2 hdisj' hord_acc' hord_rest.2 hbound
      have hres_eq : greedySelect n (p :: rest) acc = greedySelect n rest acc := by
        simp [greedySelect, hlt]
      dsimp only at hsub1 hsub2 hbd hrej hmin ⊢
      rw [hres_eq]
      refine ⟨hsub1, hsub2.trans (Finset.union_subset_union_right ?_), hbd, ?_, ?_⟩
      · intro x hx
        rw [List.mem_toFinset] at hx ⊢
        exact List.mem_cons_of_mem p hx
      · intro q hq hq_not
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · refine ⟨fun x hx ↦ le_antisymm (hbd x) ?_, fun r hr ⟨y, hyq, hyr⟩ ↦ ?_⟩
          · rw [← hconst_all x hx]; exact dyadicSum_mono hsub1 x
          · have hr_acc : r ∈ acc := by
              by_contra hr_not
              have hsub_ins : insert r acc ⊆ greedySelect n rest acc :=
                Finset.insert_subset_iff.mpr ⟨hr, hsub1⟩
              have hge : dyadicSum (insert r acc) y ≤ dyadicSum (greedySelect n rest acc) y :=
                dyadicSum_mono hsub_ins y
              rw [dyadicSum_insert_of_notMem_of_mem hr_not hyr, hconst_all y hyq] at hge
              have hle_bd := hbd y
              omega
            exact hord_acc r hr_acc q List.mem_cons_self
        · exact hrej q hq hq_not
      · intro r hr_res hr_mem ⟨x₀, hx₀r, hx₀_sum, hx₀_max⟩ q hq_res hqr
        rw [List.mem_cons] at hr_mem
        rcases hr_mem with rfl | hr_rest
        · exact (hnodup.1 ((List.mem_toFinset.mp
            ((Finset.mem_union.mp (hsub2 hr_res)).resolve_left
              (fun h ↦ hdisj r h List.mem_cons_self))))).elim
        · exact hmin r hr_res hr_rest ⟨x₀, hx₀r, hx₀_sum, hx₀_max⟩ q hq_res hqr

/-- **Stopping-time decomposition**: Any finite family `U` with `U.card ≤ 2 ^ n`
(`1 ≤ n`) partitions into disjoint `U'` and `U''` with `U'' ⋐ U'`, `dyadicSum U' ≤ 2 * n`,
`dyadicSum U' = 2 * n` on every interval of `U''`, and
`|{dyadicSum U' = 2 * n}| ≤ 2 ^ (1 - n) * |{dyadicSum U' ≠ 0}|`. -/
theorem exists_dyadic_stopping_decomp {n : ℕ} (hn : 1 ≤ n) (U : Finset (ℤ × ℤ))
    (hcard : U.card ≤ 2 ^ n) :
    ∃ U' U'' : Finset (ℤ × ℤ),
      Disjoint U' U'' ∧
      U' ∪ U'' = U ∧
      DyadicRefines U'' U' ∧
      (∀ x : ℝ, dyadicSum U' x ≤ 2 * n) ∧
      (∀ p ∈ U'', ∀ x ∈ oneBasedDyadicIco p.1 p.2, dyadicSum U' x = 2 * n) ∧
      volume.real {x : ℝ | dyadicSum U' x = 2 * n} ≤
        (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real {x : ℝ | dyadicSum U' x ≠ 0} := by
  classical
  let L_lex : List (ℤ ×ₗ ℤ) := (U.image toLex).sort (· ≤ ·)
  let L : List (ℤ × ℤ) := L_lex.map ofLex
  have hL_nodup : L.Nodup :=
    (Finset.sort_nodup (U.image toLex) (· ≤ ·)).map (fun _ _ h ↦ (Equiv.injective ofLex) h)
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ U := fun p ↦ by
    simp only [L, L_lex, List.mem_map, Finset.mem_sort, Finset.mem_image]
    exact ⟨fun ⟨x, ⟨q, hq, hqx⟩, hx⟩ ↦ by subst hx; subst hqx; exact hq,
      fun hp ↦ ⟨toLex p, ⟨p, hp, rfl⟩, rfl⟩⟩
  have hL_pair : L.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    have hsorted : L_lex.Pairwise (· ≤ ·) := Finset.pairwise_sort (U.image toLex) (· ≤ ·)
    rw [List.pairwise_map]
    refine hsorted.imp fun {a b} hab ↦ ?_
    rcases Prod.Lex.le_iff.mp hab with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  let U' : Finset (ℤ × ℤ) := greedySelect n L ∅
  let U'' : Finset (ℤ × ℤ) := U \ U'
  obtain ⟨_, hsub2, hbd, hrej, hmin⟩ := greedySelect_spec n L ∅ hL_nodup
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    hL_pair (fun _ ↦ by simp [dyadicSum])
  have hU'_sub : U' ⊆ U := by
    intro p hp
    have := hsub2 hp
    rw [Finset.empty_union, List.mem_toFinset] at this
    exact (hL_mem p).mp this
  refine ⟨U', U'', disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hU'_sub,
    ?_, hbd, ?_, ?_⟩
  · intro p hp
    have hpU : p ∈ U := Finset.sdiff_subset hp
    have hp_not : p ∉ U' := (Finset.mem_sdiff.mp hp).2
    have hsum_mid : dyadicSum U' (oneBasedDyadicMidpoint p.1 p.2) = 2 * n :=
      (hrej p ((hL_mem p).mpr hpU) hp_not).1 (oneBasedDyadicMidpoint p.1 p.2)
        (oneBasedDyadicMidpoint_mem p.1 p.2)
    have hpos : 0 < dyadicSum U' (oneBasedDyadicMidpoint p.1 p.2) := by omega
    rw [dyadicSum, Finset.card_pos] at hpos
    obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image _ (fun s ↦ s.1) hpos
    rw [Finset.mem_filter] at hr_mem
    have hr_le : r.1 ≤ p.1 := (hrej p ((hL_mem p).mpr hpU) hp_not).2 r hr_mem.1
      ⟨oneBasedDyadicMidpoint p.1 p.2, oneBasedDyadicMidpoint_mem p.1 p.2, hr_mem.2⟩
    have hpr_sub : oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco r.1 r.2 := by
      rcases oneBasedDyadicIco_subset_or_disjoint (j₁ := r.2) (j₂ := p.2) hr_le with hsub | hdisj
      · exact hsub
      · exact (Set.disjoint_left.mp hdisj (oneBasedDyadicMidpoint_mem p.1 p.2) hr_mem.2).elim
    refine ⟨r, mem_dminFinset.mpr ⟨hr_mem.1, ?_⟩, hpr_sub⟩
    exact hmin r hr_mem.1 ((hL_mem r).mpr (hU'_sub hr_mem.1))
      ⟨oneBasedDyadicMidpoint p.1 p.2, hr_mem.2, hsum_mid,
        fun s hs hxs ↦ hr_max s (Finset.mem_filter.mpr ⟨hs, hxs⟩)⟩
  · intro p hp x hx
    have hpU : p ∈ U := Finset.sdiff_subset hp
    have hp_not : p ∉ U' := (Finset.mem_sdiff.mp hp).2
    exact (hrej p ((hL_mem p).mpr hpU) hp_not).1 x hx
  · exact volume_real_dyadicSum_eq_le hn U' ((Finset.card_le_card hU'_sub).trans hcard) hbd

private lemma volume_real_dyadicSum_inter_dmin_le {n : ℕ} (hn : 1 ≤ n)
    (U_prev U_cur : Finset (ℤ × ℤ)) (hcur_card : U_cur.card ≤ 2 ^ n)
    (href : DyadicRefines U_cur U_prev) (hbd : ∀ x : ℝ, dyadicSum U_cur x ≤ 2 * n)
    {J : ℤ × ℤ} (hJ : J ∈ dminFinset U_prev) :
    volume.real ({x : ℝ | dyadicSum U_cur x = 2 * n} ∩ oneBasedDyadicIco J.1 J.2) ≤
      (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real (oneBasedDyadicIco J.1 J.2) := by
  classical
  let V_J : Finset (ℤ × ℤ) :=
    U_cur.filter (fun p ↦ oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco J.1 J.2)
  have hVJ_sub : V_J ⊆ U_cur := Finset.filter_subset _ _
  have hVJ_card : V_J.card ≤ 2 ^ n := (Finset.card_le_card hVJ_sub).trans hcur_card
  have hVJ_bd : ∀ x : ℝ, dyadicSum V_J x ≤ 2 * n := fun x ↦ by
    have hle : dyadicSum V_J x ≤ dyadicSum U_cur x := by
      rw [dyadicSum_def, dyadicSum_def]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hVJ_sub)
    exact hle.trans (hbd x)
  have hJ_ne_top : volume (oneBasedDyadicIco J.1 J.2) ≠ ⊤ := by
    rw [volume_oneBasedDyadicIco]; exact ENNReal.ofReal_ne_top
  have hsupp_sub : {x : ℝ | dyadicSum V_J x ≠ 0} ⊆ oneBasedDyadicIco J.1 J.2 := by
    intro x hx
    change dyadicSum V_J x ≠ 0 at hx
    rw [dyadicSum_def, Finset.card_ne_zero, Finset.filter_nonempty_iff] at hx
    obtain ⟨p, hpVJ, hxp⟩ := hx
    exact (Finset.mem_filter.mp hpVJ).2 hxp
  have hsat_sub :
      {x : ℝ | dyadicSum U_cur x = 2 * n} ∩ oneBasedDyadicIco J.1 J.2 ⊆
        {x : ℝ | dyadicSum V_J x = 2 * n} := by
    rintro x ⟨hsum, hxJ⟩
    change dyadicSum V_J x = 2 * n
    have hfilt_eq :
        V_J.filter (fun p ↦ x ∈ oneBasedDyadicIco p.1 p.2) =
          U_cur.filter (fun p ↦ x ∈ oneBasedDyadicIco p.1 p.2) := by
      ext p
      simp only [V_J, Finset.mem_filter]
      refine ⟨fun ⟨⟨hp, _⟩, hxp⟩ ↦ ⟨hp, hxp⟩, fun ⟨hp, hxp⟩ ↦ ⟨⟨hp, ?_⟩, hxp⟩⟩
      obtain ⟨J', hJ', hpJ'⟩ := href p hp
      have hJJ' : J' = J := by
        by_contra hne
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_dminFinset U_prev hJ' hJ hne) (hpJ' hxp) hxJ
      rwa [← hJJ']
    rw [dyadicSum_def, hfilt_eq, ← dyadicSum_def]
    exact hsum
  have hsat_ne_top : volume {x : ℝ | dyadicSum V_J x = 2 * n} ≠ ⊤ := by
    refine ne_top_of_le_ne_top hJ_ne_top (measure_mono fun x hx ↦ hsupp_sub ?_)
    change dyadicSum V_J x ≠ 0
    change dyadicSum V_J x = 2 * n at hx
    omega
  calc
    volume.real ({x : ℝ | dyadicSum U_cur x = 2 * n} ∩ oneBasedDyadicIco J.1 J.2)
        ≤ volume.real {x : ℝ | dyadicSum V_J x = 2 * n} :=
          measureReal_mono hsat_sub hsat_ne_top
    _ ≤ (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real {x : ℝ | dyadicSum V_J x ≠ 0} :=
          volume_real_dyadicSum_eq_le hn V_J hVJ_card hVJ_bd
    _ ≤ (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real (oneBasedDyadicIco J.1 J.2) :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsupp_sub hJ_ne_top)
            (zpow_nonneg zero_le_two _)

/-- **Iterated stopping-time layering**: Any finite family `U` with `U.card ≤ 2 ^ n` (`1 ≤ n`)
partitions into `L ≤ U.card` pairwise disjoint nonempty subfamilies `U_ 0, ..., U_ (L-1)`
satisfying refinement `U_ j ⋐ U_ i` (`i < j`), bounded overlap `dyadicSum (U_ k) ≤ 2 * n`,
saturation `dyadicSum (U_ i) = 2 * n` on every interval of `U_ j` (`i < j`), global measure decay
`|{dyadicSum (U_ k) = 2 * n}| ≤ 2 ^ (1 - n) * |{dyadicSum (U_ k) ≠ 0}|`, and localized measure
decay `|{dyadicSum (U_ k) = 2 * n} ∩ J| ≤ 2 ^ (1 - n) * |J|` on every minimal interval `J` of
layer `k - 1` (`0 < k`). -/
theorem exists_dyadic_layered_decomp {n : ℕ} (hn : 1 ≤ n) (U : Finset (ℤ × ℤ))
    (hcard : U.card ≤ 2 ^ n) :
    ∃ (L : ℕ) (U_ : Fin L → Finset (ℤ × ℤ)),
      L ≤ U.card ∧
      (∀ k : Fin L, (U_ k).Nonempty) ∧
      (∀ i j : Fin L, i ≠ j → Disjoint (U_ i) (U_ j)) ∧
      Finset.univ.biUnion U_ = U ∧
      (∀ i j : Fin L, i < j → DyadicRefines (U_ j) (U_ i)) ∧
      (∀ k : Fin L, ∀ x : ℝ, dyadicSum (U_ k) x ≤ 2 * n) ∧
      (∀ i j : Fin L, i < j →
        ∀ p ∈ U_ j, ∀ x ∈ oneBasedDyadicIco p.1 p.2, dyadicSum (U_ i) x = 2 * n) ∧
      (∀ k : Fin L, volume.real {x : ℝ | dyadicSum (U_ k) x = 2 * n} ≤
        (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real {x : ℝ | dyadicSum (U_ k) x ≠ 0}) ∧
      (∀ (k : Fin L), 0 < k.1 → ∀ J ∈ dminFinset (U_ ⟨k.1 - 1, by omega⟩),
        volume.real ({x : ℝ | dyadicSum (U_ k) x = 2 * n} ∩ oneBasedDyadicIco J.1 J.2) ≤
          (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real (oneBasedDyadicIco J.1 J.2)) := by
  classical
  induction hUcard : U.card using Nat.strong_induction_on generalizing U with
  | _ m ih =>
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · refine ⟨0, Fin.elim0, Nat.zero_le _, fun k ↦ k.elim0, fun i ↦ i.elim0, by simp,
        fun i ↦ i.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
    obtain ⟨U', U'', hdisj, hunion, href, hbd, hsat, hvol⟩ :=
      exists_dyadic_stopping_decomp hn U hcard
    have hU'_ne : U'.Nonempty := by
      by_contra hU'_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hU'_empty
      rw [hU'_empty, Finset.empty_union] at hunion
      obtain ⟨p, hp⟩ := hUne
      rw [← hunion] at hp
      have hsat_p := hsat p hp (oneBasedDyadicMidpoint p.1 p.2) (oneBasedDyadicMidpoint_mem p.1 p.2)
      rw [hU'_empty] at hsat_p
      have : dyadicSum ∅ (oneBasedDyadicMidpoint p.1 p.2) = 0 := by simp [dyadicSum]
      omega
    have hU''_sub : U'' ⊆ U := hunion ▸ Finset.subset_union_right
    have hU''_lt : U''.card < m := by
      have h1 : U'.card + U''.card = U.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have h2 := Finset.card_pos.mpr hU'_ne
      omega
    obtain ⟨L', V_, hL'le, hV_ne, hV_disj, hV_union, hV_ref, hV_bd, hV_sat, hV_vol, _⟩ :=
      ih U''.card hU''_lt U'' ((Finset.card_le_card hU''_sub).trans hcard) rfl
    let W_ : Fin (L' + 1) → Finset (ℤ × ℤ) := Fin.cons U' V_
    have hCons_ref : ∀ i j : Fin (L' + 1), i < j → DyadicRefines (W_ j) (W_ i) := by
      intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (lt_irrefl _ hij).elim
      · simp only [W_, Fin.cons_zero, Fin.cons_succ]
        exact dyadicRefines_subset (hV_union ▸ Finset.subset_biUnion_of_mem V_ (Finset.mem_univ j'))
          href
      · exact (Fin.not_lt_zero _ hij).elim
      · simp only [W_, Fin.cons_succ]
        exact hV_ref i' j' (Fin.succ_lt_succ_iff.mp hij)
    have hCons_bd : ∀ k : Fin (L' + 1), ∀ x : ℝ, dyadicSum (W_ k) x ≤ 2 * n :=
      fun k ↦ Fin.cases hbd hV_bd k
    refine ⟨L' + 1, Fin.cons U' V_, by omega, ?_, ?_, ?_, hCons_ref, hCons_bd, ?_, ?_, ?_⟩
    · intro k
      refine Fin.cases hU'_ne hV_ne k
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (hij rfl).elim
      · rw [Fin.cons_zero, Fin.cons_succ]
        exact Finset.disjoint_of_subset_right (hV_union ▸ Finset.subset_biUnion_of_mem V_
          (Finset.mem_univ j')) hdisj
      · rw [Fin.cons_succ, Fin.cons_zero]
        exact (Finset.disjoint_of_subset_right (hV_union ▸ Finset.subset_biUnion_of_mem V_
          (Finset.mem_univ i')) hdisj).symm
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hV_disj i' j' (fun h ↦ hij (congrArg Fin.succ h))
    · ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
      rw [← hunion, Finset.mem_union, ← hV_union, Finset.mem_biUnion]
      simp
    · intro i j hij p hp x hx
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (lt_irrefl _ hij).elim
      · rw [Fin.cons_succ] at hp
        rw [Fin.cons_zero]
        have hpU'' : p ∈ U'' := by
          rw [← hV_union]; exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hp⟩
        exact hsat p hpU'' x hx
      · exact (Fin.not_lt_zero _ hij).elim
      · rw [Fin.cons_succ] at hp ⊢
        exact hV_sat i' j' (Fin.succ_lt_succ_iff.mp hij) p hp x hx
    · intro k; exact Fin.cases hvol hV_vol k
    · intro k hk J hJ
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · simp at hk
      · let km : Fin (L' + 1) := ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩
        have hkm_eq : (⟨(Fin.succ k').1 - 1, by omega⟩ : Fin (L' + 1)) = km := Fin.ext rfl
        rw [hkm_eq] at hJ
        have hkm_lt : km < Fin.succ k' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
        have href_k : DyadicRefines (V_ k') (W_ km) := by
          simpa only [W_, Fin.cons_succ] using hCons_ref km (Fin.succ k') hkm_lt
        have hbd_k : ∀ x : ℝ, dyadicSum (V_ k') x ≤ 2 * n := fun x ↦ by
          simpa only [W_, Fin.cons_succ] using hCons_bd (Fin.succ k') x
        have hVk_sub : V_ k' ⊆ U := fun p hp ↦
          hU''_sub (hV_union ▸ Finset.mem_biUnion.mpr ⟨k', Finset.mem_univ _, hp⟩)
        rw [Fin.cons_succ]
        exact volume_real_dyadicSum_inter_dmin_le hn (W_ km) (V_ k')
          ((Finset.card_le_card hVk_sub).trans hcard) href_k hbd_k hJ

end PaperLib.MeasureTheory
