module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation

/-!
# Nonattacking Fillings and Haglund–Haiman–Loehr Combinatorics

This module develops the foundational combinatorics of nonattacking fillings of weak composition
diagrams used in the Haglund–Haiman–Loehr formula for type-$A$ nonsymmetric Macdonald polynomials:
column diagrams and basement-augmented diagrams, legs and arms, consecutive equal-height column
identities, the attacking relation, basement extensions, cyclic order triples and their
five-element orientation-preservation identities, descents, major index, coinversions, rational
box weights, and the bivariate rational parameter field $\mathbb{Q}(q, t)$.

## Main declarations

- `PaperLib.NonattackingFilling.diagramCells`, `PaperLib.NonattackingFilling.augDiagramCells`,
  `PaperLib.NonattackingFilling.boxBelow`, `PaperLib.NonattackingFilling.legCells`,
  `PaperLib.NonattackingFilling.legLen`, `PaperLib.NonattackingFilling.armLeftCells`,
  `PaperLib.NonattackingFilling.armRightCells`, `PaperLib.NonattackingFilling.armCells`,
  `PaperLib.NonattackingFilling.armLen`: diagrams, legs, arms, and consecutive equal-height column
  identities (`legLen_eq_of_eq_height`, `armRightCells_eq_of_consecutive`,
  `armLeftCells_eq_insert_of_consecutive`, `armLen_eq_add_one_of_consecutive`).
- `PaperLib.NonattackingFilling.Attacks`, `PaperLib.NonattackingFilling.DiagramFilling`,
  `PaperLib.NonattackingFilling.extend`, `PaperLib.NonattackingFilling.IsNonattacking`,
  `PaperLib.NonattackingFilling.nafFinset`, `PaperLib.NonattackingFilling.IsTrivialPair`: attacking
  boxes, basement extensions, nonattacking fillings, and trivial pairs.
- `PaperLib.NonattackingFilling.IsCyclicTriple`,
  `PaperLib.NonattackingFilling.descents_swap_eq_of_cyclic_iff`,
  `PaperLib.NonattackingFilling.cyclicTriple_swap_eq_of_cyclic_iff`,
  `PaperLib.NonattackingFilling.IsDescent`, `PaperLib.NonattackingFilling.descentCells`,
  `PaperLib.NonattackingFilling.maj`, `PaperLib.NonattackingFilling.coinvAt`,
  `PaperLib.NonattackingFilling.coinv`: cyclic order triples, swap orientation identities, descents,
  major index, and coinversions.
- `PaperLib.NonattackingFilling.monomialWeight`, `PaperLib.NonattackingFilling.hhlBoxWeight`,
  `PaperLib.NonattackingFilling.hhlWeight`,
  `PaperLib.NonattackingFilling.hhlWeight_eq_prod_hhlBoxWeight`,
  `PaperLib.NonattackingFilling.nonsymmMacdonaldHHL`, `PaperLib.NonattackingFilling.RatFuncQT`,
  `PaperLib.NonattackingFilling.qParam`, `PaperLib.NonattackingFilling.tParam`,
  `PaperLib.NonattackingFilling.one_sub_qParam_pow_mul_tParam_pow_ne_zero`: monomial and rational
  $(q, t)$-weights, $E_\mu(x; q, t)$, and denominator nonvanishing in $\mathbb{Q}(q, t)$.

## References

- J. Haglund, M. Haiman, and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  J. Amer. Math. Soc. **18** (2005), no. 3, 735–761.
- J. Haglund, M. Haiman, and N. Loehr, *A combinatorial formula for nonsymmetric Macdonald
  polynomials*, Amer. J. Math. **130** (2008), no. 2, 359–383.
-/

public section

namespace PaperLib.NonattackingFilling

/-! ### Diagrams, Legs, and Arms -/

section Diagrams

variable {n : ℕ}

/-- The column diagram `dg'(μ)` of a weak composition `μ : Fin n → ℕ`, consisting of all boxes
`(i, j)` with column `i : Fin n` and row `1 ≤ j ≤ μ i`. -/
@[expose]
def diagramCells (μ : Fin n → ℕ) : Finset (Fin n × ℕ) :=
  (Finset.univ : Finset (Fin n)).biUnion fun i ↦ (Finset.Icc 1 (μ i)).image fun j ↦ (i, j)

/-- Defining equation for `diagramCells`. -/
theorem diagramCells_def (μ : Fin n → ℕ) :
    diagramCells μ =
      (Finset.univ : Finset (Fin n)).biUnion fun i ↦ (Finset.Icc 1 (μ i)).image fun j ↦ (i, j) :=
  rfl

@[simp, grind =] lemma mem_diagramCells_iff {μ : Fin n → ℕ} {u : Fin n × ℕ} :
    u ∈ diagramCells μ ↔ 1 ≤ u.2 ∧ u.2 ≤ μ u.1 := by rcases u with ⟨i, j⟩; simp [diagramCells]

/-- The basement-augmented diagram `widehat{dg}(μ)` of `μ : Fin n → ℕ`, consisting of all boxes
`(i, j)` with `0 ≤ j ≤ μ i`. -/
@[expose]
def augDiagramCells (μ : Fin n → ℕ) : Finset (Fin n × ℕ) :=
  (Finset.univ : Finset (Fin n)).biUnion fun i ↦ (Finset.Icc 0 (μ i)).image fun j ↦ (i, j)

/-- Defining equation for `augDiagramCells`. -/
theorem augDiagramCells_def (μ : Fin n → ℕ) :
    augDiagramCells μ =
      (Finset.univ : Finset (Fin n)).biUnion fun i ↦ (Finset.Icc 0 (μ i)).image fun j ↦ (i, j) :=
  rfl

@[simp, grind =] lemma mem_augDiagramCells_iff {μ : Fin n → ℕ} {u : Fin n × ℕ} :
    u ∈ augDiagramCells μ ↔ u.2 ≤ μ u.1 := by rcases u with ⟨i, j⟩; simp [augDiagramCells]

/-- Every box of `diagramCells μ` belongs to `augDiagramCells μ`. -/
theorem diagramCells_subset_augDiagramCells (μ : Fin n → ℕ) :
    diagramCells μ ⊆ augDiagramCells μ :=
  fun _ hu ↦ mem_augDiagramCells_iff.mpr (mem_diagramCells_iff.mp hu).2

lemma basement_mem_augDiagramCells (μ : Fin n → ℕ) (i : Fin n) :
    (i, 0) ∈ augDiagramCells μ := by simp

lemma basement_not_mem_diagramCells (μ : Fin n → ℕ) (i : Fin n) :
    (i, 0) ∉ diagramCells μ := by simp

/-- The box `d(u) = (u.1, u.2 - 1)` directly below `u`. -/
@[expose]
def boxBelow (u : Fin n × ℕ) : Fin n × ℕ := (u.1, u.2 - 1)

/-- Defining equation for `boxBelow`. -/
theorem boxBelow_def (u : Fin n × ℕ) : boxBelow u = (u.1, u.2 - 1) := rfl

@[simp, grind =] lemma boxBelow_mk (i : Fin n) (j : ℕ) : boxBelow (i, j) = (i, j - 1) := rfl

@[simp] lemma boxBelow_fst (u : Fin n × ℕ) : (boxBelow u).1 = u.1 := rfl

@[simp] lemma boxBelow_snd (u : Fin n × ℕ) : (boxBelow u).2 = u.2 - 1 := rfl

/-- If `u` belongs to `diagramCells μ`, then `boxBelow u` belongs to `augDiagramCells μ`. -/
theorem boxBelow_mem_augDiagramCells {μ : Fin n → ℕ} {u : Fin n × ℕ} (hu : u ∈ diagramCells μ) :
    boxBelow u ∈ augDiagramCells μ :=
  mem_augDiagramCells_iff.mpr
    (Nat.sub_le_of_le_add (Nat.le_add_right_of_le (mem_diagramCells_iff.mp hu).2))

/-- The leg of a box `u` in `μ`, consisting of all boxes `(u.1, r)` strictly above `u` in the same
column (`u.2 < r ≤ μ u.1`). -/
@[expose]
def legCells (μ : Fin n → ℕ) (u : Fin n × ℕ) : Finset (Fin n × ℕ) :=
  (Finset.Ioc u.2 (μ u.1)).image fun r ↦ (u.1, r)

/-- Defining equation for `legCells`. -/
theorem legCells_def (μ : Fin n → ℕ) (u : Fin n × ℕ) :
    legCells μ u = (Finset.Ioc u.2 (μ u.1)).image fun r ↦ (u.1, r) := rfl

@[grind =] lemma mem_legCells_iff {μ : Fin n → ℕ} {u v : Fin n × ℕ} :
    v ∈ legCells μ u ↔ v.1 = u.1 ∧ u.2 < v.2 ∧ v.2 ≤ μ u.1 := by
  rcases v with ⟨i, r⟩; simp only [legCells, Finset.mem_image, Finset.mem_Ioc, Prod.mk.injEq]
  exact ⟨fun ⟨_, ⟨h1, h2⟩, hr, hi⟩ ↦ ⟨hr.symm, hi ▸ h1, hi ▸ h2⟩,
    fun ⟨hi, h1, h2⟩ ↦ ⟨r, ⟨h1, h2⟩, hi.symm, rfl⟩⟩

/-- The leg length `l(u) = |legCells μ u|` of a box `u` in `μ`. -/
@[expose]
def legLen (μ : Fin n → ℕ) (u : Fin n × ℕ) : ℕ := (legCells μ u).card

/-- Defining equation for `legLen`. -/
theorem legLen_def (μ : Fin n → ℕ) (u : Fin n × ℕ) : legLen μ u = (legCells μ u).card := rfl

/-- Explicit formula `legLen μ u = μ u.1 - u.2` for the leg length of `u`. -/
@[simp, grind =] theorem legLen_eq_sub (μ : Fin n → ℕ) (u : Fin n × ℕ) :
    legLen μ u = μ u.1 - u.2 := by
  rw [legLen_def, legCells_def, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
  exact Nat.card_Ioc u.2 (μ u.1)

/-- The left arm of `u` in `μ`: boxes `(c, u.2)` in the same row strictly to the left of `u` whose
column height satisfies `u.2 ≤ μ c ≤ μ u.1`. -/
@[expose]
def armLeftCells (μ : Fin n → ℕ) (u : Fin n × ℕ) : Finset (Fin n × ℕ) :=
  (Finset.univ.filter fun c : Fin n ↦ c < u.1 ∧ u.2 ≤ μ c ∧ μ c ≤ μ u.1).image fun c ↦ (c, u.2)

/-- Defining equation for `armLeftCells`. -/
theorem armLeftCells_def (μ : Fin n → ℕ) (u : Fin n × ℕ) :
    armLeftCells μ u =
      (Finset.univ.filter fun c : Fin n ↦ c < u.1 ∧ u.2 ≤ μ c ∧ μ c ≤ μ u.1).image
        fun c ↦ (c, u.2) := rfl

@[grind =] lemma mem_armLeftCells_iff {μ : Fin n → ℕ} {u v : Fin n × ℕ} :
    v ∈ armLeftCells μ u ↔ v.2 = u.2 ∧ v.1 < u.1 ∧ u.2 ≤ μ v.1 ∧ μ v.1 ≤ μ u.1 := by
  rcases v with ⟨c, r⟩
  simp only [armLeftCells, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  exact ⟨fun ⟨_, hc, rfl, hr⟩ ↦ ⟨hr.symm, hc.1, hc.2.1, hc.2.2⟩,
    fun ⟨hr, h1, h2, h3⟩ ↦ ⟨c, ⟨h1, h2, h3⟩, rfl, hr.symm⟩⟩

/-- The right arm of `u` in `μ`: boxes `(c, u.2 - 1)` in the row immediately below `u` strictly to
the right of `u` whose column height satisfies `u.2 - 1 ≤ μ c < μ u.1`. -/
@[expose]
def armRightCells (μ : Fin n → ℕ) (u : Fin n × ℕ) : Finset (Fin n × ℕ) :=
  (Finset.univ.filter fun c : Fin n ↦ u.1 < c ∧ u.2 - 1 ≤ μ c ∧ μ c < μ u.1).image
    fun c ↦ (c, u.2 - 1)

/-- Defining equation for `armRightCells`. -/
theorem armRightCells_def (μ : Fin n → ℕ) (u : Fin n × ℕ) :
    armRightCells μ u =
      (Finset.univ.filter fun c : Fin n ↦ u.1 < c ∧ u.2 - 1 ≤ μ c ∧ μ c < μ u.1).image
        fun c ↦ (c, u.2 - 1) := rfl

@[grind =] lemma mem_armRightCells_iff {μ : Fin n → ℕ} {u v : Fin n × ℕ} :
    v ∈ armRightCells μ u ↔ v.2 = u.2 - 1 ∧ u.1 < v.1 ∧ u.2 - 1 ≤ μ v.1 ∧ μ v.1 < μ u.1 := by
  rcases v with ⟨c, r⟩
  simp only [armRightCells, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  exact ⟨fun ⟨_, hc, rfl, hr⟩ ↦ ⟨hr.symm, hc.1, hc.2.1, hc.2.2⟩,
    fun ⟨hr, h1, h2, h3⟩ ↦ ⟨c, ⟨h1, h2, h3⟩, rfl, hr.symm⟩⟩

/-- The full arm `arm(u) = armLeftCells μ u ∪ armRightCells μ u` of a box `u` in `μ`. -/
@[expose]
def armCells (μ : Fin n → ℕ) (u : Fin n × ℕ) : Finset (Fin n × ℕ) :=
  armLeftCells μ u ∪ armRightCells μ u

/-- Defining equation for `armCells`. -/
theorem armCells_def (μ : Fin n → ℕ) (u : Fin n × ℕ) :
    armCells μ u = armLeftCells μ u ∪ armRightCells μ u := rfl

@[simp, grind =] lemma mem_armCells_iff {μ : Fin n → ℕ} {u v : Fin n × ℕ} :
    v ∈ armCells μ u ↔ v ∈ armLeftCells μ u ∨ v ∈ armRightCells μ u := Finset.mem_union

/-- For `u ∈ diagramCells μ`, its left and right arms are disjoint. -/
theorem disjoint_armLeftCells_armRightCells {μ : Fin n → ℕ} {u : Fin n × ℕ}
    (hu : u ∈ diagramCells μ) : Disjoint (armLeftCells μ u) (armRightCells μ u) := by
  have hu1 : 1 ≤ u.2 := (mem_diagramCells_iff.mp hu).1
  refine Finset.disjoint_left.mpr fun v hL hR ↦ ?_
  have hLr := (mem_armLeftCells_iff.mp hL).1; have hRr := (mem_armRightCells_iff.mp hR).1; omega

/-- Every box in `armLeftCells μ u` for `u ∈ diagramCells μ` lies in `diagramCells μ`. -/
theorem armLeftCells_subset_diagramCells {μ : Fin n → ℕ} {u : Fin n × ℕ}
    (hu : u ∈ diagramCells μ) : armLeftCells μ u ⊆ diagramCells μ :=
  fun _ hv ↦ mem_diagramCells_iff.mpr
    ⟨(mem_armLeftCells_iff.mp hv).1.symm ▸ (mem_diagramCells_iff.mp hu).1,
      (mem_armLeftCells_iff.mp hv).1.symm ▸ (mem_armLeftCells_iff.mp hv).2.2.1⟩

/-- Every box in `armRightCells μ u` lies in `augDiagramCells μ`. -/
theorem armRightCells_subset_augDiagramCells (μ : Fin n → ℕ) (u : Fin n × ℕ) :
    armRightCells μ u ⊆ augDiagramCells μ :=
  fun _ hv ↦ mem_augDiagramCells_iff.mpr ((mem_armRightCells_iff.mp hv).1.symm ▸
    (mem_armRightCells_iff.mp hv).2.2.1)

/-- The arm length `a(u) = |armCells μ u|` of a box `u` in `μ`. -/
@[expose]
def armLen (μ : Fin n → ℕ) (u : Fin n × ℕ) : ℕ := (armCells μ u).card

/-- Defining equation for `armLen`. -/
theorem armLen_def (μ : Fin n → ℕ) (u : Fin n × ℕ) : armLen μ u = (armCells μ u).card := rfl

/-- For `u ∈ diagramCells μ`, the arm length is the sum of the left and right arm sizes. -/
theorem armLen_eq_add {μ : Fin n → ℕ} {u : Fin n × ℕ} (hu : u ∈ diagramCells μ) :
    armLen μ u = (armLeftCells μ u).card + (armRightCells μ u).card :=
  Finset.card_union_of_disjoint (disjoint_armLeftCells_armRightCells hu)

/-- Boxes in the same row of equal-height columns have equal leg lengths. -/
theorem legLen_eq_of_eq_height {μ : Fin n → ℕ} {i i' : Fin n} (hμ : μ i = μ i') (j : ℕ) :
    legLen μ (i, j) = legLen μ (i', j) := by simp [hμ]

/-- No box belongs to its own left arm. -/
theorem not_mem_armLeftCells_self (μ : Fin n → ℕ) (i : Fin n) (j : ℕ) :
    (i, j) ∉ armLeftCells μ (i, j) := by simp [mem_armLeftCells_iff]

/-- If columns `i < i'` have equal height `μ i = μ i'` and every strictly intermediate column `c`
satisfies `μ c + 1 < j` (with `1 ≤ j`), then `(i', j)` and `(i, j)` have identical right arms. -/
theorem armRightCells_eq_of_consecutive {μ : Fin n → ℕ} {i i' : Fin n} {j : ℕ}
    (hii' : i < i') (hμ : μ i = μ i') (hj1 : 1 ≤ j)
    (hmid : ∀ c : Fin n, i < c → c < i' → μ c + 1 < j) :
    armRightCells μ (i', j) = armRightCells μ (i, j) := by
  ext v; simp only [mem_armRightCells_iff, ← hμ]
  refine ⟨fun ⟨hr, hlt, hle, hltμ⟩ ↦ ⟨hr, lt_trans hii' hlt, hle, hltμ⟩,
    fun ⟨hr, hlt, hle, hltμ⟩ ↦ ⟨hr, ?_, hle, hltμ⟩⟩
  rcases lt_trichotomy i' v.1 with hlt' | rfl | hgt'
  · exact hlt'
  · exact absurd hltμ (hμ ▸ lt_irrefl _)
  · have := hmid v.1 hlt hgt'; omega

/-- If columns `i < i'` have equal height `μ i = μ i'`, `j ≤ μ i`, and every strictly intermediate
column `c` satisfies `μ c + 1 < j`, then `armLeftCells μ (i', j)` is obtained from
`armLeftCells μ (i, j)` by inserting `(i, j)` (which is not in `armLeftCells μ (i, j)`). -/
theorem armLeftCells_eq_insert_of_consecutive {μ : Fin n → ℕ} {i i' : Fin n} {j : ℕ}
    (hii' : i < i') (hμ : μ i = μ i') (hjμ : j ≤ μ i)
    (hmid : ∀ c : Fin n, i < c → c < i' → μ c + 1 < j) :
    armLeftCells μ (i', j) = insert (i, j) (armLeftCells μ (i, j)) ∧
      (i, j) ∉ armLeftCells μ (i, j) := by
  refine ⟨?_, not_mem_armLeftCells_self μ i j⟩
  ext v; simp only [Finset.mem_insert, mem_armLeftCells_iff, ← hμ]
  refine ⟨fun ⟨hr, hlt, hle, hleμ⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy v.1 i with hlti | heqi | hgti
    · exact Or.inr ⟨hr, hlti, hle, hleμ⟩
    · exact Or.inl (Prod.ext heqi hr)
    · have := hmid v.1 hgti hlt; omega
  · rintro (rfl | ⟨hr, hlt, hle, hleμ⟩)
    · exact ⟨rfl, hii', hjμ, le_rfl⟩
    · exact ⟨hr, lt_trans hlt hii', hle, hleμ⟩

/-- Under the consecutive equal-height column hypotheses,
`armLen μ (i', j) = armLen μ (i, j) + 1`. -/
theorem armLen_eq_add_one_of_consecutive {μ : Fin n → ℕ} {i i' : Fin n} {j : ℕ}
    (hii' : i < i') (hμ : μ i = μ i') (hj1 : 1 ≤ j) (hjμ : j ≤ μ i)
    (hmid : ∀ c : Fin n, i < c → c < i' → μ c + 1 < j) :
    armLen μ (i', j) = armLen μ (i, j) + 1 := by
  obtain ⟨hL, hnotmem⟩ := armLeftCells_eq_insert_of_consecutive hii' hμ hjμ hmid
  rw [armLen_eq_add (mem_diagramCells_iff.mpr ⟨hj1, hμ ▸ hjμ⟩),
    armLen_eq_add (mem_diagramCells_iff.mpr ⟨hj1, hjμ⟩), hL,
    armRightCells_eq_of_consecutive hii' hμ hj1 hmid, Finset.card_insert_of_notMem hnotmem]
  omega

end Diagrams

/-! ### Attacking Relation and Nonattacking Fillings -/

section Fillings

variable {n : ℕ}

/-- Two distinct boxes `u` and `v` attack each other if they lie in the same row, or in
consecutive rows with the box in the upper row strictly to the left of the box in the lower row. -/
@[expose]
def Attacks (u v : Fin n × ℕ) : Prop :=
  u ≠ v ∧ (u.2 = v.2 ∨ (u.2 = v.2 + 1 ∧ u.1 < v.1) ∨ (v.2 = u.2 + 1 ∧ v.1 < u.1))

/-- Decidability of `Attacks`. -/
instance instDecidableRelAttacks : DecidableRel (Attacks (n := n)) :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ _))

/-- Defining equation for `Attacks`. -/
theorem attacks_def (u v : Fin n × ℕ) :
    Attacks u v ↔
      u ≠ v ∧ (u.2 = v.2 ∨ (u.2 = v.2 + 1 ∧ u.1 < v.1) ∨ (v.2 = u.2 + 1 ∧ v.1 < u.1)) := Iff.rfl

/-- `Attacks` is irreflexive. -/
@[simp] theorem attacks_irrefl (u : Fin n × ℕ) : ¬ Attacks u u := fun h ↦ h.1 rfl

/-- `Attacks` is symmetric. -/
theorem attacks_symm {u v : Fin n × ℕ} (h : Attacks u v) : Attacks v u :=
  ⟨h.1.symm, h.2.elim (Or.inl ∘ Eq.symm) fun h' ↦ h'.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)⟩

/-- Symmetric equivalence for `Attacks`. -/
theorem attacks_comm {u v : Fin n × ℕ} : Attacks u v ↔ Attacks v u := ⟨attacks_symm, attacks_symm⟩

/-- Distinct columns in the same row attack each other. -/
theorem attacks_same_row {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (j : ℕ) : Attacks (i₁, j) (i₂, j) :=
  ⟨fun h ↦ hne (Prod.mk.inj h).1, Or.inl rfl⟩

/-- A box in row `j + 1` and column `i₁` attacks a box in row `j` and column `i₂` when `i₁ < i₂`. -/
theorem attacks_diag {i₁ i₂ : Fin n} (hlt : i₁ < i₂) (j : ℕ) : Attacks (i₁, j + 1) (i₂, j) :=
  ⟨fun h ↦ Nat.succ_ne_self j (Prod.mk.inj h).2, Or.inr (Or.inl ⟨rfl, hlt⟩)⟩

/-- A filling of the diagram `diagramCells μ` with entries in `Fin n`. -/
@[ext]
structure DiagramFilling (μ : Fin n → ℕ) where
  /-- The entry assigned to each box in `diagramCells μ`. -/
  toFun : diagramCells μ → Fin n
  deriving DecidableEq

/-- `FunLike` instance for `DiagramFilling μ`. -/
instance instFunLikeDiagramFilling (μ : Fin n → ℕ) :
    FunLike (DiagramFilling μ) (diagramCells μ) (Fin n) where
  coe σ := σ.toFun
  coe_injective _ _ h := DiagramFilling.ext h

@[simp] lemma DiagramFilling.coe_mk {μ : Fin n → ℕ} (f : diagramCells μ → Fin n)
    (x : diagramCells μ) : (DiagramFilling.mk f) x = f x := rfl

/-- `Fintype` instance for `DiagramFilling μ`. -/
instance instFintypeDiagramFilling (μ : Fin n → ℕ) : Fintype (DiagramFilling μ) :=
  Fintype.ofEquiv (diagramCells μ → Fin n)
    ⟨DiagramFilling.mk, DiagramFilling.toFun, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- Basement extension `widehat{σ} : Fin n × ℕ → Fin n` of a diagram filling `σ`, taking value
`σ u` on `u ∈ diagramCells μ` and `u.1` outside `diagramCells μ`. -/
@[expose]
def extend {μ : Fin n → ℕ} (σ : DiagramFilling μ) (u : Fin n × ℕ) : Fin n :=
  if hu : u ∈ diagramCells μ then σ ⟨u, hu⟩ else u.1

/-- Defining equation for `extend`. -/
theorem extend_def {μ : Fin n → ℕ} (σ : DiagramFilling μ) (u : Fin n × ℕ) :
    extend σ u = if hu : u ∈ diagramCells μ then σ ⟨u, hu⟩ else u.1 := rfl

@[simp, grind =] lemma extend_of_mem {μ : Fin n → ℕ} (σ : DiagramFilling μ) {u : Fin n × ℕ}
    (hu : u ∈ diagramCells μ) : extend σ u = σ ⟨u, hu⟩ := by simp [extend, hu]

lemma extend_coe {μ : Fin n → ℕ} (σ : DiagramFilling μ)
    (u : {u : Fin n × ℕ // u ∈ diagramCells μ}) : extend σ u.1 = σ u := by simp [extend, u.2]

lemma extend_of_notMem {μ : Fin n → ℕ} (σ : DiagramFilling μ) {u : Fin n × ℕ}
    (hu : u ∉ diagramCells μ) : extend σ u = u.1 := by simp [extend, hu]

/-- On the basement row `j = 0`, `extend σ (i, 0) = i`. -/
@[simp, grind =] theorem extend_basement {μ : Fin n → ℕ} (σ : DiagramFilling μ) (i : Fin n) :
    extend σ (i, 0) = i := extend_of_notMem σ (basement_not_mem_diagramCells μ i)

/-- Two diagram fillings are equal if and only if their extensions agree on `diagramCells μ`. -/
theorem diagramFilling_ext_iff {μ : Fin n → ℕ} {σ τ : DiagramFilling μ} :
    σ = τ ↔ ∀ u ∈ diagramCells μ, extend σ u = extend τ u :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ DFunLike.ext σ τ fun ⟨u, hu⟩ ↦ by
    simpa [extend_of_mem _ hu] using h u hu⟩

/-- `extend` is injective on `DiagramFilling μ`. -/
theorem extend_injective (μ : Fin n → ℕ) : Function.Injective (extend (μ := μ)) :=
  fun _ _ h ↦ diagramFilling_ext_iff.mpr fun u _ ↦ congr_fun h u

/-- A diagram filling `σ` is nonattacking if no two attacking boxes in `augDiagramCells μ` receive
the same entry under `extend σ`. -/
@[expose]
def IsNonattacking (μ : Fin n → ℕ) (σ : DiagramFilling μ) : Prop :=
  ∀ u ∈ augDiagramCells μ, ∀ v ∈ augDiagramCells μ, Attacks u v → extend σ u ≠ extend σ v

/-- Decidability of `IsNonattacking μ`. -/
instance instDecidablePredIsNonattacking (μ : Fin n → ℕ) : DecidablePred (IsNonattacking μ) :=
  fun σ ↦ inferInstanceAs
    (Decidable (∀ u ∈ augDiagramCells μ, ∀ v ∈ augDiagramCells μ,
      Attacks u v → extend σ u ≠ extend σ v))

/-- Defining equation for `IsNonattacking`. -/
theorem isNonattacking_def (μ : Fin n → ℕ) (σ : DiagramFilling μ) :
    IsNonattacking μ σ =
      (∀ u ∈ augDiagramCells μ, ∀ v ∈ augDiagramCells μ,
        Attacks u v → extend σ u ≠ extend σ v) := rfl

/-- Logical characterization of `IsNonattacking`. -/
theorem isNonattacking_iff {μ : Fin n → ℕ} {σ : DiagramFilling μ} :
    IsNonattacking μ σ ↔
      ∀ u ∈ augDiagramCells μ, ∀ v ∈ augDiagramCells μ,
        Attacks u v → extend σ u ≠ extend σ v := Iff.rfl

/-- In a nonattacking filling, distinct boxes in the same row of `augDiagramCells μ` have distinct
entries. -/
theorem IsNonattacking.ne_of_same_row {μ : Fin n → ℕ} {σ : DiagramFilling μ}
    (hσ : IsNonattacking μ σ) {i₁ i₂ : Fin n} {j : ℕ}
    (hu : (i₁, j) ∈ augDiagramCells μ) (hv : (i₂, j) ∈ augDiagramCells μ) (hne : i₁ ≠ i₂) :
    extend σ (i₁, j) ≠ extend σ (i₂, j) := hσ (i₁, j) hu (i₂, j) hv (attacks_same_row hne j)

/-- In a nonattacking filling, `(i₁, j + 1)` and `(i₂, j)` in `augDiagramCells μ` have distinct
entries whenever `i₁ < i₂`. -/
theorem IsNonattacking.ne_of_diag {μ : Fin n → ℕ} {σ : DiagramFilling μ}
    (hσ : IsNonattacking μ σ) {i₁ i₂ : Fin n} {j : ℕ}
    (hu : (i₁, j + 1) ∈ augDiagramCells μ) (hv : (i₂, j) ∈ augDiagramCells μ) (hlt : i₁ < i₂) :
    extend σ (i₁, j + 1) ≠ extend σ (i₂, j) := hσ (i₁, j + 1) hu (i₂, j) hv (attacks_diag hlt j)

/-- The finite set `NAF(μ)` of all nonattacking fillings of `μ`. -/
@[expose]
def nafFinset (μ : Fin n → ℕ) : Finset (DiagramFilling μ) := Finset.univ.filter (IsNonattacking μ)

/-- Defining equation for `nafFinset`. -/
theorem nafFinset_def (μ : Fin n → ℕ) : nafFinset μ = Finset.univ.filter (IsNonattacking μ) := rfl

@[simp, grind =] lemma mem_nafFinset_iff {μ : Fin n → ℕ} {σ : DiagramFilling μ} :
    σ ∈ nafFinset μ ↔ IsNonattacking μ σ := by simp [nafFinset]

/-- A box `u` forms a trivial pair in `σ` if `extend σ u = extend σ (boxBelow u)`. -/
@[expose]
def IsTrivialPair {μ : Fin n → ℕ} (σ : DiagramFilling μ) (u : Fin n × ℕ) : Prop :=
  extend σ u = extend σ (boxBelow u)

/-- Decidability of `IsTrivialPair σ`. -/
instance instDecidablePredIsTrivialPair {μ : Fin n → ℕ} (σ : DiagramFilling μ) :
    DecidablePred (IsTrivialPair σ) :=
  fun u ↦ inferInstanceAs (Decidable (extend σ u = extend σ (boxBelow u)))

/-- Defining equation for `IsTrivialPair`. -/
theorem isTrivialPair_def {μ : Fin n → ℕ} (σ : DiagramFilling μ) (u : Fin n × ℕ) :
    IsTrivialPair σ u = (extend σ u = extend σ (boxBelow u)) := rfl

@[simp, grind =] lemma isTrivialPair_iff {μ : Fin n → ℕ} {σ : DiagramFilling μ} {u : Fin n × ℕ} :
    IsTrivialPair σ u ↔ extend σ u = extend σ (boxBelow u) := Iff.rfl

end Fillings

/-! ### Cyclic Order, Descents, Major Index, and Coinversions -/

section CyclicOrder

/-- Three elements `a, b, c` in a type with `<` form a positively oriented cyclic triple if
`(a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)`. -/
@[expose]
def IsCyclicTriple {α : Type*} [LT α] (a b c : α) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

/-- Decidability of `IsCyclicTriple` when `<` is decidable. -/
instance instDecidableIsCyclicTriple {α : Type*} [LT α] [DecidableRel ((· < ·) : α → α → Prop)]
    (a b c : α) : Decidable (IsCyclicTriple a b c) :=
  inferInstanceAs (Decidable ((a < b ∧ b < c) ∨ _))

/-- Defining equivalence for `IsCyclicTriple`. -/
theorem isCyclicTriple_def {α : Type*} [LT α] (a b c : α) :
    IsCyclicTriple a b c ↔ (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := Iff.rfl

/-- First cyclic rotation invariance of `IsCyclicTriple`. -/
theorem isCyclicTriple_rot1 {α : Type*} [LT α] {a b c : α} :
    IsCyclicTriple a b c ↔ IsCyclicTriple b c a := by simp only [IsCyclicTriple]; tauto

/-- Second cyclic rotation invariance of `IsCyclicTriple`. -/
theorem isCyclicTriple_rot2 {α : Type*} [LT α] {a b c : α} :
    IsCyclicTriple a b c ↔ IsCyclicTriple c a b := by simp only [IsCyclicTriple]; tauto

/-- If `a = b` in a preorder, `(a, b, c)` is not a cyclic triple. -/
theorem not_isCyclicTriple_of_eq_left {α : Type*} [Preorder α] {a b c : α} (h : a = b) :
    ¬ IsCyclicTriple a b c := by
  subst h
  exact fun h' ↦ h'.elim (fun h1 ↦ lt_irrefl a h1.1)
    fun h2 ↦ h2.elim (fun h2' ↦ lt_irrefl a (lt_trans h2'.1 h2'.2)) (fun h3 ↦ lt_irrefl a h3.2)

/-- If `b = c` in a preorder, `(a, b, c)` is not a cyclic triple. -/
theorem not_isCyclicTriple_of_eq_mid {α : Type*} [Preorder α] {a b c : α} (h : b = c) :
    ¬ IsCyclicTriple a b c := isCyclicTriple_rot1.not.mpr (not_isCyclicTriple_of_eq_left h)

/-- If `a = c` in a preorder, `(a, b, c)` is not a cyclic triple. -/
theorem not_isCyclicTriple_of_eq_right {α : Type*} [Preorder α] {a b c : α} (h : a = c) :
    ¬ IsCyclicTriple a b c := isCyclicTriple_rot2.not.mpr (not_isCyclicTriple_of_eq_left h.symm)

@[simp] lemma not_isCyclicTriple_self_left {α : Type*} [Preorder α] (a c : α) :
    ¬ IsCyclicTriple a a c := not_isCyclicTriple_of_eq_left rfl

@[simp] lemma not_isCyclicTriple_self_mid {α : Type*} [Preorder α] (a b : α) :
    ¬ IsCyclicTriple a b b := not_isCyclicTriple_of_eq_mid rfl

@[simp] lemma not_isCyclicTriple_self_right {α : Type*} [Preorder α] (a b : α) :
    ¬ IsCyclicTriple a b a := not_isCyclicTriple_of_eq_right rfl

private lemma isCyclicTriple_iff_of_lt {α : Type*} [LinearOrder α] {a b c : α} (hab : a < b) :
    IsCyclicTriple a b c ↔ b < c ∨ c < a := by
  simp only [IsCyclicTriple]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.2)
      (fun h2 ↦ h2.elim (fun h2' ↦ Or.inl h2'.1) (fun h3 ↦ Or.inr h3.1)),
    fun h ↦ h.elim (fun hbc ↦ Or.inl ⟨hab, hbc⟩) (fun hca ↦ Or.inr (Or.inr ⟨hca, hab⟩))⟩

private lemma isCyclicTriple_iff_of_gt {α : Type*} [LinearOrder α] {a b c : α} (hba : b < a) :
    IsCyclicTriple a b c ↔ b < c ∧ c < a := by
  simp only [IsCyclicTriple]
  refine ⟨?_, fun h ↦ Or.inr (Or.inl h)⟩
  rintro (⟨hab, _⟩ | h | ⟨_, hab⟩)
  · exact absurd hab (not_lt_of_gt hba)
  · exact h
  · exact absurd hab (not_lt_of_gt hba)

/-- For pairwise distinct elements `a, b, c` in a linear order, swapping two entries reverses the
cyclic orientation: `IsCyclicTriple b a c ↔ ¬ IsCyclicTriple a b c`. -/
theorem isCyclicTriple_swap_iff {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsCyclicTriple b a c ↔ ¬ IsCyclicTriple a b c := by
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rw [isCyclicTriple_iff_of_gt hab', isCyclicTriple_iff_of_lt hab']
    push Not
    simp only [le_iff_lt_or_eq, hac, hbc.symm, or_false]
    exact and_comm
  · rw [isCyclicTriple_iff_of_lt hba', isCyclicTriple_iff_of_gt hba']
    refine ⟨fun h ⟨hbc', hca'⟩ ↦ h.elim (fun hac' ↦ lt_asymm hac' hca') (lt_asymm · hbc'),
      fun h ↦ ?_⟩
    rcases lt_or_gt_of_ne hbc with hbc' | hcb'
    · exact (lt_or_gt_of_ne hac).elim Or.inl fun hca' ↦ absurd ⟨hbc', hca'⟩ h
    · exact Or.inr hcb'

/-- Four-element descent-count invariance: for `a, b, c, d` in a linear order with `a ≠ b`,
`a ≠ c`, `a ≠ d`, `b ≠ c`, `b ≠ d` such that `(b, a, d)` and `(b, a, c)` have the same cyclic
orientation, swapping `c` and `d` preserves the sum of strict-descent indicators against `a` and
`b` (including when `c = d`). -/
theorem descents_swap_eq_of_cyclic_iff {α : Type*} [LinearOrder α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hor : IsCyclicTriple b a d ↔ IsCyclicTriple b a c) :
    (if c < a then (1 : ℕ) else 0) + (if d < b then 1 else 0) =
      (if d < a then 1 else 0) + (if c < b then 1 else 0) := by
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rw [isCyclicTriple_iff_of_gt hab', isCyclicTriple_iff_of_gt hab'] at hor
    by_cases hmid : a < c ∧ c < b
    · have hdmid : a < d ∧ d < b := hor.mpr hmid
      simp [not_lt_of_gt hmid.1, hdmid.2, not_lt_of_gt hdmid.1, hmid.2]
    · have hdnot : ¬ (a < d ∧ d < b) := fun hd ↦ hmid (hor.mp hd)
      have hc_eq : (c < a) ↔ (c < b) :=
        ⟨fun h ↦ lt_trans h hab', fun hcb ↦
          (lt_or_gt_of_ne hac.symm).resolve_right fun hac' ↦ hmid ⟨hac', hcb⟩⟩
      have hd_eq : (d < a) ↔ (d < b) :=
        ⟨fun h ↦ lt_trans h hab', fun hdb ↦
          (lt_or_gt_of_ne had.symm).resolve_right fun had' ↦ hdnot ⟨had', hdb⟩⟩
      rw [if_congr hc_eq rfl rfl, if_congr hd_eq rfl rfl, add_comm]
  · rw [isCyclicTriple_iff_of_lt hba', isCyclicTriple_iff_of_lt hba'] at hor
    by_cases hout : a < c ∨ c < b
    · have hdout : a < d ∨ d < b := hor.mpr hout
      have hc_eq : (c < a) ↔ (c < b) :=
        hout.elim
          (fun hac' ↦ ⟨fun hca ↦ absurd hca (not_lt_of_gt hac'),
            fun hcb ↦ absurd (lt_trans hac' hcb) (not_lt_of_gt hba')⟩)
          (fun hcb' ↦ ⟨fun _ ↦ hcb', fun _ ↦ lt_trans hcb' hba'⟩)
      have hd_eq : (d < a) ↔ (d < b) :=
        hdout.elim
          (fun had' ↦ ⟨fun hda ↦ absurd hda (not_lt_of_gt had'),
            fun hdb ↦ absurd (lt_trans had' hdb) (not_lt_of_gt hba')⟩)
          (fun hdb' ↦ ⟨fun _ ↦ hdb', fun _ ↦ lt_trans hdb' hba'⟩)
      rw [if_congr hc_eq rfl rfl, if_congr hd_eq rfl rfl, add_comm]
    · have hdnout : ¬ (a < d ∨ d < b) := fun hd ↦ hout (hor.mp hd)
      simp [(lt_or_gt_of_ne hac.symm).resolve_right fun hac' ↦ hout (Or.inl hac'),
        not_lt_of_gt ((lt_or_gt_of_ne hbd).resolve_right fun hdb ↦ hdnout (Or.inr hdb)),
        (lt_or_gt_of_ne had.symm).resolve_right fun had' ↦ hdnout (Or.inl had'),
        not_lt_of_gt ((lt_or_gt_of_ne hbc).resolve_right fun hcb ↦ hout (Or.inr hcb))]

private lemma cyclicTriple_swap_of_lt_mid {α : Type*} [LinearOrder α] {a b c d f : α}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfc : f ≠ c) (hfd : f ≠ d) :
    (if IsCyclicTriple a f c then (1 : ℕ) else 0) +
        (if IsCyclicTriple b f d then 1 else 0) =
      (if IsCyclicTriple a f d then 1 else 0) +
        (if IsCyclicTriple b f c then 1 else 0) := by
  have had : a < d := lt_trans hac hcd
  have hcb : c < b := lt_trans hcd hdb
  rw [if_congr (isCyclicTriple_rot2.trans (isCyclicTriple_iff_of_gt hac)) rfl rfl,
    if_congr (isCyclicTriple_rot2.trans (isCyclicTriple_iff_of_lt hdb)) rfl rfl,
    if_congr (isCyclicTriple_rot2.trans (isCyclicTriple_iff_of_gt had)) rfl rfl,
    if_congr (isCyclicTriple_rot2.trans (isCyclicTriple_iff_of_lt hcb)) rfl rfl]
  rcases lt_or_gt_of_ne hfa with hfa' | haf'
  · simp [not_lt_of_gt hfa', lt_trans hfa' hac, lt_trans hfa' had]
  · rcases lt_or_gt_of_ne hfc with hfc' | hcf'
    · simp [haf', hfc', lt_trans hfc' hcd]
    · rcases lt_or_gt_of_ne hfd with hfd' | hdf'
      · simp [haf', not_lt_of_gt hcf', hfd', not_lt_of_gt (lt_trans hfd' hdb)]
      · rcases lt_or_gt_of_ne hfb with hfb' | hbf'
        · simp [not_lt_of_gt hcf', not_lt_of_gt hdf', not_lt_of_gt hfb']
        · simp [not_lt_of_gt hcf', not_lt_of_gt hdf', hbf']

private lemma cyclicTriple_swap_of_lt_out {α : Type*} [LinearOrder α] {a b c d f : α}
    (hab : a < b) (hc : c < a ∨ b < c) (hd : d < a ∨ b < d)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfc : f ≠ c) (hfd : f ≠ d) :
    (if IsCyclicTriple a f c then (1 : ℕ) else 0) +
        (if IsCyclicTriple b f d then 1 else 0) =
      (if IsCyclicTriple a f d then 1 else 0) +
        (if IsCyclicTriple b f c then 1 else 0) := by
  have hdiff : ∀ x : α, (x < a ∨ b < x) → f ≠ x →
      (if IsCyclicTriple a f x then (1 : ℕ) else 0) =
        (if IsCyclicTriple b f x then 1 else 0) + (if a < f ∧ f < b then 1 else 0) := by
    intro x hx hfx
    rcases hx with hxa | hbx
    · rw [if_congr (isCyclicTriple_rot2.trans (isCyclicTriple_iff_of_lt hxa)) rfl rfl,
        if_congr (isCyclicTriple_rot2.trans
          (isCyclicTriple_iff_of_lt (lt_trans hxa hab))) rfl rfl]
      rcases lt_or_gt_of_ne hfx with hfx' | hxf'
      · simp [hfx', not_lt_of_gt (lt_trans hfx' hxa)]
      · rcases lt_or_gt_of_ne hfa with hfa' | haf'
        · simp [not_lt_of_gt hfa', not_lt_of_gt (lt_trans hfa' hab), not_lt_of_gt hxf']
        · rcases lt_or_gt_of_ne hfb with hfb' | hbf'
          · simp [haf', hfb', not_lt_of_gt hfb', not_lt_of_gt hxf']
          · simp [haf', hbf', not_lt_of_gt hbf', not_lt_of_gt hxf']
    · rw [if_congr (isCyclicTriple_rot2.trans
          (isCyclicTriple_iff_of_gt (lt_trans hab hbx))) rfl rfl,
        if_congr (isCyclicTriple_rot2.trans (isCyclicTriple_iff_of_gt hbx)) rfl rfl]
      rcases lt_or_gt_of_ne hfa with hfa' | haf'
      · simp [not_lt_of_gt hfa', not_lt_of_gt (lt_trans hfa' hab)]
      · rcases lt_or_gt_of_ne hfb with hfb' | hbf'
        · simp [haf', hfb', not_lt_of_gt hfb', lt_trans hfb' hbx]
        · rcases lt_or_gt_of_ne hfx with hfx' | hxf'
          · simp [haf', hbf', not_lt_of_gt hbf', hfx']
          · simp [not_lt_of_gt hxf', not_lt_of_gt hbf']
  have hc_diff := hdiff c hc hfc
  have hd_diff := hdiff d hd hfd
  omega

/-- Five-element cyclic-triple swap identity: for `a, b, c, d, f` in any linear order with
`a ≠ b`, `a ≠ c`, `a ≠ d`, `b ≠ c`, `b ≠ d`, `f ≠ a`, `f ≠ b`, `f ≠ c`, `f ≠ d` such that
`(b, a, d)` and `(b, a, c)` have the same cyclic orientation, swapping `c` and `d` preserves the
sum of cyclic-triple indicators `(a, f, ·)` and `(b, f, ·)` (including when `c = d`). -/
theorem cyclicTriple_swap_eq_of_cyclic_iff {α : Type*} [LinearOrder α] {a b c d f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfc : f ≠ c) (hfd : f ≠ d)
    (hor : IsCyclicTriple b a d ↔ IsCyclicTriple b a c) :
    (if IsCyclicTriple a f c then (1 : ℕ) else 0) +
        (if IsCyclicTriple b f d then 1 else 0) =
      (if IsCyclicTriple a f d then 1 else 0) +
        (if IsCyclicTriple b f c then 1 else 0) := by
  rcases eq_or_ne c d with rfl | hcd
  · rfl
  suffices hmain : ∀ {x y u v : α}, x < y → u ≠ v → x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      f ≠ x → f ≠ y → f ≠ u → f ≠ v →
      (IsCyclicTriple y x v ↔ IsCyclicTriple y x u) →
      (if IsCyclicTriple x f u then (1 : ℕ) else 0) +
          (if IsCyclicTriple y f v then 1 else 0) =
        (if IsCyclicTriple x f v then 1 else 0) +
          (if IsCyclicTriple y f u then 1 else 0) by
    rcases lt_or_gt_of_ne hab with hab' | hba'
    · exact hmain hab' hcd hac had hbc hbd hfa hfb hfc hfd hor
    · have hor_symm : IsCyclicTriple a b d ↔ IsCyclicTriple a b c := by
        rw [isCyclicTriple_swap_iff hab hac hbc, isCyclicTriple_swap_iff hab had hbd] at hor
        exact not_iff_not.mp hor
      have h := hmain hba' hcd.symm hbd hbc had hac hfb hfa hfd hfc hor_symm.symm
      omega
  intro x y u v hxy huv hxu hxv hyu hyv hfx hfy hfu hfv hor'
  rw [isCyclicTriple_iff_of_gt hxy, isCyclicTriple_iff_of_gt hxy] at hor'
  by_cases hmid : x < u ∧ u < y
  · have hvmid : x < v ∧ v < y := hor'.mpr hmid
    rcases lt_or_gt_of_ne huv with huv' | hvu'
    · exact cyclicTriple_swap_of_lt_mid hmid.1 huv' hvmid.2 hfx hfy hfu hfv
    · have h := cyclicTriple_swap_of_lt_mid hvmid.1 hvu' hmid.2 hfx hfy hfv hfu; omega
  · have hvnot : ¬ (x < v ∧ v < y) := fun hv ↦ hmid (hor'.mp hv)
    have hu_out : u < x ∨ y < u :=
      (lt_or_gt_of_ne hxu.symm).elim Or.inl fun hxu' ↦
        Or.inr ((lt_or_gt_of_ne hyu.symm).resolve_left fun huy ↦ hmid ⟨hxu', huy⟩)
    have hv_out : v < x ∨ y < v :=
      (lt_or_gt_of_ne hxv.symm).elim Or.inl fun hxv' ↦
        Or.inr ((lt_or_gt_of_ne hyv.symm).resolve_left fun hvy ↦ hvnot ⟨hxv', hvy⟩)
    exact cyclicTriple_swap_of_lt_out hxy hu_out hv_out hfx hfy hfu hfv

end CyclicOrder

section Statistics

variable {n : ℕ}

/-- A box `u` is a descent of `σ` if `extend σ (boxBelow u) < extend σ u`. -/
@[expose]
def IsDescent {μ : Fin n → ℕ} (σ : DiagramFilling μ) (u : Fin n × ℕ) : Prop :=
  extend σ (boxBelow u) < extend σ u

/-- Decidability of `IsDescent σ`. -/
instance instDecidablePredIsDescent {μ : Fin n → ℕ} (σ : DiagramFilling μ) :
    DecidablePred (IsDescent σ) :=
  fun u ↦ inferInstanceAs (Decidable (extend σ (boxBelow u) < extend σ u))

/-- Defining equation for `IsDescent`. -/
theorem isDescent_def {μ : Fin n → ℕ} (σ : DiagramFilling μ) (u : Fin n × ℕ) :
    IsDescent σ u = (extend σ (boxBelow u) < extend σ u) := rfl

@[simp, grind =] lemma isDescent_iff {μ : Fin n → ℕ} {σ : DiagramFilling μ} {u : Fin n × ℕ} :
    IsDescent σ u ↔ extend σ (boxBelow u) < extend σ u := Iff.rfl

/-- A trivial pair cannot be a descent. -/
theorem not_isDescent_of_isTrivialPair {μ : Fin n → ℕ} {σ : DiagramFilling μ} {u : Fin n × ℕ}
    (htriv : IsTrivialPair σ u) : ¬ IsDescent σ u := by
  rw [isDescent_iff, isTrivialPair_iff.mp htriv]; exact lt_irrefl _

/-- The finite set `Des(σ)` of all descent boxes of `σ` inside `diagramCells μ`. -/
@[expose]
def descentCells {μ : Fin n → ℕ} (σ : DiagramFilling μ) : Finset (Fin n × ℕ) :=
  (diagramCells μ).filter (IsDescent σ)

/-- Defining equation for `descentCells`. -/
theorem descentCells_def {μ : Fin n → ℕ} (σ : DiagramFilling μ) :
    descentCells σ = (diagramCells μ).filter (IsDescent σ) := rfl

@[simp, grind =] lemma mem_descentCells_iff {μ : Fin n → ℕ} {σ : DiagramFilling μ} {u : Fin n × ℕ} :
    u ∈ descentCells σ ↔ u ∈ diagramCells μ ∧ IsDescent σ u := Finset.mem_filter

/-- The major index `maj(σ) = ∑_{u ∈ Des(σ)} (legLen μ u + 1)` of a diagram filling `σ`. -/
@[expose]
def maj {μ : Fin n → ℕ} (σ : DiagramFilling μ) : ℕ := ∑ u ∈ descentCells σ, (legLen μ u + 1)

/-- Defining equation for `maj`. -/
theorem maj_def {μ : Fin n → ℕ} (σ : DiagramFilling μ) :
    maj σ = ∑ u ∈ descentCells σ, (legLen μ u + 1) := rfl

/-- Expression of `maj σ` as an indicator sum over `diagramCells μ`. -/
theorem maj_eq_sum_diagramCells {μ : Fin n → ℕ} (σ : DiagramFilling μ) :
    maj σ = ∑ u ∈ diagramCells μ, if IsDescent σ u then legLen μ u + 1 else 0 := by
  rw [maj_def, descentCells_def, Finset.sum_filter]

/-- The local coinversion count at box `u` in `σ`: the number of arm cells `v ∈ armCells μ u`
forming a positively oriented cyclic triple `(extend σ u, extend σ v, extend σ (boxBelow u))`. -/
@[expose]
def coinvAt {μ : Fin n → ℕ} (σ : DiagramFilling μ) (u : Fin n × ℕ) : ℕ :=
  ((armCells μ u).filter fun v ↦
    IsCyclicTriple (extend σ u) (extend σ v) (extend σ (boxBelow u))).card

/-- Defining equation for `coinvAt`. -/
theorem coinvAt_def {μ : Fin n → ℕ} (σ : DiagramFilling μ) (u : Fin n × ℕ) :
    coinvAt σ u =
      ((armCells μ u).filter fun v ↦
        IsCyclicTriple (extend σ u) (extend σ v) (extend σ (boxBelow u))).card := rfl

/-- At any trivial pair `u`, the local coinversion count `coinvAt σ u` vanishes. -/
theorem coinvAt_eq_zero_of_isTrivialPair {μ : Fin n → ℕ} {σ : DiagramFilling μ} {u : Fin n × ℕ}
    (htriv : IsTrivialPair σ u) : coinvAt σ u = 0 := by
  rw [coinvAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ↦ not_isCyclicTriple_of_eq_right htriv

/-- For `u ∈ diagramCells μ`, `coinvAt σ u` splits into left-arm (type II) and right-arm (type I)
coinversion counts. -/
theorem coinvAt_eq_add_left_right {μ : Fin n → ℕ} (σ : DiagramFilling μ) {u : Fin n × ℕ}
    (hu : u ∈ diagramCells μ) :
    coinvAt σ u =
      ((armLeftCells μ u).filter fun v ↦
        IsCyclicTriple (extend σ u) (extend σ v) (extend σ (boxBelow u))).card +
      ((armRightCells μ u).filter fun v ↦
        IsCyclicTriple (extend σ u) (extend σ v) (extend σ (boxBelow u))).card := by
  rw [coinvAt_def, armCells_def, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (disjoint_armLeftCells_armRightCells hu)

/-- The total coinversion statistic `coinv(σ) = ∑_{u ∈ diagramCells μ} coinvAt σ u`. -/
@[expose]
def coinv {μ : Fin n → ℕ} (σ : DiagramFilling μ) : ℕ := ∑ u ∈ diagramCells μ, coinvAt σ u

/-- Defining equation for `coinv`. -/
theorem coinv_def {μ : Fin n → ℕ} (σ : DiagramFilling μ) :
    coinv σ = ∑ u ∈ diagramCells μ, coinvAt σ u := rfl

/-- `coinv σ` equals the sum of `coinvAt σ u` restricted to nontrivial pairs
`u ∈ diagramCells μ`. -/
theorem coinv_eq_sum_nonTrivial {μ : Fin n → ℕ} (σ : DiagramFilling μ) :
    coinv σ = ∑ u ∈ (diagramCells μ).filter (fun u ↦ ¬ IsTrivialPair σ u), coinvAt σ u := by
  rw [coinv_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : IsTrivialPair σ u
  · simp only [h, not_true_eq_false, ↓reduceIte, coinvAt_eq_zero_of_isTrivialPair h]
  · simp only [h, not_false_eq_true, ↓reduceIte]

end Statistics

/-! ### Haglund–Haiman–Loehr Weights, Monomials, and Nonsymmetric Macdonald Polynomials -/

section HHLWeights

variable {n : ℕ}

/-- The monomial weight `x^σ = ∏_{u ∈ diagramCells μ} X_{extend σ u}` of a diagram filling `σ`
in `MvPolynomial (Fin n) R`. -/
@[expose]
noncomputable def monomialWeight (R : Type*) [CommSemiring R] {μ : Fin n → ℕ}
    (σ : DiagramFilling μ) : MvPolynomial (Fin n) R :=
  ∏ u ∈ diagramCells μ, MvPolynomial.X (extend σ u)

/-- Defining equation for `monomialWeight`. -/
theorem monomialWeight_def (R : Type*) [CommSemiring R] {μ : Fin n → ℕ}
    (σ : DiagramFilling μ) :
    monomialWeight R σ = ∏ u ∈ diagramCells μ, MvPolynomial.X (extend σ u) := rfl

/-- Grouping boxes by entry expresses `monomialWeight R σ` as `∏ k, X k ^ #{u | extend σ u = k}`. -/
theorem monomialWeight_eq_prod_pow (R : Type*) [CommSemiring R] {μ : Fin n → ℕ}
    (σ : DiagramFilling μ) :
    monomialWeight R σ =
      ∏ k : Fin n, MvPolynomial.X k ^ ((diagramCells μ).filter fun u ↦ extend σ u = k).card := by
  rw [monomialWeight_def, ← Finset.prod_fiberwise_of_maps_to (g := extend σ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_congr rfl fun u hu ↦
    congr_arg MvPolynomial.X (Finset.mem_filter.mp hu).2, Finset.prod_const]

/-- Reindexing `diagramCells μ` by a permutation preserving `extend` leaves `monomialWeight`
unchanged. -/
theorem monomialWeight_eq_of_perm (R : Type*) [CommSemiring R] {μ : Fin n → ℕ}
    {σ σ' : DiagramFilling μ} (e : {u // u ∈ diagramCells μ} ≃ {u // u ∈ diagramCells μ})
    (he : ∀ u : {u // u ∈ diagramCells μ}, extend σ' (e u).1 = extend σ u.1) :
    monomialWeight R σ' = monomialWeight R σ := by
  rw [monomialWeight_def, monomialWeight_def, ← Finset.prod_attach (diagramCells μ),
    ← Finset.prod_attach (diagramCells μ), Finset.attach_eq_univ]
  exact Fintype.prod_equiv e.symm _ _ fun u ↦ by
    simpa using congr_arg MvPolynomial.X (he (e.symm u))

/-- Local Haglund–Haiman–Loehr rational weight of a box `u` in a diagram filling `σ` over a field
`K` with parameters `q, t : K`. -/
@[expose]
def hhlBoxWeight {K : Type*} [Field K] (q t : K) {μ : Fin n → ℕ}
    (σ : DiagramFilling μ) (u : Fin n × ℕ) : K :=
  (if IsDescent σ u then q ^ (legLen μ u + 1) else 1) * t ^ coinvAt σ u *
    ((1 - t) / (1 - q ^ (legLen μ u + 1) * t ^ (armLen μ u + 1)))

/-- Defining equation for `hhlBoxWeight`. -/
theorem hhlBoxWeight_def {K : Type*} [Field K] (q t : K) {μ : Fin n → ℕ}
    (σ : DiagramFilling μ) (u : Fin n × ℕ) :
    hhlBoxWeight q t σ u =
      (if IsDescent σ u then q ^ (legLen μ u + 1) else 1) * t ^ coinvAt σ u *
        ((1 - t) / (1 - q ^ (legLen μ u + 1) * t ^ (armLen μ u + 1))) := rfl

/-- Total Haglund–Haiman–Loehr `(q, t)`-weight of a diagram filling `σ`. -/
@[expose]
def hhlWeight {K : Type*} [Field K] (q t : K) {μ : Fin n → ℕ} (σ : DiagramFilling μ) : K :=
  q ^ maj σ * t ^ coinv σ *
    ∏ u ∈ (diagramCells μ).filter (fun u ↦ ¬ IsTrivialPair σ u),
      (1 - t) / (1 - q ^ (legLen μ u + 1) * t ^ (armLen μ u + 1))

/-- Defining equation for `hhlWeight`. -/
theorem hhlWeight_def {K : Type*} [Field K] (q t : K) {μ : Fin n → ℕ}
    (σ : DiagramFilling μ) :
    hhlWeight q t σ =
      q ^ maj σ * t ^ coinv σ *
        ∏ u ∈ (diagramCells μ).filter (fun u ↦ ¬ IsTrivialPair σ u),
          (1 - t) / (1 - q ^ (legLen μ u + 1) * t ^ (armLen μ u + 1)) := rfl

/-- Factorization of `hhlWeight q t σ` as the product of `hhlBoxWeight q t σ u` over all
nontrivial boxes `u ∈ diagramCells μ` with `¬ IsTrivialPair σ u`. -/
theorem hhlWeight_eq_prod_hhlBoxWeight {K : Type*} [Field K] (q t : K) {μ : Fin n → ℕ}
    (σ : DiagramFilling μ) :
    hhlWeight q t σ =
      ∏ u ∈ (diagramCells μ).filter (fun u ↦ ¬ IsTrivialPair σ u), hhlBoxWeight q t σ u := by
  let S := (diagramCells μ).filter fun u ↦ ¬ IsTrivialPair σ u
  have hmaj : maj σ = ∑ u ∈ S, if IsDescent σ u then legLen μ u + 1 else 0 := by
    rw [maj_eq_sum_diagramCells, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases htriv : IsTrivialPair σ u
    · simp only [htriv, not_true_eq_false, not_isDescent_of_isTrivialPair htriv, ↓reduceIte]
    · simp only [htriv, not_false_eq_true, ↓reduceIte]
  have hq : q ^ maj σ = ∏ u ∈ S, if IsDescent σ u then q ^ (legLen μ u + 1) else 1 := by
    rw [hmaj, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp
  have ht : t ^ coinv σ = ∏ u ∈ S, t ^ coinvAt σ u := by
    rw [coinv_eq_sum_nonTrivial, ← Finset.prod_pow_eq_pow_sum]
  rw [hhlWeight_def, hq, ht, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rfl

/-- The Haglund–Haiman–Loehr nonsymmetric Macdonald polynomial `E_μ(x; q, t)` in
`MvPolynomial (Fin n) K`, defined as the weighted sum over all nonattacking fillings of `μ`. -/
@[expose]
noncomputable def nonsymmMacdonaldHHL {K : Type*} [Field K] (q t : K) (μ : Fin n → ℕ) :
    MvPolynomial (Fin n) K :=
  ∑ σ ∈ nafFinset μ, MvPolynomial.C (hhlWeight q t σ) * monomialWeight K σ

/-- Defining equation for `nonsymmMacdonaldHHL`. -/
theorem nonsymmMacdonaldHHL_def {K : Type*} [Field K] (q t : K) (μ : Fin n → ℕ) :
    nonsymmMacdonaldHHL q t μ =
      ∑ σ ∈ nafFinset μ, MvPolynomial.C (hhlWeight q t σ) * monomialWeight K σ := rfl

end HHLWeights

/-! ### Bivariate Rational Function Field `ℚ(q, t)` and Nonvanishing Denominators -/

section RatFuncQT

/-- The canonical bivariate rational function field
`ℚ(q, t) = FractionRing (MvPolynomial (Fin 2) ℚ)` hosting the generic Macdonald parameters `q`
and `t`. -/
abbrev RatFuncQT : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The first Macdonald indeterminate `q` in `RatFuncQT`. -/
@[expose]
noncomputable def qParam : RatFuncQT :=
  algebraMap (MvPolynomial (Fin 2) ℚ) RatFuncQT (MvPolynomial.X 0)

/-- Defining equation for `qParam`. -/
theorem qParam_def :
    qParam = algebraMap (MvPolynomial (Fin 2) ℚ) RatFuncQT (MvPolynomial.X 0) := rfl

/-- The second Macdonald indeterminate `t` in `RatFuncQT`. -/
@[expose]
noncomputable def tParam : RatFuncQT :=
  algebraMap (MvPolynomial (Fin 2) ℚ) RatFuncQT (MvPolynomial.X 1)

/-- Defining equation for `tParam`. -/
theorem tParam_def :
    tParam = algebraMap (MvPolynomial (Fin 2) ℚ) RatFuncQT (MvPolynomial.X 1) := rfl

/-- In `ℚ(q, t)`, every HHL denominator `1 - q^a t^b` with `0 < a` is nonzero. -/
theorem one_sub_qParam_pow_mul_tParam_pow_ne_zero {a : ℕ} (ha : 0 < a) (b : ℕ) :
    1 - qParam ^ a * tParam ^ b ≠ 0 := by
  let P : MvPolynomial (Fin 2) ℚ := 1 - MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b
  have hmap : algebraMap (MvPolynomial (Fin 2) ℚ) RatFuncQT P = 1 - qParam ^ a * tParam ^ b := by
    simp [P, qParam_def, tParam_def]
  rw [← hmap]
  intro hzero
  have hP0 : P = 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) RatFuncQT)
      (hzero.trans (map_zero _).symm)
  have heval0 : MvPolynomial.eval ![0, 1] P = 0 := by rw [hP0, map_zero]
  have heval1 : MvPolynomial.eval ![0, 1] P = 1 := by simp [P, zero_pow ha.ne']
  exact one_ne_zero (heval1.symm.trans heval0)

end RatFuncQT

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- On `Fin 2` with weak composition `![1, 1]`, there exists a nonattacking filling (namely the
column-projection filling sending `(i, 1)` to `i`). -/
example : ∃ σ : DiagramFilling (![1, 1] : Fin 2 → ℕ), IsNonattacking ![1, 1] σ := by
  refine ⟨⟨fun u ↦ u.1.1⟩, fun u _ v _ hatt ↦ ?_⟩
  have hproj : ∀ w : Fin 2 × ℕ,
      extend (μ := (![1, 1] : Fin 2 → ℕ)) ⟨fun x ↦ x.1.1⟩ w = w.1 :=
    fun w ↦ if hw : w ∈ diagramCells (![1, 1] : Fin 2 → ℕ) then by simp [hw]
      else extend_of_notMem _ hw
  rw [hproj u, hproj v]
  rcases hatt with ⟨hne, hrow | ⟨_, hlt⟩ | ⟨_, hlt⟩⟩
  · exact fun hcol ↦ hne (Prod.ext hcol hrow)
  · exact ne_of_lt hlt
  · exact ne_of_gt hlt

/-- On `Fin 2` with weak composition `![1, 1]`, there exists a filling that is not nonattacking
(namely the constant filling `0`). -/
example : ∃ σ : DiagramFilling (![1, 1] : Fin 2 → ℕ), ¬ IsNonattacking ![1, 1] σ := by
  refine ⟨⟨fun _ ↦ 0⟩, fun hσ ↦ ?_⟩
  have h01_dg : ((0 : Fin 2), 1) ∈ diagramCells (![1, 1] : Fin 2 → ℕ) := by simp
  have h11_dg : ((1 : Fin 2), 1) ∈ diagramCells (![1, 1] : Fin 2 → ℕ) := by simp
  have hne := hσ.ne_of_same_row (diagramCells_subset_augDiagramCells _ h01_dg)
    (diagramCells_subset_augDiagramCells _ h11_dg) (by decide : (0 : Fin 2) ≠ 1)
  simp [h01_dg, h11_dg] at hne

/-- Positive witness for `IsCyclicTriple` on `Fin 3`: `(0, 1, 2)` is a cyclic triple. -/
example : IsCyclicTriple (0 : Fin 3) 1 2 := by decide

/-- Negative witness for `IsCyclicTriple` on `Fin 3`: `(0, 2, 1)` is not a cyclic triple. -/
example : ¬ IsCyclicTriple (0 : Fin 3) 2 1 := by decide

end Witnesses

end PaperLib.NonattackingFilling
