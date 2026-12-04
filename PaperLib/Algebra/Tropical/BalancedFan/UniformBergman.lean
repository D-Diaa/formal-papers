module

public import PaperLib.Algebra.Tropical.MatroidBergman
public import PaperLib.Algebra.Tropical.BalancedFan.Balancing
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# Bergman Fan of the Uniform Matroid as a Balanced Rational Fan

This module constructs the canonical Bergman fan of the uniform matroid $U_{k,n}$
($1 \le k \le n$) as a balanced rational polyhedral fan
(`WeightedConeComplex.standardTropicalLinearSpace`) in $\mathbb{R}^n$, together with indicator
vectors of coordinate subsets (`PointedCone.intSubsetVec`, `PointedCone.stdSubsetVec`), prefix
flag cones (`WeightedConeComplex.standardTropicalCone`), inequality and relative-interior
characterizations, saturated integral basis characterizations via dual difference functionals,
support equality with `Matroid.bergmanSupport`, zero-tension ridge balancing, and concrete
$U_{2,3}$ witnesses.

## Main declarations

- `PointedCone.intSubsetVec`, `PointedCone.stdSubsetVec`: integer and real $0$/$1$-indicator
  vectors of finite subsets of `Fin n`
- `WeightedConeComplex.standardPrefixSet`, `WeightedConeComplex.standardTropicalCone`: prefix flag
  sets and flag cones with lineality $\mathbb{R}\mathbf{1}_n$
- `WeightedConeComplex.mem_standardTropicalCone_iff`,
  `WeightedConeComplex.mem_intrinsicInterior_standardTropicalCone_iff`,
  `WeightedConeComplex.isRationalCone_standardTropicalCone`,
  `WeightedConeComplex.coneDim_standardTropicalCone`,
  `WeightedConeComplex.mem_coneLattice_standardTropicalCone_iff`,
  `WeightedConeComplex.eq_intBasis_sum_of_mem_coneLattice_standardTropicalCone`
- `WeightedConeComplex.standardTropicalLinearSpace`,
  `WeightedConeComplex.complexDim_standardTropicalLinearSpace`,
  `WeightedConeComplex.mem_support_standardTropicalLinearSpace_iff`,
  `WeightedConeComplex.support_standardTropicalLinearSpace_eq_bergmanSupport`,
  `WeightedConeComplex.isBalancedRationalFan_standardTropicalLinearSpace`
- `WeightedConeComplex.mem_support_standardTropicalLinearSpace_two_three_witness`,
  `WeightedConeComplex.notMem_support_standardTropicalLinearSpace_two_three_witness`,
  `WeightedConeComplex.lineality_mem_standardTropicalCone_two_three_witness`,
  `WeightedConeComplex.isBalancedRationalFan_standardTropicalLinearSpace_two_three_witness`
-/

public section

/-! ### 1. Coordinate Subset Indicator Vectors -/

namespace PointedCone

section SubsetVecs

variable {n : ℕ}

/-- Integer $0$/$1$-indicator vector $\mathbf{1}_S \in \mathbb{Z}^n$ of `S : Finset (Fin n)`. -/
def intSubsetVec (S : Finset (Fin n)) : Fin n → ℤ := fun i ↦ if i ∈ S then 1 else 0

/-- Defining formula for `PointedCone.intSubsetVec`. -/
theorem intSubsetVec_def (S : Finset (Fin n)) :
    intSubsetVec S = fun i ↦ if i ∈ S then 1 else 0 := by rfl

/-- Coordinate evaluation formula for `PointedCone.intSubsetVec`. -/
@[simp, grind =] theorem intSubsetVec_apply (S : Finset (Fin n)) (i : Fin n) :
    intSubsetVec S i = if i ∈ S then 1 else 0 := by rfl

/-- Real $0$/$1$-indicator vector $e_S \in \mathbb{R}^n$ of `S : Finset (Fin n)`. -/
def stdSubsetVec (S : Finset (Fin n)) : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0

/-- Defining formula for `PointedCone.stdSubsetVec`. -/
theorem stdSubsetVec_def (S : Finset (Fin n)) :
    stdSubsetVec S = fun i ↦ if i ∈ S then 1 else 0 := by rfl

/-- Coordinate evaluation formula for `PointedCone.stdSubsetVec`. -/
@[simp, grind =] theorem stdSubsetVec_apply (S : Finset (Fin n)) (i : Fin n) :
    stdSubsetVec S i = if i ∈ S then 1 else 0 := by rfl

/-- Realification `intVecToReal` sends `intSubsetVec S` to `stdSubsetVec S`. -/
@[simp] theorem intVecToReal_intSubsetVec (S : Finset (Fin n)) :
    intVecToReal (intSubsetVec S) = stdSubsetVec S := by
  ext i; simp [intVecToReal_apply, intSubsetVec_apply, stdSubsetVec_apply]

/-- Indicator vector of `Finset.univ` is the all-ones vector. -/
theorem stdSubsetVec_univ : stdSubsetVec (Finset.univ : Finset (Fin n)) = fun _ ↦ 1 := by
  ext i; simp [stdSubsetVec_apply]

/-- Indicator vector of the empty finset is zero. -/
theorem stdSubsetVec_empty : stdSubsetVec (∅ : Finset (Fin n)) = 0 := by
  ext i; simp [stdSubsetVec_apply]

/-- Complement addition identity $e_S + e_{S^c} = e_{[n]}$. -/
theorem stdSubsetVec_add_compl (S : Finset (Fin n)) :
    stdSubsetVec S + stdSubsetVec Sᶜ = stdSubsetVec (Finset.univ : Finset (Fin n)) := by
  ext i; by_cases hi : i ∈ S <;> simp [stdSubsetVec_apply, hi]

private lemma intSubsetVec_add_compl (S : Finset (Fin n)) :
    intSubsetVec S + intSubsetVec Sᶜ = intSubsetVec (Finset.univ : Finset (Fin n)) := by
  ext i; by_cases hi : i ∈ S <;> simp [intSubsetVec_apply, hi]

private lemma intSubsetVec_insert_of_notMem {S : Finset (Fin n)} {m : Fin n} (hm : m ∉ S) :
    intSubsetVec (insert m S) = intSubsetVec S + intSubsetVec {m} := by
  ext i; by_cases him : i = m <;> simp [intSubsetVec_apply, him, hm]

private lemma sum_intSubsetVec_singleton (M : Finset (Fin n)) :
    ∑ m ∈ M, intSubsetVec {m} = intSubsetVec M := by
  classical
  ext i; by_cases hi : i ∈ M <;> simp [intSubsetVec_apply, hi]

end SubsetVecs

end PointedCone

/-! ### 2. Standard Prefix Cones, Inequalities, Relative Interior, and Lattice Basis -/

namespace WeightedConeComplex

section StandardTropicalCone

open PointedCone

/-- Prefix subset $\{\iota(j) \mid j \le a\} \subseteq \mathrm{Fin}\,n$ associated with an
embedding $\iota : \mathrm{Fin}(k - 1) \hookrightarrow \mathrm{Fin}\,n$ and index
$a : \mathrm{Fin}(k - 1)$. -/
def standardPrefixSet {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (a : Fin (k - 1)) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin (k - 1) ↦ j ≤ a).image ι

/-- Defining formula for `WeightedConeComplex.standardPrefixSet`. -/
theorem standardPrefixSet_def {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (a : Fin (k - 1)) :
    standardPrefixSet ι a = (Finset.univ.filter fun j : Fin (k - 1) ↦ j ≤ a).image ι := by rfl

/-- Membership characterization for `WeightedConeComplex.standardPrefixSet`. -/
@[simp, grind =] theorem mem_standardPrefixSet_iff {k n : ℕ} {ι : Fin (k - 1) ↪ Fin n}
    {a : Fin (k - 1)} {m : Fin n} :
    m ∈ standardPrefixSet ι a ↔ ∃ j : Fin (k - 1), j ≤ a ∧ ι j = m := by
  simp [standardPrefixSet_def]

private lemma apply_mem_standardPrefixSet_iff {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n)
    (a b : Fin (k - 1)) : ι b ∈ standardPrefixSet ι a ↔ b ≤ a := by
  simp [mem_standardPrefixSet_iff, ι.injective.eq_iff]

private lemma notMem_standardPrefixSet_of_notMem_range {k n : ℕ} {ι : Fin (k - 1) ↪ Fin n}
    {a : Fin (k - 1)} {m : Fin n} (hm : m ∉ Set.range ι) : m ∉ standardPrefixSet ι a :=
  fun hmem ↦ hm <| by obtain ⟨j, _, rfl⟩ := mem_standardPrefixSet_iff.mp hmem; exact ⟨j, rfl⟩

/-- Standard tropical flag cone $\sigma_\iota \subseteq \mathbb{R}^n$ generated by
$\pm e_{[n]}$ and the prefix indicator vectors $e_{P_a(\iota)}$ ($a : \mathrm{Fin}(k - 1)$). -/
def standardTropicalCone {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.hull ℝ
    (insert (-PointedCone.stdSubsetVec Finset.univ)
      (insert (PointedCone.stdSubsetVec Finset.univ)
        ((fun a ↦ PointedCone.stdSubsetVec (standardPrefixSet ι a)) '' Set.univ)))

/-- Defining formula for `WeightedConeComplex.standardTropicalCone`. -/
theorem standardTropicalCone_def {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) :
    standardTropicalCone ι = PointedCone.hull ℝ
      (insert (-PointedCone.stdSubsetVec Finset.univ)
        (insert (PointedCone.stdSubsetVec Finset.univ)
          ((fun a ↦ PointedCone.stdSubsetVec (standardPrefixSet ι a)) '' Set.univ))) := by rfl

private lemma neg_stdSubsetVec_univ_mem_standardTropicalCone {k n : ℕ}
    (ι : Fin (k - 1) ↪ Fin n) :
    -stdSubsetVec (Finset.univ : Finset (Fin n)) ∈ standardTropicalCone ι :=
  standardTropicalCone_def ι ▸ PointedCone.subset_hull (Set.mem_insert _ _)

private lemma stdSubsetVec_univ_mem_standardTropicalCone {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) :
    stdSubsetVec (Finset.univ : Finset (Fin n)) ∈ standardTropicalCone ι :=
  standardTropicalCone_def ι ▸
    PointedCone.subset_hull (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

private lemma stdSubsetVec_standardPrefixSet_mem_standardTropicalCone {k n : ℕ}
    (ι : Fin (k - 1) ↪ Fin n) (a : Fin (k - 1)) :
    stdSubsetVec (standardPrefixSet ι a) ∈ standardTropicalCone ι :=
  standardTropicalCone_def ι ▸ PointedCone.subset_hull
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, Set.mem_univ _, rfl⟩))

private lemma smul_stdSubsetVec_univ_mem_standardTropicalCone {k n : ℕ}
    (ι : Fin (k - 1) ↪ Fin n) (r : ℝ) :
    r • stdSubsetVec (Finset.univ : Finset (Fin n)) ∈ standardTropicalCone ι := by
  have hsplit : r • stdSubsetVec (Finset.univ : Finset (Fin n)) =
      (max r 0) • stdSubsetVec (Finset.univ : Finset (Fin n)) +
        (max (-r) 0) • (-stdSubsetVec (Finset.univ : Finset (Fin n))) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      stdSubsetVec_apply, Finset.mem_univ, ↓reduceIte, mul_one]
    rcases le_total 0 r with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]; ring
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]; ring
  rw [hsplit]
  exact (standardTropicalCone ι).add_mem
    (PointedCone.smul_mem _ (le_max_right _ _) (stdSubsetVec_univ_mem_standardTropicalCone ι))
    (PointedCone.smul_mem _ (le_max_right _ _) (neg_stdSubsetVec_univ_mem_standardTropicalCone ι))

private lemma exists_notMem_range_of_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) : ∃ m₀ : Fin n, m₀ ∉ Set.range ι := by
  have hlt : (Finset.univ.image ι).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_fin, Finset.card_fin]; omega
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨m₀, fun ⟨j, hj⟩ ↦ hm₀ (hj ▸ Finset.mem_image_of_mem ι (Finset.mem_univ j))⟩

private def nextCoord {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (m₀ : Fin n) (a : Fin (k - 1)) :
    Fin n :=
  if h : a.1 + 1 < k - 1 then ι ⟨a.1 + 1, h⟩ else m₀

private lemma prefix_diff_eval {R : Type*} [Ring R] {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n)
    {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι) (a₀ c : Fin (k - 1)) :
    (if ι a₀ ∈ standardPrefixSet ι c then (1 : R) else 0) -
      (if nextCoord ι m₀ a₀ ∈ standardPrefixSet ι c then (1 : R) else 0) =
      if c = a₀ then 1 else 0 := by
  have hnext : nextCoord ι m₀ a₀ ∈ standardPrefixSet ι c ↔ a₀ < c := by
    by_cases h : a₀.1 + 1 < k - 1
    · simp only [nextCoord, h, ↓reduceDIte, apply_mem_standardPrefixSet_iff, Fin.lt_def,
        Fin.le_def]; omega
    · simp only [nextCoord, h, ↓reduceDIte, notMem_standardPrefixSet_of_notMem_range hm₀,
        false_iff, not_lt, Fin.le_def]; omega
  rcases lt_trichotomy c a₀ with hlt | rfl | hgt
  · simp [(apply_mem_standardPrefixSet_iff ι c a₀).not.mpr hlt.not_ge,
      mt hnext.mp hlt.not_gt, hlt.ne]
  · simp [(apply_mem_standardPrefixSet_iff ι c c).mpr le_rfl, mt hnext.mp (lt_irrefl c)]
  · simp [(apply_mem_standardPrefixSet_iff ι c a₀).mpr hgt.le, hnext.mpr hgt, hgt.ne']

private lemma telescope_sum_prefix {R : Type*} [Ring R] {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n)
    (m₀ : Fin n) (hm₀ : m₀ ∉ Set.range ι) (x : Fin n → R)
    (hconst : ∀ m₁ m₂, m₁ ∉ Set.range ι → m₂ ∉ Set.range ι → x m₁ = x m₂) :
    x = x m₀ • (fun _ ↦ (1 : R)) +
      ∑ a : Fin (k - 1), (x (ι a) - x (nextCoord ι m₀ a)) •
        (fun i ↦ if i ∈ standardPrefixSet ι a then (1 : R) else 0) := by
  let g : ℕ → R := fun j ↦ if hj : j < k - 1 then x (ι ⟨j, hj⟩) else x m₀
  have hcoeff : ∀ a : Fin (k - 1), x (ι a) - x (nextCoord ι m₀ a) = g a.1 - g (a.1 + 1) :=
    fun a ↦ by by_cases h : a.1 + 1 < k - 1 <;> simp [g, nextCoord, a.2, h]
  ext i; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨b, rfl⟩ := hi
    have hsplit : ∀ a : Fin (k - 1),
        (x (ι a) - x (nextCoord ι m₀ a)) * (if ι b ∈ standardPrefixSet ι a then (1 : R) else 0) =
        if b ≤ a then g a.1 - g (a.1 + 1) else 0 := fun a ↦ by
      by_cases hba : b ≤ a <;> simp [hba, hcoeff a]
    simp_rw [hsplit, ← Finset.sum_filter]
    have hbij : (∑ a ∈ Finset.univ.filter (fun a : Fin (k - 1) ↦ b ≤ a), (g a.1 - g (a.1 + 1))) =
        ∑ j ∈ Finset.Ico b.1 (k - 1), (g j - g (j + 1)) :=
      Finset.sum_nbij' (fun a ↦ a.1) (fun j ↦ if hj : j < k - 1 then ⟨j, hj⟩ else b)
        (fun a ha ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ha).2, a.2⟩)
        (fun j hj ↦ by
          obtain ⟨hbj, hjk⟩ := Finset.mem_Ico.mp hj
          simp only [hjk, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.le_def.mpr hbj)
        (fun a _ ↦ by simp [a.2]) (fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).2]) (fun _ _ ↦ rfl)
    rw [hbij, show (∑ j ∈ Finset.Ico b.1 (k - 1), (g j - g (j + 1))) =
        -(∑ j ∈ Finset.Ico b.1 (k - 1), (g (j + 1) - g j)) from by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (neg_sub _ _).symm,
      Finset.sum_Ico_sub g b.2.le, show g b.1 = x (ι b) by simp [g, b.2],
      show g (k - 1) = x m₀ by simp [g]]; abel
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h (notMem_standardPrefixSet_of_notMem_range hi),
      mul_zero, Finset.sum_const_zero, add_zero]
    exact hconst i m₀ hi hm₀

private lemma stdSubsetVec_expansion {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n}
    (hm₀ : m₀ ∉ Set.range ι) (x : Fin n → ℝ)
    (hconst : ∀ m₁ m₂, m₁ ∉ Set.range ι → m₂ ∉ Set.range ι → x m₁ = x m₂) :
    x = x m₀ • stdSubsetVec (Finset.univ : Finset (Fin n)) +
      ∑ a : Fin (k - 1), (x (ι a) - x (nextCoord ι m₀ a)) •
        stdSubsetVec (standardPrefixSet ι a) := by
  ext i; simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    stdSubsetVec_apply, Finset.mem_univ, ↓reduceIte] using
    congrFun (telescope_sum_prefix ι m₀ hm₀ x hconst) i

/-- Inequality characterization of `WeightedConeComplex.standardTropicalCone`
($1 \le k \le n$). -/
theorem mem_standardTropicalCone_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {ι : Fin (k - 1) ↪ Fin n} {x : Fin n → ℝ} :
    x ∈ standardTropicalCone ι ↔
      (∀ a b : Fin (k - 1), a ≤ b → x (ι b) ≤ x (ι a)) ∧
      (∀ a : Fin (k - 1), ∀ m ∉ Set.range ι, x m ≤ x (ι a)) ∧
      (∀ m₁ m₂, m₁ ∉ Set.range ι → m₂ ∉ Set.range ι → x m₁ = x m₂) := by
  constructor
  · intro hx
    let P : PointedCone ℝ (Fin n → ℝ) :=
      { carrier := {y | (∀ a b, a ≤ b → y (ι b) ≤ y (ι a)) ∧
          (∀ a, ∀ m ∉ Set.range ι, y m ≤ y (ι a)) ∧
          (∀ m₁ m₂, m₁ ∉ Set.range ι → m₂ ∉ Set.range ι → y m₁ = y m₂)}
        zero_mem' := ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl⟩
        add_mem' := fun {y z} hy hz ↦ ⟨fun a b h ↦ add_le_add (hy.1 a b h) (hz.1 a b h),
          fun a m h ↦ add_le_add (hy.2.1 a m h) (hz.2.1 a m h),
          fun m₁ m₂ h₁ h₂ ↦ by simp [hy.2.2 m₁ m₂ h₁ h₂, hz.2.2 m₁ m₂ h₁ h₂]⟩
        smul_mem' := fun c {y} hy ↦ ⟨fun a b h ↦ mul_le_mul_of_nonneg_left (hy.1 a b h) c.2,
          fun a m h ↦ mul_le_mul_of_nonneg_left (hy.2.1 a m h) c.2,
          fun m₁ m₂ h₁ h₂ ↦ by simp [hy.2.2 m₁ m₂ h₁ h₂]⟩ }
    have hsub : standardTropicalCone ι ≤ P := by
      rw [standardTropicalCone_def]; refine Submodule.span_le.mpr ?_
      rintro y (rfl | rfl | ⟨c, _, rfl⟩)
      · exact ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
      · exact ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
      · refine ⟨fun a b hab ↦ ?_, fun a m hm ↦ ?_, fun m₁ m₂ h₁ h₂ ↦ ?_⟩
        · simp only [stdSubsetVec_apply, apply_mem_standardPrefixSet_iff]
          by_cases ha : a ≤ c <;> by_cases hb : b ≤ c <;>
            simp only [ha, hb, ↓reduceIte, le_rfl, zero_le_one]
          exact absurd (hab.trans hb) ha
        · simp only [stdSubsetVec_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (notMem_standardPrefixSet_of_notMem_range hm)]
          split_ifs <;> simp
        · simp [stdSubsetVec_apply, notMem_standardPrefixSet_of_notMem_range h₁,
            notMem_standardPrefixSet_of_notMem_range h₂]
    exact hsub hx
  · rintro ⟨hanti, hge, hconst⟩
    obtain ⟨m₀, hm₀⟩ := exists_notMem_range_of_le hk hkn ι
    have hcoeff : ∀ a : Fin (k - 1), 0 ≤ x (ι a) - x (nextCoord ι m₀ a) := fun a ↦ by
      dsimp only [nextCoord]; split_ifs with h
      · exact sub_nonneg.mpr (hanti a ⟨a.1 + 1, h⟩ (Fin.le_def.mpr (by dsimp; omega)))
      · exact sub_nonneg.mpr (hge a m₀ hm₀)
    rw [stdSubsetVec_expansion ι hm₀ x hconst]
    exact (standardTropicalCone ι).add_mem
      (smul_stdSubsetVec_univ_mem_standardTropicalCone ι (x m₀))
      ((standardTropicalCone ι).sum_mem fun a _ ↦ PointedCone.smul_mem _ (hcoeff a)
        (stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι a))

private noncomputable def coordDiffAff {n : ℕ} (i j : Fin n) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).toContinuousAffineMap

private lemma coordDiffAff_apply {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    coordDiffAff i j x = x i - x j := rfl

/-- Relative-interior characterization of `WeightedConeComplex.standardTropicalCone`
($1 \le k \le n$): all prefix inequalities become strict while coordinates outside `Set.range ι`
remain mutually equal. -/
theorem mem_intrinsicInterior_standardTropicalCone_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {ι : Fin (k - 1) ↪ Fin n} {x : Fin n → ℝ} :
    x ∈ intrinsicInterior ℝ (standardTropicalCone ι : Set (Fin n → ℝ)) ↔
      (∀ a b : Fin (k - 1), a < b → x (ι b) < x (ι a)) ∧
      (∀ a : Fin (k - 1), ∀ m ∉ Set.range ι, x m < x (ι a)) ∧
      (∀ m₁ m₂, m₁ ∉ Set.range ι → m₂ ∉ Set.range ι → x m₁ = x m₂) := by
  classical
  let J := {p : Fin (k - 1) × Fin (k - 1) // p.1 < p.2} ⊕
    (Fin (k - 1) × {m : Fin n // m ∉ Set.range ι}) ⊕
    ({m : Fin n // m ∉ Set.range ι} × {m : Fin n // m ∉ Set.range ι})
  let g : J → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := fun q ↦ match q with
    | Sum.inl ⟨(a, b), _⟩ => coordDiffAff (ι b) (ι a)
    | Sum.inr (Sum.inl (a, m)) => coordDiffAff m.1 (ι a)
    | Sum.inr (Sum.inr (m₁, m₂)) => coordDiffAff m₁.1 m₂.1
  have hP : (standardTropicalCone ι : Set (Fin n → ℝ)) = {y : Fin n → ℝ | ∀ q, g q y ≤ 0} := by
    ext y; rw [SetLike.mem_coe, mem_standardTropicalCone_iff hk hkn]; constructor
    · rintro ⟨hanti, hge, hconst⟩ (⟨⟨a, b⟩, hab⟩ | ⟨a, m⟩ | ⟨m₁, m₂⟩)
      exacts [sub_nonpos.mpr (hanti a b hab.le), sub_nonpos.mpr (hge a m.1 m.2),
        by simp [g, coordDiffAff_apply, hconst m₁.1 m₂.1 m₁.2 m₂.2]]
    · intro hy; refine ⟨fun a b hab ↦ ?_, fun a m hm ↦ ?_, fun m₁ m₂ h₁ h₂ ↦ ?_⟩
      · rcases eq_or_lt_of_le hab with rfl | hlt
        exacts [le_rfl, sub_nonpos.mp (hy (Sum.inl ⟨(a, b), hlt⟩))]
      · exact sub_nonpos.mp (hy (Sum.inr (Sum.inl (a, ⟨m, hm⟩))))
      · exact le_antisymm (sub_nonpos.mp (hy (Sum.inr (Sum.inr (⟨m₁, h₁⟩, ⟨m₂, h₂⟩)))))
          (sub_nonpos.mp (hy (Sum.inr (Sum.inr (⟨m₂, h₂⟩, ⟨m₁, h₁⟩)))))
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g hP]; constructor
  · rintro ⟨hx, hstrict⟩
    refine ⟨fun a b hab ↦ sub_neg.mp (hstrict (Sum.inl ⟨(a, b), hab⟩)
        ⟨_, stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι a,
          by simp [g, coordDiffAff_apply, stdSubsetVec_apply, hab.not_ge]⟩),
      fun a m hm ↦ sub_neg.mp (hstrict (Sum.inr (Sum.inl (a, ⟨m, hm⟩)))
        ⟨_, stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι a,
          by simp [g, coordDiffAff_apply, stdSubsetVec_apply,
            notMem_standardPrefixSet_of_notMem_range hm]⟩),
      ((mem_standardTropicalCone_iff hk hkn).mp hx).2.2⟩
  · rintro ⟨hanti, hge, hconst⟩
    refine ⟨(mem_standardTropicalCone_iff hk hkn).mpr
      ⟨fun a b hab ↦ (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hanti a b h).le,
        fun a m hm ↦ (hge a m hm).le, hconst⟩, fun q ⟨p, hp, hgp⟩ ↦ ?_⟩
    rcases q with ⟨⟨a, b⟩, hab⟩ | ⟨a, m⟩ | ⟨m₁, m₂⟩
    exacts [sub_neg.mpr (hanti a b hab), sub_neg.mpr (hge a m.1 m.2), by
      have h0 : g (Sum.inr (Sum.inr (m₁, m₂))) p = 0 := by simp [g, coordDiffAff_apply,
        ((mem_standardTropicalCone_iff hk hkn).mp hp).2.2 _ _ m₁.2 m₂.2]
      linarith]

/-- Every standard tropical flag cone $\sigma_\iota$ is a rational pointed cone in
$\mathbb{R}^n$. -/
theorem isRationalCone_standardTropicalCone {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) :
    (standardTropicalCone ι).IsRationalCone := by
  classical
  let S : Finset (Fin n → ℤ) := insert (-intSubsetVec (Finset.univ : Finset (Fin n)))
    (insert (intSubsetVec (Finset.univ : Finset (Fin n)))
      ((Finset.univ : Finset (Fin (k - 1))).image fun a ↦ intSubsetVec (standardPrefixSet ι a)))
  have himg : intVecToReal '' (S : Set (Fin n → ℤ)) =
      insert (-stdSubsetVec (Finset.univ : Finset (Fin n)))
        (insert (stdSubsetVec (Finset.univ : Finset (Fin n)))
          ((fun a ↦ stdSubsetVec (standardPrefixSet ι a)) '' Set.univ)) := by
    ext y; simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.mem_image,
      Set.mem_insert_iff, Set.mem_univ, true_and]
    refine ⟨by rintro ⟨v, rfl | rfl | ⟨a, _, rfl⟩, rfl⟩ <;> simp, fun hy ↦ ?_⟩
    rcases hy with rfl | rfl | ⟨a, rfl⟩
    exacts [⟨-intSubsetVec Finset.univ, Or.inl rfl, by simp⟩,
      ⟨intSubsetVec Finset.univ, Or.inr (Or.inl rfl), by simp⟩,
      ⟨intSubsetVec (standardPrefixSet ι a), Or.inr (Or.inr ⟨a, rfl⟩), by simp⟩]
  rw [standardTropicalCone_def, ← himg]; exact PointedCone.isRationalCone_hull_image S

private def prefixBasis {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) :
    Option (Fin (k - 1)) → (Fin n → ℝ)
  | none => stdSubsetVec (Finset.univ : Finset (Fin n))
  | some a => stdSubsetVec (standardPrefixSet ι a)

private lemma mem_coneSpan_standardTropicalCone_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {ι : Fin (k - 1) ↪ Fin n} {x : Fin n → ℝ} :
    x ∈ (standardTropicalCone ι).coneSpan ↔
      ∀ m₁ m₂, m₁ ∉ Set.range ι → m₂ ∉ Set.range ι → x m₁ = x m₂ := by
  constructor
  · intro hx
    let V : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {y | ∀ m₁ m₂, m₁ ∉ Set.range ι → m₂ ∉ Set.range ι → y m₁ = y m₂}
        zero_mem' := fun _ _ _ _ ↦ rfl
        add_mem' := fun {y z} hy hz m₁ m₂ h₁ h₂ ↦ by simp [hy m₁ m₂ h₁ h₂, hz m₁ m₂ h₁ h₂]
        smul_mem' := fun c {y} hy m₁ m₂ h₁ h₂ ↦ by simp [hy m₁ m₂ h₁ h₂] }
    exact (PointedCone.coneSpan_def _ ▸ Submodule.span_le.mpr fun y hy ↦
      ((mem_standardTropicalCone_iff hk hkn).mp hy).2.2 :
        (standardTropicalCone ι).coneSpan ≤ V) hx
  · intro hconst; obtain ⟨m₀, hm₀⟩ := exists_notMem_range_of_le hk hkn ι
    let S := (standardTropicalCone ι).coneSpan
    rw [stdSubsetVec_expansion ι hm₀ x hconst]
    exact S.add_mem (S.smul_mem _ ((standardTropicalCone ι).subset_coneSpan
        (stdSubsetVec_univ_mem_standardTropicalCone ι)))
      (S.sum_mem fun a _ ↦ S.smul_mem _ ((standardTropicalCone ι).subset_coneSpan
        (stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι a)))

private lemma linearIndependent_standardPrefixBasis {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) : LinearIndependent ℝ (prefixBasis ι) := by
  obtain ⟨m₀, hm₀⟩ := exists_notMem_range_of_le hk hkn ι
  rw [Fintype.linearIndependent_iff]; intro c hsum j
  have hm₀_eq : (∑ o : Option (Fin (k - 1)), c o • prefixBasis ι o) m₀ = 0 := by rw [hsum]; rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option, prefixBasis,
    stdSubsetVec_apply, Finset.mem_univ, ↓reduceIte, mul_one] at hm₀_eq
  have hc0 : c none = 0 := by simpa [notMem_standardPrefixSet_of_notMem_range hm₀] using hm₀_eq
  rcases j with _ | a
  · exact hc0
  · have hdiff : (∑ o : Option (Fin (k - 1)), c o • prefixBasis ι o) (ι a) -
        (∑ o : Option (Fin (k - 1)), c o • prefixBasis ι o) (nextCoord ι m₀ a) = 0 := by
      rw [hsum]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option, prefixBasis,
      stdSubsetVec_apply, Finset.mem_univ, ↓reduceIte, hc0, zero_add, mul_one] at hdiff
    have hsum_zero : (∑ x : Fin (k - 1), if x = a then c (some x) else 0) = 0 := by
      calc (∑ x : Fin (k - 1), if x = a then c (some x) else 0)
          = ∑ x : Fin (k - 1), (c (some x) * (if ι a ∈ standardPrefixSet ι x then 1 else 0) -
              c (some x) * (if nextCoord ι m₀ a ∈ standardPrefixSet ι x then 1 else 0)) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [← mul_sub, prefix_diff_eval (R := ℝ) ι hm₀ a x]; split_ifs <;> simp
        _ = 0 := by rw [Finset.sum_sub_distrib, hdiff]
    simpa using hsum_zero

/-- Every standard tropical flag cone $\sigma_\iota$ for $1 \le k \le n$ has dimension $k$. -/
theorem coneDim_standardTropicalCone {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) : (standardTropicalCone ι).coneDim = k := by
  have hspan :
      (standardTropicalCone ι).coneSpan = Submodule.span ℝ (Set.range (prefixBasis ι)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [PointedCone.coneSpan_def, standardTropicalCone_def]
      refine Submodule.span_le.mpr (show PointedCone.hull ℝ _ ≤
          PointedCone.ofSubmodule (Submodule.span ℝ (Set.range (prefixBasis ι))) from
        Submodule.span_le.mpr ?_)
      rintro y (rfl | rfl | ⟨a, _, rfl⟩)
      exacts [Submodule.neg_mem _ (Submodule.subset_span ⟨none, rfl⟩),
        Submodule.subset_span ⟨none, rfl⟩, Submodule.subset_span ⟨some a, rfl⟩]
    · rintro y ⟨_ | a, rfl⟩
      exacts [(standardTropicalCone ι).subset_coneSpan
          (stdSubsetVec_univ_mem_standardTropicalCone ι),
        (standardTropicalCone ι).subset_coneSpan
          (stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι a)]
  rw [PointedCone.coneDim_def, hspan,
    finrank_span_eq_card (linearIndependent_standardPrefixBasis hk hkn ι),
    Fintype.card_option, Fintype.card_fin]; omega

/-- Saturated cone lattice membership characterization for `standardTropicalCone ι`. -/
theorem mem_coneLattice_standardTropicalCone_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {ι : Fin (k - 1) ↪ Fin n} {v : Fin n → ℤ} :
    v ∈ (standardTropicalCone ι).coneLattice ↔
      ∀ m₁ m₂, m₁ ∉ Set.range ι → m₂ ∉ Set.range ι → v m₁ = v m₂ := by
  rw [PointedCone.mem_coneLattice_iff, mem_coneSpan_standardTropicalCone_iff hk hkn]
  exact ⟨fun h m₁ m₂ hm₁ hm₂ ↦ Int.cast_injective (α := ℝ)
      (by simpa [intVecToReal_apply] using h m₁ m₂ hm₁ hm₂),
    fun h m₁ m₂ hm₁ hm₂ ↦ by simp [intVecToReal_apply, h m₁ m₂ hm₁ hm₂]⟩

/-- Explicit saturated integral basis expansion in `ℤ^n` via the dual difference functionals
$f_a(v) = v(\iota(a)) - v(\mathrm{next}(a))$ and $f_*(v) = v(m_0)$. -/
theorem eq_intBasis_sum_of_mem_coneLattice_standardTropicalCone {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {ι : Fin (k - 1) ↪ Fin n} {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι)
    {v : Fin n → ℤ} (hv : v ∈ (standardTropicalCone ι).coneLattice) :
    v = v m₀ • PointedCone.intSubsetVec (Finset.univ : Finset (Fin n)) +
      ∑ a : Fin (k - 1),
        (v (ι a) - v (if h : a.1 + 1 < k - 1 then ι ⟨a.1 + 1, h⟩ else m₀)) •
          PointedCone.intSubsetVec (standardPrefixSet ι a) := by
  ext i
  simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intSubsetVec_apply,
    Finset.mem_univ, ↓reduceIte, nextCoord] using
    congrFun (telescope_sum_prefix ι m₀ hm₀ v
      ((mem_coneLattice_standardTropicalCone_iff hk hkn).mp hv)) i

end StandardTropicalCone

/-! ### 3. The Standard Uniform Tropical Linear Space and Its Bergman Support -/

section StandardTropicalLinearSpace

open PointedCone

/-- The standard tropical linear space (uniform Bergman fan) $\mathrm{Trop}(U_{k,n})$ in
$\mathbb{R}^n$, realized as a unit-weight cone complex whose facets are the flag cones
`standardTropicalCone ι` over all embeddings $\iota : \mathrm{Fin}(k - 1) \hookrightarrow
\mathrm{Fin}\,n$. -/
noncomputable def standardTropicalLinearSpace (k n : ℕ) : WeightedConeComplex n where
  cones := by
    classical
    exact (Finset.univ : Finset (Fin (k - 1) ↪ Fin n)).image standardTropicalCone
  weight := fun _ ↦ 1

/-- Membership characterization for the facets of `standardTropicalLinearSpace k n`. -/
theorem mem_cones_standardTropicalLinearSpace_iff {k n : ℕ} {C : PointedCone ℝ (Fin n → ℝ)} :
    C ∈ (standardTropicalLinearSpace k n).cones ↔
      ∃ ι : Fin (k - 1) ↪ Fin n, standardTropicalCone ι = C := by
  classical
  simp [standardTropicalLinearSpace]

/-- Every cone has weight $1$ in `standardTropicalLinearSpace k n`. -/
@[simp, grind =] theorem weight_standardTropicalLinearSpace (k n : ℕ)
    (C : PointedCone ℝ (Fin n → ℝ)) :
    (standardTropicalLinearSpace k n).weight C = 1 := by rfl

/-- When $1 \le k \le n$, `standardTropicalLinearSpace k n` has complex dimension $k$. -/
theorem complexDim_standardTropicalLinearSpace {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (standardTropicalLinearSpace k n).complexDim = k := by
  rw [WeightedConeComplex.complexDim_def]
  refine le_antisymm (Finset.sup_le fun C hC ↦ let ⟨ι, hι⟩ :=
      mem_cones_standardTropicalLinearSpace_iff.mp hC
      hι ▸ (coneDim_standardTropicalCone hk hkn ι).le)
    ((coneDim_standardTropicalCone hk hkn (Fin.castLEEmb (by omega))).symm.trans_le
      (Finset.le_sup (f := PointedCone.coneDim)
        (mem_cones_standardTropicalLinearSpace_iff.mpr ⟨Fin.castLEEmb (by omega), rfl⟩)))

private lemma exists_antitone_emb_of_card_eq {n : ℕ} (x : Fin n → ℝ) :
    ∀ (m : ℕ) (A : Finset (Fin n)), A.card = m →
      ∃ ι : Fin m ↪ Fin n, Set.range ι = (A : Set (Fin n)) ∧
        ∀ a b : Fin m, a ≤ b → x (ι b) ≤ x (ι a) := by
  intro m; induction m with
  | zero =>
    intro A hA; have hAe : A = ∅ := Finset.card_eq_zero.mp hA; subst hAe
    exact ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, by ext z; simp, fun a ↦ Fin.elim0 a⟩
  | succ m ih =>
    intro A hA
    obtain ⟨i₀, hi₀A, hi₀max⟩ := A.exists_max_image x (Finset.card_pos.mp (by omega))
    obtain ⟨ι', hrange', hanti'⟩ :=
      ih (A.erase i₀) (by rw [Finset.card_erase_of_mem hi₀A, hA]; simp)
    have hi₀_not : i₀ ∉ Set.range ι' := hrange' ▸ Finset.notMem_erase i₀ A
    have hij : ∀ j, ι' j ∈ A :=
      fun j ↦ Finset.erase_subset i₀ A (by rw [← Finset.mem_coe, ← hrange']; exact ⟨j, rfl⟩)
    let ι : Fin (m + 1) ↪ Fin n := ⟨Fin.cases i₀ ι', fun a b hab ↦ by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      exacts [rfl, absurd hab.symm fun h ↦ hi₀_not ⟨j, h⟩, absurd hab fun h ↦ hi₀_not ⟨i, h⟩,
        congrArg Fin.succ (ι'.injective hab)]⟩
    refine ⟨ι, ?_, fun a b hab ↦ ?_⟩
    · ext z; simp only [Set.mem_range, Finset.mem_coe, ι]; refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨a, rfl⟩; rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
        exacts [hi₀A, hij j]
      · by_cases hzi : z = i₀
        · exact ⟨0, hzi.symm⟩
        · obtain ⟨j, rfl⟩ := hrange'.symm ▸ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzi, hz⟩)
          exact ⟨j.succ, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      exacts [le_rfl, hi₀max (ι' j) (hij j),
        absurd (Fin.succ_pos i) hab.not_gt, hanti' i j (Fin.succ_le_succ_iff.mp hab)]

/-- Support characterization of `standardTropicalLinearSpace k n` ($1 \le k \le n$):
a vector $x \in \mathbb{R}^n$ belongs to the support iff its minimum value is attained at least
$n - k + 1$ times. -/
theorem mem_support_standardTropicalLinearSpace_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} :
    x ∈ (standardTropicalLinearSpace k n).support ↔
      ∃ m : ℝ, (∀ i, m ≤ x i) ∧ n - k + 1 ≤ (Finset.univ.filter fun i ↦ x i = m).card := by
  classical
  rw [WeightedConeComplex.mem_support_iff]; constructor
  · rintro ⟨C, hC, hxC⟩
    obtain ⟨ι, rfl⟩ := mem_cones_standardTropicalLinearSpace_iff.mp hC
    obtain ⟨m₀, hm₀⟩ := exists_notMem_range_of_le hk hkn ι
    have hx' := (mem_standardTropicalCone_iff hk hkn).mp hxC
    refine ⟨x m₀, fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hi; exact hx'.2.1 a m₀ hm₀
      · exact (hx'.2.2 i m₀ hi hm₀).ge
    · have hSsub : (Finset.univ.image ι)ᶜ ⊆ Finset.univ.filter fun i ↦ x i = x m₀ := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx'.2.2 i m₀ (fun ⟨a, ha⟩ ↦
          Finset.mem_compl.mp hi (ha ▸ Finset.mem_image_of_mem ι (Finset.mem_univ a))) hm₀⟩
      have hScard : ((Finset.univ.image ι)ᶜ : Finset (Fin n)).card = n - k + 1 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ ι.injective,
          Finset.card_fin]; omega
      exact hScard ▸ Finset.card_le_card hSsub
  · rintro ⟨m, hmle, hmcard⟩
    obtain ⟨B, hBM, hBcard⟩ := Finset.exists_subset_card_eq hmcard
    obtain ⟨ι, hrange, hanti⟩ := exists_antitone_emb_of_card_eq x (k - 1) Bᶜ
      (by rw [Finset.card_compl, Fintype.card_fin, hBcard]; omega)
    have huB : ∀ u ∉ Set.range ι, u ∈ B := fun u hu ↦ by
      by_contra h; exact hu (hrange ▸ Finset.mem_coe.mpr (Finset.mem_compl.mpr h))
    refine ⟨standardTropicalCone ι, mem_cones_standardTropicalLinearSpace_iff.mpr ⟨ι, rfl⟩,
      (mem_standardTropicalCone_iff hk hkn).mpr ⟨hanti, ?_, ?_⟩⟩
    · intro a u hu; rw [(Finset.mem_filter.mp (hBM (huB u hu))).2]; exact hmle (ι a)
    · intro u₁ u₂ hu₁ hu₂
      exact ((Finset.mem_filter.mp (hBM (huB u₁ hu₁))).2).trans
        ((Finset.mem_filter.mp (hBM (huB u₂ hu₂))).2).symm

/-- For $1 \le k \le n$, the support of `standardTropicalLinearSpace k n` equals the Bergman fan
support `(Matroid.unif k n).bergmanSupport`. -/
theorem support_standardTropicalLinearSpace_eq_bergmanSupport {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    (standardTropicalLinearSpace k n).support = (Matroid.unif k n).bergmanSupport := by
  classical
  ext x; rw [mem_support_standardTropicalLinearSpace_iff hk hkn, Matroid.mem_bergmanSupport_iff]
  constructor
  · rintro ⟨m, hmle, hmcard⟩ C hC; rw [Matroid.unif_isCircuit_iff] at hC
    have hCfin : C.Finite := Set.toFinite C; let Cfin : Finset (Fin n) := hCfin.toFinset
    have hCcard : Cfin.card = k + 1 := Nat.cast_injective (R := ℕ∞) (by
      rw [Nat.cast_add, Nat.cast_one, ← hC, ← hCfin.cast_ncard_eq, ← hCfin.coe_toFinset,
        Set.ncard_coe_finset])
    let M : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = m
    have hMcard : n - k + 1 ≤ M.card := hmcard
    have hinter_le : (M ∪ Cfin).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hcard_id := Finset.card_union_add_card_inter M Cfin
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (M ∩ Cfin).card)
    rcases Finset.mem_inter.mp ha with ⟨haM, haC⟩; rcases Finset.mem_inter.mp hb with ⟨hbM, hbC⟩
    refine ⟨a, hCfin.mem_toFinset.mp haC, b, hCfin.mem_toFinset.mp hbC, hab, fun c _ ↦ ?_⟩
    rw [(Finset.mem_filter.mp haM).2, (Finset.mem_filter.mp hbM).2]; exact ⟨hmle c, hmle c⟩
  · intro hx
    have hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let m : ℝ := Finset.univ.inf' hnne x
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hnne x
    have hmle : ∀ i, m ≤ x i := fun i ↦ Finset.inf'_le x (Finset.mem_univ i)
    let M : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = m
    refine ⟨m, hmle, ?_⟩; by_contra hlt
    have hMlt : M.card < n - k + 1 := Nat.lt_of_not_le hlt
    have hk_le : k ≤ Mᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨S, hSMc, hScard⟩ := Finset.exists_subset_card_eq hk_le
    have hi₀S : i₀ ∉ S := fun hiS ↦ (Finset.mem_compl.mp (hSMc hiS))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩)
    let C : Finset (Fin n) := insert i₀ S
    have hCcirc : (Matroid.unif k n).IsCircuit (C : Set (Fin n)) := by
      rw [Matroid.unif_isCircuit_iff, ← (Finset.finite_toSet C).cast_ncard_eq,
        Set.ncard_coe_finset]; simp [C, Finset.card_insert_of_notMem hi₀S, hScard]
    obtain ⟨a, haC, b, hbC, hab, hmin⟩ := hx (C : Set (Fin n)) hCcirc
    have hmem_M : ∀ u ∈ (C : Set (Fin n)),
        (∀ c ∈ (C : Set (Fin n)), x u ≤ x c) → u = i₀ := fun u hu hle ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huS
      · rfl
      · exact absurd (show u ∈ M from Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_antisymm
          ((hle i₀ (Finset.mem_coe.mpr (Finset.mem_insert_self i₀ S))).trans_eq hi₀.symm)
          (hmle u)⟩) (Finset.mem_compl.mp (hSMc huS))
    exact hab ((hmem_M a haC fun c hc ↦ (hmin c hc).1).trans
      (hmem_M b hbC fun c hc ↦ (hmin c hc).2).symm)

end StandardTropicalLinearSpace

/-! ### 4. Quasifan Structure, Ridge Classification, and Balanced Rational Fan -/

section BalancedFan

open PointedCone

private lemma standardTropicalCone_coord_comparable {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) (i j : Fin n) :
    (∀ u ∈ standardTropicalCone ι, u i ≤ u j) ∨
      (∀ u ∈ standardTropicalCone ι, u j ≤ u i) := by
  by_cases hi : i ∈ Set.range ι <;> by_cases hj : j ∈ Set.range ι
  · obtain ⟨a, rfl⟩ := hi; obtain ⟨b, rfl⟩ := hj; rcases le_total a b with hab | hba
    · exact Or.inr fun u hu ↦ ((mem_standardTropicalCone_iff hk hkn).mp hu).1 a b hab
    · exact Or.inl fun u hu ↦ ((mem_standardTropicalCone_iff hk hkn).mp hu).1 b a hba
  · obtain ⟨a, rfl⟩ := hi
    exact Or.inr fun u hu ↦ ((mem_standardTropicalCone_iff hk hkn).mp hu).2.1 a j hj
  · obtain ⟨b, rfl⟩ := hj
    exact Or.inl fun u hu ↦ ((mem_standardTropicalCone_iff hk hkn).mp hu).2.1 b i hi
  · exact Or.inl fun u hu ↦ (((mem_standardTropicalCone_iff hk hkn).mp hu).2.2 i j hi hj).le

private lemma standardTropicalCone_inf_isFaceOf {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ι₁ ι₂ : Fin (k - 1) ↪ Fin n) :
    (standardTropicalCone ι₁ ⊓ standardTropicalCone ι₂).IsFaceOf (standardTropicalCone ι₁) := by
  refine PointedCone.IsFaceOf.of_mem_of_add_mem_left inf_le_left ?_
  intro x y hx hy hxy
  have hcoord : ∀ i j : Fin n, (x + y) i ≤ (x + y) j → x i ≤ x j := fun i j hij ↦ by
    rcases standardTropicalCone_coord_comparable hk hkn ι₁ i j with hle | hge
    · exact hle x hx
    · have hyji := hge y hy; have hxji := hge x hx; simp only [Pi.add_apply] at hij; linarith
  have hxy₂ := (mem_standardTropicalCone_iff hk hkn).mp hxy.2
  exact ⟨hx, (mem_standardTropicalCone_iff hk hkn).mpr
    ⟨fun a b hab ↦ hcoord _ _ (hxy₂.1 a b hab), fun a m hm ↦ hcoord _ _ (hxy₂.2.1 a m hm),
     fun m₁ m₂ hm₁ hm₂ ↦ le_antisymm
       (hcoord _ _ (hxy₂.2.2 m₁ m₂ hm₁ hm₂).le) (hcoord _ _ (hxy₂.2.2 m₂ m₁ hm₂ hm₁).le)⟩⟩

private lemma eq_of_antitone_perm {m : ℕ} {f g : Fin m → ℝ}
    (hf : Antitone f) (hg : Antitone g) (π : Equiv.Perm (Fin m)) (hfg : ∀ j, g j = f (π j)) :
    f = g := by
  classical
  have hle : ∀ {f' g' : Fin m → ℝ}, Antitone f' → Antitone g' →
      ∀ (π' : Equiv.Perm (Fin m)), (∀ j, g' j = f' (π' j)) → ∀ i, g' i ≤ f' i := by
    intro f' g' hf' hg' π' h i; by_contra hlt; push Not at hlt
    have himg : (Finset.Iic i).image π' ⊆ Finset.Iio i := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Iio]; by_contra hge; rw [not_lt] at hge
      linarith [hf' hge, hg' (Finset.mem_Iic.mp hj), h j]
    have hcard := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ π'.injective, Fin.card_Iic, Fin.card_Iio] at hcard; omega
  ext i
  exact le_antisymm (hle hg hf π.symm (fun j ↦ by simp [hfg (π.symm j)]) i) (hle hf hg π hfg i)

private lemma subset_range_of_testVec {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {ι'' : Fin (k - 1) ↪ Fin n} {x : Fin n → ℝ} (hx : x ∈ standardTropicalCone ι'')
    {Q : Finset (Fin n)} (hQcard : Q.card ≤ k - 1) (hsep : ∀ u ∈ Q, ∀ v ∉ Q, x v < x u) :
    (Q : Set (Fin n)) ⊆ Set.range ι'' := by
  classical
  intro u hu; by_contra hu_not
  have hnot_sub : ¬ (Finset.univ.image ι'' ⊆ Q) := fun hsub ↦ by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦
      hu_not (by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (heq ▸ hu); exact ⟨c, rfl⟩)⟩)
    rw [Finset.card_image_of_injective _ ι''.injective, Finset.card_fin] at hlt; omega
  obtain ⟨v, hv₁, hv₂⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv₁
  linarith [((mem_standardTropicalCone_iff hk hkn).mp hx).2.1 c u hu_not, hsep u hu (ι'' c) hv₂]

private lemma exists_perm_of_subset_range {m n : ℕ} (f g : Fin m ↪ Fin n)
    (hsub : Set.range f ⊆ Set.range g) :
    ∃ π : Equiv.Perm (Fin m), ∀ c, g c = f (π c) := by
  classical
  have himg : Finset.univ.image f = Finset.univ.image g := Finset.eq_of_subset_of_card_le
    (fun u hu ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨d, hd⟩ := hsub ⟨c, rfl⟩
      exact hd ▸ Finset.mem_image_of_mem g (Finset.mem_univ d))
    (by simp only [Finset.card_image_of_injective _ f.injective,
      Finset.card_image_of_injective _ g.injective, le_rfl])
  have hbij : ∀ c : Fin m, ∃ j : Fin m, g c = f j := fun c ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
      (himg ▸ Finset.mem_image_of_mem g (Finset.mem_univ c))
    exact ⟨j, hj.symm⟩
  choose h hh using hbij
  exact ⟨Equiv.ofBijective h (Finite.injective_iff_bijective.mp fun c₁ c₂ h' ↦
    g.injective ((hh c₁).trans ((congrArg f h').trans (hh c₂).symm))), hh⟩

private noncomputable def rankTestVec {m n : ℕ} (f : Fin m ↪ Fin n) (r : Fin m → ℝ) :
    Fin n → ℝ := fun u ↦ ∑ j : Fin m, if f j = u then r j else 0

private lemma rankTestVec_apply {m n : ℕ} (f : Fin m ↪ Fin n) (r : Fin m → ℝ) (j : Fin m) :
    rankTestVec f r (f j) = r j := by
  classical
  simp only [rankTestVec, f.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma rankTestVec_notMem {m n : ℕ} (f : Fin m ↪ Fin n) (r : Fin m → ℝ) {u : Fin n}
    (hu : u ∉ Set.range f) : rankTestVec f r u = 0 :=
  Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨j, h⟩ hu

private lemma rankTestVec_subset_range {k n m : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ k - 1)
    {f : Fin m ↪ Fin n} {r : Fin m → ℝ} (hr : ∀ j, 0 < r j)
    {ι'' : Fin (k - 1) ↪ Fin n} (hx : rankTestVec f r ∈ standardTropicalCone ι'') :
    Set.range f ⊆ Set.range ι'' := by
  have hQ : (Finset.univ.image f : Set (Fin n)) = Set.range f := by ext u; simp
  rw [← hQ]; refine subset_range_of_testVec hk hkn hx
    (by rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]; exact hm)
    fun u hu v hv ↦ ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
  rw [rankTestVec_apply, rankTestVec_notMem f r fun ⟨c, hc⟩ ↦
    hv (hc ▸ Finset.mem_image_of_mem f (Finset.mem_univ c))]; exact hr j

private lemma rankTestVec_perm_eq {m n : ℕ} (f g : Fin m ↪ Fin n) {r : Fin m → ℝ}
    (hr : Antitone r) (hsub : Set.range f ⊆ Set.range g)
    (hg : Antitone (fun c ↦ rankTestVec f r (g c))) :
    ∃ π : Equiv.Perm (Fin m), (∀ c, g c = f (π c)) ∧ (∀ c, r (π c) = r c) := by
  obtain ⟨π, hπ⟩ := exists_perm_of_subset_range f g hsub
  have hfeq := eq_of_antitone_perm
    (fun a b hab ↦ by simpa [rankTestVec_apply] using hr hab) hg π
    fun c ↦ by rw [hπ c, rankTestVec_apply]
  exact ⟨π, hπ, fun c ↦ by simpa [hπ c, rankTestVec_apply] using (congrFun hfeq c).symm⟩

private lemma rankTestVec_eq_of_antitone {k n m : ℕ} (f g : Fin m ↪ Fin n)
    (hsub : Set.range f ⊆ Set.range g)
    (hg : Antitone (fun c ↦ rankTestVec f (fun j : Fin m ↦ (k : ℝ) - (j.1 : ℝ)) (g c))) :
    g = f := by
  obtain ⟨π, hπ, hrπ⟩ := rankTestVec_perm_eq f g
    (fun a b hab ↦ sub_le_sub_left (Nat.cast_le.mpr hab) _) hsub hg
  exact Function.Embedding.ext fun a ↦ by
    have hnat : a.1 = (π a).1 := Nat.cast_injective (R := ℝ) (by have := hrπ a; linarith)
    rw [hπ a, Fin.ext hnat.symm]

private lemma standardTropicalCone_injective {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Function.Injective (standardTropicalCone (k := k) (n := n)) := by
  intro ι₁ ι₂ heq
  let r : Fin (k - 1) → ℝ := fun j ↦ (k : ℝ) - (j.1 : ℝ)
  let x₀ := rankTestVec ι₁ r
  have hr_pos : ∀ j : Fin (k - 1), (2 : ℝ) ≤ r j := fun j ↦ by
    have hj : (j.1 : ℝ) + 2 ≤ k := by exact_mod_cast (by have := j.2; omega : j.1 + 2 ≤ k)
    dsimp only [r]; linarith
  have hx₀_int₁ : x₀ ∈ intrinsicInterior ℝ (standardTropicalCone ι₁ : Set (Fin n → ℝ)) := by
    rw [mem_intrinsicInterior_standardTropicalCone_iff hk hkn]
    refine ⟨fun a b hab ↦ ?_, fun a m hm ↦ ?_, fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
    · simp only [x₀, rankTestVec_apply, r]
      have : (a.1 : ℝ) < b.1 := Nat.cast_lt.mpr hab; linarith
    · simp only [x₀, rankTestVec_apply, rankTestVec_notMem _ _ hm]; linarith [hr_pos a]
    · simp only [x₀, rankTestVec_notMem _ _ hm₁, rankTestVec_notMem _ _ hm₂]
  have hx₀_σ₂ : x₀ ∈ standardTropicalCone ι₂ := intrinsicInterior_subset (heq ▸ hx₀_int₁)
  have hsub := rankTestVec_subset_range hk hkn le_rfl (fun j ↦ by linarith [hr_pos j]) hx₀_σ₂
  exact (rankTestVec_eq_of_antitone (k := k) ι₁ ι₂ hsub
    ((mem_standardTropicalCone_iff hk hkn).mp hx₀_σ₂).1).symm

private noncomputable def ridgeFunctional {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (m₀ : Fin n)
    (a₀ : Fin (k - 1)) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (ι a₀) -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (nextCoord ι m₀ a₀)

private lemma ridgeFunctional_apply {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (m₀ : Fin n)
    (a₀ : Fin (k - 1)) (x : Fin n → ℝ) :
    ridgeFunctional ι m₀ a₀ x = x (ι a₀) - x (nextCoord ι m₀ a₀) := by rfl

private noncomputable def ridgeCone {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (m₀ : Fin n)
    (a₀ : Fin (k - 1)) : PointedCone ℝ (Fin n → ℝ) :=
  standardTropicalCone ι ⊓ PointedCone.ofSubmodule (LinearMap.ker (ridgeFunctional ι m₀ a₀))

private lemma mem_ridgeCone_iff {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (m₀ : Fin n)
    (a₀ : Fin (k - 1)) {x : Fin n → ℝ} :
    x ∈ ridgeCone ι m₀ a₀ ↔
      x ∈ standardTropicalCone ι ∧ x (ι a₀) = x (nextCoord ι m₀ a₀) := by
  simp [ridgeCone, LinearMap.mem_ker, ridgeFunctional_apply, sub_eq_zero]

private lemma ridgeFunctional_nonneg_on_cone {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι) (a₀ : Fin (k - 1)) :
    ∀ x ∈ standardTropicalCone ι, 0 ≤ ridgeFunctional ι m₀ a₀ x := fun x hx ↦ by
  rw [ridgeFunctional_apply, sub_nonneg]
  have hx' := (mem_standardTropicalCone_iff hk hkn).mp hx
  dsimp only [nextCoord]; split_ifs with h
  · exact hx'.1 a₀ ⟨a₀.1 + 1, h⟩ (Fin.le_def.mpr (by dsimp; omega))
  · exact hx'.2.1 a₀ m₀ hm₀

private lemma ridgeCone_isFaceOf {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι) (a₀ : Fin (k - 1)) :
    (ridgeCone ι m₀ a₀).IsFaceOf (standardTropicalCone ι) :=
  PointedCone.isFaceOf_inf_ker (ridgeFunctional_nonneg_on_cone hk hkn ι hm₀ a₀)

private lemma ridgeFunctional_stdSubsetVec_prefix {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n}
    (hm₀ : m₀ ∉ Set.range ι) (a₀ c : Fin (k - 1)) :
    ridgeFunctional ι m₀ a₀ (stdSubsetVec (standardPrefixSet ι c)) =
      if c = a₀ then 1 else 0 := by
  simpa [ridgeFunctional_apply, stdSubsetVec_apply] using prefix_diff_eval (R := ℝ) ι hm₀ a₀ c

private lemma stdSubsetVec_univ_mem_ridgeCone_coneSpan {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n)
    (m₀ : Fin n) (a₀ : Fin (k - 1)) :
    stdSubsetVec (Finset.univ : Finset (Fin n)) ∈ (ridgeCone ι m₀ a₀).coneSpan :=
  (ridgeCone ι m₀ a₀).subset_coneSpan ⟨stdSubsetVec_univ_mem_standardTropicalCone ι,
    LinearMap.mem_ker.mpr (by simp [ridgeFunctional_apply, stdSubsetVec_apply])⟩

private lemma stdSubsetVec_prefix_mem_ridgeCone_coneSpan {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n)
    {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι) {a₀ c : Fin (k - 1)} (hca : c ≠ a₀) :
    stdSubsetVec (standardPrefixSet ι c) ∈ (ridgeCone ι m₀ a₀).coneSpan :=
  (ridgeCone ι m₀ a₀).subset_coneSpan
    ⟨stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι c,
      LinearMap.mem_ker.mpr (by simp [ridgeFunctional_stdSubsetVec_prefix ι hm₀ a₀ c, hca])⟩

private def prevPrefixSet {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (a₀ : Fin (k - 1)) :
    Finset (Fin n) := (Finset.univ.filter fun j : Fin (k - 1) ↦ j < a₀).image ι

private lemma mem_prevPrefixSet_iff {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (a₀ : Fin (k - 1))
    (u : Fin n) : u ∈ prevPrefixSet ι a₀ ↔ ∃ j : Fin (k - 1), j < a₀ ∧ ι j = u := by
  simp [prevPrefixSet]

private lemma standardPrefixSet_eq_insert {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n)
    (a₀ : Fin (k - 1)) :
    standardPrefixSet ι a₀ = insert (ι a₀) (prevPrefixSet ι a₀) := by
  ext u; rw [mem_standardPrefixSet_iff, Finset.mem_insert, mem_prevPrefixSet_iff]
  exact ⟨fun ⟨j, hj, h⟩ ↦ (eq_or_lt_of_le hj).elim (fun e ↦ Or.inl (e ▸ h.symm))
      fun l ↦ Or.inr ⟨j, l, h⟩,
    fun h ↦ h.elim (fun e ↦ ⟨a₀, le_rfl, e.symm⟩) fun ⟨j, l, h⟩ ↦ ⟨j, l.le, h⟩⟩

private lemma notMem_prevPrefixSet_of_notMem_range {k n : ℕ} {ι : Fin (k - 1) ↪ Fin n}
    {a₀ : Fin (k - 1)} {u : Fin n} (hu : u ∉ Set.range ι) : u ∉ prevPrefixSet ι a₀ :=
  fun h ↦ hu <| by obtain ⟨j, _, hj⟩ := (mem_prevPrefixSet_iff ι a₀ u).mp h; exact ⟨j, hj⟩

private lemma apply_notMem_prevPrefixSet {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n)
    (a₀ : Fin (k - 1)) : ι a₀ ∉ prevPrefixSet ι a₀ := fun h ↦ by
  obtain ⟨j, hj, hja⟩ := (mem_prevPrefixSet_iff ι a₀ (ι a₀)).mp h; exact hj.ne (ι.injective hja)

private lemma card_prevPrefixSet {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (a₀ : Fin (k - 1)) :
    (prevPrefixSet ι a₀).card = a₀.1 := by
  rw [prevPrefixSet, Finset.card_image_of_injective _ ι.injective, show
    (Finset.univ.filter fun j : Fin (k - 1) ↦ j < a₀) = Finset.Iio a₀ from by ext j; simp,
    Fin.card_Iio]

private lemma stdSubsetVec_prevPrefixSet_mem_ridgeCone_coneSpan {k n : ℕ}
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι) (a₀ : Fin (k - 1)) :
    stdSubsetVec (prevPrefixSet ι a₀) ∈ (ridgeCone ι m₀ a₀).coneSpan := by
  by_cases h0 : 0 < a₀.1
  · have heq : prevPrefixSet ι a₀ = standardPrefixSet ι ⟨a₀.1 - 1, by omega⟩ := by
      ext u; simp only [mem_prevPrefixSet_iff, mem_standardPrefixSet_iff, Fin.lt_def, Fin.le_def]
      exact exists_congr fun j ↦ and_congr_left fun _ ↦ by omega
    exact heq ▸ stdSubsetVec_prefix_mem_ridgeCone_coneSpan ι hm₀
      (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega)))
  · rw [show prevPrefixSet ι a₀ = ∅ from Finset.eq_empty_of_forall_notMem fun u hu ↦ by
        obtain ⟨j, hj, _⟩ := (mem_prevPrefixSet_iff ι a₀ u).mp hu
        exact absurd (Fin.lt_def.mp hj) (by omega), stdSubsetVec_empty]
    exact Submodule.zero_mem _

private lemma coneSpan_ridgeCone_eq_span {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι) (a₀ : Fin (k - 1)) :
    (ridgeCone ι m₀ a₀).coneSpan =
      Submodule.span ℝ ((fun j : {j : Option (Fin (k - 1)) // j ≠ some a₀} ↦
        prefixBasis ι j.1) '' Set.univ) := by
  refine le_antisymm ?_ ?_
  · rw [PointedCone.coneSpan_def, Submodule.span_le]; intro x hx
    have hconst := ((mem_standardTropicalCone_iff (by omega) hkn).mp hx.1).2.2
    rw [stdSubsetVec_expansion ι hm₀ x hconst]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨none, by simp⟩, Set.mem_univ _, rfl⟩)) (Submodule.sum_mem _ fun a _ ↦ ?_)
    by_cases ha : a = a₀
    · subst ha
      rw [show x (ι a) - x (nextCoord ι m₀ a) = 0 by
        simpa [ridgeFunctional_apply] using LinearMap.mem_ker.mp hx.2, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨some a, by simpa using ha⟩, Set.mem_univ _, rfl⟩)
  · rw [Submodule.span_le]; rintro y ⟨⟨_ | a, hne⟩, _, rfl⟩
    exacts [stdSubsetVec_univ_mem_ridgeCone_coneSpan ι m₀ a₀,
      stdSubsetVec_prefix_mem_ridgeCone_coneSpan ι hm₀ (by simpa using hne)]

private lemma coneDim_ridgeCone {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι) (a₀ : Fin (k - 1)) :
    (ridgeCone ι m₀ a₀).coneDim = k - 1 := by
  classical
  let bSub : {j : Option (Fin (k - 1)) // j ≠ some a₀} → (Fin n → ℝ) :=
    prefixBasis ι ∘ Subtype.val
  have hli : LinearIndependent ℝ bSub :=
    (linearIndependent_standardPrefixBasis (by omega) hkn ι).comp _ Subtype.val_injective
  rw [PointedCone.coneDim_def, coneSpan_ridgeCone_eq_span hk hkn ι hm₀ a₀, Set.image_univ]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range bSub)) = k - 1
  have hcard : Fintype.card {j : Option (Fin (k - 1)) // j ≠ some a₀} = k - 1 := by
    simp [Fintype.card_option, Fintype.card_fin]
  rw [finrank_span_eq_card hli, hcard]

private lemma isOutwardRidgeGenerator_standardTropicalCone {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι) (a₀ : Fin (k - 1)) :
    (standardTropicalCone ι).IsOutwardRidgeGenerator (ridgeCone ι m₀ a₀)
      (intSubsetVec (standardPrefixSet ι a₀)) := by
  have hface := ridgeCone_isFaceOf (by omega) hkn ι hm₀ a₀
  have hdim : (ridgeCone ι m₀ a₀).coneDim + 1 = (standardTropicalCone ι).coneDim := by
    rw [coneDim_ridgeCone hk hkn ι hm₀ a₀, coneDim_standardTropicalCone (by omega) hkn ι]; omega
  have hnot_span : intVecToReal (intSubsetVec (standardPrefixSet ι a₀)) ∉
      (ridgeCone ι m₀ a₀).coneSpan := by
    rw [intVecToReal_intSubsetVec]; intro hmem
    have h0 := LinearMap.mem_ker.mp
      ((PointedCone.coneSpan_def _ ▸ Submodule.span_le.mpr fun _ hy ↦ hy.2 :
        (ridgeCone ι m₀ a₀).coneSpan ≤ LinearMap.ker (ridgeFunctional ι m₀ a₀)) hmem)
    simp [ridgeFunctional_stdSubsetVec_prefix ι hm₀ a₀ a₀] at h0
  have hlat : (standardTropicalCone ι).coneLattice =
      (ridgeCone ι m₀ a₀).coneLattice ⊔
        AddSubgroup.zmultiples (intSubsetVec (standardPrefixSet ι a₀)) := by
    refine le_antisymm ?_ (sup_le (PointedCone.coneLattice_mono hface.le) ?_)
    · intro u hu
      have hexp := eq_intBasis_sum_of_mem_coneLattice_standardTropicalCone (by omega) hkn hm₀ hu
      let coeff : Fin (k - 1) → ℤ := fun a ↦ u (ι a) - u (nextCoord ι m₀ a)
      have hu_eq : u = (u m₀ • intSubsetVec Finset.univ +
          ∑ a ∈ Finset.univ.erase a₀, coeff a • intSubsetVec (standardPrefixSet ι a)) +
          coeff a₀ • intSubsetVec (standardPrefixSet ι a₀) := by
        conv_lhs => rw [hexp]
        dsimp only [coeff, nextCoord]
        rw [← Finset.add_sum_erase Finset.univ (fun a ↦
          (u (ι a) - u (if h : a.1 + 1 < k - 1 then ι ⟨a.1 + 1, h⟩ else m₀)) •
            intSubsetVec (standardPrefixSet ι a)) (Finset.mem_univ a₀)]
        abel
      rw [hu_eq]; let L := (ridgeCone ι m₀ a₀).coneLattice
      refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (L.add_mem
        (L.zsmul_mem (PointedCone.mem_coneLattice_iff.mpr (intVecToReal_intSubsetVec _ ▸
          stdSubsetVec_univ_mem_ridgeCone_coneSpan ι m₀ a₀)) _)
        (AddSubgroup.sum_mem _ fun a ha ↦ L.zsmul_mem (PointedCone.mem_coneLattice_iff.mpr
          (intVecToReal_intSubsetVec _ ▸ stdSubsetVec_prefix_mem_ridgeCone_coneSpan
            ι hm₀ (Finset.ne_of_mem_erase ha))) _)))
        (AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) _))
    · rw [AddSubgroup.zmultiples_le, PointedCone.mem_coneLattice_iff, intVecToReal_intSubsetVec]
      exact (standardTropicalCone ι).subset_coneSpan
        (stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι a₀)
  exact ⟨hface, hdim, hnot_span, ⟨0, Submodule.zero_mem _, by
    rw [add_zero, intVecToReal_intSubsetVec]
    exact stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι a₀⟩, hlat⟩

private lemma exists_ridgeCone_of_isFaceOf {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι)
    {τ : PointedCone ℝ (Fin n → ℝ)} (hface : τ.IsFaceOf (standardTropicalCone ι))
    (hdim : τ.coneDim + 1 = (standardTropicalCone ι).coneDim) :
    ∃ a₀ : Fin (k - 1), τ = ridgeCone ι m₀ a₀ := by
  have hex_not : ∃ a₀ : Fin (k - 1), stdSubsetVec (standardPrefixSet ι a₀) ∉ τ := by
    by_contra hall; push Not at hall
    have hle : standardTropicalCone ι ≤ τ := by
      rw [standardTropicalCone_def]; refine Submodule.span_le.mpr ?_
      rintro y (rfl | rfl | ⟨a, _, rfl⟩)
      exacts [hface.lineal_le ⟨neg_stdSubsetVec_univ_mem_standardTropicalCone ι,
          by simpa using stdSubsetVec_univ_mem_standardTropicalCone ι⟩,
        hface.lineal_le ⟨stdSubsetVec_univ_mem_standardTropicalCone ι,
          neg_stdSubsetVec_univ_mem_standardTropicalCone ι⟩, hall a]
    rw [le_antisymm hface.le hle] at hdim; omega
  obtain ⟨a₀, ha₀⟩ := hex_not
  have hle_ridge : τ ≤ ridgeCone ι m₀ a₀ := by
    intro x hxτ; have hxσ := hface.le hxτ; refine ⟨hxσ, LinearMap.mem_ker.mpr ?_⟩
    have hx' := (mem_standardTropicalCone_iff (by omega) hkn).mp hxσ
    let coeff : Fin (k - 1) → ℝ := fun a ↦ x (ι a) - x (nextCoord ι m₀ a)
    have hcoeff_nn : ∀ a, 0 ≤ coeff a :=
      fun a ↦ ridgeFunctional_nonneg_on_cone (by omega) hkn ι hm₀ a x hxσ
    rw [ridgeFunctional_apply]; change coeff a₀ = 0; by_contra hne
    have hpos : 0 < coeff a₀ := lt_of_le_of_ne (hcoeff_nn a₀) (Ne.symm hne)
    let rem : Fin n → ℝ := x m₀ • stdSubsetVec (Finset.univ : Finset (Fin n)) +
      ∑ a ∈ Finset.univ.erase a₀, coeff a • stdSubsetVec (standardPrefixSet ι a)
    have hrem_mem : rem ∈ standardTropicalCone ι :=
      (standardTropicalCone ι).add_mem (smul_stdSubsetVec_univ_mem_standardTropicalCone ι (x m₀))
        ((standardTropicalCone ι).sum_mem fun a _ ↦ PointedCone.smul_mem _ (hcoeff_nn a)
          (stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι a))
    have hx_eq : coeff a₀ • stdSubsetVec (standardPrefixSet ι a₀) + rem = x := by
      conv_rhs =>
        rw [stdSubsetVec_expansion ι hm₀ x hx'.2.2, ← Finset.add_sum_erase Finset.univ
          (fun a ↦ coeff a • stdSubsetVec (standardPrefixSet ι a)) (Finset.mem_univ a₀)]
      dsimp only [rem]; abel
    exact ha₀ (hface.mem_of_smul_add_mem
      (stdSubsetVec_standardPrefixSet_mem_standardTropicalCone ι a₀) hrem_mem hpos (hx_eq ▸ hxτ))
  have hface_sub : τ.IsFaceOf (ridgeCone ι m₀ a₀) := (PointedCone.IsFaceOf.isFaceOf_iff_le hface
    (ridgeCone_isFaceOf (by omega) hkn ι hm₀ a₀)).mpr hle_ridge
  have hspan_eq : τ.coneSpan = (ridgeCone ι m₀ a₀).coneSpan := by
    refine Submodule.eq_of_le_of_finrank_eq (PointedCone.coneSpan_mono hle_ridge) ?_
    rw [← PointedCone.coneDim_def, ← PointedCone.coneDim_def, coneDim_ridgeCone hk hkn ι hm₀ a₀]
    have hdimσ := coneDim_standardTropicalCone (by omega) hkn ι; omega
  exact ⟨a₀, le_antisymm hle_ridge fun x hx ↦
    hface_sub.mem_of_mem_coneSpan hx (hspan_eq ▸ (ridgeCone ι m₀ a₀).subset_coneSpan hx)⟩

private lemma isRational_of_mem_incidentRidgeFacets {k n : ℕ}
    {τ σ : PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ ∈ (standardTropicalLinearSpace k n).incidentRidgeFacets τ) :
    σ.IsRationalCone :=
  let ⟨ι, hι⟩ :=
    mem_cones_standardTropicalLinearSpace_iff.mp (mem_incidentRidgeFacets_iff.mp hσ).1
  hι ▸ isRationalCone_standardTropicalCone ι

private lemma antitone_swap_adj_iff {m : ℕ} {f : Fin m → ℝ} {a₀ b₀ : Fin m}
    (hba : b₀.1 = a₀.1 + 1) (heq : f a₀ = f b₀) :
    Antitone (f ∘ Equiv.swap a₀ b₀) ↔ Antitone f := by
  have hmain : ∀ {g : Fin m → ℝ}, Antitone g → g a₀ = g b₀ →
      Antitone (g ∘ Equiv.swap a₀ b₀) := fun hg hgab i j hij ↦ by
    by_cases hpair : i = a₀ ∧ j = b₀
    · simp [hpair.1, hpair.2, hgab]
    · refine hg (Fin.le_def.mpr ?_); simp only [Equiv.swap_apply_def]
      have hij' : i.1 ≤ j.1 := hij
      have hne : ¬ (i.1 = a₀.1 ∧ j.1 = b₀.1) := fun ⟨h1, h2⟩ ↦ hpair ⟨Fin.ext h1, Fin.ext h2⟩
      split_ifs with hi1 hi2 hj1 hj2 <;> simp_all [Fin.ext_iff] <;> omega
  exact ⟨fun h i j hij ↦ by simpa using hmain h (by simp [heq]) hij, fun h ↦ hmain h heq⟩

private lemma ridgeCone_swap_eq {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n}
    {a₀ : Fin (k - 1)} (ha₀ : a₀.1 + 1 < k - 1) :
    let b₀ : Fin (k - 1) := ⟨a₀.1 + 1, ha₀⟩
    let ι' : Fin (k - 1) ↪ Fin n := (Equiv.swap a₀ b₀).toEmbedding.trans ι
    ridgeCone ι m₀ a₀ = ridgeCone ι' m₀ a₀ := by
  intro b₀ ι'
  have hrange : Set.range ι' = Set.range ι := by
    ext u; simp only [Set.mem_range, ι', Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨Equiv.swap a₀ b₀ c, hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨Equiv.swap a₀ b₀ c, by simpa using hc⟩⟩
  ext x; simp only [mem_ridgeCone_iff, nextCoord, ha₀, ↓reduceDIte,
    mem_standardTropicalCone_iff (by omega) hkn, hrange]
  have hι' : ι' a₀ = ι b₀ ∧ ι' b₀ = ι a₀ := by simp [ι']
  rw [hι'.1, hι'.2]; constructor
  · rintro ⟨⟨hanti, hge, hconst⟩, heq⟩
    exact ⟨⟨(antitone_swap_adj_iff (m := k - 1) (f := fun j ↦ x (ι j)) rfl heq).mpr hanti,
      fun a m hm ↦ hge (Equiv.swap a₀ b₀ a) m hm, hconst⟩, heq.symm⟩
  · rintro ⟨⟨hanti, hge, hconst⟩, heq⟩
    exact ⟨⟨(antitone_swap_adj_iff (m := k - 1) (f := fun j ↦ x (ι j)) rfl heq.symm).mp hanti,
      fun a m hm ↦ by simpa [ι'] using hge (Equiv.swap a₀ b₀ a) m hm, hconst⟩, heq.symm⟩

private lemma balanced_swap_case {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι)
    {a₀ : Fin (k - 1)} (ha₀ : a₀.1 + 1 < k - 1) :
    (standardTropicalLinearSpace k n).IsBalancedAtRidge (ridgeCone ι m₀ a₀) := by
  classical
  let b₀ : Fin (k - 1) := ⟨a₀.1 + 1, ha₀⟩
  let ι' : Fin (k - 1) ↪ Fin n := (Equiv.swap a₀ b₀).toEmbedding.trans ι
  let τ := ridgeCone ι m₀ a₀
  have hτ_swap : τ = ridgeCone ι' m₀ a₀ := ridgeCone_swap_eq hk hkn ι ha₀
  have hm₀' : m₀ ∉ Set.range ι' := fun ⟨c, hc⟩ ↦ hm₀ ⟨Equiv.swap a₀ b₀ c, hc⟩
  have hne_ab : a₀ ≠ b₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [b₀] at hv; omega
  have hS_eq : ({standardTropicalCone ι, standardTropicalCone ι'} :
      Finset (PointedCone ℝ (Fin n → ℝ))) =
      (standardTropicalLinearSpace k n).incidentRidgeFacets τ := by
    ext σ; rw [WeightedConeComplex.mem_incidentRidgeFacets_iff,
      mem_cones_standardTropicalLinearSpace_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨ι, rfl⟩, ridgeCone_isFaceOf (by omega) hkn ι hm₀ a₀, by
          rw [coneDim_ridgeCone hk hkn ι hm₀ a₀,
            coneDim_standardTropicalCone (by omega) hkn ι]; omega⟩
      · exact ⟨⟨ι', rfl⟩, hτ_swap ▸ ridgeCone_isFaceOf (by omega) hkn ι' hm₀' a₀, by
          rw [hτ_swap, coneDim_ridgeCone hk hkn ι' hm₀' a₀,
            coneDim_standardTropicalCone (by omega) hkn ι']; omega⟩
    · rintro ⟨⟨ι'', rfl⟩, hface, _⟩
      let idx : Fin (k - 1) → ℕ := fun j ↦ if j.1 ≤ a₀.1 then j.1 + 1 else j.1
      let r : Fin (k - 1) → ℝ := fun j ↦ (k : ℝ) + 1 - (idx j : ℝ)
      have hidx_mono : Monotone idx := fun i j hij ↦ by
        have hij' : i.1 ≤ j.1 := hij; dsimp only [idx]; split_ifs <;> omega
      have hrank_anti : Antitone r := fun i j hij ↦
        sub_le_sub_left (Nat.cast_le.mpr (hidx_mono hij)) _
      have hrank_eq : r a₀ = r b₀ := by
        have hna : ¬ (b₀.1 ≤ a₀.1) := by dsimp [b₀]; omega
        simp only [r, idx, le_refl, ↓reduceIte, hna]; dsimp [b₀]
      have hrank_ge2 : ∀ j : Fin (k - 1), (2 : ℝ) ≤ r j := fun j ↦ by
        have h1 : (idx j : ℝ) + 1 ≤ k := by
          exact_mod_cast (by dsimp only [idx]; split_ifs <;> omega : idx j + 1 ≤ k)
        dsimp only [r]; linarith
      let x₀ := rankTestVec ι r
      have hx₀_τ : x₀ ∈ τ := (mem_ridgeCone_iff _ _ _).mpr ⟨(mem_standardTropicalCone_iff
        (by omega) hkn).mpr ⟨fun i j hij ↦ by simpa [x₀, rankTestVec_apply] using hrank_anti hij,
        fun j m hm ↦ by simp only [x₀, rankTestVec_apply, rankTestVec_notMem _ _ hm]
                        linarith [hrank_ge2 j],
        fun m₁ m₂ h₁ h₂ ↦ by simp [x₀, rankTestVec_notMem _ _ h₁, rankTestVec_notMem _ _ h₂]⟩,
        by simp only [nextCoord, ha₀, ↓reduceDIte]
           change x₀ (ι a₀) = x₀ (ι b₀); simpa [x₀, rankTestVec_apply] using hrank_eq⟩
      have hx₀_σ : x₀ ∈ standardTropicalCone ι'' := hface.le hx₀_τ
      have hsub := rankTestVec_subset_range (by omega) hkn le_rfl
        (fun j ↦ by linarith [hrank_ge2 j]) hx₀_σ
      obtain ⟨π, hπ, hrank_π⟩ := rankTestVec_perm_eq ι ι'' hrank_anti hsub
        ((mem_standardTropicalCone_iff (by omega) hkn).mp hx₀_σ).1
      have hfix : ∀ c : Fin (k - 1), c ≠ a₀ → c ≠ b₀ → π c = c := fun c hca hcb ↦ by
        have hEq : idx (π c) = idx c := Nat.cast_injective (R := ℝ) (by
          have := hrank_π c; dsimp only [r] at this; linarith)
        have hca' := Fin.val_ne_of_ne hca; have hcb' := Fin.val_ne_of_ne hcb
        dsimp only [idx, b₀] at hEq hcb'; apply Fin.ext; split_ifs at hEq <;> omega
      have hmem_ab : ∀ x, x = a₀ ∨ x = b₀ → π x = a₀ ∨ π x = b₀ := fun x hx ↦ by
        by_contra hnot; push Not at hnot
        have hpx : π x = x := π.injective (hfix (π x) hnot.1 hnot.2)
        exact hx.elim (fun h1 ↦ hnot.1 (hpx.trans h1)) (fun h2 ↦ hnot.2 (hpx.trans h2))
      rcases hmem_ab a₀ (Or.inl rfl) with hpa | hpa
      · left; congr 1; ext c; rw [hπ c]
        by_cases hca : c = a₀; · rw [hca, hpa]
        by_cases hcb : c = b₀
        · rw [hcb, (hmem_ab b₀ (Or.inr rfl)).resolve_left
            fun h ↦ hne_ab.symm (π.injective (h.trans hpa.symm))]
        rw [hfix c hca hcb]
      · right; have hpb := (hmem_ab b₀ (Or.inr rfl)).resolve_right
          fun h ↦ hne_ab.symm (π.injective (h.trans hpa.symm))
        congr 1; ext c; rw [hπ c]
        by_cases hca : c = a₀; · simp [ι', hca, hpa]
        by_cases hcb : c = b₀; · simp [ι', hcb, hpb]
        simp [ι', Equiv.swap_apply_of_ne_of_ne hca hcb, hfix c hca hcb]
  rw [isBalancedAtRidge_iff_exists fun _ hσ ↦ isRational_of_mem_incidentRidgeFacets hσ]
  let v : PointedCone ℝ (Fin n → ℝ) → (Fin n → ℤ) := fun σ ↦
    if σ = standardTropicalCone ι then intSubsetVec (standardPrefixSet ι a₀)
    else intSubsetVec (standardPrefixSet ι' a₀)
  have hne_cones : standardTropicalCone ι' ≠ standardTropicalCone ι := fun h ↦ by
    have h2 := congrArg (fun f : Fin (k - 1) ↪ Fin n ↦ f a₀)
      (standardTropicalCone_injective (by omega) hkn h)
    exact hne_ab (ι.injective (by simpa [ι'] using h2)).symm
  refine ⟨v, fun σ hσ ↦ ?_, ?_⟩
  · rw [← hS_eq, Finset.mem_insert, Finset.mem_singleton] at hσ; rcases hσ with rfl | rfl
    · simp only [v, ↓reduceIte]
      exact isOutwardRidgeGenerator_standardTropicalCone hk hkn ι hm₀ a₀
    · simp only [v, hne_cones, ↓reduceIte]
      change (standardTropicalCone ι').IsOutwardRidgeGenerator τ _
      rw [hτ_swap]; exact isOutwardRidgeGenerator_standardTropicalCone hk hkn ι' hm₀' a₀
  · rw [← hS_eq, Finset.sum_pair hne_cones.symm, weight_standardTropicalLinearSpace,
      weight_standardTropicalLinearSpace, one_smul, one_smul]
    simp only [v, ↓reduceIte, hne_cones]
    have hQ_eq : prevPrefixSet ι' a₀ = prevPrefixSet ι a₀ := by
      ext u; simp only [mem_prevPrefixSet_iff]
      exact exists_congr fun j ↦ and_congr_right fun l ↦ by
        have hjb : j ≠ b₀ :=
          (l.trans (show a₀ < b₀ from Fin.lt_def.mpr (by dsimp [b₀]; omega))).ne
        simp [ι', Equiv.swap_apply_of_ne_of_ne l.ne hjb]
    have hPb_prev : prevPrefixSet ι b₀ = standardPrefixSet ι a₀ := by
      ext u; simp only [mem_prevPrefixSet_iff, mem_standardPrefixSet_iff, Fin.lt_def, Fin.le_def]
      exact exists_congr fun j ↦ and_congr_left fun _ ↦ by dsimp [b₀]; omega
    have hvec : intSubsetVec (standardPrefixSet ι a₀) + intSubsetVec (standardPrefixSet ι' a₀) =
        intSubsetVec (prevPrefixSet ι a₀) + intSubsetVec (standardPrefixSet ι b₀) := by
      have hbP : ι b₀ ∉ standardPrefixSet ι a₀ := by
        rw [apply_mem_standardPrefixSet_iff, Fin.not_le, Fin.lt_def]; dsimp [b₀]; omega
      rw [standardPrefixSet_eq_insert ι' a₀, hQ_eq, standardPrefixSet_eq_insert ι b₀, hPb_prev,
        show ι' a₀ = ι b₀ by simp [ι'], intSubsetVec_insert_of_notMem fun h ↦ hbP
          (standardPrefixSet_eq_insert ι a₀ ▸ Finset.mem_insert_of_mem h),
        intSubsetVec_insert_of_notMem hbP]; abel
    rw [hvec, intVecToReal_add, intVecToReal_intSubsetVec, intVecToReal_intSubsetVec]
    exact τ.coneSpan.add_mem (stdSubsetVec_prevPrefixSet_mem_ridgeCone_coneSpan ι hm₀ a₀)
      (stdSubsetVec_prefix_mem_ridgeCone_coneSpan ι hm₀ hne_ab.symm)

private def embReplace {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (a₀ : Fin (k - 1)) (m : Fin n)
    (hm : ∀ j : Fin (k - 1), j ≠ a₀ → ι j ≠ m) : Fin (k - 1) ↪ Fin n where
  toFun j := if j = a₀ then m else ι j
  inj' j₁ j₂ h := by
    by_cases h₁ : j₁ = a₀ <;> by_cases h₂ : j₂ = a₀ <;> simp only [h₁, ↓reduceIte, h₂] at h
    exacts [h₁.trans h₂.symm, absurd h.symm (hm j₂ h₂), absurd h (hm j₁ h₁), ι.injective h]

private lemma embReplace_apply {k n : ℕ} (ι : Fin (k - 1) ↪ Fin n) (a₀ : Fin (k - 1))
    (m : Fin n) (hm : ∀ j, j ≠ a₀ → ι j ≠ m) (j : Fin (k - 1)) :
    embReplace ι a₀ m hm j = if j = a₀ then m else ι j := rfl

private lemma mem_ridgeCone_last_iff {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι)
    {a₀ : Fin (k - 1)} (ha₀ : ¬ a₀.1 + 1 < k - 1) {x : Fin n → ℝ} :
    x ∈ ridgeCone ι m₀ a₀ ↔
      (∀ a b : Fin (k - 1), a ≤ b → b < a₀ → x (ι b) ≤ x (ι a)) ∧
      (∀ a : Fin (k - 1), a < a₀ → ∀ u ∉ prevPrefixSet ι a₀, x u ≤ x (ι a)) ∧
      (∀ u₁ u₂, u₁ ∉ prevPrefixSet ι a₀ → u₂ ∉ prevPrefixSet ι a₀ → x u₁ = x u₂) := by
  have hlt_ne : ∀ j : Fin (k - 1), j ≠ a₀ ↔ j < a₀ := fun j ↦
    ⟨fun hj ↦ Fin.lt_def.mpr (by omega), fun hj ↦ hj.ne⟩
  have hnot_range : ∀ u, u ∉ Set.range ι ↔ u ∉ prevPrefixSet ι a₀ ∧ u ≠ ι a₀ := fun u ↦ by
    rw [mem_prevPrefixSet_iff]
    exact ⟨fun hu ↦ ⟨fun ⟨j, _, hj⟩ ↦ hu ⟨j, hj⟩, fun h ↦ hu ⟨a₀, h.symm⟩⟩,
      fun ⟨huQ, hula⟩ ⟨j, hj⟩ ↦ if hja : j = a₀ then hula (hj.symm.trans (congrArg ι hja))
        else huQ ⟨j, (hlt_ne j).mp hja, hj⟩⟩
  have hιa₀_notQ := apply_notMem_prevPrefixSet ι a₀
  have hm₀_notQ := notMem_prevPrefixSet_of_notMem_range (a₀ := a₀) hm₀
  rw [mem_ridgeCone_iff, nextCoord, dite_eq_right_iff.mpr fun h ↦ absurd h ha₀,
    mem_standardTropicalCone_iff (by omega) hkn]; constructor
  · rintro ⟨⟨hanti, hge, hconst⟩, heq⟩
    have hconstQ : ∀ u₁ u₂, u₁ ∉ prevPrefixSet ι a₀ → u₂ ∉ prevPrefixSet ι a₀ → x u₁ = x u₂ :=
      have hall : ∀ u, u ∉ prevPrefixSet ι a₀ → x u = x m₀ := fun u hu ↦
        if hula : u = ι a₀ then hula ▸ heq else hconst u m₀ ((hnot_range u).mpr ⟨hu, hula⟩) hm₀
      fun u₁ u₂ hu₁ hu₂ ↦ (hall u₁ hu₁).trans (hall u₂ hu₂).symm
    exact ⟨fun a b hab _ ↦ hanti a b hab,
      fun a _ u hu ↦ (hconstQ u m₀ hu hm₀_notQ).trans_le (hge a m₀ hm₀), hconstQ⟩
  · rintro ⟨hantiQ, hgeQ, hconstQ⟩
    refine ⟨⟨fun a b hab ↦ ?_, fun a m hm ↦ ?_, fun m₁ m₂ hm₁ hm₂ ↦
        hconstQ m₁ m₂ ((hnot_range m₁).mp hm₁).1 ((hnot_range m₂).mp hm₂).1⟩,
      hconstQ (ι a₀) m₀ hιa₀_notQ hm₀_notQ⟩
    · by_cases hb : b = a₀
      · subst hb; by_cases ha : a = b
        exacts [ha ▸ le_rfl, hgeQ a ((hlt_ne a).mp ha) (ι b) hιa₀_notQ]
      · exact hantiQ a b hab ((hlt_ne b).mp hb)
    · have hmQ := ((hnot_range m).mp hm).1; by_cases ha : a = a₀
      exacts [(hconstQ m (ι a) hmQ (ha ▸ hιa₀_notQ)).le, hgeQ a ((hlt_ne a).mp ha) m hmQ]

private lemma ridgeCone_last_eq {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι)
    {a₀ : Fin (k - 1)} (ha₀ : ¬ a₀.1 + 1 < k - 1) {m m' : Fin n}
    (hm : ∀ j : Fin (k - 1), j ≠ a₀ → ι j ≠ m)
    (hm' : ∀ j : Fin (k - 1), j ≠ a₀ → ι j ≠ m') (hmm' : m ≠ m') :
    ridgeCone ι m₀ a₀ = ridgeCone (embReplace ι a₀ m hm) m' a₀ := by
  let ι' := embReplace ι a₀ m hm
  have hm'_not : m' ∉ Set.range ι' := fun ⟨j, hj⟩ ↦ by
    rw [embReplace_apply] at hj; split_ifs at hj with hja; exacts [hmm' hj, hm' j hja hj]
  have hagree : ∀ j : Fin (k - 1), j < a₀ → ι' j = ι j := fun j hj ↦ by
    rw [embReplace_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj.ne]
  have hQ_eq : prevPrefixSet ι' a₀ = prevPrefixSet ι a₀ := by
    ext u; simp only [mem_prevPrefixSet_iff]
    exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [hagree j hj]
  ext x; rw [mem_ridgeCone_last_iff hk hkn ι hm₀ ha₀,
    mem_ridgeCone_last_iff hk hkn ι' hm'_not ha₀, hQ_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun a b hab hb ↦ by
      rw [hagree a (hab.trans_lt hb), hagree b hb]; exact h1 a b hab hb,
      fun a ha u hu ↦ by rw [hagree a ha]; exact h2 a ha u hu, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun a b hab hb ↦ by
      rw [← hagree a (hab.trans_lt hb), ← hagree b hb]; exact h1 a b hab hb,
      fun a ha u hu ↦ by rw [← hagree a ha]; exact h2 a ha u hu, h3⟩⟩

private lemma balanced_last_case {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ι : Fin (k - 1) ↪ Fin n) {m₀ : Fin n} (hm₀ : m₀ ∉ Set.range ι)
    {a₀ : Fin (k - 1)} (ha₀ : ¬ a₀.1 + 1 < k - 1) :
    (standardTropicalLinearSpace k n).IsBalancedAtRidge (ridgeCone ι m₀ a₀) := by
  classical
  let Q := prevPrefixSet ι a₀; let M : Finset (Fin n) := Qᶜ; let τ := ridgeCone ι m₀ a₀
  have ha₀_last : a₀.1 = k - 2 := by omega
  have hlt_ne : ∀ j : Fin (k - 1), j ≠ a₀ ↔ j < a₀ := fun j ↦
    ⟨fun hj ↦ Fin.lt_def.mpr (by omega), fun hj ↦ hj.ne⟩
  have hQcard : Q.card = k - 2 := ha₀_last ▸ card_prevPrefixSet ι a₀
  have hM_prop : ∀ m ∈ M, ∀ j : Fin (k - 1), j ≠ a₀ → ι j ≠ m := fun m hm j hj heq ↦
    (Finset.mem_compl.mp hm) ((mem_prevPrefixSet_iff ι a₀ m).mpr ⟨j, (hlt_ne j).mp hj, heq⟩)
  have hm₀_M : m₀ ∈ M := Finset.mem_compl.mpr (notMem_prevPrefixSet_of_notMem_range hm₀)
  have hιa₀_M : ι a₀ ∈ M := Finset.mem_compl.mpr (apply_notMem_prevPrefixSet ι a₀)
  have hιa₀_ne_m₀ : ι a₀ ≠ m₀ := fun h ↦ hm₀ ⟨a₀, h⟩
  let ιOf : M → (Fin (k - 1) ↪ Fin n) := fun m ↦ embReplace ι a₀ m.1 (hM_prop m.1 m.2)
  let S : Finset (PointedCone ℝ (Fin n → ℝ)) :=
    M.attach.image fun m ↦ standardTropicalCone (ιOf m)
  have hιOf_inj : Function.Injective fun m : M ↦ standardTropicalCone (ιOf m) :=
    fun m₁ m₂ heq ↦ Subtype.ext <| by
      simpa [ιOf, embReplace_apply] using congrArg (fun f : Fin (k - 1) ↪ Fin n ↦ f a₀)
        (standardTropicalCone_injective (by omega) hkn heq)
  have hP_eq : ∀ m : M, standardPrefixSet (ιOf m) a₀ = insert m.1 Q := fun m ↦ by
    rw [standardPrefixSet_eq_insert (ιOf m) a₀]; congr 1
    · simp [ιOf, embReplace_apply]
    · ext u; simp only [mem_prevPrefixSet_iff, Q]
      exact exists_congr fun j ↦ and_congr_right fun hj ↦ by simp [ιOf, embReplace_apply, hj.ne]
  have hface_m : ∀ m : M, τ.IsFaceOf (standardTropicalCone (ιOf m)) ∧
      τ.coneDim + 1 = (standardTropicalCone (ιOf m)).coneDim ∧
      (standardTropicalCone (ιOf m)).IsOutwardRidgeGenerator τ
        (intSubsetVec (insert m.1 Q)) := fun m ↦ by
    let m' : Fin n := if m.1 = m₀ then ι a₀ else m₀
    have hm'M : m' ∈ M := by dsimp only [m']; split_ifs <;> assumption
    have hmm' : m.1 ≠ m' := by
      dsimp only [m']; split_ifs with h <;> [exact h ▸ hιa₀_ne_m₀.symm; exact h]
    have hτ_eq : τ = ridgeCone (ιOf m) m' a₀ :=
      ridgeCone_last_eq hk hkn ι hm₀ ha₀ (hM_prop m.1 m.2) (hM_prop m' hm'M) hmm'
    have hm'_not : m' ∉ Set.range (ιOf m) := fun ⟨j, hj⟩ ↦ by
      dsimp only [ιOf] at hj; rw [embReplace_apply] at hj; split_ifs at hj with hja
      exacts [hmm' hj, hM_prop m' hm'M j hja hj]
    refine ⟨hτ_eq ▸ ridgeCone_isFaceOf (by omega) hkn (ιOf m) hm'_not a₀, by
      rw [hτ_eq, coneDim_ridgeCone hk hkn (ιOf m) hm'_not a₀,
        coneDim_standardTropicalCone (by omega) hkn (ιOf m)]; omega, ?_⟩
    rw [← hP_eq m, hτ_eq]
    exact isOutwardRidgeGenerator_standardTropicalCone hk hkn (ιOf m) hm'_not a₀
  have hS_eq : S = (standardTropicalLinearSpace k n).incidentRidgeFacets τ := by
    ext σ; rw [WeightedConeComplex.mem_incidentRidgeFacets_iff,
      mem_cones_standardTropicalLinearSpace_iff]; constructor
    · intro hσ; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hσ
      exact ⟨⟨ιOf m, rfl⟩, (hface_m m).1, (hface_m m).2.1⟩
    · rintro ⟨⟨ι', rfl⟩, hface, _⟩
      let iSub : Fin (k - 2) ↪ Fin (k - 1) :=
        ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      let f : Fin (k - 2) ↪ Fin n := iSub.trans ι
      let r : Fin (k - 2) → ℝ := fun j ↦ (k : ℝ) - (j.1 : ℝ)
      let x₀ := rankTestVec f r
      have hr_pos : ∀ j : Fin (k - 2), (2 : ℝ) ≤ r j := fun j ↦ by
        have hj' : (j.1 : ℝ) + 2 ≤ k := by exact_mod_cast (by have := j.2; omega : j.1 + 2 ≤ k)
        dsimp only [r]; linarith
      have hf_range : Set.range f = (Q : Set (Fin n)) := by
        ext u; simp only [Set.mem_range, Finset.mem_coe, Q, mem_prevPrefixSet_iff, f, iSub,
          Function.Embedding.trans_apply]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), hj⟩,
          fun ⟨j, hj, hju⟩ ↦ ⟨⟨j.1, by have := Fin.lt_def.mp hj; omega⟩, hju⟩⟩
      have hx₀_apply : ∀ j : Fin (k - 1), j < a₀ → x₀ (ι j) = (k : ℝ) - (j.1 : ℝ) := fun j hj ↦
        rankTestVec_apply f r ⟨j.1, by have := Fin.lt_def.mp hj; omega⟩
      have hx₀_notQ : ∀ u ∉ Q, x₀ u = 0 := fun u hu ↦ rankTestVec_notMem f r (hf_range.symm ▸ hu)
      have hx₀_τ : x₀ ∈ τ := (mem_ridgeCone_last_iff hk hkn ι hm₀ ha₀).mpr
        ⟨fun a b hab hb ↦ by rw [hx₀_apply a (hab.trans_lt hb), hx₀_apply b hb]
                             exact sub_le_sub_left (Nat.cast_le.mpr hab) _,
         fun a ha u hu ↦ by rw [hx₀_notQ u hu, hx₀_apply a ha]
                            have ha' := hr_pos ⟨a.1, by have := Fin.lt_def.mp ha; omega⟩
                            dsimp only [r] at ha'; linarith,
         fun u₁ u₂ hu₁ hu₂ ↦ by simp [hx₀_notQ _ hu₁, hx₀_notQ _ hu₂]⟩
      have hx₀_σ : x₀ ∈ standardTropicalCone ι' := hface.le hx₀_τ
      have hQ_sub : (Q : Set (Fin n)) ⊆ Set.range ι' := hf_range ▸ rankTestVec_subset_range
        (by omega) hkn (by omega) (fun j ↦ by linarith [hr_pos j]) hx₀_σ
      have hx₀_σ' := (mem_standardTropicalCone_iff (by omega) hkn).mp hx₀_σ
      have hc_lt_Q : ∀ c : Fin (k - 1), c < a₀ → ι' c ∈ Q := fun c hc ↦ by
        by_contra hcQ
        have hsub_c : Q ⊆ (Finset.Iio c).image ι' := fun u hu ↦ by
          obtain ⟨d, hd⟩ := hQ_sub hu
          have hdc : d < c := by_contra fun hle ↦ by
            rw [not_lt] at hle
            have h1 := hx₀_σ'.1 c d hle; rw [hx₀_notQ (ι' c) hcQ, hd] at h1
            obtain ⟨j, hj, rfl⟩ := (mem_prevPrefixSet_iff ι a₀ u).mp hu
            rw [hx₀_apply j hj] at h1
            have hj' := hr_pos ⟨j.1, by have := Fin.lt_def.mp hj; omega⟩
            dsimp only [r] at hj'; linarith
          exact Finset.mem_image.mpr ⟨d, Finset.mem_Iio.mpr hdc, hd⟩
        have hle_c := (Finset.card_le_card hsub_c).trans Finset.card_image_le
        rw [hQcard, Fin.card_Iio] at hle_c; have := Fin.lt_def.mp hc; omega
      let g : Fin (k - 2) ↪ Fin n := iSub.trans ι'
      have hg_img : Finset.univ.image g = Q := Finset.eq_of_subset_of_card_le
        (fun u hu ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp hu; hj ▸ hc_lt_Q (iSub j)
          (Fin.lt_def.mpr (by dsimp [iSub]; rw [ha₀_last]; exact j.2)))
        (by rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin, hQcard])
      have hg_range : Set.range g = (Q : Set (Fin n)) := by rw [← hg_img]; ext u; simp
      have hlast_M : ι' a₀ ∈ M := Finset.mem_compl.mpr fun hmem ↦ by
        obtain ⟨j, hj⟩ := hg_range.symm ▸ Finset.mem_coe.mpr hmem
        exact (Fin.lt_def.mpr (by dsimp [iSub]; rw [ha₀_last]; exact j.2 :
          (iSub j).1 < a₀.1)).ne (ι'.injective hj)
      have hgf := rankTestVec_eq_of_antitone (k := k) f g (hf_range ▸ hg_range ▸ subset_rfl)
        (fun a b hab ↦ hx₀_σ'.1 (iSub a) (iSub b) hab)
      have hι'_eq : ι' = ιOf ⟨ι' a₀, hlast_M⟩ := Function.Embedding.ext fun c ↦ by
        dsimp only [ιOf]; rw [embReplace_apply]; split_ifs with hca
        · rw [hca]
        · exact congrArg (fun φ : Fin (k - 2) ↪ Fin n ↦
            φ ⟨c.1, by have := Fin.lt_def.mp ((hlt_ne c).mp hca); omega⟩) hgf
      exact Finset.mem_image.mpr ⟨⟨ι' a₀, hlast_M⟩, Finset.mem_attach _ _, congrArg _ hι'_eq.symm⟩
  rw [isBalancedAtRidge_iff_exists fun _ hσ ↦ isRational_of_mem_incidentRidgeFacets hσ]
  let v : PointedCone ℝ (Fin n → ℝ) → (Fin n → ℤ) := fun σ ↦
    if h : ∃ m : M, standardTropicalCone (ιOf m) = σ
    then intSubsetVec (insert h.choose.1 Q) else 0
  have hv_apply : ∀ m : M, v (standardTropicalCone (ιOf m)) = intSubsetVec (insert m.1 Q) :=
    fun m ↦ by dsimp only [v]; split_ifs with h
               exacts [congrArg (fun x ↦ intSubsetVec (insert x.1 Q)) (hιOf_inj h.choose_spec),
                 absurd ⟨m, rfl⟩ h]
  refine ⟨v, fun σ hσ ↦ ?_, ?_⟩
  · rw [← hS_eq, Finset.mem_image] at hσ; obtain ⟨m, _, rfl⟩ := hσ
    rw [hv_apply m]; exact (hface_m m).2.2
  · have hsum_eq : (∑ σ ∈ (standardTropicalLinearSpace k n).incidentRidgeFacets τ,
        (standardTropicalLinearSpace k n).weight σ • v σ) =
        ∑ m ∈ M, intSubsetVec (insert m Q) := by
      rw [← hS_eq, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hιOf_inj h), Finset.sum_congr rfl
        fun m _ ↦ by rw [weight_standardTropicalLinearSpace, one_smul, hv_apply m]]
      exact Finset.sum_attach M fun m ↦ intSubsetVec (insert m Q)
    have hsum_M : (∑ m ∈ M, intSubsetVec (insert m Q)) =
        ((M.card : ℤ) - 1) • intSubsetVec Q + intSubsetVec (Finset.univ : Finset (Fin n)) := by
      rw [Finset.sum_congr rfl fun m hm ↦
          intSubsetVec_insert_of_notMem (Finset.mem_compl.mp hm), Finset.sum_add_distrib,
        Finset.sum_const, ← natCast_zsmul, sum_intSubsetVec_singleton, ← intSubsetVec_add_compl Q,
        sub_smul, one_smul]; abel
    rw [hsum_eq, hsum_M, intVecToReal_add, intVecToReal_zsmul,
      intVecToReal_intSubsetVec, intVecToReal_intSubsetVec]
    exact τ.coneSpan.add_mem
      (τ.coneSpan.smul_mem _ (stdSubsetVec_prevPrefixSet_mem_ridgeCone_coneSpan ι hm₀ a₀))
      (stdSubsetVec_univ_mem_ridgeCone_coneSpan ι m₀ a₀)

/-- For $1 \le k \le n$, `standardTropicalLinearSpace k n` is a balanced rational polyhedral fan
in $\mathbb{R}^n$. -/
theorem isBalancedRationalFan_standardTropicalLinearSpace {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (standardTropicalLinearSpace k n).IsBalancedRationalFan := by
  refine ⟨fun C hC ↦ ?_, ?_, fun τ ⟨σ, hσ, hface, hdim⟩ ↦ ?_⟩
  · obtain ⟨ι, rfl⟩ := mem_cones_standardTropicalLinearSpace_iff.mp hC
    refine ⟨isRationalCone_standardTropicalCone ι, by simp, ?_⟩
    rw [coneDim_standardTropicalCone hk hkn ι, complexDim_standardTropicalLinearSpace hk hkn]
  · refine (WeightedConeComplex.isPolyhedralQuasifan_iff_inf_isFaceOf_of_isRationalCone
      fun C hC ↦ let ⟨ι, hι⟩ := mem_cones_standardTropicalLinearSpace_iff.mp hC
                 hι ▸ isRationalCone_standardTropicalCone ι).mpr fun C₁ h₁ C₂ h₂ ↦ ?_
    obtain ⟨ι₁, rfl⟩ := mem_cones_standardTropicalLinearSpace_iff.mp h₁
    obtain ⟨ι₂, rfl⟩ := mem_cones_standardTropicalLinearSpace_iff.mp h₂
    exact standardTropicalCone_inf_isFaceOf hk hkn ι₁ ι₂
  · obtain ⟨ι, rfl⟩ := mem_cones_standardTropicalLinearSpace_iff.mp hσ
    obtain ⟨m₀, hm₀⟩ := exists_notMem_range_of_le hk hkn ι
    by_cases hk1 : k = 1
    · subst hk1
      have hτ0 : τ.coneDim = 0 := by rw [coneDim_standardTropicalCone hk hkn ι] at hdim; omega
      have hmem : stdSubsetVec (Finset.univ : Finset (Fin n)) ∈ τ := hface.lineal_le
        ⟨stdSubsetVec_univ_mem_standardTropicalCone ι,
          neg_stdSubsetVec_univ_mem_standardTropicalCone ι⟩
      rw [PointedCone.eq_bot_of_coneDim_eq_zero hτ0, Submodule.mem_bot] at hmem
      simpa [stdSubsetVec_apply] using congrFun hmem ⟨0, by omega⟩
    · obtain ⟨a₀, rfl⟩ := exists_ridgeCone_of_isFaceOf (by omega) hkn ι hm₀ hface hdim
      by_cases ha₀ : a₀.1 + 1 < k - 1
      · exact balanced_swap_case (by omega) hkn ι hm₀ ha₀
      · exact balanced_last_case (by omega) hkn ι hm₀ ha₀

end BalancedFan

/-! ### 5. Non-Vacuity and Sharpness Witnesses on $U_{2,3}$ -/

section Witnesses

/-- Non-vacuity witness: `(1, 0, 0)` belongs to `(standardTropicalLinearSpace 2 3).support`. -/
theorem mem_support_standardTropicalLinearSpace_two_three_witness :
    (![1, 0, 0] : Fin 3 → ℝ) ∈ (standardTropicalLinearSpace 2 3).support := by
  rw [mem_support_standardTropicalLinearSpace_iff (by decide) (by decide)]
  refine ⟨0, fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  exact (by decide : 3 - 2 + 1 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card
    fun i hi ↦ by fin_cases i <;> simp_all)

/-- Sharpness witness: `(1, 2, 0)` does not belong to
`(standardTropicalLinearSpace 2 3).support`. -/
theorem notMem_support_standardTropicalLinearSpace_two_three_witness :
    (![1, 2, 0] : Fin 3 → ℝ) ∉ (standardTropicalLinearSpace 2 3).support := by
  rw [mem_support_standardTropicalLinearSpace_iff (by decide) (by decide)]
  rintro ⟨m, hmle, hmcard⟩; have hm0 : m ≤ 0 := by simpa using hmle 2
  have hsub : (Finset.univ.filter fun i : Fin 3 ↦ (![1, 2, 0] : Fin 3 → ℝ) i = m) ⊆ {2} :=
    fun i hi ↦ by have hieq := (Finset.mem_filter.mp hi).2; fin_cases i <;> simp_all <;> linarith
  exact absurd (hmcard.trans ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton 2)))
    (by decide)

/-- Lineality witness: `(-1, -1, -1)` lies in the flag cone `standardTropicalCone` of
`U_{2,3}` via its lineality space $\mathbb{R}\mathbf{1}_3$. -/
theorem lineality_mem_standardTropicalCone_two_three_witness :
    (![-1, -1, -1] : Fin 3 → ℝ) ∈
      standardTropicalCone (Fin.castLEEmb (by decide : 2 - 1 ≤ 3)) := by
  rw [mem_standardTropicalCone_iff (by decide) (by decide)]
  simp [show ∀ i : Fin 3, (![-1, -1, -1] : Fin 3 → ℝ) i = -1 from fun i ↦ by
    fin_cases i <;> norm_num]

/-- Concrete balanced fan witness: `standardTropicalLinearSpace 2 3` is a balanced rational
polyhedral fan in $\mathbb{R}^3$. -/
theorem isBalancedRationalFan_standardTropicalLinearSpace_two_three_witness :
    (standardTropicalLinearSpace 2 3).IsBalancedRationalFan :=
  isBalancedRationalFan_standardTropicalLinearSpace (by decide) (by decide)

end Witnesses

end WeightedConeComplex
