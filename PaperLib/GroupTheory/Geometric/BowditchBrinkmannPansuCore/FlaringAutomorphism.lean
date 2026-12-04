module

public import PaperLib.GroupTheory.FreeGroup.BoundedCancellation
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.GroupTheory.SemidirectProduct.Atoroidal
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

import PaperLib.Geometry.Group.WordMetric
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Word Flaring, Cyclic Flaring, Bounded Cancellation Corridors, and Atoroidal Automorphisms

Develops Bestvina--Feighn word flaring, cyclic flaring, bounded cancellation corridor bounds, and
atoroidality for group automorphisms under standard Lean axioms inside `namespace PaperLib`.

## Main definitions

* `PaperLib.Group.conjMinWordLength`: conjugacy-minimal word length of a group element.
* `PaperLib.MulAut.HasWordFlaringWith`, `PaperLib.MulAut.HasWordFlaring`: word flaring for
  group automorphisms with period `k ≥ 1`, factor `lam > 1`, and threshold `M ≥ 0`.
* `PaperLib.MulAut.HasCyclicFlaringWith`, `PaperLib.MulAut.HasCyclicFlaring`: cyclic flaring for
  group automorphisms and outer automorphisms (`PaperLib.MulAut.OutAut.HasCyclicFlaring`).
* `PaperLib.FreeByCyclic.genSetOf`: canonical generating set `inl '' S ∪ {t Φ}` of
  `FreeByCyclic F Φ`.
* `PaperLib.Group.intProdBasisGenSet`: standard basis generating set on `Multiplicative (ℤ × ℤ)`
  (paired with `PaperLib.MulAut.fibAut` imported from
  `PaperLib.GroupTheory.SemidirectProduct.Atoroidal`).

## Main results

* `PaperLib.FreeGroup.conjMinWordLength_range_of_eq`,
  `PaperLib.Group.exists_conjMinWordLength_le_mul`: cyclic reduction length and generator-change
  bounds for conjugacy-minimal word length.
* `PaperLib.MulAut.HasWordFlaringWith.iterate`, `PaperLib.MulAut.HasCyclicFlaringWith.iterate`,
  `PaperLib.MulAut.HasWordFlaringWith.exists_pow_ge_mul`,
  `PaperLib.MulAut.HasCyclicFlaringWith.exists_pow_ge_mul`,
  `PaperLib.MulAut.HasWordFlaring.iff_of_finite_gen`,
  `PaperLib.MulAut.HasCyclicFlaring.iff_of_finite_gen`: Bestvina--Feighn iterate amplification,
  exponential dichotomy, and finite generating-set invariance.
* `PaperLib.MulAut.HasCyclicFlaringWith.isAtoroidal_of_zero`,
  `PaperLib.MulAut.HasCyclicFlaringWith.not_isConj_pow_of_lt`,
  `PaperLib.MulAut.HasCyclicFlaringWith.finite_periodic_ball`,
  `PaperLib.MulAut.HasCyclicFlaringWith.finite_periodic_conjClasses`: atoroidality and finiteness
  of periodic conjugacy classes.
* `PaperLib.FreeGroup.norm_zpow_map_le`, `PaperLib.FreeGroup.cooperBound_zpow_le`,
  `PaperLib.FreeByCyclic.wordLength_inl_zpow_map_le_freeGroup_norm`,
  `PaperLib.FreeByCyclic.norm_left_le_wordLength_mul_pow`: iterated bounded cancellation and
  corridor distortion estimates.
* `PaperLib.MulAut.hasCyclicFlaringWith_fibAut`, `PaperLib.MulAut.hasCyclicFlaring_fibAut`,
  `PaperLib.FreeGroup.not_hasWordFlaring_nielsenFinTwoEquiv`,
  `PaperLib.FreeGroup.not_hasCyclicFlaring_nielsenFinTwoEquiv`,
  `PaperLib.FreeGroup.not_isAtoroidal_nielsenFinTwoEquiv`: positive and negative sharpness
  witnesses (with `PaperLib.MulAut.isAtoroidal_fibAut` imported from
  `PaperLib.GroupTheory.SemidirectProduct.Atoroidal`).

## References

* D. Cooper, *Automorphisms of free groups have finitely generated fixed point sets*, *J. Algebra*
  **111** (1987), no. 2, 453--456.
* M. Bestvina and M. Feighn, *A combination theorem for negatively curved groups*, *J. Differential
  Geom.* **35** (1992), no. 1, 85--101.
* P. Brinkmann, *Hyperbolic automorphisms of free groups*, *Geom. Funct. Anal.* **10** (2000),
  no. 5, 1071--1089.

## Tags

geometric group theory, flaring, hyperbolic automorphism, atoroidal, bounded cancellation,
free-by-cyclic group
-/

public section

open scoped Pointwise

namespace PaperLib

/-! ### 1. Conjugacy-Minimal Word Length -/

namespace Group

open _root_.Group

variable {G : Type*} [Group G]

/-- Conjugacy-minimal word length of `w : G` with respect to `S : Set G`. -/
noncomputable def conjMinWordLength (S : Set G) (w : G) : ℕ :=
  sInf {n : ℕ | ∃ g : G, wordLength S (g * w * g⁻¹) = n}

/-- Definitional unfolding of `PaperLib.Group.conjMinWordLength`. -/
theorem conjMinWordLength_def (S : Set G) (w : G) :
    conjMinWordLength S w = sInf {n : ℕ | ∃ g : G, wordLength S (g * w * g⁻¹) = n} := by rfl

/-- Conjugacy-minimal word length never exceeds word length. -/
theorem conjMinWordLength_le_wordLength (S : Set G) (w : G) :
    conjMinWordLength S w ≤ wordLength S w := by
  rw [conjMinWordLength_def]; exact Nat.sInf_le ⟨1, by simp⟩

/-- There exists a conjugator `g : G` realizing `PaperLib.Group.conjMinWordLength S w`. -/
theorem exists_conj_wordLength_eq_conjMinWordLength (S : Set G) (w : G) :
    ∃ g : G, wordLength S (g * w * g⁻¹) = conjMinWordLength S w := by
  rw [conjMinWordLength_def]
  exact Nat.sInf_mem (s := {n : ℕ | ∃ g : G, wordLength S (g * w * g⁻¹) = n})
    ⟨wordLength S w, 1, by simp⟩

/-- Conjugating an element leaves `PaperLib.Group.conjMinWordLength` unchanged. -/
@[simp, grind =] theorem conjMinWordLength_conj (S : Set G) (h w : G) :
    conjMinWordLength S (h * w * h⁻¹) = conjMinWordLength S w := by
  rw [conjMinWordLength_def, conjMinWordLength_def]; congr 1; ext n; constructor
  · rintro ⟨g, rfl⟩; exact ⟨g * h, by congr 1; group⟩
  · rintro ⟨g, rfl⟩; exact ⟨g * h⁻¹, by congr 1; group⟩

/-- Conjugate elements have equal conjugacy-minimal word length. -/
theorem conjMinWordLength_eq_of_isConj (S : Set G) {u v : G} (h : IsConj u v) :
    conjMinWordLength S u = conjMinWordLength S v := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h; exact (conjMinWordLength_conj S g u).symm

/-- Conjugacy-minimal word length is invariant under inversion. -/
@[simp, grind =] theorem conjMinWordLength_inv (S : Set G) (w : G) :
    conjMinWordLength S w⁻¹ = conjMinWordLength S w := by
  rw [conjMinWordLength_def, conjMinWordLength_def]; congr 1; ext n; refine exists_congr fun g ↦ ?_
  rw [show g * w⁻¹ * g⁻¹ = (g * w * g⁻¹)⁻¹ by group, wordLength_inv]

/-- The identity element has conjugacy-minimal word length `0`. -/
@[simp, grind =] theorem conjMinWordLength_one (S : Set G) : conjMinWordLength S (1 : G) = 0 :=
  Nat.eq_zero_of_le_zero ((conjMinWordLength_le_wordLength S 1).trans_eq (wordLength_one S))

/-- When `Subgroup.closure S = ⊤`, `PaperLib.Group.conjMinWordLength S w = 0` iff `w = 1`. -/
@[simp, grind =] theorem conjMinWordLength_eq_zero_iff {S : Set G}
    (hS : Subgroup.closure S = ⊤) (w : G) : conjMinWordLength S w = 0 ↔ w = 1 := by
  refine ⟨fun h0 ↦ ?_, fun hw ↦ hw ▸ conjMinWordLength_one S⟩
  obtain ⟨g, hg⟩ := exists_conj_wordLength_eq_conjMinWordLength S w
  have h1 : g * w * g⁻¹ = 1 := (wordLength_eq_zero_iff (hS ▸ Subgroup.mem_top _)).mp (hg.trans h0)
  calc w = g⁻¹ * (g * w * g⁻¹) * g := by group
    _ = g⁻¹ * 1 * g := by rw [h1]
    _ = 1 := by group

/-- Change-of-generators bound for `PaperLib.Group.conjMinWordLength`. -/
theorem exists_conjMinWordLength_le_mul {A B : Set G}
    (hA : Subgroup.closure A = ⊤) (hAFin : A.Finite) (hB : Subgroup.closure B = ⊤) :
    ∃ K : ℕ, 0 < K ∧ ∀ w : G, conjMinWordLength B w ≤ K * conjMinWordLength A w := by
  obtain ⟨K, hK, hbound⟩ := exists_wordLength_le_mul_wordLength hA hAFin hB
  refine ⟨K, hK, fun w ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_conj_wordLength_eq_conjMinWordLength A w
  calc conjMinWordLength B w = conjMinWordLength B (g * w * g⁻¹) :=
      (conjMinWordLength_conj B g w).symm
    _ ≤ wordLength B (g * w * g⁻¹) := conjMinWordLength_le_wordLength B _
    _ ≤ K * wordLength A (g * w * g⁻¹) := hbound (g * w * g⁻¹)
    _ = K * conjMinWordLength A w := by rw [hg]

private lemma wordLength_map_le_of_subset_symmUnit {H : Type*} [Group H] {A : Set G} {B : Set H}
    {f : G →* H} (hf : f '' A ⊆ symmUnit B) {g : G} (hg : g ∈ Subgroup.closure A) :
    wordLength B (f g) ≤ wordLength A g := by
  have hg' : g ∈ Submonoid.closure (symmUnit A) := by
    rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
  obtain ⟨l, hl, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg'
  have hl' : Monoid.IsWordOver (symmUnit B) (l.map f) (f g) := by
    refine ⟨fun y hy ↦ ?_, by rw [← map_list_prod, hl.2]⟩
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases mem_symmUnit_iff.mp (hl.1 x hx) with hA | hinv | rfl
    · exact hf ⟨x, hA, rfl⟩
    · have hfx : (f x)⁻¹ ∈ symmUnit B := by simpa only [map_inv] using hf ⟨x⁻¹, hinv, rfl⟩
      simpa using inv_mem_symmUnit_of_mem hfx
    · simp
  exact (Monoid.setWordLength_le_length hl').trans_eq (by simp [hlen, wordLength_def])

private lemma wordLength_zpow_le_of_mem {A : Set G} {a : G} (ha : a ∈ A) (k : ℤ) :
    wordLength A (a ^ k) ≤ k.natAbs := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : a ^ (n : ℤ) ∈ Subgroup.closure A := Subgroup.zpow_mem _ (Subgroup.subset_closure ha) _
    rw [zpow_add_one, show ((n : ℤ) + 1).natAbs = (n : ℤ).natAbs + 1 by omega]
    exact (wordLength_mul_le_of_mem_closure h1 (Subgroup.subset_closure ha)).trans
      (Nat.add_le_add ih (wordLength_le_one_of_mem ha))
  | pred n ih =>
    have h1 : a ^ (-(n : ℤ)) ∈ Subgroup.closure A :=
      Subgroup.zpow_mem _ (Subgroup.subset_closure ha) _
    rw [show (-(n : ℤ) - 1) = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one,
      show (-(n : ℤ) + -1).natAbs = (-(n : ℤ)).natAbs + 1 by omega]
    have h2 : a⁻¹ ∈ Subgroup.closure A := Subgroup.inv_mem _ (Subgroup.subset_closure ha)
    exact (wordLength_mul_le_of_mem_closure h1 h2).trans
      (Nat.add_le_add ih (by rw [wordLength_inv]; exact wordLength_le_one_of_mem ha))

end Group

namespace FreeGroup

open _root_.FreeGroup

private lemma wordLength_range_of_eq {α : Type*} [DecidableEq α] (w : FreeGroup α) :
    Group.wordLength (Set.range (FreeGroup.of : α → FreeGroup α)) w = w.toWord.length := by
  rw [← FreeGroup.basisGenerators_val, ← Group.Generators.wordLength_eq_groupWordLength,
    FreeGroup.wordLength_basisGenerators, FreeGroup.norm]

private lemma closure_range_of_eq_top {α : Type*} :
    Subgroup.closure (Set.range (FreeGroup.of : α → FreeGroup α)) = ⊤ := by
  rw [← FreeGroup.basisGenerators_val]; exact (FreeGroup.basisGenerators α).closure_eq_top

/-- Conjugacy-minimal word length over `Set.range FreeGroup.of` equals cyclic reduction length. -/
@[simp, grind =] theorem conjMinWordLength_range_of_eq {α : Type*} [DecidableEq α]
    (w : FreeGroup α) :
    Group.conjMinWordLength (Set.range (FreeGroup.of : α → FreeGroup α)) w =
      (reduceCyclically w.toWord).length := by
  let S : Set (FreeGroup α) := Set.range (FreeGroup.of : α → FreeGroup α)
  apply le_antisymm
  · let c := mk (reduceCyclically.conjugator w.toWord)
    have hconj : c⁻¹ * w * (c⁻¹)⁻¹ = mk (reduceCyclically w.toWord) := by
      have hm := mk_conjugator_mul_mk_reduceCyclically w.toWord; rw [mk_toWord] at hm
      calc c⁻¹ * w * (c⁻¹)⁻¹ = c⁻¹ * (c * mk (reduceCyclically w.toWord) * c⁻¹) * c := by
            conv_lhs => rw [← hm, inv_inv]
        _ = mk (reduceCyclically w.toWord) := by group
    have hred : IsReduced (reduceCyclically w.toWord) :=
      (reduceCyclically.isCyclicallyReduced isReduced_toWord).isReduced
    calc Group.conjMinWordLength S w ≤ Group.wordLength S (c⁻¹ * w * (c⁻¹)⁻¹) :=
        Nat.sInf_le ⟨c⁻¹, rfl⟩
      _ = (reduceCyclically w.toWord).length := by
        rw [hconj, wordLength_range_of_eq, toWord_mk, hred.reduce_eq]
  · obtain ⟨g, hg⟩ := Group.exists_conj_wordLength_eq_conjMinWordLength S w
    have hconj : IsConj w (g * w * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
    obtain ⟨r, hr⟩ := isConj_iff_isRotated_reduceCyclically.mp hconj
    have hlen : (reduceCyclically (g * w * g⁻¹).toWord).length ≤ (g * w * g⁻¹).toWord.length := by
      have h := congrArg List.length
        (reduceCyclically.conj_conjugator_reduceCyclically (g * w * g⁻¹).toWord)
      simp only [List.length_append] at h; omega
    calc (reduceCyclically w.toWord).length
        = (reduceCyclically (g * w * g⁻¹).toWord).length := by rw [← hr, List.length_rotate]
      _ ≤ (g * w * g⁻¹).toWord.length := hlen
      _ = Group.conjMinWordLength S w := by rw [← wordLength_range_of_eq, hg]

end FreeGroup

/-! ### 2. Word Flaring, Cyclic Flaring, Iterate Amplification, and Invariance -/

namespace MulAut

open _root_.MulAut

section FlaringDefs

variable {G : Type*} [Group G]

/-- Word flaring with period `k ≥ 1`, expansion factor `lam > 1`, and threshold `M ≥ 0`. -/
def HasWordFlaringWith (S : Set G) (k : ℕ) (lam M : ℝ) (Φ : MulAut G) : Prop :=
  1 ≤ k ∧ 1 < lam ∧ 0 ≤ M ∧ ∀ w : G, M < (Group.wordLength S w : ℝ) →
    lam * (Group.wordLength S w : ℝ) ≤
      max (Group.wordLength S ((Φ ^ k) w) : ℝ) (Group.wordLength S ((Φ ^ (-k : ℤ)) w) : ℝ)

/-- Definitional unfolding of `PaperLib.MulAut.HasWordFlaringWith`. -/
theorem hasWordFlaringWith_def (S : Set G) (k : ℕ) (lam M : ℝ) (Φ : MulAut G) :
    HasWordFlaringWith S k lam M Φ = (1 ≤ k ∧ 1 < lam ∧ 0 ≤ M ∧
      ∀ w : G, M < (Group.wordLength S w : ℝ) → lam * (Group.wordLength S w : ℝ) ≤
        max (Group.wordLength S ((Φ ^ k) w) : ℝ)
          (Group.wordLength S ((Φ ^ (-k : ℤ)) w) : ℝ)) := by rfl

/-- Logical characterization of `PaperLib.MulAut.HasWordFlaringWith`. -/
theorem hasWordFlaringWith_iff (S : Set G) (k : ℕ) (lam M : ℝ) (Φ : MulAut G) :
    HasWordFlaringWith S k lam M Φ ↔ 1 ≤ k ∧ 1 < lam ∧ 0 ≤ M ∧
      ∀ w : G, M < (Group.wordLength S w : ℝ) → lam * (Group.wordLength S w : ℝ) ≤
        max (Group.wordLength S ((Φ ^ k) w) : ℝ)
          (Group.wordLength S ((Φ ^ (-k : ℤ)) w) : ℝ) := by rfl

/-- Existence of word-flaring parameters `(k, lam, M)` for `Φ` relative to `S`. -/
def HasWordFlaring (S : Set G) (Φ : MulAut G) : Prop :=
  ∃ (k : ℕ) (lam M : ℝ), HasWordFlaringWith S k lam M Φ

/-- Definitional unfolding of `PaperLib.MulAut.HasWordFlaring`. -/
theorem hasWordFlaring_def (S : Set G) (Φ : MulAut G) :
    HasWordFlaring S Φ = ∃ (k : ℕ) (lam M : ℝ), HasWordFlaringWith S k lam M Φ := by rfl

/-- Logical characterization of `PaperLib.MulAut.HasWordFlaring`. -/
theorem hasWordFlaring_iff (S : Set G) (Φ : MulAut G) :
    HasWordFlaring S Φ ↔ ∃ (k : ℕ) (lam M : ℝ), HasWordFlaringWith S k lam M Φ := by rfl

/-- Cyclic flaring with period `k ≥ 1`, expansion factor `lam > 1`, and threshold `M ≥ 0`. -/
def HasCyclicFlaringWith (S : Set G) (k : ℕ) (lam M : ℝ) (Φ : MulAut G) : Prop :=
  1 ≤ k ∧ 1 < lam ∧ 0 ≤ M ∧ ∀ w : G, M < (Group.conjMinWordLength S w : ℝ) →
    lam * (Group.conjMinWordLength S w : ℝ) ≤ max (Group.conjMinWordLength S ((Φ ^ k) w) : ℝ)
      (Group.conjMinWordLength S ((Φ ^ (-k : ℤ)) w) : ℝ)

/-- Definitional unfolding of `PaperLib.MulAut.HasCyclicFlaringWith`. -/
theorem hasCyclicFlaringWith_def (S : Set G) (k : ℕ) (lam M : ℝ) (Φ : MulAut G) :
    HasCyclicFlaringWith S k lam M Φ = (1 ≤ k ∧ 1 < lam ∧ 0 ≤ M ∧
      ∀ w : G, M < (Group.conjMinWordLength S w : ℝ) → lam * (Group.conjMinWordLength S w : ℝ) ≤
        max (Group.conjMinWordLength S ((Φ ^ k) w) : ℝ)
          (Group.conjMinWordLength S ((Φ ^ (-k : ℤ)) w) : ℝ)) := by rfl

/-- Logical characterization of `PaperLib.MulAut.HasCyclicFlaringWith`. -/
theorem hasCyclicFlaringWith_iff (S : Set G) (k : ℕ) (lam M : ℝ)
    (Φ : MulAut G) : HasCyclicFlaringWith S k lam M Φ ↔ 1 ≤ k ∧ 1 < lam ∧ 0 ≤ M ∧
      ∀ w : G, M < (Group.conjMinWordLength S w : ℝ) → lam * (Group.conjMinWordLength S w : ℝ) ≤
        max (Group.conjMinWordLength S ((Φ ^ k) w) : ℝ)
          (Group.conjMinWordLength S ((Φ ^ (-k : ℤ)) w) : ℝ) := by rfl

/-- Existence of cyclic-flaring parameters `(k, lam, M)` for `Φ` relative to `S`. -/
def HasCyclicFlaring (S : Set G) (Φ : MulAut G) : Prop :=
  ∃ (k : ℕ) (lam M : ℝ), HasCyclicFlaringWith S k lam M Φ

/-- Definitional unfolding of `PaperLib.MulAut.HasCyclicFlaring`. -/
theorem hasCyclicFlaring_def (S : Set G) (Φ : MulAut G) :
    HasCyclicFlaring S Φ = ∃ (k : ℕ) (lam M : ℝ), HasCyclicFlaringWith S k lam M Φ := by rfl

/-- Logical characterization of `PaperLib.MulAut.HasCyclicFlaring`. -/
theorem hasCyclicFlaring_iff (S : Set G) (Φ : MulAut G) :
    HasCyclicFlaring S Φ ↔ ∃ (k : ℕ) (lam M : ℝ), HasCyclicFlaringWith S k lam M Φ := by rfl

end FlaringDefs

section BestvinaFeighnIterate

private lemma flaring_seq_forward {f : ℤ → ℝ} {lam M : ℝ} (hlam : 1 < lam) (hM : 0 ≤ M)
    (hstep : ∀ i : ℤ, M < f i → lam * f i ≤ max (f (i + 1)) (f (i - 1)))
    (hf0 : M < f 0) (hf1 : lam * f 0 ≤ f 1) :
    ∀ n : ℕ, 1 ≤ n → lam ^ n * f 0 ≤ f n ∧ f ((n : ℤ) - 1) < f n := by
  have hf0_pos : 0 < f 0 := hM.trans_lt hf0
  intro n hn; induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨by simpa using hf1, by simpa using (lt_mul_of_one_lt_left hf0_pos hlam).trans_le hf1⟩
    · obtain ⟨ih_pow, ih_inc⟩ := ih hn_pos
      have hfn_gt : M < f n :=
        hf0.trans_le ((le_mul_of_one_le_left hf0_pos.le (one_le_pow₀ hlam.le)).trans ih_pow)
      have hfn_pos : 0 < f n := hM.trans_lt hfn_gt
      have hright : lam * f n ≤ f ((n : ℤ) + 1) :=
        (le_max_iff.mp (hstep n hfn_gt)).resolve_right
          (ih_inc.trans (lt_mul_of_one_lt_left hfn_pos hlam)).not_ge
      exact ⟨by calc lam ^ (n + 1) * f 0 = lam * (lam ^ n * f 0) := by ring
          _ ≤ lam * f n := mul_le_mul_of_nonneg_left ih_pow (zero_le_one.trans hlam.le)
          _ ≤ f ((n : ℤ) + 1) := hright,
        by simpa using (lt_mul_of_one_lt_left hfn_pos hlam).trans_le hright⟩

private lemma flaring_seq_iterate {f : ℤ → ℝ} {lam M : ℝ} (hlam : 1 < lam) (hM : 0 ≤ M)
    (hstep : ∀ i : ℤ, M < f i → lam * f i ≤ max (f (i + 1)) (f (i - 1)))
    (hf0 : M < f 0) {m : ℕ} (hm : 1 ≤ m) : lam ^ m * f 0 ≤ max (f m) (f (-(m : ℤ))) := by
  rcases le_max_iff.mp (hstep 0 hf0) with hpos | hneg
  · exact (flaring_seq_forward hlam hM hstep hf0 (by simpa using hpos) m hm).1.trans
      (le_max_left _ _)
  · let g : ℤ → ℝ := fun i ↦ f (-i)
    have hgstep : ∀ i : ℤ, M < g i → lam * g i ≤ max (g (i + 1)) (g (i - 1)) := fun i hi ↦ by
      simpa [g, max_comm, sub_eq_add_neg, add_comm] using hstep (-i) hi
    exact (flaring_seq_forward hlam hM hgstep (by simpa [g] using hf0) (by simpa [g] using hneg)
      m hm).1.trans (le_max_right _ _)

private lemma zpow_flaring_step {G : Type*} [Group G] (L : G → ℕ) (Φ : MulAut G)
    (k : ℕ) (lam M : ℝ)
    (hflare : ∀ w : G, M < (L w : ℝ) →
      lam * (L w : ℝ) ≤ max (L ((Φ ^ k) w) : ℝ) (L ((Φ ^ (-k : ℤ)) w) : ℝ))
    {m : ℕ} (hm : 1 ≤ m) (hlam : 1 < lam) (hM : 0 ≤ M) (w : G) (hw : M < (L w : ℝ)) :
    lam ^ m * (L w : ℝ) ≤ max (L ((Φ ^ (m * k)) w) : ℝ) (L ((Φ ^ (-((m * k : ℕ) : ℤ))) w) : ℝ) := by
  let f : ℤ → ℝ := fun i ↦ (L ((Φ ^ (i * (k : ℤ))) w) : ℝ)
  have hstep : ∀ i : ℤ, M < f i → lam * f i ≤ max (f (i + 1)) (f (i - 1)) := fun i hi ↦ by
    have hp1 : (Φ ^ ((i + 1) * (k : ℤ))) w = (Φ ^ k) ((Φ ^ (i * (k : ℤ))) w) := by
      rw [← zpow_natCast, ← MulAut.mul_apply, ← zpow_add]; congr 2; ring
    have hm1 : (Φ ^ ((i - 1) * (k : ℤ))) w = (Φ ^ (-k : ℤ)) ((Φ ^ (i * (k : ℤ))) w) := by
      rw [← MulAut.mul_apply, ← zpow_add]; congr 2; ring
    simpa [f, hp1, hm1] using hflare ((Φ ^ (i * (k : ℤ))) w) hi
  simpa [f, Nat.cast_mul, neg_mul, ← zpow_natCast] using
    flaring_seq_iterate hlam hM hstep (by simpa [f] using hw) hm

private lemma exists_nat_pos_le_pow_of_one_lt {lam : ℝ} (hlam : 1 < lam) (C : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ C ≤ lam ^ m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hlam
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨1, le_rfl, by simpa using hm.le.trans hlam.le⟩
  · exact ⟨m, hm_pos, hm.le⟩

variable {G : Type*} [Group G]

/-- **Bestvina--Feighn Iterate Amplification** for word flaring. -/
theorem HasWordFlaringWith.iterate {S : Set G} {k : ℕ} {lam M : ℝ} {Φ : MulAut G}
    (h : HasWordFlaringWith S k lam M Φ) {m : ℕ} (hm : 1 ≤ m) :
    HasWordFlaringWith S (m * k) (lam ^ m) M Φ := by
  rw [hasWordFlaringWith_iff] at h ⊢
  exact ⟨Nat.mul_pos hm h.1, one_lt_pow₀ h.2.1 (by omega), h.2.2.1, fun w hw ↦
    zpow_flaring_step (Group.wordLength S) Φ k lam M h.2.2.2 hm h.2.1 h.2.2.1 w hw⟩

/-- **Bestvina--Feighn Iterate Amplification** for cyclic flaring. -/
theorem HasCyclicFlaringWith.iterate {S : Set G} {k : ℕ} {lam M : ℝ} {Φ : MulAut G}
    (h : HasCyclicFlaringWith S k lam M Φ) {m : ℕ} (hm : 1 ≤ m) :
    HasCyclicFlaringWith S (m * k) (lam ^ m) M Φ := by
  rw [hasCyclicFlaringWith_iff] at h ⊢
  exact ⟨Nat.mul_pos hm h.1, one_lt_pow₀ h.2.1 (by omega), h.2.2.1, fun w hw ↦
    zpow_flaring_step (Group.conjMinWordLength S) Φ k lam M h.2.2.2 hm h.2.1 h.2.2.1 w hw⟩

/-- **Exponential dichotomy** for word flaring. -/
theorem HasWordFlaringWith.exists_pow_ge_mul {S : Set G} {k : ℕ} {lam M : ℝ} {Φ : MulAut G}
    (h : HasWordFlaringWith S k lam M Φ) (C : ℝ) : ∃ m : ℕ, 1 ≤ m ∧
      ∀ w : G, M < (Group.wordLength S w : ℝ) → C * (Group.wordLength S w : ℝ) ≤
        max (Group.wordLength S ((Φ ^ (m * k)) w) : ℝ)
          (Group.wordLength S ((Φ ^ (-((m * k : ℕ) : ℤ))) w) : ℝ) := by
  rw [hasWordFlaringWith_iff] at h; obtain ⟨m, hm, hC⟩ := exists_nat_pos_le_pow_of_one_lt h.2.1 C
  have hit := ((hasWordFlaringWith_iff S k lam M Φ).mpr h).iterate hm
  rw [hasWordFlaringWith_iff] at hit
  exact ⟨m, hm,
    fun w hw ↦ (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)).trans (hit.2.2.2 w hw)⟩

/-- **Exponential dichotomy** for cyclic flaring. -/
theorem HasCyclicFlaringWith.exists_pow_ge_mul {S : Set G} {k : ℕ} {lam M : ℝ} {Φ : MulAut G}
    (h : HasCyclicFlaringWith S k lam M Φ) (C : ℝ) : ∃ m : ℕ, 1 ≤ m ∧
      ∀ w : G, M < (Group.conjMinWordLength S w : ℝ) → C * (Group.conjMinWordLength S w : ℝ) ≤
        max (Group.conjMinWordLength S ((Φ ^ (m * k)) w) : ℝ)
          (Group.conjMinWordLength S ((Φ ^ (-((m * k : ℕ) : ℤ))) w) : ℝ) := by
  rw [hasCyclicFlaringWith_iff] at h; obtain ⟨m, hm, hC⟩ := exists_nat_pos_le_pow_of_one_lt h.2.1 C
  have hit := ((hasCyclicFlaringWith_iff S k lam M Φ).mpr h).iterate hm
  rw [hasCyclicFlaringWith_iff] at hit
  exact ⟨m, hm,
    fun w hw ↦ (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)).trans (hit.2.2.2 w hw)⟩

end BestvinaFeighnIterate

section GeneratingSetInvariance

variable {G : Type*} [Group G]

private lemma flaring_transport {L₁ L₂ : G → ℕ} {Φ : MulAut G} (k K₁ K₂ m : ℕ) {M : ℝ}
    (hk : 1 ≤ k) (hM : 0 ≤ M) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hm : 1 ≤ m)
    (hb₁ : ∀ w : G, L₁ w ≤ K₁ * L₂ w) (hb₂ : ∀ w : G, L₂ w ≤ K₂ * L₁ w)
    (hamp : ∀ w : G, M < (L₁ w : ℝ) → (2 * (K₁ : ℝ) * (K₂ : ℝ)) * (L₁ w : ℝ) ≤
      max (L₁ ((Φ ^ (m * k)) w) : ℝ) (L₁ ((Φ ^ (-((m * k : ℕ) : ℤ))) w) : ℝ)) :
    1 ≤ m * k ∧ 1 < (2 : ℝ) ∧ 0 ≤ (K₂ : ℝ) * M ∧ ∀ w : G, (K₂ : ℝ) * M < (L₂ w : ℝ) →
      2 * (L₂ w : ℝ) ≤ max (L₂ ((Φ ^ (m * k)) w) : ℝ)
        (L₂ ((Φ ^ (-((m * k : ℕ) : ℤ))) w) : ℝ) := by
  have hK₁_pos : (0 : ℝ) < K₁ := Nat.cast_pos.mpr hK₁
  have hK₂_pos : (0 : ℝ) < K₂ := Nat.cast_pos.mpr hK₂
  refine ⟨Nat.mul_pos hm hk, by norm_num, mul_nonneg hK₂_pos.le hM, fun w hw ↦ ?_⟩
  have h2 : (L₂ w : ℝ) ≤ (K₂ : ℝ) * (L₁ w : ℝ) := by exact_mod_cast hb₂ w
  have hb_pos : (L₁ ((Φ ^ (m * k)) w) : ℝ) ≤ (K₁ : ℝ) * (L₂ ((Φ ^ (m * k)) w) : ℝ) := by
    exact_mod_cast hb₁ _
  have hb_neg : (L₁ ((Φ ^ (-((m * k : ℕ) : ℤ))) w) : ℝ) ≤
      (K₁ : ℝ) * (L₂ ((Φ ^ (-((m * k : ℕ) : ℤ))) w) : ℝ) := by exact_mod_cast hb₁ _
  have hmax := hamp w (by nlinarith)
  have hmax' : max (L₁ ((Φ ^ (m * k)) w) : ℝ) (L₁ ((Φ ^ (-((m * k : ℕ) : ℤ))) w) : ℝ) ≤
      (K₁ : ℝ) * max (L₂ ((Φ ^ (m * k)) w) : ℝ) (L₂ ((Φ ^ (-((m * k : ℕ) : ℤ))) w) : ℝ) :=
    max_le (hb_pos.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK₁_pos.le))
      (hb_neg.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK₁_pos.le))
  nlinarith

/-- Word flaring is independent of the choice of finite generating set of `G`. -/
theorem HasWordFlaring.iff_of_finite_gen {S S' : Set G}
    (hS : Subgroup.closure S = ⊤) (hSfin : S.Finite)
    (hS' : Subgroup.closure S' = ⊤) (hS'fin : S'.Finite) (Φ : MulAut G) :
    HasWordFlaring S Φ ↔ HasWordFlaring S' Φ := by
  have half : ∀ {A B : Set G}, Subgroup.closure A = ⊤ → A.Finite → Subgroup.closure B = ⊤ →
      B.Finite → HasWordFlaring A Φ → HasWordFlaring B Φ := by
    intro A B hA hAfin hB hBfin ⟨k, lam, M, h⟩
    obtain ⟨K₁, hK₁, hb₁⟩ := Group.exists_wordLength_le_mul_wordLength hB hBfin hA
    obtain ⟨K₂, hK₂, hb₂⟩ := Group.exists_wordLength_le_mul_wordLength hA hAfin hB
    obtain ⟨m, hm, hamp⟩ := h.exists_pow_ge_mul (2 * (K₁ : ℝ) * (K₂ : ℝ))
    rw [hasWordFlaringWith_iff] at h
    exact ⟨m * k, 2, (K₂ : ℝ) * M, (hasWordFlaringWith_iff B _ _ _ Φ).mpr
      (flaring_transport k K₁ K₂ m h.1 h.2.2.1 hK₁ hK₂ hm hb₁ hb₂ hamp)⟩
  exact ⟨half hS hSfin hS' hS'fin, half hS' hS'fin hS hSfin⟩

/-- Cyclic flaring is independent of the choice of finite generating set of `G`. -/
theorem HasCyclicFlaring.iff_of_finite_gen {S S' : Set G}
    (hS : Subgroup.closure S = ⊤) (hSfin : S.Finite)
    (hS' : Subgroup.closure S' = ⊤) (hS'fin : S'.Finite) (Φ : MulAut G) :
    HasCyclicFlaring S Φ ↔ HasCyclicFlaring S' Φ := by
  have half : ∀ {A B : Set G}, Subgroup.closure A = ⊤ → A.Finite → Subgroup.closure B = ⊤ →
      B.Finite → HasCyclicFlaring A Φ → HasCyclicFlaring B Φ := by
    intro A B hA hAfin hB hBfin ⟨k, lam, M, h⟩
    obtain ⟨K₁, hK₁, hb₁⟩ := Group.exists_conjMinWordLength_le_mul hB hBfin hA
    obtain ⟨K₂, hK₂, hb₂⟩ := Group.exists_conjMinWordLength_le_mul hA hAfin hB
    obtain ⟨m, hm, hamp⟩ := h.exists_pow_ge_mul (2 * (K₁ : ℝ) * (K₂ : ℝ))
    rw [hasCyclicFlaringWith_iff] at h
    exact ⟨m * k, 2, (K₂ : ℝ) * M, (hasCyclicFlaringWith_iff B _ _ _ Φ).mpr
      (flaring_transport k K₁ K₂ m h.1 h.2.2.1 hK₁ hK₂ hm hb₁ hb₂ hamp)⟩
  exact ⟨half hS hSfin hS' hS'fin, half hS' hS'fin hS hSfin⟩

end GeneratingSetInvariance

/-! ### 3. Outer Automorphism Invariance, Atoroidality, and Periodic Balls -/

section OuterAndAtoroidal

variable {G : Type*} [Group G]

/-- Automorphisms with equal `outAutMk` agree in `OutAut` across all integer powers. -/
theorem outAutMk_zpow_eq_of_eq {Φ₁ Φ₂ : MulAut G} (h : outAutMk G Φ₁ = outAutMk G Φ₂)
    (k : ℤ) : outAutMk G (Φ₁ ^ k) = outAutMk G (Φ₂ ^ k) := by rw [map_zpow, h, ← map_zpow]

/-- Automorphisms with equal outer class simultaneously satisfy `HasCyclicFlaringWith`. -/
theorem HasCyclicFlaringWith.iff_of_outAutMk_eq {S : Set G} {k : ℕ} {lam M : ℝ}
    {Φ₁ Φ₂ : MulAut G} (h : outAutMk G Φ₁ = outAutMk G Φ₂) :
    HasCyclicFlaringWith S k lam M Φ₁ ↔ HasCyclicFlaringWith S k lam M Φ₂ := by
  have hconj : ∀ (m : ℤ) (w : G),
      Group.conjMinWordLength S ((Φ₁ ^ m) w) = Group.conjMinWordLength S ((Φ₂ ^ m) w) := by
    intro m w; obtain ⟨u, hu⟩ := outAutMk_eq_iff.mp (outAutMk_zpow_eq_of_eq h m)
    rw [hu w, Group.conjMinWordLength_conj]
  simp only [hasCyclicFlaringWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun w ↦ imp_congr_right fun _ ↦ ?_
  rw [← zpow_natCast Φ₁ k, ← zpow_natCast Φ₂ k, hconj k w, hconj (-k : ℤ) w]

/-- Left multiplication by an inner automorphism preserves `HasCyclicFlaringWith`. -/
theorem HasCyclicFlaringWith.conj_mul_iff (S : Set G) (k : ℕ) (lam M : ℝ) (u : G)
    (Φ : MulAut G) :
    HasCyclicFlaringWith S k lam M (MulAut.conj u * Φ) ↔ HasCyclicFlaringWith S k lam M Φ :=
  HasCyclicFlaringWith.iff_of_outAutMk_eq (by rw [map_mul, outAutMk_conj, one_mul])

/-- Automorphisms with equal outer class simultaneously satisfy `HasCyclicFlaring`. -/
theorem HasCyclicFlaring.iff_of_outAutMk_eq {S : Set G} {Φ₁ Φ₂ : MulAut G}
    (h : outAutMk G Φ₁ = outAutMk G Φ₂) : HasCyclicFlaring S Φ₁ ↔ HasCyclicFlaring S Φ₂ := by
  simp only [hasCyclicFlaring_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    HasCyclicFlaringWith.iff_of_outAutMk_eq h

private lemma isConj_zpow_mul_of_isConj {Φ : MulAut G} {n : ℤ} {w : G}
    (h : IsConj ((Φ ^ n) w) w) (z : ℤ) : IsConj ((Φ ^ (z * n)) w) w := by
  induction z using Int.induction_on with
  | zero => simpa using IsConj.refl w
  | succ z ih =>
    have hstep : (Φ ^ (((z : ℤ) + 1) * n)) w = (Φ ^ ((z : ℤ) * n)) ((Φ ^ n) w) := by
      rw [← MulAut.mul_apply, ← zpow_add]; congr 2; ring
    exact hstep ▸ ((Φ ^ ((z : ℤ) * n)).toMonoidHom.map_isConj h).trans ih
  | pred z ih =>
    have hinv : IsConj ((Φ ^ (-n)) w) w := by
      simpa [← MulAut.mul_apply, ← zpow_add] using (Φ ^ (-n)).toMonoidHom.map_isConj h.symm
    have hstep : (Φ ^ ((-(z : ℤ) - 1) * n)) w = (Φ ^ (-(z : ℤ) * n)) ((Φ ^ (-n)) w) := by
      rw [← MulAut.mul_apply, ← zpow_add]; congr 2; ring
    exact hstep ▸ ((Φ ^ (-(z : ℤ) * n)).toMonoidHom.map_isConj hinv).trans ih

/-- Non-periodicity above the cyclic-flaring threshold `M`. -/
theorem HasCyclicFlaringWith.not_isConj_pow_of_lt {S : Set G} {k : ℕ} {lam M : ℝ} {Φ : MulAut G}
    (h : HasCyclicFlaringWith S k lam M Φ) {w : G}
    (hw : M < (Group.conjMinWordLength S w : ℝ)) {n : ℕ} (hn : 0 < n) (g : G) :
    (Φ ^ n) w ≠ g * w * g⁻¹ := by
  intro heq
  have hconj : IsConj ((Φ ^ (n : ℤ)) w) w := by
    rw [zpow_natCast]; exact (isConj_iff.mpr ⟨g, heq.symm⟩).symm
  have hpos : Group.conjMinWordLength S ((Φ ^ (n * k)) w) = Group.conjMinWordLength S w := by
    apply Group.conjMinWordLength_eq_of_isConj
    rw [← zpow_natCast, Nat.cast_mul, mul_comm (n : ℤ) (k : ℤ)]
    exact isConj_zpow_mul_of_isConj hconj (k : ℤ)
  have hneg : Group.conjMinWordLength S ((Φ ^ (-((n * k : ℕ) : ℤ))) w) =
      Group.conjMinWordLength S w := by
    apply Group.conjMinWordLength_eq_of_isConj
    rw [Nat.cast_mul, show -((n : ℤ) * (k : ℤ)) = (-(k : ℤ)) * (n : ℤ) by ring]
    exact isConj_zpow_mul_of_isConj hconj (-(k : ℤ))
  have hit := h.iterate hn; rw [hasCyclicFlaringWith_iff] at h hit
  have hbound := hit.2.2.2 w hw; rw [hpos, hneg, max_self] at hbound
  exact (lt_mul_of_one_lt_left (h.2.2.1.trans_lt hw) (one_lt_pow₀ h.2.1 hn.ne')).not_ge hbound

/-- **Threshold-zero cyclic flaring implies atoroidality**. -/
theorem HasCyclicFlaringWith.isAtoroidal_of_zero {S : Set G}
    (hS : Subgroup.closure S = ⊤) {k : ℕ} {lam : ℝ} {Φ : MulAut G}
    (h : HasCyclicFlaringWith S k lam 0 Φ) : IsAtoroidal Φ :=
  (isAtoroidal_iff Φ).mpr fun _ hn g w hw ↦
    h.not_isConj_pow_of_lt
      (by exact_mod_cast Nat.pos_of_ne_zero (mt (Group.conjMinWordLength_eq_zero_iff hS w).mp hw))
      hn g

/-- Every element periodic up to conjugacy under `Φ` has conjugacy-minimal word length `≤ ⌊M⌋₊`. -/
theorem HasCyclicFlaringWith.conjMinWordLength_le_of_periodic {S : Set G} {k : ℕ} {lam M : ℝ}
    {Φ : MulAut G} (h : HasCyclicFlaringWith S k lam M Φ) {w : G}
    (hw : ∃ n : ℕ, 0 < n ∧ ∃ g : G, (Φ ^ n) w = g * w * g⁻¹) :
    Group.conjMinWordLength S w ≤ ⌊M⌋₊ := by
  refine (Nat.le_floor_iff ((hasCyclicFlaringWith_iff S k lam M Φ).mp h).2.2.1).mpr ?_
  by_contra! hlt; obtain ⟨n, hn, g, hg⟩ := hw; exact h.not_isConj_pow_of_lt hlt hn g hg

/-- Every periodic conjugacy class has a representative in `Group.wordBall hSfin.toFinset ⌊M⌋₊`. -/
theorem HasCyclicFlaringWith.exists_mem_wordBall_isConj_of_periodic [DecidableEq G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hSfin : S.Finite) {k : ℕ} {lam M : ℝ} {Φ : MulAut G}
    (h : HasCyclicFlaringWith S k lam M Φ) {w : G}
    (hw : ∃ n : ℕ, 0 < n ∧ ∃ g : G, (Φ ^ n) w = g * w * g⁻¹) :
    ∃ u ∈ Group.wordBall hSfin.toFinset ⌊M⌋₊, IsConj w u := by
  obtain ⟨g, hg⟩ := Group.exists_conj_wordLength_eq_conjMinWordLength S w
  refine ⟨g * w * g⁻¹, Group.mem_wordBall_iff.mpr ⟨?_, ?_⟩, isConj_iff.mpr ⟨g, rfl⟩⟩
  · rw [Set.Finite.coe_toFinset, hS]; trivial
  · rw [Set.Finite.coe_toFinset, hg]; exact h.conjMinWordLength_le_of_periodic hw

/-- Finiteness of periodic minimal-length representatives under `HasCyclicFlaringWith`. -/
theorem HasCyclicFlaringWith.finite_periodic_ball {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hSfin : S.Finite) {k : ℕ} {lam M : ℝ} {Φ : MulAut G}
    (h : HasCyclicFlaringWith S k lam M Φ) :
    {w : G | (∃ n : ℕ, 0 < n ∧ ∃ g : G, (Φ ^ n) w = g * w * g⁻¹) ∧
      Group.wordLength S w = Group.conjMinWordLength S w}.Finite :=
  (Group.finite_setOf_wordLength_le hS hSfin ⌊M⌋₊).subset fun _ ⟨hw, hmin⟩ ↦
    hmin.trans_le (h.conjMinWordLength_le_of_periodic hw)

/-- Finiteness of periodic conjugacy classes under `HasCyclicFlaringWith`. -/
theorem HasCyclicFlaringWith.finite_periodic_conjClasses {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hSfin : S.Finite) {k : ℕ} {lam M : ℝ} {Φ : MulAut G}
    (h : HasCyclicFlaringWith S k lam M Φ) :
    {c : ConjClasses G | ∃ w ∈ c.carrier,
      ∃ n : ℕ, 0 < n ∧ ∃ g : G, (Φ ^ n) w = g * w * g⁻¹}.Finite := by
  classical
  refine ((Group.wordBall hSfin.toFinset ⌊M⌋₊).image ConjClasses.mk).finite_toSet.subset ?_
  rintro c ⟨w, hwc, hw⟩
  obtain ⟨u, hu, hwu⟩ := h.exists_mem_wordBall_isConj_of_periodic hS hSfin hw
  rw [Finset.mem_coe, Finset.mem_image, ConjClasses.mem_carrier_iff_mk_eq] at *
  exact ⟨u, hu, hwc ▸ ConjClasses.mk_eq_mk_iff_isConj.mpr hwu.symm⟩

end OuterAndAtoroidal

namespace OutAut

variable {G : Type*} [Group G]

/-- An outer automorphism `φ` has cyclic flaring relative to `S` if its representatives do. -/
def HasCyclicFlaring (S : Set G) (φ : MulAut.OutAut G) : Prop :=
  Quotient.liftOn φ (MulAut.HasCyclicFlaring S) fun _ _ h ↦
    propext (MulAut.HasCyclicFlaring.iff_of_outAutMk_eq (Quotient.sound h))

/-- Definitional unfolding of `MulAut.OutAut.HasCyclicFlaring`. -/
theorem hasCyclicFlaring_def (S : Set G) (φ : MulAut.OutAut G) :
    HasCyclicFlaring S φ = Quotient.liftOn φ (MulAut.HasCyclicFlaring S)
      (fun _ _ h ↦ propext (MulAut.HasCyclicFlaring.iff_of_outAutMk_eq (Quotient.sound h))) := by
  rfl

/-- Characterization of `MulAut.OutAut.HasCyclicFlaring` on `QuotientGroup.mk Φ`. -/
@[simp, grind =] theorem hasCyclicFlaring_mk (S : Set G) (Φ : MulAut G) :
    HasCyclicFlaring S (QuotientGroup.mk Φ : MulAut.OutAut G) ↔ MulAut.HasCyclicFlaring S Φ := by
  rfl

/-- Characterization of `MulAut.OutAut.HasCyclicFlaring` on `MulAut.outAutMk G Φ`. -/
@[grind =] theorem hasCyclicFlaring_outAutMk (S : Set G) (Φ : MulAut G) :
    HasCyclicFlaring S (MulAut.outAutMk G Φ) ↔ MulAut.HasCyclicFlaring S Φ := by rfl

/-- Cyclic flaring of an outer automorphism is independent of finite generating sets. -/
theorem HasCyclicFlaring.iff_of_finite_gen {S S' : Set G}
    (hS : Subgroup.closure S = ⊤) (hSfin : S.Finite)
    (hS' : Subgroup.closure S' = ⊤) (hS'fin : S'.Finite) (φ : MulAut.OutAut G) :
    HasCyclicFlaring S φ ↔ HasCyclicFlaring S' φ := by
  rcases MulAut.outAutMk_surjective G φ with ⟨Φ, rfl⟩
  simp only [hasCyclicFlaring_outAutMk]
  exact MulAut.HasCyclicFlaring.iff_of_finite_gen hS hSfin hS' hS'fin Φ

end OutAut

end MulAut

/-! ### 4. Bounded Cancellation and `FreeByCyclic` Corridor Contraction -/

namespace FreeGroup

open _root_.FreeGroup

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- Iterated upper Lipschitz norm bound for positive powers of `Φ : MulAut (FreeGroup A)`. -/
theorem norm_pow_map_le (Φ : MulAut (FreeGroup A)) (n : ℕ) (w : FreeGroup A) :
    norm ((Φ ^ n) w) ≤ morphMaxNorm Φ.toMonoidHom ^ n * norm w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, pow_succ', mul_assoc]
    exact (norm_map_le_mul Φ.toMonoidHom _).trans (Nat.mul_le_mul_left _ ih)

/-- Bilateral iterated upper Lipschitz norm bound for all integer powers `k : ℤ`. -/
theorem norm_zpow_map_le (Φ : MulAut (FreeGroup A)) (k : ℤ) (w : FreeGroup A) :
    norm ((Φ ^ k) w) ≤
      (max (morphMaxNorm Φ.toMonoidHom) (morphMaxNorm Φ.symm.toMonoidHom)) ^ k.natAbs *
        norm w := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [Int.natAbs_natCast, zpow_natCast]
    exact (norm_pow_map_le Φ n w).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_left _ _) _))
  · rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    exact (norm_pow_map_le Φ⁻¹ n w).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_right _ _) _))

/-- Exponential upper bound on Cooper's bounded cancellation constant `cooperBound (Φ ^ k)`. -/
theorem cooperBound_zpow_le (Φ : MulAut (FreeGroup A)) (k : ℤ) :
    cooperBound (Φ ^ k) ≤ 2 *
      (max (morphMaxNorm Φ.toMonoidHom) (morphMaxNorm Φ.symm.toMonoidHom)) ^ (3 * k.natAbs) := by
  let L := max (morphMaxNorm Φ.toMonoidHom) (morphMaxNorm Φ.symm.toMonoidHom)
  have hL : ∀ m : ℤ, morphMaxNorm (Φ ^ m).toMonoidHom ≤ L ^ m.natAbs := fun m ↦
    Finset.sup'_le _ _ fun a _ ↦ by
      have h := norm_zpow_map_le Φ m (of a); rwa [norm_of, mul_one] at h
  have h2 : morphMaxNorm (Φ ^ k).symm.toMonoidHom ≤ L ^ k.natAbs := by
    have hs : (Φ ^ k).symm.toMonoidHom = (Φ ^ (-k)).toMonoidHom := by
      change ((Φ ^ k)⁻¹).toMonoidHom = _; rw [zpow_neg]
    rw [hs, ← Int.natAbs_neg k]; exact hL (-k)
  rw [cooperBound_def]
  calc 2 * morphMaxNorm (Φ ^ k).toMonoidHom ^ 2 * morphMaxNorm (Φ ^ k).symm.toMonoidHom
      ≤ 2 * (L ^ k.natAbs) ^ 2 * (L ^ k.natAbs) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hL k) 2)) h2
    _ = 2 * (L ^ (k.natAbs * 2) * L ^ k.natAbs) := by rw [← pow_mul, mul_assoc]
    _ = 2 * L ^ (3 * k.natAbs) := by rw [← pow_add]; ring_nf

end FreeGroup

namespace FreeByCyclic

open _root_.FreeByCyclic

section CorridorBounds

variable {F : Type*} [Group F]

/-- Canonical generating set `SemidirectProduct.inl '' S ∪ {t Φ}` of `FreeByCyclic F Φ`. -/
def genSetOf (S : Set F) (Φ : MulAut F) : Set (FreeByCyclic F Φ) :=
  (SemidirectProduct.inl '' S) ∪ {t Φ}

/-- Definitional unfolding of `PaperLib.FreeByCyclic.genSetOf`. -/
theorem genSetOf_def (S : Set F) (Φ : MulAut F) :
    genSetOf S Φ = (SemidirectProduct.inl '' S) ∪ {t Φ} := by rfl

/-- Membership characterization for `PaperLib.FreeByCyclic.genSetOf`. -/
theorem mem_genSetOf_iff {S : Set F} {Φ : MulAut F} {x : FreeByCyclic F Φ} :
    x ∈ genSetOf S Φ ↔ (∃ s ∈ S, SemidirectProduct.inl s = x) ∨ x = t Φ := by rfl

/-- If `S` generates `F`, then `FreeByCyclic.genSetOf S Φ` generates `FreeByCyclic F Φ`. -/
theorem closure_genSetOf_eq_top {S : Set F} (hS : Subgroup.closure S = ⊤) (Φ : MulAut F) :
    Subgroup.closure (genSetOf S Φ) = ⊤ := by
  have hinl : ∀ f : F, f ∈ Subgroup.closure S →
      (SemidirectProduct.inl f : FreeByCyclic F Φ) ∈ Subgroup.closure (genSetOf S Φ) :=
        fun f hf ↦ by
    induction hf using Subgroup.closure_induction with
    | mem s hs => exact Subgroup.subset_closure (Or.inl ⟨s, hs, rfl⟩)
    | one => simp
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
    | inv _ _ ih => simpa only [← map_inv] using Subgroup.inv_mem _ ih
  refine eq_top_iff.mpr fun x _ ↦ ?_; rw [← eq_inl_mul_t_zpow Φ x]
  exact Subgroup.mul_mem _ (hinl x.left (hS ▸ Subgroup.mem_top _))
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr rfl)) _)

/-- Finiteness of `FreeByCyclic.genSetOf S Φ` when `S` is finite. -/
theorem finite_genSetOf {S : Set F} (hSfin : S.Finite) (Φ : MulAut F) : (genSetOf S Φ).Finite :=
  (hSfin.image SemidirectProduct.inl).union (Set.finite_singleton _)

/-- Left conjugation of `SemidirectProduct.inl w` by `(t Φ) ^ k` applies `Φ ^ (-k)`. -/
@[simp, grind =] theorem conj_t_zpow_inl (Φ : MulAut F) (k : ℤ) (w : F) :
    (t Φ) ^ k * SemidirectProduct.inl w * ((t Φ) ^ k)⁻¹ =
      (SemidirectProduct.inl ((Φ ^ (-k)) w) : FreeByCyclic F Φ) := by
  simpa [zpow_neg, inv_inv] using t_zpow_inv_mul_inl_mul_t_zpow Φ (-k) w

/-- Right conjugation of `SemidirectProduct.inl w` by `(t Φ) ^ k` applies `Φ ^ k`. -/
@[simp, grind =] theorem inv_t_zpow_mul_inl_mul_t_zpow (Φ : MulAut F) (k : ℤ) (w : F) :
    ((t Φ) ^ k)⁻¹ * SemidirectProduct.inl w * (t Φ) ^ k =
      (SemidirectProduct.inl ((Φ ^ k) w) : FreeByCyclic F Φ) := by
  simpa [zpow_neg] using t_zpow_inv_mul_inl_mul_t_zpow Φ k w

/-- Word length in `FreeByCyclic F Φ` of `SemidirectProduct.inl w` is at most `wordLength S w`. -/
theorem wordLength_inl_le {S : Set F} (Φ : MulAut F) {w : F} (hw : w ∈ Subgroup.closure S) :
    Group.wordLength (genSetOf S Φ) (SemidirectProduct.inl w) ≤ Group.wordLength S w :=
  Group.wordLength_map_le_of_subset_symmUnit
    (fun _ ⟨s, hs, h⟩ ↦ h ▸ Group.subset_symmUnit _ (mem_genSetOf_iff.mpr (Or.inl ⟨s, hs, rfl⟩)))
    hw

private lemma toAdd_natAbs_le_of_mem_symmUnit_int {n : ℕ} {z : Multiplicative ℤ}
    (hz : z ∈ Group.symmUnit ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) ^ n) :
    (Multiplicative.toAdd z).natAbs ≤ n := by
  induction n generalizing z with
  | zero => rw [pow_zero, Set.mem_one] at hz; subst hz; simp
  | succ n ih =>
    rw [pow_succ] at hz; rcases hz with ⟨y, hy, g, hg, rfl⟩; have ih' := ih hy
    rcases Group.mem_symmUnit_iff.mp hg with h1 | h1 | rfl
    · rw [Set.mem_singleton_iff] at h1; subst h1; simp only [toAdd_mul, toAdd_ofAdd]; omega
    · rw [Set.mem_singleton_iff] at h1
      have hg' : g = Multiplicative.ofAdd (-1 : ℤ) := by rw [← inv_inv g, h1]; rfl
      subst hg'; simp only [toAdd_mul, toAdd_ofAdd]; omega
    · simp only [mul_one]; exact ih'.trans (Nat.le_succ n)

/-- Vertical `ℤ`-exponent bound `|(toAdd x.right)| ≤ |x|_{S ∪ {t}}`. -/
theorem toAdd_right_natAbs_le_wordLength {S : Set F} {Φ : MulAut F} {x : FreeByCyclic F Φ}
    (hx : x ∈ Subgroup.closure (genSetOf S Φ)) :
    (Multiplicative.toAdd x.right).natAbs ≤ Group.wordLength (genSetOf S Φ) x := by
  have hsub : (SemidirectProduct.rightHom : FreeByCyclic F Φ →* Multiplicative ℤ) ''
      genSetOf S Φ ⊆ Group.symmUnit {Multiplicative.ofAdd (1 : ℤ)} := by
    rintro _ ⟨y, hy, rfl⟩; rcases mem_genSetOf_iff.mp hy with ⟨_, _, rfl⟩ | rfl <;> simp
  have hle := Group.wordLength_map_le_of_subset_symmUnit hsub hx
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈
      Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) :=
    Subgroup.subset_closure rfl
  have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x.right =
      SemidirectProduct.rightHom x := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]; rfl
  have hmem : SemidirectProduct.rightHom x ∈
      Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) := by
    rw [← hpow]; exact Subgroup.zpow_mem _ h1 _
  exact (toAdd_natAbs_le_of_mem_symmUnit_int
    (Group.mem_symmUnit_pow_wordLength_of_mem_closure hmem)).trans hle

/-- Exact word length of powers of `FreeByCyclic.t Φ`. -/
@[simp, grind =] theorem wordLength_t_zpow_eq (S : Set F) (Φ : MulAut F) (k : ℤ) :
    Group.wordLength (genSetOf S Φ) ((t Φ) ^ k) = k.natAbs := by
  apply le_antisymm (Group.wordLength_zpow_le_of_mem (mem_genSetOf_iff.mpr (Or.inr rfl)) k)
  have hcl : (t Φ) ^ k ∈ Subgroup.closure (genSetOf S Φ) :=
    Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_genSetOf_iff.mpr (Or.inr rfl))) k
  simpa [t_zpow] using toAdd_right_natAbs_le_wordLength hcl

/-- Corridor shortcut upper bound: `|inl ((Φ ^ k) w)|_{S ∪ {t}} ≤ |inl w|_{S ∪ {t}} + 2 |k|`. -/
theorem wordLength_inl_zpow_map_le {S : Set F} (hS : Subgroup.closure S = ⊤) (Φ : MulAut F)
    (k : ℤ) (w : F) :
    Group.wordLength (genSetOf S Φ) (SemidirectProduct.inl ((Φ ^ k) w)) ≤
      Group.wordLength (genSetOf S Φ) (SemidirectProduct.inl w) + 2 * k.natAbs := by
  have htop := closure_genSetOf_eq_top hS Φ
  rw [← inv_t_zpow_mul_inl_mul_t_zpow]
  calc Group.wordLength (genSetOf S Φ) (((t Φ) ^ k)⁻¹ * SemidirectProduct.inl w * (t Φ) ^ k)
      ≤ Group.wordLength (genSetOf S Φ) (((t Φ) ^ k)⁻¹ * SemidirectProduct.inl w) +
          Group.wordLength (genSetOf S Φ) ((t Φ) ^ k) := Group.wordLength_mul_le htop _ _
    _ ≤ Group.wordLength (genSetOf S Φ) ((t Φ) ^ k)⁻¹ +
          Group.wordLength (genSetOf S Φ) (SemidirectProduct.inl w) +
          Group.wordLength (genSetOf S Φ) ((t Φ) ^ k) :=
        Nat.add_le_add_right (Group.wordLength_mul_le htop _ _) _
    _ = Group.wordLength (genSetOf S Φ) (SemidirectProduct.inl w) + 2 * k.natAbs := by
        rw [Group.wordLength_inv, wordLength_t_zpow_eq]; omega

end CorridorBounds

section FreeGroupCorridorDistortion

/-- Embedding word-length bound into `FreeByCyclic (FreeGroup A) Φ` via `FreeGroup.norm`. -/
theorem wordLength_inl_le_freeGroup_norm {A : Type*} [DecidableEq A]
    (Φ : MulAut (FreeGroup A)) (w : FreeGroup A) :
    Group.wordLength (genSetOf (Set.range (FreeGroup.of : A → FreeGroup A)) Φ)
      (SemidirectProduct.inl w) ≤ FreeGroup.norm w := by
  have hle := wordLength_inl_le Φ (FreeGroup.closure_range_of_eq_top ▸ Subgroup.mem_top w)
  rwa [← FreeGroup.basisGenerators_val, ← Group.Generators.wordLength_eq_groupWordLength,
    FreeGroup.wordLength_basisGenerators] at hle

/-- Corridor contraction upper bound for `FreeByCyclic (FreeGroup A) Φ`. -/
theorem wordLength_inl_zpow_map_le_freeGroup_norm {A : Type*} [DecidableEq A]
    (Φ : MulAut (FreeGroup A)) (k : ℤ) (w : FreeGroup A) :
    Group.wordLength (genSetOf (Set.range (FreeGroup.of : A → FreeGroup A)) Φ)
      (SemidirectProduct.inl ((Φ ^ k) w)) ≤ FreeGroup.norm w + 2 * k.natAbs :=
  (wordLength_inl_zpow_map_le FreeGroup.closure_range_of_eq_top Φ k w).trans
    (Nat.add_le_add_right (wordLength_inl_le_freeGroup_norm Φ w) _)

/-- Exponential distortion bound in `FreeByCyclic (FreeGroup A) Φ`:
`FreeGroup.norm x.left ≤ |x|_{FBC} * L ^ |x|_{FBC}`. -/
theorem norm_left_le_wordLength_mul_pow {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (Φ : MulAut (FreeGroup A)) (x : FreeByCyclic (FreeGroup A) Φ) :
    FreeGroup.norm x.left ≤
      Group.wordLength (genSetOf (Set.range (FreeGroup.of : A → FreeGroup A)) Φ) x *
        (max (FreeGroup.morphMaxNorm Φ.toMonoidHom)
          (FreeGroup.morphMaxNorm Φ.symm.toMonoidHom)) ^
          Group.wordLength (genSetOf (Set.range (FreeGroup.of : A → FreeGroup A)) Φ) x := by
  let S := Set.range (FreeGroup.of : A → FreeGroup A)
  let L := max (FreeGroup.morphMaxNorm Φ.toMonoidHom) (FreeGroup.morphMaxNorm Φ.symm.toMonoidHom)
  have hL1 : 1 ≤ L :=
    (FreeGroup.one_le_morphMaxNorm_of_injective Φ.toMonoidHom Φ.injective).trans (le_max_left _ _)
  have hball : ∀ (m : ℕ) (z : FreeByCyclic (FreeGroup A) Φ),
      z ∈ Group.symmUnit (genSetOf S Φ) ^ m →
      (Multiplicative.toAdd z.right).natAbs ≤ m ∧ FreeGroup.norm z.left ≤ m * L ^ m := by
    intro m; induction m with
    | zero => intro z hz; rw [pow_zero, Set.mem_one] at hz; subst hz; simp
    | succ m ih =>
      intro z hz; rw [pow_succ] at hz; rcases hz with ⟨y, hy, g, hg, rfl⟩
      obtain ⟨ih_r, ih_l⟩ := ih y hy
      have hg_spec : (Multiplicative.toAdd g.right).natAbs ≤ 1 ∧ FreeGroup.norm g.left ≤ 1 := by
        rcases Group.mem_symmUnit_iff.mp hg with h1 | h1 | rfl
        · rcases mem_genSetOf_iff.mp h1 with ⟨_, ⟨a, rfl⟩, rfl⟩ | rfl <;> simp
        · rcases mem_genSetOf_iff.mp h1 with ⟨_, ⟨a, rfl⟩, hg_eq⟩ | hg_eq
          · have hg' : g = SemidirectProduct.inl (FreeGroup.of a)⁻¹ := by
              rw [← inv_inv g, ← hg_eq]; simp only [map_inv]
            simp [hg']
          · have hg' : g = (t Φ)⁻¹ := by rw [← inv_inv g, hg_eq]
            simp [hg']
        · simp
      refine ⟨by simp only [SemidirectProduct.mul_right, toAdd_mul]; omega, ?_⟩
      simp only [SemidirectProduct.mul_left, zpowersHom_apply, inv_zpow]; rw [← zpow_neg]
      have hact : FreeGroup.norm ((Φ ^ (-Multiplicative.toAdd y.right)) g.left) ≤ L ^ m := by
        have h1 := FreeGroup.norm_zpow_map_le Φ (-Multiplicative.toAdd y.right) g.left
        rw [Int.natAbs_neg] at h1
        exact h1.trans ((Nat.mul_le_mul (Nat.pow_le_pow_right hL1 ih_r) hg_spec.2).trans_eq
          (mul_one _))
      calc FreeGroup.norm (y.left * (Φ ^ (-Multiplicative.toAdd y.right)) g.left)
          ≤ FreeGroup.norm y.left +
              FreeGroup.norm ((Φ ^ (-Multiplicative.toAdd y.right)) g.left) :=
            FreeGroup.norm_mul_le _ _
        _ ≤ m * L ^ m + L ^ m := Nat.add_le_add ih_l hact
        _ = (m + 1) * L ^ m := by ring
        _ ≤ (m + 1) * L ^ (m + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (Nat.le_succ m))
  exact (hball _ x (Group.mem_symmUnit_pow_wordLength
    (closure_genSetOf_eq_top FreeGroup.closure_range_of_eq_top Φ) x)).2

end FreeGroupCorridorDistortion

end FreeByCyclic

/-! ### 5. Non-Degenerate Positive and Negative Sharpness Witnesses -/

namespace Group

open _root_.Group

/-- Standard basis generating set `{(1, 0), (0, 1)}` of `Multiplicative (ℤ × ℤ)`. -/
def intProdBasisGenSet : Set (Multiplicative (ℤ × ℤ)) :=
  {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)}

/-- Definitional unfolding of `PaperLib.Group.intProdBasisGenSet`. -/
theorem intProdBasisGenSet_def :
    intProdBasisGenSet = {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)} := by rfl

/-- Membership criterion for `PaperLib.Group.intProdBasisGenSet`. -/
@[simp, grind =] theorem mem_intProdBasisGenSet {x : Multiplicative (ℤ × ℤ)} :
    x ∈ intProdBasisGenSet ↔
      x = Multiplicative.ofAdd (1, 0) ∨ x = Multiplicative.ofAdd (0, 1) := by rfl

/-- Finiteness of `PaperLib.Group.intProdBasisGenSet`. -/
theorem intProdBasisGenSet_finite : intProdBasisGenSet.Finite :=
  (Set.finite_singleton _).insert _

/-- `PaperLib.Group.intProdBasisGenSet` generates `Multiplicative (ℤ × ℤ)`. -/
theorem closure_intProdBasisGenSet_eq_top : Subgroup.closure intProdBasisGenSet = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rcases Multiplicative.ofAdd.surjective x with ⟨⟨a, b⟩, rfl⟩
  have hxy : Multiplicative.ofAdd (a, b) =
      (Multiplicative.ofAdd (1, 0)) ^ a * (Multiplicative.ofAdd (0, 1)) ^ b := by
    apply Multiplicative.toAdd.injective; simp [← ofAdd_zsmul]
  rw [hxy]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) a)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) b)

private lemma natAbs_add_le_of_mem_symmUnit_pow {n : ℕ} {x : Multiplicative (ℤ × ℤ)}
    (hx : x ∈ symmUnit intProdBasisGenSet ^ n) :
    (Multiplicative.toAdd x).1.natAbs + (Multiplicative.toAdd x).2.natAbs ≤ n := by
  induction n generalizing x with
  | zero => rw [pow_zero, Set.mem_one] at hx; subst hx; simp
  | succ n ih =>
    rw [pow_succ] at hx; rcases hx with ⟨y, hy, g, hg, rfl⟩; have ihy := ih hy
    have hgn : (Multiplicative.toAdd g).1.natAbs + (Multiplicative.toAdd g).2.natAbs ≤ 1 := by
      rcases mem_symmUnit_iff.mp hg with h1 | h1 | rfl
      · rcases mem_intProdBasisGenSet.mp h1 with rfl | rfl <;> simp
      · rcases mem_intProdBasisGenSet.mp h1 with h2 | h2
        · have hg' : g = Multiplicative.ofAdd (-1, 0) := by rw [← inv_inv g, h2]; rfl
          subst hg'; simp
        · have hg' : g = Multiplicative.ofAdd (0, -1) := by rw [← inv_inv g, h2]; rfl
          subst hg'; simp
      · simp
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]; omega

/-- Exact word length in `Multiplicative (ℤ × ℤ)` over `PaperLib.Group.intProdBasisGenSet`. -/
@[simp, grind =] theorem wordLength_intProdBasisGenSet (a b : ℤ) :
    wordLength intProdBasisGenSet (Multiplicative.ofAdd (a, b)) = a.natAbs + b.natAbs := by
  apply le_antisymm
  · have hxy : Multiplicative.ofAdd (a, b) =
        (Multiplicative.ofAdd (1, 0)) ^ a * (Multiplicative.ofAdd (0, 1)) ^ b := by
      apply Multiplicative.toAdd.injective; simp [← ofAdd_zsmul]
    rw [hxy]
    exact (wordLength_mul_le closure_intProdBasisGenSet_eq_top _ _).trans
      (Nat.add_le_add (wordLength_zpow_le_of_mem (by simp) a)
        (wordLength_zpow_le_of_mem (by simp) b))
  · exact natAbs_add_le_of_mem_symmUnit_pow
      (mem_symmUnit_pow_wordLength closure_intProdBasisGenSet_eq_top
        (Multiplicative.ofAdd (a, b)))

/-- Exact conjugacy-minimal word length in `Multiplicative (ℤ × ℤ)`. -/
@[simp, grind =] theorem conjMinWordLength_intProdBasisGenSet (a b : ℤ) :
    conjMinWordLength intProdBasisGenSet (Multiplicative.ofAdd (a, b)) = a.natAbs + b.natAbs := by
  apply le_antisymm
  · exact (conjMinWordLength_le_wordLength _ _).trans_eq (wordLength_intProdBasisGenSet a b)
  · obtain ⟨g, hg⟩ := exists_conj_wordLength_eq_conjMinWordLength intProdBasisGenSet
      (Multiplicative.ofAdd (a, b))
    rw [mul_comm g, mul_inv_cancel_right, wordLength_intProdBasisGenSet] at hg; exact hg.le

end Group

namespace MulAut

open _root_.MulAut

private lemma fibAut_pow_four (a b : ℤ) :
    (fibAut ^ 4) (Multiplicative.ofAdd (a, b)) =
      Multiplicative.ofAdd (2 * a + 3 * b, 3 * a + 5 * b) := by
  change fibAut (fibAut (fibAut (fibAut (Multiplicative.ofAdd (a, b))))) = _
  simp only [fibAut_apply]; apply Multiplicative.toAdd.injective; ext <;> dsimp <;> ring

private lemma fibAut_zpow_neg_four (a b : ℤ) :
    (fibAut ^ (-((4 : ℕ) : ℤ))) (Multiplicative.ofAdd (a, b)) =
      Multiplicative.ofAdd (5 * a - 3 * b, 2 * b - 3 * a) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  change fibAut.symm (fibAut.symm (fibAut.symm (fibAut.symm (Multiplicative.ofAdd (a, b))))) = _
  simp only [fibAut_symm_apply]; apply Multiplicative.toAdd.injective; ext <;> dsimp <;> ring

/-- Positive witness: `PaperLib.MulAut.fibAut` has threshold-`0` cyclic flaring. -/
theorem hasCyclicFlaringWith_fibAut :
    HasCyclicFlaringWith Group.intProdBasisGenSet 4 2 0 fibAut := by
  rw [hasCyclicFlaringWith_iff]; refine ⟨by decide, by norm_num, le_rfl, fun w _ ↦ ?_⟩
  rcases Multiplicative.ofAdd.surjective w with ⟨⟨a, b⟩, rfl⟩
  rw [Group.conjMinWordLength_intProdBasisGenSet, fibAut_pow_four, fibAut_zpow_neg_four,
    Group.conjMinWordLength_intProdBasisGenSet, Group.conjMinWordLength_intProdBasisGenSet]
  have hnat : 2 * (a.natAbs + b.natAbs) ≤ max ((2 * a + 3 * b).natAbs + (3 * a + 5 * b).natAbs)
      ((5 * a - 3 * b).natAbs + (2 * b - 3 * a).natAbs) := by omega
  exact_mod_cast hnat

/-- `PaperLib.MulAut.fibAut` satisfies cyclic flaring `HasCyclicFlaring`. -/
theorem hasCyclicFlaring_fibAut : HasCyclicFlaring Group.intProdBasisGenSet fibAut :=
  ⟨4, 2, 0, hasCyclicFlaringWith_fibAut⟩

example : IsAtoroidal fibAut :=
  hasCyclicFlaringWith_fibAut.isAtoroidal_of_zero Group.closure_intProdBasisGenSet_eq_top

end MulAut

namespace FreeGroup

open _root_.FreeGroup

private lemma nielsenFinTwoEquiv_of_one :
    FreeGroup.nielsenFinTwoEquiv (FreeGroup.of (1 : Fin 2)) = FreeGroup.of 1 := by
  change (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then of 0 * of 1 else of 1) (of (1 : Fin 2)) =
    of 1
  simp

private lemma nielsenFinTwoEquiv_zpow_of_one_pow (z : ℤ) (m : ℕ) :
    (FreeGroup.nielsenFinTwoEquiv ^ z) (FreeGroup.of (1 : Fin 2) ^ m) = FreeGroup.of 1 ^ m := by
  have hz : (FreeGroup.nielsenFinTwoEquiv ^ z) (FreeGroup.of (1 : Fin 2)) = FreeGroup.of 1 := by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, MulAut.mul_apply, nielsenFinTwoEquiv_of_one, ih]
    | pred n ih =>
      have h1' : FreeGroup.nielsenFinTwoEquiv⁻¹ (FreeGroup.of (1 : Fin 2)) = FreeGroup.of 1 := by
        apply FreeGroup.nielsenFinTwoEquiv.injective; simpa using nielsenFinTwoEquiv_of_one.symm
      rw [show (-(n : ℤ) - 1) = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one,
        MulAut.mul_apply, h1', ih]
  rw [map_pow, hz]

private lemma not_flaring_of_fixed_ray (L : FreeGroup (Fin 2) → ℕ)
    (hlen : ∀ m : ℕ, L (FreeGroup.of 1 ^ m) = m) {k : ℕ} {lam M : ℝ} (hlam : 1 < lam)
    (hflare : ∀ w : FreeGroup (Fin 2), M < (L w : ℝ) → lam * (L w : ℝ) ≤
      max (L ((FreeGroup.nielsenFinTwoEquiv ^ k) w) : ℝ)
        (L ((FreeGroup.nielsenFinTwoEquiv ^ (-k : ℤ)) w) : ℝ)) : False := by
  let m : ℕ := ⌊M⌋₊ + 1
  have hm_gt : M < (L (FreeGroup.of 1 ^ m) : ℝ) := by
    rw [hlen m]; exact Nat.lt_of_floor_lt (Nat.lt_succ_self ⌊M⌋₊)
  have hbound := hflare (FreeGroup.of 1 ^ m) hm_gt
  rw [← zpow_natCast FreeGroup.nielsenFinTwoEquiv k, nielsenFinTwoEquiv_zpow_of_one_pow (k : ℤ) m,
    nielsenFinTwoEquiv_zpow_of_one_pow (-k : ℤ) m, hlen m, max_self] at hbound
  exact (lt_mul_of_one_lt_left (Nat.cast_pos.mpr (Nat.succ_pos _)) hlam).not_ge hbound

/-- Negative sharpness witness: `FreeGroup.nielsenFinTwoEquiv` does not have word flaring. -/
theorem not_hasWordFlaring_nielsenFinTwoEquiv :
    ¬ MulAut.HasWordFlaring (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))
      FreeGroup.nielsenFinTwoEquiv := by
  rintro ⟨k, lam, M, h⟩; rw [MulAut.hasWordFlaringWith_iff] at h
  exact not_flaring_of_fixed_ray
    (Group.wordLength (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))))
    (fun m ↦ by rw [wordLength_range_of_eq]; simp) h.2.1 h.2.2.2

/-- Negative sharpness witness: `FreeGroup.nielsenFinTwoEquiv` does not have cyclic flaring. -/
theorem not_hasCyclicFlaring_nielsenFinTwoEquiv :
    ¬ MulAut.HasCyclicFlaring (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))
      FreeGroup.nielsenFinTwoEquiv := by
  rintro ⟨k, lam, M, h⟩; rw [MulAut.hasCyclicFlaringWith_iff] at h
  refine not_flaring_of_fixed_ray
    (Group.conjMinWordLength (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))))
    (fun m ↦ ?_) h.2.1 h.2.2.2
  have hcyc : reduceCyclically (List.replicate m ((1 : Fin 2), true)) =
      List.replicate m ((1 : Fin 2), true) := by
    rcases m with _ | _ | m
    · simp
    · simp
    · rw [List.replicate_succ, List.replicate_succ', reduceCyclically.cons_append]; simp
  rw [conjMinWordLength_range_of_eq, toWord_of_pow, hcyc, List.length_replicate]

/-- Negative sharpness witness: `FreeGroup.nielsenFinTwoEquiv` is not atoroidal. -/
theorem not_isAtoroidal_nielsenFinTwoEquiv :
    ¬ MulAut.IsAtoroidal FreeGroup.nielsenFinTwoEquiv := fun h ↦
  (MulAut.isAtoroidal_iff _).mp h 1 Nat.one_pos 1 (FreeGroup.of 1) (FreeGroup.of_ne_one 1)
    (by simpa using nielsenFinTwoEquiv_of_one)

end FreeGroup

end PaperLib
