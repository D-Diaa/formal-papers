/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic

import Mathlib.Dynamics.TopologicalEntropy.Subset

/-!
# Bowen–Dinaburg Topological Entropy and Fekete Growth for Two-Sided Subshifts

Bridges the combinatorial factor language `Subshift.biLanguageOfLength` and factor complexity
`Subshift.biComplexity` of two-sided subshifts `X : Subshift A ℤ` with the Bowen–Dinaburg
topological entropy `Dynamics.coverEntropy (Dynamics.twoSidedShift A) (X : Set (ℤ → A))`, proved
under standard Lean axioms:

- Explicit bijection
  `PaperLib.SymbolicDynamics.FullShift.Subshift.biLanguageOfLengthEquivTwoSidedWordSet`
  between length-`n` factors and `Dynamics.twoSidedWordSet`, yielding
  `PaperLib.SymbolicDynamics.FullShift.Subshift.biComplexity_eq_ncard_twoSidedWordSet`.
- Subadditivity `PaperLib.SymbolicDynamics.FullShift.Subshift.log_biComplexity_subadditive` of
  `n ↦ Real.log (X.biComplexity n)` and Fekete convergence
  `PaperLib.SymbolicDynamics.FullShift.Subshift.tendsto_log_biComplexity_div` to its infimum over
  `n ≥ 1`.
- Exact exponential word-complexity formulas
  `PaperLib.SymbolicDynamics.FullShift.Subshift.coverEntropy_twoSidedShift_eq_expGrowthSup` and
  `coverEntropy_twoSidedShift_eq_expGrowthSup_biComplexity` (in
  `PaperLib.SymbolicDynamics.FullShift.Subshift`), and `EReal` convergence
  `PaperLib.SymbolicDynamics.FullShift.Subshift.tendsto_log_biComplexity_div_coverEntropy`.
- Nonnegativity, monotonicity, alphabet cardinality upper bound `log (#A)`, and exact evaluation
  `log 2` for the full two-sided binary shift `⊤ : Subshift Bool ℤ`.

## Main definitions

* `PaperLib.SymbolicDynamics.FullShift.Subshift.biLanguageOfLengthEquivTwoSidedWordSet`:
  explicit equivalence between length-`n` factors `X.biLanguageOfLength n` and
  `Dynamics.twoSidedWordSet (X : Set (ℤ → A)) n`.

## Main results

* `PaperLib.SymbolicDynamics.FullShift.Subshift.biComplexity_eq_ncard_twoSidedWordSet`:
  factor complexity `X.biComplexity n` equals
  `(Dynamics.twoSidedWordSet (X : Set (ℤ → A)) n).ncard`.
* `PaperLib.SymbolicDynamics.FullShift.Subshift.log_biComplexity_subadditive`,
  `PaperLib.SymbolicDynamics.FullShift.Subshift.tendsto_log_biComplexity_div`:
  subadditivity and Fekete convergence of `n ↦ Real.log (X.biComplexity n) / n`.
* `PaperLib.SymbolicDynamics.FullShift.Subshift.image_twoSidedShift_eq`,
  `PaperLib.SymbolicDynamics.FullShift.Subshift.coverEntropy_twoSidedShift_eq_expGrowthSup`,
  `coverEntropy_twoSidedShift_eq_expGrowthSup_biComplexity` (in
  `PaperLib.SymbolicDynamics.FullShift.Subshift`),
  `PaperLib.SymbolicDynamics.FullShift.Subshift.coverEntropy_twoSidedShift_eq_sInf`,
  `PaperLib.SymbolicDynamics.FullShift.Subshift.tendsto_log_biComplexity_div_coverEntropy`:
  exact Bowen–Dinaburg topological entropy and factor-complexity growth identities.
* `PaperLib.SymbolicDynamics.FullShift.Subshift.coverEntropy_twoSidedShift_nonneg`,
  `PaperLib.SymbolicDynamics.FullShift.Subshift.coverEntropy_twoSidedShift_le_log_card`,
  `PaperLib.SymbolicDynamics.FullShift.Subshift.coverEntropy_twoSidedShift_mono`,
  `PaperLib.SymbolicDynamics.FullShift.Subshift.coverEntropy_twoSidedShift_top_bool`:
  nonnegativity, monotonicity, alphabet cardinality bound, and exact `log 2` evaluation on the
  binary full shift.

## References

* R. L. Adler, A. G. Konheim, and M. H. McAndrew, *Topological entropy*, Trans. Amer. Math. Soc.
  **114** (1965), no. 2, 309–319, `doi:10.1090/S0002-9947-1965-0175106-9`.
* R. Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Trans. Amer. Math. Soc.
  **153** (1971), 401–414, `doi:10.1090/S0002-9947-1971-0274707-x`.
* T. Downarowicz, *Entropy in Dynamical Systems*, New Mathematical Monographs, vol. 18, Cambridge
  University Press, Cambridge, 2011, `doi:10.1017/CBO9780511976155`.
* M. Fekete, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit
  ganzzahligen Koeffizienten*, Math. Z. **17** (1923), no. 1, 228–249, `doi:10.1007/BF01504345`.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, Cambridge, 1995, `doi:10.1017/9781108899727`.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics, vol. 79,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.

## Tags

symbolic dynamics, subshift, topological entropy, factor complexity, Fekete lemma
-/

public section

open Filter Set
open _root_.SymbolicDynamics.FullShift
open scoped Topology

namespace PaperLib.SymbolicDynamics.FullShift.Subshift

section LanguageBijection

variable {A : Type*} [TopologicalSpace A]

/-- Explicit bijection between `X.biLanguageOfLength n` and
`Dynamics.twoSidedWordSet (X : Set (ℤ → A)) n`, identifying a length-`n` factor `w` with the
tuple `fun i : Fin n ↦ w[i]`. -/
@[expose] def biLanguageOfLengthEquivTwoSidedWordSet (X : Subshift A ℤ) (n : ℕ) :
    X.biLanguageOfLength n ≃ Dynamics.twoSidedWordSet (X : Set (ℤ → A)) n where
  toFun u :=
    ⟨fun i : Fin n ↦ u.1[i.1]'(by
        rw [X.length_eq_of_mem_biLanguageOfLength u.2]; exact i.2), by
      obtain ⟨x, hx, hx0⟩ := X.mem_biLanguageOfLength_iff_zero.mp u.2
      refine ⟨x, hx, fun k ↦ ?_⟩
      have hget : (InfiniteWord.biSlice x 0 n)[k.1]'(by simp) = u.1[k.1]'(by
          rw [X.length_eq_of_mem_biLanguageOfLength u.2]; exact k.2) := by
        simp only [hx0]
      rwa [InfiniteWord.getElem_biSlice, zero_add] at hget⟩
  invFun w :=
    ⟨List.ofFn w.1, by
      obtain ⟨x, hx, hxw⟩ := w.2
      refine ⟨x, hx, 0, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
      rw [InfiniteWord.getElem_biSlice, zero_add, List.getElem_ofFn]
      rw [InfiniteWord.length_biSlice] at hk
      exact hxw ⟨k, hk⟩⟩
  left_inv u := Subtype.ext (List.ext_getElem (by
    simp [X.length_eq_of_mem_biLanguageOfLength u.2]) fun _ _ _ ↦ by
    simp only [List.getElem_ofFn])
  right_inv w := Subtype.ext (funext fun _ ↦ by simp only [List.getElem_ofFn])

/-- Coordinatewise evaluation of `biLanguageOfLengthEquivTwoSidedWordSet`. -/
@[simp] theorem biLanguageOfLengthEquivTwoSidedWordSet_apply (X : Subshift A ℤ) (n : ℕ)
    (u : X.biLanguageOfLength n) (i : Fin n) :
    ((biLanguageOfLengthEquivTwoSidedWordSet X n u : Fin n → A) i) =
      u.1[i.1]'(by rw [X.length_eq_of_mem_biLanguageOfLength u.2]; exact i.2) := rfl

/-- Evaluation of the inverse `(biLanguageOfLengthEquivTwoSidedWordSet X n).symm`. -/
@[simp] theorem biLanguageOfLengthEquivTwoSidedWordSet_symm_apply (X : Subshift A ℤ) (n : ℕ)
    (w : Dynamics.twoSidedWordSet (X : Set (ℤ → A)) n) :
    ((biLanguageOfLengthEquivTwoSidedWordSet X n).symm w : List A) = List.ofFn w.1 := rfl

/-- Factor complexity `X.biComplexity n` equals the cardinality of the prefix word set
`Dynamics.twoSidedWordSet (X : Set (ℤ → A)) n`. -/
theorem biComplexity_eq_ncard_twoSidedWordSet (X : Subshift A ℤ) (n : ℕ) :
    X.biComplexity n = (Dynamics.twoSidedWordSet (X : Set (ℤ → A)) n).ncard := by
  rw [X.biComplexity_def, Set.ncard_congr' (biLanguageOfLengthEquivTwoSidedWordSet X n)]

end LanguageBijection

section FeketeGrowth

variable {A : Type*} [Finite A] [TopologicalSpace A]

/-- Subadditivity of `n ↦ Real.log (X.biComplexity n)` for a nonempty two-sided subshift over
a finite alphabet. -/
theorem log_biComplexity_subadditive {X : Subshift A ℤ} (hX : (X : Set (ℤ → A)).Nonempty)
    (m n : ℕ) :
    Real.log (X.biComplexity (m + n)) ≤
      Real.log (X.biComplexity m) + Real.log (X.biComplexity n) := by
  have hm : (0 : ℝ) < X.biComplexity m := Nat.cast_pos.mpr (X.biComplexity_pos hX m)
  have hn : (0 : ℝ) < X.biComplexity n := Nat.cast_pos.mpr (X.biComplexity_pos hX n)
  have hmn : (0 : ℝ) < X.biComplexity (m + n) := Nat.cast_pos.mpr (X.biComplexity_pos hX (m + n))
  rw [← Real.log_mul hm.ne' hn.ne']
  exact Real.log_le_log hmn (by exact_mod_cast X.biComplexity_add_le m n)

/-- Fekete convergence of `n ↦ Real.log (X.biComplexity n) / n` to its infimum over `n ≥ 1`
for a nonempty two-sided subshift over a finite alphabet. -/
theorem tendsto_log_biComplexity_div {X : Subshift A ℤ} (hX : (X : Set (ℤ → A)).Nonempty) :
    Tendsto (fun n : ℕ ↦ Real.log (X.biComplexity n) / (n : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ Real.log (X.biComplexity n) / (n : ℝ)) '' Ici 1))) := by
  have hsub : Subadditive (fun n : ℕ ↦ Real.log (X.biComplexity n)) :=
    fun m n ↦ log_biComplexity_subadditive hX m n
  have hlim := hsub.tendsto_lim ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (X.biComplexity_pos hX n)))
      (Nat.cast_nonneg n)⟩
  rwa [Subadditive.lim] at hlim

end FeketeGrowth

section CoverEntropy

/-- Surjectivity of the two-sided shift on any two-sided subshift `X : Subshift A ℤ`. -/
theorem image_twoSidedShift_eq {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) :
    ⇑(Dynamics.twoSidedShift A) '' (X : Set (ℤ → A)) = (X : Set (ℤ → A)) := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨shift (-1 : ℤ) x, X.mapsTo (-1 : ℤ) hx, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    rw [Dynamics.coe_twoSidedShift_eq_fullShift]
    exact X.mapsTo (1 : ℤ) hy
  · rw [Dynamics.coe_twoSidedShift_eq_fullShift, ← shift_add, neg_add_cancel, shift_zero]

/-- Exact word-complexity growth formula for the Bowen–Dinaburg topological entropy of a
two-sided subshift over a finite discrete alphabet. -/
theorem coverEntropy_twoSidedShift_eq_expGrowthSup {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] (X : Subshift A ℤ) :
    Dynamics.coverEntropy (Dynamics.twoSidedShift A) (X : Set (ℤ → A)) =
      ExpGrowth.expGrowthSup fun n ↦
        ((Dynamics.twoSidedWordSet (X : Set (ℤ → A)) n).ncard : ENNReal) :=
  Dynamics.coverEntropy_twoSidedShift_eq_expGrowthSup (image_twoSidedShift_eq X)

/-- Factor-complexity growth formula for the Bowen–Dinaburg topological entropy of a two-sided
subshift over a finite discrete alphabet. -/
theorem coverEntropy_twoSidedShift_eq_expGrowthSup_biComplexity {A : Type*} [Finite A]
    [UniformSpace A] [DiscreteUniformity A] (X : Subshift A ℤ) :
    Dynamics.coverEntropy (Dynamics.twoSidedShift A) (X : Set (ℤ → A)) =
      ExpGrowth.expGrowthSup fun n ↦ (X.biComplexity n : ENNReal) := by
  simp_rw [biComplexity_eq_ncard_twoSidedWordSet X]
  exact coverEntropy_twoSidedShift_eq_expGrowthSup X

/-- Infimum characterization of Bowen–Dinaburg topological entropy for a nonempty two-sided
subshift over a finite discrete alphabet. -/
theorem coverEntropy_twoSidedShift_eq_sInf {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {X : Subshift A ℤ} (hX : (X : Set (ℤ → A)).Nonempty) :
    Dynamics.coverEntropy (Dynamics.twoSidedShift A) (X : Set (ℤ → A)) =
      ((sInf ((fun n : ℕ ↦ Real.log (X.biComplexity n) / (n : ℝ)) '' Ici 1) : ℝ) : EReal) := by
  rw [coverEntropy_twoSidedShift_eq_expGrowthSup_biComplexity X]
  have htend := EReal.tendsto_coe.mpr (tendsto_log_biComplexity_div hX)
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.log (X.biComplexity n : ENNReal) / (n : EReal) =
        ((Real.log (X.biComplexity n) / (n : ℝ) : ℝ) : EReal) :=
    (eventually_ge_atTop 1).mono fun n _ ↦ by
      rw [← ENNReal.ofReal_natCast,
        ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr (X.biComplexity_pos hX n)), EReal.coe_div]
      rfl
  exact (htend.congr' (hev.mono fun _ hn ↦ hn.symm)).limsup_eq

/-- Convergence of `Real.log (X.biComplexity n) / n` in `EReal` to the Bowen–Dinaburg
topological entropy of a nonempty two-sided subshift over a finite discrete alphabet. -/
theorem tendsto_log_biComplexity_div_coverEntropy {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {X : Subshift A ℤ} (hX : (X : Set (ℤ → A)).Nonempty) :
    Tendsto (fun n : ℕ ↦ ((Real.log (X.biComplexity n) / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (Dynamics.coverEntropy (Dynamics.twoSidedShift A) (X : Set (ℤ → A)))) := by
  rw [coverEntropy_twoSidedShift_eq_sInf hX]
  exact EReal.tendsto_coe.mpr (tendsto_log_biComplexity_div hX)

/-- Nonnegativity of Bowen–Dinaburg topological entropy for any nonempty two-sided subshift over
a finite discrete alphabet. -/
theorem coverEntropy_twoSidedShift_nonneg {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {X : Subshift A ℤ} (hX : (X : Set (ℤ → A)).Nonempty) :
    0 ≤ Dynamics.coverEntropy (Dynamics.twoSidedShift A) (X : Set (ℤ → A)) := by
  rw [coverEntropy_twoSidedShift_eq_sInf hX, EReal.coe_nonneg]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨n, _, rfl⟩
  exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (X.biComplexity_pos hX n)))
    (Nat.cast_nonneg n)

/-- Alphabet cardinality upper bound `h_top(σ, X) ≤ log (#A)` for any two-sided subshift over a
finite discrete alphabet. -/
theorem coverEntropy_twoSidedShift_le_log_card {A : Type*} [Fintype A] [UniformSpace A]
    [DiscreteUniformity A] (X : Subshift A ℤ) :
    Dynamics.coverEntropy (Dynamics.twoSidedShift A) (X : Set (ℤ → A)) ≤
      ENNReal.log (Fintype.card A) :=
  (Dynamics.coverEntropy_monotone _ (Set.subset_univ _)).trans_eq
    (Dynamics.coverEntropy_twoSidedShift_univ A)

/-- Monotonicity of Bowen–Dinaburg topological entropy under subshift inclusion `Y ≤ X`. -/
theorem coverEntropy_twoSidedShift_mono {A : Type*} [UniformSpace A] {X Y : Subshift A ℤ}
    (hYX : Y ≤ X) :
    Dynamics.coverEntropy (Dynamics.twoSidedShift A) (Y : Set (ℤ → A)) ≤
      Dynamics.coverEntropy (Dynamics.twoSidedShift A) (X : Set (ℤ → A)) :=
  Dynamics.coverEntropy_monotone _ hYX

/-- Exact Bowen–Dinaburg topological entropy `log 2` of the full two-sided binary shift
`⊤ : Subshift Bool ℤ`. -/
theorem coverEntropy_twoSidedShift_top_bool :
    Dynamics.coverEntropy (Dynamics.twoSidedShift Bool)
      ((⊤ : Subshift Bool ℤ) : Set (ℤ → Bool)) = (Real.log 2 : EReal) := by
  rw [Subshift.coe_top, Dynamics.coverEntropy_twoSidedShift_univ Bool, Fintype.card_bool,
    Nat.cast_two, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
    ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 2)]

end CoverEntropy

end PaperLib.SymbolicDynamics.FullShift.Subshift
