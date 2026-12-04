module

public import PaperLib.Analysis.HomogeneousHardy.HardySpace

import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.CalderonZygmundAtomic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Atomic Decomposition of $H^p(\mathbb{H}^n)$ and Sharpness Bounds

This module establishes the Folland–Stein (1982) atomic decomposition of the homogeneous Hardy
space $H^p(\mathbb{H}^n)$ ($0 < p \le 1$) on the CR Heisenberg group `CRHeisenberg n`, derives
the general admissible $(p, q, s)$-atom and $p$-th power corollaries, and proves elementary base
cases and sharpness bounds—all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- zero atoms and $(p, \infty, s) \Rightarrow (p, q, s)$ atom monotonicity;
- explicit atomic decompositions for the zero distribution, any single $(p, q, s)$-atom, and
  any finite linear combination of $(p, q, s)$-atoms;
- the Folland–Stein (1982, Theorem 3.30) $(p, \infty, s)$-atomic decomposition of every
  `f ∈ H^p(ℍ^n)`, together with its general admissible $(p, q, s)$ and $p$-th power corollaries;
- a sharpness counterexample proving that the indicator function of the Korányi unit ball
  `Metric.ball (1 : CRHeisenberg n) 1` (which is bounded and compactly supported, but violates
  vanishing moments) does not belong to `CRHeisenberg.MemHardySpace n p` for any `n : ℕ` and
  any `0 < p ≤ 1`.

## Main results

- `PaperLib.CRHeisenberg.isAdmissibleTriple_top`, `PaperLib.CRHeisenberg.isAtom_zero`,
  `PaperLib.CRHeisenberg.IsAtom.of_top`: admissibility, zero-atom, and
  $(p, \infty, s)$-to-$(p, q, s)$ monotonicity lemmas.
- `PaperLib.CRHeisenberg.zero_has_atomicDecomposition`,
  `PaperLib.CRHeisenberg.exists_atomicDecomposition_of_finset_atoms`,
  `PaperLib.CRHeisenberg.exists_atomicDecomposition_of_single_atom`: base-case atomic
  decomposition theorems.
- `PaperLib.CRHeisenberg.follandStein_atomicDecomposition`: Folland–Stein (1982, Theorem 3.30)
  $(p, \infty, s)$-atomic decomposition of every `f ∈ H^p(ℍ^n)`, proved via the dyadic
  Calderón–Zygmund decomposition in
  `PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.CalderonZygmundAtomic`.
- `PaperLib.CRHeisenberg.follandStein_atomicDecomposition_admissible`,
  `PaperLib.CRHeisenberg.follandStein_atomicDecomposition_rpow_p`: extensions to arbitrary
  admissible triples `(p, q, s)` and the $p$-th power coefficient estimate.
- `PaperLib.CRHeisenberg.integrable_indicator_ball_one`,
  `PaperLib.CRHeisenberg.not_memHardySpace_indicator_ball`: hypothesis-sharpness counterexample
  showing that dropping the vanishing-moment condition destroys $H^p(\mathbb{H}^n)$ membership
  for all `n : ℕ` and `0 < p ≤ 1`.

## References

- G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes **28**,
  Princeton University Press, Princeton, NJ, 1982, Theorem 3.30, pp. 104–114,
  `doi:10.1515/9780691222455`.
- R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), no. 4, 569–645, `doi:10.1090/s0002-9904-1977-14325-5`.
- S. Thangavelu, *Harmonic Analysis on the Heisenberg Group*, Progress in Mathematics **159**,
  Birkhäuser, Boston, 1998, `doi:10.1007/978-1-4612-1772-5`.
- L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **250**,
  Springer, 2014, `doi:10.1007/978-1-4939-1230-8`.

## Tags

Heisenberg group, homogeneous Hardy space, atomic decomposition, Folland–Stein theorem,
vanishing moments
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

/-! ### 1. Elementary Atom Properties and Base-Case Decompositions -/

section BaseCases

private lemma haarMeasure_ball_one_pos {n : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R) :=
  Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self hR⟩

private lemma haarMeasure_ball_one_ne_top {n : ℕ} {R : ℝ} (hR : 0 < R) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R) ≠ ⊤ := by
  have h1 : HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) 1) <
      ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top
  rw [haarMeasure_ball 1 hR]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.ne

private lemma haarMeasure_ball_one_toReal_pos {n : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < (HomogeneousGroup.haarMeasure (CRHeisenberg n)
      (Metric.ball (1 : CRHeisenberg n) R)).toReal :=
  ENNReal.toReal_pos (haarMeasure_ball_one_pos hR).ne' (haarMeasure_ball_one_ne_top hR)

/-- Whenever `0 < p ≤ 1` and `⌊Q (1/p - 1)⌋ ≤ s`, the triple `(p, ⊤, s)` is admissible on
`CRHeisenberg n`. -/
theorem isAdmissibleTriple_top (n : ℕ) {p : ℝ} {s : ℤ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hs : Int.floor ((homogDim n : ℝ) * (1 / p - 1)) ≤ s) :
    IsAdmissibleTriple n p ⊤ s :=
  ⟨hp0, hp1, le_top, ENNReal.ofReal_ne_top, hs⟩

/-- The identically zero function is a $(p, q, s)$-atom on any ball `Metric.ball x₀ R` with
`0 < R` for every admissible triple `(p, q, s)`. -/
theorem isAtom_zero (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) (x₀ : CRHeisenberg n) {R : ℝ} (hR : 0 < R) :
    IsAtom n p q s x₀ R 0 := by
  refine ⟨hadm, hR, aestronglyMeasurable_const, fun _ _ ↦ rfl, ?_, fun P _ ↦ ?_⟩
  · simp
  · simp

/-- Every $(p, \infty, s)$-atom is automatically a $(p, q, s)$-atom for any admissible triple
`(p, q, s)` on `CRHeisenberg n`. -/
theorem IsAtom.of_top {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ} {x₀ : CRHeisenberg n} {R : ℝ}
    {a : CRHeisenberg n → ℂ} (hadm : IsAdmissibleTriple n p q s)
    (ha : IsAtom n p ⊤ s x₀ R a) :
    IsAtom n p q s x₀ R a := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B := Metric.ball x₀ R
  refine ⟨hadm, ha.radius_pos, ha.aestronglyMeasurable, fun x hx ↦ ha.eq_zero_of_notMem hx, ?_,
    fun P hP ↦ ha.integral_mul_poly_eq_zero hP⟩
  have hsupp : Function.support a ⊆ B :=
    Function.support_subset_iff'.mpr fun x hx ↦ ha.eq_zero_of_notMem hx
  have hresq : eLpNorm a q μ = eLpNorm a q (μ.restrict B) :=
    (eLpNorm_restrict_eq_of_support_subset ha.aestronglyMeasurable hsupp).symm
  have hrestop : eLpNorm a ⊤ μ = eLpNorm a ⊤ (μ.restrict B) :=
    (eLpNorm_restrict_eq_of_support_subset ha.aestronglyMeasurable hsupp).symm
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ.restrict B) (f := a) (le_top : q ≤ ⊤) ha.aestronglyMeasurable.restrict
  have huniv : (μ.restrict B) Set.univ = μ (Metric.ball (1 : CRHeisenberg n) R) := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      haarMeasure_ball x₀ ha.radius_pos, haarMeasure_ball 1 ha.radius_pos]
  have hexp : 1 / q.toReal - 1 / (⊤ : ℝ≥0∞).toReal = (q.toReal)⁻¹ := by
    simp [one_div]
  rw [huniv, hexp, ← hresq, ← hrestop] at hholder
  have htop : eLpNorm a ⊤ μ ≤
      (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (-p⁻¹) := by
    have hle := ha.eLpNorm_le
    simpa [ENNReal.toReal_top] using hle
  have hmul : eLpNorm a ⊤ μ * (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (q.toReal)⁻¹ ≤
      (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (-p⁻¹) *
        (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (q.toReal)⁻¹ := by
    gcongr
  have hadd : (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (-p⁻¹) *
      (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (q.toReal)⁻¹ =
      (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ ((q.toReal)⁻¹ - p⁻¹) := by
    rw [← ENNReal.rpow_add _ _ (haarMeasure_ball_one_pos ha.radius_pos).ne'
      (haarMeasure_ball_one_ne_top ha.radius_pos)]
    congr 1
    ring
  exact hholder.trans (hmul.trans_eq hadd)

/-- Unmarked base case under standard Lean axioms: the zero distribution admits a trivial
$(p, q, s)$-atomic decomposition with zero $\ell^p$-coefficient norm matching
`hardyQuasiNorm n p 0`. -/
theorem zero_has_atomicDecomposition (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) :
    ∃ (β : ℕ → ℂ) (x₀ : ℕ → CRHeisenberg n) (R : ℕ → ℝ) (a : ℕ → CRHeisenberg n → ℂ)
      (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k)),
      HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) 0 ∧
      Summable (fun k ↦ ‖β k‖ ^ p) ∧
      (∑' k : ℕ, ‖β k‖ ^ p) ^ (1 / p) = hardyQuasiNorm n p 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ isAtom_zero n hadm 1 zero_lt_one, ?_, ?_, ?_⟩
  · have h0 : (fun _ : ℕ ↦ (0 : ℂ) •
        toTemperedDistOfIntegrable (0 : CRHeisenberg n → ℂ)
          (isAtom_zero n hadm 1 zero_lt_one).integrable) = fun _ ↦ 0 := by
      funext _
      ext φ
      simp
    rw [h0]
    exact hasSum_zero
  · simp [Real.zero_rpow hadm.p_pos.ne']
  · rw [hardyQuasiNorm_zero n hadm.p_pos]
    simp [Real.zero_rpow hadm.p_pos.ne', Real.zero_rpow (inv_ne_zero hadm.p_pos.ne')]

/-- Unmarked base case under standard Lean axioms: any finite linear combination of
$(p, q, s)$-atoms admits an explicit $\mathbb{N}$-indexed $(p, q, s)$-atomic decomposition
by padding the tail with zero atoms, with exact $\ell^p$ coefficient sum. -/
theorem exists_atomicDecomposition_of_finset_atoms {n m : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s)
    {c : Fin m → ℂ} {x₀ : Fin m → CRHeisenberg n} {R : Fin m → ℝ}
    {a : Fin m → CRHeisenberg n → ℂ}
    (ha : ∀ j : Fin m, IsAtom n p q s (x₀ j) (R j) (a j)) :
    ∃ (β : ℕ → ℂ) (x₀' : ℕ → CRHeisenberg n) (R' : ℕ → ℝ) (a' : ℕ → CRHeisenberg n → ℂ)
      (ha' : ∀ k, IsAtom n p q s (x₀' k) (R' k) (a' k)),
      HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a' k) (ha' k).integrable)
        (∑ j : Fin m, c j • toTemperedDistOfIntegrable (a j) (ha j).integrable) ∧
      Summable (fun k ↦ ‖β k‖ ^ p) ∧
      ∑' k : ℕ, ‖β k‖ ^ p = ∑ j : Fin m, ‖c j‖ ^ p := by
  let β : ℕ → ℂ := fun k ↦ if hk : k < m then c ⟨k, hk⟩ else 0
  let x₀' : ℕ → CRHeisenberg n := fun k ↦ if hk : k < m then x₀ ⟨k, hk⟩ else 1
  let R' : ℕ → ℝ := fun k ↦ if hk : k < m then R ⟨k, hk⟩ else 1
  let a' : ℕ → CRHeisenberg n → ℂ := fun k ↦ if hk : k < m then a ⟨k, hk⟩ else 0
  have ha' : ∀ k, IsAtom n p q s (x₀' k) (R' k) (a' k) := fun k ↦ by
    dsimp only [x₀', R', a']
    split_ifs with hk
    · exact ha ⟨k, hk⟩
    · exact isAtom_zero n hadm 1 zero_lt_one
  refine ⟨β, x₀', R', a', ha', ?_, ?_, ?_⟩
  · have hzero : ∀ k ∉ Finset.range m,
        β k • toTemperedDistOfIntegrable (a' k) (ha' k).integrable = 0 := by
      intro k hk
      have hnot : ¬ k < m := by simpa [Finset.mem_range] using hk
      have hβ0 : β k = 0 := by dsimp only [β]; split_ifs; rfl
      rw [hβ0]
      ext φ
      simp
    have hsum_eq : ∑ k ∈ Finset.range m,
        β k • toTemperedDistOfIntegrable (a' k) (ha' k).integrable =
        ∑ j : Fin m, c j • toTemperedDistOfIntegrable (a j) (ha j).integrable := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun k ↦ β k • toTemperedDistOfIntegrable (a' k) (ha' k).integrable) m]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hβ : β j.1 = c j := by simp only [β, j.isLt, ↓reduceDIte]
      have ha_eq : a' j.1 = a j := by simp only [a', j.isLt, ↓reduceDIte]
      rw [hβ]
      congr 1
      ext φ
      rw [toTemperedDistOfIntegrable_apply, toTemperedDistOfIntegrable_apply]
      simp_rw [ha_eq]
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero hzero
  · refine summable_of_ne_finset_zero (s := Finset.range m) fun k hk ↦ ?_
    have hnot : ¬ k < m := by simpa [Finset.mem_range] using hk
    have hβ0 : β k = 0 := by simp only [β, hnot, ↓reduceDIte]
    simp [hβ0, Real.zero_rpow hadm.p_pos.ne']
  · rw [tsum_eq_sum (s := Finset.range m)]
    · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖β k‖ ^ p) m]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hβ : β j.1 = c j := by simp only [β, j.isLt, ↓reduceDIte]
      rw [hβ]
    · intro k hk
      have hnot : ¬ k < m := by simpa [Finset.mem_range] using hk
      have hβ0 : β k = 0 := by simp only [β, hnot, ↓reduceDIte]
      simp [hβ0, Real.zero_rpow hadm.p_pos.ne']

/-- Unmarked base case under standard Lean axioms: any scalar multiple of a single
$(p, q, s)$-atom admits an explicit atomic decomposition with $\ell^p$ quasi-norm equal to
`‖c‖`. -/
theorem exists_atomicDecomposition_of_single_atom {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    {x₀ : CRHeisenberg n} {R : ℝ} {a : CRHeisenberg n → ℂ}
    (ha : IsAtom n p q s x₀ R a) (c : ℂ) :
    ∃ (β : ℕ → ℂ) (x₀' : ℕ → CRHeisenberg n) (R' : ℕ → ℝ) (a' : ℕ → CRHeisenberg n → ℂ)
      (ha' : ∀ k, IsAtom n p q s (x₀' k) (R' k) (a' k)),
      HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a' k) (ha' k).integrable)
        (c • toTemperedDistOfIntegrable a ha.integrable) ∧
      Summable (fun k ↦ ‖β k‖ ^ p) ∧
      (∑' k : ℕ, ‖β k‖ ^ p) ^ (1 / p) = ‖c‖ := by
  obtain ⟨β, x₀', R', a', ha', hsum, hsumm, heq⟩ :=
    exists_atomicDecomposition_of_finset_atoms (m := 1) ha.admissible
      (c := fun _ ↦ c) (x₀ := fun _ ↦ x₀) (R := fun _ ↦ R) (a := fun _ ↦ a) (fun _ ↦ ha)
  refine ⟨β, x₀', R', a', ha', by simpa using hsum, hsumm, ?_⟩
  rw [heq, Finset.univ_unique, Finset.sum_singleton, ← Real.rpow_mul (norm_nonneg c),
    mul_one_div_cancel ha.admissible.p_pos.ne', Real.rpow_one]

end BaseCases

/-! ### 2. Folland–Stein Atomic Decomposition Theorem and Corollaries -/

section FollandSteinAtomicDecomp

/-- **Folland–Stein Atomic Decomposition of $H^p(\mathbb{H}^n)$**
(G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Princeton University Press,
Princeton, NJ, 1982, Theorem 3.30, pp. 104–114): for every `n : ℕ`, `0 < p ≤ 1`, and integer
`s ≥ ⌊Q (1/p - 1)⌋` (with homogeneous dimension `Q = 2n + 2`), there exists a constant `C > 0`
depending only on `(n, p, s)` such that every tempered distribution `f ∈ H^p(ℍ^n)` admits an
unconditional $\mathcal{S}'(\mathbb{H}^n)$-convergent decomposition
$f = \sum_{k=0}^\infty \beta_k a_k$ into $(p, \infty, s)$-atoms `a_k` satisfying
`Summable (fun k ↦ ‖β k‖ ^ p)` and
`(∑' k, ‖β k‖ ^ p) ^ (1 / p) ≤ C * hardyQuasiNorm n p f`. -/
theorem follandStein_atomicDecomposition (n : ℕ) {p : ℝ} {s : ℤ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hs : Int.floor ((homogDim n : ℝ) * (1 / p - 1)) ≤ s) :
    ∃ C > 0, ∀ (f : TemperedDist n), MemHardySpace n p f →
      ∃ (β : ℕ → ℂ) (x₀ : ℕ → CRHeisenberg n) (R : ℕ → ℝ) (a : ℕ → CRHeisenberg n → ℂ)
        (ha : ∀ k, IsAtom n p ⊤ s (x₀ k) (R k) (a k)),
        HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f ∧
        Summable (fun k ↦ ‖β k‖ ^ p) ∧
        (∑' k : ℕ, ‖β k‖ ^ p) ^ (1 / p) ≤ C * hardyQuasiNorm n p f :=
  follandStein_atomicDecomposition_aux n hp0 hp1 hs

/-- General $(p, q, s)$-atomic decomposition of $H^p(\mathbb{H}^n)$ for any admissible triple
`(p, q, s)`: follows from `PaperLib.CRHeisenberg.follandStein_atomicDecomposition` since every
$(p, \infty, s)$-atom is a $(p, q, s)$-atom (`PaperLib.CRHeisenberg.IsAtom.of_top`). -/
theorem follandStein_atomicDecomposition_admissible (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) :
    ∃ C > 0, ∀ (f : TemperedDist n), MemHardySpace n p f →
      ∃ (β : ℕ → ℂ) (x₀ : ℕ → CRHeisenberg n) (R : ℕ → ℝ) (a : ℕ → CRHeisenberg n → ℂ)
        (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k)),
        HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f ∧
        Summable (fun k ↦ ‖β k‖ ^ p) ∧
        (∑' k : ℕ, ‖β k‖ ^ p) ^ (1 / p) ≤ C * hardyQuasiNorm n p f := by
  obtain ⟨C, hC, hdecomp⟩ :=
    follandStein_atomicDecomposition n hadm.p_pos hadm.p_le_one hadm.floor_le_s
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  obtain ⟨β, x₀, R, a, ha, hsum, hsumm, hnorm⟩ := hdecomp f hf
  exact ⟨β, x₀, R, a, fun k ↦ IsAtom.of_top hadm (ha k), hsum, hsumm, hnorm⟩

/-- $p$-th power coefficient estimate for the atomic decomposition of $H^p(\mathbb{H}^n)$ for any
admissible triple `(p, q, s)`: `∑' k, ‖β k‖ ^ p ≤ C ^ p * hardyQuasiNorm n p f ^ p`. -/
theorem follandStein_atomicDecomposition_rpow_p (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) :
    ∃ C > 0, ∀ (f : TemperedDist n), MemHardySpace n p f →
      ∃ (β : ℕ → ℂ) (x₀ : ℕ → CRHeisenberg n) (R : ℕ → ℝ) (a : ℕ → CRHeisenberg n → ℂ)
        (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k)),
        HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f ∧
        Summable (fun k ↦ ‖β k‖ ^ p) ∧
        ∑' k : ℕ, ‖β k‖ ^ p ≤ C ^ p * hardyQuasiNorm n p f ^ p := by
  obtain ⟨C, hC, hdecomp⟩ := follandStein_atomicDecomposition_admissible n hadm
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  obtain ⟨β, x₀, R, a, ha, hsum, hsumm, hnorm⟩ := hdecomp f hf
  refine ⟨β, x₀, R, a, ha, hsum, hsumm, ?_⟩
  have htsum_nn : 0 ≤ ∑' k : ℕ, ‖β k‖ ^ p :=
    tsum_nonneg fun k ↦ Real.rpow_nonneg (norm_nonneg (β k)) p
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg htsum_nn _) hnorm hadm.p_pos.le
  rw [← Real.rpow_mul htsum_nn, one_div_mul_cancel hadm.p_pos.ne', Real.rpow_one,
    Real.mul_rpow hC.le (hardyQuasiNorm_nonneg n p f)] at hpow
  exact hpow

end FollandSteinAtomicDecomp

/-! ### 3. Sharpness Counterexample: Necessity of Vanishing Moments -/

section Sharpness

/-- The indicator function of the unit Korányi ball `Metric.ball (1 : CRHeisenberg n) 1` is
Haar-integrable on `CRHeisenberg n`. -/
theorem integrable_indicator_ball_one (n : ℕ) :
    Integrable (Set.indicator (Metric.ball (1 : CRHeisenberg n) 1) (fun _ ↦ (1 : ℂ)))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  (integrableOn_const (haarMeasure_ball_one_ne_top (n := n) zero_lt_one)).integrable_indicator
    Metric.isOpen_ball.measurableSet

private lemma norm_euclidCoords_one (n : ℕ) :
    ‖euclidCoords n (1 : CRHeisenberg n)‖ = 0 := by
  refine le_antisymm ?_ (norm_nonneg _)
  have h := norm_euclidCoords_le_koranyiNorm_mul (1 : CRHeisenberg n)
  simpa [koranyiNorm_one] using h

private lemma heisenbergSchwartzNorm_smul_real_le (n N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (φ : SchwartzSpace n) :
    heisenbergSchwartzNorm n N ((c : ℂ) • φ) ≤ c * heisenbergSchwartzNorm n N φ := by
  rw [heisenbergSchwartzNorm_def]
  refine ciSup_le fun k ↦ ciSup_le fun y ↦ ?_
  have hcomp : schwartzEval ((c : ℂ) • φ) ∘ (euclidCoords n).symm =
      c • (schwartzEval φ ∘ (euclidCoords n).symm) := by
    ext v
    simp [Complex.real_smul]
  have hsmooth : ContDiff ℝ (k : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm) := by
    have hfun : schwartzEval φ ∘ (euclidCoords n).symm = ⇑φ :=
      funext (schwartzEval_comp_euclidCoords_symm φ)
    rw [hfun]
    exact φ.smooth (k : ℕ)
  rw [hcomp, iteratedFDeriv_const_smul_apply hsmooth.contDiffAt, norm_smul,
    Real.norm_of_nonneg hc]
  have hle := mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm (Nat.le_of_lt_succ k.isLt) φ y
  calc (1 + koranyiNorm y) ^ N * (c * ‖iteratedFDeriv ℝ (k : ℕ)
          (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n y)‖)
      = c * ((1 + koranyiNorm y) ^ N * ‖iteratedFDeriv ℝ (k : ℕ)
          (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n y)‖) := by ring
    _ ≤ c * heisenbergSchwartzNorm n N φ := mul_le_mul_of_nonneg_left hle hc

private lemma exists_normalized_pos_schwartz (n N : ℕ) :
    ∃ (φ : SchwartzSpace n) (M : ℝ), 0 < M ∧
      heisenbergSchwartzNorm n N φ ≤ 1 ∧
      ∀ z : CRHeisenberg n,
        schwartzEval φ z = ((M⁻¹ * Real.exp (-(‖euclidCoords n z‖ ^ 2)) : ℝ) : ℂ) := by
  let φ₀ : SchwartzSpace n :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin (2 * n + 1))) (b := (1 : ℂ)) (by simp)
  have hφ₀_eval : ∀ z : CRHeisenberg n,
      schwartzEval φ₀ z = ((Real.exp (-(‖euclidCoords n z‖ ^ 2)) : ℝ) : ℂ) := fun z ↦ by
    rw [schwartzEval_def, SchwartzMap.gaussian_apply]
    simp [Complex.ofReal_exp]
  have hφ₀_one : schwartzEval φ₀ 1 = 1 := by
    rw [hφ₀_eval, norm_euclidCoords_one]
    simp
  let M : ℝ := heisenbergSchwartzNorm n N φ₀
  have hM_ge : 1 ≤ M := by
    have h := norm_schwartzEval_le_heisenbergSchwartzNorm n N φ₀ 1
    simpa [hφ₀_one] using h
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  let φ : SchwartzSpace n := ((M⁻¹ : ℝ) : ℂ) • φ₀
  refine ⟨φ, M, hM_pos, ?_, fun z ↦ ?_⟩
  · calc heisenbergSchwartzNorm n N φ
        ≤ M⁻¹ * M := heisenbergSchwartzNorm_smul_real_le n N (inv_nonneg.mpr hM_pos.le) φ₀
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  · rw [schwartzEval_smul, hφ₀_eval, Complex.ofReal_mul]

private lemma grandMaximalFn_indicator_ball_ge (n N : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ x : CRHeisenberg n, 2 ≤ koranyiNorm x →
        ENNReal.ofReal (c₀ * koranyiNorm x ^ (-(homogDim n : ℝ))) ≤
          grandMaximalFn n N
            (toTemperedDistOfIntegrable
              (Set.indicator (Metric.ball (1 : CRHeisenberg n) 1) (fun _ ↦ (1 : ℂ)))
              (integrable_indicator_ball_one n)) x := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B₁ : Set (CRHeisenberg n) := Metric.ball (1 : CRHeisenberg n) 1
  let g : CRHeisenberg n → ℂ := B₁.indicator (fun _ ↦ (1 : ℂ))
  have hg : Integrable g μ := integrable_indicator_ball_one n
  obtain ⟨φ, M, hM_pos, hφ_norm, hφ_eval⟩ := exists_normalized_pos_schwartz n N
  let V₁ : ℝ := (μ B₁).toReal
  have hV₁_pos : 0 < V₁ := haarMeasure_ball_one_toReal_pos zero_lt_one
  let c₀ : ℝ := M⁻¹ * Real.exp (-81) * V₁
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀_pos, fun x hx ↦ ?_⟩
  let r : ℝ := koranyiNorm x
  have hr_pos : 0 < r := by linarith
  have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB₁_ne_top : μ B₁ ≠ ⊤ := haarMeasure_ball_one_ne_top zero_lt_one
  let f_real : CRHeisenberg n → ℝ := B₁.indicator (fun y ↦
    r ^ (-(homogDim n : ℝ)) * (M⁻¹ * Real.exp (-(‖euclidCoords n (dilation r⁻¹ (y⁻¹ * x))‖ ^ 2))))
  have hf_le_const : ∀ y : CRHeisenberg n,
      ‖f_real y‖ ≤ B₁.indicator (fun _ ↦ r ^ (-(homogDim n : ℝ)) * M⁻¹) y := fun y ↦ by
    by_cases hy : y ∈ B₁
    · rw [Set.indicator_of_mem hy]
      simp only [f_real, Set.indicator_of_mem hy]
      have hnn : 0 ≤ r ^ (-(homogDim n : ℝ)) *
          (M⁻¹ * Real.exp (-(‖euclidCoords n (dilation r⁻¹ (y⁻¹ * x))‖ ^ 2))) := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      have hexp : Real.exp (-(‖euclidCoords n (dilation r⁻¹ (y⁻¹ * x))‖ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      calc r ^ (-(homogDim n : ℝ)) *
            (M⁻¹ * Real.exp (-(‖euclidCoords n (dilation r⁻¹ (y⁻¹ * x))‖ ^ 2)))
          ≤ r ^ (-(homogDim n : ℝ)) * (M⁻¹ * 1) := by gcongr
        _ = r ^ (-(homogDim n : ℝ)) * M⁻¹ := by rw [mul_one]
    · simp [f_real, Set.indicator_of_notMem hy]
  have hf_meas : AEStronglyMeasurable f_real μ := by
    have hcont : Continuous (fun y : CRHeisenberg n ↦
        r ^ (-(homogDim n : ℝ)) *
          (M⁻¹ * Real.exp (-(‖euclidCoords n (dilation r⁻¹ (y⁻¹ * x))‖ ^ 2)))) := by
      have harg_hg : Continuous (fun y : CRHeisenberg n ↦
          euclidCoords n (HomogeneousGroup.dilation r⁻¹ (y⁻¹ * x))) :=
        (euclidCoords n).continuous.comp
          ((HomogeneousGroup.dilationHomeomorph r⁻¹ (inv_pos.mpr hr_pos)).continuous.comp
            (continuous_inv.mul continuous_const))
      have harg : Continuous (fun y : CRHeisenberg n ↦
          euclidCoords n (dilation r⁻¹ (y⁻¹ * x))) := by
        convert harg_hg using 1
        ext y
        rw [homogeneousGroup_dilation_eq (inv_pos.mpr hr_pos).le]
      exact continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_norm.comp harg).pow 2).neg))
    exact (hcont.measurable.indicator hB₁_meas).aestronglyMeasurable
  have hf_int : Integrable f_real μ :=
    ((integrableOn_const hB₁_ne_top).integrable_indicator hB₁_meas).mono' hf_meas
      (Filter.Eventually.of_forall hf_le_const)
  have hconv_eq : distConv (toTemperedDistOfIntegrable g hg) φ hr_pos x =
      ((∫ y : CRHeisenberg n, f_real y ∂μ : ℝ) : ℂ) := by
    rw [distConv_toTemperedDistOfIntegrable]
    have hpt : (fun y : CRHeisenberg n ↦
        g y * (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
          schwartzEval φ (dilation r⁻¹ (y⁻¹ * x)))) = fun y ↦ (f_real y : ℂ) := by
      ext y
      by_cases hy : y ∈ B₁
      · simp [g, f_real, Set.indicator_of_mem hy, hφ_eval, Complex.ofReal_mul]
      · simp [g, f_real, Set.indicator_of_notMem hy]
    rw [hpt]
    exact Complex.ofRealCLM.integral_comp_comm hf_int
  let c_lo : ℝ := r ^ (-(homogDim n : ℝ)) * (M⁻¹ * Real.exp (-81))
  have hlo_int : Integrable (B₁.indicator (fun _ ↦ c_lo)) μ :=
    (integrableOn_const hB₁_ne_top).integrable_indicator hB₁_meas
  have hlo_le : ∀ y : CRHeisenberg n, B₁.indicator (fun _ ↦ c_lo) y ≤ f_real y := fun y ↦ by
    by_cases hy : y ∈ B₁
    · simp only [f_real, c_lo, Set.indicator_of_mem hy]
      have hy_lt : koranyiNorm y < 1 := by
        simpa [B₁, Metric.mem_ball, dist_one_right] using hy
      have hprod : koranyiNorm (y⁻¹ * x) ≤ 2 * r := by
        calc koranyiNorm (y⁻¹ * x)
            ≤ koranyiNorm y⁻¹ + koranyiNorm x := koranyiNorm_mul_le y⁻¹ x
          _ = koranyiNorm y + r := by rw [koranyiNorm_inv]
          _ ≤ 2 * r := by linarith
      have hdil : koranyiNorm (dilation r⁻¹ (y⁻¹ * x)) ≤ 2 := by
        rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr_pos)]
        calc r⁻¹ * koranyiNorm (y⁻¹ * x)
            ≤ r⁻¹ * (2 * r) := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hr_pos.le)
          _ = 2 := by field_simp [hr_pos.ne']
      have heuclid : ‖euclidCoords n (dilation r⁻¹ (y⁻¹ * x))‖ ≤ 9 := by
        have hnn : 0 ≤ 1 + koranyiNorm (dilation r⁻¹ (y⁻¹ * x)) :=
          by linarith [koranyiNorm_nonneg (dilation r⁻¹ (y⁻¹ * x))]
        calc ‖euclidCoords n (dilation r⁻¹ (y⁻¹ * x))‖
            ≤ (1 + koranyiNorm (dilation r⁻¹ (y⁻¹ * x))) ^ 2 :=
              norm_euclidCoords_le_sq_one_add_koranyiNorm _
          _ ≤ (1 + 2 : ℝ) ^ 2 := by gcongr
          _ = 9 := by norm_num
      have hsq : ‖euclidCoords n (dilation r⁻¹ (y⁻¹ * x))‖ ^ 2 ≤ 81 := by
        nlinarith [norm_nonneg (euclidCoords n (dilation r⁻¹ (y⁻¹ * x)))]
      have hexp_le : Real.exp (-81) ≤
          Real.exp (-(‖euclidCoords n (dilation r⁻¹ (y⁻¹ * x))‖ ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      gcongr
    · simp [f_real, Set.indicator_of_notMem hy]
  have hint_ge : c₀ * r ^ (-(homogDim n : ℝ)) ≤ ∫ y : CRHeisenberg n, f_real y ∂μ := by
    have hmono := integral_mono hlo_int hf_int hlo_le
    rw [integral_indicator_const c_lo hB₁_meas, smul_eq_mul, measureReal_def] at hmono
    refine le_trans ?_ hmono
    simp only [c₀, c_lo, V₁]
    linarith [show M⁻¹ * Real.exp (-81) * (μ B₁).toReal * r ^ (-(homogDim n : ℝ)) =
      (μ B₁).toReal * (r ^ (-(homogDim n : ℝ)) * (M⁻¹ * Real.exp (-81))) by ring]
  have hnorm_ge : c₀ * r ^ (-(homogDim n : ℝ)) ≤
      ‖distConv (toTemperedDistOfIntegrable g hg) φ hr_pos x‖ := by
    rw [hconv_eq, Complex.norm_real, Real.norm_eq_abs]
    exact hint_ge.trans (le_abs_self _)
  calc ENNReal.ofReal (c₀ * r ^ (-(homogDim n : ℝ)))
      ≤ ENNReal.ofReal ‖distConv (toTemperedDistOfIntegrable g hg) φ hr_pos x‖ :=
        ENNReal.ofReal_le_ofReal hnorm_ge
    _ = ‖distConv (toTemperedDistOfIntegrable g hg) φ hr_pos x‖ₑ := ofReal_norm _
    _ ≤ grandMaximalFn n N (toTemperedDistOfIntegrable g hg) x :=
        enorm_distConv_le_grandMaximalFn _ hφ_norm hr_pos x

/-- **Sharpness Counterexample (unmarked, standard Lean axioms)**: dropping the vanishing-moment
condition destroys $H^p(\mathbb{H}^n)$ membership for every `n : ℕ` and every `0 < p ≤ 1`.
Specifically, the indicator function of the unit Korányi ball `Metric.ball 1 1` (which is bounded
and compactly supported, but has strictly positive integral) does not belong to
`CRHeisenberg.MemHardySpace n p`. -/
theorem not_memHardySpace_indicator_ball (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ¬ MemHardySpace n p
      (toTemperedDistOfIntegrable
        (Set.indicator (Metric.ball (1 : CRHeisenberg n) 1) (fun _ ↦ (1 : ℂ)))
        (integrable_indicator_ball_one n)) := by
  intro hf
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  let Q : ℕ := homogDim n
  let B₁ : Set (CRHeisenberg n) := Metric.ball (1 : CRHeisenberg n) 1
  let T := toTemperedDistOfIntegrable
    (Set.indicator B₁ (fun _ ↦ (1 : ℂ))) (integrable_indicator_ball_one n)
  obtain ⟨c₀, hc₀_pos, hgm_ge⟩ := grandMaximalFn_indicator_ball_ge n N
  let V₁ : ℝ := (μ B₁).toReal
  have hV₁_pos : 0 < V₁ := haarMeasure_ball_one_toReal_pos zero_lt_one
  have hQ_ge2 : 2 ≤ Q := by simp only [Q, homogDim_def]; omega
  let A : ℕ → Set (CRHeisenberg n) := fun k ↦
    Metric.ball (1 : CRHeisenberg n) ((2 : ℝ) ^ (k + 2)) \
      Metric.ball (1 : CRHeisenberg n) ((2 : ℝ) ^ (k + 1))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hA_disj : Pairwise (Disjoint on A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact hxj.2 (Metric.ball_subset_ball hpow hxi.1)
    · have hpow : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (i + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact hxi.2 (Metric.ball_subset_ball hpow hxj.1)
  let c₁ : ℝ := c₀ ^ p * ((1 / 2 : ℝ) * V₁)
  have hc₁_pos : 0 < c₁ := by positivity
  have hA_int : ∀ k : ℕ,
      ENNReal.ofReal c₁ ≤ ∫⁻ x in A k, grandMaximalFn n N T x ^ p ∂μ := fun k ↦ by
    let Rk : ℝ := (2 : ℝ) ^ (k + 2)
    let rk : ℝ := (2 : ℝ) ^ (k + 1)
    have hRk_pos : 0 < Rk := by positivity
    have hrk_pos : 0 < rk := by positivity
    have hRk_ge1 : 1 ≤ Rk := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpt : ∀ x ∈ A k,
        ENNReal.ofReal (c₀ ^ p * Rk ^ (-(Q : ℝ) * p)) ≤ grandMaximalFn n N T x ^ p := by
      intro x hx
      have hx_ge : 2 ≤ koranyiNorm x := by
        have hnot : ¬ koranyiNorm x < rk := by
          simpa [Metric.mem_ball, dist_one_right] using hx.2
        have h2 : (2 : ℝ) ≤ rk := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hx_le : koranyiNorm x ≤ Rk := by
        have hlt : koranyiNorm x < Rk := by
          simpa [Metric.mem_ball, dist_one_right] using hx.1
        exact hlt.le
      have hpow_le : Rk ^ (-(Q : ℝ)) ≤ koranyiNorm x ^ (-(Q : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hx_le (neg_nonpos.mpr (Nat.cast_nonneg Q))
      have h1 : ENNReal.ofReal (c₀ * Rk ^ (-(Q : ℝ))) ≤ grandMaximalFn n N T x :=
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_le hc₀_pos.le)).trans
          (hgm_ge x hx_ge)
      have h2 := ENNReal.rpow_le_rpow h1 hp0.le
      rw [ENNReal.ofReal_rpow_of_pos (by positivity),
        Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg hRk_pos.le _),
        ← Real.rpow_mul hRk_pos.le] at h2
      exact h2
    have hμA_ge : ENNReal.ofReal ((1 / 2 : ℝ) * V₁ * Rk ^ Q) ≤ μ (A k) := by
      have hsub : Metric.ball (1 : CRHeisenberg n) rk ⊆ Metric.ball (1 : CRHeisenberg n) Rk :=
        Metric.ball_subset_ball (pow_le_pow_right₀ (by norm_num) (by omega))
      have hdiff : μ (A k) = μ (Metric.ball 1 Rk) - μ (Metric.ball 1 rk) :=
        measure_sdiff hsub Metric.isOpen_ball.measurableSet.nullMeasurableSet
          (haarMeasure_ball_one_ne_top hrk_pos)
      have hhalf : (1 / 2 : ℝ) ^ Q ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ Q
            ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) hQ_ge2
          _ ≤ 1 / 2 := by norm_num
      have hrk_eq : rk = (1 / 2 : ℝ) * Rk := by
        simp only [rk, Rk, pow_succ]
        ring
      have hvol_eq : μ (A k) = ENNReal.ofReal ((Rk ^ Q - rk ^ Q) * V₁) := by
        rw [hdiff, haarMeasure_ball 1 hRk_pos, haarMeasure_ball 1 hrk_pos,
          ← ENNReal.ofReal_toReal (haarMeasure_ball_one_ne_top (n := n) zero_lt_one),
          ← ENNReal.ofReal_mul (pow_nonneg hRk_pos.le _),
          ← ENNReal.ofReal_mul (pow_nonneg hrk_pos.le _),
          ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hrk_pos.le _) ENNReal.toReal_nonneg)]
        congr 1
        change Rk ^ Q * V₁ - rk ^ Q * V₁ = (Rk ^ Q - rk ^ Q) * V₁
        ring
      rw [hvol_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hrk_eq, mul_pow]
      have hfactor : (1 / 2 : ℝ) * Rk ^ Q ≤ Rk ^ Q - (1 / 2 : ℝ) ^ Q * Rk ^ Q := by
        nlinarith [pow_nonneg hRk_pos.le Q]
      nlinarith [hV₁_pos]
    have hconst_le : ∫⁻ _ in A k, ENNReal.ofReal (c₀ ^ p * Rk ^ (-(Q : ℝ) * p)) ∂μ ≤
        ∫⁻ x in A k, grandMaximalFn n N T x ^ p ∂μ :=
      setLIntegral_mono' (hA_meas k) hpt
    rw [setLIntegral_const] at hconst_le
    refine le_trans ?_ hconst_le
    calc ENNReal.ofReal c₁
        ≤ ENNReal.ofReal (c₀ ^ p * Rk ^ (-(Q : ℝ) * p)) *
            ENNReal.ofReal ((1 / 2 : ℝ) * V₁ * Rk ^ Q) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow_ge : 1 ≤ Rk ^ (-(Q : ℝ) * p) * Rk ^ (Q : ℝ) := by
            rw [← Real.rpow_add hRk_pos]
            refine Real.one_le_rpow hRk_ge1 ?_
            nlinarith [Nat.cast_nonneg (α := ℝ) Q]
          have hrpow_nat : Rk ^ Q = Rk ^ (Q : ℝ) := (Real.rpow_natCast Rk Q).symm
          rw [hrpow_nat]
          have hrew : c₀ ^ p * Rk ^ (-(Q : ℝ) * p) * ((1 / 2 : ℝ) * V₁ * Rk ^ (Q : ℝ)) =
              c₁ * (Rk ^ (-(Q : ℝ) * p) * Rk ^ (Q : ℝ)) := by
            simp only [c₁]; ring
          rw [hrew]
          nlinarith [hc₁_pos]
      _ ≤ ENNReal.ofReal (c₀ ^ p * Rk ^ (-(Q : ℝ) * p)) * μ (A k) := by
          gcongr
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ x : CRHeisenberg n, grandMaximalFn n N T x ^ p ∂μ := by
    calc (⊤ : ℝ≥0∞)
        = ∑' _ : ℕ, ENNReal.ofReal c₁ :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc₁_pos).ne').symm
      _ ≤ ∑' k : ℕ, ∫⁻ x in A k, grandMaximalFn n N T x ^ p ∂μ :=
          tsum_le_tsum hA_int
      _ = ∫⁻ x in ⋃ k : ℕ, A k, grandMaximalFn n N T x ^ p ∂μ :=
          (lintegral_iUnion hA_meas hA_disj _).symm
      _ ≤ ∫⁻ x : CRHeisenberg n, grandMaximalFn n N T x ^ p ∂μ :=
          setLIntegral_le_lintegral _ _
  exact hf.lintegral_ne_top (top_le_iff.mp htop)

end Sharpness

end PaperLib.CRHeisenberg
