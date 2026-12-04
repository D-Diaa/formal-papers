module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Bernstein–Zelevinsky Segments, Monodromy-Killed Local Euler Factors, and Purity

This module develops the local combinatorics, linear-algebraic Weil–Deligne operator models,
and archimedean norm-purity theorems underlying local-global Galois compatibility at ramified
split places in the Harris–Taylor, Shin, and Caraiani framework, proved unconditionally under
standard Lean axioms.

Given an irreducible smooth representation $\pi_v$ of $\mathrm{GL}_n(F_v)$ over a non-archimedean
local field $F_v$ with residue cardinality $q > 1$, the Bernstein–Zelevinsky classification
parametrizes $\pi_v$ via a multi-segment partition $\sum_a m_a = n$ into generalized Steinberg
blocks $\mathrm{Sp}_{m_a}(\gamma_a)$. Under the unnormalized arithmetic Harris–Taylor shift by
$q^{(n-1)/2}$, the $j$-th Frobenius eigenvalue ($0 \le j < m_a$) of $\mathrm{Sp}_{m_a}(\gamma_a)$
carries integer Deligne weight
$$w_j = (n - 1) + (2j - (m_a - 1)) = n - m_a + 2j,$$
with nilpotent monodromy $N$ lowering weight by $2$ and annihilating precisely the $j = 0$ line of
weight $n - m_a$.

## Main declarations
* `ZelevinskySegment` and `ZelevinskyBlock`: single-segment and shared-place segment carriers
  encoding positive length $m \ge 1$ and nonzero complex base parameter $\gamma \neq 0$.
* `monodromyIndex` and `arithWeight`: centered monodromy grading $2j - (m - 1)$ and integer
  Harris–Taylor Deligne weight $n - m + 2j$.
* `centeredEigenvalue`, `arithEigenvalue`, and `kerNEigenvalue`: unitary-centered eigenvalues,
  Harris–Taylor shifted Frobenius eigenvalues, and the $j = 0$ eigenvalue on $\ker N$.
* `frobMatrix`, `frobInvMatrix`, and `monodromyMatrix`: explicit $\mathbb{C}$-linear matrix models
  realizing $N F = q F N$, $F^{-1} N = q N F^{-1}$, $N^m = 0$, $N^{m-1} \neq 0$, and
  $\ker N = \mathbb{C} e_0$.
* `ZelevinskyDecomposition`, `semisimplifiedTrace`, `invEulerKerNPoly`, and `invEulerKerN`:
  rank-$n$ multi-segment partitions, semisimplified Frobenius traces, and $\ker N$ local Euler
  factors.
* `monodromyWeightPure_iff_tempered`: Caraiani's monodromy-weight purity criterion characterizing
  weight purity on every graded piece by temperedness $\|\gamma_a\| = 1$.
* `shatterDecomposition` and concrete rank-$2$ Tate-curve and rank-$3$ $(2, 1)$ witnesses proving
  that semisimplified traces cannot detect ramification whereas monodromy-weight purity forces
  $N \neq 0$.

## Source correspondence
* A. V. Zelevinsky, *Induced representations of reductive $\mathfrak{p}$-adic groups. II*,
  Ann. Sci. École Norm. Sup. (4) **13** (1980), 165–210 (`sec:ag05-htb-main`).
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies **151**, Princeton University Press (2001), Chapters I and VII.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173** (2011), 1645–1741, Section 5.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), 2311–2413, Sections 2.2–2.3 and 4–7.
-/

@[expose] public section
namespace GaloisRepresentations.SplitPlaceCompatibility.HarrisTaylorBridge
open scoped BigOperators Polynomial Matrix

/-! ### Section 1: Bernstein–Zelevinsky Segments and Monodromy-Graded Weights -/

/-- A Bernstein–Zelevinsky segment $\mathrm{Sp}_m(\gamma)$ at a split non-archimedean local place
with residue cardinality $q > 1$, segment length $m \ge 1$, and nonzero base Frobenius parameter
$\gamma \in \mathbb{C}^\times$. -/
@[ext]
structure ZelevinskySegment where
  /-- Length $m \ge 1$ of the generalized Steinberg segment. -/
  len : ℕ
  /-- Nonzero complex base Frobenius parameter at the center of the segment. -/
  γ : ℂ
  /-- Residue field cardinality $q > 1$ of the underlying local place. -/
  q : ℝ
  /-- Every Bernstein–Zelevinsky segment has length at least $1$. -/
  len_pos : 1 ≤ len
  /-- The complex base Frobenius parameter is invertible. -/
  γ_ne_zero : γ ≠ 0
  /-- The residue cardinality strictly exceeds $1$. -/
  one_lt_q : 1 < q

/-- A Bernstein–Zelevinsky segment block $(m, \gamma)$ over a fixed local place, bundling a
positive segment length $m \ge 1$ and an invertible base Frobenius parameter $\gamma \neq 0$ so
that multi-segment decompositions share a single ambient residue cardinality $q$. -/
@[ext]
structure ZelevinskyBlock where
  /-- Length $m \ge 1$ of the segment block. -/
  len : ℕ
  /-- Nonzero complex base Frobenius parameter of the block. -/
  γ : ℂ
  /-- Segment length is strictly positive. -/
  len_pos : 1 ≤ len
  /-- Base Frobenius parameter is nonzero. -/
  γ_ne_zero : γ ≠ 0

/-- Underlying place-independent block $(m, \gamma)$ of a `ZelevinskySegment`. -/
def ZelevinskySegment.toBlock (seg : ZelevinskySegment) : ZelevinskyBlock :=
  ⟨seg.len, seg.γ, seg.len_pos, seg.γ_ne_zero⟩
/-- Definitional unfolding of `ZelevinskySegment.toBlock`. -/
lemma ZelevinskySegment.toBlock_def (seg : ZelevinskySegment) :
    seg.toBlock = ⟨seg.len, seg.γ, seg.len_pos, seg.γ_ne_zero⟩ := rfl
/-- Length of `seg.toBlock` agrees with `seg.len`. -/
@[simp] lemma ZelevinskySegment.toBlock_len (seg : ZelevinskySegment) :
    seg.toBlock.len = seg.len := rfl
/-- Base parameter of `seg.toBlock` agrees with `seg.γ`. -/
@[simp] lemma ZelevinskySegment.toBlock_γ (seg : ZelevinskySegment) :
    seg.toBlock.γ = seg.γ := rfl

/-- Promotes a `ZelevinskyBlock` to a `ZelevinskySegment` at residue cardinality $q > 1$. -/
def ZelevinskyBlock.toSegment (b : ZelevinskyBlock) (q : ℝ) (hq : 1 < q) : ZelevinskySegment :=
  ⟨b.len, b.γ, q, b.len_pos, b.γ_ne_zero, hq⟩
/-- Definitional unfolding of `ZelevinskyBlock.toSegment`. -/
lemma ZelevinskyBlock.toSegment_def (b : ZelevinskyBlock) (q : ℝ) (hq : 1 < q) :
    b.toSegment q hq = ⟨b.len, b.γ, q, b.len_pos, b.γ_ne_zero, hq⟩ := rfl
/-- Forgetting the residue cardinality of `b.toSegment q hq` recovers `b`. -/
@[simp] lemma ZelevinskyBlock.toSegment_toBlock (b : ZelevinskyBlock) (q : ℝ) (hq : 1 < q) :
    (b.toSegment q hq).toBlock = b := rfl
/-- Residue cardinality of any `ZelevinskySegment` is strictly positive. -/
lemma ZelevinskySegment.q_pos (seg : ZelevinskySegment) : 0 < seg.q :=
  lt_trans zero_lt_one seg.one_lt_q

/-- Contragredient block $(m, \gamma^{-1})$ associated with a segment block $(m, \gamma)$. -/
noncomputable def ZelevinskyBlock.dual (b : ZelevinskyBlock) : ZelevinskyBlock :=
  ⟨b.len, b.γ⁻¹, b.len_pos, inv_ne_zero b.γ_ne_zero⟩
/-- Definitional unfolding of `ZelevinskyBlock.dual`. -/
lemma ZelevinskyBlock.dual_def (b : ZelevinskyBlock) :
    b.dual = ⟨b.len, b.γ⁻¹, b.len_pos, inv_ne_zero b.γ_ne_zero⟩ := rfl
/-- Contragredient duality preserves segment length. -/
@[simp] lemma ZelevinskyBlock.dual_len (b : ZelevinskyBlock) : b.dual.len = b.len := rfl
/-- Contragredient duality inverts the base Frobenius parameter. -/
@[simp] lemma ZelevinskyBlock.dual_γ (b : ZelevinskyBlock) : b.dual.γ = b.γ⁻¹ := rfl
/-- Contragredient duality on `ZelevinskyBlock` is an involution. -/
@[simp] lemma ZelevinskyBlock.dual_dual (b : ZelevinskyBlock) : b.dual.dual = b := by
  ext
  · rfl
  · exact inv_inv b.γ

/-- Centered monodromy grading index $k_j = 2j - (m - 1) \in \mathbb{Z}$ of the $j$-th constituent
($0 \le j < m$) in a length-$m$ Zelevinsky segment, indexing $\mathrm{Gr}^W_{k_j}$. -/
def monodromyIndex (m : ℕ) (j : Fin m) : ℤ := 2 * (j : ℤ) - ((m : ℤ) - 1)
/-- Definitional unfolding of `monodromyIndex`. -/
lemma monodromyIndex_def (m : ℕ) (j : Fin m) :
    monodromyIndex m j = 2 * (j : ℤ) - ((m : ℤ) - 1) := rfl
/-- In a length-$1$ unramified segment, the unique monodromy grading index vanishes. -/
@[simp] lemma monodromyIndex_one (j : Fin 1) : monodromyIndex 1 j = 0 := by simp [monodromyIndex]
/-- Order-reversing involution `Fin.rev` negates the centered monodromy index. -/
lemma monodromyIndex_rev (m : ℕ) (j : Fin m) :
    monodromyIndex m j.rev = -monodromyIndex m j := by
  simp only [monodromyIndex, Fin.val_rev]
  have hle : (j : ℕ) + 1 ≤ m := j.isLt
  omega
/-- Every monodromy grading index in a length-$m$ segment lies in $[-(m - 1), m - 1]$. -/
lemma monodromyIndex_bounds {m : ℕ} (j : Fin m) :
    -((m : ℤ) - 1) ≤ monodromyIndex m j ∧ monodromyIndex m j ≤ (m : ℤ) - 1 := by
  have hj : (j : ℕ) < m := j.isLt
  simp only [monodromyIndex]
  omega
/-- The centered monodromy index is strictly increasing with step $2$ along `Fin m`. -/
lemma monodromyIndex_strictMono (m : ℕ) : StrictMono (monodromyIndex m) := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := hij
  simp only [monodromyIndex]
  omega
/-- The sum of centered monodromy grading indices across any segment vanishes identically. -/
theorem sum_monodromyIndex_eq_zero (m : ℕ) : ∑ j : Fin m, monodromyIndex m j = 0 := by
  have hrev : ∑ j : Fin m, monodromyIndex m j = ∑ j : Fin m, monodromyIndex m j.rev :=
    (Equiv.sum_comp Fin.revPerm (fun j ↦ monodromyIndex m j)).symm
  have hneg : ∑ j : Fin m, monodromyIndex m j.rev = -∑ j : Fin m, monodromyIndex m j := by
    simp [monodromyIndex_rev, Finset.sum_neg_distrib]
  linarith

/-- Integer Deligne weight $w_j = (n - 1) + k_j$ of the $j$-th Frobenius eigenvalue in a length-$m$
segment embedded in ambient rank $n$ under the Harris–Taylor arithmetic shift $q^{(n-1)/2}$. -/
def arithWeight (n m : ℕ) (j : Fin m) : ℤ := ((n : ℤ) - 1) + monodromyIndex m j
/-- Definitional unfolding of `arithWeight`. -/
lemma arithWeight_def (n m : ℕ) (j : Fin m) :
    arithWeight n m j = ((n : ℤ) - 1) + monodromyIndex m j := rfl
/-- Exact integer simplification $w_j = n - m + 2j$ for the Harris–Taylor shifted weight, showing
that half-integer shifts combine to an integer Deligne weight $w_j \in \mathbb{Z}$. -/
@[simp] theorem arithWeight_eq (n m : ℕ) (j : Fin m) :
    arithWeight n m j = (n : ℤ) - (m : ℤ) + 2 * (j : ℤ) := by
  simp only [arithWeight, monodromyIndex]
  ring
/-- On the bottom $j = 0$ constituent ($\ker N$), the Deligne weight equals $n - m$. -/
lemma arithWeight_zero_index (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    arithWeight n m ⟨0, hm⟩ = (n : ℤ) - (m : ℤ) := by simp
/-- On the top $j = m - 1$ constituent, the Deligne weight equals $n + m - 2$. -/
lemma arithWeight_top_index (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    arithWeight n m ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = (n : ℤ) + (m : ℤ) - 2 := by
  simp only [arithWeight_eq]
  omega
/-- Reversing the segment index reflects Deligne weights symmetrically around $n - 1$:
$w_j + w_{\mathrm{rev}(j)} = 2(n - 1)$. -/
theorem arithWeight_add_rev (n m : ℕ) (j : Fin m) :
    arithWeight n m j + arithWeight n m j.rev = 2 * ((n : ℤ) - 1) := by
  simp only [arithWeight, monodromyIndex_rev]
  ring
/-- Whenever $m \le n$, every Deligne weight $w_j$ lies in $[0, 2(n - 1)]$. -/
theorem arithWeight_bounds_of_le {n m : ℕ} (hmn : m ≤ n) (j : Fin m) :
    0 ≤ arithWeight n m j ∧ arithWeight n m j ≤ 2 * ((n : ℤ) - 1) := by
  have hj : (j : ℕ) < m := j.isLt
  simp only [arithWeight_eq]
  omega
/-- Average Deligne weight identity: summing $w_j$ over $j \in \mathrm{Fin}\, m$ yields
$m(n - 1)$. -/
theorem sum_arithWeight (n m : ℕ) :
    ∑ j : Fin m, arithWeight n m j = (m : ℤ) * ((n : ℤ) - 1) := by
  simp only [arithWeight, Finset.sum_add_distrib, sum_monodromyIndex_eq_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Section 2: Centered vs Harris–Taylor Shifted Frobenius Eigenvalues -/

private lemma rpow_eq_one_iff_of_one_lt {q x : ℝ} (hq : 1 < q) : q ^ x = 1 ↔ x = 0 := by
  constructor
  · intro hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have h1 : q ^ x < q ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq hlt
      rw [Real.rpow_zero] at h1
      linarith
    · rfl
    · have h1 : q ^ (0 : ℝ) < q ^ x := Real.rpow_lt_rpow_of_exponent_lt hq hgt
      rw [Real.rpow_zero] at h1
      linarith
  · rintro rfl
    exact Real.rpow_zero q

/-- Unitary-centered eigenvalue $q^{(2j - (m - 1))/2} \gamma$ of the $j$-th constituent in a
length-$m$ Bernstein–Zelevinsky segment prior to ambient Harris–Taylor twisting. -/
noncomputable def centeredEigenvalue (q : ℝ) (m : ℕ) (γ : ℂ) (j : Fin m) : ℂ :=
  ((q ^ ((monodromyIndex m j : ℝ) / 2) : ℝ) : ℂ) * γ
/-- Definitional unfolding of `centeredEigenvalue`. -/
lemma centeredEigenvalue_def (q : ℝ) (m : ℕ) (γ : ℂ) (j : Fin m) :
    centeredEigenvalue q m γ j = ((q ^ ((monodromyIndex m j : ℝ) / 2) : ℝ) : ℂ) * γ := rfl
/-- In a length-$1$ segment, the unique centered eigenvalue equals $\gamma$. -/
@[simp] lemma centeredEigenvalue_len_one (q : ℝ) (γ : ℂ) (j : Fin 1) :
    centeredEigenvalue q 1 γ j = γ := by simp [centeredEigenvalue]
/-- Bottom ($j = 0$) centered eigenvalue of a length-$2$ segment equals $q^{-1/2}\gamma$. -/
lemma centeredEigenvalue_len_two_zero (q : ℝ) (γ : ℂ) :
    centeredEigenvalue q 2 γ 0 = ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * γ := by
  simp only [centeredEigenvalue, monodromyIndex, Fin.val_zero]
  norm_num
/-- Top ($j = 1$) centered eigenvalue of a length-$2$ segment equals $q^{1/2}\gamma$. -/
lemma centeredEigenvalue_len_two_one (q : ℝ) (γ : ℂ) :
    centeredEigenvalue q 2 γ 1 = ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * γ := by
  simp only [centeredEigenvalue, monodromyIndex, Fin.val_one]
  norm_num
/-- Complex norm of the $j$-th centered eigenvalue for $q > 0$. -/
lemma norm_centeredEigenvalue {q : ℝ} (hq : 0 < q) (m : ℕ) (γ : ℂ) (j : Fin m) :
    ‖centeredEigenvalue q m γ j‖ = q ^ ((monodromyIndex m j : ℝ) / 2) * ‖γ‖ := by
  have hrpos : 0 < q ^ ((monodromyIndex m j : ℝ) / 2) := Real.rpow_pos_of_pos hq _
  rw [centeredEigenvalue, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
/-- Every centered eigenvalue in a segment with $q > 0$ and $\gamma \neq 0$ is nonzero. -/
lemma centeredEigenvalue_ne_zero {q : ℝ} (hq : 0 < q) (m : ℕ) {γ : ℂ} (hγ : γ ≠ 0) (j : Fin m) :
    centeredEigenvalue q m γ j ≠ 0 := by
  have hrpos : 0 < q ^ ((monodromyIndex m j : ℝ) / 2) := Real.rpow_pos_of_pos hq _
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne') hγ

/-- Central character identity: the product of the $m$ centered eigenvalues across a length-$m$
segment equals $\gamma^m$. -/
theorem prod_centeredEigenvalue {q : ℝ} (hq : 0 < q) (m : ℕ) (γ : ℂ) :
    ∏ j : Fin m, centeredEigenvalue q m γ j = γ ^ m := by
  simp only [centeredEigenvalue, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hprod : (∏ j : Fin m, ((q ^ ((monodromyIndex m j : ℝ) / 2) : ℝ) : ℂ)) =
      (((∏ j : Fin m, q ^ ((monodromyIndex m j : ℝ) / 2) : ℝ) : ℂ)) := by simp
  rw [hprod, ← Real.rpow_sum_of_pos hq]
  have hsum : (∑ j : Fin m, (monodromyIndex m j : ℝ) / 2) = 0 := by
    have hmul : (∑ j : Fin m, (monodromyIndex m j : ℝ) / 2) =
        (∑ j : Fin m, (monodromyIndex m j : ℝ)) * (2 : ℝ)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hz : (∑ j : Fin m, (monodromyIndex m j : ℝ)) =
        ((∑ j : Fin m, monodromyIndex m j : ℤ) : ℝ) := by simp
    rw [hmul, hz, sum_monodromyIndex_eq_zero]
    simp
  rw [hsum, Real.rpow_zero, Complex.ofReal_one, one_mul]
/-- Harris–Taylor arithmetically shifted Frobenius eigenvalue
$\beta_j = q^{(n - m + 2j)/2} \gamma$ of the $j$-th constituent of block $b$ in ambient rank $n$. -/
noncomputable def arithEigenvalue (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) (j : Fin b.len) : ℂ :=
  ((q ^ ((arithWeight n b.len j : ℝ) / 2) : ℝ) : ℂ) * b.γ
/-- Definitional unfolding of `arithEigenvalue`. -/
lemma arithEigenvalue_def (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) (j : Fin b.len) :
    arithEigenvalue q n b j = ((q ^ ((arithWeight n b.len j : ℝ) / 2) : ℝ) : ℂ) * b.γ := rfl
/-- Harris–Taylor shifted Frobenius eigenvalue of a `ZelevinskySegment` in ambient rank $n$. -/
noncomputable def ZelevinskySegment.eigenvalue
    (seg : ZelevinskySegment) (n : ℕ) (j : Fin seg.len) : ℂ :=
  arithEigenvalue seg.q n seg.toBlock j
/-- Definitional unfolding of `ZelevinskySegment.eigenvalue`. -/
lemma ZelevinskySegment.eigenvalue_def (seg : ZelevinskySegment) (n : ℕ) (j : Fin seg.len) :
    seg.eigenvalue n j = arithEigenvalue seg.q n seg.toBlock j := rfl
/-- Factorizes the Harris–Taylor shifted eigenvalue into the global half-twist $q^{(n-1)/2}$ times
the unitary-centered segment eigenvalue. -/
theorem arithEigenvalue_eq_shift_mul_centered {q : ℝ} (hq : 0 < q) (n : ℕ) (b : ZelevinskyBlock)
    (j : Fin b.len) :
    arithEigenvalue q n b j =
      ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * centeredEigenvalue q b.len b.γ j := by
  simp only [arithEigenvalue, centeredEigenvalue, arithWeight]
  have hexp : ((((n : ℤ) - 1 + monodromyIndex b.len j : ℤ) : ℝ) / 2) =
      (((n : ℝ) - 1) / 2) + ((monodromyIndex b.len j : ℝ) / 2) := by
    push_cast
    ring
  rw [hexp, Real.rpow_add hq, Complex.ofReal_mul, mul_assoc]
/-- Complex norm of the $j$-th Harris–Taylor Frobenius eigenvalue for $q > 0$. -/
theorem norm_arithEigenvalue {q : ℝ} (hq : 0 < q) (n : ℕ) (b : ZelevinskyBlock) (j : Fin b.len) :
    ‖arithEigenvalue q n b j‖ =
      q ^ (((n : ℝ) - (b.len : ℝ) + 2 * (j : ℝ)) / 2) * ‖b.γ‖ := by
  have hw : (arithWeight n b.len j : ℝ) = (n : ℝ) - (b.len : ℝ) + 2 * (j : ℝ) := by
    rw [arithWeight_eq]
    push_cast
    ring
  have hrpos : 0 < q ^ ((arithWeight n b.len j : ℝ) / 2) := Real.rpow_pos_of_pos hq _
  rw [arithEigenvalue, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hw]
/-- Frobenius eigenvalue $q^{(n - m)/2}\gamma$ carried by the $1$-dimensional monodromy-invariant
line $\ker N$ ($j = 0$, Deligne weight $n - m$) of segment block $b$ in ambient rank $n$. -/
noncomputable def kerNEigenvalue (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) : ℂ :=
  ((q ^ (((n : ℝ) - (b.len : ℝ)) / 2) : ℝ) : ℂ) * b.γ
/-- Definitional unfolding of `kerNEigenvalue`. -/
lemma kerNEigenvalue_def (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) :
    kerNEigenvalue q n b = ((q ^ (((n : ℝ) - (b.len : ℝ)) / 2) : ℝ) : ℂ) * b.γ := rfl
/-- The $j = 0$ Frobenius eigenvalue of any block coincides identically with `kerNEigenvalue`. -/
@[simp] theorem arithEigenvalue_zero_eq_kerNEigenvalue (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) :
    arithEigenvalue q n b ⟨0, b.len_pos⟩ = kerNEigenvalue q n b := by
  simp [arithEigenvalue, kerNEigenvalue]
/-- Every $\ker N$ Frobenius eigenvalue is nonzero when $q > 0$. -/
lemma kerNEigenvalue_ne_zero {q : ℝ} (hq : 0 < q) (n : ℕ) (b : ZelevinskyBlock) :
    kerNEigenvalue q n b ≠ 0 := by
  have hrpos : 0 < q ^ (((n : ℝ) - (b.len : ℝ)) / 2) := Real.rpow_pos_of_pos hq _
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne') b.γ_ne_zero
/-- Every Harris–Taylor Frobenius eigenvalue is nonzero when $q > 0$. -/
lemma arithEigenvalue_ne_zero {q : ℝ} (hq : 0 < q) (n : ℕ) (b : ZelevinskyBlock) (j : Fin b.len) :
    arithEigenvalue q n b j ≠ 0 := by
  have hrpos : 0 < q ^ ((arithWeight n b.len j : ℝ) / 2) := Real.rpow_pos_of_pos hq _
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne') b.γ_ne_zero

/-- Geometric progression law along a segment: $\beta_j = q^j \beta_0$ for all
$j \in \mathrm{Fin}\, m$. -/
theorem arithEigenvalue_eq_q_pow_mul_kerNEigenvalue {q : ℝ} (hq : 0 < q) (n : ℕ)
    (b : ZelevinskyBlock) (j : Fin b.len) :
    arithEigenvalue q n b j = (q : ℂ) ^ (j : ℕ) * kerNEigenvalue q n b := by
  simp only [arithEigenvalue, kerNEigenvalue, arithWeight_eq]
  have hexp : ((((n : ℤ) - (b.len : ℤ) + 2 * (j : ℤ) : ℤ) : ℝ) / 2) =
      ((j : ℕ) : ℝ) + (((n : ℝ) - (b.len : ℝ)) / 2) := by
    push_cast
    ring
  rw [hexp, Real.rpow_add hq, Real.rpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
/-- Poincaré / Tate-twist contragredient pairing identity: pairing the $j$-th eigenvalue of the
dual block $b^\vee$ with the reversed-index eigenvalue of $b$ yields $q^{n-1}$. -/
theorem arithEigenvalue_dual_mul_rev {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n)
    (b : ZelevinskyBlock) (j : Fin b.len) :
    arithEigenvalue q n b.dual j * arithEigenvalue q n b j.rev = (q : ℂ) ^ (n - 1) := by
  simp only [arithEigenvalue, ZelevinskyBlock.dual_len, ZelevinskyBlock.dual_γ]
  have hmul :
      (((q ^ ((arithWeight n b.len j : ℝ) / 2) : ℝ) : ℂ) * b.γ⁻¹) *
        (((q ^ ((arithWeight n b.len j.rev : ℝ) / 2) : ℝ) : ℂ) * b.γ) =
      (((q ^ ((arithWeight n b.len j : ℝ) / 2) *
        q ^ ((arithWeight n b.len j.rev : ℝ) / 2) : ℝ) : ℂ)) * (b.γ⁻¹ * b.γ) := by
    push_cast
    ring
  rw [hmul, inv_mul_cancel₀ b.γ_ne_zero, mul_one, ← Real.rpow_add hq]
  have hsum : (arithWeight n b.len j : ℝ) / 2 + (arithWeight n b.len j.rev : ℝ) / 2 =
      ((n - 1 : ℕ) : ℝ) := by
    have hw := congrArg (fun z : ℤ ↦ (z : ℝ)) (arithWeight_add_rev n b.len j)
    push_cast at hw
    have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    linarith
  rw [hsum, Real.rpow_natCast, Complex.ofReal_pow]

/-! ### Section 3: Explicit Weil–Deligne Operator Realization on $\mathbb{C}^m$ -/

/-- Diagonal geometric Frobenius matrix $F = \mathrm{diag}(\beta_0, \dots, \beta_{m-1})$ on
$\mathbb{C}^m$ for a Bernstein–Zelevinsky block $b$ in ambient rank $n$. -/
noncomputable def frobMatrix (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) :
    Matrix (Fin b.len) (Fin b.len) ℂ :=
  Matrix.diagonal (arithEigenvalue q n b)
/-- Definitional unfolding of `frobMatrix`. -/
lemma frobMatrix_def (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) :
    frobMatrix q n b = Matrix.diagonal (arithEigenvalue q n b) := rfl
/-- Arithmetic Frobenius matrix $\Phi_{\mathrm{arith}} = F^{-1} =
\mathrm{diag}(\beta_0^{-1}, \dots, \beta_{m-1}^{-1})$ on $\mathbb{C}^m$. -/
noncomputable def frobInvMatrix (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) :
    Matrix (Fin b.len) (Fin b.len) ℂ :=
  Matrix.diagonal (fun j ↦ (arithEigenvalue q n b j)⁻¹)
/-- Definitional unfolding of `frobInvMatrix`. -/
lemma frobInvMatrix_def (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) :
    frobInvMatrix q n b = Matrix.diagonal (fun j ↦ (arithEigenvalue q n b j)⁻¹) := rfl
/-- `frobMatrix` and `frobInvMatrix` are matrix inverses whenever $q > 0$. -/
theorem frobMatrix_mul_frobInvMatrix {q : ℝ} (hq : 0 < q) (n : ℕ) (b : ZelevinskyBlock) :
    frobMatrix q n b * frobInvMatrix q n b = 1 := by
  rw [frobMatrix, frobInvMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (arithEigenvalue_ne_zero hq n b i)]
  · simp [hij]

/-- Nilpotent Weil–Deligne monodromy matrix $N \in \mathrm{Mat}_m(\mathbb{C})$ with superdiagonal
ones ($N e_{j+1} = e_j$, $N e_0 = 0$), lowering Deligne weight by $2$ along the segment. -/
def monodromyMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j : Fin m ↦ if (i : ℕ) + 1 = (j : ℕ) then (1 : ℂ) else 0
/-- Definitional unfolding of `monodromyMatrix`. -/
lemma monodromyMatrix_def (m : ℕ) :
    monodromyMatrix m =
      Matrix.of (fun i j : Fin m ↦ if (i : ℕ) + 1 = (j : ℕ) then (1 : ℂ) else 0) := rfl
/-- Entrywise evaluation of `monodromyMatrix`. -/
@[simp] lemma monodromyMatrix_apply (m : ℕ) (i j : Fin m) :
    monodromyMatrix m i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl

/-- Exact Weil–Deligne commutation relation for geometric Frobenius $F$: $N F = q F N$. -/
theorem monodromyMatrix_mul_frobMatrix {q : ℝ} (hq : 0 < q) (n : ℕ) (b : ZelevinskyBlock) :
    monodromyMatrix b.len * frobMatrix q n b =
      (q : ℂ) • (frobMatrix q n b * monodromyMatrix b.len) := by
  ext i j
  simp only [frobMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    monodromyMatrix_apply, smul_eq_mul]
  split_ifs with hij
  · rw [one_mul, mul_one, arithEigenvalue_eq_q_pow_mul_kerNEigenvalue hq n b j,
      arithEigenvalue_eq_q_pow_mul_kerNEigenvalue hq n b i, ← hij, pow_succ']
    ring
  · ring
/-- Dual Weil–Deligne commutation relation for arithmetic Frobenius
$\Phi_{\mathrm{arith}} = F^{-1}$: $\Phi_{\mathrm{arith}} N = q N \Phi_{\mathrm{arith}}$. -/
theorem frobInvMatrix_mul_monodromyMatrix {q : ℝ} (hq : 0 < q) (n : ℕ) (b : ZelevinskyBlock) :
    frobInvMatrix q n b * monodromyMatrix b.len =
      (q : ℂ) • (monodromyMatrix b.len * frobInvMatrix q n b) := by
  ext i j
  simp only [frobInvMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    monodromyMatrix_apply, smul_eq_mul]
  split_ifs with hij
  · rw [mul_one, one_mul, arithEigenvalue_eq_q_pow_mul_kerNEigenvalue hq n b j,
      arithEigenvalue_eq_q_pow_mul_kerNEigenvalue hq n b i, ← hij, pow_succ']
    have hqne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hkne : kerNEigenvalue q n b ≠ 0 := kerNEigenvalue_ne_zero hq n b
    field_simp [hqne, hkne]
  · ring
/-- Formula for all powers $(N^k)_{i, j}$ of the segment monodromy matrix: $(N^k)_{i,j} = 1$ if
$i + k = j$, and $0$ otherwise. -/
theorem monodromyMatrix_pow_apply (m k : ℕ) (i j : Fin m) :
    (monodromyMatrix m ^ k) i j = if (i : ℕ) + k = (j : ℕ) then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Nat.add_zero, Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, monodromyMatrix_apply]
    by_cases h : (i : ℕ) + (k + 1) = (j : ℕ)
    · have hik : (i : ℕ) + k < m := by omega
      let idx : Fin m := ⟨(i : ℕ) + k, hik⟩
      rw [Finset.sum_eq_single idx]
      · have h1 : (i : ℕ) + k = (idx : ℕ) := rfl
        have h2 : (idx : ℕ) + 1 = (j : ℕ) := by omega
        simp [h, h1, h2]
      · intro x _ hxne
        have hxval : (x : ℕ) ≠ (i : ℕ) + k := fun heq ↦ hxne (Fin.ext heq)
        have hxval' : ¬ ((i : ℕ) + k = (x : ℕ)) := fun heq ↦ hxval heq.symm
        simp [hxval']
      · intro Habs
        exact absurd (Finset.mem_univ idx) Habs
    · simp only [h, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x _
      by_cases h1 : (i : ℕ) + k = (x : ℕ)
      · have h2 : ¬ ((x : ℕ) + 1 = (j : ℕ)) := by omega
        simp [h1, h2]
      · simp [h1]

/-- Exact nilpotency $N^m = 0$ of the length-$m$ segment monodromy operator. -/
theorem monodromyMatrix_pow_len_eq_zero (m : ℕ) : monodromyMatrix m ^ m = 0 := by
  ext i j
  rw [monodromyMatrix_pow_apply, Matrix.zero_apply]
  have hj : (j : ℕ) < m := j.isLt
  have hne : ¬ ((i : ℕ) + m = (j : ℕ)) := by omega
  simp [hne]
/-- Sharpness of the nilpotency index (Deligne–Caraiani isomorphism $N^{m-1} : \mathrm{Gr}^W_{m-1}
\xrightarrow{\sim} \mathrm{Gr}^W_{-(m-1)}$): for $m \ge 1$, $N^{m-1} \neq 0$. -/
theorem monodromyMatrix_pow_pred_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    monodromyMatrix m ^ (m - 1) ≠ 0 := by
  intro hzero
  have h := congrFun (congrFun hzero ⟨0, hm⟩) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  simp [monodromyMatrix_pow_apply] at h
/-- The segment monodromy operator $N$ vanishes if and only if $m = 1$. -/
theorem monodromyMatrix_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) : monodromyMatrix m = 0 ↔ m = 1 := by
  constructor
  · intro hzero
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    have hentry := congrFun (congrFun hzero ⟨0, hm⟩) ⟨1, hm2⟩
    simp at hentry
  · rintro rfl
    ext i j
    simp

/-- Exact kernel characterization $\ker N = \mathbb{C} e_0$: a vector $v \in \mathbb{C}^m$ lies in
$\ker N$ if and only if all coordinates $v_j$ with $j \neq 0$ vanish. -/
theorem monodromyMatrix_mulVec_eq_zero_iff {m : ℕ} (v : Fin m → ℂ) :
    monodromyMatrix m *ᵥ v = 0 ↔ ∀ j : Fin m, (j : ℕ) ≠ 0 → v j = 0 := by
  constructor
  · intro hv j hj
    have hjpos : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero hj
    let i : Fin m := ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have row_eq := congrFun hv i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single j] at row_eq
    · have hij : (i : ℕ) + 1 = (j : ℕ) := Nat.sub_add_cancel hjpos
      simpa [monodromyMatrix_apply, hij] using row_eq
    · intro x _ hxne
      have hne : ¬ ((i : ℕ) + 1 = (x : ℕ)) := by
        intro heq
        apply hxne
        apply Fin.ext
        change (j : ℕ) - 1 + 1 = (x : ℕ) at heq
        omega
      simp [monodromyMatrix_apply, hne]
    · intro Habs
      exact absurd (Finset.mem_univ j) Habs
  · intro hv
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : (i : ℕ) + 1 = (j : ℕ)
    · have hjne : (j : ℕ) ≠ 0 := by omega
      simp [hv j hjne]
    · simp [monodromyMatrix_apply, hij]

/-- Standard basis generator $e_0 \in \mathbb{C}^m$ spanning $\ker N$ of a segment block. -/
def kerNBasisVec (b : ZelevinskyBlock) : Fin b.len → ℂ :=
  fun j : Fin b.len ↦ if (j : ℕ) = 0 then (1 : ℂ) else 0
/-- Definitional unfolding of `kerNBasisVec`. -/
lemma kerNBasisVec_def (b : ZelevinskyBlock) :
    kerNBasisVec b = fun j : Fin b.len ↦ if (j : ℕ) = 0 then (1 : ℂ) else 0 := rfl
/-- The basis vector `kerNBasisVec b` lies in $\ker N$. -/
lemma monodromyMatrix_mulVec_kerNBasisVec (b : ZelevinskyBlock) :
    monodromyMatrix b.len *ᵥ kerNBasisVec b = 0 := by
  rw [monodromyMatrix_mulVec_eq_zero_iff]
  intro j hj
  simp [kerNBasisVec, hj]
/-- Geometric Frobenius $F$ acts on the $\ker N$ generator $e_0$ with scalar eigenvalue
`kerNEigenvalue q n b` ($= q^{(n - m)/2} \gamma$, weight $n - m$). -/
theorem frobMatrix_mulVec_kerNBasisVec (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) :
    frobMatrix q n b *ᵥ kerNBasisVec b = kerNEigenvalue q n b • kerNBasisVec b := by
  ext i
  rw [frobMatrix, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, kerNBasisVec]
  by_cases hi : (i : ℕ) = 0
  · have hfin : i = ⟨0, b.len_pos⟩ := Fin.ext hi
    subst hfin
    simp
  · simp [hi]
/-- Matrix trace of $F^r$ on $\mathbb{C}^m$ coincides with the sum of $r$-th powers of the
Harris–Taylor Frobenius eigenvalues across the segment. -/
theorem trace_frobMatrix_pow (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) (r : ℕ) :
    Matrix.trace (frobMatrix q n b ^ r) = ∑ j : Fin b.len, (arithEigenvalue q n b j) ^ r := by
  simp [frobMatrix, Matrix.diagonal_pow, Matrix.trace_diagonal]

/-! ### Section 4: Multi-Segment Partitions, Semisimplified Trace, and $\ker N$ Euler Factors -/

/-- Total ambient rank $\sum_{b \in \mathrm{segs}} b.\mathrm{len}$ of a multi-segment list. -/
def totalRank (segs : List ZelevinskyBlock) : ℕ := (segs.map ZelevinskyBlock.len).sum
/-- Definitional unfolding of `totalRank`. -/
lemma totalRank_def (segs : List ZelevinskyBlock) :
    totalRank segs = (segs.map ZelevinskyBlock.len).sum := rfl
/-- Empty multi-segment list has total rank $0$. -/
@[simp] lemma totalRank_nil : totalRank [] = 0 := rfl
/-- Prepending a block adds its length to `totalRank`. -/
@[simp] lemma totalRank_cons (b : ZelevinskyBlock) (segs : List ZelevinskyBlock) :
    totalRank (b :: segs) = b.len + totalRank segs := rfl
/-- Concatenating multi-segment lists adds their total ranks. -/
@[simp] lemma totalRank_append (s₁ s₂ : List ZelevinskyBlock) :
    totalRank (s₁ ++ s₂) = totalRank s₁ + totalRank s₂ := by simp [totalRank]

/-- The number of segment blocks never exceeds `totalRank`, since every block has length $\ge 1$. -/
theorem length_le_totalRank (segs : List ZelevinskyBlock) :
    segs.length ≤ totalRank segs := by
  induction segs with
  | nil => simp
  | cons b tail ih =>
    simp only [List.length_cons, totalRank_cons]
    have hb := b.len_pos
    omega
/-- Every individual block in `segs` has length bounded by `totalRank segs`. -/
lemma mem_len_le_totalRank {b : ZelevinskyBlock} {segs : List ZelevinskyBlock} (hb : b ∈ segs) :
    b.len ≤ totalRank segs := by
  induction segs with
  | nil => cases hb
  | cons head tail ih =>
    simp only [List.mem_cons] at hb
    simp only [totalRank_cons]
    rcases hb with rfl | hmem
    · omega
    · have htail := ih hmem
      omega
/-- The number of segments equals `totalRank segs` if and only if every block has length $1$. -/
theorem length_eq_totalRank_iff (segs : List ZelevinskyBlock) :
    segs.length = totalRank segs ↔ ∀ b ∈ segs, b.len = 1 := by
  induction segs with
  | nil => simp
  | cons b tail ih =>
    simp only [List.length_cons, totalRank_cons, List.mem_cons, forall_eq_or_imp]
    have hle := length_le_totalRank tail
    have hb := b.len_pos
    constructor
    · intro heq
      have hblen : b.len = 1 := by omega
      have htail : tail.length = totalRank tail := by omega
      exact ⟨hblen, ih.mp htail⟩
    · rintro ⟨hblen, htail⟩
      have htail_eq : tail.length = totalRank tail := ih.mpr htail
      omega

/-- A Bernstein–Zelevinsky multi-segment partition of ambient rank $n$ over a split local place
with residue cardinality $q > 1$. -/
@[ext]
structure ZelevinskyDecomposition (n : ℕ) where
  /-- Residue field cardinality $q > 1$ of the split local place. -/
  q : ℝ
  /-- Ordered list of generalized Steinberg segment blocks $\mathrm{Sp}_{m_a}(\gamma_a)$. -/
  segs : List ZelevinskyBlock
  /-- The local residue cardinality strictly exceeds $1$. -/
  one_lt_q : 1 < q
  /-- Partition identity $\sum_a m_a = n$ matching the ambient group $\mathrm{GL}_n$. -/
  totalRank_eq : totalRank segs = n

/-- Strictly positive residue cardinality for any `ZelevinskyDecomposition`. -/
lemma ZelevinskyDecomposition.q_pos {n : ℕ} (D : ZelevinskyDecomposition n) : 0 < D.q :=
  lt_trans zero_lt_one D.one_lt_q
/-- Dimension $\dim \ker N$ of the monodromy-invariant subspace of a `ZelevinskyDecomposition`,
equal to the number of segment blocks (`D.segs.length`). -/
def ZelevinskyDecomposition.kerNDim {n : ℕ} (D : ZelevinskyDecomposition n) : ℕ := D.segs.length
/-- Definitional unfolding of `ZelevinskyDecomposition.kerNDim`. -/
lemma ZelevinskyDecomposition.kerNDim_def {n : ℕ} (D : ZelevinskyDecomposition n) :
    D.kerNDim = D.segs.length := rfl
/-- In any rank-$n$ `ZelevinskyDecomposition`, $\dim \ker N \le n$. -/
theorem ZelevinskyDecomposition.kerNDim_le_rank {n : ℕ} (D : ZelevinskyDecomposition n) :
    D.kerNDim ≤ n := (length_le_totalRank D.segs).trans_eq D.totalRank_eq
/-- In a rank-$n$ `ZelevinskyDecomposition`, $\dim \ker N = n$ if and only if every segment block
has length $1$. -/
theorem ZelevinskyDecomposition.kerNDim_eq_rank_iff {n : ℕ} (D : ZelevinskyDecomposition n) :
    D.kerNDim = n ↔ ∀ b ∈ D.segs, b.len = 1 :=
  (Eq.congr_right D.totalRank_eq.symm).trans (length_eq_totalRank_iff D.segs)

/-- Sum of $r$-th powers of Harris–Taylor Frobenius eigenvalues across a single segment block $b$
in ambient rank $n$. -/
noncomputable def segmentTrace (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) (r : ℕ) : ℂ :=
  ∑ j : Fin b.len, (arithEigenvalue q n b j) ^ r
/-- Definitional unfolding of `segmentTrace`. -/
lemma segmentTrace_def (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) (r : ℕ) :
    segmentTrace q n b r = ∑ j : Fin b.len, (arithEigenvalue q n b j) ^ r := rfl
/-- At exponent $r = 0$, `segmentTrace` equals the block length $b.\mathrm{len}$. -/
@[simp] lemma segmentTrace_zero (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) :
    segmentTrace q n b 0 = (b.len : ℂ) := by simp [segmentTrace]
/-- `segmentTrace` agrees with the matrix trace $\mathrm{Tr}(F^r)$ of the segment's geometric
Frobenius operator. -/
theorem segmentTrace_eq_trace_frobMatrix (q : ℝ) (n : ℕ) (b : ZelevinskyBlock) (r : ℕ) :
    segmentTrace q n b r = Matrix.trace (frobMatrix q n b ^ r) :=
  (trace_frobMatrix_pow q n b r).symm

/-- Closed-form geometric series formula for `segmentTrace` at every positive Frobenius power
$r \ge 1$ and $q > 1$. -/
theorem segmentTrace_geom_eq {q : ℝ} (hq : 1 < q) (n : ℕ) (b : ZelevinskyBlock) {r : ℕ}
    (hr : 1 ≤ r) :
    segmentTrace q n b r =
      (kerNEigenvalue q n b) ^ r * (((q : ℂ) ^ (r * b.len) - 1) / ((q : ℂ) ^ r - 1)) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hqr_gt : (1 : ℝ) < q ^ r := one_lt_pow₀ hq (by omega)
  have hqr_ne : ((q : ℂ) ^ r) ≠ 1 := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_eq_one.not.mpr hqr_gt.ne'
  rw [segmentTrace]
  have hterm : ∀ j : Fin b.len, (arithEigenvalue q n b j) ^ r =
      (kerNEigenvalue q n b) ^ r * ((q : ℂ) ^ r) ^ (j : ℕ) := by
    intro j
    rw [arithEigenvalue_eq_q_pow_mul_kerNEigenvalue hqpos n b j, mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm, mul_comm]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((q : ℂ) ^ r) ^ k) b.len,
    geom_sum_eq hqr_ne, ← pow_mul]

/-- Semisimplified Frobenius trace $\mathrm{Tr}(F^r)$ of a multi-segment parameter list in ambient
rank $n$, summing `segmentTrace` across all blocks and depending solely on the Frobenius
semisimplification rather than $N$. -/
noncomputable def semisimplifiedTrace
    (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) (r : ℕ) : ℂ :=
  (segs.map (fun b ↦ segmentTrace q n b r)).sum
/-- Definitional unfolding of `semisimplifiedTrace`. -/
lemma semisimplifiedTrace_def (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) (r : ℕ) :
    semisimplifiedTrace q n segs r = (segs.map (fun b ↦ segmentTrace q n b r)).sum := rfl
/-- Semisimplified trace of the empty segment list vanishes. -/
@[simp] lemma semisimplifiedTrace_nil (q : ℝ) (n r : ℕ) : semisimplifiedTrace q n [] r = 0 := rfl
/-- Semisimplified trace of `b :: segs` splits additively. -/
@[simp] lemma semisimplifiedTrace_cons (q : ℝ) (n : ℕ) (b : ZelevinskyBlock)
    (segs : List ZelevinskyBlock) (r : ℕ) :
    semisimplifiedTrace q n (b :: segs) r =
      segmentTrace q n b r + semisimplifiedTrace q n segs r := rfl
/-- Semisimplified trace is additive under segment-list concatenation. -/
@[simp] lemma semisimplifiedTrace_append (q : ℝ) (n : ℕ) (s₁ s₂ : List ZelevinskyBlock) (r : ℕ) :
    semisimplifiedTrace q n (s₁ ++ s₂) r =
      semisimplifiedTrace q n s₁ r + semisimplifiedTrace q n s₂ r := by simp [semisimplifiedTrace]

/-- At $r = 0$, `semisimplifiedTrace` recovers the total ambient dimension `totalRank segs`. -/
theorem semisimplifiedTrace_zero (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) :
    semisimplifiedTrace q n segs 0 = (totalRank segs : ℂ) := by
  induction segs with
  | nil => simp
  | cons b tail ih => simp [ih]

/-- Polynomial inverse local Euler factor $\det(1 - T F \mid \ker N) = \prod_a (1 - \beta_{a,0} T)
\in \mathbb{C}[T]$ on the monodromy-invariant subspace $\ker N$. -/
noncomputable def invEulerKerNPoly
    (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) : Polynomial ℂ :=
  (segs.map (fun b ↦ 1 - Polynomial.C (kerNEigenvalue q n b) * Polynomial.X)).prod
/-- Definitional unfolding of `invEulerKerNPoly`. -/
lemma invEulerKerNPoly_def (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) :
    invEulerKerNPoly q n segs =
      (segs.map (fun b ↦ 1 - Polynomial.C (kerNEigenvalue q n b) * Polynomial.X)).prod := rfl
/-- Empty multi-segment list has trivial polynomial Euler factor $1$. -/
@[simp] lemma invEulerKerNPoly_nil (q : ℝ) (n : ℕ) : invEulerKerNPoly q n [] = 1 := rfl
/-- Prepending a block multiplies `invEulerKerNPoly` by $(1 - \beta_{b,0} X)$. -/
@[simp] lemma invEulerKerNPoly_cons (q : ℝ) (n : ℕ) (b : ZelevinskyBlock)
    (segs : List ZelevinskyBlock) :
    invEulerKerNPoly q n (b :: segs) =
      (1 - Polynomial.C (kerNEigenvalue q n b) * Polynomial.X) * invEulerKerNPoly q n segs := rfl
/-- `invEulerKerNPoly` is multiplicative across concatenated segment lists. -/
@[simp] lemma invEulerKerNPoly_append (q : ℝ) (n : ℕ) (s₁ s₂ : List ZelevinskyBlock) :
    invEulerKerNPoly q n (s₁ ++ s₂) =
      invEulerKerNPoly q n s₁ * invEulerKerNPoly q n s₂ := by simp [invEulerKerNPoly]
/-- Evaluating `invEulerKerNPoly` at $T = 0$ always yields $1$. -/
lemma invEulerKerNPoly_eval_zero (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) :
    (invEulerKerNPoly q n segs).eval 0 = 1 := by
  induction segs with
  | nil => simp
  | cons b tail ih => simp [ih]

private lemma degree_one_sub_C_mul_X {c : ℂ} (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X).degree = 1 := by
  rw [← Polynomial.C_1,
    Polynomial.degree_sub_eq_right_of_degree_lt (Polynomial.degree_C_lt_degree_C_mul_X hc),
    Polynomial.degree_C_mul_X hc]
/-- Exact polynomial degree of the monodromy-killed inverse Euler factor:
$\deg P_{\ker N}(T) = \mathrm{segs.length} = \dim \ker N$. -/
theorem degree_invEulerKerNPoly {q : ℝ} (hq : 0 < q) (n : ℕ) (segs : List ZelevinskyBlock) :
    (invEulerKerNPoly q n segs).degree = (segs.length : WithBot ℕ) := by
  induction segs with
  | nil => simp
  | cons b tail ih =>
    rw [invEulerKerNPoly_cons, Polynomial.degree_mul,
      degree_one_sub_C_mul_X (kerNEigenvalue_ne_zero hq n b), ih, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_comm]
/-- For a rank-$n$ multi-segment partition, $\deg P_{\ker N}(T) \le n$. -/
theorem degree_invEulerKerNPoly_le_rank {q : ℝ} (hq : 0 < q) {n : ℕ}
    {segs : List ZelevinskyBlock} (hrank : totalRank segs = n) :
    (invEulerKerNPoly q n segs).degree ≤ (n : WithBot ℕ) := by
  rw [degree_invEulerKerNPoly hq n segs, ← hrank, Nat.cast_le]
  exact length_le_totalRank segs
/-- Monodromy degree drop criterion: in ambient rank $n = \mathrm{totalRank}(\mathrm{segs})$, the
$\ker N$ Euler polynomial has full degree $n$ if and only if every segment block has length $1$. -/
theorem degree_invEulerKerNPoly_eq_rank_iff {q : ℝ} (hq : 0 < q) {n : ℕ}
    {segs : List ZelevinskyBlock} (hrank : totalRank segs = n) :
    (invEulerKerNPoly q n segs).degree = (n : WithBot ℕ) ↔ ∀ b ∈ segs, b.len = 1 := by
  rw [degree_invEulerKerNPoly hq n segs, ← hrank, Nat.cast_inj]
  exact length_eq_totalRank_iff segs
/-- Operator-theoretic reformulation of full Euler degree: $\deg P_{\ker N}(T) = n$ if and only if
every block's nilpotent monodromy operator `monodromyMatrix b.len` vanishes. -/
theorem degree_invEulerKerNPoly_eq_rank_iff_monodromy_zero {q : ℝ} (hq : 0 < q) {n : ℕ}
    {segs : List ZelevinskyBlock} (hrank : totalRank segs = n) :
    (invEulerKerNPoly q n segs).degree = (n : WithBot ℕ) ↔
      ∀ b ∈ segs, monodromyMatrix b.len = 0 := by
  rw [degree_invEulerKerNPoly_eq_rank_iff hq hrank]
  refine ⟨fun h b hb ↦ (monodromyMatrix_eq_zero_iff b.len_pos).mpr (h b hb),
    fun h b hb ↦ (monodromyMatrix_eq_zero_iff b.len_pos).mp (h b hb)⟩

/-- Reciprocal local Dirichlet Euler factor
$\det(1 - q^{-s} F \mid \ker N) = \prod_a (1 - q^{(n - m_a)/2} \gamma_a q^{-s})$ evaluated at a
complex Dirichlet variable $s \in \mathbb{C}$. -/
noncomputable def invEulerKerN (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) (s : ℂ) : ℂ :=
  (segs.map (fun b ↦ 1 - kerNEigenvalue q n b * (q : ℂ) ^ (-s))).prod
/-- Definitional unfolding of `invEulerKerN`. -/
lemma invEulerKerN_def (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) (s : ℂ) :
    invEulerKerN q n segs s =
      (segs.map (fun b ↦ 1 - kerNEigenvalue q n b * (q : ℂ) ^ (-s))).prod := rfl
/-- Empty multi-segment list has reciprocal Dirichlet Euler factor $1$. -/
@[simp] lemma invEulerKerN_nil (q : ℝ) (n : ℕ) (s : ℂ) : invEulerKerN q n [] s = 1 := rfl
/-- Prepending a block multiplies `invEulerKerN` by $(1 - \beta_{b,0} q^{-s})$. -/
@[simp] lemma invEulerKerN_cons (q : ℝ) (n : ℕ) (b : ZelevinskyBlock)
    (segs : List ZelevinskyBlock) (s : ℂ) :
    invEulerKerN q n (b :: segs) s =
      (1 - kerNEigenvalue q n b * (q : ℂ) ^ (-s)) * invEulerKerN q n segs s := rfl
/-- `invEulerKerN` is multiplicative across concatenated segment lists. -/
@[simp] lemma invEulerKerN_append (q : ℝ) (n : ℕ) (s₁ s₂ : List ZelevinskyBlock) (s : ℂ) :
    invEulerKerN q n (s₁ ++ s₂) s = invEulerKerN q n s₁ s * invEulerKerN q n s₂ s := by
  simp [invEulerKerN]
/-- `invEulerKerN q n segs s` equals `invEulerKerNPoly` evaluated at $T = q^{-s}$. -/
theorem invEulerKerN_eq_eval_poly (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) (s : ℂ) :
    invEulerKerN q n segs s = (invEulerKerNPoly q n segs).eval ((q : ℂ) ^ (-s)) := by
  induction segs with
  | nil => simp
  | cons b tail ih => simp [ih]

/-- Local Harris–Taylor / Godement–Jacquet $L$-factor
$L_v(\pi_v, s) = \det(1 - q^{-s} F \mid \ker N)^{-1}$ attached to a multi-segment decomposition. -/
noncomputable def localLFactorKerN (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) (s : ℂ) : ℂ :=
  (invEulerKerN q n segs s)⁻¹
/-- Definitional unfolding of `localLFactorKerN`. -/
lemma localLFactorKerN_def (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) (s : ℂ) :
    localLFactorKerN q n segs s = (invEulerKerN q n segs s)⁻¹ := rfl

/-! ### Section 5: Caraiani's Monodromy-Weight Purity Criterion and Shattering Obstruction -/

/-- Caraiani's monodromy-weight purity predicate: for every segment block $b \in \mathrm{segs}$
and every constituent $j \in \mathrm{Fin}\, b.\mathrm{len}$ (indexing $\mathrm{Gr}^W_{k_j}$), the
Frobenius eigenvalue $\beta_j$ has exact archimedean norm $q^{(n - m + 2j)/2}$. -/
def monodromyWeightPure (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) : Prop :=
  ∀ b ∈ segs, ∀ j : Fin b.len,
    ‖arithEigenvalue q n b j‖ = q ^ (((n : ℝ) - (b.len : ℝ) + 2 * (j : ℝ)) / 2)
/-- Definitional unfolding of `monodromyWeightPure`. -/
lemma monodromyWeightPure_def (q : ℝ) (n : ℕ) (segs : List ZelevinskyBlock) :
    monodromyWeightPure q n segs =
      (∀ b ∈ segs, ∀ j : Fin b.len,
        ‖arithEigenvalue q n b j‖ = q ^ (((n : ℝ) - (b.len : ℝ) + 2 * (j : ℝ)) / 2)) := rfl
/-- Empty multi-segment list is vacuously monodromy-weight pure. -/
@[simp] lemma monodromyWeightPure_nil (q : ℝ) (n : ℕ) : monodromyWeightPure q n [] := by
  simp [monodromyWeightPure]
/-- Cons-splitting for `monodromyWeightPure`. -/
@[simp] lemma monodromyWeightPure_cons (q : ℝ) (n : ℕ) (b : ZelevinskyBlock)
    (segs : List ZelevinskyBlock) :
    monodromyWeightPure q n (b :: segs) ↔
      (∀ j : Fin b.len,
        ‖arithEigenvalue q n b j‖ = q ^ (((n : ℝ) - (b.len : ℝ) + 2 * (j : ℝ)) / 2)) ∧
      monodromyWeightPure q n segs := by simp [monodromyWeightPure]

/-- Temperedness predicate for a Bernstein–Zelevinsky multi-segment parameter list: every block's
unitary base parameter $\gamma_a$ lies on the complex unit circle $\|\gamma_a\| = 1$. -/
def isTemperedDecomposition (segs : List ZelevinskyBlock) : Prop := ∀ b ∈ segs, ‖b.γ‖ = 1
/-- Definitional unfolding of `isTemperedDecomposition`. -/
lemma isTemperedDecomposition_def (segs : List ZelevinskyBlock) :
    isTemperedDecomposition segs = (∀ b ∈ segs, ‖b.γ‖ = 1) := rfl
/-- Empty multi-segment list is vacuously tempered. -/
@[simp] lemma isTemperedDecomposition_nil : isTemperedDecomposition [] := by
  simp [isTemperedDecomposition]
/-- Cons-splitting for `isTemperedDecomposition`. -/
@[simp] lemma isTemperedDecomposition_cons (b : ZelevinskyBlock) (segs : List ZelevinskyBlock) :
    isTemperedDecomposition (b :: segs) ↔ ‖b.γ‖ = 1 ∧ isTemperedDecomposition segs := by
  simp [isTemperedDecomposition]

/-- Single-segment Caraiani purity equivalence: a `ZelevinskySegment` has pure Deligne weight
$n - m + 2j$ at every monodromy-graded constituent if and only if $\|\gamma\| = 1$. -/
theorem ZelevinskySegment.eigenvalue_pure_iff_norm_eq_one
    (seg : ZelevinskySegment) (n : ℕ) :
    (∀ j : Fin seg.len,
      ‖seg.eigenvalue n j‖ =
        seg.q ^ (((n : ℝ) - (seg.len : ℝ) + 2 * (j : ℝ)) / 2)) ↔ ‖seg.γ‖ = 1 := by
  have hqpos : 0 < seg.q := seg.q_pos
  constructor
  · intro hpure
    let j₀ : Fin seg.len := ⟨0, seg.len_pos⟩
    have h₀ := hpure j₀
    have hnorm := norm_arithEigenvalue hqpos n seg.toBlock j₀
    rw [ZelevinskySegment.eigenvalue, hnorm] at h₀
    simp only [ZelevinskySegment.toBlock_len, ZelevinskySegment.toBlock_γ] at h₀
    have hrpos : 0 < seg.q ^ (((n : ℝ) - (seg.len : ℝ) + 2 * (j₀ : ℝ)) / 2) :=
      Real.rpow_pos_of_pos hqpos _
    exact mul_left_cancel₀ hrpos.ne' (h₀.trans (mul_one _).symm)
  · intro hnorm j
    have hnorm_j := norm_arithEigenvalue hqpos n seg.toBlock j
    rw [ZelevinskySegment.eigenvalue, hnorm_j]
    simp [hnorm]

/-- **Caraiani's Monodromy-Weight Purity Criterion**: a Bernstein–Zelevinsky multi-segment
decomposition satisfies monodromy-weight purity on every graded piece $\mathrm{Gr}^W_k$ if and
only if every segment block is tempered ($\|\gamma_b\| = 1$). -/
theorem monodromyWeightPure_iff_tempered {q : ℝ} (hq : 1 < q) (n : ℕ)
    (segs : List ZelevinskyBlock) :
    monodromyWeightPure q n segs ↔ isTemperedDecomposition segs := by
  constructor
  · intro hpure b hb
    exact ((b.toSegment q hq).eigenvalue_pure_iff_norm_eq_one n).mp (hpure b hb)
  · intro htemp b hb j
    exact ((b.toSegment q hq).eigenvalue_pure_iff_norm_eq_one n).mpr (htemp b hb) j

/-- Elementwise contragredient dual of a multi-segment list. -/
noncomputable def dualDecomposition (segs : List ZelevinskyBlock) : List ZelevinskyBlock :=
  segs.map ZelevinskyBlock.dual
/-- Definitional unfolding of `dualDecomposition`. -/
lemma dualDecomposition_def (segs : List ZelevinskyBlock) :
    dualDecomposition segs = segs.map ZelevinskyBlock.dual := rfl
/-- Contragredient duality preserves `totalRank`. -/
@[simp] theorem totalRank_dualDecomposition (segs : List ZelevinskyBlock) :
    totalRank (dualDecomposition segs) = totalRank segs := by
  induction segs with
  | nil => rfl
  | cons b tail ih =>
    rw [dualDecomposition, List.map_cons, totalRank_cons, ZelevinskyBlock.dual_len,
      ← dualDecomposition, ih, totalRank_cons]
/-- Monodromy-weight purity is invariant under contragredient duality. -/
theorem monodromyWeightPure_dualDecomposition_iff {q : ℝ} (hq : 1 < q) (n : ℕ)
    (segs : List ZelevinskyBlock) :
    monodromyWeightPure q n (dualDecomposition segs) ↔ monodromyWeightPure q n segs := by
  rw [monodromyWeightPure_iff_tempered hq, monodromyWeightPure_iff_tempered hq]
  simp [isTemperedDecomposition, dualDecomposition]

/-- Analytic non-vanishing of `invEulerKerN` (and hence pole-freeness of `localLFactorKerN`)
throughout the half-plane $\mathrm{Re}(s) > (n - 1)/2$ for any tempered decomposition. -/
theorem invEulerKerN_ne_zero_of_tempered {q : ℝ} (hq : 1 < q) {n : ℕ}
    {segs : List ZelevinskyBlock} (htemp : isTemperedDecomposition segs) {s : ℂ}
    (hs : ((n : ℝ) - 1) / 2 < s.re) :
    invEulerKerN q n segs s ≠ 0 := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  induction segs with
  | nil => simp
  | cons b tail ih =>
    rw [isTemperedDecomposition_cons] at htemp
    rw [invEulerKerN_cons]
    refine mul_ne_zero ?_ (ih htemp.2)
    have hnorm_lt : ‖kerNEigenvalue q n b * (q : ℂ) ^ (-s)‖ < 1 := by
      have hrpos : 0 < q ^ (((n : ℝ) - (b.len : ℝ)) / 2) := Real.rpow_pos_of_pos hqpos _
      rw [norm_mul, kerNEigenvalue, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        htemp.1, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hqpos, Complex.neg_re,
        ← Real.rpow_add hqpos]
      have hble : (1 : ℝ) ≤ (b.len : ℝ) := by exact_mod_cast b.len_pos
      have hexp : ((n : ℝ) - (b.len : ℝ)) / 2 + -s.re < 0 := by linarith
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hq hexp
    intro hzero
    have heq : kerNEigenvalue q n b * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
    rw [heq, norm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt

/-- Length-$1$ unramified Bernstein–Zelevinsky block $(1, \gamma)$ with trivial monodromy. -/
def unramifiedBlock (γ : ℂ) (hγ : γ ≠ 0) : ZelevinskyBlock := ⟨1, γ, le_rfl, hγ⟩
/-- Definitional unfolding of `unramifiedBlock`. -/
lemma unramifiedBlock_def (γ : ℂ) (hγ : γ ≠ 0) : unramifiedBlock γ hγ = ⟨1, γ, le_rfl, hγ⟩ := rfl
/-- Length of `unramifiedBlock` is $1$. -/
@[simp] lemma unramifiedBlock_len (γ : ℂ) (hγ : γ ≠ 0) : (unramifiedBlock γ hγ).len = 1 := rfl
/-- Base parameter of `unramifiedBlock` is $\gamma$. -/
@[simp] lemma unramifiedBlock_γ (γ : ℂ) (hγ : γ ≠ 0) : (unramifiedBlock γ hγ).γ = γ := rfl

/-- Unramified shattering of a single block $b = \mathrm{Sp}_m(\gamma)$ into $m$ length-$1$
blocks whose base parameters are the $m$ centered eigenvalues $q^{(2j - (m - 1))/2}\gamma$. -/
noncomputable def unramifiedShatter (q : ℝ) (hq : 0 < q) (b : ZelevinskyBlock) :
    List ZelevinskyBlock :=
  List.ofFn fun j : Fin b.len ↦
    unramifiedBlock (centeredEigenvalue q b.len b.γ j)
      (centeredEigenvalue_ne_zero hq b.len b.γ_ne_zero j)
/-- Definitional unfolding of `unramifiedShatter`. -/
lemma unramifiedShatter_def (q : ℝ) (hq : 0 < q) (b : ZelevinskyBlock) :
    unramifiedShatter q hq b =
      List.ofFn (fun j : Fin b.len ↦
        unramifiedBlock (centeredEigenvalue q b.len b.γ j)
          (centeredEigenvalue_ne_zero hq b.len b.γ_ne_zero j)) := rfl
/-- Shattering a block $b$ preserves its total rank $b.\mathrm{len}$. -/
@[simp] lemma totalRank_unramifiedShatter {q : ℝ} (hq : 0 < q) (b : ZelevinskyBlock) :
    totalRank (unramifiedShatter q hq b) = b.len := by
  simp [totalRank, unramifiedShatter, Function.comp_def]
/-- Shattering a block $b$ preserves `semisimplifiedTrace` for all Frobenius powers $r \ge 0$. -/
theorem semisimplifiedTrace_unramifiedShatter {q : ℝ} (hq : 0 < q) (n : ℕ)
    (b : ZelevinskyBlock) (r : ℕ) :
    semisimplifiedTrace q n (unramifiedShatter q hq b) r = segmentTrace q n b r := by
  rw [semisimplifiedTrace, unramifiedShatter, List.map_ofFn, List.sum_ofFn, segmentTrace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let u := unramifiedBlock (centeredEigenvalue q b.len b.γ j)
    (centeredEigenvalue_ne_zero hq b.len b.γ_ne_zero j)
  change (∑ k : Fin 1, (arithEigenvalue q n u k) ^ r) = (arithEigenvalue q n b j) ^ r
  rw [Fin.sum_univ_one]
  congr 1
  rw [arithEigenvalue_eq_shift_mul_centered hq n b j]
  simp [u, arithEigenvalue, unramifiedBlock]

/-- Unramified shattering of an entire multi-segment list into `totalRank segs` blocks of
length $1$ carrying the exact same Frobenius eigenvalues. -/
noncomputable def shatterDecomposition
    (q : ℝ) (hq : 0 < q) (segs : List ZelevinskyBlock) : List ZelevinskyBlock :=
  segs.flatMap (unramifiedShatter q hq)
/-- Definitional unfolding of `shatterDecomposition`. -/
lemma shatterDecomposition_def (q : ℝ) (hq : 0 < q) (segs : List ZelevinskyBlock) :
    shatterDecomposition q hq segs = segs.flatMap (unramifiedShatter q hq) := rfl
/-- `shatterDecomposition` preserves `totalRank`. -/
@[simp] theorem totalRank_shatterDecomposition {q : ℝ} (hq : 0 < q) (segs : List ZelevinskyBlock) :
    totalRank (shatterDecomposition q hq segs) = totalRank segs := by
  induction segs with
  | nil => simp [shatterDecomposition]
  | cons b tail ih =>
    rw [shatterDecomposition, List.flatMap_cons, totalRank_append, totalRank_unramifiedShatter hq b,
      ← shatterDecomposition, ih, totalRank_cons]
/-- Every block produced by `shatterDecomposition` is unramified (`len = 1`). -/
theorem shatterDecomposition_all_len_one {q : ℝ} (hq : 0 < q) (segs : List ZelevinskyBlock) :
    ∀ u ∈ shatterDecomposition q hq segs, u.len = 1 := by
  intro u hu
  rw [shatterDecomposition, List.mem_flatMap] at hu
  rcases hu with ⟨b, _, hmem⟩
  rw [unramifiedShatter, List.mem_ofFn] at hmem
  rcases hmem with ⟨j, rfl⟩
  rfl

/-- **Semisimplified Trace Indistinguishability**: for every multi-segment list `segs` and every
power $r \in \mathbb{N}$, `shatterDecomposition` has the exact same `semisimplifiedTrace` as
`segs`. -/
theorem semisimplifiedTrace_shatterDecomposition {q : ℝ} (hq : 0 < q) (n : ℕ)
    (segs : List ZelevinskyBlock) (r : ℕ) :
    semisimplifiedTrace q n (shatterDecomposition q hq segs) r =
      semisimplifiedTrace q n segs r := by
  induction segs with
  | nil => simp [shatterDecomposition]
  | cons b tail ih =>
    rw [shatterDecomposition, List.flatMap_cons, semisimplifiedTrace_append,
      semisimplifiedTrace_unramifiedShatter hq n b r, ← shatterDecomposition, ih,
      semisimplifiedTrace_cons]

/-- **Caraiani's Purity Rigidity Theorem**: for any tempered multi-segment decomposition `segs`
with $q > 1$, its unramified semisimplification `shatterDecomposition` satisfies
`monodromyWeightPure` if and only if `segs` was already purely unramified ($\forall b \in
\mathrm{segs},\, b.\mathrm{len} = 1$). Consequently, whenever a ramified segment ($b.\mathrm{len}
\ge 2$) occurs, monodromy-weight purity rules out the unramified shattering and forces $N \neq 0$.
-/
theorem monodromyWeightPure_shatterDecomposition_iff_unramified {q : ℝ} (hq : 1 < q) (n : ℕ)
    {segs : List ZelevinskyBlock} (htemp : isTemperedDecomposition segs) :
    monodromyWeightPure q n (shatterDecomposition q (lt_trans zero_lt_one hq) segs) ↔
      ∀ b ∈ segs, b.len = 1 := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  rw [monodromyWeightPure_iff_tempered hq]
  constructor
  · intro hshat b hb
    by_contra hne
    have hge2 : 2 ≤ b.len := by
      have hpos := b.len_pos
      omega
    let j₀ : Fin b.len := ⟨0, b.len_pos⟩
    let u₀ : ZelevinskyBlock :=
      unramifiedBlock (centeredEigenvalue q b.len b.γ j₀)
        (centeredEigenvalue_ne_zero hqpos b.len b.γ_ne_zero j₀)
    have hu₀ : u₀ ∈ shatterDecomposition q hqpos segs := by
      rw [shatterDecomposition, List.mem_flatMap]
      refine ⟨b, hb, ?_⟩
      rw [unramifiedShatter, List.mem_ofFn]
      exact ⟨j₀, rfl⟩
    have hnorm1 : ‖u₀.γ‖ = 1 := hshat u₀ hu₀
    rw [unramifiedBlock_γ, norm_centeredEigenvalue hqpos, htemp b hb, mul_one,
      rpow_eq_one_iff_of_one_lt hq] at hnorm1
    have hidx : (monodromyIndex b.len j₀ : ℝ) = -((b.len : ℝ) - 1) := by
      simp only [monodromyIndex, j₀]
      push_cast
      ring
    rw [hidx] at hnorm1
    have hb_real : (2 : ℝ) ≤ (b.len : ℝ) := by exact_mod_cast hge2
    linarith
  · intro hall u hu
    rw [shatterDecomposition, List.mem_flatMap] at hu
    rcases hu with ⟨b, hb, hmem⟩
    rw [unramifiedShatter, List.mem_ofFn] at hmem
    rcases hmem with ⟨j, rfl⟩
    have hblen : b.len = 1 := hall b hb
    rw [unramifiedBlock_γ, norm_centeredEigenvalue hqpos, htemp b hb, mul_one,
      rpow_eq_one_iff_of_one_lt hq]
    have hj0 : (j : ℕ) = 0 := by omega
    simp [monodromyIndex, hblen, hj0]

/-! ### Section 6: Concrete Tate-Curve ($n = 2$) and Mixed $(2, 1)$ ($n = 3$) Witnesses -/

/-- Length-$2$ Iwahori–Steinberg block $\mathrm{Sp}_2(\gamma)$ with $1$-dimensional $\ker N$. -/
def steinbergBlock (γ : ℂ) (hγ : γ ≠ 0) : ZelevinskyBlock := ⟨2, γ, by omega, hγ⟩
/-- Definitional unfolding of `steinbergBlock`. -/
lemma steinbergBlock_def (γ : ℂ) (hγ : γ ≠ 0) :
    steinbergBlock γ hγ = ⟨2, γ, by omega, hγ⟩ := rfl
/-- Length of `steinbergBlock` is $2$. -/
@[simp] lemma steinbergBlock_len (γ : ℂ) (hγ : γ ≠ 0) : (steinbergBlock γ hγ).len = 2 := rfl
/-- Base parameter of `steinbergBlock` is $\gamma$. -/
@[simp] lemma steinbergBlock_γ (γ : ℂ) (hγ : γ ≠ 0) : (steinbergBlock γ hγ).γ = γ := rfl

/-- Split multiplicative Tate-curve Steinberg parameter list $[\mathrm{Sp}_2(1)]$ in rank
$n = 2$. -/
def tateSteinbergGL2 : List ZelevinskyBlock := [steinbergBlock 1 one_ne_zero]
/-- Definitional unfolding of `tateSteinbergGL2`. -/
lemma tateSteinbergGL2_def : tateSteinbergGL2 = [steinbergBlock 1 one_ne_zero] := rfl
/-- Rank-$2$ `ZelevinskyDecomposition` attached to the split multiplicative Tate curve at a place
of residue cardinality $q > 1$. -/
def tateSteinbergDecomp (q : ℝ) (hq : 1 < q) : ZelevinskyDecomposition 2 :=
  ⟨q, tateSteinbergGL2, hq, rfl⟩
/-- Definitional unfolding of `tateSteinbergDecomp`. -/
lemma tateSteinbergDecomp_def (q : ℝ) (hq : 1 < q) :
    tateSteinbergDecomp q hq = ⟨q, tateSteinbergGL2, hq, rfl⟩ := rfl

/-- Explicit Frobenius trace $\mathrm{Tr}(F^r) = 1 + q^r$ of the Tate-curve Steinberg
representation in rank $n = 2$ (eigenvalues $1$ of weight $0$ on $\ker N$ and $q$ of weight $2$
on the quotient). -/
theorem semisimplifiedTrace_tateSteinbergGL2 (q : ℝ) (r : ℕ) :
    semisimplifiedTrace q 2 tateSteinbergGL2 r = 1 + (q : ℂ) ^ r := by
  rw [tateSteinbergGL2, semisimplifiedTrace_cons, semisimplifiedTrace_nil, add_zero, segmentTrace]
  change (∑ j : Fin 2, (arithEigenvalue q 2 (steinbergBlock 1 one_ne_zero) j) ^ r) =
    1 + (q : ℂ) ^ r
  rw [Fin.sum_univ_two]
  have h0 : arithEigenvalue q 2 (steinbergBlock 1 one_ne_zero) (0 : Fin 2) = 1 := by
    simp [arithEigenvalue]
  have h1 : arithEigenvalue q 2 (steinbergBlock 1 one_ne_zero) (1 : Fin 2) = (q : ℂ) := by
    simp only [arithEigenvalue, arithWeight_eq, steinbergBlock_len, steinbergBlock_γ, Fin.val_one]
    norm_num
  rw [h0, h1, one_pow]

/-- Polynomial inverse Euler factor $P_{\ker N}(T) = 1 - T$ (degree $1$) of the Tate-curve
Steinberg representation on $\ker N$, where Frobenius acts by $1 = q^0$. -/
theorem invEulerKerNPoly_tateSteinbergGL2 (q : ℝ) :
    invEulerKerNPoly q 2 tateSteinbergGL2 = 1 - Polynomial.X := by
  simp [tateSteinbergGL2, kerNEigenvalue]
/-- Exact split multiplicative local Euler factor $1 - q^{-s}$ of the Tate curve on $\ker N$. -/
theorem invEulerKerN_tateSteinbergGL2 (q : ℝ) (s : ℂ) :
    invEulerKerN q 2 tateSteinbergGL2 s = 1 - (q : ℂ) ^ (-s) := by
  simp [tateSteinbergGL2, kerNEigenvalue]
/-- Unramified principal-series parameter list $[(1, q^{-1/2}), (1, q^{1/2})]$ in rank $n = 2$
having the exact same Frobenius eigenvalues $\{1, q\}$ as `tateSteinbergGL2` but trivial
monodromy $N = 0$. -/
noncomputable def unramifiedPrincipalGL2 (q : ℝ) (hq : 1 < q) : List ZelevinskyBlock :=
  shatterDecomposition q (lt_trans zero_lt_one hq) tateSteinbergGL2
/-- Definitional unfolding of `unramifiedPrincipalGL2`. -/
lemma unramifiedPrincipalGL2_def (q : ℝ) (hq : 1 < q) :
    unramifiedPrincipalGL2 q hq =
      shatterDecomposition q (lt_trans zero_lt_one hq) tateSteinbergGL2 := rfl

/-- Explicit two-element expansion $[(1, q^{-1/2}), (1, q^{1/2})]$ of `unramifiedPrincipalGL2`. -/
theorem unramifiedPrincipalGL2_eq_pair {q : ℝ} (hq : 1 < q) :
    (unramifiedPrincipalGL2 q hq).map (fun b ↦ (b.len, b.γ)) =
      [(1, ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)), (1, ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ))] := by
  simp only [unramifiedPrincipalGL2, shatterDecomposition, tateSteinbergGL2, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, unramifiedShatter, steinbergBlock_len, steinbergBlock_γ,
    List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero, List.map_cons,
    List.map_nil, unramifiedBlock_len, unramifiedBlock_γ]
  have h0 := centeredEigenvalue_len_two_zero q 1
  have h1 := centeredEigenvalue_len_two_one q 1
  simp only [mul_one] at h0 h1
  rw [h0, h1]

/-- **Caraiani's Rank-$2$ Separation Theorem**: `tateSteinbergGL2` and `unramifiedPrincipalGL2`
both have total rank $2$ and identical semisimplified Frobenius traces $1 + q^r$ for every
$r \in \mathbb{N}$, yet their $\ker N$ local Euler polynomials have distinct degrees ($1$ vs $2$),
and `tateSteinbergGL2` is monodromy-weight pure whereas `unramifiedPrincipalGL2` violates
`monodromyWeightPure`. -/
theorem tateSteinberg_vs_unramifiedPrincipalGL2 {q : ℝ} (hq : 1 < q) :
    totalRank (unramifiedPrincipalGL2 q hq) = 2 ∧
      (∀ r : ℕ,
        semisimplifiedTrace q 2 (unramifiedPrincipalGL2 q hq) r =
          semisimplifiedTrace q 2 tateSteinbergGL2 r) ∧
      (invEulerKerNPoly q 2 tateSteinbergGL2).degree = 1 ∧
      (invEulerKerNPoly q 2 (unramifiedPrincipalGL2 q hq)).degree = 2 ∧
      monodromyWeightPure q 2 tateSteinbergGL2 ∧
      ¬ monodromyWeightPure q 2 (unramifiedPrincipalGL2 q hq) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have htemp : isTemperedDecomposition tateSteinbergGL2 := by
    simp [isTemperedDecomposition, tateSteinbergGL2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [unramifiedPrincipalGL2, totalRank_shatterDecomposition]
    rfl
  · intro r
    exact semisimplifiedTrace_shatterDecomposition hqpos 2 tateSteinbergGL2 r
  · simpa [tateSteinbergGL2] using degree_invEulerKerNPoly hqpos 2 tateSteinbergGL2
  · have hlen : (unramifiedPrincipalGL2 q hq).length = 2 := by
      have h := congrArg List.length (unramifiedPrincipalGL2_eq_pair hq)
      simpa using h
    rw [degree_invEulerKerNPoly hqpos 2 (unramifiedPrincipalGL2 q hq), hlen]
    rfl
  · exact (monodromyWeightPure_iff_tempered hq 2 tateSteinbergGL2).mpr htemp
  · rw [unramifiedPrincipalGL2,
      monodromyWeightPure_shatterDecomposition_iff_unramified hq 2 htemp]
    intro hall
    have h2 := hall (steinbergBlock 1 one_ne_zero) (by simp [tateSteinbergGL2])
    simp at h2

/-- Mixed parabolic-Steinberg parameter list $[\mathrm{Sp}_2(\gamma_1), \mathrm{Sp}_1(\gamma_2)]$
of partition type $(2, 1)$ in ambient rank $n = 3$. -/
def mixedRank3Blocks (γ₁ γ₂ : ℂ) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) : List ZelevinskyBlock :=
  [steinbergBlock γ₁ hγ₁, unramifiedBlock γ₂ hγ₂]
/-- Definitional unfolding of `mixedRank3Blocks`. -/
lemma mixedRank3Blocks_def (γ₁ γ₂ : ℂ) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂ = [steinbergBlock γ₁ hγ₁, unramifiedBlock γ₂ hγ₂] := rfl
/-- Total rank of `mixedRank3Blocks` equals $3$ ($2 + 1 = 3$). -/
@[simp] lemma totalRank_mixedRank3Blocks (γ₁ γ₂ : ℂ) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    totalRank (mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂) = 3 := rfl
/-- Concrete rank-$3$ `ZelevinskyDecomposition` of intermediate monodromy partition $(2, 1)$,
where $\dim \ker N = 2$ lies strictly between $1$ (regular Steinberg) and $3$ (unramified). -/
def mixedRank3Decomp (q : ℝ) (hq : 1 < q) (γ₁ γ₂ : ℂ) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    ZelevinskyDecomposition 3 :=
  ⟨q, mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂, hq, rfl⟩
/-- Definitional unfolding of `mixedRank3Decomp`. -/
lemma mixedRank3Decomp_def (q : ℝ) (hq : 1 < q) (γ₁ γ₂ : ℂ) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    mixedRank3Decomp q hq γ₁ γ₂ hγ₁ hγ₂ = ⟨q, mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂, hq, rfl⟩ := rfl

/-- Explicit semisimplified Frobenius trace of the mixed $(2, 1)$ decomposition in rank $n = 3$,
exhibiting Deligne weights $1$ ($q^{1/2}\gamma_1$) and $3$ ($q^{3/2}\gamma_1$) on the length-$2$
block alongside weight $2$ ($q\gamma_2$) on the length-$1$ block. -/
theorem semisimplifiedTrace_mixedRank3Blocks (q : ℝ) (γ₁ γ₂ : ℂ)
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (r : ℕ) :
    semisimplifiedTrace q 3 (mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂) r =
      (((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * γ₁) ^ r +
        (((q ^ (3 / 2 : ℝ) : ℝ) : ℂ) * γ₁) ^ r + ((q : ℂ) * γ₂) ^ r := by
  rw [mixedRank3Blocks, semisimplifiedTrace_cons, semisimplifiedTrace_cons, semisimplifiedTrace_nil,
    add_zero, segmentTrace, segmentTrace]
  change (∑ j : Fin 2, (arithEigenvalue q 3 (steinbergBlock γ₁ hγ₁) j) ^ r) +
      (∑ j : Fin 1, (arithEigenvalue q 3 (unramifiedBlock γ₂ hγ₂) j) ^ r) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  have h10 : arithEigenvalue q 3 (steinbergBlock γ₁ hγ₁) (0 : Fin 2) =
      ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * γ₁ := by
    simp only [arithEigenvalue, arithWeight_eq, steinbergBlock_len, steinbergBlock_γ, Fin.val_zero]
    norm_num
  have h11 : arithEigenvalue q 3 (steinbergBlock γ₁ hγ₁) (1 : Fin 2) =
      ((q ^ (3 / 2 : ℝ) : ℝ) : ℂ) * γ₁ := by
    simp only [arithEigenvalue, arithWeight_eq, steinbergBlock_len, steinbergBlock_γ, Fin.val_one]
    norm_num
  have h20 : arithEigenvalue q 3 (unramifiedBlock γ₂ hγ₂) (0 : Fin 1) = (q : ℂ) * γ₂ := by
    simp only [arithEigenvalue, arithWeight_eq, unramifiedBlock_len, unramifiedBlock_γ,
      Fin.val_zero]
    norm_num
  rw [h10, h11, h20, add_assoc]
/-- Exact degree-$2$ reciprocal Dirichlet Euler factor of the mixed $(2, 1)$ decomposition in
rank $n = 3$, retaining the weight-$1$ eigenvalue $q^{1/2}\gamma_1$ and weight-$2$ eigenvalue
$q\gamma_2$ on $\ker N$ while killing the weight-$3$ quotient eigenvalue $q^{3/2}\gamma_1$. -/
theorem invEulerKerN_mixedRank3Blocks (q : ℝ) (γ₁ γ₂ : ℂ)
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (s : ℂ) :
    invEulerKerN q 3 (mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂) s =
      (1 - (((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * γ₁) * (q : ℂ) ^ (-s)) *
        (1 - ((q : ℂ) * γ₂) * (q : ℂ) ^ (-s)) := by
  have hk1 : kerNEigenvalue q 3 (steinbergBlock γ₁ hγ₁) =
      ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * γ₁ := by
    simp only [kerNEigenvalue, steinbergBlock_len, steinbergBlock_γ]
    norm_num
  have hk2 : kerNEigenvalue q 3 (unramifiedBlock γ₂ hγ₂) = (q : ℂ) * γ₂ := by
    have hq_one : q ^ (((3 : ℝ) - 1) / 2) = q := by
      have hexp : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
      rw [hexp, Real.rpow_one]
    simp [kerNEigenvalue, hq_one]
  simp [mixedRank3Blocks, hk1, hk2]
/-- Summary of the mixed $(2, 1)$ rank-$3$ witness: $\deg P_{\ker N} = 2$, monodromy-weight purity
is equivalent to $\|\gamma_1\| = 1 \wedge \|\gamma_2\| = 1$, and shattering any tempered $(2, 1)$
witness into three unramified blocks preserves all Frobenius traces while breaking purity. -/
theorem mixedRank3_purity_and_euler_summary {q : ℝ} (hq : 1 < q) (γ₁ γ₂ : ℂ)
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    (invEulerKerNPoly q 3 (mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂)).degree = 2 ∧
      (monodromyWeightPure q 3 (mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂) ↔ ‖γ₁‖ = 1 ∧ ‖γ₂‖ = 1) ∧
      (‖γ₁‖ = 1 ∧ ‖γ₂‖ = 1 →
        ¬ monodromyWeightPure q 3
          (shatterDecomposition q (lt_trans zero_lt_one hq)
            (mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂))) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  refine ⟨?_, ?_, ?_⟩
  · simpa [mixedRank3Blocks] using
      degree_invEulerKerNPoly hqpos 3 (mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂)
  · rw [monodromyWeightPure_iff_tempered hq]
    simp [isTemperedDecomposition, mixedRank3Blocks]
  · rintro ⟨h1, h2⟩
    have htemp : isTemperedDecomposition (mixedRank3Blocks γ₁ γ₂ hγ₁ hγ₂) := by
      simp [isTemperedDecomposition, mixedRank3Blocks, h1, h2]
    rw [monodromyWeightPure_shatterDecomposition_iff_unramified hq 3 htemp]
    intro hall
    have hlen := hall (steinbergBlock γ₁ hγ₁) (by simp [mixedRank3Blocks])
    simp at hlen

end GaloisRepresentations.SplitPlaceCompatibility.HarrisTaylorBridge
