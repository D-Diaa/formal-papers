module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Prime-Points Conjectures on Multivariate Integer Hypersurfaces

This module defines real-locus, smoothness, and local unit-solubility predicates for integer
multivariate polynomials `F : MvPolynomial (Fin n) ℤ`, together with the open five-splitting
prime-points conjecture in the multivariable Hardy–Littlewood–Bateman–Horn tradition
(Hardy–Littlewood 1923; Bateman–Horn 1962; Schinzel–Sierpiński 1958; Conrad 2002).

All definitions and basic properties in this module are formalized under standard Lean axioms; the
open prime-points conjecture is stated strictly as a `Prop` definition to be passed as an explicit
hypothesis to conditional results.

## Main declarations

- `PaperLib.MvPolynomial.realZeroLocusAbove`: the real zero locus
  `{x ∈ ℝⁿ : F(x) = 0 ∧ ∀ i, b < x i}`.
- `PaperLib.MvPolynomial.IsUnboundedSmoothRealComponentAbove`: predicate for an unbounded smooth
  connected component of `realZeroLocusAbove F b`.
- `PaperLib.MvPolynomial.HasUnboundedSmoothRealComponentAbove`: existence of such a component.
- `PaperLib.MvPolynomial.HasUnitLocalSolution`: local solubility of `F(x) = 0` in `((ZMod ℓ)ˣ)ⁿ`.
- `PaperLib.MvPolynomial.fiveSplitHypersurfacePoly`: the five-variable reciprocal-splitting
  polynomial `c * ∏ i, X i - R * ∑ i, ∏ j ≠ i, X j - 1`.
- `PaperLib.MvPolynomial.FiveSplittingPrimePointsConjecture`: the open prime-points conjecture
  asserting that every unbounded smooth real component above `p` of
  `fiveSplitHypersurfacePoly R c = 0` (with `c * p - R = 1`, `p` prime, `3 < p`, and local unit
  solutions modulo every prime `ℓ`) contains a point with pairwise distinct prime coordinates
  exceeding `p`.
- `PaperLib.MvPolynomial.hasUnitLocalSolution_X_sub_X`,
  `PaperLib.MvPolynomial.not_hasUnitLocalSolution_one`,
  `PaperLib.MvPolynomial.hasUnboundedSmoothRealComponentAbove_X_sub_X`: unconditional witnesses
  and non-vacuity checks under standard Lean axioms.

## References

- G. H. Hardy and J. E. Littlewood (1923), *Some problems of 'Partitio numerorum'; III: On the
  expression of a number as a sum of primes*, Acta Math. 44, 1–70, `doi:10.1007/bf02403921`.
- A. Schinzel and W. Sierpiński (1958), *Sur certaines hypothèses concernant les nombres premiers*,
  Acta Arith. 4, 185–208, `doi:10.4064/aa-4-3-185-208`.
- P. T. Bateman and R. A. Horn (1962), *A Heuristic Asymptotic Formula Concerning the Distribution
  of Prime Numbers*, Math. Comp. 16, 363–367, `doi:10.1090/s0025-5718-1962-0148632-7`.
- K. Conrad (2002), *Hardy–Littlewood constants*, Mathematical Properties of Sequences and Other
  Combinatorial Structures, Kluwer Acad. Publ., Boston, 133–154,
  `doi:10.1007/978-1-4615-0304-0_10`.
-/

public section

namespace PaperLib.MvPolynomial

/-! ### Real hypersurface loci and local unit solubility -/

/-- The real zero locus of `F : _root_.MvPolynomial (Fin n) ℤ` in the shifted positive orthant
`{x : Fin n → ℝ | _root_.MvPolynomial.aeval x F = 0 ∧ ∀ i, b < x i}`. -/
def realZeroLocusAbove {n : ℕ} (F : _root_.MvPolynomial (Fin n) ℤ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | _root_.MvPolynomial.aeval x F = 0 ∧ ∀ i : Fin n, b < x i}

/-- Definitional unfolding of `PaperLib.MvPolynomial.realZeroLocusAbove`. -/
theorem realZeroLocusAbove_def {n : ℕ} (F : _root_.MvPolynomial (Fin n) ℤ) (b : ℝ) :
    realZeroLocusAbove F b =
      {x | _root_.MvPolynomial.aeval x F = 0 ∧ ∀ i : Fin n, b < x i} := by
  rfl

@[simp]
theorem mem_realZeroLocusAbove {n : ℕ} {F : _root_.MvPolynomial (Fin n) ℤ} {b : ℝ}
    {x : Fin n → ℝ} :
    x ∈ realZeroLocusAbove F b ↔
      _root_.MvPolynomial.aeval x F = 0 ∧ ∀ i : Fin n, b < x i := by
  rfl

/-- A set `C ⊆ ℝⁿ` is an *unbounded smooth real component* of `F = 0` above `b` if `C` is a
connected component of `realZeroLocusAbove F b`, is unbounded, and has nonvanishing Fréchet
derivative of `x ↦ _root_.MvPolynomial.aeval x F` at every point of `C`. -/
def IsUnboundedSmoothRealComponentAbove {n : ℕ} (F : _root_.MvPolynomial (Fin n) ℤ) (b : ℝ)
    (C : Set (Fin n → ℝ)) : Prop :=
  (∃ x ∈ realZeroLocusAbove F b, C = connectedComponentIn (realZeroLocusAbove F b) x) ∧
    ¬ Bornology.IsBounded C ∧
    ∀ x ∈ C, fderiv ℝ (fun y : Fin n → ℝ ↦ _root_.MvPolynomial.aeval y F) x ≠ 0

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsUnboundedSmoothRealComponentAbove`. -/
theorem isUnboundedSmoothRealComponentAbove_def {n : ℕ} (F : _root_.MvPolynomial (Fin n) ℤ)
    (b : ℝ) (C : Set (Fin n → ℝ)) :
    IsUnboundedSmoothRealComponentAbove F b C =
      ((∃ x ∈ realZeroLocusAbove F b, C = connectedComponentIn (realZeroLocusAbove F b) x) ∧
        ¬ Bornology.IsBounded C ∧
        ∀ x ∈ C, fderiv ℝ (fun y : Fin n → ℝ ↦ _root_.MvPolynomial.aeval y F) x ≠ 0) := by
  rfl

theorem isUnboundedSmoothRealComponentAbove_iff {n : ℕ} {F : _root_.MvPolynomial (Fin n) ℤ}
    {b : ℝ} {C : Set (Fin n → ℝ)} :
    IsUnboundedSmoothRealComponentAbove F b C ↔
      (∃ x ∈ realZeroLocusAbove F b, C = connectedComponentIn (realZeroLocusAbove F b) x) ∧
        ¬ Bornology.IsBounded C ∧
        ∀ x ∈ C, fderiv ℝ (fun y : Fin n → ℝ ↦ _root_.MvPolynomial.aeval y F) x ≠ 0 := by
  rfl

theorem IsUnboundedSmoothRealComponentAbove.subset_locus {n : ℕ}
    {F : _root_.MvPolynomial (Fin n) ℤ} {b : ℝ} {C : Set (Fin n → ℝ)}
    (hC : IsUnboundedSmoothRealComponentAbove F b C) :
    C ⊆ realZeroLocusAbove F b := by
  rcases hC.1 with ⟨x, _, rfl⟩
  exact connectedComponentIn_subset (realZeroLocusAbove F b) x

theorem IsUnboundedSmoothRealComponentAbove.nonempty {n : ℕ}
    {F : _root_.MvPolynomial (Fin n) ℤ} {b : ℝ} {C : Set (Fin n → ℝ)}
    (hC : IsUnboundedSmoothRealComponentAbove F b C) :
    C.Nonempty := by
  rcases hC.1 with ⟨x, hx, rfl⟩
  exact ⟨x, mem_connectedComponentIn hx⟩

theorem IsUnboundedSmoothRealComponentAbove.isConnected {n : ℕ}
    {F : _root_.MvPolynomial (Fin n) ℤ} {b : ℝ} {C : Set (Fin n → ℝ)}
    (hC : IsUnboundedSmoothRealComponentAbove F b C) :
    IsConnected C := by
  rcases hC.1 with ⟨x, hx, rfl⟩
  exact isConnected_connectedComponentIn_iff.mpr hx

/-- Existence of an unbounded smooth real component of `F = 0` with all coordinates exceeding
`b`. -/
def HasUnboundedSmoothRealComponentAbove {n : ℕ} (F : _root_.MvPolynomial (Fin n) ℤ) (b : ℝ) :
    Prop :=
  ∃ C : Set (Fin n → ℝ), IsUnboundedSmoothRealComponentAbove F b C

/-- Definitional unfolding of `PaperLib.MvPolynomial.HasUnboundedSmoothRealComponentAbove`. -/
theorem hasUnboundedSmoothRealComponentAbove_def {n : ℕ} (F : _root_.MvPolynomial (Fin n) ℤ)
    (b : ℝ) :
    HasUnboundedSmoothRealComponentAbove F b =
      ∃ C : Set (Fin n → ℝ), IsUnboundedSmoothRealComponentAbove F b C := by
  rfl

theorem hasUnboundedSmoothRealComponentAbove_iff {n : ℕ} {F : _root_.MvPolynomial (Fin n) ℤ}
    {b : ℝ} :
    HasUnboundedSmoothRealComponentAbove F b ↔
      ∃ C : Set (Fin n → ℝ), IsUnboundedSmoothRealComponentAbove F b C := by
  rfl

/-- Local solubility of `F(x₁, …, xₙ) = 0` in the multiplicative unit torus `((ZMod ℓ)ˣ)ⁿ`. -/
def HasUnitLocalSolution {n : ℕ} (F : _root_.MvPolynomial (Fin n) ℤ) (ℓ : ℕ) : Prop :=
  ∃ x : Fin n → (ZMod ℓ)ˣ, _root_.MvPolynomial.aeval (fun i ↦ (x i : ZMod ℓ)) F = 0

/-- Definitional unfolding of `PaperLib.MvPolynomial.HasUnitLocalSolution`. -/
theorem hasUnitLocalSolution_def {n : ℕ} (F : _root_.MvPolynomial (Fin n) ℤ) (ℓ : ℕ) :
    HasUnitLocalSolution F ℓ =
      ∃ x : Fin n → (ZMod ℓ)ˣ, _root_.MvPolynomial.aeval (fun i ↦ (x i : ZMod ℓ)) F = 0 := by
  rfl

theorem hasUnitLocalSolution_iff {n : ℕ} {F : _root_.MvPolynomial (Fin n) ℤ} {ℓ : ℕ} :
    HasUnitLocalSolution F ℓ ↔
      ∃ x : Fin n → (ZMod ℓ)ˣ, _root_.MvPolynomial.aeval (fun i ↦ (x i : ZMod ℓ)) F = 0 := by
  rfl

/-! ### Five-splitting hypersurface polynomial and open prime-points conjecture -/

/-- The five-variable reciprocal-splitting hypersurface polynomial
`F_{R,c}(x₁, …, x₅) = c ∏ i, xᵢ - R ∑ i, ∏_{j ≠ i} xⱼ - 1`. -/
noncomputable def fiveSplitHypersurfacePoly (R c : ℕ) : _root_.MvPolynomial (Fin 5) ℤ :=
  _root_.MvPolynomial.C (c : ℤ) * (∏ i : Fin 5, _root_.MvPolynomial.X i) -
    _root_.MvPolynomial.C (R : ℤ) *
      (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, _root_.MvPolynomial.X j) - 1

/-- Definitional unfolding of `PaperLib.MvPolynomial.fiveSplitHypersurfacePoly`. -/
theorem fiveSplitHypersurfacePoly_def (R c : ℕ) :
    fiveSplitHypersurfacePoly R c =
      _root_.MvPolynomial.C (c : ℤ) * (∏ i : Fin 5, _root_.MvPolynomial.X i) -
        _root_.MvPolynomial.C (R : ℤ) *
          (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, _root_.MvPolynomial.X j) - 1 := by
  rfl

private theorem sum_prod_erase_fin5 {A : Type*} [CommRing A] (x : Fin 5 → A) :
    ∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, x j =
      x 1 * x 2 * x 3 * x 4 + x 0 * x 2 * x 3 * x 4 +
        x 0 * x 1 * x 3 * x 4 + x 0 * x 1 * x 2 * x 4 + x 0 * x 1 * x 2 * x 3 := by
  rw [Fin.sum_univ_five]
  have h0 : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have h1 : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
  have h2 : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
  have h3 : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
  have h4 : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
  rw [h0, h1, h2, h3, h4]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

/-- Explicit coordinate evaluation of `fiveSplitHypersurfacePoly R c` in any commutative ring. -/
theorem aeval_fiveSplitHypersurfacePoly {A : Type*} [CommRing A] (R c : ℕ) (x : Fin 5 → A) :
    _root_.MvPolynomial.aeval x (fiveSplitHypersurfacePoly R c) =
      (c : A) * (x 0 * x 1 * x 2 * x 3 * x 4) -
        (R : A) * (x 1 * x 2 * x 3 * x 4 + x 0 * x 2 * x 3 * x 4 +
          x 0 * x 1 * x 3 * x 4 + x 0 * x 1 * x 2 * x 4 + x 0 * x 1 * x 2 * x 3) - 1 := by
  rw [fiveSplitHypersurfacePoly_def, map_sub, map_sub, map_mul, map_mul, map_one, map_prod,
    map_sum, _root_.MvPolynomial.aeval_C, _root_.MvPolynomial.aeval_C]
  simp only [_root_.MvPolynomial.aeval_X, map_prod, eq_intCast, Int.cast_natCast]
  rw [Fin.prod_univ_five, sum_prod_erase_fin5]

/-- **Open five-splitting Hardy–Littlewood–Bateman–Horn prime-points conjecture**: for every
triple `(R, c, p)` with `c * p - R = 1`, `p` prime, and `3 < p`, if `C` is an unbounded smooth
positive real component of `fiveSplitHypersurfacePoly R c = 0` with all coordinates greater than
`p`, and `fiveSplitHypersurfacePoly R c = 0` has a solution in `((ZMod ℓ)ˣ)⁵` for every prime `ℓ`,
then `C` contains a point whose coordinates are pairwise distinct primes, all greater than `p`.

This is an open prime-points conjecture in the multivariable Hardy–Littlewood–Bateman–Horn
tradition (Hardy–Littlewood 1923; Bateman–Horn 1962; Schinzel–Sierpiński 1958; Conrad 2002); it is
neither proved nor a formal consequence of the classical one-variable Bateman–Horn conjecture. -/
def FiveSplittingPrimePointsConjecture : Prop :=
  ∀ (R c p : ℕ), (c : ℤ) * (p : ℤ) - (R : ℤ) = 1 → p.Prime → 3 < p →
    ∀ C : Set (Fin 5 → ℝ),
      IsUnboundedSmoothRealComponentAbove (fiveSplitHypersurfacePoly R c) (p : ℝ) C →
      (∀ ℓ : ℕ, ℓ.Prime → HasUnitLocalSolution (fiveSplitHypersurfacePoly R c) ℓ) →
      ∃ q : Fin 5 → ℕ,
        (∀ i, (q i).Prime) ∧ Function.Injective q ∧ (∀ i, p < q i) ∧
          (fun i ↦ (q i : ℝ)) ∈ C

/-- Definitional unfolding of `PaperLib.MvPolynomial.FiveSplittingPrimePointsConjecture`. -/
theorem fiveSplittingPrimePointsConjecture_def :
    FiveSplittingPrimePointsConjecture =
      ∀ (R c p : ℕ), (c : ℤ) * (p : ℤ) - (R : ℤ) = 1 → p.Prime → 3 < p →
        ∀ C : Set (Fin 5 → ℝ),
          IsUnboundedSmoothRealComponentAbove (fiveSplitHypersurfacePoly R c) (p : ℝ) C →
          (∀ ℓ : ℕ, ℓ.Prime → HasUnitLocalSolution (fiveSplitHypersurfacePoly R c) ℓ) →
          ∃ q : Fin 5 → ℕ,
            (∀ i, (q i).Prime) ∧ Function.Injective q ∧ (∀ i, p < q i) ∧
              (fun i ↦ (q i : ℝ)) ∈ C := by
  rfl

theorem fiveSplittingPrimePointsConjecture_iff :
    FiveSplittingPrimePointsConjecture ↔
      ∀ (R c p : ℕ), (c : ℤ) * (p : ℤ) - (R : ℤ) = 1 → p.Prime → 3 < p →
        ∀ C : Set (Fin 5 → ℝ),
          IsUnboundedSmoothRealComponentAbove (fiveSplitHypersurfacePoly R c) (p : ℝ) C →
          (∀ ℓ : ℕ, ℓ.Prime → HasUnitLocalSolution (fiveSplitHypersurfacePoly R c) ℓ) →
          ∃ q : Fin 5 → ℕ,
            (∀ i, (q i).Prime) ∧ Function.Injective q ∧ (∀ i, p < q i) ∧
              (fun i ↦ (q i : ℝ)) ∈ C := by
  rfl

/-! ### Unconditional non-vacuity and sharpness witnesses -/

/-- Positive local-solubility witness: `X₀ - X₁` has a unit solution in `((ZMod ℓ)ˣ)²` for every
modulus `ℓ`. -/
theorem hasUnitLocalSolution_X_sub_X (ℓ : ℕ) :
    HasUnitLocalSolution
      (_root_.MvPolynomial.X (0 : Fin 2) - _root_.MvPolynomial.X (1 : Fin 2) :
        _root_.MvPolynomial (Fin 2) ℤ) ℓ := by
  refine ⟨fun _ ↦ 1, ?_⟩
  simp

/-- Negative local-solubility witness: the constant polynomial `1` has no unit solution modulo any
prime `ℓ`. -/
theorem not_hasUnitLocalSolution_one {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ¬ HasUnitLocalSolution (1 : _root_.MvPolynomial (Fin 1) ℤ) ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rintro ⟨_, h⟩
  simp at h

/-- Positive real-component witness: the diagonal hyperplane `X₀ - X₁ = 0` has an unbounded smooth
real component above every real threshold `b`. -/
theorem hasUnboundedSmoothRealComponentAbove_X_sub_X (b : ℝ) :
    HasUnboundedSmoothRealComponentAbove
      (_root_.MvPolynomial.X (0 : Fin 2) - _root_.MvPolynomial.X (1 : Fin 2) :
        _root_.MvPolynomial (Fin 2) ℤ) b := by
  let F : _root_.MvPolynomial (Fin 2) ℤ := _root_.MvPolynomial.X 0 - _root_.MvPolynomial.X 1
  let f : (Fin 2 → ℝ) → ℝ := fun y ↦ _root_.MvPolynomial.aeval y F
  have hf_eq : f = fun y : Fin 2 → ℝ ↦ y 0 - y 1 := by
    funext y
    simp [f, F]
  let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![t, t]
  have hγ_cont : ContinuousOn γ (Set.Ioi b) := by
    rw [continuousOn_pi]
    intro i
    fin_cases i <;> exact continuousOn_id
  have hγ_mem : ∀ t ∈ Set.Ioi b, γ t ∈ realZeroLocusAbove F b := by
    intro t ht
    rw [mem_realZeroLocusAbove]
    refine ⟨?_, ?_⟩
    · simp [F, γ]
    · intro i
      fin_cases i <;> simpa [γ] using ht
  let x₀ : Fin 2 → ℝ := γ (b + 1)
  have hx₀ : x₀ ∈ realZeroLocusAbove F b := hγ_mem (b + 1) (by simp)
  let C : Set (Fin 2 → ℝ) := connectedComponentIn (realZeroLocusAbove F b) x₀
  have hImg_sub : γ '' Set.Ioi b ⊆ C := by
    have hpre : IsPreconnected (γ '' Set.Ioi b) :=
      (isConnected_Ioi (a := b)).isPreconnected.image γ hγ_cont
    refine hpre.subset_connectedComponentIn ⟨b + 1, by simp, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hγ_mem t ht
  have hC_unbdd : ¬ Bornology.IsBounded C := by
    intro hB
    have hB0 : Bornology.IsBounded (Function.eval (0 : Fin 2) '' C) :=
      (Bornology.forall_isBounded_image_eval_iff.mpr hB) 0
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hB0
    let t : ℝ := max b (max M 0) + 1
    have ht_mem : t ∈ Set.Ioi b := by
      simp only [Set.mem_Ioi, t]
      linarith [le_max_left b (max M 0)]
    have hnorm : ‖γ t 0‖ ≤ M := hM (γ t 0) ⟨γ t, hImg_sub ⟨t, ht_mem, rfl⟩, rfl⟩
    have h0_eq : ‖γ t 0‖ = t := by
      have ht_pos : 0 < t := by
        dsimp only [t]
        linarith [le_max_right b (max M 0), le_max_right M 0]
      simp [γ, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hM_le : M ≤ max b (max M 0) :=
      le_trans (le_max_left M 0) (le_max_right b (max M 0))
    linarith
  have hC_smooth : ∀ x ∈ C, fderiv ℝ f x ≠ 0 := by
    intro x _ hzero
    let v : Fin 2 → ℝ := Pi.single 0 1
    have hf_diff : DifferentiableAt ℝ f x := by
      rw [hf_eq]
      exact (differentiableAt_apply 0 x).sub (differentiableAt_apply 1 x)
    have hg : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
      have h0 : x + (0 : ℝ) • v = x := by simp
      have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
        rw [h0]
        exact hf_diff.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 hg
    have hlin : (fun t : ℝ ↦ f (x + t • v)) = fun t : ℝ ↦ (x 0 - x 1) + t := by
      funext t
      rw [hf_eq]
      simp [v]
      ring
    have hderiv_one : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) 1 0 := by
      rw [hlin]
      exact (hasDerivAt_id (0 : ℝ)).const_add (x 0 - x 1)
    have hval : fderiv ℝ f x v = 1 := hcomp.unique hderiv_one
    rw [hzero, zero_apply] at hval
    exact zero_ne_one hval
  exact ⟨C, ⟨x₀, hx₀, rfl⟩, hC_unbdd, hC_smooth⟩

end PaperLib.MvPolynomial
