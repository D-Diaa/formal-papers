module

public import PaperLib.Geometry.RealAlgebraic.Neuromanifold.TangentDimension
public import PaperLib.Geometry.RealAlgebraic.Dimension
public import PaperLib.Geometry.RealAlgebraic.LebesgueZero
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Projection

/-!
# Smoothness, Zariski-Open Rank Loci, and Semialgebraic Dimension of Polynomial Images

This module establishes the differential, measure-theoretic, and semialgebraic dimension theory
of polynomial maps `PaperLib.Neuromanifold.polynomialMap Q : (W → 𝕜) → (σ → 𝕜)` and their
Jacobians `PaperLib.Neuromanifold.parameterJacobian Q`:
* analyticity, $C^\infty$-smoothness, and Fréchet derivative identification with
  `PaperLib.Neuromanifold.parameterDifferential Q`;
* Lebesgue nullity, dense complements, and codimension-one semialgebraic dimension bounds for
  proper real algebraic sets and nonzero polynomial zero loci;
* algebraicity of bounded-rank Jacobian loci `{x | (parameterJacobian Q x).rank < k}` and
  Zariski openness, density, and full Lebesgue measure of the maximal-rank locus;
* the Jacobian dimension theorem computing `TauCeti.semialgebraicDim (polynomialMap Q '' U)` for
  nonempty open semialgebraic sets and Zariski-open subsets via the inverse function theorem and
  Sard's theorem, together with non-vacuity and openness-sharpness witnesses.

## Main declarations

- `PaperLib.MvPolynomial.analyticOnNhd_polynomialMap`,
  `PaperLib.MvPolynomial.contDiff_polynomialMap`,
  `PaperLib.MvPolynomial.hasFDerivAt_polynomialMap`,
  `PaperLib.MvPolynomial.fderiv_polynomialMap`,
  `PaperLib.MvPolynomial.surjective_fderiv_polynomialMap_iff`: smoothness and Fréchet
  differentials.
- `PaperLib.MvPolynomial.IsAlgebraicSet.volume_eq_zero`,
  `PaperLib.MvPolynomial.IsAlgebraicSet.dense_compl`,
  `PaperLib.MvPolynomial.semialgebraicDim_setOf_eval_eq_zero_lt`,
  `PaperLib.MvPolynomial.semialgebraicDim_setOf_eval_eq_zero_le_pred`: proper algebraic set bounds.
- `PaperLib.MvPolynomial.isAlgebraicSet_setOf_rank_lt_parameterJacobian`,
  `PaperLib.MvPolynomial.isOpen_setOf_le_rank_parameterJacobian`,
  `PaperLib.MvPolynomial.volume_setOf_rank_ne_max_parameterJacobian_eq_zero`,
  `PaperLib.MvPolynomial.isOpen_setOf_rank_eq_max_parameterJacobian`,
  `PaperLib.MvPolynomial.dense_setOf_rank_eq_max_parameterJacobian`: Jacobian rank loci.
- `PaperLib.MvPolynomial.semialgebraicDim_image_polynomialMap_of_isOpen`,
  `PaperLib.MvPolynomial.semialgebraicDim_range_polynomialMap_eq`,
  `PaperLib.MvPolynomial.semialgebraicDim_image_polynomialMap_zariskiOpen_eq`,
  `PaperLib.MvPolynomial.ae_semialgebraicDim_image_polynomialMap_zariskiOpen_eq`,
  `PaperLib.MvPolynomial.semialgebraicDim_image_polynomialMap_of_constant_rank`: Jacobian dimension
  theorem.

## References

* Jacek Bochnak, Michel Coste, and Marie-Françoise Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* Lou van den Dries, *Tame Topology and O-minimal Structures*, Cambridge University Press, 1998,
  DOI `10.1017/cbo9780511525919`.
* Robin Hartshorne, *Algebraic Geometry*, Springer-Verlag, New York, 1977,
  DOI `10.1007/978-1-4757-3849-0`.
* Boris S. Mityagin, *The Zero Set of a Real Analytic Function*, Mathematical Notes (2020),
  DOI `10.1134/s0001434620030189`.
-/

public section

open MeasureTheory Set

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open PaperLib.Neuromanifold

/-! ### Smoothness and Fréchet derivatives of polynomial maps -/

section SmoothnessAndFDeriv

variable {𝕜 W σ : Type*} [NontriviallyNormedField 𝕜] [Fintype W]

section Analytic

variable [Fintype σ]

/-- A finite family of multivariate polynomials defines a globally analytic map
`PaperLib.Neuromanifold.polynomialMap Q : (W → 𝕜) → (σ → 𝕜)`. -/
theorem analyticOnNhd_polynomialMap (Q : σ → MvPolynomial W 𝕜) :
    AnalyticOnNhd 𝕜 (PaperLib.Neuromanifold.polynomialMap Q) Set.univ := by
  have hdef : PaperLib.Neuromanifold.polynomialMap Q = fun x i ↦ eval x (Q i) := by
    funext x i
    exact PaperLib.Neuromanifold.polynomialMap_apply Q x i
  rw [hdef]
  exact TauCeti.analyticOnNhd_eval_family Q

/-- A finite family of multivariate polynomials defines a smooth (and analytic) map
`PaperLib.Neuromanifold.polynomialMap Q : (W → 𝕜) → (σ → 𝕜)` of arbitrary order
`n : WithTop ℕ∞`. -/
theorem contDiff_polynomialMap (Q : σ → MvPolynomial W 𝕜) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (PaperLib.Neuromanifold.polynomialMap Q) :=
  (analyticOnNhd_polynomialMap Q).contDiff

end Analytic

/-- The Fréchet derivative of `PaperLib.Neuromanifold.polynomialMap Q` at `x` is surjective if and
only if multiplication by `PaperLib.Neuromanifold.parameterJacobian Q x` is surjective. -/
theorem surjective_fderiv_polynomialMap_iff (Q : σ → MvPolynomial W 𝕜) (x : W → 𝕜) :
    Function.Surjective (fderiv 𝕜 (PaperLib.Neuromanifold.polynomialMap Q) x) ↔
      Function.Surjective (PaperLib.Neuromanifold.parameterJacobian Q x).mulVec := by
  have hdef : PaperLib.Neuromanifold.polynomialMap Q = fun y i ↦ eval y (Q i) := by
    funext y i
    exact PaperLib.Neuromanifold.polynomialMap_apply Q y i
  rw [hdef, TauCeti.surjective_fderiv_eval_family_iff, PaperLib.Neuromanifold.parameterJacobian_def]

variable [CompleteSpace 𝕜]

/-- Over a complete nontrivially normed field `𝕜`, `PaperLib.Neuromanifold.polynomialMap Q` has
Fréchet derivative at `x` given by the continuous linear map associated to
`PaperLib.Neuromanifold.parameterDifferential Q x`. -/
theorem hasFDerivAt_polynomialMap (Q : σ → MvPolynomial W 𝕜) (x : W → 𝕜) :
    HasFDerivAt (PaperLib.Neuromanifold.polynomialMap Q)
      (PaperLib.Neuromanifold.parameterDifferential Q x).toContinuousLinearMap x := by
  have hdef : PaperLib.Neuromanifold.polynomialMap Q = fun y i ↦ eval y (Q i) := by
    funext y i
    exact PaperLib.Neuromanifold.polynomialMap_apply Q y i
  have hlin :
      (ContinuousLinearMap.pi fun i ↦
        ∑ j, eval x (pderiv j (Q i)) •
          (ContinuousLinearMap.proj j : (W → 𝕜) →L[𝕜] 𝕜)) =
      (PaperLib.Neuromanifold.parameterDifferential Q x).toContinuousLinearMap := by
    ext v i
    simp [PaperLib.Neuromanifold.parameterDifferential_apply]
  rw [hdef, ← hlin]
  exact TauCeti.hasFDerivAt_eval_family Q x

/-- Over a complete nontrivially normed field `𝕜`, the Fréchet derivative of
`PaperLib.Neuromanifold.polynomialMap Q` at `x` equals
`(PaperLib.Neuromanifold.parameterDifferential Q x).toContinuousLinearMap`. -/
theorem fderiv_polynomialMap (Q : σ → MvPolynomial W 𝕜) (x : W → 𝕜) :
    fderiv 𝕜 (PaperLib.Neuromanifold.polynomialMap Q) x =
      (PaperLib.Neuromanifold.parameterDifferential Q x).toContinuousLinearMap :=
  (hasFDerivAt_polynomialMap Q x).fderiv

end SmoothnessAndFDeriv

/-! ### Zero sets and proper real algebraic sets -/

section ProperAlgebraicZeroSets

/-- Every proper real algebraic subset `V ≠ Set.univ` of `σ → ℝ` (`[Fintype σ]`) has Lebesgue
measure zero. -/
theorem IsAlgebraicSet.volume_eq_zero {σ : Type*} [Fintype σ] {V : Set (σ → ℝ)}
    (hV : IsAlgebraicSet ℝ V) (hVne : V ≠ Set.univ) :
    volume V = 0 := by
  obtain ⟨p, rfl⟩ := isAlgebraicSet_iff_exists_eval_eq_zero.mp hV
  have hp : ∃ x : σ → ℝ, eval x p ≠ 0 := by
    by_contra! hzero
    exact hVne (Set.eq_univ_iff_forall.mpr hzero)
  exact volume_setOf_eval_eq_zero (ne_zero_of_exists_eval_ne_zero hp)

/-- Almost every point of `σ → ℝ` (`[Fintype σ]`) lies outside any proper real algebraic subset
`V ≠ Set.univ`. -/
theorem IsAlgebraicSet.ae_notMem {σ : Type*} [Fintype σ] {V : Set (σ → ℝ)}
    (hV : IsAlgebraicSet ℝ V) (hVne : V ≠ Set.univ) :
    ∀ᵐ x : σ → ℝ ∂volume, x ∉ V := by
  rw [ae_iff]
  simpa only [Classical.not_not, Set.ofPred_mem_eq] using IsAlgebraicSet.volume_eq_zero hV hVne

/-- Every proper real algebraic subset `V ≠ Set.univ` of `σ → ℝ` (`[Finite σ]`) has empty
interior. -/
theorem IsAlgebraicSet.interior_eq_empty {σ : Type*} [Finite σ] {V : Set (σ → ℝ)}
    (hV : IsAlgebraicSet ℝ V) (hVne : V ≠ Set.univ) :
    interior V = ∅ := by
  let _ : Fintype σ := Fintype.ofFinite σ
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  exact isOpen_interior.measure_ne_zero volume ⟨x, hx⟩
    (measure_mono_null interior_subset (IsAlgebraicSet.volume_eq_zero hV hVne))

/-- The complement of any proper real algebraic subset `V ≠ Set.univ` of `σ → ℝ` (`[Finite σ]`)
is dense. -/
theorem IsAlgebraicSet.dense_compl {σ : Type*} [Finite σ] {V : Set (σ → ℝ)}
    (hV : IsAlgebraicSet ℝ V) (hVne : V ≠ Set.univ) :
    Dense Vᶜ :=
  interior_eq_empty_iff_dense_compl.mp (IsAlgebraicSet.interior_eq_empty hV hVne)

private lemma semialgebraicDim_le_pred_of_lt {m : ℕ} (hm : 0 < m) {s : Set (Fin m → ℝ)}
    (hlt : TauCeti.semialgebraicDim s < m) :
    TauCeti.semialgebraicDim s ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨d, _, hd⟩ := TauCeti.exists_natCast_eq_semialgebraicDim hne
    have hdm : d < m := by exact_mod_cast hd ▸ hlt
    have : d ≤ m - 1 := by omega
    rw [hd]
    exact_mod_cast this

/-- The zero locus `{x : Fin m → ℝ | eval x p = 0}` of a nonzero polynomial
`p : MvPolynomial (Fin m) ℝ` has semialgebraic dimension strictly less than `m`. -/
theorem semialgebraicDim_setOf_eval_eq_zero_lt {m : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ≠ 0) :
    TauCeti.semialgebraicDim {x : Fin m → ℝ | eval x p = 0} < m := by
  let V : Set (Fin m → ℝ) := {x : Fin m → ℝ | eval x p = 0}
  have hVsa : TauCeti.IsSemialgebraic V :=
    (isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨p, rfl⟩).isSemialgebraic
  have hint : interior V = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    exact isOpen_interior.measure_ne_zero volume ⟨x, hx⟩
      (measure_mono_null interior_subset (volume_setOf_eval_eq_zero hp))
  refine lt_of_le_of_ne (TauCeti.semialgebraicDim_le V) fun heq ↦ ?_
  exact (hVsa.semialgebraicDim_eq_natCast_iff_interior_nonempty.mp heq).ne_empty hint

/-- When `0 < m`, the zero locus `{x : Fin m → ℝ | eval x p = 0}` of a nonzero polynomial
`p : MvPolynomial (Fin m) ℝ` has semialgebraic dimension at most `m - 1`. -/
theorem semialgebraicDim_setOf_eval_eq_zero_le_pred {m : ℕ} (hm : 0 < m)
    {p : MvPolynomial (Fin m) ℝ} (hp : p ≠ 0) :
    TauCeti.semialgebraicDim {x : Fin m → ℝ | eval x p = 0} ≤ ((m - 1 : ℕ) : WithBot ℕ∞) :=
  semialgebraicDim_le_pred_of_lt hm (semialgebraicDim_setOf_eval_eq_zero_lt hp)

/-- Every proper real algebraic subset `V ≠ Set.univ` of `Fin m → ℝ` has semialgebraic dimension
strictly less than `m`. -/
theorem IsAlgebraicSet.semialgebraicDim_lt {m : ℕ} {V : Set (Fin m → ℝ)}
    (hV : IsAlgebraicSet ℝ V) (hVne : V ≠ Set.univ) :
    TauCeti.semialgebraicDim V < m := by
  obtain ⟨p, rfl⟩ := isAlgebraicSet_iff_exists_eval_eq_zero.mp hV
  have hp : ∃ x : Fin m → ℝ, eval x p ≠ 0 := by
    by_contra! hzero
    exact hVne (Set.eq_univ_iff_forall.mpr hzero)
  exact semialgebraicDim_setOf_eval_eq_zero_lt (ne_zero_of_exists_eval_ne_zero hp)

/-- When `0 < m`, every proper real algebraic subset `V ≠ Set.univ` of `Fin m → ℝ` has
semialgebraic dimension at most `m - 1`. -/
theorem IsAlgebraicSet.semialgebraicDim_le_pred {m : ℕ} (hm : 0 < m) {V : Set (Fin m → ℝ)}
    (hV : IsAlgebraicSet ℝ V) (hVne : V ≠ Set.univ) :
    TauCeti.semialgebraicDim V ≤ ((m - 1 : ℕ) : WithBot ℕ∞) :=
  semialgebraicDim_le_pred_of_lt hm (IsAlgebraicSet.semialgebraicDim_lt hV hVne)

end ProperAlgebraicZeroSets

/-! ### Zariski-open rank loci of the parameter Jacobian -/

section ParameterJacobianRankLocus

/-- For any polynomial family `Q : σ → MvPolynomial W K` over a field `K` (`[Finite σ]` and
`[Fintype W]`) and any `k : ℕ`, the low-rank locus `{x | (parameterJacobian Q x).rank < k}` is an
affine algebraic set over `K`. -/
theorem isAlgebraicSet_setOf_rank_lt_parameterJacobian {K W σ : Type*} [Field K] [Finite σ]
    [Fintype W] (Q : σ → MvPolynomial W K) (k : ℕ) :
    IsAlgebraicSet K {x : W → K | (PaperLib.Neuromanifold.parameterJacobian Q x).rank < k} := by
  let q : σ × W → MvPolynomial W K := fun ij ↦ pderiv ij.2 (Q ij.1)
  have hpre :
      {x : W → K | (PaperLib.Neuromanifold.parameterJacobian Q x).rank < k} =
        (fun (x : W → K) (ij : σ × W) ↦ eval x (q ij)) ⁻¹'
          {A : σ × W → K | (Matrix.of (Function.curry A)).rank < k} := by
    ext x
    have hmat :
        Matrix.of (Function.curry fun ij : σ × W ↦ eval x (q ij)) =
          PaperLib.Neuromanifold.parameterJacobian Q x := by
      ext i j
      exact (PaperLib.Neuromanifold.parameterJacobian_apply Q x i j).symm
    simp only [mem_ofPred_eq, mem_preimage, hmat]
  rw [hpre]
  exact (Matrix.isAlgebraicSet_setOf_rank_lt K k).preimage_eval q

/-- Over a `T₁` topological field `K`, the lower-bounded Jacobian rank locus
`{x : W → K | k ≤ (parameterJacobian Q x).rank}` is open (in fact Zariski open). -/
theorem isOpen_setOf_le_rank_parameterJacobian {K W σ : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T1Space K] [Finite σ] [Fintype W] (Q : σ → MvPolynomial W K)
    (k : ℕ) :
    IsOpen {x : W → K | k ≤ (PaperLib.Neuromanifold.parameterJacobian Q x).rank} := by
  have hcompl :
      {x : W → K | k ≤ (PaperLib.Neuromanifold.parameterJacobian Q x).rank} =
        {x : W → K | (PaperLib.Neuromanifold.parameterJacobian Q x).rank < k}ᶜ := by
    ext x
    simp [not_lt]
  rw [hcompl]
  exact (isAlgebraicSet_setOf_rank_lt_parameterJacobian Q k).isClosed.isOpen_compl

/-- Over a linearly ordered field `R`, the low-rank locus
`{x : W → R | (parameterJacobian Q x).rank < k}` is semialgebraic. -/
theorem isSemialgebraic_setOf_rank_lt_parameterJacobian {R W σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] [Fintype W] (Q : σ → MvPolynomial W R) (k : ℕ) :
    TauCeti.IsSemialgebraic
      {x : W → R | (PaperLib.Neuromanifold.parameterJacobian Q x).rank < k} :=
  (isAlgebraicSet_setOf_rank_lt_parameterJacobian Q k).isSemialgebraic

/-- Over a linearly ordered field `R`, the lower-bounded Jacobian rank locus
`{x : W → R | k ≤ (parameterJacobian Q x).rank}` is semialgebraic. -/
theorem isSemialgebraic_setOf_le_rank_parameterJacobian {R W σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] [Fintype W] (Q : σ → MvPolynomial W R) (k : ℕ) :
    TauCeti.IsSemialgebraic
      {x : W → R | k ≤ (PaperLib.Neuromanifold.parameterJacobian Q x).rank} := by
  have hcompl :
      {x : W → R | k ≤ (PaperLib.Neuromanifold.parameterJacobian Q x).rank} =
        {x : W → R | (PaperLib.Neuromanifold.parameterJacobian Q x).rank < k}ᶜ := by
    ext x
    simp [not_lt]
  rw [hcompl]
  exact (isSemialgebraic_setOf_rank_lt_parameterJacobian Q k).compl

/-- The set of Jacobian ranks `(parameterJacobian Q x).rank` over `x ∈ U` is bounded above. -/
theorem bddAbove_image_rank_parameterJacobian {K W σ : Type*} [Field K] [Fintype W]
    (Q : σ → MvPolynomial W K) (U : Set (W → K)) :
    BddAbove ((fun x ↦ (PaperLib.Neuromanifold.parameterJacobian Q x).rank) '' U) := by
  refine ⟨Fintype.card W, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact PaperLib.Neuromanifold.rank_parameterJacobian_le_card Q x

/-- On any nonempty subset `U ⊆ W → K`, the supremum of `(parameterJacobian Q x).rank` over `U`
is attained at some `x₀ ∈ U`. -/
theorem exists_mem_rank_parameterJacobian_eq_sSup {K W σ : Type*} [Field K] [Fintype W]
    (Q : σ → MvPolynomial W K) {U : Set (W → K)} (hUne : U.Nonempty) :
    ∃ x₀ ∈ U,
      (PaperLib.Neuromanifold.parameterJacobian Q x₀).rank =
        sSup ((fun x ↦ (PaperLib.Neuromanifold.parameterJacobian Q x).rank) '' U) :=
  Nat.sSup_mem (hUne.image _) (bddAbove_image_rank_parameterJacobian Q U)

/-- Globally on `W → K`, the maximal Jacobian rank is attained at some parameter `x₀ : W → K`. -/
theorem exists_rank_parameterJacobian_eq_sSup {K W σ : Type*} [Field K] [Fintype W]
    (Q : σ → MvPolynomial W K) :
    ∃ x₀ : W → K,
      (PaperLib.Neuromanifold.parameterJacobian Q x₀).rank =
        sSup (Set.range fun x : W → K ↦ (PaperLib.Neuromanifold.parameterJacobian Q x).rank) := by
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_rank_parameterJacobian_eq_sSup Q Set.univ_nonempty
  simp only [Set.image_univ] at hx₀
  exact ⟨x₀, hx₀⟩

private lemma setOf_rank_ne_max_eq_setOf_rank_lt {K W σ : Type*} [Field K] [Fintype W]
    (Q : σ → MvPolynomial W K) :
    {x : W → K |
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≠
          sSup (Set.range fun y : W → K ↦ (PaperLib.Neuromanifold.parameterJacobian Q y).rank)} =
      {x : W → K |
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank <
          sSup (Set.range fun y : W → K ↦
            (PaperLib.Neuromanifold.parameterJacobian Q y).rank)} := by
  have hbdd :
      BddAbove (Set.range fun y : W → K ↦ (PaperLib.Neuromanifold.parameterJacobian Q y).rank) := by
    simpa only [Set.image_univ] using bddAbove_image_rank_parameterJacobian Q Set.univ
  ext x
  simp only [mem_ofPred_eq]
  have hle :
      (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≤
        sSup (Set.range fun y : W → K ↦ (PaperLib.Neuromanifold.parameterJacobian Q y).rank) :=
    le_csSup hbdd (Set.mem_range_self x)
  exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ne_of_lt hlt⟩

/-- The locus where `parameterJacobian Q x` fails to achieve its global maximum rank is a proper
algebraic subset of `W → K`. -/
theorem isAlgebraicSet_setOf_rank_ne_max_parameterJacobian {K W σ : Type*} [Field K] [Finite σ]
    [Fintype W] (Q : σ → MvPolynomial W K) :
    IsAlgebraicSet K
      {x : W → K |
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≠
          sSup (Set.range fun y : W → K ↦
            (PaperLib.Neuromanifold.parameterJacobian Q y).rank)} := by
  rw [setOf_rank_ne_max_eq_setOf_rank_lt]
  exact isAlgebraicSet_setOf_rank_lt_parameterJacobian Q _

private lemma setOf_rank_ne_max_ne_univ {K W σ : Type*} [Field K] [Fintype W]
    (Q : σ → MvPolynomial W K) :
    {x : W → K |
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≠
          sSup (Set.range fun y : W → K ↦ (PaperLib.Neuromanifold.parameterJacobian Q y).rank)} ≠
      Set.univ := by
  obtain ⟨x₀, hx₀⟩ := exists_rank_parameterJacobian_eq_sSup Q
  intro huniv
  have hxmem : x₀ ∈ {x : W → K |
      (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≠
        sSup (Set.range fun y : W → K ↦ (PaperLib.Neuromanifold.parameterJacobian Q y).rank)} :=
    huniv ▸ Set.mem_univ x₀
  exact hxmem hx₀

private lemma setOf_rank_eq_max_eq_compl {K W σ : Type*} [Field K] [Fintype W]
    (Q : σ → MvPolynomial W K) :
    {x : W → K |
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank =
          sSup (Set.range fun y : W → K ↦ (PaperLib.Neuromanifold.parameterJacobian Q y).rank)} =
      {x : W → K |
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≠
          sSup (Set.range fun y : W → K ↦
            (PaperLib.Neuromanifold.parameterJacobian Q y).rank)}ᶜ := by
  ext x
  simp

/-- Over `ℝ`, the locus where `parameterJacobian Q x` fails to achieve its maximum rank has
Lebesgue measure zero. -/
theorem volume_setOf_rank_ne_max_parameterJacobian_eq_zero {W σ : Type*} [Finite σ] [Fintype W]
    (Q : σ → MvPolynomial W ℝ) :
    volume
      {x : W → ℝ |
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≠
          sSup (Set.range fun y : W → ℝ ↦ (PaperLib.Neuromanifold.parameterJacobian Q y).rank)} =
      0 :=
  IsAlgebraicSet.volume_eq_zero
    (isAlgebraicSet_setOf_rank_ne_max_parameterJacobian Q) (setOf_rank_ne_max_ne_univ Q)

/-- Over a `T₁` topological field `K`, the locus where `parameterJacobian Q x` attains its global
maximum rank is open (in fact Zariski open). -/
theorem isOpen_setOf_rank_eq_max_parameterJacobian {K W σ : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T1Space K] [Finite σ] [Fintype W] (Q : σ → MvPolynomial W K) :
    IsOpen
      {x : W → K |
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank =
          sSup (Set.range fun y : W → K ↦
            (PaperLib.Neuromanifold.parameterJacobian Q y).rank)} := by
  rw [setOf_rank_eq_max_eq_compl]
  exact (isAlgebraicSet_setOf_rank_ne_max_parameterJacobian Q).isClosed.isOpen_compl

/-- Over `ℝ`, the locus where `parameterJacobian Q x` attains its global maximum rank is dense
(as well as open). -/
theorem dense_setOf_rank_eq_max_parameterJacobian {W σ : Type*} [Finite σ] [Fintype W]
    (Q : σ → MvPolynomial W ℝ) :
    Dense
      {x : W → ℝ |
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank =
          sSup (Set.range fun y : W → ℝ ↦
            (PaperLib.Neuromanifold.parameterJacobian Q y).rank)} := by
  rw [setOf_rank_eq_max_eq_compl]
  exact IsAlgebraicSet.dense_compl
    (isAlgebraicSet_setOf_rank_ne_max_parameterJacobian Q) (setOf_rank_ne_max_ne_univ Q)

/-- On any nonempty open subset `U ⊆ W → ℝ`, the supremum of `(parameterJacobian Q x).rank` over
`U` equals the global maximum rank of `parameterJacobian Q`. -/
theorem sSup_image_rank_parameterJacobian_of_isOpen {W σ : Type*} [Finite σ] [Fintype W]
    (Q : σ → MvPolynomial W ℝ) {U : Set (W → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    sSup ((fun x ↦ (PaperLib.Neuromanifold.parameterJacobian Q x).rank) '' U) =
      sSup (Set.range fun x : W → ℝ ↦ (PaperLib.Neuromanifold.parameterJacobian Q x).rank) := by
  have hbdd :
      BddAbove (Set.range fun x : W → ℝ ↦ (PaperLib.Neuromanifold.parameterJacobian Q x).rank) := by
    simpa only [Set.image_univ] using bddAbove_image_rank_parameterJacobian Q Set.univ
  obtain ⟨x₀, hx₀M, hx₀U⟩ :=
    (dense_setOf_rank_eq_max_parameterJacobian Q).exists_mem_open hU hUne
  refine le_antisymm ?_ ?_
  · refine csSup_le (hUne.image _) ?_
    rintro _ ⟨x, _, rfl⟩
    exact le_csSup hbdd (Set.mem_range_self x)
  · rw [← Set.mem_ofPred_eq.mp hx₀M]
    exact le_csSup (bddAbove_image_rank_parameterJacobian Q U) (Set.mem_image_of_mem _ hx₀U)

end ParameterJacobianRankLocus

/-! ### The Jacobian dimension theorem for polynomial images -/

section JacobianDimensionTheorem

private lemma injective_row_of_submatrix_det_ne_zero {m n r : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {rowIdx : Fin r → Fin n} {colIdx : Fin r → Fin m}
    (hdet : (A.submatrix rowIdx colIdx).det ≠ 0) :
    Function.Injective rowIdx := by
  intro a b hab
  by_contra hne
  refine hdet (Matrix.det_zero_of_row_eq hne ?_)
  funext j
  simp [Matrix.submatrix_apply, hab]

private lemma natCast_le_semialgebraicDim_image_of_isOpen {m n r : ℕ}
    (Q : Fin n → MvPolynomial (Fin m) ℝ) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hUsa : TauCeti.IsSemialgebraic U) {x₀ : Fin m → ℝ} (hx₀U : x₀ ∈ U)
    (hr : r ≤ (PaperLib.Neuromanifold.parameterJacobian Q x₀).rank) :
    (r : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim (PaperLib.Neuromanifold.polynomialMap Q '' U) := by
  classical
  obtain ⟨rowIdx, colIdx, hdet⟩ := Matrix.le_rank_iff_exists_submatrix_det_ne_zero.mp hr
  have hrow_inj : Function.Injective rowIdx := injective_row_of_submatrix_det_ne_zero hdet
  let ι : (Fin r → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun t ↦ ∑ j : Fin r, t j • Pi.single (colIdx j) (1 : ℝ)
      map_add' := fun t₁ t₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c t ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let L₁ : (Fin r → ℝ) →L[ℝ] (Fin m → ℝ) := ι.toContinuousLinearMap
  let φ : (Fin r → ℝ) → (Fin m → ℝ) := fun t ↦ x₀ + L₁ t
  have hφ0 : φ 0 = x₀ := by simp [φ]
  have hφ_cont : Continuous φ := continuous_const.add L₁.continuous
  have hφ_deriv : HasFDerivAt φ L₁ 0 := by
    have h0 : HasFDerivAt (fun _ : Fin r → ℝ ↦ x₀) (0 : (Fin r → ℝ) →L[ℝ] (Fin m → ℝ)) 0 :=
      hasFDerivAt_const x₀ 0
    convert h0.add L₁.hasFDerivAt using 1
    simp
  let π : (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (rowIdx i)
  let g : (Fin r → ℝ) → (Fin r → ℝ) := π ∘ PaperLib.Neuromanifold.polynomialMap Q ∘ φ
  let M : Matrix (Fin r) (Fin r) ℝ :=
    (PaperLib.Neuromanifold.parameterJacobian Q x₀).submatrix rowIdx colIdx
  let uM : (Matrix (Fin r) (Fin r) ℝ)ˣ := Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr hdet)
  let eLin : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
    { toLinearMap := M.mulVecLin
      invFun := (↑uM⁻¹ : Matrix (Fin r) (Fin r) ℝ).mulVecLin
      left_inv := fun v ↦ by
        change Matrix.mulVec (↑uM⁻¹ : Matrix (Fin r) (Fin r) ℝ) (Matrix.mulVec M v) = v
        rw [Matrix.mulVec_mulVec]
        have hmul : (↑uM⁻¹ : Matrix (Fin r) (Fin r) ℝ) * M = 1 := by
          change (↑uM⁻¹ : Matrix (Fin r) (Fin r) ℝ) * (↑uM : Matrix (Fin r) (Fin r) ℝ) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hmul, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change Matrix.mulVec M (Matrix.mulVec (↑uM⁻¹ : Matrix (Fin r) (Fin r) ℝ) v) = v
        rw [Matrix.mulVec_mulVec]
        have hmul : M * (↑uM⁻¹ : Matrix (Fin r) (Fin r) ℝ) = 1 := by
          change (↑uM : Matrix (Fin r) (Fin r) ℝ) * (↑uM⁻¹ : Matrix (Fin r) (Fin r) ℝ) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hmul, Matrix.one_mulVec] }
  let g' : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ) := eLin.toContinuousLinearEquiv
  have hg'_eq :
      (g' : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) =
        π.comp
          ((PaperLib.Neuromanifold.parameterDifferential Q x₀).toContinuousLinearMap.comp L₁) := by
    ext t i
    change (Matrix.mulVec M t) i =
      (PaperLib.Neuromanifold.parameterDifferential Q x₀
        (∑ j : Fin r, t j • Pi.single (colIdx j) 1)) (rowIdx i)
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      PaperLib.Neuromanifold.parameterDifferential_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, PaperLib.Neuromanifold.parameterJacobian_apply, M]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (colIdx j)]
    · simp [mul_comm]
    · intro a _ ha
      simp [ha]
    · simp
  have hg_deriv : HasFDerivAt g (g' : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) 0 := by
    rw [hg'_eq]
    have hpoly :
        HasFDerivAt (PaperLib.Neuromanifold.polynomialMap Q)
          (PaperLib.Neuromanifold.parameterDifferential Q x₀).toContinuousLinearMap (φ 0) := by
      rw [hφ0]
      exact hasFDerivAt_polynomialMap Q x₀
    exact π.hasFDerivAt.comp 0 (hpoly.comp 0 hφ_deriv)
  have hg_smooth : ContDiffAt ℝ (⊤ : ℕ∞) g 0 := by
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      π.contDiff.comp ((contDiff_polynomialMap Q).comp (contDiff_const.add L₁.contDiff))
    exact hg_cd.contDiffAt
  let ψ := hg_smooth.toOpenPartialHomeomorph g hg_deriv (by norm_num)
  let V : Set (Fin r → ℝ) := ψ.source ∩ φ ⁻¹' U
  have hV_open : IsOpen V := ψ.open_source.inter (hU.preimage hφ_cont)
  have h0V : (0 : Fin r → ℝ) ∈ V :=
    ⟨hg_smooth.mem_toOpenPartialHomeomorph_source hg_deriv _, by simpa [hφ0] using hx₀U⟩
  have himg_open : IsOpen (g '' V) := by
    have hcoe : (ψ : (Fin r → ℝ) → (Fin r → ℝ)) = g :=
      hg_smooth.toOpenPartialHomeomorph_coe hg_deriv _
    rw [← hcoe]
    exact ψ.isOpen_image_of_subset_source hV_open Set.inter_subset_left
  have himg_sub :
      g '' V ⊆
        (fun y : Fin n → ℝ ↦ y ∘ rowIdx) '' (PaperLib.Neuromanifold.polynomialMap Q '' U) := by
    rintro _ ⟨t, htV, rfl⟩
    exact ⟨PaperLib.Neuromanifold.polynomialMap Q (φ t), ⟨φ t, htV.2, rfl⟩, rfl⟩
  have hint :
      (interior ((fun y : Fin n → ℝ ↦ y ∘ rowIdx) ''
        (PaperLib.Neuromanifold.polynomialMap Q '' U))).Nonempty :=
    ⟨g 0, interior_mono himg_sub (himg_open.interior_eq.symm ▸ Set.mem_image_of_mem g h0V)⟩
  have himg_sa : TauCeti.IsSemialgebraic (PaperLib.Neuromanifold.polynomialMap Q '' U) :=
    PaperLib.Neuromanifold.isSemialgebraic_image_polynomialMap Q hUsa
  exact himg_sa.natCast_le_semialgebraicDim_iff.mpr ⟨rowIdx, hrow_inj, hint⟩

private lemma semialgebraicDim_image_le_of_isOpen {m n r : ℕ}
    (Q : Fin n → MvPolynomial (Fin m) ℝ) {U : Set (Fin m → ℝ)} (hUne : U.Nonempty)
    (hUsa : TauCeti.IsSemialgebraic U)
    (hr : ∀ x ∈ U, (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≤ r) :
    TauCeti.semialgebraicDim (PaperLib.Neuromanifold.polynomialMap Q '' U) ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨d, _, hd⟩ := TauCeti.exists_natCast_eq_semialgebraicDim (hUne.image _)
  have hrd : r < d := by exact_mod_cast hd ▸ hlt
  have himg_sa : TauCeti.IsSemialgebraic (PaperLib.Neuromanifold.polynomialMap Q '' U) :=
    PaperLib.Neuromanifold.isSemialgebraic_image_polynomialMap Q hUsa
  obtain ⟨ι, _, hint⟩ := himg_sa.natCast_le_semialgebraicDim_iff.mp (le_of_eq hd.symm)
  let f : (Fin m → ℝ) → (Fin d → ℝ) := fun x ↦ (PaperLib.Neuromanifold.polynomialMap Q x) ∘ ι
  have hf_eq : f = PaperLib.Neuromanifold.polynomialMap (Q ∘ ι) := by
    funext x i
    simp [f, PaperLib.Neuromanifold.polynomialMap_apply]
  have hf_smooth : ∀ x ∈ U, ContDiffAt ℝ (⊤ : WithTop ℕ∞) f x := by
    intro x _
    rw [hf_eq]
    exact (contDiff_polynomialMap (Q ∘ ι)).contDiffAt
  have hcrit : U ⊆ U ∩ {x : Fin m → ℝ | ¬ Function.Surjective (fderiv ℝ f x)} := by
    intro x hxU
    refine ⟨hxU, fun hsurj ↦ ?_⟩
    rw [hf_eq, surjective_fderiv_polynomialMap_iff, Matrix.mulVec_surjective_iff_rank_eq_card,
      Fintype.card_fin] at hsurj
    have hjac :
        PaperLib.Neuromanifold.parameterJacobian (Q ∘ ι) x =
          (PaperLib.Neuromanifold.parameterJacobian Q x).submatrix ι id := by
      ext i j
      simp [PaperLib.Neuromanifold.parameterJacobian_apply]
    have hrank_le :
        (PaperLib.Neuromanifold.parameterJacobian (Q ∘ ι) x).rank ≤
          (PaperLib.Neuromanifold.parameterJacobian Q x).rank := by
      rw [hjac]
      exact Matrix.rank_submatrix_le _ _ _
    have : d ≤ r := hsurj ▸ hrank_le.trans (hr x hxU)
    omega
  have himg_eq :
      (fun y : Fin n → ℝ ↦ y ∘ ι) '' (PaperLib.Neuromanifold.polynomialMap Q '' U) = f '' U :=
    Set.image_image _ _ _
  have hemp : interior (f '' (U ∩ {x : Fin m → ℝ | ¬ Function.Surjective (fderiv ℝ f x)})) = ∅ :=
    TauCeti.interior_image_criticalPoints_eq_empty hf_smooth le_top
  have hbot :
      interior ((fun y : Fin n → ℝ ↦ y ∘ ι) '' (PaperLib.Neuromanifold.polynomialMap Q '' U)) =
        ∅ := by
    rw [himg_eq]
    exact Set.subset_empty_iff.mp (hemp ▸ interior_mono (Set.image_mono hcrit))
  exact hint.ne_empty hbot

/-- **Jacobian dimension theorem for nonempty open semialgebraic sets**: for any polynomial map
`PaperLib.Neuromanifold.polynomialMap Q : (Fin m → ℝ) → (Fin n → ℝ)` and any nonempty open
semialgebraic set `U ⊆ Fin m → ℝ`, the semialgebraic dimension of `polynomialMap Q '' U` equals
the maximal rank of `parameterJacobian Q x` over `x ∈ U`. -/
theorem semialgebraicDim_image_polynomialMap_of_isOpen {m n : ℕ}
    (Q : Fin n → MvPolynomial (Fin m) ℝ) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hUne : U.Nonempty) (hUsa : TauCeti.IsSemialgebraic U) :
    TauCeti.semialgebraicDim (PaperLib.Neuromanifold.polynomialMap Q '' U) =
      (sSup ((fun x ↦ (PaperLib.Neuromanifold.parameterJacobian Q x).rank) '' U) : ℕ) := by
  obtain ⟨x₀, hx₀U, hx₀_eq⟩ := exists_mem_rank_parameterJacobian_eq_sSup Q hUne
  have hle :
      ∀ x ∈ U,
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≤
          sSup ((fun y ↦ (PaperLib.Neuromanifold.parameterJacobian Q y).rank) '' U) :=
    fun x hx ↦
      le_csSup (bddAbove_image_rank_parameterJacobian Q U) (Set.mem_image_of_mem _ hx)
  exact le_antisymm
    (semialgebraicDim_image_le_of_isOpen Q hUne hUsa hle)
    (natCast_le_semialgebraicDim_image_of_isOpen Q hU hUsa hx₀U hx₀_eq.ge)

/-- **Global Jacobian dimension formula**: the semialgebraic dimension of the full image
`Set.range (PaperLib.Neuromanifold.polynomialMap Q)` equals the global maximum rank of
`parameterJacobian Q`. -/
theorem semialgebraicDim_range_polynomialMap_eq {m n : ℕ} (Q : Fin n → MvPolynomial (Fin m) ℝ) :
    TauCeti.semialgebraicDim (Set.range (PaperLib.Neuromanifold.polynomialMap Q)) =
      (sSup (Set.range fun x : Fin m → ℝ ↦
        (PaperLib.Neuromanifold.parameterJacobian Q x).rank) : ℕ) := by
  rw [← Set.image_univ, ← Set.image_univ]
  exact semialgebraicDim_image_polynomialMap_of_isOpen Q isOpen_univ Set.univ_nonempty
    TauCeti.isSemialgebraic_univ

/-- **Jacobian dimension theorem on nonempty Zariski-open sets**: for any proper algebraic subset
`K ⊆ Fin m → ℝ` (`K ≠ Set.univ`), there exists a proper algebraic subset `K' ⊆ Fin m → ℝ`
(`K' ≠ Set.univ`) such that at every parameter `x ∈ Kᶜ \ K'`, the semialgebraic dimension of
`polynomialMap Q '' Kᶜ` equals `(parameterJacobian Q x).rank`. -/
theorem semialgebraicDim_image_polynomialMap_zariskiOpen_eq {m n : ℕ}
    (Q : Fin n → MvPolynomial (Fin m) ℝ) {K : Set (Fin m → ℝ)} (hKa : IsAlgebraicSet ℝ K)
    (hK : K ≠ Set.univ) :
    ∃ K' : Set (Fin m → ℝ), IsAlgebraicSet ℝ K' ∧ K' ≠ Set.univ ∧
      ∀ x ∈ Kᶜ \ K',
        TauCeti.semialgebraicDim (PaperLib.Neuromanifold.polynomialMap Q '' Kᶜ) =
          ((PaperLib.Neuromanifold.parameterJacobian Q x).rank : ℕ) := by
  let maxRank : ℕ :=
    sSup (Set.range fun y : Fin m → ℝ ↦ (PaperLib.Neuromanifold.parameterJacobian Q y).rank)
  let K' : Set (Fin m → ℝ) :=
    {x : Fin m → ℝ | (PaperLib.Neuromanifold.parameterJacobian Q x).rank < maxRank}
  obtain ⟨x₀, hx₀⟩ := exists_rank_parameterJacobian_eq_sSup Q
  have hK'a : IsAlgebraicSet ℝ K' := isAlgebraicSet_setOf_rank_lt_parameterJacobian Q maxRank
  have hK'ne : K' ≠ Set.univ := by
    intro huniv
    have hxmem : x₀ ∈ K' := huniv ▸ Set.mem_univ x₀
    change (PaperLib.Neuromanifold.parameterJacobian Q x₀).rank < maxRank at hxmem
    rw [hx₀] at hxmem
    exact (lt_self_iff_false _).mp hxmem
  have hUo : IsOpen Kᶜ := hKa.isClosed.isOpen_compl
  have hUne : Kᶜ.Nonempty := Set.nonempty_compl.mpr hK
  have hUsa : TauCeti.IsSemialgebraic Kᶜ := hKa.isSemialgebraic.compl
  have hsSup :
      sSup ((fun x ↦ (PaperLib.Neuromanifold.parameterJacobian Q x).rank) '' Kᶜ) = maxRank :=
    sSup_image_rank_parameterJacobian_of_isOpen Q hUo hUne
  have hbdd :
      BddAbove (Set.range fun y : Fin m → ℝ ↦
        (PaperLib.Neuromanifold.parameterJacobian Q y).rank) := by
    simpa only [Set.image_univ] using bddAbove_image_rank_parameterJacobian Q Set.univ
  refine ⟨K', hK'a, hK'ne, fun x hx ↦ ?_⟩
  have hge : maxRank ≤ (PaperLib.Neuromanifold.parameterJacobian Q x).rank := not_lt.mp hx.2
  have hle : (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≤ maxRank :=
    le_csSup hbdd (Set.mem_range_self x)
  have hrank : (PaperLib.Neuromanifold.parameterJacobian Q x).rank = maxRank := le_antisymm hle hge
  rw [semialgebraicDim_image_polynomialMap_of_isOpen Q hUo hUne hUsa, hsSup, hrank]

/-- Almost every parameter `x` in a nonempty Zariski-open subset `Kᶜ ⊆ Fin m → ℝ` satisfies
`semialgebraicDim (polynomialMap Q '' Kᶜ) = (parameterJacobian Q x).rank`. -/
theorem ae_semialgebraicDim_image_polynomialMap_zariskiOpen_eq {m n : ℕ}
    (Q : Fin n → MvPolynomial (Fin m) ℝ) {K : Set (Fin m → ℝ)} (hKa : IsAlgebraicSet ℝ K)
    (hK : K ≠ Set.univ) :
    ∀ᵐ x : Fin m → ℝ ∂volume, x ∈ Kᶜ →
      TauCeti.semialgebraicDim (PaperLib.Neuromanifold.polynomialMap Q '' Kᶜ) =
        ((PaperLib.Neuromanifold.parameterJacobian Q x).rank : ℕ) := by
  obtain ⟨K', hK'a, hK'ne, hEq⟩ := semialgebraicDim_image_polynomialMap_zariskiOpen_eq Q hKa hK
  filter_upwards [IsAlgebraicSet.ae_notMem hK'a hK'ne] with x hxnot hxK
  exact hEq x ⟨hxK, hxnot⟩

/-- **Constant-rank specialization**: if `U ⊆ Fin m → ℝ` is nonempty, open, and semialgebraic,
and `parameterJacobian Q x` has constant rank `r` on `U`, then `polynomialMap Q '' U` has
semialgebraic dimension `r`. -/
theorem semialgebraicDim_image_polynomialMap_of_constant_rank {m n r : ℕ}
    (Q : Fin n → MvPolynomial (Fin m) ℝ) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hUne : U.Nonempty) (hUsa : TauCeti.IsSemialgebraic U)
    (hr : ∀ x ∈ U, (PaperLib.Neuromanifold.parameterJacobian Q x).rank = r) :
    TauCeti.semialgebraicDim (PaperLib.Neuromanifold.polynomialMap Q '' U) = (r : ℕ) := by
  have himg : (fun x ↦ (PaperLib.Neuromanifold.parameterJacobian Q x).rank) '' U = {r} := by
    ext k
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, hxU, hxk⟩ ↦ hxk.symm.trans (hr x hxU), ?_⟩
    rintro rfl
    obtain ⟨x₀, hx₀U⟩ := hUne
    exact ⟨x₀, hx₀U, hr x₀ hx₀U⟩
  rw [semialgebraicDim_image_polynomialMap_of_isOpen Q hU hUne hUsa, himg, csSup_singleton]

end JacobianDimensionTheorem

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness**: for the parabola parametrization `t ↦ (t, t ^ 2)`, the Jacobian has
constant rank `1` everywhere and the image has semialgebraic dimension `1`. -/
theorem semialgebraicDim_range_parabola_parametrization :
    let Q : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0, X 0 ^ 2]
    (∀ x : Fin 1 → ℝ, (PaperLib.Neuromanifold.parameterJacobian Q x).rank = 1) ∧
      TauCeti.semialgebraicDim (Set.range (PaperLib.Neuromanifold.polynomialMap Q)) = (1 : ℕ) := by
  intro Q
  have hrank : ∀ x : Fin 1 → ℝ, (PaperLib.Neuromanifold.parameterJacobian Q x).rank = 1 := by
    intro x
    have hle : (PaperLib.Neuromanifold.parameterJacobian Q x).rank ≤ 1 := by
      simpa using PaperLib.Neuromanifold.rank_parameterJacobian_le_card Q x
    have hge : 1 ≤ (PaperLib.Neuromanifold.parameterJacobian Q x).rank := by
      refine Matrix.le_rank_iff_exists_submatrix_det_ne_zero.mpr ⟨fun _ ↦ 0, fun _ ↦ 0, ?_⟩
      simp [Q, PaperLib.Neuromanifold.parameterJacobian_apply]
    exact le_antisymm hle hge
  refine ⟨hrank, ?_⟩
  rw [← Set.image_univ]
  exact semialgebraicDim_image_polynomialMap_of_constant_rank Q isOpen_univ Set.univ_nonempty
    TauCeti.isSemialgebraic_univ fun x _ ↦ hrank x

/-- **Hypothesis-sharpness witness (`IsOpen U`)**: for the identity polynomial map on `Fin 2 → ℝ`,
the Jacobian has constant rank `2` everywhere, yet on the non-open semialgebraic line
`L = {x | x 1 = 0}` the image has semialgebraic dimension `1 ≠ 2`. -/
theorem semialgebraicDim_image_id_line_ne_rank :
    let Q : Fin 2 → MvPolynomial (Fin 2) ℝ := X
    let L : Set (Fin 2 → ℝ) := {x | x 1 = 0}
    L.Nonempty ∧ TauCeti.IsSemialgebraic L ∧
      (∀ x ∈ L, (PaperLib.Neuromanifold.parameterJacobian Q x).rank = 2) ∧
      TauCeti.semialgebraicDim (PaperLib.Neuromanifold.polynomialMap Q '' L) = (1 : ℕ) := by
  intro Q L
  have hLne : L.Nonempty := ⟨0, rfl⟩
  have hLsa : TauCeti.IsSemialgebraic L :=
    (isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨X 1, by ext x; simp [L]⟩).isSemialgebraic
  have hrank : ∀ x ∈ L, (PaperLib.Neuromanifold.parameterJacobian Q x).rank = 2 := by
    intro x _
    have hid : PaperLib.Neuromanifold.parameterJacobian Q x = 1 := by
      ext i j
      rw [PaperLib.Neuromanifold.parameterJacobian_apply]
      simp [Q, pderiv_X, Pi.single_apply, Matrix.one_apply]
    rw [hid, Matrix.rank_one, Fintype.card_fin]
  have himg : PaperLib.Neuromanifold.polynomialMap Q '' L = L := by
    have hid : PaperLib.Neuromanifold.polynomialMap Q = id := by
      funext x i
      simp [Q, PaperLib.Neuromanifold.polynomialMap_apply]
    rw [hid, Set.image_id]
  refine ⟨hLne, hLsa, hrank, ?_⟩
  rw [himg]
  exact TauCeti.semialgebraicDim_frontier_line_fin_two.2.2.1

end Witnesses

end PaperLib.MvPolynomial
