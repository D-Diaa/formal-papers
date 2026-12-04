module

public import PaperLib.Algebra.OptimalFactorizationsSymplectic.TransvectionLength
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LowDimTopology.MappingClassGroup.SurfaceMappingClass.TrainTrack
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Symplectic
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Nielsen–Thurston Algebraic Classification, Perron–Frobenius Stretch, and Symplectic Salem Units

Algebraic and spectral theory of pseudo-Anosov train-track transitions under standard Lean axioms
(`namespace PaperLib.LowDimTopology.JSJNielsenThurstonAlg`), reusing `Matrix.perronRoot`
(`PaperLib.LinearAlgebra.Matrix.PerronReducible`) and `Matrix.symplecticTransvection`
(`PaperLib.Algebra.OptimalFactorizationsSymplectic.TransvectionLength`).

Note on upstream reuse: `PaperLib.Algebra.Polynomial.SelfReciprocal`,
`PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem` (and downstream `PisotSalemUnits`,
`SalemTrace`), and `PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit` (and downstream
`MetzlerSpectral`) fail upstream compilation on the pinned commit, so the seven auxiliary
spectral/unit predicates remain locally defined here without duplication.

## Main declarations
1. **Spectral stretch & algebraic units**: `perronRoot_eq_of_nonneg_mulVec`, `IsSimpleEigenvalue`,
   `IsDominantEigenvalue`, `IsSelfReciprocalPolynomial`, `IsAlgebraicUnit`, `IsSalem`,
   `IsSalemUnit`, and `IsPisotUnit`.
2. **Nielsen–Thurston classification**: `NielsenThurstonAlgebraicType`,
   `IsPeriodicTransitionMatrix`, `IsReducibleTransitionMatrix`,
   `IsPseudoAnosovTrainTrackTransition`, and `NielsenThurstonCertificate`.
3. **Perron–Frobenius dilatation**: `one_le_perronRoot_of_isIrreducible_int`,
   `one_lt_perronRoot_of_isPrimitive_int`,
   `isPositiveWeight_perron_eigenvector_of_isIrreducible`, and
   `primitiveTransitionMatrix_perronFrobenius_stretch`.
4. **Symplectic self-reciprocity & Salem criteria**:
   `symplecticGroup_charpoly_isSelfReciprocal`, `isAlgebraicUnit_of_mem_symplecticGroup`,
   `isSalemUnit_of_isSelfReciprocal_minpoly`, `isPisotUnit_of_mem_symplecticGroup_fin_one`, and
   `pseudoAnosovDilatation_salemReciprocal_degreeBound`.
5. **Positive & negative examples**: `arnoldCatMatrix`, `arnoldCatStretch_pisotUnit_and_inv`,
   `isPseudoAnosov_arnoldCat_figureEight`, `isPseudoAnosov_threeBranchTrainTrack`,
   `not_isPseudoAnosov_identity`, `not_isPseudoAnosov_reducible_block`, `pennerGenusTwoMatrix`,
   and `pennerGenusTwoDilatation_isSalemUnit_and_charpoly`.

## References

- R. C. Penner with J. L. Harer, *Combinatorics of Train Tracks*, Annals of Mathematics Studies 125,
  Princeton University Press, 1992.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49,
  Princeton University Press, 2012, Chapters 13–15.
- W. P. Thurston, *On the geometry and dynamics of diffeomorphisms of surfaces*, Bull. Amer. Math.
  Soc. (N.S.) 19(2), 417–431, 1988.
-/

public section

open scoped Matrix
open Polynomial PaperLib

namespace PaperLib.LowDimTopology.JSJNielsenThurstonAlg

/-! ### 1. Spectral Stretch, Self-Reciprocal Polynomials, and Algebraic Units -/

section SpectralAndUnits

/-- A nonnegative matrix with a positive eigenvector `v` for `r` has `Matrix.perronRoot A = r`. -/
theorem perronRoot_eq_of_nonneg_mulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) : Matrix.perronRoot A = r := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmul : 0 ≤ (A *ᵥ v) i₀ := Matrix.mulVec_nonneg hA (fun j ↦ (hv j).le) i₀
  rw [hAv, Pi.smul_apply, smul_eq_mul] at hmul
  rw [Matrix.perronRoot_def, Matrix.spectralRadius_eq_of_mulVec_eq_smul hA hv hAv,
    ENNReal.toReal_ofReal (nonneg_of_mul_nonneg_left hmul (hv i₀))]

/-- A complex scalar `μ` is a simple eigenvalue of `A : Matrix ι ι ℝ`. -/
def IsSimpleEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (μ : ℂ) :
    Prop := (A.map Complex.ofReal).charpoly.rootMultiplicity μ = 1

/-- Logical characterization of `IsSimpleEigenvalue`. -/
@[simp, grind =]
theorem isSimpleEigenvalue_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℂ} :
    IsSimpleEigenvalue A μ ↔ (A.map Complex.ofReal).charpoly.rootMultiplicity μ = 1 := Iff.rfl

/-- A real scalar `r` is a strictly dominant eigenvalue of `A : Matrix ι ι ℝ`. -/
def IsDominantEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
    ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (r : ℂ) → μ.re < r

/-- Logical characterization of `IsDominantEigenvalue`. -/
@[grind =]
theorem isDominantEigenvalue_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {r : ℝ} :
    IsDominantEigenvalue A r ↔ (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (r : ℂ) → μ.re < r := Iff.rfl

/-- A polynomial `p : R[X]` over a semiring is *self-reciprocal* if `p.reverse = p`. -/
def IsSelfReciprocalPolynomial {R : Type*} [Semiring R] (p : R[X]) : Prop := p.reverse = p

/-- Logical characterization of `IsSelfReciprocalPolynomial`. -/
@[simp, grind =]
theorem isSelfReciprocalPolynomial_iff {R : Type*} [Semiring R] {p : R[X]} :
    IsSelfReciprocalPolynomial p ↔ p.reverse = p := Iff.rfl

/-- For a self-reciprocal polynomial, the constant coefficient equals the leading coefficient. -/
theorem IsSelfReciprocalPolynomial.coeff_zero_eq_leadingCoeff {R : Type*} [Semiring R]
    {p : R[X]} (hp : IsSelfReciprocalPolynomial p) : p.coeff 0 = p.leadingCoeff := by
  rw [← Polynomial.coeff_zero_reverse p, hp]

/-- A nonzero self-reciprocal polynomial has nonzero constant term. -/
theorem IsSelfReciprocalPolynomial.eval_zero_ne_zero {R : Type*} [Semiring R]
    {p : R[X]} (hp : IsSelfReciprocalPolynomial p) (hne : p ≠ 0) : p.eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, hp.coeff_zero_eq_leadingCoeff]
  exact Polynomial.leadingCoeff_ne_zero.mpr hne

/-- Self-reciprocity pairs nonzero roots with their reciprocals. -/
theorem IsSelfReciprocalPolynomial.eval₂_inv_eq_zero_iff {R S : Type*} [Semiring R]
    [DivisionSemiring S] {p : R[X]} (hp : IsSelfReciprocalPolynomial p) (f : R →+* S)
    {x : S} (hx : x ≠ 0) : p.eval₂ f x⁻¹ = 0 ↔ p.eval₂ f x = 0 := by
  conv_lhs => rw [← hp]
  exact p.eval₂_inv_reverse_eq_zero_iff f hx

/-- A real number `x` is an *algebraic unit* if `x ≠ 0` and `x, x⁻¹` are integral over `ℤ`. -/
def IsAlgebraicUnit (x : ℝ) : Prop := x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹

/-- Logical characterization of `IsAlgebraicUnit`. -/
@[grind =]
theorem isAlgebraicUnit_iff {x : ℝ} :
    IsAlgebraicUnit x ↔ x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := Iff.rfl

/-- `x : ℝ` is an algebraic unit iff `IsIntegral ℤ x` and `IsUnit ((minpoly ℤ x).coeff 0)`. -/
theorem isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero {x : ℝ} :
    IsAlgebraicUnit x ↔ IsIntegral ℤ x ∧ IsUnit ((minpoly ℤ x).coeff 0) := by
  constructor
  · rintro ⟨hx0, hint, hint_inv⟩; let Q := minpoly ℤ x⁻¹
    have hrev : Polynomial.aeval x Q.reverse = 0 := by
      have h := (Q.eval₂_inv_reverse_eq_zero_iff (algebraMap ℤ ℝ) (inv_ne_zero hx0)).mpr <| by
        rw [← Polynomial.aeval_def]; exact minpoly.aeval ℤ x⁻¹
      rwa [inv_inv, ← Polynomial.aeval_def] at h
    obtain ⟨k, hk⟩ := minpoly.isIntegrallyClosed_dvd hint hrev
    exact ⟨hint, isUnit_iff_exists_inv.mpr ⟨k.coeff 0, by
      rw [← Polynomial.mul_coeff_zero, ← hk, Polynomial.coeff_zero_reverse,
        (minpoly.monic hint_inv).leadingCoeff]⟩⟩
  · rintro ⟨hint, hunit⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hunit.ne_zero <| Int.cast_eq_zero.mp <| by
      change algebraMap ℤ ℝ ((minpoly ℤ x).coeff 0) = 0
      rw [h0, Polynomial.coeff_zero_eq_aeval_zero']; exact minpoly.aeval ℤ (0 : ℝ)
    let P := minpoly ℤ x; let u := hunit.unit
    have hPc : P.reverse.coeff P.natDegree = (u : ℤ) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self, ← hunit.unit_spec]
    have hlead : P.reverse.leadingCoeff = (u : ℤ) := by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        P.reverse_natDegree_le (hPc ▸ u.ne_zero), hPc]
    have hmon : (Polynomial.C ((u⁻¹ : ℤˣ) : ℤ) * P.reverse).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul' (by
        rw [Polynomial.leadingCoeff_C, hlead]; exact mul_ne_zero u⁻¹.ne_zero u.ne_zero),
        Polynomial.leadingCoeff_C, hlead, Units.inv_mul]
    have haev : Polynomial.aeval x⁻¹ P.reverse = 0 := (Polynomial.aeval_def _ _).trans <|
      (P.eval₂_inv_reverse_eq_zero_iff (algebraMap ℤ ℝ) hx0).mpr <|
        (Polynomial.aeval_def _ _).symm.trans (minpoly.aeval ℤ x)
    exact ⟨hx0, hint, _, hmon, by rw [← Polynomial.aeval_def]; simp [haev]⟩

/-- `β > 1` is *Salem* if integral over `ℤ`, other complex roots have `‖γ‖ ≤ 1`, some `‖γ‖ = 1`. -/
def IsSalem (β : ℝ) : Prop :=
  1 < β ∧ IsIntegral ℤ β ∧ (∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ 1) ∧
    ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1

/-- Logical characterization of `IsSalem`. -/
@[grind =]
theorem isSalem_iff {β : ℝ} :
    IsSalem β ↔ 1 < β ∧ IsIntegral ℤ β ∧
      (∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ 1) ∧
      ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1 := Iff.rfl

/-- A real number is a *Salem unit* if it is both a Salem number and an algebraic unit. -/
def IsSalemUnit (x : ℝ) : Prop := IsSalem x ∧ IsAlgebraicUnit x

/-- Logical characterization of `IsSalemUnit`. -/
@[grind =]
theorem isSalemUnit_iff {x : ℝ} : IsSalemUnit x ↔ IsSalem x ∧ IsAlgebraicUnit x := Iff.rfl

/-- A real number is a *Pisot unit* if it is both a Pisot number and an algebraic unit. -/
def IsPisotUnit (x : ℝ) : Prop := TauCeti.IsPisot x ∧ IsAlgebraicUnit x

/-- Logical characterization of `IsPisotUnit`. -/
@[grind =]
theorem isPisotUnit_iff {x : ℝ} : IsPisotUnit x ↔ TauCeti.IsPisot x ∧ IsAlgebraicUnit x := Iff.rfl

end SpectralAndUnits

/-! ### 2. Nielsen–Thurston Algebraic Classification and Transition Certificates -/

section Classification

/-- Algebraic Nielsen–Thurston trichotomy classification of surface mapping class transitions. -/
inductive NielsenThurstonAlgebraicType : Type
  | periodic | reducible | pseudoAnosov
  deriving DecidableEq, Repr

/-- A real square matrix is *periodic* (finite-order) if `M ^ n = 1` for some `n > 0`. -/
def IsPeriodicTransitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Prop := ∃ n : ℕ, 0 < n ∧ M ^ n = 1

/-- Logical characterization of `IsPeriodicTransitionMatrix`. -/
@[grind =]
theorem isPeriodicTransitionMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} : IsPeriodicTransitionMatrix M ↔ ∃ n : ℕ, 0 < n ∧ M ^ n = 1 := Iff.rfl

/-- The identity matrix is periodic. -/
theorem IsPeriodicTransitionMatrix.one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsPeriodicTransitionMatrix (1 : Matrix ι ι ℝ) := ⟨1, Nat.one_pos, pow_one 1⟩

/-- Every complex eigenvalue of a periodic real transition matrix lies on the unit circle. -/
theorem IsPeriodicTransitionMatrix.norm_eq_one_of_mem_spectrum {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : IsPeriodicTransitionMatrix M) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal)) : ‖μ‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := hM
  obtain ⟨z, hz, hMz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hpow_mul : ∀ k : ℕ, (M.map Complex.ofReal) ^ k *ᵥ z = μ ^ k • z := fun k ↦ Nat.rec
    (by simp) (fun k ih ↦ by
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMz, smul_smul, mul_comm,
        ← pow_succ']) k
  have hv := hpow_mul n
  have hMp : M.map Complex.ofReal ^ n = (M ^ n).map Complex.ofReal :=
    (Matrix.map_pow M Complex.ofRealHom n).symm
  rw [hMp, hpow, Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.one_mulVec] at hv
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have hi := congrFun hv i₀; simp only [Pi.smul_apply, smul_eq_mul] at hi
  have hμpow : μ ^ n = 1 := mul_left_cancel₀ hi₀ (by linear_combination -hi)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) hn.ne').mp (by rw [← norm_pow, hμpow, norm_one])

private lemma IsPeriodicTransitionMatrix.spectralRadius_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : IsPeriodicTransitionMatrix M) :
    spectralRadius ℂ (M.map Complex.ofReal) ≤ 1 := by
  rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
  have hn : ‖μ‖₊ = 1 := NNReal.coe_injective (hM.norm_eq_one_of_mem_spectrum hμ); simp [hn]

/-- Every periodic real transition matrix has Perron root at most `1`. -/
theorem IsPeriodicTransitionMatrix.perronRoot_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsPeriodicTransitionMatrix M) : Matrix.perronRoot M ≤ 1 := by
  rw [Matrix.perronRoot_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hM.spectralRadius_le_one)

/-- On a nonempty finite index set, a periodic real transition matrix has Perron root `1`. -/
theorem IsPeriodicTransitionMatrix.perronRoot_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : IsPeriodicTransitionMatrix M) :
    Matrix.perronRoot M = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (M.map Complex.ofReal).charpoly
    (by simp [Fintype.card_ne_zero])
  have hmem := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz
  have hn : ‖z‖₊ = 1 := NNReal.coe_injective (hM.norm_eq_one_of_mem_spectrum hmem)
  have hge : 1 ≤ spectralRadius ℂ (M.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le z hmem (by simp [hn])
  rw [Matrix.perronRoot_def, le_antisymm hM.spectralRadius_le_one hge, ENNReal.toReal_one]

/-- A real transition matrix with Perron root strictly greater than `1` cannot be periodic. -/
theorem not_isPeriodicTransitionMatrix_of_one_lt_perronRoot {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hgt : 1 < Matrix.perronRoot M) :
    ¬ IsPeriodicTransitionMatrix M := fun hper ↦ hgt.not_ge hper.perronRoot_le_one

/-- A transition matrix is *reducible* if a proper nonempty `S` has no outgoing weight to `Sᶜ`. -/
def IsReducibleTransitionMatrix {ι : Type*} (M : Matrix ι ι ℝ) : Prop :=
  ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∉ S, M i j = 0

/-- Logical characterization of `IsReducibleTransitionMatrix`. -/
@[grind =]
theorem isReducibleTransitionMatrix_iff {ι : Type*} {M : Matrix ι ι ℝ} :
    IsReducibleTransitionMatrix M ↔
      ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∉ S, M i j = 0 := Iff.rfl

/-- A reducible transition matrix cannot be irreducible (`Matrix.IsIrreducible`). -/
theorem IsReducibleTransitionMatrix.not_isIrreducible {ι : Type*} {M : Matrix ι ι ℝ}
    (hred : IsReducibleTransitionMatrix M) : ¬ M.IsIrreducible := fun hirr ↦ by
  obtain ⟨S, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩, hzero⟩ := hred; obtain ⟨p⟩ := hirr.connected i₀ j₀
  have hmem : ∀ {j : ι}, @Quiver.Path ι M.toQuiver i₀ j → j ∈ S := fun q ↦ by
    induction q with
    | nil => exact hi₀ | @cons b c _ e ih => by_contra hc; exact e.down.ne' (hzero b ih c hc)
  exact hj₀ (hmem p)

/-- A reducible transition matrix cannot be primitive (`Matrix.IsPrimitive`). -/
theorem IsReducibleTransitionMatrix.not_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hred : IsReducibleTransitionMatrix M) : ¬ M.IsPrimitive :=
  fun hprim ↦ hred.not_isIrreducible hprim.isIrreducible

section TrackDefs
variable {V B : Type*} [Fintype B] [DecidableEq B] [DecidableEq V]

/-- `(τ, M)` is *pseudo-Anosov* if `τ` smooth/recurrent, `M` primitive on `switchSubspace`. -/
def IsPseudoAnosovTrainTrackTransition (τ : TrainTrack V B)
    (M : Matrix B B ℤ) : Prop :=
  τ.IsSmooth ∧ τ.IsRecurrent ∧ (M.map (Int.cast : ℤ → ℝ)).IsPrimitive ∧
    (∀ w ∈ τ.switchSubspace, (M.map (Int.cast : ℤ → ℝ)) *ᵥ w ∈ τ.switchSubspace) ∧
    1 < Matrix.perronRoot (M.map (Int.cast : ℤ → ℝ))

/-- Logical characterization of `IsPseudoAnosovTrainTrackTransition`. -/
@[grind =]
theorem isPseudoAnosovTrainTrackTransition_iff {τ : TrainTrack V B}
    {M : Matrix B B ℤ} : IsPseudoAnosovTrainTrackTransition τ M ↔
      τ.IsSmooth ∧ τ.IsRecurrent ∧ (M.map (Int.cast : ℤ → ℝ)).IsPrimitive ∧
        (∀ w ∈ τ.switchSubspace, (M.map (Int.cast : ℤ → ℝ)) *ᵥ w ∈ τ.switchSubspace) ∧
        1 < Matrix.perronRoot (M.map (Int.cast : ℤ → ℝ)) := Iff.rfl

/-- A pseudo-Anosov train-track transition preserves the transverse weight cone `τ.weightCone`. -/
theorem IsPseudoAnosovTrainTrackTransition.mapsTo_weightCone {τ : TrainTrack V B}
    {M : Matrix B B ℤ} (h : IsPseudoAnosovTrainTrackTransition τ M) {w : B → ℝ}
    (hw : w ∈ τ.weightCone) : (M.map (Int.cast : ℤ → ℝ)) *ᵥ w ∈ τ.weightCone := by
  rw [TrainTrack.mem_weightCone_iff] at hw ⊢
  exact ⟨fun b ↦ Matrix.mulVec_nonneg h.2.2.1.nonneg hw.1 b, h.2.2.2.1 w hw.2⟩

/-- Mutual exclusivity: a pseudo-Anosov transition matrix cannot be periodic. -/
theorem IsPseudoAnosovTrainTrackTransition.not_isPeriodicTransitionMatrix
    {τ : TrainTrack V B} {M : Matrix B B ℤ}
    (h : IsPseudoAnosovTrainTrackTransition τ M) :
    ¬ IsPeriodicTransitionMatrix (M.map (Int.cast : ℤ → ℝ)) :=
  not_isPeriodicTransitionMatrix_of_one_lt_perronRoot h.2.2.2.2

/-- Mutual exclusivity: a pseudo-Anosov transition matrix cannot be reducible. -/
theorem IsPseudoAnosovTrainTrackTransition.not_isReducibleTransitionMatrix
    {τ : TrainTrack V B} {M : Matrix B B ℤ}
    (h : IsPseudoAnosovTrainTrackTransition τ M) :
    ¬ IsReducibleTransitionMatrix (M.map (Int.cast : ℤ → ℝ)) :=
  fun hred ↦ hred.not_isPrimitive h.2.2.1

/-- Concrete algebraic Nielsen–Thurston certificate for `(τ, M)`. -/
inductive NielsenThurstonCertificate (τ : TrainTrack V B) (M : Matrix B B ℤ) :
    Type
  | periodic (h : IsPeriodicTransitionMatrix (M.map (Int.cast : ℤ → ℝ)))
  | reducible (h : IsReducibleTransitionMatrix (M.map (Int.cast : ℤ → ℝ)))
  | pseudoAnosov (h : IsPseudoAnosovTrainTrackTransition τ M)

/-- The Nielsen–Thurston algebraic type extracted from a `NielsenThurstonCertificate`. -/
def NielsenThurstonCertificate.algebraicType {τ : TrainTrack V B}
    {M : Matrix B B ℤ} : NielsenThurstonCertificate τ M → NielsenThurstonAlgebraicType
  | .periodic _ => .periodic | .reducible _ => .reducible | .pseudoAnosov _ => .pseudoAnosov

/-- Projection of a `.periodic` certificate to `NielsenThurstonAlgebraicType.periodic`. -/
@[simp, grind =]
theorem NielsenThurstonCertificate.algebraicType_periodic {τ : TrainTrack V B}
    {M : Matrix B B ℤ} (h : IsPeriodicTransitionMatrix (M.map (Int.cast : ℤ → ℝ))) :
    (NielsenThurstonCertificate.periodic (τ := τ) h).algebraicType = .periodic := by rfl

/-- Projection of a `.reducible` certificate to `NielsenThurstonAlgebraicType.reducible`. -/
@[simp, grind =]
theorem NielsenThurstonCertificate.algebraicType_reducible {τ : TrainTrack V B}
    {M : Matrix B B ℤ} (h : IsReducibleTransitionMatrix (M.map (Int.cast : ℤ → ℝ))) :
    (NielsenThurstonCertificate.reducible (τ := τ) h).algebraicType = .reducible := by rfl

/-- Projection of a `.pseudoAnosov` certificate to `NielsenThurstonAlgebraicType.pseudoAnosov`. -/
@[simp, grind =]
theorem NielsenThurstonCertificate.algebraicType_pseudoAnosov {τ : TrainTrack V B}
    {M : Matrix B B ℤ} (h : IsPseudoAnosovTrainTrackTransition τ M) :
    (NielsenThurstonCertificate.pseudoAnosov h).algebraicType = .pseudoAnosov := by rfl

/-- Extracting `IsPseudoAnosovTrainTrackTransition` from a `.pseudoAnosov` certificate. -/
theorem NielsenThurstonCertificate.isPseudoAnosov_of_algebraicType_eq
    {τ : TrainTrack V B} {M : Matrix B B ℤ}
    (c : NielsenThurstonCertificate τ M) (hc : c.algebraicType = .pseudoAnosov) :
    IsPseudoAnosovTrainTrackTransition τ M := by
  cases c with | periodic _ => simp at hc | reducible _ => simp at hc | pseudoAnosov h => exact h

/-- Uniqueness of the `.pseudoAnosov` certificate classification. -/
theorem NielsenThurstonCertificate.algebraicType_eq_pseudoAnosov_of_isPseudoAnosov
    {τ : TrainTrack V B} {M : Matrix B B ℤ}
    (h : IsPseudoAnosovTrainTrackTransition τ M) (c : NielsenThurstonCertificate τ M) :
    c.algebraicType = .pseudoAnosov := by
  cases c with
  | periodic hper => exact (h.not_isPeriodicTransitionMatrix hper).elim
  | reducible hred => exact (h.not_isReducibleTransitionMatrix hred).elim
  | pseudoAnosov _ => rfl

end TrackDefs

end Classification

/-! ### 3. Perron–Frobenius Stretch Factor and Invariant Transverse Measure on Train Tracks -/

section PerronFrobeniusStretch

private lemma one_le_int_of_pos_cast {z : ℤ} (hz : 0 < (z : ℝ)) : (1 : ℝ) ≤ (z : ℝ) := by
  have : (1 : ℤ) ≤ z := Int.cast_pos.mp hz; exact_mod_cast this

/-- Every irreducible nonnegative integer matrix on a nonempty index set has Perron root `≥ 1`. -/
theorem one_le_perronRoot_of_isIrreducible_int {B : Type*} [Fintype B]
    [Nonempty B] {M : Matrix B B ℤ} (hirr : (M.map (Int.cast : ℤ → ℝ)).IsIrreducible) :
    1 ≤ Matrix.perronRoot (M.map (Int.cast : ℤ → ℝ)) := by
  classical
  let A : Matrix B B ℝ := M.map (Int.cast : ℤ → ℝ)
  obtain ⟨r, hr, v, hvpos, hAv⟩ := hirr.exists_mulVec_eq_smul
  rw [Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr.le hvpos hAv]
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr i₀ i₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rw [pow_succ', Matrix.mul_apply] at hpos
  obtain ⟨j, hj⟩ : ∃ j : B, 0 < A i₀ j := by
    by_contra hnone; push Not at hnone
    linarith [show ∑ j : B, A i₀ j * (A ^ m) j i₀ = 0 from
      Finset.sum_eq_zero fun j _ ↦ by rw [le_antisymm (hnone j) (hirr.nonneg i₀ j), zero_mul]]
  have hrow : 1 ≤ ∑ l : B, A i₀ l := (one_le_int_of_pos_cast hj).trans
    (Finset.single_le_sum (fun l _ ↦ hirr.nonneg i₀ l) (Finset.mem_univ j))
  have hmul : (∑ l : B, A i₀ l) * v i₀ ≤ r * v i₀ := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (hi₀ l (Finset.mem_univ l)) (hirr.nonneg i₀ l)).trans_eq ?_
    simpa [A, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hAv i₀
  exact hrow.trans (le_of_mul_le_mul_right hmul (hvpos i₀))

/-- A primitive integer matrix has Perron root `> 1` when `2 ≤ card B` or `∃ i j, 2 ≤ M i j`. -/
theorem one_lt_perronRoot_of_isPrimitive_int {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {M : Matrix B B ℤ} (hprim : (M.map (Int.cast : ℤ → ℝ)).IsPrimitive)
    (hnondeg : 2 ≤ Fintype.card B ∨ ∃ i j, 2 ≤ M i j) :
    1 < Matrix.perronRoot (M.map (Int.cast : ℤ → ℝ)) := by
  let A : Matrix B B ℝ := M.map (Int.cast : ℤ → ℝ); have hirr := hprim.isIrreducible
  obtain ⟨r, hr, v, hvpos, hAv⟩ := hirr.exists_mulVec_eq_smul
  rw [Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr.le hvpos hAv]
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  have hpow2 : 2 ≤ Fintype.card B → 1 < r := fun hcard ↦ by
    obtain ⟨k, _, hkpos⟩ := hprim.exists_pos_pow
    have hpow : A ^ k = (M ^ k).map (Int.cast : ℤ → ℝ) :=
      (Matrix.map_pow M (Int.castRingHom ℝ) k).symm
    have hsum : (Fintype.card B : ℝ) * v i₀ ≤ r ^ k * v i₀ := by
      have h1 : ∑ _j : B, v i₀ ≤ ∑ j : B, (A ^ k) i₀ j * v j := Finset.sum_le_sum fun j _ ↦ by
        have hk1 : (1 : ℝ) ≤ (A ^ k) i₀ j := by
          rw [hpow, Matrix.map_apply]
          exact one_le_int_of_pos_cast (by have h := hkpos i₀ j; rwa [hpow, Matrix.map_apply] at h)
        simpa using mul_le_mul hk1 (hi₀ j (Finset.mem_univ j)) (hvpos i₀).le (hkpos i₀ j).le
      simpa [Finset.sum_const, nsmul_eq_mul] using h1.trans_eq (by
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
          congrFun (Matrix.pow_mulVec_eq_pow_smul hAv k) i₀)
    have h2 : (2 : ℝ) ≤ r ^ k := (by exact_mod_cast hcard : (2 : ℝ) ≤ Fintype.card B).trans
      (le_of_mul_le_mul_right hsum (hvpos i₀))
    by_contra hle; linarith [pow_le_one₀ hr.le (not_lt.mp hle) (n := k)]
  rcases hnondeg with hcard | ⟨i, j, hij⟩
  · exact hpow2 hcard
  · rcases le_or_gt 2 (Fintype.card B) with hcard | hlt; · exact hpow2 hcard
    · have _ : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hij' : 2 ≤ M i₀ i₀ := by rwa [Subsingleton.elim i i₀, Subsingleton.elim j i₀] at hij
      have hrow : A i₀ i₀ * v i₀ = r * v i₀ := by
        have h := congrFun hAv i₀; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply,
          smul_eq_mul] at h
        rwa [Fintype.sum_eq_single i₀ (fun x hx ↦ (hx (Subsingleton.elim x i₀)).elim)] at h
      have h2 : (2 : ℝ) ≤ A i₀ i₀ := by change (2 : ℝ) ≤ ((M i₀ i₀ : ℤ) : ℝ); exact_mod_cast hij'
      linarith [mul_right_cancel₀ (hvpos i₀).ne' hrow]

private lemma vecMul_aeval_eq_eval_smul {B : Type*} [Fintype B] [DecidableEq B]
    {A : Matrix B B ℝ} {u : B → ℝ} {r : ℝ} (huA : u ᵥ* A = r • u) (q : ℝ[X]) :
    u ᵥ* Polynomial.aeval A q = q.eval r • u := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, add_smul, Matrix.vecMul_add, ihp, ihq]
  | monomial n a =>
    have hpow : ∀ k : ℕ, u ᵥ* (A ^ k) = (r ^ k) • u := fun k ↦ Nat.rec (by simp)
      (fun k ih ↦ by rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, huA, smul_smul,
        mul_comm, ← pow_succ']) k
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def a (A ^ n),
      Matrix.vecMul_smul, hpow n, smul_smul]

private lemma aeval_mulVec_mem_submodule {B : Type*} [Fintype B] [DecidableEq B]
    {S : Submodule ℝ (B → ℝ)} {A : Matrix B B ℝ} (hS : ∀ w ∈ S, A *ᵥ w ∈ S)
    {w : B → ℝ} (hw : w ∈ S) (q : ℝ[X]) : Polynomial.aeval A q *ᵥ w ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, Matrix.add_mulVec]; exact S.add_mem ihp ihq
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def a (A ^ n), Matrix.smul_mulVec]
    exact S.smul_mem a <| Nat.rec (by simpa using hw)
      (fun k ih ↦ by rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hS _ ih) n

/-- A positive Perron vector of an irreducible matrix preserving `switchSubspace` lies in it. -/
theorem isPositiveWeight_perron_eigenvector_of_isIrreducible {V B : Type*} [Fintype B]
    [DecidableEq V] {τ : TrainTrack V B} (hRec : τ.IsRecurrent)
    {A : Matrix B B ℝ} (hirr : A.IsIrreducible)
    (hSub : ∀ w ∈ τ.switchSubspace, A *ᵥ w ∈ τ.switchSubspace)
    {v : B → ℝ} (hv : ∀ b, 0 < v b) (hAv : A *ᵥ v = Matrix.perronRoot A • v) :
    τ.IsPositiveWeight v ∧ v ∈ τ.weightCone := by
  have hv_sub : v ∈ τ.switchSubspace := by
    by_cases hB : Nonempty B
    · classical
      obtain ⟨w₀, hw₀⟩ := TrainTrack.isRecurrent_iff.mp hRec
      rw [TrainTrack.isPositiveWeight_iff] at hw₀
      let r : ℝ := Matrix.perronRoot A
      obtain ⟨r', _, u, hu_pos, huT⟩ := hirr.transpose.exists_mulVec_eq_smul
      have huA_r' : u ᵥ* A = r' • u := by simpa [Matrix.mulVec_transpose] using huT
      have huA : u ᵥ* A = r • u := by
        have huv : 0 < u ⬝ᵥ v :=
          Finset.sum_pos (fun b _ ↦ mul_pos (hu_pos b) (hv b)) Finset.univ_nonempty
        have hdot := Matrix.dotProduct_mulVec u A v
        rw [huA_r', hAv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hdot
        exact (mul_right_cancel₀ huv.ne' hdot.symm : r' = r) ▸ huA_r'
      let Pset : Set ℕ :=
        {d : ℕ | ∃ q : ℝ[X], q ≠ 0 ∧ q.natDegree = d ∧ Polynomial.aeval A q *ᵥ w₀ = 0}
      have hPset : Pset.Nonempty := ⟨A.charpoly.natDegree, A.charpoly,
        (Matrix.charpoly_monic A).ne_zero, rfl, by simp [Matrix.aeval_self_charpoly]⟩
      obtain ⟨q, hq0, hqdeg, hqw₀⟩ := Nat.find_spec hPset
      have heval_r : q.eval r = 0 := by
        have hdot := (Matrix.dotProduct_mulVec u (Polynomial.aeval A q) w₀).symm
        rw [hqw₀, dotProduct_zero, vecMul_aeval_eq_eval_smul huA q, smul_dotProduct, smul_eq_mul,
          mul_eq_zero] at hdot
        exact hdot.resolve_right (Finset.sum_pos (fun b _ ↦ mul_pos (hu_pos b) (hw₀.1 b))
          Finset.univ_nonempty).ne'
      obtain ⟨q₁, hq_fac⟩ := Polynomial.dvd_iff_isRoot.mpr heval_r
      have hq₁_ne : q₁ ≠ 0 := fun h ↦ hq0 (by rw [hq_fac, h, mul_zero])
      let y : B → ℝ := Polynomial.aeval A q₁ *ᵥ w₀
      have hAy : A *ᵥ y = r • y := by
        have hq_mul : Polynomial.aeval A q = (A - r • 1) * Polynomial.aeval A q₁ := by
          rw [hq_fac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one]
        have h0 : (A - r • (1 : Matrix B B ℝ)) *ᵥ y = 0 := by
          dsimp [y]; rw [Matrix.mulVec_mulVec, ← hq_mul, hqw₀]
        rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
      obtain ⟨c, hc⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hv hAv hAy
      have hlt : q₁.natDegree < Nat.find hPset := by
        rw [← hqdeg, hq_fac, (Polynomial.monic_X_sub_C r).natDegree_mul' hq₁_ne,
          Polynomial.natDegree_X_sub_C]; omega
      have hc0 : c ≠ 0 := fun hc0 ↦
        Nat.find_min hPset hlt ⟨q₁, hq₁_ne, rfl, by dsimp [y] at hc; rw [hc, hc0, zero_smul]⟩
      rw [show v = c⁻¹ • y by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]]
      exact τ.switchSubspace.smul_mem c⁻¹ (aeval_mulVec_mem_submodule hSub hw₀.2 q₁)
    · have _ : IsEmpty B := not_nonempty_iff.mp hB
      exact Subsingleton.elim v 0 ▸ τ.switchSubspace.zero_mem
  exact ⟨TrainTrack.isPositiveWeight_iff.mpr ⟨hv, hv_sub⟩,
    TrainTrack.mem_weightCone_iff.mpr ⟨fun b ↦ (hv b).le, hv_sub⟩⟩

/-- **Perron–Frobenius stretch factor theorem for smooth recurrent train tracks**. -/
theorem primitiveTransitionMatrix_perronFrobenius_stretch {V B : Type*} [Fintype B] [DecidableEq B]
    [DecidableEq V] (τ : TrainTrack V B) (hSmooth : τ.IsSmooth)
    (hRec : τ.IsRecurrent) (M : Matrix B B ℤ)
    (hPrim : (M.map (Int.cast : ℤ → ℝ)).IsPrimitive)
    (hSub : ∀ w ∈ τ.switchSubspace, (M.map (Int.cast : ℤ → ℝ)) *ᵥ w ∈ τ.switchSubspace) :
    let A : Matrix B B ℝ := M.map (Int.cast : ℤ → ℝ); let lam : ℝ := Matrix.perronRoot A
    0 < lam ∧ 1 ≤ lam ∧ ((2 ≤ Fintype.card B ∨ ∃ i j, 2 ≤ M i j) → 1 < lam) ∧
      IsSimpleEigenvalue A (lam : ℂ) ∧ IsDominantEigenvalue A lam ∧
      (∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (lam : ℂ) → ‖μ‖ < lam) ∧
      ∃ v : B → ℝ, (∀ b, 0 < v b) ∧ A *ᵥ v = lam • v ∧
        τ.IsPositiveWeight v ∧ v ∈ τ.weightCone ∧
        ∀ (w : B → ℝ) (μ : ℝ), (∀ b, 0 ≤ w b) → w ≠ 0 → A *ᵥ w = μ • w →
          μ = lam ∧ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  have _ : Nonempty B := (TrainTrack.isSmooth_iff.mp hSmooth).2.1
  let A : Matrix B B ℝ := M.map (Int.cast : ℤ → ℝ); have hirr := hPrim.isIrreducible
  obtain ⟨r, hr, v, hvpos, hAv_r⟩ := hirr.exists_mulVec_eq_smul
  have hr_eq : Matrix.perronRoot A = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr.le hvpos hAv_r
  have hAv : A *ᵥ v = Matrix.perronRoot A • v := hr_eq ▸ hAv_r
  have hsimp : IsSimpleEigenvalue A (Matrix.perronRoot A : ℂ) := by
    rw [isSimpleEigenvalue_iff]
    have heq := Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective (Matrix.perronRoot A)
      (p := A.charpoly)
    rw [hirr.rootMultiplicity_charpoly_eq_one hvpos hAv, ← Matrix.charpoly_map,
      show A.map Complex.ofRealHom = A.map Complex.ofReal from rfl] at heq
    simpa [Complex.ofRealHom_eq_coe] using heq.symm
  have hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal),
      μ ≠ (Matrix.perronRoot A : ℂ) → ‖μ‖ < Matrix.perronRoot A :=
    fun μ hμ hne ↦ hPrim.norm_lt_of_mem_spectrum hvpos hAv hμ hne
  have hmem_lam : (Matrix.perronRoot A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]; obtain ⟨b₀⟩ := ‹Nonempty B›
    refine ⟨fun b ↦ (v b : ℂ), fun h0 ↦ (hvpos b₀).ne' (Complex.ofReal_eq_zero.mp (congrFun h0 b₀)),
      by ext b; simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
        congrArg Complex.ofReal (congrFun hAv b)⟩
  obtain ⟨hv_posw, hv_cone⟩ :=
    isPositiveWeight_perron_eigenvector_of_isIrreducible hRec hirr hSub hvpos hAv
  refine ⟨hr_eq.symm ▸ hr, one_le_perronRoot_of_isIrreducible_int hirr,
    one_lt_perronRoot_of_isPrimitive_int hPrim, hsimp,
    ⟨hmem_lam, fun μ hμ hne ↦ (Complex.re_le_norm μ).trans_lt (hspec μ hμ hne)⟩,
    hspec, v, hvpos, hAv, hv_posw, hv_cone, fun w μ hw0 hwne hAw ↦
      ⟨hirr.eq_of_mulVec_eq_smul_of_nonneg hvpos hAv hw0 hwne hAw,
        hirr.exists_pos_eq_smul_of_mulVec_eq_smul hvpos hAv hw0 hwne hAw⟩⟩

/-- Convenient constructor for `IsPseudoAnosovTrainTrackTransition`. -/
theorem isPseudoAnosovTrainTrackTransition_of_primitive {V B : Type*} [Fintype B] [DecidableEq B]
    [DecidableEq V] {τ : TrainTrack V B} (hSmooth : τ.IsSmooth)
    (hRec : τ.IsRecurrent) {M : Matrix B B ℤ} (hPrim : (M.map (Int.cast : ℤ → ℝ)).IsPrimitive)
    (hSub : ∀ w ∈ τ.switchSubspace, (M.map (Int.cast : ℤ → ℝ)) *ᵥ w ∈ τ.switchSubspace)
    (hnondeg : 2 ≤ Fintype.card B ∨ ∃ i j, 2 ≤ M i j) :
    IsPseudoAnosovTrainTrackTransition τ M :=
  ⟨hSmooth, hRec, hPrim, hSub,
    (primitiveTransitionMatrix_perronFrobenius_stretch τ hSmooth hRec M hPrim hSub).2.2.1 hnondeg⟩

end PerronFrobeniusStretch

/-! ### 4. Symplectic Lift, Self-Reciprocity, Algebraic Units, Degree Bound, and Salem Criteria -/

section SymplecticAndSalem

private lemma aeval_real_to_complex {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
    [IsScalarTower R ℝ ℂ] {p : R[X]} {x : ℝ} (h : Polynomial.aeval x p = 0) :
    Polynomial.aeval (x : ℂ) p = 0 := by
  change Polynomial.aeval (algebraMap ℝ ℂ x) p = 0
  rw [Polynomial.aeval_algebraMap_apply, h, map_zero]

/-- **Symplectic self-reciprocity**: the charpoly of a symplectic matrix is self-reciprocal. -/
theorem symplecticGroup_charpoly_isSelfReciprocal {l R : Type*} [Fintype l] [DecidableEq l]
    [CommRing R] {M : Matrix (l ⊕ l) (l ⊕ l) R} (hM : M ∈ Matrix.symplecticGroup l R) :
    IsSelfReciprocalPolynomial M.charpoly := by
  rw [isSelfReciprocalPolynomial_iff, Matrix.reverse_charpoly,
    SymplecticGroup.charpolyRev_eq_charpoly hM]

/-- Reciprocal root pairing for integer symplectic characteristic polynomials. -/
theorem symplecticGroup_charpoly_aeval_inv_iff {g : ℕ}
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : M ∈ Matrix.symplecticGroup (Fin g) ℤ) {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    Polynomial.aeval x M.charpoly = 0 ↔ Polynomial.aeval x⁻¹ M.charpoly = 0 := by
  simpa [Polynomial.aeval_def] using
    ((symplecticGroup_charpoly_isSelfReciprocal hM).eval₂_inv_eq_zero_iff
      (algebraMap ℤ K) hx).symm

/-- Nonzero real roots of symplectic `M.charpoly` are algebraic units of degree `≤ 2 * g`. -/
theorem isAlgebraicUnit_of_mem_symplecticGroup {g : ℕ}
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : M ∈ Matrix.symplecticGroup (Fin g) ℤ) {lam : ℝ} (hlam : lam ≠ 0)
    (hroot : Polynomial.aeval lam M.charpoly = 0) :
    IsAlgebraicUnit lam ∧ (minpoly ℚ lam).natDegree ≤ 2 * g ∧
      (minpoly ℤ lam).natDegree ≤ 2 * g ∧ Polynomial.aeval lam⁻¹ M.charpoly = 0 := by
  have hmon := Matrix.charpoly_monic M
  have hint : IsIntegral ℤ lam := ⟨M.charpoly, hmon, hroot⟩
  have hroot_inv := (symplecticGroup_charpoly_aeval_inv_iff hM hlam).mp hroot
  have hdegQ : (minpoly ℚ lam).natDegree ≤ 2 * g :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ lam <| by
      rw [Polynomial.aeval_map_algebraMap, hroot]) (hmon.map (algebraMap ℤ ℚ)).ne_zero).trans <|
      Polynomial.natDegree_map_le.trans_eq <| by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hdegZ : (minpoly ℤ lam).natDegree ≤ 2 * g := by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,
      (minpoly.monic hint).natDegree_map] at hdegQ
  exact ⟨⟨hlam, hint, ⟨M.charpoly, hmon, hroot_inv⟩⟩, hdegQ, hdegZ, hroot_inv⟩

/-- Self-reciprocal Salem criterion. -/
theorem isSalemUnit_of_isSelfReciprocal_minpoly {lam : ℝ} (hlam : 1 < lam)
    (hint : IsIntegral ℤ lam) (hsr : IsSelfReciprocalPolynomial (minpoly ℤ lam))
    (hle : ∀ γ ∈ (minpoly ℚ lam).rootSet ℂ, γ ≠ (lam : ℂ) → ‖γ‖ ≤ 1)
    (hdeg3 : 3 ≤ (minpoly ℚ lam).natDegree) : IsSalemUnit lam := by
  have hirrQ := minpoly.irreducible (hint.tower_top (A := ℚ))
  have hcard : Fintype.card ((minpoly ℚ lam).rootSet ℂ) = (minpoly ℚ lam).natDegree :=
    Polynomial.card_rootSet_eq_natDegree hirrQ.separable (IsAlgClosed.splits _)
  have hsrQ : IsSelfReciprocalPolynomial (minpoly ℚ lam) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, isSelfReciprocalPolynomial_iff,
      Polynomial.reverse_map_of_isUnit_leadingCoeff
        (by rw [(minpoly.monic hint).leadingCoeff]; exact isUnit_one), hsr]
  have hunit : IsAlgebraicUnit lam := isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero.mpr
    ⟨hint, by simp [hsr.coeff_zero_eq_leadingCoeff, (minpoly.monic hint).leadingCoeff]⟩
  obtain ⟨γ, hγ, hne_lam, hne_inv⟩ :
      ∃ γ ∈ (minpoly ℚ lam).rootSet ℂ, γ ≠ (lam : ℂ) ∧ γ ≠ (lam : ℂ)⁻¹ := by
    by_contra hnone; push Not at hnone; let s : Finset ℂ := {(lam : ℂ), (lam : ℂ)⁻¹}
    have hsub : ∀ γ : (minpoly ℚ lam).rootSet ℂ, γ.1 ∈ s := fun ⟨γ, hγ⟩ ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (hnone γ hγ)
    have hle2 := Fintype.card_le_of_injective
      (fun γ : (minpoly ℚ lam).rootSet ℂ ↦ (⟨γ.1, hsub γ⟩ : s))
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    have hcard_s : Fintype.card s ≤ 2 :=
      (Fintype.card_coe s).symm ▸ (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hγ0 : γ ≠ 0 := fun h0 ↦ hsrQ.eval_zero_ne_zero hirrQ.ne_zero <| (algebraMap ℚ ℂ).injective
    (by rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
        exact (Polynomial.mem_rootSet_of_ne hirrQ.ne_zero).mp (h0 ▸ hγ))
  have hγinv : γ⁻¹ ∈ (minpoly ℚ lam).rootSet ℂ :=
    (Polynomial.mem_rootSet_of_ne hirrQ.ne_zero).mpr <| (Polynomial.aeval_def _ _).trans <|
      (hsrQ.eval₂_inv_eq_zero_iff (algebraMap ℚ ℂ) hγ0).mpr <|
        (Polynomial.aeval_def _ _).symm.trans ((Polynomial.mem_rootSet_of_ne hirrQ.ne_zero).mp hγ)
  have hge : 1 ≤ ‖γ‖ := (inv_le_one_iff₀.mp <| (norm_inv γ ▸ hle γ⁻¹ hγinv fun h ↦
    hne_inv (by rw [← h, inv_inv]))).resolve_left (not_le.mpr (norm_pos_iff.mpr hγ0))
  exact ⟨⟨hlam, hint, hle, γ, hγ, le_antisymm (hle γ hγ hne_lam) hge⟩, hunit⟩

/-- In genus `g = 1`, any real root `λ > 1` of symplectic `M.charpoly` is a quadratic Pisot unit. -/
theorem isPisotUnit_of_mem_symplecticGroup_fin_one
    {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ}
    (hM : M ∈ Matrix.symplecticGroup (Fin 1) ℤ) {lam : ℝ} (hlam : 1 < lam)
    (hroot : Polynomial.aeval lam M.charpoly = 0) :
    IsPisotUnit lam ∧ (minpoly ℚ lam).natDegree = 2 ∧ minpoly ℤ lam = M.charpoly := by
  have hlam0 : lam ≠ 0 := by linarith
  obtain ⟨hunit, hdegQ, _, hroot_inv⟩ := isAlgebraicUnit_of_mem_symplecticGroup hM hlam0 hroot
  have hdeg_char : M.charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin]
  have hpos_deg := minpoly.natDegree_pos (hunit.2.1.tower_top (A := ℚ))
  have hne1 : (minpoly ℚ lam).natDegree ≠ 1 := fun h1 ↦ by
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h1
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral ℤ q by
      rw [← isIntegral_algebraMap_iff (A := ℚ) (B := ℝ), hq]; exact hunit.2.1)
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral ℤ q⁻¹ by
      rw [← isIntegral_algebraMap_iff (A := ℚ) (B := ℝ), map_inv₀, hq]; exact hunit.2.2)
    have hnR : (n : ℝ) = lam := by simpa [hq] using congrArg (algebraMap ℚ ℝ) hn
    have hmR : (m : ℝ) = lam⁻¹ := by simpa [hq] using congrArg (algebraMap ℚ ℝ) hm
    rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨m, Int.cast_injective (α := ℝ) <| by
      push_cast; rw [hnR, hmR, mul_inv_cancel₀ hlam0]⟩) with rfl | rfl <;>
      · norm_num at hnR; linarith
  have hdeg2 : (minpoly ℚ lam).natDegree = 2 := by omega
  have hminQ : minpoly ℚ lam = M.charpoly.map (algebraMap ℤ ℚ) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hunit.2.1.tower_top (A := ℚ)))
      ((Matrix.charpoly_monic M).map (algebraMap ℤ ℚ))
      (minpoly.dvd ℚ lam (by rw [Polynomial.aeval_map_algebraMap, hroot]))
      (by rw [(Matrix.charpoly_monic M).natDegree_map, hdeg_char, hdeg2])).symm
  have hminZ : minpoly ℤ lam = M.charpoly := Polynomial.map_injective _ (RingHom.injective_int _)
    (by rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hunit.2.1, hminQ])
  have hchar_fac : M.charpoly.map (algebraMap ℤ ℂ) =
      (Polynomial.X - Polynomial.C (lam : ℂ)) * (Polynomial.X - Polynomial.C (lam : ℂ)⁻¹) := by
    have hdvd : ∀ μ : ℝ, Polynomial.aeval μ M.charpoly = 0 →
        Polynomial.X - Polynomial.C (μ : ℂ) ∣ M.charpoly.map (algebraMap ℤ ℂ) := fun μ hμ ↦
      Polynomial.dvd_iff_isRoot.mpr <| by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]; exact aeval_real_to_complex hμ
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _))
      ((Matrix.charpoly_monic M).map _) ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr <| sub_ne_zero.mpr fun h ↦ by
          have hrl : lam = lam⁻¹ := by exact_mod_cast h
          nlinarith [show lam * lam = 1 by nth_rw 2 [hrl]; exact mul_inv_cancel₀ hlam0])).mul_dvd
        (hdvd lam hroot) (by simpa [Complex.ofReal_inv] using hdvd lam⁻¹ hroot_inv)) ?_
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg_char,
      (Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_sub_C _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hpisot : TauCeti.IsPisot lam := TauCeti.IsPisot.of_monic (Matrix.charpoly_monic M)
    hroot hlam fun γ hγ hne' ↦ by
      rw [Polynomial.aroots_def, hchar_fac, Polynomial.mem_roots
        ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).ne_zero] at hγ
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hγ
      rcases hγ with rfl | rfl; · exact (hne' rfl).elim
      · simpa [abs_of_pos (zero_lt_one.trans hlam)] using inv_lt_one_of_one_lt₀ hlam
  exact ⟨⟨hpisot, hunit⟩, hdeg2, hminZ⟩

/-- **Symplectic dilatation unit, degree bound, and Salem criteria theorem**. -/
theorem pseudoAnosovDilatation_salemReciprocal_degreeBound (g : ℕ)
    (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hM : M ∈ Matrix.symplecticGroup (Fin g) ℤ) (lam : ℝ) (hlam : 1 < lam)
    (hroot : Polynomial.aeval lam M.charpoly = 0) :
    IsSelfReciprocalPolynomial M.charpoly ∧ M.charpoly.natDegree = 2 * g ∧
      IsAlgebraicUnit lam ∧ (minpoly ℚ lam).natDegree ≤ 2 * g ∧
      (minpoly ℤ lam).natDegree ≤ 2 * g ∧ Polynomial.aeval lam⁻¹ M.charpoly = 0 ∧
      ((∀ γ ∈ (minpoly ℚ lam).rootSet ℂ, γ ≠ (lam : ℂ) → ‖γ‖ ≤ 1) →
        (∃ γ ∈ (minpoly ℚ lam).rootSet ℂ, ‖γ‖ = 1) → IsSalemUnit lam) ∧
      (IsSelfReciprocalPolynomial (minpoly ℤ lam) →
        (∀ γ ∈ (minpoly ℚ lam).rootSet ℂ, γ ≠ (lam : ℂ) → ‖γ‖ ≤ 1) →
        3 ≤ (minpoly ℚ lam).natDegree → IsSalemUnit lam) ∧
      (∀ hg : g = 1,
        let M₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ := hg ▸ M
        IsPisotUnit lam ∧ (minpoly ℚ lam).natDegree = 2 ∧ minpoly ℤ lam = M₁.charpoly) := by
  have hdeg : M.charpoly.natDegree = 2 * g := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin, two_mul]
  obtain ⟨hunit, hdegQ, hdegZ, hroot_inv⟩ :=
    isAlgebraicUnit_of_mem_symplecticGroup hM (by linarith) hroot
  refine ⟨symplecticGroup_charpoly_isSelfReciprocal hM, hdeg, hunit, hdegQ, hdegZ, hroot_inv,
    fun hle hex ↦ ⟨⟨hlam, hunit.2.1, hle, hex⟩, hunit⟩,
    fun hsrZ hle hdeg3 ↦ isSalemUnit_of_isSelfReciprocal_minpoly hlam hunit.2.1 hsrZ hle hdeg3,
    fun hg ↦ by subst hg; exact isPisotUnit_of_mem_symplecticGroup_fin_one hM hlam hroot⟩

end SymplecticAndSalem

/-! ### 5. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

/-! #### 5.1. Arnold's Cat Map -/

/-- Arnold's cat map matrix `!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ`. -/
def arnoldCatMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]

/-- Entrywise evaluation of `arnoldCatMatrix`. -/
@[grind =]
theorem arnoldCatMatrix_apply (i j : Fin 2) :
    arnoldCatMatrix i j = (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j := by rfl

/-- Arnold's cat map factors as the product of the two standard torus Dehn twists. -/
theorem arnoldCatMatrix_eq_dehnTwists :
    arnoldCatMatrix = !![1, 1; 0, 1] * !![1, 0; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Arnold's cat matrix reindexed to `Fin 1 ⊕ Fin 1` via `finSumFinEquiv`. -/
def arnoldCatSymplectic : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
  arnoldCatMatrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm

/-- `arnoldCatSymplectic` belongs to `Matrix.symplecticGroup (Fin 1) ℤ`. -/
theorem arnoldCatSymplectic_mem_symplecticGroup :
    arnoldCatSymplectic ∈ Matrix.symplecticGroup (Fin 1) ℤ := by
  rw [SymplecticGroup.mem_iff]; ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    · simp only [arnoldCatSymplectic, arnoldCatMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.J,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
        Equiv.symm_symm]; decide

/-- The real matrix `arnoldCatMatrix.map Int.cast` is primitive (`IsPrimitive`). -/
theorem isPrimitive_arnoldCatMatrix : (arnoldCatMatrix.map (Int.cast : ℤ → ℝ)).IsPrimitive := by
  refine ⟨fun i j ↦ ?_, 1, Nat.one_pos, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [arnoldCatMatrix]
  · rw [pow_one]; fin_cases i <;> fin_cases j <;> norm_num [arnoldCatMatrix]

private lemma arnoldCat_eigenvector_mulVec :
    (arnoldCatMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ ![(1 + Real.sqrt 5) / 2, 1] =
      ((3 + Real.sqrt 5) / 2) • ![(1 + Real.sqrt 5) / 2, 1] := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    arnoldCatMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul]
  · push_cast; ring_nf; rw [h5]; ring
  · push_cast; ring

/-- Exact Perron root of Arnold's cat map: `(3 + Real.sqrt 5) / 2`. -/
theorem perronRoot_arnoldCatMatrix :
    Matrix.perronRoot (arnoldCatMatrix.map (Int.cast : ℤ → ℝ)) = (3 + Real.sqrt 5) / 2 :=
  perronRoot_eq_of_nonneg_mulVec isPrimitive_arnoldCatMatrix.nonneg
    (fun i ↦ by fin_cases i <;> dsimp <;> positivity) arnoldCat_eigenvector_mulVec

/-- Arnold's cat map has Perron root strictly greater than `1`. -/
theorem one_lt_perronRoot_arnoldCatMatrix :
    1 < Matrix.perronRoot (arnoldCatMatrix.map (Int.cast : ℤ → ℝ)) := by
  rw [perronRoot_arnoldCatMatrix]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

/-- The characteristic polynomial of Arnold's cat map is `X ^ 2 - 3 * X + 1`. -/
theorem charpoly_arnoldCatMatrix :
    arnoldCatMatrix.charpoly = Polynomial.X ^ 2 - 3 * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, (by rw [Matrix.trace_fin_two]; decide : arnoldCatMatrix.trace = 3),
    (by rw [Matrix.det_fin_two]; decide : arnoldCatMatrix.det = 1)]; simp only [map_one, map_ofNat]

/-- The charpoly of `arnoldCatSymplectic` equals `X ^ 2 - 3 * X + 1` and is self-reciprocal. -/
theorem charpoly_arnoldCatSymplectic :
    arnoldCatSymplectic.charpoly = Polynomial.X ^ 2 - 3 * Polynomial.X + 1 ∧
      IsSelfReciprocalPolynomial arnoldCatSymplectic.charpoly :=
  ⟨by rw [arnoldCatSymplectic, Matrix.charpoly_reindex, charpoly_arnoldCatMatrix],
    symplecticGroup_charpoly_isSelfReciprocal arnoldCatSymplectic_mem_symplecticGroup⟩

/-- `(3 + √5) / 2` is a quadratic Pisot unit with minimal polynomial `X ^ 2 - 3 * X + 1`. -/
theorem arnoldCatStretch_pisotUnit_and_inv :
    IsAlgebraicUnit ((3 + Real.sqrt 5) / 2) ∧ IsPisotUnit ((3 + Real.sqrt 5) / 2) ∧
      minpoly ℤ ((3 + Real.sqrt 5) / 2) = Polynomial.X ^ 2 - 3 * Polynomial.X + 1 ∧
      (minpoly ℚ ((3 + Real.sqrt 5) / 2)).natDegree = 2 ∧
      ((3 + Real.sqrt 5) / 2)⁻¹ = (3 - Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : 1 < (3 + Real.sqrt 5) / 2 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  have hroot : Polynomial.aeval ((3 + Real.sqrt 5) / 2) arnoldCatSymplectic.charpoly = 0 := by
    rw [charpoly_arnoldCatSymplectic.1]; simp only [map_add, map_sub, map_pow, map_mul, map_ofNat,
      map_one, Polynomial.aeval_X]; ring_nf; rw [h5]; ring
  obtain ⟨hpisot, hdeg, hmin⟩ :=
    isPisotUnit_of_mem_symplecticGroup_fin_one arnoldCatSymplectic_mem_symplecticGroup hgt hroot
  exact ⟨hpisot.2, hpisot, hmin.trans charpoly_arnoldCatSymplectic.1, hdeg,
    inv_eq_of_mul_eq_one_right (by ring_nf; rw [h5]; ring)⟩

/-- Arnold's cat matrix reindexed to `Bool` via `finTwoEquiv` is pseudo-Anosov on
`figureEightTrainTrack`. -/
theorem isPseudoAnosov_arnoldCat_figureEight :
    IsPseudoAnosovTrainTrackTransition figureEightTrainTrack
      (arnoldCatMatrix.reindex finTwoEquiv finTwoEquiv) := by
  refine ⟨isSmooth_figureEightTrainTrack, isRecurrent_figureEightTrainTrack,
    ⟨fun b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> norm_num [arnoldCatMatrix, finTwoEquiv], 1,
      Nat.one_pos,
      fun b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> norm_num [arnoldCatMatrix, finTwoEquiv]⟩,
    fun w _ ↦ by simp [switchSubspace_figureEightTrainTrack_eq_top], ?_⟩
  let B := (arnoldCatMatrix.reindex finTwoEquiv finTwoEquiv).map (Int.cast : ℤ → ℝ)
  have hsp : spectrum ℂ (B.map Complex.ofReal) =
      spectrum ℂ ((arnoldCatMatrix.map (Int.cast : ℤ → ℝ)).map Complex.ofReal) := by
    ext z; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly]
    rw [show B.map Complex.ofReal = ((arnoldCatMatrix.map (Int.cast : ℤ → ℝ)).map
      Complex.ofReal).reindex finTwoEquiv finTwoEquiv by ext; simp [B],
      Matrix.charpoly_reindex]
  rw [Matrix.perronRoot_def, spectralRadius_eq_of_unital, hsp, ← spectralRadius_eq_of_unital,
    ← Matrix.perronRoot_def]
  exact one_lt_perronRoot_arnoldCatMatrix

/-! #### 5.2. Non-Trivial 3-Branch Train Track and Negative Examples -/

/-- A 2-switch, 3-branch smooth recurrent train track with `switchSubspace ≠ ⊤`. -/
def threeBranchTrainTrack : TrainTrack Bool (Fin 3) :=
  ⟨fun b ε ↦ match b, ε with
    | 0, false => true | 0, true => false | 1, false => false | 1, true => true | 2, _ => false,
    fun _ ε ↦ ε⟩

/-- Endpoint evaluation of `threeBranchTrainTrack`. -/
@[simp, grind =]
theorem threeBranchTrainTrack_endPt (b : Fin 3) (ε : Bool) :
    threeBranchTrainTrack.endPt b ε = match b, ε with
      | 0, false => true | 0, true => false | 1, false => false | 1, true => true
      | 2, _ => false := by rfl

/-- Side orientation of `threeBranchTrainTrack`. -/
@[simp, grind =]
theorem threeBranchTrainTrack_side (b : Fin 3) (ε : Bool) :
    threeBranchTrainTrack.side b ε = ε := by rfl

/-- `threeBranchTrainTrack` is smooth and non-degenerate at both switches. -/
theorem isSmooth_threeBranchTrainTrack : threeBranchTrainTrack.IsSmooth := by
  rw [TrainTrack.isSmooth_iff]; refine ⟨⟨false⟩, ⟨0⟩, fun v ↦ ?_⟩
  cases v <;> [exact ⟨⟨1, false, rfl, rfl⟩, ⟨0, true, rfl, rfl⟩⟩;
               exact ⟨⟨0, false, rfl, rfl⟩, ⟨1, true, rfl, rfl⟩⟩]

/-- Exact characterization of `threeBranchTrainTrack.switchSubspace`: `w 0 = w 1`. -/
@[grind =]
theorem mem_switchSubspace_threeBranchTrainTrack_iff {w : Fin 3 → ℝ} :
    w ∈ threeBranchTrainTrack.switchSubspace ↔ w 0 = w 1 := by
  rw [TrainTrack.mem_switchSubspace_iff]; constructor
  · intro h; have ht := h true
    rw [TrainTrack.incomingWeight_eq_sum, TrainTrack.outgoingWeight_eq_sum,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three] at ht
    simpa [Fintype.sum_bool] using ht
  · intro h01 v
    rw [TrainTrack.incomingWeight_eq_sum, TrainTrack.outgoingWeight_eq_sum,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three]
    cases v <;> simp [h01]

/-- `threeBranchTrainTrack.switchSubspace` is a proper subspace (`≠ ⊤`). -/
theorem switchSubspace_threeBranchTrainTrack_ne_top :
    threeBranchTrainTrack.switchSubspace ≠ ⊤ := fun h ↦ by
  have hmem : (![1, 0, 0] : Fin 3 → ℝ) ∈ threeBranchTrainTrack.switchSubspace :=
    h ▸ Submodule.mem_top
  rw [mem_switchSubspace_threeBranchTrainTrack_iff] at hmem; norm_num at hmem

/-- `threeBranchTrainTrack` is recurrent, witnessed by `![1, 1, 1]`. -/
theorem isRecurrent_threeBranchTrainTrack : threeBranchTrainTrack.IsRecurrent :=
  TrainTrack.isRecurrent_iff.mpr ⟨fun _ ↦ 1, TrainTrack.isPositiveWeight_iff.mpr
    ⟨fun _ ↦ zero_lt_one, mem_switchSubspace_threeBranchTrainTrack_iff.mpr rfl⟩⟩

/-- Primitive `3 × 3` integer matrix preserving `threeBranchTrainTrack.switchSubspace`. -/
def threeBranchTransitionMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 0, 2, 1; 1, 0, 1]

/-- Entrywise evaluation of `threeBranchTransitionMatrix`. -/
@[grind =]
theorem threeBranchTransitionMatrix_apply (i j : Fin 3) :
    threeBranchTransitionMatrix i j =
      (!![1, 1, 1; 0, 2, 1; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) i j := by rfl

/-- `threeBranchTransitionMatrix.map Int.cast` is primitive (`k = 2`). -/
theorem isPrimitive_threeBranchTransitionMatrix :
    (threeBranchTransitionMatrix.map (Int.cast : ℤ → ℝ)).IsPrimitive := by
  refine ⟨fun i j ↦ ?_, 2, by decide, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [threeBranchTransitionMatrix]
  · rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [threeBranchTransitionMatrix]

/-- `threeBranchTransitionMatrix` preserves `threeBranchTrainTrack.switchSubspace`. -/
theorem threeBranchTransitionMatrix_mapsTo_switchSubspace :
    ∀ w ∈ threeBranchTrainTrack.switchSubspace,
      (threeBranchTransitionMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ w ∈
        threeBranchTrainTrack.switchSubspace := by
  intro w hw; rw [mem_switchSubspace_threeBranchTrainTrack_iff] at hw ⊢
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
    threeBranchTransitionMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num; linarith

private lemma threeBranch_eigenvector_mulVec :
    (threeBranchTransitionMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ ![(1 + Real.sqrt 5) / 2,
      (1 + Real.sqrt 5) / 2, 1] = ((3 + Real.sqrt 5) / 2) • ![(1 + Real.sqrt 5) / 2,
        (1 + Real.sqrt 5) / 2, 1] := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.map_apply, threeBranchTransitionMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  · push_cast; ring_nf; rw [h5]; ring
  · push_cast; ring_nf; rw [h5]; ring
  · push_cast; ring

/-- Positive 3-branch pseudo-Anosov transition with `switchSubspace ≠ ⊤` and Perron root
`(3 + √5) / 2`. -/
theorem isPseudoAnosov_threeBranchTrainTrack :
    threeBranchTrainTrack.switchSubspace ≠ ⊤ ∧
      IsPseudoAnosovTrainTrackTransition threeBranchTrainTrack threeBranchTransitionMatrix ∧
      Matrix.perronRoot (threeBranchTransitionMatrix.map (Int.cast : ℤ → ℝ)) =
        (3 + Real.sqrt 5) / 2 ∧
      threeBranchTrainTrack.IsPositiveWeight
        ![(1 + Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2, 1] := by
  have hirr := isPrimitive_threeBranchTransitionMatrix.isIrreducible
  have hpos : ∀ b : Fin 3, 0 < (![(1 + Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2, 1] :
      Fin 3 → ℝ) b := fun b ↦ by fin_cases b <;> dsimp <;> positivity
  have hpr := perronRoot_eq_of_nonneg_mulVec hirr.nonneg hpos threeBranch_eigenvector_mulVec
  exact ⟨switchSubspace_threeBranchTrainTrack_ne_top,
    isPseudoAnosovTrainTrackTransition_of_primitive isSmooth_threeBranchTrainTrack
      isRecurrent_threeBranchTrainTrack isPrimitive_threeBranchTransitionMatrix
      threeBranchTransitionMatrix_mapsTo_switchSubspace (Or.inl (by simp)), hpr,
    (isPositiveWeight_perron_eigenvector_of_isIrreducible isRecurrent_threeBranchTrainTrack hirr
      threeBranchTransitionMatrix_mapsTo_switchSubspace hpos
      (hpr ▸ threeBranch_eigenvector_mulVec)).1⟩

/-- Negative periodic example: the identity matrix is periodic and not pseudo-Anosov. -/
theorem not_isPseudoAnosov_identity {V B : Type*} [Fintype B] [DecidableEq B] [DecidableEq V]
    (τ : TrainTrack V B) :
    IsPeriodicTransitionMatrix ((1 : Matrix B B ℤ).map (Int.cast : ℤ → ℝ)) ∧
      ¬ IsPseudoAnosovTrainTrackTransition τ (1 : Matrix B B ℤ) := by
  have hone : (1 : Matrix B B ℤ).map (Int.cast : ℤ → ℝ) = 1 :=
    Matrix.map_one (Int.cast : ℤ → ℝ) Int.cast_zero Int.cast_one
  rw [hone]; exact ⟨IsPeriodicTransitionMatrix.one, fun hPA ↦
    hPA.not_isPeriodicTransitionMatrix (by rw [hone]; exact IsPeriodicTransitionMatrix.one)⟩

/-- Upper-triangular reducible integer matrix `!![2, 1; 0, 1]`. -/
def reducibleBlockMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 1]

/-- Negative reducible example: `reducibleBlockMatrix` is reducible and not pseudo-Anosov. -/
theorem not_isPseudoAnosov_reducible_block :
    IsReducibleTransitionMatrix
        ((reducibleBlockMatrix.reindex finTwoEquiv finTwoEquiv).map (Int.cast : ℤ → ℝ)) ∧
      ¬ IsPseudoAnosovTrainTrackTransition figureEightTrainTrack
        (reducibleBlockMatrix.reindex finTwoEquiv finTwoEquiv) := by
  have hred : IsReducibleTransitionMatrix ((reducibleBlockMatrix.reindex finTwoEquiv
      finTwoEquiv).map (Int.cast : ℤ → ℝ)) := ⟨{true}, ⟨true, rfl⟩, ⟨false, by simp⟩,
    fun i hi j hj ↦ by
      obtain rfl : i = true := hi; obtain rfl : j = false := by cases j <;> simp_all
      simp [reducibleBlockMatrix, finTwoEquiv]⟩
  exact ⟨hred, fun hPA ↦ hPA.not_isReducibleTransitionMatrix hred⟩

/-! #### 5.3. Genus-2 Penner–Dehn Twist Symplectic Product and Degree-4 Salem Unit -/

/-- Genus-2 Penner–Dehn twist product `T_{a₁} * T_{b₁} * T_{a₁+a₂} * T_{b₂}⁻¹`. -/
def pennerGenusTwoMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.symplecticTransvection (Sum.elim ![1, 0] ![0, 0]) (1 : ℤ) *
    Matrix.symplecticTransvection (Sum.elim ![0, 0] ![1, 0]) (1 : ℤ) *
    Matrix.symplecticTransvection (Sum.elim ![1, 1] ![0, 0]) (1 : ℤ) *
    Matrix.symplecticTransvection (Sum.elim ![0, 0] ![0, 1]) (-1 : ℤ)

/-- `pennerGenusTwoMatrix` belongs to `Matrix.symplecticGroup (Fin 2) ℤ`. -/
theorem pennerGenusTwoMatrix_mem_symplecticGroup :
    pennerGenusTwoMatrix ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  let G := Matrix.symplecticGroup (Fin 2) ℤ
  exact G.mul_mem (G.mul_mem (G.mul_mem (Matrix.symplecticTransvection_mem_symplecticGroup _ _)
    (Matrix.symplecticTransvection_mem_symplecticGroup _ _))
    (Matrix.symplecticTransvection_mem_symplecticGroup _ _))
      (Matrix.symplecticTransvection_mem_symplecticGroup _ _)

/-- Explicit `Fin 4 × Fin 4` matrix entry formula for `pennerGenusTwoMatrix`. -/
theorem pennerGenusTwoMatrix_reindex_eq :
    pennerGenusTwoMatrix.reindex finSumFinEquiv finSumFinEquiv =
      !![0, 0, -1, 0; 0, 2, -1, -1; 1, 1, 0, -1; 0, -1, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [pennerGenusTwoMatrix, Matrix.symplecticTransvection_eq_one_add,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMul_eq_sum,
        Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two, smul_eq_mul]; decide

/-- The charpoly of `pennerGenusTwoMatrix` is `X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 3 * X + 1`. -/
theorem charpoly_pennerGenusTwoMatrix :
    pennerGenusTwoMatrix.charpoly =
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 - 3 * Polynomial.X + 1 := by
  let M4 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, 0; 0, 2, -1, -1; 1, 1, 0, -1; 0, -1, 0, 1]
  rw [show pennerGenusTwoMatrix.charpoly = M4.charpoly by
    dsimp [M4]; rw [← pennerGenusTwoMatrix_reindex_eq, Matrix.charpoly_reindex]]
  let P : ℤ[X] :=
    Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 - 3 * Polynomial.X + 1
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (M4.charpoly - P)
    {-2, -1, 0, 1, 2} (fun t ht ↦ ?_) <| (Polynomial.natDegree_sub_le _ _).trans_lt
      ((max_le (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
        (by dsimp [P]; compute_degree!)).trans_lt (by decide)))
  rw [Polynomial.eval_sub, Matrix.eval_charpoly]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    · rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.submatrix_apply, Matrix.diagonal_apply, Fin.succAbove, M4, P, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]; norm_num

/-- Dominant root `((3 + √5)/2 + √(((3 + √5)/2)^2 - 4)) / 2` of `pennerGenusTwoMatrix.charpoly`. -/
noncomputable def pennerGenusTwoDilatation : ℝ :=
  ((3 + Real.sqrt 5) / 2 + Real.sqrt (((3 + Real.sqrt 5) / 2) ^ 2 - 4)) / 2

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_eq_quad_of_deg_le_two {p : (ZMod 2)[X]} (hp1 : 1 ≤ p.natDegree)
    (hp2 : p.natDegree ≤ 2) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    p = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  have heq : ∀ c : ZMod 2, c ≠ 0 → c = 1 := fun c h ↦ (zmod2_cases c).resolve_left h
  have h0c : p.coeff 0 = 1 := heq _ (by rwa [Polynomial.coeff_zero_eq_eval_zero])
  have hlead : p.coeff p.natDegree = 1 :=
    heq _ (Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hp1)
  rcases Nat.lt_or_eq_of_le hp2 with hlt | hd2
  · have hd1 : p.natDegree = 1 := by omega
    have hpe : p = Polynomial.X + 1 := by
      rw [Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hd1.le),
        ← hd1, hlead, h0c]; simp
    exact absurd (by rw [hpe]; simpa only [Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] using show (1 + 1 : ZMod 2) = 0 from rfl) h1
  · have h2c : p.coeff 2 = 1 := (congrArg p.coeff hd2.symm).trans hlead
    have hsum := Polynomial.as_sum_range' p 3 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one] at hsum
    have h1c : p.coeff 1 = 1 := heq _ fun hc1 ↦ h1 <| by
      rw [hsum, h0c, hc1, h2c]; simpa only [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_one, one_pow, add_zero,
        zero_mul] using show (1 + 1 : ZMod 2) = 0 from rfl
    rw [hsum, h0c, h1c, h2c]; simp only [map_one, one_mul]

private lemma irreducible_pennerCharpolyInt :
    Irreducible (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 -
      3 * Polynomial.X + 1 : ℤ[X]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : (ZMod 2)[X]) = 0 :=
    (Polynomial.C_ofNat 2).symm.trans (show Polynomial.C (2 : ZMod 2) = 0 from map_zero _)
  have h3 : (3 : (ZMod 2)[X]) = 1 :=
    (Polynomial.C_ofNat 3).symm.trans (show Polynomial.C (3 : ZMod 2) = 1 from map_one _)
  let P : ℤ[X] :=
    Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 - 3 * Polynomial.X + 1
  have hP_mon : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]; have h : P.natDegree = 4 := by
      dsimp [P]; compute_degree!
    rw [h]; dsimp [P]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  let Q : (ZMod 2)[X] := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  have hQ_irr : Irreducible Q := by
    have hQ_deg : Q.natDegree = 4 := by dsimp [Q]; compute_degree!
    have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ_deg
    have hQ_ev : ∀ r : ZMod 2, Q.eval r ≠ 0 := fun r ↦ by
      rcases zmod2_cases r with rfl | rfl; · simp [Q]
      · simpa [Q] using show (1 + 1 + 1 + 1 + 1 : ZMod 2) ≠ 0 from one_ne_zero
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun {A B} hAB ↦ ?_⟩
    have hA0 := left_ne_zero_of_mul (hAB ▸ hQ_ne); have hB0 := right_ne_zero_of_mul (hAB ▸ hQ_ne)
    have hdeg : A.natDegree + B.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hQ_deg]
    have unit0 : ∀ p : (ZMod 2)[X], p ≠ 0 → p.natDegree = 0 → IsUnit p := fun p hp0 hd ↦ by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
      exact isUnit_C.mpr (Ne.isUnit fun hc ↦ hp0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc, map_zero]))
    by_cases hAd : A.natDegree = 0
    · exact Or.inl (unit0 A hA0 hAd)
    · by_cases hBd : B.natDegree = 0
      · exact Or.inr (unit0 B hB0 hBd)
      · exfalso
        have hq : ∀ {p q : (ZMod 2)[X]}, p * q = Q → 1 ≤ p.natDegree → p.natDegree ≤ 2 →
            p = 1 + Polynomial.X + Polynomial.X ^ 2 := fun hpq h1 h2 ↦
          zmod2_eq_quad_of_deg_le_two h1 h2
            (fun h ↦ hQ_ev 0 (by rw [← hpq, Polynomial.eval_mul, h, zero_mul]))
            (fun h ↦ hQ_ev 1 (by rw [← hpq, Polynomial.eval_mul, h, zero_mul]))
        have hA2 : A.natDegree ≤ 2 := by
          by_contra! hgt
          have hB_eq := hq (mul_comm A B ▸ hAB.symm) (by omega) (by omega)
          have : B.natDegree = 2 := by rw [hB_eq]; compute_degree!
          omega
        have hA_eq := hq hAB.symm (by omega) hA2
        have hB_eq := hq (mul_comm A B ▸ hAB.symm) (by omega)
          (by have : A.natDegree = 2 := (by rw [hA_eq]; compute_degree!); omega)
        rw [hA_eq, hB_eq] at hAB
        have hc1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hAB
        rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : (ZMod 2)[X]) *
            (1 + Polynomial.X + Polynomial.X ^ 2) = 1 + Polynomial.X ^ 2 + Polynomial.X ^ 4 +
              (2 : (ZMod 2)[X]) * (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) by ring,
          h2, zero_mul, add_zero] at hc1
        exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [Q, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_one] using hc1.symm)
  have hmap : P.map (Int.castRingHom (ZMod 2)) = Q := sub_eq_zero.mp <| by
    dsimp [P, Q]; simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, h3]
    rw [show (Polynomial.X ^ 4 - 1 * Polynomial.X ^ 3 + 1 * Polynomial.X ^ 2 - 1 * Polynomial.X + 1)
        - (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) =
      -(2 : (ZMod 2)[X]) * (Polynomial.X ^ 3 + Polynomial.X) by ring, h2, neg_zero, zero_mul]
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) P hP_mon
    (hmap ▸ hQ_irr)

/-- **Genus-2 Penner–Dehn twist Salem unit result**. -/
theorem pennerGenusTwoDilatation_isSalemUnit_and_charpoly :
    pennerGenusTwoMatrix ∈ Matrix.symplecticGroup (Fin 2) ℤ ∧
      IsSelfReciprocalPolynomial pennerGenusTwoMatrix.charpoly ∧
      pennerGenusTwoMatrix.charpoly.natDegree = 4 ∧ 1 < pennerGenusTwoDilatation ∧
      Polynomial.aeval pennerGenusTwoDilatation pennerGenusTwoMatrix.charpoly = 0 ∧
      IsSalemUnit pennerGenusTwoDilatation ∧
      minpoly ℤ pennerGenusTwoDilatation = pennerGenusTwoMatrix.charpoly := by
  let φ₂ : ℝ := (3 + Real.sqrt 5) / 2; let ψ₂ : ℝ := (3 - Real.sqrt 5) / 2
  let lam : ℝ := pennerGenusTwoDilatation
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  obtain ⟨hsq5_lo, hsq5_hi⟩ : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := ⟨by nlinarith, by nlinarith⟩
  have hdisc1 : 0 < φ₂ ^ 2 - 4 := by dsimp [φ₂]; nlinarith
  have hdisc2 : 0 < 4 - ψ₂ ^ 2 := by dsimp [ψ₂]; nlinarith
  let s : ℝ := Real.sqrt (φ₂ ^ 2 - 4); let t : ℝ := Real.sqrt (4 - ψ₂ ^ 2)
  have hs_sq : s ^ 2 = φ₂ ^ 2 - 4 := Real.sq_sqrt hdisc1.le
  have ht_sq : t ^ 2 = 4 - ψ₂ ^ 2 := Real.sq_sqrt hdisc2.le
  have hgt : 1 < lam := by
    have := Real.sqrt_pos.mpr hdisc1; change 1 < (φ₂ + s) / 2; dsimp [φ₂]; linarith
  let γ : ℂ := ⟨ψ₂ / 2, t / 2⟩
  have hγ_sq : Complex.normSq γ = 1 := by
    simp only [Complex.normSq_apply, γ]; ring_nf; rw [ht_sq]; ring
  have hγ_norm : ‖γ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg γ) two_ne_zero).mp
    (by rw [← Complex.normSq_eq_norm_sq, hγ_sq])
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsum_lam : (lam : ℂ) + (lam : ℂ)⁻¹ = (φ₂ : ℂ) := mul_right_cancel₀ hlam0 <| by
    have hrl : lam ^ 2 + 1 = φ₂ * lam := by
      change ((φ₂ + s) / 2) ^ 2 + 1 = φ₂ * ((φ₂ + s) / 2); ring_nf; rw [hs_sq]; ring
    rw [add_mul, inv_mul_cancel₀ hlam0, ← sq]; exact_mod_cast hrl
  have hfac1 : (Polynomial.X ^ 2 - Polynomial.C (φ₂ : ℂ) * Polynomial.X + 1 : ℂ[X]) =
      (Polynomial.X - Polynomial.C (lam : ℂ)) * (Polynomial.X - Polynomial.C (lam : ℂ)⁻¹) := by
    rw [← hsum_lam, ← Polynomial.C_1, ← mul_inv_cancel₀ hlam0]; simp only [map_add, map_mul]; ring
  have hfac2 : (Polynomial.X ^ 2 - Polynomial.C (ψ₂ : ℂ) * Polynomial.X + 1 : ℂ[X]) =
      (Polynomial.X - Polynomial.C γ) * (Polynomial.X - Polynomial.C (starRingEnd ℂ γ)) := by
    have hs : γ + starRingEnd ℂ γ = (ψ₂ : ℂ) := Complex.ext (by simp [γ]) (by simp [γ])
    have hp : γ * starRingEnd ℂ γ = 1 := by rw [Complex.mul_conj, hγ_sq]; simp
    rw [← hs, ← Polynomial.C_1, ← hp]; simp only [map_add, map_mul]; ring
  have hcharC : pennerGenusTwoMatrix.charpoly.map (algebraMap ℤ ℂ) =
      (Polynomial.X - Polynomial.C (lam : ℂ)) * (Polynomial.X - Polynomial.C (lam : ℂ)⁻¹) *
        ((Polynomial.X - Polynomial.C γ) * (Polynomial.X - Polynomial.C (starRingEnd ℂ γ))) := by
    rw [charpoly_pennerGenusTwoMatrix, ← hfac1, ← hfac2]
    have hsumC : (φ₂ : ℂ) + ψ₂ = 3 := by exact_mod_cast (show φ₂ + ψ₂ = 3 by dsimp [φ₂, ψ₂]; ring)
    have hprodC : (φ₂ : ℂ) * ψ₂ = 1 := by
      exact_mod_cast (show φ₂ * ψ₂ = 1 by dsimp [φ₂, ψ₂]; ring_nf; rw [h5]; ring)
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    calc (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 -
            3 * Polynomial.X + 1 : ℂ[X])
        = Polynomial.X ^ 4 - Polynomial.C ((φ₂ : ℂ) + (ψ₂ : ℂ)) * Polynomial.X ^ 3 +
            Polynomial.C (2 + (φ₂ : ℂ) * (ψ₂ : ℂ)) * Polynomial.X ^ 2 -
            Polynomial.C ((φ₂ : ℂ) + (ψ₂ : ℂ)) * Polynomial.X + 1 := by
          rw [hsumC, hprodC]; norm_num; simp only [Polynomial.C_ofNat]
      _ = (Polynomial.X ^ 2 - Polynomial.C (φ₂ : ℂ) * Polynomial.X + 1) *
            (Polynomial.X ^ 2 - Polynomial.C (ψ₂ : ℂ) * Polynomial.X + 1) := by
          simp only [map_add, map_mul, map_ofNat]; ring
  have hroot : Polynomial.aeval lam pennerGenusTwoMatrix.charpoly = 0 :=
    Complex.ofReal_injective <| by
      change (algebraMap ℝ ℂ) (Polynomial.aeval lam pennerGenusTwoMatrix.charpoly) =
        algebraMap ℝ ℂ 0
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.eval_map_algebraMap,
        hcharC]; simp
  have hmon := Matrix.charpoly_monic pennerGenusTwoMatrix
  have hirrQ : Irreducible (pennerGenusTwoMatrix.charpoly.map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp
      (charpoly_pennerGenusTwoMatrix ▸ irreducible_pennerCharpolyInt)
  have hint : IsIntegral ℤ lam := ⟨_, hmon, hroot⟩
  have hminQ : minpoly ℚ lam = pennerGenusTwoMatrix.charpoly.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirrQ
      (by rw [Polynomial.aeval_map_algebraMap, hroot]) (hmon.map _)).symm
  have hminZ : minpoly ℤ lam = pennerGenusTwoMatrix.charpoly := Polynomial.map_injective _
    (RingHom.injective_int _)
    (by rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hminQ])
  have hroot_iff : ∀ z : ℂ, z ∈ (minpoly ℚ lam).rootSet ℂ ↔
      z = lam ∨ z = (lam : ℂ)⁻¹ ∨ z = γ ∨ z = starRingEnd ℂ γ := fun z ↦ by
    rw [hminQ, Polynomial.mem_rootSet_of_ne hirrQ.ne_zero, Polynomial.aeval_map_algebraMap,
      ← Polynomial.eval_map_algebraMap, hcharC]; simp [sub_eq_zero, or_assoc]
  have hle : ∀ z ∈ (minpoly ℚ lam).rootSet ℂ, z ≠ (lam : ℂ) → ‖z‖ ≤ 1 := fun z hz hne ↦ by
    rcases (hroot_iff z).mp hz with rfl | rfl | rfl | rfl; · exact (hne rfl).elim
    · simpa [abs_of_pos (zero_lt_one.trans hgt)] using (inv_lt_one_of_one_lt₀ hgt).le
    · exact hγ_norm.le
    · simp [hγ_norm.le]
  exact ⟨pennerGenusTwoMatrix_mem_symplecticGroup,
    symplecticGroup_charpoly_isSelfReciprocal pennerGenusTwoMatrix_mem_symplecticGroup,
    by rw [charpoly_pennerGenusTwoMatrix]; compute_degree!, hgt, hroot,
    ⟨⟨hgt, hint, hle, γ, (hroot_iff γ).mpr (Or.inr (Or.inr (Or.inl rfl))), hγ_norm⟩,
      (isAlgebraicUnit_of_mem_symplecticGroup pennerGenusTwoMatrix_mem_symplecticGroup
        (by linarith) hroot).1⟩, hminZ⟩

end ConcreteWitnesses

end PaperLib.LowDimTopology.JSJNielsenThurstonAlg
