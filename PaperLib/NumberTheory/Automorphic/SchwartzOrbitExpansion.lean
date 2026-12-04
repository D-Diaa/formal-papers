module

public import PaperLib.NumberTheory.Automorphic.IndefiniteHermitianTheta
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hermitian Theta Kernels, Orbit Expansions, Rank Stratification, and Majorant Summability

Algebraic, number-theoretic, and archimedean Fourier-orbit theory of unitary theta series over
star extensions and number fields for general Hermitian rank `n >= 2` and tuple genus `m >= 1`,
following S. S. Kudla and J. J. Millson (1986), *The theta correspondence and harmonic forms I*,
Math. Ann. 274, 353-378, S. S. Kudla (1997), *Central derivatives of Eisenstein series and height
pairings*, Ann. of Math. (2) 146, 545-646, and Y. Liu (2011), *Arithmetic theta lifting and
L-derivatives for unitary groups*, Duke Math. J. 160, 1-63.

## Main declarations

* `momentMatrix`, `halfMomentMatrix`, `hermitianUnitaryGroup`, `momentFiber`: Hermitian moment
  map, column-isometry unitary group, equivalence with `UnitarySimilitude.U` for involutive forms,
  disjoint fiber partition, `U(H)`-stability, congruence covariance, and number-field trace laws.
* `momentSupport`, `latticeMomentFiber`, `thetaKernel`, `thetaOrbitalCoeff`,
  `generalWeilTranslate`, `thetaKernel_unipotent_fourier_expansion`,
  `fourier_inversion_thetaOrbitalCoeff`: unitary theta kernel, exact Hermitian Fourier orbit
  expansion, automorphic `U(H)(F)`-invariance, Levi congruence law, and character-orthogonality
  Fourier coefficient extraction.
* `thetaRankStratum`, `thetaConstantTerm`, `thetaIntermediateRank`, `thetaFullRank`,
  `klingenMomentBlock`, `IsAnisotropicForm`: rank stratification `0 <= r <= m`, rank and
  archimedean signature obstructions, Klingen block reduction, anisotropic null-fiber collapse and
  rank preservation, and indefinite isotropic multi-orbit non-collapse.
* `gaussianIntMatrix`, `summable_norm_siegelKudlaGaussian_gaussianInt`, `infiniteThetaKernel`,
  `infiniteThetaOrbitalCoeff`, `HermitianThetaLattice`, `picardThetaLattice`, `splitThetaLattice`:
  majorant domination on finite supports, unconditional summability and infinite Fourier orbit
  expansion over the Gaussian-integer lattice `Z[i]^{(p+q) x m}`, and general-rank configurations.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder
open NumberTheory.Automorphic.IndefiniteHermitianTheta

namespace NumberTheory.Automorphic.SchwartzOrbitExpansion

private lemma frobeniusSq_eq {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    frobeniusSq X = ∑ i : α, ∑ j : β, Complex.normSq (X i j) := rfl

private lemma posBlock_apply {p q m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) (a : Fin p)
    (j : Fin m) : posBlock X a j = X (Sum.inl a) j := rfl

private lemma negBlock_apply {p q m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) (b : Fin q)
    (j : Fin m) : negBlock X b j = X (Sum.inr b) j := rfl

/-! ### 1. Hermitian Moment Matrix and `U(H)`-Orbit Fibers over Star Rings and Number Fields -/

/-- Hermitian moment matrix `M_H(X) = Xᴴ H X ∈ M_m(E)` of an `n × m` tuple `X` over a commutative
star ring `E` with respect to a form matrix `H ∈ M_n(E)`. -/
def momentMatrix {n m E : Type*} [Fintype n] [CommRing E] [StarRing E]
    (H : Matrix n n E) (X : Matrix n m E) : Matrix m m E := Xᴴ * H * X

/-- Definitional unfolding of `momentMatrix`. -/
theorem momentMatrix_def {n m E : Type*} [Fintype n] [CommRing E] [StarRing E]
    (H : Matrix n n E) (X : Matrix n m E) : momentMatrix H X = Xᴴ * H * X := rfl

/-- Half-normalized Hermitian moment matrix `T_H(X) = (1/2) Xᴴ H X` over fields of characteristic
different from `2`, matching `(X, X)_H = 2 T`. -/
noncomputable def halfMomentMatrix {n m E : Type*} [Fintype n] [Field E] [StarRing E]
    (H : Matrix n n E) (X : Matrix n m E) : Matrix m m E := (2 : E)⁻¹ • momentMatrix H X

/-- When `(2 : E) ≠ 0`, `2 • halfMomentMatrix H X = momentMatrix H X`. -/
theorem two_smul_halfMomentMatrix {n m E : Type*} [Fintype n] [Field E] [StarRing E]
    (h2 : (2 : E) ≠ 0) (H : Matrix n n E) (X : Matrix n m E) :
    (2 : E) • halfMomentMatrix H X = momentMatrix H X := by
  unfold halfMomentMatrix
  rw [smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- Compatibility with Module 1: for `H = signatureMatrix p q`, `momentMatrix` equals
`gramMatrix p q`. -/
@[scoped simp] theorem momentMatrix_signatureMatrix (p q m : ℕ)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    momentMatrix (signatureMatrix p q) X = gramMatrix p q X := rfl

/-- `momentMatrix H 0 = 0`. -/
@[scoped simp] theorem momentMatrix_zero {n m E : Type*} [Fintype n] [CommRing E] [StarRing E]
    (H : Matrix n n E) : momentMatrix H (0 : Matrix n m E) = 0 := by
  rw [momentMatrix_def, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero]

/-- Whenever `H` is Hermitian, `momentMatrix H X` is Hermitian. -/
theorem isHermitian_momentMatrix {n m E : Type*} [Fintype n] [CommRing E] [StarRing E]
    {H : Matrix n n E} (hH : H.IsHermitian) (X : Matrix n m E) :
    (momentMatrix H X).IsHermitian := by
  rw [Matrix.IsHermitian, momentMatrix_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

/-- Right congruence covariance `momentMatrix H (X * A) = Aᴴ * momentMatrix H X * A`. -/
theorem momentMatrix_mul_right {n m r E : Type*} [Fintype n] [Fintype m] [CommRing E] [StarRing E]
    (H : Matrix n n E) (X : Matrix n m E) (A : Matrix m r E) :
    momentMatrix H (X * A) = Aᴴ * momentMatrix H X * A := by
  rw [momentMatrix_def, momentMatrix_def, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Right congruence covariance for `halfMomentMatrix`. -/
theorem halfMomentMatrix_mul_right {n m r E : Type*} [Fintype n] [Fintype m] [Field E] [StarRing E]
    (H : Matrix n n E) (X : Matrix n m E) (A : Matrix m r E) :
    halfMomentMatrix H (X * A) = Aᴴ * halfMomentMatrix H X * A := by
  unfold halfMomentMatrix
  rw [momentMatrix_mul_right, Matrix.mul_smul, Matrix.smul_mul]

/-- Column-isometry unitary group `U_col(H) = {g ∈ GL_n(E) | gᴴ H g = H}` over any commutative
`StarRing` `E`. -/
def hermitianUnitaryGroup {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E] [StarRing E]
    (H : Matrix n n E) : Subgroup (GL n E) :=
  ⟨⟨⟨{g | g.valᴴ * H * g.val = H}, fun {a b} ha hb ↦ by
      simp only [Set.mem_ofPred_eq, Units.val_mul, conjTranspose_mul] at ha hb ⊢
      calc b.valᴴ * a.valᴴ * H * (a.val * b.val)
          = b.valᴴ * (a.valᴴ * H * a.val) * b.val := by simp only [Matrix.mul_assoc]
        _ = H := by rw [ha, hb]⟩,
    by simp only [Set.mem_ofPred_eq, Units.val_one, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]⟩,
   fun {g} hg ↦ by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have hg1 : g.val * (g⁻¹ : GL n E).val = 1 := Units.mul_inv g
    have hg1H : (g⁻¹ : GL n E).valᴴ * g.valᴴ = 1 := by
      rw [← conjTranspose_mul, hg1, conjTranspose_one]
    calc (g⁻¹ : GL n E).valᴴ * H * (g⁻¹ : GL n E).val
        = (g⁻¹ : GL n E).valᴴ * (g.valᴴ * H * g.val) * (g⁻¹ : GL n E).val := by nth_rw 1 [← hg]
      _ = ((g⁻¹ : GL n E).valᴴ * g.valᴴ) * H * (g.val * (g⁻¹ : GL n E).val) := by
            simp only [Matrix.mul_assoc]
      _ = H := by rw [hg1H, hg1, Matrix.one_mul, Matrix.mul_one]⟩

/-- Membership characterization for `hermitianUnitaryGroup H`. -/
@[scoped simp] theorem mem_hermitianUnitaryGroup_iff {n E : Type*} [Fintype n] [DecidableEq n]
    [CommRing E] [StarRing E] {H : Matrix n n E} {g : GL n E} :
    g ∈ hermitianUnitaryGroup H ↔ g.valᴴ * H * g.val = H := Iff.rfl

/-- Whenever `H * H = 1`, `hermitianUnitaryGroup H` coincides identically with
`UnitarySimilitude.U H`. -/
theorem hermitianUnitaryGroup_eq_U_of_mul_self_eq_one {n E : Type*} [Fintype n] [DecidableEq n]
    [CommRing E] [StarRing E] {H : Matrix n n E} (hH2 : H * H = 1) :
    hermitianUnitaryGroup H = UnitarySimilitude.U H := by
  ext g
  rw [mem_hermitianUnitaryGroup_iff, UnitarySimilitude.mem_U_iff]
  refine ⟨fun hg ↦ ?_, conjTranspose_mul_eq_of_mul_self_eq_one hH2 g⟩
  have hinv : (g⁻¹ : GL n E).val = H * g.valᴴ * H := by
    calc (g⁻¹ : GL n E).val = H * (H * (g⁻¹ : GL n E).val) := by
            rw [← Matrix.mul_assoc, hH2, Matrix.one_mul]
      _ = H * ((g.valᴴ * H * g.val) * (g⁻¹ : GL n E).val) := by rw [hg]
      _ = H * g.valᴴ * H := by simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  calc g.val * H * g.valᴴ = (g.val * (H * g.valᴴ * H)) * H := by
          simp only [Matrix.mul_assoc, hH2, Matrix.mul_one]
    _ = (g.val * (g⁻¹ : GL n E).val) * H := by rw [← hinv]
    _ = H := by rw [Units.mul_inv, Matrix.one_mul]

/-- For `signatureMatrix p q`, `hermitianUnitaryGroup` equals `UnitarySimilitude.U`. -/
@[scoped simp] theorem hermitianUnitaryGroup_signatureMatrix (p q : ℕ) :
    hermitianUnitaryGroup (signatureMatrix p q) = UnitarySimilitude.U (signatureMatrix p q) :=
  hermitianUnitaryGroup_eq_U_of_mul_self_eq_one (signatureMatrix_mul_self p q)

/-- Left `hermitianUnitaryGroup H`-invariance of `momentMatrix H`. -/
@[scoped simp] theorem momentMatrix_hermitianUnitary_mul {n m E : Type*}
    [Fintype n] [DecidableEq n] [CommRing E] [StarRing E]
    (H : Matrix n n E) (h : hermitianUnitaryGroup H) (X : Matrix n m E) :
    momentMatrix H (h.1.val * X) = momentMatrix H X := by
  rw [momentMatrix_def, momentMatrix_def, conjTranspose_mul]
  calc Xᴴ * h.1.valᴴ * H * (h.1.val * X)
      = Xᴴ * (h.1.valᴴ * H * h.1.val) * X := by simp only [Matrix.mul_assoc]
    _ = Xᴴ * H * X := by rw [h.2]

/-- Contragredient invariance of `momentMatrix H` under `UnitarySimilitude.U H` for general `H`. -/
theorem momentMatrix_unitarySimilitude_contragredient {n m E : Type*}
    [Fintype n] [DecidableEq n] [CommRing E] [StarRing E]
    (H : Matrix n n E) (h : UnitarySimilitude.U H) (X : Matrix n m E) :
    momentMatrix H ((h⁻¹).1.valᴴ * X) = momentMatrix H X := by
  have hmem : (h⁻¹).1.val * H * (h⁻¹).1.valᴴ = H := UnitarySimilitude.mem_U_iff.mp (h⁻¹).2
  rw [momentMatrix_def, momentMatrix_def, conjTranspose_mul, conjTranspose_conjTranspose]
  calc Xᴴ * (h⁻¹).1.val * H * ((h⁻¹).1.valᴴ * X)
      = Xᴴ * ((h⁻¹).1.val * H * (h⁻¹).1.valᴴ) * X := by simp only [Matrix.mul_assoc]
    _ = Xᴴ * H * X := by rw [hmem]

/-- Moment fiber `Ω_T(H) = {X ∈ M_{n × m}(E) | momentMatrix H X = T}` over `T ∈ M_m(E)`. -/
def momentFiber {n m E : Type*} [Fintype n] [CommRing E] [StarRing E]
    (H : Matrix n n E) (T : Matrix m m E) : Set (Matrix n m E) := {X | momentMatrix H X = T}

/-- Membership characterization for `momentFiber H T`. -/
@[scoped simp] theorem mem_momentFiber_iff {n m E : Type*} [Fintype n] [CommRing E] [StarRing E]
    {H : Matrix n n E} {T : Matrix m m E} {X : Matrix n m E} :
    X ∈ momentFiber H T ↔ momentMatrix H X = T := Iff.rfl

/-- Distinct moment fibers are pairwise disjoint, their union covers `M_{n × m}(E)`, non-Hermitian
targets have empty fibers when `H` is Hermitian, and `hermitianUnitaryGroup H` permutes each
fiber onto itself. -/
theorem momentFiber_partition_and_stability {n m E : Type*} [Fintype n] [DecidableEq n]
    [CommRing E] [StarRing E] (H : Matrix n n E) (T₁ T₂ : Matrix m m E)
    (h : hermitianUnitaryGroup H) :
    (T₁ ≠ T₂ → Disjoint (momentFiber H T₁) (momentFiber H T₂)) ∧
      (⋃ T : Matrix m m E, momentFiber H T) = Set.univ ∧
      (H.IsHermitian → ¬ T₁.IsHermitian → momentFiber H T₁ = ∅) ∧
      (fun X : Matrix n m E ↦ h.1.val * X) '' momentFiber H T₁ = momentFiber H T₁ := by
  refine ⟨fun hne ↦ Set.disjoint_left.mpr fun X h1 h2 ↦ hne (h1.symm.trans h2), ?_, ?_, ?_⟩
  · ext X
    simp only [Set.mem_iUnion, mem_momentFiber_iff, exists_eq', Set.mem_univ]
  · intro hH hnot
    ext X
    simp only [mem_momentFiber_iff, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact hnot (isHermitian_momentMatrix hH X)
  · ext Y
    simp only [Set.mem_image, mem_momentFiber_iff]
    refine ⟨?_, fun hY ↦ ⟨(h⁻¹).1.val * Y, ?_, ?_⟩⟩
    · rintro ⟨X, rfl, rfl⟩
      exact momentMatrix_hermitianUnitary_mul H h X
    · rw [momentMatrix_hermitianUnitary_mul H h⁻¹ Y, hY]
    · have hh : h.1.val * (h⁻¹).1.val = 1 := Units.mul_inv h.1
      rw [← Matrix.mul_assoc, hh, Matrix.one_mul]

/-- Right congruence maps `momentFiber H T` into `momentFiber H (Aᴴ * T * A)`. -/
theorem momentFiber_mapsTo_mul_right {n m r E : Type*} [Fintype n] [Fintype m]
    [CommRing E] [StarRing E] (H : Matrix n n E) (T : Matrix m m E) (A : Matrix m r E) :
    Set.MapsTo (fun X : Matrix n m E ↦ X * A) (momentFiber H T)
      (momentFiber H (Aᴴ * T * A)) := by
  intro X hX
  rw [mem_momentFiber_iff, momentMatrix_mul_right, mem_momentFiber_iff.mp hX]

/-- **Number-field relative-trace invariance, covariance, and half-moment normalization**: for a
star field extension `E/F` over a `NumberField F`, `Algebra.trace F E (tr(B * momentMatrix H X))`
is `U(H)`-invariant, transforms by `B ↦ A * B * Aᴴ` under `X ↦ X * A`, and equals
`2 * Algebra.trace F E (tr(B * halfMomentMatrix H X))`. -/
theorem numberField_trace_momentMatrix_laws {F E : Type*} [Field F] [NumberField F]
    [Field E] [StarRing E] [Algebra F E] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (H : Matrix n n E) (h : hermitianUnitaryGroup H) (A B : Matrix m m E) (X : Matrix n m E) :
    Algebra.trace F E (Matrix.trace (B * momentMatrix H (h.1.val * X))) =
        Algebra.trace F E (Matrix.trace (B * momentMatrix H X)) ∧
      Algebra.trace F E (Matrix.trace (B * momentMatrix H (X * A))) =
        Algebra.trace F E (Matrix.trace ((A * B * Aᴴ) * momentMatrix H X)) ∧
      Algebra.trace F E (Matrix.trace (B * momentMatrix H X)) =
        2 * Algebra.trace F E (Matrix.trace (B * halfMomentMatrix H X)) := by
  refine ⟨by rw [momentMatrix_hermitianUnitary_mul], ?_, ?_⟩
  · congr 1
    rw [momentMatrix_mul_right]
    calc Matrix.trace (B * (Aᴴ * momentMatrix H X * A))
        = Matrix.trace ((B * (Aᴴ * momentMatrix H X)) * A) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (A * (B * (Aᴴ * momentMatrix H X))) := Matrix.trace_mul_comm _ A
      _ = Matrix.trace ((A * B * Aᴴ) * momentMatrix H X) := by simp only [Matrix.mul_assoc]
  · have h2F : (2 : F) ≠ 0 := two_ne_zero
    have h2E : (2 : E) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using (algebraMap F E).injective.ne h2F
    rw [← two_smul_halfMomentMatrix h2E H X, Matrix.mul_smul, trace_smul]
    have hsmul : (2 : E) • Matrix.trace (B * halfMomentMatrix H X) =
        (2 : F) • Matrix.trace (B * halfMomentMatrix H X) := by
      rw [← map_ofNat (algebraMap F E) 2, algebraMap_smul]
    rw [hsmul, LinearMap.map_smul, smul_eq_mul]

/-! ### 2. Unitary Theta Kernel and Exact Hermitian Fourier Orbit Expansion -/

/-- Finite set of moment matrices realized by a finite lattice/adelic support `Λ ⊂ M_{n × m}(E)`. -/
def momentSupport {n m E : Type*} [Fintype n] [Fintype m] [CommRing E] [StarRing E] [DecidableEq E]
    (H : Matrix n n E) (Λ : Finset (Matrix n m E)) : Finset (Matrix m m E) :=
  Λ.image (momentMatrix H)

/-- Intersection `Λ ∩ Ω_T(H)` of a finite support `Λ` with the `T`-th moment fiber. -/
def latticeMomentFiber {n m E : Type*} [Fintype n] [Fintype m] [CommRing E] [StarRing E]
    [DecidableEq E] (H : Matrix n n E) (Λ : Finset (Matrix n m E)) (T : Matrix m m E) :
    Finset (Matrix n m E) :=
  Λ.filter fun X ↦ momentMatrix H X = T

/-- Membership in `latticeMomentFiber H Λ T`. -/
@[scoped simp] theorem mem_latticeMomentFiber_iff {n m E : Type*} [Fintype n] [Fintype m]
    [CommRing E] [StarRing E] [DecidableEq E] {H : Matrix n n E} {Λ : Finset (Matrix n m E)}
    {T : Matrix m m E} {X : Matrix n m E} :
    X ∈ latticeMomentFiber H Λ T ↔ X ∈ Λ ∧ momentMatrix H X = T := Finset.mem_filter

/-- Unitary theta kernel `Θ(Λ; Φ) = ∑_{X ∈ Λ} Φ(X)`. -/
def thetaKernel {n m E : Type*} (Λ : Finset (Matrix n m E)) (Φ : Matrix n m E → ℂ) : ℂ :=
  ∑ X ∈ Λ, Φ X

/-- `T`-th orbital Fourier term `Θ_T(Λ; Φ) = ∑_{X ∈ Λ ∩ Ω_T(H)} Φ(X)`. -/
def thetaOrbitalCoeff {n m E : Type*} [Fintype n] [Fintype m] [CommRing E] [StarRing E]
    [DecidableEq E] (H : Matrix n n E) (Λ : Finset (Matrix n m E)) (Φ : Matrix n m E → ℂ)
    (T : Matrix m m E) : ℂ :=
  ∑ X ∈ latticeMomentFiber H Λ T, Φ X

/-- General star-ring Weil unipotent translation `(ω(n(B)) Φ)(X) = ψ(tr(B M_H(X))) Φ(X)` attached
to an additive character `ψ : AddChar E ℂ`. -/
def generalWeilTranslate {n m E : Type*} [Fintype n] [Fintype m] [CommRing E] [StarRing E]
    (H : Matrix n n E) (ψ : AddChar E ℂ) (B : Matrix m m E) (Φ : Matrix n m E → ℂ)
    (X : Matrix n m E) : ℂ :=
  ψ (Matrix.trace (B * momentMatrix H X)) * Φ X

/-- Additive cocycle law for `generalWeilTranslate`. -/
theorem generalWeilTranslate_cocycle {n m E : Type*} [Fintype n] [Fintype m] [CommRing E]
    [StarRing E] (H : Matrix n n E) (ψ : AddChar E ℂ) (B₁ B₂ : Matrix m m E)
    (Φ : Matrix n m E → ℂ) :
    generalWeilTranslate H ψ 0 Φ = Φ ∧
      generalWeilTranslate H ψ (B₁ + B₂) Φ =
        generalWeilTranslate H ψ B₁ (generalWeilTranslate H ψ B₂ Φ) := by
  refine ⟨?_, ?_⟩
  · ext X
    unfold generalWeilTranslate
    rw [Matrix.zero_mul, trace_zero, AddChar.map_zero_eq_one, one_mul]
  · ext X
    unfold generalWeilTranslate
    rw [Matrix.add_mul, trace_add, AddChar.map_add_eq_mul, mul_assoc]

/-- **Exact Hermitian Fourier orbit expansion**:
`Θ(Λ; ω(n(B)) Φ) = ∑_{T ∈ momentSupport H Λ} ψ(tr(B T)) Θ_T(Λ; Φ)`. -/
theorem thetaKernel_unipotent_fourier_expansion {n m E : Type*} [Fintype n] [Fintype m]
    [CommRing E] [StarRing E] [DecidableEq E]
    (H : Matrix n n E) (Λ : Finset (Matrix n m E)) (ψ : AddChar E ℂ)
    (B : Matrix m m E) (Φ : Matrix n m E → ℂ) :
    thetaKernel Λ (generalWeilTranslate H ψ B Φ) =
      ∑ T ∈ momentSupport H Λ, ψ (Matrix.trace (B * T)) * thetaOrbitalCoeff H Λ Φ T := by
  unfold thetaKernel momentSupport thetaOrbitalCoeff latticeMomentFiber generalWeilTranslate
  rw [← Finset.sum_fiberwise_of_maps_to (fun X hX ↦ Finset.mem_image_of_mem (momentMatrix H) hX)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  rw [(Finset.mem_filter.mp hX).2]

/-- Archimedean specialization of `thetaKernel_unipotent_fourier_expansion` to `weilTranslate`. -/
theorem thetaKernel_archimedean_fourier_expansion (p q m : ℕ) [DecidableEq ℂ]
    (Λ : Finset (Matrix (Fin p ⊕ Fin q) (Fin m) ℂ)) (B : Matrix (Fin m) (Fin m) ℂ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) :
    thetaKernel Λ (weilTranslate p q B Φ) =
      ∑ T ∈ momentSupport (signatureMatrix p q) Λ,
        Complex.exp (Complex.I * (Real.pi : ℂ) * Matrix.trace (B * T)) *
          thetaOrbitalCoeff (signatureMatrix p q) Λ Φ T := by
  let ψ_inf : AddChar ℂ ℂ :=
    { toFun := fun z ↦ Complex.exp (Complex.I * (Real.pi : ℂ) * z)
      map_zero_eq_one' := by rw [mul_zero, Complex.exp_zero]
      map_add_eq_mul' := fun z w ↦ by rw [mul_add, Complex.exp_add] }
  exact thetaKernel_unipotent_fourier_expansion (signatureMatrix p q) Λ ψ_inf B Φ

/-- Specialization at `B = 0`: `thetaKernel Λ Φ = ∑_{T ∈ momentSupport H Λ} thetaOrbitalCoeff T`. -/
theorem thetaKernel_eq_sum_orbitalCoeff {n m E : Type*} [Fintype n] [Fintype m]
    [CommRing E] [StarRing E] [DecidableEq E]
    (H : Matrix n n E) (Λ : Finset (Matrix n m E)) (Φ : Matrix n m E → ℂ) :
    thetaKernel Λ Φ = ∑ T ∈ momentSupport H Λ, thetaOrbitalCoeff H Λ Φ T := by
  have h := thetaKernel_unipotent_fourier_expansion H Λ (1 : AddChar E ℂ) 0 Φ
  have h1 : generalWeilTranslate H (1 : AddChar E ℂ) 0 Φ = Φ :=
    (generalWeilTranslate_cocycle H (1 : AddChar E ℂ) 0 0 Φ).1
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Matrix.zero_mul, trace_zero, AddChar.map_zero_eq_one, one_mul]

/-- **Automorphic left `U(H)(F)`-invariance**: if `γ ∈ hermitianUnitaryGroup H` preserves `Λ`,
every orbital coefficient `Θ_T` and the full kernel `Θ` are invariant under `X ↦ γ X`. -/
theorem thetaKernel_automorphic_invariant {n m E : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [CommRing E] [StarRing E] [DecidableEq E]
    (H : Matrix n n E) (Λ : Finset (Matrix n m E)) (γ : hermitianUnitaryGroup H)
    (hΛ : ∀ X : Matrix n m E, γ.1.val * X ∈ Λ ↔ X ∈ Λ)
    (Φ : Matrix n m E → ℂ) (T : Matrix m m E) :
    thetaOrbitalCoeff H Λ (fun X ↦ Φ (γ.1.val * X)) T = thetaOrbitalCoeff H Λ Φ T ∧
      thetaKernel Λ (fun X ↦ Φ (γ.1.val * X)) = thetaKernel Λ Φ := by
  have hinj : Function.Injective (fun X : Matrix n m E ↦ γ.1.val * X) := fun X₁ X₂ heq ↦ by
    dsimp only at heq
    have hinv : (γ⁻¹).1.val * γ.1.val = 1 := Units.inv_mul γ.1
    calc X₁ = ((γ⁻¹).1.val * γ.1.val) * X₁ := by rw [hinv, Matrix.one_mul]
      _ = (γ⁻¹).1.val * (γ.1.val * X₂) := by rw [Matrix.mul_assoc, heq]
      _ = X₂ := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hmul_inv : ∀ Y : Matrix n m E, γ.1.val * ((γ⁻¹).1.val * Y) = Y := fun Y ↦ by
    have h1 : γ.1.val * (γ⁻¹).1.val = 1 := Units.mul_inv γ.1
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · unfold thetaOrbitalCoeff
    refine Finset.sum_bij (fun X _ ↦ γ.1.val * X) ?_ (fun _ _ _ _ h ↦ hinj h) ?_ (fun _ _ ↦ rfl)
    · intro X hX
      rw [mem_latticeMomentFiber_iff] at hX ⊢
      exact ⟨(hΛ X).mpr hX.1, (momentMatrix_hermitianUnitary_mul H γ X).trans hX.2⟩
    · intro Y hY
      rw [mem_latticeMomentFiber_iff] at hY
      refine ⟨(γ⁻¹).1.val * Y, ?_, hmul_inv Y⟩
      rw [mem_latticeMomentFiber_iff]
      refine ⟨?_, (momentMatrix_hermitianUnitary_mul H γ⁻¹ Y).trans hY.2⟩
      rw [← hΛ ((γ⁻¹).1.val * Y), hmul_inv Y]
      exact hY.1
  · unfold thetaKernel
    refine Finset.sum_bij (fun X _ ↦ γ.1.val * X) (fun X hX ↦ (hΛ X).mpr hX)
      (fun _ _ _ _ h ↦ hinj h) ?_ (fun _ _ ↦ rfl)
    intro Y hY
    refine ⟨(γ⁻¹).1.val * Y, ?_, hmul_inv Y⟩
    rw [← hΛ ((γ⁻¹).1.val * Y), hmul_inv Y]
    exact hY

/-- **Levi congruence transformation of orbital Fourier coefficients**: under `weilLevi p q χ A`,
`Θ_T(Λ; ω(m(A)) Φ) = χ(A) ‖det A‖^{p+q} Θ_{Aᴴ T A}(Λ · A; Φ)`. -/
theorem thetaOrbitalCoeff_levi_congruence (p q m : ℕ) [DecidableEq ℂ]
    (Λ : Finset (Matrix (Fin p ⊕ Fin q) (Fin m) ℂ))
    (χ : GL (Fin m) ℂ →* ℂˣ) (A : GL (Fin m) ℂ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) (T : Matrix (Fin m) (Fin m) ℂ) :
    thetaOrbitalCoeff (signatureMatrix p q) Λ (weilLevi p q χ A Φ) T =
      (χ A : ℂ) * (‖A.val.det‖ : ℂ) ^ (p + q) *
        thetaOrbitalCoeff (signatureMatrix p q) (Λ.image fun X ↦ X * A.val) Φ
          (A.valᴴ * T * A.val) := by
  have hinj : Function.Injective (fun X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ ↦ X * A.val) := by
    intro X₁ X₂ heq
    dsimp only at heq
    calc X₁ = X₁ * (A.val * (A⁻¹ : GL (Fin m) ℂ).val) := by rw [Units.mul_inv, Matrix.mul_one]
      _ = (X₂ * A.val) * (A⁻¹ : GL (Fin m) ℂ).val := by rw [← Matrix.mul_assoc, heq]
      _ = X₂ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hAA : A.val * (A⁻¹ : GL (Fin m) ℂ).val = 1 := Units.mul_inv A
  have hAAH : (A⁻¹ : GL (Fin m) ℂ).valᴴ * A.valᴴ = 1 := by
    rw [← conjTranspose_mul, hAA, conjTranspose_one]
  unfold thetaOrbitalCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun X _ ↦ X * A.val) ?_ (fun _ _ _ _ h ↦ hinj h) ?_ (fun _ _ ↦ rfl)
  · intro X hX
    rw [mem_latticeMomentFiber_iff] at hX ⊢
    exact ⟨Finset.mem_image_of_mem _ hX.1, by rw [momentMatrix_mul_right, hX.2]⟩
  · intro Y hY
    rw [mem_latticeMomentFiber_iff, Finset.mem_image] at hY
    rcases hY with ⟨⟨X, hXΛ, rfl⟩, hXmom⟩
    refine ⟨X, ?_, rfl⟩
    rw [mem_latticeMomentFiber_iff]
    refine ⟨hXΛ, ?_⟩
    rw [momentMatrix_mul_right] at hXmom
    calc momentMatrix (signatureMatrix p q) X
        = ((A⁻¹ : GL (Fin m) ℂ).valᴴ * A.valᴴ) * momentMatrix (signatureMatrix p q) X *
            (A.val * (A⁻¹ : GL (Fin m) ℂ).val) := by rw [hAAH, hAA, Matrix.one_mul, Matrix.mul_one]
      _ = (A⁻¹ : GL (Fin m) ℂ).valᴴ * (A.valᴴ * momentMatrix (signatureMatrix p q) X * A.val) *
            (A⁻¹ : GL (Fin m) ℂ).val := by simp only [Matrix.mul_assoc]
      _ = (A⁻¹ : GL (Fin m) ℂ).valᴴ * (A.valᴴ * T * A.val) * (A⁻¹ : GL (Fin m) ℂ).val := by
            rw [hXmom]
      _ = ((A⁻¹ : GL (Fin m) ℂ).valᴴ * A.valᴴ) * T * (A.val * (A⁻¹ : GL (Fin m) ℂ).val) := by
            simp only [Matrix.mul_assoc]
      _ = T := by rw [hAAH, hAA, Matrix.one_mul, Matrix.mul_one]

private lemma sum_addChar_eq_zero_of_exists_ne_one {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) {g₀ : G} (hg₀ : χ g₀ ≠ 1) : (∑ g : G, χ g) = 0 := by
  have hshift : χ g₀ * (∑ g : G, χ g) = ∑ g : G, χ g := by
    rw [Finset.mul_sum]
    have hbij : (∑ g : G, χ g₀ * χ g) = ∑ g : G, χ (g₀ + g) :=
      Finset.sum_congr rfl fun g _ ↦ (AddChar.map_add_eq_mul χ g₀ g).symm
    rw [hbij]
    exact Equiv.sum_comp (Equiv.addLeft g₀) χ
  have hsub : (χ g₀ - 1) * (∑ g : G, χ g) = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg₀)

/-- **Character-orthogonality extraction of `thetaOrbitalCoeff`**: averaging unipotent translates
`β : G →+ Matrix m m E` over a finite abelian group `G` that separates distinct moments in
`momentSupport H Λ` recovers the exact `T₀`-th orbital Fourier coefficient. -/
theorem fourier_inversion_thetaOrbitalCoeff {G n m E : Type*} [AddCommGroup G] [Fintype G]
    [Fintype n] [Fintype m] [CommRing E] [StarRing E] [DecidableEq E]
    (H : Matrix n n E) (Λ : Finset (Matrix n m E)) (ψ : AddChar E ℂ)
    (β : G →+ Matrix m m E) (Φ : Matrix n m E → ℂ) (T₀ : Matrix m m E)
    (hsep : ∀ T ∈ momentSupport H Λ, T ≠ T₀ → ∃ g : G, ψ (Matrix.trace (β g * (T - T₀))) ≠ 1) :
    (Fintype.card G : ℂ)⁻¹ *
        (∑ g : G, ψ (-Matrix.trace (β g * T₀)) *
          thetaKernel Λ (generalWeilTranslate H ψ (β g) Φ)) =
      thetaOrbitalCoeff H Λ Φ T₀ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [thetaKernel_unipotent_fourier_expansion]
  have horth : ∀ T ∈ momentSupport H Λ, T ≠ T₀ →
      (∑ g : G, ψ (Matrix.trace (β g * (T - T₀)))) * thetaOrbitalCoeff H Λ Φ T = 0 := by
    intro T hTm hne
    obtain ⟨g₀, hg₀⟩ := hsep T hTm hne
    let χT : AddChar G ℂ :=
      { toFun := fun g ↦ ψ (Matrix.trace (β g * (T - T₀)))
        map_zero_eq_one' := by rw [map_zero, Matrix.zero_mul, trace_zero, AddChar.map_zero_eq_one]
        map_add_eq_mul' := fun g₁ g₂ ↦ by
          rw [map_add, Matrix.add_mul, trace_add, AddChar.map_add_eq_mul] }
    have hzero : (∑ g : G, χT g) = 0 := sum_addChar_eq_zero_of_exists_ne_one χT hg₀
    change (∑ g : G, χT g) * thetaOrbitalCoeff H Λ Φ T = 0
    rw [hzero, zero_mul]
  have hswap : (∑ g : G, ψ (-Matrix.trace (β g * T₀)) *
      ∑ T ∈ momentSupport H Λ, ψ (Matrix.trace (β g * T)) * thetaOrbitalCoeff H Λ Φ T) =
      ∑ T ∈ momentSupport H Λ,
        (∑ g : G, ψ (Matrix.trace (β g * (T - T₀)))) * thetaOrbitalCoeff H Λ Φ T := by
    trans ∑ g : G, ∑ T ∈ momentSupport H Λ,
        (ψ (-Matrix.trace (β g * T₀)) * ψ (Matrix.trace (β g * T))) * thetaOrbitalCoeff H Λ Φ T
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← AddChar.map_add_eq_mul, Matrix.mul_sub, trace_sub]
      congr 1
      abel
  rw [hswap]
  by_cases hT₀ : T₀ ∈ momentSupport H Λ
  · rw [Finset.sum_eq_single T₀ (fun T hTm hne ↦ horth T hTm hne) (fun h ↦ absurd hT₀ h)]
    simp only [sub_self, Matrix.mul_zero, trace_zero, AddChar.map_zero_eq_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · have hsum0 : (∑ T ∈ momentSupport H Λ,
        (∑ g : G, ψ (Matrix.trace (β g * (T - T₀)))) * thetaOrbitalCoeff H Λ Φ T) = 0 :=
      Finset.sum_eq_zero fun T hTm ↦ horth T hTm fun heq ↦ hT₀ (heq ▸ hTm)
    have hcoeff0 : thetaOrbitalCoeff H Λ Φ T₀ = 0 := by
      unfold momentSupport at hT₀
      unfold thetaOrbitalCoeff
      refine Finset.sum_eq_zero fun X hX ↦ ?_
      rw [mem_latticeMomentFiber_iff] at hX
      exact absurd (Finset.mem_image.mpr ⟨X, hX.1, hX.2⟩) hT₀
    rw [hsum0, mul_zero, hcoeff0]

/-! ### 3. Rank Stratification, Signature Obstructions, and Anisotropic vs. Isotropic Boundary -/

/-- Rank-`r` stratum `Θ^{(r)}(Λ; Φ)` over `momentSupport H Λ` with `rk(T) = r`. -/
noncomputable def thetaRankStratum {n m E : Type*} [Fintype n] [Fintype m]
    [Field E] [StarRing E] [DecidableEq E] (H : Matrix n n E) (Λ : Finset (Matrix n m E))
    (Φ : Matrix n m E → ℂ) (r : ℕ) : ℂ :=
  ∑ T ∈ (momentSupport H Λ).filter (fun T ↦ T.rank = r), thetaOrbitalCoeff H Λ Φ T

/-- Constant term (`T = 0`) of the unitary theta kernel. -/
def thetaConstantTerm {n m E : Type*} [Fintype n] [Fintype m] [CommRing E] [StarRing E]
    [DecidableEq E] (H : Matrix n n E) (Λ : Finset (Matrix n m E)) (Φ : Matrix n m E → ℂ) : ℂ :=
  thetaOrbitalCoeff H Λ Φ 0

/-- Intermediate degenerate boundary sum (`0 < rk(T) < m`). -/
noncomputable def thetaIntermediateRank {n : Type*} {m : ℕ} {E : Type*} [Fintype n]
    [Field E] [StarRing E] [DecidableEq E] (H : Matrix n n E)
    (Λ : Finset (Matrix n (Fin m) E)) (Φ : Matrix n (Fin m) E → ℂ) : ℂ :=
  ∑ T ∈ (momentSupport H Λ).filter (fun T ↦ 0 < T.rank ∧ T.rank < m),
    thetaOrbitalCoeff H Λ Φ T

/-- Non-degenerate interior full-rank sum (`rk(T) = m`, equivalently `det T ≠ 0`). -/
noncomputable def thetaFullRank {n : Type*} {m : ℕ} {E : Type*} [Fintype n]
    [Field E] [StarRing E] [DecidableEq E] (H : Matrix n n E)
    (Λ : Finset (Matrix n (Fin m) E)) (Φ : Matrix n (Fin m) E → ℂ) : ℂ :=
  ∑ T ∈ (momentSupport H Λ).filter (fun T ↦ T.rank = m), thetaOrbitalCoeff H Λ Φ T

private lemma matrix_rank_eq_zero_iff {m n E : Type*} [Fintype n]
    [Field E] (A : Matrix m n E) : A.rank = 0 ↔ A = 0 := by classical
  constructor
  · intro h0
    have hr : Module.finrank E (LinearMap.range (Matrix.toLin' A)) = A.rank := rfl
    rw [h0] at hr
    have hbot : LinearMap.range (Matrix.toLin' A) = ⊥ := Submodule.finrank_eq_zero.mp hr
    ext i j
    have hv : (Matrix.toLin' A (Pi.single j 1) : m → E) = 0 := by
      have hmem : Matrix.toLin' A (Pi.single j 1) ∈ (⊥ : Submodule E (m → E)) :=
        hbot ▸ LinearMap.mem_range_self _ _
      rwa [Submodule.mem_bot] at hmem
    simpa only [Matrix.toLin'_apply, mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, Matrix.zero_apply, Pi.zero_apply] using congrFun hv i
  · rintro rfl
    rw [Matrix.rank_zero]

private lemma matrix_rank_le_width {m : ℕ} {α E : Type*} [Field E]
    (A : Matrix α (Fin m) E) : A.rank ≤ m := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  have hr : Module.finrank E (LinearMap.range (Matrix.toLin' A)) = A.rank := rfl
  have hdim : Module.finrank E (Fin m → E) = m := Module.finrank_fin_fun E
  omega

/-- **Exact rank stratification of the unitary theta kernel**: `thetaKernel` decomposes across all
ranks `0 ≤ r ≤ m`, and for genus `m + 1 ≥ 1` splits cleanly into `thetaConstantTerm +
thetaIntermediateRank + thetaFullRank`. -/
theorem thetaKernel_rank_stratification {n : Type*} [Fintype n] {m : ℕ} {E : Type*}
    [Field E] [StarRing E] [DecidableEq E] (H : Matrix n n E)
    (Λ : Finset (Matrix n (Fin (m + 1)) E)) (Φ : Matrix n (Fin (m + 1)) E → ℂ) :
    thetaKernel Λ Φ = ∑ r ∈ Finset.range (m + 2), thetaRankStratum H Λ Φ r ∧
      thetaRankStratum H Λ Φ 0 = thetaConstantTerm H Λ Φ ∧
      thetaKernel Λ Φ =
        thetaConstantTerm H Λ Φ + thetaIntermediateRank H Λ Φ + thetaFullRank H Λ Φ := by
  have hpart : thetaKernel Λ Φ = ∑ r ∈ Finset.range (m + 2), thetaRankStratum H Λ Φ r := by
    rw [thetaKernel_eq_sum_orbitalCoeff H Λ Φ]
    unfold thetaRankStratum
    exact (Finset.sum_fiberwise_of_maps_to
      (fun T _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (matrix_rank_le_width T))) _).symm
  have hzero : thetaRankStratum H Λ Φ 0 = thetaConstantTerm H Λ Φ := by
    unfold thetaRankStratum thetaConstantTerm
    by_cases h0 : (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) ∈ momentSupport H Λ
    · rw [Finset.sum_eq_single 0]
      · intro T hTf hne
        exact absurd (matrix_rank_eq_zero_iff T |>.mp (Finset.mem_filter.mp hTf).2) hne
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨h0, Matrix.rank_zero⟩) hnot
    · have hemp : ((momentSupport H Λ).filter fun T ↦ T.rank = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T hTm hr0
        exact h0 (matrix_rank_eq_zero_iff T |>.mp hr0 ▸ hTm)
      have hcoeff0 : thetaOrbitalCoeff H Λ Φ 0 = 0 := by
        unfold momentSupport at h0
        unfold thetaOrbitalCoeff
        refine Finset.sum_eq_zero fun X hX ↦ ?_
        rw [mem_latticeMomentFiber_iff] at hX
        exact absurd (Finset.mem_image.mpr ⟨X, hX.1, hX.2⟩) h0
      rw [hemp, Finset.sum_empty, hcoeff0]
  refine ⟨hpart, hzero, ?_⟩
  rw [thetaKernel_eq_sum_orbitalCoeff H Λ Φ, ← hzero]
  unfold thetaRankStratum thetaIntermediateRank thetaFullRank
  set S₀ := (momentSupport H Λ).filter fun T ↦ T.rank = 0
  set S₁ := (momentSupport H Λ).filter fun T ↦ 0 < T.rank ∧ T.rank < m + 1
  set S₂ := (momentSupport H Λ).filter fun T ↦ T.rank = m + 1
  have hcover : S₀ ∪ S₁ ∪ S₂ = momentSupport H Λ := by
    ext T
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun hT ↦ ?_⟩
    have hle : T.rank ≤ m + 1 := matrix_rank_le_width T
    rcases Nat.eq_zero_or_pos T.rank with hr0 | hrpos
    · exact Or.inl (Or.inl ⟨hT, hr0⟩)
    · rcases lt_or_eq_of_le hle with hrlt | hreq
      · exact Or.inl (Or.inr ⟨hT, hrpos, hrlt⟩)
      · exact Or.inr ⟨hT, hreq⟩
  have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun T h0' h1' ↦ by
    have hr0 := (Finset.mem_filter.mp h0').2
    have hr1 := (Finset.mem_filter.mp h1').2
    omega
  have hdisj2 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_left.mpr fun T h01 h2' ↦ by
    have hr2 := (Finset.mem_filter.mp h2').2
    rcases Finset.mem_union.mp h01 with h0' | h1'
    · have hr0 := (Finset.mem_filter.mp h0').2
      omega
    · have hr1 := (Finset.mem_filter.mp h1').2
      omega
  rw [← hcover, Finset.sum_union hdisj2, Finset.sum_union hdisj01]

/-- For an `m × m` matrix `T` over a field `E`, `T.rank = m ↔ T.det ≠ 0`. -/
theorem matrix_rank_eq_iff_det_ne_zero {m : ℕ} {E : Type*} [Field E]
    (T : Matrix (Fin m) (Fin m) E) : T.rank = m ↔ T.det ≠ 0 := by
  constructor
  · intro hr
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' T)
    have hrange : Module.finrank E (LinearMap.range (Matrix.toLin' T)) = T.rank := rfl
    have hdom : Module.finrank E (Fin m → E) = m := Module.finrank_fin_fun E
    have hker0 : Module.finrank E (LinearMap.ker (Matrix.toLin' T)) = 0 := by omega
    have hbot : LinearMap.ker (Matrix.toLin' T) = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hinj : Function.Injective T.mulVec := fun v₁ v₂ hv ↦ sub_eq_zero.mp (by
      have hk : v₁ - v₂ ∈ LinearMap.ker (Matrix.toLin' T) := by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, mulVec_sub, hv, sub_self]
      rwa [hbot, Submodule.mem_bot] at hk)
    have hunit : IsUnit T.det :=
      (Matrix.isUnit_iff_isUnit_det T).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    exact hunit.ne_zero
  · intro hdet
    have hunit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr (IsUnit.mk0 T.det hdet)
    simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit T hunit

/-- Non-degenerate full-rank sum `thetaFullRank` equals the sum over `det T ≠ 0`. -/
theorem thetaFullRank_eq_sum_det_ne_zero {n : Type*} [Fintype n] {m : ℕ} {E : Type*}
    [Field E] [StarRing E] [DecidableEq E] (H : Matrix n n E)
    (Λ : Finset (Matrix n (Fin m) E)) (Φ : Matrix n (Fin m) E → ℂ) :
    thetaFullRank H Λ Φ =
      ∑ T ∈ (momentSupport H Λ).filter (fun T ↦ T.det ≠ 0), thetaOrbitalCoeff H Λ Φ T := by
  unfold thetaFullRank
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext T
  simp only [Finset.mem_filter, matrix_rank_eq_iff_det_ne_zero]

/-- **Rank obstruction**: if `n < T.rank` for an `n`-dimensional Hermitian space `(E^n, H)`, then
`momentFiber H T = ∅` and `thetaOrbitalCoeff H Λ Φ T = 0`. -/
theorem momentFiber_eq_empty_of_rank_gt {n m : ℕ} {E : Type*} [Field E] [StarRing E]
    [DecidableEq E] (H : Matrix (Fin n) (Fin n) E) (Λ : Finset (Matrix (Fin n) (Fin m) E))
    (Φ : Matrix (Fin n) (Fin m) E → ℂ) {T : Matrix (Fin m) (Fin m) E} (hrk : n < T.rank) :
    momentFiber H T = ∅ ∧ thetaOrbitalCoeff H Λ Φ T = 0 := by
  have hno : ∀ X : Matrix (Fin n) (Fin m) E, momentMatrix H X ≠ T := by
    intro X hX
    have hle1 : (Xᴴ * (H * X)).rank ≤ (H * X).rank := Matrix.rank_mul_le_right Xᴴ (H * X)
    have hle2 : (H * X).rank ≤ H.rank := Matrix.rank_mul_le_left H X
    have hle3 : H.rank ≤ n := matrix_rank_le_width H
    rw [momentMatrix_def, Matrix.mul_assoc] at hX
    rw [hX] at hle1
    omega
  refine ⟨?_, ?_⟩
  · ext X
    simp only [mem_momentFiber_iff, Set.mem_empty_iff_false, iff_false]
    exact hno X
  · unfold thetaOrbitalCoeff
    refine Finset.sum_eq_zero fun X hX ↦ ?_
    exact absurd (mem_latticeMomentFiber_iff.mp hX).2 (hno X)

private lemma exists_ne_zero_mulVec_eq_zero {r m : ℕ} {E : Type*} [Field E] (hr : r < m)
    (A : Matrix (Fin r) (Fin m) E) : ∃ v : Fin m → E, v ≠ 0 ∧ A *ᵥ v = 0 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  have hle : Module.finrank E (LinearMap.range (Matrix.toLin' A)) ≤ r := by
    simpa only [Module.finrank_fin_fun] using
      Submodule.finrank_le (LinearMap.range (Matrix.toLin' A))
  have hdom : Module.finrank E (Fin m → E) = m := Module.finrank_fin_fun E
  have hker_pos : Module.finrank E (LinearMap.ker (Matrix.toLin' A)) ≠ 0 := by omega
  by_contra! hall
  refine hker_pos (Submodule.finrank_eq_zero.mpr ?_)
  ext v
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_bot]
  exact ⟨fun hv ↦ by_contra fun hv0 ↦ hall v hv0 hv, fun hv ↦ by rw [hv, mulVec_zero]⟩

private lemma dotProduct_conjTranspose_mul_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (v : β → ℂ) :
    (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re = ∑ i : α, Complex.normSq ((A *ᵥ v) i) := by
  have hvec : star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  rw [hvec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- **Archimedean positive-signature obstruction**: if `p < m` and `T` is positive-definite, then
`momentFiber (signatureMatrix p q) T = ∅`. -/
theorem momentFiber_eq_empty_of_posDef_gt_pos {p q m : ℕ} (hpm : p < m)
    {T : Matrix (Fin m) (Fin m) ℂ} (hT : T.PosDef) :
    momentFiber (signatureMatrix p q) T = ∅ := by
  ext X
  simp only [mem_momentFiber_iff, momentMatrix_signatureMatrix, Set.mem_empty_iff_false, iff_false]
  intro hX
  obtain ⟨v, hv_ne, hv_pos⟩ := exists_ne_zero_mulVec_eq_zero hpm (posBlock X)
  have hpos_T : 0 < (star v ⬝ᵥ (T *ᵥ v)).re := by
    have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp hT).2 hv_ne
    exact (Complex.lt_def.mp hlt).1
  rw [← hX, gramMatrix_eq_posBlock_sub_negBlock, sub_mulVec, dotProduct_sub, Complex.sub_re,
    dotProduct_conjTranspose_mul_mulVec, dotProduct_conjTranspose_mul_mulVec, hv_pos] at hpos_T
  simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_sub] at hpos_T
  have hnn : 0 ≤ ∑ b : Fin q, Complex.normSq ((negBlock X *ᵥ v) b) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith

/-- **Archimedean negative-signature obstruction**: if `q < m` and `-T` is positive-definite, then
`momentFiber (signatureMatrix p q) T = ∅`. -/
theorem momentFiber_eq_empty_of_negDef_gt_neg {p q m : ℕ} (hqm : q < m)
    {T : Matrix (Fin m) (Fin m) ℂ} (hT : (-T).PosDef) :
    momentFiber (signatureMatrix p q) T = ∅ := by
  ext X
  simp only [mem_momentFiber_iff, momentMatrix_signatureMatrix, Set.mem_empty_iff_false, iff_false]
  intro hX
  obtain ⟨v, hv_ne, hv_neg⟩ := exists_ne_zero_mulVec_eq_zero hqm (negBlock X)
  have hpos_T : 0 < (star v ⬝ᵥ ((-T) *ᵥ v)).re := by
    have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp hT).2 hv_ne
    exact (Complex.lt_def.mp hlt).1
  have hnegX : -T = (negBlock X)ᴴ * negBlock X - (posBlock X)ᴴ * posBlock X := by
    rw [← hX, gramMatrix_eq_posBlock_sub_negBlock, neg_sub]
  rw [hnegX, sub_mulVec, dotProduct_sub, Complex.sub_re, dotProduct_conjTranspose_mul_mulVec,
    dotProduct_conjTranspose_mul_mulVec, hv_neg] at hpos_T
  simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_sub] at hpos_T
  have hnn : 0 ≤ ∑ a : Fin p, Complex.normSq ((posBlock X *ᵥ v) a) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith

/-- Block-degenerate Klingen moment matrix `diag(Tr, 0) ∈ M_{r ⊕ s}(E)` embedding a genus-`r`
moment `Tr` into genus `r + s`. -/
def klingenMomentBlock {r s E : Type*} [Zero E] (Tr : Matrix r r E) : Matrix (r ⊕ s) (r ⊕ s) E :=
  Matrix.fromBlocks Tr 0 0 0

/-- Left `r`-column subtuple of an `n × (r ⊕ s)` tuple `X`. -/
def leftSubtuple {n r s E : Type*} (X : Matrix n (r ⊕ s) E) : Matrix n r E :=
  Matrix.of fun i a ↦ X i (Sum.inl a)

/-- Right `s`-column subtuple of an `n × (r ⊕ s)` tuple `X`. -/
def rightSubtuple {n r s E : Type*} (X : Matrix n (r ⊕ s) E) : Matrix n s E :=
  Matrix.of fun i b ↦ X i (Sum.inr b)

/-- Block decomposition of `momentMatrix H X` into `leftSubtuple X` and `rightSubtuple X`. -/
theorem momentMatrix_eq_fromBlocks {n r s E : Type*} [Fintype n] [CommRing E] [StarRing E]
    (H : Matrix n n E) (X : Matrix n (r ⊕ s) E) :
    momentMatrix H X = Matrix.fromBlocks (momentMatrix H (leftSubtuple X))
      ((leftSubtuple X)ᴴ * H * rightSubtuple X) ((rightSubtuple X)ᴴ * H * leftSubtuple X)
      (momentMatrix H (rightSubtuple X)) := by
  ext i j
  cases i with
  | inl a₁ =>
    cases j with
    | inl a₂ => rfl
    | inr b₂ => rfl
  | inr b₁ =>
    cases j with
    | inl a₂ => rfl
    | inr b₂ => rfl

/-- Over a field `E`, `klingenMomentBlock Tr` has the exact same matrix rank as `Tr`. -/
theorem rank_klingenMomentBlock {r s : ℕ} {E : Type*} [Field E]
    (Tr : Matrix (Fin r) (Fin r) E) :
    (klingenMomentBlock (s := Fin s) Tr).rank = Tr.rank := by
  let P : Matrix (Fin r ⊕ Fin s) (Fin r) E :=
    Matrix.of fun i a ↦ Sum.casesOn i (fun a' ↦ (1 : Matrix (Fin r) (Fin r) E) a' a) (fun _ ↦ 0)
  let Q : Matrix (Fin r) (Fin r ⊕ Fin s) E :=
    Matrix.of fun a i ↦ Sum.casesOn i (fun a' ↦ (1 : Matrix (Fin r) (Fin r) E) a a') (fun _ ↦ 0)
  have h1 : klingenMomentBlock (s := Fin s) Tr = P * Tr * Q := by
    ext i j
    cases i with
    | inl a₁ =>
      cases j with
      | inl a₂ =>
        simp only [klingenMomentBlock, fromBlocks_apply₁₁, P, Q, Matrix.mul_apply, Matrix.of_apply,
          Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      | inr b₂ =>
        simp only [klingenMomentBlock, fromBlocks_apply₁₂, Matrix.zero_apply, P, Q,
          Matrix.mul_apply, Matrix.of_apply, mul_zero, Finset.sum_const_zero]
    | inr b₁ =>
      cases j with
      | inl a₂ =>
        simp only [klingenMomentBlock, fromBlocks_apply₂₁, Matrix.zero_apply, P, Q,
          Matrix.mul_apply, Matrix.of_apply, zero_mul, Finset.sum_const_zero]
      | inr b₂ =>
        simp only [klingenMomentBlock, fromBlocks_apply₂₂, Matrix.zero_apply, P, Q,
          Matrix.mul_apply, Matrix.of_apply, mul_zero, Finset.sum_const_zero]
  have h2 : Tr = Q * klingenMomentBlock (s := Fin s) Tr * P := by
    ext a₁ a₂
    simp only [P, Q, klingenMomentBlock, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, Finset.sum_ite_eq']
  have hle1 : (klingenMomentBlock (s := Fin s) Tr).rank ≤ Tr.rank := by
    rw [h1]
    exact (Matrix.rank_mul_le_left (P * Tr) Q).trans (Matrix.rank_mul_le_right P Tr)
  have hle2 : Tr.rank ≤ (klingenMomentBlock (s := Fin s) Tr).rank := by
    nth_rw 1 [h2]
    exact (Matrix.rank_mul_le_left _ P).trans (Matrix.rank_mul_le_right Q _)
  omega

/-- Predicate asserting that a Hermitian form matrix `H ∈ M_n(E)` is anisotropic
(`vᴴ H v = 0 → v = 0`). -/
def IsAnisotropicForm {n E : Type*} [Fintype n] [CommRing E] [StarRing E]
    (H : Matrix n n E) : Prop :=
  ∀ v : n → E, star v ⬝ᵥ (H *ᵥ v) = 0 → v = 0

/-- Every positive-definite complex matrix `H` defines an anisotropic Hermitian form. -/
theorem isAnisotropicForm_of_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) :
    IsAnisotropicForm H := by
  intro v hv0
  by_contra hv_ne
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hv_ne
  rw [hv0] at hpos
  exact lt_irrefl (0 : ℂ) hpos

/-- Concrete rank-`3` anisotropic form `2 • I_3` over `ℂ`. -/
theorem isAnisotropicForm_two_smul_one :
    IsAnisotropicForm ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine isAnisotropicForm_of_posDef ?_
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, star_ofNat, conjTranspose_one]
  · obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, one_mulVec, dotProduct]
    have hsum : (∑ i : Fin 3, (star x) i * x i) =
        ((∑ i : Fin 3, Complex.normSq (x i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    have h2eq : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [hsum, h2eq, ← Complex.ofReal_mul, Complex.lt_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    exact mul_pos two_pos (Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩)

/-- Definite signature `(p, 0)` gives an anisotropic `signatureMatrix p 0` for every `p`. -/
theorem isAnisotropicForm_signatureMatrix_left (p : ℕ) :
    IsAnisotropicForm (signatureMatrix p 0) := by
  intro v hv0
  ext i
  cases i with
  | inr b => exact Fin.elim0 b
  | inl a =>
    rw [Pi.zero_apply]
    have hre : (hermitianInner p 0 v v).re = 0 := by
      have hdef : hermitianInner p 0 v v = star v ⬝ᵥ (signatureMatrix p 0 *ᵥ v) := rfl
      rw [hdef, hv0, Complex.zero_re]
    rw [re_hermitianInner_self, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty,
      sub_zero] at hre
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hre
    exact Complex.normSq_eq_zero.mp (hall a (Finset.mem_univ a))

/-- Concrete rank-`2` definite signature matrix `signatureMatrix 2 0` is anisotropic. -/
theorem isAnisotropicForm_signatureMatrix_two :
    IsAnisotropicForm (signatureMatrix 2 0) :=
  isAnisotropicForm_signatureMatrix_left 2

private lemma diag_momentMatrix_eq_dotProduct {n m E : Type*} [Fintype n] [CommRing E]
    [StarRing E] (H : Matrix n n E) (X : Matrix n m E) (j : m) :
    momentMatrix H X j j = star (fun i ↦ X i j) ⬝ᵥ (H *ᵥ (fun i ↦ X i j)) := by
  rw [momentMatrix_def, Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_apply, Pi.star_apply, mulVec, dotProduct]
  rfl

/-- **Anisotropic null-fiber collapse**: if `IsAnisotropicForm H`, then `momentFiber H 0 = {0}`. -/
theorem momentFiber_zero_eq_singleton_of_isAnisotropic {n m E : Type*} [Fintype n] [CommRing E]
    [StarRing E] {H : Matrix n n E} (hH : IsAnisotropicForm H) :
    momentFiber H (0 : Matrix m m E) = {0} := by
  ext X
  simp only [mem_momentFiber_iff, Set.mem_singleton_iff]
  refine ⟨fun h0 ↦ ?_, fun hX ↦ by rw [hX, momentMatrix_zero]⟩
  ext i j
  have hdiag : momentMatrix H X j j = 0 := by rw [h0, Matrix.zero_apply]
  rw [diag_momentMatrix_eq_dotProduct] at hdiag
  exact congrFun (hH (fun k ↦ X k j) hdiag) i

/-- **Anisotropic constant-term collapse**: if `IsAnisotropicForm H` and `0 ∈ Λ`, then
`thetaConstantTerm H Λ Φ = Φ 0`. -/
theorem thetaConstantTerm_eq_eval_zero_of_isAnisotropic {n m E : Type*} [Fintype n] [Fintype m]
    [CommRing E] [StarRing E] [DecidableEq E] {H : Matrix n n E} (hH : IsAnisotropicForm H)
    {Λ : Finset (Matrix n m E)} (h0 : 0 ∈ Λ) (Φ : Matrix n m E → ℂ) :
    thetaConstantTerm H Λ Φ = Φ 0 := by
  unfold thetaConstantTerm thetaOrbitalCoeff
  rw [Finset.sum_eq_single 0]
  · intro X hX hne
    rw [mem_latticeMomentFiber_iff] at hX
    have hX0 : X ∈ momentFiber H (0 : Matrix m m E) := hX.2
    rw [momentFiber_zero_eq_singleton_of_isAnisotropic hH, Set.mem_singleton_iff] at hX0
    exact absurd hX0 hne
  · intro hnot
    exact absurd (mem_latticeMomentFiber_iff.mpr ⟨h0, momentMatrix_zero H⟩) hnot

/-- **Siegel-Klingen boundary collapse for anisotropic forms**: `momentMatrix H X =
klingenMomentBlock Tr` iff `momentMatrix H (leftSubtuple X) = Tr` and `rightSubtuple X = 0`. -/
theorem klingen_fiber_iff_of_isAnisotropic {n r s E : Type*} [Fintype n] [CommRing E] [StarRing E]
    {H : Matrix n n E} (hH : IsAnisotropicForm H) (X : Matrix n (r ⊕ s) E) (Tr : Matrix r r E) :
    momentMatrix H X = klingenMomentBlock Tr ↔
      momentMatrix H (leftSubtuple X) = Tr ∧ rightSubtuple X = 0 := by
  rw [momentMatrix_eq_fromBlocks, klingenMomentBlock, fromBlocks_inj]
  refine ⟨fun ⟨h11, _, _, h22⟩ ↦ ⟨h11, ?_⟩, fun ⟨h11, hr0⟩ ↦ ?_⟩
  · have hmem : rightSubtuple X ∈ momentFiber H (0 : Matrix s s E) := h22
    rwa [momentFiber_zero_eq_singleton_of_isAnisotropic hH, Set.mem_singleton_iff] at hmem
  · refine ⟨h11, ?_, ?_, ?_⟩
    · rw [hr0, Matrix.mul_zero]
    · rw [hr0, conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
    · rw [hr0, momentMatrix_zero]

/-- **Kernel preservation for anisotropic forms**: `momentMatrix H X *ᵥ v = 0 ↔ X *ᵥ v = 0`. -/
theorem mulVec_momentMatrix_eq_zero_iff_of_isAnisotropic {n m E : Type*} [Fintype n] [Fintype m]
    [CommRing E] [StarRing E] {H : Matrix n n E} (hH : IsAnisotropicForm H)
    (X : Matrix n m E) (v : m → E) :
    momentMatrix H X *ᵥ v = 0 ↔ X *ᵥ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hquad : star (X *ᵥ v) ⬝ᵥ (H *ᵥ (X *ᵥ v)) = 0 := by
      have h1 : star v ⬝ᵥ (momentMatrix H X *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      rw [momentMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_conjTranspose, star_star, ← mulVec_mulVec] at h1
      exact h1
    exact hH (X *ᵥ v) hquad
  · rw [momentMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
      mulVec_zero]

/-- **Anisotropic rank preservation**: over a field `E`, if `IsAnisotropicForm H`, then
`(momentMatrix H X).rank = X.rank` for every `X ∈ M_{n × m}(E)`. -/
theorem rank_momentMatrix_eq_rank_of_isAnisotropic {n m : ℕ} {E : Type*} [Field E] [StarRing E]
    {H : Matrix (Fin n) (Fin n) E} (hH : IsAnisotropicForm H) (X : Matrix (Fin n) (Fin m) E) :
    (momentMatrix H X).rank = X.rank := by
  have hker : LinearMap.ker (Matrix.toLin' (momentMatrix H X)) = LinearMap.ker (Matrix.toLin' X) :=
    by
    ext v
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply,
      mulVec_momentMatrix_eq_zero_iff_of_isAnisotropic hH]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (momentMatrix H X))
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' X)
  have hr1 : Module.finrank E (LinearMap.range (Matrix.toLin' (momentMatrix H X))) =
      (momentMatrix H X).rank := rfl
  have hr2 : Module.finrank E (LinearMap.range (Matrix.toLin' X)) = X.rank := rfl
  rw [hker] at h1
  omega

/-- Indefinite `signatureMatrix (p + 1) (q + 1)` is NEVER anisotropic (`p + 1 ≥ 1, q + 1 ≥ 1`). -/
theorem not_isAnisotropicForm_signatureMatrix (p q : ℕ) :
    ¬ IsAnisotropicForm (signatureMatrix (p + 1) (q + 1)) := by
  intro haniso
  have hv_ne : isotropicRayVec p q ≠ 0 := by
    intro h0
    have h1 : isotropicRayVec p q (Sum.inl 0) = 1 := rfl
    rw [h0, Pi.zero_apply] at h1
    exact one_ne_zero h1.symm
  have hquad : star (isotropicRayVec p q) ⬝ᵥ
      (signatureMatrix (p + 1) (q + 1) *ᵥ isotropicRayVec p q) = 0 := by
    have hgm := congrFun (congrFun (gramMatrix_isotropicTuple p q 0 1) 0) 0
    rw [Matrix.zero_apply, ← momentMatrix_signatureMatrix, diag_momentMatrix_eq_dotProduct] at hgm
    have hcol : (fun i ↦ isotropicTuple p q 0 1 i 0) = isotropicRayVec p q := by
      ext i
      change (if (0 : Fin 1) = 0 then ((1 : ℝ) : ℂ) * isotropicRayVec p q i else 0) = _
      simp only [↓reduceIte, Complex.ofReal_one, one_mul]
    rwa [hcol] at hgm
  exact hv_ne (haniso (isotropicRayVec p q) hquad)

/-- Strict non-collapse `{0} ⊂ momentFiber (signatureMatrix (p + 1) (q + 1)) 0` for `p, q, m`. -/
theorem ssubset_momentFiber_zero_signatureMatrix (p q m : ℕ) :
    ({0} : Set (Matrix (Fin (p + 1) ⊕ Fin (q + 1)) (Fin (m + 1)) ℂ)) ⊂
      momentFiber (signatureMatrix (p + 1) (q + 1)) 0 := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨Set.singleton_subset_iff.mpr (momentMatrix_zero _), ?_⟩
  intro heq
  have hmem : isotropicTuple p q m 1 ∈ momentFiber (signatureMatrix (p + 1) (q + 1)) 0 := by
    rw [mem_momentFiber_iff, momentMatrix_signatureMatrix, gramMatrix_isotropicTuple]
  rw [← heq, Set.mem_singleton_iff] at hmem
  have h1 : isotropicTuple p q m 1 (Sum.inl 0) 0 = 1 := by
    change (if (0 : Fin (m + 1)) = 0 then ((1 : ℝ) : ℂ) * (1 : ℂ) else 0) = 1
    simp only [↓reduceIte, Complex.ofReal_one, one_mul]
  rw [hmem, Matrix.zero_apply] at h1
  exact zero_ne_one h1

/-- Explicit positive-real formula for `siegelKudlaGaussian` at `U = 0`, `V = v I_m`, `R = 1`. -/
theorem siegelKudlaGaussian_zero_realPeriod (p q m : ℕ) (v : ℝ)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    siegelKudlaGaussian p q 0 ((v : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) 1 X =
      (Real.exp (-Real.pi * v * frobeniusSq X) : ℂ) := by
  change Complex.exp (Complex.I * (Real.pi : ℂ) * Matrix.trace (0 * gramMatrix p q X) -
      (Real.pi : ℂ) * Matrix.trace (((v : ℂ) • 1) * majorantGram 1 X)) =
    (Real.exp (-Real.pi * v * frobeniusSq X) : ℂ)
  rw [Matrix.zero_mul, trace_zero, mul_zero, zero_sub, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, trace_majorantGram_one, smul_eq_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- **Strict constant-term excess in indefinite signature `(p + 1, q + 1)`**: when `0 ∈ Λ` and the
integral isotropic tuple `isotropicTuple p q m 1 ∈ Λ`, the Gaussian constant term satisfies
`1 + exp(-2 π v) ≤ Re Θ_0(Λ; φ₀) > 1`, strictly exceeding the anisotropic value `φ₀(0) = 1`. -/
theorem one_lt_re_thetaConstantTerm_indefinite (p q m : ℕ) [DecidableEq ℂ] (v : ℝ)
    {Λ : Finset (Matrix (Fin (p + 1) ⊕ Fin (q + 1)) (Fin (m + 1)) ℂ)}
    (h0 : 0 ∈ Λ) (hiso : isotropicTuple p q m 1 ∈ Λ) :
    1 + Real.exp (-2 * Real.pi * v) ≤
        (thetaConstantTerm (signatureMatrix (p + 1) (q + 1)) Λ
          (siegelKudlaGaussian (p + 1) (q + 1) 0 ((v : ℂ) • 1) 1)).re ∧
      1 < (thetaConstantTerm (signatureMatrix (p + 1) (q + 1)) Λ
          (siegelKudlaGaussian (p + 1) (q + 1) 0 ((v : ℂ) • 1) 1)).re := by
  set F := latticeMomentFiber (signatureMatrix (p + 1) (q + 1)) Λ 0
  have h0F : (0 : Matrix (Fin (p + 1) ⊕ Fin (q + 1)) (Fin (m + 1)) ℂ) ∈ F :=
    mem_latticeMomentFiber_iff.mpr ⟨h0, momentMatrix_zero _⟩
  have hisoF : isotropicTuple p q m 1 ∈ F := mem_latticeMomentFiber_iff.mpr
    ⟨hiso, (momentMatrix_signatureMatrix _ _ _ _).trans (gramMatrix_isotropicTuple p q m 1)⟩
  have hne : (0 : Matrix (Fin (p + 1) ⊕ Fin (q + 1)) (Fin (m + 1)) ℂ) ≠ isotropicTuple p q m 1 :=
    by
    intro heq
    have h1 : isotropicTuple p q m 1 (Sum.inl 0) 0 = 1 := by
      change (if (0 : Fin (m + 1)) = 0 then ((1 : ℝ) : ℂ) * (1 : ℂ) else 0) = 1
      simp only [↓reduceIte, Complex.ofReal_one, one_mul]
    rw [← heq, Matrix.zero_apply] at h1
    exact zero_ne_one h1
  have hpair_sub : ({0, isotropicTuple p q m 1} : Finset _) ⊆ F := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX2
    · exact h0F
    · rw [Finset.mem_singleton.mp hX2]
      exact hisoF
  have hre : (thetaConstantTerm (signatureMatrix (p + 1) (q + 1)) Λ
      (siegelKudlaGaussian (p + 1) (q + 1) 0 ((v : ℂ) • 1) 1)).re =
      ∑ X ∈ F, Real.exp (-Real.pi * v * frobeniusSq X) := by
    unfold thetaConstantTerm thetaOrbitalCoeff
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [siegelKudlaGaussian_zero_realPeriod, Complex.ofReal_re]
  have hbound : 1 + Real.exp (-2 * Real.pi * v) ≤
      ∑ X ∈ F, Real.exp (-Real.pi * v * frobeniusSq X) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
      fun X _ _ ↦ (Real.exp_pos (-Real.pi * v * frobeniusSq X)).le
    rw [Finset.sum_pair hne, frobeniusSq_zero, mul_zero, Real.exp_zero,
      frobeniusSq_isotropicTuple] at hle
    have hexp_eq : -Real.pi * v * (2 * 1 ^ 2) = -2 * Real.pi * v := by ring
    rwa [hexp_eq] at hle
  rw [← hre] at hbound
  exact ⟨hbound, by linarith [Real.exp_pos (-2 * Real.pi * v)]⟩

/-- Isotropic `(m + 2)`-tuple placing `isotropicRayVec p q` in column `0` and `0` elsewhere. -/
def isotropicColZero (p q m : ℕ) : Matrix (Fin (p + 1) ⊕ Fin (q + 1)) (Fin (m + 2)) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then isotropicRayVec p q i else 0

/-- Isotropic `(m + 2)`-tuple placing `isotropicRayVec p q` in column `1` and `0` elsewhere. -/
def isotropicColOne (p q m : ℕ) : Matrix (Fin (p + 1) ⊕ Fin (q + 1)) (Fin (m + 2)) ℂ :=
  Matrix.of fun i j ↦ if j = 1 then isotropicRayVec p q i else 0

/-- **Multi-orbit decomposition of the indefinite null fiber `Ω_0`**: in signature `(p + 1, q + 1)`
and genus `m + 2 ≥ 2`, `0`, `isotropicColZero p q m`, and `isotropicColOne p q m` all lie in
`momentFiber (signatureMatrix (p + 1) (q + 1)) 0` and belong to three pairwise disjoint
`U(p + 1, q + 1)`-orbits. -/
theorem indefinite_null_fiber_three_disjoint_orbits (p q m : ℕ) :
    isotropicColZero p q m ∈ momentFiber (signatureMatrix (p + 1) (q + 1)) 0 ∧
      isotropicColOne p q m ∈ momentFiber (signatureMatrix (p + 1) (q + 1)) 0 ∧
      (∀ h : UnitarySimilitude.U (signatureMatrix (p + 1) (q + 1)),
        h.1.val * (0 : Matrix (Fin (p + 1) ⊕ Fin (q + 1)) (Fin (m + 2)) ℂ) ≠
          isotropicColZero p q m) ∧
      (∀ h : UnitarySimilitude.U (signatureMatrix (p + 1) (q + 1)),
        h.1.val * (0 : Matrix (Fin (p + 1) ⊕ Fin (q + 1)) (Fin (m + 2)) ℂ) ≠
          isotropicColOne p q m) ∧
      (∀ h : UnitarySimilitude.U (signatureMatrix (p + 1) (q + 1)),
        h.1.val * isotropicColZero p q m ≠ isotropicColOne p q m) := by
  have hcol0_eq : isotropicColZero p q m = isotropicTuple p q (m + 1) 1 := by
    ext i j
    simp only [isotropicColZero, Matrix.of_apply]
    change (if j = 0 then isotropicRayVec p q i else 0) =
      (if j = 0 then ((1 : ℝ) : ℂ) * isotropicRayVec p q i else 0)
    simp only [Complex.ofReal_one, one_mul]
  let Pswap : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
    Matrix.of fun j₁ j₂ ↦ if j₁ = 0 ∧ j₂ = 1 then 1 else 0
  have hcol1_eq : isotropicColOne p q m = isotropicColZero p q m * Pswap := by
    ext i j
    simp only [isotropicColOne, isotropicColZero, Pswap, Matrix.mul_apply, Matrix.of_apply]
    by_cases hj1 : j = 1
    · subst hj1
      rw [Finset.sum_eq_single 0]
      · simp only [↓reduceIte, and_self, mul_one]
      · intro k _ hk0
        simp only [hk0, false_and, ↓reduceIte, mul_zero]
      · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
    · simp only [hj1, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have hm0 : isotropicColZero p q m ∈ momentFiber (signatureMatrix (p + 1) (q + 1)) 0 := by
    rw [mem_momentFiber_iff, momentMatrix_signatureMatrix, hcol0_eq, gramMatrix_isotropicTuple]
  have hm1 : isotropicColOne p q m ∈ momentFiber (signatureMatrix (p + 1) (q + 1)) 0 := by
    rw [mem_momentFiber_iff, hcol1_eq, momentMatrix_mul_right, mem_momentFiber_iff.mp hm0,
      Matrix.mul_zero, Matrix.zero_mul]
  have h0_ne_1 : (0 : Fin (m + 2)) ≠ 1 := fun h01 ↦ Nat.zero_ne_one (congrArg Fin.val h01)
  refine ⟨hm0, hm1, fun h heq ↦ ?_, fun h heq ↦ ?_, fun h heq ↦ ?_⟩
  · rw [Matrix.mul_zero] at heq
    have h1 := congrFun (congrFun heq (Sum.inl 0)) 0
    simp only [Matrix.zero_apply, isotropicColZero, Matrix.of_apply, ↓reduceIte] at h1
    exact zero_ne_one h1
  · rw [Matrix.mul_zero] at heq
    have h1 := congrFun (congrFun heq (Sum.inl 0)) 1
    simp only [Matrix.zero_apply, isotropicColOne, Matrix.of_apply, ↓reduceIte] at h1
    exact zero_ne_one h1
  · have h1 := congrFun (congrFun heq (Sum.inl 0)) 1
    simp only [Matrix.mul_apply, isotropicColZero, isotropicColOne, Matrix.of_apply,
      h0_ne_1.symm, ↓reduceIte, mul_zero, Finset.sum_const_zero] at h1
    exact zero_ne_one h1

/-! ### 4. Archimedean Majorant Domination and Infinite Lattice Summability over `ℤ[i]` -/

/-- Triangle-inequality domination of the orbital Fourier series by `∑_{X ∈ Λ} ‖Φ(X)‖`. -/
theorem sum_norm_thetaOrbitalCoeff_le_sum_norm {n m E : Type*} [Fintype n] [Fintype m]
    [CommRing E] [StarRing E] [DecidableEq E] (H : Matrix n n E)
    (Λ : Finset (Matrix n m E)) (Φ : Matrix n m E → ℂ) :
    ‖thetaKernel Λ Φ‖ ≤ ∑ T ∈ momentSupport H Λ, ‖thetaOrbitalCoeff H Λ Φ T‖ ∧
      ∑ T ∈ momentSupport H Λ, ‖thetaOrbitalCoeff H Λ Φ T‖ ≤ ∑ X ∈ Λ, ‖Φ X‖ := by
  refine ⟨?_, ?_⟩
  · rw [thetaKernel_eq_sum_orbitalCoeff H Λ Φ]
    exact norm_sum_le (momentSupport H Λ) (thetaOrbitalCoeff H Λ Φ)
  · calc ∑ T ∈ momentSupport H Λ, ‖thetaOrbitalCoeff H Λ Φ T‖
        ≤ ∑ T ∈ momentSupport H Λ, ∑ X ∈ latticeMomentFiber H Λ T, ‖Φ X‖ :=
          Finset.sum_le_sum fun T _ ↦ norm_sum_le (latticeMomentFiber H Λ T) Φ
      _ = ∑ X ∈ Λ, ‖Φ X‖ :=
          Finset.sum_fiberwise_of_maps_to
            (fun X hX ↦ Finset.mem_image_of_mem (momentMatrix H) hX) (fun X ↦ ‖Φ X‖)

/-- **Uniform majorant domination of orbital Fourier series across `U(p, q) / K_∞`**: when
`U` is Hermitian and `V ≥ c I_m`, the sum of orbital Fourier norms of `siegelKudlaGaussian` at
`cosetMajorant p q h` is bounded by `∑_{X ∈ Λ} exp(-π c · frobeniusSq (h⁻¹ X))`. -/
theorem sum_norm_thetaOrbitalCoeff_siegelKudlaGaussian_le (p q m : ℕ) [DecidableEq ℂ]
    (Λ : Finset (Matrix (Fin p ⊕ Fin q) (Fin m) ℂ))
    {U V : Matrix (Fin m) (Fin m) ℂ} (hU : U.IsHermitian) (c : ℝ)
    (hV : ∀ y : Fin m → ℂ, c * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (V *ᵥ y)).re)
    (h : UnitarySimilitude.U (signatureMatrix p q)) :
    ∑ T ∈ momentSupport (signatureMatrix p q) Λ,
        ‖thetaOrbitalCoeff (signatureMatrix p q) Λ
          (siegelKudlaGaussian p q U V (cosetMajorant p q h)) T‖ ≤
      ∑ X ∈ Λ, Real.exp (-Real.pi * c * frobeniusSq ((h⁻¹).1.val * X)) :=
  (sum_norm_thetaOrbitalCoeff_le_sum_norm (signatureMatrix p q) Λ _).2.trans
    (Finset.sum_le_sum fun X _ ↦ norm_siegelKudlaGaussian_coset_le p q hU c hV h X)

/-- Polynomial-times-Gaussian orbital domination for `kudlaMillsonTraceSchwartz`. -/
theorem sum_norm_thetaOrbitalCoeff_kudlaMillsonTrace_le (p q d m : ℕ) [DecidableEq ℂ]
    (Λ : Finset (Matrix (Fin p ⊕ Fin q) (Fin m) ℂ))
    {U V : Matrix (Fin m) (Fin m) ℂ} (hU : U.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hV : ∀ y : Fin m → ℂ, c * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (V *ᵥ y)).re) :
    ∑ T ∈ momentSupport (signatureMatrix p q) Λ,
        ‖thetaOrbitalCoeff (signatureMatrix p q) Λ
          (kudlaMillsonTraceSchwartz p q d U V) T‖ ≤
      ∑ X ∈ Λ, (d.factorial : ℝ) * ((Real.pi * c / 2)⁻¹) ^ d *
        Real.exp (-(Real.pi * c / 2) * frobeniusSq X) :=
  (sum_norm_thetaOrbitalCoeff_le_sum_norm (signatureMatrix p q) Λ _).2.trans
    (Finset.sum_le_sum fun X _ ↦ norm_kudlaMillsonTraceSchwartz_le p q d hU hc hV X)

/-- Embedding `(a, b) ↦ a + b i` of Gaussian-integer pairs `ℤ × ℤ` into `ℂ`. -/
def gaussianIntEntry (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

/-- Embedding of integral matrices `M_{α × β}(ℤ × ℤ)` as the Gaussian-integer lattice
`ℤ[i]^{α × β} ⊂ M_{α × β}(ℂ)`. -/
def gaussianIntMatrix {α β : Type*} (Z : Matrix α β (ℤ × ℤ)) : Matrix α β ℂ :=
  Matrix.of fun i j ↦ gaussianIntEntry (Z i j)

/-- Squared norm `|a + b i|² = a² + b²` on `gaussianIntEntry`. -/
@[scoped simp] theorem normSq_gaussianIntEntry (z : ℤ × ℤ) :
    Complex.normSq (gaussianIntEntry z) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
  unfold gaussianIntEntry
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add]
  ring

/-- `frobeniusSq (gaussianIntMatrix Z)` equals `∑_{i, j} ((Z_{i,j}.1)² + (Z_{i,j}.2)²)`. -/
theorem frobeniusSq_gaussianIntMatrix {α β : Type*} [Fintype α] [Fintype β]
    (Z : Matrix α β (ℤ × ℤ)) :
    frobeniusSq (gaussianIntMatrix Z) =
      ∑ i : α, ∑ j : β, ((Z i j).1 : ℝ) ^ 2 + ∑ i : α, ∑ j : β, ((Z i j).2 : ℝ) ^ 2 := by
  rw [frobeniusSq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [gaussianIntMatrix, Matrix.of_apply, normSq_gaussianIntEntry]

/-- One-dimensional Gaussian theta summability `∑_{k ∈ ℤ} exp(-α k²) < ∞` for all `α > 0`. -/
theorem summable_exp_neg_sq_int {α : ℝ} (hα : 0 < α) :
    Summable fun k : ℤ ↦ Real.exp (-α * (k : ℝ) ^ 2) := by
  have hnat : Summable fun n : ℕ ↦ Real.exp (-α * (n : ℝ) ^ 2) := by
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-α)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul, le_refl]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa only [Int.cast_natCast] using hnat
  · simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat

private lemma summable_exp_neg_sum_sq_fin : ∀ (N : ℕ) {α : ℝ}, 0 < α →
    Summable fun f : Fin N → ℤ ↦ Real.exp (-α * ∑ i : Fin N, (f i : ℝ) ^ 2)
  | 0, _, _ => Summable.of_finite
  | N + 1, α, hα => by
    have ih := summable_exp_neg_sum_sq_fin N hα
    have h1 := summable_exp_neg_sq_int hα
    have hprod : Summable fun p : ℤ × (Fin N → ℤ) ↦
        Real.exp (-α * (p.1 : ℝ) ^ 2) * Real.exp (-α * ∑ i : Fin N, (p.2 i : ℝ) ^ 2) :=
      Summable.mul_of_nonneg h1 ih (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    let e : (ℤ × (Fin N → ℤ)) ≃ (Fin (N + 1) → ℤ) := Fin.consEquiv fun _ ↦ ℤ
    rw [← e.summable_iff]
    refine hprod.congr fun p ↦ ?_
    simp only [Function.comp_apply, e, ← Real.exp_add, Fin.sum_univ_succ, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ]
    congr 1
    ring

/-- Multi-dimensional integer-lattice Gaussian summability `∑_{f ∈ ℤ^ι} exp(-α ∑ f_i²) < ∞`. -/
theorem summable_exp_neg_sum_sq_int {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α) :
    Summable fun f : ι → ℤ ↦ Real.exp (-α * ∑ i : ι, (f i : ℝ) ^ 2) := by
  let e : (ι → ℤ) ≃ (Fin (Fintype.card ι) → ℤ) :=
    Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl ℤ)
  rw [← e.symm.summable_iff]
  refine (summable_exp_neg_sum_sq_fin (Fintype.card ι) hα).congr fun g ↦ ?_
  simp only [Function.comp_apply]
  congr 2
  exact (Equiv.sum_comp (Fintype.equivFin ι) fun k ↦ (g k : ℝ) ^ 2).symm

/-- **Unconditional Gaussian summability over the full infinite lattice `ℤ[i]^{α × β}`**: for all
`α₀ > 0`, `∑_{Z ∈ M_{α × β}(ℤ × ℤ)} exp(-α₀ · frobeniusSq (gaussianIntMatrix Z)) < ∞`. -/
theorem summable_exp_neg_frobeniusSq_gaussianInt {α β : Type*} [Fintype α] [Fintype β]
    {α₀ : ℝ} (hα₀ : 0 < α₀) :
    Summable fun Z : Matrix α β (ℤ × ℤ) ↦
      Real.exp (-α₀ * frobeniusSq (gaussianIntMatrix Z)) := by
  let e : Matrix α β (ℤ × ℤ) ≃ ((α × β) ⊕ (α × β) → ℤ) :=
    { toFun := fun Z s ↦ Sum.casesOn s (fun p ↦ (Z p.1 p.2).1) (fun p ↦ (Z p.1 p.2).2)
      invFun := fun f ↦ Matrix.of fun i j ↦ (f (Sum.inl (i, j)), f (Sum.inr (i, j)))
      left_inv := fun Z ↦ Matrix.ext fun i j ↦ Prod.ext rfl rfl
      right_inv := fun f ↦ funext fun s ↦ Sum.casesOn s (fun _ ↦ rfl) (fun _ ↦ rfl) }
  rw [← e.symm.summable_iff]
  refine (summable_exp_neg_sum_sq_int (ι := (α × β) ⊕ (α × β)) hα₀).congr fun f ↦ ?_
  simp only [Function.comp_apply]
  congr 2
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    frobeniusSq_gaussianIntMatrix]
  rfl

/-- **Absolute summability of `siegelKudlaGaussian` over `ℤ[i]^{(p+q) × m}`**: for arbitrary
signature `(p, q)` and genus `m`, if `U` is Hermitian and `V ≥ c I_m` (`c > 0`), the Siegel-Kudla
Gaussian series converges absolutely over `M_{(p+q) × m}(ℤ[i])`. -/
theorem summable_norm_siegelKudlaGaussian_gaussianInt (p q m : ℕ)
    {U V : Matrix (Fin m) (Fin m) ℂ} (hU : U.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hV : ∀ y : Fin m → ℂ, c * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (V *ᵥ y)).re) :
    Summable fun Z : Matrix (Fin p ⊕ Fin q) (Fin m) (ℤ × ℤ) ↦
      ‖siegelKudlaGaussian p q U V 1 (gaussianIntMatrix Z)‖ := by
  have hα : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun Z ↦ ?_) (summable_exp_neg_frobeniusSq_gaussianInt hα)
  simpa only [neg_mul] using norm_siegelKudlaGaussian_base_le p q hU c hV (gaussianIntMatrix Z)

/-- **Absolute summability of `kudlaMillsonTraceSchwartz` over `ℤ[i]^{(p+q) × m}`** for every
polynomial degree `2 d`. -/
theorem summable_norm_kudlaMillsonTraceSchwartz_gaussianInt (p q d m : ℕ)
    {U V : Matrix (Fin m) (Fin m) ℂ} (hU : U.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hV : ∀ y : Fin m → ℂ, c * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (V *ᵥ y)).re) :
    Summable fun Z : Matrix (Fin p ⊕ Fin q) (Fin m) (ℤ × ℤ) ↦
      ‖kudlaMillsonTraceSchwartz p q d U V (gaussianIntMatrix Z)‖ := by
  have hα : 0 < Real.pi * c / 2 := by positivity
  have hbase := (summable_exp_neg_frobeniusSq_gaussianInt
    (α := Fin p ⊕ Fin q) (β := Fin m) hα).mul_left
      ((d.factorial : ℝ) * ((Real.pi * c / 2)⁻¹) ^ d)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun Z ↦ norm_kudlaMillsonTraceSchwartz_le p q d hU hc hV (gaussianIntMatrix Z)) hbase

/-- Infinite unitary theta kernel `Θ_∞(Φ) = ∑'_{Z ∈ M_{(p+q) × m}(ℤ[i])} Φ(Z)`. -/
noncomputable def infiniteThetaKernel (p q m : ℕ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) : ℂ :=
  ∑' Z : Matrix (Fin p ⊕ Fin q) (Fin m) (ℤ × ℤ), Φ (gaussianIntMatrix Z)

/-- Infinite `T`-th orbital Fourier coefficient over `ℤ[i]^{(p+q) × m}`. -/
noncomputable def infiniteThetaOrbitalCoeff (p q m : ℕ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) (T : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∑' Z : (fun Z : Matrix (Fin p ⊕ Fin q) (Fin m) (ℤ × ℤ) ↦
    gramMatrix p q (gaussianIntMatrix Z)) ⁻¹' {T}, Φ (gaussianIntMatrix Z.1)

/-- **Infinite unipotent Fourier orbit expansion over `ℤ[i]^{(p+q) × m}`**: for any test function
`Φ` with `Summable (fun Z ↦ ‖Φ (gaussianIntMatrix Z)‖)` (in particular `siegelKudlaGaussian` and
`kudlaMillsonTraceSchwartz` for `V ≥ c I_m > 0`) and any Hermitian `B`,
`Θ_∞(ω(n(B)) Φ) = ∑'_T exp(π i tr(B T)) Θ_{∞, T}(Φ)`. -/
theorem infiniteThetaKernel_fourier_expansion (p q m : ℕ)
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian)
    {Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ}
    (hΦ : Summable fun Z : Matrix (Fin p ⊕ Fin q) (Fin m) (ℤ × ℤ) ↦ ‖Φ (gaussianIntMatrix Z)‖) :
    infiniteThetaKernel p q m (weilTranslate p q B Φ) =
      ∑' T : Matrix (Fin m) (Fin m) ℂ,
        Complex.exp (Complex.I * (Real.pi : ℂ) * Matrix.trace (B * T)) *
          infiniteThetaOrbitalCoeff p q m Φ T := by
  have hsum_tr : Summable fun Z : Matrix (Fin p ⊕ Fin q) (Fin m) (ℤ × ℤ) ↦
      weilTranslate p q B Φ (gaussianIntMatrix Z) := by
    refine Summable.of_norm ?_
    exact hΦ.congr fun Z ↦ (norm_weilTranslate p q hB Φ (gaussianIntMatrix Z)).symm
  unfold infiniteThetaKernel infiniteThetaOrbitalCoeff
  rw [← (hsum_tr.hasSum.tsum_fiberwise
    (fun Z : Matrix (Fin p ⊕ Fin q) (Fin m) (ℤ × ℤ) ↦
      gramMatrix p q (gaussianIntMatrix Z))).tsum_eq]
  refine tsum_congr fun T ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun Z ↦ ?_
  have hZT : gramMatrix p q (gaussianIntMatrix Z.1) = T := Z.2
  change Complex.exp (Complex.I * (Real.pi : ℂ) *
      Matrix.trace (B * gramMatrix p q (gaussianIntMatrix Z.1))) * Φ (gaussianIntMatrix Z.1) =
    Complex.exp (Complex.I * (Real.pi : ℂ) * Matrix.trace (B * T)) * Φ (gaussianIntMatrix Z.1)
  rw [hZT]

/-- Hermitian theta-lattice configuration of ambient rank `n` and genus `m` over `E`. -/
structure HermitianThetaLattice (n m : ℕ) (E : Type*) where
  /-- Ambient Hermitian metric matrix `H ∈ M_n(E)`. -/
  formMatrix : Matrix (Fin n) (Fin n) E
  /-- Ordered finite list of lattice tuple representatives in `M_{n × m}(E)`. -/
  pointList : List (Matrix (Fin n) (Fin m) E)

/-- Evaluate `(L.pointList.map Φ).sum` attached to `L : HermitianThetaLattice n m E`. -/
def evalHermitianThetaLattice {n m : ℕ} {E : Type*}
    (L : HermitianThetaLattice n m E) (Φ : Matrix (Fin n) (Fin m) E → ℂ) : ℂ :=
  (L.pointList.map Φ).sum

/-- Closed `0`-binder Picard-rank (`n = 3`, signature `(2, 1)`), genus `m = 2` theta-lattice
configuration. -/
noncomputable def picardThetaLattice : HermitianThetaLattice 3 2 ℂ where
  formMatrix := Matrix.of fun i j ↦
    if i = j then (if i = 2 then (-1 : ℂ) else 1) else 0
  pointList :=
    [0,
     Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then 1 else 0,
     Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0]

/-- Closed `0`-binder split-signature (`n = 4`, signature `(2, 2)`), genus `m = 2` theta-lattice
configuration. -/
noncomputable def splitThetaLattice : HermitianThetaLattice 4 2 ℂ where
  formMatrix := Matrix.of fun i j ↦
    if i = j then (if (i : ℕ) < 2 then (1 : ℂ) else -1) else 0
  pointList :=
    [0,
     Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then 1 else 0,
     Matrix.of fun i j ↦ if (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 1) then 1 else 0]

/-- Concrete verification that both ground `HermitianThetaLattice` configurations have Hermitian
metric matrices, `3` tuple representatives, and constant evaluation `3` at `1`. -/
theorem ground_hermitianThetaLattice_properties :
    picardThetaLattice.formMatrix.IsHermitian ∧
      splitThetaLattice.formMatrix.IsHermitian ∧
      evalHermitianThetaLattice picardThetaLattice
        (Function.const (Matrix (Fin 3) (Fin 2) ℂ) 1) = 3 ∧
      evalHermitianThetaLattice splitThetaLattice
        (Function.const (Matrix (Fin 4) (Fin 2) ℂ) 1) = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [conjTranspose_apply, picardThetaLattice, Matrix.of_apply, ↓reduceIte]
      by_cases hi2 : i = 2
      · simp only [hi2, ↓reduceIte, star_neg, star_one]
      · simp only [hi2, ↓reduceIte, star_one]
    · have hji : ¬ (j = i) := fun h ↦ hij h.symm
      simp only [conjTranspose_apply, picardThetaLattice, Matrix.of_apply, hij, hji, ↓reduceIte,
        star_zero]
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [conjTranspose_apply, splitThetaLattice, Matrix.of_apply, ↓reduceIte]
      by_cases hi2 : (i : ℕ) < 2
      · simp only [hi2, ↓reduceIte, star_one]
      · simp only [hi2, ↓reduceIte, star_neg, star_one]
    · have hji : ¬ (j = i) := fun h ↦ hij h.symm
      simp only [conjTranspose_apply, splitThetaLattice, Matrix.of_apply, hij, hji, ↓reduceIte,
        star_zero]
  · simp only [evalHermitianThetaLattice, picardThetaLattice, List.map_cons, List.map_nil,
      Function.const_apply, List.sum_cons, List.sum_nil, add_zero]
    norm_num
  · simp only [evalHermitianThetaLattice, splitThetaLattice, List.map_cons, List.map_nil,
      Function.const_apply, List.sum_cons, List.sum_nil, add_zero]
    norm_num

end NumberTheory.Automorphic.SchwartzOrbitExpansion
