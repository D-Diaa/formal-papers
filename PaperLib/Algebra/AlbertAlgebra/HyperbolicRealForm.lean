module

public import PaperLib.Algebra.AlbertAlgebra.CompactHermitian
public import PaperLib.Geometry.Lie.SymmetricPair

import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
import TauCeti.Data.Fin.Basic

/-!
# Peirce Involution and the Symmetric Pair $\mathfrak{f}_4 = \mathfrak{so}(9) \oplus \Delta_{16}$

This module develops the Peirce decomposition, Peirce involution, and symmetric-pair splitting of
the derivation Lie algebra of the compact Albert algebra `TauCeti.CompactAlbertAlgebra R` over any
commutative ring `R` with `Invertible (2 : R)` (`52 = 36 + 16`):

1. **Peirce decomposition and Peirce involution on `CompactAlbertAlgebra R`**: for the primitive
   idempotent `E₀ = diagIdempotent R 0`, explicit coordinate characterizations and ranks of
   `peirceOne` (`dim 1`), `peirceHalf` (`dim 16`), and `peirceZero` (`dim 10`), the `9`-dimensional
   trace-zero Peirce-`0` subspace `peirceZeroTraceZero` equipped with twice the dot product, and the
   Jordan ring involution `peirceInvolution` acting as `+1` on `J₁ ⊕ J₀` and `-1` on `J_{1/2}`.
2. **Symmetric pair $\mathfrak{f}_4 = \mathfrak{so}(9) \oplus \Delta_{16}$**: conjugation
   `conjPeirceInvolution` splits `derivationLieAlgebra R (CompactAlbertAlgebra R)` into the
   `+1`-subalgebra `fixedSubalgebraPeirce ≃ₗ⁅R⁆ so (Fin 9) R` (`dim 36`) and the `-1`-eigenspace
   `antiFixedSubmodulePeirce ≃ₗ[R] peirceHalf R E₀` (`dim 16`), establishing finite-freeness and
   total rank `52`, together with non-degenerate witnesses over `ℝ`.

The Cartan dual construction (`CartanDual`), hyperbolic real forms $\mathfrak{f}_{4(-20)}$ and
$\mathfrak{e}_{6(-26)}$, traceless structure algebra, and $G_2$ embeddings live in a companion
module.

## Main declarations

- Peirce decomposition & coordinates: `AlbertAlgebra.isIdempotentElem_diagIdempotent`,
  `AlbertAlgebra.mem_peirceOne_diagIdempotent_zero_iff`,
  `AlbertAlgebra.peirceOne_diagIdempotent_zero_eq_span`,
  `AlbertAlgebra.mem_peirceHalf_diagIdempotent_zero_iff`,
  `AlbertAlgebra.mem_peirceZero_diagIdempotent_zero_iff`, `AlbertAlgebra.peirceOneEquiv`,
  `AlbertAlgebra.peirceHalfEquiv`, `AlbertAlgebra.peirceZeroEquiv`,
  `AlbertAlgebra.finrank_peirceOne_diagIdempotent_zero`,
  `AlbertAlgebra.finrank_peirceHalf_diagIdempotent_zero`,
  `AlbertAlgebra.finrank_peirceZero_diagIdempotent_zero`, `AlbertAlgebra.peirceZeroTraceZero`,
  `AlbertAlgebra.fin9EquivPeirceZeroTraceZero`, `AlbertAlgebra.finrank_peirceZeroTraceZero`,
  `AlbertAlgebra.traceBilin_fin9EquivPeirceZeroTraceZero`,
  `AlbertAlgebra.fin9EquivPeirceZeroTraceZero_mul`
- Peirce involution & derivations: `AlbertAlgebra.peirceInvolution`,
  `AlbertAlgebra.peirceInvolutionLinearEquiv`, `AlbertAlgebra.trace_peirceInvolution`,
  `AlbertAlgebra.traceBilin_peirceInvolution`, `AlbertAlgebra.det_peirceInvolution`,
  `AlbertAlgebra.peirceInvolution_eq_self_iff`, `AlbertAlgebra.peirceInvolution_eq_neg_iff`,
  `AlbertAlgebra.derivation_apply_diagIdempotent_diag_eq_zero`,
  `AlbertAlgebra.derivation_apply_diagIdempotent_mem_peirceHalf`,
  `AlbertAlgebra.trace_derivation_apply_eq_zero`, `AlbertAlgebra.traceBilin_derivation_add_eq_zero`
- Symmetric pair `𝔣₄ = 𝔰𝔬(9) ⊕ Δ₁₆`: `AlbertAlgebra.conjPeirceInvolution`,
  `AlbertAlgebra.fixedSubalgebraPeirce`, `AlbertAlgebra.antiFixedSubmodulePeirce`,
  `AlbertAlgebra.isSymmetricDecomposition_peirceInvolution`, `AlbertAlgebra.fixedToSoNine`,
  `AlbertAlgebra.fixedPeirceEquivSoNine`, `AlbertAlgebra.finrank_fixedSubalgebraPeirce`,
  `AlbertAlgebra.antiFixedEvalIdempotent`, `AlbertAlgebra.antiFixedPeirceEquivPeirceHalf`,
  `AlbertAlgebra.antiFixedEvalIdempotent_bracket`, `AlbertAlgebra.finrank_antiFixedSubmodulePeirce`,
  `AlbertAlgebra.finrank_derivationLieAlgebra_compact`,
  `AlbertAlgebra.finrank_derivationLieAlgebra_compact_real`,
  `AlbertAlgebra.exists_nondegenerate_symmetricPair_real`
-/

public section

open scoped Quaternion

/-! ### 1. Peirce decomposition and Peirce involution on `CompactAlbertAlgebra` -/

namespace AlbertAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

open TauCeti (CompactAlbertAlgebra CayleyDickson derivationLieAlgebra jordanInnerDerivation)

section PeirceDecomposition

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Each diagonal frame element `diagIdempotent R i` of `CompactAlbertAlgebra R` is
idempotent. -/
theorem isIdempotentElem_diagIdempotent (i : Fin 3) :
    IsIdempotentElem (CompactAlbertAlgebra.diagIdempotent R i) := by
  simp [IsIdempotentElem]

private lemma invOf_two_smul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module R M] {x : M} :
    ⅟(2 : R) • x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  have h2 := congrArg ((2 : R) • ·) h
  rwa [smul_smul, mul_invOf_self, one_smul, smul_zero] at h2

private lemma two_smul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module R M] {x : M} :
    (2 : R) • x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  have h2 := congrArg (⅟(2 : R) • ·) h
  rwa [smul_smul, invOf_mul_self, one_smul, smul_zero] at h2

private lemma two_mul_eq_zero_iff {x : R} : (2 : R) * x = 0 ↔ x = 0 := by
  simpa [smul_eq_mul] using two_smul_eq_zero_iff (R := R) (M := R) (x := x)

private lemma mul_diagIdempotent_zero_diag (X : CompactAlbertAlgebra R) :
    (CompactAlbertAlgebra.diagIdempotent R 0 * X).diag =
      fun i ↦ if i = 0 then X.diag 0 else 0 := by
  refine funext fun i ↦ ?_
  fin_cases i <;> simp [CompactAlbertAlgebra.mul_diag,
    CompactAlbertAlgebra.diagIdempotent_diag, CompactAlbertAlgebra.diagIdempotent_offDiag]

private lemma mul_diagIdempotent_zero_offDiag (X : CompactAlbertAlgebra R) :
    (CompactAlbertAlgebra.diagIdempotent R 0 * X).offDiag =
      fun i ↦ if i = 0 then 0 else ⅟(2 : R) • X.offDiag i := by
  refine funext fun i ↦ ?_
  fin_cases i <;> simp [CompactAlbertAlgebra.mul_offDiag,
    CompactAlbertAlgebra.diagIdempotent_diag, CompactAlbertAlgebra.diagIdempotent_offDiag]

/-- Coordinate characterization of the Peirce `1`-eigenspace $J_1(E_0)$ of
`CompactAlbertAlgebra R`. -/
@[grind =]
theorem mem_peirceOne_diagIdempotent_zero_iff {X : CompactAlbertAlgebra R} :
    X ∈ CommJordan.peirceOne R (CompactAlbertAlgebra.diagIdempotent R 0) ↔
      X.diag 1 = 0 ∧ X.diag 2 = 0 ∧ X.offDiag = 0 := by
  rw [CommJordan.mem_peirceOne_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, ho⟩ ↦ ?_⟩
  · have hd := fun i ↦ congrFun (congrArg CompactAlbertAlgebra.diag h) i
    have ho' := fun i ↦ congrFun (congrArg CompactAlbertAlgebra.offDiag h) i
    simp only [mul_diagIdempotent_zero_diag, mul_diagIdempotent_zero_offDiag] at hd ho'
    have ho_ne (k : Fin 3) (hk : k ≠ 0) : X.offDiag k = 0 := by
      have hk' := ho' k; simp only [hk, ↓reduceIte] at hk'
      have h2 := congrArg ((2 : R) • ·) hk'
      rw [smul_smul, mul_invOf_self, one_smul, two_smul] at h2
      exact add_eq_left.mp h2.symm
    exact ⟨by simpa using (hd 1).symm, by simpa using (hd 2).symm,
      funext fun i ↦ by
        fin_cases i
        · simpa using (ho' 0).symm
        · exact ho_ne 1 (by decide)
        · exact ho_ne 2 (by decide)⟩
  · refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · rw [mul_diagIdempotent_zero_diag]; fin_cases i <;> simp [h1, h2]
    · rw [mul_diagIdempotent_zero_offDiag]; fin_cases i <;> simp [ho]

variable (R) in
/-- The Peirce `1`-eigenspace $J_1(E_0)$ equals the scalar span `R ∙ E₀`. -/
theorem peirceOne_diagIdempotent_zero_eq_span :
    CommJordan.peirceOne R (CompactAlbertAlgebra.diagIdempotent R 0) =
      Submodule.span R {CompactAlbertAlgebra.diagIdempotent R 0} := by
  ext X
  rw [mem_peirceOne_diagIdempotent_zero_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨h1, h2, ho⟩ ↦ ⟨X.diag 0, CompactAlbertAlgebra.ext
    (funext fun i ↦ by fin_cases i <;> simp [h1, h2]) (funext fun i ↦ by simp [ho])⟩, ?_⟩
  rintro ⟨r, rfl⟩; simp

/-- Coordinate characterization of the Peirce `1/2`-eigenspace $J_{1/2}(E_0)$ of
`CompactAlbertAlgebra R`. -/
@[grind =]
theorem mem_peirceHalf_diagIdempotent_zero_iff {X : CompactAlbertAlgebra R} :
    X ∈ CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0) ↔
      X.diag = 0 ∧ X.offDiag 0 = 0 := by
  rw [CommJordan.mem_peirceHalf_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hd, ho0⟩ ↦ ?_⟩
  · have hd' := fun i ↦ congrFun (congrArg CompactAlbertAlgebra.diag h) i
    have ho0 := congrFun (congrArg CompactAlbertAlgebra.offDiag h) 0
    simp only [mul_diagIdempotent_zero_diag, mul_diagIdempotent_zero_offDiag,
      CompactAlbertAlgebra.smul_diag, CompactAlbertAlgebra.smul_offDiag, Pi.smul_apply,
      ↓reduceIte] at hd' ho0
    have hd0 : X.diag 0 = 0 := by
      have h0 : X.diag 0 = ⅟(2 : R) • X.diag 0 := by simpa using hd' 0
      have h2 := congrArg ((2 : R) • ·) h0
      rw [smul_smul, mul_invOf_self, one_smul, two_smul] at h2
      exact add_eq_left.mp h2
    have hd1 : X.diag 1 = 0 := invOf_two_smul_eq_zero_iff.mp (hd' 1).symm
    have hd2 : X.diag 2 = 0 := invOf_two_smul_eq_zero_iff.mp (hd' 2).symm
    exact ⟨funext fun i ↦ by fin_cases i <;> assumption,
      invOf_two_smul_eq_zero_iff.mp ho0.symm⟩
  · refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · rw [mul_diagIdempotent_zero_diag]; fin_cases i <;> simp [hd]
    · rw [mul_diagIdempotent_zero_offDiag]; fin_cases i <;> simp [ho0]

/-- Coordinate characterization of the Peirce `0`-eigenspace $J_0(E_0)$ of
`CompactAlbertAlgebra R`. -/
@[grind =]
theorem mem_peirceZero_diagIdempotent_zero_iff {X : CompactAlbertAlgebra R} :
    X ∈ CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0) ↔
      X.diag 0 = 0 ∧ X.offDiag 1 = 0 ∧ X.offDiag 2 = 0 := by
  rw [CommJordan.mem_peirceZero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hd0, ho1, ho2⟩ ↦ ?_⟩
  · have hd0 := congrFun (congrArg CompactAlbertAlgebra.diag h) 0
    have ho1 := congrFun (congrArg CompactAlbertAlgebra.offDiag h) 1
    have ho2 := congrFun (congrArg CompactAlbertAlgebra.offDiag h) 2
    simp only [mul_diagIdempotent_zero_diag, mul_diagIdempotent_zero_offDiag,
      CompactAlbertAlgebra.zero_diag, CompactAlbertAlgebra.zero_offDiag, Pi.zero_apply, ↓reduceIte,
      Fin.reduceEq, invOf_two_smul_eq_zero_iff] at hd0 ho1 ho2
    exact ⟨hd0, ho1, ho2⟩
  · refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · rw [mul_diagIdempotent_zero_diag]; fin_cases i <;> simp [hd0]
    · rw [mul_diagIdempotent_zero_offDiag]; fin_cases i <;> simp [ho1, ho2]

variable (R) in
/-- Linear equivalence identifying the Peirce `1`-space $J_1(E_0)$ with `R`. -/
def peirceOneEquiv :
    CommJordan.peirceOne R (CompactAlbertAlgebra.diagIdempotent R 0) ≃ₗ[R] R where
  toFun X := X.1.diag 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨r • CompactAlbertAlgebra.diagIdempotent R 0,
    mem_peirceOne_diagIdempotent_zero_iff.mpr ⟨by simp, by simp, funext fun _ ↦ by simp⟩⟩
  left_inv X := by
    obtain ⟨h1, h2, ho⟩ := mem_peirceOne_diagIdempotent_zero_iff.mp X.2
    exact Subtype.ext (CompactAlbertAlgebra.ext
      (funext fun i ↦ by fin_cases i <;> simp [h1, h2]) (funext fun i ↦ by simp [ho]))
  right_inv r := by simp

@[simp] theorem peirceOneEquiv_apply
    (X : CommJordan.peirceOne R (CompactAlbertAlgebra.diagIdempotent R 0)) :
    peirceOneEquiv R X = X.1.diag 0 := by rfl

@[simp] theorem peirceOneEquiv_symm_apply (r : R) :
    ((peirceOneEquiv R).symm r : CompactAlbertAlgebra R) =
      r • CompactAlbertAlgebra.diagIdempotent R 0 := by rfl

variable (R) in
/-- Linear equivalence identifying $J_{1/2}(E_0)$ with
`CayleyDickson ℍ[R] × CayleyDickson ℍ[R]`. -/
def peirceHalfEquiv :
    CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0) ≃ₗ[R]
      CayleyDickson ℍ[R] × CayleyDickson ℍ[R] where
  toFun X := (X.1.offDiag 1, X.1.offDiag 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    ⟨CompactAlbertAlgebra.offDiagSingle 1 p.1 + CompactAlbertAlgebra.offDiagSingle 2 p.2,
      mem_peirceHalf_diagIdempotent_zero_iff.mpr ⟨by simp, by simp⟩⟩
  left_inv X := by
    obtain ⟨hd, ho0⟩ := mem_peirceHalf_diagIdempotent_zero_iff.mp X.2
    exact Subtype.ext (CompactAlbertAlgebra.ext
      (funext fun i ↦ by simp [hd]) (funext fun i ↦ by fin_cases i <;> simp [ho0]))
  right_inv p := by simp

@[simp] theorem peirceHalfEquiv_apply
    (X : CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0)) :
    peirceHalfEquiv R X = (X.1.offDiag 1, X.1.offDiag 2) := by rfl

@[simp] theorem peirceHalfEquiv_symm_apply (p : CayleyDickson ℍ[R] × CayleyDickson ℍ[R]) :
    ((peirceHalfEquiv R).symm p : CompactAlbertAlgebra R) =
      CompactAlbertAlgebra.offDiagSingle 1 p.1 + CompactAlbertAlgebra.offDiagSingle 2 p.2 := by
  rfl

variable (R) in
/-- Linear equivalence identifying $J_0(E_0)$ with `(R × R) × CayleyDickson ℍ[R]`. -/
def peirceZeroEquiv :
    CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0) ≃ₗ[R]
      (R × R) × CayleyDickson ℍ[R] where
  toFun X := ((X.1.diag 1, X.1.diag 2), X.1.offDiag 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    ⟨⟨![0, p.1.1, p.1.2], Pi.single 0 p.2⟩,
      mem_peirceZero_diagIdempotent_zero_iff.mpr ⟨rfl, by simp, by simp⟩⟩
  left_inv X := by
    obtain ⟨hd0, ho1, ho2⟩ := mem_peirceZero_diagIdempotent_zero_iff.mp X.2
    exact Subtype.ext (CompactAlbertAlgebra.ext
      (funext fun i ↦ by fin_cases i <;> simp [hd0])
      (funext fun i ↦ by fin_cases i <;> simp [ho1, ho2]))
  right_inv p := by ext <;> simp

@[simp] theorem peirceZeroEquiv_apply
    (X : CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0)) :
    peirceZeroEquiv R X = ((X.1.diag 1, X.1.diag 2), X.1.offDiag 0) := by rfl

@[simp] theorem peirceZeroEquiv_symm_apply (p : (R × R) × CayleyDickson ℍ[R]) :
    ((peirceZeroEquiv R).symm p : CompactAlbertAlgebra R) =
      ⟨![0, p.1.1, p.1.2], Pi.single 0 p.2⟩ := by rfl

variable (R) in
/-- The Peirce `1`-eigenspace of `E₀` in `CompactAlbertAlgebra R` has rank `1`. -/
theorem finrank_peirceOne_diagIdempotent_zero [StrongRankCondition R] :
    Module.finrank R (CommJordan.peirceOne R (CompactAlbertAlgebra.diagIdempotent R 0)) = 1 := by
  rw [(peirceOneEquiv R).finrank_eq, Module.finrank_self]

variable (R) in
/-- The Peirce `1/2`-eigenspace of `E₀` in `CompactAlbertAlgebra R` has rank `16`. -/
theorem finrank_peirceHalf_diagIdempotent_zero [StrongRankCondition R] :
    Module.finrank R (CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0)) =
      16 := by
  rw [(peirceHalfEquiv R).finrank_eq, Module.finrank_prod,
    CayleyDickson.finrank_eq, Quaternion.finrank_eq_four]

variable (R) in
/-- The Peirce `0`-eigenspace of `E₀` in `CompactAlbertAlgebra R` has rank `10`. -/
theorem finrank_peirceZero_diagIdempotent_zero [StrongRankCondition R] :
    Module.finrank R (CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0)) =
      10 := by
  rw [(peirceZeroEquiv R).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self, CayleyDickson.finrank_eq, Quaternion.finrank_eq_four]

variable (R) in
/-- The `9`-dimensional trace-zero Peirce `0`-subspace $J_0(E_0) \cap \ker T$. -/
def peirceZeroTraceZero : Submodule R (CompactAlbertAlgebra R) :=
  CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0) ⊓
    CompactAlbertAlgebra.traceZero R

/-- Definitional formula for `peirceZeroTraceZero`. -/
theorem peirceZeroTraceZero_def :
    peirceZeroTraceZero R =
      CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0) ⊓
        CompactAlbertAlgebra.traceZero R := by rfl

/-- Membership characterization for `peirceZeroTraceZero R`. -/
@[simp, grind =]
theorem mem_peirceZeroTraceZero_iff {X : CompactAlbertAlgebra R} :
    X ∈ peirceZeroTraceZero R ↔
      X.diag 0 = 0 ∧ X.diag 1 + X.diag 2 = 0 ∧ X.offDiag 1 = 0 ∧ X.offDiag 2 = 0 := by
  rw [peirceZeroTraceZero_def, Submodule.mem_inf, mem_peirceZero_diagIdempotent_zero_iff,
    CompactAlbertAlgebra.mem_traceZero, CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three]
  exact ⟨fun ⟨⟨h0, h1, h2⟩, htr⟩ ↦ ⟨h0, by simpa [h0] using htr, h1, h2⟩,
    fun ⟨h0, hsum, h1, h2⟩ ↦ ⟨⟨h0, h1, h2⟩, by simp [h0, hsum]⟩⟩

private def octOfFin9 (v : Fin 9 → R) : CayleyDickson ℍ[R] :=
  ⟨⟨v 1, v 2, v 3, v 4⟩, ⟨v 5, v 6, v 7, v 8⟩⟩

omit [Invertible (2 : R)] in
private lemma octOfFin9_add (u v : Fin 9 → R) :
    octOfFin9 (u + v) = octOfFin9 u + octOfFin9 v := by
  ext <;> rfl

omit [Invertible (2 : R)] in
private lemma octOfFin9_smul (r : R) (v : Fin 9 → R) :
    octOfFin9 (r • v) = r • octOfFin9 v := by
  ext <;> rfl

variable (R) in
/-- Coordinate isomorphism `(Fin 9 → R) ≃ₗ[R] peirceZeroTraceZero R`. -/
def fin9EquivPeirceZeroTraceZero : (Fin 9 → R) ≃ₗ[R] peirceZeroTraceZero R where
  toFun v :=
    ⟨⟨![0, v 0, -v 0], Pi.single 0 (octOfFin9 v)⟩,
      mem_peirceZeroTraceZero_iff.mpr ⟨rfl, by simp, by simp, by simp⟩⟩
  map_add' u v := Subtype.ext (CompactAlbertAlgebra.ext
    (funext fun i ↦ by fin_cases i <;> simp; abel)
    (funext fun i ↦ by fin_cases i <;> simp [octOfFin9_add]))
  map_smul' r v := Subtype.ext (CompactAlbertAlgebra.ext
    (funext fun i ↦ by fin_cases i <;> simp)
    (funext fun i ↦ by fin_cases i <;> simp [octOfFin9_smul]))
  invFun X :=
    ![X.1.diag 1, (X.1.offDiag 0).fst.re, (X.1.offDiag 0).fst.imI, (X.1.offDiag 0).fst.imJ,
      (X.1.offDiag 0).fst.imK, (X.1.offDiag 0).snd.re, (X.1.offDiag 0).snd.imI,
      (X.1.offDiag 0).snd.imJ, (X.1.offDiag 0).snd.imK]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv X := by
    obtain ⟨hd0, hsum, ho1, ho2⟩ := mem_peirceZeroTraceZero_iff.mp X.2
    have hd2 : X.1.diag 2 = -X.1.diag 1 := eq_neg_of_add_eq_zero_right hsum
    refine Subtype.ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · fin_cases i <;> simp [hd0, hd2]
    · fin_cases i
      · simp [octOfFin9]
      · simp [ho1]
      · simp [ho2]

@[simp] theorem coe_fin9EquivPeirceZeroTraceZero_diag (v : Fin 9 → R) :
    (fin9EquivPeirceZeroTraceZero R v : CompactAlbertAlgebra R).diag = ![0, v 0, -v 0] := by rfl

@[simp] theorem coe_fin9EquivPeirceZeroTraceZero_offDiag (v : Fin 9 → R) :
    (fin9EquivPeirceZeroTraceZero R v : CompactAlbertAlgebra R).offDiag =
      Pi.single 0 ⟨⟨v 1, v 2, v 3, v 4⟩, ⟨v 5, v 6, v 7, v 8⟩⟩ := by rfl

variable (R) in
/-- `peirceZeroTraceZero R` has rank `9`. -/
theorem finrank_peirceZeroTraceZero [StrongRankCondition R] :
    Module.finrank R (peirceZeroTraceZero R) = 9 := by
  rw [← (fin9EquivPeirceZeroTraceZero R).finrank_eq, Module.finrank_fin_fun]

omit [Invertible (2 : R)] in
private lemma quat_neg_re (q : ℍ[R]) : (-q).re = -q.re := rfl

omit [Invertible (2 : R)] in
private lemma quat_neg_imK (q : ℍ[R]) : (-q).imK = -q.imK := rfl

omit [Invertible (2 : R)] in
private lemma dotProduct_fin_nine (v w : Fin 9 → R) :
    v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 + v 4 * w 4 + v 5 * w 5 +
      v 6 * w 6 + v 7 * w 7 + v 8 * w 8 := by
  simp [dotProduct, Fin.sum_univ_succ]; ring

/-- The trace bilinear form on `peirceZeroTraceZero R` is twice the Euclidean dot product on
`Fin 9 → R`. -/
theorem traceBilin_fin9EquivPeirceZeroTraceZero (v w : Fin 9 → R) :
    CompactAlbertAlgebra.traceBilin R
        (fin9EquivPeirceZeroTraceZero R v : CompactAlbertAlgebra R)
        (fin9EquivPeirceZeroTraceZero R w : CompactAlbertAlgebra R) =
      2 * (v ⬝ᵥ w) := by
  simp [CompactAlbertAlgebra.traceBilin_apply, Fin.sum_univ_three, dotProduct_fin_nine]
  ring

/-- Jordan multiplication on `peirceZeroTraceZero R` obeys
$X \circ Y = (X \cdot Y)(1 - E_0)$. -/
theorem fin9EquivPeirceZeroTraceZero_mul (v w : Fin 9 → R) :
    (fin9EquivPeirceZeroTraceZero R v : CompactAlbertAlgebra R) *
        (fin9EquivPeirceZeroTraceZero R w : CompactAlbertAlgebra R) =
      (v ⬝ᵥ w) • (1 - CompactAlbertAlgebra.diagIdempotent R 0) := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i <;> simp [CompactAlbertAlgebra.mul_diag, dotProduct_fin_nine] <;> ring
  · fin_cases i <;> simp [CompactAlbertAlgebra.mul_offDiag]

end PeirceDecomposition

section PeirceInvolution

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The **Peirce involution** on `TauCeti.CompactAlbertAlgebra R` with respect to `E₀`: fixes
$J_1(E_0) \oplus J_0(E_0)$ and negates $J_{1/2}(E_0)$. -/
def peirceInvolution : CompactAlbertAlgebra R ≃+* CompactAlbertAlgebra R where
  toFun A := ⟨A.diag, fun i ↦ if i = 0 then A.offDiag 0 else -A.offDiag i⟩
  invFun A := ⟨A.diag, fun i ↦ if i = 0 then A.offDiag 0 else -A.offDiag i⟩
  left_inv A := CompactAlbertAlgebra.ext rfl (funext fun i ↦ by fin_cases i <;> simp)
  right_inv A := CompactAlbertAlgebra.ext rfl (funext fun i ↦ by fin_cases i <;> simp)
  map_add' A B :=
    CompactAlbertAlgebra.ext rfl (funext fun i ↦ by fin_cases i <;> simp <;> abel)
  map_mul' A B := by
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> simp [CompactAlbertAlgebra.mul_diag]
    · (fin_cases i <;> simp [CompactAlbertAlgebra.mul_offDiag]) <;> abel

variable {R}

/-- Definitional formula for `peirceInvolution`. -/
theorem peirceInvolution_def (A : CompactAlbertAlgebra R) :
    peirceInvolution R A = ⟨A.diag, fun i ↦ if i = 0 then A.offDiag 0 else -A.offDiag i⟩ := by rfl

@[simp, grind =] theorem peirceInvolution_diag (A : CompactAlbertAlgebra R) :
    (peirceInvolution R A).diag = A.diag := by rfl

@[simp, grind =] theorem peirceInvolution_offDiag (A : CompactAlbertAlgebra R) (i : Fin 3) :
    (peirceInvolution R A).offDiag i = if i = 0 then A.offDiag 0 else -A.offDiag i := by rfl

@[simp] theorem peirceInvolution_symm :
    (peirceInvolution R).symm = peirceInvolution R := by rfl

@[simp] theorem peirceInvolution_apply_apply (A : CompactAlbertAlgebra R) :
    peirceInvolution R (peirceInvolution R A) = A := (peirceInvolution R).left_inv A

@[simp, grind =] theorem peirceInvolution_smul (r : R) (A : CompactAlbertAlgebra R) :
    peirceInvolution R (r • A) = r • peirceInvolution R A :=
  CompactAlbertAlgebra.ext rfl (funext fun i ↦ by fin_cases i <;> simp)

variable (R) in
/-- `peirceInvolution R` bundled as an `R`-linear equivalence. -/
def peirceInvolutionLinearEquiv : CompactAlbertAlgebra R ≃ₗ[R] CompactAlbertAlgebra R :=
  (peirceInvolution R).toAddEquiv.toLinearEquiv (peirceInvolution_smul (R := R))

@[simp] theorem peirceInvolutionLinearEquiv_apply (A : CompactAlbertAlgebra R) :
    peirceInvolutionLinearEquiv R A = peirceInvolution R A := by rfl

@[simp] theorem peirceInvolutionLinearEquiv_symm :
    (peirceInvolutionLinearEquiv R).symm = peirceInvolutionLinearEquiv R := by rfl

theorem trace_peirceInvolution (A : CompactAlbertAlgebra R) :
    CompactAlbertAlgebra.trace (peirceInvolution R A) = CompactAlbertAlgebra.trace A := by
  simp [CompactAlbertAlgebra.trace_apply]

theorem traceBilin_peirceInvolution (A B : CompactAlbertAlgebra R) :
    CompactAlbertAlgebra.traceBilin R (peirceInvolution R A) (peirceInvolution R B) =
      CompactAlbertAlgebra.traceBilin R A B := by
  simp [CompactAlbertAlgebra.traceBilin_apply, Fin.sum_univ_three]

@[simp] theorem det_peirceInvolution (A : CompactAlbertAlgebra R) :
    (peirceInvolution R A).det = A.det := by
  simp [CompactAlbertAlgebra.det_def]

/-- The `+1`-eigenspace of `peirceInvolution R` is $J_1(E_0) \oplus J_0(E_0)$. -/
theorem peirceInvolution_eq_self_iff {A : CompactAlbertAlgebra R} :
    peirceInvolution R A = A ↔
      A ∈ CommJordan.peirceOne R (CompactAlbertAlgebra.diagIdempotent R 0) ⊔
        CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have kill (k : Fin 3) (hk : k ≠ 0) : A.offDiag k = 0 := by
      have h' := congrFun (congrArg CompactAlbertAlgebra.offDiag h) k
      simp only [peirceInvolution_offDiag, hk, ↓reduceIte] at h'
      exact (two_smul_eq_zero_iff (R := R)).mp
        (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h'.symm)
    rw [Submodule.mem_sup]
    refine ⟨A.diag 0 • CompactAlbertAlgebra.diagIdempotent R 0,
      mem_peirceOne_diagIdempotent_zero_iff.mpr ⟨by simp, by simp, funext fun _ ↦ by simp⟩,
      A - A.diag 0 • CompactAlbertAlgebra.diagIdempotent R 0,
      mem_peirceZero_diagIdempotent_zero_iff.mpr ⟨by simp,
        by simp [kill 1 (by decide)], by simp [kill 2 (by decide)]⟩,
      add_sub_cancel _ _⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h
    rw [mem_peirceOne_diagIdempotent_zero_iff] at hx
    rw [mem_peirceZero_diagIdempotent_zero_iff] at hy
    exact CompactAlbertAlgebra.ext rfl
      (funext fun i ↦ by fin_cases i <;> simp [hx.2.2, hy.2.1, hy.2.2])

/-- The `-1`-eigenspace of `peirceInvolution R` is $J_{1/2}(E_0)$. -/
theorem peirceInvolution_eq_neg_iff {A : CompactAlbertAlgebra R} :
    peirceInvolution R A = -A ↔
      A ∈ CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0) := by
  rw [mem_peirceHalf_diagIdempotent_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hd, ho0⟩ ↦ ?_⟩
  · refine ⟨(two_smul_eq_zero_iff (R := R)).mp ?_, (two_smul_eq_zero_iff (R := R)).mp ?_⟩
    · rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (congrArg CompactAlbertAlgebra.diag h)
    · rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr
        (by simpa using congrFun (congrArg CompactAlbertAlgebra.offDiag h) 0)
  · exact CompactAlbertAlgebra.ext (by simp [hd]) (funext fun i ↦ by fin_cases i <;> simp [ho0])

end PeirceInvolution

/-! ### 2. Symmetric pair `𝔣₄ = 𝔰𝔬(9) ⊕ Δ₁₆` on
`derivationLieAlgebra R (CompactAlbertAlgebra R)` -/

section DerivationProperties

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Every derivation of `CompactAlbertAlgebra R` annihilates the diagonal entries of `Eᵢ`. -/
theorem derivation_apply_diagIdempotent_diag_eq_zero
    (D : derivationLieAlgebra R (CompactAlbertAlgebra R)) (i : Fin 3) :
    ((D : Module.End R (CompactAlbertAlgebra R))
      (CompactAlbertAlgebra.diagIdempotent R i)).diag = 0 := by
  have h := derivationLieAlgebra.leibniz D
    (CompactAlbertAlgebra.diagIdempotent R i) (CompactAlbertAlgebra.diagIdempotent R i)
  rw [(isIdempotentElem_diagIdempotent i).eq,
    mul_comm ((D : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R i))] at h
  funext m
  have hm := congrArg (fun X : CompactAlbertAlgebra R ↦ X.diag m) h
  simp only [CompactAlbertAlgebra.add_diag, CompactAlbertAlgebra.mul_diag,
    CompactAlbertAlgebra.diagIdempotent_diag, CompactAlbertAlgebra.diagIdempotent_offDiag,
    Pi.add_apply, Pi.zero_apply, zero_mul, CayleyDickson.trace_apply, CayleyDickson.zero_fst,
    Quaternion.re_zero, mul_zero, add_zero] at hm
  simp only [Pi.zero_apply]
  rcases eq_or_ne m i with rfl | hmi
  · rw [Pi.single_eq_same, one_mul] at hm; linear_combination -hm
  · rw [Pi.single_eq_of_ne hmi, zero_mul, add_zero] at hm; exact hm

/-- Every derivation of `CompactAlbertAlgebra R` sends `Eᵢ` into $J_{1/2}(E_i)$. -/
theorem derivation_apply_diagIdempotent_mem_peirceHalf
    (D : derivationLieAlgebra R (CompactAlbertAlgebra R)) (i : Fin 3) :
    (D : Module.End R (CompactAlbertAlgebra R)) (CompactAlbertAlgebra.diagIdempotent R i) ∈
      CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R i) := by
  rw [CommJordan.mem_peirceHalf_iff]
  have h := derivationLieAlgebra.leibniz D
    (CompactAlbertAlgebra.diagIdempotent R i) (CompactAlbertAlgebra.diagIdempotent R i)
  rw [(isIdempotentElem_diagIdempotent i).eq,
    mul_comm ((D : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R i)), ← two_smul R] at h
  have h' := congrArg (⅟(2 : R) • ·) h
  simpa [smul_smul] using h'.symm

/-- Every derivation of `CompactAlbertAlgebra R` maps into `traceZero R`. -/
theorem trace_derivation_apply_eq_zero
    (D : derivationLieAlgebra R (CompactAlbertAlgebra R)) (A : CompactAlbertAlgebra R) :
    CompactAlbertAlgebra.trace ((D : Module.End R (CompactAlbertAlgebra R)) A) = 0 := by
  have hE : ∀ i : Fin 3, CompactAlbertAlgebra.trace
      ((D : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R i)) = 0 := fun i ↦ by
    simp [CompactAlbertAlgebra.trace_apply, derivation_apply_diagIdempotent_diag_eq_zero]
  have hF : ∀ (j : Fin 3) (a : CayleyDickson ℍ[R]), CompactAlbertAlgebra.trace
      ((D : Module.End R _) (CompactAlbertAlgebra.offDiagSingle j a)) = 0 := by
    intro j a
    have h1 : j + 1 ≠ j := TauCeti.add_one_ne_self (by omega) j
    have hne : j + 2 ≠ j := by
      rw [← TauCeti.add_one_add_one_fin_three j]; exact TauCeti.add_one_add_one_ne_self le_rfl j
    have h21 : j + 2 ≠ j + 1 := by
      rw [← TauCeti.add_one_add_one_fin_three j]
      exact TauCeti.add_one_ne_self (by omega) (j + 1)
    have hE' : CompactAlbertAlgebra.diagIdempotent R (j + 1) *
        CompactAlbertAlgebra.offDiagSingle j a =
        ⅟(2 : R) • CompactAlbertAlgebra.offDiagSingle j a := by
      rw [CompactAlbertAlgebra.diagIdempotent_mul_offDiagSingle, ite_eq_right h1]
    have h := derivationLieAlgebra.leibniz D
      (CompactAlbertAlgebra.diagIdempotent R (j + 1)) (CompactAlbertAlgebra.offDiagSingle j a)
    rw [hE', map_smul] at h
    set U := (D : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R (j + 1))
    set W := (D : Module.End R _) (CompactAlbertAlgebra.offDiagSingle j a)
    have diag_at (m : Fin 3) := congrArg (fun X : CompactAlbertAlgebra R ↦ X.diag m) h
    simp only [CompactAlbertAlgebra.smul_diag, Pi.smul_apply, smul_eq_mul,
      CompactAlbertAlgebra.add_diag, Pi.add_apply, CompactAlbertAlgebra.mul_diag,
      CompactAlbertAlgebra.offDiagSingle_diag, CompactAlbertAlgebra.offDiagSingle_offDiag,
      CompactAlbertAlgebra.diagIdempotent_diag, CompactAlbertAlgebra.diagIdempotent_offDiag,
      Pi.zero_apply, zero_mul] at diag_at
    have e0 := diag_at j
    have e1 := diag_at (j + 1)
    have e2 := diag_at (j + 2)
    simp only [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h1.symm,
      mul_zero, star_zero, map_zero, add_zero, zero_add] at e0
    simp only [TauCeti.add_one_add_one_fin_three j, TauCeti.add_one_add_two_fin_three j,
      Pi.single_eq_of_ne hne, Pi.single_eq_same, one_mul, star_zero, mul_zero, map_zero, add_zero,
      zero_add] at e1
    simp only [TauCeti.add_two_add_one_fin_three j, TauCeti.add_two_add_two_fin_three j,
      Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h21, Pi.single_eq_same, mul_zero, zero_mul,
      star_zero, map_zero, add_zero, zero_add] at e2
    have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self (2 : R)
    rw [CompactAlbertAlgebra.trace_apply, TauCeti.sum_fin_three_rotate _ j]
    linear_combination (2 : R) * e0 - (2 : R) * e1 + (2 : R) * e2 +
      (W.diag (j + 1) - W.diag (j + 2) - W.diag j) * h2
  rw [CompactAlbertAlgebra.eq_sum_smul_diagIdempotent_add_sum_offDiagSingle A]
  simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, hE, hF, mul_zero, add_zero]

/-- Every derivation of `CompactAlbertAlgebra R` is skew-adjoint with respect to `traceBilin R`. -/
theorem traceBilin_derivation_add_eq_zero
    (D : derivationLieAlgebra R (CompactAlbertAlgebra R)) (A B : CompactAlbertAlgebra R) :
    CompactAlbertAlgebra.traceBilin R ((D : Module.End R _) A) B +
      CompactAlbertAlgebra.traceBilin R A ((D : Module.End R _) B) = 0 := by
  rw [← CompactAlbertAlgebra.cubicTraceForm_eq_traceBilin,
    ← CompactAlbertAlgebra.cubicTraceForm_eq_traceBilin, ← CubicJordan.trace_mul_eq_traceForm,
    ← CubicJordan.trace_mul_eq_traceForm, CompactAlbertAlgebra.cubicTrace_eq_trace,
    CompactAlbertAlgebra.cubicTrace_eq_trace, ← map_add, ← derivationLieAlgebra.leibniz,
    trace_derivation_apply_eq_zero]

end DerivationProperties

section SymmetricPairF4

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- Conjugation by `peirceInvolution R` on `derivationLieAlgebra R (CompactAlbertAlgebra R)`. -/
def conjPeirceInvolution :
    derivationLieAlgebra R (CompactAlbertAlgebra R) ≃ₗ⁅R⁆
      derivationLieAlgebra R (CompactAlbertAlgebra R) :=
  TauCeti.derivationLieAlgebraCongr (peirceInvolutionLinearEquiv R)
    (fun x y ↦ (peirceInvolution R).map_mul x y)

variable {R}

@[simp, grind =] theorem conjPeirceInvolution_apply
    (D : derivationLieAlgebra R (CompactAlbertAlgebra R)) (X : CompactAlbertAlgebra R) :
    ((conjPeirceInvolution R D : derivationLieAlgebra R (CompactAlbertAlgebra R)) :
        Module.End R (CompactAlbertAlgebra R)) X =
      peirceInvolution R ((D : Module.End R _) (peirceInvolution R X)) := by
  have h := TauCeti.derivationLieAlgebraCongr_apply (peirceInvolutionLinearEquiv R)
    (fun x y ↦ (peirceInvolution R).map_mul x y) D X
  simpa [conjPeirceInvolution] using h

/-- `conjPeirceInvolution R` is an involutive Lie algebra automorphism. -/
theorem isInvolutive_conjPeirceInvolution : (conjPeirceInvolution R).IsInvolutive := fun D ↦
  derivationLieAlgebra.ext fun X ↦ by simp [conjPeirceInvolution_apply]

variable (R) in
/-- The `+1`-fixed Lie subalgebra $\mathfrak{k} \subseteq \mathrm{Der}(J)$ under
`conjPeirceInvolution R`, isomorphic to $\mathfrak{so}(9)$. -/
def fixedSubalgebraPeirce :
    LieSubalgebra R (derivationLieAlgebra R (CompactAlbertAlgebra R)) :=
  (conjPeirceInvolution R).toLieHom.fixedSubalgebra

variable (R) in
/-- The `-1`-anti-fixed submodule $\mathfrak{p} \subseteq \mathrm{Der}(J)$ under
`conjPeirceInvolution R`, isomorphic to the `16`-dimensional spinor space $J_{1/2}(E_0)$. -/
def antiFixedSubmodulePeirce :
    Submodule R (derivationLieAlgebra R (CompactAlbertAlgebra R)) :=
  (conjPeirceInvolution R).antiFixedSubmodule

private lemma derivation_eq_iff_end_apply
    {D E : derivationLieAlgebra R (CompactAlbertAlgebra R)} :
    D = E ↔ ∀ X : CompactAlbertAlgebra R, (D : Module.End R _) X = (E : Module.End R _) X :=
  ⟨fun h X ↦ by rw [h], fun h ↦ derivationLieAlgebra.ext h⟩

@[simp, grind =] theorem mem_fixedSubalgebraPeirce_iff
    {D : derivationLieAlgebra R (CompactAlbertAlgebra R)} :
    D ∈ fixedSubalgebraPeirce R ↔
      ∀ X : CompactAlbertAlgebra R,
        peirceInvolution R ((D : Module.End R _) (peirceInvolution R X)) =
          (D : Module.End R _) X := by
  simp [fixedSubalgebraPeirce, LieHom.mem_fixedSubalgebra, derivation_eq_iff_end_apply]

@[simp, grind =] theorem mem_antiFixedSubmodulePeirce_iff
    {D : derivationLieAlgebra R (CompactAlbertAlgebra R)} :
    D ∈ antiFixedSubmodulePeirce R ↔
      ∀ X : CompactAlbertAlgebra R,
        peirceInvolution R ((D : Module.End R _) (peirceInvolution R X)) =
          -((D : Module.End R _) X) := by
  simp [antiFixedSubmodulePeirce, LieEquiv.mem_antiFixedSubmodule_iff, derivation_eq_iff_end_apply]

variable (R) in
/-- Canonical symmetric pair decomposition $\mathrm{Der}_R(J) = \mathfrak{k} \oplus \mathfrak{p}$
induced by `conjPeirceInvolution R`. -/
theorem isSymmetricDecomposition_peirceInvolution :
    LieAlgebra.IsSymmetricDecomposition (fixedSubalgebraPeirce R) (antiFixedSubmodulePeirce R) :=
  (isInvolutive_conjPeirceInvolution (R := R)).isSymmetricDecomposition (isUnit_of_invertible 2)

/-- Every derivation in `fixedSubalgebraPeirce R` annihilates `E₀ = diagIdempotent R 0`. -/
theorem derivation_diagIdempotent_zero_eq_zero_of_mem_fixed
    {D : derivationLieAlgebra R (CompactAlbertAlgebra R)} (hD : D ∈ fixedSubalgebraPeirce R) :
    (D : Module.End R (CompactAlbertAlgebra R)) (CompactAlbertAlgebra.diagIdempotent R 0) = 0 := by
  have he0 : peirceInvolution R (CompactAlbertAlgebra.diagIdempotent R 0) =
      CompactAlbertAlgebra.diagIdempotent R 0 :=
    CompactAlbertAlgebra.ext rfl (funext fun i ↦ by fin_cases i <;> simp)
  have hfix := (mem_fixedSubalgebraPeirce_iff.mp hD) (CompactAlbertAlgebra.diagIdempotent R 0)
  rw [he0] at hfix
  have hneg := peirceInvolution_eq_neg_iff.mpr (derivation_apply_diagIdempotent_mem_peirceHalf D 0)
  rw [hfix] at hneg
  exact (two_smul_eq_zero_iff (R := R)).mp
    (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg)

/-- Every derivation killing `E₀` preserves `peirceZeroTraceZero R`. -/
theorem derivation_mem_peirceZeroTraceZero_of_apply_diagIdempotent_eq_zero
    {D : derivationLieAlgebra R (CompactAlbertAlgebra R)}
    (h0 : (D : Module.End R (CompactAlbertAlgebra R))
      (CompactAlbertAlgebra.diagIdempotent R 0) = 0)
    {X : CompactAlbertAlgebra R} (hX : X ∈ peirceZeroTraceZero R) :
    (D : Module.End R (CompactAlbertAlgebra R)) X ∈ peirceZeroTraceZero R := by
  rw [peirceZeroTraceZero_def, Submodule.mem_inf] at hX ⊢
  refine ⟨(CommJordan.mem_peirceZero_iff R).mpr ?_,
    CompactAlbertAlgebra.mem_traceZero.mpr (trace_derivation_apply_eq_zero D X)⟩
  have hl := derivationLieAlgebra.leibniz D (CompactAlbertAlgebra.diagIdempotent R 0) X
  rw [(CommJordan.mem_peirceZero_iff R).mp hX.1, map_zero, h0, zero_mul, zero_add] at hl
  exact hl.symm

/-- Every derivation in `fixedSubalgebraPeirce R` stabilizes `peirceZeroTraceZero R`. -/
theorem derivation_mem_peirceZeroTraceZero_of_mem_fixed
    {D : derivationLieAlgebra R (CompactAlbertAlgebra R)} (hD : D ∈ fixedSubalgebraPeirce R)
    {X : CompactAlbertAlgebra R} (hX : X ∈ peirceZeroTraceZero R) :
    (D : Module.End R (CompactAlbertAlgebra R)) X ∈ peirceZeroTraceZero R :=
  derivation_mem_peirceZeroTraceZero_of_apply_diagIdempotent_eq_zero
    (derivation_diagIdempotent_zero_eq_zero_of_mem_fixed hD) hX

/-- Every derivation in `fixedSubalgebraPeirce R` stabilizes `peirceHalf R (diagIdempotent R 0)`. -/
theorem derivation_mem_peirceHalf_of_mem_fixed
    {D : derivationLieAlgebra R (CompactAlbertAlgebra R)} (hD : D ∈ fixedSubalgebraPeirce R)
    {X : CompactAlbertAlgebra R}
    (hX : X ∈ CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0)) :
    (D : Module.End R (CompactAlbertAlgebra R)) X ∈
      CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0) := by
  rw [← peirceInvolution_eq_neg_iff] at hX ⊢
  have hfix := (mem_fixedSubalgebraPeirce_iff.mp hD) X
  rw [hX, map_neg, map_neg, neg_eq_iff_eq_neg] at hfix
  exact hfix

private def fixedToFin9End (D : fixedSubalgebraPeirce R) : Module.End R (Fin 9 → R) where
  toFun v := (fin9EquivPeirceZeroTraceZero R).symm
    ⟨(D.1 : Module.End R _) (fin9EquivPeirceZeroTraceZero R v : CompactAlbertAlgebra R),
      derivation_mem_peirceZeroTraceZero_of_mem_fixed D.2 (fin9EquivPeirceZeroTraceZero R v).2⟩
  map_add' u v := by
    rw [← map_add (fin9EquivPeirceZeroTraceZero R).symm]
    congr 1; apply Subtype.ext; simp
  map_smul' r v := by
    rw [← map_smul (fin9EquivPeirceZeroTraceZero R).symm]
    congr 1; apply Subtype.ext; simp

private lemma val_fixedToFin9End (D : fixedSubalgebraPeirce R) (v : Fin 9 → R) :
    (fin9EquivPeirceZeroTraceZero R (fixedToFin9End D v) : CompactAlbertAlgebra R) =
      (D.1 : Module.End R _) (fin9EquivPeirceZeroTraceZero R v : CompactAlbertAlgebra R) :=
  congrArg Subtype.val ((fin9EquivPeirceZeroTraceZero R).apply_symm_apply _)

private lemma fixedToFin9End_add (D E : fixedSubalgebraPeirce R) (v : Fin 9 → R) :
    fixedToFin9End (D + E) v = fixedToFin9End D v + fixedToFin9End E v := by
  apply (fin9EquivPeirceZeroTraceZero R).injective; apply Subtype.ext
  simp [val_fixedToFin9End]

private lemma fixedToFin9End_smul (r : R) (D : fixedSubalgebraPeirce R) (v : Fin 9 → R) :
    fixedToFin9End (r • D) v = r • fixedToFin9End D v := by
  apply (fin9EquivPeirceZeroTraceZero R).injective; apply Subtype.ext
  simp [val_fixedToFin9End]

private lemma fixedToFin9End_lie (D E : fixedSubalgebraPeirce R) (v : Fin 9 → R) :
    fixedToFin9End ⁅D, E⁆ v =
      fixedToFin9End D (fixedToFin9End E v) - fixedToFin9End E (fixedToFin9End D v) := by
  apply (fin9EquivPeirceZeroTraceZero R).injective; apply Subtype.ext
  simp only [map_sub, AddSubgroupClass.coe_sub, val_fixedToFin9End,
    LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]

private lemma fixedToFin9End_dot_skew (D : fixedSubalgebraPeirce R) (v w : Fin 9 → R) :
    fixedToFin9End D v ⬝ᵥ w + v ⬝ᵥ fixedToFin9End D w = 0 := by
  have hskew := traceBilin_derivation_add_eq_zero D.1
    (fin9EquivPeirceZeroTraceZero R v : CompactAlbertAlgebra R)
    (fin9EquivPeirceZeroTraceZero R w : CompactAlbertAlgebra R)
  rw [← val_fixedToFin9End D v, ← val_fixedToFin9End D w,
    traceBilin_fin9EquivPeirceZeroTraceZero, traceBilin_fin9EquivPeirceZeroTraceZero,
    ← mul_add] at hskew
  have h2 := congrArg (⅟(2 : R) * ·) hskew
  rwa [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h2

omit [Invertible (2 : R)] in
private lemma end_fin9_apply_eq_sum (f : Module.End R (Fin 9 → R)) (v : Fin 9 → R) (i : Fin 9) :
    f v i = ∑ k : Fin 9, v k * f (Pi.single k 1) i := by
  have hv : v = ∑ k : Fin 9, v k • Pi.single k (1 : R) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [smul_eq_mul]

private def fixedToSoNineFun (D : fixedSubalgebraPeirce R) :
    LieAlgebra.Orthogonal.so (Fin 9) R :=
  ⟨Matrix.of fun i j ↦ fixedToFin9End D (Pi.single j 1) i, by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    have h := fixedToFin9End_dot_skew D (Pi.single i 1) (Pi.single j 1)
    simp only [dotProduct_single, mul_one, single_dotProduct, one_mul] at h
    exact eq_neg_iff_add_eq_zero.mpr h⟩

private lemma coe_fixedToSoNineFun (D : fixedSubalgebraPeirce R) (i j : Fin 9) :
    (fixedToSoNineFun D : Matrix (Fin 9) (Fin 9) R) i j =
      fixedToFin9End D (Pi.single j 1) i := rfl

variable (R) in
/-- Lie algebra homomorphism `fixedSubalgebraPeirce R →ₗ⁅R⁆ so (Fin 9) R` given by the action
on `peirceZeroTraceZero R ≃ₗ[R] (Fin 9 → R)`. -/
def fixedToSoNine : fixedSubalgebraPeirce R →ₗ⁅R⁆ LieAlgebra.Orthogonal.so (Fin 9) R where
  toFun := fixedToSoNineFun
  map_add' D E := Subtype.ext <| by
    ext i j; simp [coe_fixedToSoNineFun, fixedToFin9End_add]
  map_smul' r D := Subtype.ext <| by
    ext i j; simp [coe_fixedToSoNineFun, fixedToFin9End_smul]
  map_lie' {D E} := Subtype.ext <| by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, coe_fixedToSoNineFun]
    have hcomp (A B : fixedSubalgebraPeirce R) :
        fixedToFin9End A (fixedToFin9End B (Pi.single j 1)) i =
          ∑ k : Fin 9, fixedToFin9End A (Pi.single k 1) i * fixedToFin9End B (Pi.single j 1) k := by
      rw [end_fin9_apply_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [← hcomp D E, ← hcomp E D, ← Pi.sub_apply, ← fixedToFin9End_lie]

@[simp] theorem coe_fixedToSoNine_apply (D : fixedSubalgebraPeirce R) (i j : Fin 9) :
    (fixedToSoNine R D : Matrix (Fin 9) (Fin 9) R) i j =
      ((fin9EquivPeirceZeroTraceZero R).symm
        ⟨(D.1 : Module.End R _)
            (fin9EquivPeirceZeroTraceZero R (Pi.single j 1) : CompactAlbertAlgebra R),
          derivation_mem_peirceZeroTraceZero_of_mem_fixed D.2
            (fin9EquivPeirceZeroTraceZero R (Pi.single j 1)).2⟩) i := by rfl

private lemma quat_comm_ij_eq_pure (q : ℍ[R])
    (hi : (⟨0, 1, 0, 0⟩ : ℍ[R]) * q = q * ⟨0, 1, 0, 0⟩)
    (hj : (⟨0, 0, 1, 0⟩ : ℍ[R]) * q = q * ⟨0, 0, 1, 0⟩) :
    q = ⟨q.re, 0, 0, 0⟩ := by
  have hi_k := congrArg QuaternionAlgebra.imK hi
  have hi_j := congrArg QuaternionAlgebra.imJ hi
  have hj_k := congrArg QuaternionAlgebra.imK hj
  simp only [Quaternion.imK_mul, Quaternion.imJ_mul] at hi_k hi_j hj_k
  have h2J : (2 : R) * q.imJ = 0 := by linear_combination hi_k
  have h2K : (2 : R) * q.imK = 0 := by linear_combination -hi_j
  have h2I : (2 : R) * q.imI = 0 := by linear_combination -hj_k
  ext <;> simp [two_mul_eq_zero_iff.mp h2I, two_mul_eq_zero_iff.mp h2J,
    two_mul_eq_zero_iff.mp h2K]

private lemma cayleyDickson_middle_nucleus_eq_smul_one {c : CayleyDickson ℍ[R]}
    (hc : ∀ x y : CayleyDickson ℍ[R], x * c * y = x * (c * y)) : ∃ r : R, c = r • 1 := by
  have h_comm (q : ℍ[R]) : star c.fst * star q = star q * star c.fst := by
    simpa [CayleyDickson.mul_fst, CayleyDickson.mul_snd] using
      congrArg CayleyDickson.snd (hc ⟨0, 1⟩ ⟨q, 0⟩)
  have h_fst_star := quat_comm_ij_eq_pure (star c.fst)
    (by simpa using (h_comm ⟨0, -1, 0, 0⟩).symm)
    (by simpa using (h_comm ⟨0, 0, -1, 0⟩).symm)
  have h_fst : c.fst = ⟨c.fst.re, 0, 0, 0⟩ := by
    have h' := congrArg star h_fst_star; simpa using h'
  have hc2_comm (q : ℍ[R]) : star c.snd * q = q * star c.snd := by
    simpa [CayleyDickson.mul_fst, CayleyDickson.mul_snd] using
      congrArg CayleyDickson.fst (hc ⟨0, 1⟩ ⟨q, 0⟩)
  have h_snd_star := quat_comm_ij_eq_pure (star c.snd)
    (hc2_comm ⟨0, 1, 0, 0⟩).symm (hc2_comm ⟨0, 0, 1, 0⟩).symm
  have h_snd : c.snd = ⟨c.snd.re, 0, 0, 0⟩ := by
    have h' := congrArg star h_snd_star; simpa using h'
  have h' := congrArg QuaternionAlgebra.imK
    (congrArg CayleyDickson.fst (hc ⟨⟨0, 1, 0, 0⟩, 0⟩ ⟨0, ⟨0, 0, 1, 0⟩⟩))
  simp only [CayleyDickson.mul_fst, CayleyDickson.mul_snd, mul_zero, zero_mul, sub_zero,
    zero_sub, add_zero] at h'
  rw [h_snd] at h'
  simp only [mul_neg, quat_neg_imK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] at h'
  have h2 : (2 : R) * c.snd.re = 0 := by linear_combination -h'
  have hr : c.snd.re = 0 := two_mul_eq_zero_iff.mp h2
  refine ⟨c.fst.re, CayleyDickson.ext ?_ ?_⟩
  · rw [h_fst]; ext <;> simp [smul_eq_mul]
  · rw [h_snd, hr]; ext <;> simp

private lemma diagIdempotent_mul_offDiag (j k : Fin 3) (X : CompactAlbertAlgebra R) :
    (CompactAlbertAlgebra.diagIdempotent R j * X).offDiag k =
      if k = j then 0 else ⅟(2 : R) • X.offDiag k := by
  fin_cases j <;> fin_cases k <;> simp [CompactAlbertAlgebra.mul_offDiag]

private lemma eq_zero_of_kill_frame_and_slot_zero
    {D : derivationLieAlgebra R (CompactAlbertAlgebra R)}
    (hE : ∀ i : Fin 3, (D : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R i) = 0)
    (hF0 : ∀ a : CayleyDickson ℍ[R],
      (D : Module.End R _) (CompactAlbertAlgebra.offDiagSingle 0 a) = 0) : D = 0 := by
  have hslot (j : Fin 3) (a : CayleyDickson ℍ[R]) :
      (D : Module.End R _) (CompactAlbertAlgebra.offDiagSingle j a) =
        CompactAlbertAlgebra.offDiagSingle j
          (((D : Module.End R _) (CompactAlbertAlgebra.offDiagSingle j a)).offDiag j) := by
    set X := (D : Module.End R _) (CompactAlbertAlgebra.offDiagSingle j a)
    have hX (i : Fin 3) : CompactAlbertAlgebra.diagIdempotent R i * X =
        if i = j then 0 else ⅟(2 : R) • X := by
      have h := derivationLieAlgebra.leibniz D
        (CompactAlbertAlgebra.diagIdempotent R i) (CompactAlbertAlgebra.offDiagSingle j a)
      rw [hE, zero_mul, zero_add, CompactAlbertAlgebra.diagIdempotent_mul_offDiagSingle] at h
      split_ifs at h ⊢ with hij
      · rw [← h, map_zero]
      · rw [← h, map_smul]
    refine CompactAlbertAlgebra.ext (funext fun m ↦ ?_) (funext fun k ↦ ?_)
    · have hm := congrArg (fun Y : CompactAlbertAlgebra R ↦ Y.diag m) (hX m)
      have hdm : (CompactAlbertAlgebra.diagIdempotent R m * X).diag m = X.diag m := by
        simp [CompactAlbertAlgebra.mul_diag]
      rw [hdm] at hm
      simp only [CompactAlbertAlgebra.offDiagSingle_diag, Pi.zero_apply]
      split_ifs at hm with hmj
      · exact hm
      · rw [CompactAlbertAlgebra.smul_diag, Pi.smul_apply, smul_eq_mul] at hm
        linear_combination (2 : R) * hm + X.diag m * invOf_mul_self' (2 : R)
    · rcases eq_or_ne k j with rfl | hkj
      · simp
      · have hkj' : (CompactAlbertAlgebra.diagIdempotent R j * X).offDiag k =
            ⅟(2 : R) • X.offDiag k := by
          rw [diagIdempotent_mul_offDiag, ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
        have hk : ⅟(2 : R) • X.offDiag k = 0 := by
          simpa [hkj'] using congrArg (fun Y : CompactAlbertAlgebra R ↦ Y.offDiag k) (hX j)
        simp [CompactAlbertAlgebra.offDiagSingle_offDiag, Pi.single_eq_of_ne hkj,
          invOf_two_smul_eq_zero_iff.mp hk]
  let slot (j : Fin 3) : CayleyDickson ℍ[R] →ₗ[R] CayleyDickson ℍ[R] :=
    { toFun := fun a ↦ ((D : Module.End R _) (CompactAlbertAlgebra.offDiagSingle j a)).offDiag j
      map_add' := fun a b ↦ by simp [CompactAlbertAlgebra.offDiagSingle_add]
      map_smul' := fun r a ↦ by simp [CompactAlbertAlgebra.offDiagSingle_smul] }
  have htri (i : Fin 3) (x y : CayleyDickson ℍ[R]) :
      slot (i + 2) (star (x * y)) = star (slot i x * y + x * slot (i + 1) y) := by
    have h := derivationLieAlgebra.leibniz D
      (CompactAlbertAlgebra.offDiagSingle i x) (CompactAlbertAlgebra.offDiagSingle (i + 1) y)
    rw [hslot i x, hslot (i + 1) y] at h
    simp only [CompactAlbertAlgebra.offDiagSingle_mul_offDiagSingle_add_one, map_smul] at h
    rw [hslot (i + 2)] at h
    have h' := congrArg (fun Y : CompactAlbertAlgebra R ↦ (2 : R) • Y.offDiag (i + 2)) h
    simpa [slot, smul_smul] using h'
  have hs0 : slot 0 = 0 := LinearMap.ext fun a ↦ by simp [slot, hF0 a]
  have r0 (x y : CayleyDickson ℍ[R]) : slot 1 x * y + x * slot 2 y = 0 := by
    have h := htri 1 x y; simp only [Fin.reduceAdd, hs0, LinearMap.zero_apply] at h
    simpa using congrArg star h.symm
  set c := slot 1 1 with hc_def
  have hf2 (y : CayleyDickson ℍ[R]) : slot 2 y = -(c * y) := by
    simpa [eq_neg_iff_add_eq_zero, add_comm] using r0 1 y
  have hf1 (x : CayleyDickson ℍ[R]) : slot 1 x = x * c := by
    have h := r0 x 1; rwa [mul_one, hf2, mul_one, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  obtain ⟨r, hr⟩ := cayleyDickson_middle_nucleus_eq_smul_one fun x y ↦ by
    have h := r0 x y; rwa [hf1, hf2, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  have hc0 : r = 0 := by
    have h := htri 2 1 1
    simp only [Fin.isValue, Fin.reduceAdd, mul_one, star_one, ← hc_def, hr, hf2, hs0,
      LinearMap.zero_apply, mul_zero, add_zero, star_neg, CayleyDickson.star_smul] at h
    have ha := congrArg (fun z : CayleyDickson ℍ[R] ↦ z.fst.re) h
    simp only [CayleyDickson.smul_fst, CayleyDickson.one_fst, CayleyDickson.neg_fst,
      quat_neg_re, Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one] at ha
    exact two_mul_eq_zero_iff.mp (by linear_combination ha)
  have hF (j : Fin 3) (a : CayleyDickson ℍ[R]) :
      (D : Module.End R _) (CompactAlbertAlgebra.offDiagSingle j a) = 0 := by
    rw [hslot j a]
    have hsj : slot j a = 0 := by
      fin_cases j <;> simp [hs0, hf1, hf2, hr, hc0]
    change CompactAlbertAlgebra.offDiagSingle j (slot j a) = 0
    rw [hsj, CompactAlbertAlgebra.offDiagSingle_zero]
  refine derivationLieAlgebra.ext fun A ↦ ?_
  rw [CompactAlbertAlgebra.eq_sum_smul_diagIdempotent_add_sum_offDiagSingle A]
  simp [Fin.sum_univ_three, hE, hF]

/-- `fixedToSoNine R` is injective over every commutative ring `R` with `Invertible (2 : R)`. -/
theorem fixedToSoNine_injective : Function.Injective (fixedToSoNine R) := by
  rw [← (fixedToSoNine R).coe_toLinearMap, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  have hD' : fixedToSoNine R D = 0 := hD
  have hkill9 : ∀ X ∈ peirceZeroTraceZero R,
      (D.1 : Module.End R (CompactAlbertAlgebra R)) X = 0 := by
    intro X hX
    set v := (fin9EquivPeirceZeroTraceZero R).symm ⟨X, hX⟩
    have hXv : X = (fin9EquivPeirceZeroTraceZero R v : CompactAlbertAlgebra R) :=
      (congrArg Subtype.val ((fin9EquivPeirceZeroTraceZero R).apply_symm_apply ⟨X, hX⟩)).symm
    have hcol (j : Fin 9) : (D.1 : Module.End R _)
        (fin9EquivPeirceZeroTraceZero R (Pi.single j 1) : CompactAlbertAlgebra R) = 0 := by
      have hs : fixedToFin9End D (Pi.single j 1) = 0 := funext fun i ↦ by
        have hij : (fixedToSoNine R D : Matrix (Fin 9) (Fin 9) R) i j = 0 := by rw [hD']; rfl
        exact hij
      rw [← val_fixedToFin9End D (Pi.single j 1), hs, map_zero, ZeroMemClass.coe_zero]
    have hv : v = ∑ j : Fin 9, v j • Pi.single j (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hXv, hv, map_sum, Submodule.coe_sum, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul, SetLike.val_smul, map_smul, hcol j, smul_zero]
  have hE0 := derivation_diagIdempotent_zero_eq_zero_of_mem_fixed D.2
  have h12 : (D.1 : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R 1 +
      CompactAlbertAlgebra.diagIdempotent R 2) = 0 := by
    have h := CompactAlbertAlgebra.sum_diagIdempotent (R := R)
    rw [Fin.sum_univ_three] at h
    have hsum : CompactAlbertAlgebra.diagIdempotent R 1 + CompactAlbertAlgebra.diagIdempotent R 2 =
        1 - CompactAlbertAlgebra.diagIdempotent R 0 := by rw [← h]; abel
    rw [hsum, map_sub, derivationLieAlgebra.apply_one_eq_zero, hE0, sub_zero]
  have hE1sub2 : (D.1 : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R 1 -
      CompactAlbertAlgebra.diagIdempotent R 2) = 0 :=
    hkill9 _ (mem_peirceZeroTraceZero_iff.mpr ⟨by simp, by simp, by simp, by simp⟩)
  have hE1 : (D.1 : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R 1) = 0 := by
    apply (two_smul_eq_zero_iff (R := R)).mp
    have h2 := congrArg₂ (· + ·) h12 hE1sub2
    rw [← map_add, show _ + _ = (2 : R) • CompactAlbertAlgebra.diagIdempotent R 1 by
      rw [two_smul]; abel, map_smul, add_zero] at h2
    exact h2
  have hE2 : (D.1 : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R 2) = 0 := by
    rw [map_add, hE1, zero_add] at h12; exact h12
  exact Subtype.ext (eq_zero_of_kill_frame_and_slot_zero
    (fun i ↦ by fin_cases i <;> [exact hE0; exact hE1; exact hE2])
    (fun a ↦ hkill9 _ (mem_peirceZeroTraceZero_iff.mpr ⟨by simp, by simp, by simp, by simp⟩)))

private lemma jordanInnerDerivation_peirceZero_mem_fixed {A B : CompactAlbertAlgebra R}
    (hA : A ∈ CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0))
    (hB : B ∈ CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0)) :
    jordanInnerDerivation R A B ∈ fixedSubalgebraPeirce R := by
  rw [mem_fixedSubalgebraPeirce_iff]
  have hpA : peirceInvolution R A = A :=
    peirceInvolution_eq_self_iff.mpr (Submodule.mem_sup_right hA)
  have hpB : peirceInvolution R B = B :=
    peirceInvolution_eq_self_iff.mpr (Submodule.mem_sup_right hB)
  intro X; simp [TauCeti.jordanInnerDerivation_apply, hpA, hpB]

private lemma fixedToSoNine_jordanInnerDerivation_single (i j : Fin 9) :
    fixedToSoNine R
      ⟨jordanInnerDerivation R
          (fin9EquivPeirceZeroTraceZero R (Pi.single i 1) : CompactAlbertAlgebra R)
          (fin9EquivPeirceZeroTraceZero R (Pi.single j 1) : CompactAlbertAlgebra R),
        jordanInnerDerivation_peirceZero_mem_fixed
          (Submodule.mem_inf.mp (fin9EquivPeirceZeroTraceZero R (Pi.single i 1)).2).1
          (Submodule.mem_inf.mp (fin9EquivPeirceZeroTraceZero R (Pi.single j 1)).2).1⟩ =
      PaperLib.LieAlgebra.Orthogonal.skewSingle i j := by
  apply Subtype.ext; ext a b
  rw [coe_fixedToSoNine_apply, PaperLib.LieAlgebra.Orthogonal.skewSingle_apply]
  set ei := fin9EquivPeirceZeroTraceZero R (Pi.single i (1 : R))
  set ej := fin9EquivPeirceZeroTraceZero R (Pi.single j (1 : R))
  set eb := fin9EquivPeirceZeroTraceZero R (Pi.single b (1 : R))
  have hmul (x : peirceZeroTraceZero R) :
      x.1 * (1 - CompactAlbertAlgebra.diagIdempotent R 0) = x.1 := by
    have h0 := (CommJordan.mem_peirceZero_iff R).mp (Submodule.mem_inf.mp x.2).1
    rw [mul_sub, mul_one, mul_comm, h0, sub_zero]
  have hact : (jordanInnerDerivation R ei.1 ej.1 : Module.End R _) eb.1 =
      (fin9EquivPeirceZeroTraceZero R
        ((Pi.single j (1 : R) ⬝ᵥ Pi.single b (1 : R)) • Pi.single i (1 : R) -
          (Pi.single i (1 : R) ⬝ᵥ Pi.single b (1 : R)) • Pi.single j (1 : R)) :
        CompactAlbertAlgebra R) := by
    rw [TauCeti.jordanInnerDerivation_apply, mul_comm ej.1 eb.1, fin9EquivPeirceZeroTraceZero_mul,
      mul_comm ei.1 eb.1, fin9EquivPeirceZeroTraceZero_mul, mul_smul_comm, mul_smul_comm,
      hmul ei, hmul ej]
    simp only [ei, ej, map_sub, map_smul, SetLike.val_smul, AddSubgroupClass.coe_sub,
      dotProduct_single, mul_one, Pi.single_apply]
    by_cases hjb : j = b <;> by_cases hib : i = b <;> simp [hjb, hib, eq_comm]
  have hsub : (⟨(jordanInnerDerivation R ei.1 ej.1 : Module.End R _) eb.1,
        derivation_mem_peirceZeroTraceZero_of_mem_fixed
          (jordanInnerDerivation_peirceZero_mem_fixed
            (Submodule.mem_inf.mp ei.2).1 (Submodule.mem_inf.mp ej.2).1) eb.2⟩ :
      peirceZeroTraceZero R) = fin9EquivPeirceZeroTraceZero R _ := Subtype.ext hact
  rw [hsub, (fin9EquivPeirceZeroTraceZero R).symm_apply_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one, Pi.single_apply]
  by_cases hai : a = i <;> by_cases hbj : b = j <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hij : i = j <;> simp [hai, hbj, haj, hbi, hij]

/-- `fixedToSoNine R` is surjective over every commutative ring `R` with `Invertible (2 : R)`. -/
theorem fixedToSoNine_surjective : Function.Surjective (fixedToSoNine R) := by
  rw [← (fixedToSoNine R).coe_toLinearMap, ← LinearMap.range_eq_top, eq_top_iff]
  have h2 : IsUnit (2 : R) := isUnit_of_invertible 2
  rw [← (PaperLib.LieAlgebra.Orthogonal.soBasis (n := Fin 9) (R := R) h2).span_eq,
    Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  rw [PaperLib.LieAlgebra.Orthogonal.soBasis_apply, SetLike.mem_coe, LinearMap.mem_range]
  exact ⟨_, fixedToSoNine_jordanInnerDerivation_single p.1.1 p.1.2⟩

variable (R) in
/-- **The `+1`-fixed subalgebra $\mathfrak{k}$ of `Der(CompactAlbertAlgebra R)` is canonically
isomorphic to $\mathfrak{so}(9, R)$**. -/
noncomputable def fixedPeirceEquivSoNine :
    fixedSubalgebraPeirce R ≃ₗ⁅R⁆ LieAlgebra.Orthogonal.so (Fin 9) R :=
  LieEquiv.ofBijective (fixedToSoNine R) ⟨fixedToSoNine_injective, fixedToSoNine_surjective⟩

@[simp] theorem coe_fixedPeirceEquivSoNine (D : fixedSubalgebraPeirce R) :
    fixedPeirceEquivSoNine R D = fixedToSoNine R D := by rfl

variable (R) in
/-- The `+1`-fixed subalgebra `fixedSubalgebraPeirce R` ($\simeq \mathfrak{so}(9, R)$) has rank
`36`. -/
theorem finrank_fixedSubalgebraPeirce [StrongRankCondition R] :
    Module.finrank R (fixedSubalgebraPeirce R) = 36 := by
  have : Nontrivial R := inferInstance
  rw [(fixedPeirceEquivSoNine R).toLinearEquiv.finrank_eq,
    PaperLib.LieAlgebra.Orthogonal.finrank_so_of_isUnit_two (isUnit_of_invertible 2),
    Fintype.card_fin]
  decide

/-! #### Analysis of the `-1`-eigenspace `𝔭` (`16`-dimensional spinor module `Δ₁₆`) -/

variable (R) in
/-- Evaluation at `E₀ = diagIdempotent R 0` mapping `antiFixedSubmodulePeirce R` into
$J_{1/2}(E_0)$. -/
def antiFixedEvalIdempotent :
    antiFixedSubmodulePeirce R →ₗ[R]
      CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0) where
  toFun D := ⟨(D.1 : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R 0),
    derivation_apply_diagIdempotent_mem_peirceHalf D.1 0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_antiFixedEvalIdempotent_apply (D : antiFixedSubmodulePeirce R) :
    (antiFixedEvalIdempotent R D : CompactAlbertAlgebra R) =
      (D.1 : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R 0) := by rfl

/-- `antiFixedEvalIdempotent R` is injective over every commutative ring `R` with
`Invertible (2 : R)`. -/
theorem antiFixedEvalIdempotent_injective : Function.Injective (antiFixedEvalIdempotent R) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  have hE0 : (D.1 : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R 0) = 0 :=
    congrArg Subtype.val hD
  have hkill0 {X : CompactAlbertAlgebra R}
      (hX : X ∈ CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0)) :
      (D.1 : Module.End R _) X = 0 := by
    have hz : (D.1 : Module.End R _) X ∈
        CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0) := by
      rw [CommJordan.mem_peirceZero_iff]
      have hl := derivationLieAlgebra.leibniz D.1 (CompactAlbertAlgebra.diagIdempotent R 0) X
      rw [(CommJordan.mem_peirceZero_iff R).mp hX, map_zero, hE0, zero_mul, zero_add] at hl
      exact hl.symm
    have hhalf : (D.1 : Module.End R _) X ∈
        CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0) := by
      rw [← peirceInvolution_eq_neg_iff]
      have hanti := (mem_antiFixedSubmodulePeirce_iff.mp D.2) X
      rwa [peirceInvolution_eq_self_iff.mpr (Submodule.mem_sup_right hX)] at hanti
    exact (Submodule.disjoint_def.mp (CommJordan.disjoint_peirceHalf_peirceZero R
      (CompactAlbertAlgebra.diagIdempotent R 0))) _ hhalf hz
  have hz1 : CompactAlbertAlgebra.diagIdempotent R 1 ∈
      CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0) :=
    mem_peirceZero_diagIdempotent_zero_iff.mpr ⟨by simp, by simp, by simp⟩
  have hz2 : CompactAlbertAlgebra.diagIdempotent R 2 ∈
      CommJordan.peirceZero R (CompactAlbertAlgebra.diagIdempotent R 0) :=
    mem_peirceZero_diagIdempotent_zero_iff.mpr ⟨by simp, by simp, by simp⟩
  exact Subtype.ext (eq_zero_of_kill_frame_and_slot_zero
    (fun i ↦ by fin_cases i <;> [exact hE0; exact hkill0 hz1; exact hkill0 hz2])
    (fun a ↦ hkill0 (mem_peirceZero_diagIdempotent_zero_iff.mpr ⟨by simp, by simp, by simp⟩)))

private lemma jordanInnerDerivation_peirceHalf_mem_antiFixed {X : CompactAlbertAlgebra R}
    (hX : X ∈ CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0)) :
    jordanInnerDerivation R X (CompactAlbertAlgebra.diagIdempotent R 0) ∈
      antiFixedSubmodulePeirce R := by
  rw [mem_antiFixedSubmodulePeirce_iff]
  have hpX : peirceInvolution R X = -X := peirceInvolution_eq_neg_iff.mpr hX
  have hpE : peirceInvolution R (CompactAlbertAlgebra.diagIdempotent R 0) =
      CompactAlbertAlgebra.diagIdempotent R 0 :=
    peirceInvolution_eq_self_iff.mpr (Submodule.mem_sup_left
      (mem_peirceOne_diagIdempotent_zero_iff.mpr ⟨by simp, by simp, by simp⟩))
  intro A; simp [TauCeti.jordanInnerDerivation_apply, hpX, hpE]; abel

private lemma four_jordanInnerDerivation_apply_diagIdempotent_zero
    {X : CompactAlbertAlgebra R}
    (hX : X ∈ CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0)) :
    (((4 : R) • jordanInnerDerivation R X (CompactAlbertAlgebra.diagIdempotent R 0) :
        derivationLieAlgebra R (CompactAlbertAlgebra R)) : Module.End R _)
      (CompactAlbertAlgebra.diagIdempotent R 0) = X := by
  have hhalf := (CommJordan.mem_peirceHalf_iff R).mp hX
  have h42 : (4 : R) * ⅟(2 : R) = 2 := by
    have : (4 : R) = 2 * 2 := by norm_num
    rw [this, mul_assoc, mul_invOf_self, mul_one]
  simp only [SetLike.val_smul, LinearMap.smul_apply, TauCeti.jordanInnerDerivation_apply,
    (isIdempotentElem_diagIdempotent 0).eq]
  rw [mul_comm X (CompactAlbertAlgebra.diagIdempotent R 0), hhalf, mul_smul_comm, hhalf,
    smul_sub, smul_smul, smul_smul, smul_smul, h42, mul_invOf_self, one_smul, two_smul,
    add_sub_cancel_right]

/-- `antiFixedEvalIdempotent R` is surjective over every commutative ring `R` with
`Invertible (2 : R)`. -/
theorem antiFixedEvalIdempotent_surjective : Function.Surjective (antiFixedEvalIdempotent R) := by
  intro X
  exact ⟨⟨(4 : R) • jordanInnerDerivation R X.1 (CompactAlbertAlgebra.diagIdempotent R 0),
    Submodule.smul_mem _ 4 (jordanInnerDerivation_peirceHalf_mem_antiFixed X.2)⟩,
    Subtype.ext (four_jordanInnerDerivation_apply_diagIdempotent_zero X.2)⟩

variable (R) in
/-- **Linear equivalence identifying the `-1`-eigenspace $\mathfrak{p}$ with $J_{1/2}(E_0)$**. -/
noncomputable def antiFixedPeirceEquivPeirceHalf :
    antiFixedSubmodulePeirce R ≃ₗ[R]
      CommJordan.peirceHalf R (CompactAlbertAlgebra.diagIdempotent R 0) :=
  LinearEquiv.ofBijective (antiFixedEvalIdempotent R)
    ⟨antiFixedEvalIdempotent_injective, antiFixedEvalIdempotent_surjective⟩

@[simp] theorem coe_antiFixedPeirceEquivPeirceHalf_apply (D : antiFixedSubmodulePeirce R) :
    (antiFixedPeirceEquivPeirceHalf R D : CompactAlbertAlgebra R) =
      (D.1 : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R 0) := by rfl

/-- `antiFixedPeirceEquivPeirceHalf R` intertwines `[𝔨, 𝔭]` with the action of `𝔨` on
$J_{1/2}(E_0)$. -/
theorem antiFixedEvalIdempotent_bracket
    {D E : derivationLieAlgebra R (CompactAlbertAlgebra R)} (hD : D ∈ fixedSubalgebraPeirce R) :
    ((⁅D, E⁆ : derivationLieAlgebra R (CompactAlbertAlgebra R)) :
        Module.End R (CompactAlbertAlgebra R)) (CompactAlbertAlgebra.diagIdempotent R 0) =
      (D : Module.End R _) ((E : Module.End R _) (CompactAlbertAlgebra.diagIdempotent R 0)) := by
  have h0 := derivation_diagIdempotent_zero_eq_zero_of_mem_fixed hD
  have hlie : ((⁅D, E⁆ : derivationLieAlgebra R (CompactAlbertAlgebra R)) :
      Module.End R (CompactAlbertAlgebra R)) =
      (D : Module.End R _) * (E : Module.End R _) - (E : Module.End R _) * (D : Module.End R _) :=
    rfl
  rw [hlie, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h0, map_zero, sub_zero]

variable (R) in
/-- The `-1`-eigenspace `antiFixedSubmodulePeirce R` ($\simeq \Delta_{16}$) has rank `16`. -/
theorem finrank_antiFixedSubmodulePeirce [StrongRankCondition R] :
    Module.finrank R (antiFixedSubmodulePeirce R) = 16 := by
  rw [(antiFixedPeirceEquivPeirceHalf R).finrank_eq, finrank_peirceHalf_diagIdempotent_zero]

private lemma fixedSubalgebraPeirce_free_finite :
    Module.Free R (fixedSubalgebraPeirce R) ∧ Module.Finite R (fixedSubalgebraPeirce R) := by
  let _ := PaperLib.LieAlgebra.Orthogonal.free_so_of_isUnit_two (n := Fin 9) (R := R)
    (isUnit_of_invertible 2)
  let _ := PaperLib.LieAlgebra.Orthogonal.finite_so_of_isUnit_two (n := Fin 9) (R := R)
    (isUnit_of_invertible 2)
  exact ⟨Module.Free.of_equiv (fixedPeirceEquivSoNine R).symm.toLinearEquiv,
    Module.Finite.equiv (fixedPeirceEquivSoNine R).symm.toLinearEquiv⟩

/-- `derivationLieAlgebra R (CompactAlbertAlgebra R)` is a free `R`-module when `Invertible 2`. -/
scoped instance instModuleFreeDerivationCompactAlbertAlgebra :
    Module.Free R (derivationLieAlgebra R (CompactAlbertAlgebra R)) := by
  have _ := (fixedSubalgebraPeirce_free_finite (R := R)).1
  have _ : Module.Free R (antiFixedSubmodulePeirce R) :=
    Module.Free.of_equiv ((antiFixedPeirceEquivPeirceHalf R).trans (peirceHalfEquiv R)).symm
  exact Module.Free.of_equiv (Submodule.prodEquivOfIsCompl _ _
    (isSymmetricDecomposition_peirceInvolution R).isCompl)

/-- `derivationLieAlgebra R (CompactAlbertAlgebra R)` is a finite `R`-module when `Invertible 2`. -/
scoped instance instModuleFiniteDerivationCompactAlbertAlgebra :
    Module.Finite R (derivationLieAlgebra R (CompactAlbertAlgebra R)) := by
  have _ := (fixedSubalgebraPeirce_free_finite (R := R)).2
  have _ : Module.Finite R (antiFixedSubmodulePeirce R) :=
    Module.Finite.equiv ((antiFixedPeirceEquivPeirceHalf R).trans (peirceHalfEquiv R)).symm
  exact Module.Finite.equiv (Submodule.prodEquivOfIsCompl _ _
    (isSymmetricDecomposition_peirceInvolution R).isCompl)

variable (R) in
/-- **The derivation Lie algebra of `CompactAlbertAlgebra R` has rank `52 = 36 + 16`** over every
commutative ring `R` satisfying `StrongRankCondition R` and `Invertible (2 : R)`. -/
theorem finrank_derivationLieAlgebra_compact [StrongRankCondition R] :
    Module.finrank R (derivationLieAlgebra R (CompactAlbertAlgebra R)) = 52 := by
  have e := (Submodule.prodEquivOfIsCompl _ _
    (isSymmetricDecomposition_peirceInvolution R).isCompl).symm
  have _ := (fixedSubalgebraPeirce_free_finite (R := R)).1
  have _ := (fixedSubalgebraPeirce_free_finite (R := R)).2
  have _ : Module.Free R (antiFixedSubmodulePeirce R) :=
    Module.Free.of_equiv ((antiFixedPeirceEquivPeirceHalf R).trans (peirceHalfEquiv R)).symm
  have _ : Module.Finite R (antiFixedSubmodulePeirce R) :=
    Module.Finite.equiv ((antiFixedPeirceEquivPeirceHalf R).trans (peirceHalfEquiv R)).symm
  have hK : Module.finrank R (fixedSubalgebraPeirce R).toSubmodule = 36 :=
    finrank_fixedSubalgebraPeirce R
  rw [e.finrank_eq, Module.finrank_prod, hK, finrank_antiFixedSubmodulePeirce]

/-! #### Non-degenerate witnesses over `ℝ` -/

/-- Over `ℝ`, `derivationLieAlgebra ℝ (CompactAlbertAlgebra ℝ)` has real dimension `52`, splitting
into `fixedSubalgebraPeirce ℝ` (`dim 36`) and `antiFixedSubmodulePeirce ℝ` (`dim 16`). -/
theorem finrank_derivationLieAlgebra_compact_real :
    Module.finrank ℝ (derivationLieAlgebra ℝ (CompactAlbertAlgebra ℝ)) = 52 ∧
      Module.finrank ℝ (fixedSubalgebraPeirce ℝ) = 36 ∧
      Module.finrank ℝ (antiFixedSubmodulePeirce ℝ) = 16 :=
  ⟨finrank_derivationLieAlgebra_compact ℝ, finrank_fixedSubalgebraPeirce ℝ,
    finrank_antiFixedSubmodulePeirce ℝ⟩

/-- Over `ℝ`, the symmetric decomposition `(fixedSubalgebraPeirce ℝ, antiFixedSubmodulePeirce ℝ)`
is genuinely non-degenerate: there exist nonzero derivations `K ∈ 𝔨` and `P ∈ 𝔭` with
`⁅(K : Der J), (P : Der J)⁆ ≠ 0`. -/
theorem exists_nondegenerate_symmetricPair_real :
    ∃ (K : fixedSubalgebraPeirce ℝ) (P : antiFixedSubmodulePeirce ℝ),
      K ≠ 0 ∧ P ≠ 0 ∧ (⁅(K : derivationLieAlgebra ℝ (CompactAlbertAlgebra ℝ)),
        (P : derivationLieAlgebra ℝ (CompactAlbertAlgebra ℝ))⁆) ≠ 0 := by
  let e₀ := fin9EquivPeirceZeroTraceZero ℝ (Pi.single 0 1)
  let e₁ := fin9EquivPeirceZeroTraceZero ℝ (Pi.single 1 1)
  let K : fixedSubalgebraPeirce ℝ := ⟨jordanInnerDerivation ℝ e₀.1 e₁.1,
    jordanInnerDerivation_peirceZero_mem_fixed
      (Submodule.mem_inf.mp e₀.2).1 (Submodule.mem_inf.mp e₁.2).1⟩
  let X₀ : CompactAlbertAlgebra ℝ := CompactAlbertAlgebra.offDiagSingle 1 1
  have hX₀ : X₀ ∈ CommJordan.peirceHalf ℝ (CompactAlbertAlgebra.diagIdempotent ℝ 0) :=
    mem_peirceHalf_diagIdempotent_zero_iff.mpr ⟨by simp [X₀], by simp [X₀]⟩
  let P : antiFixedSubmodulePeirce ℝ :=
    ⟨(4 : ℝ) • jordanInnerDerivation ℝ X₀ (CompactAlbertAlgebra.diagIdempotent ℝ 0),
      Submodule.smul_mem _ 4 (jordanInnerDerivation_peirceHalf_mem_antiFixed hX₀)⟩
  have hPE₀ : (P.1 : Module.End ℝ _) (CompactAlbertAlgebra.diagIdempotent ℝ 0) = X₀ :=
    four_jordanInnerDerivation_apply_diagIdempotent_zero hX₀
  refine ⟨K, P, ?_, ?_, ?_⟩
  · intro h0
    have hmat := congrArg (fun D : fixedSubalgebraPeirce ℝ ↦
      (fixedToSoNine ℝ D : Matrix (Fin 9) (Fin 9) ℝ) 0 1) h0
    rw [fixedToSoNine_jordanInnerDerivation_single 0 1, map_zero, ZeroMemClass.coe_zero,
      Matrix.zero_apply, PaperLib.LieAlgebra.Orthogonal.skewSingle_apply] at hmat
    norm_num at hmat
  · intro h0
    have h' := congrArg (fun D : antiFixedSubmodulePeirce ℝ ↦
      ((D.1 : Module.End ℝ _) (CompactAlbertAlgebra.diagIdempotent ℝ 0)).offDiag 1) h0
    rw [hPE₀] at h'
    have hre := congrArg (fun z : CayleyDickson ℍ[ℝ] ↦ z.fst.re) h'
    simp [X₀] at hre
  · intro h0
    have hev := congrArg (fun D : derivationLieAlgebra ℝ (CompactAlbertAlgebra ℝ) ↦
      ((D : Module.End ℝ _) (CompactAlbertAlgebra.diagIdempotent ℝ 0)).offDiag 2) h0
    rw [antiFixedEvalIdempotent_bracket K.2, hPE₀] at hev
    have he₀ : (e₀ : CompactAlbertAlgebra ℝ) =
        CompactAlbertAlgebra.diagIdempotent ℝ 1 - CompactAlbertAlgebra.diagIdempotent ℝ 2 :=
      CompactAlbertAlgebra.ext (funext fun i ↦ by fin_cases i <;> simp [e₀])
        (funext fun i ↦ by fin_cases i <;> [ext <;> simp [e₀]; simp [e₀]; simp [e₀]])
    have he₁ : (e₁ : CompactAlbertAlgebra ℝ) = CompactAlbertAlgebra.offDiagSingle 0 1 :=
      CompactAlbertAlgebra.ext (funext fun i ↦ by fin_cases i <;> simp [e₁])
        (funext fun i ↦ by fin_cases i <;> [ext <;> simp [e₁]; simp [e₁]; simp [e₁]])
    have hmul0 : (e₀ : CompactAlbertAlgebra ℝ) * X₀ = -(⅟(2 : ℝ) • X₀) := by
      rw [he₀, sub_mul]; simp [X₀]
    have hmul1 : (e₁ : CompactAlbertAlgebra ℝ) * X₀ =
        ⅟(2 : ℝ) • CompactAlbertAlgebra.offDiagSingle 2 1 := by
      rw [he₁]
      simpa [X₀] using CompactAlbertAlgebra.offDiagSingle_mul_offDiagSingle_add_one (R := ℝ) 0 1 1
    have hmul2 : (e₀ : CompactAlbertAlgebra ℝ) * CompactAlbertAlgebra.offDiagSingle 2 1 =
        ⅟(2 : ℝ) • CompactAlbertAlgebra.offDiagSingle 2 1 := by
      rw [he₀, sub_mul]; simp
    have hval : (K.1 : Module.End ℝ _) X₀ =
        ⅟(2 : ℝ) • CompactAlbertAlgebra.offDiagSingle 2 1 := by
      simp only [K, TauCeti.jordanInnerDerivation_apply]
      rw [hmul1, hmul0, mul_smul_comm, hmul2, mul_neg, mul_smul_comm, hmul1,
        sub_neg_eq_add, smul_smul, ← add_smul]
      norm_num
    rw [hval] at hev
    have hre := congrArg (fun z : CayleyDickson ℍ[ℝ] ↦ z.fst.re) hev
    simp at hre

end SymmetricPairF4

end AlbertAlgebra
