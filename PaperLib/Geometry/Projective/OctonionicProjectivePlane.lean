module

public import PaperLib.Algebra.AlbertAlgebra.CompactHermitian
public import TauCeti.Algebra.AlbertAlgebra.Compact
public import TauCeti.Analysis.CayleyDickson.Quaternion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# The Octonionic Projective Plane (`𝕆ℙ²`)

This module constructs the octonionic projective plane `CayleyPlane` (`𝕆ℙ²`, the Cayley plane) as
the space of rank-one idempotents in the compact formally real Albert algebra
`TauCeti.CompactAlbertAlgebra ℝ` over `TauCeti.DivisionOctonionReal`, constructs its Frobenius
embedding into `EuclideanSpace ℝ (Fin 27)`, standard affine chart, real geodesic ray, and explicit
generating orthogonal Jordan automorphisms, and bridges `frobInner` and `CayleyPlane` to
`PaperLib.Algebra.AlbertAlgebra.CompactHermitian` (`CompactAlbertAlgebra.traceBilin ℝ` and
`CubicJordan.IsRankOneIdempotent ℝ`). All results use only the standard Lean axioms.

## Main declarations

* `OctonionicProjectivePlane.frobInner`: the Frobenius inner product `trace (A * B)`, bridged to
  `CompactAlbertAlgebra.traceBilin ℝ` via `OctonionicProjectivePlane.frobInner_eq_traceBilin`.
* `OctonionicProjectivePlane.frobCoordEquiv`: isometric linear equivalence from
  `CompactAlbertAlgebra ℝ` onto `EuclideanSpace ℝ (Fin 27)`.
* `OctonionicProjectivePlane.CayleyPlane`: the carrier subtype
  `{ P : CompactAlbertAlgebra ℝ // P * P = P ∧ CompactAlbertAlgebra.trace P = 1 }`, bridged to
  `CubicJordan.IsRankOneIdempotent ℝ` via `cayleyPlane_iff_isRankOneIdempotent` and
  `CayleyPlane.isRankOneIdempotent`.
* `OctonionicProjectivePlane.embed`: isometric Frobenius embedding into `EuclideanSpace ℝ (Fin 27)`.
* `OctonionicProjectivePlane.basePoint`, `OctonionicProjectivePlane.diagPoint`,
  `OctonionicProjectivePlane.affineChartPoint`, `OctonionicProjectivePlane.geodesicPoint`.
* `OctonionicProjectivePlane.JordanAut`: linear Jordan automorphisms of `CompactAlbertAlgebra ℝ`,
  with explicit generators `cycleAut`, `swap01Aut`, `swap12Aut`, `rot01Aut`, `rot12Aut`,
  `triality0`, `triality1`, `triality2`, and `signFlipAut`.
* `OctonionicProjectivePlane.IsGeneratedJordanAut`: inductive closure of the explicit generating
  Jordan automorphisms.
-/

public section

noncomputable section

open Metric Set Filter
open TauCeti TauCeti.CompactAlbertAlgebra TauCeti.DivisionOctonionReal
open scoped InnerProductSpace Topology

namespace OctonionicProjectivePlane

/-! ### Part 1: Frobenius Inner Product, Euclidean Embedding, and Points -/

/-- Frobenius inner product `trace (A * B)` on the compact real Albert algebra `H₃(𝕆)`. -/
@[expose]
def frobInner (A B : CompactAlbertAlgebra ℝ) : ℝ :=
  CompactAlbertAlgebra.trace (A * B)

/-- Definitional unfolding of `frobInner`. -/
@[simp] theorem frobInner_def (A B : CompactAlbertAlgebra ℝ) :
    frobInner A B = CompactAlbertAlgebra.trace (A * B) := rfl

/-- Symmetry of the Frobenius inner product `frobInner`. -/
theorem frobInner_symm (A B : CompactAlbertAlgebra ℝ) : frobInner A B = frobInner B A := by
  simp only [frobInner, mul_comm]

/-- Left additivity of `frobInner`. -/
theorem frobInner_add_left (A B C : CompactAlbertAlgebra ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner, add_mul, map_add]

/-- Right additivity of `frobInner`. -/
theorem frobInner_add_right (A B C : CompactAlbertAlgebra ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, mul_add, map_add]

/-- Left subtraction compatibility of `frobInner`. -/
theorem frobInner_sub_left (A B C : CompactAlbertAlgebra ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner, sub_mul, map_sub]

/-- Right subtraction compatibility of `frobInner`. -/
theorem frobInner_sub_right (A B C : CompactAlbertAlgebra ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp only [frobInner, mul_sub, map_sub]

/-- Left scalar compatibility of `frobInner`. -/
theorem frobInner_smul_left (r : ℝ) (A B : CompactAlbertAlgebra ℝ) :
    frobInner (r • A) B = r * frobInner A B := by
  simp only [frobInner, smul_mul_assoc, _root_.map_smul, smul_eq_mul]

/-- Right scalar compatibility of `frobInner`. -/
theorem frobInner_smul_right (r : ℝ) (A B : CompactAlbertAlgebra ℝ) :
    frobInner A (r • B) = r * frobInner A B := by
  simp only [frobInner, mul_smul_comm, _root_.map_smul, smul_eq_mul]

/-- Nonnegativity of `frobInner A A`. -/
theorem frobInner_self_nonneg (A : CompactAlbertAlgebra ℝ) : 0 ≤ frobInner A A :=
  CompactAlbertAlgebra.trace_mul_self_nonneg A

/-- Positive definiteness of `frobInner`: `frobInner A A = 0 ↔ A = 0`. -/
theorem frobInner_self_eq_zero_iff (A : CompactAlbertAlgebra ℝ) : frobInner A A = 0 ↔ A = 0 :=
  CompactAlbertAlgebra.trace_mul_self_eq_zero_iff

/-- Coordinate expansion of `frobInner A B` into diagonal products and doubled octonion inner
products. -/
theorem frobInner_eq_sum_diag_add_two_mul_inner (A B : CompactAlbertAlgebra ℝ) :
    frobInner A B = (∑ i : Fin 3, A.diag i * B.diag i) +
      2 * ∑ i : Fin 3, ⟪A.offDiag i, B.offDiag i⟫_ℝ := by
  rw [frobInner_def, CompactAlbertAlgebra.trace_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [CayleyDickson.real_inner_eq_trace_mul_star]
  ring

/-- The Frobenius inner product `frobInner` equals `CompactAlbertAlgebra.traceBilin ℝ` from
`CompactHermitian`. -/
theorem frobInner_eq_traceBilin (A B : CompactAlbertAlgebra ℝ) :
    frobInner A B = CompactAlbertAlgebra.traceBilin ℝ A B := by
  rw [frobInner_def, CompactAlbertAlgebra.trace_mul, CompactAlbertAlgebra.traceBilin_apply]

private def coordIndexEquiv : Fin 3 ⊕ Fin 3 × Fin 8 ≃ Fin 27 :=
  (Equiv.sumCongr (Equiv.refl (Fin 3)) finProdFinEquiv).trans finSumFinEquiv

/-- Isometric linear equivalence identifying `CompactAlbertAlgebra ℝ` with
`EuclideanSpace ℝ (Fin 27)`, scaling off-diagonal octonion coordinates by `√2` so that the
Euclidean inner product equals `frobInner`. -/
def frobCoordEquiv : CompactAlbertAlgebra ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 27) where
  toFun A := WithLp.toLp 2 fun k ↦
    match coordIndexEquiv.symm k with
    | Sum.inl i => A.diag i
    | Sum.inr (i, j) => Real.sqrt 2 * DivisionOctonionReal.linearIsometryEquivTuple (A.offDiag i) j
  invFun v :=
    ⟨fun i ↦ v (coordIndexEquiv (Sum.inl i)),
      fun i ↦ DivisionOctonionReal.linearIsometryEquivTuple.symm
        (WithLp.toLp 2 fun j ↦ (Real.sqrt 2)⁻¹ * v (coordIndexEquiv (Sum.inr (i, j))))⟩
  map_add' A B := by
    ext k
    simp only [PiLp.add_apply]
    rcases coordIndexEquiv.symm k with i | ⟨i, j⟩
    · rfl
    · change Real.sqrt 2 * linearIsometryEquivTuple ((A + B).offDiag i) j =
        Real.sqrt 2 * linearIsometryEquivTuple (A.offDiag i) j +
          Real.sqrt 2 * linearIsometryEquivTuple (B.offDiag i) j
      simp [map_add, mul_add]
  map_smul' r A := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rcases coordIndexEquiv.symm k with i | ⟨i, j⟩
    · rfl
    · change Real.sqrt 2 * linearIsometryEquivTuple ((r • A).offDiag i) j =
        r * (Real.sqrt 2 * linearIsometryEquivTuple (A.offDiag i) j)
      simp [_root_.map_smul]
      ring
  left_inv A := by
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · change (WithLp.toLp 2 fun k ↦ _) (coordIndexEquiv (Sum.inl i)) = A.diag i
      simp
    · apply DivisionOctonionReal.linearIsometryEquivTuple.injective
      ext j
      change linearIsometryEquivTuple (linearIsometryEquivTuple.symm _) j =
        linearIsometryEquivTuple (A.offDiag i) j
      rw [DivisionOctonionReal.linearIsometryEquivTuple.apply_symm_apply, PiLp.toLp_apply]
      change (Real.sqrt 2)⁻¹ * ((WithLp.toLp 2 fun k ↦ _) (coordIndexEquiv (Sum.inr (i, j)))) = _
      simp
  right_inv v := by
    ext k
    have hk := coordIndexEquiv.apply_symm_apply k
    change (match coordIndexEquiv.symm k with
      | Sum.inl i => v (coordIndexEquiv (Sum.inl i))
      | Sum.inr (i, j) => Real.sqrt 2 * (linearIsometryEquivTuple
          (linearIsometryEquivTuple.symm (WithLp.toLp 2 fun j' ↦
            (Real.sqrt 2)⁻¹ * v (coordIndexEquiv (Sum.inr (i, j')))))) j) = v k
    rcases h : coordIndexEquiv.symm k with i | ⟨i, j⟩
    · dsimp only
      rw [show coordIndexEquiv (Sum.inl i) = k from h ▸ hk]
    · dsimp only
      rw [DivisionOctonionReal.linearIsometryEquivTuple.apply_symm_apply, PiLp.toLp_apply,
        show coordIndexEquiv (Sum.inr (i, j)) = k from h ▸ hk]
      exact mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr zero_lt_two) _

private theorem frobCoordEquiv_apply_inl (A : CompactAlbertAlgebra ℝ) (i : Fin 3) :
    frobCoordEquiv A (coordIndexEquiv (Sum.inl i)) = A.diag i := by
  change (match coordIndexEquiv.symm (coordIndexEquiv (Sum.inl i)) with
    | Sum.inl i => A.diag i
    | Sum.inr (i, j) => Real.sqrt 2 * linearIsometryEquivTuple (A.offDiag i) j) = A.diag i
  rw [Equiv.symm_apply_apply]

private theorem frobCoordEquiv_apply_inr (A : CompactAlbertAlgebra ℝ) (i : Fin 3) (j : Fin 8) :
    frobCoordEquiv A (coordIndexEquiv (Sum.inr (i, j))) =
      Real.sqrt 2 * DivisionOctonionReal.linearIsometryEquivTuple (A.offDiag i) j := by
  change (match coordIndexEquiv.symm (coordIndexEquiv (Sum.inr (i, j))) with
    | Sum.inl i => A.diag i
    | Sum.inr (i, j) => Real.sqrt 2 * linearIsometryEquivTuple (A.offDiag i) j) = _
  rw [Equiv.symm_apply_apply]

/-- The Euclidean inner product under `frobCoordEquiv` equals `frobInner`. -/
@[simp] theorem inner_frobCoordEquiv (A B : CompactAlbertAlgebra ℝ) :
    ⟪frobCoordEquiv A, frobCoordEquiv B⟫_ℝ = frobInner A B := by
  rw [PiLp.inner_apply,
    ← Equiv.sum_comp coordIndexEquiv fun k ↦ ⟪frobCoordEquiv A k, frobCoordEquiv B k⟫_ℝ,
    Fintype.sum_sum_type, frobInner_eq_sum_diag_add_two_mul_inner]
  simp only [frobCoordEquiv_apply_inl, RCLike.inner_apply, conj_trivial]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinn : ⟪A.offDiag i, B.offDiag i⟫_ℝ =
        ⟪DivisionOctonionReal.linearIsometryEquivTuple (A.offDiag i),
          DivisionOctonionReal.linearIsometryEquivTuple (B.offDiag i)⟫_ℝ :=
      (DivisionOctonionReal.linearIsometryEquivTuple.inner_map_map _ _).symm
    rw [hinn, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [frobCoordEquiv_apply_inr, RCLike.inner_apply, conj_trivial]
    calc (Real.sqrt 2 * linearIsometryEquivTuple (B.offDiag i) j) *
          (Real.sqrt 2 * linearIsometryEquivTuple (A.offDiag i) j)
        = (Real.sqrt 2 * Real.sqrt 2) *
            (linearIsometryEquivTuple (B.offDiag i) j *
              linearIsometryEquivTuple (A.offDiag i) j) := by ring
      _ = 2 * (linearIsometryEquivTuple (B.offDiag i) j *
            linearIsometryEquivTuple (A.offDiag i) j) := by
          rw [Real.mul_self_sqrt zero_le_two]

/-- Squared Euclidean norm under `frobCoordEquiv` equals `frobInner A A`. -/
theorem norm_sq_frobCoordEquiv (A : CompactAlbertAlgebra ℝ) :
    ‖frobCoordEquiv A‖ ^ 2 = frobInner A A := by
  rw [← real_inner_self_eq_norm_sq, inner_frobCoordEquiv]

/-- **The octonionic projective plane** `𝕆ℙ²` (the Cayley plane), realized as the space of
rank-one idempotents in `CompactAlbertAlgebra ℝ`: Hermitian `3 × 3` octonion matrices satisfying
`P * P = P` and `trace P = 1`. -/
@[expose]
def CayleyPlane : Type :=
  { P : CompactAlbertAlgebra ℝ // P * P = P ∧ CompactAlbertAlgebra.trace P = 1 }

/-- Extensionality for `CayleyPlane`. -/
@[ext] theorem ext {P Q : CayleyPlane} (h : P.1 = Q.1) : P = Q := Subtype.ext h

/-- Idempotence `P.1 * P.1 = P.1` for every point `P : CayleyPlane`. -/
@[simp] theorem mul_self (P : CayleyPlane) : P.1 * P.1 = P.1 := P.2.1

/-- Unit trace `CompactAlbertAlgebra.trace P.1 = 1` for every point `P : CayleyPlane`. -/
theorem trace_eq_one (P : CayleyPlane) : CompactAlbertAlgebra.trace P.1 = 1 := P.2.2

/-- Characterization of `CayleyPlane` membership as `CubicJordan.IsRankOneIdempotent ℝ` in
`CompactAlbertAlgebra ℝ`. -/
theorem cayleyPlane_iff_isRankOneIdempotent (P : CompactAlbertAlgebra ℝ) :
    (P * P = P ∧ CompactAlbertAlgebra.trace P = 1) ↔
      CubicJordan.IsRankOneIdempotent ℝ P := by
  rw [CubicJordan.isRankOneIdempotent_iff_mul_self_eq ℝ P,
    CompactAlbertAlgebra.cubicTrace_eq_trace, CompactAlbertAlgebra.cubicSpur_eq_spur]
  constructor
  · rintro ⟨hPP, htr⟩
    have h2spur : (2 : ℝ) * P.spur = 0 := by
      have h := CubicJordan.two_mul_spur ℝ P
      rw [CompactAlbertAlgebra.cubicSpur_eq_spur, CompactAlbertAlgebra.cubicTrace_eq_trace,
        ← CubicJordan.trace_mul_eq_traceForm ℝ P P, CompactAlbertAlgebra.cubicTrace_eq_trace,
        hPP, htr] at h
      linarith
    exact ⟨hPP, htr, by linarith⟩
  · rintro ⟨hPP, htr, _⟩
    exact ⟨hPP, htr⟩

/-- Every point `P : CayleyPlane` is a rank-one idempotent in `CompactAlbertAlgebra ℝ`. -/
theorem CayleyPlane.isRankOneIdempotent (P : CayleyPlane) :
    CubicJordan.IsRankOneIdempotent ℝ P.1 :=
  (cayleyPlane_iff_isRankOneIdempotent P.1).mp P.2

/-- Nonnegativity of diagonal entries `P.1.diag i` for `P : CayleyPlane`. -/
theorem diag_nonneg (P : CayleyPlane) (i : Fin 3) : 0 ≤ P.1.diag i := by
  have hsq : (P.1 * P.1).diag i = P.1.diag i := by rw [mul_self P]
  rw [CompactAlbertAlgebra.mul_self_diag] at hsq
  have hn1 : 0 ≤ CayleyDickson.normSq (P.1.offDiag (i + 1)) := CayleyDickson.normSq_nonneg
  have hn2 : 0 ≤ CayleyDickson.normSq (P.1.offDiag (i + 2)) := CayleyDickson.normSq_nonneg
  nlinarith [sq_nonneg (P.1.diag i)]

/-- Upper bound `P.1.diag i ≤ 1` on diagonal entries of `P : CayleyPlane`. -/
theorem diag_le_one (P : CayleyPlane) (i : Fin 3) : P.1.diag i ≤ 1 := by
  have htr : ∑ j : Fin 3, P.1.diag j = 1 := by
    simpa only [CompactAlbertAlgebra.trace_apply] using trace_eq_one P
  linarith [Finset.single_le_sum (fun j _ ↦ diag_nonneg P j) (Finset.mem_univ i)]

/-- Frobenius embedding of `CayleyPlane` into `EuclideanSpace ℝ (Fin 27)`. -/
def embed (P : CayleyPlane) : EuclideanSpace ℝ (Fin 27) := frobCoordEquiv P.1

/-- Definitional unfolding of `embed`. -/
theorem embed_def (P : CayleyPlane) : embed P = frobCoordEquiv P.1 := by rw [embed]

/-- Injectivity of the Frobenius embedding `embed`. -/
theorem injective_embed : Function.Injective embed := fun _ _ h ↦
  ext (frobCoordEquiv.injective (by simpa only [embed_def] using h))

/-- Euclidean inner product of embedded points equals their Frobenius inner product. -/
@[simp] theorem inner_embed (P Q : CayleyPlane) : ⟪embed P, embed Q⟫_ℝ = frobInner P.1 Q.1 := by
  rw [embed_def, embed_def, inner_frobCoordEquiv]

/-- Every embedded point `embed P` has unit Euclidean norm. -/
@[simp] theorem norm_embed (P : CayleyPlane) : ‖embed P‖ = 1 := by
  have hsq : ‖embed P‖ ^ 2 = 1 := by
    rw [embed_def, norm_sq_frobCoordEquiv, frobInner_def, mul_self P, trace_eq_one P]
  nlinarith [norm_nonneg (embed P)]

/-- Diagonal coordinate point `Eᵢ` (`diagIdempotent ℝ i`) in `CayleyPlane`. -/
def diagPoint (i : Fin 3) : CayleyPlane :=
  ⟨diagIdempotent ℝ i, by simp, CompactAlbertAlgebra.trace_diagIdempotent i⟩

/-- Diagonal entries of `diagPoint i`. -/
@[simp] theorem diagPoint_diag (i : Fin 3) : (diagPoint i).1.diag = Pi.single i 1 := by
  rw [diagPoint, diagIdempotent_diag]

/-- Off-diagonal entries of `diagPoint i` vanish. -/
@[simp] theorem diagPoint_offDiag (i : Fin 3) : (diagPoint i).1.offDiag = 0 := by
  rw [diagPoint, diagIdempotent_offDiag]

/-- Canonical base point `diagPoint 0` (`E₀`) of `CayleyPlane`. -/
def basePoint : CayleyPlane := diagPoint 0

/-- Definitional unfolding of `basePoint`. -/
theorem basePoint_def : basePoint = diagPoint 0 := by rw [basePoint]

/-- Diagonal entries of `basePoint`. -/
@[simp] theorem basePoint_diag : basePoint.1.diag = Pi.single 0 1 := by
  rw [basePoint_def, diagPoint_diag]

/-- Off-diagonal entries of `basePoint` vanish. -/
@[simp] theorem basePoint_offDiag : basePoint.1.offDiag = 0 := by
  rw [basePoint_def, diagPoint_offDiag]

/-- Frobenius inner product of `basePoint` on the left with `P` is `P.1.diag 0`. -/
theorem frobInner_basePoint_left (P : CayleyPlane) : frobInner basePoint.1 P.1 = P.1.diag 0 := by
  rw [frobInner_eq_sum_diag_add_two_mul_inner]; simp [Fin.sum_univ_three]

/-- Frobenius inner product of `P` with `basePoint` on the right is `P.1.diag 0`. -/
theorem frobInner_basePoint_right (P : CayleyPlane) : frobInner P.1 basePoint.1 = P.1.diag 0 := by
  rw [frobInner_symm, frobInner_basePoint_left]

private theorem affineChart_mul_self (x y : DivisionOctonionReal) :
    let S : ℝ := 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2
    let P : CompactAlbertAlgebra ℝ :=
      ⟨![1 / S, ‖x‖ ^ 2 / S, ‖y‖ ^ 2 / S],
        ![S⁻¹ • (star x * y), S⁻¹ • star y, S⁻¹ • x]⟩
    P * P = P ∧ CompactAlbertAlgebra.trace P = 1 := by
  intro S P
  have hS : 0 < S := by positivity
  have hnx : CayleyDickson.normSq x = ‖x‖ ^ 2 := (CayleyDickson.norm_sq_eq_normSq x).symm
  have hny : CayleyDickson.normSq y = ‖y‖ ^ 2 := (CayleyDickson.norm_sq_eq_normSq y).symm
  refine ⟨CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), ?_⟩
  · match i with
    | 0 =>
      rw [CompactAlbertAlgebra.mul_self_diag]
      change (1 / S) ^ 2 + CayleyDickson.normSq (S⁻¹ • star y) +
          CayleyDickson.normSq (S⁻¹ • x) = 1 / S
      simp only [CayleyDickson.normSq_smul, CayleyDickson.normSq_star, hnx, hny]
      field_simp [hS.ne']; ring
    | 1 =>
      rw [CompactAlbertAlgebra.mul_self_diag]
      change (‖x‖ ^ 2 / S) ^ 2 + CayleyDickson.normSq (S⁻¹ • x) +
          CayleyDickson.normSq (S⁻¹ • (star x * y)) = ‖x‖ ^ 2 / S
      simp only [CayleyDickson.normSq_smul, CayleyDickson.normSq_mul, CayleyDickson.normSq_star,
        hnx, hny]
      field_simp [hS.ne']; ring
    | 2 =>
      rw [CompactAlbertAlgebra.mul_self_diag]
      change (‖y‖ ^ 2 / S) ^ 2 + CayleyDickson.normSq (S⁻¹ • (star x * y)) +
          CayleyDickson.normSq (S⁻¹ • star y) = ‖y‖ ^ 2 / S
      simp only [CayleyDickson.normSq_smul, CayleyDickson.normSq_mul, CayleyDickson.normSq_star,
        hnx, hny]
      field_simp [hS.ne']; ring
  · match i with
    | 0 =>
      rw [CompactAlbertAlgebra.mul_self_offDiag]
      change (‖x‖ ^ 2 / S + ‖y‖ ^ 2 / S) • (S⁻¹ • (star x * y)) +
          star ((S⁻¹ • star y) * (S⁻¹ • x)) = S⁻¹ • (star x * y)
      simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul, star_mul, star_star,
        smul_smul, ← add_smul]
      congr 1; field_simp [hS.ne']; ring
    | 1 =>
      rw [CompactAlbertAlgebra.mul_self_offDiag]
      change (‖y‖ ^ 2 / S + 1 / S) • (S⁻¹ • star y) +
          star ((S⁻¹ • x) * (S⁻¹ • (star x * y))) = S⁻¹ • star y
      simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.mul_star_mul_left, hnx,
        CayleyDickson.star_smul, smul_smul, ← add_smul]
      congr 1; field_simp [hS.ne']; ring
    | 2 =>
      rw [CompactAlbertAlgebra.mul_self_offDiag]
      change (1 / S + ‖x‖ ^ 2 / S) • (S⁻¹ • x) +
          star ((S⁻¹ • (star x * y)) * (S⁻¹ • star y)) = S⁻¹ • x
      simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.mul_mul_star_right, hny,
        CayleyDickson.star_smul, star_star, smul_smul, ← add_smul]
      congr 1; field_simp [hS.ne']; ring
  · rw [CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three]
    change 1 / S + ‖x‖ ^ 2 / S + ‖y‖ ^ 2 / S = 1
    field_simp [hS.ne']; ring

/-- Standard affine chart `(x, y) ↦ [(1 : x̄ : ȳ)]` mapping `DivisionOctonionReal ×
DivisionOctonionReal` onto `{ P : CayleyPlane | 0 < P.1.diag 0 }`. -/
def affineChartPoint (x y : DivisionOctonionReal) : CayleyPlane :=
  let S : ℝ := 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2
  ⟨⟨![1 / S, ‖x‖ ^ 2 / S, ‖y‖ ^ 2 / S],
    ![S⁻¹ • (star x * y), S⁻¹ • star y, S⁻¹ • x]⟩,
    affineChart_mul_self x y⟩

/-- Diagonal entries of `affineChartPoint x y`. -/
theorem affineChartPoint_diag (x y : DivisionOctonionReal) :
    (affineChartPoint x y).1.diag =
      ![1 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2), ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2),
        ‖y‖ ^ 2 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)] := by rw [affineChartPoint]

/-- Off-diagonal entries of `affineChartPoint x y`. -/
theorem affineChartPoint_offDiag (x y : DivisionOctonionReal) :
    (affineChartPoint x y).1.offDiag =
      ![(1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ • (star x * y),
        (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ • star y,
        (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ • x] := by rw [affineChartPoint]

/-- The `0`-th diagonal entry of `affineChartPoint x y` is `(1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹`. -/
@[simp] theorem affineChartPoint_diag_zero (x y : DivisionOctonionReal) :
    (affineChartPoint x y).1.diag 0 = (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ := by
  rw [affineChartPoint_diag]; simp [one_div]

/-- Positivity of the `0`-th diagonal entry of `affineChartPoint x y`. -/
theorem affineChartPoint_diag_zero_pos (x y : DivisionOctonionReal) :
    0 < (affineChartPoint x y).1.diag 0 := by rw [affineChartPoint_diag_zero]; positivity

/-- The origin `(0, 0)` of the affine chart maps to `basePoint`. -/
@[simp] theorem affineChartPoint_zero_zero : affineChartPoint 0 0 = basePoint := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · fin_cases i <;> simp [affineChartPoint_diag]
  · fin_cases i <;> simp [affineChartPoint_offDiag]

/-- Injectivity of the standard affine chart `affineChartPoint`. -/
theorem injective_affineChartPoint :
    Function.Injective (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
      affineChartPoint p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hd0 := congrArg (fun P : CayleyPlane ↦ P.1.diag 0) h
  have hS : 1 + ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2 = 1 + ‖x₂‖ ^ 2 + ‖y₂‖ ^ 2 := by
    simpa only [affineChartPoint_diag_zero, inv_inj] using hd0
  have hS_pos : 0 < 1 + ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2 := by positivity
  have ho2 := congrArg (fun P : CayleyPlane ↦ P.1.offDiag 2) h
  have ho1 := congrArg (fun P : CayleyPlane ↦ P.1.offDiag 1) h
  rw [affineChartPoint_offDiag, affineChartPoint_offDiag] at ho2 ho1
  change (1 + ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2)⁻¹ • x₁ = (1 + ‖x₂‖ ^ 2 + ‖y₂‖ ^ 2)⁻¹ • x₂ at ho2
  change (1 + ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2)⁻¹ • star y₁ = (1 + ‖x₂‖ ^ 2 + ‖y₂‖ ^ 2)⁻¹ • star y₂ at ho1
  rw [← hS] at ho2 ho1
  exact Prod.ext (smul_right_injective DivisionOctonionReal (inv_ne_zero hS_pos.ne') ho2)
    (star_injective (smul_right_injective DivisionOctonionReal (inv_ne_zero hS_pos.ne') ho1))

/-- Every point `P : CayleyPlane` with `0 < P.1.diag 0` lies in the image of
`affineChartPoint`. -/
theorem eq_affineChartPoint_of_diag_zero_pos {P : CayleyPlane} (h0 : 0 < P.1.diag 0) :
    P = affineChartPoint ((P.1.diag 0)⁻¹ • P.1.offDiag 2)
      ((P.1.diag 0)⁻¹ • star (P.1.offDiag 1)) := by
  set d₀ : ℝ := P.1.diag 0
  set x : DivisionOctonionReal := d₀⁻¹ • P.1.offDiag 2
  set y : DivisionOctonionReal := d₀⁻¹ • star (P.1.offDiag 1)
  have hdiag0 : (P.1 * P.1).diag 0 = P.1.diag 0 := by rw [mul_self P]
  rw [CompactAlbertAlgebra.mul_self_diag] at hdiag0
  have hS : 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 = d₀⁻¹ := by
    have hnorm : d₀ = d₀ ^ 2 + ‖P.1.offDiag 1‖ ^ 2 + ‖P.1.offDiag 2‖ ^ 2 := by
      simpa only [Fin.isValue, Fin.reduceAdd, ← CayleyDickson.norm_sq_eq_normSq] using hdiag0.symm
    have hxn : ‖x‖ ^ 2 = d₀⁻¹ ^ 2 * ‖P.1.offDiag 2‖ ^ 2 := by
      simp [x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le), mul_pow]
    have hyn : ‖y‖ ^ 2 = d₀⁻¹ ^ 2 * ‖P.1.offDiag 1‖ ^ 2 := by
      simp [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le), mul_pow]
    rw [hxn, hyn]; field_simp [h0.ne']; linarith
  have hS_pos : 0 < 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
  have ho2 : P.1.offDiag 2 = (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ • x := by
    rw [hS, inv_inv]; simp [x, smul_smul, mul_inv_cancel₀ h0.ne']
  have ho1 : P.1.offDiag 1 = (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ • star y := by
    rw [hS, inv_inv]; simp [y, CayleyDickson.star_smul, smul_smul, mul_inv_cancel₀ h0.ne']
  have hoff0 : (P.1 * P.1).offDiag 0 = P.1.offDiag 0 := by rw [mul_self P]
  rw [CompactAlbertAlgebra.mul_self_offDiag] at hoff0
  have htr : P.1.diag 0 + P.1.diag 1 + P.1.diag 2 = 1 := by
    simpa [Fin.sum_univ_three] using trace_eq_one P
  have hd0_smul : d₀ • P.1.offDiag 0 = star (P.1.offDiag 1 * P.1.offDiag 2) := by
    have h1 : P.1.diag 1 + P.1.diag 2 = 1 - d₀ := by linarith
    change (P.1.diag 1 + P.1.diag 2) • P.1.offDiag 0 +
        star (P.1.offDiag 1 * P.1.offDiag 2) = P.1.offDiag 0 at hoff0
    rw [h1, sub_smul, one_smul] at hoff0
    exact eq_of_sub_eq_zero (by linear_combination (norm := module) -hoff0)
  have ho0 : P.1.offDiag 0 = (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ • (star x * y) := by
    refine smul_right_injective DivisionOctonionReal h0.ne' ?_
    dsimp only
    change d₀ • P.1.offDiag 0 = d₀ • ((1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ • (star x * y))
    rw [hd0_smul, ho1, ho2, hS, inv_inv]
    simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul, star_mul, star_star,
      smul_smul]
  have hd0_eq : P.1.diag 0 = 1 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by rw [one_div, hS, inv_inv]
  have hd1 : P.1.diag 1 = ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    by_cases hx0 : x = 0
    · have ha2 : P.1.offDiag 2 = 0 := by rw [ho2, hx0, smul_zero]
      have ha0 : P.1.offDiag 0 = 0 := by rw [ho0, hx0, star_zero, zero_mul, smul_zero]
      have hdiag1 : (P.1 * P.1).diag 1 = P.1.diag 1 := by rw [mul_self P]
      rw [CompactAlbertAlgebra.mul_self_diag] at hdiag1
      change P.1.diag 1 ^ 2 + CayleyDickson.normSq (P.1.offDiag 2) +
          CayleyDickson.normSq (P.1.offDiag 0) = P.1.diag 1 at hdiag1
      rw [ha2, ha0, map_zero, add_zero, add_zero] at hdiag1
      rcases mul_eq_zero.mp (show P.1.diag 1 * (1 - P.1.diag 1) = 0 by linarith) with h1 | h1
      · simp [hx0, h1]
      · linarith [diag_nonneg P 2]
    · have hoff2 : (P.1 * P.1).offDiag 2 = P.1.offDiag 2 := by rw [mul_self P]
      rw [CompactAlbertAlgebra.mul_self_offDiag] at hoff2
      change (P.1.diag 0 + P.1.diag 1) • P.1.offDiag 2 +
          star (P.1.offDiag 0 * P.1.offDiag 1) = P.1.offDiag 2 at hoff2
      rw [ho0, ho1, ho2, hS, inv_inv] at hoff2
      simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul,
        CayleyDickson.mul_mul_star_right, ← CayleyDickson.norm_sq_eq_normSq, star_star,
        smul_smul] at hoff2
      have hdiff : ((P.1.diag 0 + P.1.diag 1) * d₀ + d₀ * (d₀ * ‖y‖ ^ 2) - d₀) • x = 0 := by
        rw [sub_smul, add_smul, hoff2, sub_self]
      have hcoef := (smul_eq_zero.mp hdiff).resolve_right hx0
      have hd1_eq : P.1.diag 1 = 1 - d₀ - d₀ * ‖y‖ ^ 2 := by
        have hmul : d₀ * (P.1.diag 0 + P.1.diag 1 + d₀ * ‖y‖ ^ 2 - 1) = 0 := by linarith
        linarith [(mul_eq_zero.mp hmul).resolve_left h0.ne']
      have hmulS : d₀ * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) = 1 := by rw [hS, mul_inv_cancel₀ h0.ne']
      rw [hd1_eq]; field_simp [hS_pos.ne']; linear_combination -(1 + ‖y‖ ^ 2) * hmulS
  have hd2 : P.1.diag 2 = ‖y‖ ^ 2 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hd2_eq : P.1.diag 2 = 1 - P.1.diag 0 - P.1.diag 1 := by linarith
    rw [hd2_eq, hd0_eq, hd1]; field_simp [hS_pos.ne']; ring
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · fin_cases i <;> simp [affineChartPoint_diag, hd0_eq, hd1, hd2]
  · fin_cases i <;> simp [affineChartPoint_offDiag, ho0, ho1, ho2]

/-! ### Part 2: Orthogonal Jordan Automorphisms of `CompactAlbertAlgebra ℝ` -/

/-- A linear Jordan automorphism of `CompactAlbertAlgebra ℝ`: an `ℝ`-linear equivalence preserving
the symmetrized Jordan product `*` and `CompactAlbertAlgebra.trace` (hence preserving `frobInner`
and acting on `CayleyPlane`). -/
structure JordanAut where
  /-- Underlying `ℝ`-linear equivalence on `CompactAlbertAlgebra ℝ`. -/
  toLinearEquiv : CompactAlbertAlgebra ℝ ≃ₗ[ℝ] CompactAlbertAlgebra ℝ
  /-- Preservation of the Jordan product. -/
  map_mul' : ∀ A B : CompactAlbertAlgebra ℝ, toLinearEquiv (A * B) =
    toLinearEquiv A * toLinearEquiv B
  /-- Preservation of the Albert trace. -/
  map_trace' : ∀ A : CompactAlbertAlgebra ℝ,
    CompactAlbertAlgebra.trace (toLinearEquiv A) = CompactAlbertAlgebra.trace A

namespace JordanAut

/-- Coercion from `JordanAut` to functions `CompactAlbertAlgebra ℝ → CompactAlbertAlgebra ℝ`. -/
instance instCoeFun :
    CoeFun JordanAut (fun _ ↦ CompactAlbertAlgebra ℝ → CompactAlbertAlgebra ℝ) where
  coe Φ := Φ.toLinearEquiv

/-- Extensionality for `JordanAut`. -/
@[ext] theorem ext {Φ Ψ : JordanAut} (h : ∀ A, Φ A = Ψ A) : Φ = Ψ := by
  cases Φ; cases Ψ; congr 1; exact LinearEquiv.ext h

/-- Coercion compatibility with `toLinearEquiv`. -/
@[simp] theorem coe_toLinearEquiv (Φ : JordanAut) (A : CompactAlbertAlgebra ℝ) :
    Φ.toLinearEquiv A = Φ A := rfl

/-- A `JordanAut` preserves the Jordan product `*`. -/
@[simp] theorem map_mul (Φ : JordanAut) (A B : CompactAlbertAlgebra ℝ) :
    Φ (A * B) = Φ A * Φ B := Φ.map_mul' A B

/-- A `JordanAut` preserves `CompactAlbertAlgebra.trace`. -/
theorem map_trace (Φ : JordanAut) (A : CompactAlbertAlgebra ℝ) :
    CompactAlbertAlgebra.trace (Φ A) = CompactAlbertAlgebra.trace A := Φ.map_trace' A

/-- A `JordanAut` preserves addition. -/
@[simp] theorem map_add (Φ : JordanAut) (A B : CompactAlbertAlgebra ℝ) :
    Φ (A + B) = Φ A + Φ B := Φ.toLinearEquiv.map_add A B

/-- A `JordanAut` preserves scalar multiplication. -/
theorem map_smul (Φ : JordanAut) (r : ℝ) (A : CompactAlbertAlgebra ℝ) :
    Φ (r • A) = r • Φ A := Φ.toLinearEquiv.map_smul r A

/-- Every `JordanAut` preserves the Frobenius inner product `frobInner`. -/
theorem map_frobInner (Φ : JordanAut) (A B : CompactAlbertAlgebra ℝ) :
    frobInner (Φ A) (Φ B) = frobInner A B := by
  rw [frobInner_def, ← Φ.map_mul, Φ.map_trace, frobInner_def]

/-- The identity Jordan automorphism. -/
def id : JordanAut where
  toLinearEquiv := LinearEquiv.refl ℝ (CompactAlbertAlgebra ℝ)
  map_mul' _ _ := rfl
  map_trace' _ := rfl

/-- Evaluation of `JordanAut.id`. -/
@[simp] theorem id_apply (A : CompactAlbertAlgebra ℝ) : JordanAut.id A = A := by rw [id]; rfl

/-- Composition of two Jordan automorphisms. -/
def comp (Ψ Φ : JordanAut) : JordanAut where
  toLinearEquiv := Φ.toLinearEquiv.trans Ψ.toLinearEquiv
  map_mul' A B := by simp [Ψ.map_mul, Φ.map_mul]
  map_trace' A := by simp [Ψ.map_trace, Φ.map_trace]

/-- Evaluation of `JordanAut.comp`. -/
@[simp] theorem comp_apply (Ψ Φ : JordanAut) (A : CompactAlbertAlgebra ℝ) :
    (Ψ.comp Φ) A = Ψ (Φ A) := by rw [comp]; rfl

/-- Inverse of a Jordan automorphism. -/
def symm (Φ : JordanAut) : JordanAut where
  toLinearEquiv := Φ.toLinearEquiv.symm
  map_mul' A B := Φ.toLinearEquiv.injective (by simp [Φ.map_mul])
  map_trace' A := by simpa using (Φ.map_trace (Φ.toLinearEquiv.symm A)).symm

/-- Evaluation of `JordanAut.symm` via `toLinearEquiv.symm`. -/
theorem symm_apply (Φ : JordanAut) (A : CompactAlbertAlgebra ℝ) :
    Φ.symm A = Φ.toLinearEquiv.symm A := by rw [symm]

/-- Left inverse identity `Φ.symm (Φ A) = A`. -/
@[simp] theorem symm_apply_apply (Φ : JordanAut) (A : CompactAlbertAlgebra ℝ) :
    Φ.symm (Φ A) = A := Φ.toLinearEquiv.symm_apply_apply A

/-- Right inverse identity `Φ (Φ.symm A) = A`. -/
@[simp] theorem apply_symm_apply (Φ : JordanAut) (A : CompactAlbertAlgebra ℝ) :
    Φ (Φ.symm A) = A := Φ.toLinearEquiv.apply_symm_apply A

/-- Induced action of a Jordan automorphism on `CayleyPlane`. -/
def toPlane (Φ : JordanAut) (P : CayleyPlane) : CayleyPlane :=
  ⟨Φ P.1, by rw [← Φ.map_mul, mul_self P], by rw [Φ.map_trace, trace_eq_one P]⟩

/-- Underlying matrix of `Φ.toPlane P` is `Φ P.1`. -/
@[simp] theorem toPlane_coe (Φ : JordanAut) (P : CayleyPlane) :
    (Φ.toPlane P).1 = Φ P.1 := by rw [toPlane]

/-- Action of `JordanAut.id` on `CayleyPlane` is the identity. -/
@[simp] theorem toPlane_id (P : CayleyPlane) : JordanAut.id.toPlane P = P :=
  OctonionicProjectivePlane.ext (id_apply P.1)

/-- Action of `Ψ.comp Φ` on `CayleyPlane` equals `Ψ.toPlane (Φ.toPlane P)`. -/
@[simp] theorem toPlane_comp (Ψ Φ : JordanAut) (P : CayleyPlane) :
    (Ψ.comp Φ).toPlane P = Ψ.toPlane (Φ.toPlane P) :=
  OctonionicProjectivePlane.ext (comp_apply Ψ Φ P.1)

/-- Left inverse identity for `toPlane`. -/
@[simp] theorem toPlane_symm_apply (Φ : JordanAut) (P : CayleyPlane) :
    Φ.symm.toPlane (Φ.toPlane P) = P := OctonionicProjectivePlane.ext (Φ.symm_apply_apply P.1)

/-- Right inverse identity for `toPlane`. -/
@[simp] theorem toPlane_apply_symm (Φ : JordanAut) (P : CayleyPlane) :
    Φ.toPlane (Φ.symm.toPlane P) = P := OctonionicProjectivePlane.ext (Φ.apply_symm_apply P.1)

/-- `Φ.toPlane` is a bijection on `CayleyPlane`. -/
theorem bijective_toPlane (Φ : JordanAut) : Function.Bijective Φ.toPlane :=
  ⟨fun _ _ h ↦ OctonionicProjectivePlane.ext (Φ.toLinearEquiv.injective (congrArg Subtype.val h)),
    fun P ↦ ⟨Φ.symm.toPlane P, Φ.toPlane_apply_symm P⟩⟩

/-- Involution `Φ.symm.symm = Φ`. -/
@[simp] theorem symm_symm (Φ : JordanAut) : Φ.symm.symm = Φ :=
  ext fun _ ↦ by rw [symm, symm]; simp

/-- Associativity of `JordanAut.comp`. -/
@[simp] theorem comp_assoc (Θ Ψ Φ : JordanAut) : (Θ.comp Ψ).comp Φ = Θ.comp (Ψ.comp Φ) :=
  ext fun _ ↦ by simp

/-- Anti-homomorphism `(Ψ.comp Φ).symm = Φ.symm.comp Ψ.symm`. -/
@[simp] theorem symm_comp (Ψ Φ : JordanAut) : (Ψ.comp Φ).symm = Φ.symm.comp Ψ.symm := by
  refine ext fun A ↦ ?_
  rw [symm_apply, comp_apply, symm_apply, symm_apply]
  change (Φ.toLinearEquiv.trans Ψ.toLinearEquiv).symm A = _
  simp

/-- `Φ.toPlane` preserves `frobInner` on `CayleyPlane`. -/
theorem frobInner_toPlane (Φ : JordanAut) (P Q : CayleyPlane) :
    frobInner (Φ.toPlane P).1 (Φ.toPlane Q).1 = frobInner P.1 Q.1 := Φ.map_frobInner P.1 Q.1

end JordanAut

/-- Cyclic coordinate permutation `(0, 1, 2) ↦ (1, 2, 0)` on `CompactAlbertAlgebra ℝ`. -/
def cycleAut : JordanAut where
  toLinearEquiv :=
    { toFun := fun A ↦ ⟨fun i ↦ A.diag (i + 1), fun i ↦ A.offDiag (i + 1)⟩
      invFun := fun A ↦ ⟨fun i ↦ A.diag (i + 2), fun i ↦ A.offDiag (i + 2)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv A := by
        refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
          fin_cases i <;> rfl
      right_inv A := by
        refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
          fin_cases i <;> rfl }
  map_mul' A B := by
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> simp [mul_diag, add_assoc]
    · fin_cases i <;> simp [mul_offDiag, add_assoc]
  map_trace' A := by simp [CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three]; ring

/-- Diagonal entries under `cycleAut`. -/
@[simp] theorem cycleAut_diag (A : CompactAlbertAlgebra ℝ) (i : Fin 3) :
    (cycleAut A).diag i = A.diag (i + 1) := by rw [cycleAut]; rfl

/-- Off-diagonal entries under `cycleAut`. -/
@[simp] theorem cycleAut_offDiag (A : CompactAlbertAlgebra ℝ) (i : Fin 3) :
    (cycleAut A).offDiag i = A.offDiag (i + 1) := by rw [cycleAut]; rfl

/-- Diagonal entries under `cycleAut.symm`. -/
@[simp] theorem cycleAut_symm_diag (A : CompactAlbertAlgebra ℝ) (i : Fin 3) :
    (cycleAut.symm A).diag i = A.diag (i + 2) := by rw [JordanAut.symm, cycleAut]; rfl

/-- Off-diagonal entries under `cycleAut.symm`. -/
@[simp] theorem cycleAut_symm_offDiag (A : CompactAlbertAlgebra ℝ) (i : Fin 3) :
    (cycleAut.symm A).offDiag i = A.offDiag (i + 2) := by rw [JordanAut.symm, cycleAut]; rfl

private theorem norm_sq_offDiag_two_eq (P : CayleyPlane) :
    ‖P.1.offDiag 2‖ ^ 2 = P.1.diag 0 * P.1.diag 1 := by
  rcases (diag_nonneg P 0).eq_or_lt with h0 | h0
  · have hd0 : (P.1 * P.1).diag 0 = P.1.diag 0 := by rw [mul_self P]
    rw [CompactAlbertAlgebra.mul_self_diag] at hd0
    simp only [Fin.isValue, ← h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] at hd0
    have h1 : 0 ≤ CayleyDickson.normSq (P.1.offDiag 1) := CayleyDickson.normSq_nonneg
    have h2 : 0 ≤ CayleyDickson.normSq (P.1.offDiag 2) := CayleyDickson.normSq_nonneg
    rw [CayleyDickson.norm_sq_eq_normSq, show CayleyDickson.normSq (P.1.offDiag 2) = 0 by linarith,
      ← h0, zero_mul]
  · rw [eq_affineChartPoint_of_diag_zero_pos h0, affineChartPoint_offDiag, affineChartPoint_diag]
    set x := (P.1.diag 0)⁻¹ • P.1.offDiag 2
    set y := (P.1.diag 0)⁻¹ • star (P.1.offDiag 1)
    have hS : 0 < 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
    change ‖(1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ • x‖ ^ 2 =
      (1 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hS).le]
    ring

/-- Every point `P : CayleyPlane` satisfies
`‖P.1.offDiag i‖ ^ 2 = P.1.diag (i + 1) * P.1.diag (i + 2)`. -/
theorem norm_sq_offDiag_eq (P : CayleyPlane) (i : Fin 3) :
    ‖P.1.offDiag i‖ ^ 2 = P.1.diag (i + 1) * P.1.diag (i + 2) := by
  fin_cases i
  · simpa using norm_sq_offDiag_two_eq (cycleAut.toPlane P)
  · simpa using norm_sq_offDiag_two_eq (cycleAut.toPlane (cycleAut.toPlane P))
  · exact norm_sq_offDiag_two_eq P

private theorem trace_star_mul (a b : DivisionOctonionReal) :
    CayleyDickson.trace (star a * b) = CayleyDickson.trace (a * star b) := by
  rw [← CayleyDickson.trace_star (star a * b), star_mul, star_star, CayleyDickson.trace_mul_comm]

private theorem trace_star_mul_star_eq (a b : DivisionOctonionReal) :
    CayleyDickson.trace (star a * star b) = CayleyDickson.trace (b * a) := by
  rw [← CayleyDickson.trace_star (star a * star b), star_mul, star_star, star_star]

private def swap01Fun (A : CompactAlbertAlgebra ℝ) : CompactAlbertAlgebra ℝ :=
  ⟨![A.diag 1, A.diag 0, A.diag 2],
    ![star (A.offDiag 1), star (A.offDiag 0), star (A.offDiag 2)]⟩

/-- Transposition `(0, 1)` on `CompactAlbertAlgebra ℝ`. -/
def swap01Aut : JordanAut where
  toLinearEquiv :=
    { toFun := swap01Fun
      invFun := swap01Fun
      map_add' A B := by
        refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
          fin_cases i <;> simp [swap01Fun, star_add]
      map_smul' r A := by
        refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
          fin_cases i <;> simp [swap01Fun, CayleyDickson.star_smul]
      left_inv A := by
        refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · fin_cases i <;> rfl
        · fin_cases i <;> simp [swap01Fun]
      right_inv A := by
        refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · fin_cases i <;> rfl
        · fin_cases i <;> simp [swap01Fun] }
  map_mul' A B := by
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · match i with
      | 0 => change (A * B).diag 1 = _; simp [mul_diag, swap01Fun]; ring
      | 1 => change (A * B).diag 0 = _; simp [mul_diag, swap01Fun]; ring
      | 2 => change (A * B).diag 2 = _; simp [mul_diag, swap01Fun]; ring
    · match i with
      | 0 =>
        change star ((A * B).offDiag 1) = (swap01Fun A * swap01Fun B).offDiag 0
        simp only [mul_offDiag, swap01Fun, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          CayleyDickson.star_smul, star_add, star_mul, star_star]
        abel_nf
      | 1 =>
        change star ((A * B).offDiag 0) = (swap01Fun A * swap01Fun B).offDiag 1
        simp only [mul_offDiag, swap01Fun, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_one,
          Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          CayleyDickson.star_smul, star_add, star_mul, star_star]
        abel_nf
      | 2 =>
        change star ((A * B).offDiag 2) = (swap01Fun A * swap01Fun B).offDiag 2
        simp only [mul_offDiag, swap01Fun, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons,
          CayleyDickson.star_smul, star_add, star_mul, star_star]
        abel_nf
  map_trace' A := by simp [swap01Fun, CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three]; ring

/-- Diagonal entries under `swap01Aut`. -/
@[simp] theorem swap01Aut_diag (A : CompactAlbertAlgebra ℝ) :
    (swap01Aut A).diag = ![A.diag 1, A.diag 0, A.diag 2] := by rw [swap01Aut]; rfl

/-- Off-diagonal entries under `swap01Aut`. -/
@[simp] theorem swap01Aut_offDiag (A : CompactAlbertAlgebra ℝ) :
    (swap01Aut A).offDiag = ![star (A.offDiag 1), star (A.offDiag 0), star (A.offDiag 2)] := by
  rw [swap01Aut]; rfl

/-- Transposition `(1, 2)` on `CompactAlbertAlgebra ℝ`. -/
def swap12Aut : JordanAut := cycleAut.symm.comp (swap01Aut.comp cycleAut)

/-- Diagonal entries under `swap12Aut`. -/
@[simp] theorem swap12Aut_diag (A : CompactAlbertAlgebra ℝ) :
    (swap12Aut A).diag = ![A.diag 0, A.diag 2, A.diag 1] := by
  funext i; fin_cases i <;> simp [swap12Aut]

/-- Off-diagonal entries under `swap12Aut`. -/
@[simp] theorem swap12Aut_offDiag (A : CompactAlbertAlgebra ℝ) :
    (swap12Aut A).offDiag = ![star (A.offDiag 0), star (A.offDiag 2), star (A.offDiag 1)] := by
  funext i; fin_cases i <;> simp [swap12Aut]

/-- Composition factorization `swap12Aut.comp swap01Aut = cycleAut`. -/
theorem swap12Aut_comp_swap01Aut : swap12Aut.comp swap01Aut = cycleAut := by
  refine JordanAut.ext fun A ↦ CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    fin_cases i <;> simp

private def rot01Fun (c s : ℝ) (A : CompactAlbertAlgebra ℝ) : CompactAlbertAlgebra ℝ :=
  ⟨![c ^ 2 * A.diag 0 + s ^ 2 * A.diag 1 - c * s * CayleyDickson.trace (A.offDiag 2),
      s ^ 2 * A.diag 0 + c ^ 2 * A.diag 1 + c * s * CayleyDickson.trace (A.offDiag 2),
      A.diag 2],
    ![s • star (A.offDiag 1) + c • A.offDiag 0,
      c • A.offDiag 1 - s • star (A.offDiag 0),
      (c * s * (A.diag 0 - A.diag 1)) • 1 + c ^ 2 • A.offDiag 2 - s ^ 2 • star (A.offDiag 2)]⟩

private theorem rot01Fun_add (c s : ℝ) (A B : CompactAlbertAlgebra ℝ) :
    rot01Fun c s (A + B) = rot01Fun c s A + rot01Fun c s B := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i <;> simp [rot01Fun, map_add] <;> ring
  · match i with
    | 0 => simp [rot01Fun, star_add, smul_add]; module
    | 1 => simp [rot01Fun, star_add, smul_add]; module
    | 2 => simp [rot01Fun, star_add, smul_add]; module

private theorem rot01Fun_smul (c s r : ℝ) (A : CompactAlbertAlgebra ℝ) :
    rot01Fun c s (r • A) = r • rot01Fun c s A := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i <;> simp [rot01Fun, _root_.map_smul, smul_eq_mul] <;> ring
  · match i with
    | 0 => simp [rot01Fun, CayleyDickson.star_smul, smul_add, smul_smul]; module
    | 1 => simp [rot01Fun, CayleyDickson.star_smul, smul_sub, smul_smul]; module
    | 2 => simp [rot01Fun, CayleyDickson.star_smul, smul_sub, smul_add, smul_smul]; module

private theorem rot01Fun_offDiag_two (c s : ℝ) (hc : c ^ 2 + s ^ 2 = 1)
    (A : CompactAlbertAlgebra ℝ) :
    (rot01Fun c s A).offDiag 2 =
      A.offDiag 2 +
        (c * s * (A.diag 0 - A.diag 1) - s ^ 2 * CayleyDickson.trace (A.offDiag 2)) • 1 := by
  change (c * s * (A.diag 0 - A.diag 1)) • 1 + c ^ 2 • A.offDiag 2 - s ^ 2 • star (A.offDiag 2) =
    A.offDiag 2 + (c * s * (A.diag 0 - A.diag 1) - s ^ 2 * CayleyDickson.trace (A.offDiag 2)) • 1
  rw [CayleyDickson.star_eq_trace_smul_one_sub (A.offDiag 2), smul_sub, smul_smul,
    show c ^ 2 = 1 - s ^ 2 by linarith]
  module

private theorem rot01Fun_comp (c s : ℝ) (hc : c ^ 2 + s ^ 2 = 1) (A : CompactAlbertAlgebra ℝ) :
    rot01Fun c (-s) (rot01Fun c s A) = A := by
  have hc_neg : c ^ 2 + (-s) ^ 2 = 1 := by simpa only [neg_sq] using hc
  set B := rot01Fun c s A
  have hB2 := rot01Fun_offDiag_two c s hc A
  have htrB2 : CayleyDickson.trace (B.offDiag 2) =
      (c ^ 2 - s ^ 2) * CayleyDickson.trace (A.offDiag 2) + 2 * c * s * (A.diag 0 - A.diag 1) := by
    rw [hB2, map_add, _root_.map_smul, CayleyDickson.trace_one, smul_eq_mul]
    linear_combination -CayleyDickson.trace (A.offDiag 2) * hc
  have hBd0 : B.diag 0 =
      c ^ 2 * A.diag 0 + s ^ 2 * A.diag 1 - c * s * CayleyDickson.trace (A.offDiag 2) := rfl
  have hBd1 : B.diag 1 =
      s ^ 2 * A.diag 0 + c ^ 2 * A.diag 1 + c * s * CayleyDickson.trace (A.offDiag 2) := rfl
  have hc2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hc, one_pow]
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · match i with
    | 0 =>
      change c ^ 2 * B.diag 0 + (-s) ^ 2 * B.diag 1 -
          c * (-s) * CayleyDickson.trace (B.offDiag 2) = A.diag 0
      rw [hBd0, hBd1, htrB2]; linear_combination A.diag 0 * hc2
    | 1 =>
      change (-s) ^ 2 * B.diag 0 + c ^ 2 * B.diag 1 +
          c * (-s) * CayleyDickson.trace (B.offDiag 2) = A.diag 1
      rw [hBd0, hBd1, htrB2]; linear_combination A.diag 1 * hc2
    | 2 => rfl
  · match i with
    | 0 =>
      change (-s) • star (c • A.offDiag 1 - s • star (A.offDiag 0)) +
          c • (s • star (A.offDiag 1) + c • A.offDiag 0) = A.offDiag 0
      simp only [star_sub, CayleyDickson.star_smul, star_star, smul_sub, smul_add, smul_smul,
        show c * c = 1 - s ^ 2 by nlinarith]
      module
    | 1 =>
      change c • (c • A.offDiag 1 - s • star (A.offDiag 0)) -
          (-s) • star (s • star (A.offDiag 1) + c • A.offDiag 0) = A.offDiag 1
      simp only [star_add, CayleyDickson.star_smul, star_star, smul_sub, smul_add, smul_smul,
        show c * c = 1 - s ^ 2 by nlinarith]
      module
    | 2 =>
      change (rot01Fun c (-s) B).offDiag 2 = A.offDiag 2
      rw [rot01Fun_offDiag_two c (-s) hc_neg B, htrB2, hB2, hBd0, hBd1]
      have hcoef : (c * s * (A.diag 0 - A.diag 1) - s ^ 2 * CayleyDickson.trace (A.offDiag 2)) +
          (c * (-s) * ((c ^ 2 * A.diag 0 + s ^ 2 * A.diag 1 -
            c * s * CayleyDickson.trace (A.offDiag 2)) -
            (s ^ 2 * A.diag 0 + c ^ 2 * A.diag 1 + c * s * CayleyDickson.trace (A.offDiag 2))) -
          (-s) ^ 2 * ((c ^ 2 - s ^ 2) * CayleyDickson.trace (A.offDiag 2) +
            2 * c * s * (A.diag 0 - A.diag 1))) = 0 := by
        linear_combination (-(c * s * (A.diag 0 - A.diag 1)) +
          s ^ 2 * CayleyDickson.trace (A.offDiag 2)) * hc
      rw [add_assoc, ← add_smul, hcoef, zero_smul, add_zero]

private theorem rot01Fun_mul_diag (c s : ℝ) (hc : c ^ 2 + s ^ 2 = 1)
    (A B : CompactAlbertAlgebra ℝ) :
    ∀ i : Fin 3, (rot01Fun c s (A * B)).diag i = (rot01Fun c s A * rot01Fun c s B).diag i := by
  set A' := rot01Fun c s A
  set B' := rot01Fun c s B
  have hA2 := rot01Fun_offDiag_two c s hc A
  have hB2 := rot01Fun_offDiag_two c s hc B
  set α : ℝ := c * s * (A.diag 0 - A.diag 1) - s ^ 2 * CayleyDickson.trace (A.offDiag 2)
  set β : ℝ := c * s * (B.diag 0 - B.diag 1) - s ^ 2 * CayleyDickson.trace (B.offDiag 2)
  have htr_A1_star : CayleyDickson.trace (A'.offDiag 1 * star (B'.offDiag 1)) =
      c ^ 2 * CayleyDickson.trace (A.offDiag 1 * star (B.offDiag 1)) +
      s ^ 2 * CayleyDickson.trace (A.offDiag 0 * star (B.offDiag 0)) -
      c * s * (CayleyDickson.trace (A.offDiag 0 * B.offDiag 1) +
        CayleyDickson.trace (B.offDiag 0 * A.offDiag 1)) := by
    simp only [A', B', rot01Fun, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      star_sub, CayleyDickson.star_smul, star_star, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, map_sub, _root_.map_smul, smul_eq_mul, trace_star_mul]
    rw [CayleyDickson.trace_mul_comm (A.offDiag 1) (B.offDiag 0)]
    ring
  have htr_A0_star : CayleyDickson.trace (A'.offDiag 0 * star (B'.offDiag 0)) =
      s ^ 2 * CayleyDickson.trace (A.offDiag 1 * star (B.offDiag 1)) +
      c ^ 2 * CayleyDickson.trace (A.offDiag 0 * star (B.offDiag 0)) +
      c * s * (CayleyDickson.trace (A.offDiag 0 * B.offDiag 1) +
        CayleyDickson.trace (B.offDiag 0 * A.offDiag 1)) := by
    simp only [A', B', rot01Fun, Fin.isValue, Matrix.cons_val_zero,
      star_add, CayleyDickson.star_smul, star_star, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, map_add, _root_.map_smul, smul_eq_mul, trace_star_mul]
    rw [CayleyDickson.trace_mul_comm (A.offDiag 1) (B.offDiag 0)]
    ring
  have ht01 : CayleyDickson.trace (A'.offDiag 0 * star (B'.offDiag 0)) +
      CayleyDickson.trace (A'.offDiag 1 * star (B'.offDiag 1)) =
      CayleyDickson.trace (A.offDiag 0 * star (B.offDiag 0)) +
      CayleyDickson.trace (A.offDiag 1 * star (B.offDiag 1)) := by
    rw [htr_A0_star, htr_A1_star]
    linear_combination (CayleyDickson.trace (A.offDiag 0 * star (B.offDiag 0)) +
      CayleyDickson.trace (A.offDiag 1 * star (B.offDiag 1))) * hc
  have ht2_part : CayleyDickson.trace (A'.offDiag 2 * star (B'.offDiag 2)) =
      CayleyDickson.trace (A.offDiag 2 * star (B.offDiag 2)) +
      α * CayleyDickson.trace (B.offDiag 2) + β * CayleyDickson.trace (A.offDiag 2) +
      2 * α * β := by
    change CayleyDickson.trace ((rot01Fun c s A).offDiag 2 *
      star ((rot01Fun c s B).offDiag 2)) = _
    rw [hA2, hB2]
    simp only [star_add, CayleyDickson.star_smul, star_one, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_add, _root_.map_smul,
      CayleyDickson.trace_one, CayleyDickson.trace_star, smul_eq_mul]
    ring
  have htr_off2 : CayleyDickson.trace ((A * B).offDiag 2) =
      ⅟2 * ((A.diag 0 + A.diag 1) * CayleyDickson.trace (B.offDiag 2) +
        (B.diag 0 + B.diag 1) * CayleyDickson.trace (A.offDiag 2) +
        CayleyDickson.trace (A.offDiag 0 * B.offDiag 1) +
        CayleyDickson.trace (B.offDiag 0 * A.offDiag 1)) := by
    simp only [mul_offDiag, Fin.isValue, Fin.reduceAdd, _root_.map_smul, map_add, smul_eq_mul,
      CayleyDickson.trace_star]
    ring
  have htwo : (⅟2 : ℝ) = 1 / 2 := by norm_num
  have hc_sub : c ^ 2 = 1 - s ^ 2 := by linarith
  intro i
  match i with
  | 0 =>
    change c ^ 2 * (A * B).diag 0 + s ^ 2 * (A * B).diag 1 -
        c * s * CayleyDickson.trace ((A * B).offDiag 2) =
      A'.diag 0 * B'.diag 0 + ⅟2 * (CayleyDickson.trace (A'.offDiag 1 * star (B'.offDiag 1)) +
        CayleyDickson.trace (A'.offDiag 2 * star (B'.offDiag 2)))
    rw [mul_diag, mul_diag, htr_off2, htr_A1_star, ht2_part]
    simp only [Fin.isValue, Fin.reduceAdd, htwo, A', B', rot01Fun, Matrix.cons_val_zero]
    dsimp only [α, β]
    rw [hc_sub]; ring_nf; rw [hc_sub]; ring
  | 1 =>
    change s ^ 2 * (A * B).diag 0 + c ^ 2 * (A * B).diag 1 +
        c * s * CayleyDickson.trace ((A * B).offDiag 2) =
      A'.diag 1 * B'.diag 1 + ⅟2 * (CayleyDickson.trace (A'.offDiag 2 * star (B'.offDiag 2)) +
        CayleyDickson.trace (A'.offDiag 0 * star (B'.offDiag 0)))
    rw [mul_diag, mul_diag, htr_off2, htr_A0_star, ht2_part]
    simp only [Fin.isValue, Fin.reduceAdd, htwo, A', B', rot01Fun, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    dsimp only [α, β]
    rw [hc_sub]; ring_nf; rw [hc_sub]; ring
  | 2 =>
    change (A * B).diag 2 =
      A.diag 2 * B.diag 2 + ⅟2 * (CayleyDickson.trace (A'.offDiag 0 * star (B'.offDiag 0)) +
        CayleyDickson.trace (A'.offDiag 1 * star (B'.offDiag 1)))
    rw [mul_diag, ht01]
    simp [Fin.reduceAdd]

private theorem rot01Fun_mul_offDiag (c s : ℝ) (hc : c ^ 2 + s ^ 2 = 1)
    (A B : CompactAlbertAlgebra ℝ) :
    ∀ i : Fin 3, (rot01Fun c s (A * B)).offDiag i =
      (rot01Fun c s A * rot01Fun c s B).offDiag i := by
  set A' := rot01Fun c s A
  set B' := rot01Fun c s B
  have hA2 := rot01Fun_offDiag_two c s hc A
  have hB2 := rot01Fun_offDiag_two c s hc B
  set α : ℝ := c * s * (A.diag 0 - A.diag 1) - s ^ 2 * CayleyDickson.trace (A.offDiag 2)
  set β : ℝ := c * s * (B.diag 0 - B.diag 1) - s ^ 2 * CayleyDickson.trace (B.offDiag 2)
  have hc_sub : c ^ 2 = 1 - s ^ 2 := by linarith
  have htwo : (⅟2 : ℝ) = 1 / 2 := by norm_num
  have hstar_comm : ∀ x y : DivisionOctonionReal,
      star (star x * y) = CayleyDickson.trace y • x - y * x := fun x y ↦ by
    rw [star_mul, star_star, CayleyDickson.star_eq_trace_smul_one_sub y, sub_mul, smul_mul_assoc,
      one_mul]
  have hcomm_star : ∀ x y : DivisionOctonionReal,
      star (x * star y) = CayleyDickson.trace x • y - y * x := fun x y ↦ by
    rw [star_mul, star_star, CayleyDickson.star_eq_trace_smul_one_sub x, mul_sub, mul_smul_comm,
      mul_one]
  have hαc : α * c = (1 - s ^ 2) * s * (A.diag 0 - A.diag 1) -
      c * s ^ 2 * CayleyDickson.trace (A.offDiag 2) := by
    dsimp only [α]; linear_combination s * (A.diag 0 - A.diag 1) * hc
  have hβc : β * c = (1 - s ^ 2) * s * (B.diag 0 - B.diag 1) -
      c * s ^ 2 * CayleyDickson.trace (B.offDiag 2) := by
    dsimp only [β]; linear_combination s * (B.diag 0 - B.diag 1) * hc
  intro i
  match i with
  | 0 =>
    change s • star ((A * B).offDiag 1) + c • (A * B).offDiag 0 =
      ⅟2 • ((A'.diag 1 + A.diag 2) • B'.offDiag 0 + (B'.diag 1 + B.diag 2) • A'.offDiag 0 +
        star (A'.offDiag 1 * B'.offDiag 2 + B'.offDiag 1 * A'.offDiag 2))
    rw [mul_offDiag, mul_offDiag, hB2, hA2]
    dsimp only [A', B', rot01Fun, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons]
    have hprod : star ((c • A.offDiag 1 - s • star (A.offDiag 0)) * (B.offDiag 2 + β • 1) +
          (c • B.offDiag 1 - s • star (B.offDiag 0)) * (A.offDiag 2 + α • 1)) =
        c • star (A.offDiag 1 * B.offDiag 2 + B.offDiag 1 * A.offDiag 2) -
        s • (CayleyDickson.trace (B.offDiag 2) • A.offDiag 0 - B.offDiag 2 * A.offDiag 0 +
          (CayleyDickson.trace (A.offDiag 2) • B.offDiag 0 - A.offDiag 2 * B.offDiag 0)) +
        (β * c) • star (A.offDiag 1) - (β * s) • A.offDiag 0 +
        (α * c) • star (B.offDiag 1) - (α * s) • B.offDiag 0 := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, star_add,
        star_sub, CayleyDickson.star_smul, star_star, hstar_comm]
      module
    rw [hprod, hαc, hβc]
    have hA1c : (s ^ 2 * A.diag 0 + (1 - s ^ 2) * A.diag 1 +
          c * s * CayleyDickson.trace (A.offDiag 2) + A.diag 2) * c =
        (s ^ 2 * A.diag 0 + (1 - s ^ 2) * A.diag 1 + A.diag 2) * c +
        (1 - s ^ 2) * s * CayleyDickson.trace (A.offDiag 2) := by
      linear_combination s * CayleyDickson.trace (A.offDiag 2) * hc
    have hB1c : (s ^ 2 * B.diag 0 + (1 - s ^ 2) * B.diag 1 +
          c * s * CayleyDickson.trace (B.offDiag 2) + B.diag 2) * c =
        (s ^ 2 * B.diag 0 + (1 - s ^ 2) * B.diag 1 + B.diag 2) * c +
        (1 - s ^ 2) * s * CayleyDickson.trace (B.offDiag 2) := by
      linear_combination s * CayleyDickson.trace (B.offDiag 2) * hc
    dsimp only [α, β]
    simp only [star_add, CayleyDickson.star_smul, star_star, smul_add, smul_sub,
      smul_smul, htwo, hc_sub]
    rw [hA1c, hB1c]
    module
  | 1 =>
    change c • (A * B).offDiag 1 - s • star ((A * B).offDiag 0) =
      ⅟2 • ((A.diag 2 + A'.diag 0) • B'.offDiag 1 + (B.diag 2 + B'.diag 0) • A'.offDiag 1 +
        star (A'.offDiag 2 * B'.offDiag 0 + B'.offDiag 2 * A'.offDiag 0))
    rw [mul_offDiag, mul_offDiag, hA2, hB2]
    dsimp only [A', B', rot01Fun, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons]
    have hprod : star ((A.offDiag 2 + α • 1) * (s • star (B.offDiag 1) + c • B.offDiag 0) +
          (B.offDiag 2 + β • 1) * (s • star (A.offDiag 1) + c • A.offDiag 0)) =
        s • (CayleyDickson.trace (A.offDiag 2) • B.offDiag 1 - B.offDiag 1 * A.offDiag 2 +
          (CayleyDickson.trace (B.offDiag 2) • A.offDiag 1 - A.offDiag 1 * B.offDiag 2)) +
        c • star (A.offDiag 2 * B.offDiag 0 + B.offDiag 2 * A.offDiag 0) +
        (α * s) • B.offDiag 1 + (α * c) • star (B.offDiag 0) +
        (β * s) • A.offDiag 1 + (β * c) • star (A.offDiag 0) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, star_add,
        CayleyDickson.star_smul, star_star, hcomm_star]
      module
    rw [hprod, hαc, hβc]
    have hA0c : (A.diag 2 + ((1 - s ^ 2) * A.diag 0 + s ^ 2 * A.diag 1 -
          c * s * CayleyDickson.trace (A.offDiag 2))) * c =
        (A.diag 2 + (1 - s ^ 2) * A.diag 0 + s ^ 2 * A.diag 1) * c -
        (1 - s ^ 2) * s * CayleyDickson.trace (A.offDiag 2) := by
      linear_combination -s * CayleyDickson.trace (A.offDiag 2) * hc
    have hB0c : (B.diag 2 + ((1 - s ^ 2) * B.diag 0 + s ^ 2 * B.diag 1 -
          c * s * CayleyDickson.trace (B.offDiag 2))) * c =
        (B.diag 2 + (1 - s ^ 2) * B.diag 0 + s ^ 2 * B.diag 1) * c -
        (1 - s ^ 2) * s * CayleyDickson.trace (B.offDiag 2) := by
      linear_combination -s * CayleyDickson.trace (B.offDiag 2) * hc
    dsimp only [α, β]
    simp only [star_add, CayleyDickson.star_smul, star_star, smul_add, smul_sub,
      smul_smul, htwo, hc_sub]
    rw [hA0c, hB0c]
    module
  | 2 =>
    change (rot01Fun c s (A * B)).offDiag 2 =
      ⅟2 • ((A'.diag 0 + A'.diag 1) • B'.offDiag 2 + (B'.diag 0 + B'.diag 1) • A'.offDiag 2 +
        star (A'.offDiag 0 * B'.offDiag 1 + B'.offDiag 0 * A'.offDiag 1))
    rw [rot01Fun_offDiag_two c s hc (A * B)]
    have htr_off2 : CayleyDickson.trace ((A * B).offDiag 2) =
        ⅟2 * ((A.diag 0 + A.diag 1) * CayleyDickson.trace (B.offDiag 2) +
          (B.diag 0 + B.diag 1) * CayleyDickson.trace (A.offDiag 2) +
          CayleyDickson.trace (A.offDiag 0 * B.offDiag 1) +
          CayleyDickson.trace (B.offDiag 0 * A.offDiag 1)) := by
      simp only [mul_offDiag, Fin.isValue, Fin.reduceAdd, _root_.map_smul, map_add, smul_eq_mul,
        CayleyDickson.trace_star]
      ring
    have hstar_sum_a : ∀ x y : DivisionOctonionReal,
        star (star x * y) + star (star y * x) = CayleyDickson.trace (x * star y) • 1 := fun x y ↦ by
      rw [star_mul (star y) x, star_star, add_comm, CayleyDickson.self_add_star (star x * y),
        trace_star_mul]
    have hstar_sum_b : ∀ x y : DivisionOctonionReal,
        star (x * star y) + star (y * star x) = CayleyDickson.trace (x * star y) • 1 := fun x y ↦ by
      rw [star_mul y (star x), star_star, add_comm, CayleyDickson.self_add_star (x * star y)]
    have hd01 : A'.diag 0 + A'.diag 1 = A.diag 0 + A.diag 1 := by
      simp only [A', rot01Fun, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hc_sub]; ring
    have he01 : B'.diag 0 + B'.diag 1 = B.diag 0 + B.diag 1 := by
      simp only [B', rot01Fun, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hc_sub]; ring
    rw [hd01, he01, hA2, hB2, htr_off2, mul_diag, mul_diag, mul_offDiag]
    dsimp only [A', B', rot01Fun, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons]
    have hstar_prod :
        star ((s • star (A.offDiag 1) + c • A.offDiag 0) *
            (c • B.offDiag 1 - s • star (B.offDiag 0)) +
          (s • star (B.offDiag 1) + c • B.offDiag 0) *
            (c • A.offDiag 1 - s • star (A.offDiag 0))) =
        (c * s) • (CayleyDickson.trace (A.offDiag 1 * star (B.offDiag 1)) -
          CayleyDickson.trace (A.offDiag 0 * star (B.offDiag 0))) • 1 +
        (c ^ 2 + s ^ 2) • star (A.offDiag 0 * B.offDiag 1 + B.offDiag 0 * A.offDiag 1) -
        (s ^ 2 * CayleyDickson.trace (A.offDiag 0 * B.offDiag 1 + B.offDiag 0 * A.offDiag 1)) •
          1 := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, star_add,
        star_sub, CayleyDickson.star_smul, smul_smul]
      have h5 := hstar_sum_a (A.offDiag 1) (B.offDiag 1)
      have h6 := hstar_sum_b (A.offDiag 0) (B.offDiag 0)
      have h7 : star (star (A.offDiag 1) * star (B.offDiag 0)) +
          star (star (B.offDiag 1) * star (A.offDiag 0)) =
          B.offDiag 0 * A.offDiag 1 + A.offDiag 0 * B.offDiag 1 := by
        simp [star_mul, star_star]
      have h8 : B.offDiag 0 * A.offDiag 1 + A.offDiag 0 * B.offDiag 1 =
          CayleyDickson.trace (A.offDiag 0 * B.offDiag 1 + B.offDiag 0 * A.offDiag 1) • 1 -
            (star (A.offDiag 0 * B.offDiag 1) + star (B.offDiag 0 * A.offDiag 1)) := by
        rw [← star_add, CayleyDickson.star_eq_trace_smul_one_sub
          (A.offDiag 0 * B.offDiag 1 + B.offDiag 0 * A.offDiag 1), add_comm]
        module
      linear_combination (norm := module) (c * s) • h5 - (c * s) • h6 - (s ^ 2) • h7 -
        (s ^ 2) • h8
    rw [hstar_prod]
    dsimp only [α, β]
    simp only [Fin.isValue, smul_add, smul_sub, smul_smul, add_smul, sub_smul,
      map_add, CayleyDickson.trace_mul_comm (B.offDiag 0) (A.offDiag 1), htwo, hc_sub]
    module

/-- Real `SO(3)` rotation in the `(0, 1)` coordinate plane by angle `θ`. -/
def rot01Aut (θ : ℝ) : JordanAut where
  toLinearEquiv :=
    { toFun := rot01Fun (Real.cos θ) (Real.sin θ)
      invFun := rot01Fun (Real.cos θ) (-Real.sin θ)
      map_add' := rot01Fun_add _ _
      map_smul' := rot01Fun_smul _ _
      left_inv := rot01Fun_comp _ _ (Real.cos_sq_add_sin_sq θ)
      right_inv A := by
        have h := rot01Fun_comp (Real.cos θ) (-Real.sin θ)
          (by simp [Real.cos_sq_add_sin_sq]) A
        simpa only [neg_neg] using h }
  map_mul' A B := CompactAlbertAlgebra.ext
    (funext (rot01Fun_mul_diag _ _ (Real.cos_sq_add_sin_sq θ) A B))
    (funext (rot01Fun_mul_offDiag _ _ (Real.cos_sq_add_sin_sq θ) A B))
  map_trace' A := by
    simp [CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three, rot01Fun]
    linear_combination (A.diag 0 + A.diag 1) * (Real.cos_sq_add_sin_sq θ)

/-- Diagonal entries under `rot01Aut θ`. -/
theorem rot01Aut_diag (θ : ℝ) (A : CompactAlbertAlgebra ℝ) :
    (rot01Aut θ A).diag =
      ![Real.cos θ ^ 2 * A.diag 0 + Real.sin θ ^ 2 * A.diag 1 -
          Real.cos θ * Real.sin θ * CayleyDickson.trace (A.offDiag 2),
        Real.sin θ ^ 2 * A.diag 0 + Real.cos θ ^ 2 * A.diag 1 +
          Real.cos θ * Real.sin θ * CayleyDickson.trace (A.offDiag 2),
        A.diag 2] := by rw [rot01Aut]; rfl

/-- Off-diagonal entries under `rot01Aut θ`. -/
theorem rot01Aut_offDiag (θ : ℝ) (A : CompactAlbertAlgebra ℝ) :
    (rot01Aut θ A).offDiag =
      ![Real.sin θ • star (A.offDiag 1) + Real.cos θ • A.offDiag 0,
        Real.cos θ • A.offDiag 1 - Real.sin θ • star (A.offDiag 0),
        (Real.cos θ * Real.sin θ * (A.diag 0 - A.diag 1)) • 1 +
          Real.cos θ ^ 2 • A.offDiag 2 - Real.sin θ ^ 2 • star (A.offDiag 2)] := by
  rw [rot01Aut]; rfl

/-- Invariance of the `2`-nd diagonal entry under `rot01Aut θ`. -/
@[simp] theorem rot01Aut_diag_two (θ : ℝ) (A : CompactAlbertAlgebra ℝ) :
    (rot01Aut θ A).diag 2 = A.diag 2 := by rw [rot01Aut]; rfl

/-- Inverse of `rot01Aut θ` is `rot01Aut (-θ)`. -/
theorem rot01Aut_symm (θ : ℝ) : (rot01Aut θ).symm = rot01Aut (-θ) := by
  refine JordanAut.ext fun A ↦ ?_
  change rot01Fun (Real.cos θ) (-Real.sin θ) A = rot01Fun (Real.cos (-θ)) (Real.sin (-θ)) A
  simp only [Real.cos_neg, Real.sin_neg]

/-- Real `SO(3)` rotation in the `(1, 2)` coordinate plane by angle `θ`. -/
def rot12Aut (θ : ℝ) : JordanAut := cycleAut.symm.comp ((rot01Aut θ).comp cycleAut)

/-- Definitional unfolding of `rot12Aut`. -/
theorem rot12Aut_def (θ : ℝ) :
    rot12Aut θ = cycleAut.symm.comp ((rot01Aut θ).comp cycleAut) := by rw [rot12Aut]

/-- Inverse of `rot12Aut θ` is `rot12Aut (-θ)`. -/
theorem rot12Aut_symm (θ : ℝ) : (rot12Aut θ).symm = rot12Aut (-θ) := by
  simp [rot12Aut, rot01Aut_symm]

/-- `rot12Aut θ` fixes the canonical base point `basePoint`. -/
@[simp] theorem rot12Aut_toPlane_basePoint (θ : ℝ) :
    (rot12Aut θ).toPlane basePoint = basePoint := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
    fin_cases i <;> simp [rot12Aut, rot01Aut, rot01Fun]

private def triality0Fun (u : DivisionOctonionReal) (A : CompactAlbertAlgebra ℝ) :
    CompactAlbertAlgebra ℝ :=
  ⟨A.diag, ![u * A.offDiag 0 * u, star u * A.offDiag 1, A.offDiag 2 * star u]⟩

private theorem triality0Fun_diag (u : DivisionOctonionReal) (A : CompactAlbertAlgebra ℝ) :
    (triality0Fun u A).diag = A.diag := rfl

private theorem triality0Fun_offDiag (u : DivisionOctonionReal) (A : CompactAlbertAlgebra ℝ) :
    (triality0Fun u A).offDiag =
      ![u * A.offDiag 0 * u, star u * A.offDiag 1, A.offDiag 2 * star u] := rfl

private theorem triality0Fun_left_inv {u : DivisionOctonionReal} (hu : ‖u‖ = 1)
    (A : CompactAlbertAlgebra ℝ) : triality0Fun (star u) (triality0Fun u A) = A := by
  have hn : CayleyDickson.normSq u = 1 := by
    rw [← CayleyDickson.norm_sq_eq_normSq, hu, one_pow]
  refine CompactAlbertAlgebra.ext rfl (funext fun i ↦ ?_)
  match i with
  | 0 =>
    rw [triality0Fun_offDiag, Matrix.cons_val_zero, triality0Fun_offDiag, Matrix.cons_val_zero,
      CayleyDickson.moufang_right, CayleyDickson.star_mul_self, hn, one_smul, one_mul,
      CayleyDickson.mul_mul_star_right, hn, one_smul]
  | 1 =>
    rw [triality0Fun_offDiag, Matrix.cons_val_one, Matrix.cons_val_zero, triality0Fun_offDiag,
      Matrix.cons_val_one, Matrix.cons_val_zero, star_star, CayleyDickson.mul_star_mul_left, hn,
      one_smul]
  | 2 =>
    rw [triality0Fun_offDiag, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      triality0Fun_offDiag, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, star_star,
      CayleyDickson.mul_star_mul_right, hn, one_smul]

private theorem triality0Fun_mul_diag {u : DivisionOctonionReal} (hu : ‖u‖ = 1)
    (A B : CompactAlbertAlgebra ℝ) :
    ∀ i : Fin 3, (triality0Fun u (A * B)).diag i =
      (triality0Fun u A * triality0Fun u B).diag i := by
  have hns : ‖star u‖ = 1 := by simp [hu]
  have htr : ∀ x y : DivisionOctonionReal, CayleyDickson.trace (x * star y) = 2 * ⟪x, y⟫_ℝ :=
    fun x y ↦ by linarith [CayleyDickson.real_inner_eq_trace_mul_star x y]
  have ht0 : CayleyDickson.trace ((u * A.offDiag 0 * u) * star (u * B.offDiag 0 * u)) =
      CayleyDickson.trace (A.offDiag 0 * star (B.offDiag 0)) := by
    rw [htr, htr, CayleyDickson.inner_mul_mul_right, CayleyDickson.inner_mul_mul_left, hu]; ring
  have ht1 : CayleyDickson.trace ((star u * A.offDiag 1) * star (star u * B.offDiag 1)) =
      CayleyDickson.trace (A.offDiag 1 * star (B.offDiag 1)) := by
    rw [htr, htr, CayleyDickson.inner_mul_mul_left, hns]; ring
  have ht2 : CayleyDickson.trace ((A.offDiag 2 * star u) * star (B.offDiag 2 * star u)) =
      CayleyDickson.trace (A.offDiag 2 * star (B.offDiag 2)) := by
    rw [htr, htr, CayleyDickson.inner_mul_mul_right, hns]; ring
  intro i
  rw [triality0Fun_diag, mul_diag, mul_diag, triality0Fun_diag, triality0Fun_diag]
  match i with
  | 0 =>
    simp only [Fin.isValue, Fin.reduceAdd, triality0Fun_offDiag, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
    rw [ht1, ht2]
  | 1 =>
    simp only [Fin.isValue, Fin.reduceAdd, triality0Fun_offDiag, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [ht2, ht0]
  | 2 =>
    simp only [Fin.isValue, Fin.reduceAdd, triality0Fun_offDiag, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [ht0, ht1]

private theorem triality0Fun_mul_offDiag {u : DivisionOctonionReal} (hu : ‖u‖ = 1)
    (A B : CompactAlbertAlgebra ℝ) :
    ∀ i : Fin 3,
      (triality0Fun u (A * B)).offDiag i = (triality0Fun u A * triality0Fun u B).offDiag i := by
  have hn : CayleyDickson.normSq u = 1 := by
    rw [← CayleyDickson.norm_sq_eq_normSq, hu, one_pow]
  intro i
  match i with
  | 0 =>
    have hcross : ∀ x y : DivisionOctonionReal,
        u * star (x * y) * u = star ((star u * x) * (y * star u)) := fun x y ↦ by
      symm
      rw [star_mul (star u * x), star_mul y (star u), star_mul (star u) x, star_star,
        CayleyDickson.moufang_middle, ← star_mul x y]
    rw [triality0Fun_offDiag, Matrix.cons_val_zero, mul_offDiag, mul_offDiag]
    simp only [Fin.isValue, Fin.reduceAdd, triality0Fun_diag, triality0Fun_offDiag,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, star_add]
    rw [hcross, hcross]
  | 1 =>
    have hcross : ∀ x y : DivisionOctonionReal,
        star u * star (x * y) = star ((x * star u) * (u * y * u)) := fun x y ↦ by
      symm
      rw [star_mul (x * star u), star_mul (u * y) u, star_mul u y, star_mul x (star u),
        star_star, ← CayleyDickson.flexible, CayleyDickson.moufang_left,
        CayleyDickson.star_mul_mul_left, hn, one_smul, ← star_mul]
    rw [triality0Fun_offDiag, Matrix.cons_val_one, Matrix.cons_val_zero, mul_offDiag, mul_offDiag]
    simp only [Fin.isValue, Fin.reduceAdd, triality0Fun_diag, triality0Fun_offDiag,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons,
      Matrix.head_cons, mul_smul_comm, mul_add, star_add]
    rw [hcross, hcross]
  | 2 =>
    have hcross : ∀ x y : DivisionOctonionReal,
        star (x * y) * star u = star ((u * x * u) * (star u * y)) := fun x y ↦ by
      symm
      rw [star_mul (u * x * u), star_mul (u * x) u, star_mul u x, star_mul (star u) y,
        star_star, ← CayleyDickson.flexible, CayleyDickson.moufang_right,
        CayleyDickson.mul_mul_star_right, hn, one_smul, ← star_mul]
    rw [triality0Fun_offDiag, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      mul_offDiag, mul_offDiag]
    simp only [Fin.isValue, Fin.reduceAdd, triality0Fun_diag, triality0Fun_offDiag,
      Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.tail_cons,
      Matrix.head_cons, smul_mul_assoc, add_mul, star_add]
    rw [hcross, hcross]

/-- Moufang triality automorphism `T₀(u)` for a unit octonion `‖u‖ = 1`, acting on off-diagonal
entries by `(x₀, x₁, x₂) ↦ (u * x₀ * u, star u * x₁, x₂ * star u)`. -/
def triality0 (u : DivisionOctonionReal) (hu : ‖u‖ = 1) : JordanAut where
  toLinearEquiv :=
    { toFun := triality0Fun u
      invFun := triality0Fun (star u)
      map_add' A B := by
        refine CompactAlbertAlgebra.ext rfl (funext fun i ↦ ?_)
        fin_cases i <;> simp [triality0Fun, mul_add, add_mul]
      map_smul' r A := by
        refine CompactAlbertAlgebra.ext rfl (funext fun i ↦ ?_)
        fin_cases i <;> simp [triality0Fun, mul_smul_comm, smul_mul_assoc]
      left_inv := triality0Fun_left_inv hu
      right_inv A := by
        have h := triality0Fun_left_inv (u := star u) (by simpa using hu) A
        simpa only [star_star] using h }
  map_mul' A B := CompactAlbertAlgebra.ext
    (funext (triality0Fun_mul_diag hu A B))
    (funext (triality0Fun_mul_offDiag hu A B))
  map_trace' A := by simp only [CompactAlbertAlgebra.trace_apply]; rfl

/-- Diagonal entries under `triality0 u hu`. -/
@[simp] theorem triality0_diag (u : DivisionOctonionReal) (hu : ‖u‖ = 1)
    (A : CompactAlbertAlgebra ℝ) : (triality0 u hu A).diag = A.diag := by rw [triality0]; rfl

/-- Off-diagonal entries under `triality0 u hu`. -/
@[simp] theorem triality0_offDiag (u : DivisionOctonionReal) (hu : ‖u‖ = 1)
    (A : CompactAlbertAlgebra ℝ) :
    (triality0 u hu A).offDiag =
      ![u * A.offDiag 0 * u, star u * A.offDiag 1, A.offDiag 2 * star u] := by
  rw [triality0]; rfl

/-- `triality0 u hu` fixes `basePoint`. -/
@[simp] theorem triality0_toPlane_basePoint (u : DivisionOctonionReal) (hu : ‖u‖ = 1) :
    (triality0 u hu).toPlane basePoint = basePoint := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
    fin_cases i <;> simp

/-- Cyclic Moufang triality automorphism `T₁(v)`. -/
def triality1 (v : DivisionOctonionReal) (hv : ‖v‖ = 1) : JordanAut :=
  cycleAut.symm.comp ((triality0 v hv).comp cycleAut)

/-- Diagonal entries under `triality1 v hv`. -/
@[simp] theorem triality1_diag (v : DivisionOctonionReal) (hv : ‖v‖ = 1)
    (A : CompactAlbertAlgebra ℝ) : (triality1 v hv A).diag = A.diag := by
  funext i; fin_cases i <;> simp [triality1]

/-- Off-diagonal entries under `triality1 v hv`. -/
@[simp] theorem triality1_offDiag (v : DivisionOctonionReal) (hv : ‖v‖ = 1)
    (A : CompactAlbertAlgebra ℝ) :
    (triality1 v hv A).offDiag =
      ![A.offDiag 0 * star v, v * A.offDiag 1 * v, star v * A.offDiag 2] := by
  funext i; fin_cases i <;> simp [triality1]

/-- `triality1 v hv` fixes `basePoint`. -/
@[simp] theorem triality1_toPlane_basePoint (v : DivisionOctonionReal) (hv : ‖v‖ = 1) :
    (triality1 v hv).toPlane basePoint = basePoint := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
    fin_cases i <;> simp

/-- Cyclic Moufang triality automorphism `T₂(w)`. -/
def triality2 (w : DivisionOctonionReal) (hw : ‖w‖ = 1) : JordanAut :=
  cycleAut.comp ((triality0 w hw).comp cycleAut.symm)

/-- Diagonal entries under `triality2 w hw`. -/
@[simp] theorem triality2_diag (w : DivisionOctonionReal) (hw : ‖w‖ = 1)
    (A : CompactAlbertAlgebra ℝ) : (triality2 w hw A).diag = A.diag := by
  funext i; fin_cases i <;> simp [triality2]

/-- Off-diagonal entries under `triality2 w hw`. -/
@[simp] theorem triality2_offDiag (w : DivisionOctonionReal) (hw : ‖w‖ = 1)
    (A : CompactAlbertAlgebra ℝ) :
    (triality2 w hw A).offDiag =
      ![star w * A.offDiag 0, A.offDiag 1 * star w, w * A.offDiag 2 * w] := by
  funext i; fin_cases i <;> simp [triality2]

/-- `triality2 w hw` fixes `basePoint`. -/
@[simp] theorem triality2_toPlane_basePoint (w : DivisionOctonionReal) (hw : ‖w‖ = 1) :
    (triality2 w hw).toPlane basePoint = basePoint := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
    fin_cases i <;> simp

/-- Sign-flip Jordan automorphism `T₀(-1)` fixing `basePoint` and negating `offDiag 1, 2`. -/
def signFlipAut : JordanAut := triality0 (-1) (by simp)

/-- `signFlipAut` fixes `basePoint`. -/
@[simp] theorem signFlipAut_toPlane_basePoint : signFlipAut.toPlane basePoint = basePoint := by
  rw [signFlipAut, triality0_toPlane_basePoint]

/-- Jordan automorphisms generated by coordinate permutations `cycleAut`, `swap01Aut`, planar
rotations `rot01Aut θ`, and Moufang triality `triality0 u`. -/
inductive IsGeneratedJordanAut : JordanAut → Prop where
  | id : IsGeneratedJordanAut JordanAut.id
  | cycle : IsGeneratedJordanAut cycleAut
  | swap01 : IsGeneratedJordanAut swap01Aut
  | rot01 (θ : ℝ) : IsGeneratedJordanAut (rot01Aut θ)
  | triality0 (u : DivisionOctonionReal) (hu : ‖u‖ = 1) :
      IsGeneratedJordanAut (OctonionicProjectivePlane.triality0 u hu)
  | comp {Ψ Φ : JordanAut} :
      IsGeneratedJordanAut Ψ → IsGeneratedJordanAut Φ → IsGeneratedJordanAut (Ψ.comp Φ)
  | symm {Φ : JordanAut} : IsGeneratedJordanAut Φ → IsGeneratedJordanAut Φ.symm

/-- `swap12Aut` lies in `IsGeneratedJordanAut`. -/
theorem isGeneratedJordanAut_swap12Aut : IsGeneratedJordanAut swap12Aut :=
  (IsGeneratedJordanAut.cycle.symm).comp
    (IsGeneratedJordanAut.swap01.comp IsGeneratedJordanAut.cycle)

/-- `rot12Aut θ` lies in `IsGeneratedJordanAut`. -/
theorem isGeneratedJordanAut_rot12Aut (θ : ℝ) : IsGeneratedJordanAut (rot12Aut θ) :=
  (IsGeneratedJordanAut.cycle.symm).comp
    ((IsGeneratedJordanAut.rot01 θ).comp IsGeneratedJordanAut.cycle)

/-- `triality1 v hv` lies in `IsGeneratedJordanAut`. -/
theorem isGeneratedJordanAut_triality1 (v : DivisionOctonionReal) (hv : ‖v‖ = 1) :
    IsGeneratedJordanAut (triality1 v hv) :=
  (IsGeneratedJordanAut.cycle.symm).comp
    ((IsGeneratedJordanAut.triality0 v hv).comp IsGeneratedJordanAut.cycle)

/-- `triality2 w hw` lies in `IsGeneratedJordanAut`. -/
theorem isGeneratedJordanAut_triality2 (w : DivisionOctonionReal) (hw : ‖w‖ = 1) :
    IsGeneratedJordanAut (triality2 w hw) :=
  IsGeneratedJordanAut.cycle.comp
    ((IsGeneratedJordanAut.triality0 w hw).comp IsGeneratedJordanAut.cycle.symm)

/-- `signFlipAut` lies in `IsGeneratedJordanAut`. -/
theorem isGeneratedJordanAut_signFlipAut : IsGeneratedJordanAut signFlipAut :=
  IsGeneratedJordanAut.triality0 (-1) (by simp)

private theorem geodesicPoint_mul_self (θ : ℝ) :
    let P : CompactAlbertAlgebra ℝ :=
      ⟨![Real.cos θ ^ 2, Real.sin θ ^ 2, 0], ![0, 0, (Real.sin θ * Real.cos θ) • 1]⟩
    P * P = P ∧ CompactAlbertAlgebra.trace P = 1 := by
  intro P
  have hc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), ?_⟩
  · match i with
    | 0 => rw [CompactAlbertAlgebra.mul_self_diag]; simp [P, CayleyDickson.normSq_smul]
           linear_combination (Real.cos θ ^ 2) * hc
    | 1 => rw [CompactAlbertAlgebra.mul_self_diag]; simp [P, CayleyDickson.normSq_smul]
           linear_combination (Real.sin θ ^ 2) * hc
    | 2 => rw [CompactAlbertAlgebra.mul_self_diag]; simp [P]
  · match i with
    | 0 => rw [CompactAlbertAlgebra.mul_self_offDiag]; simp [P]
    | 1 => rw [CompactAlbertAlgebra.mul_self_offDiag]; simp [P]
    | 2 => rw [CompactAlbertAlgebra.mul_self_offDiag]; simp [P, hc]
  · simp [CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three, P, hc]

/-- Real geodesic ray `θ ↦ [(cos θ : sin θ : 0)]` in `CayleyPlane`. -/
def geodesicPoint (θ : ℝ) : CayleyPlane :=
  ⟨⟨![Real.cos θ ^ 2, Real.sin θ ^ 2, 0], ![0, 0, (Real.sin θ * Real.cos θ) • 1]⟩,
    geodesicPoint_mul_self θ⟩

/-- Diagonal entries of `geodesicPoint θ`. -/
@[simp] theorem geodesicPoint_diag (θ : ℝ) :
    (geodesicPoint θ).1.diag = ![Real.cos θ ^ 2, Real.sin θ ^ 2, 0] := by rw [geodesicPoint]

/-- Off-diagonal entries of `geodesicPoint θ`. -/
@[simp] theorem geodesicPoint_offDiag (θ : ℝ) :
    (geodesicPoint θ).1.offDiag = ![0, 0, (Real.sin θ * Real.cos θ) • 1] := by rw [geodesicPoint]

/-- The geodesic ray starts at `basePoint` when `θ = 0`. -/
@[simp] theorem geodesicPoint_zero : geodesicPoint 0 = basePoint := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
    fin_cases i <;> simp

/-- At `θ = π / 2`, the geodesic ray reaches `diagPoint 1`. -/
@[simp] theorem geodesicPoint_pi_div_two : geodesicPoint (Real.pi / 2) = diagPoint 1 := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
    fin_cases i <;> simp

/-- `signFlipAut` reflects `geodesicPoint θ` to `geodesicPoint (-θ)`. -/
@[simp] theorem signFlipAut_toPlane_geodesicPoint (θ : ℝ) :
    signFlipAut.toPlane (geodesicPoint θ) = geodesicPoint (-θ) := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · fin_cases i <;> simp [signFlipAut]
  · fin_cases i <;> simp [signFlipAut, neg_smul]

end OctonionicProjectivePlane

end
