module

public import PaperLib.Algebra.AlbertAlgebra.CubicJordan
public import TauCeti.Algebra.AlbertAlgebra.Jordan

import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Fin.Basic

/-!
# Split Octonionic Hermitian Model of the Albert Algebra

Characteristic-free Springer--McCrimmon cubic norm structure, functorial base change, compatible
cubic Jordan algebra, universal norm multiplicativity of quadratic operators, and rank-one
diagonal frame idempotents on Zorn's split `27`-dimensional octonionic Hermitian space
`TauCeti.AlbertAlgebra R` over any commutative ring `R`:

1. **Invariants and functorial base change (`\label{def:albert-split-hermitian-invariants}`)**:
   - Coordinatewise functoriality `Octonion.map` (`TauCeti.Octonion R →+* TauCeti.Octonion S`)
     along any ring homomorphism `φ : R →+* S`, commuting with conjugation, norm, trace, and polar
     pairing.
   - The Freudenthal `AlbertAlgebra.adjoint`, symmetric `R`-bilinear trace pairing
     `AlbertAlgebra.traceBilin`, and functorial base change `AlbertAlgebra.map`
     (`TauCeti.AlbertAlgebra R →+ TauCeti.AlbertAlgebra S`) commuting with `1`, scalar
     multiplication, `det`, `spur`, `trace`, `adjoint`, `traceBilin`,
     `CubicJordan.freudenthalProd`, and `CubicJordan.springerQuadOp`.
2. **Cubic norm structure instance (`\label{thm:albert-split-hermitian-cubic-norm}`)**:
   - Over every commutative ring `R` (including characteristic `2` and `3`), we prove
     `adjoint (adjoint A) = A.det • A` via the middle Moufang and conjugation-cancellation
     identities of `TauCeti.Octonion R`, and transfer all remaining `CubicJordan.CubicNorm` axioms
     from the universal polynomial domain `MvPolynomial (Fin 54) ℤ ↪ MvPolynomial (Fin 54) ℚ`.
3. **Compatible cubic Jordan algebra, invertibility, and universal `det (U_A B)`
   (`\label{cor:albert-split-hermitian-cubic-jordan}`)**:
   - Over every commutative ring `R`, `(CubicJordan.springerQuadOp R A B).det = A.det ^ 2 * B.det`.
   - When `Invertible (2 : R)`, `TauCeti.AlbertAlgebra R` satisfies `CubicJordan.IsCubicJordan`,
     yielding
     `CommJordan.quadOp R A B = trace (A * B) • A - CubicJordan.freudenthalProd R (adjoint A) B`,
     `(CommJordan.quadOp R A B).det = A.det ^ 2 * B.det`, and Jordan invertibility iff
     `IsUnit A.det` with unique inverse `(↑h.unit⁻¹ : R) • adjoint A`.
4. **Rank-one diagonal frame idempotents and separation witnesses
   (`\label{prop:albert-split-hermitian-rank-one-idempotents}`)**:
   - Each `diagIdempotent R i` (`i : Fin 3`) is a rank-one idempotent and Freudenthal white point
     over any commutative ring `R`, accompanied by `[Nontrivial R]` separation witnesses.

## Main declarations

- `Octonion.map`, `Octonion.map_conj`, `Octonion.norm_map`, `Octonion.trace_map`,
  `Octonion.polar_map`
- `AlbertAlgebra.adjoint`, `AlbertAlgebra.traceBilin`, `AlbertAlgebra.map`,
  `AlbertAlgebra.adjoint_adjoint`, `AlbertAlgebra.instCubicNorm`,
  `AlbertAlgebra.det_springerQuadOp`
- `AlbertAlgebra.instIsCubicJordan`, `AlbertAlgebra.quadOp_apply_eq`,
  `AlbertAlgebra.det_quadOp`, `AlbertAlgebra.isJordanInverse_iff_eq_inv_smul_adjoint`,
  `AlbertAlgebra.isJordanInvertible_iff_isUnit_det`
- `AlbertAlgebra.isRankOneIdempotent_diagIdempotent`,
  `AlbertAlgebra.isFreudenthalPoint_diagIdempotent`,
  `AlbertAlgebra.exists_det_eq_zero_and_adjoint_ne_zero`,
  `AlbertAlgebra.exists_isRankOneIdempotent_and_not_isJordanInvertible`
-/

public section

/-! ### 1. Functorial base change of Zorn's split octonion algebra -/

namespace Octonion

open TauCeti.Octonion

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Coordinatewise functoriality of Zorn's split octonion algebra along `φ : R →+* S`. -/
def map (φ : R →+* S) : TauCeti.Octonion R →+* TauCeti.Octonion S where
  toFun x := ⟨φ x.a, φ x.b, fun i ↦ φ (x.v i), fun i ↦ φ (x.w i)⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext i
    · simp [Matrix.vec3_dotProduct]
    · simp [Matrix.vec3_dotProduct]
    · fin_cases i <;> simp [cross_apply]
    · fin_cases i <;> simp [cross_apply]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Definitional unfolding of `Octonion.map`. -/
theorem map_def (φ : R →+* S) (x : TauCeti.Octonion R) :
    map φ x = ⟨φ x.a, φ x.b, fun i ↦ φ (x.v i), fun i ↦ φ (x.w i)⟩ := by rfl

/-- First scalar entry `a` of `Octonion.map φ x`. -/
@[simp, grind =] theorem map_a (φ : R →+* S) (x : TauCeti.Octonion R) :
    (map φ x).a = φ x.a := by rfl

/-- Second scalar entry `b` of `Octonion.map φ x`. -/
@[simp, grind =] theorem map_b (φ : R →+* S) (x : TauCeti.Octonion R) :
    (map φ x).b = φ x.b := by rfl

/-- Upper vector entry `v i` of `Octonion.map φ x`. -/
@[simp, grind =] theorem map_v (φ : R →+* S) (x : TauCeti.Octonion R) (i : Fin 3) :
    (map φ x).v i = φ (x.v i) := by rfl

/-- Lower vector entry `w i` of `Octonion.map φ x`. -/
@[simp, grind =] theorem map_w (φ : R →+* S) (x : TauCeti.Octonion R) (i : Fin 3) :
    (map φ x).w i = φ (x.w i) := by rfl

/-- `Octonion.map` of the identity ring homomorphism is the identity. -/
@[simp] theorem map_id : map (RingHom.id R) = RingHom.id (TauCeti.Octonion R) := by ext <;> rfl

/-- `Octonion.map` preserves composition of ring homomorphisms. -/
@[simp] theorem map_comp (ψ : S →+* T) (φ : R →+* S) :
    Octonion.map (ψ.comp φ) = (Octonion.map ψ).comp (Octonion.map φ) := by ext <;> rfl

/-- `Octonion.map φ` is `φ`-semilinear for scalar multiplication. -/
@[simp, grind =] theorem map_smul (φ : R →+* S) (r : R) (x : TauCeti.Octonion R) :
    map φ (r • x) = φ r • map φ x := by ext <;> simp

/-- `Octonion.map φ` commutes with octonion conjugation `TauCeti.Octonion.conj`. -/
@[simp, grind =] theorem map_conj (φ : R →+* S) (x : TauCeti.Octonion R) :
    map φ (conj x) = conj (map φ x) := by ext <;> simp

/-- `Octonion.map φ` commutes with the split octonion norm `TauCeti.Octonion.norm`. -/
@[simp, grind =] theorem norm_map (φ : R →+* S) (x : TauCeti.Octonion R) :
    norm (map φ x) = φ (norm x) := by simp [norm_def, Matrix.vec3_dotProduct]

/-- Functorial base change commutes with `TauCeti.Octonion.trace`. -/
@[grind =] theorem trace_map (φ : R →+* S) (x : TauCeti.Octonion R) :
    trace (map φ x) = φ (trace x) := by simp

/-- `Octonion.map φ` commutes with the polar form of `TauCeti.Octonion.normQuadraticForm`. -/
@[simp, grind =] theorem polar_map (φ : R →+* S) (x y : TauCeti.Octonion R) :
    QuadraticMap.polar (normQuadraticForm S) (map φ x) (map φ y) =
      φ (QuadraticMap.polar (normQuadraticForm R) x y) := by
  simp only [QuadraticMap.polar, normQuadraticForm_apply, ← map_add, norm_map, map_sub]

end Octonion

/-! ### 2. Freudenthal adjoint, trace pairing, and functorial base change on `AlbertAlgebra` -/

namespace AlbertAlgebra

open TauCeti.AlbertAlgebra

/-- The **Freudenthal adjoint** `A^#` of `A : TauCeti.AlbertAlgebra R` over any commutative
ring `R`. -/
@[irreducible]
def adjoint {R : Type*} [CommRing R] (A : TauCeti.AlbertAlgebra R) : TauCeti.AlbertAlgebra R :=
  ⟨fun i ↦ A.diag (i + 1) * A.diag (i + 2) - TauCeti.Octonion.norm (A.offDiag i),
    fun i ↦ -A.diag i • A.offDiag i +
      TauCeti.Octonion.conj (A.offDiag (i + 1) * A.offDiag (i + 2))⟩

/-- Definitional unfolding of `AlbertAlgebra.adjoint`. -/
theorem adjoint_def {R : Type*} [CommRing R] (A : TauCeti.AlbertAlgebra R) :
    adjoint A = ⟨fun i ↦ A.diag (i + 1) * A.diag (i + 2) - TauCeti.Octonion.norm (A.offDiag i),
      fun i ↦ -A.diag i • A.offDiag i +
        TauCeti.Octonion.conj (A.offDiag (i + 1) * A.offDiag (i + 2))⟩ := by rw [adjoint.eq_1]

/-- `i`-th diagonal entry of the Freudenthal adjoint `AlbertAlgebra.adjoint A`. -/
@[simp, grind =] theorem adjoint_diag {R : Type*} [CommRing R] (A : TauCeti.AlbertAlgebra R)
    (i : Fin 3) :
    (adjoint A).diag i = A.diag (i + 1) * A.diag (i + 2) - TauCeti.Octonion.norm (A.offDiag i) := by
  rw [adjoint_def]

/-- `i`-th off-diagonal octonion entry of the Freudenthal adjoint `AlbertAlgebra.adjoint A`. -/
@[simp, grind =] theorem adjoint_offDiag {R : Type*} [CommRing R] (A : TauCeti.AlbertAlgebra R)
    (i : Fin 3) : (adjoint A).offDiag i =
      -A.diag i • A.offDiag i + TauCeti.Octonion.conj (A.offDiag (i + 1) * A.offDiag (i + 2)) := by
  rw [adjoint_def]

/-- Symmetric `R`-bilinear trace pairing on `TauCeti.AlbertAlgebra R` over any commutative
ring `R`. -/
def traceBilin (R : Type*) [CommRing R] : LinearMap.BilinForm R (TauCeti.AlbertAlgebra R) :=
  LinearMap.mk₂ R (fun A B ↦ ∑ i : Fin 3, A.diag i * B.diag i +
      ∑ i : Fin 3,
        QuadraticMap.polar (TauCeti.Octonion.normQuadraticForm R) (A.offDiag i) (B.offDiag i))
    (fun _ _ _ ↦ by
      simp only [add_diag, add_offDiag, Pi.add_apply, add_mul, QuadraticMap.polar_add_left,
        Finset.sum_add_distrib]; abel)
    (fun _ _ _ ↦ by
      simp only [smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul, mul_assoc,
        QuadraticMap.polar_smul_left, ← Finset.mul_sum, mul_add])
    (fun _ _ _ ↦ by
      simp only [add_diag, add_offDiag, Pi.add_apply, mul_add, QuadraticMap.polar_add_right,
        Finset.sum_add_distrib]; abel)
    (fun _ _ _ ↦ by
      simp only [smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        QuadraticMap.polar_smul_right, ← Finset.mul_sum, mul_add])

/-- Definitional evaluation formula for `AlbertAlgebra.traceBilin`. -/
@[simp, grind =] theorem traceBilin_apply {R : Type*} [CommRing R]
    (A B : TauCeti.AlbertAlgebra R) :
    traceBilin R A B = ∑ i : Fin 3, A.diag i * B.diag i +
      ∑ i : Fin 3,
        QuadraticMap.polar (TauCeti.Octonion.normQuadraticForm R) (A.offDiag i) (B.offDiag i) :=
  by rfl

section MapLemmas

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Functorial base change of `TauCeti.AlbertAlgebra` along `φ : R →+* S`. -/
def map (φ : R →+* S) : TauCeti.AlbertAlgebra R →+ TauCeti.AlbertAlgebra S where
  toFun A := ⟨fun i ↦ φ (A.diag i), fun i ↦ Octonion.map φ (A.offDiag i)⟩
  map_zero' := by ext <;> simp
  map_add' A B := by ext <;> simp

/-- Definitional unfolding of `AlbertAlgebra.map`. -/
theorem map_def (φ : R →+* S) (A : TauCeti.AlbertAlgebra R) :
    map φ A = ⟨fun i ↦ φ (A.diag i), fun i ↦ Octonion.map φ (A.offDiag i)⟩ := by rfl

/-- `i`-th diagonal entry of the base-changed matrix `AlbertAlgebra.map φ A`. -/
@[simp, grind =] theorem map_diag (φ : R →+* S) (A : TauCeti.AlbertAlgebra R) (i : Fin 3) :
    (map φ A).diag i = φ (A.diag i) := by rfl

/-- `i`-th off-diagonal octonion entry of `AlbertAlgebra.map φ A`. -/
@[simp, grind =] theorem map_offDiag (φ : R →+* S) (A : TauCeti.AlbertAlgebra R) (i : Fin 3) :
    (map φ A).offDiag i = Octonion.map φ (A.offDiag i) := by rfl

/-- Base change along `RingHom.id R` is the identity on `TauCeti.AlbertAlgebra R`. -/
@[simp] theorem map_id : map (RingHom.id R) = AddMonoidHom.id (TauCeti.AlbertAlgebra R) := by
  ext A : 1; refine TauCeti.AlbertAlgebra.ext (funext fun _ ↦ rfl) (funext fun _ ↦ by simp)

/-- Base change `AlbertAlgebra.map` preserves composition of ring homomorphisms. -/
@[simp] theorem map_comp (ψ : S →+* T) (φ : R →+* S) :
    AlbertAlgebra.map (ψ.comp φ) = (AlbertAlgebra.map ψ).comp (AlbertAlgebra.map φ) := by
  ext A : 1; refine TauCeti.AlbertAlgebra.ext (funext fun _ ↦ rfl) (funext fun _ ↦ by simp)

/-- Base change `AlbertAlgebra.map φ` preserves the basepoint `1`. -/
@[simp, grind =] theorem map_one (φ : R →+* S) : map φ (1 : TauCeti.AlbertAlgebra R) = 1 :=
  TauCeti.AlbertAlgebra.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- Base change `AlbertAlgebra.map φ` is `φ`-semilinear for scalar multiplication. -/
@[simp, grind =] theorem map_smul (φ : R →+* S) (r : R) (A : TauCeti.AlbertAlgebra R) :
    map φ (r • A) = φ r • map φ A :=
  TauCeti.AlbertAlgebra.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- Base change commutes with `TauCeti.AlbertAlgebra.det`. -/
@[simp, grind =] theorem det_map (φ : R →+* S) (A : TauCeti.AlbertAlgebra R) :
    (map φ A).det = φ A.det := by
  simp only [det_def, map_diag, map_offDiag, Octonion.norm_map, ← map_mul, Octonion.trace_map,
    map_add, map_sub]

/-- Base change commutes with `TauCeti.AlbertAlgebra.spur`. -/
@[simp, grind =] theorem spur_map (φ : R →+* S) (A : TauCeti.AlbertAlgebra R) :
    (map φ A).spur = φ A.spur := by simp [spur_def]

/-- Base change commutes with `TauCeti.AlbertAlgebra.trace`. -/
@[grind =] theorem trace_map (φ : R →+* S) (A : TauCeti.AlbertAlgebra R) :
    (map φ A).trace = φ A.trace := by simp [trace_apply]

/-- Base change commutes with `AlbertAlgebra.adjoint`. -/
@[simp, grind =] theorem adjoint_map (φ : R →+* S) (A : TauCeti.AlbertAlgebra R) :
    adjoint (map φ A) = map φ (adjoint A) :=
  TauCeti.AlbertAlgebra.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- Base change commutes with `AlbertAlgebra.traceBilin`. -/
@[grind =] theorem traceBilin_map (φ : R →+* S) (A B : TauCeti.AlbertAlgebra R) :
    traceBilin S (map φ A) (map φ B) = φ (traceBilin R A B) := by simp [traceBilin_apply]

end MapLemmas

/-! ### 3. Springer--McCrimmon cubic norm structure on `AlbertAlgebra` -/

section CubicNormProofs

private lemma norm_add_eq {R : Type*} [CommRing R] (x y : TauCeti.Octonion R) :
    TauCeti.Octonion.norm (x + y) = TauCeti.Octonion.norm x + TauCeti.Octonion.norm y +
      QuadraticMap.polar (TauCeti.Octonion.normQuadraticForm R) x y := by
  simpa only [TauCeti.Octonion.normQuadraticForm_apply] using
    QuadraticMap.map_add (TauCeti.Octonion.normQuadraticForm R) x y

private lemma mul_conj_mul_left {R : Type*} [CommRing R] (x y : TauCeti.Octonion R) :
    x * (TauCeti.Octonion.conj x * y) = TauCeti.Octonion.norm x • y := by
  simpa only [TauCeti.Octonion.conj_conj, TauCeti.Octonion.norm_conj] using
    TauCeti.Octonion.conj_mul_mul (TauCeti.Octonion.conj x) y

private lemma fp_eq {R : Type*} [CommRing R] (A B : TauCeti.AlbertAlgebra R) :
    adjoint (A + B) - adjoint A - adjoint B =
      ⟨fun i ↦ A.diag (i + 1) * B.diag (i + 2) + B.diag (i + 1) * A.diag (i + 2) -
          QuadraticMap.polar (TauCeti.Octonion.normQuadraticForm R) (A.offDiag i) (B.offDiag i),
        fun i ↦ -A.diag i • B.offDiag i - B.diag i • A.offDiag i +
          TauCeti.Octonion.conj (A.offDiag (i + 1) * B.offDiag (i + 2) +
            B.offDiag (i + 1) * A.offDiag (i + 2))⟩ := by
  refine TauCeti.AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [sub_diag, add_diag, add_offDiag, adjoint_diag, Pi.sub_apply, Pi.add_apply,
      norm_add_eq]; ring
  · simp only [sub_offDiag, add_offDiag, add_diag, adjoint_offDiag, Pi.sub_apply, Pi.add_apply,
      add_mul, mul_add, map_add]; module

private lemma adjoint_smul_aux {R : Type*} [CommRing R] (r : R) (A : TauCeti.AlbertAlgebra R) :
    adjoint (r • A) = r ^ 2 • adjoint A :=
  TauCeti.AlbertAlgebra.ext (funext fun _ ↦ by simp [TauCeti.Octonion.norm_smul]; ring)
    (funext fun _ ↦ by
      simp only [adjoint_offDiag, smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul,
        smul_mul_assoc, mul_smul_comm, smul_smul, LinearMap.map_smul]; module)

private lemma fp_add_left_aux {R : Type*} [CommRing R] (A B C : TauCeti.AlbertAlgebra R) :
    adjoint (A + B + C) - adjoint (A + B) - adjoint C =
      (adjoint (A + C) - adjoint A - adjoint C) + (adjoint (B + C) - adjoint B - adjoint C) := by
  rw [fp_eq (A + B) C, fp_eq A C, fp_eq B C]
  refine TauCeti.AlbertAlgebra.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
  · simp only [add_diag, add_offDiag, Pi.add_apply, QuadraticMap.polar_add_left]; ring
  · simp only [add_diag, add_offDiag, Pi.add_apply, add_mul, mul_add, map_add]; module

private lemma fp_smul_left_aux {R : Type*} [CommRing R] (r : R)
    (A B : TauCeti.AlbertAlgebra R) :
    adjoint (r • A + B) - adjoint (r • A) - adjoint B =
      r • (adjoint (A + B) - adjoint A - adjoint B) := by
  rw [fp_eq (r • A) B, fp_eq A B]
  refine TauCeti.AlbertAlgebra.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
  · simp only [smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul, QuadraticMap.polar_smul_left]
    ring
  · simp only [smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul, smul_mul_assoc,
      mul_smul_comm, map_add, LinearMap.map_smul]; module

private lemma traceBilin_symm_aux {R : Type*} [CommRing R] (A B : TauCeti.AlbertAlgebra R) :
    traceBilin R A B = traceBilin R B A := by
  simp only [traceBilin_apply]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ QuadraticMap.polar_comm _ _ _

private lemma det_add_aux {R : Type*} [CommRing R] (A B : TauCeti.AlbertAlgebra R) :
    (A + B).det = A.det + traceBilin R (adjoint A) B + traceBilin R A (adjoint B) + B.det := by
  simp only [det_def, traceBilin_apply, adjoint_diag, adjoint_offDiag, add_diag, add_offDiag,
    Pi.add_apply, norm_add_eq, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add,
    QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, neg_smul,
    QuadraticMap.polar_neg_left, QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_eq_mul,
    TauCeti.Octonion.polar_normQuadraticForm_conj_left,
    TauCeti.Octonion.polar_normQuadraticForm_conj_right, add_mul, mul_add, map_add,
    ← TauCeti.Octonion.trace_mul_assoc, TauCeti.Octonion.trace_mul_cycle _ _ (A.offDiag 0),
    TauCeti.Octonion.trace_mul_cycle _ _ (B.offDiag 0),
    fun u v ↦ (TauCeti.Octonion.trace_mul_cycle (A.offDiag 0) v u).symm,
    fun u v ↦ (TauCeti.Octonion.trace_mul_cycle (B.offDiag 0) v u).symm]
  ring

private lemma traceBilin_adjoint_self_aux {R : Type*} [CommRing R] (A : TauCeti.AlbertAlgebra R) :
    traceBilin R (adjoint A) A = 3 * A.det := by
  simp only [det_def, traceBilin_apply, adjoint_diag, adjoint_offDiag, Fin.sum_univ_three,
    Fin.isValue, Fin.reduceAdd, zero_add, QuadraticMap.polar_add_left, neg_smul,
    QuadraticMap.polar_neg_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
    TauCeti.Octonion.normQuadraticForm_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    TauCeti.Octonion.polar_normQuadraticForm_conj_left, ← TauCeti.Octonion.trace_mul_assoc,
    TauCeti.Octonion.trace_mul_cycle _ _ (A.offDiag 0),
    fun u v ↦ (TauCeti.Octonion.trace_mul_cycle (A.offDiag 0) v u).symm]
  ring

/-- **Iterated Freudenthal adjoint law** on `TauCeti.AlbertAlgebra R`:
$(A^\#)^\# = (\det A) A$. -/
theorem adjoint_adjoint {R : Type*} [CommRing R] (A : TauCeti.AlbertAlgebra R) :
    adjoint (adjoint A) = A.det • A := by
  refine TauCeti.AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [adjoint_diag, adjoint_offDiag, smul_diag, Pi.smul_apply, smul_eq_mul,
      TauCeti.add_one_add_one_fin_three, TauCeti.add_one_add_two_fin_three,
      TauCeti.add_two_add_one_fin_three, TauCeti.add_two_add_two_fin_three]
    rw [norm_add_eq, neg_smul, TauCeti.Octonion.norm_neg, TauCeti.Octonion.norm_smul,
      TauCeti.Octonion.norm_conj, TauCeti.Octonion.norm_mul, QuadraticMap.polar_neg_left,
      QuadraticMap.polar_smul_left, smul_eq_mul,
      TauCeti.Octonion.polar_normQuadraticForm_conj_right, ← TauCeti.Octonion.trace_mul_assoc,
      det_eq_rotate A i]
    ring
  · simp only [adjoint_diag, adjoint_offDiag, smul_offDiag, Pi.smul_apply,
      TauCeti.add_one_add_one_fin_three, TauCeti.add_one_add_two_fin_three,
      TauCeti.add_two_add_one_fin_three, TauCeti.add_two_add_two_fin_three]
    set x0 := A.offDiag i; set x1 := A.offDiag (i + 1); set x2 := A.offDiag (i + 2)
    have hprod : TauCeti.Octonion.conj ((-A.diag (i + 1) • x1 + TauCeti.Octonion.conj (x2 * x0)) *
        (-A.diag (i + 2) • x2 + TauCeti.Octonion.conj (x0 * x1))) =
        (A.diag (i + 1) * A.diag (i + 2)) • TauCeti.Octonion.conj (x1 * x2) -
          (A.diag (i + 1) * TauCeti.Octonion.norm x1) • x0 -
          (A.diag (i + 2) * TauCeti.Octonion.norm x2) • x0 + (x0 * x1) * (x2 * x0) := by
      simp only [add_mul, mul_add, neg_smul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg,
        smul_smul, TauCeti.Octonion.conj_mul, TauCeti.Octonion.conj_conj, map_add, map_neg,
        LinearMap.map_smul, TauCeti.Octonion.conj_mul_mul, TauCeti.Octonion.mul_mul_conj]
      module
    have hmouf : (x0 * x1) * (x2 * x0) =
        TauCeti.Octonion.trace (x0 * x1 * x2) • x0 -
          TauCeti.Octonion.norm x0 • TauCeti.Octonion.conj (x1 * x2) := by
      rw [TauCeti.Octonion.moufang_middle, TauCeti.Octonion.flexible x0 (x1 * x2)]
      have htr : x1 * x2 * x0 =
          TauCeti.Octonion.trace (x1 * x2 * x0) • 1 - TauCeti.Octonion.conj (x1 * x2 * x0) := by
        rw [TauCeti.Octonion.conj_eq_trace_smul_one_sub]; abel
      have hcyc : TauCeti.Octonion.trace (x1 * x2 * x0) = TauCeti.Octonion.trace (x0 * x1 * x2) :=
        TauCeti.Octonion.trace_mul_cycle x1 x2 x0
      rw [htr, hcyc, mul_sub, mul_smul_comm, mul_one, TauCeti.Octonion.conj_mul, mul_conj_mul_left]
    rw [hprod, hmouf, det_eq_rotate A i]; module

private abbrev Poly54Z := MvPolynomial (Fin 54) ℤ

private abbrev Poly54Q := MvPolynomial (Fin 54) ℚ

private def octFromFun {S : Type*} (f : Fin 8 → S) : TauCeti.Octonion S :=
  ⟨f 0, f 1, ![f 2, f 3, f 4], ![f 5, f 6, f 7]⟩

private def octToFun {S : Type*} (x : TauCeti.Octonion S) : Fin 8 → S :=
  ![x.a, x.b, x.v 0, x.v 1, x.v 2, x.w 0, x.w 1, x.w 2]

private def fromFun27 {S : Type*} (f : Fin 27 → S) : TauCeti.AlbertAlgebra S :=
  ⟨fun i ↦ f ⟨i.val, by omega⟩, fun i ↦ octFromFun (fun k ↦ f ⟨3 + 8 * i.val + k.val, by omega⟩)⟩

private def toFun27 {S : Type*} (A : TauCeti.AlbertAlgebra S) (m : Fin 27) : S :=
  if hm : m.val < 3 then A.diag ⟨m.val, hm⟩
  else octToFun (A.offDiag ⟨(m.val - 3) / 8, by omega⟩) ⟨(m.val - 3) % 8, by omega⟩

private lemma fromFun27_toFun27 {S : Type*} (A : TauCeti.AlbertAlgebra S) :
    fromFun27 (toFun27 A) = A := by
  refine TauCeti.AlbertAlgebra.ext (funext fun i ↦ by fin_cases i <;> rfl) (funext fun i ↦ ?_)
  dsimp only [fromFun27]
  refine Eq.trans ?_ (TauCeti.Octonion.ext rfl rfl (funext fun j ↦ by fin_cases j <;> rfl)
    (funext fun j ↦ by fin_cases j <;> rfl) : octFromFun (octToFun (A.offDiag i)) = A.offDiag i)
  congr 1; funext k; fin_cases i <;> fin_cases k <;> rfl

private noncomputable def genAZ : TauCeti.AlbertAlgebra Poly54Z :=
  fromFun27 (fun m ↦ MvPolynomial.X (Fin.castAdd 27 m))

private noncomputable def genBZ : TauCeti.AlbertAlgebra Poly54Z :=
  fromFun27 (fun m ↦ MvPolynomial.X (Fin.natAdd 27 m))

private lemma exists_eval_gen {R : Type*} [CommRing R] (A B : TauCeti.AlbertAlgebra R) :
    ∃ φ : Poly54Z →+* R, map φ genAZ = A ∧ map φ genBZ = B := by
  let φ : Poly54Z →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Fin.append (toFun27 A) (toFun27 B))
  have hmap : ∀ f : Fin 27 → Poly54Z, map φ (fromFun27 f) = fromFun27 (fun m ↦ φ (f m)) :=
    fun _ ↦ TauCeti.AlbertAlgebra.ext (funext fun _ ↦ rfl) (funext fun _ ↦
      TauCeti.Octonion.ext rfl rfl (funext fun j ↦ by fin_cases j <;> rfl)
        (funext fun j ↦ by fin_cases j <;> rfl))
  exact ⟨φ,
    by rw [genAZ, hmap]; refine Eq.trans ?_ (fromFun27_toFun27 A)
       congr 1; funext m; rw [MvPolynomial.eval₂Hom_X', Fin.append_left],
    by rw [genBZ, hmap]; refine Eq.trans ?_ (fromFun27_toFun27 B)
       congr 1; funext m; rw [MvPolynomial.eval₂Hom_X', Fin.append_right]⟩

private lemma universal_identities (R : Type*) [CommRing R] :
    (∀ A : TauCeti.AlbertAlgebra R, (adjoint A).det = A.det ^ 2) ∧
    (∀ A B : TauCeti.AlbertAlgebra R,
      adjoint (adjoint A + (adjoint (A + B) - adjoint A - adjoint B)) -
          adjoint (adjoint A) - adjoint (adjoint (A + B) - adjoint A - adjoint B) =
        A.det • B + traceBilin R (adjoint A) B • A) ∧
    (∀ A B : TauCeti.AlbertAlgebra R,
      adjoint (A + (adjoint (adjoint A + B) - adjoint (adjoint A) - adjoint B)) -
          adjoint A - adjoint (adjoint (adjoint A + B) - adjoint (adjoint A) - adjoint B) =
        A.det • B + traceBilin R A B • adjoint A) ∧
    (∀ A B : TauCeti.AlbertAlgebra R,
      adjoint (adjoint (A + B) - adjoint A - adjoint B) +
          (adjoint (adjoint A + adjoint B) - adjoint (adjoint A) - adjoint (adjoint B)) =
        traceBilin R (adjoint A) B • B + traceBilin R A (adjoint B) • A) := by
  let ι : Poly54Z →+* Poly54Q := MvPolynomial.map (Int.castRingHom ℚ)
  have hι : Function.Injective ι :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hmapQ_inj : Function.Injective (map ι) := fun _ _ h ↦
    TauCeti.AlbertAlgebra.ext
      (funext fun i ↦ hι (congrFun (congrArg TauCeti.AlbertAlgebra.diag h) i))
      (funext fun i ↦ by
        have hi := congrFun (congrArg TauCeti.AlbertAlgebra.offDiag h) i
        exact TauCeti.Octonion.ext
          (hι (congrArg TauCeti.Octonion.a hi)) (hι (congrArg TauCeti.Octonion.b hi))
          (funext fun k ↦ hι (congrFun (congrArg TauCeti.Octonion.v hi) k))
          (funext fun k ↦ hι (congrFun (congrArg TauCeti.Octonion.w hi) k)))
  have hgenA : genAZ.det ≠ 0 := by
    intro h0
    obtain ⟨φ, h1, -⟩ := exists_eval_gen (1 : TauCeti.AlbertAlgebra ℤ) 0
    have hdet : φ genAZ.det = 1 := by rw [← det_map, h1, det_one]
    rw [h0, map_zero] at hdet; exact zero_ne_one hdet
  exact CubicJordan.universal_cubicNorm_identities
    (NP := det) (adjP := adjoint) (tfP := traceBilin Poly54Z)
    (NQ := det) (adjQ := adjoint) (tfQ := traceBilin Poly54Q)
    (NR := det) (adjR := adjoint) (tfR := traceBilin R)
    hι (map ι) hmapQ_inj (map_smul ι) (det_map ι) (adjoint_map ι) (traceBilin_map ι)
    adjoint_smul_aux fp_add_left_aux fp_smul_left_aux traceBilin_symm_aux det_smul det_add_aux
    traceBilin_adjoint_self_aux adjoint_adjoint genAZ genBZ hgenA
    map (fun φ ↦ map_smul φ) (fun φ ↦ det_map φ) (fun φ ↦ adjoint_map φ)
    (fun φ ↦ traceBilin_map φ) exists_eval_gen

/-- **Springer--McCrimmon cubic norm structure** on `TauCeti.AlbertAlgebra R` over any commutative
ring `R` (including characteristic `2` and `3`). -/
instance instCubicNorm (R : Type*) [CommRing R] :
    CubicJordan.CubicNorm R (TauCeti.AlbertAlgebra R) :=
  { norm := det
    adjoint := adjoint
    traceForm := traceBilin R
    norm_one := det_one
    norm_smul := det_smul
    adjoint_one := by
      exact TauCeti.AlbertAlgebra.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
    adjoint_smul := fun r A ↦ by exact adjoint_smul_aux r A
    freudenthal_add_left := fun A B C ↦ by exact fp_add_left_aux A B C
    freudenthal_smul_left := fun r A B ↦ by exact fp_smul_left_aux r A B
    traceForm_symm := fun A B ↦ by exact traceBilin_symm_aux A B
    traceForm_one_one := by simp [traceBilin_apply]
    one_freudenthal := fun A ↦ by
      rw [fp_eq]
      refine TauCeti.AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun _ ↦ ?_)
      · simp only [sub_diag, smul_diag, one_diag, one_offDiag, traceBilin_apply, Pi.sub_apply,
          Pi.smul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, QuadraticMap.polar_zero_left,
          add_zero, one_mul, mul_one, TauCeti.sum_fin_three_rotate _ i]; ring
      · simp only [sub_offDiag, smul_offDiag, one_diag, one_offDiag, Pi.sub_apply, Pi.one_apply,
          Pi.zero_apply, zero_mul, mul_zero, add_zero, map_zero, smul_zero, zero_sub]; module
    norm_add := fun A B ↦ by exact det_add_aux A B
    traceForm_adjoint_self := fun A ↦ by exact traceBilin_adjoint_self_aux A
    norm_adjoint := by exact (universal_identities R).1
    adjoint_adjoint := adjoint_adjoint
    adjoint_freudenthal_self := by exact (universal_identities R).2.1
    freudenthal_adjoint_self := by exact (universal_identities R).2.2.1
    adjoint_freudenthal_add := by exact (universal_identities R).2.2.2 }

end CubicNormProofs

section CubicBridges

variable {R : Type*} [CommRing R]

/-- `CubicJordan.norm` on `TauCeti.AlbertAlgebra R` equals `TauCeti.AlbertAlgebra.det`. -/
@[simp, grind =] theorem cubicNorm_eq_det (A : TauCeti.AlbertAlgebra R) :
    CubicJordan.norm R A = A.det := by
  rw [CubicJordan.norm_def]; rfl

/-- `CubicJordan.adjoint` on `TauCeti.AlbertAlgebra R` equals `AlbertAlgebra.adjoint`. -/
@[simp, grind =] theorem cubicAdjoint_eq_adjoint (A : TauCeti.AlbertAlgebra R) :
    CubicJordan.adjoint R A = adjoint A := by rw [CubicJordan.adjoint_def]; rfl

/-- `CubicJordan.traceForm` on `TauCeti.AlbertAlgebra R` equals `AlbertAlgebra.traceBilin`. -/
@[simp, grind =] theorem cubicTraceForm_eq_traceBilin (A B : TauCeti.AlbertAlgebra R) :
    CubicJordan.traceForm R A B = traceBilin R A B := by rw [CubicJordan.traceForm_def]; rfl

/-- `CubicJordan.trace` on `TauCeti.AlbertAlgebra R` equals `TauCeti.AlbertAlgebra.trace`. -/
@[simp, grind =] theorem cubicTrace_eq_trace (A : TauCeti.AlbertAlgebra R) :
    CubicJordan.trace R A = A.trace := by
  rw [CubicJordan.trace_apply, cubicTraceForm_eq_traceBilin, traceBilin_apply, trace_apply]; simp

/-- `CubicJordan.spur` on `TauCeti.AlbertAlgebra R` equals `TauCeti.AlbertAlgebra.spur`. -/
@[simp, grind =] theorem cubicSpur_eq_spur (A : TauCeti.AlbertAlgebra R) :
    CubicJordan.spur R A = A.spur := by
  simp only [CubicJordan.spur_def, cubicAdjoint_eq_adjoint, cubicTraceForm_eq_traceBilin,
    traceBilin_apply, one_diag, one_offDiag, adjoint_diag, Pi.one_apply, Pi.zero_apply, one_mul,
    QuadraticMap.polar_zero_left, Finset.sum_const_zero, add_zero, Fin.sum_univ_three, Fin.isValue,
    Fin.reduceAdd, zero_add, spur_def]; ring

/-- Functorial base change commutes with `CubicJordan.freudenthalProd` on
`TauCeti.AlbertAlgebra`. -/
@[simp, grind =] theorem freudenthalProd_map {S : Type*} [CommRing S] (φ : R →+* S)
    (A B : TauCeti.AlbertAlgebra R) : CubicJordan.freudenthalProd S (map φ A) (map φ B) =
      map φ (CubicJordan.freudenthalProd R A B) := by
  simp only [CubicJordan.freudenthalProd_def, cubicAdjoint_eq_adjoint, ← map_add, adjoint_map,
    map_sub]

/-- Functorial base change commutes with `CubicJordan.springerQuadOp` on
`TauCeti.AlbertAlgebra`. -/
@[grind =] theorem springerQuadOp_map {S : Type*} [CommRing S] (φ : R →+* S)
    (A B : TauCeti.AlbertAlgebra R) : CubicJordan.springerQuadOp S (map φ A) (map φ B) =
      map φ (CubicJordan.springerQuadOp R A B) := by
  simp only [CubicJordan.springerQuadOp_apply, cubicTraceForm_eq_traceBilin,
    cubicAdjoint_eq_adjoint, traceBilin_map, adjoint_map, freudenthalProd_map, map_sub, map_smul]

/-- **Universal determinant multiplicativity of Springer's quadratic operator** on
`TauCeti.AlbertAlgebra R` over every commutative ring `R` (including characteristic `2` and `3`):
$\det(U_A(B)) = (\det A)^2 \det B$. -/
theorem det_springerQuadOp (A B : TauCeti.AlbertAlgebra R) :
    (CubicJordan.springerQuadOp R A B).det = A.det ^ 2 * B.det := by
  let ι : Poly54Z →+* Poly54Q := MvPolynomial.map (Int.castRingHom ℚ)
  simpa only [cubicNorm_eq_det] using CubicJordan.universal_norm_springerQuadOp
    (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
    (map ι) (fun x ↦ by simpa only [cubicNorm_eq_det] using det_map ι x) (springerQuadOp_map ι)
    genAZ genBZ map (fun φ x ↦ by simpa only [cubicNorm_eq_det] using det_map φ x)
    (fun φ ↦ springerQuadOp_map φ) exists_eval_gen A B

end CubicBridges

/-! ### 4. Compatible cubic Jordan algebra, invertibility, and rank-one diagonal idempotents -/

/-- When `2` is invertible in `R`, `TauCeti.AlbertAlgebra R` is a compatible cubic Jordan
algebra. -/
instance instIsCubicJordan (R : Type*) [CommRing R] [Invertible (2 : R)] :
    CubicJordan.IsCubicJordan R (TauCeti.AlbertAlgebra R) where
  two_smul_mul A B := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
    rw [CubicJordan.freudenthalProd_def, cubicAdjoint_eq_adjoint, cubicAdjoint_eq_adjoint,
      cubicAdjoint_eq_adjoint, fp_eq, cubicTrace_eq_trace, cubicTrace_eq_trace,
      cubicTraceForm_eq_traceBilin]
    refine TauCeti.AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [smul_diag, mul_diag, add_diag, sub_diag, one_diag, traceBilin_apply, trace_apply,
        Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul,
        TauCeti.Octonion.associated_normQuadraticForm_apply, TauCeti.Octonion.trace_mul_conj,
        TauCeti.sum_fin_three_rotate _ i]
      linear_combination
        (QuadraticMap.polar (TauCeti.Octonion.normQuadraticForm R)
            (A.offDiag (i + 1)) (B.offDiag (i + 1)) +
          QuadraticMap.polar (TauCeti.Octonion.normQuadraticForm R)
            (A.offDiag (i + 2)) (B.offDiag (i + 2))) * h2
    · rw [smul_offDiag, Pi.smul_apply, mul_offDiag, smul_add,
        ← LinearMap.map_smul TauCeti.Octonion.conj, smul_smul, smul_smul, h2, one_smul, one_smul]
      simp only [add_offDiag, sub_offDiag, smul_offDiag, one_offDiag, trace_apply, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, sub_zero,
        TauCeti.sum_fin_three_rotate _ i]; module

section CompatibleJordan

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Formula $U_A(B) = T(A \circ B) A - A^\# \times B$ for `CommJordan.quadOp` on
`TauCeti.AlbertAlgebra R`. -/
theorem quadOp_apply_eq (A B : TauCeti.AlbertAlgebra R) :
    CommJordan.quadOp R A B =
      trace (A * B) • A - CubicJordan.freudenthalProd R (adjoint A) B := by
  rw [CubicJordan.quadOp_apply_eq, ← CubicJordan.trace_mul_eq_traceForm, cubicTrace_eq_trace,
    cubicAdjoint_eq_adjoint]

/-- Determinant multiplicativity $\det(U_A(B)) = (\det A)^2 \det B$ for `CommJordan.quadOp` on
`TauCeti.AlbertAlgebra R` (valid even in characteristic `3`). -/
theorem det_quadOp (A B : TauCeti.AlbertAlgebra R) :
    (CommJordan.quadOp R A B).det = A.det ^ 2 * B.det := by
  rw [CubicJordan.quadOp_eq_springerQuadOp, det_springerQuadOp]

/-- **Sharp Jordan inverse characterization** on `TauCeti.AlbertAlgebra R`. -/
theorem isJordanInverse_iff_eq_inv_smul_adjoint (A B : TauCeti.AlbertAlgebra R) :
    CommJordan.IsJordanInverse R A B ↔
      ∃ h : IsUnit A.det, B = (↑h.unit⁻¹ : R) • adjoint A := by
  simpa only [cubicNorm_eq_det, cubicAdjoint_eq_adjoint] using
    CubicJordan.isJordanInverse_iff_eq_inv_smul_adjoint R A B

/-- **Sharp Jordan invertibility criterion** on `TauCeti.AlbertAlgebra R`: `IsUnit A.det`. -/
theorem isJordanInvertible_iff_isUnit_det (A : TauCeti.AlbertAlgebra R) :
    CommJordan.IsJordanInvertible R A ↔ IsUnit A.det := by
  simpa only [cubicNorm_eq_det] using CubicJordan.isJordanInvertible_iff_isUnit_norm R A

end CompatibleJordan

/-- The Freudenthal adjoint of every diagonal frame idempotent `diagIdempotent R i` vanishes. -/
@[simp, grind =] theorem adjoint_diagIdempotent {R : Type*} [CommRing R] (i : Fin 3) :
    adjoint (diagIdempotent R i) = 0 :=
  TauCeti.AlbertAlgebra.ext (funext fun k ↦ by fin_cases i <;> fin_cases k <;> simp)
    (funext fun _ ↦ by simp)

/-- Each diagonal frame element `diagIdempotent R i` is a rank-one idempotent in
`TauCeti.AlbertAlgebra R` over any commutative ring `R`. -/
theorem isRankOneIdempotent_diagIdempotent (R : Type*) [CommRing R] (i : Fin 3) :
    CubicJordan.IsRankOneIdempotent R (diagIdempotent R i) := by
  rw [CubicJordan.isRankOneIdempotent_iff, cubicAdjoint_eq_adjoint, cubicTrace_eq_trace]
  exact ⟨adjoint_diagIdempotent i, trace_diagIdempotent i⟩

/-- Each diagonal frame element `diagIdempotent R i` is a Freudenthal white point in
`TauCeti.AlbertAlgebra R` over any commutative ring `R`. -/
theorem isFreudenthalPoint_diagIdempotent (R : Type*) [CommRing R] (i : Fin 3) :
    CubicJordan.IsFreudenthalPoint R (diagIdempotent R i) :=
  (isRankOneIdempotent_diagIdempotent R i).isFreudenthalPoint

/-- Over any commutative ring `R`, `TauCeti.AlbertAlgebra R` admits rank-one idempotents. -/
theorem exists_isRankOneIdempotent (R : Type*) [CommRing R] :
    ∃ E : TauCeti.AlbertAlgebra R, CubicJordan.IsRankOneIdempotent R E :=
  ⟨diagIdempotent R 0, isRankOneIdempotent_diagIdempotent R 0⟩

/-- Over any nontrivial commutative ring `R`, `TauCeti.AlbertAlgebra R` contains non-white-point
elements. -/
theorem exists_not_isFreudenthalPoint (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ A : TauCeti.AlbertAlgebra R, ¬ CubicJordan.IsFreudenthalPoint R A :=
  ⟨1, CubicJordan.not_isFreudenthalPoint_one R⟩

/-- Over any nontrivial commutative ring `R`, `E₀ + E₁` has `det = 0` and `adjoint = E₂ ≠ 0`. -/
theorem exists_det_eq_zero_and_adjoint_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ A : TauCeti.AlbertAlgebra R, A.det = 0 ∧ adjoint A ≠ 0 := by
  refine ⟨diagIdempotent R 0 + diagIdempotent R 1, by simp [det_def], ?_⟩
  have hadj : adjoint (diagIdempotent R 0 + diagIdempotent R 1) = diagIdempotent R 2 :=
    TauCeti.AlbertAlgebra.ext (funext fun k ↦ by fin_cases k <;> simp) (funext fun _ ↦ by simp)
  rw [hadj]; intro h0
  have h2 := congrFun (congrArg TauCeti.AlbertAlgebra.diag h0) (2 : Fin 3)
  simp only [diagIdempotent_diag, zero_diag, Pi.single_eq_same, Pi.zero_apply] at h2
  exact one_ne_zero h2

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, `1` is Jordan-invertible
whereas `diagIdempotent R 0` is a rank-one idempotent that is not Jordan-invertible. -/
theorem exists_isRankOneIdempotent_and_not_isJordanInvertible (R : Type*) [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] :
    (∃ A : TauCeti.AlbertAlgebra R, CommJordan.IsJordanInvertible R A) ∧
      ∃ E : TauCeti.AlbertAlgebra R,
        CubicJordan.IsRankOneIdempotent R E ∧ ¬ CommJordan.IsJordanInvertible R E := by
  refine ⟨⟨1, CommJordan.isJordanInvertible_one R⟩, diagIdempotent R 0,
    isRankOneIdempotent_diagIdempotent R 0, ?_⟩
  rw [isJordanInvertible_iff_isUnit_det, ← cubicNorm_eq_det,
    ((CubicJordan.isFreudenthalPoint_iff R _).mp (isFreudenthalPoint_diagIdempotent R 0)).2]
  exact not_isUnit_zero

end AlbertAlgebra

end
