module

public import PaperLib.Geometry.PseudoRiemannian.ParaHermitian
public import Mathlib.Algebra.Lie.Basic

import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Para-Complex Projectors, Nijenhuis Integrability, and Linear Born Geometry

Building on `PaperLib.Geometry.PseudoRiemannian.ParaHermitian`, this module develops the general
algebraic theory of para-complex eigenprojectors, the para-complex Nijenhuis integrability
operator, general linear para-Hermitian pairs, and Born-compatible metric quadruples together with
their para-quaternionic algebra, pullback covariance, `b`-shifts, and structure-group intersections:

1. **Para-complex eigenprojectors**: for any matrix `K` with `K * K = 1` over a commutative ring `R`
   with `2 ∈ Rˣ`, `paraProjPlus K = ⅟2 • (1 + K)` and `paraProjMinus K = ⅟2 • (1 - K)` form
   complementary, mutually orthogonal idempotents projecting onto the `+1` and `-1` eigenspaces of
   `K`.
2. **Para-complex Nijenhuis operator**: on any Lie algebra `L` over `R` (`2 ∈ Rˣ`) equipped with a
   linear involution `K : L →ₗ[R] L` (`K (K x) = x`), the Nijenhuis operator
   `paraNijenhuis K x y = ⁅K x, K y⁆ + ⁅x, y⁆ - K (⁅K x, y⁆ + ⁅x, K y⁆)` vanishes identically if
   and only if both `{x : L | K x = x}` and `{x : L | K x = -x}` are closed under the Lie bracket.
3. **General para-Hermitian pairs, Born structures, pullbacks, and `b`-shifts**:
   `IsParaHermitianPair η K` (`η.IsSymm ∧ K * K = 1 ∧ Kᵀ * η * K = -η`), its fundamental form
   `fundamentalForm η K = Kᵀ * η` (`ωᵀ = -ω`, `Kᵀ * ω = η`, inverse `fundamentalFormInv ηInv K =
   -K * ηInv`, and eigenspace isotropy), `IsBornCompatible η ηInv K G Ginv` encoding
   `η⁻¹ G = G⁻¹ η` and `ω⁻¹ G = -G⁻¹ ω`, its para-quaternionic triple `(I, K, K_ch)`, invariance
   under `η`-isometric pullbacks, exact `b`-shift covariance (`lowerBShift b = [[1, 0], [b, 1]]`),
   and the Born structure-group intersection theorem.

## Main declarations

* `ParaHermitian.paraProjPlus`, `ParaHermitian.paraProjMinus`,
  `ParaHermitian.paraProjPlus_mul_self`, `ParaHermitian.paraProjMinus_mul_self`,
  `ParaHermitian.paraProjPlus_mul_paraProjMinus`,
  `ParaHermitian.mulVec_eq_self_iff_paraProjPlus`,
  `ParaHermitian.mulVec_eq_neg_iff_paraProjMinus`.
* `ParaHermitian.paraNijenhuis`, `ParaHermitian.paraNijenhuis_eq_zero_iff_eigenSubalgebras`.
* `ParaHermitian.IsParaHermitianPair`, `ParaHermitian.fundamentalForm`,
  `ParaHermitian.fundamentalFormInv`, `ParaHermitian.IsParaHermitianPair.transpose_fundamentalForm`,
  `ParaHermitian.IsParaHermitianPair.recover_metric`,
  `ParaHermitian.IsParaHermitianPair.isotropic_pos_eigenspace`,
  `ParaHermitian.IsParaHermitianPair.isotropic_neg_eigenspace`.
* `ParaHermitian.IsBornCompatible`, `ParaHermitian.bornComplexI`, `ParaHermitian.bornChiralK`,
  `ParaHermitian.IsBornCompatible.paraQuaternionic`, `ParaHermitian.IsBornCompatible.pullback`,
  `ParaHermitian.lowerBShift`, `ParaHermitian.paraComplexBShift`, `ParaHermitian.paraKahlerBShift`,
  `ParaHermitian.isBornCompatible_generalizedMetric`,
  `ParaHermitian.born_structure_group_intersection_iff`.

## Literature references

* V. Cruceanu, P. Fortuny, and P. M. Gadea, *A survey on paracomplex geometry*, Rocky Mountain J.
  Math. 26 (1996), 83–115.
* L. Freidel, F. J. Rudolph, and D. Svoboda, *Generalised kinematics for double field theory*, J.
  High Energy Phys. 11 (2017), 175.
* V. E. Marotta and R. J. Szabo, *Para-Hermitian geometry, dualities and generalized flux
  backgrounds*, Fortschr. Phys. 67 (2019), 1800093.
-/

public section

open Matrix

namespace ParaHermitian

/-! ### 1. Para-Complex Eigenprojectors -/

section ProjectorsAdd

variable {R n : Type*} [CommRing R] [Invertible (2 : R)] [DecidableEq n]

/-- Canonical `+1`-eigenprojector `Π₊(K) := ⅟2 • (1 + K)` of an almost para-complex matrix `K`. -/
def paraProjPlus (K : Matrix n n R) : Matrix n n R :=
  ⅟(2 : R) • (1 + K)

theorem paraProjPlus_def (K : Matrix n n R) :
    paraProjPlus K = ⅟(2 : R) • (1 + K) := by rfl

/-- Canonical `-1`-eigenprojector `Π₋(K) := ⅟2 • (1 - K)` of an almost para-complex matrix `K`. -/
def paraProjMinus (K : Matrix n n R) : Matrix n n R :=
  ⅟(2 : R) • (1 - K)

theorem paraProjMinus_def (K : Matrix n n R) :
    paraProjMinus K = ⅟(2 : R) • (1 - K) := by rfl

/-- Completeness `Π₊(K) + Π₋(K) = 1`. -/
@[simp, grind =]
theorem paraProjPlus_add_paraProjMinus (K : Matrix n n R) :
    paraProjPlus K + paraProjMinus K = 1 := by
  rw [paraProjPlus_def, paraProjMinus_def, ← smul_add]
  have h : (1 : Matrix n n R) + K + (1 - K) = (2 : R) • (1 : Matrix n n R) := by
    rw [two_smul]
    abel
  rw [h, invOf_smul_smul]

/-- Difference `Π₊(K) - Π₋(K) = K`. -/
@[simp, grind =]
theorem paraProjPlus_sub_paraProjMinus (K : Matrix n n R) :
    paraProjPlus K - paraProjMinus K = K := by
  rw [paraProjPlus_def, paraProjMinus_def, ← smul_sub]
  have h : (1 : Matrix n n R) + K - (1 - K) = (2 : R) • K := by
    rw [two_smul]
    abel
  rw [h, invOf_smul_smul]

end ProjectorsAdd

section ProjectorsMul

variable {R n : Type*} [CommRing R] [Invertible (2 : R)] [Fintype n] [DecidableEq n]

/-- Idempotence `Π₊(K) * Π₊(K) = Π₊(K)` whenever `K * K = 1`. -/
theorem paraProjPlus_mul_self {K : Matrix n n R} (hK : K * K = 1) :
    paraProjPlus K * paraProjPlus K = paraProjPlus K := by
  rw [paraProjPlus_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hsq : (1 + K) * (1 + K) = (2 : R) • (1 + K) := by
    simp only [add_mul, mul_add, mul_one, one_mul, hK, two_smul]
    abel
  rw [hsq, ← mul_smul, mul_assoc, invOf_mul_self, mul_one]

/-- Idempotence `Π₋(K) * Π₋(K) = Π₋(K)` whenever `K * K = 1`. -/
theorem paraProjMinus_mul_self {K : Matrix n n R} (hK : K * K = 1) :
    paraProjMinus K * paraProjMinus K = paraProjMinus K := by
  rw [paraProjMinus_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hsq : (1 - K) * (1 - K) = (2 : R) • (1 - K) := by
    simp only [sub_mul, mul_sub, mul_one, one_mul, hK, two_smul]
    abel
  rw [hsq, ← mul_smul, mul_assoc, invOf_mul_self, mul_one]

/-- Mutual orthogonality `Π₊(K) * Π₋(K) = 0` whenever `K * K = 1`. -/
theorem paraProjPlus_mul_paraProjMinus {K : Matrix n n R} (hK : K * K = 1) :
    paraProjPlus K * paraProjMinus K = 0 := by
  rw [paraProjPlus_def, paraProjMinus_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h0 : (1 + K) * (1 - K) = (0 : Matrix n n R) := by
    simp only [add_mul, mul_sub, one_mul, mul_one, hK]
    abel
  rw [h0, smul_zero, smul_zero]

/-- Mutual orthogonality `Π₋(K) * Π₊(K) = 0` whenever `K * K = 1`. -/
theorem paraProjMinus_mul_paraProjPlus {K : Matrix n n R} (hK : K * K = 1) :
    paraProjMinus K * paraProjPlus K = 0 := by
  rw [paraProjMinus_def, paraProjPlus_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h0 : (1 - K) * (1 + K) = (0 : Matrix n n R) := by
    simp only [sub_mul, mul_add, one_mul, mul_one, hK]
    abel
  rw [h0, smul_zero, smul_zero]

/-- Eigenvalue relation `K * Π₊(K) = Π₊(K)` whenever `K * K = 1`. -/
theorem mul_paraProjPlus {K : Matrix n n R} (hK : K * K = 1) :
    K * paraProjPlus K = paraProjPlus K := by
  rw [paraProjPlus_def, Algebra.mul_smul_comm, mul_add, mul_one, hK, add_comm]

/-- Eigenvalue relation `K * Π₋(K) = -Π₋(K)` whenever `K * K = 1`. -/
theorem mul_paraProjMinus {K : Matrix n n R} (hK : K * K = 1) :
    K * paraProjMinus K = -paraProjMinus K := by
  rw [paraProjMinus_def, Algebra.mul_smul_comm, mul_sub, mul_one, hK, ← smul_neg, neg_sub]

/-- Characterization `K *ᵥ v = v ↔ Π₊(K) *ᵥ v = v` whenever `K * K = 1`. -/
theorem mulVec_eq_self_iff_paraProjPlus {K : Matrix n n R} (hK : K * K = 1) (v : n → R) :
    K.mulVec v = v ↔ (paraProjPlus K).mulVec v = v := by
  constructor
  · intro hv
    rw [paraProjPlus_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hv,
      ← two_smul R v, invOf_smul_smul]
  · intro hv
    rw [← hv, Matrix.mulVec_mulVec, mul_paraProjPlus hK]

/-- Characterization `K *ᵥ v = -v ↔ Π₋(K) *ᵥ v = v` whenever `K * K = 1`. -/
theorem mulVec_eq_neg_iff_paraProjMinus {K : Matrix n n R} (hK : K * K = 1) (v : n → R) :
    K.mulVec v = -v ↔ (paraProjMinus K).mulVec v = v := by
  constructor
  · intro hv
    rw [paraProjMinus_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hv,
      sub_neg_eq_add, ← two_smul R v, invOf_smul_smul]
  · intro hv
    rw [← hv, Matrix.mulVec_mulVec, mul_paraProjMinus hK, Matrix.neg_mulVec]

end ProjectorsMul

/-! ### 2. Para-Complex Nijenhuis Operator and Eigenbundle Integrability -/

section Nijenhuis

/-- The *para-complex Nijenhuis operator*
`N_K(x, y) := ⁅K x, K y⁆ + ⁅x, y⁆ - K (⁅K x, y⁆ + ⁅x, K y⁆)` associated with a linear endomorphism
`K : L →ₗ[R] L` of a Lie algebra `L`. -/
def paraNijenhuis {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (K : L →ₗ[R] L) (x y : L) : L :=
  ⁅K x, K y⁆ + ⁅x, y⁆ - K (⁅K x, y⁆ + ⁅x, K y⁆)

theorem paraNijenhuis_def {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (K : L →ₗ[R] L) (x y : L) :
    paraNijenhuis K x y = ⁅K x, K y⁆ + ⁅x, y⁆ - K (⁅K x, y⁆ + ⁅x, K y⁆) := by rfl

private lemma paraNijenhuis_add_left {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (K : L →ₗ[R] L) (x₁ x₂ y : L) :
    paraNijenhuis K (x₁ + x₂) y = paraNijenhuis K x₁ y + paraNijenhuis K x₂ y := by
  simp only [paraNijenhuis_def, map_add, add_lie]
  abel

private lemma paraNijenhuis_add_right {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (K : L →ₗ[R] L) (x y₁ y₂ : L) :
    paraNijenhuis K x (y₁ + y₂) = paraNijenhuis K x y₁ + paraNijenhuis K x y₂ := by
  simp only [paraNijenhuis_def, map_add, lie_add]
  abel

/-- **Nijenhuis characterization of para-complex integrability**: over a commutative ring `R` with
`2 ∈ Rˣ`, a linear involution `K : L →ₗ[R] L` (`∀ x, K (K x) = x`) has vanishing Nijenhuis operator
if and only if both its `+1`-eigenspace and `-1`-eigenspace are closed under the Lie bracket. -/
theorem paraNijenhuis_eq_zero_iff_eigenSubalgebras
    {R L : Type*} [CommRing R] [Invertible (2 : R)] [LieRing L] [LieAlgebra R L]
    {K : L →ₗ[R] L} (hK : ∀ x : L, K (K x) = x) :
    (∀ x y : L, paraNijenhuis K x y = 0) ↔
      (∀ x y : L, K x = x → K y = y → K ⁅x, y⁆ = ⁅x, y⁆) ∧
        (∀ x y : L, K x = -x → K y = -y → K ⁅x, y⁆ = -⁅x, y⁆) := by
  constructor
  · intro hN
    refine ⟨fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
    · have h0 := hN x y
      rw [paraNijenhuis_def, hx, hy, ← two_smul R ⁅x, y⁆, map_smul, ← smul_sub] at h0
      have h1 : ⁅x, y⁆ - K ⁅x, y⁆ = 0 := by
        simpa using congrArg (⅟(2 : R) • ·) h0
      exact (sub_eq_zero.mp h1).symm
    · have h0 := hN x y
      simp only [paraNijenhuis_def, hx, hy, neg_lie, lie_neg, neg_neg, map_add, map_neg] at h0
      have hsum : (2 : R) • (⁅x, y⁆ + K ⁅x, y⁆) = 0 := by
        rw [two_smul, ← h0]
        abel
      have h1 : ⁅x, y⁆ + K ⁅x, y⁆ = 0 := by
        simpa using congrArg (⅟(2 : R) • ·) hsum
      exact eq_neg_of_add_eq_zero_right h1
  · rintro ⟨hpos, hneg⟩ x y
    let xP : L := ⅟(2 : R) • (x + K x)
    let xM : L := ⅟(2 : R) • (x - K x)
    let yP : L := ⅟(2 : R) • (y + K y)
    let yM : L := ⅟(2 : R) • (y - K y)
    have hx_split : x = xP + xM := by
      dsimp [xP, xM]
      rw [← smul_add]
      have h : x + K x + (x - K x) = (2 : R) • x := by rw [two_smul]; abel
      rw [h, invOf_smul_smul]
    have hy_split : y = yP + yM := by
      dsimp [yP, yM]
      rw [← smul_add]
      have h : y + K y + (y - K y) = (2 : R) • y := by rw [two_smul]; abel
      rw [h, invOf_smul_smul]
    have hxP : K xP = xP := by
      dsimp [xP]; rw [map_smul, map_add, hK x, add_comm]
    have hxM : K xM = -xM := by
      dsimp [xM]; rw [map_smul, map_sub, hK x, ← smul_neg, neg_sub]
    have hyP : K yP = yP := by
      dsimp [yP]; rw [map_smul, map_add, hK y, add_comm]
    have hyM : K yM = -yM := by
      dsimp [yM]; rw [map_smul, map_sub, hK y, ← smul_neg, neg_sub]
    have hPP : paraNijenhuis K xP yP = 0 := by
      simp only [paraNijenhuis_def, hxP, hyP, map_add, hpos xP yP hxP hyP]
      abel
    have hMM : paraNijenhuis K xM yM = 0 := by
      simp only [paraNijenhuis_def, hxM, hyM, neg_lie, lie_neg, neg_neg, map_add, map_neg,
        hneg xM yM hxM hyM]
      abel
    have hPM : paraNijenhuis K xP yM = 0 := by
      simp only [paraNijenhuis_def, hxP, hyM, lie_neg, map_add, map_neg]
      abel
    have hMP : paraNijenhuis K xM yP = 0 := by
      simp only [paraNijenhuis_def, hxM, hyP, neg_lie, map_add, map_neg]
      abel
    rw [hx_split, hy_split, paraNijenhuis_add_left, paraNijenhuis_add_right,
      paraNijenhuis_add_right, hPP, hPM, hMP, hMM]
    simp

end Nijenhuis

/-! ### 3. General Para-Hermitian Pairs, Born Compatibility, Pullbacks, and `b`-Shifts -/

section BornStructures

section FundamentalFormDefs

variable {R n : Type*} [CommRing R] [Fintype n]

/-- Fundamental two-form matrix `ω(η, K) := Kᵀ * η` (`ω(u, v) = η(K u, v)`). -/
def fundamentalForm (η K : Matrix n n R) : Matrix n n R :=
  Kᵀ * η

theorem fundamentalForm_def (η K : Matrix n n R) :
    fundamentalForm η K = Kᵀ * η := by rfl

/-- Candidate inverse `ω⁻¹ := -K * ηInv` of `fundamentalForm η K` given an inverse `ηInv` of `η`. -/
def fundamentalFormInv (ηInv K : Matrix n n R) : Matrix n n R :=
  -K * ηInv

theorem fundamentalFormInv_def (ηInv K : Matrix n n R) :
    fundamentalFormInv ηInv K = -K * ηInv := by rfl

/-- Almost complex endomorphism `I := G⁻¹ * ω` (`I² = -1`) induced by `(η, K, G⁻¹)`. -/
def bornComplexI (η K Ginv : Matrix n n R) : Matrix n n R :=
  Ginv * fundamentalForm η K

theorem bornComplexI_def (η K Ginv : Matrix n n R) :
    bornComplexI η K Ginv = Ginv * fundamentalForm η K := by rfl

/-- Chiral involution `K_ch := η⁻¹ * G` (`K_ch² = 1`) induced by `(η⁻¹, G)`. -/
def bornChiralK (ηInv G : Matrix n n R) : Matrix n n R :=
  ηInv * G

theorem bornChiralK_def (ηInv G : Matrix n n R) :
    bornChiralK ηInv G = ηInv * G := by rfl

end FundamentalFormDefs

section GeneralMatrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- A pair `(η, K)` of `n × n` matrices is a *linear para-Hermitian pair* if `η` is symmetric,
`K² = 1`, and `K` is anti-orthogonal with respect to `η` (`Kᵀ * η * K = -η`). -/
def IsParaHermitianPair (η K : Matrix n n R) : Prop :=
  η.IsSymm ∧ K * K = 1 ∧ Kᵀ * η * K = -η

theorem isParaHermitianPair_iff (η K : Matrix n n R) :
    IsParaHermitianPair η K ↔ η.IsSymm ∧ K * K = 1 ∧ Kᵀ * η * K = -η := Iff.rfl

namespace IsParaHermitianPair

/-- Intertwining identity `Kᵀ * η = -η * K`. -/
theorem transpose_mul_eq_neg_mul {η K : Matrix n n R} (h : IsParaHermitianPair η K) :
    Kᵀ * η = -η * K := by
  rcases h with ⟨_, hK2, hcompat⟩
  calc
    Kᵀ * η = (Kᵀ * η * K) * K := by rw [Matrix.mul_assoc, hK2, Matrix.mul_one]
    _ = -η * K := by rw [hcompat]

/-- `fundamentalForm η K` is skew-symmetric (`ωᵀ = -ω`). -/
theorem transpose_fundamentalForm {η K : Matrix n n R} (h : IsParaHermitianPair η K) :
    (fundamentalForm η K)ᵀ = -fundamentalForm η K := by
  have hinter := h.transpose_mul_eq_neg_mul
  rcases h with ⟨hη, _, _⟩
  rw [fundamentalForm_def, Matrix.transpose_mul, Matrix.transpose_transpose, hη.eq, hinter]
  simp

/-- Unique recovery of `η` from `(K, ω)`: `Kᵀ * ω = η` (`η(u, v) = ω(K u, v)`). -/
theorem recover_metric {η K : Matrix n n R} (h : IsParaHermitianPair η K) :
    Kᵀ * fundamentalForm η K = η := by
  rcases h with ⟨_, hK2, _⟩
  rw [fundamentalForm_def, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hK2,
    Matrix.transpose_one, Matrix.one_mul]

/-- When `η * ηInv = 1`, `fundamentalFormInv ηInv K` is the two-sided inverse of
`fundamentalForm η K`. -/
theorem fundamentalForm_mul_inv {η ηInv K : Matrix n n R} (h : IsParaHermitianPair η K)
    (hη : η * ηInv = 1) :
    fundamentalForm η K * fundamentalFormInv ηInv K = 1 ∧
      fundamentalFormInv ηInv K * fundamentalForm η K = 1 := by
  have hinter := h.transpose_mul_eq_neg_mul
  rcases h with ⟨_, hK2, _⟩
  have hprod : fundamentalForm η K * fundamentalFormInv ηInv K = 1 := by
    calc
      fundamentalForm η K * fundamentalFormInv ηInv K
        = (-η * K) * (-K * ηInv) := by rw [fundamentalForm_def, hinter, fundamentalFormInv_def]
      _ = η * (K * K) * ηInv := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hK2, Matrix.mul_one, hη]
  exact ⟨hprod, mul_eq_one_comm.mp hprod⟩

/-- Isotropy of the `+1`-eigenspace of `K` with respect to both `η` and `fundamentalForm η K` when
`2 ∈ Rˣ`. -/
theorem isotropic_pos_eigenspace [Invertible (2 : R)] {η K : Matrix n n R}
    (h : IsParaHermitianPair η K) {u v : n → R}
    (hu : K.mulVec u = u) (hv : K.mulVec v = v) :
    dotProduct u (η.mulVec v) = 0 ∧ dotProduct u ((fundamentalForm η K).mulVec v) = 0 := by
  rcases h with ⟨_, _, hcompat⟩
  have hneg : dotProduct u (η.mulVec v) = -dotProduct u (η.mulVec v) := by
    calc
      dotProduct u (η.mulVec v)
        = dotProduct (K.mulVec u) (η.mulVec (K.mulVec v)) := by rw [hu, hv]
      _ = dotProduct u ((Kᵀ * η * K).mulVec v) := by
          rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
            Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.dotProduct_mulVec]
      _ = -dotProduct u (η.mulVec v) := by rw [hcompat, Matrix.neg_mulVec, dotProduct_neg]
  have h2 : (2 : R) • dotProduct u (η.mulVec v) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg
  have hη0 : dotProduct u (η.mulVec v) = 0 := by
    simpa using congrArg (⅟(2 : R) • ·) h2
  refine ⟨hη0, ?_⟩
  rw [fundamentalForm_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hu, hη0]

/-- Isotropy of the `-1`-eigenspace of `K` with respect to both `η` and `fundamentalForm η K` when
`2 ∈ Rˣ`. -/
theorem isotropic_neg_eigenspace [Invertible (2 : R)] {η K : Matrix n n R}
    (h : IsParaHermitianPair η K) {u v : n → R}
    (hu : K.mulVec u = -u) (hv : K.mulVec v = -v) :
    dotProduct u (η.mulVec v) = 0 ∧ dotProduct u ((fundamentalForm η K).mulVec v) = 0 := by
  rcases h with ⟨_, _, hcompat⟩
  have hneg : dotProduct u (η.mulVec v) = -dotProduct u (η.mulVec v) := by
    calc
      dotProduct u (η.mulVec v)
        = dotProduct (K.mulVec u) (η.mulVec (K.mulVec v)) := by
          rw [hu, hv, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      _ = dotProduct u ((Kᵀ * η * K).mulVec v) := by
          rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
            Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.dotProduct_mulVec]
      _ = -dotProduct u (η.mulVec v) := by rw [hcompat, Matrix.neg_mulVec, dotProduct_neg]
  have h2 : (2 : R) • dotProduct u (η.mulVec v) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg
  have hη0 : dotProduct u (η.mulVec v) = 0 := by
    simpa using congrArg (⅟(2 : R) • ·) h2
  refine ⟨hη0, ?_⟩
  rw [fundamentalForm_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hu, neg_dotProduct, hη0, neg_zero]

end IsParaHermitianPair

/-- A *linear Born structure* on `(η, ηInv, K, G, Ginv)` consists of a para-Hermitian pair `(η, K)`
with `η * ηInv = 1` and a symmetric metric `G` with inverse `Ginv` satisfying the two Born
compatibility equations `η⁻¹ G = G⁻¹ η` and `ω⁻¹ G = -G⁻¹ ω` (where `ω = Kᵀ * η` and
`ω⁻¹ = -K * ηInv`). -/
def IsBornCompatible (η ηInv K G Ginv : Matrix n n R) : Prop :=
  IsParaHermitianPair η K ∧ η * ηInv = 1 ∧ G.IsSymm ∧ G * Ginv = 1 ∧
    ηInv * G = Ginv * η ∧ fundamentalFormInv ηInv K * G = -Ginv * fundamentalForm η K

theorem isBornCompatible_iff (η ηInv K G Ginv : Matrix n n R) :
    IsBornCompatible η ηInv K G Ginv ↔
      IsParaHermitianPair η K ∧ η * ηInv = 1 ∧ G.IsSymm ∧ G * Ginv = 1 ∧
        ηInv * G = Ginv * η ∧ fundamentalFormInv ηInv K * G = -Ginv * fundamentalForm η K :=
  Iff.rfl

/-- **Para-quaternionic endomorphism algebra of a Born structure**: for any
`IsBornCompatible η ηInv K G Ginv`, the triple `(I := bornComplexI η K Ginv, K, K_ch := bornChiralK
ηInv G)` satisfies `I² = -1`, `K² = 1`, `K_ch² = 1`, `K * I = K_ch`, and `I * K = -K_ch`. -/
theorem IsBornCompatible.paraQuaternionic {η ηInv K G Ginv : Matrix n n R}
    (hB : IsBornCompatible η ηInv K G Ginv) :
    bornComplexI η K Ginv * bornComplexI η K Ginv = -1 ∧
      K * K = 1 ∧
      bornChiralK ηInv G * bornChiralK ηInv G = 1 ∧
      K * bornComplexI η K Ginv = bornChiralK ηInv G ∧
      bornComplexI η K Ginv * K = -bornChiralK ηInv G := by
  have hω_inv := hB.1.fundamentalForm_mul_inv hB.2.1
  rcases hB with ⟨⟨_, hK2, hKη⟩, hηinv, _, hGinv, hborn1, hborn2⟩
  have hηinv' : ηInv * η = 1 := mul_eq_one_comm.mp hηinv
  have hGinv' : Ginv * G = 1 := mul_eq_one_comm.mp hGinv
  have hI_alt : bornComplexI η K Ginv = -fundamentalFormInv ηInv K * G := by
    have hneg := congrArg Neg.neg hborn2
    simpa [bornComplexI, Matrix.neg_mul, neg_neg] using hneg.symm
  refine ⟨?_, hK2, ?_, ?_, ?_⟩
  · calc
      bornComplexI η K Ginv * bornComplexI η K Ginv
        = (Ginv * fundamentalForm η K) * (-fundamentalFormInv ηInv K * G) := by
          nth_rw 1 [bornComplexI]
          rw [hI_alt]
      _ = -(Ginv * (fundamentalForm η K * fundamentalFormInv ηInv K) * G) := by
          simp [Matrix.mul_assoc]
      _ = -1 := by rw [hω_inv.1, Matrix.mul_one, hGinv']
  · calc
      bornChiralK ηInv G * bornChiralK ηInv G
        = (ηInv * G) * (Ginv * η) := by rw [bornChiralK, hborn1]
      _ = ηInv * (G * Ginv) * η := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hGinv, Matrix.mul_one, hηinv']
  · rw [hI_alt, fundamentalFormInv_def, bornChiralK]
    have hnn : -(-K * ηInv) = K * ηInv := by rw [Matrix.neg_mul, neg_neg]
    calc
      K * (-(-K * ηInv) * G) = K * (K * ηInv * G) := by rw [hnn]
      _ = (K * K) * (ηInv * G) := by simp only [Matrix.mul_assoc]
      _ = ηInv * G := by rw [hK2, Matrix.one_mul]
  · rw [bornComplexI, fundamentalForm_def, bornChiralK]
    calc
      Ginv * (Kᵀ * η) * K = Ginv * (Kᵀ * η * K) := by simp [Matrix.mul_assoc]
      _ = -(Ginv * η) := by rw [hKη, Matrix.mul_neg]
      _ = -(ηInv * G) := by rw [hborn1]

/-- **Isometry pullback covariance of Born structures**: for any invertible matrix `F`
(`F * Finv = 1`) preserving `η` (`Fᵀ * η * F = η`), pulling back `(K, G)` to
`(Finv * K * F, Fᵀ * G * F)` preserves `IsBornCompatible` and pulls back `fundamentalForm` to
`Fᵀ * fundamentalForm η K * F`. -/
theorem IsBornCompatible.pullback {η ηInv K G Ginv F Finv : Matrix n n R}
    (hB : IsBornCompatible η ηInv K G Ginv) (hF : F * Finv = 1) (hFη : Fᵀ * η * F = η) :
    fundamentalForm η (Finv * K * F) = Fᵀ * fundamentalForm η K * F ∧
      IsBornCompatible η ηInv (Finv * K * F) (Fᵀ * G * F) (Finv * Ginv * Finvᵀ) := by
  have hFinvF : Finv * F = 1 := mul_eq_one_comm.mp hF
  have hFtFinvt : Fᵀ * Finvᵀ = 1 := by rw [← Matrix.transpose_mul, hFinvF, Matrix.transpose_one]
  have hFinvtFt : Finvᵀ * Fᵀ = 1 := by rw [← Matrix.transpose_mul, hF, Matrix.transpose_one]
  rcases hB with ⟨⟨hηsymm, hK2, hKη⟩, hηinv, hGsymm, hGinv, hborn1, hborn2⟩
  have hηinv' : ηInv * η = 1 := mul_eq_one_comm.mp hηinv
  have hFinv_eq : Finv = ηInv * Fᵀ * η := by
    have hleft : (ηInv * Fᵀ * η) * F = 1 := by
      calc
        (ηInv * Fᵀ * η) * F = ηInv * (Fᵀ * η * F) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hFη, hηinv']
    calc
      Finv = ((ηInv * Fᵀ * η) * F) * Finv := by rw [hleft, Matrix.one_mul]
      _ = (ηInv * Fᵀ * η) * (F * Finv) := by rw [Matrix.mul_assoc]
      _ = ηInv * Fᵀ * η := by rw [hF, Matrix.mul_one]
  have hηInvFt : ηInv * Fᵀ = Finv * ηInv := by
    rw [hFinv_eq, Matrix.mul_assoc, hηinv, Matrix.mul_one]
  have hω_pull : fundamentalForm η (Finv * K * F) = Fᵀ * fundamentalForm η K * F := by
    rw [fundamentalForm_def, fundamentalForm_def, Matrix.transpose_mul, Matrix.transpose_mul]
    calc
      Fᵀ * (Kᵀ * Finvᵀ) * η = Fᵀ * Kᵀ * (Finvᵀ * (Fᵀ * η * F)) := by
        rw [hFη]; simp [Matrix.mul_assoc]
      _ = Fᵀ * Kᵀ * ((Finvᵀ * Fᵀ) * η * F) := by simp [Matrix.mul_assoc]
      _ = Fᵀ * (Kᵀ * η) * F := by rw [hFinvtFt, Matrix.one_mul]; simp [Matrix.mul_assoc]
  refine ⟨hω_pull, ?_⟩
  refine ⟨⟨hηsymm, ?_, ?_⟩, hηinv, ?_, ?_, ?_, ?_⟩
  · calc
      (Finv * K * F) * (Finv * K * F)
        = Finv * K * (F * Finv) * K * F := by simp [Matrix.mul_assoc]
      _ = Finv * (K * K) * F := by rw [hF]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hK2, Matrix.mul_one, hFinvF]
  · calc
      (Finv * K * F)ᵀ * η * (Finv * K * F)
        = (fundamentalForm η (Finv * K * F)) * (Finv * K * F) := by rw [fundamentalForm_def]
      _ = (Fᵀ * (Kᵀ * η) * F) * (Finv * K * F) := by rw [hω_pull, fundamentalForm_def]
      _ = Fᵀ * Kᵀ * η * (F * Finv) * K * F := by simp [Matrix.mul_assoc]
      _ = Fᵀ * (Kᵀ * η * K) * F := by rw [hF]; simp [Matrix.mul_assoc]
      _ = -η := by rw [hKη, Matrix.mul_neg, Matrix.neg_mul, hFη]
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hGsymm.eq, Matrix.mul_assoc]
  · calc
      (Fᵀ * G * F) * (Finv * Ginv * Finvᵀ)
        = Fᵀ * G * (F * Finv) * Ginv * Finvᵀ := by simp [Matrix.mul_assoc]
      _ = Fᵀ * (G * Ginv) * Finvᵀ := by rw [hF]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hGinv, Matrix.mul_one, hFtFinvt]
  · calc
      ηInv * (Fᵀ * G * F) = (ηInv * Fᵀ) * G * F := by simp [Matrix.mul_assoc]
      _ = Finv * (ηInv * G) * F := by rw [hηInvFt]; simp [Matrix.mul_assoc]
      _ = Finv * (Ginv * η) * F := by rw [hborn1]
      _ = Finv * Ginv * (Finvᵀ * Fᵀ) * η * F := by
        rw [hFinvtFt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (Finv * Ginv * Finvᵀ) * (Fᵀ * η * F) := by simp only [Matrix.mul_assoc]
      _ = (Finv * Ginv * Finvᵀ) * η := by rw [hFη]
  · rw [hω_pull, fundamentalFormInv_def]
    calc
      -(Finv * K * F) * ηInv * (Fᵀ * G * F)
        = -Finv * K * F * (ηInv * Fᵀ) * G * F := by simp [Matrix.mul_assoc]
      _ = -Finv * K * (F * Finv) * ηInv * G * F := by rw [hηInvFt]; simp [Matrix.mul_assoc]
      _ = Finv * ((-K * ηInv) * G) * F := by rw [hF]; simp [Matrix.mul_assoc]
      _ = Finv * (-Ginv * fundamentalForm η K) * F := by rw [← fundamentalFormInv_def, hborn2]
      _ = -(Finv * Ginv * (Finvᵀ * Fᵀ) * fundamentalForm η K * F) := by
          rw [hFinvtFt]; simp [Matrix.mul_assoc]
      _ = -(Finv * Ginv * Finvᵀ) * (Fᵀ * fundamentalForm η K * F) := by
          simp [Matrix.mul_assoc]

end GeneralMatrix

section LowerBShiftDefs

variable {R ι : Type*} [CommRing R]

section DecidableBShift

variable [DecidableEq ι]

/-- Lower-triangular `b`-shift matrix `e_b := [[1, 0], [b, 1]]` acting on `ι ⊕ ι → R` by preserving
`L₋ = {(0, ṽ)}` and shifting `(v, 0) ↦ (v, b *ᵥ v)`. -/
def lowerBShift (b : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 1 0 b 1

theorem lowerBShift_def (b : Matrix ι ι R) :
    lowerBShift b = Matrix.fromBlocks 1 0 b 1 := by rfl

@[simp, grind =]
theorem lowerBShift_zero : lowerBShift (0 : Matrix ι ι R) = 1 := by
  simp [lowerBShift_def, Matrix.fromBlocks_one]

theorem lowerBShift_transpose (b : Matrix ι ι R) :
    (lowerBShift b)ᵀ = bShiftMatrix bᵀ := by
  simp [lowerBShift_def, bShiftMatrix_def, Matrix.fromBlocks_transpose]

end DecidableBShift

end LowerBShiftDefs

section SplitBShift

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

@[simp, grind =]
theorem lowerBShift_mul (b₁ b₂ : Matrix ι ι R) :
    lowerBShift b₁ * lowerBShift b₂ = lowerBShift (b₁ + b₂) := by
  simp [lowerBShift_def, Matrix.fromBlocks_multiply, add_comm]

/-- When `b` is skew-symmetric (`bᵀ = -b`), `lowerBShift b` lies in `O(n, n; R)`. -/
theorem isSplitOrthogonal_lowerBShift {b : Matrix ι ι R} (hb : bᵀ = -b) :
    IsSplitOrthogonal (lowerBShift b) := by
  have hb' : (-b)ᵀ = -(-b) := by rw [Matrix.transpose_neg, hb]
  have heq : lowerBShift b = (bShiftMatrix (-b))ᵀ := by
    rw [bShiftMatrix_def, Matrix.fromBlocks_transpose, hb', lowerBShift_def]
    simp
  rw [heq]
  exact (isSplitOrthogonal_bShiftMatrix hb').transpose

/-- `lowerBShift b` fixes every vector `(0, ṽ)` in the `-1`-eigenspace `L₋` of `paraComplexJ`. -/
@[simp]
theorem lowerBShift_fixes_inr (b : Matrix ι ι R) (vTilde : ι → R) :
    (lowerBShift b).mulVec (Sum.elim (0 : ι → R) vTilde) = Sum.elim (0 : ι → R) vTilde := by
  simp [lowerBShift_def, Matrix.fromBlocks_mulVec]

/-- `lowerBShift b` maps `(v, 0) ∈ L₊` to the graph vector `(v, b *ᵥ v)`. -/
@[simp]
theorem lowerBShift_shifts_inl (b : Matrix ι ι R) (v : ι → R) :
    (lowerBShift b).mulVec (Sum.elim v (0 : ι → R)) = Sum.elim v (b.mulVec v) := by
  simp [lowerBShift_def, Matrix.fromBlocks_mulVec]

/-- `b`-shifted para-complex structure `J_b := e_b * J * e_{-b} = [[1, 0], [2 • b, -1]]`. -/
def paraComplexBShift (b : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  lowerBShift b * paraComplexJ R ι * lowerBShift (-b)

theorem paraComplexBShift_def (b : Matrix ι ι R) :
    paraComplexBShift b = lowerBShift b * paraComplexJ R ι * lowerBShift (-b) := by rfl

/-- `b`-shifted fundamental two-form `ω_b := J_bᵀ * η = [[-2 • b, 1], [-1, 0]]`. -/
def paraKahlerBShift (b : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fundamentalForm (splitMetric R ι) (paraComplexBShift b)

theorem paraKahlerBShift_def (b : Matrix ι ι R) :
    paraKahlerBShift b = fundamentalForm (splitMetric R ι) (paraComplexBShift b) := by rfl

theorem paraComplexBShift_eq_fromBlocks (b : Matrix ι ι R) :
    paraComplexBShift b = Matrix.fromBlocks 1 0 ((2 : R) • b) (-1) := by
  rw [paraComplexBShift, lowerBShift_def, paraComplexJ_def, lowerBShift_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [two_smul]

theorem paraKahlerBShift_eq_fromBlocks {b : Matrix ι ι R} (hb : bᵀ = -b) :
    paraKahlerBShift b = Matrix.fromBlocks (-(2 : R) • b) 1 (-1) 0 := by
  rw [paraKahlerBShift, fundamentalForm_def, paraComplexBShift_eq_fromBlocks,
    Matrix.fromBlocks_transpose, splitMetric_def, Matrix.fromBlocks_multiply]
  simp [Matrix.transpose_smul, hb, neg_smul]

/-- **Full Born compatibility of `generalizedMetric g g_inv b` for arbitrary `(g, b)`**:
whenever `g` is symmetric with inverse `g_inv` and `b` is skew-symmetric (`bᵀ = -b`), the
quadruple `(splitMetric R ι, paraComplexBShift b, generalizedMetric g g_inv b)` with inverse
`splitOrthogonalInv (generalizedMetric g g_inv b)` satisfies `IsBornCompatible`. -/
theorem isBornCompatible_generalizedMetric {g g_inv b : Matrix ι ι R}
    (hg : g.IsSymm) (hb : bᵀ = -b) (hinv : g * g_inv = 1) :
    IsBornCompatible (splitMetric R ι) (splitMetric R ι) (paraComplexBShift b)
      (generalizedMetric g g_inv b) (splitOrthogonalInv (generalizedMetric g g_inv b)) := by
  have hinv' : g_inv * g = 1 := mul_eq_one_comm.mp hinv
  have hgi : g_inv.IsSymm := by
    have ht : gᵀ * g_invᵀ = 1 := by rw [← Matrix.transpose_mul, hinv', Matrix.transpose_one]
    rw [hg.eq] at ht
    rw [Matrix.IsSymm]
    calc
      g_invᵀ = (g_inv * g) * g_invᵀ := by rw [hinv', Matrix.one_mul]
      _ = g_inv * (g * g_invᵀ) := by simp [Matrix.mul_assoc]
      _ = g_inv := by rw [ht, Matrix.mul_one]
  have hbase : IsBornCompatible (splitMetric R ι) (splitMetric R ι) (paraComplexJ R ι)
      (generalizedMetric g g_inv 0) (generalizedMetric g_inv g 0) := by
    refine ⟨⟨isSymm_splitMetric, paraComplexJ_mul_self, paraComplexJ_compat_splitMetric⟩,
      splitMetric_mul_self, isSymm_generalizedMetric hg hgi (by simp), ?_, ?_, ?_⟩
    · simp [generalizedMetric_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, hinv, hinv']
    · simp [splitMetric_def, generalizedMetric_def, Matrix.fromBlocks_multiply]
    · rw [fundamentalFormInv_def, fundamentalForm_def, transpose_paraComplexJ]
      simp only [Matrix.neg_mul, ← paraKahlerForm_def]
      exact congrArg Neg.neg (born_paraKahler_generalizedMetric_zero g g_inv)
  have hF : lowerBShift (-b) * lowerBShift b = 1 := by simp
  have hb_neg : (-b)ᵀ = -(-b) := by rw [Matrix.transpose_neg, hb]
  have hFη : (lowerBShift (-b))ᵀ * splitMetric R ι * lowerBShift (-b) = splitMetric R ι :=
    (isSplitOrthogonal_iff _).mp (isSplitOrthogonal_lowerBShift hb_neg)
  obtain ⟨_, hpull⟩ := hbase.pullback (F := lowerBShift (-b)) (Finv := lowerBShift b) hF hFη
  have hK_eq : lowerBShift b * paraComplexJ R ι * lowerBShift (-b) = paraComplexBShift b := rfl
  have hG_eq : (lowerBShift (-b))ᵀ * generalizedMetric g g_inv 0 * lowerBShift (-b) =
      generalizedMetric g g_inv b := by
    have ht : (lowerBShift (-b))ᵀ = bShiftMatrix b := by
      rw [lowerBShift_transpose, Matrix.transpose_neg, hb, neg_neg]
    have ht2 : lowerBShift (-b) = (bShiftMatrix b)ᵀ := by
      rw [← ht, Matrix.transpose_transpose]
    have hz : generalizedMetric g g_inv 0 = Matrix.fromBlocks g 0 0 g_inv := by
      simp [generalizedMetric_def]
    rw [ht, ht2, hz, ← generalizedMetric_eq_bShift_conj g g_inv hb]
  have hGinv_eq : lowerBShift b * generalizedMetric g_inv g 0 * (lowerBShift b)ᵀ =
      splitOrthogonalInv (generalizedMetric g g_inv b) := by
    rw [splitOrthogonalInv_def, (isSymm_generalizedMetric hg hgi hb).eq,
      lowerBShift_def, Matrix.fromBlocks_transpose, hb, generalizedMetric_def,
      generalizedMetric_def, splitMetric_def]
    simp [Matrix.fromBlocks_multiply, sub_eq_add_neg, add_comm, Matrix.mul_assoc]
  rwa [hK_eq, hG_eq, hGinv_eq] at hpull

/-- **Born structure-group intersection theorem**: over a commutative ring `R` with `2 ∈ Rˣ`, for
any invertible metric matrix `g` (`g * g_inv = 1`), the triple intersection of `O(n, n)`
(`IsSplitOrthogonal`), `Sp(2n)` (`IsParaSymplectic`), and `O(2n; 𝒢(g, 0))` (or equivalently any
pairwise intersection among `GL(n) = O(n, n) ∩ Sp(2n)`, `U(n) = Sp(2n) ∩ O(2n; 𝒢(g, 0))`, and
`O(n) × O(n) = O(n, n) ∩ O(2n; 𝒢(g, 0))`) equals the diagonal embedding `glEmbed A A_inv` of the
orthogonal group `O(n; g)` (`Aᵀ * g * A = g`). -/
theorem born_structure_group_intersection_iff [Invertible (2 : R)]
    {g g_inv : Matrix ι ι R} (hg : g * g_inv = 1) (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    (IsSplitOrthogonal M ∧ IsParaSymplectic M ∧
      Mᵀ * generalizedMetric g g_inv 0 * M = generalizedMetric g g_inv 0) ↔
      ∃ A A_inv : Matrix ι ι R,
        A * A_inv = 1 ∧ A_inv * A = 1 ∧ Aᵀ * g * A = g ∧ M = glEmbed A A_inv := by
  have hg' : g_inv * g = 1 := mul_eq_one_comm.mp hg
  constructor
  · rintro ⟨hO, hS, hG⟩
    obtain ⟨A, A_inv, hAA, hAinvA, rfl⟩ :=
      (two_of_three_paraKahler_iff M).mp (Or.inl ⟨hO, hS⟩)
    rw [glEmbed_def, Matrix.fromBlocks_transpose, generalizedMetric_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hG
    refine ⟨A, A_inv, hAA, hAinvA, ?_, rfl⟩
    simpa using hG.1
  · rintro ⟨A, A_inv, hAA, hAinvA, hAg, rfl⟩
    refine ⟨isSplitOrthogonal_glEmbed hAA, isParaSymplectic_glEmbed hAA, ?_⟩
    have hAinv_g : A_inv * g_inv * A_invᵀ = g_inv := by
      have hprod : g * (A_inv * g_inv * A_invᵀ) = 1 := by
        calc
          g * (A_inv * g_inv * A_invᵀ)
            = (Aᵀ * g * A) * (A_inv * g_inv * A_invᵀ) := by rw [hAg]
          _ = Aᵀ * g * (A * A_inv) * g_inv * A_invᵀ := by simp [Matrix.mul_assoc]
          _ = Aᵀ * (g * g_inv) * A_invᵀ := by rw [hAA]; simp [Matrix.mul_assoc]
          _ = Aᵀ * A_invᵀ := by rw [hg, Matrix.mul_one]
          _ = 1 := by rw [← Matrix.transpose_mul, hAinvA, Matrix.transpose_one]
      calc
        A_inv * g_inv * A_invᵀ
          = (g_inv * g) * (A_inv * g_inv * A_invᵀ) := by rw [hg', Matrix.one_mul]
        _ = g_inv * (g * (A_inv * g_inv * A_invᵀ)) := by simp [Matrix.mul_assoc]
        _ = g_inv := by rw [hprod, Matrix.mul_one]
    rw [glEmbed_def, Matrix.fromBlocks_transpose, generalizedMetric_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hAg, hAinv_g]

end SplitBShift

end BornStructures

end ParaHermitian
