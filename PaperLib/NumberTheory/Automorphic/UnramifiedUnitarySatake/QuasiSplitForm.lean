module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Tactic

/-!
# Antidiagonal Split Hermitian Form and Quasi-Split Unitary Group

Algebraic foundations of the quasi-split unitary group `U_J(n, E, σ) ≤ GL_n(E)` attached to a
commutative ring `E` with an involutive ring automorphism `σ : E ≃+* E` (`∀ x, σ (σ x) = x`) and
the `n × n` antidiagonal split Hermitian form `J_n` with entries `(J_n)_{i, j} = δ_{i, rev(j)}`,
following Cartier (1979, §§1, 4.1) and Goldberg (1994, §§1–2).

## Main definitions and theorems

- `fixedSubring`, `normElem`, `traceElem`, `traceZeroAddSubgroup`, `unitConj`, `fixedUnits`,
  `fixedSubringUnitsEquiv`, `normOneUnits`: Galois-involutive ring invariants and unit subgroups.
- `conjTrans`, `conjTransGL`, `conjTrans_mul`, `conjTrans_conjTrans`, `det_conjTrans`:
  conjugate-transpose ring anti-involution on `Matrix (Fin n) (Fin n) E` and `GL_n(E)`.
- `antidiagForm`, `antidiagGL`, `antidiagForm_mul_self`, `transpose_antidiagForm`,
  `conjTrans_antidiagForm`, `antidiagPairing`, `antidiagPairing_eval`, `sigma_antidiagPairing`:
  the split antidiagonal Hermitian form `J_n` and its sesquilinear pairing.
- `quasiSplitUnitarySubgroup`, `inv_val_of_mem_quasiSplitUnitarySubgroup`,
  `det_norm_eq_one_of_mem_quasiSplitUnitarySubgroup`, `conjTransGL_mem_quasiSplitUnitarySubgroup`,
  `antidiagPairing_mulVec_of_mem`: subgroup structure, explicit inverse, norm-one determinant,
  conjugate-transpose stability, and Hermitian isometry property of `U_J(n, E, σ)`.
- `mapQuasiSplitUnitary`, `map_mem_quasiSplitUnitarySubgroup_iff`, `restrictInvolution`,
  `subringUnitaryInclusion`: functoriality along `σ`-equivariant ring homomorphisms and integral
  hyperspecial subgroups `K_v = U_J(n, 𝒪_{E_v}, σ) ≤ U_J(n, E_v, σ)`.
- `gaussConj`, `gaussRatConj`, `gaussIntToRatHom`, `gaussHyperspecialInclusion`, `gaussUnitI`,
  `gaussRatPythagUnit`: unconditional arithmetic models over `ℤ[i]` and `ℚ(i)`.
-/

@[expose] public section

open Matrix

namespace UnramifiedUnitarySatake.QuasiSplitForm

/-! ### Part I: Involutive Ring Automorphisms, Fixed Subring, and Conjugate-Transpose -/

section InvolutiveRing

variable {E : Type*} [CommRing E]

/-- Fixed subring `E^σ = {x : E | σ x = x}` of a ring automorphism `σ : E ≃+* E`. -/
def fixedSubring (σ : E ≃+* E) : Subring E where
  carrier := {x : E | σ x = x}
  mul_mem' {a b} ha hb := by
    change σ (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one σ
  add_mem' {a b} ha hb := by
    change σ (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := map_zero σ
  neg_mem' {a} ha := by
    change σ (-a) = -a
    rw [map_neg, ha]

/-- Membership in `fixedSubring σ` is fixedness under `σ`. -/
@[simp] theorem mem_fixedSubring (σ : E ≃+* E) (x : E) : x ∈ fixedSubring σ ↔ σ x = x := Iff.rfl

/-- An involutive ring equivalence coincides with its own inverse equivalence. -/
theorem symm_eq_of_involutive (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) : σ.symm = σ := by
  ext x
  calc
    σ.symm x = σ.symm (σ (σ x)) := by rw [hσ x]
    _ = σ x := σ.symm_apply_apply (σ x)

/-- Relative norm element `N_{E/F}(x) = σ(x) * x`. -/
def normElem (σ : E ≃+* E) (x : E) : E := σ x * x

/-- Unfolding of `normElem`. -/
@[simp] theorem normElem_apply (σ : E ≃+* E) (x : E) : normElem σ x = σ x * x := rfl

/-- `normElem` sends `0` to `0`. -/
theorem normElem_zero (σ : E ≃+* E) : normElem σ 0 = 0 := by simp [normElem]

/-- `normElem` sends `1` to `1`. -/
theorem normElem_one (σ : E ≃+* E) : normElem σ 1 = 1 := by simp [normElem]

/-- `normElem` is multiplicative on `E`. -/
theorem normElem_mul (σ : E ≃+* E) (x y : E) :
    normElem σ (x * y) = normElem σ x * normElem σ y := by
  simp only [normElem, map_mul]
  ring

/-- `normElem σ x` lies in `fixedSubring σ` when `σ` is involutive. -/
theorem normElem_mem_fixedSubring (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (x : E) :
    normElem σ x ∈ fixedSubring σ := by
  rw [mem_fixedSubring, normElem_apply, map_mul, hσ x, mul_comm]

/-- Relative trace element `Tr_{E/F}(x) = x + σ(x)`. -/
def traceElem (σ : E ≃+* E) (x : E) : E := x + σ x

/-- Unfolding of `traceElem`. -/
@[simp] theorem traceElem_apply (σ : E ≃+* E) (x : E) : traceElem σ x = x + σ x := rfl

/-- `traceElem` sends `0` to `0`. -/
theorem traceElem_zero (σ : E ≃+* E) : traceElem σ 0 = 0 := by simp [traceElem]

/-- `traceElem` is additive on `E`. -/
theorem traceElem_add (σ : E ≃+* E) (x y : E) :
    traceElem σ (x + y) = traceElem σ x + traceElem σ y := by
  simp only [traceElem, map_add]
  ring

/-- `traceElem σ x` lies in `fixedSubring σ` when `σ` is involutive. -/
theorem traceElem_mem_fixedSubring (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (x : E) :
    traceElem σ x ∈ fixedSubring σ := by
  rw [mem_fixedSubring, traceElem_apply, map_add, hσ x, add_comm]

/-- Additive subgroup `{x : E | x + σ x = 0}` of trace-zero elements. -/
def traceZeroAddSubgroup (σ : E ≃+* E) : AddSubgroup E where
  carrier := {x : E | x + σ x = 0}
  add_mem' {a b} ha hb := by
    change (a + b) + σ (a + b) = 0
    have ha' : a + σ a = 0 := ha
    have hb' : b + σ b = 0 := hb
    calc
      (a + b) + σ (a + b) = (a + σ a) + (b + σ b) := by
        rw [map_add]
        ring
      _ = 0 := by rw [ha', hb', add_zero]
  zero_mem' := by
    change (0 : E) + σ 0 = 0
    simp
  neg_mem' {a} ha := by
    change -a + σ (-a) = 0
    have ha' : a + σ a = 0 := ha
    calc
      -a + σ (-a) = -(a + σ a) := by
        rw [map_neg]
        ring
      _ = 0 := by rw [ha', neg_zero]

/-- Membership in `traceZeroAddSubgroup σ` is `x + σ x = 0`. -/
@[simp] theorem mem_traceZeroAddSubgroup (σ : E ≃+* E) (x : E) :
    x ∈ traceZeroAddSubgroup σ ↔ x + σ x = 0 := Iff.rfl

/-- Characterization `x + σ x = 0 ↔ σ x = -x`. -/
theorem mem_traceZeroAddSubgroup_iff_sigma_eq_neg (σ : E ≃+* E) (x : E) :
    x ∈ traceZeroAddSubgroup σ ↔ σ x = -x := by
  rw [mem_traceZeroAddSubgroup]
  refine ⟨eq_neg_of_add_eq_zero_right, fun h => ?_⟩
  rw [h, add_neg_cancel]

/-- Producer for trace-zero elements: `y - σ y` has trace zero under involutive `σ`. -/
theorem sub_sigma_mem_traceZeroAddSubgroup (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (y : E) :
    y - σ y ∈ traceZeroAddSubgroup σ := by
  rw [mem_traceZeroAddSubgroup, map_sub, hσ y]
  ring

/-- Scaling a trace-zero element by `a * σ a` preserves trace zero under involutive `σ`. -/
theorem mul_sigma_smul_mem_traceZeroAddSubgroup (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : E) {x : E} (hx : x ∈ traceZeroAddSubgroup σ) :
    (a * σ a) * x ∈ traceZeroAddSubgroup σ := by
  rw [mem_traceZeroAddSubgroup] at hx ⊢
  calc
    a * σ a * x + σ (a * σ a * x) = a * σ a * (x + σ x) := by
      rw [map_mul, map_mul, hσ a]
      ring
    _ = 0 := by rw [hx, mul_zero]

/-- Induced multiplicative automorphism on the unit group `Eˣ`. -/
def unitConj (σ : E ≃+* E) : Eˣ ≃* Eˣ := Units.mapEquiv σ.toMulEquiv

/-- Underlying value of `unitConj σ u` in `E`. -/
@[simp] theorem coe_unitConj (σ : E ≃+* E) (u : Eˣ) : ((unitConj σ u : Eˣ) : E) = σ (u : E) := rfl

/-- Underlying value of `(unitConj σ u)⁻¹` in `E`. -/
@[simp] theorem coe_inv_unitConj (σ : E ≃+* E) (u : Eˣ) :
    (((unitConj σ u)⁻¹ : Eˣ) : E) = σ ((u⁻¹ : Eˣ) : E) := by
  rw [← map_inv (unitConj σ), coe_unitConj]

/-- `unitConj σ` is involutive when `σ` is involutive. -/
theorem unitConj_involutive (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (u : Eˣ) :
    unitConj σ (unitConj σ u) = u :=
  Units.ext (hσ (u : E))

/-- Subgroup `{u : Eˣ | σ (u : E) = u}` of `σ`-fixed units in `Eˣ`. -/
def fixedUnits (σ : E ≃+* E) : Subgroup Eˣ where
  carrier := {u : Eˣ | σ (u : E) = (u : E)}
  mul_mem' {a b} ha hb := by
    change σ ((a : E) * (b : E)) = (a : E) * (b : E)
    rw [map_mul, ha, hb]
  one_mem' := map_one σ
  inv_mem' {a} ha := by
    have hu : unitConj σ a = a := Units.ext ha
    have hinv : unitConj σ a⁻¹ = a⁻¹ := by rw [map_inv, hu]
    exact congrArg Units.val hinv

/-- Membership in `fixedUnits σ`. -/
@[simp] theorem mem_fixedUnits (σ : E ≃+* E) (u : Eˣ) :
    u ∈ fixedUnits σ ↔ σ (u : E) = (u : E) := Iff.rfl

/-- Canonical isomorphism `(fixedSubring σ)ˣ ≃* fixedUnits σ` for involutive `σ`. -/
def fixedSubringUnitsEquiv (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    (fixedSubring σ)ˣ ≃* fixedUnits σ where
  toFun u := ⟨Units.map (fixedSubring σ).subtype.toMonoidHom u, u.val.prop⟩
  invFun u :=
    { val := ⟨(u.val : E), u.prop⟩
      inv := ⟨((u.val⁻¹ : Eˣ) : E), (fixedUnits σ).inv_mem u.prop⟩
      val_inv := Subtype.ext u.val.mul_inv
      inv_val := Subtype.ext u.val.inv_mul }
  left_inv _ := by
    ext
    rfl
  right_inv _ := by
    have _ := hσ 0
    ext
    rfl
  map_mul' _ _ := by
    ext
    rfl

/-- Norm-one unit subgroup `U_1(E, σ) = {u : Eˣ | σ u * u = 1}`. -/
def normOneUnits (σ : E ≃+* E) : Subgroup Eˣ where
  carrier := {u : Eˣ | σ (u : E) * (u : E) = 1}
  mul_mem' {a b} ha hb := by
    change σ ((a : E) * (b : E)) * ((a : E) * (b : E)) = 1
    have ha' : σ (a : E) * (a : E) = 1 := ha
    have hb' : σ (b : E) * (b : E) = 1 := hb
    calc
      σ ((a : E) * (b : E)) * ((a : E) * (b : E)) =
          (σ (a : E) * (a : E)) * (σ (b : E) * (b : E)) := by
        rw [map_mul]
        ring
      _ = 1 := by rw [ha', hb', mul_one]
  one_mem' := by
    change σ (1 : E) * (1 : E) = 1
    simp
  inv_mem' {a} ha := by
    change σ ((a⁻¹ : Eˣ) : E) * ((a⁻¹ : Eˣ) : E) = 1
    have hu : unitConj σ a * a = 1 := Units.ext ha
    have hinv : unitConj σ a⁻¹ * a⁻¹ = 1 := by
      calc
        unitConj σ a⁻¹ * a⁻¹ = a⁻¹ * (unitConj σ a)⁻¹ := by
          rw [map_inv, mul_comm]
        _ = (unitConj σ a * a)⁻¹ := (mul_inv_rev (unitConj σ a) a).symm
        _ = 1 := by rw [hu, inv_one]
    exact congrArg Units.val hinv

/-- Membership in `normOneUnits σ` is `σ u * u = 1`. -/
@[simp] theorem mem_normOneUnits (σ : E ≃+* E) (u : Eˣ) :
    u ∈ normOneUnits σ ↔ σ (u : E) * (u : E) = 1 := Iff.rfl

/-- Hilbert-90 ratio producer: `a * (unitConj σ a)⁻¹` lies in `normOneUnits σ`. -/
theorem mul_inv_unitConj_mem_normOneUnits (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (a : Eˣ) :
    a * (unitConj σ a)⁻¹ ∈ normOneUnits σ := by
  rw [mem_normOneUnits]
  have h1 : unitConj σ (a * (unitConj σ a)⁻¹) * (a * (unitConj σ a)⁻¹) = 1 := by
    rw [map_mul, map_inv, unitConj_involutive σ hσ a]
    calc
      unitConj σ a * a⁻¹ * (a * (unitConj σ a)⁻¹) =
          unitConj σ a * (a⁻¹ * a) * (unitConj σ a)⁻¹ := by simp [mul_assoc]
      _ = 1 := by simp
  exact congrArg Units.val h1

/-- Conjugate-transpose matrix `M^*` with `(i, j)`-entry `σ (M j i)`. -/
def conjTrans {n : ℕ} (σ : E ≃+* E) (M : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin n) (Fin n) E :=
  Matrix.of (fun i j => σ (M j i))

/-- Entrywise evaluation of `conjTrans σ M`. -/
@[simp] theorem conjTrans_apply {n : ℕ} (σ : E ≃+* E) (M : Matrix (Fin n) (Fin n) E)
    (i j : Fin n) : conjTrans σ M i j = σ (M j i) := rfl

/-- `conjTrans σ M` coincides with the transpose of `σ.toRingHom.mapMatrix M`. -/
theorem conjTrans_eq_transpose_mapMatrix {n : ℕ} (σ : E ≃+* E)
    (M : Matrix (Fin n) (Fin n) E) :
    conjTrans σ M = (σ.toRingHom.mapMatrix M).transpose :=
  Matrix.ext fun _ _ => rfl

/-- `conjTrans σ` preserves `0`. -/
@[simp] theorem conjTrans_zero {n : ℕ} (σ : E ≃+* E) :
    conjTrans σ (0 : Matrix (Fin n) (Fin n) E) = 0 :=
  Matrix.ext fun _ _ => map_zero σ

/-- `conjTrans σ` preserves `1`. -/
@[simp] theorem conjTrans_one {n : ℕ} (σ : E ≃+* E) :
    conjTrans σ (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst h
    simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji]

/-- `conjTrans σ` is additive. -/
theorem conjTrans_add {n : ℕ} (σ : E ≃+* E) (M N : Matrix (Fin n) (Fin n) E) :
    conjTrans σ (M + N) = conjTrans σ M + conjTrans σ N :=
  Matrix.ext fun i j => map_add σ (M j i) (N j i)

/-- `conjTrans σ` commutes with subtraction. -/
theorem conjTrans_sub {n : ℕ} (σ : E ≃+* E) (M N : Matrix (Fin n) (Fin n) E) :
    conjTrans σ (M - N) = conjTrans σ M - conjTrans σ N :=
  Matrix.ext fun i j => map_sub σ (M j i) (N j i)

/-- `conjTrans σ` is a ring anti-homomorphism on `Matrix (Fin n) (Fin n) E`. -/
@[simp] theorem conjTrans_mul {n : ℕ} (σ : E ≃+* E) (M N : Matrix (Fin n) (Fin n) E) :
    conjTrans σ (M * N) = conjTrans σ N * conjTrans σ M := by
  refine Matrix.ext fun i j => ?_
  simp only [conjTrans_apply, Matrix.mul_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact mul_comm (σ (M j k)) (σ (N k i))

/-- `conjTrans σ` on a diagonal matrix applies `σ` to the diagonal entries. -/
@[simp] theorem conjTrans_diagonal {n : ℕ} (σ : E ≃+* E) (d : Fin n → E) :
    conjTrans σ (Matrix.diagonal d) = Matrix.diagonal (fun i => σ (d i)) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst h
    simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji]

/-- `conjTrans σ` swaps the indices of `Matrix.single p q x`. -/
@[simp] theorem conjTrans_single {n : ℕ} (σ : E ≃+* E) (p q : Fin n) (x : E) :
    conjTrans σ (Matrix.single p q x) = Matrix.single q p (σ x) := by
  refine Matrix.ext fun i j => ?_
  simp only [conjTrans_apply, Matrix.single_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    exact h2 ⟨h1.2, h1.1⟩
  · exfalso
    exact h1 ⟨h3.2, h3.1⟩
  · exact map_zero σ

/-- `conjTrans σ` is an involution when `σ` is involutive. -/
theorem conjTrans_conjTrans {n : ℕ} {σ : E ≃+* E} (hσ : ∀ x, σ (σ x) = x)
    (M : Matrix (Fin n) (Fin n) E) :
    conjTrans σ (conjTrans σ M) = M :=
  Matrix.ext fun i j => hσ (M i j)

/-- Determinant identity `det (conjTrans σ M) = σ (det M)`. -/
theorem det_conjTrans {n : ℕ} (σ : E ≃+* E) (M : Matrix (Fin n) (Fin n) E) :
    (conjTrans σ M).det = σ M.det := by
  rw [conjTrans_eq_transpose_mapMatrix, Matrix.det_transpose, ← RingHom.map_det]
  rfl

/-- Conjugate-transpose lifted to `Matrix.GeneralLinearGroup (Fin n) E`. -/
def conjTransGL {n : ℕ} (σ : E ≃+* E) (g : Matrix.GeneralLinearGroup (Fin n) E) :
    Matrix.GeneralLinearGroup (Fin n) E where
  val := conjTrans σ g.val
  inv := conjTrans σ (g⁻¹).val
  val_inv := by rw [← conjTrans_mul, Units.inv_mul, conjTrans_one]
  inv_val := by rw [← conjTrans_mul, Units.mul_inv, conjTrans_one]

/-- Underlying matrix of `conjTransGL σ g`. -/
@[simp] theorem val_conjTransGL {n : ℕ} (σ : E ≃+* E) (g : Matrix.GeneralLinearGroup (Fin n) E) :
    (conjTransGL σ g).val = conjTrans σ g.val := rfl

/-- `conjTransGL σ` preserves `1`. -/
@[simp] theorem conjTransGL_one {n : ℕ} (σ : E ≃+* E) :
    conjTransGL σ (1 : Matrix.GeneralLinearGroup (Fin n) E) = 1 :=
  Units.ext (conjTrans_one σ)

/-- `conjTransGL σ` reverses multiplication in `GL_n(E)`. -/
theorem conjTransGL_mul {n : ℕ} (σ : E ≃+* E)
    (g h : Matrix.GeneralLinearGroup (Fin n) E) :
    conjTransGL σ (g * h) = conjTransGL σ h * conjTransGL σ g :=
  Units.ext (conjTrans_mul σ g.val h.val)

/-- `conjTransGL σ` is involutive when `σ` is involutive. -/
theorem conjTransGL_conjTransGL {n : ℕ} {σ : E ≃+* E} (hσ : ∀ x, σ (σ x) = x)
    (g : Matrix.GeneralLinearGroup (Fin n) E) :
    conjTransGL σ (conjTransGL σ g) = g :=
  Units.ext (conjTrans_conjTrans hσ g.val)

/-- Compatibility of `conjTransGL` with `Matrix.GeneralLinearGroup.det`. -/
theorem det_conjTransGL {n : ℕ} (σ : E ≃+* E) (g : Matrix.GeneralLinearGroup (Fin n) E) :
    Matrix.GeneralLinearGroup.det (conjTransGL σ g) =
      unitConj σ (Matrix.GeneralLinearGroup.det g) :=
  Units.ext (det_conjTrans σ g.val)

end InvolutiveRing

/-! ### Part II: Antidiagonal Split Hermitian Form and Pairing -/

section AntidiagSemiring

/-- Concrete `n × n` antidiagonal split form matrix `J_n` with `(J_n)_{i, j} = δ_{i, rev(j)}`. -/
def antidiagForm (n : ℕ) (E : Type*) [Semiring E] : Matrix (Fin n) (Fin n) E :=
  Matrix.of (fun i j => if i = Fin.rev j then 1 else 0)

/-- Entrywise evaluation of `antidiagForm n E`. -/
@[simp] theorem antidiagForm_apply (n : ℕ) (E : Type*) [Semiring E] (i j : Fin n) :
    antidiagForm n E i j = if i = Fin.rev j then 1 else 0 := rfl

/-- Left multiplication by `antidiagForm n E` reverses row indices. -/
theorem antidiagForm_mul_apply {n : ℕ} {E : Type*} [Semiring E]
    (M : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    (antidiagForm n E * M) i j = M (Fin.rev i) j := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      antidiagForm n E i k * M k j = if k = Fin.rev i then M k j else 0 := by
    intro k
    rw [antidiagForm_apply]
    by_cases hk : k = Fin.rev i
    · subst hk
      rw [Fin.rev_rev]
      simp
    · have hik : i ≠ Fin.rev k := fun h2 => hk (by rw [h2, Fin.rev_rev])
      simp [hk, hik]
  simp_rw [hterm]
  simp

/-- Right multiplication by `antidiagForm n E` reverses column indices. -/
theorem mul_antidiagForm_apply {n : ℕ} {E : Type*} [Semiring E]
    (M : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    (M * antidiagForm n E) i j = M i (Fin.rev j) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      M i k * antidiagForm n E k j = if k = Fin.rev j then M i k else 0 := by
    intro k
    rw [antidiagForm_apply]
    by_cases hk : k = Fin.rev j
    · subst hk
      simp
    · simp [hk]
  simp_rw [hterm]
  simp

/-- Entrywise evaluation of conjugation `J_n * M * J_n`. -/
theorem antidiagForm_mul_mul_antidiagForm_apply {n : ℕ} {E : Type*} [Semiring E]
    (M : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    (antidiagForm n E * M * antidiagForm n E) i j = M (Fin.rev i) (Fin.rev j) := by
  rw [mul_antidiagForm_apply, antidiagForm_mul_apply]

/-- `antidiagForm n E` is involutive: `J_n * J_n = 1`. -/
@[simp] theorem antidiagForm_mul_self (n : ℕ) (E : Type*) [Semiring E] :
    antidiagForm n E * antidiagForm n E = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [antidiagForm_mul_apply, antidiagForm_apply]
  by_cases h : i = j
  · subst h
    simp
  · have hrev : Fin.rev i ≠ Fin.rev j := fun h2 => h (Fin.rev_injective h2)
    simp [h, hrev]

/-- `antidiagForm n E` is symmetric: `J_nᵀ = J_n`. -/
@[simp] theorem transpose_antidiagForm (n : ℕ) (E : Type*) [Semiring E] :
    (antidiagForm n E).transpose = antidiagForm n E := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.transpose_apply, antidiagForm_apply]
  by_cases h : j = Fin.rev i
  · subst h
    rw [Fin.rev_rev]
    simp
  · have h' : i ≠ Fin.rev j := fun h2 => h (by rw [h2, Fin.rev_rev])
    simp [h, h']

/-- Ring homomorphisms preserve `antidiagForm`. -/
theorem mapMatrix_antidiagForm {R E : Type*} [Semiring R] [Semiring E]
    (n : ℕ) (f : R →+* E) :
    f.mapMatrix (antidiagForm n R) = antidiagForm n E := by
  refine Matrix.ext fun i j => ?_
  change f (antidiagForm n R i j) = antidiagForm n E i j
  rw [antidiagForm_apply, antidiagForm_apply]
  split_ifs
  · exact map_one f
  · exact map_zero f

/-- Conjugating a diagonal matrix by `antidiagForm n E` reverses the diagonal. -/
theorem antidiagForm_mul_diagonal_mul_antidiagForm {n : ℕ} {E : Type*} [Semiring E]
    (d : Fin n → E) :
    antidiagForm n E * Matrix.diagonal d * antidiagForm n E =
      Matrix.diagonal (fun i => d (Fin.rev i)) := by
  refine Matrix.ext fun i j => ?_
  rw [antidiagForm_mul_mul_antidiagForm_apply]
  by_cases h : i = j
  · subst h
    simp
  · have hrev : Fin.rev i ≠ Fin.rev j := fun h2 => h (Fin.rev_injective h2)
    simp [h, hrev]

/-- Conjugating `Matrix.single p q x` by `antidiagForm n E` reverses `(p, q)`. -/
theorem antidiagForm_mul_single_mul_antidiagForm {n : ℕ} {E : Type*} [Semiring E]
    (p q : Fin n) (x : E) :
    antidiagForm n E * Matrix.single p q x * antidiagForm n E =
      Matrix.single (Fin.rev p) (Fin.rev q) x := by
  refine Matrix.ext fun i j => ?_
  rw [antidiagForm_mul_mul_antidiagForm_apply]
  simp only [Matrix.single_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    apply h2
    refine ⟨?_, ?_⟩
    · rw [h1.1, Fin.rev_rev]
    · rw [h1.2, Fin.rev_rev]
  · exfalso
    apply h1
    refine ⟨?_, ?_⟩
    · rw [← h3.1, Fin.rev_rev]
    · rw [← h3.2, Fin.rev_rev]
  · rfl

end AntidiagSemiring

section AntidiagCommRing

/-- `antidiagForm n E` bundled as an involutive element of `GL_n(E)`. -/
def antidiagGL (n : ℕ) (E : Type*) [CommRing E] : Matrix.GeneralLinearGroup (Fin n) E :=
  ⟨antidiagForm n E, antidiagForm n E, antidiagForm_mul_self n E, antidiagForm_mul_self n E⟩

/-- Underlying matrix of `antidiagGL n E`. -/
@[simp] theorem val_antidiagGL (n : ℕ) (E : Type*) [CommRing E] :
    (antidiagGL n E).val = antidiagForm n E := rfl

/-- `antidiagGL n E` squares to `1`. -/
@[simp] theorem antidiagGL_mul_self (n : ℕ) (E : Type*) [CommRing E] :
    antidiagGL n E * antidiagGL n E = 1 := Units.ext (antidiagForm_mul_self n E)

/-- `(antidiagGL n E)⁻¹ = antidiagGL n E`. -/
@[simp] theorem antidiagGL_inv (n : ℕ) (E : Type*) [CommRing E] :
    (antidiagGL n E)⁻¹ = antidiagGL n E := rfl

/-- `antidiagForm n E` is a unit in `Matrix (Fin n) (Fin n) E`. -/
theorem isUnit_antidiagForm (n : ℕ) (E : Type*) [CommRing E] : IsUnit (antidiagForm n E) :=
  (antidiagGL n E).isUnit

/-- The determinant of `antidiagForm n E` squares to `1`. -/
theorem det_antidiagForm_mul_self (n : ℕ) (E : Type*) [CommRing E] :
    (antidiagForm n E).det * (antidiagForm n E).det = 1 := by
  rw [← Matrix.det_mul, antidiagForm_mul_self, Matrix.det_one]

variable {E : Type*} [CommRing E]

/-- `antidiagForm n E` is Hermitian (`conjTrans σ J_n = J_n`). -/
@[simp] theorem conjTrans_antidiagForm (n : ℕ) (σ : E ≃+* E) :
    conjTrans σ (antidiagForm n E) = antidiagForm n E := by
  refine Matrix.ext fun i j => ?_
  rw [conjTrans_apply, antidiagForm_apply, antidiagForm_apply]
  split_ifs with h1 h2 h3
  · exact map_one σ
  · exfalso
    apply h2
    rw [h1, Fin.rev_rev]
  · exfalso
    apply h1
    rw [h3, Fin.rev_rev]
  · exact map_zero σ

/-- Antidiagonal sesquilinear Hermitian pairing `⟨v, w⟩_J = ∑_{i, j} σ(v_i) J_{i, j} w_j`. -/
def antidiagPairing {n : ℕ} (σ : E ≃+* E) (v w : Fin n → E) : E :=
  ∑ i : Fin n, ∑ j : Fin n, σ (v i) * antidiagForm n E i j * w j

/-- Explicit evaluation of the antidiagonal Hermitian pairing as `∑_i σ(v_i) w_{rev(i)}`. -/
theorem antidiagPairing_eval {n : ℕ} (σ : E ≃+* E) (v w : Fin n → E) :
    ∑ i : Fin n, ∑ j : Fin n, σ (v i) * antidiagForm n E i j * w j =
      ∑ i : Fin n, σ (v i) * w (Fin.rev i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ j : Fin n,
      σ (v i) * antidiagForm n E i j * w j =
        if j = Fin.rev i then σ (v i) * w j else 0 := by
    intro j
    rw [antidiagForm_apply]
    by_cases hj : j = Fin.rev i
    · subst hj
      rw [Fin.rev_rev]
      simp
    · have hij : i ≠ Fin.rev j := fun h2 => hj (by rw [h2, Fin.rev_rev])
      simp [hj, hij]
  simp_rw [hinner]
  simp

/-- `antidiagPairing` simplifies to `∑_i σ(v_i) * w(rev i)`. -/
@[simp] theorem antidiagPairing_eq_sum_rev {n : ℕ} (σ : E ≃+* E) (v w : Fin n → E) :
    antidiagPairing σ v w = ∑ i : Fin n, σ (v i) * w (Fin.rev i) :=
  antidiagPairing_eval σ v w

/-- Hermitian symmetry `σ ⟨v, w⟩_J = ⟨w, v⟩_J` under involutive `σ`. -/
theorem sigma_antidiagPairing {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (v w : Fin n → E) :
    σ (antidiagPairing σ v w) = antidiagPairing σ w v := by
  rw [antidiagPairing_eq_sum_rev, antidiagPairing_eq_sum_rev, map_sum,
    ← Equiv.sum_comp Fin.revPerm (fun i => σ (w i) * v (Fin.rev i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, map_mul, hσ (v i)]
  exact mul_comm (v i) (σ (w (Fin.rev i)))

end AntidiagCommRing

/-! ### Part III: Quasi-Split Unitary Group and Hyperspecial Integral Functoriality -/

section UnitaryGroup

variable {E : Type*} [CommRing E]

private lemma inv_val_of_unitary_eq {n : ℕ} {σ : E ≃+* E}
    {g : Matrix.GeneralLinearGroup (Fin n) E}
    (hg : conjTrans σ g.val * antidiagForm n E * g.val = antidiagForm n E) :
    (g⁻¹).val = antidiagForm n E * conjTrans σ g.val * antidiagForm n E := by
  have hleft : (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) * g.val = 1 := by
    calc
      (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) * g.val =
          antidiagForm n E * (conjTrans σ g.val * antidiagForm n E * g.val) := by
        simp [mul_assoc]
      _ = antidiagForm n E * antidiagForm n E := by rw [hg]
      _ = 1 := antidiagForm_mul_self n E
  calc
    (g⁻¹).val = 1 * (g⁻¹).val := by rw [one_mul]
    _ = (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) * g.val * (g⁻¹).val := by
      rw [hleft]
    _ = (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) * (g.val * (g⁻¹).val) := by
      rw [mul_assoc]
    _ = antidiagForm n E * conjTrans σ g.val * antidiagForm n E := by
      rw [Units.mul_inv, mul_one]

/-- Concrete quasi-split unitary group `U_J(n, E, σ) ≤ GL_n(E)` preserving `antidiagForm n E`. -/
def quasiSplitUnitarySubgroup (n : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) E) where
  carrier := {g | conjTrans σ g.val * antidiagForm n E * g.val = antidiagForm n E}
  one_mem' := by
    change conjTrans σ (1 : Matrix (Fin n) (Fin n) E) * antidiagForm n E * 1 = antidiagForm n E
    simp
  mul_mem' {a b} ha hb := by
    change conjTrans σ (a.val * b.val) * antidiagForm n E * (a.val * b.val) = antidiagForm n E
    have ha' : conjTrans σ a.val * antidiagForm n E * a.val = antidiagForm n E := ha
    have hb' : conjTrans σ b.val * antidiagForm n E * b.val = antidiagForm n E := hb
    calc
      conjTrans σ (a.val * b.val) * antidiagForm n E * (a.val * b.val) =
          conjTrans σ b.val * (conjTrans σ a.val * antidiagForm n E * a.val) * b.val := by
        rw [conjTrans_mul]
        simp [mul_assoc]
      _ = conjTrans σ b.val * antidiagForm n E * b.val := by rw [ha']
      _ = antidiagForm n E := hb'
  inv_mem' {g} hg := by
    change conjTrans σ (g⁻¹).val * antidiagForm n E * (g⁻¹).val = antidiagForm n E
    have hval := inv_val_of_unitary_eq hg
    have hright : g.val * (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) = 1 := by
      rw [← hval]
      exact Units.mul_inv g
    rw [hval]
    calc
      conjTrans σ (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) *
          antidiagForm n E * (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) =
          antidiagForm n E * g.val * (antidiagForm n E * antidiagForm n E) *
            (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) := by
        rw [conjTrans_mul, conjTrans_mul, conjTrans_antidiagForm, conjTrans_conjTrans hσ]
        simp [mul_assoc]
      _ = antidiagForm n E *
            (g.val * (antidiagForm n E * conjTrans σ g.val * antidiagForm n E)) := by
        rw [antidiagForm_mul_self, mul_one, mul_assoc]
      _ = antidiagForm n E := by rw [hright, mul_one]

/-- Membership criterion for `quasiSplitUnitarySubgroup n σ hσ`. -/
@[simp] theorem mem_quasiSplitUnitarySubgroup {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (g : Matrix.GeneralLinearGroup (Fin n) E) :
    g ∈ quasiSplitUnitarySubgroup n σ hσ ↔
      conjTrans σ g.val * antidiagForm n E * g.val = antidiagForm n E := Iff.rfl

/-- The longest Weyl permutation matrix `antidiagGL n E` belongs to `quasiSplitUnitarySubgroup`. -/
theorem antidiagGL_mem_quasiSplitUnitarySubgroup (n : ℕ) (σ : E ≃+* E)
    (hσ : ∀ x, σ (σ x) = x) :
    antidiagGL n E ∈ quasiSplitUnitarySubgroup n σ hσ := by
  rw [mem_quasiSplitUnitarySubgroup, val_antidiagGL, conjTrans_antidiagForm,
    antidiagForm_mul_self, one_mul]

/-- Explicit matrix formula `(g⁻¹).val = J_n * conjTrans σ g.val * J_n` for `g ∈ U_J(n, E, σ)`. -/
theorem inv_val_of_mem_quasiSplitUnitarySubgroup {n : ℕ} {σ : E ≃+* E}
    {hσ : ∀ x, σ (σ x) = x} {g : Matrix.GeneralLinearGroup (Fin n) E}
    (hg : g ∈ quasiSplitUnitarySubgroup n σ hσ) :
    (g⁻¹).val = antidiagForm n E * conjTrans σ g.val * antidiagForm n E :=
  inv_val_of_unitary_eq hg

/-- Entrywise formula for `(g⁻¹).val` when `g ∈ quasiSplitUnitarySubgroup n σ hσ`. -/
theorem inv_apply_of_mem_quasiSplitUnitarySubgroup {n : ℕ} {σ : E ≃+* E}
    {hσ : ∀ x, σ (σ x) = x} {g : Matrix.GeneralLinearGroup (Fin n) E}
    (hg : g ∈ quasiSplitUnitarySubgroup n σ hσ) (i j : Fin n) :
    (g⁻¹).val i j = σ (g.val (Fin.rev j) (Fin.rev i)) := by
  rw [inv_val_of_mem_quasiSplitUnitarySubgroup hg, antidiagForm_mul_mul_antidiagForm_apply,
    conjTrans_apply]

/-- Dual unitary identity `g * J_n * conjTrans σ g = J_n` for `g ∈ U_J(n, E, σ)`. -/
theorem mul_antidiagForm_mul_conjTrans_of_mem {n : ℕ} {σ : E ≃+* E}
    {hσ : ∀ x, σ (σ x) = x} {g : Matrix.GeneralLinearGroup (Fin n) E}
    (hg : g ∈ quasiSplitUnitarySubgroup n σ hσ) :
    g.val * antidiagForm n E * conjTrans σ g.val = antidiagForm n E := by
  have h1 : g.val * (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) = 1 := by
    rw [← inv_val_of_mem_quasiSplitUnitarySubgroup hg]
    exact Units.mul_inv g
  calc
    g.val * antidiagForm n E * conjTrans σ g.val =
        g.val * (antidiagForm n E * conjTrans σ g.val * antidiagForm n E) * antidiagForm n E := by
      simp [mul_assoc, antidiagForm_mul_self]
    _ = antidiagForm n E := by rw [h1, one_mul]

/-- `quasiSplitUnitarySubgroup n σ hσ` is closed under `conjTransGL σ`. -/
theorem conjTransGL_mem_quasiSplitUnitarySubgroup {n : ℕ} {σ : E ≃+* E}
    {hσ : ∀ x, σ (σ x) = x} {g : Matrix.GeneralLinearGroup (Fin n) E}
    (hg : g ∈ quasiSplitUnitarySubgroup n σ hσ) :
    conjTransGL σ g ∈ quasiSplitUnitarySubgroup n σ hσ := by
  rw [mem_quasiSplitUnitarySubgroup, val_conjTransGL, conjTrans_conjTrans hσ]
  exact mul_antidiagForm_mul_conjTrans_of_mem hg

/-- Norm-1 determinant theorem: `σ(det g) * det g = 1` for every `g ∈ U_J(n, E, σ)`. -/
theorem det_norm_eq_one_of_mem_quasiSplitUnitarySubgroup {n : ℕ} {σ : E ≃+* E}
    {hσ : ∀ x, σ (σ x) = x} {g : Matrix.GeneralLinearGroup (Fin n) E}
    (hg : g ∈ quasiSplitUnitarySubgroup n σ hσ) :
    σ (Matrix.GeneralLinearGroup.det g : E) * (Matrix.GeneralLinearGroup.det g : E) = 1 := by
  have hdet := congrArg Matrix.det (mem_quasiSplitUnitarySubgroup σ hσ g |>.mp hg)
  rw [Matrix.det_mul, Matrix.det_mul, det_conjTrans] at hdet
  have hcoe : (Matrix.GeneralLinearGroup.det g : E) = g.val.det := rfl
  rw [hcoe]
  calc
    σ g.val.det * g.val.det =
        σ g.val.det * g.val.det * ((antidiagForm n E).det * (antidiagForm n E).det) := by
      rw [det_antidiagForm_mul_self, mul_one]
    _ = (σ g.val.det * (antidiagForm n E).det * g.val.det) * (antidiagForm n E).det := by ring
    _ = (antidiagForm n E).det * (antidiagForm n E).det := by rw [hdet]
    _ = 1 := det_antidiagForm_mul_self n E

/-- Norm-one determinant homomorphism `det : U_J(n, E, σ) →* normOneUnits σ`. -/
def unitaryDetHom (n : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    quasiSplitUnitarySubgroup n σ hσ →* normOneUnits σ where
  toFun g := ⟨Matrix.GeneralLinearGroup.det g.val,
    det_norm_eq_one_of_mem_quasiSplitUnitarySubgroup g.prop⟩
  map_one' := by
    ext
    simp
  map_mul' _ _ := by
    ext
    simp

/-- Elements of `quasiSplitUnitarySubgroup n σ hσ` preserve `antidiagPairing σ`. -/
theorem antidiagPairing_mulVec_of_mem {n : ℕ} {σ : E ≃+* E}
    {hσ : ∀ x, σ (σ x) = x} {g : Matrix.GeneralLinearGroup (Fin n) E}
    (hg : g ∈ quasiSplitUnitarySubgroup n σ hσ) (v w : Fin n → E) :
    antidiagPairing σ (g.val *ᵥ v) (g.val *ᵥ w) = antidiagPairing σ v w := by
  rw [mem_quasiSplitUnitarySubgroup] at hg
  have hdot : ∀ x y : Fin n → E,
      antidiagPairing σ x y = dotProduct (fun i => σ (x i)) (antidiagForm n E *ᵥ y) := by
    intro x y
    simp only [antidiagPairing, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hvec : (fun i => σ ((g.val *ᵥ v) i)) =
      Matrix.vecMul (fun a => σ (v a)) (conjTrans σ g.val) := by
    funext i
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, map_mul, conjTrans_apply]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hadj : ∀ (u z : Fin n → E) (A : Matrix (Fin n) (Fin n) E),
      dotProduct (Matrix.vecMul u A) z = dotProduct u (A *ᵥ z) := by
    intro u z A
    simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hdot, hdot, hvec, hadj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg]

end UnitaryGroup

section HyperspecialFunctoriality

/-- Equivariant ring homomorphisms carry `U_J(n, R, σ_R)` into `U_J(n, E, σ_E)`. -/
theorem map_mem_quasiSplitUnitarySubgroup {R E : Type*} [CommRing R] [CommRing E]
    (n : ℕ) (σ_R : R ≃+* R) (hσ_R : ∀ r, σ_R (σ_R r) = r)
    (σ_E : E ≃+* E) (hσ_E : ∀ x, σ_E (σ_E x) = x)
    (f : R →+* E) (hf : ∀ r, f (σ_R r) = σ_E (f r))
    {k : Matrix.GeneralLinearGroup (Fin n) R}
    (hk : k ∈ quasiSplitUnitarySubgroup n σ_R hσ_R) :
    Matrix.GeneralLinearGroup.map f k ∈ quasiSplitUnitarySubgroup n σ_E hσ_E := by
  rw [mem_quasiSplitUnitarySubgroup] at hk ⊢
  have hval : (Matrix.GeneralLinearGroup.map f k).val = f.mapMatrix k.val :=
    Matrix.ext fun _ _ => rfl
  have hconj : conjTrans σ_E (f.mapMatrix k.val) = f.mapMatrix (conjTrans σ_R k.val) :=
    Matrix.ext fun i j => (hf (k.val j i)).symm
  rw [hval, hconj, ← mapMatrix_antidiagForm n f, ← map_mul, ← map_mul, hk]

/-- Functorial group homomorphism `U_J(n, R, σ_R) →* U_J(n, E, σ_E)` induced by `f : R →+* E`,
modelling the hyperspecial inclusion `K_v = U_J(n, 𝒪_{E_v}, σ) → U_J(n, E_v, σ)`. -/
def mapQuasiSplitUnitary {R E : Type*} [CommRing R] [CommRing E]
    (n : ℕ) (σ_R : R ≃+* R) (hσ_R : ∀ r, σ_R (σ_R r) = r)
    (σ_E : E ≃+* E) (hσ_E : ∀ x, σ_E (σ_E x) = x)
    (f : R →+* E) (hf : ∀ r, f (σ_R r) = σ_E (f r)) :
    quasiSplitUnitarySubgroup n σ_R hσ_R →* quasiSplitUnitarySubgroup n σ_E hσ_E where
  toFun k := ⟨Matrix.GeneralLinearGroup.map f k.val,
    map_mem_quasiSplitUnitarySubgroup n σ_R hσ_R σ_E hσ_E f hf k.prop⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map f))
  map_mul' a b := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map f) a.val b.val)

/-- Underlying `GL_n(E)` element of `mapQuasiSplitUnitary`. -/
@[simp] theorem val_mapQuasiSplitUnitary {R E : Type*} [CommRing R] [CommRing E]
    (n : ℕ) (σ_R : R ≃+* R) (hσ_R : ∀ r, σ_R (σ_R r) = r)
    (σ_E : E ≃+* E) (hσ_E : ∀ x, σ_E (σ_E x) = x)
    (f : R →+* E) (hf : ∀ r, f (σ_R r) = σ_E (f r))
    (k : quasiSplitUnitarySubgroup n σ_R hσ_R) :
    (mapQuasiSplitUnitary n σ_R hσ_R σ_E hσ_E f hf k).val =
      Matrix.GeneralLinearGroup.map f k.val := rfl

/-- Exact integral pullback property: if `f : R →+* E` is injective, `k ∈ GL_n(R)` lies in
`U_J(n, R, σ_R)` if and only if its image lies in `U_J(n, E, σ_E)`. -/
theorem map_mem_quasiSplitUnitarySubgroup_iff {R E : Type*} [CommRing R] [CommRing E]
    (n : ℕ) (σ_R : R ≃+* R) (hσ_R : ∀ r, σ_R (σ_R r) = r)
    (σ_E : E ≃+* E) (hσ_E : ∀ x, σ_E (σ_E x) = x)
    (f : R →+* E) (hf : ∀ r, f (σ_R r) = σ_E (f r)) (hfinj : Function.Injective f)
    (k : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.map f k ∈ quasiSplitUnitarySubgroup n σ_E hσ_E ↔
      k ∈ quasiSplitUnitarySubgroup n σ_R hσ_R := by
  refine ⟨?_, map_mem_quasiSplitUnitarySubgroup n σ_R hσ_R σ_E hσ_E f hf⟩
  intro hk
  rw [mem_quasiSplitUnitarySubgroup] at hk ⊢
  refine Matrix.ext fun i j => hfinj ?_
  have hval : (Matrix.GeneralLinearGroup.map f k).val = f.mapMatrix k.val :=
    Matrix.ext fun _ _ => rfl
  have hconj : conjTrans σ_E (f.mapMatrix k.val) = f.mapMatrix (conjTrans σ_R k.val) :=
    Matrix.ext fun a b => (hf (k.val b a)).symm
  rw [hval, hconj, ← mapMatrix_antidiagForm n f, ← map_mul, ← map_mul] at hk
  exact congrArg (fun M => M i j) hk

/-- `mapQuasiSplitUnitary` is injective whenever `f : R →+* E` is injective. -/
theorem mapQuasiSplitUnitary_injective {R E : Type*} [CommRing R] [CommRing E]
    (n : ℕ) (σ_R : R ≃+* R) (hσ_R : ∀ r, σ_R (σ_R r) = r)
    (σ_E : E ≃+* E) (hσ_E : ∀ x, σ_E (σ_E x) = x)
    (f : R →+* E) (hf : ∀ r, f (σ_R r) = σ_E (f r)) (hfinj : Function.Injective f) :
    Function.Injective (mapQuasiSplitUnitary n σ_R hσ_R σ_E hσ_E f hf) := by
  intro a b hab
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => hfinj ?_))
  exact congrArg (fun M => M i j) (congrArg Units.val (congrArg Subtype.val hab))

/-- Restriction of an involutive ring automorphism `σ` to a `σ`-stable subring `𝒪 : Subring E`. -/
def restrictInvolution {E : Type*} [CommRing E] (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (𝒪 : Subring E) (h𝒪 : ∀ x ∈ 𝒪, σ x ∈ 𝒪) : 𝒪 ≃+* 𝒪 where
  toFun x := ⟨σ x.val, h𝒪 x.val x.prop⟩
  invFun x := ⟨σ x.val, h𝒪 x.val x.prop⟩
  left_inv x := Subtype.ext (hσ x.val)
  right_inv x := Subtype.ext (hσ x.val)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)

/-- `restrictInvolution σ hσ 𝒪 h𝒪` is involutive on `𝒪`. -/
theorem restrictInvolution_involutive {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : ∀ x, σ (σ x) = x) (𝒪 : Subring E) (h𝒪 : ∀ x ∈ 𝒪, σ x ∈ 𝒪) (x : 𝒪) :
    restrictInvolution σ hσ 𝒪 h𝒪 (restrictInvolution σ hσ 𝒪 h𝒪 x) = x :=
  Subtype.ext (hσ x.val)

/-- Integral hyperspecial subgroup inclusion `U_J(n, 𝒪, σ) →* U_J(n, E, σ)` for `𝒪 ≤ E`. -/
def subringUnitaryInclusion {E : Type*} [CommRing E] (n : ℕ)
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (𝒪 : Subring E) (h𝒪 : ∀ x ∈ 𝒪, σ x ∈ 𝒪) :
    quasiSplitUnitarySubgroup n (restrictInvolution σ hσ 𝒪 h𝒪)
      (restrictInvolution_involutive σ hσ 𝒪 h𝒪) →*
      quasiSplitUnitarySubgroup n σ hσ :=
  mapQuasiSplitUnitary n (restrictInvolution σ hσ 𝒪 h𝒪)
    (restrictInvolution_involutive σ hσ 𝒪 h𝒪) σ hσ 𝒪.subtype (fun _ => rfl)

/-- `subringUnitaryInclusion` is always injective. -/
theorem subringUnitaryInclusion_injective {E : Type*} [CommRing E] (n : ℕ)
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (𝒪 : Subring E) (h𝒪 : ∀ x ∈ 𝒪, σ x ∈ 𝒪) :
    Function.Injective (subringUnitaryInclusion n σ hσ 𝒪 h𝒪) :=
  mapQuasiSplitUnitary_injective n (restrictInvolution σ hσ 𝒪 h𝒪)
    (restrictInvolution_involutive σ hσ 𝒪 h𝒪) σ hσ 𝒪.subtype (fun _ => rfl) Subtype.val_injective

end HyperspecialFunctoriality

/-! ### Part IV: Gaussian Integral and Rational Models and Non-Vacuity Witnesses -/

section GaussianModels

/-- Gaussian conjugation `a + b i ↦ a - b i` on `ℤ[i] = Zsqrtd (-1)`. -/
def gaussConj : Zsqrtd (-1) ≃+* Zsqrtd (-1) := starRingAut

/-- Evaluation of `gaussConj` on `⟨a, b⟩ : Zsqrtd (-1)`. -/
@[simp] theorem gaussConj_mk (a b : ℤ) : gaussConj ⟨a, b⟩ = ⟨a, -b⟩ := Zsqrtd.star_mk a b

/-- `gaussConj` is unconditionally involutive on `Zsqrtd (-1)`. -/
theorem gaussConj_involutive (z : Zsqrtd (-1)) : gaussConj (gaussConj z) = z := star_star z

/-- Gaussian-rational conjugation `a + b i ↦ a - b i` on `ℚ(i) = QuadraticAlgebra ℚ (-1) 0`. -/
def gaussRatConj : QuadraticAlgebra ℚ (-1) 0 ≃+* QuadraticAlgebra ℚ (-1) 0 := starRingAut

/-- Evaluation of `gaussRatConj` on `⟨a, b⟩ : QuadraticAlgebra ℚ (-1) 0`. -/
@[simp] theorem gaussRatConj_mk (a b : ℚ) : gaussRatConj ⟨a, b⟩ = ⟨a, -b⟩ := by
  change star (⟨a, b⟩ : QuadraticAlgebra ℚ (-1) 0) = ⟨a, -b⟩
  rw [QuadraticAlgebra.star_mk]
  simp

/-- `gaussRatConj` is unconditionally involutive on `QuadraticAlgebra ℚ (-1) 0`. -/
theorem gaussRatConj_involutive (z : QuadraticAlgebra ℚ (-1) 0) :
    gaussRatConj (gaussRatConj z) = z := star_star z

/-- Canonical integral ring inclusion `ℤ[i] →+* ℚ(i)`. -/
def gaussIntToRatHom : Zsqrtd (-1) →+* QuadraticAlgebra ℚ (-1) 0 where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := rfl
  map_mul' x y := by
    ext
    · simp
    · simp
  map_zero' := rfl
  map_add' x y := by
    ext
    · simp
    · simp

/-- Evaluation of `gaussIntToRatHom` on `⟨a, b⟩`. -/
@[simp] theorem gaussIntToRatHom_mk (a b : ℤ) :
    gaussIntToRatHom ⟨a, b⟩ = ⟨(a : ℚ), (b : ℚ)⟩ := rfl

/-- `gaussIntToRatHom` is equivariant with respect to `gaussConj` and `gaussRatConj`. -/
theorem gaussIntToRatHom_equivariant (z : Zsqrtd (-1)) :
    gaussIntToRatHom (gaussConj z) = gaussRatConj (gaussIntToRatHom z) := by
  rcases z with ⟨a, b⟩
  simp

/-- `gaussIntToRatHom` is injective. -/
theorem gaussIntToRatHom_injective : Function.Injective gaussIntToRatHom := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  ext
  · exact Int.cast_injective (congrArg QuadraticAlgebra.re h)
  · exact Int.cast_injective (congrArg QuadraticAlgebra.im h)

/-- Concrete hyperspecial unitary inclusion `U_J(n, ℤ[i]) →* U_J(n, ℚ(i))`. -/
def gaussHyperspecialInclusion (n : ℕ) :
    quasiSplitUnitarySubgroup n gaussConj gaussConj_involutive →*
      quasiSplitUnitarySubgroup n gaussRatConj gaussRatConj_involutive :=
  mapQuasiSplitUnitary n gaussConj gaussConj_involutive gaussRatConj gaussRatConj_involutive
    gaussIntToRatHom gaussIntToRatHom_equivariant

/-- `gaussHyperspecialInclusion n` is injective for every `n`. -/
theorem gaussHyperspecialInclusion_injective (n : ℕ) :
    Function.Injective (gaussHyperspecialInclusion n) :=
  mapQuasiSplitUnitary_injective n gaussConj gaussConj_involutive gaussRatConj
    gaussRatConj_involutive gaussIntToRatHom gaussIntToRatHom_equivariant
    gaussIntToRatHom_injective

/-- Concrete unit `i = ⟨0, 1⟩` in `(Zsqrtd (-1))ˣ`. -/
def gaussUnitI : (Zsqrtd (-1))ˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := by decide
  inv_val := by decide

/-- `gaussUnitI` has relative norm `1` under `gaussConj` and is distinct from `1`. -/
theorem gaussUnitI_mem_normOneUnits :
    gaussUnitI ∈ normOneUnits gaussConj ∧ (gaussUnitI : Zsqrtd (-1)) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_normOneUnits]
    decide
  · intro h
    have him : (1 : ℤ) = 0 := congrArg Zsqrtd.im h
    omega

/-- Non-torsion norm-one Cayley unit `(3 + 4i) / 5` in `(QuadraticAlgebra ℚ (-1) 0)ˣ`. -/
def gaussRatPythagUnit : (QuadraticAlgebra ℚ (-1) 0)ˣ where
  val := ⟨3 / 5, 4 / 5⟩
  inv := ⟨3 / 5, -4 / 5⟩
  val_inv := by
    ext
    · norm_num
    · norm_num
  inv_val := by
    ext
    · norm_num
    · norm_num

/-- `(3 + 4i) / 5` belongs to `normOneUnits gaussRatConj` and is distinct from `1`. -/
theorem gaussRatPythagUnit_mem_normOneUnits :
    gaussRatPythagUnit ∈ normOneUnits gaussRatConj ∧
      (gaussRatPythagUnit : QuadraticAlgebra ℚ (-1) 0) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_normOneUnits]
    ext
    · norm_num [gaussRatPythagUnit]
    · norm_num [gaussRatPythagUnit]
  · intro h
    have him : (4 / 5 : ℚ) = 0 := congrArg QuadraticAlgebra.im h
    norm_num at him

/-- Distinct non-trivial Weyl swap witness `antidiagGL 2 (Zsqrtd (-1)) ≠ 1` in `U_J(2, ℤ[i])`. -/
theorem gaussWeylSwap2_mem_and_ne_one :
    antidiagGL 2 (Zsqrtd (-1)) ∈ quasiSplitUnitarySubgroup 2 gaussConj gaussConj_involutive ∧
      antidiagGL 2 (Zsqrtd (-1)) ≠ 1 := by
  refine ⟨antidiagGL_mem_quasiSplitUnitarySubgroup 2 gaussConj gaussConj_involutive, ?_⟩
  intro h
  have hent := congrArg (fun M => M 0 0) (congrArg Units.val h)
  simp [antidiagGL, Fin.rev] at hent

end GaussianModels

end UnramifiedUnitarySatake.QuasiSplitForm

end
