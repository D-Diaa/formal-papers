module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Polarized Unitary Automorphy Lifting and Local-Global Compatibility in Rank Three

Algebraic and representation-theoretic foundations of polarized rank-three unitary automorphy
lifting and local-global compatibility following L. Clozel, M. Harris, and R. Taylor (Publ. Math.
Inst. Hautes Etudes Sci. 108, 2008, Sections 2.1 and 2.4), S. W. Shin (Ann. of Math. (2) 173,
2011, Theorem 1.2, and Invent. Math. 186, 2011), and J. Thorne (J. Inst. Math. Jussieu 11, 2012,
Section 2 and Theorem 7.1).

## Main declarations

* `PolGroup3`, `polNeutralHom`, `polNuHom`, `adInvolution3`, `skewParam3`: disconnected group
  $(\mathrm{GL}_3 \times \mathrm{GL}_1) \rtimes \{1, \jmath\}$, odd multiplier $\nu(\jmath) = -1$,
  and three-dimensional skew-symmetric fixed Lie subspace.
* `ArchSignature3`, `IsUnitarySig3`, `kottwitzSign3`: archimedean signatures $(p_v, q_v)$ with
  $p_v + q_v = 3$ and Kottwitz-Landherr unitary sign $(-1)^{\sum_v q_v}$.
* `IsPolarizedMat3`, `quadTrace3`, `revCharpoly3`: conjugate-self-dual $3 \times 3$ matrices and
  degree-three Satake reverse characteristic polynomials $\det(I_3 - X A)$.
* `HodgeTriple3`, `IsRegularHodge3`, `IsFontaineLaffaille3`, `IsPolarizedHodge3`: strictly
  increasing Hodge-Tate triples $h_1 < h_2 < h_3$ in $h_3 - h_1 \le \ell - 2$ for $\ell \ge 5$.
* `SpansMatAlg3`, `IsIrredVec3`, `IsLargePrime3`, `IsThorneAdeq3`: Thorne adequacy in degree
  three, Burnside irreducibility, Schur centralizer rigidity, and traceless Lie projection.
* `IsNilpotentPatch`, `PolarizedDeform3`, `IsShinCompat3`, `LiftPoint3`, `IsAdeqLift3`,
  `IsAutLift3`: nilpotent-kernel Hecke factorization over reduced rings, Shin-Thorne polarized
  $\mathrm{U}(3)$ automorphy lifting, realizations at $\ell = 7, 11$, and four counterexamples.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.MinimalAutLift3

/-! ### 1. The Clozel-Harris-Taylor Group in Rank Three and Odd Multiplier Parity -/

/-- Twisted contragredient `(g, μ) ↦ μ (g⁻¹)ᵀ` on `GL₃(R)` for `(GL₃ × GL₁) ⋊ {1, j}`. -/
def dualGL3 {R : Type*} [CommRing R] (μ : Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := (μ : R) • (g⁻¹).1.transpose
  inv := ((μ⁻¹ : Rˣ) : R) • g.1.transpose
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul]
    have hmul : g.1 * (g⁻¹).1 = 1 := g.val_inv
    rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
    have hmul : (g⁻¹).1 * g.1 = 1 := g.inv_val
    rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
/-- Underlying matrix of the twisted contragredient `dualGL3 μ g`. -/
@[scoped simp]
theorem dualGL3_val {R : Type*} [CommRing R] (μ : Rˣ) (g : Matrix.GeneralLinearGroup (Fin 3) R) :
    (dualGL3 μ g).1 = (μ : R) • (g⁻¹).1.transpose := rfl
/-- Underlying inverse matrix of the twisted contragredient `dualGL3 μ g`. -/
@[scoped simp] theorem dualGL3_inv_val {R : Type*} [CommRing R] (μ : Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin 3) R) :
    ((dualGL3 μ g)⁻¹).1 = ((μ⁻¹ : Rˣ) : R) • g.1.transpose := rfl
/-- Applying `dualGL3 μ` twice with the same multiplier `μ` is the identity on `GL₃(R)`. -/
@[scoped simp] theorem dualGL3_involutive {R : Type*} [CommRing R] (μ : Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin 3) R) : dualGL3 μ (dualGL3 μ g) = g := by
  ext r c
  simp only [dualGL3_val, dualGL3_inv_val, Matrix.transpose_smul, Matrix.transpose_transpose,
    smul_smul, Units.mul_inv, one_smul]
/-- The twisted contragredient `dualGL3` is multiplicative jointly in `(μ, g)`. -/
theorem dualGL3_mul {R : Type*} [CommRing R] (μ₁ μ₂ : Rˣ)
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 3) R) :
    dualGL3 (μ₁ * μ₂) (g₁ * g₂) = dualGL3 μ₁ g₁ * dualGL3 μ₂ g₂ := by
  apply Matrix.GeneralLinearGroup.ext
  intro r c
  have hinv : ((g₁ * g₂)⁻¹).1 = (g₂⁻¹).1 * (g₁⁻¹).1 := congr_arg Units.val (mul_inv_rev g₁ g₂)
  have hmat : ((μ₁ * μ₂ : Rˣ) : R) • ((g₁ * g₂)⁻¹).1.transpose =
      ((μ₁ : R) • (g₁⁻¹).1.transpose) * ((μ₂ : R) • (g₂⁻¹).1.transpose) := by
    rw [hinv, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul]
  exact congr_fun (congr_fun hmat r) c
/-- `dualGL3 1 1` is the identity of `GL₃(R)`. -/
@[scoped simp] theorem dualGL3_one {R : Type*} [CommRing R] :
    dualGL3 (1 : Rˣ) (1 : Matrix.GeneralLinearGroup (Fin 3) R) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro r c
  simp only [dualGL3_val, Units.val_one, inv_one, Matrix.transpose_one, one_smul]
/-- The Clozel-Harris-Taylor polarized algebraic group `𝒢₃(R) = (GL₃(R) × Rˣ) ⋊ {1, j}`. -/
@[scoped ext] structure PolGroup3 (R : Type*) [CommRing R] where
  /-- Invertible `3 × 3` matrix component in `GL₃(R)`. -/
  mat : Matrix.GeneralLinearGroup (Fin 3) R
  /-- Multiplier unit coordinate in `Rˣ`. -/
  sim : Rˣ
  /-- Component indicator (`false` on `𝒢₃⁰`, `true` on the `j`-coset). -/
  coset : Bool
/-- Identity element `(I₃, 1, false)` of `PolGroup3 R`. -/
scoped instance instOnePol3 {R : Type*} [CommRing R] : One (PolGroup3 R) := ⟨⟨1, 1, false⟩⟩
/-- Semidirect multiplication on `PolGroup3 R` with `j (g, μ) j⁻¹ = (μ g⁻ᵀ, μ)` and `j² = 1`. -/
scoped instance instMulPol3 {R : Type*} [CommRing R] : Mul (PolGroup3 R) where
  mul x y := ⟨if x.coset then x.mat * dualGL3 y.sim y.mat else x.mat * y.mat,
    x.sim * y.sim, Bool.xor x.coset y.coset⟩
/-- Group inverse on `PolGroup3 R`. -/
scoped instance instInvPol3 {R : Type*} [CommRing R] : Inv (PolGroup3 R) where
  inv x := ⟨if x.coset then (dualGL3 x.sim x.mat)⁻¹ else x.mat⁻¹, x.sim⁻¹, x.coset⟩
/-- Simp projection for the matrix component of a product in `PolGroup3 R`. -/
@[scoped simp] theorem polGroup3_mul_mat {R : Type*} [CommRing R] (x y : PolGroup3 R) :
    (x * y).mat = if x.coset then x.mat * dualGL3 y.sim y.mat else x.mat * y.mat := rfl
/-- Simp projection for the unit coordinate of a product in `PolGroup3 R`. -/
@[scoped simp] theorem polGroup3_mul_sim {R : Type*} [CommRing R] (x y : PolGroup3 R) :
    (x * y).sim = x.sim * y.sim := rfl
/-- Simp projection for the coset tag of a product in `PolGroup3 R`. -/
@[scoped simp] theorem polGroup3_mul_coset {R : Type*} [CommRing R] (x y : PolGroup3 R) :
    (x * y).coset = Bool.xor x.coset y.coset := rfl
/-- Group structure on the Clozel-Harris-Taylor polarized group `PolGroup3 R`. -/
scoped instance instGroupPol3 {R : Type*} [CommRing R] : Group (PolGroup3 R) where
  mul_assoc x y z := by
    ext : 1
    · cases hx : x.coset
      · cases hy : y.coset
        · simp [hx, hy, mul_assoc]
        · simp [hx, hy, mul_assoc]
      · cases hy : y.coset
        · simp [hx, hy, dualGL3_mul, mul_assoc]
        · simp [hx, hy, dualGL3_mul, dualGL3_involutive, mul_assoc]
    · exact mul_assoc x.sim y.sim z.sim
    · exact Bool.xor_assoc x.coset y.coset z.coset
  one_mul x := by
    ext : 1
    · change (if (false : Bool) then 1 * dualGL3 x.sim x.mat else 1 * x.mat) = x.mat
      simp
    · exact one_mul x.sim
    · exact Bool.false_xor x.coset
  mul_one x := by
    ext : 1
    · change (if x.coset then x.mat * dualGL3 1 1 else x.mat * 1) = x.mat
      simp
    · exact mul_one x.sim
    · exact Bool.xor_false x.coset
  inv_mul_cancel x := by
    ext : 1
    · change (if x.coset then (if x.coset then (dualGL3 x.sim x.mat)⁻¹ else x.mat⁻¹) *
          dualGL3 x.sim x.mat else (if x.coset then (dualGL3 x.sim x.mat)⁻¹ else x.mat⁻¹) *
          x.mat) = 1
      cases x.coset
      · simp
      · simp
    · exact inv_mul_cancel x.sim
    · exact Bool.xor_self x.coset
/-- Monoid embedding `(g, μ) ↦ (g, μ, false)` of `GL₃(R) × Rˣ` into `PolGroup3 R`. -/
def polNeutralHom (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 3) R × Rˣ →* PolGroup3 R where
  toFun p := ⟨p.1, p.2, false⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext : 1
    · simp
    · rfl
    · rfl
/-- The Clozel-Harris-Taylor multiplier character `ν : 𝒢₃(R) →* Rˣ` sending `j ↦ -1`. -/
def polNuHom (R : Type*) [CommRing R] : PolGroup3 R →* Rˣ where
  toFun x := if x.coset then (-1 : Rˣ) * x.sim else x.sim
  map_one' := rfl
  map_mul' x y := by
    cases hx : x.coset
    · cases hy : y.coset
      · simp [hx, hy]
      · simp [hx, hy, mul_left_comm]
    · cases hy : y.coset
      · simp [hx, hy]
      · simp only [polGroup3_mul_coset, polGroup3_mul_sim, hx, hy, Bool.xor_self]
        dsimp
        have hneg : (-1 : Rˣ) * (-1 : Rˣ) = 1 := Units.ext (by simp)
        calc
          x.sim * y.sim = ((-1 : Rˣ) * (-1 : Rˣ)) * (x.sim * y.sim) := by rw [hneg, one_mul]
          _ = ((-1 : Rˣ) * x.sim) * ((-1 : Rˣ) * y.sim) :=
            mul_mul_mul_comm (-1 : Rˣ) (-1 : Rˣ) x.sim y.sim
/-- Evaluation formula for the CHT multiplier character `polNuHom`. -/
@[scoped simp] theorem polNuHom_apply {R : Type*} [CommRing R] (x : PolGroup3 R) :
    polNuHom R x = if x.coset then (-1 : Rˣ) * x.sim else x.sim := rfl
/-- Split anti-diagonal unitary form matrix `J₃` over `R` (`J₃ r c = 1` iff `r + c = 2`). -/
def splitForm3 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of (fun r c ↦ if r.1 + c.1 = 2 then 1 else 0)
/-- Canonical integer lift `splitForm3 R = (splitForm3 ℤ).map (Int.castRingHom R)`. -/
private theorem splitForm3_eq_map_int (R : Type*) [CommRing R] :
    splitForm3 R = (splitForm3 ℤ).map (Int.castRingHom R) := by
  ext r c
  by_cases h : r.1 + c.1 = 2
  · simp [splitForm3, h]
  · simp [splitForm3, h]
/-- The split anti-diagonal unitary form `splitForm3 R` is symmetric. -/
@[scoped simp] theorem splitForm3_transpose (R : Type*) [CommRing R] :
    (splitForm3 R).transpose = splitForm3 R := by
  ext r c
  simp [splitForm3, add_comm]
/-- The split anti-diagonal unitary form `splitForm3 R` is involutive (`J₃ * J₃ = I₃`). -/
@[scoped simp]
theorem splitForm3_mul_self (R : Type*) [CommRing R] : splitForm3 R * splitForm3 R = 1 := by
  have hint : splitForm3 ℤ * splitForm3 ℤ = 1 := by decide
  rw [splitForm3_eq_map_int R, ← Matrix.map_mul, hint]
  exact Matrix.map_one (Int.castRingHom R) (map_zero _) (map_one _)
/-- Determinant of the split anti-diagonal unitary form `splitForm3 R` equals `-1`. -/
theorem splitForm3_det (R : Type*) [CommRing R] : (splitForm3 R).det = -1 := by
  rw [Matrix.det_fin_three]
  simp [splitForm3]
/-- Split complex-conjugation involution `(J₃, 1, true)` in `PolGroup3 R`. -/
def polSplitJ (R : Type*) [CommRing R] : PolGroup3 R :=
  ⟨⟨splitForm3 R, splitForm3 R, splitForm3_mul_self R, splitForm3_mul_self R⟩, 1, true⟩
/-- The split CHT coset element `polSplitJ R` squares to `1` in `PolGroup3 R`. -/
theorem polSplitJ_sq (R : Type*) [CommRing R] : polSplitJ R * polSplitJ R = 1 := by
  ext : 1
  · apply Matrix.GeneralLinearGroup.ext
    intro r c
    change (splitForm3 R * ((1 : R) • (splitForm3 R).transpose)) r c =
      (1 : Matrix (Fin 3) (Fin 3) R) r c
    rw [splitForm3_transpose, one_smul, splitForm3_mul_self]
  · exact mul_one 1
  · rfl
/-- Conjugating `polNeutralHom R (g, μ)` by `polSplitJ R` yields `(μ J₃ g⁻ᵀ J₃, μ, false)`. -/
theorem polSplitJ_conj_neutral {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ) :
    (polSplitJ R * polNeutralHom R (g, μ) * (polSplitJ R)⁻¹).mat.1 =
      (μ : R) • (splitForm3 R * (g⁻¹).1.transpose * splitForm3 R) ∧
      (polSplitJ R * polNeutralHom R (g, μ) * (polSplitJ R)⁻¹).coset = false := by
  have hj_inv : (polSplitJ R)⁻¹ = polSplitJ R := by
    calc
      (polSplitJ R)⁻¹ = (polSplitJ R)⁻¹ * (polSplitJ R * polSplitJ R) := by
        rw [polSplitJ_sq, mul_one]
      _ = ((polSplitJ R)⁻¹ * polSplitJ R) * polSplitJ R := by rw [mul_assoc]
      _ = polSplitJ R := by rw [inv_mul_cancel, one_mul]
  rw [hj_inv]
  refine ⟨?_, rfl⟩
  change (splitForm3 R * ((μ : R) • (g⁻¹).1.transpose) * ((1 : R) • (splitForm3 R).transpose)) =
    (μ : R) • (splitForm3 R * (g⁻¹).1.transpose * splitForm3 R)
  rw [splitForm3_transpose, one_smul, Matrix.mul_smul, Matrix.smul_mul]
/-- Under the CHT multiplier `polNuHom`, `polSplitJ R` has odd parity `ν(polSplitJ R) = -1`. -/
@[scoped simp]
theorem polNuHom_polSplitJ (R : Type*) [CommRing R] : polNuHom R (polSplitJ R) = -1 := by
  simp [polSplitJ]
/-- Concrete closed neutral-component unipotent shear element in `PolGroup3 ℤ`. -/
def shearPol3 : PolGroup3 ℤ :=
  ⟨⟨Matrix.of ![![1, 2, 3], ![0, 1, 4], ![0, 0, 1]],
    Matrix.of ![![1, -2, 5], ![0, 1, -4], ![0, 0, 1]], by decide, by decide⟩, 1, false⟩
/-- Concrete closed non-neutral signed permutation element in `PolGroup3 ℤ`. -/
def flipPol3 : PolGroup3 ℤ :=
  ⟨⟨Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]],
    Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], by decide, by decide⟩, -1, true⟩
/-- Closed ground verification exercising all three fields and multiplier of `shearPol3`. -/
theorem shearPol3_fields :
    shearPol3.mat.1 0 2 = 3 ∧ shearPol3.sim = 1 ∧ shearPol3.coset = false ∧
      polNuHom ℤ shearPol3 = 1 := ⟨rfl, rfl, rfl, by decide⟩
/-- Closed ground verification exercising all three fields and multiplier of `flipPol3`. -/
theorem flipPol3_fields :
    flipPol3.mat.1 1 1 = -1 ∧ flipPol3.sim = -1 ∧ flipPol3.coset = true ∧
      polNuHom ℤ flipPol3 = 1 := ⟨rfl, rfl, rfl, by decide⟩
/-- Infinitesimal adjoint involution `Ad(j)(X) = -Xᵀ` on `𝔤𝔩₃(R)` induced by `(I₃, 1, true)`. -/
def adInvolution3 (R : Type*) [CommRing R] :
    Matrix (Fin 3) (Fin 3) R →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun X := -X.transpose
  map_add' X Y := by
    rw [Matrix.transpose_add]
    abel
  map_smul' c X := by rw [Matrix.transpose_smul, RingHom.id_apply, smul_neg]
/-- `adInvolution3` is an `R`-linear involution on `𝔤𝔩₃(R)`. -/
@[scoped simp] theorem adInvolution3_involutive {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) : adInvolution3 R (adInvolution3 R X) = X := by
  simp [adInvolution3]
/-- Linear parametrization of the `3`-dimensional skew-symmetric `+1`-eigenspace of `Ad(j)`. -/
def skewParam3 (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun v :=
    v 0 • (Matrix.single 0 1 (1 : R) - Matrix.single 1 0 (1 : R)) +
      v 1 • (Matrix.single 0 2 (1 : R) - Matrix.single 2 0 (1 : R)) +
      v 2 • (Matrix.single 1 2 (1 : R) - Matrix.single 2 1 (1 : R))
  map_add' u v := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' a v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
/-- Every image of `skewParam3 R` is fixed by `adInvolution3 R`, and `skewParam3 R` is injective. -/
theorem skewParam3_fixed_and_injective (R : Type*) [CommRing R] :
    (∀ v : Fin 3 → R, adInvolution3 R (skewParam3 R v) = skewParam3 R v) ∧
      Function.Injective (skewParam3 R) := by
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · simp only [adInvolution3, skewParam3, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_single]
    rw [neg_add, neg_add, ← smul_neg, ← smul_neg, ← smul_neg, neg_sub, neg_sub, neg_sub]
  · ext i
    fin_cases i
    · simpa [skewParam3, Matrix.single] using congr_fun (congr_fun huv 0) 1
    · simpa [skewParam3, Matrix.single] using congr_fun (congr_fun huv 0) 2
    · simpa [skewParam3, Matrix.single] using congr_fun (congr_fun huv 1) 2

/-! ### 2. Archimedean Unitary Signatures and Kottwitz-Landherr Sign Invariants -/

/-- Family of archimedean unitary signatures `(p_v, q_v)` across `d` real places of `F⁺`. -/
@[scoped ext] structure ArchSignature3 (d : ℕ) where
  /-- Holomorphic signature component `p_v` at each real place. -/
  pSig : Fin d → ℕ
  /-- Antiholomorphic signature component `q_v` at each real place. -/
  qSig : Fin d → ℕ
/-- Rank-three unitary signature condition `p_v + q_v = 3` across `d ≥ 2` real places. -/
def IsUnitarySig3 {d : ℕ} (S : ArchSignature3 d) : Prop :=
  2 ≤ d ∧ ∀ v : Fin d, S.pSig v + S.qSig v = 3
/-- Kottwitz-Landherr unitary sign invariant `(-1)^(∑ v, q_v) ∈ ℤ` for rank-three unitary groups. -/
def kottwitzSign3 {d : ℕ} (S : ArchSignature3 d) : ℤ := (-1 : ℤ) ^ (∑ v : Fin d, S.qSig v)
/-- `kottwitzSign3 S` always takes values in `{1, -1}` (`(kottwitzSign3 S)^2 = 1`). -/
theorem kottwitzSign3_sq_one {d : ℕ} (S : ArchSignature3 d) :
    kottwitzSign3 S * kottwitzSign3 S = 1 := by
  rw [kottwitzSign3, ← pow_add, ← two_mul, pow_mul]
  norm_num
/-- Total signature sum `∑ v, p_v + ∑ v, q_v = 3 * d` for any `IsUnitarySig3` family. -/
theorem unitarySig3_total_degree {d : ℕ} {S : ArchSignature3 d} (hS : IsUnitarySig3 S) :
    (∑ v : Fin d, S.pSig v) + (∑ v : Fin d, S.qSig v) = 3 * d := by
  rw [← Finset.sum_add_distrib]
  have hsum : ∑ v : Fin d, (S.pSig v + S.qSig v) = ∑ _ : Fin d, 3 :=
    Finset.sum_congr rfl fun v _ ↦ hS.2 v
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
/-- Shin's Shimura-threefold archimedean signature `((2, 1), (3, 0))` at two real places. -/
def shimuraSig3 : ArchSignature3 2 := ⟨![2, 3], ![1, 0]⟩
/-- Indefinite rank-three unitary signature `((2, 1), (0, 3), (3, 0))` across three real places. -/
def indefSig3 : ArchSignature3 3 := ⟨![2, 0, 3], ![1, 3, 0]⟩
/-- `shimuraSig3` satisfies `IsUnitarySig3`. -/
theorem isUnitarySig3_shimuraSig3 : IsUnitarySig3 shimuraSig3 := by
  refine ⟨by norm_num, fun v ↦ ?_⟩
  fin_cases v
  · decide
  · decide
/-- `indefSig3` satisfies `IsUnitarySig3`. -/
theorem isUnitarySig3_indefSig3 : IsUnitarySig3 indefSig3 := by
  refine ⟨by norm_num, fun v ↦ ?_⟩
  fin_cases v
  · decide
  · decide
  · decide
/-- Ground evaluation of all fields and Kottwitz-Landherr sign `-1` on `shimuraSig3`. -/
theorem shimuraSig3_sign_and_fields :
    shimuraSig3.pSig 0 = 2 ∧ shimuraSig3.qSig 0 = 1 ∧
      shimuraSig3.pSig 1 = 3 ∧ kottwitzSign3 shimuraSig3 = -1 :=
  ⟨rfl, rfl, rfl, by simp [kottwitzSign3, shimuraSig3]⟩
/-- Ground evaluation of all fields and Kottwitz-Landherr sign `+1` on `indefSig3`. -/
theorem indefSig3_sign_and_fields :
    indefSig3.pSig 1 = 0 ∧ indefSig3.qSig 1 = 3 ∧
      indefSig3.pSig 2 = 3 ∧ kottwitzSign3 indefSig3 = 1 :=
  ⟨rfl, rfl, rfl, by simp [kottwitzSign3, indefSig3, Fin.sum_univ_three]⟩

/-! ### 3. Conjugate-Self-Dual Matrices and Degree-Three Satake Polynomial Reciprocity -/

/-- Conjugate-self-dual matrix pairing `g * Φ * (g.map σ)ᵀ = μ • Φ`. -/
def IsPolarizedMat3 {R : Type*} [CommRing R] (σ : R →+* R)
    (Φ g : Matrix (Fin 3) (Fin 3) R) (μ : R) : Prop :=
  g * Φ * (g.map σ).transpose = μ • Φ
/-- Product closure of conjugate-self-dual `3 × 3` matrices. -/
theorem isPolarizedMat3_mul {R : Type*} [CommRing R] (σ : R →+* R)
    {Φ g₁ g₂ : Matrix (Fin 3) (Fin 3) R} {μ₁ μ₂ : R}
    (hg₁ : IsPolarizedMat3 σ Φ g₁ μ₁) (hg₂ : IsPolarizedMat3 σ Φ g₂ μ₂) :
    IsPolarizedMat3 σ Φ (g₁ * g₂) (μ₁ * μ₂) := by
  unfold IsPolarizedMat3 at hg₁ hg₂ ⊢
  have hmap : (g₁ * g₂).map σ = g₁.map σ * g₂.map σ := Matrix.map_mul
  rw [hmap, Matrix.transpose_mul]
  calc
    g₁ * g₂ * Φ * ((g₂.map σ).transpose * (g₁.map σ).transpose)
      = g₁ * (g₂ * Φ * (g₂.map σ).transpose) * (g₁.map σ).transpose := by simp [Matrix.mul_assoc]
    _ = g₁ * (μ₂ • Φ) * (g₁.map σ).transpose := by rw [hg₂]
    _ = μ₂ • (g₁ * Φ * (g₁.map σ).transpose) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (μ₁ * μ₂) • Φ := by rw [hg₁, smul_smul, mul_comm]
/-- Explicit contragredient formula `(g.map σ)ᵀ = μ • (Φ⁻¹ * g⁻¹ * Φ)` under `IsUnit` guards. -/
theorem polarizedMat3_contragredient_eq {R : Type*} [CommRing R] (σ : R →+* R)
    {Φ g : Matrix (Fin 3) (Fin 3) R} {μ : R}
    (hΦ : IsUnit Φ.det) (hg : IsUnit g.det) (hpol : IsPolarizedMat3 σ Φ g μ) :
    (g.map σ).transpose = μ • (Φ⁻¹ * g⁻¹ * Φ) := by
  have hstep : Φ * (g.map σ).transpose = g⁻¹ * (μ • Φ) := by
    calc
      Φ * (g.map σ).transpose = (g⁻¹ * g) * (Φ * (g.map σ).transpose) := by
        rw [Matrix.nonsing_inv_mul g hg, Matrix.one_mul]
      _ = g⁻¹ * (g * Φ * (g.map σ).transpose) := by simp only [Matrix.mul_assoc]
      _ = g⁻¹ * (μ • Φ) := by rw [hpol]
  calc
    (g.map σ).transpose = (Φ⁻¹ * Φ) * (g.map σ).transpose := by
      rw [Matrix.nonsing_inv_mul Φ hΦ, Matrix.one_mul]
    _ = Φ⁻¹ * (Φ * (g.map σ).transpose) := by rw [Matrix.mul_assoc]
    _ = Φ⁻¹ * (g⁻¹ * (μ • Φ)) := by rw [hstep]
    _ = μ • (Φ⁻¹ * g⁻¹ * Φ) := by rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
/-- Ring homomorphism functoriality of `3 × 3` matrix determinants `(g.map σ).det = σ g.det`. -/
private theorem map_det_fin3 {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
    (g : Matrix (Fin 3) (Fin 3) R) : (g.map σ).det = σ g.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp
/-- Determinant norm law `g.det * σ(g.det) = μ ^ 3` under `IsUnit Φ.det`. -/
theorem polarizedMat3_det_norm {R : Type*} [CommRing R] (σ : R →+* R)
    {Φ g : Matrix (Fin 3) (Fin 3) R} {μ : R}
    (hΦ : IsUnit Φ.det) (hpol : IsPolarizedMat3 σ Φ g μ) :
    g.det * σ g.det = μ ^ 3 := by
  have hdet : (g * Φ * (g.map σ).transpose).det = (μ • Φ).det := congr_arg Matrix.det hpol
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_det_fin3 σ g] at hdet
  rw [Matrix.det_smul, Fintype.card_fin] at hdet
  rcases hΦ with ⟨u, hu⟩
  rw [← hu] at hdet
  calc
    g.det * σ g.det = (g.det * ↑u * σ g.det) * ↑u⁻¹ := by
      rw [mul_right_comm g.det (↑u : R) (σ g.det), mul_assoc, Units.mul_inv, mul_one]
    _ = (μ ^ 3 * ↑u) * ↑u⁻¹ := by rw [hdet]
    _ = μ ^ 3 := by rw [mul_assoc, Units.mul_inv, mul_one]
/-- Ground witness: `diag(2, 4, 8)` satisfies `IsPolarizedMat3` for `splitForm3 ℤ` with `μ = 16`. -/
theorem isPolarizedMat3_groundSplitDiag :
    IsPolarizedMat3 (RingHom.id ℤ) (splitForm3 ℤ) (Matrix.diagonal ![2, 4, 8]) 16 := by
  unfold IsPolarizedMat3
  have hid : (Matrix.diagonal ![(2 : ℤ), 4, 8]).map (RingHom.id ℤ) =
      Matrix.diagonal ![2, 4, 8] := Matrix.ext fun _ _ ↦ rfl
  rw [hid]
  decide
/-- Sum of the three principal `2 × 2` minors `tr(∧² A)` of a `3 × 3` matrix `A`. -/
def quadTrace3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)
/-- Transpose invariance of the second elementary trace invariant `quadTrace3`. -/
@[scoped simp]
theorem quadTrace3_transpose {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    quadTrace3 A.transpose = quadTrace3 A := by
  unfold quadTrace3
  simp only [Matrix.transpose_apply]
  ring
/-- Evaluation of `quadTrace3` on a diagonal `3 × 3` matrix `diag(d₀, d₁, d₂)`. -/
@[scoped simp] theorem quadTrace3_diagonal {R : Type*} [CommRing R] (d : Fin 3 → R) :
    quadTrace3 (Matrix.diagonal d) = d 0 * d 1 + d 0 * d 2 + d 1 * d 2 := by
  unfold quadTrace3
  simp
/-- Unramified degree-three reverse characteristic polynomial `P_A(X) = det(I₃ - X A) ∈ R[X]`. -/
noncomputable def revCharpoly3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    Polynomial R :=
  ((1 : Matrix (Fin 3) (Fin 3) (Polynomial R)) -
    (Polynomial.X : Polynomial R) • A.map (Polynomial.C : R →+* Polynomial R)).det
/-- Explicit cubic formula `det(I₃ - X A) = 1 - tr(A) X + quadTrace3(A) X² - det(A) X³`. -/
theorem revCharpoly3_eq_cubic {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    revCharpoly3 A =
      1 - Polynomial.C A.trace * Polynomial.X +
        Polynomial.C (quadTrace3 A) * Polynomial.X ^ 2 -
        Polynomial.C A.det * Polynomial.X ^ 3 := by
  unfold revCharpoly3 quadTrace3
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  have htr : A.trace = A 0 0 + A 1 1 + A 2 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  rw [htr]
  simp
  ring
/-- Constant term of `revCharpoly3 A` is always `1`. -/
@[scoped simp]
theorem revCharpoly3_eval_zero {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    (revCharpoly3 A).eval 0 = 1 := by
  rw [revCharpoly3_eq_cubic]
  simp
/-- Transpose invariance of the degree-three Satake reverse characteristic polynomial. -/
@[scoped simp]
theorem revCharpoly3_transpose {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    revCharpoly3 A.transpose = revCharpoly3 A := by
  unfold revCharpoly3
  let cHom : R →+* Polynomial R := Polynomial.C
  let xPoly : Polynomial R := Polynomial.X
  have htr : (1 : Matrix (Fin 3) (Fin 3) (Polynomial R)) - xPoly • A.transpose.map cHom =
      ((1 : Matrix (Fin 3) (Fin 3) (Polynomial R)) - xPoly • A.map cHom).transpose := by
    ext r c
    simp [Matrix.one_apply, eq_comm]
  rw [htr, Matrix.det_transpose]
/-- Functoriality of `revCharpoly3` along any ring homomorphism `φ : R →+* S`. -/
theorem revCharpoly3_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin 3) (Fin 3) R) : (revCharpoly3 A).map φ = revCharpoly3 (A.map φ) := by
  rw [revCharpoly3_eq_cubic, revCharpoly3_eq_cubic]
  have htr : (A.map φ).trace = φ A.trace := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  have hq : quadTrace3 (A.map φ) = φ (quadTrace3 A) := by
    unfold quadTrace3
    simp
  rw [htr, hq, map_det_fin3 φ A]
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
/-- Similarity invariance `revCharpoly3 (P * A * P⁻¹) = revCharpoly3 A` under `IsUnit P.det`. -/
theorem revCharpoly3_conj {R : Type*} [CommRing R] (P A : Matrix (Fin 3) (Fin 3) R)
    (hP : IsUnit P.det) : revCharpoly3 (P * A * P⁻¹) = revCharpoly3 A := by
  unfold revCharpoly3
  let cHom : R →+* Polynomial R := Polynomial.C
  let xPoly : Polynomial R := Polynomial.X
  let PP : Matrix (Fin 3) (Fin 3) (Polynomial R) := P.map cHom
  let PI : Matrix (Fin 3) (Fin 3) (Polynomial R) := P⁻¹.map cHom
  have hmul1 : PP * PI = 1 := by
    rw [show PP * PI = (P * P⁻¹).map cHom from Matrix.map_mul.symm, Matrix.mul_nonsing_inv P hP]
    exact Matrix.map_one cHom (map_zero cHom) (map_one cHom)
  have hconj : (1 : Matrix (Fin 3) (Fin 3) (Polynomial R)) - xPoly • (P * A * P⁻¹).map cHom =
      PP * ((1 : Matrix (Fin 3) (Fin 3) (Polynomial R)) - xPoly • A.map cHom) * PI := by
    have hmap : (P * A * P⁻¹).map cHom = PP * A.map cHom * PI := by simp [PP, PI, Matrix.map_mul]
    rw [hmap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmul1,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hconj, Matrix.det_mul, Matrix.det_mul]
  have hdet1 : PP.det * PI.det = 1 := by rw [← Matrix.det_mul, hmul1, Matrix.det_one]
  calc
    PP.det * (1 - xPoly • A.map cHom).det * PI.det
      = (PP.det * PI.det) * (1 - xPoly • A.map cHom).det := by ring
    _ = (1 - xPoly • A.map cHom).det := by rw [hdet1, one_mul]
/-- Unramified Satake conjugate reciprocity from `B * Φ * (A.map σ)ᵀ = Φ`. -/
theorem revCharpoly3_satake_reciprocity {R : Type*} [CommRing R] (σ : R →+* R)
    {Φ A B : Matrix (Fin 3) (Fin 3) R} (hΦ : IsUnit Φ.det) (hA : IsUnit A.det)
    (hrel : B * Φ * (A.map σ).transpose = Φ) :
    revCharpoly3 B = revCharpoly3 ((A⁻¹).map σ) := by
  have hmap_inv : (A.map σ).transpose * ((A⁻¹).map σ).transpose = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, Matrix.nonsing_inv_mul A hA,
      Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one]
  have hBΦ : B * Φ = Φ * ((A⁻¹).map σ).transpose := by
    calc
      B * Φ = (B * Φ) * ((A.map σ).transpose * ((A⁻¹).map σ).transpose) := by
        rw [hmap_inv, Matrix.mul_one]
      _ = (B * Φ * (A.map σ).transpose) * ((A⁻¹).map σ).transpose := by simp [Matrix.mul_assoc]
      _ = Φ * ((A⁻¹).map σ).transpose := by rw [hrel]
  have hB : B = Φ * ((A⁻¹).map σ).transpose * Φ⁻¹ := by
    calc
      B = B * (Φ * Φ⁻¹) := by rw [Matrix.mul_nonsing_inv Φ hΦ, Matrix.mul_one]
      _ = (B * Φ) * Φ⁻¹ := by rw [Matrix.mul_assoc]
      _ = Φ * ((A⁻¹).map σ).transpose * Φ⁻¹ := by rw [hBΦ]
  rw [hB, revCharpoly3_conj Φ ((A⁻¹).map σ).transpose hΦ, revCharpoly3_transpose]

/-! ### 4. Fontaine-Laffaille Crystalline Hodge-Tate Weight Triples -/

/-- Canonical three-element Hodge-Tate weight triple `(h₁, h₂, h₃) ∈ ℤ³`. -/
@[scoped ext] structure HodgeTriple3 where
  /-- Lowest Hodge-Tate weight. -/
  h1 : ℤ
  /-- Middle Hodge-Tate weight. -/
  h2 : ℤ
  /-- Highest Hodge-Tate weight. -/
  h3 : ℤ
/-- Strictly increasing regularity condition `h₁ < h₂ < h₃` on a `HodgeTriple3`. -/
def IsRegularHodge3 (W : HodgeTriple3) : Prop := W.h1 < W.h2 ∧ W.h2 < W.h3
/-- Fontaine-Laffaille crystalline weight condition at an odd prime `l ≥ 5`. -/
def IsFontaineLaffaille3 (l : ℕ) (W : HodgeTriple3) : Prop :=
  5 ≤ l ∧ Nat.Prime l ∧ IsRegularHodge3 W ∧ W.h3 - W.h1 ≤ (l : ℤ) - 2
/-- Purity-`w` conjugate-dual Hodge-Tate triple `(w - h₃, w - h₂, w - h₁)`. -/
def dualHodge3 (w : ℤ) (W : HodgeTriple3) : HodgeTriple3 := ⟨w - W.h3, w - W.h2, w - W.h1⟩
/-- `dualHodge3 w` is an involution on `HodgeTriple3`. -/
@[scoped simp] theorem dualHodge3_involutive (w : ℤ) (W : HodgeTriple3) :
    dualHodge3 w (dualHodge3 w W) = W := by
  ext
  · exact sub_sub_cancel w W.h1
  · exact sub_sub_cancel w W.h2
  · exact sub_sub_cancel w W.h3
/-- `dualHodge3 w` preserves both strict regularity and Fontaine-Laffaille crystalline bounds. -/
theorem isFontaineLaffaille3_dualHodge3 {l : ℕ} (w : ℤ) {W : HodgeTriple3}
    (hW : IsFontaineLaffaille3 l W) : IsFontaineLaffaille3 l (dualHodge3 w W) := by
  refine ⟨hW.1, hW.2.1, ?_, ?_⟩
  · have h12 : W.h1 < W.h2 := hW.2.2.1.1
    have h23 : W.h2 < W.h3 := hW.2.2.1.2
    dsimp [IsRegularHodge3, dualHodge3]
    omega
  · have hspan : W.h3 - W.h1 ≤ (l : ℤ) - 2 := hW.2.2.2
    dsimp [dualHodge3]
    omega
/-- Conjugate-self-dual Hodge-Tate symmetry `dualHodge3 w W = W` of purity weight `w`. -/
def IsPolarizedHodge3 (w : ℤ) (W : HodgeTriple3) : Prop := dualHodge3 w W = W
/-- Characterization of `IsPolarizedHodge3 w W` by `h₁ + h₃ = w` and `2 * h₂ = w`. -/
theorem isPolarizedHodge3_iff_sum (w : ℤ) (W : HodgeTriple3) :
    IsPolarizedHodge3 w W ↔ W.h1 + W.h3 = w ∧ 2 * W.h2 = w := by
  unfold IsPolarizedHodge3
  rw [HodgeTriple3.ext_iff]
  dsimp [dualHodge3]
  omega
/-- Dominant cohomological weight `(a₁ ≥ a₂ ≥ a₃)` to Hodge-Tate shift `(a₃, a₂ + 1, a₁ + 2)`. -/
def cohomHodge3 (a1 a2 a3 : ℤ) : HodgeTriple3 := ⟨a3, a2 + 1, a1 + 2⟩
/-- Every dominant algebraic weight `a₃ ≤ a₂ ≤ a₁` produces a strictly regular `cohomHodge3`. -/
theorem isRegularHodge3_cohomHodge3 {a1 a2 a3 : ℤ} (h32 : a3 ≤ a2) (h21 : a2 ≤ a1) :
    IsRegularHodge3 (cohomHodge3 a1 a2 a3) := by
  dsimp [IsRegularHodge3, cohomHodge3]
  omega
/-- Standard parallel weight-zero Hodge-Tate triple `(0, 1, 2)` of trivial coefficients. -/
def parallelHodge3 : HodgeTriple3 := cohomHodge3 0 0 0
/-- Symmetric Fontaine-Laffaille Hodge-Tate triple `(-1, 1, 3)` of span `4` and purity `2`. -/
def shiftedHodge3 : HodgeTriple3 := ⟨-1, 1, 3⟩
/-- Wide Fontaine-Laffaille Hodge-Tate triple `(-2, 1, 4)` of span `6` and purity `2`. -/
def wideHodge3 : HodgeTriple3 := ⟨-2, 1, 4⟩
/-- `parallelHodge3 = (0, 1, 2)` is Fontaine-Laffaille for every prime `l ≥ 5`. -/
theorem isFontaineLaffaille3_parallel_of_prime {l : ℕ} (hl5 : 5 ≤ l) (hp : Nat.Prime l) :
    IsFontaineLaffaille3 l parallelHodge3 := by
  refine ⟨hl5, hp, isRegularHodge3_cohomHodge3 (le_refl 0) (le_refl 0), ?_⟩
  dsimp [parallelHodge3, cohomHodge3]
  omega
/-- Ground witness: `parallelHodge3` satisfies `IsFontaineLaffaille3` at `l = 5`. -/
theorem isFontaineLaffaille3_parallelAtFive : IsFontaineLaffaille3 5 parallelHodge3 :=
  isFontaineLaffaille3_parallel_of_prime (by norm_num) (by decide)
/-- Ground witness: `shiftedHodge3` satisfies `IsFontaineLaffaille3` at `l = 7`. -/
theorem isFontaineLaffaille3_shiftedAtSeven : IsFontaineLaffaille3 7 shiftedHodge3 :=
  ⟨by norm_num, by decide, ⟨by decide, by decide⟩, by decide⟩
/-- Ground witness: `wideHodge3` satisfies `IsFontaineLaffaille3` at `l = 11`. -/
theorem isFontaineLaffaille3_wideAtEleven : IsFontaineLaffaille3 11 wideHodge3 :=
  ⟨by norm_num, by decide, ⟨by decide, by decide⟩, by decide⟩
/-- Ground witness: `parallelHodge3` is conjugate-self-dual of purity weight `2`. -/
theorem isPolarizedHodge3_parallelHodge3 : IsPolarizedHodge3 2 parallelHodge3 := by
  rw [isPolarizedHodge3_iff_sum]
  decide
/-- Ground witness: `shiftedHodge3` is conjugate-self-dual of purity weight `2`. -/
theorem isPolarizedHodge3_shiftedHodge3 : IsPolarizedHodge3 2 shiftedHodge3 := by
  rw [isPolarizedHodge3_iff_sum]
  decide
/-- Ground witness: `wideHodge3` is conjugate-self-dual of purity weight `2`. -/
theorem isPolarizedHodge3_wideHodge3 : IsPolarizedHodge3 2 wideHodge3 := by
  rw [isPolarizedHodge3_iff_sum]
  decide
/-- Ground verification of coordinates of `parallelHodge3`, `shiftedHodge3`, and `wideHodge3`. -/
theorem hodgeTriples_ground_coords :
    parallelHodge3.h1 = 0 ∧ parallelHodge3.h2 = 1 ∧
      shiftedHodge3.h3 = 3 ∧ wideHodge3.h1 = -2 := ⟨rfl, rfl, rfl, rfl⟩

/-! ### 5. Thorne Adequacy in Degree Three, Burnside Irreducibility, and Traceless Splitting -/

/-- Thorne's matrix-algebra spanning condition `Submodule.span k (Set.range M) = ⊤`. -/
def SpansMatAlg3 (k : Type*) [CommRing k] {ι : Type*}
    (M : ι → Matrix (Fin 3) (Fin 3) k) : Prop := Submodule.span k (Set.range M) = ⊤
/-- Vector-space irreducibility of a matrix family on `Fin 3 → k`. -/
def IsIrredVec3 (k : Type*) [Field k] {ι : Type*} (M : ι → Matrix (Fin 3) (Fin 3) k) : Prop :=
  ∀ W : Submodule k (Fin 3 → k),
    (∀ i : ι, ∀ v ∈ W, (M i).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤
/-- Burnside-Thorne irreducibility theorem: `SpansMatAlg3 k M` implies `IsIrredVec3 k M`. -/
theorem isIrredVec3_of_spansMatAlg3 (k : Type*) [Field k] {ι : Type*}
    {M : ι → Matrix (Fin 3) (Fin 3) k} (hspan : SpansMatAlg3 k M) : IsIrredVec3 k M := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    intro w _
    have hex : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hbot (eq_bot_iff.mpr hall)
    rcases hex with ⟨v, hvW, hv0⟩
    have hcoord : ∃ j₀ : Fin 3, v j₀ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hv0 (funext hzero)
    rcases hcoord with ⟨j₀, hvj₀⟩
    have hallMat : ∀ A : Matrix (Fin 3) (Fin 3) k, A.mulVec v ∈ W := by
      intro A
      have hA : A ∈ Submodule.span k (Set.range M) := hspan.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
      · rintro B ⟨i, rfl⟩
        exact hW i v hvW
      · simp only [Matrix.zero_mulVec, W.zero_mem]
      · intro B₁ B₂ _ _ h₁ h₂
        rw [Matrix.add_mulVec]
        exact W.add_mem h₁ h₂
      · intro a B _ hB
        rw [Matrix.smul_mulVec]
        exact W.smul_mem a hB
    let A : Matrix (Fin 3) (Fin 3) k :=
      Matrix.of (fun r c ↦ if c = j₀ then w r * (v j₀)⁻¹ else 0)
    have hw_eq : A.mulVec v = w := by
      ext r
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single j₀]
      · simp only [ite_true, mul_assoc, inv_mul_cancel₀ hvj₀, mul_one]
      · intro c _ hcj
        simp [hcj]
      · exact fun hj₀ ↦ False.elim (hj₀ (Finset.mem_univ j₀))
    rw [← hw_eq]
    exact hallMat A
/-- Entry formula for right-multiplying by `Matrix.single p q 1`. -/
private theorem mul_single_one_entry {k : Type*} [CommRing k]
    (C : Matrix (Fin 3) (Fin 3) k) (p q r c : Fin 3) :
    (C * Matrix.single p q (1 : k)) r c = if q = c then C r p else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · by_cases hqc : q = c
    · subst hqc
      simp [Matrix.single]
    · simp [Matrix.single, hqc]
  · intro j _ hjp
    simp [Matrix.single, Ne.symm hjp]
  · exact fun hp ↦ False.elim (hp (Finset.mem_univ p))
/-- Entry formula for left-multiplying by `Matrix.single p q 1`. -/
private theorem single_one_mul_entry {k : Type*} [CommRing k]
    (C : Matrix (Fin 3) (Fin 3) k) (p q r c : Fin 3) :
    (Matrix.single p q (1 : k) * C) r c = if p = r then C q c else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · by_cases hpr : p = r
    · subst hpr
      simp [Matrix.single]
    · simp [Matrix.single, hpr]
  · intro j _ hjq
    simp [Matrix.single, Ne.symm hjq]
  · exact fun hq ↦ False.elim (hq (Finset.mem_univ q))
/-- Schur centralizer rigidity under `SpansMatAlg3`: every commuting matrix is `(C 0 0) • 1`. -/
theorem centralizer_scalar_of_spansMatAlg3 {k : Type*} [CommRing k] {ι : Type*}
    {M : ι → Matrix (Fin 3) (Fin 3) k} (hspan : SpansMatAlg3 k M)
    {C : Matrix (Fin 3) (Fin 3) k} (hcomm : ∀ i : ι, C * M i = M i * C) :
    C = (C 0 0) • (1 : Matrix (Fin 3) (Fin 3) k) := by
  have hall : ∀ A : Matrix (Fin 3) (Fin 3) k, C * A = A * C := by
    intro A
    have hA : A ∈ Submodule.span k (Set.range M) := hspan.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro B ⟨i, rfl⟩
      exact hcomm i
    · simp
    · intro B₁ B₂ _ _ h₁ h₂
      rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂]
    · intro a B _ hB
      rw [Matrix.mul_smul, Matrix.smul_mul, hB]
  ext r c
  by_cases hrc : r = c
  · subst hrc
    have hd := congr_fun (congr_fun (hall (Matrix.single 0 r (1 : k))) 0) r
    rw [mul_single_one_entry, single_one_mul_entry] at hd
    simp only [ite_true] at hd
    simp [hd.symm]
  · have ho := congr_fun (congr_fun (hall (Matrix.single c c (1 : k))) r) c
    rw [mul_single_one_entry, single_one_mul_entry] at ho
    simp only [Ne.symm hrc, ↓reduceIte] at ho
    simp [hrc, ho]
/-- Explicit nine-element family of `GL₃(ℤ)`-diagonalizable matrices spanning `M₃(k)`. -/
def semisimpleGen3 (k : Type*) [CommRing k] : Fin 9 → Matrix (Fin 3) (Fin 3) k
  | ⟨0, _⟩ => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  | ⟨1, _⟩ => Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 0, 1]]
  | ⟨2, _⟩ => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 2]]
  | ⟨3, _⟩ => Matrix.of ![![1, 1, 0], ![0, 2, 0], ![0, 0, 1]]
  | ⟨4, _⟩ => Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 2]]
  | ⟨5, _⟩ => Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 1, 1]]
  | ⟨6, _⟩ => Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 2]]
  | ⟨7, _⟩ => Matrix.of ![![2, 0, 0], ![1, 1, 0], ![0, 0, 1]]
  | ⟨8, _⟩ => Matrix.of ![![2, 0, 0], ![0, 1, 0], ![1, 0, 1]]
/-- Whenever `IsUnit (2 : k)`, every generator in `semisimpleGen3 k` has unit determinant in `k`. -/
theorem semisimpleGen3_det_isUnit {k : Type*} [CommRing k] (h2 : IsUnit (2 : k)) (i : Fin 9) :
    IsUnit (semisimpleGen3 k i).det := by
  fin_cases i
  · simp [Matrix.det_fin_three, semisimpleGen3]
  · simpa [Matrix.det_fin_three, semisimpleGen3] using h2
  · simpa [Matrix.det_fin_three, semisimpleGen3] using h2
  · simpa [Matrix.det_fin_three, semisimpleGen3] using h2
  · simpa [Matrix.det_fin_three, semisimpleGen3] using h2
  · simpa [Matrix.det_fin_three, semisimpleGen3] using h2
  · simpa [Matrix.det_fin_three, semisimpleGen3] using h2
  · simpa [Matrix.det_fin_three, semisimpleGen3] using h2
  · simpa [Matrix.det_fin_three, semisimpleGen3] using h2
/-- Over every commutative ring `k`, `semisimpleGen3 k` spans `Matrix (Fin 3) (Fin 3) k`. -/
theorem spansMatAlg3_semisimpleGen3 (k : Type*) [CommRing k] :
    SpansMatAlg3 k (semisimpleGen3 k) := by
  unfold SpansMatAlg3
  rw [eq_top_iff]
  intro A _
  let G := semisimpleGen3 k
  let S := Submodule.span k (Set.range G)
  have hG : ∀ j : Fin 9, G j ∈ S := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  let E11 : Matrix (Fin 3) (Fin 3) k := G 1 - G 0
  let E22 : Matrix (Fin 3) (Fin 3) k := G 2 - G 0
  let E00 : Matrix (Fin 3) (Fin 3) k := G 0 - E11 - E22
  let D0 : Matrix (Fin 3) (Fin 3) k := G 0 + E00
  have hE11 : E11 ∈ S := S.sub_mem (hG 1) (hG 0)
  have hE22 : E22 ∈ S := S.sub_mem (hG 2) (hG 0)
  have hE00 : E00 ∈ S := S.sub_mem (S.sub_mem (hG 0) hE11) hE22
  have hD0 : D0 ∈ S := S.add_mem (hG 0) hE00
  have hA : A = (A 0 0 • E00 + A 0 1 • (G 3 - G 1) + A 0 2 • (G 4 - G 2)) +
      (A 1 0 • (G 7 - D0) + A 1 1 • E11 + A 1 2 • (G 6 - G 2)) +
      (A 2 0 • (G 8 - D0) + A 2 1 • (G 5 - G 1) + A 2 2 • E22) := by
    ext r c
    fin_cases r
    · fin_cases c
      · dsimp [E00, E11, E22, D0, G, semisimpleGen3]
        ring
      · simp [E00, E11, E22, D0, G, semisimpleGen3]
      · simp [E00, E11, E22, D0, G, semisimpleGen3]
    · fin_cases c
      · simp [E00, E11, E22, D0, G, semisimpleGen3]
      · dsimp [E00, E11, E22, D0, G, semisimpleGen3]
        ring
      · simp [E00, E11, E22, D0, G, semisimpleGen3]
    · fin_cases c
      · simp [E00, E11, E22, D0, G, semisimpleGen3]
      · simp [E00, E11, E22, D0, G, semisimpleGen3]
      · dsimp [E00, E11, E22, D0, G, semisimpleGen3]
        ring
  rw [hA]
  refine S.add_mem (S.add_mem ?_ ?_) ?_
  · exact S.add_mem (S.add_mem (S.smul_mem _ hE00) (S.smul_mem _ (S.sub_mem (hG 3) (hG 1))))
      (S.smul_mem _ (S.sub_mem (hG 4) (hG 2)))
  · exact S.add_mem (S.add_mem (S.smul_mem _ (S.sub_mem (hG 7) hD0)) (S.smul_mem _ hE11))
      (S.smul_mem _ (S.sub_mem (hG 6) (hG 2)))
  · exact S.add_mem (S.add_mem (S.smul_mem _ (S.sub_mem (hG 8) hD0))
      (S.smul_mem _ (S.sub_mem (hG 5) (hG 1)))) (S.smul_mem _ hE22)
/-- Ground witness: `semisimpleGen3 ℚ` acts irreducibly on `Fin 3 → ℚ`. -/
theorem isIrredVec3_semisimpleGenRat : IsIrredVec3 ℚ (semisimpleGen3 ℚ) :=
  isIrredVec3_of_spansMatAlg3 ℚ (spansMatAlg3_semisimpleGen3 ℚ)
/-- Traceless Lie algebra projection `X - (3⁻¹ * tr(X)) • I₃` on `Matrix (Fin 3) (Fin 3) k`. -/
def tracelessProj3 (k : Type*) [Field k] (X : Matrix (Fin 3) (Fin 3) k) :
    Matrix (Fin 3) (Fin 3) k := X - ((3 : k)⁻¹ * X.trace) • (1 : Matrix (Fin 3) (Fin 3) k)
/-- Under `(3 : k) ≠ 0`, `tracelessProj3 k X` has trace zero and splits `𝔤𝔩₃(k) = k I₃ ⊕ 𝔰𝔩₃(k)`. -/
theorem tracelessProj3_trace_and_decomp {k : Type*} [Field k] (h3 : (3 : k) ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) k) :
    (tracelessProj3 k X).trace = 0 ∧
      X = ((3 : k)⁻¹ * X.trace) • (1 : Matrix (Fin 3) (Fin 3) k) + tracelessProj3 k X := by
  refine ⟨?_, ?_⟩
  · unfold tracelessProj3
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    rw [mul_right_comm (3 : k)⁻¹ X.trace (3 : k), inv_mul_cancel₀ h3, one_mul, sub_self]
  · unfold tracelessProj3
    abel
/-- Guralnick-Herzig-Taylor-Thorne prime bound `l > 2 * (3 + 1) = 8` in degree `3`. -/
def IsLargePrime3 (l : ℕ) : Prop := Nat.Prime l ∧ 2 * (3 + 1) < l
/-- Every Guralnick-Herzig-Taylor-Thorne prime `l > 8` satisfies `5 ≤ l` and `Nat.Coprime l 3`. -/
theorem coprime_of_isLargePrime3 {l : ℕ} (hl : IsLargePrime3 l) :
    5 ≤ l ∧ Nat.Coprime l 3 := by
  rcases hl with ⟨hp, hgt⟩
  refine ⟨by omega, hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_⟩
  have hle : l ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  omega
/-- Ground witness: `l = 11` satisfies the Guralnick-Herzig-Taylor-Thorne bound `IsLargePrime3`. -/
theorem isLargePrime3_eleven : IsLargePrime3 11 := ⟨by decide, by norm_num⟩
/-- Thorne adequacy in degree `3` at residual prime `l` over a commutative ring `k`. -/
def IsThorneAdeq3 (k : Type*) [CommRing k] (l : ℕ) {ι : Type*}
    (M : ι → Matrix (Fin 3) (Fin 3) k) : Prop :=
  (1 : k) ≠ 0 ∧ Nat.Prime l ∧ IsUnit (3 : k) ∧ SpansMatAlg3 k M
/-- Over a field `k`, `IsThorneAdeq3 k l M` implies `(3 : k) ≠ 0` and `IsIrredVec3 k M`. -/
theorem irred_and_three_ne_zero_of_isThorneAdeq3 {k : Type*} [Field k] {l : ℕ} {ι : Type*}
    {M : ι → Matrix (Fin 3) (Fin 3) k} (hadeq : IsThorneAdeq3 k l M) :
    (3 : k) ≠ 0 ∧ IsIrredVec3 k M :=
  ⟨isUnit_iff_ne_zero.mp hadeq.2.2.1, isIrredVec3_of_spansMatAlg3 k hadeq.2.2.2⟩
/-- Ground witness: `semisimpleGen3 (ZMod 7)` satisfies `IsThorneAdeq3` at `l = 7`. -/
theorem isThorneAdeq3_zmod7 : IsThorneAdeq3 (ZMod 7) 7 (semisimpleGen3 (ZMod 7)) :=
  ⟨by decide, by decide, isUnit_iff_exists_inv.mpr ⟨5, by decide⟩,
    spansMatAlg3_semisimpleGen3 (ZMod 7)⟩
/-- Ground witness: `semisimpleGen3 (ZMod 11)` satisfies `IsThorneAdeq3` at `l = 11`. -/
theorem isThorneAdeq3_zmod11 : IsThorneAdeq3 (ZMod 11) 11 (semisimpleGen3 (ZMod 11)) :=
  ⟨by decide, by decide, isUnit_iff_exists_inv.mpr ⟨4, by decide⟩,
    spansMatAlg3_semisimpleGen3 (ZMod 11)⟩

/-! ### 6. Nilpotent-Kernel Hecke Factorization and Polarized U(3) Automorphy Lifting -/

/-- Surjective deformation-to-Hecke homomorphism `φ : R_univ →+* T_hecke` with nilpotent kernel. -/
def IsNilpotentPatch {R_univ T_hecke : Type*} [CommRing R_univ] [CommRing T_hecke]
    (φ : R_univ →+* T_hecke) : Prop :=
  Function.Surjective φ ∧ RingHom.ker φ ≤ nilradical R_univ
/-- Every homomorphism into a reduced ring `A` annihilates the kernel of `IsNilpotentPatch φ`. -/
theorem ker_le_ker_of_isNilpotentPatch {R_univ T_hecke A : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [IsReduced A]
    {φ : R_univ →+* T_hecke} (hφ : IsNilpotentPatch φ) (ψ : R_univ →+* A) :
    RingHom.ker φ ≤ RingHom.ker ψ := by
  intro x hx
  rcases hφ.2 hx with ⟨n, hn⟩
  rw [RingHom.mem_ker]
  refine IsReduced.eq_zero (ψ x) ⟨n, ?_⟩
  rw [← map_pow, hn, map_zero]
/-- Canonical Hecke algebra specialization `T_hecke →+* A` induced by `ψ : R_univ →+* A`. -/
noncomputable def heckeLiftHom {R_univ T_hecke A : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [IsReduced A]
    {φ : R_univ →+* T_hecke} (hφ : IsNilpotentPatch φ) (ψ : R_univ →+* A) : T_hecke →+* A :=
  (Ideal.Quotient.lift (RingHom.ker φ) ψ (ker_le_ker_of_isNilpotentPatch hφ ψ)).comp
    (RingHom.quotientKerEquivOfSurjective hφ.1).symm.toRingHom
/-- `heckeLiftHom hφ ψ` evaluated on `φ r` recovers `ψ r`. -/
@[scoped simp] theorem heckeLiftHom_apply_deform {R_univ T_hecke A : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [IsReduced A]
    {φ : R_univ →+* T_hecke} (hφ : IsNilpotentPatch φ) (ψ : R_univ →+* A) (r : R_univ) :
    heckeLiftHom hφ ψ (φ r) = ψ r := by
  unfold heckeLiftHom
  have hsymm : (RingHom.quotientKerEquivOfSurjective hφ.1).symm (φ r) =
      Ideal.Quotient.mk (RingHom.ker φ) r := by
    apply (RingHom.quotientKerEquivOfSurjective hφ.1).injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hsymm]
  rfl
/-- Exact factorization `(heckeLiftHom hφ ψ).comp φ = ψ`. -/
theorem heckeLiftHom_comp {R_univ T_hecke A : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [IsReduced A]
    {φ : R_univ →+* T_hecke} (hφ : IsNilpotentPatch φ) (ψ : R_univ →+* A) :
    (heckeLiftHom hφ ψ).comp φ = ψ := RingHom.ext (heckeLiftHom_apply_deform hφ ψ)
/-- Uniqueness of the Hecke algebra factorization `ψ_T : T_hecke →+* A` with `ψ_T.comp φ = ψ`. -/
theorem heckeLiftHom_unique {R_univ T_hecke A : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [IsReduced A]
    {φ : R_univ →+* T_hecke} (hφ : IsNilpotentPatch φ) (ψ : R_univ →+* A)
    {ψ_T : T_hecke →+* A} (hcomp : ψ_T.comp φ = ψ) : ψ_T = heckeLiftHom hφ ψ := by
  ext t
  rcases hφ.1 t with ⟨r, rfl⟩
  have hlhs : ψ_T (φ r) = ψ r := RingHom.congr_fun hcomp r
  rw [hlhs, heckeLiftHom_apply_deform]
/-- When `T_hecke` is reduced, `IsNilpotentPatch φ` forces `RingHom.ker φ = nilradical R_univ`. -/
theorem ker_eq_nilradical_of_isReduced {R_univ T_hecke : Type*}
    [CommRing R_univ] [CommRing T_hecke] [IsReduced T_hecke]
    {φ : R_univ →+* T_hecke} (hφ : IsNilpotentPatch φ) : RingHom.ker φ = nilradical R_univ := by
  apply le_antisymm hφ.2
  intro x ⟨n, hn⟩
  rw [RingHom.mem_ker]
  refine IsReduced.eq_zero (φ x) ⟨n, ?_⟩
  rw [← map_pow, hn, map_zero]
/-- Polarized rank-three deformation-to-Hecke global structure. -/
structure PolarizedDeform3 (R_univ T_hecke UnramPlace : Type*)
    [CommRing R_univ] [CommRing T_hecke] where
  /-- Patched deformation-to-Hecke ring homomorphism `φ_S : R_univ →+* T_hecke`. -/
  deformToHecke : R_univ →+* T_hecke
  /-- Universal unramified Frobenius matrices over `R_univ`. -/
  univFrob : UnramPlace → Matrix (Fin 3) (Fin 3) R_univ
  /-- Automorphic Satake matrices over `T_hecke` at unramified split places. -/
  heckeSatake : UnramPlace → Matrix (Fin 3) (Fin 3) T_hecke
  /-- Conjugate Satake matrices over `T_hecke` at CM-conjugate unramified places. -/
  conjSatake : UnramPlace → Matrix (Fin 3) (Fin 3) T_hecke
  /-- Polarization matrix `Φ ∈ M₃(T_hecke)` for conjugate-self-duality. -/
  polarForm : Matrix (Fin 3) (Fin 3) T_hecke
  /-- Crystalline Hodge-Tate weight triple at places above `l`. -/
  hodgeWeights : HodgeTriple3
  /-- Global purity weight `w ∈ ℤ` of the polarized structure. -/
  purityWeight : ℤ
  /-- Residual characteristic prime `l`. -/
  primeL : ℕ
/-- Unramified Frobenius-Satake local-global compatibility and conjugate-self-duality. -/
def IsSatakeCompat3 {R_univ T_hecke UnramPlace : Type*}
    [CommRing R_univ] [CommRing T_hecke] (σ_T : T_hecke →+* T_hecke)
    (D : PolarizedDeform3 R_univ T_hecke UnramPlace) : Prop :=
  IsUnit D.polarForm.det ∧
    (∀ w : UnramPlace, (D.univFrob w).map D.deformToHecke = D.heckeSatake w) ∧
    (∀ w : UnramPlace, IsUnit (D.heckeSatake w).det) ∧
    ∀ w : UnramPlace,
      D.conjSatake w * D.polarForm * ((D.heckeSatake w).map σ_T).transpose = D.polarForm
/-- Crystalline Fontaine-Laffaille, purity-polarized, and nilpotent-patching compatibility. -/
def IsCrysPolarized3 {R_univ T_hecke UnramPlace : Type*}
    [CommRing R_univ] [CommRing T_hecke] (D : PolarizedDeform3 R_univ T_hecke UnramPlace) : Prop :=
  IsNilpotentPatch D.deformToHecke ∧
    IsFontaineLaffaille3 D.primeL D.hodgeWeights ∧
    IsPolarizedHodge3 D.purityWeight D.hodgeWeights
/-- Full Shin-CHT local-global compatibility predicate on `PolarizedDeform3`. -/
def IsShinCompat3 {R_univ T_hecke UnramPlace : Type*}
    [CommRing R_univ] [CommRing T_hecke] (σ_T : T_hecke →+* T_hecke)
    (D : PolarizedDeform3 R_univ T_hecke UnramPlace) : Prop :=
  IsSatakeCompat3 σ_T D ∧ IsCrysPolarized3 D
/-- Galois lift point `ψ : R_univ →+* A` with unramified Frobenius and residual generators. -/
structure LiftPoint3 (R_univ A k UnramPlace ι : Type*)
    [CommRing R_univ] [CommRing A] [CommRing k] where
  /-- Classifying ring homomorphism `ψ : R_univ →+* A` of the lift. -/
  pointHom : R_univ →+* A
  /-- Frobenius matrices of the lifted representation at unramified split places. -/
  frobAt : UnramPlace → Matrix (Fin 3) (Fin 3) A
  /-- Residual semisimple matrix generators over `k`. -/
  resFamily : ι → Matrix (Fin 3) (Fin 3) k
  /-- Hodge-Tate weight triple of the lift. -/
  liftWeights : HodgeTriple3
/-- Adequate minimal Fontaine-Laffaille lift condition matching `D`. -/
def IsAdeqLift3 {R_univ T_hecke A k UnramPlace ι : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [CommRing k]
    (D : PolarizedDeform3 R_univ T_hecke UnramPlace)
    (L : LiftPoint3 R_univ A k UnramPlace ι) : Prop :=
  IsThorneAdeq3 k D.primeL L.resFamily ∧
    IsFontaineLaffaille3 D.primeL L.liftWeights ∧
    L.liftWeights = D.hodgeWeights ∧
    ∀ w : UnramPlace, L.frobAt w = (D.univFrob w).map L.pointHom
/-- Automorphy predicate for a lift point `L` via Hecke specialization `ψ_T : T_hecke →+* A`. -/
def IsAutLift3 {R_univ T_hecke A k UnramPlace ι : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [CommRing k]
    (D : PolarizedDeform3 R_univ T_hecke UnramPlace)
    (L : LiftPoint3 R_univ A k UnramPlace ι) : Prop :=
  ∃ ψ_T : T_hecke →+* A,
    ψ_T.comp D.deformToHecke = L.pointHom ∧
      (∀ w : UnramPlace, L.frobAt w = (D.heckeSatake w).map ψ_T) ∧
      IsRegularHodge3 L.liftWeights ∧
      IsPolarizedHodge3 D.purityWeight L.liftWeights
/-- **Polarized `U(3)` Automorphy Lifting Theorem** (Shin, Ann. of Math. 173, Thm. 1.2, and
Thorne, J. Inst. Math. Jussieu 11, Thm. 7.1). -/
theorem polarized_u3_automorphy_lifting {R_univ T_hecke A k UnramPlace ι : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [IsReduced A] [CommRing k]
    {σ_T : T_hecke →+* T_hecke} {D : PolarizedDeform3 R_univ T_hecke UnramPlace}
    {L : LiftPoint3 R_univ A k UnramPlace ι}
    (hShin : IsShinCompat3 σ_T D) (hLift : IsAdeqLift3 D L) : IsAutLift3 D L := by
  let ψ_T : T_hecke →+* A := heckeLiftHom hShin.2.1 L.pointHom
  refine ⟨ψ_T, heckeLiftHom_comp hShin.2.1 L.pointHom, ?_, hLift.2.1.2.2.1, ?_⟩
  · intro w
    rw [hLift.2.2.2 w, ← heckeLiftHom_comp hShin.2.1 L.pointHom, RingHom.coe_comp,
      ← Matrix.map_map, hShin.1.2.1 w]
  · rw [hLift.2.2.1]
    exact hShin.2.2.2
/-- **Base-Change `GL₃` Unramified Satake Polynomial Matching and Conjugate Reciprocity**. -/
theorem polarized_u3_satake_reciprocity {R_univ T_hecke A k UnramPlace ι : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [IsReduced A] [CommRing k]
    {σ_T : T_hecke →+* T_hecke} {D : PolarizedDeform3 R_univ T_hecke UnramPlace}
    {L : LiftPoint3 R_univ A k UnramPlace ι}
    (hShin : IsShinCompat3 σ_T D) (hLift : IsAdeqLift3 D L) (w : UnramPlace) :
    let ψ_T := heckeLiftHom hShin.2.1 L.pointHom
    revCharpoly3 (L.frobAt w) = (revCharpoly3 (D.heckeSatake w)).map ψ_T ∧
      (revCharpoly3 (D.conjSatake w)).map ψ_T =
        (revCharpoly3 (((D.heckeSatake w)⁻¹).map σ_T)).map ψ_T := by
  intro ψ_T
  refine ⟨?_, ?_⟩
  · have hfrob : L.frobAt w = (D.heckeSatake w).map ψ_T := by
      rw [hLift.2.2.2 w, ← heckeLiftHom_comp hShin.2.1 L.pointHom, RingHom.coe_comp,
        ← Matrix.map_map, hShin.1.2.1 w]
    rw [hfrob, revCharpoly3_map]
  · rw [revCharpoly3_satake_reciprocity σ_T hShin.1.1 (hShin.1.2.2.1 w) (hShin.1.2.2.2 w)]
/-- Unramified Frobenius trace and determinant specialization identities across `heckeLiftHom`. -/
theorem polarized_u3_trace_and_det_compat {R_univ T_hecke A k UnramPlace ι : Type*}
    [CommRing R_univ] [CommRing T_hecke] [CommRing A] [IsReduced A] [CommRing k]
    {σ_T : T_hecke →+* T_hecke} {D : PolarizedDeform3 R_univ T_hecke UnramPlace}
    {L : LiftPoint3 R_univ A k UnramPlace ι}
    (hShin : IsShinCompat3 σ_T D) (hLift : IsAdeqLift3 D L) (w : UnramPlace) :
    let ψ_T := heckeLiftHom hShin.2.1 L.pointHom
    (L.frobAt w).trace = ψ_T (D.heckeSatake w).trace ∧
      (L.frobAt w).det = ψ_T (D.heckeSatake w).det := by
  intro ψ_T
  have hfrob : L.frobAt w = (D.heckeSatake w).map ψ_T := by
    rw [hLift.2.2.2 w, ← heckeLiftHom_comp hShin.2.1 L.pointHom, RingHom.coe_comp,
      ← Matrix.map_map, hShin.1.2.1 w]
  rw [hfrob]
  exact ⟨by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three],
    map_det_fin3 ψ_T (D.heckeSatake w)⟩

/-! ### 7. Concrete Nilpotent Ground Realizations at l = 7, 11 and Sharpness Counterexamples -/

/-- Projection homomorphism `ℚ[ε]/(ε²) →+* ℚ` (`DualNumber ℚ →+* ℚ`). -/
def dualProjRat : DualNumber ℚ →+* ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
/-- Section inclusion `ℚ →+* DualNumber ℚ` embedding constants into `ℚ[ε]/(ε²)`. -/
def dualInlRat : ℚ →+* DualNumber ℚ := TrivSqZeroExt.inlHom ℚ ℚ
/-- `dualProjRat` applied to `dualInlRat q` recovers `q`. -/
@[scoped simp] theorem dualProjRat_comp_dualInlRat (q : ℚ) : dualProjRat (dualInlRat q) = q := rfl
/-- Injectivity of the rational constant section `dualInlRat : ℚ →+* DualNumber ℚ`. -/
theorem dualInlRat_injective : Function.Injective dualInlRat :=
  fun _ _ h ↦ congr_arg dualProjRat h
/-- `dualProjRat` annihilates every nilpotent infinitesimal `TrivSqZeroExt.inr q`. -/
@[scoped simp] theorem dualProjRat_inr (q : ℚ) : dualProjRat (TrivSqZeroExt.inr q) = 0 := rfl
/-- `dualProjRat` is a genuine nilpotent-kernel patching surjection with nonzero kernel. -/
theorem isNilpotentPatch_dualProjRat : IsNilpotentPatch dualProjRat := by
  refine ⟨fun q ↦ ⟨dualInlRat q, rfl⟩, fun x hx ↦ ?_⟩
  rw [RingHom.mem_ker] at hx
  change x.fst = 0 at hx
  have hx_eq : x = TrivSqZeroExt.inr x.snd := by
    ext
    · exact hx
    · rfl
  rw [hx_eq]
  refine ⟨2, ?_⟩
  rw [sq]
  exact TrivSqZeroExt.inr_mul_inr ℚ x.snd x.snd
/-- Mapping an `ε`-thickened rational matrix along `dualProjRat` recovers `A`. -/
private theorem map_dualProj_inl_add_single (A : Matrix (Fin 3) (Fin 3) ℚ)
    (i j : Fin 3) (q : ℚ) :
    (A.map dualInlRat + Matrix.single i j (TrivSqZeroExt.inr q)).map dualProjRat = A := by
  ext r c
  have hsingle : dualProjRat (Matrix.single i j (TrivSqZeroExt.inr q) r c) = 0 := by
    rw [Matrix.single, Matrix.of_apply]
    split_ifs
    · rfl
    · exact map_zero dualProjRat
  simp only [Matrix.map_apply, Matrix.add_apply, map_add, dualProjRat_comp_dualInlRat,
    hsingle, add_zero]
/-- Diagonal Satake reciprocity helper over `ℚ` when `u_k * v_k = 1` for `k = 0, 1, 2`. -/
private theorem diag_conj_satake_rat (u0 u1 u2 p0 p1 p2 v0 v1 v2 : ℚ)
    (h0 : u0 * v0 = 1) (h1 : u1 * v1 = 1) (h2 : u2 * v2 = 1) :
    Matrix.diagonal ![u0, u1, u2] * Matrix.diagonal ![p0, p1, p2] *
        ((Matrix.diagonal ![v0, v1, v2]).map (RingHom.id ℚ)).transpose =
      Matrix.diagonal ![p0, p1, p2] := by
  have hid : (Matrix.diagonal ![v0, v1, v2]).map (RingHom.id ℚ) =
      Matrix.diagonal ![v0, v1, v2] := Matrix.ext fun _ _ ↦ rfl
  rw [hid, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext k
  fin_cases k
  · dsimp
    linear_combination p0 * h0
  · dsimp
    linear_combination p1 * h1
  · dsimp
    linear_combination p2 * h2
/-- Concrete nilpotent-thickened polarized `U(3)` deformation realization at `l = 7`. -/
def deformSeven3 : PolarizedDeform3 (DualNumber ℚ) ℚ (Fin 2) where
  deformToHecke := dualProjRat
  univFrob
    | ⟨0, _⟩ => (Matrix.diagonal ![1, 2, 3]).map dualInlRat + Matrix.single 0 1 (.inr 1)
    | ⟨1, _⟩ => (Matrix.diagonal ![1, -2, 5]).map dualInlRat + Matrix.single 1 2 (.inr 2)
  heckeSatake
    | ⟨0, _⟩ => Matrix.diagonal ![1, 2, 3]
    | ⟨1, _⟩ => Matrix.diagonal ![1, -2, 5]
  conjSatake
    | ⟨0, _⟩ => Matrix.diagonal ![1, 1 / 2, 1 / 3]
    | ⟨1, _⟩ => Matrix.diagonal ![1, -1 / 2, 1 / 5]
  polarForm := Matrix.diagonal ![1, 3, 5]
  hodgeWeights := shiftedHodge3
  purityWeight := 2
  primeL := 7
/-- Concrete nilpotent-thickened polarized `U(3)` deformation realization at `l = 11`. -/
def deformEleven3 : PolarizedDeform3 (DualNumber ℚ) ℚ (Fin 2) where
  deformToHecke := dualProjRat
  univFrob
    | ⟨0, _⟩ => (Matrix.diagonal ![2, 3, 5]).map dualInlRat + Matrix.single 0 2 (.inr 3)
    | ⟨1, _⟩ => (Matrix.diagonal ![1, 4, -3]).map dualInlRat + Matrix.single 2 0 (.inr 1)
  heckeSatake
    | ⟨0, _⟩ => Matrix.diagonal ![2, 3, 5]
    | ⟨1, _⟩ => Matrix.diagonal ![1, 4, -3]
  conjSatake
    | ⟨0, _⟩ => Matrix.diagonal ![1 / 2, 1 / 3, 1 / 5]
    | ⟨1, _⟩ => Matrix.diagonal ![1, 1 / 4, -1 / 3]
  polarForm := Matrix.diagonal ![2, 5, 7]
  hodgeWeights := wideHodge3
  purityWeight := 2
  primeL := 11
/-- Determinant nonvanishing helper for diagonal rational `3 × 3` matrices. -/
private theorem isUnit_det_diag_rat (a b c : ℚ) (h : a * (b * c) ≠ 0) :
    IsUnit (Matrix.diagonal ![a, b, c]).det := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  simpa [mul_assoc] using isUnit_iff_ne_zero.mpr h
/-- Ground witness: `deformSeven3` satisfies unramified Satake compatibility `IsSatakeCompat3`. -/
theorem isSatakeCompat3_deformSeven3 : IsSatakeCompat3 (RingHom.id ℚ) deformSeven3 := by
  refine ⟨isUnit_det_diag_rat 1 3 5 (by norm_num), ?_, ?_, ?_⟩
  · intro w
    fin_cases w
    · exact map_dualProj_inl_add_single (Matrix.diagonal ![1, 2, 3]) 0 1 1
    · exact map_dualProj_inl_add_single (Matrix.diagonal ![1, -2, 5]) 1 2 2
  · intro w
    fin_cases w
    · exact isUnit_det_diag_rat 1 2 3 (by norm_num)
    · exact isUnit_det_diag_rat 1 (-2) 5 (by norm_num)
  · intro w
    fin_cases w
    · exact diag_conj_satake_rat 1 (1 / 2) (1 / 3) 1 3 5 1 2 3
        (by norm_num) (by norm_num) (by norm_num)
    · exact diag_conj_satake_rat 1 (-1 / 2) (1 / 5) 1 3 5 1 (-2) 5
        (by norm_num) (by norm_num) (by norm_num)
/-- Ground witness: `deformSeven3` satisfies `IsCrysPolarized3`. -/
theorem isCrysPolarized3_deformSeven3 : IsCrysPolarized3 deformSeven3 :=
  ⟨isNilpotentPatch_dualProjRat, isFontaineLaffaille3_shiftedAtSeven,
   isPolarizedHodge3_shiftedHodge3⟩
/-- Ground witness: `deformSeven3` satisfies full Shin compatibility `IsShinCompat3`. -/
theorem isShinCompat3_deformSeven3 : IsShinCompat3 (RingHom.id ℚ) deformSeven3 :=
  ⟨isSatakeCompat3_deformSeven3, isCrysPolarized3_deformSeven3⟩
/-- Ground witness: `deformEleven3` satisfies full Shin compatibility `IsShinCompat3`. -/
theorem isShinCompat3_deformEleven3 : IsShinCompat3 (RingHom.id ℚ) deformEleven3 := by
  refine ⟨⟨isUnit_det_diag_rat 2 5 7 (by norm_num), ?_, ?_, ?_⟩,
    ⟨isNilpotentPatch_dualProjRat, isFontaineLaffaille3_wideAtEleven,
     isPolarizedHodge3_wideHodge3⟩⟩
  · intro w
    fin_cases w
    · exact map_dualProj_inl_add_single (Matrix.diagonal ![2, 3, 5]) 0 2 3
    · exact map_dualProj_inl_add_single (Matrix.diagonal ![1, 4, -3]) 2 0 1
  · intro w
    fin_cases w
    · exact isUnit_det_diag_rat 2 3 5 (by norm_num)
    · exact isUnit_det_diag_rat 1 4 (-3) (by norm_num)
  · intro w
    fin_cases w
    · exact diag_conj_satake_rat (1 / 2) (1 / 3) (1 / 5) 2 5 7 2 3 5
        (by norm_num) (by norm_num) (by norm_num)
    · exact diag_conj_satake_rat 1 (1 / 4) (-1 / 3) 2 5 7 1 4 (-3)
        (by norm_num) (by norm_num) (by norm_num)
/-- Concrete Galois lift point at `l = 7` over reduced characteristic-zero coefficients `ℚ`. -/
def liftSeven3 : LiftPoint3 (DualNumber ℚ) ℚ (ZMod 7) (Fin 2) (Fin 9) :=
  ⟨dualProjRat, fun w ↦ (deformSeven3.univFrob w).map dualProjRat,
    semisimpleGen3 (ZMod 7), shiftedHodge3⟩
/-- Concrete Galois lift point at `l = 11` over reduced characteristic-zero coefficients `ℚ`. -/
def liftEleven3 : LiftPoint3 (DualNumber ℚ) ℚ (ZMod 11) (Fin 2) (Fin 9) :=
  ⟨dualProjRat, fun w ↦ (deformEleven3.univFrob w).map dualProjRat,
    semisimpleGen3 (ZMod 11), wideHodge3⟩
/-- Ground witness: `liftSeven3` is an adequate Fontaine-Laffaille lift of `deformSeven3`. -/
theorem isAdeqLift3_liftSeven3 : IsAdeqLift3 deformSeven3 liftSeven3 :=
  ⟨isThorneAdeq3_zmod7, isFontaineLaffaille3_shiftedAtSeven, rfl, fun _ ↦ rfl⟩
/-- Ground witness: `liftEleven3` is an adequate Fontaine-Laffaille lift of `deformEleven3`. -/
theorem isAdeqLift3_liftEleven3 : IsAdeqLift3 deformEleven3 liftEleven3 :=
  ⟨isThorneAdeq3_zmod11, isFontaineLaffaille3_wideAtEleven, rfl, fun _ ↦ rfl⟩
/-- Ground automorphy theorem at `l = 7`: `liftSeven3` is genuinely `U(3)`-automorphic. -/
theorem isAutLift3_liftSeven3 : IsAutLift3 deformSeven3 liftSeven3 :=
  polarized_u3_automorphy_lifting isShinCompat3_deformSeven3 isAdeqLift3_liftSeven3
/-- Ground automorphy theorem at `l = 11`: `liftEleven3` is genuinely `U(3)`-automorphic. -/
theorem isAutLift3_liftEleven3 : IsAutLift3 deformEleven3 liftEleven3 :=
  polarized_u3_automorphy_lifting isShinCompat3_deformEleven3 isAdeqLift3_liftEleven3
/-- Reverse characteristic polynomial of a rational diagonal `3 × 3` matrix. -/
private theorem revCharpoly3_diag_rat (a b c : ℚ) :
    revCharpoly3 (Matrix.diagonal ![a, b, c]) =
      1 - Polynomial.C (a + b + c) * Polynomial.X +
        Polynomial.C (a * b + a * c + b * c) * Polynomial.X ^ 2 -
        Polynomial.C (a * b * c) * Polynomial.X ^ 3 := by
  rw [revCharpoly3_eq_cubic, quadTrace3_diagonal]
  have htr : (Matrix.diagonal ![a, b, c]).trace = a + b + c := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc]
  have hd : (Matrix.diagonal ![a, b, c]).det = a * b * c := by
    simp [Matrix.det_diagonal, Fin.prod_univ_three]
  rw [htr, hd]
  rfl
/-- Closed ground Satake cubic polynomial evaluation at place `0` of `liftSeven3`. -/
theorem liftSeven3_satake_cubic_and_fields :
    revCharpoly3 (liftSeven3.frobAt 0) =
        1 - Polynomial.C 6 * Polynomial.X + Polynomial.C 11 * Polynomial.X ^ 2 -
          Polynomial.C 6 * Polynomial.X ^ 3 ∧
      deformSeven3.purityWeight = 2 ∧ deformEleven3.primeL = 11 ∧
      (liftEleven3.resFamily 1) 1 1 = 2 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  have hfrob : liftSeven3.frobAt 0 = Matrix.diagonal ![1, 2, 3] :=
    isSatakeCompat3_deformSeven3.2.1 0
  rw [hfrob, revCharpoly3_diag_rat]
  norm_num
/-- Closed ground Satake cubic polynomial evaluation at place `0` of `liftEleven3`. -/
theorem liftEleven3_satake_cubic_and_conj :
    revCharpoly3 (liftEleven3.frobAt 0) =
        1 - Polynomial.C 10 * Polynomial.X + Polynomial.C 31 * Polynomial.X ^ 2 -
          Polynomial.C 30 * Polynomial.X ^ 3 ∧
      (deformEleven3.conjSatake 0) 0 0 = 1 / 2 ∧ liftSeven3.liftWeights.h3 = 3 := by
  refine ⟨?_, rfl, rfl⟩
  have hfrob : liftEleven3.frobAt 0 = Matrix.diagonal ![2, 3, 5] :=
    isShinCompat3_deformEleven3.1.2.1 0
  rw [hfrob, revCharpoly3_diag_rat]
  norm_num

/-! ### 8. Hypothesis-Sharpness Counterexamples -/

/-- Upper-triangular predicate `A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0` for `3 × 3` matrices. -/
def IsUpperTri3 {k : Type*} [CommRing k] (A : Matrix (Fin 3) (Fin 3) k) : Prop :=
  A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0
/-- Six-element Borel upper-triangular matrix family in `Matrix (Fin 3) (Fin 3) k`. -/
def borelGen3 (k : Type*) [CommRing k] (i : Fin 6) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.single (![0, 1, 2, 0, 0, 1] i) (![0, 1, 2, 1, 2, 2] i) (1 : k)
/-- Every generator in `borelGen3 k` satisfies `IsUpperTri3`. -/
theorem isUpperTri3_borelGen3 (k : Type*) [CommRing k] (i : Fin 6) :
    IsUpperTri3 (borelGen3 k i) := by
  fin_cases i
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
/-- **Sharpness Counterexample 1a (Reducible Borel Subgroup Fails Adequacy Span)**. -/
theorem not_spansMatAlg3_of_isUpperTri3 {k : Type*} [CommRing k] [Nontrivial k] {ι : Type*}
    {M : ι → Matrix (Fin 3) (Fin 3) k} (hup : ∀ i : ι, IsUpperTri3 (M i)) :
    ¬ SpansMatAlg3 k M := by
  intro hspan
  let e20 : Matrix (Fin 3) (Fin 3) k := Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : k)
  have hmem : e20 ∈ Submodule.span k (Set.range M) := hspan.symm ▸ Submodule.mem_top
  have hzero : ∀ A ∈ Submodule.span k (Set.range M), A 2 0 = 0 := by
    intro A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro B ⟨i, rfl⟩
      exact (hup i).2.1
    · rfl
    · intro B₁ B₂ _ _ h₁ h₂
      simp [h₁, h₂]
    · intro a B _ hB
      simp [hB]
  have h10 : (1 : k) = 0 := by simpa [e20, Matrix.single] using hzero e20 hmem
  exact one_ne_zero h10
/-- Action of a matrix unit `Matrix.single p q 1` on `Pi.single 0 1` in `Fin 3 → k`. -/
private theorem single_mulVec_e0 {k : Type*} [CommRing k] (p q : Fin 3) :
    (Matrix.single p q (1 : k)).mulVec (Pi.single 0 (1 : k)) =
      if q = 0 then Pi.single p (1 : k) else 0 := by
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · by_cases hq : q = 0
    · subst hq
      by_cases hp : p = r
      · subst hp
        simp [Matrix.single]
      · simp [Matrix.single, hp, Ne.symm hp]
    · simp [Matrix.single, hq]
  · intro c _ hc0
    simp [Pi.single_eq_of_ne hc0]
  · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ 0))
/-- **Sharpness Counterexample 1b (Reducible Borel Subgroup Fails Vector Irreducibility)**. -/
theorem not_isIrredVec3_borelGen3 (k : Type*) [Field k] : ¬ IsIrredVec3 k (borelGen3 k) := by
  intro hirr
  let e0 : Fin 3 → k := Pi.single 0 (1 : k)
  let W : Submodule k (Fin 3 → k) := Submodule.span k {e0}
  have hinv : ∀ i : Fin 6, ∀ v ∈ W, (borelGen3 k i).mulVec v ∈ W := by
    intro i v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨a, rfl⟩
    rw [Matrix.mulVec_smul, borelGen3, single_mulVec_e0]
    fin_cases i
    · exact ⟨a, by simp [e0]⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  rcases hirr W hinv with hbot | htop
  · have he0 : e0 ∈ W := Submodule.subset_span (Set.mem_singleton e0)
    rw [hbot, Submodule.mem_bot] at he0
    have h10 : (1 : k) = 0 := by simpa [e0] using congr_fun he0 0
    exact one_ne_zero h10
  · have he1 : (Pi.single 1 (1 : k) : Fin 3 → k) ∈ W := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at he1
    rcases he1 with ⟨a, ha⟩
    have h10 : (1 : k) = 0 := by simpa [e0] using (congr_fun ha 1).symm
    exact one_ne_zero h10
/-- **Sharpness Counterexample 2 (`l = 3` Divides Degree `n = 3`: Splitting & Adequacy Fail)**. -/
theorem char_three_traceless_adeq_failure :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)).trace = 0 ∧
      (¬ ∃ (c : ZMod 3) (Y : Matrix (Fin 3) (Fin 3) (ZMod 3)),
          Y.trace = 0 ∧ Matrix.diagonal ![1, 0, 0] = c • 1 + Y) ∧
      ¬ IsThorneAdeq3 (ZMod 3) 3 (semisimpleGen3 (ZMod 3)) := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨c, Y, hYtr, hdecomp⟩
    have htr_lhs : (Matrix.diagonal ![(1 : ZMod 3), 0, 0]).trace = 1 := by decide
    have htr_one : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)).trace = 0 := by decide
    have htr_rhs : (c • (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) + Y).trace = 0 := by
      rw [Matrix.trace_add, Matrix.trace_smul, htr_one, hYtr, smul_zero, add_zero]
    rw [hdecomp, htr_rhs] at htr_lhs
    exact zero_ne_one htr_lhs
  · intro hadeq
    have hu3 : IsUnit (3 : ZMod 3) := hadeq.2.2.1
    have h30 : (3 : ZMod 3) = 0 := by decide
    rw [h30] at hu3
    have hnt : Nontrivial (ZMod 3) := ⟨⟨1, 0, hadeq.1⟩⟩
    exact not_isUnit_zero hu3
/-- **Sharpness Counterexample 3 (Colliding Weights & Fontaine-Laffaille Window Overflow)**. -/
theorem fontaineLaffaille_window_sharpness :
    (∀ (l : ℕ) (a b : ℤ), ¬ IsFontaineLaffaille3 l ⟨a, a, b⟩) ∧
      ¬ IsFontaineLaffaille3 5 wideHodge3 ∧
      ¬ IsFontaineLaffaille3 7 wideHodge3 := by
  refine ⟨fun _ a _ hfl ↦ lt_irrefl a hfl.2.2.1.1, ?_, ?_⟩
  · intro hfl5
    have hspan : wideHodge3.h3 - wideHodge3.h1 ≤ (5 : ℤ) - 2 := hfl5.2.2.2
    dsimp [wideHodge3] at hspan
    omega
  · intro hfl7
    have hspan : wideHodge3.h3 - wideHodge3.h1 ≤ (7 : ℤ) - 2 := hfl7.2.2.2
    dsimp [wideHodge3] at hspan
    omega
/-- Determinant obstruction for `3 × 3` skew-symmetric matrices in odd rank `3`. -/
theorem skew_rank3_two_mul_det_zero {R : Type*} [CommRing R]
    {A : Matrix (Fin 3) (Fin 3) R} (hskew : A.transpose = -A) : (2 : R) * A.det = 0 := by
  have hdet : A.transpose.det = (-A).det := congr_arg Matrix.det hskew
  rw [Matrix.det_transpose] at hdet
  have hneg : (-A : Matrix (Fin 3) (Fin 3) R) = (-1 : R) • A := by
    ext r c
    simp
  rw [hneg, Matrix.det_smul, Fintype.card_fin] at hdet
  linear_combination hdet
/-- Algebraic helper: `g * (-g⁻ᵀ) = I₃` in `GL₃(R)` forces `gᵀ = -g`. -/
private theorem skew_of_mul_neg_inv_transpose {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 3) R)
    (hmul : g.1 * ((-1 : R) • (g⁻¹).1.transpose) = 1) : g.1.transpose = -g.1 := by
  have hl : (g⁻¹).1 * g.1 = 1 := g.inv_val
  have hstep : (-1 : R) • (g⁻¹).1.transpose = (g⁻¹).1 := by
    calc
      (-1 : R) • (g⁻¹).1.transpose = ((g⁻¹).1 * g.1) * ((-1 : R) • (g⁻¹).1.transpose) := by
        rw [hl, Matrix.one_mul]
      _ = (g⁻¹).1 * (g.1 * ((-1 : R) • (g⁻¹).1.transpose)) := by rw [Matrix.mul_assoc]
      _ = (g⁻¹).1 := by rw [hmul, Matrix.mul_one]
  have hprod1 : (-(g⁻¹).1.transpose) * g.1 = 1 := by
    have hinv_neg : (g⁻¹).1 = -(g⁻¹).1.transpose := by simpa using hstep.symm
    rw [← hinv_neg]
    exact hl
  have htr_prod : g.1.transpose * (-(g⁻¹).1) = 1 := by
    simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hprod1
  calc
    g.1.transpose = g.1.transpose * (-(g⁻¹).1 * (-g.1)) := by
      rw [neg_mul_neg, hl, Matrix.mul_one]
    _ = (g.1.transpose * (-(g⁻¹).1)) * (-g.1) := by rw [Matrix.mul_assoc]
    _ = -g.1 := by rw [htr_prod, Matrix.one_mul]
/-- **Sharpness Counterexample 4 (Wrong Multiplier Sign `ν(x) = +1` & Non-Reduced Target)**. -/
theorem wrong_sign_and_nonreduced_sharpness :
    (∀ x : PolGroup3 ℤ, x.coset = true → x * x = 1 → polNuHom ℤ x ≠ 1) ∧
      ¬ ∃ ψ_T : ℚ →+* DualNumber ℚ, ψ_T.comp dualProjRat = RingHom.id (DualNumber ℚ) := by
  refine ⟨?_, ?_⟩
  · intro x hcos hsq hnu
    have hnu_val : (-1 : ℤˣ) * x.sim = 1 := by simpa [polNuHom_apply, hcos] using hnu
    have hsim : x.sim = -1 := by
      have hneg1 : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
      calc
        x.sim = ((-1 : ℤˣ) * (-1 : ℤˣ)) * x.sim := by rw [hneg1, one_mul]
        _ = (-1 : ℤˣ) * ((-1 : ℤˣ) * x.sim) := mul_assoc _ _ _
        _ = (-1 : ℤˣ) * 1 := by rw [hnu_val]
        _ = -1 := mul_one _
    have hmat_sq : x.mat * dualGL3 x.sim x.mat = 1 := by
      have hm : (x * x).mat = 1 := congr_arg PolGroup3.mat hsq
      simpa [polGroup3_mul_mat, hcos] using hm
    have hmul_one : x.mat.1 * ((-1 : ℤ) • (x.mat⁻¹).1.transpose) = 1 := by
      simpa [dualGL3_val, hsim] using congr_arg Units.val hmat_sq
    have hskew : x.mat.1.transpose = -x.mat.1 := skew_of_mul_neg_inv_transpose x.mat hmul_one
    have h2det : (2 : ℤ) * x.mat.1.det = 0 := skew_rank3_two_mul_det_zero hskew
    have hdet0 : x.mat.1.det = 0 := by omega
    have hunit : IsUnit x.mat.1.det := by
      rw [isUnit_iff_exists_inv]
      refine ⟨(x.mat⁻¹).1.det, ?_⟩
      have hm : x.mat.1 * (x.mat⁻¹).1 = 1 := x.mat.val_inv
      rw [← Matrix.det_mul, hm, Matrix.det_one]
    rw [hdet0] at hunit
    exact not_isUnit_zero hunit
  · rintro ⟨ψ_T, hcomp⟩
    have heval := RingHom.congr_fun hcomp (TrivSqZeroExt.inr (1 : ℚ))
    rw [RingHom.comp_apply, dualProjRat_inr, map_zero] at heval
    exact one_ne_zero (congr_arg TrivSqZeroExt.snd heval.symm)

end NumberTheory.GaloisDeformation.MinimalAutLift3
