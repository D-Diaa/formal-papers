module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.KontsevichRecursion

import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graded WDVV Equations, Dubrovin Pencil Connection, and Quasihomogeneity

Formalization of the $\mathbb{Z}/2$-graded Frobenius algebra characterization of WDVV,
Dubrovin–Givental's meromorphic pencil connection and spectral flatness, Euler quasihomogeneity,
and realizations on $\mathbb{P}^2$ and super-graded $T^2$, under standard Lean axioms.

## Main declarations
* Signs, WDVV & prepotentials: `wdvvSign`, `SatisfiesWDVVEquation`, `prepotentialThirdDeriv`,
  `satisfiesWDVVEquation_prepotential_iff_algebraicGeometry`.
* Big quantum algebra: `bigQuantumStructureConst`, `bigQuantumProduct`, `bigPoincarePairing`,
  `inv_metric_even_of_parity`, `wdvv_iff_bigQuantumProduct_associative`.
* Dubrovin pencil: `bigQuantumMulOp`, `dubrovinPencilConnection`, `dubrovinCurvature`,
  `dubrovinCurvature_eq_spectral_sum`, `dubrovinPencilConnection_flat_iff_wdvv`.
* Quasihomogeneity & witnesses: `eulerDeriv`, `IsQuasihomogeneousPotential`,
  `eulerDeriv_bigQuantumStructureConst`, `p2_kontsevich_curve_counts`,
  `p2_dubrovinPencilConnection_flat`, `t2_satisfiesWDVVEquation`,
  `not_satisfiesWDVVEquation_nonAssocPrepotential`.
-/

public section

open scoped BigOperators Matrix

namespace Geometry.QuantumCohomWDVVSeidel

open PaperLib

/-! ### 1. Graded Signs, WDVV Equation, and Big Quantum Frobenius Algebra -/

section WdvvSign

variable {A : Type*} [CommRing A]

/-- The $\mathbb{Z}/2$-graded sign factor $(-1)^{pq}$ in a commutative ring `A`. -/
@[expose] def wdvvSign (p q : ℕ) : A := (-1 : A) ^ (p * q)

/-- Definitional unfolding of `wdvvSign`. -/
theorem wdvvSign_def (p q : ℕ) : wdvvSign (A := A) p q = (-1 : A) ^ (p * q) := by rfl

/-- Symmetry `wdvvSign p q = wdvvSign q p`. -/
theorem wdvvSign_comm (p q : ℕ) : wdvvSign (A := A) p q = wdvvSign q p := by
  simp only [wdvvSign_def, mul_comm]

/-- Squaring `wdvvSign p q` yields `1`. -/
@[simp] theorem wdvvSign_mul_self (p q : ℕ) : wdvvSign (A := A) p q * wdvvSign p q = 1 := by
  simp only [wdvvSign_def, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- `wdvvSign p q ^ 2 = 1`. -/
@[simp] theorem wdvvSign_sq (p q : ℕ) : wdvvSign (A := A) p q ^ 2 = 1 := by
  rw [sq, wdvvSign_mul_self]

/-- Graded sign with left degree `0` equals `1`. -/
theorem wdvvSign_zero_left (q : ℕ) : wdvvSign (A := A) 0 q = 1 := by simp [wdvvSign_def]

/-- Graded sign with right degree `0` equals `1`. -/
theorem wdvvSign_zero_right (p : ℕ) : wdvvSign (A := A) p 0 = 1 := by simp [wdvvSign_def]

/-- Graded sign of two odd parities equals `-1`. -/
@[simp] theorem wdvvSign_one_one : wdvvSign (A := A) 1 1 = -1 := by simp [wdvvSign_def]

/-- Multiplicativity of `wdvvSign` under addition in the first argument. -/
@[simp] theorem wdvvSign_add_left (p₁ p₂ q : ℕ) : wdvvSign (A := A) (p₁ + p₂) q =
    wdvvSign p₁ q * wdvvSign p₂ q := by simp only [wdvvSign_def, add_mul, pow_add]

/-- Multiplicativity of `wdvvSign` under addition in the second argument. -/
@[simp] theorem wdvvSign_add_right (p q₁ q₂ : ℕ) : wdvvSign (A := A) p (q₁ + q₂) =
    wdvvSign p q₁ * wdvvSign p q₂ := by simp only [wdvvSign_def, mul_add, pow_add]

/-- Graded sign equals `1` whenever the left parity is even. -/
@[simp] theorem wdvvSign_of_even_left {p : ℕ} (hp : Even p) (q : ℕ) :
    wdvvSign (A := A) p q = 1 := by
  rcases hp with ⟨k, rfl⟩; simp [wdvvSign_def, ← two_mul, mul_assoc, pow_mul]

/-- Graded sign equals `1` whenever the right parity is even. -/
@[simp] theorem wdvvSign_of_even_right (p : ℕ) {q : ℕ} (hq : Even q) :
    wdvvSign (A := A) p q = 1 := by rw [wdvvSign_comm, wdvvSign_of_even_left hq]

/-- If `p₁ + p₂` is even, `wdvvSign p₁ q = wdvvSign p₂ q`. -/
theorem wdvvSign_eq_of_even_add_left {p₁ p₂ : ℕ} (hp : Even (p₁ + p₂)) (q : ℕ) :
    wdvvSign (A := A) p₁ q = wdvvSign p₂ q := by
  rw [← one_mul (wdvvSign (A := A) p₂ q), ← wdvvSign_of_even_left hp q, wdvvSign_add_left,
    mul_assoc, wdvvSign_mul_self, mul_one]

/-- If `q₁ + q₂` is even, `wdvvSign p q₁ = wdvvSign p q₂`. -/
theorem wdvvSign_eq_of_even_add_right (p : ℕ) {q₁ q₂ : ℕ} (hq : Even (q₁ + q₂)) :
    wdvvSign (A := A) p q₁ = wdvvSign p q₂ := by
  rw [wdvvSign_comm p q₁, wdvvSign_comm p q₂]; exact wdvvSign_eq_of_even_add_left hq p

/-- Ring homomorphisms preserve `wdvvSign`. -/
@[simp] theorem algebraMap_wdvvSign {R : Type*} [CommRing R] [Algebra R A] (p q : ℕ) :
    algebraMap R A (wdvvSign p q) = wdvvSign p q := by simp [wdvvSign_def]

end WdvvSign

section GradedWDVVDef

/-- The $\mathbb{Z}/2$-graded Witten–Dijkgraaf–Verlinde–Verlinde (WDVV) quadratic equation for
structure tensor `C : B → B → B → A`, metric `g : Matrix B B R`, and grading `parity : B → ℕ`. -/
@[expose] def SatisfiesWDVVEquation {B R A : Type*} [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing A] [Algebra R A]
    (parity : B → ℕ) (C : B → B → B → A) (g : Matrix B B R) : Prop :=
  ∀ α β γ δ : B,
    ∑ μ : B, ∑ ν : B, C α β μ * algebraMap R A (g⁻¹ μ ν) * C ν γ δ =
      wdvvSign (parity β) (parity γ) *
        ∑ μ : B, ∑ ν : B, C α γ μ * algebraMap R A (g⁻¹ μ ν) * C ν β δ

/-- Equational unfolding of `SatisfiesWDVVEquation`. -/
@[grind =] theorem satisfiesWDVVEquation_iff {B R A : Type*} [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing A] [Algebra R A]
    (parity : B → ℕ) (C : B → B → B → A) (g : Matrix B B R) :
    SatisfiesWDVVEquation parity C g ↔ ∀ α β γ δ : B,
      ∑ μ : B, ∑ ν : B, C α β μ * algebraMap R A (g⁻¹ μ ν) * C ν γ δ =
        wdvvSign (parity β) (parity γ) *
          ∑ μ : B, ∑ ν : B, C α γ μ * algebraMap R A (g⁻¹ μ ν) * C ν β δ := Iff.rfl

end GradedWDVVDef

section PrepotentialThirdDeriv

variable {B R : Type*} [CommRing R]

/-- Third formal partial derivative tensor $\partial_\alpha \partial_\beta \partial_\gamma \Phi$
of a formal power series prepotential `Φ : MvPowerSeries B R`. -/
noncomputable def prepotentialThirdDeriv (Φ : MvPowerSeries B R) (α β γ : B) : MvPowerSeries B R :=
  MvPowerSeries.pderiv α (MvPowerSeries.pderiv β (MvPowerSeries.pderiv γ Φ))

/-- Definitional unfolding of `prepotentialThirdDeriv`. -/
theorem prepotentialThirdDeriv_def (Φ : MvPowerSeries B R) (α β γ : B) :
    prepotentialThirdDeriv Φ α β γ =
      MvPowerSeries.pderiv α (MvPowerSeries.pderiv β (MvPowerSeries.pderiv γ Φ)) := by rfl

/-- Compatibility between `prepotentialThirdDeriv` and `AlgebraicGeometry.gwThirdDeriv`. -/
theorem prepotentialThirdDeriv_eq_gwThirdDeriv (Φ : MvPowerSeries B R) (α β γ : B) :
    prepotentialThirdDeriv Φ α β γ = AlgebraicGeometry.gwThirdDeriv Φ α β γ := by rfl

/-- Third derivatives of `0` vanish. -/
@[simp] theorem prepotentialThirdDeriv_zero (α β γ : B) :
    prepotentialThirdDeriv (0 : MvPowerSeries B R) α β γ = 0 := by simp [prepotentialThirdDeriv_def]

/-- Additivity of `prepotentialThirdDeriv`. -/
@[simp] theorem prepotentialThirdDeriv_add (Φ Ψ : MvPowerSeries B R) (α β γ : B) :
    prepotentialThirdDeriv (Φ + Ψ) α β γ = prepotentialThirdDeriv Φ α β γ +
      prepotentialThirdDeriv Ψ α β γ := by simp [prepotentialThirdDeriv_def]

/-- Constant series have vanishing third derivatives. -/
@[simp] theorem prepotentialThirdDeriv_C (r : R) (α β γ : B) : prepotentialThirdDeriv
    (MvPowerSeries.C r : MvPowerSeries B R) α β γ = 0 := by simp [prepotentialThirdDeriv_def]

/-- Coordinate monomials `X i` have vanishing third derivatives. -/
@[simp] theorem prepotentialThirdDeriv_X (i α β γ : B) :
    prepotentialThirdDeriv (MvPowerSeries.X i : MvPowerSeries B R) α β γ = 0 := by
  classical
  rw [prepotentialThirdDeriv_def, MvPowerSeries.pderiv_X, Pi.single_apply]; split_ifs <;> simp

/-- Quadratic monomials `X i * X j` have vanishing third derivatives. -/
@[simp] theorem prepotentialThirdDeriv_X_mul_X (i j α β γ : B) : prepotentialThirdDeriv
    (MvPowerSeries.X i * MvPowerSeries.X j : MvPowerSeries B R) α β γ = 0 := by
  classical
  have hlin : ∀ x : B, MvPowerSeries.pderiv α (MvPowerSeries.pderiv β
      (MvPowerSeries.X x : MvPowerSeries B R)) = 0 := fun x => by
    rw [MvPowerSeries.pderiv_X, Pi.single_apply]; split_ifs <;> simp
  rw [prepotentialThirdDeriv_def, Derivation.leibniz]
  simp [smul_eq_mul, MvPowerSeries.pderiv_X, Pi.single_apply]; split_ifs <;> simp [hlin]

/-- Scalar multiplication by `MvPowerSeries.C r` commutes with `prepotentialThirdDeriv`. -/
@[simp] theorem prepotentialThirdDeriv_C_mul (r : R) (Φ : MvPowerSeries B R) (α β γ : B) :
    prepotentialThirdDeriv (MvPowerSeries.C r * Φ) α β γ = MvPowerSeries.C r *
      prepotentialThirdDeriv Φ α β γ := by simp [prepotentialThirdDeriv_eq_gwThirdDeriv]

/-- Swapping the first two indices leaves `prepotentialThirdDeriv` invariant. -/
theorem prepotentialThirdDeriv_comm_left (Φ : MvPowerSeries B R) (α β γ : B) :
    prepotentialThirdDeriv Φ α β γ = prepotentialThirdDeriv Φ β α γ :=
  AlgebraicGeometry.gwThirdDeriv_comm_left Φ α β γ

/-- Swapping the last two indices leaves `prepotentialThirdDeriv` invariant. -/
theorem prepotentialThirdDeriv_comm_right (Φ : MvPowerSeries B R) (α β γ : B) :
    prepotentialThirdDeriv Φ α β γ = prepotentialThirdDeriv Φ α γ β :=
  AlgebraicGeometry.gwThirdDeriv_comm_right Φ α β γ

private lemma algebraMap_mvPowerSeries_eq_C (r : R) :
    algebraMap R (MvPowerSeries B R) r = MvPowerSeries.C r := rfl

/-- Equivalence between `SatisfiesWDVVEquation` for `Φ` and `AlgebraicGeometry.SatisfiesWDVV`. -/
theorem satisfiesWDVVEquation_prepotential_iff_algebraicGeometry [Fintype B] [DecidableEq B]
    (Φ : MvPowerSeries B R) (g : Matrix B B R) :
    SatisfiesWDVVEquation (fun _ => 0) (prepotentialThirdDeriv Φ) g ↔
      AlgebraicGeometry.SatisfiesWDVV Φ g := by
  rw [satisfiesWDVVEquation_iff, AlgebraicGeometry.satisfiesWDVV_iff]
  simp only [wdvvSign_zero_left, one_mul, prepotentialThirdDeriv_eq_gwThirdDeriv,
    algebraMap_mvPowerSeries_eq_C]
  refine ⟨fun h i j k l => (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [AlgebraicGeometry.gwThirdDeriv_comm_left Φ i j]).trans (h j i k l),
    fun h α β γ δ => (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [AlgebraicGeometry.gwThirdDeriv_comm_left Φ α β]).trans (h β α γ δ)⟩

end PrepotentialThirdDeriv

section BigQuantumAlgebra

variable {B R A : Type*} [Fintype B] [DecidableEq B] [CommRing R] [CommRing A] [Algebra R A]

/-- Raised-index big quantum structure constants
$C_{\alpha \beta}^{\nu} = \sum_{\mu \in B} C_{\alpha \beta \mu} (g^{-1})_{\mu \nu}$. -/
noncomputable def bigQuantumStructureConst (C : B → B → B → A) (g : Matrix B B R)
    (α β ν : B) : A := ∑ μ : B, C α β μ * algebraMap R A (g⁻¹ μ ν)

/-- Definitional unfolding of `bigQuantumStructureConst`. -/
theorem bigQuantumStructureConst_def (C : B → B → B → A) (g : Matrix B B R) (α β ν : B) :
    bigQuantumStructureConst C g α β ν = ∑ μ : B, C α β μ * algebraMap R A (g⁻¹ μ ν) := by rfl

/-- Graded symmetry of `bigQuantumStructureConst` in its two lower indices. -/
theorem bigQuantumStructureConst_comm {parity : B → ℕ} {C : B → B → B → A}
    (hC : ∀ α β γ : B, C α β γ = wdvvSign (parity α) (parity β) * C β α γ)
    (g : Matrix B B R) (α β ν : B) :
    bigQuantumStructureConst C g α β ν =
      wdvvSign (parity α) (parity β) * bigQuantumStructureConst C g β α ν := by
  simp only [bigQuantumStructureConst_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [hC α β μ, mul_assoc]

/-- The `A`-bilinear big quantum multiplication $\star$ on `B → A` determined by structure
tensor `C` and metric `g`. -/
noncomputable def bigQuantumProduct (C : B → B → B → A) (g : Matrix B B R) :
    (B → A) →ₗ[A] (B → A) →ₗ[A] (B → A) :=
  LinearMap.mk₂ A
    (fun u v ν => ∑ α : B, ∑ β : B, u α * v β * bigQuantumStructureConst C g α β ν)
    (fun _ _ _ => by ext _; simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by ext _; simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by ext _; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by ext _; simp [Finset.mul_sum, mul_left_comm, mul_assoc])

/-- Definitional formula for `bigQuantumProduct C g u v`. -/
theorem bigQuantumProduct_def (C : B → B → B → A) (g : Matrix B B R) (u v : B → A) :
    bigQuantumProduct C g u v =
      fun ν => ∑ α : B, ∑ β : B, u α * v β * bigQuantumStructureConst C g α β ν := by rfl

/-- Coordinate `ν` of `bigQuantumProduct C g u v`. -/
@[simp, grind =] theorem bigQuantumProduct_apply (C : B → B → B → A) (g : Matrix B B R)
    (u v : B → A) (ν : B) :
    bigQuantumProduct C g u v ν =
      ∑ α : B, ∑ β : B, u α * v β * bigQuantumStructureConst C g α β ν := by rfl

/-- Product of two standard basis vectors `Pi.single α 1` and `Pi.single β 1`. -/
@[simp] theorem bigQuantumProduct_single_single (C : B → B → B → A) (g : Matrix B B R) (α β : B) :
    bigQuantumProduct C g (Pi.single α 1) (Pi.single β 1) =
      fun ν => bigQuantumStructureConst C g α β ν := by
  ext ν; simp [bigQuantumProduct_apply, Pi.single_apply]

/-- Graded commutativity of `bigQuantumProduct` on standard basis vectors. -/
theorem bigQuantumProduct_single_comm {parity : B → ℕ} {C : B → B → B → A}
    (hC : ∀ α β γ : B, C α β γ = wdvvSign (parity α) (parity β) * C β α γ)
    (g : Matrix B B R) (α β : B) :
    bigQuantumProduct C g (Pi.single α 1) (Pi.single β 1) =
      wdvvSign (A := A) (parity α) (parity β) •
        bigQuantumProduct C g (Pi.single β 1) (Pi.single α 1) := by
  refine funext fun ν => ?_
  simp only [bigQuantumProduct_single_single, Pi.smul_apply, smul_eq_mul]
  exact bigQuantumStructureConst_comm hC g α β ν

/-- Compatibility between `bigQuantumProduct` and `AlgebraicGeometry.quantumMul`. -/
theorem bigQuantumProduct_prepotential_eq_quantumMul (Φ : MvPowerSeries B R) (g : Matrix B B R) :
    bigQuantumProduct (prepotentialThirdDeriv Φ) g = AlgebraicGeometry.quantumMul Φ g := by
  ext u v ν
  simp [bigQuantumProduct_apply, AlgebraicGeometry.quantumMul_apply, bigQuantumStructureConst_def,
    AlgebraicGeometry.gwStructureConst_def, prepotentialThirdDeriv_eq_gwThirdDeriv,
    algebraMap_mvPowerSeries_eq_C]

end BigQuantumAlgebra

section BigPoincarePairing

variable {B R A : Type*} [Fintype B] [CommRing R] [CommRing A] [Algebra R A]

/-- The `A`-bilinear scalar-extended Poincaré pairing
$\langle u, v \rangle_g = \sum_{\alpha, \beta} u_\alpha v_\beta g_{\alpha \beta}$ on `B → A`. -/
noncomputable def bigPoincarePairing (g : Matrix B B R) : (B → A) →ₗ[A] (B → A) →ₗ[A] A :=
  LinearMap.mk₂ A
    (fun u v => ∑ α : B, ∑ β : B, u α * v β * algebraMap R A (g α β))
    (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_left_comm, mul_assoc])

/-- Definitional expansion of `bigPoincarePairing g u v`. -/
theorem bigPoincarePairing_def (g : Matrix B B R) (u v : B → A) : bigPoincarePairing g u v =
    ∑ α : B, ∑ β : B, u α * v β * algebraMap R A (g α β) := by rfl

/-- Evaluation of `bigPoincarePairing g` on vectors `u` and `v`. -/
@[grind =] theorem bigPoincarePairing_apply (g : Matrix B B R) (u v : B → A) :
    bigPoincarePairing g u v = ∑ α : B, ∑ β : B, u α * v β * algebraMap R A (g α β) := by rfl

section
variable [DecidableEq B]

/-- Pairing standard basis vectors `Pi.single α 1` and `Pi.single β 1` recovers `g α β`. -/
@[simp] theorem bigPoincarePairing_single_single (g : Matrix B B R) (α β : B) :
    bigPoincarePairing (A := A) g (Pi.single α 1) (Pi.single β 1) = algebraMap R A (g α β) := by
  simp [bigPoincarePairing_apply, Pi.single_apply]

/-- Pairing `u` on the right with `Pi.single β 1` extracts column `β` of `g`. -/
theorem bigPoincarePairing_single_right (g : Matrix B B R) (u : B → A) (β : B) :
    bigPoincarePairing g u (Pi.single β 1) = ∑ α : B, u α * algebraMap R A (g α β) := by
  simp [bigPoincarePairing_apply, Pi.single_apply]

/-- Pairing `Pi.single α 1` on the left with `v` extracts row `α` of `g`. -/
theorem bigPoincarePairing_single_left (g : Matrix B B R) (α : B) (v : B → A) :
    bigPoincarePairing g (Pi.single α 1) v = ∑ β : B, v β * algebraMap R A (g α β) := by
  simp [bigPoincarePairing_apply, Pi.single_apply]

/-- Graded symmetry of `bigPoincarePairing` on standard basis vectors. -/
theorem bigPoincarePairing_single_comm {parity : B → ℕ} {g : Matrix B B R}
    (hg_symm : ∀ α β : B, g α β = wdvvSign (parity α) (parity β) * g β α) (α β : B) :
    bigPoincarePairing (A := A) g (Pi.single α 1) (Pi.single β 1) =
      wdvvSign (parity α) (parity β) *
        bigPoincarePairing (A := A) g (Pi.single β 1) (Pi.single α 1) := by
  simp only [bigPoincarePairing_single_single]; rw [hg_symm α β, map_mul, algebraMap_wdvvSign]

end
end BigPoincarePairing

section GradedInverseAndFrobenius

private lemma pi_eq_sum_single {B A : Type*} [Fintype B] [DecidableEq B] [CommRing A]
    (u : B → A) : u = ∑ α : B, u α • Pi.single α 1 := by
  ext ν; simp [Pi.single_apply]

private lemma bilinear_eq_of_single {B A M : Type*} [Finite B] [DecidableEq B]
    [CommRing A] [AddCommMonoid M] [Module A M] {L₁ L₂ : (B → A) →ₗ[A] (B → A) →ₗ[A] M}
    (h : ∀ α β : B, L₁ (Pi.single α 1) (Pi.single β 1) = L₂ (Pi.single α 1) (Pi.single β 1))
    (u v : B → A) : L₁ u v = L₂ u v := by
  have := Fintype.ofFinite B
  rw [pi_eq_sum_single u, pi_eq_sum_single v]; simp [h]

private lemma trilinear_eq_of_single {B A M : Type*} [Finite B] [DecidableEq B]
    [CommRing A] [AddCommMonoid M] [Module A M] (P : (B → A) →ₗ[A] (B → A) →ₗ[A] (B → A))
    (Q : (B → A) →ₗ[A] (B → A) →ₗ[A] M)
    (h : ∀ α β γ : B, Q (P (Pi.single α 1) (Pi.single β 1)) (Pi.single γ 1) =
      Q (Pi.single α 1) (P (Pi.single β 1) (Pi.single γ 1)))
    (u v w : B → A) : Q (P u v) w = Q u (P v w) := by
  have := Fintype.ofFinite B
  exact bilinear_eq_of_single
    (L₁ := LinearMap.mk₂ A (fun a b => Q (P a b) w) (by simp) (by simp) (by simp) (by simp))
    (L₂ := LinearMap.mk₂ A (fun a b => Q a (P b w)) (by simp) (by simp) (by simp) (by simp))
    (fun α β => by rw [pi_eq_sum_single w]; simp [h]) u v

private lemma adjugate_perm_witness {B R : Type*} [Fintype B] [DecidableEq B] [CommRing R]
    {g : Matrix B B R} (hg_det : IsUnit g.det) {μ ν : B} (hμν : g⁻¹ μ ν ≠ 0) :
    ∃ σ : Equiv.Perm B, σ μ = ν ∧ ∀ k : B, k ≠ μ → g (σ k) k ≠ 0 := by
  have hadj : g.adjugate μ ν ≠ 0 := fun h0 => hμν <| by
    rw [Matrix.nonsing_inv_apply g hg_det, Matrix.smul_apply, smul_eq_mul, h0, mul_zero]
  rw [Matrix.adjugate_apply, Matrix.det_apply] at hadj
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hadj
  have hall : ∀ k : B, (g.updateRow ν (Pi.single μ 1)) (σ k) k ≠ 0 := fun k hk => hσ <| by
    rw [Finset.prod_eq_zero (f := fun i => (g.updateRow ν (Pi.single μ 1)) (σ i) i)
      (Finset.mem_univ k) hk, smul_zero]
  have hμ : σ μ = ν := by
    have hν := hall (σ.symm ν); rw [σ.apply_symm_apply, Matrix.updateRow_self] at hν
    have heq : σ.symm ν = μ := by
      by_contra hne; exact hν (Pi.single_eq_of_ne (M := fun _ => R) hne 1)
    simpa [heq] using σ.apply_symm_apply ν
  refine ⟨σ, hμ, fun k hk => ?_⟩
  simpa [Matrix.updateRow_ne fun h => hk (σ.injective (h.trans hμ.symm))] using hall k

/-- Parity conservation of the inverse metric: if `g α β ≠ 0 → Even (parity α + parity β)` and
`IsUnit g.det`, then `g⁻¹ μ ν ≠ 0 → Even (parity μ + parity ν)`. -/
theorem inv_metric_even_of_parity {B R : Type*} [Fintype B] [DecidableEq B] [CommRing R]
    (parity : B → ℕ) {g : Matrix B B R}
    (hg_even : ∀ α β : B, g α β ≠ 0 → Even (parity α + parity β))
    (hg_det : IsUnit g.det) (μ ν : B) (hμν : g⁻¹ μ ν ≠ 0) : Even (parity μ + parity ν) := by
  obtain ⟨σ, hσ_μ, hσ_nz⟩ := adjugate_perm_witness hg_det hμν
  have htotal : Even (∑ k : B, (parity (σ k) + parity k)) := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ parity, ← two_mul]; exact even_two_mul _
  rw [← Finset.add_sum_erase Finset.univ (fun k => parity (σ k) + parity k)
    (Finset.mem_univ μ), hσ_μ, add_comm (parity ν)] at htotal
  exact (Nat.even_add.mp htotal).mpr (Finset.even_sum _ fun k hk =>
    hg_even (σ k) k (hσ_nz k (Finset.mem_erase.mp hk).1))

private lemma graded_symm_factor_eq {A : Type*} [CommRing A] {p q : ℕ}
    (h : Even (p + q)) : wdvvSign (A := A) p q = (-1 : A) ^ p := by
  have he : Even (p * q + p) := by
    rw [show p * q + p = p * (q + 1) by ring, Nat.even_mul, Nat.even_add_one]
    by_cases hp : Even p <;> [exact .inl hp; exact .inr fun hq => hp ((Nat.even_add.mp h).mpr hq)]
  calc wdvvSign (A := A) p q = (-1 : A) ^ (p * q) * ((-1 : A) ^ p * (-1 : A) ^ p) := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul p), mul_one, wdvvSign_def]
    _ = (-1 : A) ^ p := by rw [← mul_assoc, ← pow_add, Even.neg_one_pow he, one_mul]

private lemma metric_eq_neg_one_pow_mul_transpose {B R : Type*} [CommRing R]
    (parity : B → ℕ) {g : Matrix B B R}
    (hg_symm : ∀ α β : B, g α β = wdvvSign (parity α) (parity β) * g β α)
    (hg_even : ∀ α β : B, g α β ≠ 0 → Even (parity α + parity β)) (α β : B) :
    g α β = (-1 : R) ^ (parity α) * g β α := by
  by_cases h0 : g α β = 0
  · have h0' : g β α = 0 := by
      have hmul := congrArg (wdvvSign (parity α) (parity β) * ·) (hg_symm α β)
      simpa [h0, ← mul_assoc] using hmul.symm
    rw [h0, h0', mul_zero]
  · rw [hg_symm α β, graded_symm_factor_eq (hg_even α β h0)]

/-- Graded symmetry of the inverse metric under parity conservation and graded symmetry of `g`. -/
theorem inv_metric_symm_of_parity {B R : Type*} [Fintype B] [DecidableEq B] [CommRing R]
    (parity : B → ℕ) {g : Matrix B B R}
    (hg_symm : ∀ α β : B, g α β = wdvvSign (parity α) (parity β) * g β α)
    (hg_even : ∀ α β : B, g α β ≠ 0 → Even (parity α + parity β))
    (hg_det : IsUnit g.det) (μ ν : B) :
    g⁻¹ μ ν = wdvvSign (parity μ) (parity ν) * g⁻¹ ν μ := by
  let D : Matrix B B R := Matrix.diagonal fun α => (-1 : R) ^ (parity α)
  have hDD : D * D = 1 := by
    ext α β; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
  have hg_eq : g = D * gᵀ := by
    ext α β; simp [D, metric_eq_neg_one_pow_mul_transpose parity hg_symm hg_even α β]
  have hinv_eq : g⁻¹ = g⁻¹ᵀ * D := by
    have hgt : g⁻¹ᵀ * gᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv g hg_det, Matrix.transpose_one]
    have h1 : (g⁻¹ᵀ * D) * g = 1 := by
      calc (g⁻¹ᵀ * D) * g = (g⁻¹ᵀ * D) * (D * gᵀ) := by rw [← hg_eq]
        _ = g⁻¹ᵀ * (D * D) * gᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDD, Matrix.mul_one, hgt]
    calc g⁻¹ = ((g⁻¹ᵀ * D) * g) * g⁻¹ := by rw [h1, Matrix.one_mul]
      _ = g⁻¹ᵀ * D := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv g hg_det, Matrix.mul_one]
  have hentry : g⁻¹ μ ν = g⁻¹ ν μ * (-1 : R) ^ (parity ν) := by
    simpa [D, Matrix.mul_diagonal, Matrix.transpose_apply] using congrFun (congrFun hinv_eq μ) ν
  by_cases h0 : g⁻¹ ν μ = 0
  · simp [hentry, h0]
  · rw [hentry, mul_comm,
      ← graded_symm_factor_eq (inv_metric_even_of_parity parity hg_even hg_det ν μ h0),
      wdvvSign_comm]

private lemma sum_bigQuantumStructureConst_mul_g {B R A : Type*} [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing A] [Algebra R A] (C : B → B → B → A) {g : Matrix B B R}
    (hg_det : IsUnit g.det) (α β γ : B) :
    ∑ ν : B, bigQuantumStructureConst C g α β ν * algebraMap R A (g ν γ) = C α β γ := by
  simp_rw [bigQuantumStructureConst_def, Finset.sum_mul]; rw [Finset.sum_comm]
  calc ∑ μ : B, ∑ ν : B, C α β μ * algebraMap R A (g⁻¹ μ ν) * algebraMap R A (g ν γ)
      = ∑ μ : B, C α β μ * algebraMap R A ((g⁻¹ * g) μ γ) := Finset.sum_congr rfl fun μ _ => by
        simp_rw [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, mul_assoc]
    _ = C α β γ := by rw [Matrix.nonsing_inv_mul g hg_det]; simp [Matrix.one_apply]

/-- Left nondegeneracy of `bigPoincarePairing g` when `IsUnit g.det`. -/
theorem bigPoincarePairing_eq_zero_left {B R A : Type*} [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing A] [Algebra R A] {g : Matrix B B R} (hg_det : IsUnit g.det)
    {u : B → A} (hu : ∀ v : B → A, bigPoincarePairing g u v = 0) : u = 0 := by
  ext ν
  have hj : ∀ β : B, ∑ α : B, u α * algebraMap R A (g α β) = 0 := fun β => by
    have h1 := hu (Pi.single β 1); rwa [bigPoincarePairing_single_right] at h1
  calc u ν = ∑ α : B, u α * algebraMap R A ((1 : Matrix B B R) α ν) := by simp [Matrix.one_apply]
    _ = ∑ α : B, u α * algebraMap R A ((g * g⁻¹) α ν) := by rw [Matrix.mul_nonsing_inv g hg_det]
    _ = ∑ β : B, (∑ α : B, u α * algebraMap R A (g α β)) * algebraMap R A (g⁻¹ β ν) := by
        simp_rw [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hj]

/-- Right nondegeneracy of `bigPoincarePairing g` when `IsUnit g.det`. -/
theorem bigPoincarePairing_eq_zero_right {B R A : Type*} [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing A] [Algebra R A] {g : Matrix B B R} (hg_det : IsUnit g.det)
    {v : B → A} (hv : ∀ u : B → A, bigPoincarePairing g u v = 0) : v = 0 := by
  ext μ
  have hi : ∀ α : B, ∑ β : B, v β * algebraMap R A (g α β) = 0 := fun α => by
    have h1 := hv (Pi.single α 1); rwa [bigPoincarePairing_single_left] at h1
  calc v μ = ∑ β : B, v β * algebraMap R A ((1 : Matrix B B R) μ β) := by simp [Matrix.one_apply]
    _ = ∑ β : B, v β * algebraMap R A ((g⁻¹ * g) μ β) := by rw [Matrix.nonsing_inv_mul g hg_det]
    _ = ∑ α : B, algebraMap R A (g⁻¹ μ α) * (∑ β : B, v β * algebraMap R A (g α β)) := by
        simp_rw [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hi]

private lemma eq_of_forall_bigPoincarePairing_single_right {B R A : Type*} [Fintype B]
    [DecidableEq B] [CommRing R] [CommRing A] [Algebra R A] {g : Matrix B B R}
    (hg_det : IsUnit g.det) {x y : B → A}
    (h : ∀ δ : B, bigPoincarePairing g x (Pi.single δ 1) =
      bigPoincarePairing g y (Pi.single δ 1)) : x = y := by
  refine sub_eq_zero.mp (bigPoincarePairing_eq_zero_left hg_det fun v => ?_)
  rw [pi_eq_sum_single v, map_sum]
  exact Finset.sum_eq_zero fun δ _ => by
    rw [map_smul, map_sub, LinearMap.sub_apply, h δ, sub_self, smul_zero]

/-- Pairing `e_α ⋆ e_β` against `e_γ` under `bigPoincarePairing g` recovers `C α β γ`. -/
theorem bigPoincarePairing_bigQuantumProduct_single {B R A : Type*} [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing A] [Algebra R A] (C : B → B → B → A) {g : Matrix B B R}
    (hg_det : IsUnit g.det) (α β γ : B) :
    bigPoincarePairing g (bigQuantumProduct C g (Pi.single α 1) (Pi.single β 1))
      (Pi.single γ 1) = C α β γ := by
  rw [bigPoincarePairing_single_right, bigQuantumProduct_single_single]
  exact sum_bigQuantumStructureConst_mul_g C hg_det α β γ

private lemma C_cyclic_parity_sign {B A : Type*} [CommRing A] (parity : B → ℕ)
    {C : B → B → B → A}
    (hC_left : ∀ α β γ : B, C α β γ = wdvvSign (parity α) (parity β) * C β α γ)
    (hC_right : ∀ α β γ : B, C α β γ = wdvvSign (parity β) (parity γ) * C α γ β)
    (hC_even : ∀ α β γ : B, C α β γ ≠ 0 → Even (parity α + parity β + parity γ))
    (α β γ : B) : C α β γ = (-1 : A) ^ (parity α) * C β γ α := by
  have hrot : C α β γ = wdvvSign (parity α) (parity β + parity γ) * C β γ α := by
    rw [hC_left α β γ, hC_right β α γ, wdvvSign_add_right, mul_assoc]
  by_cases h0 : C β γ α = 0
  · simp [hrot, h0]
  · have he : Even ((parity β + parity γ) + parity α) := by
      simpa [add_assoc] using hC_even β γ α h0
    rw [hrot, wdvvSign_eq_of_even_add_right (parity α) he,
      graded_symm_factor_eq (by rw [← two_mul]; exact even_two_mul _)]

/-- Frobenius invariance of `bigPoincarePairing g` with respect to `bigQuantumProduct C g` in the
graded setting: $\langle u \star v, w \rangle_g = \langle u, v \star w \rangle_g$. -/
theorem bigPoincarePairing_bigQuantumProduct_assoc {B R A : Type*} [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing A] [Algebra R A] (parity : B → ℕ) (C : B → B → B → A)
    {g : Matrix B B R}
    (hC_left : ∀ α β γ : B, C α β γ = wdvvSign (parity α) (parity β) * C β α γ)
    (hC_right : ∀ α β γ : B, C α β γ = wdvvSign (parity β) (parity γ) * C α γ β)
    (hC_even : ∀ α β γ : B, C α β γ ≠ 0 → Even (parity α + parity β + parity γ))
    (hg_symm : ∀ α β : B, g α β = wdvvSign (parity α) (parity β) * g β α)
    (hg_even : ∀ α β : B, g α β ≠ 0 → Even (parity α + parity β))
    (hg_det : IsUnit g.det) (u v w : B → A) :
    bigPoincarePairing g (bigQuantumProduct C g u v) w =
      bigPoincarePairing g u (bigQuantumProduct C g v w) := by
  refine trilinear_eq_of_single (bigQuantumProduct C g) (bigPoincarePairing g)
    (fun α β γ => ?_) u v w
  rw [bigPoincarePairing_bigQuantumProduct_single C hg_det α β γ,
    bigPoincarePairing_single_left, bigQuantumProduct_single_single,
    C_cyclic_parity_sign parity hC_left hC_right hC_even α β γ,
    ← sum_bigQuantumStructureConst_mul_g C hg_det β γ α, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hmap : algebraMap R A (g α ν) = (-1 : A) ^ (parity α) * algebraMap R A (g ν α) := by
    rw [metric_eq_neg_one_pow_mul_transpose parity hg_symm hg_even α ν, map_mul, map_pow,
      map_neg, map_one]
  rw [hmap]; ring

private lemma bigPoincarePairing_bigQuantumProduct_triple_single {B R A : Type*} [Fintype B]
    [DecidableEq B] [CommRing R] [CommRing A] [Algebra R A] (C : B → B → B → A)
    {g : Matrix B B R} (hg_det : IsUnit g.det) (α β γ δ : B) :
    bigPoincarePairing g (bigQuantumProduct C g
        (bigQuantumProduct C g (Pi.single α 1) (Pi.single β 1)) (Pi.single γ 1))
        (Pi.single δ 1) = ∑ μ : B, ∑ ν : B, C α β μ * algebraMap R A (g⁻¹ μ ν) * C ν γ δ := by
  rw [bigQuantumProduct_single_single,
    pi_eq_sum_single (fun ν => bigQuantumStructureConst C g α β ν),
    map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    bigPoincarePairing_bigQuantumProduct_single C hg_det ν γ δ,
    bigQuantumStructureConst_def, Finset.sum_mul]

private lemma bigQuantumStructureConst_even_of_parity {B R A : Type*} [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing A] [Algebra R A] (parity : B → ℕ) {C : B → B → B → A}
    {g : Matrix B B R}
    (hC_even : ∀ α β γ : B, C α β γ ≠ 0 → Even (parity α + parity β + parity γ))
    (hg_even : ∀ α β : B, g α β ≠ 0 → Even (parity α + parity β))
    (hg_det : IsUnit g.det) (β γ ν : B) (hnz : bigQuantumStructureConst C g β γ ν ≠ 0) :
    Even (parity β + parity γ + parity ν) := by
  rw [bigQuantumStructureConst_def] at hnz
  obtain ⟨μ, -, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hsum := (hC_even β γ μ (left_ne_zero_of_mul hμ)).add
    (inv_metric_even_of_parity parity hg_even hg_det μ ν fun h0 =>
      right_ne_zero_of_mul hμ (by rw [h0, map_zero]))
  rw [show parity β + parity γ + parity μ + (parity μ + parity ν) =
      (parity β + parity γ + parity ν) + 2 * parity μ by ring] at hsum
  exact (Nat.even_add.mp hsum).mpr (even_two_mul _)

/-- **Graded WDVV Associativity Equivalence**: under graded symmetry, parity conservation, and
unit `g.det`, WDVV holds iff `bigQuantumProduct C g` is associative. -/
theorem wdvv_iff_bigQuantumProduct_associative {B R A : Type*} [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing A] [Algebra R A]
    (parity : B → ℕ) (C : B → B → B → A) (g : Matrix B B R)
    (hC_left : ∀ α β γ : B, C α β γ = wdvvSign (parity α) (parity β) * C β α γ)
    (hC_right : ∀ α β γ : B, C α β γ = wdvvSign (parity β) (parity γ) * C α γ β)
    (hC_even : ∀ α β γ : B, C α β γ ≠ 0 → Even (parity α + parity β + parity γ))
    (hg_symm : ∀ α β : B, g α β = wdvvSign (parity α) (parity β) * g β α)
    (hg_even : ∀ α β : B, g α β ≠ 0 → Even (parity α + parity β))
    (hg_det : IsUnit g.det) :
    SatisfiesWDVVEquation parity C g ↔
      ∀ u v w : B → A,
        bigQuantumProduct C g (bigQuantumProduct C g u v) w =
          bigQuantumProduct C g u (bigQuantumProduct C g v w) := by
  have hFrob := bigPoincarePairing_bigQuantumProduct_assoc parity C hC_left hC_right hC_even
    hg_symm hg_even hg_det
  rw [satisfiesWDVVEquation_iff]
  constructor
  · intro hwdvv u v w
    refine trilinear_eq_of_single (bigQuantumProduct C g) (bigQuantumProduct C g)
      (fun α β γ => ?_) u v w
    refine eq_of_forall_bigPoincarePairing_single_right hg_det fun δ => ?_
    have hrhs : bigPoincarePairing g (bigQuantumProduct C g (Pi.single α 1)
          (bigQuantumProduct C g (Pi.single β 1) (Pi.single γ 1))) (Pi.single δ 1) =
        wdvvSign (parity α) (parity β + parity γ) *
          ∑ μ : B, ∑ ν : B, C β γ μ * algebraMap R A (g⁻¹ μ ν) * C ν α δ := by
      rw [hFrob, bigQuantumProduct_single_single,
        pi_eq_sum_single (fun ν => bigQuantumStructureConst C g β γ ν),
        map_sum, LinearMap.sum_apply, map_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, ← hFrob,
        bigPoincarePairing_bigQuantumProduct_single C hg_det α ν δ,
        ← Finset.sum_mul, ← bigQuantumStructureConst_def]
      by_cases h0 : bigQuantumStructureConst C g β γ ν = 0
      · simp [h0]
      · have he := bigQuantumStructureConst_even_of_parity parity hC_even hg_even hg_det β γ ν h0
        rw [← wdvvSign_eq_of_even_add_right (parity α) (by simpa [add_comm, add_assoc] using he),
          hC_left α ν δ]; ring
    have hlhs : ∑ μ : B, ∑ ν : B, C α β μ * algebraMap R A (g⁻¹ μ ν) * C ν γ δ =
        wdvvSign (parity α) (parity β) *
          ∑ μ : B, ∑ ν : B, C β α μ * algebraMap R A (g⁻¹ μ ν) * C ν γ δ := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        rw [hC_left α β μ]; ring
    rw [bigPoincarePairing_bigQuantumProduct_triple_single C hg_det α β γ δ, hrhs, hwdvv β γ α δ,
      hlhs, wdvvSign_add_right, wdvvSign_comm (parity γ) (parity α), ← mul_assoc,
      mul_assoc (wdvvSign (A := A) (parity α) (parity β)), wdvvSign_mul_self, mul_one]
  · intro hassoc α β γ δ
    have hpair : bigPoincarePairing g (bigQuantumProduct C g (bigQuantumProduct C g
          (Pi.single α 1) (Pi.single β 1)) (Pi.single γ 1)) (Pi.single δ 1) =
        wdvvSign (parity β) (parity γ) * bigPoincarePairing g (bigQuantumProduct C g
          (bigQuantumProduct C g (Pi.single α 1) (Pi.single γ 1)) (Pi.single β 1))
          (Pi.single δ 1) := by
      rw [hassoc (Pi.single α 1) (Pi.single β 1) (Pi.single γ 1),
        bigQuantumProduct_single_comm hC_left g β γ, map_smul,
        ← hassoc (Pi.single α 1) (Pi.single γ 1) (Pi.single β 1),
        map_smul, LinearMap.smul_apply, smul_eq_mul]
    rwa [bigPoincarePairing_bigQuantumProduct_triple_single C hg_det α β γ δ,
      bigPoincarePairing_bigQuantumProduct_triple_single C hg_det α γ β δ] at hpair

/-- Specialization of `wdvv_iff_bigQuantumProduct_associative` to an even formal prepotential. -/
theorem wdvv_prepotential_iff_bigQuantumProduct_associative {B R : Type*} [Fintype B]
    [DecidableEq B] [CommRing R] (Φ : MvPowerSeries B R) {g : Matrix B B R}
    (hg_symm : g.IsSymm) (hg_det : IsUnit g.det) :
    SatisfiesWDVVEquation (fun _ => 0) (prepotentialThirdDeriv Φ) g ↔
      ∀ u v w : B → MvPowerSeries B R, bigQuantumProduct (prepotentialThirdDeriv Φ) g
          (bigQuantumProduct (prepotentialThirdDeriv Φ) g u v) w =
        bigQuantumProduct (prepotentialThirdDeriv Φ) g u
          (bigQuantumProduct (prepotentialThirdDeriv Φ) g v w) :=
  wdvv_iff_bigQuantumProduct_associative (fun _ => 0) (prepotentialThirdDeriv Φ) g
    (fun α β γ => by simp [prepotentialThirdDeriv_comm_left])
    (fun α β γ => by simp [prepotentialThirdDeriv_comm_right]) (fun _ _ _ _ => Even.zero)
    (fun α β => by simpa [Matrix.transpose_apply] using congrFun (congrFun hg_symm β) α)
    (fun _ _ _ => Even.zero) hg_det

end GradedInverseAndFrobenius

/-! ### 2. Dubrovin–Givental Meromorphic Pencil Connection and Flatness -/

section DubrovinConnection

variable {B R : Type*} [Fintype B] [DecidableEq B] [CommRing R]

/-- Left multiplication operator $v \mapsto \partial_\alpha \star v$ on `B → A`. -/
noncomputable def bigQuantumMulOp {A : Type*} [CommRing A] [Algebra R A]
    (C : B → B → B → A) (g : Matrix B B R) (α : B) : (B → A) →ₗ[A] (B → A) :=
  bigQuantumProduct C g (Pi.single α 1)

/-- Definitional formula for `bigQuantumMulOp`. -/
theorem bigQuantumMulOp_def {A : Type*} [CommRing A] [Algebra R A]
    (C : B → B → B → A) (g : Matrix B B R) (α : B) (v : B → A) :
    bigQuantumMulOp C g α v = bigQuantumProduct C g (Pi.single α 1) v := by rfl

/-- Coordinate expansion of `bigQuantumMulOp C g α v`. -/
@[simp, grind =] theorem bigQuantumMulOp_apply {A : Type*} [CommRing A] [Algebra R A]
    (C : B → B → B → A) (g : Matrix B B R) (α : B) (v : B → A) (ν : B) :
    bigQuantumMulOp C g α v ν = ∑ γ : B, v γ * bigQuantumStructureConst C g α γ ν := by
  rw [bigQuantumMulOp_def, bigQuantumProduct_apply]; simp [Pi.single_apply]

/-- Dubrovin pencil connection $\nabla^z_\alpha v = \partial_\alpha v + z^{-1} L_\alpha v$. -/
noncomputable def dubrovinPencilConnection (C : B → B → B → MvPowerSeries B R)
    (g : Matrix B B R) (z : Rˣ) (α : B) (v : B → MvPowerSeries B R) : B → MvPowerSeries B R :=
  (fun ν => MvPowerSeries.pderiv α (v ν)) +
    (MvPowerSeries.C ((z⁻¹ : Rˣ) : R) : MvPowerSeries B R) • bigQuantumMulOp C g α v

/-- Definitional formula for `dubrovinPencilConnection`. -/
theorem dubrovinPencilConnection_def (C : B → B → B → MvPowerSeries B R)
    (g : Matrix B B R) (z : Rˣ) (α : B) (v : B → MvPowerSeries B R) :
    dubrovinPencilConnection C g z α v = (fun ν => MvPowerSeries.pderiv α (v ν)) +
      (MvPowerSeries.C ((z⁻¹ : Rˣ) : R) : MvPowerSeries B R) • bigQuantumMulOp C g α v := by rfl

/-- Coordinate expansion of `dubrovinPencilConnection`. -/
@[simp] theorem dubrovinPencilConnection_apply (C : B → B → B → MvPowerSeries B R)
    (g : Matrix B B R) (z : Rˣ) (α : B) (v : B → MvPowerSeries B R) (ν : B) :
    dubrovinPencilConnection C g z α v ν = MvPowerSeries.pderiv α (v ν) +
      MvPowerSeries.C ((z⁻¹ : Rˣ) : R) * bigQuantumMulOp C g α v ν := by
  simp [dubrovinPencilConnection_def]

/-- Curvature commutator $[\nabla^z_\alpha, \nabla^z_\beta] v$ of `dubrovinPencilConnection`. -/
noncomputable def dubrovinCurvature (C : B → B → B → MvPowerSeries B R)
    (g : Matrix B B R) (z : Rˣ) (α β : B) (v : B → MvPowerSeries B R) : B → MvPowerSeries B R :=
  dubrovinPencilConnection C g z α (dubrovinPencilConnection C g z β v) -
    dubrovinPencilConnection C g z β (dubrovinPencilConnection C g z α v)

/-- Definitional formula for `dubrovinCurvature`. -/
theorem dubrovinCurvature_def (C : B → B → B → MvPowerSeries B R) (g : Matrix B B R) (z : Rˣ)
    (α β : B) (v : B → MvPowerSeries B R) : dubrovinCurvature C g z α β v =
    dubrovinPencilConnection C g z α (dubrovinPencilConnection C g z β v) -
      dubrovinPencilConnection C g z β (dubrovinPencilConnection C g z α v) := by rfl

/-- Potentiality defect $P_{\alpha \beta}(v)_\nu = \sum_\gamma v_\gamma
(\partial_\alpha C_{\beta \gamma}^\nu - \partial_\beta C_{\alpha \gamma}^\nu)$. -/
noncomputable def potentialityDefect (C : B → B → B → MvPowerSeries B R)
    (g : Matrix B B R) (α β : B) (v : B → MvPowerSeries B R) : B → MvPowerSeries B R :=
  fun ν => ∑ γ : B, v γ * (MvPowerSeries.pderiv α (bigQuantumStructureConst C g β γ ν) -
    MvPowerSeries.pderiv β (bigQuantumStructureConst C g α γ ν))

/-- Coordinate expansion of `potentialityDefect`. -/
theorem potentialityDefect_apply (C : B → B → B → MvPowerSeries B R)
    (g : Matrix B B R) (α β : B) (v : B → MvPowerSeries B R) (ν : B) :
    potentialityDefect C g α β v ν = ∑ γ : B, v γ *
      (MvPowerSeries.pderiv α (bigQuantumStructureConst C g β γ ν) -
        MvPowerSeries.pderiv β (bigQuantumStructureConst C g α γ ν)) := by rfl

/-- Evaluating `potentialityDefect` on a basis vector `Pi.single γ 1`. -/
@[simp] theorem potentialityDefect_single (C : B → B → B → MvPowerSeries B R) (g : Matrix B B R)
    (α β γ ν : B) : potentialityDefect C g α β (Pi.single γ 1) ν =
    MvPowerSeries.pderiv α (bigQuantumStructureConst C g β γ ν) -
      MvPowerSeries.pderiv β (bigQuantumStructureConst C g α γ ν) := by
  simp [potentialityDefect_apply, Pi.single_apply]

/-- For a prepotential tensor `C = prepotentialThirdDeriv Φ`, `potentialityDefect` vanishes. -/
@[simp] theorem potentialityDefect_prepotential_eq_zero (Φ : MvPowerSeries B R)
    (g : Matrix B B R) (α β : B) (v : B → MvPowerSeries B R) :
    potentialityDefect (prepotentialThirdDeriv Φ) g α β v = 0 := by
  refine funext fun ν => Finset.sum_eq_zero fun γ _ => ?_
  have hp : MvPowerSeries.pderiv α (bigQuantumStructureConst (prepotentialThirdDeriv Φ) g β γ ν) =
      MvPowerSeries.pderiv β (bigQuantumStructureConst (prepotentialThirdDeriv Φ) g α γ ν) := by
    simp only [bigQuantumStructureConst_def, map_sum, algebraMap_mvPowerSeries_eq_C,
      Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_C, mul_zero]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [prepotentialThirdDeriv_def, prepotentialThirdDeriv_def, MvPowerSeries.pderiv_comm α β]
  rw [hp, sub_self, mul_zero]

/-- Commutator $[L_\alpha, L_\beta] v = L_\alpha(L_\beta v) - L_\beta(L_\alpha v)$. -/
noncomputable def quantumCommutator {A : Type*} [CommRing A] [Algebra R A]
    (C : B → B → B → A) (g : Matrix B B R) (α β : B) (v : B → A) : B → A :=
  bigQuantumMulOp C g α (bigQuantumMulOp C g β v) -
    bigQuantumMulOp C g β (bigQuantumMulOp C g α v)

/-- Coordinate expansion of `quantumCommutator`. -/
@[simp] theorem quantumCommutator_apply {A : Type*} [CommRing A] [Algebra R A] (C : B → B → B → A)
    (g : Matrix B B R) (α β : B) (v : B → A) (ν : B) : quantumCommutator C g α β v ν =
    bigQuantumMulOp C g α (bigQuantumMulOp C g β v) ν -
      bigQuantumMulOp C g β (bigQuantumMulOp C g α v) ν := by rfl

private lemma pderiv_bigQuantumMulOp (C : B → B → B → MvPowerSeries B R) (g : Matrix B B R)
    (α β : B) (v : B → MvPowerSeries B R) (ν : B) :
    MvPowerSeries.pderiv α (bigQuantumMulOp C g β v ν) =
      bigQuantumMulOp C g β (fun ρ => MvPowerSeries.pderiv α (v ρ)) ν +
        ∑ γ : B, v γ * MvPowerSeries.pderiv α (bigQuantumStructureConst C g β γ ν) := by
  simp only [bigQuantumMulOp_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Spectral Decomposition of the Dubrovin Curvature**:
$[\nabla^z_\alpha, \nabla^z_\beta] v = z^{-1} P_{\alpha\beta}(v) + z^{-2} [L_\alpha, L_\beta] v$. -/
theorem dubrovinCurvature_eq_spectral_sum (C : B → B → B → MvPowerSeries B R)
    (g : Matrix B B R) (z : Rˣ) (α β : B) (v : B → MvPowerSeries B R) :
    dubrovinCurvature C g z α β v =
      (MvPowerSeries.C ((z⁻¹ : Rˣ) : R) : MvPowerSeries B R) • potentialityDefect C g α β v +
        (MvPowerSeries.C (((z⁻¹ : Rˣ) : R) ^ 2) : MvPowerSeries B R) •
          quantumCommutator C g α β v := by
  refine funext fun ν => ?_
  have hcomp (x y : B) :
      dubrovinPencilConnection C g z x (dubrovinPencilConnection C g z y v) ν =
        MvPowerSeries.pderiv x (MvPowerSeries.pderiv y (v ν)) +
          MvPowerSeries.C ((z⁻¹ : Rˣ) : R) *
            (bigQuantumMulOp C g x (fun ρ => MvPowerSeries.pderiv y (v ρ)) ν +
              bigQuantumMulOp C g y (fun ρ => MvPowerSeries.pderiv x (v ρ)) ν +
              ∑ γ : B, v γ * MvPowerSeries.pderiv x (bigQuantumStructureConst C g y γ ν)) +
          MvPowerSeries.C (((z⁻¹ : Rˣ) : R) ^ 2) *
            bigQuantumMulOp C g x (bigQuantumMulOp C g y v) ν := by
    rw [dubrovinPencilConnection_apply, dubrovinPencilConnection_apply, map_add,
      dubrovinPencilConnection_def, map_add, map_smul, Derivation.leibniz, pderiv_bigQuantumMulOp]
    simp only [smul_eq_mul, MvPowerSeries.pderiv_C, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      map_pow]; ring
  rw [dubrovinCurvature_def, Pi.sub_apply, hcomp α β, hcomp β α, MvPowerSeries.pderiv_comm α β]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, potentialityDefect_apply,
    quantumCommutator_apply, mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]; ring

private lemma potentiality_eq_of_structureConst_eq (C : B → B → B → MvPowerSeries B R)
    {g : Matrix B B R} (hg_det : IsUnit g.det) (α β : B)
    (h : ∀ γ ν : B, MvPowerSeries.pderiv α (bigQuantumStructureConst C g β γ ν) =
      MvPowerSeries.pderiv β (bigQuantumStructureConst C g α γ ν)) :
    ∀ γ μ : B, MvPowerSeries.pderiv α (C β γ μ) = MvPowerSeries.pderiv β (C α γ μ) := by
  intro γ μ
  rw [← sum_bigQuantumStructureConst_mul_g C hg_det β γ μ,
    ← sum_bigQuantumStructureConst_mul_g C hg_det α γ μ, map_sum, map_sum]
  exact Finset.sum_congr rfl fun ν _ => by
    simp only [algebraMap_mvPowerSeries_eq_C, Derivation.leibniz, smul_eq_mul,
      MvPowerSeries.pderiv_C, mul_zero, h γ ν]

private lemma quantumCommutator_eq_zero_iff_wdvv (C : B → B → B → MvPowerSeries B R)
    {g : Matrix B B R} (hC_left : ∀ α β γ : B, C α β γ = C β α γ)
    (hC_right : ∀ α β γ : B, C α β γ = C α γ β)
    (hg_symm : g.IsSymm) (hg_det : IsUnit g.det) :
    (∀ (α β : B) (v : B → MvPowerSeries B R), quantumCommutator C g α β v = 0) ↔
      SatisfiesWDVVEquation (fun _ => 0) C g := by
  have hC_l' : ∀ α β γ : B, C α β γ = wdvvSign 0 0 * C β α γ := fun α β γ => by
    simpa using hC_left α β γ
  have hcomm : ∀ u v : B → MvPowerSeries B R,
      bigQuantumProduct C g u v = bigQuantumProduct C g v u :=
    bilinear_eq_of_single (L₁ := bigQuantumProduct C g) (L₂ := (bigQuantumProduct C g).flip)
      fun α β => by simpa [wdvvSign_zero_left] using bigQuantumProduct_single_comm hC_l' g α β
  rw [wdvv_iff_bigQuantumProduct_associative (fun _ => 0) C g hC_l'
    (fun α β γ => by simpa using hC_right α β γ) (fun _ _ _ _ => Even.zero)
    (fun α β => by simpa [Matrix.transpose_apply] using congrFun (congrFun hg_symm β) α)
    (fun _ _ _ => Even.zero) hg_det]
  constructor
  · intro hQ u v w
    refine trilinear_eq_of_single (bigQuantumProduct C g) (bigQuantumProduct C g)
      (fun α β γ => ?_) u v w
    have hq := sub_eq_zero.mp (hQ γ α (Pi.single β 1))
    simp_rw [bigQuantumMulOp_def] at hq
    rw [hcomm _ (Pi.single γ 1), hq, hcomm (Pi.single γ 1) (Pi.single β 1)]
  · intro hassoc α β v
    exact sub_eq_zero.mpr <| by
      simp_rw [bigQuantumMulOp_def]; rw [← hassoc, hcomm (Pi.single α 1) (Pi.single β 1), hassoc]

/-- **Dubrovin Pencil Flatness Equivalence**: for symmetric `C`, symmetric invertible `g`, and
unit `2`, $\nabla^z$ is flat for all $z$ iff `C` is locally potential and satisfies WDVV. -/
theorem dubrovinPencilConnection_flat_iff_wdvv (C : B → B → B → MvPowerSeries B R)
    (g : Matrix B B R) (hC_left : ∀ α β γ : B, C α β γ = C β α γ)
    (hC_right : ∀ α β γ : B, C α β γ = C α γ β)
    (hg_symm : g.IsSymm) (hg_det : IsUnit g.det) (h2 : IsUnit (2 : R)) :
    (∀ (z : Rˣ) (α β : B) (v : B → MvPowerSeries B R), dubrovinCurvature C g z α β v = 0) ↔
      (∀ α β γ μ : B, MvPowerSeries.pderiv α (C β γ μ) = MvPowerSeries.pderiv β (C α γ μ)) ∧
        SatisfiesWDVVEquation (fun _ => 0) C g := by
  constructor
  · intro hflat; obtain ⟨u2, hu2⟩ := h2
    have cancel2 (x : B → MvPowerSeries B R)
        (hx : (MvPowerSeries.C (2 : R) : MvPowerSeries B R) • x = 0) : x = 0 := by
      have hmul := congrArg ((MvPowerSeries.C ((u2⁻¹ : Rˣ) : R) : MvPowerSeries B R) • ·) hx
      rwa [smul_smul, ← map_mul, ← hu2, Units.inv_mul, map_one, one_smul, smul_zero] at hmul
    have hsep (α β : B) (v : B → MvPowerSeries B R) :
        potentialityDefect C g α β v = 0 ∧ quantumCommutator C g α β v = 0 := by
      have hpos := hflat 1 α β v; have hneg := hflat (-1) α β v
      rw [dubrovinCurvature_eq_spectral_sum] at hpos hneg
      simp only [inv_one, Units.val_one, one_pow, inv_neg, Units.val_neg, neg_sq,
        map_one, map_neg, one_smul] at hpos hneg
      have hPQ (ν : B) : (MvPowerSeries.C (2 : R) : MvPowerSeries B R) *
            potentialityDefect C g α β v ν = 0 ∧
          (MvPowerSeries.C (2 : R) : MvPowerSeries B R) *
            quantumCommutator C g α β v ν = 0 := by
        have h1 := congrFun hpos ν; have h2 := congrFun hneg ν
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, Pi.zero_apply] at h1 h2
        rw [show (MvPowerSeries.C (2 : R) : MvPowerSeries B R) = 2 from rfl]
        exact ⟨by linear_combination h1 - h2, by linear_combination h1 + h2⟩
      exact ⟨cancel2 _ (funext fun ν => (hPQ ν).1), cancel2 _ (funext fun ν => (hPQ ν).2)⟩
    refine ⟨fun α β => potentiality_eq_of_structureConst_eq C hg_det α β fun γ ν => ?_,
      (quantumCommutator_eq_zero_iff_wdvv C hC_left hC_right hg_symm hg_det).mp
        fun α β v => (hsep α β v).2⟩
    have h0 := congrFun (hsep α β (Pi.single γ 1)).1 ν
    rw [potentialityDefect_single, Pi.zero_apply] at h0; exact sub_eq_zero.mp h0
  · rintro ⟨hpot, hwdvv⟩ z α β v
    have hP : potentialityDefect C g α β v = 0 := by
      refine funext fun ν => Finset.sum_eq_zero fun γ _ => ?_
      have hs : MvPowerSeries.pderiv α (bigQuantumStructureConst C g β γ ν) =
          MvPowerSeries.pderiv β (bigQuantumStructureConst C g α γ ν) := by
        simp only [bigQuantumStructureConst_def, map_sum, algebraMap_mvPowerSeries_eq_C,
          Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_C, mul_zero]
        exact Finset.sum_congr rfl fun μ _ => by rw [hpot α β γ μ]
      rw [hs, sub_self, mul_zero]
    rw [dubrovinCurvature_eq_spectral_sum, hP,
      (quantumCommutator_eq_zero_iff_wdvv C hC_left hC_right hg_symm hg_det).mpr hwdvv α β v,
      smul_zero, smul_zero, add_zero]

/-- **Prepotential Dubrovin Flatness Equivalence** (no `IsUnit (2 : R)` required): flatness for
all `z : Rˣ` holds iff `Φ` satisfies `SatisfiesWDVVEquation`. -/
theorem dubrovinPencilConnection_prepotential_flat_iff_wdvv (Φ : MvPowerSeries B R)
    {g : Matrix B B R} (hg_symm : g.IsSymm) (hg_det : IsUnit g.det) :
    (∀ (z : Rˣ) (α β : B) (v : B → MvPowerSeries B R),
        dubrovinCurvature (prepotentialThirdDeriv Φ) g z α β v = 0) ↔
      SatisfiesWDVVEquation (fun _ => 0) (prepotentialThirdDeriv Φ) g := by
  have hQ_iff := quantumCommutator_eq_zero_iff_wdvv (prepotentialThirdDeriv Φ)
    (fun α β γ => prepotentialThirdDeriv_comm_left Φ α β γ)
    (fun α β γ => prepotentialThirdDeriv_comm_right Φ α β γ) hg_symm hg_det
  constructor
  · intro hflat; refine hQ_iff.mp fun α β v => ?_
    have h1 := hflat 1 α β v
    rw [dubrovinCurvature_eq_spectral_sum, potentialityDefect_prepotential_eq_zero] at h1
    simpa using h1
  · intro hwdvv z α β v
    rw [dubrovinCurvature_eq_spectral_sum, potentialityDefect_prepotential_eq_zero,
      hQ_iff.mpr hwdvv α β v, smul_zero, smul_zero, add_zero]

end DubrovinConnection

/-! ### 3. Euler Vector Field and Quasihomogeneity Calculus -/

section EulerVectorField

variable {B R : Type*} [Fintype B] [CommRing R]

/-- Formal Euler derivation
$E_{w, r}(F) = \sum_\alpha (w_\alpha t_\alpha + r_\alpha) \partial_\alpha F$. -/
noncomputable def eulerDeriv (w r : B → R) (F : MvPowerSeries B R) : MvPowerSeries B R :=
  ∑ α : B, (MvPowerSeries.C (w α) * MvPowerSeries.X α + MvPowerSeries.C (r α)) *
    MvPowerSeries.pderiv α F

/-- Definitional unfolding of `eulerDeriv`. -/
theorem eulerDeriv_def (w r : B → R) (F : MvPowerSeries B R) :
    eulerDeriv w r F = ∑ α : B, (MvPowerSeries.C (w α) * MvPowerSeries.X α +
      MvPowerSeries.C (r α)) * MvPowerSeries.pderiv α F := by rfl

/-- `eulerDeriv w r 0 = 0`. -/
@[simp] theorem eulerDeriv_zero (w r : B → R) :
    eulerDeriv w r (0 : MvPowerSeries B R) = 0 := by simp [eulerDeriv_def]

/-- `eulerDeriv w r` annihilates constant power series. -/
@[simp] theorem eulerDeriv_C (w r : B → R) (c : R) :
    eulerDeriv w r (MvPowerSeries.C c : MvPowerSeries B R) = 0 := by simp [eulerDeriv_def]

/-- Action of `eulerDeriv w r` on a coordinate indeterminate `X α`. -/
@[simp] theorem eulerDeriv_X (w r : B → R) (α : B) :
    eulerDeriv w r (MvPowerSeries.X α : MvPowerSeries B R) =
      MvPowerSeries.C (w α) * MvPowerSeries.X α + MvPowerSeries.C (r α) := by
  classical
  simp [eulerDeriv_def, MvPowerSeries.pderiv_X, Pi.single_apply]

/-- Additivity of `eulerDeriv`. -/
@[simp] theorem eulerDeriv_add (w r : B → R) (F G : MvPowerSeries B R) :
    eulerDeriv w r (F + G) = eulerDeriv w r F + eulerDeriv w r G := by
  simp only [eulerDeriv_def, map_add, mul_add, Finset.sum_add_distrib]

/-- Negation compatibility of `eulerDeriv`. -/
@[simp] theorem eulerDeriv_neg (w r : B → R) (F : MvPowerSeries B R) :
    eulerDeriv w r (-F) = -eulerDeriv w r F := by simp [eulerDeriv_def]

/-- Subtraction compatibility of `eulerDeriv`. -/
@[simp] theorem eulerDeriv_sub (w r : B → R) (F G : MvPowerSeries B R) :
    eulerDeriv w r (F - G) = eulerDeriv w r F - eulerDeriv w r G := by
  simp only [eulerDeriv_def, map_sub, mul_sub, Finset.sum_sub_distrib]

/-- Finite-sum linearity of `eulerDeriv`. -/
theorem eulerDeriv_sum {ι : Type*} (w r : B → R) (s : Finset ι) (f : ι → MvPowerSeries B R) :
    eulerDeriv w r (∑ i ∈ s, f i) = ∑ i ∈ s, eulerDeriv w r (f i) := by
  simp only [eulerDeriv_def, map_sum, Finset.mul_sum]; exact Finset.sum_comm

/-- Leibniz product rule for `eulerDeriv`. -/
theorem eulerDeriv_mul (w r : B → R) (F G : MvPowerSeries B R) :
    eulerDeriv w r (F * G) = F * eulerDeriv w r G + G * eulerDeriv w r F := by
  simp only [eulerDeriv_def, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- Constant scalar homogeneity of `eulerDeriv`. -/
@[simp] theorem eulerDeriv_C_mul (w r : B → R) (c : R) (F : MvPowerSeries B R) :
    eulerDeriv w r (MvPowerSeries.C c * F) = MvPowerSeries.C c * eulerDeriv w r F := by
  rw [eulerDeriv_mul, eulerDeriv_C, mul_zero, add_zero]

/-- Commutator $[E_{w, r}, \partial_\alpha] F = - w_\alpha \partial_\alpha F$. -/
theorem eulerDeriv_pderiv (w r : B → R) (α : B) (F : MvPowerSeries B R) :
    eulerDeriv w r (MvPowerSeries.pderiv α F) =
      MvPowerSeries.pderiv α (eulerDeriv w r F) -
        MvPowerSeries.C (w α) * MvPowerSeries.pderiv α F := by
  classical
  have hsum : MvPowerSeries.pderiv α (eulerDeriv w r F) =
      MvPowerSeries.C (w α) * MvPowerSeries.pderiv α F +
        eulerDeriv w r (MvPowerSeries.pderiv α F) := by
    rw [eulerDeriv_def, eulerDeriv_def, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, MvPowerSeries.pderiv_C,
      mul_zero, add_zero, Finset.sum_add_distrib]
    have h1 : (∑ β : B, MvPowerSeries.pderiv β F *
          (MvPowerSeries.C (w β) * MvPowerSeries.pderiv α (MvPowerSeries.X β))) =
        MvPowerSeries.C (w α) * MvPowerSeries.pderiv α F := by
      simp [MvPowerSeries.pderiv_X, Pi.single_apply, mul_comm]
    rw [add_comm, h1]; congr 1
    exact Finset.sum_congr rfl fun β _ => by rw [MvPowerSeries.pderiv_comm α β]
  linear_combination -hsum

/-- Quasihomogeneity of `Φ` with weights `w`, shifts `r`, and conformal charge `d_E`:
$E_{w, r}(C_{\alpha\beta\gamma}(\Phi)) =
(d_E - w_\alpha - w_\beta - w_\gamma) C_{\alpha\beta\gamma}(\Phi)$. -/
@[expose] def IsQuasihomogeneousPotential (w r : B → R) (d_E : R)
    (Φ : MvPowerSeries B R) : Prop :=
  ∀ α β γ : B, eulerDeriv w r (prepotentialThirdDeriv Φ α β γ) =
    MvPowerSeries.C (d_E - w α - w β - w γ) * prepotentialThirdDeriv Φ α β γ

/-- Equational unfolding of `IsQuasihomogeneousPotential`. -/
@[grind =] theorem isQuasihomogeneousPotential_iff (w r : B → R) (d_E : R)
    (Φ : MvPowerSeries B R) :
    IsQuasihomogeneousPotential w r d_E Φ ↔ ∀ α β γ : B,
      eulerDeriv w r (prepotentialThirdDeriv Φ α β γ) =
        MvPowerSeries.C (d_E - w α - w β - w γ) * prepotentialThirdDeriv Φ α β γ := Iff.rfl

/-- If $E_{w, r}(\Phi) = d_E \Phi + Q$ and all third derivatives of `Q` vanish, then `Φ` is
quasihomogeneous of weight `d_E`. -/
theorem isQuasihomogeneousPotential_of_eulerDeriv_add_quad {w r : B → R} {d_E : R}
    {Φ Q : MvPowerSeries B R} (hΦ : eulerDeriv w r Φ = MvPowerSeries.C d_E * Φ + Q)
    (hQ : ∀ α β γ : B, prepotentialThirdDeriv Q α β γ = 0) :
    IsQuasihomogeneousPotential w r d_E Φ := by
  have hstep (c : R) (G H : MvPowerSeries B R) (δ : B)
      (hG : eulerDeriv w r G = MvPowerSeries.C c * G + H) :
      eulerDeriv w r (MvPowerSeries.pderiv δ G) =
        MvPowerSeries.C (c - w δ) * MvPowerSeries.pderiv δ G + MvPowerSeries.pderiv δ H := by
    rw [eulerDeriv_pderiv, hG, map_add]
    simp only [Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_C, mul_zero,
      map_sub, sub_mul]; ring
  intro α β γ
  have h3 := hstep (d_E - w γ - w β) _ _ α (hstep (d_E - w γ) _ _ β (hstep d_E Φ Q γ hΦ))
  rw [prepotentialThirdDeriv_def, h3, show MvPowerSeries.pderiv α (MvPowerSeries.pderiv β
    (MvPowerSeries.pderiv γ Q)) = prepotentialThirdDeriv Q α β γ from rfl, hQ, add_zero,
    show d_E - w γ - w β - w α = d_E - w α - w β - w γ by ring]

/-- Conservation of additive Euler weights under matrix inversion. -/
theorem inv_metric_weight_of_hom [DecidableEq B] (w : B → R) (c_g : R) {g : Matrix B B R}
    (hg_hom : ∀ α β : B, g α β ≠ 0 → w α + w β = c_g) (hg_det : IsUnit g.det)
    (μ ν : B) (hμν : g⁻¹ μ ν ≠ 0) : w μ + w ν = c_g := by
  have hnt : Nontrivial R := ⟨⟨g⁻¹ μ ν, 0, hμν⟩⟩
  have hdet_ne : g.det ≠ 0 := hg_det.ne_zero; rw [Matrix.det_apply] at hdet_ne
  obtain ⟨τ, -, hτ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet_ne
  have hτ_all : ∀ k : B, g (τ k) k ≠ 0 := fun k hk => hτ_ne <| by
    rw [Finset.prod_eq_zero (f := fun i => g (τ i) i) (Finset.mem_univ k) hk, smul_zero]
  obtain ⟨σ, hσ_μ, hσ_nz⟩ := adjugate_perm_witness hg_det hμν
  have hsum_eq : ∑ k : B, (w (σ k) + w k) = ∑ k : B, (w (τ k) + w k) := by
    simp only [Finset.sum_add_distrib, Equiv.sum_comp σ w, Equiv.sum_comp τ w]
  have hτ_sum : ∑ k : B, (w (τ k) + w k) = (Fintype.card B : R) * c_g :=
    (Finset.sum_congr rfl fun k _ => hg_hom (τ k) k (hτ_all k)).trans (by simp)
  have hσ_sum : ∑ k : B, (w (σ k) + w k) =
      (w ν + w μ) + (((Finset.univ : Finset B).erase μ).card : R) * c_g := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => w (σ k) + w k) (Finset.mem_univ μ), hσ_μ]
    congr 1; exact (Finset.sum_congr rfl fun k hk =>
      hg_hom (σ k) k (hσ_nz k (Finset.mem_erase.mp hk).1)).trans (by simp)
  have hcard : (((Finset.univ : Finset B).erase μ).card : R) + 1 = (Fintype.card B : R) := by
    simpa using congrArg (Nat.cast : ℕ → R) (Finset.card_erase_add_one (Finset.mem_univ μ))
  rw [hσ_sum, hτ_sum, ← hcard] at hsum_eq; linear_combination hsum_eq

/-- **Quasihomogeneity of Big Quantum Structure Constants**:
$E_{w, r}(C_{\alpha \beta}^\nu) = (d_E - c_g - w_\alpha - w_\beta + w_\nu) C_{\alpha \beta}^\nu$. -/
theorem eulerDeriv_bigQuantumStructureConst [DecidableEq B] {w r : B → R} {d_E c_g : R}
    {Φ : MvPowerSeries B R} {g : Matrix B B R} (hΦ : IsQuasihomogeneousPotential w r d_E Φ)
    (hg_hom : ∀ μ ν : B, g μ ν ≠ 0 → w μ + w ν = c_g) (hg_det : IsUnit g.det) (α β ν : B) :
    eulerDeriv w r (bigQuantumStructureConst (prepotentialThirdDeriv Φ) g α β ν) =
      MvPowerSeries.C (d_E - c_g - w α - w β + w ν) *
        bigQuantumStructureConst (prepotentialThirdDeriv Φ) g α β ν := by
  simp only [bigQuantumStructureConst_def, eulerDeriv_sum, algebraMap_mvPowerSeries_eq_C,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [eulerDeriv_mul, eulerDeriv_C, mul_zero, zero_add, hΦ α β μ]
  by_cases h0 : g⁻¹ μ ν = 0
  · simp [h0]
  · have hμν := inv_metric_weight_of_hom w c_g hg_hom hg_det μ ν h0
    rw [show d_E - w α - w β - w μ = d_E - c_g - w α - w β + w ν by linear_combination -hμν]; ring

end EulerVectorField

/-! ### 4. Kontsevich Recursion on $\mathbb{P}^2$, Super-Graded $T^2$, and Sharpness Witnesses -/

section P2Kontsevich

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Equivalence between `SatisfiesWDVVEquation` for $\Phi_F$ on $\mathbb{P}^2$ and Kontsevich's
PDE `kontsevichWDVVOp F = 0`. -/
theorem p2Prepotential_satisfiesWDVVEquation_iff (F : MvPowerSeries (Fin 2) R) :
    SatisfiesWDVVEquation (fun _ => 0) (prepotentialThirdDeriv (AlgebraicGeometry.p2Prepotential F))
        (AlgebraicGeometry.p2PoincareMetric R) ↔ AlgebraicGeometry.kontsevichWDVVOp F = 0 := by
  rw [satisfiesWDVVEquation_prepotential_iff_algebraicGeometry,
    AlgebraicGeometry.satisfiesWDVV_p2Prepotential_iff]

/-- Under $a_1 = 1$, `p2Prepotential (p2QuantumSeries a)` satisfies WDVV iff $a_d = N_d$
($d \ge 1$). -/
theorem p2Prepotential_p2QuantumSeries_satisfiesWDVVEquation_iff {a : ℕ → R} (ha₁ : a 1 = 1) :
    SatisfiesWDVVEquation (fun _ => 0) (prepotentialThirdDeriv (AlgebraicGeometry.p2Prepotential
        (AlgebraicGeometry.p2QuantumSeries a))) (AlgebraicGeometry.p2PoincareMetric R) ↔
      ∀ d : ℕ, 1 ≤ d → a d = (AlgebraicGeometry.kontsevichCurveCount d : R) := by
  rw [satisfiesWDVVEquation_prepotential_iff_algebraicGeometry,
    AlgebraicGeometry.satisfiesWDVV_p2Prepotential_p2QuantumSeries_iff ha₁]

/-- Positive $\mathbb{P}^2$ WDVV witness for Kontsevich's curve counts $N_d$. -/
theorem p2Prepotential_kontsevich_satisfiesWDVVEquation :
    SatisfiesWDVVEquation (fun _ => 0) (prepotentialThirdDeriv (AlgebraicGeometry.p2Prepotential
        (AlgebraicGeometry.p2QuantumSeries
          fun d => (AlgebraicGeometry.kontsevichCurveCount d : R))))
      (AlgebraicGeometry.p2PoincareMetric R) :=
  (satisfiesWDVVEquation_prepotential_iff_algebraicGeometry _ _).mpr
    (AlgebraicGeometry.satisfiesWDVV_p2Prepotential_kontsevichCurveCount R)

/-- Classical enumerative values $N_1 = 1$, $N_2 = 1$, $N_3 = 12$, $N_4 = 620$. -/
theorem p2_kontsevich_curve_counts :
    AlgebraicGeometry.kontsevichCurveCount 1 = 1 ∧ AlgebraicGeometry.kontsevichCurveCount 2 = 1 ∧
      AlgebraicGeometry.kontsevichCurveCount 3 = 12 ∧
      AlgebraicGeometry.kontsevichCurveCount 4 = 620 :=
  ⟨AlgebraicGeometry.kontsevichCurveCount_one, AlgebraicGeometry.kontsevichCurveCount_two,
    AlgebraicGeometry.kontsevichCurveCount_three, AlgebraicGeometry.kontsevichCurveCount_four⟩

/-- Equivalence between Dubrovin pencil flatness on $\mathbb{P}^2$ for $\Phi_F$ and
$\mathcal{W}(F) = 0$. -/
theorem p2Prepotential_dubrovinPencilConnection_flat_iff (F : MvPowerSeries (Fin 2) R) :
    (∀ (z : Rˣ) (α β : Fin 3) (v : Fin 3 → MvPowerSeries (Fin 3) R),
        dubrovinCurvature (prepotentialThirdDeriv (AlgebraicGeometry.p2Prepotential F))
          (AlgebraicGeometry.p2PoincareMetric R) z α β v = 0) ↔
      AlgebraicGeometry.kontsevichWDVVOp F = 0 := by
  rw [dubrovinPencilConnection_prepotential_flat_iff_wdvv _
      (AlgebraicGeometry.isSymm_p2PoincareMetric R)
      (AlgebraicGeometry.isUnit_det_p2PoincareMetric R), p2Prepotential_satisfiesWDVVEquation_iff]

/-- Flatness of the Dubrovin–Givental pencil connection for the $\mathbb{P}^2$ prepotential. -/
theorem p2_dubrovinPencilConnection_flat :
    ∀ (z : Rˣ) (α β : Fin 3) (v : Fin 3 → MvPowerSeries (Fin 3) R),
      dubrovinCurvature (prepotentialThirdDeriv (AlgebraicGeometry.p2Prepotential
        (AlgebraicGeometry.p2QuantumSeries fun d =>
          (AlgebraicGeometry.kontsevichCurveCount d : R))))
        (AlgebraicGeometry.p2PoincareMetric R) z α β v = 0 :=
  (p2Prepotential_dubrovinPencilConnection_flat_iff _).mpr
    (AlgebraicGeometry.kontsevichWDVVOp_p2QuantumSeries_kontsevichCurveCount R)

private lemma coeff_X_mul_pderiv {B S : Type*} [CommRing S] (i : B)
    (G : MvPowerSeries B S) (n : B →₀ ℕ) :
    MvPowerSeries.coeff n (MvPowerSeries.X i * MvPowerSeries.pderiv i G) =
      (n i : S) * MvPowerSeries.coeff n G := by
  classical
  rw [MvPowerSeries.coeff_mul]
  by_cases hle : Finsupp.single i 1 ≤ n
  · have hmem : (Finsupp.single i 1, n - Finsupp.single i 1) ∈ Finset.antidiagonal n :=
      Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · have hcast : ((n i - 1 : ℕ) : S) + 1 = (n i : S) := by
        rw [← Nat.cast_one (R := S), ← Nat.cast_add,
          Nat.sub_add_cancel (Finsupp.single_le_iff.mp hle)]
      simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hle,
        Finsupp.tsub_apply, hcast, mul_comm]
    · rintro ⟨a₁, a₂⟩ ha hne
      simp [MvPowerSeries.coeff_X, show a₁ ≠ Finsupp.single i 1 from fun h =>
        hne (Prod.ext h (by rw [← Finset.mem_antidiagonal.mp ha, h, add_tsub_cancel_left]))]
  · simp only [show n i = 0 from Nat.lt_one_iff.mp (not_le.mp fun h =>
      hle (Finsupp.single_le_iff.mpr h)), Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun ⟨a₁, a₂⟩ ha => ?_
    simp [MvPowerSeries.coeff_X, show a₁ ≠ Finsupp.single i 1 from fun h =>
      hle (by rw [← Finset.mem_antidiagonal.mp ha, h]; exact le_self_add)]

private lemma pderiv_rename_succ {S : Type*} [CommRing S] (i : Fin 2)
    (F : MvPowerSeries (Fin 2) S) :
    MvPowerSeries.pderiv i.succ (MvPowerSeries.rename Fin.succ F) =
      MvPowerSeries.rename Fin.succ (MvPowerSeries.pderiv i F) := by
  let e : Fin 2 ↪ Fin 3 := ⟨Fin.succ, Fin.succ_injective 2⟩
  have hcr (G : MvPowerSeries (Fin 2) S) {m : Fin 3 →₀ ℕ} (hm : m 0 = 0) :
      MvPowerSeries.coeff m (MvPowerSeries.rename Fin.succ G) =
        MvPowerSeries.coeff (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 2)) G := by
    have h2 : m = Finsupp.embDomain e (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 2)) := by
      rw [Finsupp.embDomain_eq_mapDomain]; ext j; change _ = (Finsupp.mapDomain Fin.succ _) j
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hm]
    conv_lhs => rw [show MvPowerSeries.rename Fin.succ G = MvPowerSeries.rename e G from rfl, h2]
    exact MvPowerSeries.coeff_embDomain_rename e G _
  ext n
  by_cases hn : n 0 = 0
  · rw [MvPowerSeries.coeff_pderiv, hcr F (by simp [hn]), hcr _ hn, MvPowerSeries.coeff_pderiv]
    fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, add_left_comm, add_comm]
  · have hnot : ∀ m : Fin 3 →₀ ℕ, m 0 ≠ 0 →
        m ∉ Set.range (Finsupp.mapDomain (Fin.succ : Fin 2 → Fin 3)) := by
      rintro m hm ⟨k, rfl⟩; exact hm (Finsupp.mapDomain_of_notMem_range k (a := 0) (by simp))
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_rename_eq_zero _ _ (hnot n hn),
      MvPowerSeries.coeff_rename_eq_zero _ _ (hnot _ (by simpa using hn)), zero_mul]

private lemma pderiv_zero_rename_succ {S : Type*} [CommRing S] (F : MvPowerSeries (Fin 2) S) :
    MvPowerSeries.pderiv 0 (MvPowerSeries.rename Fin.succ F) = 0 := by
  ext n; rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_rename_eq_zero, zero_mul,
    MvPowerSeries.coeff_zero]
  rintro ⟨k, hk⟩; have hk0 := congrArg (· 0) hk
  rw [Finsupp.mapDomain_of_notMem_range k (a := 0) (by simp)] at hk0; simp at hk0

/-- Exact Euler vector field identity on $\mathbb{P}^2$ for any divisor-axiom series $F_a$. -/
theorem eulerDeriv_p2Prepotential_p2QuantumSeries (a : ℕ → R) :
    eulerDeriv (![1, 0, -1] : Fin 3 → R) (![0, 3, 0] : Fin 3 → R)
        (AlgebraicGeometry.p2Prepotential (AlgebraicGeometry.p2QuantumSeries a)) =
      AlgebraicGeometry.p2Prepotential (AlgebraicGeometry.p2QuantumSeries a) +
        3 * MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  let w : Fin 3 → R := ![1, 0, -1]; let r : Fin 3 → R := ![0, 3, 0]
  have hp2 (F : MvPowerSeries (Fin 2) R) :
      eulerDeriv w r (MvPowerSeries.rename Fin.succ F) = MvPowerSeries.rename Fin.succ
        (3 * MvPowerSeries.pderiv 0 F - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 F) := by
    have h1 := pderiv_rename_succ 0 F; have h2 := pderiv_rename_succ 1 F
    rw [Fin.succ_zero_eq_one] at h1; rw [Fin.succ_one_eq_two] at h2
    rw [eulerDeriv_def, Fin.sum_univ_three, pderiv_zero_rename_succ, h1, h2]
    simp [w, r, MvPowerSeries.rename_X, map_ofNat]; ring
  have hquant : 3 * MvPowerSeries.pderiv 0 (AlgebraicGeometry.p2QuantumSeries a) -
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (AlgebraicGeometry.p2QuantumSeries a) =
      AlgebraicGeometry.p2QuantumSeries a := by
    ext n
    rw [map_sub, show (3 : MvPowerSeries (Fin 2) R) = MvPowerSeries.C (3 : R) from rfl,
      MvPowerSeries.coeff_C_mul, coeff_X_mul_pderiv, AlgebraicGeometry.pderiv_zero_p2QuantumSeries,
      AlgebraicGeometry.coeff_p2QuantumSeries, AlgebraicGeometry.coeff_p2QuantumSeries]
    by_cases hmod : n 1 % 3 = 2
    · simp only [hmod, ↓reduceIte]
      have h3 : (3 : R) * ((n 1 / 3 + 1 : ℕ) : R) - (n 1 : R) = 1 := by
        have hnat : ((3 * (n 1 / 3 + 1) : ℕ) : R) = (n 1 : R) + 1 := by
          simpa using congrArg (Nat.cast : ℕ → R) (by omega : 3 * (n 1 / 3 + 1) = n 1 + 1)
        rw [← show ((3 : ℕ) : R) = 3 from rfl, ← Nat.cast_mul, hnat]; ring
      linear_combination (a (n 1 / 3 + 1) * ((n 1 / 3 + 1 : ℕ) : R) ^ (n 0) *
        algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹)) * h3
    · simp [hmod]
  have hcl : eulerDeriv w r
      (MvPowerSeries.C (algebraMap ℚ R (1 / 2)) * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 2 +
        MvPowerSeries.C (algebraMap ℚ R (1 / 2)) * MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) =
      MvPowerSeries.C (algebraMap ℚ R (1 / 2)) * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 2 +
        MvPowerSeries.C (algebraMap ℚ R (1 / 2)) * MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 +
        3 * MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    have hhalf : MvPowerSeries.C (algebraMap ℚ R 2⁻¹) * (2 : MvPowerSeries (Fin 3) R) = 1 := by
      rw [← map_ofNat MvPowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    have hC3 : (MvPowerSeries.C (3 : R) : MvPowerSeries (Fin 3) R) = 3 := rfl
    simp [eulerDeriv_add, sq, eulerDeriv_mul, w, r, hC3]
    linear_combination (3 * MvPowerSeries.X 0 * MvPowerSeries.X 1) * hhalf
  rw [AlgebraicGeometry.p2Prepotential_def, eulerDeriv_add, hcl, hp2, hquant]; ring

/-- **Quasihomogeneity of the $\mathbb{P}^2$ Prepotential**: $\Phi_{\mathbb{P}^2}$ has conformal
charge $d_E = 1$ for $w = (1, 0, -1)$ and $r = (0, 3, 0)$. -/
theorem p2_isQuasihomogeneousPotential :
    IsQuasihomogeneousPotential (![1, 0, -1] : Fin 3 → R) (![0, 3, 0] : Fin 3 → R) (1 : R)
      (AlgebraicGeometry.p2Prepotential (AlgebraicGeometry.p2QuantumSeries
        fun d => (AlgebraicGeometry.kontsevichCurveCount d : R))) := by
  refine isQuasihomogeneousPotential_of_eulerDeriv_add_quad
    (Q := 3 * MvPowerSeries.X 0 * MvPowerSeries.X 1) ?_ ?_
  · rw [map_one, one_mul]; exact eulerDeriv_p2Prepotential_p2QuantumSeries _
  · intro α β γ; rw [mul_assoc, show (3 : MvPowerSeries (Fin 3) R) = MvPowerSeries.C 3 from rfl,
      prepotentialThirdDeriv_C_mul, prepotentialThirdDeriv_X_mul_X, mul_zero]

end P2Kontsevich

section GradedT2Witness

/-- Super-grading on $H^*(T^2)$ (`Fin 4`): even classes have parity `0` and odd classes `1`. -/
@[expose] def t2Parity : Fin 4 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0

/-- Definitional unfolding of `t2Parity`. -/
theorem t2Parity_def (i : Fin 4) :
    t2Parity i = match i with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 := by rfl

/-- Super-symmetric Poincaré pairing matrix on $H^*(T^2)$ over `R`. -/
def t2Metric (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => match i, j with
    | 0, 3 | 3, 0 => 1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0

/-- Explicit entry formula for `t2Metric R`. -/
theorem t2Metric_apply (R : Type*) [CommRing R] (α β : Fin 4) :
    t2Metric R α β = match α, β with
      | 0, 3 | 3, 0 => 1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0 := by rfl

/-- Super-symmetric $3$-tensor
$C_{\alpha\beta\gamma} = \int_{T^2} e_\alpha \wedge e_\beta \wedge e_\gamma$. -/
def t2CupTensor (A : Type*) [CommRing A] : Fin 4 → Fin 4 → Fin 4 → A
  | 0, 0, 3 | 0, 3, 0 | 3, 0, 0 => 1
  | 0, 1, 2 | 1, 0, 2 | 1, 2, 0 => 1
  | 0, 2, 1 | 2, 0, 1 | 2, 1, 0 => -1
  | _, _, _ => 0

/-- Explicit entry formula for `t2CupTensor A`. -/
theorem t2CupTensor_apply (A : Type*) [CommRing A] (α β γ : Fin 4) :
    t2CupTensor A α β γ = match α, β, γ with
      | 0, 0, 3 | 0, 3, 0 | 3, 0, 0 => 1
      | 0, 1, 2 | 1, 0, 2 | 1, 2, 0 => 1
      | 0, 2, 1 | 2, 0, 1 | 2, 1, 0 => -1
      | _, _, _ => 0 := by rfl

private def t2MetricInv (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => match i, j with
    | 0, 3 | 3, 0 => 1 | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0

private lemma t2Metric_mul_inv (R : Type*) [CommRing R] : t2Metric R * t2MetricInv R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, t2Metric_apply, t2MetricInv]

/-- `t2Metric R` has unit determinant. -/
theorem t2Metric_isUnit_det (R : Type*) [CommRing R] : IsUnit (t2Metric R).det := by
  have hdet := congrArg Matrix.det (t2Metric_mul_inv R)
  rw [Matrix.det_mul, Matrix.det_one] at hdet; exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

private lemma t2Metric_inv (R : Type*) [CommRing R] : (t2Metric R)⁻¹ = t2MetricInv R := by
  rw [← Matrix.mul_one (t2Metric R)⁻¹, ← t2Metric_mul_inv R, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (t2Metric_isUnit_det R), Matrix.one_mul]

/-- Graded symmetry of `t2Metric R`. -/
theorem t2Metric_graded_symm (R : Type*) [CommRing R] (α β : Fin 4) :
    t2Metric R α β = wdvvSign (t2Parity α) (t2Parity β) * t2Metric R β α := by
  fin_cases α <;> fin_cases β <;> simp [t2Metric_apply, t2Parity, wdvvSign_def]

/-- Parity conservation of `t2Metric R`. -/
theorem t2Metric_parity_even {R : Type*} [CommRing R] (α β : Fin 4) (h : t2Metric R α β ≠ 0) :
    Even (t2Parity α + t2Parity β) := by
  fin_cases α <;> fin_cases β <;> simp_all [t2Metric_apply, t2Parity]

/-- Graded symmetry of `t2CupTensor A` in the first two indices. -/
theorem t2CupTensor_symm_left (A : Type*) [CommRing A] (α β γ : Fin 4) :
    t2CupTensor A α β γ = wdvvSign (t2Parity α) (t2Parity β) * t2CupTensor A β α γ := by
  fin_cases α <;> fin_cases β <;> fin_cases γ <;> simp [t2CupTensor_apply, t2Parity, wdvvSign_def]

/-- Graded symmetry of `t2CupTensor A` in the last two indices. -/
theorem t2CupTensor_symm_right (A : Type*) [CommRing A] (α β γ : Fin 4) :
    t2CupTensor A α β γ = wdvvSign (t2Parity β) (t2Parity γ) * t2CupTensor A α γ β := by
  fin_cases α <;> fin_cases β <;> fin_cases γ <;> simp [t2CupTensor_apply, t2Parity, wdvvSign_def]

/-- Parity conservation of `t2CupTensor A`. -/
theorem t2CupTensor_parity_even {A : Type*} [CommRing A] (α β γ : Fin 4)
    (h : t2CupTensor A α β γ ≠ 0) : Even (t2Parity α + t2Parity β + t2Parity γ) := by
  fin_cases α <;> fin_cases β <;> fin_cases γ <;> simp_all [t2CupTensor_apply, t2Parity]

private lemma t2_structureConst {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (α β ν : Fin 4) :
    bigQuantumStructureConst (t2CupTensor A) (t2Metric R) α β ν = match α, β, ν with
      | 0, 0, 0 => 1 | 0, 1, 1 => 1 | 1, 0, 1 => 1 | 0, 2, 2 => 1 | 2, 0, 2 => 1
      | 0, 3, 3 => 1 | 3, 0, 3 => 1 | 1, 2, 3 => 1 | 2, 1, 3 => -1 | _, _, _ => 0 := by
  rw [bigQuantumStructureConst_def, t2Metric_inv, Fin.sum_univ_four]
  fin_cases α <;> fin_cases β <;> fin_cases ν <;> simp [t2CupTensor_apply, t2MetricInv]

/-- Explicit coordinate formula for `bigQuantumProduct (t2CupTensor A) (t2Metric R)`. -/
theorem bigQuantumProduct_t2_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (u v : Fin 4 → A) (ν : Fin 4) :
    bigQuantumProduct (t2CupTensor A) (t2Metric R) u v ν = match ν with
      | 0 => u 0 * v 0 | 1 => u 0 * v 1 + u 1 * v 0 | 2 => u 0 * v 2 + u 2 * v 0
      | 3 => u 0 * v 3 + u 3 * v 0 + u 1 * v 2 - u 2 * v 1 := by
  rw [bigQuantumProduct_apply]; simp_rw [t2_structureConst]
  fin_cases ν <;> simp [Fin.sum_univ_four]; ring

/-- Associativity of the super-commutative exterior product on $H^*(T^2)$. -/
theorem t2_bigQuantumProduct_assoc {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (u v w : Fin 4 → A) :
    bigQuantumProduct (t2CupTensor A) (t2Metric R)
        (bigQuantumProduct (t2CupTensor A) (t2Metric R) u v) w =
      bigQuantumProduct (t2CupTensor A) (t2Metric R) u
        (bigQuantumProduct (t2CupTensor A) (t2Metric R) v w) := by
  ext ν; fin_cases ν <;> simp only [bigQuantumProduct_t2_apply] <;> ring

/-- **Odd-Parity Non-Vacuity Witness**: $H^*(T^2)$ (`Fin 4`, `t2Parity = ![0, 1, 1, 0]`)
satisfies `SatisfiesWDVVEquation`. -/
theorem t2_satisfiesWDVVEquation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] :
    SatisfiesWDVVEquation t2Parity (t2CupTensor A) (t2Metric R) := by
  rw [wdvv_iff_bigQuantumProduct_associative t2Parity (t2CupTensor A) (t2Metric R)
    (t2CupTensor_symm_left A) (t2CupTensor_symm_right A) t2CupTensor_parity_even
    (t2Metric_graded_symm R) t2Metric_parity_even (t2Metric_isUnit_det R)]
  exact t2_bigQuantumProduct_assoc

/-- Genuine odd-parity non-commutativity of the $T^2$ witness whenever `(2 : A) ≠ 0`. -/
theorem t2_bigQuantumProduct_not_comm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (h2 : (2 : A) ≠ 0) :
    bigQuantumProduct (t2CupTensor A) (t2Metric R) (Pi.single 1 1) (Pi.single 2 1) ≠
      bigQuantumProduct (t2CupTensor A) (t2Metric R) (Pi.single 2 1) (Pi.single 1 1) := by
  intro heq; have h3 := congrFun heq 3
  simp only [bigQuantumProduct_t2_apply, Pi.single_apply] at h3
  norm_num at h3; exact h2 (by linear_combination h3)

end GradedT2Witness

section NegativeWitnesses

/-- **Negative Sharpness Witness (WDVV)**: `nonAssocPrepotential` fails WDVV. -/
theorem not_satisfiesWDVVEquation_nonAssocPrepotential :
    ¬ SatisfiesWDVVEquation (fun _ => 0)
        (prepotentialThirdDeriv AlgebraicGeometry.nonAssocPrepotential)
        (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [satisfiesWDVVEquation_prepotential_iff_algebraicGeometry]
  exact AlgebraicGeometry.not_satisfiesWDVV_nonAssocPrepotential

/-- **Negative Sharpness Witness (Dubrovin Flatness)**: `nonAssocPrepotential` fails flatness. -/
theorem not_flat_dubrovinPencilConnection_nonAssocPrepotential :
    ¬ ∀ (z : ℚˣ) (α β : Fin 2) (v : Fin 2 → MvPowerSeries (Fin 2) ℚ),
        dubrovinCurvature (prepotentialThirdDeriv AlgebraicGeometry.nonAssocPrepotential)
          (1 : Matrix (Fin 2) (Fin 2) ℚ) z α β v = 0 := by
  rw [dubrovinPencilConnection_prepotential_flat_iff_wdvv _ Matrix.isSymm_one
    (by rw [Matrix.det_one]; exact isUnit_one)]
  exact not_satisfiesWDVVEquation_nonAssocPrepotential

/-- Negative $\mathbb{P}^2$ sharpness witness: `a_d = 1` fails Dubrovin flatness. -/
theorem not_flat_dubrovinPencilConnection_p2Prepotential_const_one :
    ¬ ∀ (z : ℚˣ) (α β : Fin 3) (v : Fin 3 → MvPowerSeries (Fin 3) ℚ),
        dubrovinCurvature (prepotentialThirdDeriv (AlgebraicGeometry.p2Prepotential
            (AlgebraicGeometry.p2QuantumSeries fun _ => (1 : ℚ))))
          (AlgebraicGeometry.p2PoincareMetric ℚ) z α β v = 0 := by
  rw [p2Prepotential_dubrovinPencilConnection_flat_iff]
  exact AlgebraicGeometry.kontsevichWDVVOp_p2QuantumSeries_const_one_ne_zero

end NegativeWitnesses

end Geometry.QuantumCohomWDVVSeidel
