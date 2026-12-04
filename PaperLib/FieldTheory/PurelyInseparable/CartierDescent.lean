module

public import PaperLib.AlgebraicGeometry.Stability.BogomolovDiscriminant
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.RingTheory.Derivation.Basic

/-!
# Cartier Descent, `p`-Curvature, Second Fundamental Forms, and Langer's Frobenius Slope Bounds

Characteristic-`p` Cartier descent for flat zero-`p`-curvature connections, the second fundamental
form measuring failure of descent, Shepherd-Barron and Langer's sharp slope-gap bound, and monotone
convergence with effective bounds for Langer's asymptotic slopes `L_max(E)` and `L_min(E)`.

## Main Definitions & Results

- `frobeniusSubring`, `derivationPowPrime`, `DerivationConnection` (`IsFlat`, `pCurvature`,
  `IsZeroPCurvature`, `horizontalSubmodule`), `cartierCanonicalConnection`, `FinitePBasis`,
  `secondFundamentalForm`, `normalizedMaxSlope`, `asymptoticMaxSlope`, `normalizedMinSlope`,
  `asymptoticMinSlope`.
- `cartierConnection_pCurvatureZero_descent`: Katz's Cartier descent equivalence.
- `secondFundamentalForm_eq_zero_iff`, `secondFundamentalForm_eq_zero_iff_descends`:
  transversality-descent characterization of the second fundamental form.
- `shepherdBarronLanger_frobeniusSlopeGap_le`, `hnSlopeSpread_le_of_gap_bound`,
  `frobeniusPullback_slopeSpread_oneStep`, `normalizedMaximalSlope_monotoneConverge`,
  `normalizedMinimalSlope_antitoneConverge`, `asymptoticSlopeSpread_le`.
- `polynomialFinitePBasis` and `exists_nonvanishing_secondFundamentalForm_witness` on `(ZMod p)[X]`.

## References

- N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  175–232, Theorem 5.1.
- N. I. Shepherd-Barron, *Semi-stability and reduction mod p*, Topology 37 (1998), 659–664.
- A. Langer, *Semistable sheaves in positive characteristic*, Ann. of Math. (2) 159 (2004),
  251–276, Theorem 2.7 and Corollary 6.2.
-/

namespace AlgebraicGeometry.LangerFrobeniusStability

open scoped BigOperators TensorProduct

public section

/-! ### Frobenius Subring and Prime-Power Derivations -/
section FrobeniusSubring
variable (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]

/-- The subring `A^p ⊆ A` of `p`-th powers in prime characteristic `p`. -/
def frobeniusSubring : Subring A := (frobenius A p).range
/-- Definitional unfolding of `frobeniusSubring`. -/
theorem frobeniusSubring_def : frobeniusSubring A p = (frobenius A p).range := by rfl
@[simp, grind =] theorem mem_frobeniusSubring_iff {a : A} :
    a ∈ frobeniusSubring A p ↔ ∃ y : A, y ^ p = a := by
  simp [frobeniusSubring, RingHom.mem_range, frobenius_def]
variable {R : Type*} [CommRing R] [Algebra R A]

/-- Every `R`-derivation `D : Derivation R A A` annihilates `A^p`. -/
theorem derivation_apply_of_mem_frobeniusSubring (D : Derivation R A A)
    {c : A} (hc : c ∈ frobeniusSubring A p) : D c = 0 := by
  obtain ⟨y, rfl⟩ := (mem_frobeniusSubring_iff A p).mp hc
  rw [D.leibniz_pow]; change p • (y ^ (p - 1) * D y) = 0
  rw [nsmul_eq_mul, CharP.cast_eq_zero A p, zero_mul]

/-- Every `R`-derivation `D : Derivation R A A` is `A^p`-linear. -/
def derivationFrobeniusLinearMap (D : Derivation R A A) : A →ₗ[frobeniusSubring A p] A where
  toFun := D
  map_add' := D.map_add
  map_smul' c a := by
    change D (c.1 * a) = c.1 * D a
    rw [D.leibniz, derivation_apply_of_mem_frobeniusSubring A p D c.2, smul_zero, add_zero,
      smul_eq_mul]
@[simp, grind =] theorem derivationFrobeniusLinearMap_apply (D : Derivation R A A) (a : A) :
    derivationFrobeniusLinearMap A p D a = D a := by rfl

/-- The `p`-th iterate `D^[p]` of a derivation `D : Derivation R A A` in characteristic `p`. -/
def derivationPowPrime (D : Derivation R A A) : Derivation R A A where
  toFun a := (D : A → A)^[p] a
  map_add' a b := by
    have h : ∀ n, (D : A → A)^[n] (a + b) = (D : A → A)^[n] a + (D : A → A)^[n] b := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
    exact h p
  map_smul' r a := by
    have h : ∀ n, (D : A → A)^[n] (r • a) = r • (D : A → A)^[n] a := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, D.map_smul]
    exact h p
  map_one_eq_zero' := by
    change (D : A → A)^[p] 1 = 0
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [hk, Function.iterate_succ_apply, D.map_one_eq_zero]
    have h : ∀ n, (D : A → A)^[n] 0 = 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_zero]
    exact h k
  leibniz' a b := by
    change (D : A → A)^[p] (a * b) = a • (D : A → A)^[p] b + b • (D : A → A)^[p] a
    rw [Derivation.iterate_apply_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ p.choose k • (D^[k] a * D^[l] b))]
    have hp : p.Prime := Fact.out
    have hmid : ∀ k ∈ Finset.range (p + 1), k ≠ 0 ∧ k ≠ p →
        p.choose k • (D^[k] a * D^[p - k] b) = 0 := fun k hk ⟨h0, hne⟩ ↦ by
      obtain ⟨m, hm⟩ := hp.dvd_choose_self h0 (by have := Finset.mem_range.mp hk; omega)
      rw [hm, mul_smul, nsmul_eq_mul, CharP.cast_eq_zero A p, zero_mul]
    rw [Finset.sum_eq_add (a := 0) (b := p) hp.ne_zero.symm hmid (by simp) (by simp)]
    simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero_apply, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, smul_eq_mul]; ring
@[simp, grind =] theorem derivationPowPrime_apply (D : Derivation R A A) (a : A) :
    derivationPowPrime A p D a = (D : A → A)^[p] a := by rfl
end FrobeniusSubring

/-! ### Algebraic Connections, Flatness, `p`-Curvature, and Horizontal Sections -/
section Connections

/-- An algebraic `R`-connection on an `A`-module `M`, assigning to each derivation
`D : Derivation R A A` an `R`-linear endomorphism `∇ D : Module.End R M`, `A`-linearly in `D`
and satisfying the Leibniz rule `∇ D (a • m) = D a • m + a • ∇ D m`. -/
structure DerivationConnection (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] where
  /-- The underlying `R`-linear assignment `D ↦ ∇_D`. -/
  toLinearMap : Derivation R A A →ₗ[R] Module.End R M
  /-- Left `A`-linearity in the derivation slot. -/
  map_smul_left' : ∀ (a : A) (D : Derivation R A A) (m : M),
    toLinearMap (a • D) m = a • toLinearMap D m
  /-- Leibniz rule in the module slot. -/
  leibniz' : ∀ (D : Derivation R A A) (a : A) (m : M),
    toLinearMap D (a • m) = D a • m + a • toLinearMap D m

namespace DerivationConnection
section WithModule
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M]
instance instFunLike :
    FunLike (DerivationConnection R A M) (Derivation R A A) (Module.End R M) where
  coe conn := conn.toLinearMap
  coe_injective conn₁ conn₂ h := by cases conn₁; cases conn₂; congr; exact DFunLike.coe_injective h
instance instLinearMapClass :
    LinearMapClass (DerivationConnection R A M) R (Derivation R A A) (Module.End R M) where
  map_add conn := conn.toLinearMap.map_add'
  map_smulₛₗ conn := conn.toLinearMap.map_smul'
@[ext] theorem ext {conn₁ conn₂ : DerivationConnection R A M}
    (h : ∀ (D : Derivation R A A) (m : M), conn₁ D m = conn₂ D m) : conn₁ = conn₂ :=
  DFunLike.ext conn₁ conn₂ fun D ↦ LinearMap.ext (h D)
@[simp, grind =] theorem map_smul_left (conn : DerivationConnection R A M) (a : A)
    (D : Derivation R A A) (m : M) : conn (a • D) m = a • conn D m := conn.map_smul_left' a D m
@[simp, grind =] theorem leibniz (conn : DerivationConnection R A M) (D : Derivation R A A)
    (a : A) (m : M) : conn D (a • m) = D a • m + a • conn D m := conn.leibniz' D a m
@[grind =] theorem map_add_apply (conn : DerivationConnection R A M)
    (D₁ D₂ : Derivation R A A) (m : M) : conn (D₁ + D₂) m = conn D₁ m + conn D₂ m := by
  change (conn.toLinearMap (D₁ + D₂)) m = (conn.toLinearMap D₁) m + (conn.toLinearMap D₂) m
  rw [map_add, LinearMap.add_apply]
@[simp, grind =] theorem apply_zero (conn : DerivationConnection R A M) (D : Derivation R A A) :
    conn D 0 = 0 := (conn D).map_zero

/-- Flatness (integrability) of a connection: `∇ [D₁, D₂] = [∇ D₁, ∇ D₂]`. -/
def IsFlat (conn : DerivationConnection R A M) : Prop :=
  ∀ (D₁ D₂ : Derivation R A A) (m : M), conn ⁅D₁, D₂⁆ m = conn D₁ (conn D₂ m) - conn D₂ (conn D₁ m)
/-- Definitional unfolding of `DerivationConnection.IsFlat`. -/
theorem isFlat_def (conn : DerivationConnection R A M) :
    conn.IsFlat = (∀ (D₁ D₂ : Derivation R A A) (m : M),
      conn ⁅D₁, D₂⁆ m = conn D₁ (conn D₂ m) - conn D₂ (conn D₁ m)) := by rfl
@[grind =] theorem isFlat_iff {conn : DerivationConnection R A M} :
    conn.IsFlat ↔ ∀ (D₁ D₂ : Derivation R A A) (m : M),
      conn ⁅D₁, D₂⁆ m = conn D₁ (conn D₂ m) - conn D₂ (conn D₁ m) := Iff.rfl

/-- Iterated Leibniz formula `(∇ D)^n (a • m) = ∑_{k=0}^n C(n, k) • (D^[k] a • (∇ D)^(n - k) m)`. -/
theorem pow_apply_smul (conn : DerivationConnection R A M) (D : Derivation R A A) :
    ∀ (n : ℕ) (a : A) (m : M),
      (conn D ^ n) (a • m) =
        ∑ k ∈ Finset.range (n + 1), n.choose k • ((D^[k] a) • (conn D ^ (n - k)) m)
  | 0, a, m => by simp
  | n + 1, a, m => by
    rw [pow_succ', mul_apply_eq_comp, pow_apply_smul conn D n a m, map_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        conn D (n.choose k • ((D^[k] a) • (conn D ^ (n - k)) m)) =
          n.choose k • ((D^[k + 1] a) • (conn D ^ (n - k)) m) +
            n.choose k • ((D^[k] a) • (conn D ^ (n + 1 - k)) m) := fun k hk ↦ by
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [map_nsmul, conn.leibniz, smul_add, Function.iterate_succ_apply',
        (by omega : n + 1 - k = (n - k) + 1), pow_succ', mul_apply_eq_comp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun k ↦ (n + 1).choose k • ((D^[k] a) • (conn D ^ (n + 1 - k)) m)),
      Finset.sum_range_succ (fun k ↦ n.choose k • ((D^[k + 1] a) • (conn D ^ (n - k)) m)),
      Finset.sum_range_succ' (fun k ↦ n.choose k • ((D^[k] a) • (conn D ^ (n + 1 - k)) m))]
    simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero_apply, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, pow_zero, one_apply_eq_self, Nat.succ_sub_succ_eq_sub]
    have hsplit : ∀ k ∈ Finset.range n,
        (n + 1).choose (k + 1) • ((D^[k + 1] a) • (conn D ^ (n - k)) m) =
          n.choose k • ((D^[k + 1] a) • (conn D ^ (n - k)) m) +
            n.choose (k + 1) • ((D^[k + 1] a) • (conn D ^ (n - k)) m) := fun k _ ↦ by
      rw [Nat.choose_succ_succ, add_smul]
    rw [Finset.sum_range_succ (fun k ↦ (n + 1).choose (k + 1) •
      ((D^[k + 1] a) • (conn D ^ (n - k)) m)), Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp only [Nat.choose_self, one_smul, Nat.sub_self, pow_zero, one_apply_eq_self]
    abel

/-- Prime-power Leibniz rule: `(∇ D)^p (a • m) = a • (∇ D)^p m + (D^[p] a) • m`. -/
theorem pow_prime_apply_smul (p : ℕ) [Fact p.Prime] [CharP A p]
    (conn : DerivationConnection R A M) (D : Derivation R A A) (a : A) (m : M) :
    (conn D ^ p) (a • m) = a • (conn D ^ p) m + ((D : A → A)^[p] a) • m := by
  rw [pow_apply_smul]
  have hp : p.Prime := Fact.out
  have hmid : ∀ k ∈ Finset.range (p + 1), k ≠ 0 ∧ k ≠ p →
      p.choose k • ((D^[k] a) • (conn D ^ (p - k)) m) = 0 := fun k hk ⟨h0, hne⟩ ↦ by
    obtain ⟨c, hc⟩ := hp.dvd_choose_self h0 (by have := Finset.mem_range.mp hk; omega)
    rw [hc, mul_smul, ← Nat.cast_smul_eq_nsmul A p, CharP.cast_eq_zero A p, zero_smul]
  rw [Finset.sum_eq_add (a := 0) (b := p) hp.ne_zero.symm hmid (by simp) (by simp)]
  simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero_apply, Nat.sub_zero,
    Nat.choose_self, Nat.sub_self, pow_zero, one_apply_eq_self]

/-- Katz's `A`-linear `p`-curvature `ψ_p(∇)(D) = (∇ D)^p - ∇(D^[p]) : Module.End A M`. -/
def pCurvature (p : ℕ) [Fact p.Prime] [CharP A p]
    (conn : DerivationConnection R A M) (D : Derivation R A A) : Module.End A M where
  toFun m := (conn D ^ p) m - conn (derivationPowPrime A p D) m
  map_add' _ _ := by simp only [map_add]; abel
  map_smul' a m := by
    simp only [RingHom.id_apply, pow_prime_apply_smul p conn D a m, conn.leibniz,
      derivationPowPrime_apply, smul_sub]
    abel
@[simp, grind =] theorem pCurvature_apply (p : ℕ) [Fact p.Prime] [CharP A p]
    (conn : DerivationConnection R A M) (D : Derivation R A A) (m : M) :
    conn.pCurvature p D m = (conn D ^ p) m - conn (derivationPowPrime A p D) m := by rfl

/-- Predicate that `∇` has vanishing `p`-curvature along every derivation `D`. -/
def IsZeroPCurvature (p : ℕ) [Fact p.Prime] [CharP A p]
    (conn : DerivationConnection R A M) : Prop :=
  ∀ D : Derivation R A A, conn.pCurvature p D = 0
/-- Definitional unfolding of `DerivationConnection.IsZeroPCurvature`. -/
theorem isZeroPCurvature_def (p : ℕ) [Fact p.Prime] [CharP A p]
    (conn : DerivationConnection R A M) :
    conn.IsZeroPCurvature p = (∀ D : Derivation R A A, conn.pCurvature p D = 0) := by rfl
@[grind =] theorem isZeroPCurvature_iff {p : ℕ} [Fact p.Prime] [CharP A p]
    {conn : DerivationConnection R A M} :
    conn.IsZeroPCurvature p ↔ ∀ D : Derivation R A A, conn.pCurvature p D = 0 := Iff.rfl

/-- The `A^p`-submodule `M^∇ = {m ∈ M | ∀ D, ∇_D m = 0}` of horizontal sections. -/
def horizontalSubmodule (p : ℕ) [Fact p.Prime] [CharP A p]
    (conn : DerivationConnection R A M) : Submodule (frobeniusSubring A p) M where
  carrier := {m : M | ∀ D : Derivation R A A, conn D m = 0}
  add_mem' hx hy D := by rw [map_add, hx D, hy D, add_zero]
  zero_mem' D := conn.apply_zero D
  smul_mem' c _ hx D := by
    change conn D (c.1 • _) = 0
    rw [conn.leibniz, derivation_apply_of_mem_frobeniusSubring A p D c.2, zero_smul, zero_add,
      hx D, smul_zero]
@[simp, grind =] theorem mem_horizontalSubmodule_iff {p : ℕ} [Fact p.Prime] [CharP A p]
    {conn : DerivationConnection R A M} {m : M} :
    m ∈ conn.horizontalSubmodule p ↔ ∀ D : Derivation R A A, conn D m = 0 := Iff.rfl
end WithModule

/-- The trivial `R`-connection on `A` given by `D ↦ D.toLinearMap`. -/
def trivialConnection (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    DerivationConnection R A A where
  toLinearMap :=
    { toFun := fun D ↦ D.toLinearMap
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  map_smul_left' _ _ _ := rfl
  leibniz' D a b := by
    change D (a * b) = D a * b + a * D b
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (D a) b, add_comm]
@[simp, grind =] theorem trivialConnection_apply (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) (a : A) : trivialConnection R A D a = D a := by rfl
theorem trivialConnection_isFlat (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (trivialConnection R A).IsFlat := fun _ _ _ ↦ by
  simp [trivialConnection_apply, Derivation.commutator_apply]
theorem trivialConnection_isZeroPCurvature (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] [CharP A p] : (trivialConnection R A).IsZeroPCurvature p := by
  intro D; apply LinearMap.ext; intro a
  have hpow : ∀ n : ℕ, (trivialConnection R A D ^ n) a = (D : A → A)^[n] a := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']; rfl
  simp [pCurvature_apply, hpow, derivationPowPrime_apply]
end DerivationConnection
end Connections

/-! ### Katz's Canonical Cartier Connection `∇^{can}` and Cartier Descent Equivalence -/
section CartierDescent
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  (p : ℕ) [Fact p.Prime] [CharP A p]
private def cartierEnd (M₀ : Type*) [AddCommGroup M₀] [Module (frobeniusSubring A p) M₀]
    (D : Derivation R A A) : Module.End R (A ⊗[frobeniusSubring A p] M₀) where
  toFun z := (derivationFrobeniusLinearMap A p D).rTensor M₀ z
  map_add' x y := map_add _ x y
  map_smul' r z := by
    induction z using TensorProduct.inductionOn with
    | tmul a m₀ =>
      change D (r • a) ⊗ₜ[frobeniusSubring A p] m₀ = r • (D a ⊗ₜ[frobeniusSubring A p] m₀)
      rw [D.map_smul, TensorProduct.smul_tmul']
    | add _ _ hx hy => simp only [smul_add, map_add, hx, hy]

/-- **Katz's Canonical Cartier Connection** `∇^{can}` on `A ⊗[A^p] M₀`: `a ⊗ m ↦ D a ⊗ m`. -/
def cartierCanonicalConnection (M₀ : Type*) [AddCommGroup M₀] [Module (frobeniusSubring A p) M₀] :
    DerivationConnection R A (A ⊗[frobeniusSubring A p] M₀) where
  toLinearMap :=
    { toFun := cartierEnd R A p M₀
      map_add' := fun D₁ D₂ ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a m₀ =>
          change (D₁ a + D₂ a) ⊗ₜ[frobeniusSubring A p] m₀ = D₁ a ⊗ₜ m₀ + D₂ a ⊗ₜ m₀
          exact TensorProduct.add_tmul _ _ _
        | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      map_smul' := fun r D ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a m₀ =>
          change (r • D a) ⊗ₜ[frobeniusSubring A p] m₀ = r • (D a ⊗ₜ m₀)
          exact TensorProduct.smul_tmul' _ _ _
        | add _ _ hx hy =>
          simp only [map_add, RingHom.id_apply, LinearMap.smul_apply, hx, hy] }
  map_smul_left' a D z := by
    induction z using TensorProduct.inductionOn with
    | tmul b m₀ =>
      change (a • D b) ⊗ₜ[frobeniusSubring A p] m₀ = a • (D b ⊗ₜ m₀)
      exact TensorProduct.smul_tmul' _ _ _
    | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]
  leibniz' D a z := by
    induction z using TensorProduct.inductionOn with
    | tmul b m₀ =>
      change D (a * b) ⊗ₜ[frobeniusSubring A p] m₀ = D a • (b ⊗ₜ m₀) + a • (D b ⊗ₜ m₀)
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, TensorProduct.add_tmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_comm (D a) b, add_comm]
    | add _ _ hx hy => simp only [smul_add, map_add, hx, hy]; abel
@[simp, grind =] theorem cartierCanonicalConnection_tmul {M₀ : Type*} [AddCommGroup M₀]
    [Module (frobeniusSubring A p) M₀] (D : Derivation R A A) (a : A) (m₀ : M₀) :
    cartierCanonicalConnection R A p M₀ D (a ⊗ₜ[frobeniusSubring A p] m₀) =
      D a ⊗ₜ[frobeniusSubring A p] m₀ := by rfl
private theorem cartierCanonicalConnection_pow_tmul {M₀ : Type*} [AddCommGroup M₀]
    [Module (frobeniusSubring A p) M₀] (D : Derivation R A A) :
    ∀ (n : ℕ) (a : A) (m₀ : M₀),
      (cartierCanonicalConnection R A p M₀ D ^ n) (a ⊗ₜ[frobeniusSubring A p] m₀) =
        ((DerivationConnection.trivialConnection R A D ^ n) a) ⊗ₜ[frobeniusSubring A p] m₀
  | 0, _, _ => rfl
  | n + 1, a, m₀ => by
    rw [pow_succ', mul_apply_eq_comp, cartierCanonicalConnection_pow_tmul D n a m₀,
      cartierCanonicalConnection_tmul, pow_succ', mul_apply_eq_comp]; rfl

/-- Katz's canonical Cartier connection `∇^{can}` is always flat (integrable). -/
theorem cartierCanonicalConnection_isFlat (M₀ : Type*) [AddCommGroup M₀]
    [Module (frobeniusSubring A p) M₀] : (cartierCanonicalConnection R A p M₀).IsFlat := by
  intro D₁ D₂ z
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [cartierCanonicalConnection_tmul, Derivation.commutator_apply, TensorProduct.sub_tmul]
  | add _ _ hx hy => simp only [map_add, hx, hy]; abel

/-- Katz's canonical Cartier connection `∇^{can}` always has vanishing `p`-curvature. -/
theorem cartierCanonicalConnection_isZeroPCurvature (M₀ : Type*) [AddCommGroup M₀]
    [Module (frobeniusSubring A p) M₀] :
    (cartierCanonicalConnection R A p M₀).IsZeroPCurvature p := by
  intro D; apply LinearMap.ext; intro z
  have htriv : ∀ (n : ℕ) (a : A),
      (DerivationConnection.trivialConnection R A D ^ n) a = (D : A → A)^[n] a := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro a; rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']; rfl
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [DerivationConnection.pCurvature_apply, cartierCanonicalConnection_pow_tmul, htriv,
      cartierCanonicalConnection_tmul, derivationPowPrime_apply, sub_self, LinearMap.zero_apply]
  | add _ _ hx hy => simp only [map_add, hx, hy, add_zero, LinearMap.zero_apply]

/-- Canonical `A`-linear evaluation map `A ⊗[A^p] M^∇ →ₗ[A] M`, `a ⊗ m ↦ a • m`. -/
def cartierEval {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    (conn : DerivationConnection R A M) :
    A ⊗[frobeniusSubring A p] (conn.horizontalSubmodule p) →ₗ[A] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦
        { toFun := fun m ↦ a • m.1
          map_add' := fun x y ↦ smul_add a x.1 y.1
          map_smul' := fun c x ↦ by
            change a • (c.1 • x.1) = c.1 • (a • x.1); rw [smul_smul, mul_comm, ← smul_smul] }
      map_add' := fun a b ↦ LinearMap.ext fun m ↦ add_smul a b m.1
      map_smul' := fun a b ↦ LinearMap.ext fun m ↦ by
        change (a * b) • m.1 = a • (b • m.1); rw [mul_smul] }
@[simp, grind =] theorem cartierEval_tmul {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    (conn : DerivationConnection R A M) (a : A) (m : conn.horizontalSubmodule p) :
    cartierEval R A p conn (a ⊗ₜ[frobeniusSubring A p] m) = a • m.1 := by rfl

/-- `cartierEval` intertwines `∇^{can}` with `∇`. -/
theorem cartierEval_intertwines {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    (conn : DerivationConnection R A M) (D : Derivation R A A)
    (z : A ⊗[frobeniusSubring A p] (conn.horizontalSubmodule p)) :
    conn D (cartierEval R A p conn z) = cartierEval R A p conn
      (cartierCanonicalConnection R A p (conn.horizontalSubmodule p) D z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ m =>
    simp only [cartierEval_tmul, cartierCanonicalConnection_tmul, conn.leibniz, m.2 D,
      smul_zero, add_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Canonical `A^p`-linear unit map `M₀ →ₗ[A^p] (A ⊗[A^p] M₀)^{∇^{can}}`, `m₀ ↦ 1 ⊗ₜ m₀`. -/
def cartierUnit (M₀ : Type*) [AddCommGroup M₀] [Module (frobeniusSubring A p) M₀] :
    M₀ →ₗ[frobeniusSubring A p]
      (cartierCanonicalConnection R A p M₀).horizontalSubmodule p where
  toFun m₀ := ⟨1 ⊗ₜ[frobeniusSubring A p] m₀, fun D ↦ by
    simp [cartierCanonicalConnection_tmul, D.map_one_eq_zero]⟩
  map_add' x y := Subtype.ext (TensorProduct.tmul_add 1 x y)
  map_smul' c x := Subtype.ext (by
    change (1 : A) ⊗ₜ[frobeniusSubring A p] (c • x) = c • ((1 : A) ⊗ₜ[frobeniusSubring A p] x)
    rw [TensorProduct.tmul_smul])
@[simp, grind =] theorem cartierUnit_apply {M₀ : Type*} [AddCommGroup M₀]
    [Module (frobeniusSubring A p) M₀] (m₀ : M₀) :
    (cartierUnit R A p M₀ m₀).1 = (1 : A) ⊗ₜ[frobeniusSubring A p] m₀ := by rfl

/-- A finite `p`-basis `x₁, …, x_n` of `A` over `A^p` with commuting dual `R`-derivations. -/
structure FinitePBasis (n : ℕ) where
  /-- Coordinate generators `x_i ∈ A`. -/
  coord : Fin n → A
  /-- Dual derivations `∂_i : Derivation R A A`. -/
  deriv : Fin n → Derivation R A A
  /-- Duality relation `∂_i(x_j) = δ_{ij}`. -/
  deriv_coord : ∀ i j : Fin n, deriv i (coord j) = if i = j then 1 else 0
  /-- Pairwise commutativity `[∂_i, ∂_j] = 0`. -/
  deriv_comm : ∀ i j : Fin n, ⁅deriv i, deriv j⁆ = 0
  /-- `p`-nilpotence `∂_i^[p] = 0`. -/
  deriv_pow_prime : ∀ (i : Fin n) (a : A), (deriv i : A → A)^[p] a = 0
  /-- Universal derivation spanning `D(a) = ∑_i D(x_i) ∂_i(a)`. -/
  derivation_eq_sum : ∀ (D : Derivation R A A) (a : A),
    D a = ∑ i : Fin n, D (coord i) * deriv i a
  /-- Kernel of all `∂_i` equals `A^p`. -/
  mem_frobenius_of_deriv_eq_zero : ∀ c : A,
    (∀ i : Fin n, deriv i c = 0) → c ∈ frobeniusSubring A p
section CartierProjector
variable {R A p}
private def invFactCharP (k : ℕ) : A :=
  ZMod.castHom (dvd_refl p) A (((k.factorial : ZMod p))⁻¹)
private theorem invFactCharP_mem_frobenius (k : ℕ) :
    invFactCharP (A := A) (p := p) k ∈ frobeniusSubring A p := by
  refine (mem_frobeniusSubring_iff A p).mpr ⟨invFactCharP (A := A) (p := p) k, ?_⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [invFactCharP, ← map_pow, ZMod.pow_card]
private theorem natCast_factorial_mul_invFactCharP {k : ℕ} (hk : k < p) :
    (k.factorial : A) * invFactCharP (A := A) (p := p) k = 1 := by
  have hp : p.Prime := Fact.out
  have hne : (k.factorial : ZMod p) ≠ 0 := fun h0 ↦
    (by rw [hp.dvd_factorial]; omega : ¬ p ∣ k.factorial)
      ((ZMod.natCast_eq_zero_iff k.factorial p).mp h0)
  have : NeZero p := ⟨hp.ne_zero⟩
  simpa [invFactCharP, map_mul, map_one, map_natCast] using
    congrArg (ZMod.castHom (dvd_refl p) A) (mul_inv_cancel₀ hne)
private theorem invFactCharP_zero : invFactCharP (A := A) (p := p) 0 = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; simp [invFactCharP]
private theorem succ_mul_invFactCharP {k : ℕ} (hk : k + 1 < p) :
    ((k + 1 : ℕ) : A) * invFactCharP (A := A) (p := p) (k + 1) =
      invFactCharP (A := A) (p := p) k := by
  have h1 := natCast_factorial_mul_invFactCharP (A := A) (p := p) hk
  have h2 := natCast_factorial_mul_invFactCharP (A := A) (p := p) (Nat.lt_of_succ_lt hk)
  rw [Nat.factorial_succ, Nat.cast_mul] at h1
  calc ((k + 1 : ℕ) : A) * invFactCharP (A := A) (p := p) (k + 1)
      = ((k + 1 : ℕ) : A) * invFactCharP (A := A) (p := p) (k + 1) *
          ((k.factorial : A) * invFactCharP (A := A) (p := p) k) := by rw [h2, mul_one]
    _ = (((k + 1 : ℕ) : A) * (k.factorial : A) * invFactCharP (A := A) (p := p) (k + 1)) *
          invFactCharP (A := A) (p := p) k := by ring
    _ = invFactCharP (A := A) (p := p) k := by rw [h1, one_mul]
private theorem invFactCharP_mul_invFactCharP {j k : ℕ} (hjk : j + k < p) :
    invFactCharP (A := A) (p := p) j * invFactCharP (A := A) (p := p) k =
      ((j + k).choose j : A) * invFactCharP (A := A) (p := p) (j + k) := by
  have hj := natCast_factorial_mul_invFactCharP (A := A) (p := p) (by omega : j < p)
  have hk := natCast_factorial_mul_invFactCharP (A := A) (p := p) (by omega : k < p)
  have hsum := natCast_factorial_mul_invFactCharP (A := A) (p := p) hjk
  have hch : (((j + k).choose j : ℕ) : A) * (j.factorial : A) * (k.factorial : A) =
      ((j + k).factorial : A) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
    rw [Nat.add_sub_cancel_left] at hnat; rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
  calc invFactCharP (A := A) (p := p) j * invFactCharP (A := A) (p := p) k
      = invFactCharP (A := A) (p := p) j * invFactCharP (A := A) (p := p) k *
          ((((j + k).choose j : A) * (j.factorial : A) * (k.factorial : A)) *
            invFactCharP (A := A) (p := p) (j + k)) := by rw [hch, hsum, mul_one]
    _ = ((j + k).choose j : A) * ((j.factorial : A) * invFactCharP (A := A) (p := p) j) *
          ((k.factorial : A) * invFactCharP (A := A) (p := p) k) *
          invFactCharP (A := A) (p := p) (j + k) := by ring
    _ = ((j + k).choose j : A) * invFactCharP (A := A) (p := p) (j + k) := by rw [hj, hk]; ring
section OneVar
variable {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
private theorem conn_pow_smul_horizontal (conn : DerivationConnection R A M) (D : Derivation R A A)
    {m : M} (hm : conn D m = 0) :
    ∀ (k : ℕ) (a : A), (conn D ^ k) (a • m) =
      ((DerivationConnection.trivialConnection R A D ^ k) a) • m
  | 0, _ => rfl
  | k + 1, a => by
    rw [pow_succ', mul_apply_eq_comp, conn_pow_smul_horizontal conn D hm k a, conn.leibniz, hm,
      smul_zero, add_zero, pow_succ', mul_apply_eq_comp]; rfl
private def oneVarProjector (conn : DerivationConnection R A M) (x : A) (D : Derivation R A A)
    (m : M) : M :=
  ∑ k ∈ Finset.range p, (invFactCharP (A := A) (p := p) k * (-x) ^ k) • (conn D ^ k) m
private theorem oneVarProjector_add (conn : DerivationConnection R A M) (x : A)
    (D : Derivation R A A) (m₁ m₂ : M) :
    oneVarProjector (p := p) conn x D (m₁ + m₂) =
      oneVarProjector (p := p) conn x D m₁ + oneVarProjector (p := p) conn x D m₂ := by
  simp only [oneVarProjector, map_add, smul_add, Finset.sum_add_distrib]
private theorem oneVarProjector_smul_horizontal (conn : DerivationConnection R A M) (x : A)
    (D : Derivation R A A) (a : A) {m : M} (hm : conn D m = 0) :
    oneVarProjector (p := p) conn x D (a • m) =
      (oneVarProjector (p := p) (DerivationConnection.trivialConnection R A) x D a) • m := by
  simp only [oneVarProjector, conn_pow_smul_horizontal conn D hm, Finset.sum_smul, smul_smul,
    smul_eq_mul]
private theorem nabla_oneVarProjector_eq_zero (conn : DerivationConnection R A M) {x : A}
    {D : Derivation R A A} (hx : D x = 1) (hnil : (conn D ^ p) = 0) (m : M) :
    conn D (oneVarProjector (p := p) conn x D m) = 0 := by
  rw [oneVarProjector, map_sum]
  have hterm : ∀ k ∈ Finset.range p,
      conn D ((invFactCharP (A := A) (p := p) k * (-x) ^ k) • (conn D ^ k) m) =
        D (invFactCharP (A := A) (p := p) k * (-x) ^ k) • (conn D ^ k) m +
          (invFactCharP (A := A) (p := p) k * (-x) ^ k) • (conn D ^ (k + 1)) m := fun k _ ↦ by
    rw [conn.leibniz, pow_succ', mul_apply_eq_comp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  rw [congrArg Finset.range hq,
    Finset.sum_range_succ'
      (fun k ↦ D (invFactCharP (A := A) (p := p) k * (-x) ^ k) • (conn D ^ k) m),
    Finset.sum_range_succ
      (fun k ↦ (invFactCharP (A := A) (p := p) k * (-x) ^ k) • (conn D ^ (k + 1)) m)]
  have h0 : D (invFactCharP (A := A) (p := p) 0 * (-x) ^ 0) = 0 := by
    rw [invFactCharP_zero, pow_zero, mul_one, D.map_one_eq_zero]
  have htop : (conn D ^ (q + 1)) m = 0 := by
    rw [show q + 1 = p from hq.symm, hnil, LinearMap.zero_apply]
  rw [h0, zero_smul, add_zero, htop, smul_zero, add_zero]
  have hcancel : ∀ k ∈ Finset.range q,
      D (invFactCharP (A := A) (p := p) (k + 1) * (-x) ^ (k + 1)) • (conn D ^ (k + 1)) m =
        -((invFactCharP (A := A) (p := p) k * (-x) ^ k) • (conn D ^ (k + 1)) m) := fun k hk ↦ by
    have hk_lt : k + 1 < p := by have := Finset.mem_range.mp hk; omega
    have hinv0 :=
      derivation_apply_of_mem_frobeniusSubring A p D (invFactCharP_mem_frobenius (k + 1))
    rw [D.leibniz, hinv0, smul_zero, add_zero, smul_eq_mul, D.leibniz_pow, map_neg, hx,
      Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, ← neg_smul]
    congr 1
    calc invFactCharP (A := A) (p := p) (k + 1) * (((k + 1 : ℕ) : A) * ((-x) ^ k * -1))
        = -((((k + 1 : ℕ) : A) * invFactCharP (A := A) (p := p) (k + 1)) * (-x) ^ k) := by ring
      _ = -(invFactCharP (A := A) (p := p) k * (-x) ^ k) := by rw [succ_mul_invFactCharP hk_lt]
  rw [Finset.sum_congr rfl hcancel, Finset.sum_neg_distrib, neg_add_cancel]
private theorem oneVarProjector_commute_other (conn : DerivationConnection R A M) {x : A}
    {D D' : Derivation R A A} (hx : D' x = 0)
    (hcomm : ∀ m, conn D' (conn D m) = conn D (conn D' m)) (m : M) :
    conn D' (oneVarProjector (p := p) conn x D m) =
      oneVarProjector (p := p) conn x D (conn D' m) := by
  have hpow_comm : ∀ (k : ℕ) (v : M),
      conn D' ((conn D ^ k) v) = (conn D ^ k) (conn D' v) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro v; rw [pow_succ', mul_apply_eq_comp, hcomm, ih, mul_apply_eq_comp]
  have hcoeff : ∀ k : ℕ, D' (invFactCharP (A := A) (p := p) k * (-x) ^ k) = 0 := fun k ↦ by
    rw [D'.leibniz, derivation_apply_of_mem_frobeniusSubring A p D' (invFactCharP_mem_frobenius k),
      smul_zero, add_zero, D'.leibniz_pow, map_neg, hx, neg_zero, smul_zero, smul_zero, smul_zero]
  rw [oneVarProjector, oneVarProjector, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [conn.leibniz, hcoeff k, zero_smul, zero_add, hpow_comm]
private theorem oneVarProjector_eq_self_of_nabla_eq_zero (conn : DerivationConnection R A M)
    (x : A) (D : Derivation R A A) {m : M} (hm : conn D m = 0) :
    oneVarProjector (p := p) conn x D m = m := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  rw [oneVarProjector, congrArg Finset.range hq, Finset.sum_range_succ',
    Finset.sum_eq_zero fun k _ ↦ by
      rw [pow_succ (conn D) k, mul_apply_eq_comp, hm, map_zero, smul_zero],
    zero_add, invFactCharP_zero, pow_zero, mul_one, pow_zero, one_apply_eq_self, one_smul]
private theorem oneVar_taylor (conn : DerivationConnection R A M) (x : A) (D : Derivation R A A)
    (hnil : (conn D ^ p) = 0) (m : M) :
    ∑ j ∈ Finset.range p, (invFactCharP (A := A) (p := p) j * x ^ j) •
        oneVarProjector (p := p) conn x D ((conn D ^ j) m) = m := by
  let c : ℕ → ℕ → A := fun j k ↦
    invFactCharP (A := A) (p := p) j * invFactCharP (A := A) (p := p) k *
    x ^ j * (-x) ^ k
  have hpow_ge : ∀ r, p ≤ r → (conn D ^ r) m = 0 := fun r hr ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [pow_add, mul_apply_eq_comp, hnil, LinearMap.zero_apply]
  have hexp : ∀ j ∈ Finset.range p,
      (invFactCharP (A := A) (p := p) j * x ^ j) •
        oneVarProjector (p := p) conn x D ((conn D ^ j) m) =
        ∑ k ∈ Finset.range p, c j k • (conn D ^ (j + k)) m := fun j _ ↦ by
    rw [oneVarProjector, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_smul, ← mul_apply_eq_comp, ← pow_add, add_comm k j]; congr 1; simp only [c]; ring
  rw [Finset.sum_congr rfl hexp]
  have hsplit : ∀ j ∈ Finset.range p,
      ∑ k ∈ Finset.range p, c j k • (conn D ^ (j + k)) m =
        ∑ r ∈ Finset.range p, if j ≤ r then c j (r - j) • (conn D ^ r) m else 0 := fun j hj ↦ by
    have hj_lt : j < p := Finset.mem_range.mp hj
    have h1 : ∑ k ∈ Finset.range p, c j k • (conn D ^ (j + k)) m =
        ∑ k ∈ Finset.range (p - j), c j k • (conn D ^ (j + k)) m := by
      symm; refine Finset.sum_subset (Finset.range_mono (Nat.sub_le p j)) fun k hk hnot ↦ ?_
      rw [hpow_ge (j + k) (by simp only [Finset.mem_range] at hk hnot; omega), smul_zero]
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ j + k)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨r - j, Finset.mem_range.mpr (by omega), by omega⟩) (fun _ _ ↦ by simp)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  have hregroup : ∀ r ∈ Finset.range p,
      ∑ j ∈ Finset.range p, (if j ≤ r then c j (r - j) • (conn D ^ r) m else 0) =
        (∑ j ∈ Finset.range (r + 1), c j (r - j)) • (conn D ^ r) m := fun r hr ↦ by
    have hr_lt : r < p := Finset.mem_range.mp hr
    rw [Finset.sum_smul, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hregroup]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  rw [hq, Finset.sum_range_succ']
  have hvanish : ∀ r ∈ Finset.range q, (∑ j ∈ Finset.range (r + 2), c j (r + 1 - j)) = 0 := by
    intro r hr; have hr_lt : r + 1 < p := by have := Finset.mem_range.mp hr; omega
    have hpt : ∀ j ∈ Finset.range (r + 2), c j (r + 1 - j) =
        invFactCharP (A := A) (p := p) (r + 1) *
          (x ^ j * (-x) ^ (r + 1 - j) * ((r + 1).choose j : A)) := by
      intro j hj; have hj_le : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmul := invFactCharP_mul_invFactCharP (A := A) (p := p) (j := j) (k := r + 1 - j)
        (by omega)
      rw [Nat.add_sub_of_le hj_le] at hmul; simp only [c]
      calc _ = (invFactCharP (A := A) (p := p) j * invFactCharP (A := A) (p := p) (r + 1 - j)) *
            (x ^ j * (-x) ^ (r + 1 - j)) := by ring
        _ = (((r + 1).choose j : A) * invFactCharP (A := A) (p := p) (r + 1)) *
            (x ^ j * (-x) ^ (r + 1 - j)) := by rw [hmul]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, ← add_pow x (-x) (r + 1), add_neg_cancel,
      zero_pow (Nat.succ_ne_zero r), mul_zero]
  rw [Finset.sum_eq_zero fun r hr ↦ by rw [hvanish r hr, zero_smul], zero_add]
  simp [c, invFactCharP_zero]
private def multiProjector {n : ℕ} (B : FinitePBasis R A p n) (conn : DerivationConnection R A M) :
    ∀ k : ℕ, k ≤ n → M → M
  | 0, _, m => m
  | k + 1, hk, m =>
      oneVarProjector (p := p) conn (B.coord ⟨k, hk⟩) (B.deriv ⟨k, hk⟩)
        (multiProjector B conn k (Nat.le_of_lt hk) m)
private theorem multiProjector_add {n : ℕ} (B : FinitePBasis R A p n)
    (conn : DerivationConnection R A M) :
    ∀ (k : ℕ) (hk : k ≤ n) (m₁ m₂ : M),
      multiProjector B conn k hk (m₁ + m₂) =
        multiProjector B conn k hk m₁ + multiProjector B conn k hk m₂
  | 0, _, _, _ => rfl
  | k + 1, hk, _, _ => by
      simp only [multiProjector, multiProjector_add B conn k (Nat.le_of_lt hk), oneVarProjector_add]
private theorem multiProjector_smul_horizontal {n : ℕ} (B : FinitePBasis R A p n)
    (conn : DerivationConnection R A M) (a : A) {m : M} (hm : m ∈ conn.horizontalSubmodule p) :
    ∀ (k : ℕ) (hk : k ≤ n),
      multiProjector B conn k hk (a • m) =
        (multiProjector B (DerivationConnection.trivialConnection R A) k hk a) • m
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [multiProjector, multiProjector_smul_horizontal B conn a hm k (Nat.le_of_lt hk)]
      exact oneVarProjector_smul_horizontal conn _ _ _ (hm _)
private theorem multiProjector_eq_self_of_horizontal {n : ℕ} (B : FinitePBasis R A p n)
    (conn : DerivationConnection R A M) {m : M} (hm : ∀ i : Fin n, conn (B.deriv i) m = 0) :
    ∀ (k : ℕ) (hk : k ≤ n), multiProjector B conn k hk m = m
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [multiProjector, multiProjector_eq_self_of_horizontal B conn hm k (Nat.le_of_lt hk)]
      exact oneVarProjector_eq_self_of_nabla_eq_zero _ _ _ (hm ⟨k, hk⟩)
private theorem nabla_deriv_pow_prime_eq_zero {n : ℕ} (B : FinitePBasis R A p n)
    {conn : DerivationConnection R A M} (hz : conn.IsZeroPCurvature p) (i : Fin n) :
    (conn (B.deriv i) ^ p) = 0 := by
  have hdp : derivationPowPrime A p (B.deriv i) = 0 := by ext a; exact B.deriv_pow_prime i a
  apply LinearMap.ext; intro m
  have h0 := LinearMap.congr_fun (hz (B.deriv i)) m
  rwa [DerivationConnection.pCurvature_apply, hdp, map_zero, LinearMap.zero_apply, sub_zero] at h0
private theorem nabla_deriv_comm {n : ℕ} (B : FinitePBasis R A p n)
    {conn : DerivationConnection R A M} (hflat : conn.IsFlat) (i j : Fin n) (m : M) :
    conn (B.deriv i) (conn (B.deriv j) m) = conn (B.deriv j) (conn (B.deriv i) m) := by
  have h0 := hflat (B.deriv i) (B.deriv j) m
  rw [B.deriv_comm i j, map_zero, LinearMap.zero_apply] at h0
  exact sub_eq_zero.mp h0.symm
private theorem nabla_multiProjector_eq_zero {n : ℕ} (B : FinitePBasis R A p n)
    {conn : DerivationConnection R A M} (hflat : conn.IsFlat) (hz : conn.IsZeroPCurvature p) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n), i.1 < k →
      ∀ m : M, conn (B.deriv i) (multiProjector B conn k hk m) = 0
  | 0, _, i, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, hi, m => by
      simp only [multiProjector]
      by_cases hik : i.1 = k
      · rw [(Fin.ext hik : i = ⟨k, hk⟩)]
        exact nabla_oneVarProjector_eq_zero conn (by simp [B.deriv_coord])
          (nabla_deriv_pow_prime_eq_zero B hz ⟨k, hk⟩) _
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ hik (congrArg Fin.val h)
        have hdx : B.deriv i (B.coord ⟨k, hk⟩) = 0 := by simp [B.deriv_coord, hne]
        rw [oneVarProjector_commute_other conn hdx (nabla_deriv_comm B hflat i ⟨k, hk⟩),
          nabla_multiProjector_eq_zero B hflat hz k (Nat.le_of_lt hk) i (by omega) m]
        simp [oneVarProjector]
private theorem multiProjector_commute_pow {n : ℕ} (B : FinitePBasis R A p n)
    {conn : DerivationConnection R A M} (hflat : conn.IsFlat) (idx : Fin n) :
    ∀ (t : ℕ) (ht : t ≤ idx.1) (r : ℕ) (v : M),
      multiProjector B conn t (ht.trans idx.2.le) ((conn (B.deriv idx) ^ r) v) =
        (conn (B.deriv idx) ^ r) (multiProjector B conn t (ht.trans idx.2.le) v)
  | 0, _, _, _ => rfl
  | t + 1, ht, r, v => by
      have hne : idx ≠ ⟨t, ht.trans idx.2.le⟩ :=
        fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt ht)
      have hdx : B.deriv idx (B.coord ⟨t, ht.trans idx.2.le⟩) = 0 := by simp [B.deriv_coord, hne]
      simp only [multiProjector, multiProjector_commute_pow B hflat idx t (Nat.le_of_lt ht) r v]
      have hiter : ∀ (s : ℕ) (w : M),
          oneVarProjector (p := p) conn (B.coord ⟨t, ht.trans idx.2.le⟩)
            (B.deriv ⟨t, ht.trans idx.2.le⟩) ((conn (B.deriv idx) ^ s) w) =
          (conn (B.deriv idx) ^ s) (oneVarProjector (p := p) conn (B.coord ⟨t, ht.trans idx.2.le⟩)
            (B.deriv ⟨t, ht.trans idx.2.le⟩) w) := fun s ↦ by
        induction s with
        | zero => intro _; rfl
        | succ s ihs =>
          intro w
          rw [pow_succ', mul_apply_eq_comp, ← oneVarProjector_commute_other conn hdx
              (nabla_deriv_comm B hflat idx ⟨t, ht.trans idx.2.le⟩), ihs, mul_apply_eq_comp]
      exact hiter r _
private theorem mem_horizontal_of_deriv_eq_zero {n : ℕ} (B : FinitePBasis R A p n)
    {conn : DerivationConnection R A M} {m : M} (hm : ∀ i : Fin n, conn (B.deriv i) m = 0) :
    m ∈ conn.horizontalSubmodule p := by
  intro D
  have hD_sum : ∀ (s : Finset (Fin n)) (a : A),
      (∑ i ∈ s, D (B.coord i) • B.deriv i) a = ∑ i ∈ s, D (B.coord i) * B.deriv i a := fun s a ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]; rfl
  have hD : D = ∑ i : Fin n, D (B.coord i) • B.deriv i := by ext a; rw [B.derivation_eq_sum, hD_sum]
  rw [hD]
  have hsum : ∀ (s : Finset (Fin n)),
      conn (∑ i ∈ s, D (B.coord i) • B.deriv i) m =
        ∑ i ∈ s, D (B.coord i) • conn (B.deriv i) m := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp [map_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, conn.map_add_apply, conn.map_smul_left, ih, Finset.sum_insert ha]
  rw [hsum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hm i, smul_zero]
private def multiNabla {n : ℕ} (B : FinitePBasis R A p n) (conn : DerivationConnection R A M)
    (α : Fin n → Fin p) : ∀ k : ℕ, k ≤ n → M → M
  | 0, _, m => m
  | k + 1, hk, m =>
      (conn (B.deriv ⟨k, hk⟩) ^ (α ⟨k, hk⟩).1) (multiNabla B conn α k (Nat.le_of_lt hk) m)
private theorem multiNabla_add {n : ℕ} (B : FinitePBasis R A p n)
    (conn : DerivationConnection R A M) (α : Fin n → Fin p) :
    ∀ (k : ℕ) (hk : k ≤ n) (u v : M),
      multiNabla B conn α k hk (u + v) = multiNabla B conn α k hk u + multiNabla B conn α k hk v
  | 0, _, _, _ => rfl
  | k + 1, hk, _, _ => by simp [multiNabla, multiNabla_add B conn α k (Nat.le_of_lt hk), map_add]
private theorem multiNabla_smul_horizontal {n : ℕ} (B : FinitePBasis R A p n)
    (conn : DerivationConnection R A M) (α : Fin n → Fin p) (a : A) {m : M}
    (hm : m ∈ conn.horizontalSubmodule p) :
    ∀ (k : ℕ) (hk : k ≤ n),
      multiNabla B conn α k hk (a • m) =
        (multiNabla B (DerivationConnection.trivialConnection R A) α k hk a) • m
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [multiNabla, multiNabla_smul_horizontal B conn α a hm k (Nat.le_of_lt hk)]
      exact conn_pow_smul_horizontal conn _ (hm _) _ _
private def pBasisMonomial {n : ℕ} (B : FinitePBasis R A p n) {k : ℕ} (hk : k ≤ n)
    (α : Fin k → Fin p) : A :=
  ∏ i : Fin k,
    invFactCharP (A := A) (p := p) (α i).1 * B.coord ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ ^ (α i).1
private def extendMultiIdx {n k : ℕ} (α : Fin k → Fin p) : Fin n → Fin p :=
  fun j ↦ if h : j.1 < k then α ⟨j.1, h⟩ else ⟨0, (Fact.out : p.Prime).pos⟩
private theorem extendMultiIdx_self {n : ℕ} (α : Fin n → Fin p) :
    extendMultiIdx (p := p) (n := n) α = α := by ext j; simp [extendMultiIdx, j.2]
private theorem multi_taylor {n : ℕ} (B : FinitePBasis R A p n) {conn : DerivationConnection R A M}
    (hflat : conn.IsFlat) (hz : conn.IsZeroPCurvature p) :
    ∀ (k : ℕ) (hk : k ≤ n) (m : M),
      ∑ α : Fin k → Fin p, pBasisMonomial B hk α •
        multiProjector B conn k hk (multiNabla B conn (extendMultiIdx α) k hk m) = m
  | 0, _, m => by simp [pBasisMonomial, multiProjector, multiNabla]
  | k + 1, hk, m => by
      let idx : Fin n := ⟨k, hk⟩
      let hequiv : (Fin (k + 1) → Fin p) ≃ (Fin k → Fin p) × Fin p :=
        { toFun := fun α ↦ (fun i ↦ α i.castSucc, α (Fin.last k))
          invFun := fun p' ↦ Fin.snoc p'.1 p'.2
          left_inv := fun α ↦ by ext i; cases i using Fin.lastCases <;> simp
          right_inv := fun ⟨α', j⟩ ↦ by ext i <;> simp }
      rw [← Equiv.sum_comp hequiv.symm, Fintype.sum_prod_type]
      have hinner : ∀ α' : Fin k → Fin p,
          ∑ j : Fin p, pBasisMonomial B hk (hequiv.symm (α', j)) •
            multiProjector B conn (k + 1) hk
              (multiNabla B conn (extendMultiIdx (hequiv.symm (α', j))) (k + 1) hk m) =
          pBasisMonomial B (Nat.le_of_lt hk) α' •
            multiProjector B conn k (Nat.le_of_lt hk)
              (multiNabla B conn (extendMultiIdx α') k (Nat.le_of_lt hk) m) := fun α' ↦ by
        have hterm : ∀ j : Fin p,
            pBasisMonomial B hk (hequiv.symm (α', j)) •
              multiProjector B conn (k + 1) hk
                (multiNabla B conn (extendMultiIdx (hequiv.symm (α', j))) (k + 1) hk m) =
            pBasisMonomial B (Nat.le_of_lt hk) α' •
              ((invFactCharP (A := A) (p := p) j.1 * B.coord idx ^ j.1) •
                oneVarProjector (p := p) conn (B.coord idx) (B.deriv idx)
                  ((conn (B.deriv idx) ^ j.1) (multiProjector B conn k (Nat.le_of_lt hk)
                    (multiNabla B conn (extendMultiIdx α') k (Nat.le_of_lt hk) m)))) := fun j ↦ by
          rw [show hequiv.symm (α', j) = Fin.snoc α' j from rfl]
          simp only [pBasisMonomial, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          rw [mul_smul]; congr 1; simp only [multiProjector, multiNabla]
          have hmn_eq : ∀ (t : ℕ) (ht : t ≤ k) (v : M),
              multiNabla B conn (extendMultiIdx (Fin.snoc α' j : Fin (k + 1) → Fin p)) t
                (ht.trans (Nat.le_of_lt hk)) v =
              multiNabla B conn (extendMultiIdx α') t (ht.trans (Nat.le_of_lt hk)) v := by
            intro t; induction t with
            | zero => intro _ _; rfl
            | succ t iht =>
              intro ht v; have ht_lt : t < k := ht
              simp only [multiNabla, iht (Nat.le_of_lt ht) v, extendMultiIdx, ht_lt,
                Nat.lt_succ_of_lt ht_lt, ↓reduceDIte]
              have hsn : (Fin.snoc α' j : Fin (k + 1) → Fin p) ⟨t, Nat.lt_succ_of_lt ht_lt⟩ =
                  α' ⟨t, ht_lt⟩ := by
                simpa using Fin.snoc_castSucc (α := fun _ ↦ Fin p) j α' ⟨t, ht_lt⟩
              rw [hsn]
          have hidx_val :
              extendMultiIdx (n := n) (Fin.snoc α' j : Fin (k + 1) → Fin p) idx = j := by
            simp only [extendMultiIdx, idx, Nat.lt_succ_self, ↓reduceDIte]
            exact Fin.snoc_last (α := fun _ ↦ Fin p) j α'
          rw [hidx_val, hmn_eq k le_rfl m, multiProjector_commute_pow B hflat idx k le_rfl j.1]; rfl
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.smul_sum]; congr 1
        rw [Fin.sum_univ_eq_sum_range
          (fun j ↦ (invFactCharP (A := A) (p := p) j * B.coord idx ^ j) •
          oneVarProjector (p := p) conn (B.coord idx) (B.deriv idx) ((conn (B.deriv idx) ^ j)
            (multiProjector B conn k (Nat.le_of_lt hk)
              (multiNabla B conn (extendMultiIdx α') k (Nat.le_of_lt hk) m)))) p,
          oneVar_taylor conn (B.coord idx) (B.deriv idx) (nabla_deriv_pow_prime_eq_zero B hz idx)]
      rw [Finset.sum_congr rfl fun α' _ ↦ hinner α']
      exact multi_taylor B hflat hz k (Nat.le_of_lt hk) m
private def cartierInverse {n : ℕ} (B : FinitePBasis R A p n) {conn : DerivationConnection R A M}
    (hflat : conn.IsFlat) (hz : conn.IsZeroPCurvature p) (m : M) :
    A ⊗[frobeniusSubring A p] (conn.horizontalSubmodule p) :=
  ∑ α : Fin n → Fin p, pBasisMonomial B le_rfl α ⊗ₜ[frobeniusSubring A p]
      ⟨multiProjector B conn n le_rfl (multiNabla B conn α n le_rfl m),
        mem_horizontal_of_deriv_eq_zero B fun i ↦
          nabla_multiProjector_eq_zero B hflat hz n le_rfl i i.2 _⟩
private theorem cartierEval_cartierInverse {n : ℕ} (B : FinitePBasis R A p n)
    {conn : DerivationConnection R A M} (hflat : conn.IsFlat) (hz : conn.IsZeroPCurvature p)
    (m : M) : cartierEval R A p conn (cartierInverse B hflat hz m) = m := by
  rw [cartierInverse, map_sum]
  simpa only [cartierEval_tmul, extendMultiIdx_self] using multi_taylor B hflat hz n le_rfl m
private theorem cartierInverse_cartierEval {n : ℕ} (B : FinitePBasis R A p n)
    {conn : DerivationConnection R A M} (hflat : conn.IsFlat) (hz : conn.IsZeroPCurvature p)
    (z : A ⊗[frobeniusSubring A p] (conn.horizontalSubmodule p)) :
    cartierInverse B hflat hz (cartierEval R A p conn z) = z := by
  have hinv_add : ∀ x y : M, cartierInverse B hflat hz (x + y) =
      cartierInverse B hflat hz x + cartierInverse B hflat hz y := fun x y ↦ by
    simp only [cartierInverse, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← TensorProduct.tmul_add]; congr 1; apply Subtype.ext
    change multiProjector B conn n le_rfl (multiNabla B conn α n le_rfl (x + y)) =
      multiProjector B conn n le_rfl (multiNabla B conn α n le_rfl x) +
        multiProjector B conn n le_rfl (multiNabla B conn α n le_rfl y)
    rw [multiNabla_add, multiProjector_add]
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, hinv_add, hx, hy]
  | tmul a m =>
    rw [cartierEval_tmul, cartierInverse]
    have hterm : ∀ α : Fin n → Fin p,
        pBasisMonomial B le_rfl α ⊗ₜ[frobeniusSubring A p]
          (⟨multiProjector B conn n le_rfl (multiNabla B conn α n le_rfl (a • m.1)),
            mem_horizontal_of_deriv_eq_zero B fun i ↦
              nabla_multiProjector_eq_zero B hflat hz n le_rfl i i.2 _⟩ :
            conn.horizontalSubmodule p) =
        (pBasisMonomial B le_rfl α *
          multiProjector B (DerivationConnection.trivialConnection R A) n le_rfl
            (multiNabla B (DerivationConnection.trivialConnection R A) α n le_rfl a)) ⊗ₜ m :=
      fun α ↦ by
        set c : A := multiProjector B (DerivationConnection.trivialConnection R A) n le_rfl
          (multiNabla B (DerivationConnection.trivialConnection R A) α n le_rfl a)
        have hc_mem : c ∈ frobeniusSubring A p :=
          B.mem_frobenius_of_deriv_eq_zero c fun i ↦
            nabla_multiProjector_eq_zero B (DerivationConnection.trivialConnection_isFlat R A)
              (DerivationConnection.trivialConnection_isZeroPCurvature R A p) n le_rfl i i.2 _
        have hval : (⟨multiProjector B conn n le_rfl (multiNabla B conn α n le_rfl (a • m.1)),
            mem_horizontal_of_deriv_eq_zero B fun i ↦
              nabla_multiProjector_eq_zero B hflat hz n le_rfl i i.2 _⟩ :
            conn.horizontalSubmodule p) = (⟨c, hc_mem⟩ : frobeniusSubring A p) • m := by
          apply Subtype.ext
          change multiProjector B conn n le_rfl (multiNabla B conn α n le_rfl (a • m.1)) = c • m.1
          rw [multiNabla_smul_horizontal B conn α a m.2 n le_rfl,
            multiProjector_smul_horizontal B conn _ m.2 n le_rfl]
        rw [hval, ← TensorProduct.smul_tmul]
        change (c * pBasisMonomial B le_rfl α) ⊗ₜ m = (pBasisMonomial B le_rfl α * c) ⊗ₜ m
        rw [mul_comm]
    rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← TensorProduct.sum_tmul]
    have htayA := multi_taylor B (DerivationConnection.trivialConnection_isFlat R A)
      (DerivationConnection.trivialConnection_isZeroPCurvature R A p) n le_rfl a
    simpa only [extendMultiIdx_self, smul_eq_mul] using
      congrArg (· ⊗ₜ[frobeniusSubring A p] m) htayA
end OneVar
private theorem multiProjector_cartierCanonical_tmul {n : ℕ} (B : FinitePBasis R A p n)
    {M₀ : Type*} [AddCommGroup M₀] [Module (frobeniusSubring A p) M₀] (a : A) (m : M₀) :
    ∀ (k : ℕ) (hk : k ≤ n),
      multiProjector B (cartierCanonicalConnection R A p M₀) k hk
        (a ⊗ₜ[frobeniusSubring A p] m) =
      multiProjector B (DerivationConnection.trivialConnection R A) k hk a ⊗ₜ m
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [multiProjector, multiProjector_cartierCanonical_tmul B a m k (Nat.le_of_lt hk),
        oneVarProjector, cartierCanonicalConnection_pow_tmul]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun _ _ ↦ (TensorProduct.smul_tmul' _ _ _).symm

/-- **Katz's Cartier Descent Theorem (Equivalence of `A^p`-Modules and Flat Zero-`p`-Curvature
Connections).**
1. For any `A^p`-module `M₀`, `∇^{can}` on `A ⊗[A^p] M₀` is flat with vanishing `p`-curvature, and
   `cartierUnit : M₀ →ₗ[A^p] (A ⊗[A^p] M₀)^{∇^{can}}` is bijective under a finite `p`-basis `B`.
2. Conversely, for any flat zero-`p`-curvature connection `(M, ∇)`, `cartierEval` is an `A`-linear
   isomorphism `A ⊗[A^p] M^∇ ≃ₗ[A] M` intertwining `∇^{can}` and `∇`. -/
theorem cartierConnection_pCurvatureZero_descent {n : ℕ} (B : FinitePBasis R A p n) :
    (∀ (M₀ : Type*) [AddCommGroup M₀] [Module (frobeniusSubring A p) M₀],
      (cartierCanonicalConnection R A p M₀).IsFlat ∧
      (cartierCanonicalConnection R A p M₀).IsZeroPCurvature p ∧
      Function.Bijective (cartierUnit R A p M₀)) ∧
    (∀ (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
      (conn : DerivationConnection R A M),
      conn.IsFlat → conn.IsZeroPCurvature p →
      Function.Bijective (cartierEval R A p conn) ∧
      ∀ (D : Derivation R A A) (z : A ⊗[frobeniusSubring A p] (conn.horizontalSubmodule p)),
        conn D (cartierEval R A p conn z) =
          cartierEval R A p conn
            (cartierCanonicalConnection R A p (conn.horizontalSubmodule p) D z)) := by
  let πA : A →ₗ[frobeniusSubring A p] frobeniusSubring A p :=
    { toFun := fun a ↦
        ⟨multiProjector B (DerivationConnection.trivialConnection R A) n le_rfl a,
          B.mem_frobenius_of_deriv_eq_zero _ fun i ↦
            nabla_multiProjector_eq_zero B
              (DerivationConnection.trivialConnection_isFlat R A)
              (DerivationConnection.trivialConnection_isZeroPCurvature R A p) n le_rfl i i.2 a⟩
      map_add' := fun a b ↦
        Subtype.ext (multiProjector_add B (DerivationConnection.trivialConnection R A) n le_rfl a b)
      map_smul' := fun c a ↦ Subtype.ext (by
        have hhor : c.1 ∈ (DerivationConnection.trivialConnection R A).horizontalSubmodule p :=
          fun D ↦ derivation_apply_of_mem_frobeniusSubring A p D c.2
        have := multiProjector_smul_horizontal B (DerivationConnection.trivialConnection R A) a
          hhor n le_rfl
        change multiProjector B (DerivationConnection.trivialConnection R A) n le_rfl (c.1 * a) =
          c.1 * multiProjector B (DerivationConnection.trivialConnection R A) n le_rfl a
        rw [mul_comm c.1 a, mul_comm c.1]; exact this) }
  have hπ1 : πA 1 = 1 := Subtype.ext (multiProjector_eq_self_of_horizontal B
    (DerivationConnection.trivialConnection R A) (fun i ↦ (B.deriv i).map_one_eq_zero) n le_rfl)
  constructor
  · intro M₀ _ _
    let retract : A ⊗[frobeniusSubring A p] M₀ →ₗ[frobeniusSubring A p] M₀ :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun m ↦ πA a • m
              map_add' := fun x y ↦ smul_add _ x y
              map_smul' := fun c x ↦ by simp [smul_smul, mul_comm] }
          map_add' := fun a b ↦ LinearMap.ext fun m ↦ by simp [add_smul]
          map_smul' := fun c a ↦ LinearMap.ext fun m ↦ by simp [mul_smul] }
    refine ⟨cartierCanonicalConnection_isFlat R A p M₀,
      cartierCanonicalConnection_isZeroPCurvature R A p M₀, ?_, ?_⟩
    · intro m₁ m₂ h; simpa [retract, hπ1] using congrArg retract (congrArg Subtype.val h)
    · intro ⟨z, hz⟩
      refine ⟨retract z, Subtype.ext ?_⟩
      have hretract_eq : ∀ w : A ⊗[frobeniusSubring A p] M₀,
          multiProjector B (cartierCanonicalConnection R A p M₀) n le_rfl w =
            (1 : A) ⊗ₜ[frobeniusSubring A p] retract w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | add _ _ hx hy => rw [multiProjector_add, hx, hy, map_add, TensorProduct.tmul_add]
        | tmul a m =>
          rw [multiProjector_cartierCanonical_tmul B a m n le_rfl]
          simp only [retract, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            ← TensorProduct.smul_tmul]
          change (πA a).1 ⊗ₜ[frobeniusSubring A p] m = ((πA a).1 * 1) ⊗ₜ[frobeniusSubring A p] m
          rw [mul_one]
      rw [cartierUnit_apply, ← hretract_eq z,
        multiProjector_eq_self_of_horizontal B (cartierCanonicalConnection R A p M₀)
          (fun i ↦ hz (B.deriv i)) n le_rfl]
  · intro M _ _ _ conn hflat hz
    refine ⟨Function.bijective_iff_has_inverse.mpr ⟨cartierInverse B hflat hz,
      cartierInverse_cartierEval B hflat hz, cartierEval_cartierInverse B hflat hz⟩,
      cartierEval_intertwines R A p conn⟩
end CartierProjector
end CartierDescent

/-! ### Second Fundamental Form and Transversality-Descent Obstruction -/
section SecondFundamentalForm
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M]

/-- The **second fundamental form** of `G : Submodule A M` with respect to `∇`:
`θ_G(D)(g) = Submodule.Quotient.mk (∇ D g) : Derivation R A A →ₗ[A] G →ₗ[A] (M ⧸ G)`. -/
def secondFundamentalForm (conn : DerivationConnection R A M) (G : Submodule A M) :
    Derivation R A A →ₗ[A] G →ₗ[A] (M ⧸ G) where
  toFun D :=
    { toFun := fun g ↦ Submodule.Quotient.mk (conn D g.1)
      map_add' := fun x y ↦ by
        change Submodule.Quotient.mk (p := G) (conn D (x.1 + y.1)) = _
        rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun a g ↦ by
        change Submodule.Quotient.mk (p := G) (conn D (a • g.1)) =
          a • Submodule.Quotient.mk (p := G) (conn D g.1)
        rw [conn.leibniz, Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero G).mpr (G.smul_mem (D a) g.2), zero_add,
          ← Submodule.Quotient.mk_smul] }
  map_add' D₁ D₂ := LinearMap.ext fun g ↦ by
    change Submodule.Quotient.mk (p := G) (conn (D₁ + D₂) g.1) = _
    rw [conn.map_add_apply, Submodule.Quotient.mk_add]; rfl
  map_smul' a D := LinearMap.ext fun g ↦ by
    change Submodule.Quotient.mk (p := G) (conn (a • D) g.1) =
      a • Submodule.Quotient.mk (p := G) (conn D g.1)
    rw [conn.map_smul_left, Submodule.Quotient.mk_smul]
@[simp, grind =] theorem secondFundamentalForm_apply (conn : DerivationConnection R A M)
    (G : Submodule A M) (D : Derivation R A A) (g : G) :
    secondFundamentalForm conn G D g = Submodule.Quotient.mk (conn D g.1) := by rfl

/-- `θ_G = 0` if and only if `G` is `∇`-horizontal (connection-invariant). -/
theorem secondFundamentalForm_eq_zero_iff (conn : DerivationConnection R A M) (G : Submodule A M) :
    secondFundamentalForm conn G = 0 ↔ ∀ (D : Derivation R A A) (g : M), g ∈ G → conn D g ∈ G := by
  constructor
  · intro h D g hg
    simpa [secondFundamentalForm_apply, Submodule.Quotient.mk_eq_zero] using
      LinearMap.congr_fun (LinearMap.congr_fun h D) ⟨g, hg⟩
  · intro h; refine LinearMap.ext fun D ↦ LinearMap.ext fun g ↦ ?_
    simp [secondFundamentalForm_apply, Submodule.Quotient.mk_eq_zero, h D g.1 g.2]

/-- **Transversality-Descent Equivalence:** for a flat zero-`p`-curvature connection `(M, ∇)` over
a ring with a finite `p`-basis `B`, `θ_G = 0` iff `G` is generated over `A` by `G ∩ M^∇`. -/
theorem secondFundamentalForm_eq_zero_iff_descends [IsScalarTower R A M]
    {p n : ℕ} [Fact p.Prime] [CharP A p]
    (B : FinitePBasis R A p n) {conn : DerivationConnection R A M}
    (hflat : conn.IsFlat) (hz : conn.IsZeroPCurvature p) (G : Submodule A M) :
    secondFundamentalForm conn G = 0 ↔
      G = Submodule.span A {m : M | m ∈ G ∧ m ∈ conn.horizontalSubmodule p} := by
  rw [secondFundamentalForm_eq_zero_iff]
  constructor
  · intro hinv; apply le_antisymm
    · intro g hg
      let connG : DerivationConnection R A G :=
        { toLinearMap :=
            { toFun := fun D ↦
                { toFun := fun x ↦ ⟨conn D x.1, hinv D x.1 x.2⟩
                  map_add' := fun x y ↦ Subtype.ext (map_add (conn D) x.1 y.1)
                  map_smul' := fun r x ↦ Subtype.ext (map_smul (conn D) r x.1) }
              map_add' := fun D₁ D₂ ↦ LinearMap.ext fun x ↦
                Subtype.ext (conn.map_add_apply D₁ D₂ x.1)
              map_smul' := fun r D ↦ LinearMap.ext fun x ↦ Subtype.ext (by
                change conn (r • D) x.1 = r • conn D x.1; rw [map_smul, LinearMap.smul_apply]) }
          map_smul_left' := fun a D x ↦ Subtype.ext (conn.map_smul_left a D x.1)
          leibniz' := fun D a x ↦ Subtype.ext (conn.leibniz D a x.1) }
      have hflatG : connG.IsFlat := fun D₁ D₂ x ↦ Subtype.ext (hflat D₁ D₂ x.1)
      have hzG : connG.IsZeroPCurvature p := by
        intro D; apply LinearMap.ext; intro x; apply Subtype.ext
        have hpowG : ∀ k : ℕ, ((connG D ^ k) x).1 = (conn D ^ k) x.1 := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
        have h0 := LinearMap.congr_fun (hz D) x.1
        change ((connG D ^ p) x).1 - (connG (derivationPowPrime A p D) x).1 = 0
        rw [hpowG p]; exact h0
      have hz_eq := cartierEval_cartierInverse B hflatG hzG ⟨g, hg⟩
      have hmem : ∀ w : A ⊗[frobeniusSubring A p] (connG.horizontalSubmodule p),
          (cartierEval R A p connG w).1 ∈
            Submodule.span A {m : M | m ∈ G ∧ m ∈ conn.horizontalSubmodule p} := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul a m =>
          simp only [cartierEval_tmul, Submodule.coe_smul]
          exact Submodule.smul_mem _ a
            (Submodule.subset_span ⟨m.1.2, fun D ↦ congrArg Subtype.val (m.2 D)⟩)
        | add _ _ hx hy => rw [map_add, Submodule.coe_add]; exact Submodule.add_mem _ hx hy
      have := hmem (cartierInverse B hflatG hzG ⟨g, hg⟩); rwa [hz_eq] at this
    · exact Submodule.span_le.mpr fun m hm ↦ hm.1
  · intro hspan D g hg; rw [hspan] at hg ⊢
    refine Submodule.span_induction (fun m hm ↦ by rw [hm.2 D]; exact Submodule.zero_mem _)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a _ hx_mem hx ↦ by
        rw [conn.leibniz]
        exact Submodule.add_mem _ (Submodule.smul_mem _ (D a) hx_mem)
          (Submodule.smul_mem _ a hx)) hg
end SecondFundamentalForm

/-! ### Shepherd-Barron / Langer Slope-Gap Bound and Convergence of `L_max(E)` and `L_min(E)` -/
section LangerBounds

/-- **Shepherd-Barron / Langer Sharp Slope-Gap Bound.**
Along a Harder–Narasimhan filtration `f` with steps `G_i = f_i` and slopes `μ_i`, if a nonvanishing
transversality obstruction `φ : L → L'` maps `f_{i+1}` into a lattice with maximal slope
`≤ μ_{i+1} + α` with image-kernel rank/degree compatibility, then `μ_i - μ_{i+1} ≤ max 0 α`. -/
theorem shepherdBarronLanger_frobeniusSlopeGap_le
    {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L'] [BoundedOrder L'] [Nontrivial L']
    {rk : L → ℕ} {deg : L → ℤ} {rk' : L' → ℕ} {deg' : L' → ℤ}
    {f : LTSeries L} {f' : LTSeries L'}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f)
    (hf' : Order.IsHarderNarasimhanFiltration rk' deg' f')
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg]
    [Order.IsModularRank rk'] [Order.IsConcaveDegree deg']
    {i : ℕ} (hi : i + 1 < f.length) (α : ℚ)
    (hmax' : hnMaxSlope rk' deg' f' (hnLength_pos hf') ≤
      hnStepSlope rk deg f ⟨i + 1, hi⟩ + α)
    (φ : L → L')
    (hker : ∃ k < f ⟨i + 1, Nat.lt_succ_of_lt hi⟩,
      rk (f ⟨i + 1, Nat.lt_succ_of_lt hi⟩) - rk k = rk' (φ (f ⟨i + 1, Nat.lt_succ_of_lt hi⟩)) ∧
      deg (f ⟨i + 1, Nat.lt_succ_of_lt hi⟩) - deg k ≤ deg' (φ (f ⟨i + 1, Nat.lt_succ_of_lt hi⟩)))
    (hne : φ (f ⟨i + 1, Nat.lt_succ_of_lt hi⟩) ≠ ⊥) :
    hnStepSlope rk deg f ⟨i, Nat.lt_of_succ_lt hi⟩ -
      hnStepSlope rk deg f ⟨i + 1, hi⟩ ≤ max 0 α := by
  let idx : Fin f.length := ⟨i, Nat.lt_of_succ_lt hi⟩
  have hpos : ⊥ < φ (f idx.succ) := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨k, hk_lt, hrk_eq, hdeg_le⟩ := hker
  change rk (f idx.succ) - rk k = rk' (φ (f idx.succ)) at hrk_eq
  change deg (f idx.succ) - deg k ≤ deg' (φ (f idx.succ)) at hdeg_le
  have hdet := hf.deg_sub_mul_rk_sub_le idx k
  have hrk_i_lt : rk (f idx.castSucc) < rk (f idx.succ) :=
    Order.IsModularRank.strictMono (f.strictMono Fin.castSucc_lt_succ)
  have hrk_k_lt : rk k < rk (f idx.succ) := Order.IsModularRank.strictMono hk_lt
  have hri_pos : (0 : ℚ) < (rk (f idx.succ) : ℚ) - (rk (f idx.castSucc) : ℚ) := by
    have : (rk (f idx.castSucc) : ℚ) < (rk (f idx.succ) : ℚ) := Nat.cast_lt.mpr hrk_i_lt; linarith
  have hrk_pos : (0 : ℚ) < (rk (f idx.succ) : ℚ) - (rk k : ℚ) := by
    have : (rk k : ℚ) < (rk (f idx.succ) : ℚ) := Nat.cast_lt.mpr hrk_k_lt; linarith
  have hlower : hnStepSlope rk deg f idx ≤
      Order.relLatticeSlope rk (fun z ↦ (deg z : ℚ)) k (f idx.succ) := by
    rw [hnStepSlope_eq_relLatticeSlope, Order.relLatticeSlope_def, Order.relLatticeSlope_def,
      div_le_div_iff₀ hri_pos hrk_pos]
    have hdetQ : ((deg k : ℚ) - (deg (f idx.castSucc) : ℚ)) *
        ((rk (f idx.succ) : ℚ) - (rk (f idx.castSucc) : ℚ)) ≤
        ((deg (f idx.succ) : ℚ) - (deg (f idx.castSucc) : ℚ)) *
        ((rk k : ℚ) - (rk (f idx.castSucc) : ℚ)) := by exact_mod_cast hdet
    nlinarith
  have hmax_φ := latticeSlope_le_hnMaxSlope hf' hpos
  have hrk'_pos : (0 : ℚ) < (rk' (φ (f idx.succ)) : ℚ) :=
    Nat.cast_pos.mpr ((Order.IsModularRank.rk_pos_iff (rk := rk')).mpr hpos)
  have hmid : Order.relLatticeSlope rk (fun z ↦ (deg z : ℚ)) k (f idx.succ) ≤
      Order.latticeSlope rk' (fun z ↦ (deg' z : ℚ)) (φ (f idx.succ)) := by
    rw [Order.relLatticeSlope_def, Order.latticeSlope_def, ← Nat.cast_sub hrk_k_lt.le, hrk_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdeg_le) hrk'_pos.le
  have hα : α ≤ max 0 α := le_max_right 0 α; linarith

/-- Telescoping consecutive slope gaps `μ_i - μ_{i+1} ≤ B` gives `μ_max - μ_min ≤ (rk ⊤ - 1) B`. -/
theorem hnSlopeSpread_le_of_gap_bound
    {L : Type*} [Lattice L] [BoundedOrder L] [Nontrivial L]
    {rk : L → ℕ} {deg : L → ℤ} [Order.IsModularRank rk]
    {f : LTSeries L} (hf : Order.IsHarderNarasimhanFiltration rk deg f)
    {B : ℚ} (hB : 0 ≤ B)
    (hgap : ∀ (i : ℕ) (hi : i + 1 < f.length),
      hnStepSlope rk deg f ⟨i, Nat.lt_of_succ_lt hi⟩ -
        hnStepSlope rk deg f ⟨i + 1, hi⟩ ≤ B) :
    let hpos := hnLength_pos hf
    hnMaxSlope rk deg f hpos - hnMinSlope rk deg f hpos ≤ ((rk ⊤ - 1 : ℕ) : ℚ) * B := by
  intro hpos
  have htel : ∀ k : ℕ, (hk : k < f.length) →
      hnStepSlope rk deg f ⟨0, hpos⟩ - hnStepSlope rk deg f ⟨k, hk⟩ ≤ (k : ℚ) * B := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have h1 := ih (Nat.lt_of_succ_lt hk); have h2 := hgap k hk; push_cast; linarith
  have hlen_le_rk : f.length ≤ rk ⊤ := by
    have hsum := sum_hnStepRank rk hf.1 hf.2.1
    have hge : ∑ _i : Fin f.length, (1 : ℕ) ≤ ∑ i : Fin f.length, hnStepRank rk f i :=
      Finset.sum_le_sum fun i _ ↦ hnStepRank_pos rk f i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hge
    omega
  rw [hnMaxSlope_def, hnMinSlope_def]
  exact le_trans (htel (f.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hlen_le_rk 1)) hB)

/-- **General One-Step Frobenius Pullback Spread Bound.** -/
theorem frobeniusPullback_slopeSpread_oneStep {s : ℕ} (hs : 0 < s) (p : ℕ)
    (r : Fin s → ℕ) (hr : ∀ a, 0 < r a)
    (ν μMax' μMin' : Fin s → ℝ) (ν_min ν_max α M_max M_min : ℝ)
    (hα : 0 ≤ α) (hν_min : ∀ a, ν_min ≤ ν a) (hν_max : ∀ a, ν a ≤ ν_max)
    (hmid_min : ∀ a, μMin' a ≤ (p : ℝ) * ν a) (hmid_max : ∀ a, (p : ℝ) * ν a ≤ μMax' a)
    (hspread : ∀ a, μMax' a - μMin' a ≤ ((r a - 1 : ℕ) : ℝ) * α)
    (hM_max : ∃ a₀ : Fin s, M_max ≤ μMax' a₀)
    (hM_min : ∃ b₀ : Fin s, μMin' b₀ ≤ M_min) :
    M_max - M_min ≤ (p : ℝ) * (ν_max - ν_min) + ((∑ a : Fin s, r a) - 1 : ℕ) * α := by
  obtain ⟨a₀, ha₀⟩ := hM_max; obtain ⟨b₀, hb₀⟩ := hM_min
  set R : ℕ := ∑ a : Fin s, r a
  have hν_le : ν_min ≤ ν_max := le_trans (hν_min ⟨0, hs⟩) (hν_max ⟨0, hs⟩)
  by_cases hab : a₀ = b₀
  · subst hab
    have hra : r a₀ ≤ R := Finset.single_le_sum (fun a _ ↦ Nat.zero_le (r a)) (Finset.mem_univ a₀)
    have hsub : ((r a₀ - 1 : ℕ) : ℝ) ≤ ((R - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_right hra 1)
    have : (0 : ℝ) ≤ (p : ℝ) * (ν_max - ν_min) :=
      mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hν_le)
    nlinarith [hspread a₀]
  · have hpair_le : r a₀ + r b₀ ≤ R := by
      simpa [Finset.sum_pair hab] using
        Finset.sum_le_sum_of_subset (f := r) (Finset.subset_univ ({a₀, b₀} : Finset (Fin s)))
    have h1R : ((r a₀ - 1 : ℕ) : ℝ) + ((r b₀ - 1 : ℕ) : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
      have := hr a₀; have := hr b₀; exact_mod_cast (by omega : (r a₀ - 1) + (r b₀ - 1) ≤ R - 1)
    have hν_diff : (p : ℝ) * (ν a₀ - ν b₀) ≤ (p : ℝ) * (ν_max - ν_min) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (hν_max a₀) (hν_min b₀)) (Nat.cast_nonneg p)
    nlinarith [hmid_min a₀, hmid_max b₀, hspread a₀, hspread b₀]

/-- Normalized maximal slope `p⁻ᵏ μ_max((F^k)^* E)`. -/
noncomputable def normalizedMaxSlope (p : ℕ) (μMax : ℕ → ℝ) (k : ℕ) : ℝ := μMax k / (p : ℝ) ^ k
/-- Definitional unfolding of `normalizedMaxSlope`. -/
theorem normalizedMaxSlope_def (p : ℕ) (μMax : ℕ → ℝ) (k : ℕ) :
    normalizedMaxSlope p μMax k = μMax k / (p : ℝ) ^ k := by rfl
@[simp, grind =] theorem normalizedMaxSlope_zero (p : ℕ) (μMax : ℕ → ℝ) :
    normalizedMaxSlope p μMax 0 = μMax 0 := by simp [normalizedMaxSlope]

/-- Langer's asymptotic maximal slope `L_max(E) = sup_{k ≥ 0} p⁻ᵏ μ_max((F^k)^* E)`. -/
noncomputable def asymptoticMaxSlope (p : ℕ) (μMax : ℕ → ℝ) : ℝ :=
  ⨆ k : ℕ, normalizedMaxSlope p μMax k
/-- Definitional unfolding of `asymptoticMaxSlope`. -/
theorem asymptoticMaxSlope_def (p : ℕ) (μMax : ℕ → ℝ) :
    asymptoticMaxSlope p μMax = ⨆ k : ℕ, normalizedMaxSlope p μMax k := by rfl

/-- Normalized minimal slope `p⁻ᵏ μ_min((F^k)^* E)`. -/
noncomputable def normalizedMinSlope (p : ℕ) (μMin : ℕ → ℝ) (k : ℕ) : ℝ := μMin k / (p : ℝ) ^ k
/-- Definitional unfolding of `normalizedMinSlope`. -/
theorem normalizedMinSlope_def (p : ℕ) (μMin : ℕ → ℝ) (k : ℕ) :
    normalizedMinSlope p μMin k = μMin k / (p : ℝ) ^ k := by rfl
@[simp, grind =] theorem normalizedMinSlope_zero (p : ℕ) (μMin : ℕ → ℝ) :
    normalizedMinSlope p μMin 0 = μMin 0 := by simp [normalizedMinSlope]

/-- Langer's asymptotic minimal slope `L_min(E) = inf_{k ≥ 0} p⁻ᵏ μ_min((F^k)^* E)`. -/
noncomputable def asymptoticMinSlope (p : ℕ) (μMin : ℕ → ℝ) : ℝ :=
  ⨅ k : ℕ, normalizedMinSlope p μMin k
/-- Definitional unfolding of `asymptoticMinSlope`. -/
theorem asymptoticMinSlope_def (p : ℕ) (μMin : ℕ → ℝ) :
    asymptoticMinSlope p μMin = ⨅ k : ℕ, normalizedMinSlope p μMin k := by rfl

/-- **Langer's Monotone Convergence and Effective Upper Bound for `L_max(E)`.** -/
theorem normalizedMaximalSlope_monotoneConverge {p r : ℕ} (hp : 1 < p) (hr : 1 ≤ r)
    (μMax : ℕ → ℝ) (α : ℝ)
    (hmono : ∀ k, (p : ℝ) * μMax k ≤ μMax (k + 1))
    (hstep : ∀ k, μMax (k + 1) ≤ (p : ℝ) * μMax k + ((r : ℝ) - 1) * max 0 α) :
    Monotone (normalizedMaxSlope p μMax) ∧
      (∀ k : ℕ, normalizedMaxSlope p μMax k ≤
        μMax 0 + ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α) ∧
      Filter.Tendsto (normalizedMaxSlope p μMax) Filter.atTop
        (nhds (asymptoticMaxSlope p μMax)) ∧
      μMax 0 ≤ asymptoticMaxSlope p μMax ∧
      asymptoticMaxSlope p μMax ≤
        μMax 0 + ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α := by
  have hpR : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hr1_nonneg : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr; linarith
  set C : ℝ := ((r : ℝ) - 1) * max 0 α
  have hC_nonneg : 0 ≤ C := mul_nonneg hr1_nonneg (le_max_left 0 α)
  have hmon : Monotone (normalizedMaxSlope p μMax) := monotone_nat_of_le_succ fun k ↦ by
    rw [normalizedMaxSlope_def, normalizedMaxSlope_def, pow_succ]
    have hpk := pow_pos hp_pos k; rw [div_le_div_iff₀ hpk (mul_pos hpk hp_pos)]; nlinarith [hmono k]
  have hgeom : ∀ k : ℕ,
      normalizedMaxSlope p μMax k ≤ μMax 0 + C * ((1 - ((p : ℝ)⁻¹) ^ k) / ((p : ℝ) - 1)) := by
    intro k; induction k with
    | zero => simp [normalizedMaxSlope]
    | succ k ih =>
      have hpk1 := pow_pos hp_pos (k + 1)
      have hstep_div : normalizedMaxSlope p μMax (k + 1) ≤
          normalizedMaxSlope p μMax k + C / (p : ℝ) ^ (k + 1) := by
        rw [normalizedMaxSlope_def, normalizedMaxSlope_def]
        have h1 := div_le_div_of_nonneg_right (hstep k) hpk1.le
        have hrew : ((p : ℝ) * μMax k + C) / (p : ℝ) ^ (k + 1) =
            μMax k / (p : ℝ) ^ k + C / (p : ℝ) ^ (k + 1) := by
          rw [pow_succ']; field_simp [hp_pos.ne']
        rwa [hrew] at h1
      have halg : C * ((1 - ((p : ℝ)⁻¹) ^ k) / ((p : ℝ) - 1)) + C / (p : ℝ) ^ (k + 1) =
          C * ((1 - ((p : ℝ)⁻¹) ^ (k + 1)) / ((p : ℝ) - 1)) := by
        rw [inv_pow, inv_pow, pow_succ']; field_simp [hp1_pos.ne', hp_pos.ne']; ring
      linarith
  have hbdd_val : ∀ k : ℕ, normalizedMaxSlope p μMax k ≤
      μMax 0 + ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α := fun k ↦ by
    have hpow_nonneg : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr hp_pos.le) k
    have hmul := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith : 1 - ((p : ℝ)⁻¹) ^ k ≤ 1) hp1_pos.le) hC_nonneg
    have hrew : C * (1 / ((p : ℝ) - 1)) = ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α := by
      simp only [C]; ring
    linarith [hgeom k]
  have hbdd : BddAbove (Set.range (normalizedMaxSlope p μMax)) :=
    ⟨μMax 0 + ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α, by rintro _ ⟨k, rfl⟩; exact hbdd_val k⟩
  exact ⟨hmon, hbdd_val, by rw [asymptoticMaxSlope_def]; exact tendsto_atTop_ciSup hmon hbdd,
    by rw [asymptoticMaxSlope_def, ← normalizedMaxSlope_zero p μMax]; exact le_ciSup hbdd 0,
    by rw [asymptoticMaxSlope_def]; exact ciSup_le hbdd_val⟩

/-- Dual antitone convergence and effective lower bound for `L_min(E)`. -/
theorem normalizedMinimalSlope_antitoneConverge {p r : ℕ} (hp : 1 < p) (hr : 1 ≤ r)
    (μMin : ℕ → ℝ) (α : ℝ)
    (hanti : ∀ k, μMin (k + 1) ≤ (p : ℝ) * μMin k)
    (hstep : ∀ k, (p : ℝ) * μMin k - ((r : ℝ) - 1) * max 0 α ≤ μMin (k + 1)) :
    Antitone (normalizedMinSlope p μMin) ∧
      (∀ k : ℕ, μMin 0 - ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α ≤
        normalizedMinSlope p μMin k) ∧
      Filter.Tendsto (normalizedMinSlope p μMin) Filter.atTop
        (nhds (asymptoticMinSlope p μMin)) ∧
      μMin 0 - ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α ≤ asymptoticMinSlope p μMin ∧
      asymptoticMinSlope p μMin ≤ μMin 0 := by
  have hneg := normalizedMaximalSlope_monotoneConverge hp hr (fun k ↦ -μMin k) α
    (fun k ↦ by linarith [hanti k]) (fun k ↦ by linarith [hstep k])
  have hneg_norm :
      normalizedMaxSlope p (fun k ↦ -μMin k) = fun k ↦ -normalizedMinSlope p μMin k := by
    ext k; simp [normalizedMaxSlope, normalizedMinSlope, neg_div]
  have hneg_lim : asymptoticMaxSlope p (fun k ↦ -μMin k) = -asymptoticMinSlope p μMin := by
    rw [asymptoticMaxSlope_def, asymptoticMinSlope_def, hneg_norm]
    have hbdd_sup : BddAbove (Set.range (fun k ↦ -normalizedMinSlope p μMin k)) := by
      refine ⟨-μMin 0 + ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α, ?_⟩
      rintro _ ⟨k, rfl⟩; have hk := hneg.2.1 k; rw [hneg_norm] at hk; exact hk
    have hbdd_inf : BddBelow (Set.range (normalizedMinSlope p μMin)) := by
      refine ⟨μMin 0 - ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α, ?_⟩
      rintro _ ⟨k, rfl⟩; have hk := hneg.2.1 k; rw [hneg_norm] at hk; linarith
    refine le_antisymm (ciSup_le fun k ↦ neg_le_neg (ciInf_le hbdd_inf k)) ?_
    rw [neg_le]; exact le_ciInf fun k ↦ by have := le_ciSup hbdd_sup k; linarith
  obtain ⟨hmon, hbdd, htend, hge0, hle_ub⟩ := hneg
  rw [hneg_norm] at hmon hbdd htend; rw [hneg_lim] at htend hge0 hle_ub
  refine ⟨fun _ _ hab ↦ neg_le_neg_iff.mp (hmon hab), fun k ↦ by linarith [hbdd k], ?_,
    by linarith, by linarith⟩
  simpa using htend.neg

/-- Sharp asymptotic spread bound `L_max - L_min ≤ μMax 0 - μMin 0 + ((r - 1)/(p - 1)) max 0 α`. -/
theorem asymptoticSlopeSpread_le {p r : ℕ} (hp : 1 < p) (hr : 1 ≤ r)
    (μMax μMin : ℕ → ℝ) (α : ℝ)
    (hmono : ∀ k, (p : ℝ) * μMax k ≤ μMax (k + 1))
    (hanti : ∀ k, μMin (k + 1) ≤ (p : ℝ) * μMin k)
    (hspread : ∀ k, μMax (k + 1) - μMin (k + 1) ≤
      (p : ℝ) * (μMax k - μMin k) + ((r : ℝ) - 1) * max 0 α) :
    asymptoticMaxSlope p μMax - asymptoticMinSlope p μMin ≤
      (μMax 0 - μMin 0) + ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff := normalizedMaximalSlope_monotoneConverge hp hr (fun k ↦ μMax k - μMin k) α
    (fun k ↦ by linarith [hmono k, hanti k]) hspread
  have hpt : ∀ k, normalizedMaxSlope p μMax k - normalizedMinSlope p μMin k ≤
      (μMax 0 - μMin 0) + ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α := fun k ↦ by
    have h1 := hdiff.2.1 k; rw [normalizedMaxSlope_def, sub_div] at h1; exact h1
  have hmon : Monotone (normalizedMaxSlope p μMax) := monotone_nat_of_le_succ fun j ↦ by
    rw [normalizedMaxSlope_def, normalizedMaxSlope_def, pow_succ]
    have hpk := pow_pos hp_pos j; rw [div_le_div_iff₀ hpk (mul_pos hpk hp_pos)]; nlinarith [hmono j]
  have hant : Antitone (normalizedMinSlope p μMin) := antitone_nat_of_succ_le fun j ↦ by
    rw [normalizedMinSlope_def, normalizedMinSlope_def, pow_succ]
    have hpk := pow_pos hp_pos j; rw [div_le_div_iff₀ (mul_pos hpk hp_pos) hpk]; nlinarith [hanti j]
  have hbdd_max : BddAbove (Set.range (normalizedMaxSlope p μMax)) :=
    ⟨(μMax 0 - μMin 0) + ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α + μMin 0, by
      rintro _ ⟨k, rfl⟩; have := hant (Nat.zero_le k); simp at this; linarith [hpt k]⟩
  have hbdd_min : BddBelow (Set.range (normalizedMinSlope p μMin)) :=
    ⟨μMax 0 - ((μMax 0 - μMin 0) + ((r : ℝ) - 1) / ((p : ℝ) - 1) * max 0 α), by
      rintro _ ⟨k, rfl⟩; have := hmon (Nat.zero_le k); simp at this; linarith [hpt k]⟩
  exact le_of_tendsto ((tendsto_atTop_ciSup hmon hbdd_max).sub (tendsto_atTop_ciInf hant hbdd_min))
    (Filter.Eventually.of_forall hpt)
end LangerBounds

/-! ### Concrete Non-Degenerate Witness on `(ZMod p)[X]` -/
section Witnesses

/-- Polynomial differentiation on `(ZMod p)[X]` as a `(ZMod p)`-derivation. -/
noncomputable def zmodPolyDerivative (p : ℕ) :
    Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)) where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' f g := by simp only [Polynomial.derivative_mul, smul_eq_mul]; ring
@[simp, grind =] theorem zmodPolyDerivative_apply (p : ℕ) (f : Polynomial (ZMod p)) :
    zmodPolyDerivative p f = Polynomial.derivative f := by rfl

/-- Concrete `FinitePBasis` witness on `(ZMod p)[X]` with `n = 1`, `coord 0 = X`, and
`deriv 0 = Polynomial.derivative` for every prime `p`. -/
noncomputable def polynomialFinitePBasis (p : ℕ) [Fact p.Prime] :
    FinitePBasis (ZMod p) (Polynomial (ZMod p)) p 1 where
  coord _ := Polynomial.X
  deriv _ := zmodPolyDerivative p
  deriv_coord i j := by simp [Subsingleton.elim i j]
  deriv_comm _ _ := by simp
  deriv_pow_prime _ f := by
    have hiter : ∀ k : ℕ, (zmodPolyDerivative p : Polynomial (ZMod p) → Polynomial (ZMod p))^[k] f =
        Polynomial.derivative^[k] f := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
    rw [hiter]; ext m; rw [Polynomial.coeff_iterate_derivative]
    have hp : p.Prime := Fact.out
    obtain ⟨c, hc⟩ := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos le_rfl) ((m + p).choose p)
    rw [← Nat.descFactorial_eq_factorial_mul_choose] at hc
    rw [hc, nsmul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul, zero_mul,
      Polynomial.coeff_zero]
  derivation_eq_sum D f := by
    rw [Fin.sum_univ_one]
    refine Polynomial.induction_on' f (fun g h hg hh ↦ ?_) (fun n c ↦ ?_)
    · rw [map_add, zmodPolyDerivative_apply, Polynomial.derivative_add, mul_add, hg, hh]; rfl
    · have hmon : Polynomial.monomial n c = c • (Polynomial.X ^ n) := by
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, D.map_smul, D.leibniz_pow, zmodPolyDerivative_apply, Polynomial.derivative_smul,
        Polynomial.derivative_X_pow]
      simp only [Polynomial.smul_eq_C_mul, smul_eq_mul, nsmul_eq_mul, map_natCast]; ring
  mem_frobenius_of_deriv_eq_zero f hf := by
    have h0 : Polynomial.derivative f = 0 := hf 0
    have hcoeff : ∀ m : ℕ, ¬ p ∣ m → f.coeff m = 0 := fun m hndvd ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (show m ≠ 0 from fun hm0 ↦ hndvd (hm0 ▸ dvd_zero p))
      have h1 : f.coeff (k + 1) * ((k + 1 : ℕ) : ZMod p) = 0 := by
        simpa [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.cast_add, Nat.cast_one] using
          congrArg (fun g : Polynomial (ZMod p) ↦ g.coeff k) h0
      have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := fun hz ↦
        hndvd ((ZMod.natCast_eq_zero_iff (k + 1) p).mp hz)
      exact (mul_eq_zero.mp h1).resolve_right hne
    let g : Polynomial (ZMod p) :=
      ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (f.coeff (p * k))
    refine (mem_frobeniusSubring_iff (Polynomial (ZMod p)) p).mpr ⟨g, ?_⟩
    have hsum_pow : ∀ (s : Finset ℕ) (h : ℕ → Polynomial (ZMod p)),
        (∑ k ∈ s, h k) ^ p = ∑ k ∈ s, (h k) ^ p := fun s h ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
    have hg_pow : g ^ p = ∑ k ∈ Finset.range (f.natDegree + 1),
        Polynomial.monomial (p * k) (f.coeff (p * k)) := by
      simp only [g]; rw [hsum_pow]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Polynomial.monomial_pow, mul_comm k p, ZMod.pow_card]
    rw [hg_pow]; ext m
    rw [show (∑ k ∈ Finset.range (f.natDegree + 1),
        Polynomial.monomial (p * k) (f.coeff (p * k))).coeff m =
        ∑ k ∈ Finset.range (f.natDegree + 1),
          (Polynomial.monomial (p * k) (f.coeff (p * k))).coeff m from
      map_sum (Polynomial.lcoeff (ZMod p) m) _ _]
    by_cases hdvd : p ∣ m
    · obtain ⟨k, rfl⟩ := hdvd
      by_cases hk : k < f.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp [Polynomial.coeff_monomial]
        · intro j _ hne
          have hmul_ne : p * j ≠ p * k :=
            fun h ↦ hne (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h)
          simp [Polynomial.coeff_monomial, hmul_ne]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by have := (Fact.out : p.Prime).two_le; nlinarith)]
        exact Finset.sum_eq_zero fun j hj ↦ by
          have hj_lt : j < f.natDegree + 1 := Finset.mem_range.mp hj
          have hne : p * j ≠ p * k := fun h ↦ by
            have := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h; omega
          simp [Polynomial.coeff_monomial, hne]
    · rw [hcoeff m hdvd]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hne : p * j ≠ m := fun h ↦ hdvd ⟨j, h.symm⟩
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm]

/-- Concrete non-vacuity witness: `(X) ⊂ (ZMod p)[X]` has non-vanishing second fundamental form. -/
theorem exists_nonvanishing_secondFundamentalForm_witness (p : ℕ) [Fact p.Prime] :
    secondFundamentalForm (DerivationConnection.trivialConnection (ZMod p) (Polynomial (ZMod p)))
      (Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod p)))) ≠ 0 := by
  intro h0
  have hinv := (secondFundamentalForm_eq_zero_iff _ _).mp h0 (zmodPolyDerivative p) Polynomial.X
    (Ideal.subset_span (Set.mem_singleton _))
  simp only [DerivationConnection.trivialConnection_apply, zmodPolyDerivative_apply,
    Polynomial.derivative_X] at hinv
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hinv
  have h0_eval := congrArg (Polynomial.eval 0) hq; simp at h0_eval
end Witnesses
end
end AlgebraicGeometry.LangerFrobeniusStability
