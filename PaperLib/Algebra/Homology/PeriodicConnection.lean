module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Periodic Connections, Torsion-Free Rigidity, Formal ODE Frames, and Exponential Transport

This module develops four reusable algebraic pillars for connections on finite modules and
2-periodic complexes over characteristic-zero base rings and formal series rings:

1. **Characteristic-zero torsion-freeness with a derivation connection**:
   Given a `K`-algebra `A`, a derivation `D : Derivation K A A`, and a `K`-linear operator
   `conn : M →ₗ[K] M` satisfying the Leibniz rule `conn (a • m) = D a • m + a • conn m`, we prove
   `a • m = 0 → a ^ 2 • conn m = 0`, stability of `Submodule.torsion A M` under `conn` and of its
   annihilator ideal under `D`, and—over a discrete valuation ring `A` containing `ℚ` (or with
   invertible positive integers `∀ n : ℕ, IsUnit ((n + 1 : ℕ) : A)`) and uniformizer `ϖ` with
   `IsUnit (D ϖ)`—that every finitely generated `A`-module admitting such a connection is
   torsion-free (`Module.IsTorsionFree A M`) and hence free (`Module.Free A M`). We include a
   `[Nontrivial]` positive witness over `K⟦X⟧` and a sharp characteristic-`p` counterexample on
   `(ZMod p)[X] ⧸ (X ^ p)` showing that characteristic zero is essential.
2. **Two-periodic complexes with chain connections and base change**:
   For a 2-periodic complex `P₀ --d₀--> P₁ --d₁--> P₀` (`d₁ ∘ₗ d₀ = 0`, `d₀ ∘ₗ d₁ = 0`) carrying a
   degree-preserving connection `(conn₀, conn₁)` commuting with `(d₀, d₁)`, we construct the
   descended connections on `H⁰ = ker d₀ ⧸ im d₁` and `H¹ = ker d₁ ⧸ im d₀`, verify the Leibniz
   rule and flatness along a single derivation, deduce finite freeness of `H⁰` and `H¹` over a
   characteristic-zero DVR, and establish canonical base-change isomorphisms
   `B ⊗[A] Hⁱ(P) ≃ₗ[B] Hⁱ(B ⊗[A] P)` under projectivity of images and cohomology (in particular
   for arbitrary `A`-algebras `B`, including residue fields `A ⧸ 𝔭`, over a DVR).
3. **Formal power-series matrix ODE recursion and horizontal frames**:
   Over any ring `R` equipped with a `ℚ`-algebra structure (in particular `Matrix m m K` for a
   characteristic-zero field `K`, or more generally any `[CommRing K] [Algebra ℚ K]`), given
   `A : PowerSeries R` we define the coordinatewise derivative `PowerSeries.ringDerivative`, prove
   the noncommutative Leibniz rule, construct the unique formal solution `G : PowerSeries R` to
   `G' = -A * G` with `G(0) = 1` via the explicit recursion
   `(n + 1) • G_{n+1} = - ∑_{i + j = n} A_i * G_j`, prove uniqueness, and show `IsUnit G`.
   We specialize this to matrix power series `PowerSeries (Matrix m m K)` for horizontal frames.
4. **Formal exponential transport operator**:
   Over `PowerSeries (LaurentSeries A)` (`A((u))[[t]]`) where `[CommRing A] [Algebra ℚ A]`, given
   `a : PowerSeries A` with `constantCoeff a = 0` (i.e. `a(t) ∈ t • A[[t]]`), we define
   `T(a) = exp(u⁻¹ a(t))` by the finite coefficient formula
   `coeff j (T a) = ∑_{m = 0}^{j} (1 / m!) • (u⁻¹)^m * coeff j (a^m)`, prove `T(0) = 1`,
   `T(a + b) = T(a) * T(b)`, `T(a) * T(-a) = 1`, `IsUnit (T a)`, the horizontal differential
   equation `∂_t (T a) = u⁻¹ * ∂_t a * T a` (equivalently `(∂_t - u⁻¹ ∂_t F) ∘ T = T ∘ ∂_t`),
   the coefficient recursion `(j + 1) • T_{j+1} = u⁻¹ * ∑_{m=1}^{j+1} m F_m T_{j+1-m}`, and the
   intertwining identity `D_t ∘ T = T ∘ D₀` for twisted differentials `u d - dF`.

## Main declarations

- **Derivation connections & torsion-freeness**: `Module.IsDerivationConnection`,
  `Module.isDerivationConnection_def`, `Module.isDerivationConnection_iff`,
  `Module.IsDerivationConnection.sq_smul_apply_eq_zero`,
  `Module.IsDerivationConnection.torsion_invariant`,
  `Module.IsDerivationConnection.annihilator_invariant`,
  `Module.IsDerivationConnection.isTorsionFree_of_isDiscreteValuationRing`,
  `Module.IsDerivationConnection.free_of_isDiscreteValuationRing`,
  `Module.isDerivationConnection_powerSeries_self`,
  `Module.exists_charP_torsion_derivationConnection`.
- **Two-periodic complexes with connections & base change**:
  `LinearMap.periodicBoundaries`, `LinearMap.periodicHomology`,
  `LinearMap.periodicHomologyMk`, `LinearMap.periodicHomologyConnection`,
  `LinearMap.isDerivationConnection_periodicHomologyConnection`,
  `LinearMap.periodicHomologyConnection_flat`,
  `LinearMap.free_periodicHomology_of_isDiscreteValuationRing`,
  `LinearMap.periodicHomologyBaseChangeEquiv`,
  `LinearMap.periodicHomologyBaseChangeEquivOfDVR`.
- **Formal ODE recursion & horizontal frames**: `PowerSeries.ringDerivative`,
  `PowerSeries.ringDerivative_mul`, `PowerSeries.odeSolutionCoeff`,
  `PowerSeries.odeSolution`, `PowerSeries.constantCoeff_odeSolution`,
  `PowerSeries.ringDerivative_odeSolution`, `PowerSeries.odeSolution_unique`,
  `PowerSeries.isUnit_odeSolution`, `PowerSeries.matrixOdeSolution`,
  `PowerSeries.isUnit_matrixOdeSolution`.
- **Formal exponential transport**: `LaurentSeries.uInv`, `LaurentSeries.embedPowerSeries`,
  `LaurentSeries.formalTransport`, `LaurentSeries.constantCoeff_formalTransport`,
  `LaurentSeries.formalTransport_zero`, `LaurentSeries.formalTransport_add`,
  `LaurentSeries.formalTransport_mul_neg`, `LaurentSeries.isUnit_formalTransport`,
  `LaurentSeries.derivative_formalTransport`,
  `LaurentSeries.formalTransport_horizontal_eq`,
  `LaurentSeries.coeff_formalTransport_recursion`,
  `LaurentSeries.formalTransport_intertwine_twistedDiff`.
-/

@[expose] public section

open scoped TensorProduct PowerSeries LaurentSeries Nat

universe uK uA uB uM uN uR

/-! ### 1. Derivation Connections and Characteristic-Zero Torsion-Freeness -/

namespace Module

section ConnectionBasic

variable {K : Type uK} {A : Type uA} {M : Type uM}
  [CommRing K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]

/-- A `K`-linear endomorphism `conn : M →ₗ[K] M` is a *derivation connection* along
`D : Derivation K A A` if it satisfies the Leibniz rule `conn (a • m) = D a • m + a • conn m` for
all `a : A` and `m : M`. -/
def IsDerivationConnection (D : Derivation K A A) (conn : M →ₗ[K] M) : Prop :=
  ∀ (a : A) (m : M), conn (a • m) = D a • m + a • conn m

/-- Definitional equality unfolding `Module.IsDerivationConnection`. -/
theorem isDerivationConnection_def (D : Derivation K A A) (conn : M →ₗ[K] M) :
    IsDerivationConnection D conn =
      (∀ (a : A) (m : M), conn (a • m) = D a • m + a • conn m) :=
  rfl

/-- Unfolded equivalence for `Module.IsDerivationConnection`. -/
@[grind =]
theorem isDerivationConnection_iff {D : Derivation K A A} {conn : M →ₗ[K] M} :
    IsDerivationConnection D conn ↔
      ∀ (a : A) (m : M), conn (a • m) = D a • m + a • conn m :=
  Iff.rfl

namespace IsDerivationConnection

variable {D : Derivation K A A} {conn : M →ₗ[K] M}

/-- Apply the Leibniz rule of a derivation connection. -/
theorem leibniz (h : IsDerivationConnection D conn) (a : A) (m : M) :
    conn (a • m) = D a • m + a • conn m :=
  h a m

/-- If `a • m = 0`, then `a ^ 2 • conn m = 0`. -/
theorem sq_smul_apply_eq_zero (h : IsDerivationConnection D conn) {a : A} {m : M}
    (ham : a • m = 0) : a ^ 2 • conn m = 0 := by
  have h1 : D a • m + a • conn m = 0 := by
    rw [← h.leibniz a m, ham, map_zero]
  have h2 : a • (D a • m + a • conn m) = 0 := by
    rw [h1, smul_zero]
  rw [smul_add, smul_smul, mul_comm a (D a), ← smul_smul, ham, smul_zero, zero_add,
    smul_smul, ← pow_two] at h2
  exact h2

/-- A derivation connection preserves the torsion submodule `Submodule.torsion A M`. -/
theorem torsion_invariant (h : IsDerivationConnection D conn) {m : M}
    (hm : m ∈ Submodule.torsion A M) : conn m ∈ Submodule.torsion A M := by
  rw [Submodule.mem_torsion_iff] at hm ⊢
  obtain ⟨⟨a, ha⟩, ham⟩ := hm
  refine ⟨⟨a ^ 2, pow_mem ha 2⟩, ?_⟩
  exact h.sq_smul_apply_eq_zero ham

/-- For any `A`-submodule `N` preserved by `conn`, its annihilator ideal `N.annihilator` is
preserved by the derivation `D`. -/
theorem annihilator_invariant_of_invariant (h : IsDerivationConnection D conn)
    (N : Submodule A M) (hN : ∀ m ∈ N, conn m ∈ N) {a : A} (ha : a ∈ N.annihilator) :
    D a ∈ N.annihilator := by
  rw [Submodule.mem_annihilator] at ha ⊢
  intro m hm
  have h0 : conn (a • m) = 0 := by rw [ha m hm, map_zero]
  have h1 := h.leibniz a m
  rw [h0, ha (conn m) (hN m hm), add_zero] at h1
  exact h1.symm

/-- The annihilator ideal of the torsion submodule `Submodule.torsion A M` is preserved by `D`. -/
theorem annihilator_invariant (h : IsDerivationConnection D conn) {a : A}
    (ha : a ∈ (Submodule.torsion A M).annihilator) :
    D a ∈ (Submodule.torsion A M).annihilator :=
  h.annihilator_invariant_of_invariant (Submodule.torsion A M)
    (fun _ hm ↦ h.torsion_invariant hm) ha

/-- Every `A`-submodule `N` invariant under `conn` inherits a derivation connection by
restriction. -/
def restrictSubmodule [IsScalarTower K A M] (_h : IsDerivationConnection D conn)
    (N : Submodule A M) (hN : ∀ m ∈ N, conn m ∈ N) : N →ₗ[K] N where
  toFun x := ⟨conn x.1, hN x.1 x.2⟩
  map_add' x y := Subtype.ext (map_add conn x.1 y.1)
  map_smul' k x := Subtype.ext (map_smul conn k x.1)

@[simp]
theorem restrictSubmodule_apply [IsScalarTower K A M] (h : IsDerivationConnection D conn)
    (N : Submodule A M) (hN : ∀ m ∈ N, conn m ∈ N) (x : N) :
    (h.restrictSubmodule N hN x : M) = conn x.1 :=
  rfl

theorem isDerivationConnection_restrictSubmodule [IsScalarTower K A M]
    (h : IsDerivationConnection D conn) (N : Submodule A M) (hN : ∀ m ∈ N, conn m ∈ N) :
    IsDerivationConnection D (h.restrictSubmodule N hN) := fun a x ↦
  Subtype.ext (h.leibniz a x.1)

/-- The quotient `M ⧸ N` by any `conn`-invariant `A`-submodule `N` inherits a derivation
connection. -/
def mapQ (_h : IsDerivationConnection D conn) (N : Submodule A M)
    (hN : ∀ m ∈ N, conn m ∈ N) [IsScalarTower K A M] : (M ⧸ N) →ₗ[K] (M ⧸ N) :=
  (N.restrictScalars K).mapQ (N.restrictScalars K) conn (fun x hx ↦ hN x hx)

@[simp]
theorem mapQ_mk (h : IsDerivationConnection D conn) (N : Submodule A M)
    (hN : ∀ m ∈ N, conn m ∈ N) [IsScalarTower K A M] (m : M) :
    h.mapQ N hN (Submodule.Quotient.mk m) = Submodule.Quotient.mk (conn m) :=
  rfl

theorem isDerivationConnection_mapQ (h : IsDerivationConnection D conn) (N : Submodule A M)
    (hN : ∀ m ∈ N, conn m ∈ N) [IsScalarTower K A M] :
    IsDerivationConnection D (h.mapQ N hN) := fun a q ↦ by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q
  change Submodule.Quotient.mk (conn (a • m)) =
    D a • Submodule.Quotient.mk m + a • Submodule.Quotient.mk (conn m)
  rw [h.leibniz a m]
  rfl

end IsDerivationConnection

end ConnectionBasic

section DVRTorsionFree

variable {K : Type uK} {A : Type uA} {M : Type uM}
  [CommRing K] [CommRing A] [Algebra K A] [IsDomain A] [IsDiscreteValuationRing A]
  [AddCommGroup M] [Module K M] [Module A M]

omit [IsDiscreteValuationRing A] in
/-- In a domain `A` where every positive integer `n + 1` is a unit (for instance, an
equicharacteristic zero DVR `[Algebra ℚ A]`, or `[Field K] [CharZero K]`), no proper nonzero
principal ideal `(ϖ ^ n)` (`n > 0`, `Irreducible ϖ`) is invariant under a derivation `D` for which
`D ϖ` is a unit. -/
theorem not_derivation_invariant_span_pow_of_isUnit
    (hnat : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : A))
    {D : Derivation K A A} {ϖ : A} (hϖ : Irreducible ϖ) (hDϖ : IsUnit (D ϖ))
    {n : ℕ} (hn : 0 < n) (hinv : ∀ a ∈ Ideal.span ({ϖ ^ n} : Set A),
      D a ∈ Ideal.span ({ϖ ^ n} : Set A)) : False := by
  have hmem : D (ϖ ^ n) ∈ Ideal.span ({ϖ ^ n} : Set A) :=
    hinv (ϖ ^ n) (Ideal.subset_span (Set.mem_singleton _))
  rw [D.leibniz_pow ϖ n, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [smul_eq_mul, nsmul_eq_mul] at hc
  have hmul : ϖ ^ k * (((k + 1 : ℕ) : A) * D ϖ) = ϖ ^ k * (ϖ * c) := by
    calc ϖ ^ k * (((k + 1 : ℕ) : A) * D ϖ)
        = ((k + 1 : ℕ) : A) * (ϖ ^ k * D ϖ) := by ring
      _ = ϖ ^ (k + 1) * c := hc
      _ = ϖ ^ k * (ϖ * c) := by rw [pow_succ]; ring
  have hcancel : ((k + 1 : ℕ) : A) * D ϖ = ϖ * c :=
    mul_left_cancel₀ (pow_ne_zero k hϖ.ne_zero) hmul
  have hunit : IsUnit (ϖ * c) := hcancel ▸ (hnat k).mul hDϖ
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left hunit)

/-- Over an equicharacteristic-zero DVR (`[IsDiscreteValuationRing A]`,
`∀ n, IsUnit ((n + 1 : ℕ) : A)`) with a uniformizer `ϖ` and derivation `D` satisfying
`IsUnit (D ϖ)`, every finitely generated `A`-module `M` admitting a derivation connection `conn`
along `D` is torsion-free. -/
theorem IsDerivationConnection.isTorsionFree_of_isUnit_natCast
    (hnat : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : A))
    {D : Derivation K A A} {conn : M →ₗ[K] M} (hconn : IsDerivationConnection D conn)
    {ϖ : A} (hϖ : Irreducible ϖ) (hDϖ : IsUnit (D ϖ)) [Module.Finite A M] :
    Module.IsTorsionFree A M := by
  have hfg : (Submodule.torsion A M).FG :=
    IsNoetherian.noetherian (Submodule.torsion A M)
  obtain ⟨s, hs⟩ := hfg
  have hann_ne_bot : (Submodule.torsion A M).annihilator ≠ ⊥ := by
    have hex : ∀ x : M, x ∈ s → ∃ r : A, r ≠ 0 ∧ r • x = 0 := fun x hx ↦ by
      have hx_tor : x ∈ Submodule.torsion A M := by rw [← hs]; exact Submodule.subset_span hx
      rw [Submodule.mem_torsion_iff] at hx_tor
      obtain ⟨⟨r, hr⟩, hrx⟩ := hx_tor
      exact ⟨r, nonZeroDivisors.ne_zero hr, hrx⟩
    choose r hr_ne hr_smul using hex
    let P : A := ∏ x ∈ s.attach, r x.1 x.2
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hr_ne x.1 x.2
    have hP_mem : P ∈ (Submodule.torsion A M).annihilator := by
      rw [Submodule.mem_annihilator]
      intro m hm
      rw [← hs] at hm
      induction hm using Submodule.span_induction with
      | mem x hx =>
        have hmem_attach : (⟨x, hx⟩ : {x // x ∈ s}) ∈ s.attach := Finset.mem_attach s ⟨x, hx⟩
        obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun y : {x // x ∈ s} ↦ r y.1 y.2) hmem_attach
        have hPeq : P = Q * r x hx := by dsimp only [P]; rw [hQ, mul_comm]
        rw [hPeq, mul_smul, hr_smul x hx, smul_zero]
      | zero => exact smul_zero P
      | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_comm, hx, smul_zero]
    exact fun hbot ↦ hP_ne (by simpa [hbot] using hP_mem)
  obtain ⟨n, hn_eq⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hann_ne_bot hϖ
  have hn_zero : n = 0 := by
    by_contra hn_ne
    have hinv : ∀ a ∈ Ideal.span ({ϖ ^ n} : Set A), D a ∈ Ideal.span ({ϖ ^ n} : Set A) := by
      rw [← hn_eq]
      exact fun a ha ↦ hconn.annihilator_invariant ha
    exact not_derivation_invariant_span_pow_of_isUnit hnat hϖ hDϖ
      (Nat.pos_of_ne_zero hn_ne) hinv
  have hann_top : (Submodule.torsion A M).annihilator = ⊤ := by
    rw [hn_eq, hn_zero, pow_zero, Ideal.span_singleton_one]
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro a m ham
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hm_tor : m ∈ Submodule.torsion A M := by
      rw [Submodule.mem_torsion_iff]
      exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ham⟩
    have h1 : (1 : A) ∈ (Submodule.torsion A M).annihilator := by
      rw [hann_top]; trivial
    simpa using (Submodule.mem_annihilator.mp h1) m hm_tor

/-- Over a DVR `A` containing `ℚ` (in particular, over a characteristic-zero field `K`) with
uniformizer `ϖ` and derivation `D` such that `IsUnit (D ϖ)`, every finitely generated `A`-module
admitting a derivation connection along `D` is torsion-free. -/
theorem IsDerivationConnection.isTorsionFree_of_isDiscreteValuationRing [Algebra ℚ A]
    {D : Derivation K A A} {conn : M →ₗ[K] M} (hconn : IsDerivationConnection D conn)
    {ϖ : A} (hϖ : Irreducible ϖ) (hDϖ : IsUnit (D ϖ)) [Module.Finite A M] :
    Module.IsTorsionFree A M :=
  hconn.isTorsionFree_of_isUnit_natCast
    (fun n ↦ by
      have hq : IsUnit ((n + 1 : ℕ) : ℚ) :=
        isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      simpa using hq.map (algebraMap ℚ A))
    hϖ hDϖ

/-- Over a DVR `A` containing `ℚ` with uniformizer `ϖ` and derivation `D` such that `IsUnit (D ϖ)`,
every finitely generated `A`-module admitting a derivation connection along `D` is free. -/
theorem IsDerivationConnection.free_of_isDiscreteValuationRing [Algebra ℚ A]
    {D : Derivation K A A} {conn : M →ₗ[K] M} (hconn : IsDerivationConnection D conn)
    {ϖ : A} (hϖ : Irreducible ϖ) (hDϖ : IsUnit (D ϖ)) [Module.Finite A M] :
    Module.Free A M := by
  have : Module.IsTorsionFree A M := hconn.isTorsionFree_of_isDiscreteValuationRing hϖ hDϖ
  exact Module.free_of_finite_type_torsion_free'

end DVRTorsionFree

section DVRTorsionFreeField

variable {K : Type uK} {A : Type uA} {M : Type uM}
  [Field K] [CharZero K] [CommRing A] [Algebra K A] [IsDomain A] [IsDiscreteValuationRing A]
  [AddCommGroup M] [Module K M] [Module A M]

/-- Over a DVR `A` over a characteristic-zero field `K` (`[Field K] [CharZero K]`) with
uniformizer `ϖ` and derivation `D` such that `IsUnit (D ϖ)`, every finitely generated `A`-module
admitting a derivation connection along `D` is torsion-free. -/
theorem IsDerivationConnection.isTorsionFree_of_field_charZero
    {D : Derivation K A A} {conn : M →ₗ[K] M} (hconn : IsDerivationConnection D conn)
    {ϖ : A} (hϖ : Irreducible ϖ) (hDϖ : IsUnit (D ϖ)) [Module.Finite A M] :
    Module.IsTorsionFree A M :=
  hconn.isTorsionFree_of_isUnit_natCast
    (fun n ↦ by
      have hk : IsUnit ((n + 1 : ℕ) : K) :=
        isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      simpa using hk.map (algebraMap K A))
    hϖ hDϖ

/-- Over a DVR `A` over a characteristic-zero field `K` with uniformizer `ϖ` and derivation `D`
such that `IsUnit (D ϖ)`, every finitely generated `A`-module admitting a derivation connection
along `D` is free. -/
theorem IsDerivationConnection.free_of_field_charZero
    {D : Derivation K A A} {conn : M →ₗ[K] M} (hconn : IsDerivationConnection D conn)
    {ϖ : A} (hϖ : Irreducible ϖ) (hDϖ : IsUnit (D ϖ)) [Module.Finite A M] :
    Module.Free A M := by
  have : Module.IsTorsionFree A M := hconn.isTorsionFree_of_field_charZero hϖ hDϖ
  exact Module.free_of_finite_type_torsion_free'

end DVRTorsionFreeField

section ConnectionWitnesses

/-- Positive `[Nontrivial]` witness: over the DVR `K⟦X⟧` (`[Field K] [CharZero K]`), the formal
derivative `PowerSeries.derivative` is a derivation connection on `K⟦X⟧` itself with uniformizer
`X` and `d⁄dX X = 1`, witnessing `Module.IsTorsionFree` and `Module.Free`. -/
theorem isDerivationConnection_powerSeries_self (K : Type uK) [Field K] :
    IsDerivationConnection (K := K) (A := K⟦X⟧) (M := K⟦X⟧)
      PowerSeries.derivative PowerSeries.derivative.toLinearMap ∧
    Irreducible (PowerSeries.X : K⟦X⟧) ∧
    IsUnit (PowerSeries.derivative (PowerSeries.X : K⟦X⟧)) := by
  refine ⟨fun a m ↦ ?_, PowerSeries.irreducible_X, by simp⟩
  change PowerSeries.derivative (a * m) =
    PowerSeries.derivative a * m + a * PowerSeries.derivative m
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm m, add_comm]

/-- Sharp characteristic-`p` negative witness: for any prime `p` (`Fact p.Prime`), the cyclic
quotient `M = (ZMod p)[X] ⧸ (X ^ p)` is a nontrivial finitely generated torsion `(ZMod p)[X]`-module
that nevertheless admits a derivation connection along `Polynomial.derivative` (because
`d/dX (X ^ p) = p * X ^ (p - 1) = 0` in characteristic `p`). -/
theorem exists_charP_torsion_derivationConnection (p : ℕ) [Fact p.Prime] :
    let K := ZMod p
    let A := Polynomial K
    let I : Ideal A := Ideal.span {(Polynomial.X : A) ^ p}
    let M := A ⧸ I
    ∃ (D : Derivation K A A) (conn : M →ₗ[K] M),
      Nontrivial M ∧
      Module.Finite A M ∧
      IsDerivationConnection D conn ∧
      D Polynomial.X = 1 ∧
      ¬ Module.IsTorsionFree A M := by
  intro K A I M
  let D : Derivation K A A :=
    { toLinearMap := Polynomial.derivative
      map_one_eq_zero' := Polynomial.derivative_one
      leibniz' := fun a b ↦ by
        change Polynomial.derivative (a * b) =
          a * Polynomial.derivative b + b * Polynomial.derivative a
        rw [Polynomial.derivative_mul]; ring }
  have hD_X : D Polynomial.X = 1 := Polynomial.derivative_X
  have hI_inv : ∀ a ∈ I, D a ∈ I := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha ⊢
    obtain ⟨q, rfl⟩ := ha
    change (Polynomial.X : A) ^ p ∣ Polynomial.derivative ((Polynomial.X : A) ^ p * q)
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    rw [hp0, map_zero, zero_mul, zero_mul, zero_add]
    exact ⟨Polynomial.derivative q, rfl⟩
  have hself : IsDerivationConnection D D.toLinearMap := fun a m ↦ by
    change D (a * m) = D a * m + a * D m
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm m, add_comm]
  let conn : M →ₗ[K] M := hself.mapQ I hI_inv
  have hconn : IsDerivationConnection D conn := hself.isDerivationConnection_mapQ I hI_inv
  have h1_not_mem : (1 : A) ∉ I := by
    intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hev : Polynomial.eval (0 : ZMod p) (1 : Polynomial (ZMod p)) =
        Polynomial.eval (0 : ZMod p) ((Polynomial.X : Polynomial (ZMod p)) ^ p * q) :=
      congrArg (Polynomial.eval (0 : ZMod p)) hq
    rw [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Fact.out : p.Prime).ne_zero, zero_mul] at hev
    exact one_ne_zero hev
  have hnt : Nontrivial M := by
    refine ⟨⟨Ideal.Quotient.mk I 1, 0, fun h ↦ h1_not_mem ?_⟩⟩
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h
  have hnot_tf : ¬ Module.IsTorsionFree A M := by
    intro htf
    have hsmul : (Polynomial.X : Polynomial (ZMod p)) ^ p •
        (Ideal.Quotient.mk I 1 : M) = 0 := by
      change Ideal.Quotient.mk I ((Polynomial.X : A) ^ p * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hXp_ne : (Polynomial.X : Polynomial (ZMod p)) ^ p ≠ 0 :=
      pow_ne_zero p Polynomial.X_ne_zero
    have hreg : IsRegular ((Polynomial.X : Polynomial (ZMod p)) ^ p) :=
      IsRegular.of_ne_zero hXp_ne
    have h1_zero : (Ideal.Quotient.mk I 1 : M) = 0 := by
      have : Module.IsTorsionFree (Polynomial (ZMod p)) M := htf
      exact (hreg.smul_eq_zero_iff_right).mp hsmul
    exact h1_not_mem ((Ideal.Quotient.eq_zero_iff_mem).mp h1_zero)
  exact ⟨D, conn, hnt, inferInstance, hconn, hD_X, hnot_tf⟩

end ConnectionWitnesses

end Module

/-! ### 2. Two-Periodic Complexes with Chain Connections and Base Change -/

namespace LinearMap

section PeriodicHomology

variable {A : Type uA} {P₀ : Type uM} {P₁ : Type uN}
  [Ring A] [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]

/-- Given a composable pair `d₁ : P₁ →ₗ[A] P₀` and `d₀ : P₀ →ₗ[A] P₁` with `d₀ ∘ₗ d₁ = 0`, the
boundaries `im d₁` viewed as a submodule of `ker d₀`. -/
abbrev periodicBoundaries (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀) :
    Submodule A (LinearMap.ker d₀) :=
  (LinearMap.range d₁).comap (LinearMap.ker d₀).subtype

/-- Membership in `periodicBoundaries d₀ d₁`. -/
@[grind =]
theorem mem_periodicBoundaries (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀) (z : LinearMap.ker d₀) :
    z ∈ periodicBoundaries d₀ d₁ ↔ (z : P₀) ∈ LinearMap.range d₁ :=
  Iff.rfl

/-- The cohomology `ker d₀ ⧸ im d₁` at `P₀` of a 2-periodic pair `(d₀, d₁)`. -/
abbrev periodicHomology (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀) : Type uM :=
  LinearMap.ker d₀ ⧸ periodicBoundaries d₀ d₁

/-- Quotient projection `ker d₀ →ₗ[A] periodicHomology d₀ d₁`. -/
noncomputable def periodicHomologyMk (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀) :
    LinearMap.ker d₀ →ₗ[A] periodicHomology d₀ d₁ :=
  (periodicBoundaries d₀ d₁).mkQ

/-- Definitional equality for `periodicHomologyMk`. -/
theorem periodicHomologyMk_def (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀) :
    periodicHomologyMk d₀ d₁ = (periodicBoundaries d₀ d₁).mkQ :=
  rfl

@[simp, grind =]
theorem periodicHomologyMk_apply (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀) (z : LinearMap.ker d₀) :
    periodicHomologyMk d₀ d₁ z = Submodule.Quotient.mk z :=
  rfl

theorem periodicHomologyMk_surjective (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀) :
    Function.Surjective (periodicHomologyMk d₀ d₁) :=
  Submodule.mkQ_surjective _

@[grind =]
theorem periodicHomologyMk_eq_zero_iff (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀)
    (z : LinearMap.ker d₀) :
    periodicHomologyMk d₀ d₁ z = 0 ↔ (z : P₀) ∈ LinearMap.range d₁ :=
  Submodule.Quotient.mk_eq_zero _

end PeriodicHomology

section PeriodicConnection

variable {K : Type uK} {A : Type uA} {P₀ : Type uM} {P₁ : Type uN}
  [CommRing K] [CommRing A] [Algebra K A]
  [AddCommGroup P₀] [Module K P₀] [Module A P₀] [IsScalarTower K A P₀]
  [AddCommGroup P₁] [Module K P₁] [Module A P₁] [IsScalarTower K A P₁]

/-- If `conn₀` and `conn₁` commute with `d₀ : P₀ →ₗ[A] P₁`, then `conn₀` preserves `ker d₀`. -/
theorem ker_invariant_of_comm {d₀ : P₀ →ₗ[A] P₁} {conn₀ : P₀ →ₗ[K] P₀} {conn₁ : P₁ →ₗ[K] P₁}
    (hcomm₀ : conn₁ ∘ₗ d₀.restrictScalars K = d₀.restrictScalars K ∘ₗ conn₀)
    {x : P₀} (hx : x ∈ LinearMap.ker d₀) : conn₀ x ∈ LinearMap.ker d₀ := by
  rw [LinearMap.mem_ker] at hx ⊢
  have h := DFunLike.congr_fun hcomm₀ x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at h
  rw [← h, hx, map_zero]

/-- If `conn₀` and `conn₁` commute with `d₁ : P₁ →ₗ[A] P₀`, then `conn₀` preserves `range d₁`. -/
theorem range_invariant_of_comm {d₁ : P₁ →ₗ[A] P₀} {conn₀ : P₀ →ₗ[K] P₀} {conn₁ : P₁ →ₗ[K] P₁}
    (hcomm₁ : conn₀ ∘ₗ d₁.restrictScalars K = d₁.restrictScalars K ∘ₗ conn₁)
    {x : P₀} (hx : x ∈ LinearMap.range d₁) : conn₀ x ∈ LinearMap.range d₁ := by
  obtain ⟨y, rfl⟩ := hx
  have h := DFunLike.congr_fun hcomm₁ y
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at h
  exact ⟨conn₁ y, h.symm⟩

/-- Descended `K`-linear connection on `periodicHomology d₀ d₁ = ker d₀ ⧸ im d₁` induced by a
chain connection `(conn₀, conn₁)` commuting with `(d₀, d₁)`. -/
def periodicHomologyConnection {D : Derivation K A A}
    {d₀ : P₀ →ₗ[A] P₁} {d₁ : P₁ →ₗ[A] P₀}
    {conn₀ : P₀ →ₗ[K] P₀} {conn₁ : P₁ →ₗ[K] P₁}
    (hconn₀ : Module.IsDerivationConnection D conn₀)
    (hcomm₀ : conn₁ ∘ₗ d₀.restrictScalars K = d₀.restrictScalars K ∘ₗ conn₀)
    (hcomm₁ : conn₀ ∘ₗ d₁.restrictScalars K = d₁.restrictScalars K ∘ₗ conn₁) :
    periodicHomology d₀ d₁ →ₗ[K] periodicHomology d₀ d₁ :=
  (Module.IsDerivationConnection.isDerivationConnection_restrictSubmodule hconn₀
    (LinearMap.ker d₀) (fun _ hx ↦ ker_invariant_of_comm hcomm₀ hx)).mapQ
    (periodicBoundaries d₀ d₁)
    (fun _ hz ↦ range_invariant_of_comm hcomm₁ hz)

@[grind =]
theorem periodicHomologyConnection_mk {D : Derivation K A A}
    {d₀ : P₀ →ₗ[A] P₁} {d₁ : P₁ →ₗ[A] P₀}
    {conn₀ : P₀ →ₗ[K] P₀} {conn₁ : P₁ →ₗ[K] P₁}
    (hconn₀ : Module.IsDerivationConnection D conn₀)
    (hcomm₀ : conn₁ ∘ₗ d₀.restrictScalars K = d₀.restrictScalars K ∘ₗ conn₀)
    (hcomm₁ : conn₀ ∘ₗ d₁.restrictScalars K = d₁.restrictScalars K ∘ₗ conn₁)
    (z : LinearMap.ker d₀) :
    periodicHomologyConnection hconn₀ hcomm₀ hcomm₁ (periodicHomologyMk d₀ d₁ z) =
      periodicHomologyMk d₀ d₁ ⟨conn₀ z.1, ker_invariant_of_comm hcomm₀ z.2⟩ :=
  rfl

/-- The descended operator `periodicHomologyConnection` satisfies the Leibniz rule along `D`. -/
theorem isDerivationConnection_periodicHomologyConnection {D : Derivation K A A}
    {d₀ : P₀ →ₗ[A] P₁} {d₁ : P₁ →ₗ[A] P₀}
    {conn₀ : P₀ →ₗ[K] P₀} {conn₁ : P₁ →ₗ[K] P₁}
    (hconn₀ : Module.IsDerivationConnection D conn₀)
    (hcomm₀ : conn₁ ∘ₗ d₀.restrictScalars K = d₀.restrictScalars K ∘ₗ conn₀)
    (hcomm₁ : conn₀ ∘ₗ d₁.restrictScalars K = d₁.restrictScalars K ∘ₗ conn₁) :
    Module.IsDerivationConnection D (periodicHomologyConnection hconn₀ hcomm₀ hcomm₁) :=
  (Module.IsDerivationConnection.isDerivationConnection_restrictSubmodule hconn₀
    (LinearMap.ker d₀) (fun _ hx ↦ ker_invariant_of_comm hcomm₀ hx)).isDerivationConnection_mapQ
    (periodicBoundaries d₀ d₁)
    (fun _ hz ↦ range_invariant_of_comm hcomm₁ hz)

/-- Flatness along a single derivation: the commutator `[connH, connH]` of the descended connection
on `periodicHomology d₀ d₁` vanishes identically (corresponding to `Ω²_{A/K} = 0` on a curve). -/
theorem periodicHomologyConnection_flat {D : Derivation K A A}
    {d₀ : P₀ →ₗ[A] P₁} {d₁ : P₁ →ₗ[A] P₀}
    {conn₀ : P₀ →ₗ[K] P₀} {conn₁ : P₁ →ₗ[K] P₁}
    (hconn₀ : Module.IsDerivationConnection D conn₀)
    (hcomm₀ : conn₁ ∘ₗ d₀.restrictScalars K = d₀.restrictScalars K ∘ₗ conn₀)
    (hcomm₁ : conn₀ ∘ₗ d₁.restrictScalars K = d₁.restrictScalars K ∘ₗ conn₁) :
    let connH := periodicHomologyConnection hconn₀ hcomm₀ hcomm₁
    connH ∘ₗ connH - connH ∘ₗ connH = 0 :=
  sub_self _

/-- Over an equicharacteristic-zero DVR `A` (`[IsDiscreteValuationRing A] [Algebra ℚ A]`) with
uniformizer `ϖ` and `IsUnit (D ϖ)`, if `P₀` is finitely generated and `(P₀, P₁, d₀, d₁)` admits a
chain connection `(conn₀, conn₁)`, then `H⁰ = periodicHomology d₀ d₁` is finitely generated and
free over `A` (and symmetrically for `H¹ = periodicHomology d₁ d₀`). -/
theorem free_periodicHomology_of_isDiscreteValuationRing
    [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℚ A] [Module.Finite A P₀]
    {D : Derivation K A A} {ϖ : A} (hϖ : Irreducible ϖ) (hDϖ : IsUnit (D ϖ))
    {d₀ : P₀ →ₗ[A] P₁} {d₁ : P₁ →ₗ[A] P₀}
    {conn₀ : P₀ →ₗ[K] P₀} {conn₁ : P₁ →ₗ[K] P₁}
    (hconn₀ : Module.IsDerivationConnection D conn₀)
    (hcomm₀ : conn₁ ∘ₗ d₀.restrictScalars K = d₀.restrictScalars K ∘ₗ conn₀)
    (hcomm₁ : conn₀ ∘ₗ d₁.restrictScalars K = d₁.restrictScalars K ∘ₗ conn₁) :
    Module.Finite A (periodicHomology d₀ d₁) ∧ Module.Free A (periodicHomology d₀ d₁) := by
  have hker_fg : (LinearMap.ker d₀).FG := IsNoetherian.noetherian (LinearMap.ker d₀)
  have : Module.Finite A (LinearMap.ker d₀) := Module.Finite.iff_fg.mpr hker_fg
  have : Module.Finite A (periodicHomology d₀ d₁) :=
    Module.Finite.of_surjective (periodicHomologyMk d₀ d₁) (periodicHomologyMk_surjective d₀ d₁)
  have hconnH := isDerivationConnection_periodicHomologyConnection hconn₀ hcomm₀ hcomm₁
  exact ⟨inferInstance, hconnH.free_of_isDiscreteValuationRing hϖ hDϖ⟩

end PeriodicConnection

section PeriodicBaseChange

variable {A : Type uA} {P₀ : Type uM} {P₁ : Type uN}
  [CommRing A] [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]

/-- Given a 2-periodic complex `(d₀, d₁)` (`d₀ ∘ₗ d₁ = 0`, `d₁ ∘ₗ d₀ = 0`) whose image and homology
exact sequences split over `A` (specifically `Module.Projective A (LinearMap.range d₀)`,
`Module.Projective A (LinearMap.range d₁)`, `Module.Projective A (periodicHomology d₀ d₁)`,
`Module.Projective A (periodicHomology d₁ d₀)`), base change along *any* `A`-algebra `B` commutes
with periodic homology:
`B ⊗[A] periodicHomology d₀ d₁ ≃ₗ[B] periodicHomology (d₀.baseChange B) (d₁.baseChange B)`.

In particular, setting `B = A ⧸ 𝔭` gives `(Hⁱ(P)) ⊗_A (A ⧸ 𝔭) ≃ Hⁱ(P ⊗_A (A ⧸ 𝔭))`. -/
noncomputable def periodicHomologyBaseChangeEquiv
    (B : Type uB) [CommRing B] [Algebra A B]
    (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀)
    (hd₀₁ : d₀ ∘ₗ d₁ = 0) (hd₁₀ : d₁ ∘ₗ d₀ = 0)
    [Module.Projective A (LinearMap.range d₀)]
    [Module.Projective A (periodicHomology d₀ d₁)]
    [Module.Projective A (periodicHomology d₁ d₀)]
    [Module.Projective A (LinearMap.range d₁)] :
    (B ⊗[A] periodicHomology d₀ d₁) ≃ₗ[B]
      periodicHomology (d₀.baseChange B) (d₁.baseChange B) := by
  -- Step 1: Split `0 → ker d₀ → P₀ → im d₀ → 0` using projectivity of `im d₀`.
  have hsurj₀ : Function.Surjective d₀.rangeRestrict := LinearMap.surjective_rangeRestrict d₀
  have hex_s₀ := Module.projective_lifting_property d₀.rangeRestrict LinearMap.id hsurj₀
  let s₀ : LinearMap.range d₀ →ₗ[A] P₀ := Classical.choose hex_s₀
  have hs₀ : d₀.rangeRestrict ∘ₗ s₀ = LinearMap.id := Classical.choose_spec hex_s₀
  let r₀ : P₀ →ₗ[A] LinearMap.ker d₀ :=
    { toFun := fun x ↦ ⟨x - s₀ (d₀.rangeRestrict x), by
        rw [LinearMap.mem_ker, map_sub]
        have h : d₀.rangeRestrict (s₀ (d₀.rangeRestrict x)) = d₀.rangeRestrict x :=
          DFunLike.congr_fun hs₀ (d₀.rangeRestrict x)
        have hval := congrArg Subtype.val h
        simpa using sub_eq_zero.mpr hval.symm⟩
      map_add' := fun x y ↦ Subtype.ext <| by simp [map_add]; abel
      map_smul' := fun a x ↦ Subtype.ext <| by simp [map_smul, smul_sub] }
  have hr₀_sub : r₀ ∘ₗ (LinearMap.ker d₀).subtype = LinearMap.id := by
    ext ⟨x, hx⟩
    change x - s₀ (d₀.rangeRestrict x) = x
    have h0 : d₀.rangeRestrict x = 0 := Subtype.ext (LinearMap.mem_ker.mp hx)
    rw [h0, map_zero, sub_zero]
  have hdecomp₀ : (LinearMap.ker d₀).subtype ∘ₗ r₀ + s₀ ∘ₗ d₀.rangeRestrict = LinearMap.id := by
    ext x; simp [r₀]
  -- Step 2: Split `0 → im d₁ → ker d₀ → H⁰ → 0` using projectivity of `H⁰`.
  have hex_σ₀ := Module.projective_lifting_property (periodicHomologyMk d₀ d₁) LinearMap.id
    (periodicHomologyMk_surjective d₀ d₁)
  let σ₀ : periodicHomology d₀ d₁ →ₗ[A] LinearMap.ker d₀ := Classical.choose hex_σ₀
  have hσ₀ : periodicHomologyMk d₀ d₁ ∘ₗ σ₀ = LinearMap.id := Classical.choose_spec hex_σ₀
  -- Step 3: Split `0 → ker d₁ → P₁ → im d₁ → 0` and `0 → im d₀ → ker d₁ → H¹ → 0`.
  have hsurj₁ : Function.Surjective d₁.rangeRestrict := LinearMap.surjective_rangeRestrict d₁
  have hex_s₁ := Module.projective_lifting_property d₁.rangeRestrict LinearMap.id hsurj₁
  let s₁ : LinearMap.range d₁ →ₗ[A] P₁ := Classical.choose hex_s₁
  have hs₁ : d₁.rangeRestrict ∘ₗ s₁ = LinearMap.id := Classical.choose_spec hex_s₁
  let r₁ : P₁ →ₗ[A] LinearMap.ker d₁ :=
    { toFun := fun y ↦ ⟨y - s₁ (d₁.rangeRestrict y), by
        rw [LinearMap.mem_ker, map_sub]
        have h : d₁.rangeRestrict (s₁ (d₁.rangeRestrict y)) = d₁.rangeRestrict y :=
          DFunLike.congr_fun hs₁ (d₁.rangeRestrict y)
        have hval := congrArg Subtype.val h
        simpa using sub_eq_zero.mpr hval.symm⟩
      map_add' := fun x y ↦ Subtype.ext <| by simp [map_add]; abel
      map_smul' := fun a x ↦ Subtype.ext <| by simp [map_smul, smul_sub] }
  have hr₁_sub : r₁ ∘ₗ (LinearMap.ker d₁).subtype = LinearMap.id := by
    ext ⟨y, hy⟩
    change y - s₁ (d₁.rangeRestrict y) = y
    have h0 : d₁.rangeRestrict y = 0 := Subtype.ext (LinearMap.mem_ker.mp hy)
    rw [h0, map_zero, sub_zero]
  have hex_σ₁ := Module.projective_lifting_property (periodicHomologyMk d₁ d₀) LinearMap.id
    (periodicHomologyMk_surjective d₁ d₀)
  let σ₁ : periodicHomology d₁ d₀ →ₗ[A] LinearMap.ker d₁ := Classical.choose hex_σ₁
  have hσ₁ : periodicHomologyMk d₁ d₀ ∘ₗ σ₁ = LinearMap.id := Classical.choose_spec hex_σ₁
  let q₁ : LinearMap.ker d₁ →ₗ[A] LinearMap.range d₀ :=
    { toFun := fun z ↦ ⟨z.1 - (σ₁ (periodicHomologyMk d₁ d₀ z)).1, by
        have hmk : periodicHomologyMk d₁ d₀ (z - σ₁ (periodicHomologyMk d₁ d₀ z)) = 0 := by
          rw [map_sub]
          have h := DFunLike.congr_fun hσ₁ (periodicHomologyMk d₁ d₀ z)
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
          rw [h, sub_self]
        exact (periodicHomologyMk_eq_zero_iff d₁ d₀ _).mp hmk⟩
      map_add' := fun x y ↦ Subtype.ext <| by simp [map_add]; abel
      map_smul' := fun a x ↦ Subtype.ext <| by simp [map_smul, smul_sub] }
  let p₁ : P₁ →ₗ[A] LinearMap.range d₀ := q₁ ∘ₗ r₁
  have hp₁_sub : p₁ ∘ₗ (LinearMap.range d₀).subtype = LinearMap.id := by
    ext ⟨y, ⟨x, rfl⟩⟩
    change (r₁ (d₀ x)).1 - (σ₁ (periodicHomologyMk d₁ d₀ (r₁ (d₀ x)))).1 = d₀ x
    have hker : d₀ x ∈ LinearMap.ker d₁ := by
      rw [LinearMap.mem_ker]
      exact DFunLike.congr_fun hd₁₀ x
    have hr₁_eq : r₁ (d₀ x) = ⟨d₀ x, hker⟩ := by
      simpa using DFunLike.congr_fun hr₁_sub ⟨d₀ x, hker⟩
    rw [hr₁_eq]
    have hmk0 : periodicHomologyMk d₁ d₀ ⟨d₀ x, hker⟩ = 0 :=
      (periodicHomologyMk_eq_zero_iff d₁ d₀ _).mpr ⟨x, rfl⟩
    rw [hmk0, map_zero, Submodule.coe_zero, sub_zero]
  -- Step 4: Forward and inverse `B`-linear maps.
  let toKerB : (B ⊗[A] periodicHomology d₀ d₁) →ₗ[B] LinearMap.ker (d₀.baseChange B) :=
    { toFun := fun u ↦
        ⟨(((LinearMap.ker d₀).subtype ∘ₗ σ₀).baseChange B) u, by
          rw [LinearMap.mem_ker]
          have hcomp : d₀.baseChange B ∘ₗ ((LinearMap.ker d₀).subtype ∘ₗ σ₀).baseChange B = 0 := by
            rw [← LinearMap.baseChange_comp]
            have h0 : d₀ ∘ₗ ((LinearMap.ker d₀).subtype ∘ₗ σ₀) = 0 := by
              refine LinearMap.ext fun h ↦ LinearMap.mem_ker.mp (σ₀ h).2
            rw [h0, LinearMap.baseChange_zero]
          exact DFunLike.congr_fun hcomp u⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun b x ↦ Subtype.ext (map_smul _ b x) }
  let toFun : (B ⊗[A] periodicHomology d₀ d₁) →ₗ[B]
      periodicHomology (d₀.baseChange B) (d₁.baseChange B) :=
    periodicHomologyMk (d₀.baseChange B) (d₁.baseChange B) ∘ₗ toKerB
  let invKer : LinearMap.ker (d₀.baseChange B) →ₗ[B] (B ⊗[A] periodicHomology d₀ d₁) :=
    ((periodicHomologyMk d₀ d₁ ∘ₗ r₀).baseChange B) ∘ₗ (LinearMap.ker (d₀.baseChange B)).subtype
  have hinv_kill : periodicBoundaries (d₀.baseChange B) (d₁.baseChange B) ≤
      LinearMap.ker invKer := by
    rintro ⟨t, ht⟩ ⟨w, hw⟩
    rw [LinearMap.mem_ker]
    have hw' : d₁.baseChange B w = t := hw
    change ((periodicHomologyMk d₀ d₁ ∘ₗ r₀).baseChange B) t = 0
    rw [← hw']
    have hcomp : (periodicHomologyMk d₀ d₁ ∘ₗ r₀).baseChange B ∘ₗ d₁.baseChange B = 0 := by
      rw [← LinearMap.baseChange_comp]
      have h0 : (periodicHomologyMk d₀ d₁ ∘ₗ r₀) ∘ₗ d₁ = 0 := by
        ext y
        simp only [LinearMap.comp_apply, LinearMap.zero_apply]
        have hker : d₁ y ∈ LinearMap.ker d₀ := by
          rw [LinearMap.mem_ker]; exact DFunLike.congr_fun hd₀₁ y
        have hr₀_eq : r₀ (d₁ y) = ⟨d₁ y, hker⟩ := by
          simpa using DFunLike.congr_fun hr₀_sub ⟨d₁ y, hker⟩
        rw [hr₀_eq, periodicHomologyMk_eq_zero_iff]
        exact ⟨y, rfl⟩
      rw [h0, LinearMap.baseChange_zero]
    exact DFunLike.congr_fun hcomp w
  let invFun : periodicHomology (d₀.baseChange B) (d₁.baseChange B) →ₗ[B]
      (B ⊗[A] periodicHomology d₀ d₁) :=
    (periodicBoundaries (d₀.baseChange B) (d₁.baseChange B)).liftQ invKer hinv_kill
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · -- Right inverse: `toFun ∘ invFun = id`
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨⟨t, ht⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, toFun, toKerB, invKer,
      periodicHomologyMk_apply, Submodule.liftQ_apply, Submodule.coe_subtype]
    rw [← sub_eq_zero]
    change periodicHomologyMk (d₀.baseChange B) (d₁.baseChange B) _ -
        periodicHomologyMk (d₀.baseChange B) (d₁.baseChange B) ⟨t, ht⟩ = 0
    rw [← map_sub, periodicHomologyMk_eq_zero_iff]
    let q₀ : LinearMap.ker d₀ →ₗ[A] LinearMap.range d₁ :=
      { toFun := fun z ↦ ⟨z.1 - (σ₀ (periodicHomologyMk d₀ d₁ z)).1, by
          have hmk : periodicHomologyMk d₀ d₁ (z - σ₀ (periodicHomologyMk d₀ d₁ z)) = 0 := by
            rw [map_sub]
            have h := DFunLike.congr_fun hσ₀ (periodicHomologyMk d₀ d₁ z)
            simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
            rw [h, sub_self]
          exact (periodicHomologyMk_eq_zero_iff d₀ d₁ _).mp hmk⟩
        map_add' := fun x y ↦ Subtype.ext <| by simp [map_add]; abel
        map_smul' := fun a x ↦ Subtype.ext <| by simp [map_smul, smul_sub] }
    let k₀ : P₀ →ₗ[A] P₁ := s₁ ∘ₗ q₀ ∘ₗ r₀
    have hd₁_k₀ : d₁ ∘ₗ k₀ = (LinearMap.ker d₀).subtype ∘ₗ r₀ -
        ((LinearMap.ker d₀).subtype ∘ₗ σ₀) ∘ₗ (periodicHomologyMk d₀ d₁ ∘ₗ r₀) := by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Submodule.coe_subtype, k₀]
      have h := DFunLike.congr_fun hs₁ (q₀ (r₀ x))
      exact congrArg Subtype.val h
    have hd₀_rr : d₀.rangeRestrict = p₁ ∘ₗ d₀ := by
      ext x
      have h := DFunLike.congr_fun hp₁_sub (d₀.rangeRestrict x)
      exact (congrArg Subtype.val h).symm
    have hs₀_t : ((s₀ ∘ₗ d₀.rangeRestrict).baseChange B) t = 0 := by
      rw [hd₀_rr, ← LinearMap.comp_assoc, LinearMap.baseChange_comp, LinearMap.comp_apply,
        LinearMap.mem_ker.mp ht, map_zero]
    have ht_eq : ((LinearMap.ker d₀).subtype ∘ₗ r₀).baseChange B t = t := by
      have h1 := congrArg (fun f : P₀ →ₗ[A] P₀ ↦ f.baseChange B t) hdecomp₀
      rw [LinearMap.baseChange_add, LinearMap.baseChange_id, LinearMap.add_apply,
        LinearMap.id_apply, hs₀_t, add_zero] at h1
      exact h1
    refine ⟨-(k₀.baseChange B t), ?_⟩
    rw [map_neg]
    have hcomp := congrArg (fun f : P₀ →ₗ[A] P₀ ↦ f.baseChange B t) hd₁_k₀
    simp only [LinearMap.baseChange_comp, LinearMap.baseChange_sub, LinearMap.comp_apply,
      LinearMap.sub_apply] at hcomp
    rw [hcomp, neg_sub]
    have hht : ((LinearMap.ker d₀).subtype.baseChange B) ((r₀.baseChange B) t) = t := by
      simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using ht_eq
    rw [hht]
    change (((LinearMap.ker d₀).subtype.baseChange B)
        ((σ₀.baseChange B) ((periodicHomologyMk d₀ d₁).baseChange B (r₀.baseChange B t)))) - t =
      (((LinearMap.ker d₀).subtype ∘ₗ σ₀).baseChange B)
        (((periodicHomologyMk d₀ d₁ ∘ₗ r₀).baseChange B) t) - t
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  · -- Left inverse: `invFun ∘ toFun = id`
    refine LinearMap.ext fun u ↦ ?_
    change (((periodicHomologyMk d₀ d₁ ∘ₗ r₀).baseChange B) ∘ₗ
        (((LinearMap.ker d₀).subtype ∘ₗ σ₀).baseChange B)) u = u
    rw [← LinearMap.baseChange_comp]
    have hid : (periodicHomologyMk d₀ d₁ ∘ₗ r₀) ∘ₗ ((LinearMap.ker d₀).subtype ∘ₗ σ₀) =
        LinearMap.id := by
      calc (periodicHomologyMk d₀ d₁ ∘ₗ r₀) ∘ₗ ((LinearMap.ker d₀).subtype ∘ₗ σ₀)
          = periodicHomologyMk d₀ d₁ ∘ₗ (r₀ ∘ₗ (LinearMap.ker d₀).subtype) ∘ₗ σ₀ := by
              simp only [LinearMap.comp_assoc]
        _ = periodicHomologyMk d₀ d₁ ∘ₗ σ₀ := by rw [hr₀_sub, LinearMap.id_comp]
        _ = LinearMap.id := hσ₀
    rw [hid, LinearMap.baseChange_id, LinearMap.id_apply]

/-- Over an equicharacteristic-zero DVR `A` with uniformizer `ϖ` and derivation `D` satisfying
`IsUnit (D ϖ)`, if `P₀, P₁` are finitely generated torsion-free (e.g. finite free/projective)
`A`-modules forming a 2-periodic complex `(d₀, d₁)` with a chain connection `(conn₀, conn₁)`, then
periodic homology commutes with arbitrary base change `B` (including every residue field
`A ⧸ 𝔭`). -/
noncomputable def periodicHomologyBaseChangeEquivOfDVR
    {K : Type uK} [CommRing K] [Algebra K A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℚ A]
    [Module K P₀] [IsScalarTower K A P₀] [Module K P₁] [IsScalarTower K A P₁]
    [Module.Finite A P₀] [Module.Finite A P₁]
    [Module.IsTorsionFree A P₀] [Module.IsTorsionFree A P₁]
    (B : Type uB) [CommRing B] [Algebra A B]
    {D : Derivation K A A} {ϖ : A} (hϖ : Irreducible ϖ) (hDϖ : IsUnit (D ϖ))
    (d₀ : P₀ →ₗ[A] P₁) (d₁ : P₁ →ₗ[A] P₀)
    (hd₀₁ : d₀ ∘ₗ d₁ = 0) (hd₁₀ : d₁ ∘ₗ d₀ = 0)
    {conn₀ : P₀ →ₗ[K] P₀} {conn₁ : P₁ →ₗ[K] P₁}
    (hconn₀ : Module.IsDerivationConnection D conn₀)
    (hconn₁ : Module.IsDerivationConnection D conn₁)
    (hcomm₀ : conn₁ ∘ₗ d₀.restrictScalars K = d₀.restrictScalars K ∘ₗ conn₀)
    (hcomm₁ : conn₀ ∘ₗ d₁.restrictScalars K = d₁.restrictScalars K ∘ₗ conn₁) :
    (B ⊗[A] periodicHomology d₀ d₁) ≃ₗ[B]
      periodicHomology (d₀.baseChange B) (d₁.baseChange B) := by
  have hH₀ := free_periodicHomology_of_isDiscreteValuationRing hϖ hDϖ hconn₀ hcomm₀ hcomm₁
  have hH₁ := free_periodicHomology_of_isDiscreteValuationRing hϖ hDϖ hconn₁ hcomm₁ hcomm₀
  have : Module.Free A (periodicHomology d₀ d₁) := hH₀.2
  have : Module.Free A (periodicHomology d₁ d₀) := hH₁.2
  have : Module.Finite A (LinearMap.range d₀) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range d₀))
  have : Module.Finite A (LinearMap.range d₁) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range d₁))
  have : Module.Free A (LinearMap.range d₀) := Module.free_of_finite_type_torsion_free'
  have : Module.Free A (LinearMap.range d₁) := Module.free_of_finite_type_torsion_free'
  exact periodicHomologyBaseChangeEquiv B d₀ d₁ hd₀₁ hd₁₀

end PeriodicBaseChange

end LinearMap

/-! ### 3. Formal Power-Series ODE Recursion and Horizontal Matrix Frames -/

namespace PowerSeries

section RingDerivative

variable {R : Type uR} [Ring R]

/-- The formal derivative `d/dX` on `PowerSeries R` for an arbitrary (possibly noncommutative)
ring `R`, defined coefficientwise by
`coeff n (ringDerivative f) = (n + 1 : ℕ) • coeff (n + 1) f`. -/
noncomputable def ringDerivative (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n + 1 : ℕ) • coeff (n + 1) f

/-- Definitional equality for `PowerSeries.ringDerivative`. -/
theorem ringDerivative_def (f : R⟦X⟧) :
    ringDerivative f = PowerSeries.mk fun n ↦ (n + 1 : ℕ) • coeff (n + 1) f :=
  rfl

@[simp, grind =]
theorem coeff_ringDerivative (f : R⟦X⟧) (n : ℕ) :
    coeff n (ringDerivative f) = (n + 1 : ℕ) • coeff (n + 1) f :=
  coeff_mk n _

@[simp]
theorem ringDerivative_zero : ringDerivative (0 : R⟦X⟧) = 0 := by
  ext n; simp

@[simp]
theorem ringDerivative_one : ringDerivative (1 : R⟦X⟧) = 0 := by
  ext n; simp [coeff_one]

@[simp]
theorem ringDerivative_C (r : R) : ringDerivative (C r) = 0 := by
  ext n; simp

theorem ringDerivative_add (f g : R⟦X⟧) :
    ringDerivative (f + g) = ringDerivative f + ringDerivative g := by
  ext n; simp [map_add, smul_add]

theorem ringDerivative_neg (f : R⟦X⟧) :
    ringDerivative (-f) = -ringDerivative f := by
  ext n; simp [map_neg, smul_neg]

theorem ringDerivative_sub (f g : R⟦X⟧) :
    ringDerivative (f - g) = ringDerivative f - ringDerivative g := by
  ext n; simp [map_sub, smul_sub]

/-- Over a commutative ring, `ringDerivative` agrees with Mathlib's `PowerSeries.derivative`. -/
theorem ringDerivative_eq_derivative {S : Type*} [CommRing S] (f : S⟦X⟧) :
    ringDerivative f = PowerSeries.derivative f := by
  ext n
  rw [coeff_ringDerivative, PowerSeries.coeff_derivative, nsmul_eq_mul, mul_comm]
  norm_cast

/-- Noncommutative Leibniz rule for `PowerSeries.ringDerivative`:
`(f * g)' = f' * g + f * g'`. -/
theorem ringDerivative_mul (f g : R⟦X⟧) :
    ringDerivative (f * g) = ringDerivative f * g + f * ringDerivative g := by
  ext n
  rw [coeff_ringDerivative, coeff_mul, map_add, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (ringDerivative f) * coeff j g) n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i f * coeff j (ringDerivative g)) n]
  simp only [coeff_ringDerivative, smul_mul_assoc, mul_smul_comm]
  have hsplit : ∀ k ∈ Finset.range (n + 2),
      (n + 1) • (coeff k f * coeff (n + 1 - k) g) =
        k • (coeff k f * coeff (n + 1 - k) g) +
        (n + 1 - k) • (coeff k f * coeff (n + 1 - k) g) := fun k hk ↦ by
    rw [← add_nsmul, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [Finset.smul_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [zero_smul, add_zero, Nat.succ_sub_succ_eq_sub]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : n + 1 - i = (n - i) + 1 := Nat.sub_add_comm hle
    rw [hsub]

end RingDerivative

section ODERecursion

variable {R : Type uR} [Ring R] [Algebra ℚ R]

/-- Coefficient recursion for the formal ODE `G' = -A * G`, `G(0) = 1`:
`G_0 = 1`, `G_{n+1} = -(1 / (n + 1)) • ∑_{i=0}^{n} A_i * G_{n - i}`. -/
noncomputable def odeSolutionCoeff (A : R⟦X⟧) : ℕ → R
  | 0 => 1
  | n + 1 =>
    -(algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
      ∑ i : Fin (n + 1), coeff i.1 A * odeSolutionCoeff A (n - i.1))

@[simp]
theorem odeSolutionCoeff_zero (A : R⟦X⟧) : odeSolutionCoeff A 0 = 1 := by
  simp [odeSolutionCoeff]

theorem odeSolutionCoeff_succ (A : R⟦X⟧) (n : ℕ) :
    odeSolutionCoeff A (n + 1) =
      -(algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
        ∑ i ∈ Finset.range (n + 1), coeff i A * odeSolutionCoeff A (n - i)) := by
  rw [odeSolutionCoeff, Fin.sum_univ_eq_sum_range (fun i ↦ coeff i A * odeSolutionCoeff A (n - i))]

/-- Exact recursion identity `(n + 1) • G_{n+1} = - ∑_{i = 0}^{n} A_i * G_{n - i}`. -/
theorem nsmul_odeSolutionCoeff_succ (A : R⟦X⟧) (n : ℕ) :
    (n + 1 : ℕ) • odeSolutionCoeff A (n + 1) =
      -(∑ i ∈ Finset.range (n + 1), coeff i A * odeSolutionCoeff A (n - i)) := by
  rw [odeSolutionCoeff_succ, smul_neg, nsmul_eq_mul, ← mul_assoc]
  have hunit : ((n + 1 : ℕ) : R) * algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    have hq : ((n + 1 : ℕ) : ℚ) * (1 / ((n + 1 : ℕ) : ℚ)) = 1 :=
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    rw [hq, map_one]
  rw [hunit, one_mul]

/-- The unique formal power series solution `G : R⟦X⟧` to `G' = -A * G` with `G(0) = 1`. -/
noncomputable def odeSolution (A : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (odeSolutionCoeff A)

/-- Definitional equality for `PowerSeries.odeSolution`. -/
theorem odeSolution_def (A : R⟦X⟧) :
    odeSolution A = PowerSeries.mk (odeSolutionCoeff A) :=
  rfl

@[simp, grind =]
theorem coeff_odeSolution (A : R⟦X⟧) (n : ℕ) :
    coeff n (odeSolution A) = odeSolutionCoeff A n :=
  coeff_mk n _

@[simp, grind =]
theorem constantCoeff_odeSolution (A : R⟦X⟧) :
    constantCoeff (odeSolution A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_odeSolution, odeSolutionCoeff_zero]

/-- `G = odeSolution A` satisfies the formal differential equation `G' = -A * G`. -/
theorem ringDerivative_odeSolution (A : R⟦X⟧) :
    ringDerivative (odeSolution A) = -A * odeSolution A := by
  ext n
  rw [coeff_ringDerivative, coeff_odeSolution, nsmul_odeSolutionCoeff_succ, neg_mul, map_neg,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i A * coeff j (odeSolution A)) n]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_odeSolution]

/-- Uniqueness of the formal ODE solution: any `G : R⟦X⟧` with `G' = -A * G` and `G(0) = 1`
equals `odeSolution A`. -/
theorem odeSolution_unique (A G : R⟦X⟧) (hG' : ringDerivative G = -A * G)
    (hG0 : constantCoeff G = 1) : G = odeSolution A := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, hG0, coeff_odeSolution, odeSolutionCoeff_zero]
    | succ k =>
      have h1 := congrArg (coeff k) hG'
      rw [coeff_ringDerivative, neg_mul, map_neg, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i A * coeff j G) k] at h1
      have h2 := nsmul_odeSolutionCoeff_succ A k
      have hsum : ∑ i ∈ Finset.range (k + 1), coeff i A * coeff (k - i) G =
          ∑ i ∈ Finset.range (k + 1), coeff i A * odeSolutionCoeff A (k - i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt : k - i < k + 1 := by omega
        rw [ih (k - i) hlt, coeff_odeSolution]
      rw [hsum, ← h2] at h1
      have hmul := congrArg (fun x : R ↦ algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * x) h1
      have hcancel : ∀ x : R,
          algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) • x) = x := fun x ↦ by
        rw [nsmul_eq_mul, ← mul_assoc]
        have hq : (1 / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ) = 1 :=
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        have hr : algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : R) = 1 := by
          rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq, map_one]
        rw [hr, one_mul]
      rw [hcancel, hcancel] at hmul
      simpa [coeff_odeSolution] using hmul

/-- The formal ODE solution `odeSolution A` is a unit in `R⟦X⟧` (its constant term is `1`). -/
theorem isUnit_odeSolution (A : R⟦X⟧) : IsUnit (odeSolution A) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_odeSolution]; exact isUnit_one)

/-- For `A = 0`, the unique formal ODE solution is `1`. -/
@[simp]
theorem odeSolution_zero : odeSolution (0 : R⟦X⟧) = 1 :=
  (odeSolution_unique 0 1 (by simp) (by simp)).symm

/-- Horizontal frame specialization for square matrices over any commutative `ℚ`-algebra `K`
(in particular any characteristic-zero field `K`): given `A : PowerSeries (Matrix m m K)`,
`matrixOdeSolution A` is the unique invertible matrix power series satisfying `G' = -A * G`
and `G(0) = 1`. -/
noncomputable def matrixOdeSolution {K : Type uK} {m : Type*} [CommRing K] [Algebra ℚ K]
    [Fintype m] [DecidableEq m] (A : (Matrix m m K)⟦X⟧) : (Matrix m m K)⟦X⟧ :=
  odeSolution A

theorem matrixOdeSolution_def {K : Type uK} {m : Type*} [CommRing K] [Algebra ℚ K]
    [Fintype m] [DecidableEq m] (A : (Matrix m m K)⟦X⟧) :
    matrixOdeSolution A = odeSolution A :=
  rfl

theorem isUnit_matrixOdeSolution {K : Type uK} {m : Type*} [CommRing K] [Algebra ℚ K]
    [Fintype m] [DecidableEq m] (A : (Matrix m m K)⟦X⟧) :
    IsUnit (matrixOdeSolution A) :=
  isUnit_odeSolution A

theorem ringDerivative_matrixOdeSolution {K : Type uK} {m : Type*} [CommRing K] [Algebra ℚ K]
    [Fintype m] [DecidableEq m] (A : (Matrix m m K)⟦X⟧) :
    ringDerivative (matrixOdeSolution A) = -A * matrixOdeSolution A :=
  ringDerivative_odeSolution A

theorem constantCoeff_matrixOdeSolution {K : Type uK} {m : Type*} [CommRing K] [Algebra ℚ K]
    [Fintype m] [DecidableEq m] (A : (Matrix m m K)⟦X⟧) :
    constantCoeff (matrixOdeSolution A) = 1 :=
  constantCoeff_odeSolution A

/-- Concrete `[Nontrivial]` witness for the ODE solution: for a constant series `C a`,
`odeSolution (C a)` has `n`-th coefficient `(1 / n!) * (-a)^n` and is a unit. -/
theorem odeSolution_C_coeff (a : R) (n : ℕ) :
    coeff n (odeSolution (C a)) = algebraMap ℚ R (1 / (n ! : ℚ)) * (-a) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [coeff_odeSolution, odeSolutionCoeff_succ]
    have hsum : ∑ i ∈ Finset.range (k + 1), coeff i (C a) * odeSolutionCoeff (C a) (k - i) =
        a * odeSolutionCoeff (C a) k := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [coeff_C, hi]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
    rw [hsum, ← coeff_odeSolution (C a) k, ih]
    have hfact : algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * algebraMap ℚ R (1 / (k ! : ℚ)) =
        algebraMap ℚ R (1 / (((k + 1) ! : ℕ) : ℚ)) := by
      rw [← map_mul]; congr 1
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
    have hcomm : a * algebraMap ℚ R (1 / (k ! : ℚ)) = algebraMap ℚ R (1 / (k ! : ℚ)) * a :=
      (Algebra.commutes (1 / (k ! : ℚ)) a).symm
    calc -(algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
            (a * (algebraMap ℚ R (1 / (k ! : ℚ)) * (-a) ^ k)))
        = -(algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
            (a * algebraMap ℚ R (1 / (k ! : ℚ))) * (-a) ^ k) := by simp only [mul_assoc]
      _ = -(algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
            (algebraMap ℚ R (1 / (k ! : ℚ)) * a) * (-a) ^ k) := by rw [hcomm]
      _ = -(algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
            algebraMap ℚ R (1 / (k ! : ℚ)) * (a * (-a) ^ k)) := by simp only [mul_assoc]
      _ = algebraMap ℚ R (1 / (((k + 1) ! : ℕ) : ℚ)) * (-a) ^ (k + 1) := by
            rw [hfact, pow_succ', neg_mul, mul_neg, ← mul_neg]

end ODERecursion

end PowerSeries

/-! ### 4. Formal Exponential Transport Operator on `A((u))[[t]]` -/

namespace LaurentSeries

section FormalTransport

variable (A : Type uA) [CommRing A]

/-- The inverse Laurent parameter `u⁻¹ = single (-1) 1` in `A⸨X⸩ = LaurentSeries A`. -/
noncomputable def uInv : LaurentSeries A :=
  HahnSeries.single (-1 : ℤ) (1 : A)

/-- The Laurent parameter `u = single 1 1` in `A⸨X⸩ = LaurentSeries A`. -/
noncomputable def uParam : LaurentSeries A :=
  HahnSeries.single (1 : ℤ) (1 : A)

variable {A}

@[simp]
theorem uParam_mul_uInv : uParam A * uInv A = 1 := by
  simp [uParam, uInv, HahnSeries.single_mul_single]

@[simp]
theorem uInv_mul_uParam : uInv A * uParam A = 1 := by
  simp [uParam, uInv, HahnSeries.single_mul_single]

/-- Coefficientwise embedding of `A⟦X⟧` into `(LaurentSeries A)⟦X⟧` (mapping each `t`-coefficient
`c ∈ A` to the constant Laurent series `HahnSeries.C c ∈ A⸨u⸩`). -/
noncomputable def embedPowerSeries : A⟦X⟧ →+* (LaurentSeries A)⟦X⟧ :=
  PowerSeries.map (HahnSeries.C : A →+* LaurentSeries A)

/-- Definitional equality for `LaurentSeries.embedPowerSeries`. -/
theorem embedPowerSeries_def :
    embedPowerSeries (A := A) = PowerSeries.map (HahnSeries.C : A →+* LaurentSeries A) :=
  rfl

@[simp, grind =]
theorem coeff_embedPowerSeries (f : A⟦X⟧) (j : ℕ) :
    PowerSeries.coeff j (embedPowerSeries f) = HahnSeries.C (PowerSeries.coeff j f) :=
  PowerSeries.coeff_map (HahnSeries.C : A →+* LaurentSeries A) j f

@[simp, grind =]
theorem constantCoeff_embedPowerSeries (f : A⟦X⟧) :
    PowerSeries.constantCoeff (embedPowerSeries f) =
      HahnSeries.C (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_embedPowerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem derivative_embedPowerSeries (f : A⟦X⟧) :
    PowerSeries.derivative (embedPowerSeries f) = embedPowerSeries (PowerSeries.derivative f) := by
  ext j
  rw [PowerSeries.coeff_derivative, coeff_embedPowerSeries, coeff_embedPowerSeries,
    PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one]

/-- The scaled series `u⁻¹ * embedPowerSeries a` in `(LaurentSeries A)⟦X⟧`. -/
noncomputable def scaledPotential (a : A⟦X⟧) : (LaurentSeries A)⟦X⟧ :=
  PowerSeries.C (uInv A) * embedPowerSeries a

@[simp, grind =]
theorem constantCoeff_scaledPotential (a : A⟦X⟧) :
    PowerSeries.constantCoeff (scaledPotential a) =
      uInv A * HahnSeries.C (PowerSeries.constantCoeff a) := by
  simp [scaledPotential]

theorem constantCoeff_scaledPotential_eq_zero {a : A⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (scaledPotential a) = 0 := by
  simp [scaledPotential, ha]

theorem derivative_scaledPotential (a : A⟦X⟧) :
    PowerSeries.derivative (scaledPotential a) =
      PowerSeries.C (uInv A) * embedPowerSeries (PowerSeries.derivative a) := by
  rw [scaledPotential, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
    smul_eq_mul, derivative_embedPowerSeries]

/-- If `a : R⟦X⟧` has zero constant term, then `coeff j (a ^ m) = 0` whenever `j < m`. -/
theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) {m j : ℕ} (hjm : j < m) :
    PowerSeries.coeff j (a ^ m) = 0 := by
  have hord : (m : ENat) ≤ (a ^ m).order :=
    PowerSeries.le_order_pow_of_constantCoeff_eq_zero m ha
  exact PowerSeries.coeff_of_lt_order j (lt_of_lt_of_le (Nat.cast_lt.mpr hjm) hord)

variable [Algebra ℚ A]

/-- The formal exponential transport operator `T(a) = exp(u⁻¹ a(t))` in `(LaurentSeries A)⟦X⟧`,
defined directly via the finite coefficient sum
`coeff j (T a) = ∑_{m = 0}^{j} (1 / m!) • (u⁻¹) ^ m * coeff j (a ^ m)`.
When `constantCoeff a = 0`, this equals `PowerSeries.subst (u⁻¹ • a(t)) (PowerSeries.exp A⸨u⸩)`. -/
noncomputable def formalTransport (a : A⟦X⟧) : (LaurentSeries A)⟦X⟧ :=
  PowerSeries.mk fun j ↦
    ∑ m ∈ Finset.range (j + 1),
      HahnSeries.C (algebraMap ℚ A (1 / (m ! : ℚ))) *
        (uInv A) ^ m * HahnSeries.C (PowerSeries.coeff j (a ^ m))

/-- Definitional equality unfolding `LaurentSeries.formalTransport`. -/
theorem formalTransport_def (a : A⟦X⟧) :
    formalTransport a = PowerSeries.mk fun j ↦
      ∑ m ∈ Finset.range (j + 1),
        HahnSeries.C (algebraMap ℚ A (1 / (m ! : ℚ))) *
          (uInv A) ^ m * HahnSeries.C (PowerSeries.coeff j (a ^ m)) :=
  rfl

@[simp, grind =]
theorem coeff_formalTransport (a : A⟦X⟧) (j : ℕ) :
    PowerSeries.coeff j (formalTransport a) =
      ∑ m ∈ Finset.range (j + 1),
        HahnSeries.C (algebraMap ℚ A (1 / (m ! : ℚ))) *
          (uInv A) ^ m * HahnSeries.C (PowerSeries.coeff j (a ^ m)) :=
  PowerSeries.coeff_mk j _

/-- At `t = 0`, `formalTransport a` has constant term `1`. -/
@[simp, grind =]
theorem constantCoeff_formalTransport (a : A⟦X⟧) :
    PowerSeries.constantCoeff (formalTransport a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalTransport]
  simp

/-- For `a = 0`, `formalTransport 0 = 1`. -/
@[simp]
theorem formalTransport_zero : formalTransport (0 : A⟦X⟧) = 1 := by
  refine PowerSeries.ext fun j ↦ ?_
  rw [coeff_formalTransport, PowerSeries.coeff_one]
  cases j with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    cases m with
    | zero => simp [PowerSeries.coeff_one]
    | succ r => simp [zero_pow (Nat.succ_ne_zero r)]

/-- Identification of `formalTransport a` with the power-series substitution
`(PowerSeries.exp (LaurentSeries A)).subst (scaledPotential a)` whenever `constantCoeff a = 0`. -/
theorem formalTransport_eq_subst_exp {a : A⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    formalTransport a =
      (PowerSeries.exp (LaurentSeries A)).subst (scaledPotential a) := by
  have hsub : PowerSeries.HasSubst (scaledPotential a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_scaledPotential_eq_zero ha)
  refine PowerSeries.ext fun j ↦ ?_
  rw [coeff_formalTransport, PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_exp, scaledPotential, mul_pow, ← map_pow PowerSeries.C,
      PowerSeries.coeff_C_mul, ← map_pow embedPowerSeries, coeff_embedPowerSeries]
    have halg : algebraMap ℚ (LaurentSeries A) (1 / (m ! : ℚ)) =
        HahnSeries.C (algebraMap ℚ A (1 / (m ! : ℚ))) := by
      have hcomp : algebraMap ℚ (LaurentSeries A) =
          (HahnSeries.C : A →+* LaurentSeries A).comp (algebraMap ℚ A) :=
        Subsingleton.elim _ _
      exact DFunLike.congr_fun hcomp (1 / (m ! : ℚ))
    rw [halg, smul_eq_mul, mul_assoc]
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    push Not at hlt
    have hzero : PowerSeries.coeff j (scaledPotential a ^ m) = 0 :=
      coeff_pow_eq_zero_of_lt (constantCoeff_scaledPotential_eq_zero ha) hlt
    exact hm (by simp [hzero])

/-- Formal horizontal differential equation:
`∂_t (T a) = u⁻¹ * (∂_t a) * T a`. -/
theorem derivative_formalTransport {a : A⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.derivative (formalTransport a) =
      PowerSeries.C (uInv A) * embedPowerSeries (PowerSeries.derivative a) *
        formalTransport a := by
  have hsub : PowerSeries.HasSubst (scaledPotential a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_scaledPotential_eq_zero ha)
  rw [formalTransport_eq_subst_exp ha, PowerSeries.derivative_subst hsub,
    PowerSeries.derivative_exp, derivative_scaledPotential, mul_comm]

/-- Multiplicativity of formal exponential transport: `T(a + b) = T(a) * T(b)` for
`a, b ∈ t • A[[t]]`. -/
theorem formalTransport_add {a b : A⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    formalTransport (a + b) = formalTransport a * formalTransport b := by
  have hab : PowerSeries.constantCoeff (a + b) = 0 := by simp [ha, hb]
  let P : (LaurentSeries A)⟦X⟧ :=
    -(PowerSeries.C (uInv A) * embedPowerSeries (PowerSeries.derivative (a + b)))
  have h1 : formalTransport (a + b) = PowerSeries.odeSolution P := by
    refine PowerSeries.odeSolution_unique P (formalTransport (a + b)) ?_
      (constantCoeff_formalTransport _)
    rw [PowerSeries.ringDerivative_eq_derivative, derivative_formalTransport hab]
    simp only [P, neg_neg]
  have h2 : formalTransport a * formalTransport b = PowerSeries.odeSolution P := by
    refine PowerSeries.odeSolution_unique P (formalTransport a * formalTransport b) ?_ ?_
    · rw [PowerSeries.ringDerivative_eq_derivative, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        derivative_formalTransport ha, derivative_formalTransport hb]
      simp only [P, neg_neg, map_add]
      ring
    · simp [constantCoeff_formalTransport]
  exact h1.trans h2.symm

/-- Inverse law: `T(a) * T(-a) = 1` for every `a ∈ t • A[[t]]`. -/
theorem formalTransport_mul_neg {a : A⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    formalTransport a * formalTransport (-a) = 1 := by
  rw [← formalTransport_add ha (by simp [ha]), add_neg_cancel, formalTransport_zero]

/-- `formalTransport a` is a unit in `(LaurentSeries A)⟦X⟧`
(with inverse `formalTransport (-a)`). -/
theorem isUnit_formalTransport {a : A⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    IsUnit (formalTransport a) :=
  IsUnit.of_mul_eq_one (formalTransport (-a)) (formalTransport_mul_neg ha)

/-- Operator form of the horizontal transport equation (`thm:v5-formal-transport`):
for `F : A⟦X⟧` and `a = F - C (F 0)`, multiplying by `T = formalTransport a` intertwines
`∂_t - u⁻¹ (∂_t F)` with `∂_t`, i.e.
`(∂_t - u⁻¹ ∂_t F) (T * x) = T * (∂_t x)` for every `x : (LaurentSeries A)⟦X⟧`. -/
theorem formalTransport_horizontal_eq (F : A⟦X⟧) (x : (LaurentSeries A)⟦X⟧) :
    let a := F - PowerSeries.C (PowerSeries.constantCoeff F)
    let T := formalTransport a
    PowerSeries.derivative (T * x) -
        PowerSeries.C (uInv A) * embedPowerSeries (PowerSeries.derivative F) * (T * x) =
      T * PowerSeries.derivative x := by
  intro a T
  have ha : PowerSeries.constantCoeff a = 0 := by simp [a]
  have hda : PowerSeries.derivative a = PowerSeries.derivative F := by
    simp [a, map_sub, PowerSeries.derivative_C]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivative_formalTransport ha, hda]
  ring

/-- Coefficient recursion for `T = formalTransport (F - C (F 0))`:
`(j + 1) • T_{j+1} = u⁻¹ * ∑_{m = 1}^{j + 1} m • F_m * T_{j + 1 - m}`. -/
theorem coeff_formalTransport_recursion (F : A⟦X⟧) (j : ℕ) :
    let a := F - PowerSeries.C (PowerSeries.constantCoeff F)
    let T := formalTransport a
    (j + 1 : ℕ) • PowerSeries.coeff (j + 1) T =
      uInv A * ∑ m ∈ Finset.range (j + 1),
        HahnSeries.C ((m + 1 : ℕ) • PowerSeries.coeff (m + 1) F) *
          PowerSeries.coeff (j - m) T := by
  intro a T
  have ha : PowerSeries.constantCoeff a = 0 := by simp [a]
  have hda : PowerSeries.derivative a = PowerSeries.derivative F := by
    simp [a, map_sub, PowerSeries.derivative_C]
  have h := congrArg (PowerSeries.coeff j) (derivative_formalTransport ha)
  rw [PowerSeries.coeff_derivative, hda, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m k ↦ PowerSeries.coeff m (embedPowerSeries (PowerSeries.derivative F)) *
        PowerSeries.coeff k T) j] at h
  rw [nsmul_eq_mul, mul_comm ((j + 1 : ℕ) : LaurentSeries A)]
  have hcast : ((j + 1 : ℕ) : LaurentSeries A) = (j : LaurentSeries A) + 1 := by push_cast; rfl
  rw [hcast, h]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_embedPowerSeries, PowerSeries.coeff_derivative, nsmul_eq_mul]
  congr 1
  rw [mul_comm, Nat.cast_add, Nat.cast_one]

/-- Algebraic intertwining identity `D_t ∘ T = T ∘ D_0` for twisted differentials
`D_0(α) = u * d(α) - dF_0 * α` and `D_t(α) = u * d(α) - dF * α`:
given any `R`-linear derivation-like operator `d` on a commutative algebra `Ω` extending
`(LaurentSeries A)⟦X⟧` satisfying `d (T * α) = (d T) * α + T * (d α)` and
`d T = u⁻¹ * (dF - dF_0) * T`, multiplying by `T` intertwines `D_t` with `D_0`. -/
theorem formalTransport_intertwine_twistedDiff
    {Ω : Type*} [CommRing Ω] [Algebra (LaurentSeries A)⟦X⟧ Ω]
    (d : Ω → Ω) (dF dF₀ : Ω) {a : A⟦X⟧}
    (hleib : ∀ x y : Ω, d (x * y) = d x * y + x * d y)
    (hdT : d (algebraMap (LaurentSeries A)⟦X⟧ Ω (formalTransport a)) =
      algebraMap (LaurentSeries A)⟦X⟧ Ω (PowerSeries.C (uInv A)) * (dF - dF₀) *
        algebraMap (LaurentSeries A)⟦X⟧ Ω (formalTransport a))
    (α : Ω) :
    let u : Ω := algebraMap (LaurentSeries A)⟦X⟧ Ω (PowerSeries.C (uParam A))
    let T : Ω := algebraMap (LaurentSeries A)⟦X⟧ Ω (formalTransport a)
    (u * d (T * α) - dF * (T * α)) = T * (u * d α - dF₀ * α) := by
  intro u T
  have hu : u * algebraMap (LaurentSeries A)⟦X⟧ Ω (PowerSeries.C (uInv A)) = 1 := by
    simp only [u, ← map_mul, uParam_mul_uInv, map_one]
  calc u * d (T * α) - dF * (T * α)
      = u * (d T * α + T * d α) - dF * (T * α) := by rw [hleib]
    _ = u * (algebraMap (LaurentSeries A)⟦X⟧ Ω (PowerSeries.C (uInv A)) * (dF - dF₀) * T * α +
          T * d α) - dF * (T * α) := by rw [hdT]
    _ = (u * algebraMap (LaurentSeries A)⟦X⟧ Ω (PowerSeries.C (uInv A))) * (dF - dF₀) * T * α +
          u * (T * d α) - dF * (T * α) := by ring
    _ = 1 * (dF - dF₀) * T * α + u * (T * d α) - dF * (T * α) := by rw [hu]
    _ = T * (u * d α - dF₀ * α) := by ring

end FormalTransport

end LaurentSeries
