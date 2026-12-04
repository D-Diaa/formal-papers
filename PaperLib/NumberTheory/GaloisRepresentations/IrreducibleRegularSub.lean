module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.NatPrime
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic and Local-Steinberg Irreducibility of Regular Galois Representations

Linear-algebraic, local-monodromy, and arithmetic-discriminant foundations for generic and
local-Steinberg absolute irreducibility of regular algebraic conjugate-self-dual Galois
representations and vanishing of global trace-zero adjoint invariants in Schlessinger
deformation theory.

1. **Invariant Submodules, Schur Scalarity, and Trace-Zero Adjoint Vanishing**:
   Every nonzero intertwining endomorphism of an irreducible representation on `Fin n → K` is
   bijective, and any intertwining endomorphism admitting an eigenvector reduces to
   `Algebra.linearMap`. Whenever `(n : K) ≠ 0` (in particular over characteristic zero), scalar
   endomorphisms intersect `traceZeroEndo` (`𝔰𝔩_n(K)`) trivially, forcing vanishing of global
   adjoint invariants $H^0(G, \mathrm{ad}^0 \rho) = 0$ and pinning the unobstructed Schlessinger
   tangent dimension to the global Euler--Poincaré characteristic.
2. **Local Steinberg Nilpotent Monodromy Flag Rigidity and Weight-Transverse Irreducibility**:
   The nilpotent shift `steinbergShift K n` satisfies `(N^r)_{i,j} = δ_{i+r,j}`, $N^n = 0$,
   $N^{n-1} \ne 0$, and **Steinberg Flag Rigidity**: its invariant subspaces are uniquely the
   coordinate flags `steinbergFlag K n m` (`0 ≤ m ≤ n`). Adjoining any operator `Φ` with
   `Φ ⟨n - 1, _⟩ ⟨0, _⟩ ≠ 0` yields irreducibility over `K`, absolute irreducibility under
   field extensions `K →+* L`, and constructive Schur scalarity over arbitrary fields.
3. **Regular Conjugate-Self-Dual Hodge--Tate Weights and Cofinite-Prime Irreducibility**:
   Strict monotonicity, conjugate-self-dual purity `h_i + h_{n-1-i} = w`, odd-rank central
   weight parity, unit-step subset rigidity, and cofinite-prime residual mod-`ℓ` irreducibility
   outside `badPrimes Δ` with asymptotic density zero.
4. **Concrete Rational Ground Pairs and Hypothesis-Sharpness Counterexamples**:
   Explicit rank-`2` and rank-`3` Steinberg--Weyl pairs over `ℚ` and four counterexamples
   demonstrating sharpness of transverse mixing, local monodromy, good primes, and regularity.

## Main declarations

* `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.IsInvariantSub`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.IsIrreducibleRep`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.intertwiningSub`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.schur_bijective_of_ne_zero`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.schur_scalar_of_eigenvalue`.
* `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.traceZeroEndo`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.adjointZeroInvariants`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.adjointZero_eq_bot_of_scalar`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.schlessinger_tangent_lower`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.schlessinger_tangent_unobs`.
* `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.steinbergShift`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.steinbergFlag`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.steinberg_invariant_eq_flag`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.steinberg_commutant_toeplitz`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.isIrreducible_steinberg_trans`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.isAbsIrreducible_steinberg`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.schur_scalar_steinberg_trans`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.adjointZero_steinberg_trans`.
* `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.IsRegularWeights`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.IsConjugateSelfDualWeights`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.badPrimes`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.generic_mod_prime_irreducible`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.generic_mod_prime_adjointZero`.
* `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.SteinbergRepPair`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.steinbergRankTwoPair`,
  `NumberTheory.GaloisRepresentations.IrreducibleRegularSub.steinbergRankThreePair`.

## References

* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of
  weight*, Ann. of Math. (2) **179** (2014), no. 2, 501--609, Theorem 5.5.1.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1--181.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009).
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.IrreducibleRegularSub

/-! ### 1. Invariant submodules, irreducibility, and Schur endomorphism scalarity -/

section InvariantAndSchur

variable {ι K : Type*} [Field K] {n : ℕ}

/-- Linear representation on `Fin n → K` attached to a matrix family `M` via `Matrix.toLin'`. -/
def matFamilyRep (M : ι → Matrix (Fin n) (Fin n) K) (i : ι) :
    (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.toLin' (M i)

/-- Pointwise action of `matFamilyRep` by left matrix-vector multiplication `mulVec`. -/
@[scoped simp]
theorem matFamilyRep_apply (M : ι → Matrix (Fin n) (Fin n) K) (i : ι) (v : Fin n → K) :
    matFamilyRep M i v = (M i).mulVec v := rfl

/-- A submodule `W ≤ (Fin n → K)` is `ρ`-invariant when every `ρ i` maps `W` into `W`. -/
def IsInvariantSub (ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K))
    (W : Submodule K (Fin n → K)) : Prop := ∀ i : ι, ∀ v ∈ W, ρ i v ∈ W

/-- The zero submodule `⊥` is invariant under every linear operator family. -/
@[scoped simp]
theorem isInvariantSub_bot (ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)) : IsInvariantSub ρ ⊥ := by
  intro i v hv
  rw [Submodule.mem_bot] at hv
  rw [hv, map_zero]
  exact Submodule.zero_mem ⊥

/-- The full ambient space `⊤` is invariant under every linear operator family. -/
@[scoped simp]
theorem isInvariantSub_top (ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)) : IsInvariantSub ρ ⊤ :=
  fun _ _ _ ↦ Submodule.mem_top

/-- The intersection of two `ρ`-invariant submodules is `ρ`-invariant. -/
theorem isInvariantSub_inf {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {W₁ W₂ : Submodule K (Fin n → K)} (h₁ : IsInvariantSub ρ W₁) (h₂ : IsInvariantSub ρ W₂) :
    IsInvariantSub ρ (W₁ ⊓ W₂) := fun i v hv ↦ ⟨h₁ i v hv.1, h₂ i v hv.2⟩

/-- The sum of two `ρ`-invariant submodules is `ρ`-invariant. -/
theorem isInvariantSub_sup {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {W₁ W₂ : Submodule K (Fin n → K)} (h₁ : IsInvariantSub ρ W₁) (h₂ : IsInvariantSub ρ W₂) :
    IsInvariantSub ρ (W₁ ⊔ W₂) := by
  intro i v hv
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup (h₁ i u hu) (h₂ i w hw)

/-- Submodule of intertwining endomorphisms commuting with `ρ i` for every `i : ι`. -/
def intertwiningSub (ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)) :
    Submodule K ((Fin n → K) →ₗ[K] (Fin n → K)) where
  carrier := { T | ∀ i : ι, T.comp (ρ i) = (ρ i).comp T }
  add_mem' {S T} hS hT i := by rw [LinearMap.add_comp, LinearMap.comp_add, hS i, hT i]
  zero_mem' _ := by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' c {T} hT i := by rw [LinearMap.smul_comp, LinearMap.comp_smul, hT i]

/-- Membership in `intertwiningSub ρ` is commutation with every operator `ρ i`. -/
@[scoped simp]
theorem mem_intertwiningSub_iff {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {T : (Fin n → K) →ₗ[K] (Fin n → K)} :
    T ∈ intertwiningSub ρ ↔ ∀ i : ι, T.comp (ρ i) = (ρ i).comp T := Iff.rfl

/-- The identity linear map belongs to `intertwiningSub ρ`. -/
theorem id_mem_intertwiningSub (ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)) :
    LinearMap.id ∈ intertwiningSub ρ := fun i ↦ by rw [LinearMap.id_comp, LinearMap.comp_id]

/-- Every scalar endomorphism `Algebra.linearMap K _ c` belongs to `intertwiningSub ρ`. -/
theorem algebraMap_mem_intertwiningSub (ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)) (c : K) :
    Algebra.linearMap K ((Fin n → K) →ₗ[K] (Fin n → K)) c ∈ intertwiningSub ρ := by
  intro i
  apply LinearMap.ext
  intro v
  simp [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]

/-- The intertwining endomorphism space is closed under linear map composition. -/
theorem comp_mem_intertwiningSub {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {S T : (Fin n → K) →ₗ[K] (Fin n → K)}
    (hS : S ∈ intertwiningSub ρ) (hT : T ∈ intertwiningSub ρ) :
    S.comp T ∈ intertwiningSub ρ := fun i ↦ by
  rw [LinearMap.comp_assoc, hT i, ← LinearMap.comp_assoc, hS i, LinearMap.comp_assoc]

/-- Shifting an intertwining endomorphism by an algebra scalar preserves intertwining. -/
theorem sub_algebraMap_mem_intertwiningSub {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {T : (Fin n → K) →ₗ[K] (Fin n → K)}
    (hT : T ∈ intertwiningSub ρ) (c : K) :
    T - Algebra.linearMap K ((Fin n → K) →ₗ[K] (Fin n → K)) c ∈ intertwiningSub ρ :=
  (intertwiningSub ρ).sub_mem hT (algebraMap_mem_intertwiningSub ρ c)

/-- The kernel of any intertwining endomorphism `T ∈ intertwiningSub ρ` is `ρ`-invariant. -/
theorem isInvariantSub_ker {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {T : (Fin n → K) →ₗ[K] (Fin n → K)} (hT : T ∈ intertwiningSub ρ) :
    IsInvariantSub ρ (LinearMap.ker T) := by
  intro i v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have hcomm := LinearMap.congr_fun (hT i) v
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, hv, map_zero]

/-- The range of any intertwining endomorphism `T ∈ intertwiningSub ρ` is `ρ`-invariant. -/
theorem isInvariantSub_range {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {T : (Fin n → K) →ₗ[K] (Fin n → K)} (hT : T ∈ intertwiningSub ρ) :
    IsInvariantSub ρ (LinearMap.range T) := by
  intro i v hv
  rcases LinearMap.mem_range.mp hv with ⟨u, rfl⟩
  rw [LinearMap.mem_range]
  refine ⟨ρ i u, ?_⟩
  have hcomm := LinearMap.congr_fun (hT i) u
  simpa only [LinearMap.comp_apply] using hcomm

/-- An operator family `ρ` on `Fin n → K` is irreducible when the ambient space is nonzero
(`Nonempty (Fin n)`) and the only `ρ`-invariant submodules are `⊥` and `⊤`. -/
def IsIrreducibleRep (ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)) : Prop :=
  Nonempty (Fin n) ∧ ∀ W : Submodule K (Fin n → K), IsInvariantSub ρ W → W = ⊥ ∨ W = ⊤

/-- Every irreducible representation on `Fin n → K` has strictly positive rank `1 ≤ n`. -/
theorem pos_rank_of_isIrreducible {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    (hirr : IsIrreducibleRep ρ) : 1 ≤ n := by
  rcases hirr.1 with ⟨i₀⟩
  have hi := i₀.isLt
  omega

/-- Kernel dichotomy for intertwining endomorphisms of an irreducible representation. -/
theorem ker_dichotomy_of_intertwining {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {T : (Fin n → K) →ₗ[K] (Fin n → K)}
    (hirr : IsIrreducibleRep ρ) (hT : T ∈ intertwiningSub ρ) :
    LinearMap.ker T = ⊥ ∨ LinearMap.ker T = ⊤ :=
  hirr.2 (LinearMap.ker T) (isInvariantSub_ker hT)

/-- **Schur Bijectivity Theorem**: every nonzero intertwining endomorphism of an irreducible
representation on `Fin n → K` is a linear bijection. -/
theorem schur_bijective_of_ne_zero {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {T : (Fin n → K) →ₗ[K] (Fin n → K)}
    (hirr : IsIrreducibleRep ρ) (hT : T ∈ intertwiningSub ρ) (hne : T ≠ 0) :
    Function.Bijective T := by
  rcases ker_dichotomy_of_intertwining hirr hT with hbot | htop
  · have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · exfalso
    exact hne (LinearMap.ker_eq_top.mp htop)

/-- **Eigenvalue-Irreducibility Schur Theorem**: if an intertwining endomorphism `T` of an
irreducible representation admits a nonzero eigenvector with eigenvalue `c : K`, then
`ker (T - Algebra.linearMap K _ c) = ⊤` and `T` equals the scalar endomorphism
`Algebra.linearMap K _ c`. -/
theorem schur_scalar_of_eigenvalue {ρ : ι → (Fin n → K) →ₗ[K] (Fin n → K)}
    {T : (Fin n → K) →ₗ[K] (Fin n → K)} {v : Fin n → K} {c : K}
    (hirr : IsIrreducibleRep ρ) (hT : T ∈ intertwiningSub ρ)
    (hv : v ≠ 0) (heig : T v = c • v) :
    LinearMap.ker (T - Algebra.linearMap K ((Fin n → K) →ₗ[K] (Fin n → K)) c) = ⊤ ∧
      T = Algebra.linearMap K ((Fin n → K) →ₗ[K] (Fin n → K)) c := by
  let S := T - Algebra.linearMap K ((Fin n → K) →ₗ[K] (Fin n → K)) c
  have hS : S ∈ intertwiningSub ρ := sub_algebraMap_mem_intertwiningSub hT c
  have hvS : v ∈ LinearMap.ker S := by
    rw [LinearMap.mem_ker]
    simp only [S, LinearMap.sub_apply, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    rw [heig, sub_self]
  have hne_bot : LinearMap.ker S ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hvS
    exact hv hvS
  rcases ker_dichotomy_of_intertwining hirr hS with hbot | htop
  · exact absurd hbot hne_bot
  · refine ⟨htop, ?_⟩
    have hzero : S = 0 := LinearMap.ker_eq_top.mp htop
    exact sub_eq_zero.mp hzero

end InvariantAndSchur

/-! ### 2. Trace-zero adjoint invariants and Schlessinger deformation tangent formula -/

section AdjointTraceZero

/-- The `K`-submodule `𝔰𝔩_n(K)` of `n × n` matrices of trace zero, defined as the kernel of
`Matrix.traceLinearMap`. -/
def traceZeroEndo (K : Type*) [CommRing K] (n : ℕ) :
    Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) K K)

/-- Membership in `traceZeroEndo K n` holds if and only if `Matrix.trace A = 0`. -/
@[scoped simp]
theorem mem_traceZeroEndo_iff {K : Type*} [CommRing K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} :
    A ∈ traceZeroEndo K n ↔ Matrix.trace A = 0 :=
  Iff.rfl

/-- Every matrix commutator `A * B - B * A` lies in `traceZeroEndo K n`. -/
theorem comm_mem_traceZeroEndo {K : Type*} [CommRing K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) :
    A * B - B * A ∈ traceZeroEndo K n := by
  rw [mem_traceZeroEndo_iff, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- `traceZeroEndo K n` is stable under adjoint conjugation `(u : Matrix _ _ K) * X * ↑u⁻¹`
by any invertible matrix `u : (Matrix (Fin n) (Fin n) K)ˣ`. -/
theorem conj_mem_traceZeroEndo {K : Type*} [CommRing K] {n : ℕ}
    (u : (Matrix (Fin n) (Fin n) K)ˣ) {X : Matrix (Fin n) (Fin n) K}
    (hX : X ∈ traceZeroEndo K n) :
    (u : Matrix (Fin n) (Fin n) K) * X * (↑u⁻¹ : Matrix (Fin n) (Fin n) K) ∈
      traceZeroEndo K n := by
  rw [mem_traceZeroEndo_iff] at hX ⊢
  rw [Matrix.trace_mul_comm ((u : Matrix (Fin n) (Fin n) K) * X)
    (↑u⁻¹ : Matrix (Fin n) (Fin n) K),
    ← mul_assoc, Units.inv_mul, one_mul, hX]

/-- The trace of the algebra scalar matrix `Algebra.linearMap K _ c` in rank `n` equals
`(n : K) * c`. -/
@[scoped simp]
theorem trace_algebraMap_mat (K : Type*) [CommRing K] (n : ℕ) (c : K) :
    Matrix.trace (Algebra.linearMap K (Matrix (Fin n) (Fin n) K) c) = (n : K) * c := by
  simp [Matrix.trace, Matrix.diag, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
    nsmul_eq_mul]

/-- Over characteristic zero with `1 ≤ n`, `Algebra.linearMap K _ c ∈ traceZeroEndo K n ↔ c = 0`. -/
theorem algebraMap_mem_traceZero_iff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (c : K) :
    Algebra.linearMap K (Matrix (Fin n) (Fin n) K) c ∈ traceZeroEndo K n ↔ c = 0 := by
  rw [mem_traceZeroEndo_iff, trace_algebraMap_mat, mul_eq_zero]
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨fun h ↦ h.resolve_left hn_ne, fun h ↦ Or.inr h⟩

/-- Over characteristic zero with `1 ≤ n`, scalar matrices meet `traceZeroEndo K n` trivially. -/
theorem scalar_disjoint_traceZero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) K}
    (hscalar : ∃ c : K, A = Algebra.linearMap K (Matrix (Fin n) (Fin n) K) c)
    (htr : A ∈ traceZeroEndo K n) : A = 0 := by
  rcases hscalar with ⟨c, rfl⟩
  rw [(algebraMap_mem_traceZero_iff hn c).mp htr, map_zero]

/-- Submodule $H^0(G, \mathrm{ad}^0 \rho)$ of trace-zero matrices commuting with all `M i`. -/
def adjointZeroInvariants {ι K : Type*} [CommRing K] {n : ℕ}
    (M : ι → Matrix (Fin n) (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { X | Matrix.trace X = 0 ∧ ∀ i : ι, X * M i = M i * X }
  add_mem' {X Y} hX hY := ⟨by rw [Matrix.trace_add, hX.1, hY.1, add_zero],
    fun i ↦ by rw [add_mul, mul_add, hX.2 i, hY.2 i]⟩
  zero_mem' := ⟨Matrix.trace_zero (Fin n) K, fun _ ↦ by simp⟩
  smul_mem' c {X} hX := ⟨by rw [Matrix.trace_smul, hX.1, smul_zero],
    fun i ↦ by rw [smul_mul_assoc, mul_smul_comm, hX.2 i]⟩

/-- Membership in `adjointZeroInvariants M` is zero trace plus commutation with all `M i`. -/
@[scoped simp]
theorem mem_adjointZeroInvariants_iff {ι K : Type*} [CommRing K] {n : ℕ}
    {M : ι → Matrix (Fin n) (Fin n) K} {X : Matrix (Fin n) (Fin n) K} :
    X ∈ adjointZeroInvariants M ↔ Matrix.trace X = 0 ∧ ∀ i : ι, X * M i = M i * X := Iff.rfl

/-- Every element of `adjointZeroInvariants M` lies in `traceZeroEndo K n`. -/
theorem adjointZeroInvariants_le_traceZero {ι K : Type*} [CommRing K] {n : ℕ}
    (M : ι → Matrix (Fin n) (Fin n) K) : adjointZeroInvariants M ≤ traceZeroEndo K n :=
  fun _ hX ↦ hX.1

/-- Whenever `(n : K) ≠ 0` and every matrix commuting with `M` is scalar,
`adjointZeroInvariants M = ⊥`. -/
theorem adjointZero_eq_bot_of_ne_zero {ι K : Type*} [Field K] {n : ℕ} (hn_ne : (n : K) ≠ 0)
    (M : ι → Matrix (Fin n) (Fin n) K)
    (hcomm : ∀ X : Matrix (Fin n) (Fin n) K, (∀ i : ι, X * M i = M i * X) →
      ∃ c : K, X = Algebra.linearMap K (Matrix (Fin n) (Fin n) K) c) :
    adjointZeroInvariants M = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rcases mem_adjointZeroInvariants_iff.mp hX with ⟨htr, hXM⟩
  rcases hcomm X hXM with ⟨c, rfl⟩
  rw [trace_algebraMap_mat, mul_eq_zero] at htr
  rw [Submodule.mem_bot, htr.resolve_left hn_ne, map_zero]

/-- Characteristic-zero vanishing theorem for $H^0(G, \mathrm{ad}^0 \rho)$. -/
theorem adjointZero_eq_bot_of_scalar {ι K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (M : ι → Matrix (Fin n) (Fin n) K)
    (hcomm : ∀ X : Matrix (Fin n) (Fin n) K, (∀ i : ι, X * M i = M i * X) →
      ∃ c : K, X = Algebra.linearMap K (Matrix (Fin n) (Fin n) K) c) :
    adjointZeroInvariants M = ⊥ :=
  adjointZero_eq_bot_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)) M hcomm

/-- **Schlessinger Deformation Tangent Lower Bound** under `dimH0Ad0 = 0`. -/
theorem schlessinger_tangent_lower {dimTangent dimH0Ad0 chiGlobal dimObs : ℕ}
    (heuler : dimTangent + dimH0Ad0 = chiGlobal + dimObs) (hh0 : dimH0Ad0 = 0) :
    chiGlobal ≤ dimTangent ∧ dimTangent = chiGlobal + dimObs := by omega

/-- **Unobstructed Schlessinger Deformation Tangent Formula** under `dimH0Ad0 = 0`, `dimObs = 0`. -/
theorem schlessinger_tangent_unobs {dimTangent dimH0Ad0 chiGlobal dimObs : ℕ}
    (heuler : dimTangent + dimH0Ad0 = chiGlobal + dimObs)
    (hh0 : dimH0Ad0 = 0) (hobs : dimObs = 0) : dimTangent = chiGlobal := by omega

end AdjointTraceZero

/-! ### 3. Local Steinberg nilpotent monodromy flag and weight-transverse irreducibility -/

section SteinbergMonodromy

/-- The rank-`n` upper-shift nilpotent Steinberg monodromy matrix over `K`, with entries `1` on
the superdiagonal `i + 1 = j` and `0` elsewhere. -/
def steinbergShift (K : Type*) [CommRing K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j ↦ if i.1 + 1 = j.1 then 1 else 0

/-- Matrix entry evaluation for `steinbergShift K n`. -/
@[scoped simp]
theorem steinbergShift_apply (K : Type*) [CommRing K] (n : ℕ) (i j : Fin n) :
    steinbergShift K n i j = if i.1 + 1 = j.1 then 1 else 0 :=
  rfl

/-- `steinbergShift K n` has trace zero and therefore belongs to `traceZeroEndo K n`. -/
theorem steinbergShift_mem_traceZero (K : Type*) [CommRing K] (n : ℕ) :
    steinbergShift K n ∈ traceZeroEndo K n := by
  rw [mem_traceZeroEndo_iff, Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  simp [Matrix.diag, steinbergShift_apply]

/-- Exact matrix entry formula for powers of `steinbergShift K n`: the `(i, j)`-entry of
`steinbergShift K n ^ r` is `1` when `i.1 + r = j.1` and `0` otherwise. -/
theorem steinbergShift_pow_apply (K : Type*) [CommRing K] (n r : ℕ) (i j : Fin n) :
    (steinbergShift K n ^ r) i j = if i.1 + r = j.1 then 1 else 0 := by
  induction r generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Fin.val_inj]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hij : i.1 + (r + 1) = j.1
    · simp only [hij, ↓reduceIte]
      let m₀ : Fin n := ⟨i.1 + r, lt_of_le_of_lt (by omega) j.isLt⟩
      rw [Finset.sum_eq_single m₀]
      · have h1 : i.1 + r = m₀.1 := rfl
        have h2 : m₀.1 + 1 = j.1 := by
          dsimp [m₀]
          omega
        simp [ih i m₀, h1, h2]
      · intro m _ hm_ne
        have hne : i.1 + r ≠ m.1 := fun hv ↦ hm_ne (Fin.ext hv.symm)
        simp [ih i m, hne]
      · intro hmem
        exact absurd (Finset.mem_univ m₀) hmem
    · simp only [hij, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro m _
      by_cases h1 : i.1 + r = m.1
      · have h2 : m.1 + 1 ≠ j.1 := by omega
        simp [ih i m, h1, h2]
      · simp [ih i m, h1]

/-- Every power `steinbergShift K n ^ r` with `n ≤ r` vanishes identically. -/
theorem steinbergShift_pow_eq_zero (K : Type*) [CommRing K] {n r : ℕ} (hr : n ≤ r) :
    steinbergShift K n ^ r = 0 := by
  ext i j
  have hj_lt := j.isLt
  have hne : i.1 + r ≠ j.1 := by omega
  simp [steinbergShift_pow_apply, hne]

/-- Nilpotency of the local Steinberg monodromy matrix at exponent `n`. -/
@[scoped simp]
theorem steinbergShift_pow_self (K : Type*) [CommRing K] (n : ℕ) :
    steinbergShift K n ^ n = 0 :=
  steinbergShift_pow_eq_zero K le_rfl

/-- Coordinate shift action of `steinbergShift K n ^ r` on any vector `v : Fin n → K`. -/
theorem steinbergShift_pow_mulVec {K : Type*} [CommRing K] {n : ℕ}
    (r : ℕ) (v : Fin n → K) (i : Fin n) :
    ((steinbergShift K n ^ r).mulVec v) i =
      if h : i.1 + r < n then v ⟨i.1 + r, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, steinbergShift_pow_apply]
  split_ifs with h
  · let j₀ : Fin n := ⟨i.1 + r, h⟩
    rw [Finset.sum_eq_single j₀]
    · have hj₀ : i.1 + r = j₀.1 := rfl
      simp [hj₀]
    · intro j _ hj_ne
      have hne : i.1 + r ≠ j.1 := fun hv ↦ hj_ne (Fin.ext hv.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · apply Finset.sum_eq_zero
    intro j _
    have hj_lt := j.isLt
    have hne : i.1 + r ≠ j.1 := by omega
    simp [hne]

private theorem fin_mk_eq {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a = b) :
    (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ := Fin.ext h

/-- Maximal-exponent shift transport: `steinbergShift K n ^ (n - 1)` carries `e_{n-1}` to `e_0`. -/
theorem steinbergShift_top_to_bot (K : Type*) [CommRing K] {n : ℕ} (hn : 1 ≤ n) :
    (steinbergShift K n ^ (n - 1)).mulVec (Pi.single ⟨n - 1, by omega⟩ (1 : K)) =
      Pi.single ⟨0, by omega⟩ (1 : K) := by
  ext i
  rw [steinbergShift_pow_mulVec]
  split_ifs with h
  · have hi0 : i = ⟨0, by omega⟩ := fin_mk_eq (by omega : i.1 = 0)
    have htop : (⟨i.1 + (n - 1), h⟩ : Fin n) = ⟨n - 1, by omega⟩ := fin_mk_eq (by omega)
    rw [htop, Pi.single_eq_same, hi0, Pi.single_eq_same]
  · symm
    apply Pi.single_eq_of_ne
    intro hi0
    have hv : i.1 = 0 := congrArg Fin.val hi0
    omega

/-- Maximal nilpotency index: over `[Nontrivial K]` with `1 ≤ n`,
`steinbergShift K n ^ (n - 1) ≠ 0`. -/
theorem steinbergShift_pow_pred_ne (K : Type*) [CommRing K] [Nontrivial K] {n : ℕ} (hn : 1 ≤ n) :
    steinbergShift K n ^ (n - 1) ≠ 0 := by
  intro hzero
  have hvec := congrArg (fun A : Matrix (Fin n) (Fin n) K ↦
    A.mulVec (Pi.single ⟨n - 1, by omega⟩ (1 : K)) ⟨0, by omega⟩) hzero
  simp only [steinbergShift_top_to_bot K hn, Pi.single_eq_same, Matrix.zero_mulVec,
    Pi.zero_apply] at hvec
  exact one_ne_zero hvec

/-- The `m`-th standard Steinberg coordinate flag `F_m = {v | ∀ j ≥ m, v j = 0}`. -/
def steinbergFlag (K : Type*) [Field K] (n m : ℕ) : Submodule K (Fin n → K) where
  carrier := { v | ∀ j : Fin n, m ≤ j.1 → v j = 0 }
  add_mem' {u v} hu hv j hj := by simp only [Pi.add_apply, hu j hj, hv j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv j hj := by simp only [Pi.smul_apply, hv j hj, smul_zero]

/-- Membership in `steinbergFlag K n m` is vanishing of coordinates at indices `m ≤ j.1`. -/
@[scoped simp]
theorem mem_steinbergFlag_iff {K : Type*} [Field K] {n m : ℕ} {v : Fin n → K} :
    v ∈ steinbergFlag K n m ↔ ∀ j : Fin n, m ≤ j.1 → v j = 0 := Iff.rfl

/-- The bottom flag subspace `steinbergFlag K n 0` equals `⊥`. -/
@[scoped simp]
theorem steinbergFlag_zero (K : Type*) [Field K] (n : ℕ) : steinbergFlag K n 0 = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  exact funext (fun j ↦ hv j (Nat.zero_le j.1))

/-- Whenever `n ≤ m`, the flag subspace `steinbergFlag K n m` equals `⊤`. -/
theorem steinbergFlag_ge_self (K : Type*) [Field K] {n m : ℕ} (hm : n ≤ m) :
    steinbergFlag K n m = ⊤ := by
  rw [eq_top_iff]
  intro _ _ j hj
  exact absurd (lt_of_le_of_lt hm (lt_of_le_of_lt hj j.isLt)) (lt_irrefl n)

/-- Monotonicity of the Steinberg coordinate filtration `m₁ ≤ m₂ → F_{m₁} ≤ F_{m₂}`. -/
theorem steinbergFlag_mono (K : Type*) [Field K] {n m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    steinbergFlag K n m₁ ≤ steinbergFlag K n m₂ := fun _ hv j hj ↦ hv j (le_trans hle hj)

/-- Strict monotonicity of the Steinberg coordinate filtration on `{0, …, n}`. -/
theorem steinbergFlag_strictMono (K : Type*) [Field K] {n m₁ m₂ : ℕ}
    (hlt : m₁ < m₂) (hm₂ : m₂ ≤ n) : steinbergFlag K n m₁ < steinbergFlag K n m₂ := by
  refine lt_of_le_not_ge (steinbergFlag_mono K (le_of_lt hlt)) (fun hge ↦ ?_)
  let e : Fin n → K := Pi.single ⟨m₁, by omega⟩ 1
  have he₂ : e ∈ steinbergFlag K n m₂ := by
    intro j hj
    apply Pi.single_eq_of_ne
    intro hjeq
    have hv : j.1 = m₁ := congrArg Fin.val hjeq
    omega
  have hzero := hge he₂ ⟨m₁, by omega⟩ le_rfl
  simp only [e, Pi.single_eq_same] at hzero
  exact one_ne_zero hzero

/-- Injectivity of `m ↦ steinbergFlag K n m` on `{0, …, n}`. -/
theorem steinbergFlag_inj {K : Type*} [Field K] {n m₁ m₂ : ℕ}
    (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) (heq : steinbergFlag K n m₁ = steinbergFlag K n m₂) :
    m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd (heq ▸ steinbergFlag_strictMono K hlt hm₂) (lt_irrefl _)
  · rfl
  · exact absurd (heq ▸ steinbergFlag_strictMono K hgt hm₁) (lt_irrefl _)

/-- Every `steinbergFlag K n m` is invariant under `![steinbergShift K n, 1]`. -/
theorem isInvariant_steinbergFlag (K : Type*) [Field K] (n m : ℕ) :
    IsInvariantSub (matFamilyRep ![steinbergShift K n, 1]) (steinbergFlag K n m) := by
  intro idx v hv j hj
  fin_cases idx
  · change ((steinbergShift K n).mulVec v) j = 0
    have hpow1 := steinbergShift_pow_mulVec (K := K) (n := n) 1 v j
    rw [pow_one] at hpow1
    rw [hpow1]
    split_ifs with hlt
    · exact hv ⟨j.1 + 1, hlt⟩ (Nat.le_succ_of_le hj)
    · rfl
  · change ((1 : Matrix (Fin n) (Fin n) K).mulVec v) j = 0
    rw [Matrix.one_mulVec]
    exact hv j hj

private theorem pow_mulVec_mem {K : Type*} [Field K] {n : ℕ} {W : Submodule K (Fin n → K)}
    (hinv : ∀ u ∈ W, (steinbergShift K n).mulVec u ∈ W) :
    ∀ r : ℕ, ∀ u ∈ W, (steinbergShift K n ^ r).mulVec u ∈ W
  | 0, u, hu => by simpa only [pow_zero, Matrix.one_mulVec] using hu
  | r + 1, u, hu => by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact hinv _ (pow_mulVec_mem hinv r u hu)

private theorem pi_top_decomp {K : Type*} [Field K] {n m : ℕ}
    (hm : m < n) (w : Fin n → K) (htop : ∀ j : Fin n, m < j.1 → w j = 0) :
    w - ∑ s ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), w s • Pi.single s (1 : K) =
      w ⟨m, hm⟩ • Pi.single ⟨m, hm⟩ (1 : K) := by
  ext i
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i.1 m with hlt | heq | hgt
  · rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, mul_one, sub_self,
        Pi.single_eq_of_ne (fun h ↦ ne_of_lt hlt (congrArg Fin.val h)), mul_zero]
    · exact fun s _ hs_ne ↦ by rw [Pi.single_eq_of_ne (Ne.symm hs_ne), mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) hnot
  · have hi_eq : i = ⟨m, hm⟩ := Fin.ext heq
    subst hi_eq
    rw [Finset.sum_eq_zero]
    · rw [sub_zero, Pi.single_eq_same, mul_one]
    · intro s hs
      rw [Pi.single_eq_of_ne (fun h ↦ ne_of_gt (Finset.mem_filter.mp hs).2 (congrArg Fin.val h)),
        mul_zero]
  · rw [htop i hgt, Finset.sum_eq_zero]
    · rw [sub_zero, Pi.single_eq_of_ne (fun h ↦ ne_of_gt hgt (congrArg Fin.val h)), mul_zero]
    · intro s hs
      rw [Pi.single_eq_of_ne (fun h ↦
        ne_of_gt (lt_trans (Finset.mem_filter.mp hs).2 hgt) (congrArg Fin.val h)), mul_zero]

/-- **Steinberg Cyclic Basis Generation Theorem**: if a `steinbergShift K n`-invariant submodule
`W` contains `v` with `v k ≠ 0` and `v j = 0` for `j > k`, then `Pi.single j 1 ∈ W` for `j ≤ k`. -/
theorem basis_mem_of_top_support {K : Type*} [Field K] {n : ℕ} {W : Submodule K (Fin n → K)}
    (hinv : ∀ u ∈ W, (steinbergShift K n).mulVec u ∈ W) {v : Fin n → K} (hv : v ∈ W)
    {k : Fin n} (hvk : v k ≠ 0) (htop : ∀ j : Fin n, k < j → v j = 0) :
    ∀ j : Fin n, j ≤ k → Pi.single j (1 : K) ∈ W := by
  have hmain : ∀ m : ℕ, (hm : m ≤ k.1) → Pi.single ⟨m, lt_of_le_of_lt hm k.isLt⟩ (1 : K) ∈ W := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hm_lt : m < n := lt_of_le_of_lt hm k.isLt
      let w := (steinbergShift K n ^ (k.1 - m)).mulVec v
      have hw_at_m : w ⟨m, hm_lt⟩ = v k := by
        dsimp [w]
        rw [steinbergShift_pow_mulVec]
        have hk_lt := k.isLt
        have hsum_lt : m + (k.1 - m) < n := by omega
        simp only [hsum_lt, ↓reduceDIte]
        exact congrArg v (fin_mk_eq (by omega))
      have hw_above : ∀ j : Fin n, m < j.1 → w j = 0 := by
        intro j hj
        dsimp [w]
        rw [steinbergShift_pow_mulVec]
        split_ifs with hlt
        · apply htop ⟨j.1 + (k.1 - m), hlt⟩
          rw [Fin.lt_def]
          dsimp
          omega
        · rfl
      have hsum_mem : (∑ s ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m),
          w s • Pi.single s (1 : K)) ∈ W :=
        W.sum_mem (fun s hs ↦ W.smul_mem (w s) (ih s.1 (Finset.mem_filter.mp hs).2
          (le_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hs).2 hm))))
      have hdiff_mem := W.sub_mem (pow_mulVec_mem hinv (k.1 - m) v hv) hsum_mem
      rw [pi_top_decomp hm_lt w hw_above, hw_at_m] at hdiff_mem
      simpa only [inv_smul_smul₀ hvk] using W.smul_mem (v k)⁻¹ hdiff_mem
  exact fun j hj ↦ hmain j.1 hj

/-- Every nonzero `steinbergShift K n`-invariant submodule contains the minimal Steinberg line
vector `e_0 = Pi.single ⟨0, _⟩ 1`. -/
theorem bot_basis_mem_of_ne_bot {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {W : Submodule K (Fin n → K)}
    (hinv : ∀ u ∈ W, (steinbergShift K n).mulVec u ∈ W) (hne : W ≠ ⊥) :
    Pi.single ⟨0, by omega⟩ (1 : K) ∈ W := by
  classical
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hv_mem, hv_ne⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ v j ≠ 0)
  have hS : S.Nonempty := by
    rcases Function.ne_iff.mp hv_ne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let k : Fin n := S.max' hS
  have hvk : v k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have htop : ∀ j : Fin n, k < j → v j = 0 := by
    intro j hj
    by_contra hj_ne
    exact not_lt_of_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩)) hj
  exact basis_mem_of_top_support hinv hv_mem hvk htop ⟨0, by omega⟩
    (Fin.le_def.mpr (Nat.zero_le k.1))

/-- Any `steinbergShift K n`-invariant submodule containing a vector with nonzero top coordinate
`v ⟨n - 1, _⟩ ≠ 0` equals the entire space `⊤`. -/
theorem eq_top_of_top_coord_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {W : Submodule K (Fin n → K)}
    (hinv : ∀ u ∈ W, (steinbergShift K n).mulVec u ∈ W)
    {v : Fin n → K} (hv : v ∈ W) (htop_ne : v ⟨n - 1, by omega⟩ ≠ 0) :
    W = ⊤ := by
  have hvac : ∀ j : Fin n, (⟨n - 1, by omega⟩ : Fin n) < j → v j = 0 := by
    intro j hj
    rw [Fin.lt_def] at hj
    dsimp at hj
    have hj_lt := j.isLt
    omega
  have hall_basis : ∀ j : Fin n, Pi.single j (1 : K) ∈ W := by
    intro j
    apply basis_mem_of_top_support hinv hv htop_ne hvac j
    rw [Fin.le_def]
    dsimp
    have hj_lt := j.isLt
    omega
  rw [eq_top_iff]
  intro u _
  have hu_sum : u = ∑ j : Fin n, u j • Pi.single j (1 : K) := by
    ext i
    simp [Pi.single_apply]
  rw [hu_sum]
  exact W.sum_mem (fun j _ ↦ W.smul_mem (u j) (hall_basis j))

/-- **Steinberg Monodromy Flag Rigidity Theorem**: a submodule `W ≤ (Fin n → K)` is invariant
under `steinbergShift K n` if and only if `W = steinbergFlag K n m` for some `m ≤ n`. -/
theorem steinberg_invariant_eq_flag {K : Type*} [Field K] {n : ℕ}
    (W : Submodule K (Fin n → K)) :
    (∀ u ∈ W, (steinbergShift K n).mulVec u ∈ W) ↔
      ∃ m : ℕ, m ≤ n ∧ W = steinbergFlag K n m := by
  classical
  constructor
  · intro hinv
    by_cases hbot : W = ⊥
    · exact ⟨0, Nat.zero_le n, by rw [hbot, steinbergFlag_zero]⟩
    · let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ∃ v ∈ W, v j ≠ 0)
      have hS : S.Nonempty := by
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨v, hvW, hv_ne⟩
        rcases Function.ne_iff.mp hv_ne with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨v, hvW, hj⟩⟩⟩
      let k : Fin n := S.max' hS
      rcases (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 with ⟨v, hvW, hvk⟩
      have hvanish_all : ∀ u ∈ W, ∀ j : Fin n, k < j → u j = 0 := by
        intro u huW j hj
        by_contra huj
        have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨u, huW, huj⟩⟩
        exact not_lt_of_ge (Finset.le_max' S j hj_mem) hj
      have hbasis := basis_mem_of_top_support hinv hvW hvk (hvanish_all v hvW)
      refine ⟨k.1 + 1, Nat.succ_le_of_lt k.isLt, le_antisymm ?_ ?_⟩
      · intro u huW j hj
        exact hvanish_all u huW j (Fin.lt_def.mpr (by omega))
      · intro u huF
        have hu_eq : u = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1),
            u j • Pi.single j (1 : K) := by
          ext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hi : i.1 ≤ k.1
          · rw [Finset.sum_eq_single i]
            · rw [Pi.single_eq_same, mul_one]
            · intro j _ hj_ne
              rw [Pi.single_eq_of_ne (Ne.symm hj_ne), mul_zero]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hnot
          · rw [huF i (by omega), Finset.sum_eq_zero]
            intro j hj
            have hj_le : j.1 ≤ k.1 := (Finset.mem_filter.mp hj).2
            have hne : i ≠ j := fun h ↦ hi (congrArg Fin.val h ▸ hj_le)
            rw [Pi.single_eq_of_ne hne, mul_zero]
        rw [hu_eq]
        exact W.sum_mem (fun j hj ↦
          W.smul_mem (u j) (hbasis j (Fin.le_def.mpr (Finset.mem_filter.mp hj).2)))
  · rintro ⟨m, _, rfl⟩ u hu
    exact isInvariant_steinbergFlag K n m 0 u hu

private theorem comm_steinbergShift_pow {K : Type*} [CommRing K] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) K}
    (hcomm : T * steinbergShift K n = steinbergShift K n * T) (r : ℕ) :
    T * steinbergShift K n ^ r = steinbergShift K n ^ r * T := by
  induction r with
  | zero =>
    rw [pow_zero, mul_one, one_mul]
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]

/-- **Upper-Triangular Toeplitz Commutant Theorem**: any matrix `T` over a commutative ring `K`
commuting with `steinbergShift K n` (`1 ≤ n`) is upper-triangular and constant along all
superdiagonals, determined entirely by its top row `T ⟨0, _⟩`. -/
theorem steinberg_commutant_toeplitz {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n)
    {T : Matrix (Fin n) (Fin n) K}
    (hcomm : T * steinbergShift K n = steinbergShift K n * T) (i j : Fin n) :
    T i j = if h : i.1 ≤ j.1 then T ⟨0, by omega⟩ ⟨j.1 - i.1, by omega⟩ else 0 := by
  have hpow := congrFun (congrFun (comm_steinbergShift_pow hcomm i.1) ⟨0, by omega⟩) j
  have hrhs : (steinbergShift K n ^ i.1 * T) ⟨0, by omega⟩ j = T i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [steinbergShift_pow_apply]
    · intro m _ hm_ne
      simp [steinbergShift_pow_apply, Fin.val_inj, hm_ne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have hlhs : (T * steinbergShift K n ^ i.1) ⟨0, by omega⟩ j =
      if h : i.1 ≤ j.1 then T ⟨0, by omega⟩ ⟨j.1 - i.1, by omega⟩ else 0 := by
    rw [Matrix.mul_apply]
    split_ifs with h
    · let m₀ : Fin n := ⟨j.1 - i.1, lt_of_le_of_lt (Nat.sub_le j.1 i.1) j.isLt⟩
      rw [Finset.sum_eq_single m₀]
      · have heq : m₀.1 + i.1 = j.1 := Nat.sub_add_cancel h
        simp [steinbergShift_pow_apply, heq, m₀]
      · intro m _ hm_ne
        have hne : m.1 + i.1 ≠ j.1 := by
          intro hv
          apply hm_ne
          apply Fin.ext
          dsimp [m₀]
          omega
        simp [steinbergShift_pow_apply, hne]
      · intro hmem
        exact absurd (Finset.mem_univ m₀) hmem
    · apply Finset.sum_eq_zero
      intro m _
      have hne : m.1 + i.1 ≠ j.1 := by omega
      simp [steinbergShift_pow_apply, hne]
  rw [hlhs, hrhs] at hpow
  exact hpow.symm

/-- **Local Steinberg + Transverse Operator Irreducibility Theorem**: over any field `K` with
`1 ≤ n`, if `Φ : Matrix (Fin n) (Fin n) K` has a nonzero bottom-left entry
`Φ ⟨n - 1, _⟩ ⟨0, _⟩ ≠ 0` (mapping the minimal Steinberg line vector `e_0` to a vector with
nonzero top coordinate), then the two-operator representation `![steinbergShift K n, Φ]` is
irreducible. -/
theorem isIrreducible_steinberg_trans {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {Φ : Matrix (Fin n) (Fin n) K}
    (htrans : Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0) :
    IsIrreducibleRep (matFamilyRep ![steinbergShift K n, Φ]) := by
  refine ⟨⟨⟨0, by omega⟩⟩, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hinvN : ∀ u ∈ W, (steinbergShift K n).mulVec u ∈ W := fun u hu ↦ hW 0 u hu
    have he₀ : Pi.single ⟨0, by omega⟩ (1 : K) ∈ W := bot_basis_mem_of_ne_bot hn hinvN hbot
    have hw_mem : Φ.mulVec (Pi.single ⟨0, by omega⟩ (1 : K)) ∈ W :=
      hW 1 (Pi.single ⟨0, by omega⟩ (1 : K)) he₀
    have hw_top : (Φ.mulVec (Pi.single ⟨0, by omega⟩ (1 : K))) ⟨n - 1, by omega⟩ =
        Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [Pi.single_eq_same, mul_one]
      · intro j _ hj_ne
        rw [Pi.single_eq_of_ne hj_ne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    apply eq_top_of_top_coord_ne_zero hn hinvN hw_mem
    rw [hw_top]
    exact htrans

/-- **Absolute Irreducibility under Arbitrary Field Extensions**: if `Φ` satisfies the Steinberg
weight-transversality condition `Φ ⟨n - 1, _⟩ ⟨0, _⟩ ≠ 0` over `K`, then for every field
extension `f : K →+* L`, the base-changed representation `![(steinbergShift K n).map f, Φ.map f]`
is irreducible over `L`. -/
theorem isAbsIrreducible_steinberg {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix (Fin n) (Fin n) K}
    (htrans : Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0) :
    IsIrreducibleRep (matFamilyRep ![(steinbergShift K n).map f, Φ.map f]) := by
  have hmap_shift : (steinbergShift K n).map f = steinbergShift L n := by
    ext i j
    simp only [Matrix.map_apply, steinbergShift_apply]
    split_ifs with hstep
    · exact map_one f
    · exact map_zero f
  rw [hmap_shift]
  apply isIrreducible_steinberg_trans hn
  simp only [Matrix.map_apply]
  exact map_ne_zero_of_mem_nonZeroDivisors f f.injective (mem_nonZeroDivisors_of_ne_zero htrans)

/-- **Constructive Schur Scalarity over Arbitrary Fields**: for `1 ≤ n` and any field `K`
(without assuming algebraic closure), if `Φ ⟨n - 1, _⟩ ⟨0, _⟩ ≠ 0` and `T` commutes with both
`steinbergShift K n` and `Φ`, then `T = Algebra.linearMap K _ (T ⟨0, _⟩ ⟨0, _⟩)`. -/
theorem schur_scalar_steinberg_trans {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {Φ T : Matrix (Fin n) (Fin n) K}
    (htrans : Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0)
    (hTN : T * steinbergShift K n = steinbergShift K n * T)
    (hTΦ : T * Φ = Φ * T) :
    T = Algebra.linearMap K (Matrix (Fin n) (Fin n) K) (T ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have htop_row_zero : ∀ d : ℕ, (hd : d < n) → 1 ≤ d → T i₀ ⟨d, hd⟩ = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd hd_pos
      let row : Fin n := ⟨n - 1 - d, by omega⟩
      let top : Fin n := ⟨n - 1, by omega⟩
      have hrow_ne_top : row ≠ top := fun heq ↦ by
        have hv := congrArg Fin.val heq
        dsimp [row, top] at hv
        omega
      have hcol0 : (Φ * T) row i₀ = T i₀ i₀ * Φ row i₀ := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
        · rw [mul_comm]
        · intro m _ hm_ne
          have hm_pos : ¬ (m.1 ≤ i₀.1) := by
            intro hle
            apply hm_ne
            apply Fin.ext
            dsimp [i₀] at hle ⊢
            omega
          rw [steinberg_commutant_toeplitz hn hTN m i₀]
          simp [hm_pos]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      have hlhs : (T * Φ) row i₀ =
          T i₀ i₀ * Φ row i₀ + T i₀ ⟨d, hd⟩ * Φ top i₀ := by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ row)]
        have htop_mem : top ∈ Finset.univ.erase row :=
          Finset.mem_erase.mpr ⟨hrow_ne_top.symm, Finset.mem_univ top⟩
        rw [← Finset.add_sum_erase _ _ htop_mem]
        have hterm1 : T row row = T i₀ i₀ := by
          rw [steinberg_commutant_toeplitz hn hTN row row]
          simp only [le_rfl, ↓reduceDIte]
          exact congrArg (T i₀) (fin_mk_eq (Nat.sub_self _))
        have hterm2 : T row top = T i₀ ⟨d, hd⟩ := by
          have hle : row.1 ≤ top.1 := Nat.sub_le (n - 1) d
          rw [steinberg_commutant_toeplitz hn hTN row top]
          simp only [hle, ↓reduceDIte]
          exact congrArg (T i₀) (fin_mk_eq (by dsimp [row, top]
                                               omega))
        have hrest : ∑ m ∈ (Finset.univ.erase row).erase top, T row m * Φ m i₀ = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          have hm_ne_top : m ≠ top := (Finset.mem_erase.mp hm).1
          have hm_ne_row : m ≠ row := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          rw [steinberg_commutant_toeplitz hn hTN row m]
          split_ifs with hle
          · have hm_lt := m.isLt
            have hm_val_ne : m.1 ≠ n - 1 := fun hv ↦ hm_ne_top (Fin.ext hv)
            have hdiff_lt : m.1 - row.1 < d := by
              dsimp [row]
              omega
            have hdiff_pos : 1 ≤ m.1 - row.1 := by
              have hne_r : m.1 ≠ row.1 := fun hv ↦ hm_ne_row (Fin.ext hv)
              omega
            rw [ih (m.1 - row.1) hdiff_lt (lt_trans hdiff_lt hd) hdiff_pos, zero_mul]
          · rw [zero_mul]
        rw [hterm1, hterm2, hrest, add_zero]
      have heq_entry := congrFun (congrFun hTΦ row) i₀
      rw [hlhs, hcol0] at heq_entry
      exact (mul_eq_zero.mp (add_eq_left.mp heq_entry)).resolve_right htrans
  ext i j
  rw [steinberg_commutant_toeplitz hn hTN i j]
  simp only [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [le_rfl, ↓reduceDIte, ↓reduceIte, mul_one]
    exact congrArg (T i₀) (fin_mk_eq (Nat.sub_self _))
  · simp only [hij, ↓reduceIte, mul_zero]
    split_ifs with hle
    · have hval_ne : i.1 ≠ j.1 := fun hv ↦ hij (Fin.ext hv)
      exact htop_row_zero (j.1 - i.1) (lt_of_le_of_lt (Nat.sub_le j.1 i.1) j.isLt) (by omega)
    · rfl

/-- **Global Trace-Zero Adjoint Vanishing for Steinberg--Transverse Pairs**: over any
characteristic-zero field `K` with `1 ≤ n`, if `Φ ⟨n - 1, _⟩ ⟨0, _⟩ ≠ 0`, then
`adjointZeroInvariants ![steinbergShift K n, Φ] = ⊥`. -/
theorem adjointZero_steinberg_trans {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {Φ : Matrix (Fin n) (Fin n) K}
    (htrans : Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0) :
    adjointZeroInvariants ![steinbergShift K n, Φ] = ⊥ := by
  apply adjointZero_eq_bot_of_scalar hn
  intro X hX
  exact ⟨X ⟨0, by omega⟩ ⟨0, by omega⟩,
    schur_scalar_steinberg_trans hn htrans (hX 0) (hX 1)⟩

end SteinbergMonodromy

/-! ### 4. Regular conjugate-self-dual Hodge--Tate weights and cofinite-prime irreducibility -/

section RegularWeightsAndPrimes

/-- A Hodge--Tate weight vector `h : Fin n → ℤ` is regular when `StrictMono h`. -/
def IsRegularWeights {n : ℕ} (h : Fin n → ℤ) : Prop :=
  StrictMono h

/-- The canonical unit-step regular Hodge--Tate staircase `(0, 1, …, n - 1)`. -/
def stdRegularWeights (n : ℕ) : Fin n → ℤ :=
  fun i ↦ (i.1 : ℤ)

/-- Coordinate evaluation of `stdRegularWeights n`. -/
@[scoped simp]
theorem stdRegularWeights_apply (n : ℕ) (i : Fin n) :
    stdRegularWeights n i = (i.1 : ℤ) := rfl

/-- `stdRegularWeights n` is strictly increasing and therefore regular. -/
theorem isRegularWeights_std (n : ℕ) : IsRegularWeights (stdRegularWeights n) := by
  intro i j hij
  rw [Fin.lt_def] at hij
  simp only [stdRegularWeights_apply]
  omega

/-- Conjugate-self-dual purity of weight `w : ℤ` for a Hodge--Tate weight vector `h : Fin n → ℤ`,
requiring `h_i + h_{n - 1 - i} = w` across opposite Weyl indices. -/
def IsConjugateSelfDualWeights {n : ℕ} (h : Fin n → ℤ) (w : ℤ) : Prop :=
  ∀ i : Fin n,
    h i + h ⟨n - 1 - i.1,
      lt_of_le_of_lt (Nat.sub_le (n - 1) i.1)
        (Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos)⟩ = w

/-- Equivalent characterization of `IsConjugateSelfDualWeights` via `Fin.rev`. -/
theorem conjSelfDual_rev_iff {n : ℕ} {h : Fin n → ℤ} {w : ℤ} :
    IsConjugateSelfDualWeights h w ↔ ∀ i : Fin n, h i + h (Fin.rev i) = w := by
  refine ⟨fun hcsd i ↦ ?_, fun hrev i ↦ ?_⟩
  · convert hcsd i using 3
    apply Fin.ext
    rw [Fin.val_rev]
    dsimp
    omega
  · convert hrev i using 3
    apply Fin.ext
    rw [Fin.val_rev]
    dsimp
    omega

/-- For `1 ≤ n`, `stdRegularWeights n` is conjugate-self-dual of weight `((n - 1 : ℕ) : ℤ)`. -/
theorem conjSelfDual_stdWeights {n : ℕ} (hn : 1 ≤ n) :
    IsConjugateSelfDualWeights (stdRegularWeights n) ((n - 1 : ℕ) : ℤ) := by
  intro i
  simp only [stdRegularWeights_apply]
  have hi_lt := i.isLt
  omega

/-- In odd rank `n = 2 * m + 1`, conjugate-self-dual purity forces `2 * h_m = w`. -/
theorem central_weight_of_odd {m : ℕ} {h : Fin (2 * m + 1) → ℤ} {w : ℤ}
    (hcsd : IsConjugateSelfDualWeights h w) :
    2 * h ⟨m, by omega⟩ = w := by
  have hmid := hcsd ⟨m, by omega⟩
  have hidx : (⟨2 * m + 1 - 1 - m,
      lt_of_le_of_lt (Nat.sub_le _ m)
        (Nat.sub_lt (Nat.zero_lt_of_lt (by omega : m < 2 * m + 1)) Nat.one_pos)⟩ :
      Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [hidx] at hmid
  linarith

/-- Consecutive regular Hodge--Tate weights have gap at least `1`. -/
theorem regular_weight_gap_pos {n : ℕ} {h : Fin n → ℤ} (hreg : IsRegularWeights h)
    (i : Fin n) (hi : i.1 + 1 < n) :
    1 ≤ h ⟨i.1 + 1, hi⟩ - h i := by
  have hlt : h i < h ⟨i.1 + 1, hi⟩ := hreg (Fin.lt_def.mpr (Nat.lt_succ_self i.1))
  omega

/-- Total Hodge--Tate weight span lower bound `n - 1 ≤ h_{n-1} - h_0` for regular weights. -/
theorem regular_weight_span_ge {n : ℕ} {h : Fin n → ℤ} (hreg : IsRegularWeights h)
    (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ℤ) ≤ h ⟨n - 1, by omega⟩ - h ⟨0, by omega⟩ := by
  have hstep : ∀ k : ℕ, (hk : k < n) → (k : ℤ) ≤ h ⟨k, hk⟩ - h ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk_prev : k < n := Nat.lt_of_succ_lt hk
      have hprev := ih hk_prev
      have hgap := regular_weight_gap_pos hreg ⟨k, hk_prev⟩ hk
      push_cast
      linarith
  exact hstep (n - 1) (by omega)

/-- Any subset `S : Finset (Fin n)` containing `0` and closed under unit upward weight steps along
a consecutive Steinberg staircase equals `Finset.univ`. -/
theorem eq_univ_of_step_closed {n : ℕ} (hn : 1 ≤ n) {h : Fin n → ℤ}
    (hstep : ∀ (i : Fin n) (hi : i.1 + 1 < n), h ⟨i.1 + 1, hi⟩ = h i + 1)
    {S : Finset (Fin n)} (h0 : ⟨0, by omega⟩ ∈ S)
    (hclosed : ∀ i ∈ S, ∀ j : Fin n, h j = h i + 1 → j ∈ S) :
    S = Finset.univ ∧ S.card = n := by
  have hall : ∀ k : ℕ, (hk : k < n) → (⟨k, hk⟩ : Fin n) ∈ S := by
    intro k
    induction k with
    | zero => exact fun _ ↦ h0
    | succ k ih =>
      intro hk
      have hk_prev : k < n := Nat.lt_of_succ_lt hk
      exact hclosed ⟨k, hk_prev⟩ (ih hk_prev) ⟨k + 1, hk⟩ (hstep ⟨k, hk_prev⟩ hk)
  have huniv : S = Finset.univ := Finset.ext (fun j ↦ ⟨fun _ ↦ Finset.mem_univ j,
    fun _ ↦ hall j.1 j.isLt⟩)
  refine ⟨huniv, ?_⟩
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- No proper subset `S ⊂ Fin n` (`S.card < n`) containing the minimal weight index can be closed
under consecutive Steinberg upward weight shifts. -/
theorem no_proper_step_closed_subset {n : ℕ} (hn : 1 ≤ n) {h : Fin n → ℤ}
    (hstep : ∀ (i : Fin n) (hi : i.1 + 1 < n), h ⟨i.1 + 1, hi⟩ = h i + 1)
    {S : Finset (Fin n)} (hlt : S.card < n) (h0 : ⟨0, by omega⟩ ∈ S) :
    ¬ (∀ i ∈ S, ∀ j : Fin n, h j = h i + 1 → j ∈ S) := by
  intro hclosed
  have hcard := (eq_univ_of_step_closed hn hstep h0 hclosed).2
  omega

/-- The finite exceptional prime set `badPrimes Δ` of prime divisors of `Δ.natAbs`. -/
def badPrimes (Δ : ℤ) : Finset ℕ :=
  Δ.natAbs.primeFactors

/-- Unconditional characterization of membership in `badPrimes Δ`. -/
@[scoped simp]
theorem mem_badPrimes_raw {Δ : ℤ} {ℓ : ℕ} :
    ℓ ∈ badPrimes Δ ↔ Nat.Prime ℓ ∧ ℓ ∣ Δ.natAbs ∧ Δ ≠ 0 := by
  rw [badPrimes, Nat.mem_primeFactors, ne_eq, Int.natAbs_eq_zero]

/-- For `Δ ≠ 0`, `ℓ ∈ badPrimes Δ` holds iff `Nat.Prime ℓ` and `(ℓ : ℤ) ∣ Δ`. -/
theorem mem_badPrimes_iff {Δ : ℤ} (hΔ : Δ ≠ 0) {ℓ : ℕ} :
    ℓ ∈ badPrimes Δ ↔ Nat.Prime ℓ ∧ (ℓ : ℤ) ∣ Δ := by
  rw [mem_badPrimes_raw, Int.ofNat_dvd_left]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hΔ⟩⟩

/-- Every rational prime `ℓ ∉ badPrimes Δ` (`Δ ≠ 0`) fails to divide `Δ` in `ℤ`. -/
theorem not_dvd_of_notMem_badPrimes {Δ : ℤ} (hΔ : Δ ≠ 0) {ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hnot : ℓ ∉ badPrimes Δ) :
    ¬ ((ℓ : ℤ) ∣ Δ) :=
  fun hdvd ↦ hnot ((mem_badPrimes_iff hΔ).mpr ⟨hℓ, hdvd⟩)

/-- For every nonzero discriminant `Δ ≠ 0` and bound `B : ℕ`, there exists a prime `ℓ ≥ B`
outside `badPrimes Δ` with `¬ ((ℓ : ℤ) ∣ Δ)`. -/
theorem infinite_good_primes {Δ : ℤ} (hΔ : Δ ≠ 0) (B : ℕ) :
    ∃ ℓ : ℕ, B ≤ ℓ ∧ Nat.Prime ℓ ∧ ℓ ∉ badPrimes Δ ∧ ¬ ((ℓ : ℤ) ∣ Δ) := by
  let M := max B ((badPrimes Δ).sup id + 1)
  rcases Nat.exists_infinite_primes M with ⟨ℓ, hM, hprime⟩
  have hnot : ℓ ∉ badPrimes Δ := by
    intro hmem
    have hle_sup : ℓ ≤ (badPrimes Δ).sup id := Finset.le_sup (f := id) hmem
    have hgt_sup : (badPrimes Δ).sup id + 1 ≤ ℓ := le_trans (le_max_right _ _) hM
    omega
  exact ⟨ℓ, le_trans (le_max_left _ _) hM, hprime, hnot,
    not_dvd_of_notMem_badPrimes hΔ hprime hnot⟩

/-- Uniform counting bound on exceptional primes below any cutoff `N : ℕ`. -/
theorem card_badPrimes_range_le (Δ : ℤ) (N : ℕ) :
    ((Finset.range N).filter (· ∈ badPrimes Δ)).card ≤ (badPrimes Δ).card :=
  Finset.card_le_card (fun _ hm ↦ (Finset.mem_filter.mp hm).2)

/-- Asymptotic natural density zero of `badPrimes Δ`: for any `0 < ε`, the exceptional fraction
below `N` is strictly smaller than `ε` for all sufficiently large `N`. -/
theorem badPrimes_density_zero (Δ : ℤ) {ε : ℚ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (((Finset.range N).filter (· ∈ badPrimes Δ)).card : ℚ) / (N : ℚ) < ε := by
  let C := (badPrimes Δ).card
  refine ⟨Nat.ceil ((C : ℚ) / ε) + 1, by omega, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hle : (((Finset.range N).filter (· ∈ badPrimes Δ)).card : ℚ) ≤ (C : ℚ) :=
    Nat.cast_le.mpr (card_badPrimes_range_le Δ N)
  have hceil : (C : ℚ) / ε < (N : ℚ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil ((C : ℚ) / ε) < N by omega))
  have hC_lt : (C : ℚ) < ε * (N : ℚ) := by
    have hmul := (div_lt_iff₀ hε).mp hceil
    linarith
  exact (div_lt_iff₀ hN_pos).mpr (lt_of_le_of_lt hle hC_lt)

/-- **Cofinite-Prime Residual Mod-`ℓ` Irreducibility Theorem**: for `1 ≤ n` and any integral
matrix `Φ` with `Δ = Φ ⟨n - 1, _⟩ ⟨0, _⟩ ≠ 0`, at every prime `ℓ ∉ badPrimes Δ` the mod-`ℓ`
reduction `![steinbergShift (ZMod ℓ) n, Φ.map (Int.castRingHom (ZMod ℓ))]` is irreducible. -/
theorem generic_mod_prime_irreducible {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hn : 1 ≤ n)
    {Φ : Matrix (Fin n) (Fin n) ℤ}
    (hΔ : Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0)
    (hgood : ℓ ∉ badPrimes (Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩)) :
    IsIrreducibleRep
      (matFamilyRep ![steinbergShift (ZMod ℓ) n, Φ.map (Int.castRingHom (ZMod ℓ))]) := by
  apply isIrreducible_steinberg_trans hn
  simp only [Matrix.map_apply, Int.coe_castRingHom]
  intro hzero
  exact not_dvd_of_notMem_badPrimes hΔ (Fact.out : Nat.Prime ℓ) hgood
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hzero)

/-- **Cofinite-Prime Residual Adjoint $H^0$ Vanishing Theorem**: for `1 ≤ n` and any integral
matrix `Φ` with `Δ = Φ ⟨n - 1, _⟩ ⟨0, _⟩ ≠ 0`, at every prime `ℓ ∉ badPrimes (Δ * n)` the
mod-`ℓ` trace-zero adjoint invariant space vanishes (`= ⊥`). -/
theorem generic_mod_prime_adjointZero {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hn : 1 ≤ n)
    {Φ : Matrix (Fin n) (Fin n) ℤ}
    (hΔ : Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0)
    (hgood : ℓ ∉ badPrimes (Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ * (n : ℤ))) :
    adjointZeroInvariants
      ![steinbergShift (ZMod ℓ) n, Φ.map (Int.castRingHom (ZMod ℓ))] = ⊥ := by
  have hprod_ne : Φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ * (n : ℤ) ≠ 0 :=
    mul_ne_zero hΔ (Nat.cast_ne_zero.mpr (by omega))
  have hnot_dvd := not_dvd_of_notMem_badPrimes hprod_ne (Fact.out : Nat.Prime ℓ) hgood
  have hn_mod_ne : (n : ZMod ℓ) ≠ 0 := by
    intro hn0
    have hcast : (((n : ℤ) : ZMod ℓ)) = 0 := by simpa using hn0
    exact hnot_dvd (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hcast) _)
  have htrans_mod : (Φ.map (Int.castRingHom (ZMod ℓ))) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    intro h0
    exact hnot_dvd (dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp h0) _)
  apply adjointZero_eq_bot_of_ne_zero hn_mod_ne
  intro X hX
  exact ⟨X ⟨0, by omega⟩ ⟨0, by omega⟩,
    schur_scalar_steinberg_trans hn htrans_mod (hX 0) (hX 1)⟩

end RegularWeightsAndPrimes

/-! ### 5. Concrete rational ground pairs and hypothesis-sharpness counterexamples -/

section GroundPairsAndSharpness

/-- Pure-data matrix pair packaging a local monodromy operator and a Frobenius / Weyl operator
in rank `n` over `K`. -/
structure SteinbergRepPair (K : Type*) (n : ℕ) where
  /-- Local unipotent / nilpotent monodromy matrix. -/
  monodromy : Matrix (Fin n) (Fin n) K
  /-- Transverse Frobenius or Weyl matrix. -/
  frobenius : Matrix (Fin n) (Fin n) K

/-- Two-element matrix family `![P.monodromy, P.frobenius]` associated to `P : SteinbergRepPair`. -/
def pairMatFamily {K : Type*} {n : ℕ} (P : SteinbergRepPair K n) :
    Fin 2 → Matrix (Fin n) (Fin n) K :=
  ![P.monodromy, P.frobenius]

/-- Index `0` of `pairMatFamily P` evaluates to `P.monodromy`. -/
@[scoped simp]
theorem pairMatFamily_zero {K : Type*} {n : ℕ} (P : SteinbergRepPair K n) :
    pairMatFamily P 0 = P.monodromy := rfl

/-- Index `1` of `pairMatFamily P` evaluates to `P.frobenius`. -/
@[scoped simp]
theorem pairMatFamily_one {K : Type*} {n : ℕ} (P : SteinbergRepPair K n) :
    pairMatFamily P 1 = P.frobenius := rfl

/-- Linear operator representation on `Fin n → K` induced by `P : SteinbergRepPair K n`. -/
def pairLinearRep {K : Type*} [Field K] {n : ℕ} (P : SteinbergRepPair K n) :
    Fin 2 → (Fin n → K) →ₗ[K] (Fin n → K) :=
  matFamilyRep (pairMatFamily P)

private theorem not_irred_of_flag_one {ι K : Type*} [Field K]
    {ρ : ι → (Fin 2 → K) →ₗ[K] (Fin 2 → K)}
    (hinv : IsInvariantSub ρ (steinbergFlag K 2 1)) :
    ¬ IsIrreducibleRep ρ := by
  intro hirr
  rcases hirr.2 (steinbergFlag K 2 1) hinv with hbot | htop
  · have hlt : (⊥ : Submodule K (Fin 2 → K)) < steinbergFlag K 2 1 := by
      rw [← steinbergFlag_zero K 2]
      exact steinbergFlag_strictMono K (by omega) (by omega)
    exact ne_of_gt hlt hbot
  · have hlt : steinbergFlag K 2 1 < ⊤ := by
      rw [← steinbergFlag_ge_self K (le_rfl : 2 ≤ 2)]
      exact steinbergFlag_strictMono K (by omega) (by omega)
    exact ne_of_lt hlt htop

/-- Closed rank-`2` ground Steinberg--Weyl pair over `ℚ`, combining `steinbergShift ℚ 2` with the
anti-diagonal Weyl reflection `Matrix.of ![![0, 1], ![1, 0]]`. -/
def steinbergRankTwoPair : SteinbergRepPair ℚ 2 where
  monodromy := steinbergShift ℚ 2
  frobenius := Matrix.of ![![0, 1], ![1, 0]]

/-- Rank-`2` ground verification: `steinbergRankTwoPair` is irreducible over `ℚ` and has
vanishing global trace-zero adjoint invariants. -/
theorem irreducible_steinbergRankTwo :
    IsIrreducibleRep (pairLinearRep steinbergRankTwoPair) ∧
      adjointZeroInvariants (pairMatFamily steinbergRankTwoPair) = ⊥ := by
  have htrans : steinbergRankTwoPair.frobenius ⟨2 - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by decide
  exact ⟨isIrreducible_steinberg_trans (by omega) htrans,
    adjointZero_steinberg_trans (by omega) htrans⟩

/-- Full Schur scalarity of the matrix commutant for `steinbergRankTwoPair` over `ℚ`. -/
theorem scalar_comm_steinbergRankTwo {T : Matrix (Fin 2) (Fin 2) ℚ}
    (hcomm : ∀ i : Fin 2, T * pairMatFamily steinbergRankTwoPair i =
      pairMatFamily steinbergRankTwoPair i * T) :
    ∃ c : ℚ, T = Algebra.linearMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) c := by
  have htrans : steinbergRankTwoPair.frobenius ⟨2 - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by decide
  exact ⟨T 0 0, schur_scalar_steinberg_trans (by omega) htrans (hcomm 0) (hcomm 1)⟩

/-- Closed rank-`3` ground Steinberg--Weyl pair over `ℚ`, combining `steinbergShift ℚ 3` with the
cyclic permutation matrix `Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]`. -/
def steinbergRankThreePair : SteinbergRepPair ℚ 3 where
  monodromy := steinbergShift ℚ 3
  frobenius := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- Rank-`3` ground verification: `steinbergRankThreePair` is irreducible over `ℚ` and has
vanishing global trace-zero adjoint invariants. -/
theorem irreducible_steinbergRankThree :
    IsIrreducibleRep (pairLinearRep steinbergRankThreePair) ∧
      adjointZeroInvariants (pairMatFamily steinbergRankThreePair) = ⊥ := by
  have htrans : steinbergRankThreePair.frobenius ⟨3 - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by decide
  exact ⟨isIrreducible_steinberg_trans (by omega) htrans,
    adjointZero_steinberg_trans (by omega) htrans⟩

/-- Full Schur scalarity of the matrix commutant for `steinbergRankThreePair` over `ℚ`. -/
theorem scalar_comm_steinbergRankThree {T : Matrix (Fin 3) (Fin 3) ℚ}
    (hcomm : ∀ i : Fin 2, T * pairMatFamily steinbergRankThreePair i =
      pairMatFamily steinbergRankThreePair i * T) :
    ∃ c : ℚ, T = Algebra.linearMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) c := by
  have htrans : steinbergRankThreePair.frobenius ⟨3 - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by decide
  exact ⟨T 0 0, schur_scalar_steinberg_trans (by omega) htrans (hcomm 0) (hcomm 1)⟩

/-- **Sharpness Counterexample 1 (Unipotent Monodromy Without Transverse Mixing)**. -/
def unipotentOnlyRankTwo : SteinbergRepPair ℚ 2 := ⟨steinbergShift ℚ 2, 1⟩

/-- Without transverse Frobenius mixing, `steinbergFlag ℚ 2 1` is invariant and `ad⁰` is nonzero. -/
theorem sharpness_unipotentOnly :
    IsInvariantSub (pairLinearRep unipotentOnlyRankTwo) (steinbergFlag ℚ 2 1) ∧
      ¬ IsIrreducibleRep (pairLinearRep unipotentOnlyRankTwo) ∧
      adjointZeroInvariants (pairMatFamily unipotentOnlyRankTwo) ≠ ⊥ := by
  have hinv : IsInvariantSub (pairLinearRep unipotentOnlyRankTwo) (steinbergFlag ℚ 2 1) :=
    isInvariant_steinbergFlag ℚ 2 1
  refine ⟨hinv, not_irred_of_flag_one hinv, fun hbot_ad ↦ ?_⟩
  have hmem : steinbergShift ℚ 2 ∈ adjointZeroInvariants (pairMatFamily unipotentOnlyRankTwo) := by
    refine ⟨steinbergShift_mem_traceZero ℚ 2, fun idx ↦ ?_⟩
    fin_cases idx
    · rfl
    · simp [pairMatFamily, unipotentOnlyRankTwo]
  rw [hbot_ad, Submodule.mem_bot] at hmem
  exact steinbergShift_pow_pred_ne ℚ (n := 2) (by omega) (by simpa using hmem)

/-- **Sharpness Counterexample 2 (Zero Monodromy with Regular Diagonal Frobenius)**. -/
def diagonalSplitRankTwo : SteinbergRepPair ℚ 2 := ⟨0, Matrix.diagonal ![1, 2]⟩

/-- Nonzero trace-zero Cartan diagonal endomorphism `diag(1, -1)` over `ℚ`. -/
def cartanDiagRankTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, -1]

/-- Dropping local Steinberg monodromy (`N = 0`) yields reducibility and nonzero `ad⁰`. -/
theorem sharpness_diagonalSplit :
    IsInvariantSub (pairLinearRep diagonalSplitRankTwo) (steinbergFlag ℚ 2 1) ∧
      ¬ IsIrreducibleRep (pairLinearRep diagonalSplitRankTwo) ∧
      cartanDiagRankTwo ≠ 0 ∧
      cartanDiagRankTwo ∈ adjointZeroInvariants (pairMatFamily diagonalSplitRankTwo) := by
  have hinv : IsInvariantSub (pairLinearRep diagonalSplitRankTwo) (steinbergFlag ℚ 2 1) := by
    intro idx v hv j hj
    fin_cases idx
    · change ((0 : Matrix (Fin 2) (Fin 2) ℚ).mulVec v) j = 0
      simp
    · have hj_lt := j.isLt
      have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1
      have hv1 : v 1 = 0 := hv 1 le_rfl
      change ((Matrix.diagonal ![1, 2]).mulVec v) 1 = 0
      simp [Matrix.mulVec_diagonal, hv1]
  have hcartan_ne : cartanDiagRankTwo ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp [cartanDiagRankTwo] at h00
  have hcartan_mem :
      cartanDiagRankTwo ∈ adjointZeroInvariants (pairMatFamily diagonalSplitRankTwo) := by
    refine ⟨by simp [cartanDiagRankTwo, Matrix.trace, Fin.sum_univ_two], fun idx ↦ ?_⟩
    fin_cases idx
    · simp [pairMatFamily, diagonalSplitRankTwo]
    · change cartanDiagRankTwo * Matrix.diagonal ![1, 2] =
        Matrix.diagonal ![1, 2] * cartanDiagRankTwo
      simp only [cartanDiagRankTwo, Matrix.diagonal_mul_diagonal]
      congr 1
      ext k
      ring
  exact ⟨hinv, not_irred_of_flag_one hinv, hcartan_ne, hcartan_mem⟩

/-- **Sharpness Counterexample 3 (Exceptional Prime Dividing `Δ = 15`)**. -/
def integralDiscFifteenMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![15, 2]]

/-- Bottom-left transverse entry of `integralDiscFifteenMat` equals `15`. -/
@[scoped simp]
theorem integralDiscFifteenMat_trans : integralDiscFifteenMat 1 0 = 15 := rfl

/-- At the good prime `ℓ = 2 ∉ badPrimes 15`, mod-`2` reduction remains irreducible. -/
theorem goodPrime_two_discFifteen :
    2 ∉ badPrimes 15 ∧ IsIrreducibleRep (matFamilyRep
      ![steinbergShift (ZMod 2) 2, integralDiscFifteenMat.map (Int.castRingHom (ZMod 2))]) := by
  have hgood : 2 ∉ badPrimes 15 := fun h ↦ by
    rcases (mem_badPrimes_iff (by omega)).mp h with ⟨_, hdvd⟩
    omega
  refine ⟨hgood, generic_mod_prime_irreducible (n := 2) (ℓ := 2) (by omega) (by decide) ?_⟩
  simp [hgood]

/-- At the exceptional prime `ℓ = 3 ∈ badPrimes 15`, `(15 : ZMod 3) = 0` destroys irreducibility. -/
theorem sharpness_badPrime_three :
    3 ∈ badPrimes 15 ∧
      IsInvariantSub (matFamilyRep
        ![steinbergShift (ZMod 3) 2, integralDiscFifteenMat.map (Int.castRingHom (ZMod 3))])
        (steinbergFlag (ZMod 3) 2 1) ∧
      ¬ IsIrreducibleRep (matFamilyRep
        ![steinbergShift (ZMod 3) 2, integralDiscFifteenMat.map (Int.castRingHom (ZMod 3))]) := by
  have hbad : 3 ∈ badPrimes 15 := (mem_badPrimes_iff (by omega)).mpr ⟨by decide, ⟨5, by ring⟩⟩
  have hinv : IsInvariantSub (matFamilyRep
      ![steinbergShift (ZMod 3) 2, integralDiscFifteenMat.map (Int.castRingHom (ZMod 3))])
      (steinbergFlag (ZMod 3) 2 1) := by
    intro idx v hv j hj
    have hj_lt := j.isLt
    have hj1 : j = 1 := Fin.ext (by omega)
    subst hj1
    have hv1 : v 1 = 0 := hv 1 le_rfl
    fin_cases idx
    · exact isInvariant_steinbergFlag (ZMod 3) 2 1 0 v hv 1 le_rfl
    · change ((integralDiscFifteenMat.map (Int.castRingHom (ZMod 3))).mulVec v) 1 = 0
      have h15 : (15 : ZMod 3) = 0 := by decide
      simp [integralDiscFifteenMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1, h15]
  exact ⟨hbad, hinv, not_irred_of_flag_one hinv⟩

/-- **Sharpness Counterexample 4 (Non-Regular Constant Hodge--Tate Weights)**. -/
def constantZeroWeights : Fin 2 → ℤ := fun _ ↦ 0

/-- `constantZeroWeights` satisfies conjugate-self-dual purity of weight `0`. -/
theorem conjSelfDual_constantZero : IsConjugateSelfDualWeights constantZeroWeights 0 := by
  intro _
  simp [constantZeroWeights]

/-- Scalar Eisenstein matrix pair `(0, 1)` in rank `2` over `ℚ`. -/
def scalarEisensteinRankTwo : SteinbergRepPair ℚ 2 := ⟨0, 1⟩

/-- Constant weights satisfy conjugate-self-dual purity yet fail `IsRegularWeights`, and the
scalar Eisenstein pair is reducible with full `𝔰𝔩_2(ℚ)` adjoint invariants. -/
theorem sharpness_nonRegularWeights :
    IsConjugateSelfDualWeights constantZeroWeights 0 ∧
      ¬ IsRegularWeights constantZeroWeights ∧
      ¬ IsIrreducibleRep (pairLinearRep scalarEisensteinRankTwo) ∧
      adjointZeroInvariants (pairMatFamily scalarEisensteinRankTwo) = traceZeroEndo ℚ 2 := by
  have hnot_reg : ¬ IsRegularWeights constantZeroWeights := fun hreg ↦ by
    have hlt := hreg (show (0 : Fin 2) < 1 by decide)
    simp [constantZeroWeights] at hlt
  have hinv : IsInvariantSub (pairLinearRep scalarEisensteinRankTwo) (steinbergFlag ℚ 2 1) := by
    intro idx v hv j hj
    fin_cases idx
    · change ((0 : Matrix (Fin 2) (Fin 2) ℚ).mulVec v) j = 0
      simp
    · change ((1 : Matrix (Fin 2) (Fin 2) ℚ).mulVec v) j = 0
      rw [Matrix.one_mulVec]
      exact hv j hj
  have had_eq : adjointZeroInvariants (pairMatFamily scalarEisensteinRankTwo) =
      traceZeroEndo ℚ 2 := by
    apply le_antisymm (adjointZeroInvariants_le_traceZero _)
    intro X hX
    refine ⟨hX, fun idx ↦ ?_⟩
    fin_cases idx
    · simp [pairMatFamily, scalarEisensteinRankTwo]
    · simp [pairMatFamily, scalarEisensteinRankTwo]
  exact ⟨conjSelfDual_constantZero, hnot_reg, not_irred_of_flag_one hinv, had_eq⟩

end GroundPairsAndSharpness

end NumberTheory.GaloisRepresentations.IrreducibleRegularSub
