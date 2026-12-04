module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Faithful Hecke Support, Minimal Primes, and Component Automorphy Propagation

This module develops the commutative-algebraic core of the Auslander--Buchsbaum and
Kisin--Thorne minimal-prime support criterion together with whole-component automorphy
propagation for patched modules that are finite free over a base integral domain
(M. Kisin, *Invent. Math.* 178, 2009, Lemma 3.4.12 and *Ann. of Math.* 170, 2009,
Sections 2.2 and 3.4, and J. Thorne, *J. Inst. Math. Jussieu* 11, 2012, Theorem 6.8).

## Mathematical overview

1. **Patched free matrix actions and annihilator contraction**:
   Given an integral domain `S`, a commutative `S`-algebra `R`, and an `R`-module `M`
   admitting an `S`-linear isomorphism `M ≃ₗ[S] (ι → S)` onto a nonempty free `S`-module
   (modeled both via explicit matrix representations `PatchedFreeAct` and via general
   `S`-linear equivalences), every nonzero scalar in `S` acts injectively without
   `S`-torsion, `Module.annihilator S M = ⊥`, `Module.annihilator R M` contracts to `⊥`
   in `S`, every ideal of `R` consisting of zero-divisors on `M` contracts to `⊥` in `S`,
   and every minimal prime of `Module.annihilator R M` contracts unconditionally to `⊥`
   in `S`.
2. **Integral incomparability and the minimal-prime criterion**:
   When `R` is integral over `S` (in particular whenever `Module.Finite S R`), prime
   incomparability forces every prime ideal `p` of `R` with
   `Ideal.comap (algebraMap S R) p = ⊥` to belong to `minimalPrimes R`, with an injective
   homomorphism `S →+* R ⧸ p` into an integral domain of maximal Krull dimension
   `ringKrullDim (R ⧸ p) = ringKrullDim S`.
3. **Whole-component automorphy propagation and reduced Hecke isomorphism**:
   Organized through `HeckeSuppPair` and `AutomorphyLocus`, when an automorphic Hecke
   ideal satisfies `I_aut ≤ Module.annihilator R M` and a classical prime point `x`
   contains `Module.annihilator R M` while containing a unique minimal prime
   `p₀ ∈ minimalPrimes R`, uniqueness forces `I_aut ≤ p₀`, propagating `I_aut ≤ y` to
   every prime `y` on the irreducible component `p₀ ≤ y`. When every minimal prime of `R`
   contains `I_aut`, `I_aut ≤ nilradical R`, every element of `I_aut` is nilpotent, and
   `heckeRedEquiv` identifies `R ⧸ nilradical R` with `(R ⧸ I_aut) ⧸ nilradical (R ⧸ I_aut)`.
4. **Concrete non-scalar ground producers and sharpness obstructions**:
   Genuine off-diagonal upper-triangular `2 × 2` and `3 × 3` matrix actions over `ℤ`,
   `ℚ`, and `ZMod 7`, product and height-one specialization loci, nilpotent Hecke kernels
   in `ZMod 9`, and four sharpness obstructions: polynomial dimension excess over `ℚ[X]`,
   disjoint component failure in `ℚ × ℚ`, `S`-torsion support collapse on `ℤ ⧸ (5)`, and
   nodal multi-branch crossing above `7` in the congruence ring `fhsNodalRing`.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.FaithfulHeckeSupp

/-! ### 1. Patched Free Matrix Actions, Regular Scalars, and Annihilator Contraction -/

section PatchedMatrixActions

/-- A patched free matrix action of a commutative ring `R` over a base commutative ring `S`
on the finite free `S`-module `ι → S`, storing the base ring homomorphism `baseMap : S →+* R`
and the matrix representation `ringAct : R →+* Matrix ι ι S`. -/
structure PatchedFreeAct (S R ι : Type*) [CommRing S] [CommRing R]
    [Fintype ι] [DecidableEq ι] where
  /-- Structural ring homomorphism from the base ring `S` into the acting ring `R`. -/
  baseMap : S →+* R
  /-- Matrix representation of `R` acting on the finite free `S`-module `ι → S`. -/
  ringAct : R →+* Matrix ι ι S

variable {S R ι : Type*} [CommRing S] [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Composite base matrix representation `S →+* Matrix ι ι S` attached to `PatchedFreeAct`. -/
def fhsBaseAct (P : PatchedFreeAct S R ι) : S →+* Matrix ι ι S :=
  P.ringAct.comp P.baseMap

/-- Evaluation of `fhsBaseAct` on a base scalar `s : S`. -/
@[scoped simp]
theorem fhsBaseAct_apply (P : PatchedFreeAct S R ι) (s : S) :
    fhsBaseAct P s = P.ringAct (P.baseMap s) :=
  rfl

/-- Action of an element `r : R` on a vector `v : ι → S` via `P.ringAct`. -/
def fhsVecAct (P : PatchedFreeAct S R ι) (r : R) (v : ι → S) : ι → S :=
  (P.ringAct r).mulVec v

/-- Definitional unfolding of `fhsVecAct` as matrix-vector multiplication. -/
@[scoped simp]
theorem fhsVecAct_apply (P : PatchedFreeAct S R ι) (r : R) (v : ι → S) :
    fhsVecAct P r v = (P.ringAct r).mulVec v :=
  rfl

/-- Zero in `R` annihilates every vector in `ι → S` under `fhsVecAct`. -/
@[scoped simp]
theorem fhsVecAct_zero (P : PatchedFreeAct S R ι) (v : ι → S) :
    fhsVecAct P 0 v = 0 := by
  rw [fhsVecAct_apply, map_zero, Matrix.zero_mulVec]

/-- One in `R` acts identically on `ι → S` under `fhsVecAct`. -/
@[scoped simp]
theorem fhsVecAct_one (P : PatchedFreeAct S R ι) (v : ι → S) :
    fhsVecAct P 1 v = v := by
  rw [fhsVecAct_apply, map_one, Matrix.one_mulVec]

/-- Additivity of `fhsVecAct` in the acting ring element `r : R`. -/
theorem fhsVecAct_add (P : PatchedFreeAct S R ι) (r₁ r₂ : R) (v : ι → S) :
    fhsVecAct P (r₁ + r₂) v = fhsVecAct P r₁ v + fhsVecAct P r₂ v := by
  rw [fhsVecAct_apply, map_add, Matrix.add_mulVec]
  rfl

/-- Additivity of `fhsVecAct` in the module vector `v : ι → S`. -/
theorem fhsVecAct_vec_add (P : PatchedFreeAct S R ι) (r : R) (v₁ v₂ : ι → S) :
    fhsVecAct P r (v₁ + v₂) = fhsVecAct P r v₁ + fhsVecAct P r v₂ := by
  rw [fhsVecAct_apply, Matrix.mulVec_add]
  rfl

/-- Multiplicativity of `fhsVecAct` in `R`: products act by composition of endomorphisms. -/
theorem fhsVecAct_mul (P : PatchedFreeAct S R ι) (r₁ r₂ : R) (v : ι → S) :
    fhsVecAct P (r₁ * r₂) v = fhsVecAct P r₁ (fhsVecAct P r₂ v) := by
  rw [fhsVecAct_apply, map_mul, ← Matrix.mulVec_mulVec]
  rfl

/-- Kernel ideal of the matrix representation `P.ringAct` inside `R`. -/
def fhsActKer (P : PatchedFreeAct S R ι) : Ideal R :=
  RingHom.ker P.ringAct

/-- Membership in `fhsActKer P` is equivalent to annihilating every vector in `ι → S`. -/
theorem mem_fhsActKer_iff_vec (P : PatchedFreeAct S R ι) (r : R) :
    r ∈ fhsActKer P ↔ ∀ v : ι → S, fhsVecAct P r v = 0 := by
  rw [fhsActKer, RingHom.mem_ker]
  refine ⟨fun hr v => ?_, fun hv => ?_⟩
  · rw [fhsVecAct_apply, hr, Matrix.zero_mulVec]
  · ext i j
    have hj := congrFun (hv (Pi.single j 1)) i
    rw [fhsVecAct_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hj
    simpa using hj

/-- Scalar-compatibility predicate asserting that `P.baseMap s` maps to `Matrix.scalar ι s`
for every `s : S`. -/
def FhsScalarCompat (P : PatchedFreeAct S R ι) : Prop :=
  ∀ s : S, P.ringAct (P.baseMap s) = Matrix.scalar ι s

/-- Under `FhsScalarCompat`, `P.baseMap s` acts on every `v : ι → S` by scalar multiplication. -/
theorem fhsVecAct_baseMap_eq_smul {P : PatchedFreeAct S R ι} (hc : FhsScalarCompat P)
    (s : S) (v : ι → S) :
    fhsVecAct P (P.baseMap s) v = s • v := by
  rw [fhsVecAct_apply, hc s, Matrix.scalar_apply]
  ext i
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]

private theorem matrix_scalar_eq_zero_iff [Nonempty ι] (s : S) :
    Matrix.scalar ι s = 0 ↔ s = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun h => ?_, fun hs => ?_⟩
  · have hi := congrFun (congrFun h i₀) i₀
    simpa [Matrix.scalar_apply] using hi
  · rw [hs, map_zero]

/-- Under `FhsScalarCompat` over a nonempty index set `ι`, `RingHom.ker (fhsBaseAct P) = ⊥`,
and both `fhsBaseAct P` and `P.baseMap` are injective. -/
theorem fhsBaseAct_ker_eq_bot [Nonempty ι] {P : PatchedFreeAct S R ι}
    (hc : FhsScalarCompat P) :
    RingHom.ker (fhsBaseAct P) = ⊥ ∧
      Function.Injective (fhsBaseAct P) ∧
      Function.Injective P.baseMap := by
  have hker : RingHom.ker (fhsBaseAct P) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro s hs
    rw [RingHom.mem_ker, fhsBaseAct_apply, hc s, matrix_scalar_eq_zero_iff] at hs
    exact hs
  have hinjComp : Function.Injective (fhsBaseAct P) :=
    (RingHom.injective_iff_ker_eq_bot (fhsBaseAct P)).mpr hker
  have hinjBase : Function.Injective P.baseMap := fun s₁ s₂ hEq =>
    hinjComp (by rw [fhsBaseAct_apply, fhsBaseAct_apply, hEq])
  exact ⟨hker, hinjComp, hinjBase⟩

/-- Under `FhsScalarCompat` and `[Nonempty ι]`, the action kernel `fhsActKer P` contracts to
`⊥` in `S` along `P.baseMap`. -/
theorem fhsActKer_comap_eq_bot [Nonempty ι] {P : PatchedFreeAct S R ι}
    (hc : FhsScalarCompat P) :
    Ideal.comap P.baseMap (fhsActKer P) = ⊥ := by
  rw [fhsActKer, RingHom.comap_ker]
  exact (fhsBaseAct_ker_eq_bot hc).1

/-- Zero-divisor contraction for `PatchedFreeAct`: over `[IsDomain S]`, if every element of
`I : Ideal R` kills some nonzero vector in `ι → S`, then `Ideal.comap P.baseMap I = ⊥`. -/
theorem fhsActKer_comap_zeroDiv_eq_bot [IsDomain S] {P : PatchedFreeAct S R ι}
    (hc : FhsScalarCompat P) {I : Ideal R}
    (hzd : ∀ r ∈ I, ∃ v : ι → S, v ≠ 0 ∧ fhsVecAct P r v = 0) :
    Ideal.comap P.baseMap I = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  rw [Ideal.mem_comap] at hs
  obtain ⟨v, hvNe, hvZero⟩ := hzd (P.baseMap s) hs
  rw [fhsVecAct_baseMap_eq_smul hc s v] at hvZero
  by_contra hsNe
  apply hvNe
  ext i
  have hi : s * v i = 0 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hvZero i
  exact (mul_eq_zero.mp hi).resolve_left hsNe

end PatchedMatrixActions

section FreeModuleContraction

variable {S R M ι : Type*} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]

/-- Over an integral domain `S`, every nonzero scalar `s : S` acts injectively on `ι → S`
(regular scalar action with zero `S`-torsion). -/
theorem freePatch_pi_smul_injective [IsDomain S] {s : S} (hs : s ≠ 0) :
    Function.Injective (fun v : ι → S => s • v) := by
  intro v₁ v₂ hEq
  ext i
  have hi : s * v₁ i = s * v₂ i := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hEq i
  exact mul_left_cancel₀ hs hi

/-- Over `[Nonempty ι]`, the `S`-annihilator of `ι → S` is `⊥`. -/
theorem freePatch_pi_annihilator_eq_bot [Nonempty ι] :
    Module.annihilator S (ι → S) = ⊥ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  classical
  rw [Submodule.eq_bot_iff]
  intro s hs
  rw [Module.mem_annihilator] at hs
  have hi := congrFun (hs (Pi.single i₀ 1)) i₀
  rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at hi
  exact hi

/-- Torsion-free characterization for `e : M ≃ₗ[S] (ι → S)` over an integral domain `S`:
`s • m = 0` holds if and only if `s = 0` or `m = 0`. -/
theorem freePatch_smul_eq_zero_iff [IsDomain S] (e : M ≃ₗ[S] (ι → S)) (s : S) (m : M) :
    s • m = 0 ↔ s = 0 ∨ m = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hs : s = 0
    · exact Or.inl hs
    · refine Or.inr (e.injective ?_)
      rw [map_zero]
      ext i
      have he : s • e m = 0 := by rw [← e.map_smul, h, map_zero]
      have hi : s * e m i = 0 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun he i
      exact (mul_eq_zero.mp hi).resolve_left hs
  · rcases h with rfl | rfl
    · exact zero_smul S m
    · exact smul_zero s

/-- For `e : M ≃ₗ[S] (ι → S)` over `[IsDomain S]`, every nonzero scalar `s : S` acts
injectively on `M`. -/
theorem freePatch_smul_injective [IsDomain S] (e : M ≃ₗ[S] (ι → S)) {s : S} (hs : s ≠ 0) :
    Function.Injective (fun m : M => s • m) := by
  intro m₁ m₂ hEq
  change s • m₁ = s • m₂ at hEq
  have hsub : s • (m₁ - m₂) = 0 := by rw [smul_sub, hEq, sub_self]
  have hm : m₁ - m₂ = 0 :=
    ((freePatch_smul_eq_zero_iff e s (m₁ - m₂)).mp hsub).resolve_left hs
  exact sub_eq_zero.mp hm

/-- For `e : M ≃ₗ[S] (ι → S)` over `[Nonempty ι]`, `Module.annihilator S M = ⊥`. -/
theorem freePatch_base_annihilator_bot [Nonempty ι] (e : M ≃ₗ[S] (ι → S)) :
    Module.annihilator S M = ⊥ := by
  rw [e.annihilator_eq]
  exact freePatch_pi_annihilator_eq_bot

/-- Annihilator contraction `Ann_R(M) ∩ S = ⊥` for any `R`-module `M` admitting an `S`-linear
isomorphism `e : M ≃ₗ[S] (ι → S)` over `[Nonempty ι]`. -/
theorem freePatch_comap_annihilator_bot [Nonempty ι] (e : M ≃ₗ[S] (ι → S)) :
    Ideal.comap (algebraMap S R) (Module.annihilator R M) = ⊥ := by
  rw [Module.comap_annihilator]
  exact freePatch_base_annihilator_bot e

/-- For `e : M ≃ₗ[S] (ι → S)` over `[Nontrivial S]` and `[Nonempty ι]`, `Module.annihilator R M`
is proper and admits at least one minimal prime ideal in `R`. -/
theorem freePatch_annihilator_ne_top [Nontrivial S] [Nonempty ι] (e : M ≃ₗ[S] (ι → S)) :
    Module.annihilator R M ≠ ⊤ ∧ Nonempty (Module.annihilator R M).minimalPrimes := by
  have hne : Module.annihilator R M ≠ ⊤ := by
    intro htop
    have hbot : (⊤ : Ideal S) = ⊥ := by
      rw [← Ideal.comap_top (f := algebraMap S R), ← htop]
      exact freePatch_comap_annihilator_bot e
    exact top_ne_bot hbot
  exact ⟨hne, Ideal.nonempty_minimalPrimes hne⟩

/-- Predicate asserting that every element of `I : Ideal A` annihilates a nonzero element of
the `A`-module `N`. -/
def FhsZeroDiv (A N : Type*) [CommRing A] [AddCommGroup N] [Module A N] (I : Ideal A) : Prop :=
  ∀ r ∈ I, ∃ m : N, m ≠ 0 ∧ r • m = 0

/-- Every sub-ideal of `Module.annihilator R M` satisfies `FhsZeroDiv R M` when `[Nontrivial M]`. -/
theorem fhsZeroDiv_of_le_annihilator [Nontrivial M] {I : Ideal R}
    (hI : I ≤ Module.annihilator R M) :
    FhsZeroDiv R M I := by
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  intro r hr
  exact ⟨m₀, hm₀, Module.mem_annihilator.mp (hI hr) m₀⟩

/-- Zero-divisor contraction theorem: if `e : M ≃ₗ[S] (ι → S)` over `[IsDomain S]` and
`FhsZeroDiv R M I`, then `Ideal.comap (algebraMap S R) I = ⊥`. -/
theorem freePatch_comap_bot_of_fhsZeroDiv [IsDomain S] (e : M ≃ₗ[S] (ι → S))
    {I : Ideal R} (hzd : FhsZeroDiv R M I) :
    Ideal.comap (algebraMap S R) I = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  rw [Ideal.mem_comap] at hs
  obtain ⟨m, hmNe, hmZero⟩ := hzd (algebraMap S R s) hs
  rw [algebraMap_smul] at hmZero
  exact ((freePatch_smul_eq_zero_iff e s m).mp hmZero).resolve_right hmNe

/-- Prime zero-divisor contraction theorem: for every prime ideal `p` of `R` consisting of
zero-divisors on `M`, `e : M ≃ₗ[S] (ι → S)` over `[IsDomain S]` forces
`Ideal.comap (algebraMap S R) p = ⊥` and maps nonzero scalars into `p.primeCompl`. -/
theorem freePatch_comap_prime_zeroDiv_bot [IsDomain S] (e : M ≃ₗ[S] (ι → S))
    {p : Ideal R} [p.IsPrime] (hzd : ∀ r ∈ p, ∃ m : M, m ≠ 0 ∧ r • m = 0) :
    Ideal.comap (algebraMap S R) p = ⊥ ∧
      ∀ {s : S}, s ≠ 0 → algebraMap S R s ∈ p.primeCompl := by
  have hbot : Ideal.comap (algebraMap S R) p = ⊥ := freePatch_comap_bot_of_fhsZeroDiv e hzd
  refine ⟨hbot, fun {s} hs hp => hs ?_⟩
  have hmem : s ∈ (⊥ : Ideal S) := hbot ▸ Ideal.mem_comap.mpr hp
  exact Ideal.mem_bot.mp hmem

/-- Unconditional minimal-prime contraction theorem: for `e : M ≃ₗ[S] (ι → S)` over an integral
domain `S`, every minimal prime `p ∈ (Module.annihilator R M).minimalPrimes` satisfies
`Ideal.comap (algebraMap S R) p = ⊥` without any Noetherian or finiteness assumption. -/
theorem freePatch_comap_minPrime_bot [IsDomain S] (e : M ≃ₗ[S] (ι → S))
    {p : Ideal R} (hp : p ∈ (Module.annihilator R M).minimalPrimes) :
    Ideal.comap (algebraMap S R) p = ⊥ := by
  have hpPrime : p.IsPrime := hp.isPrime
  have hpLe : Module.annihilator R M ≤ p := hp.le
  rw [Submodule.eq_bot_iff]
  intro s hs
  rw [Ideal.mem_comap] at hs
  by_contra hs0
  let W : Submonoid R :=
    { carrier := { r : R | ∃ y ∈ p.primeCompl, ∃ k : ℕ, r = y * (algebraMap S R s) ^ k }
      one_mem' := ⟨1, p.primeCompl.one_mem, 0, by ring⟩
      mul_mem' := by
        rintro r₁ r₂ ⟨y₁, hy₁, k₁, rfl⟩ ⟨y₂, hy₂, k₂, rfl⟩
        exact ⟨y₁ * y₂, p.primeCompl.mul_mem hy₁ hy₂, k₁ + k₂, by ring⟩ }
  have hdisj : Disjoint ((Module.annihilator R M : Ideal R) : Set R) (W : Set R) := by
    rw [Set.disjoint_left]
    rintro r hrAnn ⟨y, hyCompl, k, rfl⟩
    have hyAnn : y ∈ Module.annihilator R M := by
      rw [Module.mem_annihilator]
      intro m
      have hrm : (y * algebraMap S R s ^ k) • m = 0 := Module.mem_annihilator.mp hrAnn m
      have hsk : (s ^ k) • (y • m) = 0 := by
        rw [← algebraMap_smul R (s ^ k) (y • m), map_pow, smul_smul, mul_comm]
        exact hrm
      have hpow : s ^ k ≠ 0 := pow_ne_zero k hs0
      exact ((freePatch_smul_eq_zero_iff e (s ^ k) (y • m)).mp hsk).resolve_left hpow
    exact hyCompl (hpLe hyAnn)
  obtain ⟨q, hqPrime, hAnnLeQ, hqDisj⟩ :=
    Ideal.exists_le_prime_disjoint (Module.annihilator R M) W hdisj
  have hqp : q ≤ p := by
    intro z hzQ
    by_contra hzNotP
    have hzW : z ∈ W := ⟨z, hzNotP, 0, by ring⟩
    exact Set.disjoint_left.mp hqDisj hzQ hzW
  have hpq : p ≤ q := hp.2 ⟨hqPrime, hAnnLeQ⟩ hqp
  have hsQ : algebraMap S R s ∈ q := hpq hs
  have hsW : algebraMap S R s ∈ W := ⟨1, p.primeCompl.one_mem, 1, by ring⟩
  exact Set.disjoint_left.mp hqDisj hsQ hsW

end FreeModuleContraction

/-! ### 2. Concrete Non-Scalar Matrix Ground Producers for `PatchedFreeAct` -/

section PatchedGroundProducers

/-- Ground producer 1 for `PatchedFreeAct`: rank-`2` shear representation of `ℤ × ℤ` over `ℤ`
on `Fin 2 → ℤ` with diagonal base embedding `n ↦ (n, n)` and off-diagonal entry `b - a`. -/
def fhsShearTwo : PatchedFreeAct ℤ (ℤ × ℤ) (Fin 2) where
  baseMap := RingHom.prod (RingHom.id ℤ) (RingHom.id ℤ)
  ringAct :=
    { toFun := fun x =>
        Matrix.of fun i j =>
          if i = 0 then (if j = 0 then x.1 else x.2 - x.1) else (if j = 0 then 0 else x.2)
      map_one' := by simp [← Matrix.ext_iff, Fin.forall_fin_succ]
      map_mul' := fun x y => by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i
        · fin_cases j
          · simp
          · simp
            ring
        · fin_cases j
          · simp
          · simp
      map_zero' := by simp [← Matrix.ext_iff]
      map_add' := fun x y => by
        ext i j
        fin_cases i
        · fin_cases j
          · simp
          · simp
            ring
        · fin_cases j
          · simp
          · simp }

/-- `fhsShearTwo` satisfies scalar compatibility `FhsScalarCompat`. -/
theorem fhsScalarCompat_fhsShearTwo : FhsScalarCompat fhsShearTwo := by
  intro s
  ext i j
  fin_cases i
  · fin_cases j
    · simp [fhsShearTwo]
    · simp [fhsShearTwo]
  · fin_cases j
    · simp [fhsShearTwo]
    · simp [fhsShearTwo]

/-- Non-degeneracy and non-scalar off-diagonal action of `fhsShearTwo`. -/
theorem fhsShearTwo_act_offDiag :
    fhsShearTwo.baseMap 3 = (3, 3) ∧
      fhsShearTwo.ringAct (1, 0) 0 1 = -1 ∧
      (∀ c : ℤ, fhsShearTwo.ringAct (1, 0) ≠ Matrix.scalar (Fin 2) c) ∧
      fhsVecAct fhsShearTwo (1, 0) (fun _ => 1) = 0 := by
  have hL : fhsShearTwo.ringAct (1, 0) 0 1 = -1 := by
    change (0 : ℤ) - 1 = -1
    norm_num
  refine ⟨rfl, hL, fun c hc => ?_, ?_⟩
  · have h01 := congrFun (congrFun hc 0) 1
    have hR : Matrix.scalar (Fin 2) c 0 1 = 0 := by
      rw [Matrix.scalar_apply]
      simp
    rw [hL, hR] at h01
    omega
  · ext i
    rw [fhsVecAct_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · simp [fhsShearTwo]
    · simp [fhsShearTwo]

/-- Exact kernel and base-contraction identities for `fhsShearTwo`. -/
theorem fhsShearTwo_ker_eq_bot :
    fhsActKer fhsShearTwo = ⊥ ∧
      RingHom.ker (fhsBaseAct fhsShearTwo) = ⊥ ∧
      Ideal.comap fhsShearTwo.baseMap (fhsActKer fhsShearTwo) = ⊥ := by
  have hker : fhsActKer fhsShearTwo = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [fhsActKer, RingHom.mem_ker] at hx
    have h00 : x.1 = 0 := by simpa [fhsShearTwo] using congrFun (congrFun hx 0) 0
    have h11 : x.2 = 0 := by simpa [fhsShearTwo] using congrFun (congrFun hx 1) 1
    exact Prod.ext h00 h11
  exact ⟨hker, (fhsBaseAct_ker_eq_bot fhsScalarCompat_fhsShearTwo).1,
    fhsActKer_comap_eq_bot fhsScalarCompat_fhsShearTwo⟩

/-- Ground producer 2 for `PatchedFreeAct`: rank-`3` upper-triangular flag representation of
`ℚ × ℚ × ℚ` over `ℚ` on `Fin 3 → ℚ` with off-diagonal entries `b - a` and `c - b`. -/
def fhsFlagThree : PatchedFreeAct ℚ (ℚ × ℚ × ℚ) (Fin 3) where
  baseMap := RingHom.prod (RingHom.id ℚ) (RingHom.prod (RingHom.id ℚ) (RingHom.id ℚ))
  ringAct :=
    { toFun := fun x =>
        Matrix.of fun i j =>
          if i = 0 then (if j = 0 then x.1 else if j = 1 then x.2.1 - x.1 else x.2.2 - x.2.1)
          else if i = 1 then (if j = 0 then 0 else if j = 1 then x.2.1 else x.2.2 - x.2.1)
          else (if j = 2 then x.2.2 else 0)
      map_one' := by simp [← Matrix.ext_iff, Fin.forall_fin_succ]
      map_mul' := fun x y => by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i
        · fin_cases j
          · simp
          · simp
            ring
          · simp
            ring
        · fin_cases j
          · simp
          · simp
          · simp
            ring
        · fin_cases j
          · simp
          · simp
          · simp
      map_zero' := by simp [← Matrix.ext_iff]
      map_add' := fun x y => by
        ext i j
        fin_cases i
        · fin_cases j
          · simp
          · simp
            ring
          · simp
            ring
        · fin_cases j
          · simp
          · simp
          · simp
            ring
        · fin_cases j
          · simp
          · simp
          · simp }

/-- `fhsFlagThree` satisfies `FhsScalarCompat` over `ℚ`. -/
theorem fhsScalarCompat_fhsFlagThree : FhsScalarCompat fhsFlagThree := fun q => by
  simp [← Matrix.ext_iff, Fin.forall_fin_succ, fhsFlagThree, Matrix.scalar_apply]

/-- Off-diagonal entries, non-scalarness, and kernel triviality for `fhsFlagThree`. -/
theorem fhsFlagThree_act_offDiag :
    fhsFlagThree.baseMap 2 = (2, 2, 2) ∧
      fhsFlagThree.ringAct (1, 3, 6) 0 1 = 2 ∧
      fhsFlagThree.ringAct (1, 3, 6) 0 2 = 3 ∧
      fhsActKer fhsFlagThree = ⊥ := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (3 : ℚ) - 1 = 2
    norm_num
  · change (6 : ℚ) - 3 = 3
    norm_num
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [fhsActKer, RingHom.mem_ker] at hx
    have h00 : x.1 = 0 := by simpa [fhsFlagThree] using congrFun (congrFun hx 0) 0
    have h11 : x.2.1 = 0 := by simpa [fhsFlagThree] using congrFun (congrFun hx 1) 1
    have h22 : x.2.2 = 0 := by simpa [fhsFlagThree] using congrFun (congrFun hx 2) 2
    exact Prod.ext h00 (Prod.ext h11 h22)

/-- Ground producer 3 for `PatchedFreeAct`: rank-`2` representation over `ZMod 7` with
nontrivial Hecke kernel `(0, 0) × ZMod 7` yet trivial base contraction `Ann ∩ S = ⊥`. -/
def fhsQuotTwo : PatchedFreeAct (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) (Fin 2) where
  baseMap :=
    RingHom.prod (RingHom.id (ZMod 7)) (RingHom.prod (RingHom.id (ZMod 7)) (RingHom.id (ZMod 7)))
  ringAct :=
    { toFun := fun x =>
        Matrix.of fun i j =>
          if i = 0 then (if j = 0 then x.1 else (2 : ZMod 7) * (x.2.1 - x.1))
          else (if j = 0 then 0 else x.2.1)
      map_one' := by simp [← Matrix.ext_iff, Fin.forall_fin_succ]
      map_mul' := fun x y => by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i
        · fin_cases j
          · simp
          · simp
            ring
        · fin_cases j
          · simp
          · simp
      map_zero' := by simp [← Matrix.ext_iff]
      map_add' := fun x y => by
        ext i j
        fin_cases i
        · fin_cases j
          · simp
          · simp
            ring
        · fin_cases j
          · simp
          · simp }

/-- `fhsQuotTwo` has off-diagonal action, nontrivial `fhsActKer`, and `comap = ⊥`. -/
theorem fhsQuotTwo_ker_nontrivial :
    FhsScalarCompat fhsQuotTwo ∧
      fhsQuotTwo.ringAct (0, 1, 0) 0 1 = 2 ∧
      fhsActKer fhsQuotTwo ≠ ⊥ ∧
      Ideal.comap fhsQuotTwo.baseMap (fhsActKer fhsQuotTwo) = ⊥ := by
  have hc : FhsScalarCompat fhsQuotTwo := by
    intro s
    ext i j
    fin_cases i
    · fin_cases j
      · simp [fhsQuotTwo]
      · simp [fhsQuotTwo]
    · fin_cases j
      · simp [fhsQuotTwo]
      · simp [fhsQuotTwo]
  have h01 : fhsQuotTwo.ringAct (0, 1, 0) 0 1 = 2 := by
    change (2 : ZMod 7) * (1 - 0) = 2
    norm_num
  have hne : fhsActKer fhsQuotTwo ≠ ⊥ := by
    intro hbot
    have hmem : ((0 : ZMod 7), (0 : ZMod 7), (1 : ZMod 7)) ∈ fhsActKer fhsQuotTwo := by
      rw [fhsActKer, RingHom.mem_ker]
      ext i j
      fin_cases i
      · fin_cases j
        · simp [fhsQuotTwo]
        · simp [fhsQuotTwo]
      · fin_cases j
        · simp [fhsQuotTwo]
        · simp [fhsQuotTwo]
    rw [hbot, Ideal.mem_bot] at hmem
    have : Fact (1 < 7) := ⟨by norm_num⟩
    exact one_ne_zero (congrArg (fun z => z.2.2) hmem)
  exact ⟨hc, h01, hne, fhsActKer_comap_eq_bot hc⟩

end PatchedGroundProducers

/-! ### 3. Integral Going-Down / Incomparability Minimal-Prime Criterion (Thorne & Kisin) -/

section MinimalPrimeCriterion

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]

/-- Integral prime incomparability: over an integral `S`-algebra `R`, if `q ≤ p` with `q` prime
and `q` and `p` have equal contractions to `S`, then `q = p`. -/
theorem minPrime_eq_of_le_of_comap_eq [Algebra.IsIntegral S R] {q p : Ideal R} [q.IsPrime]
    (hqp : q ≤ p) (hcomap : Ideal.comap (algebraMap S R) q = Ideal.comap (algebraMap S R) p) :
    q = p := by
  by_contra hne
  have hlt : q < p := lt_of_le_of_ne hqp hne
  have hunder : q.under S < p.under S := Ideal.IsIntegral.under_lt_under hlt
  exact (ne_of_lt hunder) hcomap

/-- Monotonicity of trivial contraction: if `q ≤ p` and `p` contracts to `⊥` in `S`, then `q`
also contracts to `⊥` in `S`. -/
theorem minPrime_comap_bot_of_le {q p : Ideal R} (hqp : q ≤ p)
    (hpS : Ideal.comap (algebraMap S R) p = ⊥) :
    Ideal.comap (algebraMap S R) q = ⊥ :=
  le_bot_iff.mp (hpS ▸ Ideal.comap_mono hqp)

/-- Prime rigidity over `⊥`: in an integral `S`-algebra `R`, if `p` contracts to `⊥` in `S`,
then every prime ideal `q` of `R` satisfying `q ≤ p` equals `p`. -/
theorem minPrime_eq_of_le_of_comap_bot [Algebra.IsIntegral S R] {q p : Ideal R} [q.IsPrime]
    (hqp : q ≤ p) (hpS : Ideal.comap (algebraMap S R) p = ⊥) :
    q = p :=
  minPrime_eq_of_le_of_comap_eq hqp ((minPrime_comap_bot_of_le hqp hpS).trans hpS.symm)

/-- Algebraic core of Thorne Theorem 6.8 and Kisin Lemma 3.4.12: in an integral `S`-algebra `R`,
every prime ideal `p` of `R` satisfying `Ideal.comap (algebraMap S R) p = ⊥` is a minimal prime
of `R` (`p ∈ minimalPrimes R`). -/
theorem minPrime_of_comap_eq_bot [Algebra.IsIntegral S R] {p : Ideal R} [hp : p.IsPrime]
    (hpS : Ideal.comap (algebraMap S R) p = ⊥) :
    p ∈ minimalPrimes R := by
  refine ⟨⟨hp, bot_le⟩, fun q hq hqp => ?_⟩
  have hqPrime : q.IsPrime := hq.1
  exact le_of_eq (minPrime_eq_of_le_of_comap_bot hqp hpS).symm

/-- Finite-algebra minimal-prime criterion: when `R` is finitely generated as an `S`-module
(`[Module.Finite S R]`), every prime ideal `p` of `R` contracting to `⊥` in `S` belongs to
`minimalPrimes R`. -/
theorem minPrime_of_finite_of_comap_bot [Module.Finite S R] {p : Ideal R} [p.IsPrime]
    (hpS : Ideal.comap (algebraMap S R) p = ⊥) :
    p ∈ minimalPrimes R :=
  minPrime_of_comap_eq_bot hpS

/-- Faithful base embedding into the quotient: if `Ideal.comap (algebraMap S R) p = ⊥`, then the
composite homomorphism `S →+* R ⧸ p` has trivial kernel and is injective. -/
theorem faithfulSupp_quotient_injective {p : Ideal R}
    (hpS : Ideal.comap (algebraMap S R) p = ⊥) :
    Function.Injective (Ideal.Quotient.mk p ∘ algebraMap S R) ∧
      RingHom.ker ((Ideal.Quotient.mk p).comp (algebraMap S R)) = ⊥ := by
  have hker : RingHom.ker ((Ideal.Quotient.mk p).comp (algebraMap S R)) = ⊥ := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, hpS]
  have hinj : Function.Injective ((Ideal.Quotient.mk p).comp (algebraMap S R)) :=
    (RingHom.injective_iff_ker_eq_bot _).mpr hker
  exact ⟨hinj, hker⟩

/-- Krull dimension invariance along an injective integral algebra homomorphism `S →+* A`. -/
theorem minPrime_krullDim_eq_of_injective {A : Type*} [CommRing A] [Algebra S A]
    [Algebra.IsIntegral S A] (hinj : Function.Injective (algebraMap S A)) :
    ringKrullDim A = ringKrullDim S := by
  have hfaith : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective S A).mpr hinj
  have hstrict : StrictMono (PrimeSpectrum.comap (algebraMap S A)) := fun P Q hPQ => by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal, PrimeSpectrum.comap_asIdeal,
      PrimeSpectrum.comap_asIdeal]
    exact Ideal.IsIntegral.under_lt_under ((PrimeSpectrum.asIdeal_lt_asIdeal P Q).mpr hPQ)
  have hle₁ : ringKrullDim A ≤ ringKrullDim S :=
    Order.krullDim_le_of_strictMono _ hstrict
  have hle₂ : ringKrullDim S ≤ ringKrullDim A := by
    rw [ringKrullDim, Order.krullDim]
    refine iSup_le fun l => ?_
    obtain ⟨P₀, hP₀⟩ := Algebra.IsIntegral.comap_surjective S A l.head
    have hLies : P₀.asIdeal.LiesOver l.head.asIdeal := by
      refine ⟨?_⟩
      rw [← hP₀, PrimeSpectrum.comap_asIdeal, Ideal.under_def]
    obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P₀.asIdeal
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L
  exact le_antisymm hle₁ hle₂

/-- Maximal Krull dimension and nontrivial contraction of nonzero ideals for `R ⧸ p`: when
`[Algebra.IsIntegral S R]`, `[p.IsPrime]`, and `Ideal.comap (algebraMap S R) p = ⊥`, `R ⧸ p`
is an integral domain integral over `S` with `ringKrullDim (R ⧸ p) = ringKrullDim S`, and when
`[Nontrivial S]` every nonzero ideal of `R ⧸ p` contracts nontrivially to `S`. -/
theorem faithfulSupp_quotient_krullDim [Algebra.IsIntegral S R] {p : Ideal R} [p.IsPrime]
    (hpS : Ideal.comap (algebraMap S R) p = ⊥) :
    Algebra.IsIntegral S (R ⧸ p) ∧
      ringKrullDim (R ⧸ p) = ringKrullDim S ∧
      ∀ [Nontrivial S] (J : Ideal (R ⧸ p)), J ≠ ⊥ →
        Ideal.comap (algebraMap S (R ⧸ p)) J ≠ ⊥ := by
  have hint : Algebra.IsIntegral S (R ⧸ p) :=
    Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ S p) Ideal.Quotient.mk_surjective
  have hinj : Function.Injective (algebraMap S (R ⧸ p)) :=
    (faithfulSupp_quotient_injective hpS).1
  refine ⟨hint, minPrime_krullDim_eq_of_injective hinj, fun J hJ => ?_⟩
  exact Ideal.IsIntegral.under_ne_bot S hJ

/-- Patched module zero-divisor minimal-prime criterion: for `e : M ≃ₗ[S] (ι → S)` over an
integral domain `S` with `[Algebra.IsIntegral S R]`, every prime `p` of `R` consisting of
zero-divisors on `M` contracts to `⊥` in `S` and belongs to `minimalPrimes R`. -/
theorem freePatch_zeroDiv_mem_minPrimes [IsDomain S] [Algebra.IsIntegral S R]
    {M ι : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
    (e : M ≃ₗ[S] (ι → S)) {p : Ideal R} [p.IsPrime]
    (hzd : ∀ r ∈ p, ∃ m : M, m ≠ 0 ∧ r • m = 0) :
    Ideal.comap (algebraMap S R) p = ⊥ ∧ p ∈ minimalPrimes R := by
  have hpS : Ideal.comap (algebraMap S R) p = ⊥ := (freePatch_comap_prime_zeroDiv_bot e hzd).1
  exact ⟨hpS, minPrime_of_comap_eq_bot hpS⟩

/-- Unconditional Kisin--Thorne support theorem: for `e : M ≃ₗ[S] (ι → S)` over an integral
domain `S` with `[Algebra.IsIntegral S R]`, every minimal prime of `Module.annihilator R M` is
a minimal prime of `R` itself (`(Module.annihilator R M).minimalPrimes ⊆ minimalPrimes R`). -/
theorem freePatch_annMin_sub_minPrimes [IsDomain S] [Algebra.IsIntegral S R]
    {M ι : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
    (e : M ≃ₗ[S] (ι → S)) :
    (Module.annihilator R M).minimalPrimes ⊆ minimalPrimes R := by
  intro p hp
  have hpPrime : p.IsPrime := hp.isPrime
  have hpS : Ideal.comap (algebraMap S R) p = ⊥ := freePatch_comap_minPrime_bot e hp
  exact minPrime_of_comap_eq_bot hpS

end MinimalPrimeCriterion

/-! ### 4. Hecke Support Pairs, Automorphy Loci, and Whole-Component Propagation -/

section ComponentPropagation

/-- A Hecke support pair over `(S, R)` packaging the structural base map `baseHom : S →+* R`,
the automorphic Hecke kernel ideal `autIdeal : Ideal R` (encoding `R ↠ T`), and the patched
module support annihilator `suppAnn : Ideal R`. -/
structure HeckeSuppPair (S R : Type*) [CommRing S] [CommRing R] where
  /-- Structural ring homomorphism from the base ring `S` into the deformation ring `R`. -/
  baseHom : S →+* R
  /-- Automorphic Hecke ideal `I_aut ⊆ R` defining the Hecke quotient `R ⧸ autIdeal`. -/
  autIdeal : Ideal R
  /-- Patched module annihilator or support ideal `J_ann ⊆ R`. -/
  suppAnn : Ideal R

/-- Canonical Hecke quotient projection `R →+* R ⧸ H.autIdeal`. -/
def heckeQuotHom {S R : Type*} [CommRing S] [CommRing R] (H : HeckeSuppPair S R) :
    R →+* R ⧸ H.autIdeal :=
  Ideal.Quotient.mk H.autIdeal

/-- Evaluation of `heckeQuotHom` on `r : R`. -/
@[scoped simp]
theorem heckeQuotHom_apply {S R : Type*} [CommRing S] [CommRing R]
    (H : HeckeSuppPair S R) (r : R) :
    heckeQuotHom H r = Ideal.Quotient.mk H.autIdeal r :=
  rfl

/-- Exact kernel and surjectivity of the Hecke quotient map `heckeQuotHom H`. -/
theorem heckeQuotHom_ker_and_surj {S R : Type*} [CommRing S] [CommRing R]
    (H : HeckeSuppPair S R) :
    RingHom.ker (heckeQuotHom H) = H.autIdeal ∧ Function.Surjective (heckeQuotHom H) :=
  ⟨Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩

/-- Predicate asserting that the patched support annihilator contains `H.autIdeal` (so the
action factors through the Hecke quotient) and contracts trivially to `⊥` along `H.baseHom`. -/
def FhsActsVia {S R : Type*} [CommRing S] [CommRing R] (H : HeckeSuppPair S R) : Prop :=
  H.autIdeal ≤ H.suppAnn ∧ Ideal.comap H.baseHom H.suppAnn = ⊥

/-- Canonical `HeckeSuppPair` attached to an `R`-module `M` over an `S`-algebra `R` and an
automorphic Hecke ideal `I_aut : Ideal R`. -/
def fhsModPair (S : Type*) [CommRing S] {R : Type*} [CommRing R] [Algebra S R]
    (M : Type*) [AddCommGroup M] [Module R M] (I_aut : Ideal R) : HeckeSuppPair S R where
  baseHom := algebraMap S R
  autIdeal := I_aut
  suppAnn := Module.annihilator R M

/-- Whenever `M ≃ₗ[S] (ι → S)` over `[Nonempty ι]` and `I_aut ≤ Module.annihilator R M`,
`fhsModPair S M I_aut` satisfies `FhsActsVia`. -/
theorem fhsActsVia_fhsModPair {S R M ι : Type*} [CommRing S] [CommRing R]
    [Algebra S R] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
    [Nonempty ι] (e : M ≃ₗ[S] (ι → S)) {I_aut : Ideal R}
    (hI : I_aut ≤ Module.annihilator R M) :
    FhsActsVia (fhsModPair S M I_aut) :=
  ⟨hI, freePatch_comap_annihilator_bot e⟩

/-- An automorphy locus packaging a `HeckeSuppPair S R`, a distinguished component prime
`compPrime : Ideal R`, and a classical Galois point ideal `galoisPt : Ideal R`. -/
structure AutomorphyLocus (S R : Type*) [CommRing S] [CommRing R] where
  /-- Underlying Hecke support pair `(baseHom, autIdeal, suppAnn)`. -/
  suppPair : HeckeSuppPair S R
  /-- Irreducible-component minimal prime ideal `p₀ ⊆ R`. -/
  compPrime : Ideal R
  /-- Classical Galois point prime ideal `x ⊆ R` lying on the component. -/
  galoisPt : Ideal R

/-- Predicate asserting that a prime ideal `y` of `R` lies in the automorphic locus
`Spec(R ⧸ H.autIdeal)`, i.e. `y` is prime and `H.autIdeal ≤ y`. -/
def FhsAutomorphicAt {S R : Type*} [CommRing S] [CommRing R]
    (H : HeckeSuppPair S R) (y : Ideal R) : Prop :=
  y.IsPrime ∧ H.autIdeal ≤ y

/-- Whole-component automorphy predicate asserting that every prime ideal `y` on the component
`L.compPrime ≤ y` contains `L.suppPair.autIdeal`. -/
def FhsCompAuto {S R : Type*} [CommRing S] [CommRing R] (L : AutomorphyLocus S R) : Prop :=
  ∀ y : Ideal R, y.IsPrime → L.compPrime ≤ y → L.suppPair.autIdeal ≤ y

/-- Unibranched component-membership predicate at `L.galoisPt`: `L.galoisPt` is prime and
`L.compPrime` is the unique minimal prime of `R` contained in `L.galoisPt`. -/
def FhsUniqueComp {S R : Type*} [CommRing S] [CommRing R] (L : AutomorphyLocus S R) : Prop :=
  L.galoisPt.IsPrime ∧
    L.compPrime ∈ minimalPrimes R ∧
    L.compPrime ≤ L.galoisPt ∧
    ∀ q ∈ minimalPrimes R, q ≤ L.galoisPt → q = L.compPrime

/-- Minimal-prime automorphic inclusion: in an integral `S`-algebra `R`, if
`I_aut ≤ Module.annihilator R M` and `p ∈ (Module.annihilator R M).minimalPrimes` satisfies
`Ideal.comap (algebraMap S R) p = ⊥`, then `p ∈ minimalPrimes R`,
`Module.annihilator R M ≤ p`, and `I_aut ≤ p`. -/
theorem automorphyComp_minPrime_ann {S R M : Type*} [CommRing S] [CommRing R] [Algebra S R]
    [Algebra.IsIntegral S R] [AddCommGroup M] [Module R M] {I_aut p : Ideal R}
    (hI : I_aut ≤ Module.annihilator R M)
    (hp : p ∈ (Module.annihilator R M).minimalPrimes)
    (hpS : Ideal.comap (algebraMap S R) p = ⊥) :
    p ∈ minimalPrimes R ∧ Module.annihilator R M ≤ p ∧ I_aut ≤ p := by
  have hpPrime : p.IsPrime := hp.isPrime
  exact ⟨minPrime_of_comap_eq_bot hpS, hp.le, hI.trans hp.le⟩

/-- Unique-component identification: if `I_aut ≤ J_ann`, `x` contains a unique minimal prime
`p₀ ∈ minimalPrimes R`, and `q ∈ minimalPrimes R` satisfies `J_ann ≤ q` and `q ≤ x`, then
`q = p₀`, `J_ann ≤ p₀`, and `I_aut ≤ p₀`. -/
theorem automorphyComp_unique_eq {R : Type*} [CommRing R] {I_aut J_ann x p₀ q : Ideal R}
    (hIJ : I_aut ≤ J_ann)
    (huniq : ∀ r ∈ minimalPrimes R, r ≤ x → r = p₀)
    (hqMin : q ∈ minimalPrimes R) (hJq : J_ann ≤ q) (hqx : q ≤ x) :
    q = p₀ ∧ J_ann ≤ p₀ ∧ I_aut ≤ p₀ := by
  have hEq : q = p₀ := huniq q hqMin hqx
  have hJp₀ : J_ann ≤ p₀ := hEq ▸ hJq
  exact ⟨hEq, hJp₀, hIJ.trans hJp₀⟩

/-- Abstract whole-component automorphy propagation: if `I_aut ≤ J_ann`, `x` contains a unique
minimal prime `p₀ ∈ minimalPrimes R`, and some minimal-support prime `q ∈ minimalPrimes R`
satisfies `J_ann ≤ q` and `q ≤ x`, then `I_aut ≤ p₀` and every prime `y` on the component
`p₀ ≤ y` satisfies `I_aut ≤ y`. -/
theorem automorphyComp_propagate_unique {R : Type*} [CommRing R] {I_aut J_ann x p₀ : Ideal R}
    (hIJ : I_aut ≤ J_ann)
    (huniq : ∀ r ∈ minimalPrimes R, r ≤ x → r = p₀)
    (hsupp : ∃ q ∈ minimalPrimes R, J_ann ≤ q ∧ q ≤ x) :
    I_aut ≤ p₀ ∧ ∀ y : Ideal R, y.IsPrime → p₀ ≤ y → I_aut ≤ y := by
  obtain ⟨q, hqMin, hJq, hqx⟩ := hsupp
  have hp₀ : I_aut ≤ p₀ := (automorphyComp_unique_eq hIJ huniq hqMin hJq hqx).2.2
  exact ⟨hp₀, fun y _ hp₀y => hp₀.trans hp₀y⟩

/-- Thorne Theorem 6.8 whole-component automorphy propagation for `S`-free patched modules:
over an integral domain `S` and an integral `S`-algebra `R`, let `M` be an `R`-module with
`e : M ≃ₗ[S] (ι → S)` and let `I_aut ≤ Module.annihilator R M`. If a classical prime point `x`
satisfies `Module.annihilator R M ≤ x` and contains a unique minimal prime `p₀ ∈ minimalPrimes R`,
then `Module.annihilator R M ≤ p₀`, `I_aut ≤ p₀`, and `I_aut ≤ y` for every prime `y` on the
irreducible component `p₀ ≤ y`. -/
theorem freePatch_automorphyComp_unique {S R M ι : Type*} [CommRing S] [IsDomain S]
    [CommRing R] [Algebra S R] [Algebra.IsIntegral S R]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
    (e : M ≃ₗ[S] (ι → S)) {I_aut x p₀ : Ideal R} [x.IsPrime]
    (hI : I_aut ≤ Module.annihilator R M) (hx : Module.annihilator R M ≤ x)
    (huniq : ∀ q ∈ minimalPrimes R, q ≤ x → q = p₀) :
    Module.annihilator R M ≤ p₀ ∧
      I_aut ≤ p₀ ∧
      ∀ y : Ideal R, y.IsPrime → p₀ ≤ y → I_aut ≤ y := by
  obtain ⟨q, hqAnnMin, hqx⟩ := Ideal.exists_minimalPrimes_le hx
  have hqMin : q ∈ minimalPrimes R := freePatch_annMin_sub_minPrimes e hqAnnMin
  have hEq := automorphyComp_unique_eq hI huniq hqMin hqAnnMin.le hqx
  exact ⟨hEq.2.1, hEq.2.2, fun y _ hp₀y => hEq.2.2.trans hp₀y⟩

/-- Component propagation for `AutomorphyLocus`: if `L.suppPair.baseHom` is integral,
`FhsUniqueComp L` holds, `L.suppPair.autIdeal ≤ L.suppPair.suppAnn ≤ L.galoisPt`, and every
minimal prime of `L.suppPair.suppAnn` contracts to `⊥` along `L.suppPair.baseHom`, then
`FhsCompAuto L` holds and every prime `y ≥ L.compPrime` satisfies `FhsAutomorphicAt`. -/
theorem fhsCompAuto_of_uniqueComp {S R : Type*} [CommRing S] [CommRing R]
    {L : AutomorphyLocus S R} (hint : L.suppPair.baseHom.IsIntegral)
    (huniq : FhsUniqueComp L) (hIJ : L.suppPair.autIdeal ≤ L.suppPair.suppAnn)
    (hx : L.suppPair.suppAnn ≤ L.galoisPt)
    (hbot : ∀ q ∈ L.suppPair.suppAnn.minimalPrimes, Ideal.comap L.suppPair.baseHom q = ⊥) :
    FhsCompAuto L ∧
      ∀ y : Ideal R, y.IsPrime → L.compPrime ≤ y → FhsAutomorphicAt L.suppPair y := by
  let _ : Algebra S R := L.suppPair.baseHom.toAlgebra
  have hAlgInt : Algebra.IsIntegral S R := ⟨hint⟩
  have hxPrime : L.galoisPt.IsPrime := huniq.1
  obtain ⟨q, hqMinAnn, hqx⟩ := Ideal.exists_minimalPrimes_le hx
  have hqPrime : q.IsPrime := hqMinAnn.isPrime
  have hqBot : Ideal.comap (algebraMap S R) q = ⊥ := hbot q hqMinAnn
  have hqMinR : q ∈ minimalPrimes R := minPrime_of_comap_eq_bot hqBot
  have hqEq : q = L.compPrime := huniq.2.2.2 q hqMinR hqx
  have hAutLe : L.suppPair.autIdeal ≤ L.compPrime := hIJ.trans (hqEq ▸ hqMinAnn.le)
  have hComp : FhsCompAuto L := fun y _ hy => hAutLe.trans hy
  exact ⟨hComp, fun y hyPrime hyLe => ⟨hyPrime, hComp y hyPrime hyLe⟩⟩

/-- Global nilradical inclusion: when every minimal prime of `R` contains `I_aut`, `I_aut` lies
in `nilradical R` and every element of `I_aut` is nilpotent. -/
theorem automorphyComp_le_nilradical {R : Type*} [CommRing R] {I_aut : Ideal R}
    (hall : ∀ p ∈ minimalPrimes R, I_aut ≤ p) :
    I_aut ≤ nilradical R ∧ ∀ r ∈ I_aut, IsNilpotent r := by
  have hle : I_aut ≤ nilradical R := by
    have hsInf : sInf (minimalPrimes R) = nilradical R := Ideal.sInf_minimalPrimes (I := ⊥)
    rw [← hsInf]
    exact le_sInf hall
  exact ⟨hle, fun r hr => mem_nilradical.mp (hle hr)⟩

/-- Irreducible-ring patched automorphy theorem: if `minimalPrimes R` is a subsingleton (for
instance when `Spec R` is irreducible), `e : M ≃ₗ[S] (ι → S)` over `[IsDomain S] [Nonempty ι]`,
`[Algebra.IsIntegral S R]`, and `I_aut ≤ Module.annihilator R M`, then `I_aut ≤ nilradical R`
and every element of `I_aut` is nilpotent. -/
theorem freePatch_irred_le_nilradical {S R M ι : Type*} [CommRing S] [IsDomain S] [Nonempty ι]
    [CommRing R] [Algebra S R] [Algebra.IsIntegral S R]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
    (e : M ≃ₗ[S] (ι → S)) (hirred : (minimalPrimes R).Subsingleton)
    {I_aut : Ideal R} (hI : I_aut ≤ Module.annihilator R M) :
    I_aut ≤ nilradical R ∧ ∀ r ∈ I_aut, IsNilpotent r := by
  obtain ⟨_, ⟨p₀, hp₀Ann⟩⟩ := freePatch_annihilator_ne_top (R := R) e
  have hp₀Min : p₀ ∈ minimalPrimes R := freePatch_annMin_sub_minPrimes e hp₀Ann
  apply automorphyComp_le_nilradical
  intro p hp
  have hEq : p = p₀ := hirred hp hp₀Min
  rw [hEq]
  exact hI.trans hp₀Ann.le

/-- Computable canonical reduced ring isomorphism `R_red ≃+* T_red` between `R ⧸ nilradical R`
and `(R ⧸ I) ⧸ nilradical (R ⧸ I)` whenever `I ≤ nilradical R`. -/
def heckeRedEquiv {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≤ nilradical R) :
    R ⧸ nilradical R ≃+* (R ⧸ I) ⧸ nilradical (R ⧸ I) where
  toFun :=
    Ideal.Quotient.lift (nilradical R)
      ((Ideal.Quotient.mk (nilradical (R ⧸ I))).comp (Ideal.Quotient.mk I))
      (fun r hr => by
        obtain ⟨n, hn⟩ := mem_nilradical.mp hr
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
        exact ⟨n, by rw [← map_pow, hn, map_zero]⟩)
  invFun :=
    Ideal.Quotient.lift (nilradical (R ⧸ I))
      (Ideal.Quotient.lift I (Ideal.Quotient.mk (nilradical R))
        (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (hI hr)))
      (fun u hu => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨n, hn⟩ := mem_nilradical.mp hu
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
        obtain ⟨m, hm⟩ := mem_nilradical.mp (hI hn)
        rw [Ideal.Quotient.lift_mk, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
        exact ⟨n * m, by rw [pow_mul, hm]⟩)
  left_inv x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  right_inv y := by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    rfl
  map_mul' := map_mul _
  map_add' := map_add _

/-- Evaluation of `heckeRedEquiv` on a residue class `Ideal.Quotient.mk (nilradical R) r`. -/
@[scoped simp]
theorem heckeRedEquiv_mk {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≤ nilradical R) (r : R) :
    heckeRedEquiv hI (Ideal.Quotient.mk (nilradical R) r) =
      Ideal.Quotient.mk (nilradical (R ⧸ I)) (Ideal.Quotient.mk I r) :=
  rfl

/-- Over a reduced commutative ring `R`, if every minimal prime of `R` contains `I_aut`, then
`I_aut = ⊥` and `Ideal.Quotient.mk I_aut : R →+* R ⧸ I_aut` is bijective (`R ≃+* T`). -/
theorem heckeQuot_eq_bot_of_isReduced {R : Type*} [CommRing R] [IsReduced R] {I_aut : Ideal R}
    (hall : ∀ p ∈ minimalPrimes R, I_aut ≤ p) :
    I_aut = ⊥ ∧ Function.Bijective (Ideal.Quotient.mk I_aut) := by
  have hle : I_aut ≤ nilradical R := (automorphyComp_le_nilradical hall).1
  rw [nilradical_eq_bot_iff.mpr ‹IsReduced R›] at hle
  have hbot : I_aut = ⊥ := le_bot_iff.mp hle
  have hinj : Function.Injective (Ideal.Quotient.mk I_aut) := by
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker]
    exact hbot
  exact ⟨hbot, hinj, Ideal.Quotient.mk_surjective⟩

end ComponentPropagation

/-! ### 5. Ground Producers for `HeckeSuppPair`, `AutomorphyLocus`, and `heckeRedEquiv` -/

section LocusGroundProducers

private theorem prod_bot_top_mem_minPrimes {K : Type*} [CommRing K] [IsDomain K] :
    Ideal.prod (⊥ : Ideal K) (⊤ : Ideal K) ∈ minimalPrimes (K × K) := by
  have hp : (Ideal.prod (⊥ : Ideal K) (⊤ : Ideal K)).IsPrime := Ideal.isPrime_ideal_prod_top
  refine ⟨⟨hp, bot_le⟩, fun q hq hqp => ?_⟩
  rcases (Ideal.ideal_prod_prime q).mp hq.1 with ⟨p₁, _, rfl⟩ | ⟨p₂, _, rfl⟩
  · exact Ideal.prod_mono bot_le le_rfl
  · exact False.elim (one_ne_zero (Ideal.mem_bot.mp
      (Ideal.mem_comap.mp (hqp (⟨trivial, Ideal.zero_mem p₂⟩ :
        ((1 : K), (0 : K)) ∈ Ideal.prod ⊤ p₂)).1)))

private theorem prod_top_bot_mem_minPrimes {K : Type*} [CommRing K] [IsDomain K] :
    Ideal.prod (⊤ : Ideal K) (⊥ : Ideal K) ∈ minimalPrimes (K × K) := by
  have hp : (Ideal.prod (⊤ : Ideal K) (⊥ : Ideal K)).IsPrime := Ideal.isPrime_ideal_prod_top'
  refine ⟨⟨hp, bot_le⟩, fun q hq hqp => ?_⟩
  rcases (Ideal.ideal_prod_prime q).mp hq.1 with ⟨p₁, _, rfl⟩ | ⟨p₂, _, rfl⟩
  · exact False.elim (one_ne_zero (Ideal.mem_bot.mp
      (Ideal.mem_comap.mp (hqp (⟨Ideal.zero_mem p₁, trivial⟩ :
        ((0 : K), (1 : K)) ∈ Ideal.prod p₁ ⊤)).2)))
  · exact Ideal.prod_mono le_rfl bot_le

/-- Ground producer 1 for `HeckeSuppPair`: first-projection pair over `(ℚ, ℚ × ℚ)`. -/
def fhsPairLeft : HeckeSuppPair ℚ (ℚ × ℚ) where
  baseHom := RingHom.prod (RingHom.id ℚ) (RingHom.id ℚ)
  autIdeal := Ideal.prod ⊥ ⊤
  suppAnn := Ideal.prod ⊥ ⊤

/-- Companion ground theorem for `fhsPairLeft` exercising all fields and `heckeQuotHom`. -/
theorem fhsPairLeft_props :
    fhsPairLeft.baseHom 5 = (5, 5) ∧
      FhsActsVia fhsPairLeft ∧
      heckeQuotHom fhsPairLeft (0, 1) = 0 ∧
      heckeQuotHom fhsPairLeft (1, 0) ≠ 0 := by
  refine ⟨rfl, ⟨le_rfl, (Submodule.eq_bot_iff _).mpr fun q hq =>
    Ideal.mem_bot.mp (Ideal.mem_comap.mp (Ideal.mem_comap.mp hq).1)⟩, ?_, ?_⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨Ideal.zero_mem ⊥, trivial⟩
  · exact fun h => one_ne_zero (Ideal.mem_bot.mp
      (Ideal.mem_comap.mp (Ideal.Quotient.eq_zero_iff_mem.mp h).1))

/-- Ground producer for `FhsZeroDiv` on `ℚ × ℚ` acting on itself. -/
theorem fhsZeroDiv_fhsPairLeft :
    FhsZeroDiv (ℚ × ℚ) (ℚ × ℚ) fhsPairLeft.suppAnn := by
  refine fun r hr => ⟨(1, 0), fun h0 => one_ne_zero (congrArg Prod.fst h0), ?_⟩
  have hr1 : r.1 = 0 := Ideal.mem_bot.mp (Ideal.mem_comap.mp hr.1)
  ext
  · simp [hr1]
  · simp

/-- Ground producer 2 for `HeckeSuppPair`: arithmetic Hecke pair over `(ℤ, ℤ × ℤ)`. -/
def fhsPairInt : HeckeSuppPair ℤ (ℤ × ℤ) where
  baseHom := RingHom.prod (RingHom.id ℤ) (RingHom.id ℤ)
  autIdeal := Ideal.prod ⊥ ⊤
  suppAnn := Ideal.prod ⊥ ⊤

/-- Companion ground theorem for `fhsPairInt` exercising all fields and `heckeQuotHom`. -/
theorem fhsPairInt_props :
    fhsPairInt.baseHom (-4) = (-4, -4) ∧
      fhsPairInt.autIdeal = fhsPairInt.suppAnn ∧
      FhsActsVia fhsPairInt ∧
      heckeQuotHom fhsPairInt (0, 7) = 0 := by
  refine ⟨rfl, rfl, ⟨le_rfl, (Submodule.eq_bot_iff _).mpr fun n hn =>
    Ideal.mem_bot.mp (Ideal.mem_comap.mp (Ideal.mem_comap.mp hn).1)⟩,
    Ideal.Quotient.eq_zero_iff_mem.mpr ⟨Ideal.zero_mem ⊥, trivial⟩⟩

/-- Ground producer 1 for `AutomorphyLocus`: generic-point locus over `(ℚ, ℚ × ℚ)`. -/
def fhsLocusRat : AutomorphyLocus ℚ (ℚ × ℚ) where
  suppPair := fhsPairLeft
  compPrime := Ideal.prod ⊥ ⊤
  galoisPt := Ideal.prod ⊥ ⊤

/-- Companion ground theorem for `fhsLocusRat` establishing `FhsUniqueComp` and `FhsCompAuto`. -/
theorem fhsLocusRat_props :
    fhsLocusRat.suppPair = fhsPairLeft ∧
      FhsUniqueComp fhsLocusRat ∧
      FhsCompAuto fhsLocusRat ∧
      FhsAutomorphicAt fhsPairLeft fhsLocusRat.galoisPt := by
  have hpPrime : fhsLocusRat.galoisPt.IsPrime := Ideal.isPrime_ideal_prod_top
  have hMin : fhsLocusRat.compPrime ∈ minimalPrimes (ℚ × ℚ) := prod_bot_top_mem_minPrimes
  refine ⟨rfl, ⟨hpPrime, hMin, le_rfl, fun q hq hqLe =>
    le_antisymm hqLe (hMin.2 ⟨hq.1.1, bot_le⟩ hqLe)⟩, fun _ _ hy => hy, hpPrime, le_rfl⟩

/-- Ground producer 2 for `AutomorphyLocus`: height-one specialization locus over `(ℤ, ℤ × ℤ)`
at `7ℤ × ℤ` strictly above `{0} × ℤ`. -/
def fhsLocusInt : AutomorphyLocus ℤ (ℤ × ℤ) where
  suppPair := fhsPairInt
  compPrime := Ideal.prod ⊥ ⊤
  galoisPt := Ideal.prod (Ideal.span {(7 : ℤ)}) ⊤

/-- Companion ground theorem for `fhsLocusInt` verifying strict specialization and propagation. -/
theorem fhsLocusInt_props :
    fhsLocusInt.suppPair = fhsPairInt ∧
      fhsLocusInt.compPrime < fhsLocusInt.galoisPt ∧
      FhsUniqueComp fhsLocusInt ∧
      FhsCompAuto fhsLocusInt := by
  have h7Prime : (Ideal.span {(7 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (7 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 7))
  have hxPrime : fhsLocusInt.galoisPt.IsPrime := Ideal.isPrime_ideal_prod_top
  have hlt : fhsLocusInt.compPrime < fhsLocusInt.galoisPt := by
    refine lt_of_le_of_ne (Ideal.prod_mono bot_le le_rfl) fun hEq => ?_
    have hmem : ((7 : ℤ), (0 : ℤ)) ∈ fhsLocusInt.compPrime :=
      hEq ▸ ⟨Ideal.mem_span_singleton_self 7, trivial⟩
    have h70 : (7 : ℤ) = 0 := Ideal.mem_bot.mp (Ideal.mem_comap.mp hmem.1)
    norm_num at h70
  have hUniq : FhsUniqueComp fhsLocusInt := by
    refine ⟨hxPrime, prod_bot_top_mem_minPrimes, hlt.le, fun q hq hqLe => ?_⟩
    rcases (Ideal.ideal_prod_prime q).mp hq.1.1 with ⟨p₁, _, rfl⟩ | ⟨p₂, _, rfl⟩
    · have hLe : Ideal.prod p₁ (⊤ : Ideal ℤ) ≤ Ideal.prod (⊥ : Ideal ℤ) ⊤ :=
        hq.2 ⟨Ideal.isPrime_ideal_prod_top, bot_le⟩ (Ideal.prod_mono bot_le le_rfl)
      have hp₁Bot : p₁ = ⊥ := le_bot_iff.mp fun a ha =>
        Ideal.mem_comap.mp (hLe (⟨ha, trivial⟩ : (a, (0 : ℤ)) ∈ Ideal.prod p₁ ⊤)).1
      rw [hp₁Bot]
      rfl
    · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
        (Ideal.mem_comap.mp (hqLe (⟨trivial, Ideal.zero_mem p₂⟩ :
          ((1 : ℤ), (0 : ℤ)) ∈ Ideal.prod ⊤ p₂)).1)
      change (1 : ℤ) = 7 * k at hk
      omega
  exact ⟨rfl, hlt, hUniq, fun _ _ hy => hy⟩

/-- Non-reduced witness for `heckeRedEquiv` on `ZMod 9` with nonzero nilpotent ideal `(3)`. -/
theorem fhsNilNine_redEquiv :
    Ideal.span {(3 : ZMod 9)} ≠ (⊥ : Ideal (ZMod 9)) ∧
      ∃ hI : Ideal.span {(3 : ZMod 9)} ≤ nilradical (ZMod 9),
        heckeRedEquiv hI (Ideal.Quotient.mk (nilradical (ZMod 9)) 3) = 0 ∧
        heckeRedEquiv hI (Ideal.Quotient.mk (nilradical (ZMod 9)) 1) = 1 := by
  have hne : Ideal.span {(3 : ZMod 9)} ≠ (⊥ : Ideal (ZMod 9)) := fun hbot => by
    have hmem : ((3 : ℕ) : ZMod 9) = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self (3 : ZMod 9))
    have hdiv : 9 ∣ 3 := (ZMod.natCast_eq_zero_iff 3 9).mp hmem
    omega
  have hsq : (3 : ZMod 9) ^ 2 = 0 := by
    change ((9 : ℕ) : ZMod 9) = 0
    exact ZMod.natCast_self 9
  have hle : Ideal.span {(3 : ZMod 9)} ≤ nilradical (ZMod 9) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem_nilradical.mpr ⟨2, hsq⟩))
  refine ⟨hne, hle, ?_, rfl⟩
  rw [heckeRedEquiv_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self 3),
    map_zero]

end LocusGroundProducers

/-! ### 6. Sharpness and Obstruction Theorems -/

section SharpnessObstructions

/-- Explicit `ℚ`-linear equivalence between `(ℚ[X] ⧸ (X)) × (ℚ[X] ⧸ (X))` and `Fin 2 → ℚ`. -/
noncomputable def fhsPolyEquiv :
    ((Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) ×
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun u i :=
    Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial ℚ)})
      (Polynomial.evalRingHom (0 : ℚ))
      (fun f hf => by
        obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
        rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_X, zero_mul])
      (if i = 0 then u.1 else u.2)
  map_add' u v := by
    ext i
    fin_cases i
    · exact map_add _ u.1 v.1
    · exact map_add _ u.2 v.2
  map_smul' c u := by
    rcases u with ⟨u₁, u₂⟩
    obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective u₁
    obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective u₂
    ext i
    fin_cases i
    · change Polynomial.eval 0 (c • f₁) = c * Polynomial.eval 0 f₁
      rw [Polynomial.eval_smul, smul_eq_mul]
    · change Polynomial.eval 0 (c • f₂) = c * Polynomial.eval 0 f₂
      rw [Polynomial.eval_smul, smul_eq_mul]
  invFun w :=
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ)}) (Polynomial.C (w 0)),
     Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ)}) (Polynomial.C (w 1)))
  left_inv u := by
    rcases u with ⟨u₁, u₂⟩
    obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective u₁
    obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective u₂
    have hX : (Polynomial.X : Polynomial ℚ) = Polynomial.X - Polynomial.C 0 := by simp
    have hpoly (f : Polynomial ℚ) :
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ)})
            (Polynomial.C (Polynomial.eval 0 f)) =
          Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ)}) f := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hX, Polynomial.dvd_iff_isRoot]
      change Polynomial.eval 0 (Polynomial.C (Polynomial.eval 0 f) - f) = 0
      rw [Polynomial.eval_sub, Polynomial.eval_C, sub_self]
    exact Prod.ext (hpoly f₁) (hpoly f₂)
  right_inv w := by
    ext i
    fin_cases i
    · exact Polynomial.eval_C
    · exact Polynomial.eval_C

/-- Companion evaluation theorem for `fhsPolyEquiv`. -/
theorem fhsPolyEquiv_apply_one :
    fhsPolyEquiv (1, 0) 0 = 1 ∧ fhsPolyEquiv (1, 0) 1 = 0 :=
  ⟨Polynomial.eval_one, Polynomial.eval_zero⟩

/-- Sharpness Obstruction 1a: the `ℚ`-free rank-`2` `ℚ[X]`-module `(ℚ[X] ⧸ (X))²` has prime
annihilator `(X)` contracting to `⊥` in `ℚ`. -/
theorem fhsDimExcess_ann_and_comap :
    Module.annihilator (Polynomial ℚ)
        ((Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) ×
          (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})) =
      Ideal.span {(Polynomial.X : Polynomial ℚ)} ∧
      Ideal.comap (algebraMap ℚ (Polynomial ℚ))
        (Ideal.span {(Polynomial.X : Polynomial ℚ)}) = ⊥ ∧
      (Ideal.span {(Polynomial.X : Polynomial ℚ)}).IsPrime := by
  have hann : Module.annihilator (Polynomial ℚ)
      ((Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) ×
        (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})) =
      Ideal.span {(Polynomial.X : Polynomial ℚ)} := by
    rw [Module.annihilator_prod, Ideal.annihilator_quotient, inf_idem]
  have hX : (Polynomial.X : Polynomial ℚ) = Polynomial.X - Polynomial.C 0 := by simp
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) =
      Ideal.span {(Polynomial.X : Polynomial ℚ)} := by
    ext f
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      hX, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  have hprime : (Ideal.span {(Polynomial.X : Polynomial ℚ)}).IsPrime :=
    hker ▸ RingHom.ker_isPrime (Polynomial.evalRingHom (0 : ℚ))
  exact ⟨hann, hann ▸ freePatch_comap_annihilator_bot fhsPolyEquiv, hprime⟩

/-- Sharpness Obstruction 1b: in `ℚ[X]`, `(⊥ : Ideal ℚ[X]) < (X)`, `(X) ∉ minimalPrimes ℚ[X]`,
and `¬ Algebra.IsIntegral ℚ ℚ[X]`. -/
theorem fhsDimExcess_not_minPrime :
    (⊥ : Ideal (Polynomial ℚ)) < Ideal.span {(Polynomial.X : Polynomial ℚ)} ∧
      Ideal.span {(Polynomial.X : Polynomial ℚ)} ∉ minimalPrimes (Polynomial ℚ) ∧
      ¬ Algebra.IsIntegral ℚ (Polynomial ℚ) := by
  have hlt : (⊥ : Ideal (Polynomial ℚ)) < Ideal.span {(Polynomial.X : Polynomial ℚ)} :=
    lt_of_le_of_ne bot_le fun hEq => Polynomial.X_ne_zero (Ideal.mem_bot.mp
      (hEq ▸ Ideal.mem_span_singleton_self (Polynomial.X : Polynomial ℚ)))
  have hnotMin : Ideal.span {(Polynomial.X : Polynomial ℚ)} ∉ minimalPrimes (Polynomial ℚ) := by
    intro hMin
    have hBotP : (⊥ : Ideal (Polynomial ℚ)).IsPrime := ⟨bot_ne_top, fun {a b} hab => by
      rcases mul_eq_zero.mp (Ideal.mem_bot.mp hab) with ha | hb
      · exact Or.inl (Ideal.mem_bot.mpr ha)
      · exact Or.inr (Ideal.mem_bot.mpr hb)⟩
    exact (not_le_of_gt hlt) (hMin.2 ⟨hBotP, bot_le⟩ bot_le)
  have hnotInt : ¬ Algebra.IsIntegral ℚ (Polynomial ℚ) := fun hInt => by
    have hp : (Ideal.span {(Polynomial.X : Polynomial ℚ)}).IsPrime :=
      fhsDimExcess_ann_and_comap.2.2
    exact hnotMin (minPrime_of_comap_eq_bot fhsDimExcess_ann_and_comap.2.1)
  exact ⟨hlt, hnotMin, hnotInt⟩

/-- Sharpness Obstruction 2a: `ℚ × ℚ` has two distinct minimal primes `{0} × ℚ` and `ℚ × {0}`. -/
theorem fhsProdDisjoint_minPrimes :
    Ideal.prod (⊥ : Ideal ℚ) (⊤ : Ideal ℚ) ∈ minimalPrimes (ℚ × ℚ) ∧
      Ideal.prod (⊤ : Ideal ℚ) (⊥ : Ideal ℚ) ∈ minimalPrimes (ℚ × ℚ) ∧
      Ideal.prod (⊥ : Ideal ℚ) (⊤ : Ideal ℚ) ≠ Ideal.prod (⊤ : Ideal ℚ) (⊥ : Ideal ℚ) := by
  refine ⟨prod_bot_top_mem_minPrimes, prod_top_bot_mem_minPrimes, fun hEq => ?_⟩
  have hm : ((0 : ℚ), (1 : ℚ)) ∈ Ideal.prod (⊥ : Ideal ℚ) (⊤ : Ideal ℚ) :=
    ⟨Ideal.zero_mem ⊥, trivial⟩
  rw [hEq] at hm
  exact one_ne_zero (Ideal.mem_bot.mp (Ideal.mem_comap.mp hm.2))

/-- Sharpness Obstruction 2b: in `ℚ × ℚ`, `I_aut = {0} × ℚ` fails both `I_aut ≤ ℚ × {0}` and
`I_aut ≤ nilradical (ℚ × ℚ)`. -/
theorem fhsProdDisjoint_not_propagate :
    ¬ (Ideal.prod (⊥ : Ideal ℚ) (⊤ : Ideal ℚ) ≤ Ideal.prod (⊤ : Ideal ℚ) (⊥ : Ideal ℚ)) ∧
      ¬ (Ideal.prod (⊥ : Ideal ℚ) (⊤ : Ideal ℚ) ≤ nilradical (ℚ × ℚ)) := by
  refine ⟨fun hle => one_ne_zero (Ideal.mem_bot.mp
    (Ideal.mem_comap.mp (hle (⟨Ideal.zero_mem ⊥, trivial⟩ :
      ((0 : ℚ), (1 : ℚ)) ∈ Ideal.prod ⊥ ⊤)).2)), fun hnil => ?_⟩
  rw [nilradical_eq_zero, Ideal.zero_eq_bot] at hnil
  exact one_ne_zero (congrArg Prod.snd (Ideal.mem_bot.mp
    (hnil (⟨Ideal.zero_mem ⊥, trivial⟩ : ((0 : ℚ), (1 : ℚ)) ∈ Ideal.prod ⊥ ⊤))))

/-- Sharpness Obstruction 3a: over `S = R = ℤ`, the torsion module `ℤ ⧸ (5)` has annihilator
`(5)` contracting nontrivially to `(5) ≠ ⊥`. -/
theorem fhsTorsionFive_comap_ne_bot :
    Module.annihilator ℤ (ℤ ⧸ Ideal.span {(5 : ℤ)}) = Ideal.span {(5 : ℤ)} ∧
      Ideal.comap (algebraMap ℤ ℤ) (Module.annihilator ℤ (ℤ ⧸ Ideal.span {(5 : ℤ)})) ≠ ⊥ := by
  have hann : Module.annihilator ℤ (ℤ ⧸ Ideal.span {(5 : ℤ)}) = Ideal.span {(5 : ℤ)} :=
    Ideal.annihilator_quotient
  refine ⟨hann, ?_⟩
  rw [hann]
  change Ideal.comap (RingHom.id ℤ) (Ideal.span {(5 : ℤ)}) ≠ ⊥
  rw [Ideal.comap_id]
  intro hbot
  have h5 : (5 : ℤ) = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self 5)
  norm_num at h5

/-- Sharpness Obstruction 3b: over `ℤ`, `(5)` is maximal rather than minimal, and `ℤ ⧸ (5)`
is not isomorphic to `ι → ℤ` for any nonempty `ι`. -/
theorem fhsTorsionFive_not_minPrime :
    (Ideal.span {(5 : ℤ)}).IsMaximal ∧
      (⊥ : Ideal ℤ) ∈ minimalPrimes ℤ ∧
      Ideal.span {(5 : ℤ)} ∉ minimalPrimes ℤ ∧
      ∀ (ι : Type) [Nonempty ι], IsEmpty ((ℤ ⧸ Ideal.span {(5 : ℤ)}) ≃ₗ[ℤ] (ι → ℤ)) := by
  have hMax : (Ideal.span {(5 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 5)).irreducible
  have hBotMin : (⊥ : Ideal ℤ) ∈ minimalPrimes ℤ :=
    IsDomain.minimalPrimes_eq_singleton_bot ℤ ▸ Set.mem_singleton ⊥
  have hNotMin : Ideal.span {(5 : ℤ)} ∉ minimalPrimes ℤ := fun hMin => by
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hMin
    have h5 : (5 : ℤ) = 0 := Ideal.mem_bot.mp (hMin ▸ Ideal.mem_span_singleton_self 5)
    norm_num at h5
  refine ⟨hMax, hBotMin, hNotMin, fun ι _ => ⟨fun e => ?_⟩⟩
  have hbot : Ideal.span {(5 : ℤ)} = ⊥ :=
    fhsTorsionFive_comap_ne_bot.1.symm.trans (freePatch_base_annihilator_bot e)
  exact hNotMin (hbot ▸ hBotMin)

/-- Arithmetic nodal crossing subring `{(a, b) ∈ ℤ × ℤ : 7 ∣ a - b}`. -/
def fhsNodalRing : Subring (ℤ × ℤ) where
  carrier := { x : ℤ × ℤ | (7 : ℤ) ∣ (x.1 - x.2) }
  mul_mem' {x y} hx hy := by
    change (7 : ℤ) ∣ (x.1 * y.1 - x.2 * y.2)
    have h : x.1 * y.1 - x.2 * y.2 = (x.1 - x.2) * y.1 + x.2 * (y.1 - y.2) := by ring
    exact h ▸ dvd_add (dvd_mul_of_dvd_left hx y.1) (dvd_mul_of_dvd_right hy x.2)
  one_mem' := ⟨0, by norm_num⟩
  add_mem' {x y} hx hy := by
    change (7 : ℤ) ∣ ((x.1 + y.1) - (x.2 + y.2))
    have h : (x.1 + y.1) - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) := by ring
    exact h ▸ dvd_add hx hy
  zero_mem' := ⟨0, by norm_num⟩
  neg_mem' {x} hx := by
    change (7 : ℤ) ∣ (-x.1 - -x.2)
    have h : -x.1 - -x.2 = -(x.1 - x.2) := by ring
    exact h ▸ dvd_neg.mpr hx

/-- First-branch minimal prime `{u ∈ fhsNodalRing : u.1.1 = 0}` of `fhsNodalRing`. -/
def fhsNodalLeft : Ideal fhsNodalRing :=
  RingHom.ker ((RingHom.fst ℤ ℤ).comp fhsNodalRing.subtype)

/-- Second-branch minimal prime `{u ∈ fhsNodalRing : u.1.2 = 0}` of `fhsNodalRing`. -/
def fhsNodalRight : Ideal fhsNodalRing :=
  RingHom.ker ((RingHom.snd ℤ ℤ).comp fhsNodalRing.subtype)

/-- Singular nodal crossing prime `{u ∈ fhsNodalRing : (u.1.1 : ZMod 7) = 0}` above `7`. -/
def fhsNodalCross : Ideal fhsNodalRing :=
  RingHom.ker ((Int.castRingHom (ZMod 7)).comp ((RingHom.fst ℤ ℤ).comp fhsNodalRing.subtype))

/-- Sharpness Obstruction 4a: `fhsNodalRing` is integral over `ℤ` with two distinct minimal
primes `fhsNodalLeft` and `fhsNodalRight`. -/
theorem fhsNodal_minPrimes_and_cross :
    Algebra.IsIntegral ℤ fhsNodalRing ∧
      fhsNodalLeft ∈ minimalPrimes fhsNodalRing ∧
      fhsNodalRight ∈ minimalPrimes fhsNodalRing ∧
      fhsNodalLeft ≠ fhsNodalRight := by
  have hint : Algebra.IsIntegral ℤ fhsNodalRing := ⟨fun u => by
    refine ⟨(Polynomial.X - Polynomial.C u.1.1) * (Polynomial.X - Polynomial.C u.1.2),
      (Polynomial.monic_X_sub_C u.1.1).mul (Polynomial.monic_X_sub_C u.1.2), ?_⟩
    rw [← Polynomial.aeval_def, map_mul, map_sub, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_C]
    apply Subtype.ext
    ext
    · change (u.1.1 - u.1.1) * (u.1.1 - u.1.2) = 0
      ring
    · change (u.1.2 - u.1.1) * (u.1.2 - u.1.2) = 0
      ring⟩
  have hpL : fhsNodalLeft.IsPrime := RingHom.ker_isPrime _
  have hpR : fhsNodalRight.IsPrime := RingHom.ker_isPrime _
  have hbotL : Ideal.comap (algebraMap ℤ fhsNodalRing) fhsNodalLeft = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ hn => hn
  have hbotR : Ideal.comap (algebraMap ℤ fhsNodalRing) fhsNodalRight = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ hn => hn
  have hNe : fhsNodalLeft ≠ fhsNodalRight := fun hEq => by
    have hwR : (⟨(0, 7), ⟨-1, by ring⟩⟩ : fhsNodalRing) ∈ fhsNodalRight := hEq ▸ rfl
    change (7 : ℤ) = 0 at hwR
    norm_num at hwR
  exact ⟨hint, minPrime_of_comap_eq_bot hbotL, minPrime_of_comap_eq_bot hbotR, hNe⟩

/-- Sharpness Obstruction 4b: `fhsNodalCross` is prime and contains both `fhsNodalLeft` and
`fhsNodalRight`, while `¬ (fhsNodalLeft ≤ fhsNodalRight)`. -/
theorem fhsNodal_crossing_obstruction :
    fhsNodalCross.IsPrime ∧
      fhsNodalLeft ≤ fhsNodalCross ∧
      fhsNodalRight ≤ fhsNodalCross ∧
      ¬ (fhsNodalLeft ≤ fhsNodalRight) := by
  have hPrimeCross : fhsNodalCross.IsPrime := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact RingHom.ker_isPrime _
  have hLeftLe : fhsNodalLeft ≤ fhsNodalCross := fun u hu => by
    rw [fhsNodalLeft, RingHom.mem_ker] at hu
    rw [fhsNodalCross, RingHom.mem_ker, RingHom.comp_apply, hu, map_zero]
  have hRightLe : fhsNodalRight ≤ fhsNodalCross := fun u hu => by
    have hu2 : u.1.2 = 0 := hu
    obtain ⟨k, hk⟩ := u.2
    have hu1 : u.1.1 = 7 * k := by omega
    have h70 : ((7 : ℤ) : ZMod 7) = 0 := by
      simpa using (ZMod.natCast_self 7)
    change ((u.1.1 : ℤ) : ZMod 7) = 0
    rw [hu1, Int.cast_mul, h70, zero_mul]
  have hNotLe : ¬ (fhsNodalLeft ≤ fhsNodalRight) := fun hle => by
    have hwR : (⟨(0, 7), ⟨-1, by ring⟩⟩ : fhsNodalRing) ∈ fhsNodalRight := hle rfl
    change (7 : ℤ) = 0 at hwR
    norm_num at hwR
  exact ⟨hPrimeCross, hLeftLe, hRightLe, hNotLe⟩

end SharpnessObstructions

end NumberTheory.GaloisDeformation.FaithfulHeckeSupp
