module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Level Cantor–Pigeonhole Diagonalization and Inverse-Limit Matrix Modules

This module develops elementary algebraic and combinatorial tools motivated by finite-level
Taylor–Wiles–Kisin patching over an arbitrary finite basis index type `ι`. (Despite the legacy
module name `UltraprodPatchLim`, the extraction mechanism here is Cantor–pigeonhole
diagonalization and projective limits rather than ultraproducts.)

1. Cofinal infinite-fiber pigeonhole stabilization over finite state types (`[Finite X]`) and
   diagonal extraction of coherent projective sequences across towers `(X : ℕ → Type*)` with
   `[∀ k, Finite (X k)]`.
2. Truncated matrix-action steps (`PatchTruncStep`, and the strengthened `CompatiblePatchTruncStep`
   enforcing `S`-algebra compatibility `actHom (algMap s) = Matrix.diagonal (fun _ ↦ s)`),
   commuting `S`-linear actions on `ι → S` (`patchTruncLin`, `patchTruncLinHom`), trace and
   determinant compatibility, and augmentation specialization (`diamondQuotVec`, `diamondQuotAct`).
   A separate arithmetic bookkeeping structure (`TaylorWilesCount`) records elementary `ℕ`/`ℤ`
   parameter-counting identities motivated by patching numerology (without formalizing Krull
   dimension).
3. Projective-limit subrings (`projLimRing`), level projections (`projEval`), surjectivity under
   surjective transition homomorphisms (`projEval_surjective`), compatible inverse-limit matrix
   representations (`patchedLimAct`, `patchedLimLin`), free basis and rank identifications
   (`patchedLimBasis`, `patchedRankEquiv`), base-level recovery at level `0`, and tower morphisms
   (`ProjectivePatchSeq`, `seqTruncStep`, `seqAlgLim`).
4. Concrete rank-3 and rank-2 dual-number matrix examples over `ZMod 9`, `ℤ`, `ZMod (3 ^ (k + 1))`,
   and `ZMod (5 ^ (k + 1))`, together with sharpness counterexamples when finiteness, transition
   surjectivity, parameter equality, or off-diagonal action is dropped.

## Main declarations

* `exists_infinite_patch_fiber`, `exists_infinite_univ_patch_fiber`,
  `exists_strictMono_const_patch`, `exists_strictMono_univ_const_patch`,
  `exists_proj_patch_subseq_on`, `exists_diagonal_proj_patch_seq`, `proj_patch_coherent_of_tail`.
* `PatchTruncStep`, `CompatiblePatchTruncStep`, `patchTruncLin`, `patchTruncLinHom`,
  `patchTruncOrbit`, `diamondQuotVec`, `diamondQuotAct`, `diamondQuotVec_patchTruncLin`,
  `diamondQuotVec_eq_zero_iff`, `diamondQuotVec_surjective`,
  `CompatiblePatchTruncStep.patchTruncLin_algMap`,
  `CompatiblePatchTruncStep.diamondQuotAct_ker_eq_zero`,
  `augHom_trace_patchTrunc`, `augHom_det_patchTrunc`.
* `TaylorWilesCount`, `twLocDim`, `twRingDim`, `twDefDim`, `twFramedDim`, `twSplitVars`,
  `twBalance_additive`, `twBalance_int`, `twFramedBalance_int`.
* `projLimRing`, `mkProjLim`, `projEval`, `stepToZero`, `projEval_surjective`, `patchedLimAct`,
  `patchedLimLin`, `patchedLimBasis`, `patchedRankEquiv`, `projEval_patchedLimAct_mulVec`,
  `patchedLim_base_mod_surjective`, `ProjectivePatchSeq`, `seqTruncStep`, `seqAlgLim`.
* `nilpotentDualAct`, `unipThreeMat`, `shearTwoMat`, `dualRingMap`, `uplStepThree`, `uplStepTwo`,
  `twCountThree`, `twCountDeficit`, `uplTowerThree`, `uplTowerFive`,
  `infinite_state_pigeonhole_fails`, `projLimAdd_mulTwo_eq_zero`,
  `not_surjective_projEval_doubleTangent`, `twBalance_fails_of_var_deficit`,
  `not_surjective_orbit_of_diag_act`.

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. 108 (2008), 1–181,
  Section 3.4.4.
* M. Kisin, *Moduli of finite flat group schemes, and modularity*, Ann. of Math. (2) 170 (2009),
  1085–1180, Section 2.2.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu 11 (2012), 855–920, Proposition 6.7.
-/

@[expose] public section

open Matrix

namespace NumberTheory.GaloisDeformation.UltraprodPatchLim

/-! ### 1. Cofinal Pigeonhole Stabilization and Diagonal Projective Subsequence Extraction -/

section PigeonholeStabilization

/-- Single-level infinite-fiber pigeonhole stabilization: for any sequence `α : ℕ → X` into a
finite patching state type `X` and any infinite index set `I ⊆ ℕ`, there exist an infinite subset
`J ⊆ I` and a state `x₀ : X` on which `α` is constant. -/
theorem exists_infinite_patch_fiber {X : Type*} [Finite X] (α : ℕ → X) {I : Set ℕ}
    (hI : I.Infinite) :
    ∃ (J : Set ℕ) (x₀ : X), J ⊆ I ∧ J.Infinite ∧ ∀ n ∈ J, α n = x₀ := by
  have hI_sub : Infinite I := hI.to_subtype
  let f : I → X := fun n ↦ α n.1
  obtain ⟨x₀, hx₀⟩ := Finite.exists_infinite_fiber f
  refine ⟨Subtype.val '' (f ⁻¹' {x₀}), x₀, ?_, ?_, ?_⟩
  · rintro n ⟨m, -, rfl⟩
    exact m.2
  · have hset_inf : (f ⁻¹' {x₀}).Infinite := Set.infinite_coe_iff.mp hx₀
    exact hset_inf.image Subtype.val_injective.injOn
  · rintro n ⟨m, hm, rfl⟩
    exact hm

/-- Unrestricted single-level pigeonhole stabilization on `ℕ` into a finite state type `X`. -/
theorem exists_infinite_univ_patch_fiber {X : Type*} [Finite X] (α : ℕ → X) :
    ∃ (J : Set ℕ) (x₀ : X), J.Infinite ∧ ∀ n ∈ J, α n = x₀ := by
  obtain ⟨J, x₀, -, hJ, hconst⟩ := exists_infinite_patch_fiber α Set.infinite_univ
  exact ⟨J, x₀, hJ, hconst⟩

/-- Strictly increasing subsequence extraction stabilizing a sequence `α : ℕ → X` inside a given
infinite index set `I ⊆ ℕ`. -/
theorem exists_strictMono_const_patch {X : Type*} [Finite X] (α : ℕ → X) {I : Set ℕ}
    (hI : I.Infinite) :
    ∃ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧ (∀ k, φ k ∈ I) ∧ ∀ k, α (φ k) = x₀ := by
  classical
  obtain ⟨J, x₀, hJI, hJinf, hconst⟩ := exists_infinite_patch_fiber α hI
  have hJ_sub : Infinite J := hJinf.to_subtype
  let emb : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet J
  have hmemJ : ∀ k, emb k ∈ J := by
    intro k
    rw [← Nat.orderEmbeddingOfSet_range J]
    exact Set.mem_range_self k
  exact ⟨emb, x₀, emb.strictMono, fun k ↦ hJI (hmemJ k), fun k ↦ hconst (emb k) (hmemJ k)⟩

/-- Unrestricted strictly increasing subsequence extraction stabilizing `α : ℕ → X`. -/
theorem exists_strictMono_univ_const_patch {X : Type*} [Finite X] (α : ℕ → X) :
    ∃ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧ ∀ k, α (φ k) = x₀ := by
  obtain ⟨φ, x₀, hmono, -, hconst⟩ := exists_strictMono_const_patch α Set.infinite_univ
  exact ⟨φ, x₀, hmono, hconst⟩

private theorem nested_chain_subset {C : ℕ → Set ℕ} (hstep : ∀ k, C (k + 1) ⊆ C k) :
    ∀ {k m : ℕ}, k ≤ m → C m ⊆ C k := by
  intro k m hkm
  induction hkm with
  | refl => exact fun _ hx ↦ hx
  | @step j _ ih => exact fun _ hx ↦ ih (hstep j hx)

/-- Multi-level diagonal Cantor–pigeonhole subsequence extraction across a tower of finite Artinian
patching state types `(X : ℕ → Type*) [∀ k, Finite (X k)]` equipped with transition projections
`proj : ∀ k, X (k + 1) → X k` and compatible raw approximations `stateAt : ∀ k, ℕ → X k`. -/
theorem exists_proj_patch_subseq_on (X : ℕ → Type*) [∀ k, Finite (X k)]
    (proj : ∀ k, X (k + 1) → X k) (stateAt : ∀ k, ℕ → X k)
    (hcomp : ∀ k n, proj k (stateAt (k + 1) n) = stateAt k n)
    {I : Set ℕ} (hI : I.Infinite) :
    ∃ (φ : ℕ → ℕ) (x : ∀ k, X k),
      StrictMono φ ∧ (∀ m, φ m ∈ I) ∧ (∀ k, proj k (x (k + 1)) = x k) ∧
        ∀ k m, k ≤ m → stateAt k (φ m) = x k := by
  have hstep_ex : ∀ (k : ℕ) (S : {S : Set ℕ // S.Infinite}),
      ∃ (T : {T : Set ℕ // T.Infinite}) (xk : X k),
        T.1 ⊆ S.1 ∧ ∀ n ∈ T.1, stateAt k n = xk := by
    intro k S
    obtain ⟨J, xk, hJS, hJinf, hconst⟩ := exists_infinite_patch_fiber (stateAt k) S.2
    exact ⟨⟨J, hJinf⟩, xk, hJS, hconst⟩
  choose nextSet levelVal hsub hconst using hstep_ex
  let rawChain : ℕ → {S : Set ℕ // S.Infinite} :=
    Nat.rec ⟨I, hI⟩ (fun k cur ↦ nextSet k cur)
  have hchain_step : ∀ k, (rawChain (k + 1)).1 ⊆ (rawChain k).1 := fun k ↦ hsub k (rawChain k)
  have hchain_mono : ∀ {k m : ℕ}, k ≤ m → (rawChain m).1 ⊆ (rawChain k).1 :=
    nested_chain_subset (C := fun k ↦ (rawChain k).1) hchain_step
  let x : ∀ k, X k := fun k ↦ levelVal k (rawChain k)
  have hx_coh : ∀ k, proj k (x (k + 1)) = x k := by
    intro k
    obtain ⟨n, hn⟩ := (rawChain (k + 2)).2.nonempty
    have hn_prev : n ∈ (rawChain (k + 1)).1 := hchain_step (k + 1) hn
    have h1 : stateAt (k + 1) n = x (k + 1) := hconst (k + 1) (rawChain (k + 1)) n hn
    have h0 : stateAt k n = x k := hconst k (rawChain k) n hn_prev
    rw [← h1, hcomp k n, h0]
  have hgt_ex : ∀ (k bound : ℕ), ∃ n, n ∈ (rawChain (k + 1)).1 ∧ bound < n := by
    intro k bound
    exact (rawChain (k + 1)).2.exists_gt bound
  choose stepIdx hstepMem hstepGt using hgt_ex
  obtain ⟨n₀, hn₀⟩ := (rawChain 1).2.nonempty
  let φ : ℕ → ℕ := Nat.rec n₀ (fun m prev ↦ stepIdx (m + 1) prev)
  have hφ_mem : ∀ m, φ m ∈ (rawChain (m + 1)).1 := by
    intro m
    cases m with
    | zero => exact hn₀
    | succ m => exact hstepMem (m + 1) (φ m)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ (fun m ↦ hstepGt (m + 1) (φ m))
  refine ⟨φ, x, hφ_mono, ?_, hx_coh, ?_⟩
  · intro m
    exact hchain_mono (Nat.zero_le (m + 1)) (hφ_mem m)
  · intro k m hkm
    have hmem_k : φ m ∈ (rawChain (k + 1)).1 :=
      hchain_mono (Nat.succ_le_succ hkm) (hφ_mem m)
    exact hconst k (rawChain k) (φ m) hmem_k

/-- Diagonal projective subsequence extraction across the full index set `ℕ`: extracts a strictly
increasing subsequence `φ : ℕ → ℕ` and a coherent projective state `x : ∀ k, X k` such that
`stateAt k (φ k) = x k` and `proj k (x (k + 1)) = x k` at every truncation depth `k : ℕ`. -/
theorem exists_diagonal_proj_patch_seq (X : ℕ → Type*) [∀ k, Finite (X k)]
    (proj : ∀ k, X (k + 1) → X k) (stateAt : ∀ k, ℕ → X k)
    (hcomp : ∀ k n, proj k (stateAt (k + 1) n) = stateAt k n) :
    ∃ (φ : ℕ → ℕ) (x : ∀ k, X k),
      StrictMono φ ∧ (∀ k, proj k (x (k + 1)) = x k) ∧ ∀ k, stateAt k (φ k) = x k := by
  obtain ⟨φ, x, hmono, -, hcoh, hstab⟩ :=
    exists_proj_patch_subseq_on X proj stateAt hcomp Set.infinite_univ
  exact ⟨φ, x, hmono, hcoh, fun k ↦ hstab k k le_rfl⟩

/-- Any sequence `x : ∀ k, X k` that stabilizes along all tail indices `m ≥ k` of a subsequence
`φ : ℕ → ℕ` automatically inherits projective coherence `proj k (x (k + 1)) = x k` from levelwise
compatibility of `stateAt`. -/
theorem proj_patch_coherent_of_tail {X : ℕ → Type*} (proj : ∀ k, X (k + 1) → X k)
    (stateAt : ∀ k, ℕ → X k) (hcomp : ∀ k n, proj k (stateAt (k + 1) n) = stateAt k n)
    {φ : ℕ → ℕ} {x : ∀ k, X k} (htail : ∀ k m, k ≤ m → stateAt k (φ m) = x k) (k : ℕ) :
    proj k (x (k + 1)) = x k := by
  have h1 : stateAt (k + 1) (φ (k + 1)) = x (k + 1) := htail (k + 1) (k + 1) le_rfl
  have h0 : stateAt k (φ (k + 1)) = x k := htail k (k + 1) (Nat.le_succ k)
  rw [← h1, hcomp k (φ (k + 1)), h0]

end PigeonholeStabilization

/-! ### 2. Truncated Diamond Algebra, Framed Deformation Quotient, and Taylor–Wiles Balance -/

section TruncatedPatchingStep

/-- Algebraic data of a truncated patching step over a finite basis index `ι`: commutative rings
`S`, `R`, `Q`, a structure homomorphism `algMap : S →+* R`, a matrix representation
`actHom : R →+* Matrix ι ι S` on the free module `ι → S`, an augmentation homomorphism
`augHom : S →+* Q`, and a distinguished vector `cycVec : ι → S`.

This structure does not enforce `S`-algebra compatibility between `algMap` and `actHom`; see
`CompatiblePatchTruncStep` for the strengthened structure requiring
`actHom (algMap s) = Matrix.diagonal (fun _ ↦ s)`. -/
structure PatchTruncStep (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S R Q : Type*) [CommRing S] [CommRing R] [CommRing Q] where
  /-- Structure homomorphism `S →+* R`. -/
  algMap : S →+* R
  /-- Matrix representation `R →+* Matrix ι ι S`. -/
  actHom : R →+* Matrix ι ι S
  /-- Augmentation homomorphism `S →+* Q`. -/
  augHom : S →+* Q
  /-- Distinguished vector in `ι → S`. -/
  cycVec : ι → S

/-- Strengthened truncated patching step extending `PatchTruncStep` with the `S`-algebra
compatibility axiom `actHom_algMap`, ensuring that elements of `S` act via `algMap` as scalar
matrices on `ι → S`. -/
structure CompatiblePatchTruncStep (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S R Q : Type*) [CommRing S] [CommRing R] [CommRing Q]
    extends PatchTruncStep ι S R Q where
  /-- `S`-algebra compatibility: `algMap s` acts as the scalar matrix `diagonal (fun _ ↦ s)`. -/
  actHom_algMap : ∀ s : S, actHom (algMap s) = Matrix.diagonal (fun _ ↦ s)

section PatchTruncAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S R Q : Type*} [CommRing S] [CommRing R] [CommRing Q]

/-- The `S`-linear endomorphism of the free patched module `ι → S` induced by `r : R` via matrix-
vector multiplication `Matrix.mulVecLin (P.actHom r)`. -/
def patchTruncLin (P : PatchTruncStep ι S R Q) (r : R) : (ι → S) →ₗ[S] (ι → S) :=
  Matrix.mulVecLin (P.actHom r)

@[scoped simp]
theorem patchTruncLin_apply (P : PatchTruncStep ι S R Q) (r : R) (m : ι → S) :
    patchTruncLin P r m = P.actHom r *ᵥ m :=
  rfl

/-- `1 : R` acts as the identity `S`-linear map on `ι → S`. -/
@[scoped simp]
theorem patchTruncLin_one (P : PatchTruncStep ι S R Q) :
    patchTruncLin P 1 = LinearMap.id := by
  ext m i
  simp [patchTruncLin, map_one]

/-- `0 : R` acts as the zero `S`-linear map on `ι → S`. -/
@[scoped simp]
theorem patchTruncLin_zero (P : PatchTruncStep ι S R Q) :
    patchTruncLin P 0 = 0 := by
  ext m i
  simp [patchTruncLin, map_zero]

/-- Additivity of the `S`-linear representation `r ↦ patchTruncLin P r`. -/
theorem patchTruncLin_add (P : PatchTruncStep ι S R Q) (r₁ r₂ : R) :
    patchTruncLin P (r₁ + r₂) = patchTruncLin P r₁ + patchTruncLin P r₂ := by
  ext m i
  simp [patchTruncLin, map_add, Pi.add_apply]

/-- Multiplicativity of the `S`-linear representation `r ↦ patchTruncLin P r`. -/
theorem patchTruncLin_mul (P : PatchTruncStep ι S R Q) (r₁ r₂ : R) :
    patchTruncLin P (r₁ * r₂) = (patchTruncLin P r₁).comp (patchTruncLin P r₂) := by
  ext m i
  simp [patchTruncLin, map_mul]

/-- Commutativity of operators `patchTruncLin P r₁` and `patchTruncLin P r₂` for `r₁, r₂ : R`. -/
theorem patchTruncLin_comm (P : PatchTruncStep ι S R Q) (r₁ r₂ : R) :
    (patchTruncLin P r₁).comp (patchTruncLin P r₂) =
      (patchTruncLin P r₂).comp (patchTruncLin P r₁) := by
  rw [← patchTruncLin_mul, mul_comm, patchTruncLin_mul]

/-- Ring homomorphism `R →+* Module.End S (ι → S)` packaging the commuting `S`-linear
representation `r ↦ patchTruncLin P r`. -/
def patchTruncLinHom (P : PatchTruncStep ι S R Q) : R →+* Module.End S (ι → S) where
  toFun := patchTruncLin P
  map_one' := patchTruncLin_one P
  map_mul' := patchTruncLin_mul P
  map_zero' := patchTruncLin_zero P
  map_add' := patchTruncLin_add P

/-- Evaluation of `patchTruncLinHom P` coincides with `patchTruncLin P`. -/
theorem patchTruncLinHom_apply (P : PatchTruncStep ι S R Q) (r : R) :
    patchTruncLinHom P r = patchTruncLin P r :=
  rfl

/-- Evaluation of the `R`-orbit map on the distinguished vector `P.cycVec` at `r : R`. -/
def patchTruncOrbit (P : PatchTruncStep ι S R Q) (r : R) : ι → S :=
  patchTruncLin P r P.cycVec

@[scoped simp]
theorem patchTruncOrbit_one (P : PatchTruncStep ι S R Q) :
    patchTruncOrbit P 1 = P.cycVec := by
  simp [patchTruncOrbit]

/-- Coordinatewise diamond-augmentation specialization from `ι → S` to the base space `ι → Q`. -/
def diamondQuotVec (P : PatchTruncStep ι S R Q) (m : ι → S) : ι → Q :=
  fun i ↦ P.augHom (m i)

@[scoped simp]
theorem diamondQuotVec_apply (P : PatchTruncStep ι S R Q) (m : ι → S) (i : ι) :
    diamondQuotVec P m i = P.augHom (m i) :=
  rfl

/-- Base-level matrix representation `R →+* Matrix ι ι Q` obtained by reducing `P.actHom` along the
diamond augmentation homomorphism `P.augHom`. -/
def diamondQuotAct (P : PatchTruncStep ι S R Q) : R →+* Matrix ι ι Q :=
  P.augHom.mapMatrix.comp P.actHom

@[scoped simp]
theorem diamondQuotAct_apply (P : PatchTruncStep ι S R Q) (r : R) (i j : ι) :
    diamondQuotAct P r i j = P.augHom (P.actHom r i j) :=
  rfl

/-- Augmentation specialization `diamondQuotVec P` intertwines the truncated patched action
`patchTruncLin P r` with the base-level matrix action `diamondQuotAct P r`. -/
theorem diamondQuotVec_patchTruncLin (P : PatchTruncStep ι S R Q) (r : R) (m : ι → S) :
    diamondQuotVec P (patchTruncLin P r m) = diamondQuotAct P r *ᵥ diamondQuotVec P m := by
  ext i
  simp only [diamondQuotVec_apply, patchTruncLin_apply, Matrix.mulVec, dotProduct, map_sum,
    map_mul, diamondQuotAct_apply]

/-- Augmentation specialization on the cyclic `R`-orbit `patchTruncOrbit P r`. -/
theorem diamondQuotVec_patchTruncOrbit (P : PatchTruncStep ι S R Q) (r : R) :
    diamondQuotVec P (patchTruncOrbit P r) = diamondQuotAct P r *ᵥ diamondQuotVec P P.cycVec :=
  diamondQuotVec_patchTruncLin P r P.cycVec

/-- A patched vector `m : ι → S` vanishes modulo the diamond augmentation character if and only if
every coordinate `m i` belongs to the augmentation ideal `RingHom.ker P.augHom`. -/
theorem diamondQuotVec_eq_zero_iff (P : PatchTruncStep ι S R Q) (m : ι → S) :
    diamondQuotVec P m = 0 ↔ ∀ i, m i ∈ RingHom.ker P.augHom := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    ext i
    exact h i

/-- When the augmentation character `P.augHom : S →+* Q` is surjective, `diamondQuotVec P` surjects
the patched module `ι → S` onto the full base-level automorphic module `ι → Q`. -/
theorem diamondQuotVec_surjective (P : PatchTruncStep ι S R Q)
    (haug : Function.Surjective P.augHom) :
    Function.Surjective (diamondQuotVec P) := by
  intro v
  choose liftQ hliftQ using haug
  refine ⟨fun i ↦ liftQ (v i), ?_⟩
  ext i
  exact hliftQ (v i)

/-- Any element `s` of the diamond augmentation kernel `RingHom.ker P.augHom` whose image under
`P.actHom ∘ P.algMap` acts diagonally by `s` annihilates the base-level module `ι → Q`. -/
theorem diamondQuotAct_ker_eq_zero (P : PatchTruncStep ι S R Q) {s : S}
    (hs : s ∈ RingHom.ker P.augHom)
    (hdiag : P.actHom (P.algMap s) = Matrix.diagonal (fun _ ↦ s)) (m : ι → S) :
    diamondQuotAct P (P.algMap s) = 0 ∧
      diamondQuotVec P (patchTruncLin P (P.algMap s) m) = 0 := by
  have hmat : diamondQuotAct P (P.algMap s) = 0 := by
    ext i j
    rw [diamondQuotAct_apply, hdiag]
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.diagonal_apply_eq] using hs
    · simp [Matrix.diagonal_apply_ne _ hij]
  refine ⟨hmat, ?_⟩
  rw [diamondQuotVec_patchTruncLin, hmat, Matrix.zero_mulVec]

/-- Trace compatibility of `P.actHom` under the diamond augmentation homomorphism `P.augHom`. -/
theorem augHom_trace_patchTrunc (P : PatchTruncStep ι S R Q) (r : R) :
    P.augHom (Matrix.trace (P.actHom r)) = Matrix.trace (diamondQuotAct P r) := by
  rw [AddMonoidHom.map_trace P.augHom (P.actHom r)]
  rfl

/-- Determinant compatibility of `P.actHom` under the diamond augmentation homomorphism. -/
theorem augHom_det_patchTrunc (P : PatchTruncStep ι S R Q) (r : R) :
    P.augHom (Matrix.det (P.actHom r)) = Matrix.det (diamondQuotAct P r) :=
  P.augHom.map_det (P.actHom r)

/-- Multiplicativity of matrix determinants along the deformation representation `P.actHom`. -/
theorem det_patchTrunc_mul (P : PatchTruncStep ι S R Q) (r₁ r₂ : R) :
    Matrix.det (P.actHom (r₁ * r₂)) = Matrix.det (P.actHom r₁) * Matrix.det (P.actHom r₂) := by
  rw [map_mul, Matrix.det_mul]

end PatchTruncAPI

/-- Numerical invariants of a definite-unitary Taylor–Wiles patching datum: unitary group rank
`unitaryRk`, unframed base Krull dimension `baseDim`, number of local framing variables
`frameVars`, auxiliary Taylor–Wiles prime count `auxPrimes`, and formal diamond power-series
variable count `diamondVars`. -/
structure TaylorWilesCount where
  /-- Rank `n` of the definite unitary group `U(n)` (for example `3` for `U(3)`). -/
  unitaryRk : ℕ
  /-- Base Krull dimension `d_base` prior to framing and auxiliary Taylor–Wiles primes. -/
  baseDim : ℕ
  /-- Number of formal framing variables introduced by `T`-framings. -/
  frameVars : ℕ
  /-- Number `q` of auxiliary Taylor–Wiles primes in each patching set `Q_N`. -/
  auxPrimes : ℕ
  /-- Number of formal diamond variables in the power-series ring `S_∞`. -/
  diamondVars : ℕ

/-- Krull dimension `d_base + frameVars` of the completed local framed deformation ring `R_loc`. -/
def twLocDim (C : TaylorWilesCount) : ℕ :=
  C.baseDim + C.frameVars

/-- Krull dimension `d_base + diamondVars` of the unframed formal diamond ring `S_∞`. -/
def twRingDim (C : TaylorWilesCount) : ℕ :=
  C.baseDim + C.diamondVars

/-- Target Krull dimension `d_base + auxPrimes` of the patched deformation ring after absorbing
framing variables. -/
def twDefDim (C : TaylorWilesCount) : ℕ :=
  C.baseDim + C.auxPrimes

/-- Total Krull dimension `twLocDim C + diamondVars` of the framed power-series envelope over
`S_∞`. -/
def twFramedDim (C : TaylorWilesCount) : ℕ :=
  twLocDim C + C.diamondVars

/-- Matrix framing coordinate count `places * unitaryRk^2` across `places` split local places for a
definite unitary group of rank `unitaryRk`. -/
def twSplitVars (C : TaylorWilesCount) (places : ℕ) : ℕ :=
  places * (C.unitaryRk * C.unitaryRk)

/-- Additive `ℕ` form of the Clozel–Harris–Taylor / Thorne Taylor–Wiles numerical balance: when
`C.diamondVars = C.auxPrimes`, `d_base + q_primes = twDefDim C`, `twRingDim C = twDefDim C`, and
`twRingDim C + frameVars = twLocDim C + auxPrimes`. -/
theorem twBalance_additive (C : TaylorWilesCount) (hbal : C.diamondVars = C.auxPrimes) :
    C.baseDim + C.auxPrimes = twDefDim C ∧
      twRingDim C = twDefDim C ∧
      twRingDim C + C.frameVars = twLocDim C + C.auxPrimes := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [twRingDim, twDefDim, hbal]
  · simp only [twRingDim, twLocDim, hbal]
    omega

/-- Integer `ℤ` form of the Clozel–Harris–Taylor / Thorne numerical dimension identity
`dim S_∞ = dim R_loc + q_primes - framing_vars`. -/
theorem twBalance_int (C : TaylorWilesCount) (hbal : C.diamondVars = C.auxPrimes) :
    (twRingDim C : ℤ) = (twLocDim C : ℤ) + (C.auxPrimes : ℤ) - (C.frameVars : ℤ) ∧
      (twDefDim C : ℤ) = (twLocDim C : ℤ) + (C.auxPrimes : ℤ) - (C.frameVars : ℤ) := by
  refine ⟨?_, ?_⟩
  · simp [twRingDim, twLocDim, hbal]
    ring
  · simp [twDefDim, twLocDim]
    ring

/-- Framed envelope balance relating `twFramedDim C` and `twRingDim C` over `ℤ`. -/
theorem twFramedBalance_int (C : TaylorWilesCount) (hbal : C.diamondVars = C.auxPrimes) :
    twFramedDim C = twLocDim C + C.auxPrimes ∧
      (twRingDim C : ℤ) = (twFramedDim C : ℤ) - (C.frameVars : ℤ) := by
  refine ⟨by simp [twFramedDim, hbal], ?_⟩
  simp [twRingDim, twFramedDim, twLocDim]
  ring

/-- Positivity of the local matrix framing count `twSplitVars C places` for positive unitary rank
and at least one split place. -/
theorem twSplitVars_pos (C : TaylorWilesCount) {places : ℕ} (hrk : 0 < C.unitaryRk)
    (hpl : 0 < places) :
    0 < twSplitVars C places := by
  unfold twSplitVars
  positivity

end TruncatedPatchingStep

/-! ### 3. Inverse-Limit Rings `S_∞`, `R_∞`, and Finite Free Patched Module `M_∞` -/

section ProjectiveLimitModule

/-- Concrete projective-limit subring `projLimRing S stepS` inside the product ring `∀ k, S k`,
consisting of coherent sequences `f` satisfying `stepS k (f (k + 1)) = f k` for all `k : ℕ`. -/
def projLimRing (S : ℕ → Type*) [∀ k, CommRing (S k)]
    (stepS : ∀ k, S (k + 1) →+* S k) : Subring (∀ k, S k) where
  carrier := {f | ∀ k, stepS k (f (k + 1)) = f k}
  mul_mem' {f g} hf hg k := by
    change stepS k (f (k + 1) * g (k + 1)) = f k * g k
    rw [map_mul, hf k, hg k]
  one_mem' k := map_one (stepS k)
  add_mem' {f g} hf hg k := by
    change stepS k (f (k + 1) + g (k + 1)) = f k + g k
    rw [map_add, hf k, hg k]
  zero_mem' k := map_zero (stepS k)
  neg_mem' {f} hf k := by
    change stepS k (-f (k + 1)) = -f k
    rw [map_neg, hf k]

@[scoped simp]
theorem mem_projLimRing_iff {S : ℕ → Type*} [∀ k, CommRing (S k)]
    {stepS : ∀ k, S (k + 1) →+* S k} {f : ∀ k, S k} :
    f ∈ projLimRing S stepS ↔ ∀ k, stepS k (f (k + 1)) = f k :=
  Iff.rfl

/-- Constructor packaging a coherent family `f : ∀ k, S k` into `projLimRing S stepS`. -/
def mkProjLim {S : ℕ → Type*} [∀ k, CommRing (S k)] (stepS : ∀ k, S (k + 1) →+* S k)
    (f : ∀ k, S k) (hf : ∀ k, stepS k (f (k + 1)) = f k) : projLimRing S stepS :=
  ⟨f, hf⟩

/-- Canonical level-`k` truncation ring homomorphism `projLimRing S stepS →+* S k`. -/
def projEval (S : ℕ → Type*) [∀ k, CommRing (S k)] (stepS : ∀ k, S (k + 1) →+* S k)
    (k : ℕ) : projLimRing S stepS →+* S k where
  toFun x := x.1 k
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[scoped simp]
theorem projEval_mkProjLim {S : ℕ → Type*} [∀ k, CommRing (S k)]
    (stepS : ∀ k, S (k + 1) →+* S k) (f : ∀ k, S k)
    (hf : ∀ k, stepS k (f (k + 1)) = f k) (k : ℕ) :
    projEval S stepS k (mkProjLim stepS f hf) = f k :=
  rfl

/-- Compatibility of `projEval` with each transition homomorphism `stepS k`. -/
@[scoped simp]
theorem projEval_step {S : ℕ → Type*} [∀ k, CommRing (S k)]
    (stepS : ∀ k, S (k + 1) →+* S k) (x : projLimRing S stepS) (k : ℕ) :
    stepS k (projEval S stepS (k + 1) x) = projEval S stepS k x :=
  x.2 k

/-- Extensionality for elements of `projLimRing S stepS` via levelwise projections `projEval`. -/
@[scoped ext]
theorem projLimRing_ext {S : ℕ → Type*} [∀ k, CommRing (S k)]
    {stepS : ∀ k, S (k + 1) →+* S k} {x y : projLimRing S stepS}
    (h : ∀ k, projEval S stepS k x = projEval S stepS k y) : x = y :=
  Subtype.ext (funext h)

/-- Iterated transition ring homomorphism `S k →+* S 0` from truncation depth `k` down to the base
level `S 0`. -/
def stepToZero {S : ℕ → Type*} [∀ k, CommRing (S k)]
    (stepS : ∀ k, S (k + 1) →+* S k) : ∀ k, S k →+* S 0
  | 0 => RingHom.id (S 0)
  | k + 1 => (stepToZero stepS k).comp (stepS k)

/-- Factoring the base projection `projEval S stepS 0` through truncation depth `k` via
`stepToZero stepS k`. -/
theorem stepToZero_projEval {S : ℕ → Type*} [∀ k, CommRing (S k)]
    (stepS : ∀ k, S (k + 1) →+* S k) (x : projLimRing S stepS) (k : ℕ) :
    stepToZero stepS k (projEval S stepS k x) = projEval S stepS 0 x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change stepToZero stepS k (stepS k (projEval S stepS (k + 1) x)) = projEval S stepS 0 x
    rw [projEval_step, ih]

/-- Surjectivity of the base-level evaluation `projEval S stepS 0` when every transition
homomorphism `stepS k` is surjective. -/
theorem projEval_zero_surjective {S : ℕ → Type*} [∀ k, CommRing (S k)]
    (stepS : ∀ k, S (k + 1) →+* S k) (hsurj : ∀ k, Function.Surjective (stepS k)) :
    Function.Surjective (projEval S stepS 0) := by
  intro s₀
  choose liftS hliftS using hsurj
  let f : ∀ k, S k := Nat.rec s₀ (fun k cur ↦ liftS k cur)
  exact ⟨mkProjLim stepS f (fun k ↦ hliftS k (f k)), rfl⟩

/-- Surjectivity of `projEval S stepS k` onto every finite-Artinian truncation level `S k` whenever
all transition homomorphisms `stepS m` are surjective. -/
theorem projEval_surjective {S : ℕ → Type*} [∀ k, CommRing (S k)]
    (stepS : ∀ k, S (k + 1) →+* S k) (hsurj : ∀ k, Function.Surjective (stepS k)) (k : ℕ) :
    Function.Surjective (projEval S stepS k) := by
  induction k generalizing S with
  | zero => exact projEval_zero_surjective stepS hsurj
  | succ k ih =>
    intro s
    let S' : ℕ → Type _ := fun m ↦ S (m + 1)
    let stepS' : ∀ m, S' (m + 1) →+* S' m := fun m ↦ stepS (m + 1)
    have hsurj' : ∀ m, Function.Surjective (stepS' m) := fun m ↦ hsurj (m + 1)
    obtain ⟨x', hx'⟩ := ih (S := S') stepS' hsurj' s
    let g : ∀ m, S m
      | 0 => stepS 0 (x'.1 0)
      | m + 1 => x'.1 m
    have hg : ∀ m, stepS m (g (m + 1)) = g m := by
      intro m
      cases m with
      | zero => rfl
      | succ m => exact x'.2 m
    exact ⟨mkProjLim stepS g hg, hx'⟩

section InverseLimitMatrixAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S R : ℕ → Type*} [∀ k, CommRing (S k)] [∀ k, CommRing (R k)]

/-- Inverse-limit matrix representation `projLimRing R stepR →+* Matrix ι ι (projLimRing S stepS)`
assembled from compatible levelwise matrix representations `actAt k : R k →+* Matrix ι ι (S k)`. -/
def patchedLimAct (stepS : ∀ k, S (k + 1) →+* S k) (stepR : ∀ k, R (k + 1) →+* R k)
    (actAt : ∀ k, R k →+* Matrix ι ι (S k))
    (hcompat : ∀ k r, (stepS k).mapMatrix (actAt (k + 1) r) = actAt k (stepR k r)) :
    projLimRing R stepR →+* Matrix ι ι (projLimRing S stepS) where
  toFun r := Matrix.of fun i j ↦
    mkProjLim stepS (fun k ↦ actAt k (projEval R stepR k r) i j) (fun k ↦ by
      have hmat := congrFun (congrFun (hcompat k (projEval R stepR (k + 1) r)) i) j
      change ((stepS k).mapMatrix (actAt (k + 1) (projEval R stepR (k + 1) r))) i j =
        actAt k (projEval R stepR k r) i j
      rw [hmat, projEval_step])
  map_one' := by
    ext i j k
    change actAt k 1 i j = projEval S stepS k ((1 : Matrix ι ι (projLimRing S stepS)) i j)
    rw [map_one]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij]
  map_mul' r₁ r₂ := by
    ext i j k
    simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, projEval_mkProjLim]
  map_zero' := by
    ext i j k
    change actAt k 0 i j = 0
    rw [map_zero, Matrix.zero_apply]
  map_add' r₁ r₂ := by
    ext i j k
    change actAt k (projEval R stepR k (r₁ + r₂)) i j =
      actAt k (projEval R stepR k r₁) i j + actAt k (projEval R stepR k r₂) i j
    rw [map_add, map_add, Matrix.add_apply]

@[scoped simp]
theorem projEval_patchedLimAct_entry (stepS : ∀ k, S (k + 1) →+* S k)
    (stepR : ∀ k, R (k + 1) →+* R k) (actAt : ∀ k, R k →+* Matrix ι ι (S k))
    (hcompat : ∀ k r, (stepS k).mapMatrix (actAt (k + 1) r) = actAt k (stepR k r))
    (r : projLimRing R stepR) (i j : ι) (k : ℕ) :
    projEval S stepS k (patchedLimAct stepS stepR actAt hcompat r i j) =
      actAt k (projEval R stepR k r) i j :=
  rfl

/-- Matrix-level specialization identity `(projEval S stepS k).mapMatrix (patchedLimAct ... r) =
actAt k (projEval R stepR k r)`. -/
theorem mapMatrix_patchedLimAct (stepS : ∀ k, S (k + 1) →+* S k)
    (stepR : ∀ k, R (k + 1) →+* R k) (actAt : ∀ k, R k →+* Matrix ι ι (S k))
    (hcompat : ∀ k r, (stepS k).mapMatrix (actAt (k + 1) r) = actAt k (stepR k r))
    (r : projLimRing R stepR) (k : ℕ) :
    (projEval S stepS k).mapMatrix (patchedLimAct stepS stepR actAt hcompat r) =
      actAt k (projEval R stepR k r) := by
  ext i j
  exact projEval_patchedLimAct_entry stepS stepR actAt hcompat r i j k

/-- `projLimRing S stepS`-linear action of `r : projLimRing R stepR` on the finite free patched
module `ι → projLimRing S stepS`. -/
def patchedLimLin (stepS : ∀ k, S (k + 1) →+* S k) (stepR : ∀ k, R (k + 1) →+* R k)
    (actAt : ∀ k, R k →+* Matrix ι ι (S k))
    (hcompat : ∀ k r, (stepS k).mapMatrix (actAt (k + 1) r) = actAt k (stepR k r))
    (r : projLimRing R stepR) :
    (ι → projLimRing S stepS) →ₗ[projLimRing S stepS] (ι → projLimRing S stepS) :=
  Matrix.mulVecLin (patchedLimAct stepS stepR actAt hcompat r)

@[scoped simp]
theorem patchedLimLin_apply (stepS : ∀ k, S (k + 1) →+* S k)
    (stepR : ∀ k, R (k + 1) →+* R k) (actAt : ∀ k, R k →+* Matrix ι ι (S k))
    (hcompat : ∀ k r, (stepS k).mapMatrix (actAt (k + 1) r) = actAt k (stepR k r))
    (r : projLimRing R stepR) (m : ι → projLimRing S stepS) :
    patchedLimLin stepS stepR actAt hcompat r m =
      patchedLimAct stepS stepR actAt hcompat r *ᵥ m :=
  rfl

/-- Exact level-`k` module specialization compatibility: projecting `(patchedLimAct ... r *ᵥ m)` to
truncation level `k` equals `actAt k (projEval R stepR k r) *ᵥ (fun i ↦ projEval S stepS k (m i))`
for every `k : ℕ`. -/
theorem projEval_patchedLimAct_mulVec (stepS : ∀ k, S (k + 1) →+* S k)
    (stepR : ∀ k, R (k + 1) →+* R k) (actAt : ∀ k, R k →+* Matrix ι ι (S k))
    (hcompat : ∀ k r, (stepS k).mapMatrix (actAt (k + 1) r) = actAt k (stepR k r))
    (r : projLimRing R stepR) (m : ι → projLimRing S stepS) (k : ℕ) :
    (fun i ↦ projEval S stepS k ((patchedLimAct stepS stepR actAt hcompat r *ᵥ m) i)) =
      actAt k (projEval R stepR k r) *ᵥ (fun i ↦ projEval S stepS k (m i)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, projEval_patchedLimAct_entry]

/-- Level-`k` specialization compatibility for traces of `patchedLimAct`. -/
theorem projEval_trace_patchedLimAct (stepS : ∀ k, S (k + 1) →+* S k)
    (stepR : ∀ k, R (k + 1) →+* R k) (actAt : ∀ k, R k →+* Matrix ι ι (S k))
    (hcompat : ∀ k r, (stepS k).mapMatrix (actAt (k + 1) r) = actAt k (stepR k r))
    (r : projLimRing R stepR) (k : ℕ) :
    projEval S stepS k (Matrix.trace (patchedLimAct stepS stepR actAt hcompat r)) =
      Matrix.trace (actAt k (projEval R stepR k r)) := by
  rw [AddMonoidHom.map_trace (projEval S stepS k) (patchedLimAct stepS stepR actAt hcompat r)]
  exact congrArg Matrix.trace (mapMatrix_patchedLimAct stepS stepR actAt hcompat r k)

/-- Level-`k` specialization compatibility for determinants of `patchedLimAct`. -/
theorem projEval_det_patchedLimAct (stepS : ∀ k, S (k + 1) →+* S k)
    (stepR : ∀ k, R (k + 1) →+* R k) (actAt : ∀ k, R k →+* Matrix ι ι (S k))
    (hcompat : ∀ k r, (stepS k).mapMatrix (actAt (k + 1) r) = actAt k (stepR k r))
    (r : projLimRing R stepR) (k : ℕ) :
    projEval S stepS k (Matrix.det (patchedLimAct stepS stepR actAt hcompat r)) =
      Matrix.det (actAt k (projEval R stepR k r)) := by
  rw [(projEval S stepS k).map_det, mapMatrix_patchedLimAct]

end InverseLimitMatrixAction

/-- Canonical `projLimRing S stepS`-basis of the finite free patched module
`ι → projLimRing S stepS`. -/
noncomputable def patchedLimBasis (ι : Type*) [Fintype ι] {S : ℕ → Type*}
    [∀ k, CommRing (S k)] (stepS : ∀ k, S (k + 1) →+* S k) :
    Module.Basis ι (projLimRing S stepS) (ι → projLimRing S stepS) :=
  Pi.basisFun (projLimRing S stepS) ι

/-- Explicit `projLimRing S stepS`-linear equivalence identifying the patched module
`ι → projLimRing S stepS` with `Fin (Fintype.card ι) → projLimRing S stepS` of rank
`Fintype.card ι`. -/
noncomputable def patchedRankEquiv (ι : Type*) [Fintype ι] {S : ℕ → Type*}
    [∀ k, CommRing (S k)] (stepS : ∀ k, S (k + 1) →+* S k) :
    (ι → projLimRing S stepS) ≃ₗ[projLimRing S stepS]
      (Fin (Fintype.card ι) → projLimRing S stepS) :=
  (LinearEquiv.piCongrLeft (projLimRing S stepS)
    (fun _ : ι ↦ projLimRing S stepS) (Fintype.equivFin ι).symm).symm

/-- Freeness of the patched module `ι → projLimRing S stepS` over `projLimRing S stepS`, coordinate
representation under `patchedLimBasis`, and invertibility of `patchedRankEquiv`. -/
theorem patchedLim_free_and_basis (ι : Type*) [Fintype ι] {S : ℕ → Type*}
    [∀ k, CommRing (S k)] (stepS : ∀ k, S (k + 1) →+* S k) :
    Module.Free (projLimRing S stepS) (ι → projLimRing S stepS) ∧
      (∀ (m : ι → projLimRing S stepS) (i : ι), (patchedLimBasis ι stepS).repr m i = m i) ∧
      (∀ m : ι → projLimRing S stepS,
        (patchedRankEquiv ι stepS).symm (patchedRankEquiv ι stepS m) = m) := by
  refine ⟨Module.Free.of_basis (patchedLimBasis ι stepS), ?_, ?_⟩
  · intro m i
    rfl
  · intro m
    exact (patchedRankEquiv ι stepS).symm_apply_apply m

/-- Base automorphic module recovery at level `k = 0`: when every transition map `stepS k` is
surjective, coordinatewise evaluation `m ↦ (fun i ↦ projEval S stepS 0 (m i))` surjects the free
patched module `ι → projLimRing S stepS` onto the base automorphic module `ι → S 0` with kernel
`{m | ∀ i, m i ∈ RingHom.ker (projEval S stepS 0)}`. -/
theorem patchedLim_base_mod_surjective (ι : Type*) {S : ℕ → Type*} [∀ k, CommRing (S k)]
    (stepS : ∀ k, S (k + 1) →+* S k) (hsurj : ∀ k, Function.Surjective (stepS k)) :
    Function.Surjective (fun (m : ι → projLimRing S stepS) (i : ι) ↦
        projEval S stepS 0 (m i)) ∧
      ∀ m : ι → projLimRing S stepS,
        (fun i ↦ projEval S stepS 0 (m i)) = 0 ↔
          ∀ i, m i ∈ RingHom.ker (projEval S stepS 0) := by
  refine ⟨?_, ?_⟩
  · intro v₀
    have h0 := projEval_zero_surjective stepS hsurj
    choose liftLim hliftLim using h0
    refine ⟨fun i ↦ liftLim (v₀ i), ?_⟩
    ext i
    exact hliftLim (v₀ i)
  · intro m
    constructor
    · intro hm i
      exact congrFun hm i
    · intro hm
      ext i
      exact hm i

/-- Projective tower of truncated diamond algebras `S k`, framed deformation quotients `R k`,
levelwise structure homomorphisms `algAt k : S k →+* R k`, and matrix representations
`actAt k : R k →+* Matrix ι ι (S k)`. -/
structure ProjectivePatchSeq (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S R : ℕ → Type*) [∀ k, CommRing (S k)] [∀ k, CommRing (R k)] where
  /-- Diamond-algebra transition homomorphisms `S (k + 1) →+* S k`. -/
  stepS : ∀ k, S (k + 1) →+* S k
  /-- Framed-deformation transition homomorphisms `R (k + 1) →+* R k`. -/
  stepR : ∀ k, R (k + 1) →+* R k
  /-- Levelwise algebra structure homomorphisms `S k →+* R k`. -/
  algAt : ∀ k, S k →+* R k
  /-- Levelwise matrix module representations `R k →+* Matrix ι ι (S k)`. -/
  actAt : ∀ k, R k →+* Matrix ι ι (S k)

/-- Extraction of a single-level `PatchTruncStep` at truncation depth `k` from a projective tower
`ProjectivePatchSeq`, augmented to `S 0` via `stepToZero T.stepS k`. -/
def seqTruncStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S R : ℕ → Type*} [∀ k, CommRing (S k)] [∀ k, CommRing (R k)]
    (T : ProjectivePatchSeq ι S R) (k : ℕ) (v : ι → S k) :
    PatchTruncStep ι (S k) (R k) (S 0) where
  algMap := T.algAt k
  actHom := T.actAt k
  augHom := stepToZero T.stepS k
  cycVec := v

/-- Component characterization of `seqTruncStep T k v`. -/
theorem seqTruncStep_fields {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S R : ℕ → Type*} [∀ k, CommRing (S k)] [∀ k, CommRing (R k)]
    (T : ProjectivePatchSeq ι S R) (k : ℕ) (v : ι → S k) :
    (seqTruncStep T k v).algMap = T.algAt k ∧
      (seqTruncStep T k v).actHom = T.actAt k ∧
      (seqTruncStep T k v).augHom = stepToZero T.stepS k ∧
      (seqTruncStep T k v).cycVec = v :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Inverse-limit algebra structure homomorphism `projLimRing S T.stepS →+* projLimRing R T.stepR`
induced by compatible levelwise structure maps `T.algAt`. -/
def seqAlgLim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S R : ℕ → Type*} [∀ k, CommRing (S k)] [∀ k, CommRing (R k)]
    (T : ProjectivePatchSeq ι S R)
    (halg : ∀ k s, T.stepR k (T.algAt (k + 1) s) = T.algAt k (T.stepS k s)) :
    projLimRing S T.stepS →+* projLimRing R T.stepR where
  toFun x := mkProjLim T.stepR (fun k ↦ T.algAt k (projEval S T.stepS k x)) (fun k ↦ by
    rw [halg k, projEval_step])
  map_one' := by
    ext k
    exact map_one (T.algAt k)
  map_mul' x y := by
    ext k
    exact map_mul (T.algAt k) (projEval S T.stepS k x) (projEval S T.stepS k y)
  map_zero' := by
    ext k
    exact map_zero (T.algAt k)
  map_add' x y := by
    ext k
    exact map_add (T.algAt k) (projEval S T.stepS k x) (projEval S T.stepS k y)

@[scoped simp]
theorem projEval_seqAlgLim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S R : ℕ → Type*} [∀ k, CommRing (S k)] [∀ k, CommRing (R k)]
    (T : ProjectivePatchSeq ι S R)
    (halg : ∀ k s, T.stepR k (T.algAt (k + 1) s) = T.algAt k (T.stepS k s))
    (x : projLimRing S T.stepS) (k : ℕ) :
    projEval R T.stepR k (seqAlgLim T halg x) = T.algAt k (projEval S T.stepS k x) :=
  rfl

end ProjectiveLimitModule

/-! ### 4. Concrete Non-Scalar Ground Producers and Sharpness Obstructions -/

section GroundProducersAndObstructions

/-- Infinitesimal deformation ring homomorphism `DualNumber A →+* Matrix ι ι A` sending `a + b ε`
to `a • 1 + b • E` for any square-zero matrix `E : Matrix ι ι A` satisfying `E * E = 0`. -/
def nilpotentDualAct {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
    (E : Matrix ι ι A) (hE : E * E = 0) : DualNumber A →+* Matrix ι ι A where
  toFun x := TrivSqZeroExt.fst x • (1 : Matrix ι ι A) + TrivSqZeroExt.snd x • E
  map_one' := by
    simp
  map_mul' x y := by
    have hmul : (TrivSqZeroExt.fst x • (1 : Matrix ι ι A) + TrivSqZeroExt.snd x • E) *
        (TrivSqZeroExt.fst y • (1 : Matrix ι ι A) + TrivSqZeroExt.snd y • E) =
        (TrivSqZeroExt.fst x * TrivSqZeroExt.fst y) • (1 : Matrix ι ι A) +
          (TrivSqZeroExt.fst x * TrivSqZeroExt.snd y +
            TrivSqZeroExt.snd x * TrivSqZeroExt.fst y) • E := by
      rw [mul_add, add_mul, add_mul]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hE, smul_zero, add_zero,
        smul_smul, add_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hfst : TrivSqZeroExt.fst (x * y) = TrivSqZeroExt.fst x * TrivSqZeroExt.fst y := rfl
    have hsnd : TrivSqZeroExt.snd (x * y) =
        TrivSqZeroExt.fst x * TrivSqZeroExt.snd y +
          TrivSqZeroExt.snd x * TrivSqZeroExt.fst y :=
      DualNumber.snd_mul x y
    rw [hfst, hsnd, hmul]
  map_zero' := by
    simp
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, add_smul]
    abel

@[scoped simp]
theorem nilpotentDualAct_eps {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
    (E : Matrix ι ι A) (hE : E * E = 0) :
    nilpotentDualAct E hE DualNumber.eps = E := by
  simp [nilpotentDualAct]

/-- Canonical $3 \times 3$ upper-right square-zero matrix over `A` with unit entries at `(0, 2)`
and `(1, 2)`. -/
def unipThreeMat (A : Type*) [CommRing A] : Matrix (Fin 3) (Fin 3) A :=
  Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0

/-- Square-zero identity `unipThreeMat A * unipThreeMat A = 0` over any commutative ring `A`. -/
theorem unipThreeMat_sq (A : Type*) [CommRing A] :
    unipThreeMat A * unipThreeMat A = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero ?_
  intro k _
  by_cases hk : k = 2
  · subst hk
    simp [unipThreeMat]
  · simp [unipThreeMat, hk]

/-- Canonical $2 \times 2$ Borel shear nilpotent matrix over `A` with unit entry at `(0, 1)`. -/
def shearTwoMat (A : Type*) [CommRing A] : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Square-zero identity `shearTwoMat A * shearTwoMat A = 0` over any commutative ring `A`. -/
theorem shearTwoMat_sq (A : Type*) [CommRing A] :
    shearTwoMat A * shearTwoMat A = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero ?_
  intro k _
  by_cases hk : k = 1
  · subst hk
    have h1 : (1 : Fin 2) ≠ 0 := by
      intro h
      exact absurd (congrArg Fin.val h) (by norm_num)
    simp [shearTwoMat, h1]
  · simp [shearTwoMat, hk]

/-- Functorial ring homomorphism `DualNumber A →+* DualNumber B` induced by `f : A →+* B`. -/
def dualRingMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    DualNumber A →+* DualNumber B where
  toFun x := TrivSqZeroExt.inl (f (TrivSqZeroExt.fst x)) +
    TrivSqZeroExt.inr (f (TrivSqZeroExt.snd x))
  map_one' := by
    ext
    · simp
    · simp
  map_mul' x y := by
    ext
    · simp [map_mul]
    · simp [map_add, map_mul]
  map_zero' := by
    ext
    · simp
    · simp
  map_add' x y := by
    ext
    · simp [map_add]
    · simp [map_add]

@[scoped simp]
theorem dualRingMap_eps {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    dualRingMap f DualNumber.eps = DualNumber.eps := by
  ext
  · simp [dualRingMap]
  · simp [dualRingMap]

/-- First closed ground producer for `PatchTruncStep`: rank-`3` definite-$U(3)$ patching step over
`ZMod 9` with framed dual-number quotient `DualNumber (ZMod 9)`, non-scalar $3 \times 3$ unipotent
matrix action, mod-`3` diamond augmentation onto `ZMod 3`, and cyclic vector `![1, 2, 4]`. -/
def uplStepThree :
    PatchTruncStep (Fin 3) (ZMod 9) (DualNumber (ZMod 9)) (ZMod 3) where
  algMap := TrivSqZeroExt.inlHom (ZMod 9) (ZMod 9)
  actHom := nilpotentDualAct (unipThreeMat (ZMod 9)) (unipThreeMat_sq (ZMod 9))
  augHom := ZMod.castHom ⟨3, rfl⟩ (ZMod 3)
  cycVec := ![1, 2, 4]

/-- Verification of non-scalar off-diagonal matrix entries and augmentation orbit evaluation for the
definite-$U(3)$ ground step `uplStepThree`, exercising all four structure fields. -/
theorem uplStepThree_nonscalar :
    uplStepThree.actHom DualNumber.eps 0 2 = 1 ∧
      uplStepThree.actHom DualNumber.eps 1 0 = 0 ∧
      diamondQuotVec uplStepThree
        (patchTruncOrbit uplStepThree (uplStepThree.algMap 4 + DualNumber.eps)) 0 = 2 ∧
      uplStepThree.cycVec 2 = 4 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp [uplStepThree, unipThreeMat]
  · simp [uplStepThree, unipThreeMat]
  · rw [diamondQuotVec_apply, patchTruncOrbit, patchTruncLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    have h00 : uplStepThree.actHom (uplStepThree.algMap 4 + DualNumber.eps) 0 0 = 4 := by
      simp [uplStepThree, nilpotentDualAct, unipThreeMat]
    have h01 : uplStepThree.actHom (uplStepThree.algMap 4 + DualNumber.eps) 0 1 = 0 := by
      have hn1 : (0 : Fin 3) ≠ 1 := by
        intro h
        exact absurd (congrArg Fin.val h) (by norm_num)
      simp [uplStepThree, nilpotentDualAct, unipThreeMat, Matrix.one_apply_ne hn1]
    have h02 : uplStepThree.actHom (uplStepThree.algMap 4 + DualNumber.eps) 0 2 = 1 := by
      have hn1 : (0 : Fin 3) ≠ 2 := by
        intro h
        exact absurd (congrArg Fin.val h) (by norm_num)
      simp [uplStepThree, nilpotentDualAct, unipThreeMat, Matrix.one_apply_ne hn1]
    rw [h00, h01, h02]
    have hvec : uplStepThree.cycVec 0 = 1 ∧ uplStepThree.cycVec 1 = 2 ∧
        uplStepThree.cycVec 2 = 4 := ⟨rfl, rfl, rfl⟩
    rw [hvec.1, hvec.2.1, hvec.2.2]
    change (ZMod.castHom ⟨3, rfl⟩ (ZMod 3)) ((4 * 1 + 0 * 2 + 1 * 4 : ℕ) : ZMod 9) = 2
    rw [map_natCast]
    have h3 : (3 : ZMod 3) = 0 := CharP.cast_eq_zero (ZMod 3) 3
    calc
      ((4 * 1 + 0 * 2 + 1 * 4 : ℕ) : ZMod 3) = 2 + 2 * (3 : ZMod 3) := by norm_num
      _ = 2 := by
        rw [h3]
        ring

/-- Second closed ground producer for `PatchTruncStep`: rank-`2` Borel shear patching step over `ℤ`
with dual-number deformation algebra `DualNumber ℤ`, mod-`5` augmentation onto `ZMod 5`, and cyclic
vector `![2, 3]`. -/
def uplStepTwo : PatchTruncStep (Fin 2) ℤ (DualNumber ℤ) (ZMod 5) where
  algMap := TrivSqZeroExt.inlHom ℤ ℤ
  actHom := nilpotentDualAct (shearTwoMat ℤ) (shearTwoMat_sq ℤ)
  augHom := Int.castRingHom (ZMod 5)
  cycVec := ![2, 3]

/-- Verification of off-diagonal shear action and mod-`5` augmentation specialization for
`uplStepTwo`, exercising all four structure fields. -/
theorem uplStepTwo_nonscalar :
    uplStepTwo.actHom DualNumber.eps 0 1 = 1 ∧
      uplStepTwo.actHom DualNumber.eps 1 0 = 0 ∧
      diamondQuotVec uplStepTwo
        (patchTruncOrbit uplStepTwo (uplStepTwo.algMap 2 + DualNumber.eps)) 0 = 2 ∧
      uplStepTwo.cycVec 1 = 3 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp [uplStepTwo, shearTwoMat]
  · have h10 : (1 : Fin 2) ≠ 0 := by
      intro h
      exact absurd (congrArg Fin.val h) (by norm_num)
    simp [uplStepTwo, shearTwoMat, h10]
  · rw [diamondQuotVec_apply, patchTruncOrbit, patchTruncLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    have h00 : uplStepTwo.actHom (uplStepTwo.algMap 2 + DualNumber.eps) 0 0 = 2 := by
      have hn : (0 : Fin 2) ≠ 1 := by
        intro h
        exact absurd (congrArg Fin.val h) (by norm_num)
      simp only [uplStepTwo, TrivSqZeroExt.inlHom_apply, nilpotentDualAct,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, shearTwoMat,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, DualNumber.fst_eps,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, DualNumber.snd_eps,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
        hn, and_false, ↓reduceIte, smul_eq_mul, add_zero, zero_add, mul_one, mul_zero]
    have h01 : uplStepTwo.actHom (uplStepTwo.algMap 2 + DualNumber.eps) 0 1 = 1 := by
      have hn : (0 : Fin 2) ≠ 1 := by
        intro h
        exact absurd (congrArg Fin.val h) (by norm_num)
      simp only [uplStepTwo, TrivSqZeroExt.inlHom_apply, nilpotentDualAct,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, shearTwoMat,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, DualNumber.fst_eps,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, DualNumber.snd_eps,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hn, Matrix.of_apply,
        and_self, ↓reduceIte, smul_eq_mul, add_zero, zero_add, mul_one, mul_zero]
    rw [h00, h01]
    have hvec : uplStepTwo.cycVec 0 = 2 ∧ uplStepTwo.cycVec 1 = 3 := ⟨rfl, rfl⟩
    rw [hvec.1, hvec.2]
    have h5 : (5 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 5
    change ((2 * 2 + 1 * 3 : ℤ) : ZMod 5) = 2
    calc
      ((2 * 2 + 1 * 3 : ℤ) : ZMod 5) = 2 + (5 : ZMod 5) := by norm_num
      _ = 2 := by
        rw [h5]
        ring

/-- First closed ground producer for `TaylorWilesCount`: balanced definite-$U(3)$ datum over a
dimension-`1` base ring with `17` framing variables across two split places and `9` auxiliary
Taylor–Wiles primes matched by `9` diamond variables. -/
def twCountThree : TaylorWilesCount where
  unitaryRk := 3
  baseDim := 1
  frameVars := 17
  auxPrimes := 9
  diamondVars := 9

/-- Ground verification of balanced definite-$U(3)$ numerical identities for `twCountThree`,
exercising all five structure fields. -/
theorem twCountThree_balance :
    twSplitVars twCountThree 2 = 18 ∧
      twRingDim twCountThree = 10 ∧
      twDefDim twCountThree = 10 ∧
      (twRingDim twCountThree : ℤ) =
        (twLocDim twCountThree : ℤ) + (twCountThree.auxPrimes : ℤ) -
          (twCountThree.frameVars : ℤ) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact (twBalance_int twCountThree rfl).1

/-- Second closed ground producer for `TaylorWilesCount`: unbalanced definite-$U(3)$ datum with `8`
framing variables, `6` auxiliary primes, and only `4` diamond variables. -/
def twCountDeficit : TaylorWilesCount where
  unitaryRk := 3
  baseDim := 1
  frameVars := 8
  auxPrimes := 6
  diamondVars := 4

/-- Ground verification of dimension mismatch on `twCountDeficit`, exercising all five fields. -/
theorem twCountDeficit_obstruction :
    twCountDeficit.unitaryRk = 3 ∧
      twLocDim twCountDeficit = 9 ∧
      twRingDim twCountDeficit < twDefDim twCountDeficit ∧
      twRingDim twCountDeficit ≠ twDefDim twCountDeficit := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [twRingDim, twDefDim, twCountDeficit]
    omega
  · simp only [twRingDim, twDefDim, twCountDeficit]
    omega

/-- First closed ground producer for `ProjectivePatchSeq`: $3$-adic definite-$U(3)$ projective
tower over `S k = ZMod (3 ^ (k + 1))` and `R k = DualNumber (ZMod (3 ^ (k + 1)))` with non-scalar
$3 \times 3$ unipotent matrix actions. -/
def uplTowerThree :
    ProjectivePatchSeq (Fin 3) (fun k ↦ ZMod (3 ^ (k + 1)))
      (fun k ↦ DualNumber (ZMod (3 ^ (k + 1)))) where
  stepS k := ZMod.castHom ⟨3, pow_succ 3 (k + 1)⟩ (ZMod (3 ^ (k + 1)))
  stepR k := dualRingMap (ZMod.castHom ⟨3, pow_succ 3 (k + 1)⟩ (ZMod (3 ^ (k + 1))))
  algAt k := TrivSqZeroExt.inlHom (ZMod (3 ^ (k + 1))) (ZMod (3 ^ (k + 1)))
  actAt k := nilpotentDualAct (unipThreeMat (ZMod (3 ^ (k + 1))))
    (unipThreeMat_sq (ZMod (3 ^ (k + 1))))

/-- Intertwining compatibility of `uplTowerThree.actAt` with `uplTowerThree.stepS` and
`uplTowerThree.stepR` across all truncation depths. -/
theorem uplTowerThree_compat (k : ℕ) (r : DualNumber (ZMod (3 ^ (k + 2)))) :
    (uplTowerThree.stepS k).mapMatrix (uplTowerThree.actAt (k + 1) r) =
      uplTowerThree.actAt k (uplTowerThree.stepR k r) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi2 : (i = 0 ∨ i = 1) ∧ i = 2
    · rcases hi2 with ⟨h01, h2⟩
      subst h2
      rcases h01 with h | h
      · exact absurd (congrArg Fin.val h) (by norm_num)
      · exact absurd (congrArg Fin.val h) (by norm_num)
    · simp [uplTowerThree, nilpotentDualAct, dualRingMap, unipThreeMat, hi2]
  · by_cases hi2 : (i = 0 ∨ i = 1) ∧ j = 2
    · rcases hi2 with ⟨h01, rfl⟩
      simp [uplTowerThree, nilpotentDualAct, dualRingMap, unipThreeMat,
        Matrix.one_apply_ne hij, h01]
    · simp [uplTowerThree, nilpotentDualAct, dualRingMap, unipThreeMat,
        Matrix.one_apply_ne hij, hi2]

/-- Ground verification for the $3$-adic definite-$U(3)$ tower `uplTowerThree`: transition
surjectivity onto every `ZMod (3 ^ (k + 1))`, algebra compatibility, and non-scalar inverse-limit
matrix action in `Matrix (Fin 3) (Fin 3) (projLimRing _ uplTowerThree.stepS)`. -/
theorem uplTowerThree_nonscalar :
    (∀ k, Function.Surjective (projEval (fun m ↦ ZMod (3 ^ (m + 1))) uplTowerThree.stepS k)) ∧
      (∀ k s, uplTowerThree.stepR k (uplTowerThree.algAt (k + 1) s) =
        uplTowerThree.algAt k (uplTowerThree.stepS k s)) ∧
      (∃ r : projLimRing (fun m ↦ DualNumber (ZMod (3 ^ (m + 1)))) uplTowerThree.stepR,
        projEval (fun m ↦ ZMod (3 ^ (m + 1))) uplTowerThree.stepS 0
          (patchedLimAct uplTowerThree.stepS uplTowerThree.stepR uplTowerThree.actAt
            uplTowerThree_compat r 0 2) = 1 ∧
        projEval (fun m ↦ ZMod (3 ^ (m + 1))) uplTowerThree.stepS 0
          (patchedLimAct uplTowerThree.stepS uplTowerThree.stepR uplTowerThree.actAt
            uplTowerThree_compat r 1 0) = 0) ∧
      (seqTruncStep uplTowerThree 0 ![1, 2, 0]).cycVec 1 = 2 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro k
    exact projEval_surjective (S := fun m ↦ ZMod (3 ^ (m + 1))) uplTowerThree.stepS
      (fun m ↦ ZMod.castHom_surjective ⟨3, pow_succ 3 (m + 1)⟩) k
  · intro k s
    ext
    · simp [uplTowerThree, dualRingMap]
    · simp [uplTowerThree, dualRingMap]
  · let epsLim : projLimRing (fun m ↦ DualNumber (ZMod (3 ^ (m + 1)))) uplTowerThree.stepR :=
      mkProjLim (S := fun m ↦ DualNumber (ZMod (3 ^ (m + 1)))) uplTowerThree.stepR
        (fun _ ↦ DualNumber.eps) (fun m ↦ dualRingMap_eps _)
    refine ⟨epsLim, ?_, ?_⟩
    · change uplTowerThree.actAt 0 DualNumber.eps 0 2 = 1
      simp [uplTowerThree, unipThreeMat]
    · change uplTowerThree.actAt 0 DualNumber.eps 1 0 = 0
      simp [uplTowerThree, unipThreeMat]

/-- Second closed ground producer for `ProjectivePatchSeq`: $5$-adic rank-`2` Borel shear tower over
`S k = ZMod (5 ^ (k + 1))` and `R k = DualNumber (ZMod (5 ^ (k + 1)))`. -/
def uplTowerFive :
    ProjectivePatchSeq (Fin 2) (fun k ↦ ZMod (5 ^ (k + 1)))
      (fun k ↦ DualNumber (ZMod (5 ^ (k + 1)))) where
  stepS k := ZMod.castHom ⟨5, pow_succ 5 (k + 1)⟩ (ZMod (5 ^ (k + 1)))
  stepR k := dualRingMap (ZMod.castHom ⟨5, pow_succ 5 (k + 1)⟩ (ZMod (5 ^ (k + 1))))
  algAt k := TrivSqZeroExt.inlHom (ZMod (5 ^ (k + 1))) (ZMod (5 ^ (k + 1)))
  actAt k := nilpotentDualAct (shearTwoMat (ZMod (5 ^ (k + 1))))
    (shearTwoMat_sq (ZMod (5 ^ (k + 1))))

/-- Ground verification for the $5$-adic tower `uplTowerFive`, exercising `stepS`, `stepR`, `algAt`,
and non-scalar off-diagonal shear entries of `actAt`. -/
theorem uplTowerFive_nonscalar :
    (∀ k, Function.Surjective (projEval (fun m ↦ ZMod (5 ^ (m + 1))) uplTowerFive.stepS k)) ∧
      (∀ k s, uplTowerFive.stepR k (uplTowerFive.algAt (k + 1) s) =
        uplTowerFive.algAt k (uplTowerFive.stepS k s)) ∧
      (seqTruncStep uplTowerFive 0 ![2, 3]).actHom DualNumber.eps 0 1 = 1 ∧
      uplTowerFive.actAt 0 DualNumber.eps 1 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact projEval_surjective (S := fun m ↦ ZMod (5 ^ (m + 1))) uplTowerFive.stepS
      (fun m ↦ ZMod.castHom_surjective ⟨5, pow_succ 5 (m + 1)⟩) k
  · intro k s
    ext
    · simp [uplTowerFive, dualRingMap]
    · simp [uplTowerFive, dualRingMap]
  · simp [seqTruncStep, uplTowerFive, shearTwoMat]
  · have h10 : (1 : Fin 2) ≠ 0 := by
      intro h
      exact absurd (congrArg Fin.val h) (by norm_num)
    simp [uplTowerFive, shearTwoMat, h10]

/-! ### 5. Sharpness and Obstruction Theorems -/

/-- Obstruction 1 (Infinite State Space Pigeonhole Failure): when finiteness `[Finite X]` of the
truncated Artinian patching state space is dropped by taking `X = ℕ` and `α = id`, no two distinct
indices stabilize and zero constant infinite fibers exist. -/
theorem infinite_state_pigeonhole_fails :
    (∀ i j : ℕ, i ≠ j → (id : ℕ → ℕ) i ≠ (id : ℕ → ℕ) j) ∧
      ¬ ∃ (J : Set ℕ) (x₀ : ℕ), J.Infinite ∧ ∀ n ∈ J, (id : ℕ → ℕ) n = x₀ := by
  refine ⟨fun _ _ hij ↦ hij, ?_⟩
  rintro ⟨J, x₀, hJinf, hconst⟩
  have hsub : J ⊆ {x₀} := fun n hn ↦ hconst n hn
  exact hJinf ((Set.finite_singleton x₀).subset hsub)

private theorem int_eq_zero_of_two_pow_dvd {b : ℤ}
    (hb : ∀ m : ℕ, ∃ c : ℤ, b = (2 : ℤ) ^ m * c) : b = 0 := by
  have hnonneg : ∀ {a : ℤ}, 0 ≤ a → (∀ m : ℕ, ∃ c : ℤ, a = (2 : ℤ) ^ m * c) → a = 0 := by
    intro a ha hdiv
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    by_cases hn : n = 0
    · simp [hn]
    · have hnpos : 0 < (n : ℤ) := by omega
      obtain ⟨c, hc⟩ := hdiv n
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
      have hc1 : 1 ≤ c := by nlinarith
      have hlt : (n : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      nlinarith
  rcases le_total 0 b with hpos | hneg
  · exact hnonneg hpos hb
  · have hneg' : 0 ≤ -b := neg_nonneg.mpr hneg
    have hdiv' : ∀ m : ℕ, ∃ c : ℤ, -b = (2 : ℤ) ^ m * c := by
      intro m
      obtain ⟨c, hc⟩ := hb m
      exact ⟨-c, by rw [hc, mul_neg]⟩
    exact neg_eq_zero.mp (hnonneg hneg' hdiv')

/-- Projective-limit additive subgroup `projLimAdd M stepM` inside `∀ k, M k` for an inverse system
of abelian groups `(M, stepM)`. -/
def projLimAdd (M : ℕ → Type*) [∀ k, AddCommGroup (M k)]
    (stepM : ∀ k, M (k + 1) →+ M k) : AddSubgroup (∀ k, M k) where
  carrier := {f | ∀ k, stepM k (f (k + 1)) = f k}
  add_mem' {f g} hf hg k := by
    change stepM k (f (k + 1) + g (k + 1)) = f k + g k
    rw [map_add, hf k, hg k]
  zero_mem' k := map_zero (stepM k)
  neg_mem' {f} hf k := by
    change stepM k (-f (k + 1)) = -f k
    rw [map_neg, hf k]

/-- Level-`k` evaluation homomorphism `projLimAdd M stepM →+ M k`. -/
def projAddEval (M : ℕ → Type*) [∀ k, AddCommGroup (M k)]
    (stepM : ∀ k, M (k + 1) →+ M k) (k : ℕ) : projLimAdd M stepM →+ M k where
  toFun x := x.1 k
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Non-surjective multiplication-by-`2` transition homomorphism `x ↦ 2 * x` on `ℤ`. -/
def mulTwoStep : ℤ →+ ℤ where
  toFun x := 2 * x
  map_zero' := mul_zero 2
  map_add' x y := mul_add 2 x y

/-- Zero membership and evaluation sanity witness for `projLimAdd`, `projAddEval`, and
`mulTwoStep`. -/
theorem zero_mem_projLimAdd_mulTwo :
    (0 : ∀ _ : ℕ, ℤ) ∈ projLimAdd (fun _ ↦ ℤ) (fun _ ↦ mulTwoStep) ∧
      projAddEval (fun _ ↦ ℤ) (fun _ ↦ mulTwoStep) 0 0 = 0 :=
  ⟨fun _ ↦ rfl, rfl⟩

/-- Obstruction 2A (Non-Surjective `x ↦ 2 * x` Inverse-Limit Collapse): the projective system
`ℤ → ℤ` with non-surjective multiplication-by-`2` transition maps collapses `projLimAdd` to `{0}`,
failing to surject onto `ℤ` and onto `ZMod 3`. -/
theorem projLimAdd_mulTwo_eq_zero :
    (∀ x : projLimAdd (fun _ ↦ ℤ) (fun _ ↦ mulTwoStep), x = 0) ∧
      ¬ Function.Surjective (projAddEval (fun _ ↦ ℤ) (fun _ ↦ mulTwoStep) 0) ∧
      ¬ Function.Surjective
          ((Int.castAddHom (ZMod 3)).comp (projAddEval (fun _ ↦ ℤ) (fun _ ↦ mulTwoStep) 0)) := by
  have hzero : ∀ x : projLimAdd (fun _ ↦ ℤ) (fun _ ↦ mulTwoStep), x = 0 := by
    intro x
    ext k
    have hpow : ∀ m : ℕ, x.1 k = (2 : ℤ) ^ m * x.1 (k + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hidx : k + (m + 1) = k + m + 1 := (Nat.add_assoc k m 1).symm
        have hstep : 2 * x.1 (k + m + 1) = x.1 (k + m) := x.2 (k + m)
        rw [hidx, ih, ← hstep, pow_succ]
        ring
    exact int_eq_zero_of_two_pow_dvd (fun m ↦ ⟨x.1 (k + m), hpow m⟩)
  refine ⟨hzero, ?_, ?_⟩
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj 1
    rw [hzero x, map_zero] at hx
    omega
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj 1
    rw [hzero x, map_zero] at hx
    have : Fact (1 < 3) := ⟨by norm_num⟩
    exact zero_ne_one hx

/-- Non-surjective unital ring homomorphism `(a, b) ↦ (a, 2 * b)` on `DualNumber ℤ`. -/
def doubleTangentHom : DualNumber ℤ →+* DualNumber ℤ where
  toFun x := TrivSqZeroExt.inl (TrivSqZeroExt.fst x) +
    TrivSqZeroExt.inr (2 * TrivSqZeroExt.snd x)
  map_one' := by
    ext
    · simp
    · simp
  map_mul' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr]
      ring
  map_zero' := by
    ext
    · simp
    · simp
  map_add' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr]
      ring

/-- Action of `doubleTangentHom` on the dual-number generator `DualNumber.eps`. -/
theorem doubleTangentHom_eps :
    doubleTangentHom DualNumber.eps = TrivSqZeroExt.inr 2 := by
  ext
  · simp [doubleTangentHom]
  · simp [doubleTangentHom]

/-- Obstruction 2B (Non-Surjective Ring Transition Deficit on `projLimRing`): in the projective
system of commutative rings `DualNumber ℤ` with transition maps `doubleTangentHom`, the nilpotent
tangent coordinate of every element in `projLimRing` collapses to `0` and `projEval ... 0` fails to
be surjective. -/
theorem not_surjective_projEval_doubleTangent :
    (∀ (x : projLimRing (fun _ ↦ DualNumber ℤ) (fun _ ↦ doubleTangentHom)) (k : ℕ),
      TrivSqZeroExt.snd (projEval (fun _ ↦ DualNumber ℤ) (fun _ ↦ doubleTangentHom) k x) = 0) ∧
      ¬ Function.Surjective
          (projEval (fun _ ↦ DualNumber ℤ) (fun _ ↦ doubleTangentHom) 0) := by
  have hsnd : ∀ (x : projLimRing (fun _ ↦ DualNumber ℤ) (fun _ ↦ doubleTangentHom)) (k : ℕ),
      TrivSqZeroExt.snd (projEval (fun _ ↦ DualNumber ℤ) (fun _ ↦ doubleTangentHom) k x) = 0 := by
    intro x k
    have hpow : ∀ m : ℕ, TrivSqZeroExt.snd (x.1 k) =
        (2 : ℤ) ^ m * TrivSqZeroExt.snd (x.1 (k + m)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hidx : k + (m + 1) = k + m + 1 := (Nat.add_assoc k m 1).symm
        have hstep : 2 * TrivSqZeroExt.snd (x.1 (k + m + 1)) = TrivSqZeroExt.snd (x.1 (k + m)) :=
          (zero_add (2 * TrivSqZeroExt.snd (x.1 (k + m + 1)))).symm.trans
            (congrArg TrivSqZeroExt.snd (x.2 (k + m)))
        rw [hidx, ih, ← hstep, pow_succ]
        ring
    exact int_eq_zero_of_two_pow_dvd (fun m ↦ ⟨TrivSqZeroExt.snd (x.1 (k + m)), hpow m⟩)
  refine ⟨hsnd, ?_⟩
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj DualNumber.eps
  have h0 :
      TrivSqZeroExt.snd (projEval (fun _ ↦ DualNumber ℤ) (fun _ ↦ doubleTangentHom) 0 x) = 1 := by
    rw [hx]
    rfl
  have hz := hsnd x 0
  omega

/-- Obstruction 3 (Taylor–Wiles Variable Deficit Obstruction): if the number of diamond variables
strictly falls short of `C.auxPrimes` (or of the framed presentation excess `C.frameVars + genCnt`),
the numerical dimension balance `dim S_∞ = dim R_∞` fails. -/
theorem twBalance_fails_of_var_deficit (C : TaylorWilesCount) :
    (C.diamondVars < C.auxPrimes →
      twRingDim C < twDefDim C ∧
        twRingDim C ≠ twDefDim C ∧
        (twRingDim C : ℤ) ≠ (twLocDim C : ℤ) + (C.auxPrimes : ℤ) - (C.frameVars : ℤ)) ∧
      ∀ genCnt : ℕ, C.diamondVars < C.frameVars + genCnt →
        twRingDim C ≠ twLocDim C + genCnt := by
  refine ⟨?_, ?_⟩
  · intro hlt
    have hdim_lt : twRingDim C < twDefDim C := by
      unfold twRingDim twDefDim
      omega
    refine ⟨hdim_lt, ne_of_lt hdim_lt, ?_⟩
    intro heq
    have hloc : (twLocDim C : ℤ) = (C.baseDim : ℤ) + (C.frameVars : ℤ) := by
      simp [twLocDim]
    have hring : (twRingDim C : ℤ) = (C.baseDim : ℤ) + (C.diamondVars : ℤ) := by
      simp [twRingDim]
    omega
  · intro genCnt hlt heq
    unfold twRingDim twLocDim at heq
    omega

/-- Obstruction 4 (Scalar Matrix Proxy Non-Cyclicity Obstruction): if the representation `P.actHom`
on a rank-`3` free module `Fin 3 → S` over a nontrivial ring `S` takes values solely in scalar
diagonal matrices and `P.cycVec 1 = 0`, then the entire `R`-orbit of `P.cycVec` vanishes in
coordinate `1` and fails to surject onto `Fin 3 → S`. -/
theorem not_surjective_orbit_of_diag_act {S R Q : Type*} [CommRing S] [Nontrivial S]
    [CommRing R] [CommRing Q] (P : PatchTruncStep (Fin 3) S R Q)
    (hscalar : ∀ r : R, ∃ s : S, P.actHom r = Matrix.diagonal (fun _ ↦ s))
    (hcyc : P.cycVec 1 = 0) :
    (∀ r : R, patchTruncOrbit P r 1 = 0) ∧ ¬ Function.Surjective (patchTruncOrbit P) := by
  have horb : ∀ r : R, patchTruncOrbit P r 1 = 0 := by
    intro r
    obtain ⟨s, hs⟩ := hscalar r
    simp [patchTruncOrbit, patchTruncLin_apply, hs, Matrix.mulVec_diagonal, hcyc]
  refine ⟨horb, ?_⟩
  intro hsurj
  obtain ⟨r, hr⟩ := hsurj ![0, 1, 0]
  have h1 : patchTruncOrbit P r 1 = 1 := congrFun hr 1
  rw [horb r] at h1
  exact zero_ne_one h1

end GroundProducersAndObstructions

end NumberTheory.GaloisDeformation.UltraprodPatchLim
