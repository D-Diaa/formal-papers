module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.DirectSum.Internal

import TauCeti.Algebra.DirectSum.Exact

/-!
# Exactness, Submodule Quotients, and Fiber Regrouping of Direct Sums

This file establishes three foundational constructions for external direct sums:
1. Componentwise exactness of induced additive homomorphisms `DirectSum.map f` and `DirectSum.map g`
   on families of additive commutative monoids (`DirectSum.exact_map_iff`), requiring neither
   additive inverses nor module scalar actions.
2. Short exactness of the componentwise submodule inclusion `TauCeti.DirectSum.piInclusion N` and
   componentwise quotient projection `DirectSum.lmap fun i ↦ (N i).mkQ`, together with the explicit
   `R`-linear isomorphism `DirectSum.quotientPiSubmoduleEquiv` identifying the quotient of a direct
   sum by a direct sum of submodules with the direct sum of the component quotients.
3. The computable, universe-polymorphic `R`-linear fiber regrouping equivalence
   `DirectSum.sigmaFiberLinearEquiv` grouping `⨁ i, M i` along the fibers of an arbitrary map of
   index types `f : ι → κ`.

## Main declarations

* `DirectSum.exact_map_iff`: `(DirectSum.map f, DirectSum.map g)` is exact if and only if
  `(f i, g i)` is exact for every `i`.
* `DirectSum.range_piInclusion`: the range of `TauCeti.DirectSum.piInclusion N` equals
  `TauCeti.DirectSum.piSubmodule N`.
* `DirectSum.piSubmodule_eq_ker_lmap_mkQ`: `TauCeti.DirectSum.piSubmodule N` equals the kernel of
  the componentwise quotient map `DirectSum.lmap fun i ↦ (N i).mkQ`.
* `DirectSum.lmap_mkQ_surjective`: the componentwise quotient map
  `DirectSum.lmap fun i ↦ (N i).mkQ` is surjective.
* `DirectSum.exact_piInclusion_lmap_mkQ`: `TauCeti.DirectSum.piInclusion N` and
  `DirectSum.lmap fun i ↦ (N i).mkQ` form an exact pair.
* `DirectSum.quotientPiSubmoduleEquiv`: explicit `R`-linear equivalence
  `((⨁ i, M i) ⧸ TauCeti.DirectSum.piSubmodule N) ≃ₗ[R] ⨁ i, (M i ⧸ N i)`.
* `DirectSum.sigmaFiberLinearEquiv`: computable `R`-linear equivalence
  `(⨁ i, M i) ≃ₗ[R] ⨁ (j : κ) (i : {i : ι // f i = j}), M i` regrouping a direct sum along the
  fibers of `f : ι → κ`.

* `DirectSum.exact_map_iff_witness_pos`, `DirectSum.exact_map_iff_witness_neg`,
  `DirectSum.quotientPiSubmoduleEquiv_witness`, `DirectSum.sigmaFiberLinearEquiv_witness`:
  active positive and negative non-vacuity witnesses on nontrivial `ℤ`-modules.
-/

public section

open scoped DirectSum

namespace DirectSum

section ExactMap

variable {ι : Type*} {M N P : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, AddCommMonoid (P i)]
  {f : ∀ i, M i →+ N i} {g : ∀ i, N i →+ P i}

/-- A pair of componentwise additive monoid homomorphisms on external direct sums is exact if and
only if every component pair is exact. -/
theorem exact_map_iff :
    Function.Exact (DirectSum.map f) (DirectSum.map g) ↔ ∀ i, Function.Exact (f i) (g i) :=
  DirectSum.exact_lmap_iff (R := ℕ)
    (f := fun i ↦ (f i).toNatLinearMap) (g := fun i ↦ (g i).toNatLinearMap)

end ExactMap

section PiSubmoduleSemiring

variable {R ι : Type*} [Semiring R] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- The range of the canonical componentwise inclusion `TauCeti.DirectSum.piInclusion N` is
`TauCeti.DirectSum.piSubmodule N`. -/
@[simp]
theorem range_piInclusion (N : ∀ i, Submodule R (M i)) :
    LinearMap.range (TauCeti.DirectSum.piInclusion N) = TauCeti.DirectSum.piSubmodule N := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [← TauCeti.DirectSum.piSubmoduleEquiv_apply]
    exact (TauCeti.DirectSum.piSubmoduleEquiv N y).2
  · intro hx
    refine ⟨(TauCeti.DirectSum.piSubmoduleEquiv N).symm ⟨x, hx⟩, ?_⟩
    rw [← TauCeti.DirectSum.piSubmoduleEquiv_apply, LinearEquiv.apply_symm_apply]

end PiSubmoduleSemiring

section QuotientPiSubmodule

variable {R ι : Type*} [Ring R] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- The submodule `TauCeti.DirectSum.piSubmodule N` of elements with coordinates in `N i` equals the
kernel of the componentwise quotient map `DirectSum.lmap fun i ↦ (N i).mkQ`. -/
theorem piSubmodule_eq_ker_lmap_mkQ (N : ∀ i, Submodule R (M i)) :
    TauCeti.DirectSum.piSubmodule N = LinearMap.ker (DirectSum.lmap fun i ↦ (N i).mkQ) := by
  ext x
  simp [LinearMap.mem_ker, DirectSum.ext_iff]

/-- The componentwise quotient map `DirectSum.lmap fun i ↦ (N i).mkQ` on an external direct sum of
modules is surjective. -/
theorem lmap_mkQ_surjective (N : ∀ i, Submodule R (M i)) :
    Function.Surjective (DirectSum.lmap fun i ↦ (N i).mkQ) :=
  (DirectSum.lmap_surjective fun i ↦ (N i).mkQ).mpr fun i ↦ Submodule.mkQ_surjective (N i)

/-- The canonical componentwise inclusion `TauCeti.DirectSum.piInclusion N` and the componentwise
quotient projection `DirectSum.lmap fun i ↦ (N i).mkQ` form an exact pair. -/
theorem exact_piInclusion_lmap_mkQ (N : ∀ i, Submodule R (M i)) :
    Function.Exact (TauCeti.DirectSum.piInclusion N) (DirectSum.lmap fun i ↦ (N i).mkQ) := by
  rw [LinearMap.exact_iff, ← piSubmodule_eq_ker_lmap_mkQ, range_piInclusion]

/-- Private helper constructing the inverse linear map from `⨁ i, (M i ⧸ N i)` to
`(⨁ i, M i) ⧸ TauCeti.DirectSum.piSubmodule N` when `DecidableEq ι` is available. -/
private def quotientPiSubmoduleInv [DecidableEq ι] (N : ∀ i, Submodule R (M i)) :
    (⨁ i, (M i ⧸ N i)) →ₗ[R] (⨁ i, M i) ⧸ TauCeti.DirectSum.piSubmodule N :=
  DirectSum.toModule R ι ((⨁ i, M i) ⧸ TauCeti.DirectSum.piSubmodule N) fun i ↦
    (N i).liftQ ((TauCeti.DirectSum.piSubmodule N).mkQ.comp (DirectSum.lof R ι M i)) <| by
      intro m hm
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact TauCeti.DirectSum.lof_mem_piSubmodule N i ⟨m, hm⟩

/-- The canonical `R`-linear equivalence between the quotient of an external direct sum `⨁ i, M i`
by `TauCeti.DirectSum.piSubmodule N` and the direct sum `⨁ i, (M i ⧸ N i)` of the component
quotient modules. -/
noncomputable def quotientPiSubmoduleEquiv (N : ∀ i, Submodule R (M i)) :
    ((⨁ i, M i) ⧸ TauCeti.DirectSum.piSubmodule N) ≃ₗ[R] ⨁ i, (M i ⧸ N i) :=
  LinearEquiv.ofLinearMap
    ((TauCeti.DirectSum.piSubmodule N).liftQ (DirectSum.lmap fun i ↦ (N i).mkQ)
      (piSubmodule_eq_ker_lmap_mkQ N).le)
    (by
      classical
      exact quotientPiSubmoduleInv N)
    (by
      classical
      ext i m
      simp [quotientPiSubmoduleInv])
    (by
      classical
      ext i m
      simp [quotientPiSubmoduleInv])

/-- The forward underlying `R`-linear map of `DirectSum.quotientPiSubmoduleEquiv N` is the quotient
lift of `DirectSum.lmap fun i ↦ (N i).mkQ`. -/
theorem quotientPiSubmoduleEquiv_def (N : ∀ i, Submodule R (M i)) :
    (quotientPiSubmoduleEquiv N).toLinearMap =
      (TauCeti.DirectSum.piSubmodule N).liftQ (DirectSum.lmap fun i ↦ (N i).mkQ)
        (piSubmodule_eq_ker_lmap_mkQ N).le := by
  rfl

/-- Evaluating `DirectSum.quotientPiSubmoduleEquiv N` on the coset of `x : ⨁ i, M i` applies the
componentwise quotient projection `DirectSum.lmap fun i ↦ (N i).mkQ`. -/
@[simp, grind =]
theorem quotientPiSubmoduleEquiv_mk (N : ∀ i, Submodule R (M i)) (x : ⨁ i, M i) :
    quotientPiSubmoduleEquiv N (Submodule.Quotient.mk x) =
      DirectSum.lmap (fun i ↦ (N i).mkQ) x := by
  rfl

/-- Coordinatewise formula for `DirectSum.quotientPiSubmoduleEquiv N` on a quotient coset: its
`i`-th component is the coset `Submodule.Quotient.mk (x i)` in `M i ⧸ N i`. -/
@[grind =]
theorem quotientPiSubmoduleEquiv_apply_mk (N : ∀ i, Submodule R (M i)) (x : ⨁ i, M i) (i : ι) :
    quotientPiSubmoduleEquiv N (Submodule.Quotient.mk x) i = Submodule.Quotient.mk (x i) := by
  rfl

/-- The inverse of `DirectSum.quotientPiSubmoduleEquiv N` sends the `i`-th linear generator of a
coset `Submodule.Quotient.mk m` to the coset of `DirectSum.lof R ι M i m`. -/
@[simp, grind =]
theorem quotientPiSubmoduleEquiv_symm_lof [DecidableEq ι] (N : ∀ i, Submodule R (M i)) (i : ι)
    (m : M i) :
    (quotientPiSubmoduleEquiv N).symm
        (DirectSum.lof R ι (fun i ↦ M i ⧸ N i) i (Submodule.Quotient.mk m)) =
      Submodule.Quotient.mk (DirectSum.lof R ι M i m) := by
  rw [LinearEquiv.symm_apply_eq, quotientPiSubmoduleEquiv_mk, DirectSum.lmap_lof,
    Submodule.mkQ_apply]

/-- The inverse of `DirectSum.quotientPiSubmoduleEquiv N` sends the `i`-th additive generator of a
coset `Submodule.Quotient.mk m` to the coset of `DirectSum.of M i m`. -/
@[simp, grind =]
theorem quotientPiSubmoduleEquiv_symm_of [DecidableEq ι] (N : ∀ i, Submodule R (M i)) (i : ι)
    (m : M i) :
    (quotientPiSubmoduleEquiv N).symm
        (DirectSum.of (fun i ↦ M i ⧸ N i) i (Submodule.Quotient.mk m)) =
      Submodule.Quotient.mk (DirectSum.of M i m) :=
  quotientPiSubmoduleEquiv_symm_lof N i m

end QuotientPiSubmodule

section SigmaFiber

universe v

/-- Computable `R`-linear equivalence regrouping an external direct sum `⨁ i, M i` along the fibers
of an arbitrary index map `f : ι → κ`. -/
def sigmaFiberLinearEquiv (R : Type*) [Semiring R] {ι κ : Type*} [DecidableEq κ] (f : ι → κ)
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (⨁ i, M i) ≃ₗ[R] ⨁ (j : κ) (i : {i : ι // f i = j}), M i :=
  (DirectSum.lequivCongrLeft R (Equiv.sigmaFiberEquiv f).symm).trans
    (DirectSum.sigmaLcurryEquiv R (δ := fun j (i : {i : ι // f i = j}) ↦ M i))

/-- Definitional factorization of `DirectSum.sigmaFiberLinearEquiv` as fiber-reindexing followed by
sigma currying. -/
theorem sigmaFiberLinearEquiv_def (R : Type*) [Semiring R] {ι κ : Type*} [DecidableEq κ]
    (f : ι → κ) {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    sigmaFiberLinearEquiv R f (M := M) =
      (DirectSum.lequivCongrLeft R (Equiv.sigmaFiberEquiv f).symm).trans
        (DirectSum.sigmaLcurryEquiv R (δ := fun j (i : {i : ι // f i = j}) ↦ M i)) := by
  rfl

/-- Compatibility of `DirectSum.sigmaFiberLinearEquiv` with the underlying additive equivalence
`DirectSum.sigmaFiberAddEquiv`. -/
theorem sigmaFiberLinearEquiv_toAddEquiv (R : Type*) [Semiring R] {ι κ : Type v} [DecidableEq κ]
    (f : ι → κ) {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (sigmaFiberLinearEquiv R f (M := M)).toAddEquiv = DirectSum.sigmaFiberAddEquiv f := by
  ext x j i
  rfl

/-- Coordinatewise evaluation of `DirectSum.sigmaFiberLinearEquiv` at a fiber index. -/
@[simp, grind =]
theorem sigmaFiberLinearEquiv_apply (R : Type*) [Semiring R] {ι κ : Type*} [DecidableEq κ]
    (f : ι → κ) {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (x : ⨁ i, M i) (j : κ) (i : {i : ι // f i = j}) :
    sigmaFiberLinearEquiv R f x j i = x i := by
  rfl

/-- Coordinatewise evaluation of `(DirectSum.sigmaFiberLinearEquiv R f).symm` at `i : ι`. -/
@[simp, grind =]
theorem sigmaFiberLinearEquiv_symm_apply (R : Type*) [Semiring R] {ι κ : Type*} [DecidableEq κ]
    (f : ι → κ) {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (y : ⨁ (j : κ) (i : {i : ι // f i = j}), M i) (i : ι) :
    (sigmaFiberLinearEquiv R f).symm y i = y (f i) ⟨i, rfl⟩ := by
  rfl

/-- `DirectSum.sigmaFiberLinearEquiv` sends the linear generator `DirectSum.lof R ι M i m` to the
nested fiber generator over `f i` at `⟨i, rfl⟩`. -/
@[simp, grind =]
theorem sigmaFiberLinearEquiv_lof (R : Type*) [Semiring R] {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] (f : ι → κ) {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (i : ι) (m : M i) :
    sigmaFiberLinearEquiv R f (DirectSum.lof R ι M i m) =
      DirectSum.lof R κ (fun j ↦ ⨁ k : {i : ι // f i = j}, M k) (f i)
        (DirectSum.lof R {k : ι // f k = f i} (fun k ↦ M k) ⟨i, rfl⟩ m) := by
  let k : (j : κ) × {k : ι // f k = j} := ⟨f i, ⟨i, rfl⟩⟩
  exact (congrArg (DirectSum.sigmaLcurryEquiv R (δ := fun j (k : {i : ι // f i = j}) ↦ M k))
    (DirectSum.lequivCongrLeft_lof R (e := (Equiv.sigmaFiberEquiv f).symm)
      (k := k) rfl m m rfl)).trans
    (DirectSum.sigmaCurry_of (δ := fun j (k : {i : ι // f i = j}) ↦ M k) k m)

/-- `DirectSum.sigmaFiberLinearEquiv` sends the additive generator `DirectSum.of M i m` to the
nested fiber generator over `f i` at `⟨i, rfl⟩`. -/
@[simp, grind =]
theorem sigmaFiberLinearEquiv_of (R : Type*) [Semiring R] {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] (f : ι → κ) {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (i : ι) (m : M i) :
    sigmaFiberLinearEquiv R f (DirectSum.of M i m) =
      DirectSum.of (fun j ↦ ⨁ k : {i : ι // f i = j}, M k) (f i)
        (DirectSum.of (fun k : {k : ι // f k = f i} ↦ M k) ⟨i, rfl⟩ m) :=
  sigmaFiberLinearEquiv_lof R f i m

/-- The inverse of `DirectSum.sigmaFiberLinearEquiv` sends a nested linear fiber generator at
`(j, i)` back to `DirectSum.lof R ι M i m`. -/
@[simp, grind =]
theorem sigmaFiberLinearEquiv_symm_lof_lof (R : Type*) [Semiring R] {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] (f : ι → κ) {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (j : κ) (i : {k : ι // f k = j}) (m : M i) :
    (sigmaFiberLinearEquiv R f).symm
        (DirectSum.lof R κ (fun j ↦ ⨁ k : {i : ι // f i = j}, M k) j
          (DirectSum.lof R {k : ι // f k = j} (fun k ↦ M k) i m)) =
      DirectSum.lof R ι M i m := by
  obtain ⟨i, rfl⟩ := i
  rw [LinearEquiv.symm_apply_eq, sigmaFiberLinearEquiv_lof]

/-- The inverse of `DirectSum.sigmaFiberLinearEquiv` sends a nested additive fiber generator at
`(j, i)` back to `DirectSum.of M i m`. -/
@[simp, grind =]
theorem sigmaFiberLinearEquiv_symm_of_of (R : Type*) [Semiring R] {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] (f : ι → κ) {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (j : κ) (i : {k : ι // f k = j}) (m : M i) :
    (sigmaFiberLinearEquiv R f).symm
        (DirectSum.of (fun j ↦ ⨁ k : {i : ι // f i = j}, M k) j
          (DirectSum.of (fun k : {i : ι // f i = j} ↦ M k) i m)) =
      DirectSum.of M i m :=
  sigmaFiberLinearEquiv_symm_lof_lof R f j i m

end SigmaFiber

section NonVacuityWitnesses

/-- Positive non-vacuity witness for `DirectSum.exact_map_iff` on nontrivial `ℤ`-modules indexed by
`Bool`, with both direct-sum maps nonzero. -/
theorem exact_map_iff_witness_pos :
    let intFamily : Bool → Type := fun _ ↦ ℤ
    Nontrivial (DirectSum Bool intFamily) ∧
      ∃ (f g : ∀ b, intFamily b →+ intFamily b),
        DirectSum.map f ≠ 0 ∧ DirectSum.map g ≠ 0 ∧
          Function.Exact (DirectSum.map f) (DirectSum.map g) := by
  intro intFamily
  refine ⟨⟨DirectSum.of (fun _ : Bool ↦ ℤ) false 1, 0, fun h ↦ by
    simpa using congr($h false)⟩, ?_⟩
  let f : ∀ _ : Bool, ℤ →+ ℤ := fun b ↦ if b then 0 else AddMonoidHom.id ℤ
  let g : ∀ _ : Bool, ℤ →+ ℤ := fun b ↦ if b then AddMonoidHom.id ℤ else 0
  refine ⟨f, g, ?_, ?_, DirectSum.exact_map_iff.mpr fun b ↦ ?_⟩
  · intro hf
    have h0 : DirectSum.map f (DirectSum.of (fun _ : Bool ↦ ℤ) false 1) false = 0 := by
      simpa using congr($(congrFun (congrArg DFunLike.coe hf)
        (DirectSum.of (fun _ : Bool ↦ ℤ) false 1)) false)
    simp [f] at h0
  · intro hg
    have h0 : DirectSum.map g (DirectSum.of (fun _ : Bool ↦ ℤ) true 1) true = 0 := by
      simpa using congr($(congrFun (congrArg DFunLike.coe hg)
        (DirectSum.of (fun _ : Bool ↦ ℤ) true 1)) true)
    simp [g] at h0
  · cases b <;> intro y <;> simp [intFamily, f, g, eq_comm]

/-- Negative non-vacuity witness for `DirectSum.exact_map_iff` on `Bool → ℤ`: a nonzero chain
complex `(DirectSum.map g).comp (DirectSum.map f) = 0` that fails to be exact. -/
theorem exact_map_iff_witness_neg :
    let intFamily : Bool → Type := fun _ ↦ ℤ
    ∃ (f g : ∀ b, intFamily b →+ intFamily b),
      DirectSum.map f ≠ 0 ∧
        (DirectSum.map g).comp (DirectSum.map f) = 0 ∧
        ¬ Function.Exact (DirectSum.map f) (DirectSum.map g) := by
  intro intFamily
  let dbl : ℤ →+ ℤ :=
    { toFun := fun n ↦ 2 * n
      map_zero' := by simp
      map_add' := fun a b ↦ by ring }
  let f : ∀ _ : Bool, ℤ →+ ℤ := fun _ ↦ dbl
  let g : ∀ _ : Bool, ℤ →+ ℤ := fun _ ↦ 0
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro hf
    have h0 : DirectSum.map f (DirectSum.of (fun _ : Bool ↦ ℤ) false 1) false = 0 := by
      simpa using congr($(congrFun (congrArg DFunLike.coe hf)
        (DirectSum.of (fun _ : Bool ↦ ℤ) false 1)) false)
    simp [f, dbl] at h0
  · ext b n
    simp [f, g]
  · rw [DirectSum.exact_map_iff]
    intro hexact
    obtain ⟨m : ℤ, hm : 2 * (m : ℤ) = 1⟩ := (hexact false (1 : ℤ)).mp rfl
    omega

/-- Nontrivial witness for `DirectSum.quotientPiSubmoduleEquiv` realizing
`(ℤ ⊕ ℤ) ⧸ (2ℤ ⊕ 3ℤ) ≃ₗ[ℤ] (ℤ ⧸ 2ℤ) ⊕ (ℤ ⧸ 3ℤ)` with a nonzero quotient class. -/
theorem quotientPiSubmoduleEquiv_witness :
    let intFamily : Bool → Type := fun _ ↦ ℤ
    let N : Bool → Submodule ℤ ℤ := fun b ↦
      Submodule.span ℤ {(if b then (3 : ℤ) else 2)}
    Nontrivial (DirectSum Bool intFamily ⧸ TauCeti.DirectSum.piSubmodule N) ∧
      ∃ q : DirectSum Bool intFamily ⧸ TauCeti.DirectSum.piSubmodule N,
        DirectSum.quotientPiSubmoduleEquiv N q ≠ 0 := by
  intro intFamily N
  let x : ⨁ _ : Bool, ℤ := DirectSum.lof ℤ Bool (fun _ ↦ ℤ) false 1
  have hnotmem : (1 : ℤ) ∉ N false := by
    change (1 : ℤ) ∈ Submodule.span ℤ {(2 : ℤ)} → False
    rw [Submodule.mem_span_singleton]
    rintro ⟨k, hk⟩
    simp only [smul_eq_mul] at hk
    omega
  have hne : DirectSum.quotientPiSubmoduleEquiv N (Submodule.Quotient.mk x) ≠ 0 := by
    intro h0
    have hfalse := congr($h0 false)
    rw [DirectSum.quotientPiSubmoduleEquiv_apply_mk, DirectSum.zero_apply,
      Submodule.Quotient.mk_eq_zero] at hfalse
    rw [show x false = 1 from DirectSum.lof_apply ℤ false 1] at hfalse
    exact hnotmem hfalse
  refine ⟨⟨Submodule.Quotient.mk x, 0, fun hq ↦ hne (by rw [hq, map_zero])⟩,
    Submodule.Quotient.mk x, hne⟩

/-- Nontrivial witness for `DirectSum.sigmaFiberLinearEquiv` regrouping `Fin 3 → ℤ` along a
two-fiber map `Fin 3 → Bool`. -/
theorem sigmaFiberLinearEquiv_witness :
    let f : Fin 3 → Bool := fun i ↦ decide (i.val < 2)
    let M : Fin 3 → Type := fun _ ↦ ℤ
    ∃ x : DirectSum (Fin 3) M,
      DirectSum.sigmaFiberLinearEquiv ℤ f x true ⟨0, rfl⟩ = 5 ∧
        DirectSum.sigmaFiberLinearEquiv ℤ f x false ⟨2, rfl⟩ = 7 := by
  intro f
  refine ⟨DirectSum.lof ℤ (Fin 3) (fun _ ↦ ℤ) 0 5 +
    DirectSum.lof ℤ (Fin 3) (fun _ ↦ ℤ) 2 7, ?_, ?_⟩ <;>
    simp only [DirectSum.sigmaFiberLinearEquiv_apply, DirectSum.add_apply, DirectSum.lof_eq_of,
      DirectSum.of_apply] <;>
    decide

end NonVacuityWitnesses

end DirectSum
