module

public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.DualNumber
public import Mathlib.RingTheory.Flat.EquationalCriterion

import Mathlib.RingTheory.DualNumber

/-!
# Flatness and Freeness Criteria over the Ring of Dual Numbers

For a commutative semiring or commutative ring `R`, the ring of dual numbers `R[ε]` (`DualNumber R`)
is the trivial square-zero extension `TrivSqZeroExt R R` generated over `R` by `eps : R[ε]` (`ε`)
with `ε ^ 2 = 0`. Building on the augmentation-ideal and self-annihilator characterizations in
`PaperLib.RingTheory.Ideal.TrivSqZeroExt.DualNumber`, we establish elementwise, tensor-product,
and equational flatness criteria for `R[ε]`-modules and prove that over `K[ε]` for a field `K`,
a module is flat if and only if `ker (ε • ·) = range (ε • ·)`, if and only if it is free.

## Main declarations

- `DualNumber.eq_fst_add_snd_eps`, `DualNumber.eps_smul_eps`,
  `DualNumber.fst_eq_zero_iff_eq_eps_mul_snd`,
  `DualNumber.exists_eq_eps_mul_of_eps_mul_eq_zero`,
  `DualNumber.eps_mul_eq_zero_iff_mem_span_eps`, `DualNumber.tfae_eps_mul_eq_zero`: coordinate
  decomposition, square-zero module action `ε • (ε • x) = 0`, and four-way `List.TFAE`
  characterization of vanishing under multiplication by `ε` over a commutative semiring `R`.
- `DualNumber.ker_mulLeft_eps_eq_span_eps`, `DualNumber.exists_tmul_of_span_eps`,
  `DualNumber.exists_eq_eps_smul_of_flat`, `DualNumber.ker_lsmul_eps_eq_range_iff`,
  `DualNumber.ker_eps_smul_eq_range_of_flat`: kernel of left multiplication by `ε`, pure-tensor
  presentation of `(ε) ⊗[R[ε]] N`, and exactness of `ε • ·` on flat `R[ε]`-modules over a
  commutative ring `R`.
- `DualNumber.spanEpsToQuotEpsBilinear`, `DualNumber.spanEpsToQuotEpsBilinear_def`,
  `DualNumber.spanEpsToQuotEpsBilinear_apply`, `DualNumber.rTensor_span_eps_injective_iff`,
  `DualNumber.rTensor_span_eps_injective_iff_ker_eq_range`, `DualNumber.epsLinearMap`,
  `DualNumber.epsLinearMap_def`, `DualNumber.epsLinearMap_apply`,
  `DualNumber.ker_epsLinearMap_eq_range_iff`: auxiliary `R[ε]`-bilinear pairing
  `(ε) × N → N ⧸ ε N`, characterization of injectivity of `(ε) ⊗[R[ε]] N → R[ε] ⊗[R[ε]] N`, and
  scalar-tower comparison for `ε`-multiplication.
- `DualNumber.flat_iff_forall_eps_smul_eq_zero`, `DualNumber.flat_iff_ker_eps_smul_eq_range`,
  `DualNumber.linearIndependent_of_isCompl_ker_eps`, `DualNumber.top_le_span_of_isCompl_ker_eps`,
  `DualNumber.free_of_flat_of_isScalarTower`, `DualNumber.free_of_flat`, `DualNumber.flat_iff_free`,
  `DualNumber.tfae_flat_free`, `DualNumber.tfae_flat_free_of_isScalarTower`: equivalence of
  flatness, exactness of multiplication by `ε`, and freeness over `K[ε]` for a field `K`.
- `DualNumber.nontrivial_span_eps`, `DualNumber.nontrivial_quotient_span_eps`,
  `DualNumber.flat_self`, `DualNumber.not_flat_span_eps`,
  `DualNumber.not_flat_quotient_span_eps`: nontriviality instances and positive/negative flatness
  witnesses over `K[ε]`.
-/

@[expose] public section

namespace DualNumber

open PaperLib.DualNumber (eps_mul_eq_zero_iff)
open TensorProduct

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring `R`, every dual number `r : R[ε]` decomposes into its scalar
component and its `eps`-multiple as `algebraMap R R[ε] r.fst + algebraMap R R[ε] r.snd * eps`. -/
theorem eq_fst_add_snd_eps (r : R[ε]) :
    r = algebraMap R R[ε] r.fst + algebraMap R R[ε] r.snd * eps := by
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Over a commutative semiring `R`, acting twice by `eps : R[ε]` on any element `x` of an
`R[ε]`-semimodule `N` gives `0`. -/
@[simp, grind =]
theorem eps_smul_eps {N : Type*} [AddCommMonoid N] [Module R[ε] N] (x : N) :
    (eps : R[ε]) • ((eps : R[ε]) • x) = 0 := by
  rw [← mul_smul, eps_mul_eps]
  exact zero_smul R[ε] x

/-- Over a commutative semiring `R`, an element `r : R[ε]` has vanishing scalar part `r.fst = 0` if
and only if `r = eps * algebraMap R R[ε] r.snd`. -/
theorem fst_eq_zero_iff_eq_eps_mul_snd (r : R[ε]) :
    r.fst = 0 ↔ r = eps * algebraMap R R[ε] r.snd := by
  constructor
  · intro hfst
    ext <;> simp [hfst, Algebra.algebraMap_eq_smul_one]
  · intro hr
    have h := congrArg TrivSqZeroExt.fst hr
    simpa using h

/-- Over a commutative semiring `R`, if `r : R[ε]` satisfies `eps * r = 0`, then `r = eps * s` for
some `s : R[ε]`. -/
theorem exists_eq_eps_mul_of_eps_mul_eq_zero {r : R[ε]} (hr : (eps : R[ε]) * r = 0) :
    ∃ s : R[ε], r = eps * s :=
  ⟨algebraMap R R[ε] r.snd,
    (fst_eq_zero_iff_eq_eps_mul_snd r).mp (eps_mul_eq_zero_iff.mp hr)⟩

/-- Over a commutative semiring `R`, left multiplication of `r : R[ε]` by `eps` vanishes if and
only if `r` belongs to `Ideal.span {eps}`. -/
theorem eps_mul_eq_zero_iff_mem_span_eps (r : R[ε]) :
    (eps : R[ε]) * r = 0 ↔ r ∈ Ideal.span ({(eps : R[ε])} : Set R[ε]) := by
  rw [eps_mul_eq_zero_iff, mem_span_eps_iff]

/-- Over a commutative semiring `R`, for any `r : R[ε]`, the following four conditions are
equivalent:
1. `eps * r = 0`;
2. `r.fst = 0`;
3. `r = eps * algebraMap R R[ε] r.snd`;
4. `r ∈ Ideal.span {eps}`. -/
theorem tfae_eps_mul_eq_zero (r : R[ε]) :
    List.TFAE
      [(eps : R[ε]) * r = 0,
       r.fst = 0,
       r = eps * algebraMap R R[ε] r.snd,
       r ∈ Ideal.span ({(eps : R[ε])} : Set R[ε])] := by
  tfae_have 1 ↔ 2 := eps_mul_eq_zero_iff
  tfae_have 2 ↔ 3 := fst_eq_zero_iff_eq_eps_mul_snd r
  tfae_have 4 ↔ 2 := mem_span_eps_iff
  tfae_finish

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, the kernel of left multiplication by `eps` on `R[ε]` equals the
principal ideal `Ideal.span {eps}`. -/
theorem ker_mulLeft_eps_eq_span_eps :
    LinearMap.ker (LinearMap.mulLeft R[ε] (eps : R[ε])) =
      Ideal.span ({(eps : R[ε])} : Set R[ε]) := by
  ext r
  simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply, eps_mul_eq_zero_iff_mem_span_eps]

/-- Over a commutative ring `R`, every element of `↥(Ideal.span {eps}) ⊗[R[ε]] N` is a pure tensor
of the form `⟨eps, _⟩ ⊗ₜ[R[ε]] x` for some `x : N`. -/
theorem exists_tmul_of_span_eps {N : Type*} [AddCommGroup N] [Module R[ε] N]
    (z : ↥(Ideal.span ({(eps : R[ε])} : Set R[ε])) ⊗[R[ε]] N) :
    ∃ x : N, z = ⟨eps, Ideal.subset_span rfl⟩ ⊗ₜ[R[ε]] x := by
  induction z using TensorProduct.inductionOn with
  | tmul a n =>
    rcases Ideal.mem_span_singleton'.mp a.2 with ⟨r, hr⟩
    have ha :
        a = r • (⟨eps, Ideal.subset_span rfl⟩ : ↥(Ideal.span ({(eps : R[ε])} : Set R[ε]))) :=
      Subtype.ext hr.symm
    refine ⟨r • n, ?_⟩
    rw [ha]
    exact smul_tmul r
      (⟨eps, Ideal.subset_span rfl⟩ : ↥(Ideal.span ({(eps : R[ε])} : Set R[ε]))) n
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨x₁, rfl⟩
    rcases ih₂ with ⟨x₂, rfl⟩
    exact ⟨x₁ + x₂, (tmul_add _ x₁ x₂).symm⟩

/-- Over a commutative ring `R`, if `N` is a flat `R[ε]`-module, every `x : N` satisfying
`eps • x = 0` is of the form `eps • y` for some `y : N`. -/
theorem exists_eq_eps_smul_of_flat {N : Type*} [AddCommGroup N] [Module R[ε] N]
    [Module.Flat R[ε] N] {x : N} (hx : (eps : R[ε]) • x = 0) :
    ∃ y : N, x = (eps : R[ε]) • y := by
  have hrel : ∑ _i : Unit, (eps : R[ε]) • x = 0 := by simpa using hx
  rcases Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun _ : Unit ↦ (eps : R[ε]))
    (x := fun _ : Unit ↦ x) hrel with ⟨k, a, y, hx_eq, ha_zero⟩
  have ha_eps : ∀ j : Fin k, ∃ s : R[ε], a () j = eps * s := fun j ↦
    exists_eq_eps_mul_of_eps_mul_eq_zero (by simpa using ha_zero j)
  choose s hs using ha_eps
  refine ⟨∑ j : Fin k, s j • y j, ?_⟩
  have hx' : x = ∑ j : Fin k, a () j • y j := hx_eq ()
  rw [hx', Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs j, mul_smul]

/-- Over a commutative ring `R`, the kernel of scalar multiplication by `eps` on an `R[ε]`-module
`N` equals its range if and only if every `x : N` with `eps • x = 0` writes as `eps • y`. -/
theorem ker_lsmul_eps_eq_range_iff {N : Type*} [AddCommGroup N] [Module R[ε] N] :
    LinearMap.ker (LinearMap.lsmul R[ε] N eps) =
      LinearMap.range (LinearMap.lsmul R[ε] N eps) ↔
      ∀ x : N, (eps : R[ε]) • x = 0 → ∃ y : N, x = (eps : R[ε]) • y := by
  constructor
  · intro h x hx
    have hx' : x ∈ LinearMap.range (LinearMap.lsmul R[ε] N eps) := by
      rw [← h]
      exact hx
    rcases hx' with ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · intro h
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.lsmul_apply]
    exact ⟨fun hx ↦ (h x hx).imp fun _ hy ↦ hy.symm, fun ⟨y, hy⟩ ↦ hy ▸ eps_smul_eps y⟩

/-- Over a commutative ring `R`, for any flat `R[ε]`-module `N`, the kernel of scalar
multiplication by `eps` equals its range. -/
theorem ker_eps_smul_eq_range_of_flat {N : Type*} [AddCommGroup N] [Module R[ε] N]
    [Module.Flat R[ε] N] :
    LinearMap.ker (LinearMap.lsmul R[ε] N eps) =
      LinearMap.range (LinearMap.lsmul R[ε] N eps) :=
  ker_lsmul_eps_eq_range_iff.mpr fun _ ↦ exists_eq_eps_smul_of_flat

/-- Over a commutative ring `R` and an `R[ε]`-module `N`, the canonical `R[ε]`-bilinear map
`↥(Ideal.span {eps}) →ₗ[R[ε]] N →ₗ[R[ε]] (N ⧸ LinearMap.range (LinearMap.lsmul R[ε] N eps))`
sending `(a, n)` to the residue class of `algebraMap R R[ε] a.1.snd • n` modulo `eps • N`. -/
def spanEpsToQuotEpsBilinear (N : Type*) [AddCommGroup N] [Module R[ε] N] :
    ↥(Ideal.span ({(eps : R[ε])} : Set R[ε])) →ₗ[R[ε]]
      N →ₗ[R[ε]] (N ⧸ LinearMap.range (LinearMap.lsmul R[ε] N eps)) where
  toFun a :=
    (Submodule.mkQ (LinearMap.range (LinearMap.lsmul R[ε] N eps))).comp
      (LinearMap.lsmul R[ε] N (algebraMap R R[ε] a.1.snd))
  map_add' a₁ a₂ := by
    ext n
    simp [map_add]
  map_smul' s a := by
    ext n
    simp only [LinearMap.comp_apply, LinearMap.lsmul_apply, RingHom.id_apply, LinearMap.smul_apply,
      Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul]
    rw [Submodule.Quotient.eq]
    have ha_fst : a.1.fst = 0 := mem_span_eps_iff.mp a.2
    have hsa_snd : (s • a).1.snd = s.fst * a.1.snd := by
      simp [ha_fst]
    rw [hsa_snd, map_mul, mul_smul]
    have hs_eq :
        s • (algebraMap R R[ε] a.1.snd • n) =
          algebraMap R R[ε] s.fst • (algebraMap R R[ε] a.1.snd • n) +
            (eps : R[ε]) • (algebraMap R R[ε] s.snd • (algebraMap R R[ε] a.1.snd • n)) := by
      conv_lhs => rw [eq_fst_add_snd_eps s]
      rw [add_smul, (commute_eps_right _).eq, mul_smul]
    rw [hs_eq, sub_add_cancel_left]
    refine Submodule.neg_mem _ ?_
    rw [LinearMap.mem_range]
    exact ⟨_, rfl⟩

/-- Definitional characterization of `DualNumber.spanEpsToQuotEpsBilinear` applied to an element of
`Ideal.span {eps}` as a composite `R[ε]`-linear map. -/
theorem spanEpsToQuotEpsBilinear_def {N : Type*} [AddCommGroup N] [Module R[ε] N]
    (a : ↥(Ideal.span ({(eps : R[ε])} : Set R[ε]))) :
    spanEpsToQuotEpsBilinear N a =
      (Submodule.mkQ (LinearMap.range (LinearMap.lsmul R[ε] N eps))).comp
        (LinearMap.lsmul R[ε] N (algebraMap R R[ε] a.1.snd)) :=
  rfl

/-- Evaluating `DualNumber.spanEpsToQuotEpsBilinear` on `(a, n)` gives the residue class of
`algebraMap R R[ε] a.1.snd • n` modulo `LinearMap.range (LinearMap.lsmul R[ε] N eps)`. -/
@[simp, grind =]
theorem spanEpsToQuotEpsBilinear_apply {N : Type*} [AddCommGroup N] [Module R[ε] N]
    (a : ↥(Ideal.span ({(eps : R[ε])} : Set R[ε]))) (n : N) :
    spanEpsToQuotEpsBilinear N a n =
      Submodule.mkQ (LinearMap.range (LinearMap.lsmul R[ε] N eps))
        (algebraMap R R[ε] a.1.snd • n) :=
  rfl

/-- Over a commutative ring `R`, the canonical base-changed inclusion
`(Ideal.span {eps}).subtype.rTensor N` is injective if and only if for every `x : N`,
`eps • x = 0` implies `x = eps • y` for some `y : N`. -/
theorem rTensor_span_eps_injective_iff {N : Type*} [AddCommGroup N] [Module R[ε] N] :
    Function.Injective ((Ideal.span ({(eps : R[ε])} : Set R[ε])).subtype.rTensor N) ↔
      ∀ x : N, (eps : R[ε]) • x = 0 → ∃ y : N, x = (eps : R[ε]) • y := by
  let epsIdeal : ↥(Ideal.span ({(eps : R[ε])} : Set R[ε])) := ⟨eps, Ideal.subset_span rfl⟩
  constructor
  · intro hinj x hx
    have hz :
        (Ideal.span ({(eps : R[ε])} : Set R[ε])).subtype.rTensor N (epsIdeal ⊗ₜ[R[ε]] x) =
          (Ideal.span ({(eps : R[ε])} : Set R[ε])).subtype.rTensor N 0 := by
      rw [LinearMap.map_zero]
      apply (TensorProduct.lid R[ε] N).injective
      simpa [epsIdeal] using hx
    have hzero : epsIdeal ⊗ₜ[R[ε]] x = 0 := hinj hz
    have hlift := congrArg (TensorProduct.lift (spanEpsToQuotEpsBilinear N)) hzero
    rw [TensorProduct.lift.tmul, LinearMap.map_zero, spanEpsToQuotEpsBilinear_apply] at hlift
    have heps_snd : epsIdeal.1.snd = 1 := rfl
    rw [heps_snd, map_one, one_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at hlift
    rcases hlift with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  · intro h_inj z₁ z₂ hz
    rcases exists_tmul_of_span_eps z₁ with ⟨x₁, rfl⟩
    rcases exists_tmul_of_span_eps z₂ with ⟨x₂, rfl⟩
    have hex : (eps : R[ε]) • (x₁ - x₂) = 0 := by
      have h1 := congrArg (TensorProduct.lid R[ε] N) hz
      have h12 : (eps : R[ε]) • x₁ = (eps : R[ε]) • x₂ := by simpa [epsIdeal] using h1
      rw [smul_sub, h12, sub_self]
    rcases h_inj (x₁ - x₂) hex with ⟨y, hy⟩
    have hx₁ : x₁ = x₂ + (eps : R[ε]) • y := sub_eq_iff_eq_add'.mp hy
    have heps2 : (eps : R[ε]) • epsIdeal = 0 := by
      apply Subtype.ext
      ext <;> simp [epsIdeal]
    have htmul0 : epsIdeal ⊗ₜ[R[ε]] ((eps : R[ε]) • y) = 0 :=
      (smul_tmul (eps : R[ε]) epsIdeal y).symm.trans (by rw [heps2, zero_tmul])
    rw [hx₁, tmul_add, htmul0, add_zero]

/-- Over a commutative ring `R`, `(Ideal.span {eps}).subtype.rTensor N` is injective if and only if
`LinearMap.ker (LinearMap.lsmul R[ε] N eps) = LinearMap.range (LinearMap.lsmul R[ε] N eps)`. -/
theorem rTensor_span_eps_injective_iff_ker_eq_range {N : Type*} [AddCommGroup N] [Module R[ε] N] :
    Function.Injective ((Ideal.span ({(eps : R[ε])} : Set R[ε])).subtype.rTensor N) ↔
      LinearMap.ker (LinearMap.lsmul R[ε] N eps) =
        LinearMap.range (LinearMap.lsmul R[ε] N eps) :=
  rTensor_span_eps_injective_iff.trans ker_lsmul_eps_eq_range_iff.symm

variable (R) in
/-- Over a commutative ring `R` and an `R[ε]`-module `N` equipped with a compatible `R`-scalar
tower, scalar multiplication by `eps` defines an `R`-linear endomorphism `N →ₗ[R] N`. -/
def epsLinearMap (N : Type*) [AddCommGroup N] [Module R N] [Module R[ε] N]
    [IsScalarTower R R[ε] N] : N →ₗ[R] N :=
  (LinearMap.lsmul R[ε] N eps).restrictScalars R

variable (R) in
/-- Definitional characterization of `DualNumber.epsLinearMap` as scalar restriction of
`LinearMap.lsmul R[ε] N eps`. -/
theorem epsLinearMap_def (N : Type*) [AddCommGroup N] [Module R N] [Module R[ε] N]
    [IsScalarTower R R[ε] N] :
    epsLinearMap R N = (LinearMap.lsmul R[ε] N eps).restrictScalars R :=
  rfl

/-- Evaluating `DualNumber.epsLinearMap R N` at `x : N` yields `(eps : R[ε]) • x`. -/
@[simp, grind =]
theorem epsLinearMap_apply {N : Type*} [AddCommGroup N] [Module R N] [Module R[ε] N]
    [IsScalarTower R R[ε] N] (x : N) :
    epsLinearMap R N x = (eps : R[ε]) • x :=
  rfl

/-- Over a commutative ring `R` and an `R[ε]`-module `N` with a compatible `R`-scalar tower,
`ker = range` for `DualNumber.epsLinearMap R N` as `R`-submodules is equivalent to `ker = range`
for `LinearMap.lsmul R[ε] N eps` as `R[ε]`-submodules. -/
theorem ker_epsLinearMap_eq_range_iff {N : Type*} [AddCommGroup N] [Module R N] [Module R[ε] N]
    [IsScalarTower R R[ε] N] :
    LinearMap.ker (epsLinearMap R N) = LinearMap.range (epsLinearMap R N) ↔
      LinearMap.ker (LinearMap.lsmul R[ε] N eps) =
        LinearMap.range (LinearMap.lsmul R[ε] N eps) := by
  simp only [SetLike.ext_iff, LinearMap.mem_ker, LinearMap.mem_range, epsLinearMap_apply,
    LinearMap.lsmul_apply]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, a `K[ε]`-module `N` is flat over `K[ε]` if and only if for every `x : N`,
`eps • x = 0` implies `x = eps • y` for some `y : N`. -/
theorem flat_iff_forall_eps_smul_eq_zero {N : Type*} [AddCommGroup N] [Module K[ε] N] :
    Module.Flat K[ε] N ↔ ∀ x : N, (eps : K[ε]) • x = 0 → ∃ y : N, x = (eps : K[ε]) • y := by
  constructor
  · intro _ x hx
    exact exists_eq_eps_smul_of_flat hx
  · intro h_inj
    rw [Module.Flat.iff_rTensor_injective']
    intro I
    rcases DualNumber.ideal_trichotomy I with rfl | rfl | rfl
    · intro z₁ z₂ _
      exact Subsingleton.elim z₁ z₂
    · exact rTensor_span_eps_injective_iff.mpr h_inj
    · have heq : (⊤ : Ideal K[ε]).subtype = (LinearEquiv.ofTop (⊤ : Ideal K[ε]) rfl).toLinearMap :=
        rfl
      rw [heq]
      exact (LinearEquiv.rTensor N (LinearEquiv.ofTop (⊤ : Ideal K[ε]) rfl)).injective

/-- Over a field `K`, a `K[ε]`-module `N` is flat over `K[ε]` if and only if
`LinearMap.ker (LinearMap.lsmul K[ε] N eps) = LinearMap.range (LinearMap.lsmul K[ε] N eps)`. -/
theorem flat_iff_ker_eps_smul_eq_range {N : Type*} [AddCommGroup N] [Module K[ε] N] :
    Module.Flat K[ε] N ↔
      LinearMap.ker (LinearMap.lsmul K[ε] N eps) =
        LinearMap.range (LinearMap.lsmul K[ε] N eps) :=
  flat_iff_forall_eps_smul_eq_zero.trans ker_lsmul_eps_eq_range_iff.symm

private lemma eq_zero_of_sum_smul_mem_ker_eps_of_isCompl {N ι : Type*} [AddCommGroup N] [Module K N]
    [Module K[ε] N] [IsScalarTower K K[ε] N] {U : Submodule K N}
    (hCompl : IsCompl (LinearMap.ker (epsLinearMap K N)) U) (b : Module.Basis ι K U)
    {s : Finset ι} {c : ι → K}
    (hker : ∑ j ∈ s, c j • (b j : N) ∈ LinearMap.ker (epsLinearMap K N)) :
    ∀ j ∈ s, c j = 0 := by
  have hU : ∑ j ∈ s, c j • (b j : N) ∈ U :=
    Submodule.sum_mem U fun j _ ↦ U.smul_mem (c j) (b j).2
  have hmem_bot : ∑ j ∈ s, c j • (b j : N) ∈ (⊥ : Submodule K N) := by
    rw [← hCompl.inf_eq_bot]
    exact ⟨hker, hU⟩
  have hzero_U : ∑ j ∈ s, c j • b j = 0 := Subtype.ext (by simpa using hmem_bot)
  exact linearIndependent_iff'.mp b.linearIndependent s c hzero_U

/-- Over a field `K` and a `K[ε]`-module `N` with a compatible `K`-scalar tower, if `U ≤ N` is a
`K`-subspace complementary to `LinearMap.ker (epsLinearMap K N)`, then any `K`-basis of `U` is
`K[ε]`-linearly independent in `N`. -/
theorem linearIndependent_of_isCompl_ker_eps {N ι : Type*} [AddCommGroup N] [Module K N]
    [Module K[ε] N] [IsScalarTower K K[ε] N]
    {U : Submodule K N} (hCompl : IsCompl (LinearMap.ker (epsLinearMap K N)) U)
    (b : Module.Basis ι K U) :
    LinearIndependent K[ε] (fun i : ι ↦ (b i : N)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h_decomp : ∀ j : ι,
      g j • (b j : N) = (g j).fst • (b j : N) + (eps : K[ε]) • ((g j).snd • (b j : N)) := by
    intro j
    conv_lhs => rw [eq_fst_add_snd_eps (g j)]
    rw [add_smul, algebraMap_smul, (commute_eps_right _).eq, mul_smul, algebraMap_smul]
  have h_fst_mem_ker : ∑ j ∈ s, (g j).fst • (b j : N) ∈ LinearMap.ker (epsLinearMap K N) := by
    rw [LinearMap.mem_ker, epsLinearMap_apply]
    have h_eps_g : ∀ j : ι,
        (eps : K[ε]) • (g j • (b j : N)) = (eps : K[ε]) • ((g j).fst • (b j : N)) := fun j ↦ by
      rw [h_decomp j, smul_add, eps_smul_eps, add_zero]
    have h_eps_sum := congrArg ((eps : K[ε]) • ·) hg
    rw [Finset.smul_sum, smul_zero] at h_eps_sum
    rw [Finset.smul_sum]
    simpa only [h_eps_g] using h_eps_sum
  have h_fst_eq_zero : ∀ j ∈ s, (g j).fst = 0 :=
    eq_zero_of_sum_smul_mem_ker_eps_of_isCompl hCompl b h_fst_mem_ker
  have h_snd_mem_ker : ∑ j ∈ s, (g j).snd • (b j : N) ∈ LinearMap.ker (epsLinearMap K N) := by
    rw [LinearMap.mem_ker, epsLinearMap_apply, Finset.smul_sum]
    have h_sum_eq : ∑ j ∈ s, (eps : K[ε]) • ((g j).snd • (b j : N)) =
        ∑ j ∈ s, g j • (b j : N) := Finset.sum_congr rfl fun j hj ↦ by
      rw [h_decomp j, h_fst_eq_zero j hj, zero_smul, zero_add]
    rw [h_sum_eq, hg]
  ext
  · exact h_fst_eq_zero i hi
  · exact eq_zero_of_sum_smul_mem_ker_eps_of_isCompl hCompl b h_snd_mem_ker i hi

/-- Over a field `K` and a flat `K[ε]`-module `N` with a compatible `K`-scalar tower, if `U ≤ N` is
a `K`-subspace complementary to `LinearMap.ker (epsLinearMap K N)`, then any `K`-basis of `U` spans
`N` over `K[ε]`. -/
theorem top_le_span_of_isCompl_ker_eps {N ι : Type*} [AddCommGroup N] [Module K N]
    [Module K[ε] N] [IsScalarTower K K[ε] N] [Module.Flat K[ε] N] {U : Submodule K N}
    (hCompl : IsCompl (LinearMap.ker (epsLinearMap K N)) U)
    (b : Module.Basis ι K U) :
    (⊤ : Submodule K[ε] N) ≤ Submodule.span K[ε] (Set.range fun i : ι ↦ (b i : N)) := by
  have hU_le : ∀ u : U, (u : N) ∈ Submodule.span K[ε] (Set.range fun i : ι ↦ (b i : N)) := by
    intro u
    have hu_span : u ∈ Submodule.span K (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_span
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · simp
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K[ε]]
      exact Submodule.smul_mem _ _ hx
  rintro x -
  have hx_top : x ∈ LinearMap.ker (epsLinearMap K N) ⊔ U := by
    rw [hCompl.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hx_top with ⟨w, hw, u, hu, rfl⟩
  rcases exists_eq_eps_smul_of_flat hw with ⟨y, rfl⟩
  have hy_top : y ∈ LinearMap.ker (epsLinearMap K N) ⊔ U := by
    rw [hCompl.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hy_top with ⟨w', hw', u', hu', rfl⟩
  have hw'_zero : (eps : K[ε]) • w' = 0 := hw'
  rw [smul_add, hw'_zero, zero_add]
  refine Submodule.add_mem _ ?_ (hU_le ⟨u, hu⟩)
  exact Submodule.smul_mem _ (eps : K[ε]) (hU_le ⟨u', hu'⟩)

/-- Over a field `K`, every flat `K[ε]`-module equipped with a compatible `K`-scalar tower is free
over `K[ε]`. -/
theorem free_of_flat_of_isScalarTower {N : Type*} [AddCommGroup N] [Module K N] [Module K[ε] N]
    [IsScalarTower K K[ε] N] [Module.Flat K[ε] N] :
    Module.Free K[ε] N := by
  rcases Submodule.exists_isCompl (LinearMap.ker (epsLinearMap K N)) with ⟨U, hCompl⟩
  let b := Module.Basis.ofVectorSpace K U
  let B : Module.Basis (Module.Basis.ofVectorSpaceIndex K U) K[ε] N :=
    Module.Basis.mk (linearIndependent_of_isCompl_ker_eps hCompl b)
      (top_le_span_of_isCompl_ker_eps hCompl b)
  exact Module.Free.of_basis B

/-- Over a field `K`, every flat `K[ε]`-module is free over `K[ε]`. -/
theorem free_of_flat {N : Type*} [AddCommGroup N] [Module K[ε] N] [Module.Flat K[ε] N] :
    Module.Free K[ε] N := by
  let instMod : Module K N := Module.compHom N (algebraMap K K[ε])
  have instTower : @IsScalarTower K K[ε] N _ _ instMod.toSMul := ⟨fun k r n ↦ by
    have hkr : k • r = algebraMap K K[ε] k * r := Algebra.smul_def k r
    rw [hkr, mul_smul]
    rfl⟩
  exact @free_of_flat_of_isScalarTower K _ N _ instMod _ instTower _

/-- Over a field `K`, a `K[ε]`-module `N` is flat over `K[ε]` if and only if it is free over
`K[ε]`. -/
theorem flat_iff_free {N : Type*} [AddCommGroup N] [Module K[ε] N] :
    Module.Flat K[ε] N ↔ Module.Free K[ε] N :=
  ⟨fun _ ↦ free_of_flat, fun _ ↦ inferInstance⟩

/-- Over a field `K`, for any `K[ε]`-module `N`, the following three conditions are equivalent:
1. `Module.Flat K[ε] N`;
2. `LinearMap.ker (LinearMap.lsmul K[ε] N eps) = LinearMap.range (LinearMap.lsmul K[ε] N eps)`;
3. `Module.Free K[ε] N`. -/
theorem tfae_flat_free {N : Type*} [AddCommGroup N] [Module K[ε] N] :
    List.TFAE
      [Module.Flat K[ε] N,
       LinearMap.ker (LinearMap.lsmul K[ε] N eps) =
         LinearMap.range (LinearMap.lsmul K[ε] N eps),
       Module.Free K[ε] N] := by
  tfae_have 1 ↔ 2 := flat_iff_ker_eps_smul_eq_range
  tfae_have 1 ↔ 3 := flat_iff_free
  tfae_finish

/-- Over a field `K`, for any `K[ε]`-module `N` equipped with a compatible `K`-scalar tower, the
following three conditions are equivalent:
1. `Module.Flat K[ε] N`;
2. `LinearMap.ker (epsLinearMap K N) = LinearMap.range (epsLinearMap K N)`;
3. `Module.Free K[ε] N`. -/
theorem tfae_flat_free_of_isScalarTower {N : Type*} [AddCommGroup N] [Module K N] [Module K[ε] N]
    [IsScalarTower K K[ε] N] :
    List.TFAE
      [Module.Flat K[ε] N,
       LinearMap.ker (epsLinearMap K N) = LinearMap.range (epsLinearMap K N),
       Module.Free K[ε] N] := by
  tfae_have 1 ↔ 2 := flat_iff_ker_eps_smul_eq_range.trans ker_epsLinearMap_eq_range_iff.symm
  tfae_have 1 ↔ 3 := flat_iff_free
  tfae_finish

/-- Over any field `K`, the principal ideal `Ideal.span {eps}` of `K[ε]` is nontrivial. -/
scoped instance nontrivial_span_eps : Nontrivial ↥(Ideal.span ({(eps : K[ε])} : Set K[ε])) :=
  ⟨⟨eps, Ideal.subset_span rfl⟩, 0, fun h ↦
    one_ne_zero (α := K) (by simpa using congrArg (fun z : K[ε] ↦ z.snd) (congrArg Subtype.val h))⟩

/-- Over any field `K`, the residue quotient `K[ε] ⧸ Ideal.span {eps}` is nontrivial. -/
scoped instance nontrivial_quotient_span_eps :
    Nontrivial (K[ε] ⧸ Ideal.span ({(eps : K[ε])} : Set K[ε])) :=
  Ideal.Quotient.nontrivial_iff.mpr (by
    rw [ne_eq, Ideal.eq_top_iff_one, mem_span_eps_iff]
    exact one_ne_zero)

/-- Over any field `K`, the regular rank-one module `K[ε]` is flat over `K[ε]`. -/
theorem flat_self : Module.Flat K[ε] K[ε] :=
  inferInstance

/-- Over any field `K`, the nontrivial principal ideal `Ideal.span {eps}` is not flat as a
`K[ε]`-module. -/
theorem not_flat_span_eps :
    ¬ Module.Flat K[ε] ↥(Ideal.span ({(eps : K[ε])} : Set K[ε])) := by
  rw [flat_iff_forall_eps_smul_eq_zero (K := K)
    (N := ↥(Ideal.span ({(eps : K[ε])} : Set K[ε])))]
  intro h
  let e : ↥(Ideal.span ({(eps : K[ε])} : Set K[ε])) := ⟨eps, Ideal.subset_span rfl⟩
  have he_eps : (eps : K[ε]) • e = 0 := Subtype.ext eps_mul_eps
  rcases h e he_eps with ⟨y, hy⟩
  have hy_fst : y.1.fst = 0 := mem_span_eps_iff.mp y.2
  have he0 : (eps : K[ε]) = 0 := by
    calc
      (eps : K[ε]) = e.1 := rfl
      _ = (eps : K[ε]) * y.1 := congrArg Subtype.val hy
      _ = 0 := eps_mul_eq_zero_iff.mpr hy_fst
  exact one_ne_zero (congrArg TrivSqZeroExt.snd he0)

/-- Over any field `K`, the nontrivial residue field `K[ε] ⧸ Ideal.span {eps}` is not flat as a
`K[ε]`-module. -/
theorem not_flat_quotient_span_eps :
    ¬ Module.Flat K[ε] (K[ε] ⧸ Ideal.span ({(eps : K[ε])} : Set K[ε])) := by
  rw [flat_iff_forall_eps_smul_eq_zero]
  intro h
  have h_eps_one :
      (eps : K[ε]) • (Ideal.Quotient.mk (Ideal.span ({(eps : K[ε])} : Set K[ε])) 1) = 0 := by
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk,
      smul_eq_mul, mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rcases h (Ideal.Quotient.mk (Ideal.span ({(eps : K[ε])} : Set K[ε])) 1) h_eps_one with ⟨y, hy⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨r, rfl⟩
  have hr :
      (eps : K[ε]) • (Ideal.Quotient.mk (Ideal.span ({(eps : K[ε])} : Set K[ε])) r) = 0 := by
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk,
      smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_eps_iff]
    simp
  rw [hr] at hy
  have h1mem : (1 : K[ε]) ∈ Ideal.span ({(eps : K[ε])} : Set K[ε]) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hy
  exact one_ne_zero (mem_span_eps_iff.mp h1mem)

end Field

end DualNumber
