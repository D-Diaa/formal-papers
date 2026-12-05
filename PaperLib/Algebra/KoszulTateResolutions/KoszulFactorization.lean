module

public import PaperLib.Algebra.KoszulTateResolutions.CycleKilling
public import PaperLib.Algebra.KoszulTateResolutions.KoszulAlgebra
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import TauCeti.Algebra.Homology.DG.Algebra.BaseChange

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Koszul Factorization, Order Obstructions, Cotangent Completion, and Primitive Extraction

This module develops four reusable algebraic tools around Koszul differential graded algebras:

1. **Strict and homotopy Koszul factorization**: strict factorization `τ a = f * b a` via the
   residue obstruction `τ mod (f)` in `Fin r → (R ⧸ Ideal.span {f})`, `GL (Fin r) R` invariance,
   uniqueness and closedness for nonzerodivisors `f`, and exactness of
   `0 → A →[f] A → (R ⧸ Ideal.span {f}) ⊗[R] A → 0` characterizing homotopy factorization
   `ν = f • g + d h` (`d g = 0`) by vanishing of `[1 ⊗ₜ ν]` in `H^p(A / f A)`.
2. **Euler's identity, order obstructions, nodal non-criticality, and `3 × 3` determinantal
   symbolic squares**: Euler's identity for homogeneous `MvPolynomial` and `MvPowerSeries`, order
   drop of partial derivatives in characteristic zero, gradient and fiber-product obstructions,
   nodal non-criticality for `I = Ideal.span {X 0 * X 1}`, and `M i j * M.det ∈ (I_2(M))^2` with
   `det X ∉ (I_2(X))^2`.
3. **Shifted cotangent completion**: iterated Tate extension `𝒜_f` of `𝒦_R(f_x)` with
   `δ θ_i = 0`, `δ η_i = f_i`, `δ p_α = -∑ i, H α i • θ_i`, DG inclusion/retraction
   `𝒦_R(f_x) ↔ 𝒜_f`, and `H^0(𝒜_f) ≃ₐ[R] R ⧸ Ideal.span (Set.range f_x)`.
4. **Primitive odd extraction and variation**: `κ(w) = ∑ a, c a * w a` with `∑ a, c a * b a = 1`,
   `κ(b) = 1`, `κ(τ) = f`, and `c`-independent `D f = κ(D ∘ τ) - f * κ(D ∘ b)`.

## Main declarations

- `TauCeti.koszulFactorObstruction`, `TauCeti.exists_strictFactorization_iff`,
  `TauCeti.strictFactorization_unique`, `TauCeti.strictFactorization_closed`,
  `TauCeti.koszulFactorObstruction_mulVec_eq_zero_iff`, `TauCeti.exact_smul_quotBaseChange`,
  `TauCeti.exists_homotopyFactorization_iff`, `TauCeti.exists_koszulHomotopyFactorization_iff`.
- `TauCeti.mvPolynomial_euler_identity`, `TauCeti.mvPowerSeries_euler_identity`,
  `TauCeti.not_exists_strictFactorization_of_order_lt`, `TauCeti.exists_pderiv_order_eq_pred`,
  `TauCeti.not_exists_gradient_strictFactorization`,
  `TauCeti.not_exists_fiberProduct_strictFactorization`,
  `TauCeti.not_exists_fiberProduct_homotopyFactorization`.
- `TauCeti.mem_nodalIdeal_sq_of_forall_pderiv_mem`, `TauCeti.span_range_pderiv_ne_nodalIdeal`,
  `TauCeti.detMinor2`, `TauCeti.detMinor2Ideal`, `TauCeti.entry_mul_det_mem_detMinor2Ideal_sq`,
  `TauCeti.genericMatrix3`, `TauCeti.genericMatrix3_det_notMem_detMinor2Ideal_sq`,
  `TauCeti.span_range_pderiv_ne_detMinor2Ideal_of_constantCoeff_eq_zero`,
  `TauCeti.span_range_pderiv_genericMatrix3_det_eq_detMinor2Ideal`.
- `TauCeti.cotangentStageOneGrading`, `TauCeti.cotangentStageOneDiff`,
  `TauCeti.cotangentCompletionGrading`, `TauCeti.cotangentCompletionDiff`,
  `TauCeti.isDGAlgebra_cotangentCompletion`, `TauCeti.cotangentCompletionInclude`,
  `TauCeti.cotangentCompletionRetraction`, `TauCeti.cotangentCompletionCohomologyZeroEquiv`.
- `TauCeti.primitiveExtraction`, `TauCeti.primitiveExtraction_self`,
  `TauCeti.primitiveExtraction_factor`, `TauCeti.primitiveExtraction_derivation`,
  `TauCeti.primitiveExtraction_derivation_indep`, `TauCeti.koszulSeqDifferential_primitive_extract`.
- `TauCeti.exists_nontrivial_koszulFactorization_witness`,
  `TauCeti.exists_nontrivial_homotopy_not_strict_witness`,
  `TauCeti.exists_nontrivial_gradient_obstruction_witness`,
  `TauCeti.exists_nontrivial_cotangentCompletion_witness`,
  `TauCeti.exists_nontrivial_primitiveExtraction_witness`.
-/

public section

open scoped DirectSum TensorProduct Matrix

namespace TauCeti

open PaperLib.KoszulTate

local notation "ExtAlg" => _root_.ExteriorAlgebra
local notation "extGrad" => exteriorScaledGrading
local notation "dpGrad" => dividedPowerScaledGrading
local notation "gtGrad" => gradedTensorGrading

private lemma ιInv_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) :
    _root_.ExteriorAlgebra.ιInv (_root_.ExteriorAlgebra.ι R m) = m :=
  _root_.ExteriorAlgebra.ι_leftInverse m

section StrictFactorization
variable {R : Type*} [CommRing R]
/-- The residue obstruction `τ mod (f)` in `Fin r → (R ⧸ Ideal.span {f})` to strictly factoring a
coefficient vector `τ : Fin r → R` by `f : R`. -/
@[expose] def koszulFactorObstruction {r : ℕ} (f : R) (τ : Fin r → R) :
    Fin r → R ⧸ Ideal.span {f} :=
  fun a ↦ Ideal.Quotient.mk (Ideal.span {f}) (τ a)

/-- Definitional unfolding of `koszulFactorObstruction`. -/
theorem koszulFactorObstruction_def {r : ℕ} (f : R) (τ : Fin r → R) :
    koszulFactorObstruction f τ = fun a ↦ Ideal.Quotient.mk (Ideal.span {f}) (τ a) := rfl

@[simp, grind =] theorem koszulFactorObstruction_apply {r : ℕ} (f : R) (τ : Fin r → R) (a : Fin r) :
    koszulFactorObstruction f τ a = Ideal.Quotient.mk (Ideal.span {f}) (τ a) := rfl

/-- Vanishing of `τ mod (f)` is equivalent to componentwise membership in `Ideal.span {f}`. -/
theorem koszulFactorObstruction_eq_zero_iff {r : ℕ} (f : R) (τ : Fin r → R) :
    koszulFactorObstruction f τ = 0 ↔ ∀ a, τ a ∈ Ideal.span {f} := by
  simp [funext_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- `τ : Fin r → R` admits a strict factorization `τ a = f * b a` iff `∀ a, τ a ∈ Ideal.span {f}`.
-/
theorem exists_strictFactorization_iff {r : ℕ} (f : R) (τ : Fin r → R) :
    (∃ b : Fin r → R, ∀ a, τ a = f * b a) ↔ ∀ a, τ a ∈ Ideal.span {f} := by
  refine ⟨fun ⟨b, hb⟩ a ↦ Ideal.mem_span_singleton.mpr (hb a ▸ dvd_mul_right f (b a)), fun h ↦ ?_⟩
  choose b hb using fun a ↦ Ideal.mem_span_singleton.mp (h a); exact ⟨b, hb⟩

/-- Strict factorization `τ a = f * b a` is equivalent to `koszulFactorObstruction f τ = 0`. -/
theorem exists_strictFactorization_iff_obstruction_eq_zero {r : ℕ} (f : R) (τ : Fin r → R) :
    (∃ b : Fin r → R, ∀ a, τ a = f * b a) ↔ koszulFactorObstruction f τ = 0 :=
  (exists_strictFactorization_iff f τ).trans (koszulFactorObstruction_eq_zero_iff f τ).symm

/-- When multiplication by `f` is injective on `R`, the strict factor `b` is unique. -/
theorem strictFactorization_unique {r : ℕ} {f : R} (hf : Function.Injective (f * ·))
    {τ b₁ b₂ : Fin r → R} (h₁ : ∀ a, τ a = f * b₁ a) (h₂ : ∀ a, τ a = f * b₂ a) : b₁ = b₂ :=
  funext fun a ↦ hf ((h₁ a).symm.trans (h₂ a))

/-- When multiplication by `f` is injective on `R`, any strict factor `b` of a Koszul cocycle `τ`
(`∑ a, τ a * s a = 0`) is automatically closed (`∑ a, b a * s a = 0`). -/
theorem strictFactorization_closed {r : ℕ} {f : R} (hf : Function.Injective (f * ·))
    {τ s b : Fin r → R} (hτs : ∑ a, τ a * s a = 0) (hb : ∀ a, τ a = f * b a) :
    ∑ a, b a * s a = 0 := by
  apply hf; change f * ∑ a, b a * s a = f * 0; rw [mul_zero, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun a _ ↦ by rw [hb a, mul_assoc]).trans hτs

/-- Reduction modulo `f` intertwines left matrix multiplication with `M.map (Quotient.mk _)`. -/
theorem koszulFactorObstruction_mulVec {r : ℕ} (f : R) (M : Matrix (Fin r) (Fin r) R)
    (τ : Fin r → R) :
    koszulFactorObstruction f (M *ᵥ τ) =
      (M.map (Ideal.Quotient.mk (Ideal.span {f}))) *ᵥ koszulFactorObstruction f τ := by
  ext i; simp [koszulFactorObstruction_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Vanishing of the residue obstruction `τ mod (f)` is invariant under `GL (Fin r) R`. -/
theorem koszulFactorObstruction_mulVec_eq_zero_iff {r : ℕ} (f : R) (M : GL (Fin r) R)
    (τ : Fin r → R) :
    koszulFactorObstruction f (M.1 *ᵥ τ) = 0 ↔ koszulFactorObstruction f τ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [koszulFactorObstruction_mulVec, h, Matrix.mulVec_zero]⟩
  have hinv : (M⁻¹.1 : Matrix (Fin r) (Fin r) R) *ᵥ (M.1 *ᵥ τ) = τ := by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [← hinv, koszulFactorObstruction_mulVec, h, Matrix.mulVec_zero]

/-- On `ExteriorAlgebra R (Fin r → R)`, strict factorization `ι R τ = f • g` is equivalent to
componentwise divisibility `∀ a, τ a ∈ Ideal.span {f}`. -/
theorem exists_exterior_strictFactorization_iff {r : ℕ} (f : R) (τ : Fin r → R) :
    (∃ g ∈ koszulGrading R (Fin r → R) (-1), _root_.ExteriorAlgebra.ι R τ = f • g) ↔
      ∀ a, τ a ∈ Ideal.span {f} := by
  rw [← exists_strictFactorization_iff]
  refine ⟨fun ⟨g, _, hfg⟩ ↦ ⟨_root_.ExteriorAlgebra.ιInv g, fun a ↦ ?_⟩, fun ⟨b, hb⟩ ↦
    ⟨_root_.ExteriorAlgebra.ι R b, ι_mem_koszulGrading b,
      by rw [show τ = f • b from funext hb, map_smul]⟩⟩
  have hinv := congrArg (fun x : ExtAlg R (Fin r → R) ↦ _root_.ExteriorAlgebra.ιInv x a) hfg
  simpa only [ιInv_ι, map_smul, Pi.smul_apply, smul_eq_mul] using hinv
end StrictFactorization

section HomotopyFactorization
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
/-- If multiplication by `f` is injective on `R` and every homogeneous piece `𝒜 p` is free over
`R`, then scalar multiplication by `f` is injective on `A`. -/
theorem injective_smul_of_free_grading [∀ p : ℤ, Module.Free R (𝒜 p)] {f : R}
    (hf : Function.Injective (f * ·)) : Function.Injective (fun a : A ↦ f • a) := by
  intro a₁ a₂ h; have h' : f • a₁ = f • a₂ := h
  apply (DirectSum.decomposeLinearEquiv 𝒜).injective; apply DFinsupp.ext; intro p
  let b := Module.Free.chooseBasis R (𝒜 p)
  apply b.repr.injective; ext i; apply hf
  have hp : DirectSum.decomposeLinearEquiv 𝒜 (f • a₁) p =
      DirectSum.decomposeLinearEquiv 𝒜 (f • a₂) p := by rw [h']
  rw [map_smul, map_smul, DirectSum.smul_apply, DirectSum.smul_apply] at hp
  simpa only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using
    congrArg (fun y ↦ b.repr y i) hp

/-- Exactness of `0 → A →[f • ·] A →[1 ⊗ₜ ·] (R ⧸ Ideal.span {f}) ⊗[R] A → 0`. -/
theorem exact_smul_quotBaseChange (f : R) (hf : Function.Injective (fun a : A ↦ f • a)) :
    Function.Injective (f • LinearMap.id : A →ₗ[R] A) ∧
      Function.Surjective (TensorProduct.mk R (R ⧸ Ideal.span {f}) A 1) ∧
      Function.Exact (f • LinearMap.id : A →ₗ[R] A)
        (TensorProduct.mk R (R ⧸ Ideal.span {f}) A 1) := by
  have hsmul_span : (Ideal.span {f} • (⊤ : Submodule R A)) =
      LinearMap.range (f • LinearMap.id : A →ₗ[R] A) := by
    refine le_antisymm (Submodule.smul_le.mpr fun r hr a _ ↦ ?_)
      (by rintro _ ⟨b, rfl⟩; exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    exact ⟨c • a, by change f • (c • a) = (f * c) • a; rw [mul_smul]⟩
  refine ⟨hf, fun x ↦ ?_, fun a ↦ ⟨fun h0 ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩⟩
  · induction x using TensorProduct.inductionOn with
    | tmul s a =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s; refine ⟨r • a, ?_⟩
      change (1 : R ⧸ Ideal.span {f}) ⊗ₜ[R] (r • a) = Ideal.Quotient.mk (Ideal.span {f}) r ⊗ₜ[R] a
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl
    | add _ _ hx hy =>
      obtain ⟨ax, rfl⟩ := hx; obtain ⟨ay, rfl⟩ := hy; exact ⟨ax + ay, map_add _ ax ay⟩
  · have heq := congrArg (TensorProduct.quotTensorEquivQuotSMul A (Ideal.span {f})) h0
    rwa [TensorProduct.mk_apply, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
      Submodule.Quotient.mk_eq_zero, hsmul_span] at heq
  · rw [← hb]; change (1 : R ⧸ Ideal.span {f}) ⊗ₜ[R] (f • b) = 0
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      show algebraMap R (R ⧸ Ideal.span {f}) f = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), TensorProduct.zero_tmul]

/-- **Homotopy factorization criterion** on a DG `R`-algebra `(𝒜, d)`: when multiplication by `f`
is injective on `A`, a degree-`p` cycle `ν ∈ 𝒜 p` admits a homotopy factorization
`ν = f • g + d h` (`g ∈ 𝒜 p`, `d g = 0`, `h ∈ 𝒜 (p - 1)`) iff `[1 ⊗ₜ ν] = 0` in
`H^p((R ⧸ Ideal.span {f}) ⊗[R] A)`. -/
theorem exists_homotopyFactorization_iff (hA : IsDGAlgebra 𝒜 d) (f : R)
    (hf : Function.Injective (fun a : A ↦ f • a)) {p : ℤ} {ν : A} (hν : ν ∈ 𝒜 p)
    (hdν : d ν = 0) :
    (∃ g ∈ 𝒜 p, ∃ h ∈ 𝒜 (p - 1), d g = 0 ∧ ν = f • g + d h) ↔
      Ideal.Quotient.mk (hA.baseChange (R ⧸ Ideal.span {f})).boundaries.asIdeal
        ⟨(1 : R ⧸ Ideal.span {f}) ⊗ₜ[R] ν, by
          rw [IsDGAlgebra.mem_cycles, LinearMap.baseChange_tmul, hdν, TensorProduct.tmul_zero]⟩ =
        0 := by
  let S := R ⧸ Ideal.span {f}
  let hB := hA.baseChange S
  have hses := exact_smul_quotBaseChange (A := A) f hf
  rw [hB.quotientMk_eq_zero_iff, hB.mem_boundaries]
  constructor
  · rintro ⟨g, _, h, _, _, hν_eq⟩; refine ⟨(1 : S) ⊗ₜ[R] h, ?_⟩
    change d.baseChange S ((1 : S) ⊗ₜ[R] h) = (1 : S) ⊗ₜ[R] ν
    have hfg : (1 : S) ⊗ₜ[R] (f • g) = 0 := (hses.2.2 (f • g)).mpr ⟨g, rfl⟩
    rw [LinearMap.baseChange_tmul, hν_eq, TensorProduct.tmul_add, hfg, zero_add]
  · rintro ⟨w, hw⟩; obtain ⟨h₀, rfl⟩ := hses.2.1 w
    have hdiff : TensorProduct.mk R S A 1 (ν - d h₀) = 0 := by
      rw [map_sub, TensorProduct.mk_apply, TensorProduct.mk_apply]
      have hw' : (1 : S) ⊗ₜ[R] d h₀ = (1 : S) ⊗ₜ[R] ν := by
        simpa only [TensorProduct.mk_apply, LinearMap.baseChange_tmul] using hw
      rw [hw', sub_self]
    obtain ⟨g₀, hg₀⟩ := (hses.2.2 (ν - d h₀)).mp hdiff
    have hg₀' : ν = f • g₀ + d h₀ := eq_add_of_sub_eq hg₀.symm
    let g : A := DirectSum.decompose 𝒜 g₀ p
    let h : A := DirectSum.decompose 𝒜 h₀ (p - 1)
    have hdecomp : ν = f • g + d h := by
      have h1 := congrArg (fun x : A ↦ (DirectSum.decompose 𝒜 x p : A)) hg₀'
      have hνp : (DirectSum.decompose 𝒜 ν p : A) = ν := DirectSum.decompose_of_mem_same 𝒜 hν
      have hadd : (DirectSum.decompose 𝒜 (f • g₀ + d h₀) p : A) =
          (DirectSum.decompose 𝒜 (f • g₀) p : A) + (DirectSum.decompose 𝒜 (d h₀) p : A) := by simp
      have hsmul : (DirectSum.decompose 𝒜 (f • g₀) p : A) = f • g := by
        simpa only [g, DirectSum.decomposeLinearEquiv_apply, DirectSum.smul_apply,
          Submodule.coe_smul] using congrArg (fun y ↦ (y p : A))
            (map_smul (DirectSum.decomposeLinearEquiv 𝒜) f g₀)
      have hdh : (DirectSum.decompose 𝒜 (d h₀) p : A) = d h := by
        have hstep := hA.toIsNonUnitalDGAlgebra.map_decompose (p - 1) h₀
        rw [sub_add_cancel] at hstep; exact hstep.symm
      rw [hνp, hadd, hsmul, hdh] at h1; exact h1
    have hdg : d g = 0 := by
      apply hf; change f • d g = f • 0; rw [smul_zero, ← map_smul]
      have hd0 := congrArg d hdecomp
      rw [hdν, map_add, hA.sq_zero h, add_zero] at hd0; exact hd0.symm
    exact ⟨g, (DirectSum.decompose 𝒜 g₀ p).2, h, (DirectSum.decompose 𝒜 h₀ (p - 1)).2, hdg, hdecomp⟩

/-- Specialization of `exists_homotopyFactorization_iff` to the Koszul DG algebra in degree `-1`. -/
theorem exists_koszulHomotopyFactorization_iff {r : ℕ} (s : Fin r → R) {f : R}
    (hf : Function.Injective (f * ·)) {τ : Fin r → R} (hτs : ∑ a, τ a * s a = 0) :
    (∃ g ∈ koszulGrading R (Fin r → R) (-1), ∃ h ∈ koszulGrading R (Fin r → R) (-2),
      koszulSeqDifferential s g = 0 ∧
      _root_.ExteriorAlgebra.ι R τ = f • g + koszulSeqDifferential s h) ↔
      Ideal.Quotient.mk
        ((isDGAlgebra_koszulSeq s).baseChange (R ⧸ Ideal.span {f})).boundaries.asIdeal
        ⟨(1 : R ⧸ Ideal.span {f}) ⊗ₜ[R] _root_.ExteriorAlgebra.ι R τ, by
          rw [IsDGAlgebra.mem_cycles, LinearMap.baseChange_tmul, koszulSeqDifferential_def,
            koszulDGDifferential_ι, Fintype.linearCombination_apply]
          have hsum : ∑ a, τ a • s a = 0 := by simpa only [smul_eq_mul] using hτs
          rw [hsum, map_zero, TensorProduct.tmul_zero]⟩ = 0 := by
  have hdν : koszulSeqDifferential s (_root_.ExteriorAlgebra.ι R τ) = 0 := by
    rw [koszulSeqDifferential_def, koszulDGDifferential_ι, Fintype.linearCombination_apply]
    have hsum : ∑ a, τ a • s a = 0 := by simpa only [smul_eq_mul] using hτs
    rw [hsum, map_zero]
  simpa only [show (-1 : ℤ) - 1 = -2 by decide] using exists_homotopyFactorization_iff
    (isDGAlgebra_koszulSeq s) f (injective_smul_of_free_grading (𝒜 := koszulGrading R _) hf)
    (ι_mem_koszulGrading τ) hdν
end HomotopyFactorization

section EulerAndOrderObstructions
/-- **Euler's identity for homogeneous polynomials**: for `P ∈ MvPolynomial.homogeneousSubmodule σ R
m` over a finite index type `σ`, `∑ i, X i * pderiv i P = (m : R) • P`. -/
theorem mvPolynomial_euler_identity {σ R : Type*} [Fintype σ] [CommSemiring R] {m : ℕ}
    {P : MvPolynomial σ R} (hP : P ∈ MvPolynomial.homogeneousSubmodule σ R m) :
    ∑ i : σ, MvPolynomial.X i * MvPolynomial.pderiv i P = (m : R) • P := by
  classical
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ s ∈ P.support,
      ∑ i : σ, MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial s (P.coeff s)) =
        (m : R) • MvPolynomial.monomial s (P.coeff s) := fun s hs ↦ by
    have hdeg : Finsupp.degree s = m := by
      rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hs)
    simp_rw [MvPolynomial.X_mul_pderiv_monomial]
    rw [← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul R]
    have hsum : ∑ i : σ, s i = Finsupp.degree s := by
      rw [Finsupp.degree_apply]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).symm
    rw [hsum, hdeg]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← P.as_sum]

private theorem coeff_X_mul_pderiv_mvPowerSeries {σ R : Type*} [CommSemiring R] (i : σ)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * MvPowerSeries.pderiv i f) =
      MvPowerSeries.coeff d f * (d i : R) := by
  classical
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.coe_tsub,
      Pi.sub_apply, Finsupp.single_eq_same]
    have hpos : 1 ≤ d i := by simpa only [Finsupp.single_eq_same] using hle i
    rw [show ((d i - 1 : ℕ) : R) + 1 = ((d i - 1 + 1 : ℕ) : R) by push_cast; rfl,
      Nat.sub_add_cancel hpos]
  · have hzero : d i = 0 := by
      by_contra hne; apply hle; intro j
      by_cases hji : j = i
      · subst hji; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
    rw [hzero, Nat.cast_zero, mul_zero]

/-- **Euler's identity for homogeneous power series**: for homogeneous `f : MvPowerSeries σ R` of
degree `m` over a finite index type `σ`, `∑ i, X i * pderiv i f = (m : R) • f`. -/
theorem mvPowerSeries_euler_identity {σ R : Type*} [Fintype σ] [CommSemiring R] {m : ℕ}
    {f : MvPowerSeries σ R} (hf : f.IsHomogeneous m) :
    ∑ i : σ, MvPowerSeries.X i * MvPowerSeries.pderiv i f = (m : R) • f := by
  ext d; rw [map_sum]; simp_rw [coeff_X_mul_pderiv_mvPowerSeries]
  rw [← Finset.mul_sum, map_smul, smul_eq_mul, ← Nat.cast_sum]
  have hsum : ∑ i : σ, d i = Finsupp.degree d := by
    rw [Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi).symm
  rw [hsum]
  by_cases hdeg : d.degree = m
  · rw [hdeg, mul_comm]
  · rw [hf.coeff_eq_zero hdeg, zero_mul, mul_zero]

/-- **Order obstruction** to strict factorization in `MvPowerSeries σ R`: if some coordinate `τ a`
has strictly smaller order than `f`, then `τ` admits no strict factorization `τ a = f * b a`. -/
theorem not_exists_strictFactorization_of_order_lt {σ R : Type*} [CommSemiring R] {r : ℕ}
    {f : MvPowerSeries σ R} {τ : Fin r → MvPowerSeries σ R} (h : ∃ a, (τ a).order < f.order) :
    ¬ ∃ b : Fin r → MvPowerSeries σ R, ∀ a, τ a = f * b a := by
  rintro ⟨b, hb⟩; obtain ⟨a, ha⟩ := h
  exact not_lt_of_ge (hb a ▸ le_trans le_self_add MvPowerSeries.le_order_mul) ha

/-- Every partial derivative drops the order of a multivariate power series by at most `1`. -/
theorem pred_le_order_pderiv {σ R : Type*} [CommSemiring R] {f : MvPowerSeries σ R} {m : ℕ}
    (hm : (m : ℕ∞) ≤ f.order) (i : σ) :
    ((m - 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.pderiv i f).order := by
  apply MvPowerSeries.nat_le_order; intro d hd; rw [MvPowerSeries.coeff_pderiv]
  have hlt : ((d + Finsupp.single i 1).degree : ℕ∞) < f.order := by
    rw [map_add, Finsupp.degree_single]
    exact lt_of_lt_of_le (by exact_mod_cast (show d.degree + 1 < m by omega)) hm
  rw [MvPowerSeries.coeff_of_lt_order hlt, zero_mul]

/-- In characteristic zero (over a domain), any nonzero `f : MvPowerSeries σ k` of order `≥ 1`
(in particular order `≥ 2`) admits `i : σ` with `(pderiv i f).order = f.order.toNat - 1 < f.order`.
-/
theorem exists_pderiv_order_eq_pred {σ k : Type*} [Finite σ] [CommRing k] [IsDomain k]
    [CharZero k] {f : MvPowerSeries σ k} (hf0 : f ≠ 0) (hf1 : (1 : ℕ∞) ≤ f.order) :
    ∃ i : σ, (MvPowerSeries.pderiv i f).order = ((f.order.toNat - 1 : ℕ) : ℕ∞) ∧
      (MvPowerSeries.pderiv i f).order < f.order := by
  have := Fintype.ofFinite σ
  set m : ℕ := f.order.toNat
  have hm_eq : (m : ℕ∞) = f.order := MvPowerSeries.ne_zero_iff_order_finite.mp hf0
  have hm_pos : 1 ≤ m := by exact_mod_cast (hm_eq.symm ▸ hf1 : (1 : ℕ∞) ≤ (m : ℕ∞))
  let fm : MvPowerSeries σ k := f.homogeneousComponent m
  have hfm_ne : fm ≠ 0 := MvPowerSeries.homogeneousComponent_of_order hm_eq
  have heuler := mvPowerSeries_euler_identity
    (MvPowerSeries.isHomogeneous_homogeneousComponent f m)
  have hm_smul_ne : (m : k) • fm ≠ 0 := fun h0 ↦ hfm_ne <| by
    have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext d; have hd := congrArg (MvPowerSeries.coeff d) h0
    rw [map_smul, smul_eq_mul, map_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_left hm_ne
  have hex : ∃ i : σ, MvPowerSeries.pderiv i fm ≠ 0 := by
    by_contra hall; push Not at hall
    exact hm_smul_ne (heuler.symm.trans (Finset.sum_eq_zero fun i _ ↦ by rw [hall i, mul_zero]))
  obtain ⟨i, hi⟩ := hex
  have hex_d : ∃ d, MvPowerSeries.coeff d (MvPowerSeries.pderiv i fm) ≠ 0 := by
    by_contra hall; push Not at hall; exact hi (MvPowerSeries.ext hall)
  obtain ⟨d, hd⟩ := hex_d
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_homogeneousComponent] at hd
  have hdeg : (d + Finsupp.single i 1).degree = m := by
    by_contra hne; rw [ite_eq_right hne, zero_mul] at hd; exact hd rfl
  rw [ite_eq_left hdeg] at hd
  have hd_deg : d.degree = m - 1 := by rw [map_add, Finsupp.degree_single] at hdeg; omega
  have hord : (MvPowerSeries.pderiv i f).order = ((m - 1 : ℕ) : ℕ∞) := le_antisymm
    (hd_deg ▸ MvPowerSeries.order_le (by rwa [MvPowerSeries.coeff_pderiv]))
    (pred_le_order_pderiv hm_eq.le i)
  exact ⟨i, hord, by rw [hord, ← hm_eq]; exact_mod_cast (show m - 1 < m by omega)⟩

/-- **Gradient non-divisibility**: over a characteristic-zero domain `k`, the gradient of a nonzero
power series `f` of order `≥ 1` (in particular `≥ 2`) admits no strict factorization `f * b i`. -/
theorem not_exists_gradient_strictFactorization {σ k : Type*} [Finite σ] [CommRing k] [IsDomain k]
    [CharZero k] {f : MvPowerSeries σ k} (hf0 : f ≠ 0) (hf1 : (1 : ℕ∞) ≤ f.order) :
    ¬ ∃ b : σ → MvPowerSeries σ k, ∀ i, MvPowerSeries.pderiv i f = f * b i := by
  rintro ⟨b, hb⟩; obtain ⟨i, -, hlt⟩ := exists_pderiv_order_eq_pred hf0 hf1
  exact not_lt_of_ge (hb i ▸ le_trans le_self_add MvPowerSeries.le_order_mul) hlt

/-- **Fiber-product strict factorization obstruction**: if `φ : R →+* MvPowerSeries σ k` maps `f` to
a nonzero `f₀` of order `≥ 1` and `K j` to `pderiv j f₀`, then `K` has no strict factorization. -/
theorem not_exists_fiberProduct_strictFactorization {R σ k : Type*} [Finite σ] [CommRing R]
    [CommRing k] [IsDomain k] [CharZero k] (φ : R →+* MvPowerSeries σ k) {f : R}
    {f₀ : MvPowerSeries σ k} (hφf : φ f = f₀) (hf0 : f₀ ≠ 0) (hf1 : (1 : ℕ∞) ≤ f₀.order)
    {K : σ → R} (hφK : ∀ j, φ (K j) = MvPowerSeries.pderiv j f₀) :
    ¬ ∃ b : σ → R, ∀ j, K j = f * b j := by
  rintro ⟨b, hb⟩
  exact not_exists_gradient_strictFactorization hf0 hf1
    ⟨fun j ↦ φ (b j), fun j ↦ by rw [← hφK j, hb j, map_mul, hφf]⟩

private theorem ιInv_koszulSeqDifferential_mem_span {R : Type*} [CommRing R] {n : ℕ}
    (s : Fin n → R) {h : ExtAlg R (Fin n → R)} (hh : h ∈ koszulGrading R (Fin n → R) (-2))
    (j : Fin n) :
    _root_.ExteriorAlgebra.ιInv (koszulSeqDifferential s h) j ∈ Ideal.span (Set.range s) := by
  have hh2 : h ∈ ⋀[R]^2 (Fin n → R) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, koszulGrading_neg_natCast] at hh; exact hh
  clear hh; rw [← exteriorPower.ιMulti_span_fixedDegree] at hh2
  induction hh2 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [koszulSeqDifferential_def, koszulDGDifferential_ιMulti, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
      map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : _root_.ExteriorAlgebra.ιMulti R 1 ((0 : Fin 2).removeNth v) =
        _root_.ExteriorAlgebra.ι R (v 1) := by
      rw [_root_.ExteriorAlgebra.ιMulti_succ_apply, _root_.ExteriorAlgebra.ιMulti_zero_apply,
        mul_one]; rfl
    have h1 : _root_.ExteriorAlgebra.ιMulti R 1 ((1 : Fin 2).removeNth v) =
        _root_.ExteriorAlgebra.ι R (v 0) := by
      rw [_root_.ExteriorAlgebra.ιMulti_succ_apply, _root_.ExteriorAlgebra.ιMulti_zero_apply,
        mul_one]; rfl
    rw [h0, h1, ιInv_ι, ιInv_ι]
    have hmem : ∀ w : Fin n → R, Fintype.linearCombination R s w ∈ Ideal.span (Set.range s) :=
      fun w ↦ by
        rw [Fintype.linearCombination_apply]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Ideal.subset_span ⟨i, rfl⟩)
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hmem (v 0)))
      (Ideal.mul_mem_right _ _ (neg_mem (hmem (v 1))))
  | zero => simp
  | add _ _ _ _ ihx ihy => rw [map_add, map_add, Pi.add_apply]; exact Ideal.add_mem _ ihx ihy
  | smul c _ _ ih =>
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ c ih

/-- **Fiber-product homotopy factorization obstruction**: if `φ : R →+* MvPowerSeries (Fin n) k`
restricts `f` to `f₀ ≠ 0` of order `≥ 1`, maps `K j` to `pderiv j f₀`, and kills every `s j`, then
`ι R K` admits no homotopy factorization `ι R K = f • g + koszulSeqDifferential s h`. -/
theorem not_exists_fiberProduct_homotopyFactorization {R k : Type*} {n : ℕ} [CommRing R]
    [CommRing k] [IsDomain k] [CharZero k] (φ : R →+* MvPowerSeries (Fin n) k) {f : R}
    {f₀ : MvPowerSeries (Fin n) k} (hφf : φ f = f₀) (hf0 : f₀ ≠ 0) (hf1 : (1 : ℕ∞) ≤ f₀.order)
    {K s : Fin n → R} (hφK : ∀ j, φ (K j) = MvPowerSeries.pderiv j f₀)
    (hφs : ∀ j, φ (s j) = 0) :
    ¬ ∃ g ∈ koszulGrading R (Fin n → R) (-1), ∃ h ∈ koszulGrading R (Fin n → R) (-2),
      _root_.ExteriorAlgebra.ι R K = f • g + koszulSeqDifferential s h := by
  rintro ⟨g, -, h, hh, heq⟩
  apply not_exists_gradient_strictFactorization hf0 hf1
  refine ⟨fun j ↦ φ (_root_.ExteriorAlgebra.ιInv g j), fun j ↦ ?_⟩
  have hspan : Ideal.span (Set.range s) ≤ RingHom.ker φ :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hφs i)
  have hdh0 : φ (_root_.ExteriorAlgebra.ιInv (koszulSeqDifferential s h) j) = 0 :=
    hspan (ιInv_koszulSeqDifferential_mem_span s hh j)
  have hinv := congrArg (fun x : ExtAlg R (Fin n → R) ↦ φ (_root_.ExteriorAlgebra.ιInv x j)) heq
  simpa only [ιInv_ι, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul,
    hφK j, hφf, hdh0, add_zero] using hinv
end EulerAndOrderObstructions

section NodalAndDeterminantal
private theorem mvPolynomial_X_mul_left_cancel {σ R : Type*} [CommSemiring R] (i : σ)
    {p q : MvPolynomial σ R} (h : MvPolynomial.X i * p = MvPolynomial.X i * q) : p = q := by
  classical
  ext d
  have hd := congrArg (fun g : MvPolynomial σ R ↦ g.coeff (Finsupp.single i 1 + d)) h
  simpa only [MvPolynomial.X, MvPolynomial.coeff_monomial_mul', one_mul, le_self_add, ↓reduceIte,
    add_tsub_cancel_left] using hd

private theorem mvPolynomial_X_dvd_of_coeff_zero {σ R : Type*} [CommSemiring R] (i : σ)
    {p : MvPolynomial σ R} (hp : ∀ d : σ →₀ ℕ, d i = 0 → p.coeff d = 0) :
    ∃ q : MvPolynomial σ R, p = MvPolynomial.X i * q := by
  classical
  refine ⟨∑ d ∈ p.support, MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d), ?_⟩
  rw [Finset.mul_sum]; conv_lhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hdi : d i ≠ 0 := fun h0 ↦ (MvPolynomial.mem_support_iff.mp hd) (hp d h0)
  have hle : Finsupp.single i 1 ≤ d := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
  rw [add_tsub_cancel_of_le hle]

/-- **Nodal symbolic square inclusion**: in `MvPolynomial (Fin (2 + r)) k`, if
`I = Ideal.span {X 0 * X 1}` and `f ∈ I` satisfies `∀ i, pderiv i f ∈ I`, then `f ∈ I ^ 2`. -/
theorem mem_nodalIdeal_sq_of_forall_pderiv_mem {k : Type*} [CommRing k] {r : ℕ}
    {f : MvPolynomial (Fin (2 + r)) k}
    (hf : f ∈ Ideal.span {MvPolynomial.X (0 : Fin (2 + r)) * MvPolynomial.X (1 : Fin (2 + r))})
    (hd : ∀ i : Fin (2 + r), MvPolynomial.pderiv i f ∈
      Ideal.span {MvPolynomial.X (0 : Fin (2 + r)) * MvPolynomial.X (1 : Fin (2 + r))}) :
    f ∈ Ideal.span {MvPolynomial.X (0 : Fin (2 + r)) * MvPolynomial.X (1 : Fin (2 + r))} ^ 2 := by
  classical
  let x₀ : MvPolynomial (Fin (2 + r)) k := MvPolynomial.X (0 : Fin (2 + r))
  let x₁ : MvPolynomial (Fin (2 + r)) k := MvPolynomial.X (1 : Fin (2 + r))
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hf
  have h01 : (0 : Fin (2 + r)) ≠ (1 : Fin (2 + r)) := fun h ↦ by
    have hv := congrArg Fin.val h
    change 0 = 1 % (2 + r) at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 + r)] at hv; omega
  have hd0 : MvPolynomial.pderiv (0 : Fin (2 + r)) (x₀ * x₁ * h) =
      x₁ * h + x₀ * x₁ * MvPolynomial.pderiv (0 : Fin (2 + r)) h := by
    simp [x₀, x₁, MvPolynomial.pderiv_X_of_ne h01.symm]; ring
  have hd1 : MvPolynomial.pderiv (1 : Fin (2 + r)) (x₀ * x₁ * h) =
      x₀ * h + x₀ * x₁ * MvPolynomial.pderiv (1 : Fin (2 + r)) h := by
    simp [x₀, x₁, MvPolynomial.pderiv_X_of_ne h01]; ring
  have hx1h : x₁ * h ∈ Ideal.span {x₀ * x₁} := by
    have hmem : x₁ * h + x₀ * x₁ * MvPolynomial.pderiv 0 h ∈ Ideal.span {x₀ * x₁} := hd0 ▸ hd 0
    have hsub := Ideal.sub_mem (Ideal.span {x₀ * x₁}) hmem
      (Ideal.mul_mem_right (MvPolynomial.pderiv 0 h) _ (Ideal.subset_span rfl))
    simpa only [add_sub_cancel_right] using hsub
  have hx0h : x₀ * h ∈ Ideal.span {x₀ * x₁} := by
    have hmem : x₀ * h + x₀ * x₁ * MvPolynomial.pderiv 1 h ∈ Ideal.span {x₀ * x₁} := hd1 ▸ hd 1
    have hsub := Ideal.sub_mem (Ideal.span {x₀ * x₁}) hmem
      (Ideal.mul_mem_right (MvPolynomial.pderiv 1 h) _ (Ideal.subset_span rfl))
    simpa only [add_sub_cancel_right] using hsub
  obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.mp hx1h
  obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp hx0h
  have hh0 : h = x₀ * q₀ :=
    mvPolynomial_X_mul_left_cancel (1 : Fin (2 + r)) (hq₀.trans (by ring))
  have hh1 : h = x₁ * q₁ :=
    mvPolynomial_X_mul_left_cancel (0 : Fin (2 + r)) (hq₁.trans (by ring))
  have hq0_dvd : ∃ u : MvPolynomial (Fin (2 + r)) k, q₀ = x₁ * u := by
    apply mvPolynomial_X_dvd_of_coeff_zero (1 : Fin (2 + r))
    intro d hd1_zero
    have hc := congrArg (fun g : MvPolynomial (Fin (2 + r)) k ↦
      g.coeff (Finsupp.single (0 : Fin (2 + r)) 1 + d)) (hh0.symm.trans hh1)
    have hlhs : (x₀ * q₀).coeff (Finsupp.single (0 : Fin (2 + r)) 1 + d) = q₀.coeff d := by
      simp [x₀, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    have hrhs : (x₁ * q₁).coeff (Finsupp.single (0 : Fin (2 + r)) 1 + d) = 0 := by
      dsimp only [x₁]; rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      have hnle : ¬ Finsupp.single (1 : Fin (2 + r)) 1 ≤
          Finsupp.single (0 : Fin (2 + r)) 1 + d := fun hle ↦ by
        have h1 := hle (1 : Fin (2 + r))
        simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm, hd1_zero] at h1
      exact ite_eq_right hnle
    rw [hlhs, hrhs] at hc; exact hc
  obtain ⟨u, rfl⟩ := hq0_dvd
  rw [hh0, pow_two, show x₀ * x₁ * (x₀ * (x₁ * u)) = (x₀ * x₁) * ((x₀ * x₁) * u) by ring]
  exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.mul_mem_right u _ (Ideal.subset_span rfl))

private theorem mvPowerSeries_order_ge_of_mem_span {σ R : Type*} [CommRing R] (n : ℕ)
    {S : Set (MvPolynomial σ R)}
    (hS : ∀ g ∈ S, (n : ℕ∞) ≤ (g : MvPowerSeries σ R).order)
    {p : MvPolynomial σ R} (hp : p ∈ Ideal.span S) :
    (n : ℕ∞) ≤ (p : MvPowerSeries σ R).order :=
  Submodule.span_induction (fun g hg ↦ hS g hg) (by simp)
    (fun _ _ _ _ hx hy ↦ by
      rw [MvPolynomial.coe_add]; exact le_trans (le_min hx hy) MvPowerSeries.min_order_le_add)
    (fun _ _ _ hx ↦ by
      rw [smul_eq_mul, MvPolynomial.coe_mul]
      exact le_trans (le_trans le_add_self (add_le_add_right hx _)) MvPowerSeries.le_order_mul) hp

private theorem order_ge_mul_X {σ R : Type*} [CommRing R] (u v : σ) :
    (2 : ℕ∞) ≤ (MvPowerSeries.X u * MvPowerSeries.X v : MvPowerSeries σ R).order := by
  have hx : ∀ w : σ, (1 : ℕ∞) ≤ (MvPowerSeries.X w : MvPowerSeries σ R).order := fun w ↦
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp)
  calc (2 : ℕ∞) = 1 + 1 := by decide
    _ ≤ _ + _ := add_le_add (hx u) (hx v)
    _ ≤ _ := MvPowerSeries.le_order_mul

/-- **Nodal non-criticality**: over any nontrivial commutative ring `k`, if `I = Ideal.span
{X 0 * X 1}` in `MvPolynomial (Fin (2 + r)) k` and `f ∈ I`, then the gradient ideal of `f` cannot
equal `I`. -/
theorem span_range_pderiv_ne_nodalIdeal {k : Type*} [CommRing k] [Nontrivial k] {r : ℕ}
    {f : MvPolynomial (Fin (2 + r)) k}
    (hf : f ∈ Ideal.span {MvPolynomial.X (0 : Fin (2 + r)) * MvPolynomial.X (1 : Fin (2 + r))}) :
    Ideal.span (Set.range fun i : Fin (2 + r) ↦ MvPolynomial.pderiv i f) ≠
      Ideal.span {MvPolynomial.X (0 : Fin (2 + r)) * MvPolynomial.X (1 : Fin (2 + r))} := by
  classical
  intro heq
  let x₀ : MvPolynomial (Fin (2 + r)) k := MvPolynomial.X (0 : Fin (2 + r))
  let x₁ : MvPolynomial (Fin (2 + r)) k := MvPolynomial.X (1 : Fin (2 + r))
  have hf2 : f ∈ Ideal.span {x₀ * x₁} ^ 2 := mem_nodalIdeal_sq_of_forall_pderiv_mem hf
    fun i ↦ heq ▸ Ideal.subset_span ⟨i, rfl⟩
  rw [Ideal.span_singleton_pow] at hf2; obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hf2
  have hord_f : (4 : ℕ∞) ≤ (f : MvPowerSeries (Fin (2 + r)) k).order := by
    have hprod_ord : (4 : ℕ∞) ≤ (((x₀ * x₁) ^ 2 : MvPolynomial (Fin (2 + r)) k) :
        MvPowerSeries (Fin (2 + r)) k).order := by
      simp only [x₀, x₁, pow_two, MvPolynomial.coe_mul, MvPolynomial.coe_X]
      calc (4 : ℕ∞) = 2 + 2 := by decide
        _ ≤ _ + _ := add_le_add (order_ge_mul_X (σ := Fin (2 + r)) (R := k) 0 1)
            (order_ge_mul_X (σ := Fin (2 + r)) (R := k) 0 1)
        _ ≤ _ := MvPowerSeries.le_order_mul
    rw [hu, MvPolynomial.coe_mul]
    exact le_trans (le_trans le_self_add (add_le_add_left hprod_ord _)) MvPowerSeries.le_order_mul
  have hgen : ∀ g ∈ Set.range (fun i : Fin (2 + r) ↦ MvPolynomial.pderiv i f),
      (3 : ℕ∞) ≤ (g : MvPowerSeries (Fin (2 + r)) k).order := by
    rintro _ ⟨i, rfl⟩; rw [← MvPowerSeries.pderiv_coe]; exact pred_le_order_pderiv hord_f i
  have hord_span : (3 : ℕ∞) ≤ ((x₀ * x₁ : MvPolynomial (Fin (2 + r)) k) :
      MvPowerSeries (Fin (2 + r)) k).order :=
    mvPowerSeries_order_ge_of_mem_span 3 hgen (heq ▸ Ideal.subset_span rfl)
  let d : Fin (2 + r) →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hdeg : (d.degree : ℕ∞) < 3 := by rw [show d.degree = 2 by simp [d]]; decide
  have hzero := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hdeg hord_span)
  rw [MvPolynomial.coeff_coe] at hzero
  have hcoeff : (x₀ * x₁).coeff d = 1 := by
    simp [x₀, x₁, d, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.coeff_monomial]
  exact one_ne_zero (hcoeff ▸ hzero)

/-- The `(i, j)`-th `2 × 2` minor of a `3 × 3` matrix `M`, obtained by deleting row `i` and
column `j`. -/
@[expose] def detMinor2 {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A) (i j : Fin 3) : A :=
  (M.submatrix i.succAbove j.succAbove).det

/-- Definitional unfolding of `detMinor2`. -/
theorem detMinor2_def {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A) (i j : Fin 3) :
    detMinor2 M i j = (M.submatrix i.succAbove j.succAbove).det := rfl

/-- The ideal `I_2(M)` generated by all nine `2 × 2` minors of a `3 × 3` matrix `M`. -/
@[expose] def detMinor2Ideal {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A) : Ideal A :=
  Ideal.span (Set.range fun p : Fin 3 × Fin 3 ↦ detMinor2 M p.1 p.2)

/-- Definitional unfolding of `detMinor2Ideal`. -/
theorem detMinor2Ideal_def {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A) :
    detMinor2Ideal M = Ideal.span (Set.range fun p : Fin 3 × Fin 3 ↦ detMinor2 M p.1 p.2) := rfl

theorem detMinor2_mem_detMinor2Ideal {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A)
    (i j : Fin 3) : detMinor2 M i j ∈ detMinor2Ideal M := Ideal.subset_span ⟨(i, j), rfl⟩

private theorem pair_minor_mem_detMinor2Ideal_of_lt {A : Type*} [CommRing A]
    (M : Matrix (Fin 3) (Fin 3) A) {i a j b : Fin 3} (hia : i < a) (hjb : j < b) :
    M i j * M a b - M i b * M a j ∈ detMinor2Ideal M := by
  have hsub : ∀ p q : Fin 3,
      M (p.succAbove 0) (q.succAbove 0) * M (p.succAbove 1) (q.succAbove 1) -
        M (p.succAbove 0) (q.succAbove 1) * M (p.succAbove 1) (q.succAbove 0) ∈
        detMinor2Ideal M := fun p q ↦ by
    simpa only [detMinor2_def, Matrix.det_fin_two, Matrix.submatrix_apply] using
      detMinor2_mem_detMinor2Ideal M p q
  fin_cases i <;> fin_cases a <;> try contradiction
  all_goals fin_cases j <;> fin_cases b <;> try contradiction
  · exact hsub 2 2
  · exact hsub 2 1
  · exact hsub 2 0
  · exact hsub 1 2
  · exact hsub 1 1
  · exact hsub 1 0
  · exact hsub 0 2
  · exact hsub 0 1
  · exact hsub 0 0

private theorem pair_minor_mem_detMinor2Ideal {A : Type*} [CommRing A]
    (M : Matrix (Fin 3) (Fin 3) A) (i a j b : Fin 3) :
    M i j * M a b - M i b * M a j ∈ detMinor2Ideal M := by
  rcases lt_trichotomy i a with hia | rfl | hai
  · rcases lt_trichotomy j b with hjb | rfl | hbj
    · exact pair_minor_mem_detMinor2Ideal_of_lt M hia hjb
    · rw [sub_self]; exact zero_mem _
    · have h := neg_mem (pair_minor_mem_detMinor2Ideal_of_lt M hia hbj)
      rwa [show -(M i b * M a j - M i j * M a b) = M i j * M a b - M i b * M a j by ring] at h
  · rw [show M i j * M i b - M i b * M i j = 0 by ring]; exact zero_mem _
  · rcases lt_trichotomy j b with hjb | rfl | hbj
    · have h := neg_mem (pair_minor_mem_detMinor2Ideal_of_lt M hai hjb)
      rwa [show -(M a j * M i b - M a b * M i j) = M i j * M a b - M i b * M a j by ring] at h
    · rw [sub_self]; exact zero_mem _
    · have h := pair_minor_mem_detMinor2Ideal_of_lt M hai hbj
      rwa [show M a b * M i j - M a j * M i b = M i j * M a b - M i b * M a j by ring] at h

/-- For every `3 × 3` matrix `M` over a commutative ring `A`, `M.det ∈ detMinor2Ideal M`. -/
theorem det_mem_detMinor2Ideal {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A) :
    M.det ∈ detMinor2Ideal M := by
  have hlap : M.det = M 0 0 * detMinor2 M 0 0 - M 0 1 * detMinor2 M 0 1 +
      M 0 2 * detMinor2 M 0 2 := by
    simp [Matrix.det_fin_three, detMinor2_def, Matrix.det_fin_two, Fin.succAbove]; ring
  rw [hlap]
  exact Ideal.add_mem _ (Ideal.sub_mem _
    (Ideal.mul_mem_left _ _ (detMinor2_mem_detMinor2Ideal M 0 0))
    (Ideal.mul_mem_left _ _ (detMinor2_mem_detMinor2Ideal M 0 1)))
    (Ideal.mul_mem_left _ _ (detMinor2_mem_detMinor2Ideal M 0 2))

/-- **3 × 3 determinantal symbolic square identity**: for every `3 × 3` matrix `M` over a
commutative ring `A` and every entry `(i, j)`, `M i j * M.det ∈ (detMinor2Ideal M) ^ 2`. -/
theorem entry_mul_det_mem_detMinor2Ideal_sq {A : Type*} [CommRing A]
    (M : Matrix (Fin 3) (Fin 3) A) (i j : Fin 3) :
    M i j * M.det ∈ (detMinor2Ideal M) ^ 2 := by
  let i₀ := i.succAbove 0; let i₁ := i.succAbove 1
  let j₀ := j.succAbove 0; let j₁ := j.succAbove 1
  have hid : (-1 : A) ^ (i.val + j.val) * (M i j * M.det) =
      (M i j * M i₀ j₀ - M i j₀ * M i₀ j) * (M i j * M i₁ j₁ - M i j₁ * M i₁ j) -
        (M i j * M i₀ j₁ - M i j₁ * M i₀ j) * (M i j * M i₁ j₀ - M i j₀ * M i₁ j) := by
    fin_cases i <;> fin_cases j <;>
      simp [i₀, i₁, j₀, j₁, Matrix.det_fin_three, Fin.succAbove] <;> ring
  have hmem : (-1 : A) ^ (i.val + j.val) * (M i j * M.det) ∈ (detMinor2Ideal M) ^ 2 := by
    rw [hid, pow_two]
    exact Ideal.sub_mem _
      (Ideal.mul_mem_mul (pair_minor_mem_detMinor2Ideal M i i₀ j j₀)
        (pair_minor_mem_detMinor2Ideal M i i₁ j j₁))
      (Ideal.mul_mem_mul (pair_minor_mem_detMinor2Ideal M i i₀ j j₁)
        (pair_minor_mem_detMinor2Ideal M i i₁ j j₀))
  have hmul := Ideal.mul_mem_left ((detMinor2Ideal M) ^ 2) ((-1 : A) ^ (i.val + j.val)) hmem
  rw [← mul_assoc, ← pow_add, show (i.val + j.val) + (i.val + j.val) = 2 * (i.val + j.val) by omega,
    pow_mul, neg_one_sq, one_pow, one_mul] at hmul; exact hmul

/-- The generic `3 × 3` matrix over `MvPolynomial (Fin 3 × Fin 3) R`. -/
@[expose] noncomputable def genericMatrix3 (R : Type*) [CommRing R] :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) R) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

/-- Definitional unfolding of `genericMatrix3`. -/
theorem genericMatrix3_def (R : Type*) [CommRing R] :
    genericMatrix3 R = Matrix.of fun i j ↦ MvPolynomial.X (i, j) := rfl

@[simp, grind =] theorem genericMatrix3_apply (R : Type*) [CommRing R] (i j : Fin 3) :
    genericMatrix3 R i j = MvPolynomial.X (i, j) := rfl

private theorem coe_sub_mvPowerSeries {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    ((p - q : MvPolynomial σ R) : MvPowerSeries σ R) = (p : MvPowerSeries σ R) - q :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom p q

private theorem order_ge_two_of_mem_detMinor2Ideal {R : Type*} [CommRing R]
    {x : MvPolynomial (Fin 3 × Fin 3) R} (hx : x ∈ detMinor2Ideal (genericMatrix3 R)) :
    (2 : ℕ∞) ≤ (x : MvPowerSeries (Fin 3 × Fin 3) R).order := by
  refine mvPowerSeries_order_ge_of_mem_span 2 ?_ hx
  rintro _ ⟨⟨i, j⟩, rfl⟩; dsimp only
  rw [detMinor2_def, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply, genericMatrix3_apply, genericMatrix3_apply,
    genericMatrix3_apply, genericMatrix3_apply, coe_sub_mvPowerSeries, MvPolynomial.coe_mul,
    MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPolynomial.coe_X, MvPolynomial.coe_X,
    MvPolynomial.coe_X, sub_eq_add_neg]
  exact le_trans (le_min (order_ge_mul_X _ _)
    (by rw [MvPowerSeries.order_neg]; exact order_ge_mul_X _ _)) MvPowerSeries.min_order_le_add

private theorem order_ge_four_of_mem_detMinor2Ideal_sq {R : Type*} [CommRing R]
    {g : MvPolynomial (Fin 3 × Fin 3) R} (hg : g ∈ (detMinor2Ideal (genericMatrix3 R)) ^ 2) :
    (4 : ℕ∞) ≤ (g : MvPowerSeries (Fin 3 × Fin 3) R).order := by
  rw [pow_two] at hg
  refine Submodule.mul_induction_on hg (fun x hx y hy ↦ by
    rw [MvPolynomial.coe_mul]
    calc (4 : ℕ∞) = 2 + 2 := by decide
      _ ≤ _ + _ := add_le_add (order_ge_two_of_mem_detMinor2Ideal hx)
          (order_ge_two_of_mem_detMinor2Ideal hy)
      _ ≤ _ := MvPowerSeries.le_order_mul)
    (fun _ _ hx hy ↦ by
      rw [MvPolynomial.coe_add]; exact le_trans (le_min hx hy) MvPowerSeries.min_order_le_add)

private theorem coeff_diag_genericMatrix3_det (R : Type*) [CommRing R] :
    (genericMatrix3 R).det.coeff
      (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 + Finsupp.single (2, 2) 1) = 1 := by
  let d : (Fin 3 × Fin 3) →₀ ℕ :=
    Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 + Finsupp.single (2, 2) 1
  have hprod : ∀ a b c : Fin 3 × Fin 3,
      (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c :
        MvPolynomial (Fin 3 × Fin 3) R).coeff d =
      if Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 = d then 1 else 0 :=
    fun a b c ↦ by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial]
  have hne : ∀ a b c : Fin 3 × Fin 3,
      (a ≠ (0, 0) ∧ b ≠ (0, 0) ∧ c ≠ (0, 0)) ∨ (a ≠ (1, 1) ∧ b ≠ (1, 1) ∧ c ≠ (1, 1)) →
      Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 ≠ d := by
    intro a b c h hor
    rcases h with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have h0 := congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ ↦ f (0, 0)) hor
      simp [d, Finsupp.single_eq_of_ne ha.symm, Finsupp.single_eq_of_ne hb.symm,
        Finsupp.single_eq_of_ne hc.symm] at h0
    · have h1 := congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ ↦ f (1, 1)) hor
      simp [d, Finsupp.single_eq_of_ne ha.symm, Finsupp.single_eq_of_ne hb.symm,
        Finsupp.single_eq_of_ne hc.symm] at h1
  have hdet : (genericMatrix3 R).det =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2) -
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 2) +
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 0) +
      MvPolynomial.X (0, 2) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
      MvPolynomial.X (0, 2) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 0) := by
    rw [Matrix.det_fin_three]; rfl
  change MvPolynomial.lcoeff R d (genericMatrix3 R).det = 1
  rw [hdet, map_sub, map_add, map_add, map_sub, map_sub,
    MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
    MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
    hprod, hprod, hprod, hprod, hprod, hprod, ite_eq_left rfl,
    ite_eq_right (hne (0, 0) (1, 2) (2, 1) (Or.inr (by decide))),
    ite_eq_right (hne (0, 1) (1, 0) (2, 2) (Or.inl (by decide))),
    ite_eq_right (hne (0, 1) (1, 2) (2, 0) (Or.inl (by decide))),
    ite_eq_right (hne (0, 2) (1, 0) (2, 1) (Or.inl (by decide))),
    ite_eq_right (hne (0, 2) (1, 1) (2, 0) (Or.inl (by decide)))]; ring

/-- Over any nontrivial commutative ring `R`, `(genericMatrix3 R).det ∉ (I_2(X))^2`
(degree `3 < 4`). -/
theorem genericMatrix3_det_notMem_detMinor2Ideal_sq (R : Type*) [CommRing R] [Nontrivial R] :
    (genericMatrix3 R).det ∉ (detMinor2Ideal (genericMatrix3 R)) ^ 2 := by
  intro hmem
  let d : (Fin 3 × Fin 3) →₀ ℕ :=
    Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 + Finsupp.single (2, 2) 1
  have hdeg : (d.degree : ℕ∞) < 4 := by rw [show d.degree = 3 by simp [d]]; decide
  have hzero := MvPowerSeries.coeff_of_lt_order
    (lt_of_lt_of_le hdeg (order_ge_four_of_mem_detMinor2Ideal_sq hmem))
  rw [MvPolynomial.coeff_coe, coeff_diag_genericMatrix3_det] at hzero
  exact one_ne_zero hzero

/-- If `a` has zero constant term (`MvPolynomial.constantCoeff a = 0`) and `g ∈ (I_2(X))^2`, then
the gradient ideal of `a * (genericMatrix3 R).det + g` cannot equal `I_2(X)`. -/
theorem span_range_pderiv_ne_detMinor2Ideal_of_constantCoeff_eq_zero {R : Type*} [CommRing R]
    [Nontrivial R] {a g : MvPolynomial (Fin 3 × Fin 3) R}
    (ha : MvPolynomial.constantCoeff a = 0)
    (hg : g ∈ (detMinor2Ideal (genericMatrix3 R)) ^ 2) :
    Ideal.span (Set.range fun v : Fin 3 × Fin 3 ↦
      MvPolynomial.pderiv v (a * (genericMatrix3 R).det + g)) ≠
      detMinor2Ideal (genericMatrix3 R) := by
  intro heq
  have ha_ord : (1 : ℕ∞) ≤ (a : MvPowerSeries (Fin 3 × Fin 3) R).order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
        ← MvPolynomial.constantCoeff_eq, ha])
  have hdet_ord : (3 : ℕ∞) ≤ ((genericMatrix3 R).det : MvPowerSeries (Fin 3 × Fin 3) R).order := by
    have hlap : (genericMatrix3 R).det = MvPolynomial.X (0, 0) * detMinor2 (genericMatrix3 R) 0 0 -
        MvPolynomial.X (0, 1) * detMinor2 (genericMatrix3 R) 0 1 +
        MvPolynomial.X (0, 2) * detMinor2 (genericMatrix3 R) 0 2 := by
      simp [Matrix.det_fin_three, detMinor2_def, Matrix.det_fin_two, Fin.succAbove]; ring
    have hterm : ∀ j : Fin 3, (3 : ℕ∞) ≤
        ((MvPolynomial.X (0, j) * detMinor2 (genericMatrix3 R) 0 j :
          MvPolynomial (Fin 3 × Fin 3) R) : MvPowerSeries (Fin 3 × Fin 3) R).order := fun j ↦ by
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
      calc (3 : ℕ∞) = 1 + 2 := by decide
        _ ≤ _ + _ := add_le_add
            (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp))
            (order_ge_two_of_mem_detMinor2Ideal (detMinor2_mem_detMinor2Ideal _ 0 j))
        _ ≤ _ := MvPowerSeries.le_order_mul
    rw [hlap, MvPolynomial.coe_add, coe_sub_mvPowerSeries, sub_eq_add_neg]
    exact le_trans (le_min (le_trans (le_min (hterm 0)
      (by rw [MvPowerSeries.order_neg]; exact hterm 1))
      MvPowerSeries.min_order_le_add) (hterm 2)) MvPowerSeries.min_order_le_add
  have hf_ord : (4 : ℕ∞) ≤ ((a * (genericMatrix3 R).det + g : MvPolynomial (Fin 3 × Fin 3) R) :
      MvPowerSeries (Fin 3 × Fin 3) R).order := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_mul]
    exact le_trans (le_min (by
      calc (4 : ℕ∞) = 1 + 3 := by decide
        _ ≤ _ + _ := add_le_add ha_ord hdet_ord
        _ ≤ _ := MvPowerSeries.le_order_mul) (order_ge_four_of_mem_detMinor2Ideal_sq hg))
      MvPowerSeries.min_order_le_add
  have hgen : ∀ x ∈ Set.range (fun v : Fin 3 × Fin 3 ↦
      MvPolynomial.pderiv v (a * (genericMatrix3 R).det + g)),
      (3 : ℕ∞) ≤ (x : MvPowerSeries (Fin 3 × Fin 3) R).order := by
    rintro _ ⟨v, rfl⟩; rw [← MvPowerSeries.pderiv_coe]; exact pred_le_order_pderiv hf_ord v
  have hminor_ord : (3 : ℕ∞) ≤
      ((detMinor2 (genericMatrix3 R) 2 2 : MvPolynomial (Fin 3 × Fin 3) R) :
        MvPowerSeries (Fin 3 × Fin 3) R).order :=
    mvPowerSeries_order_ge_of_mem_span 3 hgen (heq ▸ detMinor2_mem_detMinor2Ideal _ 2 2)
  let d : (Fin 3 × Fin 3) →₀ ℕ := Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1
  have hdeg : (d.degree : ℕ∞) < 3 := by rw [show d.degree = 2 by simp [d]]; decide
  have hzero := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hdeg hminor_ord)
  rw [MvPolynomial.coeff_coe, detMinor2_def, Matrix.det_fin_two] at hzero
  have hne : Finsupp.single ((0, 1) : Fin 3 × Fin 3) 1 + Finsupp.single (1, 0) 1 ≠ d := fun h ↦ by
    have h0 := congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ ↦ f (0, 0)) h; simp [d] at h0
  have hcoeff : (MvPolynomial.X ((0, 0) : Fin 3 × Fin 3) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) :
      MvPolynomial (Fin 3 × Fin 3) R).coeff d = 1 := by
    rw [← MvPolynomial.lcoeff_apply, map_sub, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial, ite_eq_right hne, sub_zero]
    exact ite_eq_left rfl
  exact one_ne_zero (hcoeff ▸ hzero)

/-- Partial derivatives of `(genericMatrix3 R).det` are the signed `2 × 2` minors. -/
theorem pderiv_genericMatrix3_det (R : Type*) [CommRing R] (i j : Fin 3) :
    MvPolynomial.pderiv (i, j) (genericMatrix3 R).det =
      (-1 : MvPolynomial (Fin 3 × Fin 3) R) ^ (i.val + j.val) *
        detMinor2 (genericMatrix3 R) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_three, detMinor2_def, Matrix.det_fin_two, Fin.succAbove,
      MvPolynomial.pderiv_X] <;> ring

/-- Positive determinantal witness: the gradient ideal of `(genericMatrix3 R).det` equals
`detMinor2Ideal (genericMatrix3 R)`. -/
theorem span_range_pderiv_genericMatrix3_det_eq_detMinor2Ideal (R : Type*) [CommRing R] :
    Ideal.span (Set.range fun p : Fin 3 × Fin 3 ↦
      MvPolynomial.pderiv p (genericMatrix3 R).det) = detMinor2Ideal (genericMatrix3 R) := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only; rw [pderiv_genericMatrix3_det]
    exact Ideal.mul_mem_left _ _ (detMinor2_mem_detMinor2Ideal _ i j)
  · rw [detMinor2Ideal_def, Ideal.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
    have hgen : MvPolynomial.pderiv (i, j) (genericMatrix3 R).det ∈
        Ideal.span (Set.range fun p : Fin 3 × Fin 3 ↦
          MvPolynomial.pderiv p (genericMatrix3 R).det) := Ideal.subset_span ⟨(i, j), rfl⟩
    rw [pderiv_genericMatrix3_det] at hgen
    have hmul := Ideal.mul_mem_left _
      ((-1 : MvPolynomial (Fin 3 × Fin 3) R) ^ (i.val + j.val)) hgen
    rw [← mul_assoc, ← pow_add,
      show (i.val + j.val) + (i.val + j.val) = 2 * (i.val + j.val) by omega,
      pow_mul, neg_one_sq, one_pow, one_mul] at hmul; exact hmul
end NodalAndDeterminantal

section CotangentCompletion
variable {R : Type*} [CommRing R]
variable (R) in
/-- Stage-one grading of the shifted cotangent completion: `𝒦_R(f_x) ᵍ⊗_R ⋀_R(R^n; -1)`. -/
@[expose] noncomputable def cotangentStageOneGrading (n : ℕ) :
    ℤ → Submodule R (koszulGrading R (Fin n → R) ᵍ⊗[R] extGrad R (Fin n → R) (-1)) :=
  gtGrad (koszulGrading R (Fin n → R)) (extGrad R (Fin n → R) (-1))

variable (R) in
/-- Definitional unfolding of `cotangentStageOneGrading`. -/
theorem cotangentStageOneGrading_def (n : ℕ) :
    cotangentStageOneGrading R n =
      gtGrad (koszulGrading R (Fin n → R)) (extGrad R (Fin n → R) (-1)) := rfl

variable (R) in
/-- `GradedAlgebra` instance on stage one of the shifted cotangent completion. -/
noncomputable instance instGradedAlgebraCotangentStageOne (n : ℕ) :
    GradedAlgebra (cotangentStageOneGrading R n) :=
  inferInstanceAs
    (GradedAlgebra (gtGrad (koszulGrading R (Fin n → R)) (extGrad R (Fin n → R) (-1))))

/-- Stage-one differential of the shifted cotangent completion (`δ η_i = f_i`, `δ θ_i = 0`). -/
@[expose] noncomputable def cotangentStageOneDiff {n : ℕ} (f_x : Fin n → R) :
    (koszulGrading R (Fin n → R) ᵍ⊗[R] extGrad R (Fin n → R) (-1)) →ₗ[R]
      (koszulGrading R (Fin n → R) ᵍ⊗[R] extGrad R (Fin n → R) (-1)) :=
  exteriorTateDifferential (koszulGrading R (Fin n → R)) (koszulSeqDifferential f_x)
    (q := -1) (by decide) (0 : (Fin n → R) →ₗ[R] ExtAlg R (Fin n → R)) (fun _ ↦ zero_mem _)

/-- Definitional unfolding of `cotangentStageOneDiff`. -/
theorem cotangentStageOneDiff_def {n : ℕ} (f_x : Fin n → R) :
    cotangentStageOneDiff f_x =
      exteriorTateDifferential (koszulGrading R (Fin n → R)) (koszulSeqDifferential f_x)
        (q := -1) (by decide) (0 : (Fin n → R) →ₗ[R] ExtAlg R (Fin n → R)) (fun _ ↦ zero_mem _) :=
  rfl

/-- Stage-one cotangent algebra is a differential graded `R`-algebra. -/
theorem isDGAlgebra_cotangentStageOne {n : ℕ} (f_x : Fin n → R) :
    IsDGAlgebra (cotangentStageOneGrading R n) (cotangentStageOneDiff f_x) :=
  isDGAlgebra_exteriorTate (isDGAlgebra_koszulSeq f_x) (q := -1) (by decide)
    (z := (0 : (Fin n → R) →ₗ[R] ExtAlg R (Fin n → R))) (fun _ ↦ zero_mem _)
    (fun _ ↦ map_zero (koszulSeqDifferential f_x)) (fun _ _ ↦ by simp)

/-- The Hessian / mixed-derivative cocycle map `v ↦ -∑ i, (∑ α, v α * H α i) • (1 ᵍ⊗ₜ θ_i)`. -/
@[expose] noncomputable def cotangentHessianMap {n : ℕ} {ι : Type*} [Fintype ι]
    (H : ι → Fin n → R) :
    (ι → R) →ₗ[R] (koszulGrading R (Fin n → R) ᵍ⊗[R] extGrad R (Fin n → R) (-1)) where
  toFun v := -((1 : ExtAlg R (Fin n → R)) ᵍ⊗ₜ[R]
    _root_.ExteriorAlgebra.ι R (fun i : Fin n ↦ ∑ α : ι, v α * H α i))
  map_add' v w := by
    have hfun : (fun i : Fin n ↦ ∑ α : ι, (v + w) α * H α i) =
        (fun i : Fin n ↦ ∑ α : ι, v α * H α i) + (fun i : Fin n ↦ ∑ α : ι, w α * H α i) := by
      ext i; simp [add_mul, Finset.sum_add_distrib]
    rw [hfun, map_add, gradedTensor_tmul_add, neg_add]
  map_smul' c v := by
    have hfun : (fun i : Fin n ↦ ∑ α : ι, (c • v) α * H α i) =
        c • (fun i : Fin n ↦ ∑ α : ι, v α * H α i) := by
      ext i; simp [mul_assoc, Finset.mul_sum]
    rw [hfun, map_smul, gradedTensor_tmul_smul, smul_neg, RingHom.id_apply]

theorem cotangentHessianMap_mem {n : ℕ} {ι : Type*} [Fintype ι] (H : ι → Fin n → R) (v : ι → R) :
    cotangentHessianMap H v ∈ cotangentStageOneGrading R n ((-2 : ℤ) + 1) := by
  let w : Fin n → R := fun i ↦ ∑ α : ι, v α * H α i
  rw [show (-2 : ℤ) + 1 = -1 by decide, cotangentStageOneGrading_def]
  exact Submodule.neg_mem _ (by
    simpa only [zero_add] using tmul_mem_gradedTensorGrading (koszulGrading R (Fin n → R))
      (extGrad R (Fin n → R) (-1)) (SetLike.one_mem_graded _) (ι_mem_exteriorScaledGrading (-1) w))

theorem cotangentStageOneDiff_hessianMap {n : ℕ} {ι : Type*} [Fintype ι] (f_x : Fin n → R)
    (H : ι → Fin n → R) (v : ι → R) :
    cotangentStageOneDiff f_x (cotangentHessianMap H v) = 0 := by
  change cotangentStageOneDiff f_x (-((1 : _) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R _)) = 0
  rw [map_neg, cotangentStageOneDiff_def,
    exteriorTateDifferential_one_tmul_ι (isDGAlgebra_koszulSeq f_x) (by decide)
      (fun _ ↦ zero_mem _),
    LinearMap.zero_apply, gradedTensor_zero_tmul, neg_zero]

variable (R) in
/-- The `ℤ`-grading of the shifted cotangent completion `𝒜_f`. -/
@[expose] noncomputable def cotangentCompletionGrading (n : ℕ) (ι : Type*) :
    ℤ → Submodule R (cotangentStageOneGrading R n ᵍ⊗[R] dpGrad R (ι → R) (-2)) :=
  gtGrad (cotangentStageOneGrading R n) (dpGrad R (ι → R) (-2))

variable (R) in
/-- Definitional unfolding of `cotangentCompletionGrading`. -/
theorem cotangentCompletionGrading_def (n : ℕ) (ι : Type*) :
    cotangentCompletionGrading R n ι =
      gtGrad (cotangentStageOneGrading R n) (dpGrad R (ι → R) (-2)) := rfl

variable (R) in
/-- `GradedAlgebra` instance on the shifted cotangent completion `𝒜_f`. -/
noncomputable instance instGradedAlgebraCotangentCompletion (n : ℕ) (ι : Type*) :
    GradedAlgebra (cotangentCompletionGrading R n ι) :=
  inferInstanceAs (GradedAlgebra (gtGrad (cotangentStageOneGrading R n) (dpGrad R (ι → R) (-2))))

/-- The differential of `𝒜_f` (`δ θ_i = 0`, `δ η_i = f_i`, `δ p_α = -∑ i, H α i • θ_i`). -/
@[expose] noncomputable def cotangentCompletionDiff {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) :
    (cotangentStageOneGrading R n ᵍ⊗[R] dpGrad R (ι → R) (-2)) →ₗ[R]
      (cotangentStageOneGrading R n ᵍ⊗[R] dpGrad R (ι → R) (-2)) :=
  dpTateDifferential (cotangentStageOneGrading R n) (cotangentStageOneDiff f_x) (-2)
    (cotangentHessianMap H)

/-- Definitional unfolding of `cotangentCompletionDiff`. -/
theorem cotangentCompletionDiff_def {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) :
    cotangentCompletionDiff f_x H =
      dpTateDifferential (cotangentStageOneGrading R n) (cotangentStageOneDiff f_x) (-2)
        (cotangentHessianMap H) := rfl

/-- The shifted cotangent completion `𝒜_f` is a differential graded `R`-algebra (`δ^2 = 0`). -/
theorem isDGAlgebra_cotangentCompletion {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) :
    IsDGAlgebra (cotangentCompletionGrading R n ι) (cotangentCompletionDiff f_x H) :=
  isDGAlgebra_dpTate_of_strict (isDGAlgebra_cotangentStageOne f_x)
    (isStrictlyGradedCommutative_exteriorTate
      (isStrictlyGradedCommutative_koszulGrading R (Fin n → R)) (by decide))
    (by decide) (cotangentHessianMap_mem H) (cotangentStageOneDiff_hessianMap f_x H)

variable (R) in
/-- The degree-`-1` generator `η_i` inside the shifted cotangent completion `𝒜_f`. -/
@[expose] noncomputable def cotangentEta (n : ℕ) (ι : Type*) (i : Fin n) :
    cotangentStageOneGrading R n ᵍ⊗[R] dpGrad R (ι → R) (-2) :=
  (_root_.ExteriorAlgebra.ι R (Pi.single i (1 : R)) ᵍ⊗ₜ[R] 1) ᵍ⊗ₜ[R] 1

variable (R) in
/-- The degree-`-1` generator `θ_i` inside the shifted cotangent completion `𝒜_f`. -/
@[expose] noncomputable def cotangentTheta (n : ℕ) (ι : Type*) (i : Fin n) :
    cotangentStageOneGrading R n ᵍ⊗[R] dpGrad R (ι → R) (-2) :=
  ((1 : ExtAlg R (Fin n → R)) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.single i (1 : R))) ᵍ⊗ₜ[R] 1

variable (R) in
/-- The degree-`-2` generator `p_α` inside the shifted cotangent completion `𝒜_f`. -/
@[expose] noncomputable def cotangentP (n : ℕ) {ι : Type*} [DecidableEq ι] (α : ι) :
    cotangentStageOneGrading R n ᵍ⊗[R] dpGrad R (ι → R) (-2) :=
  (1 : koszulGrading R (Fin n → R) ᵍ⊗[R] extGrad R (Fin n → R) (-1)) ᵍ⊗ₜ[R]
    DividedPowerAlgebra.dp R 1 (Pi.single α (1 : R))

@[simp, grind =] theorem cotangentCompletionDiff_theta {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) (i : Fin n) :
    cotangentCompletionDiff f_x H (cotangentTheta R n ι i) = 0 := by
  rw [cotangentCompletionDiff_def, cotangentTheta, dpTateDifferential_tmul_one,
    cotangentStageOneDiff_def, exteriorTateDifferential_one_tmul_ι (isDGAlgebra_koszulSeq f_x)
      (by decide) (fun _ ↦ zero_mem _),
    LinearMap.zero_apply, gradedTensor_zero_tmul, gradedTensor_zero_tmul]

@[simp, grind =] theorem cotangentCompletionDiff_eta {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) (i : Fin n) :
    cotangentCompletionDiff f_x H (cotangentEta R n ι i) = algebraMap R _ (f_x i) := by
  rw [cotangentCompletionDiff_def, cotangentEta, dpTateDifferential_tmul_one,
    cotangentStageOneDiff_def, exteriorTateDifferential_tmul_one, koszulSeqDifferential_def,
    koszulDGDifferential_ι, Fintype.linearCombination_apply]
  have hsum : ∑ j : Fin n, (Pi.single (M := fun _ ↦ R) i 1 j) • f_x j = f_x i := by
    simp [Pi.single_apply]
  rw [hsum, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    gradedTensor_smul_tmul, gradedTensor_smul_tmul]; rfl

/-- On each degree-`-2` cotangent generator `p_α`, `δ p_α = -∑ i, H α i • θ_i`. -/
@[simp, grind =] theorem cotangentCompletionDiff_p {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) (α : ι) :
    cotangentCompletionDiff f_x H (cotangentP R n α) =
      - ∑ i : Fin n, H α i • cotangentTheta R n ι i := by
  rw [cotangentCompletionDiff_def, cotangentP,
    dpTateDifferential_one_tmul_dp_one (isDGAlgebra_cotangentStageOne f_x)]
  change (-((1 : _) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R
    (fun i : Fin n ↦ ∑ β : ι, (Pi.single (M := fun _ ↦ R) α 1 β) * H β i))) ᵍ⊗ₜ[R] 1 = _
  have hvec : (fun i : Fin n ↦ ∑ β : ι, (Pi.single (M := fun _ ↦ R) α 1 β) * H β i) =
      ∑ i : Fin n, H α i • Pi.single i (1 : R) := by ext i; simp [Pi.single_apply]
  let φ₁ : ExtAlg R (Fin n → R) →ₗ[R]
      (koszulGrading R (Fin n → R) ᵍ⊗[R] extGrad R (Fin n → R) (-1)) :=
    (GradedTensorProduct.of R (koszulGrading R (Fin n → R))
      (extGrad R (Fin n → R) (-1))).toLinearMap ∘ₗ TensorProduct.mk R _ _ 1
  let φ₂ : (koszulGrading R (Fin n → R) ᵍ⊗[R] extGrad R (Fin n → R) (-1)) →ₗ[R]
      (cotangentStageOneGrading R n ᵍ⊗[R] dpGrad R (ι → R) (-2)) :=
    (GradedTensorProduct.of R (cotangentStageOneGrading R n)
      (dpGrad R (ι → R) (-2))).toLinearMap ∘ₗ (TensorProduct.mk R _ _).flip 1
  change φ₂ (-φ₁ (_root_.ExteriorAlgebra.ι R _)) = _
  rw [hvec, map_neg, map_sum, map_sum, map_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, map_smul]; rfl

/-- The canonical DG algebra inclusion `𝒦_R(f_x) ↪ 𝒜_f`. -/
@[expose] noncomputable def cotangentCompletionInclude {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) :
    DGAlgHom (isDGAlgebra_koszulSeq f_x) (isDGAlgebra_cotangentCompletion f_x H) where
  toGradedAlgHom :=
    (gradedTensorIncludeLeft (cotangentStageOneGrading R n) (dpGrad R (ι → R) (-2))).comp
      (gradedTensorIncludeLeft (koszulGrading R (Fin n → R)) (extGrad R (Fin n → R) (-1)))
  map_d' a := by
    change cotangentCompletionDiff f_x H (gradedTensorIncludeLeft (cotangentStageOneGrading R n)
      (dpGrad R (ι → R) (-2)) (gradedTensorIncludeLeft (koszulGrading R (Fin n → R))
        (extGrad R (Fin n → R) (-1)) a)) =
      gradedTensorIncludeLeft (cotangentStageOneGrading R n) (dpGrad R (ι → R) (-2))
        (gradedTensorIncludeLeft (koszulGrading R (Fin n → R)) (extGrad R (Fin n → R) (-1))
          (koszulSeqDifferential f_x a))
    rw [gradedTensorIncludeLeft_apply, gradedTensorIncludeLeft_apply,
      gradedTensorIncludeLeft_apply, gradedTensorIncludeLeft_apply,
      cotangentCompletionDiff_def, dpTateDifferential_tmul_one, cotangentStageOneDiff_def,
      exteriorTateDifferential_tmul_one]

@[simp, grind =] theorem cotangentCompletionInclude_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) (a : ExtAlg R (Fin n → R)) :
    cotangentCompletionInclude f_x H a = (a ᵍ⊗ₜ[R] 1) ᵍ⊗ₜ[R] 1 := by
  change gradedTensorIncludeLeft (cotangentStageOneGrading R n) (dpGrad R (ι → R) (-2))
    (gradedTensorIncludeLeft (koszulGrading R (Fin n → R)) (extGrad R (Fin n → R) (-1)) a) = _
  rw [gradedTensorIncludeLeft_apply, gradedTensorIncludeLeft_apply]

private theorem exteriorTateDerivation_zero_eq_zero {A M : Type*} [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] [AddCommGroup M] [Module R M]
    (u : ExtAlg R M) :
    exteriorTateDerivation 𝒜 (q := -1) (by decide) (0 : M →ₗ[R] A) (fun _ ↦ zero_mem _) u = 0 := by
  induction u using _root_.ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, exteriorTateDerivation_one, smul_zero]
  | ι m => rw [exteriorTateDerivation_ι, LinearMap.zero_apply, gradedTensor_zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y hx hy =>
    rw [exteriorTateDerivation_mul (by decide) (fun _ ↦ zero_mem _), hx, hy, zero_mul, mul_zero,
      add_zero]

private theorem cotangentRetraction_dpTateDerivation_eq_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (H : ι → Fin n → R) (w : DividedPowerAlgebra R (ι → R)) :
    exteriorTateRetraction (dpTateRetraction
      (dpTateDerivation (cotangentStageOneGrading R n) (-2) (cotangentHessianMap H) w)) = 0 := by
  induction w using DividedPowerAlgebra.induction_on with
  | C r => rw [Algebra.algebraMap_eq_smul_one, map_smul, dpTateDerivation_one, smul_zero, map_zero,
      map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | dp x k v hx =>
    rw [dpTateDerivation_mul (by decide : Even (-2)), map_add, map_add, map_mul, map_mul, map_mul,
      map_mul, hx, zero_mul, zero_add]
    cases k with
    | zero => rw [dpTateDerivation_dp_zero, map_zero, map_zero, mul_zero]
    | succ j =>
      rw [dpTateDerivation_dp_succ, dpTateRetraction_tmul, map_smul,
        dpTateRetraction_tmul, map_smul]
      let wv : Fin n → R := fun i ↦ ∑ α : ι, v α * H α i
      have hz : exteriorTateRetraction (𝒜 := koszulGrading R (Fin n → R)) (M := Fin n → R)
          (q := -1) (cotangentHessianMap H v) = 0 := by
        change exteriorTateRetraction (𝒜 := koszulGrading R (Fin n → R)) (M := Fin n → R) (q := -1)
          (-((1 : ExtAlg R (Fin n → R)) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R wv)) = 0
        rw [map_neg, exteriorTateRetraction_tmul, ExteriorAlgebra.algebraMapInv_ι,
          zero_smul, neg_zero]
      rw [hz, smul_zero, mul_zero]

/-- The canonical DG algebra retraction `𝒜_f → 𝒦_R(f_x)` sending `θ_i` and `p_α` to `0`. -/
@[expose] noncomputable def cotangentCompletionRetraction {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) :
    DGAlgHom (isDGAlgebra_cotangentCompletion f_x H) (isDGAlgebra_koszulSeq f_x) where
  toGradedAlgHom :=
    { toAlgHom := (exteriorTateRetraction (𝒜 := koszulGrading R (Fin n → R)) (M := Fin n → R)
        (q := -1)).comp
        (dpTateRetraction (𝒜 := cotangentStageOneGrading R n) (V := ι → R) (q := -2))
      map_mem {p x} hx := exteriorTateRetraction_mem (dpTateRetraction_mem hx) }
  map_d' x := by
    let ret1 : (cotangentStageOneGrading R n ᵍ⊗[R] dpGrad R (ι → R) (-2)) →ₗ[R]
        ExtAlg R (Fin n → R) :=
      ((exteriorTateRetraction (𝒜 := koszulGrading R (Fin n → R)) (M := Fin n → R) (q := -1)).comp
        (dpTateRetraction (𝒜 := cotangentStageOneGrading R n) (V := ι → R) (q := -2))).toLinearMap
    suffices hlin : koszulSeqDifferential f_x ∘ₗ ret1 = ret1 ∘ₗ cotangentCompletionDiff f_x H from
      LinearMap.congr_fun hlin x
    apply gradedTensor_linearMap_ext (cotangentStageOneGrading R n) (dpGrad R (ι → R) (-2))
    intro _ _ a _ w _
    simp only [ret1, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      cotangentCompletionDiff_def, dpTateDifferential_tmul, map_add, map_mul,
      cotangentRetraction_dpTateDerivation_eq_zero H w, mul_zero, add_zero, dpTateRetraction_tmul,
      map_smul]
    congr 1
    let ret0 : (koszulGrading R (Fin n → R) ᵍ⊗[R] extGrad R (Fin n → R) (-1)) →ₗ[R]
        ExtAlg R (Fin n → R) :=
      (exteriorTateRetraction (𝒜 := koszulGrading R (Fin n → R)) (M := Fin n → R)
        (q := -1)).toLinearMap
    suffices hlin0 : koszulSeqDifferential f_x ∘ₗ ret0 = ret0 ∘ₗ cotangentStageOneDiff f_x from
      LinearMap.congr_fun hlin0 a
    apply gradedTensor_linearMap_ext (koszulGrading R (Fin n → R)) (extGrad R (Fin n → R) (-1))
    intro _ _ c _ u _
    simp only [ret0, LinearMap.comp_apply, AlgHom.toLinearMap_apply, cotangentStageOneDiff_def,
      exteriorTateDifferential_tmul, exteriorTateDerivation_zero_eq_zero u, mul_zero, add_zero,
      exteriorTateRetraction_tmul, map_smul]

@[simp, grind =] theorem cotangentCompletionRetraction_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R)
    (x : cotangentStageOneGrading R n ᵍ⊗[R] dpGrad R (ι → R) (-2)) :
    cotangentCompletionRetraction f_x H x = exteriorTateRetraction (dpTateRetraction x) := rfl

/-- The retraction `𝒜_f → 𝒦_R(f_x)` is a left inverse to the inclusion `𝒦_R(f_x) ↪ 𝒜_f`. -/
@[simp, grind =] theorem cotangentCompletionRetraction_comp_include {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) :
    (cotangentCompletionRetraction f_x H).comp (cotangentCompletionInclude f_x H) =
      DGAlgHom.id (isDGAlgebra_koszulSeq f_x) := by
  ext a
  rw [DGAlgHom.comp_apply, DGAlgHom.id_apply, cotangentCompletionInclude_apply,
    cotangentCompletionRetraction_apply, dpTateRetraction_tmul, map_one, one_smul,
    exteriorTateRetraction_tmul, map_one, one_smul]

private noncomputable def dgAlgHomCohomologyZero {A B : Type*} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} (f : DGAlgHom hA hB) :
    hA.cohomologyGrading 0 →ₐ[R] hB.cohomologyGrading 0 where
  toFun c := ⟨f.cohomologyMap c.1, f.cohomologyMap.map_mem c.2⟩
  map_one' := Subtype.ext (map_one f.cohomologyMap)
  map_mul' _ _ := Subtype.ext (map_mul f.cohomologyMap _ _)
  map_zero' := Subtype.ext (map_zero f.cohomologyMap)
  map_add' _ _ := Subtype.ext (map_add f.cohomologyMap _ _)
  commutes' r := Subtype.ext (by
    dsimp only
    rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
    exact f.cohomologyMap.toAlgHom.commutes r)

private noncomputable def dgAlgHomCohomologyZeroEquiv {A B : Type*} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (incl : DGAlgHom hA hB) (retr : DGAlgHom hB hA)
    (hcomp : retr.comp incl = DGAlgHom.id hA)
    (hsurj : ∀ b ∈ ℬ 0, ∃ a ∈ 𝒜 0, incl a = b) (hA1 : 𝒜 1 = ⊥) :
    hB.cohomologyGrading 0 ≃ₐ[R] hA.cohomologyGrading 0 := by
  have hleft : (dgAlgHomCohomologyZero retr).comp (dgAlgHomCohomologyZero incl) =
      AlgHom.id R _ := by
    ext c; change retr.cohomologyMap (incl.cohomologyMap c.1) = c.1
    rw [← GradedAlgHom.comp_apply, ← DGAlgHom.cohomologyMap_comp, hcomp, DGAlgHom.cohomologyMap_id,
      GradedAlgHom.id_apply]
  have hright : (dgAlgHomCohomologyZero incl).comp (dgAlgHomCohomologyZero retr) =
      AlgHom.id R _ := by
    ext c
    obtain ⟨zc, hzc, hmk⟩ := hB.mem_cohomologyGrading.mp c.2
    obtain ⟨a, ha, ha_eq⟩ := hsurj zc.1 hzc
    have hda : dA a = 0 := by
      have h0 : dA a ∈ 𝒜 1 := by simpa only [zero_add] using hA.map_mem ha
      rw [hA1, Submodule.mem_bot] at h0; exact h0
    let ac : hA.cycles := ⟨a, hA.mem_cycles.mpr hda⟩
    let c₀ : hA.cohomologyGrading 0 :=
      ⟨Ideal.Quotient.mk _ ac, hA.mem_cohomologyGrading.mpr ⟨ac, ha, rfl⟩⟩
    have hc_eq : c = dgAlgHomCohomologyZero incl c₀ := by
      apply Subtype.ext; rw [← hmk]; change _ = incl.cohomologyMap (Ideal.Quotient.mk _ ac)
      rw [DGAlgHom.cohomologyMap_mk]; congr 1
      exact Subtype.ext (by rw [DGAlgHom.cyclesMap_apply_coe, ha_eq])
    change ((dgAlgHomCohomologyZero incl).comp (dgAlgHomCohomologyZero retr) c :
      hB.Cohomology) = c.1
    rw [hc_eq, AlgHom.comp_apply]
    have hstep := AlgHom.congr_fun hleft c₀
    rw [AlgHom.comp_apply, AlgHom.id_apply] at hstep; rw [hstep]
  exact AlgEquiv.ofAlgHom (dgAlgHomCohomologyZero retr) (dgAlgHomCohomologyZero incl) hleft hright

/-- Canonical `R`-algebra isomorphism `H^0(𝒜_f) ≃ₐ[R] R ⧸ Ideal.span (Set.range f_x)`. -/
noncomputable def cotangentCompletionCohomologyZeroEquiv {n : ℕ} {ι : Type*} [Fintype ι]
    (f_x : Fin n → R) (H : ι → Fin n → R) :
    (isDGAlgebra_cotangentCompletion f_x H).cohomologyGrading 0 ≃ₐ[R]
      R ⧸ Ideal.span (Set.range f_x) := by
  refine (dgAlgHomCohomologyZeroEquiv (cotangentCompletionInclude f_x H)
    (cotangentCompletionRetraction f_x H) (cotangentCompletionRetraction_comp_include f_x H)
    (fun b hb ↦ ?_) (koszulGrading_of_pos (by decide))).trans
    ((koszulCohomologyZeroEquiv (Fintype.linearCombination R f_x)).trans
      (Ideal.quotientEquivAlgOfEq R (Fintype.range_linearCombination R f_x)))
  have hnp0 := isNonpositivelyGraded_koszulGrading R (Fin n → R)
  have hnp1 : IsNonpositivelyGraded (cotangentStageOneGrading R n) :=
    isNonpositivelyGraded_exteriorTate hnp0 (by decide)
  rw [cotangentCompletionGrading_def,
    gradedTensorGrading_dividedPowerScaledGrading_eq_map_includeLeft
      (V := ι → R) (q := -2) (p := 0) hnp1 (by decide) (by decide)] at hb
  obtain ⟨y, hy, rfl⟩ := hb
  rw [cotangentStageOneGrading_def,
    gradedTensorGrading_exteriorScaledGrading_eq_map_includeLeft
      (M := Fin n → R) (q := -1) (p := 0) hnp0 (by decide) (by decide)] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  refine ⟨a, ha, ?_⟩
  rw [cotangentCompletionInclude_apply]
  change (a ᵍ⊗ₜ[R] 1) ᵍ⊗ₜ[R] 1 = gradedTensorIncludeLeft (cotangentStageOneGrading R n)
    (dpGrad R (ι → R) (-2)) (gradedTensorIncludeLeft (koszulGrading R (Fin n → R))
      (extGrad R (Fin n → R) (-1)) a)
  rw [gradedTensorIncludeLeft_apply, gradedTensorIncludeLeft_apply]
end CotangentCompletion

section PrimitiveExtraction
variable {R : Type*} [CommRing R]
/-- The `R`-linear contraction functional `κ(w) = ∑ a, c a * w a` for `c : Fin r → R`. -/
@[expose] def primitiveExtraction {r : ℕ} (c : Fin r → R) : (Fin r → R) →ₗ[R] R where
  toFun w := ∑ a : Fin r, c a * w a
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' s w := by simp [Finset.mul_sum, mul_left_comm]

/-- Definitional unfolding of `primitiveExtraction`. -/
theorem primitiveExtraction_def {r : ℕ} (c : Fin r → R) (w : Fin r → R) :
    primitiveExtraction c w = ∑ a : Fin r, c a * w a := rfl

@[simp, grind =] theorem primitiveExtraction_apply {r : ℕ} (c : Fin r → R) (w : Fin r → R) :
    primitiveExtraction c w = ∑ a : Fin r, c a * w a := rfl

/-- When `∑ a, c a * b a = 1`, `primitiveExtraction c b = 1`. -/
theorem primitiveExtraction_self {r : ℕ} {c b : Fin r → R} (hcb : ∑ a, c a * b a = 1) :
    primitiveExtraction c b = 1 := hcb

/-- When `τ a = f * b a` and `∑ a, c a * b a = 1`, `primitiveExtraction c τ = f`. -/
theorem primitiveExtraction_factor {r : ℕ} {f : R} {τ b c : Fin r → R}
    (hτ : ∀ a, τ a = f * b a) (hcb : ∑ a, c a * b a = 1) : primitiveExtraction c τ = f := by
  rw [primitiveExtraction_apply]
  calc ∑ a, c a * τ a = ∑ a, f * (c a * b a) := Finset.sum_congr rfl fun a _ ↦ by rw [hτ a]; ring
    _ = f * ∑ a, c a * b a := (Finset.mul_sum _ _ _).symm
    _ = f := by rw [hcb, mul_one]

/-- Overlap uniqueness: if `∑ a, c a * b a = 1` and `∀ a, f₁ * b a = f₂ * b a`, then `f₁ = f₂`. -/
theorem eq_of_primitive_mul_eq {r : ℕ} {f₁ f₂ : R} {b c : Fin r → R}
    (hcb : ∑ a, c a * b a = 1) (heq : ∀ a, f₁ * b a = f₂ * b a) : f₁ = f₂ :=
  (primitiveExtraction_factor (τ := fun a ↦ f₁ * b a) (fun _ ↦ rfl) hcb).symm.trans
    (primitiveExtraction_factor (τ := fun a ↦ f₁ * b a) heq hcb)

/-- **Primitive extraction variation formula**: for any derivation `D : Derivation R₀ R R`,
if `τ a = f * b a` and `∑ a, c a * b a = 1`, then `D f = κ(D ∘ τ) - f * κ(D ∘ b)`. -/
theorem primitiveExtraction_derivation {R₀ : Type*} [CommRing R₀] [Algebra R₀ R]
    (D : Derivation R₀ R R) {r : ℕ} {f : R} {τ b c : Fin r → R}
    (hτ : ∀ a, τ a = f * b a) (hcb : ∑ a, c a * b a = 1) :
    D f = primitiveExtraction c (D ∘ τ) - f * primitiveExtraction c (D ∘ b) := by
  have hcalc : primitiveExtraction c (D ∘ τ) = f * primitiveExtraction c (D ∘ b) + D f := by
    simp only [primitiveExtraction_apply, Function.comp_apply]
    calc ∑ a, c a * D (τ a) = ∑ a, c a * (f * D (b a) + b a * D f) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hτ a, D.leibniz, smul_eq_mul, smul_eq_mul]
      _ = ∑ a, (f * (c a * D (b a)) + (c a * b a) * D f) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ a, f * (c a * D (b a))) + ∑ a, (c a * b a) * D f := Finset.sum_add_distrib
      _ = f * (∑ a, c a * D (b a)) + (∑ a, c a * b a) * D f := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = f * (∑ a, c a * D (b a)) + D f := by rw [hcb, one_mul]
  rw [hcalc, add_sub_cancel_left]

/-- Independence of the variation formula from the choice of splitting vector `c`. -/
theorem primitiveExtraction_derivation_indep {R₀ : Type*} [CommRing R₀] [Algebra R₀ R]
    (D : Derivation R₀ R R) {r : ℕ} {f : R} {τ b c₁ c₂ : Fin r → R}
    (hτ : ∀ a, τ a = f * b a) (hc₁ : ∑ a, c₁ a * b a = 1) (hc₂ : ∑ a, c₂ a * b a = 1) :
    primitiveExtraction c₁ (D ∘ τ) - f * primitiveExtraction c₁ (D ∘ b) =
      primitiveExtraction c₂ (D ∘ τ) - f * primitiveExtraction c₂ (D ∘ b) :=
  (primitiveExtraction_derivation D hτ hc₁).symm.trans (primitiveExtraction_derivation D hτ hc₂)

/-- On `ExteriorAlgebra R (Fin r → R)`, interior contraction `koszulSeqDifferential c` extracts `1`
from `ι R b` and `algebraMap R _ f` from `f • ι R b`, while `(ι R b) ^ 2 = 0`. -/
theorem koszulSeqDifferential_primitive_extract {r : ℕ} {f : R} {b c : Fin r → R}
    (hcb : ∑ a, c a * b a = 1) :
    koszulSeqDifferential c (_root_.ExteriorAlgebra.ι R b) = 1 ∧
      koszulSeqDifferential c (f • _root_.ExteriorAlgebra.ι R b) = algebraMap R _ f ∧
      _root_.ExteriorAlgebra.ι R b * _root_.ExteriorAlgebra.ι R b = 0 := by
  have h1 : koszulSeqDifferential c (_root_.ExteriorAlgebra.ι R b) = 1 := by
    rw [koszulSeqDifferential_def, koszulDGDifferential_ι, Fintype.linearCombination_apply]
    have hsum : ∑ a, b a • c a = 1 := by simpa only [smul_eq_mul, mul_comm] using hcb
    rw [hsum, map_one]
  exact ⟨h1, by rw [map_smul, h1, Algebra.algebraMap_eq_smul_one],
    _root_.ExteriorAlgebra.ι_sq_zero b⟩
end PrimitiveExtraction

section Witnesses
/-- Nontrivial positive and negative witness over `ℤ` for strict and homotopy Koszul factorization.
-/
theorem exists_nontrivial_koszulFactorization_witness :
    Nontrivial ℤ ∧ Function.Injective ((2 : ℤ) * ·) ∧
      (∃ b : Fin 2 → ℤ, (∀ a, (![2, 2] : Fin 2 → ℤ) a = 2 * b a) ∧
        ∑ a, b a * (![1, -1] : Fin 2 → ℤ) a = 0) ∧
      (∑ a, (![1, 1] : Fin 2 → ℤ) a * (![2, -2] : Fin 2 → ℤ) a = 0 ∧
        ¬ ∃ b : Fin 2 → ℤ, ∀ a, (![1, 1] : Fin 2 → ℤ) a = 2 * b a) ∧
      ¬ ∃ g ∈ koszulGrading ℤ (Fin 2 → ℤ) (-1), ∃ h ∈ koszulGrading ℤ (Fin 2 → ℤ) (-2),
        koszulSeqDifferential (![2, -2] : Fin 2 → ℤ) g = 0 ∧
        _root_.ExteriorAlgebra.ι ℤ (![1, 1] : Fin 2 → ℤ) =
          (2 : ℤ) • g + koszulSeqDifferential (![2, -2] : Fin 2 → ℤ) h := by
  have h2inj : Function.Injective ((2 : ℤ) * ·) := fun a b h ↦ by dsimp only at h; omega
  refine ⟨inferInstance, h2inj, ⟨![1, 1], fun a ↦ by fin_cases a <;> decide, by decide⟩,
    ⟨by decide, fun ⟨b, hb⟩ ↦ by
      have h0 := hb 0; simp only [Matrix.cons_val_zero] at h0; omega⟩, ?_⟩
  rintro ⟨g, -, h, hh, -, heq⟩
  have hspan := ιInv_koszulSeqDifferential_mem_span (![2, -2] : Fin 2 → ℤ) hh 0
  have hle : Ideal.span (Set.range (![2, -2] : Fin 2 → ℤ)) ≤ Ideal.span {(2 : ℤ)} := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Ideal.subset_span rfl
    · exact neg_mem (Ideal.subset_span rfl)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hle hspan)
  have h0 := congrArg (fun x : ExtAlg ℤ (Fin 2 → ℤ) ↦ _root_.ExteriorAlgebra.ιInv x 0) heq
  simp only [ιInv_ι, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero] at h0
  omega

/-- Separating witness over `ℤ` showing homotopy factorization is strictly weaker than strict
factorization. -/
theorem exists_nontrivial_homotopy_not_strict_witness :
    Nontrivial ℤ ∧
      (¬ ∃ b : Fin 2 → ℤ, ∀ a, (![0, 1] : Fin 2 → ℤ) a = 2 * b a) ∧
      (∃ g ∈ koszulGrading ℤ (Fin 2 → ℤ) (-1), ∃ h ∈ koszulGrading ℤ (Fin 2 → ℤ) (-2),
        koszulSeqDifferential (![1, 0] : Fin 2 → ℤ) g = 0 ∧
        _root_.ExteriorAlgebra.ι ℤ (![0, 1] : Fin 2 → ℤ) =
          (2 : ℤ) • g + koszulSeqDifferential (![1, 0] : Fin 2 → ℤ) h) := by
  refine ⟨inferInstance, fun ⟨b, hb⟩ ↦ by have h1 := hb 1; simp at h1; omega, ?_⟩
  let e₀ : Fin 2 → ℤ := Pi.single 0 1
  let e₁ : Fin 2 → ℤ := Pi.single 1 1
  let h : ExtAlg ℤ (Fin 2 → ℤ) := _root_.ExteriorAlgebra.ι ℤ e₀ * _root_.ExteriorAlgebra.ι ℤ e₁
  have hh : h ∈ koszulGrading ℤ (Fin 2 → ℤ) (-2) :=
    (show (-1 : ℤ) + (-1 : ℤ) = -2 by decide) ▸
      SetLike.GradedMul.mul_mem (ι_mem_koszulGrading e₀) (ι_mem_koszulGrading e₁)
  refine ⟨0, zero_mem _, h, hh, map_zero _, ?_⟩
  rw [smul_zero, zero_add, koszulSeqDifferential_def,
    koszulDGDifferential_leibniz _ (ι_mem_koszulGrading e₀) (_root_.ExteriorAlgebra.ι ℤ e₁),
    koszulDGDifferential_ι, koszulDGDifferential_ι]
  have h0 : Fintype.linearCombination ℤ (![1, 0] : Fin 2 → ℤ) e₀ = 1 := by
    simp [e₀, Fintype.linearCombination_apply, Fin.sum_univ_two]
  have h1 : Fintype.linearCombination ℤ (![1, 0] : Fin 2 → ℤ) e₁ = 0 := by
    simp [e₁, Fintype.linearCombination_apply, Fin.sum_univ_two]
  rw [h0, h1, map_one, one_mul, map_zero, mul_zero, smul_zero, add_zero]
  congr 1; ext a; fin_cases a <;> simp [e₁]

/-- Nontrivial characteristic-zero witness over `ℚ`: `f = X 0 ^ 3 + X 1 ^ 3` has order `3 ≥ 2`, so
`pderiv · f` admits no strict factorization `f * b i`. -/
theorem exists_nontrivial_gradient_obstruction_witness :
    ∃ f : MvPowerSeries (Fin 2) ℚ, f ≠ 0 ∧ (2 : ℕ∞) ≤ f.order ∧
      ¬ ∃ b : Fin 2 → MvPowerSeries (Fin 2) ℚ, ∀ i, MvPowerSeries.pderiv i f = f * b i := by
  let f : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 ^ 3 + MvPowerSeries.X 1 ^ 3
  have hf0 : f ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 3)) h0
    have hne : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single (1 : Fin 2) 3 := fun h ↦ by
      have := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simp at this
    simp [f, MvPowerSeries.coeff_X_pow, hne] at hc
  have hord : (2 : ℕ∞) ≤ f.order := by
    have hpow : ∀ i : Fin 2, (3 : ℕ∞) ≤ (MvPowerSeries.X i ^ 3 : MvPowerSeries (Fin 2) ℚ).order :=
      fun i ↦ MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 3 (by simp)
    exact le_trans (by decide : (2 : ℕ∞) ≤ 3)
      (le_trans (le_min (hpow 0) (hpow 1)) MvPowerSeries.min_order_le_add)
  exact ⟨f, hf0, hord,
    not_exists_gradient_strictFactorization hf0 (le_trans (by decide : (1 : ℕ∞) ≤ 2) hord)⟩

/-- Nontrivial witness for shifted cotangent completion over `ℚ[x, t]` with `f = x^3 + t * x`. -/
theorem exists_nontrivial_cotangentCompletion_witness :
    let R := MvPolynomial (Fin 2) ℚ
    let f : R := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 * MvPolynomial.X 0
    let f_x : Fin 1 → R := fun _ ↦ MvPolynomial.pderiv 0 f
    let H : Fin 2 → Fin 1 → R := fun α _ ↦ MvPolynomial.pderiv α (MvPolynomial.pderiv 0 f)
    Nontrivial R ∧
      cotangentCompletionDiff f_x H (cotangentTheta R 1 (Fin 2) 0) = 0 ∧
      cotangentCompletionDiff f_x H (cotangentEta R 1 (Fin 2) 0) =
        algebraMap R _ (3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) ∧
      cotangentCompletionDiff f_x H (cotangentP R 1 (0 : Fin 2)) =
        -(6 * MvPolynomial.X 0 : R) • cotangentTheta R 1 (Fin 2) 0 ∧
      cotangentCompletionDiff f_x H (cotangentP R 1 (1 : Fin 2)) =
        -(1 : R) • cotangentTheta R 1 (Fin 2) 0 ∧
      Nonempty ((isDGAlgebra_cotangentCompletion f_x H).cohomologyGrading 0 ≃ₐ[R]
        R ⧸ Ideal.span (Set.range f_x)) := by
  intro R f f_x H
  have hfx0 : f_x 0 = 3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 := by
    simp [f_x, f, MvPolynomial.pderiv_X]
  have hH0 : H 0 0 = 6 * MvPolynomial.X 0 := by
    change MvPolynomial.pderiv 0 (f_x 0) = 6 * MvPolynomial.X 0
    rw [hfx0, map_add, show (3 : R) = MvPolynomial.C 3 from rfl, MvPolynomial.pderiv_C_mul]
    simp only [Fin.isValue, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one,
      MvPolynomial.pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one, nsmul_eq_mul,
      Nat.cast_ofNat, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, add_zero]
    rw [show MvPolynomial.C (3 : ℚ) = (3 : R) from rfl]; ring
  have hH1 : H 1 0 = 1 := by
    change MvPolynomial.pderiv 1 (f_x 0) = 1
    rw [hfx0, map_add, show (3 : R) = MvPolynomial.C 3 from rfl, MvPolynomial.pderiv_C_mul]
    simp [MvPolynomial.pderiv_X]
  refine ⟨inferInstance, cotangentCompletionDiff_theta f_x H 0,
    by rw [cotangentCompletionDiff_eta, hfx0],
    by rw [cotangentCompletionDiff_p, Fin.sum_univ_one, hH0, neg_smul],
    by rw [cotangentCompletionDiff_p, Fin.sum_univ_one, hH1, neg_smul],
    ⟨cotangentCompletionCohomologyZeroEquiv f_x H⟩⟩

/-- Nontrivial witness for primitive odd extraction and variation over `ℚ[t]` with `f = t^2 + 1`. -/
theorem exists_nontrivial_primitiveExtraction_witness :
    let R := MvPolynomial (Fin 1) ℚ
    let f : R := MvPolynomial.X 0 ^ 2 + 1
    let b : Fin 2 → R := ![1, MvPolynomial.X 0]
    let τ : Fin 2 → R := fun a ↦ f * b a
    let c : Fin 2 → R := ![1, 0]
    Nontrivial R ∧
      primitiveExtraction c b = 1 ∧
      primitiveExtraction c τ = f ∧
      MvPolynomial.pderiv (0 : Fin 1) f =
        primitiveExtraction c (MvPolynomial.pderiv (0 : Fin 1) ∘ τ) -
          f * primitiveExtraction c (MvPolynomial.pderiv (0 : Fin 1) ∘ b) := by
  dsimp only
  have hcb : ∑ a : Fin 2, (![1, 0] : Fin 2 → MvPolynomial (Fin 1) ℚ) a *
      (![1, MvPolynomial.X 0] : Fin 2 → MvPolynomial (Fin 1) ℚ) a = 1 := by
    simp [Fin.sum_univ_two]
  exact ⟨inferInstance, primitiveExtraction_self hcb, primitiveExtraction_factor (fun _ ↦ rfl) hcb,
    primitiveExtraction_derivation (MvPolynomial.pderiv (0 : Fin 1)) (fun _ ↦ rfl) hcb⟩
end Witnesses

end TauCeti
