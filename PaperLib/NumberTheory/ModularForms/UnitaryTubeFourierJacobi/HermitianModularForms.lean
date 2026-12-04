module

public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.SimilitudeTubeDomain
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.SiegelPicardDomain
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.HermitianFourierExpansion
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.CanonicalAutomorphyFactor
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.UnitaryDoublingCayley
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.UnitaryDoublingPullback
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.TubeFourierJacobi

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Hermitian and Unitary Tube Modular Forms, `q`-Expansion Principle, and Hecke Substitutions

This module defines holomorphicity on `UnitaryTubeSpace γ₀`, bundled `HermitianModularForm` and
`UnitaryTubeModularForm` spaces with `FunLike` and `Module ℂ` structures and graded
multiplication, proves the `q`-expansion and Fourier–Jacobi uniqueness principles, establishes
algebraic `R`-subalgebra closure (including over `O_{K,(p)}` and `ℤ_{(p)}`), and develops
Siegel Levi and upper-triangular parabolic Hecke substitutions.

All results are proved strictly from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.HermitianModular.tubeOpenDomain`,
  `PaperLib.HermitianModular.tubeExtend`,
  `PaperLib.HermitianModular.IsTubeHolomorphic`:
  open unitary tube domain in `(s ⊕ t) → s → ℂ` and `ℂ`-holomorphicity on `UnitaryTubeSpace`.
* `PaperLib.HermitianModular.HermitianModularForm`,
  `PaperLib.HermitianModular.UnitaryTubeModularForm`:
  weight-`(k₁, k₂)` automorphic, holomorphic, strip-bounded modular forms with positive
  semidefinite Fourier / Fourier–Jacobi expansions.
* `PaperLib.HermitianModular.IsArithmeticHermitianModularForm`,
  `PaperLib.HermitianModular.IsArithmeticTubeModularForm`:
  subring `R`-integrality of Fourier and Fourier–Jacobi `q`-expansions.
* `PaperLib.HermitianModular.hermitianUpperParabolicGL`,
  `PaperLib.HermitianModular.hermitianUpperParabolicGUPos`,
  `PaperLib.HermitianModular.hermitianLeviGUPos`,
  `PaperLib.HermitianModular.hermitianUpperUnipotentGUPos`:
  upper-triangular Siegel parabolic, Levi, and unipotent elements in `GU^+(J_I)`.

## Main results

* `PaperLib.HermitianModular.hermitianModularForm_qExpansion_principle`,
  `PaperLib.HermitianModular.unitaryTubeModularForm_fjExpansion_principle`:
  `q`-expansion and Fourier–Jacobi uniqueness principles.
* `PaperLib.HermitianModular.hermitianModularForm_localizedSubring_closed`:
  `O_{K,(p)}`-subalgebra closure of arithmetic Hermitian modular forms.
* `PaperLib.HermitianModular.hermitianFourierExpansion_weightSlash_hermitianLeviGUPos`,
  `PaperLib.HermitianModular.hermitianFourierExpansion_weightSlash_hermitianUpperUnipotentGUPos`:
  Fourier coefficient formulas under Siegel Levi and unipotent Hecke substitutions.
* `PaperLib.HermitianModular.IsHermitianHolomorphic.comp_hermitianUpperParabolicGUPos`,
  `PaperLib.HermitianModular.isBoundedOnHermitianStrip_comp_hermitianUpperParabolicGUPos`:
  preservation of holomorphicity and strip-boundedness under parabolic Hecke substitutions.

## References

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. 93,
  Amer. Math. Soc., 1997, ISBN 978-0-8218-0574-9.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Math. Surveys Monogr. 82,
  Amer. Math. Soc., 2000, ISBN 978-0-8218-2671-3.
-/

public section

noncomputable section

open Matrix
open UnitarySimilitude
open PaperLib.UnitarySimilitude
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace PaperLib.HermitianModular

/-! ### 1. Tube Holomorphicity and Modular Form Carriers -/

section HolomorphicityAndForms

theorem IsHermitianHolomorphic.neg {I V : Type*} [Fintype I] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {F : HermitianUpperHalfSpace I → V}
    (h : IsHermitianHolomorphic F) : IsHermitianHolomorphic (-F) :=
  (isHermitianHolomorphic_iff _).mpr <| ((isHermitianHolomorphic_iff _).mp h).neg.congr
    fun _ hM ↦ by simp only [hermitianExtend_apply_mem _ hM, Pi.neg_apply]

/-- Open unitary tube domain `{M : (s ⊕ t) → s → ℂ | IsInUnitaryTubeDomain γ₀ (Matrix.of M)}`. -/
def tubeOpenDomain (s : Type*) {t : Type*} [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ) :
    Set ((s ⊕ t) → s → ℂ) :=
  {M | IsInUnitaryTubeDomain γ₀ (Matrix.of M)}

@[simp, grind =] theorem mem_tubeOpenDomain_iff {s t : Type*} [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} {M : (s ⊕ t) → s → ℂ} :
    M ∈ tubeOpenDomain s γ₀ ↔ IsInUnitaryTubeDomain γ₀ (Matrix.of M) := Iff.rfl

/-- Extension of `f : UnitaryTubeSpace γ₀ → V` by `0` outside `tubeOpenDomain s γ₀`. -/
def tubeExtend {s t V : Type*} [Fintype t] [DecidableEq t] [Zero V] {γ₀ : GL t ℂ}
    (f : UnitaryTubeSpace (s := s) γ₀ → V) (M : (s ⊕ t) → s → ℂ) : V := by
  classical
  exact if h : M ∈ tubeOpenDomain s γ₀ then
    f (UnitaryTubeSpace.ofIsInUnitaryTubeDomain (mem_tubeOpenDomain_iff.mp h))
  else 0

@[simp] theorem tubeExtend_apply_mem {s t V : Type*} [Fintype t] [DecidableEq t] [Zero V]
    {γ₀ : GL t ℂ} (f : UnitaryTubeSpace (s := s) γ₀ → V) {M : (s ⊕ t) → s → ℂ}
    (h : M ∈ tubeOpenDomain s γ₀) :
    tubeExtend f M =
      f (UnitaryTubeSpace.ofIsInUnitaryTubeDomain (mem_tubeOpenDomain_iff.mp h)) := by
  classical exact dite_eq_left h

theorem tubeExtend_val {s t V : Type*} [Fintype t] [DecidableEq t] [Zero V]
    {γ₀ : GL t ℂ} (f : UnitaryTubeSpace (s := s) γ₀ → V) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeExtend f (Matrix.of.symm Z.val) = f Z := by
  have hZ : Matrix.of.symm Z.val ∈ tubeOpenDomain s γ₀ :=
    mem_tubeOpenDomain_iff.mpr (by rw [Equiv.apply_symm_apply]; exact Z.isIn_domain)
  rw [tubeExtend_apply_mem f hZ]
  exact congrArg f (UnitaryTubeSpace.coe_inj.mp (UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain _))

/-- Holomorphicity of `f : UnitaryTubeSpace γ₀ → V` on `tubeOpenDomain s γ₀`. -/
def IsTubeHolomorphic {s t V : Type*} [Fintype t] [DecidableEq t]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (γ₀ : GL t ℂ)
    (f : UnitaryTubeSpace (s := s) γ₀ → V) : Prop :=
  DifferentiableOn ℂ (tubeExtend f) (tubeOpenDomain s γ₀)

theorem isTubeHolomorphic_iff {s t V : Type*} [Fintype t] [DecidableEq t]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (γ₀ : GL t ℂ)
    (f : UnitaryTubeSpace (s := s) γ₀ → V) :
    IsTubeHolomorphic γ₀ f ↔ DifferentiableOn ℂ (tubeExtend f) (tubeOpenDomain s γ₀) := Iff.rfl

theorem isTubeHolomorphic_const {s t V : Type*} [Fintype t] [DecidableEq t]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (γ₀ : GL t ℂ) (c : V) :
    IsTubeHolomorphic γ₀ (fun _ : UnitaryTubeSpace (s := s) γ₀ ↦ c) :=
  (differentiableOn_const c).congr fun _ hM ↦ tubeExtend_apply_mem _ hM

theorem IsTubeHolomorphic.add {s t V : Type*} [Finite s] [Fintype t] [DecidableEq t]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {γ₀ : GL t ℂ}
    {f₁ f₂ : UnitaryTubeSpace (s := s) γ₀ → V}
    (h₁ : IsTubeHolomorphic γ₀ f₁) (h₂ : IsTubeHolomorphic γ₀ f₂) :
    IsTubeHolomorphic γ₀ (f₁ + f₂) := by
  let _ := Fintype.ofFinite s
  exact (isTubeHolomorphic_iff _ _).mpr <|
    (((isTubeHolomorphic_iff _ _).mp h₁).add ((isTubeHolomorphic_iff _ _).mp h₂)).congr
      fun _ hM ↦ by simp only [Pi.add_apply, tubeExtend_apply_mem _ hM]

theorem IsTubeHolomorphic.neg {s t V : Type*} [Finite s] [Fintype t] [DecidableEq t]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {γ₀ : GL t ℂ}
    {f : UnitaryTubeSpace (s := s) γ₀ → V} (h : IsTubeHolomorphic γ₀ f) :
    IsTubeHolomorphic γ₀ (-f) := by
  let _ := Fintype.ofFinite s
  exact (isTubeHolomorphic_iff _ _).mpr <|
    ((isTubeHolomorphic_iff _ _).mp h).neg.congr fun _ hM ↦ by
      simp only [Pi.neg_apply, tubeExtend_apply_mem _ hM]

theorem IsTubeHolomorphic.smul {s t V : Type*} [Finite s] [Fintype t] [DecidableEq t]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {γ₀ : GL t ℂ} (c : ℂ)
    {f : UnitaryTubeSpace (s := s) γ₀ → V} (h : IsTubeHolomorphic γ₀ f) :
    IsTubeHolomorphic γ₀ (c • f) := by
  let _ := Fintype.ofFinite s
  exact (isTubeHolomorphic_iff _ _).mpr <|
    (((isTubeHolomorphic_iff _ _).mp h).const_smul c).congr fun _ hM ↦ by
      simp only [Pi.smul_apply, tubeExtend_apply_mem _ hM]

theorem IsTubeHolomorphic.mul {s t : Type*} [Finite s] [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} {f₁ f₂ : UnitaryTubeSpace (s := s) γ₀ → ℂ}
    (h₁ : IsTubeHolomorphic γ₀ f₁) (h₂ : IsTubeHolomorphic γ₀ f₂) :
    IsTubeHolomorphic γ₀ (f₁ * f₂) := by
  let _ := Fintype.ofFinite s
  exact (isTubeHolomorphic_iff _ _).mpr <|
    (((isTubeHolomorphic_iff _ _).mp h₁).mul ((isTubeHolomorphic_iff _ _).mp h₂)).congr
      fun _ hM ↦ by simp only [Pi.mul_apply, tubeExtend_apply_mem _ hM]

/-- Restricting a holomorphic function on `UnitaryTubeSpace γ₀` to `w = 0` yields a holomorphic
function on `HermitianUpperHalfSpace s`. -/
theorem IsTubeHolomorphic.comp_tubeSubdomainEmbedSpace {s t V : Type*} [Fintype s] [Fintype t]
    [DecidableEq t] [NormedAddCommGroup V] [NormedSpace ℂ V] {γ₀ : GL t ℂ}
    {f : UnitaryTubeSpace (s := s) γ₀ → V} (hf : IsTubeHolomorphic γ₀ f) :
    IsHermitianHolomorphic (fun τ ↦ f (tubeSubdomainEmbedSpace γ₀ τ)) := by
  rw [isHermitianHolomorphic_iff]
  let L : (s → s → ℂ) →L[ℂ] ((s ⊕ t) → s → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.of.symm (tubePoint (Matrix.of M) 0)
        map_add' := fun A B ↦ by ext i j; rcases i with i | i <;> simp [tubePoint_def]
        map_smul' := fun c A ↦ by ext i j; rcases i with i | i <;> simp [tubePoint_def] }
  have hmaps : Set.MapsTo L (hermitianOpenDomain s) (tubeOpenDomain s γ₀) := by
    intro M hM
    rw [mem_hermitianOpenDomain_iff] at hM
    let τ := HermitianUpperHalfSpace.ofIsHermitianUpperHalf hM
    have hLM : Matrix.of (L M) = (tubeSubdomainEmbedSpace γ₀ τ).val := by
      rw [val_tubeSubdomainEmbedSpace, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
      exact Equiv.apply_symm_apply _ _
    rw [mem_tubeOpenDomain_iff, hLM]
    exact (tubeSubdomainEmbedSpace γ₀ τ).isIn_domain
  refine (hf.comp L.differentiable.differentiableOn hmaps).congr fun M hM ↦ ?_
  rw [Function.comp_apply, hermitianExtend_apply_mem _ hM, tubeExtend_apply_mem _ (hmaps hM)]
  congr 1; apply UnitaryTubeSpace.coe_inj.mp
  rw [val_tubeSubdomainEmbedSpace, UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain,
    HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
  exact (Equiv.apply_symm_apply _ _).symm

/-- Pulling back a holomorphic function on `H_{n₁ ⊕ n₂}` along `τ₁ ↦ diag(τ₁, τ₂)` preserves
holomorphicity. -/
theorem IsHermitianHolomorphic.comp_splitDoublingDomainEmbed_left {n₁ n₂ V : Type*} [Fintype n₁]
    [Fintype n₂] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : HermitianUpperHalfSpace (n₁ ⊕ n₂) → V} (hF : IsHermitianHolomorphic F)
    (τ₂ : HermitianUpperHalfSpace n₂) :
    IsHermitianHolomorphic (fun τ₁ ↦ F (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂)) := by
  rw [isHermitianHolomorphic_iff] at hF ⊢
  let L : (n₁ → n₁ → ℂ) →L[ℂ] ((n₁ ⊕ n₂) → (n₁ ⊕ n₂) → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.of.symm (fromBlocks (Matrix.of M) 0 0 0)
        map_add' := fun A B ↦ by ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
        map_smul' := fun c A ↦ by ext i j; rcases i with i | i <;> rcases j with j | j <;> simp }
  let φ : (n₁ → n₁ → ℂ) → ((n₁ ⊕ n₂) → (n₁ ⊕ n₂) → ℂ) :=
    fun M ↦ L M + Matrix.of.symm (fromBlocks 0 0 0 τ₂.val)
  have hmaps : Set.MapsTo φ (hermitianOpenDomain n₁) (hermitianOpenDomain (n₁ ⊕ n₂)) := by
    intro M hM
    rw [mem_hermitianOpenDomain_iff] at hM ⊢
    let W := splitDoublingDomainEmbed n₁ n₂ (HermitianUpperHalfSpace.ofIsHermitianUpperHalf hM) τ₂
    have hW : Matrix.of (φ M) = W.val := by
      rw [val_splitDoublingDomainEmbed, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [φ, L]
    rw [hW]; exact W.isHermitianUpperHalf
  have hφ_diff : DifferentiableOn ℂ φ (hermitianOpenDomain n₁) :=
    (L.differentiable.add (differentiable_const _)).differentiableOn
  refine (hF.comp hφ_diff hmaps).congr fun M hM ↦ ?_
  rw [Function.comp_apply, hermitianExtend_apply_mem _ hM, hermitianExtend_apply_mem _ (hmaps hM)]
  congr 1; apply HermitianUpperHalfSpace.ext
  rw [val_splitDoublingDomainEmbed, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf,
    HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [φ, L]

/-- Pulling back a holomorphic function on `H_{n₁ ⊕ n₂}` along `τ₂ ↦ diag(τ₁, τ₂)` preserves
holomorphicity. -/
theorem IsHermitianHolomorphic.comp_splitDoublingDomainEmbed_right {n₁ n₂ V : Type*} [Fintype n₁]
    [Fintype n₂] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : HermitianUpperHalfSpace (n₁ ⊕ n₂) → V} (hF : IsHermitianHolomorphic F)
    (τ₁ : HermitianUpperHalfSpace n₁) :
    IsHermitianHolomorphic (fun τ₂ ↦ F (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂)) := by
  rw [isHermitianHolomorphic_iff] at hF ⊢
  let L : (n₂ → n₂ → ℂ) →L[ℂ] ((n₁ ⊕ n₂) → (n₁ ⊕ n₂) → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.of.symm (fromBlocks 0 0 0 (Matrix.of M))
        map_add' := fun A B ↦ by ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
        map_smul' := fun c A ↦ by ext i j; rcases i with i | i <;> rcases j with j | j <;> simp }
  let φ : (n₂ → n₂ → ℂ) → ((n₁ ⊕ n₂) → (n₁ ⊕ n₂) → ℂ) :=
    fun M ↦ Matrix.of.symm (fromBlocks τ₁.val 0 0 0) + L M
  have hmaps : Set.MapsTo φ (hermitianOpenDomain n₂) (hermitianOpenDomain (n₁ ⊕ n₂)) := by
    intro M hM
    rw [mem_hermitianOpenDomain_iff] at hM ⊢
    let W := splitDoublingDomainEmbed n₁ n₂ τ₁ (HermitianUpperHalfSpace.ofIsHermitianUpperHalf hM)
    have hW : Matrix.of (φ M) = W.val := by
      rw [val_splitDoublingDomainEmbed, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [φ, L]
    rw [hW]; exact W.isHermitianUpperHalf
  have hφ_diff : DifferentiableOn ℂ φ (hermitianOpenDomain n₂) :=
    ((differentiable_const _).add L.differentiable).differentiableOn
  refine (hF.comp hφ_diff hmaps).congr fun M hM ↦ ?_
  rw [Function.comp_apply, hermitianExtend_apply_mem _ hM, hermitianExtend_apply_mem _ (hmaps hM)]
  congr 1; apply HermitianUpperHalfSpace.ext
  rw [val_splitDoublingDomainEmbed, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf,
    HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [φ, L]

/-- Holomorphic Hermitian modular form of weight `(k₁, k₂)` for `Γ ≤ GU^+(J_I)`, character `χ`,
and translation lattice `L ≤ Herm_I(ℂ)`. -/
@[ext]
structure HermitianModularForm (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (Γ : Subgroup (GUPos (Matrix.J I ℂ))) (χ : Γ →* ℂˣ)
    (L : AddSubgroup (Matrix I I ℂ)) (k₁ k₂ : ℤ) where
  /-- Underlying function on `HermitianUpperHalfSpace I`. -/
  toFun : HermitianUpperHalfSpace I → ℂ
  /-- Weight-`(k₁, k₂)` automorphy with character `χ` under `Γ`. -/
  automorphic' : toFun ∈ (hermitianWeightFactor I k₁ k₂).classicalAutomorphicSubmodule Γ χ 1 ℂ
  /-- `ℂ`-holomorphicity on `HermitianUpperHalfSpace I`. -/
  holomorphic' : IsHermitianHolomorphic toFun
  /-- Boundedness on every Hermitian strip `Im(τ) ≥ Y₀ > 0`. -/
  bounded_strip' : IsBoundedOnHermitianStrip toFun
  /-- Positive semidefinite Fourier expansion on `L*` with absolute convergence. -/
  hasFourier' : ∃ a : Matrix I I ℂ → ℂ, HasHermitianFourierExpansion L toFun a ∧
    ∀ τ : HermitianUpperHalfSpace I,
      Summable fun β : Matrix I I ℂ ↦ ‖Complex.expTwoPiI ((β * τ.val).trace) • a β‖

instance (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (Γ : Subgroup (GUPos (Matrix.J I ℂ))) (χ : Γ →* ℂˣ)
    (L : AddSubgroup (Matrix I I ℂ)) (k₁ k₂ : ℤ) :
    FunLike (HermitianModularForm I Γ χ L k₁ k₂) (HermitianUpperHalfSpace I) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace HermitianModularForm

section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {χ : Γ →* ℂˣ}
  {L : AddSubgroup (Matrix I I ℂ)} {k₁ k₂ : ℤ}

@[simp] theorem toFun_eq_coe (f : HermitianModularForm I Γ χ L k₁ k₂) :
    f.toFun = (f : HermitianUpperHalfSpace I → ℂ) := rfl

instance : Zero (HermitianModularForm I Γ χ L k₁ k₂) where
  zero :=
    { toFun := 0
      automorphic' :=
        ((hermitianWeightFactor I k₁ k₂).classicalAutomorphicSubmodule Γ χ 1 ℂ).zero_mem
      holomorphic' := IsHermitianHolomorphic.const 0
      bounded_strip' := (isBoundedOnHermitianStrip_iff _).mpr fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩
      hasFourier' := ⟨0, (hasHermitianFourierExpansion_iff _ _ _).mpr
        ⟨fun _ h ↦ (h rfl).elim, fun _ ↦ by simp⟩, fun _ ↦ by simp [summable_zero]⟩ }

@[simp] theorem coe_zero : ((0 : HermitianModularForm I Γ χ L k₁ k₂) :
    HermitianUpperHalfSpace I → ℂ) = 0 := rfl

instance : Add (HermitianModularForm I Γ χ L k₁ k₂) where
  add f g :=
    { toFun := f.toFun + g.toFun
      automorphic' := ((hermitianWeightFactor I k₁ k₂).classicalAutomorphicSubmodule
        Γ χ 1 ℂ).add_mem f.automorphic' g.automorphic'
      holomorphic' := f.holomorphic'.add g.holomorphic'
      bounded_strip' := (isBoundedOnHermitianStrip_iff _).mpr fun Y₀ hY₀ ↦ by
        obtain ⟨C₁, hC₁⟩ := (isBoundedOnHermitianStrip_iff _).mp f.bounded_strip' Y₀ hY₀
        obtain ⟨C₂, hC₂⟩ := (isBoundedOnHermitianStrip_iff _).mp g.bounded_strip' Y₀ hY₀
        exact ⟨C₁ + C₂, fun τ hτ ↦
          (norm_add_le (f.toFun τ) (g.toFun τ)).trans (add_le_add (hC₁ τ hτ) (hC₂ τ hτ))⟩
      hasFourier' := by
        obtain ⟨a₁, h₁, hs₁⟩ := f.hasFourier'
        obtain ⟨a₂, h₂, hs₂⟩ := g.hasFourier'
        refine ⟨a₁ + a₂, hasHermitianFourierExpansion_add h₁ h₂, fun τ ↦ ?_⟩
        exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun β ↦ by rw [Pi.add_apply, smul_add]; exact norm_add_le _ _)
          ((hs₁ τ).add (hs₂ τ)) }

@[simp] theorem coe_add (f g : HermitianModularForm I Γ χ L k₁ k₂) :
    ((f + g : HermitianModularForm I Γ χ L k₁ k₂) : HermitianUpperHalfSpace I → ℂ) = f + g := rfl

instance : Neg (HermitianModularForm I Γ χ L k₁ k₂) where
  neg f :=
    { toFun := -f.toFun
      automorphic' := ((hermitianWeightFactor I k₁ k₂).classicalAutomorphicSubmodule
        Γ χ 1 ℂ).neg_mem f.automorphic'
      holomorphic' := f.holomorphic'.neg
      bounded_strip' := (isBoundedOnHermitianStrip_iff _).mpr fun Y₀ hY₀ ↦ by
        obtain ⟨C, hC⟩ := (isBoundedOnHermitianStrip_iff _).mp f.bounded_strip' Y₀ hY₀
        exact ⟨C, fun τ hτ ↦ by simpa using hC τ hτ⟩
      hasFourier' := by
        obtain ⟨a, h, hs⟩ := f.hasFourier'
        exact ⟨-a, hasHermitianFourierExpansion_neg h,
          fun τ ↦ (hs τ).congr fun β ↦ by simp [norm_neg]⟩ }

@[simp] theorem coe_neg (f : HermitianModularForm I Γ χ L k₁ k₂) :
    ((-f : HermitianModularForm I Γ χ L k₁ k₂) : HermitianUpperHalfSpace I → ℂ) = -f := rfl

instance : Sub (HermitianModularForm I Γ χ L k₁ k₂) where
  sub f g := f + -g

@[simp] theorem coe_sub (f g : HermitianModularForm I Γ χ L k₁ k₂) :
    ((f - g : HermitianModularForm I Γ χ L k₁ k₂) : HermitianUpperHalfSpace I → ℂ) = f - g := by
  ext τ; change (f + -g) τ = f τ - g τ; simp [sub_eq_add_neg]

instance : SMul ℂ (HermitianModularForm I Γ χ L k₁ k₂) where
  smul c f :=
    { toFun := c • f.toFun
      automorphic' := ((hermitianWeightFactor I k₁ k₂).classicalAutomorphicSubmodule
        Γ χ 1 ℂ).smul_mem c f.automorphic'
      holomorphic' := f.holomorphic'.smul c
      bounded_strip' := (isBoundedOnHermitianStrip_iff _).mpr fun Y₀ hY₀ ↦ by
        obtain ⟨C, hC⟩ := (isBoundedOnHermitianStrip_iff _).mp f.bounded_strip' Y₀ hY₀
        exact ⟨‖c‖ * C, fun τ hτ ↦ by
          simpa [norm_smul] using mul_le_mul_of_nonneg_left (hC τ hτ) (norm_nonneg c)⟩
      hasFourier' := by
        obtain ⟨a, h, hs⟩ := f.hasFourier'
        exact ⟨c • a, hasHermitianFourierExpansion_smul c h, fun τ ↦
          ((hs τ).mul_left ‖c‖).congr fun β ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring⟩ }

@[simp] theorem coe_smul (c : ℂ) (f : HermitianModularForm I Γ χ L k₁ k₂) :
    ((c • f : HermitianModularForm I Γ χ L k₁ k₂) : HermitianUpperHalfSpace I → ℂ) = c • f := rfl

instance : AddCommGroup (HermitianModularForm I Γ χ L k₁ k₂) :=
  let : SMul ℕ (HermitianModularForm I Γ χ L k₁ k₂) := ⟨fun n f ↦ (n : ℂ) • f⟩
  let : SMul ℤ (HermitianModularForm I Γ χ L k₁ k₂) := ⟨fun n f ↦ (n : ℂ) • f⟩
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ by ext τ; change ((n : ℂ) • f) τ = n • f τ; simp [nsmul_eq_mul])
    (fun f n ↦ by ext τ; change ((n : ℂ) • f) τ = n • f τ; simp [zsmul_eq_mul])

instance : Module ℂ (HermitianModularForm I Γ χ L k₁ k₂) :=
  DFunLike.coe_injective.module ℂ
    { toFun := (⇑), map_zero' := coe_zero, map_add' := coe_add } coe_smul

end

/-- Constant Hermitian modular form of weight `(0, 0)` and trivial character. -/
def const (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (Γ : Subgroup (GUPos (Matrix.J I ℂ))) (L : AddSubgroup (Matrix I I ℂ))
    (c : ℂ) : HermitianModularForm I Γ 1 L 0 0 where
  toFun _ := c
  automorphic' := (AutomorphyFactor.mem_classicalAutomorphicSubmodule_iff_smul_eq).mpr fun γ τ ↦ by
    simp only [MonoidHom.one_apply, one_mul, zpow_one, Units.smul_def, smul_eq_mul]
    rw [val_hermitianWeightFactor_apply]; simp
  holomorphic' := IsHermitianHolomorphic.const c
  bounded_strip' := (isBoundedOnHermitianStrip_iff _).mpr fun _ _ ↦ ⟨‖c‖, fun _ _ ↦ le_rfl⟩
  hasFourier' := by
    classical
    refine ⟨fun β ↦ if β = 0 then c else 0, hasHermitianFourierExpansion_const L c, fun _ ↦ ?_⟩
    exact ((hasSum_ite_eq (0 : Matrix I I ℂ) ‖c‖).congr_fun fun β ↦ by
      by_cases h0 : β = 0 <;> simp [h0]).summable

@[simp] theorem const_apply {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (Γ : Subgroup (GUPos (Matrix.J I ℂ))) (L : AddSubgroup (Matrix I I ℂ))
    (c : ℂ) (τ : HermitianUpperHalfSpace I) : const I Γ L c τ = c := by unfold const; rfl

/-- Graded multiplication of Hermitian modular forms, adding weights and multiplying characters. -/
def mul {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {L : AddSubgroup (Matrix I I ℂ)}
    {χ₁ χ₂ : Γ →* ℂˣ} {k₁ k₂ k₁' k₂' : ℤ}
    (f : HermitianModularForm I Γ χ₁ L k₁ k₂)
    (g : HermitianModularForm I Γ χ₂ L k₁' k₂') :
    HermitianModularForm I Γ (χ₁ * χ₂) L (k₁ + k₁') (k₂ + k₂') where
  toFun := f.toFun * g.toFun
  automorphic' := by
    rw [AutomorphyFactor.mem_classicalAutomorphicSubmodule_iff_smul_eq]
    intro γ τ
    have hf :=
      (AutomorphyFactor.mem_classicalAutomorphicSubmodule_iff_smul_eq).mp f.automorphic' γ τ
    have hg :=
      (AutomorphyFactor.mem_classicalAutomorphicSubmodule_iff_smul_eq).mp g.automorphic' γ τ
    have hsim : (γ.1.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ)ᴴ * Matrix.J I ℂ *
        (γ.1.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) = (similitudeReal γ.1 : ℂ) • Matrix.J I ℂ := by
      rw [ofReal_similitudeReal]; exact conjTranspose_mul_J_mul_of_mem_GU γ.1.1
    have hmuU : IsUnit (hermitianMu (γ.1.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) τ.val) :=
      isUnit_hermitianMu_of_pos_similitude (similitudeReal_pos γ.1) hsim τ.isHermitianUpperHalf
    have hlamU : IsUnit (hermitianLambda (γ.1.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) τ.val) :=
      isUnit_hermitianLambda_of_pos_similitude (similitudeReal_pos γ.1) hsim τ.isHermitianUpperHalf
    have hmu0 : (hermitianMu (γ.1.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) τ.val).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hmuU).ne_zero
    have hlam0 : (hermitianLambda (γ.1.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) τ.val).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hlamU).ne_zero
    have hj : (hermitianWeightFactor I (k₁ + k₁') (k₂ + k₂') γ.1 τ : ℂ) =
        (hermitianWeightFactor I k₁ k₂ γ.1 τ : ℂ) *
          (hermitianWeightFactor I k₁' k₂' γ.1 τ : ℂ) := by
      simp only [val_hermitianWeightFactor_apply, zpow_add₀ hmu0, neg_add, zpow_add₀ hlam0]; ring
    simp only [Pi.mul_apply, Units.smul_def, Units.val_mul, MonoidHom.mul_apply, zpow_one,
      smul_eq_mul] at hf hg ⊢
    rw [hf, hg, hj]; ring
  holomorphic' := f.holomorphic'.mul g.holomorphic'
  bounded_strip' := (isBoundedOnHermitianStrip_iff _).mpr fun Y₀ hY₀ ↦ by
    obtain ⟨C₁, hC₁⟩ := (isBoundedOnHermitianStrip_iff _).mp f.bounded_strip' Y₀ hY₀
    obtain ⟨C₂, hC₂⟩ := (isBoundedOnHermitianStrip_iff _).mp g.bounded_strip' Y₀ hY₀
    refine ⟨max C₁ 0 * max C₂ 0, fun τ hτ ↦ ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul ((hC₁ τ hτ).trans (le_max_left _ _)) ((hC₂ τ hτ).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  hasFourier' := by
    obtain ⟨a₁, h₁, hs₁⟩ := f.hasFourier'
    obtain ⟨a₂, h₂, hs₂⟩ := g.hasFourier'
    exact ⟨hermitianFourierConvolution a₁ a₂, hasHermitianFourierExpansion_mul h₁ h₂ hs₁ hs₂⟩

@[simp] theorem mul_apply {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {L : AddSubgroup (Matrix I I ℂ)}
    {χ₁ χ₂ : Γ →* ℂˣ} {k₁ k₂ k₁' k₂' : ℤ}
    (f : HermitianModularForm I Γ χ₁ L k₁ k₂) (g : HermitianModularForm I Γ χ₂ L k₁' k₂')
    (τ : HermitianUpperHalfSpace I) : (mul f g) τ = f τ * g τ := by unfold mul; rfl

end HermitianModularForm

/-- Holomorphic unitary tube modular form of weight `(k₁, k₂)` on `UnitaryTubeSpace γ₀` for
`Γ ≤ GU^+(S_{γ₀})`, character `χ`, and translation lattice `L ≤ Herm_s(ℂ)`. -/
@[ext]
structure UnitaryTubeModularForm (s : Type*) {t : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ)
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (Γ : Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))) (χ : Γ →* ℂˣ)
    (L : AddSubgroup (Matrix s s ℂ)) (k₁ k₂ : ℤ) where
  /-- Underlying function on `UnitaryTubeSpace γ₀`. -/
  toFun : UnitaryTubeSpace (s := s) γ₀ → ℂ
  /-- Weight-`(k₁, k₂)` automorphy with character `χ` under `Γ`. -/
  automorphic' :
    let _ := Fact.mk hγ_pos
    toFun ∈ (tubeWeightFactor hγ_pos k₁ k₂).classicalAutomorphicSubmodule Γ χ 1 ℂ
  /-- `ℂ`-holomorphicity on `UnitaryTubeSpace γ₀`. -/
  holomorphic' : IsTubeHolomorphic γ₀ toFun
  /-- Boundedness on every tube strip `tubeKernel γ₀ Z ≥ K₀ > 0`. -/
  bounded_strip' : IsBoundedOnTubeStrip toFun
  /-- Positive semidefinite Fourier–Jacobi expansion on `L*` with absolute convergence. -/
  hasFJ' : ∃ FJ : Matrix s s ℂ → Matrix t s ℂ → ℂ,
    HasTubeFourierJacobiExpansion L γ₀ toFun FJ ∧
      ∀ Z : UnitaryTubeSpace (s := s) γ₀,
        Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w‖

instance (s : Type*) {t : Type*} [Fintype s] [DecidableEq s] [Nonempty s] [Fintype t]
    [DecidableEq t] (γ₀ : GL t ℂ) (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (Γ : Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))) (χ : Γ →* ℂˣ)
    (L : AddSubgroup (Matrix s s ℂ)) (k₁ k₂ : ℤ) :
    FunLike (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂)
      (UnitaryTubeSpace (s := s) γ₀) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace UnitaryTubeModularForm

variable {s t : Type*} [Fintype s] [DecidableEq s] [Nonempty s] [Fintype t] [DecidableEq t]
  {γ₀ : GL t ℂ} {hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef}
  {Γ : Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))} {χ : Γ →* ℂˣ}
  {L : AddSubgroup (Matrix s s ℂ)} {k₁ k₂ : ℤ}

@[simp] theorem toFun_eq_coe (f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
    f.toFun = (f : UnitaryTubeSpace (s := s) γ₀ → ℂ) := rfl

instance : Zero (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) where
  zero :=
    { toFun := 0
      automorphic' := let _ := Fact.mk hγ_pos
        ((tubeWeightFactor hγ_pos k₁ k₂).classicalAutomorphicSubmodule Γ χ 1 ℂ).zero_mem
      holomorphic' := isTubeHolomorphic_const γ₀ 0
      bounded_strip' := (isBoundedOnTubeStrip_iff _).mpr fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩
      hasFJ' := ⟨0, (hasTubeFourierJacobiExpansion_iff _ _ _ _).mpr
        ⟨fun _ h ↦ (h rfl).elim, fun _ ↦ by simp⟩, fun _ ↦ by simp [summable_zero]⟩ }

@[simp] theorem coe_zero :
    ((0 : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
      UnitaryTubeSpace (s := s) γ₀ → ℂ) = 0 := rfl

instance : Add (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) where
  add f g :=
    { toFun := f.toFun + g.toFun
      automorphic' := let _ := Fact.mk hγ_pos
        ((tubeWeightFactor hγ_pos k₁ k₂).classicalAutomorphicSubmodule Γ χ 1 ℂ).add_mem
          f.automorphic' g.automorphic'
      holomorphic' := f.holomorphic'.add g.holomorphic'
      bounded_strip' := (isBoundedOnTubeStrip_iff _).mpr fun K₀ hK₀ ↦ by
        obtain ⟨C₁, hC₁⟩ := (isBoundedOnTubeStrip_iff _).mp f.bounded_strip' K₀ hK₀
        obtain ⟨C₂, hC₂⟩ := (isBoundedOnTubeStrip_iff _).mp g.bounded_strip' K₀ hK₀
        exact ⟨C₁ + C₂, fun Z hZ ↦
          (norm_add_le (f.toFun Z) (g.toFun Z)).trans (add_le_add (hC₁ Z hZ) (hC₂ Z hZ))⟩
      hasFJ' := by
        obtain ⟨FJ₁, h₁, hs₁⟩ := f.hasFJ'
        obtain ⟨FJ₂, h₂, hs₂⟩ := g.hasFJ'
        refine ⟨FJ₁ + FJ₂, hasTubeFourierJacobiExpansion_add h₁ h₂, fun Z ↦ ?_⟩
        exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun β ↦ by rw [Pi.add_apply, Pi.add_apply, smul_add]; exact norm_add_le _ _)
          ((hs₁ Z).add (hs₂ Z)) }

@[simp] theorem coe_add (f g : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
    ((f + g : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
      UnitaryTubeSpace (s := s) γ₀ → ℂ) = f + g := rfl

instance : Neg (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) where
  neg f :=
    { toFun := -f.toFun
      automorphic' := let _ := Fact.mk hγ_pos
        ((tubeWeightFactor hγ_pos k₁ k₂).classicalAutomorphicSubmodule Γ χ 1 ℂ).neg_mem
          f.automorphic'
      holomorphic' := f.holomorphic'.neg
      bounded_strip' := (isBoundedOnTubeStrip_iff _).mpr fun K₀ hK₀ ↦ by
        obtain ⟨C, hC⟩ := (isBoundedOnTubeStrip_iff _).mp f.bounded_strip' K₀ hK₀
        exact ⟨C, fun Z hZ ↦ by simpa using hC Z hZ⟩
      hasFJ' := by
        obtain ⟨FJ, h, hs⟩ := f.hasFJ'
        exact ⟨-FJ, hasTubeFourierJacobiExpansion_neg h,
          fun Z ↦ (hs Z).congr fun β ↦ by simp [norm_neg]⟩ }

@[simp] theorem coe_neg (f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
    ((-f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
      UnitaryTubeSpace (s := s) γ₀ → ℂ) = -f := rfl

instance : Sub (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) where
  sub f g := f + -g

@[simp] theorem coe_sub (f g : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
    ((f - g : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
      UnitaryTubeSpace (s := s) γ₀ → ℂ) = f - g := by
  ext Z; change (f + -g) Z = f Z - g Z; simp [sub_eq_add_neg]

instance : SMul ℂ (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) where
  smul c f :=
    { toFun := c • f.toFun
      automorphic' := let _ := Fact.mk hγ_pos
        ((tubeWeightFactor hγ_pos k₁ k₂).classicalAutomorphicSubmodule Γ χ 1 ℂ).smul_mem
          c f.automorphic'
      holomorphic' := f.holomorphic'.smul c
      bounded_strip' := (isBoundedOnTubeStrip_iff _).mpr fun K₀ hK₀ ↦ by
        obtain ⟨C, hC⟩ := (isBoundedOnTubeStrip_iff _).mp f.bounded_strip' K₀ hK₀
        exact ⟨‖c‖ * C, fun Z hZ ↦ by
          simpa [norm_smul] using mul_le_mul_of_nonneg_left (hC Z hZ) (norm_nonneg c)⟩
      hasFJ' := by
        obtain ⟨FJ, h, hs⟩ := f.hasFJ'
        exact ⟨c • FJ, hasTubeFourierJacobiExpansion_smul c h, fun Z ↦
          ((hs Z).mul_left ‖c‖).congr fun β ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring⟩ }

@[simp] theorem coe_smul (c : ℂ) (f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
    ((c • f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
      UnitaryTubeSpace (s := s) γ₀ → ℂ) = c • f := rfl

instance : AddCommGroup (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :=
  let : SMul ℕ (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) := ⟨fun n f ↦ (n : ℂ) • f⟩
  let : SMul ℤ (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) := ⟨fun n f ↦ (n : ℂ) • f⟩
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ by ext Z; change ((n : ℂ) • f) Z = n • f Z; simp [nsmul_eq_mul])
    (fun f n ↦ by ext Z; change ((n : ℂ) • f) Z = n • f Z; simp [zsmul_eq_mul])

instance : Module ℂ (UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :=
  DFunLike.coe_injective.module ℂ
    { toFun := (⇑), map_zero' := coe_zero, map_add' := coe_add } coe_smul

end UnitaryTubeModularForm

end HolomorphicityAndForms

/-! ### 2. `q`-Expansion Principle and Algebraic `R`-Subalgebras -/

section QExpansionAndAlgebraicity

/-- `q`-expansion principle on `HermitianUpperHalfSpace I`: a Hermitian modular form vanishes
identically if and only if all its Fourier coefficients vanish. -/
theorem hermitianModularForm_qExpansion_principle {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {d : ℕ} {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix I I ℂ)} {k₁ k₂ : ℤ}
    (b bDual : Fin d → Matrix I I ℂ) (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    (f : HermitianModularForm I Γ χ L k₁ k₂) {a : Matrix I I ℂ → ℂ}
    (ha : HasHermitianFourierExpansion L f a)
    (hs : ∀ τ : HermitianUpperHalfSpace I,
      Summable fun β : Matrix I I ℂ ↦ ‖Complex.expTwoPiI ((β * τ.val).trace) • a β‖) :
    f = 0 ↔ ∀ β : Matrix I I ℂ, a β = 0 := by
  constructor
  · intro hf β
    have h0 : HasHermitianUnboundedFourierExpansion L (f : HermitianUpperHalfSpace I → ℂ)
        (0 : Matrix I I ℂ → ℂ) := (hasHermitianUnboundedFourierExpansion_iff _ _ _).mpr
      ⟨fun _ h ↦ (h rfl).elim, fun τ ↦ by simp [hf]⟩
    exact congrFun (hermitianFourierCoeff_unique b bDual hb_herm hpair hLdual
      ha.hasHermitianUnboundedFourierExpansion h0
      HermitianUpperHalfSpace.imagOne (hs _) (by simp [summable_zero]) rfl) β
  · intro ha0
    ext1; ext τ
    have hsum := ((hasHermitianFourierExpansion_iff L f a).mp ha).2 τ
    simp only [ha0, smul_zero] at hsum
    change f τ = (0 : HermitianModularForm I Γ χ L k₁ k₂) τ
    rw [HermitianModularForm.coe_zero, Pi.zero_apply]
    exact hsum.unique hasSum_zero

/-- Fourier–Jacobi `q`-expansion principle on `UnitaryTubeSpace γ₀`: a unitary tube modular form
vanishes identically if and only if all its Fourier–Jacobi coefficients vanish identically. -/
theorem unitaryTubeModularForm_fjExpansion_principle {s t : Type*} [Fintype s] [DecidableEq s]
    [Nonempty s] [Fintype t] [DecidableEq t] {d : ℕ} {γ₀ : GL t ℂ}
    {hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef}
    {Γ : Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix s s ℂ)} {k₁ k₂ : ℤ}
    (b bDual : Fin d → Matrix s s ℂ) (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    (f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂)
    {FJ : Matrix s s ℂ → Matrix t s ℂ → ℂ}
    (hFJ : HasTubeFourierJacobiExpansion L γ₀ f FJ)
    (hs : ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w‖) :
    f = 0 ↔ ∀ (β : Matrix s s ℂ) (w : Matrix t s ℂ), FJ β w = 0 := by
  constructor
  · intro hf β w
    let τ : Matrix s s ℂ :=
      Complex.I • (1 : Matrix s s ℂ) - (2⁻¹ : ℂ) • (wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w)
    have hZ_dom : IsInUnitaryTubeDomain γ₀ (tubePoint τ w) := by
      rw [isHermitianUpperHalf_shiftedHermitianTau_iff hγ_pos, shiftedHermitianTau_tubePoint]
      have hsub : τ + (2⁻¹ : ℂ) • (wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w) =
          Complex.I • (1 : Matrix s s ℂ) := by dsimp only [τ]; abel
      rw [hsub, isHermitianUpperHalf_iff, hermitianIm_I_smul,
        Matrix.isHermitian_one.hermitianRe]
      exact Matrix.PosDef.one
    let Z₀ : UnitaryTubeSpace (s := s) γ₀ := UnitaryTubeSpace.ofIsInUnitaryTubeDomain hZ_dom
    have hZ₀w : Z₀.w = w := by
      rw [← tubeW_tubePoint Z₀.tau Z₀.w, Z₀.tubePoint_tau_w,
        UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain, tubeW_tubePoint]
    have h0 : HasTubeUnboundedFourierJacobiExpansion L γ₀ (f : UnitaryTubeSpace (s := s) γ₀ → ℂ)
        0 := (hasTubeUnboundedFourierJacobiExpansion_iff L γ₀ f 0).mpr
      ⟨fun _ h ↦ (h rfl).elim, fun Z ↦ by simp [hf]⟩
    have huniq := tubeFourierJacobiCoeff_unique b bDual hb_herm hpair hLdual
      hFJ.hasTubeUnboundedFourierJacobiExpansion h0 Z₀ (hs Z₀) (by simp [summable_zero]) β
    simpa [hZ₀w] using huniq
  · intro hFJ0
    ext1; ext Z
    have hsum := ((hasTubeFourierJacobiExpansion_iff L γ₀ f FJ).mp hFJ).2 Z
    simp only [hFJ0, smul_zero] at hsum
    change f Z = (0 : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) Z
    rw [UnitaryTubeModularForm.coe_zero, Pi.zero_apply]
    exact hsum.unique hasSum_zero

/-- Predicate asserting that a Hermitian modular form has Fourier coefficients in `R ⊆ ℂ`. -/
def IsArithmeticHermitianModularForm {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix I I ℂ)} {k₁ k₂ : ℤ}
    (R : Subring ℂ) (f : HermitianModularForm I Γ χ L k₁ k₂) : Prop :=
  HasHermitianSubringFourierExpansion L R f

theorem isArithmeticHermitianModularForm_iff {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix I I ℂ)} {k₁ k₂ : ℤ}
    (R : Subring ℂ) (f : HermitianModularForm I Γ χ L k₁ k₂) :
    IsArithmeticHermitianModularForm R f ↔ HasHermitianSubringFourierExpansion L R f := Iff.rfl

/-- Predicate asserting that a unitary tube modular form has Fourier–Jacobi coefficients in
`R ⊆ ℂ` on a subset `W₀ ⊆ M_{t,s}(ℂ)` (e.g. `W₀ = {0}` or `W₀ = Set.univ`). -/
def IsArithmeticTubeModularForm {s t : Type*} [Fintype s] [DecidableEq s] [Nonempty s] [Fintype t]
    [DecidableEq t] {γ₀ : GL t ℂ} {hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef}
    {Γ : Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix s s ℂ)} {k₁ k₂ : ℤ}
    (W₀ : Set (Matrix t s ℂ)) (R : Subring ℂ)
    (f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) : Prop :=
  HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R f

theorem isArithmeticTubeModularForm_iff {s t : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ} {hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef}
    {Γ : Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix s s ℂ)} {k₁ k₂ : ℤ}
    (W₀ : Set (Matrix t s ℂ)) (R : Subring ℂ)
    (f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂) :
    IsArithmeticTubeModularForm W₀ R f ↔ HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R f :=
  Iff.rfl

theorem isArithmeticHermitianModularForm_const {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {d : ℕ} (Γ : Subgroup (GUPos (Matrix.J I ℂ)))
    (L : AddSubgroup (Matrix I I ℂ)) (bDual : Fin d → Matrix I I ℂ)
    (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual))
    (R : Subring ℂ) {c : ℂ} (hc : c ∈ R) :
    IsArithmeticHermitianModularForm R (HermitianModularForm.const I Γ L c) :=
  (hermitianFourier_subring_closed bDual hb_ind hsub R).1 c hc

theorem IsArithmeticHermitianModularForm.add {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {d : ℕ} {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix I I ℂ)} {k₁ k₂ : ℤ} (bDual : Fin d → Matrix I I ℂ)
    (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual))
    {R : Subring ℂ} {f₁ f₂ : HermitianModularForm I Γ χ L k₁ k₂}
    (h₁ : IsArithmeticHermitianModularForm R f₁)
    (h₂ : IsArithmeticHermitianModularForm R f₂) :
    IsArithmeticHermitianModularForm R (f₁ + f₂) := by
  rw [IsArithmeticHermitianModularForm, HermitianModularForm.coe_add]
  exact (hermitianFourier_subring_closed bDual hb_ind hsub R).2.1 h₁ h₂

theorem IsArithmeticHermitianModularForm.neg {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {d : ℕ} {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix I I ℂ)} {k₁ k₂ : ℤ} (bDual : Fin d → Matrix I I ℂ)
    (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual))
    {R : Subring ℂ} {f : HermitianModularForm I Γ χ L k₁ k₂}
    (h : IsArithmeticHermitianModularForm R f) :
    IsArithmeticHermitianModularForm R (-f) := by
  rw [IsArithmeticHermitianModularForm, HermitianModularForm.coe_neg]
  exact (hermitianFourier_subring_closed bDual hb_ind hsub R).2.2.1 h

theorem IsArithmeticHermitianModularForm.smul {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {d : ℕ} {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix I I ℂ)} {k₁ k₂ : ℤ} (bDual : Fin d → Matrix I I ℂ)
    (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual))
    {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) {f : HermitianModularForm I Γ χ L k₁ k₂}
    (h : IsArithmeticHermitianModularForm R f) :
    IsArithmeticHermitianModularForm R (c • f) := by
  rw [IsArithmeticHermitianModularForm, HermitianModularForm.coe_smul]
  exact (hermitianFourier_subring_closed bDual hb_ind hsub R).2.2.2.1 hc h

theorem IsArithmeticHermitianModularForm.mul {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {d : ℕ} {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {χ₁ χ₂ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix I I ℂ)} {k₁ k₂ k₁' k₂' : ℤ} (bDual : Fin d → Matrix I I ℂ)
    (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual))
    {R : Subring ℂ} {f₁ : HermitianModularForm I Γ χ₁ L k₁ k₂}
    {f₂ : HermitianModularForm I Γ χ₂ L k₁' k₂'}
    (h₁ : IsArithmeticHermitianModularForm R f₁)
    (h₂ : IsArithmeticHermitianModularForm R f₂) :
    IsArithmeticHermitianModularForm R (HermitianModularForm.mul f₁ f₂) :=
  (hermitianFourier_subring_closed bDual hb_ind hsub R).2.2.2.2 h₁ h₂

/-- Localization subring `O_{K,(p)}`-integrality closure for Hermitian modular forms via
`fractionRingLocalizedToComplex`. -/
theorem hermitianModularForm_localizedSubring_closed {I A K : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (φ : K →+* ℂ) (p : Ideal A) [p.IsPrime] {d : ℕ}
    {Γ : Subgroup (GUPos (Matrix.J I ℂ))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix I I ℂ)} {k₁ k₂ : ℤ}
    (bDual : Fin d → Matrix I I ℂ) (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual))
    {f₁ f₂ : HermitianModularForm I Γ χ L k₁ k₂}
    (h₁ : IsArithmeticHermitianModularForm
      (ringHomImageSubring (fractionRingLocalizedToComplex φ p)) f₁)
    (h₂ : IsArithmeticHermitianModularForm
      (ringHomImageSubring (fractionRingLocalizedToComplex φ p)) f₂)
    (r : Localization.AtPrime p) :
    IsArithmeticHermitianModularForm (ringHomImageSubring (fractionRingLocalizedToComplex φ p))
      (fractionRingLocalizedToComplex φ p r • f₁ + f₂) :=
  (h₁.smul bDual hb_ind hsub (ringHom_mem_ringHomImageSubring _ r)).add bDual hb_ind hsub h₂

end QExpansionAndAlgebraicity

/-! ### 3. Siegel Levi and Upper-Triangular Parabolic Hecke Substitutions -/

section SiegelLeviAndParabolic

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Upper-triangular Siegel parabolic matrix `[[A, ν H (A⁻¹)ᴴ], [0, ν (A⁻¹)ᴴ]]` in `GL (I ⊕ I) ℂ`
for `A ∈ GL_I(ℂ)`, `ν > 0`, and `H ∈ M_I(ℂ)`. -/
def hermitianUpperParabolicGL (A : GL I ℂ) (ν : ℝ) (hν : 0 < ν) (H : Matrix I I ℂ) :
    GL (I ⊕ I) ℂ where
  val := fromBlocks A.val ((ν : ℂ) • (H * (A⁻¹.val)ᴴ)) 0 ((ν : ℂ) • (A⁻¹.val)ᴴ)
  inv := fromBlocks A⁻¹.val (-(A⁻¹.val * H)) 0 ((ν⁻¹ : ℂ) • A.valᴴ)
  val_inv := by
    have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · simp
    · simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.mul_assoc A.val A⁻¹.val H, Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc H,
        ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hνc, one_smul, neg_add_cancel]
    · simp
    · simp only [Matrix.zero_mul, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hνc, one_smul, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  inv_val := by
    have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · simp
    · simp only [Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_assoc, smul_neg, add_neg_cancel]
    · simp
    · simp only [Matrix.zero_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hνc, one_smul, ← conjTranspose_mul, Units.inv_mul, conjTranspose_one,
        smul_zero, zero_add]

@[simp] theorem coe_hermitianUpperParabolicGL (A : GL I ℂ) (ν : ℝ) (hν : 0 < ν)
    (H : Matrix I I ℂ) :
    (hermitianUpperParabolicGL A ν hν H : Matrix (I ⊕ I) (I ⊕ I) ℂ) =
      fromBlocks A.val ((ν : ℂ) • (H * (A⁻¹.val)ᴴ)) 0 ((ν : ℂ) • (A⁻¹.val)ᴴ) := by
  unfold hermitianUpperParabolicGL; rfl

private lemma hermitianUpperParabolic_mul_J_mul_conjTranspose (A : GL I ℂ) (ν : ℝ) (hν : 0 < ν)
    {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    (hermitianUpperParabolicGL A ν hν H : Matrix (I ⊕ I) (I ⊕ I) ℂ) * Matrix.J I ℂ *
      (hermitianUpperParabolicGL A ν hν H : Matrix (I ⊕ I) (I ⊕ I) ℂ)ᴴ =
      (ν : ℂ) • Matrix.J I ℂ := by
  rw [coe_hermitianUpperParabolicGL, Matrix.J, fromBlocks_conjTranspose, conjTranspose_zero,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
  have hAA : (A⁻¹.val)ᴴ * A.valᴴ = 1 := by
    rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  have hAA' : A.val * A⁻¹.val = 1 := Units.mul_inv A
  have hstarν : star (ν : ℂ) = (ν : ℂ) := Complex.conj_ofReal ν
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    conjTranspose_smul, hstarν, smul_zero, smul_neg, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, by simp⟩
  · rw [Matrix.mul_assoc H, hAA, Matrix.mul_one, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc A.val, hAA', Matrix.one_mul, hH.eq, add_neg_cancel]
  · rw [conjTranspose_conjTranspose, hAA']
  · rw [hAA]; simp

/-- Upper-triangular Siegel parabolic element in `GU^+(J_I)` with similitude `ν > 0` when
`H.IsHermitian`. -/
def hermitianUpperParabolicGUPos [Nonempty I] (A : GL I ℂ) (ν : ℝ) (hν : 0 < ν)
    {H : Matrix I I ℂ} (hH : H.IsHermitian) : GUPos (Matrix.J I ℂ) :=
  let g := hermitianUpperParabolicGL A ν hν H
  let νu : ℂˣ := Units.mk0 (ν : ℂ) (Complex.ofReal_ne_zero.mpr hν.ne')
  have hsim := hermitianUpperParabolic_mul_J_mul_conjTranspose A ν hν hH
  let gGU : GU (Matrix.J I ℂ) := ⟨g, mem_GU_iff.mpr ⟨νu, by simp [νu, Complex.conj_ofReal], hsim⟩⟩
  ⟨gGU, by rw [mem_GUPos_iff, (similitude_eq_iff gGU νu).mpr hsim]; simpa [νu] using hν⟩

@[simp] theorem coe_hermitianUpperParabolicGUPos [Nonempty I] (A : GL I ℂ) (ν : ℝ) (hν : 0 < ν)
    {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    ((hermitianUpperParabolicGUPos A ν hν hH).1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) =
      fromBlocks A.val ((ν : ℂ) • (H * (A⁻¹.val)ᴴ)) 0 ((ν : ℂ) • (A⁻¹.val)ᴴ) := by
  unfold hermitianUpperParabolicGUPos; rw [coe_hermitianUpperParabolicGL]

@[simp] theorem similitudeReal_hermitianUpperParabolicGUPos [Nonempty I] (A : GL I ℂ) (ν : ℝ)
    (hν : 0 < ν) {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    similitudeReal (hermitianUpperParabolicGUPos A ν hν hH) = ν := by
  let νu : ℂˣ := Units.mk0 (ν : ℂ) (Complex.ofReal_ne_zero.mpr hν.ne')
  have hsim := hermitianUpperParabolic_mul_J_mul_conjTranspose A ν hν hH
  have hνeq := (similitude_eq_iff (hermitianUpperParabolicGUPos A ν hν hH).1 νu).mpr hsim
  rw [similitudeReal_def, hνeq]; rfl

/-- Siegel Levi element `diag(A, (A⁻¹)ᴴ)` in `GU^+(J_I)`. -/
def hermitianLeviGUPos [Nonempty I] (A : GL I ℂ) : GUPos (Matrix.J I ℂ) :=
  hermitianUpperParabolicGUPos A 1 one_pos Matrix.isHermitian_zero

/-- Upper-triangular Siegel unipotent element `[[1, H], [0, 1]]` in `GU^+(J_I)`. -/
def hermitianUpperUnipotentGUPos [Nonempty I] {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    GUPos (Matrix.J I ℂ) :=
  hermitianUpperParabolicGUPos 1 1 one_pos hH

theorem val_smul_hermitianUpperParabolicGUPos [Nonempty I] (A : GL I ℂ) (ν : ℝ)
    (hν : 0 < ν) {H : Matrix I I ℂ} (hH : H.IsHermitian) (Z : HermitianUpperHalfSpace I) :
    (hermitianUpperParabolicGUPos A ν hν hH • Z).val =
      (ν⁻¹ : ℂ) • (A.val * Z.val * A.valᴴ) + H := by
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hinv : ((ν : ℂ) • (A⁻¹.val)ᴴ)⁻¹ = (ν⁻¹ : ℂ) • A.valᴴ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hνc, one_smul,
      ← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  rw [val_smul_GUPos, splitUnitaryAct_def, coe_hermitianUpperParabolicGUPos]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add, hinv, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]
  rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one, Matrix.mul_one,
    smul_add, smul_smul, inv_mul_cancel₀ hνc, one_smul]

theorem smul_hermitianLeviGUPos [Nonempty I] (A : GL I ℂ) (Z : HermitianUpperHalfSpace I) :
    hermitianLeviGUPos A • Z = hermitianLeviAct A Z := by
  ext1; rw [hermitianLeviGUPos, val_smul_hermitianUpperParabolicGUPos, val_hermitianLeviAct]; simp

theorem smul_hermitianUpperUnipotentGUPos [Nonempty I] {H : Matrix I I ℂ} (hH : H.IsHermitian)
    (Z : HermitianUpperHalfSpace I) :
    hermitianUpperUnipotentGUPos hH • Z = HermitianUpperHalfSpace.vaddHermitian Z H hH := by
  ext1; rw [hermitianUpperUnipotentGUPos, val_smul_hermitianUpperParabolicGUPos,
    HermitianUpperHalfSpace.val_vaddHermitian]; simp

theorem hermitianMu_hermitianUpperParabolicGUPos [Nonempty I] (A : GL I ℂ) (ν : ℝ)
    (hν : 0 < ν) {H : Matrix I I ℂ} (hH : H.IsHermitian) (Z : HermitianUpperHalfSpace I) :
    hermitianMu ((hermitianUpperParabolicGUPos A ν hν hH).1.1 : Matrix _ _ ℂ) Z.val =
      (ν : ℂ) • (A⁻¹.val)ᴴ := by
  rw [hermitianMu_def, coe_hermitianUpperParabolicGUPos]; simp

theorem hermitianLambda_hermitianUpperParabolicGUPos [Nonempty I] (A : GL I ℂ) (ν : ℝ)
    (hν : 0 < ν) {H : Matrix I I ℂ} (hH : H.IsHermitian) (Z : HermitianUpperHalfSpace I) :
    hermitianLambda ((hermitianUpperParabolicGUPos A ν hν hH).1.1 : Matrix _ _ ℂ) Z.val =
      (ν : ℂ) • (A⁻¹.val)ᵀ := by
  rw [hermitianLambda_def, coe_hermitianUpperParabolicGUPos]
  simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add]
  ext i j; simp [Matrix.transpose_apply]

private lemma det_inv_GL_eq (A : GL I ℂ) :
    ((A⁻¹ : GL I ℂ) : Matrix I I ℂ).det = (A.val.det)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one])

theorem val_hermitianWeightFactor_hermitianUpperParabolicGUPos [Nonempty I] (k₁ k₂ : ℤ)
    (A : GL I ℂ) (ν : ℝ) (hν : 0 < ν) {H : Matrix I I ℂ} (hH : H.IsHermitian)
    (Z : HermitianUpperHalfSpace I) :
    (hermitianWeightFactor I k₁ k₂ (hermitianUpperParabolicGUPos A ν hν hH) Z : ℂ) =
      ((ν : ℂ) ^ Fintype.card I * (star A.val.det)⁻¹) ^ k₁ *
        ((ν : ℂ) ^ Fintype.card I * (A.val.det)⁻¹) ^ (-k₂) := by
  rw [val_hermitianWeightFactor_apply, hermitianMu_hermitianUpperParabolicGUPos,
    hermitianLambda_hermitianUpperParabolicGUPos, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_conjTranspose, Matrix.det_transpose, det_inv_GL_eq, star_inv₀]

/-- Explicit Hecke slash formula under `hermitianLeviGUPos A`. -/
theorem hermitianWeightSlash_hermitianLeviGUPos_apply [Nonempty I] (k₁ k₂ : ℤ) (A : GL I ℂ)
    (F : HermitianUpperHalfSpace I → ℂ) (Z : HermitianUpperHalfSpace I) :
    hermitianWeightSlash I k₁ k₂ (hermitianLeviGUPos A) F Z =
      ((star A.val.det) ^ k₁ * A.val.det ^ (-k₂)) * F (hermitianLeviAct A Z) := by
  rw [hermitianWeightSlash_apply, smul_eq_mul]
  have hmu : (hermitianMu ((hermitianLeviGUPos A).1.1 : Matrix _ _ ℂ) Z.val).det =
      (star A.val.det)⁻¹ := by
    rw [hermitianLeviGUPos, hermitianMu_hermitianUpperParabolicGUPos, Complex.ofReal_one, one_smul,
      Matrix.det_conjTranspose, det_inv_GL_eq, star_inv₀]
  have hlam : (hermitianLambda ((hermitianLeviGUPos A).1.1 : Matrix _ _ ℂ) Z.val).det =
      (A.val.det)⁻¹ := by
    rw [hermitianLeviGUPos, hermitianLambda_hermitianUpperParabolicGUPos, Complex.ofReal_one,
      one_smul, Matrix.det_transpose, det_inv_GL_eq]
  rw [hmu, hlam, ← smul_hermitianLeviGUPos A Z, _root_.inv_zpow, _root_.inv_zpow, _root_.zpow_neg,
    inv_inv, _root_.zpow_neg]

/-- Explicit Hecke slash formula under upper-triangular unipotent translation `[[1, H], [0, 1]]`. -/
theorem hermitianWeightSlash_hermitianUpperUnipotentGUPos_apply [Nonempty I] (k₁ k₂ : ℤ)
    {H : Matrix I I ℂ} (hH : H.IsHermitian) (F : HermitianUpperHalfSpace I → ℂ)
    (Z : HermitianUpperHalfSpace I) :
    hermitianWeightSlash I k₁ k₂ (hermitianUpperUnipotentGUPos hH) F Z =
      F (HermitianUpperHalfSpace.vaddHermitian Z H hH) := by
  rw [hermitianWeightSlash_apply, smul_hermitianUpperUnipotentGUPos, hermitianUpperUnipotentGUPos,
    hermitianMu_hermitianUpperParabolicGUPos, hermitianLambda_hermitianUpperParabolicGUPos]
  simp

/-- Fourier expansion transformation under Siegel Levi slash `F ∣_{k₁, k₂} diag(A, (A⁻¹)ᴴ)`. -/
theorem hermitianFourierExpansion_weightSlash_hermitianLeviGUPos [Nonempty I] (k₁ k₂ : ℤ)
    {L L' : AddSubgroup (Matrix I I ℂ)} (A : GL I ℂ)
    (hL : ∀ X ∈ L', A.val * X * A.valᴴ ∈ L)
    {F : HermitianUpperHalfSpace I → ℂ} {a : Matrix I I ℂ → ℂ}
    (hF : HasHermitianFourierExpansion L F a) :
    HasHermitianFourierExpansion L' (hermitianWeightSlash I k₁ k₂ (hermitianLeviGUPos A) F)
      (fun β ↦ ((star A.val.det) ^ k₁ * A.val.det ^ (-k₂)) * a ((A⁻¹.val)ᴴ * β * A⁻¹.val)) := by
  have heq : hermitianWeightSlash I k₁ k₂ (hermitianLeviGUPos A) F =
      ((star A.val.det) ^ k₁ * A.val.det ^ (-k₂)) • fun Z ↦ F (hermitianLeviAct A Z) := by
    ext Z; exact hermitianWeightSlash_hermitianLeviGUPos_apply k₁ k₂ A F Z
  rw [heq]
  exact hasHermitianFourierExpansion_smul _ (hasHermitianFourierExpansion_leviAct A hL hF)

/-- Fourier expansion transformation under upper-triangular unipotent translation
`[[1, H], [0, 1]]`. -/
theorem hermitianFourierExpansion_weightSlash_hermitianUpperUnipotentGUPos [Nonempty I]
    (k₁ k₂ : ℤ) {L : AddSubgroup (Matrix I I ℂ)} {H : Matrix I I ℂ} (hH : H.IsHermitian)
    {F : HermitianUpperHalfSpace I → ℂ} {a : Matrix I I ℂ → ℂ}
    (hF : HasHermitianFourierExpansion L F a) :
    HasHermitianFourierExpansion L
      (hermitianWeightSlash I k₁ k₂ (hermitianUpperUnipotentGUPos hH) F)
      (fun β ↦ Complex.expTwoPiI ((β * H).trace) * a β) := by
  rw [hasHermitianFourierExpansion_iff] at hF ⊢
  refine ⟨fun β hβ ↦ hF.1 β (fun h0 ↦ hβ (by simp [h0])), fun Z ↦ ?_⟩
  rw [hermitianWeightSlash_hermitianUpperUnipotentGUPos_apply]
  refine (hF.2 (HermitianUpperHalfSpace.vaddHermitian Z H hH)).congr_fun fun β ↦ ?_
  rw [HermitianUpperHalfSpace.val_vaddHermitian, Matrix.mul_add, Matrix.trace_add,
    Complex.expTwoPiI_add, smul_eq_mul, smul_eq_mul]
  ring

theorem hermitianWeightSlash_hermitianUpperUnipotentGUPos_eq_self [Nonempty I] (k₁ k₂ : ℤ)
    {L : AddSubgroup (Matrix I I ℂ)} {H : Matrix I I ℂ} (hH : H.IsHermitian) (hHL : H ∈ L)
    {F : HermitianUpperHalfSpace I → ℂ} {a : Matrix I I ℂ → ℂ}
    (hF : HasHermitianFourierExpansion L F a) :
    hermitianWeightSlash I k₁ k₂ (hermitianUpperUnipotentGUPos hH) F = F := by
  ext Z
  have h1 := ((hasHermitianFourierExpansion_iff _ _ _).mp
    (hermitianFourierExpansion_weightSlash_hermitianUpperUnipotentGUPos k₁ k₂ hH hF)).2 Z
  have h2 := ((hasHermitianFourierExpansion_iff _ _ _).mp hF).2 Z
  have hsupp := ((hasHermitianFourierExpansion_iff _ _ _).mp hF).1
  have hterm : (fun β : Matrix I I ℂ ↦
      Complex.expTwoPiI ((β * Z.val).trace) • (Complex.expTwoPiI ((β * H).trace) * a β)) =
      fun β : Matrix I I ℂ ↦ Complex.expTwoPiI ((β * Z.val).trace) • a β := by
    ext β
    by_cases hβ0 : a β = 0
    · simp [hβ0]
    · obtain ⟨k, hk⟩ := (mem_hermitianDualLattice_iff.mp (hsupp β hβ0).1).2 H hHL
      rw [hk, Complex.expTwoPiI_intCast, one_mul]
  rw [hterm] at h1
  exact h1.unique h2

/-- Holomorphicity is preserved under upper-triangular parabolic Hecke slash actions. -/
theorem IsHermitianHolomorphic.comp_hermitianUpperParabolicGUPos [Nonempty I] (k₁ k₂ : ℤ)
    (A : GL I ℂ) (ν : ℝ) (hν : 0 < ν) {H : Matrix I I ℂ} (hH : H.IsHermitian)
    {F : HermitianUpperHalfSpace I → ℂ} (hF : IsHermitianHolomorphic F) :
    IsHermitianHolomorphic
      (hermitianWeightSlash I k₁ k₂ (hermitianUpperParabolicGUPos A ν hν hH) F) := by
  rw [isHermitianHolomorphic_iff] at hF ⊢
  let L : (I → I → ℂ) →L[ℂ] (I → I → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.of.symm ((ν⁻¹ : ℂ) • (A.val * Matrix.of M * A.valᴴ))
        map_add' := fun X Y ↦ by
          ext i j
          change ((ν⁻¹ : ℂ) • (A.val * (Matrix.of X + Matrix.of Y) * A.valᴴ)) i j =
            ((ν⁻¹ : ℂ) • (A.val * Matrix.of X * A.valᴴ)) i j +
            ((ν⁻¹ : ℂ) • (A.val * Matrix.of Y * A.valᴴ)) i j
          rw [Matrix.mul_add, Matrix.add_mul, smul_add]; rfl
        map_smul' := fun c X ↦ by
          ext i j
          change ((ν⁻¹ : ℂ) • (A.val * (c • Matrix.of X) * A.valᴴ)) i j =
            c * ((ν⁻¹ : ℂ) • (A.val * Matrix.of X * A.valᴴ)) i j
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl }
  let φ : (I → I → ℂ) → (I → I → ℂ) := fun M ↦ L M + Matrix.of.symm H
  have hmaps : Set.MapsTo φ (hermitianOpenDomain I) (hermitianOpenDomain I) := by
    intro M hM
    rw [mem_hermitianOpenDomain_iff] at hM ⊢
    let W := hermitianUpperParabolicGUPos A ν hν hH •
      HermitianUpperHalfSpace.ofIsHermitianUpperHalf hM
    have hW : Matrix.of (φ M) = W.val := by
      rw [val_smul_hermitianUpperParabolicGUPos, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
      ext i j; simp [φ, L]
    rw [hW]; exact W.isHermitianUpperHalf
  let c : ℂ := ((ν : ℂ) ^ Fintype.card I * (star A.val.det)⁻¹) ^ (-k₁) *
    ((ν : ℂ) ^ Fintype.card I * (A.val.det)⁻¹) ^ k₂
  have hc_eq : ∀ Z : HermitianUpperHalfSpace I,
      hermitianWeightSlash I k₁ k₂ (hermitianUpperParabolicGUPos A ν hν hH) F Z =
        c * F (hermitianUpperParabolicGUPos A ν hν hH • Z) := fun Z ↦ by
    rw [hermitianWeightSlash_apply, hermitianMu_hermitianUpperParabolicGUPos,
      hermitianLambda_hermitianUpperParabolicGUPos, Matrix.det_smul, Matrix.det_smul,
      Matrix.det_conjTranspose, Matrix.det_transpose, det_inv_GL_eq, star_inv₀, smul_eq_mul]
  have hφ_diff : DifferentiableOn ℂ φ (hermitianOpenDomain I) :=
    (L.differentiable.add (differentiable_const _)).differentiableOn
  refine ((hF.comp hφ_diff hmaps).const_smul c).congr fun M hM ↦ ?_
  rw [Pi.smul_apply, Function.comp_apply, hermitianExtend_apply_mem _ hM,
    hermitianExtend_apply_mem _ (hmaps hM), hc_eq, smul_eq_mul]
  congr 2; apply HermitianUpperHalfSpace.ext
  rw [val_smul_hermitianUpperParabolicGUPos, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf,
    HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
  ext i j; simp [φ, L]

/-- Strip-boundedness is preserved under upper-triangular parabolic Hecke slash actions. -/
theorem isBoundedOnHermitianStrip_comp_hermitianUpperParabolicGUPos [Nonempty I] (k₁ k₂ : ℤ)
    (A : GL I ℂ) (ν : ℝ) (hν : 0 < ν) {H : Matrix I I ℂ} (hH : H.IsHermitian)
    {F : HermitianUpperHalfSpace I → ℂ} (hbdd : IsBoundedOnHermitianStrip F) :
    IsBoundedOnHermitianStrip
      (hermitianWeightSlash I k₁ k₂ (hermitianUpperParabolicGUPos A ν hν hH) F) := by
  rw [isBoundedOnHermitianStrip_iff] at hbdd ⊢
  intro Y₀ hY₀
  let Y₁ : Matrix I I ℂ := (ν⁻¹ : ℝ) • (A.val * Y₀ * A.valᴴ)
  have hY₁ : Y₁.PosDef := by
    rw [show Y₁ = (ν⁻¹ : ℝ) • ((A.valᴴ)ᴴ * Y₀ * A.valᴴ) by rw [conjTranspose_conjTranspose]]
    refine (Matrix.PosDef.conjTranspose_mul_mul_same hY₀ (mulVec_injective_iff_isUnit.mpr
      ⟨⟨A.valᴴ, (A⁻¹.val)ᴴ, by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one],
        by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]⟩, rfl⟩)).smul
      (inv_pos.mpr hν)
  obtain ⟨C, hC⟩ := hbdd Y₁ hY₁
  let c : ℂ := ((ν : ℂ) ^ Fintype.card I * (star A.val.det)⁻¹) ^ (-k₁) *
    ((ν : ℂ) ^ Fintype.card I * (A.val.det)⁻¹) ^ k₂
  refine ⟨‖c‖ * max C 0, fun Z hZ ↦ ?_⟩
  have hact_im : (hermitianUpperParabolicGUPos A ν hν hH • Z).val.hermitianIm =
      (ν⁻¹ : ℝ) • (A.val * Z.val.hermitianIm * A.valᴴ) := by
    rw [val_smul_hermitianUpperParabolicGUPos, hermitianIm_def, conjTranspose_add, hH.eq]
    have hsub : ((ν⁻¹ : ℂ) • (A.val * Z.val * A.valᴴ) + H) -
        (((ν⁻¹ : ℂ) • (A.val * Z.val * A.valᴴ))ᴴ + H) =
        (ν⁻¹ : ℂ) • (A.val * (Z.val - Z.valᴴ) * A.valᴴ) := by
      have hstar : star (ν⁻¹ : ℂ) = (ν⁻¹ : ℂ) := by
        rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
      rw [conjTranspose_smul, hstar, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose]
      simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]; abel
    rw [hsub, hermitianIm_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_; ring
  have hZ₁ : ((hermitianUpperParabolicGUPos A ν hν hH • Z).val.hermitianIm - Y₁).PosSemidef := by
    rw [hact_im]
    have hdiff : (ν⁻¹ : ℝ) • (A.val * Z.val.hermitianIm * A.valᴴ) -
        (ν⁻¹ : ℝ) • (A.val * Y₀ * A.valᴴ) =
        (ν⁻¹ : ℝ) • ((A.valᴴ)ᴴ * (Z.val.hermitianIm - Y₀) * A.valᴴ) := by
      rw [conjTranspose_conjTranspose]
      simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
    rw [show Y₁ = (ν⁻¹ : ℝ) • (A.val * Y₀ * A.valᴴ) from rfl, hdiff]
    exact (Matrix.PosSemidef.conjTranspose_mul_mul_same hZ A.valᴴ).smul (inv_pos.mpr hν).le
  have hCZ := (hC _ hZ₁).trans (le_max_left C 0)
  rw [hermitianWeightSlash_apply, hermitianMu_hermitianUpperParabolicGUPos,
    hermitianLambda_hermitianUpperParabolicGUPos, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_conjTranspose, Matrix.det_transpose, det_inv_GL_eq, star_inv₀, smul_eq_mul,
    norm_mul]
  exact mul_le_mul_of_nonneg_left hCZ (norm_nonneg c)

end SiegelLeviAndParabolic

end PaperLib.HermitianModular
