module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryDivergence
public import PaperLib.Analysis.MicrolocalRadialPropagation.OperatorAlgebra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Indicial Calculus and Mellin-Reduced Boundary Normal Operators

Constructs the canonical Mellin-reduced boundary normal family
$\widehat{N}_\sigma(A) \in \mathrm{End}_{\mathbb{C}}(C^\infty(\partial X; \mathbb{C}))$
associated to $\mathrm{b}$-differential operators $A \in \Psi_{\mathrm{b}}^m(X)$ on a compact
smooth manifold with boundary $(X, \rho)$ equipped with a collar trivialization and product metric.

## Main declarations

- `Microlocal.complexBCoeff`: the unique smooth function $g$ with $V(\rho) = \rho g$ for a
  complex $\mathrm{b}$-vector field $V$.
- `Microlocal.bSmoothDiffOp`, `Microlocal.extendToSmooth`: unique extension of operators in
  $\mathrm{Diff}_{\mathrm{b}}^k(X)$ from $\dot{C}^\infty(X; \mathbb{C})$ to
  $C^\infty(X; \mathbb{C})$.
- `Microlocal.mulRhoPow`, `Microlocal.mellinShift`: conjugation $\rho^{-i\sigma} T \rho^{i\sigma}$
  on smooth $\mathrm{b}$-differential operators.
- `Microlocal.restrictSmoothDiffOp`, `Microlocal.mellinNormalOp`: boundary restriction and the
  Mellin-reduced normal operator family $\widehat{N}_\sigma(A)$.
- `Microlocal.mellinNormalOp_id`, `Microlocal.mellinNormalOp_mulOnVanishing`,
  `Microlocal.mellinNormalOp_bVectorFieldOnVanishing`, `Microlocal.mellinNormalOp_comp`,
  `Microlocal.mellinNormalOp_formalAdjoint`: algebraic and formal-adjoint functoriality of
  $\widehat{N}_\sigma$.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: indicial operator family
  $\widehat{N}_\sigma$ and formal-adjoint conjugation law for `Microlocal.melrose_bCalculus_exists`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace Microlocal

open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

/-! ### Section 1: Complex $\mathrm{b}$-Coefficient and Smooth Extension -/

section SmoothExtension

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Smooth coefficient $g \in C^\infty(X; \mathbb{C})$ satisfying $V(\rho) = \rho \cdot g$ for a
complex $\mathrm{b}$-vector field $V$. -/
def complexBCoeff
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  hV.choose

@[simp]
lemma ofReal_rho_mul_complexBCoeff
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    ContMDiffMap.ofReal ρ * complexBCoeff V hV = V (ContMDiffMap.ofReal ρ) :=
  hV.choose_spec.symm

lemma complexBCoeff_unique [IsManifold (𝓡∂ (n + 1)) ∞ X] (hρ : IsSmoothBoundaryDefFun ρ)
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) {g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : V (ContMDiffMap.ofReal ρ) = ContMDiffMap.ofReal ρ * g) :
    complexBCoeff V hV = g :=
  eq_of_rho_mul_eq hρ ((ofReal_rho_mul_complexBCoeff V hV).trans hg)

lemma complexBCoeff_conjBVectorField [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    complexBCoeff (conjBVectorField V) (isBVectorField_conjBVectorField hV) =
      -ContMDiffMap.conj (complexBCoeff V hV) := by
  apply complexBCoeff_unique hρ
  ext x
  have h1 := congrArg (fun k : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ k x)
    (ofReal_rho_mul_complexBCoeff V hV).symm
  have h1' : V (ContMDiffMap.ofReal ρ) x = (ρ x : ℂ) * complexBCoeff V hV x := by
    simpa only [ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply, Pi.mul_apply] using h1
  have hre : V.re ρ x = ρ x * (complexBCoeff V hV x).re := by
    rw [Derivation.re_apply]
    simpa using congrArg Complex.re h1'
  have him : V.im ρ x = ρ x * (complexBCoeff V hV x).im := by
    rw [Derivation.im_apply]
    simpa using congrArg Complex.im h1'
  rw [conjBVectorField_def]
  simp only [add_apply, smul_apply, neg_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
    ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply,
    ContMDiffMap.conj_apply, Derivation.complexify_apply_ofReal, Pi.add_apply, Pi.neg_apply,
    Pi.mul_apply, hre, him]
  apply Complex.ext <;> simp

/-- Smooth multiplication operator $M_f : C^\infty(X; \mathbb{C}) \to C^\infty(X; \mathbb{C})$. -/
def mulSmooth (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun g := f * g
  map_add' g₁ g₂ := mul_add f g₁ g₂
  map_smul' c g := by
    ext x
    simp

@[simp]
lemma mulSmooth_apply (f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    mulSmooth f g = f * g := rfl

@[simp]
lemma mulSmooth_one :
    mulSmooth (1 : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) = LinearMap.id := by
  ext g x
  simp

/-- Filtration $\mathrm{Diff}_{\mathrm{b}}^k(X)$ acting on all of $C^\infty(X; \mathbb{C})$. -/
def bSmoothDiffOp (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    ℕ → Submodule ℂ (C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
  | 0 => Submodule.span ℂ {T | ∃ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯, T = mulSmooth f}
  | k + 1 =>
      bSmoothDiffOp ρ k ⊔
        Submodule.span ℂ
          {T | ∃ (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
            (_ : IsBVectorField ρ V)
            (S : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯),
            S ∈ bSmoothDiffOp ρ k ∧ T = V.toLinearMap.comp S}

lemma mulSmooth_mem_bSmoothDiffOp (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    mulSmooth f ∈ bSmoothDiffOp ρ 0 :=
  Submodule.subset_span ⟨f, rfl⟩

lemma id_mem_bSmoothDiffOp :
    LinearMap.id ∈ bSmoothDiffOp ρ 0 := by
  rw [← mulSmooth_one]
  exact mulSmooth_mem_bSmoothDiffOp 1

lemma bSmoothDiffOp_mono {j k : ℕ} (h : j ≤ k) :
    bSmoothDiffOp ρ j ≤ bSmoothDiffOp ρ k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_sup_left

lemma bSmoothDiffOp_zero_iff
    {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯} :
    T ∈ bSmoothDiffOp ρ 0 ↔ ∃ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯, T = mulSmooth f := by
  constructor
  · intro hT
    refine Submodule.span_induction
      (p := fun P _ ↦ ∃ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯, P = mulSmooth f)
      ?_ ?_ ?_ ?_ hT
    · rintro _ ⟨f, rfl⟩; exact ⟨f, rfl⟩
    · exact ⟨0, by ext g x; simp⟩
    · rintro _ _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨f + g, by ext h x; simp [add_mul]⟩
    · rintro c _ _ ⟨f, rfl⟩
      exact ⟨c • f, by ext h x; simp⟩
  · rintro ⟨f, rfl⟩
    exact mulSmooth_mem_bSmoothDiffOp f

lemma bSmoothDiffOp_succ_eq_span (k : ℕ) :
    bSmoothDiffOp ρ (k + 1) =
      Submodule.span ℂ ((bSmoothDiffOp ρ k : Set _) ∪
        {T | ∃ (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
          (_ : IsBVectorField ρ V)
          (S : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯),
          S ∈ bSmoothDiffOp ρ k ∧ T = V.toLinearMap.comp S}) := by
  rw [bSmoothDiffOp, Submodule.span_union, Submodule.span_eq]

lemma bSmoothDiffOp_succ_induction {k : ℕ}
    {p : (C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) → Prop}
    (h_lower : ∀ ⦃T⦄, T ∈ bSmoothDiffOp ρ k → p T)
    (h_comp : ∀ (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
      (_ : IsBVectorField ρ V) ⦃S⦄, S ∈ bSmoothDiffOp ρ k → p (V.toLinearMap.comp S))
    (h_zero : p 0)
    (h_add : ∀ ⦃T₁ T₂⦄, T₁ ∈ bSmoothDiffOp ρ (k + 1) → T₂ ∈ bSmoothDiffOp ρ (k + 1) →
      p T₁ → p T₂ → p (T₁ + T₂))
    (h_smul : ∀ (c : ℂ) ⦃T⦄, T ∈ bSmoothDiffOp ρ (k + 1) → p T → p (c • T))
    {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : T ∈ bSmoothDiffOp ρ (k + 1)) : p T := by
  rw [bSmoothDiffOp_succ_eq_span] at hT
  refine Submodule.span_induction (p := fun Q _ ↦ p Q) ?_ h_zero
    (fun T₁ T₂ h₁ h₂ p₁ p₂ ↦ h_add (by rwa [bSmoothDiffOp_succ_eq_span])
      (by rwa [bSmoothDiffOp_succ_eq_span]) p₁ p₂)
    (fun c T₁ h₁ p₁ ↦ h_smul c (by rwa [bSmoothDiffOp_succ_eq_span]) p₁) hT
  rintro Q (hQk | ⟨V, hV, S, hS, rfl⟩)
  · exact h_lower hQk
  · exact h_comp V hV hS

lemma bVectorField_mem_bSmoothDiffOp
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    V.toLinearMap ∈ bSmoothDiffOp ρ 1 := by
  have h1 : V.toLinearMap = V.toLinearMap.comp LinearMap.id := by ext g x; rfl
  rw [h1]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨V, hV, LinearMap.id,
    id_mem_bSmoothDiffOp, rfl⟩)

lemma comp_mem_bSmoothDiffOp :
    ∀ {k₁ k₂ : ℕ}
      {T₁ T₂ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯},
      T₁ ∈ bSmoothDiffOp ρ k₁ → T₂ ∈ bSmoothDiffOp ρ k₂ →
      T₁.comp T₂ ∈ bSmoothDiffOp ρ (k₁ + k₂)
  | 0, k₂, T₁, T₂, hT₁, hT₂ => by
      rw [zero_add]
      rcases bSmoothDiffOp_zero_iff.mp hT₁ with ⟨f, rfl⟩
      induction k₂ generalizing T₂ with
      | zero =>
          rcases bSmoothDiffOp_zero_iff.mp hT₂ with ⟨g, rfl⟩
          exact bSmoothDiffOp_zero_iff.mpr ⟨f * g, by ext h x; simp [mul_assoc]⟩
      | succ k ih =>
          refine bSmoothDiffOp_succ_induction
            (fun S hS ↦ bSmoothDiffOp_mono (Nat.le_succ k) (ih S hS))
            (fun V hV S hS ↦ ?_)
            (by rw [LinearMap.comp_zero]; exact Submodule.zero_mem _)
            (fun P Q _ _ hP hQ ↦ by rw [LinearMap.comp_add]; exact Submodule.add_mem _ hP hQ)
            (fun c P _ hP ↦ by rw [LinearMap.comp_smul]; exact Submodule.smul_mem _ c hP)
            hT₂
          have hfv : IsBVectorField ρ (f • V) := by
            rcases hV with ⟨g, hg⟩
            exact ⟨f * g, by
              change f * V (ContMDiffMap.ofReal ρ) = ContMDiffMap.ofReal ρ * (f * g)
              rw [hg]; ring⟩
          have heq : (mulSmooth f).comp (V.toLinearMap.comp S) =
              (f • V).toLinearMap.comp S := by
            ext h x; rfl
          rw [heq]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨f • V, hfv, S, hS, rfl⟩)
  | k₁ + 1, k₂, T₁, T₂, hT₁, hT₂ => by
      refine bSmoothDiffOp_succ_induction
        (fun S hS ↦ bSmoothDiffOp_mono (by omega) (comp_mem_bSmoothDiffOp hS hT₂))
        (fun V hV S hS ↦ ?_)
        (by rw [LinearMap.zero_comp]; exact Submodule.zero_mem _)
        (fun P Q _ _ hP hQ ↦ by rw [LinearMap.add_comp]; exact Submodule.add_mem _ hP hQ)
        (fun c P _ hP ↦ by rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ c hP)
        hT₁
      rw [LinearMap.comp_assoc, Nat.succ_add]
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨V, hV, S.comp T₂, comp_mem_bSmoothDiffOp hS hT₂, rfl⟩)

/-- Every operator in `bSmoothDiffOp ρ k` is local on open subsets of $X$. -/
lemma bSmoothDiffOp_eq_zero_on_open [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    {U : Set X} (hU : IsOpen U) :
    ∀ {k : ℕ} {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯},
      T ∈ bSmoothDiffOp ρ k →
      ∀ {f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}, (∀ x ∈ U, f x = 0) →
      ∀ x ∈ U, T f x = 0
  | 0, T, hT, f, hf, x, hx => by
      rcases bSmoothDiffOp_zero_iff.mp hT with ⟨g, rfl⟩
      simp [hf x hx]
  | k + 1, T, hT, f, hf, x, hx => by
      refine bSmoothDiffOp_succ_induction
        (p := fun Q ↦ ∀ x ∈ U, Q f x = 0)
        (fun S hS ↦ bSmoothDiffOp_eq_zero_on_open hU hS hf)
        (fun V _ S hS y hy ↦ complexDerivation_eq_zero_of_eventuallyEq_zero V
          (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦
            bSmoothDiffOp_eq_zero_on_open hU hS hf z hz))
        (fun _ _ ↦ rfl)
        (fun P Q _ _ hP hQ y hy ↦ by simp [hP y hy, hQ y hy])
        (fun c P _ hP y hy ↦ by simp [hP y hy])
        hT x hx

/-- If two smooth $\mathrm{b}$-differential operators agree on all interior-supported smooth
functions, they are equal on all of $C^\infty(X; \mathbb{C})$. -/
lemma bSmoothDiffOp_eq_of_eq_on_interior_support [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {T₁ T₂ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT₁ : T₁ ∈ bSmoothDiffOp ρ k) (hT₂ : T₂ ∈ bSmoothDiffOp ρ k)
    (heq : ∀ u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯,
      tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x} → T₁ u = T₂ u) :
    T₁ = T₂ := by
  have hdiff : T₁ - T₂ ∈ bSmoothDiffOp ρ k := Submodule.sub_mem _ hT₁ hT₂
  suffices h0 : T₁ - T₂ = 0 from sub_eq_zero.mp h0
  ext f x
  have hpos_zero : ∀ y : X, 0 < ρ y → (T₁ - T₂) f y = 0 := fun y hy ↦ by
    obtain ⟨b, hb1, hbsupp⟩ := exists_interior_bump hρ y hy isOpen_univ trivial
    let u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ := b.1 * f
    have hu_supp : tsupport (u : X → ℂ) ⊆ {z : X | 0 < ρ z} :=
      (tsupport_mul_subset_left (f := (b.1 : X → ℂ)) (g := (f : X → ℂ))).trans
        (hbsupp.trans inter_subset_right)
    have hTu : (T₁ - T₂) u = 0 := by
      simp [heq u hu_supp]
    obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_nhds_iff.mp hb1
    have hdiff_zero : ∀ z ∈ W, (f - u) z = 0 := fun z hz ↦ by
      have hbz : b.1 z = 1 := hW_sub hz
      change f z - b.1 z * f z = 0
      rw [hbz, one_mul, sub_self]
    have hloc := bSmoothDiffOp_eq_zero_on_open hW_open hdiff hdiff_zero y hyW
    have hsub : (T₁ - T₂) (f - u) y = (T₁ - T₂) f y - (T₁ - T₂) u y := by
      simp [map_sub]
    rw [hsub, hTu] at hloc
    simpa using hloc
  exact eq_of_eq_on_interior_general hρ ((T₁ - T₂) f).contMDiff.continuous continuous_const
    hpos_zero x

/-- Every operator in $\mathrm{Diff}_{\mathrm{b}}^k(X)$ on $\dot{C}^\infty(X; \mathbb{C})$ admits
an extension in `bSmoothDiffOp ρ k` acting on all of $C^\infty(X; \mathbb{C})$. -/
lemma exists_bSmoothDiffOp_extension :
    ∀ {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k →
      ∃ T ∈ bSmoothDiffOp ρ k, ∀ u : vanishingToInfiniteOrder ρ, T u.1 = (A u).1
  | 0, A, hA => by
      rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
      exact ⟨mulSmooth f, mulSmooth_mem_bSmoothDiffOp f, fun _ ↦ rfl⟩
  | k + 1, A, hA => by
      refine bDiffOpSubmodule_succ_induction
        (p := fun Q ↦ ∃ T ∈ bSmoothDiffOp ρ (k + 1),
          ∀ u : vanishingToInfiniteOrder ρ, T u.1 = (Q u).1)
        (fun B hB ↦ by
          rcases exists_bSmoothDiffOp_extension hB with ⟨T, hT, hTB⟩
          exact ⟨T, bSmoothDiffOp_mono (Nat.le_succ k) hT, hTB⟩)
        (fun V hV R hR ↦ by
          rcases exists_bSmoothDiffOp_extension hR with ⟨S, hS, hSR⟩
          refine ⟨V.toLinearMap.comp S,
            Submodule.mem_sup_right (Submodule.subset_span ⟨V, hV, S, hS, rfl⟩), fun u ↦ ?_⟩
          change V (S u.1) = V (R u).1
          rw [hSR u])
        ⟨0, Submodule.zero_mem _, fun _ ↦ rfl⟩
        (fun P Q _ _ ⟨T₁, hT₁, h1⟩ ⟨T₂, hT₂, h2⟩ ↦
          ⟨T₁ + T₂, Submodule.add_mem _ hT₁ hT₂, fun u ↦ by simp [h1 u, h2 u]⟩)
        (fun c P _ ⟨T, hT, h1⟩ ↦
          ⟨c • T, Submodule.smul_mem _ c hT, fun u ↦ by simp [h1 u]⟩)
        hA

/-- Canonical extension of a $\mathrm{b}$-differential operator from $\dot{C}^\infty(X; \mathbb{C})$
to $C^\infty(X; \mathbb{C})$ (zero outside $\bigcup_k \mathrm{Diff}_{\mathrm{b}}^k(X)$). -/
def extendToSmooth (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let _ : Decidable (∃ k : ℕ, A ∈ bDiffOpSubmodule ρ k) := Classical.propDecidable _
  if h : ∃ k : ℕ, A ∈ bDiffOpSubmodule ρ k then
    (exists_bSmoothDiffOp_extension h.choose_spec).choose
  else 0

lemma extendToSmooth_eq_of_mem [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : A ∈ bDiffOpSubmodule ρ k) (hT : T ∈ bSmoothDiffOp ρ k)
    (hAT : ∀ u : vanishingToInfiniteOrder ρ, T u.1 = (A u).1) :
    extendToSmooth A = T := by
  have hex : ∃ j : ℕ, A ∈ bDiffOpSubmodule ρ j := ⟨k, hA⟩
  simp only [extendToSmooth, hex, ↓reduceDIte]
  set T₀ := (exists_bSmoothDiffOp_extension hex.choose_spec).choose
  have hT₀_mem : T₀ ∈ bSmoothDiffOp ρ hex.choose :=
    (exists_bSmoothDiffOp_extension hex.choose_spec).choose_spec.1
  have hT₀_eq : ∀ u : vanishingToInfiniteOrder ρ, T₀ u.1 = (A u).1 :=
    (exists_bSmoothDiffOp_extension hex.choose_spec).choose_spec.2
  refine bSmoothDiffOp_eq_of_eq_on_interior_support hρ (k := max hex.choose k)
    (bSmoothDiffOp_mono (le_max_left _ _) hT₀_mem)
    (bSmoothDiffOp_mono (le_max_right _ _) hT) fun u hu ↦ ?_
  let u' : vanishingToInfiniteOrder ρ :=
    ⟨u, mem_vanishingToInfiniteOrder_of_tsupport_subset_pos u hu⟩
  exact (hT₀_eq u').trans (hAT u').symm

lemma extendToSmooth_mem_bSmoothDiffOp [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    extendToSmooth A ∈ bSmoothDiffOp ρ k := by
  rcases exists_bSmoothDiffOp_extension hA with ⟨T, hT, hAT⟩
  rwa [extendToSmooth_eq_of_mem hρ hA hT hAT]

lemma extendToSmooth_apply_vanishing [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (u : vanishingToInfiniteOrder ρ) :
    extendToSmooth A u.1 = (A u).1 := by
  rcases exists_bSmoothDiffOp_extension hA with ⟨T, hT, hAT⟩
  rw [extendToSmooth_eq_of_mem hρ hA hT hAT]
  exact hAT u

lemma extendToSmooth_id [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) :
    extendToSmooth (LinearMap.id (R := ℂ) (M := vanishingToInfiniteOrder ρ)) = LinearMap.id :=
  extendToSmooth_eq_of_mem hρ (id_mem_bDiffOpSubmodule ρ) id_mem_bSmoothDiffOp fun _ ↦ rfl

lemma extendToSmooth_mulOnVanishing [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    extendToSmooth (mulOnVanishing ρ f) = mulSmooth f :=
  extendToSmooth_eq_of_mem hρ (mulOnVanishing_mem_bDiffOpSubmodule ρ f)
    (mulSmooth_mem_bSmoothDiffOp f) fun _ ↦ rfl

lemma extendToSmooth_bVectorFieldOnVanishing [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    extendToSmooth (bVectorFieldOnVanishing ρ V hV) = V.toLinearMap :=
  extendToSmooth_eq_of_mem hρ (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV)
    (bVectorField_mem_bSmoothDiffOp V hV) fun _ ↦ rfl

lemma extendToSmooth_add [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (hB : B ∈ bDiffOpSubmodule ρ k) :
    extendToSmooth (A + B) = extendToSmooth A + extendToSmooth B :=
  extendToSmooth_eq_of_mem hρ (Submodule.add_mem _ hA hB)
    (Submodule.add_mem _ (extendToSmooth_mem_bSmoothDiffOp hρ hA)
      (extendToSmooth_mem_bSmoothDiffOp hρ hB))
    fun u ↦ by
      simp [extendToSmooth_apply_vanishing hρ hA u, extendToSmooth_apply_vanishing hρ hB u]

lemma extendToSmooth_smul [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ} (c : ℂ)
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    extendToSmooth (c • A) = c • extendToSmooth A :=
  extendToSmooth_eq_of_mem hρ (Submodule.smul_mem _ c hA)
    (Submodule.smul_mem _ c (extendToSmooth_mem_bSmoothDiffOp hρ hA))
    fun u ↦ by simp [extendToSmooth_apply_vanishing hρ hA u]

lemma extendToSmooth_comp [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) {k₁ k₂ : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k₁) (hB : B ∈ bDiffOpSubmodule ρ k₂) :
    extendToSmooth (A.comp B) = (extendToSmooth A).comp (extendToSmooth B) :=
  extendToSmooth_eq_of_mem hρ (comp_mem_bDiffOpSubmodule ρ hA hB)
    (comp_mem_bSmoothDiffOp (extendToSmooth_mem_bSmoothDiffOp hρ hA)
      (extendToSmooth_mem_bSmoothDiffOp hρ hB))
    fun u ↦ by
      simp only [LinearMap.comp_apply, extendToSmooth_apply_vanishing hρ hB u,
        extendToSmooth_apply_vanishing hρ hA (B u)]

end SmoothExtension

/-! ### Section 2: Complex Power Weighting and Mellin Conjugation -/

section MellinShift

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma tsupport_complex_smul_subset (c : ℂ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    tsupport ((c • f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) : X → ℂ) ⊆ tsupport (f : X → ℂ) := by
  refine closure_minimal (fun x hx ↦ subset_closure ?_) (isClosed_tsupport _)
  intro hfx
  apply hx
  rw [ContMDiffMap.complex_smul_apply, hfx, mul_zero]

/-- Multiplication by $\rho^{i\sigma} = \exp(i\sigma \log \rho)$ on smooth functions supported in
the interior $\{0 < \rho\}$. -/
def mulRhoPow (σ : ℂ) (u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x}) :
    C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ Complex.exp (Complex.I * σ * (Real.log (ρ x) : ℂ)) * u x, by
    intro x
    by_cases hx : 0 < ρ x
    · have hlog : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ Real.log (ρ y)) x :=
        ((Real.contDiffAt_log (n := ∞) (x := ρ x)).mpr hx.ne').contMDiffAt.comp x (ρ.contMDiff x)
      have hexp : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞
          (fun y ↦ Complex.exp (Complex.I * σ * (Real.log (ρ y) : ℂ))) x := by
        have hc : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞
            (fun y ↦ Complex.I * σ * (Real.log (ρ y) : ℂ)) x :=
          contMDiffAt_const.mul (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x hlog)
        exact ((Complex.contDiff_exp (n := ∞) (𝕜 := ℂ)).restrict_scalars ℝ).contMDiff.contMDiffAt
          |>.comp x hc
      exact hexp.mul (u.contMDiff x)
    · have hxnot : x ∉ tsupport (u : X → ℂ) := fun hm ↦ hx (hu hm)
      have hev : (fun y ↦ Complex.exp (Complex.I * σ * (Real.log (ρ y) : ℂ)) * u y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxnot] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev⟩

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
@[simp]
lemma mulRhoPow_apply (σ : ℂ) (u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x}) (x : X) :
    mulRhoPow σ u hu x = Complex.exp (Complex.I * σ * (Real.log (ρ x) : ℂ)) * u x := rfl

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma tsupport_mulRhoPow_subset (σ : ℂ) (u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x}) :
    tsupport (mulRhoPow σ u hu : X → ℂ) ⊆ tsupport (u : X → ℂ) :=
  tsupport_mul_subset_right

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma mulRhoPow_neg_mulRhoPow (σ : ℂ) (u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x}) :
    mulRhoPow (-σ) (mulRhoPow σ u hu) ((tsupport_mulRhoPow_subset σ u hu).trans hu) = u := by
  ext x
  simp only [mulRhoPow_apply, ← mul_assoc, ← Complex.exp_add]
  have h0 : Complex.I * -σ * (Real.log (ρ x) : ℂ) + Complex.I * σ * (Real.log (ρ x) : ℂ) = 0 := by
    ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Complexified real derivation evaluates to the manifold Fréchet derivative along its tangent
vector field. -/
private lemma complexify_apply_eq_mfderiv
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (x : X) :
    Derivation.complexify δ f x =
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) f x (realDerivationVectorField δ x) := by
  have hf_d : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) f x (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) f x) :=
    ((f.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hre : (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) f x (realDerivationVectorField δ x)).re = δ f.re x := by
    have hfun : (f.re : X → ℝ) = Complex.reCLM ∘ f := funext fun y ↦ ContMDiffMap.re_apply f y
    have hre_d : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f.re x
        (Complex.reCLM.comp (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) f x)) := by
      rw [hfun]
      exact Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp x hf_d
    rw [← mvfderiv_realDerivationVectorField δ f.re x, mvfderiv, hre_d.mfderiv]
    rfl
  have him : (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) f x (realDerivationVectorField δ x)).im = δ f.im x := by
    have hfun : (f.im : X → ℝ) = Complex.imCLM ∘ f := funext fun y ↦ ContMDiffMap.im_apply f y
    have him_d : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f.im x
        (Complex.imCLM.comp (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) f x)) := by
      rw [hfun]
      exact Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp x hf_d
    rw [← mvfderiv_realDerivationVectorField δ f.im x, mvfderiv, him_d.mfderiv]
    rfl
  apply Complex.ext
  · simp [Derivation.complexify_apply, hre]
  · simp [Derivation.complexify_apply, him]

/-- Conjugation formula $V(\rho^{i\sigma} u) = \rho^{i\sigma}(V u + i\sigma g u)$ for a complex
$\mathrm{b}$-vector field $V$ with $V(\rho) = \rho g$. -/
lemma bVectorField_mulRhoPow (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    (σ : ℂ) (u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x}) :
    let S : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
      V u + (Complex.I * σ) • (complexBCoeff V hV * u)
    have hS : tsupport (S : X → ℂ) ⊆ {x : X | 0 < ρ x} := by
      refine (tsupport_add (f := (V u : X → ℂ)) _).trans (union_subset ?_ ?_)
      · refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans hu
        by_contra hnot
        have hev : (u : X → ℂ) =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        exact hx (complexDerivation_eq_zero_of_eventuallyEq_zero V hev)
      · exact (tsupport_complex_smul_subset (Complex.I * σ) _).trans
          ((tsupport_mul_subset_right (f := (complexBCoeff V hV : X → ℂ))
            (g := (u : X → ℂ))).trans hu)
    V (mulRhoPow σ u hu) = mulRhoPow σ S hS := by
  intro S hS
  ext x₀
  by_cases hx₀ : x₀ ∈ tsupport (u : X → ℂ)
  · have hpos : 0 < ρ x₀ := hu hx₀
    obtain ⟨b, hb1, hbsupp⟩ := exists_interior_bump hρ x₀ hpos isOpen_univ trivial
    let φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
      mulRhoPow σ b.1 (hbsupp.trans inter_subset_right)
    have hev_prod :
        (mulRhoPow σ u hu : X → ℂ) =ᶠ[𝓝 x₀] (φ * u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) := by
      filter_upwards [hb1] with y hy
      change Complex.exp (Complex.I * σ * (Real.log (ρ y) : ℂ)) * u y =
        (Complex.exp (Complex.I * σ * (Real.log (ρ y) : ℂ)) * b.1 y) * u y
      rw [hy, mul_one]
    have hV_eq : V (mulRhoPow σ u hu) x₀ = V (φ * u) x₀ := by
      have h0 : V (mulRhoPow σ u hu - φ * u) x₀ = 0 :=
        complexDerivation_eq_zero_of_eventuallyEq_zero V (by
          filter_upwards [hev_prod] with y hy
          change mulRhoPow σ u hu y - (φ * u) y = 0
          exact sub_eq_zero.mpr hy)
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    have hφ_x₀ : φ x₀ = Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) := by
      change Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) * b.1 x₀ = _
      rw [hb1.self_of_nhds, mul_one]
    let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * σ * (Real.log t : ℂ))
    have hg_deriv : HasDerivAt g
        (Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) *
          (Complex.I * σ * ((ρ x₀)⁻¹ : ℂ))) (ρ x₀) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ)) ((ρ x₀)⁻¹ : ℂ) (ρ x₀) := by
        simpa using (Real.hasDerivAt_log hpos.ne').ofReal_comp
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.I * σ * (Real.log t : ℂ))
          (Complex.I * σ * ((ρ x₀)⁻¹ : ℂ)) (ρ x₀) :=
        h1.const_mul (Complex.I * σ)
      exact h2.cexp
    have hφ_ev : (φ : X → ℂ) =ᶠ[𝓝 x₀] (g ∘ ρ) := by
      filter_upwards [hb1] with y hy
      change Complex.exp (Complex.I * σ * (Real.log (ρ y) : ℂ)) * b.1 y = g (ρ y)
      rw [hy, mul_one]
    have hreal_deriv : ∀ δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯,
        Derivation.complexify δ φ x₀ =
          Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) *
            (Complex.I * σ * ((ρ x₀)⁻¹ : ℂ)) * (δ ρ x₀ : ℂ) := fun δ ↦ by
      have hρ_d : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ρ x₀
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ρ x₀) :=
        ((ρ.contMDiff x₀).mdifferentiableAt (by simp)).hasMFDerivAt
      have hg_d : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g (ρ x₀)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) *
              (Complex.I * σ * ((ρ x₀)⁻¹ : ℂ)))) :=
        hg_deriv.hasFDerivAt.hasMFDerivAt
      have hφ_d := (hg_d.comp x₀ hρ_d).congr_of_eventuallyEq hφ_ev
      rw [complexify_apply_eq_mfderiv, hφ_d.mfderiv]
      change (mvfderiv (𝓡∂ (n + 1)) ρ x₀ (realDerivationVectorField δ x₀)) •
          (Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) *
            (Complex.I * σ * ((ρ x₀)⁻¹ : ℂ))) = _
      rw [mvfderiv_realDerivationVectorField δ ρ x₀, Complex.real_smul]
      ring
    have hV_φ : V φ x₀ =
        Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) *
          (Complex.I * σ) * complexBCoeff V hV x₀ := by
      have hdec : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := by
        apply Derivation.ext_re_im <;> simp
      have h1 := congrArg
        (fun D : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦
          D φ x₀) hdec
      have h2 := congrArg
        (fun D : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦
          D (ContMDiffMap.ofReal ρ) x₀) hdec
      have h3 := congrArg (fun k : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ k x₀)
        (ofReal_rho_mul_complexBCoeff V hV)
      have hVrho : (V.re ρ x₀ : ℂ) + Complex.I * (V.im ρ x₀ : ℂ) =
          (ρ x₀ : ℂ) * complexBCoeff V hV x₀ := by
        rw [← h3] at h2
        simpa only [add_apply, smul_apply, ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply,
          ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply, Derivation.complexify_apply_ofReal,
          Pi.add_apply, Pi.mul_apply] using h2.symm
      rw [h1]
      simp only [add_apply, smul_apply, ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply,
        Pi.add_apply, hreal_deriv]
      have hcomb :
          Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) *
              (Complex.I * σ * ((ρ x₀)⁻¹ : ℂ)) * (V.re ρ x₀ : ℂ) +
            Complex.I * (Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) *
              (Complex.I * σ * ((ρ x₀)⁻¹ : ℂ)) * (V.im ρ x₀ : ℂ)) =
          Complex.exp (Complex.I * σ * (Real.log (ρ x₀) : ℂ)) *
            (Complex.I * σ * ((ρ x₀)⁻¹ : ℂ)) *
            ((V.re ρ x₀ : ℂ) + Complex.I * (V.im ρ x₀ : ℂ)) := by ring
      rw [hcomb, hVrho]
      have hne : (ρ x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp [hne]
    rw [hV_eq, V.leibniz, ContMDiffMap.coe_add, Pi.add_apply, smul_eq_mul, smul_eq_mul,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply, hφ_x₀, hV_φ]
    simp only [mulRhoPow_apply, S, ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply,
      ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]
    ring
  · have hev_u : (u : X → ℂ) =ᶠ[𝓝 x₀] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx₀)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hL : V (mulRhoPow σ u hu) x₀ = 0 :=
      complexDerivation_eq_zero_of_eventuallyEq_zero V (by
        filter_upwards [hev_u] with y hy
        simp [mulRhoPow_apply, hy])
    have hVu : V u x₀ = 0 := complexDerivation_eq_zero_of_eventuallyEq_zero V hev_u
    have hu0 : u x₀ = 0 := image_eq_zero_of_notMem_tsupport hx₀
    simp [hL, mulRhoPow_apply, S, hVu, hu0]

/-- Existence of the Mellin-conjugated operator $\rho^{-i\sigma} T \rho^{i\sigma}$ in
`bSmoothDiffOp ρ k`. -/
lemma exists_mellinShift (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ) :
    ∀ {k : ℕ} {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯},
      T ∈ bSmoothDiffOp ρ k →
      ∃ S ∈ bSmoothDiffOp ρ k, ∀ (u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
        (hu : tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x}),
        ∃ hSu : tsupport (S u : X → ℂ) ⊆ {x : X | 0 < ρ x},
          T (mulRhoPow σ u hu) = mulRhoPow σ (S u) hSu
  | 0, T, hT => by
      rcases bSmoothDiffOp_zero_iff.mp hT with ⟨f, rfl⟩
      refine ⟨mulSmooth f, mulSmooth_mem_bSmoothDiffOp f, fun u hu ↦
        ⟨(tsupport_mul_subset_right (f := (f : X → ℂ)) (g := (u : X → ℂ))).trans hu, ?_⟩⟩
      ext x
      simp only [mulSmooth_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mulRhoPow_apply]
      ring
  | k + 1, T, hT => by
      refine bSmoothDiffOp_succ_induction
        (p := fun R ↦ ∃ S ∈ bSmoothDiffOp ρ (k + 1),
          ∀ (u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
            (hu : tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x}),
            ∃ hSu : tsupport (S u : X → ℂ) ⊆ {x : X | 0 < ρ x},
              R (mulRhoPow σ u hu) = mulRhoPow σ (S u) hSu)
        (fun Q hQ ↦ by
          rcases exists_mellinShift hρ σ hQ with ⟨S, hS, hEq⟩
          exact ⟨S, bSmoothDiffOp_mono (Nat.le_succ k) hS, hEq⟩)
        (fun V hV Q hQ ↦ by
          rcases exists_mellinShift hρ σ hQ with ⟨S, hS, hEq⟩
          let Vσ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
            V.toLinearMap + (Complex.I * σ) • mulSmooth (complexBCoeff V hV)
          have hVσ : Vσ ∈ bSmoothDiffOp ρ 1 :=
            Submodule.add_mem _ (bVectorField_mem_bSmoothDiffOp V hV)
              (Submodule.smul_mem _ _ (bSmoothDiffOp_mono (Nat.zero_le 1)
                (mulSmooth_mem_bSmoothDiffOp _)))
          refine ⟨Vσ.comp S, by simpa [Nat.one_add] using comp_mem_bSmoothDiffOp hVσ hS,
            fun u hu ↦ ?_⟩
          rcases hEq u hu with ⟨hSu, hQeq⟩
          have hres := bVectorField_mulRhoPow hρ V hV σ (S u) hSu
          refine ⟨?_, ?_⟩
          · refine (tsupport_add _ _).trans (union_subset ?_ ?_)
            · refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans hSu
              by_contra hnot
              exact hx (complexDerivation_eq_zero_of_eventuallyEq_zero V
                (Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
                  fun y hy ↦ image_eq_zero_of_notMem_tsupport hy))
            · exact (tsupport_complex_smul_subset (Complex.I * σ) _).trans
                ((tsupport_mul_subset_right (f := (complexBCoeff V hV : X → ℂ))
                  (g := (S u : X → ℂ))).trans hSu)
          · change V (Q (mulRhoPow σ u hu)) = _
            rw [hQeq]
            exact hres)
        ⟨0, Submodule.zero_mem _, fun _ _ ↦ ⟨by simp, by ext x; simp⟩⟩
        (fun P Q _ _ ⟨S₁, hS₁, h1⟩ ⟨S₂, hS₂, h2⟩ ↦ by
          refine ⟨S₁ + S₂, Submodule.add_mem _ hS₁ hS₂, fun u hu ↦ ?_⟩
          rcases h1 u hu with ⟨hs1, heq1⟩
          rcases h2 u hu with ⟨hs2, heq2⟩
          refine ⟨(tsupport_add _ _).trans (union_subset hs1 hs2), ?_⟩
          ext x
          change P (mulRhoPow σ u hu) x + Q (mulRhoPow σ u hu) x = _
          rw [heq1, heq2]
          simp only [mulRhoPow_apply, LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]
          ring)
        (fun c P _ ⟨S, hS, h1⟩ ↦ by
          refine ⟨c • S, Submodule.smul_mem _ c hS, fun u hu ↦ ?_⟩
          rcases h1 u hu with ⟨hs, heq⟩
          refine ⟨(tsupport_complex_smul_subset c _).trans hs, ?_⟩
          ext x
          rw [LinearMap.smul_apply, ContMDiffMap.complex_smul_apply, heq]
          simp only [mulRhoPow_apply, LinearMap.smul_apply, ContMDiffMap.complex_smul_apply]
          ring)
        hT

/-- Mellin-conjugated operator $\rho^{-i\sigma} T \rho^{i\sigma}$ on $C^\infty(X; \mathbb{C})$. -/
def mellinShift (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ)
    (T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let _ : Decidable (∃ k : ℕ, T ∈ bSmoothDiffOp ρ k) := Classical.propDecidable _
  if h : ∃ k : ℕ, T ∈ bSmoothDiffOp ρ k then
    (exists_mellinShift hρ σ h.choose_spec).choose
  else 0

lemma mellinShift_eq_of_mem (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ) {k : ℕ}
    {T S : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : T ∈ bSmoothDiffOp ρ k) (hS : S ∈ bSmoothDiffOp ρ k)
    (hTS : ∀ (u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
      (hu : tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x}),
      ∃ hSu : tsupport (S u : X → ℂ) ⊆ {x : X | 0 < ρ x},
        T (mulRhoPow σ u hu) = mulRhoPow σ (S u) hSu) :
    mellinShift hρ σ T = S := by
  have hex : ∃ j : ℕ, T ∈ bSmoothDiffOp ρ j := ⟨k, hT⟩
  simp only [mellinShift, hex, ↓reduceDIte]
  set S₀ := (exists_mellinShift hρ σ hex.choose_spec).choose
  have hS₀_mem : S₀ ∈ bSmoothDiffOp ρ hex.choose :=
    (exists_mellinShift hρ σ hex.choose_spec).choose_spec.1
  have hS₀_eq := (exists_mellinShift hρ σ hex.choose_spec).choose_spec.2
  refine bSmoothDiffOp_eq_of_eq_on_interior_support hρ (k := max hex.choose k)
    (bSmoothDiffOp_mono (le_max_left _ _) hS₀_mem)
    (bSmoothDiffOp_mono (le_max_right _ _) hS) fun u hu ↦ ?_
  rcases hS₀_eq u hu with ⟨hs0, heq0⟩
  rcases hTS u hu with ⟨hs, heq⟩
  ext x
  have hmul : Complex.exp (Complex.I * σ * (Real.log (ρ x) : ℂ)) * S₀ u x =
      Complex.exp (Complex.I * σ * (Real.log (ρ x) : ℂ)) * S u x := by
    have := congrArg (fun f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ f x) (heq0.symm.trans heq)
    simpa [mulRhoPow_apply] using this
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul

lemma mellinShift_mem_bSmoothDiffOp (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ) {k : ℕ}
    {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : T ∈ bSmoothDiffOp ρ k) :
    mellinShift hρ σ T ∈ bSmoothDiffOp ρ k := by
  rcases exists_mellinShift hρ σ hT with ⟨S, hS, hTS⟩
  rwa [mellinShift_eq_of_mem hρ σ hT hS hTS]

lemma mellinShift_spec (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ) {k : ℕ}
    {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : T ∈ bSmoothDiffOp ρ k) (u : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : tsupport (u : X → ℂ) ⊆ {x : X | 0 < ρ x}) :
    ∃ hSu : tsupport (mellinShift hρ σ T u : X → ℂ) ⊆ {x : X | 0 < ρ x},
      T (mulRhoPow σ u hu) = mulRhoPow σ (mellinShift hρ σ T u) hSu := by
  rcases exists_mellinShift hρ σ hT with ⟨S, hS, hTS⟩
  rw [mellinShift_eq_of_mem hρ σ hT hS hTS]
  exact hTS u hu

lemma mellinShift_id (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ) :
    mellinShift hρ σ (LinearMap.id (R := ℂ) (M := C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)) =
      LinearMap.id :=
  mellinShift_eq_of_mem hρ σ id_mem_bSmoothDiffOp id_mem_bSmoothDiffOp fun _ hu ↦ ⟨hu, rfl⟩

lemma mellinShift_mulSmooth (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    mellinShift hρ σ (mulSmooth f) = mulSmooth f :=
  mellinShift_eq_of_mem hρ σ (mulSmooth_mem_bSmoothDiffOp f) (mulSmooth_mem_bSmoothDiffOp f)
    fun u hu ↦ ⟨(tsupport_mul_subset_right (f := (f : X → ℂ)) (g := (u : X → ℂ))).trans hu, by
      ext x; simp only [mulSmooth_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mulRhoPow_apply]; ring⟩

lemma mellinShift_bVectorField (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    mellinShift hρ σ V.toLinearMap =
      V.toLinearMap + (Complex.I * σ) • mulSmooth (complexBCoeff V hV) := by
  refine mellinShift_eq_of_mem hρ σ (bVectorField_mem_bSmoothDiffOp V hV)
    (Submodule.add_mem _ (bVectorField_mem_bSmoothDiffOp V hV)
      (Submodule.smul_mem _ _ (bSmoothDiffOp_mono (Nat.zero_le 1)
        (mulSmooth_mem_bSmoothDiffOp _)))) fun u hu ↦ ?_
  have hres := bVectorField_mulRhoPow hρ V hV σ u hu
  refine ⟨?_, hres⟩
  refine (tsupport_add _ _).trans (union_subset ?_ ?_)
  · refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans hu
    by_contra hnot
    exact hx (complexDerivation_eq_zero_of_eventuallyEq_zero V
      (Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy))
  · exact (tsupport_complex_smul_subset (Complex.I * σ) _).trans
      ((tsupport_mul_subset_right (f := (complexBCoeff V hV : X → ℂ))
        (g := (u : X → ℂ))).trans hu)

lemma mellinShift_add (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ) {k : ℕ}
    {T₁ T₂ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT₁ : T₁ ∈ bSmoothDiffOp ρ k) (hT₂ : T₂ ∈ bSmoothDiffOp ρ k) :
    mellinShift hρ σ (T₁ + T₂) = mellinShift hρ σ T₁ + mellinShift hρ σ T₂ := by
  refine mellinShift_eq_of_mem hρ σ (Submodule.add_mem _ hT₁ hT₂)
    (Submodule.add_mem _ (mellinShift_mem_bSmoothDiffOp hρ σ hT₁)
      (mellinShift_mem_bSmoothDiffOp hρ σ hT₂)) fun u hu ↦ ?_
  rcases mellinShift_spec hρ σ hT₁ u hu with ⟨hs1, heq1⟩
  rcases mellinShift_spec hρ σ hT₂ u hu with ⟨hs2, heq2⟩
  refine ⟨(tsupport_add _ _).trans (union_subset hs1 hs2), ?_⟩
  ext x
  change T₁ (mulRhoPow σ u hu) x + T₂ (mulRhoPow σ u hu) x = _
  rw [heq1, heq2]
  simp only [mulRhoPow_apply, LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]
  ring

lemma mellinShift_smul (hρ : IsSmoothBoundaryDefFun ρ) (σ c : ℂ) {k : ℕ}
    {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : T ∈ bSmoothDiffOp ρ k) :
    mellinShift hρ σ (c • T) = c • mellinShift hρ σ T := by
  refine mellinShift_eq_of_mem hρ σ (Submodule.smul_mem _ c hT)
    (Submodule.smul_mem _ c (mellinShift_mem_bSmoothDiffOp hρ σ hT)) fun u hu ↦ ?_
  rcases mellinShift_spec hρ σ hT u hu with ⟨hs, heq⟩
  refine ⟨(tsupport_complex_smul_subset c _).trans hs, ?_⟩
  ext x
  rw [LinearMap.smul_apply, ContMDiffMap.complex_smul_apply, heq]
  simp only [mulRhoPow_apply, LinearMap.smul_apply, ContMDiffMap.complex_smul_apply]
  ring

lemma mellinShift_comp (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ) {k₁ k₂ : ℕ}
    {T₁ T₂ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT₁ : T₁ ∈ bSmoothDiffOp ρ k₁) (hT₂ : T₂ ∈ bSmoothDiffOp ρ k₂) :
    mellinShift hρ σ (T₁.comp T₂) = (mellinShift hρ σ T₁).comp (mellinShift hρ σ T₂) := by
  refine mellinShift_eq_of_mem hρ σ (comp_mem_bSmoothDiffOp hT₁ hT₂)
    (comp_mem_bSmoothDiffOp (mellinShift_mem_bSmoothDiffOp hρ σ hT₁)
      (mellinShift_mem_bSmoothDiffOp hρ σ hT₂)) fun u hu ↦ ?_
  rcases mellinShift_spec hρ σ hT₂ u hu with ⟨hs2, heq2⟩
  rcases mellinShift_spec hρ σ hT₁ (mellinShift hρ σ T₂ u) hs2 with ⟨hs1, heq1⟩
  refine ⟨hs1, ?_⟩
  change T₁ (T₂ (mulRhoPow σ u hu)) = _
  rw [heq2, heq1]
  rfl

end MellinShift

/-! ### Section 3: Boundary Restriction and Mellin Normal Operators -/

section MellinNormalOp

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Smooth $\mathrm{b}$-differential operators preserve the ideal of smooth functions vanishing on
$\partial X$. -/
lemma restrictToBoundary_bSmoothDiffOp_eq_zero (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) :
    ∀ {k : ℕ} {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯},
      T ∈ bSmoothDiffOp ρ k →
      ∀ {f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯},
        restrictToBoundary f = 0 → restrictToBoundary (T f) = 0
  | 0, T, hT, f, hf => by
      let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      rcases bSmoothDiffOp_zero_iff.mp hT with ⟨g, rfl⟩
      rw [mulSmooth_apply, restrictToBoundary_mul, hf, mul_zero]
  | k + 1, T, hT, f, hf => by
      let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      refine bSmoothDiffOp_succ_induction
        (p := fun Q ↦ restrictToBoundary (Q f) = 0)
        (fun S hS ↦ restrictToBoundary_bSmoothDiffOp_eq_zero c hρ hS hf)
        (fun V hV S hS ↦ by
          change restrictToBoundary (V (S f)) = 0
          rw [← restrictBVectorField_restrictToBoundary c hρ V hV (S f),
            restrictToBoundary_bSmoothDiffOp_eq_zero c hρ hS hf, map_zero])
        (by simp)
        (fun P Q _ _ hP hQ ↦ by
          change restrictToBoundary (P f + Q f) = 0
          rw [restrictToBoundary_add, hP, hQ, add_zero])
        (fun a P _ hP ↦ by
          change restrictToBoundary (a • P f) = 0
          rw [restrictToBoundary_smul, hP, smul_zero])
        hT

/-- Restriction of a smooth $\mathrm{b}$-differential operator
$T \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ to the boundary $\partial X$. -/
def restrictSmoothDiffOp (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    (T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hT : T ∈ bSmoothDiffOp ρ k) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  { toFun := fun g ↦ restrictToBoundary (T (collarExtendBoundary c g))
    map_add' := fun g₁ g₂ ↦ by
      have h0 : restrictToBoundary (collarExtendBoundary c (g₁ + g₂) -
          (collarExtendBoundary c g₁ + collarExtendBoundary c g₂)) = 0 := by
        rw [restrictToBoundary_sub, restrictToBoundary_add,
          restrictToBoundary_collarExtendBoundary c hρ,
          restrictToBoundary_collarExtendBoundary c hρ,
          restrictToBoundary_collarExtendBoundary c hρ, sub_self]
      have hT0 := restrictToBoundary_bSmoothDiffOp_eq_zero c hρ hT h0
      rw [map_sub, map_add, restrictToBoundary_sub, restrictToBoundary_add] at hT0
      exact sub_eq_zero.mp hT0
    map_smul' := fun a g ↦ by
      have h0 : restrictToBoundary (collarExtendBoundary c (a • g) -
          a • collarExtendBoundary c g) = 0 := by
        rw [restrictToBoundary_sub, restrictToBoundary_smul,
          restrictToBoundary_collarExtendBoundary c hρ,
          restrictToBoundary_collarExtendBoundary c hρ, sub_self]
      have hT0 := restrictToBoundary_bSmoothDiffOp_eq_zero c hρ hT h0
      rw [map_sub, map_smul, restrictToBoundary_sub, restrictToBoundary_smul] at hT0
      exact sub_eq_zero.mp hT0 }

lemma restrictSmoothDiffOp_apply (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    (T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hT : T ∈ bSmoothDiffOp ρ k)
    (g : let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    restrictSmoothDiffOp c hρ T hT g = restrictToBoundary (T (collarExtendBoundary c g)) := rfl

lemma restrictSmoothDiffOp_restrictToBoundary (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {k : ℕ} {T : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : T ∈ bSmoothDiffOp ρ k) (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    restrictSmoothDiffOp c hρ T hT (restrictToBoundary f) = restrictToBoundary (T f) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h0 : restrictToBoundary (collarExtendBoundary c (restrictToBoundary f) - f) = 0 := by
    rw [restrictToBoundary_sub, restrictToBoundary_collarExtendBoundary c hρ, sub_self]
  have hT0 := restrictToBoundary_bSmoothDiffOp_eq_zero c hρ hT h0
  rw [map_sub, restrictToBoundary_sub] at hT0
  exact sub_eq_zero.mp hT0

/-- Canonical Mellin-reduced boundary normal family
$\widehat{N}_\sigma(A) \in \mathrm{End}_{\mathbb{C}}(C^\infty(\partial X; \mathbb{C}))$. -/
def mellinNormalOp (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) (σ : ℂ) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : Decidable (∃ k : ℕ, A ∈ bDiffOpSubmodule ρ k) := Classical.propDecidable _
  if h : ∃ k : ℕ, A ∈ bDiffOpSubmodule ρ k then
    restrictSmoothDiffOp c hρ (mellinShift hρ σ (extendToSmooth A))
      (mellinShift_mem_bSmoothDiffOp hρ σ (extendToSmooth_mem_bSmoothDiffOp hρ h.choose_spec))
  else 0

lemma mellinNormalOp_apply_of_mem (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (σ : ℂ)
    (g : let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    mellinNormalOp c hρ A σ g =
      restrictToBoundary (mellinShift hρ σ (extendToSmooth A) (collarExtendBoundary c g)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hex : ∃ j : ℕ, A ∈ bDiffOpSubmodule ρ j := ⟨k, hA⟩
  simp only [mellinNormalOp, hex, ↓reduceDIte]
  rfl

lemma mellinNormalOp_eq_zero_of_not_mem (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : ¬ ∃ k : ℕ, A ∈ bDiffOpSubmodule ρ k) (σ : ℂ) :
    mellinNormalOp c hρ A σ = 0 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  simp only [mellinNormalOp, hA, ↓reduceDIte]

lemma mellinNormalOp_zero (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ) :
    mellinNormalOp c hρ 0 σ = 0 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext g y
  rw [mellinNormalOp_apply_of_mem c hρ (Submodule.zero_mem (bDiffOpSubmodule ρ 0)) σ g]
  have hext :
      extendToSmooth (0 : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) = 0 :=
    extendToSmooth_eq_of_mem hρ (Submodule.zero_mem (bDiffOpSubmodule ρ 0))
      (Submodule.zero_mem _) fun _ ↦ rfl
  have hsh : mellinShift hρ σ (0 : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] _) = 0 :=
    mellinShift_eq_of_mem hρ σ (Submodule.zero_mem (bSmoothDiffOp ρ 0))
      (Submodule.zero_mem _) fun _ _ ↦ ⟨by simp, by ext z; simp⟩
  rw [hext, hsh]
  simp

lemma mellinNormalOp_id (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (σ : ℂ) :
    mellinNormalOp c hρ LinearMap.id σ = LinearMap.id := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext g y
  rw [mellinNormalOp_apply_of_mem c hρ (id_mem_bDiffOpSubmodule ρ) σ g,
    extendToSmooth_id hρ, mellinShift_id hρ σ, LinearMap.id_apply,
    restrictToBoundary_collarExtendBoundary c hρ g]
  rfl

lemma mellinNormalOp_mulOnVanishing (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (σ : ℂ)
    (g : let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    mellinNormalOp c hρ (mulOnVanishing ρ f) σ g y = f y.1 * g y := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  rw [mellinNormalOp_apply_of_mem c hρ (mulOnVanishing_mem_bDiffOpSubmodule ρ f) σ g,
    extendToSmooth_mulOnVanishing hρ f, mellinShift_mulSmooth hρ σ f, mulSmooth_apply,
    restrictToBoundary_mul, restrictToBoundary_collarExtendBoundary c hρ g]
  rfl

lemma mellinNormalOp_bVectorFieldOnVanishing (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) (σ : ℂ)
    (g : let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    mellinNormalOp c hρ (bVectorFieldOnVanishing ρ V hV) σ g =
      restrictBVectorField c hρ V g +
        (Complex.I * σ) • (restrictToBoundary (complexBCoeff V hV) * g) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  rw [mellinNormalOp_apply_of_mem c hρ (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) σ g,
    extendToSmooth_bVectorFieldOnVanishing hρ V hV, mellinShift_bVectorField hρ σ V hV]
  change restrictToBoundary
      (V (collarExtendBoundary c g) +
        (Complex.I * σ) • (complexBCoeff V hV * collarExtendBoundary c g)) = _
  rw [restrictToBoundary_add, restrictToBoundary_smul, restrictToBoundary_mul,
    ← restrictBVectorField_restrictToBoundary c hρ V hV (collarExtendBoundary c g),
    restrictToBoundary_collarExtendBoundary c hρ g]

lemma mellinNormalOp_add_of_mem (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (hB : B ∈ bDiffOpSubmodule ρ k) (σ : ℂ) :
    mellinNormalOp c hρ (A + B) σ = mellinNormalOp c hρ A σ + mellinNormalOp c hρ B σ := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext g y
  rw [mellinNormalOp_apply_of_mem c hρ (Submodule.add_mem _ hA hB) σ g,
    extendToSmooth_add hρ hA hB,
    mellinShift_add hρ σ (extendToSmooth_mem_bSmoothDiffOp hρ hA)
      (extendToSmooth_mem_bSmoothDiffOp hρ hB)]
  change restrictToBoundary
      (mellinShift hρ σ (extendToSmooth A) (collarExtendBoundary c g) +
        mellinShift hρ σ (extendToSmooth B) (collarExtendBoundary c g)) y = _
  rw [restrictToBoundary_add]
  simp only [LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply,
    mellinNormalOp_apply_of_mem c hρ hA σ g, mellinNormalOp_apply_of_mem c hρ hB σ g]

lemma mellinNormalOp_smul_of_mem (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    (a : ℂ) {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (σ : ℂ) :
    mellinNormalOp c hρ (a • A) σ = a • mellinNormalOp c hρ A σ := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext g y
  rw [mellinNormalOp_apply_of_mem c hρ (Submodule.smul_mem _ a hA) σ g,
    extendToSmooth_smul hρ a hA,
    mellinShift_smul hρ σ a (extendToSmooth_mem_bSmoothDiffOp hρ hA)]
  change restrictToBoundary
      (a • mellinShift hρ σ (extendToSmooth A) (collarExtendBoundary c g)) y = _
  rw [restrictToBoundary_smul]
  simp only [LinearMap.smul_apply, ContMDiffMap.complex_smul_apply,
    mellinNormalOp_apply_of_mem c hρ hA σ g]

lemma mellinNormalOp_comp_of_mem (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k₁ k₂ : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k₁) (hB : B ∈ bDiffOpSubmodule ρ k₂) (σ : ℂ) :
    mellinNormalOp c hρ (A.comp B) σ =
      (mellinNormalOp c hρ A σ).comp (mellinNormalOp c hρ B σ) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext g y
  have hTA := mellinShift_mem_bSmoothDiffOp hρ σ (extendToSmooth_mem_bSmoothDiffOp hρ hA)
  rw [mellinNormalOp_apply_of_mem c hρ (comp_mem_bDiffOpSubmodule ρ hA hB) σ g,
    extendToSmooth_comp hρ hA hB,
    mellinShift_comp hρ σ (extendToSmooth_mem_bSmoothDiffOp hρ hA)
      (extendToSmooth_mem_bSmoothDiffOp hρ hB),
    LinearMap.comp_apply, ← restrictSmoothDiffOp_restrictToBoundary c hρ hTA]
  simp only [LinearMap.comp_apply, restrictSmoothDiffOp_apply,
    mellinNormalOp_apply_of_mem c hρ hA σ, mellinNormalOp_apply_of_mem c hρ hB σ]

lemma mellinNormalOp_comp (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {m₁ m₂ : ℝ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m₁) (hB : B ∈ psiBOp ρ m₂) (σ : ℂ) :
    mellinNormalOp c hρ (A.comp B) σ =
      (mellinNormalOp c hρ A σ).comp (mellinNormalOp c hρ B σ) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  by_cases h1 : m₁ < 0
  · rw [psiBOp_of_neg h1, Submodule.mem_bot] at hA
    rw [hA, LinearMap.zero_comp, mellinNormalOp_zero c hρ σ, LinearMap.zero_comp]
  · by_cases h2 : m₂ < 0
    · rw [psiBOp_of_neg h2, Submodule.mem_bot] at hB
      rw [hB, LinearMap.comp_zero, mellinNormalOp_zero c hρ σ, LinearMap.comp_zero]
    · rw [psiBOp_of_nonneg (not_lt.mp h1)] at hA
      rw [psiBOp_of_nonneg (not_lt.mp h2)] at hB
      exact mellinNormalOp_comp_of_mem c hρ hA hB σ

end MellinNormalOp

/-! ### Section 4: Formal-Adjoint Conjugation Law on $\partial X$ -/

section MellinAdjoint

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Formal-adjoint pairing law between $\widehat{N}_{\overline{\sigma}}(A)$ and
$\widehat{N}_\sigma(A^*)$ on $C^\infty(\partial X; \mathbb{C})$. -/
lemma hasFormalAdjoint_mellinNormalOp_of_mem (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (hc : IsCollarProductMetric c (c.eps / 4)) :
    ∀ {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k → ∀ σ : ℂ,
      let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      HasFormalAdjoint bdryInner
        (mellinNormalOp c hρ A (starRingEnd ℂ σ))
        (mellinNormalOp c hρ (bFormalAdjoint hρ A) σ)
  | 0, A, hA, σ => by
      let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      dsimp only
      rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
      intro g h
      rw [bFormalAdjoint_mulOnVanishing hρ f]
      simp only [bdryInner_def]
      congr 1; ext y
      rw [mellinNormalOp_mulOnVanishing c hρ f (starRingEnd ℂ σ) h y,
        mellinNormalOp_mulOnVanishing c hρ (ContMDiffMap.conj f) σ g y]
      simp only [ContMDiffMap.conj_apply, star_mul', Complex.star_def, Complex.conj_conj]
      ring
  | k + 1, A, hA, σ => by
      let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      dsimp only
      refine bDiffOpSubmodule_succ_induction
        (p := fun Q ↦ HasFormalAdjoint bdryInner
          (mellinNormalOp c hρ Q (starRingEnd ℂ σ))
          (mellinNormalOp c hρ (bFormalAdjoint hρ Q) σ))
        (fun B hB ↦ hasFormalAdjoint_mellinNormalOp_of_mem c hρ hc hB σ)
        (fun V hV R hR ↦ by
          have hR_adj := hasFormalAdjoint_mellinNormalOp_of_mem c hρ hc hR σ
          have hV_adj : HasFormalAdjoint bdryInner
              (mellinNormalOp c hρ (bVectorFieldOnVanishing ρ V hV) (starRingEnd ℂ σ))
              (mellinNormalOp c hρ (bFormalAdjoint hρ (bVectorFieldOnVanishing ρ V hV)) σ) := by
            intro g h
            rw [bFormalAdjoint_bVectorFieldOnVanishing hρ V hV, bVectorFieldFormalAdjoint_def]
            have hconjV := isBVectorField_conjBVectorField hV
            have hmem1 := bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ (conjBVectorField V) hconjV
            have hmem2 := bDiffOpSubmodule_mono ρ (Nat.zero_le 1)
              (mulOnVanishing_mem_bDiffOpSubmodule ρ (ContMDiffMap.conj (complexBDiv V hV)))
            have hsub : mellinNormalOp c hρ
                (bVectorFieldOnVanishing ρ (conjBVectorField V) hconjV -
                  mulOnVanishing ρ (ContMDiffMap.conj (complexBDiv V hV))) σ =
                mellinNormalOp c hρ (bVectorFieldOnVanishing ρ (conjBVectorField V) hconjV) σ -
                  mellinNormalOp c hρ
                    (mulOnVanishing ρ (ContMDiffMap.conj (complexBDiv V hV))) σ := by
              rw [sub_eq_add_neg, mellinNormalOp_add_of_mem c hρ hmem1 (Submodule.neg_mem _ hmem2),
                show (-mulOnVanishing ρ (ContMDiffMap.conj (complexBDiv V hV))) =
                  (-1 : ℂ) • mulOnVanishing ρ (ContMDiffMap.conj (complexBDiv V hV)) by simp,
                mellinNormalOp_smul_of_mem c hρ (-1 : ℂ) hmem2, neg_one_smul, ← sub_eq_add_neg]
            rw [hsub, LinearMap.sub_apply, mellinNormalOp_bVectorFieldOnVanishing c hρ V hV,
              mellinNormalOp_bVectorFieldOnVanishing c hρ (conjBVectorField V) hconjV,
              complexBCoeff_conjBVectorField hρ V hV, restrictToBoundary_neg,
              restrictToBoundary_conj]
            have hmul_div :
                mellinNormalOp c hρ (mulOnVanishing ρ (ContMDiffMap.conj (complexBDiv V hV))) σ g =
                  ContMDiffMap.conj (restrictToBoundary (complexBDiv V hV)) * g := by
              ext y
              rw [mellinNormalOp_mulOnVanishing c hρ _ σ g y]
              simp
            rw [hmul_div, bdryInner_add_right hρ,
              bdryInner_restrictBVectorField_eq c hρ hc V hV g h,
              bdryInner_smul_right]
            have h1 : bdryInner g (restrictToBoundary (complexBCoeff V hV) * h) =
                bdryInner (ContMDiffMap.conj (restrictToBoundary (complexBCoeff V hV)) * g) h := by
              simp only [bdryInner_def]
              congr 1; ext y
              simp only [ContMDiffMap.coe_mul, ContMDiffMap.conj_apply, Pi.mul_apply, star_mul',
                Complex.star_def, Complex.conj_conj]
              ring
            rw [h1]
            have hcoeff : Complex.I * starRingEnd ℂ σ =
                starRingEnd ℂ (-(Complex.I * σ)) := by
              simp [map_mul, Complex.conj_I]
            rw [hcoeff, ← bdryInner_smul_left, ← bdryInner_add_left hρ]
            congr 1
            ext y
            simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
              ContMDiffMap.coe_mul, ContMDiffMap.complex_smul_apply, Pi.add_apply, Pi.sub_apply,
              Pi.neg_apply, Pi.mul_apply]
            ring
          rw [mellinNormalOp_comp_of_mem c hρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR,
            bFormalAdjoint_comp_of_mem_bDiffOpSubmodule hρ
              (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR,
            mellinNormalOp_comp_of_mem c hρ (bFormalAdjoint_mem_bDiffOpSubmodule hρ hR)
              (bFormalAdjoint_mem_bDiffOpSubmodule hρ
                (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV))]
          exact hasFormalAdjoint_comp hV_adj hR_adj)
        (by
          rw [map_zero, mellinNormalOp_zero c hρ, mellinNormalOp_zero c hρ]
          exact hasFormalAdjoint_zero bdryInner_smul_left bdryInner_smul_right)
        (fun P Q hP hQ pP pQ ↦ by
          rw [map_add, mellinNormalOp_add_of_mem c hρ hP hQ,
            mellinNormalOp_add_of_mem c hρ (bFormalAdjoint_mem_bDiffOpSubmodule hρ hP)
              (bFormalAdjoint_mem_bDiffOpSubmodule hρ hQ)]
          exact hasFormalAdjoint_add (bdryInner_add_left hρ) (bdryInner_add_right hρ) pP pQ)
        (fun a P hP pP ↦ by
          rw [map_smulₛₗ, mellinNormalOp_smul_of_mem c hρ a hP,
            mellinNormalOp_smul_of_mem c hρ (starRingEnd ℂ a)
              (bFormalAdjoint_mem_bDiffOpSubmodule hρ hP)]
          exact hasFormalAdjoint_smul bdryInner_smul_left bdryInner_smul_right a pP)
        hA

/-- Adjoint conjugation identity
$\widehat{N}_\sigma(A^*) = (\widehat{N}_{\overline{\sigma}}(A))^\dagger$ for all
$A \in \Psi_{\mathrm{b}}^m(X)$. -/
theorem mellinNormalOp_formalAdjoint (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (hc : IsCollarProductMetric c (c.eps / 4)) {m : ℝ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m) (σ : ℂ) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    mellinNormalOp c hρ (bFormalAdjoint hρ A) σ =
      bdryFormalAdjointOp hρ (mellinNormalOp c hρ A (starRingEnd ℂ σ)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  by_cases hm : m < 0
  · rw [psiBOp_of_neg hm, Submodule.mem_bot] at hA
    rw [hA, map_zero, mellinNormalOp_zero c hρ, mellinNormalOp_zero c hρ, map_zero]
  · rw [psiBOp_of_nonneg (not_lt.mp hm)] at hA
    exact (bdryFormalAdjointOp_eq_of_hasFormalAdjoint hρ
      (hasFormalAdjoint_mellinNormalOp_of_mem c hρ hc hA σ)).symm

end MellinAdjoint

end Microlocal
