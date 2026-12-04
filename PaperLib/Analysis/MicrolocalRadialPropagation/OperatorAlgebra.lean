module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BDivergence
public import PaperLib.Analysis.MicrolocalRadialPropagation.CosphereBundle

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt

/-!
# $\mathrm{b}$-Differential Operator Algebra: Filtration, Adjoints, and Microsupport

Constructs the algebraic and symbolic components of Melrose's small $\mathrm{b}$-calculus on a
compact smooth manifold with boundary $(X, \rho)$ equipped with a collar `c : RhoCollar ρ` and a
smooth Riemannian metric:

1. **Order filtration and commutators**: structural induction on `bDiffOpSubmodule ρ k`,
   commutator order gain $[A, B] \in \mathrm{Diff}_{\mathrm{b}}^{k_1 + k_2 - 1}(X)$, and the
   real-indexed operator filtration `psiBOp ρ m`.
2. **Sesquilinear formal adjoints**: a general construction `formalAdjointOfPairing` via subspace
   complements, instantiated to both `bFormalAdjoint` (for `bInner`) and `bdryFormalAdjointOp`
   (for `bdryInner`).
3. **Interior test functions, locality, and microsupport**: smooth interior bump functions in
   $\dot{C}^\infty(X; \mathbb{C})$, interior covector test functions, locality of
   $\mathrm{Diff}_{\mathrm{b}}^k(X)$, and `operatorMicrosupport` with submultiplicativity under
   composition.

## Main declarations

- `Microlocal.bDiffOpSubmodule_zero_iff`, `Microlocal.bDiffOpSubmodule_succ_induction`,
  `Microlocal.comm_mem_bDiffOpSubmodule`, `Microlocal.psiBOp`.
- `Microlocal.HasFormalAdjoint`, `Microlocal.formalAdjointOfPairing`,
  `Microlocal.bFormalAdjoint`, `Microlocal.bdryFormalAdjointOp`.
- `Microlocal.exists_interior_bump`, `Microlocal.exists_interior_covector_fun`,
  `Microlocal.operatorBaseSupport`, `Microlocal.operatorMicrosupport`,
  `Microlocal.operatorMicrosupport_comp_subset`.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: operator algebra, formal
  adjoints, microsupport, principal symbol calculus, and Poisson-bracket commutator law for
  `Microlocal.melrose_bCalculus_exists`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace Microlocal

universe u

/-! ### Section 1: Operator Filtration and Commutators -/

section OperatorFiltration

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Every order-$0$ $\mathrm{b}$-differential operator is multiplication by a smooth function. -/
lemma bDiffOpSubmodule_zero_iff
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ} :
    A ∈ bDiffOpSubmodule ρ 0 ↔
      ∃ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯, A = mulOnVanishing ρ f := by
  constructor
  · intro hA
    refine Submodule.span_induction
      (p := fun P _ ↦ ∃ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯, P = mulOnVanishing ρ f)
      ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨f, rfl⟩
      exact ⟨f, rfl⟩
    · exact ⟨0, by ext u x; simp⟩
    · rintro _ _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨f + g, by ext u x; simp⟩
    · rintro c _ _ ⟨f, rfl⟩
      exact ⟨c • f, by ext u x; simp⟩
  · rintro ⟨f, rfl⟩
    exact mulOnVanishing_mem_bDiffOpSubmodule ρ f

lemma bDiffOpSubmodule_succ_eq_span (k : ℕ) :
    bDiffOpSubmodule ρ (k + 1) =
      Submodule.span ℂ ((bDiffOpSubmodule ρ k : Set _) ∪
        {Q | ∃ (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
          (hV : IsBVectorField ρ V)
          (R : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
          R ∈ bDiffOpSubmodule ρ k ∧ Q = (bVectorFieldOnVanishing ρ V hV).comp R}) := by
  rw [Submodule.span_union, Submodule.span_eq]
  rfl

/-- Structural induction principle on `bDiffOpSubmodule ρ (k + 1)`. -/
lemma bDiffOpSubmodule_succ_induction {k : ℕ}
    {p : (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) → Prop}
    (h_lower : ∀ ⦃A⦄, A ∈ bDiffOpSubmodule ρ k → p A)
    (h_comp : ∀ (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
      (hV : IsBVectorField ρ V) ⦃R⦄, R ∈ bDiffOpSubmodule ρ k →
      p ((bVectorFieldOnVanishing ρ V hV).comp R))
    (h_zero : p 0)
    (h_add : ∀ ⦃A B⦄, A ∈ bDiffOpSubmodule ρ (k + 1) → B ∈ bDiffOpSubmodule ρ (k + 1) →
      p A → p B → p (A + B))
    (h_smul : ∀ (c : ℂ) ⦃A⦄, A ∈ bDiffOpSubmodule ρ (k + 1) → p A → p (c • A))
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ (k + 1)) : p A := by
  rw [bDiffOpSubmodule_succ_eq_span] at hA
  refine Submodule.span_induction (p := fun Q _ ↦ p Q) ?_ h_zero
    (fun A B hAm hBm h₁ h₂ ↦ h_add (by rwa [bDiffOpSubmodule_succ_eq_span])
      (by rwa [bDiffOpSubmodule_succ_eq_span]) h₁ h₂)
    (fun c A hAm h₁ ↦ h_smul c (by rwa [bDiffOpSubmodule_succ_eq_span]) h₁) hA
  rintro Q (hQk | ⟨V, hV, R, hR, rfl⟩)
  · exact h_lower hQk
  · exact h_comp V hV hR

/-- Commutator of two smooth $\mathrm{b}$-vector fields on $\dot{C}^\infty(X; \mathbb{C})$ equals
their Lie bracket. -/
lemma bVectorFieldOnVanishing_comm_bVectorFieldOnVanishing
    (V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W) :
    (bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
      (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV) =
      bVectorFieldOnVanishing ρ ⁅V, W⁆ (isBVectorField_lie hV hW) := by
  ext u x
  rfl

/-- Commutator of two smooth multipliers vanishes. -/
lemma mulOnVanishing_comm_mulOnVanishing
    (f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    (mulOnVanishing ρ f).comp (mulOnVanishing ρ g) -
      (mulOnVanishing ρ g).comp (mulOnVanishing ρ f) = 0 := by
  ext u x
  change f x * (g x * u.1 x) - g x * (f x * u.1 x) = 0
  ring

/-- Commutator Leibniz identity $[A_1 \circ A_2, B] = A_1 \circ [A_2, B] + [A_1, B] \circ A_2$. -/
lemma comm_comp_left {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A₁ A₂ B : E →ₗ[ℂ] E) :
    (A₁.comp A₂).comp B - B.comp (A₁.comp A₂) =
      A₁.comp (A₂.comp B - B.comp A₂) + (A₁.comp B - B.comp A₁).comp A₂ := by
  ext u
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
  abel

/-- Commutator Leibniz identity $[A, B_1 \circ B_2] = B_1 \circ [A, B_2] + [A, B_1] \circ B_2$. -/
lemma comm_comp_right {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A B₁ B₂ : E →ₗ[ℂ] E) :
    A.comp (B₁.comp B₂) - (B₁.comp B₂).comp A =
      B₁.comp (A.comp B₂ - B₂.comp A) + (A.comp B₁ - B₁.comp A).comp B₂ := by
  ext u
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
  abel

/-- Commutator of a smooth multiplier with an operator in $\mathrm{Diff}_{\mathrm{b}}^k(X)$ drops
order by $1$ (and vanishes for $k = 0$). -/
lemma mulOnVanishing_comm_mem_bDiffOpSubmodule
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∀ {k : ℕ} {B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      B ∈ bDiffOpSubmodule ρ k →
      (mulOnVanishing ρ f).comp B - B.comp (mulOnVanishing ρ f) ∈
        bDiffOpSubmodule ρ (k - 1) := by
  intro k
  induction k with
  | zero =>
    intro B hB
    rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
    rw [mulOnVanishing_comm_mulOnVanishing]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro B hB
    refine bDiffOpSubmodule_succ_induction
      (p := fun Q ↦ (mulOnVanishing ρ f).comp Q - Q.comp (mulOnVanishing ρ f) ∈
        bDiffOpSubmodule ρ k) ?_ ?_ ?_ ?_ ?_ hB
    · intro Q hQ
      exact bDiffOpSubmodule_mono ρ (Nat.sub_le k 1) (ih hQ)
    · intro V hV R hR
      rw [comm_comp_right]
      have hVR : (mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ V hV) -
          (bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f) =
          -mulOnVanishing ρ (V f) := by
        rw [← bVectorFieldOnVanishing_comm_mulOnVanishing ρ V hV f, neg_sub]
      have h2 : ((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ V hV) -
          (bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f)).comp R ∈
          bDiffOpSubmodule ρ k := by
        rw [hVR, LinearMap.neg_comp]
        exact Submodule.neg_mem _ (by
          simpa using comp_mem_bDiffOpSubmodule ρ (mulOnVanishing_mem_bDiffOpSubmodule ρ (V f)) hR)
      have h1 : (bVectorFieldOnVanishing ρ V hV).comp
          ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f)) ∈
          bDiffOpSubmodule ρ k := by
        cases k with
        | zero =>
          rcases bDiffOpSubmodule_zero_iff.mp hR with ⟨g, rfl⟩
          rw [mulOnVanishing_comm_mulOnVanishing, LinearMap.comp_zero]
          exact Submodule.zero_mem _
        | succ k' =>
          have hR' := ih hR
          simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR'
      exact Submodule.add_mem _ h1 h2
    · simp
    · intro A B _ _ h₁ h₂
      have heq : (mulOnVanishing ρ f).comp (A + B) - (A + B).comp (mulOnVanishing ρ f) =
          ((mulOnVanishing ρ f).comp A - A.comp (mulOnVanishing ρ f)) +
          ((mulOnVanishing ρ f).comp B - B.comp (mulOnVanishing ρ f)) := by
        ext u; simp; abel
      rw [heq]
      exact Submodule.add_mem _ h₁ h₂
    · intro c A _ h₁
      have heq : (mulOnVanishing ρ f).comp (c • A) - (c • A).comp (mulOnVanishing ρ f) =
          c • ((mulOnVanishing ρ f).comp A - A.comp (mulOnVanishing ρ f)) := by
        ext u; simp [smul_sub]
      rw [heq]
      exact Submodule.smul_mem _ c h₁

/-- Commutator of a smooth $\mathrm{b}$-vector field with an operator in
$\mathrm{Diff}_{\mathrm{b}}^k(X)$ stays in $\mathrm{Diff}_{\mathrm{b}}^k(X)$. -/
lemma bVectorField_comm_mem_bDiffOpSubmodule
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    ∀ {k : ℕ} {B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      B ∈ bDiffOpSubmodule ρ k →
      (bVectorFieldOnVanishing ρ V hV).comp B - B.comp (bVectorFieldOnVanishing ρ V hV) ∈
        bDiffOpSubmodule ρ k := by
  intro k
  induction k with
  | zero =>
    intro B hB
    rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
    rw [bVectorFieldOnVanishing_comm_mulOnVanishing]
    exact mulOnVanishing_mem_bDiffOpSubmodule ρ (V g)
  | succ k ih =>
    intro B hB
    refine bDiffOpSubmodule_succ_induction
      (p := fun Q ↦ (bVectorFieldOnVanishing ρ V hV).comp Q -
        Q.comp (bVectorFieldOnVanishing ρ V hV) ∈ bDiffOpSubmodule ρ (k + 1)) ?_ ?_ ?_ ?_ ?_ hB
    · intro Q hQ
      exact bDiffOpSubmodule_mono ρ (Nat.le_succ k) (ih hQ)
    · intro W hW R hR
      rw [comm_comp_right, bVectorFieldOnVanishing_comm_bVectorFieldOnVanishing]
      have h1 : (bVectorFieldOnVanishing ρ W hW).comp
          ((bVectorFieldOnVanishing ρ V hV).comp R - R.comp (bVectorFieldOnVanishing ρ V hV)) ∈
          bDiffOpSubmodule ρ (k + 1) := by
        simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ W hW) (ih hR)
      have h2 : (bVectorFieldOnVanishing ρ ⁅V, W⁆ (isBVectorField_lie hV hW)).comp R ∈
          bDiffOpSubmodule ρ (k + 1) := by
        simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ ⁅V, W⁆ (isBVectorField_lie hV hW)) hR
      exact Submodule.add_mem _ h1 h2
    · simp
    · intro A B _ _ h₁ h₂
      have heq : (bVectorFieldOnVanishing ρ V hV).comp (A + B) -
          (A + B).comp (bVectorFieldOnVanishing ρ V hV) =
          ((bVectorFieldOnVanishing ρ V hV).comp A - A.comp (bVectorFieldOnVanishing ρ V hV)) +
          ((bVectorFieldOnVanishing ρ V hV).comp B - B.comp (bVectorFieldOnVanishing ρ V hV)) := by
        ext u; simp; abel
      rw [heq]
      exact Submodule.add_mem _ h₁ h₂
    · intro c A _ h₁
      have heq : (bVectorFieldOnVanishing ρ V hV).comp (c • A) -
          (c • A).comp (bVectorFieldOnVanishing ρ V hV) =
          c • ((bVectorFieldOnVanishing ρ V hV).comp A -
            A.comp (bVectorFieldOnVanishing ρ V hV)) := by
        ext u; simp [smul_sub]
      rw [heq]
      exact Submodule.smul_mem _ c h₁

/-- Commutator order gain in $\mathrm{Diff}_{\mathrm{b}}^\bullet(X)$:
$[\mathrm{Diff}_{\mathrm{b}}^{k_1}(X), \mathrm{Diff}_{\mathrm{b}}^{k_2}(X)] \subseteq
\mathrm{Diff}_{\mathrm{b}}^{k_1 + k_2 - 1}(X)$. -/
theorem comm_mem_bDiffOpSubmodule :
    ∀ {k₁ k₂ : ℕ} {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k₁ → B ∈ bDiffOpSubmodule ρ k₂ →
      A.comp B - B.comp A ∈ bDiffOpSubmodule ρ (k₁ + k₂ - 1) := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ A B hA hB
    rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
    simpa using mulOnVanishing_comm_mem_bDiffOpSubmodule f hB
  | succ k₁ ih =>
    intro k₂ A B hA hB
    refine bDiffOpSubmodule_succ_induction
      (p := fun P ↦ P.comp B - B.comp P ∈ bDiffOpSubmodule ρ (k₁ + 1 + k₂ - 1))
      ?_ ?_ ?_ ?_ ?_ hA
    · intro P hP
      exact bDiffOpSubmodule_mono ρ (by omega) (ih hP hB)
    · intro V hV R hR
      rw [comm_comp_left]
      have h2 : ((bVectorFieldOnVanishing ρ V hV).comp B -
          B.comp (bVectorFieldOnVanishing ρ V hV)).comp R ∈
          bDiffOpSubmodule ρ (k₁ + 1 + k₂ - 1) := by
        have hstep := comp_mem_bDiffOpSubmodule ρ
          (bVectorField_comm_mem_bDiffOpSubmodule V hV hB) hR
        exact bDiffOpSubmodule_mono ρ (by omega) hstep
      have h1 : (bVectorFieldOnVanishing ρ V hV).comp (R.comp B - B.comp R) ∈
          bDiffOpSubmodule ρ (k₁ + 1 + k₂ - 1) := by
        by_cases h0 : k₁ + k₂ = 0
        · have hk1 : k₁ = 0 := by omega
          have hk2 : k₂ = 0 := by omega
          subst hk1; subst hk2
          rcases bDiffOpSubmodule_zero_iff.mp hR with ⟨f, rfl⟩
          rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
          rw [mulOnVanishing_comm_mulOnVanishing, LinearMap.comp_zero]
          exact Submodule.zero_mem _
        · have hstep := comp_mem_bDiffOpSubmodule ρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) (ih hR hB)
          exact bDiffOpSubmodule_mono ρ (by omega) hstep
      exact Submodule.add_mem _ h1 h2
    · simp
    · intro P₁ P₂ _ _ h₁ h₂
      have heq : (P₁ + P₂).comp B - B.comp (P₁ + P₂) =
          (P₁.comp B - B.comp P₁) + (P₂.comp B - B.comp P₂) := by
        ext u; simp; abel
      rw [heq]
      exact Submodule.add_mem _ h₁ h₂
    · intro c P _ h₁
      have heq : (c • P).comp B - B.comp (c • P) = c • (P.comp B - B.comp P) := by
        ext u; simp [smul_sub]
      rw [heq]
      exact Submodule.smul_mem _ c h₁

/-- Real-indexed operator filtration $\Psi_{\mathrm{b}}^m(X)$ realized by
$\mathrm{Diff}_{\mathrm{b}}^{\lfloor m \rfloor_+}(X)$ for $m \ge 0$ and $\bot$ for $m < 0$. -/
def psiBOp (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (m : ℝ) :
    Submodule ℂ (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :=
  if m < 0 then ⊥ else bDiffOpSubmodule ρ ⌊m⌋₊

@[simp]
lemma psiBOp_of_neg {m : ℝ} (hm : m < 0) : psiBOp ρ m = ⊥ := by
  simp [psiBOp, hm]

@[simp]
lemma psiBOp_of_nonneg {m : ℝ} (hm : 0 ≤ m) : psiBOp ρ m = bDiffOpSubmodule ρ ⌊m⌋₊ := by
  simp [psiBOp, not_lt.mpr hm]

lemma psiBOp_natCast (k : ℕ) : psiBOp ρ (k : ℝ) = bDiffOpSubmodule ρ k := by
  rw [psiBOp_of_nonneg (Nat.cast_nonneg k), Nat.floor_natCast]

lemma id_mem_psiBOp : LinearMap.id ∈ psiBOp ρ 0 := by
  simpa using id_mem_bDiffOpSubmodule ρ

lemma psiBOp_mono {m m' : ℝ} (h : m ≤ m') : psiBOp ρ m ≤ psiBOp ρ m' := by
  by_cases hm : m < 0
  · rw [psiBOp_of_neg hm]; exact bot_le
  · have hm0 : 0 ≤ m := not_lt.mp hm
    rw [psiBOp_of_nonneg hm0, psiBOp_of_nonneg (hm0.trans h)]
    exact bDiffOpSubmodule_mono ρ (Nat.floor_mono h)

lemma comp_mem_psiBOp {m₁ m₂ : ℝ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m₁) (hB : B ∈ psiBOp ρ m₂) :
    A.comp B ∈ psiBOp ρ (m₁ + m₂) := by
  by_cases h1 : m₁ < 0
  · rw [psiBOp_of_neg h1, Submodule.mem_bot] at hA
    rw [hA, LinearMap.zero_comp]; exact Submodule.zero_mem _
  · by_cases h2 : m₂ < 0
    · rw [psiBOp_of_neg h2, Submodule.mem_bot] at hB
      rw [hB, LinearMap.comp_zero]; exact Submodule.zero_mem _
    · have hm1 : 0 ≤ m₁ := not_lt.mp h1
      have hm2 : 0 ≤ m₂ := not_lt.mp h2
      rw [psiBOp_of_nonneg hm1] at hA
      rw [psiBOp_of_nonneg hm2] at hB
      rw [psiBOp_of_nonneg (add_nonneg hm1 hm2)]
      have hfl : ⌊m₁⌋₊ + ⌊m₂⌋₊ ≤ ⌊m₁ + m₂⌋₊ := Nat.le_floor (by
        push_cast; linarith [Nat.floor_le hm1, Nat.floor_le hm2])
      exact bDiffOpSubmodule_mono ρ hfl (comp_mem_bDiffOpSubmodule ρ hA hB)

lemma mulOnVanishing_mem_psiBOp (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    mulOnVanishing ρ f ∈ psiBOp ρ 0 := by
  simpa using mulOnVanishing_mem_bDiffOpSubmodule ρ f

lemma bVectorFieldOnVanishing_mem_psiBOp
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    bVectorFieldOnVanishing ρ V hV ∈ psiBOp ρ 1 := by
  simpa using bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV

theorem comm_mem_psiBOp {m₁ m₂ : ℝ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m₁) (hB : B ∈ psiBOp ρ m₂) :
    A.comp B - B.comp A ∈ psiBOp ρ (m₁ + m₂ - 1) := by
  by_cases h1 : m₁ < 0
  · rw [psiBOp_of_neg h1, Submodule.mem_bot] at hA
    rw [hA]; simp
  · by_cases h2 : m₂ < 0
    · rw [psiBOp_of_neg h2, Submodule.mem_bot] at hB
      rw [hB]; simp
    · have hm1 : 0 ≤ m₁ := not_lt.mp h1
      have hm2 : 0 ≤ m₂ := not_lt.mp h2
      rw [psiBOp_of_nonneg hm1] at hA
      rw [psiBOp_of_nonneg hm2] at hB
      by_cases h0 : ⌊m₁⌋₊ + ⌊m₂⌋₊ = 0
      · have hk1 : ⌊m₁⌋₊ = 0 := by omega
        have hk2 : ⌊m₂⌋₊ = 0 := by omega
        rw [hk1] at hA; rw [hk2] at hB
        rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
        rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
        rw [mulOnVanishing_comm_mulOnVanishing]
        exact Submodule.zero_mem _
      · have hpos : 1 ≤ ⌊m₁⌋₊ + ⌊m₂⌋₊ := Nat.pos_of_ne_zero h0
        have hle_sum : ((⌊m₁⌋₊ + ⌊m₂⌋₊ : ℕ) : ℝ) ≤ m₁ + m₂ := by
          push_cast
          exact add_le_add (Nat.floor_le hm1) (Nat.floor_le hm2)
        have hsub_nonneg : 0 ≤ m₁ + m₂ - 1 := by
          have : (1 : ℝ) ≤ ((⌊m₁⌋₊ + ⌊m₂⌋₊ : ℕ) : ℝ) := by exact_mod_cast hpos
          linarith
        have hle_floor : ⌊m₁⌋₊ + ⌊m₂⌋₊ - 1 ≤ ⌊m₁ + m₂ - 1⌋₊ := by
          rw [Nat.le_floor_iff hsub_nonneg]
          rw [Nat.cast_sub hpos]
          push_cast
          linarith [Nat.floor_le hm1, Nat.floor_le hm2]
        rw [psiBOp_of_nonneg hsub_nonneg]
        exact bDiffOpSubmodule_mono ρ hle_floor (comm_mem_bDiffOpSubmodule hA hB)

end OperatorFiltration

/-! ### Section 2: Abstract and Geometric Formal Adjoints -/

section AbstractAdjoint

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Predicate asserting that `B` is the formal adjoint of `A` with respect to a sesquilinear
pairing `ip : E → E → ℂ`. -/
def HasFormalAdjoint (ip : E → E → ℂ) (A B : E →ₗ[ℂ] E) : Prop :=
  ∀ u v : E, ip u (A v) = ip (B u) v

lemma hasFormalAdjoint_unique {ip : E → E → ℂ}
    (haddL : ∀ u₁ u₂ v, ip (u₁ + u₂) v = ip u₁ v + ip u₂ v)
    (hsmulL : ∀ c u v, ip (c • u) v = starRingEnd ℂ c * ip u v)
    (hnondeg : ∀ u, ip u u = 0 → u = 0)
    {A B₁ B₂ : E →ₗ[ℂ] E} (h₁ : HasFormalAdjoint ip A B₁) (h₂ : HasFormalAdjoint ip A B₂) :
    B₁ = B₂ := by
  ext u
  have hsub : ∀ w v, ip (w - v) (w - v) = ip w (w - v) - ip v (w - v) := fun w v ↦ by
    rw [sub_eq_add_neg, haddL, show -v = (-1 : ℂ) • v by simp, hsmulL]
    simp [sub_eq_add_neg]
  have h0 : ip (B₁ u - B₂ u) (B₁ u - B₂ u) = 0 := by
    rw [hsub, ← h₁ u (B₁ u - B₂ u), ← h₂ u (B₁ u - B₂ u), sub_self]
  exact sub_eq_zero.mp (hnondeg _ h0)

lemma hasFormalAdjoint_zero {ip : E → E → ℂ}
    (hsmulL : ∀ c u v, ip (c • u) v = starRingEnd ℂ c * ip u v)
    (hsmulR : ∀ c u v, ip u (c • v) = c * ip u v) :
    HasFormalAdjoint ip (0 : E →ₗ[ℂ] E) 0 := fun u v ↦ by
  have hL : ip (0 : E) v = 0 := by simpa using hsmulL 0 0 v
  have hR : ip u (0 : E) = 0 := by simpa using hsmulR 0 u 0
  simp [hL, hR]

lemma hasFormalAdjoint_id (ip : E → E → ℂ) :
    HasFormalAdjoint ip (LinearMap.id : E →ₗ[ℂ] E) LinearMap.id :=
  fun _ _ ↦ rfl

lemma hasFormalAdjoint_add {ip : E → E → ℂ}
    (haddL : ∀ u₁ u₂ v, ip (u₁ + u₂) v = ip u₁ v + ip u₂ v)
    (haddR : ∀ u v₁ v₂, ip u (v₁ + v₂) = ip u v₁ + ip u v₂)
    {A₁ A₂ B₁ B₂ : E →ₗ[ℂ] E}
    (h₁ : HasFormalAdjoint ip A₁ B₁) (h₂ : HasFormalAdjoint ip A₂ B₂) :
    HasFormalAdjoint ip (A₁ + A₂) (B₁ + B₂) := fun u v ↦ by
  simp only [LinearMap.add_apply, haddR, haddL, h₁ u v, h₂ u v]

lemma hasFormalAdjoint_smul {ip : E → E → ℂ}
    (hsmulL : ∀ c u v, ip (c • u) v = starRingEnd ℂ c * ip u v)
    (hsmulR : ∀ c u v, ip u (c • v) = c * ip u v)
    (c : ℂ) {A B : E →ₗ[ℂ] E} (h : HasFormalAdjoint ip A B) :
    HasFormalAdjoint ip (c • A) ((starRingEnd ℂ c) • B) := fun u v ↦ by
  simp only [LinearMap.smul_apply, hsmulR, hsmulL, RingHomCompTriple.comp_apply, RingHom.id_apply,
    h u v]

lemma hasFormalAdjoint_comp {ip : E → E → ℂ}
    {A₁ A₂ B₁ B₂ : E →ₗ[ℂ] E}
    (h₁ : HasFormalAdjoint ip A₁ B₁) (h₂ : HasFormalAdjoint ip A₂ B₂) :
    HasFormalAdjoint ip (A₁.comp A₂) (B₂.comp B₁) := fun u v ↦ by
  rw [LinearMap.comp_apply, h₁, h₂, LinearMap.comp_apply]

/-- The $\mathbb{C}$-submodule of endomorphisms admitting a formal adjoint for `ip`. -/
def hasFormalAdjointSubmodule (ip : E → E → ℂ)
    (haddL : ∀ u₁ u₂ v, ip (u₁ + u₂) v = ip u₁ v + ip u₂ v)
    (haddR : ∀ u v₁ v₂, ip u (v₁ + v₂) = ip u v₁ + ip u v₂)
    (hsmulL : ∀ c u v, ip (c • u) v = starRingEnd ℂ c * ip u v)
    (hsmulR : ∀ c u v, ip u (c • v) = c * ip u v) :
    Submodule ℂ (E →ₗ[ℂ] E) where
  carrier := {A | ∃ B, HasFormalAdjoint ip A B}
  zero_mem' := ⟨0, hasFormalAdjoint_zero hsmulL hsmulR⟩
  add_mem' := fun ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ ↦ ⟨B₁ + B₂, hasFormalAdjoint_add haddL haddR h₁ h₂⟩
  smul_mem' := fun c _ ⟨B, h⟩ ↦ ⟨(starRingEnd ℂ c) • B, hasFormalAdjoint_smul hsmulL hsmulR c h⟩

/-- Conjugate-linear formal adjoint extension to all of `E →ₗ[ℂ] E` via a subspace complement to
`hasFormalAdjointSubmodule ip`. -/
def formalAdjointOfPairing (ip : E → E → ℂ)
    (haddL : ∀ u₁ u₂ v, ip (u₁ + u₂) v = ip u₁ v + ip u₂ v)
    (haddR : ∀ u v₁ v₂, ip u (v₁ + v₂) = ip u v₁ + ip u v₂)
    (hsmulL : ∀ c u v, ip (c • u) v = starRingEnd ℂ c * ip u v)
    (hsmulR : ∀ c u v, ip u (c • v) = c * ip u v)
    (hnondeg : ∀ u, ip u u = 0 → u = 0) :
    (E →ₗ[ℂ] E) →ₛₗ[starRingEnd ℂ] (E →ₗ[ℂ] E) :=
  let S := hasFormalAdjointSubmodule ip haddL haddR hsmulL hsmulR
  let Q := (Submodule.exists_isCompl S).choose
  let hQ : IsCompl S Q := (Submodule.exists_isCompl S).choose_spec
  let adjSub : S →ₛₗ[starRingEnd ℂ] (E →ₗ[ℂ] E) :=
    { toFun := fun A ↦ A.2.choose
      map_add' := fun A₁ A₂ ↦ hasFormalAdjoint_unique haddL hsmulL hnondeg (A₁ + A₂).2.choose_spec
        (hasFormalAdjoint_add haddL haddR A₁.2.choose_spec A₂.2.choose_spec)
      map_smul' := fun c A ↦ hasFormalAdjoint_unique haddL hsmulL hnondeg (c • A).2.choose_spec
        (hasFormalAdjoint_smul hsmulL hsmulR c A.2.choose_spec) }
  adjSub.comp (S.projectionOnto Q hQ)

/-- Whenever `B` is the formal adjoint of `A` for `ip`, `formalAdjointOfPairing` returns `B`. -/
lemma formalAdjointOfPairing_eq_of_hasFormalAdjoint {ip : E → E → ℂ}
    {haddL : ∀ u₁ u₂ v, ip (u₁ + u₂) v = ip u₁ v + ip u₂ v}
    {haddR : ∀ u v₁ v₂, ip u (v₁ + v₂) = ip u v₁ + ip u v₂}
    {hsmulL : ∀ c u v, ip (c • u) v = starRingEnd ℂ c * ip u v}
    {hsmulR : ∀ c u v, ip u (c • v) = c * ip u v}
    {hnondeg : ∀ u, ip u u = 0 → u = 0}
    {A B : E →ₗ[ℂ] E} (h : HasFormalAdjoint ip A B) :
    formalAdjointOfPairing ip haddL haddR hsmulL hsmulR hnondeg A = B := by
  let S := hasFormalAdjointSubmodule ip haddL haddR hsmulL hsmulR
  let Q := (Submodule.exists_isCompl S).choose
  let hQ : IsCompl S Q := (Submodule.exists_isCompl S).choose_spec
  have hmem : A ∈ S := ⟨B, h⟩
  have hproj : S.projectionOnto Q hQ A = ⟨A, hmem⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨A, hmem⟩
  change ((S.projectionOnto Q hQ A).2.choose) = B
  rw [hproj]
  exact hasFormalAdjoint_unique haddL hsmulL hnondeg hmem.choose_spec h

end AbstractAdjoint

section GeometricAdjoint

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Conjugate-linear formal adjoint on endomorphisms of $\dot{C}^\infty(X; \mathbb{C})$ with
respect to `bInner`. -/
def bFormalAdjoint (hρ : IsSmoothBoundaryDefFun ρ) :
    (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) →ₛₗ[starRingEnd ℂ]
      (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :=
  formalAdjointOfPairing (bInner hρ)
    (bInner_add_left hρ) (bInner_add_right hρ)
    (bInner_smul_left hρ) (bInner_smul_right hρ)
    (fun _ hu ↦ eq_zero_of_bInner_self_eq_zero hρ hu)

lemma bFormalAdjoint_eq_of_hasFormalAdjoint (hρ : IsSmoothBoundaryDefFun ρ)
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (h : HasFormalAdjoint (bInner hρ) A B) :
    bFormalAdjoint hρ A = B :=
  formalAdjointOfPairing_eq_of_hasFormalAdjoint h

lemma bFormalAdjoint_id (hρ : IsSmoothBoundaryDefFun ρ) :
    bFormalAdjoint hρ LinearMap.id = LinearMap.id :=
  bFormalAdjoint_eq_of_hasFormalAdjoint hρ (hasFormalAdjoint_id _)

lemma bFormalAdjoint_mulOnVanishing (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bFormalAdjoint hρ (mulOnVanishing ρ f) = mulOnVanishing ρ (ContMDiffMap.conj f) :=
  bFormalAdjoint_eq_of_hasFormalAdjoint hρ (fun u v ↦ bInner_mulOnVanishing_right hρ f u v)

section SmoothMetricAdjoint

variable [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
  (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]

lemma bFormalAdjoint_bVectorFieldOnVanishing (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    bFormalAdjoint hρ (bVectorFieldOnVanishing ρ V hV) = bVectorFieldFormalAdjoint V hV :=
  bFormalAdjoint_eq_of_hasFormalAdjoint hρ (fun u v ↦ bInner_bVectorField_eq hρ V hV u v)

/-- Every operator in $\mathrm{Diff}_{\mathrm{b}}^k(X)$ admits a formal adjoint in
$\mathrm{Diff}_{\mathrm{b}}^k(X)$. -/
lemma exists_hasFormalAdjoint_mem_bDiffOpSubmodule (hρ : IsSmoothBoundaryDefFun ρ) :
    ∀ {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k →
      ∃ B ∈ bDiffOpSubmodule ρ k, HasFormalAdjoint (bInner hρ) A B := by
  intro k
  induction k with
  | zero =>
    intro A hA
    rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
    exact ⟨mulOnVanishing ρ (ContMDiffMap.conj f), mulOnVanishing_mem_bDiffOpSubmodule ρ _,
      fun u v ↦ bInner_mulOnVanishing_right hρ f u v⟩
  | succ k ih =>
    intro A hA
    refine bDiffOpSubmodule_succ_induction
      (p := fun P ↦ ∃ B ∈ bDiffOpSubmodule ρ (k + 1), HasFormalAdjoint (bInner hρ) P B)
      ?_ ?_ ?_ ?_ ?_ hA
    · intro P hP
      rcases ih hP with ⟨B, hB, hAdj⟩
      exact ⟨B, bDiffOpSubmodule_mono ρ (Nat.le_succ k) hB, hAdj⟩
    · intro V hV R hR
      rcases ih hR with ⟨R', hR', hAdjR⟩
      refine ⟨R'.comp (bVectorFieldFormalAdjoint V hV), ?_,
        hasFormalAdjoint_comp (fun u v ↦ bInner_bVectorField_eq hρ V hV u v) hAdjR⟩
      exact comp_mem_bDiffOpSubmodule ρ hR' (bVectorFieldFormalAdjoint_mem_bDiffOpSubmodule V hV)
    · exact ⟨0, Submodule.zero_mem _,
        hasFormalAdjoint_zero (bInner_smul_left hρ) (bInner_smul_right hρ)⟩
    · rintro _ _ _ _ ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩
      exact ⟨B₁ + B₂, Submodule.add_mem _ hB₁ hB₂,
        hasFormalAdjoint_add (bInner_add_left hρ) (bInner_add_right hρ) h₁ h₂⟩
    · rintro c _ _ ⟨B, hB, h⟩
      exact ⟨(starRingEnd ℂ c) • B, Submodule.smul_mem _ _ hB,
        hasFormalAdjoint_smul (bInner_smul_left hρ) (bInner_smul_right hρ) c h⟩

lemma hasFormalAdjoint_bFormalAdjoint (hρ : IsSmoothBoundaryDefFun ρ)
    {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    HasFormalAdjoint (bInner hρ) A (bFormalAdjoint hρ A) := by
  rcases exists_hasFormalAdjoint_mem_bDiffOpSubmodule hρ hA with ⟨B, _, hAdj⟩
  rwa [bFormalAdjoint_eq_of_hasFormalAdjoint hρ hAdj]

lemma bFormalAdjoint_mem_bDiffOpSubmodule (hρ : IsSmoothBoundaryDefFun ρ)
    {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    bFormalAdjoint hρ A ∈ bDiffOpSubmodule ρ k := by
  rcases exists_hasFormalAdjoint_mem_bDiffOpSubmodule hρ hA with ⟨B, hB, hAdj⟩
  rwa [bFormalAdjoint_eq_of_hasFormalAdjoint hρ hAdj]

lemma bFormalAdjoint_mem_psiBOp (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m) :
    bFormalAdjoint hρ A ∈ psiBOp ρ m := by
  by_cases hm : m < 0
  · rw [psiBOp_of_neg hm, Submodule.mem_bot] at hA
    rw [hA, map_zero]; exact Submodule.zero_mem _
  · have hm0 : 0 ≤ m := not_lt.mp hm
    rw [psiBOp_of_nonneg hm0] at hA ⊢
    exact bFormalAdjoint_mem_bDiffOpSubmodule hρ hA

lemma bFormalAdjoint_comp_of_mem_bDiffOpSubmodule (hρ : IsSmoothBoundaryDefFun ρ)
    {k₁ k₂ : ℕ} {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k₁) (hB : B ∈ bDiffOpSubmodule ρ k₂) :
    bFormalAdjoint hρ (A.comp B) = (bFormalAdjoint hρ B).comp (bFormalAdjoint hρ A) :=
  bFormalAdjoint_eq_of_hasFormalAdjoint hρ
    (hasFormalAdjoint_comp (hasFormalAdjoint_bFormalAdjoint hρ hA)
      (hasFormalAdjoint_bFormalAdjoint hρ hB))

end SmoothMetricAdjoint

end GeometricAdjoint

section BoundaryAdjoint

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [SecondCountableTopology X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Conjugate-linear formal adjoint on endomorphisms of $C^\infty(\partial X; \mathbb{C})$ with
respect to `bdryInner`. -/
def bdryFormalAdjointOp (hρ : IsSmoothBoundaryDefFun ρ) :
    (C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) →ₛₗ[starRingEnd ℂ]
    (C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :=
  formalAdjointOfPairing bdryInner
    (bdryInner_add_left hρ) (bdryInner_add_right hρ)
    bdryInner_smul_left bdryInner_smul_right
    (fun _ hg ↦ eq_zero_of_bdryInner_self_eq_zero hρ hg)

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma bdryFormalAdjointOp_eq_of_hasFormalAdjoint (hρ : IsSmoothBoundaryDefFun ρ)
    {T S : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯}
    (h : HasFormalAdjoint bdryInner T S) :
    bdryFormalAdjointOp hρ T = S :=
  formalAdjointOfPairing_eq_of_hasFormalAdjoint h

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma bdryFormalAdjointOp_id (hρ : IsSmoothBoundaryDefFun ρ) :
    bdryFormalAdjointOp hρ LinearMap.id = LinearMap.id :=
  bdryFormalAdjointOp_eq_of_hasFormalAdjoint hρ (hasFormalAdjoint_id _)

end BoundaryAdjoint

/-! ### Section 3: Interior Test Functions, Locality, and Operator Microsupport -/

section LocalityAndSupport

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- A smooth function whose support is compact and contained in `{x | 0 < ρ x}` lies in
`vanishingToInfiniteOrder ρ`. -/
lemma mem_vanishingToInfiniteOrder_of_tsupport_subset_pos
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hsupp : tsupport (f : X → ℂ) ⊆ {x : X | 0 < ρ x}) :
    f ∈ vanishingToInfiniteOrder ρ := by
  intro k
  let g : X → ℂ := fun x ↦ if 0 < ρ x then f x * ((ρ x : ℂ) ^ k)⁻¹ else 0
  have hg_cd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞ g := by
    intro x
    by_cases hx : 0 < ρ x
    · have hopen : IsOpen {y : X | 0 < ρ y} := isOpen_lt continuous_const ρ.contMDiff.continuous
      have hev : g =ᶠ[𝓝 x] fun y ↦ f y * ((ρ y : ℂ) ^ k)⁻¹ :=
        Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ by
          have hy' : 0 < ρ y := hy
          simp [g, hy']
      have hden_ne : (ρ x : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hx.ne')
      have hden_cd : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞ (fun y ↦ (ρ y : ℂ) ^ k) x :=
        ((Complex.ofRealCLM.contDiff.contMDiff.comp ρ.contMDiff).pow k) x
      have hinv_cd : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞ (fun y ↦ ((ρ y : ℂ) ^ k)⁻¹) x :=
        (contDiffAt_inv (𝕜 := ℝ) hden_ne).contMDiffAt.comp x hden_cd
      exact ((f.contMDiff x).mul hinv_cd).congr_of_eventuallyEq hev
    · have hxnot : x ∉ tsupport (f : X → ℂ) := fun hm ↦ hx (hsupp hm)
      have hev : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxnot] with y hy
        change (if 0 < ρ y then f y * ((ρ y : ℂ) ^ k)⁻¹ else 0) = 0
        have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy
        split_ifs <;> simp [hfy]
      exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  let gMap : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨g, hg_cd⟩
  refine ⟨gMap, ?_⟩
  ext x
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_pow, Pi.pow_apply,
    ContMDiffMap.ofReal_apply]
  change f x = (ρ x : ℂ) ^ k * g x
  by_cases hx : 0 < ρ x
  · simp only [g, hx, ↓reduceIte]
    have hne : (ρ x : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hx.ne')
    field_simp [hne]
  · have hxnot : x ∉ tsupport (f : X → ℂ) := fun hm ↦ hx (hsupp hm)
    simp [g, hx, image_eq_zero_of_notMem_tsupport hxnot]

/-- Smooth interior bump function in $\dot{C}^\infty(X; \mathbb{C})$ equal to $1$ near an interior
point $x_0$ and supported inside a prescribed open neighborhood $U \cap \{0 < \rho\}$. -/
lemma exists_interior_bump (hρ : IsSmoothBoundaryDefFun ρ) (x₀ : X) (hpos : 0 < ρ x₀)
    {U : Set X} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ u : vanishingToInfiniteOrder ρ,
      (u.1 : X → ℂ) =ᶠ[𝓝 x₀] (fun _ ↦ (1 : ℂ)) ∧
      tsupport (u.1 : X → ℂ) ⊆ U ∩ {x : X | 0 < ρ x} := by
  classical
  let e := extChartAt (𝓡∂ (n + 1)) x₀
  have hsrc : x₀ ∈ e.source := mem_extChartAt_source (I := 𝓡∂ (n + 1)) x₀
  have hz₀ : e x₀ ∈ e.target := e.map_source hsrc
  have hnhds : e.target ∈ 𝓝 (e x₀) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₀ hsrc ((hρ.pos_iff_isInteriorPoint _).mp hpos)
  have hsymm_cont : ContinuousAt e.symm (e x₀) :=
    (continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) x₀ _ hz₀).continuousAt hnhds
  let W : Set X := U ∩ {x : X | 0 < ρ x} ∩ e.source
  have hW_open : IsOpen W :=
    (hU.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)).inter
      (isOpen_extChartAt_source (I := 𝓡∂ (n + 1)) x₀)
  have hW_mem : W ∈ 𝓝 (e.symm (e x₀)) := by
    rw [e.left_inv hsrc]
    exact hW_open.mem_nhds ⟨⟨hx₀, hpos⟩, hsrc⟩
  have hpre : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e x₀) :=
    Filter.inter_mem hnhds (hsymm_cont.preimage_mem_nhds hW_mem)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let R : ℝ := r / 2
  have hR_pos : 0 < R := half_pos hr_pos
  have hcb_sub : Metric.closedBall (e x₀) R ⊆ e.target ∩ e.symm ⁻¹' W :=
    (Metric.closedBall_subset_ball (by dsimp only [R]; linarith)).trans hr_sub
  let b : ContDiffBump (e x₀) := ⟨R / 2, R, half_pos hR_pos, by linarith⟩
  let K : Set X := e.symm '' Metric.closedBall (e x₀) R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (e x₀) R).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) x₀).mono (hcb_sub.trans inter_subset_left))
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_sub_W : K ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hcb_sub hz).2
  let χ : X → ℝ := fun x ↦ if x ∈ e.source then b (e x) else 0
  have hχ_zero_outside : ∀ x ∉ K, χ x = 0 := by
    intro x hx
    by_cases hxsrc : x ∈ e.source
    · simp only [χ, hxsrc, ↓reduceIte]
      by_contra hne
      have hball : e x ∈ Metric.ball (e x₀) R := by
        simpa [b, ContDiffBump.support_eq] using Function.mem_support.mpr hne
      exact hx ⟨e x, Metric.ball_subset_closedBall hball, e.left_inv hxsrc⟩
    · simp [χ, hxsrc]
  have hχ_cd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ χ := by
    intro x
    by_cases hx : x ∈ e.source
    · have hev : χ =ᶠ[𝓝 x] fun y ↦ b (e y) :=
        Filter.eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hx) fun y hy ↦ by
          have hy' : y ∈ e.source := hy
          simp [χ, hy']
      have he_cd : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) ∞ e x :=
        contMDiffAt_extChartAt' (by simpa [e, extChartAt_source] using hx)
      exact (b.contDiff.contMDiff.contMDiffAt.comp x he_cd).congr_of_eventuallyEq hev
    · have hxK : x ∉ K := fun h ↦ hx (hK_sub_W h).2
      have hev : χ =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hxK)
          fun y hy ↦ hχ_zero_outside y hy
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  let χMap : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ := ⟨χ, hχ_cd⟩
  let f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.ofReal χMap
  have hf_apply : ∀ z : X, f z = (χ z : ℂ) := fun z ↦ ContMDiffMap.ofReal_apply χMap z
  have hsupp_K : tsupport (f : X → ℂ) ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK_closed
    by_contra hxK
    exact hx (by rw [hf_apply, hχ_zero_outside x hxK, Complex.ofReal_zero])
  have hsupp : tsupport (f : X → ℂ) ⊆ U ∩ {x : X | 0 < ρ x} :=
    hsupp_K.trans (hK_sub_W.trans inter_subset_left)
  have hf_van : f ∈ vanishingToInfiniteOrder ρ :=
    mem_vanishingToInfiniteOrder_of_tsupport_subset_pos f (hsupp.trans inter_subset_right)
  refine ⟨⟨f, hf_van⟩, ?_, hsupp⟩
  have he_cont : ContinuousAt e x₀ := continuousAt_extChartAt (I := 𝓡∂ (n + 1)) x₀
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hsrc,
    he_cont.preimage_mem_nhds b.eventuallyEq_one] with y hy hb1
  have hy' : y ∈ e.source := hy
  have hb1' : b (e y) = 1 := hb1
  rw [hf_apply]
  simp [χ, hy', hb1']

/-- Real derivation vanishes at any point where the input function vanishes in a neighborhood. -/
lemma realDerivation_eq_zero_of_eventuallyEq_zero
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    {f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} {x : X} (hf : (f : X → ℝ) =ᶠ[𝓝 x] 0) :
    δ f x = 0 := by
  rw [← mvfderiv_realDerivationVectorField]
  have h0 : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ) f x 0 :=
    (hasMFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hf
  change mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) f x (realDerivationVectorField δ x) = 0
  rw [h0.mfderiv]
  rfl

/-- Complex derivation vanishes at any point where the input function vanishes in a neighborhood. -/
lemma complexDerivation_eq_zero_of_eventuallyEq_zero
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯} {x : X} (hf : (f : X → ℂ) =ᶠ[𝓝 x] 0) :
    V f x = 0 := by
  have hdec : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := by
    apply Derivation.ext_re_im <;> simp
  have hre : (f.re : X → ℝ) =ᶠ[𝓝 x] 0 := hf.mono fun y hy ↦ by simp [hy]
  have him : (f.im : X → ℝ) =ᶠ[𝓝 x] 0 := hf.mono fun y hy ↦ by simp [hy]
  rw [hdec]
  simp only [add_apply, smul_apply, ContMDiffMap.coe_add,
    ContMDiffMap.complex_smul_apply, Pi.add_apply, Derivation.complexify_apply,
    ContMDiffMap.ofReal_apply, realDerivation_eq_zero_of_eventuallyEq_zero V.re hre,
    realDerivation_eq_zero_of_eventuallyEq_zero V.re him,
    realDerivation_eq_zero_of_eventuallyEq_zero V.im hre,
    realDerivation_eq_zero_of_eventuallyEq_zero V.im him]
  simp

/-- Locality of $\mathrm{Diff}_{\mathrm{b}}^k(X)$: if $u$ vanishes on an open set $U$, then
$A u$ also vanishes on $U$. -/
theorem bDiffOpSubmodule_eq_zero_on_open {U : Set X} (hU : IsOpen U) :
    ∀ {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k →
      ∀ u : vanishingToInfiniteOrder ρ, (∀ y ∈ U, u.1 y = 0) → ∀ y ∈ U, (A u).1 y = 0 := by
  intro k
  induction k with
  | zero =>
    intro A hA u hu y hy
    rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
    change f y * u.1 y = 0
    rw [hu y hy, mul_zero]
  | succ k ih =>
    intro A hA
    refine bDiffOpSubmodule_succ_induction
      (p := fun P ↦ ∀ u : vanishingToInfiniteOrder ρ,
        (∀ y ∈ U, u.1 y = 0) → ∀ y ∈ U, (P u).1 y = 0) ?_ ?_ ?_ ?_ ?_ hA
    · intro P hP; exact ih hP
    · intro V hV R hR u hu y hy
      have hRu : ((R u).1 : X → ℂ) =ᶠ[𝓝 y] 0 :=
        Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ ih hR u hu z hz
      exact complexDerivation_eq_zero_of_eventuallyEq_zero V hRu
    · intro u _ y _; rfl
    · intro P₁ P₂ _ _ h₁ h₂ u hu y hy
      change (P₁ u).1 y + (P₂ u).1 y = 0
      rw [h₁ u hu y hy, h₂ u hu y hy, add_zero]
    · intro c P _ h₁ u hu y hy
      simp [h₁ u hu y hy]

/-- Base support $\overline{\{x \in X \mid \exists u \in \dot{C}^\infty(X),\, (Au)(x) \ne 0\}}$
of an operator on $\dot{C}^\infty(X; \mathbb{C})$. -/
def operatorBaseSupport (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) : Set X :=
  closure {x : X | ∃ u : vanishingToInfiniteOrder ρ, (A u).1 x ≠ 0}

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma isClosed_operatorBaseSupport
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    IsClosed (operatorBaseSupport ρ A) :=
  isClosed_closure

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma operatorBaseSupport_eq_empty_iff
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ} :
    operatorBaseSupport ρ A = ∅ ↔ A = 0 := by
  constructor
  · intro hempty
    ext u x
    by_contra hne
    have hx : x ∈ operatorBaseSupport ρ A := subset_closure ⟨u, hne⟩
    rw [hempty] at hx
    exact hx
  · rintro rfl
    simp [operatorBaseSupport]

lemma operatorBaseSupport_comp_subset {m₁ : ℝ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m₁) :
    operatorBaseSupport ρ (A.comp B) ⊆ operatorBaseSupport ρ A ∩ operatorBaseSupport ρ B := by
  refine subset_inter ?_ ?_
  · refine closure_mono ?_
    rintro x ⟨u, hu⟩
    exact ⟨B u, hu⟩
  · refine closure_minimal ?_ (isClosed_operatorBaseSupport B)
    rintro x ⟨u, hu⟩
    by_contra hx
    let U : Set X := (operatorBaseSupport ρ B)ᶜ
    have hU : IsOpen U := (isClosed_operatorBaseSupport B).isOpen_compl
    have hBu : ∀ y ∈ U, (B u).1 y = 0 := fun y hy ↦ by
      by_contra hne
      exact hy (subset_closure ⟨u, hne⟩)
    by_cases hm : m₁ < 0
    · rw [psiBOp_of_neg hm, Submodule.mem_bot] at hA
      rw [hA] at hu; exact hu rfl
    · rw [psiBOp_of_nonneg (not_lt.mp hm)] at hA
      exact hu (bDiffOpSubmodule_eq_zero_on_open hU hA (B u) hBu x hx)

lemma operatorBaseSupport_mulOnVanishing (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    operatorBaseSupport ρ (mulOnVanishing ρ f) = tsupport (f : X → ℂ) := by
  apply Subset.antisymm
  · refine closure_mono ?_
    rintro x ⟨u, hu⟩
    exact left_ne_zero_of_mul hu
  · refine closure_minimal ?_ (isClosed_operatorBaseSupport _)
    intro x hfx
    rw [operatorBaseSupport, mem_closure_iff]
    intro V hV hxV
    let W : Set X := V ∩ {y : X | f y ≠ 0}
    have hW_open : IsOpen W := hV.inter (isOpen_ne_fun f.contMDiff.continuous continuous_const)
    have hW_ne : W.Nonempty := ⟨x, hxV, hfx⟩
    let _ : MeasurableSpace (Euc n) := borel _
    have _ : BorelSpace (Euc n) := ⟨rfl⟩
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hdense : Dense ((𝓡∂ (n + 1)).boundary X)ᶜ :=
      (TauCeti.isNullSet_boundary (I := 𝓡∂ (n + 1)) (M := X)).dense_compl
    obtain ⟨y, hyW, hy_int⟩ := hdense.inter_open_nonempty W hW_open hW_ne
    have hypos : 0 < ρ y := (hρ.pos_iff_isInteriorPoint y).mpr
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint y).mpr hy_int)
    obtain ⟨u, hu1, _⟩ := exists_interior_bump hρ y hypos isOpen_univ trivial
    refine ⟨y, hyW.1, u, ?_⟩
    change f y * u.1 y ≠ 0
    rw [hu1.self_of_nhds, mul_one]
    exact hyW.2

/-- Real smooth test function on $X$ whose differential composed with `bMap c q.proj` realizes the
unit covector $q \in {}^{\mathrm{b}}S^* X$ at an interior point $q.\mathrm{proj}$. -/
lemma exists_interior_covector_fun
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (c : RhoCollar ρ) (q : UnitTangentBundle n X) (hpos : 0 < ρ q.proj) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯,
      ∀ w : TangentSpace (𝓡∂ (n + 1)) q.proj,
        mvfderiv (𝓡∂ (n + 1)) f q.proj (bMap c q.proj w) = ⟪q.toTangent.2, w⟫_ℝ := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := 𝓡∂ (n + 1)) q.proj
  let ξLin : Euc n →ₗ[ℝ] ℝ := ((innerSL ℝ q.toTangent.2).comp (bMapInv c q.proj)).toLinearMap
  let ξ : Euc n →L[ℝ] ℝ := ξLin.toContinuousLinearMap
  let f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ := ⟨fun x ↦ ξ (F x), ξ.contDiff.contMDiff.comp F.contMDiff⟩
  refine ⟨f, fun w ↦ ?_⟩
  have hF_d : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) F q.proj
      (ContinuousLinearMap.id ℝ (Euc n)) := by
    have he_d : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) (extChartAt (𝓡∂ (n + 1)) q.proj) q.proj
        (ContinuousLinearMap.id ℝ (Euc n)) := by
      have h1 := (mdifferentiableAt_extChartAt (I := 𝓡∂ (n + 1))
        (mem_chart_source (EuclideanHalfSpace (n + 1)) q.proj)).hasMFDerivAt
      rwa [mfderiv_extChartAt_self] at h1
    exact he_d.congr_of_eventuallyEq hF
  have hf_d := (ξ.hasFDerivAt.hasMFDerivAt).comp q.proj hF_d
  change mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) (⇑ξ ∘ ⇑F) q.proj (bMap c q.proj w) = ⟪q.toTangent.2, w⟫_ℝ
  rw [hf_d.mfderiv]
  change ⟪q.toTangent.2, bMapInv c q.proj (bMap c q.proj w)⟫_ℝ = ⟪q.toTangent.2, w⟫_ℝ
  have hinv := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) q.proj →L[ℝ]
      TangentSpace (𝓡∂ (n + 1)) q.proj ↦ L w) (bMapInv_comp_bMap c hpos)
  exact congrArg (fun v ↦ ⟪q.toTangent.2, v⟫_ℝ) hinv

section PhaseMicrosupport

variable [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]

omit [T2Space X] in
/-- Two continuous complex functions on `UnitTangentBundle n X` agreeing over `{0 < ρ}` coincide
everywhere. -/
lemma eq_of_eq_on_interior_phase (hρ : IsSmoothBoundaryDefFun ρ)
    {s₁ s₂ : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯}
    (heq : ∀ q : UnitTangentBundle n X, 0 < ρ q.proj → s₁ q = s₂ q) :
    s₁ = s₂ := by
  ext q
  have hdense := UnitTangentBundle.dense_baseProj_preimage_interior (n := n) (X := X)
  have hfun : (s₁ : UnitTangentBundle n X → ℂ) = s₂ :=
    s₁.contMDiff.continuous.ext_on hdense s₂.contMDiff.continuous fun p hp ↦ heq p <|
      (hρ.pos_iff_isInteriorPoint p.proj).mpr
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p.proj).mpr hp)
  exact congrFun hfun q

/-- Operator $\mathrm{b}$-microsupport $\mathrm{WF}_{\mathrm{b}}'(A) =
\pi_{\mathrm{b}}^{-1}(\mathrm{operatorBaseSupport}\,A) \subseteq {}^{\mathrm{b}}S^* X$. -/
def operatorMicrosupport (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    Set (UnitTangentBundle n X) :=
  UnitTangentBundle.baseProj ⁻¹' operatorBaseSupport ρ A

omit [T2Space X] in
@[simp]
lemma mem_operatorMicrosupport_iff
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {q : UnitTangentBundle n X} :
    q ∈ operatorMicrosupport ρ A ↔ q.proj ∈ operatorBaseSupport ρ A :=
  Iff.rfl

lemma operatorMicrosupport_comp_subset {m₁ : ℝ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m₁) :
    operatorMicrosupport ρ (A.comp B) ⊆
      operatorMicrosupport ρ A ∩ operatorMicrosupport ρ B :=
  preimage_mono (operatorBaseSupport_comp_subset hA)

end PhaseMicrosupport

end LocalityAndSupport

end Microlocal
