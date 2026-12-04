module

public import PaperLib.Analysis.FreeBoundary.AnnularDomain
public import PaperLib.Analysis.PDE.C1BoundaryGradient
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Annular Harmonic Boundary Value Problems and Kohn–Vogelius Energy

Boundary value problems, uniqueness, and Kohn–Vogelius energy functional for harmonic functions
on annular domains `D \ closure ω` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), proved under standard
Lean axioms:

1. **Annular Dirichlet problem** (`EllipticPDE.IsAnnularDirichletSol`): harmonicity on
   `D \ closure ω`, continuous gradient up to `closure (D \ closure ω)`, homogeneous Dirichlet
   condition `u = 0` on `frontier ω`, and inhomogeneous Dirichlet condition `u = f` on
   `frontier D`, together with uniqueness (`EllipticPDE.unique_of_isAnnularDirichletSol`) on `C¹`
   annular domains via the weak maximum principle.
2. **Annular mixed Dirichlet–Neumann problem** (`EllipticPDE.IsAnnularMixedNeumannSol`):
   harmonicity on `D \ closure ω`, continuous gradient up to `closure (D \ closure ω)`,
   `u = 0` on `frontier ω`, and outward normal derivative `⟪grad_u x, ν_D x⟫_ℝ = g x` on
   `frontier D`.
3. **Kohn–Vogelius energy** (`EllipticPDE.kohnVogeliusEnergy`): the squared `L²` gradient gap
   `∫ x in Ω, ‖grad_uD x - grad_uN x‖ ^ 2`, non-negativity, and characterization of vanishing
   energy (`EllipticPDE.kohnVogeliusEnergy_eq_zero_iff_eqOn_closure`) on connected `C¹` annular
   domains.
4. **Explicit radial witness and counterexample**: concentric-ball 2D radial logarithmic potential
   (`EllipticPDE.exists_annular_dirichlet_and_mixedNeumann_2D`) and non-solution witness for the
   constant function `1` (`EllipticPDE.not_isAnnularDirichletSol_one`).

## Axioms

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Annular Dirichlet boundary value problem -/

section AnnularDirichlet

/-- Predicate stating that `(u, grad_u)` solves the annular Dirichlet problem on `D \ closure ω`
with homogeneous condition `u = 0` on `frontier ω` and data `u = f` on `frontier D`. -/
def IsAnnularDirichletSol {n : ℕ} (hn : 0 < n)
    (D ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  let _ := hn
  HarmonicOnNhd u (D \ closure ω) ∧
  HasContinuousGradOnClosure (D \ closure ω) u grad_u ∧
  (∀ x ∈ frontier ω, u x = 0) ∧
  (∀ x ∈ frontier D, u x = f x)

/-- Unfolding equality for `EllipticPDE.IsAnnularDirichletSol`. -/
theorem isAnnularDirichletSol_def {n : ℕ} (hn : 0 < n)
    (D ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsAnnularDirichletSol hn D ω f u grad_u =
      (HarmonicOnNhd u (D \ closure ω) ∧
      HasContinuousGradOnClosure (D \ closure ω) u grad_u ∧
      (∀ x ∈ frontier ω, u x = 0) ∧
      (∀ x ∈ frontier D, u x = f x)) := by
  rw [IsAnnularDirichletSol]

/-- Logical equivalence characterization of `EllipticPDE.IsAnnularDirichletSol`. -/
@[simp]
theorem isAnnularDirichletSol_iff {n : ℕ} (hn : 0 < n)
    (D ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsAnnularDirichletSol hn D ω f u grad_u ↔
      HarmonicOnNhd u (D \ closure ω) ∧
      HasContinuousGradOnClosure (D \ closure ω) u grad_u ∧
      (∀ x ∈ frontier ω, u x = 0) ∧
      (∀ x ∈ frontier D, u x = f x) := by
  rw [IsAnnularDirichletSol]

section DirichletProjections

variable {n : ℕ} {hn : 0 < n} {D ω : Set (EuclideanSpace ℝ (Fin n))}
  {f u : EuclideanSpace ℝ (Fin n) → ℝ}
  {grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Harmonicity projection of `IsAnnularDirichletSol`. -/
theorem IsAnnularDirichletSol.harmonicOnNhd
    (h : IsAnnularDirichletSol hn D ω f u grad_u) :
    HarmonicOnNhd u (D \ closure ω) :=
  (isAnnularDirichletSol_iff hn D ω f u grad_u).1 h |>.1

/-- Continuous-gradient-on-closure projection of `IsAnnularDirichletSol`. -/
theorem IsAnnularDirichletSol.hasContinuousGradOnClosure
    (h : IsAnnularDirichletSol hn D ω f u grad_u) :
    HasContinuousGradOnClosure (D \ closure ω) u grad_u :=
  (isAnnularDirichletSol_iff hn D ω f u grad_u).1 h |>.2.1

/-- Inner homogeneous Dirichlet condition `u = 0` on `frontier ω`. -/
theorem IsAnnularDirichletSol.eq_zero_on_frontier_inner
    (h : IsAnnularDirichletSol hn D ω f u grad_u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier ω) :
    u x = 0 :=
  (isAnnularDirichletSol_iff hn D ω f u grad_u).1 h |>.2.2.1 x hx

/-- Outer Dirichlet condition `u = f` on `frontier D`. -/
theorem IsAnnularDirichletSol.eq_on_frontier_outer
    (h : IsAnnularDirichletSol hn D ω f u grad_u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier D) :
    u x = f x :=
  (isAnnularDirichletSol_iff hn D ω f u grad_u).1 h |>.2.2.2 x hx

end DirichletProjections

private theorem interior_closure_sdiff_closure_subset {n : ℕ} {hn : 0 < n}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC1Domain hn D) (hω : IsOpen ω) :
    interior (closure (D \ closure ω)) ⊆ D \ closure ω := by
  intro x hx
  have hxD : x ∈ D := by
    rw [← hD.interior_closure_eq]
    exact interior_mono (closure_mono Set.sdiff_subset) hx
  have hsub_compl : closure (D \ closure ω) ⊆ ωᶜ :=
    closure_minimal (fun _ hy hωy ↦ hy.2 (subset_closure hωy)) hω.isClosed_compl
  refine ⟨hxD, fun hcl ↦ ?_⟩
  obtain ⟨y, hy_int, hy_ω⟩ :=
    _root_.mem_closure_iff.mp hcl (interior (closure (D \ closure ω))) isOpen_interior hx
  exact hsub_compl (interior_subset hy_int) hy_ω

private theorem frontier_closure_sdiff_closure_subset {n : ℕ}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) :
    frontier (closure (D \ closure ω)) ⊆ frontier (D \ closure ω) := by
  have hopen : IsOpen (D \ closure ω) := hD.sdiff isClosed_closure
  intro x hx
  rw [frontier, closure_closure] at hx
  rw [frontier, hopen.interior_eq]
  exact ⟨hx.1, fun hxΩ ↦ hx.2 (interior_maximal subset_closure hopen hxΩ)⟩

/-- Uniqueness for the annular Dirichlet problem: on nested `C¹` domains `closure ω ⊆ D`, any two
solutions with the same outer Dirichlet data `f` agree together with their continuous gradients on
all of `closure (D \ closure ω)`. -/
theorem unique_of_isAnnularDirichletSol {n : ℕ} {hn : 0 < n}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsC1Domain hn D) (hω : IsC1Domain hn ω) (hsub : closure ω ⊆ D)
    {f u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_u₁ grad_u₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : IsAnnularDirichletSol hn D ω f u₁ grad_u₁)
    (h₂ : IsAnnularDirichletSol hn D ω f u₂ grad_u₂) :
    (∀ x ∈ closure (D \ closure ω), u₁ x = u₂ x) ∧
    (∀ x ∈ closure (D \ closure ω), grad_u₁ x = grad_u₂ x) := by
  set Ω := D \ closure ω
  have hΩ_open : IsOpen Ω := hD.isOpen.sdiff isClosed_closure
  have hΩ_comp : IsCompact (closure Ω) :=
    (hD.isBounded.subset Set.sdiff_subset).isCompact_closure
  set w : EuclideanSpace ℝ (Fin n) → ℝ := u₁ - u₂
  have hw_harm : HarmonicOnNhd w Ω := h₁.harmonicOnNhd.sub h₂.harmonicOnNhd
  have hw_cont : ContinuousOn w (closure Ω) :=
    h₁.hasContinuousGradOnClosure.continuousOn_val.sub
      h₂.hasContinuousGradOnClosure.continuousOn_val
  have hw_cd : ∀ ⦃x⦄, x ∈ interior (closure Ω) → ContDiffAt ℝ 2 w x := fun x hx ↦
    (hw_harm x (interior_closure_sdiff_closure_subset hD hω.isOpen hx)).1
  have hw_lap : ∀ ⦃x⦄, x ∈ interior (closure Ω) → Δ w x = 0 := fun x hx ↦
    (hw_harm x (interior_closure_sdiff_closure_subset hD hω.isOpen hx)).2.self_of_nhds
  have hw_fr : ∀ ⦃x⦄, x ∈ frontier (closure Ω) → w x = 0 := by
    intro x hx
    have hxΩ : x ∈ frontier Ω := frontier_closure_sdiff_closure_subset hD.isOpen hx
    have hfr_eq : frontier Ω = frontier D ∪ frontier ω := by
      dsimp only [Ω]
      rw [← FreeBoundary.annularRegion_def D ω]
      exact FreeBoundary.frontier_annularRegion_eq hD.isOpen hω.isOpen hsub hω.interior_closure_eq
    rw [hfr_eq] at hxΩ
    rcases hxΩ with hxD | hxω
    · simp [w, h₁.eq_on_frontier_outer hxD, h₂.eq_on_frontier_outer hxD]
    · simp [w, h₁.eq_zero_on_frontier_inner hxω, h₂.eq_zero_on_frontier_inner hxω]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (fun _ ↦ 1), 0, fun h ↦ by
      have h0 := congrArg (fun v ↦ v ⟨0, hn⟩) h
      simp at h0⟩⟩
  have hu_eq : ∀ x ∈ closure Ω, u₁ x = u₂ x := by
    intro x hx
    have hle : w x ≤ 0 := TauCeti.le_of_laplacian_nonneg_le_frontier hΩ_comp hw_cont hw_cd
      (fun y hy ↦ (hw_lap hy).ge) (fun y hy ↦ (hw_fr hy).le) hx
    have hge : 0 ≤ w x := TauCeti.ge_of_laplacian_nonpos_ge_frontier hΩ_comp hw_cont hw_cd
      (fun y hy ↦ (hw_lap hy).le) (fun y hy ↦ (hw_fr hy).ge) hx
    exact sub_eq_zero.mp (le_antisymm hle hge)
  have hgrad_open : ∀ x ∈ Ω, grad_u₁ x = grad_u₂ x := by
    intro x hx
    have hev : u₁ =ᶠ[𝓝 x] u₂ :=
      Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ hu_eq y (subset_closure hy)
    have hfderiv : fderiv ℝ u₁ x = fderiv ℝ u₂ x := hev.fderiv_eq
    have hgrad : ∇ u₁ x = ∇ u₂ x := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [toDual_gradient, toDual_gradient, hfderiv]
    rw [← h₁.hasContinuousGradOnClosure.gradient_eq hx,
      ← h₂.hasContinuousGradOnClosure.gradient_eq hx, hgrad]
  refine ⟨hu_eq, fun x hx ↦ ?_⟩
  exact Set.EqOn.of_subset_closure hgrad_open
    h₁.hasContinuousGradOnClosure.continuousOn_grad
    h₂.hasContinuousGradOnClosure.continuousOn_grad subset_closure le_rfl hx

end AnnularDirichlet

/-! ### Section 2: Annular mixed Dirichlet–Neumann boundary value problem -/

section AnnularMixedNeumann

/-- Predicate stating that `(u, grad_u)` solves the annular mixed Dirichlet–Neumann problem on
`D \ closure ω` with homogeneous Dirichlet condition `u = 0` on `frontier ω` and outward Neumann
flux `⟪grad_u x, c1OutwardNormal hn D x⟫_ℝ = g x` on `frontier D`. -/
def IsAnnularMixedNeumannSol {n : ℕ} (hn : 0 < n)
    (D ω : Set (EuclideanSpace ℝ (Fin n))) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  HarmonicOnNhd u (D \ closure ω) ∧
  HasContinuousGradOnClosure (D \ closure ω) u grad_u ∧
  (∀ x ∈ frontier ω, u x = 0) ∧
  (∀ x ∈ frontier D, ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn D x⟫_ℝ = g x)

/-- Unfolding equality for `EllipticPDE.IsAnnularMixedNeumannSol`. -/
theorem isAnnularMixedNeumannSol_def {n : ℕ} (hn : 0 < n)
    (D ω : Set (EuclideanSpace ℝ (Fin n))) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsAnnularMixedNeumannSol hn D ω g u grad_u =
      (HarmonicOnNhd u (D \ closure ω) ∧
      HasContinuousGradOnClosure (D \ closure ω) u grad_u ∧
      (∀ x ∈ frontier ω, u x = 0) ∧
      (∀ x ∈ frontier D, ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn D x⟫_ℝ = g x)) := by
  rw [IsAnnularMixedNeumannSol]

/-- Logical equivalence characterization of `EllipticPDE.IsAnnularMixedNeumannSol`. -/
@[simp]
theorem isAnnularMixedNeumannSol_iff {n : ℕ} (hn : 0 < n)
    (D ω : Set (EuclideanSpace ℝ (Fin n))) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsAnnularMixedNeumannSol hn D ω g u grad_u ↔
      HarmonicOnNhd u (D \ closure ω) ∧
      HasContinuousGradOnClosure (D \ closure ω) u grad_u ∧
      (∀ x ∈ frontier ω, u x = 0) ∧
      (∀ x ∈ frontier D, ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn D x⟫_ℝ = g x) := by
  rw [IsAnnularMixedNeumannSol]

section MixedNeumannProjections

variable {n : ℕ} {hn : 0 < n} {D ω : Set (EuclideanSpace ℝ (Fin n))}
  {g u : EuclideanSpace ℝ (Fin n) → ℝ}
  {grad_u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Harmonicity projection of `IsAnnularMixedNeumannSol`. -/
theorem IsAnnularMixedNeumannSol.harmonicOnNhd
    (h : IsAnnularMixedNeumannSol hn D ω g u grad_u) :
    HarmonicOnNhd u (D \ closure ω) :=
  (isAnnularMixedNeumannSol_iff hn D ω g u grad_u).1 h |>.1

/-- Continuous-gradient-on-closure projection of `IsAnnularMixedNeumannSol`. -/
theorem IsAnnularMixedNeumannSol.hasContinuousGradOnClosure
    (h : IsAnnularMixedNeumannSol hn D ω g u grad_u) :
    HasContinuousGradOnClosure (D \ closure ω) u grad_u :=
  (isAnnularMixedNeumannSol_iff hn D ω g u grad_u).1 h |>.2.1

/-- Inner homogeneous Dirichlet condition `u = 0` on `frontier ω`. -/
theorem IsAnnularMixedNeumannSol.eq_zero_on_frontier_inner
    (h : IsAnnularMixedNeumannSol hn D ω g u grad_u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier ω) :
    u x = 0 :=
  (isAnnularMixedNeumannSol_iff hn D ω g u grad_u).1 h |>.2.2.1 x hx

/-- Outer Neumann condition `⟪grad_u x, c1OutwardNormal hn D x⟫_ℝ = g x` on `frontier D`. -/
theorem IsAnnularMixedNeumannSol.normalDeriv_eq_on_frontier_outer
    (h : IsAnnularMixedNeumannSol hn D ω g u grad_u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier D) :
    ⟪grad_u x, TauCeti.PDE.c1OutwardNormal hn D x⟫_ℝ = g x :=
  (isAnnularMixedNeumannSol_iff hn D ω g u grad_u).1 h |>.2.2.2 x hx

end MixedNeumannProjections

end AnnularMixedNeumann

/-! ### Section 3: Kohn–Vogelius energy functional -/

section KohnVogelius

/-- The Kohn–Vogelius energy functional `∫ x in Ω, ‖grad_uD x - grad_uN x‖ ^ 2` measuring the
squared `L²` discrepancy between the gradients of the Dirichlet and Neumann state variables on
`Ω`. -/
def kohnVogeliusEnergy {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (grad_uD grad_uN : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x in Ω, ‖grad_uD x - grad_uN x‖ ^ 2

/-- Unfolding equality for `EllipticPDE.kohnVogeliusEnergy`. -/
theorem kohnVogeliusEnergy_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (grad_uD grad_uN : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    kohnVogeliusEnergy Ω grad_uD grad_uN = ∫ x in Ω, ‖grad_uD x - grad_uN x‖ ^ 2 := by
  rw [kohnVogeliusEnergy]

/-- Simplification lemma for `EllipticPDE.kohnVogeliusEnergy`. -/
@[simp]
theorem kohnVogeliusEnergy_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (grad_uD grad_uN : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    kohnVogeliusEnergy Ω grad_uD grad_uN = ∫ x in Ω, ‖grad_uD x - grad_uN x‖ ^ 2 := by
  rw [kohnVogeliusEnergy]

/-- Non-negativity of the Kohn–Vogelius energy functional. -/
theorem kohnVogeliusEnergy_nonneg {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (grad_uD grad_uN : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ kohnVogeliusEnergy Ω grad_uD grad_uN := by
  rw [kohnVogeliusEnergy_apply]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private theorem nonempty_frontier_of_isC1Domain {n : ℕ} {hn : 0 < n}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : IsC1Domain hn ω) :
    (frontier ω).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcl_eq : closure ω = ω := by
    rw [closure_eq_interior_union_frontier, hω.isOpen.interior_eq, hempty, union_empty]
  have hclopen : IsClopen ω := ⟨by rw [← closure_eq_iff_isClosed]; exact hcl_eq, hω.isOpen⟩
  rcases isClopen_iff.mp hclopen with h0 | huniv
  · exact hω.nonempty.ne_empty h0
  · exact TauCeti.PDE.not_isC1Domain_univ hn (huniv ▸ hω)

private theorem eqOn_open_of_ae_eq_zero_of_continuousOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_nonneg : ∀ x ∈ Ω, 0 ≤ φ x) (hφ_ae : φ =ᵐ[volume.restrict Ω] 0) :
    ∀ x ∈ Ω, φ x = 0 := by
  change ∀ᵐ x ∂volume.restrict Ω, φ x = 0 at hφ_ae
  rw [ae_restrict_iff' hΩ.measurableSet] at hφ_ae
  intro x hx
  by_contra hne
  have hpos : 0 < φ x := lt_of_le_of_ne (hφ_nonneg x hx) (Ne.symm hne)
  have hcontAt : ContinuousAt φ x :=
    hφ_cont.continuousAt (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
  have hnhds : Ω ∩ {y | 0 < φ y} ∈ 𝓝 x :=
    Filter.inter_mem (hΩ.mem_nhds hx) (hcontAt.eventually (isOpen_Ioi.mem_nhds hpos))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hsub_null : Metric.ball x r ⊆ {y | ¬ (y ∈ Ω → φ y = 0)} := fun y hy h_imp ↦
    ne_of_gt (hball hy).2 (h_imp (hball hy).1)
  have hvol_zero : volume (Metric.ball x r) = 0 := measure_mono_null hsub_null hφ_ae
  exact (Metric.measure_ball_pos volume x hr).ne' hvol_zero

private theorem locally_const_on_open_of_grad_eq_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_diff : ∀ x ∈ Ω, DifferentiableAt ℝ w x)
    (hw_grad : ∀ x ∈ Ω, ∇ w x = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    ∃ r > 0, Metric.ball y r ⊆ Ω ∩ {z | w z = w y} := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ y hy
  refine ⟨r, hr, fun z hz ↦ ⟨hball hz, ?_⟩⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • (z - y)
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball y r := by
    intro t ht
    refine (convex_ball y r).segment_subset (Metric.mem_ball_self hr) hz
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
    dsimp [γ]
    module
  have hint : ∫ _ in (0 : ℝ)..(1 : ℝ), (0 : ℝ) = (w ∘ γ) 1 - (w ∘ γ) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w ∘ γ) (fun t ht ↦ ?_)
      intervalIntegrable_const
    rw [uIcc_of_le zero_le_one] at ht
    have hγt : γ t ∈ Ω := hball (hγ_ball t ht)
    have hline : HasDerivAt γ (z - y) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (z - y)).const_add y
    refine ((hw_diff _ hγt).hasFDerivAt.comp_hasDerivAt t hline).congr_deriv ?_
    rw [← inner_gradient_left, hw_grad _ hγt, inner_zero_left]
  simp only [Function.comp_apply, intervalIntegral.integral_zero, γ, one_smul, add_sub_cancel,
    zero_smul, add_zero] at hint
  exact sub_eq_zero.mp hint.symm

private theorem const_on_preconnected_of_grad_eq_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hpre : IsPreconnected Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_diff : ∀ x ∈ Ω, DifferentiableAt ℝ w x)
    (hw_grad : ∀ x ∈ Ω, ∇ w x = 0)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Ω) :
    ∀ z ∈ Ω, w z = w y₀ := by
  let U₁ : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ {z | w z = w y₀}
  let U₂ : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ {z | w z ≠ w y₀}
  have hU₁ : IsOpen U₁ := by
    rw [Metric.isOpen_iff]
    intro y hy
    obtain ⟨r, hr, hball⟩ := locally_const_on_open_of_grad_eq_zero hΩ hw_diff hw_grad hy.1
    exact ⟨r, hr, fun z hz ↦ ⟨(hball hz).1, (hball hz).2.trans hy.2⟩⟩
  have hU₂ : IsOpen U₂ := by
    rw [Metric.isOpen_iff]
    intro y hy
    obtain ⟨r, hr, hball⟩ := locally_const_on_open_of_grad_eq_zero hΩ hw_diff hw_grad hy.1
    refine ⟨r, hr, fun z hz ↦ ⟨(hball hz).1, fun hzy₀ ↦ hy.2 ((hball hz).2.symm.trans hzy₀)⟩⟩
  have hcov : Ω ⊆ U₁ ∪ U₂ := fun z hz ↦ by
    by_cases h : w z = w y₀
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨z₁, hz₁, hne₁⟩ := hnot
  obtain ⟨z, -, hzU₁, hzU₂⟩ :=
    hpre U₁ U₂ hU₁ hU₂ hcov ⟨y₀, hy₀, hy₀, rfl⟩ ⟨z₁, hz₁, hz₁, hne₁⟩
  exact hzU₂.2 hzU₁.2

/-- On a connected `C¹` annular domain `D \ closure ω` (`closure ω ⊆ D`), the Kohn–Vogelius
energy of two harmonic functions vanishing on the inner boundary `frontier ω` vanishes if and
only if the two functions and their continuous gradients agree throughout
`closure (D \ closure ω)`. -/
theorem kohnVogeliusEnergy_eq_zero_iff_eqOn_closure {n : ℕ} {hn : 0 < n}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : TauCeti.PDE.IsC1Domain hn D) (hω : TauCeti.PDE.IsC1Domain hn ω)
    (hsub : closure ω ⊆ D) (hconn : IsConnected (D \ closure ω))
    {uD uN : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_uD grad_uN : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (huD : HarmonicOnNhd uD (D \ closure ω))
    (huN : HarmonicOnNhd uN (D \ closure ω))
    (hgradD : HasContinuousGradOnClosure (D \ closure ω) uD grad_uD)
    (hgradN : HasContinuousGradOnClosure (D \ closure ω) uN grad_uN)
    (huD_zero : ∀ x ∈ frontier ω, uD x = 0)
    (huN_zero : ∀ x ∈ frontier ω, uN x = 0) :
    kohnVogeliusEnergy (D \ closure ω) grad_uD grad_uN = 0 ↔
      (∀ x ∈ closure (D \ closure ω), uD x = uN x) ∧
      (∀ x ∈ closure (D \ closure ω), grad_uD x = grad_uN x) := by
  set Ω := D \ closure ω
  constructor
  · intro henergy
    rw [kohnVogeliusEnergy_apply] at henergy
    have hΩ_open : IsOpen Ω := hD.isOpen.sdiff isClosed_closure
    have hΩ_comp : IsCompact (closure Ω) :=
      (hD.isBounded.subset Set.sdiff_subset).isCompact_closure
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖grad_uD x - grad_uN x‖ ^ 2
    have hφ_cont : ContinuousOn φ (closure Ω) :=
      ((hgradD.continuousOn_grad.sub hgradN.continuousOn_grad).norm).pow 2
    have hφ_int : IntegrableOn φ Ω volume :=
      (hφ_cont.integrableOn_compact hΩ_comp).mono_set subset_closure
    have hφ_ae : φ =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hφ_int).mp henergy
    have hgrad_open : ∀ x ∈ Ω, grad_uD x = grad_uN x := by
      intro x hx
      have h0 := eqOn_open_of_ae_eq_zero_of_continuousOn hΩ_open hφ_cont
        (fun _ _ ↦ sq_nonneg _) hφ_ae x hx
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have hgrad_cl : ∀ x ∈ closure Ω, grad_uD x = grad_uN x :=
      Set.EqOn.of_subset_closure hgrad_open
        hgradD.continuousOn_grad hgradN.continuousOn_grad subset_closure le_rfl
    let w : EuclideanSpace ℝ (Fin n) → ℝ := uD - uN
    have hw_diff : ∀ x ∈ Ω, DifferentiableAt ℝ w x := fun x hx ↦
      ((huD x hx).1.differentiableAt (by norm_num)).sub
        ((huN x hx).1.differentiableAt (by norm_num))
    have hw_grad : ∀ x ∈ Ω, ∇ w x = 0 := by
      intro x hx
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [toDual_gradient, show w = uD - uN from rfl,
        fderiv_sub ((huD x hx).1.differentiableAt (by norm_num))
          ((huN x hx).1.differentiableAt (by norm_num)),
        ← toDual_gradient, ← toDual_gradient, hgradD.gradient_eq hx, hgradN.gradient_eq hx,
        hgrad_open x hx, sub_self, map_zero]
    obtain ⟨y₀, hy₀⟩ := hconn.nonempty
    have hw_const_open : ∀ z ∈ Ω, w z = w y₀ :=
      const_on_preconnected_of_grad_eq_zero hΩ_open hconn.isPreconnected hw_diff hw_grad hy₀
    have hw_cont : ContinuousOn w (closure Ω) :=
      hgradD.continuousOn_val.sub hgradN.continuousOn_val
    have hw_const_cl : ∀ z ∈ closure Ω, w z = w y₀ :=
      Set.EqOn.of_subset_closure hw_const_open hw_cont continuousOn_const subset_closure le_rfl
    obtain ⟨x₀, hx₀⟩ := nonempty_frontier_of_isC1Domain hω
    have hx₀_fr : x₀ ∈ frontier Ω := by
      dsimp only [Ω]
      rw [← FreeBoundary.annularRegion_def D ω,
        FreeBoundary.frontier_annularRegion_eq hD.isOpen hω.isOpen hsub hω.interior_closure_eq]
      exact Or.inr hx₀
    have hwy₀_zero : w y₀ = 0 := by
      have h1 := hw_const_cl x₀ (frontier_subset_closure hx₀_fr)
      have h2 : w x₀ = 0 := by simp [w, huD_zero x₀ hx₀, huN_zero x₀ hx₀]
      linarith
    refine ⟨fun z hz ↦ sub_eq_zero.mp ((hw_const_cl z hz).trans hwy₀_zero), hgrad_cl⟩
  · rintro ⟨_, hgrad_cl⟩
    rw [kohnVogeliusEnergy_apply]
    have hcongr : EqOn (fun x ↦ ‖grad_uD x - grad_uN x‖ ^ 2) (fun _ ↦ (0 : ℝ)) Ω :=
      fun x hx ↦ by simp [hgrad_cl x (subset_closure hx)]
    rw [setIntegral_congr_fun (hD.isOpen.sdiff isClosed_closure).measurableSet hcongr,
      integral_zero]

end KohnVogelius

/-! ### Section 4: Non-degenerate 2D concentric-ball witness and counterexample -/

section Witnesses

private def euclidean2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := !₂[z.re, z.im]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by
    apply Complex.ext <;> rfl
  map_add' x y := by
    apply Complex.ext <;> simp
  map_smul' c x := by
    apply Complex.ext <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    ring

private theorem harmonicAt_log_norm_euclidean2
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HarmonicAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) x := by
  have hzx : euclidean2ToComplex x ≠ 0 := by
    intro h0
    apply hx
    exact euclidean2ToComplex.injective (by simpa using h0)
  have hC : HarmonicAt (fun z : ℂ ↦ Real.log ‖z‖) (euclidean2ToComplex x) :=
    AnalyticAt.harmonicAt_log_norm analyticAt_id hzx
  have hcomp :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) =
        (fun z : ℂ ↦ Real.log ‖z‖) ∘ euclidean2ToComplex := by
    ext y
    simp [euclidean2ToComplex.norm_map]
  rw [hcomp]
  exact (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff euclidean2ToComplex).mpr hC

private theorem gradient_log_norm_eq_euclidean2
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) x = (‖x‖ ^ 2)⁻¹ • x := by
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa only [sub_zero] using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
  have h1 := (Real.hasDerivAt_log hsq_pos.ne').comp_hasFDerivAt x hsq.hasFDerivAt
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have h3 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖)
      ((‖x‖ ^ 2)⁻¹ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [isOpen_ne.mem_nhds hx] with y _
      simp only [Function.comp_apply, Real.log_pow, Nat.cast_ofNat]
      ring
    · ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul,
        toDual_apply_apply]
      ring
  exact h3.gradient

/-- Non-degenerate 2D concentric-ball witness: for `0 < r < R` and `f₀ > 0`, the radial
logarithmic potential `u(x) = f₀ * log(‖x‖ / r) / log(R / r)` with gradient
`grad_u(x) = ((f₀ / log(R / r)) / ‖x‖²) • x` simultaneously solves the annular Dirichlet problem
with outer data `f₀` and the annular mixed Dirichlet–Neumann problem with outer outward normal
flux `f₀ / (R * log(R / r))`, and attains zero Kohn–Vogelius energy on
`ball 0 R \ closedBall 0 r`. -/
theorem exists_annular_dirichlet_and_mixedNeumann_2D {r R f₀ : ℝ}
    (hr : 0 < r) (hR : r < R) (hf₀ : 0 < f₀) :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsAnnularDirichletSol (by omega : 0 < 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
        (fun _ ↦ f₀) u grad_u ∧
      IsAnnularMixedNeumannSol (by omega : 0 < 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
        (fun _ ↦ f₀ / (R * Real.log (R / r))) u grad_u ∧
      kohnVogeliusEnergy
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
        grad_u grad_u = 0 := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R
  let ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 r
  let c : ℝ := f₀ / Real.log (R / r)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f₀ * Real.log (‖x‖ / r) / Real.log (R / r)
  let grad_u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (c / ‖x‖ ^ 2) • x
  have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hR)
  have hclω : closure ω = Metric.closedBall 0 r := closure_ball 0 hr.ne'
  have hΩ_ne : ∀ x ∈ D \ closure ω, x ≠ 0 := by
    intro x hx h0
    have hx2 := hx.2
    rw [hclω, Metric.mem_closedBall, dist_zero_right, not_le] at hx2
    rw [h0, norm_zero] at hx2
    linarith
  have hcl_ge : ∀ x ∈ closure (D \ closure ω), r ≤ ‖x‖ := by
    have hsub_ge : D \ closure ω ⊆ {x | r ≤ ‖x‖} := by
      intro x hx
      have hx2 := hx.2
      rw [hclω, Metric.mem_closedBall, dist_zero_right, not_le] at hx2
      exact hx2.le
    exact closure_minimal hsub_ge (isClosed_le continuous_const continuous_norm)
  have hcl_ne : ∀ x ∈ closure (D \ closure ω), ‖x‖ ≠ 0 := fun x hx ↦
    (hr.trans_le (hcl_ge x hx)).ne'
  have hharm : HarmonicOnNhd u (D \ closure ω) := by
    intro x hx
    have hx0 := hΩ_ne x hx
    have hbase : HarmonicAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        c • Real.log ‖y‖ - c * Real.log r) x :=
      ((harmonicAt_log_norm_euclidean2 hx0).const_smul (c := c)).sub
        (harmonicAt_const (c * Real.log r))
    refine (harmonicAt_congr_nhds ?_).mp hbase
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    dsimp [u, c]
    rw [Real.log_div (norm_ne_zero_iff.mpr hy) hr.ne']
    ring
  have hgrad_cl : HasContinuousGradOnClosure (D \ closure ω) u grad_u := by
    rw [hasContinuousGradOnClosure_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hnorm_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ / r)
          (closure (D \ closure ω)) := continuous_norm.continuousOn.div_const r
      have hlog_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖x‖ / r))
          (closure (D \ closure ω)) :=
        hnorm_cont.log fun x hx ↦ div_ne_zero (hcl_ne x hx) hr.ne'
      exact (continuousOn_const.mul hlog_cont).div_const _
    · have hden_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ c / ‖x‖ ^ 2)
          (closure (D \ closure ω)) :=
        continuousOn_const.div (continuous_norm.continuousOn.pow 2)
          fun x hx ↦ pow_ne_zero 2 (hcl_ne x hx)
      exact hden_cont.smul continuousOn_id
    · intro x hx
      have hx0 := hΩ_ne x hx
      have hev : u =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 2) ↦
          c * Real.log ‖y‖ - c * Real.log r := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
        dsimp [u, c]
        rw [Real.log_div (norm_ne_zero_iff.mpr hy) hr.ne']
        ring
      have hgrad_eq : ∇ u x = ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          c * Real.log ‖y‖ - c * Real.log r) x := by
        apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
        rw [toDual_gradient, toDual_gradient, hev.fderiv_eq]
      have hsub_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
          c * Real.log ‖y‖ - c * Real.log r) (grad_u x) x := by
        have hg0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖)
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) ((‖x‖ ^ 2)⁻¹ • x)) x := by
          rw [← gradient_log_norm_eq_euclidean2 hx0]
          exact ((harmonicAt_log_norm_euclidean2 hx0).1.differentiableAt
            (by norm_num)).hasGradientAt.hasFDerivAt
        rw [hasGradientAt_iff_hasFDerivAt]
        refine ((hg0.const_mul c).sub_const (c * Real.log r)).congr_fderiv ?_
        ext v
        simp only [grad_u, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul,
          toDual_apply_apply, div_eq_mul_inv]
        ring
      rw [hgrad_eq, hsub_grad.gradient]
  have hu_inner : ∀ x ∈ frontier ω, u x = 0 := by
    intro x hx
    rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hx
    dsimp [u]
    rw [hx, div_self hr.ne', Real.log_one, mul_zero, zero_div]
  have hu_outer : ∀ x ∈ frontier D, u x = f₀ := by
    intro x hx
    rw [frontier_ball 0 (hr.trans hR).ne', mem_sphere_zero_iff_norm] at hx
    dsimp [u]
    rw [hx, mul_div_cancel_right₀ f₀ hlog_pos.ne']
  have hneumann_outer : ∀ x ∈ frontier D,
      ⟪grad_u x, TauCeti.PDE.c1OutwardNormal (by omega : 0 < 2) D x⟫_ℝ =
        f₀ / (R * Real.log (R / r)) := by
    intro x hx
    have hnormx : ‖x‖ = R := by
      rwa [frontier_ball 0 (hr.trans hR).ne', mem_sphere_zero_iff_norm] at hx
    rw [TauCeti.PDE.c1OutwardNormal_ball (by omega : 0 < 2) 0 (hr.trans hR) hx, sub_zero]
    dsimp [grad_u, c]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hnormx]
    have hR0 : R ≠ 0 := (hr.trans hR).ne'
    have hl0 : Real.log (R / r) ≠ 0 := hlog_pos.ne'
    field_simp
  refine ⟨u, grad_u, ?_, ?_, ?_⟩
  · rw [isAnnularDirichletSol_iff]
    exact ⟨hharm, hgrad_cl, hu_inner, hu_outer⟩
  · rw [isAnnularMixedNeumannSol_iff]
    exact ⟨hharm, hgrad_cl, hu_inner, hneumann_outer⟩
  · rw [← hclω, kohnVogeliusEnergy_apply]
    simp

/-- Sharpness counterexample: the constant function `1` with zero gradient is not an annular
Dirichlet solution whenever the inner boundary `frontier ω` is nonempty (violating the
homogeneous inner condition `u = 0` on `frontier ω`). -/
theorem not_isAnnularDirichletSol_one {n : ℕ} (hn : 0 < n)
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (hfr : (frontier ω).Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ¬ IsAnnularDirichletSol hn D ω f
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n))) := by
  intro h
  obtain ⟨x, hx⟩ := hfr
  have h0 := h.eq_zero_on_frontier_inner hx
  norm_num at h0

end Witnesses

end EllipticPDE
