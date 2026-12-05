module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.ContinuousMap.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous

/-!
# Unitary Matrix Coefficients, Positive-Definite Functions, and GNS Realization

This module develops the correspondence between strongly continuous unitary representations of a
topological group $G$, continuous positive-definite functions $\mathcal{P}(G)$, and cyclic GNS
realizations, culminating in Schur's extreme-point bijection for $\mathcal{P}_1(G)$.

## Main declarations
* `IsStronglyContinuousRep`, `IsIrreducibleUnitaryRep`, `IsUnitarilyEquivRep`
* `diagMatrixCoeff`, `polarizedMatrixCoeff`, `matrixCoefficient_continuousPosDef_normBound`
* `IsGroupPosDef`, `ContinuousPosDef`, `NormalizedContinuousPosDef`, `ContinuousPosDefLeOne`
* `gnsHilbertSpace`, `gnsRep`, `gnsCyclicVec`, `posDefFunction_gnsCyclicUnitary_realization`
* `exists_intertwiner_of_posDef_sub`, `pureNormalizedPosDef_iff_gnsIrreducible`
-/

public section

universe u

open Filter Set Topology
open scoped ComplexOrder InnerProductSpace

namespace RepresentationTheory.FellUnitaryDualTop

/-! ### Strong continuity, irreducibility, and unitary equivalence -/

section RepPredicates

variable {G H H₁ H₂ H₃ : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-- Strong continuity of a representation $\pi$: every orbit map $g \mapsto \pi(g)v$ is
continuous. -/
def IsStronglyContinuousRep [TopologicalSpace G] (π : ContRepresentation ℂ G H) : Prop :=
  ∀ v : H, Continuous fun g : G ↦ π g v

lemma isStronglyContinuousRep_def [TopologicalSpace G] (π : ContRepresentation ℂ G H) :
    IsStronglyContinuousRep π = ∀ v : H, Continuous fun g : G ↦ π g v := by rfl

@[simp, grind =]
theorem isStronglyContinuousRep_iff [TopologicalSpace G] (π : ContRepresentation ℂ G H) :
    IsStronglyContinuousRep π ↔ ∀ v : H, Continuous fun g : G ↦ π g v := by rfl

theorem isStronglyContinuousRep_trivial [TopologicalSpace G] :
    IsStronglyContinuousRep (ContRepresentation.trivial ℂ G H) := fun _ ↦ continuous_const

/-- For a unitary representation of a topological group, orbit continuity at $1$ implies strong
continuity everywhere. -/
theorem isStronglyContinuousRep_of_continuousAt_one [TopologicalSpace G] [IsTopologicalGroup G]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (h1 : ∀ v : H, ContinuousAt (fun g : G ↦ π g v) 1) : IsStronglyContinuousRep π := by
  intro v; rw [continuous_iff_continuousAt]; intro g₀; rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1' : ContinuousAt (fun x : G ↦ π x v) (g₀⁻¹ * g₀) := by rw [inv_mul_cancel]; exact h1 v
  have hcomp : ContinuousAt (fun g : G ↦ π (g₀⁻¹ * g) v) g₀ :=
    h1'.comp (continuous_const.mul continuous_id).continuousAt
  filter_upwards [Metric.tendsto_nhds.mp hcomp.tendsto ε hε] with g hg
  rw [dist_eq_norm] at hg ⊢; simp only [inv_mul_cancel, map_one, one_apply_eq_self] at hg
  have heq : ‖π g v - π g₀ v‖ = ‖π (g₀⁻¹ * g) v - v‖ := by
    rw [show π g v - π g₀ v = π g₀ (π (g₀⁻¹ * g) v - v) by
      rw [map_sub]; change π g v - π g₀ v = (π g₀ * π (g₀⁻¹ * g)) v - π g₀ v
      rw [← map_mul, mul_inv_cancel_left], hπ.norm_map]
  rwa [heq]

/-- Schur-irreducibility of a unitary representation: $H$ is nontrivial, $\pi$ is unitary,
and every bounded intertwining endomorphism is a scalar multiple of the identity. -/
def IsIrreducibleUnitaryRep (π : ContRepresentation ℂ G H) : Prop :=
  Nontrivial H ∧ π.IsUnitary ∧
    ∀ T : H →L[ℂ] H, (∀ g : G, T ∘L π g = π g ∘L T) → ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H

lemma isIrreducibleUnitaryRep_def (π : ContRepresentation ℂ G H) :
    IsIrreducibleUnitaryRep π =
      (Nontrivial H ∧ π.IsUnitary ∧
        ∀ T : H →L[ℂ] H, (∀ g : G, T ∘L π g = π g ∘L T) →
          ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H) := by rfl

@[simp, grind =]
theorem isIrreducibleUnitaryRep_iff (π : ContRepresentation ℂ G H) :
    IsIrreducibleUnitaryRep π ↔
      Nontrivial H ∧ π.IsUnitary ∧
        ∀ T : H →L[ℂ] H, (∀ g : G, T ∘L π g = π g ∘L T) →
          ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H := by rfl

theorem isIrreducibleUnitaryRep_complex {π : ContRepresentation ℂ G ℂ} (hπ : π.IsUnitary) :
    IsIrreducibleUnitaryRep π :=
  ⟨inferInstance, hπ, fun T _ ↦ ⟨T 1, by ext; simp⟩⟩

theorem isIrreducibleUnitaryRep_trivial_complex :
    IsIrreducibleUnitaryRep (ContRepresentation.trivial ℂ G ℂ) :=
  isIrreducibleUnitaryRep_complex ContRepresentation.isUnitary_trivial

/-- Every closed invariant subspace of an irreducible unitary representation on a Hilbert space
is either $\perp$ or $\top$. -/
theorem IsIrreducibleUnitaryRep.eq_bot_or_eq_top [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hirr : IsIrreducibleUnitaryRep π)
    {W : Submodule ℂ H} (hW_closed : IsClosed (W : Set H))
    (hW_inv : ∀ g : G, ∀ v ∈ W, π g v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let P : H →L[ℂ] H := W.starProjection
  obtain ⟨c, hc⟩ := hirr.2.2 P fun g ↦ by ext v; exact hirr.2.1.starProjection_apply_comm hW_inv g v
  have hidem : P ∘L P = P := by
    ext v; exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem W v)
  have hc_sq : c * c = c := by
    obtain ⟨x, hx⟩ := hirr.1.exists_pair_ne
    have h1 := DFunLike.congr_fun hidem (x - hx.choose)
    rw [hc] at h1
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_smul] at h1
    exact smul_left_injective ℂ (sub_ne_zero.mpr hx.choose_spec) h1
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc_sq) with rfl | hc1
  · left; rw [Submodule.eq_bot_iff]; intro v hv
    have hPv : P v = 0 := by rw [hc]; simp
    exact (Submodule.starProjection_eq_self_iff.mpr hv).symm.trans hPv
  · right; have hc' : c = 1 := by linear_combination hc1
    rw [Submodule.eq_top_iff']; intro v
    have hPv : W.starProjection v = v := by change P v = v; rw [hc, hc']; simp
    rw [← hPv]; exact Submodule.starProjection_apply_mem W v

/-- Every nonzero vector in an irreducible unitary representation on a Hilbert space is cyclic. -/
theorem IsIrreducibleUnitaryRep.cyclic_of_ne_zero [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hirr : IsIrreducibleUnitaryRep π) {ξ : H} (hξ : ξ ≠ 0) :
    (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)).topologicalClosure = ⊤ := by
  let W := (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)).topologicalClosure
  have hW_closed : IsClosed (W : Set H) := Submodule.isClosed_topologicalClosure _
  have hW_inv : ∀ g : G, ∀ v ∈ W, π g v ∈ W := fun g v hv ↦ closure_minimal (fun x hx ↦
    Submodule.span_induction (by
      rintro _ ⟨h, rfl⟩; exact Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨g * h, by change π (g * h) ξ = π g (π h ξ); rw [map_mul]; rfl⟩))
      (by simp) (fun a b _ _ ha hb ↦ by change π g (a + b) ∈ W; rw [map_add]; exact W.add_mem ha hb)
      (fun c a _ ha ↦ by change π g (c • a) ∈ W; rw [map_smul]; exact W.smul_mem c ha) hx)
    (hW_closed.preimage (π g).continuous) hv
  rcases hirr.eq_bot_or_eq_top hW_closed hW_inv with hbot | htop
  · exfalso
    have hmem : ξ ∈ W := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)
    rw [hbot, Submodule.mem_bot] at hmem; exact hξ hmem
  · exact htop

/-- Unitary equivalence between two continuous representations of $G$. -/
def IsUnitarilyEquivRep (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : G) (v : H₁), U (π₁ g v) = π₂ g (U v)

lemma isUnitarilyEquivRep_def (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) :
    IsUnitarilyEquivRep π₁ π₂ =
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : G) (v : H₁), U (π₁ g v) = π₂ g (U v) := by rfl

@[simp, grind =]
theorem isUnitarilyEquivRep_iff (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) :
    IsUnitarilyEquivRep π₁ π₂ ↔
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : G) (v : H₁), U (π₁ g v) = π₂ g (U v) := by rfl

theorem IsUnitarilyEquivRep.refl (π : ContRepresentation ℂ G H₁) : IsUnitarilyEquivRep π π :=
  ⟨LinearIsometryEquiv.refl ℂ H₁, fun _ _ ↦ rfl⟩

theorem IsUnitarilyEquivRep.symm {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h : IsUnitarilyEquivRep π₁ π₂) : IsUnitarilyEquivRep π₂ π₁ := by
  rcases h with ⟨U, hU⟩
  exact ⟨U.symm, fun g w ↦ U.injective (by rw [U.apply_symm_apply, hU, U.apply_symm_apply])⟩

theorem IsUnitarilyEquivRep.trans {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    {π₃ : ContRepresentation ℂ G H₃} (h₁₂ : IsUnitarilyEquivRep π₁ π₂)
    (h₂₃ : IsUnitarilyEquivRep π₂ π₃) : IsUnitarilyEquivRep π₁ π₃ := by
  rcases h₁₂ with ⟨U, hU⟩; rcases h₂₃ with ⟨V, hV⟩
  exact ⟨U.trans V, fun g v ↦ by simp [hU, hV]⟩

theorem IsUnitarilyEquivRep.isUnitary_iff {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h : IsUnitarilyEquivRep π₁ π₂) :
    π₁.IsUnitary ↔ π₂.IsUnitary := by
  rcases h with ⟨U, hU⟩
  rw [ContRepresentation.isUnitary_iff_norm_map, ContRepresentation.isUnitary_iff_norm_map]
  refine ⟨fun h1 g w ↦ ?_, fun h2 g v ↦ by rw [← U.norm_map (π₁ g v), hU, h2, U.norm_map]⟩
  have hEq := hU g (U.symm w); rw [U.apply_symm_apply] at hEq
  rw [← hEq, U.norm_map, h1, U.symm.norm_map]

theorem IsUnitarilyEquivRep.isStronglyContinuousRep_iff [TopologicalSpace G]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h : IsUnitarilyEquivRep π₁ π₂) : IsStronglyContinuousRep π₁ ↔ IsStronglyContinuousRep π₂ := by
  rcases h with ⟨U, hU⟩
  refine ⟨fun h1 w ↦ ?_, fun h2 v ↦ ?_⟩
  · rw [show (fun g : G ↦ π₂ g w) =
    fun g ↦ U (π₁ g (U.symm w)) by ext g; rw [hU, U.apply_symm_apply]]
    exact U.continuous.comp (h1 (U.symm w))
  · rw [show (fun g : G ↦ π₁ g v) =
    fun g ↦ U.symm (π₂ g (U v)) by ext g; rw [← hU, U.symm_apply_apply]]
    exact U.symm.continuous.comp (h2 (U v))

private lemma isIrreducibleUnitaryRep_of_equiv {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (heq : IsUnitarilyEquivRep π₁ π₂)
    (h1 : IsIrreducibleUnitaryRep π₁) : IsIrreducibleUnitaryRep π₂ := by
  rcases heq with ⟨U, hU⟩
  have : Nontrivial H₁ := h1.1
  have hunit : π₂.IsUnitary :=
    (IsUnitarilyEquivRep.isUnitary_iff (show IsUnitarilyEquivRep π₁ π₂ from ⟨U, hU⟩)).mp h1.2.1
  refine ⟨U.symm.toEquiv.nontrivial, hunit, fun T hT ↦ ?_⟩
  let S : H₁ →L[ℂ] H₁ := (U.symm : H₂ →L[ℂ] H₁) ∘L T ∘L (U : H₁ →L[ℂ] H₂)
  obtain ⟨c, hc⟩ := h1.2.2 S fun g ↦ by
    ext x
    have h1' : T (π₂ g (U x)) = π₂ g (T (U x)) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hT g) (U x)
    change U.symm (T (U (π₁ g x))) = π₁ g (U.symm (T (U x)))
    rw [hU g x, h1']
    exact U.injective (by rw [U.apply_symm_apply, hU g, U.apply_symm_apply])
  refine ⟨c, ?_⟩
  ext y
  have hy : U.symm (T y) = c • U.symm y := by
    have h := DFunLike.congr_fun hc (U.symm y)
    simpa [S, ContinuousLinearMap.comp_apply, U.apply_symm_apply] using h
  have hy' := congrArg U hy
  simpa [map_smul, U.apply_symm_apply] using hy'

theorem IsUnitarilyEquivRep.isIrreducibleUnitaryRep_iff {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h : IsUnitarilyEquivRep π₁ π₂) :
    IsIrreducibleUnitaryRep π₁ ↔ IsIrreducibleUnitaryRep π₂ :=
  ⟨isIrreducibleUnitaryRep_of_equiv h, isIrreducibleUnitaryRep_of_equiv h.symm⟩

end RepPredicates

/-! ### Diagonal and polarized unitary matrix coefficients -/

section MatrixCoefficients

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Diagonal matrix coefficient
$\varphi_{\pi, \xi}(g) = \langle \pi(g)\xi, \xi \rangle_{\mathbb{C}}$
associated to a representation $\pi$ and vector $\xi$. -/
def diagMatrixCoeff (π : ContRepresentation ℂ G H) (ξ : H) (g : G) : ℂ := ⟪π g ξ, ξ⟫_ℂ

lemma diagMatrixCoeff_def (π : ContRepresentation ℂ G H) (ξ : H) :
    diagMatrixCoeff π ξ = fun g ↦ ⟪π g ξ, ξ⟫_ℂ := by rfl

@[grind =]
theorem diagMatrixCoeff_apply (π : ContRepresentation ℂ G H) (ξ : H) (g : G) :
    diagMatrixCoeff π ξ g = ⟪π g ξ, ξ⟫_ℂ := by rfl

/-- Polarized matrix coefficient
$\varphi_{\pi, \xi, \eta}(g) = \langle \pi(g)\xi, \eta \rangle_{\mathbb{C}}$. -/
def polarizedMatrixCoeff (π : ContRepresentation ℂ G H) (ξ η : H) (g : G) : ℂ := ⟪π g ξ, η⟫_ℂ

lemma polarizedMatrixCoeff_def (π : ContRepresentation ℂ G H) (ξ η : H) :
    polarizedMatrixCoeff π ξ η = fun g ↦ ⟪π g ξ, η⟫_ℂ := by rfl

@[grind =]
theorem polarizedMatrixCoeff_apply (π : ContRepresentation ℂ G H) (ξ η : H) (g : G) :
    polarizedMatrixCoeff π ξ η g = ⟪π g ξ, η⟫_ℂ := by rfl

@[simp, grind =]
theorem polarizedMatrixCoeff_self (π : ContRepresentation ℂ G H) (ξ : H) :
    polarizedMatrixCoeff π ξ ξ = diagMatrixCoeff π ξ := by rfl

@[simp, grind =]
theorem diagMatrixCoeff_one (π : ContRepresentation ℂ G H) (ξ : H) :
    diagMatrixCoeff π ξ 1 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  simp [diagMatrixCoeff, inner_self_eq_norm_sq_to_K]

@[simp, grind =]
theorem polarizedMatrixCoeff_one (π : ContRepresentation ℂ G H) (ξ η : H) :
    polarizedMatrixCoeff π ξ η 1 = ⟪ξ, η⟫_ℂ := by simp [polarizedMatrixCoeff]

theorem diagMatrixCoeff_zero (π : ContRepresentation ℂ G H) : diagMatrixCoeff π 0 = 0 := by
  ext g; simp [diagMatrixCoeff]

theorem diagMatrixCoeff_smul (π : ContRepresentation ℂ G H) (c : ℂ) (ξ : H) (g : G) :
    diagMatrixCoeff π (c • ξ) g = ((‖c‖ ^ 2 : ℝ) : ℂ) * diagMatrixCoeff π ξ g := by
  simp only [diagMatrixCoeff, map_smul, inner_smul_left, inner_smul_right]
  calc c * (starRingEnd ℂ c * ⟪π g ξ, ξ⟫_ℂ) = (c * starRingEnd ℂ c) * ⟪π g ξ, ξ⟫_ℂ := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪π g ξ, ξ⟫_ℂ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Hermitian inversion symmetry for polarized matrix coefficients of a unitary representation. -/
theorem polarizedMatrixCoeff_inv {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (ξ η : H) (g : G) :
    polarizedMatrixCoeff π ξ η g⁻¹ = starRingEnd ℂ (polarizedMatrixCoeff π η ξ g) := by
  simp only [polarizedMatrixCoeff]; rw [hπ.inner_map_left, inv_inv, inner_conj_symm]

/-- Hermitian inversion symmetry for diagonal matrix coefficients of a unitary representation. -/
theorem diagMatrixCoeff_inv {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (ξ : H) (g : G) :
    diagMatrixCoeff π ξ g⁻¹ = starRingEnd ℂ (diagMatrixCoeff π ξ g) :=
  polarizedMatrixCoeff_inv hπ ξ ξ g

/-- Uniform Cauchy-Schwarz bound for polarized matrix coefficients of a unitary representation. -/
theorem norm_polarizedMatrixCoeff_le {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (ξ η : H) (g : G) : ‖polarizedMatrixCoeff π ξ η g‖ ≤ ‖ξ‖ * ‖η‖ :=
  hπ.norm_inner_map_le g ξ η

/-- Uniform norm bound $|\varphi_{\pi,\xi}(g)| \le \|\xi\|^2$ for diagonal matrix coefficients. -/
theorem norm_diagMatrixCoeff_le {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (ξ : H) (g : G) : ‖diagMatrixCoeff π ξ g‖ ≤ ‖ξ‖ ^ 2 := by
  simpa [sq] using norm_polarizedMatrixCoeff_le hπ ξ ξ g

/-- Complex polarization identity recovering any polarized matrix coefficient from four diagonal
matrix coefficients. -/
theorem four_mul_polarizedMatrixCoeff (π : ContRepresentation ℂ G H) (ξ η : H) (g : G) :
    (4 : ℂ) * polarizedMatrixCoeff π ξ η g =
      diagMatrixCoeff π (ξ + η) g - diagMatrixCoeff π (ξ - η) g -
        Complex.I * diagMatrixCoeff π (ξ + Complex.I • η) g +
        Complex.I * diagMatrixCoeff π (ξ - Complex.I • η) g := by
  simp only [polarizedMatrixCoeff, diagMatrixCoeff, map_add, map_sub, map_smul,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem continuous_polarizedMatrixCoeff [TopologicalSpace G] {π : ContRepresentation ℂ G H}
    (hcont : IsStronglyContinuousRep π) (ξ η : H) : Continuous (polarizedMatrixCoeff π ξ η) :=
  (hcont ξ).inner continuous_const

theorem continuous_diagMatrixCoeff [TopologicalSpace G] {π : ContRepresentation ℂ G H}
    (hcont : IsStronglyContinuousRep π) (ξ : H) : Continuous (diagMatrixCoeff π ξ) :=
  continuous_polarizedMatrixCoeff hcont ξ ξ

end MatrixCoefficients

/-! ### Group positive-definite functions and closure properties -/

section PositiveDefinite

variable {G : Type*} [Group G]

/-- A function $\varphi : G \to \mathbb{C}$ on a group $G$ is **positive-definite** when every
finite Toeplitz-type quadratic form
$\sum_{i, j} \overline{c_i}\,c_j\,\varphi(g_i^{-1} g_j)$ is a nonnegative real complex number. -/
def IsGroupPosDef (φ : G → ℂ) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * φ ((g i)⁻¹ * g j)

lemma isGroupPosDef_def (φ : G → ℂ) :
    IsGroupPosDef φ =
      ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * φ ((g i)⁻¹ * g j) := by rfl

theorem isGroupPosDef_iff (φ : G → ℂ) :
    IsGroupPosDef φ ↔
      ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * φ ((g i)⁻¹ * g j) := by rfl

private lemma isGroupPosDef_sum_fintype {φ : G → ℂ} (hφ : IsGroupPosDef φ)
    {ι : Type*} [Fintype ι] (g : ι → G) (c : ι → ℂ) :
    0 ≤ ∑ i : ι, ∑ j : ι, starRingEnd ℂ (c i) * c j * φ ((g i)⁻¹ * g j) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1 := hφ (Fintype.card ι) (fun k ↦ g (e.symm k)) (fun k ↦ c (e.symm k))
  rwa [show (∑ i : ι, ∑ j : ι, starRingEnd ℂ (c i) * c j * φ ((g i)⁻¹ * g j)) =
      ∑ k : Fin (Fintype.card ι), ∑ l : Fin (Fintype.card ι),
        starRingEnd ℂ (c (e.symm k)) * c (e.symm l) * φ ((g (e.symm k))⁻¹ * g (e.symm l)) from
    Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ by simp]

theorem IsGroupPosDef.one_nonneg {φ : G → ℂ} (hφ : IsGroupPosDef φ) : 0 ≤ φ 1 := by
  simpa using hφ 1 (fun _ ↦ (1 : G)) (fun _ ↦ (1 : ℂ))

theorem IsGroupPosDef.one_im {φ : G → ℂ} (hφ : IsGroupPosDef φ) : (φ 1).im = 0 :=
  ((Complex.le_def.mp hφ.one_nonneg).2).symm

theorem IsGroupPosDef.one_re_nonneg {φ : G → ℂ} (hφ : IsGroupPosDef φ) : 0 ≤ (φ 1).re :=
  (Complex.le_def.mp hφ.one_nonneg).1

theorem IsGroupPosDef.one_eq_ofReal_re {φ : G → ℂ} (hφ : IsGroupPosDef φ) :
    φ 1 = ((φ 1).re : ℂ) := Complex.ext rfl (by simp [hφ.one_im])

private lemma isGroupPosDef_two_nonneg {φ : G → ℂ} (hφ : IsGroupPosDef φ)
    (a b : G) (c₀ c₁ : ℂ) :
    0 ≤ starRingEnd ℂ c₀ * c₀ * φ (a⁻¹ * a) + starRingEnd ℂ c₀ * c₁ * φ (a⁻¹ * b) +
      starRingEnd ℂ c₁ * c₀ * φ (b⁻¹ * a) + starRingEnd ℂ c₁ * c₁ * φ (b⁻¹ * b) := by
  simpa [Fin.sum_univ_two, add_assoc] using hφ 2 ![a, b] ![c₀, c₁]

/-- Hermitian inversion symmetry $\varphi(g^{-1}) = \overline{\varphi(g)}$ for every
positive-definite function on a group. -/
theorem IsGroupPosDef.inv_eq_conj {φ : G → ℂ} (hφ : IsGroupPosDef φ) (g : G) :
    φ g⁻¹ = starRingEnd ℂ (φ g) := by
  have h1 := isGroupPosDef_two_nonneg hφ 1 g 1 1
  have hI := isGroupPosDef_two_nonneg hφ 1 g 1 Complex.I
  simp only [inv_one, one_mul, mul_one, inv_mul_cancel, map_one, Complex.conj_I] at h1 hI
  have him1 : (φ 1 + φ g + φ g⁻¹ + φ 1).im = 0 := by
    simpa [add_assoc] using (Complex.le_def.mp h1).2.symm
  have himI : (φ 1 + Complex.I * φ g + (-Complex.I) * φ g⁻¹ + φ 1).im = 0 := by
    rw [show (-Complex.I) * Complex.I = (1 : ℂ) by simp, one_mul] at hI
    simpa [add_assoc] using (Complex.le_def.mp hI).2.symm
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_im,
    Complex.neg_re, hφ.one_im, zero_mul, one_mul, neg_zero, add_zero, zero_add] at him1 himI
  exact Complex.ext (by simp; linarith) (by simp; linarith)

private lemma posSemidef_of_isGroupPosDef {φ : G → ℂ} (hφ : IsGroupPosDef φ) :
    (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef := by
  change Matrix.PosSemidef fun g h : G ↦ φ (g⁻¹ * h)
  rw [TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  refine ⟨fun a b ↦ ?_, fun {ι} _ v x ↦ ?_⟩
  · change starRingEnd ℂ (φ (a⁻¹ * b)) = φ (b⁻¹ * a)
    rw [← hφ.inv_eq_conj (a⁻¹ * b)]; congr 1; group
  · convert isGroupPosDef_sum_fintype hφ v x using 2 with i _
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.star_def]; ring

private lemma isGroupPosDef_of_posSemidef {φ : G → ℂ}
    (hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef) : IsGroupPosDef φ := by
  change Matrix.PosSemidef fun g h : G ↦ φ (g⁻¹ * h) at hφ
  rw [TauCeti.posSemidef_iff_finite_sum] at hφ
  intro n g c
  convert hφ.2 g c using 2 with i _
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.star_def]; ring

theorem IsGroupPosDef.conj {φ : G → ℂ} (hφ : IsGroupPosDef φ) :
    IsGroupPosDef (fun g ↦ starRingEnd ℂ (φ g)) := by
  intro n g c
  have h := hφ n g (fun i ↦ starRingEnd ℂ (c i))
  have hconj :
      (∑ i : Fin n, ∑ j : Fin n,
        starRingEnd ℂ (c i) * c j * starRingEnd ℂ (φ ((g i)⁻¹ * g j))) =
      starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n,
        starRingEnd ℂ (starRingEnd ℂ (c i)) * starRingEnd ℂ (c j) * φ ((g i)⁻¹ * g j)) := by
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hconj, Complex.le_def]
  rw [Complex.le_def] at h
  exact ⟨by rw [Complex.conj_re]; exact h.1,
    by rw [Complex.conj_im, ← h.2, Complex.zero_im, neg_zero]⟩

theorem IsGroupPosDef.inv {φ : G → ℂ} (hφ : IsGroupPosDef φ) : IsGroupPosDef (fun g ↦ φ g⁻¹) := by
  simpa [funext hφ.inv_eq_conj] using hφ.conj

theorem IsGroupPosDef.posSemidef_conj_kernel {φ : G → ℂ} (hφ : IsGroupPosDef φ) :
    (Matrix.of fun g h : G ↦ (fun x ↦ starRingEnd ℂ (φ x)) (g⁻¹ * h)).PosSemidef :=
  posSemidef_of_isGroupPosDef hφ.conj

/-- Uniform bound $\|\varphi(g)\| \le \mathrm{Re}\varphi(1)$ for every positive-definite
function. -/
theorem IsGroupPosDef.norm_le {φ : G → ℂ} (hφ : IsGroupPosDef φ) (g : G) :
    ‖φ g‖ ≤ (φ 1).re := by
  have hpsd : Matrix.PosSemidef fun a b : G ↦ φ (a⁻¹ * b) := posSemidef_of_isGroupPosDef hφ
  have hsq : Complex.normSq (φ (1⁻¹ * g)) ≤ (φ (1⁻¹ * 1)).re * (φ (g⁻¹ * g)).re := by
    have h := hpsd.normSq_le (1 : G) g
    simpa [Complex.normSq_apply] using h
  simp only [inv_one, one_mul, inv_mul_cancel, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [hφ.one_re_nonneg, norm_nonneg (φ g)]

theorem IsGroupPosDef.re_le_one_re {φ : G → ℂ} (hφ : IsGroupPosDef φ) (g : G) :
    (φ g).re ≤ (φ 1).re := (Complex.re_le_norm (φ g)).trans (hφ.norm_le g)

theorem IsGroupPosDef.eq_zero_of_one_eq_zero {φ : G → ℂ} (hφ : IsGroupPosDef φ)
    (h1 : φ 1 = 0) (g : G) : φ g = 0 :=
  norm_le_zero_iff.mp (by have := hφ.norm_le g; rwa [h1, Complex.zero_re] at this)

theorem isGroupPosDef_zero : IsGroupPosDef (fun _ : G ↦ (0 : ℂ)) := fun _ _ _ ↦ by simp

theorem isGroupPosDef_const {c : ℝ} (hc : 0 ≤ c) : IsGroupPosDef (fun _ : G ↦ (c : ℂ)) := by
  intro n _ d
  rw [show (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (d i) * d j * (c : ℂ)) =
      (c : ℂ) * (starRingEnd ℂ (∑ i : Fin n, d i) * (∑ j : Fin n, d j)) by
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact mul_nonneg (by rw [Complex.le_def]; simp [hc])
    (by rw [mul_comm, Complex.mul_conj, Complex.le_def]; simp [Complex.normSq_nonneg])

theorem IsGroupPosDef.add {φ ψ : G → ℂ} (hφ : IsGroupPosDef φ) (hψ : IsGroupPosDef ψ) :
    IsGroupPosDef (fun g ↦ φ g + ψ g) := fun n g c ↦ by
  simp only [mul_add, Finset.sum_add_distrib]; exact add_nonneg (hφ n g c) (hψ n g c)

theorem IsGroupPosDef.real_smul {r : ℝ} (hr : 0 ≤ r) {φ : G → ℂ} (hφ : IsGroupPosDef φ) :
    IsGroupPosDef (fun g ↦ (r : ℂ) * φ g) := fun n g c ↦ by
  rw [show (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * ((r : ℂ) * φ ((g i)⁻¹ * g j))) =
      (r : ℂ) * ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * φ ((g i)⁻¹ * g j) by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact mul_nonneg (by rw [Complex.le_def]; simp [hr]) (hφ n g c)

theorem IsGroupPosDef.sum {ι : Type*} (s : Finset ι) {φ : ι → G → ℂ}
    (hφ : ∀ i ∈ s, IsGroupPosDef (φ i)) : IsGroupPosDef (fun g ↦ ∑ i ∈ s, φ i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGroupPosDef_zero (G := G)
  | insert a t ha ih =>
    simpa [Finset.sum_insert ha] using
      (hφ a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

/-- Schur pointwise product theorem: the pointwise product of two positive-definite functions
is positive-definite. -/
theorem IsGroupPosDef.mul {φ ψ : G → ℂ} (hφ : IsGroupPosDef φ) (hψ : IsGroupPosDef ψ) :
    IsGroupPosDef (fun g ↦ φ g * ψ g) := by
  refine isGroupPosDef_of_posSemidef ?_
  change Matrix.PosSemidef fun g h : G ↦ φ (g⁻¹ * h) * ψ (g⁻¹ * h)
  have h := TauCeti.posSemidef_schur_finset_prod (s := ({false, true} : Finset Bool))
    (K := fun b g h ↦ if b then ψ (g⁻¹ * h) else φ (g⁻¹ * h)) fun b _ ↦ by
      cases b
      · exact posSemidef_of_isGroupPosDef hφ
      · exact posSemidef_of_isGroupPosDef hψ
  have heq : (fun g h : G ↦ φ (g⁻¹ * h) * ψ (g⁻¹ * h)) =
      fun g h : G ↦ ∏ b ∈ ({false, true} : Finset Bool),
        if b then ψ (g⁻¹ * h) else φ (g⁻¹ * h) := by
    ext g h; simp
  rwa [heq]

theorem IsGroupPosDef.comp_monoidHom {G' : Type*} [Group G'] (f : G' →* G)
    {φ : G → ℂ} (hφ : IsGroupPosDef φ) : IsGroupPosDef (fun x ↦ φ (f x)) := fun n g c ↦ by
  simpa [map_mul, map_inv] using hφ n (fun i ↦ f (g i)) c

/-- Every diagonal matrix coefficient of a unitary representation is positive-definite. -/
theorem isGroupPosDef_diagMatrixCoeff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (ξ : H) :
    IsGroupPosDef (diagMatrixCoeff π ξ) := by
  intro n g c
  let v : H := ∑ j : Fin n, starRingEnd ℂ (c j) • π (g j) ξ
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        starRingEnd ℂ (c i) * c j * diagMatrixCoeff π ξ ((g i)⁻¹ * g j)) = ⟪v, v⟫_ℂ := by
    simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RingHomCompTriple.comp_apply, RingHom.id_apply, diagMatrixCoeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ⟪π ((g i)⁻¹ * g j) ξ, ξ⟫_ℂ = ⟪π (g j) ξ, π (g i) ξ⟫_ℂ := by
      rw [map_mul]; change ⟪π (g i)⁻¹ (π (g j) ξ), ξ⟫_ℂ = _
      rw [hπ.inner_map_left, inv_inv]
    rw [hinner]; ring
  rw [hsum, inner_self_eq_norm_sq_to_K,
    show (RCLike.ofReal ‖v‖ : ℂ) ^ 2 = ((‖v‖ ^ 2 : ℝ) : ℂ) by simp, Complex.le_def]
  exact ⟨sq_nonneg _, rfl⟩

end PositiveDefinite

/-! ### GNS cyclic unitary realization -/

section GNSConstruction

variable {G : Type u} [Group G]

/-- The GNS Hilbert space associated to a positive-definite function $\varphi : G \to \mathbb{C}$,
obtained by separating and completing the positive-definite kernel $(g, h) \mapsto
\overline{\varphi(g^{-1} h)}$. -/
noncomputable abbrev gnsHilbertSpace {φ : G → ℂ} (hφ : IsGroupPosDef φ) : Type u :=
  Matrix.PosSemidef.gnsSpace (φ := fun x ↦ starRingEnd ℂ (φ x)) hφ.posSemidef_conj_kernel

/-- The canonical unitary GNS representation $\pi_\varphi$ of $G$ on `gnsHilbertSpace hφ`. -/
noncomputable def gnsRep {φ : G → ℂ} (hφ : IsGroupPosDef φ) :
    ContRepresentation ℂ G (gnsHilbertSpace hφ) :=
  Matrix.PosSemidef.gnsRepresentation (φ := fun x ↦ starRingEnd ℂ (φ x)) hφ.posSemidef_conj_kernel

/-- The canonical cyclic vector $\xi_\varphi \in \mathcal{H}_\varphi$ realizing $\varphi$. -/
noncomputable def gnsCyclicVec {φ : G → ℂ} (hφ : IsGroupPosDef φ) : gnsHilbertSpace hφ :=
  Matrix.PosSemidef.gnsVector (φ := fun x ↦ starRingEnd ℂ (φ x)) hφ.posSemidef_conj_kernel 1

theorem isUnitary_gnsRep {φ : G → ℂ} (hφ : IsGroupPosDef φ) : (gnsRep hφ).IsUnitary :=
  Matrix.PosSemidef.isUnitary_gnsRepresentation (φ := fun x ↦ starRingEnd ℂ (φ x))
    hφ.posSemidef_conj_kernel

/-- The GNS triple realizes $\varphi$ via its diagonal matrix coefficient:
$\langle \pi_\varphi(g)\xi_\varphi, \xi_\varphi \rangle = \varphi(g)$. -/
@[simp, grind =]
theorem diagMatrixCoeff_gnsRep_gnsCyclicVec {φ : G → ℂ} (hφ : IsGroupPosDef φ) (g : G) :
    diagMatrixCoeff (gnsRep hφ) (gnsCyclicVec hφ) g = φ g := by
  change ⟪Matrix.PosSemidef.gnsRepresentation (φ := fun x ↦ starRingEnd ℂ (φ x))
      hφ.posSemidef_conj_kernel g
      (Matrix.PosSemidef.gnsVector (φ := fun x ↦ starRingEnd ℂ (φ x))
        hφ.posSemidef_conj_kernel 1),
    Matrix.PosSemidef.gnsVector (φ := fun x ↦ starRingEnd ℂ (φ x))
      hφ.posSemidef_conj_kernel 1⟫_ℂ = φ g
  rw [← inner_conj_symm,
    Matrix.PosSemidef.inner_gnsVector_one_gnsRepresentation (φ := fun x ↦ starRingEnd ℂ (φ x))
      hφ.posSemidef_conj_kernel]
  simp

theorem norm_gnsCyclicVec_sq {φ : G → ℂ} (hφ : IsGroupPosDef φ) :
    ‖gnsCyclicVec hφ‖ ^ 2 = (φ 1).re := by
  have h1 := diagMatrixCoeff_gnsRep_gnsCyclicVec hφ 1
  rw [diagMatrixCoeff_one] at h1; exact_mod_cast congrArg Complex.re h1

theorem inner_gnsRep_gnsCyclicVec {φ : G → ℂ} (hφ : IsGroupPosDef φ) (g h : G) :
    ⟪gnsRep hφ g (gnsCyclicVec hφ), gnsRep hφ h (gnsCyclicVec hφ)⟫_ℂ = φ (h⁻¹ * g) := by
  rw [(isUnitary_gnsRep hφ).inner_map_right]
  have hmul : gnsRep hφ h⁻¹ (gnsRep hφ g (gnsCyclicVec hφ)) =
      gnsRep hφ (h⁻¹ * g) (gnsCyclicVec hφ) := by rw [map_mul]; rfl
  rw [hmul]; exact diagMatrixCoeff_gnsRep_gnsCyclicVec hφ (h⁻¹ * g)

theorem gnsCyclicVec_dense {φ : G → ℂ} (hφ : IsGroupPosDef φ) :
    (Submodule.span ℂ (Set.range fun g : G ↦ gnsRep hφ g (gnsCyclicVec hφ))).topologicalClosure =
      ⊤ :=
  Matrix.PosSemidef.gnsRepresentation_gnsVector_one_dense (φ := fun x ↦ starRingEnd ℂ (φ x))
    hφ.posSemidef_conj_kernel

/-- Krein's inequality for any positive-definite function on a group:
$\|\varphi(g) - \varphi(h)\|^2 \le 2\,\mathrm{Re}\varphi(1)\,
(\mathrm{Re}\varphi(1) - \mathrm{Re}\varphi(h^{-1} g))$. -/
theorem IsGroupPosDef.norm_sub_sq_le {φ : G → ℂ} (hφ : IsGroupPosDef φ) (g h : G) :
    ‖φ g - φ h‖ ^ 2 ≤ 2 * (φ 1).re * ((φ 1).re - (φ (h⁻¹ * g)).re) := by
  let π := gnsRep hφ; let ξ := gnsCyclicVec hφ; have hπ := isUnitary_gnsRep hφ
  have hcs : ‖φ g - φ h‖ ≤ ‖π g ξ - π h ξ‖ * ‖ξ‖ := by
    rw [show φ g - φ h = ⟪π g ξ - π h ξ, ξ⟫_ℂ by
      rw [inner_sub_left, ← diagMatrixCoeff_apply, ← diagMatrixCoeff_apply,
        diagMatrixCoeff_gnsRep_gnsCyclicVec, diagMatrixCoeff_gnsRep_gnsCyclicVec]]
    exact norm_inner_le_norm _ _
  have hsq : ‖φ g - φ h‖ ^ 2 ≤ ‖π g ξ - π h ξ‖ ^ 2 * ‖ξ‖ ^ 2 := by
    calc ‖φ g - φ h‖ ^ 2 ≤ (‖π g ξ - π h ξ‖ * ‖ξ‖) ^ 2 := by gcongr
      _ = ‖π g ξ - π h ξ‖ ^ 2 * ‖ξ‖ ^ 2 := by ring
  have hnorm_sub : ‖π g ξ - π h ξ‖ ^ 2 = 2 * ((φ 1).re - (φ (h⁻¹ * g)).re) := by
    rw [norm_sub_sq (𝕜 := ℂ), hπ.norm_map, hπ.norm_map, norm_gnsCyclicVec_sq hφ,
      show RCLike.re ⟪π g ξ, π h ξ⟫_ℂ = (φ (h⁻¹ * g)).re by
        rw [inner_gnsRep_gnsCyclicVec hφ g h]; rfl]; ring
  rw [hnorm_sub, norm_gnsCyclicVec_sq hφ] at hsq; linarith

/-- Automatic continuity: a positive-definite function on a topological group that is continuous
at the identity $1$ is continuous everywhere. -/
theorem IsGroupPosDef.continuous_of_continuousAt_one [TopologicalSpace G] [IsTopologicalGroup G]
    {φ : G → ℂ} (hφ : IsGroupPosDef φ) (h1 : ContinuousAt φ 1) : Continuous φ := by
  rw [continuous_iff_continuousAt]; intro g₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  by_cases h0 : (φ 1).re = 0
  · exact Filter.Eventually.of_forall fun g ↦ by
      simpa [fun x ↦ hφ.eq_zero_of_one_eq_zero (by rw [hφ.one_eq_ofReal_re, h0]; simp) x] using hε
  · have hpos : 0 < (φ 1).re := lt_of_le_of_ne hφ.one_re_nonneg (Ne.symm h0)
    have h1' : ContinuousAt φ (g₀⁻¹ * g₀) := by rw [inv_mul_cancel]; exact h1
    have hcomp : ContinuousAt (fun g : G ↦ φ (g₀⁻¹ * g)) g₀ :=
      h1'.comp (continuous_const.mul continuous_id).continuousAt
    filter_upwards [Metric.tendsto_nhds.mp hcomp.tendsto (ε ^ 2 / (2 * (φ 1).re))
      (by positivity)] with g hg
    rw [dist_eq_norm] at hg ⊢; simp only [inv_mul_cancel] at hg
    have hre : (φ 1).re - (φ (g₀⁻¹ * g)).re ≤ ‖φ (g₀⁻¹ * g) - φ 1‖ := by
      rw [show (φ 1).re - (φ (g₀⁻¹ * g)).re = -(φ (g₀⁻¹ * g) - φ 1).re by simp]
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have hlt : ‖φ g - φ g₀‖ ^ 2 < ε ^ 2 :=
      (hφ.norm_sub_sq_le g g₀).trans_lt <| (mul_le_mul_of_nonneg_left hre (by positivity)).trans_lt
        (by calc 2 * (φ 1).re * ‖φ (g₀⁻¹ * g) - φ 1‖
              < 2 * (φ 1).re * (ε ^ 2 / (2 * (φ 1).re)) := by gcongr
            _ = ε ^ 2 := by field_simp [hpos.ne'])
    nlinarith [norm_nonneg (φ g - φ g₀)]

/-- Positive-definite domination preserves continuity: if $\psi$ and $\varphi - \psi$ are
positive-definite and $\varphi$ is continuous at $1$, then $\psi$ is continuous everywhere. -/
theorem IsGroupPosDef.continuous_of_dom [TopologicalSpace G] [IsTopologicalGroup G]
    {φ ψ : G → ℂ} (hψ : IsGroupPosDef ψ) (hsub : IsGroupPosDef (φ - ψ))
    (h1 : ContinuousAt φ 1) : Continuous ψ := by
  refine hψ.continuous_of_continuousAt_one ?_
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  by_cases h0 : (ψ 1).re = 0
  · exact Filter.Eventually.of_forall fun g ↦ by
      simpa [fun x ↦ hψ.eq_zero_of_one_eq_zero (by rw [hψ.one_eq_ofReal_re, h0]; simp) x] using hε
  · have hpos : 0 < (ψ 1).re := lt_of_le_of_ne hψ.one_re_nonneg (Ne.symm h0)
    filter_upwards [Metric.tendsto_nhds.mp h1.tendsto (ε ^ 2 / (2 * (ψ 1).re))
      (by positivity)] with g hg
    rw [dist_eq_norm] at hg ⊢
    have hdom : (ψ 1).re - (ψ g).re ≤ (φ 1).re - (φ g).re := by
      have := hsub.re_le_one_re g; simp only [Pi.sub_apply, Complex.sub_re] at this; linarith
    have hre : (φ 1).re - (φ g).re ≤ ‖φ g - φ 1‖ := by
      rw [show (φ 1).re - (φ g).re = -(φ g - φ 1).re by simp]
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have hkr := hψ.norm_sub_sq_le g 1; simp only [inv_one, one_mul] at hkr
    have hlt : ‖ψ g - ψ 1‖ ^ 2 < ε ^ 2 := by
      calc ‖ψ g - ψ 1‖ ^ 2 ≤ 2 * (ψ 1).re * ((ψ 1).re - (ψ g).re) := hkr
        _ ≤ 2 * (ψ 1).re * ‖φ g - φ 1‖ := by gcongr; exact hdom.trans hre
        _ < 2 * (ψ 1).re * (ε ^ 2 / (2 * (ψ 1).re)) := by gcongr
        _ = ε ^ 2 := by field_simp [hpos.ne']
    nlinarith [norm_nonneg (ψ g - ψ 1)]

/-- Strong continuity of the GNS representation when $\varphi$ is continuous at $1$. -/
theorem isStronglyContinuousRep_gnsRep [TopologicalSpace G] [IsTopologicalGroup G]
    {φ : G → ℂ} (hφ : IsGroupPosDef φ) (hcont : ContinuousAt φ 1) :
    IsStronglyContinuousRep (gnsRep hφ) := by
  have hπ := isUnitary_gnsRep hφ
  refine isStronglyContinuousRep_of_continuousAt_one hπ fun v ↦ ?_
  let S : Submodule ℂ (gnsHilbertSpace hφ) :=
    { carrier := {w | ContinuousAt (fun g : G ↦ gnsRep hφ g w) 1}
      zero_mem' := by simp only [Set.mem_ofPred, map_zero]; exact continuousAt_const
      add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred, map_add]; exact ha.add hb
      smul_mem' := fun c _ ha ↦ by simp only [Set.mem_ofPred, map_smul]; exact ha.const_smul c }
  have hS_closed : IsClosed (S : Set (gnsHilbertSpace hφ)) := by
    refine closure_subset_iff_isClosed.mp fun w hw ↦ ?_
    rw [Metric.mem_closure_iff] at hw
    rw [SetLike.mem_coe, show w ∈ S ↔ ContinuousAt (fun g : G ↦ gnsRep hφ g w) 1 from Iff.rfl,
      ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨u, huS, hwu⟩ := hw (ε / 3) (by positivity)
    have hu_cont : ContinuousAt (fun g : G ↦ gnsRep hφ g u) 1 := huS
    filter_upwards [Metric.tendsto_nhds.mp hu_cont.tendsto (ε / 3) (by positivity)] with g hgu
    rw [dist_eq_norm] at hwu hgu ⊢
    rw [show gnsRep hφ g w - gnsRep hφ 1 w =
      gnsRep hφ g (w - u) + (gnsRep hφ g u - gnsRep hφ 1 u) + gnsRep hφ 1 (u - w) by simp [map_sub]]
    have htr : ‖gnsRep hφ g (w - u) + (gnsRep hφ g u - gnsRep hφ 1 u) + gnsRep hφ 1 (u - w)‖ ≤
        ‖w - u‖ + ‖gnsRep hφ g u - gnsRep hφ 1 u‖ + ‖w - u‖ :=
      (norm_add_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans <| by
        rw [hπ.norm_map, hπ.norm_map, norm_sub_rev u w]
    linarith
  refine (Submodule.topologicalClosure_minimal _ ?_ hS_closed)
    (by rw [gnsCyclicVec_dense hφ]; trivial)
  rw [Submodule.span_le]; rintro _ ⟨h, rfl⟩
  change ContinuousAt (fun g : G ↦ gnsRep hφ g (gnsRep hφ h (gnsCyclicVec hφ))) 1
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hcont' : ContinuousAt φ (h⁻¹ * 1 * h) := by simp [hcont]
  have hconj_cont : ContinuousAt (fun g : G ↦ φ (h⁻¹ * g * h)) 1 :=
    hcont'.comp (f := fun g : G ↦ h⁻¹ * g * h)
      (((continuous_const.mul continuous_id).mul continuous_const).continuousAt)
  filter_upwards [Metric.tendsto_nhds.mp hconj_cont.tendsto (ε ^ 2 / 2) (by positivity)] with g hg
  rw [dist_eq_norm] at hg ⊢; simp only [mul_one, inv_mul_cancel] at hg
  have hsq : ‖gnsRep hφ g (gnsRep hφ h (gnsCyclicVec hφ)) -
      gnsRep hφ 1 (gnsRep hφ h (gnsCyclicVec hφ))‖ ^ 2 =
      2 * ((φ 1).re - (φ (h⁻¹ * g * h)).re) := by
    rw [norm_sub_sq (𝕜 := ℂ), hπ.norm_map, hπ.norm_map, hπ.norm_map, hπ.norm_map,
      norm_gnsCyclicVec_sq hφ]
    have hinner : ⟪gnsRep hφ g (gnsRep hφ h (gnsCyclicVec hφ)),
        gnsRep hφ 1 (gnsRep hφ h (gnsCyclicVec hφ))⟫_ℂ = φ (h⁻¹ * g * h) := by
      have hmul : gnsRep hφ g (gnsRep hφ h (gnsCyclicVec hφ)) =
          gnsRep hφ (g * h) (gnsCyclicVec hφ) := by rw [map_mul]; rfl
      rw [map_one, one_apply_eq_self, hmul,
        inner_gnsRep_gnsCyclicVec hφ (g * h) h, mul_assoc]
    rw [show RCLike.re ⟪gnsRep hφ g (gnsRep hφ h (gnsCyclicVec hφ)),
      gnsRep hφ 1 (gnsRep hφ h (gnsCyclicVec hφ))⟫_ℂ = (φ (h⁻¹ * g * h)).re by rw [hinner]; rfl]
    ring
  have hre : (φ 1).re - (φ (h⁻¹ * g * h)).re ≤ ‖φ (h⁻¹ * g * h) - φ 1‖ := by
    rw [show (φ 1).re - (φ (h⁻¹ * g * h)).re = -(φ (h⁻¹ * g * h) - φ 1).re by simp]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  nlinarith [norm_nonneg (gnsRep hφ g (gnsRep hφ h (gnsCyclicVec hφ)) -
    gnsRep hφ 1 (gnsRep hφ h (gnsCyclicVec hφ)))]

private lemma conj_inner_of_diag {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ G V} {η : V} {φ : G → ℂ} (hreal : ∀ g, diagMatrixCoeff π η g = φ g)
    (g : G) : ⟪η, π g η⟫_ℂ = starRingEnd ℂ (φ g) := by
  rw [← inner_conj_symm]; exact congrArg (starRingEnd ℂ) (hreal g)

section GNSUnitaryEquiv
variable {φ : G → ℂ} (hφ : IsGroupPosDef φ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) (η : V)
  (hreal : ∀ g, diagMatrixCoeff π η g = φ g)
  (hcyc : (Submodule.span ℂ (Set.range fun g : G ↦ π g η)).topologicalClosure = ⊤)
/-- Canonical GNS unitary equivalence between `gnsRep hφ` and any cyclic unitary representation
realizing the same positive-definite function $\varphi$. -/
noncomputable def gnsUnitaryEquiv : gnsHilbertSpace hφ ≃ₗᵢ[ℂ] V :=
  Matrix.PosSemidef.gnsEquiv (φ := fun x ↦ starRingEnd ℂ (φ x))
    hφ.posSemidef_conj_kernel hπ (conj_inner_of_diag hreal) hcyc

theorem gnsUnitaryEquiv_cyclicVec : gnsUnitaryEquiv hφ hπ η hreal hcyc (gnsCyclicVec hφ) = η := by
  simp [gnsUnitaryEquiv, gnsCyclicVec]

theorem gnsUnitaryEquiv_intertwines (g : G) (x : gnsHilbertSpace hφ) :
    gnsUnitaryEquiv hφ hπ η hreal hcyc (gnsRep hφ g x) =
      π g (gnsUnitaryEquiv hφ hπ η hreal hcyc x) :=
  Matrix.PosSemidef.gnsEquiv_gnsRepresentation (φ := fun x ↦ starRingEnd ℂ (φ x))
    hφ.posSemidef_conj_kernel hπ (conj_inner_of_diag hreal) hcyc g x

theorem gnsUnitaryEquiv_unique (U : gnsHilbertSpace hφ ≃ₗᵢ[ℂ] V)
    (hU_vec : U (gnsCyclicVec hφ) = η) (hU_int : ∀ g x, U (gnsRep hφ g x) = π g (U x)) :
    U = gnsUnitaryEquiv hφ hπ η hreal hcyc := by
  ext x
  have hT : U.toLinearIsometry = Matrix.PosSemidef.gnsIsometry (φ := fun x ↦ starRingEnd ℂ (φ x))
      hφ.posSemidef_conj_kernel hπ (conj_inner_of_diag hreal) := by
    refine Matrix.PosSemidef.eq_gnsIsometry (φ := fun x ↦ starRingEnd ℂ (φ x))
      hφ.posSemidef_conj_kernel hπ (conj_inner_of_diag hreal) U.toLinearIsometry fun g ↦ ?_
    change U (Matrix.PosSemidef.gnsVector (φ := fun x ↦ starRingEnd ℂ (φ x))
      hφ.posSemidef_conj_kernel g) = π g η
    rw [← Matrix.PosSemidef.gnsRepresentation_gnsVector_one (φ := fun x ↦ starRingEnd ℂ (φ x))
      hφ.posSemidef_conj_kernel g]
    exact (hU_int g (gnsCyclicVec hφ)).trans (by rw [hU_vec])
  change U.toLinearIsometry x = _; rw [hT]
  exact (congrFun (Matrix.PosSemidef.coe_gnsEquiv (φ := fun x ↦ starRingEnd ℂ (φ x))
    hφ.posSemidef_conj_kernel hπ (conj_inner_of_diag hreal) hcyc) x).symm

include hπ η hreal hcyc in
theorem isUnitarilyEquivRep_gnsRep_of_cyclic : IsUnitarilyEquivRep (gnsRep hφ) π :=
  ⟨gnsUnitaryEquiv hφ hπ η hreal hcyc, gnsUnitaryEquiv_intertwines hφ hπ η hreal hcyc⟩
end GNSUnitaryEquiv
end GNSConstruction

/-! ### Continuous positive-definite cones and headline realization theorems -/

section ContinuousPosDefCone

/-- The convex cone $\mathcal{P}(G)$ of continuous positive-definite functions on $G$. -/
def ContinuousPosDef (G : Type*) [Group G] [TopologicalSpace G] : Set (G → ℂ) :=
  {φ | Continuous φ ∧ IsGroupPosDef φ}

lemma continuousPosDef_def (G : Type*) [Group G] [TopologicalSpace G] :
    ContinuousPosDef G = {φ | Continuous φ ∧ IsGroupPosDef φ} := by rfl

/-- The convex set $\mathcal{P}_1(G)$ of normalized continuous positive-definite functions
($\varphi(1) = 1$). -/
def NormalizedContinuousPosDef (G : Type*) [Group G] [TopologicalSpace G] : Set (G → ℂ) :=
  {φ ∈ ContinuousPosDef G | φ 1 = 1}

lemma normalizedContinuousPosDef_def (G : Type*) [Group G] [TopologicalSpace G] :
    NormalizedContinuousPosDef G = {φ ∈ ContinuousPosDef G | φ 1 = 1} := by rfl

/-- The convex set $\mathcal{P}_{\le 1}(G)$ of sub-normalized continuous positive-definite
functions ($\mathrm{Re}\varphi(1) \le 1$). -/
def ContinuousPosDefLeOne (G : Type*) [Group G] [TopologicalSpace G] : Set (G → ℂ) :=
  {φ ∈ ContinuousPosDef G | (φ 1).re ≤ 1}

lemma continuousPosDefLeOne_def (G : Type*) [Group G] [TopologicalSpace G] :
    ContinuousPosDefLeOne G = {φ ∈ ContinuousPosDef G | (φ 1).re ≤ 1} := by rfl

variable {G : Type u} [Group G] [TopologicalSpace G]
@[simp, grind =]
theorem mem_continuousPosDef_iff {φ : G → ℂ} :
    φ ∈ ContinuousPosDef G ↔ Continuous φ ∧ IsGroupPosDef φ := by rfl

@[simp, grind =]
theorem mem_normalizedContinuousPosDef_iff {φ : G → ℂ} :
    φ ∈ NormalizedContinuousPosDef G ↔ Continuous φ ∧ IsGroupPosDef φ ∧ φ 1 = 1 := by
  simp [NormalizedContinuousPosDef, ContinuousPosDef, and_assoc]

@[simp, grind =]
theorem mem_continuousPosDefLeOne_iff {φ : G → ℂ} :
    φ ∈ ContinuousPosDefLeOne G ↔ Continuous φ ∧ IsGroupPosDef φ ∧ (φ 1).re ≤ 1 := by
  simp [ContinuousPosDefLeOne, ContinuousPosDef, and_assoc]

theorem zero_mem_continuousPosDef : (0 : G → ℂ) ∈ ContinuousPosDef G :=
  ⟨continuous_const, isGroupPosDef_zero⟩

theorem const_one_mem_normalizedContinuousPosDef :
    (fun _ : G ↦ (1 : ℂ)) ∈ NormalizedContinuousPosDef G :=
  ⟨⟨continuous_const, isGroupPosDef_const zero_le_one⟩, rfl⟩

theorem ContinuousPosDef.add {φ ψ : G → ℂ} (hφ : φ ∈ ContinuousPosDef G)
    (hψ : ψ ∈ ContinuousPosDef G) : (φ + ψ) ∈ ContinuousPosDef G := ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩

theorem ContinuousPosDef.real_smul {r : ℝ} (hr : 0 ≤ r) {φ : G → ℂ}
    (hφ : φ ∈ ContinuousPosDef G) : (r • φ) ∈ ContinuousPosDef G :=
  ⟨continuous_const.smul hφ.1, by
    simpa [show (r • φ) = fun g ↦ (r : ℂ) * φ g by ext g; simp [Complex.real_smul]] using
      hφ.2.real_smul hr⟩

theorem ContinuousPosDef.mul {φ ψ : G → ℂ} (hφ : φ ∈ ContinuousPosDef G)
    (hψ : ψ ∈ ContinuousPosDef G) : (fun g ↦ φ g * ψ g) ∈ ContinuousPosDef G :=
  ⟨hφ.1.mul hψ.1, hφ.2.mul hψ.2⟩

theorem ContinuousPosDef.conj {φ : G → ℂ} (hφ : φ ∈ ContinuousPosDef G) :
    (fun g ↦ starRingEnd ℂ (φ g)) ∈ ContinuousPosDef G :=
  ⟨Complex.continuous_conj.comp hφ.1, hφ.2.conj⟩

theorem ContinuousPosDef.inv [ContinuousInv G] {φ : G → ℂ} (hφ : φ ∈ ContinuousPosDef G) :
    (fun g ↦ φ g⁻¹) ∈ ContinuousPosDef G := ⟨hφ.1.comp continuous_inv, hφ.2.inv⟩

theorem convex_continuousPosDef : Convex ℝ (ContinuousPosDef G) :=
  fun _ hφ _ hψ _ _ ha hb _ ↦ ContinuousPosDef.add (ContinuousPosDef.real_smul ha hφ)
    (ContinuousPosDef.real_smul hb hψ)

theorem convex_normalizedContinuousPosDef : Convex ℝ (NormalizedContinuousPosDef G) := by
  intro φ hφ ψ hψ a b ha hb hab
  refine ⟨convex_continuousPosDef hφ.1 hψ.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, hφ.2, hψ.2, mul_one]
  exact_mod_cast hab

theorem convex_continuousPosDefLeOne : Convex ℝ (ContinuousPosDefLeOne G) := by
  intro φ hφ ψ hψ a b ha hb hab
  refine ⟨convex_continuousPosDef hφ.1 hψ.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [hφ.2, hψ.2]

theorem zero_mem_extremePoints_continuousPosDefLeOne :
    (0 : G → ℂ) ∈ (ContinuousPosDefLeOne G).extremePoints ℝ := by
  refine ⟨⟨zero_mem_continuousPosDef, by simp⟩, fun φ hφ ψ hψ ⟨a, b, ha, hb, _, hab⟩ ↦ ?_⟩
  have hre := congrArg Complex.re (congrFun hab 1)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.zero_re] at hre
  have hφ1 : (φ 1).re = 0 := by nlinarith [hφ.1.2.one_re_nonneg, hψ.1.2.one_re_nonneg]
  exact funext fun g ↦ hφ.1.2.eq_zero_of_one_eq_zero (by rw [hφ.1.2.one_eq_ofReal_re, hφ1]; simp) g

/-- Extreme points of the sub-normalized cone $\mathcal{P}_{\le 1}(G)$ are precisely $\{0\}$
together with the extreme points of $\mathcal{P}_1(G)$. -/
theorem extremePoints_continuousPosDefLeOne_eq :
    (ContinuousPosDefLeOne G).extremePoints ℝ =
      insert (0 : G → ℂ) ((NormalizedContinuousPosDef G).extremePoints ℝ) := by
  ext φ; constructor
  · intro hφ
    by_cases h0 : φ = 0
    · exact Or.inl h0
    · right
      have hre_pos : 0 < (φ 1).re := lt_of_le_of_ne hφ.1.1.2.one_re_nonneg fun heq ↦ h0 <|
        funext fun g ↦
          hφ.1.1.2.eq_zero_of_one_eq_zero (by rw [hφ.1.1.2.one_eq_ofReal_re, ← heq]; simp) g
      have hre_eq : (φ 1).re = 1 := by
        by_contra hne
        have hlt : (φ 1).re < 1 := lt_of_le_of_ne hφ.1.2 hne
        let ψ : G → ℂ := (φ 1).re⁻¹ • φ
        have hψ : ψ ∈ ContinuousPosDefLeOne G :=
          ⟨ContinuousPosDef.real_smul (inv_nonneg.mpr hre_pos.le) hφ.1.1, by
            simp [ψ, Complex.real_smul, inv_mul_cancel₀ hre_pos.ne']⟩
        have hseg : φ ∈ openSegment ℝ (0 : G → ℂ) ψ :=
          ⟨1 - (φ 1).re, (φ 1).re, by linarith, hre_pos, by ring, by
            ext g; simp [ψ, smul_smul, mul_inv_cancel₀ hre_pos.ne']⟩
        exact h0 (hφ.2 ⟨zero_mem_continuousPosDef, by simp⟩ hψ hseg).symm
      exact ⟨⟨hφ.1.1, by rw [hφ.1.1.2.one_eq_ofReal_re, hre_eq]; simp⟩, fun ψ₁ hψ₁ ψ₂ hψ₂ hseg ↦
        hφ.2 ⟨hψ₁.1, by simp [hψ₁.2]⟩ ⟨hψ₂.1, by simp [hψ₂.2]⟩ hseg⟩
  · rintro (rfl | hφ)
    · exact zero_mem_extremePoints_continuousPosDefLeOne
    · refine ⟨⟨hφ.1.1, by simp [hφ.1.2]⟩, fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
      have h1 := congrArg Complex.re (congrFun heq 1)
      simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hφ.1.2, Complex.one_re] at h1
      have hψ₁1 : (ψ₁ 1).re = 1 := by nlinarith [hψ₁.2, hψ₂.2]
      have hψ₂1 : (ψ₂ 1).re = 1 := by nlinarith [hψ₁.2, hψ₂.2]
      exact hφ.2 ⟨hψ₁.1, by rw [hψ₁.1.2.one_eq_ofReal_re, hψ₁1]; simp⟩
        ⟨hψ₂.1, by rw [hψ₂.1.2.one_eq_ofReal_re, hψ₂1]; simp⟩ ⟨a, b, ha, hb, hab, heq⟩

/-- **Headline Theorem 1 (Matrix Coefficient Package)**: every diagonal matrix coefficient
$\varphi_{\pi,\xi}(g) = \langle \pi(g)\xi, \xi \rangle$ of a strongly continuous unitary
representation $\pi$ of a topological group $G$ belongs to $\mathcal{P}(G)$, obeys Hermitian
inversion symmetry $\varphi_{\pi,\xi}(g^{-1}) = \overline{\varphi_{\pi,\xi}(g)}$, and satisfies
$|\varphi_{\pi,\xi}(g)| \le \|\xi\|^2 = \varphi_{\pi,\xi}(1)$. -/
theorem matrixCoefficient_continuousPosDef_normBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (hcont : IsStronglyContinuousRep π) (ξ : H) :
    diagMatrixCoeff π ξ ∈ ContinuousPosDef G ∧
      (∀ g : G, diagMatrixCoeff π ξ g⁻¹ = starRingEnd ℂ (diagMatrixCoeff π ξ g)) ∧
      (∀ g : G, ‖diagMatrixCoeff π ξ g‖ ≤ ‖ξ‖ ^ 2) ∧
      diagMatrixCoeff π ξ 1 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) :=
  ⟨⟨continuous_diagMatrixCoeff hcont ξ, isGroupPosDef_diagMatrixCoeff hπ ξ⟩,
    diagMatrixCoeff_inv hπ ξ, norm_diagMatrixCoeff_le hπ ξ, diagMatrixCoeff_one π ξ⟩

/-- **Headline Theorem 2 (GNS Cyclic Unitary Realization & Uniqueness)**: every continuous
positive-definite function $\varphi \in \mathcal{P}(G)$ on a topological group $G$ is realized as
$\varphi(g) = \langle \pi_\varphi(g)\xi_\varphi, \xi_\varphi \rangle$ for a strongly continuous
cyclic unitary representation $(\mathcal{H}_\varphi, \pi_\varphi, \xi_\varphi)$ that is unique up
to a unique unitary intertwiner preserving the cyclic vector. -/
theorem posDefFunction_gnsCyclicUnitary_realization [IsTopologicalGroup G] {φ : G → ℂ}
    (hφ : φ ∈ ContinuousPosDef G) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : ContRepresentation ℂ G H) (ξ : H),
      π.IsUnitary ∧ IsStronglyContinuousRep π ∧
      (∀ g : G, diagMatrixCoeff π ξ g = φ g) ∧
      (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)).topologicalClosure = ⊤ ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : ContRepresentation ℂ G V) (η : V),
        ρ.IsUnitary → (∀ g : G, diagMatrixCoeff ρ η g = φ g) →
        (Submodule.span ℂ (Set.range fun g : G ↦ ρ g η)).topologicalClosure = ⊤ →
        ∃! U : H ≃ₗᵢ[ℂ] V, U ξ = η ∧ ∀ (g : G) (x : H), U (π g x) = ρ g (U x) :=
  ⟨gnsHilbertSpace hφ.2, inferInstance, inferInstance, inferInstance,
    gnsRep hφ.2, gnsCyclicVec hφ.2, isUnitary_gnsRep hφ.2,
    isStronglyContinuousRep_gnsRep hφ.2 hφ.1.continuousAt,
    diagMatrixCoeff_gnsRep_gnsCyclicVec hφ.2, gnsCyclicVec_dense hφ.2,
    fun _ _ _ _ _ _ hρ hreal hcyc ↦
      ⟨gnsUnitaryEquiv hφ.2 hρ _ hreal hcyc,
        ⟨gnsUnitaryEquiv_cyclicVec hφ.2 hρ _ hreal hcyc,
          gnsUnitaryEquiv_intertwines hφ.2 hρ _ hreal hcyc⟩,
        fun U ⟨hU_vec, hU_int⟩ ↦ gnsUnitaryEquiv_unique hφ.2 hρ _ hreal hcyc U hU_vec hU_int⟩⟩

end ContinuousPosDefCone

/-! ### Radon-Nikodym domination and Schur's extreme-point bijection -/

section RadonNikodymAndSchur

variable {G : Type u} [Group G]
private lemma isGroupPosDef_re_sum_swap {ψ : G → ℂ} (hψ : IsGroupPosDef ψ) (f : G →₀ ℂ) :
    0 ≤ (∑ g ∈ f.support, ∑ h ∈ f.support,
      starRingEnd ℂ (f g) * f h * ψ (h⁻¹ * g)).re := by
  have hre : 0 ≤ (∑ i : f.support, ∑ j : f.support,
      starRingEnd ℂ (f i.1) * f j.1 * starRingEnd ℂ (ψ (i.1⁻¹ * j.1))).re :=
    (Complex.le_def.mp (isGroupPosDef_sum_fintype hψ.conj (fun x : f.support ↦ x.1)
      (fun x : f.support ↦ f x.1))).1
  rwa [show (∑ i : f.support, ∑ j : f.support,
        starRingEnd ℂ (f i.1) * f j.1 * starRingEnd ℂ (ψ (i.1⁻¹ * j.1))) =
      ∑ g ∈ f.support, ∑ h ∈ f.support, starRingEnd ℂ (f g) * f h * ψ (h⁻¹ * g) by
    calc (∑ i : f.support, ∑ j : f.support,
          starRingEnd ℂ (f i.1) * f j.1 * starRingEnd ℂ (ψ (i.1⁻¹ * j.1)))
        = ∑ i : f.support, ∑ h ∈ f.support,
            starRingEnd ℂ (f i.1) * f h * starRingEnd ℂ (ψ (i.1⁻¹ * h)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort f.support
            (fun h ↦ starRingEnd ℂ (f i.1) * f h * starRingEnd ℂ (ψ (i.1⁻¹ * h)))
      _ = ∑ g ∈ f.support, ∑ h ∈ f.support,
            starRingEnd ℂ (f g) * f h * starRingEnd ℂ (ψ (g⁻¹ * h)) :=
          Finset.sum_coe_sort f.support
            (fun g ↦ ∑ h ∈ f.support,
              starRingEnd ℂ (f g) * f h * starRingEnd ℂ (ψ (g⁻¹ * h)))
      _ = _ := Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by
          rw [← hψ.inv_eq_conj]; congr 2; group] at hre

private lemma norm_linearCombination_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (ξ : H) (f : G →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun g : G ↦ π g ξ) f‖ ^ 2 =
      (∑ g ∈ f.support, ∑ h ∈ f.support,
        starRingEnd ℂ (f g) * f h * diagMatrixCoeff π ξ (h⁻¹ * g)).re := by
  have hsq : ((‖Finsupp.linearCombination ℂ (fun g : G ↦ π g ξ) f‖ ^ 2 : ℝ) : ℂ) =
      ⟪Finsupp.linearCombination ℂ (fun g : G ↦ π g ξ) f,
        Finsupp.linearCombination ℂ (fun g : G ↦ π g ξ) f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner] at hsq
  simp_rw [inner_sum, inner_smul_left, inner_smul_right] at hsq
  have hre := congrArg Complex.re hsq; simp only [Complex.ofReal_re] at hre
  rw [Finsupp.linearCombination_apply, Finsupp.sum, hre]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hinner : ⟪π g ξ, π h ξ⟫_ℂ = diagMatrixCoeff π ξ (h⁻¹ * g) := by
    rw [hπ.inner_map_right]; change ⟪π h⁻¹ (π g ξ), ξ⟫_ℂ = _
    rw [show π h⁻¹ (π g ξ) = π (h⁻¹ * g) ξ by rw [map_mul]; rfl]; rfl
  rw [hinner]; ring

/-- **Radon-Nikodym domination for positive-definite functions**: if $\pi$ is a unitary
representation with cyclic vector $\xi$ realizing $\varphi(g) = \langle \pi(g)\xi, \xi \rangle$,
and $\psi$ is a positive-definite function dominated by $\varphi$ in the sense that
$\varphi - \psi$ is positive-definite, then there exists a bounded self-adjoint positive
contraction $T \in \pi(G)'$ such that $\psi(g) = \langle \pi(g) T\xi, \xi \rangle$ for all
$g \in G$. -/
theorem exists_intertwiner_of_posDef_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (ξ : H)
    (hcyc : (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)).topologicalClosure = ⊤)
    {ψ : G → ℂ} (hψ : IsGroupPosDef ψ)
    (hsub : IsGroupPosDef (diagMatrixCoeff π ξ - ψ)) :
    ∃ T : H →L[ℂ] H,
      (∀ g : G, T ∘L π g = π g ∘L T) ∧
      (∀ x y : H, ⟪x, T y⟫_ℂ = ⟪T x, y⟫_ℂ) ∧
      (∀ x : H, 0 ≤ ⟪x, T x⟫_ℂ ∧ (⟪x, T x⟫_ℂ).re ≤ ‖x‖ ^ 2) ∧
      (∀ g : G, ψ g = ⟪π g (T ξ), ξ⟫_ℂ) := by
  let Hψ := gnsHilbertSpace hψ; let πψ := gnsRep hψ; let ξψ := gnsCyclicVec hψ
  have hπψ := isUnitary_gnsRep hψ
  let L₁ : (G →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun g : G ↦ π g ξ)
  let L₂ : (G →₀ ℂ) →ₗ[ℂ] Hψ := Finsupp.linearCombination ℂ (fun g : G ↦ πψ g ξψ)
  have hnorm_le : ∀ f : G →₀ ℂ, ‖L₂ f‖ ≤ ‖L₁ f‖ := fun f ↦ by
    have h1 := norm_linearCombination_sq hπψ ξψ f
    dsimp only [πψ, ξψ] at h1
    simp_rw [diagMatrixCoeff_gnsRep_gnsCyclicVec hψ] at h1
    have h2 := norm_linearCombination_sq hπ ξ f
    have hdiff := isGroupPosDef_re_sum_swap hsub f
    rw [show (∑ g ∈ f.support, ∑ h ∈ f.support,
          starRingEnd ℂ (f g) * f h * (diagMatrixCoeff π ξ - ψ) (h⁻¹ * g)).re =
        ‖L₁ f‖ ^ 2 - ‖L₂ f‖ ^ 2 by
      rw [h2, h1, ← Complex.sub_re]; congr 1
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]] at hdiff
    nlinarith [norm_nonneg (L₂ f), norm_nonneg (L₁ f)]
  let D : Submodule ℂ H := LinearMap.range L₁
  have hD_dense : Dense (D : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      show D = Submodule.span ℂ (Set.range fun g : G ↦ π g ξ) from
        Finsupp.range_linearCombination ℂ]
    exact hcyc
  have hker : LinearMap.ker L₁ ≤ LinearMap.ker L₂ := fun f hf ↦ by
    rw [LinearMap.mem_ker] at hf ⊢
    exact norm_le_zero_iff.mp (by simpa [hf] using hnorm_le f)
  let R₀_lin : D →ₗ[ℂ] Hψ :=
    { toFun := fun v ↦ L₂ v.2.choose
      map_add' := fun v w ↦ sub_eq_zero.mp <| by
        rw [← map_add, ← map_sub]
        exact hker (by simp [v.2.choose_spec, w.2.choose_spec, (v + w).2.choose_spec])
      map_smul' := fun c v ↦ sub_eq_zero.mp <| by
        rw [← map_smul, ← map_sub]
        exact hker (by simp [v.2.choose_spec, (c • v).2.choose_spec]) }
  have hR₀_apply : ∀ f : G →₀ ℂ, R₀_lin ⟨L₁ f, LinearMap.mem_range_self L₁ f⟩ = L₂ f := fun f ↦
    sub_eq_zero.mp <| by
      change L₂ (LinearMap.mem_range_self L₁ f).choose - L₂ f = 0
      rw [← map_sub]; exact hker (by simp [(LinearMap.mem_range_self L₁ f).choose_spec])
  have hR₀_bound : ∀ v : D, ‖R₀_lin v‖ ≤ 1 * ‖v‖ := fun v ↦ by
    rw [one_mul]; exact (hnorm_le v.2.choose).trans_eq (by rw [v.2.choose_spec]; rfl)
  let R₀ : D →L[ℂ] Hψ := R₀_lin.mkContinuous 1 hR₀_bound
  have hDR : DenseRange (D.subtypeL : D → H) := by
    rwa [DenseRange, show Set.range (D.subtypeL : D → H) = (D : Set H) by ext x; simp]
  let R : H →L[ℂ] Hψ := R₀.extend D.subtypeL
  have hR_coe : ∀ v : D, R v = R₀ v :=
    ContinuousLinearMap.extend_eq R₀ hDR ⟨rfl⟩
  have hR_orbit : ∀ g : G, R (π g ξ) = πψ g ξψ := fun g ↦ by
    have hmem : π g ξ ∈ D := ⟨Finsupp.single g 1, by simp [L₁]⟩
    have hv : (⟨π g ξ, hmem⟩ : D) = ⟨L₁ (Finsupp.single g 1),
        LinearMap.mem_range_self L₁ (Finsupp.single g 1)⟩ := Subtype.ext (by simp [L₁])
    calc R (π g ξ) = R₀ ⟨π g ξ, hmem⟩ := hR_coe ⟨π g ξ, hmem⟩
      _ = R₀_lin ⟨L₁ (Finsupp.single g 1), LinearMap.mem_range_self L₁ _⟩ := by rw [hv]; rfl
      _ = L₂ (Finsupp.single g 1) := hR₀_apply _
      _ = πψ g ξψ := by simp [L₂]
  have hR_norm : ∀ x : H, ‖R x‖ ≤ ‖x‖ := fun x ↦ closure_minimal (fun y hy ↦ by
    lift y to D using hy; change ‖R y‖ ≤ ‖(y : H)‖; rw [hR_coe y]
    exact (show ‖R₀ y‖ ≤ 1 * ‖(y : H)‖ from hR₀_bound y).trans_eq (one_mul _))
    (isClosed_le (continuous_norm.comp R.continuous) continuous_norm) (hD_dense x)
  have hR_int : ∀ g : G, R ∘L π g = πψ g ∘L R := fun g ↦ ContinuousLinearMap.ext fun y ↦ by
    refine closure_minimal ?_ (isClosed_eq (R ∘L π g).continuous (πψ g ∘L R).continuous)
      (hD_dense y)
    rintro _ ⟨f, rfl⟩
    change R (π g (L₁ f)) = πψ g (R (L₁ f))
    simp only [L₁, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have h1 : π g (π h ξ) = π (g * h) ξ := by rw [map_mul]; rfl
    have h2 : πψ (g * h) ξψ = πψ g (πψ h ξψ) := by rw [map_mul]; rfl
    rw [h1, hR_orbit (g * h), hR_orbit h, h2]
  let T : H →L[ℂ] H := R.adjoint ∘L R
  have hRadj_int : ∀ g : G, R.adjoint ∘L πψ g = π g ∘L R.adjoint := fun g ↦ by
    ext y; refine ext_inner_right ℂ fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_left, hπ.inner_map_left,
      ContinuousLinearMap.adjoint_inner_left, hπψ.inner_map_left]
    have h := DFunLike.congr_fun (hR_int g⁻¹) x
    simp only [ContinuousLinearMap.comp_apply] at h; rw [h]
  have hT_int : ∀ g : G, T ∘L π g = π g ∘L T := fun g ↦ by
    change (R.adjoint ∘L R) ∘L π g = π g ∘L (R.adjoint ∘L R)
    rw [ContinuousLinearMap.comp_assoc, hR_int g, ← ContinuousLinearMap.comp_assoc,
      hRadj_int g, ContinuousLinearMap.comp_assoc]
  refine ⟨T, hT_int, fun x y ↦ ?_, fun x ↦ ?_, fun g ↦ ?_⟩
  · change ⟪x, R.adjoint (R y)⟫_ℂ = ⟪R.adjoint (R x), y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  · rw [show ⟪x, T x⟫_ℂ = ((‖R x‖ ^ 2 : ℝ) : ℂ) by
      change ⟪x, R.adjoint (R x)⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow ‖R x‖ 2).symm]
    exact ⟨by rw [Complex.le_def]; exact ⟨sq_nonneg _, rfl⟩, by
      simp only [Complex.ofReal_re]; nlinarith [hR_norm x, norm_nonneg (R x), norm_nonneg x]⟩
  · have hTξ : T (π g ξ) = π g (T ξ) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hT_int g) ξ
    rw [← hTξ]
    change ψ g = ⟪R.adjoint (R (π g ξ)), ξ⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, hR_orbit g,
      show R ξ = ξψ by simpa using hR_orbit 1]
    exact (diagMatrixCoeff_gnsRep_gnsCyclicVec hψ g).symm

private lemma isGroupPosDef_of_pos_intertwiner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    {S : H →L[ℂ] H} (hS_comm : ∀ g : G, S ∘L π g = π g ∘L S)
    (hS_pos : ∀ x : H, 0 ≤ ⟪S x, x⟫_ℂ) (ξ : H) :
    IsGroupPosDef (fun g : G ↦ ⟪π g (S ξ), ξ⟫_ℂ) := fun n g c ↦ by
  let v : H := ∑ j : Fin n, starRingEnd ℂ (c j) • π (g j) ξ
  rw [show (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * ⟪π ((g i)⁻¹ * g j) (S ξ), ξ⟫_ℂ) =
      ⟪S v, v⟫_ℂ by
    simp only [v, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm := DFunLike.congr_fun (hS_comm (g j)) ξ
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    have h1 : ⟪π ((g i)⁻¹ * g j) (S ξ), ξ⟫_ℂ = ⟪S (π (g j) ξ), π (g i) ξ⟫_ℂ := by
      rw [map_mul]; change ⟪π (g i)⁻¹ (π (g j) (S ξ)), ξ⟫_ℂ = _
      rw [hπ.inner_map_left, inv_inv, ← hcomm]
    rw [h1]; ring]
  exact hS_pos v

private lemma eq_smul_id_of_sa_intertwiner_pure [TopologicalSpace G] [IsTopologicalGroup G]
    {φ : G → ℂ} (hφ : φ ∈ NormalizedContinuousPosDef G)
    (hextr : φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ)
    {A : gnsHilbertSpace (mem_normalizedContinuousPosDef_iff.mp hφ).2.1 →L[ℂ]
      gnsHilbertSpace (mem_normalizedContinuousPosDef_iff.mp hφ).2.1}
    (hA_comm : ∀ g : G, A ∘L gnsRep (mem_normalizedContinuousPosDef_iff.mp hφ).2.1 g =
      gnsRep (mem_normalizedContinuousPosDef_iff.mp hφ).2.1 g ∘L A)
    (hA_sa : A.adjoint = A) :
    ∃ r : ℝ, A = (r : ℂ) • ContinuousLinearMap.id ℂ
      (gnsHilbertSpace (mem_normalizedContinuousPosDef_iff.mp hφ).2.1) := by
  have hφ_pd : IsGroupPosDef φ := (mem_normalizedContinuousPosDef_iff.mp hφ).2.1
  let H := gnsHilbertSpace hφ_pd; let π := gnsRep hφ_pd; let ξ := gnsCyclicVec hφ_pd
  have hπ : π.IsUnitary := isUnitary_gnsRep hφ_pd
  have hcont : IsStronglyContinuousRep π :=
    isStronglyContinuousRep_gnsRep hφ_pd (mem_normalizedContinuousPosDef_iff.mp hφ).1.continuousAt
  have hre1 : (φ 1).re = 1 := by rw [(mem_normalizedContinuousPosDef_iff.mp hφ).2.2]; simp
  have hnorm_ξ : ‖ξ‖ = 1 := by
    have hsq := norm_gnsCyclicVec_sq hφ_pd; rw [hre1] at hsq; nlinarith [norm_nonneg ξ]
  let M : ℝ := 4 * (‖A‖ + 1); have hM_pos : 0 < M := by positivity
  let S : H →L[ℂ] H := ((M⁻¹ : ℝ) : ℂ) • A + ((2⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H
  have hS_comm : ∀ g : G, S ∘L π g = π g ∘L S := fun g ↦ by
    ext x
    have h : A (π g x) = π g (A x) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hA_comm g) x
    simp [S, h]
  have hA_im : ∀ x : H, (⟪A x, x⟫_ℂ).im = 0 := fun x ↦ by
    have hconj : starRingEnd ℂ ⟪A x, x⟫_ℂ = ⟪A x, x⟫_ℂ := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hA_sa]
    have him := congrArg Complex.im hconj; simp only [Complex.conj_im] at him; linarith
  have hS_bounds : ∀ x : H, (⟪S x, x⟫_ℂ).im = 0 ∧
      (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ (⟪S x, x⟫_ℂ).re ∧ (⟪S x, x⟫_ℂ).re ≤ (3 / 4 : ℝ) * ‖x‖ ^ 2 :=
        fun x ↦ by
    have hinner : ⟪S x, x⟫_ℂ =
        ((M⁻¹ : ℝ) : ℂ) * ⟪A x, x⟫_ℂ + ((2⁻¹ : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      simp [S, inner_add_left, inner_smul_left, inner_self_eq_norm_sq_to_K, map_ofNat]
    have hre_A : |(⟪A x, x⟫_ℂ).re| ≤ ‖A‖ * ‖x‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
        calc ‖A x‖ * ‖x‖ ≤ (‖A‖ * ‖x‖) * ‖x‖ := by gcongr; exact A.le_opNorm x
          _ = ‖A‖ * ‖x‖ ^ 2 := by ring
    have hM_ratio : M⁻¹ * ‖A‖ ≤ 1 / 4 := by
      rw [inv_mul_le_iff₀ hM_pos]; dsimp [M]; linarith [norm_nonneg A]
    have habs := abs_le.mp (show |M⁻¹ * (⟪A x, x⟫_ℂ).re| ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      calc M⁻¹ * |(⟪A x, x⟫_ℂ).re| ≤ M⁻¹ * (‖A‖ * ‖x‖ ^ 2) := by gcongr
        _ = (M⁻¹ * ‖A‖) * ‖x‖ ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 := by gcongr)
    rw [hinner]
    refine ⟨by simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      hA_im x, mul_zero, zero_mul, add_zero], ?_, ?_⟩ <;>
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]; linarith [habs.1, habs.2]
  let S' : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - S
  have hS'_comm : ∀ g : G, S' ∘L π g = π g ∘L S' := fun g ↦ by
    ext x
    have h : S (π g x) = π g (S x) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hS_comm g) x
    simp [S', h]
  have hS_pos : ∀ x : H, 0 ≤ ⟪S x, x⟫_ℂ := fun x ↦ by
    rw [Complex.le_def]; simp only [Complex.zero_re, Complex.zero_im]
    exact ⟨by nlinarith [sq_nonneg ‖x‖, (hS_bounds x).2.1], (hS_bounds x).1.symm⟩
  have hS'_pos : ∀ x : H, 0 ≤ ⟪S' x, x⟫_ℂ := fun x ↦ by
    rw [Complex.le_def, show ⟪S' x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) - ⟪S x, x⟫_ℂ by
      simp [S', inner_sub_left, inner_self_eq_norm_sq_to_K]]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by nlinarith [sq_nonneg ‖x‖, (hS_bounds x).2.2], by simp [(hS_bounds x).1]⟩
  let φ₁ : G → ℂ := fun g ↦ ⟪π g (S ξ), ξ⟫_ℂ; let φ₂ : G → ℂ := fun g ↦ ⟪π g (S' ξ), ξ⟫_ℂ
  let a : ℝ := (⟪S ξ, ξ⟫_ℂ).re; let b : ℝ := 1 - a
  have ha_bounds := hS_bounds ξ; rw [hnorm_ξ, one_pow, mul_one] at ha_bounds
  have ha_pos : 0 < a := by dsimp [a]; linarith [ha_bounds.2.1]
  have hb_pos : 0 < b := by dsimp [b, a]; linarith [ha_bounds.2.2]
  have hφ₁_one : φ₁ 1 = (a : ℂ) := by
    change ⟪π 1 (S ξ), ξ⟫_ℂ = (a : ℂ); simp only [map_one, one_apply_eq_self]
    exact Complex.ext rfl (by simp [ha_bounds.1])
  have hφ₂_one : φ₂ 1 = (b : ℂ) := by
    have hsub : φ₂ 1 = 1 - ⟪S ξ, ξ⟫_ℂ := by
      change ⟪π 1 (S' ξ), ξ⟫_ℂ = _
      simp [S', inner_sub_left, inner_self_eq_norm_sq_to_K, hnorm_ξ]
    rw [hsub]; exact Complex.ext (by simp [b, a]) (by simp [ha_bounds.1])
  let ψ₁ : G → ℂ := a⁻¹ • φ₁; let ψ₂ : G → ℂ := b⁻¹ • φ₂
  have hψ₁ : ψ₁ ∈ NormalizedContinuousPosDef G :=
    ⟨ContinuousPosDef.real_smul (inv_nonneg.mpr ha_pos.le)
      ⟨(hcont (S ξ)).inner continuous_const, isGroupPosDef_of_pos_intertwiner hπ hS_comm hS_pos ξ⟩,
      by simp [ψ₁, Complex.real_smul, hφ₁_one, ha_pos.ne']⟩
  have hψ₂ : ψ₂ ∈ NormalizedContinuousPosDef G :=
    ⟨ContinuousPosDef.real_smul (inv_nonneg.mpr hb_pos.le)
      ⟨(hcont (S' ξ)).inner continuous_const,
        isGroupPosDef_of_pos_intertwiner hπ hS'_comm hS'_pos ξ⟩,
      by simp [ψ₂, Complex.real_smul, hφ₂_one, hb_pos.ne']⟩
  have hseg : φ ∈ openSegment ℝ ψ₁ ψ₂ := by
    refine ⟨a, b, ha_pos, hb_pos, by ring, ?_⟩
    ext g
    simp only [Pi.add_apply, ψ₁, ψ₂, smul_smul, mul_inv_cancel₀ ha_pos.ne',
      mul_inv_cancel₀ hb_pos.ne', one_smul]
    change ⟪π g (S ξ), ξ⟫_ℂ + ⟪π g (S' ξ), ξ⟫_ℂ = φ g
    rw [← inner_add_left, ← map_add, show S ξ + S' ξ = ξ by simp [S']]
    exact diagMatrixCoeff_gnsRep_gnsCyclicVec hφ_pd g
  have hψ₁_eq : ψ₁ = φ := hextr.2 hψ₁ hψ₂ hseg
  have hS_eq_a : S = (a : ℂ) • ContinuousLinearMap.id ℂ H := by
    have hinner_orbit : ∀ g h : G, ⟪S (π g ξ), π h ξ⟫_ℂ = ⟪(a : ℂ) • (π g ξ), π h ξ⟫_ℂ := by
      intro g h; have hcomm := DFunLike.congr_fun (hS_comm g) ξ
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      have h1 : ⟪S (π g ξ), π h ξ⟫_ℂ = φ₁ (h⁻¹ * g) := by
        rw [hcomm, hπ.inner_map_right]; change ⟪π h⁻¹ (π g (S ξ)), ξ⟫_ℂ = _
        rw [show π h⁻¹ (π g (S ξ)) = π (h⁻¹ * g) (S ξ) by rw [map_mul]; rfl]
      have h2 : φ₁ (h⁻¹ * g) = (a : ℂ) * φ (h⁻¹ * g) := by
        have hg := congrFun hψ₁_eq (h⁻¹ * g); simp only [ψ₁, Pi.smul_apply, Complex.real_smul] at hg
        calc φ₁ (h⁻¹ * g) = (a : ℂ) * ((a⁻¹ : ℝ) * φ₁ (h⁻¹ * g)) := by
              rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha_pos.ne',
                Complex.ofReal_one, one_mul]
          _ = (a : ℂ) * φ (h⁻¹ * g) := by rw [hg]
      rw [h1, h2, inner_smul_left, Complex.conj_ofReal, inner_gnsRep_gnsCyclicVec hφ_pd g h]
    have hdense : Dense (Submodule.span ℂ (Set.range fun h : G ↦ π h ξ) : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr (gnsCyclicVec_dense hφ_pd)
    have hS_on_orbit : ∀ g : G, S (π g ξ) = (a : ℂ) • π g ξ := fun g ↦ by
      refine ext_inner_right ℂ fun y ↦ ?_
      have hsub : (Submodule.span ℂ (Set.range fun h : G ↦ π h ξ) : Set H) ⊆
          {z : H | ⟪S (π g ξ), z⟫_ℂ = ⟪(a : ℂ) • π g ξ, z⟫_ℂ} := fun z hz ↦
        Submodule.span_induction (by rintro _ ⟨h, rfl⟩; exact hinner_orbit g h) (by simp)
          (fun u v _ _ hu hv ↦ by
            change ⟪S (π g ξ), u + v⟫_ℂ = ⟪(a : ℂ) • π g ξ, u + v⟫_ℂ
            rw [inner_add_right, inner_add_right, hu, hv])
          (fun c u _ hu ↦ by
            change ⟪S (π g ξ), c • u⟫_ℂ = ⟪(a : ℂ) • π g ξ, c • u⟫_ℂ
            rw [inner_smul_right, inner_smul_right, hu]) hz
      exact closure_minimal hsub
        (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
        (hdense y)
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hsub : (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ) : Set H) ⊆
        {z : H | S z = (a : ℂ) • z} := fun z hz ↦
      Submodule.span_induction (by rintro _ ⟨g, rfl⟩; exact hS_on_orbit g) (by simp)
        (fun u v _ _ hu hv ↦ by
          change S (u + v) = (a : ℂ) • (u + v); rw [map_add, smul_add, hu, hv])
        (fun c u _ hu ↦ by
          change S (c • u) = (a : ℂ) • (c • u); rw [map_smul, hu, smul_comm]) hz
    exact closure_minimal hsub
      (isClosed_eq S.continuous (continuous_const_smul (a : ℂ))) (hdense x)
  refine ⟨M * (a - 2⁻¹), ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hx : ((M⁻¹ : ℝ) : ℂ) • A x + ((2⁻¹ : ℝ) : ℂ) • x = (a : ℂ) • x := by
    have h := DFunLike.congr_fun hS_eq_a x
    change ((M⁻¹ : ℝ) : ℂ) • A x + ((2⁻¹ : ℝ) : ℂ) • x = (a : ℂ) • x at h
    exact h
  have hM_eq : ((M⁻¹ : ℝ) : ℂ) • A x = ((a - 2⁻¹ : ℝ) : ℂ) • x := by
    rw [eq_sub_of_add_eq hx, ← sub_smul]; simp
  have h2 := congrArg (fun z : H ↦ (M : ℂ) • z) hM_eq
  have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  simp only [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hM_ne, one_smul] at h2
  simpa [Complex.ofReal_mul] using h2

/-- **Headline Theorem 3 (Schur Extreme-Point Bijection)**: for a normalized continuous
positive-definite function $\varphi \in \mathcal{P}_1(G)$ on a topological group $G$, $\varphi$
is a pure state (an extreme point of $\mathcal{P}_1(G)$) if and only if its GNS unitary
representation $\pi_\varphi$ is irreducible. -/
theorem pureNormalizedPosDef_iff_gnsIrreducible [TopologicalSpace G] [IsTopologicalGroup G]
    {φ : G → ℂ} (hφ : φ ∈ NormalizedContinuousPosDef G) :
    φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ ↔
      IsIrreducibleUnitaryRep (gnsRep (mem_normalizedContinuousPosDef_iff.mp hφ).2.1) := by
  have hφ_pd : IsGroupPosDef φ := (mem_normalizedContinuousPosDef_iff.mp hφ).2.1
  let H := gnsHilbertSpace hφ_pd; let π := gnsRep hφ_pd; let ξ := gnsCyclicVec hφ_pd
  have hπ : π.IsUnitary := isUnitary_gnsRep hφ_pd
  have hre1 : (φ 1).re = 1 := by rw [(mem_normalizedContinuousPosDef_iff.mp hφ).2.2]; simp
  have hnorm_ξ : ‖ξ‖ = 1 := by
    have hsq := norm_gnsCyclicVec_sq hφ_pd; rw [hre1] at hsq; nlinarith [norm_nonneg ξ]
  constructor
  · intro hextr; rw [isIrreducibleUnitaryRep_iff]
    refine ⟨⟨⟨ξ, 0, fun h0 ↦ by rw [h0, norm_zero] at hnorm_ξ; norm_num at hnorm_ξ⟩⟩, hπ, ?_⟩
    intro T hT
    have hTadj : ∀ g : G, T.adjoint ∘L π g = π g ∘L T.adjoint := fun g ↦
      ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun x ↦ by
        change ⟪T.adjoint (π g y), x⟫_ℂ = ⟪π g (T.adjoint y), x⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_left, hπ.inner_map_left,
          hπ.inner_map_left, ContinuousLinearMap.adjoint_inner_left]
        have h : T (π g⁻¹ x) = π g⁻¹ (T x) := by
          simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hT g⁻¹) x
        rw [h]
    let A : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (T + T.adjoint)
    let B : H →L[ℂ] H := (-(Complex.I / 2)) • (T - T.adjoint)
    have hT_pt : ∀ g x, T (π g x) = π g (T x) := fun g x ↦ by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hT g) x
    have hTadj_pt : ∀ g x, T.adjoint (π g x) = π g (T.adjoint x) := fun g x ↦ by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hTadj g) x
    have hA_comm : ∀ g, A ∘L π g = π g ∘L A := fun g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp [A, hT_pt g x, hTadj_pt g x]
    have hB_comm : ∀ g, B ∘L π g = π g ∘L B := fun g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp [B, hT_pt g x, hTadj_pt g x]
    have hA_sa : A.adjoint = A := ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪x, ((2 : ℂ)⁻¹) • (T y + T.adjoint y)⟫_ℂ = ⟪((2 : ℂ)⁻¹) • (T x + T.adjoint x), y⟫_ℂ
      simp only [inner_smul_right, inner_smul_left, inner_add_right, inner_add_left,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
        map_inv₀, map_ofNat]; ring
    have hB_sa : B.adjoint = B := ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪x, (-(Complex.I / 2)) • (T y - T.adjoint y)⟫_ℂ =
        ⟪(-(Complex.I / 2)) • (T x - T.adjoint x), y⟫_ℂ
      simp only [inner_smul_right, inner_smul_left, inner_sub_right, inner_sub_left,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
        map_neg, map_div₀, Complex.conj_I, map_ofNat]; ring
    obtain ⟨rA, hrA⟩ := eq_smul_id_of_sa_intertwiner_pure hφ hextr hA_comm hA_sa
    obtain ⟨rB, hrB⟩ := eq_smul_id_of_sa_intertwiner_pure hφ hextr hB_comm hB_sa
    refine ⟨(rA : ℂ) + Complex.I * (rB : ℂ), ContinuousLinearMap.ext fun x ↦ ?_⟩
    have hdecomp : T x = A x + Complex.I • B x := by
      have h1 : A x = ((2 : ℂ)⁻¹) • (T x + T.adjoint x) := by simp [A]
      have h2 : B x = (-(Complex.I / 2)) • (T x - T.adjoint x) := by simp [B]
      rw [h1, h2, smul_smul, show Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ by
        rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; ring, smul_add, smul_sub]; module
    rw [hdecomp, show A x = (rA : ℂ) • x by simpa using DFunLike.congr_fun hrA x,
      show B x = (rB : ℂ) • x by simpa using DFunLike.congr_fun hrB x]; simp [add_smul, mul_smul]
  · intro hirr; refine ⟨hφ, fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, _, heq⟩ ↦ ?_⟩
    have hψ₁_pd : IsGroupPosDef (a • ψ₁) := by
      simpa [show (a • ψ₁) = fun g ↦ (a : ℂ) * ψ₁ g by ext g; simp [Complex.real_smul]] using
        (mem_normalizedContinuousPosDef_iff.mp hψ₁).2.1.real_smul ha.le
    have hsub_pd : IsGroupPosDef (diagMatrixCoeff π ξ - a • ψ₁) := by
      rw [show diagMatrixCoeff π ξ - a • ψ₁ = b • ψ₂ by
        ext g; change diagMatrixCoeff π ξ g - (a • ψ₁) g = (b • ψ₂) g
        rw [diagMatrixCoeff_gnsRep_gnsCyclicVec, ← congrFun heq g]; simp]
      simpa [show (b • ψ₂) = fun g ↦ (b : ℂ) * ψ₂ g by ext g; simp [Complex.real_smul]] using
        (mem_normalizedContinuousPosDef_iff.mp hψ₂).2.1.real_smul hb.le
    obtain ⟨T, hT_comm, _, _, hT_rep⟩ :=
      exists_intertwiner_of_posDef_sub hπ ξ (gnsCyclicVec_dense hφ_pd) hψ₁_pd hsub_pd
    obtain ⟨c, hc⟩ := (isIrreducibleUnitaryRep_iff π).mp hirr |>.2.2 T hT_comm
    have hconj : starRingEnd ℂ c = (a : ℂ) := by
      have h1 := hT_rep 1; rw [hc] at h1
      simpa [Complex.real_smul, (mem_normalizedContinuousPosDef_iff.mp hψ₁).2.2,
        inner_smul_left, inner_self_eq_norm_sq_to_K, hnorm_ξ] using h1.symm
    ext g; have hg := hT_rep g; rw [hc] at hg
    have hg' : (a : ℂ) * ψ₁ g = (a : ℂ) * φ g := by
      have hcoef : ⟪π g ξ, ξ⟫_ℂ = φ g := diagMatrixCoeff_gnsRep_gnsCyclicVec hφ_pd g
      simpa [Complex.real_smul, map_smul, inner_smul_left, hconj, hcoef] using hg
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne') hg'

/-- Every normalized diagonal matrix coefficient of an irreducible strongly continuous unitary
representation is an extreme point of $\mathcal{P}_1(G)$, and its GNS representation is unitarily
equivalent to the original representation. -/
theorem diagMatrixCoeff_mem_extremePoints_of_isIrreducibleUnitary [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : ContRepresentation ℂ G H}
    (hirr : IsIrreducibleUnitaryRep π) (hcont : IsStronglyContinuousRep π)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    diagMatrixCoeff π ξ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ ∧
      IsUnitarilyEquivRep
        (gnsRep (isGroupPosDef_diagMatrixCoeff ((isIrreducibleUnitaryRep_iff π).mp hirr).2.1 ξ))
        π := by
  have hπ : π.IsUnitary := ((isIrreducibleUnitaryRep_iff π).mp hirr).2.1
  have hmem : diagMatrixCoeff π ξ ∈ NormalizedContinuousPosDef G :=
    ⟨⟨continuous_diagMatrixCoeff hcont ξ, isGroupPosDef_diagMatrixCoeff hπ ξ⟩, by simp [hξ]⟩
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  have hequiv : IsUnitarilyEquivRep (gnsRep (isGroupPosDef_diagMatrixCoeff hπ ξ)) π :=
    isUnitarilyEquivRep_gnsRep_of_cyclic (isGroupPosDef_diagMatrixCoeff hπ ξ) hπ ξ (fun _ ↦ rfl)
      (hirr.cyclic_of_ne_zero hξ_ne)
  exact ⟨(pureNormalizedPosDef_iff_gnsIrreducible hmem).mpr
    (hequiv.isIrreducibleUnitaryRep_iff.mpr hirr), hequiv⟩

end RadonNikodymAndSchur

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The constant function $1$ is a pure normalized continuous positive-definite function on any
topological group, with GNS representation unitarily equivalent to the trivial representation
on $\mathbb{C}$. -/
theorem const_one_mem_extremePoints_normalizedContinuousPosDef (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    (fun _ : G ↦ (1 : ℂ)) ∈ (NormalizedContinuousPosDef G).extremePoints ℝ ∧
      IsUnitarilyEquivRep (gnsRep (isGroupPosDef_const (G := G) zero_le_one))
        (ContRepresentation.trivial ℂ G ℂ) := by
  have h := diagMatrixCoeff_mem_extremePoints_of_isIrreducibleUnitary
    (isIrreducibleUnitaryRep_trivial_complex (G := G))
    (isStronglyContinuousRep_trivial (G := G) (H := ℂ)) (ξ := (1 : ℂ)) (by simp)
  have hEq : diagMatrixCoeff (ContRepresentation.trivial ℂ G ℂ) (1 : ℂ) = fun _ : G ↦ (1 : ℂ) := by
    ext g; simp [diagMatrixCoeff]
  refine ⟨hEq ▸ h.1, ?_⟩
  exact isUnitarilyEquivRep_gnsRep_of_cyclic (isGroupPosDef_const (G := G) zero_le_one)
    ContRepresentation.isUnitary_trivial (1 : ℂ) (fun _ ↦ by simp [diagMatrixCoeff])
    ((isIrreducibleUnitaryRep_trivial_complex (G := G)).cyclic_of_ne_zero one_ne_zero)

/-- Negative sharpness witness: the constant function $-1$ is not positive-definite on any group. -/
theorem not_isGroupPosDef_const_neg_one (G : Type*) [Group G] :
    ¬ IsGroupPosDef (fun _ : G ↦ (-1 : ℂ)) := fun h ↦ by
  have h1 := h.one_re_nonneg; norm_num at h1

/-- Non-trivial sign character on $\mathbb{Z}/2\mathbb{Z}$ as a pure normalized positive-definite
function, together with its reducible midpoint mixture $\frac{1}{2}(1 + \chi) \in
\mathcal{P}_1(\mathbb{Z}/2\mathbb{Z}) \setminus \mathrm{Ext}(\mathcal{P}_1)$. -/
theorem zmodTwo_pure_and_reducible_witness :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let χ : G → ℂ := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
    let ψ : G → ℂ := ((2⁻¹ : ℝ) • (fun _ : G ↦ (1 : ℂ))) + ((2⁻¹ : ℝ) • χ)
    χ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ ∧
      ψ ∈ NormalizedContinuousPosDef G ∧
      ψ ∉ (NormalizedContinuousPosDef G).extremePoints ℝ := by
  intro G _ χ ψ
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hχ_mul : ∀ g h : G, χ (g * h) = χ g * χ h := fun g h ↦ by
    change (if Multiplicative.toAdd g + Multiplicative.toAdd h = 0 then (1 : ℂ) else -1) =
      (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) *
      (if Multiplicative.toAdd h = 0 then (1 : ℂ) else -1)
    have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hval (Multiplicative.toAdd g) with ha | ha <;>
      rcases hval (Multiplicative.toAdd h) with hb | hb <;> simp [ha, hb, h10, h11]
  have hχ_norm : ∀ g : G, ‖χ g‖ = 1 := fun g ↦ by dsimp [χ]; split_ifs <;> simp
  let ρ : ContRepresentation ℂ G ℂ := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ χ g • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp [χ]
      map_mul' := fun g h ↦ by ext; change χ (g * h) * 1 = χ g * (χ h * 1); rw [hχ_mul]; ring }
  have hρ_unit : ρ.IsUnitary := ContRepresentation.isUnitary_iff_norm_map _ |>.mpr fun g z ↦ by
    change ‖χ g • z‖ = ‖z‖; rw [norm_smul, hχ_norm, one_mul]
  have hχ_eq : diagMatrixCoeff ρ (1 : ℂ) = χ := by
    ext g; change ⟪χ g • (1 : ℂ), (1 : ℂ)⟫_ℂ = χ g; dsimp [χ]; split_ifs <;> simp
  have hχ_extr : χ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ := hχ_eq ▸
    (diagMatrixCoeff_mem_extremePoints_of_isIrreducibleUnitary
      (isIrreducibleUnitaryRep_complex hρ_unit) (fun _ ↦ continuous_of_discreteTopology)
      (ξ := (1 : ℂ)) (by simp)).1
  have h1_mem : (fun _ : G ↦ (1 : ℂ)) ∈ NormalizedContinuousPosDef G :=
    const_one_mem_normalizedContinuousPosDef
  refine ⟨hχ_extr, convex_normalizedContinuousPosDef h1_mem hχ_extr.1
    (by norm_num) (by norm_num) (by norm_num), fun hextr ↦ ?_⟩
  have hval := congrFun (hextr.2 h1_mem hχ_extr.1
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩) (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [ψ, χ, Pi.add_apply, Pi.smul_apply, Complex.real_smul, toAdd_ofAdd] at hval
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte] at hval; norm_num at hval

end Witnesses

end RepresentationTheory.FellUnitaryDualTop
