module

public import PaperLib.Geometry.SymplecticContact.SymplecticDarbouxHam
public import PaperLib.Geometry.SymplecticFloer.HoferCocycle.Distance

import PaperLib.Geometry.SymplecticFloer.NonSqueezing
import Mathlib.Topology.Order.Compact
import TauCeti.Geometry.Symplectic.Manifold.Darboux
import TauCeti.Geometry.Symplectic.WittExtension

/-!
# Hofer Oscillation Pseudometric and Eliashberg–Gromov $C^0$-Symplectic Rigidity

This module develops the Hofer oscillation pseudonorm and bi-invariant pseudometric on compactly
supported Hamiltonian diffeomorphisms together with the $C^0$-symplectomorphism closure and the
Eliashberg–Gromov $C^0$-symplectic rigidity theorem under standard Lean axioms:

1. **Hofer oscillation pseudonorm and bi-invariant pseudometric**: the generating oscillation set
   `TauCeti.SmoothTwoForm.GeneratingOscillationSet`, the Hofer pseudonorm
   `TauCeti.SmoothTwoForm.hoferNorm` and Hofer distance `TauCeti.SmoothTwoForm.hoferDist` on
   $\mathrm{Ham}_c(M, \sigma)$, nonnegativity, identity vanishing, inversion symmetry, triangle
   inequality, $\mathrm{Symp}(M, \sigma)$-conjugation invariance, left and right multiplication
   invariance on $\mathrm{Ham}_c(M, \sigma)$, and a concrete non-identity displacement witness in
   $\mathrm{Ham}_c(\mathbb{R}^2, \omega_{\mathrm{std}})$.
2. **$C^0$-symplectomorphism subgroup**: the topological closure
   `TauCeti.SmoothTwoForm.cZeroSymplecticSubgroup` of the image of $\mathrm{Symp}(M, \sigma)$ inside
   $\mathrm{Homeo}(M)$ equipped with the symmetric compact-open topology
   `Homeomorph.cZeroTopology M`.
3. **Eliashberg–Gromov $C^0$-symplectic rigidity**: every smooth self-diffeomorphism of a
   boundaryless finite-dimensional symplectic manifold $(M, \sigma)$ belonging to the
   $C^0$-closure $\overline{\mathrm{Symp}}(M, \sigma)$ preserves $\sigma$, proved via Euclidean
   stabilization by $(\mathbb{R}^2, \omega_{\mathrm{std}})$, Darboux blow-up preserving Gromov
   width on bounded open sets, Witt extension on isotropic planes, and uniform Lagrangian scaling.

## Main declarations

- `TauCeti.SmoothTwoForm.GeneratingOscillationSet`, `TauCeti.SmoothTwoForm.hoferNorm`,
  `TauCeti.SmoothTwoForm.hoferDist`, `TauCeti.SmoothTwoForm.hoferNorm_diffCongr`,
  `TauCeti.SmoothTwoForm.hoferDist_triangle`, `TauCeti.SmoothTwoForm.hoferDist_mul_left`,
  `TauCeti.SmoothTwoForm.hoferDist_mul_right`,
  `Symplectic.exists_nontrivial_compactlySupportedHamiltonianSubgroup_plane`.
- `TauCeti.SmoothTwoForm.cZeroSymplecticSubgroup`,
  `TauCeti.SmoothTwoForm.map_diffeomorphStabilizer_le_cZeroSymplecticSubgroup`.
- `TauCeti.SmoothTwoForm.mem_diffeomorphStabilizer_of_mem_cZeroSymplecticSubgroup`,
  `TauCeti.SmoothTwoForm.mem_cZeroSymplecticSubgroup_toHomeomorphHom_iff`.

## References

* H. Hofer, *On the topological properties of symplectic maps*, Proc. Roy. Soc. Edinburgh Sect. A
  **115** (1990), 25–38.
* Y. Eliashberg, *A theorem on the structure of wave fronts and its applications in symplectic
  topology*, Funct. Anal. Appl. **21** (1987), 227–232.
* M. Gromov, *Partial Differential Relations*, Springer-Verlag, 1986.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017.
-/

@[expose] public section

open Function Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff Manifold ENNReal

noncomputable section

namespace TauCeti.SmoothTwoForm

/-! ### 1. Hofer Oscillation Pseudonorm and Bi-Invariant Pseudometric -/

section HoferPseudometric

private lemma exists_isCompact_range_eq_image_of_compactSupport {M : Type*} [TopologicalSpace M]
    [Nonempty M] {H : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ t x, x ∉ K → H t x = 0) :
    ∃ K' : Set M, IsCompact K' ∧ K'.Nonempty ∧ ∀ t : ℝ, range (H t) = H t '' K' := by
  by_cases hKc : Kᶜ.Nonempty
  · obtain ⟨x₁, hx₁⟩ := hKc
    refine ⟨insert x₁ K, hK.insert x₁, insert_nonempty x₁ K, fun t ↦ ?_⟩
    refine Subset.antisymm ?_ (image_subset_range (H t) _)
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ K
    · exact ⟨x, mem_insert_of_mem x₁ hx, rfl⟩
    · exact ⟨x₁, mem_insert x₁ K, (hsupp t x₁ hx₁).trans (hsupp t x hx).symm⟩
  · have huniv : K = univ := eq_univ_iff_forall.mpr fun x ↦ by
      by_contra hx; exact hKc ⟨x, hx⟩
    exact ⟨K, hK, huniv ▸ univ_nonempty, fun t ↦ by rw [huniv, image_univ]⟩

private lemma bdd_and_intervalIntegrable_of_compactSupport {M : Type*} [TopologicalSpace M]
    [Nonempty M] {H : ℝ → M → ℝ} (hH : Continuous (Function.uncurry H)) {K : Set M}
    (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → H t x = 0) :
    (∀ t, BddAbove (range (H t))) ∧ (∀ t, BddBelow (range (H t))) ∧
      IntervalIntegrable (fun t ↦ sSup (range (H t))) volume 0 1 ∧
      IntervalIntegrable (fun t ↦ sInf (range (H t))) volume 0 1 := by
  obtain ⟨K', hK', _, hrange⟩ := exists_isCompact_range_eq_image_of_compactSupport hK hsupp
  have hcont_t (t : ℝ) : Continuous (H t) := hH.comp (continuous_const.prodMk continuous_id)
  have hba (t : ℝ) : BddAbove (range (H t)) := hrange t ▸ (hK'.image (hcont_t t)).bddAbove
  have hbb (t : ℝ) : BddBelow (range (H t)) := hrange t ▸ (hK'.image (hcont_t t)).bddBelow
  have hsup_eq : (fun t ↦ sSup (range (H t))) = fun t ↦ sSup (H t '' K') :=
    funext fun t ↦ congrArg sSup (hrange t)
  have hinf_eq : (fun t ↦ sInf (range (H t))) = fun t ↦ sInf (H t '' K') :=
    funext fun t ↦ congrArg sInf (hrange t)
  exact ⟨hba, hbb, hsup_eq ▸ (hK'.continuous_sSup hH).intervalIntegrable 0 1,
    hinf_eq ▸ (hK'.continuous_sInf hH).intervalIntegrable 0 1⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The set of Hofer oscillations $\int_0^1 (\sup_M H_t - \inf_M H_t)\,dt$ of all smooth compactly
supported time-dependent Hamiltonians whose time-one Hamiltonian flow equals $\varphi$. -/
def GeneratingOscillationSet (σ : SmoothTwoForm I M) (φ : M → M) : Set ℝ :=
  {v : ℝ | ∃ H : ℝ → M → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H) ∧
    (∃ K : Set M, IsCompact K ∧ ∀ t x, x ∉ K → H t x = 0) ∧
    IsCompleteVectorField (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)) ∧
    timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 = φ ∧
    Floer.hoferOscillation H = v}

/-- Definitional formula for `TauCeti.SmoothTwoForm.GeneratingOscillationSet`. -/
theorem generatingOscillationSet_def (σ : SmoothTwoForm I M) (φ : M → M) :
    σ.GeneratingOscillationSet φ = {v : ℝ | ∃ H : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H) ∧
      (∃ K : Set M, IsCompact K ∧ ∀ t x, x ∉ K → H t x = 0) ∧
      IsCompleteVectorField (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)) ∧
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 = φ ∧
      Floer.hoferOscillation H = v} := rfl

/-- Membership characterization for `TauCeti.SmoothTwoForm.GeneratingOscillationSet`. -/
@[simp, grind =]
theorem mem_generatingOscillationSet_iff {σ : SmoothTwoForm I M} {φ : M → M} {v : ℝ} :
    v ∈ σ.GeneratingOscillationSet φ ↔ ∃ H : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H) ∧
      (∃ K : Set M, IsCompact K ∧ ∀ t x, x ∉ K → H t x = 0) ∧
      IsCompleteVectorField (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)) ∧
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 = φ ∧
      Floer.hoferOscillation H = v := Iff.rfl

private lemma nonempty_generatingOscillationSet {σ : SmoothTwoForm I M} {φ : M → M}
    (hφ : σ.IsCompactlySupportedHamiltonianDiffeomorphism φ) :
    (σ.GeneratingOscillationSet φ).Nonempty := by
  rcases isCompactlySupportedHamiltonianDiffeomorphism_iff.mp hφ with ⟨H, hH, hK, hcH, hflow⟩
  exact ⟨Floer.hoferOscillation H, H, hH, hK, hcH, hflow, rfl⟩

private lemma nonneg_of_mem_generatingOscillationSet {σ : SmoothTwoForm I M} {φ : M → M} {v : ℝ}
    (hv : v ∈ σ.GeneratingOscillationSet φ) : 0 ≤ v := by
  rcases hv with ⟨H, hH, ⟨K, hK, hsupp⟩, _, _, rfl⟩
  rcases isEmpty_or_nonempty M with hE | hNE
  · rw [show H = 0 from funext fun _ ↦ funext fun x ↦ hE.elim x, Floer.hoferOscillation_zero]
  · obtain ⟨hba, hbb, _, _⟩ := bdd_and_intervalIntegrable_of_compactSupport hH.continuous hK hsupp
    exact Floer.hoferOscillation_nonneg (fun t _ ↦ hba t) (fun t _ ↦ hbb t)

private lemma bddBelow_generatingOscillationSet (σ : SmoothTwoForm I M) (φ : M → M) :
    BddBelow (σ.GeneratingOscillationSet φ) :=
  ⟨0, fun _ hv ↦ nonneg_of_mem_generatingOscillationSet hv⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- The **Hofer oscillation pseudonorm** $\lVert\varphi\rVert_{\mathrm{H}} \ge 0$ of a compactly
supported Hamiltonian diffeomorphism $\varphi \in \mathrm{Ham}_c(M, \sigma)$, defined as the
infimum of $\int_0^1 (\sup_M H_t - \inf_M H_t)\,dt$ over all smooth compactly supported generating
Hamiltonians $H$. -/
def hoferNorm (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (φ : compactlySupportedHamiltonianSubgroup σ hσ) : ℝ :=
  sInf (σ.GeneratingOscillationSet φ.1)

/-- Definitional formula for `TauCeti.SmoothTwoForm.hoferNorm`. -/
theorem hoferNorm_def (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (φ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferNorm hσ φ = sInf (σ.GeneratingOscillationSet φ.1) := rfl

/-- The Hofer pseudonorm is nonnegative on $\mathrm{Ham}_c(M, \sigma)$. -/
theorem hoferNorm_nonneg {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (φ : compactlySupportedHamiltonianSubgroup σ hσ) :
    0 ≤ σ.hoferNorm hσ φ :=
  le_csInf (nonempty_generatingOscillationSet φ.2)
    fun _ hv ↦ nonneg_of_mem_generatingOscillationSet hv

/-- The Hofer pseudonorm of the identity diffeomorphism vanishes:
$\lVert 1 \rVert_{\mathrm{H}} = 0$. -/
@[simp]
theorem hoferNorm_one {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    σ.hoferNorm hσ 1 = 0 := by
  refine le_antisymm (csInf_le (bddBelow_generatingOscillationSet σ _) ?_) (hoferNorm_nonneg hσ 1)
  have hH0 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (0 : ℝ → M → ℝ)) := contMDiff_const
  have hX0_smooth := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hH0.of_le (by simp))
  have hX0_eq : ∀ u, ∀ x ∉ (∅ : Set M), σ.hamiltonianVectorField ((0 : ℝ → M → ℝ) u) x = 0 :=
    fun _ _ _ ↦ σ.hamiltonianVectorField_eq_zero_of_eventuallyEq (c := 0)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨0, hH0, ⟨∅, isCompact_empty, fun _ _ _ ↦ rfl⟩,
    isCompleteVectorField_timeDependentSuspensionField hX0_smooth isCompact_empty hX0_eq, ?_,
    Floer.hoferOscillation_zero⟩
  ext y; exact timeDependentFlowOf_hamiltonian_eq_self_of_notMem hσ.isNondegenerate hH0
    isCompact_empty (fun _ _ _ ↦ rfl) (notMem_empty y) 0 1

private lemma generatingOscillationSet_inv_subset {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (φ : M ≃ₘ⟮I, I⟯ M) :
    σ.GeneratingOscillationSet φ ⊆ σ.GeneratingOscillationSet (φ⁻¹ : M ≃ₘ⟮I, I⟯ M) := by
  rintro _ ⟨H, hH, ⟨K, hK, hsupp⟩, hcH, hflow, rfl⟩
  obtain ⟨hHbar, hcHbar, hflowHbar⟩ := inverseHamiltonian_complete_and_flow hσ hH hcH
  have hXH := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hH.of_le (by simp))
  have hsurj : ∀ t ∈ Icc (0 : ℝ) 1,
      Surjective (timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) 0 t) :=
    fun t _ y ↦ ⟨timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) t 0 y,
      (timeDependentFlowOf_trans hcH hXH t 0 t y).trans (timeDependentFlowOf_self _ t y)⟩
  refine ⟨_, hHbar, ⟨K, hK, fun t x hx ↦ ?_⟩, hcHbar, hflowHbar.trans (funext fun y ↦ ?_),
    Floer.hoferOscillation_inverseHamiltonian H hsurj⟩
  · simp only [Floer.inverseHamiltonian_apply, neg_eq_zero]
    rw [timeDependentFlowOf_hamiltonian_eq_self_of_notMem hσ.isNondegenerate hH hK hsupp hx 0 t]
    exact hsupp t x hx
  · have h1 : φ (timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) 1 0 y) = y := by
      rw [← hflow]
      exact (timeDependentFlowOf_trans hcH hXH 1 0 1 y).trans (timeDependentFlowOf_self _ 1 y)
    exact φ.injective (h1.trans (φ.apply_symm_apply y).symm)

/-- Inversion symmetry of the Hofer pseudonorm:
$\lVert\varphi^{-1}\rVert_{\mathrm{H}} = \lVert\varphi\rVert_{\mathrm{H}}$. -/
@[simp]
theorem hoferNorm_inv {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (φ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferNorm hσ φ⁻¹ = σ.hoferNorm hσ φ := by
  rw [hoferNorm_def, hoferNorm_def]
  refine congrArg sInf (Subset.antisymm ?_ (generatingOscillationSet_inv_subset hσ φ.1))
  simpa using generatingOscillationSet_inv_subset hσ φ.1⁻¹

/-- Triangle inequality for the Hofer pseudonorm:
$\lVert\varphi \psi\rVert_{\mathrm{H}} \le \lVert\varphi\rVert_{\mathrm{H}} +
\lVert\psi\rVert_{\mathrm{H}}$. -/
theorem hoferNorm_mul_le {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (φ ψ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferNorm hσ (φ * ψ) ≤ σ.hoferNorm hσ φ + σ.hoferNorm hσ ψ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨v₁, hv₁, hv₁_lt⟩ := (csInf_lt_iff (bddBelow_generatingOscillationSet σ φ.1)
    (nonempty_generatingOscillationSet φ.2)).mp (lt_add_of_pos_right _ hε2)
  obtain ⟨v₂, hv₂, hv₂_lt⟩ := (csInf_lt_iff (bddBelow_generatingOscillationSet σ ψ.1)
    (nonempty_generatingOscillationSet ψ.2)).mp (lt_add_of_pos_right _ hε2)
  rcases hv₁ with ⟨H, hH, ⟨K₁, hK₁, hsupp₁⟩, hcH, hflow₁, rfl⟩
  rcases hv₂ with ⟨G, hG, ⟨K₂, hK₂, hsupp₂⟩, hcG, hflow₂, rfl⟩
  obtain ⟨hHG, hcHG, hflowHG⟩ := composeHamiltonian_complete_and_flow hσ hH hcH hG hcG
  have hsuppHG : ∀ t x, x ∉ K₁ ∪ K₂ →
      Floer.composeHamiltonian
        (fun u ↦ timeDependentFlowOf (fun s ↦ σ.hamiltonianVectorField (H s)) u 0) H G t x = 0 := by
    intro t x hx; rw [mem_union, not_or] at hx
    simp only [Floer.composeHamiltonian_apply, hsupp₁ t x hx.1, zero_add]
    rw [timeDependentFlowOf_hamiltonian_eq_self_of_notMem hσ.isNondegenerate hH hK₁ hsupp₁ hx.1 t 0]
    exact hsupp₂ t x hx.2
  have hmem : Floer.hoferOscillation (Floer.composeHamiltonian
      (fun u ↦ timeDependentFlowOf (fun s ↦ σ.hamiltonianVectorField (H s)) u 0) H G) ∈
      σ.GeneratingOscillationSet (φ * ψ).1 :=
    ⟨_, hHG, ⟨K₁ ∪ K₂, hK₁.union hK₂, hsuppHG⟩, hcHG,
      hflowHG.trans (by rw [hflow₁, hflow₂]; rfl), rfl⟩
  have hle_sum : Floer.hoferOscillation (Floer.composeHamiltonian
      (fun u ↦ timeDependentFlowOf (fun s ↦ σ.hamiltonianVectorField (H s)) u 0) H G) ≤
      Floer.hoferOscillation H + Floer.hoferOscillation G := by
    rcases isEmpty_or_nonempty M with hE | hNE
    · have h0 : ∀ F : ℝ → M → ℝ, F = 0 := fun _ ↦ funext fun _ ↦ funext fun x ↦ hE.elim x
      have hHG0 : Floer.composeHamiltonian
          (fun u ↦ timeDependentFlowOf (fun s ↦ σ.hamiltonianVectorField (H s)) u 0) H G = 0 := h0 _
      rw [hHG0, h0 H, h0 G, Floer.hoferOscillation_zero, add_zero]
    · obtain ⟨hH_ba, hH_bb, hH_sup, hH_inf⟩ :=
        bdd_and_intervalIntegrable_of_compactSupport hH.continuous hK₁ hsupp₁
      obtain ⟨hG_ba, hG_bb, hG_sup, hG_inf⟩ :=
        bdd_and_intervalIntegrable_of_compactSupport hG.continuous hK₂ hsupp₂
      obtain ⟨_, _, hHG_sup, hHG_inf⟩ :=
        bdd_and_intervalIntegrable_of_compactSupport hHG.continuous (hK₁.union hK₂) hsuppHG
      have hXH := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
        (hH.of_le (by simp))
      have hsurj : ∀ t ∈ Icc (0 : ℝ) 1,
          Surjective (timeDependentFlowOf (fun s ↦ σ.hamiltonianVectorField (H s)) t 0) :=
        fun t _ y ↦ ⟨timeDependentFlowOf (fun s ↦ σ.hamiltonianVectorField (H s)) 0 t y,
          (timeDependentFlowOf_trans hcH hXH 0 t 0 y).trans (timeDependentFlowOf_self _ 0 y)⟩
      exact Floer.hoferOscillation_composeHamiltonian_le hsurj
        (fun t _ ↦ hH_ba t) (fun t _ ↦ hH_bb t) (fun t _ ↦ hG_ba t) (fun t _ ↦ hG_bb t)
        hHG_sup hHG_inf hH_sup hH_inf hG_sup hG_inf
  have hcs := csInf_le (bddBelow_generatingOscillationSet σ (φ * ψ).1) hmem
  change σ.hoferNorm hσ φ + ε / 2 > _ at hv₁_lt; change σ.hoferNorm hσ ψ + ε / 2 > _ at hv₂_lt
  change σ.hoferNorm hσ (φ * ψ) ≤ _ at hcs; linarith

private lemma generatingOscillationSet_subset_diffCongr {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {θ : M ≃ₘ⟮I, I⟯ M} (hθ : θ ∈ SmoothForm.diffeomorphStabilizer σ)
    (ψ : M ≃ₘ⟮I, I⟯ M) :
    σ.GeneratingOscillationSet ψ ⊆ σ.GeneratingOscillationSet (Diffeomorph.diffCongr θ ψ) := by
  rintro _ ⟨H, hH, ⟨K, hK, hsupp⟩, hcH, hflow, rfl⟩
  obtain ⟨hHθ, hcHθ, hflowθ⟩ := conjHamiltonian_complete_and_flow hσ
    (SmoothForm.mem_diffeomorphStabilizer.mp hθ) hH hcH
  refine ⟨_, hHθ, ⟨θ '' K, hK.image θ.continuous, fun t y hy ↦ ?_⟩, hcHθ,
    hflowθ.trans (funext fun y ↦ ?_), ?_⟩
  · exact hsupp t (θ.symm y) fun hmem ↦ hy ⟨θ.symm y, hmem, θ.apply_symm_apply y⟩
  · simp only [Function.comp_apply, congrFun hflow (θ.symm y), Diffeomorph.diffCongr_apply]; rfl
  · simp only [Floer.hoferOscillation_def]
    congr 1; ext t; exact Floer.spatialOscillation_comp_of_surjective (H t) θ.symm.surjective

/-- Symplectic conjugation invariance of the Hofer pseudonorm:
$\lVert\theta \varphi \theta^{-1}\rVert_{\mathrm{H}} = \lVert\varphi\rVert_{\mathrm{H}}$ for every
$\theta \in \mathrm{Symp}(M, \sigma)$. -/
theorem hoferNorm_diffCongr {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {θ : M ≃ₘ⟮I, I⟯ M} (hθ : θ ∈ SmoothForm.diffeomorphStabilizer σ)
    (φ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferNorm hσ ⟨Diffeomorph.diffCongr θ φ.1,
      diffCongr_mem_compactlySupportedHamiltonianSubgroup hσ hθ φ.2⟩ = σ.hoferNorm hσ φ := by
  rw [hoferNorm_def, hoferNorm_def]
  refine congrArg sInf (Subset.antisymm ?_ (generatingOscillationSet_subset_diffCongr hσ hθ φ.1))
  have hinv := generatingOscillationSet_subset_diffCongr hσ
    ((SmoothForm.diffeomorphStabilizer σ).inv_mem hθ) (Diffeomorph.diffCongr θ φ.1)
  have hcancel : Diffeomorph.diffCongr θ⁻¹ (Diffeomorph.diffCongr θ φ.1) = φ.1 := by
    rw [Diffeomorph.inv_def]; ext x; simp [Diffeomorph.diffCongr_apply]
  rwa [hcancel] at hinv

/-- The **Hofer oscillation distance** $d_{\mathrm{H}}(\varphi, \psi) =
\lVert\varphi^{-1} \psi\rVert_{\mathrm{H}}$ on $\mathrm{Ham}_c(M, \sigma)$. -/
def hoferDist (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (φ ψ : compactlySupportedHamiltonianSubgroup σ hσ) : ℝ := σ.hoferNorm hσ (φ⁻¹ * ψ)

/-- Definitional formula for `TauCeti.SmoothTwoForm.hoferDist`. -/
theorem hoferDist_def (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (φ ψ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferDist hσ φ ψ = σ.hoferNorm hσ (φ⁻¹ * ψ) := rfl

/-- Nonnegativity of the Hofer distance: $0 \le d_{\mathrm{H}}(\varphi, \psi)$. -/
theorem hoferDist_nonneg {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (φ ψ : compactlySupportedHamiltonianSubgroup σ hσ) :
    0 ≤ σ.hoferDist hσ φ ψ := hoferNorm_nonneg hσ (φ⁻¹ * ψ)

/-- Self-distance vanishes: $d_{\mathrm{H}}(\varphi, \varphi) = 0$. -/
@[simp]
theorem hoferDist_self {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (φ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferDist hσ φ φ = 0 := by rw [hoferDist_def, inv_mul_cancel, hoferNorm_one]

/-- Symmetry of the Hofer distance:
$d_{\mathrm{H}}(\varphi, \psi) = d_{\mathrm{H}}(\psi, \varphi)$. -/
theorem hoferDist_comm {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (φ ψ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferDist hσ φ ψ = σ.hoferDist hσ ψ φ := by
  rw [hoferDist_def, hoferDist_def, ← hoferNorm_inv hσ (φ⁻¹ * ψ), mul_inv_rev, inv_inv]

/-- Triangle inequality for the Hofer distance:
$d_{\mathrm{H}}(\varphi, \chi) \le d_{\mathrm{H}}(\varphi, \psi) +
d_{\mathrm{H}}(\psi, \chi)$. -/
theorem hoferDist_triangle {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (φ ψ χ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferDist hσ φ χ ≤ σ.hoferDist hσ φ ψ + σ.hoferDist hσ ψ χ := by
  rw [hoferDist_def, hoferDist_def, hoferDist_def,
    show φ⁻¹ * χ = (φ⁻¹ * ψ) * (ψ⁻¹ * χ) by simp [mul_assoc]]
  exact hoferNorm_mul_le hσ (φ⁻¹ * ψ) (ψ⁻¹ * χ)

/-- Left-multiplication invariance of the Hofer distance on $\mathrm{Ham}_c(M, \sigma)$. -/
@[simp]
theorem hoferDist_mul_left {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (χ φ ψ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferDist hσ (χ * φ) (χ * ψ) = σ.hoferDist hσ φ ψ := by
  rw [hoferDist_def, hoferDist_def, mul_inv_rev, mul_assoc, ← mul_assoc χ⁻¹, inv_mul_cancel,
    one_mul]

/-- Right-multiplication invariance of the Hofer distance on $\mathrm{Ham}_c(M, \sigma)$
(**bi-invariance**). -/
@[simp]
theorem hoferDist_mul_right {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (φ ψ χ : compactlySupportedHamiltonianSubgroup σ hσ) :
    σ.hoferDist hσ (φ * χ) (ψ * χ) = σ.hoferDist hσ φ ψ := by
  rw [hoferDist_def, hoferDist_def]
  have hχ_symp : χ⁻¹.1 ∈ SmoothForm.diffeomorphStabilizer σ :=
    hamiltonianSubgroup_le_diffeomorphStabilizer hσ
      (compactlySupportedHamiltonianSubgroup_le_hamiltonianSubgroup hσ χ⁻¹.2)
  have hconj : ((φ * χ)⁻¹ * (ψ * χ)) = ⟨Diffeomorph.diffCongr χ⁻¹.1 (φ⁻¹ * ψ).1,
      diffCongr_mem_compactlySupportedHamiltonianSubgroup hσ hχ_symp (φ⁻¹ * ψ).2⟩ := by
    apply Subtype.ext; ext x
    simp [Diffeomorph.diffCongr_apply, Diffeomorph.inv_def]; rfl
  rw [hconj, hoferNorm_diffCongr hσ hχ_symp]

end HoferPseudometric

/-! ### 2. $C^0$-Symplectomorphism Closure Subgroup -/

section CZeroClosure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **$C^0$-symplectomorphism subgroup**
$\overline{\mathrm{Symp}}(M, \sigma) \le \mathrm{Homeo}(M)$, defined as the closure of the image of
$\mathrm{Symp}(M, \sigma)$ inside $\mathrm{Homeo}(M)$ equipped with the symmetric compact-open
topology `Homeomorph.cZeroTopology M`. -/
def cZeroSymplecticSubgroup (σ : SmoothTwoForm I M) : Subgroup (M ≃ₜ M) :=
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : TopologicalSpace (M ≃ₜ M) := Homeomorph.cZeroTopology M
  let _ : IsTopologicalGroup (M ≃ₜ M) := Homeomorph.isTopologicalGroup_cZeroTopology M
  ((SmoothForm.diffeomorphStabilizer σ).map Diffeomorph.toHomeomorphHom).topologicalClosure

/-- Carrier characterization of `TauCeti.SmoothTwoForm.cZeroSymplecticSubgroup` as the closure in
`Homeomorph.cZeroTopology M` of the homeomorphism image of `SmoothForm.diffeomorphStabilizer σ`. -/
theorem cZeroSymplecticSubgroup_def (σ : SmoothTwoForm I M) :
    (σ.cZeroSymplecticSubgroup : Set (M ≃ₜ M)) =
      @closure (M ≃ₜ M) (Homeomorph.cZeroTopology M)
        (Diffeomorph.toHomeomorphHom '' (SmoothForm.diffeomorphStabilizer σ :
          Set (M ≃ₘ⟮I, I⟯ M))) := rfl

/-- Membership characterization for `TauCeti.SmoothTwoForm.cZeroSymplecticSubgroup`. -/
@[simp, grind =]
theorem mem_cZeroSymplecticSubgroup_iff {σ : SmoothTwoForm I M} {g : M ≃ₜ M} :
    g ∈ σ.cZeroSymplecticSubgroup ↔
      g ∈ @closure (M ≃ₜ M) (Homeomorph.cZeroTopology M)
        (Diffeomorph.toHomeomorphHom '' (SmoothForm.diffeomorphStabilizer σ :
          Set (M ≃ₘ⟮I, I⟯ M))) := Iff.rfl

/-- Every smooth symplectomorphism lies in `cZeroSymplecticSubgroup` upon forgetting smoothness. -/
theorem map_diffeomorphStabilizer_le_cZeroSymplecticSubgroup (σ : SmoothTwoForm I M) :
    (SmoothForm.diffeomorphStabilizer σ).map Diffeomorph.toHomeomorphHom ≤
      σ.cZeroSymplecticSubgroup :=
  let _ : TopologicalSpace (M ≃ₜ M) := Homeomorph.cZeroTopology M
  subset_closure

end CZeroClosure

/-! ### 3. Eliashberg–Gromov $C^0$-Symplectic Rigidity Theorem -/

section EliashbergGromovRigidity

private abbrev EucSymp (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Uniform Lagrangian scaling `(q, p) ↦ (c⁻¹ • q, c • p)` on $\mathbb{R}^n \times \mathbb{R}^n$,
which preserves the standard symplectic form for every $c \ne 0$. -/
private def lagrangianScaleEquiv (n : ℕ) {c : ℝ} (hc : c ≠ 0) : EucSymp n ≃ₗ[ℝ] EucSymp n where
  toFun z := (c⁻¹ • z.1, c • z.2)
  invFun z := (c • z.1, c⁻¹ • z.2)
  left_inv z := Prod.ext (smul_inv_smul₀ hc z.1) (inv_smul_smul₀ hc z.2)
  right_inv z := Prod.ext (inv_smul_smul₀ hc z.1) (smul_inv_smul₀ hc z.2)
  map_add' x y := Prod.ext (smul_add _ x.1 y.1) (smul_add _ x.2 y.2)
  map_smul' r x := Prod.ext (smul_comm _ r x.1) (smul_comm _ r x.2)

private lemma isSymplectomorphism_lagrangianScaleEquiv (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplectomorphism
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (lagrangianScaleEquiv n hc) := by
  rw [SymplecticForm.isSymplectomorphism_iff]; intro u v
  change stdSymplecticForm (c⁻¹ • u.1, c • u.2) (c⁻¹ • v.1, c • v.2) = stdSymplecticForm u v
  simp only [stdSymplecticForm_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  field_simp [hc]

/-- If two symplectic forms $\sigma_1, \sigma_2$ on a finite-dimensional real vector space of
dimension $2n \ge 2$ satisfy $\sigma_1(x, y) = 0 \implies \sigma_2(x, y) = 0$, then
$\sigma_2 = c \, \sigma_1$ for a nonzero scalar $c \in \mathbb{R}^\times$. -/
private lemma exists_conformality_of_zero_imp_zero {n : ℕ} [NeZero n]
    (σ₂ : SymplecticForm (EucSymp n))
    (hzero : ∀ x y, stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)) x y = 0 → σ₂ x y = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x y, σ₂ x y = c * stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)) x y := by
  let Eₙ := EucSymp n
  let σ₁ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  let e₀ : Eₙ := (EuclideanSpace.single 0 1, 0)
  let f₀ : Eₙ := (0, EuclideanSpace.single 0 1)
  have he₀f₀ : σ₁ e₀ f₀ = 1 := by simp [σ₁, e₀, f₀, stdSymplecticForm_apply]
  have hcollin : ∀ u v y : Eₙ, σ₁ u v = 1 → σ₂ u y = σ₂ u v * σ₁ u y := by
    intro u v y huv
    have hz : σ₁ u (y - σ₁ u y • v) = 0 := by
      change σ₁.toBilinForm u (y - σ₁ u y • v) = 0
      rw [map_sub, map_smul]; change σ₁ u y - σ₁ u y * σ₁ u v = 0; rw [huv]; ring
    have hz₂ : σ₂ u (y - σ₁ u y • v) = 0 := hzero u _ hz
    change σ₂.toBilinForm u (y - σ₁ u y • v) = 0 at hz₂
    rw [map_sub, map_smul] at hz₂; change σ₂ u y - σ₁ u y * σ₂ u v = 0 at hz₂; linarith
  set c : ℝ := σ₂ e₀ f₀
  have he₀_right : ∀ y : Eₙ, σ₂ e₀ y = c * σ₁ e₀ y := fun y ↦ hcollin e₀ f₀ y he₀f₀
  have he₀_left : ∀ x : Eₙ, σ₂ x e₀ = c * σ₁ x e₀ := fun x ↦ by
    rw [← σ₂.neg_eq e₀ x, ← σ₁.neg_eq e₀ x, he₀_right x]; ring
  have hmain_ne : ∀ x y : Eₙ, σ₁ x e₀ ≠ 0 → σ₂ x y = c * σ₁ x y := by
    intro x y hx
    let v : Eₙ := (σ₁ x e₀)⁻¹ • e₀
    have hxv : σ₁ x v = 1 := by
      change σ₁.toBilinForm x ((σ₁ x e₀)⁻¹ • e₀) = 1; rw [map_smul]; exact inv_mul_cancel₀ hx
    have hxv₂ : σ₂ x v = c := by
      change σ₂.toBilinForm x ((σ₁ x e₀)⁻¹ • e₀) = c
      rw [map_smul]; change (σ₁ x e₀)⁻¹ * σ₂ x e₀ = c; rw [he₀_left x]; field_simp [hx]
    rw [hcollin x v y hxv, hxv₂]
  have hmain : ∀ x y : Eₙ, σ₂ x y = c * σ₁ x y := by
    intro x y
    by_cases hx : σ₁ x e₀ ≠ 0
    · exact hmain_ne x y hx
    · push Not at hx
      have hf₀e₀ : σ₁ f₀ e₀ = -1 := by rw [← σ₁.neg_eq e₀ f₀, he₀f₀]
      have hxe₀ : σ₁ (x + f₀) e₀ ≠ 0 := by
        change (σ₁.toBilinForm (x + f₀)) e₀ ≠ 0
        rw [map_add, LinearMap.add_apply]; change σ₁ x e₀ + σ₁ f₀ e₀ ≠ 0; linarith
      have h1 := hmain_ne (x + f₀) y hxe₀
      have h2 := hmain_ne f₀ y (by linarith)
      have hadd₁ : σ₁ (x + f₀) y = σ₁ x y + σ₁ f₀ y := by
        change (σ₁.toBilinForm (x + f₀)) y = _; rw [map_add, LinearMap.add_apply]
      have hadd₂ : σ₂ (x + f₀) y = σ₂ x y + σ₂ f₀ y := by
        change (σ₂.toBilinForm (x + f₀)) y = _; rw [map_add, LinearMap.add_apply]
      rw [hadd₂, hadd₁] at h1; linarith
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have he₀_zero : e₀ = 0 := σ₂.separatingLeft e₀ fun y ↦ by
      change σ₂ e₀ y = 0; rw [hmain e₀ y, hc0, zero_mul]
    have h01 : σ₁.toBilinForm e₀ f₀ = 1 := he₀f₀
    rw [he₀_zero, map_zero, LinearMap.zero_apply] at h01
    exact zero_ne_one h01
  exact ⟨c, hc_ne, hmain⟩

/-- **Linear Gromov-width rigidity ($n \ge 2$):** every continuous linear isomorphism of
$\mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 2$) preserving the Gromov width of all bounded open
subsets is conformally symplectic: $A^* \omega_{\mathrm{std}} = c \, \omega_{\mathrm{std}}$ for
some $c \ne 0$. -/
private lemma exists_conformality_of_gromovWidth_preserving {n : ℕ} (hn : 2 ≤ n)
    (A : EucSymp n ≃L[ℝ] EucSymp n)
    (hcap : ∀ U : Set (EucSymp n),
      IsOpen U → Bornology.IsBounded U → gromovWidth n (A '' U) = gromovWidth n U) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x y,
      stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)) (A x) (A y) =
        c * stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)) x y := by
  have : NeZero n := ⟨by omega⟩
  let Eₙ := EucSymp n
  let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  have hinjΦ : Injective σ₀.toBilinForm := fun u₁ u₂ h ↦ sub_eq_zero.mp <|
    σ₀.separatingLeft (u₁ - u₂) fun v ↦ by
      have hv : σ₀ u₁ v = σ₀ u₂ v := LinearMap.congr_fun h v
      have hsub : σ₀ (u₁ - u₂) v = σ₀ u₁ v - σ₀ u₂ v := by
        change (σ₀.toBilinForm (u₁ - u₂)) v = _; rw [map_sub, LinearMap.sub_apply]
      linarith
  let Φ : Eₙ ≃ₗ[ℝ] Module.Dual ℝ Eₙ := LinearEquiv.ofBijective σ₀.toBilinForm
    ⟨hinjΦ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinjΦ⟩
  let B_lin : Eₙ →ₗ[ℝ] Eₙ :=
    { toFun u := Φ.symm ((Φ u).comp A.toLinearMap)
      map_add' u₁ u₂ := Φ.injective (LinearMap.ext fun x ↦ by simp [Φ.apply_symm_apply])
      map_smul' r u := Φ.injective (LinearMap.ext fun x ↦ by simp [Φ.apply_symm_apply]) }
  have hB_spec (u x : Eₙ) : σ₀ (B_lin u) x = σ₀ u (A x) := by
    change Φ (Φ.symm ((Φ u).comp A.toLinearMap)) x = σ₀ u (A x); rw [Φ.apply_symm_apply]; rfl
  have hinjB : Injective B_lin := fun u₁ u₂ h ↦ sub_eq_zero.mp <|
    σ₀.separatingLeft (u₁ - u₂) fun y ↦ by
      have hy : σ₀ u₁ (A (A.symm y)) = σ₀ u₂ (A (A.symm y)) := by rw [← hB_spec, ← hB_spec, h]
      rw [A.apply_symm_apply] at hy
      have hsub : σ₀ (u₁ - u₂) y = σ₀ u₁ y - σ₀ u₂ y := by
        change (σ₀.toBilinForm (u₁ - u₂)) y = _; rw [map_sub, LinearMap.sub_apply]
      linarith
  let B : Eₙ ≃ₗ[ℝ] Eₙ := LinearEquiv.ofBijective B_lin
    ⟨hinjB, LinearMap.injective_iff_surjective.mp hinjB⟩
  have hB (u x : Eₙ) : σ₀ (B u) x = σ₀ u (A x) := hB_spec u x
  have hnoniso : ∀ u₀ v₀ : Eₙ, σ₀ u₀ v₀ ≠ 0 → σ₀ (B u₀) (B v₀) ≠ 0 := by
    intro u₀ v₀ huv hiso
    let v₁ : Eₙ := (σ₀ u₀ v₀)⁻¹ • v₀
    have huv₁ : σ₀ u₀ v₁ = 1 := by
      change σ₀.toBilinForm u₀ ((σ₀ u₀ v₀)⁻¹ • v₀) = 1; rw [map_smul]; exact inv_mul_cancel₀ huv
    have hiso₁ : σ₀ (B u₀) (B v₁) = 0 := by
      change σ₀.toBilinForm (B u₀) (B ((σ₀ u₀ v₀)⁻¹ • v₀)) = 0; rw [map_smul, map_smul]; simp [hiso]
    let e₁ : Eₙ := (EuclideanSpace.single 0 1, 0)
    let f₁ : Eₙ := (0, EuclideanSpace.single 0 1)
    have he₁f₁ : σ₀ e₁ f₁ = 1 := by simp [σ₀, e₁, f₁, stdSymplecticForm_apply]
    obtain ⟨T, hT_symp, hTe₁, hTf₁⟩ := σ₀.exists_isSymplectomorphism_apply_eq rfl he₁f₁ huv₁
    have hTsymp_inv : σ₀.IsSymplectomorphism σ₀ T.symm := hT_symp.symm
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    let g₁ : Eₙ := (EuclideanSpace.single i₀ 1, 0)
    let g₂ : Eₙ := (EuclideanSpace.single i₁ 1, 0)
    have hli_g : LinearIndependent ℝ ![g₁, g₂] := by
      rw [LinearIndependent.pair_iff]; intro s t hst
      refine ⟨?_, ?_⟩
      · simpa [g₁, g₂, hi₀₁] using
          congrArg (fun z ↦ (stdSymplecticBasis (Fin n)).repr z (Sum.inr i₀)) hst
      · simpa [g₁, g₂, hi₀₁.symm] using
          congrArg (fun z ↦ (stdSymplecticBasis (Fin n)).repr z (Sum.inr i₁)) hst
    have hli_uv : LinearIndependent ℝ ![u₀, v₁] := by
      rw [LinearIndependent.pair_iff]; intro s t hst
      have hlin : σ₀.toBilinForm (s • u₀ + t • v₁) =
          s • σ₀.toBilinForm u₀ + t • σ₀.toBilinForm v₁ := by
        rw [map_add, map_smul, map_smul]
      have hs : s * σ₀ u₀ v₁ + t * σ₀ v₁ v₁ = 0 := by
        have hs0 : (s • σ₀.toBilinForm u₀ + t • σ₀.toBilinForm v₁) v₁ = 0 := by
          rw [← hlin, hst, map_zero, LinearMap.zero_apply]
        exact hs0
      have ht : s * σ₀ u₀ u₀ + t * σ₀ u₀ v₁ = 0 := by
        have ht0 : σ₀.toBilinForm u₀ (s • u₀ + t • v₁) = 0 := by rw [hst, map_zero]
        rw [map_add, map_smul, map_smul] at ht0
        exact ht0
      have hv₁0 : σ₀ v₁ v₁ = 0 := σ₀.isAlt v₁
      have hu₀0 : σ₀ u₀ u₀ = 0 := σ₀.isAlt u₀
      rw [huv₁, hv₁0] at hs
      rw [huv₁, hu₀0] at ht
      exact ⟨by linarith, by linarith⟩
    have hli_w : LinearIndependent ℝ ![B u₀, B v₁] := by
      rw [LinearIndependent.pair_iff] at hli_uv ⊢
      intro s t hst
      apply hli_uv s t; apply B.injective; simpa [map_add, map_smul] using hst
    let b_g := Module.Basis.span hli_g
    have hbg0 : (b_g 0 : Eₙ) = g₁ := by simp [b_g, Module.Basis.span_apply]
    have hbg1 : (b_g 1 : Eₙ) = g₂ := by simp [b_g, Module.Basis.span_apply]
    let f_iso : Submodule.span ℝ (range ![g₁, g₂]) →ₗ[ℝ] Eₙ := b_g.constr ℝ ![B u₀, B v₁]
    have hf_iso0 : f_iso (b_g 0) = B u₀ := by simp [f_iso]
    have hf_iso1 : f_iso (b_g 1) = B v₁ := by simp [f_iso]
    have hf_inj : Injective f_iso := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz; rw [LinearMap.mem_ker] at hz
      rw [← b_g.sum_repr z] at hz ⊢
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, hf_iso0, hf_iso1] at hz
      obtain ⟨c0, c1⟩ := LinearIndependent.pair_iff.mp hli_w _ _ hz
      rw [Fin.sum_univ_two, c0, c1, zero_smul, zero_smul, add_zero]
    have hf_ω : ∀ x y : Submodule.span ℝ (range ![g₁, g₂]), σ₀ (f_iso x) (f_iso y) = σ₀ x y := by
      have hbil : σ₀.toBilinForm.compl₁₂ f_iso f_iso =
          σ₀.toBilinForm.compl₁₂ (Submodule.subtype _) (Submodule.subtype _) :=
        LinearMap.ext_basis b_g b_g fun j k ↦ by
          fin_cases j <;> fin_cases k <;>
            simp [hf_iso0, hf_iso1, hbg0, hbg1, g₁, g₂, σ₀, stdSymplecticForm_apply, hiso₁,
              ← σ₀.neg_eq (B u₀) (B v₁)]
      exact fun x y ↦ LinearMap.congr_fun₂ hbil x y
    obtain ⟨S₀, hS₀_symp, hS₀_ext⟩ := σ₀.exists_isSymplectomorphism_extend σ₀ rfl f_iso hf_inj hf_ω
    have hS₀_g₁ : S₀ g₁ = B u₀ := by simpa [hbg0, hf_iso0] using hS₀_ext (b_g 0)
    have hS₀_g₂ : S₀ g₂ = B v₁ := by simpa [hbg1, hf_iso1] using hS₀_ext (b_g 1)
    let D := lagrangianScaleEquiv n (c := (1 / 4 : ℝ)) (by norm_num)
    have hD_symp := isSymplectomorphism_lagrangianScaleEquiv n (c := (1 / 4 : ℝ)) (by norm_num)
    let L : Eₙ ≃ₗ[ℝ] Eₙ := D.trans S₀
    have hL_symp : σ₀.IsSymplectomorphism σ₀ L := hD_symp.trans hS₀_symp
    let L_cle : Eₙ ≃L[ℝ] Eₙ := L.toContinuousLinearEquiv
    let U : Set Eₙ := L '' symplecticBall n 2
    have hU_open : IsOpen U := L_cle.toHomeomorph.isOpenMap _ (isOpen_symplecticBall n 2)
    have hball_bdd : Bornology.IsBounded (symplecticBall n 2) := by
      refine (Metric.isBounded_closedBall (x := (0 : Eₙ)) (r := 2)).subset fun z hz ↦ ?_
      rw [mem_symplecticBall_iff_sq (by norm_num)] at hz
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (by nlinarith [norm_nonneg z.1, sq_nonneg ‖z.2‖])
        (by nlinarith [norm_nonneg z.2, sq_nonneg ‖z.1‖])
    have hU_bdd : Bornology.IsBounded U :=
      L_cle.toContinuousLinearMap.lipschitzWith.isBounded_image hball_bdd
    have hgw_U : gromovWidth n U = ENNReal.ofReal (Real.pi * 2 ^ 2) := by
      refine le_antisymm ?_ ?_
      · rw [← gromovWidth_symplecticBall (n := n) (R := 2) (by norm_num)]
        exact gromovWidth_le_of_isSymplecticEmbeddingOn hU_open
          (SymplecticForm.IsSymplecticEmbeddingOn.of_linearEquiv hL_symp.symm
            (fun y hy ↦ by rcases hy with ⟨z, hz, rfl⟩; rw [L.symm_apply_apply]; exact hz))
      · rw [← gromovWidth_symplecticBall (n := n) (R := 2) (by norm_num)]
        exact gromovWidth_le_of_isSymplecticEmbeddingOn (isOpen_symplecticBall n 2)
          (SymplecticForm.IsSymplecticEmbeddingOn.of_linearEquiv hL_symp (mapsTo_image L _))
    have hmaps_cyl : MapsTo T.symm (A '' U) (symplecticCylinder n 1) := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [mem_symplecticBall_iff_sq (by norm_num)] at hz
      rw [mem_symplecticCylinder_iff_sq zero_lt_one]
      have hc1 : (T.symm (A (L z))).1 0 = -σ₀ (B v₁) (L z) := by
        have hpair : σ₀ f₁ (T.symm (A (L z))) = -(T.symm (A (L z))).1 0 := by
          simp [σ₀, f₁, stdSymplecticForm_apply]
        have hsymp := SymplecticForm.isSymplectomorphism_iff.mp hT_symp f₁ (T.symm (A (L z)))
        rw [hTf₁, T.apply_symm_apply, ← hB] at hsymp
        linarith
      have hc2 : (T.symm (A (L z))).2 0 = σ₀ (B u₀) (L z) := by
        have hpair : σ₀ e₁ (T.symm (A (L z))) = (T.symm (A (L z))).2 0 := by
          simp [σ₀, e₁, stdSymplecticForm_apply]
        have hsymp := SymplecticForm.isSymplectomorphism_iff.mp hT_symp e₁ (T.symm (A (L z)))
        rw [hTe₁, T.apply_symm_apply, ← hB] at hsymp
        linarith
      have hw1 : σ₀ (B u₀) (L z) = (1 / 4 : ℝ) * z.2 i₀ := by
        change σ₀ (B u₀) (S₀ (D z)) = _
        rw [← hS₀_g₁, SymplecticForm.isSymplectomorphism_iff.mp hS₀_symp g₁ (D z)]
        simp [σ₀, g₁, D, lagrangianScaleEquiv, stdSymplecticForm_apply]
      have hw2 : σ₀ (B v₁) (L z) = (1 / 4 : ℝ) * z.2 i₁ := by
        change σ₀ (B v₁) (S₀ (D z)) = _
        rw [← hS₀_g₂, SymplecticForm.isSymplectomorphism_iff.mp hS₀_symp g₂ (D z)]
        simp [σ₀, g₂, D, lagrangianScaleEquiv, stdSymplecticForm_apply]
      have hp0' : (z.2 i₀) ^ 2 ≤ ‖z.2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs] using Finset.single_le_sum
          (f := fun j : Fin n ↦ ‖z.2 j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have hp1' : (z.2 i₁) ^ 2 ≤ ‖z.2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs] using Finset.single_le_sum
          (f := fun j : Fin n ↦ ‖z.2 j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₁)
      rw [hc1, hc2, neg_sq, hw1, hw2]
      nlinarith [sq_nonneg ‖z.1‖]
    have hAU_open : IsOpen (A '' U) := A.toHomeomorph.isOpenMap U hU_open
    have hgw_le : gromovWidth n (A '' U) ≤ ENNReal.ofReal (Real.pi * 1 ^ 2) := by
      rw [← gromovWidth_symplecticCylinder (n := n) zero_lt_one]
      exact gromovWidth_le_of_isSymplecticEmbeddingOn hAU_open
        (SymplecticForm.IsSymplecticEmbeddingOn.of_linearEquiv hTsymp_inv hmaps_cyl)
    rw [hcap U hU_open hU_bdd, hgw_U] at hgw_le
    have hreal : Real.pi * 2 ^ 2 ≤ Real.pi * 1 ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hgw_le
    nlinarith [Real.pi_pos]
  -- Deduce conformality of `B.symm`, hence `B`, hence `A`:
  let σ_B : SymplecticForm Eₙ := σ₀.transport B
  have hzero_B : ∀ x y : Eₙ, σ₀ x y = 0 → σ_B x y = 0 := fun x y hxy ↦ by
    by_contra hne
    exact hnoniso (B.symm x) (B.symm y) hne (by simpa [B.apply_symm_apply] using hxy)
  obtain ⟨c', hc'_ne, hc'_eq⟩ := exists_conformality_of_zero_imp_zero σ_B hzero_B
  let c : ℝ := c'⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hc'_ne
  have hB_conf (u v : Eₙ) : σ₀ (B u) (B v) = c * σ₀ u v := by
    have h := hc'_eq (B u) (B v)
    simp only [σ_B, SymplecticForm.transport_apply, B.symm_apply_apply] at h
    change σ₀ u v = c' * σ₀ (B u) (B v) at h
    rw [h]; dsimp [c]; field_simp [hc'_ne]
  have hAB (v : Eₙ) : A (B v) = c • v := by
    refine sub_eq_zero.mp (σ₀.separatingLeft (A (B v) - c • v) fun u ↦ ?_)
    have hu : σ₀ u (A (B v) - c • v) = 0 := by
      change σ₀.toBilinForm u (A (B v) - c • v) = 0
      rw [map_sub, map_smul]; change σ₀ u (A (B v)) - c * σ₀ u v = 0
      rw [← hB u (B v), hB_conf u v, sub_self]
    have hskew := σ₀.neg_eq u (A (B v) - c • v)
    linarith
  have hBA (x : Eₙ) : B (A x) = c • x := by
    apply A.injective
    rw [hAB (A x), map_smul]
  refine ⟨c, hc_ne, fun x y ↦ ?_⟩
  change σ₀ (A x) (A y) = c * σ₀ x y
  rw [← hB (A x) y, hBA x]
  change (σ₀.toBilinForm (c • x)) y = c * σ₀ x y
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Compact-inside-open uniform ball margin in a normed space. -/
private lemma exists_pos_ball_subset_of_isCompact_subset_isOpen {V : Type*}
    [SeminormedAddCommGroup V] {K Ω : Set V} (hK : IsCompact K) (hΩ : IsOpen Ω) (hsub : K ⊆ Ω) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, Metric.ball x η ⊆ Ω := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 (2 * r) ⊆ Ω := fun x ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x.1 (hsub x.2)
    exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ r (two_ne_zero' ℝ)] using hball⟩
  choose r hr_pos hr_sub using hrad
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (r x))
    (fun _ ↦ Metric.isOpen_ball)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos _)⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs hx₀)
    exact ⟨i, hi⟩
  refine ⟨s.inf' hs_ne r, (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ hr_pos i, fun x hx y hy ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
  apply hr_sub i
  rw [Metric.mem_ball] at hy hxi ⊢
  have hle : s.inf' hs_ne r ≤ r i := Finset.inf'_le r hi
  linarith [dist_triangle y x i.1]

/-- **Forward Darboux blow-up inequality:** if $F \colon E_n \to E_n$ satisfies $F(0) = 0$, has
derivative $A \in \mathrm{GL}(E_n)$ at $0$, and can be approximated uniformly on arbitrarily small
closed balls around $0$ by smooth injective local symplectomorphisms, then
$c_{\mathrm{G}}(U) \le c_{\mathrm{G}}(A(U))$ for every bounded open subset $U \subseteq E_n$. -/
private lemma gromovWidth_le_image_of_local_symplectic_approx {n : ℕ}
    {W : Set (EucSymp n)} (hW : IsOpen W) (h0W : 0 ∈ W)
    {F : EucSymp n → EucSymp n} (hF0 : F 0 = 0) (A : EucSymp n ≃L[ℝ] EucSymp n)
    (hFd : HasFDerivAt F A.toContinuousLinearMap 0)
    (happ : ∀ (r₀ δ : ℝ), 0 < r₀ → 0 < δ → Metric.closedBall 0 r₀ ⊆ W →
      ∃ (O : Set (EucSymp n)) (f : EucSymp n → EucSymp n),
        IsOpen O ∧ Metric.closedBall 0 r₀ ⊆ O ∧ ContDiffOn ℝ ∞ f O ∧ InjOn f O ∧
        (∀ x ∈ O, ∀ u v, stdSymplecticForm (fderiv ℝ f x u) (fderiv ℝ f x v) =
          stdSymplecticForm u v) ∧
        ∀ x ∈ Metric.closedBall 0 r₀, ‖f x - F x‖ < δ)
    {U : Set (EucSymp n)} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) :
    gromovWidth n U ≤ gromovWidth n (A '' U) := by
  let Eₙ := EucSymp n
  let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  rw [gromovWidth_def]
  refine iSup₂_le fun R hR ↦ iSup_le fun ⟨ψ, hψ⟩ ↦ le_of_forall_lt fun q hq ↦ ?_
  have hψ_iff := SymplecticForm.isSymplecticEmbeddingOn_iff.mp hψ
  have hA_pos : 0 < Real.pi * R ^ 2 := by positivity
  have hq_top : q ≠ ⊤ := ne_top_of_lt hq
  have hq' : ENNReal.ofReal q.toReal < ENNReal.ofReal (Real.pi * R ^ 2) := by
    rwa [ENNReal.ofReal_toReal hq_top]
  have hq_lt : q.toReal < Real.pi * R ^ 2 := (ENNReal.ofReal_lt_ofReal_iff hA_pos).mp hq'
  let m : ℝ := (max 0 q.toReal + Real.pi * R ^ 2) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith [le_max_left (0 : ℝ) q.toReal]
  have hm_lt : m < Real.pi * R ^ 2 := by
    have hmax_lt : max 0 q.toReal < Real.pi * R ^ 2 := max_lt hA_pos hq_lt
    dsimp [m]; linarith
  let R' : ℝ := Real.sqrt (m / Real.pi)
  have hR'_pos : 0 < R' := Real.sqrt_pos.mpr (div_pos hm_pos Real.pi_pos)
  have hR'_sq : Real.pi * R' ^ 2 = m := by
    dsimp [R']; rw [Real.sq_sqrt (div_nonneg hm_pos.le Real.pi_pos.le)]
    exact mul_div_cancel₀ m Real.pi_ne_zero
  have hR'_lt : R' < R := by
    have hsq_lt : R' ^ 2 < R ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith
  let K_ball : Set Eₙ := {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ R' ^ 2}
  have hK_sub_box : K_ball ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R' ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R' := fun x hx ↦ by
    dsimp [K_ball] at hx
    exact ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x.1, sq_nonneg ‖x.2‖],
      by rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x.2, sq_nonneg ‖x.1‖]⟩
  have hK_closed : IsClosed K_ball :=
    isClosed_le ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have hK_compact : IsCompact K_ball :=
    ((isCompact_closedBall 0 R').prod (isCompact_closedBall 0 R')).of_isClosed_subset
      hK_closed hK_sub_box
  have hK_sub_R : K_ball ⊆ symplecticBall n R := fun x hx ↦
    (mem_symplecticBall_iff_sq hR).mpr (lt_of_le_of_lt hx (by nlinarith))
  have hball_sub_K : symplecticBall n R' ⊆ K_ball := fun x hx ↦
    ((mem_symplecticBall_iff_sq hR'_pos).mp hx).le
  let C : Set Eₙ := A '' (ψ '' K_ball)
  have hC_compact : IsCompact C :=
    (hK_compact.image_of_continuousOn (hψ_iff.1.continuousOn.mono hK_sub_R)).image A.continuous
  have hC_sub : C ⊆ A '' U := image_mono (hψ_iff.2.1.mono_left hK_sub_R).image_subset
  obtain ⟨η, hη_pos, hη_ball⟩ :=
    exists_pos_ball_subset_of_isCompact_subset_isOpen hC_compact (A.toHomeomorph.isOpenMap U hU)
      hC_sub
  obtain ⟨M_U, hU_ball⟩ := hUbdd.subset_ball (0 : Eₙ)
  let B₀ : ℝ := max M_U 1
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right M_U 1)
  have hU_B₀ : U ⊆ Metric.closedBall (0 : Eₙ) B₀ := fun x hx ↦ by
    have hx' := hU_ball hx; rw [Metric.mem_ball, dist_zero_right] at hx'
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx'.le.trans (le_max_left M_U 1)
  obtain ⟨r_W, hr_W_pos, hr_W_sub⟩ := Metric.isOpen_iff.mp hW 0 h0W
  have hlit := Asymptotics.isLittleO_iff.mp hFd.isLittleO (show 0 < η / (4 * B₀) by positivity)
  rw [Metric.eventually_nhds_iff] at hlit
  obtain ⟨r_T, hr_T_pos, hr_T⟩ := hlit
  let r : ℝ := min (r_W / (2 * B₀)) (r_T / (2 * B₀))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hrB₀_W : r * B₀ < r_W := by
    have : r * B₀ ≤ r_W / 2 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hB₀_pos.le).trans_eq
      (by field_simp [hB₀_pos.ne'])
    linarith
  have hrB₀_T : r * B₀ < r_T := by
    have : r * B₀ ≤ r_T / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hB₀_pos.le).trans_eq
      (by field_simp [hB₀_pos.ne'])
    linarith
  have hcb_W : Metric.closedBall (0 : Eₙ) (r * B₀) ⊆ W := fun z hz ↦ by
    apply hr_W_sub; rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]; linarith
  obtain ⟨O, f, hO_open, hcb_O, hf_cd, hf_inj, hf_symp, hf_close⟩ :=
    happ (r * B₀) (r * (η / 2)) (mul_pos hr_pos hB₀_pos) (by positivity) hcb_W
  let h : Eₙ → Eₙ := fun x ↦ r⁻¹ • f (r • x)
  have hU_in_O : ∀ x ∈ U, r • x ∈ O := fun x hx ↦ hcb_O <| by
    have hxB := hU_B₀ hx; rw [Metric.mem_closedBall, dist_zero_right] at hxB ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_left hxB hr_pos.le
  have hh_cd : ContDiffOn ℝ ∞ h U :=
    ((contDiff_const (c := r⁻¹)).smul contDiff_id).contDiffOn.comp
      (hf_cd.comp ((contDiff_const (c := r)).smul contDiff_id).contDiffOn hU_in_O)
      (mapsTo_univ _ _)
  have hh_inj : InjOn h U := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have hf_eq : f (r • x₁) = f (r • x₂) := by
      simpa [h, smul_smul, mul_inv_cancel₀ hr_pos.ne'] using congrArg (r • ·) heq
    have hrx := hf_inj (hU_in_O x₁ hx₁) (hU_in_O x₂ hx₂) hf_eq
    simpa [smul_smul, inv_mul_cancel₀ hr_pos.ne'] using congrArg (r⁻¹ • ·) hrx
  have hh_symp : ∀ x ∈ U, ∀ u v, σ₀ (fderiv ℝ h x u) (fderiv ℝ h x v) = σ₀ u v := by
    intro x hx u v
    have hfd_in : HasFDerivAt (fun y : Eₙ ↦ r • y) (r • ContinuousLinearMap.id ℝ Eₙ) x :=
      (ContinuousLinearMap.id ℝ Eₙ).hasFDerivAt.const_smul r
    have hfd_f : DifferentiableAt ℝ f (r • x) :=
      (hf_cd.contDiffAt (hO_open.mem_nhds (hU_in_O x hx))).differentiableAt (by simp)
    have hfd_h : HasFDerivAt h
        (r⁻¹ • ((fderiv ℝ f (r • x)).comp (r • ContinuousLinearMap.id ℝ Eₙ))) x :=
      (hfd_f.hasFDerivAt.comp x hfd_in).const_smul r⁻¹
    rw [hfd_h.fderiv]
    have hcancel : ∀ w, (r⁻¹ • ((fderiv ℝ f (r • x)).comp (r • ContinuousLinearMap.id ℝ Eₙ))) w =
        fderiv ℝ f (r • x) w := fun w ↦ by simp [smul_smul, inv_mul_cancel₀ hr_pos.ne']
    rw [hcancel u, hcancel v]; exact hf_symp (r • x) (hU_in_O x hx) u v
  have hh_close : ∀ x ∈ U, ‖h x - A x‖ < η := by
    intro x hx
    have hxB := hU_B₀ hx; rw [Metric.mem_closedBall, dist_zero_right] at hxB
    have hnorm_rx : ‖r • x‖ ≤ r * B₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact mul_le_mul_of_nonneg_left hxB hr_pos.le
    have hrx_cb : r • x ∈ Metric.closedBall (0 : Eₙ) (r * B₀) := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hT_bound := hr_T (by rw [dist_zero_right]; exact lt_of_le_of_lt hnorm_rx hrB₀_T)
    simp only [sub_zero, hF0] at hT_bound
    have hF_A : ‖r⁻¹ • F (r • x) - A x‖ ≤ η / 4 := by
      have hrewrite : r⁻¹ • F (r • x) - A x = r⁻¹ • (F (r • x) - A (r • x)) := by
        rw [smul_sub, map_smul, inv_smul_smul₀ hr_pos.ne']
      rw [hrewrite, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      calc r⁻¹ * ‖F (r • x) - A.toContinuousLinearMap (r • x)‖
          ≤ r⁻¹ * (η / (4 * B₀) * ‖r • x‖) :=
            mul_le_mul_of_nonneg_left hT_bound (inv_nonneg.mpr hr_pos.le)
        _ ≤ r⁻¹ * (η / (4 * B₀) * (r * B₀)) := by gcongr
        _ = η / 4 := by field_simp [hr_pos.ne', hB₀_pos.ne']
    have hf_F : ‖h x - r⁻¹ • F (r • x)‖ < η / 2 := by
      dsimp [h]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      calc r⁻¹ * ‖f (r • x) - F (r • x)‖ < r⁻¹ * (r * (η / 2)) :=
            mul_lt_mul_of_pos_left (hf_close (r • x) hrx_cb) (inv_pos.mpr hr_pos)
        _ = η / 2 := inv_mul_cancel_left₀ hr_pos.ne' _
    linarith [norm_sub_le_norm_sub_add_norm_sub (h x) (r⁻¹ • F (r • x)) (A x)]
  have hψK_sub : ψ '' K_ball ⊆ U := (hψ_iff.2.1.mono_left hK_sub_R).image_subset
  have hmaps_h : MapsTo h (ψ '' K_ball) (A '' U) := by
    rintro _ ⟨x, hxK, rfl⟩
    exact hη_ball (A (ψ x)) ⟨ψ x, ⟨x, hxK, rfl⟩, rfl⟩
      (by rw [Metric.mem_ball, dist_eq_norm]; exact hh_close (ψ x) (hψ_iff.2.1 (hK_sub_R hxK)))
  have hemb_comp : σ₀.IsSymplecticEmbeddingOn (symplecticBall n R') (A '' U) (h ∘ ψ) := by
    rw [SymplecticForm.isSymplecticEmbeddingOn_iff]
    have hmaps' : MapsTo ψ (symplecticBall n R') (ψ '' K_ball) := fun x hx ↦
      ⟨x, hball_sub_K hx, rfl⟩
    refine ⟨hh_cd.comp (hψ_iff.1.mono (hball_sub_K.trans hK_sub_R)) (hmaps'.mono_right hψK_sub),
      hmaps_h.comp hmaps',
      (hh_inj.mono hψK_sub).comp (hψ_iff.2.2.1.mono (hball_sub_K.trans hK_sub_R)) hmaps', ?_⟩
    intro x hx u v
    have hxR : x ∈ symplecticBall n R := hK_sub_R (hball_sub_K hx)
    have hxU : ψ x ∈ U := hψ_iff.2.1 hxR
    have hdψ : DifferentiableAt ℝ ψ x :=
      (hψ_iff.1.contDiffAt ((isOpen_symplecticBall n R).mem_nhds hxR)).differentiableAt (by simp)
    have hdh : DifferentiableAt ℝ h (ψ x) :=
      (hh_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    rw [fderiv_comp x hdh hdψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hh_symp (ψ x) hxU, hψ_iff.2.2.2 x hxR]
  have hle_gw := le_gromovWidth_of_isSymplecticEmbeddingOn hR'_pos hemb_comp
  rw [hR'_sq] at hle_gw
  have hq_lt_m : q < ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_toReal hq_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr
      (by dsimp [m]; linarith [le_max_right (0 : ℝ) q.toReal])
  exact lt_of_lt_of_le hq_lt_m hle_gw

/-- Coordinate splitting of $\mathbb{R}^{m+1} \times \mathbb{R}^{m+1}$ into
$(\mathbb{R}^m \times \mathbb{R}^m) \times (\mathbb{R}^1 \times \mathbb{R}^1)$. -/
private def splitStabilizedEquiv (m : ℕ) : EucSymp (m + 1) ≃ₗ[ℝ] EucSymp m × EucSymp 1 where
  toFun z :=
    ((WithLp.toLp 2 fun i : Fin m ↦ z.1 (Fin.castSucc i),
        WithLp.toLp 2 fun i : Fin m ↦ z.2 (Fin.castSucc i)),
      (WithLp.toLp 2 fun _ : Fin 1 ↦ z.1 (Fin.last m),
        WithLp.toLp 2 fun _ : Fin 1 ↦ z.2 (Fin.last m)))
  invFun p :=
    (WithLp.toLp 2 (Fin.snoc p.1.1 (p.2.1 0)), WithLp.toLp 2 (Fin.snoc p.1.2 (p.2.2 0)))
  left_inv z := by refine Prod.ext ?_ ?_ <;> (ext j; cases j using Fin.lastCases <;> simp)
  right_inv p :=
    Prod.ext (Prod.ext (by ext i; simp) (by ext i; simp))
      (Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp)
        (by ext i; rw [Subsingleton.elim i 0]; simp))
  map_add' _ _ := by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (ext i; simp)
  map_smul' _ _ := by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (ext i; simp)

private lemma stdSymplecticForm_splitStabilizedEquiv (m : ℕ) (u v : EucSymp (m + 1)) :
    stdSymplecticForm u v =
      stdSymplecticForm (splitStabilizedEquiv m u).1 (splitStabilizedEquiv m v).1 +
        stdSymplecticForm (splitStabilizedEquiv m u).2 (splitStabilizedEquiv m v).2 := by
  simp only [stdSymplecticForm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_castSucc, Fintype.sum_unique, splitStabilizedEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private def splitStabilizedCLE (m : ℕ) : EucSymp (m + 1) ≃L[ℝ] EucSymp m × EucSymp 1 :=
  (splitStabilizedEquiv m).toContinuousLinearEquiv

private lemma splitStabilizedCLE_apply (m : ℕ) (z : EucSymp (m + 1)) :
    splitStabilizedCLE m z = splitStabilizedEquiv m z := rfl

/-- **Euclidean stabilized blow-up rigidity ($m \ge 1$):** if mutually inverse local maps
$f_M, g_M$ around $0 \in \mathbb{R}^m \times \mathbb{R}^m$ with derivatives $A_M, A_M^{-1}$ at $0$
can each be approximated uniformly on compact subsets by smooth injective local symplectomorphisms,
then $A_M$ preserves `stdSymplecticForm`. -/
private lemma isSymplectic_of_local_symplectic_approx_fwd_inv {m : ℕ} (hm : 1 ≤ m)
    {W₁_M W₂_M : Set (EucSymp m)} (hW₁_M_open : IsOpen W₁_M) (hW₂_M_open : IsOpen W₂_M)
    (h0_W₁_M : 0 ∈ W₁_M) (h0_W₂_M : 0 ∈ W₂_M) {f_M g_M : EucSymp m → EucSymp m}
    (hf_M_0 : f_M 0 = 0) (hg_M_0 : g_M 0 = 0) (A_M : EucSymp m ≃L[ℝ] EucSymp m)
    (hA_M_fwd : HasFDerivAt f_M A_M.toContinuousLinearMap 0)
    (hA_M_inv : HasFDerivAt g_M A_M.symm.toContinuousLinearMap 0)
    (happ₁ : ∀ (K : Set (EucSymp m)) (δ : ℝ), IsCompact K → K ⊆ W₁_M → 0 < δ →
      ∃ (O : Set (EucSymp m)) (f : EucSymp m → EucSymp m),
        IsOpen O ∧ K ⊆ O ∧ ContDiffOn ℝ ∞ f O ∧ InjOn f O ∧
        (∀ x ∈ O, ∀ u v, stdSymplecticForm (fderiv ℝ f x u) (fderiv ℝ f x v) =
          stdSymplecticForm u v) ∧ ∀ x ∈ K, ‖f x - f_M x‖ < δ)
    (happ₂ : ∀ (K : Set (EucSymp m)) (δ : ℝ), IsCompact K → K ⊆ W₂_M → 0 < δ →
      ∃ (O : Set (EucSymp m)) (f : EucSymp m → EucSymp m),
        IsOpen O ∧ K ⊆ O ∧ ContDiffOn ℝ ∞ f O ∧ InjOn f O ∧
        (∀ x ∈ O, ∀ u v, stdSymplecticForm (fderiv ℝ f x u) (fderiv ℝ f x v) =
          stdSymplecticForm u v) ∧ ∀ x ∈ K, ‖f x - g_M x‖ < δ) :
    ∀ u v, stdSymplecticForm (A_M u) (A_M v) = stdSymplecticForm u v := by
  let Em := EucSymp m; let E1 := EucSymp 1; let Em1 := EucSymp (m + 1)
  let S := splitStabilizedCLE m
  let A_stab : Em1 ≃L[ℝ] Em1 :=
    S.trans ((A_M.prodCongr (ContinuousLinearEquiv.refl ℝ E1)).trans S.symm)
  let W₁ : Set Em1 := S ⁻¹' (W₁_M ×ˢ univ)
  let W₂ : Set Em1 := S ⁻¹' (W₂_M ×ˢ univ)
  have hW₁_open : IsOpen W₁ := (hW₁_M_open.prod isOpen_univ).preimage S.continuous
  have hW₂_open : IsOpen W₂ := (hW₂_M_open.prod isOpen_univ).preimage S.continuous
  have h0_W₁ : (0 : Em1) ∈ W₁ := by simp [W₁, map_zero, h0_W₁_M]
  have h0_W₂ : (0 : Em1) ∈ W₂ := by simp [W₂, map_zero, h0_W₂_M]
  let F_stab : Em1 → Em1 := fun z ↦ S.symm (f_M (S z).1, (S z).2)
  let G_stab : Em1 → Em1 := fun z ↦ S.symm (g_M (S z).1, (S z).2)
  have hF_stab_0 : F_stab 0 = 0 := by simp [F_stab, map_zero, hf_M_0]
  have hG_stab_0 : G_stab 0 = 0 := by simp [G_stab, map_zero, hg_M_0]
  let π₁ : Em1 → Em := fun z ↦ (S z).1
  have h1_0 : HasFDerivAt π₁
      ((ContinuousLinearMap.fst ℝ Em E1).comp S.toContinuousLinearMap) 0 :=
    (ContinuousLinearMap.fst ℝ Em E1).hasFDerivAt.comp (0 : Em1) S.hasFDerivAt
  have h2_0 : HasFDerivAt (fun z : Em1 ↦ (S z).2)
      ((ContinuousLinearMap.snd ℝ Em E1).comp S.toContinuousLinearMap) 0 :=
    (ContinuousLinearMap.snd ℝ Em E1).hasFDerivAt.comp (0 : Em1) S.hasFDerivAt
  have h0eq : π₁ 0 = 0 := by simp [π₁, map_zero]
  have hF_stab_d : HasFDerivAt F_stab A_stab.toContinuousLinearMap 0 := by
    have hA_fwd' : HasFDerivAt f_M A_M.toContinuousLinearMap (π₁ 0) := by rwa [h0eq]
    have hf1 := hA_fwd'.comp (0 : Em1) h1_0
    refine (S.symm.hasFDerivAt.comp (0 : Em1) (hf1.prodMk h2_0)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    exact congrArg S.symm (Prod.ext rfl rfl)
  have hG_stab_d : HasFDerivAt G_stab A_stab.symm.toContinuousLinearMap 0 := by
    have hA_inv' : HasFDerivAt g_M A_M.symm.toContinuousLinearMap (π₁ 0) := by rwa [h0eq]
    have hg1 := hA_inv'.comp (0 : Em1) h1_0
    refine (S.symm.hasFDerivAt.comp (0 : Em1) (hg1.prodMk h2_0)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    apply S.injective
    simp only [A_stab, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply]; rfl
  -- Helper lifting an `Em`-approximation on `W_M` to `Em1`:
  have hlift : ∀ {W_M : Set Em} {h_M : Em → Em},
      (∀ (K : Set Em) (δ : ℝ), IsCompact K → K ⊆ W_M → 0 < δ →
        ∃ (O_M : Set Em) (f_a : Em → Em), IsOpen O_M ∧ K ⊆ O_M ∧ ContDiffOn ℝ ∞ f_a O_M ∧
          InjOn f_a O_M ∧
          (∀ x ∈ O_M, ∀ u v, stdSymplecticForm (fderiv ℝ f_a x u) (fderiv ℝ f_a x v) =
            stdSymplecticForm u v) ∧
          ∀ x ∈ K, ‖f_a x - h_M x‖ < δ) →
      ∀ (r₀ δ : ℝ), 0 < r₀ → 0 < δ → Metric.closedBall (0 : Em1) r₀ ⊆ S ⁻¹' (W_M ×ˢ univ) →
        ∃ (O : Set Em1) (f : Em1 → Em1), IsOpen O ∧ Metric.closedBall 0 r₀ ⊆ O ∧
          ContDiffOn ℝ ∞ f O ∧ InjOn f O ∧
          (∀ x ∈ O, ∀ u v, stdSymplecticForm (fderiv ℝ f x u) (fderiv ℝ f x v) =
            stdSymplecticForm u v) ∧
          ∀ x ∈ Metric.closedBall 0 r₀, ‖f x - S.symm (h_M (S x).1, (S x).2)‖ < δ := by
    intro W_M h_M happ r₀ δ hr₀ hδ hcb
    let K_M : Set Em := (Prod.fst ∘ S) '' Metric.closedBall (0 : Em1) r₀
    have hK_M : IsCompact K_M :=
      (isCompact_closedBall (0 : Em1) r₀).image (continuous_fst.comp S.continuous)
    have hK_sub : K_M ⊆ W_M := by rintro _ ⟨z, hz, rfl⟩; exact (hcb hz).1
    let N_norm : ℝ := max ‖S.symm.toContinuousLinearMap‖ 1
    have hN_pos : 0 < N_norm := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    obtain ⟨O_M, f_a, hO_M_open, hK_O_M, hf_cd, hf_inj, hf_symp, hf_close⟩ :=
      happ K_M (δ / N_norm) hK_M hK_sub (div_pos hδ hN_pos)
    let O : Set Em1 := S ⁻¹' (O_M ×ˢ univ)
    have hO_open : IsOpen O := (hO_M_open.prod isOpen_univ).preimage S.continuous
    have hcb_O : Metric.closedBall (0 : Em1) r₀ ⊆ O := fun z hz ↦ ⟨hK_O_M ⟨z, hz, rfl⟩, trivial⟩
    let f : Em1 → Em1 := fun z ↦ S.symm (f_a (S z).1, (S z).2)
    have hmaps_O1 : MapsTo (fun z : Em1 ↦ (S z).1) O O_M := fun _ hz ↦ hz.1
    have hf_O_cd : ContDiffOn ℝ ∞ f O :=
      S.symm.contDiff.comp_contDiffOn
        ((hf_cd.comp ((ContinuousLinearMap.fst ℝ Em E1).comp
            S.toContinuousLinearMap).contDiff.contDiffOn hmaps_O1).prodMk
          ((ContinuousLinearMap.snd ℝ Em E1).comp
            S.toContinuousLinearMap).contDiff.contDiffOn)
    have hf_O_inj : InjOn f O := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      obtain ⟨hp1, hp2⟩ := Prod.mk.inj (S.symm.injective heq)
      exact S.injective (Prod.ext (hf_inj hz₁.1 hz₂.1 hp1) hp2)
    refine ⟨O, f, hO_open, hcb_O, hf_O_cd, hf_O_inj, ?_, ?_⟩
    · intro z hz u v
      have h1 : HasFDerivAt (fun x : Em1 ↦ (S x).1)
          ((ContinuousLinearMap.fst ℝ Em E1).comp S.toContinuousLinearMap) z :=
        (ContinuousLinearMap.fst ℝ Em E1).hasFDerivAt.comp z S.hasFDerivAt
      have h2 : HasFDerivAt (fun x : Em1 ↦ (S x).2)
          ((ContinuousLinearMap.snd ℝ Em E1).comp S.toContinuousLinearMap) z :=
        (ContinuousLinearMap.snd ℝ Em E1).hasFDerivAt.comp z S.hasFDerivAt
      have hdf_z : DifferentiableAt ℝ f_a (S z).1 :=
        (hf_cd.contDiffAt (hO_M_open.mem_nhds hz.1)).differentiableAt (by simp)
      have hfd_f : HasFDerivAt f _ z :=
        S.symm.hasFDerivAt.comp z ((hdf_z.hasFDerivAt.comp z h1).prodMk h2)
      rw [hfd_f.fderiv, stdSymplecticForm_splitStabilizedEquiv,
        stdSymplecticForm_splitStabilizedEquiv m u v]
      have hsplit_apply (w : Em1) : splitStabilizedEquiv m
          ((S.symm.toContinuousLinearMap.comp
            (((fderiv ℝ f_a (S z).1).comp
                ((ContinuousLinearMap.fst ℝ Em E1).comp S.toContinuousLinearMap)).prod
              ((ContinuousLinearMap.snd ℝ Em E1).comp S.toContinuousLinearMap))) w) =
          (fderiv ℝ f_a (S z).1 (splitStabilizedEquiv m w).1,
            (splitStabilizedEquiv m w).2) := by
        rw [← splitStabilizedCLE_apply]; exact S.apply_symm_apply _
      rw [hsplit_apply u, hsplit_apply v, ← splitStabilizedCLE_apply, hf_symp (S z).1 hz.1]
    · intro z hz
      have hdiff : f z - S.symm (h_M (S z).1, (S z).2) =
          S.symm.toContinuousLinearMap (f_a (S z).1 - h_M (S z).1, 0) := by
        dsimp [f]; rw [← map_sub]; congr 1; simp
      rw [hdiff]
      have hle_op := S.symm.toContinuousLinearMap.le_opNorm (f_a (S z).1 - h_M (S z).1, (0 : E1))
      have hprod_norm : ‖(f_a (S z).1 - h_M (S z).1, (0 : E1))‖ = ‖f_a (S z).1 - h_M (S z).1‖ := by
        simp [Prod.norm_def]
      rw [hprod_norm] at hle_op
      have hlt_z := hf_close (S z).1 ⟨z, hz, rfl⟩
      calc ‖S.symm.toContinuousLinearMap (f_a (S z).1 - h_M (S z).1, 0)‖
          ≤ N_norm * ‖f_a (S z).1 - h_M (S z).1‖ :=
            hle_op.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _))
        _ < N_norm * (δ / N_norm) := mul_lt_mul_of_pos_left hlt_z hN_pos
        _ = δ := mul_div_cancel₀ δ hN_pos.ne'
  have hcap_stab : ∀ U : Set Em1, IsOpen U → Bornology.IsBounded U →
      gromovWidth (m + 1) (A_stab '' U) = gromovWidth (m + 1) U := by
    intro U hU hUbdd
    have hle1 := gromovWidth_le_image_of_local_symplectic_approx hW₁_open h0_W₁ hF_stab_0 A_stab
      hF_stab_d (hlift happ₁) hU hUbdd
    have hAU_open : IsOpen (A_stab '' U) := A_stab.toHomeomorph.isOpenMap U hU
    have hAU_bdd : Bornology.IsBounded (A_stab '' U) :=
      A_stab.toContinuousLinearMap.lipschitzWith.isBounded_image hUbdd
    have hle2 := gromovWidth_le_image_of_local_symplectic_approx hW₂_open h0_W₂ hG_stab_0
      A_stab.symm hG_stab_d (hlift happ₂) hAU_open hAU_bdd
    have hcan : A_stab.symm '' (A_stab '' U) = U := by ext z; simp
    rw [hcan] at hle2
    exact le_antisymm hle2 hle1
  obtain ⟨c, _, hc_conf⟩ :=
    exists_conformality_of_gromovWidth_preserving (show 2 ≤ m + 1 by omega) A_stab hcap_stab
  let q_last : Em1 := S.symm (0, (EuclideanSpace.single 0 1, 0))
  let p_last : Em1 := S.symm (0, (0, EuclideanSpace.single 0 1))
  have hA_q : A_stab q_last = q_last := by
    dsimp [A_stab, q_last]; simp [S.apply_symm_apply]
  have hA_p : A_stab p_last = p_last := by
    dsimp [A_stab, p_last]; simp [S.apply_symm_apply]
  have hqp_one : stdSymplecticForm q_last p_last = 1 := by
    rw [stdSymplecticForm_splitStabilizedEquiv, ← splitStabilizedCLE_apply,
      ← splitStabilizedCLE_apply]
    change stdSymplecticForm (S q_last).1 (S p_last).1 +
      stdSymplecticForm (S q_last).2 (S p_last).2 = 1
    rw [S.apply_symm_apply, S.apply_symm_apply]
    simp [stdSymplecticForm_apply]
  have hc_one : c = 1 := by
    have h := hc_conf q_last p_last
    rw [hA_q, hA_p, hqp_one, mul_one] at h
    exact h.symm
  intro u v
  let u' : Em1 := S.symm (u, 0)
  let v' : Em1 := S.symm (v, 0)
  have h := hc_conf u' v'
  rw [hc_one, one_mul, stdSymplecticForm_splitStabilizedEquiv,
    stdSymplecticForm_splitStabilizedEquiv m u' v', ← splitStabilizedCLE_apply,
    ← splitStabilizedCLE_apply, ← splitStabilizedCLE_apply, ← splitStabilizedCLE_apply] at h
  have hAu : S (A_stab u') = (A_M u, 0) := by
    dsimp [A_stab, u']; simp [S.apply_symm_apply]
  have hAv : S (A_stab v') = (A_M v, 0) := by
    dsimp [A_stab, v']; simp [S.apply_symm_apply]
  have hsu : S u' = (u, 0) := S.apply_symm_apply _
  have hsv : S v' = (v, 0) := S.apply_symm_apply _
  rw [hAu, hAv, hsu, hsv] at h
  simpa [stdSymplecticForm_apply] using h

/-- Compact-open uniform approximation in Darboux coordinates for any homeomorphism in
`cZeroSymplecticSubgroup`. -/
private lemma exists_darboux_symplectomorphism_close
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} {g : M ≃ₜ M} (hg : g ∈ σ.cZeroSymplecticSubgroup)
    {m : ℕ} (χ₁ χ₂ : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) M
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ∞)
    (hχ₁ : ∀ x ∈ χ₁.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I χ₁ x v) (mvfderiv I χ₁ x w))
    (hχ₂ : ∀ x ∈ χ₂.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I χ₂ x v) (mvfderiv I χ₂ x w))
    {K : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    (hK_t1 : K ⊆ χ₁.target) (hK_t2 : ∀ x ∈ K, g (χ₁.symm x) ∈ χ₂.source)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) (f : _ → _),
      IsOpen O ∧ K ⊆ O ∧ ContDiffOn ℝ ∞ f O ∧ InjOn f O ∧
      (∀ x ∈ O, ∀ u v, stdSymplecticForm (fderiv ℝ f x u) (fderiv ℝ f x v) =
        stdSymplecticForm u v) ∧
      ∀ x ∈ K, ‖f x - χ₂ (g (χ₁.symm x))‖ < δ := by
  let Em := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
  let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin m))
  let W₁ : Set Em := χ₁.target ∩ χ₁.symm ⁻¹' (g ⁻¹' χ₂.source)
  have hW₁_open : IsOpen W₁ :=
    χ₁.symm.toOpenPartialHomeomorph.isOpen_inter_preimage (χ₂.open_source.preimage g.continuous)
  have hK_W₁ : K ⊆ W₁ := fun x hx ↦ ⟨hK_t1 hx, hK_t2 x hx⟩
  let F₀ : Em → Em := fun x ↦ χ₂ (g (χ₁.symm x))
  have hF₀_cont : ContinuousOn F₀ W₁ :=
    χ₂.contMDiffOn_toFun.continuousOn.comp
      (g.continuous.comp_continuousOn
        (χ₁.symm.contMDiffOn_toFun.continuousOn.mono inter_subset_left))
      fun x hx ↦ hx.2
  have hloc : ∀ x : K, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x.1 ρ ⊆ W₁ ∧
      (∀ z ∈ Metric.closedBall x.1 ρ, ‖F₀ z - F₀ x.1‖ < δ / 2) := fun x ↦ by
    have hcontAt : ContinuousAt F₀ x.1 := hF₀_cont.continuousAt (hW₁_open.mem_nhds (hK_W₁ x.2))
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hW₁_open x.1 (hK_W₁ x.2)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hcontAt (δ / 2) (half_pos hδ)
    let ρ := min (r₁ / 2) (r₂ / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
    refine ⟨ρ, hρ_pos, fun z hz ↦ hr₁ ?_, fun z hz ↦ ?_⟩
    · rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]
      exact lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))
    · have hd := hr₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos)))
      rwa [dist_eq_norm] at hd
  choose ρ hρ_pos hρ_W₁ hρ_osc using hloc
  have hex_φ : ∃ φ : M ≃ₘ⟮I, I⟯ M, φ ∈ SmoothForm.diffeomorphStabilizer σ ∧
      ∀ x ∈ K, φ (χ₁.symm x) ∈ χ₂.source ∧ ‖χ₂ (φ (χ₁.symm x)) - F₀ x‖ < δ := by
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact ⟨1, (SmoothForm.diffeomorphStabilizer σ).one_mem, fun _ hx ↦ hx.elim⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (ρ x))
      (fun _ ↦ Metric.isOpen_ball)
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos _)⟩
    let V_open (i : K) : Set M := χ₂.source ∩ χ₂ ⁻¹' Metric.ball (F₀ i.1) (δ / 2)
    have hV_open (i : K) : IsOpen (V_open i) :=
      χ₂.toOpenPartialHomeomorph.isOpen_inter_preimage Metric.isOpen_ball
    let C_comp (i : K) : Set M := χ₁.symm '' Metric.closedBall i.1 (ρ i)
    have hC_comp (i : K) : IsCompact (C_comp i) :=
      (isCompact_closedBall i.1 (ρ i)).image_of_continuousOn
        (χ₁.symm.contMDiffOn_toFun.continuousOn.mono ((hρ_W₁ i).trans inter_subset_left))
    have hmaps_g (i : K) : MapsTo (g : C(M, M)) (C_comp i) (V_open i) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(hρ_W₁ i hz).2, ?_⟩
      rw [mem_preimage, Metric.mem_ball, dist_eq_norm]
      exact hρ_osc i z hz
    have hev_C : ∀ᶠ h_cm : C(M, M) in 𝓝 (g : C(M, M)),
        ∀ i ∈ s, MapsTo h_cm (C_comp i) (V_open i) :=
      (Filter.eventually_all_finset s).mpr fun i _ ↦
        ContinuousMap.eventually_mapsTo (hC_comp i) (hV_open i) (hmaps_g i)
    let _ : TopologicalSpace (M ≃ₜ M) := Homeomorph.cZeroTopology M
    have hcont_toCM : Continuous (fun h : M ≃ₜ M ↦ (h : C(M, M))) :=
      (Homeomorph.continuous_cZeroTopology_iff.mp continuous_id).1
    have hnhds : {h : M ≃ₜ M | ∀ i ∈ s, MapsTo (h : C(M, M)) (C_comp i) (V_open i)} ∈ 𝓝 g :=
      hcont_toCM.continuousAt hev_C
    obtain ⟨h_approx, hh_nhds, φ, hφ_stab, rfl⟩ :=
      mem_closure_iff_nhds.mp (mem_cZeroSymplecticSubgroup_iff.mp hg) _ hnhds
    refine ⟨φ, hφ_stab, fun x hx ↦ ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    have hx_cb : x ∈ Metric.closedBall i.1 (ρ i) := Metric.ball_subset_closedBall hxi
    have hφx := hh_nhds i hi ⟨x, hx_cb, rfl⟩
    rw [Diffeomorph.toHomeomorphHom_apply] at hφx
    refine ⟨hφx.1, ?_⟩
    have h1 : ‖χ₂ (φ (χ₁.symm x)) - F₀ i.1‖ < δ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hφx.2
    have h2 : ‖F₀ x - F₀ i.1‖ < δ / 2 := hρ_osc i x hx_cb
    calc ‖χ₂ (φ (χ₁.symm x)) - F₀ x‖
        ≤ ‖χ₂ (φ (χ₁.symm x)) - F₀ i.1‖ + ‖F₀ i.1 - F₀ x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖χ₂ (φ (χ₁.symm x)) - F₀ i.1‖ + ‖F₀ x - F₀ i.1‖ := by rw [norm_sub_rev (F₀ i.1)]
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  obtain ⟨φ, hφ_stab, hφ_close⟩ := hex_φ
  let O : Set Em := χ₁.target ∩ χ₁.symm ⁻¹' (φ ⁻¹' χ₂.source)
  have hO_open : IsOpen O :=
    χ₁.symm.toOpenPartialHomeomorph.isOpen_inter_preimage (χ₂.open_source.preimage φ.continuous)
  have hK_O : K ⊆ O := fun x hx ↦ ⟨hK_t1 hx, (hφ_close x hx).1⟩
  let f : Em → Em := fun x ↦ χ₂ (φ (χ₁.symm x))
  have hf_cd_mdiff : ContMDiffOn 𝓘(ℝ, Em) 𝓘(ℝ, Em) ∞ f O :=
    χ₂.contMDiffOn_toFun.comp
      (φ.contMDiff.comp_contMDiffOn (χ₁.symm.contMDiffOn_toFun.mono inter_subset_left))
      fun x hx ↦ hx.2
  have hf_cd : ContDiffOn ℝ ∞ f O := contMDiffOn_iff_contDiffOn.mp hf_cd_mdiff
  have hf_inj : InjOn f O := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have hp₁ : φ (χ₁.symm x₁) ∈ χ₂.source := hx₁.2
    have hp₂ : φ (χ₁.symm x₂) ∈ χ₂.source := hx₂.2
    have hφ_eq : φ (χ₁.symm x₁) = φ (χ₁.symm x₂) := χ₂.injOn hp₁ hp₂ heq
    have hχ_eq : χ₁.symm x₁ = χ₁.symm x₂ := φ.injective hφ_eq
    exact χ₁.symm.injOn hx₁.1 hx₂.1 hχ_eq
  refine ⟨O, f, hO_open, hK_O, hf_cd, hf_inj, ?_, fun x hx ↦ (hφ_close x hx).2⟩
  intro x hx u v
  have hx1 : x ∈ χ₁.target := hx.1
  have hp1 : χ₁.symm x ∈ χ₁.source := χ₁.map_target hx1
  have hp2 : φ (χ₁.symm x) ∈ χ₂.source := hx.2
  have hmd_symm : MDifferentiableAt 𝓘(ℝ, Em) I χ₁.symm x :=
    (χ₁.symm.contMDiffOn_toFun.contMDiffAt (χ₁.open_target.mem_nhds hx1)).mdifferentiableAt
      (by simp)
  have hmd_χ₁ : MDifferentiableAt I 𝓘(ℝ, Em) χ₁ (χ₁.symm x) :=
    (χ₁.contMDiffOn_toFun.contMDiffAt (χ₁.open_source.mem_nhds hp1)).mdifferentiableAt (by simp)
  have hmd_φ : MDifferentiableAt I I φ (χ₁.symm x) :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hmd_χ₂ : MDifferentiableAt I 𝓘(ℝ, Em) χ₂ (φ (χ₁.symm x)) :=
    (χ₂.contMDiffOn_toFun.contMDiffAt (χ₂.open_source.mem_nhds hp2)).mdifferentiableAt (by simp)
  have hrinv_ev : (χ₁ ∘ χ₁.symm) =ᶠ[𝓝 x] fun z : Em ↦ z :=
    Filter.eventually_of_mem (χ₁.open_target.mem_nhds hx1) fun z hz ↦ χ₁.right_inv hz
  have hrinv_deriv (w : TangentSpace 𝓘(ℝ, Em) x) :
      mvfderiv I χ₁ (χ₁.symm x) (mfderiv 𝓘(ℝ, Em) I χ₁.symm x w) = w := by
    have hcomp := DFunLike.congr_fun (mvfderiv_comp x hmd_χ₁ hmd_symm) w
    have hid_clm : fderiv ℝ (χ₁ ∘ χ₁.symm) x = ContinuousLinearMap.id ℝ Em := by
      rw [hrinv_ev.fderiv_eq, fderiv_fun_id]
    have hid : mvfderiv 𝓘(ℝ, Em) (χ₁ ∘ χ₁.symm) x w = w :=
      (mvfderiv_eq_fderiv_apply (χ₁ ∘ χ₁.symm) x w).trans (DFunLike.congr_fun hid_clm w)
    exact hcomp.symm.trans hid
  have hdf (w : TangentSpace 𝓘(ℝ, Em) x) : fderiv ℝ f x w =
      mvfderiv I χ₂ (φ (χ₁.symm x)) (mfderiv I I φ (χ₁.symm x)
        (mfderiv 𝓘(ℝ, Em) I χ₁.symm x w)) := by
    refine (mvfderiv_eq_fderiv_apply f x w).symm.trans ?_
    change mvfderiv 𝓘(ℝ, Em) (χ₂ ∘ (φ ∘ χ₁.symm)) x w = _
    rw [mvfderiv_comp x hmd_χ₂ (hmd_φ.comp x hmd_symm), ContinuousLinearMap.comp_apply,
      mfderiv_comp x hmd_φ hmd_symm, ContinuousLinearMap.comp_apply]; rfl
  have hpull_φ := SmoothForm.mem_diffeomorphStabilizer.mp hφ_stab
  have heval_φ := (SmoothBundleForm.ext_eval₂_iff.mp hpull_φ) (χ₁.symm x)
    (mfderiv 𝓘(ℝ, Em) I χ₁.symm x u) (mfderiv 𝓘(ℝ, Em) I χ₁.symm x v)
  rw [SmoothForm.eval₂_mpullback] at heval_φ
  exact (congrArg₂ σ₀ (hdf u) (hdf v)).trans <|
    (hχ₂ (φ (χ₁.symm x)) hp2 _ _).symm.trans <|
    heval_φ.trans <|
    (hχ₁ (χ₁.symm x) hp1 _ _).trans <|
    congrArg₂ σ₀ (hrinv_deriv u) (hrinv_deriv v)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Eliashberg–Gromov $C^0$-symplectic rigidity theorem:** if $(M, \sigma)$ is a boundaryless
finite-dimensional symplectic manifold and $\Psi \in \mathrm{Diff}^\infty(M)$ lies in the
$C^0$-closure $\overline{\mathrm{Symp}}(M, \sigma)$, then $\Psi^* \sigma = \sigma$, i.e.
$\Psi \in \mathrm{Symp}(M, \sigma)$. -/
theorem mem_diffeomorphStabilizer_of_mem_cZeroSymplecticSubgroup
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {Ψ : M ≃ₘ⟮I, I⟯ M}
    (hΨ : Diffeomorph.toHomeomorphHom Ψ ∈ σ.cZeroSymplecticSubgroup) :
    Ψ ∈ SmoothForm.diffeomorphStabilizer σ := by
  rw [SmoothForm.mem_diffeomorphStabilizer, SmoothBundleForm.ext_eval₂_iff]
  intro x₀ v₀ w₀
  by_cases hdim0 : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim0
    have hvw : v₀ = w₀ := @Subsingleton.elim E hsub v₀ w₀
    rw [hvw, SmoothBundleForm.eval₂_self, SmoothBundleForm.eval₂_self]
  obtain ⟨_, ω₁, _, _, _⟩ := hσ.exists_darbouxChart x₀
  obtain ⟨m, L₀, _⟩ := ω₁.exists_continuousLinearEquiv_stdSymplecticForm
  have hfin_eq : Module.finrank ℝ E = 2 * m := by
    simpa [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, two_mul] using
      L₀.toLinearEquiv.finrank_eq
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨χ₁, hx₀_1, hχ₁_0, hχ₁_darb⟩ := hσ.exists_standardDarbouxChart_of_finrank_eq hfin_eq x₀
  obtain ⟨χ₂, hΨx₀_2, hχ₂_0, hχ₂_darb⟩ :=
    hσ.exists_standardDarbouxChart_of_finrank_eq hfin_eq (Ψ x₀)
  let Em := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
  let W₁_M : Set Em := χ₁.target ∩ χ₁.symm ⁻¹' (Ψ ⁻¹' χ₂.source)
  let W₂_M : Set Em := χ₂.target ∩ χ₂.symm ⁻¹' (Ψ.symm ⁻¹' χ₁.source)
  have hW₁_M_open : IsOpen W₁_M :=
    χ₁.symm.toOpenPartialHomeomorph.isOpen_inter_preimage (χ₂.open_source.preimage Ψ.continuous)
  have hW₂_M_open : IsOpen W₂_M :=
    χ₂.symm.toOpenPartialHomeomorph.isOpen_inter_preimage
      (χ₁.open_source.preimage Ψ.symm.continuous)
  have h0_t1 : (0 : Em) ∈ χ₁.target := hχ₁_0 ▸ χ₁.map_source hx₀_1
  have h0_t2 : (0 : Em) ∈ χ₂.target := hχ₂_0 ▸ χ₂.map_source hΨx₀_2
  have hsymm1_0 : (χ₁.symm : Em → M) 0 = x₀ := by
    change χ₁.toPartialEquiv.symm 0 = x₀; rw [← hχ₁_0]; exact χ₁.left_inv hx₀_1
  have hsymm2_0 : (χ₂.symm : Em → M) 0 = Ψ x₀ := by
    change χ₂.toPartialEquiv.symm 0 = Ψ x₀; rw [← hχ₂_0]; exact χ₂.left_inv hΨx₀_2
  have h0_W₁_M : (0 : Em) ∈ W₁_M := ⟨h0_t1, by change Ψ (χ₁.symm 0) ∈ χ₂.source; rwa [hsymm1_0]⟩
  have h0_W₂_M : (0 : Em) ∈ W₂_M := ⟨h0_t2, by
    change Ψ.symm (χ₂.symm 0) ∈ χ₁.source; rw [hsymm2_0, Ψ.symm_apply_apply]; exact hx₀_1⟩
  let f_M : Em → Em := fun z ↦ χ₂ (Ψ (χ₁.symm z))
  let g_M : Em → Em := fun z ↦ χ₁ (Ψ.symm (χ₂.symm z))
  have hf_M_0 : f_M 0 = 0 := by dsimp [f_M]; rw [hsymm1_0, hχ₂_0]
  have hg_M_0 : g_M 0 = 0 := by dsimp [g_M]; rw [hsymm2_0, Ψ.symm_apply_apply, hχ₁_0]
  have hf_M_cd : ContDiffOn ℝ ∞ f_M W₁_M :=
    contMDiffOn_iff_contDiffOn.mp <| χ₂.contMDiffOn_toFun.comp
      (Ψ.contMDiff.comp_contMDiffOn (χ₁.symm.contMDiffOn_toFun.mono inter_subset_left))
      fun z hz ↦ hz.2
  have hg_M_cd : ContDiffOn ℝ ∞ g_M W₂_M :=
    contMDiffOn_iff_contDiffOn.mp <| χ₁.contMDiffOn_toFun.comp
      (Ψ.symm.contMDiff.comp_contMDiffOn (χ₂.symm.contMDiffOn_toFun.mono inter_subset_left))
      fun z hz ↦ hz.2
  have hgf_ev : (g_M ∘ f_M) =ᶠ[𝓝 (0 : Em)] fun z : Em ↦ z := by
    have hmem : W₁_M ∩ f_M ⁻¹' χ₂.target ∈ 𝓝 (0 : Em) :=
      Filter.inter_mem (hW₁_M_open.mem_nhds h0_W₁_M)
        ((hf_M_cd.continuousOn.continuousAt (hW₁_M_open.mem_nhds h0_W₁_M)).preimage_mem_nhds
          (hf_M_0.symm ▸ χ₂.open_target.mem_nhds h0_t2))
    filter_upwards [hmem] with z ⟨hz1, _⟩
    dsimp [g_M, f_M]
    change χ₁.toPartialEquiv
      (Ψ.symm (χ₂.toPartialEquiv.symm (χ₂.toPartialEquiv (Ψ (χ₁.symm z))))) = z
    rw [χ₂.left_inv hz1.2, Ψ.symm_apply_apply]; exact χ₁.right_inv hz1.1
  have hfg_ev : (f_M ∘ g_M) =ᶠ[𝓝 (0 : Em)] fun z : Em ↦ z := by
    filter_upwards [hW₂_M_open.mem_nhds h0_W₂_M] with z hz2
    dsimp [g_M, f_M]
    change χ₂.toPartialEquiv
      (Ψ (χ₁.toPartialEquiv.symm (χ₁.toPartialEquiv (Ψ.symm (χ₂.symm z))))) = z
    rw [χ₁.left_inv hz2.2, Ψ.apply_symm_apply]; exact χ₂.right_inv hz2.1
  have hdf_M : DifferentiableAt ℝ f_M 0 :=
    (hf_M_cd.contDiffAt (hW₁_M_open.mem_nhds h0_W₁_M)).differentiableAt (by simp)
  have hdg_M : DifferentiableAt ℝ g_M 0 :=
    (hg_M_cd.contDiffAt (hW₂_M_open.mem_nhds h0_W₂_M)).differentiableAt (by simp)
  let A_M : Em ≃L[ℝ] Em :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (fderiv ℝ f_M 0).toLinearMap
        (fderiv ℝ g_M 0).toLinearMap
        (by
          refine LinearMap.ext fun w ↦ ?_
          change ((fderiv ℝ f_M 0).comp (fderiv ℝ g_M 0)) w = w
          have hdf_M' : DifferentiableAt ℝ f_M (g_M 0) := by rwa [hg_M_0]
          have h := fderiv_comp (0 : Em) hdf_M' hdg_M
          rw [hg_M_0] at h; rw [← h, hfg_ev.fderiv_eq, fderiv_fun_id]; rfl)
        (by
          refine LinearMap.ext fun w ↦ ?_
          change ((fderiv ℝ g_M 0).comp (fderiv ℝ f_M 0)) w = w
          have hdg_M' : DifferentiableAt ℝ g_M (f_M 0) := by rwa [hf_M_0]
          have h := fderiv_comp (0 : Em) hdg_M' hdf_M
          rw [hf_M_0] at h; rw [← h, hgf_ev.fderiv_eq, fderiv_fun_id]; rfl)
      continuous_toFun := (fderiv ℝ f_M 0).continuous
      continuous_invFun := (fderiv ℝ g_M 0).continuous }
  have hΨ_inv : Diffeomorph.toHomeomorphHom Ψ⁻¹ ∈ σ.cZeroSymplecticSubgroup := by
    rw [map_inv]; exact σ.cZeroSymplecticSubgroup.inv_mem hΨ
  have hA_M_symp : ∀ u v : Em, stdSymplecticForm (A_M u) (A_M v) = stdSymplecticForm u v :=
    isSymplectic_of_local_symplectic_approx_fwd_inv hm_pos hW₁_M_open hW₂_M_open h0_W₁_M h0_W₂_M
      hf_M_0 hg_M_0 A_M hdf_M.hasFDerivAt hdg_M.hasFDerivAt
      (fun K δ hK hKW hδ ↦ by
        obtain ⟨O, f, hO, hKO, hfcd, hfinj, hfsymp, hfclose⟩ :=
          exists_darboux_symplectomorphism_close hΨ χ₁ χ₂ hχ₁_darb hχ₂_darb hK
            (hKW.trans inter_subset_left)
            (fun x hx ↦ by rw [Diffeomorph.toHomeomorphHom_apply]; exact (hKW hx).2) hδ
        refine ⟨O, f, hO, hKO, hfcd, hfinj, hfsymp, fun x hx ↦ ?_⟩
        rw [Diffeomorph.toHomeomorphHom_apply] at hfclose
        exact hfclose x hx)
      (fun K δ hK hKW hδ ↦ by
        obtain ⟨O, f, hO, hKO, hfcd, hfinj, hfsymp, hfclose⟩ :=
          exists_darboux_symplectomorphism_close hΨ_inv χ₂ χ₁ hχ₂_darb hχ₁_darb hK
            (hKW.trans inter_subset_left)
            (fun x hx ↦ by
              rw [Diffeomorph.toHomeomorphHom_apply, Diffeomorph.inv_def]; exact (hKW hx).2) hδ
        refine ⟨O, f, hO, hKO, hfcd, hfinj, hfsymp, fun x hx ↦ ?_⟩
        rw [Diffeomorph.toHomeomorphHom_apply, Diffeomorph.inv_def] at hfclose
        exact hfclose x hx)
  have hmd_χ₁ : MDifferentiableAt I 𝓘(ℝ, Em) χ₁ x₀ :=
    (χ₁.contMDiffOn_toFun.contMDiffAt (χ₁.open_source.mem_nhds hx₀_1)).mdifferentiableAt (by simp)
  have hmd_symm1 : MDifferentiableAt 𝓘(ℝ, Em) I χ₁.symm 0 :=
    (χ₁.symm.contMDiffOn_toFun.contMDiffAt (χ₁.open_target.mem_nhds h0_t1)).mdifferentiableAt
      (by simp)
  have hlinv_ev : (χ₁.symm ∘ χ₁) =ᶠ[𝓝 x₀] id :=
    Filter.eventually_of_mem (χ₁.open_source.mem_nhds hx₀_1) fun x hx ↦ χ₁.left_inv hx
  have hlinv_deriv (v : TangentSpace I x₀) :
      mfderiv 𝓘(ℝ, Em) I χ₁.symm 0 (mvfderiv I χ₁ x₀ v) = v := by
    have hmd_symm1' : MDifferentiableAt 𝓘(ℝ, Em) I χ₁.symm (χ₁ x₀) := by rwa [hχ₁_0]
    have hcomp := DFunLike.congr_fun (mfderiv_comp x₀ hmd_symm1' hmd_χ₁) v
    rw [hχ₁_0] at hcomp
    have hid : mfderiv I I (χ₁.symm ∘ χ₁) x₀ v = v := by
      rw [hlinv_ev.mfderiv_eq, mfderiv_id]; rfl
    exact hcomp.symm.trans hid
  have hmd_Ψ' : MDifferentiableAt I I Ψ (χ₁.symm 0) := by
    rw [hsymm1_0]; exact Ψ.contMDiff.mdifferentiableAt (by simp)
  have hmd_χ₂' : MDifferentiableAt I 𝓘(ℝ, Em) χ₂ (Ψ (χ₁.symm 0)) := by
    rw [hsymm1_0]
    exact (χ₂.contMDiffOn_toFun.contMDiffAt (χ₂.open_source.mem_nhds hΨx₀_2)).mdifferentiableAt
      (by simp)
  have hA_M_apply' (u : TangentSpace 𝓘(ℝ, Em) 0) : A_M u =
      mvfderiv I χ₂ (Ψ (χ₁.symm 0))
        (mfderiv I I Ψ (χ₁.symm 0) (mfderiv 𝓘(ℝ, Em) I χ₁.symm 0 u)) := by
    change fderiv ℝ f_M 0 u = _
    refine (mvfderiv_eq_fderiv_apply f_M 0 u).symm.trans ?_
    change mvfderiv 𝓘(ℝ, Em) (χ₂ ∘ (Ψ ∘ χ₁.symm)) 0 u = _
    rw [mvfderiv_comp 0 hmd_χ₂' (hmd_Ψ'.comp 0 hmd_symm1), ContinuousLinearMap.comp_apply,
      mfderiv_comp 0 hmd_Ψ' hmd_symm1, ContinuousLinearMap.comp_apply]; rfl
  let L_Ψ (y : M) (w : E) : Em :=
    mvfderiv I χ₂ (Ψ y) (mfderiv I I Ψ y (w : TangentSpace I y))
  have hv_eq : mvfderiv I χ₂ (Ψ x₀) (mfderiv I I Ψ x₀ v₀) = A_M (mvfderiv I χ₁ x₀ v₀) :=
    (congrArg₂ L_Ψ hsymm1_0 (hlinv_deriv v₀)).symm.trans
      (hA_M_apply' (mvfderiv I χ₁ x₀ v₀)).symm
  have hw_eq : mvfderiv I χ₂ (Ψ x₀) (mfderiv I I Ψ x₀ w₀) = A_M (mvfderiv I χ₁ x₀ w₀) :=
    (congrArg₂ L_Ψ hsymm1_0 (hlinv_deriv w₀)).symm.trans
      (hA_M_apply' (mvfderiv I χ₁ x₀ w₀)).symm
  rw [SmoothForm.eval₂_mpullback, hχ₂_darb (Ψ x₀) hΨx₀_2, hχ₁_darb x₀ hx₀_1, hv_eq, hw_eq,
    hA_M_symp]

/-- **Smooth $C^0$-characterization of $\mathrm{Symp}(M, \sigma)$:** a smooth self-diffeomorphism
$\Psi \in \mathrm{Diff}^\infty(M)$ of a boundaryless finite-dimensional symplectic
manifold $(M, \sigma)$ preserves $\sigma$ if and only if its underlying homeomorphism lies in the
$C^0$-closure $\overline{\mathrm{Symp}}(M, \sigma)$. -/
theorem mem_cZeroSymplecticSubgroup_toHomeomorphHom_iff
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (Ψ : M ≃ₘ⟮I, I⟯ M) :
    Diffeomorph.toHomeomorphHom Ψ ∈ σ.cZeroSymplecticSubgroup ↔
      Ψ ∈ SmoothForm.diffeomorphStabilizer σ :=
  ⟨mem_diffeomorphStabilizer_of_mem_cZeroSymplecticSubgroup hσ,
    fun hΨ ↦ map_diffeomorphStabilizer_le_cZeroSymplecticSubgroup σ ⟨Ψ, hΨ, rfl⟩⟩

end EliashbergGromovRigidity

end TauCeti.SmoothTwoForm

namespace Symplectic

section PlaneDisplacementWitness

/-- Concrete non-degeneracy witness on $(\mathbb{R}^2, \omega_{\mathrm{std}})$: there exists a
non-identity compactly supported Hamiltonian diffeomorphism in
$\mathrm{Ham}_c(\mathbb{R}^2, \omega_{\mathrm{std}})$ displacing the origin $0 \in \mathbb{R}^2$. -/
theorem exists_nontrivial_compactlySupportedHamiltonianSubgroup_plane :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let σ₁ := (stdSymplecticForm (V := E₁)).constSmooth
    let hσ₁ := SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := E₁))
    ∃ φ : SmoothTwoForm.compactlySupportedHamiltonianSubgroup σ₁ hσ₁,
      φ ≠ 1 ∧ φ.1 (0 : E₁ × E₁) ≠ 0 := by
  intro E₁ σ₁ hσ₁
  obtain ⟨f, hf_ham, hdisj⟩ :=
    exists_compactlySupportedHamiltonian_displace_compact (n := 1) le_rfl
      (K := {(0 : E₁ × E₁)}) isCompact_singleton
  rcases SmoothTwoForm.isCompactlySupportedHamiltonianDiffeomorphism_iff.mp hf_ham with
    ⟨H, hH, hK, hcH, hf_eq⟩
  let φ₀ : (E₁ × E₁) ≃ₘ⟮𝓘(ℝ, E₁ × E₁), 𝓘(ℝ, E₁ × E₁)⟯ (E₁ × E₁) :=
    timeDependentFlowDiffeomorph hcH le_top
      (hσ₁.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (by simpa using hH))
      0 1
  have hcoe : (φ₀ : E₁ × E₁ → E₁ × E₁) = f :=
    funext fun x ↦ (timeDependentFlowDiffeomorph_apply _ _ _ 0 1 x).trans (congrFun hf_eq x)
  have hφ₀_mem : φ₀ ∈ SmoothTwoForm.compactlySupportedHamiltonianSubgroup σ₁ hσ₁ := by
    rw [SmoothTwoForm.mem_compactlySupportedHamiltonianSubgroup_iff, hcoe]
    exact hf_ham
  have hne0 : φ₀ (0 : E₁ × E₁) ≠ 0 := by
    intro h0
    have hf0 : f 0 = 0 := (congrFun hcoe 0).symm.trans h0
    exact Set.disjoint_left.mp hdisj (mem_singleton 0) ⟨0, mem_singleton 0, hf0⟩
  refine ⟨⟨φ₀, hφ₀_mem⟩, ?_, hne0⟩
  intro h1
  exact hne0 (by simpa using congrArg (fun ψ : SmoothTwoForm.compactlySupportedHamiltonianSubgroup
    σ₁ hσ₁ ↦ ψ.1 0) h1)

end PlaneDisplacementWitness

end Symplectic

end
