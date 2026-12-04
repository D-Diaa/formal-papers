module

public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing
public import TauCeti.Geometry.Manifold.DeRham.Sphere
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset

/-!
# De Rham Excision, Complex Poincaré Pairing, and Pairing Invariance

This module develops de Rham cohomology excision for cohomology-trivial open neighborhoods,
the real and complexified Poincaré pairings on compact oriented boundaryless manifolds, and
Poincaré-pairing invariance under excisive smooth maps and open-subset diffeomorphisms:

1. **Excising a cohomology-trivial open neighborhood (`Excision`)**:
   If `U U₁ : Opens M` satisfy `closure (U₁ : Set M) ⊆ (U : Set M)` and
   `Subsingleton (deRhamCohomology I U (m + 1))`, every closed `(m + 1)`-form (real or complex)
   is cohomologous to a closed form supported in `(closure (U₁ : Set M))ᶜ`
   (`Manifold.exists_closedForms_mk_eq_and_tsupport_subset_compl_closure`,
   `Manifold.exists_complexClosedForms_mk_eq_and_tsupport_subset_compl_closure`).
2. **Real and complex Poincaré pairings (`CompactPairing` and `ComplexPairing`)**:
   `Manifold.compactPoincarePairing` descends `TauCeti.poincarePairing` to
   `deRhamCohomology I M k →ₗ[ℝ] deRhamCohomology I M l →ₗ[ℝ] ℝ` on compact oriented boundaryless
   manifolds, with odd-degree antisymmetry and self-vanishing. Scalar extension gives
   `Manifold.complexPoincarePairing` and `Manifold.complexDeRhamMap`, compatible with
   real inclusion, conjugation, and odd-degree antisymmetry.
3. **Excisive Poincaré-pairing preservation (`ExcisionTransfer`)**:
   An orientation-preserving diffeomorphism `Φ : V ≃ₘ⟮J, I⟯ W` between open subsets preserves the
   real and complex Poincaré pairings on `W`- and `V`-supported forms agreeing under `Φ^*`, and
   by excision on global cohomology classes along retraction-transfer maps and smooth pullbacks.
4. **Concrete witnesses (`Witnesses`)**:
   Nonzero evaluations, odd-degree antisymmetry, excision, and pullback pairing invariance on
   `AddCircle (1 : ℝ)`, `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`, and `Circle`.

## Main declarations

* `Manifold.exists_closedForms_mk_eq_and_tsupport_subset_compl_closure`,
  `Manifold.exists_complexClosedForms_mk_eq_and_tsupport_subset_compl_closure`
* `Manifold.compactPoincarePairing`, `Manifold.compactPoincarePairing_mk`,
  `Manifold.compactPoincarePairing_antisymm_of_odd`,
  `Manifold.compactPoincarePairing_self_eq_zero_of_odd`
* `Manifold.complexClosedFormsMpullback`, `Manifold.coe_complexClosedFormsMpullback`,
  `Manifold.complexDeRhamMap`, `Manifold.complexDeRhamMap_mk`
* `Manifold.complexPoincarePairing`, `Manifold.complexPoincarePairing_ofReal`,
  `Manifold.complexPoincarePairing_conjugation`,
  `Manifold.complexPoincarePairing_antisymm_of_odd`
* `Manifold.compactPoincarePairing_eq_of_excision_transfer`,
  `Manifold.compactPoincarePairing_map_eq_of_diffeomorph_preimage`,
  `Manifold.compactPoincarePairing_pullback_eq_of_diffeomorph_preimage`
* `Manifold.complexPoincarePairing_eq_of_excision_transfer`,
  `Manifold.complexPoincarePairing_map_eq_of_diffeomorph_preimage`,
  `Manifold.complexPoincarePairing_pullback_eq_of_diffeomorph_preimage`
-/

public section

noncomputable section

open CategoryTheory Set Filter TopologicalSpace TauCeti
open scoped ContDiff Manifold TensorProduct Topology

namespace Manifold

section Helpers

private theorem smoothForm_eq_zero_of_mpullback_subtypeVal_eq_zero {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {k : ℕ} {O : Opens M} {γ : SmoothForm I M ℝ k}
    (hγ : SmoothForm.mpullback (I := I) (I' := I) (Subtype.val : O → M)
      contMDiff_subtype_val γ = 0) {y : M} (hy : y ∈ O) : γ.1 y = 0 := by
  ext v
  have hpt := DFunLike.congr_fun (congrFun (congrArg Subtype.val hγ) ⟨y, hy⟩)
    (fun i ↦ (Manifold.tangentSpaceOpenEquiv (I := I) (⟨y, hy⟩ : O)).symm (v i))
  simp only [SmoothForm.coe_mpullback, mpullback_apply, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ZeroMemClass.coe_zero, Pi.zero_apply] at hpt
  exact hpt

private theorem smoothForm_mpullback_congr_fun {E H E' H' N M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f g : N → M} (hf : ContMDiff J I ∞ f) (hg : ContMDiff J I ∞ g) (h : f = g)
    (γ : SmoothForm I M F k) :
    SmoothForm.mpullback f hf γ = SmoothForm.mpullback g hg γ := by
  subst h; rfl

private theorem integralTopForm_reindex_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {a b : ℕ} (h : a = b)
    (o : Manifold.Orientation I M (Fin a)) (η : RoughForm I M ℝ a) (η' : RoughForm I M ℝ b)
    (hη : ∀ x v, η x v = η' x (v ∘ Fin.cast h.symm)) :
    integralTopForm (o.reindex (finCongr h)) η' = integralTopForm o η := by
  subst h
  have hrefl : o.reindex (finCongr rfl) = o := by ext x; simp
  rw [hrefl]; congr 1; funext x; ext v; exact (hη x v).symm

end Helpers

/-! ### 1. Excising a cohomology-trivial open neighborhood -/

section Excision

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- **Real de Rham excision of a cohomology-trivial open neighborhood.** Let `U U₁ : Opens M`
satisfy `closure (U₁ : Set M) ⊆ (U : Set M)` and `Subsingleton (deRhamCohomology I U (m + 1))`.
Every closed real `(m + 1)`-form `ψ` on `M` is cohomologous to a closed form `ψ'` whose
topological support is contained in `(closure (U₁ : Set M))ᶜ`. -/
theorem exists_closedForms_mk_eq_and_tsupport_subset_compl_closure {m : ℕ}
    (U U₁ : Opens M) (hU₁ : closure (U₁ : Set M) ⊆ (U : Set M))
    (hU : Subsingleton (deRhamCohomology I U (m + 1))) (ψ : closedForms I M (m + 1)) :
    ∃ ψ' : closedForms I M (m + 1),
      deRhamCohomology.mk I (m + 1) ψ' = deRhamCohomology.mk I (m + 1) ψ ∧
        _root_.tsupport (α := E [⋀^Fin (m + 1)]→L[ℝ] ℝ) ψ'.1.1 ⊆ (closure (U₁ : Set M))ᶜ := by
  let ψU : closedForms I U (m + 1) :=
    closedForms.mpullback (Subtype.val : U → M) contMDiff_subtype_val (m + 1) ψ
  have hψU : deRhamCohomology.mk I (m + 1) ψU = 0 := Subsingleton.elim _ 0
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ, LinearMap.mem_range] at hψU
  obtain ⟨θ, hθ⟩ := hψU
  obtain ⟨η, hη0, hη1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞))
    U.isOpen.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.mpr hU₁)
  let g : (⊤ : Opens M) → ℝ := fun x ↦ η x
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := η.contMDiff.comp contMDiff_subtype_val
  have hg0 : ∀ x : (⊤ : Opens M), (x : M) ∉ U → ∀ᶠ y in 𝓝 x, g y = 0 := fun x hx ↦
    continuousAt_subtype_val.eventually (hη0.filter_mono (nhds_le_nhdsSet hx))
  let βTop : SmoothForm I (⊤ : Opens M) ℝ m :=
    ⟨RoughForm.extendByZero ⊤ fun y : U ↦ g (Opens.inclusion le_top y) • θ.1 y,
      (θ.isSmoothForm.extendByZero_smul (le_top : U ≤ ⊤) hg hg0).mem_smoothBundleForms⟩
  let Φ : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop ⊤ rfl
  let β : SmoothForm I M ℝ m := SmoothForm.mpullback Φ.symm Φ.symm.contMDiff βTop
  let dβ : closedForms I M (m + 1) := ⟨mextDerivₗ I m β, mextDerivₗ_mem_closedForms I m β⟩
  refine ⟨ψ - dβ, ?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff, Submodule.coe_sub,
      Submodule.coe_sub, sub_sub_cancel_left]
    exact neg_mem (by rw [exactForms_succ]; exact ⟨β, rfl⟩)
  · let O : Opens M := ⟨interior {y : M | η y = 1}, isOpen_interior⟩ ⊓ U
    have hclO : closure (U₁ : Set M) ⊆ (O : Set M) := fun x hx ↦
      ⟨mem_interior_iff_mem_nhds.mpr (hη1.filter_mono (nhds_le_nhdsSet hx)), hU₁ hx⟩
    have hΦO : (⇑Φ.symm ∘ (Subtype.val : O → M)) =
        Opens.inclusion (le_top : U ≤ ⊤) ∘ Opens.inclusion (inf_le_right : O ≤ U) := by
      ext x; exact Diffeomorph.coe_ofTop_symm_apply x.1
    have hβO : SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtype_val β =
        SmoothForm.mpullback (Opens.inclusion (inf_le_right : O ≤ U))
          (contMDiff_inclusion _) θ := by
      have h1 : SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtype_val β =
          SmoothForm.mpullback (Opens.inclusion (inf_le_right : O ≤ U)) (contMDiff_inclusion _)
            (SmoothForm.mpullback (Opens.inclusion (le_top : U ≤ ⊤))
              (contMDiff_inclusion _) βTop) := by
        dsimp [β]; rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
        exact smoothForm_mpullback_congr_fun _ _ hΦO βTop
      rw [h1]; apply Subtype.ext; funext w
      have hw : η w.1 = 1 := interior_subset w.2.1
      rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_inclusion_apply,
        mpullback_inclusion_apply, SmoothForm.coe_mpullback, mpullback_inclusion_apply]
      change RoughForm.extendByZero ⊤ (fun y : U ↦ g (Opens.inclusion le_top y) • θ.1 y)
          (Opens.inclusion (le_top : U ≤ ⊤) (Opens.inclusion (inf_le_right : O ≤ U) w)) =
        θ.1 (Opens.inclusion (inf_le_right : O ≤ U) w)
      rw [RoughForm.extendByZero_inclusion]
      change η w.1 • θ.1 (Opens.inclusion (inf_le_right : O ≤ U) w) = _
      rw [hw, one_smul]
    have hdβO : SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtype_val dβ.1 =
        SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtype_val ψ.1 := by
      dsimp [dβ]
      rw [← SmoothForm.mextDerivₗ_mpullback, hβO, SmoothForm.mextDerivₗ_mpullback, hθ,
        closedForms.coe_mpullback, SmoothForm.mpullback_mpullback]
      exact smoothForm_mpullback_congr_fun _ _ rfl ψ.1
    have hψ'O :
        SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtype_val (ψ - dβ).1 = 0 := by
      change SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtype_val (ψ.1 - dβ.1) = 0
      rw [map_sub, hdβO, sub_self]
    intro x hxt hx
    have hnhd : (show M → E [⋀^Fin (m + 1)]→L[ℝ] ℝ from (ψ - dβ).1.1) =ᶠ[𝓝 x] 0 := by
      filter_upwards [O.isOpen.mem_nhds (hclO hx)] with y hy
      exact smoothForm_eq_zero_of_mpullback_subtypeVal_eq_zero hψ'O hy
    exact notMem_tsupport_iff_eventuallyEq.mpr hnhd hxt

/-- **Complex de Rham excision of a cohomology-trivial open neighborhood.** Applying real
excision separately to the real and imaginary parts yields a cohomologous closed complex-valued
`(m + 1)`-form supported in `(closure (U₁ : Set M))ᶜ`. -/
theorem exists_complexClosedForms_mk_eq_and_tsupport_subset_compl_closure {m : ℕ}
    (U U₁ : Opens M) (hU₁ : closure (U₁ : Set M) ⊆ (U : Set M))
    (hU : Subsingleton (deRhamCohomology I U (m + 1))) (φ : complexClosedForms I M (m + 1)) :
    ∃ φ' : complexClosedForms I M (m + 1),
      complexDeRhamCohomology.mk I (m + 1) φ' = complexDeRhamCohomology.mk I (m + 1) φ ∧
        _root_.tsupport (α := E [⋀^Fin (m + 1)]→L[ℝ] ℂ) φ'.1.1 ⊆ (closure (U₁ : Set M))ᶜ := by
  obtain ⟨α', hα'mk, hα'supp⟩ := exists_closedForms_mk_eq_and_tsupport_subset_compl_closure
    U U₁ hU₁ hU (complexClosedForms.re I φ)
  obtain ⟨β', hβ'mk, hβ'supp⟩ := exists_closedForms_mk_eq_and_tsupport_subset_compl_closure
    U U₁ hU₁ hU (complexClosedForms.im I φ)
  refine ⟨closedForms.ofReal I α' + Complex.I • closedForms.ofReal I β', ?_, ?_⟩
  · have hre := congrArg (complexDeRhamCohomology.ofReal I (m + 1)) hα'mk
    have him := congrArg (complexDeRhamCohomology.ofReal I (m + 1)) hβ'mk
    simp only [complexDeRhamCohomology.ofReal_mk] at hre him
    rw [map_add, map_smul, hre, him, ← map_smul, ← map_add,
      complexClosedForms.ofReal_re_add_I_smul_ofReal_im]
  · intro x hxt hx
    have hα0 : (show M → E [⋀^Fin (m + 1)]→L[ℝ] ℝ from α'.1.1) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hα'supp h hx
    have hβ0 : (show M → E [⋀^Fin (m + 1)]→L[ℝ] ℝ from β'.1.1) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hβ'supp h hx
    have hφ0 : (show M → E [⋀^Fin (m + 1)]→L[ℝ] ℂ from
        (closedForms.ofReal I α' + Complex.I • closedForms.ofReal I β').1.1) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hα0, hβ0] with y hyα hyβ
      have hyα' : α'.1.1 y = 0 := hyα
      have hyβ' : β'.1.1 y = 0 := hyβ
      have hpt : (closedForms.ofReal I α' + Complex.I • closedForms.ofReal I β').1.1 y = 0 := by
        ext v
        change (closedForms.ofReal I α').1.1 y v +
          Complex.I * (closedForms.ofReal I β').1.1 y v = 0
        rw [closedForms.coe_ofReal, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hyα',
          closedForms.coe_ofReal, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hyβ']
        simp
      exact hpt
    exact notMem_tsupport_iff_eventuallyEq.mpr hφ0 hxt

end Excision

/-! ### 2. Real and complex Poincaré pairings on compact oriented manifolds -/

section CompactPairing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {k l : ℕ}

variable (I M) in
/-- The Poincaré pairing `H^k_dR(M; ℝ) →ₗ[ℝ] H^l_dR(M; ℝ) →ₗ[ℝ] ℝ` on a compact oriented
boundaryless smooth manifold of dimension `k + l`, obtained from `TauCeti.poincarePairing` via
the canonical isomorphism `H^l_c(M; ℝ) ≃ₗ[ℝ] H^l_dR(M; ℝ)`. -/
def compactPoincarePairing (o : Manifold.Orientation I M (Fin (k + l))) :
    deRhamCohomology I M k →ₗ[ℝ] deRhamCohomology I M l →ₗ[ℝ] ℝ :=
  (poincarePairing I M o).compl₂
    (LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l)
      (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I l)).symm.toLinearMap

/-- Definitional unfolding of `Manifold.compactPoincarePairing`. -/
theorem compactPoincarePairing_def (o : Manifold.Orientation I M (Fin (k + l))) :
    compactPoincarePairing I M o = (poincarePairing I M o).compl₂
      (LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l)
        (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I l)).symm.toLinearMap :=
  (rfl)

/-- Evaluating `Manifold.compactPoincarePairing` on classes via `TauCeti.poincarePairing`. -/
theorem compactPoincarePairing_apply (o : Manifold.Orientation I M (Fin (k + l)))
    (x : deRhamCohomology I M k) (y : deRhamCohomology I M l) :
    compactPoincarePairing I M o x y = poincarePairing I M o x
      ((LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l)
        (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I l)).symm y) :=
  (rfl)

/-- Evaluating `Manifold.compactPoincarePairing` on closed form representatives:
`⟨[φ], [ψ]⟩_M = ∫_M φ ∧ ψ`. -/
@[simp, grind =]
theorem compactPoincarePairing_mk (o : Manifold.Orientation I M (Fin (k + l)))
    (φ : closedForms I M k) (ψ : closedForms I M l) :
    compactPoincarePairing I M o (deRhamCohomology.mk I k φ) (deRhamCohomology.mk I l ψ) =
      integralTopForm o (RoughForm.wedge φ.1.1 ψ.1.1) := by
  let e := LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l)
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I l)
  let ψc : compactlySupportedClosedForms I M l :=
    ⟨ψ.1, (mem_compactlySupportedClosedForms I).2 ⟨by simp, ψ.2⟩⟩
  have hψ : e.symm (deRhamCohomology.mk I l ψ) = compactlySupportedDeRhamCohomology.mk I l ψc :=
    e.injective (by
      rw [LinearEquiv.apply_symm_apply]
      exact (compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk I l ψc).symm)
  rw [compactPoincarePairing_apply, hψ, poincarePairing_mk]

/-- Reversing the orientation negates the compact Poincaré pairing. -/
@[simp]
theorem compactPoincarePairing_neg_orientation (o : Manifold.Orientation I M (Fin (k + l)))
    (x : deRhamCohomology I M k) (y : deRhamCohomology I M l) :
    compactPoincarePairing I M (-o) x y = -compactPoincarePairing I M o x y := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I l y
  rw [compactPoincarePairing_mk, compactPoincarePairing_mk, integralTopForm_neg]

/-- Graded commutativity of the compact Poincaré pairing:
`⟨y, x⟩_M = (-1) ^ (k * l) * ⟨x, y⟩_M`. -/
theorem compactPoincarePairing_swap (o : Manifold.Orientation I M (Fin (k + l)))
    (x : deRhamCohomology I M k) (y : deRhamCohomology I M l) :
    compactPoincarePairing I M (o.reindex (finCongr (Nat.add_comm k l))) y x =
      (-1 : ℝ) ^ (k * l) * compactPoincarePairing I M o x y := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I l y
  rw [compactPoincarePairing_mk, compactPoincarePairing_mk,
    ← integralTopForm_smul o ((-1 : ℝ) ^ (k * l)) (RoughForm.wedge φ.1.1 ψ.1.1)]
  refine integralTopForm_reindex_eq (Nat.add_comm k l) o _ _ fun p v ↦ ?_
  have hcomm := RoughForm.wedge_comm φ.1.1 ψ.1.1 p v
  have hsq : (-1 : ℝ) ^ (k * l) * (-1 : ℝ) ^ (k * l) = 1 := by rw [← mul_pow]; norm_num
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hcomm ⊢
  rw [hcomm, ← mul_assoc, hsq, one_mul]

/-- In equal odd degree `k`, the compact Poincaré pairing is alternating (antisymmetric). -/
theorem compactPoincarePairing_antisymm_of_odd (hk : Odd k)
    (o : Manifold.Orientation I M (Fin (k + k))) (x y : deRhamCohomology I M k) :
    compactPoincarePairing I M o y x = -compactPoincarePairing I M o x y := by
  have h := compactPoincarePairing_swap o x y
  have hre : o.reindex (finCongr (Nat.add_comm k k)) = o := by ext p; simp
  rw [hre, (hk.mul hk).neg_one_pow, neg_one_mul] at h; exact h

/-- In equal odd degree `k`, every class is self-orthogonal under `compactPoincarePairing`. -/
theorem compactPoincarePairing_self_eq_zero_of_odd (hk : Odd k)
    (o : Manifold.Orientation I M (Fin (k + k))) (x : deRhamCohomology I M k) :
    compactPoincarePairing I M o x x = 0 := by
  have h := compactPoincarePairing_antisymm_of_odd hk o x x; linarith

end CompactPairing

section ComplexMap

variable {E H E' H' E'' H'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {I'' : ModelWithCorners ℝ E'' H''}
  {N M P : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 2 N]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' 2 M]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold I'' 2 P]

/-- Pullback of closed complex-valued smooth forms along a smooth map, as a `ℂ`-linear map. -/
def complexClosedFormsMpullback (f : N → M) (hf : ContMDiff I I' ∞ f) (k : ℕ) :
    complexClosedForms I' M k →ₗ[ℂ] complexClosedForms I N k where
  toFun φ := ⟨SmoothForm.mpullback f hf φ.1, by
    rw [mem_complexClosedForms, SmoothForm.mextDerivₗ_mpullback,
      (mem_complexClosedForms I' φ.1).mp φ.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c φ := Subtype.ext (SmoothForm.mpullback_smul f hf c φ.1)

/-- The underlying complex-valued smooth form of a pullback of a closed form. -/
@[simp]
theorem coe_complexClosedFormsMpullback (f : N → M) (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (φ : complexClosedForms I' M k) :
    (complexClosedFormsMpullback f hf k φ).1 = SmoothForm.mpullback f hf φ.1 := (rfl)

/-- Contravariant pullback on complex de Rham cohomology induced by a smooth map `f : N → M`,
defined by base-changing `deRhamCohomology.map f hf k` across `complexificationEquiv`. -/
def complexDeRhamMap (f : N → M) (hf : ContMDiff I I' ∞ f) (k : ℕ) :
    complexDeRhamCohomology I' M k →ₗ[ℂ] complexDeRhamCohomology I N k :=
  (complexDeRhamCohomology.complexificationEquiv I k).toLinearMap ∘ₗ
    ((deRhamCohomology.map f hf k).baseChange ℂ) ∘ₗ
      (complexDeRhamCohomology.complexificationEquiv I' k).symm.toLinearMap

/-- Definitional unfolding of `Manifold.complexDeRhamMap`. -/
theorem complexDeRhamMap_def (f : N → M) (hf : ContMDiff I I' ∞ f) (k : ℕ) :
    complexDeRhamMap f hf k = (complexDeRhamCohomology.complexificationEquiv I k).toLinearMap ∘ₗ
      ((deRhamCohomology.map f hf k).baseChange ℂ) ∘ₗ
        (complexDeRhamCohomology.complexificationEquiv I' k).symm.toLinearMap := (rfl)

/-- Pullback on complex de Rham cohomology commutes with the inclusion of real de Rham classes. -/
@[simp]
theorem complexDeRhamMap_ofReal (f : N → M) (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (a : deRhamCohomology I' M k) :
    complexDeRhamMap f hf k (complexDeRhamCohomology.ofReal I' k a) =
      complexDeRhamCohomology.ofReal I k (deRhamCohomology.map f hf k a) := by
  have h1 : complexDeRhamCohomology.ofReal I' k a =
      complexDeRhamCohomology.complexificationEquiv I' k (1 ⊗ₜ a) := by
    rw [complexDeRhamCohomology.complexificationEquiv_tmul, one_smul]
  rw [h1, complexDeRhamMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
    complexDeRhamCohomology.complexificationEquiv_tmul, one_smul]

/-- The induced map on complex de Rham cohomology sends the class of a closed complex-valued form
to the class of its smooth pullback. -/
@[simp]
theorem complexDeRhamMap_mk (f : N → M) (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (φ : complexClosedForms I' M k) :
    complexDeRhamMap f hf k (complexDeRhamCohomology.mk I' k φ) =
      complexDeRhamCohomology.mk I k (complexClosedFormsMpullback f hf k φ) := by
  rw [complexDeRhamMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, complexDeRhamCohomology.complexificationEquiv_symm_mk, map_add,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, deRhamCohomology.map_mk,
    deRhamCohomology.map_mk, map_add, complexDeRhamCohomology.complexificationEquiv_tmul,
    complexDeRhamCohomology.complexificationEquiv_tmul, one_smul,
    complexDeRhamCohomology.ofReal_mk, complexDeRhamCohomology.ofReal_mk, ← map_smul, ← map_add]
  refine congrArg (complexDeRhamCohomology.mk I k) (Subtype.ext (Subtype.ext ?_))
  ext x v
  simp only [Submodule.coe_add, Submodule.coe_smul, closedForms.coe_ofReal,
    coe_complexClosedFormsMpullback, complexClosedForms.coe_re, complexClosedForms.coe_im,
    closedForms.coe_mpullback, SmoothForm.coe_mapCoeff, SmoothForm.smul_toRoughForm,
    SmoothForm.coe_mpullback, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, RoughForm.mapCoeff_apply, mpullback_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  rw [mul_comm Complex.I]; exact Complex.re_add_im _

/-- The map on complex de Rham cohomology induced by the identity is the identity. -/
@[simp]
theorem complexDeRhamMap_id (k : ℕ) :
    complexDeRhamMap (I := I) (I' := I) (N := N) (M := N) id contMDiff_id k = LinearMap.id := by
  ext x; obtain ⟨φ, rfl⟩ := complexDeRhamCohomology.mk_surjective I k x
  rw [complexDeRhamMap_mk, LinearMap.id_apply]
  exact congrArg (complexDeRhamCohomology.mk I k) (Subtype.ext (by simp))

/-- Pullback on complex de Rham cohomology reverses composition of smooth maps. -/
theorem complexDeRhamMap_comp (f : N → M) (g : M → P) (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I' I'' ∞ g) (k : ℕ) :
    complexDeRhamMap (g ∘ f) (hg.comp hf) k =
      (complexDeRhamMap f hf k).comp (complexDeRhamMap g hg k) := by
  ext x; obtain ⟨φ, rfl⟩ := complexDeRhamCohomology.mk_surjective I'' k x
  rw [LinearMap.comp_apply, complexDeRhamMap_mk, complexDeRhamMap_mk, complexDeRhamMap_mk]
  exact congrArg (complexDeRhamCohomology.mk I k)
    (Subtype.ext (by simp [SmoothForm.mpullback_mpullback]))

end ComplexMap

section ComplexPairingHelpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {k l : ℕ}

private theorem forall₂_complexDeRham {P : complexDeRhamCohomology I M k →
      complexDeRhamCohomology I M l → Prop}
    (hadd₁ : ∀ u₁ u₂ v, P u₁ v → P u₂ v → P (u₁ + u₂) v)
    (hadd₂ : ∀ u v₁ v₂, P u v₁ → P u v₂ → P u (v₁ + v₂))
    (ht : ∀ (c₁ c₂ : ℂ) (x : deRhamCohomology I M k) (y : deRhamCohomology I M l),
      P (c₁ • complexDeRhamCohomology.ofReal I k x)
        (c₂ • complexDeRhamCohomology.ofReal I l y))
    (u : complexDeRhamCohomology I M k) (v : complexDeRhamCohomology I M l) : P u v := by
  obtain ⟨u', rfl⟩ := (complexDeRhamCohomology.complexificationEquiv I k).surjective u
  obtain ⟨v', rfl⟩ := (complexDeRhamCohomology.complexificationEquiv I l).surjective v
  induction u' using TensorProduct.inductionOn generalizing v' with
  | add u₁ u₂ hu₁ hu₂ => rw [map_add]; exact hadd₁ _ _ _ (hu₁ v') (hu₂ v')
  | tmul c₁ x =>
    induction v' using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ => rw [map_add]; exact hadd₂ _ _ _ hv₁ hv₂
    | tmul c₂ y =>
      simpa only [complexDeRhamCohomology.complexificationEquiv_tmul] using ht c₁ c₂ x y

end ComplexPairingHelpers

section ComplexPairing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {k l : ℕ}

private def liftBilinToComplex {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (B : W₁ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ) :
    (ℂ ⊗[ℝ] W₁) →ₗ[ℂ] (ℂ ⊗[ℝ] W₂) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ
    { toFun := fun w₁ ↦ LinearMap.liftBaseChange ℂ (Complex.ofRealCLM.toLinearMap ∘ₗ B w₁)
      map_add' := fun _ _ ↦ by ext w₂; simp
      map_smul' := fun _ _ ↦ by ext w₂; simp }

private theorem liftBilinToComplex_tmul {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (B : W₁ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ) (c₁ c₂ : ℂ) (w₁ : W₁)
    (w₂ : W₂) : liftBilinToComplex B (c₁ ⊗ₜ w₁) (c₂ ⊗ₜ w₂) = c₁ * c₂ * (B w₁ w₂ : ℂ) := by
  simp only [liftBilinToComplex, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

variable (I M) in
/-- The **complexified Poincaré pairing** `H^k_dR(M; ℂ) →ₗ[ℂ] H^l_dR(M; ℂ) →ₗ[ℂ] ℂ` on a
compact oriented boundaryless smooth manifold of dimension `k + l`, obtained by scalar extension of
`Manifold.compactPoincarePairing` via `TauCeti.complexDeRhamCohomology.complexificationEquiv`. -/
def complexPoincarePairing (o : Manifold.Orientation I M (Fin (k + l))) :
    complexDeRhamCohomology I M k →ₗ[ℂ] complexDeRhamCohomology I M l →ₗ[ℂ] ℂ :=
  ((liftBilinToComplex (compactPoincarePairing I M o)).comp
    (complexDeRhamCohomology.complexificationEquiv I k).symm.toLinearMap).compl₂
    (complexDeRhamCohomology.complexificationEquiv I l).symm.toLinearMap

/-- Evaluating `Manifold.complexPoincarePairing` on pure complexified tensors. -/
theorem complexPoincarePairing_tmul (o : Manifold.Orientation I M (Fin (k + l)))
    (c₁ c₂ : ℂ) (x : deRhamCohomology I M k) (y : deRhamCohomology I M l) :
    complexPoincarePairing I M o (c₁ • complexDeRhamCohomology.ofReal I k x)
        (c₂ • complexDeRhamCohomology.ofReal I l y) =
      c₁ * c₂ * (compactPoincarePairing I M o x y : ℂ) := by
  have h1 := (complexDeRhamCohomology.complexificationEquiv_tmul I k c₁ x).symm
  have h2 := (complexDeRhamCohomology.complexificationEquiv_tmul I l c₂ y).symm
  rw [complexPoincarePairing, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, h1, h2,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, liftBilinToComplex_tmul]

/-- On real de Rham classes, `Manifold.complexPoincarePairing` agrees with
`Manifold.compactPoincarePairing`. -/
@[simp]
theorem complexPoincarePairing_ofReal (o : Manifold.Orientation I M (Fin (k + l)))
    (x : deRhamCohomology I M k) (y : deRhamCohomology I M l) :
    complexPoincarePairing I M o (complexDeRhamCohomology.ofReal I k x)
        (complexDeRhamCohomology.ofReal I l y) = (compactPoincarePairing I M o x y : ℂ) := by
  simpa only [one_smul, one_mul] using complexPoincarePairing_tmul o 1 1 x y

/-- Expanding `Manifold.complexPoincarePairing` on classes of closed complex-valued forms in terms
of their real and imaginary parts. -/
theorem complexPoincarePairing_mk (o : Manifold.Orientation I M (Fin (k + l)))
    (φ : complexClosedForms I M k) (ψ : complexClosedForms I M l) :
    complexPoincarePairing I M o (complexDeRhamCohomology.mk I k φ)
        (complexDeRhamCohomology.mk I l ψ) =
      ((compactPoincarePairing I M o (deRhamCohomology.mk I k (complexClosedForms.re I φ))
          (deRhamCohomology.mk I l (complexClosedForms.re I ψ)) -
        compactPoincarePairing I M o (deRhamCohomology.mk I k (complexClosedForms.im I φ))
          (deRhamCohomology.mk I l (complexClosedForms.im I ψ)) : ℝ) : ℂ) +
      Complex.I * ((compactPoincarePairing I M o
          (deRhamCohomology.mk I k (complexClosedForms.re I φ))
          (deRhamCohomology.mk I l (complexClosedForms.im I ψ)) +
        compactPoincarePairing I M o (deRhamCohomology.mk I k (complexClosedForms.im I φ))
          (deRhamCohomology.mk I l (complexClosedForms.re I ψ)) : ℝ) : ℂ) := by
  have hsplit : ∀ (d : ℕ) (ξ : complexClosedForms I M d), complexDeRhamCohomology.mk I d ξ =
      complexDeRhamCohomology.ofReal I d (deRhamCohomology.mk I d (complexClosedForms.re I ξ)) +
        Complex.I • complexDeRhamCohomology.ofReal I d
          (deRhamCohomology.mk I d (complexClosedForms.im I ξ)) := fun d ξ ↦ by
    rw [complexDeRhamCohomology.ofReal_mk, complexDeRhamCohomology.ofReal_mk, ← map_smul,
      ← map_add, complexClosedForms.ofReal_re_add_I_smul_ofReal_im]
  rw [hsplit k φ, hsplit l ψ]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    complexPoincarePairing_ofReal, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add]
  linear_combination (compactPoincarePairing I M o
    (deRhamCohomology.mk I k (complexClosedForms.im I φ))
    (deRhamCohomology.mk I l (complexClosedForms.im I ψ)) : ℂ) * Complex.I_mul_I

/-- Reversing the orientation negates the complexified Poincaré pairing. -/
@[simp]
theorem complexPoincarePairing_neg_orientation (o : Manifold.Orientation I M (Fin (k + l)))
    (u : complexDeRhamCohomology I M k) (v : complexDeRhamCohomology I M l) :
    complexPoincarePairing I M (-o) u v = -complexPoincarePairing I M o u v := by
  refine forall₂_complexDeRham (P := fun u v ↦
      complexPoincarePairing I M (-o) u v = -complexPoincarePairing I M o u v)
    (fun _ _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂, neg_add])
    (fun _ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂, neg_add]) (fun c₁ c₂ x y ↦ ?_) u v
  simp only [complexPoincarePairing_tmul, compactPoincarePairing_neg_orientation,
    Complex.ofReal_neg, mul_neg]

/-- Compatibility of `Manifold.complexPoincarePairing` with the canonical real-structure
conjugation transported across `TauCeti.complexDeRhamCohomology.complexificationEquiv`. -/
theorem complexPoincarePairing_conjugation (o : Manifold.Orientation I M (Fin (k + l)))
    (u : complexDeRhamCohomology I M k) (v : complexDeRhamCohomology I M l) :
    complexPoincarePairing I M o
        (LinearEquiv.conjugationOfComplexification
          (complexDeRhamCohomology.complexificationEquiv I k) u)
        (LinearEquiv.conjugationOfComplexification
          (complexDeRhamCohomology.complexificationEquiv I l) v) =
      starRingEnd ℂ (complexPoincarePairing I M o u v) := by
  refine forall₂_complexDeRham (P := fun u v ↦ complexPoincarePairing I M o
        (LinearEquiv.conjugationOfComplexification
          (complexDeRhamCohomology.complexificationEquiv I k) u)
        (LinearEquiv.conjugationOfComplexification
          (complexDeRhamCohomology.complexificationEquiv I l) v) =
      starRingEnd ℂ (complexPoincarePairing I M o u v))
    (fun _ _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
    (fun _ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) (fun c₁ c₂ x y ↦ ?_) u v
  rw [← complexDeRhamCohomology.complexificationEquiv_tmul I k c₁ x,
    ← complexDeRhamCohomology.complexificationEquiv_tmul I l c₂ y,
    LinearEquiv.conjugationOfComplexification_apply_tmul,
    LinearEquiv.conjugationOfComplexification_apply_tmul,
    complexDeRhamCohomology.complexificationEquiv_tmul,
    complexDeRhamCohomology.complexificationEquiv_tmul,
    complexDeRhamCohomology.complexificationEquiv_tmul,
    complexDeRhamCohomology.complexificationEquiv_tmul,
    ← starRingEnd_apply, ← starRingEnd_apply, complexPoincarePairing_tmul,
    complexPoincarePairing_tmul, map_mul, map_mul, Complex.conj_ofReal]

/-- Compatibility of `Manifold.complexPoincarePairing` with any conjugate-linear maps fixing the
image of real de Rham cohomology. -/
theorem complexPoincarePairing_conjugation_eq (o : Manifold.Orientation I M (Fin (k + l)))
    {K₁ : complexDeRhamCohomology I M k →ₛₗ[starRingEnd ℂ] complexDeRhamCohomology I M k}
    {K₂ : complexDeRhamCohomology I M l →ₛₗ[starRingEnd ℂ] complexDeRhamCohomology I M l}
    (hK₁ : ∀ a, K₁ (complexDeRhamCohomology.ofReal I k a) = complexDeRhamCohomology.ofReal I k a)
    (hK₂ : ∀ b, K₂ (complexDeRhamCohomology.ofReal I l b) = complexDeRhamCohomology.ofReal I l b)
    (u : complexDeRhamCohomology I M k) (v : complexDeRhamCohomology I M l) :
    complexPoincarePairing I M o (K₁ u) (K₂ v) =
      starRingEnd ℂ (complexPoincarePairing I M o u v) := by
  have h1 := LinearEquiv.conjugationOfComplexification_unique
    (complexDeRhamCohomology.complexificationEquiv I k) K₁ fun a ↦ by
      simpa only [complexDeRhamCohomology.complexificationEquiv_tmul, one_smul] using hK₁ a
  have h2 := LinearEquiv.conjugationOfComplexification_unique
    (complexDeRhamCohomology.complexificationEquiv I l) K₂ fun b ↦ by
      simpa only [complexDeRhamCohomology.complexificationEquiv_tmul, one_smul] using hK₂ b
  rw [h1, h2]; exact complexPoincarePairing_conjugation o u v

/-- Graded commutativity of `Manifold.complexPoincarePairing`:
`⟨v, u⟩_M = (-1) ^ (k * l) * ⟨u, v⟩_M`. -/
theorem complexPoincarePairing_swap (o : Manifold.Orientation I M (Fin (k + l)))
    (u : complexDeRhamCohomology I M k) (v : complexDeRhamCohomology I M l) :
    complexPoincarePairing I M (o.reindex (finCongr (Nat.add_comm k l))) v u =
      (-1 : ℂ) ^ (k * l) * complexPoincarePairing I M o u v := by
  refine forall₂_complexDeRham (P := fun u v ↦
      complexPoincarePairing I M (o.reindex (finCongr (Nat.add_comm k l))) v u =
        (-1 : ℂ) ^ (k * l) * complexPoincarePairing I M o u v)
    (fun _ _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add])
    (fun _ _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add])
    (fun c₁ c₂ x y ↦ ?_) u v
  simp only [complexPoincarePairing_tmul, compactPoincarePairing_swap o x y, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- In equal odd degree `k`, `Manifold.complexPoincarePairing` is alternating (antisymmetric). -/
theorem complexPoincarePairing_antisymm_of_odd (hk : Odd k)
    (o : Manifold.Orientation I M (Fin (k + k))) (u v : complexDeRhamCohomology I M k) :
    complexPoincarePairing I M o v u = -complexPoincarePairing I M o u v := by
  have h := complexPoincarePairing_swap o u v
  have hre : o.reindex (finCongr (Nat.add_comm k k)) = o := by ext p; simp
  rw [hre, (hk.mul hk).neg_one_pow, neg_one_mul] at h; exact h

/-- In equal odd degree `k`, every class is self-orthogonal under `complexPoincarePairing`. -/
theorem complexPoincarePairing_self_eq_zero_of_odd (hk : Odd k)
    (o : Manifold.Orientation I M (Fin (k + k))) (u : complexDeRhamCohomology I M k) :
    complexPoincarePairing I M o u u = 0 := by
  have h := complexPoincarePairing_antisymm_of_odd hk o u u
  have h2 : (2 : ℂ) * complexPoincarePairing I M o u u = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end ComplexPairing

/-! ### 3. Excisive Poincaré-pairing preservation -/

section TransferHelpers

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

private theorem tsupport_mapCoeff_subset {k : ℕ} {W : Set M} (L : ℂ →L[ℝ] ℝ)
    {φ : complexClosedForms I M k} (hφ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) φ.1.1 ⊆ W) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (SmoothForm.mapCoeff L φ.1).1 ⊆ W := by
  intro x hx; by_contra hxW
  have h0 : (show M → E [⋀^Fin k]→L[ℝ] ℂ from φ.1.1) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxW (hφ h)
  have hL0 : (show M → E [⋀^Fin k]→L[ℝ] ℝ from (SmoothForm.mapCoeff L φ.1).1) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h0] with y hy
    have hy' : φ.1.1 y = 0 := hy
    have hpt : (SmoothForm.mapCoeff L φ.1).1 y = 0 := by
      ext v; rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hy',
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, map_zero]; rfl
    exact hpt
  exact notMem_tsupport_iff_eventuallyEq.mpr hL0 hx

private theorem tsupport_re_subset {k : ℕ} {W : Set M} {φ : complexClosedForms I M k}
    (hφ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) φ.1.1 ⊆ W) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (complexClosedForms.re I φ).1.1 ⊆ W := by
  rw [complexClosedForms.coe_re]; exact tsupport_mapCoeff_subset Complex.reCLM hφ

private theorem tsupport_im_subset {k : ℕ} {W : Set M} {φ : complexClosedForms I M k}
    (hφ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) φ.1.1 ⊆ W) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (complexClosedForms.im I φ).1.1 ⊆ W := by
  rw [complexClosedForms.coe_im]; exact tsupport_mapCoeff_subset Complex.imCLM hφ

private theorem mpullback_re_agree {k : ℕ} {W : Opens M} {V : Opens N} (Φ : V ≃ₘ⟮J, I⟯ W)
    {φM : complexClosedForms I M k} {φN : complexClosedForms J N k}
    (hφ : SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val φN.1 =
      SmoothForm.mpullback Φ Φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val φM.1)) :
    SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val
        (complexClosedForms.re J φN).1 =
      SmoothForm.mpullback Φ Φ.contMDiff (SmoothForm.mpullback (Subtype.val : W → M)
        contMDiff_subtype_val (complexClosedForms.re I φM).1) := by
  simpa only [complexClosedForms.coe_re, ← SmoothForm.mpullback_mapCoeff] using
    congrArg (SmoothForm.mapCoeff Complex.reCLM) hφ

private theorem mpullback_im_agree {k : ℕ} {W : Opens M} {V : Opens N} (Φ : V ≃ₘ⟮J, I⟯ W)
    {φM : complexClosedForms I M k} {φN : complexClosedForms J N k}
    (hφ : SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val φN.1 =
      SmoothForm.mpullback Φ Φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val φM.1)) :
    SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val
        (complexClosedForms.im J φN).1 =
      SmoothForm.mpullback Φ Φ.contMDiff (SmoothForm.mpullback (Subtype.val : W → M)
        contMDiff_subtype_val (complexClosedForms.im I φM).1) := by
  simpa only [complexClosedForms.coe_im, ← SmoothForm.mpullback_mapCoeff] using
    congrArg (SmoothForm.mapCoeff Complex.imCLM) hφ

end TransferHelpers

section ExcisionTransfer

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [T2Space N] [CompactSpace N]

/-- **Excisive Poincaré-pairing preservation (form-transfer version).** Let `Φ : V ≃ₘ⟮J, I⟯ W` be
an orientation-preserving diffeomorphism between open subsets `V : Opens N` and `W : Opens M`.
If closed forms `φM, ψM` on `M` and `φN, ψN` on `N` agree on `V` via `Φ^*` and `ψM, ψN` have
topological support in `W` and `V` respectively, their compact Poincaré pairings agree. -/
theorem compactPoincarePairing_eq_of_excision_transfer {k l : ℕ}
    (oM : Manifold.Orientation I M (Fin (k + l)))
    (oN : Manifold.Orientation J N (Fin (k + l)))
    {W : Opens M} {V : Opens N} (Φ : V ≃ₘ⟮J, I⟯ W)
    (hΦ : ∀ x : V, (oN.restrict V).IsOrientationPreservingAt (oM.restrict W) Φ x)
    {φM : closedForms I M k} {ψM : closedForms I M l}
    {φN : closedForms J N k} {ψN : closedForms J N l}
    (hψM : _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) ψM.1.1 ⊆ (W : Set M))
    (hψN : _root_.tsupport (α := E' [⋀^Fin l]→L[ℝ] ℝ) ψN.1.1 ⊆ (V : Set N))
    (hφ : SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val φN.1 =
      SmoothForm.mpullback Φ Φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val φM.1))
    (hψ : SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val ψN.1 =
      SmoothForm.mpullback Φ Φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val ψM.1)) :
    compactPoincarePairing J N oN (deRhamCohomology.mk J k φN) (deRhamCohomology.mk J l ψN) =
      compactPoincarePairing I M oM (deRhamCohomology.mk I k φM) (deRhamCohomology.mk I l ψM) := by
  rw [compactPoincarePairing_mk, compactPoincarePairing_mk]
  have hwM : _root_.tsupport (α := E [⋀^Fin (k + l)]→L[ℝ] ℝ)
      (RoughForm.wedge φM.1.1 ψM.1.1) ⊆ (W : Set M) := by
    rw [RoughForm.wedge_def]
    exact (RoughForm.tsupport_wedgeWith_subset_right _ φM.1.1 ψM.1.1).trans hψM
  have hwN : _root_.tsupport (α := E' [⋀^Fin (k + l)]→L[ℝ] ℝ)
      (RoughForm.wedge φN.1.1 ψN.1.1) ⊆ (V : Set N) := by
    rw [RoughForm.wedge_def]
    exact (RoughForm.tsupport_wedgeWith_subset_right _ φN.1.1 ψN.1.1).trans hψN
  rw [← integralTopForm_mpullback_subtypeVal oM W hwM,
    ← integralTopForm_mpullback_subtypeVal oN V hwN, mpullback_wedge, mpullback_wedge]
  have hφ' : mpullback J J (Subtype.val : V → N) φN.1.1 =
      mpullback J I Φ (mpullback I I (Subtype.val : W → M) φM.1.1) := by
    simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val hφ
  have hψ' : mpullback J J (Subtype.val : V → N) ψN.1.1 =
      mpullback J I Φ (mpullback I I (Subtype.val : W → M) ψM.1.1) := by
    simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val hψ
  rw [hφ', hψ', ← mpullback_wedge]
  exact Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    hΦ (by rw [Φ.toHomeomorph.surjective.range_eq]; exact Set.subset_univ _)

/-- **Excisive Poincaré-pairing preservation (cohomology-level map version).** -/
theorem compactPoincarePairing_map_eq_of_diffeomorph_preimage {m m' : ℕ}
    (oM : Manifold.Orientation I M (Fin ((m + 1) + (m' + 1))))
    (oN : Manifold.Orientation J N (Fin ((m + 1) + (m' + 1))))
    (U U₁ W : Opens M) (hU₁ : closure (U₁ : Set M) ⊆ (U : Set M))
    (hW : (closure (U₁ : Set M))ᶜ ⊆ (W : Set M))
    (hUk : Subsingleton (deRhamCohomology I U (m + 1)))
    (hUl : Subsingleton (deRhamCohomology I U (m' + 1)))
    {V : Opens N} (Φ : V ≃ₘ⟮J, I⟯ W)
    (hΦ : ∀ x : V, (oN.restrict V).IsOrientationPreservingAt (oM.restrict W) Φ x)
    (ιk : deRhamCohomology I M (m + 1) →ₗ[ℝ] deRhamCohomology J N (m + 1))
    (ιl : deRhamCohomology I M (m' + 1) →ₗ[ℝ] deRhamCohomology J N (m' + 1))
    (hιk : ∀ φM : closedForms I M (m + 1),
      _root_.tsupport (α := E [⋀^Fin (m + 1)]→L[ℝ] ℝ) φM.1.1 ⊆ (W : Set M) →
      ∃ φN : closedForms J N (m + 1),
        _root_.tsupport (α := E' [⋀^Fin (m + 1)]→L[ℝ] ℝ) φN.1.1 ⊆ (V : Set N) ∧
        SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val φN.1 =
          SmoothForm.mpullback Φ Φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val φM.1) ∧
        ιk (deRhamCohomology.mk I (m + 1) φM) = deRhamCohomology.mk J (m + 1) φN)
    (hιl : ∀ ψM : closedForms I M (m' + 1),
      _root_.tsupport (α := E [⋀^Fin (m' + 1)]→L[ℝ] ℝ) ψM.1.1 ⊆ (W : Set M) →
      ∃ ψN : closedForms J N (m' + 1),
        _root_.tsupport (α := E' [⋀^Fin (m' + 1)]→L[ℝ] ℝ) ψN.1.1 ⊆ (V : Set N) ∧
        SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val ψN.1 =
          SmoothForm.mpullback Φ Φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val ψM.1) ∧
        ιl (deRhamCohomology.mk I (m' + 1) ψM) = deRhamCohomology.mk J (m' + 1) ψN)
    (u : deRhamCohomology I M (m + 1)) (v : deRhamCohomology I M (m' + 1)) :
    compactPoincarePairing J N oN (ιk u) (ιl v) = compactPoincarePairing I M oM u v := by
  obtain ⟨φ₀, rfl⟩ := deRhamCohomology.mk_surjective I (m + 1) u
  obtain ⟨ψ₀, rfl⟩ := deRhamCohomology.mk_surjective I (m' + 1) v
  obtain ⟨φM, hφMmk, hφMsupp⟩ :=
    exists_closedForms_mk_eq_and_tsupport_subset_compl_closure U U₁ hU₁ hUk φ₀
  obtain ⟨ψM, hψMmk, hψMsupp⟩ :=
    exists_closedForms_mk_eq_and_tsupport_subset_compl_closure U U₁ hU₁ hUl ψ₀
  obtain ⟨φN, -, hφNagree, hιφ⟩ := hιk φM (hφMsupp.trans hW)
  obtain ⟨ψN, hψNsupp, hψNagree, hιψ⟩ := hιl ψM (hψMsupp.trans hW)
  rw [← hφMmk, ← hψMmk, hιφ, hιψ]
  exact compactPoincarePairing_eq_of_excision_transfer oM oN Φ hΦ (hψMsupp.trans hW) hψNsupp
    hφNagree hψNagree

/-- **Excisive Poincaré-pairing preservation along a smooth map.** -/
theorem compactPoincarePairing_pullback_eq_of_diffeomorph_preimage {m m' : ℕ}
    (oM : Manifold.Orientation I M (Fin ((m + 1) + (m' + 1))))
    (oN : Manifold.Orientation J N (Fin ((m + 1) + (m' + 1))))
    (U U₁ W : Opens M) (hU₁ : closure (U₁ : Set M) ⊆ (U : Set M))
    (hW : (closure (U₁ : Set M))ᶜ ⊆ (W : Set M))
    (hUk : Subsingleton (deRhamCohomology I U (m + 1)))
    (hUl : Subsingleton (deRhamCohomology I U (m' + 1)))
    {V : Opens N} (Φ : V ≃ₘ⟮J, I⟯ W)
    (hΦ : ∀ x : V, (oN.restrict V).IsOrientationPreservingAt (oM.restrict W) Φ x)
    (f : N → M) (hf : ContMDiff J I ∞ f) (hf_pre : f ⁻¹' (W : Set M) ⊆ (V : Set N))
    (hfΦ : ∀ x : V, f x = Φ x)
    (u : deRhamCohomology I M (m + 1)) (v : deRhamCohomology I M (m' + 1)) :
    compactPoincarePairing J N oN
        (deRhamCohomology.map f hf (m + 1) u) (deRhamCohomology.map f hf (m' + 1) v) =
      compactPoincarePairing I M oM u v := by
  have htr : ∀ (d : ℕ) (ωM : closedForms I M d),
      _root_.tsupport (α := E [⋀^Fin d]→L[ℝ] ℝ) ωM.1.1 ⊆ (W : Set M) →
      ∃ ωN : closedForms J N d,
        _root_.tsupport (α := E' [⋀^Fin d]→L[ℝ] ℝ) ωN.1.1 ⊆ (V : Set N) ∧
        SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val ωN.1 =
          SmoothForm.mpullback Φ Φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val ωM.1) ∧
        deRhamCohomology.map f hf d (deRhamCohomology.mk I d ωM) =
          deRhamCohomology.mk J d ωN := fun d ωM hωM ↦
    ⟨closedForms.mpullback f hf d ωM,
      by rw [closedForms.coe_mpullback, SmoothForm.coe_mpullback]
         exact (RoughForm.tsupport_mpullback_subset_preimage hf.continuous ωM.1.1).trans
           ((preimage_mono hωM).trans hf_pre),
      by rw [closedForms.coe_mpullback, SmoothForm.mpullback_mpullback,
           SmoothForm.mpullback_mpullback]
         exact smoothForm_mpullback_congr_fun _ _ (funext hfΦ) ωM.1,
      deRhamCohomology.map_mk f hf d ωM⟩
  exact compactPoincarePairing_map_eq_of_diffeomorph_preimage oM oN U U₁ W hU₁ hW hUk hUl Φ hΦ
    (deRhamCohomology.map f hf (m + 1)) (deRhamCohomology.map f hf (m' + 1))
    (htr (m + 1)) (htr (m' + 1)) u v

/-- **Complex excisive Poincaré-pairing preservation (form-transfer version).** -/
theorem complexPoincarePairing_eq_of_excision_transfer {k l : ℕ}
    (oM : Manifold.Orientation I M (Fin (k + l)))
    (oN : Manifold.Orientation J N (Fin (k + l)))
    {W : Opens M} {V : Opens N} (Φ : V ≃ₘ⟮J, I⟯ W)
    (hΦ : ∀ x : V, (oN.restrict V).IsOrientationPreservingAt (oM.restrict W) Φ x)
    {φM : complexClosedForms I M k} {ψM : complexClosedForms I M l}
    {φN : complexClosedForms J N k} {ψN : complexClosedForms J N l}
    (hψM : _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℂ) ψM.1.1 ⊆ (W : Set M))
    (hψN : _root_.tsupport (α := E' [⋀^Fin l]→L[ℝ] ℂ) ψN.1.1 ⊆ (V : Set N))
    (hφ : SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val φN.1 =
      SmoothForm.mpullback Φ Φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val φM.1))
    (hψ : SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val ψN.1 =
      SmoothForm.mpullback Φ Φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val ψM.1)) :
    complexPoincarePairing J N oN
        (complexDeRhamCohomology.mk J k φN) (complexDeRhamCohomology.mk J l ψN) =
      complexPoincarePairing I M oM
        (complexDeRhamCohomology.mk I k φM) (complexDeRhamCohomology.mk I l ψM) := by
  have hrr := compactPoincarePairing_eq_of_excision_transfer oM oN Φ hΦ
    (tsupport_re_subset hψM) (tsupport_re_subset hψN)
    (mpullback_re_agree Φ hφ) (mpullback_re_agree Φ hψ)
  have hii := compactPoincarePairing_eq_of_excision_transfer oM oN Φ hΦ
    (tsupport_im_subset hψM) (tsupport_im_subset hψN)
    (mpullback_im_agree Φ hφ) (mpullback_im_agree Φ hψ)
  have hri := compactPoincarePairing_eq_of_excision_transfer oM oN Φ hΦ
    (tsupport_im_subset hψM) (tsupport_im_subset hψN)
    (mpullback_re_agree Φ hφ) (mpullback_im_agree Φ hψ)
  have hir := compactPoincarePairing_eq_of_excision_transfer oM oN Φ hΦ
    (tsupport_re_subset hψM) (tsupport_re_subset hψN)
    (mpullback_im_agree Φ hφ) (mpullback_re_agree Φ hψ)
  rw [complexPoincarePairing_mk, complexPoincarePairing_mk, hrr, hii, hri, hir]

/-- **Complex excisive Poincaré-pairing preservation (cohomology-level map version).** -/
theorem complexPoincarePairing_map_eq_of_diffeomorph_preimage {m m' : ℕ}
    (oM : Manifold.Orientation I M (Fin ((m + 1) + (m' + 1))))
    (oN : Manifold.Orientation J N (Fin ((m + 1) + (m' + 1))))
    (U U₁ W : Opens M) (hU₁ : closure (U₁ : Set M) ⊆ (U : Set M))
    (hW : (closure (U₁ : Set M))ᶜ ⊆ (W : Set M))
    (hUk : Subsingleton (deRhamCohomology I U (m + 1)))
    (hUl : Subsingleton (deRhamCohomology I U (m' + 1)))
    {V : Opens N} (Φ : V ≃ₘ⟮J, I⟯ W)
    (hΦ : ∀ x : V, (oN.restrict V).IsOrientationPreservingAt (oM.restrict W) Φ x)
    (ιk : complexDeRhamCohomology I M (m + 1) →ₗ[ℂ] complexDeRhamCohomology J N (m + 1))
    (ιl : complexDeRhamCohomology I M (m' + 1) →ₗ[ℂ] complexDeRhamCohomology J N (m' + 1))
    (hιk : ∀ φM : complexClosedForms I M (m + 1),
      _root_.tsupport (α := E [⋀^Fin (m + 1)]→L[ℝ] ℂ) φM.1.1 ⊆ (W : Set M) →
      ∃ φN : complexClosedForms J N (m + 1),
        _root_.tsupport (α := E' [⋀^Fin (m + 1)]→L[ℝ] ℂ) φN.1.1 ⊆ (V : Set N) ∧
        SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val φN.1 =
          SmoothForm.mpullback Φ Φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val φM.1) ∧
        ιk (complexDeRhamCohomology.mk I (m + 1) φM) = complexDeRhamCohomology.mk J (m + 1) φN)
    (hιl : ∀ ψM : complexClosedForms I M (m' + 1),
      _root_.tsupport (α := E [⋀^Fin (m' + 1)]→L[ℝ] ℂ) ψM.1.1 ⊆ (W : Set M) →
      ∃ ψN : complexClosedForms J N (m' + 1),
        _root_.tsupport (α := E' [⋀^Fin (m' + 1)]→L[ℝ] ℂ) ψN.1.1 ⊆ (V : Set N) ∧
        SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val ψN.1 =
          SmoothForm.mpullback Φ Φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val ψM.1) ∧
        ιl (complexDeRhamCohomology.mk I (m' + 1) ψM) = complexDeRhamCohomology.mk J (m' + 1) ψN)
    (u : complexDeRhamCohomology I M (m + 1)) (v : complexDeRhamCohomology I M (m' + 1)) :
    complexPoincarePairing J N oN (ιk u) (ιl v) = complexPoincarePairing I M oM u v := by
  obtain ⟨φ₀, rfl⟩ := complexDeRhamCohomology.mk_surjective I (m + 1) u
  obtain ⟨ψ₀, rfl⟩ := complexDeRhamCohomology.mk_surjective I (m' + 1) v
  obtain ⟨φM, hφMmk, hφMsupp⟩ :=
    exists_complexClosedForms_mk_eq_and_tsupport_subset_compl_closure U U₁ hU₁ hUk φ₀
  obtain ⟨ψM, hψMmk, hψMsupp⟩ :=
    exists_complexClosedForms_mk_eq_and_tsupport_subset_compl_closure U U₁ hU₁ hUl ψ₀
  obtain ⟨φN, -, hφNagree, hιφ⟩ := hιk φM (hφMsupp.trans hW)
  obtain ⟨ψN, hψNsupp, hψNagree, hιψ⟩ := hιl ψM (hψMsupp.trans hW)
  rw [← hφMmk, ← hψMmk, hιφ, hιψ]
  exact complexPoincarePairing_eq_of_excision_transfer oM oN Φ hΦ (hψMsupp.trans hW) hψNsupp
    hφNagree hψNagree

/-- **Complex excisive Poincaré-pairing preservation along a smooth map.** -/
theorem complexPoincarePairing_pullback_eq_of_diffeomorph_preimage {m m' : ℕ}
    (oM : Manifold.Orientation I M (Fin ((m + 1) + (m' + 1))))
    (oN : Manifold.Orientation J N (Fin ((m + 1) + (m' + 1))))
    (U U₁ W : Opens M) (hU₁ : closure (U₁ : Set M) ⊆ (U : Set M))
    (hW : (closure (U₁ : Set M))ᶜ ⊆ (W : Set M))
    (hUk : Subsingleton (deRhamCohomology I U (m + 1)))
    (hUl : Subsingleton (deRhamCohomology I U (m' + 1)))
    {V : Opens N} (Φ : V ≃ₘ⟮J, I⟯ W)
    (hΦ : ∀ x : V, (oN.restrict V).IsOrientationPreservingAt (oM.restrict W) Φ x)
    (f : N → M) (hf : ContMDiff J I ∞ f) (hf_pre : f ⁻¹' (W : Set M) ⊆ (V : Set N))
    (hfΦ : ∀ x : V, f x = Φ x)
    (u : complexDeRhamCohomology I M (m + 1)) (v : complexDeRhamCohomology I M (m' + 1)) :
    complexPoincarePairing J N oN
        (complexDeRhamMap f hf (m + 1) u)
        (complexDeRhamMap f hf (m' + 1) v) =
      complexPoincarePairing I M oM u v := by
  have htr : ∀ (d : ℕ) (ωM : complexClosedForms I M d),
      _root_.tsupport (α := E [⋀^Fin d]→L[ℝ] ℂ) ωM.1.1 ⊆ (W : Set M) →
      ∃ ωN : complexClosedForms J N d,
        _root_.tsupport (α := E' [⋀^Fin d]→L[ℝ] ℂ) ωN.1.1 ⊆ (V : Set N) ∧
        SmoothForm.mpullback (Subtype.val : V → N) contMDiff_subtype_val ωN.1 =
          SmoothForm.mpullback Φ Φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val ωM.1) ∧
        complexDeRhamMap f hf d (complexDeRhamCohomology.mk I d ωM) =
          complexDeRhamCohomology.mk J d ωN := fun d ωM hωM ↦
    ⟨complexClosedFormsMpullback f hf d ωM,
      by rw [coe_complexClosedFormsMpullback, SmoothForm.coe_mpullback]
         exact (RoughForm.tsupport_mpullback_subset_preimage hf.continuous ωM.1.1).trans
           ((preimage_mono hωM).trans hf_pre),
      by rw [coe_complexClosedFormsMpullback, SmoothForm.mpullback_mpullback,
           SmoothForm.mpullback_mpullback]
         exact smoothForm_mpullback_congr_fun _ _ (funext hfΦ) ωM.1,
      complexDeRhamMap_mk f hf d ωM⟩
  exact complexPoincarePairing_map_eq_of_diffeomorph_preimage oM oN U U₁ W hU₁ hW hUk hUl Φ hΦ
    (complexDeRhamMap f hf (m + 1)) (complexDeRhamMap f hf (m' + 1))
    (htr (m + 1)) (htr (m' + 1)) u v

end ExcisionTransfer

/-! ### 4. Concrete nontrivial witnesses on `AddCircle`, `AddCircle × AddCircle`, and `Circle` -/

section Witnesses

private theorem fact_zero_lt_one : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

attribute [local instance] fact_zero_lt_one

/-- On `AddCircle (1 : ℝ)`, the compact Poincaré pairing between `[1]` and `[dt₁]` equals `1 ≠ 0`,
and its complexification pairs `ofReal [1]` with `i • ofReal [dt₁]` to `i ≠ 0`. -/
theorem compactPoincarePairing_addCircle_one_witness :
    let dt₁ : closedForms 𝓘(ℝ) (AddCircle (1 : ℝ)) 1 :=
      ⟨AddCircle.timeForm 1,
        (mem_closedForms 𝓘(ℝ) (AddCircle.timeForm 1)).mpr
          ((SmoothForm.isClosed_def _).1 (AddCircle.isClosed_timeForm 1))⟩
    compactPoincarePairing 𝓘(ℝ) (AddCircle (1 : ℝ)) (AddCircle.orientation 1)
        (deRhamCohomology.const 𝓘(ℝ) (AddCircle (1 : ℝ)) 1)
        (deRhamCohomology.mk 𝓘(ℝ) 1 dt₁) = 1 ∧
      complexPoincarePairing 𝓘(ℝ) (AddCircle (1 : ℝ)) (AddCircle.orientation 1)
        (complexDeRhamCohomology.ofReal 𝓘(ℝ) 0
          (deRhamCohomology.const 𝓘(ℝ) (AddCircle (1 : ℝ)) 1))
        (Complex.I • complexDeRhamCohomology.ofReal 𝓘(ℝ) 1
          (deRhamCohomology.mk 𝓘(ℝ) 1 dt₁)) = Complex.I := by
  intro dt₁
  have hreal : compactPoincarePairing 𝓘(ℝ) (AddCircle (1 : ℝ)) (AddCircle.orientation 1)
      (deRhamCohomology.const 𝓘(ℝ) (AddCircle (1 : ℝ)) 1)
      (deRhamCohomology.mk 𝓘(ℝ) 1 dt₁) = 1 := by
    rw [deRhamCohomology.const_eq_mk, compactPoincarePairing_mk]
    have hwedge : RoughForm.wedge
        ((closedFormsZeroEquiv 𝓘(ℝ) (AddCircle (1 : ℝ))).symm
          (LocallyConstant.const (AddCircle (1 : ℝ)) 1)).1.1
        dt₁.1.1 = (AddCircle.timeForm 1).1 := by
      funext x; refine ContinuousAlternatingMap.ext fun v ↦ ?_
      rw [coe_closedFormsZeroEquiv_symm_apply, RoughForm.ofFunction_wedge_apply]
      change (1 : ℝ) * (AddCircle.timeForm 1).1 x (v ∘ Fin.cast (Nat.zero_add 1)) = _
      rw [one_mul]; rfl
    rw [hwedge, AddCircle.integralTopForm_timeForm 1]
  refine ⟨hreal, ?_⟩
  rw [map_smul, smul_eq_mul, complexPoincarePairing_ofReal, hreal, Complex.ofReal_one, mul_one]

/-- On `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`, the compact Poincaré pairing in odd degree
`k = l = 1` pairs `[dsT]` and `[dtT]` to `1 ≠ 0`, pairs `[dtT]` and `[dsT]` to `-1`, annihilates
`([dsT], [dsT])`, and is preserved by the identity pullback with a nonempty excised neighborhood. -/
theorem compactPoincarePairing_addCircleProd_witness :
    let dt₁ : closedForms 𝓘(ℝ) (AddCircle (1 : ℝ)) 1 :=
      ⟨AddCircle.timeForm 1,
        (mem_closedForms 𝓘(ℝ) (AddCircle.timeForm 1)).mpr
          ((SmoothForm.isClosed_def _).1 (AddCircle.isClosed_timeForm 1))⟩
    let dsT := closedForms.mpullback Prod.fst contMDiff_fst 1 dt₁
    let dtT := closedForms.mpullback Prod.snd contMDiff_snd 1 dt₁
    let oT := (AddCircle.orientation 1).prod (AddCircle.orientation 1)
    compactPoincarePairing (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) oT
        (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dsT)
        (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dtT) = 1 ∧
      compactPoincarePairing (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) oT
        (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dtT)
        (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dsT) = -1 ∧
      compactPoincarePairing (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) oT
        (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dsT)
        (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dsT) = 0 ∧
      ∃ U U₁ W : Opens (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)),
        Nonempty U₁ ∧ closure (U₁ : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ⊆ (U : Set _) ∧
        (closure (U₁ : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))))ᶜ ⊆ (W : Set _) ∧
        Subsingleton (deRhamCohomology (𝓘(ℝ).prod 𝓘(ℝ)) U 1) ∧
        compactPoincarePairing (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) oT
          (deRhamCohomology.map id contMDiff_id 1
            (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dsT))
          (deRhamCohomology.map id contMDiff_id 1
            (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dtT)) = 1 := by
  intro dt₁ dsT dtT oT
  have h1 : compactPoincarePairing (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) oT
      (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dsT)
      (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dtT) = 1 := by
    rw [compactPoincarePairing_mk]
    have hw : RoughForm.wedge dsT.1.1 dtT.1.1 =
        (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm 1))).1 := by
      rw [SmoothForm.coe_wedge]; simp [dsT, dtT, dt₁]
    rw [hw]; exact (AddCircle.integralTopForm_wedge_timeForm (1 : ℝ) (1 : ℝ)).trans (mul_one 1)
  refine ⟨h1, ?_, compactPoincarePairing_self_eq_zero_of_odd odd_one oT _, ?_⟩
  · rw [compactPoincarePairing_antisymm_of_odd odd_one oT, h1]
  · let p₀ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := (0, 0)
    obtain ⟨U, hp₀U, ⟨Φ⟩⟩ := exists_opens_diffeomorph_euclideanSpace
      (I := 𝓘(ℝ).prod 𝓘(ℝ)) (n := (⊤ : ℕ∞))
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ).prod 𝓘(ℝ)) (x := p₀))
    have hSubU : Subsingleton (deRhamCohomology (𝓘(ℝ).prod 𝓘(ℝ)) U 1) := by
      have : Subsingleton (deRhamCohomology (𝓡 (Module.finrank ℝ (ℝ × ℝ)))
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℝ × ℝ)))) 1) :=
        subsingleton_deRhamCohomology_normedSpace _ 0
      exact (deRhamCohomology.equivOfDiffeomorph Φ 1).toEquiv.symm.subsingleton
    obtain ⟨K, hK_nhds, hK_closed, hKU⟩ :=
      exists_mem_nhds_isClosed_subset (U.isOpen.mem_nhds hp₀U)
    let U₁ : Opens (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := ⟨interior K, isOpen_interior⟩
    have hs₁_sub : closure (U₁ : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ⊆ (U : Set _) :=
      (closure_minimal interior_subset hK_closed).trans hKU
    let W : Opens (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
      ⟨(closure (U₁ : Set _))ᶜ, isClosed_closure.isOpen_compl⟩
    refine ⟨U, U₁, W, ⟨⟨p₀, mem_interior_iff_mem_nhds.mpr hK_nhds⟩⟩, hs₁_sub, Subset.rfl, hSubU, ?_⟩
    have heq := compactPoincarePairing_pullback_eq_of_diffeomorph_preimage oT oT U U₁ W
      hs₁_sub Subset.rfl hSubU hSubU (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) W ∞)
      (fun x ↦ Manifold.Orientation.isOrientationPreservingAt_id (oT.restrict W) x)
      id contMDiff_id Subset.rfl (fun _ ↦ rfl)
      (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dsT)
      (deRhamCohomology.mk (𝓘(ℝ).prod 𝓘(ℝ)) 1 dtT)
    exact heq.trans h1

attribute [local instance] finrank_real_complex_fact'

/-- Concrete non-vacuous excision witness on `Circle`: excising `Metric.ball (-1 : Circle) (1 / 2)`
inside `U = {1}ᶜ` replaces `circleAngularClosedForm` by a cohomologous closed `1`-form
supported in `(closure (U₁ : Set Circle))ᶜ` whose integral remains `2π ≠ 0`. -/
theorem exists_closedForms_circle_excision_witness :
    let U₁ : Opens Circle := ⟨Metric.ball (-1 : Circle) (1 / 2), Metric.isOpen_ball⟩
    ∃ ψ' : closedForms (𝓡 1) Circle 1,
      deRhamCohomology.mk (𝓡 1) 1 ψ' =
        deRhamCohomology.mk (𝓡 1) 1 circleAngularClosedForm ∧
      _root_.tsupport (α := EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) ψ'.1.1 ⊆
        (closure (U₁ : Set Circle))ᶜ ∧
      integralTopForm circleOrientation ψ'.1.1 = 2 * Real.pi := by
  let U : Opens Circle := ⟨{(1 : Circle)}ᶜ, isOpen_compl_singleton⟩
  let U₁ : Opens Circle := ⟨Metric.ball (-1 : Circle) (1 / 2), Metric.isOpen_ball⟩
  have hU₁ : closure (U₁ : Set Circle) ⊆ (U : Set Circle) := by
    intro x hx hx1
    have hdist : dist x (-1 : Circle) ≤ 1 / 2 :=
      Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
    rw [Set.mem_singleton_iff.mp hx1] at hdist
    change dist ((1 : Circle) : ℂ) ((-1 : Circle) : ℂ) ≤ 1 / 2 at hdist
    rw [Circle.coe_one, Circle.coe_neg, Circle.coe_one, Complex.dist_eq] at hdist
    norm_num at hdist
  have hU : Subsingleton (deRhamCohomology (𝓡 1) U 1) :=
    subsingleton_deRhamCohomology_sphere_compl_singleton (1 : Circle) 0
  obtain ⟨ψ', hmk, hsupp⟩ :=
    exists_closedForms_mk_eq_and_tsupport_subset_compl_closure U U₁ hU₁ hU circleAngularClosedForm
  refine ⟨ψ', hmk, hsupp, ?_⟩
  have hpair := congrArg (fun c ↦ compactPoincarePairing (𝓡 1) Circle circleOrientation
    (deRhamCohomology.const (𝓡 1) Circle 1) c) hmk
  rw [deRhamCohomology.const_eq_mk, compactPoincarePairing_mk, compactPoincarePairing_mk] at hpair
  have hrefl : ∀ (γ : closedForms (𝓡 1) Circle 1),
      RoughForm.wedge ((closedFormsZeroEquiv (𝓡 1) Circle).symm
        (LocallyConstant.const Circle 1)).1.1 γ.1.1 = γ.1.1 := by
    intro γ; funext z; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [coe_closedFormsZeroEquiv_symm_apply, RoughForm.ofFunction_wedge_apply]; simp
  rw [hrefl ψ', hrefl circleAngularClosedForm, coe_circleAngularClosedForm,
    integralTopForm_circleOrientation_circleAngularForm] at hpair
  exact hpair

end Witnesses

end Manifold
