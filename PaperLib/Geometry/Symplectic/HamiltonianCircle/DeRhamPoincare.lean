/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HamiltonianCircle.CartanCohomology
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm

import PaperLib.Geometry.HamiltonianCircle.FiberIntegration
import PaperLib.Geometry.IndexTheory.ChernGaussBonnet
import PaperLib.Geometry.IndexTheory.HodgeTheorem
import PaperLib.Geometry.IndexTheory.ModelReduction
import PaperLib.Geometry.Manifold.DeRhamComparison
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.DeRham.Harmonic
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.Riemannian.Codifferential
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# De Rham Comparison, Betti-Number Dimension Identity, and Poincaré Pairing Non-Degeneracy

Establishes de Rham cohomology comparison and Poincaré duality pairing non-degeneracy for compact
Hausdorff boundaryless $C^\infty$ manifolds unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **De Rham cohomology comparison (`deRham_cohomology_comparison`)**: on a compact Hausdorff
   boundaryless $C^\infty$ manifold `M` modeled on a finite-dimensional real normed space, both
   `deRhamCohomology I M k` and real singular homology $H_k(M; \mathbb{R})$ are
   finite-dimensional over $\mathbb{R}$, with
   $H^k_{\mathrm{dR}}(M) \simeq_{\mathbb{R}} H_k(M; \mathbb{R})^\vee$ and
   $\dim_{\mathbb{R}} H^k_{\mathrm{dR}}(M) = b_k(M; \mathbb{R})$.
2. **Exact-form vanishing and Poincaré pairing non-degeneracy**: top-degree integrals vanish on
   `exactForms I M d`, and on any compact oriented boundaryless $d$-manifold ($d \ge 1$) every
   nonzero de Rham class $\alpha_0 \in H^k_{\mathrm{dR}}(M)$ pairs non-trivially with a dual
   class $\beta_0 \in H^{d-k}_{\mathrm{dR}}(M)$ via Hodge theory
   (`exists_poincare_dual_class_ne_zero`).

## References

- G. de Rham (1984), *Differentiable Manifolds*, Springer-Verlag, Berlin.
- A. Weil (1952), *Sur les théorèmes de de Rham*, Comment. Math. Helv. **26**, 119–145.
- R. Bott and L. W. Tu (1982), *Differential Forms in Algebraic Topology*, Springer GTM 82.
-/

public section

noncomputable section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold Topology

namespace PaperLib.Geometry.Symplectic.HamiltonianCircle

open TauCeti

/-! ### 1. De Rham Cohomology Comparison and Betti-Number Dimension Identity -/

/-- **De Rham cohomology comparison theorem** (G. de Rham 1984; A. Weil 1952).

On a compact Hausdorff boundaryless $C^\infty$ manifold `M` modeled on a finite-dimensional real
normed space `E`, in every degree `k : ℕ` both the de Rham cohomology `deRhamCohomology I M k` and
the real singular homology $H_k(M; \mathbb{R})$ are finite-dimensional over $\mathbb{R}$, and
`deRhamCohomology I M k` is $\mathbb{R}$-linearly isomorphic to the algebraic dual of
$H_k(M; \mathbb{R})$. -/
theorem deRham_cohomology_comparison
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (k : ℕ) :
    Module.Finite ℝ (deRhamCohomology I M k) ∧
      Module.Finite ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
          (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) ∧
      Nonempty
        (deRhamCohomology I M k ≃ₗ[ℝ]
          Module.Dual ℝ
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
              (ModuleCat.of ℝ ℝ)).obj (TopCat.of M))) :=
  DeRhamComparison.deRham_comparison I M k

section DeRhamFiniteness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- De Rham cohomology of a compact Hausdorff boundaryless $C^\infty$ manifold modeled on a
finite-dimensional real normed space is a finite `ℝ`-module in every degree. -/
theorem finite_deRhamCohomology (k : ℕ) : Module.Finite ℝ (deRhamCohomology I M k) :=
  DeRhamComparison.finite_deRhamCohomology_of_compact I M k

/-- De Rham cohomology of a compact Hausdorff boundaryless $C^\infty$ manifold modeled on a
finite-dimensional real normed space is finite-dimensional over `ℝ` in every degree. -/
theorem finiteDimensional_deRhamCohomology (k : ℕ) :
    FiniteDimensional ℝ (deRhamCohomology I M k) :=
  finite_deRhamCohomology I M k

end DeRhamFiniteness

section DeRhamComparison

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- Existence of an `ℝ`-linear isomorphism between `deRhamCohomology I M k` and the `ℝ`-linear dual
of real singular homology $H_k(M; \mathbb{R})$ on a compact Hausdorff boundaryless $C^\infty$
manifold. -/
theorem deRham_dual_singularHomology_equiv (k : ℕ) :
    Nonempty
      (deRhamCohomology I M k ≃ₗ[ℝ]
        Module.Dual ℝ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
            (ModuleCat.of ℝ ℝ)).obj (TopCat.of M))) :=
  (deRham_cohomology_comparison I M k).2.2

/-- On a compact Hausdorff boundaryless $C^\infty$ manifold modeled on a finite-dimensional real
normed space, the real dimension of `deRhamCohomology I M k` equals the real singular Betti number
`TauCeti.bettiNumber ℝ M k`. -/
theorem finrank_deRhamCohomology_eq_bettiNumber (k : ℕ) :
    Module.finrank ℝ (deRhamCohomology I M k) = bettiNumber ℝ M k := by
  obtain ⟨e⟩ := deRham_dual_singularHomology_equiv I M k
  rw [e.finrank_eq, Subspace.dual_finrank_eq, bettiNumber_def]

end DeRhamComparison

/-- Real singular homology of a compact Hausdorff boundaryless $C^\infty$ manifold modeled on a
finite-dimensional real normed space is a finite `ℝ`-module in every degree. -/
theorem finite_singularHomology_real
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (k : ℕ) :
    Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) :=
  (deRham_cohomology_comparison I M k).2.1

/-! ### 2. Exact-Form Integral Vanishing and Poincaré Pairing Non-Degeneracy -/

/-- The oriented top-degree integral of any exact smooth form on a compact boundaryless manifold
vanishes. -/
theorem integralTopForm_eq_zero_of_mem_exactForms
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [CompactSpace M] [T2Space M] {d : ℕ}
    (o : Manifold.Orientation I M (Fin d)) {φ : SmoothForm I M ℝ d}
    (hφ : φ ∈ exactForms I M d) : integralTopForm o φ.1 = 0 := by
  cases d with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ
    rw [hφ]
    exact integralTopForm_zero o
  | succ d' =>
    rw [exactForms_succ, LinearMap.mem_range] at hφ
    obtain ⟨β, rfl⟩ := hφ
    rw [mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero o (β.isSmoothForm.of_le (by simp))
      (_root_.isClosed_tsupport _).isCompact

/-- Smooth top-degree forms whose difference is exact have equal oriented integrals on a compact
boundaryless manifold. -/
theorem integralTopForm_sub_eq_zero_of_sub_mem_exactForms
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [CompactSpace M] [T2Space M] {d : ℕ}
    (o : Manifold.Orientation I M (Fin d)) {φ ψ : SmoothForm I M ℝ d}
    (hsub : φ - ψ ∈ exactForms I M d) :
    integralTopForm o φ.1 = integralTopForm o ψ.1 := by
  have hadd : φ = (φ - ψ) + ψ := by abel
  conv_lhs => rw [hadd]
  rw [SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o ((φ - ψ).isSmoothForm.of_le (by simp))
      (ψ.isSmoothForm.of_le (by simp)),
    integralTopForm_eq_zero_of_mem_exactForms o hsub, zero_add]

/-- Closed forms representing the same de Rham cohomology class differ by an exact form. -/
theorem sub_mem_exactForms_of_mk_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} {φ ψ : closedForms I M k}
    (h : deRhamCohomology.mk I k φ = deRhamCohomology.mk I k ψ) :
    φ.1 - ψ.1 ∈ exactForms I M k := by
  let _ : AddCommGroup (SmoothForm I M ℝ k) := inferInstance
  let _ : AddCommGroup (closedForms I M k) := inferInstance
  rw [← show (φ - ψ).1 = φ.1 - ψ.1 from rfl, ← deRhamCohomology.mk_eq_zero_iff,
    map_sub (deRhamCohomology.mk (M := M) I k) φ ψ, h, sub_self]

/-- **Poincaré duality pairing non-degeneracy**: on a compact Hausdorff boundaryless oriented
$C^\infty$ manifold of positive dimension $d = k + l$, any nonzero de Rham cohomology class
$\alpha_0 \in H^k_{\mathrm{dR}}(M)$ pairs non-trivially under $\int_M (\cdot \wedge \cdot)$ with
some dual class $\beta_0 \in H^l_{\mathrm{dR}}(M)$. -/
theorem exists_poincare_dual_class_ne_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {d k l : ℕ} [hd : NeZero d]
    (o : Manifold.Orientation I M (Fin d)) (hkl : k + l = d)
    {α₀ : deRhamCohomology I M k} (hα₀ : α₀ ≠ 0) :
    ∃ β₀ : deRhamCohomology I M l,
      ∀ (φ : closedForms I M k) (θ : closedForms I M l),
        deRhamCohomology.mk I k φ = α₀ → deRhamCohomology.mk I l θ = β₀ →
          integralTopForm o (SmoothForm.castDegree hkl (φ.1.wedge θ.1)).1 ≠ 0 := by
  subst hkl
  open scoped Bundle in
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric
    (IB := I) (n := (⊤ : ℕ∞)) (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x)
  let _ : Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hbij : Function.Bijective (harmonicForms.toDeRhamCohomology o (rfl : k + l = k + l)) :=
    ((atiyahSinger_hodge_gaussBonnet_chern_reduce
      (fun m₀ hm _ _ _ _ _ _ _ _ _ _ _ o₀ _ _ hkl₀ ↦ by
        let _ : NeZero m₀ := ⟨by omega⟩
        exact HodgeSobolev.hodge_theorem_model o₀ hkl₀)
      (fun _ hr _ _ _ _ _ _ _ _ _ _ _ o₀ hdim₀ ↦ chernGaussBonnet_euclidean hr o₀ hdim₀)
      o).1 k l rfl).2
  obtain ⟨φH, hφH_class⟩ := hbij.2 α₀
  have hφH_ne : φH.1 ≠ 0 := fun h0 ↦ hα₀ <| by
    have hsub : φH = 0 := Subtype.ext h0
    rw [← hφH_class, hsub, map_zero]
  let ψ : SmoothForm I M ℝ l := SmoothForm.hodgeStar o (rfl : k + l = k + l) φH.1
  have hψ_closed : ψ ∈ closedForms I M l := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
    rcases k with _ | k'
    · exact smoothForm_eq_zero_of_orientation I M o (by omega) _
    · have hcod := codifferential_eq_zero_of_mem_harmonicForms o
        (rfl : k' + 1 + l = k' + 1 + l) φH.2
      have hstar := SmoothForm.hodgeStar_codifferential o
        (rfl : k' + 1 + l = k' + 1 + l) (by omega : k' + (l + 1) = k' + 1 + l) φH.1
      rw [hcod, map_zero] at hstar
      rcases smul_eq_zero.mp hstar.symm with hsign | hdψ
      · exact False.elim ((pow_ne_zero (k' + 1) (by norm_num : (-1 : ℝ) ≠ 0)) hsign)
      · exact hdψ
  have hint_H : integralTopForm o (φH.1.wedge ψ).1 ≠ 0 := by
    intro hint0
    have hvol := SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o
      (rfl : k + l = k + l) φH.1 φH.1
    have hcast : (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (rfl : k + l = k + l) (φH.1.wedge ψ) : RoughForm I M ℝ (k + l)) = (φH.1.wedge ψ).1 := rfl
    rw [hcast] at hvol
    have hzero : φH.1 = 0 :=
      (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o
        (rfl : k + l = k + l) (by simp [compactlySupportedForms_eq_top])).mp
        (by rwa [hvol])
    exact hφH_ne hzero
  refine ⟨deRhamCohomology.mk I l ⟨ψ, hψ_closed⟩, fun φ θ hφ hθ ↦ ?_⟩
  rw [SmoothForm.castDegree_self]
  have hφ_sub : φ.1 - φH.1 ∈ exactForms I M k :=
    sub_mem_exactForms_of_mk_eq
      (ψ := ⟨φH.1, harmonicForms_le_closedForms o (rfl : k + l = k + l) φH.2⟩)
      (by rw [hφ, ← hφH_class, harmonicForms.toDeRhamCohomology_apply])
  have hθ_sub : θ.1 - ψ ∈ exactForms I M l :=
    sub_mem_exactForms_of_mk_eq (ψ := ⟨ψ, hψ_closed⟩) hθ
  have heq1 : integralTopForm o (φ.1.wedge θ.1).1 = integralTopForm o (φ.1.wedge ψ).1 :=
    integralTopForm_sub_eq_zero_of_sub_mem_exactForms o <| by
      rw [← map_sub]
      exact SmoothForm.wedge_mem_exactForms_of_right_mem φ.2 hθ_sub
  have heq2 : integralTopForm o (φ.1.wedge ψ).1 = integralTopForm o (φH.1.wedge ψ).1 :=
    integralTopForm_sub_eq_zero_of_sub_mem_exactForms o <| by
      rw [← LinearMap.map_sub₂]
      exact SmoothForm.wedge_mem_exactForms_of_left_mem hφ_sub hψ_closed
  rwa [heq1, heq2]

/-- De Rham cohomology of an empty manifold is a `Subsingleton` in every degree. -/
theorem subsingleton_deRhamCohomology_of_isEmpty
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsEmpty M] (k : ℕ) :
    Subsingleton (deRhamCohomology I M k) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k a
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I k b
  exact congrArg (deRhamCohomology.mk I k) (Subtype.ext (Subtype.ext (funext isEmptyElim)))

end PaperLib.Geometry.Symplectic.HamiltonianCircle

end
