module

public import PaperLib.Geometry.SymplecticContact.GirouxOpenBook
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Geometry.Contact.Standard

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Geometry.Contact.Contactomorphism
import TauCeti.Geometry.Contact.Darboux.Strict
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Symmetric Darboux Charts, Boundaryless Model Transfer, and `SL(2, ℝ)` Bounds

This module builds the local geometric infrastructure for proving Giroux's three-dimensional open
book existence theorem (`Contact.giroux_exists_compatible_openBook_three_dim`) under standard Lean
axioms:

1. **Boundaryless Giroux-compatibility transfer
   (`PaperLib.Contact.isGirouxCompatible_of_strictContactomorphism_boundaryless`)**: transports
   `Contact.IsGirouxCompatible` along a strict contactomorphism `Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂` requiring
   only `[BoundarylessManifold I₂ Y₂]` (rather than `[I₂.Boundaryless]`), enabling reduction to
   `TauCeti.BoundarylessModel I Y` via `TauCeti.BoundarylessModel.interiorDiffeomorph`.
2. **Symmetric Darboux model on `ℂ × ℝ` (`PaperLib.Contact.symDarbouxForm`,
   `PaperLib.Contact.symToInner`, `PaperLib.Contact.heisenbergTranslate`,
   `PaperLib.Contact.sl2ContactMap`, `PaperLib.Contact.exists_strictSymDarbouxChart`)**: pulls back
   `TauCeti.innerProductContactForm` to $\alpha_{\mathrm{sym}} = dt + \tfrac{1}{2}(x\,dy - y\,dx)$
   on `ℂ × ℝ`, with canonical contact frame $(X_0, Y_0, R_0)$, affine Heisenberg translations, and
   `SL(2, ℝ)` contactomorphisms.
3. **Strict-contact transition normal form & `SL(2, ℝ)` bounds
   (`PaperLib.Contact.strictContact_decomposition_and_cubic_bound`,
   `PaperLib.Contact.sl2_antiholomorphic_bound`, `PaperLib.Contact.sl2SymSqrtEquiv`)**: any local
   strict contactomorphism $\psi$ of $\alpha_{\mathrm{sym}}$ with $\psi(0) = 0$ splits as
   $\psi(w, t) = (g(w), t + h(w))$ with $|h(w)| = O(|w|^3)$ and $\|dh_w\| = O(|w|^2)$ from a
   $C^2$ bound on $g$ alone; explicit `SL(2, ℝ)` symmetric square root and linear antiholomorphic
   deviation bound $|\beta| \le \varepsilon$.
4. **Elementary Euclidean grid packing
   (`PaperLib.Contact.card_finset_le_of_separated_subset_ball`)**: elementary packing bound in
   `EuclideanSpace ℝ (Fin N)` used for greedy coloring of separated nets on compact manifolds.

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414.
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, J. Differential Geom.
  **44** (1996), no. 4, 666–705.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  **109**, Cambridge University Press, 2008, Section 2.5.
-/

public section

noncomputable section

open Filter Function Manifold Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.Contact

/-! ### 1. Boundaryless Giroux-Compatibility Transfer -/

section BoundarylessTransfer

/-- Transfer `Contact.IsGirouxCompatible` along a strict contactomorphism `Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂`
requiring only `[BoundarylessManifold I₂ Y₂]` (not `[I₂.Boundaryless]`). -/
theorem isGirouxCompatible_of_strictContactomorphism_boundaryless
    {E₁ H₁ Y₁ E₂ H₂ Y₂ F H' B : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {I₁ : ModelWithCorners ℝ E₁ H₁}
    {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
    [TopologicalSpace Y₁] [ChartedSpace H₁ Y₁] [IsManifold I₁ ∞ Y₁]
    [TopologicalSpace Y₂] [ChartedSpace H₂ Y₂] [IsManifold I₂ ∞ Y₂] [BoundarylessManifold I₂ Y₂]
    {α₁ : SmoothForm I₁ Y₁ ℝ 1} {α₂ : SmoothForm I₂ Y₂ ℝ 1}
    {i_B : B → Y₁} {π : Y₁ → Circle}
    (hg : _root_.Contact.IsGirouxCompatible J I₁ α₁ i_B π)
    {Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂} (hΦ : Φ.IsStrictContactomorphism α₁ α₂) :
    _root_.Contact.IsGirouxCompatible J I₂ α₂ (Φ ∘ i_B) (π ∘ Φ.symm) := by
  have hrange : Set.range (Φ ∘ i_B) = Φ '' Set.range i_B := Set.range_comp Φ i_B
  have hcompl : (Set.range (Φ ∘ i_B))ᶜ = Φ.symm ⁻¹' (Set.range i_B)ᶜ := by
    ext y₂
    simp only [mem_compl_iff, mem_range, comp_apply, mem_preimage]
    constructor
    · rintro h ⟨b, hb⟩; exact h ⟨b, by rw [hb, Φ.apply_symm_apply]⟩
    · rintro h ⟨b, hb⟩; exact h ⟨b, by rw [← hb, Φ.symm_apply_apply]⟩
  have hdim_eq : Module.finrank ℝ E₁ = Module.finrank ℝ E₂ := by
    obtain ⟨b₀⟩ := hg.isOpenBookDecomposition.nonempty
    exact LinearEquiv.finrank_eq
      (Φ.mfderivToContinuousLinearEquiv (by simp) (i_B b₀)).toLinearEquiv
  have hi_B_md : ContMDiff J I₁ ∞ i_B := hg.isOpenBookDecomposition.contMDiff_binding
  have hcomp_md : ContMDiff J I₂ ∞ (Φ ∘ i_B) := Φ.contMDiff.comp hi_B_md
  have himm : IsImmersion J I₂ ∞ (Φ ∘ i_B) := by
    have hi_inj : ∀ b, Function.Injective (mfderiv J I₁ i_B b) := fun b ↦
      hg.isOpenBookDecomposition.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) b
    obtain ⟨b₀⟩ := hg.isOpenBookDecomposition.nonempty
    have : FiniteDimensional ℝ F :=
      FiniteDimensional.of_injective (mfderiv J I₁ i_B b₀).toLinearMap (hi_inj b₀)
    have : Nontrivial F := by
      set αB := SmoothForm.mpullback i_B hi_B_md α₁
      have hαB : αB.IsContactForm := hg.isContactForm_mpullback_binding
      have hR1 : αB.1 b₀ ![αB.reebVectorField b₀] = 1 :=
        hαB.apply_reebVectorField b₀
      have hRne : αB.reebVectorField b₀ ≠ 0 := by
        intro h0
        rw [h0] at hR1
        have hzero : αB.1 b₀ ![(0 : TangentSpace J b₀)] = 0 :=
          (αB.1 b₀).map_coord_zero (0 : Fin 1) rfl
        linarith
      exact ⟨⟨αB.reebVectorField b₀, 0, hRne⟩⟩
    refine TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun b ↦ ?_
    refine hcomp_md.contMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint
      isOpen_univ (mem_univ b) (by simp) (BoundarylessManifold.isInteriorPoint (I := J))
      (BoundarylessManifold.isInteriorPoint (I := I₂)) ?_
    rw [mfderiv_comp b (Φ.contMDiff.mdifferentiableAt (by simp))
      (hi_B_md.mdifferentiableAt (by simp))]
    have hΦ_inj : Function.Injective (mfderiv I₁ I₂ Φ (i_B b)) := by
      rw [← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) (i_B b)).injective
    exact hΦ_inj.comp (hi_inj b)
  have hemb : IsSmoothEmbedding J I₂ ∞ (Φ ∘ i_B) :=
    ⟨himm, Φ.toHomeomorph.isEmbedding.comp hg.isOpenBookDecomposition.isSmoothEmbedding.isEmbedding⟩
  have hclosed : IsClosed (Set.range (Φ ∘ i_B)) := by
    rw [hrange]
    exact Φ.toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp
      hg.isOpenBookDecomposition.isClosed_range
  have hπ_md : ContMDiffOn I₂ (𝓡 1) ∞ (π ∘ Φ.symm) (Set.range (Φ ∘ i_B))ᶜ := by
    rw [hcompl]
    exact hg.isOpenBookDecomposition.contMDiffOn_pageProj.comp
      Φ.symm.contMDiff.contMDiffOn fun _ hy ↦ hy
  have hπ_sub : ∀ y₂ ∉ Set.range (Φ ∘ i_B), Surjective (mfderiv I₂ (𝓡 1) (π ∘ Φ.symm) y₂) := by
    intro y₂ hy₂
    have hy₁ : Φ.symm y₂ ∉ Set.range i_B := by
      rintro ⟨b, hb⟩; exact hy₂ ⟨b, by dsimp; rw [hb, Φ.apply_symm_apply]⟩
    have hmd_π : MDifferentiableAt I₁ (𝓡 1) π (Φ.symm y₂) :=
      (hg.isOpenBookDecomposition.contMDiffOn_pageProj.contMDiffAt
        (hg.isOpenBookDecomposition.isClosed_range.isOpen_compl.mem_nhds hy₁)).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp y₂ hmd_π (Φ.symm.contMDiff.mdifferentiableAt (by simp))]
    have hsurj_symm : Surjective (mfderiv I₂ I₁ Φ.symm y₂) := by
      rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) y₂).surjective
    exact (hg.isOpenBookDecomposition.surjective_mfderiv_pageProj hy₁).comp hsurj_symm
  let transCollar := fun (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I₁ (B × ℂ) Y₁ ∞) ↦
    ({ toFun := Φ ∘ ψ
       invFun := ψ.toPartialEquiv.symm ∘ Φ.symm
       source := ψ.source
       target := Φ.symm ⁻¹' ψ.target
       map_source' := fun x hx ↦ by
         change Φ.symm (Φ (ψ x)) ∈ ψ.target
         rw [Φ.symm_apply_apply]; exact ψ.toPartialEquiv.map_source hx
       map_target' := fun _ hy ↦ ψ.toPartialEquiv.map_target hy
       left_inv' := fun x hx ↦ by
         change ψ.toPartialEquiv.symm (Φ.symm (Φ (ψ x))) = x
         rw [Φ.symm_apply_apply]; exact ψ.toPartialEquiv.left_inv hx
       right_inv' := fun _ hy ↦ by
         dsimp; rw [ψ.toPartialEquiv.right_inv hy, Φ.apply_symm_apply]
       open_source := ψ.open_source
       open_target := ψ.open_target.preimage Φ.symm.continuous
       contMDiffOn_toFun := Φ.contMDiff.comp_contMDiffOn ψ.contMDiffOn
       contMDiffOn_invFun :=
         ψ.contMDiffOn_invFun.comp Φ.symm.contMDiff.contMDiffOn fun _ hy ↦ hy } :
      PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I₂ (B × ℂ) Y₂ ∞)
  obtain ⟨r, ψ, ⟨hr, hsrc, hzero, hrad⟩, hpos_d⟩ := hg.exists_collar_mextDeriv_pos
  have hψ' : _root_.Contact.IsOpenBookCollar J I₂ (Φ ∘ i_B) (π ∘ Φ.symm) r (transCollar ψ) := by
    refine ⟨hr, hsrc, fun b ↦ ?_, fun b w hw hw0 ↦ ?_⟩
    · change Φ (ψ (b, 0)) = Φ (i_B b); rw [hzero b]
    · change (π (Φ.symm (Φ (ψ (b, w)))) : ℂ) = w / ‖w‖
      rw [Φ.symm_apply_apply]; exact hrad b w hw hw0
  have hob₂ : _root_.Contact.IsOpenBookDecomposition J I₂ (Φ ∘ i_B) (π ∘ Φ.symm) :=
    ⟨hemb, hg.isOpenBookDecomposition.nonempty, hg.isOpenBookDecomposition.compactSpace, hclosed,
      by rw [← hdim_eq]; exact hg.isOpenBookDecomposition.finrank_add_two, hπ_md, hπ_sub,
      ⟨r, transCollar ψ, hψ'⟩⟩
  have hα₂ : α₂.IsContactForm := hΦ.isContactomorphism.isContactForm_iff.mp hg.isContactForm
  have hpull_eq : SmoothForm.mpullback Φ Φ.contMDiff α₂ = α₁ :=
    Diffeomorph.isStrictContactomorphism_def.mp hΦ
  refine ⟨hob₂, hα₂, ?_, ?_, ?_⟩
  · refine ⟨hcomp_md, ?_⟩
    have hcomp : SmoothForm.mpullback (Φ ∘ i_B) hcomp_md α₂ =
        SmoothForm.mpullback i_B hi_B_md α₁ := by
      ext b v
      rw [← hpull_eq]
      simp [mfderiv_comp b (Φ.contMDiff.mdifferentiableAt (by simp))
        (hi_B_md.mdifferentiableAt (by simp))]
    rw [hcomp]
    exact hg.isContactForm_mpullback_binding
  · intro y₂ hy₂
    have hy₁ : Φ.symm y₂ ∉ Set.range i_B := by
      rintro ⟨b, hb⟩; exact hy₂ ⟨b, by dsimp; rw [hb, Φ.apply_symm_apply]⟩
    have hmd_π : MDifferentiableAt I₁ (𝓡 1) π (Φ.symm y₂) :=
      (hg.isOpenBookDecomposition.contMDiffOn_pageProj.contMDiffAt
        (hg.isOpenBookDecomposition.isClosed_range.isOpen_compl.mem_nhds hy₁)).mdifferentiableAt
        (by simp)
    have hreeb : mfderiv I₂ I₁ Φ.symm y₂ (α₂.reebVectorField y₂) =
        α₁.reebVectorField (Φ.symm y₂) :=
      hΦ.symm.mfderiv_reebVectorField hg.isContactForm y₂
    rw [mfderiv_comp y₂ hmd_π (Φ.symm.contMDiff.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hreeb]
    exact hg.circleAngularForm_mfderiv_reebVectorField_pos hy₁
  · refine ⟨r, transCollar ψ, hψ', fun b ↦ ?_⟩
    have hb0 : (b, (0 : ℂ)) ∈ ψ.source := hsrc ⟨mem_univ b, mem_ball_self hr⟩
    have hmd_ψ : MDifferentiableAt (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) :=
      ψ.mdifferentiableAt (by simp) hb0
    have hmd_Φ : MDifferentiableAt I₁ I₂ Φ (ψ (b, 0)) := Φ.contMDiff.mdifferentiableAt (by simp)
    have hdα : TauCeti.mpullback I₁ I₂ Φ (mextDeriv α₂.1) = mextDeriv α₁.1 := by
      have hsm : IsSmoothBundleForm I₂ ℝ (Bundle.Trivial Y₂ ℝ) 1 α₂.1 :=
        (isSmoothBundleForm_def 1 _).mpr (α₂.contMDiff.of_le (by simp))
      rw [mpullback_mextDeriv (Φ.contMDiff.of_le (by simp)) hsm,
        ← SmoothForm.coe_mpullback _ Φ.contMDiff, hpull_eq]
    let u₁ : TangentSpace (J.prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)) := ((0 : TangentSpace J b), (1 : ℂ))
    let u₂ : TangentSpace (J.prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)) := ((0 : TangentSpace J b), Complex.I)
    have hpos_b := hpos_d b
    have hgoal : ∀ y₁ (hy₁ : ψ (b, (0 : ℂ)) = y₁), y₁ = i_B b →
        0 < mextDeriv α₂.1 (Φ y₁)
          ![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ (transCollar ψ) (b, 0) u₁,
            mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ (transCollar ψ) (b, 0) u₂] := by
      rintro _ rfl hbi
      have h1 : mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ (transCollar ψ) (b, 0) u₁ =
          mfderiv I₁ I₂ Φ (ψ (b, 0)) (mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₁) :=
        mfderiv_comp_apply (b, (0 : ℂ)) hmd_Φ hmd_ψ u₁
      have h2 : mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ (transCollar ψ) (b, 0) u₂ =
          mfderiv I₁ I₂ Φ (ψ (b, 0)) (mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₂) :=
        mfderiv_comp_apply (b, (0 : ℂ)) hmd_Φ hmd_ψ u₂
      have hev :
          (![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ (transCollar ψ) (b, 0) u₁,
             mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ (transCollar ψ) (b, 0) u₂] :
            Fin 2 → TangentSpace I₂ (Φ (ψ (b, 0)))) =
          (fun i : Fin 2 ↦ mfderiv I₁ I₂ Φ (ψ (b, 0))
            (![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₁,
               mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₂] i)) := by
        funext i; fin_cases i
        · exact h1
        · exact h2
      rw [hev]
      have hpb := congrFun hdα (ψ (b, 0))
      have hpb_ev := congrArg (fun η ↦ η
        ![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₁,
          mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₂]) hpb
      rw [TauCeti.mpullback_apply] at hpb_ev
      rw [hpb_ev, hbi]
      exact hpos_b
    exact hgoal (i_B b) (hzero b) rfl

end BoundarylessTransfer

/-! ### 2. Symmetric Darboux Model on `ℂ × ℝ` -/

section SymDarbouxModel

/-- The standard symplectic area bilinear form `ω(u, v) = u.re * v.im - u.im * v.re` on `ℂ`. -/
@[expose] def cpxOmega (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

theorem cpxOmega_def (u v : ℂ) : cpxOmega u v = u.re * v.im - u.im * v.re := rfl

@[simp] theorem cpxOmega_self (u : ℂ) : cpxOmega u u = 0 := by
  simp [cpxOmega, mul_comm]

theorem cpxOmega_antisymm (u v : ℂ) : cpxOmega u v = -cpxOmega v u := by
  simp [cpxOmega]; ring

theorem cpxOmega_add_left (u₁ u₂ v : ℂ) :
    cpxOmega (u₁ + u₂) v = cpxOmega u₁ v + cpxOmega u₂ v := by
  simp [cpxOmega]; ring

theorem cpxOmega_add_right (u v₁ v₂ : ℂ) :
    cpxOmega u (v₁ + v₂) = cpxOmega u v₁ + cpxOmega u v₂ := by
  simp [cpxOmega]; ring

theorem cpxOmega_smul_left (c : ℝ) (u v : ℂ) :
    cpxOmega (c • u) v = c * cpxOmega u v := by
  simp [cpxOmega]; ring

theorem cpxOmega_smul_right (c : ℝ) (u v : ℂ) :
    cpxOmega u (c • v) = c * cpxOmega u v := by
  simp [cpxOmega]; ring

theorem abs_cpxOmega_le (u v : ℂ) : |cpxOmega u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  have h1 : |u.re * v.im| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm u) (Complex.abs_im_le_norm v) (abs_nonneg _)
      (norm_nonneg _)
  have h2 : |u.im * v.re| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_im_le_norm u) (Complex.abs_re_le_norm v) (abs_nonneg _)
      (norm_nonneg _)
  calc |cpxOmega u v| = |u.re * v.im - u.im * v.re| := rfl
    _ ≤ |u.re * v.im| + |u.im * v.re| := abs_sub _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add h1 h2
    _ = 2 * ‖u‖ * ‖v‖ := by ring

/-- The diffeomorphism `(w, t) ↦ (w.re, w.im, t + (1/2) * w.re * w.im)` from `ℂ × ℝ` to
`ℝ¹ × ℝ¹ × ℝ` pulling back `innerProductContactForm` (`dz - p dq`) to `symDarbouxForm`
(`dt + (1/2)(x dy - y dx)`). -/
def symToInner :
    Diffeomorph 𝓘(ℝ, ℂ × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
      (ℂ × ℝ) (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) ∞ where
  toFun p :=
    (WithLp.toLp 2 ![p.1.re], WithLp.toLp 2 ![p.1.im], p.2 + (1 / 2 : ℝ) * p.1.re * p.1.im)
  invFun q :=
    (⟨q.1 0, q.2.1 0⟩, q.2.2 - (1 / 2 : ℝ) * q.1 0 * q.2.1 0)
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, t⟩
    ext <;> simp
  right_inv q := by
    rcases q with ⟨q₁, q₂, z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; fin_cases i; rfl
    · ext i; fin_cases i; rfl
    · simp
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    have hre : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ p.1.re) :=
      Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ p.1.im) :=
      Complex.imCLM.contDiff.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ WithLp.toLp 2 ![p.1.re]) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i ↦ by fin_cases i; exact hre)
    have h2 : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ WithLp.toLp 2 ![p.1.im]) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i ↦ by fin_cases i; exact him)
    have h3 : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ p.2 + (1 / 2 : ℝ) * p.1.re * p.1.im) :=
      contDiff_snd.add ((contDiff_const.mul hre).mul him)
    exact h1.prodMk (h2.prodMk h3)
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    have hq1 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
    have hq2 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.2.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hz : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.2.2) :=
      contDiff_snd.comp contDiff_snd
    have hw : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
          (⟨q.1 0, q.2.1 0⟩ : ℂ)) :=
      (Complex.equivRealProdCLM.symm.contDiff).comp (hq1.prodMk hq2)
    exact hw.prodMk (hz.sub ((contDiff_const.mul hq1).mul hq2))

/-- The **symmetric Darboux contact one-form** `α_sym = dt + (1/2)(x dy - y dx)` on `ℂ × ℝ`,
defined as the pullback of `TauCeti.innerProductContactForm` along `symToInner`. -/
def symDarbouxForm : SmoothForm 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ℝ 1 :=
  SmoothForm.mpullback symToInner symToInner.contMDiff
    (innerProductContactForm (EuclideanSpace ℝ (Fin 1)))

private theorem mfderiv_modelSpace_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (p v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p v = fderiv ℝ f p v := by
  rw [mfderiv_eq_fderiv]; rfl

private theorem hasFDerivAt_symToInner (p : ℂ × ℝ) :
    HasFDerivAt (symToInner : ℂ × ℝ → _)
      (((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦
            Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))).prod
        (((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦
            Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))).prod
          (ContinuousLinearMap.snd ℝ ℂ ℝ +
            (((1 / 2 : ℝ) * p.1.im) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
            ((1 / 2 : ℝ) * p.1.re) •
              (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)))))) p := by
  have hre : HasFDerivAt (fun q : ℂ × ℝ ↦ q.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have him : HasFDerivAt (fun q : ℂ × ℝ ↦ q.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℂ × ℝ ↦ WithLp.toLp 2 ![q.1.re])
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))) p := by
    refine ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p ?_)
    exact hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hre
  have h2 : HasFDerivAt (fun q : ℂ × ℝ ↦ WithLp.toLp 2 ![q.1.im])
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))) p := by
    refine ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p ?_)
    exact hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exact him
  have hmul : HasFDerivAt (fun q : ℂ × ℝ ↦ (1 / 2 : ℝ) * q.1.re * q.1.im)
      (((1 / 2 : ℝ) * p.1.im) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
        ((1 / 2 : ℝ) * p.1.re) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))) p := by
    have hmul' := (hre.const_mul (1 / 2 : ℝ)).mul him
    refine hmul'.congr_fderiv ?_
    ext v
    · simp; ring
    · simp
  have h3 : HasFDerivAt (fun q : ℂ × ℝ ↦ q.2 + (1 / 2 : ℝ) * q.1.re * q.1.im)
      (ContinuousLinearMap.snd ℝ ℂ ℝ +
        (((1 / 2 : ℝ) * p.1.im) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
        ((1 / 2 : ℝ) * p.1.re) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)))) p :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.add hmul
  exact h1.prodMk (h2.prodMk h3)

/-- Explicit formula for `symDarbouxForm`:
`α_sym(w, t)(u, s) = s + (1/2)(w.re * u.im - w.im * u.re)`. -/
theorem symDarbouxForm_apply (p v : ℂ × ℝ) :
    symDarbouxForm.1 p ![v] = v.2 + (1 / 2 : ℝ) * cpxOmega p.1 v.1 := by
  have hpb := SmoothForm.mpullback_apply_one (f := symToInner) symToInner.contMDiff
    (innerProductContactForm (EuclideanSpace ℝ (Fin 1))) p v
  change (SmoothForm.mpullback symToInner symToInner.contMDiff
    (innerProductContactForm (EuclideanSpace ℝ (Fin 1)))).1 p ![v] = _
  rw [hpb]
  trans (innerProductContactForm (EuclideanSpace ℝ (Fin 1))).1 (symToInner p)
    ![fderiv ℝ (symToInner : ℂ × ℝ → _) p v]
  · congr 1; funext i; fin_cases i
    exact mfderiv_modelSpace_apply (symToInner : ℂ × ℝ → _) p v
  refine (innerProductContactForm_apply (EuclideanSpace ℝ (Fin 1)) (symToInner p)
    (fderiv ℝ (symToInner : ℂ × ℝ → _) p v)).trans ?_
  rw [(hasFDerivAt_symToInner p).fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial, cpxOmega]
  have h21 : (symToInner p).2.1.ofLp 0 = p.1.im := rfl
  rw [h21]
  simp [EuclideanSpace.equiv]
  ring

/-- `symDarbouxForm` is a contact form on `ℂ × ℝ`. -/
theorem isContactForm_symDarbouxForm : symDarbouxForm.IsContactForm :=
  ((Diffeomorph.isStrictContactomorphism_def.mpr rfl :
    symToInner.IsStrictContactomorphism symDarbouxForm
      (innerProductContactForm (EuclideanSpace ℝ (Fin 1)))).isContactomorphism.isContactForm_iff)
    |>.mpr (isContactForm_innerProductContactForm _)

/-- Explicit exterior derivative of `symDarbouxForm`: `dα_sym(v₁, v₂) = cpxOmega v₁.1 v₂.1`. -/
theorem mextDeriv_symDarbouxForm_apply (p v₁ v₂ : ℂ × ℝ) :
    mextDeriv symDarbouxForm.1 p ![v₁, v₂] = cpxOmega v₁.1 v₂.1 := by
  have hsm : IsSmoothBundleForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) ℝ
      (Bundle.Trivial _ ℝ) 1 (innerProductContactForm (EuclideanSpace ℝ (Fin 1))).1 :=
    (isSmoothBundleForm_def 1 _).mpr
      ((innerProductContactForm (EuclideanSpace ℝ (Fin 1))).contMDiff.of_le (by simp))
  have hpb : TauCeti.mpullback 𝓘(ℝ, ℂ × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
      symToInner (mextDeriv (innerProductContactForm (EuclideanSpace ℝ (Fin 1))).1) =
      mextDeriv symDarbouxForm.1 := by
    rw [mpullback_mextDeriv (symToInner.contMDiff.of_le (by simp)) hsm,
      ← SmoothForm.coe_mpullback _ symToInner.contMDiff]
    rfl
  rw [← hpb]
  have hev := TauCeti.mpullback_apply (I := 𝓘(ℝ, ℂ × ℝ))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ))
    (f := symToInner) (mextDeriv (innerProductContactForm (EuclideanSpace ℝ (Fin 1))).1) p
    (![v₁, v₂] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℝ) p)
  change TauCeti.mpullback 𝓘(ℝ, ℂ × ℝ)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
    symToInner (mextDeriv (innerProductContactForm (EuclideanSpace ℝ (Fin 1))).1) p
    (![v₁, v₂] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℝ) p) = _
  rw [hev]
  trans mextDeriv (innerProductContactForm (EuclideanSpace ℝ (Fin 1))).1 (symToInner p)
    ![fderiv ℝ (symToInner : ℂ × ℝ → _) p v₁, fderiv ℝ (symToInner : ℂ × ℝ → _) p v₂]
  · congr 1; funext i; fin_cases i
    · exact mfderiv_modelSpace_apply (symToInner : ℂ × ℝ → _) p v₁
    · exact mfderiv_modelSpace_apply (symToInner : ℂ × ℝ → _) p v₂
  refine (mextDeriv_innerProductContactForm_apply (EuclideanSpace ℝ (Fin 1)) (symToInner p)
    (fderiv ℝ (symToInner : ℂ × ℝ → _) p v₁) (fderiv ℝ (symToInner : ℂ × ℝ → _) p v₂)).trans ?_
  rw [stdSymplecticForm_apply, (hasFDerivAt_symToInner p).fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial, cpxOmega]
  simp [EuclideanSpace.equiv]
  ring

/-- Canonical contact frame vector `X_0(w, t) = (1, w.im / 2)`. -/
@[expose] def symX (p : ℂ × ℝ) : ℂ × ℝ := (1, p.1.im / 2)

theorem symX_def (p : ℂ × ℝ) : symX p = (1, p.1.im / 2) := rfl

/-- Canonical contact frame vector `Y_0(w, t) = (I, -w.re / 2)`. -/
@[expose] def symY (p : ℂ × ℝ) : ℂ × ℝ := (Complex.I, -p.1.re / 2)

theorem symY_def (p : ℂ × ℝ) : symY p = (Complex.I, -p.1.re / 2) := rfl

/-- Canonical Reeb vector `R_0 = (0, 1)`. -/
@[expose] def symR : ℂ × ℝ := (0, 1)

theorem symR_def : symR = (0, 1) := rfl

/-- Horizontal lift `u ↦ (u, -(1/2) ω(w, u))` into `ker(α_sym)` at `(w, t)`. -/
@[expose] def horizLift (w u : ℂ) : ℂ × ℝ := (u, -(1 / 2 : ℝ) * cpxOmega w u)

theorem horizLift_one (p : ℂ × ℝ) : horizLift p.1 1 = symX p := by
  ext <;> simp [horizLift, symX, cpxOmega]; ring

theorem horizLift_I (p : ℂ × ℝ) : horizLift p.1 Complex.I = symY p := by
  ext <;> simp [horizLift, symY, cpxOmega]; ring

theorem symDarbouxForm_horizLift (p : ℂ × ℝ) (u : ℂ) :
    symDarbouxForm.1 p ![horizLift p.1 u] = 0 := by
  rw [symDarbouxForm_apply]
  simp [horizLift]

theorem symDarbouxForm_symX (p : ℂ × ℝ) : symDarbouxForm.1 p ![symX p] = 0 := by
  rw [← horizLift_one]; exact symDarbouxForm_horizLift p 1

theorem symDarbouxForm_symY (p : ℂ × ℝ) : symDarbouxForm.1 p ![symY p] = 0 := by
  rw [← horizLift_I]; exact symDarbouxForm_horizLift p Complex.I

theorem symDarbouxForm_symR (p : ℂ × ℝ) : symDarbouxForm.1 p ![symR] = 1 := by
  rw [symDarbouxForm_apply]
  simp [symR, cpxOmega]

theorem mextDeriv_symDarbouxForm_symX_symY (p : ℂ × ℝ) :
    mextDeriv symDarbouxForm.1 p ![symX p, symY p] = 1 := by
  rw [mextDeriv_symDarbouxForm_apply]
  simp [symX, symY, cpxOmega]

/-- Heisenberg left-translation `(w, t) ↦ (w + w₀, t + t₀ - (1/2) ω(w₀, w))`, an affine-linear
strict contactomorphism of `symDarbouxForm` mapping `0 ↦ p₀`. -/
def heisenbergTranslate (p₀ : ℂ × ℝ) :
    Diffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ where
  toFun p := (p.1 + p₀.1, p.2 + p₀.2 - (1 / 2 : ℝ) * cpxOmega p₀.1 p.1)
  invFun p := (p.1 - p₀.1, p.2 - p₀.2 + (1 / 2 : ℝ) * cpxOmega p₀.1 p.1)
  left_inv p := by
    refine Prod.ext (by simp) ?_
    dsimp [cpxOmega]; ring
  right_inv p := by
    refine Prod.ext (by simp) ?_
    dsimp [cpxOmega]; ring
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    have hre : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ p.1.re) :=
      Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ p.1.im) :=
      Complex.imCLM.contDiff.comp contDiff_fst
    exact (contDiff_fst.add contDiff_const).prodMk
      ((contDiff_snd.add contDiff_const).sub
        (contDiff_const.mul ((contDiff_const.mul him).sub (contDiff_const.mul hre))))
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    have hre : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ p.1.re) :=
      Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ p.1.im) :=
      Complex.imCLM.contDiff.comp contDiff_fst
    exact (contDiff_fst.sub contDiff_const).prodMk
      ((contDiff_snd.sub contDiff_const).add
        (contDiff_const.mul ((contDiff_const.mul him).sub (contDiff_const.mul hre))))

theorem heisenbergTranslate_apply (p₀ p : ℂ × ℝ) :
    heisenbergTranslate p₀ p = (p.1 + p₀.1, p.2 + p₀.2 - (1 / 2 : ℝ) * cpxOmega p₀.1 p.1) := by
  rfl

theorem heisenbergTranslate_symm_apply (p₀ p : ℂ × ℝ) :
    (heisenbergTranslate p₀).symm p =
      (p.1 - p₀.1, p.2 - p₀.2 + (1 / 2 : ℝ) * cpxOmega p₀.1 p.1) := by
  rfl

/-- The constant linear part of `heisenbergTranslate p₀`. -/
def heisenbergLin (w₀ : ℂ) : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℂ ℝ -
      ((1 / 2 : ℝ) * w₀.re) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
      ((1 / 2 : ℝ) * w₀.im) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)))

theorem heisenbergLin_apply (w₀ : ℂ) (v : ℂ × ℝ) :
    heisenbergLin w₀ v = (v.1, v.2 - (1 / 2 : ℝ) * cpxOmega w₀ v.1) := by
  refine Prod.ext rfl ?_
  simp only [heisenbergLin, ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.imCLM_apply, cpxOmega]
  ring

theorem hasFDerivAt_heisenbergTranslate (p₀ p : ℂ × ℝ) :
    HasFDerivAt (heisenbergTranslate p₀ : ℂ × ℝ → ℂ × ℝ) (heisenbergLin p₀.1) p := by
  have heq : (heisenbergTranslate p₀ : ℂ × ℝ → ℂ × ℝ) =
      fun q ↦ heisenbergLin p₀.1 q + p₀ := by
    funext q
    rw [heisenbergTranslate_apply, heisenbergLin_apply]
    refine Prod.ext rfl ?_
    dsimp; ring
  rw [heq]
  exact (heisenbergLin p₀.1).hasFDerivAt.add_const p₀

theorem hasFDerivAt_heisenbergTranslate_symm (p₀ p : ℂ × ℝ) :
    HasFDerivAt ((heisenbergTranslate p₀).symm : ℂ × ℝ → ℂ × ℝ) (heisenbergLin (-p₀.1)) p := by
  have heq : ((heisenbergTranslate p₀).symm : ℂ × ℝ → ℂ × ℝ) =
      fun q ↦ heisenbergLin (-p₀.1) q + (-p₀) := by
    funext q
    rw [heisenbergTranslate_symm_apply, heisenbergLin_apply]
    refine Prod.ext (by dsimp; ring) ?_
    dsimp [cpxOmega]; ring
  rw [heq]
  exact (heisenbergLin (-p₀.1)).hasFDerivAt.add_const (-p₀)

theorem heisenbergTranslate_symm_self (p₀ : ℂ × ℝ) :
    (heisenbergTranslate p₀).symm p₀ = 0 := by
  rw [heisenbergTranslate_symm_apply]
  refine Prod.ext (sub_self _) ?_
  simp [cpxOmega_self]

theorem isStrictContactomorphism_heisenbergTranslate (p₀ : ℂ × ℝ) :
    (heisenbergTranslate p₀).IsStrictContactomorphism symDarbouxForm symDarbouxForm := by
  rw [Diffeomorph.isStrictContactomorphism_def]
  ext p w
  obtain ⟨v, rfl⟩ : ∃ v : ℂ × ℝ, w = ![v] := ⟨w 0, funext fun i ↦ by fin_cases i; rfl⟩
  have hpb := SmoothForm.mpullback_apply_one (f := heisenbergTranslate p₀)
    (heisenbergTranslate p₀).contMDiff symDarbouxForm p v
  change (SmoothForm.mpullback (heisenbergTranslate p₀)
    (heisenbergTranslate p₀).contMDiff symDarbouxForm).1 p ![v] = _
  rw [hpb]
  trans symDarbouxForm.1 (heisenbergTranslate p₀ p)
    ![fderiv ℝ (heisenbergTranslate p₀ : ℂ × ℝ → ℂ × ℝ) p v]
  · congr 1; funext i; fin_cases i
    exact mfderiv_modelSpace_apply (heisenbergTranslate p₀ : ℂ × ℝ → ℂ × ℝ) p v
  refine Eq.trans ?_ (symDarbouxForm_apply p v).symm
  rw [symDarbouxForm_apply, (hasFDerivAt_heisenbergTranslate p₀ p).fderiv, heisenbergLin_apply,
    heisenbergTranslate_apply]
  dsimp [cpxOmega]
  ring

/-- `SL(2, ℝ)` contactomorphism `(w, t) ↦ (A w, t)` for any `A : ℂ ≃L[ℝ] ℂ` preserving
`cpxOmega`. -/
def sl2ContactMap (A : ℂ ≃L[ℝ] ℂ) :
    Diffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ where
  toFun p := (A p.1, p.2)
  invFun p := (A.symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact (A.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk contDiff_snd
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact (A.symm.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk contDiff_snd

theorem sl2ContactMap_apply (A : ℂ ≃L[ℝ] ℂ) (p : ℂ × ℝ) :
    sl2ContactMap A p = (A p.1, p.2) := by
  rfl

theorem sl2ContactMap_symm_apply (A : ℂ ≃L[ℝ] ℂ) (p : ℂ × ℝ) :
    (sl2ContactMap A).symm p = (A.symm p.1, p.2) := by
  rfl

theorem hasFDerivAt_sl2ContactMap (A : ℂ ≃L[ℝ] ℂ) (p : ℂ × ℝ) :
    HasFDerivAt (sl2ContactMap A : ℂ × ℝ → ℂ × ℝ)
      (A.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)) p :=
  (A.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt

theorem isStrictContactomorphism_sl2ContactMap {A : ℂ ≃L[ℝ] ℂ}
    (hA : ∀ u v : ℂ, cpxOmega (A u) (A v) = cpxOmega u v) :
    (sl2ContactMap A).IsStrictContactomorphism symDarbouxForm symDarbouxForm := by
  rw [Diffeomorph.isStrictContactomorphism_def]
  ext p w
  obtain ⟨v, rfl⟩ : ∃ v : ℂ × ℝ, w = ![v] := ⟨w 0, funext fun i ↦ by fin_cases i; rfl⟩
  have hpb := SmoothForm.mpullback_apply_one (f := sl2ContactMap A)
    (sl2ContactMap A).contMDiff symDarbouxForm p v
  change (SmoothForm.mpullback (sl2ContactMap A) (sl2ContactMap A).contMDiff symDarbouxForm).1 p
    ![v] = _
  rw [hpb]
  trans symDarbouxForm.1 (sl2ContactMap A p)
    ![fderiv ℝ (sl2ContactMap A : ℂ × ℝ → ℂ × ℝ) p v]
  · congr 1; funext i; fin_cases i
    exact mfderiv_modelSpace_apply (sl2ContactMap A : ℂ × ℝ → ℂ × ℝ) p v
  refine Eq.trans ?_ (symDarbouxForm_apply p v).symm
  rw [symDarbouxForm_apply, (hasFDerivAt_sl2ContactMap A p).fderiv, sl2ContactMap_apply]
  simp [hA]

/-- Existence of a strict symmetric Darboux chart centered at any point of a 3-dimensional
contact manifold with `[I.Boundaryless]`. -/
theorem exists_strictSymDarbouxChart
    {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) (hdim : Module.finrank ℝ E = 3) (x₀ : Y) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
        symDarbouxForm.1 (chart x) ![mfderiv I 𝓘(ℝ, ℂ × ℝ) chart x v] = α.1 x ![v] := by
  obtain ⟨c0, hsrc0, h0, hpb0⟩ := hα.exists_strictDarbouxChart_of_finrank_eq (n := 1) hdim x₀
  let chart := c0.trans symToInner.symm.toPartialDiffeomorph
  have hchart_src : chart.source = c0.source := by
    ext y
    simp [chart, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]
  have hchart_coe : (chart : Y → ℂ × ℝ) = symToInner.symm ∘ c0 := by
    funext y
    simp [chart, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]
  have hsrc : x₀ ∈ chart.source := hchart_src.symm ▸ hsrc0
  have hzero : chart x₀ = 0 := by
    rw [congrFun hchart_coe x₀, comp_apply, h0]
    have hinv0 : symToInner (0 : ℂ × ℝ) = 0 := by
      change (WithLp.toLp 2 ![(0 : ℂ).re], WithLp.toLp 2 ![(0 : ℂ).im],
        (0 : ℝ) + (1 / 2 : ℝ) * (0 : ℂ).re * (0 : ℂ).im) = 0
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext i; fin_cases i; simp
      · ext i; fin_cases i; simp
      · simp
    rw [← hinv0, symToInner.symm_apply_apply]
  refine ⟨chart, hsrc, hzero, fun x hx v ↦ ?_⟩
  have hx0 : x ∈ c0.source := hchart_src ▸ hx
  have hmd_c0 : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) c0 x :=
    c0.mdifferentiableAt (by simp) hx0
  have hmd_inv : MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) 𝓘(ℝ, ℂ × ℝ)
      symToInner.symm (c0 x) :=
    symToInner.symm.contMDiff.mdifferentiableAt (by simp)
  have hmd_fwd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
      symToInner (symToInner.symm (c0 x)) :=
    symToInner.contMDiff.mdifferentiableAt (by simp)
  have hcomp1 : mfderiv I 𝓘(ℝ, ℂ × ℝ) chart x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) 𝓘(ℝ, ℂ × ℝ)
        symToInner.symm (c0 x)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) c0 x v) := by
    rw [hchart_coe]
    exact mfderiv_comp_apply x hmd_inv hmd_c0 v
  have hcomp2 : mfderiv 𝓘(ℝ, ℂ × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) symToInner (chart x)
      (mfderiv I 𝓘(ℝ, ℂ × ℝ) chart x v) =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) c0 x v := by
    rw [hcomp1, congrFun hchart_coe x, comp_apply]
    have hcomp_id := mfderiv_comp (c0 x) hmd_fwd hmd_inv
    have hid : (symToInner ∘ symToInner.symm) = id := funext fun q ↦ symToInner.apply_symm_apply q
    rw [hid, mfderiv_id] at hcomp_id
    exact (congrArg (fun L ↦ L (mfderiv I _ c0 x v)) hcomp_id).symm
  have hpb := SmoothForm.mpullback_apply_one (f := symToInner) symToInner.contMDiff
    (innerProductContactForm (EuclideanSpace ℝ (Fin 1))) (chart x)
    (mfderiv I 𝓘(ℝ, ℂ × ℝ) chart x v)
  rw [symDarbouxForm, hpb, hcomp2]
  have hsym : symToInner (chart x) = c0 x := by
    rw [congrFun hchart_coe x, comp_apply]
    exact symToInner.apply_symm_apply (c0 x)
  rw [hsym, ← mvfderiv_apply_eq_mfderiv_apply]
  exact hpb0 x hx0 v

end SymDarbouxModel

/-! ### 3. Strict-Contact Transition Normal Form and `SL(2, ℝ)` Bounds -/

section StrictContactNormalForm

/-- If `ψ : ℂ × ℝ → ℂ × ℝ` is a `C²` local strict contactomorphism of `symDarbouxForm` on
`Metric.ball 0 r` with `ψ 0 = 0` and surjective differentials, then `ψ` preserves the Reeb field
`(0, 1)` identically, decomposes as `ψ (w, t) = (g w, t + h w)` with `g w = (ψ (w, 0)).1`,
`h w = (ψ (w, 0)).2`, `A = fderiv ℝ g 0` preserving `cpxOmega`, and a `C²` bound `‖D²g‖ ≤ M₂`
yields quadratic/cubic bounds `‖fderiv ℝ h w‖ ≤ C_h * ‖w‖ ^ 2` and `|h w| ≤ C_h * ‖w‖ ^ 3`. -/
theorem strictContact_decomposition_and_cubic_bound
    {r M₂ : ℝ} (hr : 0 < r) (hM₂ : 0 ≤ M₂)
    {ψ : ℂ × ℝ → ℂ × ℝ}
    (hψ_cd : ContDiffOn ℝ 2 ψ (Metric.ball 0 r))
    (hψ0 : ψ 0 = 0)
    (hψ_surj : ∀ p ∈ Metric.ball (0 : ℂ × ℝ) r, Function.Surjective (fderiv ℝ ψ p))
    (hψ_pb : ∀ p ∈ Metric.ball (0 : ℂ × ℝ) r, ∀ v : ℂ × ℝ,
      symDarbouxForm.1 (ψ p) ![fderiv ℝ ψ p v] = symDarbouxForm.1 p ![v])
    (hD2g : ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun u : ℂ ↦ (ψ (u, 0)).1) z) w‖ ≤ M₂) :
    let g : ℂ → ℂ := fun w ↦ (ψ (w, 0)).1
    let h : ℂ → ℝ := fun w ↦ (ψ (w, 0)).2
    let A : ℂ →L[ℝ] ℂ := fderiv ℝ g 0
    (∀ p ∈ Metric.ball (0 : ℂ × ℝ) r, ψ p = (g p.1, p.2 + h p.1)) ∧
    g 0 = 0 ∧ h 0 = 0 ∧
    (∀ u v : ℂ, cpxOmega (A u) (A v) = cpxOmega u v) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) r, ‖fderiv ℝ g w - A‖ ≤ M₂ * ‖w‖) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) r, ‖g w - A w‖ ≤ M₂ * ‖w‖ ^ 2) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖fderiv ℝ h w‖ ≤ (2 * ‖A‖ + M₂ * r) * M₂ * ‖w‖ ^ 2) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) r,
      |h w| ≤ (2 * ‖A‖ + M₂ * r) * M₂ * ‖w‖ ^ 3) := by
  intro g h A
  have hopen : IsOpen (Metric.ball (0 : ℂ × ℝ) r) := Metric.isOpen_ball
  -- Step 1: `ψ^* dα_sym = dα_sym` on `ball 0 r`.
  have hd_pb : ∀ p ∈ Metric.ball (0 : ℂ × ℝ) r, ∀ u v : ℂ × ℝ,
      cpxOmega (fderiv ℝ ψ p u).1 (fderiv ℝ ψ p v).1 = cpxOmega u.1 v.1 := by
    intro p hp u v
    have hψ_at : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) 2 ψ p :=
      (hψ_cd.contDiffAt (hopen.mem_nhds hp)).contMDiffAt
    have hα_at : ContMDiffAt 𝓘(ℝ, ℂ × ℝ)
        (𝓘(ℝ, ℂ × ℝ).prod 𝓘(ℝ, (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ Bundle.TotalSpace.mk' ((ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) y (symDarbouxForm.1 y)) (ψ p) :=
      (symDarbouxForm.contMDiff.of_le (by simp)).contMDiffAt
    have hnat := mpullback_mextDeriv_at (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓘(ℝ, ℂ × ℝ)) hψ_at hα_at
    have hmext_eq : mextDeriv (TauCeti.mpullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ψ symDarbouxForm.1) p =
        mextDeriv symDarbouxForm.1 p := by
      rw [mextDeriv_eq_extDeriv, mextDeriv_eq_extDeriv]
      refine congrArg ContinuousAlternatingMap.alternatizeUncurryFin
        (Filter.EventuallyEq.fderiv_eq ?_)
      filter_upwards [hopen.mem_nhds hp] with q hq
      ext w
      obtain ⟨v', rfl⟩ : ∃ v' : ℂ × ℝ, w = ![v'] := ⟨w 0, funext fun i ↦ by fin_cases i; rfl⟩
      have hevq := TauCeti.mpullback_apply (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓘(ℝ, ℂ × ℝ)) (f := ψ)
        symDarbouxForm.1 q (![v'] : Fin 1 → TangentSpace 𝓘(ℝ, ℂ × ℝ) q)
      change TauCeti.mpullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ψ symDarbouxForm.1 q
        (![v'] : Fin 1 → TangentSpace 𝓘(ℝ, ℂ × ℝ) q) = _
      rw [hevq]
      trans symDarbouxForm.1 (ψ q) ![fderiv ℝ ψ q v']
      · congr 1; funext i; fin_cases i
        exact mfderiv_modelSpace_apply ψ q v'
      exact hψ_pb q hq v'
    have heval := congrArg (fun η ↦ η (![u, v] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℝ) p))
      (hnat.trans hmext_eq)
    rw [TauCeti.mpullback_apply] at heval
    have harg2 : mextDeriv symDarbouxForm.1 (ψ p)
        (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ψ p
          ((![u, v] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℝ) p) i)) =
        mextDeriv symDarbouxForm.1 (ψ p) ![fderiv ℝ ψ p u, fderiv ℝ ψ p v] := by
      congr 1; funext i; fin_cases i
      · exact mfderiv_modelSpace_apply ψ p u
      · exact mfderiv_modelSpace_apply ψ p v
    rw [harg2, mextDeriv_symDarbouxForm_apply, mextDeriv_symDarbouxForm_apply] at heval
    exact heval
  -- Step 2: `fderiv ℝ ψ p (0, 1) = (0, 1)` everywhere on `ball 0 r`.
  have hreeb : ∀ p ∈ Metric.ball (0 : ℂ × ℝ) r, fderiv ℝ ψ p (0, 1) = (0, 1) := by
    intro p hp
    set v₀ := fderiv ℝ ψ p (0, 1)
    have hω0 : ∀ z : ℂ, cpxOmega v₀.1 z = 0 := by
      intro z
      obtain ⟨w, hw⟩ := hψ_surj p hp (z, 0)
      have h1 := hd_pb p hp (0, 1) w
      rw [hw] at h1
      simpa [cpxOmega] using h1
    have hv1 : v₀.1 = 0 := by
      apply Complex.ext
      · have hI := hω0 Complex.I; simpa [cpxOmega] using hI
      · have h1 := hω0 1; simpa [cpxOmega] using h1
    have hv2 : v₀.2 = 1 := by
      have hα := hψ_pb p hp (0, 1)
      rw [symDarbouxForm_apply, symDarbouxForm_apply] at hα
      simpa [v₀, hv1, cpxOmega] using hα
    exact Prod.ext hv1 hv2
  -- Step 3: Integrating along `t ↦ ψ (w, t) - (0, t)` yields `ψ (w, t) = (g w, t + h w)`.
  have hsplit : ∀ p ∈ Metric.ball (0 : ℂ × ℝ) r, ψ p = (g p.1, p.2 + h p.1) := by
    intro p hp
    rcases p with ⟨w, t⟩
    have hw_norm : ‖w‖ < r := lt_of_le_of_lt (le_max_left _ _) (mem_ball_zero_iff.mp hp)
    have ht_norm : |t| < r := lt_of_le_of_lt (le_max_right _ _) (mem_ball_zero_iff.mp hp)
    let φ : ℝ → ℂ × ℝ := fun s ↦ ψ (w, s) - (0, s)
    have hderiv0 : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt φ 0 s := by
      intro s hs
      have hs_abs : |s| ≤ |t| := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have hws : (w, s) ∈ Metric.ball (0 : ℂ × ℝ) r := by
        rw [mem_ball_zero_iff, Prod.norm_def]
        exact max_lt hw_norm (lt_of_le_of_lt hs_abs ht_norm)
      have hdiff_ψ : HasFDerivAt ψ (fderiv ℝ ψ (w, s)) (w, s) :=
        ((hψ_cd.contDiffAt (hopen.mem_nhds hws)).differentiableAt (by simp)).hasFDerivAt
      have hcurve : HasDerivAt (fun s' : ℝ ↦ (w, s')) (0, 1) s :=
        (hasDerivAt_const s w).prodMk (hasDerivAt_id s)
      have hcomp := hdiff_ψ.comp_hasDerivAt s hcurve
      have hlin : HasDerivAt (fun s' : ℝ ↦ ((0 : ℂ), s')) ((0 : ℂ), (1 : ℝ)) s :=
        (hasDerivAt_const s (0 : ℂ)).prodMk (hasDerivAt_id s)
      have hsub := hcomp.sub hlin
      rw [hreeb (w, s) hws, sub_self] at hsub
      exact hsub
    have hconst : φ t = φ 0 := by
      have h0 : ‖φ t - φ 0‖ ≤ 0 * ‖t - 0‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ (hderiv0 s hs).hasDerivWithinAt)
          (fun s _ ↦ by simp) (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
      exact h0
    have h1 := congrArg Prod.fst hconst
    have h2 := congrArg Prod.snd hconst
    refine Prod.ext ?_ ?_
    · simpa [φ, g] using h1
    · dsimp [φ, h] at h2 ⊢; linarith
  have hg0 : g 0 = 0 := congrArg Prod.fst hψ0
  have hh0 : h 0 = 0 := congrArg Prod.snd hψ0
  -- Differentiability of `g` and `h` on `ball 0 r`.
  let emb0 : ℂ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.id ℝ ℂ).prod 0
  have hemb0_maps : ∀ w ∈ Metric.ball (0 : ℂ) r, emb0 w ∈ Metric.ball (0 : ℂ × ℝ) r := by
    intro w hw
    rw [mem_ball_zero_iff, Prod.norm_def]
    refine max_lt (mem_ball_zero_iff.mp hw) ?_
    simp only [emb0, ContinuousLinearMap.prod_apply, zero_apply, norm_zero]
    exact hr
  have hg_cd : ContDiffOn ℝ 2 g (Metric.ball 0 r) :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.comp_contDiffOn
      (hψ_cd.comp emb0.contDiff.contDiffOn hemb0_maps)
  have hh_cd : ContDiffOn ℝ 2 h (Metric.ball 0 r) :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).contDiff.comp_contDiffOn
      (hψ_cd.comp emb0.contDiff.contDiffOn hemb0_maps)
  have hfderiv_ψ_emb : ∀ w ∈ Metric.ball (0 : ℂ) r, ∀ v : ℂ,
      fderiv ℝ ψ (w, 0) (v, 0) = (fderiv ℝ g w v, fderiv ℝ h w v) := by
    intro w hw v
    have hw0 : (w, (0 : ℝ)) ∈ Metric.ball (0 : ℂ × ℝ) r := hemb0_maps w hw
    have hdiff_ψ : HasFDerivAt ψ (fderiv ℝ ψ (w, 0)) (w, 0) :=
      ((hψ_cd.contDiffAt (hopen.mem_nhds hw0)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hdiff_ψ.comp w emb0.hasFDerivAt
    have hg_d := ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp w hcomp).fderiv
    have hh_d := ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp w hcomp).fderiv
    refine Prod.ext ?_ ?_
    · exact (congrArg (fun L ↦ L v) hg_d).symm
    · exact (congrArg (fun L ↦ L v) hh_d).symm
  -- Step 4: `A` preserves `cpxOmega`.
  have hA_symp : ∀ u v : ℂ, cpxOmega (A u) (A v) = cpxOmega u v := by
    intro u v
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr
    have h0mem' : ((0 : ℂ), (0 : ℝ)) ∈ Metric.ball (0 : ℂ × ℝ) r := mem_ball_self hr
    have h1 := hd_pb ((0 : ℂ), (0 : ℝ)) h0mem' (u, 0) (v, 0)
    rw [hfderiv_ψ_emb 0 h0mem u, hfderiv_ψ_emb 0 h0mem v] at h1
    exact h1
  -- Step 5: MVT bounds for `fderiv ℝ g w - A` and `g w - A w`.
  have hDg_sub : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖fderiv ℝ g w - A‖ ≤ M₂ * ‖w‖ := by
    intro w hw
    have hdiff_Dg : ∀ z ∈ Metric.ball (0 : ℂ) r, DifferentiableAt ℝ (fderiv ℝ g) z := fun z hz ↦
      ((hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ g) (s := Metric.ball (0 : ℂ) r) (C := M₂)
      hdiff_Dg (fun z hz ↦ hD2g z hz) (convex_ball 0 r) (mem_ball_self hr) hw
    simpa [A] using hmvt
  have hg_sub : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖g w - A w‖ ≤ M₂ * ‖w‖ ^ 2 := by
    intro w hw
    let r_w := ‖w‖
    have hball_sub : Metric.closedBall (0 : ℂ) r_w ⊆ Metric.ball (0 : ℂ) r := fun z hz ↦
      mem_ball_zero_iff.mpr
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (mem_ball_zero_iff.mp hw))
    have hdiff_sub : ∀ z ∈ Metric.closedBall (0 : ℂ) r_w,
        DifferentiableAt ℝ (fun u ↦ g u - A u) z := fun z hz ↦
      ((hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hball_sub hz))).differentiableAt
        (by simp)).sub A.differentiableAt
    have hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) r_w,
        ‖fderiv ℝ (fun u ↦ g u - A u) z‖ ≤ M₂ * r_w := by
      intro z hz
      have hfd : fderiv ℝ (fun u ↦ g u - A u) z = fderiv ℝ g z - A := by
        have hd1 :=
          ((hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hball_sub hz))).differentiableAt
            (by simp)).hasFDerivAt
        exact (hd1.sub A.hasFDerivAt).fderiv
      rw [hfd]
      calc ‖fderiv ℝ g z - A‖ ≤ M₂ * ‖z‖ := hDg_sub z (hball_sub hz)
        _ ≤ M₂ * r_w := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hM₂
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      hdiff_sub hbound (convex_closedBall 0 r_w)
      (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.mpr le_rfl)
    simpa [hg0, r_w, sq, mul_assoc] using hmvt
  -- Step 6: Exact formula for `fderiv ℝ h w` and quadratic/cubic bounds.
  have hDh_bound : ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖fderiv ℝ h w‖ ≤ (2 * ‖A‖ + M₂ * r) * M₂ * ‖w‖ ^ 2 := by
    intro w hw
    have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
    have hgw_le : ‖g w‖ ≤ (‖A‖ + M₂ * r) * ‖w‖ := by
      have htri : ‖g w‖ ≤ ‖g w - A w‖ + ‖A w‖ := by
        simpa [sub_add_cancel] using norm_add_le (g w - A w) (A w)
      calc ‖g w‖ ≤ ‖g w - A w‖ + ‖A w‖ := htri
        _ ≤ M₂ * ‖w‖ ^ 2 + ‖A‖ * ‖w‖ := add_le_add (hg_sub w hw) (A.le_opNorm w)
        _ = (‖A‖ + M₂ * ‖w‖) * ‖w‖ := by ring
        _ ≤ (‖A‖ + M₂ * r) * ‖w‖ := by gcongr
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hw0 : (w, (0 : ℝ)) ∈ Metric.ball (0 : ℂ × ℝ) r := hemb0_maps w hw
    have hpb := hψ_pb (w, 0) hw0 (v, 0)
    rw [hsplit (w, 0) hw0, hfderiv_ψ_emb w hw v, symDarbouxForm_apply, symDarbouxForm_apply] at hpb
    have hdh_eq : fderiv ℝ h w v =
        (1 / 2 : ℝ) * (cpxOmega (A w - g w) (A v) + cpxOmega (g w) (A v - fderiv ℝ g w v)) := by
      have h1 : fderiv ℝ h w v =
          (1 / 2 : ℝ) * (cpxOmega w v - cpxOmega (g w) (fderiv ℝ g w v)) := by
        dsimp at hpb; linarith
      rw [h1, ← hA_symp w v]
      have h2 : cpxOmega (A w) (A v) - cpxOmega (g w) (fderiv ℝ g w v) =
          cpxOmega (A w - g w) (A v) + cpxOmega (g w) (A v - fderiv ℝ g w v) := by
        simp only [cpxOmega, Complex.sub_re, Complex.sub_im]; ring
      rw [h2]
    rw [Real.norm_eq_abs, hdh_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have ht1 : |cpxOmega (A w - g w) (A v)| ≤ 2 * (M₂ * ‖w‖ ^ 2) * (‖A‖ * ‖v‖) := by
      calc |cpxOmega (A w - g w) (A v)| ≤ 2 * ‖A w - g w‖ * ‖A v‖ := abs_cpxOmega_le _ _
        _ = 2 * ‖g w - A w‖ * ‖A v‖ := by rw [norm_sub_rev]
        _ ≤ 2 * (M₂ * ‖w‖ ^ 2) * (‖A‖ * ‖v‖) := by
            gcongr
            · exact hg_sub w hw
            · exact A.le_opNorm v
    have ht2 : |cpxOmega (g w) (A v - fderiv ℝ g w v)| ≤
        2 * ((‖A‖ + M₂ * r) * ‖w‖) * (M₂ * ‖w‖ * ‖v‖) := by
      have hsubv : ‖A v - fderiv ℝ g w v‖ ≤ M₂ * ‖w‖ * ‖v‖ := by
        rw [norm_sub_rev]
        calc ‖fderiv ℝ g w v - A v‖ = ‖(fderiv ℝ g w - A) v‖ := rfl
          _ ≤ ‖fderiv ℝ g w - A‖ * ‖v‖ := (fderiv ℝ g w - A).le_opNorm v
          _ ≤ (M₂ * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hDg_sub w hw) (norm_nonneg v)
      calc |cpxOmega (g w) (A v - fderiv ℝ g w v)|
          ≤ 2 * ‖g w‖ * ‖A v - fderiv ℝ g w v‖ := abs_cpxOmega_le _ _
        _ ≤ 2 * ((‖A‖ + M₂ * r) * ‖w‖) * (M₂ * ‖w‖ * ‖v‖) := by gcongr
    have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    calc (1 / 2 : ℝ) * |cpxOmega (A w - g w) (A v) + cpxOmega (g w) (A v - fderiv ℝ g w v)|
        ≤ (1 / 2 : ℝ) *
          (2 * (M₂ * ‖w‖ ^ 2) * (‖A‖ * ‖v‖) + 2 * ((‖A‖ + M₂ * r) * ‖w‖) * (M₂ * ‖w‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * ‖A‖ + M₂ * r) * M₂ * ‖w‖ ^ 2 * ‖v‖ := by ring
  have hh_bound : ∀ w ∈ Metric.ball (0 : ℂ) r,
      |h w| ≤ (2 * ‖A‖ + M₂ * r) * M₂ * ‖w‖ ^ 3 := by
    intro w hw
    let r_w := ‖w‖
    have hball_sub : Metric.closedBall (0 : ℂ) r_w ⊆ Metric.ball (0 : ℂ) r := fun z hz ↦
      mem_ball_zero_iff.mpr
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (mem_ball_zero_iff.mp hw))
    have hdiff_h : ∀ z ∈ Metric.closedBall (0 : ℂ) r_w, DifferentiableAt ℝ h z := fun z hz ↦
      (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hball_sub hz))).differentiableAt (by simp)
    have hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) r_w,
        ‖fderiv ℝ h z‖ ≤ (2 * ‖A‖ + M₂ * r) * M₂ * r_w ^ 2 := fun z hz ↦ by
      calc ‖fderiv ℝ h z‖ ≤ (2 * ‖A‖ + M₂ * r) * M₂ * ‖z‖ ^ 2 := hDh_bound z (hball_sub hz)
        _ ≤ (2 * ‖A‖ + M₂ * r) * M₂ * r_w ^ 2 := by
            gcongr
            exact mem_closedBall_zero_iff.mp hz
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      hdiff_h hbound (convex_closedBall 0 r_w)
      (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.mpr le_rfl)
    have hmvt' : |h w| ≤ (2 * ‖A‖ + M₂ * r) * M₂ * r_w ^ 2 * ‖w‖ := by
      simpa [hh0, Real.norm_eq_abs] using hmvt
    calc |h w| ≤ (2 * ‖A‖ + M₂ * r) * M₂ * r_w ^ 2 * ‖w‖ := hmvt'
      _ = (2 * ‖A‖ + M₂ * r) * M₂ * ‖w‖ ^ 3 := by dsimp [r_w]; ring
  exact ⟨hsplit, hg0, hh0, hA_symp, hDg_sub, hg_sub, hDh_bound, hh_bound⟩

/-- Real inner product on `ℂ`: `u.re * v.re + u.im * v.im`. -/
@[expose] def cpxInner (u v : ℂ) : ℝ :=
  u.re * v.re + u.im * v.im

theorem cpxInner_def (u v : ℂ) : cpxInner u v = u.re * v.re + u.im * v.im := rfl

/-- Complex-linear / conjugate-linear decomposition of any `ℝ`-linear map `A : ℂ →L[ℝ] ℂ`
preserving `cpxOmega`, with linear antiholomorphic deviation bound `‖β‖ ≤ ε` whenever the Gram
matrix of `(A 1, A I)` is `ε`-close to the identity. -/
theorem sl2_antiholomorphic_bound
    (A : ℂ →L[ℝ] ℂ) (hA : ∀ u v : ℂ, cpxOmega (A u) (A v) = cpxOmega u v)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : |‖A 1‖ ^ 2 - 1| ≤ ε) (h2 : |‖A Complex.I‖ ^ 2 - 1| ≤ ε)
    (h12 : |cpxInner (A 1) (A Complex.I)| ≤ ε) :
    let α : ℂ := (A 1 - Complex.I * A Complex.I) / 2
    let β : ℂ := (A 1 + Complex.I * A Complex.I) / 2
    (∀ w : ℂ, A w = α * w + β * starRingEnd ℂ w) ∧
    ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 ∧
    ‖β‖ ≤ ε ∧
    |‖α‖ - 1| ≤ ε ^ 2 := by
  intro α β
  have hdecomp : ∀ w : ℂ, A w = α * w + β * starRingEnd ℂ w := by
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    apply Complex.ext <;> simp [α, β, Complex.div_ofNat] <;> ring
  have hω1I : cpxOmega (A 1) (A Complex.I) = 1 := by
    rw [hA]; simp [cpxOmega]
  have hdet : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 := by
    have hnormsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnormsq α, hnormsq β]
    dsimp [α, β, cpxOmega] at hω1I ⊢
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith
  have hsum_sq : 4 * ‖β‖ ^ 2 = (‖A 1‖ ^ 2 - 1) + (‖A Complex.I‖ ^ 2 - 1) := by
    have hnormsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnormsq β, hnormsq (A 1), hnormsq (A Complex.I)]
    dsimp [β, cpxOmega] at hω1I ⊢
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith
  have hlagrange : ‖A 1‖ ^ 2 * ‖A Complex.I‖ ^ 2 - cpxInner (A 1) (A Complex.I) ^ 2 = 1 := by
    have hnormsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnormsq (A 1), hnormsq (A Complex.I)]
    dsimp [cpxInner, cpxOmega] at hω1I ⊢
    nlinarith
  have hβ_sq : ‖β‖ ^ 2 ≤ ε ^ 2 := by
    set a := ‖A 1‖ ^ 2 - 1
    set c := ‖A Complex.I‖ ^ 2 - 1
    set b := cpxInner (A 1) (A Complex.I)
    have hac : a + c = b ^ 2 - a * c := by
      have : (1 + a) * (1 + c) - b ^ 2 = 1 := by
        simpa [a, b, c] using hlagrange
      linarith
    have ha_le : -ε ≤ a ∧ a ≤ ε := abs_le.mp h1
    have hc_le : -ε ≤ c ∧ c ≤ ε := abs_le.mp h2
    have hb_le : -ε ≤ b ∧ b ≤ ε := abs_le.mp h12
    have hb2 : b ^ 2 ≤ ε ^ 2 := by nlinarith
    have hac_prod : -a * c ≤ ε ^ 2 := by nlinarith
    nlinarith
  have hβ_le : ‖β‖ ≤ ε := by
    have hsq : ‖β‖ ^ 2 ≤ ε ^ 2 := hβ_sq
    nlinarith [norm_nonneg β]
  have hα_ge : 1 ≤ ‖α‖ := by
    have : 1 ≤ ‖α‖ ^ 2 := by linarith [sq_nonneg ‖β‖]
    nlinarith [norm_nonneg α]
  have hα_sub : |‖α‖ - 1| ≤ ε ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hα_ge)]
    have h1' : (‖α‖ - 1) * (‖α‖ + 1) = ‖β‖ ^ 2 := by linarith
    nlinarith [norm_nonneg α]
  exact ⟨hdecomp, hdet, hβ_le, hα_sub⟩

/-- Explicit symmetric `SL(2, ℝ)` square root of a positive-definite unimodular `2 × 2` symmetric
matrix `[[a, b], [b, c]]` (`a > 0`, `a c - b² = 1`):
`S = (1 / √(a + c + 2)) [[a + 1, b], [b, c + 1]]`. -/
def sl2SymSqrt (a b c : ℝ) : ℂ →L[ℝ] ℂ :=
  let s := (Real.sqrt (a + c + 2))⁻¹
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((s * (a + 1)) • Complex.reCLM + (s * b) • Complex.imCLM).prod
      ((s * b) • Complex.reCLM + (s * (c + 1)) • Complex.imCLM))

theorem sl2SymSqrt_apply (a b c : ℝ) (w : ℂ) :
    sl2SymSqrt a b c w =
      ⟨(Real.sqrt (a + c + 2))⁻¹ * ((a + 1) * w.re + b * w.im),
       (Real.sqrt (a + c + 2))⁻¹ * (b * w.re + (c + 1) * w.im)⟩ := by
  apply Complex.ext <;> simp [sl2SymSqrt] <;> ring

theorem sl2SymSqrt_preserves_cpxOmega {a b c : ℝ} (ha : 0 < a) (hdet : a * c - b ^ 2 = 1)
    (u v : ℂ) :
    cpxOmega (sl2SymSqrt a b c u) (sl2SymSqrt a b c v) = cpxOmega u v := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hpos : 0 < a + c + 2 := by linarith
  have hsq : Real.sqrt (a + c + 2) ^ 2 = a + c + 2 := Real.sq_sqrt hpos.le
  rw [sl2SymSqrt_apply, sl2SymSqrt_apply]
  dsimp [cpxOmega]
  have hne : Real.sqrt (a + c + 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  rw [hsq]
  linear_combination (u.re * v.im - u.im * v.re) * hdet

theorem sl2SymSqrt_gram {a b c : ℝ} (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) (u v : ℂ) :
    cpxInner (sl2SymSqrt a b c u) (sl2SymSqrt a b c v) =
      a * u.re * v.re + b * (u.re * v.im + u.im * v.re) + c * u.im * v.im := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hpos : 0 < a + c + 2 := by linarith
  have hsq : Real.sqrt (a + c + 2) ^ 2 = a + c + 2 := Real.sq_sqrt hpos.le
  rw [sl2SymSqrt_apply, sl2SymSqrt_apply]
  dsimp [cpxInner]
  have hne : Real.sqrt (a + c + 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  rw [hsq]
  linear_combination -(u.re * v.re + u.im * v.im) * hdet

/-- `sl2SymSqrt a b c` promoted to a continuous linear equivalence `ℂ ≃L[ℝ] ℂ`, with explicit
inverse `sl2SymSqrt c (-b) a`. -/
def sl2SymSqrtEquiv {a b c : ℝ} (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (sl2SymSqrt a b c) (sl2SymSqrt c (-b) a)
    (fun w ↦ by
      have hc : 0 < c := by nlinarith [sq_nonneg b]
      have hpos : 0 < a + c + 2 := by linarith
      have hsq : Real.sqrt (a + c + 2) ^ 2 = a + c + 2 := Real.sq_sqrt hpos.le
      have hne : Real.sqrt (a + c + 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hcomm : c + a + 2 = a + c + 2 := by ring
      rw [sl2SymSqrt_apply, sl2SymSqrt_apply, hcomm]
      apply Complex.ext
      · dsimp; field_simp [hne]; rw [hsq]; linear_combination w.re * hdet
      · dsimp; field_simp [hne]; rw [hsq]; linear_combination w.im * hdet)
    (fun w ↦ by
      have hc : 0 < c := by nlinarith [sq_nonneg b]
      have hpos : 0 < a + c + 2 := by linarith
      have hsq : Real.sqrt (a + c + 2) ^ 2 = a + c + 2 := Real.sq_sqrt hpos.le
      have hne : Real.sqrt (a + c + 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hcomm : c + a + 2 = a + c + 2 := by ring
      rw [sl2SymSqrt_apply, sl2SymSqrt_apply, hcomm]
      apply Complex.ext
      · dsimp; field_simp [hne]; rw [hsq]; linear_combination w.re * hdet
      · dsimp; field_simp [hne]; rw [hsq]; linear_combination w.im * hdet)

theorem sl2SymSqrtEquiv_apply {a b c : ℝ} (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) (w : ℂ) :
    sl2SymSqrtEquiv ha hdet w = sl2SymSqrt a b c w := by rfl

theorem sl2SymSqrtEquiv_symm_apply {a b c : ℝ} (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) (w : ℂ) :
    (sl2SymSqrtEquiv ha hdet).symm w = sl2SymSqrt c (-b) a w := by rfl

end StrictContactNormalForm

/-! ### 4. Elementary Euclidean Grid Packing -/

section EuclideanPacking

/-- Elementary grid packing bound in `EuclideanSpace ℝ (Fin N)`: any `r`-separated finite subset
of the closed `R`-ball around `x₀` has cardinality at most `(2 * (N + 1) * R / r + 4) ^ N`. -/
theorem card_finset_le_of_separated_subset_ball
    {N : ℕ} {S : Finset (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hsub : ∀ x ∈ S, ‖x - x₀‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ (2 * ((N : ℝ) + 1) * R / r + 4) ^ N := by
  let h : ℝ := r / ((N : ℝ) + 1)
  have hh_pos : 0 < h := div_pos hr (by positivity)
  let q : EuclideanSpace ℝ (Fin N) → (Fin N → ℤ) :=
    fun x i ↦ ⌊(x i - x₀ i) / h⌋
  let K : ℤ := ⌈R / h⌉
  have hK_nonneg : 0 ≤ K := Int.ceil_nonneg (div_nonneg hR hh_pos.le)
  let box : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-K - 1) K
  have hmaps : ∀ x ∈ S, q x ∈ box := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hcoord : |x i - x₀ i| ≤ R := by
      have h1 : ‖(x - x₀) i‖ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) i
      simpa [Real.norm_eq_abs] using h1.trans (hsub x hx)
    have hdiv : |(x i - x₀ i) / h| ≤ R / h := by
      rw [abs_div, abs_of_pos hh_pos]
      exact div_le_div_of_nonneg_right hcoord hh_pos.le
    have hbounds := abs_le.mp hdiv
    constructor
    · have h1 : (-K : ℝ) - 1 < (x i - x₀ i) / h := by
        have hK_ge : R / h ≤ (K : ℝ) := Int.le_ceil _
        linarith
      have h2 : (-K - 1 : ℤ) ≤ ⌊(x i - x₀ i) / h⌋ := by
        have : (((-K - 1 : ℤ) : ℝ)) ≤ (x i - x₀ i) / h := by
          push_cast; linarith
        exact Int.le_floor.mpr this
      exact h2
    · have h1 : (x i - x₀ i) / h ≤ (K : ℝ) := hbounds.2.trans (Int.le_ceil _)
      exact Int.floor_le_iff.mpr (by linarith)
  have hinj : Set.InjOn q (S : Set (EuclideanSpace ℝ (Fin N))) := by
    intro x hx y hy hq
    by_contra hne
    have hdist_ge : r ≤ ‖x - y‖ := hsep x hx y hy hne
    have hcoord_lt : ∀ i : Fin N, |x i - y i| < h := by
      intro i
      have hqi : ⌊(x i - x₀ i) / h⌋ = ⌊(y i - x₀ i) / h⌋ := congrFun hq i
      set m : ℤ := ⌊(x i - x₀ i) / h⌋
      have hx1 : (m : ℝ) ≤ (x i - x₀ i) / h := Int.floor_le _
      have hx2 : (x i - x₀ i) / h < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hy1 : (m : ℝ) ≤ (y i - x₀ i) / h := hqi ▸ Int.floor_le _
      have hy2 : (y i - x₀ i) / h < (m : ℝ) + 1 := hqi ▸ Int.lt_floor_add_one _
      have hdiff : |(x i - y i) / h| < 1 := by
        have heq : (x i - y i) / h = (x i - x₀ i) / h - (y i - x₀ i) / h := by ring
        rw [heq, abs_lt]
        constructor <;> linarith
      rw [abs_div, abs_of_pos hh_pos, div_lt_one hh_pos] at hdiff
      exact hdiff
    have hnorm_sq : ‖x - y‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin N, ‖(x - y) i‖ ^ 2 ≤ (N : ℝ) * h ^ 2 := by
        calc ∑ i : Fin N, ‖(x - y) i‖ ^ 2
            ≤ ∑ _i : Fin N, h ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs, PiLp.sub_apply]
              have hci := hcoord_lt i
              nlinarith [abs_nonneg (x i - y i)]
          _ = (N : ℝ) * h ^ 2 := by simp
      have hlt : (N : ℝ) * h ^ 2 < r ^ 2 := by
        have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hsq : h ^ 2 = r ^ 2 / ((N : ℝ) + 1) ^ 2 := by
          dsimp [h]; rw [div_pow]
        rw [hsq]
        have hnum : (N : ℝ) < ((N : ℝ) + 1) ^ 2 := by nlinarith
        have : (N : ℝ) * (r ^ 2 / ((N : ℝ) + 1) ^ 2) <
            ((N : ℝ) + 1) ^ 2 * (r ^ 2 / ((N : ℝ) + 1) ^ 2) :=
          mul_lt_mul_of_pos_right hnum (div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hposN))
        rwa [mul_div_cancel₀ _ (sq_pos_of_pos hposN).ne'] at this
      exact lt_of_le_of_lt hsum hlt
    nlinarith [norm_nonneg (x - y)]
  have hcard_nat : S.card ≤ box.card := Finset.card_le_card_of_injOn q hmaps hinj
  have hbox_card : box.card = (Int.toNat (2 * K + 2)) ^ N := by
    simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    congr 1
    omega
  have hcard_real : (S.card : ℝ) ≤ ((2 * K + 2 : ℤ) : ℝ) ^ N := by
    have h1 : (S.card : ℝ) ≤ (box.card : ℝ) := Nat.cast_le.mpr hcard_nat
    rw [hbox_card, Nat.cast_pow] at h1
    have h2 : (Int.toNat (2 * K + 2) : ℝ) = ((2 * K + 2 : ℤ) : ℝ) := by
      have hnn : 0 ≤ 2 * K + 2 := by omega
      exact_mod_cast Int.toNat_of_nonneg hnn
    rwa [h2] at h1
  have hK_le : ((2 * K + 2 : ℤ) : ℝ) ≤ 2 * ((N : ℝ) + 1) * R / r + 4 := by
    have hceil : (K : ℝ) < R / h + 1 := Int.ceil_lt_add_one _
    have hRh : R / h = ((N : ℝ) + 1) * R / r := by
      dsimp [h]; field_simp [hr.ne']
    have hassoc : 2 * (((N : ℝ) + 1) * R / r) = 2 * ((N : ℝ) + 1) * R / r := by ring
    push_cast
    linarith
  have hbase_nn : (0 : ℝ) ≤ ((2 * K + 2 : ℤ) : ℝ) := by
    exact_mod_cast (show (0 : ℤ) ≤ 2 * K + 2 by omega)
  exact hcard_real.trans (pow_le_pow_left₀ hbase_nn hK_le N)

end EuclideanPacking

end PaperLib.Contact
