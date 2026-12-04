/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.Lifting
import PaperLib.Analysis.Complex.Fuchsian.ThickThinCollar
import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.Orientation
import PaperLib.Geometry.Hyperbolic.WeilPetersson.FenchelNielsen
import PaperLib.Topology.BorsukUlam.InvarianceDomain
import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon
import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
import PaperLib.Topology.SurfaceMappingClass.PolygonModels
import PaperLib.Topology.SurfaceMappingClass.PolygonNormalization
import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
import PaperLib.Topology.SurfaceMappingClass.RadoTriangulation
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Sphere.Connected

/-!
# Closed-to-Unpunctured Moduli Identification and Weil–Petersson Volume Equality

Establishes under standard Lean axioms that the canonical embedding
`WeilPetersson.closedToBorderedTeichmuller : TeichmullerSpace g → BorderedTeichmullerSpace g 0 0`
identifies closed and zero-boundary moduli spaces, preserves orbifold point stabilizers, and
yields `wpClosedVolume g = wpCuspVolume g 0` whenever Wolpert symplectic measures exist on both
moduli spaces.

## Main definitions

* `PaperLib.WeilPetersson.mcgToBordered`: canonical injective group homomorphism
  `MappingClassGroup g →* BorderedMappingClassGroup g 0`.
* `PaperLib.WeilPetersson.IsGlobalFenchelNielsenChart`: global Fenchel–Nielsen length-twist chart
  covering the oriented closed Teichmüller component when `n = 0`.
* `PaperLib.WeilPetersson.IsWolpertGlobalMeasure`: Wolpert's canonical global chart- and
  transversal-independent Weil–Petersson measure predicate on `BorderedModuliSpace g n L`.

## Main results

* `PaperLib.WeilPetersson.isClosedFuchsianGroup_of_markedBorderedSurface_zero`: every
  `S : MarkedBorderedSurface g 0 0` has cocompact closed Fuchsian group `IsClosedFuchsianGroup g
  S.group`.
* `PaperLib.WeilPetersson.exists_isOrientationPreservingMarking`: every closed Fuchsian surface
  group `Γ` of genus `g` admits an orientation-preserving marking `Orientable g 0 ≃* Γ`.
* `PaperLib.WeilPetersson.mcgToBordered_mk`, `PaperLib.WeilPetersson.mcgToBordered_injective`,
  `PaperLib.WeilPetersson.mcgToBordered_smul`,
  `PaperLib.WeilPetersson.mem_range_mcgToBordered_of_smul_eq`: evaluation, injectivity,
  equivariance, and orientation rigidity of `mcgToBordered`.
* `PaperLib.WeilPetersson.closedToBorderedTeichmuller_isEmbedding`,
  `PaperLib.WeilPetersson.exists_smul_mem_range_closedToBorderedTeichmuller`,
  `PaperLib.WeilPetersson.natCard_stabilizer_closedToBorderedTeichmuller`,
  `PaperLib.WeilPetersson.closedToBorderedModuli_bijective`: topological embedding, orbit
  surjectivity, stabilizer preservation, and moduli bijection.
* `PaperLib.WeilPetersson.wpClosedVolume_eq_wpCuspVolume_of_isWolpert`: equality
  `wpClosedVolume g = wpCuspVolume g 0` given `IsWolpertClosedMeasure g ν_c` and
  `IsWolpertModuliMeasure g 0 0 ν_b`.
* `PaperLib.WeilPetersson.isWolpertModuliMeasure_of_isWolpertGlobalMeasure`,
  `PaperLib.WeilPetersson.isWolpertClosedMeasure_of_isWolpertGlobalMeasure_zero`: projection of
  `IsWolpertGlobalMeasure` to bordered and closed Wolpert measures under standard Lean axioms.

## References

* S. A. Wolpert, *Amer. J. Math.* **107** (1985), 969–997, DOI `10.2307/2374363`.
* M. Mirzakhani, *Invent. Math.* **167** (2007), 179–222, DOI `10.1007/s00222-006-0013-2`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology UpperHalfPlane
  WeilPetersson
open TauCeti.SurfaceGroup TauCeti.UpperHalfPlane
open scoped ENNReal Manifold MatrixGroups Pointwise

namespace PaperLib.WeilPetersson

/-! ### 1. Cocompactness of Zero-Boundary Marked Bordered Surfaces -/

/-- Every marked bordered hyperbolic surface `S : MarkedBorderedSurface g 0 0` with empty boundary
has underlying Fuchsian group satisfying `IsClosedFuchsianGroup g S.group`. -/
theorem isClosedFuchsianGroup_of_markedBorderedSurface_zero {g : ℕ}
    (S : MarkedBorderedSurface g 0 0) : IsClosedFuchsianGroup g S.group := by
  have hdisc : DiscreteTopology S.group := S.discrete
  have hcancel : IsCancelSMul S.group ℍ := S.cancelSMul
  have hcore_univ : S.core = Set.univ := by
    have hfr : frontier S.core = ∅ := by
      rw [S.frontier_core_eq]
      ext z; simp
    have hopen : IsOpen S.core := by
      have hsub : S.core ⊆ interior S.core := by
        intro z hz
        by_contra hnot
        have hmem : z ∈ frontier S.core := ⟨subset_closure hz, hnot⟩
        rw [hfr] at hmem
        exact hmem
      rw [← interior_eq_iff_isOpen]
      exact Set.Subset.antisymm interior_subset hsub
    exact (IsClopen.eq_univ ⟨S.core_closed, hopen⟩ S.core_nonempty)
  obtain ⟨F, hF, hvol⟩ := S.core_covolume_eq
  rw [hcore_univ, Set.inter_univ] at hvol
  have hcov : covolume S.group ℍ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) := by
    rw [hF.covolume_eq_volume, hvol]
    change ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + ((0 : ℕ) : ℝ))) = _
    congr 1; push_cast; ring
  have hcof : S.group.IsCofinite :=
    hF.isCofinite_of_volume_ne_top (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have hsys_pos : 0 < Fuchsian.hyperbolicSystole S.group :=
    Fuchsian.hyperbolicSystole_pos_of_isCofinite hcof
  set ε : ℝ := Fuchsian.hyperbolicSystole S.group / 2
  have hε_pos : 0 < ε := half_pos hsys_pos
  have hthick_univ : TauCeti.thickPart S.group ε = (Set.univ : Set ℍ) := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    rw [TauCeti.mem_thickPart]
    intro γ hγ
    have hx_ne : S.marking.symm γ ≠ 1 :=
      fun h1 ↦ hγ (S.marking.symm.injective (h1.trans (map_one _).symm))
    have hx_ess : IsEssentialElement (S.marking.symm γ) := ⟨hx_ne, fun ⟨i, _⟩ ↦ i.elim0⟩
    have hlen_pos : 0 < pslTranslationLength (γ : PSL(2, ℝ)) := by
      simpa using S.essential_hyperbolic (S.marking.symm γ) hx_ess
    rw [pslTranslationLength_def,
      ← Matrix.ProjectiveSpecialLinearGroup.translationLength_def] at hlen_pos
    have hhyp : Matrix.ProjectiveSpecialLinearGroup.IsHyperbolic (γ : PSL(2, ℝ)) :=
      (Matrix.ProjectiveSpecialLinearGroup.translationLength_pos_iff_isHyperbolic _).mp hlen_pos
    have hle1 : Fuchsian.hyperbolicSystole S.group ≤
        Matrix.ProjectiveSpecialLinearGroup.translationLength (γ : PSL(2, ℝ)) :=
      Fuchsian.hyperbolicSystole_le_translationLength γ.2 hhyp
    have hle2 : Matrix.ProjectiveSpecialLinearGroup.translationLength (γ : PSL(2, ℝ)) ≤
        dist ((γ : PSL(2, ℝ)) • z) z :=
      Matrix.ProjectiveSpecialLinearGroup.translationLength_le_dist_smul (γ : PSL(2, ℝ)) z
    change ε ≤ dist ((γ : PSL(2, ℝ)) • z) z
    dsimp only [ε]
    linarith
  have hcomp_univ : IsCompact (Set.univ : Set (orbitRel.Quotient S.group ℍ)) := by
    have hcomp := Fuchsian.isCompact_quotient_thickPart hcof hε_pos
    rwa [hthick_univ, Set.image_univ, Quotient.mk_surjective.range_eq] at hcomp
  exact ⟨hdisc, hcancel, ⟨hcomp_univ⟩, hcov, ⟨S.marking.symm⟩⟩

/-! ### 2. Orientation-Preserving Markings of Closed Fuchsian Surface Groups -/

private lemma natCard_hom_orientable_zmod2 (g : ℕ) :
    Nat.card (Orientable g 0 →* Multiplicative (ZMod 2)) = 2 ^ (2 * g) := by
  let e1 : (Orientable g 0 →* Multiplicative (ZMod 2)) ≃
      {t : (Fin g → Multiplicative (ZMod 2)) × (Fin g → Multiplicative (ZMod 2)) ×
        (Fin 0 → Multiplicative (ZMod 2)) //
        orientableWord t.1 t.2.1 t.2.2 = 1} :=
    Orientable.homEquiv (G := Multiplicative (ZMod 2))
  let e2 : {t : (Fin g → Multiplicative (ZMod 2)) × (Fin g → Multiplicative (ZMod 2)) ×
        (Fin 0 → Multiplicative (ZMod 2)) //
        orientableWord t.1 t.2.1 t.2.2 = 1} ≃
      (Fin g → ZMod 2) × (Fin g → ZMod 2) :=
    { toFun := fun t ↦
        (fun i ↦ Multiplicative.toAdd (t.1.1 i), fun i ↦ Multiplicative.toAdd (t.1.2.1 i))
      invFun := fun p ↦ ⟨(fun i ↦ Multiplicative.ofAdd (p.1 i),
        fun i ↦ Multiplicative.ofAdd (p.2 i), Fin.elim0), by
          rw [orientableWord_def]
          have h1 : (List.ofFn fun i : Fin g ↦
              (Multiplicative.ofAdd (p.1 i))⁻¹ * (Multiplicative.ofAdd (p.2 i))⁻¹ *
                Multiplicative.ofAdd (p.1 i) * Multiplicative.ofAdd (p.2 i)).prod = 1 := by
            refine List.prod_eq_one fun x hx ↦ ?_
            rw [List.mem_ofFn] at hx
            obtain ⟨i, rfl⟩ := hx
            rw [mul_assoc, mul_comm (Multiplicative.ofAdd (p.1 i)), ← mul_assoc,
              mul_assoc (Multiplicative.ofAdd (p.1 i))⁻¹, inv_mul_cancel, mul_one, inv_mul_cancel]
          rw [h1, one_mul]
          simp⟩
      left_inv := fun ⟨⟨a, b, c⟩, _⟩ ↦ by
        apply Subtype.ext
        refine Prod.ext (funext fun _ ↦ rfl)
          (Prod.ext (funext fun _ ↦ rfl) (funext fun i ↦ i.elim0))
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin, ← pow_add,
    two_mul]

private lemma natCard_hom_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (G →* Multiplicative (ZMod 2)) = Nat.card (H →* Multiplicative (ZMod 2)) :=
  Nat.card_congr
    { toFun := fun f ↦ f.comp e.symm.toMonoidHom
      invFun := fun f ↦ f.comp e.toMonoidHom
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp }

private lemma commutatorPair_neg_add_one (g : ℕ) [NeZero g] (i : Fin (4 * g)) :
    commutatorPair g (-(i + 1)) = -(commutatorPair g i + 1) := by
  have hg : 0 < g := NeZero.pos g
  have h1 : (1 : Fin (4 * g)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hneg_add (x : Fin (4 * g)) : (-(x + 1)).val = 4 * g - 1 - x.val := by
    have hx := x.isLt
    simp only [Fin.val_neg', Fin.val_add, h1]
    by_cases hlt : x.val + 1 < 4 * g
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
    · have heq : x.val + 1 = 4 * g := by omega
      rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
  ext
  rw [commutatorPair_def]; dsimp only
  rw [hneg_add, hneg_add, commutatorPair_def]; dsimp only
  have hi := i.isLt
  omega

private lemma imaginaryAxisReflection_regularSurfacePolygon_vertex {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (k : Fin (4 * g)) :
    imaginaryAxisReflection ((regularSurfacePolygon hg).vertex k) =
      (regularSurfacePolygon hg).vertex (-k) := by
  have h4g : 5 ≤ 4 * g := by omega
  have hrot : ∀ (m : ℕ) (z : ℍ),
      imaginaryAxisReflection (((↑(Matrix.SpecialLinearGroup.rotation (Real.pi / ↑(4 * g))) :
        PSL(2, ℝ)) ^ m) • z) =
      ((↑(Matrix.SpecialLinearGroup.rotation (-(Real.pi / ↑(4 * g)))) : PSL(2, ℝ)) ^ m) •
        imaginaryAxisReflection z := by
    intro m z
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_smul, pow_succ', mul_smul, imaginaryAxisReflection_apply,
        J_smul_smul, pslConjJ_rotation, ← imaginaryAxisReflection_apply, ih]
  have hv0 : imaginaryAxisReflection (geodesicLine 1 (regularPolygonRadius h4g)) =
      geodesicLine 1 (regularPolygonRadius h4g) := by
    rw [imaginaryAxisReflection_apply_eq_self_iff, geodesicLine_one_apply, UpperHalfPlane.mk_re]
  have hneg_pow : ((↑(Matrix.SpecialLinearGroup.rotation (-(Real.pi / ↑(4 * g)))) :
      PSL(2, ℝ)) ^ k.val) • geodesicLine 1 (regularPolygonRadius h4g) =
      (regularSurfacePolygon hg).vertex (-k) := by
    have hstep :
        ((↑(Matrix.SpecialLinearGroup.rotation (Real.pi / ↑(4 * g))) : PSL(2, ℝ)) ^ k.val) •
          (regularSurfacePolygon hg).vertex (-k) = (regularSurfacePolygon hg).vertex 0 := by
      have h := regularPolygon_pow_smul_vertex h4g k (-k)
      simpa [regularSurfacePolygon_def] using h
    have hinv_rot : (↑(Matrix.SpecialLinearGroup.rotation (-(Real.pi / ↑(4 * g)))) : PSL(2, ℝ)) =
        (↑(Matrix.SpecialLinearGroup.rotation (Real.pi / ↑(4 * g))) : PSL(2, ℝ))⁻¹ := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv]
    rw [hinv_rot, inv_pow]
    have h0 : (regularSurfacePolygon hg).vertex 0 = geodesicLine 1 (regularPolygonRadius h4g) := by
      rw [regularSurfacePolygon_def, regularPolygon_vertex_def, Fin.val_zero, pow_zero, one_smul]
    rw [← h0, ← hstep, inv_smul_smul]
  conv_lhs => rw [regularSurfacePolygon_def, regularPolygon_vertex_def]
  rw [hrot, hv0]
  exact hneg_pow

private lemma pslConjJ_regularSurfaceSidePairing_map {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) :
    pslConjJ ((regularSurfaceSidePairing hg).map i) =
      (regularSurfaceSidePairing hg).map (-(i + 1)) := by
  set P := regularSurfacePolygon hg
  set σ := regularSurfaceSidePairing hg
  set j : Fin (4 * g) := -(i + 1)
  have hj1 : j + 1 = -i := by simp [j]
  have hpair_j : commutatorPair g j = -(commutatorPair g i + 1) :=
    commutatorPair_neg_add_one g i
  have hpair_j1 : commutatorPair g j + 1 = -commutatorPair g i := by
    rw [hpair_j]; abel
  have h_act (a : Fin (4 * g)) :
      pslConjJ (σ.map i) • P.vertex a =
        imaginaryAxisReflection (σ.map i • P.vertex (-a)) := by
    rw [← imaginaryAxisReflection_regularSurfacePolygon_vertex hg a,
      imaginaryAxisReflection_apply, imaginaryAxisReflection_apply, J_smul_smul]
    have hJ : J • (J • P.vertex a) = P.vertex a := by
      rw [← imaginaryAxisReflection_apply, ← imaginaryAxisReflection_apply]
      apply UpperHalfPlane.ext; apply Complex.ext
      · simp
      · simp
    rw [hJ]
  have h_v : pslConjJ (σ.map i) • P.vertex j = σ.map j • P.vertex j := by
    rw [h_act j, show -j = i + 1 by simp [j]]
    have h1 := σ.map_smul_vertex_add_one i
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, Sum.smul_inl, Sum.inl.injEq] at h1
    have h2 := σ.map_smul_vertex j
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, Sum.smul_inl, Sum.inl.injEq] at h2
    rw [h1, imaginaryAxisReflection_regularSurfacePolygon_vertex hg, h2,
      regularSurfaceSidePairing_pair hg i, regularSurfaceSidePairing_pair hg j, hpair_j1]
  have h_v1 : pslConjJ (σ.map i) • P.vertex (j + 1) = σ.map j • P.vertex (j + 1) := by
    rw [h_act (j + 1), show -(j + 1) = i by rw [hj1, neg_neg]]
    have h1 := σ.map_smul_vertex i
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, Sum.smul_inl, Sum.inl.injEq] at h1
    have h2 := σ.map_smul_vertex_add_one j
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, Sum.smul_inl, Sum.inl.injEq] at h2
    rw [h1, imaginaryAxisReflection_regularSurfacePolygon_vertex hg, h2,
      regularSurfaceSidePairing_pair hg i, regularSurfaceSidePairing_pair hg j, hpair_j]
  have heq1 : ((σ.map j)⁻¹ * pslConjJ (σ.map i)) = 1 :=
    Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
      (z := P.vertex j) (w := P.vertex (j + 1))
      (by rw [mul_smul, h_v, inv_smul_smul])
      (by rw [mul_smul, h_v1, inv_smul_smul])
      (P.vertex_ne_vertex_add_one j).symm
  exact (eq_of_inv_mul_eq_one heq1).symm

private lemma pslConjJ_mem_hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ hyperbolicSurfaceGroup hg) :
    pslConjJ γ ∈ hyperbolicSurfaceGroup hg := by
  have : NeZero g := ⟨by omega⟩
  rw [hyperbolicSurfaceGroup_def] at hγ ⊢
  refine Subgroup.closure_induction (p := fun x _ ↦ pslConjJ x ∈ _) ?_ ?_ ?_ ?_ hγ
  · rintro _ ⟨i, rfl⟩
    rw [pslConjJ_regularSurfaceSidePairing_map hg i]
    exact Subgroup.subset_closure ⟨-(i + 1), rfl⟩
  · rw [map_one]; exact Subgroup.one_mem _
  · intro x y _ _ hx hy; rw [map_mul]; exact Subgroup.mul_mem _ hx hy
  · intro x _ hx; rw [map_inv]; exact Subgroup.inv_mem _ hx

private def upperHalfPlaneHomeomorphComplexLocal : ℍ ≃ₜ ℂ where
  toFun z := ⟨z.re, Real.log z.im⟩
  invFun w := UpperHalfPlane.mk ⟨w.re, Real.exp w.im⟩ (Real.exp_pos w.im)
  left_inv z := UpperHalfPlane.ext (Complex.ext rfl (Real.exp_log z.im_pos))
  right_inv w := Complex.ext rfl (Real.log_exp w.im)
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    ((Complex.continuous_re.comp UpperHalfPlane.continuous_coe).prodMk
      (continuous_iff_continuousAt.2 fun z ↦ (Real.continuousAt_log z.im_pos.ne').comp
        (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).continuousAt))
  continuous_invFun := UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im)))

private lemma connectedSpace_uhp_local : ConnectedSpace ℍ :=
  upperHalfPlaneHomeomorphComplexLocal.symm.surjective.connectedSpace
    upperHalfPlaneHomeomorphComplexLocal.symm.continuous

private lemma isAntiholomorphic_imaginaryAxisReflection :
    PaperLib.Analysis.Complex.RiemannSurface.IsAntiholomorphic
      (imaginaryAxisReflection : ℍ → ℍ) := by
  intro x
  refine ⟨imaginaryAxisReflection.continuous.continuousAt, ?_⟩
  have hev : (fun z : ℂ ↦ starRingEnd ℂ (chartAt ℂ (imaginaryAxisReflection x)
      (imaginaryAxisReflection ((chartAt ℂ x).symm z)))) =ᶠ[𝓝 (chartAt ℂ x x)]
      (fun z : ℂ ↦ -z) := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds x.im_pos] with z hz
    have hsymm : (chartAt ℂ x).symm z = UpperHalfPlane.mk z hz := by
      change (UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph _).symm
        ((UpperHalfPlane.mk z hz : ℍ) : ℂ) = UpperHalfPlane.mk z hz
      exact UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv _
    have hcoe : ∀ w : ℍ, chartAt ℂ (imaginaryAxisReflection x) w = (w : ℂ) := fun _ ↦ rfl
    rw [hcoe, hsymm]
    apply Complex.ext
    · simp [imaginaryAxisReflection_re]
    · simp [imaginaryAxisReflection_im]
  exact differentiableAt_id.neg.congr_of_eventuallyEq hev

private lemma comap_imaginaryAxisReflection_eq_neg (o : TauCeti.HomologicalOrientation ℍ ℂ 2) :
    o.comap imaginaryAxisReflection.toHomeomorph.isOpenEmbedding = -o := by
  have := connectedSpace_uhp_local
  have h2 := Complex.finrank_real_complex
  set o₀ : TauCeti.HomologicalOrientation ℍ ℂ 2 :=
    PaperLib.Analysis.Complex.RiemannSurface.homologicalOrientation ℍ
  have hrev : o₀.comap imaginaryAxisReflection.toHomeomorph.isOpenEmbedding = -o₀ := by
    have hsymm : imaginaryAxisReflection.toHomeomorph.symm =
        imaginaryAxisReflection.toHomeomorph := by
      ext1 z
      apply imaginaryAxisReflection.injective
      change imaginaryAxisReflection (imaginaryAxisReflection.symm z) =
        imaginaryAxisReflection (imaginaryAxisReflection z)
      rw [imaginaryAxisReflection.apply_symm_apply]
      apply UpperHalfPlane.ext; apply Complex.ext
      · simp
      · simp
    exact PaperLib.Analysis.Complex.RiemannSurface.homologicalOrientation_comap_of_isAntiholomorphic
      imaginaryAxisReflection.toHomeomorph isAntiholomorphic_imaginaryAxisReflection
      (hsymm ▸ isAntiholomorphic_imaginaryAxisReflection)
  rcases o₀.eq_or_eq_neg h2 o with rfl | rfl
  · exact hrev
  · rw [TauCeti.HomologicalOrientation.comap_neg, hrev, neg_neg]

private lemma isOrientationPreservingHomeomorph_of_or_neg (f : ℍ ≃ₜ ℍ) :
    IsOrientationPreservingHomeomorph f ∨
      IsOrientationPreservingHomeomorph (imaginaryAxisReflection.toHomeomorph.trans f) := by
  have := connectedSpace_uhp_local
  have h2 := Complex.finrank_real_complex
  set o₀ : TauCeti.HomologicalOrientation ℍ ℂ 2 :=
    PaperLib.Analysis.Complex.RiemannSurface.homologicalOrientation ℍ
  rcases o₀.eq_or_eq_neg h2 (o₀.comap f.isOpenEmbedding) with hpos | hneg
  · left
    intro o
    rcases o₀.eq_or_eq_neg h2 o with rfl | rfl
    · exact hpos
    · rw [TauCeti.HomologicalOrientation.comap_neg, hpos]
  · right
    intro o
    have htr : o₀.comap (imaginaryAxisReflection.toHomeomorph.trans f).isOpenEmbedding = o₀ := by
      rw [o₀.comap_congr (imaginaryAxisReflection.toHomeomorph.trans f).isOpenEmbedding
        (f.isOpenEmbedding.comp imaginaryAxisReflection.toHomeomorph.isOpenEmbedding) rfl,
        ← o₀.comap_comap f.isOpenEmbedding imaginaryAxisReflection.toHomeomorph.isOpenEmbedding,
        hneg, TauCeti.HomologicalOrientation.comap_neg,
        comap_imaginaryAxisReflection_eq_neg o₀, neg_neg]
    rcases o₀.eq_or_eq_neg h2 o with rfl | rfl
    · exact htr
    · rw [TauCeti.HomologicalOrientation.comap_neg, htr]

private lemma fundamentalGroup_orbitRel_quotient_mulEquiv {Γ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] :
    Nonempty (FundamentalGroup (orbitRel.Quotient Γ ℍ)
      (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I) ≃* Γ) := by
  have hsc : SimplyConnectedSpace ℍ :=
    (let e : ℍ ≃ₜ ℂ :=
      { toFun := fun z ↦ ⟨z.re, Real.log z.im⟩
        invFun := fun w ↦ UpperHalfPlane.mk ⟨w.re, Real.exp w.im⟩ (Real.exp_pos w.im)
        left_inv := fun z ↦ UpperHalfPlane.ext (Complex.ext rfl (Real.exp_log z.im_pos))
        right_inv := fun w ↦ Complex.ext rfl (Real.log_exp w.im)
        continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
          ((Complex.continuous_re.comp UpperHalfPlane.continuous_coe).prodMk
            (continuous_iff_continuousAt.2 fun z ↦ (Real.continuousAt_log z.im_pos.ne').comp
              (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).continuousAt))
        continuous_invFun := UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2
          (Complex.equivRealProdCLM.symm.continuous.comp
            (Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im))) }
     e.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance)
  have hqc : IsQuotientCoveringMap (Quotient.mk (orbitRel Γ ℍ)) Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  let opInv : Γᵐᵒᵖ ≃* Γ :=
    { toFun := fun a ↦ a.unop⁻¹
      invFun := fun a ↦ MulOpposite.op a⁻¹
      left_inv := fun a ↦ by simp
      right_inv := fun a ↦ by simp
      map_mul' := fun a b ↦ by simp [mul_inv_rev] }
  exact ⟨(hqc.fundamentalGroupEquiv ⟨UpperHalfPlane.I, rfl⟩).trans opInv⟩

private lemma exists_homeomorph_hyperbolicSurface_of_isClosedFuchsianGroup {g : ℕ}
    {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsClosedFuchsianGroup g Γ) :
    ∃ hg : 2 ≤ g, Nonempty (HyperbolicSurface hg ≃ₜ orbitRel.Quotient Γ ℍ) := by
  have hg : 2 ≤ g := isClosedFuchsianGroup_two_le hΓ
  have := hΓ.discrete
  have := hΓ.cancelSMul
  have := hΓ.compactQuotient
  set M := orbitRel.Quotient Γ ℍ
  have hpc_uhp : PathConnectedSpace ℍ := by
    let e : ℂ → ℍ := fun w ↦ UpperHalfPlane.mk ⟨w.re, Real.exp w.im⟩ (Real.exp_pos w.im)
    have he_cont : Continuous e :=
      UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2
        (Complex.equivRealProdCLM.symm.continuous.comp
          (Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im)))
    have he_surj : Surjective e := fun z ↦
      ⟨⟨z.re, Real.log z.im⟩, UpperHalfPlane.ext (Complex.ext rfl (Real.exp_log z.im_pos))⟩
    exact he_surj.pathConnectedSpace he_cont
  have : PathConnectedSpace M := Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  have : T2Space M :=
    (TauCeti.WithMetric.homeomorph (quotientPoincareMetric hΓ)).t2Space
  have hOrientM : Nonempty (TauCeti.HomologicalOrientation M ℂ 2) :=
    ⟨PaperLib.Analysis.Complex.RiemannSurface.homologicalOrientation M⟩
  obtain ⟨eΓ⟩ := hΓ.nonempty_mulEquiv
  obtain ⟨eπM⟩ := fundamentalGroup_orbitRel_quotient_mulEquiv (Γ := Γ)
  have hcardM : Nat.card (FundamentalGroup M (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I) →*
      Multiplicative (ZMod 2)) = 2 ^ (2 * g) := by
    rw [natCard_hom_of_mulEquiv (eπM.trans eΓ), natCard_hom_orientable_zmod2]
  obtain ⟨w, hw, ⟨ePoly⟩⟩ :=
    Homeomorph.MappingClassGroup.exists_surfaceWord_homeomorph_of_closed_surface
      (S := M) (E := ℂ) Complex.finrank_real_complex
  rcases Homeomorph.MappingClassGroup.polygonQuotient_orientable_of_homologicalOrientation
      Complex.finrank_real_complex hOrientM hw ePoly with
    hSph | ⟨g', hg'1, ⟨eNorm⟩⟩
  · exfalso
    obtain ⟨eSph⟩ := hSph
    obtain ⟨eOne⟩ := Homeomorph.MappingClassGroup.polygonQuotient_sphereWord_homeomorph
    let eS2 : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3)
        (by simp [Complex.finrank_real_complex])
    let eMS2 : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (eSph.trans eOne).trans eS2
    have hsc : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.simplyConnectedSpace_sphere_euclideanSpace le_rfl
    have hsub : Subsingleton (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (eMS2 (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I))) := inferInstance
    have h1 : Nat.card (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (eMS2 (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I)) →* Multiplicative (ZMod 2)) = 1 := by
      have : Subsingleton (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (eMS2 (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I)) →* Multiplicative (ZMod 2)) :=
        ⟨fun f₁ f₂ ↦ MonoidHom.ext fun x ↦ by rw [Subsingleton.elim x 1, map_one, map_one]⟩
      exact Nat.card_unique
    have heq := (natCard_hom_of_mulEquiv (FundamentalGroup.homeomorphMulEquiv eMS2
      (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I))).symm.trans hcardM
    rw [h1] at heq
    have : 2 ^ 4 ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · by_cases hg'_eq : g' = 1
    · exfalso
      subst hg'_eq
      obtain ⟨eTorus⟩ := Homeomorph.MappingClassGroup.polygonQuotient_orientableWord_one_homeomorph
      let eMT : M ≃ₜ Circle × Circle := eNorm.trans eTorus
      set p₀ := eMT (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I)
      have hpath : Joined p₀ ((1 : Circle), (1 : Circle)) := PathConnectedSpace.joined _ _
      let eπT : FundamentalGroup M (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I) ≃*
          Multiplicative ℤ × Multiplicative ℤ :=
        ((FundamentalGroup.homeomorphMulEquiv eMT _).trans
          (FundamentalGroup.fundamentalGroupMulEquivOfPath hpath.somePath)).trans
          ((FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).trans
            (MulEquiv.prodCongr (Circle.fundamentalGroupMulEquiv (1 : Circle))
              (Circle.fundamentalGroupMulEquiv (1 : Circle))))
      have hcardT : Nat.card (Multiplicative ℤ × Multiplicative ℤ →* Multiplicative (ZMod 2)) =
          4 := by
        let eZ : (Multiplicative ℤ × Multiplicative ℤ →* Multiplicative (ZMod 2)) ≃
            ZMod 2 × ZMod 2 :=
          { toFun := fun f ↦ (Multiplicative.toAdd (f (Multiplicative.ofAdd 1, 1)),
              Multiplicative.toAdd (f (1, Multiplicative.ofAdd 1)))
            invFun := fun p ↦
              (zpowersHom (Multiplicative (ZMod 2)) (Multiplicative.ofAdd p.1)).comp
                (MonoidHom.fst _ _) *
              (zpowersHom (Multiplicative (ZMod 2)) (Multiplicative.ofAdd p.2)).comp
                (MonoidHom.snd _ _)
            left_inv := fun f ↦ MonoidHom.ext fun ⟨a, b⟩ ↦ by
              have hab : (a, b) = (Multiplicative.ofAdd 1, (1 : Multiplicative ℤ)) ^
                  (Multiplicative.toAdd a) *
                  ((1 : Multiplicative ℤ), Multiplicative.ofAdd 1) ^
                  (Multiplicative.toAdd b) := by
                ext <;> simp [← ofAdd_zsmul]
              change f (Multiplicative.ofAdd 1, 1) ^ (Multiplicative.toAdd a) *
                f (1, Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd b) = f (a, b)
              rw [hab, map_mul, map_zpow, map_zpow]
            right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (by simp) (by simp) }
        rw [Nat.card_congr eZ, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
      have heq := (natCard_hom_of_mulEquiv eπT).symm.trans hcardM
      rw [hcardT] at heq
      have : 2 ^ 4 ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hg'2 : 2 ≤ g' := by omega
      have : NeZero g' := ⟨by omega⟩
      let eMH : M ≃ₜ HyperbolicSurface hg'2 :=
        eNorm.trans (polygonQuotientOrientableHomeomorphHyperbolicSurface hg'2)
      let eπH : FundamentalGroup M (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I) ≃*
          Orientable g' 0 :=
        (FundamentalGroup.homeomorphMulEquiv eMH _).trans
          (hyperbolicSurfaceFundamentalGroupMulEquiv hg'2 _)
      have hpow : 2 ^ (2 * g') = 2 ^ (2 * g) := by
        rw [← natCard_hom_orientable_zmod2 g', ← natCard_hom_of_mulEquiv eπH, hcardM]
      have hgg' : g' = g := by
        have h2 := Nat.pow_right_injective (by decide : 1 < 2) hpow
        omega
      subst hgg'
      exact ⟨hg, ⟨eMH.symm⟩⟩

/-- Every closed Fuchsian surface group `Γ` of genus `g` admits an orientation-preserving marking
`Orientable g 0 ≃* Γ`. -/
theorem exists_isOrientationPreservingMarking {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) :
    ∃ φ : Orientable g 0 ≃* Γ, IsOrientationPreservingMarking g Γ φ := by
  obtain ⟨hg, ⟨e⟩⟩ := exists_homeomorph_hyperbolicSurface_of_isClosedFuchsianGroup hΓ
  have := hΓ.discrete
  have := hΓ.cancelSMul
  have hsc : SimplyConnectedSpace ℍ :=
    upperHalfPlaneHomeomorphComplexLocal.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
  have hpc : PathConnectedSpace ℍ := inferInstance
  have hlpc : LocallyPathConnectedSpace ℍ := ChartedSpace.locallyPathConnectedSpace ℂ ℍ
  set p₁ : ℍ → HyperbolicSurface hg := Quotient.mk (orbitRel (hyperbolicSurfaceGroup hg) ℍ)
  set p₂ : ℍ → orbitRel.Quotient Γ ℍ := Quotient.mk (orbitRel Γ ℍ)
  have hp₁ : IsCoveringMap p₁ :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := hyperbolicSurfaceGroup hg) (E := ℍ)).isCoveringMap
  have hp₂ : IsCoveringMap p₂ :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := ℍ)).isCoveringMap
  obtain ⟨y₀, hy₀⟩ := Quotient.mk_surjective (e (p₁ UpperHalfPlane.I))
  have hy₀' : p₂ y₀ = e (p₁ UpperHalfPlane.I) := hy₀
  obtain ⟨F_lift, ⟨hf_I, hf_proj⟩, -⟩ :=
    hp₂.existsUnique_continuousMap_lifts ⟨e ∘ p₁, e.continuous.comp continuous_quotient_mk'⟩
      UpperHalfPlane.I y₀ hy₀'
  obtain ⟨G_lift, ⟨hf'_y₀, hf'_proj⟩, -⟩ :=
    hp₁.existsUnique_continuousMap_lifts
      ⟨e.symm ∘ p₂, e.symm.continuous.comp continuous_quotient_mk'⟩
      y₀ UpperHalfPlane.I (by
        change p₁ UpperHalfPlane.I = e.symm (p₂ y₀)
        rw [hy₀', e.symm_apply_apply])
  let f_fun : ℍ → ℍ := F_lift
  let f'_fun : ℍ → ℍ := G_lift
  have hf_cont : Continuous f_fun := F_lift.continuous
  have hf'_cont : Continuous f'_fun := G_lift.continuous
  have hf_proj' : ∀ z : ℍ, p₂ (f_fun z) = e (p₁ z) := fun z ↦ congrFun hf_proj z
  have hf'_proj' : ∀ z : ℍ, p₁ (f'_fun z) = e.symm (p₂ z) := fun z ↦ congrFun hf'_proj z
  have hleft : f'_fun ∘ f_fun = id := by
    refine hp₁.eq_of_comp_eq (hf'_cont.comp hf_cont) continuous_id ?_ (a := UpperHalfPlane.I) ?_
    · funext z
      change p₁ (f'_fun (f_fun z)) = p₁ z
      rw [hf'_proj', hf_proj', e.symm_apply_apply]
    · simp [f_fun, f'_fun, hf_I, hf'_y₀]
  have hright : f_fun ∘ f'_fun = id := by
    refine hp₂.eq_of_comp_eq (hf_cont.comp hf'_cont) continuous_id ?_ (a := y₀) ?_
    · funext z
      change p₂ (f_fun (f'_fun z)) = p₂ z
      rw [hf_proj', hf'_proj', e.apply_symm_apply]
    · simp [f_fun, f'_fun, hf'_y₀, hf_I]
  let f₀ : ℍ ≃ₜ ℍ :=
    { toFun := f_fun
      invFun := f'_fun
      left_inv := congrFun hleft
      right_inv := congrFun hright
      continuous_toFun := hf_cont
      continuous_invFun := hf'_cont }
  have hf₀_equiv : ∀ γ₀ : hyperbolicSurfaceGroup hg, ∃ γ : Γ,
      ∀ z : ℍ, f₀ ((γ₀ : PSL(2, ℝ)) • z) = (γ : PSL(2, ℝ)) • f₀ z := by
    intro γ₀
    have hq : p₂ (f₀ ((γ₀ : PSL(2, ℝ)) • UpperHalfPlane.I)) = p₂ (f₀ UpperHalfPlane.I) := by
      change p₂ (f_fun _) = p₂ (f_fun _)
      rw [hf_proj', hf_proj']
      exact congrArg e (Quotient.sound ⟨γ₀, rfl⟩)
    obtain ⟨γ, hγ⟩ := Quotient.exact hq
    refine ⟨γ, fun z ↦ ?_⟩
    have hcomp : p₂ ∘ (fun w ↦ f₀ ((γ₀ : PSL(2, ℝ)) • w)) =
        p₂ ∘ (fun w ↦ (γ : PSL(2, ℝ)) • f₀ w) := by
      funext w
      change p₂ (f_fun ((γ₀ : PSL(2, ℝ)) • w)) = p₂ ((γ : PSL(2, ℝ)) • f_fun w)
      rw [hf_proj', show p₁ ((γ₀ : PSL(2, ℝ)) • w) = p₁ w from Quotient.sound ⟨γ₀, rfl⟩, ← hf_proj']
      exact (Quotient.sound (s := orbitRel Γ ℍ) ⟨γ, rfl⟩).symm
    exact congrFun (hp₂.eq_of_comp_eq (f₀.continuous.comp (continuous_const_smul _))
      ((continuous_const_smul _).comp f₀.continuous) hcomp (a := UpperHalfPlane.I) hγ.symm) z
  have hf₀_symm_equiv : ∀ γ : Γ, ∃ γ₀ : hyperbolicSurfaceGroup hg,
      ∀ z : ℍ, f₀.symm ((γ : PSL(2, ℝ)) • z) = (γ₀ : PSL(2, ℝ)) • f₀.symm z := by
    intro γ
    have hq : p₁ (f₀.symm ((γ : PSL(2, ℝ)) • y₀)) = p₁ (f₀.symm y₀) := by
      change p₁ (f'_fun _) = p₁ (f'_fun _)
      rw [hf'_proj', hf'_proj']
      exact congrArg e.symm (Quotient.sound ⟨γ, rfl⟩)
    obtain ⟨γ₀, hγ₀⟩ := Quotient.exact hq
    refine ⟨γ₀, fun z ↦ ?_⟩
    have hcomp : p₁ ∘ (fun w ↦ f₀.symm ((γ : PSL(2, ℝ)) • w)) =
        p₁ ∘ (fun w ↦ (γ₀ : PSL(2, ℝ)) • f₀.symm w) := by
      funext w
      change p₁ (f'_fun ((γ : PSL(2, ℝ)) • w)) = p₁ ((γ₀ : PSL(2, ℝ)) • f'_fun w)
      rw [hf'_proj', show p₂ ((γ : PSL(2, ℝ)) • w) = p₂ w from Quotient.sound ⟨γ, rfl⟩, ← hf'_proj']
      exact (Quotient.sound (s := orbitRel (hyperbolicSurfaceGroup hg) ℍ) ⟨γ₀, rfl⟩).symm
    exact congrFun (hp₁.eq_of_comp_eq (f₀.symm.continuous.comp (continuous_const_smul _))
      ((continuous_const_smul _).comp f₀.symm.continuous) hcomp (a := y₀) hγ₀.symm) z
  let toFun0 : hyperbolicSurfaceGroup hg → Γ := fun γ₀ ↦ (hf₀_equiv γ₀).choose
  have htoFun0 (γ₀ : hyperbolicSurfaceGroup hg) (z : ℍ) :
      f₀ ((γ₀ : PSL(2, ℝ)) • z) = (toFun0 γ₀ : PSL(2, ℝ)) • f₀ z := (hf₀_equiv γ₀).choose_spec z
  let invFun0 : Γ → hyperbolicSurfaceGroup hg := fun γ ↦ (hf₀_symm_equiv γ).choose
  have hinvFun0 (γ : Γ) (z : ℍ) :
      f₀.symm ((γ : PSL(2, ℝ)) • z) = (invFun0 γ : PSL(2, ℝ)) • f₀.symm z :=
    (hf₀_symm_equiv γ).choose_spec z
  let φ₀ : hyperbolicSurfaceGroup hg ≃* Γ :=
    { toFun := toFun0
      invFun := invFun0
      left_inv := fun γ₀ ↦ by
        have h : (invFun0 (toFun0 γ₀) : hyperbolicSurfaceGroup hg) • UpperHalfPlane.I =
            γ₀ • UpperHalfPlane.I := by
          change (invFun0 (toFun0 γ₀) : PSL(2, ℝ)) • UpperHalfPlane.I = (γ₀ : PSL(2, ℝ)) • _
          have h1 := hinvFun0 (toFun0 γ₀) (f₀ UpperHalfPlane.I)
          rw [← htoFun0 γ₀ UpperHalfPlane.I, f₀.symm_apply_apply, f₀.symm_apply_apply] at h1
          exact h1.symm
        exact IsCancelSMul.right_cancel _ _ UpperHalfPlane.I h
      right_inv := fun γ ↦ by
        have h : (toFun0 (invFun0 γ) : Γ) • y₀ = γ • y₀ := by
          change (toFun0 (invFun0 γ) : PSL(2, ℝ)) • y₀ = (γ : PSL(2, ℝ)) • y₀
          have h1 := htoFun0 (invFun0 γ) (f₀.symm y₀)
          rw [← hinvFun0 γ y₀, f₀.apply_symm_apply, f₀.apply_symm_apply] at h1
          exact h1.symm
        exact IsCancelSMul.right_cancel _ _ y₀ h
      map_mul' := fun γ₁ γ₂ ↦ by
        have h : (toFun0 (γ₁ * γ₂) : Γ) • f₀ UpperHalfPlane.I =
            (toFun0 γ₁ * toFun0 γ₂ : Γ) • f₀ UpperHalfPlane.I := by
          change (toFun0 (γ₁ * γ₂) : PSL(2, ℝ)) • f₀ UpperHalfPlane.I =
            ((toFun0 γ₁ : PSL(2, ℝ)) * (toFun0 γ₂ : PSL(2, ℝ))) • f₀ UpperHalfPlane.I
          rw [← htoFun0 (γ₁ * γ₂) UpperHalfPlane.I, Subgroup.coe_mul, mul_smul,
            htoFun0 γ₁, htoFun0 γ₂, mul_smul]
        exact IsCancelSMul.right_cancel _ _ (f₀ UpperHalfPlane.I) h }
  rcases isOrientationPreservingHomeomorph_of_or_neg f₀ with hpos | hneg
  · refine ⟨(hyperbolicSurfaceGroupMulEquiv hg).symm.trans φ₀, hg, f₀, hpos, fun γ₀ z ↦ ?_⟩
    simpa [φ₀] using htoFun0 γ₀ z
  · let conjJEquiv : hyperbolicSurfaceGroup hg ≃* hyperbolicSurfaceGroup hg :=
      { toFun := fun γ₀ ↦ ⟨pslConjJ γ₀.1, pslConjJ_mem_hyperbolicSurfaceGroup hg γ₀.2⟩
        invFun := fun γ₀ ↦ ⟨pslConjJ γ₀.1, pslConjJ_mem_hyperbolicSurfaceGroup hg γ₀.2⟩
        left_inv := fun γ₀ ↦ Subtype.ext (pslConjJ_pslConjJ γ₀.1)
        right_inv := fun γ₀ ↦ Subtype.ext (pslConjJ_pslConjJ γ₀.1)
        map_mul' := fun a b ↦ Subtype.ext (map_mul pslConjJ a.1 b.1) }
    refine ⟨(hyperbolicSurfaceGroupMulEquiv hg).symm.trans (conjJEquiv.trans φ₀), hg,
      imaginaryAxisReflection.toHomeomorph.trans f₀, hneg, fun γ₀ z ↦ ?_⟩
    simp only [Homeomorph.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    change f₀ (imaginaryAxisReflection ((γ₀ : PSL(2, ℝ)) • z)) = _
    rw [imaginaryAxisReflection_apply, J_smul_smul, ← imaginaryAxisReflection_apply]
    simpa [φ₀, conjJEquiv] using htoFun0 (conjJEquiv γ₀) (imaginaryAxisReflection z)

/-! ### 3. Teichmüller Embedding, Orbit Surjectivity, and Stabilizer Rigidity -/

/-- Canonical injective group homomorphism `MappingClassGroup g →* BorderedMappingClassGroup g 0`
inclusion from `Out⁺(π₁(Σ_g))` into `Out(π₁(Σ_g))`. -/
def mcgToBordered (g : ℕ) : MappingClassGroup g →* BorderedMappingClassGroup g 0 :=
  QuotientGroup.map (innerAutSubgroup g) (borderedInnerAutSubgroup g 0)
    { toFun := fun ψ ↦ ⟨ψ.1, mem_pureBorderedAutSubgroup_iff.mpr ⟨true, fun i ↦ i.elim0⟩⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
    (fun _ hψ ↦ hψ)

/-- Evaluation of `mcgToBordered g` on a quotient coset representative
`ψ : orientableAutSubgroup g`. -/
theorem mcgToBordered_mk {g : ℕ} (ψ : orientableAutSubgroup g) :
    mcgToBordered g (QuotientGroup.mk ψ) =
      QuotientGroup.mk ⟨ψ.1, mem_pureBorderedAutSubgroup_iff.mpr ⟨true, fun i ↦ i.elim0⟩⟩ := by
  rfl

/-- `mcgToBordered g : MappingClassGroup g →* BorderedMappingClassGroup g 0` is injective. -/
theorem mcgToBordered_injective (g : ℕ) : Injective (mcgToBordered g) := by
  intro q₁ q₂ hq
  induction q₁ using QuotientGroup.induction_on with | H ψ₁ =>
  induction q₂ using QuotientGroup.induction_on with | H ψ₂ =>
  have hrel := QuotientGroup.eq.mp hq
  exact QuotientGroup.eq.mpr hrel

/-- `closedToBorderedTeichmuller` is equivariant with respect to `mcgToBordered g`. -/
@[simp] theorem mcgToBordered_smul {g : ℕ} (q : MappingClassGroup g) (T : TeichmullerSpace g) :
    mcgToBordered g q • closedToBorderedTeichmuller T = closedToBorderedTeichmuller (q • T) := by
  induction q using QuotientGroup.induction_on with | H ψ =>
  induction T using Quotient.inductionOn with | h S =>
  exact Quotient.sound (s := borderedTeichmullerSetoid g 0 0)
    ⟨1, by change S.group = S.group.map (MulAut.conj 1).toMonoidHom; ext a; simp, fun x ↦ by
      change (S.marking (ψ.1.symm x)).1 = 1 * (S.marking (ψ.1.symm x)).1 * 1⁻¹; simp⟩

/-- Orientation rigidity of `BorderedMappingClassGroup g 0` on `range closedToBorderedTeichmuller`:
any bordered mapping class carrying one oriented Teichmüller point to another lies in the image of
`mcgToBordered g`. -/
theorem mem_range_mcgToBordered_of_smul_eq {g : ℕ} (q : BorderedMappingClassGroup g 0)
    {T₁ T₂ : TeichmullerSpace g}
    (hq : q • closedToBorderedTeichmuller T₁ = closedToBorderedTeichmuller T₂) :
    ∃ q₀ : MappingClassGroup g, mcgToBordered g q₀ = q ∧ q₀ • T₁ = T₂ := by
  induction q using QuotientGroup.induction_on with | H ψ =>
  induction T₁ using Quotient.inductionOn with | h S₁ =>
  induction T₂ using Quotient.inductionOn with | h S₂ =>
  obtain ⟨σ, hgrp, hmark⟩ := Quotient.exact (s := borderedTeichmullerSetoid g 0 0) hq
  obtain ⟨hg, f₁, hf₁, he₁⟩ := S₁.orient
  obtain ⟨_, f₂, hf₂, he₂⟩ := S₂.orient
  set e₀ := hyperbolicSurfaceGroupMulEquiv hg
  have hψ_mem : ψ.1 ∈ orientableAutSubgroup g := by
    have hψinv_mem : ψ.1⁻¹ ∈ orientableAutSubgroup g := by
      refine Or.inl ⟨hg, f₂.trans ((Homeomorph.smul σ⁻¹).trans f₁.symm),
        hf₂.trans ((isOrientationPreservingHomeomorph_smul σ⁻¹).trans hf₁.symm), fun γ₀ z ↦ ?_⟩
      simp only [Homeomorph.trans_apply, Homeomorph.smul_apply]
      set δ₀ := e₀.symm (ψ.1⁻¹ (e₀ γ₀))
      have hm : (S₂.marking (e₀ γ₀)).1 = σ * (S₁.marking (e₀ δ₀)).1 * σ⁻¹ := by
        have hm0 : (S₂.marking (e₀ γ₀)).1 = σ * (S₁.marking (ψ.1.symm (e₀ γ₀))).1 * σ⁻¹ :=
          hmark (e₀ γ₀)
        simpa [δ₀, e₀] using hm0
      have hconj : σ⁻¹ • ((S₂.marking (e₀ γ₀)).1 • f₂ z) =
          (S₁.marking (e₀ δ₀)).1 • (σ⁻¹ • f₂ z) := by
        rw [hm, mul_smul, mul_smul, inv_smul_smul]
      rw [he₂ γ₀ z, hconj]
      exact f₁.injective (by
        rw [f₁.apply_symm_apply, he₁ δ₀ (f₁.symm (σ⁻¹ • f₂ z)), f₁.apply_symm_apply])
    simpa using (orientableAutSubgroup g).inv_mem hψinv_mem
  let q₀ : MappingClassGroup g := QuotientGroup.mk ⟨ψ.1, hψ_mem⟩
  refine ⟨q₀, rfl, Quotient.sound (s := teichmullerSetoid g) ⟨σ, hgrp, hmark⟩⟩

/-- `closedToBorderedTeichmuller : TeichmullerSpace g → BorderedTeichmullerSpace g 0 0` is a
topological embedding (`IsEmbedding`). -/
theorem closedToBorderedTeichmuller_isEmbedding (g : ℕ) :
    IsEmbedding (closedToBorderedTeichmuller (g := g)) := by
  have hind : IsInducing (closedToBorderedTeichmuller (g := g)) := by
    let f_c : TeichmullerSpace g → Quotient (frickeSetoid g 0) :=
      Quotient.lift (s := teichmullerSetoid g)
        (fun S ↦ Quotient.mk (frickeSetoid g 0) fun x ↦ (S.marking x).1)
        fun _ _ ⟨σ, _, hm⟩ ↦ Quotient.sound ⟨σ, hm⟩
    let f_b : BorderedTeichmullerSpace g 0 0 → Quotient (frickeSetoid g 0) :=
      Quotient.lift (s := borderedTeichmullerSetoid g 0 0)
        (fun S ↦ Quotient.mk (frickeSetoid g 0) fun x ↦ (S.marking x).1)
        fun _ _ ⟨σ, _, hm⟩ ↦ Quotient.sound ⟨σ, hm⟩
    rw [isInducing_iff]
    change TopologicalSpace.induced f_c inferInstance =
      TopologicalSpace.induced closedToBorderedTeichmuller
        (TopologicalSpace.induced f_b inferInstance)
    rw [induced_compose]
    congr 1
    funext T
    induction T using Quotient.inductionOn with | h S => rfl
  have hinj : Injective (closedToBorderedTeichmuller (g := g)) := by
    intro T₁ T₂ h
    induction T₁ using Quotient.inductionOn with | h S₁ =>
    induction T₂ using Quotient.inductionOn with | h S₂ =>
    obtain ⟨σ, hgrp, hmark⟩ := Quotient.exact (s := borderedTeichmullerSetoid g 0 0) h
    exact Quotient.sound (s := teichmullerSetoid g) ⟨σ, hgrp, hmark⟩
  exact ⟨hind, hinj⟩

/-- Every `BorderedMappingClassGroup g 0`-orbit in `BorderedTeichmullerSpace g 0 0` intersects
`Set.range closedToBorderedTeichmuller`. -/
theorem exists_smul_mem_range_closedToBorderedTeichmuller {g : ℕ}
    (Y : BorderedTeichmullerSpace g 0 0) :
    ∃ q : BorderedMappingClassGroup g 0,
      q • Y ∈ Set.range (closedToBorderedTeichmuller (g := g)) := by
  induction Y using Quotient.inductionOn with | h S =>
  have hΓ : IsClosedFuchsianGroup g S.group := isClosedFuchsianGroup_of_markedBorderedSurface_zero S
  obtain ⟨φ, horient⟩ := exists_isOrientationPreservingMarking hΓ
  let S' : MarkedClosedSurface g := ⟨S.group, hΓ, φ, horient⟩
  let ψ : pureBorderedAutSubgroup g 0 :=
    ⟨S.marking.trans φ.symm, mem_pureBorderedAutSubgroup_iff.mpr ⟨true, fun i ↦ i.elim0⟩⟩
  refine ⟨QuotientGroup.mk ψ, mkTeichmuller S', ?_⟩
  symm
  refine Quotient.sound (s := borderedTeichmullerSetoid g 0 0)
    ⟨1, by change S.group = S.group.map (MulAut.conj 1).toMonoidHom; ext a; simp, fun x ↦ ?_⟩
  change (S'.marking x).1 = 1 * (S.marking (ψ.1.symm x)).1 * 1⁻¹
  have hv : S.marking (ψ.1.symm x) = φ x := by
    change S.marking ((S.marking.trans φ.symm).symm x) = φ x
    simp
  rw [hv, one_mul, inv_one, mul_one]

/-- Orbifold stabilizer cardinality is preserved under `closedToBorderedTeichmuller`. -/
theorem natCard_stabilizer_closedToBorderedTeichmuller {g : ℕ} (T : TeichmullerSpace g) :
    Nat.card (MulAction.stabilizer (BorderedMappingClassGroup g 0)
      (closedToBorderedTeichmuller T)) =
    Nat.card (MulAction.stabilizer (MappingClassGroup g) T) := by
  let e : MulAction.stabilizer (MappingClassGroup g) T ≃
      MulAction.stabilizer (BorderedMappingClassGroup g 0) (closedToBorderedTeichmuller T) :=
    Equiv.ofBijective
      (fun q ↦ ⟨mcgToBordered g q.1, by
        rw [MulAction.mem_stabilizer_iff, mcgToBordered_smul, q.2]⟩)
      ⟨fun q₁ q₂ h ↦ Subtype.ext (mcgToBordered_injective g (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ ↦ by
        obtain ⟨q₀, rfl, hq₀⟩ := mem_range_mcgToBordered_of_smul_eq q hq
        exact ⟨⟨q₀, hq₀⟩, rfl⟩⟩
  exact (Nat.card_congr e).symm

private lemma closedToBorderedModuli_mk {g : ℕ} (T : TeichmullerSpace g) :
    closedToBorderedModuli (Quotient.mk (orbitRel (MappingClassGroup g) (TeichmullerSpace g)) T) =
      Quotient.mk (orbitRel (BorderedMappingClassGroup g 0) (BorderedTeichmullerSpace g 0 0))
        (closedToBorderedTeichmuller T) := by
  set X : ModuliSpace g := Quotient.mk (orbitRel (MappingClassGroup g) (TeichmullerSpace g)) T
  have hrep : Quotient.mk (orbitRel (MappingClassGroup g) (TeichmullerSpace g))
      (mkTeichmuller (moduliMarkedRep X)) = X := mkModuli_moduliMarkedRep X
  obtain ⟨q, hq⟩ := Quotient.exact hrep
  have hq' : q • T = mkTeichmuller (moduliMarkedRep X) := hq
  change Quotient.mk _ (closedToBorderedTeichmuller (mkTeichmuller (moduliMarkedRep X))) =
    Quotient.mk _ (closedToBorderedTeichmuller T)
  exact Quotient.sound ⟨mcgToBordered g q, by
    change mcgToBordered g q • closedToBorderedTeichmuller T = _
    rw [mcgToBordered_smul, hq']⟩

/-- The canonical map `closedToBorderedModuli : ModuliSpace g → BorderedModuliSpace g 0 0` is
bijective. -/
theorem closedToBorderedModuli_bijective (g : ℕ) :
    Bijective (closedToBorderedModuli (g := g)) := by
  constructor
  · intro X₁ X₂ h
    induction X₁ using Quotient.inductionOn with | h T₁ =>
    induction X₂ using Quotient.inductionOn with | h T₂ =>
    rw [closedToBorderedModuli_mk, closedToBorderedModuli_mk] at h
    obtain ⟨q, hq⟩ := Quotient.exact h
    obtain ⟨q₀, -, hq₀⟩ := mem_range_mcgToBordered_of_smul_eq q hq
    exact Quotient.sound ⟨q₀, hq₀⟩
  · intro Z
    induction Z using Quotient.inductionOn with | h Y =>
    obtain ⟨q, T, hT⟩ := exists_smul_mem_range_closedToBorderedTeichmuller Y
    refine ⟨Quotient.mk _ T, ?_⟩
    rw [closedToBorderedModuli_mk]
    exact Quotient.sound ⟨q, hT.symm⟩

/-! ### 4. Open Embedding via Invariance of Domain and Volume Equality -/

private lemma continuous_smul_borderedTeichmuller {g : ℕ} (q : BorderedMappingClassGroup g 0) :
    Continuous (fun Y : BorderedTeichmullerSpace g 0 0 ↦ q • Y) := by
  induction q using QuotientGroup.induction_on with | H ψ =>
  let toFricke : BorderedTeichmullerSpace g 0 0 → Quotient (frickeSetoid g 0) :=
    Quotient.lift (s := borderedTeichmullerSetoid g 0 0)
      (fun S : MarkedBorderedSurface g 0 0 ↦
        Quotient.mk (frickeSetoid g 0) fun x ↦ (S.marking x).1)
      fun _ _ ⟨σ, _, hm⟩ ↦ Quotient.sound ⟨σ, hm⟩
  let actFricke : Quotient (frickeSetoid g 0) → Quotient (frickeSetoid g 0) :=
    Quotient.lift (s := frickeSetoid g 0)
      (fun ρ : Orientable g 0 → PSL(2, ℝ) ↦
        Quotient.mk (frickeSetoid g 0) (fun x ↦ ρ (ψ.1.symm x)))
      fun _ _ ⟨σ, hm⟩ ↦ Quotient.sound ⟨σ, fun x ↦ hm (ψ.1.symm x)⟩
  have hcomp : toFricke ∘ (fun Y : BorderedTeichmullerSpace g 0 0 ↦
      (QuotientGroup.mk ψ : BorderedMappingClassGroup g 0) • Y) = actFricke ∘ toFricke := by
    funext Y
    induction Y using Quotient.inductionOn with | h S => rfl
  have hact_cont : Continuous actFricke :=
    Continuous.quotient_lift
      (continuous_quotient_mk'.comp (continuous_pi fun x ↦ continuous_apply (ψ.1.symm x))) _
  refine continuous_induced_rng.mpr ?_
  change Continuous (toFricke ∘ _)
  rw [hcomp]
  exact hact_cont.comp continuous_induced_dom

private def borderedSmulHomeomorph {g : ℕ} (q : BorderedMappingClassGroup g 0) :
    BorderedTeichmullerSpace g 0 0 ≃ₜ BorderedTeichmullerSpace g 0 0 where
  toFun Y := q • Y
  invFun Y := q⁻¹ • Y
  left_inv Y := inv_smul_smul q Y
  right_inv Y := smul_inv_smul q Y
  continuous_toFun := continuous_smul_borderedTeichmuller q
  continuous_invFun := continuous_smul_borderedTeichmuller q⁻¹

private def fnCoordHomeomorphEuclidean (g : ℕ) :
    FNCoord g 0 ≃ₜ EuclideanSpace ℝ (Fin (fnDim g 0) ⊕ Fin (fnDim g 0)) :=
  { toFun := fun p ↦ (EuclideanSpace.equiv (Fin (fnDim g 0) ⊕ Fin (fnDim g 0)) ℝ).symm
      (Sum.elim p.1 p.2)
    invFun := fun v ↦ (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i))
    left_inv := fun ⟨ℓ, τ⟩ ↦ by ext i <;> rfl
    right_inv := fun v ↦ by
      ext x; cases x <;> rfl
    continuous_toFun := (EuclideanSpace.equiv _ ℝ).symm.continuous.comp
      (continuous_pi fun x ↦ by
        cases x with
        | inl i => exact (continuous_apply i).comp continuous_fst
        | inr i => exact (continuous_apply i).comp continuous_snd)
    continuous_invFun :=
      (continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp
        (EuclideanSpace.equiv _ ℝ).continuous).prodMk
      (continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp
        (EuclideanSpace.equiv _ ℝ).continuous) }

private lemma isOpen_fnPositiveOctant (g : ℕ) : IsOpen (fnPositiveOctant g 0) := by
  have heq : fnPositiveOctant g 0 =
      ⋂ i : Fin (fnDim g 0), {p : FNCoord g 0 | 0 < p.1 i} := by
    ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact Iff.rfl
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)

private lemma closedToBorderedTeichmuller_isOpenEmbedding {g : ℕ}
    {ν_c : Measure (ModuliSpace g)} (hν_c : IsWolpertClosedMeasure g ν_c)
    {ν_b : Measure (BorderedModuliSpace g 0 0)} (hν_b : IsWolpertModuliMeasure g 0 0 ν_b) :
    IsOpenEmbedding (closedToBorderedTeichmuller (g := g)) := by
  obtain ⟨⟨γ_c, e_c, -, -, -⟩, -⟩ := hν_c
  obtain ⟨⟨γ_b, e_b, D_b, he_b, hDb_sub, hDb_tr⟩, -⟩ := hν_b
  have he_b_open : IsOpenEmbedding e_b := he_b.2.2.1
  have hι_emb : IsEmbedding (closedToBorderedTeichmuller (g := g)) :=
    closedToBorderedTeichmuller_isEmbedding g
  refine ⟨hι_emb, ?_⟩
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨T, rfl⟩
  obtain ⟨Y₀, ⟨hY₀D, ⟨q, hq⟩⟩, -⟩ := hDb_tr.2 (closedToBorderedTeichmuller T)
  have hq' : q • closedToBorderedTeichmuller T = Y₀ := hq
  have hY₀_range : Y₀ ∈ Set.range e_b := hDb_sub hY₀D
  let hq_homeo : BorderedTeichmullerSpace g 0 0 ≃ₜ BorderedTeichmullerSpace g 0 0 :=
    borderedSmulHomeomorph q⁻¹
  let e_b' : fnPositiveOctant g 0 → BorderedTeichmullerSpace g 0 0 := hq_homeo ∘ e_b
  have he_b'_open : IsOpenEmbedding e_b' := hq_homeo.isOpenEmbedding.comp he_b_open
  let U : Set (BorderedTeichmullerSpace g 0 0) := Set.range e_b'
  have hU_open : IsOpen U := he_b'_open.isOpen_range
  have hT_mem_U : closedToBorderedTeichmuller T ∈ U := by
    obtain ⟨p₀, hp₀⟩ := hY₀_range
    refine ⟨p₀, ?_⟩
    change q⁻¹ • e_b p₀ = closedToBorderedTeichmuller T
    rw [hp₀, ← hq', inv_smul_smul]
  let E := EuclideanSpace ℝ (Fin (fnDim g 0) ⊕ Fin (fnDim g 0))
  let hE : FNCoord g 0 ≃ₜ E := fnCoordHomeomorphEuclidean g
  let O_E : Set E := hE '' fnPositiveOctant g 0
  have hO_E_open : IsOpen O_E := hE.isOpenMap _ (isOpen_fnPositiveOctant g)
  let hOctE : fnPositiveOctant g 0 ≃ₜ O_E := hE.image (fnPositiveOctant g 0)
  let e_bE : O_E ≃ₜ U := hOctE.symm.trans (he_b'_open.isEmbedding.toHomeomorph)
  let W_oct : Set (fnPositiveOctant g 0) := (closedToBorderedTeichmuller ∘ e_c) ⁻¹' U
  have hW_oct_open : IsOpen W_oct :=
    hU_open.preimage (hι_emb.continuous.comp e_c.continuous)
  let W_E : Set E := Subtype.val '' (hOctE '' W_oct)
  have hW_E_open : IsOpen W_E :=
    hO_E_open.isOpenMap_subtype_val _ (hOctE.isOpenMap _ hW_oct_open)
  have hW_E_sub : W_E ⊆ O_E := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hW_oct_mem (v : W_E) : hOctE.symm ⟨v.1, hW_E_sub v.2⟩ ∈ W_oct := by
    rcases v.2 with ⟨y, ⟨p, hp, rfl⟩, hy⟩
    have hyeq : (⟨v.1, hW_E_sub v.2⟩ : O_E) = hOctE p := Subtype.ext hy.symm
    rw [hyeq, hOctE.symm_apply_apply]
    exact hp
  let F : W_E → E := fun v ↦
    (e_bE.symm ⟨closedToBorderedTeichmuller (e_c (hOctE.symm ⟨v.1, hW_E_sub v.2⟩)),
      hW_oct_mem v⟩).1
  have hF_cont : Continuous F := by
    refine continuous_subtype_val.comp (e_bE.symm.continuous.comp ?_)
    exact (hι_emb.continuous.comp (e_c.continuous.comp
      (hOctE.symm.continuous.comp (continuous_subtype_val.subtype_mk _)))).subtype_mk _
  have hF_inj : Injective F := by
    intro v₁ v₂ hv
    have h1 := e_bE.symm.injective (Subtype.ext hv)
    have h2 : closedToBorderedTeichmuller (e_c (hOctE.symm ⟨v₁.1, hW_E_sub v₁.2⟩)) =
        closedToBorderedTeichmuller (e_c (hOctE.symm ⟨v₂.1, hW_E_sub v₂.2⟩)) :=
      congrArg Subtype.val h1
    have h3 : (⟨v₁.1, hW_E_sub v₁.2⟩ : O_E) = ⟨v₂.1, hW_E_sub v₂.2⟩ :=
      hOctE.symm.injective (e_c.injective (hι_emb.injective h2))
    exact Subtype.ext (congrArg (fun x : O_E ↦ x.1) h3)
  have hrangeF_open : IsOpen (Set.range F) :=
    isOpen_range_of_continuous_injective_subtype hW_E_open hF_cont hF_inj
  have hrangeF_eq : Set.range F =
      Subtype.val '' (e_bE.symm '' {u : U | u.1 ∈ Set.range closedToBorderedTeichmuller}) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨e_bE.symm ⟨closedToBorderedTeichmuller (e_c (hOctE.symm ⟨v.1, hW_E_sub v.2⟩)),
        hW_oct_mem v⟩, ⟨⟨_, hW_oct_mem v⟩, ⟨_, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨⟨u, huU⟩, ⟨T', hT'⟩, hy⟩, rfl⟩
      let p : fnPositiveOctant g 0 := e_c.symm T'
      have hpW : p ∈ W_oct := by
        change closedToBorderedTeichmuller (e_c (e_c.symm T')) ∈ U
        rw [e_c.apply_symm_apply, hT']; exact huU
      let v : W_E := ⟨(hOctE p).1, ⟨hOctE p, ⟨p, hpW, rfl⟩, rfl⟩⟩
      refine ⟨v, ?_⟩
      have harg : (⟨closedToBorderedTeichmuller (e_c (hOctE.symm ⟨v.1, hW_E_sub v.2⟩)),
          hW_oct_mem v⟩ : U) = ⟨u, huU⟩ := Subtype.ext (by
        change closedToBorderedTeichmuller (e_c (hOctE.symm (hOctE p))) = u
        rw [hOctE.symm_apply_apply, e_c.apply_symm_apply, hT'])
      change (e_bE.symm ⟨closedToBorderedTeichmuller (e_c (hOctE.symm ⟨v.1, hW_E_sub v.2⟩)),
        hW_oct_mem v⟩).1 = y.1
      rw [harg, hy]
  have hsub_open : IsOpen {u : U | u.1 ∈ Set.range (closedToBorderedTeichmuller (g := g))} := by
    have hpre : IsOpen ((Subtype.val : O_E → E) ⁻¹' Set.range F) :=
      hrangeF_open.preimage continuous_subtype_val
    have hpre_eq : (Subtype.val : O_E → E) ⁻¹' Set.range F =
        e_bE.symm '' {u : U | u.1 ∈ Set.range closedToBorderedTeichmuller} := by
      rw [hrangeF_eq]
      ext y; simp
    rw [hpre_eq] at hpre
    have h1 := e_bE.isOpenMap _ hpre
    have himg : e_bE '' (e_bE.symm '' {u : U | u.1 ∈ Set.range closedToBorderedTeichmuller}) =
        {u : U | u.1 ∈ Set.range closedToBorderedTeichmuller} := by
      ext u; simp [Set.image_image]
    rwa [himg] at h1
  refine ⟨U ∩ Set.range closedToBorderedTeichmuller, Set.inter_subset_right, ?_,
    ⟨hT_mem_U, ⟨T, rfl⟩⟩⟩
  have heq : (Subtype.val : U → BorderedTeichmullerSpace g 0 0) ''
      {u : U | u.1 ∈ Set.range closedToBorderedTeichmuller} =
      U ∩ Set.range closedToBorderedTeichmuller := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [← heq]
  exact hU_open.isOpenMap_subtype_val _ hsub_open

private def closedToBorderedModuliHomeomorph {g : ℕ}
    (hι_open : IsOpenEmbedding (closedToBorderedTeichmuller (g := g))) :
    ModuliSpace g ≃ₜ BorderedModuliSpace g 0 0 :=
  let π_c : TeichmullerSpace g → ModuliSpace g :=
    Quotient.mk (orbitRel (MappingClassGroup g) (TeichmullerSpace g))
  let π_b : BorderedTeichmullerSpace g 0 0 → BorderedModuliSpace g 0 0 :=
    Quotient.mk (orbitRel (BorderedMappingClassGroup g 0) (BorderedTeichmullerSpace g 0 0))
  have hΦ_comp : closedToBorderedModuli ∘ π_c = π_b ∘ closedToBorderedTeichmuller :=
    funext fun T ↦ closedToBorderedModuli_mk T
  have hπc_quot : IsQuotientMap π_c := isQuotientMap_quotient_mk'
  have hπb_quot : IsQuotientMap π_b := isQuotientMap_quotient_mk'
  have hΦ_cont : Continuous (closedToBorderedModuli (g := g)) := by
    rw [hπc_quot.continuous_iff, hΦ_comp]
    exact continuous_quotient_mk'.comp hι_open.continuous
  have hΦ_open : IsOpenMap (closedToBorderedModuli (g := g)) := by
    intro U hU
    rw [← hπb_quot.isOpen_preimage]
    have hpre : π_b ⁻¹' (closedToBorderedModuli '' U) =
        ⋃ q : BorderedMappingClassGroup g 0,
          (borderedSmulHomeomorph q) '' (closedToBorderedTeichmuller '' (π_c ⁻¹' U)) := by
      ext Y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨X, hXU, hXeq⟩
        induction X using Quotient.inductionOn with | h T =>
        rw [closedToBorderedModuli_mk] at hXeq
        obtain ⟨q, hq⟩ := Quotient.exact hXeq
        exact ⟨q⁻¹, closedToBorderedTeichmuller T, ⟨T, hXU, rfl⟩,
          by change q⁻¹ • closedToBorderedTeichmuller T = Y; rw [inv_smul_eq_iff]; exact hq.symm⟩
      · rintro ⟨q, _, ⟨T, hTU, rfl⟩, hYeq⟩
        refine ⟨π_c T, hTU, ?_⟩
        rw [closedToBorderedModuli_mk]
        exact Quotient.sound ⟨q⁻¹, by
          change q⁻¹ • Y = closedToBorderedTeichmuller T
          rw [inv_smul_eq_iff]
          exact hYeq.symm⟩
    rw [hpre]
    exact isOpen_iUnion fun q ↦
      (borderedSmulHomeomorph q).isOpenMap _
        (hι_open.isOpenMap _ (hU.preimage continuous_quotient_mk'))
  let eΦ : ModuliSpace g ≃ BorderedModuliSpace g 0 0 :=
    Equiv.ofBijective closedToBorderedModuli (closedToBorderedModuli_bijective g)
  { toEquiv := eΦ
    continuous_toFun := hΦ_cont
    continuous_invFun := continuous_def.mpr fun U hU ↦ by
      change IsOpen (eΦ.symm ⁻¹' U)
      have hpre : eΦ.symm ⁻¹' U = closedToBorderedModuli '' U := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        refine ⟨fun hy ↦ ⟨eΦ.symm y, hy, eΦ.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
        have hxe : eΦ x = y := hxy
        rw [← hxe, eΦ.symm_apply_apply]
        exact hx
      rw [hpre]
      exact hΦ_open U hU }

private lemma fnClosedPushforward_map_closedToBorderedModuli {g : ℕ}
    (hι_open : IsOpenEmbedding (closedToBorderedTeichmuller (g := g)))
    (γ : Fin (fnDim g 0) → EssentialCurve g 0)
    (e_c : fnPositiveOctant g 0 ≃ₜ TeichmullerSpace g) (D_c : Set (TeichmullerSpace g))
    (he_c : IsClosedFenchelNielsenChart g γ e_c)
    (hD_c : IsMeasurableOrbitTransversal (G := MappingClassGroup g) D_c) :
    IsFenchelNielsenChart g 0 0 γ (closedToBorderedTeichmuller ∘ e_c) ∧
      (closedToBorderedTeichmuller '' D_c) ⊆ Set.range (closedToBorderedTeichmuller ∘ e_c) ∧
      IsMeasurableOrbitTransversal (G := BorderedMappingClassGroup g 0)
        (closedToBorderedTeichmuller '' D_c) ∧
      (fnClosedPushforward e_c D_c).map (closedToBorderedModuliHomeomorph hι_open) =
        fnModuliPushforward (closedToBorderedTeichmuller ∘ e_c)
          (closedToBorderedTeichmuller '' D_c) := by
  have hι_meas : MeasurableEmbedding (closedToBorderedTeichmuller (g := g)) :=
    hι_open.measurableEmbedding
  let e_b : fnPositiveOctant g 0 → BorderedTeichmullerSpace g 0 0 :=
    closedToBorderedTeichmuller ∘ e_c
  let D_b : Set (BorderedTeichmullerSpace g 0 0) := closedToBorderedTeichmuller '' D_c
  have he_b_chart : IsFenchelNielsenChart g 0 0 γ e_b := by
    obtain ⟨_, hpants, hlen, htwists⟩ := he_c
    refine ⟨hpants, fun k ↦ k.elim0, hι_open.comp e_c.isOpenEmbedding, hlen, fun i ↦ ?_⟩
    obtain ⟨δ_i, ψ_i, hmk_i, hshift_i, β_i, c_i, A_i, B_i, t0_i, hβs, hβp, hβd, hdehn, hA, hcos⟩ :=
      htwists i
    let ψ_i' : pureBorderedAutSubgroup g 0 :=
      ⟨ψ_i.1, mem_pureBorderedAutSubgroup_iff.mpr ⟨true, fun k ↦ k.elim0⟩⟩
    refine ⟨mcgToBordered g δ_i, ψ_i', ?_, fun p ↦ ?_,
      β_i, c_i, A_i, B_i, t0_i, hβs, hβp, hβd, hdehn, hA, hcos⟩
    · rw [← hmk_i]; rfl
    · change mcgToBordered g δ_i • closedToBorderedTeichmuller (e_c p) =
        closedToBorderedTeichmuller (e_c (fnCoordShiftTwist p i))
      rw [mcgToBordered_smul, hshift_i p]
  have hD_b_sub : D_b ⊆ Set.range e_b := by
    rintro _ ⟨T, -, rfl⟩
    exact ⟨e_c.symm T, by simp [e_b]⟩
  have hD_b_tr : IsMeasurableOrbitTransversal (G := BorderedMappingClassGroup g 0) D_b := by
    refine ⟨hι_meas.measurableSet_image.mpr hD_c.1, fun Y ↦ ?_⟩
    obtain ⟨q₁, T₁, hT₁⟩ := exists_smul_mem_range_closedToBorderedTeichmuller Y
    obtain ⟨T₀, ⟨hT₀D, ⟨q₂, hq₂⟩⟩, hT₀_uniq⟩ := hD_c.2 T₁
    have hq₂' : q₂ • T₁ = T₀ := hq₂
    refine ⟨closedToBorderedTeichmuller T₀, ⟨⟨T₀, hT₀D, rfl⟩,
      ⟨mcgToBordered g q₂ * q₁, ?_⟩⟩, ?_⟩
    · change (mcgToBordered g q₂ * q₁) • Y = closedToBorderedTeichmuller T₀
      rw [mul_smul, ← hT₁, mcgToBordered_smul, hq₂']
    · rintro _ ⟨⟨T', hT'D, rfl⟩, ⟨q', hq'⟩⟩
      have hq'' : q' • Y = closedToBorderedTeichmuller T' := hq'
      have hqrel : (q' * q₁⁻¹) • closedToBorderedTeichmuller T₁ =
          closedToBorderedTeichmuller T' := by
        rw [mul_smul, hT₁, inv_smul_smul, hq'']
      obtain ⟨q₀, -, hq₀⟩ := mem_range_mcgToBordered_of_smul_eq (q' * q₁⁻¹) hqrel
      exact congrArg closedToBorderedTeichmuller (hT₀_uniq T' ⟨hT'D, ⟨q₀, hq₀⟩⟩)
  let Φ : ModuliSpace g ≃ₜ BorderedModuliSpace g 0 0 := closedToBorderedModuliHomeomorph hι_open
  have hΦ_meas : MeasurableEmbedding Φ := Φ.measurableEmbedding
  set π_c : TeichmullerSpace g → ModuliSpace g :=
    Quotient.mk (orbitRel (MappingClassGroup g) (TeichmullerSpace g))
  set π_b : BorderedTeichmullerSpace g 0 0 → BorderedModuliSpace g 0 0 :=
    Quotient.mk (orbitRel (BorderedMappingClassGroup g 0) (BorderedTeichmullerSpace g 0 0))
  have hΦ_comp : (Φ : ModuliSpace g → BorderedModuliSpace g 0 0) ∘ π_c =
      π_b ∘ closedToBorderedTeichmuller :=
    funext fun T ↦ closedToBorderedModuli_mk T
  set μ₀ : Measure (fnPositiveOctant g 0) :=
    Measure.comap (Subtype.val : fnPositiveOctant g 0 → FNCoord g 0) volume
  set μ_c : Measure (TeichmullerSpace g) := μ₀.map e_c
  set μ_b : Measure (BorderedTeichmullerSpace g 0 0) := μ₀.map e_b
  have hμb_eq : μ_b = μ_c.map closedToBorderedTeichmuller :=
    (Measure.map_map hι_open.continuous.measurable e_c.continuous.measurable).symm
  have hrestrict : μ_b.restrict D_b = (μ_c.restrict D_c).map closedToBorderedTeichmuller := by
    rw [hμb_eq, Measure.restrict_map hι_meas.measurable (hι_meas.measurableSet_image.mpr hD_c.1),
      Set.preimage_image_eq D_c hι_open.injective]
  have hπ_c_meas : Measurable π_c := continuous_quotient_mk'.borel_measurable
  have hπ_b_meas : Measurable π_b := continuous_quotient_mk'.borel_measurable
  have hmap_eq : (μ_b.restrict D_b).map π_b = ((μ_c.restrict D_c).map π_c).map Φ := by
    rw [hrestrict, Measure.map_map hπ_b_meas hι_meas.measurable, ← hΦ_comp]
    exact (Measure.map_map hΦ_meas.measurable hπ_c_meas).symm
  refine ⟨he_b_chart, hD_b_sub, hD_b_tr, ?_⟩
  ext s hs
  rw [Measure.map_apply hΦ_meas.measurable hs]
  change (((μ_c.restrict D_c).map π_c).withDensity fun q ↦
      (Nat.card (MulAction.stabilizer (MappingClassGroup g) (Quotient.out q)) : ℝ≥0∞)⁻¹)
      (Φ ⁻¹' s) =
    (((μ_b.restrict D_b).map π_b).withDensity fun q ↦
      (Nat.card (MulAction.stabilizer (BorderedMappingClassGroup g 0) (Quotient.out q)) :
        ℝ≥0∞)⁻¹) s
  rw [MeasureTheory.withDensity_apply _ (hs.preimage hΦ_meas.measurable),
    MeasureTheory.withDensity_apply _ hs, hmap_eq,
    Measure.restrict_map hΦ_meas.measurable hs]
  change _ = ∫⁻ y, (Nat.card (MulAction.stabilizer (BorderedMappingClassGroup g 0)
      (Quotient.out y)) : ℝ≥0∞)⁻¹
        ∂(Measure.map Φ.toMeasurableEquiv (((μ_c.restrict D_c).map π_c).restrict (Φ ⁻¹' s)))
  rw [MeasureTheory.lintegral_map_equiv]
  refine MeasureTheory.lintegral_congr fun X ↦ ?_
  have hXout : π_c (Quotient.out X) = X := Quotient.out_eq X
  have hΦX : Φ.toMeasurableEquiv X = π_b (closedToBorderedTeichmuller (Quotient.out X)) := by
    change closedToBorderedModuli X = _
    conv_lhs => rw [← hXout]
    exact closedToBorderedModuli_mk (Quotient.out X)
  rw [hΦX, natCard_stabilizer_orbitRel_out, natCard_stabilizer_closedToBorderedTeichmuller]

/-- **Closed-to-unpunctured Weil–Petersson volume identity (under standard Lean axioms)**:
for every `g : ℕ`, whenever Wolpert symplectic measures exist on both `ModuliSpace g` and
`BorderedModuliSpace g 0 0`, the closed volume `wpClosedVolume g` equals the zero-cusp volume
`wpCuspVolume g 0`. -/
theorem wpClosedVolume_eq_wpCuspVolume_of_isWolpert {g : ℕ}
    {ν_c : Measure (ModuliSpace g)} (hν_c : IsWolpertClosedMeasure g ν_c)
    {ν_b : Measure (BorderedModuliSpace g 0 0)} (hν_b : IsWolpertModuliMeasure g 0 0 ν_b) :
    wpClosedVolume g = wpCuspVolume g 0 := by
  have hwp_c : wpMeasure g = ν_c := wpMeasure_eq_of_isWolpertClosedMeasure hν_c
  have hwp_b : wpModuliMeasure g 0 0 = ν_b := wpModuliMeasure_eq_of_isWolpertModuliMeasure hν_b
  have hι_open : IsOpenEmbedding (closedToBorderedTeichmuller (g := g)) :=
    closedToBorderedTeichmuller_isOpenEmbedding hν_c hν_b
  obtain ⟨⟨γ, e_c, D_c, he_c, hD_c⟩, hν_c_eq⟩ := hν_c
  obtain ⟨he_b, hD_b_sub, hD_b_tr, hmap⟩ :=
    fnClosedPushforward_map_closedToBorderedModuli hι_open γ e_c D_c he_c hD_c
  have hclosed_eq : fnClosedPushforward e_c D_c = ν_c := hν_c_eq γ e_c D_c he_c hD_c
  have hbordered_eq :
      fnModuliPushforward (closedToBorderedTeichmuller ∘ e_c)
        (closedToBorderedTeichmuller '' D_c) = ν_b :=
    hν_b.2 γ _ _ he_b hD_b_sub hD_b_tr
  change (wpMeasure g Set.univ).toReal = (wpModuliMeasure g 0 0 Set.univ).toReal
  rw [hwp_c, hwp_b, ← hclosed_eq, ← hbordered_eq, ← hmap,
    Measure.map_apply (closedToBorderedModuliHomeomorph hι_open).continuous.measurable
      MeasurableSet.univ, Set.preimage_univ]

/-- Global Fenchel–Nielsen length-twist chart on `BorderedTeichmullerSpace g n L` that additionally
covers the oriented closed Teichmüller component `Set.range closedToBorderedTeichmuller` when
`n = 0`. -/
@[expose] def IsGlobalFenchelNielsenChart (g n : ℕ) (L : Fin n → ℝ)
    (γ : Fin (fnDim g n) → EssentialCurve g n)
    (e : fnPositiveOctant g n → BorderedTeichmullerSpace g n L) : Prop :=
  match n, L, γ, e with
  | 0, L, γ, e =>
    IsFenchelNielsenChart g 0 L γ e ∧
      Set.range e =
        (Subsingleton.elim (0 : Fin 0 → ℝ) L) ▸ Set.range (closedToBorderedTeichmuller (g := g))
  | n + 1, L, γ, e => IsFenchelNielsenChart g (n + 1) L γ e

/-- Wolpert's canonical global Fenchel–Nielsen symplectic measure predicate on
`BorderedModuliSpace g n L`, strengthening `IsWolpertModuliMeasure` with a global chart covering
`Set.range closedToBorderedTeichmuller` at `n = 0`. -/
@[expose] def IsWolpertGlobalMeasure (g n : ℕ) (L : Fin n → ℝ)
    (ν : Measure (BorderedModuliSpace g n L)) : Prop :=
  (∃ γ e D, IsGlobalFenchelNielsenChart g n L γ e ∧ D ⊆ Set.range e ∧
    IsMeasurableOrbitTransversal (G := BorderedMappingClassGroup g n) D) ∧
    ∀ γ e D, IsFenchelNielsenChart g n L γ e → D ⊆ Set.range e →
      IsMeasurableOrbitTransversal (G := BorderedMappingClassGroup g n) D →
      fnModuliPushforward e D = ν

/-- Every measure satisfying `IsWolpertGlobalMeasure g n L ν` satisfies
`IsWolpertModuliMeasure g n L ν`. -/
theorem isWolpertModuliMeasure_of_isWolpertGlobalMeasure {g n : ℕ} {L : Fin n → ℝ}
    {ν : Measure (BorderedModuliSpace g n L)} (hν : IsWolpertGlobalMeasure g n L ν) :
    IsWolpertModuliMeasure g n L ν := by
  refine ⟨?_, hν.2⟩
  obtain ⟨γ, e, D, he, hD_sub, hD_tr⟩ := hν.1
  cases n with
  | zero => exact ⟨γ, e, D, he.1, hD_sub, hD_tr⟩
  | succ m => exact ⟨γ, e, D, he, hD_sub, hD_tr⟩

private lemma mulAut_conj_mem_orientableAutSubgroup {g : ℕ} (hg : 2 ≤ g) (x : Orientable g 0) :
    MulAut.conj x ∈ orientableAutSubgroup g := by
  set e₀ := hyperbolicSurfaceGroupMulEquiv hg
  refine Or.inl ⟨hg, Homeomorph.smul (e₀.symm x).1, isOrientationPreservingHomeomorph_smul _,
    fun γ₀ z ↦ ?_⟩
  simp only [Homeomorph.smul_apply, MulAut.conj_apply, map_mul, map_inv,
    MulEquiv.symm_apply_apply]
  change (e₀.symm x).1 • (γ₀.1 • z) =
    ((e₀.symm x).1 * γ₀.1 * (e₀.symm x).1⁻¹) • ((e₀.symm x).1 • z)
  rw [mul_smul, mul_smul, inv_smul_smul]

/-- **Closed-surface Wolpert measure lift (under standard Lean axioms)**: for `2 ≤ g`, a global
Wolpert measure on `BorderedModuliSpace g 0 0` lifts via `closedToBorderedTeichmuller` to
`IsWolpertClosedMeasure g (wpMeasure g)`. -/
theorem isWolpertClosedMeasure_of_isWolpertGlobalMeasure_zero {g : ℕ} (hg : 2 ≤ g)
    {ν : Measure (BorderedModuliSpace g 0 0)} (hν : IsWolpertGlobalMeasure g 0 0 ν) :
    IsWolpertClosedMeasure g (wpMeasure g) := by
  obtain ⟨⟨γ₀, e₀, D₀, ⟨he₀, hrange₀⟩, hD₀_sub, hD₀_tr⟩, hν_eq⟩ := hν
  have hrange₀' : Set.range e₀ = Set.range (closedToBorderedTeichmuller (g := g)) := hrange₀
  have he₀_open : IsOpenEmbedding e₀ := he₀.2.2.1
  have hι_open : IsOpenEmbedding (closedToBorderedTeichmuller (g := g)) :=
    ⟨closedToBorderedTeichmuller_isEmbedding g, hrange₀' ▸ he₀_open.isOpen_range⟩
  -- Lift `e₀ : fnPositiveOctant g 0 → BorderedTeichmullerSpace g 0 0` to a homeomorphism
  -- `e_c₀ : fnPositiveOctant g 0 ≃ₜ TeichmullerSpace g`.
  let toClosed : fnPositiveOctant g 0 → TeichmullerSpace g := fun p ↦
    Classical.choose (hrange₀' ▸ Set.mem_range_self p)
  have htoClosed : ∀ p, closedToBorderedTeichmuller (toClosed p) = e₀ p := fun p ↦
    Classical.choose_spec (hrange₀' ▸ Set.mem_range_self p)
  have htoClosed_bij : Bijective toClosed := by
    refine ⟨fun p₁ p₂ h ↦ he₀_open.injective (by rw [← htoClosed p₁, ← htoClosed p₂, h]),
      fun T ↦ ?_⟩
    obtain ⟨p, hp⟩ : closedToBorderedTeichmuller T ∈ Set.range e₀ :=
      hrange₀'.symm ▸ Set.mem_range_self T
    exact ⟨p, hι_open.injective ((htoClosed p).trans hp)⟩
  let e_c₀ : fnPositiveOctant g 0 ≃ₜ TeichmullerSpace g :=
    { toEquiv := Equiv.ofBijective toClosed htoClosed_bij
      continuous_toFun := hι_open.isInducing.continuous_iff.mpr (by
        have hcomp : closedToBorderedTeichmuller ∘
            (Equiv.ofBijective toClosed htoClosed_bij).toFun = e₀ := funext htoClosed
        exact hcomp ▸ he₀_open.continuous)
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        change IsOpen ((Equiv.ofBijective toClosed htoClosed_bij).symm ⁻¹' U)
        have hpre : (Equiv.ofBijective toClosed htoClosed_bij).symm ⁻¹' U =
            closedToBorderedTeichmuller ⁻¹' (e₀ '' U) := by
          ext T
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · intro hT
            refine ⟨(Equiv.ofBijective toClosed htoClosed_bij).symm T, hT, ?_⟩
            rw [← htoClosed]
            exact congrArg closedToBorderedTeichmuller
              ((Equiv.ofBijective toClosed htoClosed_bij).apply_symm_apply T)
          · rintro ⟨p, hpU, hpT⟩
            have hp_eq : toClosed p = T := hι_open.injective ((htoClosed p).trans hpT)
            have hsymm : (Equiv.ofBijective toClosed htoClosed_bij).symm T = p := by
              rw [← hp_eq]
              exact (Equiv.ofBijective toClosed htoClosed_bij).symm_apply_apply p
            rwa [hsymm]
        rw [hpre]
        exact (he₀_open.isOpenMap U hU).preimage hι_open.continuous }
  have he_c₀_comp : ∀ p, closedToBorderedTeichmuller (e_c₀ p) = e₀ p := htoClosed
  have he_c₀_chart : IsClosedFenchelNielsenChart g γ₀ e_c₀ := by
    obtain ⟨hpants, -, -, hlen, htwists⟩ := he₀
    refine ⟨hg, hpants, fun p i ↦ by rw [he_c₀_comp]; exact hlen p i, fun i ↦ ?_⟩
    obtain ⟨δ_i, ψ_i, hmk_i, hshift_i, β_i, c_i, A_i, B_i, t0_i, hβs, hβp, hβd, hdehn, hA, hcos⟩ :=
      htwists i
    let p₀ : fnPositiveOctant g 0 := ⟨(fun _ ↦ 1, fun _ ↦ 0), fun _ ↦ zero_lt_one⟩
    have hsmul₀ : δ_i • closedToBorderedTeichmuller (e_c₀ p₀) =
        closedToBorderedTeichmuller (e_c₀ (fnCoordShiftTwist p₀ i)) := by
      rw [he_c₀_comp, he_c₀_comp, hshift_i p₀]
    obtain ⟨q_i, hq_i_eq, -⟩ := mem_range_mcgToBordered_of_smul_eq δ_i hsmul₀
    have hψ_mem : ψ_i.1 ∈ orientableAutSubgroup g := by
      induction q_i using QuotientGroup.induction_on with | H φ_i =>
      have hmk_eq : QuotientGroup.mk (s := borderedInnerAutSubgroup g 0)
          (⟨φ_i.1, mem_pureBorderedAutSubgroup_iff.mpr ⟨true, fun k ↦ k.elim0⟩⟩ :
            pureBorderedAutSubgroup g 0) =
          QuotientGroup.mk (s := borderedInnerAutSubgroup g 0) ψ_i :=
        hq_i_eq.trans hmk_i.symm
      obtain ⟨x, hx⟩ := QuotientGroup.eq.mp hmk_eq
      have hconj : φ_i.1⁻¹ * ψ_i.1 = MulAut.conj x := hx.symm
      have hψ_eq : ψ_i.1 = φ_i.1 * MulAut.conj x := by rw [← hconj, mul_inv_cancel_left]
      rw [hψ_eq]
      exact (orientableAutSubgroup g).mul_mem φ_i.2 (mulAut_conj_mem_orientableAutSubgroup hg x)
    let ψ_c : orientableAutSubgroup g := ⟨ψ_i.1, hψ_mem⟩
    have hq_mk : QuotientGroup.mk (s := innerAutSubgroup g) ψ_c = q_i :=
      mcgToBordered_injective g ((mcgToBordered_mk ψ_c).trans (hmk_i.trans hq_i_eq.symm))
    refine ⟨q_i, ψ_c, hq_mk, fun p ↦ hι_open.injective ?_,
      β_i, c_i, A_i, B_i, t0_i, hβs, hβp, hβd, by simpa only [he_c₀_comp] using hdehn, hA, ?_⟩
    · rw [← mcgToBordered_smul, hq_i_eq, he_c₀_comp, he_c₀_comp, hshift_i p]
    · intro p
      rw [he_c₀_comp]
      exact hcos p
  -- Pull back the bordered transversal `D₀ ⊆ Set.range e₀` to `TeichmullerSpace g`.
  let D_c₀ : Set (TeichmullerSpace g) := closedToBorderedTeichmuller ⁻¹' D₀
  have hD_c₀_tr : IsMeasurableOrbitTransversal (G := MappingClassGroup g) D_c₀ := by
    refine ⟨hD₀_tr.1.preimage hι_open.continuous.measurable, fun T ↦ ?_⟩
    obtain ⟨Y, ⟨hYD₀, ⟨q, hq⟩⟩, hY_uniq⟩ := hD₀_tr.2 (closedToBorderedTeichmuller T)
    obtain ⟨T₀, rfl⟩ : Y ∈ Set.range (closedToBorderedTeichmuller (g := g)) :=
      hrange₀' ▸ hD₀_sub hYD₀
    obtain ⟨q₀, -, hq₀⟩ := mem_range_mcgToBordered_of_smul_eq q hq
    refine ⟨T₀, ⟨hYD₀, ⟨q₀, hq₀⟩⟩, fun T' ⟨hT'D, ⟨q', hq'⟩⟩ ↦ hι_open.injective ?_⟩
    exact hY_uniq (closedToBorderedTeichmuller T')
      ⟨hT'D, ⟨mcgToBordered g q', by
        change mcgToBordered g q' • closedToBorderedTeichmuller T = closedToBorderedTeichmuller T'
        rw [mcgToBordered_smul]
        exact congrArg closedToBorderedTeichmuller hq'⟩⟩
  let Φ : ModuliSpace g ≃ₜ BorderedModuliSpace g 0 0 := closedToBorderedModuliHomeomorph hι_open
  let ν_c : Measure (ModuliSpace g) := ν.map Φ.symm
  have hν_c : IsWolpertClosedMeasure g ν_c := by
    refine ⟨⟨γ₀, e_c₀, D_c₀, he_c₀_chart, hD_c₀_tr⟩, fun γ e_c D_c he_c hD_c ↦ ?_⟩
    obtain ⟨he_b, hD_b_sub, hD_b_tr, hmap⟩ :=
      fnClosedPushforward_map_closedToBorderedModuli hι_open γ e_c D_c he_c hD_c
    have hν_eq' : (fnClosedPushforward e_c D_c).map Φ = ν :=
      hmap.trans (hν_eq γ _ _ he_b hD_b_sub hD_b_tr)
    dsimp only [ν_c]
    rw [← hν_eq', Measure.map_map Φ.symm.continuous.measurable Φ.continuous.measurable]
    have hid : (Φ.symm : BorderedModuliSpace g 0 0 → ModuliSpace g) ∘ Φ = id :=
      funext fun X ↦ Φ.symm_apply_apply X
    rw [hid, Measure.map_id]
  rw [wpMeasure_eq_of_isWolpertClosedMeasure hν_c]
  exact hν_c

end PaperLib.WeilPetersson

end
