/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SchollIteratedBlowup.AffineNodeAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Strict Transforms and Inductive Resolution of Affine Fiber-Power Node Singularities

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]` only, zero custom axioms and
zero `sorry`), this module completes the local step-by-step resolution of the $m$-fold fiber-power
node singularity $X_m(R) = \operatorname{Spec} A_m(R)$ built in `AffineNodeAlgebra`, uniformly
over EVERY commutative ring $R$ (including characteristic $p = 2, 3$ and non-Noetherian rings):

1. **Affine Chart Strict Transform Formula & Pairwise Disjointness**
   (`comap_strictTransformIdeal_affineBlowupι`,
   `comap_strictTransformIdeal_nodeStratum_mem`,
   `comap_strictTransformIdeal_nodeStratum_notMem`,
   `sup_strictTransform_codimOne_eq_top`,
   `disjoint_support_strictTransform_codimOne`):
   Proves that on chart $x_{r, b} \ne 0$ of $\mathrm{Bl}_{Z_m}(X_m)$, the strict transform of any
   stratum $C_T = V(u_i, v_i : i \in T)$ is empty ($\top$) if $r \in T$ and equals
   $\mathbb{A}^1_R \times_R C_{T'}(X_{m-1})$ if $r \notin T$. Consequently, the $m$ strict
   transforms $\widetilde{C_r}$ ($C_r = V(\{u_j, v_j : j \ne r\})$) are pairwise comaximal and
   disjoint.
2. **Inductive $(m - 1)$-Step Smooth Proper Resolution**
   (`affineNodeResolutionState`, `affineNodeIteratedBlowup`, `affineNodeIteratedBlowupToBase`,
   `affineNodeToSpec`, `affineNodeIteratedBlowupToSpec`, `affineNodeIteratedBlowup_chart_step`,
   `affineNodeIteratedBlowup_covered_by_affineSpace`,
   `isProper_affineNodeIteratedBlowupToBase`,
   `smoothOfRelativeDimension_affineNodeIteratedBlowup`):
   Proves by induction on $m = n + 1 \ge 1$ that the canonical $(m - 1)$-step iterated projective
   blowup $\widetilde{X}_m(R) \to X_m(R)$ is proper, covered by open affine charts each isomorphic
   over $\operatorname{Spec} R$ to $\mathbb{A}^{m+1}_R$, and hence `SmoothOfRelativeDimension
   (m + 1)` over $\operatorname{Spec} R$ for every commutative ring $R$.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial Finset
open TauCeti.AlgebraicGeometry

namespace PaperLib.NumberTheory.EulerSystems.Kato.SchollIteratedBlowup

universe u

/-! ### 1. Exact Strict Transforms on Affine Blowup Charts & Pairwise Disjointness -/

section StrictTransformsOnCharts

/-- A global section `s : Γ(U, ⊤)` generating the unit ideal sheaf `ofIdealTop (span {s}) = ⊤` is a
unit in `Γ(U, ⊤)`. -/
private theorem isUnit_of_ofIdealTop_span_eq_top {U : Scheme.{u}} (s : Γ(U, ⊤))
    (h : Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) = ⊤) : IsUnit s := by
  have hbasic : U.basicOpen s = ⊤ := by
    apply top_le_iff.mp; intro u _
    obtain ⟨V, hV, huV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show u ∈ (⊤ : U.Opens) from trivial)
    have hVtop : (Ideal.span {s}).map (U.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom = ⊤ := by
      have hV' := congrArg (fun J : U.IdealSheafData ↦ J.ideal ⟨V, hV⟩) h
      rw [Scheme.IdealSheafData.ofIdealTop_ideal] at hV'
      exact hV'
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at hVtop
    have hg : IsUnit (U.presheaf.germ ⊤ u trivial s) := by
      rw [← TopCat.Presheaf.germ_res_apply U.presheaf (homOfLE (le_top : V ≤ ⊤)) u huV]
      exact (U.presheaf.germ V u huV).hom.isUnit_map hVtop
    exact (U.mem_basicOpen s u trivial).mpr hg
  have hres : IsUnit (U.presheaf.map (homOfLE (U.basicOpen_le s)).op s) :=
    U.toRingedSpace.isUnit_res_basicOpen s
  have hhom : homOfLE (U.basicOpen_le s) = eqToHom hbasic := Subsingleton.elim _ _
  rw [hhom] at hres
  have hinv := (inv (U.presheaf.map (eqToHom hbasic).op)).hom.isUnit_map hres
  have hback : (inv (U.presheaf.map (eqToHom hbasic).op)).hom
      ((U.presheaf.map (eqToHom hbasic).op).hom s) = s := by
    change (U.presheaf.map (eqToHom hbasic).op ≫ inv (U.presheaf.map (eqToHom hbasic).op)) s = s
    rw [IsIso.hom_inv_id]; rfl
  exact hback ▸ hinv

private theorem ofIdealTop_top_eq (X : Scheme.{u}) :
    Scheme.IdealSheafData.ofIdealTop (⊤ : Ideal Γ(X, ⊤)) = ⊤ := by
  ext U : 2
  simp [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top]

private def awayQuotMap {A : Type u} [CommRing A] (I K : Ideal A) (a : A) :
    I.affineBlowup a (Localization.Away a) →+* Localization.Away (Ideal.Quotient.mk K a) :=
  (IsLocalization.Away.map (Localization.Away a)
      (Localization.Away (Ideal.Quotient.mk K a)) (Ideal.Quotient.mk K) a).comp
    (I.affineBlowup a (Localization.Away a)).val.toRingHom

/-- **General Affine Chart Formula for Strict Transform Ideal Sheaves**:
pulling back `strictTransformIdeal` along the affine chart `Spec A[I/a] ⟶ Bl_I(Spec A)` yields the
kernel ideal sheaf of the canonical localization map `A[I/a] → (A ⧸ K)_ā`. -/
theorem comap_strictTransformIdeal_affineBlowupι {A : Type u} [CommRing A] (I K : Ideal A)
    {a : A} (ha : a ∈ I) :
    let Ish := Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
    let Ksh := Scheme.IdealSheafData.ofIdealTop (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)
    let B := I.affineBlowup a (Localization.Away a)
    let ιa : Spec (.of B) ⟶ Ish.blowup :=
      affineBlowupι (Localization.Away a) ha ≫ (projReesIsoIdealSheafBlowup I).hom
    let ψ : B →+* Localization.Away (Ideal.Quotient.mk K a) :=
      (IsLocalization.Away.map (Localization.Away a)
          (Localization.Away (Ideal.Quotient.mk K a)) (Ideal.Quotient.mk K) a).comp B.val.toRingHom
    (strictTransformIdeal Ish Ksh).comap ιa =
      Scheme.IdealSheafData.ofIdealTop ((RingHom.ker ψ).map (Scheme.ΓSpecIso (.of B)).inv.hom) := by
  intro Ish Ksh B ιa ψ
  let Q := A ⧸ K
  let Qa := Localization.Away (Ideal.Quotient.mk K a)
  have hψ_comp : ψ.comp (algebraMap A B) = (algebraMap Q Qa).comp (Ideal.Quotient.mk K) := by
    refine RingHom.ext fun x ↦ ?_
    exact IsLocalization.map_eq (M := Submonoid.powers a) (S := Localization.Away a)
      (T := Submonoid.powers (Ideal.Quotient.mk K a)) (Q := Qa)
      (Submonoid.powers_le.mpr (Submonoid.mem_powers _)) x
  have hιa_base : ιa ≫ Ish.blowupToBase = Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    dsimp only [ιa]
    rw [Category.assoc, projReesIsoIdealSheafBlowup_hom_blowupToBase, affineBlowupι_toSpecZero]
  have hker_eq : (Spec.map (CommRingCat.ofHom ψ)).ker =
      Scheme.IdealSheafData.ofIdealTop ((RingHom.ker ψ).map (Scheme.ΓSpecIso (.of B)).inv.hom) :=
    Scheme.Hom.ker_Spec_map (CommRingCat.ofHom ψ)
  rw [← hker_eq]
  refine le_antisymm ?_ ?_
  · have hKker : Ksh.subschemeι.ker ≤
        (Spec.map (CommRingCat.ofHom ψ) ≫ ιa ≫ Ish.blowupToBase).ker := by
      rw [Ksh.ker_subschemeι, hιa_base, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ_comp,
        Ideal.ofIdealTop_le_ker_Spec_map_iff]
      intro x hx; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    let liftK := IsClosedImmersion.lift Ksh.subschemeι _ hKker
    have hliftK : liftK ≫ Ksh.subschemeι =
        Spec.map (CommRingCat.ofHom ψ) ≫ ιa ≫ Ish.blowupToBase :=
      IsClosedImmersion.lift_fac Ksh.subschemeι _ hKker
    have hI_top : Ish.comap (Spec.map (CommRingCat.ofHom ψ) ≫ ιa ≫ Ish.blowupToBase) = ⊤ := by
      rw [hιa_base, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom]
      have h1 : I.map (ψ.comp (algebraMap A B)) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) (by
          rw [hψ_comp, RingHom.comp_apply]; exact IsLocalization.Away.algebraMap_isUnit _)
      rw [h1, Ideal.map_top]; exact ofIdealTop_top_eq _
    have hcart : ((Ish.comap Ksh.subschemeι).comap liftK).IsEffectiveCartier := by
      rw [← Scheme.IdealSheafData.comap_comp, hliftK, hI_top]
      exact Scheme.IdealSheafData.isEffectiveCartier_top _
    let w := (Ish.comap Ksh.subschemeι).blowupLift liftK hcart
    have hw : w ≫ Ish.blowupMap Ksh.subschemeι = Spec.map (CommRingCat.ofHom ψ) ≫ ιa := by
      refine Ish.blowup_hom_ext ?_ ?_
      · rw [Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase,
          Scheme.IdealSheafData.blowupLift_blowupToBase_assoc, hliftK, Category.assoc]
        dsimp only [ιa]; simp only [Category.assoc]
      · rw [Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase,
          Scheme.IdealSheafData.blowupLift_blowupToBase_assoc, hliftK, hI_top]
        exact Scheme.IdealSheafData.isEffectiveCartier_top _
    exact Scheme.IdealSheafData.le_map_iff_comap_le.mp (by
      rw [Scheme.IdealSheafData.map_ker, strictTransformIdeal, ← hw]
      exact Scheme.Hom.le_ker_comp w (Ish.blowupMap Ksh.subschemeι))
  · have : IsOpenImmersion ιa := by dsimp only [ιa]; infer_instance
    let c := Ish.blowupMap Ksh.subschemeι
    let P := pullback ιa c
    let c' : P ⟶ Spec (.of B) := pullback.fst ιa c
    let jP : P ⟶ (Ish.comap Ksh.subschemeι).blowup := pullback.snd ιa c
    have hpb : IsPullback c' jP ιa c := IsPullback.of_hasPullback ιa c
    change _ ≤ c.ker.comap ιa
    rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback c hpb]
    let E_P := (Ish.comap Ish.blowupToBase).comap (jP ≫ c)
    have hEP_cart : E_P.IsEffectiveCartier := by
      have : E_P = ((Ish.comap Ksh.subschemeι).comap
          (Ish.comap Ksh.subschemeι).blowupToBase).comap jP := by
        dsimp only [E_P]
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase,
          ← Category.assoc, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
      rw [this]; exact (Ish.comap Ksh.subschemeι).isEffectiveCartier_comap_blowupToBase.comap jP
    let U : P.Opens := E_P.support.compl
    have : IsSchemeTheoreticallyDominant U.ι :=
      hEP_cart.isSchemeTheoreticallyDominant_support_compl_ι
    rw [← Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant U.ι c']
    let US : Scheme.{u} := U.toScheme
    let fUc : US ⟶ Spec (.of B) := U.ι ≫ c'
    let g : B →+* Γ(US, ⊤) := ((Scheme.ΓSpecIso (.of B)).inv ≫ fUc.appTop).hom
    have hg_K : ∀ x ∈ K, g (algebraMap A B x) = 0 := by
      intro x hx
      have hK_le : Ksh ≤ (U.ι ≫ c' ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))).ker := by
        have hfact : U.ι ≫ c' ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
            (U.ι ≫ jP ≫ (Ish.comap Ksh.subschemeι).blowupToBase) ≫ Ksh.subschemeι := by
          rw [← hιa_base, ← Category.assoc c', hpb.w, Category.assoc,
            Scheme.IdealSheafData.blowupMap_blowupToBase, Category.assoc, Category.assoc]
        rw [hfact]
        calc Ksh = Ksh.subschemeι.ker := Ksh.ker_subschemeι.symm
          _ ≤ _ := Scheme.Hom.le_ker_comp _ Ksh.subschemeι
      have hmem := (Scheme.IdealSheafData.ofIdealTop_le_ker_iff _ _).mp hK_le
        (Ideal.mem_map_of_mem _ hx)
      rw [RingHom.mem_ker] at hmem
      have hcomm : (Scheme.ΓSpecIso (.of A)).inv ≫
          (U.ι ≫ c' ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))).appTop =
          CommRingCat.ofHom (algebraMap A B) ≫ (Scheme.ΓSpecIso (.of B)).inv ≫
            (U.ι ≫ c').appTop := by
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc,
          ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Category.assoc, Scheme.Hom.comp_appTop]
      exact (congrArg (fun f : CommRingCat.of A ⟶ Γ(US, ⊤) ↦ f x) hcomm).symm.trans hmem
    have hg_a : IsUnit (g (algebraMap A B a)) := by
      have hEP_U : E_P.comap U.ι = ⊤ :=
        (Scheme.IdealSheafData.comap_eq_top_iff E_P U.ι).mpr (Scheme.Opens.ι_preimage_self U)
      have hEP_c : E_P = (Scheme.IdealSheafData.ofIdealTop
          (Ideal.span {(Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a)})).comap c' := by
        dsimp only [E_P]
        rw [← hpb.w, Scheme.IdealSheafData.comap_comp]
        congr 1
        rw [← Scheme.IdealSheafData.comap_comp]
        have hcomp : ιa ≫ Ish.blowupToBase = affineBlowupι (Localization.Away a) ha ≫
            Proj.toSpecZero (reesAlgebra.grade I) ≫
            Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom := by
          dsimp only [ιa]
          rw [Category.assoc, projReesIsoIdealSheafBlowup_hom_blowupToBase]
        rw [hcomp]
        exact comap_affineBlowupι_eq_ofIdealTop _ ha
      rw [hEP_c, ← Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_ofIdealTop,
        Ideal.map_span, Set.image_singleton] at hEP_U
      exact isUnit_of_ofIdealTop_span_eq_top (g (algebraMap A B a)) hEP_U
    let gQ : Q →+* Γ(US, ⊤) := Ideal.Quotient.lift K (g.comp (algebraMap A B)) hg_K
    let gQa : Qa →+* Γ(US, ⊤) :=
      IsLocalization.Away.lift (g := gQ) (Ideal.Quotient.mk K a) hg_a
    have hgQa_comp : gQa.comp ψ = g := by
      let _ : Algebra A Γ(US, ⊤) := (g.comp (algebraMap A B)).toAlgebra
      let f1 : B →ₐ[A] Γ(US, ⊤) :=
        { gQa.comp ψ with
          commutes' := fun x ↦ by
            change gQa (ψ (algebraMap A B x)) = g (algebraMap A B x)
            have h := RingHom.congr_fun hψ_comp x
            simp only [RingHom.comp_apply] at h; rw [h]
            exact IsLocalization.Away.lift_eq (Ideal.Quotient.mk K a) hg_a _ }
      let f2 : B →ₐ[A] Γ(US, ⊤) := { g with commutes' := fun _ ↦ rfl }
      have heq : f1 = f2 := Ideal.affineBlowup_algHom_ext (IsUnit.isRegular hg_a).left
      exact RingHom.ext fun b ↦ AlgHom.congr_fun heq b
    have hfac : (US.toSpecΓ ≫ Spec.map (CommRingCat.ofHom gQa)) ≫
        Spec.map (CommRingCat.ofHom ψ) = U.ι ≫ c' := by
      have hmap : Spec.map (CommRingCat.ofHom gQa) ≫ Spec.map (CommRingCat.ofHom ψ) =
          Spec.map (CommRingCat.ofHom g) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hgQa_comp]
      calc (US.toSpecΓ ≫ Spec.map (CommRingCat.ofHom gQa)) ≫ Spec.map (CommRingCat.ofHom ψ)
          = US.toSpecΓ ≫ (Spec.map (CommRingCat.ofHom gQa) ≫ Spec.map (CommRingCat.ofHom ψ)) :=
            Category.assoc _ _ _
        _ = US.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g) := congrArg (US.toSpecΓ ≫ ·) hmap
        _ = fUc := by
            change US.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ fUc.appTop) = fUc
            rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality fUc, Category.assoc,
              toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    rw [← hfac]; exact Scheme.Hom.le_ker_comp _ (Spec.map (CommRingCat.ofHom ψ))

/-- **Strict Transform on Chart `(r, b)` When `r ∈ T` (EMPTY!)**: equals `⊤`. -/
theorem comap_strictTransformIdeal_nodeStratum_mem (R : Type u) [CommRing R] (n : ℕ)
    (r : Fin (n + 2)) (b : Fin 2) (T : Finset (Fin (n + 2))) (hr : r ∈ T) :
    (strictTransformIdeal (nodeCenterIdealSheaf R (n + 2))
        (nodeStratumIdealSheaf R (n + 2) T)).comap (affineNodeBlowupChartι R n r b) = ⊤ := by
  let a := nodeCoord R (n + 2) (r, b)
  unfold affineNodeBlowupChartι
  rw [Scheme.IdealSheafData.comap_comp,
    comap_strictTransformIdeal_affineBlowupι (nodeCenterIdeal R (n + 2))
      (nodeStratumIdeal R (n + 2) T) (nodeCoord_mem_nodeCenterIdeal R (n + 2) (r, b)),
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  have ha0 : Ideal.Quotient.mk (nodeStratumIdeal R (n + 2) T) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (nodeCoord_mem_nodeStratumIdeal hr b)
  have : Subsingleton (Localization.Away (Ideal.Quotient.mk (nodeStratumIdeal R (n + 2) T) a)) :=
    IsLocalization.subsingleton
      (M := Submonoid.powers (Ideal.Quotient.mk (nodeStratumIdeal R (n + 2) T) a))
      ⟨1, by dsimp; rw [pow_one]; exact ha0⟩
  have hker_top : ∀ φ : ((nodeCenterIdeal R (n + 2)).affineBlowup a (Localization.Away a)) →+*
      Localization.Away (Ideal.Quotient.mk (nodeStratumIdeal R (n + 2) T) a),
      RingHom.ker φ = ⊤ := fun _ ↦ eq_top_iff.mpr fun _ _ ↦ Subsingleton.elim _ _
  rw [hker_top, Ideal.map_top, Ideal.map_top]; exact ofIdealTop_top_eq _

/-- **Strict Transform on Chart `(r, b)` When `r ∉ T` ($\mathbb{A}^1 \times_R C_{T'}$!)**:
equals `(nodeStratumIdealSheaf R (n + 1) T').comap (Spec.map Polynomial.C)`. -/
theorem comap_strictTransformIdeal_nodeStratum_notMem (R : Type u) [CommRing R] (n : ℕ)
    (r : Fin (n + 2)) (b : Fin 2) (T : Finset (Fin (n + 2))) (hr : r ∉ T) :
    (strictTransformIdeal (nodeCenterIdealSheaf R (n + 2))
        (nodeStratumIdealSheaf R (n + 2) T)).comap (affineNodeBlowupChartι R n r b) =
      (nodeStratumIdealSheaf R (n + 1)
        (T.preimage r.succAbove (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h))).comap
        (Spec.map (CommRingCat.ofHom (Polynomial.C : AffineNodeAlgebra R (n + 1) →+*
          Polynomial (AffineNodeAlgebra R (n + 1))))) := by
  let a := nodeCoord R (n + 2) (r, b)
  let B := (nodeCenterIdeal R (n + 2)).affineBlowup a (Localization.Away a)
  let C := Polynomial (AffineNodeAlgebra R (n + 1))
  let T' := T.preimage r.succAbove (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
  let e : C ≃ₐ[R] B := affineNodeBlowupChartEquiv R n r b (Localization.Away a)
  let IT := nodeStratumIdeal R (n + 2) T
  let IT' := nodeStratumIdeal R (n + 1) T'
  let ψ : B →+* Localization.Away (Ideal.Quotient.mk IT a) :=
    awayQuotMap (nodeCenterIdeal R (n + 2)) IT a
  have hψA (x : AffineNodeAlgebra R (n + 2)) :
      ψ (algebraMap (AffineNodeAlgebra R (n + 2)) B x) =
        algebraMap (AffineNodeAlgebra R (n + 2) ⧸ IT) _ (Ideal.Quotient.mk IT x) :=
    IsLocalization.map_eq (M := Submonoid.powers a) (S := Localization.Away a)
      (T := Submonoid.powers (Ideal.Quotient.mk IT a))
      (Q := Localization.Away (Ideal.Quotient.mk IT a))
      (Submonoid.powers_le.mpr (Submonoid.mem_powers _)) x
  have hXe : e Polynomial.X = algebraMap (AffineNodeAlgebra R (n + 2)) B a := by
    rw [← blowupBeta_self R n r b, affineNodeBlowupChartEquiv_comp_blowupBeta]
  unfold affineNodeBlowupChartι
  rw [Scheme.IdealSheafData.comap_comp,
    comap_strictTransformIdeal_affineBlowupι (nodeCenterIdeal R (n + 2)) IT
      (nodeCoord_mem_nodeCenterIdeal R (n + 2) (r, b)),
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  congr 2
  have hmap_eq : (RingHom.ker ψ).map (affineNodeBlowupChartIso R n r b).hom.hom =
      RingHom.ker (ψ.comp e.toRingHom) :=
    affineNodeBlowupChartIso_map_ker R n r b ψ
  change (RingHom.ker ψ).map (affineNodeBlowupChartIso R n r b).hom.hom =
    IT'.map (CommRingCat.ofHom (Polynomial.C : AffineNodeAlgebra R (n + 1) →+* C)).hom
  rw [hmap_eq, CommRingCat.hom_ofHom]
  apply le_antisymm
  · let D := AffineNodeAlgebra R (n + 1) ⧸ IT'
    let _ : CommRing D := Ideal.Quotient.commRing IT'
    let q : C →+* Polynomial D := Polynomial.mapRingHom (Ideal.Quotient.mk IT')
    have hqβ : ∀ x ∈ IT, q (blowupBeta R n r b x) = 0 := fun x hx ↦
      Submodule.span_induction (p := fun y _ ↦ q (blowupBeta R n r b y) = 0)
        (by
          rintro _ ⟨i, hiT, c, rfl⟩
          have hne : i ≠ r := fun h ↦ hr (h ▸ hiT)
          rw [← succAbove_removeIdx r i hne, blowupBeta_succAbove, map_mul]
          have hmem' : removeIdx r i hne ∈ T' :=
            Finset.mem_preimage.mpr (by rw [succAbove_removeIdx]; exact hiT)
          change q Polynomial.X *
            Polynomial.mapRingHom (Ideal.Quotient.mk IT')
              (Polynomial.C (nodeCoord R (n + 1) (removeIdx r i hne, c))) = 0
          rw [Polynomial.coe_mapRingHom, Polynomial.map_C,
            Ideal.Quotient.eq_zero_iff_mem.mpr (nodeCoord_mem_nodeStratumIdeal hmem' c),
            map_zero, mul_zero])
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, map_mul, hx, mul_zero]) hx
    let βbar : (AffineNodeAlgebra R (n + 2) ⧸ IT) →+* Polynomial D :=
      Ideal.Quotient.lift IT (q.comp (blowupBeta R n r b).toRingHom) hqβ
    have hqX : q Polynomial.X = Polynomial.X := by
      change Polynomial.mapRingHom (Ideal.Quotient.mk IT') Polynomial.X = _
      rw [Polynomial.coe_mapRingHom, Polynomial.map_X]
    have hβa : βbar (Ideal.Quotient.mk IT a) = Polynomial.X := by
      change q (blowupBeta R n r b a) = _; rw [blowupBeta_self, hqX]
    let locMap : Localization.Away (Ideal.Quotient.mk IT a) →+*
        Localization.Away (Polynomial.X : Polynomial D) :=
      IsLocalization.Away.lift (Ideal.Quotient.mk IT a)
        (g := (algebraMap (Polynomial D) _).comp βbar)
        (by rw [RingHom.comp_apply, hβa]; exact IsLocalization.Away.algebraMap_isUnit Polynomial.X)
    have hX_loc : locMap (ψ (e Polynomial.X)) = algebraMap (Polynomial D) _ Polynomial.X := by
      rw [hXe, hψA, IsLocalization.Away.lift_eq, RingHom.comp_apply, hβa]
    have hcomp : locMap.comp (ψ.comp e.toRingHom) =
        (algebraMap (Polynomial D) (Localization.Away (Polynomial.X : Polynomial D))).comp q := by
      apply Polynomial.ringHom_ext'
      · let f1 := (locMap.comp (ψ.comp e.toRingHom)).comp Polynomial.C
        let f2 := ((algebraMap (Polynomial D)
          (Localization.Away (Polynomial.X : Polynomial D))).comp q).comp Polynomial.C
        let _ : Algebra R (Localization.Away (Polynomial.X : Polynomial D)) :=
          (f2.comp (algebraMap R _)).toAlgebra
        let a1 : AffineNodeAlgebra R (n + 1) →ₐ[R]
            Localization.Away (Polynomial.X : Polynomial D) :=
          { f1 with
            commutes' := fun x ↦ by
              change locMap (ψ (e (algebraMap R C x))) = _
              rw [e.commutes, IsScalarTower.algebraMap_apply R (AffineNodeAlgebra R (n + 2)) B x,
                hψA, IsLocalization.Away.lift_eq]
              change algebraMap (Polynomial D) _
                (q (blowupBeta R n r b (algebraMap R _ x))) = _
              rw [AlgHom.commutes]; rfl }
        let a2 : AffineNodeAlgebra R (n + 1) →ₐ[R]
            Localization.Away (Polynomial.X : Polynomial D) :=
          { f2 with commutes' := fun _ ↦ rfl }
        have ha : a1 = a2 := affineNode_algHom_ext fun ⟨k, c⟩ ↦ by
          refine (IsLocalization.Away.algebraMap_isUnit (R := Polynomial D)
            (S := Localization.Away (Polynomial.X : Polynomial D)) Polynomial.X).mul_left_cancel ?_
          change algebraMap (Polynomial D) _ Polynomial.X *
              locMap (ψ (e (Polynomial.C (nodeCoord R (n + 1) (k, c))))) =
            algebraMap (Polynomial D) _ Polynomial.X *
              algebraMap (Polynomial D) _ (q (Polynomial.C (nodeCoord R (n + 1) (k, c))))
          rw [← hX_loc, ← map_mul, ← map_mul, ← map_mul, ← blowupBeta_succAbove R n r b k c,
            affineNodeBlowupChartEquiv_comp_blowupBeta, hψA, IsLocalization.Away.lift_eq]
          change algebraMap (Polynomial D) _
              (q (blowupBeta R n r b (nodeCoord R (n + 2) (r.succAbove k, c)))) = _
          rw [blowupBeta_succAbove, map_mul, map_mul, hqX, hX_loc]
        exact RingHom.ext fun y ↦ AlgHom.congr_fun ha y
      · change locMap (ψ (e Polynomial.X)) = algebraMap (Polynomial D) _ (q Polynomial.X)
        rw [hqX]; exact hX_loc
    have hinj : Function.Injective
        (algebraMap (Polynomial D) (Localization.Away (Polynomial.X : Polynomial D))) :=
      IsLocalization.injective _ (Submonoid.powers_le.mpr
        (isRegular_iff_mem_nonZeroDivisors.mp
          ((Commute.isRegular_iff (Commute.all _)).mpr isLeftRegular_polynomial_X)))
    intro f hf
    have hqf : q f = 0 := hinj <| by
      have h1 := RingHom.congr_fun hcomp f
      simp only [RingHom.comp_apply] at h1
      have hf0 : ψ (e.toRingEquiv.toRingHom f) = 0 := RingHom.mem_ker.mp hf
      rw [← h1, hf0, map_zero, map_zero]
    rw [Polynomial.as_sum_range_C_mul_X_pow f]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    rw [mul_comm]
    refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by
      have hck := congrArg (fun p : Polynomial D ↦ p.coeff k) hqf
      change (Polynomial.mapRingHom (Ideal.Quotient.mk IT') f).coeff k = 0 at hck
      rwa [Polynomial.coe_mapRingHom, Polynomial.coeff_map] at hck)
  · dsimp only [IT']
    rw [Ideal.map_le_iff_le_comap, nodeStratumIdeal, Ideal.span_le]
    rintro _ ⟨k, hkT', c, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply]
    have hu : IsUnit (ψ (e Polynomial.X)) := by
      rw [hXe, hψA]; exact IsLocalization.Away.algebraMap_isUnit _
    refine hu.mul_left_cancel ?_
    change ψ (e Polynomial.X) * ψ (e (Polynomial.C (nodeCoord R (n + 1) (k, c)))) =
      ψ (e Polynomial.X) * 0
    rw [mul_zero, ← map_mul, ← map_mul, ← blowupBeta_succAbove R n r b k c,
      affineNodeBlowupChartEquiv_comp_blowupBeta, hψA,
      Ideal.Quotient.eq_zero_iff_mem.mpr (nodeCoord_mem_nodeStratumIdeal
        (Finset.mem_preimage.mp hkT') c), map_zero]

/-- **Pairwise Comaximality of the $m$ Strict Transforms $\widetilde{C_r}$** in
$\mathrm{Bl}_{Z_{n+2}}(X_{n+2}(R))$ ($r_1 \ne r_2$). -/
theorem sup_strictTransform_codimOne_eq_top (R : Type u) [CommRing R] (n : ℕ)
    {r₁ r₂ : Fin (n + 2)} (hne : r₁ ≠ r₂) :
    strictTransformIdeal (nodeCenterIdealSheaf R (n + 2))
        (nodeStratumIdealSheaf R (n + 2) (Finset.univ.erase r₁)) ⊔
      strictTransformIdeal (nodeCenterIdealSheaf R (n + 2))
        (nodeStratumIdealSheaf R (n + 2) (Finset.univ.erase r₂)) = ⊤ := by
  refine Scheme.IdealSheafData.ext_of_comap_openCover
    ((nodeCenterIdealSheaf R (n + 2)).blowup.openCoverOfIsOpenCover
      (fun p : Fin (n + 2) × Fin 2 ↦ (affineNodeBlowupChartι R n p.1 p.2).opensRange)
      (iSup_opensRange_affineNodeBlowupChartι R n)) fun ⟨r, b⟩ ↦ ?_
  rw [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_top]
  let eO := (affineNodeBlowupChartι R n r b).isoOpensRange
  have hf : ((affineNodeBlowupChartι R n r b).opensRange).ι =
      eO.inv ≫ affineNodeBlowupChartι R n r b :=
    (Scheme.Hom.isoOpensRange_inv_comp (affineNodeBlowupChartι R n r b)).symm
  change (strictTransformIdeal _ _).comap ((affineNodeBlowupChartι R n r b).opensRange).ι ⊔
      (strictTransformIdeal _ _).comap ((affineNodeBlowupChartι R n r b).opensRange).ι = ⊤
  rw [hf, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
  by_cases h1 : r = r₁
  · have h2 : r ∈ Finset.univ.erase r₂ := Finset.mem_erase.mpr ⟨h1 ▸ hne, Finset.mem_univ r⟩
    rw [comap_strictTransformIdeal_nodeStratum_mem R n r b _ h2,
      Scheme.IdealSheafData.comap_top, sup_top_eq]
  · have h1' : r ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨h1, Finset.mem_univ r⟩
    rw [comap_strictTransformIdeal_nodeStratum_mem R n r b _ h1',
      Scheme.IdealSheafData.comap_top, top_sup_eq]

/-- **Pairwise Disjointness of the $m$ Strict Transforms $\widetilde{C_r}$** ($r_1 \ne r_2$). -/
theorem disjoint_support_strictTransform_codimOne (R : Type u) [CommRing R] (n : ℕ)
    {r₁ r₂ : Fin (n + 2)} (hne : r₁ ≠ r₂) :
    Disjoint
      ((strictTransformIdeal (nodeCenterIdealSheaf R (n + 2))
          (nodeStratumIdealSheaf R (n + 2) (Finset.univ.erase r₁))).support :
        Set (nodeCenterIdealSheaf R (n + 2)).blowup)
      ((strictTransformIdeal (nodeCenterIdealSheaf R (n + 2))
          (nodeStratumIdealSheaf R (n + 2) (Finset.univ.erase r₂))).support :
        Set (nodeCenterIdealSheaf R (n + 2)).blowup) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  have h := congrArg (fun I : (nodeCenterIdealSheaf R (n + 2)).blowup.IdealSheafData ↦
    (I.support : Set (nodeCenterIdealSheaf R (n + 2)).blowup))
    (sup_strictTransform_codimOne_eq_top R n hne)
  simpa only [Scheme.IdealSheafData.support_sup, TopologicalSpace.Closeds.coe_inf,
    Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot] using h

end StrictTransformsOnCharts

/-! ### 2. Inductive $(m - 1)$-Step Smooth Proper Resolution of $X_m(R)$ -/

section AffineNodeInduction

/-- The canonical $(m - 1)$-step iterated blowup resolution state of $X_m(R)$. -/
abbrev affineNodeResolutionState (R : Type u) [CommRing R] (m : ℕ) :
    StrataTowerState (AffineNodeScheme R m) m :=
  iteratedStrataResolution (nodeFactorIdealSheaf R m)

/-- The canonical $(m - 1)$-step iterated blowup scheme $\widetilde{X}_m(R)$. -/
abbrev affineNodeIteratedBlowup (R : Type u) [CommRing R] (m : ℕ) : Scheme.{u} :=
  (affineNodeResolutionState R m).scheme

/-- Structure morphism $\widetilde{X}_m(R) \to X_m(R)$. -/
abbrev affineNodeIteratedBlowupToBase (R : Type u) [CommRing R] (m : ℕ) :
    affineNodeIteratedBlowup R m ⟶ AffineNodeScheme R m :=
  (affineNodeResolutionState R m).toBase

/-- Structure morphism $X_m(R) \to \operatorname{Spec} R$. -/
abbrev affineNodeToSpec (R : Type u) [CommRing R] (m : ℕ) :
    AffineNodeScheme R m ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (AffineNodeAlgebra R m)))

/-- Structure morphism $\widetilde{X}_m(R) \to \operatorname{Spec} R$. -/
abbrev affineNodeIteratedBlowupToSpec (R : Type u) [CommRing R] (m : ℕ) :
    affineNodeIteratedBlowup R m ⟶ Spec (.of R) :=
  affineNodeIteratedBlowupToBase R m ≫ affineNodeToSpec R m

/-- Polynomial ring isomorphism
`Polynomial (MvPolynomial (Fin d) R) ≃ₐ[R] MvPolynomial (Fin (d + 1)) R`. -/
def polyMvPolyEquiv (R : Type u) [CommRing R] (d : ℕ) :
    Polynomial (MvPolynomial (Fin d) R) ≃ₐ[R] MvPolynomial (Fin (d + 1)) R :=
  AlgEquiv.ofAlgHom
    (Polynomial.eval₂AlgHom (MvPolynomial.aeval (fun i : Fin d ↦ MvPolynomial.X i.castSucc))
      (MvPolynomial.X (Fin.last d)) (fun _ ↦ Commute.all _ _))
    (MvPolynomial.aeval
      (Fin.lastCases Polynomial.X (fun i : Fin d ↦ Polynomial.C (MvPolynomial.X i))))
    (MvPolynomial.algHom_ext fun i ↦ Fin.lastCases (by simp [Polynomial.eval₂_X])
      (fun j ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Fin.lastCases_castSucc]
        change Polynomial.eval₂ _ _ (Polynomial.C (MvPolynomial.X j)) = _
        rw [Polynomial.eval₂_C]; simp) i)
    (by
      apply AlgHom.toRingHom_injective
      apply Polynomial.ringHom_ext'
      · have hC : (MvPolynomial.aeval
            (Fin.lastCases Polynomial.X (fun i : Fin d ↦ Polynomial.C (MvPolynomial.X i)))).comp
            ((Polynomial.eval₂AlgHom
              (MvPolynomial.aeval (fun i : Fin d ↦ MvPolynomial.X i.castSucc))
              (MvPolynomial.X (Fin.last d)) (fun _ ↦ Commute.all _ _)).comp
              (IsScalarTower.toAlgHom R (MvPolynomial (Fin d) R)
                (Polynomial (MvPolynomial (Fin d) R)))) =
            IsScalarTower.toAlgHom R (MvPolynomial (Fin d) R)
              (Polynomial (MvPolynomial (Fin d) R)) := by
          apply MvPolynomial.algHom_ext; intro i
          simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
          change MvPolynomial.aeval _ (Polynomial.eval₂ _ _ (Polynomial.C (MvPolynomial.X i))) = _
          rw [Polynomial.eval₂_C]; simp
        exact RingHom.ext fun y ↦ AlgHom.congr_fun hC y
      · change MvPolynomial.aeval _ (Polynomial.eval₂ _ _ Polynomial.X) = Polynomial.X
        rw [Polynomial.eval₂_X]; simp)

/-- On `X_m(R)`, the top-codimension center `centerOfCard m` equals `nodeCenterIdealSheaf`. -/
theorem strataTowerInit_centerOfCard_self (R : Type u) [CommRing R] (m : ℕ) :
    (strataTowerInit (nodeFactorIdealSheaf R m)).centerOfCard m = nodeCenterIdealSheaf R m := by
  unfold StrataTowerState.centerOfCard
  have hfilt : Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = m) = {Finset.univ} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩
  rw [hfilt, Finset.prod_singleton]
  exact biSup_nodeFactorIdealSheaf R m Finset.univ

private theorem strataTowerState_toBase_eqToHom {Y : Scheme.{u}} {m : ℕ}
    {st₁ st₂ : StrataTowerState Y m} (h : st₁ = st₂) :
    eqToHom (congrArg StrataTowerState.scheme h) ≫ st₂.toBase = st₁.toBase := by
  subst h; simp

private theorem iteratedStrataResolution_toBase_eqToHom {Y : Scheme.{u}} {m : ℕ}
    {J₁ J₂ : Fin m → Y.IdealSheafData} (h : J₁ = J₂) :
    eqToHom (congrArg (fun f ↦ (iteratedStrataResolution f).scheme) h) ≫
        (iteratedStrataResolution J₂).toBase =
      (iteratedStrataResolution J₁).toBase := by
  subst h; simp

/-- **Key Inductive Pullback Step on Chart `(r, b)`**:
over the open chart `affineNodeBlowupChartι R n r b : 𝔸¹ × X_{n+1} ↪ Bl_{Z_{n+2}}(X_{n+2})`,
the remaining `n` blowup steps of `affineNodeIteratedBlowup R (n + 2)` are canonically the
pullback of `affineNodeIteratedBlowup R (n + 1)` along `πC : 𝔸¹ × X_{n+1} ⟶ X_{n+1}`! -/
theorem affineNodeIteratedBlowup_chart_step (R : Type u) [CommRing R] (n : ℕ)
    (r : Fin (n + 2)) (b : Fin 2) :
    let st1 := strataTower (nodeFactorIdealSheaf R (n + 2)) 1
    let eCenter : st1.scheme ≅ (nodeCenterIdealSheaf R (n + 2)).blowup :=
      eqToIso (congrArg Scheme.IdealSheafData.blowup (strataTowerInit_centerOfCard_self R (n + 2)))
    let ι : Spec (.of (Polynomial (AffineNodeAlgebra R (n + 1)))) ⟶ st1.scheme :=
      affineNodeBlowupChartι R n r b ≫ eCenter.inv
    let πC : Spec (.of (Polynomial (AffineNodeAlgebra R (n + 1)))) ⟶ AffineNodeScheme R (n + 1) :=
      Spec.map (CommRingCat.ofHom (Polynomial.C : AffineNodeAlgebra R (n + 1) →+*
        Polynomial (AffineNodeAlgebra R (n + 1))))
    let toSt1 : affineNodeIteratedBlowup R (n + 2) ⟶ st1.scheme :=
      eqToHom (congrArg StrataTowerState.scheme
        (strataTower_succ_eq_from (nodeFactorIdealSheaf R (n + 2)) n)) ≫
        strataTowerFromToStart st1 (n + 1) n
    ∃ (P : Scheme.{u}) (pToChart : P ⟶ Spec (.of (Polynomial (AffineNodeAlgebra R (n + 1)))))
      (pToRes : P ⟶ affineNodeIteratedBlowup R (n + 2))
      (pToPrev : P ⟶ affineNodeIteratedBlowup R (n + 1)),
      IsPullback pToChart pToRes ι toSt1 ∧
      IsPullback pToChart pToPrev πC (affineNodeIteratedBlowupToBase R (n + 1)) ∧
      pToRes ≫ affineNodeIteratedBlowupToSpec R (n + 2) =
        pToPrev ≫ affineNodeIteratedBlowupToSpec R (n + 1) := by
  intro st1 eCenter ι πC toSt1
  let Z := Spec (.of (Polynomial (AffineNodeAlgebra R (n + 1))))
  let JZ : Fin (n + 2) → Z.IdealSheafData := fun i ↦
    if hi : i = r then ⊤ else (nodeFactorIdealSheaf R (n + 1) (removeIdx r i hi)).comap πC
  have : IsOpenImmersion ι := by dsimp only [ι]; infer_instance
  have hflat_ι : Flat ι := inferInstance
  have hstr0 : ∀ T : Finset (Fin (n + 2)),
      (st1.stratum T).comap ι = (strataTowerInit JZ).stratum T := by
    intro T
    have hst1_str : (st1.stratum T).comap ι =
        (strictTransformIdeal (nodeCenterIdealSheaf R (n + 2))
          (nodeStratumIdealSheaf R (n + 2) T)).comap (affineNodeBlowupChartι R n r b) := by
      dsimp only [ι, st1, strataTower, strataTowerFrom, StrataTowerState.step]
      rw [Scheme.IdealSheafData.comap_comp]
      congr 1
      change (strictTransformIdeal _ (⨆ i ∈ T, nodeFactorIdealSheaf R (n + 2) i)).comap _ = _
      rw [biSup_nodeFactorIdealSheaf R (n + 2) T]
      exact comap_strictTransformIdeal_eqToHom (strataTowerInit_centerOfCard_self R (n + 2)).symm
    rw [hst1_str]
    by_cases hr : r ∈ T
    · rw [comap_strictTransformIdeal_nodeStratum_mem R n r b T hr]
      exact (top_le_iff.mp (le_iSup₂_of_le r hr (by simp [JZ]))).symm
    · rw [comap_strictTransformIdeal_nodeStratum_notMem R n r b T hr,
        ← biSup_nodeFactorIdealSheaf R (n + 1), comap_biSup_finset]
      apply le_antisymm
      · refine iSup₂_le fun k hk ↦ le_iSup₂_of_le (r.succAbove k) (Finset.mem_preimage.mp hk) ?_
        simp [JZ, πC, Fin.succAbove_ne, removeIdx_succAbove]
      · refine iSup₂_le fun i hi ↦ ?_
        have hne : i ≠ r := fun h ↦ hr (h ▸ hi)
        refine le_iSup₂_of_le (removeIdx r i hne)
          (Finset.mem_preimage.mpr (by rw [succAbove_removeIdx]; exact hi)) ?_
        simp [JZ, πC, hne]
  let liftN := @strataTowerFromFlatLift _ _ (n + 2) (strataTowerInit JZ) st1 ι hflat_ι hstr0
    (n + 1) n
  have hJZ_top : (strataTowerInit JZ).centerOfCard (n + 2) = ⊤ := by
    refine Finset.prod_eq_one fun S hS ↦ ?_
    have hSu : S = Finset.univ :=
      Finset.eq_univ_of_card S (by simpa using (Finset.mem_filter.mp hS).2)
    subst hSu
    exact top_le_iff.mp (le_iSup₂_of_le r (Finset.mem_univ r) (by simp [JZ]))
  obtain ⟨hiso0, hJZ_step1⟩ := step_eq_top_iso_and_stratum (strataTowerInit JZ) (n + 2) hJZ_top
  let isoStep0 : (strataTower JZ 1).scheme ≅ Z :=
    @asIso _ _ _ _ ((strataTowerInit JZ).centerOfCard (n + 2)).blowupToBase hiso0
  have hflat0 : Flat isoStep0.hom := inferInstance
  let propN := @strataTowerFromFlatLift _ _ (n + 2) (strataTower JZ 1) (strataTowerInit JZ)
    isoStep0.hom hflat0 (fun T ↦ (hJZ_step1 T).symm) (n + 1) n
  have hisoN : IsIso propN.1 :=
    MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme)
      propN.2.1 (show IsIso isoStep0.hom from inferInstance)
  let isoN := @asIso _ _ _ _ propN.1 hisoN
  let emb : Fin (n + 1) ↪ Fin (n + 2) := ⟨r.succAbove, Fin.succAbove_right_injective⟩
  obtain ⟨isoRed, hisoRed_base⟩ := strataTower_iso_of_inactive_eq_top JZ emb (fun j hj ↦ by
    have hjr : j = r := by
      by_contra hne; exact hj ⟨removeIdx r j hne, succAbove_removeIdx r j hne⟩
    simp [JZ, hjr])
  have hJZ_emb : (fun k : Fin (n + 1) ↦ JZ (emb k)) =
      (fun k : Fin (n + 1) ↦ (nodeFactorIdealSheaf R (n + 1) k).comap πC) := by
    funext k; simp [JZ, emb, Fin.succAbove_ne, removeIdx_succAbove]
  have hflatC : Flat πC := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  let pbC := strataTowerFlatBaseChange (nodeFactorIdealSheaf R (n + 1)) πC n
  let eTop : (strataTower JZ (n + 1)).scheme ≅
      (strataTowerFrom (strataTower JZ 1) (n + 1) n).scheme :=
    eqToIso (congrArg StrataTowerState.scheme (strataTower_succ_eq_from JZ n))
  let eEq : (iteratedStrataResolution (fun k : Fin (n + 1) ↦ JZ (emb k))).scheme ≅
      (iteratedStrataResolution (fun k : Fin (n + 1) ↦
        (nodeFactorIdealSheaf R (n + 1) k).comap πC)).scheme :=
    eqToIso (congrArg (fun f ↦ (iteratedStrataResolution f).scheme) hJZ_emb)
  let eChain : (strataTowerFrom (strataTowerInit JZ) (n + 1) n).scheme ≅
      (strataTower (fun k : Fin (n + 1) ↦
        (nodeFactorIdealSheaf R (n + 1) k).comap πC) n).scheme :=
    isoN.symm ≪≫ eTop.symm ≪≫ isoRed ≪≫ eEq
  have heChain_base :
      eChain.hom ≫ (strataTower (fun k : Fin (n + 1) ↦
          (nodeFactorIdealSheaf R (n + 1) k).comap πC) n).toBase =
        strataTowerFromToStart (strataTowerInit JZ) (n + 1) n := by
    have h1 : eEq.hom ≫ (strataTower (fun k : Fin (n + 1) ↦
        (nodeFactorIdealSheaf R (n + 1) k).comap πC) n).toBase =
        (iteratedStrataResolution (fun k : Fin (n + 1) ↦ JZ (emb k))).toBase :=
      iteratedStrataResolution_toBase_eqToHom hJZ_emb
    have h2 : eTop.inv ≫ (strataTower JZ (n + 1)).toBase =
        strataTowerFromToStart (strataTower JZ 1) (n + 1) n ≫ isoStep0.hom := by
      have ht := strataTowerFromToStart_comp_toBase (strataTower JZ 1) (n + 1) n
      have h1' : (strataTower JZ 1).toBase = isoStep0.hom := by
        change ((strataTowerInit JZ).centerOfCard (n + 2)).blowupToBase ≫ 𝟙 Z = isoStep0.hom
        rw [Category.comp_id]; rfl
      rw [h1'] at ht; rw [ht]
      exact strataTowerState_toBase_eqToHom (strataTower_succ_eq_from JZ n).symm
    simp only [eChain, Iso.trans_hom, Category.assoc, h1, hisoRed_base]
    rw [show eTop.symm.hom ≫ (iteratedStrataResolution JZ).toBase =
      strataTowerFromToStart (strataTower JZ 1) (n + 1) n ≫ isoStep0.hom from h2,
      propN.2.1.w, Iso.symm_hom, ← Category.assoc,
      show isoN.inv ≫ propN.1 = 𝟙 _ from isoN.inv_hom_id, Category.id_comp]
  let eRes : (strataTowerFrom st1 (n + 1) n).scheme ≅ affineNodeIteratedBlowup R (n + 2) :=
    eqToIso (congrArg StrataTowerState.scheme
      (strataTower_succ_eq_from (nodeFactorIdealSheaf R (n + 2)) n).symm)
  let pToChart := strataTowerFromToStart (strataTowerInit JZ) (n + 1) n
  let pToRes := liftN.1 ≫ eRes.hom
  let pToPrev := eChain.hom ≫ pbC.1
  refine ⟨_, pToChart, pToRes, pToPrev, ?_, ?_, ?_⟩
  · refine liftN.2.1.of_iso (.refl _) (.refl _) eRes (.refl _) (by simp [pToChart])
      (by simp [pToRes]) (by simp) ?_
    simp [toSt1, eRes]
  · refine pbC.2.1.of_iso eChain.symm (.refl _) (.refl _) (.refl _)
      ((Iso.eq_inv_comp eChain).mpr (by simpa [pToChart] using heChain_base))
      ((Iso.eq_inv_comp eChain).mpr rfl) (by simp) rfl
  · have hbase_chart : ι ≫ st1.toBase =
        Spec.map (CommRingCat.ofHom (blowupBeta R n r b).toRingHom) := by
      change (affineNodeBlowupChartι R n r b ≫
        eqToHom (congrArg Scheme.IdealSheafData.blowup
          (strataTowerInit_centerOfCard_self R (n + 2)).symm)) ≫
        (((strataTowerInit (nodeFactorIdealSheaf R (n + 2))).centerOfCard
          (n + 2)).blowupToBase ≫ 𝟙 _) = _
      rw [Category.comp_id, Category.assoc,
        blowupToBase_eqToHom (strataTowerInit_centerOfCard_self R (n + 2)).symm,
        affineNodeBlowupChartι_blowupToBase]
    have htoSpec1 : pToRes ≫ affineNodeIteratedBlowupToSpec R (n + 2) =
        pToChart ≫ Spec.map (CommRingCat.ofHom
          (algebraMap R (Polynomial (AffineNodeAlgebra R (n + 1))))) := by
      have hres_base : pToRes ≫ affineNodeIteratedBlowupToBase R (n + 2) =
          pToChart ≫ ι ≫ st1.toBase := by
        have he1 : eRes.hom ≫ affineNodeIteratedBlowupToBase R (n + 2) =
            strataTowerFromToStart st1 (n + 1) n ≫ st1.toBase := by
          rw [strataTowerFromToStart_comp_toBase]
          exact strataTowerState_toBase_eqToHom
            (strataTower_succ_eq_from (nodeFactorIdealSheaf R (n + 2)) n).symm
        rw [show pToRes = liftN.1 ≫ eRes.hom from rfl, Category.assoc, he1, ← Category.assoc,
          ← liftN.2.1.w, Category.assoc]
      rw [show pToRes ≫ affineNodeIteratedBlowupToSpec R (n + 2) =
          (pToRes ≫ affineNodeIteratedBlowupToBase R (n + 2)) ≫ affineNodeToSpec R (n + 2) by
            simp only [affineNodeIteratedBlowupToSpec, Category.assoc],
        hres_base, Category.assoc, hbase_chart, affineNodeToSpec, ← Spec.map_comp]
      congr 2; apply CommRingCat.hom_ext
      exact RingHom.ext fun x ↦ (blowupBeta R n r b).commutes x
    have htoSpec2 : pToPrev ≫ affineNodeIteratedBlowupToSpec R (n + 1) =
        pToChart ≫ Spec.map (CommRingCat.ofHom
          (algebraMap R (Polynomial (AffineNodeAlgebra R (n + 1))))) := by
      calc pToPrev ≫ affineNodeIteratedBlowupToSpec R (n + 1)
          = eChain.hom ≫ (pbC.1 ≫ (strataTower (nodeFactorIdealSheaf R (n + 1)) n).toBase) ≫
              affineNodeToSpec R (n + 1) := by
            simp only [pToPrev, affineNodeIteratedBlowupToSpec, Category.assoc]; rfl
        _ = (eChain.hom ≫ (strataTower (fun i ↦
              (nodeFactorIdealSheaf R (n + 1) i).comap πC) n).toBase) ≫
              (πC ≫ affineNodeToSpec R (n + 1)) := by
            rw [← pbC.2.1.w]; simp only [Category.assoc]
        _ = pToChart ≫ Spec.map (CommRingCat.ofHom
              (algebraMap R (Polynomial (AffineNodeAlgebra R (n + 1))))) := by
            rw [heChain_base, affineNodeToSpec, ← Spec.map_comp]
            rfl
    exact htoSpec1.trans htoSpec2.symm

/-- **Inductive Affine Chart Cover Theorem (Over EVERY `CommRing R` and EVERY `m ≥ 1`)**:
every point of the $(m - 1)$-step iterated projective blowup $\widetilde{X}_m(R)$ has an open
neighborhood isomorphic over $\operatorname{Spec} R$ to $\mathbb{A}^{m+1}_R$. -/
theorem affineNodeIteratedBlowup_covered_by_affineSpace (R : Type u) [CommRing R] :
    ∀ n : ℕ, ∀ x : affineNodeIteratedBlowup R (n + 1),
      ∃ u : Spec (.of (MvPolynomial (Fin (n + 2)) R)) ⟶ affineNodeIteratedBlowup R (n + 1),
        IsOpenImmersion u ∧ x ∈ Set.range u ∧
        u ≫ affineNodeIteratedBlowupToSpec R (n + 1) =
          Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 2)) R)))
  | 0, x => by
    let x' : AffineNodeScheme R 1 := x
    change ∃ u : Spec (.of (MvPolynomial (Fin 2) R)) ⟶ AffineNodeScheme R 1,
      IsOpenImmersion u ∧ x' ∈ Set.range u ∧
      u ≫ (𝟙 (AffineNodeScheme R 1) ≫ affineNodeToSpec R 1) =
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R)))
    let e := (affineNodeAlgebraOneEquiv R).toRingEquiv.toCommRingCatIso
    refine ⟨Spec.map e.hom, inferInstance, ⟨Spec.map e.inv x', by
      rw [← Scheme.Hom.comp_apply, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]; rfl⟩, ?_⟩
    rw [Category.id_comp, affineNodeToSpec, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    exact RingHom.ext fun r ↦ (affineNodeAlgebraOneEquiv R).commutes r
  | n + 1, x => by
    let st1 := strataTower (nodeFactorIdealSheaf R (n + 2)) 1
    let eCenter : st1.scheme ≅ (nodeCenterIdealSheaf R (n + 2)).blowup :=
      eqToIso (congrArg Scheme.IdealSheafData.blowup (strataTowerInit_centerOfCard_self R (n + 2)))
    let toSt1 : affineNodeIteratedBlowup R (n + 2) ⟶ st1.scheme :=
      eqToHom (congrArg StrataTowerState.scheme
        (strataTower_succ_eq_from (nodeFactorIdealSheaf R (n + 2)) n)) ≫
        strataTowerFromToStart st1 (n + 1) n
    have hx_cov : eCenter.hom (toSt1 x) ∈ (⊤ : (nodeCenterIdealSheaf R (n + 2)).blowup.Opens) :=
      trivial
    rw [← iSup_opensRange_affineNodeBlowupChartι R n] at hx_cov
    obtain ⟨⟨r, b⟩, y, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_cov
    obtain ⟨P, pToChart, pToRes, pToPrev, hpbRes, hpbPrev, htoSpec⟩ :=
      affineNodeIteratedBlowup_chart_step R n r b
    have : IsOpenImmersion (affineNodeBlowupChartι R n r b ≫ eCenter.inv) := inferInstance
    have : IsOpenImmersion pToRes := MorphismProperty.of_isPullback hpbRes inferInstance
    have hx_range : x ∈ Set.range pToRes := by
      have hy' : (affineNodeBlowupChartι R n r b ≫ eCenter.inv) y = toSt1 x := by
        rw [Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
      have hmem : x ∈ (pullback.snd (affineNodeBlowupChartι R n r b ≫ eCenter.inv)
          toSt1).opensRange := by
        rw [Scheme.Hom.opensRange_pullbackSnd]; exact ⟨y, hy'⟩
      obtain ⟨w, hw⟩ := hmem
      refine ⟨hpbRes.isoPullback.inv w, ?_⟩
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd, hw]
    obtain ⟨px, rfl⟩ := hx_range
    obtain ⟨uPrev, huPrev, ⟨z0, hz0⟩, huSpec⟩ :=
      affineNodeIteratedBlowup_covered_by_affineSpace R n (pToPrev px)
    let Q := pullback uPrev pToPrev
    let πC : Spec (.of (Polynomial (AffineNodeAlgebra R (n + 1)))) ⟶ AffineNodeScheme R (n + 1) :=
      Spec.map (CommRingCat.ofHom (Polynomial.C : AffineNodeAlgebra R (n + 1) →+*
        Polynomial (AffineNodeAlgebra R (n + 1))))
    have hpbQ : IsPullback (pullback.snd uPrev pToPrev ≫ pToChart) (pullback.fst uPrev pToPrev)
        πC (uPrev ≫ affineNodeIteratedBlowupToBase R (n + 1)) :=
      (IsPullback.of_hasPullback uPrev pToPrev).flip.paste_horiz hpbPrev
    let φRing : AffineNodeAlgebra R (n + 1) →+* MvPolynomial (Fin (n + 2)) R :=
      (Spec.fullyFaithful.preimage (uPrev ≫ affineNodeIteratedBlowupToBase R (n + 1))).unop.hom
    have hφSpec : Spec.map (CommRingCat.ofHom φRing) =
        uPrev ≫ affineNodeIteratedBlowupToBase R (n + 1) :=
      Spec.map_preimage_unop (uPrev ≫ affineNodeIteratedBlowupToBase R (n + 1))
    let qPoly : Spec (.of (Polynomial (MvPolynomial (Fin (n + 2)) R))) ⟶
        Spec (.of (MvPolynomial (Fin (n + 2)) R)) :=
      Spec.map (CommRingCat.ofHom (Polynomial.C : MvPolynomial (Fin (n + 2)) R →+*
        Polynomial (MvPolynomial (Fin (n + 2)) R)))
    have hpbPoly : IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φRing))) qPoly
        πC (uPrev ≫ affineNodeIteratedBlowupToBase R (n + 1)) := by
      rw [← hφSpec]
      let fC : CommRingCat.of (AffineNodeAlgebra R (n + 1)) ⟶
          CommRingCat.of (Polynomial (AffineNodeAlgebra R (n + 1))) :=
        CommRingCat.ofHom Polynomial.C
      let fφ : CommRingCat.of (AffineNodeAlgebra R (n + 1)) ⟶
          CommRingCat.of (MvPolynomial (Fin (n + 2)) R) :=
        CommRingCat.ofHom φRing
      let gMap : CommRingCat.of (Polynomial (AffineNodeAlgebra R (n + 1))) ⟶
          CommRingCat.of (Polynomial (MvPolynomial (Fin (n + 2)) R)) :=
        CommRingCat.ofHom (Polynomial.mapRingHom φRing)
      let gC : CommRingCat.of (MvPolynomial (Fin (n + 2)) R) ⟶
          CommRingCat.of (Polynomial (MvPolynomial (Fin (n + 2)) R)) :=
        CommRingCat.ofHom Polynomial.C
      refine isPullback_SpecMap_of_isPushout fC fφ gMap gC ?_
      refine IsPushout.of_isColimit (Limits.PushoutCocone.isColimitAux'
        (Limits.PushoutCocone.mk (f := fC) (g := fφ) gMap gC
          (by apply CommRingCat.hom_ext; exact RingHom.ext fun a ↦ by simp [fC, fφ, gMap, gC]))
        fun s ↦ ?_)
      refine ⟨CommRingCat.ofHom (Polynomial.eval₂RingHom s.inr.hom (s.inl.hom Polynomial.X)),
          ?_, ?_, fun {m} hm1 hm2 ↦ ?_⟩
      · apply CommRingCat.hom_ext; apply Polynomial.ringHom_ext'
        · exact RingHom.ext fun a ↦ by
            simpa [fC, fφ, gMap] using (congrArg
              (fun f : CommRingCat.of (AffineNodeAlgebra R (n + 1)) ⟶ s.pt ↦ f a)
              s.condition).symm
        · simp [gMap]
      · apply CommRingCat.hom_ext; exact RingHom.ext fun b ↦ by simp [gC]
      · apply CommRingCat.hom_ext; apply Polynomial.ringHom_ext'
        · exact RingHom.ext fun b ↦ by
            simpa [gC] using congrArg
              (fun f : CommRingCat.of (MvPolynomial (Fin (n + 2)) R) ⟶ s.pt ↦ f b) hm2
        · simpa [gMap] using congrArg
            (fun f : CommRingCat.of (Polynomial (AffineNodeAlgebra R (n + 1))) ⟶ s.pt ↦
              f Polynomial.X) hm1
    let isoQ : Spec (.of (Polynomial (MvPolynomial (Fin (n + 2)) R))) ≅ Q :=
      hpbPoly.isoIsPullback _ _ hpbQ
    let eMv := (polyMvPolyEquiv R (n + 2)).toRingEquiv.toCommRingCatIso
    let uFinal : Spec (.of (MvPolynomial (Fin (n + 3)) R)) ⟶
        affineNodeIteratedBlowup R (n + 2) :=
      Spec.map eMv.hom ≫ isoQ.hom ≫ pullback.snd uPrev pToPrev ≫ pToRes
    have : IsOpenImmersion (pullback.snd uPrev pToPrev) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback uPrev pToPrev) huPrev
    have : IsOpenImmersion uFinal := by dsimp only [uFinal]; infer_instance
    refine ⟨uFinal, inferInstance, ?_, ?_⟩
    · have hpx_range : px ∈ (pullback.snd uPrev pToPrev).opensRange := by
        rw [Scheme.Hom.opensRange_pullbackSnd]; exact ⟨z0, hz0⟩
      obtain ⟨q, hq⟩ := hpx_range
      refine ⟨Spec.map eMv.inv (isoQ.inv q), ?_⟩
      change (Spec.map eMv.hom ≫ isoQ.hom ≫ pullback.snd uPrev pToPrev ≫ pToRes)
        (Spec.map eMv.inv (isoQ.inv q)) = pToRes px
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id,
        Category.id_comp, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (isoQ.inv), Iso.inv_hom_id]
      change (pullback.snd uPrev pToPrev ≫ pToRes) q = pToRes px
      rw [Scheme.Hom.comp_apply, hq]
    · have hq_fst : isoQ.hom ≫ pullback.fst uPrev pToPrev = qPoly :=
        hpbPoly.isoIsPullback_hom_snd _ _ hpbQ
      calc uFinal ≫ affineNodeIteratedBlowupToSpec R (n + 2)
          = Spec.map eMv.hom ≫ isoQ.hom ≫ pullback.snd uPrev pToPrev ≫
              (pToRes ≫ affineNodeIteratedBlowupToSpec R (n + 2)) := by
            simp only [uFinal, Category.assoc]
        _ = Spec.map eMv.hom ≫ isoQ.hom ≫ (pullback.snd uPrev pToPrev ≫ pToPrev) ≫
              affineNodeIteratedBlowupToSpec R (n + 1) := by
            rw [htoSpec]; simp only [Category.assoc]
        _ = Spec.map eMv.hom ≫ (isoQ.hom ≫ pullback.fst uPrev pToPrev) ≫
              (uPrev ≫ affineNodeIteratedBlowupToSpec R (n + 1)) := by
            rw [← pullback.condition]; simp only [Category.assoc]
        _ = Spec.map eMv.hom ≫ qPoly ≫
              Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 2)) R))) := by
            rw [hq_fst, huSpec]
        _ = Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 3)) R))) := by
            dsimp only [qPoly]; rw [← Spec.map_comp, ← Spec.map_comp]
            congr 1; apply CommRingCat.hom_ext
            exact RingHom.ext fun a ↦ (polyMvPolyEquiv R (n + 2)).commutes a

/-- **Unconditional Properness of $\widetilde{X}_m(R) \to X_m(R)$ Over EVERY `CommRing R`**. -/
theorem isProper_affineNodeIteratedBlowupToBase (R : Type u) [CommRing R] :
    ∀ n : ℕ, IsProper (affineNodeIteratedBlowupToBase R (n + 1))
  | 0 => by change IsProper (𝟙 (AffineNodeScheme R 1)); infer_instance
  | n + 1 => by
    have ih := isProper_affineNodeIteratedBlowupToBase R n
    let st1 := strataTower (nodeFactorIdealSheaf R (n + 2)) 1
    let eCenter : st1.scheme ≅ (nodeCenterIdealSheaf R (n + 2)).blowup :=
      eqToIso (congrArg Scheme.IdealSheafData.blowup (strataTowerInit_centerOfCard_self R (n + 2)))
    let toSt1 : affineNodeIteratedBlowup R (n + 2) ⟶ st1.scheme :=
      eqToHom (congrArg StrataTowerState.scheme
        (strataTower_succ_eq_from (nodeFactorIdealSheaf R (n + 2)) n)) ≫
        strataTowerFromToStart st1 (n + 1) n
    have hcomp_eq : toSt1 ≫ st1.toBase = affineNodeIteratedBlowupToBase R (n + 2) := by
      dsimp only [toSt1]; rw [Category.assoc, strataTowerFromToStart_comp_toBase]
      exact strataTowerState_toBase_eqToHom
        (strataTower_succ_eq_from (nodeFactorIdealSheaf R (n + 2)) n)
    have hprop1 : IsProper st1.toBase := by
      have hpropC : IsProper (nodeCenterIdealSheaf R (n + 2)).blowupToBase :=
        (nodeCenterIdealSheaf R (n + 2)).isProper_blowupToBase fun U ↦ by
          rw [nodeCenterIdealSheaf, nodeStratumIdealSheaf, affineNodeIdealSheaf,
            Scheme.IdealSheafData.ofIdealTop_ideal]
          exact ((nodeStratumIdeal_fg R (n + 2) Finset.univ).map _).map _
      have heq : st1.toBase = eCenter.hom ≫ (nodeCenterIdealSheaf R (n + 2)).blowupToBase := by
        change ((strataTowerInit (nodeFactorIdealSheaf R (n + 2))).centerOfCard
          (n + 2)).blowupToBase ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact (blowupToBase_eqToHom (strataTowerInit_centerOfCard_self R (n + 2))).symm
      rw [heq]; infer_instance
    have hpropRest : IsProper toSt1 := by
      let U : (Fin (n + 2) × Fin 2) → st1.scheme.Opens :=
        fun p ↦ (affineNodeBlowupChartι R n p.1 p.2 ≫ eCenter.inv).opensRange
      have hU : ⨆ p, U p = ⊤ := by
        apply top_le_iff.mp; intro y _
        have hy : eCenter.hom y ∈ (⊤ : (nodeCenterIdealSheaf R (n + 2)).blowup.Opens) := trivial
        rw [← iSup_opensRange_affineNodeBlowupChartι R n] at hy
        obtain ⟨p, z, hz⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
        refine TopologicalSpace.Opens.mem_iSup.mpr ⟨p, z, ?_⟩
        rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
      refine IsZariskiLocalAtTarget.of_iSup_eq_top U hU fun ⟨r, b⟩ ↦ ?_
      obtain ⟨P, pToChart, pToRes, pToPrev, hpbRes, hpbPrev, _⟩ :=
        affineNodeIteratedBlowup_chart_step R n r b
      have hpropChart : IsProper pToChart :=
        MorphismProperty.of_isPullback (P := @IsProper) hpbPrev.flip ih
      let ι := affineNodeBlowupChartι R n r b ≫ eCenter.inv
      have : IsOpenImmersion ι := inferInstance
      have hpb' : IsPullback (pToChart ≫ ι.isoOpensRange.hom) pToRes ι.opensRange.ι toSt1 :=
        hpbRes.of_iso (.refl _) ι.isoOpensRange (.refl _) (.refl _)
          (Category.id_comp _).symm
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          (by
            rw [← Scheme.Hom.isoOpensRange_inv_comp ι, Iso.hom_inv_id_assoc]
            exact Category.comp_id _)
          ((Category.comp_id toSt1).trans (Category.id_comp toSt1).symm)
      let ePb : P ≅ (toSt1 ⁻¹ᵁ ι.opensRange).toScheme :=
        hpb'.isoIsPullback _ _ (isPullback_morphismRestrict toSt1 ι.opensRange)
      have heq_rest : toSt1 ∣_ ι.opensRange = ePb.inv ≫ pToChart ≫ ι.isoOpensRange.hom := by
        rw [Iso.eq_inv_comp]
        exact hpb'.isoIsPullback_hom_fst _ _ (isPullback_morphismRestrict toSt1 ι.opensRange)
      change IsProper (toSt1 ∣_ ι.opensRange)
      rw [heq_rest]
      exact MorphismProperty.comp_mem @IsProper _ _ inferInstance
        (MorphismProperty.comp_mem @IsProper _ _ hpropChart inferInstance)
    rw [← hcomp_eq]; infer_instance

/-- **Unconditional Smoothness of Relative Dimension $m + 1$ Over EVERY `CommRing R`**
(including characteristic $p = 2, 3$ and non-Noetherian rings!):
for every $m = n + 1 \ge 1$, $\widetilde{X}_m(R) \to \operatorname{Spec} R$ is
`SmoothOfRelativeDimension (m + 1)`. -/
theorem smoothOfRelativeDimension_affineNodeIteratedBlowup (R : Type u) [CommRing R] (n : ℕ) :
    SmoothOfRelativeDimension (n + 2) (affineNodeIteratedBlowupToSpec R (n + 1)) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨u, hu, ⟨z, rfl⟩, huSpec⟩ :=
    affineNodeIteratedBlowup_covered_by_affineSpace R n x
  have : IsOpenImmersion u := hu
  have hsm : SmoothOfRelativeDimension (n + 2)
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 2)) R)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (n + 2))]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n + 2)).mpr inferInstance)
  have hsm_u : SmoothOfRelativeDimension (n + 2) (u ≫ affineNodeIteratedBlowupToSpec R (n + 1)) :=
    huSpec ▸ hsm
  obtain ⟨U, hU, V, hV, hzV, e, hstd⟩ := hsm_u.exists_isStandardSmoothOfRelativeDimension z
  have e' : u ''ᵁ V ≤ affineNodeIteratedBlowupToSpec R (n + 1) ⁻¹ᵁ U := by
    rintro _ ⟨w, hw, rfl⟩; exact e hw
  refine ⟨U, hU, u ''ᵁ V, hV.image_of_isOpenImmersion u, ⟨z, hzV, rfl⟩, e', ?_⟩
  have heq : (u ≫ affineNodeIteratedBlowupToSpec R (n + 1)).appLE U V e =
      (affineNodeIteratedBlowupToSpec R (n + 1)).appLE U (u ''ᵁ V) e' ≫ (u.appIso V).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  rw [heq] at hstd
  exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n + 2)).cancel_right_isIso
    _ _ |>.mp hstd

end AffineNodeInduction

end PaperLib.NumberTheory.EulerSystems.Kato.SchollIteratedBlowup
end
