module

public import PaperLib.AlgebraicGeometry.Cohomology.Acyclicity
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
import PaperLib.AlgebraicGeometry.Cohomology.CanonicalProjectiveSpace
import PaperLib.AlgebraicGeometry.Cohomology.ClosedImmersionAdjunction
import PaperLib.AlgebraicGeometry.Cohomology.ExtCohomologyEquiv
import PaperLib.AlgebraicGeometry.Cohomology.LocalRegularCover
import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveExtDuality
import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveSetup
import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

/-!
# Proof of Grothendieck–Serre Duality for Smooth Projective Schemes (under standard Lean axioms)

This module assembles the complete proof under standard Lean axioms of
`serre_duality_smooth_projective`:

1. `finiteLocallyFreeExtCohomologyEquiv`: rigid duality for a finite locally free sheaf `E`
   identifies `Ext^q_X(E, M) ≃ₗ[k] H^q(X, E^∨ ⊗ M)`.
2. `instSmoothProjScheme` and `omegaProjSchemeIso`: transport smoothness and the canonical-sheaf
   identification `𝒪(-n-2) ≅ ω_{ℙ^{n+1}_k / k}` to the opaque projective-space alias
   `projScheme k n`.
3. `subsingleton_cohomology_of_isEmpty`: cohomology vanishes in all degrees on an empty scheme.
4. `serre_duality_smooth_projective_proof`: combines a closed immersion `i : X ↪ ℙ^{n+1}_k` with
   the closed-immersion `Ext`-shift adjunction (`ClosedImmersionAdjunction`), projective Serre
   duality and Serre finiteness (`ProjectiveExtDuality`), and finite-dimensional reflexivity.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.MonoidalCategory Limits Opposite
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace AlgebraicGeometry.SerreDualityProof

section VectorBundleExt

/-- Rigid duality for a finite locally free sheaf `E` on a `k`-scheme `X` identifies
`Ext^q_X(E, M)` `k`-linearly with `H^q(X, E^∨ ⊗ M)`. -/
private def finiteLocallyFreeExtCohomologyEquiv (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (E : FiniteLocallyFreeSheaf X)
    (M : X.Modules) (q : ℕ) :
    Ext.{u} E.obj M q ≃ₗ[k] Cohomology (E.dual.obj ⊗ M) q := by
  have _ : ExactPairing E.dual.obj E.obj := E.exactPairingDualObj
  have _ : ExactPairing E.obj E.dual.obj := E.exactPairingObjDual
  let adj₁ : tensorLeft E.obj ⊣ tensorLeft E.dual.obj :=
    tensorLeftAdjunction E.dual.obj E.obj
  let adj₂ : tensorLeft E.dual.obj ⊣ tensorLeft E.obj :=
    tensorLeftAdjunction E.obj E.dual.obj
  have _ : PreservesLimits (tensorLeft E.obj) := adj₂.rightAdjoint_preservesLimits
  have _ : PreservesColimits (tensorLeft E.obj) := adj₁.leftAdjoint_preservesColimits
  have _ : PreservesLimits (tensorLeft E.dual.obj) := adj₁.rightAdjoint_preservesLimits
  have _ : PreservesColimits (tensorLeft E.dual.obj) := adj₂.leftAdjoint_preservesColimits
  have _ : PreservesFiniteLimits (tensorLeft E.obj) := PreservesLimits.preservesFiniteLimits _
  have _ : PreservesFiniteColimits (tensorLeft E.obj) :=
    PreservesColimits.preservesFiniteColimits _
  have _ : PreservesFiniteLimits (tensorLeft E.dual.obj) :=
    PreservesLimits.preservesFiniteLimits _
  have _ : PreservesFiniteColimits (tensorLeft E.dual.obj) :=
    PreservesColimits.preservesFiniteColimits _
  have _ : (tensorLeft E.obj).Additive := Functor.additive_of_preserves_binary_products _
  have _ : (tensorLeft E.dual.obj).Additive := Functor.additive_of_preserves_binary_products _
  let eAdj : Ext.{u} (E.obj ⊗ 𝟙_ X.Modules) M q ≃ₗ[k]
      Ext.{u} (𝟙_ X.Modules) (E.dual.obj ⊗ M) q :=
    { adj₁.extEquiv (X := 𝟙_ X.Modules) (Y := M) (n := q) with
      map_smul' := fun r α ↦ by
        change (Ext.mk₀ (adj₁.unit.app (𝟙_ X.Modules))).comp
            ((r • α).mapExactFunctor (tensorLeft E.dual.obj)) (zero_add q) =
          r • ((Ext.mk₀ (adj₁.unit.app (𝟙_ X.Modules))).comp
            (α.mapExactFunctor (tensorLeft E.dual.obj)) (zero_add q))
        rw [Functor.mapExactFunctor_smul, Ext.comp_smul] }
  exact TauCeti.extLinearEquivOfIso k (ρ_ E.obj).symm (Iso.refl M) q ≪≫ₗ
    eAdj ≪≫ₗ
    TauCeti.extLinearEquivOfIso k (structureModuleIsoTensorUnit X).symm (Iso.refl _) q ≪≫ₗ
    extUnitCohomologyEquiv k q (E.dual.obj ⊗ M)

end VectorBundleExt

section ProjSchemeTransport

private lemma smoothOfRelativeDimension_of_eq {k : Type u} [Field k]
    {X Y : Scheme.{u}} [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (hXY : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))) (N : ℕ)
    [SmoothOfRelativeDimension N (Y ↘ Spec (.of k))] :
    SmoothOfRelativeDimension N (X ↘ Spec (.of k)) := by
  subst hXY
  have hO : hX = hY := by
    cases hX; cases hY; congr 1; exact eq_of_heq hOver
  subst hO
  infer_instance

private lemma instSmoothProjScheme (k : Type u) [Field k] (n : ℕ) :
    SmoothOfRelativeDimension (n + 1) (projScheme k n ↘ Spec (.of k)) :=
  have _ : SmoothOfRelativeDimension (n + 1) (Proj (projGrading k n) ↘ Spec (.of k)) :=
    instSmoothOfRelativeDimensionProjFin k (n + 1)
  smoothOfRelativeDimension_of_eq (projScheme_eq k n) (projSchemeToSpec_heq k n) (n + 1)

private def canonicalIso_of_eq {k : Type u} [Field k]
    {X Y : Scheme.{u}} [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (hXY : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))) (N : ℕ)
    [SmoothOfRelativeDimension N (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension N (Y ↘ Spec (.of k))]
    {L : X.Modules} {L' : Y.Modules} (hL : HEq L L')
    (e : let _ := SmoothOfRelativeDimension.smooth N (Y ↘ Spec (.of k))
      L' ≅ (canonicalSheaf k Y).obj) :
    let _ := SmoothOfRelativeDimension.smooth N (X ↘ Spec (.of k))
    L ≅ (canonicalSheaf k X).obj := by
  subst hXY
  have hO : hX = hY := by
    cases hX; cases hY; congr 1; exact eq_of_heq hOver
  subst hO
  cases eq_of_heq hL
  exact e

private def omegaProjSchemeIso (k : Type u) [Field k] (n : ℕ) :
    have _ := instSmoothProjScheme k n
    let _ := SmoothOfRelativeDimension.smooth (n + 1) (projScheme k n ↘ Spec (.of k))
    pTwist k n (-(n + 2 : ℤ)) ≅ (canonicalSheaf k (projScheme k n)).obj := by
  have _ := instSmoothProjScheme k n
  have _ : SmoothOfRelativeDimension (n + 1) (Proj (projGrading k n) ↘ Spec (.of k)) :=
    instSmoothOfRelativeDimensionProjFin k (n + 1)
  have hm : (-(n + 2 : ℤ)) = -((n + 1 : ℕ) : ℤ) - 1 := by omega
  have hL : HEq (pTwist k n (-(n + 2 : ℤ)))
      (Proj.twistingSheaf (symGrading k (n + 1)) (-((n + 1 : ℕ) : ℤ) - 1)) := by
    refine (pTwist_heq k n (-(n + 2 : ℤ))).trans ?_
    rw [hm]
  exact canonicalIso_of_eq (projScheme_eq k n) (projSchemeToSpec_heq k n) (n + 1) hL
    (omegaProjIso k (n + 1))

end ProjSchemeTransport

section EmptyCase

private lemma subsingleton_cohomology_of_isEmpty (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsEmpty X] (F : X.Modules) (q : ℕ) :
    Subsingleton (Cohomology F q) := by
  have h01 : (0 : F ⟶ F) = 𝟙 F := by
    apply Scheme.Modules.hom_ext
    intro U
    have hU : U = ⊥ := eq_bot_iff.mpr fun x _ ↦ IsEmpty.false x
    subst hU
    ext s
    have h10 : (1 : Γ(X, ⊥)) = 0 := Subsingleton.elim 1 0
    have hs : s = 0 := by
      calc s = (1 : Γ(X, ⊥)) • s := (one_smul _ s).symm
        _ = (0 : Γ(X, ⊥)) • s := by rw [h10]
        _ = 0 := zero_smul _ s
    simp [hs]
  have _ : Subsingleton (Ext.{u} (structureModule X) F q) := ⟨fun a b ↦ by
    rw [← Ext.comp_mk₀_id a, ← Ext.comp_mk₀_id b, ← h01, Ext.mk₀_zero,
      Ext.comp_zero, Ext.comp_zero]⟩
  exact (extUnitCohomologyEquiv k q F).symm.toEquiv.subsingleton

end EmptyCase

/-- Pure-proof under standard Lean axioms of Grothendieck–Serre duality for smooth projective
schemes over a field. -/
theorem serre_duality_smooth_projective_proof (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (E : FiniteLocallyFreeSheaf X) :
    (∀ q : ℕ, q ≤ d →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Nonempty (Cohomology E.obj q ≃ₗ[k]
        Module.Dual k (Cohomology (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q)))) ∧
    (∀ q : ℕ, d < q → Subsingleton (Cohomology E.obj q)) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  rcases isEmpty_or_nonempty X with hEmp | hNE
  · refine ⟨fun q _ ↦ ?_, fun q _ ↦ subsingleton_cohomology_of_isEmpty k X E.obj q⟩
    have _ := subsingleton_cohomology_of_isEmpty k X E.obj q
    have _ := subsingleton_cohomology_of_isEmpty k X
      (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q)
    exact ⟨LinearEquiv.ofBijective (0 : Cohomology E.obj q →ₗ[k] _)
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩⟩
  · obtain ⟨n, i₀, hi₀, hi₀Over⟩ := exists_closedImmersion_proj_fin_ge_two k X
    have _ : IsClosedImmersion i₀ := hi₀
    have _ : i₀.IsOver (Spec (.of k)) := hi₀Over
    let P := projScheme k n
    let i : X ⟶ P := i₀ ≫ (projSchemeIso k n).inv
    have _ : IsClosedImmersion i := inferInstance
    have _ : (projSchemeIso k n).inv.IsOver (Spec (.of k)) :=
      isOver_eqToIso_hom (projScheme_eq k n).symm (projSchemeToSpec_heq k n).symm
    have _ : i.IsOver (Spec (.of k)) := inferInstance
    have _ : SmoothOfRelativeDimension (n + 1) (P ↘ Spec (.of k)) := instSmoothProjScheme k n
    have _ := SmoothOfRelativeDimension.smooth (n + 1) (P ↘ Spec (.of k))
    have _ : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
    have hdN : d ≤ n + 1 := le_of_isClosedImmersion_smooth (k := k) i d (n + 1)
    let c := n + 1 - d
    have hcd : c + d = n + 1 := by dsimp [c]; omega
    have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    have _ : X.IsOkaCoherent := Scheme.instIsOkaCoherentOfIsLocallyNoetherian X
    have _ : E.obj.IsCoherent :=
      (Scheme.isOkaCoherent_iff_forall_isFiniteLocallyFree X).mp inferInstance E.obj E.property
    have _ : ((Scheme.Modules.pushforward i).obj E.obj).IsCoherent :=
      Scheme.Modules.isCoherent_pushforward_of_isFinite i E.obj
    let eExtCoh (q : ℕ) :
        Ext.{u} (structureModule P) ((Scheme.Modules.pushforward i).obj E.obj) q ≃ₗ[k]
          Cohomology E.obj q :=
      extUnitCohomologyEquiv k q ((Scheme.Modules.pushforward i).obj E.obj) ≪≫ₗ
        Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i k E.obj q
    have hFin (q : ℕ) : Module.Finite k (Cohomology E.obj q) := by
      have _ := finite_ext_projScheme k n ((Scheme.Modules.pushforward i).obj E.obj) q
      exact Module.Finite.equiv (eExtCoh q)
    constructor
    · intro q hq
      have hqN : q ≤ n + 1 := by omega
      have hdeg : n + 1 - q = (d - q) + c := by dsimp [c]; omega
      let eCan :
          Ext.{u} ((Scheme.Modules.pushforward i).obj E.obj) (pTwist k n (-(n + 2 : ℤ)))
              (n + 1 - q) ≃ₗ[k]
            Ext.{u} ((Scheme.Modules.pushforward i).obj E.obj) (canonicalSheaf k P).obj
              ((d - q) + c) :=
        TauCeti.extLinearEquivOfIso k (Iso.refl _) (omegaProjSchemeIso k n) (n + 1 - q) ≪≫ₗ
          extLinearEquivOfEq (k := k) _ _ hdeg
      let eShift := closedImmersionExtShiftEquiv (k := k) i c d (n + 1) hcd E.obj (d - q)
      let eCoh := finiteLocallyFreeExtCohomologyEquiv k X E (canonicalSheaf k X).obj (d - q)
      let eSD := projSerreDualityExtEquiv k n ((Scheme.Modules.pushforward i).obj E.obj) q hqN
      let eDual :
          Cohomology (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q) ≃ₗ[k]
            Module.Dual k (Cohomology E.obj q) :=
        eCoh.symm ≪≫ₗ eShift.symm ≪≫ₗ eCan.symm ≪≫ₗ
          eSD ≪≫ₗ (eExtCoh q).symm.dualMap
      have _ := hFin q
      exact ⟨Module.evalEquiv k (Cohomology E.obj q) ≪≫ₗ eDual.dualMap⟩
    · intro q hq
      by_cases hqN : q ≤ n + 1
      · have hlt : n + 1 - q < c := by dsimp [c]; omega
        have _ := closedImmersion_ext_subsingleton_of_lt (k := k) i c d (n + 1) hcd E.obj
          (n + 1 - q) hlt
        let eIso :
            Ext.{u} ((Scheme.Modules.pushforward i).obj E.obj) (canonicalSheaf k P).obj
                (n + 1 - q) ≃ₗ[k]
              Module.Dual k (Cohomology E.obj q) :=
          (TauCeti.extLinearEquivOfIso k (Iso.refl _) (omegaProjSchemeIso k n) (n + 1 - q)).symm
            ≪≫ₗ projSerreDualityExtEquiv k n ((Scheme.Modules.pushforward i).obj E.obj) q hqN
            ≪≫ₗ (eExtCoh q).symm.dualMap
        exact (Module.subsingleton_dual_iff k).mp eIso.symm.toEquiv.subsingleton
      · have _ := subsingleton_ext_projScheme_of_card_le k n
          ((Scheme.Modules.pushforward i).obj E.obj) q (by omega)
        exact (eExtCoh q).symm.toEquiv.subsingleton

end AlgebraicGeometry.SerreDualityProof

end
