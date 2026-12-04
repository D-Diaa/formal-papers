module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.ExtensionCocycleMap
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.RepresentationTheory.Rep.Iso
public import TauCeti.Algebra.Homology.Ext.BaerSum
public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Categorical `Ext¹` Realization of Multi-Block GMA Off-Diagonal Extension Classes

This module identifies the explicit 1-cocycle cohomology group
`FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ M)` for matrix representations `ρ₁, ρ₂` with the
derived-category extension group `Ext¹(ρ₂, ρ₁ ⊗ M)` in `Rep S G`, and lifts
`multiBlockGMACocycleClass` to `multiBlockGMACocycleExtClass`.

## Main declarations

* `GaloisDeformation.extensionRep`, `GaloisDeformation.extensionShortComplex`,
  `GaloisDeformation.extensionShortComplex_shortExact`,
  `GaloisDeformation.nonempty_splitting_extensionShortComplex_iff_eq_zero`,
  `GaloisDeformation.extClass_extensionShortComplex_eq_zero_iff_nonempty_splitting`,
  `GaloisDeformation.extClass_extensionShortComplex_eq_zero_iff`,
  `GaloisDeformation.extClass_extensionShortComplex_add`,
  `GaloisDeformation.extClass_extensionShortComplex_smul`,
  `GaloisDeformation.firstCohomologyToExt`, `GaloisDeformation.firstCohomologyToExt_injective`,
  `GaloisDeformation.firstCohomologyEquivExt`, `GaloisDeformation.multiBlockGMACocycleExtClass`,
  `GaloisDeformation.multiBlockGMACocycleExtClass_injective`.
-/

public section

open Matrix CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped TensorProduct

namespace GaloisDeformation
open Representation (ofMatrixGL ofMatrixGL_apply_apply)

universe uS uG u₁ u₂ uM wExt

section ExtRealization

variable {S : Type uS} {G : Type uG} [CommRing S] [Group G]
  {n₁ : Type u₁} {n₂ : Type u₂} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
  {ρ₁ : G →* Matrix.GeneralLinearGroup n₁ S}
  {ρ₂ : G →* Matrix.GeneralLinearGroup n₂ S}

/-- Extension `Rep S G` object `E_c` on `ULift.{u₂} ((n₁ → S) ⊗[S] M) × ULift.{max u₁ uM} (n₂ → S)`
attached to a 1-cocycle `c : oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M)`. -/
@[expose] noncomputable def extensionRep {M : Type uM} [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M)) :
    Rep.{max uS u₁ u₂ uM} S G :=
  Rep.of
    { toFun g :=
        ({
          toFun x :=
            (ULift.up.{u₂}
              ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g x.1.down +
                blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g x.2.down)),
             ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g x.2.down))
          map_add' x y := by
            refine Prod.ext (ULift.ext ?_) (ULift.ext ?_)
            · change (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
                  (x.1.down + y.1.down) +
                blockGMAAdjointEquivHomTensor M (c.1 g)
                  (ofMatrixGL ρ₂ g (x.2.down + y.2.down)) =
                ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g x.1.down +
                    blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g x.2.down)) +
                  ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g y.1.down +
                    blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g y.2.down))
              rw [map_add, map_add, map_add]
              abel
            · change ofMatrixGL ρ₂ g (x.2.down + y.2.down) = _
              rw [map_add]; rfl
          map_smul' s x := by
            refine Prod.ext (ULift.ext ?_) (ULift.ext ?_)
            · change (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
                  (s • x.1.down) +
                blockGMAAdjointEquivHomTensor M (c.1 g)
                  (ofMatrixGL ρ₂ g (s • x.2.down)) =
                s • ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g x.1.down +
                  blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g x.2.down))
              rw [map_smul, map_smul, map_smul, smul_add]
            · change ofMatrixGL ρ₂ g (s • x.2.down) = _
              rw [map_smul]; rfl } :
          (ULift.{u₂} ((n₁ → S) ⊗[S] M) × ULift.{max u₁ uM} (n₂ → S)) →ₗ[S]
            (ULift.{u₂} ((n₁ → S) ⊗[S] M) × ULift.{max u₁ uM} (n₂ → S)))
      map_one' := by
        apply LinearMap.ext
        intro x
        refine Prod.ext (ULift.ext ?_) (ULift.ext ?_)
        · have hc1 : c.1 1 = 0 := (NumberTheory.mem_oneCocycleAddSubgroup_iff.mp c.2).map_one
          change (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) 1 x.1.down +
            blockGMAAdjointEquivHomTensor M (c.1 1) (ofMatrixGL ρ₂ 1 x.2.down) =
            x.1.down
          rw [map_one, hc1, map_zero, LinearMap.zero_apply, add_zero]; rfl
        · change ofMatrixGL ρ₂ 1 x.2.down = x.2.down
          simp
      map_mul' g h := by
        apply LinearMap.ext
        intro x
        refine Prod.ext (ULift.ext ?_) (ULift.ext ?_)
        · have hcoc := (NumberTheory.mem_oneCocycleAddSubgroup_iff.mp c.2) g h
          change (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) (g * h) x.1.down +
            blockGMAAdjointEquivHomTensor M (c.1 (g * h))
              (ofMatrixGL ρ₂ (g * h) x.2.down) =
            (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
              ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) h x.1.down +
                blockGMAAdjointEquivHomTensor M (c.1 h)
                  (ofMatrixGL ρ₂ h x.2.down)) +
              blockGMAAdjointEquivHomTensor M (c.1 g)
                (ofMatrixGL ρ₂ g (ofMatrixGL ρ₂ h x.2.down))
          rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, map_add, hcoc, map_add,
            LinearMap.add_apply, blockGMAAdjointEquivHomTensor_smul_group]
          have hcancel : ofMatrixGL ρ₂ g⁻¹
              (ofMatrixGL ρ₂ (g * h) x.2.down) =
              ofMatrixGL ρ₂ h x.2.down := by
            rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, ← mul_assoc,
              inv_mul_cancel, one_mul]
          have hmr : ofMatrixGL ρ₂ (g * h) x.2.down =
              ofMatrixGL ρ₂ g (ofMatrixGL ρ₂ h x.2.down) := by
            rw [map_mul]; rfl
          have htr : ∀ z : (n₁ → S) ⊗[S] M, (matrixRepTensor (M := M) ρ₁).ρ g z =
              (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g z := fun _ ↦ rfl
          rw [hcancel, hmr, htr]
          abel
        · change ofMatrixGL ρ₂ (g * h) x.2.down =
            ofMatrixGL ρ₂ g (ofMatrixGL ρ₂ h x.2.down)
          simp [map_mul] }

@[simp, grind =]
theorem extensionRep_V {M : Type uM} [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M)) :
    (extensionRep c).V =
      (ULift.{u₂} ((n₁ → S) ⊗[S] M) × ULift.{max u₁ uM} (n₂ → S)) :=
  rfl

/-- Short exact sequence
`0 → uliftRep (matrixRepTensor ρ₁ M) → extensionRep c → uliftRep (matrixGLRep ρ₂) → 0`
in `Rep S G`. -/
@[expose, implicit_reducible] noncomputable def extensionShortComplex
    {M : Type uM} [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M)) :
    ShortComplex (Rep.{max uS u₁ u₂ uM} S G) :=
  ShortComplex.mk
    (Rep.ofHom
      { toFun u := (u, 0)
        map_add' u v := Prod.ext rfl (ULift.ext (by simp))
        map_smul' s u := Prod.ext rfl (ULift.ext (by simp))
        isIntertwining' g := by
          apply LinearMap.ext
          intro u
          refine Prod.ext (ULift.ext ?_) (ULift.ext ?_)
          · change (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g u.down =
              (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g u.down +
                blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g 0)
            simp
          · change (0 : n₂ → S) = ofMatrixGL ρ₂ g 0
            simp } :
      uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁) ⟶ extensionRep c)
    (Rep.ofHom
      { toFun x := x.2
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        isIntertwining' g := by
          apply LinearMap.ext
          intro x
          rfl } :
      extensionRep c ⟶ uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂))
    (by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro u
      rfl)

@[simp, grind =]
theorem extensionShortComplex_X₁ {M : Type uM} [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M)) :
    (extensionShortComplex c).X₁ =
      uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁) :=
  rfl

@[simp, grind =]
theorem extensionShortComplex_X₂ {M : Type uM} [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M)) :
    (extensionShortComplex c).X₂ = extensionRep c :=
  rfl

@[simp, grind =]
theorem extensionShortComplex_X₃ {M : Type uM} [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M)) :
    (extensionShortComplex c).X₃ =
      uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂) :=
  rfl

/-- The extension short complex `0 → ρ₁ ⊗ M → E_c → ρ₂ → 0` associated to any 1-cocycle `c` is
short exact in `Rep S G`. -/
theorem extensionShortComplex_shortExact {M : Type uM} [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M)) :
    (extensionShortComplex c).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _ (fun {W'} x hx ↦
      Rep.ofHom
        { toFun z := (x.hom z).1
          map_add' z₁ z₂ := congrArg Prod.fst (x.hom.map_add z₁ z₂)
          map_smul' s z := congrArg Prod.fst (x.hom.map_smul s z)
          isIntertwining' g := by
            apply LinearMap.ext
            intro z
            apply ULift.ext
            have hz2 : (x.hom z).2 = 0 := congrArg (fun φ ↦ φ.hom z) hx
            have hg := congrArg (fun φ ↦ (φ z).1) (x.hom.2 g)
            change (x.hom (W'.ρ g z)).1.down =
              (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g (x.hom z).1.down
            have hg' := congrArg ULift.down hg
            change (x.hom (W'.ρ g z)).1.down =
              (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g (x.hom z).1.down +
                blockGMAAdjointEquivHomTensor M (c.1 g)
                  (ofMatrixGL ρ₂ g (x.hom z).2.down) at hg'
            rw [hg', congrArg ULift.down hz2]; simp }) (fun _ hx' ↦ by
              apply Rep.hom_ext
              apply Representation.IntertwiningMap.ext
              apply LinearMap.ext
              intro z
              refine Prod.ext rfl ?_
              exact (congrArg (fun φ ↦ φ.hom z) hx').symm) fun _ _ m hm ↦ by
                apply Rep.hom_ext
                apply Representation.IntertwiningMap.ext
                apply LinearMap.ext
                intro z
                exact congrArg Prod.fst (congrArg (fun φ ↦ φ.hom z) hm))
  · exact (Rep.mono_iff_injective _).mpr fun u₁ u₂ h ↦ congrArg Prod.fst h
  · exact (Rep.epi_iff_surjective _).mpr fun v ↦ ⟨(0, v), rfl⟩

/-- Explicit splitting characterization for `extensionShortComplex c`: a splitting in `Rep S G`
exists if and only if the cohomology class `firstCohomologyMk G _ c` vanishes. -/
theorem nonempty_splitting_extensionShortComplex_iff_eq_zero {M : Type uM} [AddCommGroup M]
    [Module S M] (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M)) :
    Nonempty (extensionShortComplex c).Splitting ↔
      NumberTheory.firstCohomologyMk G (BlockGMAAdjoint ρ₁ ρ₂ M) c = 0 := by
  rw [NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
  constructor
  · rintro ⟨sp⟩
    let F : (n₂ → S) →ₗ[S] ((n₁ → S) ⊗[S] M) :=
      { toFun v := (sp.s.hom (ULift.up.{max u₁ uM} v)).1.down
        map_add' u v :=
          congrArg (fun p ↦ p.1.down)
            (sp.s.hom.map_add (ULift.up.{max u₁ uM} u) (ULift.up.{max u₁ uM} v))
        map_smul' a v :=
          congrArg (fun p ↦ p.1.down)
            (sp.s.hom.map_smul a (ULift.up.{max u₁ uM} v)) }
    let X : BlockGMAAdjoint ρ₁ ρ₂ M := (blockGMAAdjointEquivHomTensor M).symm F
    refine ⟨-X, fun g ↦ ?_⟩
    apply (blockGMAAdjointEquivHomTensor M).injective
    apply LinearMap.ext; intro v
    have hint := congrArg
      (fun φ ↦ (φ (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g⁻¹ v))).1.down)
      (sp.s.hom.2 g)
    have hact : ofMatrixGL ρ₂ g (ofMatrixGL ρ₂ g⁻¹ v) = v := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel,
        map_one, one_apply_eq_self]
    have hint0 : (sp.s.hom ((extensionShortComplex c).X₃.ρ g
        (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g⁻¹ v)))).1.down =
      (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
          (F (ofMatrixGL ρ₂ g⁻¹ v)) +
        blockGMAAdjointEquivHomTensor M (c.1 g)
          (ofMatrixGL ρ₂ g
            (sp.s.hom (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g⁻¹ v))).2.down) :=
      hint
    have hs_sec : (sp.s.hom (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g⁻¹ v))).2.down =
        ofMatrixGL ρ₂ g⁻¹ v :=
      congrArg (fun φ ↦ (φ.hom (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g⁻¹ v))).down)
        sp.s_g
    rw [hs_sec, hact] at hint0
    have hint1 : F v =
        (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
            (F (ofMatrixGL ρ₂ g⁻¹ v)) +
          blockGMAAdjointEquivHomTensor M (c.1 g) v := by
      have hl : (sp.s.hom ((extensionShortComplex c).X₃.ρ g
          (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g⁻¹ v)))).1.down = F v := by
        change F (ofMatrixGL ρ₂ g (ofMatrixGL ρ₂ g⁻¹ v)) = F v
        rw [hact]
      exact hl.symm.trans hint0
    have htr : ∀ z : (n₁ → S) ⊗[S] M,
        (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g z =
          (matrixRepTensor (M := M) ρ₁).ρ g z := fun _ ↦ rfl
    have hFX : blockGMAAdjointEquivHomTensor M X = F :=
      (blockGMAAdjointEquivHomTensor (ρ₁ := ρ₁) (ρ₂ := ρ₂) M).apply_symm_apply F
    let term₁ : (n₁ → S) ⊗[S] M :=
      (matrixRepTensor (M := M) ρ₁).ρ g
        (blockGMAAdjointEquivHomTensor M X (ofMatrixGL ρ₂ g⁻¹ v))
    have hFXg : F (ofMatrixGL ρ₂ g⁻¹ v) =
        blockGMAAdjointEquivHomTensor M X (ofMatrixGL ρ₂ g⁻¹ v) :=
      (congrArg (fun φ ↦ φ (ofMatrixGL ρ₂ g⁻¹ v)) hFX).symm
    rw [htr, hFXg] at hint1
    change F v = term₁ + blockGMAAdjointEquivHomTensor M (c.1 g) v at hint1
    have hsmul : blockGMAAdjointEquivHomTensor M (g • X) v = term₁ :=
      blockGMAAdjointEquivHomTensor_smul_group M g X v
    rw [show term₁ = blockGMAAdjointEquivHomTensor M (g • X) v from hsmul.symm] at hint1
    rw [← hFX] at hint1
    simp only [map_sub, smul_neg, LinearMap.sub_apply, neg_sub_neg]
    exact eq_sub_iff_add_eq'.mpr hint1.symm
  · rintro ⟨X, hX⟩
    let F : (n₂ → S) →ₗ[S] ((n₁ → S) ⊗[S] M) := blockGMAAdjointEquivHomTensor M (-X)
    have hF_rel : ∀ g v, F (ofMatrixGL ρ₂ g v) =
        (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g (F v) +
          blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g v) := by
      intro g v
      have hXg := congrArg (fun Z ↦ blockGMAAdjointEquivHomTensor M Z
        (ofMatrixGL ρ₂ g v)) (hX g)
      simp only [map_sub, LinearMap.sub_apply,
        blockGMAAdjointEquivHomTensor_smul_group] at hXg
      have hcancel : ofMatrixGL ρ₂ g⁻¹ (ofMatrixGL ρ₂ g v) = v := by
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
          map_one, one_apply_eq_self]
      rw [hcancel] at hXg
      change blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g v) =
        (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
            (blockGMAAdjointEquivHomTensor M X v) -
          blockGMAAdjointEquivHomTensor M X (ofMatrixGL ρ₂ g v) at hXg
      have hF_eq : ∀ w, F w = -blockGMAAdjointEquivHomTensor M X w := fun w ↦ by
        simp [F]
      rw [hF_eq, hF_eq, hXg]
      simp [map_neg]
      abel
    refine ⟨{
      r := Rep.ofHom
        { toFun (x : ULift.{u₂} ((n₁ → S) ⊗[S] M) × ULift.{max u₁ uM} (n₂ → S)) :=
            ULift.up.{u₂} (x.1.down - F x.2.down)
          map_add' x y := by
            apply ULift.ext
            change (x.1.down + y.1.down : (n₁ → S) ⊗[S] M) - F (x.2.down + y.2.down : n₂ → S) =
              ((x.1.down : (n₁ → S) ⊗[S] M) - F x.2.down) +
                ((y.1.down : (n₁ → S) ⊗[S] M) - F y.2.down)
            rw [F.map_add]; abel
          map_smul' a x := by
            apply ULift.ext
            change (a • (x.1.down : (n₁ → S) ⊗[S] M)) - F (a • (x.2.down : n₂ → S)) =
              a • ((x.1.down : (n₁ → S) ⊗[S] M) - F x.2.down)
            rw [F.map_smul, smul_sub]
          isIntertwining' g := by
            apply LinearMap.ext
            intro x
            apply ULift.ext
            change (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g x.1.down +
                blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g x.2.down) -
                F (ofMatrixGL ρ₂ g x.2.down) =
              (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
                (x.1.down - F x.2.down)
            rw [map_sub, hF_rel g x.2.down]
            abel }
      s := Rep.ofHom
        { toFun (w : ULift.{max u₁ uM} (n₂ → S)) := (ULift.up.{u₂} (F w.down), w)
          map_add' u v := by
            refine Prod.ext (ULift.ext ?_) rfl
            change F ((u.down : n₂ → S) + (v.down : n₂ → S)) = F u.down + F v.down
            exact F.map_add _ _
          map_smul' a u := by
            refine Prod.ext (ULift.ext ?_) rfl
            change F (a • (u.down : n₂ → S)) = a • F u.down
            exact F.map_smul _ _
          isIntertwining' g := by
            apply LinearMap.ext
            intro w
            refine Prod.ext (ULift.ext ?_) rfl
            exact hF_rel g w.down }
      f_r := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro u
        apply ULift.ext
        let ud : (n₁ → S) ⊗[S] M := u.down
        have hF0 : F 0 = 0 := F.map_zero
        change ud - F 0 = ud
        rw [hF0, sub_zero]
      s_g := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro w
        rfl
      id := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        refine Prod.ext (ULift.ext ?_) (ULift.ext ?_)
        · change (x.1.down - F x.2.down) + F x.2.down = x.1.down
          abel
        · change (0 : n₂ → S) + x.2.down = x.2.down
          simp }⟩

/-- Vanishing of `Ext¹` class for `extensionShortComplex c` is equivalent to splitting. -/
theorem extClass_extensionShortComplex_eq_zero_iff_nonempty_splitting
    {M : Type uM} [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M))
    [HasExt.{wExt} (Rep.{max uS u₁ u₂ uM} S G)] :
    (extensionShortComplex_shortExact c).extClass = 0 ↔
      Nonempty (extensionShortComplex c).Splitting := by
  let hS := extensionShortComplex_shortExact c
  constructor
  · intro h0
    have hex := Ext.covariant_sequence_exact₃ (X := (extensionShortComplex c).X₃) hS
      (Ext.mk₀ (𝟙 (extensionShortComplex c).X₃)) (zero_add 1) (by
        rw [Ext.mk₀_id_comp]; exact h0)
    obtain ⟨x₂, hx₂⟩ := hex
    let s : (extensionShortComplex c).X₃ ⟶ (extensionShortComplex c).X₂ :=
      Ext.linearEquiv₀ (R := S) x₂
    have hs_g : s ≫ (extensionShortComplex c).g = 𝟙 (extensionShortComplex c).X₃ := by
      apply (Ext.linearEquiv₀ (R := S)).symm.injective
      change Ext.mk₀ (s ≫ (extensionShortComplex c).g) = Ext.mk₀ (𝟙 (extensionShortComplex c).X₃)
      rw [← Ext.mk₀_comp_mk₀]
      have hs_mk : Ext.mk₀ s = x₂ := Ext.mk₀_linearEquiv₀_apply x₂
      rw [hs_mk]
      exact hx₂
    let u₁ : ULift.{max u₁ uM} (n₂ → S) →ₗ[S] ULift.{u₂} ((n₁ → S) ⊗[S] M) :=
      { toFun w := (s.hom w).1
        map_add' u v := congrArg Prod.fst (s.hom.map_add u v)
        map_smul' a u := congrArg Prod.fst (s.hom.map_smul a u) }
    have hs_eq : ∀ w : ULift.{max u₁ uM} (n₂ → S), s.hom w = (u₁ w, w) := fun w ↦
      Prod.ext rfl (congrArg (fun φ ↦ φ.hom w) hs_g)
    let r : (extensionShortComplex c).X₂ ⟶ (extensionShortComplex c).X₁ := Rep.ofHom
      { toFun (x : ULift.{u₂} ((n₁ → S) ⊗[S] M) × ULift.{max u₁ uM} (n₂ → S)) := x.1 - u₁ x.2
        map_add' x y := by simp [map_add]; abel
        map_smul' a x := by
          apply ULift.ext
          let x1d : (n₁ → S) ⊗[S] M := x.1.down
          change a • x1d - (u₁ (a • x.2)).down = a • (x1d - (u₁ x.2).down)
          rw [u₁.map_smul, ULift.smul_down, smul_sub]
        isIntertwining' g := by
          apply LinearMap.ext
          intro x
          apply ULift.ext
          have hint0 := congrArg (fun φ ↦ (φ x.2).1.down) (s.hom.2 g)
          have hint : (u₁ ((extensionShortComplex c).X₃.ρ g x.2)).down =
              (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
                  (s.hom x.2).1.down +
                blockGMAAdjointEquivHomTensor M (c.1 g)
                  (ofMatrixGL ρ₂ g (s.hom x.2).2.down) :=
            hint0
          have hsx1 : (s.hom x.2).1.down = (u₁ x.2).down := rfl
          have hsx2 : (s.hom x.2).2.down = x.2.down :=
            congrArg (fun p ↦ p.2.down) (hs_eq x.2)
          rw [hsx1, hsx2] at hint
          change (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g x.1.down +
              blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g x.2.down) -
              (u₁ ((extensionShortComplex c).X₃.ρ g x.2)).down =
            (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
              (x.1.down - (u₁ x.2).down)
          rw [hint, map_sub]
          abel }
    exact ⟨{
      r := r
      s := s
      f_r := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro u
        apply ULift.ext
        let ud : (n₁ → S) ⊗[S] M := u.down
        have hu0 : (u₁ 0).down = 0 := congrArg ULift.down u₁.map_zero
        change ud - (u₁ 0).down = ud
        rw [hu0, sub_zero]
      s_g := hs_g
      id := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        refine Prod.ext (ULift.ext ?_) (ULift.ext ?_)
        · change (x.1.down - (u₁ x.2).down) + (s.hom x.2).1.down = x.1.down
          rw [hs_eq x.2]
          simp
        · change (0 : n₂ → S) + (s.hom x.2).2.down = x.2.down
          rw [hs_eq x.2]
          simp }⟩
  · rintro ⟨sp⟩
    calc hS.extClass = (Ext.mk₀ (𝟙 (extensionShortComplex c).X₃)).comp hS.extClass (zero_add 1) :=
          (Ext.mk₀_id_comp _).symm
      _ = (Ext.mk₀ (sp.s ≫ (extensionShortComplex c).g)).comp hS.extClass (zero_add 1) := by
          rw [sp.s_g]
      _ = (Ext.mk₀ sp.s).comp ((Ext.mk₀ (extensionShortComplex c).g).comp hS.extClass (zero_add 1))
            (zero_add 1) := by
          rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1)]
      _ = 0 := by rw [hS.comp_extClass, Ext.comp_zero]

/-- Vanishing of `Ext¹` class for `extensionShortComplex c` is equivalent to vanishing of the
cohomology class `firstCohomologyMk G _ c`. -/
theorem extClass_extensionShortComplex_eq_zero_iff
    {M : Type uM} [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M))
    [HasExt.{wExt} (Rep.{max uS u₁ u₂ uM} S G)] :
    (extensionShortComplex_shortExact c).extClass = 0 ↔
      NumberTheory.firstCohomologyMk G (BlockGMAAdjoint ρ₁ ρ₂ M) c = 0 :=
  (extClass_extensionShortComplex_eq_zero_iff_nonempty_splitting c).trans
    (nonempty_splitting_extensionShortComplex_iff_eq_zero c)

/-- Additivity of the `Ext¹` class of `extensionShortComplex` under Baer sums. -/
theorem extClass_extensionShortComplex_add
    {M : Type uM} [AddCommGroup M] [Module S M]
    (c₁ c₂ : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M))
    [HasExt.{wExt} (Rep.{max uS u₁ u₂ uM} S G)] :
    ((extensionShortComplex_shortExact (c₁ + c₂)).extClass :
        Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂))
          (uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁)) 1) =
      @HAdd.hAdd
        (Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂))
          (uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁)) 1)
        (Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂))
          (uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁)) 1)
        (Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂))
          (uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁)) 1)
        inferInstance
        (extensionShortComplex_shortExact c₁).extClass
        (extensionShortComplex_shortExact c₂).extClass := by
  let E₁ := uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁)
  let E₃ := uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂)
  let S₁ := extensionShortComplex c₁
  let S₂ := extensionShortComplex c₂
  let S₁₂ := extensionShortComplex (c₁ + c₂)
  let hS₁ := extensionShortComplex_shortExact c₁
  let hS₂ := extensionShortComplex_shortExact c₂
  let hS₁₂ := extensionShortComplex_shortExact (c₁ + c₂)
  let S₂' : ShortComplex (Rep.{max uS u₁ u₂ uM} S G) :=
    ShortComplex.mk (S₂.f : S₁.X₁ ⟶ S₂.X₂) (S₂.g : S₂.X₂ ⟶ S₁.X₃) S₂.zero
  have hS₂' : S₂'.ShortExact := hS₂
  let D := S₁.biprod S₂'
  let Δ : S₁.X₃ ⟶ D.X₃ := biprod.lift (𝟙 S₁.X₃) (𝟙 S₁.X₃)
  let P := D.pull Δ
  let codiag : P.X₁ ⟶ S₁.X₁ := biprod.desc (𝟙 S₁.X₁) (𝟙 S₁.X₁)
  let B := P.push codiag
  have hB : B.ShortExact := ((hS₁.biprod hS₂').pull Δ).push codiag
  let fst₁ : P.X₂ ⟶ S₁.X₂ := pullback.snd Δ D.g ≫ biprod.fst
  let fst₂ : P.X₂ ⟶ S₂.X₂ := pullback.snd Δ D.g ≫ biprod.snd
  have hcond₁ : fst₁ ≫ S₁.g = P.g := by
    have hc := congrArg (· ≫ biprod.fst) (pullback.condition (f := Δ) (g := D.g))
    simpa [fst₁, Δ, D, P, ShortComplex.pull, ShortComplex.biprod] using hc.symm
  have hcond₂ : fst₂ ≫ S₂.g = P.g := by
    have hc := congrArg (· ≫ biprod.snd) (pullback.condition (f := Δ) (g := D.g))
    simpa [fst₂, Δ, D, P, ShortComplex.pull, ShortComplex.biprod] using hc.symm
  have hw_eq : ∀ z : P.X₂.V, (fst₁.hom z).2 = (fst₂.hom z).2 := fun z ↦ by
    have h1 : (fst₁.hom z).2 = P.g.hom z := congrArg (fun φ ↦ φ.hom z) hcond₁
    have h2 : (fst₂.hom z).2 = P.g.hom z := congrArg (fun φ ↦ φ.hom z) hcond₂
    exact h1.trans h2.symm
  let α : P.X₂ ⟶ S₁₂.X₂ := Rep.ofHom
    { toFun z := ((fst₁.hom z).1 + (fst₂.hom z).1, (fst₁.hom z).2)
      map_add' z₁ z₂ := by
        have h1f : (fst₁.hom (z₁ + z₂)).1 = (fst₁.hom z₁).1 + (fst₁.hom z₂).1 :=
          congrArg Prod.fst (fst₁.hom.map_add z₁ z₂)
        have h2f : (fst₂.hom (z₁ + z₂)).1 = (fst₂.hom z₁).1 + (fst₂.hom z₂).1 :=
          congrArg Prod.fst (fst₂.hom.map_add z₁ z₂)
        have h1s : (fst₁.hom (z₁ + z₂)).2 = (fst₁.hom z₁).2 + (fst₁.hom z₂).2 :=
          congrArg Prod.snd (fst₁.hom.map_add z₁ z₂)
        refine Prod.ext ?_ ?_
        · change (fst₁.hom (z₁ + z₂)).1 + (fst₂.hom (z₁ + z₂)).1 =
            ((fst₁.hom z₁).1 + (fst₂.hom z₁).1) + ((fst₁.hom z₂).1 + (fst₂.hom z₂).1)
          rw [h1f, h2f]
          abel
        · exact h1s
      map_smul' a z := by
        have h1f : (fst₁.hom (a • z)).1 = a • (fst₁.hom z).1 :=
          congrArg Prod.fst (fst₁.hom.map_smul a z)
        have h2f : (fst₂.hom (a • z)).1 = a • (fst₂.hom z).1 :=
          congrArg Prod.fst (fst₂.hom.map_smul a z)
        have h1s : (fst₁.hom (a • z)).2 = a • (fst₁.hom z).2 :=
          congrArg Prod.snd (fst₁.hom.map_smul a z)
        refine Prod.ext ?_ ?_
        · change (fst₁.hom (a • z)).1 + (fst₂.hom (a • z)).1 =
            a • ((fst₁.hom z).1 + (fst₂.hom z).1)
          rw [h1f, h2f, smul_add]
        · exact h1s
      isIntertwining' g := by
        apply LinearMap.ext
        intro z
        refine Prod.ext ?_ ?_
        · apply ULift.ext
          have hg1 : (fst₁.hom (P.X₂.ρ g z)).1.down = (S₁.X₂.ρ g (fst₁.hom z)).1.down :=
            congrArg (fun φ ↦ (φ z).1.down) (fst₁.hom.2 g)
          have hg2 : (fst₂.hom (P.X₂.ρ g z)).1.down = (S₂.X₂.ρ g (fst₂.hom z)).1.down :=
            congrArg (fun φ ↦ (φ z).1.down) (fst₂.hom.2 g)
          have heq_w : (fst₂.hom z).2 = (fst₁.hom z).2 := (hw_eq z).symm
          change (fst₁.hom (P.X₂.ρ g z)).1.down + (fst₂.hom (P.X₂.ρ g z)).1.down =
            (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
                ((fst₁.hom z).1.down + (fst₂.hom z).1.down) +
              blockGMAAdjointEquivHomTensor M ((c₁ + c₂).1 g)
                (ofMatrixGL ρ₂ g (fst₁.hom z).2.down)
          rw [hg1, hg2]
          change ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
                (fst₁.hom z).1.down +
              blockGMAAdjointEquivHomTensor M (c₁.1 g)
                (ofMatrixGL ρ₂ g (fst₁.hom z).2.down)) +
            ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
                (fst₂.hom z).1.down +
              blockGMAAdjointEquivHomTensor M (c₂.1 g)
                (ofMatrixGL ρ₂ g (fst₂.hom z).2.down)) = _
          rw [heq_w, map_add]
          simp [AddSubgroup.coe_add, map_add]
          abel
        · exact congrArg (fun φ ↦ (φ z).2) (fst₁.hom.2 g) }
  have hcomm_push : P.f ≫ α = codiag ≫ S₁₂.f := by
    have hPsnd : P.f ≫ pullback.snd Δ D.g = D.f := by
      dsimp only [P]
      rw [ShortComplex.pull_f, pullback.lift_snd]
    let inlD : S₁.X₁ ⟶ P.X₁ := (biprod.inl : S₁.X₁ ⟶ S₁.X₁ ⊞ S₂'.X₁)
    let inrD : S₂'.X₁ ⟶ P.X₁ := (biprod.inr : S₂'.X₁ ⟶ S₁.X₁ ⊞ S₂'.X₁)
    have hf₁ : inlD ≫ D.f ≫ (biprod.fst : D.X₂ ⟶ S₁.X₂) = S₁.f := by
      dsimp only [inlD, P, D, ShortComplex.pull, ShortComplex.biprod]; simp
    have hf₂ : inlD ≫ D.f ≫ (biprod.snd : D.X₂ ⟶ S₂.X₂) = 0 := by
      dsimp only [inlD, P, D, ShortComplex.pull, ShortComplex.biprod]; simp
    have hr₁ : inrD ≫ D.f ≫ (biprod.fst : D.X₂ ⟶ S₁.X₂) = 0 := by
      dsimp only [inrD, P, D, ShortComplex.pull, ShortComplex.biprod]; simp
    have hr₂ : inrD ≫ D.f ≫ (biprod.snd : D.X₂ ⟶ S₂.X₂) = S₂.f := by
      dsimp only [inrD, P, D, ShortComplex.pull, ShortComplex.biprod, S₂']; simp
    have h_inl : inlD ≫ P.f ≫ α = inlD ≫ codiag ≫ S₁₂.f := by
      have hcod : inlD ≫ codiag = 𝟙 S₁.X₁ := by
        dsimp only [inlD, codiag, P, D, ShortComplex.pull, ShortComplex.biprod]; simp
      have hR : inlD ≫ codiag ≫ S₁₂.f = S₁₂.f :=
        ((Category.assoc inlD codiag S₁₂.f).symm.trans (congrArg (· ≫ S₁₂.f) hcod)).trans
          (Category.id_comp S₁₂.f)
      rw [hR]
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro u
      let z : P.X₁.V := inlD.hom u
      have h1 : fst₁.hom (P.f.hom z) = S₁.f.hom u :=
        (congrArg (fun φ ↦ (biprod.fst : D.X₂ ⟶ S₁.X₂).hom (φ.hom z)) hPsnd).trans
          (congrArg (fun φ ↦ φ.hom u) hf₁)
      have h2 : fst₂.hom (P.f.hom z) = 0 :=
        (congrArg (fun φ ↦ (biprod.snd : D.X₂ ⟶ S₂.X₂).hom (φ.hom z)) hPsnd).trans
          (congrArg (fun φ ↦ φ.hom u) hf₂)
      refine Prod.ext ?_ ?_
      · change (fst₁.hom (P.f.hom z)).1 + (fst₂.hom (P.f.hom z)).1 = u
        rw [congrArg Prod.fst h1, congrArg Prod.fst h2]
        exact add_zero u
      · change (fst₁.hom (P.f.hom z)).2 = 0
        exact congrArg Prod.snd h1
    have h_inr : inrD ≫ P.f ≫ α = inrD ≫ codiag ≫ S₁₂.f := by
      have hcod : inrD ≫ codiag = 𝟙 S₁.X₁ := by
        dsimp only [inrD, codiag, P, D, ShortComplex.pull, ShortComplex.biprod]; simp
      have hR : inrD ≫ codiag ≫ S₁₂.f = S₁₂.f :=
        ((Category.assoc inrD codiag S₁₂.f).symm.trans (congrArg (· ≫ S₁₂.f) hcod)).trans
          (Category.id_comp S₁₂.f)
      rw [hR]
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro u
      let z : P.X₁.V := inrD.hom u
      have h1 : fst₁.hom (P.f.hom z) = 0 :=
        (congrArg (fun φ ↦ (biprod.fst : D.X₂ ⟶ S₁.X₂).hom (φ.hom z)) hPsnd).trans
          (congrArg (fun φ ↦ φ.hom u) hr₁)
      have h2 : fst₂.hom (P.f.hom z) = S₂.f.hom u :=
        (congrArg (fun φ ↦ (biprod.snd : D.X₂ ⟶ S₂.X₂).hom (φ.hom z)) hPsnd).trans
          (congrArg (fun φ ↦ φ.hom u) hr₂)
      refine Prod.ext ?_ ?_
      · change (fst₁.hom (P.f.hom z)).1 + (fst₂.hom (P.f.hom z)).1 = u
        rw [congrArg Prod.fst h1, congrArg Prod.fst h2]
        exact zero_add u
      · change (fst₁.hom (P.f.hom z)).2 = 0
        exact congrArg Prod.snd h1
    exact biprod.hom_ext' (P.f ≫ α : S₁.X₁ ⊞ S₂'.X₁ ⟶ S₁₂.X₂)
      ((codiag : S₁.X₁ ⊞ S₂'.X₁ ⟶ S₁.X₁) ≫ S₁₂.f) h_inl h_inr
  let τ₂ : B.X₂ ⟶ S₁₂.X₂ := pushout.desc α S₁₂.f hcomm_push
  let φ : B ⟶ S₁₂ :=
    { τ₁ := 𝟙 S₁.X₁
      τ₂ := τ₂
      τ₃ := 𝟙 S₁.X₃
      comm₁₂ := by
        dsimp only [B]
        rw [ShortComplex.push_f]
        simp [τ₂]
      comm₂₃ := by
        dsimp only [B]
        rw [ShortComplex.push_g]
        apply pushout.hom_ext
        · simp only [τ₂, pushout.inl_desc_assoc]
          have hαg : α ≫ S₁₂.g = fst₁ ≫ S₁.g := by
            apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext
            intro z; rfl
          rw [hαg, hcond₁]
          exact (Category.comp_id P.g).symm
        · simp [τ₂, S₁₂.zero] }
  have hnat := hB.extClass_naturality hS₁₂ φ
  have hnat' : hB.extClass.comp (Ext.mk₀ (𝟙 B.X₁)) (add_zero 1) =
      (Ext.mk₀ (𝟙 S₁₂.X₃)).comp hS₁₂.extClass (zero_add 1) := hnat
  rw [Ext.comp_mk₀_id, Ext.mk₀_id_comp] at hnat'
  have hbaer0 := hS₁.extClass_baerSum (i := (S₂.f : S₁.X₁ ⟶ S₂.X₂))
    (p := (S₂.g : S₂.X₂ ⟶ S₁.X₃)) (w := S₂.zero) hS₂
  exact (hnat'.symm.trans hbaer0 : _)

/-- Scalar linearity of the `Ext¹` class of `extensionShortComplex`. -/
theorem extClass_extensionShortComplex_smul
    {M : Type uM} [AddCommGroup M] [Module S M] (a : S)
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M))
    [HasExt.{wExt} (Rep.{max uS u₁ u₂ uM} S G)] :
    (extensionShortComplex_shortExact ⟨a • (c : G → _), c.2.smul a⟩).extClass =
      a • (extensionShortComplex_shortExact c).extClass := by
  let c' : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M) :=
    ⟨a • (c : G → _), c.2.smul a⟩
  let φ : extensionShortComplex c ⟶ extensionShortComplex c' :=
    { τ₁ := a • 𝟙 _
      τ₂ := Rep.ofHom
        { toFun (x : ULift.{u₂} ((n₁ → S) ⊗[S] M) × ULift.{max u₁ uM} (n₂ → S)) :=
            (a • x.1, x.2)
          map_add' x y := by refine Prod.ext ?_ rfl; exact smul_add a x.1 y.1
          map_smul' r x := by refine Prod.ext ?_ rfl; exact smul_comm a r x.1
          isIntertwining' g := by
            apply LinearMap.ext
            intro x
            refine Prod.ext (ULift.ext ?_) rfl
            change a • ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
                  x.1.down +
                blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g x.2.down)) =
              (ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g
                  (a • x.1.down) +
                blockGMAAdjointEquivHomTensor M (c'.1 g) (ofMatrixGL ρ₂ g x.2.down)
            rw [smul_add, map_smul]
            have hmap : blockGMAAdjointEquivHomTensor M (c'.1 g)
                (ofMatrixGL ρ₂ g x.2.down) =
              a • blockGMAAdjointEquivHomTensor M (c.1 g)
                (ofMatrixGL ρ₂ g x.2.down) := by
              change blockGMAAdjointEquivHomTensor M (a • c.1 g) _ = _
              rw [map_smul, LinearMap.smul_apply]
            exact congrArg (_ + ·) hmap.symm }
      τ₃ := 𝟙 _
      comm₁₂ := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro u
        rfl
      comm₂₃ := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        rfl }
  have hnat := (extensionShortComplex_shortExact c).extClass_naturality
    (extensionShortComplex_shortExact c') φ
  dsimp only [φ] at hnat
  rw [Ext.mk₀_id_comp, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id] at hnat
  exact hnat.symm

/-- `S`-linear homomorphism `H¹(G, BlockGMAAdjoint ρ₁ ρ₂ M) →ₗ[S] Ext¹(ρ₂, ρ₁ ⊗ M)` sending a
cocycle class to the extension class of `extensionShortComplex c`. -/
noncomputable def firstCohomologyToExt
    (M : Type uM) [AddCommGroup M] [Module S M]
    [HasExt.{wExt} (Rep.{max uS u₁ u₂ uM} S G)] :
    NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ M) →ₗ[S]
      Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂))
        (uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁)) 1 :=
  let toExt : NumberTheory.oneCocycleSubmodule S G (BlockGMAAdjoint ρ₁ ρ₂ M) →ₗ[S]
      Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂))
        (uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁)) 1 :=
    { toFun c := (extensionShortComplex_shortExact ⟨c.1, c.2⟩).extClass
      map_add' c₁ c₂ := extClass_extensionShortComplex_add ⟨c₁.1, c₁.2⟩ ⟨c₂.1, c₂.2⟩
      map_smul' a c := extClass_extensionShortComplex_smul a ⟨c.1, c.2⟩ }
  let eQ :=
    (NumberTheory.firstCohomologyLinearMk S G (BlockGMAAdjoint ρ₁ ρ₂ M)).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective
  let qMap := Submodule.liftQ
    (LinearMap.ker (NumberTheory.firstCohomologyLinearMk S G (BlockGMAAdjoint ρ₁ ρ₂ M)))
    toExt (fun c hc ↦ by
      change toExt c = 0
      have hc0 : NumberTheory.firstCohomologyMk G _ ⟨c.1, c.2⟩ = 0 := by
        rwa [← NumberTheory.firstCohomologyLinearMk_apply c]
      exact (extClass_extensionShortComplex_eq_zero_iff ⟨c.1, c.2⟩).mpr hc0)
  qMap.comp eQ.symm.toLinearMap

@[simp, grind =]
theorem firstCohomologyToExt_apply_mk
    (M : Type uM) [AddCommGroup M] [Module S M]
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M))
    [HasExt.{wExt} (Rep.{max uS u₁ u₂ uM} S G)] :
    firstCohomologyToExt (ρ₁ := ρ₁) (ρ₂ := ρ₂) M (NumberTheory.firstCohomologyMk G _ c) =
      (extensionShortComplex_shortExact c).extClass := by
  let c' : NumberTheory.oneCocycleSubmodule S G (BlockGMAAdjoint ρ₁ ρ₂ M) := ⟨c.1, c.2⟩
  let eQ :=
    (NumberTheory.firstCohomologyLinearMk S G (BlockGMAAdjoint ρ₁ ρ₂ M)).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective
  have hmk : eQ (Submodule.Quotient.mk c') = NumberTheory.firstCohomologyMk G _ c :=
    NumberTheory.firstCohomologyLinearMk_apply c'
  unfold firstCohomologyToExt
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← hmk, eQ.symm_apply_apply]
  rfl

/-- `firstCohomologyToExt` is injective in any `Rep S G` with `HasExt`. -/
theorem firstCohomologyToExt_injective
    (M : Type uM) [AddCommGroup M] [Module S M]
    [HasExt.{wExt} (Rep.{max uS u₁ u₂ uM} S G)] :
    Function.Injective (firstCohomologyToExt (ρ₁ := ρ₁) (ρ₂ := ρ₂) M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyMk_surjective (G := G) (M := _) x
  rw [firstCohomologyToExt_apply_mk] at hx
  exact (extClass_extensionShortComplex_eq_zero_iff c).mp hx

/-- **Full `H¹ ≃ₗ[S] Ext¹` Equivalence**: whenever `Rep S G` has enough projectives and `HasExt`,
`firstCohomologyToExt` is an `S`-linear isomorphism
`H¹(G, BlockGMAAdjoint ρ₁ ρ₂ M) ≃ₗ[S] Ext¹(ρ₂, ρ₁ ⊗ M)`. -/
noncomputable def firstCohomologyEquivExt
    (M : Type uM) [AddCommGroup M] [Module S M]
    [HasExt.{wExt} (Rep.{max uS u₁ u₂ uM} S G)]
    [EnoughProjectives (Rep.{max uS u₁ u₂ uM} S G)] :
    NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ M) ≃ₗ[S]
      Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂))
        (uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁)) 1 := by
  refine LinearEquiv.ofBijective (firstCohomologyToExt (ρ₁ := ρ₁) (ρ₂ := ρ₂) M)
    ⟨firstCohomologyToExt_injective M, fun α ↦ ?_⟩
  let E₁ := uliftRep.{uS, uG, u₂} (matrixRepTensor (M := M) ρ₁)
  let E₃ := uliftRep.{uS, uG, max u₁ uM} (matrixGLRep ρ₂)
  let S₀ : ShortComplex (Rep.{max uS u₁ u₂ uM} S G) :=
    ShortComplex.mk _ _ (kernel.condition (Projective.π E₃))
  have hS₀ : S₀.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel S₀.g) }
  obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS₀ E₁ α
    (Ext.eq_zero_of_projective _) (add_zero 1)
  let φ₀ : S₀.X₁ ⟶ E₁ := Ext.linearEquiv₀ (R := S) x₁
  have hφ₀ : hS₀.extClass.comp (Ext.mk₀ φ₀) (add_zero 1) = α := by
    simpa [φ₀, Ext.mk₀_linearEquiv₀_apply] using hx₁
  let S₁ := S₀.push φ₀
  have hS₁ : S₁.ShortExact := hS₀.push φ₀
  have hS₁_ext : hS₁.extClass = α := by
    rw [hS₀.extClass_push φ₀, hφ₀]
  have hsurj : Function.Surjective S₁.g.hom := (Rep.epi_iff_surjective S₁.g).mp hS₁.epi_g
  choose lift_e hlift_e using fun q : n₂ ↦
    hsurj (ULift.up.{max u₁ uM} (Pi.single q (1 : S)) : E₃.V)
  let σ : ULift.{max u₁ uM} (n₂ → S) →ₗ[S] S₁.X₂.V :=
    { toFun w := ∑ q : n₂, w.down q • lift_e q
      map_add' u v := by
        change ∑ q : n₂, (u.down q + v.down q) • lift_e q = _
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' a w := by
        change ∑ q : n₂, (a * w.down q) • lift_e q = a • ∑ q : n₂, w.down q • lift_e q
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [mul_smul] }
  have hσ_g : ∀ w : ULift.{max u₁ uM} (n₂ → S), S₁.g.hom (σ w) = (w : E₃.V) := fun w ↦ by
    change S₁.g.hom (∑ q : n₂, w.down q • lift_e q) = w
    rw [map_sum]
    simp only [map_smul, hlift_e]
    let upL : (n₂ → S) →ₗ[S] E₃.V := ULift.moduleEquiv.symm.toLinearMap
    have hsum : (∑ q : n₂, w.down q • (ULift.up.{max u₁ uM} (Pi.single q (1 : S)) : E₃.V)) =
        upL (∑ q : n₂, w.down q • Pi.single q (1 : S)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul]
      rfl
    change (∑ q : n₂, w.down q • (ULift.up.{max u₁ uM} (Pi.single q (1 : S)) : E₃.V)) = w
    rw [hsum]
    apply ULift.ext
    funext r
    change (∑ q : n₂, w.down q • Pi.single q (1 : S)) r = w.down r
    simp [Finset.sum_apply, Pi.single_apply]
  have hσ_mk_eq : ∀ w : ULift.{max u₁ uM} (n₂ → S), S₁.g.hom (σ w) = (w : E₃.V) := hσ_g
  have hinj_f : Function.Injective S₁.f.hom := (Rep.mono_iff_injective S₁.f).mp hS₁.mono_f
  have hex_fg : ∀ y : S₁.X₂.V, S₁.g.hom y = 0 → ∃ u : E₁.V, S₁.f.hom u = y := fun y hy ↦ by
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (hS₁.exact.map (forget₂ (Rep.{max uS u₁ u₂ uM} S G) (ModuleCat S))) y hy
  have hδ_ex : ∀ (g : G) (v : n₂ → S),
      ∃ u : E₁.V, S₁.f.hom u = S₁.X₂.ρ g (σ (ULift.up.{max u₁ uM} v)) -
        σ (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g v)) := fun g v ↦
    hex_fg _ (by
      have hg_int := congrArg (fun ψ ↦ ψ (σ (ULift.up.{max u₁ uM} v))) (S₁.g.hom.2 g)
      change S₁.g.hom (S₁.X₂.ρ g (σ (ULift.up.{max u₁ uM} v))) =
        E₃.ρ g (S₁.g.hom (σ (ULift.up.{max u₁ uM} v))) at hg_int
      rw [map_sub, hg_int, hσ_mk_eq, hσ_mk_eq]
      exact sub_self _)
  let δ₀ : G → (n₂ → S) → E₁.V := fun g v ↦ Classical.choose (hδ_ex g v)
  have hδ_spec : ∀ g v, S₁.f.hom (δ₀ g v) =
      S₁.X₂.ρ g (σ (ULift.up.{max u₁ uM} v)) -
        σ (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g v)) := fun g v ↦
    Classical.choose_spec (hδ_ex g v)
  have hσ_add : ∀ x y : n₂ → S, σ (ULift.up.{max u₁ uM} (x + y)) =
      σ (ULift.up.{max u₁ uM} x) + σ (ULift.up.{max u₁ uM} y) := fun x y ↦
    σ.map_add (ULift.up.{max u₁ uM} x) (ULift.up.{max u₁ uM} y)
  have hσ_smul : ∀ (a : S) (x : n₂ → S), σ (ULift.up.{max u₁ uM} (a • x)) =
      a • σ (ULift.up.{max u₁ uM} x) := fun a x ↦
    σ.map_smul a (ULift.up.{max u₁ uM} x)
  let δ : G → (n₂ → S) →ₗ[S] ((n₁ → S) ⊗[S] M) := fun g ↦
    { toFun v := (δ₀ g v).down
      map_add' u v := by
        apply ULift.up.inj
        apply hinj_f
        change S₁.f.hom (δ₀ g (u + v)) = S₁.f.hom (δ₀ g u + δ₀ g v)
        rw [map_add, hδ_spec g (u + v), hδ_spec g u, hδ_spec g v,
          hσ_add u v, map_add, map_add, hσ_add]
        abel
      map_smul' a v := by
        apply ULift.up.inj
        apply hinj_f
        change S₁.f.hom (δ₀ g (a • v)) = S₁.f.hom (a • δ₀ g v)
        rw [map_smul, hδ_spec g (a • v), hδ_spec g v,
          hσ_smul a v, map_smul, map_smul, hσ_smul, smul_sub] }
  let cFun : G → BlockGMAAdjoint ρ₁ ρ₂ M := fun g ↦
    (blockGMAAdjointEquivHomTensor M).symm
      (δ g ∘ₗ ofMatrixGL ρ₂ g⁻¹)
  have hcFun_coc : NumberTheory.IsOneCocycle G (BlockGMAAdjoint ρ₁ ρ₂ M) cFun := fun g h ↦ by
    apply (blockGMAAdjointEquivHomTensor M).injective
    apply LinearMap.ext; intro v
    have hinv : ofMatrixGL ρ₂ (g * h)⁻¹ v =
        ofMatrixGL ρ₂ h⁻¹ (ofMatrixGL ρ₂ g⁻¹ v) := by
      rw [_root_.mul_inv_rev, map_mul]; rfl
    apply ULift.up.inj
    apply hinj_f
    rw [map_add, LinearMap.add_apply, blockGMAAdjointEquivHomTensor_smul_group]
    have hL : (blockGMAAdjointEquivHomTensor M (cFun (g * h))) v =
        δ (g * h) (ofMatrixGL ρ₂ h⁻¹ (ofMatrixGL ρ₂ g⁻¹ v)) := by
      dsimp only [cFun]
      rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, hinv]
    have hR1 : (blockGMAAdjointEquivHomTensor M (cFun g)) v =
        δ g (ofMatrixGL ρ₂ g⁻¹ v) := by
      dsimp only [cFun]
      rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
    have hR2 : (blockGMAAdjointEquivHomTensor M (cFun h))
        (ofMatrixGL ρ₂ g⁻¹ v) =
        δ h (ofMatrixGL ρ₂ h⁻¹ (ofMatrixGL ρ₂ g⁻¹ v)) := by
      dsimp only [cFun]
      rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
    let w := ofMatrixGL ρ₂ h⁻¹ (ofMatrixGL ρ₂ g⁻¹ v)
    have hgw : ofMatrixGL ρ₂ h w = ofMatrixGL ρ₂ g⁻¹ v := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel,
        map_one, one_apply_eq_self]
    have hggw : ofMatrixGL ρ₂ g (ofMatrixGL ρ₂ g⁻¹ v) = v := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel,
        map_one, one_apply_eq_self]
    rw [hL, hR1, hR2]
    change S₁.f.hom (δ₀ (g * h) w) =
      S₁.f.hom (δ₀ g (ofMatrixGL ρ₂ g⁻¹ v) + E₁.ρ g (δ₀ h w))
    rw [map_add, hδ_spec (g * h) w, hδ_spec g (ofMatrixGL ρ₂ g⁻¹ v)]
    have hf_int := congrArg (fun ψ ↦ ψ (δ₀ h w)) (S₁.f.hom.2 g)
    change S₁.f.hom (E₁.ρ g (δ₀ h w)) =
      S₁.X₂.ρ g (S₁.f.hom (δ₀ h w)) at hf_int
    rw [hf_int, hδ_spec h w, map_sub]
    have hmr_gh : ofMatrixGL ρ₂ (g * h) w = v := by
      rw [map_mul]
      exact (congrArg (ofMatrixGL ρ₂ g) hgw).trans hggw
    rw [hgw, hggw, hmr_gh, map_mul]
    change S₁.X₂.ρ g (S₁.X₂.ρ h (σ (ULift.up.{max u₁ uM} w))) -
        σ (ULift.up.{max u₁ uM} v) =
      (S₁.X₂.ρ g (σ (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g⁻¹ v))) -
          σ (ULift.up.{max u₁ uM} v)) +
        (S₁.X₂.ρ g (S₁.X₂.ρ h (σ (ULift.up.{max u₁ uM} w))) -
          S₁.X₂.ρ g (σ (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g⁻¹ v))))
    abel
  let c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ M) :=
    ⟨cFun, NumberTheory.mem_oneCocycleAddSubgroup_iff.mpr hcFun_coc⟩
  refine ⟨NumberTheory.firstCohomologyMk G _ c, ?_⟩
  rw [firstCohomologyToExt_apply_mk]
  have hf₁_add : ∀ u v : S₁.X₁.V, S₁.f.hom (u + v) = S₁.f.hom u + S₁.f.hom v := fun u v ↦
    S₁.f.hom.map_add u v
  have hf₁_smul : ∀ (a : S) (u : S₁.X₁.V), S₁.f.hom (a • u) = a • S₁.f.hom u := fun a u ↦
    S₁.f.hom.map_smul a u
  let φ : extensionShortComplex c ⟶ S₁ :=
    { τ₁ := 𝟙 E₁
      τ₂ := Rep.ofHom
        { toFun (x : E₁.V × E₃.V) := S₁.f.hom x.1 + σ x.2
          map_add' x y :=
            (congrArg₂ (· + ·) (S₁.f.hom.map_add (x.1 : S₁.X₁.V) (y.1 : S₁.X₁.V))
              (σ.map_add x.2 y.2)).trans (add_add_add_comm _ _ _ _)
          map_smul' a x :=
            (congrArg₂ (· + ·) (S₁.f.hom.map_smul a (x.1 : S₁.X₁.V))
              (σ.map_smul a x.2)).trans (smul_add _ _ _).symm
          isIntertwining' g := by
            apply LinearMap.ext
            intro x
            have hcg : blockGMAAdjointEquivHomTensor M (c.1 g)
                (ofMatrixGL ρ₂ g x.2.down) = δ g x.2.down := by
              change blockGMAAdjointEquivHomTensor M (cFun g)
                (ofMatrixGL ρ₂ g x.2.down) = _
              dsimp only [cFun]
              rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
              have hcancel : ofMatrixGL ρ₂ g⁻¹
                  (ofMatrixGL ρ₂ g x.2.down) = x.2.down := by
                rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
                  map_one, one_apply_eq_self]
              rw [hcancel]
            have harg : (ULift.up.{u₂}
                ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g x.1.down +
                  blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g x.2.down)) :
                  S₁.X₁.V) =
                (E₁.ρ g (x.1 : E₁.V) : S₁.X₁.V) + (δ₀ g x.2.down : S₁.X₁.V) := by
              rw [hcg]
              apply ULift.ext
              rfl
            change S₁.f.hom (ULift.up.{u₂}
                  ((ofMatrixGL ρ₁).tprod (Representation.trivial S G M) g x.1.down +
                  blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρ₂ g x.2.down))) +
                  σ (E₃.ρ g x.2) =
                S₁.X₂.ρ g (S₁.f.hom (x.1 : S₁.X₁.V) + σ x.2)
            rw [harg, hf₁_add, hδ_spec g x.2.down]
            have hf_int := congrArg (fun ψ ↦ ψ (x.1 : E₁.V)) (S₁.f.hom.2 g)
            change S₁.f.hom (E₁.ρ g (x.1 : E₁.V) : S₁.X₁.V) =
              S₁.X₂.ρ g (S₁.f.hom (x.1 : S₁.X₁.V)) at hf_int
            rw [hf_int, map_add,
              show (ULift.up.{max u₁ uM} (ofMatrixGL ρ₂ g x.2.down) :
                  ULift.{max u₁ uM} (n₂ → S)) = E₃.ρ g x.2 from rfl]
            abel }
      τ₃ := 𝟙 E₃
      comm₁₂ := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro u
        change S₁.f.hom (u : S₁.X₁.V) = S₁.f.hom (u : S₁.X₁.V) + σ 0
        simp
      comm₂₃ := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        change S₁.g.hom (S₁.f.hom (x.1 : S₁.X₁.V) + σ x.2) = x.2
        have hfg : S₁.g.hom (S₁.f.hom (x.1 : S₁.X₁.V)) = 0 :=
          congrArg (fun ψ ↦ ψ.hom (x.1 : S₁.X₁.V)) S₁.zero
        rw [map_add, hfg, zero_add, hσ_g] }
  have hnat := (extensionShortComplex_shortExact c).extClass_naturality hS₁ φ
  have hL : (extensionShortComplex_shortExact c).extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1) =
      (extensionShortComplex_shortExact c).extClass := by
    change ((extensionShortComplex_shortExact c).extClass : Ext E₃ E₁ 1).comp
        (Ext.mk₀ (𝟙 E₁)) (add_zero 1) = _
    exact Ext.comp_mk₀_id _
  have hR : (Ext.mk₀ φ.τ₃).comp hS₁.extClass (zero_add 1) = hS₁.extClass := by
    change (Ext.mk₀ (𝟙 E₃)).comp (hS₁.extClass : Ext E₃ E₁ 1) (zero_add 1) = _
    exact Ext.mk₀_id_comp _
  exact (hL.symm.trans (hnat.trans hR)).trans hS₁_ext

/-- Composite semilinear map from `Hom_A(Aij i j ⧸ J_{i,j}, M)` directly into
`Ext¹(ρ_j, ρ_i ⊗ M)`. -/
noncomputable def multiBlockGMACocycleExtClass
    {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] [Algebra A S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type u₁} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    {i j : ι} (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (M : Type uM) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K))
    [HasExt.{wExt} (Rep.{max uS u₁ u₁ uM} S G)] :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →ₛₗ[algebraMap A S]
      Ext.{wExt}
        (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep (multiBlockGMADiagRep hinj j hIj hIS ρ)))
        (uliftRep.{uS, uG, u₁}
          (matrixRepTensor (M := M) (multiBlockGMADiagRep hinj i hIi hIS ρ))) 1 where
  toFun φ :=
    firstCohomologyToExt (ρ₁ := multiBlockGMADiagRep hinj i hIi hIS ρ)
      (ρ₂ := multiBlockGMADiagRep hinj j hIj hIS ρ) M
      (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ φ)
  map_add' φ₁ φ₂ := by rw [map_add, map_add]
  map_smul' a φ := by
    let c : NumberTheory.oneCocycleAddSubgroup G
        (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
          (multiBlockGMADiagRep hinj j hIj hIS ρ) M) :=
      ⟨multiBlockGMACocycle hinj hIi hIj hIS ρ φ,
        NumberTheory.mem_oneCocycleAddSubgroup_iff.mpr
          (isOneCocycle_multiBlockGMACocycle hinj hij hIi hIj hIS ρ φ)⟩
    have hcls : a • NumberTheory.firstCohomologyMk G _ c =
        algebraMap A S a • NumberTheory.firstCohomologyMk G _ c := by
      rw [NumberTheory.smul_firstCohomologyMk, NumberTheory.smul_firstCohomologyMk]
      congr 1
      apply Subtype.ext
      funext g
      apply BlockGMAAdjoint.ext
      ext p q
      simp [c, BlockGMAAdjoint.toMatrix_smul, algebraMap_smul]
    change firstCohomologyToExt (ρ₁ := multiBlockGMADiagRep hinj i hIi hIS ρ)
        (ρ₂ := multiBlockGMADiagRep hinj j hIj hIS ρ) M
        (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ (a • φ)) =
      algebraMap A S a • firstCohomologyToExt (ρ₁ := multiBlockGMADiagRep hinj i hIi hIS ρ)
        (ρ₂ := multiBlockGMADiagRep hinj j hIj hIS ρ) M
        (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ φ)
    rw [LinearMap.map_smul, multiBlockGMACocycleClass_apply]
    change firstCohomologyToExt M (a • NumberTheory.firstCohomologyMk G _ c) =
      algebraMap A S a • firstCohomologyToExt M (NumberTheory.firstCohomologyMk G _ c)
    rw [hcls, map_smul]

/-- Injectivity of `multiBlockGMACocycleExtClass` whenever `multiBlockGMACocycleClass` is
injective (in particular under Burnside + Nakayama surjectivity). -/
theorem multiBlockGMACocycleExtClass_injective
    {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] [Algebra A S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type u₁} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    {i j : ι} [Nonempty (d i)] [Nonempty (d j)] (hij : i ≠ j) {I : Ideal A}
    (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (M : Type uM) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K))
    [HasExt.{wExt} (Rep.{max uS u₁ u₁ uM} S G)]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
        ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ))) :
    Function.Injective (multiBlockGMACocycleExtClass hij hIi hIj hIS ρ M hinj :
      ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →ₛₗ[algebraMap A S]
        Ext.{wExt}
          (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep (multiBlockGMADiagRep hinj j hIj hIS ρ)))
          (uliftRep.{uS, uG, u₁}
            (matrixRepTensor (M := M) (multiBlockGMADiagRep hinj i hIi hIS ρ))) 1) :=
  (firstCohomologyToExt_injective M).comp
    (multiBlockGMACocycleClass_injective hinj hij hIi hIj hIS ρ hsurj)

end ExtRealization

end GaloisDeformation
