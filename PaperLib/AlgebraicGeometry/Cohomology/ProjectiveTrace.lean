module

public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveSetup
public import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv

/-!
# Projective Ordered Čech `Ext` and Canonical Top-Degree Trace

This module provides:
1. Ordered Čech cohomology on the standard affine cover of `projScheme k n`, bridged directly
   to `Ext(𝒪_{projScheme}, -)` with amplitude vanishing `Ext^q(𝒪, M) = 0` for `q ≥ n + 2`.
2. The explicit canonical top-degree trace
   `projTopTraceExt : Ext^{n+1}(𝒪_{projScheme}, 𝒪(-(n+2))) →ₗ[k] k` and its compatibility
   with sections on the top intersection open `D₊(∏ x_i)`.
3. Bundled twisting-sheaf `Ext(𝒪, -)` finiteness, vanishing, and duality facts on
   `projScheme k n`, plus surjectivity of `Sym^d ⟶ Hom(𝒪(m), 𝒪(m + d))`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite TopologicalSpace
open MonoidalCategory MonoidalClosed
open AlgebraicGeometry TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry.SerreDualityProof ZeroObject

universe u

namespace AlgebraicGeometry.SerreDualityProof

private local instance instLinearOrderULiftFin {n : ℕ} :
    LinearOrder (ULift.{u} (Fin (n + 2))) :=
  LinearOrder.lift' ULift.down ULift.down_injective

section AbstractCechExt

variable {k : Type u} [Field k]

private def extEqCohEquiv {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {M : X.Modules} {N : Y.Modules} (hMN : HEq M N) (q : ℕ) :
    Ext.{u} (structureModule X) M q ≃ₗ[k] Cohomology N q := by
  subst h
  have hEq : hX = hY := by
    cases hX; cases hY; congr 1; exact eq_of_heq hOver
  subst hEq
  have e : M = N := eq_of_heq hMN
  subst e
  exact extUnitCohomologyEquiv k q M

private def cechExtLinearEquiv {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    ((cechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).homology q ≃ₗ[k]
      Ext.{u} (structureModule X) M q :=
  (Scheme.Modules.homologyCechComplexLinearEquiv U hU hcov M q).trans
    (extUnitCohomologyEquiv k q M).symm

private lemma cechExtLinearEquiv_naturality {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) (q : ℕ)
    (x : ((cechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).homology q) :
    cechExtLinearEquiv (k := k) U hU hcov N q
        (HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map
            ((Scheme.Modules.sectionsBasePresheafFunctor k).map f)) q x) =
      (cechExtLinearEquiv (k := k) U hU hcov M q x).comp (Ext.mk₀ f) (add_zero q) := by
  apply (extUnitCohomologyEquiv k q N).injective
  dsimp only [cechExtLinearEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, extUnitCohomologyEquiv_naturality,
    LinearEquiv.apply_symm_apply, Scheme.Modules.cohomologyMapBaseLinear_apply]
  exact Scheme.Modules.homologyCechComplexLinearEquiv_naturality U hU hcov f q x

private def cechCoverOfEq {X Y : Scheme.{u}} (h : X = Y) {ι : Type u}
    (U : ι → Y.Opens) : ι → X.Opens := by
  subst h; exact U

private lemma isAffineOpen_inf_cechCoverOfEq {X Y : Scheme.{u}} (h : X = Y) {ι : Type u}
    (U : ι → Y.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (s : Finset ι) (hs : s.Nonempty) : IsAffineOpen (s.inf (cechCoverOfEq h U)) := by
  subst h; exact hU s hs

private lemma iSup_cechCoverOfEq_eq_top {X Y : Scheme.{u}} (h : X = Y) {ι : Type u}
    (U : ι → Y.Opens) (hcov : ⨆ i, U i = ⊤) : ⨆ i, cechCoverOfEq h U i = ⊤ := by
  subst h; exact hcov

private def orderedCechOfEqIso {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {ι : Type u} [LinearOrder ι] (U : ι → Y.Opens)
    {M : X.Modules} {N : Y.Modules} (hMN : HEq M N) (q : ℕ) :
    ((strictMonoCechComplexFunctor (cechCoverOfEq h U)).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).homology q ≅
    ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj N)).homology q := by
  subst h
  have hEq : hX = hY := by
    cases hX; cases hY; congr 1; exact eq_of_heq hOver
  subst hEq
  have e : M = N := eq_of_heq hMN
  subst e
  exact Iso.refl _

private lemma orderedCechOfEqIso_naturality {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {ι : Type u} [LinearOrder ι] (U : ι → Y.Opens)
    {M₁ M₂ : X.Modules} {N₁ N₂ : Y.Modules}
    (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) (f : M₁ ⟶ M₂) (q : ℕ) :
    HomologicalComplex.homologyMap
        ((strictMonoCechComplexFunctor (cechCoverOfEq h U)).map
          ((Scheme.Modules.sectionsBasePresheafFunctor k).map f)) q ≫
        (orderedCechOfEqIso (k := k) h hOver U h₂ q).hom =
      (orderedCechOfEqIso (k := k) h hOver U h₁ q).hom ≫
        HomologicalComplex.homologyMap
          ((strictMonoCechComplexFunctor U).map
            ((Scheme.Modules.sectionsBasePresheafFunctor k).map
              (homOfEqHEq h.symm h₁.symm h₂.symm f))) q := by
  subst h
  have hEq : hX = hY := by
    cases hX; cases hY; congr 1; exact eq_of_heq hOver
  subst hEq
  have e1 : M₁ = N₁ := eq_of_heq h₁
  have e2 : M₂ = N₂ := eq_of_heq h₂
  subst e1; subst e2
  rw [homOfEqHEq_rfl]
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  simp [cechCoverOfEq]

private def topTuple (n : ℕ) :
    { a : Fin (n + 2) → ULift.{u} (Fin (n + 2)) // StrictMono a } :=
  ⟨fun i ↦ ULift.up i, fun _ _ h ↦ h⟩

private lemma eq_topTuple (n : ℕ)
    (a : { a : Fin (n + 2) → ULift.{u} (Fin (n + 2)) // StrictMono a }) :
    a = topTuple n := by
  apply Subtype.ext
  funext i
  have hdown : StrictMono (fun j : Fin (n + 2) ↦ (a.1 j).down) := fun x y hxy ↦ a.2 hxy
  have hle : ∀ j : Fin (n + 2), j.1 ≤ ((a.1 j).down).1 := fun j ↦ by
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : ((a.1 j.castSucc).down).1 < ((a.1 j.succ).down).1 := hdown j.castSucc_lt_succ
      simp only [Fin.val_castSucc, Fin.val_succ] at ih hlt ⊢
      omega
  have hge : ∀ d : ℕ, ∀ j : Fin (n + 2), j.1 + d = n + 1 → ((a.1 j).down).1 ≤ j.1 := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have := (a.1 j).down.2
      omega
    | succ d ih =>
      intro j hj
      let j' : Fin (n + 2) := ⟨j.1 + 1, by omega⟩
      have hjlt : j < j' := by change j.1 < j.1 + 1; omega
      have hlt : ((a.1 j).down).1 < ((a.1 j').down).1 := hdown hjlt
      have hle' := ih j' (by change j.1 + 1 + d = n + 1; omega)
      have hval : j'.1 = j.1 + 1 := rfl
      omega
  have heq : ((a.1 i).down).1 = i.1 :=
    le_antisymm (hge (n + 1 - i.1) i (by omega)) (hle i)
  exact ULift.ext (Fin.ext heq)

private lemma isIso_genericCech_iCycles {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}
    (U : ULift.{u} (Fin (n + 2)) → X.Opens) (M : X.Modules) :
    IsIso (((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).sc (n + 1)).iCycles := by
  let K := (strictMonoCechComplexFunctor U).obj
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)
  have hnext : (ComplexShape.up ℕ).next (n + 1) = n + 2 :=
    (ComplexShape.up ℕ).next_eq' (by simp)
  have hzero : IsZero (K.sc (n + 1)).X₃ := by
    change IsZero (K.X ((ComplexShape.up ℕ).next (n + 1)))
    rw [hnext]
    exact isZero_strictMonoCechComplexFunctor_obj_X U (by simp [Nat.card_eq_fintype_card]) _
  exact (K.sc (n + 1)).isIso_iCycles (hzero.eq_of_tgt _ _)

private def genericCechICyclesIso {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}
    (U : ULift.{u} (Fin (n + 2)) → X.Opens) (M : X.Modules) :
    (((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).sc (n + 1)).cycles ≅
      (((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).sc (n + 1)).X₂ :=
  @asIso _ _ _ _
    (((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).sc (n + 1)).iCycles
    (isIso_genericCech_iCycles (k := k) U M)

private def genericFromTopOpenToCechHom {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}
    (U : ULift.{u} (Fin (n + 2)) → X.Opens) (Utop : X.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop) (M : X.Modules) :
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M).obj (op Utop) ⟶
      ((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).homology (n + 1) :=
  ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M).map (eqToHom hTop).op ≫
    strictMonoCechComplexLift U _ (fun a ↦ eqToHom (by rw [eq_topTuple n a])) ≫
    (genericCechICyclesIso (k := k) U M).inv ≫
    (((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).sc (n + 1)).homologyπ

private def genericFromTopOpenToCech {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}
    (U : ULift.{u} (Fin (n + 2)) → X.Opens) (Utop : X.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop) (M : X.Modules) :
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M).obj (op Utop) →ₗ[k]
      ((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).homology (n + 1) :=
  (genericFromTopOpenToCechHom (k := k) U Utop hTop M).hom

private def genericTopTraceOnOpenHom {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (Utop : X.Opens) (ω : X.Modules)
    (τ : ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).obj (op Utop) →ₗ[k] k) :
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).obj (op Utop) ⟶ ModuleCat.of k k :=
  ConcreteCategory.ofHom (C := ModuleCat.{u} k)
    (X := ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).obj (op Utop))
    (Y := ModuleCat.of k k) τ

private def genericTopTraceOnCechTop {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}
    (U : ULift.{u} (Fin (n + 2)) → X.Opens) (Utop : X.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop) (ω : X.Modules)
    (τ : ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).obj (op Utop) →ₗ[k] k) :
    ((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω)).X (n + 1) ⟶
      ModuleCat.of k k :=
  strictMonoCechComplexπ U _ (topTuple n) ≫
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map (eqToHom hTop.symm).op ≫
    genericTopTraceOnOpenHom (k := k) Utop ω τ

private lemma genericTopTraceCech_hcomp {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}
    (U : ULift.{u} (Fin (n + 2)) → X.Opens) (Utop : X.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop) (ω : X.Modules)
    (τ : ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).obj (op Utop) →ₗ[k] k)
    (hτ : ∀ (m : Fin (n + 2)),
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
        (Pi.lift fun x : Fin (n + 1) ↦
          Pi.π (fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) (m.succAbove x)).op ≫
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map (eqToHom hTop.symm).op ≫
        genericTopTraceOnOpenHom (k := k) Utop ω τ = 0) :
    (((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω)).sc (n + 1)).toCycles ≫
      ((((strictMonoCechComplexFunctor U).obj
          ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω)).sc (n + 1)).iCycles ≫
        genericTopTraceOnCechTop (k := k) U Utop hTop ω τ) = 0 := by
  let Sω := (Scheme.Modules.sectionsBasePresheafFunctor k).obj ω
  let K := (strictMonoCechComplexFunctor U).obj Sω
  let eInv : Sω.obj (op (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j))) ⟶
      Sω.obj (op Utop) :=
    Sω.map (eqToHom hTop.symm).op
  have hprev : (ComplexShape.up ℕ).prev (n + 1) = n := (ComplexShape.up ℕ).prev_eq' (by simp)
  have hdeq : ∀ {m : ℕ} (hm : m = n),
      K.d m (n + 1) = eqToHom (congrArg K.X hm) ≫ K.d n (n + 1) := by rintro _ rfl; simp
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ genericTopTraceOnCechTop (k := k) U Utop hTop ω τ)
    (ShortComplex.toCycles_i _)).trans ?_
  change K.d ((ComplexShape.up ℕ).prev (n + 1)) (n + 1) ≫
    (strictMonoCechComplexπ U Sω (topTuple n) ≫ eInv ≫
      genericTopTraceOnOpenHom (k := k) Utop ω τ) = 0
  rw [hdeq hprev, Category.assoc]
  suffices hkd : K.d n (n + 1) ≫ strictMonoCechComplexπ U Sω (topTuple n) ≫
      eInv ≫ genericTopTraceOnOpenHom (k := k) Utop ω τ = 0 by
    rw [hkd, Limits.comp_zero]
  rw [← Category.assoc]
  dsimp only [K]
  rw [strictMonoCechComplexFunctor_obj_d_comp_π, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [Preadditive.zsmul_comp, Category.assoc, hτ m, Limits.comp_zero, smul_zero]

private def genericTopTraceCechHom {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}
    (U : ULift.{u} (Fin (n + 2)) → X.Opens) (Utop : X.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop) (ω : X.Modules)
    (τ : ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).obj (op Utop) →ₗ[k] k)
    (hτ : ∀ (m : Fin (n + 2)),
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
        (Pi.lift fun x : Fin (n + 1) ↦
          Pi.π (fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) (m.succAbove x)).op ≫
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map (eqToHom hTop.symm).op ≫
        genericTopTraceOnOpenHom (k := k) Utop ω τ = 0) :
    ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω)).homology (n + 1) ⟶
      ModuleCat.of k k :=
  (((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω)).sc (n + 1)).descHomology
    ((((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω)).sc (n + 1)).iCycles ≫
      genericTopTraceOnCechTop (k := k) U Utop hTop ω τ)
    (genericTopTraceCech_hcomp (k := k) U Utop hTop ω τ hτ)

private def genericTopTraceCech {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}
    (U : ULift.{u} (Fin (n + 2)) → X.Opens) (Utop : X.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop) (ω : X.Modules)
    (τ : ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).obj (op Utop) →ₗ[k] k)
    (hτ : ∀ (m : Fin (n + 2)),
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
        (Pi.lift fun x : Fin (n + 1) ↦
          Pi.π (fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) (m.succAbove x)).op ≫
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map (eqToHom hTop.symm).op ≫
        genericTopTraceOnOpenHom (k := k) Utop ω τ = 0) :
    ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω)).homology (n + 1) →ₗ[k] k :=
  (genericTopTraceCechHom (k := k) U Utop hTop ω τ hτ).hom

private lemma genericTopTraceCech_comp_fromTopOpen {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {n : ℕ} (U : ULift.{u} (Fin (n + 2)) → X.Opens) (Utop : X.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop) (ω : X.Modules)
    (τ : ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).obj (op Utop) →ₗ[k] k)
    (hτ : ∀ (m : Fin (n + 2)),
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
        (Pi.lift fun x : Fin (n + 1) ↦
          Pi.π (fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) (m.succAbove x)).op ≫
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map (eqToHom hTop.symm).op ≫
        genericTopTraceOnOpenHom (k := k) Utop ω τ = 0)
    (M : X.Modules) (f : M ⟶ ω) (s : Γ(M, Utop)) :
    genericTopTraceCech (k := k) U Utop hTop ω τ hτ
        (HomologicalComplex.homologyMap
          ((strictMonoCechComplexFunctor U).map
            ((Scheme.Modules.sectionsBasePresheafFunctor k).map f)) (n + 1)
          (genericFromTopOpenToCech (k := k) U Utop hTop M s)) =
      τ (f.app Utop s) := by
  let SM := (Scheme.Modules.sectionsBasePresheafFunctor k).obj M
  let Sω := (Scheme.Modules.sectionsBasePresheafFunctor k).obj ω
  let α := (strictMonoCechComplexFunctor U).map
    ((Scheme.Modules.sectionsBasePresheafFunctor k).map f)
  dsimp only [genericTopTraceCech, genericFromTopOpenToCech]
  let sα := (HomologicalComplex.shortComplexFunctor _ _ (n + 1)).map α
  have hcyc : (genericCechICyclesIso (k := k) U M).inv ≫
      (((strictMonoCechComplexFunctor U).obj SM).sc (n + 1)).homologyπ ≫
      ShortComplex.homologyMap sα =
      sα.τ₂ ≫ (genericCechICyclesIso (k := k) U ω).inv ≫
        (((strictMonoCechComplexFunctor U).obj Sω).sc (n + 1)).homologyπ := by
    have h1 : (((strictMonoCechComplexFunctor U).obj SM).sc (n + 1)).homologyπ ≫
        ShortComplex.homologyMap sα =
        ShortComplex.cyclesMap sα ≫
          (((strictMonoCechComplexFunctor U).obj Sω).sc (n + 1)).homologyπ :=
      ShortComplex.homologyπ_naturality sα
    have h2 : (genericCechICyclesIso (k := k) U M).inv ≫ ShortComplex.cyclesMap sα =
        sα.τ₂ ≫ (genericCechICyclesIso (k := k) U ω).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact ShortComplex.cyclesMap_i sα
    calc _ = ((genericCechICyclesIso (k := k) U M).inv ≫ ShortComplex.cyclesMap sα) ≫
            (((strictMonoCechComplexFunctor U).obj Sω).sc (n + 1)).homologyπ := by
              rw [h1, ← Category.assoc]
      _ = sα.τ₂ ≫ (genericCechICyclesIso (k := k) U ω).inv ≫
            (((strictMonoCechComplexFunctor U).obj Sω).sc (n + 1)).homologyπ := by
              rw [h2, Category.assoc]
  have htot : genericFromTopOpenToCechHom (k := k) U Utop hTop M ≫
      HomologicalComplex.homologyMap α (n + 1) ≫
      genericTopTraceCechHom (k := k) U Utop hTop ω τ hτ =
      ((Scheme.Modules.sectionsBasePresheafFunctor k).map f).app (op Utop) ≫
        genericTopTraceOnOpenHom (k := k) Utop ω τ := by
    dsimp only [genericFromTopOpenToCechHom, genericTopTraceCechHom]
    let dH := (((strictMonoCechComplexFunctor U).obj Sω).sc (n + 1)).descHomology
      ((((strictMonoCechComplexFunctor U).obj Sω).sc (n + 1)).iCycles ≫
        genericTopTraceOnCechTop (k := k) U Utop hTop ω τ)
      (genericTopTraceCech_hcomp (k := k) U Utop hTop ω τ hτ)
    have hinv : (genericCechICyclesIso (k := k) U ω).inv ≫
        (((strictMonoCechComplexFunctor U).obj Sω).sc (n + 1)).iCycles = 𝟙 _ :=
      (genericCechICyclesIso (k := k) U ω).inv_hom_id
    have hstep : ((genericCechICyclesIso (k := k) U M).inv ≫
          (((strictMonoCechComplexFunctor U).obj SM).sc (n + 1)).homologyπ) ≫
        HomologicalComplex.homologyMap α (n + 1) ≫ dH =
        α.f (n + 1) ≫ genericTopTraceOnCechTop (k := k) U Utop hTop ω τ := by
      change ((genericCechICyclesIso (k := k) U M).inv ≫
          (((strictMonoCechComplexFunctor U).obj SM).sc (n + 1)).homologyπ) ≫
        ShortComplex.homologyMap sα ≫ dH =
        sα.τ₂ ≫ genericTopTraceOnCechTop (k := k) U Utop hTop ω τ
      calc _ = ((genericCechICyclesIso (k := k) U M).inv ≫
              (((strictMonoCechComplexFunctor U).obj SM).sc (n + 1)).homologyπ ≫
              ShortComplex.homologyMap sα) ≫ dH := by
              simp only [Category.assoc]
        _ = (sα.τ₂ ≫ (genericCechICyclesIso (k := k) U ω).inv ≫
              (((strictMonoCechComplexFunctor U).obj Sω).sc (n + 1)).homologyπ) ≫ dH := by
              rw [hcyc]
        _ = sα.τ₂ ≫ ((genericCechICyclesIso (k := k) U ω).inv ≫
              (((strictMonoCechComplexFunctor U).obj Sω).sc (n + 1)).iCycles) ≫
            genericTopTraceOnCechTop (k := k) U Utop hTop ω τ := by
              simp only [Category.assoc, dH, ShortComplex.π_descHomology]
        _ = sα.τ₂ ≫ genericTopTraceOnCechTop (k := k) U Utop hTop ω τ :=
              congrArg (sα.τ₂ ≫ ·)
                ((congrArg (· ≫ genericTopTraceOnCechTop (k := k) U Utop hTop ω τ) hinv).trans
                  (Category.id_comp _))
    have hstep' : (SM.map (eqToHom hTop).op ≫
        strictMonoCechComplexLift U SM (fun a ↦ eqToHom (by rw [eq_topTuple n a])) ≫
        (genericCechICyclesIso (k := k) U M).inv ≫
        (((strictMonoCechComplexFunctor U).obj SM).sc (n + 1)).homologyπ) ≫
        HomologicalComplex.homologyMap α (n + 1) ≫ dH =
        SM.map (eqToHom hTop).op ≫
        strictMonoCechComplexLift U SM (fun a ↦ eqToHom (by rw [eq_topTuple n a])) ≫
        α.f (n + 1) ≫ genericTopTraceOnCechTop (k := k) U Utop hTop ω τ := by
      refine Eq.trans ?_ (congrArg (fun g ↦ SM.map (eqToHom hTop).op ≫
        strictMonoCechComplexLift U SM (fun a ↦ eqToHom (by rw [eq_topTuple n a])) ≫ g) hstep)
      refine (Category.assoc _ _ _).trans ?_
      refine congrArg (SM.map (eqToHom hTop).op ≫ ·) ?_
      refine (Category.assoc _ _ _).trans ?_
      rfl
    have htail : SM.map (eqToHom hTop).op ≫
        strictMonoCechComplexLift U SM (fun a ↦ eqToHom (by rw [eq_topTuple n a])) ≫
        α.f (n + 1) ≫ genericTopTraceOnCechTop (k := k) U Utop hTop ω τ =
        ((Scheme.Modules.sectionsBasePresheafFunctor k).map f).app (op Utop) ≫
          genericTopTraceOnOpenHom (k := k) Utop ω τ := by
      dsimp only [genericTopTraceOnCechTop, SM, Sω, α]
      rw [← Category.assoc (strictMonoCechComplexLift _ _ _),
        ← Category.assoc (strictMonoCechComplexLift _ _ _ ≫ _),
        Category.assoc (strictMonoCechComplexLift _ _ _), strictMonoCechComplexFunctor_map_f_π,
        strictMonoCechComplexLift_π_assoc]
      simp only [eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (((Scheme.Modules.sectionsBasePresheafFunctor k).obj M).map _),
        ((Scheme.Modules.sectionsBasePresheafFunctor k).map f).naturality, Category.assoc,
        ← Category.assoc (((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map _),
        ← CategoryTheory.Functor.map_comp, ← op_comp,
        eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact hstep'.trans htail
  exact ConcreteCategory.congr_hom htot s

private def genericOrderedCechCompIso {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (M : X.Modules) (q : ℕ) :
    ((cechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).homology q ≅
      ((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).homology q :=
  asIso (HomologicalComplex.homologyMap
    ((toStrictMonoCechComplex U).app
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)) q)

private def genericOrderedCechExtEquiv {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).homology q ≃ₗ[k]
      Ext.{u} (structureModule X) M q :=
  (genericOrderedCechCompIso (k := k) U M q).symm.toLinearEquiv.trans
    (cechExtLinearEquiv (k := k) U hU hcov M q)

private lemma genericOrderedCechExtEquiv_naturality {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) (q : ℕ)
    (x : ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)).homology q) :
    genericOrderedCechExtEquiv (k := k) U hU hcov N q
        (HomologicalComplex.homologyMap
          ((strictMonoCechComplexFunctor U).map
            ((Scheme.Modules.sectionsBasePresheafFunctor k).map f)) q x) =
      (genericOrderedCechExtEquiv (k := k) U hU hcov M q x).comp (Ext.mk₀ f) (add_zero q) := by
  let S := Scheme.Modules.sectionsBasePresheafFunctor (X := X) k
  let iM := genericOrderedCechCompIso (k := k) U M q
  let iN := genericOrderedCechCompIso (k := k) U N q
  let cf := HomologicalComplex.homologyMap ((cechComplexFunctor U).map (S.map f)) q
  let of_ := HomologicalComplex.homologyMap ((strictMonoCechComplexFunctor U).map (S.map f)) q
  have hsq : iM.hom ≫ of_ = cf ≫ iN.hom := by
    change HomologicalComplex.homologyMap _ q ≫ of_ = cf ≫ HomologicalComplex.homologyMap _ q
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← (toStrictMonoCechComplex U).naturality (S.map f)]
  have hinv : of_ ≫ iN.inv = iM.inv ≫ cf := by
    calc of_ ≫ iN.inv = (iM.inv ≫ iM.hom) ≫ of_ ≫ iN.inv := by simp
      _ = iM.inv ≫ (iM.hom ≫ of_) ≫ iN.inv := by simp only [Category.assoc]
      _ = iM.inv ≫ (cf ≫ iN.hom) ≫ iN.inv := by rw [hsq]
      _ = iM.inv ≫ cf := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let y := iM.symm.toLinearEquiv x
  have h1 : iN.symm.toLinearEquiv (of_ x) = cf y := ConcreteCategory.congr_hom hinv x
  dsimp only [genericOrderedCechExtEquiv, LinearEquiv.trans_apply]
  change cechExtLinearEquiv (k := k) U hU hcov N q (iN.symm.toLinearEquiv (of_ x)) = _
  rw [h1]
  exact cechExtLinearEquiv_naturality (k := k) U hU hcov f q y

private lemma generic_subsingleton_ext_of_card_le {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {n : ℕ} (U : ULift.{u} (Fin (n + 2)) → X.Opens)
    (hU : ∀ s : Finset (ULift.{u} (Fin (n + 2))), s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) (hq : n + 2 ≤ q) :
    Subsingleton (Ext.{u} (structureModule X) M q) := by
  let K := (strictMonoCechComplexFunctor U).obj
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj M)
  have hzero : IsZero (K.X q) :=
    isZero_strictMonoCechComplexFunctor_obj_X U (by simp [Nat.card_eq_fintype_card]; omega) _
  have hhom : IsZero (K.homology q) := (K.sc q).isZero_homology_of_isZero_X₂ hzero
  have _ : Subsingleton (K.homology q) :=
    ⟨fun a b ↦ by
      have ha : a = 0 := by
        have := ConcreteCategory.congr_hom (hhom.eq_of_src (𝟙 _) 0) a
        simpa using this
      have hb : b = 0 := by
        have := ConcreteCategory.congr_hom (hhom.eq_of_src (𝟙 _) 0) b
        simpa using this
      rw [ha, hb]⟩
  exact (genericOrderedCechExtEquiv (k := k) U hU hcov M q).symm.toEquiv.subsingleton

private def genericOrderedCechEqExtEquiv {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {n : ℕ} (U : ULift.{u} (Fin (n + 2)) → Y.Opens)
    (hU : ∀ s : Finset (ULift.{u} (Fin (n + 2))), s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) {MX : X.Modules} [MX.IsQuasicoherent] {MY : Y.Modules}
    (hM : HEq MX MY) (q : ℕ) :
    ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj MY)).homology q ≃ₗ[k]
      Ext.{u} (structureModule X) MX q :=
  (orderedCechOfEqIso (k := k) h hOver U hM q).symm.toLinearEquiv.trans
    (genericOrderedCechExtEquiv (k := k) (cechCoverOfEq h U)
      (isAffineOpen_inf_cechCoverOfEq h U hU) (iSup_cechCoverOfEq_eq_top h U hcov) MX q)

private lemma genericOrderedCechEqExtEquiv_naturality {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {n : ℕ} (U : ULift.{u} (Fin (n + 2)) → Y.Opens)
    (hU : ∀ s : Finset (ULift.{u} (Fin (n + 2))), s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤)
    {M₁ M₂ : X.Modules} [M₁.IsQuasicoherent] [M₂.IsQuasicoherent]
    {N₁ N₂ : Y.Modules} (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) (f : M₁ ⟶ M₂)
    (q : ℕ)
    (x : ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj N₁)).homology q) :
    genericOrderedCechEqExtEquiv (k := k) h hOver U hU hcov h₂ q
        (HomologicalComplex.homologyMap
          ((strictMonoCechComplexFunctor U).map
            ((Scheme.Modules.sectionsBasePresheafFunctor k).map
              (homOfEqHEq h.symm h₁.symm h₂.symm f))) q x) =
      (genericOrderedCechEqExtEquiv (k := k) h hOver U hU hcov h₁ q x).comp
        (Ext.mk₀ f) (add_zero q) := by
  let iA := orderedCechOfEqIso (k := k) h hOver U h₁ q
  let iB := orderedCechOfEqIso (k := k) h hOver U h₂ q
  let mP := HomologicalComplex.homologyMap
    ((strictMonoCechComplexFunctor (cechCoverOfEq h U)).map
      ((Scheme.Modules.sectionsBasePresheafFunctor k).map f)) q
  let mU := HomologicalComplex.homologyMap
    ((strictMonoCechComplexFunctor U).map
      ((Scheme.Modules.sectionsBasePresheafFunctor k).map
        (homOfEqHEq h.symm h₁.symm h₂.symm f))) q
  have hsq : mP ≫ iB.hom = iA.hom ≫ mU :=
    orderedCechOfEqIso_naturality (k := k) h hOver U h₁ h₂ f q
  have hinv : mU ≫ iB.inv = iA.inv ≫ mP := by
    calc mU ≫ iB.inv = (iA.inv ≫ iA.hom) ≫ mU ≫ iB.inv := by simp
      _ = iA.inv ≫ (iA.hom ≫ mU) ≫ iB.inv := by simp only [Category.assoc]
      _ = iA.inv ≫ (mP ≫ iB.hom) ≫ iB.inv := by rw [← hsq]
      _ = iA.inv ≫ mP := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h1 : iB.symm.toLinearEquiv (mU x) = mP (iA.symm.toLinearEquiv x) :=
    ConcreteCategory.congr_hom hinv x
  dsimp only [genericOrderedCechEqExtEquiv, LinearEquiv.trans_apply]
  change genericOrderedCechExtEquiv (k := k) (cechCoverOfEq h U)
      (isAffineOpen_inf_cechCoverOfEq h U hU) (iSup_cechCoverOfEq_eq_top h U hcov) M₂ q
      (iB.symm.toLinearEquiv (mU x)) = _
  rw [h1]
  exact genericOrderedCechExtEquiv_naturality (k := k) (cechCoverOfEq h U)
    (isAffineOpen_inf_cechCoverOfEq h U hU) (iSup_cechCoverOfEq_eq_top h U hcov) f q
    (iA.symm.toLinearEquiv x)

private def genericTopTraceExt {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {n : ℕ} (U : ULift.{u} (Fin (n + 2)) → Y.Opens)
    (hU : ∀ s : Finset (ULift.{u} (Fin (n + 2))), s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) (Utop : Y.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop)
    {ωX : X.Modules} [ωX.IsQuasicoherent] {ωY : Y.Modules} (hω : HEq ωX ωY)
    (τ : ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ωY).obj (op Utop) →ₗ[k] k)
    (hτ : ∀ (m : Fin (n + 2)),
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ωY).map
        (Pi.lift fun x : Fin (n + 1) ↦
          Pi.π (fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) (m.succAbove x)).op ≫
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ωY).map (eqToHom hTop.symm).op ≫
        genericTopTraceOnOpenHom (k := k) Utop ωY τ = 0) :
    Ext.{u} (structureModule X) ωX (n + 1) →ₗ[k] k :=
  (genericTopTraceCech (k := k) U Utop hTop ωY τ hτ).comp
    (genericOrderedCechEqExtEquiv (k := k) h hOver U hU hcov hω (n + 1)).symm.toLinearMap

private def genericFromTopOpenToExt {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {n : ℕ} (U : ULift.{u} (Fin (n + 2)) → Y.Opens)
    (hU : ∀ s : Finset (ULift.{u} (Fin (n + 2))), s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) (Utop : Y.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop)
    {MX : X.Modules} [MX.IsQuasicoherent] {MY : Y.Modules} (hM : HEq MX MY) :
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj MY).obj (op Utop) →ₗ[k]
      Ext.{u} (structureModule X) MX (n + 1) :=
  (genericOrderedCechEqExtEquiv (k := k) h hOver U hU hcov hM (n + 1)).toLinearMap.comp
    (genericFromTopOpenToCech (k := k) U Utop hTop MY)

private lemma genericTopTraceExt_comp_fromTopOpen {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {n : ℕ} (U : ULift.{u} (Fin (n + 2)) → Y.Opens)
    (hU : ∀ s : Finset (ULift.{u} (Fin (n + 2))), s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) (Utop : Y.Opens)
    (hTop : (∏ᶜ fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) = Utop)
    {ωX : X.Modules} [ωX.IsQuasicoherent] {ωY : Y.Modules} (hω : HEq ωX ωY)
    (τ : ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ωY).obj (op Utop) →ₗ[k] k)
    (hτ : ∀ (m : Fin (n + 2)),
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ωY).map
        (Pi.lift fun x : Fin (n + 1) ↦
          Pi.π (fun j : Fin (n + 2) ↦ U ((topTuple n).1 j)) (m.succAbove x)).op ≫
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ωY).map (eqToHom hTop.symm).op ≫
        genericTopTraceOnOpenHom (k := k) Utop ωY τ = 0)
    {MX : X.Modules} [MX.IsQuasicoherent] {MY : Y.Modules} (hM : HEq MX MY)
    (f : MX ⟶ ωX)
    (s : ((Scheme.Modules.sectionsBasePresheafFunctor k).obj MY).obj (op Utop)) :
    genericTopTraceExt (k := k) h hOver U hU hcov Utop hTop hω τ hτ
        ((genericFromTopOpenToExt (k := k) h hOver U hU hcov Utop hTop hM s).comp
          (Ext.mk₀ f) (add_zero (n + 1))) =
      τ ((homOfEqHEq h.symm hM.symm hω.symm f).app Utop s) := by
  dsimp only [genericFromTopOpenToExt, genericTopTraceExt, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [← genericOrderedCechEqExtEquiv_naturality (k := k) h hOver U hU hcov hM hω f (n + 1),
    LinearEquiv.symm_apply_apply]
  exact genericTopTraceCech_comp_fromTopOpen (k := k) U Utop hTop ωY τ hτ MY
    (homOfEqHEq h.symm hM.symm hω.symm f) s

end AbstractCechExt

section ProjectiveTrace

variable (k : Type u) [Field k] (n : ℕ)

/-- `k`-linear equivalence on `Ext(𝒪, pTwist m)` along an equality of twists. -/
def pTwistExtEquivOfEq {a b : ℤ} (h : a = b) (q : ℕ) :
    Ext.{u} (structureModule (projScheme k n)) (pTwist k n a) q ≃ₗ[k]
      Ext.{u} (structureModule (projScheme k n)) (pTwist k n b) q :=
  TauCeti.extLinearEquivOfIso k (Iso.refl _) (eqToIso (congrArg (pTwist k n) h)) q

/-- Bundled twisting-sheaf `Ext(𝒪, -)` vanishing, finiteness, and top-degree duality facts on
`projScheme k n`. -/
theorem pTwistExtFacts (m : ℤ) :
    ((-(n + 2 : ℤ) < m) →
      Subsingleton (Ext.{u} (structureModule (projScheme k n)) (pTwist k n m) (n + 1))) ∧
    ((m < 0) →
      Subsingleton (Ext.{u} (structureModule (projScheme k n)) (pTwist k n m) 0)) ∧
    (∀ q : ℕ, 0 < q → q < n + 1 →
      Subsingleton (Ext.{u} (structureModule (projScheme k n)) (pTwist k n m) q)) ∧
    (∀ q : ℕ, Module.Finite k
      (Ext.{u} (structureModule (projScheme k n)) (pTwist k n m) q)) ∧
    Nonempty (Ext.{u} (structureModule (projScheme k n)) (pTwist k n m) (n + 1) ≃ₗ[k]
      Module.Dual k
        (Ext.{u} (structureModule (projScheme k n))
          (pTwist k n (-m - (n + 2 : ℤ))) 0)) := by
  have hcard : Fintype.card (Fin (n + 2)) = n + 2 := Fintype.card_fin (n + 2)
  let eqC (r : ℤ) (q : ℕ) :
      Ext.{u} (structureModule (projScheme k n)) (pTwist k n r) q ≃ₗ[k]
        Cohomology (Proj.twistingSheaf (projGrading k n) r) q :=
    extEqCohEquiv (k := k) (projScheme_eq k n) (projSchemeToSpec_heq k n) (pTwist_heq k n r) q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    have _ : Subsingleton (Cohomology (Proj.twistingSheaf (projGrading k n) m) (n + 1)) :=
      (projBasis k n).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
        (by rw [hcard]; omega) (Nat.succ_pos n)
    exact (eqC m (n + 1)).toEquiv.subsingleton
  · intro hm
    have _ : Subsingleton (Cohomology (Proj.twistingSheaf (projGrading k n) m) 0) :=
      TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hm (projBasis k n)
    exact (eqC m 0).toEquiv.subsingleton
  · intro q hq0 hqn
    have _ : Subsingleton (Cohomology (Proj.twistingSheaf (projGrading k n) m) q) :=
      (projBasis k n).subsingleton_cohomology_twistingSheaf_of_lt_card m hq0 (by rw [hcard]; omega)
    exact (eqC m q).toEquiv.subsingleton
  · intro q
    have _ : Module.Finite k (Cohomology (Proj.twistingSheaf (projGrading k n) m) q) :=
      (projBasis k n).finite_cohomology_twistingSheaf m q
    exact Module.Finite.equiv (eqC m q).symm
  · obtain ⟨eDual⟩ :=
      (projBasis k n).nonempty_cohomology_top_twistingSheaf_linearEquiv_dual_zero m hcard
    let e0 := eqC (-m - (n + 2 : ℤ)) 0
    let eTop := eqC m (n + 1)
    let eDual0 :
        Module.Dual k
          (Cohomology (Proj.twistingSheaf (projGrading k n) (-m - (n + 2 : ℤ))) 0) ≃ₗ[k]
          Module.Dual k (Ext.{u} (structureModule (projScheme k n))
            (pTwist k n (-m - (n + 2 : ℤ))) 0) :=
      { toFun := e0.toLinearMap.dualMap
        invFun := e0.symm.toLinearMap.dualMap
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun φ ↦ by ext x; simp
        right_inv := fun φ ↦ by ext x; simp }
    exact ⟨eTop.trans (eDual.trans eDual0)⟩

/-! #### Ordered Čech Cohomology and the Top Trace Functional -/

private abbrev cechCover : ULift.{u} (Fin (n + 2)) → (Proj (projGrading k n)).Opens :=
  fun i ↦ pOpen k n i.down

private lemma cechCover_inf_eq_basicOpen (s : Finset (ULift.{u} (Fin (n + 2)))) :
    s.inf (cechCover k n) =
      Proj.basicOpen (projGrading k n) (∏ i ∈ s, pCoord k n i.down) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Finset.prod_empty]
    exact (Proj.basicOpen_one (projGrading k n)).symm
  | @insert a t ha ih =>
    rw [Finset.inf_insert, Finset.prod_insert ha, Proj.basicOpen_mul, ih]

private lemma prod_pCoord_mem (s : Finset (Fin (n + 2))) :
    (∏ i ∈ s, pCoord k n i) ∈ projGrading k n s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm t.card 1]
    exact SetLike.mul_mem_graded (pCoord_mem k n a) ih

private lemma isAffineOpen_inf_cechCover (s : Finset (ULift.{u} (Fin (n + 2))))
    (hs : s.Nonempty) : IsAffineOpen (s.inf (cechCover k n)) := by
  rw [cechCover_inf_eq_basicOpen]
  have hmem : (∏ i ∈ s, pCoord k n i.down) ∈ projGrading k n s.card := by
    have heq : (∏ i ∈ s, pCoord k n i.down) =
        ∏ j ∈ s.image ULift.down, pCoord k n j :=
      (Finset.prod_image fun _ _ _ _ h ↦ ULift.down_injective h).symm
    have hcard : (s.image ULift.down).card = s.card :=
      Finset.card_image_of_injective s ULift.down_injective
    rw [heq, ← hcard]
    exact prod_pCoord_mem k n (s.image ULift.down)
  exact Proj.isAffineOpen_basicOpen (projGrading k n) _ hmem hs.card_pos

private lemma iSup_cechCover_eq_top : ⨆ i, cechCover k n i = ⊤ := by
  rw [← iSup_pOpen_eq_top k n]
  exact le_antisymm (iSup_le fun i ↦ le_iSup (pOpen k n) i.down)
    (iSup_le fun i ↦ le_iSup (cechCover k n) (ULift.up i))

/-- Amplitude vanishing on `projScheme k n`: `Ext^q(𝒪, M) = 0` for every quasi-coherent `M` and
every `q ≥ n + 2`. -/
theorem subsingleton_ext_projScheme_of_card_le (M : (projScheme k n).Modules)
    [M.IsQuasicoherent] (q : ℕ) (hq : n + 2 ≤ q) :
    Subsingleton (Ext.{u} (structureModule (projScheme k n)) M q) :=
  generic_subsingleton_ext_of_card_le (k := k)
    (cechCoverOfEq (projScheme_eq k n) (cechCover k n))
    (isAffineOpen_inf_cechCoverOfEq (projScheme_eq k n) (cechCover k n)
      (isAffineOpen_inf_cechCover k n))
    (iSup_cechCoverOfEq_eq_top (projScheme_eq k n) (cechCover k n) (iSup_cechCover_eq_top k n))
    M q hq

/-- Product of all `n + 2` homogeneous coordinate generators `X_0 ⋯ X_{n+1}`. -/
abbrev prodCoord : SymmetricAlgebra k (Fin (n + 2) → k) :=
  ∏ i : Fin (n + 2), pCoord k n i

lemma prodCoord_mem : prodCoord k n ∈ projGrading k n (n + 2) := by
  simpa using prod_pCoord_mem k n Finset.univ

private abbrev prodCoordWithout (m : Fin (n + 2)) : SymmetricAlgebra k (Fin (n + 2) → k) :=
  ∏ i ∈ Finset.univ.erase m, pCoord k n i

private lemma prodCoordWithout_mem (m : Fin (n + 2)) :
    prodCoordWithout k n m ∈ projGrading k n (n + 1) := by
  have h := prod_pCoord_mem k n (Finset.univ.erase m)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ m)] using h

private lemma pi_topTuple_eq :
    (∏ᶜ fun j : Fin (n + 2) ↦ cechCover k n ((topTuple n).1 j)) =
      Proj.basicOpen (projGrading k n) (prodCoord k n) := by
  have h1 : (∏ᶜ fun j : Fin (n + 2) ↦ cechCover k n ((topTuple n).1 j)) =
      Finset.univ.inf (cechCover k n) := by
    apply le_antisymm
    · rw [Finset.le_inf_iff]
      intro i _
      exact leOfHom (Pi.π (fun j : Fin (n + 2) ↦ cechCover k n ((topTuple n).1 j)) i.down)
    · exact leOfHom (Pi.lift fun j ↦ homOfLE (Finset.inf_le (Finset.mem_univ (ULift.up j))))
  rw [h1, cechCover_inf_eq_basicOpen]
  congr 1
  exact Finset.prod_equiv Equiv.ulift (by simp) (by simp)

private lemma pi_faceTuple_eq (m : Fin (n + 2)) :
    (∏ᶜ fun j : Fin (n + 1) ↦ cechCover k n ((topTuple n).1 (m.succAbove j))) =
      Proj.basicOpen (projGrading k n) (prodCoordWithout k n m) := by
  let S : Finset (ULift.{u} (Fin (n + 2))) := Finset.univ.erase (ULift.up m)
  have h1 : (∏ᶜ fun j : Fin (n + 1) ↦ cechCover k n ((topTuple n).1 (m.succAbove j))) =
      S.inf (cechCover k n) := by
    apply le_antisymm
    · rw [Finset.le_inf_iff]
      intro i hi
      have hne : i.down ≠ m := fun h ↦ (Finset.mem_erase.mp hi).1 (ULift.ext h)
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      have hle : (∏ᶜ fun l : Fin (n + 1) ↦ cechCover k n ((topTuple n).1 (m.succAbove l))) ≤
          cechCover k n ((topTuple n).1 (m.succAbove j)) :=
        leOfHom (Pi.π _ j)
      simpa [topTuple, hj] using hle
    · refine leOfHom (Pi.lift fun j ↦ homOfLE (Finset.inf_le ?_))
      refine Finset.mem_erase.mpr
        ⟨fun h ↦ m.succAbove_ne j (congrArg ULift.down h), Finset.mem_univ _⟩
  rw [h1, cechCover_inf_eq_basicOpen]
  congr 1
  exact Finset.prod_equiv Equiv.ulift (fun i ↦ by simp [S, ULift.ext_iff]) (by simp)

/-- All-ones multi-index `(1, ..., 1) : Fin (n + 2) →₀ ℕ`. -/
abbrev onesExp : Fin (n + 2) →₀ ℕ :=
  ∑ i : Fin (n + 2), Finsupp.single i 1

@[simp]
lemma onesExp_apply (i : Fin (n + 2)) : onesExp n i = 1 := by
  simp [onesExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma equivMvPolynomial_prodCoord :
    SymmetricAlgebra.equivMvPolynomial (projBasis k n) (prodCoord k n) =
      MvPolynomial.monomial (onesExp n) (1 : k) := by
  rw [prodCoord, map_prod]
  have hX (i : Fin (n + 2)) :
      SymmetricAlgebra.equivMvPolynomial (projBasis k n) (pCoord k n i) =
        MvPolynomial.monomial (Finsupp.single i 1) (1 : k) := by
    rw [SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_basis, MvPolynomial.X]
  simp_rw [hX]
  have hprod (s : Finset (Fin (n + 2))) :
      ∏ i ∈ s, MvPolynomial.monomial (Finsupp.single i 1) (1 : k) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i 1) (1 : k) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact hprod Finset.univ

private lemma equivMvPolynomial_prodCoord_pow (r : ℕ) :
    SymmetricAlgebra.equivMvPolynomial (projBasis k n) (prodCoord k n ^ r) =
      MvPolynomial.monomial (r • onesExp n) (1 : k) := by
  rw [map_pow, equivMvPolynomial_prodCoord, MvPolynomial.monomial_pow, one_pow]

private lemma topTraceOnOpen_well {r₁ r₂ j₁ j₂ : ℕ}
    (h₁ : (j₁ : ℤ) = (r₁ * (n + 2) : ℕ) + (-(n + 2 : ℤ)))
    (h₂ : (j₂ : ℤ) = (r₂ * (n + 2) : ℕ) + (-(n + 2 : ℤ)))
    {p₁ p₂ : SymmetricAlgebra k (Fin (n + 2) → k)}
    (hp₁ : p₁ ∈ projGrading k n j₁) (hp₂ : p₂ ∈ projGrading k n j₂)
    (heq : Proj.twistingSheaf.const h₁ p₁ (prodCoord k n ^ r₁) hp₁
        (by simpa [mul_comm] using SetLike.pow_mem_graded r₁ (prodCoord_mem k n))
        (Proj.basicOpen (projGrading k n) (prodCoord k n))
        (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem r₁ hmem)) =
      Proj.twistingSheaf.const h₂ p₂ (prodCoord k n ^ r₂) hp₂
        (by simpa [mul_comm] using SetLike.pow_mem_graded r₂ (prodCoord_mem k n))
        (Proj.basicOpen (projGrading k n) (prodCoord k n))
        (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem r₂ hmem))) :
    (SymmetricAlgebra.equivMvPolynomial (projBasis k n) p₁).coeff ((r₁ - 1) • onesExp n) =
      (SymmetricAlgebra.equivMvPolynomial (projBasis k n) p₂).coeff
        ((r₂ - 1) • onesExp n) := by
  let eP := SymmetricAlgebra.equivMvPolynomial (projBasis k n)
  have hr₁ : 1 ≤ r₁ := by cases r₁ with | zero => simp at h₁; omega | succ _ => omega
  have hr₂ : 1 ≤ r₂ := by cases r₂ with | zero => simp at h₂; omega | succ _ => omega
  obtain ⟨N, hN⟩ := (Proj.twistingSheaf.const_eq_const_iff
    (HomogeneousIdeal.mem_irrelevant_of_mem (projGrading k n) (Nat.succ_pos _)
      (prodCoord_mem k n)) h₁ h₂ hp₁ _ hp₂ _ _ _).mp heq
  have hNpoly := congrArg eP hN
  rw [map_zero, map_mul, map_sub, map_mul, map_mul] at hNpoly
  have hPne : eP (prodCoord k n ^ N) ≠ 0 := by
    rw [equivMvPolynomial_prodCoord_pow]
    exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hmul : eP (prodCoord k n ^ r₂) * eP p₁ = eP (prodCoord k n ^ r₁) * eP p₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hNpoly).resolve_left hPne)
  have hcoef := congrArg (fun q : MvPolynomial (Fin (n + 2)) k ↦
    q.coeff ((r₁ + r₂ - 1) • onesExp n)) hmul
  rw [equivMvPolynomial_prodCoord_pow, equivMvPolynomial_prodCoord_pow] at hcoef
  have hexp₁ : (r₁ + r₂ - 1) • onesExp n =
      r₂ • onesExp n + (r₁ - 1) • onesExp n := by rw [← add_nsmul]; congr 1; omega
  have hexp₂ : (r₁ + r₂ - 1) • onesExp n =
      r₁ • onesExp n + (r₂ - 1) • onesExp n := by rw [← add_nsmul]; congr 1; omega
  rw [hexp₁, MvPolynomial.coeff_monomial_mul, one_mul,
    ← hexp₁, hexp₂, MvPolynomial.coeff_monomial_mul, one_mul] at hcoef
  exact hcoef

private def topTraceOnOpenVal
    (s : Γ(Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ)),
      Proj.basicOpen (projGrading k n) (prodCoord k n))) : k :=
  let hEx := Proj.twistingSheaf.exists_eq_const_basicOpen (prodCoord_mem k n) (Nat.succ_pos _) s
  (SymmetricAlgebra.equivMvPolynomial (projBasis k n)
    hEx.choose_spec.choose_spec.choose_spec.choose).coeff ((hEx.choose - 1) • onesExp n)

private lemma topTraceOnOpenVal_const {r j : ℕ}
    (h : (j : ℤ) = (r * (n + 2) : ℕ) + (-(n + 2 : ℤ)))
    {p : SymmetricAlgebra k (Fin (n + 2) → k)} (hp : p ∈ projGrading k n j) :
    topTraceOnOpenVal k n
      (Proj.twistingSheaf.const h p (prodCoord k n ^ r) hp
        (by simpa [mul_comm] using SetLike.pow_mem_graded r (prodCoord_mem k n))
        (Proj.basicOpen (projGrading k n) (prodCoord k n))
        (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem r hmem))) =
      (SymmetricAlgebra.equivMvPolynomial (projBasis k n) p).coeff ((r - 1) • onesExp n) := by
  let s := Proj.twistingSheaf.const h p (prodCoord k n ^ r) hp
    (by simpa [mul_comm] using SetLike.pow_mem_graded r (prodCoord_mem k n))
    (Proj.basicOpen (projGrading k n) (prodCoord k n))
    (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem r hmem))
  let hEx := Proj.twistingSheaf.exists_eq_const_basicOpen (prodCoord_mem k n) (Nat.succ_pos _) s
  exact topTraceOnOpen_well k n hEx.choose_spec.choose_spec.choose h
    hEx.choose_spec.choose_spec.choose_spec.choose_spec.1 hp
    hEx.choose_spec.choose_spec.choose_spec.choose_spec.2.symm

private lemma topTraceOnOpenVal_add
    (s₁ s₂ : Γ(Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ)),
      Proj.basicOpen (projGrading k n) (prodCoord k n))) :
    topTraceOnOpenVal k n (s₁ + s₂) =
      topTraceOnOpenVal k n s₁ + topTraceOnOpenVal k n s₂ := by
  let Utop := Proj.basicOpen (projGrading k n) (prodCoord k n)
  obtain ⟨r₁, j₁, h₁, p₁, hp₁, hs₁⟩ :=
    Proj.twistingSheaf.exists_eq_const_basicOpen (prodCoord_mem k n) (Nat.succ_pos _) s₁
  obtain ⟨r₂, j₂, h₂, p₂, hp₂, hs₂⟩ :=
    Proj.twistingSheaf.exists_eq_const_basicOpen (prodCoord_mem k n) (Nat.succ_pos _) s₂
  have hr₁ : 1 ≤ r₁ := by cases r₁ with | zero => simp at h₁; omega | succ _ => omega
  have hr₂ : 1 ≤ r₂ := by cases r₂ with | zero => simp at h₂; omega | succ _ => omega
  let pSum := prodCoord k n ^ r₂ * p₁ + prodCoord k n ^ r₁ * p₂
  have hpowMem (r : ℕ) : prodCoord k n ^ r ∈ projGrading k n (r * (n + 2)) := by
    simpa [mul_comm] using SetLike.pow_mem_graded r (prodCoord_mem k n)
  have hpowU (r : ℕ) : Utop ≤ Proj.basicOpen (projGrading k n) (prodCoord k n ^ r) :=
    fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem r hmem)
  have hpSum : pSum ∈ projGrading k n (r₂ * (n + 2) + j₁) := by
    refine add_mem (SetLike.mul_mem_graded (hpowMem r₂) hp₁) ?_
    have hdeg : r₁ * (n + 2) + j₂ = r₂ * (n + 2) + j₁ :=
      Nat.cast_injective (R := ℤ) (by push_cast at h₁ h₂ ⊢; linarith)
    exact hdeg ▸ SetLike.mul_mem_graded (hpowMem r₁) hp₂
  have hdeg : r₁ * (n + 2) + j₂ = r₂ * (n + 2) + j₁ :=
    Nat.cast_injective (R := ℤ) (by push_cast at h₁ h₂ ⊢; linarith)
  have hsum_eq :
      s₁ + s₂ =
        Proj.twistingSheaf.const (i := (r₁ + r₂) * (n + 2)) (j := r₂ * (n + 2) + j₁)
          (by push_cast at h₁ h₂ ⊢; linarith) pSum (prodCoord k n ^ (r₁ + r₂)) hpSum
          (hpowMem (r₁ + r₂)) Utop (hpowU (r₁ + r₂)) := by
    rw [hs₁, hs₂]
    have hc₁ : Proj.twistingSheaf.const h₁ p₁ (prodCoord k n ^ r₁) hp₁ (hpowMem r₁) Utop
        (hpowU r₁) =
        Proj.twistingSheaf.const (i := (r₁ + r₂) * (n + 2)) (j := r₂ * (n + 2) + j₁)
          (by push_cast at h₁ h₂ ⊢; linarith) (prodCoord k n ^ r₂ * p₁)
          (prodCoord k n ^ (r₁ + r₂)) (SetLike.mul_mem_graded (hpowMem r₂) hp₁)
          (hpowMem (r₁ + r₂)) Utop (hpowU (r₁ + r₂)) :=
      Proj.twistingSheaf.const_ext (by rw [pow_add]; ring)
    have hc₂ : Proj.twistingSheaf.const h₂ p₂ (prodCoord k n ^ r₂) hp₂ (hpowMem r₂) Utop
        (hpowU r₂) =
        Proj.twistingSheaf.const (i := (r₁ + r₂) * (n + 2)) (j := r₂ * (n + 2) + j₁)
          (by push_cast at h₁ h₂ ⊢; linarith) (prodCoord k n ^ r₁ * p₂)
          (prodCoord k n ^ (r₁ + r₂)) (hdeg ▸ SetLike.mul_mem_graded (hpowMem r₁) hp₂)
          (hpowMem (r₁ + r₂)) Utop (hpowU (r₁ + r₂)) :=
      Proj.twistingSheaf.const_ext (by rw [pow_add]; ring)
    rw [hc₁, hc₂, Proj.twistingSheaf.const_add]
  rw [hsum_eq, hs₁, hs₂, topTraceOnOpenVal_const, topTraceOnOpenVal_const,
    topTraceOnOpenVal_const]
  dsimp only [pSum]
  rw [map_add, map_mul, map_mul,
    equivMvPolynomial_prodCoord_pow, equivMvPolynomial_prodCoord_pow]
  have hadd : ∀ (a b : MvPolynomial (Fin (n + 2)) k) (e : Fin (n + 2) →₀ ℕ),
      (a + b).coeff e = a.coeff e + b.coeff e := fun a b e ↦ by
    simp
  rw [hadd]
  have hexp₁ : (r₁ + r₂ - 1) • onesExp n =
      r₂ • onesExp n + (r₁ - 1) • onesExp n := by rw [← add_nsmul]; congr 1; omega
  have hexp₂ : (r₁ + r₂ - 1) • onesExp n =
      r₁ • onesExp n + (r₂ - 1) • onesExp n := by rw [← add_nsmul]; congr 1; omega
  rw [hexp₁, MvPolynomial.coeff_monomial_mul, one_mul,
    ← hexp₁, hexp₂, MvPolynomial.coeff_monomial_mul, one_mul]

/-- Explicit trace functional on top-open sections
`Γ(𝒪(-(n+2)), D₊(∏ x_i)) →ₗ[k] k`, sending `r / (∏ x_i)^{m+1}` to the coefficient of
`(∏ x_i)^m` in `r`. -/
def topTraceOnOpen :
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj
      (Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ)))).obj
      (op (Proj.basicOpen (projGrading k n) (prodCoord k n))) →ₗ[k] k where
  toFun := topTraceOnOpenVal k n
  map_add' s₁ s₂ := topTraceOnOpenVal_add k n s₁ s₂
  map_smul' c s := by
    let Utop := Proj.basicOpen (projGrading k n) (prodCoord k n)
    let s' : Γ(Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ)), Utop) := s
    obtain ⟨r, j, h, p, hp, hs⟩ :=
      Proj.twistingSheaf.exists_eq_const_basicOpen (prodCoord_mem k n) (Nat.succ_pos _) s'
    have hsm :
        c • s = Proj.twistingSheaf.const h (c • p) (prodCoord k n ^ r)
          (Submodule.smul_mem _ c hp)
          (by simpa [mul_comm] using SetLike.pow_mem_graded r (prodCoord_mem k n))
          Utop (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem r hmem)) := by
      have hact : (c • s : Γ(Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ)), Utop)) =
          ((Proj (projGrading k n)).presheaf.map Utop.leTop.op
            (Scheme.Modules.baseRingToGlobalSections k (Proj (projGrading k n)) c)) • s' := by
        change (((Proj (projGrading k n)).baseRingToStructurePresheaf k).app (op Utop) c) • s' = _
        rw [Scheme.baseRingToStructurePresheaf_app]
        rfl
      rw [hact, hs]
      refine Proj.twistingSheaf.ext fun (x : Utop) ↦
        Eq.trans (Proj.twistingSheaf.smul_apply _ _ x) ?_
      change ((Scheme.Modules.baseRingToGlobalSections k (Proj (projGrading k n)) c).1
        ⟨x.1, trivial⟩).val * Localization.mk p _ = Localization.mk (c • p) _
      refine Eq.trans (congrArg (· * _)
        (TauCeti.SymmetricAlgebra.val_baseRingToGlobalSections_apply (R := k)
          (M := Fin (n + 2) → k) c ⟨x.1, trivial⟩)) ?_
      rw [Localization.mk_mul, one_mul, Algebra.smul_def]
    rw [hsm, show s = s' from rfl, hs, topTraceOnOpenVal_const, topTraceOnOpenVal_const,
      RingHom.id_apply, map_smul (SymmetricAlgebra.equivMvPolynomial (projBasis k n)),
      MvPolynomial.coeff_smul]

@[simp]
lemma topTraceOnOpen_const {r j : ℕ}
    (h : (j : ℤ) = (r * (n + 2) : ℕ) + (-(n + 2 : ℤ)))
    {p : SymmetricAlgebra k (Fin (n + 2) → k)} (hp : p ∈ projGrading k n j) :
    topTraceOnOpen k n
      (Proj.twistingSheaf.const h p (prodCoord k n ^ r) hp
        (by simpa [mul_comm] using SetLike.pow_mem_graded r (prodCoord_mem k n))
        (Proj.basicOpen (projGrading k n) (prodCoord k n))
        (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem r hmem))) =
      (SymmetricAlgebra.equivMvPolynomial (projBasis k n) p).coeff ((r - 1) • onesExp n) :=
  topTraceOnOpenVal_const k n h hp

private lemma topTraceOnOpen_res_face_eq_zero (m : Fin (n + 2))
    (t : Γ(Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ)),
      Proj.basicOpen (projGrading k n) (prodCoordWithout k n m))) :
    topTraceOnOpen k n
      ((Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ))).presheaf.map
        (homOfLE (show Proj.basicOpen (projGrading k n) (prodCoord k n) ≤
            Proj.basicOpen (projGrading k n) (prodCoordWithout k n m) by
          have hfac : prodCoord k n = pCoord k n m * prodCoordWithout k n m :=
            (Finset.mul_prod_erase Finset.univ (pCoord k n) (Finset.mem_univ m)).symm
          rw [hfac, Proj.basicOpen_mul]; exact inf_le_right)).op t) = 0 := by
  obtain ⟨r, j, h, p, hp, rfl⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen
    (prodCoordWithout_mem k n m) (Nat.succ_pos n) t
  have hr : 1 ≤ r := by cases r with | zero => simp at h; omega | succ _ => omega
  have hfac : prodCoord k n = pCoord k n m * prodCoordWithout k n m :=
    (Finset.mul_prod_erase Finset.univ (pCoord k n) (Finset.mem_univ m)).symm
  have hres : (Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ))).presheaf.map
      (homOfLE (show Proj.basicOpen (projGrading k n) (prodCoord k n) ≤
          Proj.basicOpen (projGrading k n) (prodCoordWithout k n m) by
        rw [hfac, Proj.basicOpen_mul]; exact inf_le_right)).op
      (Proj.twistingSheaf.const h p (prodCoordWithout k n m ^ r) hp
        (by simpa [mul_comm] using SetLike.pow_mem_graded r (prodCoordWithout_mem k n m))
        _ (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem r hmem))) =
      Proj.twistingSheaf.const (i := r * (n + 2)) (j := r + j) (by push_cast at h ⊢; linarith)
        (pCoord k n m ^ r * p) (prodCoord k n ^ r)
        (SetLike.mul_mem_graded (by simpa using SetLike.pow_mem_graded r (pCoord_mem k n m)) hp)
        (by simpa [mul_comm] using SetLike.pow_mem_graded r (prodCoord_mem k n))
        (Proj.basicOpen (projGrading k n) (prodCoord k n))
        (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem r hmem)) := by
    refine Eq.trans (Proj.twistingSheaf.res_const h p (prodCoordWithout k n m ^ r) hp _ _ _) ?_
    exact Proj.twistingSheaf.const_ext (by rw [hfac, mul_pow]; ring)
  rw [hres, topTraceOnOpen_const, map_mul, map_pow, SymmetricAlgebra.equivMvPolynomial_ι,
    Module.Basis.constr_basis, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul',
    ite_eq_right_iff]
  intro hle
  have hm := hle m
  simp at hm; omega

private lemma topTraceOnOpen_face_eq_zero (m : Fin (n + 2)) :
    let ω := Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ))
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
      (Pi.lift fun x : Fin (n + 1) ↦
        Pi.π (fun j : Fin (n + 2) ↦ cechCover k n ((topTuple n).1 j)) (m.succAbove x)).op ≫
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
        (eqToHom (pi_topTuple_eq k n).symm).op ≫
      genericTopTraceOnOpenHom (k := k) (Proj.basicOpen (projGrading k n) (prodCoord k n)) ω
        (topTraceOnOpen k n) = 0 := by
  let ω := Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ))
  let faceMap := Pi.lift fun x : Fin (n + 1) ↦
    Pi.π (fun j : Fin (n + 2) ↦ cechCover k n ((topTuple n).1 j)) (m.succAbove x)
  let eInv := ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
    (eqToHom (pi_topTuple_eq k n).symm).op
  ext t
  let eqF := ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
    (eqToHom (pi_faceTuple_eq k n m).symm).op
  have hfac : (((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map faceMap.op ≫ eInv) =
      eqF ≫ ((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
        (homOfLE (show Proj.basicOpen (projGrading k n) (prodCoord k n) ≤
            Proj.basicOpen (projGrading k n) (prodCoordWithout k n m) by
          have hf : prodCoord k n = pCoord k n m * prodCoordWithout k n m :=
            (Finset.mul_prod_erase Finset.univ (pCoord k n) (Finset.mem_univ m)).symm
          rw [hf, Proj.basicOpen_mul]; exact inf_le_right)).op := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← op_comp, ← op_comp]
    congr 2
  change topTraceOnOpen k n ((((Scheme.Modules.sectionsBasePresheafFunctor k).obj ω).map
    faceMap.op ≫ eInv) t) = 0
  rw [hfac]
  exact topTraceOnOpen_res_face_eq_zero k n m (eqF t)

/-- Canonical trace functional `Ext^{n+1}(𝒪_{projScheme}, 𝒪(-(n+2))) →ₗ[k] k`. -/
def projTopTraceExt :
    Ext.{u} (structureModule (projScheme k n)) (pTwist k n (-(n + 2 : ℤ))) (n + 1) →ₗ[k] k :=
  genericTopTraceExt (k := k) (projScheme_eq k n) (projSchemeToSpec_heq k n) (cechCover k n)
    (isAffineOpen_inf_cechCover k n) (iSup_cechCover_eq_top k n)
    (Proj.basicOpen (projGrading k n) (prodCoord k n)) (pi_topTuple_eq k n)
    (pTwist_heq k n (-(n + 2 : ℤ))) (topTraceOnOpen k n) (topTraceOnOpen_face_eq_zero k n)

/-- Top-degree projection
`Γ(𝒪(m), D₊(∏ x_i)) →ₗ[k] Ext^{n+1}(𝒪_{projScheme}, pTwist m)`. -/
def fromTopOpenToPTwistExt (m : ℤ) :
    ((Scheme.Modules.sectionsBasePresheafFunctor k).obj
      (Proj.twistingSheaf (projGrading k n) m)).obj
      (op (Proj.basicOpen (projGrading k n) (prodCoord k n))) →ₗ[k]
        Ext.{u} (structureModule (projScheme k n)) (pTwist k n m) (n + 1) :=
  genericFromTopOpenToExt (k := k) (projScheme_eq k n) (projSchemeToSpec_heq k n) (cechCover k n)
    (isAffineOpen_inf_cechCover k n) (iSup_cechCover_eq_top k n)
    (Proj.basicOpen (projGrading k n) (prodCoord k n)) (pi_topTuple_eq k n) (pTwist_heq k n m)

lemma projTopTraceExt_comp_fromTopOpen (m : ℤ)
    (f : pTwist k n m ⟶ pTwist k n (-(n + 2 : ℤ)))
    (s : Γ(Proj.twistingSheaf (projGrading k n) m,
      Proj.basicOpen (projGrading k n) (prodCoord k n))) :
    projTopTraceExt k n ((fromTopOpenToPTwistExt k n m s).comp (Ext.mk₀ f) (add_zero (n + 1))) =
      topTraceOnOpen k n
        ((homOfEqHEq (projScheme_eq k n).symm (pTwist_heq k n m).symm
          (pTwist_heq k n (-(n + 2 : ℤ))).symm f).app
          (Proj.basicOpen (projGrading k n) (prodCoord k n)) s) :=
  genericTopTraceExt_comp_fromTopOpen (k := k) (projScheme_eq k n)
    (projSchemeToSpec_heq k n) (cechCover k n) (isAffineOpen_inf_cechCover k n)
    (iSup_cechCover_eq_top k n) (Proj.basicOpen (projGrading k n) (prodCoord k n))
    (pi_topTuple_eq k n) (pTwist_heq k n (-(n + 2 : ℤ))) (topTraceOnOpen k n)
    (topTraceOnOpen_face_eq_zero k n) (pTwist_heq k n m) f s

private lemma twistingMulHom_eq_ofGraded (m : ℤ) {d : ℕ} (h : projGrading k n d) :
    twistingMulHom k n m h = twistingMulHomOfGraded (projGrading k n) m h := by
  apply Scheme.Modules.hom_ext
  intro U
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun s ↦ ?_
  exact (twistingMulHom_app k n m h U s).trans
    (twistingMulHomOfGraded_app (projGrading k n) m h U s).symm

/-- `k`-linear map sending a homogeneous polynomial `h ∈ Sym^d` to multiplication on `pTwist`. -/
def pTwistMulHomLinear (m : ℤ) (d : ℕ) :
    projGrading k n d →ₗ[k] (pTwist k n m ⟶ pTwist k n (m + d)) where
  toFun h := homOfEqHEq (projScheme_eq k n) (pTwist_heq k n m) (pTwist_heq k n (m + d))
    (twistingMulHom k n m h)
  map_add' h₁ h₂ := by
    simp_rw [twistingMulHom_eq_ofGraded]
    exact homOfEqHEq_eq_add_of_app (projScheme_eq k n) (pTwist_heq k n m)
      (pTwist_heq k n (m + d)) _ _ _ (twistingMulHomOfGraded_add_app (projGrading k n) m h₁ h₂)
  map_smul' c h := by
    rw [RingHom.id_apply]
    have hsm : twistingMulHom k n m (c • h) =
        Scheme.Modules.globalSectionsSmul (Proj.twistingSheaf (projGrading k n) m)
          (Scheme.Modules.baseRingToGlobalSections k (Proj (projGrading k n)) c) ≫
          twistingMulHom k n m h := by
      simp_rw [twistingMulHom_eq_ofGraded]
      exact twistingMulHomOfGraded_smul (projGrading k n) m
        (fun c h ↦ TauCeti.SymmetricAlgebra.toTwistingSheaf_top_smul rfl c h) c h
    rw [hsm, homOfEqHEq_eq_smul_of_globalSectionsSmul (projScheme_eq k n)
      (projSchemeToSpec_heq k n)]

private lemma twistingMulHom_injective_of_isRegular {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (g : A) (hg : g ∈ 𝒜 1) (hreg : IsRegular g)
    (m : ℤ) {d : ℕ} (h : 𝒜 d)
    (hh : Proj.twistingSheaf.mul 𝒜 (Proj.basicOpen 𝒜 g) m d
      (Proj.twistingSheaf.chartGenerator m g hg (Proj.basicOpen 𝒜 g) le_rfl)
      (Proj.toTwistingSheaf 𝒜 rfl (Proj.basicOpen 𝒜 g) h) = 0) :
    h = 0 := by
  have hconst : Proj.twistingSheaf.mul 𝒜 (Proj.basicOpen 𝒜 g) m d
      (Proj.twistingSheaf.chartGenerator m g hg (Proj.basicOpen 𝒜 g) le_rfl)
      (Proj.toTwistingSheaf 𝒜 rfl (Proj.basicOpen 𝒜 g) h) =
      Proj.twistingSheaf.const
        (i := (-m).toNat) (j := m.toNat + d)
        (by push_cast; omega)
        (g ^ m.toNat * h.1) (g ^ (-m).toNat)
        (SetLike.mul_mem_graded (by simpa using SetLike.pow_mem_graded m.toNat hg) h.2)
        (by simpa using SetLike.pow_mem_graded (-m).toNat hg)
        (Proj.basicOpen 𝒜 g)
        (fun x hx hpow ↦ hx (x.isPrime.mem_of_pow_mem _ hpow)) := by
    refine Proj.twistingSheaf.ext fun (x : Proj.basicOpen 𝒜 g) ↦
      Eq.trans (Proj.twistingSheaf.mul_apply _ _ x) ?_
    rw [Proj.twistingSheaf.chartGenerator_apply, Proj.toTwistingSheaf_apply_apply,
      Localization.mk_mul, mul_one]
    rfl
  have h0'' := hconst.symm.trans hh
  obtain ⟨N, hN⟩ := (Proj.twistingSheaf.const_eq_zero_iff (n := m + d)
    (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos hg)
    (by push_cast; omega)
    (SetLike.mul_mem_graded (by simpa using SetLike.pow_mem_graded m.toNat hg) h.2)
    (by simpa using SetLike.pow_mem_graded (-m).toNat hg)
    (fun x hx hpow ↦ hx (x.isPrime.mem_of_pow_mem _ hpow))).mp h0''
  have hreg' := hreg.pow (N + m.toNat)
  apply Subtype.ext
  apply hreg'.left.mul_left_eq_zero_iff.mp
  rw [pow_add, mul_assoc]
  exact hN

/-- Every sheaf morphism `𝒪(m) ⟶ 𝒪(m + d)` on `ℙ^{n+1}_k` is multiplication by a
homogeneous polynomial of degree `d`. -/
lemma twistingMulHom_surjective (m : ℤ) (d : ℕ) :
    Function.Surjective (twistingMulHom k n m (d := d)) := by
  have hinj : Function.Injective (pTwistMulHomLinear k n m d) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hh' : twistingMulHom k n m h = 0 := by
      apply (homOfEqHEq_bijective (projScheme_eq k n) (pTwist_heq k n m)
        (pTwist_heq k n (m + d))).1
      rw [homOfEqHEq_zero]
      exact hh
    have h0 := congrArg (fun φ ↦ φ.app (pOpen k n 0)
      (Proj.twistingSheaf.chartGenerator m (pCoord k n 0) (pCoord_mem k n 0)
        (pOpen k n 0) le_rfl)) hh'
    have h0' : Proj.twistingSheaf.mul (projGrading k n) (pOpen k n 0) m d
        (Proj.twistingSheaf.chartGenerator m (pCoord k n 0) (pCoord_mem k n 0)
          (pOpen k n 0) le_rfl)
        (Proj.toTwistingSheaf (projGrading k n) rfl (pOpen k n 0) h) = 0 := by
      simpa [twistingMulHom_app] using h0
    exact twistingMulHom_injective_of_isRegular (projGrading k n) (pCoord k n 0)
      (pCoord_mem k n 0) (SymmetricAlgebra.isRegular_ι_basis (projBasis k n) (0 : Fin (n + 2)))
      m h h0'
  have _ : Module.Finite k (projGrading k n d) := inferInstance
  let isoL : (MonoidalCategory.tensorLeft (pTwist k n (-m))).obj (pTwist k n m) ≅
      structureModule (projScheme k n) :=
    twistTensorIso k n (-m) m ≪≫ eqToIso (congrArg (pTwist k n) (neg_add_cancel m)) ≪≫
      (unitIsoTwistingZero k n).symm
  let isoR : (MonoidalCategory.tensorLeft (pTwist k n (-m))).obj (pTwist k n (m + d)) ≅
      pTwist k n (d : ℤ) :=
    twistTensorIso k n (-m) (m + d) ≪≫ eqToIso (congrArg (pTwist k n) (by ring))
  let eH : (pTwist k n m ⟶ pTwist k n (m + d)) ≃ₗ[k] Γ(pTwist k n (d : ℤ), ⊤) :=
    ((tensorLeftHomLinearEquivScheme (k := k) (twistZeroTensorIso' k n m)
        (twistZeroTensorIso k n m) (pTwist k n m) (pTwist k n (m + d))).trans
      (homLinearEquivOfIso isoL isoR)).trans (unitHomTopLinearEquiv k (pTwist k n (d : ℤ)))
  let eSec :
      Γ(pTwist k n (d : ℤ), ⊤) ≃ₗ[k]
        Γ(Proj.twistingSheaf (projGrading k n) (d : ℤ), ⊤) :=
    sectionsLinearEquivOfEqHEq (projScheme_eq k n) (projSchemeToSpec_heq k n)
      (pTwist_heq k n (d : ℤ))
  let eG : projGrading k n d ≃ₗ[k] Γ(Proj.twistingSheaf (projGrading k n) (d : ℤ), ⊤) :=
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop d (projBasis k n)
  let eAll : projGrading k n d ≃ₗ[k] (pTwist k n m ⟶ pTwist k n (m + d)) :=
    eG.trans (eSec.symm.trans eH.symm)
  have _ : Module.Finite k (pTwist k n m ⟶ pTwist k n (m + d)) := Module.Finite.equiv eAll
  have hsurj : Function.Surjective (pTwistMulHomLinear k n m d) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eAll.finrank_eq).mp hinj
  intro f
  obtain ⟨h, hh⟩ := hsurj
    (homOfEqHEq (projScheme_eq k n) (pTwist_heq k n m) (pTwist_heq k n (m + d)) f)
  exact ⟨h, (homOfEqHEq_bijective (projScheme_eq k n) (pTwist_heq k n m)
    (pTwist_heq k n (m + d))).1 hh⟩

end ProjectiveTrace

end AlgebraicGeometry.SerreDualityProof

end
