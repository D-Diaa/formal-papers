module

public import PaperLib.AlgebraicGeometry.TangentPositivity.ProjectiveDuality
public import PaperLib.AlgebraicGeometry.TangentPositivity.SplitInjectiveComplex
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Closed-Immersion Right Adjoint `i^♭` and Split-Injective Complex Collapsing

This module constructs two foundational pieces of (under standard Lean axioms) duality theory for
closed immersions:

1. **Elementary right adjoint `upperSharp i : P.Modules ⥤ X.Modules`** for a closed immersion
   `i : X ⟶ P`:
   - `openPush i U` is the largest open subset of `P` whose preimage under `i` is `U`, namely
     `(i '' Uᶜ)ᶜ`.
   - For `G : P.Modules`, `(upperSharp i).obj G` assigns to `U : X.Opens` the sections of
     `𝓗om_P(i_* 𝒪_X, G)` over `openPush i U`, with `Γ(X, U)` acting via precomposition on
     `(i_* 𝒪_X)|_{openPush i U}` under `SheafOfModules.ihomObjEquiv`.
   - `pushforwardUpperSharpAdjunction i : Scheme.Modules.pushforward i ⊣ upperSharp i` shows that
     `upperSharp i` is additive and preserves injective objects.
   - For every open `W : P.Opens`, `upperSharpSectionsEquiv i G W` identifies
     `Γ((upperSharp i).obj G, i ⁻¹ᵁ W)` with `((i_* 𝒪_X).over W ⟶ G.over W)` naturally in `G` and
     compatibly with restriction.

2. **Split-injective-resolution collapsing lemma**:
   - Let `K : CochainComplex C ℕ` be a complex of injective objects in an abelian category `C`
     which is exact in all degrees `q ≠ r`.
   - Then `K.opcycles r` is injective, the shifted truncation `shiftTrunc K r` is an injective
     resolution of `K.homology r`, and for any additive functor `G : C ⥤ AddCommGrpCat`
     corepresented by `P : C`:
     * `H^q(G(K)) = 0` for all `q < r`;
     * `Ext^p(P, K.homology r) ≃+ H^{r + p}(G(K))` naturally in `(P, G)`.
   - Combined with `pushforwardUpperSharpAdjunction i`, for a closed immersion `i : X ⟶ P` over
     `Spec k` and an injective resolution `J` of `ωP` whose image `K = i^♭ J` is exact outside
     degree `r` with `ωX ≅ K.homology r`, we obtain `Ext^q_P(i_* E, ωP) = 0` for `q < r` and
     `Ext^{r + p}_P(i_* E, ωP) ≃ₗ[k] Ext^p_X(E, ωX)` for all `E : X.Modules`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped SchemeModulesLinear

universe u v w t

namespace AlgebraicGeometry

/-! ### 1. Open Pushforward and Closed-Immersion Right Adjoint `upperSharp` -/

section ClosedImmersionUpperSharp

variable {X P : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i]

/-- For a closed immersion `i : X ⟶ P` and an open `U : X.Opens`, `openPush i U` is the largest
open subset `(i '' Uᶜ)ᶜ` of `P` whose preimage under `i` equals `U`. -/
def openPush (U : X.Opens) : P.Opens :=
  ⟨(i.base '' (U : Set X)ᶜ)ᶜ,
    (i.isClosedEmbedding.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩

@[simp]
theorem mem_openPush_iff (U : X.Opens) (y : P) :
    y ∈ openPush i U ↔ y ∉ i.base '' (U : Set X)ᶜ :=
  Iff.rfl

@[simp]
theorem preimage_openPush (U : X.Opens) : i ⁻¹ᵁ openPush i U = U := by
  ext x
  simp only [Scheme.Hom.mem_preimage, mem_openPush_iff, Set.mem_image, Set.mem_compl_iff,
    SetLike.mem_coe, not_exists, not_and]
  constructor
  · intro h
    by_contra hx
    exact h x hx rfl
  · intro hx y hy heq
    exact hy (i.isClosedEmbedding.injective heq ▸ hx)

@[simp]
theorem le_openPush_iff (V : P.Opens) (U : X.Opens) :
    V ≤ openPush i U ↔ i ⁻¹ᵁ V ≤ U := by
  constructor
  · intro h x hx
    have hx' : x ∈ i ⁻¹ᵁ openPush i U := h hx
    rwa [preimage_openPush] at hx'
  · intro h y hy
    rintro ⟨x, hx, rfl⟩
    exact hx (h hy)

theorem openPush_mono {U V : X.Opens} (h : U ≤ V) : openPush i U ≤ openPush i V := by
  rw [le_openPush_iff, preimage_openPush]
  exact h

theorem le_openPush_preimage (W : P.Opens) : W ≤ openPush i (i ⁻¹ᵁ W) :=
  (le_openPush_iff i W (i ⁻¹ᵁ W)).mpr le_rfl

@[simp]
theorem openPush_top : openPush i ⊤ = ⊤ :=
  top_unique fun _ _ ↦ by
    simp only [mem_openPush_iff, Set.mem_image, Set.mem_compl_iff, Opens.coe_top,
      Set.mem_univ, not_true_eq_false, false_and, exists_false, not_false_eq_true]

theorem openPush_inf (U V : X.Opens) : openPush i (U ⊓ V) = openPush i U ⊓ openPush i V := by
  apply le_antisymm
  · exact le_inf (openPush_mono i inf_le_left) (openPush_mono i inf_le_right)
  · rw [le_openPush_iff]
    intro x hx
    exact ⟨(preimage_openPush i U) ▸ hx.1, (preimage_openPush i V) ▸ hx.2⟩

theorem openPush_iSup_le {ι : Type*} (U : ι → X.Opens) :
    openPush i (⨆ α, U α) ≤ (⨆ α, openPush i (U α)) ⊔ openPush i ⊥ := by
  intro y hy
  by_cases hrange : y ∈ Set.range i.base
  · obtain ⟨x, rfl⟩ := hrange
    have hx : x ∈ ⨆ α, U α := by
      rw [← preimage_openPush i (⨆ α, U α)]
      exact hy
    rw [Opens.mem_iSup] at hx
    obtain ⟨α, hα⟩ := hx
    left
    change i.base x ∈ (⨆ α, openPush i (U α))
    rw [Opens.mem_iSup]
    refine ⟨α, ?_⟩
    rintro ⟨x', hx', heq⟩
    exact hx' (i.isClosedEmbedding.injective heq ▸ hα)
  · right
    rintro ⟨x, -, rfl⟩
    exact hrange ⟨x, rfl⟩

/-- Auxiliary abbreviation for `i_* 𝒪_X`. -/
private abbrev pushUnit : P.Modules :=
  (Scheme.Modules.pushforward i).obj (𝟙_ X.Modules)

/-- Auxiliary abbreviation for `𝓗om_P(i_* 𝒪_X, G)`. -/
private abbrev ihomPushUnit (G : P.Modules) : P.Modules :=
  (ihom (pushUnit i)).obj G

/-- Typed wrapper for `SheafOfModules.over` avoiding `P.Modules` vs
`SheafOfModules P.ringCatSheaf` implicit-transparency mismatches. -/
private def overMod (M : P.Modules) (W : P.Opens) :
    SheafOfModules.{u} (P.ringCatSheaf.over W) :=
  SheafOfModules.over M W

/-- Typed wrapper for `SheafOfModules.Hom.over`. -/
private def homOver {M N : P.Modules} (φ : M ⟶ N) (W : P.Opens) :
    overMod M W ⟶ overMod N W :=
  SheafOfModules.Hom.over φ W

omit [IsClosedImmersion i] in
/-- Typed wrapper for `(pushUnit i).ihomObjEquiv G W` avoiding `P.ringCatSheaf` vs
`TauCeti.SheafOfModules.ringCatSheaf P.sheaf` implicit-transparency mismatches. -/
private def ihomEquiv (G : P.Modules) (W : P.Opens) :
    Γ(ihomPushUnit i G, W) ≃ (overMod (pushUnit i) W ⟶ overMod G W) :=
  (pushUnit i).ihomObjEquiv G W

omit [IsClosedImmersion i] in
private lemma ihomEquiv_apply_symm (G : P.Modules) (W : P.Opens)
    (φ : overMod (pushUnit i) W ⟶ overMod G W) :
    ihomEquiv i G W ((ihomEquiv i G W).symm φ) = φ :=
  (ihomEquiv i G W).apply_symm_apply φ

omit [IsClosedImmersion i] in
private lemma ihomEquiv_add (G : P.Modules) (W : P.Opens)
    (s t : Γ(ihomPushUnit i G, W)) :
    ihomEquiv i G W (s + t) = ihomEquiv i G W s + ihomEquiv i G W t := by
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  rintro ⟨⟨V, ⟨⟨⟩⟩, hVW⟩⟩
  ext m
  exact SheafOfModules.ihomObjEquiv_add_app (pushUnit i) G W s t hVW m

omit [IsClosedImmersion i] in
private lemma ihomEquiv_zero (G : P.Modules) (W : P.Opens) :
    ihomEquiv i G W 0 = 0 := by
  have h := ihomEquiv_add i G W 0 0
  rw [add_zero] at h
  exact add_left_cancel (a := ihomEquiv i G W 0) (by rw [← h, add_zero])

omit [IsClosedImmersion i] in
private lemma ihomEquiv_map_app (G : P.Modules) {W₁ W₂ : P.Opens} (g : W₂ ⟶ W₁)
    (s : Γ(ihomPushUnit i G, W₁)) {V : P.Opens} (h : V ⟶ W₂) (a : Γ(X, i ⁻¹ᵁ V)) :
    ((ihomEquiv i G W₂ ((ihomPushUnit i G).presheaf.map g.op s)).val.app
        (op (Over.mk h))) a =
      ((ihomEquiv i G W₁ s).val.app (op (Over.mk (h ≫ g)))) a :=
  SheafOfModules.ihomObjEquiv_map_app (M := pushUnit i) (N := G) s g h a

omit [IsClosedImmersion i] in
private lemma ihomEquiv_ihom_map_app {G₁ G₂ : P.Modules} (φ : G₁ ⟶ G₂) (W : P.Opens)
    (s : Γ(ihomPushUnit i G₁, W)) :
    ihomEquiv i G₂ W (((ihom (pushUnit i)).map φ).app W s) =
      ihomEquiv i G₁ W s ≫ homOver φ W :=
  SheafOfModules.ihomObjEquiv_ihom_map_app (M := pushUnit i) (N := G₁) φ W s

private lemma subsingleton_sections_bot (Y : Scheme.{u}) : Subsingleton Γ(Y, ⊥) := by
  refine ⟨fun a b ↦ ?_⟩
  let F : TopCat.Sheaf (Type u) Y :=
    ⟨Y.presheaf ⋙ CategoryTheory.forget CommRingCat,
      (Presheaf.isSheaf_iff_isSheaf_forget _ _ _).mp Y.sheaf.2⟩
  exact TopCat.Sheaf.eq_of_locally_eq' F (fun e : PEmpty.{u + 1} ↦ e.elim) ⊥
    (fun e ↦ e.elim) (by simp) a b (fun e ↦ e.elim)

omit [IsClosedImmersion i] in
private lemma subsingleton_ihomPushUnit_of_preimage_eq_bot (G : P.Modules)
    {W : P.Opens} (hW : i ⁻¹ᵁ W = ⊥) :
    Subsingleton Γ(ihomPushUnit i G, W) := by
  refine ⟨fun s₁ s₂ ↦ (ihomEquiv i G W).injective ?_⟩
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  rintro ⟨⟨V, ⟨⟨⟩⟩, hVW⟩⟩
  ext a
  have hpre : i ⁻¹ᵁ V = ⊥ :=
    le_bot_iff.mp ((Opens.map i.base).monotone hVW.le |>.trans hW.le)
  have hsub : Subsingleton Γ(X, i ⁻¹ᵁ V) := by
    rw [hpre]
    exact subsingleton_sections_bot X
  have ha : a = 0 := @Subsingleton.elim _ hsub a 0
  change ((ihomEquiv i G W s₁).val.app (op (Over.mk hVW))) a =
    ((ihomEquiv i G W s₂).val.app (op (Over.mk hVW))) a
  rw [ha, map_zero, map_zero]

private lemma bijective_ihomPushUnit_res (G : P.Modules) {W₁ W₂ : P.Opens}
    (h : W₁ ≤ W₂) (hpre : i ⁻¹ᵁ W₁ = i ⁻¹ᵁ W₂) :
    Function.Bijective ((ihomPushUnit i G).presheaf.map (homOfLE h).op) := by
  let H := ihomPushUnit i G
  let F : TopCat.Sheaf (Type u) P :=
    ⟨H.presheaf ⋙ CategoryTheory.forget AddCommGrpCat,
      (Presheaf.isSheaf_iff_isSheaf_forget _ _ _).mp H.isSheaf⟩
  let cov : Bool → P.Opens := fun b ↦ if b then W₁ else W₂ ⊓ openPush i ⊥
  have hcov_le : ∀ b : Bool, cov b ≤ W₂ := by
    intro b
    cases b with
    | true => exact h
    | false => exact inf_le_left
  have hcover : W₂ ≤ ⨆ b : Bool, cov b := by
    intro y hy
    rw [Opens.mem_iSup]
    by_cases hrange : y ∈ Set.range i.base
    · obtain ⟨x, rfl⟩ := hrange
      refine ⟨true, ?_⟩
      have hx : x ∈ i ⁻¹ᵁ W₂ := hy
      rw [← hpre] at hx
      exact hx
    · refine ⟨false, hy, ?_⟩
      rintro ⟨x, -, rfl⟩
      exact hrange ⟨x, rfl⟩
  have hbot_false : i ⁻¹ᵁ cov false = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    have hx' : x ∈ i ⁻¹ᵁ openPush i ⊥ := hx.2
    rwa [preimage_openPush] at hx'
  have hsub_false : Subsingleton Γ(H, cov false) :=
    subsingleton_ihomPushUnit_of_preimage_eq_bot i G hbot_false
  constructor
  · intro s₁ s₂ hs
    refine TopCat.Sheaf.eq_of_locally_eq' F cov W₂ (fun b ↦ homOfLE (hcov_le b)) hcover s₁ s₂ ?_
    intro b
    cases b with
    | true => exact hs
    | false => exact @Subsingleton.elim _ hsub_false _ _
  · intro t
    let sf : ∀ b : Bool, ToType (F.1.obj (op (cov b))) := fun b ↦
      match b with
      | true => t
      | false => (0 : Γ(H, cov false))
    have hcompat : ∀ b₁ b₂ : Bool,
        F.1.map (homOfLE (inf_le_left : cov b₁ ⊓ cov b₂ ≤ cov b₁)).op (sf b₁) =
        F.1.map (homOfLE (inf_le_right : cov b₁ ⊓ cov b₂ ≤ cov b₂)).op (sf b₂) := by
      intro b₁ b₂
      cases b₁ <;> cases b₂
      · rfl
      · have hpre_inf : i ⁻¹ᵁ (cov false ⊓ cov true) = ⊥ :=
          le_bot_iff.mp (((Opens.map i.base).monotone inf_le_left).trans hbot_false.le)
        exact @Subsingleton.elim _ (subsingleton_ihomPushUnit_of_preimage_eq_bot i G hpre_inf) _ _
      · have hpre_inf : i ⁻¹ᵁ (cov true ⊓ cov false) = ⊥ :=
          le_bot_iff.mp (((Opens.map i.base).monotone inf_le_right).trans hbot_false.le)
        exact @Subsingleton.elim _ (subsingleton_ihomPushUnit_of_preimage_eq_bot i G hpre_inf) _ _
      · rfl
    obtain ⟨gl, hgl, -⟩ :=
      TopCat.Sheaf.existsUnique_gluing' F cov W₂ (fun b ↦ homOfLE (hcov_le b)) hcover sf hcompat
    exact ⟨gl, hgl true⟩

/-- Multiplication by `r ∈ Γ(X, U)` as an endomorphism of `(i_* 𝒪_X)|_{openPush i U}`. -/
private def pushUnitMul (U : X.Opens) (r : Γ(X, U)) :
    overMod (pushUnit i) (openPush i U) ⟶ overMod (pushUnit i) (openPush i U) :=
  ⟨{ app := fun V ↦
      have hV : i ⁻¹ᵁ V.unop.left ≤ U := (le_openPush_iff i V.unop.left U).mp V.unop.hom.le
      let M := (overMod (pushUnit i) (openPush i U)).val.obj V
      ModuleCat.ofHom (X := M) (Y := M)
        { toFun := fun a ↦
            let a' : Γ(X, i ⁻¹ᵁ V.unop.left) := a
            ((X.presheaf.map (homOfLE hV).op r * a' : Γ(X, i ⁻¹ᵁ V.unop.left)) : M)
          map_add' := fun a b ↦
            let a' : Γ(X, i ⁻¹ᵁ V.unop.left) := a
            let b' : Γ(X, i ⁻¹ᵁ V.unop.left) := b
            mul_add (X.presheaf.map (homOfLE hV).op r) a' b'
          map_smul' := fun c a ↦ by
            dsimp only [RingHom.id_apply]
            let a' : Γ(X, i ⁻¹ᵁ V.unop.left) := a
            change X.presheaf.map (homOfLE hV).op r * (i.app V.unop.left c * a') =
              i.app V.unop.left c * (X.presheaf.map (homOfLE hV).op r * a')
            ring }
     naturality := fun {V₁ V₂} f ↦ by
       have h₁ : i ⁻¹ᵁ V₁.unop.left ≤ U :=
         (le_openPush_iff i V₁.unop.left U).mp V₁.unop.hom.le
       have h₂ : i ⁻¹ᵁ V₂.unop.left ≤ U :=
         (le_openPush_iff i V₂.unop.left U).mp V₂.unop.hom.le
       refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
       let a' : Γ(X, i ⁻¹ᵁ V₁.unop.left) := a
       change X.presheaf.map (homOfLE h₂).op r *
           X.presheaf.map ((Opens.map i.base).map f.unop.left).op a' =
         X.presheaf.map ((Opens.map i.base).map f.unop.left).op
           (X.presheaf.map (homOfLE h₁).op r * a')
       rw [map_mul, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← CategoryTheory.Functor.map_comp]
       rfl }⟩

/-- Wrapped sections of `𝓗om_P(i_* 𝒪_X, G)` over `openPush i U`, carrying the `Γ(X, U)`-module
structure induced by `pushUnitMul`. -/
private structure UpperSharpSec (G : P.Modules) (U : X.Opens) where
  val : Γ(ihomPushUnit i G, openPush i U)

private lemma upperSharpSec_ext {G : P.Modules} {U : X.Opens} {s t : UpperSharpSec i G U}
    (h : s.val = t.val) : s = t := by
  cases s; cases t; congr

private instance upperSharpAddCommGroup (G : P.Modules) (U : X.Opens) :
    AddCommGroup (UpperSharpSec i G U) where
  add s t := ⟨s.val + t.val⟩
  zero := ⟨0⟩
  neg s := ⟨-s.val⟩
  nsmul n s := ⟨n • s.val⟩
  zsmul z s := ⟨z • s.val⟩
  add_assoc a b c := upperSharpSec_ext i (add_assoc a.val b.val c.val)
  zero_add a := upperSharpSec_ext i (zero_add a.val)
  add_zero a := upperSharpSec_ext i (add_zero a.val)
  add_comm a b := upperSharpSec_ext i (add_comm a.val b.val)
  neg_add_cancel a := upperSharpSec_ext i (neg_add_cancel a.val)
  nsmul_zero a := upperSharpSec_ext i (zero_nsmul a.val)
  nsmul_succ n a := upperSharpSec_ext i (succ_nsmul a.val n)
  zsmul_zero' a := upperSharpSec_ext i (zero_zsmul a.val)
  zsmul_succ' n a := upperSharpSec_ext i (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := upperSharpSec_ext i (by
    change (Int.negSucc n) • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])

private instance upperSharpModule (G : P.Modules) (U : X.Opens) :
    Module Γ(X, U) (UpperSharpSec i G U) where
  smul r s :=
    ⟨(ihomEquiv i G (openPush i U)).symm
      (pushUnitMul i U r ≫ ihomEquiv i G (openPush i U) s.val)⟩
  one_smul s := upperSharpSec_ext i <| by
    apply (ihomEquiv i G (openPush i U)).injective
    change ihomEquiv i G (openPush i U) ((ihomEquiv i G (openPush i U)).symm _) = _
    rw [ihomEquiv_apply_symm]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    rintro ⟨V⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
    let a' : Γ(X, i ⁻¹ᵁ V.left) := a
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    have h : (X.presheaf.map (homOfLE ((le_openPush_iff i V.left U).mp V.hom.le)).op
        (1 : Γ(X, U)) * a' : Γ(X, i ⁻¹ᵁ V.left)) = a' := by
      rw [map_one, one_mul]
    exact congrArg ((ihomEquiv i G (openPush i U) s.val).val.app (op V)) h
  mul_smul r₁ r₂ s := upperSharpSec_ext i <| by
    apply (ihomEquiv i G (openPush i U)).injective
    change ihomEquiv i G (openPush i U) ((ihomEquiv i G (openPush i U)).symm _) =
      ihomEquiv i G (openPush i U) ((ihomEquiv i G (openPush i U)).symm
        (pushUnitMul i U r₁ ≫ ihomEquiv i G (openPush i U)
          ((ihomEquiv i G (openPush i U)).symm _)))
    rw [ihomEquiv_apply_symm, ihomEquiv_apply_symm, ihomEquiv_apply_symm]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    rintro ⟨V⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
    let a' : Γ(X, i ⁻¹ᵁ V.left) := a
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    have h : (X.presheaf.map (homOfLE ((le_openPush_iff i V.left U).mp V.hom.le)).op
        (r₁ * r₂) * a' : Γ(X, i ⁻¹ᵁ V.left)) =
        X.presheaf.map (homOfLE ((le_openPush_iff i V.left U).mp V.hom.le)).op r₂ *
          (X.presheaf.map (homOfLE ((le_openPush_iff i V.left U).mp V.hom.le)).op r₁ * a') := by
      rw [map_mul, mul_comm (X.presheaf.map _ r₁), mul_assoc]
    exact congrArg ((ihomEquiv i G (openPush i U) s.val).val.app (op V)) h
  smul_zero r := upperSharpSec_ext i <| by
    apply (ihomEquiv i G (openPush i U)).injective
    change ihomEquiv i G (openPush i U) ((ihomEquiv i G (openPush i U)).symm
        (pushUnitMul i U r ≫ ihomEquiv i G (openPush i U) 0)) =
      ihomEquiv i G (openPush i U) 0
    rw [ihomEquiv_apply_symm, ihomEquiv_zero, Limits.comp_zero]
  smul_add r s t := upperSharpSec_ext i <| by
    apply (ihomEquiv i G (openPush i U)).injective
    change ihomEquiv i G (openPush i U) ((ihomEquiv i G (openPush i U)).symm
        (pushUnitMul i U r ≫ ihomEquiv i G (openPush i U) (s.val + t.val))) =
      ihomEquiv i G (openPush i U)
        ((ihomEquiv i G (openPush i U)).symm _ + (ihomEquiv i G (openPush i U)).symm _)
    rw [ihomEquiv_apply_symm, ihomEquiv_add, ihomEquiv_add, ihomEquiv_apply_symm,
      ihomEquiv_apply_symm, Preadditive.comp_add]
  add_smul r₁ r₂ s := upperSharpSec_ext i <| by
    apply (ihomEquiv i G (openPush i U)).injective
    change ihomEquiv i G (openPush i U) ((ihomEquiv i G (openPush i U)).symm _) =
      ihomEquiv i G (openPush i U)
        ((ihomEquiv i G (openPush i U)).symm _ + (ihomEquiv i G (openPush i U)).symm _)
    rw [ihomEquiv_apply_symm, ihomEquiv_add, ihomEquiv_apply_symm, ihomEquiv_apply_symm]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    rintro ⟨V⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
    let a' : Γ(X, i ⁻¹ᵁ V.left) := a
    simp only [SheafOfModules.add_val, SheafOfModules.comp_val, PresheafOfModules.add_app,
      PresheafOfModules.comp_app, ModuleCat.hom_add, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply]
    let φ := (ihomEquiv i G (openPush i U) s.val).val.app (op V)
    have h : (X.presheaf.map (homOfLE ((le_openPush_iff i V.left U).mp V.hom.le)).op
        (r₁ + r₂) * a' : Γ(X, i ⁻¹ᵁ V.left)) =
        X.presheaf.map (homOfLE ((le_openPush_iff i V.left U).mp V.hom.le)).op r₁ * a' +
          X.presheaf.map (homOfLE ((le_openPush_iff i V.left U).mp V.hom.le)).op r₂ * a' := by
      rw [map_add, add_mul]
    exact (congrArg φ h).trans (φ.hom.map_add _ _)
  zero_smul s := upperSharpSec_ext i <| by
    apply (ihomEquiv i G (openPush i U)).injective
    change ihomEquiv i G (openPush i U) ((ihomEquiv i G (openPush i U)).symm _) =
      ihomEquiv i G (openPush i U) 0
    rw [ihomEquiv_apply_symm, ihomEquiv_zero]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    rintro ⟨V⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
    let a' : Γ(X, i ⁻¹ᵁ V.left) := a
    have h0 : (0 : overMod (pushUnit i) (openPush i U) ⟶ overMod G (openPush i U)).val = 0 :=
      (SheafOfModules.forget _).map_zero _ _
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply, h0, PresheafOfModules.zero_app, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    have h : (X.presheaf.map (homOfLE ((le_openPush_iff i V.left U).mp V.hom.le)).op
        (0 : Γ(X, U)) * a' : Γ(X, i ⁻¹ᵁ V.left)) = 0 := by
      rw [map_zero, zero_mul]
    exact (congrArg ((ihomEquiv i G (openPush i U) s.val).val.app (op V)) h).trans (map_zero _)

private lemma upperSharpPresheaf_map_smul (G : P.Modules) {U V : X.Opens} (f : V ⟶ U)
    (r : Γ(X, U)) (s : UpperSharpSec i G U) :
    (⟨(ihomPushUnit i G).presheaf.map (homOfLE (openPush_mono i f.le)).op (r • s).val⟩ :
        UpperSharpSec i G V) =
      X.presheaf.map f.op r •
        (⟨(ihomPushUnit i G).presheaf.map (homOfLE (openPush_mono i f.le)).op s.val⟩ :
          UpperSharpSec i G V) := by
  apply upperSharpSec_ext i
  apply (ihomEquiv i G (openPush i V)).injective
  change ihomEquiv i G (openPush i V)
      ((ihomPushUnit i G).presheaf.map (homOfLE (openPush_mono i f.le)).op
        ((ihomEquiv i G (openPush i U)).symm _)) =
    ihomEquiv i G (openPush i V) ((ihomEquiv i G (openPush i V)).symm _)
  rw [ihomEquiv_apply_symm]
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  rintro ⟨⟨W, ⟨⟨⟩⟩, hWV⟩⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  let a' : Γ(X, i ⁻¹ᵁ W) := a
  have hWU : W ≤ openPush i U := hWV.le.trans (openPush_mono i f.le)
  rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  have hL : ((ihomEquiv i G (openPush i V)
      ((ihomPushUnit i G).presheaf.map (homOfLE (openPush_mono i f.le)).op
        ((ihomEquiv i G (openPush i U)).symm
          (pushUnitMul i U r ≫ ihomEquiv i G (openPush i U) s.val)))).val.app
      (op (Over.mk hWV))) a' =
      ((ihomEquiv i G (openPush i U) s.val).val.app
        (op (Over.mk (hWV ≫ homOfLE (openPush_mono i f.le)))))
        (X.presheaf.map (homOfLE ((le_openPush_iff i W U).mp hWU)).op r * a') := by
    rw [ihomEquiv_map_app, ihomEquiv_apply_symm, SheafOfModules.comp_val,
      PresheafOfModules.comp_app]
    let a'' : (overMod (pushUnit i) (openPush i U)).val.obj
        (op (Over.mk (hWV ≫ homOfLE (openPush_mono i f.le)))) := a'
    exact ModuleCat.comp_apply _ _ a''
  have hR : ((ihomEquiv i G (openPush i V)
      ((ihomPushUnit i G).presheaf.map (homOfLE (openPush_mono i f.le)).op s.val)).val.app
      (op (Over.mk hWV)))
      (X.presheaf.map (homOfLE ((le_openPush_iff i W V).mp hWV.le)).op
        (X.presheaf.map f.op r) * a') =
      ((ihomEquiv i G (openPush i U) s.val).val.app
        (op (Over.mk (hWV ≫ homOfLE (openPush_mono i f.le)))))
        (X.presheaf.map (homOfLE ((le_openPush_iff i W V).mp hWV.le)).op
          (X.presheaf.map f.op r) * a') :=
    ihomEquiv_map_app i G (homOfLE (openPush_mono i f.le)) s.val hWV _
  have hmul : (X.presheaf.map (homOfLE ((le_openPush_iff i W U).mp hWU)).op r * a' :
      Γ(X, i ⁻¹ᵁ W)) =
      X.presheaf.map (homOfLE ((le_openPush_iff i W V).mp hWV.le)).op
        (X.presheaf.map f.op r) * a' := by
    congr 1
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  exact hL.trans ((congrArg _ hmul).trans hR.symm)

private def upperSharpAbPresheaf (G : P.Modules) : X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (UpperSharpSec i G U.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s ↦
        ⟨(ihomPushUnit i G).presheaf.map (homOfLE (openPush_mono i f.unop.le)).op s.val⟩
      map_zero' := upperSharpSec_ext i (map_zero _)
      map_add' := fun s t ↦ upperSharpSec_ext i (map_add _ s.val t.val) }
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦ upperSharpSec_ext i <|
    ConcreteCategory.congr_hom ((ihomPushUnit i G).presheaf.map_id _) s.val
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦ upperSharpSec_ext i <|
    ConcreteCategory.congr_hom ((ihomPushUnit i G).presheaf.map_comp
      (homOfLE (openPush_mono i f.unop.le)).op (homOfLE (openPush_mono i g.unop.le)).op) s.val

/-- Presheaf of `𝒪_X`-modules underlying `(upperSharp i).obj G`. -/
private def upperSharpPresheaf (G : P.Modules) : PresheafOfModules.{u} X.ringCatSheaf.obj :=
  @PresheafOfModules.ofPresheaf _ _ X.ringCatSheaf.obj (upperSharpAbPresheaf i G)
    (fun U ↦ upperSharpModule i G U.unop)
    (fun _ _ f r s ↦ upperSharpPresheaf_map_smul i G f.unop r s)

private lemma isSheaf_upperSharpPresheaf (G : P.Modules) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (upperSharpPresheaf i G).presheaf := by
  change TopCat.Presheaf.IsSheaf (upperSharpPresheaf i G).presheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  let H := ihomPushUnit i G
  let F : TopCat.Sheaf (Type u) P :=
    ⟨H.presheaf ⋙ CategoryTheory.forget AddCommGrpCat,
      (Presheaf.isSheaf_iff_isSheaf_forget _ _ _).mp H.isSheaf⟩
  let V : Option ι → P.Opens := fun o ↦
    match o with
    | some α => openPush i (U α)
    | none => openPush i ⊥
  have hV_le : ∀ o : Option ι, V o ≤ openPush i (⨆ α, U α) := by
    intro o
    cases o with
    | some α => exact openPush_mono i (le_iSup U α)
    | none => exact openPush_mono i bot_le
  have hcover : openPush i (⨆ α, U α) ≤ ⨆ o : Option ι, V o := by
    refine (openPush_iSup_le i U).trans ?_
    refine sup_le (iSup_le fun α ↦ le_iSup V (some α)) (le_iSup V none)
  let tf : ∀ o : Option ι, ToType (F.1.obj (op (V o))) := fun o ↦
    match o with
    | some α => (sf α).val
    | none => (0 : Γ(H, openPush i ⊥))
  have htcompat : ∀ o₁ o₂ : Option ι,
      F.1.map (homOfLE (inf_le_left : V o₁ ⊓ V o₂ ≤ V o₁)).op (tf o₁) =
      F.1.map (homOfLE (inf_le_right : V o₁ ⊓ V o₂ ≤ V o₂)).op (tf o₂) := by
    intro o₁ o₂
    cases o₁ with
    | none =>
      have hpre : i ⁻¹ᵁ (V none ⊓ V o₂) = ⊥ :=
        le_bot_iff.mp (((Opens.map i.base).monotone inf_le_left).trans
          (preimage_openPush i ⊥).le)
      exact @Subsingleton.elim _ (subsingleton_ihomPushUnit_of_preimage_eq_bot i G hpre) _ _
    | some α =>
      cases o₂ with
      | none =>
        have hpre : i ⁻¹ᵁ (V (some α) ⊓ V none) = ⊥ :=
          le_bot_iff.mp (((Opens.map i.base).monotone inf_le_right).trans
            (preimage_openPush i ⊥).le)
        exact @Subsingleton.elim _ (subsingleton_ihomPushUnit_of_preimage_eq_bot i G hpre) _ _
      | some β =>
        have hinf : openPush i (U α) ⊓ openPush i (U β) ≤ openPush i (U α ⊓ U β) :=
          (openPush_inf i (U α) (U β)).ge
        have h := congrArg UpperSharpSec.val (hcompat α β)
        have h' := congrArg (H.presheaf.map (homOfLE hinf).op) h
        have h1 : H.presheaf.map (homOfLE hinf).op
            (((upperSharpPresheaf i G).presheaf.map ((U α).infLELeft (U β)).op (sf α)).val) =
            H.presheaf.map (homOfLE (inf_le_left : V (some α) ⊓ V (some β) ≤ V (some α))).op
              (sf α).val := by
          change H.presheaf.map (homOfLE hinf).op
            (H.presheaf.map (homOfLE (openPush_mono i inf_le_left)).op (sf α).val) = _
          rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
          rfl
        have h2 : H.presheaf.map (homOfLE hinf).op
            (((upperSharpPresheaf i G).presheaf.map ((U α).infLERight (U β)).op (sf β)).val) =
            H.presheaf.map (homOfLE (inf_le_right : V (some α) ⊓ V (some β) ≤ V (some β))).op
              (sf β).val := by
          change H.presheaf.map (homOfLE hinf).op
            (H.presheaf.map (homOfLE (openPush_mono i inf_le_right)).op (sf β).val) = _
          rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
          rfl
        exact h1.symm.trans (h'.trans h2)
  obtain ⟨gl, hgl, huniq⟩ :=
    TopCat.Sheaf.existsUnique_gluing' F V (openPush i (⨆ α, U α))
      (fun o ↦ homOfLE (hV_le o)) hcover tf htcompat
  refine ⟨⟨gl⟩, fun α ↦ upperSharpSec_ext i (by exact hgl (some α)),
    fun y hy ↦ upperSharpSec_ext i ?_⟩
  refine huniq y.val fun o ↦ ?_
  cases o with
  | some α => exact congrArg UpperSharpSec.val (hy α)
  | none =>
    exact @Subsingleton.elim _
      (subsingleton_ihomPushUnit_of_preimage_eq_bot i G (preimage_openPush i ⊥)) _ _

/-- The right adjoint `i^♭ : P.Modules ⥤ X.Modules` to pushforward `i_*` along a closed immersion
`i : X ⟶ P`. Over `U : X.Opens`, its sections are `Γ(𝓗om_P(i_* 𝒪_X, G), openPush i U)`. -/
def upperSharp : P.Modules ⥤ X.Modules where
  obj G := ⟨upperSharpPresheaf i G, isSheaf_upperSharpPresheaf i G⟩
  map {G₁ G₂} φ :=
    ⟨PresheafOfModules.homMk
      { app := fun U ↦ AddCommGrpCat.ofHom
          { toFun := fun s ↦ ⟨((ihom (pushUnit i)).map φ).app (openPush i U.unop) s.val⟩
            map_zero' := upperSharpSec_ext i (map_zero _)
            map_add' := fun s t ↦ upperSharpSec_ext i (map_add _ s.val t.val) }
        naturality := fun {U V} f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦
          upperSharpSec_ext i <|
            PresheafOfModules.naturality_apply ((ihom (pushUnit i)).map φ).val
              (homOfLE (openPush_mono i f.unop.le)).op s.val }
      (fun U r s ↦ upperSharpSec_ext i <| by
        let r' : Γ(X, U.unop) := r
        let s' : UpperSharpSec i G₁ U.unop := s
        apply (ihomEquiv i G₂ (openPush i U.unop)).injective
        change ihomEquiv i G₂ (openPush i U.unop)
            (((ihom (pushUnit i)).map φ).app (openPush i U.unop)
              ((ihomEquiv i G₁ (openPush i U.unop)).symm
                (pushUnitMul i U.unop r' ≫ ihomEquiv i G₁ (openPush i U.unop) s'.val))) =
          ihomEquiv i G₂ (openPush i U.unop)
            ((ihomEquiv i G₂ (openPush i U.unop)).symm
              (pushUnitMul i U.unop r' ≫
                ihomEquiv i G₂ (openPush i U.unop)
                  (((ihom (pushUnit i)).map φ).app (openPush i U.unop) s'.val)))
        rw [ihomEquiv_ihom_map_app, ihomEquiv_apply_symm, ihomEquiv_apply_symm,
          ihomEquiv_ihom_map_app, Category.assoc])⟩
  map_id G := by
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    intro U
    refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
    let s' : UpperSharpSec i G U.unop := s
    apply upperSharpSec_ext i
    change ((ihom (pushUnit i)).map (𝟙 G)).app (openPush i U.unop) s'.val = s'.val
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {G₁ G₂ G₃} φ ψ := by
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    intro U
    refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
    let s' : UpperSharpSec i G₁ U.unop := s
    apply upperSharpSec_ext i
    change ((ihom (pushUnit i)).map (φ ≫ ψ)).app (openPush i U.unop) s'.val =
      ((ihom (pushUnit i)).map ψ).app (openPush i U.unop)
        (((ihom (pushUnit i)).map φ).app (openPush i U.unop) s'.val)
    rw [CategoryTheory.Functor.map_comp]
    rfl

instance instAdditiveUpperSharp : (upperSharp i).Additive where
  map_add {G₁ G₂} φ ψ := by
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    intro U
    refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
    let s' : UpperSharpSec i G₁ U.unop := s
    apply upperSharpSec_ext i
    have hadd : (((upperSharp i).map φ + (upperSharp i).map ψ).val.app U s).val =
        (((ihom (pushUnit i)).map φ).app (openPush i U.unop) s'.val +
          ((ihom (pushUnit i)).map ψ).app (openPush i U.unop) s'.val) := rfl
    rw [hadd]
    change ((ihom (pushUnit i)).map (φ + ψ)).app (openPush i U.unop) s'.val = _
    apply (ihomEquiv i G₂ (openPush i U.unop)).injective
    rw [ihomEquiv_ihom_map_app, ihomEquiv_add, ihomEquiv_ihom_map_app, ihomEquiv_ihom_map_app]
    have hover : homOver (φ + ψ) (openPush i U.unop) =
        homOver φ (openPush i U.unop) + homOver ψ (openPush i U.unop) := by
      apply SheafOfModules.Hom.ext
      apply PresheafOfModules.hom_ext
      intro V
      rfl
    rw [hover, Preadditive.comp_add]

/-- Local morphism `(i_* 𝒪_X)|_{openPush i U} ⟶ G|_{openPush i U}` built from `α : i_* F ⟶ G` and
`x ∈ Γ(F, U)`. -/
private def adjForwardLocal {F : X.Modules} {G : P.Modules}
    (α : (Scheme.Modules.pushforward i).obj F ⟶ G) (U : X.Opens) (x : Γ(F, U)) :
    overMod (pushUnit i) (openPush i U) ⟶ overMod G (openPush i U) :=
  ⟨{ app := fun V ↦
      have hV : i ⁻¹ᵁ V.unop.left ≤ U := (le_openPush_iff i V.unop.left U).mp V.unop.hom.le
      let M₁ := (overMod (pushUnit i) (openPush i U)).val.obj V
      let M₂ := (overMod G (openPush i U)).val.obj V
      ModuleCat.ofHom (X := M₁) (Y := M₂)
        { toFun := fun a ↦
            let a' : Γ(X, i ⁻¹ᵁ V.unop.left) := a
            let z : Γ((Scheme.Modules.pushforward i).obj F, V.unop.left) :=
              a' • F.presheaf.map (homOfLE hV).op x
            α.app V.unop.left z
          map_add' := fun a b ↦ by
            let a' : Γ(X, i ⁻¹ᵁ V.unop.left) := a
            let b' : Γ(X, i ⁻¹ᵁ V.unop.left) := b
            let z₁ : Γ((Scheme.Modules.pushforward i).obj F, V.unop.left) :=
              a' • F.presheaf.map (homOfLE hV).op x
            let z₂ : Γ((Scheme.Modules.pushforward i).obj F, V.unop.left) :=
              b' • F.presheaf.map (homOfLE hV).op x
            have hz : ((a' + b') • F.presheaf.map (homOfLE hV).op x :
                Γ((Scheme.Modules.pushforward i).obj F, V.unop.left)) = z₁ + z₂ :=
              add_smul a' b' (F.presheaf.map (homOfLE hV).op x)
            change α.app V.unop.left ((a' + b') • F.presheaf.map (homOfLE hV).op x) =
              α.app V.unop.left z₁ + α.app V.unop.left z₂
            rw [hz]
            exact (α.app V.unop.left).hom.map_add z₁ z₂
          map_smul' := fun c a ↦ by
            dsimp only [RingHom.id_apply]
            let c' : Γ(P, V.unop.left) := c
            let a' : Γ(X, i ⁻¹ᵁ V.unop.left) := a
            let z : Γ((Scheme.Modules.pushforward i).obj F, V.unop.left) :=
              a' • F.presheaf.map (homOfLE hV).op x
            have hz : ((i.app V.unop.left c' * a') • F.presheaf.map (homOfLE hV).op x :
                Γ((Scheme.Modules.pushforward i).obj F, V.unop.left)) = c' • z :=
              mul_smul (i.app V.unop.left c') a' (F.presheaf.map (homOfLE hV).op x)
            change α.app V.unop.left ((i.app V.unop.left c' * a') •
                F.presheaf.map (homOfLE hV).op x) = c' • α.app V.unop.left z
            rw [hz]
            exact α.app_smul c' z }
     naturality := fun {V₁ V₂} f ↦ by
       have h₁ : i ⁻¹ᵁ V₁.unop.left ≤ U :=
         (le_openPush_iff i V₁.unop.left U).mp V₁.unop.hom.le
       have h₂ : i ⁻¹ᵁ V₂.unop.left ≤ U :=
         (le_openPush_iff i V₂.unop.left U).mp V₂.unop.hom.le
       refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
       let a' : Γ(X, i ⁻¹ᵁ V₁.unop.left) := a
       let z₁ : Γ((Scheme.Modules.pushforward i).obj F, V₁.unop.left) :=
         a' • F.presheaf.map (homOfLE h₁).op x
       let z₂ : Γ((Scheme.Modules.pushforward i).obj F, V₂.unop.left) :=
         X.presheaf.map ((Opens.map i.base).map f.unop.left).op a' •
           F.presheaf.map (homOfLE h₂).op x
       have hstep : z₂ =
           ((Scheme.Modules.pushforward i).obj F).presheaf.map f.unop.left.op z₁ := by
         change X.presheaf.map ((Opens.map i.base).map f.unop.left).op a' •
             F.presheaf.map (homOfLE h₂).op x =
           F.presheaf.map ((Opens.map i.base).map f.unop.left).op
             (a' • F.presheaf.map (homOfLE h₁).op x)
         rw [Scheme.Modules.map_smul]
         congr 1
         rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
         rfl
       have hnat : α.app V₂.unop.left
           (((Scheme.Modules.pushforward i).obj F).presheaf.map f.unop.left.op z₁) =
           G.presheaf.map f.unop.left.op (α.app V₁.unop.left z₁) :=
         PresheafOfModules.naturality_apply α.val f.unop.left.op z₁
       exact (congrArg (α.app V₂.unop.left) hstep).trans hnat }⟩

private def adjForward {F : X.Modules} {G : P.Modules}
    (α : (Scheme.Modules.pushforward i).obj F ⟶ G) :
    F ⟶ (upperSharp i).obj G :=
  ⟨{ app := fun U ↦
      let M₁ := F.val.obj U
      let M₂ := ((upperSharp i).obj G).val.obj U
      ModuleCat.ofHom (X := M₁) (Y := M₂)
        { toFun := fun x ↦
            (⟨(ihomEquiv i G (openPush i U.unop)).symm (adjForwardLocal i α U.unop x)⟩ :
              UpperSharpSec i G U.unop)
          map_add' := fun x y ↦ upperSharpSec_ext i <| by
            let x' : Γ(F, U.unop) := x
            let y' : Γ(F, U.unop) := y
            apply (ihomEquiv i G (openPush i U.unop)).injective
            change ihomEquiv i G (openPush i U.unop) ((ihomEquiv i G (openPush i U.unop)).symm _) =
              ihomEquiv i G (openPush i U.unop)
                ((ihomEquiv i G (openPush i U.unop)).symm _ +
                  (ihomEquiv i G (openPush i U.unop)).symm _)
            rw [ihomEquiv_apply_symm, ihomEquiv_add, ihomEquiv_apply_symm, ihomEquiv_apply_symm]
            apply SheafOfModules.Hom.ext
            apply PresheafOfModules.hom_ext
            rintro ⟨V⟩
            refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
            let a' : Γ(X, i ⁻¹ᵁ V.left) := a
            have hV : i ⁻¹ᵁ V.left ≤ U.unop := (le_openPush_iff i V.left U.unop).mp V.hom.le
            let z₁ : Γ((Scheme.Modules.pushforward i).obj F, V.left) :=
              a' • F.presheaf.map (homOfLE hV).op x'
            let z₂ : Γ((Scheme.Modules.pushforward i).obj F, V.left) :=
              a' • F.presheaf.map (homOfLE hV).op y'
            have hz : (a' • F.presheaf.map (homOfLE hV).op (x' + y') :
                Γ((Scheme.Modules.pushforward i).obj F, V.left)) = z₁ + z₂ := by
              change a' • F.presheaf.map (homOfLE hV).op (x' + y') =
                a' • F.presheaf.map (homOfLE hV).op x' + a' • F.presheaf.map (homOfLE hV).op y'
              rw [map_add, smul_add]
            rw [SheafOfModules.add_val, PresheafOfModules.add_app, ModuleCat.hom_add,
              LinearMap.add_apply]
            change α.app V.left (a' • F.presheaf.map (homOfLE hV).op (x' + y')) =
              α.app V.left z₁ + α.app V.left z₂
            rw [hz]
            exact (α.app V.left).hom.map_add z₁ z₂
          map_smul' := fun r x ↦ upperSharpSec_ext i <| by
            dsimp only [RingHom.id_apply]
            let r' : Γ(X, U.unop) := r
            let x' : Γ(F, U.unop) := x
            apply (ihomEquiv i G (openPush i U.unop)).injective
            change ihomEquiv i G (openPush i U.unop) ((ihomEquiv i G (openPush i U.unop)).symm _) =
              ihomEquiv i G (openPush i U.unop) ((ihomEquiv i G (openPush i U.unop)).symm
                (pushUnitMul i U.unop r' ≫ ihomEquiv i G (openPush i U.unop)
                  ((ihomEquiv i G (openPush i U.unop)).symm _)))
            rw [ihomEquiv_apply_symm, ihomEquiv_apply_symm, ihomEquiv_apply_symm]
            apply SheafOfModules.Hom.ext
            apply PresheafOfModules.hom_ext
            rintro ⟨V⟩
            refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
            let a' : Γ(X, i ⁻¹ᵁ V.left) := a
            have hV : i ⁻¹ᵁ V.left ≤ U.unop := (le_openPush_iff i V.left U.unop).mp V.hom.le
            rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
              LinearMap.comp_apply]
            have hmul : (a' • F.presheaf.map (homOfLE hV).op (r' • x') :
                Γ((Scheme.Modules.pushforward i).obj F, V.left)) =
                (X.presheaf.map (homOfLE hV).op r' * a') • F.presheaf.map (homOfLE hV).op x' := by
              rw [Scheme.Modules.map_smul, smul_smul, mul_comm]
            exact congrArg (α.app V.left) hmul }
     naturality := fun {U V} f ↦ by
       refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
       apply upperSharpSec_ext i
       apply (ihomEquiv i G (openPush i V.unop)).injective
       change ihomEquiv i G (openPush i V.unop) ((ihomEquiv i G (openPush i V.unop)).symm _) =
         ihomEquiv i G (openPush i V.unop)
           ((ihomPushUnit i G).presheaf.map (homOfLE (openPush_mono i f.unop.le)).op
             ((ihomEquiv i G (openPush i U.unop)).symm _))
       rw [ihomEquiv_apply_symm]
       apply SheafOfModules.Hom.ext
       apply PresheafOfModules.hom_ext
       rintro ⟨⟨W, ⟨⟨⟩⟩, hWV⟩⟩
       refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
       let a' : Γ(X, i ⁻¹ᵁ W) := a
       let x' : Γ(F, U.unop) := x
       have hWV' : i ⁻¹ᵁ W ≤ V.unop := (le_openPush_iff i W V.unop).mp hWV.le
       have hWU' : i ⁻¹ᵁ W ≤ U.unop := hWV'.trans f.unop.le
       change α.app W (a' • F.presheaf.map (homOfLE hWV').op (F.presheaf.map f x')) =
         ((ihomEquiv i G (openPush i V.unop)
           ((ihomPushUnit i G).presheaf.map (homOfLE (openPush_mono i f.unop.le)).op
             ((ihomEquiv i G (openPush i U.unop)).symm _))).val.app
           (op (Over.mk hWV))) a'
       rw [ihomEquiv_map_app, ihomEquiv_apply_symm]
       have hres : (a' • F.presheaf.map (homOfLE hWV').op (F.presheaf.map f x') :
           Γ((Scheme.Modules.pushforward i).obj F, W)) =
           a' • F.presheaf.map (homOfLE hWU').op x' := by
         congr 1
         rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
         rfl
       exact congrArg (α.app W) hres }⟩

private def adjBackward {F : X.Modules} {G : P.Modules}
    (β : F ⟶ (upperSharp i).obj G) :
    (Scheme.Modules.pushforward i).obj F ⟶ G :=
  ⟨{ app := fun W ↦
      let M₁ := ((Scheme.Modules.pushforward i).obj F).val.obj W
      let M₂ := G.val.obj W
      ModuleCat.ofHom (X := M₁) (Y := M₂)
        { toFun := fun x ↦
            let x' : Γ(F, i ⁻¹ᵁ W.unop) := x
            let s : UpperSharpSec i G (i ⁻¹ᵁ W.unop) := β.app (i ⁻¹ᵁ W.unop) x'
            ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop)) s.val).val.app
              (op (Over.mk (homOfLE (le_openPush_preimage i W.unop)))))
              (1 : Γ(X, i ⁻¹ᵁ W.unop))
          map_add' := fun x y ↦ by
            let x' : Γ(F, i ⁻¹ᵁ W.unop) := x
            let y' : Γ(F, i ⁻¹ᵁ W.unop) := y
            let s₁ : UpperSharpSec i G (i ⁻¹ᵁ W.unop) := β.app (i ⁻¹ᵁ W.unop) x'
            let s₂ : UpperSharpSec i G (i ⁻¹ᵁ W.unop) := β.app (i ⁻¹ᵁ W.unop) y'
            let s₁₂ : UpperSharpSec i G (i ⁻¹ᵁ W.unop) := β.app (i ⁻¹ᵁ W.unop) (x' + y')
            have hadd : s₁₂.val = s₁.val + s₂.val :=
              congrArg UpperSharpSec.val ((β.app (i ⁻¹ᵁ W.unop)).hom.map_add x' y')
            let V₀ := op (Over.mk (homOfLE (le_openPush_preimage i W.unop)))
            let oneV₀ : (overMod (pushUnit i) (openPush i (i ⁻¹ᵁ W.unop))).val.obj V₀ :=
              (1 : Γ(X, i ⁻¹ᵁ W.unop))
            change ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop)) s₁₂.val).val.app V₀) oneV₀ =
              ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop)) s₁.val).val.app V₀) oneV₀ +
              ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop)) s₂.val).val.app V₀) oneV₀
            rw [hadd, ihomEquiv_add, SheafOfModules.add_val, PresheafOfModules.add_app]
            exact (congrArg (fun f ↦ f oneV₀) (ModuleCat.hom_add
              ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop)) s₁.val).val.app V₀)
              ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop)) s₂.val).val.app V₀))).trans
              (LinearMap.add_apply _ _ oneV₀)
          map_smul' := fun c x ↦ by
            dsimp only [RingHom.id_apply]
            let c' : Γ(P, W.unop) := c
            let x' : Γ(F, i ⁻¹ᵁ W.unop) := x
            let s : UpperSharpSec i G (i ⁻¹ᵁ W.unop) := β.app (i ⁻¹ᵁ W.unop) x'
            let s' : UpperSharpSec i G (i ⁻¹ᵁ W.unop) :=
              β.app (i ⁻¹ᵁ W.unop) (i.app W.unop c' • x')
            have hsmul : s'.val =
                (ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop))).symm
                  (pushUnitMul i (i ⁻¹ᵁ W.unop) (i.app W.unop c') ≫
                    ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop)) s.val) :=
              congrArg UpperSharpSec.val (β.app_smul (i.app W.unop c') x')
            let V₀ := op (Over.mk (homOfLE (le_openPush_preimage i W.unop)))
            let cV₀ : (P.ringCatSheaf.over (openPush i (i ⁻¹ᵁ W.unop))).obj.obj V₀ := c'
            let oneV₀ : (overMod (pushUnit i) (openPush i (i ⁻¹ᵁ W.unop))).val.obj V₀ :=
              (1 : Γ(X, i ⁻¹ᵁ W.unop))
            let ψ := (ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop)) s.val).val.app V₀
            let g : Γ(G, W.unop) := ψ oneV₀
            change ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop)) s'.val).val.app V₀) oneV₀ = c' • g
            rw [hsmul, ihomEquiv_apply_symm, SheafOfModules.comp_val, PresheafOfModules.comp_app]
            have hcomp : ((pushUnitMul i (i ⁻¹ᵁ W.unop) (i.app W.unop c')).val.app V₀ ≫ ψ) oneV₀ =
                ψ (((pushUnitMul i (i ⁻¹ᵁ W.unop) (i.app W.unop c')).val.app V₀) oneV₀) :=
              ModuleCat.comp_apply _ _ oneV₀
            rw [hcomp]
            have hmul : ((pushUnitMul i (i ⁻¹ᵁ W.unop) (i.app W.unop c')).val.app V₀) oneV₀ =
                cV₀ • oneV₀ := by
              change X.presheaf.map (𝟙 _) (i.app W.unop c') * 1 = i.app W.unop c' * 1
              rw [CategoryTheory.Functor.map_id]
              rfl
            rw [hmul]
            exact ψ.hom.map_smul cV₀ oneV₀ }
     naturality := fun {W₁ W₂} f ↦ by
       refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
       let x' : Γ(F, i ⁻¹ᵁ W₁.unop) := x
       have hβnat : (β.app (i ⁻¹ᵁ W₂.unop)
           (F.presheaf.map ((Opens.map i.base).map f.unop).op x')).val =
           (ihomPushUnit i G).presheaf.map
             (homOfLE (openPush_mono i ((Opens.map i.base).monotone f.unop.le))).op
             (β.app (i ⁻¹ᵁ W₁.unop) x').val :=
         congrArg UpperSharpSec.val
           (PresheafOfModules.naturality_apply β.val ((Opens.map i.base).map f.unop).op x')
       change ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W₂.unop))
           (β.app (i ⁻¹ᵁ W₂.unop)
             (F.presheaf.map ((Opens.map i.base).map f.unop).op x')).val).val.app
           (op (Over.mk (homOfLE (le_openPush_preimage i W₂.unop)))))
           (1 : Γ(X, i ⁻¹ᵁ W₂.unop)) =
         G.presheaf.map f
           (((ihomEquiv i G (openPush i (i ⁻¹ᵁ W₁.unop))
             (β.app (i ⁻¹ᵁ W₁.unop) x').val).val.app
             (op (Over.mk (homOfLE (le_openPush_preimage i W₁.unop)))))
             (1 : Γ(X, i ⁻¹ᵁ W₁.unop)))
       rw [hβnat, ihomEquiv_map_app]
       let φ := ihomEquiv i G (openPush i (i ⁻¹ᵁ W₁.unop)) (β.app (i ⁻¹ᵁ W₁.unop) x').val
       let mor : Over.mk (homOfLE (le_openPush_preimage i W₂.unop) ≫
           homOfLE (openPush_mono i ((Opens.map i.base).monotone f.unop.le))) ⟶
           Over.mk (homOfLE (le_openPush_preimage i W₁.unop)) :=
         Over.homMk f.unop
       have h1 : ((overMod (pushUnit i) (openPush i (i ⁻¹ᵁ W₁.unop))).val.map mor.op)
           (1 : Γ(X, i ⁻¹ᵁ W₁.unop)) = (1 : Γ(X, i ⁻¹ᵁ W₂.unop)) := by
         change X.presheaf.map ((Opens.map i.base).map f.unop).op (1 : Γ(X, i ⁻¹ᵁ W₁.unop)) = 1
         exact map_one _
       have hφnat : (φ.val.app (op (Over.mk (homOfLE (le_openPush_preimage i W₂.unop) ≫
           homOfLE (openPush_mono i ((Opens.map i.base).monotone f.unop.le))))))
           (((overMod (pushUnit i) (openPush i (i ⁻¹ᵁ W₁.unop))).val.map mor.op)
             (1 : Γ(X, i ⁻¹ᵁ W₁.unop))) =
           G.presheaf.map f ((φ.val.app (op (Over.mk (homOfLE (le_openPush_preimage i W₁.unop)))))
             (1 : Γ(X, i ⁻¹ᵁ W₁.unop))) :=
         PresheafOfModules.naturality_apply φ.val mor.op (1 : Γ(X, i ⁻¹ᵁ W₁.unop))
       rw [h1] at hφnat
       exact hφnat }⟩

/-- The adjunction `i_* ⊣ i^♭` for any closed immersion `i : X ⟶ P`. -/
def pushforwardUpperSharpAdjunction :
    Scheme.Modules.pushforward i ⊣ upperSharp i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G ↦
        { toFun := adjForward i
          invFun := adjBackward i
          left_inv := fun α ↦ by
            apply SheafOfModules.Hom.ext
            apply PresheafOfModules.hom_ext
            intro W
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            let x' : Γ(F, i ⁻¹ᵁ W.unop) := x
            change ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop))
                ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W.unop))).symm
                  (adjForwardLocal i α (i ⁻¹ᵁ W.unop) x'))).val.app
                (op (Over.mk (homOfLE (le_openPush_preimage i W.unop)))))
                (1 : Γ(X, i ⁻¹ᵁ W.unop)) = α.app W.unop x'
            rw [ihomEquiv_apply_symm]
            have h1 : ((1 : Γ(X, i ⁻¹ᵁ W.unop)) • F.presheaf.map (𝟙 _) x' :
                Γ((Scheme.Modules.pushforward i).obj F, W.unop)) = x' := by
              rw [CategoryTheory.Functor.map_id]
              exact one_smul _ x'
            exact congrArg (α.app W.unop) h1
          right_inv := fun β ↦ by
            apply SheafOfModules.Hom.ext
            apply PresheafOfModules.hom_ext
            intro U
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            let x' : Γ(F, U.unop) := x
            let sU : UpperSharpSec i G U.unop := β.app U.unop x'
            apply upperSharpSec_ext i
            apply (ihomEquiv i G (openPush i U.unop)).injective
            change ihomEquiv i G (openPush i U.unop)
                ((ihomEquiv i G (openPush i U.unop)).symm _) =
              ihomEquiv i G (openPush i U.unop) sU.val
            rw [ihomEquiv_apply_symm]
            apply SheafOfModules.Hom.ext
            apply PresheafOfModules.hom_ext
            rintro ⟨⟨V, ⟨⟨⟩⟩, hVU⟩⟩
            refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
            let a' : Γ(X, i ⁻¹ᵁ V) := a
            have hpre : i ⁻¹ᵁ V ≤ U.unop := (le_openPush_iff i V U.unop).mp hVU.le
            let sV : UpperSharpSec i G (i ⁻¹ᵁ V) :=
              β.app (i ⁻¹ᵁ V) (F.presheaf.map (homOfLE hpre).op x')
            let sVa : UpperSharpSec i G (i ⁻¹ᵁ V) :=
              β.app (i ⁻¹ᵁ V) (a' • F.presheaf.map (homOfLE hpre).op x')
            let V₀ := op (Over.mk (homOfLE (le_openPush_preimage i V)))
            let oneV₀ : (overMod (pushUnit i) (openPush i (i ⁻¹ᵁ V))).val.obj V₀ :=
              (1 : Γ(X, i ⁻¹ᵁ V))
            change ((ihomEquiv i G (openPush i (i ⁻¹ᵁ V)) sVa.val).val.app V₀) oneV₀ =
              ((ihomEquiv i G (openPush i U.unop) sU.val).val.app (op (Over.mk hVU))) a'
            have hsmul : sVa.val =
                (ihomEquiv i G (openPush i (i ⁻¹ᵁ V))).symm
                  (pushUnitMul i (i ⁻¹ᵁ V) a' ≫
                    ihomEquiv i G (openPush i (i ⁻¹ᵁ V)) sV.val) :=
              congrArg UpperSharpSec.val (β.app_smul a' (F.presheaf.map (homOfLE hpre).op x'))
            have hnat : sV.val =
                (ihomPushUnit i G).presheaf.map (homOfLE (openPush_mono i hpre)).op sU.val :=
              congrArg UpperSharpSec.val
                (PresheafOfModules.naturality_apply β.val (homOfLE hpre).op x')
            rw [hsmul, ihomEquiv_apply_symm, SheafOfModules.comp_val, PresheafOfModules.comp_app]
            have hcomp :
                ((pushUnitMul i (i ⁻¹ᵁ V) a').val.app V₀ ≫
                    (ihomEquiv i G (openPush i (i ⁻¹ᵁ V)) sV.val).val.app V₀) oneV₀ =
                ((ihomEquiv i G (openPush i (i ⁻¹ᵁ V)) sV.val).val.app V₀)
                  (((pushUnitMul i (i ⁻¹ᵁ V) a').val.app V₀) oneV₀) :=
              ModuleCat.comp_apply _ _ oneV₀
            rw [hcomp]
            have ha1 : ((pushUnitMul i (i ⁻¹ᵁ V) a').val.app V₀) oneV₀ = a' := by
              change X.presheaf.map (𝟙 _) a' * 1 = a'
              rw [CategoryTheory.Functor.map_id]
              exact mul_one a'
            rw [ha1, hnat, ihomEquiv_map_app]
            rfl }
      homEquiv_naturality_left_symm := fun {F₁ F₂ G} f β ↦ by
        apply SheafOfModules.Hom.ext
        apply PresheafOfModules.hom_ext
        intro W
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        rfl
      homEquiv_naturality_right := fun {F G₁ G₂} α g ↦ by
        apply SheafOfModules.Hom.ext
        apply PresheafOfModules.hom_ext
        intro U
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        apply upperSharpSec_ext i
        apply (ihomEquiv i G₂ (openPush i U.unop)).injective
        change ihomEquiv i G₂ (openPush i U.unop)
            ((ihomEquiv i G₂ (openPush i U.unop)).symm _) =
          ihomEquiv i G₂ (openPush i U.unop)
            (((ihom (pushUnit i)).map g).app (openPush i U.unop)
              ((ihomEquiv i G₁ (openPush i U.unop)).symm _))
        rw [ihomEquiv_apply_symm, ihomEquiv_ihom_map_app, ihomEquiv_apply_symm]
        apply SheafOfModules.Hom.ext
        apply PresheafOfModules.hom_ext
        rintro ⟨V⟩
        refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
        rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
          LinearMap.comp_apply]
        rfl }

/-- `upperSharp i` preserves injective sheaves of modules because its left adjoint `i_*` is
itself a right adjoint (`i^* ⊣ i_*`) and hence preserves monomorphisms. -/
instance instPreservesInjectiveObjectsUpperSharp :
    (upperSharp i).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (pushforwardUpperSharpAdjunction i)

/-- Sections of `(upperSharp i).obj G` over `i ⁻¹ᵁ W` are naturally identified with local
morphisms `(i_* 𝒪_X)|_W ⟶ G|_W`. -/
def upperSharpSectionsEquiv (G : P.Modules) (W : P.Opens) :
    Γ((upperSharp i).obj G, i ⁻¹ᵁ W) ≃+
      (((Scheme.Modules.pushforward i).obj (𝟙_ X.Modules)).over W ⟶ G.over W) :=
  let hle : W ≤ openPush i (i ⁻¹ᵁ W) := le_openPush_preimage i W
  let hpre : i ⁻¹ᵁ W = i ⁻¹ᵁ openPush i (i ⁻¹ᵁ W) := (preimage_openPush i (i ⁻¹ᵁ W)).symm
  let eSec : Γ((upperSharp i).obj G, i ⁻¹ᵁ W) ≃+ Γ(ihomPushUnit i G, openPush i (i ⁻¹ᵁ W)) :=
    { toFun := fun s ↦ s.val
      invFun := fun s ↦ ⟨s⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eRes : Γ(ihomPushUnit i G, openPush i (i ⁻¹ᵁ W)) ≃+ Γ(ihomPushUnit i G, W) :=
    AddEquiv.ofBijective ((ihomPushUnit i G).presheaf.map (homOfLE hle).op).hom
      (bijective_ihomPushUnit_res i G hle hpre)
  let eIhom : Γ(ihomPushUnit i G, W) ≃+ (overMod (pushUnit i) W ⟶ overMod G W) :=
    { toFun := ihomEquiv i G W
      invFun := (ihomEquiv i G W).symm
      left_inv := (ihomEquiv i G W).left_inv
      right_inv := (ihomEquiv i G W).right_inv
      map_add' := ihomEquiv_add i G W }
  (eSec.trans eRes).trans eIhom

private lemma upperSharpSectionsEquiv_apply (G : P.Modules) (W : P.Opens)
    (s : Γ((upperSharp i).obj G, i ⁻¹ᵁ W)) :
    (upperSharpSectionsEquiv i G W s : overMod (pushUnit i) W ⟶ overMod G W) =
      ihomEquiv i G W
        ((ihomPushUnit i G).presheaf.map (homOfLE (le_openPush_preimage i W)).op s.val) :=
  rfl

theorem pushforwardUpperSharpAdjunction_homEquiv_symm_app {F : X.Modules} {G : P.Modules}
    (β : F ⟶ (upperSharp i).obj G) (W : P.Opens) (x : Γ(F, i ⁻¹ᵁ W)) :
    (((pushforwardUpperSharpAdjunction i).homEquiv F G).symm β).app W x =
      ((upperSharpSectionsEquiv i G W (β.app (i ⁻¹ᵁ W) x)).val.app
        (op (Over.mk (𝟙 W)))) (1 : Γ(X, i ⁻¹ᵁ W)) := by
  change ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W)) (β.app (i ⁻¹ᵁ W) x).val).val.app
      (op (Over.mk (homOfLE (le_openPush_preimage i W))))) (1 : Γ(X, i ⁻¹ᵁ W)) =
    ((ihomEquiv i G W
      ((ihomPushUnit i G).presheaf.map (homOfLE (le_openPush_preimage i W)).op
        (β.app (i ⁻¹ᵁ W) x).val)).val.app (op (Over.mk (𝟙 W)))) (1 : Γ(X, i ⁻¹ᵁ W))
  rw [ihomEquiv_map_app, Category.id_comp]

@[simp]
theorem upperSharpSectionsEquiv_naturality {G₁ G₂ : P.Modules} (φ : G₁ ⟶ G₂) (W : P.Opens)
    (s : Γ((upperSharp i).obj G₁, i ⁻¹ᵁ W)) :
    upperSharpSectionsEquiv i G₂ W (((upperSharp i).map φ).app (i ⁻¹ᵁ W) s) =
      upperSharpSectionsEquiv i G₁ W s ≫ φ.over W := by
  let s' : UpperSharpSec i G₁ (i ⁻¹ᵁ W) := s
  change ihomEquiv i G₂ W
      ((ihomPushUnit i G₂).presheaf.map (homOfLE (le_openPush_preimage i W)).op
        (((ihom (pushUnit i)).map φ).app (openPush i (i ⁻¹ᵁ W)) s'.val)) =
    ihomEquiv i G₁ W
      ((ihomPushUnit i G₁).presheaf.map (homOfLE (le_openPush_preimage i W)).op s'.val) ≫
      homOver φ W
  have hnat : ((ihomPushUnit i G₂).presheaf.map (homOfLE (le_openPush_preimage i W)).op)
      ((((ihom (pushUnit i)).map φ).app (openPush i (i ⁻¹ᵁ W))) s'.val) =
      (((ihom (pushUnit i)).map φ).app W)
        ((ihomPushUnit i G₁).presheaf.map (homOfLE (le_openPush_preimage i W)).op s'.val) :=
    (PresheafOfModules.naturality_apply ((ihom (pushUnit i)).map φ).val
      (homOfLE (le_openPush_preimage i W)).op s'.val).symm
  rw [hnat, ihomEquiv_ihom_map_app]

theorem upperSharpSectionsEquiv_res_app (G : P.Modules) {W₁ W₂ : P.Opens} (h : W₁ ≤ W₂)
    (s : Γ((upperSharp i).obj G, i ⁻¹ᵁ W₂)) {V : P.Opens} (hV : V ≤ W₁)
    (a : Γ(X, i ⁻¹ᵁ V)) :
    ((upperSharpSectionsEquiv i G W₁
        (((upperSharp i).obj G).presheaf.map ((Opens.map i.base).map (homOfLE h)).op s)).val.app
        (op (Over.mk (homOfLE hV)))) a =
      ((upperSharpSectionsEquiv i G W₂ s).val.app
        (op (Over.mk (homOfLE (hV.trans h))))) a := by
  let s' : UpperSharpSec i G (i ⁻¹ᵁ W₂) := s
  change ((ihomEquiv i G W₁
      ((ihomPushUnit i G).presheaf.map (homOfLE (le_openPush_preimage i W₁)).op
        ((ihomPushUnit i G).presheaf.map
          (homOfLE (openPush_mono i ((Opens.map i.base).monotone h))).op s'.val))).val.app
      (op (Over.mk (homOfLE hV)))) a =
    ((ihomEquiv i G W₂
      ((ihomPushUnit i G).presheaf.map (homOfLE (le_openPush_preimage i W₂)).op s'.val)).val.app
      (op (Over.mk (homOfLE (hV.trans h))))) a
  rw [ihomEquiv_map_app, ihomEquiv_map_app, ihomEquiv_map_app]
  rfl

/-- Evaluation at the top open `W` of `upperSharpSectionsEquiv` turns the `Γ(X, i ⁻¹ᵁ W)`-action
on `(upperSharp i).obj G` into pre-multiplication in `Γ(X, i ⁻¹ᵁ W)`. -/
theorem upperSharpSectionsEquiv_smul_app (G : P.Modules) (W : P.Opens)
    (b c : Γ(X, i ⁻¹ᵁ W)) (s : Γ((upperSharp i).obj G, i ⁻¹ᵁ W)) :
    ((upperSharpSectionsEquiv i G W (b • s)).val.app (op (Over.mk (𝟙 W)))) c =
      ((upperSharpSectionsEquiv i G W s).val.app (op (Over.mk (𝟙 W)))) (b * c) := by
  let s' : UpperSharpSec i G (i ⁻¹ᵁ W) := s
  let W₀ := op (Over.mk (homOfLE (le_openPush_preimage i W)))
  let c' : (overMod (pushUnit i) (openPush i (i ⁻¹ᵁ W))).val.obj W₀ := c
  change ((ihomEquiv i G W
      ((ihomPushUnit i G).presheaf.map (homOfLE (le_openPush_preimage i W)).op
        ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W))).symm
          (pushUnitMul i (i ⁻¹ᵁ W) b ≫
            ihomEquiv i G (openPush i (i ⁻¹ᵁ W)) s'.val)))).val.app
      (op (Over.mk (𝟙 W)))) c =
    ((ihomEquiv i G W
      ((ihomPushUnit i G).presheaf.map (homOfLE (le_openPush_preimage i W)).op s'.val)).val.app
      (op (Over.mk (𝟙 W)))) (b * c)
  rw [ihomEquiv_map_app, ihomEquiv_apply_symm, SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ihomEquiv_map_app]
  have hcomp : ((pushUnitMul i (i ⁻¹ᵁ W) b).val.app W₀ ≫
        (ihomEquiv i G (openPush i (i ⁻¹ᵁ W)) s'.val).val.app W₀) c' =
      ((ihomEquiv i G (openPush i (i ⁻¹ᵁ W)) s'.val).val.app W₀)
        (((pushUnitMul i (i ⁻¹ᵁ W) b).val.app W₀) c') :=
    ModuleCat.comp_apply _ _ c'
  refine hcomp.trans ?_
  have hbc : ((pushUnitMul i (i ⁻¹ᵁ W) b).val.app W₀) c' = b * c := by
    change X.presheaf.map (𝟙 _) b * c = b * c
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact congrArg _ hbc

omit [IsClosedImmersion i] in
/-- `pushforward i` is `R`-linear when `i` is a morphism over `Spec R`. -/
theorem pushforward_map_smul_id (R : Type u) [CommRing R]
    [Scheme.Over X (Spec (.of R))] [Scheme.Over P (Spec (.of R))] [i.IsOver (Spec (.of R))]
    (F : X.Modules) (r : R) :
    (Scheme.Modules.pushforward i).map (r • 𝟙 F) =
      r • 𝟙 ((Scheme.Modules.pushforward i).obj F) := by
  rw [modulesLinear_smul_id, modulesLinear_smul_id]
  have htop : i.appTop (Scheme.Modules.baseRingToGlobalSections R P r) =
      Scheme.Modules.baseRingToGlobalSections R X r := by
    rw [Scheme.Modules.baseRingToGlobalSections_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
    have hcomp := congrArg (fun f : X ⟶ Spec (.of R) ↦ f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
      (comp_over i (Spec (.of R)))
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hcomp
    exact hcomp
  rw [← htop, Scheme.Modules.pushforward_map_globalSectionsSmul]

/-- `R`-linearity of the `pushforward i ⊣ upperSharp i` adjunction equivalence. -/
theorem pushforwardUpperSharpAdjunction_homEquiv_smul (R : Type u) [CommRing R]
    [Scheme.Over X (Spec (.of R))] [Scheme.Over P (Spec (.of R))] [i.IsOver (Spec (.of R))]
    {F : X.Modules} {G : P.Modules} (r : R)
    (α : (Scheme.Modules.pushforward i).obj F ⟶ G) :
    (pushforwardUpperSharpAdjunction i).homEquiv F G (r • α) =
      r • (pushforwardUpperSharpAdjunction i).homEquiv F G α := by
  have h1 : r • α = (Scheme.Modules.pushforward i).map (r • 𝟙 F) ≫ α := by
    rw [pushforward_map_smul_id i R F r, Linear.smul_comp, Category.id_comp]
  rw [h1, (pushforwardUpperSharpAdjunction i).homEquiv_naturality_left,
    Linear.smul_comp, Category.id_comp]

private def adjAddEquiv (F : X.Modules) (G : P.Modules) :
    ((Scheme.Modules.pushforward i).obj F ⟶ G) ≃+ (F ⟶ (upperSharp i).obj G) where
  toFun := (pushforwardUpperSharpAdjunction i).homEquiv F G
  invFun := ((pushforwardUpperSharpAdjunction i).homEquiv F G).symm
  left_inv := ((pushforwardUpperSharpAdjunction i).homEquiv F G).left_inv
  right_inv := ((pushforwardUpperSharpAdjunction i).homEquiv F G).right_inv
  map_add' f g := by
    have h_eq (α : (Scheme.Modules.pushforward i).obj F ⟶ G) :
        (pushforwardUpperSharpAdjunction i).homEquiv F G α = adjForward i α := by
      dsimp only [pushforwardUpperSharpAdjunction]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    rw [h_eq (f + g), h_eq f, h_eq g]
    refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
    ext x
    rw [Scheme.Modules.Hom.add_app, AddCommGrpCat.hom_add, AddMonoidHom.add_apply]
    apply upperSharpSec_ext i
    apply (ihomEquiv i G (openPush i U)).injective
    change ihomEquiv i G (openPush i U)
        ((ihomEquiv i G (openPush i U)).symm (adjForwardLocal i (f + g) U x)) =
      ihomEquiv i G (openPush i U)
        ((ihomEquiv i G (openPush i U)).symm (adjForwardLocal i f U x) +
          (ihomEquiv i G (openPush i U)).symm (adjForwardLocal i g U x))
    rw [ihomEquiv_apply_symm, ihomEquiv_add, ihomEquiv_apply_symm, ihomEquiv_apply_symm]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    rintro ⟨V⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
    rw [SheafOfModules.add_val, PresheafOfModules.add_app, ModuleCat.hom_add, LinearMap.add_apply]
    let a' : Γ(X, i ⁻¹ᵁ V.left) := a
    have hV : i ⁻¹ᵁ V.left ≤ U := (le_openPush_iff i V.left U).mp V.hom.le
    let z : Γ((Scheme.Modules.pushforward i).obj F, V.left) :=
      a' • F.presheaf.map (homOfLE hV).op x
    change (f + g).app V.left z = f.app V.left z + g.app V.left z
    rw [Scheme.Modules.Hom.add_app]; rfl

end ClosedImmersionUpperSharp

/-! ### 2. Closed-Immersion `Ext`-Shift Equivalence over `Spec k` -/

section ClosedImmersionExtShift

variable (k : Type u) [Field k]
variable {X P : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over P (Spec (.of k))]
  (i : X ⟶ P) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]

/-- Under a closed immersion `i : X ⟶ P` over `Spec k`, if an injective resolution `J` of `ωP`
maps via `i^♭` to a complex `K` exact outside degree `r`, then `Ext^q_P(i_* E, ωP) = 0` for
all `q < r`. -/
theorem subsingleton_ext_pushforward_of_lt {ωP : P.Modules}
    (J : CochainComplex P.Modules ℕ) (ι : ωP ⟶ J.X 0) [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact) (hJ : ∀ j, J.ExactAt (j + 1))
    (hJInj : ∀ j, Injective (J.X j))
    (r : ℕ) (hKEx : ∀ q, q ≠ r → (((upperSharp i).mapHomologicalComplex _).obj J).ExactAt q)
    (E : X.Modules) (q : ℕ) (hq : q < r) :
    Subsingleton (Abelian.Ext ((Scheme.Modules.pushforward i).obj E) ωP q) := by
  let K := ((upperSharp i).mapHomologicalComplex _).obj J
  have hKInj : ∀ j, Injective (K.X j) := fun j ↦
    (upperSharp i).injective_obj_of_injective (hJInj j)
  let G_P : P.Modules ⥤ AddCommGrpCat.{u} :=
    preadditiveCoyoneda.obj (op ((Scheme.Modules.pushforward i).obj E))
  let R_P : (G_P ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy
      ((Scheme.Modules.pushforward i).obj E) :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ ↦ rfl }
  let G_X : X.Modules ⥤ AddCommGrpCat.{u} := preadditiveCoyoneda.obj (op E)
  let eG : G_P ≅ upperSharp i ⋙ G_X :=
    NatIso.ofComponents (fun G ↦ (adjAddEquiv i E G).toAddCommGrpIso)
      (fun {G₁ G₂} φ ↦ by
        ext α
        exact (pushforwardUpperSharpAdjunction i).homEquiv_naturality_right α φ)
  have hP : ∀ j m, Subsingleton
      (Abelian.Ext ((Scheme.Modules.pushforward i).obj E) (J.X j) (m + 1)) := fun _ m ↦
    Abelian.Ext.subsingleton_of_injective _ _ m
  let e1 : Abelian.Ext ((Scheme.Modules.pushforward i).obj E) ωP q ≃+
      ((G_P.mapHomologicalComplex _).obj J).homology q :=
    CochainComplex.extAddEquivHomologyOfResolution ι hι hι' hJ hP G_P R_P q
  let eC : (G_P.mapHomologicalComplex _).obj J ≅ (G_X.mapHomologicalComplex _).obj K :=
    (NatIso.mapHomologicalComplex eG _).app J
  have _ : Subsingleton (((G_X.mapHomologicalComplex _).obj K).homology q) :=
    subsingleton_homology_map_of_lt K r hKInj hKEx G_X q hq
  exact (e1.trans
    (HomologicalComplex.homologyMapIso eC q).addCommGroupIsoToAddEquiv).toEquiv.subsingleton

private def extPostcompLinearEquiv {A B : X.Modules} (e : A ≅ B) (E : X.Modules) (p : ℕ) :
    Abelian.Ext E B p ≃ₗ[k] Abelian.Ext E A p :=
  LinearEquiv.ofLinearMap
    (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ e.inv) k E (add_zero p))
    (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ e.hom) k E (add_zero p))
    (LinearMap.ext fun y ↦ by
      change (y.comp (Abelian.Ext.mk₀ e.hom) (add_zero p)).comp (Abelian.Ext.mk₀ e.inv)
        (add_zero p) = y
      rw [Abelian.Ext.comp_assoc y (Abelian.Ext.mk₀ e.hom) (Abelian.Ext.mk₀ e.inv)
          (add_zero p) (add_zero 0) (add_zero p),
        Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.comp_mk₀_id])
    (LinearMap.ext fun y ↦ by
      change (y.comp (Abelian.Ext.mk₀ e.inv) (add_zero p)).comp (Abelian.Ext.mk₀ e.hom)
        (add_zero p) = y
      rw [Abelian.Ext.comp_assoc y (Abelian.Ext.mk₀ e.inv) (Abelian.Ext.mk₀ e.hom)
          (add_zero p) (add_zero 0) (add_zero p),
        Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id])

private def extShiftCoyonedaIso (E : X.Modules) :
    preadditiveCoyoneda.obj (op ((Scheme.Modules.pushforward i).obj E)) ≅
      upperSharp i ⋙ preadditiveCoyoneda.obj (op E) :=
  NatIso.ofComponents (fun G ↦ (adjAddEquiv i E G).toAddCommGrpIso)
    (fun {G₁ G₂} φ ↦ by
      ext α
      exact (pushforwardUpperSharpAdjunction i).homEquiv_naturality_right α φ)

private lemma extShiftCoyonedaIso_smul (E : X.Modules) (c : k) :
    preadditiveCoyoneda.map (op (c • 𝟙 ((Scheme.Modules.pushforward i).obj E))) ≫
        (extShiftCoyonedaIso i E).hom =
      (extShiftCoyonedaIso i E).hom ≫
        Functor.whiskerLeft (upperSharp i) (preadditiveCoyoneda.map (op (c • 𝟙 E))) := by
  ext G f
  let f' : (Scheme.Modules.pushforward i).obj E ⟶ G := f
  change (pushforwardUpperSharpAdjunction i).homEquiv E G
      ((c • 𝟙 ((Scheme.Modules.pushforward i).obj E)) ≫ f') =
    (c • 𝟙 E) ≫ (pushforwardUpperSharpAdjunction i).homEquiv E G f'
  rw [Linear.smul_comp, Category.id_comp, Linear.smul_comp, Category.id_comp]
  exact pushforwardUpperSharpAdjunction_homEquiv_smul i k c f'

private def extShiftToKHomology {ωP : P.Modules}
    (J : CochainComplex P.Modules ℕ) (ι : ωP ⟶ J.X 0) [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact) (hJ : ∀ j, J.ExactAt (j + 1))
    (hJInj : ∀ j, Injective (J.X j))
    (r : ℕ) (hKEx : ∀ q, q ≠ r → (((upperSharp i).mapHomologicalComplex _).obj J).ExactAt q)
    (E : X.Modules) (p : ℕ) :
    Abelian.Ext ((Scheme.Modules.pushforward i).obj E) ωP (r + p) ≃+
      Abelian.Ext E ((((upperSharp i).mapHomologicalComplex _).obj J).homology r) p :=
  let K := ((upperSharp i).mapHomologicalComplex _).obj J
  have hKInj : ∀ j, Injective (K.X j) := fun j ↦
    (upperSharp i).injective_obj_of_injective (hJInj j)
  let G_P : P.Modules ⥤ AddCommGrpCat.{u} :=
    preadditiveCoyoneda.obj (op ((Scheme.Modules.pushforward i).obj E))
  let R_P : (G_P ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy
      ((Scheme.Modules.pushforward i).obj E) :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ ↦ rfl }
  let G_X : X.Modules ⥤ AddCommGrpCat.{u} := preadditiveCoyoneda.obj (op E)
  let R_X : (G_X ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy E :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ ↦ rfl }
  let eC : (G_P.mapHomologicalComplex _).obj J ≅ (G_X.mapHomologicalComplex _).obj K :=
    (NatIso.mapHomologicalComplex (extShiftCoyonedaIso i E) _).app J
  have hP : ∀ j m, Subsingleton
      (Abelian.Ext ((Scheme.Modules.pushforward i).obj E) (J.X j) (m + 1)) := fun _ m ↦
    Abelian.Ext.subsingleton_of_injective _ _ m
  let e1 := CochainComplex.extAddEquivHomologyOfResolution ι hι hι' hJ hP G_P R_P (r + p)
  let e2 := (HomologicalComplex.homologyMapIso eC (r + p)).addCommGroupIsoToAddEquiv
  let e3 := extAddEquivHomologyShift K r hKInj hKEx E G_X R_X p
  (e1.trans e2).trans e3.symm

private lemma extShiftToKHomology_smul {ωP : P.Modules}
    (J : CochainComplex P.Modules ℕ) (ι : ωP ⟶ J.X 0) [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact) (hJ : ∀ j, J.ExactAt (j + 1))
    (hJInj : ∀ j, Injective (J.X j))
    (r : ℕ) (hKEx : ∀ q, q ≠ r → (((upperSharp i).mapHomologicalComplex _).obj J).ExactAt q)
    (E : X.Modules) (p : ℕ) (c : k)
    (x : Abelian.Ext ((Scheme.Modules.pushforward i).obj E) ωP (r + p)) :
    extShiftToKHomology i J ι hι hι' hJ hJInj r hKEx E p (c • x) =
      c • extShiftToKHomology i J ι hι hι' hJ hJInj r hKEx E p x := by
  let K := ((upperSharp i).mapHomologicalComplex _).obj J
  have hKInj : ∀ j, Injective (K.X j) := fun j ↦
    (upperSharp i).injective_obj_of_injective (hJInj j)
  let G_P : P.Modules ⥤ AddCommGrpCat.{u} :=
    preadditiveCoyoneda.obj (op ((Scheme.Modules.pushforward i).obj E))
  let R_P : (G_P ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy
      ((Scheme.Modules.pushforward i).obj E) :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ ↦ rfl }
  let G_X : X.Modules ⥤ AddCommGrpCat.{u} := preadditiveCoyoneda.obj (op E)
  let R_X : (G_X ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy E :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ ↦ rfl }
  let eC : (G_P.mapHomologicalComplex _).obj J ≅ (G_X.mapHomologicalComplex _).obj K :=
    (NatIso.mapHomologicalComplex (extShiftCoyonedaIso i E) _).app J
  have hP : ∀ j m, Subsingleton
      (Abelian.Ext ((Scheme.Modules.pushforward i).obj E) (J.X j) (m + 1)) := fun j m ↦
    Abelian.Ext.subsingleton_of_injective _ _ m
  let e1 := CochainComplex.extAddEquivHomologyOfResolution ι hι hι' hJ hP G_P R_P (r + p)
  let e2 := (HomologicalComplex.homologyMapIso eC (r + p)).addCommGroupIsoToAddEquiv
  let e3 := extAddEquivHomologyShift K r hKInj hKEx E G_X R_X p
  let τP : G_P ⟶ G_P :=
    preadditiveCoyoneda.map (op (c • 𝟙 ((Scheme.Modules.pushforward i).obj E)))
  let τX : G_X ⟶ G_X :=
    preadditiveCoyoneda.map (op (c • 𝟙 E))
  have hsmul_P : c • x =
      (Abelian.Ext.mk₀ (c • 𝟙 ((Scheme.Modules.pushforward i).obj E))).comp
        x (zero_add (r + p)) := by
    rw [Abelian.Ext.mk₀_smul, Abelian.Ext.smul_comp, Abelian.Ext.mk₀_id_comp]
  have hsmul_K (y : Abelian.Ext E (K.homology r) p) :
      c • y = (Abelian.Ext.mk₀ (c • 𝟙 E)).comp y (zero_add p) := by
    rw [Abelian.Ext.mk₀_smul, Abelian.Ext.smul_comp, Abelian.Ext.mk₀_id_comp]
  have he1 : e1 (c • x) =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τP _).app J) (r + p) (e1 x) := by
    rw [hsmul_P]
    exact CochainComplex.extAddEquivHomologyOfResolution_naturality ι hι hι' hJ hP G_P R_P hP
      (c • 𝟙 ((Scheme.Modules.pushforward i).obj E)) R_P τP (fun _ ↦ rfl) (r + p) x
  have he2 : e2 (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τP _).app J) (r + p) (e1 x)) =
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τX _).app K) (r + p)
        (e2 (e1 x)) := by
    have hch : (NatTrans.mapHomologicalComplex τP _).app J ≫ eC.hom =
        eC.hom ≫ (NatTrans.mapHomologicalComplex τX _).app K := by
      apply HomologicalComplex.Hom.ext
      funext m
      exact congrArg (fun η : G_P ⟶ upperSharp i ⋙ G_X ↦ η.app (J.X m))
        (extShiftCoyonedaIso_smul k i E c)
    have hh := congrArg (fun f ↦ HomologicalComplex.homologyMap f (r + p)) hch
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hh
    exact ConcreteCategory.congr_hom hh (e1 x)
  have he3 : e3.symm (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τX _).app K) (r + p) (e2 (e1 x))) =
      c • e3.symm (e2 (e1 x)) := by
    apply e3.injective
    rw [e3.apply_symm_apply, hsmul_K]
    have hnat3 : e3 ((Abelian.Ext.mk₀ (c • 𝟙 E)).comp (e3.symm (e2 (e1 x))) (zero_add p)) =
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τX _).app K) (r + p)
          (e3 (e3.symm (e2 (e1 x)))) :=
      extAddEquivHomologyShift_naturality K r hKInj hKEx (c • 𝟙 E) R_X R_X τX
        (fun _ ↦ rfl) p (e3.symm (e2 (e1 x)))
    rw [e3.apply_symm_apply] at hnat3
    exact hnat3.symm
  change e3.symm (e2 (e1 (c • x))) = c • e3.symm (e2 (e1 x))
  rw [he1, he2, he3]

/-- **`k`-linear `Ext`-shift equivalence for a closed immersion**: if `J` is an injective
resolution of `ωP` whose image `K = i^♭ J` is exact outside degree `r` and `eω : ωX ≅ K.homology r`,
then for every `E : X.Modules` and every `p : ℕ`,
`Ext^{r + p}_P(i_* E, ωP) ≃ₗ[k] Ext^p_X(E, ωX)`. -/
def extShiftLinearEquivOfClosedImmersion {ωP : P.Modules} {ωX : X.Modules}
    (J : CochainComplex P.Modules ℕ) (ι : ωP ⟶ J.X 0) [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact) (hJ : ∀ j, J.ExactAt (j + 1))
    (hJInj : ∀ j, Injective (J.X j))
    (r : ℕ) (hKEx : ∀ q, q ≠ r → (((upperSharp i).mapHomologicalComplex _).obj J).ExactAt q)
    (eω : ωX ≅ (((upperSharp i).mapHomologicalComplex _).obj J).homology r)
    (E : X.Modules) (p : ℕ) :
    Abelian.Ext ((Scheme.Modules.pushforward i).obj E) ωP (r + p) ≃ₗ[k]
      Abelian.Ext E ωX p :=
  let eK : Abelian.Ext ((Scheme.Modules.pushforward i).obj E) ωP (r + p) ≃ₗ[k]
      Abelian.Ext E ((((upperSharp i).mapHomologicalComplex _).obj J).homology r) p :=
    { extShiftToKHomology i J ι hι hι' hJ hJInj r hKEx E p with
      map_smul' := extShiftToKHomology_smul k i J ι hι hι' hJ hJInj r hKEx E p }
  eK.trans (extPostcompLinearEquiv k eω E p)

end ClosedImmersionExtShift

end AlgebraicGeometry

end
