module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.BirationalRoof
public import PaperLib.AlgebraicGeometry.RegularLocus.Smooth

import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import PaperLib.AlgebraicGeometry.WeilDivisor.SheafHom

/-!
# Canonical Divisors over Perfect Fields, Crepant Modifications, and Log Canonical Models

Under standard Lean axioms, this module develops the canonical-divisor comparison and crepant
modification foundations required to pass between log minimal models and log canonical models on
normal Noetherian integral varieties over a perfect field:

1. **Open-immersion restriction of divisorial sheaves (`sheafRestrictIsoOfIsOpenImmersion`)**:
   for any open immersion $j \colon U \hookrightarrow X$ between normal locally Noetherian integral
   schemes and Weil divisors $D \in \mathrm{Div}(X)$, $D_U \in \mathrm{Div}(U)$ whose coefficients
   agree at codimension-one points along $j$, the restricted sheaf $\mathcal{O}_X(D)|_U$ is
   canonically isomorphic to $\mathcal{O}_U(D_U)$.
2. **Existence, pushforward, compatibility, and uniqueness of canonical divisors over perfect fields
   (`exists_isCanonicalDivisor_of_perfectField`,
   `isCanonicalDivisor_pushforward_of_isModification`,
   `exists_isCompatibleCanonicalDivisor_of_perfectField`,
   `eq_of_isCompatibleCanonicalDivisor`)**: over a perfect field $k$, the smooth locus of a normal
   Noetherian integral variety $X / k$ coincides with $X_{\mathrm{reg}}$ and contains $X^{(1)}$,
   yielding canonical divisors on $X$, preservation of canonicity under modification pushforwards,
   and existence and algebraic-Hartogs uniqueness of compatible canonical divisors on modifications.
3. **Crepant descent of klt singularities and passage to log canonical models
   (`isKlt_of_crepant_modification`,
   `isLogCanonicalModel_of_logMinimalModel_and_crepant_modification`)**: along a crepant
   $k$-modification $f \colon Y \to Z$ satisfying $f^*(K_Z + f_*\Delta_Y) = K_Y + \Delta_Y$,
   Kawamata log terminal singularities descend from $(Y, \Delta_Y)$ to $(Z, f_*\Delta_Y)$, and
   composing a log minimal model $\varphi \colon X \dashrightarrow Y$ with a crepant modification
   onto $Z$ whose adjoint divisor is $\mathbb{R}$-ample yields a log canonical model of
   $(X, \Delta)$.

## Main declarations

- `AlgebraicGeometry.sheafRestrictIsoOfIsOpenImmersion`.
- `AlgebraicGeometry.exists_isCanonicalDivisor_of_perfectField`,
  `AlgebraicGeometry.isCanonicalDivisor_pushforward_of_isModification`,
  `AlgebraicGeometry.exists_isCompatibleCanonicalDivisor_of_perfectField`,
  `AlgebraicGeometry.eq_of_isCompatibleCanonicalDivisor`.
- `AlgebraicGeometry.isKlt_of_crepant_modification`,
  `AlgebraicGeometry.isLogCanonicalModel_of_logMinimalModel_and_crepant_modification`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Part 1: Open-Immersion Restriction of Divisorial Sheaves -/

section SheafRestrictOpenImmersion

private lemma isDominant_of_isOpenImmersion_integral {U X : Scheme.{u}} [IsIntegral U]
    [IsIntegral X] (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion j)

private lemma nonempty_image_opens {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (W : U.Opens) [Nonempty W] : Nonempty (j ''ᵁ W) :=
  ⟨⟨j (Classical.arbitrary W).1, ⟨(Classical.arbitrary W).1, (Classical.arbitrary W).2, rfl⟩⟩⟩

private def sheafRestrictRationalFn {U X : Scheme.{u}}
    [IsIntegral U] [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (D : SchemeWeilDivisor X) (W : U.Opens) [Nonempty W]
    (s : Γ((SchemeWeilDivisor.sheaf D).restrict j, W)) : U.functionField :=
  have : IsDominant j := isDominant_of_isOpenImmersion_integral j
  have : Nonempty (j ''ᵁ W) := nonempty_image_opens j W
  j.functionFieldMap (Scheme.rationalFunctionsEquiv (j ''ᵁ W)
    ((SchemeWeilDivisor.sheafι D).app (j ''ᵁ W)
      (((SchemeWeilDivisor.sheaf D).restrictAppIso j W).hom s)))

private lemma sheafRestrictRationalFn_add {U X : Scheme.{u}}
    [IsIntegral U] [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (D : SchemeWeilDivisor X) (W : U.Opens) [Nonempty W]
    (s t : Γ((SchemeWeilDivisor.sheaf D).restrict j, W)) :
    sheafRestrictRationalFn j D W (s + t) =
      sheafRestrictRationalFn j D W s + sheafRestrictRationalFn j D W t := by
  simp only [sheafRestrictRationalFn, map_add]

private lemma germToFunctionField_appIso_inv {U X : Scheme.{u}} [IsIntegral U] [IsIntegral X]
    (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j] (W : U.Opens) [Nonempty W]
    [Nonempty (j ''ᵁ W)] (r : Γ(U, W)) :
    j.functionFieldMap (X.germToFunctionField (j ''ᵁ W) ((j.appIso W).inv r)) =
      U.germToFunctionField W r := by
  have hff := ConcreteCategory.congr_hom (j.germToFunctionField_functionFieldMap (j ''ᵁ W))
    ((j.appIso W).inv r)
  simp only [CommRingCat.comp_apply] at hff
  rw [hff]
  have happ := ConcreteCategory.congr_hom (j.appIso_inv_app W) r
  simp only [CommRingCat.comp_apply] at happ
  rw [happ]
  exact U.presheaf.germ_res_apply (eqToHom (j.preimage_image_eq W))
    (genericPoint U) (Scheme.genericPoint_mem _) r

private lemma sheafRestrictRationalFn_smul {U X : Scheme.{u}}
    [IsIntegral U] [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (D : SchemeWeilDivisor X) (W : U.Opens) [Nonempty W]
    (r : Γ(U, W)) (s : Γ((SchemeWeilDivisor.sheaf D).restrict j, W)) :
    sheafRestrictRationalFn j D W (r • s) =
      U.germToFunctionField W r * sheafRestrictRationalFn j D W s := by
  have : IsDominant j := isDominant_of_isOpenImmersion_integral j
  have : Nonempty (j ''ᵁ W) := nonempty_image_opens j W
  dsimp only [sheafRestrictRationalFn]
  have hsmul : (((SchemeWeilDivisor.sheaf D).restrictAppIso j W).hom (r • s)) =
      ((j.appIso W).inv r) • (((SchemeWeilDivisor.sheaf D).restrictAppIso j W).hom s) := by
    have h := Scheme.Modules.smul_restrictAppIso_hom_apply j (SchemeWeilDivisor.sheaf D) W r s
    simpa only [Scheme.Modules.smul_apply] using h
  rw [hsmul, Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra, map_mul, germToFunctionField_appIso_inv]

private def mkRationalFunctionsApp {U : Scheme.{u}} [IsIntegral U]
    (M : U.Modules) (W : U.Opens) [Nonempty W]
    (fn : Γ(M, W) → U.functionField)
    (hadd : ∀ s t : Γ(M, W), fn (s + t) = fn s + fn t)
    (hsmul : ∀ (r : Γ(U, W)) (s : Γ(M, W)), fn (r • s) = U.germToFunctionField W r * fn s) :
    M.val.obj (op W) ⟶ (Scheme.rationalFunctions U).val.obj (op W) :=
  ModuleCat.ofHom
    { toFun := fun s ↦ (Scheme.rationalFunctionsEquiv W).symm (fn s)
      map_add' := fun s t ↦ by
        calc
          _ = (Scheme.rationalFunctionsEquiv W).symm (fn s + fn t) := congrArg _ (hadd s t)
          _ = _ := map_add _ _ _
      map_smul' := fun r s ↦ by
        have hs := hsmul (id r : Γ(U, W)) (id s : Γ(M, W))
        calc
          _ = (Scheme.rationalFunctionsEquiv W).symm
                (U.germToFunctionField W (id r : Γ(U, W)) * fn s) := congrArg _ hs
          _ = (Scheme.rationalFunctionsEquiv W).symm ((id r : Γ(U, W)) • fn s) := by
                rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
          _ = _ := _root_.map_smul _ _ _ }

private lemma rationalFunctionsEquiv_mkRationalFunctionsApp {U : Scheme.{u}} [IsIntegral U]
    (M : U.Modules) (W : U.Opens) [Nonempty W]
    (fn : Γ(M, W) → U.functionField)
    (hadd : ∀ s t : Γ(M, W), fn (s + t) = fn s + fn t)
    (hsmul : ∀ (r : Γ(U, W)) (s : Γ(M, W)), fn (r • s) = U.germToFunctionField W r * fn s)
    (s : Γ(M, W)) :
    Scheme.rationalFunctionsEquiv W (mkRationalFunctionsApp M W fn hadd hsmul s) = fn s :=
  (Scheme.rationalFunctionsEquiv W).apply_symm_apply (fn s)

private def sheafRestrictApp {U X : Scheme.{u}}
    [IsIntegral U] [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (D : SchemeWeilDivisor X) (W : U.Opens) [Nonempty W] :
    ((SchemeWeilDivisor.sheaf D).restrict j).val.obj (op W) ⟶
      (Scheme.rationalFunctions U).val.obj (op W) :=
  mkRationalFunctionsApp ((SchemeWeilDivisor.sheaf D).restrict j) W
    (sheafRestrictRationalFn j D W) (sheafRestrictRationalFn_add j D W)
    (sheafRestrictRationalFn_smul j D W)

private lemma rationalFunctionsEquiv_sheafRestrictApp {U X : Scheme.{u}}
    [IsIntegral U] [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (D : SchemeWeilDivisor X) (W : U.Opens) [Nonempty W]
    (s : Γ((SchemeWeilDivisor.sheaf D).restrict j, W)) :
    Scheme.rationalFunctionsEquiv W (sheafRestrictApp j D W s) =
      sheafRestrictRationalFn j D W s :=
  rationalFunctionsEquiv_mkRationalFunctionsApp ((SchemeWeilDivisor.sheaf D).restrict j) W
    (sheafRestrictRationalFn j D W) (sheafRestrictRationalFn_add j D W)
    (sheafRestrictRationalFn_smul j D W) s

private lemma sheafRestrictApp_naturality {U X : Scheme.{u}}
    [IsIntegral U] [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (D : SchemeWeilDivisor X)
    {W V : U.Opens} [Nonempty W] [Nonempty V] (i : V ⟶ W)
    (s : Γ((SchemeWeilDivisor.sheaf D).restrict j, W)) :
    sheafRestrictApp j D V (((SchemeWeilDivisor.sheaf D).restrict j).presheaf.map i.op s) =
      (Scheme.rationalFunctions U).presheaf.map i.op (sheafRestrictApp j D W s) := by
  have : IsDominant j := isDominant_of_isOpenImmersion_integral j
  have : Nonempty (j ''ᵁ W) := nonempty_image_opens j W
  have : Nonempty (j ''ᵁ V) := nonempty_image_opens j V
  apply (Scheme.rationalFunctionsEquiv V).injective
  calc
    _ = sheafRestrictRationalFn j D V
          (((SchemeWeilDivisor.sheaf D).restrict j).presheaf.map i.op s) :=
      rationalFunctionsEquiv_sheafRestrictApp j D V _
    _ = sheafRestrictRationalFn j D W s := by
      dsimp only [sheafRestrictRationalFn]
      congr 1
      let k : j ''ᵁ V ⟶ j ''ᵁ W := homOfLE (j.image_mono (leOfHom i))
      have hres := Scheme.Modules.map_restrictAppIso_hom_apply j (SchemeWeilDivisor.sheaf D) i.op s
      rw [hres]
      have hnat : (SchemeWeilDivisor.sheafι D).app (j ''ᵁ V)
            ((SchemeWeilDivisor.sheaf D).presheaf.map k.op
              (((SchemeWeilDivisor.sheaf D).restrictAppIso j W).hom s)) =
          (Scheme.rationalFunctions X).presheaf.map k.op
            ((SchemeWeilDivisor.sheafι D).app (j ''ᵁ W)
              (((SchemeWeilDivisor.sheaf D).restrictAppIso j W).hom s)) :=
        (SchemeWeilDivisor.sheafι D).mapPresheaf.naturality_apply k.op _
      rw [hnat]
      exact Scheme.rationalFunctionsEquiv_map k _
    _ = Scheme.rationalFunctionsEquiv W (sheafRestrictApp j D W s) :=
      (rationalFunctionsEquiv_sheafRestrictApp j D W s).symm
    _ = _ := (Scheme.rationalFunctionsEquiv_map i (sheafRestrictApp j D W s)).symm

/-- Given an open immersion $j \colon U \hookrightarrow X$ between normal locally Noetherian
integral schemes and Weil divisors $D \in \mathrm{Div}(X)$, $D_U \in \mathrm{Div}(U)$ whose
coefficients agree along $j$ at every codimension-one point of $U$, the restricted divisorial sheaf
$\mathcal{O}_X(D)|_U$ is canonically isomorphic to $\mathcal{O}_U(D_U)$. -/
def sheafRestrictIsoOfIsOpenImmersion {U X : Scheme.{u}}
    [IsIntegral U] [IsNormalScheme U] [IsLocallyNoetherian U]
    [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (D : SchemeWeilDivisor X) (D_U : SchemeWeilDivisor U)
    (hD : ∀ u : CodimensionOnePoint U, ∃ x : CodimensionOnePoint X,
      j (u : U) = (x : X) ∧ D_U u = D x) :
    (SchemeWeilDivisor.sheaf D).restrict j ≅ SchemeWeilDivisor.sheaf D_U := by
  have : IsDominant j := isDominant_of_isOpenImmersion_integral j
  let φ : (SchemeWeilDivisor.sheaf D).restrict j ⟶ Scheme.rationalFunctions U :=
    Scheme.rationalFunctionsHom ((SchemeWeilDivisor.sheaf D).restrict j)
      (sheafRestrictApp j D) (fun i s ↦ sheafRestrictApp_naturality j D i s)
  have hφ_eval : ∀ (W : U.Opens) [Nonempty W] (s : Γ((SchemeWeilDivisor.sheaf D).restrict j, W)),
      Scheme.rationalFunctionsEquiv W (φ.app W s) = sheafRestrictRationalFn j D W s := by
    intro W _ s
    rw [Scheme.rationalFunctionsHom_app]
    exact rationalFunctionsEquiv_sheafRestrictApp j D W s
  have hφ : ∀ (W : U.Opens) (s : Γ((SchemeWeilDivisor.sheaf D).restrict j, W)),
      φ.app W s ∈ SchemeWeilDivisor.sections D_U W := by
    intro W s
    refine SchemeWeilDivisor.mem_sections.mpr fun u hu ↦ ?_
    have : Nonempty W := ⟨⟨u.1, hu⟩⟩
    have : Nonempty (j ''ᵁ W) := nonempty_image_opens j W
    rw [hφ_eval W s]
    dsimp only [sheafRestrictRationalFn]
    obtain ⟨x, hjx, hcoeff⟩ := hD u
    have hxW : (x : X) ∈ j ''ᵁ W := ⟨u.1, hu, hjx⟩
    have hmem := SchemeWeilDivisor.mem_sections.mp
      (SchemeWeilDivisor.sheafι_app_mem D (j ''ᵁ W)
        (((SchemeWeilDivisor.sheaf D).restrictAppIso j W).hom s)) x hxW
    rcases hmem with hq0 | hord
    · exact Or.inl (by rw [hq0, map_zero])
    · right
      rw [Scheme.ord_functionFieldMap j _ u.1, hjx]
      change -D_U u ≤ X.ord _ x.1
      rw [hcoeff]
      exact hord
  have hinj : ∀ W : U.Opens, Function.Injective (φ.app W) := by
    apply Scheme.rationalFunctionsHom_app_injective
    intro W _ s₁ s₂ hs
    have : Nonempty (j ''ᵁ W) := nonempty_image_opens j W
    have hfn : sheafRestrictRationalFn j D W s₁ = sheafRestrictRationalFn j D W s₂ := by
      rw [← rationalFunctionsEquiv_sheafRestrictApp j D W s₁,
        ← rationalFunctionsEquiv_sheafRestrictApp j D W s₂, hs]
    have hff := (ConcreteCategory.bijective_of_isIso j.functionFieldMap).1 hfn
    have heq := (Scheme.rationalFunctionsEquiv (j ''ᵁ W)).injective hff
    have hι := SchemeWeilDivisor.sheafι_app_injective D (j ''ᵁ W) heq
    exact (ConcreteCategory.bijective_of_isIso
      ((SchemeWeilDivisor.sheaf D).restrictAppIso j W).hom).1 hι
  have hsurj : ∀ (W : U.Opens) (t : Γ(Scheme.rationalFunctions U, W)),
      t ∈ SchemeWeilDivisor.sections D_U W → ∃ s, φ.app W s = t := by
    intro W t ht
    rcases isEmpty_or_nonempty W with hWempty | _
    · have hbot : W = ⊥ :=
        (Opens.not_nonempty_iff_eq_bot W).mp fun hne ↦ not_nonempty_iff.mpr hWempty hne.to_subtype
      have := Scheme.subsingleton_rationalFunctions W hbot
      exact ⟨0, Subsingleton.elim _ _⟩
    · have : Nonempty (j ''ᵁ W) := nonempty_image_opens j W
      let q_U : U.functionField := Scheme.rationalFunctionsEquiv W t
      let eK : X.functionField ≃+* U.functionField := IsBirational.functionFieldRingEquiv j
      let q_X : X.functionField := eK.symm q_U
      have hq_map : j.functionFieldMap q_X = q_U :=
        IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply j q_U
      have ht_X : (Scheme.rationalFunctionsEquiv (j ''ᵁ W)).symm q_X ∈
          SchemeWeilDivisor.sections D (j ''ᵁ W) := by
        rw [SchemeWeilDivisor.mem_sections_iff, LinearEquiv.apply_symm_apply]
        by_cases hq0 : q_U = 0
        · exact Or.inl (by simp [q_X, hq0])
        · right
          intro x hx
          obtain ⟨w, hwW, hjw⟩ := hx
          have hjw' : j w = x.1 := hjw
          have hw_coh : Order.coheight w = 1 :=
            (coheight_eq_of_isOpenImmersion j (x := w)).symm.trans (hjw'.symm ▸ x.2)
          let u : CodimensionOnePoint U := ⟨w, hw_coh⟩
          obtain ⟨x', hjx', hcoeff'⟩ := hD u
          have hxx' : x' = x := Subtype.ext (hjx'.symm.trans hjw')
          have hu_ord := ((SchemeWeilDivisor.mem_sections_iff.mp ht).resolve_left hq0) u hwW
          have hord_eq : U.ord q_U w = X.ord q_X x.1 := by
            rw [← hq_map, Scheme.ord_functionFieldMap j q_X w, hjw']
          have hDx : D x = D_U u := hxx' ▸ hcoeff'.symm
          change -D x ≤ X.ord q_X x.1
          rw [hDx, ← hord_eq]
          exact hu_ord
      let s_X : Γ(SchemeWeilDivisor.sheaf D, j ''ᵁ W) :=
        SchemeWeilDivisor.sectionMk ((Scheme.rationalFunctionsEquiv (j ''ᵁ W)).symm q_X) ht_X
      refine ⟨((SchemeWeilDivisor.sheaf D).restrictAppIso j W).inv s_X, ?_⟩
      apply (Scheme.rationalFunctionsEquiv W).injective
      rw [hφ_eval W]
      dsimp only [sheafRestrictRationalFn, s_X]
      rw [Iso.inv_hom_id_apply, SchemeWeilDivisor.sheafι_app_sectionMk,
        LinearEquiv.apply_symm_apply, hq_map]
  have : IsIso (SchemeWeilDivisor.sheafLift D_U φ hφ) :=
    SchemeWeilDivisor.isIso_sheafLift D_U φ hφ hinj hsurj
  exact asIso (SchemeWeilDivisor.sheafLift D_U φ hφ)

end SheafRestrictOpenImmersion

/-! ### Part 2: Canonical Divisors over Perfect Fields -/

section CanonicalDivisorsPerfectField

open Scheme.Modules (restrictFunctor restrictFunctorIsoPullback restrictFunctorCongr
  restrictFunctorComp)

private lemma smoothLocus_codimOne_mem {k : Type u} [Field k] [PerfectField k]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (x : CodimensionOnePoint X) :
    (x : X) ∈ (X ↘ Spec (.of k)).smoothLocus := by
  change (x : X) ∈ ((X ↘ Spec (.of k)).smoothLocus : Set X)
  rw [(X ↘ Spec (.of k)).smoothLocus_eq_regularLocus_of_perfectField]
  exact CodimensionOnePoint.mem_regularLocus_of_isNormalScheme x

private lemma nonempty_smoothLocus_of_perfectField (k : Type u) [Field k] [PerfectField k]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    Nonempty (X ↘ Spec (.of k)).smoothLocus := by
  refine ⟨⟨genericPoint X, ?_⟩⟩
  change genericPoint X ∈ ((X ↘ Spec (.of k)).smoothLocus : Set X)
  rw [(X ↘ Spec (.of k)).smoothLocus_eq_regularLocus_of_perfectField]
  exact Scheme.genericPoint_mem_regularLocus X

private def canonicalSheafRestrictIso {k : Type u} [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    (j : Y ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of k))] :
    let _ := smooth_of_isOpenImmersion k j
    ((canonicalSheaf k X).obj).restrict j ≅ (canonicalSheaf k Y).obj :=
  let _ := smooth_of_isOpenImmersion k j
  (restrictFunctorIsoPullback j).app (canonicalSheaf k X).obj ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj j (canonicalSheaf k X)).symm ≪≫
    (SheafOfModules.isInvertible Y).ι.mapIso (pullbackCanonicalSheafIso k j)

private def sheafRestrictOpensIso {X : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    (U : X.Opens) [Nonempty U] (D : SchemeWeilDivisor X) :
    (SchemeWeilDivisor.sheaf D).restrict U.ι ≅
      SchemeWeilDivisor.sheaf (SchemeWeilDivisor.restrictOpen U D) :=
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  sheafRestrictIsoOfIsOpenImmersion U.ι D (SchemeWeilDivisor.restrictOpen U D)
    fun u ↦ ⟨SchemeWeilDivisor.openCodimensionOneInclusion U u, rfl,
      SchemeWeilDivisor.coeff_restrictOpen U D u⟩

/-- Over a perfect field $k$, every normal Noetherian integral scheme $X$ locally of finite type
over $\mathrm{Spec}\,k$ admits a canonical divisor $K_X \in \mathrm{Div}(X)$. -/
theorem exists_isCanonicalDivisor_of_perfectField (k : Type u) [Field k] [PerfectField k]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsIntegral X] [IsNormalScheme X]
    [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    ∃ K_X : SchemeWeilDivisor X, K_X.IsCanonicalDivisor k := by
  let U := (X ↘ Spec (.of k)).smoothLocus
  let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
  have : Smooth (U.toScheme ↘ Spec (.of k)) := Scheme.Hom.smooth_smoothLocus_ι_comp _
  have : Nonempty U := nonempty_smoothLocus_of_perfectField k X
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have hU_sub : (U : Set X) ⊆ X.regularLocus :=
    (X ↘ Spec (.of k)).smoothLocus_eq_regularLocus_of_perfectField.subset
  have : IsRegular U.toScheme :=
    SchemeWeilDivisor.isRegular_toScheme_of_subset_regularLocus U hU_sub
  have hU_codim : ∀ x : CodimensionOnePoint X, (x : X) ∈ U := smoothLocus_codimOne_mem X
  let eCl := SchemeWeilDivisor.classGroupEquivLineBundleClassOfSubsetRegularLocus U hU_sub hU_codim
  obtain ⟨K_X, hK_X⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective
    (eCl.symm (Additive.ofMul (canonicalClass k U.toScheme)))
  refine ⟨K_X, ?_⟩
  rw [SchemeWeilDivisor.isCanonicalDivisor_iff]
  let C_U : Scheme.CartierDivisor U.toScheme :=
    (Scheme.CartierDivisor.equivWeilDivisorOfRegular U.toScheme).symm
      (SchemeWeilDivisor.restrictOpen U K_X)
  have hCU_weil : C_U.toWeilDivisor = SchemeWeilDivisor.restrictOpen U K_X :=
    (Scheme.CartierDivisor.equivWeilDivisorOfRegular U.toScheme).apply_symm_apply _
  have hpic : eCl ((WeilDivisor.OrderSystem.ofScheme X).divisorClass K_X) =
      Additive.ofMul (canonicalClass k U.toScheme) := by
    rw [hK_X, AddEquiv.apply_symm_apply]
  rw [SchemeWeilDivisor.classGroupEquivLineBundleClassOfSubsetRegularLocus_apply,
    SchemeWeilDivisor.restrictClassGroup_divisorClass, ← hCU_weil,
    Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular_divisorClass_toWeilDivisor] at hpic
  have hLB : C_U.toLineBundleClass = LineBundleClass.mk (canonicalSheaf k U.toScheme) :=
    (Additive.ofMul.injective hpic).trans (canonicalClass_def k U.toScheme)
  obtain ⟨e₁⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mp hLB
  let e₂ : SchemeWeilDivisor.sheaf (SchemeWeilDivisor.restrictOpen U K_X) ≅ C_U.sheaf :=
    eqToIso (congrArg SchemeWeilDivisor.sheaf hCU_weil.symm) ≪≫
      C_U.sheafIsoToWeilDivisorOfIsNormalScheme.symm
  exact ⟨sheafRestrictOpensIso U K_X ≪≫ e₂ ≪≫ e₁⟩

private def canonicalOpenSheafIso {k : Type u} [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {K_X : SchemeWeilDivisor X}
    (hK : K_X.IsCanonicalDivisor k) (V : X.Opens) [Nonempty V]
    (hV : V ≤ (X ↘ Spec (.of k)).smoothLocus) :
    let _ : Scheme.Over V.toScheme (Spec (.of k)) := ⟨V.ι ≫ (X ↘ Spec (.of k))⟩
    have : Smooth (V.toScheme ↘ Spec (.of k)) := by
      let U := (X ↘ Spec (.of k)).smoothLocus
      have : Smooth (U.ι ≫ (X ↘ Spec (.of k))) := Scheme.Hom.smooth_smoothLocus_ι_comp _
      have hι : V.ι ≫ (X ↘ Spec (.of k)) = X.homOfLE hV ≫ (U.ι ≫ (X ↘ Spec (.of k))) := by
        rw [← Category.assoc, X.homOfLE_ι]
      change Smooth (V.ι ≫ (X ↘ Spec (.of k)))
      rw [hι]
      infer_instance
    SchemeWeilDivisor.sheaf (SchemeWeilDivisor.restrictOpen V K_X) ≅
      (canonicalSheaf k V.toScheme).obj := by
  let U := (X ↘ Spec (.of k)).smoothLocus
  let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
  have : Smooth (U.toScheme ↘ Spec (.of k)) := Scheme.Hom.smooth_smoothLocus_ι_comp _
  let _ : Scheme.Over V.toScheme (Spec (.of k)) := ⟨V.ι ≫ (X ↘ Spec (.of k))⟩
  let iV : V.toScheme ⟶ U.toScheme := X.homOfLE hV
  have hiV_over : iV.IsOver (Spec (.of k)) := ⟨by
    change (X.homOfLE hV) ≫ (U.ι ≫ (X ↘ Spec (.of k))) = V.ι ≫ (X ↘ Spec (.of k))
    rw [← Category.assoc, X.homOfLE_ι]⟩
  have : Smooth (V.toScheme ↘ Spec (.of k)) := smooth_of_isOpenImmersion k iV
  let eU := Classical.choice hK
  let eRes : (SchemeWeilDivisor.sheaf K_X).restrict V.ι ≅
      ((SchemeWeilDivisor.sheaf K_X).restrict U.ι).restrict iV :=
    (restrictFunctorCongr (X.homOfLE_ι hV).symm).app (SchemeWeilDivisor.sheaf K_X) ≪≫
      (restrictFunctorComp iV U.ι).app (SchemeWeilDivisor.sheaf K_X)
  exact (sheafRestrictOpensIso V K_X).symm ≪≫ eRes ≪≫
    (restrictFunctor iV).mapIso eU ≪≫ canonicalSheafRestrictIso iV

private lemma isCanonicalDivisor_of_open_iso {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [IsIntegral X] [IsNormalScheme X]
    [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))] {K_X : SchemeWeilDivisor X}
    (V : X.Opens) [Nonempty V] (hV_le : V ≤ (X ↘ Spec (.of k)).smoothLocus)
    (hV_codim : ∀ x : CodimensionOnePoint X, (x : X) ∈ V)
    (hiso :
      let _ : Scheme.Over V.toScheme (Spec (.of k)) := ⟨V.ι ≫ (X ↘ Spec (.of k))⟩
      have : Smooth (V.toScheme ↘ Spec (.of k)) := by
        let U := (X ↘ Spec (.of k)).smoothLocus
        have : Smooth (U.ι ≫ (X ↘ Spec (.of k))) := Scheme.Hom.smooth_smoothLocus_ι_comp _
        have hι : V.ι ≫ (X ↘ Spec (.of k)) = X.homOfLE hV_le ≫ (U.ι ≫ (X ↘ Spec (.of k))) := by
          rw [← Category.assoc, X.homOfLE_ι]
        change Smooth (V.ι ≫ (X ↘ Spec (.of k)))
        rw [hι]
        infer_instance
      Nonempty (SchemeWeilDivisor.sheaf (SchemeWeilDivisor.restrictOpen V K_X) ≅
        (canonicalSheaf k V.toScheme).obj)) :
    K_X.IsCanonicalDivisor k := by
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  obtain ⟨K'_X, hK'_X⟩ := exists_isCanonicalDivisor_of_perfectField k X
  obtain ⟨e₁⟩ := hiso
  let e₂ := canonicalOpenSheafIso hK'_X V hV_le
  have hlinV : (WeilDivisor.OrderSystem.ofScheme V.toScheme).LinearlyEquivalent
      (SchemeWeilDivisor.restrictOpen V K'_X) (SchemeWeilDivisor.restrictOpen V K_X) :=
    SchemeWeilDivisor.linearlyEquivalent_of_nonempty_iso_sheaf_of_isNormalScheme ⟨e₂ ≪≫ e₁.symm⟩
  have hclV : SchemeWeilDivisor.restrictClassGroup V
      ((WeilDivisor.OrderSystem.ofScheme X).divisorClass K'_X) =
      SchemeWeilDivisor.restrictClassGroup V
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass K_X) := by
    rw [SchemeWeilDivisor.restrictClassGroup_divisorClass,
      SchemeWeilDivisor.restrictClassGroup_divisorClass,
      WeilDivisor.OrderSystem.divisorClass_eq_iff]
    exact hlinV
  have hclX : (WeilDivisor.OrderSystem.ofScheme X).divisorClass K'_X =
      (WeilDivisor.OrderSystem.ofScheme X).divisorClass K_X :=
    (SchemeWeilDivisor.restrictClassGroupEquivOfForallMem V hV_codim).injective hclV
  exact hK'_X.of_linearlyEquivalent k
    ((WeilDivisor.OrderSystem.divisorClass_eq_iff _).mp hclX)

private lemma genericPoint_mem_of_dense_opens {Z : Scheme.{u}} [IrreducibleSpace Z]
    {U : Z.Opens} (hd : Dense (U : Set Z)) : genericPoint Z ∈ U := by
  obtain ⟨z, hz⟩ := hd.nonempty
  exact ((genericPoint_spec Z).specializes (Set.mem_univ z)).mem_open U.isOpen hz

private lemma preimage_smoothLocus_inf_maxIsoOpen_le {k : Type u} [Field k] [PerfectField k]
    {Y Z : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [IsLocallyNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    (f : Y ⟶ Z) [f.IsOver (Spec (.of k))] :
    f ⁻¹ᵁ ((Z ↘ Spec (.of k)).smoothLocus ⊓ f.maxIsoOpen) ≤
      (Y ↘ Spec (.of k)).smoothLocus := by
  let U_Z : Z.Opens := (Z ↘ Spec (.of k)).smoothLocus ⊓ f.maxIsoOpen
  let U_Y : Y.Opens := f ⁻¹ᵁ U_Z
  have : IsIso (f ∣_ U_Z) := Scheme.Hom.le_maxIsoOpen_iff.mp inf_le_right
  have : Smooth ((Z ↘ Spec (.of k)).smoothLocus.ι ≫ (Z ↘ Spec (.of k))) :=
    Scheme.Hom.smooth_smoothLocus_ι_comp _
  have hUZ_sm : Smooth (U_Z.ι ≫ (Z ↘ Spec (.of k))) := by
    have hι : U_Z.ι ≫ (Z ↘ Spec (.of k)) =
        Z.homOfLE inf_le_left ≫ ((Z ↘ Spec (.of k)).smoothLocus.ι ≫ (Z ↘ Spec (.of k))) := by
      rw [← Category.assoc, Z.homOfLE_ι]
    rw [hι]; infer_instance
  have hUY_sm : Smooth (U_Y.ι ≫ (Y ↘ Spec (.of k))) := by
    have hι : U_Y.ι ≫ (Y ↘ Spec (.of k)) = (f ∣_ U_Z) ≫ (U_Z.ι ≫ (Z ↘ Spec (.of k))) := by
      rw [← CategoryTheory.comp_over f (Spec (.of k)), ← Category.assoc, ← morphismRestrict_ι,
        Category.assoc]
    rw [hι]; infer_instance
  have hreg : IsRegular U_Y.toScheme := .of_smooth (U_Y.ι ≫ (Y ↘ Spec (.of k)))
  change (U_Y : Set Y) ⊆ ((Y ↘ Spec (.of k)).smoothLocus : Set Y)
  rw [(Y ↘ Spec (.of k)).smoothLocus_eq_regularLocus_of_perfectField]
  exact (Scheme.isRegular_opens_iff_subset_regularLocus U_Y).mp hreg

/-- Along a $k$-modification $f \colon Y \to Z$ between normal Noetherian integral schemes locally
of finite type over a perfect field $k$ (with $Y$ separated), pushing forward a canonical divisor
$K_Y$ on $Y$ produces a canonical divisor $K_Z$ on $Z$. -/
theorem isCanonicalDivisor_pushforward_of_isModification {k : Type u} [Field k] [PerfectField k]
    {Y Z : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    (f : Y ⟶ Z) [f.IsOver (Spec (.of k))] [IsModification f]
    {K_Y : SchemeWeilDivisor Y} (hK_Y : K_Y.IsCanonicalDivisor k)
    {K_Z : SchemeWeilDivisor Z}
    (hKZ : ∀ z : CodimensionOnePoint Z,
      K_Z z = K_Y ((isBirationalContraction_toRationalMap_of_isModification f).codimOneMap z)) :
    K_Z.IsCanonicalDivisor k := by
  let Z_sm := (Z ↘ Spec (.of k)).smoothLocus
  let U_Z : Z.Opens := Z_sm ⊓ f.maxIsoOpen
  let U_Y : Y.Opens := f ⁻¹ᵁ U_Z
  have hηZ : genericPoint Z ∈ U_Z :=
    ⟨by change genericPoint Z ∈ (Z_sm : Set Z)
        rw [(Z ↘ Spec (.of k)).smoothLocus_eq_regularLocus_of_perfectField]
        exact Scheme.genericPoint_mem_regularLocus Z,
      genericPoint_mem_of_dense_opens (inferInstance : IsBirational f).dense_maxIsoOpen⟩
  have : Nonempty U_Z := ⟨⟨genericPoint Z, hηZ⟩⟩
  have : Nonempty U_Y := inferInstance
  have : IsIntegral U_Z.toScheme := isIntegral_of_isOpenImmersion U_Z.ι
  have : IsIntegral U_Y.toScheme := isIntegral_of_isOpenImmersion U_Y.ι
  have hUZ_codim : ∀ z : CodimensionOnePoint Z, (z : Z) ∈ U_Z := fun z ↦
    ⟨smoothLocus_codimOne_mem Z z, mem_maxIsoOpen_of_coheight_eq_one f z⟩
  have hUY_le : U_Y ≤ (Y ↘ Spec (.of k)).smoothLocus :=
    preimage_smoothLocus_inf_maxIsoOpen_le f
  let _ : Scheme.Over U_Z.toScheme (Spec (.of k)) := ⟨U_Z.ι ≫ (Z ↘ Spec (.of k))⟩
  let _ : Scheme.Over U_Y.toScheme (Spec (.of k)) := ⟨U_Y.ι ≫ (Y ↘ Spec (.of k))⟩
  let f_U : U_Y.toScheme ⟶ U_Z.toScheme := f ∣_ U_Z
  have : IsIso f_U := Scheme.Hom.le_maxIsoOpen_iff.mp inf_le_right
  let g : U_Z.toScheme ⟶ U_Y.toScheme := inv f_U
  have hfU_over : f_U.IsOver (Spec (.of k)) := ⟨by
    change (f ∣_ U_Z) ≫ (U_Z.ι ≫ (Z ↘ Spec (.of k))) = U_Y.ι ≫ (Y ↘ Spec (.of k))
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc,
      CategoryTheory.comp_over f (Spec (.of k))]⟩
  have hg_over : g.IsOver (Spec (.of k)) := ⟨by
    change inv f_U ≫ (U_Y.ι ≫ (Y ↘ Spec (.of k))) = U_Z.ι ≫ (Z ↘ Spec (.of k))
    rw [IsIso.inv_comp_eq]
    exact (CategoryTheory.comp_over f_U (Spec (.of k))).symm⟩
  have : Smooth (U_Y.toScheme ↘ Spec (.of k)) := by
    let Y_sm := (Y ↘ Spec (.of k)).smoothLocus
    have : Smooth (Y_sm.ι ≫ (Y ↘ Spec (.of k))) := Scheme.Hom.smooth_smoothLocus_ι_comp _
    have hι : U_Y.ι ≫ (Y ↘ Spec (.of k)) = Y.homOfLE hUY_le ≫ (Y_sm.ι ≫ (Y ↘ Spec (.of k))) := by
      rw [← Category.assoc, Y.homOfLE_ι]
    change Smooth (U_Y.ι ≫ (Y ↘ Spec (.of k)))
    rw [hι]; infer_instance
  let eKY := canonicalOpenSheafIso hK_Y U_Y hUY_le
  let ePull : (SchemeWeilDivisor.sheaf (SchemeWeilDivisor.restrictOpen U_Y K_Y)).restrict g ≅
      SchemeWeilDivisor.sheaf (SchemeWeilDivisor.restrictOpen U_Z K_Z) :=
    sheafRestrictIsoOfIsOpenImmersion g
      (SchemeWeilDivisor.restrictOpen U_Y K_Y)
      (SchemeWeilDivisor.restrictOpen U_Z K_Z) fun u ↦ by
        let z : CodimensionOnePoint Z := SchemeWeilDivisor.openCodimensionOneInclusion U_Z u
        let y : CodimensionOnePoint Y :=
          (isBirationalContraction_toRationalMap_of_isModification f).codimOneMap z
        obtain ⟨_, hfy⟩ := codimOneMap_toRationalMap_of_isModification f z
        have hy_UY : y.1 ∈ U_Y := by
          change f y.1 ∈ U_Z
          rw [hfy]
          exact u.1.2
        let yU : U_Y.toScheme := ⟨y.1, hy_UY⟩
        have hfUy : f_U yU = u.1 := U_Z.ι.isOpenEmbedding.injective <| by
          change (f_U ≫ U_Z.ι) yU = z.1
          rw [morphismRestrict_ι]
          exact hfy
        have hgu : g u.1 = yU := by
          rw [← hfUy]
          change (f_U ≫ inv f_U) yU = yU
          simp
        have hyU_coh : Order.coheight yU = 1 :=
          (coheight_eq_of_isOpenImmersion U_Y.ι (x := yU)).symm.trans y.2
        refine ⟨⟨yU, hyU_coh⟩, hgu, ?_⟩
        change WeilDivisor.coeff (SchemeWeilDivisor.restrictOpen U_Z K_Z) u =
          WeilDivisor.coeff (SchemeWeilDivisor.restrictOpen U_Y K_Y) ⟨yU, hyU_coh⟩
        rw [SchemeWeilDivisor.coeff_restrictOpen, SchemeWeilDivisor.coeff_restrictOpen]
        have hy_inc : SchemeWeilDivisor.openCodimensionOneInclusion U_Y ⟨yU, hyU_coh⟩ = y :=
          Subtype.ext rfl
        rw [hy_inc]
        exact hKZ z
  refine isCanonicalDivisor_of_open_iso U_Z inf_le_left hUZ_codim
    ⟨ePull.symm ≪≫ (restrictFunctor g).mapIso eKY ≪≫ canonicalSheafRestrictIso g⟩

private lemma coheight_apply_of_notMem_exceptionalLocus {W Z : Scheme.{u}} (f : W ⟶ Z) {w : W}
    (hw : w ∉ f.exceptionalLocus) : Order.coheight (f w) = Order.coheight w := by
  let wU : (f ⁻¹ᵁ f.maxIsoOpen).toScheme :=
    ⟨w, not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hw)⟩
  rw [show f w = f.maxIsoOpen.ι ((f ∣_ f.maxIsoOpen) wU) from by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl,
    coheight_eq_of_isOpenImmersion f.maxIsoOpen.ι, coheight_eq_of_isOpenImmersion (f ∣_ _),
    ← coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ f.maxIsoOpen).ι (x := wU)]
  rfl

/-- Over a perfect field $k$, for any $k$-modification $f \colon W \to Z$ between normal Noetherian
integral schemes locally of finite type over $k$ and any canonical divisor $K_Z$ on $Z$, there
exists a canonical divisor $K_W$ on $W$ compatible with $K_Z$ outside $\mathrm{Exc}(f)$. -/
theorem exists_isCompatibleCanonicalDivisor_of_perfectField {k : Type u} [Field k] [PerfectField k]
    {W Z : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    (f : W ⟶ Z) [f.IsOver (Spec (.of k))] [IsModification f]
    {K_Z : SchemeWeilDivisor Z} (hK_Z : K_Z.IsCanonicalDivisor k) :
    ∃ K_W : SchemeWeilDivisor W, SchemeWeilDivisor.IsCompatibleCanonicalDivisor k f K_Z K_W := by
  obtain ⟨K_W₀, hK_W₀⟩ := exists_isCanonicalDivisor_of_perfectField k W
  let Z_sm := (Z ↘ Spec (.of k)).smoothLocus
  let U_Z : Z.Opens := Z_sm ⊓ f.maxIsoOpen
  let U_W : W.Opens := f ⁻¹ᵁ U_Z
  have hηZ : genericPoint Z ∈ U_Z :=
    ⟨by change genericPoint Z ∈ (Z_sm : Set Z)
        rw [(Z ↘ Spec (.of k)).smoothLocus_eq_regularLocus_of_perfectField]
        exact Scheme.genericPoint_mem_regularLocus Z,
      genericPoint_mem_of_dense_opens (inferInstance : IsBirational f).dense_maxIsoOpen⟩
  have : Nonempty U_Z := ⟨⟨genericPoint Z, hηZ⟩⟩
  have : Nonempty U_W := inferInstance
  have : IsIntegral U_Z.toScheme := isIntegral_of_isOpenImmersion U_Z.ι
  have : IsIntegral U_W.toScheme := isIntegral_of_isOpenImmersion U_W.ι
  have hUW_le : U_W ≤ (W ↘ Spec (.of k)).smoothLocus :=
    preimage_smoothLocus_inf_maxIsoOpen_le f
  let _ : Scheme.Over U_Z.toScheme (Spec (.of k)) := ⟨U_Z.ι ≫ (Z ↘ Spec (.of k))⟩
  let _ : Scheme.Over U_W.toScheme (Spec (.of k)) := ⟨U_W.ι ≫ (W ↘ Spec (.of k))⟩
  let f_U : U_W.toScheme ⟶ U_Z.toScheme := f ∣_ U_Z
  have : IsIso f_U := Scheme.Hom.le_maxIsoOpen_iff.mp inf_le_right
  have hfU_over : f_U.IsOver (Spec (.of k)) := ⟨by
    change (f ∣_ U_Z) ≫ (U_Z.ι ≫ (Z ↘ Spec (.of k))) = U_W.ι ≫ (W ↘ Spec (.of k))
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc,
      CategoryTheory.comp_over f (Spec (.of k))]⟩
  have : Smooth (U_Z.toScheme ↘ Spec (.of k)) := by
    have : Smooth (Z_sm.ι ≫ (Z ↘ Spec (.of k))) := Scheme.Hom.smooth_smoothLocus_ι_comp _
    have hι : U_Z.ι ≫ (Z ↘ Spec (.of k)) =
        Z.homOfLE inf_le_left ≫ (Z_sm.ι ≫ (Z ↘ Spec (.of k))) := by
      rw [← Category.assoc, Z.homOfLE_ι]
    change Smooth (U_Z.ι ≫ (Z ↘ Spec (.of k)))
    rw [hι]; infer_instance
  let eCodim : CodimensionOnePoint U_W.toScheme ≃ CodimensionOnePoint U_Z.toScheme :=
    { toFun := fun w ↦ ⟨f_U w.1, (coheight_eq_of_isOpenImmersion f_U).trans w.2⟩
      invFun := fun z ↦ ⟨inv f_U z.1, (coheight_eq_of_isOpenImmersion (inv f_U)).trans z.2⟩
      left_inv := fun w ↦ Subtype.ext (by change (f_U ≫ inv f_U) w.1 = w.1; simp)
      right_inv := fun z ↦ Subtype.ext (by change (inv f_U ≫ f_U) z.1 = z.1; simp) }
  let D_UW : SchemeWeilDivisor U_W.toScheme :=
    WeilDivisor.pullback eCodim.injective (SchemeWeilDivisor.restrictOpen U_Z K_Z)
  let ePull : (SchemeWeilDivisor.sheaf (SchemeWeilDivisor.restrictOpen U_Z K_Z)).restrict f_U ≅
      SchemeWeilDivisor.sheaf D_UW :=
    sheafRestrictIsoOfIsOpenImmersion f_U (SchemeWeilDivisor.restrictOpen U_Z K_Z) D_UW
      fun w ↦ ⟨eCodim w, rfl, WeilDivisor.coeff_pullback eCodim.injective _ w⟩
  let eKZ := canonicalOpenSheafIso hK_Z U_Z inf_le_left
  let eKW₀ := canonicalOpenSheafIso hK_W₀ U_W hUW_le
  have hlin_UW : (WeilDivisor.OrderSystem.ofScheme U_W.toScheme).LinearlyEquivalent
      (SchemeWeilDivisor.restrictOpen U_W K_W₀) D_UW :=
    SchemeWeilDivisor.linearlyEquivalent_of_nonempty_iso_sheaf_of_isNormalScheme
      ⟨eKW₀ ≪≫ (canonicalSheafRestrictIso f_U).symm ≪≫ (restrictFunctor f_U).mapIso eKZ.symm ≪≫
        ePull⟩
  have hmem_UW : SchemeWeilDivisor.restrictOpen U_W K_W₀ - D_UW ∈
      (WeilDivisor.OrderSystem.ofScheme U_W.toScheme).principalSubgroup :=
    (WeilDivisor.OrderSystem.ofScheme U_W.toScheme).linearlyEquivalent_iff.mp hlin_UW
  rw [← SchemeWeilDivisor.map_restrictOpen_principalSubgroup U_W, AddSubgroup.mem_map] at hmem_UW
  obtain ⟨P, hP_prin, hP_res⟩ := hmem_UW
  let K_W : SchemeWeilDivisor W := K_W₀ - P
  have hlin_W : (WeilDivisor.OrderSystem.ofScheme W).LinearlyEquivalent K_W₀ K_W := by
    rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff, sub_sub_cancel]
    exact hP_prin
  have hKW_res : SchemeWeilDivisor.restrictOpen U_W K_W = D_UW := by
    dsimp only [K_W]
    rw [map_sub, hP_res, sub_sub_cancel]
  refine ⟨K_W, hK_Z, hK_W₀.of_linearlyEquivalent k hlin_W, fun w hw ↦ ?_⟩
  have hfw_max : f w.1 ∈ f.maxIsoOpen := not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hw)
  have hz_coh : Order.coheight (f w.1) = 1 :=
    (coheight_apply_of_notMem_exceptionalLocus f hw).trans w.2
  let z : CodimensionOnePoint Z := ⟨f w.1, hz_coh⟩
  have hz_UZ : z.1 ∈ U_Z := ⟨smoothLocus_codimOne_mem Z z, hfw_max⟩
  have hw_UW : w.1 ∈ U_W := hz_UZ
  let w_pt : U_W.toScheme := ⟨w.1, hw_UW⟩
  let w_U : CodimensionOnePoint U_W.toScheme :=
    ⟨w_pt, (coheight_eq_of_isOpenImmersion U_W.ι (x := w_pt)).symm.trans w.2⟩
  refine ⟨z, rfl, ?_⟩
  have hcoeff1 : K_W w = (SchemeWeilDivisor.restrictOpen U_W K_W) w_U :=
    (SchemeWeilDivisor.coeff_restrictOpen U_W K_W w_U).symm
  rw [hcoeff1, hKW_res]
  change WeilDivisor.coeff (WeilDivisor.pullback eCodim.injective
    (SchemeWeilDivisor.restrictOpen U_Z K_Z)) w_U = K_Z z
  rw [WeilDivisor.coeff_pullback, SchemeWeilDivisor.coeff_restrictOpen]
  have hinc : SchemeWeilDivisor.openCodimensionOneInclusion U_Z (eCodim w_U) = z := by
    refine Subtype.ext ?_
    change (f_U ≫ U_Z.ι) w_pt = f w.1
    rw [morphismRestrict_ι]; rfl
  rw [hinc]; rfl

private lemma ord_functionFieldMap_of_notMem_exceptionalLocus {W Z : Scheme.{u}}
    [IsIntegral W] [IsNoetherian W] [IsIntegral Z] [IsNoetherian Z]
    (f : W ⟶ Z) [IsBirational f] (g : Z.functionField) {w : W} (hw : w ∉ f.exceptionalLocus) :
    W.ord (f.functionFieldMap g) w = Z.ord g (f w) := by
  let V : Z.Opens := f.maxIsoOpen
  let V' : W.Opens := f ⁻¹ᵁ V
  have hfwV : f w ∈ V := not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hw)
  have : Nonempty V := ⟨⟨f w, hfwV⟩⟩
  have : Nonempty V' := ⟨⟨w, hfwV⟩⟩
  have : IsDominant V.ι := isDominant_of_isOpenImmersion_integral V.ι
  have : IsDominant V'.ι := isDominant_of_isOpenImmersion_integral V'.ι
  let fV : V'.toScheme ⟶ V.toScheme := f ∣_ V
  have := f.isIso_morphismRestrict_maxIsoOpen
  let w' : V'.toScheme := ⟨w, hfwV⟩
  have hsq : fV ≫ V.ι = V'.ι ≫ f := morphismRestrict_ι f V
  have hpt : V.ι (fV w') = f w := by change (fV ≫ V.ι) w' = f w; rw [hsq]; rfl
  have hcongr : ∀ {f₁ f₂ : V'.toScheme ⟶ Z} [IsDominant f₁] [IsDominant f₂],
      f₁ = f₂ → f₁.functionFieldMap g = f₂.functionFieldMap g := by rintro _ _ _ _ rfl; rfl
  have h2 : V'.ι.functionFieldMap (f.functionFieldMap g) =
      fV.functionFieldMap (V.ι.functionFieldMap g) := by
    have ha : (V'.ι ≫ f).functionFieldMap g = V'.ι.functionFieldMap (f.functionFieldMap g) := by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl
    have hb : (fV ≫ V.ι).functionFieldMap g = fV.functionFieldMap (V.ι.functionFieldMap g) := by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl
    rw [← ha, ← hb]; exact hcongr hsq.symm
  have hw_eq : V'.ι w' = w := rfl
  rw [← hw_eq, ← Scheme.ord_functionFieldMap V'.ι (f.functionFieldMap g) w', h2,
    Scheme.ord_functionFieldMap fV (V.ι.functionFieldMap g) w',
    Scheme.ord_functionFieldMap V.ι g (fV w'), hpt, hw_eq]

/-- Over a perfect field $k$, a compatible canonical divisor $K_W$ on a modification
$f \colon W \to Z$ between normal Noetherian integral schemes locally of finite type over $k$ is
uniquely determined by $K_Z$. -/
theorem eq_of_isCompatibleCanonicalDivisor {k : Type u} [Field k] [PerfectField k]
    {W Z : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    {f : W ⟶ Z} [IsModification f]
    {K_Z : SchemeWeilDivisor Z} {K_W K'_W : SchemeWeilDivisor W}
    (h₁ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k f K_Z K_W)
    (h₂ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k f K_Z K'_W) :
    K_W = K'_W := by
  let W_sm := (W ↘ Spec (.of k)).smoothLocus
  have : Nonempty W_sm := nonempty_smoothLocus_of_perfectField k W
  have : IsIntegral W_sm.toScheme := isIntegral_of_isOpenImmersion W_sm.ι
  let e₁ := canonicalOpenSheafIso h₁.2.1 W_sm le_rfl
  let e₂ := canonicalOpenSheafIso h₂.2.1 W_sm le_rfl
  have hlin_sm : (WeilDivisor.OrderSystem.ofScheme W_sm.toScheme).LinearlyEquivalent
      (SchemeWeilDivisor.restrictOpen W_sm K'_W) (SchemeWeilDivisor.restrictOpen W_sm K_W) :=
    SchemeWeilDivisor.linearlyEquivalent_of_nonempty_iso_sheaf_of_isNormalScheme ⟨e₂ ≪≫ e₁.symm⟩
  have hcl_W : (WeilDivisor.OrderSystem.ofScheme W).divisorClass K'_W =
      (WeilDivisor.OrderSystem.ofScheme W).divisorClass K_W :=
    (SchemeWeilDivisor.restrictClassGroupEquivOfForallMem W_sm
      (smoothLocus_codimOne_mem W)).injective <| by
      rw [SchemeWeilDivisor.restrictClassGroupEquivOfForallMem_apply,
        SchemeWeilDivisor.restrictClassGroupEquivOfForallMem_apply,
        SchemeWeilDivisor.restrictClassGroup_divisorClass,
        SchemeWeilDivisor.restrictClassGroup_divisorClass,
        WeilDivisor.OrderSystem.divisorClass_eq_iff]
      exact hlin_sm
  have hlin_W : (WeilDivisor.OrderSystem.ofScheme W).LinearlyEquivalent K'_W K_W :=
    (WeilDivisor.OrderSystem.divisorClass_eq_iff _).mp hcl_W
  obtain ⟨g_add, hg_div⟩ :=
    (WeilDivisor.OrderSystem.linearlyEquivalent_iff_exists_principalDivisor _).mp hlin_W
  let g_W : W.functionFieldˣ := Additive.toMul g_add
  let eK : Z.functionField ≃+* W.functionField := IsBirational.functionFieldRingEquiv f
  let g_Z : Z.functionFieldˣ := (Units.mapEquiv eK.toMulEquiv).symm g_W
  have hg_map : f.functionFieldMap (g_Z : Z.functionField) = (g_W : W.functionField) :=
    IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f (g_W : W.functionField)
  have hord_Z : ∀ z : CodimensionOnePoint Z, (z : Z) ∈ (⊤ : Z.Opens) →
      Z.ord (g_Z : Z.functionField) z = 0 := by
    intro z _
    have hz_max : (z : Z) ∈ f.maxIsoOpen := mem_maxIsoOpen_of_coheight_eq_one f z
    let u_w : (f ⁻¹ᵁ f.maxIsoOpen).toScheme := inv (f ∣_ f.maxIsoOpen) ⟨z.1, hz_max⟩
    have hfw : f u_w.1 = z.1 := by
      have h := congrArg (fun h' : (f.maxIsoOpen).toScheme ⟶ Z ↦ h' ⟨z.1, hz_max⟩)
        (by rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] :
          inv (f ∣_ f.maxIsoOpen) ≫ (f ∣_ f.maxIsoOpen) ≫ f.maxIsoOpen.ι = f.maxIsoOpen.ι)
      rwa [morphismRestrict_ι] at h
    have hw_notExc : u_w.1 ∉ f.exceptionalLocus := by
      rw [Scheme.Hom.mem_exceptionalLocus_iff, hfw, not_not]; exact hz_max
    have hw_coh : Order.coheight u_w.1 = 1 :=
      (coheight_apply_of_notMem_exceptionalLocus f hw_notExc).symm.trans (hfw.symm ▸ z.2)
    let w_z : CodimensionOnePoint W := ⟨u_w.1, hw_coh⟩
    obtain ⟨z₁, hfz₁, hKW₁⟩ := h₁.2.2 w_z hw_notExc
    obtain ⟨z₂, hfz₂, hKW₂⟩ := h₂.2.2 w_z hw_notExc
    have hz₁ : z₁ = z := Subtype.ext (hfz₁.symm.trans hfw)
    have hz₂ : z₂ = z := Subtype.ext (hfz₂.symm.trans hfw)
    have hdiff0 : WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme W).principalDivisor g_add)
        w_z = 0 := by
      rw [hg_div, WeilDivisor.coeff_sub]
      change K'_W w_z - K_W w_z = 0
      rw [hKW₁, hKW₂, hz₁, hz₂, sub_self]
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply] at hdiff0
    rw [← hfw,
      ← ord_functionFieldMap_of_notMem_exceptionalLocus f (g_Z : Z.functionField) hw_notExc,
      hg_map]
    exact hdiff0
  have : Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z, trivial⟩⟩
  have : Nonempty (f ⁻¹ᵁ (⊤ : Z.Opens)) := inferInstance
  obtain ⟨u_Z, hu_Z⟩ := Scheme.exists_unit_germToFunctionField_of_isNormalScheme (U := ⊤) hord_Z
  let u_W : Γ(W, f ⁻¹ᵁ (⊤ : Z.Opens))ˣ := Units.map (f.app ⊤).hom.toMonoidHom u_Z
  have hu_W : W.germToFunctionField (f ⁻¹ᵁ ⊤) (u_W : Γ(W, f ⁻¹ᵁ ⊤)) =
      (g_W : W.functionField) := by
    have hff := ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap ⊤)
      (u_Z : Γ(Z, ⊤))
    simp only [CommRingCat.comp_apply] at hff
    exact hff.symm.trans ((congrArg f.functionFieldMap.hom hu_Z).trans hg_map)
  have hprin0 : (WeilDivisor.OrderSystem.ofScheme W).principalDivisor g_add = 0 := by
    ext w
    change WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme W).principalDivisor g_add) w = 0
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply]
    exact (Scheme.mem_range_regularUnitToFunctionField_iff_forall_ord_eq_zero
      (U := f ⁻¹ᵁ (⊤ : Z.Opens)) g_W).mp ⟨u_W, hu_W⟩ w trivial
  exact (sub_eq_zero.mp (hg_div.symm.trans hprin0)).symm

end CanonicalDivisorsPerfectField

/-! ### Part 3: Crepant Modifications, Klt Descent, and Log Canonical Models -/

section CrepantModification

private lemma notMem_exceptionalLocus_left_of_comp {W' Y Z : Scheme.{u}}
    (p : W' ⟶ Y) (f : Y ⟶ Z) {w' : W'}
    (hw'_pf : w' ∉ (p ≫ f).exceptionalLocus) (hpw'_f : p w' ∉ f.exceptionalLocus) :
    w' ∉ p.exceptionalLocus := by
  let V_Z : Z.Opens := (p ≫ f).maxIsoOpen ⊓ f.maxIsoOpen
  have hmem_VZ : f (p w') ∈ V_Z :=
    ⟨not_not.mp (((p ≫ f).mem_exceptionalLocus_iff).not.mp hw'_pf),
      not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hpw'_f)⟩
  have hiso_pf : IsIso ((p ≫ f) ∣_ V_Z) := Scheme.Hom.le_maxIsoOpen_iff.mp inf_le_left
  have hiso_f : IsIso (f ∣_ V_Z) := Scheme.Hom.le_maxIsoOpen_iff.mp inf_le_right
  have : IsIso ((p ∣_ (f ⁻¹ᵁ V_Z)) ≫ (f ∣_ V_Z)) :=
    morphismRestrict_comp p f V_Z ▸ hiso_pf
  have hiso_p : IsIso (p ∣_ (f ⁻¹ᵁ V_Z)) :=
    IsIso.of_isIso_comp_right (p ∣_ (f ⁻¹ᵁ V_Z)) (f ∣_ V_Z)
  have hle : f ⁻¹ᵁ V_Z ≤ p.maxIsoOpen := p.le_maxIsoOpen_iff.mpr hiso_p
  rw [p.mem_exceptionalLocus_iff, not_not]
  exact hle hmem_VZ

private lemma isCompatibleCanonicalDivisor_comp {k : Type u} [Field k]
    {W' W Z : Scheme.{u}} [Scheme.Over W' (Spec (.of k))] [Scheme.Over W (Spec (.of k))]
    [Scheme.Over Z (Spec (.of k))]
    [IsIntegral W'] [IsNormalScheme W'] [IsNoetherian W'] [LocallyOfFiniteType (W' ↘ Spec (.of k))]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    {q : W' ⟶ W} {g : W ⟶ Z} [IsModification g]
    {K_Z : SchemeWeilDivisor Z} {K_W : SchemeWeilDivisor W} {K_W' : SchemeWeilDivisor W'}
    (hg : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k g K_Z K_W)
    (hq : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k q K_W K_W') :
    SchemeWeilDivisor.IsCompatibleCanonicalDivisor k (q ≫ g) K_Z K_W' := by
  refine ⟨hg.1, hq.2.1, fun w' hw' ↦ ?_⟩
  have hz_coh : Order.coheight ((q ≫ g) w'.1) = 1 :=
    (coheight_apply_of_notMem_exceptionalLocus (q ≫ g) hw').trans w'.2
  let z : CodimensionOnePoint Z := ⟨(q ≫ g) w'.1, hz_coh⟩
  have hqw'_notExc : q w'.1 ∉ g.exceptionalLocus := by
    rw [g.mem_exceptionalLocus_iff, not_not]
    exact mem_maxIsoOpen_of_coheight_eq_one g z
  have hw'_notExc : w'.1 ∉ q.exceptionalLocus :=
    notMem_exceptionalLocus_left_of_comp q g hw' hqw'_notExc
  obtain ⟨w, hqw, hKW'⟩ := hq.2.2 w' hw'_notExc
  obtain ⟨z₀, hgz₀, hKW⟩ := hg.2.2 w (hqw ▸ hqw'_notExc)
  have hzz₀ : z₀ = z := Subtype.ext (hgz₀.symm.trans (by change g (w : W) = g (q w'.1); rw [hqw]))
  exact ⟨z, rfl, hKW'.trans (hKW.trans (congrArg K_Z hzz₀))⟩

private lemma pullbackRCartier_congr_divisor {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsDominant f] {D₁ D₂ : SchemeRealWeilDivisor Z} (hEq : D₁ = D₂)
    (h₁ : SchemeRealWeilDivisor.IsRCartier D₁) (h₂ : SchemeRealWeilDivisor.IsRCartier D₂) :
    SchemeRealWeilDivisor.pullbackRCartier f D₁ h₁ =
      SchemeRealWeilDivisor.pullbackRCartier f D₂ h₂ := by
  subst hEq
  exact SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f h₁ h₂.choose_spec

private lemma pullbackRCartier_congr_hom {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNoetherian Z]
    {f₁ f₂ : Y ⟶ Z} [IsDominant f₁] [IsDominant f₂] (hf : f₁ = f₂)
    (D : SchemeRealWeilDivisor Z) (hD : SchemeRealWeilDivisor.IsRCartier D) :
    SchemeRealWeilDivisor.pullbackRCartier f₁ D hD =
      SchemeRealWeilDivisor.pullbackRCartier f₂ D hD := by
  subst hf
  rfl

/-- **Crepant Modification Descent of Klt Singularities**: over a perfect field $k$, if
$f \colon Y \to Z$ is a $k$-modification between separated normal Noetherian integral varieties,
$(Y, \Delta_Y)$ is Kawamata log terminal, $K_Z = f_* K_Y$, and $K_Z + f_* \Delta_Y$ is
$\mathbb{R}$-Cartier with $f^*(K_Z + f_* \Delta_Y) = K_Y + \Delta_Y$, then $(Z, f_* \Delta_Y)$ is
also Kawamata log terminal. -/
theorem isKlt_of_crepant_modification {k : Type u} [Field k] [PerfectField k]
    {Y Z : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [Z.IsSeparated]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    (f : Y ⟶ Z) [f.IsOver (Spec (.of k))] [IsModification f]
    {K_Y : SchemeWeilDivisor Y} {Δ_Y : SchemeRealWeilDivisor Y}
    (hklt : SchemeWeilDivisor.IsKlt k K_Y Δ_Y)
    {K_Z : SchemeWeilDivisor Z}
    (hKZ : ∀ z : CodimensionOnePoint Z,
      K_Z z = K_Y ((isBirationalContraction_toRationalMap_of_isModification f).codimOneMap z))
    (hRC_Z : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Z +
      SchemeRealWeilDivisor.birationalPushforward f.toRationalMap
        (isBirationalContraction_toRationalMap_of_isModification f) Δ_Y))
    (hcrepant : SchemeRealWeilDivisor.pullbackRCartier f
      (WeilDivisor.toRealWeilDivisor K_Z +
        SchemeRealWeilDivisor.birationalPushforward f.toRationalMap
          (isBirationalContraction_toRationalMap_of_isModification f) Δ_Y) hRC_Z =
      WeilDivisor.toRealWeilDivisor K_Y + Δ_Y) :
    SchemeWeilDivisor.IsKlt k K_Z
      (SchemeRealWeilDivisor.birationalPushforward f.toRationalMap
        (isBirationalContraction_toRationalMap_of_isModification f) Δ_Y) := by
  let hf_bc := isBirationalContraction_toRationalMap_of_isModification f
  let Δ_Z := SchemeRealWeilDivisor.birationalPushforward f.toRationalMap hf_bc Δ_Y
  obtain ⟨hK_Y, hΔ_Y, hRC_Y, hall_Y⟩ := hklt
  have hK_Z : K_Z.IsCanonicalDivisor k :=
    isCanonicalDivisor_pushforward_of_isModification f hK_Y hKZ
  have hΔ_Z : 0 ≤ Δ_Z := fun z ↦ hΔ_Y (hf_bc.codimOneMap z)
  refine ⟨hK_Z, hΔ_Z, hRC_Z, fun W _ _ _ _ _ g _ _ K_W hcompat_W w ↦ ?_⟩
  obtain ⟨W', _, _, _, _, _, p, _, _, q, _, _, hpq⟩ := exists_common_modification_over k f g
  have : IsModification (p ≫ f) := IsBirational.isModification (p ≫ f)
  have : IsModification (q ≫ g) := IsBirational.isModification (q ≫ g)
  obtain ⟨K_W'₁, hcompat_p⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField p hK_Y
  obtain ⟨K_W'₂, hcompat_q⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField q hcompat_W.2.1
  have hcompat_f : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k f K_Z K_Y := by
    refine ⟨hK_Z, hK_Y, fun y hy ↦ ?_⟩
    have hz_coh : Order.coheight (f y.1) = 1 :=
      (coheight_apply_of_notMem_exceptionalLocus f hy).trans y.2
    let z : CodimensionOnePoint Z := ⟨f y.1, hz_coh⟩
    obtain ⟨hy₀, hfy₀⟩ := codimOneMap_toRationalMap_of_isModification f z
    have hy_max : y.1 ∈ f ⁻¹ᵁ f.maxIsoOpen :=
      not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)
    have hy₀_max : (hf_bc.codimOneMap z : Y) ∈ f ⁻¹ᵁ f.maxIsoOpen :=
      not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy₀)
    have heq_sub : (⟨y.1, hy_max⟩ : (f ⁻¹ᵁ f.maxIsoOpen).toScheme) =
        ⟨(hf_bc.codimOneMap z).1, hy₀_max⟩ := by
      apply (f ∣_ f.maxIsoOpen).isOpenEmbedding.injective
      apply f.maxIsoOpen.ι.isOpenEmbedding.injective
      change ((f ∣_ f.maxIsoOpen) ≫ f.maxIsoOpen.ι) _ =
        ((f ∣_ f.maxIsoOpen) ≫ f.maxIsoOpen.ι) _
      rw [morphismRestrict_ι]
      exact hfy₀.symm
    have hval : y.1 = (hf_bc.codimOneMap z).1 := Subtype.mk.inj heq_sub
    have hy_eq : y = hf_bc.codimOneMap z := Subtype.ext hval
    exact ⟨z, rfl, (congrArg K_Y hy_eq).trans (hKZ z).symm⟩
  have hcompat_pf₁ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k (p ≫ f) K_Z K_W'₁ :=
    isCompatibleCanonicalDivisor_comp hcompat_f hcompat_p
  have hcompat_qg₂ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k (q ≫ g) K_Z K_W'₂ :=
    isCompatibleCanonicalDivisor_comp hcompat_W hcompat_q
  have hcompat_pf₂ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k (p ≫ f) K_Z K_W'₂ :=
    hpq.symm ▸ hcompat_qg₂
  have hKW'_eq : K_W'₁ = K_W'₂ := eq_of_isCompatibleCanonicalDivisor hcompat_pf₁ hcompat_pf₂
  have hw_max : (w : W) ∈ q.maxIsoOpen := mem_maxIsoOpen_of_coheight_eq_one q w
  let u_w' : (q ⁻¹ᵁ q.maxIsoOpen).toScheme := inv (q ∣_ q.maxIsoOpen) ⟨w.1, hw_max⟩
  have hqw' : q u_w'.1 = w.1 := by
    have h := congrArg (fun h' : q.maxIsoOpen.toScheme ⟶ W ↦ h' ⟨w.1, hw_max⟩)
      (by rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] :
        inv (q ∣_ q.maxIsoOpen) ≫ (q ∣_ q.maxIsoOpen) ≫ q.maxIsoOpen.ι = q.maxIsoOpen.ι)
    rwa [morphismRestrict_ι] at h
  have hw'_notExc : u_w'.1 ∉ q.exceptionalLocus := by
    rw [Scheme.Hom.mem_exceptionalLocus_iff, hqw', not_not]; exact hw_max
  have hw'_coh : Order.coheight u_w'.1 = 1 :=
    (coheight_apply_of_notMem_exceptionalLocus q hw'_notExc).symm.trans (hqw'.symm ▸ w.2)
  let w' : CodimensionOnePoint W' := ⟨u_w'.1, hw'_coh⟩
  obtain ⟨w₀, hqw₀, hKW'₂_val⟩ := hcompat_q.2.2 w' hw'_notExc
  have hww₀ : w₀ = w := Subtype.ext (hqw₀.symm.trans hqw')
  have hKW_eq : K_W w = K_W'₁ w' := by
    rw [hKW'_eq, hKW'₂_val, hww₀]
  have hpb_eq : SchemeRealWeilDivisor.pullbackRCartier g
        (WeilDivisor.toRealWeilDivisor K_Z + Δ_Z) hRC_Z w =
      SchemeRealWeilDivisor.pullbackRCartier p
        (WeilDivisor.toRealWeilDivisor K_Y + Δ_Y) hRC_Y w' := by
    have h1 := pullbackRCartier_apply_of_notMem_exceptionalLocus q
      (SchemeRealWeilDivisor.isRCartier_pullbackRCartier g _ hRC_Z)
      (y := w') hw'_notExc (z := w) hqw'
    rw [← h1, ← SchemeRealWeilDivisor.pullbackRCartier_comp q g _ hRC_Z,
      pullbackRCartier_congr_hom hpq.symm,
      SchemeRealWeilDivisor.pullbackRCartier_comp p f _ hRC_Z,
      pullbackRCartier_congr_divisor p hcrepant _ hRC_Y]
  have hld_eq : SchemeWeilDivisor.logDiscrepancy g K_Z Δ_Z hRC_Z K_W w =
      SchemeWeilDivisor.logDiscrepancy p K_Y Δ_Y hRC_Y K_W'₁ w' := by
    simp only [SchemeWeilDivisor.logDiscrepancy_def, Finsupp.coe_sub, Pi.sub_apply,
      WeilDivisor.toRealWeilDivisor_apply, hKW_eq, hpb_eq]
  rw [hld_eq]
  exact hall_Y W' p K_W'₁ hcompat_p w'

private lemma toRationalMap_isOver {S Y Z : Scheme.{u}} [Scheme.Over Y S] [Scheme.Over Z S]
    (f : Y ⟶ Z) [f.IsOver S] : f.toRationalMap.IsOver (Y ↘ S) (Z ↘ S) :=
  ⟨⟨f.toPartialMap, f.isOver_toPartialMap (CategoryTheory.comp_over f S), rfl⟩⟩

/-- **Log Canonical Model from a Log Minimal Model and a Crepant Modification**: over a perfect
field $k$, given a log minimal model $\varphi \colon X \dashrightarrow Y$ of $(X, \Delta)$ and a
$k$-modification $f \colon Y \to Z$ between separated normal Noetherian integral varieties with
$K_Z = f_* K_Y$ such that $K_Z + (f \circ \varphi)_* \Delta$ is $\mathbb{R}$-ample and pulls back
along $f$ to $K_Y + \varphi_* \Delta$, the composite rational map
$f \circ \varphi \colon X \dashrightarrow Z$ is a log canonical model of $(X, \Delta)$. -/
theorem isLogCanonicalModel_of_logMinimalModel_and_crepant_modification
    {k : Type u} [Field k] [PerfectField k]
    {X Y Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [Scheme.Over Z (Spec (.of k))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [X.IsSeparated]
    [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [Z.IsSeparated]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    {K_X : SchemeWeilDivisor X} {Δ : SchemeRealWeilDivisor X}
    {φ : X ⤏ Y} [φ.IsBirational] (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    {K_Y : SchemeWeilDivisor Y} (hmm : SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y)
    (f : Y ⟶ Z) [f.IsOver (Spec (.of k))] [IsModification f]
    {K_Z : SchemeWeilDivisor Z}
    (hKZ : ∀ z : CodimensionOnePoint Z,
      K_Z z = K_Y ((isBirationalContraction_toRationalMap_of_isModification f).codimOneMap z))
    (hRC_Z : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Z +
      SchemeRealWeilDivisor.birationalPushforward (φ.comp f.toRationalMap)
        (isBirationalContraction_comp hφ
          (isBirationalContraction_toRationalMap_of_isModification f)) Δ))
    (hamp : SchemeRealWeilDivisor.IsRAmple (WeilDivisor.toRealWeilDivisor K_Z +
      SchemeRealWeilDivisor.birationalPushforward (φ.comp f.toRationalMap)
        (isBirationalContraction_comp hφ
          (isBirationalContraction_toRationalMap_of_isModification f)) Δ))
    (hcrepant : SchemeRealWeilDivisor.pullbackRCartier f
      (WeilDivisor.toRealWeilDivisor K_Z +
        SchemeRealWeilDivisor.birationalPushforward (φ.comp f.toRationalMap)
          (isBirationalContraction_comp hφ
            (isBirationalContraction_toRationalMap_of_isModification f)) Δ) hRC_Z =
      WeilDivisor.toRealWeilDivisor K_Y +
        SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) :
    SchemeWeilDivisor.IsLogCanonicalModel k K_X Δ (φ.comp f.toRationalMap) K_Z := by
  obtain ⟨hover_φ, hK_X, hK_Y, hΔ, _, hφ', hKY_eq, _, hneg⟩ := hmm
  let hf_bc := isBirationalContraction_toRationalMap_of_isModification f
  let hψ := isBirationalContraction_comp hφ hf_bc
  have hK_Z : K_Z.IsCanonicalDivisor k :=
    isCanonicalDivisor_pushforward_of_isModification f hK_Y hKZ
  have hKZ_eq : ∀ z : CodimensionOnePoint Z, K_Z z = K_X (hψ.codimOneMap z) := fun z ↦ by
    rw [hKZ z, hKY_eq, ← codimOneMap_comp hφ hf_bc z]
  obtain ⟨hRC_X, hRC_Y, ⟨W₁, _, _, _, _, _, p₁, _, _, q₁, _, _, hres₁⟩, hall_φ⟩ :=
    hneg.isNonpositivity k
  refine ⟨Scheme.RationalMap.isOver_comp φ hover_φ f.toRationalMap (toRationalMap_isOver f),
    hK_X, hK_Z, hΔ, hψ, hKZ_eq, hamp, hRC_X, hRC_Z, ?_, ?_⟩
  · have : IsModification (q₁ ≫ f) := IsBirational.isModification (q₁ ≫ f)
    refine ⟨W₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      p₁, inferInstance, inferInstance, q₁ ≫ f, inferInstance, this, ?_⟩
    exact (Scheme.RationalMap.comp_assoc _ _ _).symm.trans
      ((Scheme.RationalMap.comp_congr_left hres₁ _).trans
        (Scheme.Hom.toRationalMap_comp q₁ f).symm)
  · intro W _ _ _ _ _ p _ _ q _ _ hpq
    obtain ⟨W', _, _, _, _, _, a, _, _, b, _, _, hab⟩ := exists_common_modification_over k p₁ p
    have : IsModification (a ≫ p₁) := IsBirational.isModification (a ≫ p₁)
    have : IsModification (a ≫ q₁) := IsBirational.isModification (a ≫ q₁)
    have : IsModification (b ≫ p) := IsBirational.isModification (b ≫ p)
    have ha_res : (a ≫ p₁).toRationalMap.comp φ = (a ≫ q₁).toRationalMap :=
      calc
        (a ≫ p₁).toRationalMap.comp φ
          = (a.toRationalMap.comp p₁.toRationalMap).comp φ :=
            Scheme.RationalMap.comp_congr_left (Scheme.Hom.toRationalMap_comp a p₁) φ
        _ = a.toRationalMap.comp (p₁.toRationalMap.comp φ) :=
            Scheme.RationalMap.comp_assoc _ _ _
        _ = a.toRationalMap.comp q₁.toRationalMap := congrArg _ hres₁
        _ = (a ≫ q₁).toRationalMap := (Scheme.Hom.toRationalMap_comp a q₁).symm
    have hqf : (a ≫ q₁) ≫ f = b ≫ q := by
      apply Scheme.Hom.toRationalMap_injective
      calc
        ((a ≫ q₁) ≫ f).toRationalMap
          = (a ≫ q₁).toRationalMap.comp f.toRationalMap :=
            Scheme.Hom.toRationalMap_comp (a ≫ q₁) f
        _ = ((a ≫ p₁).toRationalMap.comp φ).comp f.toRationalMap :=
            Scheme.RationalMap.comp_congr_left ha_res.symm f.toRationalMap
        _ = ((b ≫ p).toRationalMap.comp φ).comp f.toRationalMap :=
            Scheme.RationalMap.comp_congr_left
              (Scheme.RationalMap.comp_congr_left (congrArg Scheme.Hom.toRationalMap hab) φ)
              f.toRationalMap
        _ = ((b.toRationalMap.comp p.toRationalMap).comp φ).comp f.toRationalMap :=
            Scheme.RationalMap.comp_congr_left
              (Scheme.RationalMap.comp_congr_left (Scheme.Hom.toRationalMap_comp b p) φ)
              f.toRationalMap
        _ = (b.toRationalMap.comp (p.toRationalMap.comp φ)).comp f.toRationalMap :=
            Scheme.RationalMap.comp_congr_left (Scheme.RationalMap.comp_assoc _ _ _) _
        _ = b.toRationalMap.comp ((p.toRationalMap.comp φ).comp f.toRationalMap) :=
            Scheme.RationalMap.comp_assoc _ _ _
        _ = b.toRationalMap.comp (p.toRationalMap.comp (φ.comp f.toRationalMap)) :=
            congrArg _ (Scheme.RationalMap.comp_assoc _ _ _)
        _ = b.toRationalMap.comp q.toRationalMap := congrArg _ hpq
        _ = (b ≫ q).toRationalMap := (Scheme.Hom.toRationalMap_comp b q).symm
    have hle_W' := hall_φ W' (a ≫ p₁) (a ≫ q₁) ha_res
    let D_X := WeilDivisor.toRealWeilDivisor K_X + Δ
    let D_Z := WeilDivisor.toRealWeilDivisor K_Z +
      SchemeRealWeilDivisor.birationalPushforward (φ.comp f.toRationalMap) hψ Δ
    have hlhs : SchemeRealWeilDivisor.pullbackRCartier (a ≫ q₁)
          (WeilDivisor.toRealWeilDivisor K_Y +
            SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) hRC_Y =
        SchemeRealWeilDivisor.pullbackRCartier b
          (SchemeRealWeilDivisor.pullbackRCartier q D_Z hRC_Z)
          (SchemeRealWeilDivisor.isRCartier_pullbackRCartier q D_Z hRC_Z) := by
      rw [pullbackRCartier_congr_divisor (a ≫ q₁) hcrepant.symm hRC_Y
          (SchemeRealWeilDivisor.isRCartier_pullbackRCartier f D_Z hRC_Z),
        ← SchemeRealWeilDivisor.pullbackRCartier_comp (a ≫ q₁) f D_Z hRC_Z,
        pullbackRCartier_congr_hom hqf,
        SchemeRealWeilDivisor.pullbackRCartier_comp b q D_Z hRC_Z]
    have hrhs : SchemeRealWeilDivisor.pullbackRCartier (a ≫ p₁) D_X hRC_X =
        SchemeRealWeilDivisor.pullbackRCartier b
          (SchemeRealWeilDivisor.pullbackRCartier p D_X hRC_X)
          (SchemeRealWeilDivisor.isRCartier_pullbackRCartier p D_X hRC_X) := by
      rw [pullbackRCartier_congr_hom hab,
        SchemeRealWeilDivisor.pullbackRCartier_comp b p D_X hRC_X]
    rw [hlhs, hrhs] at hle_W'
    exact (pullbackRCartier_le_iff_of_isModification b
      (SchemeRealWeilDivisor.isRCartier_pullbackRCartier q D_Z hRC_Z)
      (SchemeRealWeilDivisor.isRCartier_pullbackRCartier p D_X hRC_X)).mp hle_W'

end CrepantModification

end

end AlgebraicGeometry
