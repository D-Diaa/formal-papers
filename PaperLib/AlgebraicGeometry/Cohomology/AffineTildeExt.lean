module

public import PaperLib.AlgebraicGeometry.Cohomology.ExtCohomologyEquiv
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Affine `Ext` Comparison for Associated Sheaves `M~`

For a commutative ring `R`, an `R`-module `M`, and an `𝒪_{Spec R}`-module `N`, the exact functor
`tilde.functor R : ModuleCat R ⥤ (Spec R).Modules` composed with the counit `N.fromTildeΓ`
induces an additive comparison map

`tildeExtAddHom M N r : Ext^r_R(M, Γ(N)) →+ Ext^r_{Spec R}(M~, N)`.

We establish:
1. Naturality in both arguments, compatibility with connecting morphisms of short exact sequences,
   and `R`-scalar compatibility via `globalSectionsSmul`.
2. Bijectivity (`tildeExtAddHom_bijective` / `tildeExtAddEquiv`) when `R` is a Noetherian
   `k`-algebra over a field `k`, `M` is finitely generated, and `N` is quasi-coherent.
3. Base-change compatibility (`tildeExtAddHom_baseChange`) along any flat ring homomorphism
   `φ : R ⟶ S` whose spectrum map `Spec.map φ` is an open immersion.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry.SerreDualityProof

universe u

namespace AlgebraicGeometry.SerreDualityProof

section TildeExt

variable {R : CommRingCat.{u}}

/-- Counit `Γ(N)~ ⟶ N` with exact domain `(tilde.functor R).obj (moduleSpecΓFunctor.obj N)`
and codomain `N`. -/
abbrev fromTildeΓHom (N : (Spec R).Modules) :
    (tilde.functor R).obj ((moduleSpecΓFunctor (R := R)).obj N) ⟶ N :=
  (Scheme.Modules.fromTildeΓNatTrans (R := R)).app N

/-- Canonical comparison map `Ext^r_R(M, Γ(N)) →+ Ext^r_{Spec R}(M~, N)` induced by
the exact functor `tilde.functor R` and the counit `N.fromTildeΓ`. -/
def tildeExtAddHom (M : ModuleCat.{u} R) (N : (Spec R).Modules) (r : ℕ) :
    Ext.{u} M ((moduleSpecΓFunctor (R := R)).obj N) r →+ Ext.{u} (tilde M) N r :=
  ((Ext.mk₀ (fromTildeΓHom N)).postcomp (tilde M) (add_zero r)).comp
    ((tilde.functor R).mapExtAddHom M ((moduleSpecΓFunctor (R := R)).obj N) r)

lemma tildeExtAddHom_apply (M : ModuleCat.{u} R) (N : (Spec R).Modules) (r : ℕ)
    (e : Ext.{u} M ((moduleSpecΓFunctor (R := R)).obj N) r) :
    tildeExtAddHom M N r e =
      (e.mapExactFunctor (tilde.functor R)).comp (Ext.mk₀ (fromTildeΓHom N)) (add_zero r) := by
  rfl

@[simp]
lemma tildeExtAddHom_mk₀ (M : ModuleCat.{u} R) (N : (Spec R).Modules)
    (f : M ⟶ (moduleSpecΓFunctor (R := R)).obj N) :
    tildeExtAddHom M N 0 (Ext.mk₀ f) =
      Ext.mk₀ ((tilde.functor R).map f ≫ fromTildeΓHom N) := by
  rw [tildeExtAddHom_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

lemma tildeExtAddHom_bijective_zero (M : ModuleCat.{u} R) (N : (Spec R).Modules) :
    Function.Bijective (tildeExtAddHom M N 0) := by
  have heq : ⇑(tildeExtAddHom M N 0) =
      ⇑Ext.homEquiv₀.symm ∘ ⇑((tilde.adjunction (R := R)).homEquiv M N).symm ∘
        ⇑Ext.homEquiv₀ := by
    funext e
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M ((moduleSpecΓFunctor (R := R)).obj N)).2 e
    rw [Function.comp_apply, Function.comp_apply, tildeExtAddHom_mk₀]
    have h0 : Ext.homEquiv₀ (Ext.mk₀ f) = f := Ext.homEquiv₀.apply_symm_apply f
    rw [h0]
    rfl
  rw [heq]
  exact Ext.homEquiv₀.symm.bijective.comp
    (((tilde.adjunction (R := R)).homEquiv M N).symm.bijective.comp Ext.homEquiv₀.bijective)

lemma tildeExtAddHom_precomp {M' M : ModuleCat.{u} R} (g : M' ⟶ M)
    (N : (Spec R).Modules) (r : ℕ)
    (e : Ext.{u} M ((moduleSpecΓFunctor (R := R)).obj N) r) :
    tildeExtAddHom M' N r ((Ext.mk₀ g).comp e (zero_add r)) =
      (Ext.mk₀ (tilde.map g)).comp (tildeExtAddHom M N r e) (zero_add r) := by
  rw [tildeExtAddHom_apply, tildeExtAddHom_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc _ _ _ (zero_add r) (add_zero r) (by omega)]
  rfl

lemma tildeExtAddHom_postcomp (M : ModuleCat.{u} R) {N N' : (Spec R).Modules} (h : N ⟶ N')
    (r : ℕ) (e : Ext.{u} M ((moduleSpecΓFunctor (R := R)).obj N) r) :
    tildeExtAddHom M N' r
        (e.comp (Ext.mk₀ ((moduleSpecΓFunctor (R := R)).map h)) (add_zero r)) =
      (tildeExtAddHom M N r e).comp (Ext.mk₀ h) (add_zero r) := by
  change ((e.comp (Ext.mk₀ ((moduleSpecΓFunctor (R := R)).map h)) (add_zero r)).mapExactFunctor
      (tilde.functor R)).comp (Ext.mk₀ (fromTildeΓHom N')) (add_zero r) =
    ((e.mapExactFunctor (tilde.functor R)).comp (Ext.mk₀ (fromTildeΓHom N)) (add_zero r)).comp
      (Ext.mk₀ h) (add_zero r)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r),
    Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r),
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  have hnat : (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map h) ≫ fromTildeΓHom N' =
      fromTildeΓHom N ≫ h :=
    (Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality h
  rw [hnat]

lemma tildeExtAddHom_extClass_comp {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (N : (Spec R).Modules) (r : ℕ)
    (e : Ext.{u} S.X₁ ((moduleSpecΓFunctor (R := R)).obj N) r) :
    tildeExtAddHom S.X₃ N (r + 1) (hS.extClass.comp e (add_comm 1 r)) =
      (hS.map_of_exact (tilde.functor R)).extClass.comp
        (tildeExtAddHom S.X₁ N r e) (add_comm 1 r) := by
  rw [tildeExtAddHom_apply, tildeExtAddHom_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass,
    Ext.comp_assoc _ _ _ (add_comm 1 r) (add_zero r) (by omega)]

lemma tilde_map_smul_id (M : ModuleCat.{u} R) (a : R) :
    tilde.map (a • (𝟙 M : M ⟶ M)) =
      (tilde M).globalSectionsSmul ((Scheme.ΓSpecIso R).inv a) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  rw [Scheme.Modules.globalSectionsSmul_app]
  change (tilde.map (a • (𝟙 M : M ⟶ M))).app U s =
    ((Spec R).presheaf.map U.leTop.op ((Scheme.ΓSpecIso R).inv a)) • s
  rw [← Scheme.Modules.smul_Spec_def]
  let eU := (tilde.modulesSpecToSheafIso M).app (.op U)
  have hcomap : StructureSheaf.comapₗ (a • (𝟙 M : M ⟶ M)).hom U U .rfl (eU.hom s) =
      a • (eU.hom s) := by
    apply Subtype.ext
    funext p
    induction hsp : (eU.hom s).1 p using LocalizedModule.induction_on with
    | h m t =>
      change LocalizedModule.map p.1.asIdeal.primeCompl (a • (𝟙 M : M ⟶ M)).hom
          ((eU.hom s).1 p) =
        a • (eU.hom s).1 p
      rw [hsp, LocalizedModule.map_mk, LocalizedModule.smul'_mk]
      rfl
  have hstep : eU.inv (StructureSheaf.comapₗ (a • (𝟙 M : M ⟶ M)).hom U U .rfl (eU.hom s)) =
      a • s := by
    rw [hcomap, eU.inv.hom.map_smul]
    have hid : eU.inv (eU.hom s) = s := congrArg (fun f ↦ f.hom s) eU.hom_inv_id
    rw [hid]
    rfl
  exact hstep

lemma tildeExtAddHom_smul_eq (M : ModuleCat.{u} R) (N : (Spec R).Modules) (r : ℕ)
    (a : R) (e : Ext.{u} M ((moduleSpecΓFunctor (R := R)).obj N) r) :
    tildeExtAddHom M N r (a • e) =
      (Ext.mk₀ ((tilde M).globalSectionsSmul ((Scheme.ΓSpecIso R).inv a))).comp
        (tildeExtAddHom M N r e) (zero_add r) := by
  have hsm : a • e = (Ext.mk₀ (a • (𝟙 M : M ⟶ M))).comp e (zero_add r) := by
    rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
  rw [hsm, tildeExtAddHom_precomp, tilde_map_smul_id]

section Bijectivity

private lemma subsingleton_ext_tilde_self_succ (k : Type u) [Field k] [(Spec R).Over (Spec (.of k))]
    (N : (Spec R).Modules) [N.IsQuasicoherent] (r : ℕ) :
    Subsingleton (Ext.{u} (tilde (ModuleCat.of R R)) N (r + 1)) := by
  have _ : Subsingleton (Cohomology N (r + 1)) :=
    Scheme.Modules.subsingleton_cohomology_succ_of_isAffine N r
  let iso : tilde (ModuleCat.of R R) ≅ structureModule (Spec R) := tildeSelf (R := R)
  have e : Ext.{u} (tilde (ModuleCat.of R R)) N (r + 1) ≃+ Cohomology N (r + 1) :=
    (TauCeti.extAddEquivOfIso iso (Iso.refl N) (r + 1)).trans
      (extUnitCohomologyEquiv k (r + 1) N).toAddEquiv
  exact e.toEquiv.subsingleton

private lemma subsingleton_ext_tilde_fin_succ (k : Type u) [Field k] [(Spec R).Over (Spec (.of k))]
    (N : (Spec R).Modules) [N.IsQuasicoherent] (m r : ℕ) :
    Subsingleton (Ext.{u} (tilde (ModuleCat.of R (Fin m → R))) N (r + 1)) := by
  induction m with
  | zero =>
    have hzero : IsZero (tilde (ModuleCat.of R (Fin 0 → R))) :=
      (tilde.functor R).map_isZero (ModuleCat.isZero_of_subsingleton (ModuleCat.of R (Fin 0 → R)))
    refine ⟨fun x y ↦ ?_⟩
    have hx : x = 0 := by
      rw [← Ext.mk₀_id_comp x, hzero.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
    have hy : y = 0 := by
      rw [← Ext.mk₀_id_comp y, hzero.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
    rw [hx, hy]
  | succ m ih =>
    let f : ModuleCat.of R R ⟶ ModuleCat.of R (Fin (m + 1) → R) :=
      ModuleCat.ofHom
        { toFun := fun a ↦ Fin.cons a 0
          map_add' := fun a b ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun c a ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    let g : ModuleCat.of R (Fin (m + 1) → R) ⟶ ModuleCat.of R (Fin m → R) :=
      ModuleCat.ofHom
        { toFun := fun v i ↦ v i.succ
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hfg : f ≫ g = 0 := by
      ext i
      simp [f, g]
      rfl
    let S : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk f g hfg
    have hmono : Mono f := (ModuleCat.mono_iff_injective f).mpr fun a b h ↦ by
      simpa [f] using congrFun h 0
    have hepi : Epi g := (ModuleCat.epi_iff_surjective g).mpr fun v ↦
      ⟨Fin.cons 0 v, by funext i; simp [g]⟩
    have hex : S.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro v hv
      refine ⟨v 0, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [S, f]
      · have hj : v j.succ = 0 := congrFun hv j
        simp [S, f, hj]
    have hS : S.ShortExact := ShortComplex.ShortExact.mk' hex hmono hepi
    have hST : (S.map (tilde.functor R)).ShortExact := hS.map_of_exact (tilde.functor R)
    have h1 : Subsingleton (Ext.{u} (tilde (ModuleCat.of R R)) N (r + 1)) :=
      subsingleton_ext_tilde_self_succ k N r
    refine ⟨fun x y ↦ ?_⟩
    suffices h0 : ∀ z : Ext.{u} (tilde (ModuleCat.of R (Fin (m + 1) → R))) N (r + 1), z = 0 by
      rw [h0 x, h0 y]
    intro z
    have hfz : (Ext.mk₀ (tilde.map f)).comp z (zero_add (r + 1)) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₂ hST N z hfz
    have hw0 : w = 0 := ih.elim w 0
    rw [← hw, hw0, Ext.comp_zero]
    rfl

private lemma tildeExtAddHom_bijective_aux (k : Type u) [Field k] [(Spec R).Over (Spec (.of k))]
    [IsNoetherianRing R] (N : (Spec R).Modules) [N.IsQuasicoherent] :
    ∀ (r : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M],
      Function.Bijective (tildeExtAddHom M N r) := by
  intro r
  induction r with
  | zero =>
    intro M _
    exact tildeExtAddHom_bijective_zero M N
  | succ r ih =>
    intro M _
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
    let p : ModuleCat.of R (Fin m → R) ⟶ M := ModuleCat.ofHom f
    have _ : Epi p := (ModuleCat.epi_iff_surjective p).mpr hf
    let S : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel p)
    have hST : (S.map (tilde.functor R)).ShortExact := hS.map_of_exact (tilde.functor R)
    have _ : Module.Finite R S.X₁ := by
      have hfg : (LinearMap.ker p.hom).FG := IsNoetherian.noetherian _
      have _ : Module.Finite R (LinearMap.ker p.hom) := Module.Finite.iff_fg.mpr hfg
      exact Module.Finite.equiv (ModuleCat.kernelIsoKer p).symm.toLinearEquiv
    have _ : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of R (Fin m → R)))
    have hX2T : Subsingleton (Ext.{u} (tilde S.X₂) N (r + 1)) :=
      subsingleton_ext_tilde_fin_succ k N m r
    have hih1 : Function.Bijective (tildeExtAddHom S.X₁ N r) := ih S.X₁
    have hih2 : Function.Bijective (tildeExtAddHom S.X₂ N r) := ih S.X₂
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have hgx : (Ext.mk₀ S.g).comp x (zero_add (r + 1)) = 0 := Ext.eq_zero_of_projective _
      obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ x hgx (add_comm 1 r)
      rw [tildeExtAddHom_extClass_comp hS N r w] at hx
      obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ hST N
        (tildeExtAddHom S.X₁ N r w) (add_comm 1 r) hx
      obtain ⟨v, rfl⟩ := hih2.2 u
      change (Ext.mk₀ (tilde.map S.f)).comp (tildeExtAddHom S.X₂ N r v) (zero_add r) =
        tildeExtAddHom S.X₁ N r w at hu
      rw [← tildeExtAddHom_precomp] at hu
      have hw : (Ext.mk₀ S.f).comp v (zero_add r) = w := hih1.1 hu
      rw [← hw, ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add r) (add_comm 1 r),
        hS.extClass_comp, Ext.zero_comp]
    · have hgy : (Ext.mk₀ (tilde.map S.g)).comp y (zero_add (r + 1)) = 0 :=
        Subsingleton.elim _ _
      obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hST N y hgy (add_comm 1 r)
      obtain ⟨w, rfl⟩ := hih1.2 z
      exact ⟨hS.extClass.comp w (add_comm 1 r), tildeExtAddHom_extClass_comp hS N r w⟩

/-- For a Noetherian `k`-algebra `R`, a finitely generated `R`-module `M`, and a quasi-coherent
sheaf `N` on `Spec R`, `tildeExtAddHom M N r` is bijective in every degree `r`. -/
theorem tildeExtAddHom_bijective (k : Type u) [Field k] [(Spec R).Over (Spec (.of k))]
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (N : (Spec R).Modules) [N.IsQuasicoherent] (r : ℕ) :
    Function.Bijective (tildeExtAddHom M N r) :=
  tildeExtAddHom_bijective_aux k N r M

/-- Canonical additive equivalence `Ext^r_R(M, Γ(N)) ≃+ Ext^r_{Spec R}(M~, N)` for finitely
generated `M` and quasi-coherent `N` over a Noetherian `k`-algebra `R`. -/
def tildeExtAddEquiv (k : Type u) [Field k] [(Spec R).Over (Spec (.of k))]
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (N : (Spec R).Modules) [N.IsQuasicoherent] (r : ℕ) :
    Ext.{u} M ((moduleSpecΓFunctor (R := R)).obj N) r ≃+ Ext.{u} (tilde M) N r :=
  AddEquiv.ofBijective (tildeExtAddHom M N r) (tildeExtAddHom_bijective k M N r)

lemma tildeExtAddEquiv_apply (k : Type u) [Field k] [(Spec R).Over (Spec (.of k))]
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (N : (Spec R).Modules) [N.IsQuasicoherent] (r : ℕ)
    (e : Ext.{u} M ((moduleSpecΓFunctor (R := R)).obj N) r) :
    tildeExtAddEquiv k M N r e = tildeExtAddHom M N r e := by
  rfl

end Bijectivity

section BaseChange

variable {S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Comparison map `S ⊗_R Γ(N) ⟶ Γ((Spec φ)^* N)` used in base change of `tildeExtAddHom`. -/
def tildeExtBaseChangeMap (N : (Spec R).Modules) :
    (ModuleCat.extendScalars φ.hom).obj ((moduleSpecΓFunctor (R := R)).obj N) ⟶
      (moduleSpecΓFunctor (R := S)).obj ((Scheme.Modules.pullback (Spec.map φ)).obj N) :=
  (tilde.adjunction (R := S)).homEquiv _ _
    ((tildeFunctorCompPullbackIso φ).inv.app ((moduleSpecΓFunctor (R := R)).obj N) ≫
      (Scheme.Modules.pullback (Spec.map φ)).map (fromTildeΓHom N))

lemma tildeExtBaseChangeMap_adjunct (N : (Spec R).Modules) :
    (tilde.functor S).map (tildeExtBaseChangeMap φ N) ≫
        fromTildeΓHom ((Scheme.Modules.pullback (Spec.map φ)).obj N) =
      (tildeFunctorCompPullbackIso φ).inv.app ((moduleSpecΓFunctor (R := R)).obj N) ≫
        (Scheme.Modules.pullback (Spec.map φ)).map (fromTildeΓHom N) :=
  ((tilde.adjunction (R := S)).homEquiv _ _).left_inv _

/-- Base-change compatibility of `tildeExtAddHom` along a flat ring map `φ : R ⟶ S` whose
spectrum map is an open immersion. -/
theorem tildeExtAddHom_baseChange (hφ : φ.hom.Flat) [IsOpenImmersion (Spec.map φ)]
    (M : ModuleCat.{u} R) (N : (Spec R).Modules) (r : ℕ)
    (e : Ext.{u} M ((moduleSpecΓFunctor (R := R)).obj N) r) :
    let _ : PreservesFiniteLimits (ModuleCat.extendScalars φ.hom) :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
    let _ : PreservesLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
    let _ : PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      PreservesLimits.preservesFiniteLimits _
    (tildeExtAddHom M N r e).mapExactFunctor (Scheme.Modules.pullback (Spec.map φ)) =
      (Ext.mk₀ ((tildeFunctorCompPullbackIso φ).hom.app M)).comp
        (tildeExtAddHom ((ModuleCat.extendScalars φ.hom).obj M)
          ((Scheme.Modules.pullback (Spec.map φ)).obj N) r
          ((e.mapExactFunctor (ModuleCat.extendScalars φ.hom)).comp
            (Ext.mk₀ (tildeExtBaseChangeMap φ N)) (add_zero r)))
        (zero_add r) := by
  dsimp only
  let _ : PreservesFiniteLimits (ModuleCat.extendScalars φ.hom) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  let _ : PreservesLimits (Scheme.Modules.pullback (Spec.map φ)) :=
    (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
  let _ : PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) :=
    PreservesLimits.preservesFiniteLimits _
  have hfac : (Scheme.Modules.pullback (Spec.map φ)).map (fromTildeΓHom N) =
      (tildeFunctorCompPullbackIso φ).hom.app ((moduleSpecΓFunctor (R := R)).obj N) ≫
        (tilde.functor S).map (tildeExtBaseChangeMap φ N) ≫
        fromTildeΓHom ((Scheme.Modules.pullback (Spec.map φ)).obj N) := by
    rw [tildeExtBaseChangeMap_adjunct φ N, Iso.hom_inv_id_app_assoc]
  change ((e.mapExactFunctor (tilde.functor R)).comp (Ext.mk₀ (fromTildeΓHom N))
      (add_zero r)).mapExactFunctor (Scheme.Modules.pullback (Spec.map φ)) =
    (Ext.mk₀ ((tildeFunctorCompPullbackIso φ).hom.app M)).comp
      ((((e.mapExactFunctor (ModuleCat.extendScalars φ.hom)).comp
          (Ext.mk₀ (tildeExtBaseChangeMap φ N)) (add_zero r)).mapExactFunctor
          (tilde.functor S)).comp
        (Ext.mk₀ (fromTildeΓHom ((Scheme.Modules.pullback (Spec.map φ)).obj N))) (add_zero r))
      (zero_add r)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_mapExactFunctor, hfac,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r),
    Ext.mapExactFunctor_comp_mk₀_natTransApp e (tildeFunctorCompPullbackIso φ).hom,
    Ext.comp_assoc _ _ _ (zero_add r) (add_zero r) (by omega),
    Ext.comp_mapExactFunctor e (ModuleCat.extendScalars φ.hom) (tilde.functor S),
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r)]

end BaseChange

end TildeExt

end AlgebraicGeometry.SerreDualityProof

end
