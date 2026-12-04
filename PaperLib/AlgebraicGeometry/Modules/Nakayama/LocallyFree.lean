module

public import PaperLib.AlgebraicGeometry.Modules.Nakayama.Vanishing
public import Mathlib.Data.Nat.Prime.Int
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Int.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Spreading Isomorphisms and Stalk Criteria for Finite Locally Free Modules

Building on the Nakayama vanishing and local epimorphism lifting of
`PaperLib.AlgebraicGeometry.Modules.Nakayama.Vanishing`, this module proves spreading of
stalk and fiber isomorphisms for finitely presented `𝒪_X`-modules, pointwise stalk-basis
spreading, the global stalk-freeness and stalk-flatness characterizations of finite locally free
sheaves, and the skyscraper separation witness $\widetilde{\mathbb{Z} / 2\mathbb{Z}}$ on
$\mathrm{Spec}(\mathbb{Z})$.

## Main declarations

All declarations below lie in namespace `AlgebraicGeometry.Scheme.Modules`:

- `AlgebraicGeometry.Scheme.Modules.bijective_stalkMap_iff_exists_isIso_restrict`,
  `AlgebraicGeometry.Scheme.Modules.stalkBasisOfFiniteLocallyFree`,
  `AlgebraicGeometry.Scheme.Modules.fiberBasisOfFiniteLocallyFree`,
  `AlgebraicGeometry.Scheme.Modules.bijective_fiberMap_iff_exists_isIso_restrict`,
  `Scheme.Modules.bijective_fiberMap_iff_exists_isIso_restrict_of_isFiniteLocallyFree`,
  `AlgebraicGeometry.Scheme.Modules.surjective_fiberMap_iff_exists_isIso_restrict_of_rank_eq`,
  `AlgebraicGeometry.Scheme.Modules.nonempty_stalk_basis_iff_exists_restrict_iso_free`: spreading
  stalk/fiber isomorphisms and pointwise stalk bases to open neighborhoods.
- `Scheme.Modules.isFiniteLocallyFree_iff_isFinitePresentation_and_forall_free_stalk`,
  `Scheme.Modules.isFiniteLocallyFree_iff_isFinitePresentation_and_forall_flat_stalk`,
  `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_stalk_tfae`: global stalk freeness and
  stalk flatness characterizations of finite locally free `𝒪_X`-modules.
- `AlgebraicGeometry.Scheme.Modules.zmod2Sheaf`,
  `AlgebraicGeometry.Scheme.Modules.genericPointSpecZ`,
  `AlgebraicGeometry.Scheme.Modules.primeTwoSpecZ`,
  `AlgebraicGeometry.Scheme.Modules.not_isFiniteLocallyFree_zmod2Sheaf`,
  `AlgebraicGeometry.Scheme.Modules.exists_isFinitePresentation_not_isFiniteLocallyFree_specZ`:
  skyscraper separation witness on $\mathrm{Spec}(\mathbb{Z})$.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace TensorProduct
open TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-! ### Spreading stalk and fiber isomorphisms and stalk freeness/flatness criteria -/

private lemma mono_restrict_iff_isZero_kernel_restrict {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) :
    Mono ((restrictFunctor U.ι).map φ) ↔ IsZero ((kernel φ).restrict U.ι) := by
  let R := restrictFunctor U.ι
  rw [(PreservesKernel.iso R φ).isZero_iff]
  exact ⟨fun _ ↦ Limits.isZero_kernel_of_mono (R.map φ),
    fun h ↦ Abelian.mono_of_kernel_ι_eq_zero _ (h.eq_of_src (kernel.ι (R.map φ)) 0)⟩

private lemma transport_isIso_restrict_image {V : X.Opens} (W : V.toScheme.Opens)
    {MV NV : V.toScheme.Modules} (ψ : MV ⟶ NV) [IsIso ((restrictFunctor W.ι).map ψ)] :
    IsIso ((restrictFunctor (X.homOfLE (V.ι_image_le W))).map ψ) := by
  have hUV : V.ι ''ᵁ W ≤ V := V.ι_image_le W
  let j : (V.ι ''ᵁ W).toScheme ⟶ V.toScheme := X.homOfLE hUV
  have hj_range : j.opensRange = W := by
    apply Opens.ext; ext v
    refine ⟨?_, fun hvW ↦ ⟨⟨V.ι v, ⟨v, hvW, rfl⟩⟩, Subtype.ext (X.homOfLE_apply hUV _)⟩⟩
    rintro ⟨u, rfl⟩; obtain ⟨w, hwW, hwu⟩ := u.2
    exact (Subtype.ext (hwu.trans (X.homOfLE_apply hUV u).symm) : w = j u) ▸ hwW
  have hIsoRange : IsIso ((restrictFunctor j.opensRange.ι).map ψ) := by
    rw [hj_range]; infer_instance
  exact (isIso_restrictFunctor_map_iff_opensRange j ψ).mpr hIsoRange

private def transportBasisOfRestrict {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (y : Y)
    (M : X.Modules) {I : Type*}
    (b : Module.Basis I (Y.presheaf.stalk y) ((M.restrict f).presheaf.stalk y)) :
    Module.Basis I (X.presheaf.stalk (f y)) (M.presheaf.stalk (f y)) := by
  let eR : Y.presheaf.stalk y ≃+* X.presheaf.stalk (f y) := openImmersionStalkRingEquiv f y
  let σ : Y.presheaf.stalk y →+* X.presheaf.stalk (f y) := eR
  let σ' : X.presheaf.stalk (f y) →+* Y.presheaf.stalk y := eR.symm
  let _ : RingHomInvPair σ σ' := .of_ringEquiv eR
  let _ : RingHomInvPair σ' σ := .of_ringEquiv_symm eR
  let eM : (M.restrict f).presheaf.stalk y ≃ₛₗ[σ] M.presheaf.stalk (f y) :=
    { restrictStalkAddEquiv f y M with map_smul' := restrictStalkAddEquiv_smul f y M }
  exact b.mapₛₗ (σ' := σ') eM

/-- **Spreading stalk isomorphisms.** A morphism `φ : M ⟶ N` between finitely presented
`𝒪_X`-modules induces a bijective stalk map at `x` if and only if its restriction `φ|_U` to some
open neighborhood `U` of `x` is an isomorphism. -/
theorem bijective_stalkMap_iff_exists_isIso_restrict {M N : X.Modules} [M.IsFinitePresentation]
    [N.IsFinitePresentation] (φ : M ⟶ N) (x : X) :
    Function.Bijective (stalkMap φ x) ↔
      ∃ U : X.Opens, x ∈ U ∧ IsIso ((restrictFunctor U.ι).map φ) := by
  have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  have : N.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation N
  have : N.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation N
  constructor
  · rintro ⟨hinj, hsurj⟩
    obtain ⟨V, hxV, hepiV⟩ := (surjective_stalkMap_iff_exists_epi_restrict φ x).mp hsurj
    let φV : M.restrict V.ι ⟶ N.restrict V.ι := (restrictFunctor V.ι).map φ
    have : Epi φV := hepiV
    have : (M.restrict V.ι).IsQuasicoherent :=
      SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (M.restrict V.ι)
    have : (M.restrict V.ι).IsFiniteType :=
      SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (M.restrict V.ι)
    have : (kernel φV).IsFiniteType := isFiniteType_kernel_of_epi φV
    let vx : V.toScheme := ⟨x, hxV⟩
    have hinjV : Function.Injective (stalkMap φV vx) := fun a b hab ↦
      (restrictStalkAddEquiv V.ι vx M).injective <| hinj <|
        (restrictStalkAddEquiv_stalkMap V.ι φ vx a).symm.trans
          ((congrArg (restrictStalkAddEquiv V.ι vx N) hab).trans
            (restrictStalkAddEquiv_stalkMap V.ι φ vx b))
    obtain ⟨W, hxW, hZeroW⟩ :=
      (subsingleton_stalk_iff_exists_isZero_restrict (kernel φV) vx).mp
        ((injective_stalkMap_iff_subsingleton_kernel_stalk φV vx).mp hinjV)
    have : Mono ((restrictFunctor W.ι).map φV) :=
      (mono_restrict_iff_isZero_kernel_restrict φV W).mpr hZeroW
    have : (restrictFunctor W.ι).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_isLeftAdjoint (restrictFunctor W.ι)
    have : IsIso ((restrictFunctor W.ι).map φV) :=
      isIso_of_mono_of_epi ((restrictFunctor W.ι).map φV)
    let U : X.Opens := V.ι ''ᵁ W
    have hUV : U ≤ V := V.ι_image_le W
    let j : U.toScheme ⟶ V.toScheme := X.homOfLE hUV
    have : IsIso ((restrictFunctor j).map φV) := transport_isIso_restrict_image W φV
    have hiso_jv : IsIso ((restrictFunctor (j ≫ V.ι)).map φ) :=
      (NatIso.isIso_map_iff (restrictFunctorComp j V.ι) φ).mpr
        (inferInstanceAs (IsIso ((restrictFunctor j).map φV)))
    exact ⟨U, ⟨vx, hxW, rfl⟩,
      (NatIso.isIso_map_iff (restrictFunctorCongr (X.homOfLE_ι hUV)) φ).mp hiso_jv⟩
  · rintro ⟨U, hxU, _⟩
    let ux : U.toScheme := ⟨x, hxU⟩
    let eU := stalkLinearEquivOfIso (asIso ((restrictFunctor U.ι).map φ)) ux
    have hfn : (stalkMap φ x : M.presheaf.stalk x → N.presheaf.stalk x) =
        restrictStalkAddEquiv U.ι ux N ∘ eU ∘ (restrictStalkAddEquiv U.ι ux M).symm :=
      funext fun a ↦ ((restrictStalkAddEquiv_stalkMap U.ι φ ux _).trans
        (congrArg (stalkMap φ (U.ι ux))
          ((restrictStalkAddEquiv U.ι ux M).apply_symm_apply a))).symm
    rw [hfn]
    exact (restrictStalkAddEquiv U.ι ux N).bijective.comp
      (eU.bijective.comp (restrictStalkAddEquiv U.ι ux M).symm.bijective)

/-- An `𝒪_{X, x}`-basis of the stalk `E_x` of a finite locally free sheaf `E` at `x : X`, indexed
by `Fin (E.rank x)`. -/
def stalkBasisOfFiniteLocallyFree (E : FiniteLocallyFreeSheaf X) (x : X) :
    Module.Basis (Fin (E.rank x)) (X.presheaf.stalk x) (E.obj.presheaf.stalk x) := by
  let hex := E.exists_generatingSections x
  let U : X.Opens := hex.choose
  have hxU : x ∈ U := hex.choose_spec.choose
  let σ := hex.choose_spec.choose_spec.choose
  have : IsIso σ.π := hex.choose_spec.choose_spec.choose_spec.1
  have : Finite σ.I := hex.choose_spec.choose_spec.choose_spec.2
  let ux : U.toScheme := ⟨x, hxU⟩
  let eU := restrictIsoFreeOfOverIsoFree E.obj U (asIso σ.π).symm
  exact (transportBasisOfRestrict U.ι ux E.obj
    ((freeStalkBasis σ.I ux).map (stalkLinearEquivOfIso eU ux).symm)).reindex
    (Finite.equivFinOfCardEq (E.rank_apply_eq_natCard hxU σ).symm)

/-- A `κ(x)`-basis of the residue fiber `E(x)` of a finite locally free sheaf `E` at `x : X`,
indexed by `Fin (E.rank x)`. -/
def fiberBasisOfFiniteLocallyFree (E : FiniteLocallyFreeSheaf X) (x : X) :
    Module.Basis (Fin (E.rank x)) (X.residueField x) (E.obj.fiber x) :=
  Module.Basis.baseChange (R := X.presheaf.stalk x) (X.residueField x)
    (stalkBasisOfFiniteLocallyFree E x)

/-- The `i`-th element of `fiberBasisOfFiniteLocallyFree E x` is the pure tensor of `1` with
`stalkBasisOfFiniteLocallyFree E x i`. -/
@[simp] lemma fiberBasisOfFiniteLocallyFree_apply (E : FiniteLocallyFreeSheaf X) (x : X)
    (i : Fin (E.rank x)) :
    fiberBasisOfFiniteLocallyFree E x i =
      (1 : X.residueField x) ⊗ₜ[X.presheaf.stalk x] stalkBasisOfFiniteLocallyFree E x i :=
  Module.Basis.baseChange_apply _ _ _

/-- **Fiber-to-neighborhood isomorphism criterion.** For `φ : M ⟶ E.obj` from a finitely presented
`𝒪_X`-module `M` into a finite locally free sheaf `E`, `fiberMap φ x` is bijective if and only if
`φ|_U` is an isomorphism on some open neighborhood `U` of `x`. -/
theorem bijective_fiberMap_iff_exists_isIso_restrict {M : X.Modules} [M.IsFinitePresentation]
    (E : FiniteLocallyFreeSheaf X) (φ : M ⟶ E.obj) (x : X) :
    Function.Bijective (fiberMap φ x) ↔
      ∃ U : X.Opens, x ∈ U ∧ IsIso ((restrictFunctor U.ι).map φ) := by
  have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  have : M.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
  constructor
  · rintro ⟨hinj_fib, hsurj_fib⟩
    let R := X.presheaf.stalk x
    let K := X.residueField x
    let f : M.presheaf.stalk x →ₗ[R] E.obj.presheaf.stalk x := stalkMap φ x
    have hsurj : Function.Surjective f :=
      (surjective_fiberMap_iff_surjective_stalkMap φ x).mp hsurj_fib
    have : Module.Free R (E.obj.presheaf.stalk x) :=
      Module.Free.of_basis (stalkBasisOfFiniteLocallyFree E x)
    obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hsurj
    let p : M.presheaf.stalk x →ₗ[R] M.presheaf.stalk x := LinearMap.id - g.comp f
    have hp_ker : ∀ m, p m ∈ LinearMap.ker f := fun m ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
        LinearMap.comp_apply, ← LinearMap.comp_apply f g, hg, LinearMap.id_apply, sub_self]
    let p' : M.presheaf.stalk x →ₗ[R] LinearMap.ker f := p.codRestrict (LinearMap.ker f) hp_ker
    have hp'_id : p'.comp (LinearMap.ker f).subtype = LinearMap.id := by
      ext ⟨k, hk⟩; have hfk : f k = 0 := hk; simp [p', p, hfk]
    have : Module.Finite R (LinearMap.ker f) :=
      Module.Finite.of_surjective p' (fun k ↦ ⟨k.1, LinearMap.congr_fun hp'_id k⟩)
    have hinj_sub : Function.Injective ((LinearMap.ker f).subtype.baseChange K) :=
      Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun
        (by rw [← LinearMap.baseChange_comp, hp'_id, LinearMap.baseChange_id] :
          (p'.baseChange K).comp ((LinearMap.ker f).subtype.baseChange K) = LinearMap.id) z
    have hcomp_zero : (fiberMap φ x).comp ((LinearMap.ker f).subtype.baseChange K) = 0 := by
      rw [fiberMap_def, ← LinearMap.baseChange_comp,
        show f.comp (LinearMap.ker f).subtype = 0 by ext k; exact k.2, LinearMap.baseChange_zero]
    have hsub_fib : Subsingleton (K ⊗[R] LinearMap.ker f) :=
      subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ hinj_sub <| by
        rw [map_zero]; exact hinj_fib (by rw [map_zero]; exact LinearMap.congr_fun hcomp_zero z)
    have hsub_ker : Subsingleton (LinearMap.ker f) :=
      (IsLocalRing.subsingleton_tensorProduct (R := R) (M := LinearMap.ker f)).mp hsub_fib
    refine (bijective_stalkMap_iff_exists_isIso_restrict φ x).mp ⟨?_, hsurj⟩
    rw [← LinearMap.ker_eq_bot]; exact eq_bot_iff.mpr fun k hk ↦
      congrArg Subtype.val (@Subsingleton.elim _ hsub_ker ⟨k, hk⟩ 0)
  · rintro ⟨U, hxU, hIso⟩
    have hbij := (bijective_stalkMap_iff_exists_isIso_restrict φ x).mpr ⟨U, hxU, hIso⟩
    rw [fiberMap_def]
    exact ((LinearEquiv.ofBijective (stalkMap φ x) hbij).baseChange
      (X.presheaf.stalk x) (X.residueField x)).bijective

/-- Unbundled variant of `bijective_fiberMap_iff_exists_isIso_restrict` for `N : X.Modules`
satisfying `isFiniteLocallyFree X N`. -/
theorem bijective_fiberMap_iff_exists_isIso_restrict_of_isFiniteLocallyFree {M N : X.Modules}
    [M.IsFinitePresentation] (hN : isFiniteLocallyFree X N) (φ : M ⟶ N) (x : X) :
    Function.Bijective (fiberMap φ x) ↔
      ∃ U : X.Opens, x ∈ U ∧ IsIso ((restrictFunctor U.ι).map φ) :=
  bijective_fiberMap_iff_exists_isIso_restrict ⟨N, hN⟩ φ x

/-- For finite locally free sheaves `E₁` and `E₂` of equal rank at `x`, a morphism `φ : E₁.obj ⟶
E₂.obj` induces a surjective fiber map at `x` if and only if `φ|_U` is an isomorphism on some open
neighborhood `U` of `x`. -/
theorem surjective_fiberMap_iff_exists_isIso_restrict_of_rank_eq
    (E₁ E₂ : FiniteLocallyFreeSheaf X) (φ : E₁.obj ⟶ E₂.obj) (x : X)
    (hrk : E₁.rank x = E₂.rank x) :
    Function.Surjective (fiberMap φ x) ↔
      ∃ U : X.Opens, x ∈ U ∧ IsIso ((restrictFunctor U.ι).map φ) := by
  refine ⟨fun hsurj ↦ ?_, fun h ↦
    ((bijective_fiberMap_iff_exists_isIso_restrict E₂ φ x).mpr h).2⟩
  let K := X.residueField x
  let b₁ := fiberBasisOfFiniteLocallyFree E₁ x
  let b₂ := (fiberBasisOfFiniteLocallyFree E₂ x).reindex (finCongr hrk.symm)
  let e : E₂.obj.fiber x ≃ₗ[K] E₁.obj.fiber x := b₂.equiv b₁ (Equiv.refl _)
  have : Module.Finite K (E₁.obj.fiber x) := Module.Finite.of_basis b₁
  have hinj_endo : Function.Injective (e.toLinearMap.comp (fiberMap φ x)) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (e.surjective.comp hsurj)
  exact (bijective_fiberMap_iff_exists_isIso_restrict E₂ φ x).mp
    ⟨fun a b hab ↦ hinj_endo (by simp [hab]), hsurj⟩

/-- **Pointwise stalk basis spreading.** For a finitely presented `𝒪_X`-module `M`, a point `x : X`,
and `r : ℕ`, the stalk `M_x` admits an `𝒪_{X, x}`-basis indexed by `Fin r` if and only if `M|_U` is
isomorphic to `SheafOfModules.free (ULift.{u} (Fin r))` on some open neighborhood `U` of `x`. -/
theorem nonempty_stalk_basis_iff_exists_restrict_iso_free (M : X.Modules) [M.IsFinitePresentation]
    (x : X) (r : ℕ) :
    Nonempty (Module.Basis (Fin r) (X.presheaf.stalk x) (M.presheaf.stalk x)) ↔
      ∃ U : X.Opens, x ∈ U ∧
        Nonempty (M.restrict U.ι ≅
          SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin r))) := by
  constructor
  · rintro ⟨b⟩
    let J := ULift.{u} (Fin r)
    have hex : ∀ j : J, ∃ (Vj : X.Opens) (hxj : x ∈ Vj) (sj : Γ(M, Vj)),
        M.presheaf.germ Vj x hxj sj = b j.down := fun j ↦ M.presheaf.exists_germ_eq (b j.down)
    choose V_fn hx_fn s_fn hs_fn using hex
    let V : X.Opens := ⨅ j : J, V_fn j
    have hxV : x ∈ V := by rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]; exact hx_fn
    have hV_le : ∀ j : J, V ≤ V_fn j := fun j ↦ iInf_le V_fn j
    let MV : V.toScheme.Modules := M.restrict V.ι
    let FV : V.toScheme.Modules := (FiniteLocallyFreeSheaf.free V.toScheme J).obj
    let sV : J → MV.sections := fun j ↦
      MV.sectionsEquivTop.symm
        (M.presheaf.map (homOfLE (V.ι_image_top.trans_le (hV_le j))).op (s_fn j))
    let ψ : FV ⟶ MV := MV.freeHomEquiv.symm sV
    let vx : V.toScheme := ⟨x, hxV⟩
    have hbij_vx : Function.Bijective (stalkMap ψ vx) := by
      let bFV := freeStalkBasis J vx
      let bX : Module.Basis J (X.presheaf.stalk (V.ι vx)) (M.presheaf.stalk (V.ι vx)) :=
        b.reindex Equiv.ulift.symm
      let eR := openImmersionStalkRingEquiv V.ι vx
      let σ : V.toScheme.presheaf.stalk vx →+* X.presheaf.stalk (V.ι vx) := eR
      let σ' : X.presheaf.stalk (V.ι vx) →+* V.toScheme.presheaf.stalk vx := eR.symm
      let _ : RingHomInvPair σ σ' := .of_ringEquiv eR
      let _ : RingHomInvPair σ' σ := .of_ringEquiv_symm eR
      let eM : MV.presheaf.stalk vx ≃ₛₗ[σ] M.presheaf.stalk (V.ι vx) :=
        { restrictStalkAddEquiv V.ι vx M with map_smul' := restrictStalkAddEquiv_smul V.ι vx M }
      let bMV : Module.Basis J (V.toScheme.presheaf.stalk vx) (MV.presheaf.stalk vx) :=
        bX.mapₛₗ (σ := σ') (σ' := σ) eM.symm
      have hψ_eq : stalkMap ψ vx = (bFV.equiv bMV (Equiv.refl J)).toLinearMap := by
        refine bFV.ext fun j ↦ eM.injective ?_
        rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
          Module.Basis.mapₛₗ_apply, LinearEquiv.apply_symm_apply]
        rw [show bX j = b j.down from Module.Basis.reindex_apply b Equiv.ulift.symm j]
        change restrictStalkAddEquiv V.ι vx M (stalkMap ψ vx (freeStalkBasis J vx j)) = b j.down
        rw [stalkMap_freeHomEquiv_symm_freeStalkBasis MV sV ψ rfl vx j]
        have hsV : MV.sectionsEquivTop (sV j) =
            M.presheaf.map (homOfLE (V.ι_image_top.trans_le (hV_le j))).op (s_fn j) :=
          MV.sectionsEquivTop.apply_symm_apply _
        rw [hsV]; exact (restrictStalkAddEquiv_germ_top V vx M (hV_le j) (s_fn j)).trans (hs_fn j)
      rw [hψ_eq]; exact (bFV.equiv bMV (Equiv.refl J)).bijective
    obtain ⟨W, hxW, _⟩ := (bijective_stalkMap_iff_exists_isIso_restrict ψ vx).mp hbij_vx
    let U : X.Opens := V.ι ''ᵁ W
    have hUV : U ≤ V := V.ι_image_le W
    let j : U.toScheme ⟶ V.toScheme := X.homOfLE hUV
    have : IsIso ((restrictFunctor j).map ψ) := transport_isIso_restrict_image W ψ
    let eψ : FV.restrict j ≅ MV.restrict j := asIso ((restrictFunctor j).map ψ)
    let eM_iso : M.restrict U.ι ≅ MV.restrict j :=
      ((restrictFunctorCongr (X.homOfLE_ι hUV)).app M).symm ≪≫
        (restrictFunctorComp j V.ι).app M
    exact ⟨U, ⟨vx, hxW, rfl⟩, ⟨eM_iso ≪≫ eψ.symm ≪≫ restrictFreeIso j J⟩⟩
  · rintro ⟨U, hxU, ⟨e⟩⟩
    let ux : U.toScheme := ⟨x, hxU⟩
    let e' : M.restrict U.ι ≅ (FiniteLocallyFreeSheaf.free U.toScheme (ULift.{u} (Fin r))).obj := e
    let bU := (freeStalkBasis (ULift.{u} (Fin r)) ux).map (stalkLinearEquivOfIso e' ux).symm
    exact ⟨(transportBasisOfRestrict U.ι ux M bU).reindex Equiv.ulift⟩

/-- **Global stalk freeness characterization of finite locally free sheaves.** An `𝒪_X`-module `M`
is finite locally free if and only if `M` is finitely presented and every stalk `M_y` is free over
`𝒪_{X, y}`. -/
theorem isFiniteLocallyFree_iff_isFinitePresentation_and_forall_free_stalk (M : X.Modules) :
    isFiniteLocallyFree X M ↔
      M.IsFinitePresentation ∧ ∀ y : X, Module.Free (X.presheaf.stalk y) (M.presheaf.stalk y) := by
  constructor
  · intro hM
    exact ⟨hM.2, fun y ↦ Module.Free.of_basis (stalkBasisOfFiniteLocallyFree ⟨M, hM⟩ y)⟩
  · rintro ⟨hFP, hFree⟩
    have : M.IsFinitePresentation := hFP
    have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
    have : M.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
    have hloc : ∀ y : X, ∃ (Uy : X.Opens) (r : ℕ), y ∈ Uy ∧
        Nonempty (M.restrict Uy.ι ≅
          SheafOfModules.free (R := Uy.toScheme.ringCatSheaf) (ULift.{u} (Fin r))) := by
      intro y
      have : Module.Free (X.presheaf.stalk y) (M.presheaf.stalk y) := hFree y
      let b := Module.Free.chooseBasis (X.presheaf.stalk y) (M.presheaf.stalk y)
      have : Finite (Module.Free.ChooseBasisIndex (X.presheaf.stalk y) (M.presheaf.stalk y)) :=
        Module.Finite.finite_basis b
      let r := Nat.card (Module.Free.ChooseBasisIndex (X.presheaf.stalk y) (M.presheaf.stalk y))
      obtain ⟨Uy, hyU, hIso⟩ :=
        (nonempty_stalk_basis_iff_exists_restrict_iso_free M y r).mp
          ⟨b.reindex (Finite.equivFinOfCardEq rfl)⟩
      exact ⟨Uy, r, hyU, hIso⟩
    choose U r hyU hIso using hloc
    have hcov : ⨆ y : X, U y = ⊤ := top_unique fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hyU y⟩
    rw [isFiniteLocallyFree_iff_exists_openCover]
    refine ⟨X.openCoverOfIsOpenCover U hcov, fun y ↦ ⟨ULift.{u} (Fin (r y)), inferInstance, ?_⟩⟩
    obtain ⟨e⟩ := hIso y
    exact ⟨((restrictFunctorIsoPullback (U y).ι).app M).symm ≪≫ e⟩

/-- **Global stalk flatness characterization of finite locally free sheaves.** An `𝒪_X`-module `M`
is finite locally free if and only if `M` is finitely presented and every stalk `M_y` is flat over
`𝒪_{X, y}`. -/
theorem isFiniteLocallyFree_iff_isFinitePresentation_and_forall_flat_stalk (M : X.Modules) :
    isFiniteLocallyFree X M ↔
      M.IsFinitePresentation ∧ ∀ y : X, Module.Flat (X.presheaf.stalk y) (M.presheaf.stalk y) := by
  rw [isFiniteLocallyFree_iff_isFinitePresentation_and_forall_free_stalk]
  refine and_congr_right fun hFP ↦ forall_congr' fun y ↦ ?_
  have : M.IsFinitePresentation := hFP
  have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  have : M.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ Module.free_of_flat_of_isLocalRing⟩

/-- Three-way equivalence of finite local freeness, finite presentation with stalk freeness, and
finite presentation with stalk flatness for `M : X.Modules`. -/
theorem isFiniteLocallyFree_stalk_tfae (M : X.Modules) :
    List.TFAE [isFiniteLocallyFree X M,
      M.IsFinitePresentation ∧ ∀ y : X, Module.Free (X.presheaf.stalk y) (M.presheaf.stalk y),
      M.IsFinitePresentation ∧ ∀ y : X, Module.Flat (X.presheaf.stalk y) (M.presheaf.stalk y)] := by
  tfae_have 1 ↔ 2 := isFiniteLocallyFree_iff_isFinitePresentation_and_forall_free_stalk M
  tfae_have 1 ↔ 3 := isFiniteLocallyFree_iff_isFinitePresentation_and_forall_flat_stalk M
  tfae_finish

/-! ### Skyscraper separation witness on `Spec ℤ` -/

private lemma subsingleton_stalk_tilde_of_zsmul_eq_zero {R : CommRingCat.{0}}
    (M : ModuleCat.{0} R) (x : PrimeSpectrum.Top R) (r : ℤ)
    (hr : (r : R) ∈ x.asIdeal.primeCompl) (hkill : ∀ m : M, r • m = 0) :
    Subsingleton ((tilde M).presheaf.stalk x) := by
  let f := (tilde.toStalk M x).hom
  refine subsingleton_iff_forall_eq 0 |>.mpr fun m ↦ ?_
  obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalizedModule.surj x.asIdeal.primeCompl f m
  have hs := IsLocalizedModule.map_units f s
  have hr_u := IsLocalizedModule.map_units f ⟨(r : R), hr⟩
  apply (Module.End.isUnit_iff _).mp (hr_u.mul hs) |>.injective
  rw [map_zero, mul_apply_eq_comp]; change (r : R) • (s.1 • m) = 0
  rw [Int.cast_smul_eq_zsmul, show s.1 • m = f q from hqs, ← map_zsmul, hkill q, map_zero]

private lemma nontrivial_stalk_tilde_of_forall_smul_ne_zero {R : CommRingCat.{0}}
    (M : ModuleCat.{0} R) (x : PrimeSpectrum.Top R) (m₀ : M)
    (hne : ∀ c : x.asIdeal.primeCompl, c.1 • m₀ ≠ 0) :
    Nontrivial ((tilde M).presheaf.stalk x) := by
  let f := (tilde.toStalk M x).hom
  refine ⟨⟨f m₀, 0, fun h ↦ ?_⟩⟩
  obtain ⟨c, hc⟩ :=
    IsLocalizedModule.exists_of_eq (S := x.asIdeal.primeCompl) (h.trans (map_zero f).symm)
  simp only [smul_zero] at hc; exact hne c hc

private lemma zsmul_stalk_tilde_generator_rel {R : CommRingCat.{0}}
    (M : ModuleCat.{0} R) (x : PrimeSpectrum.Top R) (m₀ : M) (e : R ≃+* ℤ)
    (hgen : ∀ q : M, ∃ r : ℤ, q = r • m₀) :
    ∃ g₀ : (tilde M).presheaf.stalk x,
      ∀ m : (tilde M).presheaf.stalk x,
        ∃ (s : x.asIdeal.primeCompl) (r : ℤ), (e s.1) • m = r • g₀ := by
  let f := (tilde.toStalk M x).hom
  refine ⟨f m₀, fun m ↦ ?_⟩
  obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalizedModule.surj x.asIdeal.primeCompl f m
  obtain ⟨r, rfl⟩ := hgen q
  have hs_eq : (e s.1) • m = s.1 • m := by
    have hc : s.1 = ((e s.1 : ℤ) : R) := (e.symm_apply_apply s.1).symm.trans (map_intCast e.symm _)
    exact (Int.cast_smul_eq_zsmul R (e s.1) m).symm.trans (congrFun (congrArg (· • ·) hc.symm) m)
  exact ⟨s, r, hs_eq.trans ((hqs : s.1 • m = f (r • m₀)).trans (map_zsmul f r m₀))⟩

private lemma zsmul_stalk_tilde_eq_zero_of_kill {R : CommRingCat.{0}}
    (M : ModuleCat.{0} R) (x : PrimeSpectrum.Top R)
    (r : ℤ) (hkill : ∀ q : M, r • q = 0) (m : (tilde M).presheaf.stalk x) :
    r • m = 0 := by
  let f := (tilde.toStalk M x).hom
  obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalizedModule.surj x.asIdeal.primeCompl f m
  have hs := IsLocalizedModule.map_units f s
  apply (Module.End.isUnit_iff _).mp hs |>.injective
  rw [map_zero]; change s.1 • (r • m) = 0
  rw [smul_comm, show s.1 • m = f q from hqs, ← map_zsmul, hkill q, map_zero]

/-- The skyscraper sheaf `(ℤ / 2ℤ)^~` on `Spec ℤ`, separating finitely presented `𝒪_X`-modules with
jumping fiber dimension from finite locally free sheaves. -/
abbrev zmod2Sheaf : (Spec (CommRingCat.of ℤ)).Modules :=
  AlgebraicGeometry.tilde (ModuleCat.of (CommRingCat.of ℤ) (ℤ ⧸ Ideal.span {(2 : ℤ)}))

/-- Unfolding identity for `zmod2Sheaf`. -/
lemma zmod2Sheaf_def : zmod2Sheaf =
    AlgebraicGeometry.tilde (ModuleCat.of (CommRingCat.of ℤ) (ℤ ⧸ Ideal.span {(2 : ℤ)})) := rfl

/-- The generic point `(0)` of `Spec ℤ`. -/
abbrev genericPointSpecZ : Spec (CommRingCat.of ℤ) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)

/-- The closed point `(2)` of `Spec ℤ`. -/
abbrev primeTwoSpecZ : Spec (CommRingCat.of ℤ) :=
  (⟨Ideal.span {(2 : ℤ)},
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two⟩ : PrimeSpectrum ℤ)

private lemma two_smul_zmod2_eq_zero (q : ℤ ⧸ Ideal.span {(2 : ℤ)}) :
    (2 : ℤ) • q = 0 := by
  obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective q
  change (2 : ℤ) • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) k = 0
  rw [zsmul_eq_mul, ← map_intCast (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})), Int.cast_id,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨k, rfl⟩

/-- `zmod2Sheaf` is finitely presented on `Spec ℤ`. -/
scoped instance instIsFinitePresentationZMod2Sheaf : zmod2Sheaf.IsFinitePresentation := by
  let M0 := ModuleCat.of (CommRingCat.of ℤ) (ℤ ⧸ Ideal.span {(2 : ℤ)})
  have : Module.Finite ℤ M0 :=
    Module.Finite.of_surjective (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})).toIntLinearMap
      Ideal.Quotient.mk_surjective
  have : Module.FinitePresentation (CommRingCat.of ℤ) M0 :=
    Module.finitePresentation_of_finite ℤ M0
  exact TauCeti.AlgebraicGeometry.isFinitePresentation_tilde M0

/-- `zmod2Sheaf` is quasi-coherent on `Spec ℤ`. -/
scoped instance instIsQuasicoherentZMod2Sheaf : zmod2Sheaf.IsQuasicoherent :=
  SheafOfModules.instIsQuasicoherentOfIsFinitePresentation zmod2Sheaf

/-- `zmod2Sheaf` is of finite type on `Spec ℤ`. -/
scoped instance instIsFiniteTypeZMod2Sheaf : zmod2Sheaf.IsFiniteType :=
  SheafOfModules.instIsFiniteTypeOfIsFinitePresentation zmod2Sheaf

/-- At the generic point `(0)` of `Spec ℤ`, the stalk of `(ℤ / 2ℤ)^~` vanishes. -/
theorem subsingleton_stalk_zmod2Sheaf_genericPoint :
    Subsingleton (zmod2Sheaf.presheaf.stalk genericPointSpecZ) :=
  subsingleton_stalk_tilde_of_zsmul_eq_zero
    (ModuleCat.of (CommRingCat.of ℤ) (ℤ ⧸ Ideal.span {(2 : ℤ)})) genericPointSpecZ 2
    (by change (2 : ℤ) ∉ (⊥ : Ideal ℤ); rw [Ideal.mem_bot]; decide)
    two_smul_zmod2_eq_zero

/-- At the generic point `(0)` of `Spec ℤ`, the residue fiber of `(ℤ / 2ℤ)^~` vanishes. -/
theorem subsingleton_fiber_zmod2Sheaf_genericPoint :
    Subsingleton (zmod2Sheaf.fiber genericPointSpecZ) :=
  (subsingleton_fiber_iff_subsingleton_stalk zmod2Sheaf genericPointSpecZ).mpr
    subsingleton_stalk_zmod2Sheaf_genericPoint

/-- At the closed point `(2)` of `Spec ℤ`, the stalk of `(ℤ / 2ℤ)^~` is nontrivial. -/
theorem nontrivial_stalk_zmod2Sheaf_primeTwo :
    Nontrivial (zmod2Sheaf.presheaf.stalk primeTwoSpecZ) :=
  nontrivial_stalk_tilde_of_forall_smul_ne_zero
    (ModuleCat.of (CommRingCat.of ℤ) (ℤ ⧸ Ideal.span {(2 : ℤ)})) primeTwoSpecZ
    (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1) fun c hc ↦ by
      have hc' : (c.1 : ℤ) • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 = 0 := hc
      rw [zsmul_eq_mul, ← map_intCast (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})), Int.cast_id,
        ← map_mul, mul_one, Ideal.Quotient.eq_zero_iff_mem] at hc'
      exact c.2 hc'

/-- At the closed point `(2)` of `Spec ℤ`, the residue fiber of `(ℤ / 2ℤ)^~` is nontrivial. -/
theorem nontrivial_fiber_zmod2Sheaf_primeTwo :
    Nontrivial (zmod2Sheaf.fiber primeTwoSpecZ) := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton, subsingleton_fiber_iff_subsingleton_stalk] at hnot
  exact not_subsingleton_iff_nontrivial.mpr nontrivial_stalk_zmod2Sheaf_primeTwo hnot

private lemma exists_stalk_zmod2Sheaf_primeTwo_generator :
    ∃ g₀ : zmod2Sheaf.presheaf.stalk primeTwoSpecZ,
      ∀ m : zmod2Sheaf.presheaf.stalk primeTwoSpecZ,
        ∃ a : (Spec (CommRingCat.of ℤ)).presheaf.stalk primeTwoSpecZ, m = a • g₀ := by
  let X := Spec (CommRingCat.of ℤ)
  let R₂ := X.presheaf.stalk primeTwoSpecZ
  let M0 := ModuleCat.of (CommRingCat.of ℤ) (ℤ ⧸ Ideal.span {(2 : ℤ)})
  obtain ⟨g₀, hg₀⟩ := zsmul_stalk_tilde_generator_rel M0 primeTwoSpecZ
    (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1) (RingEquiv.refl ℤ) fun q ↦ by
      obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨k, ?_⟩
      change Ideal.Quotient.mk _ k = (k : ℤ) • Ideal.Quotient.mk _ 1
      rw [zsmul_eq_mul, ← map_intCast (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})), Int.cast_id,
        ← map_mul, mul_one]
  refine ⟨g₀, fun m ↦ ?_⟩
  obtain ⟨s, r, hsr⟩ := hg₀ m
  have hs_unit : IsUnit ((s.1 : ℤ) : R₂) := by
    have hmem : primeTwoSpecZ ∈ X.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv s.1) := by
      rw [basicOpen_eq_of_affine]; exact s.2
    rw [Scheme.mem_basicOpen_top] at hmem
    have hcast : X.presheaf.germ ⊤ primeTwoSpecZ trivial
        ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv s.1) = ((s.1 : ℤ) : R₂) := by
      rw [show (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv s.1 = ((s.1 : ℤ) : Γ(X, ⊤)) from
        map_intCast ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv).hom s.1]
      exact map_intCast (X.presheaf.germ ⊤ primeTwoSpecZ trivial).hom s.1
    exact hcast ▸ hmem
  obtain ⟨u, hu⟩ := hs_unit
  refine ⟨(u⁻¹ : R₂ˣ).1 * ((r : ℤ) : R₂), ?_⟩
  have hrel : (u : R₂) • m = ((r : ℤ) : R₂) • g₀ := by
    rw [hu, Int.cast_smul_eq_zsmul R₂ s.1 m, Int.cast_smul_eq_zsmul R₂ r g₀]; exact hsr
  have hmul := congrArg ((u⁻¹ : R₂ˣ).1 • ·) hrel
  rw [smul_smul, Units.inv_mul, one_smul, smul_smul] at hmul; exact hmul

/-- At the closed point `(2)` of `Spec ℤ`, the residue fiber of `(ℤ / 2ℤ)^~` has a `1`-element
basis over `κ((2))`. -/
theorem nonempty_basis_fiber_zmod2Sheaf_primeTwo :
    Nonempty (Module.Basis (Fin 1) ((Spec (CommRingCat.of ℤ)).residueField primeTwoSpecZ)
      (zmod2Sheaf.fiber primeTwoSpecZ)) := by
  let R₂ := (Spec (CommRingCat.of ℤ)).presheaf.stalk primeTwoSpecZ
  let K := (Spec (CommRingCat.of ℤ)).residueField primeTwoSpecZ
  obtain ⟨g₀, hg₀⟩ := exists_stalk_zmod2Sheaf_primeTwo_generator
  let v : Fin 1 → zmod2Sheaf.fiber primeTwoSpecZ := fun _ ↦ (1 : K) ⊗ₜ[R₂] g₀
  have hspan_fib : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]; intro z _
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
    | tmul κ m =>
      obtain ⟨a, rfl⟩ := hg₀ m
      have hv_eq : κ ⊗ₜ[R₂] (a • g₀) = (algebraMap R₂ K a * κ) • v 0 := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def]
        change (algebraMap R₂ K a * κ) ⊗ₜ[R₂] g₀ =
          (algebraMap R₂ K a * κ) • ((1 : K) ⊗ₜ[R₂] g₀)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hv_ne : v 0 ≠ 0 := fun hv0 ↦
    not_subsingleton_iff_nontrivial.mpr nontrivial_fiber_zmod2Sheaf_primeTwo <|
      subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ by
        have hz : z ∈ Submodule.span K (Set.range v) := hspan_fib ▸ Submodule.mem_top
        have hset : Set.range v = {0} := Set.ext fun w ↦
          ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm.trans hv0, fun hw ↦ ⟨0, hv0.trans hw.symm⟩⟩
        rwa [hset, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hz
  have hlin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    rw [Fin.sum_univ_one] at hc; exact (smul_eq_zero.mp hc).resolve_right hv_ne
  exact ⟨Module.Basis.mk hlin hspan_fib.ge⟩

/-- At the closed point `(2)` of `Spec ℤ`, the stalk of `(ℤ / 2ℤ)^~` is not flat over
`𝒪_{Spec ℤ, (2)}`. -/
theorem not_flat_stalk_zmod2Sheaf_primeTwo :
    ¬ Module.Flat ((Spec (CommRingCat.of ℤ)).presheaf.stalk primeTwoSpecZ)
      (zmod2Sheaf.presheaf.stalk primeTwoSpecZ) := by
  intro hFlat
  let X := Spec (CommRingCat.of ℤ)
  let tx : (⊤ : X.Opens) := ⟨primeTwoSpecZ, trivial⟩
  let hAff : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  let R₂ := X.presheaf.stalk primeTwoSpecZ
  let M₂ := zmod2Sheaf.presheaf.stalk primeTwoSpecZ
  let _ : Algebra Γ(X, ⊤) (X.presheaf.stalk tx) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf tx
  have := hAff.isLocalization_stalk tx
  have : NoZeroDivisors Γ(X, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.toMulEquiv.noZeroDivisors
  have h0_not_mem : (0 : Γ(X, ⊤)) ∉ (hAff.primeIdealOf tx).asIdeal.primeCompl := fun h0 ↦
    h0 (hAff.primeIdealOf tx).asIdeal.zero_mem
  have halg_inj : Function.Injective (algebraMap Γ(X, ⊤) (X.presheaf.stalk tx)) :=
    IsLocalization.injective _ (le_nonZeroDivisors_of_noZeroDivisors h0_not_mem)
  have : IsDomain Γ(X, ⊤) := NoZeroDivisors.to_isDomain Γ(X, ⊤)
  have : IsDomain (X.presheaf.stalk tx) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (le_nonZeroDivisors_of_noZeroDivisors h0_not_mem)
  have h2_ne : (2 : R₂) ≠ 0 := by
    have h2_top : (2 : Γ(X, ⊤)) ≠ 0 := fun h0 ↦ by
      have h0' : (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom (2 : Γ(X, ⊤)) = 0 := by
        rw [h0]; exact map_zero _
      have h2' : (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom (2 : Γ(X, ⊤)) = (2 : ℤ) :=
        map_ofNat ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom).hom 2
      exact absurd (h2'.symm.trans h0') (by decide)
    have hmap2 : algebraMap Γ(X, ⊤) (X.presheaf.stalk tx) 2 = (2 : R₂) := map_ofNat _ 2
    exact fun h0 ↦ h2_top (halg_inj ((hmap2.trans h0).trans (map_zero _).symm))
  have hinj_t :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := M₂)
      (LinearMap.lsmul R₂ R₂ (2 : R₂)) (fun a b hab ↦ mul_left_cancel₀ h2_ne hab)
  have h2m_zero : ∀ m : M₂, (2 : R₂) • m = 0 := fun m ↦ by
    have h1 : ((2 : ℤ) : R₂) = (2 : R₂) := Int.cast_two
    rw [← h1, Int.cast_smul_eq_zsmul R₂ 2 m]
    exact zsmul_stalk_tilde_eq_zero_of_kill
      (ModuleCat.of (CommRingCat.of ℤ) (ℤ ⧸ Ideal.span {(2 : ℤ)})) primeTwoSpecZ (2 : ℤ)
      two_smul_zmod2_eq_zero m
  have hsub : Subsingleton M₂ :=
    subsingleton_iff_forall_eq 0 |>.mpr fun m ↦ by
      have h0 : LinearMap.rTensor M₂ (LinearMap.lsmul R₂ R₂ (2 : R₂)) ((1 : R₂) ⊗ₜ[R₂] m) =
          LinearMap.rTensor M₂ (LinearMap.lsmul R₂ R₂ (2 : R₂)) 0 := by
        rw [map_zero, LinearMap.rTensor_tmul, LinearMap.lsmul_apply, smul_eq_mul, mul_one]
        rw [show (2 : R₂) ⊗ₜ[R₂] m = ((2 : R₂) • (1 : R₂)) ⊗ₜ[R₂] m by rw [smul_eq_mul, mul_one],
          TensorProduct.smul_tmul, h2m_zero m, tmul_zero]
      simpa using congrArg (TensorProduct.lid R₂ M₂) (hinj_t h0)
  exact not_subsingleton_iff_nontrivial.mpr nontrivial_stalk_zmod2Sheaf_primeTwo hsub

/-- At the closed point `(2)` of `Spec ℤ`, the stalk of `(ℤ / 2ℤ)^~` is not free over
`𝒪_{Spec ℤ, (2)}`. -/
theorem not_free_stalk_zmod2Sheaf_primeTwo :
    ¬ Module.Free ((Spec (CommRingCat.of ℤ)).presheaf.stalk primeTwoSpecZ)
      (zmod2Sheaf.presheaf.stalk primeTwoSpecZ) :=
  fun hFree ↦ not_flat_stalk_zmod2Sheaf_primeTwo (@Module.Flat.of_free _ _ _ _ _ hFree)

/-- The finitely presented skyscraper sheaf `(ℤ / 2ℤ)^~` on `Spec ℤ` is not finite locally free. -/
theorem not_isFiniteLocallyFree_zmod2Sheaf :
    ¬ isFiniteLocallyFree (Spec (CommRingCat.of ℤ)) zmod2Sheaf := by
  rw [isFiniteLocallyFree_iff_isFinitePresentation_and_forall_flat_stalk]
  exact fun h ↦ not_flat_stalk_zmod2Sheaf_primeTwo (h.2 primeTwoSpecZ)

/-- Separation witness on `Spec ℤ`: a finitely presented module with fiber jump that is not finite
locally free. -/
theorem exists_isFinitePresentation_not_isFiniteLocallyFree_specZ :
    ∃ M : (Spec (CommRingCat.of ℤ)).Modules, M.IsFinitePresentation ∧
      Subsingleton (M.fiber genericPointSpecZ) ∧
      Nonempty (Module.Basis (Fin 1) ((Spec (CommRingCat.of ℤ)).residueField primeTwoSpecZ)
        (M.fiber primeTwoSpecZ)) ∧ ¬ isFiniteLocallyFree (Spec (CommRingCat.of ℤ)) M :=
  ⟨zmod2Sheaf, inferInstance, subsingleton_fiber_zmod2Sheaf_genericPoint,
    nonempty_basis_fiber_zmod2Sheaf_primeTwo, not_isFiniteLocallyFree_zmod2Sheaf⟩

end AlgebraicGeometry.Scheme.Modules

end
