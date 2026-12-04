module

public import PaperLib.AlgebraicGeometry.Picard.Ample
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic

import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Trivialization
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.Topology.Sheaves.Skyscraper
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Mul
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.AlgebraicGeometry.Curves.Cohomology
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Pullback

/-!
# Global Generation on Opens, Viehweg Weak Positivity, and Nef Locally Free Sheaves

Let $X$ be a scheme and $U \subseteq X$ an open subset. An $\mathcal{O}_X$-module $\mathcal{F}$ is
**globally generated over $U$** (`AlgebraicGeometry.Scheme.Modules.IsGloballyGeneratedOn`) if at
every $x \in U$, $\mathcal{F}_x$ is generated over $\mathcal{O}_{X,x}$ by germs of global sections.
A finite locally free sheaf $\mathcal{E}$ on $X$ is **weakly positive over $U$**
(`FiniteLocallyFreeSheaf.IsWeaklyPositiveOn`) in Viehweg's sense if for some ample invertible sheaf
$\mathcal{H}$ and every $\alpha > 0$ there exists $\beta > 0$ with
$\mathrm{Sym}^{\alpha k}(\mathcal{E}) \otimes \mathcal{H}^{\otimes k}$ globally generated over $U$
for all $k > 0$ divisible by $\beta$. On a $k$-scheme $X$, $\mathcal{E}$ is **nef**
(`FiniteLocallyFreeSheaf.IsNef`) if every invertible quotient of $\gamma^* \mathcal{E}$ on a smooth
proper $k$-curve $\gamma : C \to X$ has nonnegative Euler-characteristic degree.

## Main declarations

- `AlgebraicGeometry.Scheme.Modules.IsGloballyGeneratedOn`: global generation over an open subset,
  permanence under quotients/tensors/symmetric powers/pullbacks, equivalence with
  `InvertibleSheaf.IsGloballyGenerated` at `⊤`, twisted global generation of `σ_* 𝒪_Y` for finite
  morphisms, and affine twisted-pushforward transfer.
- `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsWeaklyPositiveOnWith`,
  `IsWeaklyPositiveOn`, `IsWeaklyNegativeOn`: Viehweg weak positivity and weak negativity,
  ample-bundle independence, ampleness of ample $\otimes$ weakly positive line bundles, quotient
  permanence, and trace-splitting ascent and descent along finite morphisms.
- `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsNef`: nefness of finite locally free sheaves,
  pullback/quotient permanence, curve-lift descent, weak positivity implies nefness, and
  $\mathbb{P}^1_K$ witnesses.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

universe u

/-! ### Part 1: Global Generation over an Open Subset -/

namespace AlgebraicGeometry.Scheme.Modules

section GlobalGenerationOn

variable {X Y : Scheme.{u}}

/-- An $\mathcal{O}_X$-module `F` is **globally generated over an open subset** `U : X.Opens` if
for every point `x ∈ U`, the germs of global sections `Γ(F, ⊤)` generate the stalk `F_x` as an
`𝒪_{X,x}`-module. -/
def IsGloballyGeneratedOn (F : X.Modules) (U : X.Opens) : Prop :=
  ∀ x ∈ U, Submodule.span (X.presheaf.stalk x)
    (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.germ ⊤ x (Opens.mem_top x) s) = ⊤

/-- Definitional unfolding of `Scheme.Modules.IsGloballyGeneratedOn`. -/
theorem isGloballyGeneratedOn_def (F : X.Modules) (U : X.Opens) :
    F.IsGloballyGeneratedOn U =
      (∀ x ∈ U, Submodule.span (X.presheaf.stalk x)
        (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.germ ⊤ x (Opens.mem_top x) s) = ⊤) := by rfl

/-- Characterization of `Scheme.Modules.IsGloballyGeneratedOn`. -/
@[grind =]
theorem isGloballyGeneratedOn_iff {F : X.Modules} {U : X.Opens} :
    F.IsGloballyGeneratedOn U ↔
      ∀ x ∈ U, Submodule.span (X.presheaf.stalk x)
        (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.germ ⊤ x (Opens.mem_top x) s) = ⊤ := Iff.rfl

/-- Global generation on an open subset restricts monotonically to smaller open subsets. -/
theorem IsGloballyGeneratedOn.mono {F : X.Modules} {U V : X.Opens} (hVU : V ≤ U)
    (h : F.IsGloballyGeneratedOn U) : F.IsGloballyGeneratedOn V :=
  fun x hx ↦ h x (hVU hx)

/-- Every $\mathcal{O}_X$-module is vacuously globally generated over the empty open `⊥`. -/
@[simp]
theorem isGloballyGeneratedOn_bot (F : X.Modules) : F.IsGloballyGeneratedOn ⊥ :=
  fun _ hx ↦ False.elim hx

private lemma unit_section_eq_smul_res (V : X.Opens) (r : Γ(X, V)) :
    (show Γ(𝟙_ X.Modules, V) from r) = r • (𝟙_ X.Modules).presheaf.map V.leTop.op
      (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤))) := by
  rw [Scheme.Modules.unit_smul_eq_mul]
  exact (mul_one r).symm.trans (congrArg (r * ·) (map_one (X.presheaf.map V.leTop.op).hom).symm)

/-- The structure sheaf `𝟙_ X.Modules` is globally generated over every open subset `U`. -/
@[simp]
theorem isGloballyGeneratedOn_unit (U : X.Opens) : (𝟙_ X.Modules).IsGloballyGeneratedOn U := by
  intro x _; refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
  obtain ⟨V, hxV, r, rfl⟩ := (𝟙_ X.Modules).presheaf.exists_germ_eq y
  let one : Γ(𝟙_ X.Modules, ⊤) := (1 : Γ(X, ⊤)); let rX : Γ(X, V) := r
  have hg : (𝟙_ X.Modules).presheaf.germ V x hxV r =
      X.presheaf.germ V x hxV rX • (𝟙_ X.Modules).presheaf.germ ⊤ x (Opens.mem_top x) one :=
    (congrArg ((𝟙_ X.Modules).presheaf.germ V x hxV) (unit_section_eq_smul_res V rX)).trans (by
      rw [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply])
  rw [hg]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨one, rfl⟩)

private lemma stalkMapCommRing_eq_stalkFunctor_map {F G : X.Modules} (φ : F ⟶ G) (x : X)
    (y : F.presheaf.stalk x) :
    (_root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x φ.val y : G.presheaf.stalk x) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map φ.mapPresheaf y := by
  obtain ⟨V, hxV, s, rfl⟩ := F.presheaf.exists_germ_eq y
  exact (_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x φ.val V hxV s).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV φ.mapPresheaf s).symm

/-- A morphism of $\mathcal{O}_X$-modules whose stalk maps over `U` are surjective preserves global
generation over `U`. -/
theorem IsGloballyGeneratedOn.of_stalkMap_surjective {F G : X.Modules} {U : X.Opens} (φ : F ⟶ G)
    (hφ : ∀ x ∈ U, Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map φ.mapPresheaf))
    (hF : F.IsGloballyGeneratedOn U) : G.IsGloballyGeneratedOn U := by
  intro x hx
  let f : F.presheaf.stalk x →ₗ[X.presheaf.stalk x] G.presheaf.stalk x :=
    _root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x φ.val
  have hf_surj : Function.Surjective f := fun z ↦
    let ⟨y, hy⟩ := hφ x hx z; ⟨y, (stalkMapCommRing_eq_stalkFunctor_map φ x y).trans hy⟩
  have hmap : Submodule.map f (Submodule.span (X.presheaf.stalk x)
      (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.germ ⊤ x (Opens.mem_top x) s)) ≤
      Submodule.span (X.presheaf.stalk x)
        (Set.range fun t : Γ(G, ⊤) ↦ G.presheaf.germ ⊤ x (Opens.mem_top x) t) := by
    rw [Submodule.map_span]; refine Submodule.span_mono ?_; rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨φ.app ⊤ s, (_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x φ.val ⊤
      (Opens.mem_top x) s).symm⟩
  rw [hF x hx, Submodule.map_top, LinearMap.range_eq_top.mpr hf_surj] at hmap
  exact top_unique hmap

private lemma stalkMap_surjective_of_epi {F G : X.Modules} (φ : F ⟶ G) [hφ : Epi φ] (x : X) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map φ.mapPresheaf) := by
  let φ' : (F : _root_.SheafOfModules X.ringCatSheaf) ⟶ G := φ
  have hepi : Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map φ') :=
    @preserves_epi_of_preservesColimit _ _ _ _ (SheafOfModules.toSheaf X.ringCatSheaf) _ _ φ'
      inferInstance hφ
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr hepi) x

/-- Epimorphisms of $\mathcal{O}_X$-modules preserve global generation over any open `U`. -/
theorem IsGloballyGeneratedOn.of_epi {F G : X.Modules} {U : X.Opens} (φ : F ⟶ G) [Epi φ]
    (hF : F.IsGloballyGeneratedOn U) : G.IsGloballyGeneratedOn U :=
  IsGloballyGeneratedOn.of_stalkMap_surjective φ (fun x _ ↦ stalkMap_surjective_of_epi φ x) hF

/-- Global generation over an open subset is invariant under isomorphism of
$\mathcal{O}_X$-modules. -/
theorem isGloballyGeneratedOn_iff_of_iso {F G : X.Modules} (e : F ≅ G) (U : X.Opens) :
    F.IsGloballyGeneratedOn U ↔ G.IsGloballyGeneratedOn U :=
  ⟨fun h ↦ h.of_epi e.hom, fun h ↦ h.of_epi e.inv⟩

private noncomputable def modTensor (F G : X.Modules) : X.Modules :=
  TauCeti.SheafOfModules.tensorProduct X.sheaf F G

private noncomputable def modTensorStalkEquiv (F G : X.Modules) (x : X) :
    (modTensor F G).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      F.presheaf.stalk x ⊗[X.presheaf.stalk x] G.presheaf.stalk x :=
  TauCeti.SheafOfModules.tensorStalkEquiv X.sheaf F G x

/-- Global generation over `U` is closed under tensor products of $\mathcal{O}_X$-modules. -/
theorem IsGloballyGeneratedOn.tensor {F G : X.Modules} {U : X.Opens}
    (hF : F.IsGloballyGeneratedOn U) (hG : G.IsGloballyGeneratedOn U) :
    (F ⊗ G).IsGloballyGeneratedOn U := by
  let P : X.Modules := modTensor F G
  have hiso : F ⊗ G ≅ P := SheafOfModules.tensorUnderlyingIso F G ≪≫
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf F G).symm
  rw [isGloballyGeneratedOn_iff_of_iso hiso U]; intro x hx
  let e := modTensorStalkEquiv F G x
  let S : Submodule (X.presheaf.stalk x) (P.presheaf.stalk x) := Submodule.span (X.presheaf.stalk x)
    (Set.range fun s : Γ(P, ⊤) ↦ P.presheaf.germ ⊤ x (Opens.mem_top x) s)
  have hleft (a : F.presheaf.stalk x) (b : Γ(G, ⊤)) :
      e.symm (a ⊗ₜ[X.presheaf.stalk x] G.presheaf.germ ⊤ x (Opens.mem_top x) b) ∈ S := by
    have ha := (hF x hx).symm ▸ (Submodule.mem_top : a ∈ ⊤)
    refine Submodule.span_induction (fun _ ⟨s, hs⟩ ↦ hs ▸
        (TauCeti.SheafOfModules.tensorStalkEquiv_symm_tmul_germ X.sheaf F G x ⊤
          (Opens.mem_top x) s b).symm ▸ Submodule.subset_span ⟨_, rfl⟩)
      (by rw [TensorProduct.zero_tmul, map_zero]; exact S.zero_mem)
      (fun _ _ _ _ hu hv ↦ by rw [TensorProduct.add_tmul, map_add]; exact S.add_mem hu hv)
      (fun r _ _ hu ↦ by
        rw [← TensorProduct.smul_tmul', LinearEquiv.map_smul]; exact S.smul_mem r hu) ha
  have hall (z : F.presheaf.stalk x ⊗[X.presheaf.stalk x] G.presheaf.stalk x) : e.symm z ∈ S := by
    refine TensorProduct.inductionOn z (fun a b ↦ ?_)
      (fun _ _ hu hv ↦ by rw [map_add]; exact S.add_mem hu hv)
    have hb := (hG x hx).symm ▸ (Submodule.mem_top : b ∈ ⊤)
    exact Submodule.span_induction (fun _ ⟨t, ht⟩ ↦ ht ▸ hleft a t)
      (by rw [TensorProduct.tmul_zero, map_zero]; exact S.zero_mem)
      (fun _ _ _ _ hu hv ↦ by rw [TensorProduct.tmul_add, map_add]; exact S.add_mem hu hv)
      (fun r _ _ hu ↦ by rw [TensorProduct.tmul_smul, LinearEquiv.map_smul]; exact S.smul_mem r hu)
      hb
  exact Submodule.eq_top_iff'.mpr fun y ↦ by
    simpa only [LinearEquiv.symm_apply_apply] using hall (e y)

/-- Global generation over `U` is preserved by all symmetric powers `Symⁿ F`. -/
theorem IsGloballyGeneratedOn.symmetricPower {F : X.Modules} {U : X.Opens}
    (hF : F.IsGloballyGeneratedOn U) (n : ℕ) :
    IsGloballyGeneratedOn ((SheafOfModules.symmetricPower X.sheaf n).obj F) U := by
  induction n with
  | zero => exact (isGloballyGeneratedOn_iff_of_iso
      ((SheafOfModules.symmetricPowerZeroIso X.sheaf).app F) U).mpr (isGloballyGeneratedOn_unit U)
  | succ n ih =>
    have h1 := (isGloballyGeneratedOn_iff_of_iso
      ((SheafOfModules.symmetricPowerOneIso X.sheaf).app F) U).mpr hF
    exact @IsGloballyGeneratedOn.of_epi X _ _ U
      (SheafOfModules.symmetricPowerMul (R := X.sheaf) F n 1)
      (SheafOfModules.epi_symmetricPowerMul (R := X.sheaf) F n 1) (ih.tensor h1)

/-- Every free $\mathcal{O}_X$-module `SheafOfModules.free I` is globally generated over every open
subset `U`. -/
theorem isGloballyGeneratedOn_free (I : Type u) (U : X.Opens) :
    IsGloballyGeneratedOn (SheafOfModules.free (R := X.ringCatSheaf) I) U := by
  intro x _
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) I
  let S : Submodule (X.presheaf.stalk x) (F.presheaf.stalk x) := Submodule.span (X.presheaf.stalk x)
    (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.germ ⊤ x (Opens.mem_top x) s)
  let G := SheafOfModules.toSheaf X.ringCatSheaf ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{u} X.toTopCat ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hcol := isColimitOfPreserves G (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) I)
  let q : G.obj F ⟶ AddCommGrpCat.of (F.presheaf.stalk x ⧸ S) :=
    AddCommGrpCat.ofHom S.mkQ.toAddMonoidHom
  have hzero : q = 0 := hcol.hom_ext fun j ↦ by
    ext y; obtain ⟨V, hxV, r, rfl⟩ := (𝟙_ X.Modules).presheaf.exists_germ_eq y
    let ιj : (𝟙_ X.Modules) ⟶ F := SheafOfModules.ιFree (R := X.ringCatSheaf) j.as
    let one : Γ(𝟙_ X.Modules, ⊤) := (1 : Γ(X, ⊤)); let rX : Γ(X, V) := r
    have hnat : ιj.app V ((𝟙_ X.Modules).presheaf.map V.leTop.op one) =
        F.presheaf.map V.leTop.op (ιj.app ⊤ one) := ιj.mapPresheaf.naturality_apply V.leTop.op one
    have h1 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ιj.mapPresheaf
        ((𝟙_ X.Modules).presheaf.germ V x hxV r) =
        X.presheaf.germ V x hxV rX • F.presheaf.germ ⊤ x (Opens.mem_top x) (ιj.app ⊤ one) :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV ιj.mapPresheaf r).trans
        ((congrArg (fun z ↦ F.presheaf.germ V x hxV (ιj.app V z))
          (unit_section_eq_smul_res V rX)).trans (by
          rw [Hom.app_smul, Scheme.Modules.germ_smul, hnat, TopCat.Presheaf.germ_res_apply]))
    change S.mkQ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ιj.mapPresheaf
      ((𝟙_ X.Modules).presheaf.germ V x hxV r)) = 0
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ιj.app ⊤ one, rfl⟩)
  change Submodule.span (X.presheaf.stalk x)
    (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.germ ⊤ x (Opens.mem_top x) s) = ⊤
  exact Submodule.eq_top_iff'.mpr fun y ↦
    (Submodule.Quotient.mk_eq_zero S).mp (congrArg (fun f : G.obj F ⟶ _ ↦ f y) hzero)

private lemma epi_restrictFunctor_of_stalkMap_surjective {F G : X.Modules} {U : X.Opens}
    (φ : F ⟶ G)
    (hφ : ∀ x ∈ U, Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map φ.mapPresheaf)) :
    Epi ((restrictFunctor U.ι).map φ) := by
  let ψ' : ((restrictFunctor U.ι).obj F : _root_.SheafOfModules U.toScheme.ringCatSheaf) ⟶
      (restrictFunctor U.ι).obj G := (restrictFunctor U.ι).map φ
  have hloc : TopCat.Presheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map ψ').hom := by
    refine (TopCat.Presheaf.isLocallySurjective_iff _).mpr fun V t x hxV ↦ ?_
    let t' : Γ(G, U.ι ''ᵁ V) := t
    have hxImg : U.ι.base x ∈ U.ι ''ᵁ V := ⟨x, hxV, rfl⟩
    obtain ⟨s_x, hs_x⟩ := hφ (U.ι.base x) x.2 (G.presheaf.germ (U.ι ''ᵁ V) (U.ι.base x) hxImg t')
    obtain ⟨W₀, hxW₀, s₀, rfl⟩ := F.presheaf.exists_germ_eq s_x
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply W₀ (U.ι.base x) hxW₀ φ.mapPresheaf s₀] at hs_x
    obtain ⟨W, hxW, iW₀, iV, hWeq⟩ := G.presheaf.germ_eq (U.ι.base x) hxW₀ hxImg _ _ hs_x
    let W' : U.toScheme.Opens := U.ι ⁻¹ᵁ W
    have hW'V : W' ≤ V := fun z hz ↦
      let ⟨y, hyV, hyz⟩ := iV.le hz; (U.ι.isOpenEmbedding.injective hyz) ▸ hyV
    have hImgW' : U.ι ''ᵁ W' = W := by
      ext z; exact ⟨fun ⟨_, hy, hyz⟩ ↦ hyz ▸ hy, fun hz ↦ by
        obtain ⟨y, _, rfl⟩ := iV.le hz; exact ⟨y, hz, rfl⟩⟩
    let a : Γ((restrictFunctor U.ι).obj F, W') := F.presheaf.map (eqToHom hImgW' ≫ iW₀).op s₀
    refine ⟨W', hW'V, ⟨a, ?_⟩, hxW⟩
    change φ.app (U.ι ''ᵁ W') a = G.presheaf.map (U.ι.opensFunctor.map (homOfLE hW'V)).op t'
    have hres := congrArg (G.presheaf.map (eqToHom hImgW').op) hWeq
    rw [← Functor.map_comp_apply G.presheaf, ← Functor.map_comp_apply G.presheaf] at hres
    exact (φ.mapPresheaf.naturality_apply (eqToHom hImgW' ≫ iW₀).op s₀).trans
      (by rw [op_comp]; exact hres.trans (by congr 1))
  exact (SheafOfModules.toSheaf U.toScheme.ringCatSheaf).epi_of_epi_map
    ((TopCat.Sheaf.isLocallySurjective_iff_epi _).mp hloc)

private lemma stalkMap_surjective_of_epi_restrictFunctor {F G : X.Modules} {U : X.Opens}
    (φ : F ⟶ G) [hφ : Epi ((restrictFunctor U.ι).map φ)] {x : X} (hx : x ∈ U) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map φ.mapPresheaf) := by
  let ψ' : ((restrictFunctor U.ι).obj F : _root_.SheafOfModules U.toScheme.ringCatSheaf) ⟶
      (restrictFunctor U.ι).obj G := (restrictFunctor U.ι).map φ
  have hloc := (TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr
    (@preserves_epi_of_preservesColimit _ _ _ _ (SheafOfModules.toSheaf U.toScheme.ringCatSheaf)
      _ _ ψ' inferInstance hφ)
  intro y; obtain ⟨V, hxV, g, rfl⟩ := G.presheaf.exists_germ_eq y
  have hImgV' : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) ≤ V := fun _ ⟨_, hu, huz⟩ ↦ huz ▸ hu
  let g' : Γ((restrictFunctor U.ι).obj G, U.ι ⁻¹ᵁ V) := G.presheaf.map (homOfLE hImgV').op g
  obtain ⟨W', hW'V', ⟨a, ha⟩, hxW'⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).mp hloc (U.ι ⁻¹ᵁ V) g' ⟨x, hx⟩ hxV
  let a' : Γ((restrictFunctor U.ι).obj F, W') := a
  have ha' : ((restrictFunctor U.ι).map φ).app W' a' =
      G.presheaf.map (U.ι.opensFunctor.map (homOfLE hW'V')).op g' := ha
  have hxImgW' : x ∈ U.ι ''ᵁ W' := ⟨⟨x, hx⟩, hxW', rfl⟩
  refine ⟨F.presheaf.germ (U.ι ''ᵁ W') x hxImgW' a', ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply (U.ι ''ᵁ W') x hxImgW' φ.mapPresheaf a']
  change G.presheaf.germ (U.ι ''ᵁ W') x hxImgW' (((restrictFunctor U.ι).map φ).app W' a') = _
  rw [ha', G.presheaf.germ_res_apply, G.presheaf.germ_res_apply]

/-- Pullback along any scheme morphism `f : Y ⟶ X` preserves global generation from `U` to
`f ⁻¹ᵁ U`. -/
theorem IsGloballyGeneratedOn.pullback (f : Y ⟶ X) {F : X.Modules} {U : X.Opens}
    (hF : F.IsGloballyGeneratedOn U) : ((pullback f).obj F).IsGloballyGeneratedOn (f ⁻¹ᵁ U) := by
  let F0 : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) Γ(F, ⊤)
  let ev : F0 ⟶ F := (SheafOfModules.freeHomEquiv F).symm F.sectionsEquivTop.symm
  have hev_surj : ∀ x ∈ U, Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ev.mapPresheaf) := fun x hx ↦ by
    let l : F0.presheaf.stalk x →ₗ[X.presheaf.stalk x] F.presheaf.stalk x :=
      _root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x ev.val
    have hrange : LinearMap.range l = ⊤ := by
      refine top_unique ?_; rw [← hF x hx, Submodule.span_le]; rintro _ ⟨s, rfl⟩
      let ιs : (𝟙_ X.Modules) ⟶ F0 := SheafOfModules.ιFree (R := X.ringCatSheaf) s
      let one : Γ(𝟙_ X.Modules, ⊤) := (1 : Γ(X, ⊤))
      refine ⟨F0.presheaf.germ ⊤ x (Opens.mem_top x) (ιs.app ⊤ one), ?_⟩
      have happ : ev.val.app (op ⊤) (ιs.app ⊤ one) = s := by
        have h1 : (F.unitHomEquiv (ιs ≫ ev)).val (op ⊤) = ev.val.app (op ⊤) (ιs.app ⊤ one) := rfl
        rw [← h1, ← F.sectionsEquivTop_apply]
        exact (congrArg F.sectionsEquivTop
          (congrFun ((SheafOfModules.freeHomEquiv F).apply_symm_apply F.sectionsEquivTop.symm)
            s)).trans (F.sectionsEquivTop.apply_symm_apply s)
      exact (_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x ev.val ⊤
        (Opens.mem_top x) (ιs.app ⊤ one)).trans
        (congrArg (F.presheaf.germ ⊤ x (Opens.mem_top x)) happ)
    intro y; obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp hrange y
    exact ⟨z, (stalkMapCommRing_eq_stalkFunctor_map ev x z).symm.trans hz⟩
  let fU : (f ⁻¹ᵁ U).toScheme ⟶ U.toScheme := f.resLE U (f ⁻¹ᵁ U) le_rfl
  have hEpiPull := @Functor.map_epi _ _ _ _ (Scheme.Modules.pullback fU) _ _ _ _
    (epi_restrictFunctor_of_stalkMap_surjective ev hev_surj)
  let natIso := restrictPullbackIso f U (f ⁻¹ᵁ U) le_rfl
  have hEpiRes : Epi ((restrictFunctor (f ⁻¹ᵁ U).ι).map ((Scheme.Modules.pullback f).map ev)) := by
    have hnat : ((restrictFunctor (f ⁻¹ᵁ U).ι).map ((Scheme.Modules.pullback f).map ev)) =
        natIso.hom.app F0 ≫ (Scheme.Modules.pullback fU).map ((restrictFunctor U.ι).map ev) ≫
          natIso.inv.app F := by
      change _ = natIso.hom.app F0 ≫
        (restrictFunctor U.ι ⋙ Scheme.Modules.pullback fU).map ev ≫ natIso.inv.app F
      rw [← natIso.hom.naturality_assoc ev, Iso.hom_inv_id_app, Category.comp_id]; rfl
    rw [hnat]
    exact @epi_comp _ _ _ _ _ (natIso.hom.app F0) inferInstance _
      (@epi_comp _ _ _ _ _ _ hEpiPull (natIso.inv.app F) inferInstance)
  exact IsGloballyGeneratedOn.of_stalkMap_surjective ((Scheme.Modules.pullback f).map ev)
    (fun y hy ↦ @stalkMap_surjective_of_epi_restrictFunctor _ _ _ _
      ((Scheme.Modules.pullback f).map ev) hEpiRes y hy)
    ((isGloballyGeneratedOn_iff_of_iso
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom Γ(F, ⊤)) (f ⁻¹ᵁ U)).mpr
      (isGloballyGeneratedOn_free Γ(F, ⊤) (f ⁻¹ᵁ U)))

private lemma span_eq_top_of_forall_germ_span_eq_top {F : X.Modules} [F.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) (T : Set Γ(F, V))
    (hT : ∀ x : V, Submodule.span (X.presheaf.stalk x) (F.germₗ x '' T) = ⊤) :
    Submodule.span Γ(X, V) T = ⊤ := by
  let N : Submodule Γ(X, V) Γ(F, V) := Submodule.span Γ(X, V) T
  refine Submodule.eq_top_iff'.mpr fun m ↦ ?_
  let I : Ideal Γ(X, V) := N.colon (Submodule.span Γ(X, V) {m})
  by_contra hm
  have hI_ne : I ≠ ⊤ := fun htop ↦ hm <| by
    simpa only [one_smul] using Submodule.mem_colon.mp (htop.symm ▸ Submodule.mem_top : (1 : _) ∈ I)
      m (Submodule.subset_span rfl)
  obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hI_ne
  have : P.IsPrime := hPmax.isPrime; let x : V := hV.isoSpec.inv.base ⟨P, inferInstance⟩
  have hPeq : (hV.primeIdealOf x).asIdeal = P :=
    congrArg (fun g : Spec Γ(X, V) ⟶ Spec Γ(X, V) ↦ (g.base ⟨P, inferInstance⟩).asIdeal)
      hV.isoSpec.inv_hom_id
  have hloc := F.isLocalizedModule_germₗ x hV; have hring := hV.isLocalization_stalk x
  let S : Submonoid Γ(X, V) := (hV.primeIdealOf x).asIdeal.primeCompl
  have hclear : ∀ y ∈ Submodule.span (X.presheaf.stalk x) (F.germₗ x '' T),
      ∃ (b : S) (n : Γ(F, V)), n ∈ N ∧ b • y = F.germₗ x n := fun y hy ↦ by
    refine Submodule.span_induction
      (fun _ ⟨t, ht, h⟩ ↦ h ▸ ⟨1, t, Submodule.subset_span ht, one_smul S _⟩)
      ⟨1, 0, N.zero_mem, by rw [smul_zero, map_zero]⟩ ?_ ?_ hy
    · rintro u v _ _ ⟨b₁, n₁, hn₁, h₁⟩ ⟨b₂, n₂, hn₂, h₂⟩
      refine ⟨b₁ * b₂, (b₂ : Γ(X, V)) • n₁ + (b₁ : Γ(X, V)) • n₂,
        N.add_mem (N.smul_mem _ hn₁) (N.smul_mem _ hn₂), ?_⟩
      rw [smul_add, mul_smul, smul_comm b₁ b₂ u, h₁, mul_smul, h₂, map_add, LinearMap.map_smul,
        LinearMap.map_smul]; rfl
    · rintro r u _ ⟨b, n, hn, hu⟩
      obtain ⟨⟨a, c⟩, hac⟩ := IsLocalization.surj S r
      refine ⟨c * b, a • n, N.smul_mem a hn, ?_⟩
      have hcr : c • (r • u) = a • u := by
        rw [Submonoid.smul_def, Scheme.Modules.section_smul_stalk_def,
          Scheme.Modules.section_smul_stalk_def, smul_smul, mul_comm]
        exact congrArg (· • u) hac
      calc (c * b) • (r • u) = b • (c • (r • u)) := by rw [mul_comm, mul_smul]
        _ = a • (b • u) := by
          rw [hcr, Submonoid.smul_def, Submonoid.smul_def, smul_comm (b : Γ(X, V)) a u]
        _ = F.germₗ x (a • n) := by rw [hu, LinearMap.map_smul]
  obtain ⟨b, n, hn, hbm⟩ := hclear _ ((hT x).symm ▸ Submodule.mem_top)
  obtain ⟨d, hd⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := F.germₗ x)
    ((LinearMap.map_smul (F.germₗ x) (b : Γ(X, V)) m).trans hbm)
  rw [Submonoid.smul_def, Submonoid.smul_def] at hd
  have hdb_mem : ((d * b : S) : Γ(X, V)) ∈ I := Submodule.mem_colon.mpr fun z hz ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have : ((d * b : S) : Γ(X, V)) • (r • m) = r • ((d : Γ(X, V)) • n) := by
      rw [smul_comm _ r, Submonoid.coe_mul, mul_smul, hd]
    rw [this]; exact N.smul_mem r (N.smul_mem _ hn)
  exact (d * b).2 (hPeq.symm ▸ hIP hdb_mem)

/-- For a quasi-coherent $\mathcal{O}_X$-module `F` globally generated over an open `U`, global
sections `Γ(F, ⊤)` generate `Γ(F, V)` over `Γ(X, V)` on every affine open `V ≤ U`. -/
theorem IsGloballyGeneratedOn.span_sections_eq_top {F : X.Modules} [F.IsQuasicoherent]
    {U V : X.Opens} (hF : F.IsGloballyGeneratedOn U) (hVU : V ≤ U) (hV : IsAffineOpen V) :
    Submodule.span Γ(X, V) (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.map V.leTop.op s) = ⊤ := by
  refine span_eq_top_of_forall_germ_span_eq_top hV _ fun x ↦ ?_
  have himg : F.germₗ x '' (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.map V.leTop.op s) =
      Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.germ ⊤ x (Opens.mem_top x) s := by
    ext y; refine ⟨fun ⟨_, ⟨s, rfl⟩, h⟩ ↦ ⟨s, h.symm.trans ((germₗ_apply F x _).trans
      (F.presheaf.germ_res_apply V.leTop x x.2 s)) |>.symm⟩, fun ⟨s, h⟩ ↦ ⟨_, ⟨s, rfl⟩,
      ((germₗ_apply F x _).trans (F.presheaf.germ_res_apply V.leTop x x.2 s)).trans h⟩⟩
  rw [himg]; exact hF x (hVU x.2)

/-- **Affine twisted-pushforward transfer of global generation.** Let `σ : Y ⟶ X` be an affine
morphism, `G : Y.Modules` a quasi-coherent module globally generated over `σ ⁻¹ᵁ U`, and
`A : X.Modules` such that `σ_* 𝒪_Y ⊗ A` is globally generated over `U`. Then `σ_* G ⊗ A` is
globally generated over `U`. -/
theorem IsGloballyGeneratedOn.pushforward_tensor_of_isAffineHom (σ : Y ⟶ X) [IsAffineHom σ]
    {G : Y.Modules} [G.IsQuasicoherent] {U : X.Opens}
    (hG : G.IsGloballyGeneratedOn (σ ⁻¹ᵁ U)) {A : X.Modules}
    (hA : ((pushforward σ).obj (𝟙_ Y.Modules) ⊗ A).IsGloballyGeneratedOn U) :
    ((pushforward σ).obj G ⊗ A).IsGloballyGeneratedOn U := by
  let F : X.Modules := (pushforward σ).obj G
  let B : X.Modules := (pushforward σ).obj (𝟙_ Y.Modules)
  let P : X.Modules := modTensor F A; let Q : X.Modules := modTensor B A
  have hiso : F ⊗ A ≅ P := SheafOfModules.tensorUnderlyingIso F A ≪≫
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf F A).symm
  have hisoQ : B ⊗ A ≅ Q := SheafOfModules.tensorUnderlyingIso B A ≪≫
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf B A).symm
  have hQ : Q.IsGloballyGeneratedOn U := (isGloballyGeneratedOn_iff_of_iso hisoQ U).mp hA
  rw [isGloballyGeneratedOn_iff_of_iso hiso U]; intro x hx
  let e := modTensorStalkEquiv F A x; let eQ := modTensorStalkEquiv B A x
  let S : Submodule (X.presheaf.stalk x) (P.presheaf.stalk x) := Submodule.span (X.presheaf.stalk x)
    (Set.range fun s : Γ(P, ⊤) ↦ P.presheaf.germ ⊤ x (Opens.mem_top x) s)
  have hfrom_s (s : Γ(G, ⊤)) (b : B.presheaf.stalk x) (a : A.presheaf.stalk x) :
      let ψ : B ⟶ F := (pushforward σ).map (G.unitHomEquivTop.symm s)
      e.symm (_root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x ψ.val b ⊗ₜ a) ∈ S := by
    intro ψ
    let ψ' : (B : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ⟶ F := ψ
    let idA : (A : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ⟶ A := 𝟙 A
    let Φ : Q ⟶ P := (TauCeti.SheafOfModules.tensorProductIso X.sheaf B A).hom ≫
      (_root_.PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
        X.sheaf).obj)).map (ψ'.val ⊗ₘ idA.val) ≫
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf F A).inv
    let fΦ : Q.presheaf.stalk x →ₗ[X.presheaf.stalk x] P.presheaf.stalk x :=
      _root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x Φ.val
    let fA : A.presheaf.stalk x →ₗ[X.presheaf.stalk x] A.presheaf.stalk x :=
      _root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x idA.val
    let fψ : B.presheaf.stalk x →ₗ[X.presheaf.stalk x] F.presheaf.stalk x :=
      _root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x ψ.val
    have hnat : e (fΦ (eQ.symm (b ⊗ₜ a))) = TensorProduct.map fψ fA (eQ (eQ.symm (b ⊗ₜ a))) :=
      LinearMap.congr_fun (TauCeti.SheafOfModules.tensorStalkEquiv_naturality X.sheaf B A x ψ' idA)
        (eQ.symm (b ⊗ₜ a))
    have hid : fA a = a := by
      obtain ⟨W, hxW, w, rfl⟩ := A.presheaf.exists_germ_eq a
      exact _root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x idA.val W hxW w
    rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, hid] at hnat
    have heq : e.symm (fψ b ⊗ₜ a) = fΦ (eQ.symm (b ⊗ₜ a)) := by
      rw [← hnat, LinearEquiv.symm_apply_apply]
    change e.symm (fψ b ⊗ₜ a) ∈ S; rw [heq]
    have hq := (hQ x hx).symm ▸ (Submodule.mem_top : eQ.symm (b ⊗ₜ a) ∈ ⊤)
    refine Submodule.span_induction (fun _ ⟨t, ht⟩ ↦ ht ▸
        (_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x Φ.val ⊤
          (Opens.mem_top x) t).symm ▸ Submodule.subset_span ⟨Φ.app ⊤ t, rfl⟩)
      (by rw [map_zero]; exact S.zero_mem)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact S.add_mem hu hv)
      (fun r _ _ hu ↦ by rw [LinearMap.map_smul]; exact S.smul_mem r hu) hq
  have hpure (f : F.presheaf.stalk x) (a : A.presheaf.stalk x) :
      e.symm (f ⊗ₜ[X.presheaf.stalk x] a) ∈ S := by
    obtain ⟨V₀, hxV₀, m₀, rfl⟩ := F.presheaf.exists_germ_eq f
    obtain ⟨_, ⟨V, hVaff, rfl⟩, hxV, hVle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (⟨hxV₀, hx⟩ : x ∈ V₀ ⊓ U) (V₀ ⊓ U).isOpen
    have hVle' : V ≤ V₀ ⊓ U := hVle
    let m : Γ(G, σ ⁻¹ᵁ V) := F.presheaf.map (homOfLE (hVle'.trans inf_le_left)).op m₀
    let germF : Γ(G, σ ⁻¹ᵁ V) →+ F.presheaf.stalk x := (F.presheaf.germ V x hxV).hom
    rw [(F.presheaf.germ_res_apply (homOfLE (hVle'.trans inf_le_left)) x hxV m₀).symm]
    have hspan : m ∈ Submodule.span Γ(Y, σ ⁻¹ᵁ V)
        (Set.range fun s : Γ(G, ⊤) ↦ G.presheaf.map (σ ⁻¹ᵁ V).leTop.op s) :=
      (hG.span_sections_eq_top (Set.preimage_mono (hVle'.trans inf_le_right))
        (hVaff.preimage σ)).symm ▸ Submodule.mem_top
    have hind : ∀ z ∈ Submodule.span Γ(Y, σ ⁻¹ᵁ V)
        (Set.range fun s : Γ(G, ⊤) ↦ G.presheaf.map (σ ⁻¹ᵁ V).leTop.op s),
        ∀ r : Γ(Y, σ ⁻¹ᵁ V), e.symm (germF (r • z) ⊗ₜ[X.presheaf.stalk x] a) ∈ S := fun z hz ↦ by
      refine Submodule.span_induction (fun _ ⟨s, hs⟩ r ↦ ?_)
        (fun _ ↦ by rw [smul_zero, map_zero, TensorProduct.zero_tmul, map_zero]; exact S.zero_mem)
        (fun _ _ _ _ hu hv r ↦ by
          rw [smul_add, map_add, TensorProduct.add_tmul, map_add]; exact S.add_mem (hu r) (hv r))
        (fun c _ _ hu r ↦ by rw [← mul_smul]; exact hu (r * c)) hz
      subst hs; let ψ : B ⟶ F := (pushforward σ).map (G.unitHomEquivTop.symm s)
      have hfg : germF (r • G.presheaf.map (σ ⁻¹ᵁ V).leTop.op s) =
          _root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x ψ.val
            (B.presheaf.germ V x hxV r) :=
        (congrArg (F.presheaf.germ V x hxV)
          (G.unitHomEquivTop_symm_val_app s (σ ⁻¹ᵁ V) r).symm).trans
          (_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x ψ.val V hxV r).symm
      rw [hfg]; exact hfrom_s s (B.presheaf.germ V x hxV r) a
    have h1 := hind m hspan 1; rw [one_smul] at h1; exact h1
  have hall (z : F.presheaf.stalk x ⊗[X.presheaf.stalk x] A.presheaf.stalk x) : e.symm z ∈ S :=
    TensorProduct.inductionOn z hpure (fun _ _ hu hv ↦ by rw [map_add]; exact S.add_mem hu hv)
  exact Submodule.eq_top_iff'.mpr fun y ↦ by
    simpa only [LinearEquiv.symm_apply_apply] using hall (e y)

private lemma map_mulPowSection_aux {X : Scheme.{u}}
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    {M : TauCeti.AlgebraicGeometry.InvertibleSheaf X} {m : ℕ}
    (d : ℕ) {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (w : Γ((L.tensorPowLeft M m).obj, U)) :
    (L.tensorPowLeft M (m + d)).obj.presheaf.map j.op (L.mulPowSection d U s w) =
      L.mulPowSection d V (L.obj.presheaf.map j.op s)
        ((L.tensorPowLeft M m).obj.presheaf.map j.op w) := by
  induction d with
  | zero => simp only [Nat.add_zero, TauCeti.AlgebraicGeometry.InvertibleSheaf.mulPowSection_zero]
  | succ d ih =>
    simp only [TauCeti.AlgebraicGeometry.InvertibleSheaf.mulPowSection_succ]
    exact (TauCeti.AlgebraicGeometry.InvertibleSheaf.map_tmulSection L
      (L.tensorPowLeft M (m + d)) j s (L.mulPowSection d U s w)).trans (congrArg _ ih)

private lemma mulPowSection_tensorPowLeftSection_aux {X : Scheme.{u}}
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (m d : ℕ) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    L.mulPowSection (M := M) (m := m) d U s (L.tensorPowLeftSection M m U s t) =
      L.tensorPowLeftSection M (m + d) U s t := by
  induction d with
  | zero => simp only [Nat.add_zero, TauCeti.AlgebraicGeometry.InvertibleSheaf.mulPowSection_zero]
  | succ d ih =>
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.mulPowSection_succ, ih]
    exact (L.tensorPowLeftSection_succ M (m + d) U s t).symm

private lemma ring_map_eqToHom_cancel {T : TopCat} (P : TopCat.Presheaf CommRingCat.{u} T)
    {U V : TopologicalSpace.Opens T} (h : U = V) (x : P.obj (.op U)) :
    P.map (eqToHom h).op (P.map (eqToHom h.symm).op x) = x := by subst h; simp

private lemma grp_map_eqToHom_cancel {T : TopCat} (P : TopCat.Presheaf AddCommGrpCat.{u} T)
    {U V : TopologicalSpace.Opens T} (h : U = V) (x : P.obj (.op U)) :
    P.map (eqToHom h).op (P.map (eqToHom h.symm).op x) = x := by subst h; simp

private lemma span_germ_eq_top_of_span_sections_eq_top {F : X.Modules} [F.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) (x : V)
    (hspan : Submodule.span Γ(X, V)
      (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.map V.leTop.op s) = ⊤) :
    Submodule.span (X.presheaf.stalk x)
      (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.germ ⊤ x (Opens.mem_top x) s) = ⊤ := by
  have hloc := F.isLocalizedModule_germₗ x hV; have hring := hV.isLocalization_stalk x
  refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
  obtain ⟨⟨m₁, s₀⟩, hm₁⟩ := IsLocalizedModule.surj
    (hV.primeIdealOf x).asIdeal.primeCompl (F.germₗ x) y
  have hm₁_mem := hspan.symm ▸ (Submodule.mem_top : m₁ ∈ ⊤)
  have hgerm_mem : F.germₗ x m₁ ∈ Submodule.span (X.presheaf.stalk x)
      (Set.range fun s : Γ(F, ⊤) ↦ F.presheaf.germ ⊤ x (Opens.mem_top x) s) :=
    Submodule.span_induction (fun _ ⟨s, hs⟩ ↦ by
        subst hs; rw [germₗ_apply, F.presheaf.germ_res_apply]; exact Submodule.subset_span ⟨s, rfl⟩)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun _ _ _ hu ↦ by
        rw [LinearMap.map_smul, Scheme.Modules.section_smul_stalk_def]
        exact Submodule.smul_mem _ _ hu) hm₁_mem
  obtain ⟨u, hu_eq⟩ := IsLocalization.map_units (X.presheaf.stalk x) s₀
  rw [show y = (u⁻¹ : (X.presheaf.stalk x)ˣ) • F.germₗ x m₁ by
    rw [← hm₁, Submonoid.smul_def, ← algebraMap_smul (X.presheaf.stalk x) (s₀ : Γ(X, V)) y,
      ← hu_eq, Units.smul_def, smul_smul, Units.inv_mul, one_smul]]
  exact Submodule.smul_mem _ _ hgerm_mem

/-- **Twisted global generation of `σ_* 𝒪_Y` for a finite morphism.** If `σ : Y ⟶ X` is finite
and `H` is an ample invertible sheaf on `X`, there exists `m > 0` such that `H^{\otimes m}` is
globally generated and `σ_* 𝒪_Y ⊗ H^{\otimes m}` is globally generated over `⊤`. -/
theorem exists_isGloballyGeneratedOn_pushforward_unit_tensor_npow (σ : Y ⟶ X) [IsFinite σ]
    {H : TauCeti.AlgebraicGeometry.InvertibleSheaf X} (hH : H.IsAmple) :
    ∃ m : ℕ, 0 < m ∧ (H.npow m).IsGloballyGenerated ∧
      ((pushforward σ).obj (𝟙_ Y.Modules) ⊗ (H.npow m).obj).IsGloballyGeneratedOn ⊤ := by
  classical
  open TauCeti.AlgebraicGeometry in
  have hH' := InvertibleSheaf.isAmple_iff.mp hH
  have _ : CompactSpace X := hH'.compactSpace
  have hHY : (LineBundleClass.mk ((InvertibleSheaf.pullback σ).obj H)).IsAmple := by
    rw [← LineBundleClass.pullback_mk]; exact hH'.pullback_of_isFinite σ
  have _ : CompactSpace Y := hHY.compactSpace
  have _ : QuasiSeparatedSpace Y := hHY.quasiSeparatedSpace
  obtain ⟨m₀, hm₀, hgen⟩ := hH'.exists_forall_ge_isGloballyGenerated (InvertibleSheaf.trivial X)
  let L := H.npow m₀
  choose sx hsx hVx_aff using (hgen m₀ le_rfl L (by
    rw [InvertibleSheaf.mk_npow, LineBundleClass.mk_trivial, mul_one])).2
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (L.obj.nonvanishingLocus (sx x) : Set X))
    (fun x ↦ (L.obj.nonvanishingLocus (sx x)).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hsx x⟩)
  let LY := (InvertibleSheaf.pullback σ).obj L
  let unitY : InvertibleSheaf Y := ⟨𝟙_ Y.Modules, inferInstance⟩
  let sY (i : F) : Γ(LY.obj, ⊤) := σ.pullbackSections L.obj ⊤ (sx i.1)
  have hsY (i : F) : LY.obj.nonvanishingLocus (sY i) = σ ⁻¹ᵁ L.obj.nonvanishingLocus (sx i.1) :=
    InvertibleSheaf.nonvanishingLocus_pullbackSections σ L ⊤ (sx i.1)
  have hfin (i : F) : ∃ (n : ℕ) (g : Fin n → Γ(unitY.obj, LY.obj.nonvanishingLocus (sY i))),
      Submodule.span Γ(X, L.obj.nonvanishingLocus (sx i.1))
        (Set.range fun j : Fin n ↦
          (show Γ((pushforward σ).obj (𝟙_ Y.Modules), L.obj.nonvanishingLocus (sx i.1)) from
            Y.presheaf.map (eqToHom (hsY i).symm).op (g j))) = ⊤ := by
    have _ := (𝟙_ Y.Modules).finite_sections_pushforward σ _ (hVx_aff i.1)
    obtain ⟨n, g₀, hg₀⟩ := Module.Finite.exists_fin (R := Γ(X, L.obj.nonvanishingLocus (sx i.1)))
      (M := Γ((pushforward σ).obj (𝟙_ Y.Modules), L.obj.nonvanishingLocus (sx i.1)))
    refine ⟨n, fun j ↦ Y.presheaf.map (eqToHom (hsY i)).op (g₀ j), ?_⟩
    have hrange : (Set.range fun j : Fin n ↦
        (show Γ((pushforward σ).obj (𝟙_ Y.Modules), L.obj.nonvanishingLocus (sx i.1)) from
          Y.presheaf.map (eqToHom (hsY i).symm).op
            (Y.presheaf.map (eqToHom (hsY i)).op (g₀ j)))) = Set.range g₀ := by
      ext z
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (ring_map_eqToHom_cancel Y.presheaf (hsY i).symm _).symm.trans hj⟩,
        fun ⟨j, hj⟩ ↦ ⟨j, (ring_map_eqToHom_cancel Y.presheaf (hsY i).symm _).trans hj⟩⟩
    rw [hrange, hg₀]
  choose ni gi hgi using hfin
  choose qij _ uij huij _ using fun (i : F) (j : Fin (ni i)) ↦
    LY.exists_tensorPowLeftSection_nonvanishingLocus_eq unitY (sY i) (gi i j)
  let q : ℕ := (Finset.univ.sup fun p : Σ i : F, Fin (ni i) ↦ qij p.1 p.2) + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  have hq_ge (i : F) (j : Fin (ni i)) : qij i j ≤ q :=
    (Finset.le_sup (f := fun p : Σ i : F, Fin (ni i) ↦ qij p.1 p.2)
      (Finset.mem_univ ⟨i, j⟩)).trans (Nat.le_succ _)
  let N := LY.tensorPowLeft unitY q
  have hpush_gg : ((pushforward σ).obj N.obj).IsGloballyGeneratedOn ⊤ := by
    intro x _; obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    let i : F := ⟨z, hzF⟩; let V : X.Opens := L.obj.nonvanishingLocus (sx z)
    let W : Y.Opens := LY.obj.nonvanishingLocus (sY i); have hWV : W = σ ⁻¹ᵁ V := hsY i
    have hVaff : IsAffineOpen V := hVx_aff z
    have hWaff : IsAffineOpen W := hWV.symm ▸ hVaff.preimage σ
    let oneW : Γ(unitY.obj, W) := (1 : Γ(Y, W))
    let w₀ : Γ(N.obj, W) :=
      LY.tensorPowLeftSection unitY q W (LY.obj.presheaf.map W.leTop.op (sY i)) oneW
    have hw₀_nv : N.obj.nonvanishingLocus w₀ = W := by
      have honeW_nv : unitY.obj.nonvanishingLocus oneW = W :=
        (Scheme.Modules.nonvanishingLocus_unit (X := Y) (1 : Γ(Y, W))).trans Y.basicOpen_one
      rw [LY.nonvanishingLocus_tensorPowLeftSection_of_pos unitY hq_pos,
        Scheme.Modules.nonvanishingLocus_map, honeW_nv, inf_idem, inf_idem]
    have hspan_w₀ : Submodule.span Γ(Y, W) {w₀} = ⊤ :=
      span_eq_top_of_forall_germ_span_eq_top hWaff {w₀} fun y ↦ by
        rw [Set.image_singleton, germₗ_apply]
        exact (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem y.2).mp (hw₀_nv.symm ▸ y.2)
    have hvij_ex (j : Fin (ni i)) :
        ∃ v : Γ(N.obj, ⊤), N.obj.presheaf.map W.leTop.op v = (show Γ(Y, W) from gi i j) • w₀ := by
      have hmul : (LY.tensorPowLeft unitY (qij i j + (q - qij i j))).obj.presheaf.map W.leTop.op
          (LY.mulPowSection (q - qij i j) ⊤ (sY i) (uij i j)) =
          LY.tensorPowLeftSection unitY (qij i j + (q - qij i j)) W
            (LY.obj.presheaf.map W.leTop.op (sY i)) (gi i j) := by
        rw [map_mulPowSection_aux, huij i j, mulPowSection_tensorPowLeftSection_aux]
      have hsmul : LY.tensorPowLeftSection unitY q W (LY.obj.presheaf.map W.leTop.op (sY i))
          (gi i j) = (show Γ(Y, W) from gi i j) • w₀ := by
        have h1 : gi i j = (show Γ(Y, W) from gi i j) • oneW := by
          rw [Scheme.Modules.unit_smul_eq_mul, mul_one]
        conv_lhs => rw [h1]
        exact LY.tensorPowLeftSection_smul_right unitY q W _ _ oneW
      have hcast : ∀ {q' : ℕ} (hq' : q' = q) (v : Γ((LY.tensorPowLeft unitY q').obj, ⊤)),
          (LY.tensorPowLeft unitY q').obj.presheaf.map W.leTop.op v =
            LY.tensorPowLeftSection unitY q' W (LY.obj.presheaf.map W.leTop.op (sY i)) (gi i j) →
          ∃ v' : Γ(N.obj, ⊤), N.obj.presheaf.map W.leTop.op v' =
            LY.tensorPowLeftSection unitY q W (LY.obj.presheaf.map W.leTop.op (sY i)) (gi i j) := by
        intro q' hq' v hv; subst hq'; exact ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := hcast (Nat.add_sub_of_le (hq_ge i j)) _ hmul; exact ⟨v', hv'.trans hsmul⟩
    choose vij hvij_res using hvij_ex
    have hspan_V : Submodule.span Γ(X, V) (Set.range fun s : Γ((pushforward σ).obj N.obj, ⊤) ↦
        ((pushforward σ).obj N.obj).presheaf.map V.leTop.op s) = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun t ↦ ?_
      let tW : Γ(N.obj, W) := N.obj.presheaf.map (eqToHom hWV).op t
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan_w₀.symm ▸ Submodule.mem_top : tW ∈ _)
      let aV : Γ((pushforward σ).obj (𝟙_ Y.Modules), V) := Y.presheaf.map (eqToHom hWV.symm).op a
      let toW : Γ((pushforward σ).obj (𝟙_ Y.Modules), V) →+ Γ(Y, W) :=
        (Y.presheaf.map (eqToHom hWV).op).hom.toAddMonoidHom
      let fromW : Γ(N.obj, W) →+ Γ((pushforward σ).obj N.obj, V) :=
        (N.obj.presheaf.map (eqToHom hWV.symm).op).hom
      have ht_eq : t = fromW (toW aV • w₀) := by
        rw [show toW aV = a from ring_map_eqToHom_cancel Y.presheaf hWV a, ha,
          show fromW tW = t from grp_map_eqToHom_cancel N.obj.presheaf hWV.symm t]
      rw [ht_eq]
      have haV := (hgi i).symm ▸ (Submodule.mem_top : aV ∈ ⊤)
      refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_)
        (by rw [map_zero, zero_smul, map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ hu hv ↦ by rw [map_add, add_smul, map_add]; exact Submodule.add_mem _ hu hv)
        (fun r u _ hu ↦ ?_) haV
      · subst hj
        rw [show toW (show Γ((pushforward σ).obj (𝟙_ Y.Modules), V) from
          Y.presheaf.map (eqToHom hWV.symm).op (gi i j)) = gi i j from
          ring_map_eqToHom_cancel Y.presheaf hWV (show Γ(Y, W) from gi i j), ← hvij_res j]
        refine Submodule.subset_span ⟨vij j, ?_⟩
        have h := ConcreteCategory.congr_hom
          (N.obj.presheaf.map_comp W.leTop.op (eqToHom hWV.symm).op).symm (vij j)
        rw [ConcreteCategory.comp_apply, ← op_comp,
          Subsingleton.elim (eqToHom hWV.symm ≫ W.leTop) (σ ⁻¹ᵁ V).leTop] at h
        exact h.symm
      · have htoW_smul : toW (r • u) = Y.presheaf.map (eqToHom hWV).op (σ.app V r) * toW u :=
          map_mul (Y.presheaf.map (eqToHom hWV).op).hom (σ.app V r) (show Γ(Y, σ ⁻¹ᵁ V) from u)
        have hfromW : fromW (toW (r • u) • w₀) = r • fromW (toW u • w₀) := by
          rw [htoW_smul, mul_smul]
          change N.obj.presheaf.map (eqToHom hWV.symm).op
            (Y.presheaf.map (eqToHom hWV).op (σ.app V r) • (toW u • w₀)) = _
          rw [Scheme.Modules.map_smul, ring_map_eqToHom_cancel Y.presheaf hWV.symm (σ.app V r)]; rfl
        rw [hfromW]; exact Submodule.smul_mem _ r hu
    have _ := Scheme.Modules.isQuasicoherent_pushforward N.obj σ
    exact span_germ_eq_top_of_span_sections_eq_top hVaff ⟨x, hxz⟩ hspan_V
  let LQ := H.npow (m₀ * q)
  have hLQ_gen : LQ.IsGloballyGenerated :=
    (hgen (m₀ * q) (Nat.le_mul_of_pos_right m₀ hq_pos) LQ (by
      rw [InvertibleSheaf.mk_npow, LineBundleClass.mk_trivial, mul_one])).1
  have hunitY_mk : LineBundleClass.mk unitY = 1 :=
    (LineBundleClass.mk_eq_mk_iff.mpr ⟨(InvertibleSheaf.trivialObjIsoUnit Y).symm⟩).trans
      (LineBundleClass.mk_trivial (X := Y))
  obtain ⟨eNY⟩ := LineBundleClass.mk_eq_mk_iff.mp (show LineBundleClass.mk
      ((InvertibleSheaf.pullback σ).obj LQ) = LineBundleClass.mk N by
    rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow, ← LineBundleClass.pullbackHom_apply,
      map_pow, pow_mul, InvertibleSheaf.mk_tensorPowLeft, hunitY_mk, mul_one,
      ← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow, ← LineBundleClass.pullbackHom_apply,
      map_pow])
  have hpb_eq : ((FiniteLocallyFreeSheaf.pullback σ).obj
      ((InvertibleSheaf.toFiniteLocallyFree X).obj LQ)).obj =
      ((InvertibleSheaf.pullback σ).obj LQ).obj := by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]; rfl
  have hiso : (pushforward σ).obj (𝟙_ Y.Modules) ⊗ LQ.obj ≅ (pushforward σ).obj N.obj :=
    β_ _ _ ≪≫ FiniteLocallyFreeSheaf.tensorPushforwardUnitIso σ
      ((InvertibleSheaf.toFiniteLocallyFree X).obj LQ) ≪≫
      (pushforward σ).mapIso (eqToIso hpb_eq ≪≫ eNY)
  exact ⟨m₀ * q, Nat.mul_pos hm₀ hq_pos, hLQ_gen,
    (isGloballyGeneratedOn_iff_of_iso hiso ⊤).mpr hpush_gg⟩

end GlobalGenerationOn

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}}

/-- For an invertible sheaf `L`, global generation over an open `U` holds if and only if at every
point `x ∈ U` there exists a global section nonvanishing at `x`. -/
theorem isGloballyGeneratedOn_iff (L : InvertibleSheaf X) (U : X.Opens) :
    L.obj.IsGloballyGeneratedOn U ↔ ∀ x ∈ U, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible (M := L.obj) x
    by_contra hnone; push Not at hnone
    have hsub : Submodule.span (X.presheaf.stalk x)
        (Set.range fun s : Γ(L.obj, ⊤) ↦ L.obj.presheaf.germ ⊤ x (Opens.mem_top x) s) ≤
        Submodule.map e.toLinearMap (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) := by
      rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩
      refine ⟨e.symm (L.obj.presheaf.germ ⊤ x (Opens.mem_top x) s), ?_, e.apply_symm_apply _⟩
      rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal]; intro ⟨u, hu⟩
      refine hnone s ((Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (Opens.mem_top x)).mpr
        (Submodule.eq_top_iff'.mpr fun y ↦ ?_))
      have hy : y = (e.symm y * (u⁻¹ : (X.presheaf.stalk x)ˣ)) •
          L.obj.presheaf.germ ⊤ x (Opens.mem_top x) s := e.symm.injective (by
        rw [LinearEquiv.map_smul, ← hu, smul_eq_mul, mul_assoc, Units.inv_mul, mul_one])
      rw [hy]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [h x hx] at hsub
    obtain ⟨r, hr, hre⟩ := hsub Submodule.mem_top (x := e 1)
    exact (IsLocalRing.maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ ((e.injective hre) ▸ hr) isUnit_one)
  · obtain ⟨s, hs⟩ := h x hx
    exact top_unique (((Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (Opens.mem_top x)).mp hs) ▸
      Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨s, rfl⟩))

/-- Over `⊤`, `Scheme.Modules.IsGloballyGeneratedOn` for an invertible sheaf agrees with
`InvertibleSheaf.IsGloballyGenerated`. -/
@[simp]
theorem isGloballyGeneratedOn_top_iff (L : InvertibleSheaf X) :
    L.obj.IsGloballyGeneratedOn ⊤ ↔ L.IsGloballyGenerated := by
  rw [isGloballyGeneratedOn_iff, isGloballyGenerated_iff]
  exact ⟨fun h x ↦ h x (Opens.mem_top x), fun h x _ ↦ h x⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}}

/-- **Retraction descent of global generation from `σ_* σ^* E`.** If `𝒪_X ⟶ σ_* 𝒪_Y` admits a
retraction `t` in `X.Modules` and `σ_* (σ^* E)` is globally generated over `U`, then `E` is
globally generated over `U`. -/
theorem isGloballyGeneratedOn_of_pushforward_retraction (σ : Y ⟶ X)
    (t : (Scheme.Modules.pushforward σ).obj (𝟙_ Y.Modules) ⟶ 𝟙_ X.Modules)
    (ht : ((Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app (𝟙_ X.Modules) ≫
      (Scheme.Modules.pushforward σ).map (Scheme.Modules.pullbackObjUnitIso σ).hom) ≫ t =
      𝟙 (𝟙_ X.Modules))
    (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hE : ((Scheme.Modules.pushforward σ).obj ((pullback σ).obj E).obj).IsGloballyGeneratedOn U) :
    E.obj.IsGloballyGeneratedOn U := by
  let p : E.obj ⊗ (Scheme.Modules.pushforward σ).obj (𝟙_ Y.Modules) ⟶ E.obj :=
    E.obj ◁ t ≫ (ρ_ E.obj).hom
  let s : E.obj ⟶ E.obj ⊗ (Scheme.Modules.pushforward σ).obj (𝟙_ Y.Modules) :=
    (ρ_ E.obj).inv ≫ E.obj ◁ ((Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app
      (𝟙_ X.Modules) ≫ (Scheme.Modules.pushforward σ).map (Scheme.Modules.pullbackObjUnitIso σ).hom)
  have hsp : s ≫ p = 𝟙 E.obj := by
    dsimp only [s, p]
    rw [Category.assoc, ← whiskerLeft_comp_assoc, ht, whiskerLeft_id, Category.id_comp,
      Iso.inv_hom_id]
  exact @Scheme.Modules.IsGloballyGeneratedOn.of_epi X _ _ U p (epi_of_epi_fac hsp)
    ((Scheme.Modules.isGloballyGeneratedOn_iff_of_iso (tensorPushforwardUnitIso σ E) U).mpr hE)

/-! ### Private categorical helpers for symmetric powers and pullbacks -/

private lemma epi_hom_of_iso {A B : X.Modules} (e : A ≅ B) : Epi e.hom :=
  ⟨fun _ _ h ↦ (Iso.cancel_iso_hom_left e _ _).mp h⟩

private lemma epi_iso_comp {A B C : X.Modules} (e : A ≅ B) {φ : B ⟶ C} (hφ : Epi φ) :
    Epi (e.hom ≫ φ) :=
  @epi_comp _ _ _ _ _ e.hom (epi_hom_of_iso e) φ hφ

private lemma epi_iso_comp_iso {A B C D : X.Modules} (e₁ : A ≅ B) {φ : B ⟶ C} (hφ : Epi φ)
    (e₂ : C ≅ D) : Epi (e₁.hom ≫ φ ≫ e₂.hom) :=
  epi_iso_comp e₁ (@epi_comp _ _ _ _ _ φ hφ e₂.hom (epi_hom_of_iso e₂))

private lemma epi_whiskerRight_modules {M N P : X.Modules} (φ : M ⟶ N) [Epi φ] : Epi (φ ▷ P) :=
  Functor.map_epi (MonoidalCategory.tensorRight P) φ

private lemma epi_tensorHom_modules {M₁ M₂ N₁ N₂ : X.Modules} (φ : M₁ ⟶ N₁) (ψ : M₂ ⟶ N₂)
    [Epi φ] [Epi ψ] : Epi (φ ⊗ₘ ψ) := by
  rw [tensorHom_def]
  exact @epi_comp _ _ _ _ _ (φ ▷ M₂) (epi_whiskerRight_modules φ) (N₁ ◁ ψ)
    (Functor.map_epi (MonoidalCategory.tensorLeft N₁) ψ)

private lemma epi_of_natIso_map {C : Type*} [Category C] {F G : C ⥤ X.Modules} (e : F ≅ G)
    {M N : C} (φ : M ⟶ N) (hG : Epi (G.map φ)) : Epi (F.map φ) := by
  have hfac : F.map φ = e.hom.app M ≫ G.map φ ≫ e.inv.app N := by
    have h := congrArg (· ≫ e.inv.app N) (e.hom.naturality φ)
    simpa only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using h
  rw [hfac]; exact epi_iso_comp_iso (e.app M) hG (e.app N).symm

private lemma epi_symmetricPower_map_modules (n : ℕ) {M N : X.Modules} (φ : M ⟶ N) [hφ : Epi φ] :
    Epi ((SheafOfModules.symmetricPower X.sheaf n).map φ) := by
  let M' : _root_.SheafOfModules (SheafOfModules.ringCatSheaf X.sheaf) := M
  let N' : _root_.SheafOfModules (SheafOfModules.ringCatSheaf X.sheaf) := N
  let φ' : M' ⟶ N' := φ
  induction n with
  | zero =>
    exact epi_of_natIso_map (SheafOfModules.symmetricPowerZeroIso X.sheaf) φ'
      (by rw [Functor.const_obj_map]; exact inferInstance)
  | succ k ih =>
    have h1 : Epi ((SheafOfModules.symmetricPower X.sheaf 1).map φ) :=
      epi_of_natIso_map (SheafOfModules.symmetricPowerOneIso X.sheaf) φ' hφ
    have hcomp : Epi ((SheafOfModules.symmetricPowerMul M' k 1 : _ ⟶ _) ≫
        (SheafOfModules.symmetricPower X.sheaf (k + 1)).map φ) := by
      rw [← SheafOfModules.symmetricPowerMul_naturality (R := X.sheaf) φ' k 1]
      exact @epi_comp _ _ _ _ _ _ (@epi_tensorHom_modules X _ _ _ _ _ _ ih h1) _
        (SheafOfModules.epi_symmetricPowerMul (R := X.sheaf) N' k 1)
    exact @epi_of_epi _ _ _ _ _ (SheafOfModules.symmetricPowerMul M' k 1) _ hcomp

private noncomputable def symmetricPowerInvertibleObjIso (L : InvertibleSheaf X) (n : ℕ) :
    ((symmetricPower X n).obj
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).obj ≅ (L.npow n).obj :=
  eqToIso (symmetricPower_obj_obj n ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) ≪≫
    (SheafOfModules.isInvertible X).ι.mapIso (L.symmetricPowerIsoNpow n)

private lemma isGloballyGeneratedOn_npow {L : InvertibleSheaf X} {U : X.Opens}
    (hL : L.obj.IsGloballyGeneratedOn U) (n : ℕ) : (L.npow n).obj.IsGloballyGeneratedOn U := by
  induction n with
  | zero => exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (InvertibleSheaf.trivialObjIsoUnit X).symm U).mp (Scheme.Modules.isGloballyGeneratedOn_unit U)
  | succ j ih => exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (InvertibleSheaf.tensorProductObjIso (L.npow j) L).symm U).mp (ih.tensor hL)

private lemma exists_pullback_symPower_tensor_npow_iso (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X)
    (H : InvertibleSheaf X) (n k : ℕ) :
    Nonempty ((Scheme.Modules.pullback f).obj (((symmetricPower X n).obj E).obj ⊗ (H.npow k).obj) ≅
      ((symmetricPower Y n).obj ((pullback f).obj E)).obj ⊗
        (((InvertibleSheaf.pullback f).obj H).npow k).obj) := by
  let Fq : QuasicoherentSheaf X := ⟨((symmetricPower X n).obj E).obj, inferInstance⟩
  let Hq : QuasicoherentSheaf X := ⟨(H.npow k).obj, inferInstance⟩
  have h1 := (Functor.Monoidal.μIso ((ObjectProperty.ι _ : QuasicoherentSheaf X ⥤ X.Modules) ⋙
    Scheme.Modules.pullback f) Fq Hq).symm
  have h2 : (Scheme.Modules.pullback f).obj Fq.obj ≅
      ((symmetricPower Y n).obj ((pullback f).obj E)).obj :=
    eqToIso (pullback_obj_obj f ((symmetricPower X n).obj E)).symm ≪≫
      ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso ((pullbackSymmetricPowerIso f n).app E))
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback f).obj (H.npow k)) =
      LineBundleClass.mk (((InvertibleSheaf.pullback f).obj H).npow k) := by
    rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk]
  obtain ⟨eH⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨h1 ≪≫ (h2 ⊗ᵢ (eqToIso (InvertibleSheaf.pullback_obj_obj f (H.npow k)).symm ≪≫ eH))⟩

/-! ### Part 2: Viehweg weak positivity and weak negativity -/

section WeakPositivity

/-- A finite locally free sheaf `E` on `X` is **weakly positive over `U` with respect to `H`**
(Viehweg) if `H` is an ample invertible sheaf on `X` and for every `α > 0` there exists `β > 0`
such that `Sym^{α k}(E) ⊗ H^{⊗ k}` is globally generated over `U` for all `k > 0` divisible by
`β`. -/
def IsWeaklyPositiveOnWith (E : FiniteLocallyFreeSheaf X) (U : X.Opens)
    (H : InvertibleSheaf X) : Prop :=
  H.IsAmple ∧ ∀ α : ℕ, 0 < α → ∃ β : ℕ, 0 < β ∧ ∀ k : ℕ, 0 < k → β ∣ k →
    (((symmetricPower X (α * k)).obj E).obj ⊗ (H.npow k).obj).IsGloballyGeneratedOn U

/-- Defining equality for `IsWeaklyPositiveOnWith`. -/
theorem isWeaklyPositiveOnWith_def (E : FiniteLocallyFreeSheaf X) (U : X.Opens)
    (H : InvertibleSheaf X) :
    E.IsWeaklyPositiveOnWith U H =
      (H.IsAmple ∧ ∀ α : ℕ, 0 < α → ∃ β : ℕ, 0 < β ∧ ∀ k : ℕ, 0 < k → β ∣ k →
        (((symmetricPower X (α * k)).obj E).obj ⊗ (H.npow k).obj).IsGloballyGeneratedOn U) := by rfl

/-- Characterization of `IsWeaklyPositiveOnWith`. -/
theorem isWeaklyPositiveOnWith_iff (E : FiniteLocallyFreeSheaf X) (U : X.Opens)
    (H : InvertibleSheaf X) :
    E.IsWeaklyPositiveOnWith U H ↔
      H.IsAmple ∧ ∀ α : ℕ, 0 < α → ∃ β : ℕ, 0 < β ∧ ∀ k : ℕ, 0 < k → β ∣ k →
        (((symmetricPower X (α * k)).obj E).obj ⊗ (H.npow k).obj).IsGloballyGeneratedOn U := Iff.rfl

/-- A finite locally free sheaf `E` on `X` is **weakly positive over an open subset `U`**
(Viehweg) if it is weakly positive over `U` with respect to some ample invertible sheaf `H`. -/
def IsWeaklyPositiveOn (E : FiniteLocallyFreeSheaf X) (U : X.Opens) : Prop :=
  ∃ H : InvertibleSheaf X, E.IsWeaklyPositiveOnWith U H

/-- Defining equality for `IsWeaklyPositiveOn`. -/
theorem isWeaklyPositiveOn_def (E : FiniteLocallyFreeSheaf X) (U : X.Opens) :
    E.IsWeaklyPositiveOn U = ∃ H : InvertibleSheaf X, E.IsWeaklyPositiveOnWith U H := by rfl

/-- Characterization of `IsWeaklyPositiveOn`. -/
theorem isWeaklyPositiveOn_iff (E : FiniteLocallyFreeSheaf X) (U : X.Opens) :
    E.IsWeaklyPositiveOn U ↔ ∃ H : InvertibleSheaf X, E.IsWeaklyPositiveOnWith U H := Iff.rfl

/-- A finite locally free sheaf `E` on `X` is **weakly negative over an open subset `U`** if its
dual `E^∨` is weakly positive over `U`. -/
def IsWeaklyNegativeOn (E : FiniteLocallyFreeSheaf X) (U : X.Opens) : Prop :=
  (dual E).IsWeaklyPositiveOn U

/-- Defining equality for `IsWeaklyNegativeOn`. -/
theorem isWeaklyNegativeOn_def (E : FiniteLocallyFreeSheaf X) (U : X.Opens) :
    E.IsWeaklyNegativeOn U = (dual E).IsWeaklyPositiveOn U := by rfl

/-- Characterization of `IsWeaklyNegativeOn`. -/
@[simp]
theorem isWeaklyNegativeOn_iff (E : FiniteLocallyFreeSheaf X) (U : X.Opens) :
    E.IsWeaklyNegativeOn U ↔ (dual E).IsWeaklyPositiveOn U := Iff.rfl

/-- Weak positivity with respect to `H` is monotone under shrinking the open subset. -/
theorem IsWeaklyPositiveOnWith.mono {E : FiniteLocallyFreeSheaf X} {U V : X.Opens}
    {H : InvertibleSheaf X} (hVU : V ≤ U) (h : E.IsWeaklyPositiveOnWith U H) :
    E.IsWeaklyPositiveOnWith V H :=
  ⟨h.1, fun α hα ↦ let ⟨β, hβ, hk⟩ := h.2 α hα; ⟨β, hβ, fun k hk0 hd ↦ (hk k hk0 hd).mono hVU⟩⟩

/-- Weak positivity is monotone under shrinking the open subset. -/
theorem IsWeaklyPositiveOn.mono {E : FiniteLocallyFreeSheaf X} {U V : X.Opens} (hVU : V ≤ U)
    (h : E.IsWeaklyPositiveOn U) : E.IsWeaklyPositiveOn V :=
  let ⟨H, hH⟩ := h; ⟨H, hH.mono hVU⟩

/-- Weak negativity is monotone under shrinking the open subset. -/
theorem IsWeaklyNegativeOn.mono {E : FiniteLocallyFreeSheaf X} {U V : X.Opens} (hVU : V ≤ U)
    (h : E.IsWeaklyNegativeOn U) : E.IsWeaklyNegativeOn V :=
  IsWeaklyPositiveOn.mono hVU h

/-- Weak positivity with respect to `H` is invariant under isomorphism of `E`. -/
theorem isWeaklyPositiveOnWith_iff_of_iso {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F)
    (U : X.Opens) (H : InvertibleSheaf X) :
    E.IsWeaklyPositiveOnWith U H ↔ F.IsWeaklyPositiveOnWith U H := by
  have himp {A B : FiniteLocallyFreeSheaf X} (i : A ≅ B) (h : A.IsWeaklyPositiveOnWith U H) :
      B.IsWeaklyPositiveOnWith U H :=
    ⟨h.1, fun α hα ↦ let ⟨β, hβ, hk⟩ := h.2 α hα; ⟨β, hβ, fun k hk0 hdiv ↦
      (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
        (whiskerRightIso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
          ((symmetricPower X (α * k)).mapIso i)) (H.npow k).obj) U).mp (hk k hk0 hdiv)⟩⟩
  exact ⟨himp e, himp e.symm⟩

/-- Weak positivity is invariant under isomorphism of finite locally free sheaves. -/
theorem isWeaklyPositiveOn_iff_of_iso {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F)
    (U : X.Opens) : E.IsWeaklyPositiveOn U ↔ F.IsWeaklyPositiveOn U :=
  exists_congr fun H ↦ isWeaklyPositiveOnWith_iff_of_iso e U H

/-- Weak positivity over `U` is preserved by epimorphisms `E.obj ⟶ F.obj`. -/
theorem IsWeaklyPositiveOnWith.of_epi {E F : FiniteLocallyFreeSheaf X} {U : X.Opens}
    {H : InvertibleSheaf X} (φ : E.obj ⟶ F.obj) [Epi φ] (hE : E.IsWeaklyPositiveOnWith U H) :
    F.IsWeaklyPositiveOnWith U H :=
  ⟨hE.1, fun α hα ↦ let ⟨β, hβ, hk⟩ := hE.2 α hα; ⟨β, hβ, fun k hk0 hdiv ↦ by
    have hψ := epi_iso_comp_iso (eqToIso (symmetricPower_obj_obj (α * k) E))
      (epi_symmetricPower_map_modules (α * k) φ) (eqToIso (symmetricPower_obj_obj (α * k) F).symm)
    exact @Scheme.Modules.IsGloballyGeneratedOn.of_epi X _ _ U _
      (@epi_whiskerRight_modules X _ _ (H.npow k).obj _ hψ) (hk k hk0 hdiv)⟩⟩

/-- Weak positivity over `U` descends along epimorphisms `E.obj ⟶ F.obj`. -/
theorem IsWeaklyPositiveOn.of_epi {E F : FiniteLocallyFreeSheaf X} {U : X.Opens}
    (φ : E.obj ⟶ F.obj) [Epi φ] (hE : E.IsWeaklyPositiveOn U) : F.IsWeaklyPositiveOn U :=
  let ⟨H, hH⟩ := hE; ⟨H, hH.of_epi φ⟩

/-- **Ample-bundle independence of weak positivity** (Viehweg). If `H₁` and `H₂` are both ample
invertible sheaves on `X`, then `E` is weakly positive over `U` with respect to `H₁` if and only if
it is weakly positive over `U` with respect to `H₂`. -/
theorem isWeaklyPositiveOnWith_iff_of_isAmple (E : FiniteLocallyFreeSheaf X) (U : X.Opens)
    {H₁ H₂ : InvertibleSheaf X} (hH₁ : H₁.IsAmple) (hH₂ : H₂.IsAmple) :
    E.IsWeaklyPositiveOnWith U H₁ ↔ E.IsWeaklyPositiveOnWith U H₂ := by
  have himp {A B : InvertibleSheaf X} (hB : B.IsAmple) (h : E.IsWeaklyPositiveOnWith U A) :
      E.IsWeaklyPositiveOnWith U B := by
    refine ⟨hB, fun α hα ↦ ?_⟩
    obtain ⟨Ainv, hAinv⟩ := LineBundleClass.mk_surjective (LineBundleClass.mk A)⁻¹
    obtain ⟨m, hm, hgen⟩ :=
      (InvertibleSheaf.isAmple_iff.mp hB).exists_forall_ge_isGloballyGenerated Ainv
    let M : InvertibleSheaf X := InvertibleSheaf.tensorProduct (B.npow m) Ainv
    have hM_mk : LineBundleClass.mk M = (LineBundleClass.mk B) ^ m * LineBundleClass.mk Ainv := by
      rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow]
    have hM_gg : M.obj.IsGloballyGeneratedOn U :=
      ((InvertibleSheaf.isGloballyGeneratedOn_top_iff M).mpr (hgen m le_rfl M hM_mk).1).mono le_top
    obtain ⟨β, hβ, hk⟩ := h.2 (α * m) (Nat.mul_pos hα hm)
    refine ⟨m * β, Nat.mul_pos hm hβ, fun k hk0 ⟨q, hq⟩ ↦ ?_⟩; subst hq
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hk0
    have hten := (hk (β * q) (Nat.mul_pos hβ hq_pos) (dvd_mul_right β q)).tensor
      (isGloballyGeneratedOn_npow hM_gg (β * q))
    have hAM : LineBundleClass.mk (InvertibleSheaf.tensorProduct (A.npow (β * q))
        (M.npow (β * q))) = LineBundleClass.mk (B.npow (m * β * q)) := by
      rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
        InvertibleSheaf.mk_npow, hM_mk, hAinv, mul_pow, ← pow_mul, ← mul_assoc,
        mul_comm (LineBundleClass.mk A ^ (β * q)), mul_assoc, ← mul_pow, mul_inv_cancel, one_pow,
        mul_one, ← Nat.mul_assoc]
    obtain ⟨eAM⟩ := LineBundleClass.mk_eq_mk_iff.mp hAM
    have hiso : (((symmetricPower X ((α * m) * (β * q))).obj E).obj ⊗ (A.npow (β * q)).obj) ⊗
        (M.npow (β * q)).obj ≅
        ((symmetricPower X (α * (m * β * q))).obj E).obj ⊗ (B.npow (m * β * q)).obj :=
      α_ _ _ _ ≪≫ whiskerLeftIso _ ((InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ eAM) ≪≫
        whiskerRightIso (eqToIso (by ring_nf)) _
    exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso hiso U).mp hten
  exact ⟨himp hH₂, himp hH₁⟩

/-- Given any ample invertible sheaf `H` on `X`, weak positivity over `U` is equivalent to weak
positivity over `U` with respect to `H`. -/
theorem isWeaklyPositiveOn_iff_with_of_isAmple (E : FiniteLocallyFreeSheaf X) (U : X.Opens)
    {H : InvertibleSheaf X} (hH : H.IsAmple) :
    E.IsWeaklyPositiveOn U ↔ E.IsWeaklyPositiveOnWith U H :=
  ⟨fun ⟨_, hH'⟩ ↦ (isWeaklyPositiveOnWith_iff_of_isAmple E U hH'.1 hH).mp hH', fun h ↦ ⟨H, h⟩⟩

/-- Any finite locally free sheaf globally generated over `U` is weakly positive over `U` with
respect to every ample invertible sheaf `H`. -/
theorem IsWeaklyPositiveOnWith.of_isGloballyGeneratedOn {E : FiniteLocallyFreeSheaf X}
    {U : X.Opens} {H : InvertibleSheaf X} (hH : H.IsAmple)
    (hE : E.obj.IsGloballyGeneratedOn U) : E.IsWeaklyPositiveOnWith U H := by
  obtain ⟨m, hm, hgen⟩ := (InvertibleSheaf.isAmple_iff.mp hH).exists_forall_ge_isGloballyGenerated
    (InvertibleSheaf.trivial X)
  have hHm : (H.npow m).obj.IsGloballyGeneratedOn U :=
    ((InvertibleSheaf.isGloballyGeneratedOn_top_iff _).mpr (hgen m le_rfl _ (by
      rw [InvertibleSheaf.mk_npow, LineBundleClass.mk_trivial, mul_one])).1).mono le_top
  refine ⟨hH, fun α _ ↦ ⟨m, hm, fun k _ ⟨q, hq⟩ ↦ ?_⟩⟩; subst hq
  obtain ⟨eH⟩ := LineBundleClass.mk_eq_mk_iff.mp (show LineBundleClass.mk ((H.npow m).npow q) =
    LineBundleClass.mk (H.npow (m * q)) by
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul])
  exact ((Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
    (eqToIso (symmetricPower_obj_obj (α * (m * q)) E).symm) U).mp
    (hE.symmetricPower (α * (m * q)))).tensor
    ((Scheme.Modules.isGloballyGeneratedOn_iff_of_iso eH U).mp (isGloballyGeneratedOn_npow hHm q))

/-- Any finite locally free sheaf globally generated over `U` on a scheme admitting an ample
invertible sheaf is weakly positive over `U`. -/
theorem IsWeaklyPositiveOn.of_isGloballyGeneratedOn {E : FiniteLocallyFreeSheaf X} {U : X.Opens}
    {H : InvertibleSheaf X} (hH : H.IsAmple) (hE : E.obj.IsGloballyGeneratedOn U) :
    E.IsWeaklyPositiveOn U :=
  ⟨H, IsWeaklyPositiveOnWith.of_isGloballyGeneratedOn hH hE⟩

/-- **Pullback of weak positivity along a finite morphism.** If `σ : Y ⟶ X` is finite and `E` is
weakly positive over `U`, then `σ^* E` is weakly positive over `σ ⁻¹ᵁ U`. -/
theorem IsWeaklyPositiveOn.pullback_of_isFinite (σ : Y ⟶ X) [IsFinite σ]
    {E : FiniteLocallyFreeSheaf X} {U : X.Opens} (hE : E.IsWeaklyPositiveOn U) :
    ((pullback σ).obj E).IsWeaklyPositiveOn (σ ⁻¹ᵁ U) := by
  obtain ⟨H, hH, hwp⟩ := hE
  have hHY : ((InvertibleSheaf.pullback σ).obj H).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isFinite σ
  refine ⟨(InvertibleSheaf.pullback σ).obj H, hHY, fun α hα ↦ ?_⟩
  obtain ⟨β, hβ, hk⟩ := hwp α hα
  refine ⟨β, hβ, fun k hk0 hdiv ↦ ?_⟩
  obtain ⟨e⟩ := exists_pullback_symPower_tensor_npow_iso σ E H (α * k) k
  exact
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso e (σ ⁻¹ᵁ U)).mp ((hk k hk0 hdiv).pullback σ)

/-- **Trace-splitting descent of weak positivity** (Viehweg). Let `σ : Y ⟶ X` be a finite morphism
whose comorphism `𝒪_X ⟶ σ_* 𝒪_Y` admits a retraction `t` in `X.Modules`. If `X` carries an ample
invertible sheaf `H` and `σ^* E` is weakly positive over `σ ⁻¹ᵁ U`, then `E` is weakly positive
over `U`. -/
theorem IsWeaklyPositiveOn.of_pullback_retraction (σ : Y ⟶ X) [IsFinite σ]
    (t : (Scheme.Modules.pushforward σ).obj (𝟙_ Y.Modules) ⟶ 𝟙_ X.Modules)
    (ht : ((Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app (𝟙_ X.Modules) ≫
      (Scheme.Modules.pushforward σ).map (Scheme.Modules.pullbackObjUnitIso σ).hom) ≫ t =
      𝟙 (𝟙_ X.Modules))
    {H : InvertibleSheaf X} (hH : H.IsAmple)
    {E : FiniteLocallyFreeSheaf X} {U : X.Opens}
    (hE : ((pullback σ).obj E).IsWeaklyPositiveOn (σ ⁻¹ᵁ U)) :
    E.IsWeaklyPositiveOn U := by
  have hHY : ((InvertibleSheaf.pullback σ).obj H).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isFinite σ
  have hwpY := (isWeaklyPositiveOn_iff_with_of_isAmple ((pullback σ).obj E) (σ ⁻¹ᵁ U) hHY).mp hE
  obtain ⟨m, _, hHm_gen, hpush_unit⟩ :=
    Scheme.Modules.exists_isGloballyGeneratedOn_pushforward_unit_tensor_npow σ hH
  have hHm_gg := (InvertibleSheaf.isGloballyGeneratedOn_top_iff _).mpr hHm_gen
  refine ⟨H, hH, fun α hα ↦ ?_⟩
  obtain ⟨β, hβ, hk⟩ := hwpY.2 (α * (m + 1)) (Nat.mul_pos hα (Nat.succ_pos m))
  refine ⟨(m + 1) * β, Nat.mul_pos (Nat.succ_pos m) hβ, fun k hk0 ⟨q, hq⟩ ↦ ?_⟩; subst hq
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hk0
  obtain ⟨epb⟩ := exists_pullback_symPower_tensor_npow_iso σ E H (α * ((m + 1) * β * q)) (β * q)
  have hgg_pb := (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso epb (σ ⁻¹ᵁ U)).mpr
    ((Scheme.Modules.isGloballyGeneratedOn_iff_of_iso (whiskerRightIso (eqToIso (congrArg
      (fun n ↦ ((symmetricPower Y n).obj ((pullback σ).obj E)).obj) (by ring :
        (α * (m + 1)) * (β * q) = α * ((m + 1) * β * q)))) _) (σ ⁻¹ᵁ U)).mp
      (hk (β * q) (Nat.mul_pos hβ hq_pos) (dvd_mul_right β q)))
  have hpush_m : ((Scheme.Modules.pushforward σ).obj (𝟙_ Y.Modules) ⊗
      (H.npow (m * (β * q))).obj).IsGloballyGeneratedOn ⊤ := by
    have hbq : 1 + (β * q - 1) = β * q := Nat.add_sub_of_le (Nat.mul_pos hβ hq_pos)
    obtain ⟨eH⟩ := LineBundleClass.mk_eq_mk_iff.mp (show LineBundleClass.mk
        (InvertibleSheaf.tensorProduct (H.npow m) ((H.npow m).npow (β * q - 1))) =
        LineBundleClass.mk (H.npow (m * (β * q))) by
      rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
        InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul, ← pow_add]
      congr 1; calc m + m * (β * q - 1) = m * (1 + (β * q - 1)) := by ring
        _ = m * (β * q) := by rw [hbq])
    exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso (α_ _ _ _ ≪≫
      whiskerLeftIso _ ((InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ eH)) ⊤).mp
      (hpush_unit.tensor (isGloballyGeneratedOn_npow hHm_gg (β * q - 1)))
  have hpush_ten := Scheme.Modules.IsGloballyGeneratedOn.pushforward_tensor_of_isAffineHom
    σ hgg_pb (hpush_m.mono le_top)
  let G : FiniteLocallyFreeSheaf X := (symmetricPower X (α * ((m + 1) * β * q))).obj E ⊗
    (InvertibleSheaf.toFiniteLocallyFree X).obj (H.npow ((m + 1) * β * q))
  let A_flf : FiniteLocallyFreeSheaf X := (symmetricPower X (α * ((m + 1) * β * q))).obj E ⊗
    (InvertibleSheaf.toFiniteLocallyFree X).obj (H.npow (β * q))
  obtain ⟨eHsum⟩ := LineBundleClass.mk_eq_mk_iff.mp (show LineBundleClass.mk
      (InvertibleSheaf.tensorProduct (H.npow (β * q)) (H.npow (m * (β * q)))) =
      LineBundleClass.mk (H.npow ((m + 1) * β * q)) by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow, ← pow_add]; congr 1; ring)
  have hiso_G : (Scheme.Modules.pushforward σ).obj ((Scheme.Modules.pullback σ).obj A_flf.obj) ⊗
      (H.npow (m * (β * q))).obj ≅ (Scheme.Modules.pushforward σ).obj ((pullback σ).obj G).obj :=
    whiskerRightIso ((Scheme.Modules.pushforward σ).mapIso
      (eqToIso (pullback_obj_obj σ A_flf).symm) ≪≫ (tensorPushforwardUnitIso σ A_flf).symm) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (α_ _ _ _ ≪≫
        whiskerLeftIso _ ((InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ eHsum)) _ ≪≫
      tensorPushforwardUnitIso σ G
  exact isGloballyGeneratedOn_of_pushforward_retraction σ t ht G
    ((Scheme.Modules.isGloballyGeneratedOn_iff_of_iso hiso_G U).mp hpush_ten)

/-- **Trace-splitting ascent and descent of weak positivity** (Viehweg). For a finite morphism
`σ : Y ⟶ X` with a retraction `σ_* 𝒪_Y ⟶ 𝒪_X` over a scheme `X` admitting an ample invertible
sheaf, `σ^* E` is weakly positive over `σ ⁻¹ᵁ U` if and only if `E` is weakly positive over `U`. -/
theorem isWeaklyPositiveOn_pullback_iff_of_retraction (σ : Y ⟶ X) [IsFinite σ]
    (t : (Scheme.Modules.pushforward σ).obj (𝟙_ Y.Modules) ⟶ 𝟙_ X.Modules)
    (ht : ((Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app (𝟙_ X.Modules) ≫
      (Scheme.Modules.pushforward σ).map (Scheme.Modules.pullbackObjUnitIso σ).hom) ≫ t =
      𝟙 (𝟙_ X.Modules))
    {H : InvertibleSheaf X} (hH : H.IsAmple)
    (E : FiniteLocallyFreeSheaf X) (U : X.Opens) :
    ((pullback σ).obj E).IsWeaklyPositiveOn (σ ⁻¹ᵁ U) ↔ E.IsWeaklyPositiveOn U :=
  ⟨IsWeaklyPositiveOn.of_pullback_retraction σ t ht hH, IsWeaklyPositiveOn.pullback_of_isFinite σ⟩

end WeakPositivity

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}}

/-- Every ample invertible sheaf is weakly positive over `⊤`. -/
theorem IsAmple.isWeaklyPositiveOn_top {A : InvertibleSheaf X} (hA : A.IsAmple) :
    ((toFiniteLocallyFree X).obj A).IsWeaklyPositiveOn ⊤ := by
  obtain ⟨m, hm, hgen⟩ := (isAmple_iff.mp hA).exists_forall_ge_isGloballyGenerated (trivial X)
  have hAm : (A.npow m).obj.IsGloballyGeneratedOn ⊤ :=
    (isGloballyGeneratedOn_top_iff _).mpr (hgen m le_rfl _ (by
      rw [mk_npow, LineBundleClass.mk_trivial, mul_one])).1
  refine ⟨A, hA, fun α _ ↦ ⟨m, hm, fun k _ ⟨q, hq⟩ ↦ ?_⟩⟩; subst hq
  obtain ⟨eA⟩ := LineBundleClass.mk_eq_mk_iff.mp (show LineBundleClass.mk
      (tensorProduct (A.npow (α * (m * q))) (A.npow (m * q))) =
      LineBundleClass.mk ((A.npow m).npow ((α + 1) * q)) by
    rw [LineBundleClass.mk_tensorProduct, mk_npow, mk_npow, mk_npow, mk_npow, ← pow_add, ← pow_mul]
    congr 1; ring)
  exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
    (whiskerRightIso (FiniteLocallyFreeSheaf.symmetricPowerInvertibleObjIso A (α * (m * q))) _ ≪≫
      (tensorProductObjIso _ _).symm ≪≫ eA) ⊤).mpr
    (FiniteLocallyFreeSheaf.isGloballyGeneratedOn_npow hAm ((α + 1) * q))

/-- **Ample $\otimes$ weakly positive line bundle is ample.** If `A` is an ample invertible sheaf
on `X` and `L` is an invertible sheaf that is weakly positive over `⊤`, then `A ⊗ L` is ample. -/
theorem IsAmple.tensorProduct_of_isWeaklyPositiveOn_top {A L : InvertibleSheaf X} (hA : A.IsAmple)
    (hL : ((toFiniteLocallyFree X).obj L).IsWeaklyPositiveOn ⊤) :
    (tensorProduct A L).IsAmple := by
  have hwpA := (FiniteLocallyFreeSheaf.isWeaklyPositiveOn_iff_with_of_isAmple
    ((toFiniteLocallyFree X).obj L) ⊤ hA).mp hL
  obtain ⟨β, hβ, hk⟩ := hwpA.2 2 (by norm_num)
  let M : InvertibleSheaf X := tensorProduct (L.npow (2 * β)) (A.npow β)
  have hM_gg : M.IsGloballyGenerated := (isGloballyGeneratedOn_top_iff M).mp
    ((Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (whiskerRightIso (FiniteLocallyFreeSheaf.symmetricPowerInvertibleObjIso L (2 * β)) _ ≪≫
        (tensorProductObjIso _ _).symm) ⊤).mp (hk β hβ dvd_rfl))
  have hpow_amp := ((isAmple_iff.mp hA).pow hβ).mul_of_isGloballyGenerated hM_gg
  have heq : (LineBundleClass.mk A) ^ β * LineBundleClass.mk M =
      (LineBundleClass.mk (tensorProduct A L)) ^ (2 * β) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct, mk_npow, mk_npow,
      mul_pow, ← mul_assoc, mul_comm ((LineBundleClass.mk A) ^ β), mul_assoc, ← pow_add, two_mul,
      mul_comm]
  rw [heq] at hpow_amp
  exact isAmple_iff.mpr (hpow_amp.of_pow (Nat.mul_pos (by norm_num) hβ))

end TauCeti.AlgebraicGeometry.InvertibleSheaf

/-! ### Part 3: Nef locally free sheaves and projective-line witnesses -/

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

section Nef

/-- A finite locally free sheaf `E` on a `k`-scheme `X` is **nef** if for every smooth proper curve
`C` over `k`, every `k`-morphism `γ : C ⟶ X`, every invertible sheaf `L` on `C`, and every
epimorphism `(γ^* E).obj ⟶ L.obj`, the Euler-characteristic degree `L.eulerDegree k` is
nonnegative. -/
def IsNef (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf X) : Prop :=
  ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] (γ : C ⟶ X),
    γ ≫ (X ↘ Spec (.of k)) = C ↘ Spec (.of k) →
    ∀ (L : InvertibleSheaf C) (φ : ((pullback γ).obj E).obj ⟶ L.obj) [Epi φ],
      0 ≤ L.eulerDegree k

/-- Defining equality for `FiniteLocallyFreeSheaf.IsNef`. -/
theorem isNef_def (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf X) :
    E.IsNef k =
      (∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
        [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] (γ : C ⟶ X),
        γ ≫ (X ↘ Spec (.of k)) = C ↘ Spec (.of k) →
        ∀ (L : InvertibleSheaf C) (φ : ((pullback γ).obj E).obj ⟶ L.obj) [Epi φ],
          0 ≤ L.eulerDegree k) := by rfl

/-- Characterization of `FiniteLocallyFreeSheaf.IsNef`. -/
theorem isNef_iff (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf X) :
    E.IsNef k ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
        [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] (γ : C ⟶ X),
        γ ≫ (X ↘ Spec (.of k)) = C ↘ Spec (.of k) →
        ∀ (L : InvertibleSheaf C) (φ : ((pullback γ).obj E).obj ⟶ L.obj) [Epi φ],
          0 ≤ L.eulerDegree k := Iff.rfl

/-- Nefness of finite locally free sheaves is invariant under isomorphism. -/
theorem isNef_iff_of_iso (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) : E.IsNef k ↔ F.IsNef k := by
  have himp {A B : FiniteLocallyFreeSheaf X} (i : A ≅ B) (h : A.IsNef k) : B.IsNef k := by
    intro C _ _ _ γ hγ L φ hφ
    let eC := (Scheme.Modules.isFiniteLocallyFree C).ι.mapIso ((pullback γ).mapIso i)
    exact @h C _ _ _ γ hγ L (eC.hom ≫ φ) (epi_iso_comp eC hφ)
  exact ⟨himp e, himp e.symm⟩

/-- Nefness is preserved by epimorphisms `E.obj ⟶ F.obj`. -/
theorem IsNef.of_epi {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {E F : FiniteLocallyFreeSheaf X} (φ : E.obj ⟶ F.obj) [Epi φ] (hE : E.IsNef k) :
    F.IsNef k := by
  intro C _ _ _ γ hγ L ψ hψ
  let e1 := eqToIso (pullback_obj_obj γ E); let e2 := eqToIso (pullback_obj_obj γ F).symm
  have hφC := epi_iso_comp_iso e1 (Functor.map_epi (Scheme.Modules.pullback γ) φ) e2
  exact @hE C _ _ _ γ hγ L _ (@epi_comp _ _ _ _ _ _ hφC ψ hψ)

/-- Pullback along any `k`-morphism `f : Y ⟶ X` preserves nefness. -/
theorem IsNef.pullback {k : Type u} [Field k] {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    {E : FiniteLocallyFreeSheaf X} (hE : E.IsNef k) :
    ((FiniteLocallyFreeSheaf.pullback f).obj E).IsNef k := by
  intro C _ _ _ γ hγ L φ hφ
  let e := (Scheme.Modules.isFiniteLocallyFree C).ι.mapIso ((pullbackComp γ f).app E).symm
  have hγf : (γ ≫ f) ≫ (X ↘ Spec (.of k)) = C ↘ Spec (.of k) := by
    rw [Category.assoc, comp_over f (Spec (.of k)), hγ]
  exact @hE C _ _ _ (γ ≫ f) hγf L (e.hom ≫ φ) (epi_iso_comp e hφ)

/-- **Curve-lift descent of nefness.** Let `E` on `X` and `F` on `Y` be finite locally free sheaves
over `k` with `F` nef. Suppose every smooth proper `k`-curve `γ : C ⟶ X` admits a smooth proper
`k`-curve `C'`, a morphism `p : C' ⟶ C` scaling Euler-characteristic degrees by a positive integer,
and a `k`-morphism `η : C' ⟶ Y` with `p^* γ^* E ≅ η^* F`. Then `E` is nef. -/
theorem IsNef.of_curve_lift {k : Type u} [Field k] {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
    (hF : F.IsNef k)
    (hlift : ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
      [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] (γ : C ⟶ X),
      γ ≫ (X ↘ Spec (.of k)) = C ↘ Spec (.of k) →
      ∃ (C' : Scheme.{u}) (_ : C'.Over (Spec (.of k))) (_ : C'.IsCurveOver k)
        (_ : SmoothOfRelativeDimension 1 (C' ↘ Spec (.of k))) (p : C' ⟶ C) (η : C' ⟶ Y) (d : ℕ),
        0 < d ∧ η ≫ (Y ↘ Spec (.of k)) = C' ↘ Spec (.of k) ∧
        (∀ M : InvertibleSheaf C,
          ((InvertibleSheaf.pullback p).obj M).eulerDegree k = (d : ℤ) * M.eulerDegree k) ∧
        Nonempty (((FiniteLocallyFreeSheaf.pullback p).obj
          ((FiniteLocallyFreeSheaf.pullback γ).obj E)) ≅
          (FiniteLocallyFreeSheaf.pullback η).obj F)) :
    E.IsNef k := by
  intro C _ _ _ γ hγ L φ hφ
  obtain ⟨C', instOver, instCurve, instSmooth, p, η, d, hd, hη, hdeg, ⟨e⟩⟩ := hlift C γ hγ
  let e1 := ((Scheme.Modules.isFiniteLocallyFree C').ι.mapIso e.symm) ≪≫
    eqToIso (pullback_obj_obj p ((FiniteLocallyFreeSheaf.pullback γ).obj E))
  have hψ := epi_iso_comp_iso e1 (Functor.map_epi (Scheme.Modules.pullback p) φ)
    (eqToIso (InvertibleSheaf.pullback_obj_obj p L).symm)
  have hnonneg := @hF C' instOver instCurve instSmooth η hη
    ((InvertibleSheaf.pullback p).obj L) _ hψ
  rw [hdeg L] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg (by exact_mod_cast hd)

/-- On a smooth proper `k`-curve `C`, any invertible sheaf globally generated over an open `U`
containing a point `c ∈ U` has nonnegative Euler-characteristic degree. -/
theorem eulerDegree_nonneg_of_isGloballyGeneratedOn (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [C.IsCurveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {L : InvertibleSheaf C} {U : C.Opens} (hL : L.obj.IsGloballyGeneratedOn U)
    {c : C} (hc : c ∈ U) : 0 ≤ L.eulerDegree k := by
  have _ : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  let T := ((InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)).obj
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k T 0
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k T 1
  obtain ⟨s, hs⟩ := (InvertibleSheaf.isGloballyGeneratedOn_iff L U).mp hL c hc
  exact L.eulerDegree_nonneg_of_ne_zero k s fun h0 ↦ by
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs; exact hs

/-- **Curve-quotient degree nonnegativity for weakly positive bundles.** If `E` is weakly positive
over `U` on `X`, `γ : C ⟶ X` is a smooth proper `k`-curve meeting `U` (`γ c ∈ U`), and
`(γ^* E).obj ⟶ L.obj` is an epimorphism onto an invertible sheaf `L` on `C`, then
`0 ≤ L.eulerDegree k`. -/
theorem IsWeaklyPositiveOn.eulerDegree_nonneg_of_mem (k : Type u) [Field k] {X C : Scheme.{u}}
    [C.Over (Spec (.of k))] [C.IsCurveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {E : FiniteLocallyFreeSheaf X} {U : X.Opens} (hE : E.IsWeaklyPositiveOn U)
    (γ : C ⟶ X) {c : C} (hc : γ.base c ∈ U) (L : InvertibleSheaf C)
    (φ : ((FiniteLocallyFreeSheaf.pullback γ).obj E).obj ⟶ L.obj) [Epi φ] :
    0 ≤ L.eulerDegree k := by
  obtain ⟨H, _, hwp⟩ := hE
  let HC : InvertibleSheaf C := (InvertibleSheaf.pullback γ).obj H
  let dH : ℤ := HC.eulerDegree k; let α : ℕ := dH.natAbs + 1
  obtain ⟨β, hβ, hk⟩ := hwp α (Nat.succ_pos _)
  obtain ⟨epb⟩ := exists_pullback_symPower_tensor_npow_iso γ E H (α * β) β
  have hggEC := (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso epb (γ ⁻¹ᵁ U)).mp
    ((hk β hβ dvd_rfl).pullback γ)
  let eE := eqToIso (symmetricPower_obj_obj (α * β) ((FiniteLocallyFreeSheaf.pullback γ).obj E))
  let eL := eqToIso (symmetricPower_obj_obj (α * β)
      ((InvertibleSheaf.toFiniteLocallyFree C).obj L)).symm ≪≫
    symmetricPowerInvertibleObjIso L (α * β)
  have hψ := epi_iso_comp_iso eE (epi_symmetricPower_map_modules (α * β) φ) eL
  have hggL := @Scheme.Modules.IsGloballyGeneratedOn.of_epi C _ _ (γ ⁻¹ᵁ U) _
    (@epi_whiskerRight_modules C _ _ (HC.npow β).obj _ hψ) hggEC
  let M : InvertibleSheaf C := InvertibleSheaf.tensorProduct (L.npow (α * β)) (HC.npow β)
  have hdegM : 0 ≤ M.eulerDegree k := eulerDegree_nonneg_of_isGloballyGeneratedOn k
    ((Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (InvertibleSheaf.tensorProductObjIso _ _).symm (γ ⁻¹ᵁ U)).mp hggL) hc
  have hpow_deg (K : InvertibleSheaf C) (n : ℕ) :
      LineBundleClass.eulerDegree k (LineBundleClass.mk K ^ n) = (n : ℤ) * K.eulerDegree k := by
    induction n with
    | zero => rw [pow_zero, LineBundleClass.eulerDegree_one, Nat.cast_zero, zero_mul]
    | succ j ih =>
      rw [pow_succ, LineBundleClass.eulerDegree_mul_of_smooth k, ih, LineBundleClass.eulerDegree_mk]
      push_cast; ring
  have hdeg_eq : M.eulerDegree k = (β : ℤ) * ((α : ℤ) * L.eulerDegree k + dH) := by
    rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorProduct,
      InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      LineBundleClass.eulerDegree_mul_of_smooth k, hpow_deg, hpow_deg]; push_cast; ring
  rw [hdeg_eq] at hdegM
  have hsum := nonneg_of_mul_nonneg_right hdegM (by exact_mod_cast hβ)
  have h2 : (α : ℤ) = (dH.natAbs : ℤ) + 1 := by exact_mod_cast rfl
  have h3 : dH ≤ (dH.natAbs : ℤ) := Int.le_natAbs
  by_contra hneg; push Not at hneg
  have h1 : (α : ℤ) * L.eulerDegree k ≤ -(α : ℤ) := by nlinarith
  omega

/-- Every finite locally free sheaf on a `k`-scheme `X` that is weakly positive over `⊤` is nef. -/
theorem IsWeaklyPositiveOn.isNef (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {E : FiniteLocallyFreeSheaf X} (hE : E.IsWeaklyPositiveOn ⊤) : E.IsNef k :=
  fun C _ _ _ γ _ L φ hφ ↦ @IsWeaklyPositiveOn.eulerDegree_nonneg_of_mem k _ X C _ _ _ E ⊤ hE γ
    (genericPoint C) (Opens.mem_top _) L φ hφ

end Nef

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (K : Type u) [Field K]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 n) inferInstance :
    InvertibleSheaf (projectiveLine K))

/-- On `ℙ¹_K`, the twisting sheaf `𝒪(1)` is weakly positive over `⊤`. -/
theorem isWeaklyPositiveOn_top_twistingSheaf_one :
    ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ 1)).IsWeaklyPositiveOn ⊤ :=
  InvertibleSheaf.IsAmple.isWeaklyPositiveOn_top
    (InvertibleSheaf.isAmple_iff.mpr (isAmple_twistingSheaf_one K))

/-- On `ℙ¹_K`, the trivial twisting sheaf `𝒪(0)` is weakly positive over `⊤` (yet not ample). -/
theorem isWeaklyPositiveOn_top_twistingSheaf_zero :
    ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ 0)).IsWeaklyPositiveOn ⊤ := by
  obtain ⟨e0⟩ := (nonempty_iso_twistingSheaf_iff K (InvertibleSheaf.trivial (projectiveLine K))
    0).mpr (InvertibleSheaf.eulerDegree_trivial K)
  exact FiniteLocallyFreeSheaf.IsWeaklyPositiveOn.of_isGloballyGeneratedOn
    (InvertibleSheaf.isAmple_iff.mpr (isAmple_twistingSheaf_one K))
    ((Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (e0.symm ≪≫ InvertibleSheaf.trivialObjIsoUnit (projectiveLine K)) ⊤).mpr
      (Scheme.Modules.isGloballyGeneratedOn_unit ⊤))

/-- On `ℙ¹_K`, the twisting sheaf `𝒪(1)` is nef. -/
theorem isNef_twistingSheaf_one :
    ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ 1)).IsNef K :=
  (isWeaklyPositiveOn_top_twistingSheaf_one K).isNef K

/-- On `ℙ¹_K`, the twisting sheaf `𝒪(0)` is nef. -/
theorem isNef_twistingSheaf_zero :
    ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ 0)).IsNef K :=
  (isWeaklyPositiveOn_top_twistingSheaf_zero K).isNef K

/-- On `ℙ¹_K`, the negative twisting sheaf `𝒪(-1)` is NOT nef. -/
theorem not_isNef_twistingSheaf_neg_one :
    ¬ ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ (-1))).IsNef K := by
  intro hnef
  let e := (Scheme.Modules.isFiniteLocallyFree (projectiveLine K)).ι.mapIso
    ((FiniteLocallyFreeSheaf.pullbackId (projectiveLine K)).app
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ (-1))))
  have hdeg := @hnef (projectiveLine K) _ _ _ (𝟙 (projectiveLine K)) (Category.id_comp _)
    (ℒ (-1)) e.hom (FiniteLocallyFreeSheaf.epi_hom_of_iso e)
  rw [eulerDegree_twistingSheaf] at hdeg; omega

/-- On `ℙ¹_K`, the negative twisting sheaf `𝒪(-1)` is NOT weakly positive over `⊤`. -/
theorem not_isWeaklyPositiveOn_top_twistingSheaf_neg_one :
    ¬ ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj
      (ℒ (-1))).IsWeaklyPositiveOn ⊤ :=
  fun hwp ↦ not_isNef_twistingSheaf_neg_one K (hwp.isNef K)

end TauCeti.AlgebraicGeometry.projectiveLine
