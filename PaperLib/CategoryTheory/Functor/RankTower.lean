module

public import PaperLib.CategoryTheory.Functor.RankFiltration

import PaperLib.CategoryTheory.Functor.SubcategoryDetection
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Skeletal Rank Detection, Inverse-Limit Tower, Dual Coreflection, and Representables

Building on `PaperLib.CategoryTheory.Functor.RankFiltration` and
`PaperLib.CategoryTheory.Functor.SubcategoryDetection`, this module establishes the skeletal
detection, inverse-limit tower, covariant dual coreflection, and sharp finite-field representable
theorems for the bounded-rank profinite presheaf filtration $\beta\langle n\rangle$ over a field
$\mathbb{F}$.

## Main declarations

- `CategoryTheory.fgModuleSkeletalRankLETop`,
  `CategoryTheory.isoClosure_fgModuleSkeletalRankLETop`,
  `CategoryTheory.skeletalRankProfinitePresheafQuotientHom`,
  `CategoryTheory.skeletalRankProfinitePresheafQuotientIso`,
  `CategoryTheory.mono_rankProfinitePresheafQuotient_map_iff_injective_fgModuleFin`,
  `CategoryTheory.mono_of_comp_rankProfinitePresheafQuotientPi_iff_injective_fgModuleFin`:
  skeletal coordinate object property $\{\mathbb{F}^t \mid t \le n\}$, replete closure agreement,
  quotient isomorphism, and single-object monomorphism detection at $\mathbb{F}^n$.
- `CategoryTheory.rankProfinitePresheafTowerDiagram`,
  `CategoryTheory.rankProfinitePresheafTowerCone`,
  `CategoryTheory.rankProfinitePresheafTowerLift`,
  `CategoryTheory.rankProfinitePresheafTowerIsLimit`,
  `CategoryTheory.rankProfinitePresheafLimitIso`:
  unconditional inverse-limit realization $G \cong \varprojlim_{n : \mathbb{N}} \beta\langle
  n\rangle G$ in `(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`.
- `CategoryTheory.rankProfiniteCoPresheafCoreflection`,
  `CategoryTheory.rankProfiniteCoPresheafCoreflectionIota`,
  `CategoryTheory.rankProfiniteCoPresheafCoreflectionTopIso`,
  `CategoryTheory.rankProfiniteCoPresheafCoreflectionTransition`,
  `CategoryTheory.instPreservesMonomorphismsRankProfiniteCoPresheafCoreflection`:
  covariant dual rank coreflection $\alpha\langle n\rangle^{\mathrm{prof}}$ on
  `FGModuleCat 𝔽 ⥤ Profiniteᵒᵖ`, monomorphic counit and transitions, top isomorphism, and
  monomorphism preservation.
- `CategoryTheory.rankProfinitePresheafQuotientRepresentableIso`,
  `CategoryTheory.isIso_rankProfinitePresheafQuotientPi_representable_iff`,
  `CategoryTheory.nonempty_iso_rankProfinitePresheafQuotient_representable_iff`,
  `CategoryTheory.rankProfinitePresheafQuotient_representable_tfae`,
  `CategoryTheory.isIso_rankProfinitePresheafQuotientTransition_representable`:
  sharp characterizations of representable profinite presheaves under $\beta\langle n\rangle$ over
  a finite field $\mathbb{F}$.
-/

@[expose] public section

namespace CategoryTheory

section SkeletalRankAndSingleObjectDetection

open CompHausLike Limits Opposite

/- Universe `w` parameterizes profinite spaces independently of the field universe `u`. -/
universe w u

variable (𝔽 : Type u) [Field 𝔽]

/-- Skeletal bounded-rank object property on `FGModuleCat 𝔽` selecting the canonical coordinate
models $\{\mathbb{F}^t \mid (t : \mathbb{N}_\infty) \le n\}$. -/
def fgModuleSkeletalRankLETop (n : ℕ∞) : ObjectProperty (FGModuleCat.{u} 𝔽) :=
  fun V ↦ ∃ t : ℕ, (t : ℕ∞) ≤ n ∧ V = fgModuleFin 𝔽 t

/-- Definitional unfolding of `fgModuleSkeletalRankLETop`. -/
lemma fgModuleSkeletalRankLETop_def (n : ℕ∞) :
    fgModuleSkeletalRankLETop 𝔽 n = fun V ↦ ∃ t : ℕ, (t : ℕ∞) ≤ n ∧ V = fgModuleFin 𝔽 t := rfl

/-- Membership equivalence for `fgModuleSkeletalRankLETop 𝔽 n`. -/
@[grind =]
lemma fgModuleSkeletalRankLETop_iff (n : ℕ∞) (V : FGModuleCat.{u} 𝔽) :
    fgModuleSkeletalRankLETop 𝔽 n V ↔ ∃ t : ℕ, (t : ℕ∞) ≤ n ∧ V = fgModuleFin 𝔽 t := Iff.rfl

/-- Positive `[Nontrivial]` witness: $\mathbb{F}^{d + 1}$ satisfies
`fgModuleSkeletalRankLETop 𝔽 ((d + 1 : ℕ) : ℕ∞)`. -/
theorem fgModuleSkeletalRankLETop_fgModuleFin_succ (d : ℕ) :
    fgModuleSkeletalRankLETop 𝔽 ((d + 1 : ℕ) : ℕ∞) (fgModuleFin 𝔽 (d + 1)) :=
  ⟨d + 1, le_rfl, rfl⟩

/-- Negative `[Nontrivial]` witness: $\mathbb{F}^{d + 1}$ does not satisfy
`fgModuleSkeletalRankLETop 𝔽 (d : ℕ∞)`. -/
theorem not_fgModuleSkeletalRankLETop_fgModuleFin_succ (d : ℕ) :
    ¬ fgModuleSkeletalRankLETop 𝔽 (d : ℕ∞) (fgModuleFin 𝔽 (d + 1)) := by
  rintro ⟨t, ht, heq⟩
  have hfin : Module.finrank 𝔽 (fgModuleFin 𝔽 (d + 1)).obj =
      Module.finrank 𝔽 (fgModuleFin 𝔽 t).obj := congrArg (fun W ↦ Module.finrank 𝔽 W.obj) heq
  rw [finrank_fgModuleFin, finrank_fgModuleFin] at hfin
  have htd : t ≤ d := Nat.cast_le.mp ht
  omega

/-- The isomorphism closure of the skeletal object property $\{\mathbb{F}^t \mid t \le n\}$
equals the replete bounded-rank property `fgModuleRankLETop 𝔽 n`. -/
theorem isoClosure_fgModuleSkeletalRankLETop (n : ℕ∞) :
    (fgModuleSkeletalRankLETop 𝔽 n).isoClosure = fgModuleRankLETop 𝔽 n := by
  ext V
  refine ⟨?_, fun hV ↦ ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, ⟨e⟩⟩
    rw [fgModuleRankLETop_iff]
    have hfin :=
      ((forget₂ (FGModuleCat.{u} 𝔽) (ModuleCat.{u} 𝔽)).mapIso e).toLinearEquiv.finrank_eq
    change Module.finrank 𝔽 V.obj = Module.finrank 𝔽 (fgModuleFin 𝔽 t).obj at hfin
    rw [hfin, finrank_fgModuleFin]
    exact ht
  · rw [fgModuleRankLETop_iff] at hV
    let t := Module.finrank 𝔽 V.obj
    have ht : fgModuleRankLE 𝔽 t V := le_rfl
    let ret := fgModuleFinRetract 𝔽 ht
    refine ⟨fgModuleFin 𝔽 t, ⟨t, hV, rfl⟩, ⟨Iso.mk ret.i ret.r ret.retract
      (fgModuleFinRetract_r_comp_i_of_finrank_eq 𝔽 ht rfl)⟩⟩

/-- Every coordinate model in `fgModuleSkeletalRankLETop 𝔽 n` satisfies
`fgModuleRankLETop 𝔽 n`. -/
lemma fgModuleSkeletalRankLETop_le (n : ℕ∞) :
    fgModuleSkeletalRankLETop 𝔽 n ≤ fgModuleRankLETop 𝔽 n :=
  fun _ ⟨_, ht, hV⟩ ↦ hV ▸ fgModuleRankLETop_fgModuleFin 𝔽 ht

/-- Comparison natural transformation from `rankProfinitePresheafQuotient 𝔽 n` to the skeletal
quotient `subcategoryProfinitePresheafQuotient (fgModuleSkeletalRankLETop 𝔽 n)`. -/
def skeletalRankProfinitePresheafQuotientHom (n : ℕ∞) :
    (rankProfinitePresheafQuotient 𝔽 n :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶
      subcategoryProfinitePresheafQuotient (fgModuleSkeletalRankLETop 𝔽 n) :=
  subcategoryProfinitePresheafQuotientOfLE (fgModuleSkeletalRankLETop_le 𝔽 n)

/-- Definitional unfolding of `skeletalRankProfinitePresheafQuotientHom`. -/
lemma skeletalRankProfinitePresheafQuotientHom_def (n : ℕ∞) :
    skeletalRankProfinitePresheafQuotientHom.{w} 𝔽 n =
      subcategoryProfinitePresheafQuotientOfLE (fgModuleSkeletalRankLETop_le 𝔽 n) := rfl

/-- Component of `skeletalRankProfinitePresheafQuotientHom 𝔽 n` at a profinite presheaf
`G`. -/
@[simp, grind =]
lemma skeletalRankProfinitePresheafQuotientHom_app (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    (skeletalRankProfinitePresheafQuotientHom 𝔽 n).app G =
      (subcategoryProfinitePresheafQuotientOfLE (fgModuleSkeletalRankLETop_le 𝔽 n)).app G := rfl

/-- `skeletalRankProfinitePresheafQuotientHom 𝔽 n` is a natural isomorphism. -/
instance instIsIsoSkeletalRankProfinitePresheafQuotientHom (n : ℕ∞) :
    IsIso (skeletalRankProfinitePresheafQuotientHom.{w} 𝔽 n) := by
  have hIsoSub : IsIso (subcategoryProfinitePresheafQuotientOfLE
      (fgModuleSkeletalRankLETop_le 𝔽 n) :
      (subcategoryProfinitePresheafQuotient (fgModuleRankLETop 𝔽 n) :
        ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶ _) :=
    isIso_subcategoryProfinitePresheafQuotientOfLE_of_le_isoClosure
      (fgModuleSkeletalRankLETop_le 𝔽 n)
      (le_of_eq (isoClosure_fgModuleSkeletalRankLETop 𝔽 n).symm)
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _
    (skeletalRankProfinitePresheafQuotientHom 𝔽 n) fun G ↦
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X ↦
      inferInstanceAs (IsIso (((subcategoryProfinitePresheafQuotientOfLE
        (fgModuleSkeletalRankLETop_le 𝔽 n)).app G).app X))

/-- Canonical natural isomorphism identifying `rankProfinitePresheafQuotient 𝔽 n` with the
profinite presheaf quotient for the skeletal subcategory $\{\mathbb{F}^t \mid t \le n\}$. -/
noncomputable def skeletalRankProfinitePresheafQuotientIso (n : ℕ∞) :
    (rankProfinitePresheafQuotient 𝔽 n :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ≅
      subcategoryProfinitePresheafQuotient (fgModuleSkeletalRankLETop 𝔽 n) :=
  asIso (skeletalRankProfinitePresheafQuotientHom 𝔽 n)

/-- Definitional unfolding of `skeletalRankProfinitePresheafQuotientIso`. -/
lemma skeletalRankProfinitePresheafQuotientIso_def (n : ℕ∞) :
    skeletalRankProfinitePresheafQuotientIso.{w} 𝔽 n =
      asIso (skeletalRankProfinitePresheafQuotientHom.{w} 𝔽 n) := rfl

/-- Forward morphism of `skeletalRankProfinitePresheafQuotientIso 𝔽 n`. -/
@[simp, grind =]
lemma skeletalRankProfinitePresheafQuotientIso_hom (n : ℕ∞) :
    (skeletalRankProfinitePresheafQuotientIso.{w} 𝔽 n).hom =
      skeletalRankProfinitePresheafQuotientHom.{w} 𝔽 n := rfl

/-- Single-object monomorphism detection at $\mathbb{F}^n$: for $n \in \mathbb{N}$ and any
morphism `ν : G₁ ⟶ G₂` in `(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite.{w}`,
`(rankProfinitePresheafQuotient 𝔽 n).map ν` is a monomorphism if and only if `ν` is injective when
evaluated at `fgModuleFin 𝔽 n`. -/
theorem mono_rankProfinitePresheafQuotient_map_iff_injective_fgModuleFin (n : ℕ)
    {G₁ G₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}} (ν : G₁ ⟶ G₂) :
    Mono ((rankProfinitePresheafQuotient 𝔽 (n : ℕ∞)).map ν) ↔
      Function.Injective (ν.app (op (fgModuleFin 𝔽 n))) := by
  rw [mono_rankProfinitePresheafQuotient_map_iff]
  refine ⟨fun h ↦ h (fgModuleRankLETop_fgModuleFin 𝔽 le_rfl), fun hinj Y hY x y hxy ↦ ?_⟩
  rw [fgModuleRankLETop_coe] at hY
  let ret := fgModuleFinRetract 𝔽 hY
  have hrx : G₁.map ret.r.op x = G₁.map ret.r.op y := by
    apply hinj
    have hx := ConcreteCategory.congr_hom (ν.naturality ret.r.op) x
    have hy := ConcreteCategory.congr_hom (ν.naturality ret.r.op) y
    exact hx.trans ((congrArg (G₂.map ret.r.op) hxy).trans hy.symm)
  have hcomp := G₁.map_comp ret.r.op ret.i.op
  rw [← op_comp, ret.retract, op_id, G₁.map_id] at hcomp
  have hix := ConcreteCategory.congr_hom hcomp.symm x
  have hiy := ConcreteCategory.congr_hom hcomp.symm y
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hix hiy
  exact hix.symm.trans ((congrArg (G₁.map ret.i.op) hrx).trans hiy)

/-- Single-object factored monomorphism detection at $\mathbb{F}^n$: if `ν : G₁ ⟶ G₂` factors
across `(rankProfinitePresheafQuotientPi 𝔽 n).app G₁` as `νn` (without assuming `G₂` is
$\mathcal{D}_{\le n}$-separated), then `νn` is a monomorphism if and only if
`ν.app (op (fgModuleFin 𝔽 n))` is injective. -/
theorem mono_of_comp_rankProfinitePresheafQuotientPi_iff_injective_fgModuleFin (n : ℕ)
    {G₁ G₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}} {ν : G₁ ⟶ G₂}
    {νn : (rankProfinitePresheafQuotient 𝔽 (n : ℕ∞)).obj G₁ ⟶ G₂}
    (hfac : (rankProfinitePresheafQuotientPi 𝔽 (n : ℕ∞)).app G₁ ≫ νn = ν) :
    Mono νn ↔ Function.Injective (ν.app (op (fgModuleFin 𝔽 n))) :=
  (mono_profinite_of_comp_toSubcategoryQuotient_iff_injective
    (D := fgModuleRankLETop 𝔽 (n : ℕ∞)) hfac).trans
    ((mono_rankProfinitePresheafQuotient_map_iff 𝔽 (n : ℕ∞) ν).symm.trans
      (mono_rankProfinitePresheafQuotient_map_iff_injective_fgModuleFin 𝔽 n ν))

end SkeletalRankAndSingleObjectDetection

section RankFiltrationTowerConstruction

open CompHausLike Limits Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽]

/-- Inverse-system diagram `ℕᵒᵖ ⥤ ((FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite.{w})` sending `op n` to
$\beta\langle n\rangle G$ and `op m ⟶ op n` ($n \le m$) to the surjective transition
$\beta\langle m\rangle G \twoheadrightarrow \beta\langle n\rangle G$. -/
def rankProfinitePresheafTowerDiagram (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    ℕᵒᵖ ⥤ ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) where
  obj N := (rankProfinitePresheafQuotient 𝔽 ((unop N : ℕ) : ℕ∞)).obj G
  map f :=
    (rankProfinitePresheafQuotientTransition 𝔽 (Nat.cast_le.mpr (leOfHom f.unop))).app G
  map_id N := NatTrans.congr_app
    (rankProfinitePresheafQuotientTransition_refl 𝔽 ((unop N : ℕ) : ℕ∞)) G
  map_comp f g := NatTrans.congr_app (rankProfinitePresheafQuotientTransition_trans 𝔽
    (Nat.cast_le.mpr (leOfHom g.unop)) (Nat.cast_le.mpr (leOfHom f.unop))).symm G

/-- Definitional unfolding of `rankProfinitePresheafTowerDiagram`. -/
lemma rankProfinitePresheafTowerDiagram_def (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    rankProfinitePresheafTowerDiagram 𝔽 G =
      { obj := fun N ↦ (rankProfinitePresheafQuotient 𝔽 ((unop N : ℕ) : ℕ∞)).obj G
        map := fun f ↦
          (rankProfinitePresheafQuotientTransition 𝔽 (Nat.cast_le.mpr (leOfHom f.unop))).app G
        map_id := (rankProfinitePresheafTowerDiagram 𝔽 G).map_id
        map_comp := (rankProfinitePresheafTowerDiagram 𝔽 G).map_comp } := rfl

/-- Object evaluation of `rankProfinitePresheafTowerDiagram 𝔽 G` at `op n`. -/
@[simp, grind =]
lemma rankProfinitePresheafTowerDiagram_obj (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    (n : ℕ) :
    (rankProfinitePresheafTowerDiagram 𝔽 G).obj (op n) =
      (rankProfinitePresheafQuotient 𝔽 (n : ℕ∞)).obj G := rfl

/-- Morphism evaluation of `rankProfinitePresheafTowerDiagram 𝔽 G`. -/
@[simp, grind =]
lemma rankProfinitePresheafTowerDiagram_map (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    {n m : ℕ} (f : op m ⟶ op n) :
    (rankProfinitePresheafTowerDiagram 𝔽 G).map f =
      (rankProfinitePresheafQuotientTransition 𝔽 (Nat.cast_le.mpr (leOfHom f.unop))).app G := rfl

/-- Canonical cone with vertex $G$ over `rankProfinitePresheafTowerDiagram 𝔽 G` formed by the
quotient projections $\pi\langle n\rangle_G : G \twoheadrightarrow \beta\langle n\rangle G$. -/
def rankProfinitePresheafTowerCone (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    Cone (rankProfinitePresheafTowerDiagram 𝔽 G) where
  pt := G
  π :=
    { app := fun N ↦ (rankProfinitePresheafQuotientPi 𝔽 ((unop N : ℕ) : ℕ∞)).app G
      naturality := fun {_ _} f ↦
        (Category.id_comp _).trans
          (NatTrans.congr_app (rankProfinitePresheafQuotientPi_comp_transition 𝔽
            (Nat.cast_le.mpr (leOfHom f.unop))) G).symm }

/-- Definitional unfolding of `rankProfinitePresheafTowerCone`. -/
lemma rankProfinitePresheafTowerCone_def (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    rankProfinitePresheafTowerCone 𝔽 G =
      { pt := G, π := (rankProfinitePresheafTowerCone 𝔽 G).π } := rfl

/-- Cone point of `rankProfinitePresheafTowerCone 𝔽 G` is `G`. -/
@[simp, grind =]
lemma rankProfinitePresheafTowerCone_pt (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    (rankProfinitePresheafTowerCone 𝔽 G).pt = G := rfl

/-- The `op n`-th leg of `rankProfinitePresheafTowerCone 𝔽 G` is
`(rankProfinitePresheafQuotientPi 𝔽 n).app G`. -/
@[simp, grind =]
lemma rankProfinitePresheafTowerCone_π_app (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    (n : ℕ) :
    (rankProfinitePresheafTowerCone 𝔽 G).π.app (op n) =
      (rankProfinitePresheafQuotientPi 𝔽 (n : ℕ∞)).app G := rfl

/-- When $\dim_{\mathbb{F}} V \le n$, evaluating the $n$-th cone leg of
`rankProfinitePresheafTowerCone 𝔽 G` at `op V` yields an isomorphism in `Profinite.{w}`. -/
noncomputable def rankPiAppIsoOfFinrankLE (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    {V : FGModuleCat.{u} 𝔽} {n : ℕ} (hn : Module.finrank 𝔽 V.obj ≤ n) :
    G.obj (op V) ≅ ((rankProfinitePresheafTowerDiagram 𝔽 G).obj (op n)).obj (op V) :=
  CompHausLike.isoOfBijective (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op n)).app (op V))
    (bijective_rankProfinitePresheafQuotientPi_app_app_of_le 𝔽 G
      ((fgModuleRankLETop_iff 𝔽 (n : ℕ∞) V).mpr (Nat.cast_le.mpr hn)))

/-- Definitional unfolding of `rankPiAppIsoOfFinrankLE`. -/
lemma rankPiAppIsoOfFinrankLE_def (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    {V : FGModuleCat.{u} 𝔽} {n : ℕ} (hn : Module.finrank 𝔽 V.obj ≤ n) :
    rankPiAppIsoOfFinrankLE 𝔽 G hn =
      CompHausLike.isoOfBijective (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op n)).app (op V))
        (bijective_rankProfinitePresheafQuotientPi_app_app_of_le 𝔽 G
          ((fgModuleRankLETop_iff 𝔽 (n : ℕ∞) V).mpr (Nat.cast_le.mpr hn))) := rfl

/-- Forward morphism of `rankPiAppIsoOfFinrankLE 𝔽 G hn`. -/
@[simp, grind =]
lemma rankPiAppIsoOfFinrankLE_hom (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    {V : FGModuleCat.{u} 𝔽} {n : ℕ} (hn : Module.finrank 𝔽 V.obj ≤ n) :
    (rankPiAppIsoOfFinrankLE 𝔽 G hn).hom =
      (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op n)).app (op V)) := rfl

end RankFiltrationTowerConstruction

section RankFiltrationTowerLimit

open CompHausLike Limits Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽]

private lemma towerLiftApp_comp_pi {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (s : Cone (rankProfinitePresheafTowerDiagram 𝔽 G)) (V : FGModuleCat.{u} 𝔽) (n : ℕ) :
    ((s.π.app (op (Module.finrank 𝔽 V.obj))).app (op V) ≫
        (rankPiAppIsoOfFinrankLE 𝔽 G (V := V) le_rfl).inv) ≫
      (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op n)).app (op V)) =
      (s.π.app (op n)).app (op V) := by
  let d := Module.finrank 𝔽 V.obj
  let N := max n d
  have hdN : d ≤ N := le_max_right n d
  have hnN : n ≤ N := le_max_left n d
  let e_d := rankPiAppIsoOfFinrankLE 𝔽 G (V := V) (le_rfl : Module.finrank 𝔽 V.obj ≤ d)
  let e_N := rankPiAppIsoOfFinrankLE 𝔽 G (V := V) hdN
  let tdN := ((rankProfinitePresheafTowerDiagram 𝔽 G).map (homOfLE hdN).op).app (op V)
  let tnN := ((rankProfinitePresheafTowerDiagram 𝔽 G).map (homOfLE hnN).op).app (op V)
  have hπdN : e_N.hom ≫ tdN = e_d.hom :=
    NatTrans.congr_app ((rankProfinitePresheafTowerCone 𝔽 G).w (homOfLE hdN).op) (op V)
  have hπnN : e_N.hom ≫ tnN = (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op n)).app (op V)) :=
    NatTrans.congr_app ((rankProfinitePresheafTowerCone 𝔽 G).w (homOfLE hnN).op) (op V)
  have hsd : (s.π.app (op N)).app (op V) ≫ tdN = (s.π.app (op d)).app (op V) :=
    NatTrans.congr_app (s.w (homOfLE hdN).op) (op V)
  have hsn : (s.π.app (op N)).app (op V) ≫ tnN = (s.π.app (op n)).app (op V) :=
    NatTrans.congr_app (s.w (homOfLE hnN).op) (op V)
  have hinv : tdN ≫ e_d.inv = e_N.inv := by
    apply (cancel_epi e_N.hom).mp
    rw [← Category.assoc, hπdN, e_d.hom_inv_id, e_N.hom_inv_id]
  change ((s.π.app (op d)).app (op V) ≫ e_d.inv) ≫
      (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op n)).app (op V)) =
    (s.π.app (op n)).app (op V)
  rw [← hsd, ← hπnN, Category.assoc, Category.assoc, ← Category.assoc tdN, hinv,
    ← Category.assoc e_N.inv, e_N.inv_hom_id, Category.id_comp, hsn]

/-- Cone-lift morphism `s.pt ⟶ G` for any cone `s` over `rankProfinitePresheafTowerDiagram 𝔽 G`,
defined objectwise at `op V` by inverting $\pi\langle \dim_{\mathbb{F}} V\rangle_{G, V}$. -/
noncomputable def rankProfinitePresheafTowerLift {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (s : Cone (rankProfinitePresheafTowerDiagram 𝔽 G)) : s.pt ⟶ G where
  app X :=
    (s.π.app (op (Module.finrank 𝔽 (unop X).obj))).app (op (unop X)) ≫
      (rankPiAppIsoOfFinrankLE 𝔽 G (V := unop X) le_rfl).inv
  naturality {X₁ X₂} f := by
    rcases X₁, X₂ with ⟨⟨V₁⟩, ⟨V₂⟩⟩
    let N := max (Module.finrank 𝔽 V₁.obj) (Module.finrank 𝔽 V₂.obj)
    let e₂ := rankPiAppIsoOfFinrankLE 𝔽 G (V := V₂) (n := N)
      (le_max_right (Module.finrank 𝔽 V₁.obj) (Module.finrank 𝔽 V₂.obj))
    apply (cancel_mono e₂.hom).mp
    have h₁ := towerLiftApp_comp_pi 𝔽 s V₁ N
    have h₂ := towerLiftApp_comp_pi 𝔽 s V₂ N
    have hs_nat := (s.π.app (op N)).naturality f
    have hπ_nat := ((rankProfinitePresheafTowerCone 𝔽 G).π.app (op N)).naturality f
    simp only [Functor.const_obj_obj] at hs_nat hπ_nat
    rw [rankPiAppIsoOfFinrankLE_hom]
    calc (s.pt.map f ≫ ((s.π.app (op (Module.finrank 𝔽 V₂.obj))).app (op V₂) ≫
            (rankPiAppIsoOfFinrankLE 𝔽 G (V := V₂) le_rfl).inv)) ≫
            (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op N)).app (op V₂))
        = s.pt.map f ≫ (((s.π.app (op (Module.finrank 𝔽 V₂.obj))).app (op V₂) ≫
            (rankPiAppIsoOfFinrankLE 𝔽 G (V := V₂) le_rfl).inv) ≫
            (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op N)).app (op V₂))) :=
          Category.assoc _ _ _
      _ = s.pt.map f ≫ (s.π.app (op N)).app (op V₂) := by rw [h₂]
      _ = (s.π.app (op N)).app (op V₁) ≫
            ((rankProfinitePresheafTowerDiagram 𝔽 G).obj (op N)).map f := hs_nat
      _ = (((s.π.app (op (Module.finrank 𝔽 V₁.obj))).app (op V₁) ≫
            (rankPiAppIsoOfFinrankLE 𝔽 G (V := V₁) le_rfl).inv) ≫
            (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op N)).app (op V₁))) ≫
            ((rankProfinitePresheafTowerDiagram 𝔽 G).obj (op N)).map f := by rw [h₁]
      _ = ((s.π.app (op (Module.finrank 𝔽 V₁.obj))).app (op V₁) ≫
            (rankPiAppIsoOfFinrankLE 𝔽 G (V := V₁) le_rfl).inv) ≫
            ((((rankProfinitePresheafTowerCone 𝔽 G).π.app (op N)).app (op V₁)) ≫
              ((rankProfinitePresheafTowerDiagram 𝔽 G).obj (op N)).map f) :=
          Category.assoc _ _ _
      _ = ((s.π.app (op (Module.finrank 𝔽 V₁.obj))).app (op V₁) ≫
            (rankPiAppIsoOfFinrankLE 𝔽 G (V := V₁) le_rfl).inv) ≫
            (G.map f ≫ (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op N)).app (op V₂))) :=
          congrArg (((s.π.app (op (Module.finrank 𝔽 V₁.obj))).app (op V₁) ≫
            (rankPiAppIsoOfFinrankLE 𝔽 G (V := V₁) le_rfl).inv) ≫ ·) hπ_nat.symm
      _ = (((s.π.app (op (Module.finrank 𝔽 V₁.obj))).app (op V₁) ≫
            (rankPiAppIsoOfFinrankLE 𝔽 G (V := V₁) le_rfl).inv) ≫ G.map f) ≫
            (((rankProfinitePresheafTowerCone 𝔽 G).π.app (op N)).app (op V₂)) :=
          (Category.assoc _ _ _).symm

/-- Definitional unfolding of `rankProfinitePresheafTowerLift`. -/
lemma rankProfinitePresheafTowerLift_def {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (s : Cone (rankProfinitePresheafTowerDiagram 𝔽 G)) :
    rankProfinitePresheafTowerLift 𝔽 s =
      { app := fun X ↦
          (s.π.app (op (Module.finrank 𝔽 (unop X).obj))).app (op (unop X)) ≫
            (rankPiAppIsoOfFinrankLE 𝔽 G (V := unop X) le_rfl).inv
        naturality := (rankProfinitePresheafTowerLift 𝔽 s).naturality } := rfl

/-- Component of `rankProfinitePresheafTowerLift 𝔽 s` at `op V`. -/
@[simp, grind =]
lemma rankProfinitePresheafTowerLift_app {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (s : Cone (rankProfinitePresheafTowerDiagram 𝔽 G)) (V : FGModuleCat.{u} 𝔽) :
    (rankProfinitePresheafTowerLift 𝔽 s).app (op V) =
      (s.π.app (op (Module.finrank 𝔽 V.obj))).app (op V) ≫
        (rankPiAppIsoOfFinrankLE 𝔽 G (V := V) le_rfl).inv := rfl

private lemma rankProfinitePresheafTowerLift_comp_cone_π
    {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (s : Cone (rankProfinitePresheafTowerDiagram 𝔽 G)) (n : ℕ) :
    rankProfinitePresheafTowerLift 𝔽 s ≫ (rankProfinitePresheafTowerCone 𝔽 G).π.app (op n) =
      s.π.app (op n) := by
  refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
  exact towerLiftApp_comp_pi 𝔽 s V n

/-- Postcomposing `rankProfinitePresheafTowerLift 𝔽 s` with
`(rankProfinitePresheafQuotientPi 𝔽 n).app G` recovers the `op n`-th cone leg `s.π.app (op n)`. -/
@[reassoc (attr := simp)]
lemma rankProfinitePresheafTowerLift_comp_pi {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (s : Cone (rankProfinitePresheafTowerDiagram 𝔽 G)) (n : ℕ) :
    rankProfinitePresheafTowerLift 𝔽 s ≫ (rankProfinitePresheafQuotientPi 𝔽 (n : ℕ∞)).app G =
      s.π.app (op n) :=
  rankProfinitePresheafTowerLift_comp_cone_π 𝔽 s n

/-- Every profinite presheaf $G$ on `FGModuleCat 𝔽` is the limit of its bounded-rank quotient
tower $\cdots \twoheadrightarrow \beta\langle n + 1\rangle G \twoheadrightarrow
\beta\langle n\rangle G \twoheadrightarrow \cdots \twoheadrightarrow \beta\langle 0\rangle G$. -/
noncomputable def rankProfinitePresheafTowerIsLimit (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    IsLimit (rankProfinitePresheafTowerCone 𝔽 G) where
  lift s := rankProfinitePresheafTowerLift 𝔽 s
  fac s N := by
    rcases N with ⟨n⟩
    exact rankProfinitePresheafTowerLift_comp_cone_π 𝔽 s n
  uniq s m hm := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    let d := Module.finrank 𝔽 V.obj
    let e_d := rankPiAppIsoOfFinrankLE 𝔽 G (V := V) (le_rfl : Module.finrank 𝔽 V.obj ≤ d)
    apply (cancel_mono e_d.hom).mp
    have h₁ := NatTrans.congr_app (hm (op d)) (op V)
    have h₂ := NatTrans.congr_app (rankProfinitePresheafTowerLift_comp_cone_π 𝔽 s d) (op V)
    exact h₁.trans h₂.symm

/-- Definitional unfolding of `rankProfinitePresheafTowerIsLimit`. -/
lemma rankProfinitePresheafTowerIsLimit_def (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    rankProfinitePresheafTowerIsLimit 𝔽 G =
      { lift := fun s ↦ rankProfinitePresheafTowerLift 𝔽 s
        fac := (rankProfinitePresheafTowerIsLimit 𝔽 G).fac
        uniq := (rankProfinitePresheafTowerIsLimit 𝔽 G).uniq } := rfl

/-- Cone lift of `rankProfinitePresheafTowerIsLimit 𝔽 G` equals
`rankProfinitePresheafTowerLift 𝔽 s`. -/
@[simp, grind =]
lemma rankProfinitePresheafTowerIsLimit_lift (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    (s : Cone (rankProfinitePresheafTowerDiagram 𝔽 G)) :
    (rankProfinitePresheafTowerIsLimit 𝔽 G).lift s = rankProfinitePresheafTowerLift 𝔽 s := rfl

/-- `rankProfinitePresheafTowerDiagram 𝔽 G` unconditionally admits a limit in
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite.{w}`. -/
instance instHasLimitRankProfinitePresheafTowerDiagram
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    HasLimit (rankProfinitePresheafTowerDiagram 𝔽 G) :=
  ⟨⟨rankProfinitePresheafTowerCone 𝔽 G, rankProfinitePresheafTowerIsLimit 𝔽 G⟩⟩

/-- Canonical isomorphism $G \cong \varprojlim_{n : \mathbb{N}} \beta\langle n\rangle G$ in
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite.{w}`. -/
noncomputable def rankProfinitePresheafLimitIso (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    G ≅ limit (rankProfinitePresheafTowerDiagram 𝔽 G) :=
  (rankProfinitePresheafTowerIsLimit 𝔽 G).conePointUniqueUpToIso (limit.isLimit _)

/-- Definitional unfolding of `rankProfinitePresheafLimitIso`. -/
lemma rankProfinitePresheafLimitIso_def (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    rankProfinitePresheafLimitIso 𝔽 G =
      (rankProfinitePresheafTowerIsLimit 𝔽 G).conePointUniqueUpToIso (limit.isLimit _) := rfl

/-- `(rankProfinitePresheafLimitIso 𝔽 G).hom` intertwines each limit projection with
`(rankProfinitePresheafQuotientPi 𝔽 (n : ℕ∞)).app G`. -/
@[reassoc (attr := simp)]
theorem rankProfinitePresheafLimitIso_hom_comp_π (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    (n : ℕ) :
    (rankProfinitePresheafLimitIso 𝔽 G).hom ≫
      limit.π (rankProfinitePresheafTowerDiagram 𝔽 G) (op n) =
      (rankProfinitePresheafQuotientPi 𝔽 (n : ℕ∞)).app G :=
  (rankProfinitePresheafTowerIsLimit 𝔽 G).conePointUniqueUpToIso_hom_comp (limit.isLimit _) (op n)

end RankFiltrationTowerLimit

section DualCoPresheafRankCoreflection

open Limits Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽]

/-- Covariant dual bounded-rank coreflection endofunctor $\alpha\langle n\rangle^{\mathrm{prof}}$ on
`FGModuleCat 𝔽 ⥤ Profiniteᵒᵖ` induced by `rankProfinitePresheafQuotient 𝔽 n`. -/
def rankProfiniteCoPresheafCoreflection (n : ℕ∞) :
    (FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) ⥤ (FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) where
  obj H := ((rankProfinitePresheafQuotient 𝔽 n).obj H.leftOp).rightOp
  map η := NatTrans.rightOp ((rankProfinitePresheafQuotient 𝔽 n).map (NatTrans.leftOp η))
  map_id H := by
    have hid : NatTrans.leftOp (𝟙 H) = 𝟙 H.leftOp := rfl
    rw [hid, Functor.map_id]; rfl
  map_comp f g := by
    have hcomp : NatTrans.leftOp (f ≫ g) = NatTrans.leftOp g ≫ NatTrans.leftOp f := rfl
    rw [hcomp, Functor.map_comp]; rfl

/-- Definitional unfolding of `rankProfiniteCoPresheafCoreflection`. -/
lemma rankProfiniteCoPresheafCoreflection_def (n : ℕ∞) :
    rankProfiniteCoPresheafCoreflection.{w} 𝔽 n =
      { obj := fun H ↦ ((rankProfinitePresheafQuotient 𝔽 n).obj H.leftOp).rightOp
        map := fun η ↦
          NatTrans.rightOp ((rankProfinitePresheafQuotient 𝔽 n).map (NatTrans.leftOp η))
        map_id := (rankProfiniteCoPresheafCoreflection 𝔽 n).map_id
        map_comp := (rankProfiniteCoPresheafCoreflection 𝔽 n).map_comp } := rfl

/-- Object action of `rankProfiniteCoPresheafCoreflection 𝔽 n` on a profinite copresheaf
`H`. -/
@[simp, grind =]
lemma rankProfiniteCoPresheafCoreflection_obj (n : ℕ∞) (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :
    (rankProfiniteCoPresheafCoreflection 𝔽 n).obj H =
      ((rankProfinitePresheafQuotient 𝔽 n).obj H.leftOp).rightOp := rfl

/-- Morphism action of `rankProfiniteCoPresheafCoreflection 𝔽 n`. -/
@[simp, grind =]
lemma rankProfiniteCoPresheafCoreflection_map (n : ℕ∞)
    {H₁ H₂ : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ} (η : H₁ ⟶ H₂) :
    (rankProfiniteCoPresheafCoreflection 𝔽 n).map η =
      NatTrans.rightOp ((rankProfinitePresheafQuotient 𝔽 n).map (NatTrans.leftOp η)) := rfl

/-- Canonical monomorphic natural transformation
$\iota\langle n\rangle : \alpha\langle n\rangle^{\mathrm{prof}} \Rightarrow \mathrm{Id}$ on
`FGModuleCat 𝔽 ⥤ Profiniteᵒᵖ` dual to $\pi\langle n\rangle$. -/
def rankProfiniteCoPresheafCoreflectionIota (n : ℕ∞) :
    (rankProfiniteCoPresheafCoreflection 𝔽 n :
      (FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) ⥤ _) ⟶ 𝟭 _ where
  app H := NatTrans.rightOp ((rankProfinitePresheafQuotientPi 𝔽 n).app H.leftOp)
  naturality {_ _} η := by
    refine NatTrans.ext (funext fun V ↦ ?_)
    exact congrArg Quiver.Hom.op (NatTrans.congr_app
      ((rankProfinitePresheafQuotientPi 𝔽 n).naturality (NatTrans.leftOp η)) (op V)).symm

/-- Definitional unfolding of `rankProfiniteCoPresheafCoreflectionIota`. -/
lemma rankProfiniteCoPresheafCoreflectionIota_def (n : ℕ∞) :
    rankProfiniteCoPresheafCoreflectionIota.{w} 𝔽 n =
      { app := fun H ↦ NatTrans.rightOp ((rankProfinitePresheafQuotientPi 𝔽 n).app H.leftOp)
        naturality := (rankProfiniteCoPresheafCoreflectionIota 𝔽 n).naturality } := rfl

/-- Component of `rankProfiniteCoPresheafCoreflectionIota 𝔽 n` at a profinite copresheaf
`H`. -/
@[simp, grind =]
lemma rankProfiniteCoPresheafCoreflectionIota_app (n : ℕ∞)
    (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :
    (rankProfiniteCoPresheafCoreflectionIota 𝔽 n).app H =
      NatTrans.rightOp ((rankProfinitePresheafQuotientPi 𝔽 n).app H.leftOp) := rfl

private lemma mono_rightOp_of_epi {K₁ K₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (θ : K₁ ⟶ K₂) [Epi θ] : Mono (NatTrans.rightOp θ) := by
  rw [NatTrans.mono_iff_mono_app]
  intro V
  have : Epi (θ.app (op V)) := (NatTrans.epi_iff_epi_app θ).mp inferInstance (op V)
  change Mono (θ.app (op V)).op
  infer_instance

/-- Each component `(rankProfiniteCoPresheafCoreflectionIota 𝔽 n).app H` is a monomorphism in
`FGModuleCat 𝔽 ⥤ Profiniteᵒᵖ`. -/
instance instMonoRankProfiniteCoPresheafCoreflectionIotaApp (n : ℕ∞)
    (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :
    Mono ((rankProfiniteCoPresheafCoreflectionIota 𝔽 n).app H) :=
  mono_rightOp_of_epi 𝔽 ((rankProfinitePresheafQuotientPi 𝔽 n).app H.leftOp)

/-- At $n = \top$, `rankProfiniteCoPresheafCoreflectionIota 𝔽 ⊤` is a natural isomorphism. -/
instance instIsIsoRankProfiniteCoPresheafCoreflectionIotaTop :
    IsIso (rankProfiniteCoPresheafCoreflectionIota.{w} 𝔽 ⊤) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _
    (rankProfiniteCoPresheafCoreflectionIota 𝔽 ⊤) fun H ↦
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun V ↦ by
      have : IsIso (((rankProfinitePresheafQuotientPi 𝔽 ⊤).app H.leftOp).app (op V)) :=
        inferInstance
      exact inferInstanceAs
        (IsIso (((rankProfinitePresheafQuotientPi 𝔽 ⊤).app H.leftOp).app (op V)).op)

/-- At $n = \top$, $\alpha\langle \top\rangle^{\mathrm{prof}} \cong \mathrm{Id}$ via
`rankProfiniteCoPresheafCoreflectionIota 𝔽 ⊤`. -/
noncomputable def rankProfiniteCoPresheafCoreflectionTopIso :
    (rankProfiniteCoPresheafCoreflection 𝔽 ⊤ :
      (FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) ⥤ _) ≅ 𝟭 _ :=
  asIso (rankProfiniteCoPresheafCoreflectionIota 𝔽 ⊤)

/-- Definitional unfolding of `rankProfiniteCoPresheafCoreflectionTopIso`. -/
lemma rankProfiniteCoPresheafCoreflectionTopIso_def :
    rankProfiniteCoPresheafCoreflectionTopIso.{w} 𝔽 =
      asIso (rankProfiniteCoPresheafCoreflectionIota.{w} 𝔽 ⊤) := rfl

/-- Forward morphism of `rankProfiniteCoPresheafCoreflectionTopIso 𝔽`. -/
@[simp, grind =]
lemma rankProfiniteCoPresheafCoreflectionTopIso_hom :
    (rankProfiniteCoPresheafCoreflectionTopIso.{w} 𝔽).hom =
      rankProfiniteCoPresheafCoreflectionIota.{w} 𝔽 ⊤ := rfl

/-- Monomorphic filtration transition
$\alpha\langle n_1\rangle^{\mathrm{prof}} \Rightarrow \alpha\langle n_2\rangle^{\mathrm{prof}}$
for $n_1 \le n_2$ in $\mathbb{N}_\infty$. -/
def rankProfiniteCoPresheafCoreflectionTransition {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    (rankProfiniteCoPresheafCoreflection 𝔽 n₁ :
      (FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) ⥤ _) ⟶
      rankProfiniteCoPresheafCoreflection 𝔽 n₂ where
  app H := NatTrans.rightOp ((rankProfinitePresheafQuotientTransition 𝔽 h).app H.leftOp)
  naturality {_ _} η := by
    refine NatTrans.ext (funext fun V ↦ ?_)
    exact congrArg Quiver.Hom.op (NatTrans.congr_app
      ((rankProfinitePresheafQuotientTransition 𝔽 h).naturality (NatTrans.leftOp η)) (op V)).symm

/-- Definitional unfolding of `rankProfiniteCoPresheafCoreflectionTransition`. -/
lemma rankProfiniteCoPresheafCoreflectionTransition_def {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    rankProfiniteCoPresheafCoreflectionTransition.{w} 𝔽 h =
      { app := fun H ↦
          NatTrans.rightOp ((rankProfinitePresheafQuotientTransition 𝔽 h).app H.leftOp)
        naturality := (rankProfiniteCoPresheafCoreflectionTransition 𝔽 h).naturality } := rfl

/-- Component of `rankProfiniteCoPresheafCoreflectionTransition 𝔽 h` at `H`. -/
@[simp, grind =]
lemma rankProfiniteCoPresheafCoreflectionTransition_app {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂)
    (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :
    (rankProfiniteCoPresheafCoreflectionTransition 𝔽 h).app H =
      NatTrans.rightOp ((rankProfinitePresheafQuotientTransition 𝔽 h).app H.leftOp) := rfl

/-- Compatibility of `rankProfiniteCoPresheafCoreflectionTransition` with
`rankProfiniteCoPresheafCoreflectionIota`. -/
@[reassoc (attr := simp)]
theorem rankProfiniteCoPresheafCoreflectionTransition_comp_iota {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    rankProfiniteCoPresheafCoreflectionTransition.{w} 𝔽 h ≫
      rankProfiniteCoPresheafCoreflectionIota.{w} 𝔽 n₂ =
      rankProfiniteCoPresheafCoreflectionIota.{w} 𝔽 n₁ := by
  refine NatTrans.ext (funext fun H ↦ NatTrans.ext (funext fun V ↦ ?_))
  exact congrArg Quiver.Hom.op (NatTrans.congr_app
    (NatTrans.congr_app (rankProfinitePresheafQuotientPi_comp_transition 𝔽 h) H.leftOp) (op V))

/-- Every transition `(rankProfiniteCoPresheafCoreflectionTransition 𝔽 h).app H` is a
monomorphism in `FGModuleCat 𝔽 ⥤ Profiniteᵒᵖ`. -/
instance instMonoRankProfiniteCoPresheafCoreflectionTransitionApp {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂)
    (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :
    Mono ((rankProfiniteCoPresheafCoreflectionTransition 𝔽 h).app H) :=
  mono_rightOp_of_epi 𝔽 ((rankProfinitePresheafQuotientTransition 𝔽 h).app H.leftOp)

/-- `rankProfiniteCoPresheafCoreflection 𝔽 n` preserves monomorphisms in
`FGModuleCat 𝔽 ⥤ Profiniteᵒᵖ`. -/
instance instPreservesMonomorphismsRankProfiniteCoPresheafCoreflection (n : ℕ∞) :
    (rankProfiniteCoPresheafCoreflection 𝔽 n :
      (FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) ⥤ _).PreservesMonomorphisms where
  preserves {H₁ H₂} η hη := by
    have hepi_left : Epi (NatTrans.leftOp η) := by
      rw [NatTrans.epi_iff_epi_app]
      intro X
      have : Mono (η.app (unop X)) := (NatTrans.mono_iff_mono_app η).mp hη (unop X)
      exact unop_epi_of_mono (η.app (unop X))
    exact mono_rightOp_of_epi 𝔽 ((rankProfinitePresheafQuotient 𝔽 n).map (NatTrans.leftOp η))

end DualCoPresheafRankCoreflection

section FiniteFieldRepresentables

open Opposite

universe u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- Canonical natural isomorphism
$h_W^{\mathrm{prof}} \xrightarrow{\sim} \beta\langle n\rangle h_W^{\mathrm{prof}}$ for
$W \in \mathrm{FGModuleCat}\,\mathbb{F}$ whenever $1 \le n$ or $W$ is a subsingleton. -/
noncomputable def rankProfinitePresheafQuotientRepresentableIso (W : FGModuleCat.{u} 𝔽)
    {n : ℕ∞} (hn : 1 ≤ n ∨ Subsingleton W.obj) :
    fgModuleRepresentableProfinitePresheaf 𝔽 W ≅
      (rankProfinitePresheafQuotient 𝔽 n).obj (fgModuleRepresentableProfinitePresheaf 𝔽 W) :=
  have : IsIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
      (fgModuleRepresentableProfinitePresheaf 𝔽 W)) :=
    isIso_rankProfinitePresheafQuotientPi_representable 𝔽 W hn
  asIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
    (fgModuleRepresentableProfinitePresheaf 𝔽 W))

/-- Definitional unfolding of `rankProfinitePresheafQuotientRepresentableIso`. -/
lemma rankProfinitePresheafQuotientRepresentableIso_def (W : FGModuleCat.{u} 𝔽)
    {n : ℕ∞} (hn : 1 ≤ n ∨ Subsingleton W.obj) :
    rankProfinitePresheafQuotientRepresentableIso 𝔽 W hn =
      @asIso _ _ _ _ ((rankProfinitePresheafQuotientPi 𝔽 n).app
        (fgModuleRepresentableProfinitePresheaf 𝔽 W))
        (isIso_rankProfinitePresheafQuotientPi_representable 𝔽 W hn) := rfl

/-- Forward morphism of `rankProfinitePresheafQuotientRepresentableIso 𝔽 W hn`. -/
@[simp, grind =]
lemma rankProfinitePresheafQuotientRepresentableIso_hom (W : FGModuleCat.{u} 𝔽)
    {n : ℕ∞} (hn : 1 ≤ n ∨ Subsingleton W.obj) :
    (rankProfinitePresheafQuotientRepresentableIso 𝔽 W hn).hom =
      (rankProfinitePresheafQuotientPi 𝔽 n).app
        (fgModuleRepresentableProfinitePresheaf 𝔽 W) := rfl

/-- Sharp characterization of when $\pi\langle n\rangle$ is an isomorphism on the representable
profinite presheaf $\mathrm{Hom}(-, W)$: `CategoryTheory.IsIso` holds if and only if $1 \le n$
or $W$ is a subsingleton. -/
theorem isIso_rankProfinitePresheafQuotientPi_representable_iff (W : FGModuleCat.{u} 𝔽)
    (n : ℕ∞) :
    IsIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
      (fgModuleRepresentableProfinitePresheaf 𝔽 W)) ↔
      1 ≤ n ∨ Subsingleton W.obj := by
  refine ⟨fun hIso ↦ ?_, isIso_rankProfinitePresheafQuotientPi_representable 𝔽 W⟩
  by_cases hsub : Subsingleton W.obj
  · exact Or.inr hsub
  · rcases n with _ | (_ | k)
    · exact Or.inl le_top
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      exact ((isEmpty_iso_rankProfinitePresheafQuotient_zero_representable 𝔽 W).false
        (@asIso _ _ _ _ ((rankProfinitePresheafQuotientPi 𝔽 0).app
          (fgModuleRepresentableProfinitePresheaf 𝔽 W)) hIso).symm).elim
    · exact Or.inl (Nat.cast_le.mpr (Nat.succ_pos k))

/-- Sharp characterization of when $\beta\langle n\rangle \mathrm{Hom}(-, W)$ is isomorphic to
$\mathrm{Hom}(-, W)$ in `(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`: an isomorphism exists if and only if
$1 \le n$ or $W$ is a subsingleton. -/
theorem nonempty_iso_rankProfinitePresheafQuotient_representable_iff (W : FGModuleCat.{u} 𝔽)
    (n : ℕ∞) :
    Nonempty (((rankProfinitePresheafQuotient 𝔽 n).obj
      (fgModuleRepresentableProfinitePresheaf 𝔽 W)) ≅
      fgModuleRepresentableProfinitePresheaf 𝔽 W) ↔
      1 ≤ n ∨ Subsingleton W.obj := by
  refine ⟨fun ⟨e⟩ ↦ ?_,
    fun hn ↦ ⟨(rankProfinitePresheafQuotientRepresentableIso 𝔽 W hn).symm⟩⟩
  by_cases hsub : Subsingleton W.obj
  · exact Or.inr hsub
  · rcases n with _ | (_ | m)
    · exact Or.inl le_top
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      exact ((isEmpty_iso_rankProfinitePresheafQuotient_zero_representable 𝔽 W).false e).elim
    · exact Or.inl (Nat.cast_le.mpr (Nat.succ_pos m))

/-- Three-way equivalence (`List.TFAE`) for representable profinite presheaves under
$\beta\langle n\rangle$ over a finite field $\mathbb{F}$. -/
theorem rankProfinitePresheafQuotient_representable_tfae (W : FGModuleCat.{u} 𝔽) (n : ℕ∞) :
    List.TFAE [IsIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
        (fgModuleRepresentableProfinitePresheaf 𝔽 W)),
      Nonempty (((rankProfinitePresheafQuotient 𝔽 n).obj
        (fgModuleRepresentableProfinitePresheaf 𝔽 W)) ≅
        fgModuleRepresentableProfinitePresheaf 𝔽 W),
      1 ≤ n ∨ Subsingleton W.obj] := by
  tfae_have 1 ↔ 3 := isIso_rankProfinitePresheafQuotientPi_representable_iff 𝔽 W n
  tfae_have 2 ↔ 3 := nonempty_iso_rankProfinitePresheafQuotient_representable_iff 𝔽 W n
  tfae_finish

/-- Whenever $1 \le n_1$ (or $W$ is a subsingleton) and $n_1 \le n_2$, the transition morphism
$\beta\langle n_2\rangle \mathrm{Hom}(-, W) \to \beta\langle n_1\rangle \mathrm{Hom}(-, W)$ is an
isomorphism. -/
theorem isIso_rankProfinitePresheafQuotientTransition_representable (W : FGModuleCat.{u} 𝔽)
    {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) (hn₁ : 1 ≤ n₁ ∨ Subsingleton W.obj) :
    IsIso ((rankProfinitePresheafQuotientTransition 𝔽 h).app
      (fgModuleRepresentableProfinitePresheaf 𝔽 W)) := by
  have hn₂ : 1 ≤ n₂ ∨ Subsingleton W.obj := hn₁.imp (fun h1 ↦ h1.trans h) id
  have := isIso_rankProfinitePresheafQuotientPi_representable 𝔽 W hn₁
  have := isIso_rankProfinitePresheafQuotientPi_representable 𝔽 W hn₂
  have hcomp := NatTrans.congr_app (rankProfinitePresheafQuotientPi_comp_transition 𝔽 h)
    (fgModuleRepresentableProfinitePresheaf 𝔽 W)
  exact IsIso.of_isIso_fac_left hcomp

end FiniteFieldRepresentables

end CategoryTheory
