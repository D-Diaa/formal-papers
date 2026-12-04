module

public import PaperLib.CategoryTheory.Functor.BoundedRankAction
public import PaperLib.CategoryTheory.Functor.DiscreteProfinite
public import PaperLib.CategoryTheory.Functor.SubcategoryProfiniteQuotient

/-!
# Bounded-Rank Filtration on Profinite Presheaves

Building on `PaperLib.CategoryTheory.Functor.BoundedRankAction`,
`PaperLib.CategoryTheory.Functor.DiscreteProfinite`, and
`PaperLib.CategoryTheory.Functor.SubcategoryProfiniteQuotient`, this module develops the
bounded-rank profinite presheaf quotient filtration $\beta\langle n\rangle$ ($n \in
\mathbb{N}_\infty$) on `(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite` and its bounded-domain counterpart
$\beta_d\langle n\rangle$ on `((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite` over a field
$\mathbb{F}$. We characterize the $\mathcal{D}_{\le d}$-detected equivalence relation by pullbacks
along linear maps from the single coordinate model $\mathbb{F}^d$, construct the top isomorphism
$\mathrm{Id} \cong \beta\langle \top\rangle$ and the surjective transition morphisms
$\beta\langle n_2\rangle \twoheadrightarrow \beta\langle n_1\rangle$ (in particular
$\beta\langle n + 1\rangle \twoheadrightarrow \beta\langle n\rangle$), and determine the behavior of
$\beta\langle n\rangle$ on representable profinite presheaves $\mathrm{Hom}(-, W)$ over a finite
field $\mathbb{F}$ for $n \ge 1$ versus $n = 0$.

## Main declarations

- `CategoryTheory.rankProfinitePresheafQuotient`,
  `CategoryTheory.rankProfinitePresheafQuotientPi`:
  rank-$\le n$ profinite presheaf quotient endofunctor $\beta\langle n\rangle$ and canonical
  objectwise-surjective natural transformation $\pi\langle n\rangle : \mathrm{Id} \Rightarrow
  \beta\langle n\rangle$.
- `CategoryTheory.boundedRankSubcatProp`,
  `CategoryTheory.boundedRankProfinitePresheafQuotient`,
  `CategoryTheory.boundedRankProfinitePresheafQuotientPi`:
  restricted rank-$\le n$ object property and quotient endofunctor $\beta_d\langle n\rangle$ on
  `((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite`, with `[Nontrivial]` witnesses on
  $\mathbb{F}^{d + 1}$.
- `CategoryTheory.rankProfiniteSetoid_iff_forall_fgModuleFin`,
  `CategoryTheory.rankProfinitePresheafQuotientTopIso`,
  `CategoryTheory.rankProfinitePresheafQuotientTransition`,
  `CategoryTheory.rankProfinitePresheafQuotientSuccTo`:
  coordinate-probe criterion at $\mathbb{F}^d$, top isomorphism at $\top$, and unique epimorphic
  filtration transitions.
- `CategoryTheory.isSubcategoryProfiniteSeparated_representable`,
  `CategoryTheory.isIso_rankProfinitePresheafQuotientPi_representable`,
  `CategoryTheory.uniqueRankProfinitePresheafQuotientZeroRepresentable`,
  `CategoryTheory.isEmpty_iso_rankProfinitePresheafQuotient_zero_representable`:
  constant rank filtration on representable profinite presheaves for $n \ge 1$ (or subsingleton $W$)
  and singleton collapse at $n = 0$.
-/

@[expose] public section

namespace CategoryTheory

section RankProfinitePresheafFiltration

open CompHausLike Limits Opposite

/- Universe `w` parameterizes profinite spaces independently of the field universe `u`. -/
universe w u

variable (𝔽 : Type u) [Field 𝔽]

/-- Rank-$\le n$ profinite presheaf quotient endofunctor $\beta\langle n\rangle$ on
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite` for $n \in \mathbb{N}_\infty$. -/
@[implicit_reducible]
def rankProfinitePresheafQuotient (n : ℕ∞) :
    ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :=
  subcategoryProfinitePresheafQuotient (fgModuleRankLETop 𝔽 n)

/-- Definitional unfolding of `rankProfinitePresheafQuotient`. -/
lemma rankProfinitePresheafQuotient_def (n : ℕ∞) :
    (rankProfinitePresheafQuotient 𝔽 n :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})) =
      subcategoryProfinitePresheafQuotient (fgModuleRankLETop 𝔽 n) := rfl

/-- Canonical objectwise-surjective natural transformation
$\pi\langle n\rangle : \mathrm{Id} \Rightarrow \beta\langle n\rangle$ on
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
@[implicit_reducible]
def rankProfinitePresheafQuotientPi (n : ℕ∞) :
    𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⟶ rankProfinitePresheafQuotient 𝔽 n :=
  toSubcategoryProfinitePresheafQuotient (fgModuleRankLETop 𝔽 n)

/-- Definitional unfolding of `rankProfinitePresheafQuotientPi`. -/
lemma rankProfinitePresheafQuotientPi_def (n : ℕ∞) :
    (rankProfinitePresheafQuotientPi 𝔽 n :
      𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⟶ rankProfinitePresheafQuotient 𝔽 n) =
      toSubcategoryProfinitePresheafQuotient (fgModuleRankLETop 𝔽 n) := rfl

/-- Functorial action of `(rankProfinitePresheafQuotient 𝔽 n).obj G` on a quotient class
`[x]`. -/
@[simp, grind =]
lemma rankProfinitePresheafQuotient_obj_map_mk (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) {X X' : (FGModuleCat.{u} 𝔽)ᵒᵖ}
    (f : X ⟶ X') (x : G.obj X) :
    ((rankProfinitePresheafQuotient 𝔽 n).obj G).map f
      (Quotient.mk (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 n) G (unop X)) x) =
      Quotient.mk (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 n) G (unop X'))
        (G.map f x) :=
  subcategoryProfinitePresheafQuotient_obj_map_mk (fgModuleRankLETop 𝔽 n) G f x

/-- Componentwise action of `(rankProfinitePresheafQuotient 𝔽 n).map η` on a quotient class
`[x]`. -/
@[simp, grind =]
lemma rankProfinitePresheafQuotient_map_app_mk (n : ℕ∞)
    {G₁ G₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}} (η : G₁ ⟶ G₂)
    (X : (FGModuleCat.{u} 𝔽)ᵒᵖ) (x : G₁.obj X) :
    (((rankProfinitePresheafQuotient 𝔽 n).map η).app X)
      (Quotient.mk (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 n) G₁ (unop X)) x) =
      Quotient.mk (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 n) G₂ (unop X))
        (η.app X x) :=
  subcategoryProfinitePresheafQuotient_map_app_mk (fgModuleRankLETop 𝔽 n) η X x

/-- Pointwise action of `(rankProfinitePresheafQuotientPi 𝔽 n).app G` on sections. -/
@[grind =]
lemma rankProfinitePresheafQuotientPi_app_app_apply (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) (X : (FGModuleCat.{u} 𝔽)ᵒᵖ) (x : G.obj X) :
    (((rankProfinitePresheafQuotientPi 𝔽 n).app G).app X) x =
      Quotient.mk (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 n) G (unop X)) x :=
  toSubcategoryProfinitePresheafQuotient_app_app_apply (fgModuleRankLETop 𝔽 n) G X x

/-- At every object `X`, `((rankProfinitePresheafQuotientPi 𝔽 n).app G).app X` is surjective. -/
lemma surjective_rankProfinitePresheafQuotientPi_app_app (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) (X : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    Function.Surjective (((rankProfinitePresheafQuotientPi 𝔽 n).app G).app X) :=
  surjective_toSubcategoryProfinitePresheafQuotient_app_app (fgModuleRankLETop 𝔽 n) G X

/-- On any object `Y` of dimension at most `n`, the canonical projection
`(rankProfinitePresheafQuotientPi 𝔽 n).app G` is bijective at `op Y`. -/
lemma bijective_rankProfinitePresheafQuotientPi_app_app_of_le {n : ℕ∞}
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) {Y : FGModuleCat.{u} 𝔽}
    (hY : fgModuleRankLETop 𝔽 n Y) :
    Function.Bijective (((rankProfinitePresheafQuotientPi 𝔽 n).app G).app (op Y)) :=
  bijective_toSubcategoryProfinitePresheafQuotient_app_app_of_prop G hY

/-- On any object `Y` of dimension at most `n`, the canonical projection
`(rankProfinitePresheafQuotientPi 𝔽 n).app G` is an isomorphism at `op Y`. -/
lemma isIso_rankProfinitePresheafQuotientPi_app_app_of_le {n : ℕ∞}
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) {Y : FGModuleCat.{u} 𝔽}
    (hY : fgModuleRankLETop 𝔽 n Y) :
    IsIso (((rankProfinitePresheafQuotientPi 𝔽 n).app G).app (op Y)) :=
  isIso_toSubcategoryProfinitePresheafQuotient_app_app_of_prop G hY

/-- `G` is `fgModuleRankLETop 𝔽 n`-separated if and only if
`(rankProfinitePresheafQuotientPi 𝔽 n).app G` is a natural isomorphism. -/
lemma isSubcategoryProfiniteSeparated_fgModuleRankLETop_iff_isIso_pi (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    IsSubcategoryProfiniteSeparated (fgModuleRankLETop 𝔽 n) G ↔
      IsIso ((rankProfinitePresheafQuotientPi 𝔽 n).app G) :=
  isSubcategoryProfiniteSeparated_iff_isIso_toApp (fgModuleRankLETop 𝔽 n) G

/-- Every rank-quotient presheaf `(rankProfinitePresheafQuotient 𝔽 n).obj G` is
`fgModuleRankLETop 𝔽 n`-separated. -/
lemma isSubcategoryProfiniteSeparated_rankProfinitePresheafQuotient_obj (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    IsSubcategoryProfiniteSeparated (fgModuleRankLETop 𝔽 n)
      ((rankProfinitePresheafQuotient 𝔽 n).obj G) :=
  isSubcategoryProfiniteSeparated_quotient_obj (fgModuleRankLETop 𝔽 n) G

/-- `rankProfinitePresheafQuotientPi 𝔽 n` is componentwise an epimorphism in
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
instance instEpiRankProfinitePresheafQuotientPiApp (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    Epi ((rankProfinitePresheafQuotientPi 𝔽 n).app G) :=
  epi_toSubcategoryProfinitePresheafQuotient_app (fgModuleRankLETop 𝔽 n) G

/-- `rankProfinitePresheafQuotientPi 𝔽 n` is an epimorphism of endofunctors. -/
instance instEpiRankProfinitePresheafQuotientPi (n : ℕ∞) :
    Epi (rankProfinitePresheafQuotientPi 𝔽 n :
      𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⟶ _) :=
  instEpiToSubcategoryProfinitePresheafQuotient (fgModuleRankLETop 𝔽 n)

/-- `rankProfinitePresheafQuotient 𝔽 n` preserves epimorphisms in
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
instance instPreservesEpimorphismsRankProfinitePresheafQuotient (n : ℕ∞) :
    (rankProfinitePresheafQuotient 𝔽 n :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _).PreservesEpimorphisms :=
  instPreservesEpimorphismsSubcategoryProfinitePresheafQuotient (fgModuleRankLETop 𝔽 n)

/-- `rankProfinitePresheafQuotient 𝔽 n` preserves monomorphisms in
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
instance instPreservesMonomorphismsRankProfinitePresheafQuotient (n : ℕ∞) :
    (rankProfinitePresheafQuotient 𝔽 n :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _).PreservesMonomorphisms :=
  instPreservesMonomorphismsSubcategoryProfinitePresheafQuotient (fgModuleRankLETop 𝔽 n)

/-- `rankProfinitePresheafQuotient 𝔽 n` preserves finite products in
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
instance instPreservesFiniteProductsRankProfinitePresheafQuotient (n : ℕ∞) :
    PreservesFiniteProducts (rankProfinitePresheafQuotient 𝔽 n :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) :=
  instPreservesFiniteProductsSubcategoryProfinitePresheafQuotient (fgModuleRankLETop 𝔽 n)

/-- Monomorphism detection for `rankProfinitePresheafQuotient 𝔽 n`:
`(rankProfinitePresheafQuotient 𝔽 n).map ν` is a monomorphism if and only if `ν.app (op Y)` is
injective for every object `Y` of dimension at most $n$. -/
theorem mono_rankProfinitePresheafQuotient_map_iff (n : ℕ∞)
    {G₁ G₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}} (ν : G₁ ⟶ G₂) :
    Mono ((rankProfinitePresheafQuotient 𝔽 n).map ν) ↔
      ∀ ⦃Y : FGModuleCat.{u} 𝔽⦄, fgModuleRankLETop 𝔽 n Y →
        Function.Injective (ν.app (op Y)) :=
  mono_subcategoryProfinitePresheafQuotient_map_iff (fgModuleRankLETop 𝔽 n) ν

/-- Bounded-domain rank-$\le n$ object property on `(fgModuleRankLE 𝔽 d).FullSubcategory`. -/
def boundedRankSubcatProp (d : ℕ) (n : ℕ∞) :
    ObjectProperty (fgModuleRankLE 𝔽 d).FullSubcategory :=
  fun U ↦ fgModuleRankLETop 𝔽 n U.obj

/-- Definitional unfolding of `boundedRankSubcatProp`. -/
lemma boundedRankSubcatProp_def (d : ℕ) (n : ℕ∞) :
    boundedRankSubcatProp 𝔽 d n = fun U ↦ fgModuleRankLETop 𝔽 n U.obj := rfl

/-- Membership equivalence for `boundedRankSubcatProp 𝔽 d n`. -/
@[simp, grind =]
lemma boundedRankSubcatProp_iff (d : ℕ) (n : ℕ∞)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankSubcatProp 𝔽 d n U ↔ (Module.finrank 𝔽 U.obj.obj : ℕ∞) ≤ n := Iff.rfl

/-- Monotonicity of `boundedRankSubcatProp 𝔽 d` in the rank bound `n`. -/
lemma boundedRankSubcatProp_le_of_le (d : ℕ) {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    boundedRankSubcatProp 𝔽 d n₁ ≤ boundedRankSubcatProp 𝔽 d n₂ :=
  fun _ hU ↦ fgModuleRankLETop_le_of_le 𝔽 h _ hU

/-- Positive `[Nontrivial]` witness for `boundedRankSubcatProp` on $\mathbb{F}^{d + 1}$. -/
theorem boundedRankSubcatProp_fgModuleFinRankObj_succ (d : ℕ) :
    boundedRankSubcatProp 𝔽 (d + 1) ((d + 1 : ℕ) : ℕ∞) (fgModuleFinRankObj 𝔽 (d + 1)) := by
  rw [boundedRankSubcatProp_iff, fgModuleFinRankObj_obj, finrank_fgModuleFin]

/-- Negative `[Nontrivial]` witness: $\mathbb{F}^{d + 1}$ in
`(fgModuleRankLE 𝔽 (d + 1)).FullSubcategory` does not satisfy
`boundedRankSubcatProp 𝔽 (d + 1) (d : ℕ∞)`. -/
theorem not_boundedRankSubcatProp_fgModuleFinRankObj_succ (d : ℕ) :
    ¬ boundedRankSubcatProp 𝔽 (d + 1) (d : ℕ∞) (fgModuleFinRankObj 𝔽 (d + 1)) := by
  rw [boundedRankSubcatProp_iff, fgModuleFinRankObj_obj, finrank_fgModuleFin, Nat.cast_le]
  omega

/-- Rank-$\le n$ profinite presheaf quotient endofunctor $\beta_d\langle n\rangle$ on
`((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite`. -/
@[implicit_reducible]
def boundedRankProfinitePresheafQuotient (d : ℕ) (n : ℕ∞) :
    (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ⥤
      (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) :=
  subcategoryProfinitePresheafQuotient (boundedRankSubcatProp 𝔽 d n)

/-- Definitional unfolding of `boundedRankProfinitePresheafQuotient`. -/
lemma boundedRankProfinitePresheafQuotient_def (d : ℕ) (n : ℕ∞) :
    (boundedRankProfinitePresheafQuotient 𝔽 d n :
      (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) =
      subcategoryProfinitePresheafQuotient (boundedRankSubcatProp 𝔽 d n) := rfl

/-- Functorial action of `(boundedRankProfinitePresheafQuotient 𝔽 d n).obj S` on a quotient
class `[x]`. -/
@[simp, grind =]
lemma boundedRankProfinitePresheafQuotient_obj_map_mk (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    {X X' : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ} (f : X ⟶ X') (x : S.obj X) :
    ((boundedRankProfinitePresheafQuotient 𝔽 d n).obj S).map f
      (Quotient.mk
        (subcategoryProfiniteDetectSetoid (boundedRankSubcatProp 𝔽 d n) S (unop X)) x) =
      Quotient.mk (subcategoryProfiniteDetectSetoid (boundedRankSubcatProp 𝔽 d n) S (unop X'))
        (S.map f x) :=
  subcategoryProfinitePresheafQuotient_obj_map_mk (boundedRankSubcatProp 𝔽 d n) S f x

/-- Componentwise action of `(boundedRankProfinitePresheafQuotient 𝔽 d n).map η` on a quotient
class `[x]`. -/
@[simp, grind =]
lemma boundedRankProfinitePresheafQuotient_map_app_mk (d : ℕ) (n : ℕ∞)
    {S₁ S₂ : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}} (η : S₁ ⟶ S₂)
    (X : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) (x : S₁.obj X) :
    (((boundedRankProfinitePresheafQuotient 𝔽 d n).map η).app X)
      (Quotient.mk
        (subcategoryProfiniteDetectSetoid (boundedRankSubcatProp 𝔽 d n) S₁ (unop X)) x) =
      Quotient.mk (subcategoryProfiniteDetectSetoid (boundedRankSubcatProp 𝔽 d n) S₂ (unop X))
        (η.app X x) :=
  subcategoryProfinitePresheafQuotient_map_app_mk (boundedRankSubcatProp 𝔽 d n) η X x

/-- Canonical quotient natural transformation
$\pi_d\langle n\rangle : \mathrm{Id} \Rightarrow \beta_d\langle n\rangle$ on
`((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite`. -/
@[implicit_reducible]
def boundedRankProfinitePresheafQuotientPi (d : ℕ) (n : ℕ∞) :
    𝟭 (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ⟶
      boundedRankProfinitePresheafQuotient 𝔽 d n :=
  toSubcategoryProfinitePresheafQuotient (boundedRankSubcatProp 𝔽 d n)

/-- Definitional unfolding of `boundedRankProfinitePresheafQuotientPi`. -/
lemma boundedRankProfinitePresheafQuotientPi_def (d : ℕ) (n : ℕ∞) :
    (boundedRankProfinitePresheafQuotientPi 𝔽 d n :
      𝟭 (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ⟶ _) =
      toSubcategoryProfinitePresheafQuotient (boundedRankSubcatProp 𝔽 d n) := rfl

/-- Pointwise action of `(boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S` on sections. -/
@[grind =]
lemma boundedRankProfinitePresheafQuotientPi_app_app_apply (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (X : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) (x : S.obj X) :
    (((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S).app X) x =
      Quotient.mk
        (subcategoryProfiniteDetectSetoid (boundedRankSubcatProp 𝔽 d n) S (unop X)) x :=
  toSubcategoryProfinitePresheafQuotient_app_app_apply (boundedRankSubcatProp 𝔽 d n) S X x

/-- At every object `X`, `((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S).app X` is
surjective. -/
lemma surjective_boundedRankProfinitePresheafQuotientPi_app_app (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (X : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    Function.Surjective (((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S).app X) :=
  surjective_toSubcategoryProfinitePresheafQuotient_app_app (boundedRankSubcatProp 𝔽 d n) S X

/-- On any bounded-rank object `U` satisfying `boundedRankSubcatProp 𝔽 d n`, the projection
`(boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S` is bijective at `op U`. -/
lemma bijective_boundedRankProfinitePresheafQuotientPi_app_app_of_le {d : ℕ} {n : ℕ∞}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    {U : (fgModuleRankLE 𝔽 d).FullSubcategory} (hU : boundedRankSubcatProp 𝔽 d n U) :
    Function.Bijective (((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S).app (op U)) :=
  bijective_toSubcategoryProfinitePresheafQuotient_app_app_of_prop S hU

/-- `S` is `boundedRankSubcatProp 𝔽 d n`-separated if and only if
`(boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S` is a natural isomorphism. -/
lemma isSubcategoryProfiniteSeparated_boundedRankSubcatProp_iff_isIso_pi (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) :
    IsSubcategoryProfiniteSeparated (boundedRankSubcatProp 𝔽 d n) S ↔
      IsIso ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S) :=
  isSubcategoryProfiniteSeparated_iff_isIso_toApp (boundedRankSubcatProp 𝔽 d n) S

/-- Every bounded-domain quotient `(boundedRankProfinitePresheafQuotient 𝔽 d n).obj S` is
`boundedRankSubcatProp 𝔽 d n`-separated. -/
lemma isSubcategoryProfiniteSeparated_boundedRankProfinitePresheafQuotient_obj (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) :
    IsSubcategoryProfiniteSeparated (boundedRankSubcatProp 𝔽 d n)
      ((boundedRankProfinitePresheafQuotient 𝔽 d n).obj S) :=
  isSubcategoryProfiniteSeparated_quotient_obj (boundedRankSubcatProp 𝔽 d n) S

/-- `boundedRankProfinitePresheafQuotientPi 𝔽 d n` is componentwise an epimorphism. -/
instance instEpiBoundedRankProfinitePresheafQuotientPiApp (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) :
    Epi ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S) :=
  epi_toSubcategoryProfinitePresheafQuotient_app (boundedRankSubcatProp 𝔽 d n) S

/-- `boundedRankProfinitePresheafQuotientPi 𝔽 d n` is an epimorphism of endofunctors. -/
instance instEpiBoundedRankProfinitePresheafQuotientPi (d : ℕ) (n : ℕ∞) :
    Epi (boundedRankProfinitePresheafQuotientPi 𝔽 d n :
      𝟭 (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ⟶ _) :=
  instEpiToSubcategoryProfinitePresheafQuotient (boundedRankSubcatProp 𝔽 d n)

/-- `boundedRankProfinitePresheafQuotient 𝔽 d n` preserves epimorphisms. -/
instance instPreservesEpimorphismsBoundedRankProfinitePresheafQuotient (d : ℕ) (n : ℕ∞) :
    (boundedRankProfinitePresheafQuotient 𝔽 d n :
      (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ⥤ _).PreservesEpimorphisms :=
  instPreservesEpimorphismsSubcategoryProfinitePresheafQuotient (boundedRankSubcatProp 𝔽 d n)

/-- `boundedRankProfinitePresheafQuotient 𝔽 d n` preserves monomorphisms. -/
instance instPreservesMonomorphismsBoundedRankProfinitePresheafQuotient (d : ℕ) (n : ℕ∞) :
    (boundedRankProfinitePresheafQuotient 𝔽 d n :
      (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ⥤ _).PreservesMonomorphisms :=
  instPreservesMonomorphismsSubcategoryProfinitePresheafQuotient (boundedRankSubcatProp 𝔽 d n)

end RankProfinitePresheafFiltration

section RankFiltrationTower

open CompHausLike Limits Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽]

/-- Sections $x, y \in G(V)$ are related by the $\mathcal{D}_{\le d}$-detected setoid if and only if
they have equal pullbacks along every linear map $\mathbb{F}^d \to V$. -/
theorem rankProfiniteSetoid_iff_forall_fgModuleFin (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) (V : FGModuleCat.{u} 𝔽)
    (x y : G.obj (op V)) :
    (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 (d : ℕ∞)) G V).r x y ↔
      ∀ u : fgModuleFin 𝔽 d ⟶ V, G.map u.op x = G.map u.op y := by
  rw [subcategoryProfiniteDetectSetoid_rel_iff]
  refine ⟨fun h u ↦ h (fgModuleRankLETop_fgModuleFin 𝔽 le_rfl) u, fun h U hU w ↦ ?_⟩
  rw [fgModuleRankLETop_coe] at hU
  let ret := fgModuleFinRetract 𝔽 (U := U) hU
  have hfact : w = ret.i ≫ (ret.r ≫ w) := by
    rw [← Category.assoc, ret.retract, Category.id_comp]
  rw [hfact, op_comp, G.map_comp]
  exact congrArg (G.map ret.i.op) (h (ret.r ≫ w))

/-- Quotient classes of $x, y \in G(V)$ in $\beta\langle d\rangle G(V)$ are equal if and only if
$G(u^{\mathrm{op}})(x) = G(u^{\mathrm{op}})(y)$ for every linear map $u : \mathbb{F}^d \to V$. -/
theorem quotient_rankProfiniteSetoid_eq_iff_forall_fgModuleFin (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) (V : FGModuleCat.{u} 𝔽)
    (x y : G.obj (op V)) :
    Quotient.mk (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 (d : ℕ∞)) G V) x =
      Quotient.mk (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 (d : ℕ∞)) G V) y ↔
      ∀ u : fgModuleFin 𝔽 d ⟶ V, G.map u.op x = G.map u.op y :=
  (Quotient.eq (r := subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 (d : ℕ∞)) G V)).trans
    (rankProfiniteSetoid_iff_forall_fgModuleFin 𝔽 d G V x y)

/-- `rankProfinitePresheafQuotientPi 𝔽 ⊤` is a natural isomorphism on
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
instance instIsIsoRankProfinitePresheafQuotientPiTop :
    IsIso (rankProfinitePresheafQuotientPi 𝔽 ⊤ :
      𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⟶ _) := by
  have : ∀ G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w},
      IsIso ((rankProfinitePresheafQuotientPi 𝔽 ⊤).app G) := fun G ↦ by
    rw [← isSubcategoryProfiniteSeparated_fgModuleRankLETop_iff_isIso_pi,
      isSubcategoryProfiniteSeparated_iff]
    intro X x y hxy
    simpa using hxy (by simp) (𝟙 X)
  exact NatIso.isIso_of_isIso_app _

/-- At $n = \top$, $\pi\langle \top\rangle : \mathrm{Id} \xrightarrow{\sim}
\beta\langle \top\rangle$ is a natural isomorphism on `(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
noncomputable def rankProfinitePresheafQuotientTopIso :
    𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ≅ rankProfinitePresheafQuotient 𝔽 ⊤ :=
  asIso (rankProfinitePresheafQuotientPi 𝔽 ⊤)

/-- Definitional unfolding of `rankProfinitePresheafQuotientTopIso`. -/
lemma rankProfinitePresheafQuotientTopIso_def :
    (rankProfinitePresheafQuotientTopIso 𝔽 :
      𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ≅ _) =
      asIso (rankProfinitePresheafQuotientPi 𝔽 ⊤) := rfl

/-- Forward morphism of `rankProfinitePresheafQuotientTopIso 𝔽`. -/
@[simp, grind =]
lemma rankProfinitePresheafQuotientTopIso_hom :
    (rankProfinitePresheafQuotientTopIso 𝔽 :
      𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ≅ _).hom =
      rankProfinitePresheafQuotientPi 𝔽 ⊤ := rfl

/-- Natural transition morphism $\beta\langle n_2\rangle \Rightarrow \beta\langle n_1\rangle$ for
$n_1 \le n_2$ in $\mathbb{N}_\infty$, commuting with the canonical quotient projections. -/
@[implicit_reducible]
def rankProfinitePresheafQuotientTransition {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    (rankProfinitePresheafQuotient 𝔽 n₂ :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶
      rankProfinitePresheafQuotient 𝔽 n₁ :=
  subcategoryProfinitePresheafQuotientOfLE (fgModuleRankLETop_le_of_le 𝔽 h)

/-- Definitional unfolding of `rankProfinitePresheafQuotientTransition`. -/
lemma rankProfinitePresheafQuotientTransition_def {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    (rankProfinitePresheafQuotientTransition 𝔽 h :
      (rankProfinitePresheafQuotient 𝔽 n₂ :
        ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶ _) =
      subcategoryProfinitePresheafQuotientOfLE (fgModuleRankLETop_le_of_le 𝔽 h) := rfl

/-- Pointwise action of `rankProfinitePresheafQuotientTransition 𝔽 h` on a quotient class
`[x]`. -/
@[simp, grind =]
lemma rankProfinitePresheafQuotientTransition_app_app_mk {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) (X : (FGModuleCat.{u} 𝔽)ᵒᵖ) (x : G.obj X) :
    (((rankProfinitePresheafQuotientTransition 𝔽 h).app G).app X)
      (Quotient.mk (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 n₂) G (unop X)) x) =
      Quotient.mk (subcategoryProfiniteDetectSetoid (fgModuleRankLETop 𝔽 n₁) G (unop X)) x :=
  subcategoryProfinitePresheafQuotientOfLE_app_app_mk (fgModuleRankLETop_le_of_le 𝔽 h) G X x

/-- Composing `rankProfinitePresheafQuotientPi 𝔽 n₂` with the transition morphism for
`n₁ ≤ n₂` recovers `rankProfinitePresheafQuotientPi 𝔽 n₁`. -/
@[reassoc (attr := simp)]
lemma rankProfinitePresheafQuotientPi_comp_transition {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    (rankProfinitePresheafQuotientPi 𝔽 n₂ :
      𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⟶ _) ≫
      rankProfinitePresheafQuotientTransition 𝔽 h =
      rankProfinitePresheafQuotientPi 𝔽 n₁ :=
  toSubcategoryProfinitePresheafQuotient_comp_ofLE (fgModuleRankLETop_le_of_le 𝔽 h)

/-- Uniqueness of the transition natural transformation $\beta\langle n_2\rangle \Rightarrow
\beta\langle n_1\rangle$ commuting with $\pi\langle n_2\rangle$ and $\pi\langle n_1\rangle$. -/
theorem rankProfinitePresheafQuotientTransition_unique {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂)
    {θ : (rankProfinitePresheafQuotient 𝔽 n₂ :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶ rankProfinitePresheafQuotient 𝔽 n₁}
    (hθ : rankProfinitePresheafQuotientPi 𝔽 n₂ ≫ θ = rankProfinitePresheafQuotientPi 𝔽 n₁) :
    θ = rankProfinitePresheafQuotientTransition 𝔽 h :=
  (cancel_epi (rankProfinitePresheafQuotientPi 𝔽 n₂)).mp
    (hθ.trans (rankProfinitePresheafQuotientPi_comp_transition 𝔽 h).symm)

/-- Identity law for `rankProfinitePresheafQuotientTransition`. -/
@[simp]
lemma rankProfinitePresheafQuotientTransition_refl (n : ℕ∞) :
    (rankProfinitePresheafQuotientTransition 𝔽 (le_refl n) :
      (rankProfinitePresheafQuotient 𝔽 n :
        ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶ _) =
      𝟙 (rankProfinitePresheafQuotient 𝔽 n) :=
  (rankProfinitePresheafQuotientTransition_unique 𝔽 (le_refl n) (Category.comp_id _)).symm

/-- Transitivity law for `rankProfinitePresheafQuotientTransition`. -/
@[reassoc (attr := simp)]
lemma rankProfinitePresheafQuotientTransition_trans {n₁ n₂ n₃ : ℕ∞}
    (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) :
    (rankProfinitePresheafQuotientTransition 𝔽 h₂₃ :
      (rankProfinitePresheafQuotient 𝔽 n₃ :
        ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶ _) ≫
      rankProfinitePresheafQuotientTransition 𝔽 h₁₂ =
      rankProfinitePresheafQuotientTransition 𝔽 (h₁₂.trans h₂₃) := by
  refine rankProfinitePresheafQuotientTransition_unique 𝔽 (h₁₂.trans h₂₃) ?_
  rw [← Category.assoc, rankProfinitePresheafQuotientPi_comp_transition,
    rankProfinitePresheafQuotientPi_comp_transition]

/-- Every objectwise section map of `rankProfinitePresheafQuotientTransition 𝔽 h` is
surjective. -/
lemma surjective_rankProfinitePresheafQuotientTransition_app_app {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) (X : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    Function.Surjective (((rankProfinitePresheafQuotientTransition 𝔽 h).app G).app X) :=
  surjective_subcategoryProfinitePresheafQuotientOfLE_app_app (fgModuleRankLETop_le_of_le 𝔽 h) G X

/-- Every transition morphism $\beta\langle n_2\rangle G \to \beta\langle n_1\rangle G$ is
objectwise surjective and hence an epimorphism in `(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
instance instEpiRankProfinitePresheafQuotientTransitionApp {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    Epi ((rankProfinitePresheafQuotientTransition 𝔽 h).app G) :=
  instEpiSubcategoryProfinitePresheafQuotientOfLEApp (fgModuleRankLETop_le_of_le 𝔽 h) G

/-- `rankProfinitePresheafQuotientTransition 𝔽 h` is an epimorphism of endofunctors. -/
instance instEpiRankProfinitePresheafQuotientTransition {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    Epi (rankProfinitePresheafQuotientTransition 𝔽 h :
      (rankProfinitePresheafQuotient 𝔽 n₂ :
        ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶ _) :=
  instEpiSubcategoryProfinitePresheafQuotientOfLE (fgModuleRankLETop_le_of_le 𝔽 h)

/-- Stepwise filtration surjection $\beta\langle n + 1\rangle \twoheadrightarrow
\beta\langle n\rangle$ for $n \in \mathbb{N}$. -/
@[implicit_reducible]
def rankProfinitePresheafQuotientSuccTo (n : ℕ) :
    (rankProfinitePresheafQuotient 𝔽 ((n + 1 : ℕ) : ℕ∞) :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶
      rankProfinitePresheafQuotient 𝔽 (n : ℕ∞) :=
  rankProfinitePresheafQuotientTransition 𝔽 (Nat.cast_le.mpr (Nat.le_succ n))

/-- Definitional unfolding of `rankProfinitePresheafQuotientSuccTo`. -/
lemma rankProfinitePresheafQuotientSuccTo_def (n : ℕ) :
    (rankProfinitePresheafQuotientSuccTo 𝔽 n :
      (rankProfinitePresheafQuotient 𝔽 ((n + 1 : ℕ) : ℕ∞) :
        ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶ _) =
      rankProfinitePresheafQuotientTransition 𝔽 (Nat.cast_le.mpr (Nat.le_succ n)) := rfl

/-- Composing `rankProfinitePresheafQuotientPi 𝔽 (n + 1)` with
`rankProfinitePresheafQuotientSuccTo 𝔽 n` recovers `rankProfinitePresheafQuotientPi 𝔽 n`. -/
@[reassoc (attr := simp)]
lemma rankProfinitePresheafQuotientPi_comp_succTo (n : ℕ) :
    (rankProfinitePresheafQuotientPi 𝔽 ((n + 1 : ℕ) : ℕ∞) :
      𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⟶ _) ≫
      rankProfinitePresheafQuotientSuccTo 𝔽 n =
      rankProfinitePresheafQuotientPi 𝔽 (n : ℕ∞) :=
  rankProfinitePresheafQuotientPi_comp_transition 𝔽 _

/-- Uniqueness of the stepwise filtration natural epimorphism
$\theta_n : \beta\langle n + 1\rangle \Rightarrow \beta\langle n\rangle$ satisfying
$\pi\langle n + 1\rangle \gg \theta_n = \pi\langle n\rangle$. -/
theorem rankProfinitePresheafQuotientSuccTo_unique (n : ℕ)
    {θ : (rankProfinitePresheafQuotient 𝔽 ((n + 1 : ℕ) : ℕ∞) :
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶
      rankProfinitePresheafQuotient 𝔽 (n : ℕ∞)}
    (hθ : rankProfinitePresheafQuotientPi 𝔽 ((n + 1 : ℕ) : ℕ∞) ≫ θ =
      rankProfinitePresheafQuotientPi 𝔽 (n : ℕ∞)) :
    θ = rankProfinitePresheafQuotientSuccTo 𝔽 n :=
  rankProfinitePresheafQuotientTransition_unique 𝔽 _ hθ

/-- Every objectwise section map of `rankProfinitePresheafQuotientSuccTo 𝔽 n` is surjective. -/
theorem surjective_rankProfinitePresheafQuotientSuccTo_app_app (n : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) (X : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    Function.Surjective (((rankProfinitePresheafQuotientSuccTo 𝔽 n).app G).app X) :=
  surjective_rankProfinitePresheafQuotientTransition_app_app 𝔽 _ G X

/-- `(rankProfinitePresheafQuotientSuccTo 𝔽 n).app G` is an epimorphism in
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
instance instEpiRankProfinitePresheafQuotientSuccToApp (n : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    Epi ((rankProfinitePresheafQuotientSuccTo 𝔽 n).app G) :=
  instEpiRankProfinitePresheafQuotientTransitionApp 𝔽 (Nat.cast_le.mpr (Nat.le_succ n)) G

/-- `rankProfinitePresheafQuotientSuccTo 𝔽 n` is an epimorphism of endofunctors. -/
instance instEpiRankProfinitePresheafQuotientSuccTo (n : ℕ) :
    Epi (rankProfinitePresheafQuotientSuccTo 𝔽 n :
      (rankProfinitePresheafQuotient 𝔽 ((n + 1 : ℕ) : ℕ∞) :
        ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⟶ _) :=
  instEpiRankProfinitePresheafQuotientTransition 𝔽 (Nat.cast_le.mpr (Nat.le_succ n))

end RankFiltrationTower

section RepresentableRankFiltration

open Opposite

universe u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- Over a finite field $\mathbb{F}$, for every $W \in \mathrm{FGModuleCat}\,\mathbb{F}$ and every
$n \in \mathbb{N}_\infty$ satisfying $1 \le n$ or `Subsingleton W.obj`, the representable profinite
presheaf `fgModuleRepresentableProfinitePresheaf 𝔽 W` is `fgModuleRankLETop 𝔽 n`-separated. -/
theorem isSubcategoryProfiniteSeparated_representable (W : FGModuleCat.{u} 𝔽)
    {n : ℕ∞} (hn : 1 ≤ n ∨ Subsingleton W.obj) :
    IsSubcategoryProfiniteSeparated (fgModuleRankLETop 𝔽 n)
      (fgModuleRepresentableProfinitePresheaf 𝔽 W) := by
  rw [isSubcategoryProfiniteSeparated_iff]
  intro X f g hfg
  rcases hn with hn1 | hsub
  · let f' : X ⟶ W := f
    let g' : X ⟶ W := g
    suffices hfg' : f' = g' from hfg'
    apply ObjectProperty.hom_ext
    ext v
    let L := FGModuleCat.of 𝔽 𝔽
    have hL : fgModuleRankLETop 𝔽 n L := by
      rw [fgModuleRankLETop_iff]
      change (Module.finrank 𝔽 𝔽 : ℕ∞) ≤ n
      rwa [Module.finrank_self]
    let uv : L ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton 𝔽 X.obj v)
    have huv : (uv ≫ f').hom = (uv ≫ g').hom := congrArg InducedCategory.Hom.hom (hfg hL uv)
    have h1 := ConcreteCategory.congr_hom huv (1 : 𝔽)
    change f'.hom.hom ((1 : 𝔽) • v) = g'.hom.hom ((1 : 𝔽) • v) at h1
    rwa [one_smul] at h1
  · have : Subsingleton W := hsub
    exact Subsingleton.elim f g

/-- Over a finite field $\mathbb{F}$, for every $W \in \mathrm{FGModuleCat}\,\mathbb{F}$ and every
$n \in \mathbb{N}_\infty$ satisfying $1 \le n$ or `Subsingleton W.obj`, the canonical projection
$\pi\langle n\rangle$ is a natural isomorphism on `fgModuleRepresentableProfinitePresheaf 𝔽 W`. -/
theorem isIso_rankProfinitePresheafQuotientPi_representable (W : FGModuleCat.{u} 𝔽)
    {n : ℕ∞} (hn : 1 ≤ n ∨ Subsingleton W.obj) :
    IsIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
      (fgModuleRepresentableProfinitePresheaf 𝔽 W)) :=
  (isSubcategoryProfiniteSeparated_fgModuleRankLETop_iff_isIso_pi 𝔽 n
    (fgModuleRepresentableProfinitePresheaf 𝔽 W)).mp
    (isSubcategoryProfiniteSeparated_representable 𝔽 W hn)

/-- At $n = 0$, $(\beta\langle 0\rangle h_W^{\mathrm{prof}})(V)$ has a unique element for every
$V, W \in \mathrm{FGModuleCat}\,\mathbb{F}$. -/
@[instance_reducible]
noncomputable def uniqueRankProfinitePresheafQuotientZeroRepresentable
    (W V : FGModuleCat.{u} 𝔽) :
    Unique (((rankProfinitePresheafQuotient 𝔽 0).obj
      (fgModuleRepresentableProfinitePresheaf 𝔽 W)).obj (op V)) where
  default := (((rankProfinitePresheafQuotientPi 𝔽 0).app
    (fgModuleRepresentableProfinitePresheaf 𝔽 W)).app (op V))
      ((0 : V ⟶ W) : (fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V))
  uniq q := by
    obtain ⟨f, hf⟩ := surjective_rankProfinitePresheafQuotientPi_app_app 𝔽 0
      (fgModuleRepresentableProfinitePresheaf 𝔽 W) (op V) q
    rw [← hf]
    let f₀ : (fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V) := f
    let z₀ : (fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V) := (0 : V ⟶ W)
    change (((rankProfinitePresheafQuotientPi 𝔽 0).app
        (fgModuleRepresentableProfinitePresheaf 𝔽 W)).app (op V)) f₀ =
      (((rankProfinitePresheafQuotientPi 𝔽 0).app
        (fgModuleRepresentableProfinitePresheaf 𝔽 W)).app (op V)) z₀
    rw [rankProfinitePresheafQuotientPi_app_app_apply,
      rankProfinitePresheafQuotientPi_app_app_apply]
    refine (quotient_subcategoryProfiniteDetectSetoid_eq_iff (fgModuleRankLETop 𝔽 0)
      (fgModuleRepresentableProfinitePresheaf 𝔽 W) V f₀ z₀).mpr fun U hU u ↦ ?_
    rw [fgModuleRankLETop_iff, nonpos_iff_eq_zero, Nat.cast_eq_zero,
      Module.finrank_zero_iff] at hU
    change (u ≫ (f₀ : V ⟶ W) : U ⟶ W) = u ≫ (0 : V ⟶ W)
    ext x
    have hx : x = 0 := @Subsingleton.elim U.obj hU x 0
    subst hx
    simp

/-- Definitional unfolding of `uniqueRankProfinitePresheafQuotientZeroRepresentable`. -/
lemma uniqueRankProfinitePresheafQuotientZeroRepresentable_def
    (W V : FGModuleCat.{u} 𝔽) :
    uniqueRankProfinitePresheafQuotientZeroRepresentable 𝔽 W V =
      { default := (((rankProfinitePresheafQuotientPi 𝔽 0).app
          (fgModuleRepresentableProfinitePresheaf 𝔽 W)).app (op V))
            ((0 : V ⟶ W) : (fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V))
        uniq := (uniqueRankProfinitePresheafQuotientZeroRepresentable 𝔽 W V).uniq } := rfl

/-- The default element of `uniqueRankProfinitePresheafQuotientZeroRepresentable 𝔽 W V` is the
class of the zero morphism `0 : V ⟶ W`. -/
@[simp]
lemma uniqueRankProfinitePresheafQuotientZeroRepresentable_default
    (W V : FGModuleCat.{u} 𝔽) :
    (uniqueRankProfinitePresheafQuotientZeroRepresentable 𝔽 W V).default =
      (((rankProfinitePresheafQuotientPi 𝔽 0).app
        (fgModuleRepresentableProfinitePresheaf 𝔽 W)).app (op V))
          ((0 : V ⟶ W) : (fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V)) := rfl

/-- Whenever both $V$ and $W$ are nontrivial in `FGModuleCat 𝔽`, the singleton space
$(\beta\langle 0\rangle h_W^{\mathrm{prof}})(V)$ is not isomorphic in `Profinite` to the nontrivial
space $h_W^{\mathrm{prof}}(V)$. -/
theorem isEmpty_iso_rankProfinitePresheafQuotient_zero_representable_obj
    (W V : FGModuleCat.{u} 𝔽) [Nontrivial W] [Nontrivial V] :
    IsEmpty ((((rankProfinitePresheafQuotient 𝔽 0).obj
      (fgModuleRepresentableProfinitePresheaf 𝔽 W)).obj (op V)) ≅
      (fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V)) := by
  refine ⟨fun e ↦ ?_⟩
  let uniq₀ := uniqueRankProfinitePresheafQuotientZeroRepresentable 𝔽 W V
  obtain ⟨a, b, hab⟩ := exists_pair_ne
    ((fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V))
  have ha : e.hom (e.inv a) = a := ConcreteCategory.congr_hom e.inv_hom_id a
  have hb : e.hom (e.inv b) = b := ConcreteCategory.congr_hom e.inv_hom_id b
  exact hab (ha.symm.trans ((congrArg e.hom
    ((uniq₀.uniq (e.inv a)).trans (uniq₀.uniq (e.inv b)).symm)).trans hb))

/-- When $W$ is nontrivial, $\beta\langle 0\rangle h_W^{\mathrm{prof}}$ is not isomorphic to
$h_W^{\mathrm{prof}}$ in `(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
theorem isEmpty_iso_rankProfinitePresheafQuotient_zero_representable
    (W : FGModuleCat.{u} 𝔽) [Nontrivial W] :
    IsEmpty (((rankProfinitePresheafQuotient 𝔽 0).obj
      (fgModuleRepresentableProfinitePresheaf 𝔽 W)) ≅
      fgModuleRepresentableProfinitePresheaf 𝔽 W) := by
  refine ⟨fun e ↦ ?_⟩
  let L := FGModuleCat.of 𝔽 𝔽
  have : Nontrivial L := inferInstanceAs (Nontrivial 𝔽)
  exact (isEmpty_iso_rankProfinitePresheafQuotient_zero_representable_obj 𝔽 W L).false
    (e.app (op L))

end RepresentableRankFiltration

end CategoryTheory
