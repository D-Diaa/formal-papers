module

public import PaperLib.CategoryTheory.OmegaCategory.Products
public import TauCeti.CategoryTheory.Enriched.EnrichedCat

/-!
# Street's Enrichment Constructions for Single-Sorted Higher Categories

This module constructs the mutually inverse underlying functors between the category of small
categories enriched over `CategoryTheory.OmegaPlusCat` (equipped with its cartesian monoidal
structure from `PaperLib.CategoryTheory.OmegaCategory.Products`) and the category of small
single-sorted $\omega^+$-categories:
1. **Disjoint-Union $\omega^+$-Category of an $(\omega^+\text{-}\mathbf{Cat})$-Category**:
   For `C : Type u` with `[EnrichedCategory OmegaPlusCat.{u} C]`, the total hom-element carrier
   `CategoryTheory.EnrichedOmegaSigma C` ($\coprod_{u, v \in C} \mathcal{C}(u, v)$) carries
   level-$0$ operations from enriched identities and functional-order enriched composition and
   level-$(n + 1)$ operations fiberwise from level $n$ of $\mathcal{C}(u, v)$, forming a bundled
   object `CategoryTheory.OmegaPlusCat.ofEnriched C` functorial in `EnrichedFunctor`s via
   `CategoryTheory.enrichedOmegaPlusToOmegaPlus`.
2. **$0$-Cell-Indexed $(\omega^+\text{-}\mathbf{Cat})$-Category of an $\omega^+$-Category**:
   For `X : OmegaPlusCat.{u}`, its $0$-cells `CategoryTheory.OmegaPlusCat.ZeroCellObj X` carry
   hom-$\omega^+$-categories `CategoryTheory.OmegaPlusCat.homSubObj X u v` on
   $\{x \in X \mid s_0(x) = u \text{ and } t_0(x) = v\}$ with shifted levels
   $(s_{n+1}, t_{n+1}, *_{n+1})$, forming an `EnrichedCategory OmegaPlusCat.{u}` instance
   functorial in $\omega^+$-functors via `CategoryTheory.omegaPlusToEnrichedOmegaPlus`.

## Main declarations

- `CategoryTheory.EnrichedOmegaSigma`, `CategoryTheory.StreetOneCat.ofEnrichedZero`,
  `CategoryTheory.StreetOneCat.ofEnrichedSucc`, `CategoryTheory.StreetOmegaPlusCat.ofEnriched`,
  `CategoryTheory.OmegaPlusCat.ofEnriched`, `CategoryTheory.EnrichedOmegaSigma.mapEnrichedFunctor`,
  `CategoryTheory.enrichedOmegaPlusToOmegaPlus`
- `CategoryTheory.OmegaPlusCat.ZeroCellObj`, `CategoryTheory.OmegaPlusCat.HomSubCarrier`,
  `CategoryTheory.OmegaPlusCat.homSubLevel`, `CategoryTheory.OmegaPlusCat.homSub`,
  `CategoryTheory.OmegaPlusCat.homSubObj`,
  `CategoryTheory.OmegaPlusCat.instEnrichedCategoryZeroCellObj`,
  `CategoryTheory.OmegaPlusCat.toEnrichedFunctor`, `CategoryTheory.omegaPlusToEnrichedOmegaPlus`
-/

@[expose] public section

section EnrichedToOmegaPlus

namespace CategoryTheory

open MonoidalCategory

universe u

/-- Total hom-element carrier
$\coprod_{u, v \in C} (u \longrightarrow[\omega^+\text{-}\mathbf{Cat}] v)$ of a category `C`
enriched over `OmegaPlusCat.{u}`. -/
@[ext]
structure EnrichedOmegaSigma (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] : Type u where
  /-- Source object $u \in C$. -/
  dom : C
  /-- Target object $v \in C$. -/
  cod : C
  /-- Underlying cell in the enriched hom-object `dom ⟶[OmegaPlusCat.{u}] cod`. -/
  cell : (dom ⟶[OmegaPlusCat.{u}] cod)

namespace EnrichedOmegaSigma

variable {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]

/-- Domain object projection of `EnrichedOmegaSigma.mk`. -/
@[simp] lemma mk_dom (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    (EnrichedOmegaSigma.mk u v x).dom = u := rfl

/-- Codomain object projection of `EnrichedOmegaSigma.mk`. -/
@[simp] lemma mk_cod (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    (EnrichedOmegaSigma.mk u v x).cod = v := rfl

/-- Underlying cell projection of `EnrichedOmegaSigma.mk`. -/
@[simp] lemma mk_cell (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    (EnrichedOmegaSigma.mk u v x).cell = x := rfl

/-- Equality of triples in the same `(u, v)` fiber reduces to equality of underlying cells. -/
lemma mk_eq_same {u v : C} {x y : u ⟶[OmegaPlusCat.{u}] v} (h : x = y) :
    (⟨u, v, x⟩ : EnrichedOmegaSigma C) = ⟨u, v, y⟩ :=
  congrArg (EnrichedOmegaSigma.mk u v) h

/-- Distinguished enriched identity element $\iota_u = e_u(\star)$ in `u ⟶[OmegaPlusCat.{u}] u`. -/
def idElem (u : C) : (u ⟶[OmegaPlusCat.{u}] u) :=
  (eId OmegaPlusCat.{u} u).fn PUnit.unit

/-- Unfolding equation for `EnrichedOmegaSigma.idElem`. -/
lemma idElem_def (u : C) : idElem u = (eId OmegaPlusCat.{u} u).fn PUnit.unit := rfl

/-- Every enriched identity element `idElem u` is fixed by the level-`n` source map. -/
@[simp, grind =] lemma src_idElem (u : C) (n : ℕ) :
    (u ⟶[OmegaPlusCat.{u}] u).str.src n (idElem u) = idElem u := by
  rw [idElem_def, ← (eId OmegaPlusCat.{u} u).isFunctor.map_src n PUnit.unit]; rfl

/-- Every enriched identity element `idElem u` is fixed by the level-`n` target map. -/
@[simp, grind =] lemma tgt_idElem (u : C) (n : ℕ) :
    (u ⟶[OmegaPlusCat.{u}] u).str.tgt n (idElem u) = idElem u := by
  rw [idElem_def, ← (eId OmegaPlusCat.{u} u).isFunctor.map_tgt n PUnit.unit]; rfl

/-- Packaged $0$-cell `(u, u, idElem u)` in `EnrichedOmegaSigma C`. -/
def idCell (u : C) : EnrichedOmegaSigma C := ⟨u, u, idElem u⟩

/-- Unfolding equation for `EnrichedOmegaSigma.idCell`. -/
lemma idCell_def (u : C) : idCell u = ⟨u, u, idElem u⟩ := rfl

/-- Domain object of `EnrichedOmegaSigma.idCell u`. -/
@[simp, grind =] lemma idCell_dom (u : C) : (idCell u).dom = u := rfl

/-- Codomain object of `EnrichedOmegaSigma.idCell u`. -/
@[simp, grind =] lemma idCell_cod (u : C) : (idCell u).cod = u := rfl

/-- Underlying cell of `EnrichedOmegaSigma.idCell u`. -/
@[simp, grind =] lemma idCell_cell (u : C) : (idCell u).cell = idElem u := rfl

/-- Injectivity of `idCell`: equal identity $0$-cells in `EnrichedOmegaSigma C` arise from equal
objects of `C`. -/
lemma idCell_inj {u v : C} (h : idCell u = idCell v) : u = v :=
  congrArg EnrichedOmegaSigma.dom h

/-- If `idCell u` equals `⟨u, u, x⟩` in the diagonal fiber `(u, u)`, then `x = idElem u`. -/
lemma eq_idElem_of_idCell_eq {u : C} {x : u ⟶[OmegaPlusCat.{u}] u}
    (h : idCell u = ⟨u, u, x⟩) : x = idElem u :=
  (eq_of_heq (EnrichedOmegaSigma.mk.inj h).2.2).symm

/-- Elementwise enriched composition $\mu_{u, v, w}(x, y)$ in `u ⟶[OmegaPlusCat.{u}] w`. -/
def eCompElem {u v w : C} (x : u ⟶[OmegaPlusCat.{u}] v) (y : v ⟶[OmegaPlusCat.{u}] w) :
    (u ⟶[OmegaPlusCat.{u}] w) :=
  (eComp OmegaPlusCat.{u} u v w).fn (x, y)

/-- Unfolding equation for `EnrichedOmegaSigma.eCompElem`. -/
lemma eCompElem_def {u v w : C} (x : u ⟶[OmegaPlusCat.{u}] v) (y : v ⟶[OmegaPlusCat.{u}] w) :
    eCompElem x y = (eComp OmegaPlusCat.{u} u v w).fn (x, y) := rfl

/-- Left unit law for elementwise enriched composition `eCompElem (idElem u) y = y`. -/
@[simp, grind =] lemma idElem_eCompElem {u v : C} (y : u ⟶[OmegaPlusCat.{u}] v) :
    eCompElem (idElem u) y = y :=
  congrFun (congrArg OmegaPlusCat.Hom.fn (e_id_comp OmegaPlusCat.{u} u v)) y

/-- Right unit law for elementwise enriched composition `eCompElem x (idElem v) = x`. -/
@[simp, grind =] lemma eCompElem_idElem {u v : C} (x : u ⟶[OmegaPlusCat.{u}] v) :
    eCompElem x (idElem v) = x :=
  congrFun (congrArg OmegaPlusCat.Hom.fn (e_comp_id OmegaPlusCat.{u} u v)) x

/-- Elementwise associativity $\mu(\mu(x, y), z) = \mu(x, \mu(y, z))$ of enriched composition. -/
lemma eCompElem_assoc {t u v w : C} (x : t ⟶[OmegaPlusCat.{u}] u)
    (y : u ⟶[OmegaPlusCat.{u}] v) (z : v ⟶[OmegaPlusCat.{u}] w) :
    eCompElem (eCompElem x y) z = eCompElem x (eCompElem y z) :=
  congrFun (congrArg OmegaPlusCat.Hom.fn (e_assoc OmegaPlusCat.{u} t u v w)) (x, (y, z))

/-- Enriched composition preserves $n$-sources componentwise:
$s_n(\mu(x, y)) = \mu(s_n(x), s_n(y))$. -/
lemma src_eCompElem {u v w : C} (n : ℕ) (x : u ⟶[OmegaPlusCat.{u}] v)
    (y : v ⟶[OmegaPlusCat.{u}] w) :
    (u ⟶[OmegaPlusCat.{u}] w).str.src n (eCompElem x y) =
      eCompElem ((u ⟶[OmegaPlusCat.{u}] v).str.src n x)
        ((v ⟶[OmegaPlusCat.{u}] w).str.src n y) :=
  ((eComp OmegaPlusCat.{u} u v w).isFunctor.map_src n (x, y)).symm

/-- Enriched composition preserves $n$-targets componentwise:
$t_n(\mu(x, y)) = \mu(t_n(x), t_n(y))$. -/
lemma tgt_eCompElem {u v w : C} (n : ℕ) (x : u ⟶[OmegaPlusCat.{u}] v)
    (y : v ⟶[OmegaPlusCat.{u}] w) :
    (u ⟶[OmegaPlusCat.{u}] w).str.tgt n (eCompElem x y) =
      eCompElem ((u ⟶[OmegaPlusCat.{u}] v).str.tgt n x)
        ((v ⟶[OmegaPlusCat.{u}] w).str.tgt n y) :=
  ((eComp OmegaPlusCat.{u} u v w).isFunctor.map_tgt n (x, y)).symm

/-- Enriched composition distributes over partial $n$-composites:
$\mu(x_1 *_n x_2, y_1 *_n y_2) = \mu(x_1, y_1) *_n \mu(x_2, y_2)$. -/
lemma comp_eCompElem {u v w : C} (n : ℕ) {x₁ x₂ : u ⟶[OmegaPlusCat.{u}] v}
    {y₁ y₂ : v ⟶[OmegaPlusCat.{u}] w}
    (hx : (u ⟶[OmegaPlusCat.{u}] v).str.src n x₁ = (u ⟶[OmegaPlusCat.{u}] v).str.tgt n x₂)
    (hy : (v ⟶[OmegaPlusCat.{u}] w).str.src n y₁ = (v ⟶[OmegaPlusCat.{u}] w).str.tgt n y₂)
    (hxy : (u ⟶[OmegaPlusCat.{u}] w).str.src n (eCompElem x₁ y₁) =
      (u ⟶[OmegaPlusCat.{u}] w).str.tgt n (eCompElem x₂ y₂)) :
    eCompElem ((u ⟶[OmegaPlusCat.{u}] v).str.comp n x₁ x₂ hx)
      ((v ⟶[OmegaPlusCat.{u}] w).str.comp n y₁ y₂ hy) =
      (u ⟶[OmegaPlusCat.{u}] w).str.comp n (eCompElem x₁ y₁) (eCompElem x₂ y₂) hxy :=
  (eComp OmegaPlusCat.{u} u v w).isFunctor.map_comp n (a := (x₁, y₁)) (b := (x₂, y₂))
    (Prod.ext hx hy) hxy

end EnrichedOmegaSigma

/-- Level-$0$ single-sorted $1$-category structure on `EnrichedOmegaSigma C`: source and target
send `(u, v, x)` to `idCell u` and `idCell v`, and functional-order composition composes
`(v, w, y)` with `(u, v, x)` via `eCompElem x y`. -/
def StreetOneCat.ofEnrichedZero (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    StreetOneCat (EnrichedOmegaSigma C) where
  src a := EnrichedOmegaSigma.idCell a.dom
  tgt a := EnrichedOmegaSigma.idCell a.cod
  comp a b h :=
    ⟨b.dom, a.cod, EnrichedOmegaSigma.eCompElem b.cell
      ((eqToHom (congrArg₂ (fun u v : C ↦ (u ⟶[OmegaPlusCat.{u}] v))
        (EnrichedOmegaSigma.idCell_inj h) rfl)).fn a.cell)⟩
  src_src _ := rfl
  tgt_src _ := rfl
  tgt_tgt _ := rfl
  src_tgt _ := rfl
  src_comp _ := rfl
  tgt_comp_eq _ := rfl
  comp_right_id := by
    rintro ⟨u, w, y⟩ ⟨vu, vv, vx⟩ hv h
    have hvu : vv = vu := congrArg EnrichedOmegaSigma.dom hv; subst hvu
    have hvx : vx = EnrichedOmegaSigma.idElem vv := EnrichedOmegaSigma.eq_idElem_of_idCell_eq hv
    subst hvx; cases EnrichedOmegaSigma.idCell_inj h
    exact EnrichedOmegaSigma.mk_eq_same (EnrichedOmegaSigma.idElem_eCompElem y)
  comp_left_id := by
    rintro ⟨uu, uv, ux⟩ ⟨u, w, y⟩ hu h
    have huu : uu = uv := congrArg EnrichedOmegaSigma.cod hu; subst huu
    have hux : ux = EnrichedOmegaSigma.idElem uu := EnrichedOmegaSigma.eq_idElem_of_idCell_eq hu
    subst hux; cases EnrichedOmegaSigma.idCell_inj h
    exact EnrichedOmegaSigma.mk_eq_same (EnrichedOmegaSigma.eCompElem_idElem y)
  comp_assoc' := by
    rintro ⟨v', w, z⟩ ⟨u', v, y⟩ ⟨t, u, x⟩ hab hbc _ _
    cases EnrichedOmegaSigma.idCell_inj hab; cases EnrichedOmegaSigma.idCell_inj hbc
    exact EnrichedOmegaSigma.mk_eq_same (EnrichedOmegaSigma.eCompElem_assoc x y z)

/-- Unfolding equation for `StreetOneCat.ofEnrichedZero`. -/
lemma StreetOneCat.ofEnrichedZero_def (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    StreetOneCat.ofEnrichedZero C =
      { src := fun a ↦ EnrichedOmegaSigma.idCell a.dom,
        tgt := fun a ↦ EnrichedOmegaSigma.idCell a.cod,
        comp := (StreetOneCat.ofEnrichedZero C).comp,
        src_src := (StreetOneCat.ofEnrichedZero C).src_src,
        tgt_src := (StreetOneCat.ofEnrichedZero C).tgt_src,
        tgt_tgt := (StreetOneCat.ofEnrichedZero C).tgt_tgt,
        src_tgt := (StreetOneCat.ofEnrichedZero C).src_tgt,
        src_comp := (StreetOneCat.ofEnrichedZero C).src_comp,
        tgt_comp_eq := (StreetOneCat.ofEnrichedZero C).tgt_comp_eq,
        comp_right_id := (StreetOneCat.ofEnrichedZero C).comp_right_id,
        comp_left_id := (StreetOneCat.ofEnrichedZero C).comp_left_id,
        comp_assoc' := (StreetOneCat.ofEnrichedZero C).comp_assoc' } := rfl

/-- Source map of `StreetOneCat.ofEnrichedZero C`. -/
@[simp, grind =] lemma StreetOneCat.ofEnrichedZero_src {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (a : EnrichedOmegaSigma C) :
    (StreetOneCat.ofEnrichedZero C).src a = EnrichedOmegaSigma.idCell a.dom := rfl

/-- Target map of `StreetOneCat.ofEnrichedZero C`. -/
@[simp, grind =] lemma StreetOneCat.ofEnrichedZero_tgt {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (a : EnrichedOmegaSigma C) :
    (StreetOneCat.ofEnrichedZero C).tgt a = EnrichedOmegaSigma.idCell a.cod := rfl

/-- Partial composition in `StreetOneCat.ofEnrichedZero C`. -/
@[simp] lemma StreetOneCat.ofEnrichedZero_comp {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (a b : EnrichedOmegaSigma C)
    (h : (StreetOneCat.ofEnrichedZero C).src a = (StreetOneCat.ofEnrichedZero C).tgt b) :
    (StreetOneCat.ofEnrichedZero C).comp a b h =
      ⟨b.dom, a.cod, EnrichedOmegaSigma.eCompElem b.cell
        ((eqToHom (congrArg₂ (fun u v : C ↦ (u ⟶[OmegaPlusCat.{u}] v))
          (EnrichedOmegaSigma.idCell_inj h) rfl)).fn a.cell)⟩ := rfl

/-- Level-$(n + 1)$ source map on `EnrichedOmegaSigma C`, acting fiberwise via level-$n$ source on
`a.dom ⟶[OmegaPlusCat.{u}] a.cod`. -/
def StreetOneCat.ofEnrichedSuccSrc {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (n : ℕ) (a : EnrichedOmegaSigma C) : EnrichedOmegaSigma C :=
  ⟨a.dom, a.cod, (a.dom ⟶[OmegaPlusCat.{u}] a.cod).str.src n a.cell⟩

/-- Unfolding equation for `StreetOneCat.ofEnrichedSuccSrc`. -/
lemma StreetOneCat.ofEnrichedSuccSrc_def {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (n : ℕ) (a : EnrichedOmegaSigma C) :
    StreetOneCat.ofEnrichedSuccSrc n a =
      ⟨a.dom, a.cod, (a.dom ⟶[OmegaPlusCat.{u}] a.cod).str.src n a.cell⟩ := rfl

/-- Evaluation of `StreetOneCat.ofEnrichedSuccSrc` on `EnrichedOmegaSigma.mk`. -/
@[simp, grind =] lemma StreetOneCat.ofEnrichedSuccSrc_mk {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    StreetOneCat.ofEnrichedSuccSrc n ⟨u, v, x⟩ =
      ⟨u, v, (u ⟶[OmegaPlusCat.{u}] v).str.src n x⟩ := rfl

/-- Level-$(n + 1)$ target map on `EnrichedOmegaSigma C`, acting fiberwise via level-$n$ target on
`a.dom ⟶[OmegaPlusCat.{u}] a.cod`. -/
def StreetOneCat.ofEnrichedSuccTgt {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (n : ℕ) (a : EnrichedOmegaSigma C) : EnrichedOmegaSigma C :=
  ⟨a.dom, a.cod, (a.dom ⟶[OmegaPlusCat.{u}] a.cod).str.tgt n a.cell⟩

/-- Unfolding equation for `StreetOneCat.ofEnrichedSuccTgt`. -/
lemma StreetOneCat.ofEnrichedSuccTgt_def {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (n : ℕ) (a : EnrichedOmegaSigma C) :
    StreetOneCat.ofEnrichedSuccTgt n a =
      ⟨a.dom, a.cod, (a.dom ⟶[OmegaPlusCat.{u}] a.cod).str.tgt n a.cell⟩ := rfl

/-- Evaluation of `StreetOneCat.ofEnrichedSuccTgt` on `EnrichedOmegaSigma.mk`. -/
@[simp, grind =] lemma StreetOneCat.ofEnrichedSuccTgt_mk {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    StreetOneCat.ofEnrichedSuccTgt n ⟨u, v, x⟩ =
      ⟨u, v, (u ⟶[OmegaPlusCat.{u}] v).str.tgt n x⟩ := rfl

/-- Level-$(n + 1)$ single-sorted $1$-category structure on `EnrichedOmegaSigma C`, inherited
fiberwise from level $n$ of each hom-object `u ⟶[OmegaPlusCat.{u}] v`. -/
def StreetOneCat.ofEnrichedSucc (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) :
    StreetOneCat (EnrichedOmegaSigma C) where
  src := StreetOneCat.ofEnrichedSuccSrc n
  tgt := StreetOneCat.ofEnrichedSuccTgt n
  comp a b h :=
    have hu : a.dom = b.dom :=
      congrArg EnrichedOmegaSigma.dom (a₁ := ofEnrichedSuccSrc n a) (a₂ := ofEnrichedSuccTgt n b) h
    have hv : a.cod = b.cod :=
      congrArg EnrichedOmegaSigma.cod (a₁ := ofEnrichedSuccSrc n a) (a₂ := ofEnrichedSuccTgt n b) h
    ⟨a.dom, a.cod, (a.dom ⟶[OmegaPlusCat.{u}] a.cod).str.comp n a.cell
      ((eqToHom (congrArg₂ (fun u v : C ↦ (u ⟶[OmegaPlusCat.{u}] v)) hu.symm hv.symm)).fn b.cell)
      (by
        cases a; cases b
        dsimp only [StreetOneCat.ofEnrichedSuccSrc_mk, StreetOneCat.ofEnrichedSuccTgt_mk]
          at hu hv h ⊢
        subst hu hv; exact eq_of_heq (EnrichedOmegaSigma.mk.inj h).2.2)⟩
  src_src | ⟨u, v, x⟩ => EnrichedOmegaSigma.mk_eq_same ((u ⟶[OmegaPlusCat.{u}] v).str.src_src n x)
  tgt_src | ⟨u, v, x⟩ => EnrichedOmegaSigma.mk_eq_same ((u ⟶[OmegaPlusCat.{u}] v).str.tgt_src n x)
  tgt_tgt | ⟨u, v, x⟩ => EnrichedOmegaSigma.mk_eq_same ((u ⟶[OmegaPlusCat.{u}] v).str.tgt_tgt n x)
  src_tgt | ⟨u, v, x⟩ => EnrichedOmegaSigma.mk_eq_same ((u ⟶[OmegaPlusCat.{u}] v).str.src_tgt n x)
  src_comp {a b} h := by
    rcases a with ⟨u₁, v₁, _⟩; rcases b with ⟨u₂, v₂, _⟩
    cases (congrArg EnrichedOmegaSigma.dom h : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod h : v₁ = v₂)
    exact EnrichedOmegaSigma.mk_eq_same
      ((u₁ ⟶[OmegaPlusCat.{u}] v₁).str.src_comp n (eq_of_heq (EnrichedOmegaSigma.mk.inj h).2.2))
  tgt_comp_eq {a b} h := by
    rcases a with ⟨u₁, v₁, _⟩; rcases b with ⟨u₂, v₂, _⟩
    cases (congrArg EnrichedOmegaSigma.dom h : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod h : v₁ = v₂)
    exact EnrichedOmegaSigma.mk_eq_same
      ((u₁ ⟶[OmegaPlusCat.{u}] v₁).str.tgt_comp_eq n (eq_of_heq (EnrichedOmegaSigma.mk.inj h).2.2))
  comp_right_id {a b} hy h := by
    rcases a with ⟨u₁, v₁, _⟩; rcases b with ⟨u₂, v₂, _⟩
    cases (congrArg EnrichedOmegaSigma.dom h : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod h : v₁ = v₂)
    exact EnrichedOmegaSigma.mk_eq_same
      ((u₁ ⟶[OmegaPlusCat.{u}] v₁).str.comp_right_id n
        (eq_of_heq (EnrichedOmegaSigma.mk.inj hy).2.2)
        (eq_of_heq (EnrichedOmegaSigma.mk.inj h).2.2))
  comp_left_id {a b} hx h := by
    rcases a with ⟨u₁, v₁, _⟩; rcases b with ⟨u₂, v₂, _⟩
    cases (congrArg EnrichedOmegaSigma.dom h : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod h : v₁ = v₂)
    exact EnrichedOmegaSigma.mk_eq_same
      ((u₁ ⟶[OmegaPlusCat.{u}] v₁).str.comp_left_id n
        (eq_of_heq (EnrichedOmegaSigma.mk.inj hx).2.2)
        (eq_of_heq (EnrichedOmegaSigma.mk.inj h).2.2))
  comp_assoc' {a b c} hxy hyz _ _ := by
    rcases a with ⟨u₁, v₁, _⟩; rcases b with ⟨u₂, v₂, _⟩; rcases c with ⟨u₃, v₃, _⟩
    cases (congrArg EnrichedOmegaSigma.dom hxy : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod hxy : v₁ = v₂)
    cases (congrArg EnrichedOmegaSigma.dom hyz : u₁ = u₃)
    cases (congrArg EnrichedOmegaSigma.cod hyz : v₁ = v₃)
    exact EnrichedOmegaSigma.mk_eq_same
      ((u₁ ⟶[OmegaPlusCat.{u}] v₁).str.comp_assoc' n
        (eq_of_heq (EnrichedOmegaSigma.mk.inj hxy).2.2)
        (eq_of_heq (EnrichedOmegaSigma.mk.inj hyz).2.2) _ _)

/-- Unfolding equation for `StreetOneCat.ofEnrichedSucc`. -/
lemma StreetOneCat.ofEnrichedSucc_def (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) :
    StreetOneCat.ofEnrichedSucc C n =
      { src := StreetOneCat.ofEnrichedSuccSrc n, tgt := StreetOneCat.ofEnrichedSuccTgt n,
        comp := (StreetOneCat.ofEnrichedSucc C n).comp,
        src_src := (StreetOneCat.ofEnrichedSucc C n).src_src,
        tgt_src := (StreetOneCat.ofEnrichedSucc C n).tgt_src,
        tgt_tgt := (StreetOneCat.ofEnrichedSucc C n).tgt_tgt,
        src_tgt := (StreetOneCat.ofEnrichedSucc C n).src_tgt,
        src_comp := (StreetOneCat.ofEnrichedSucc C n).src_comp,
        tgt_comp_eq := (StreetOneCat.ofEnrichedSucc C n).tgt_comp_eq,
        comp_right_id := (StreetOneCat.ofEnrichedSucc C n).comp_right_id,
        comp_left_id := (StreetOneCat.ofEnrichedSucc C n).comp_left_id,
        comp_assoc' := (StreetOneCat.ofEnrichedSucc C n).comp_assoc' } := rfl

/-- Source map of `StreetOneCat.ofEnrichedSucc C n`. -/
@[simp, grind =] lemma StreetOneCat.ofEnrichedSucc_src {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    (StreetOneCat.ofEnrichedSucc C n).src ⟨u, v, x⟩ =
      ⟨u, v, (u ⟶[OmegaPlusCat.{u}] v).str.src n x⟩ := rfl

/-- Target map of `StreetOneCat.ofEnrichedSucc C n`. -/
@[simp, grind =] lemma StreetOneCat.ofEnrichedSucc_tgt {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    (StreetOneCat.ofEnrichedSucc C n).tgt ⟨u, v, x⟩ =
      ⟨u, v, (u ⟶[OmegaPlusCat.{u}] v).str.tgt n x⟩ := rfl

/-- Fiberwise composability projection: level-$(n + 1)$ composability of `⟨u, v, x⟩` and
`⟨u, v, y⟩` in `EnrichedOmegaSigma C` yields level-$n$ composability of `x` and `y` in
`u ⟶[OmegaPlusCat.{u}] v`. -/
lemma StreetOneCat.ofEnrichedSucc_cell_eq {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    {n : ℕ} {u v : C} {x y : u ⟶[OmegaPlusCat.{u}] v}
    (h : (StreetOneCat.ofEnrichedSucc C n).src ⟨u, v, x⟩ =
      (StreetOneCat.ofEnrichedSucc C n).tgt ⟨u, v, y⟩) :
    (u ⟶[OmegaPlusCat.{u}] v).str.src n x = (u ⟶[OmegaPlusCat.{u}] v).str.tgt n y :=
  eq_of_heq (EnrichedOmegaSigma.mk.inj h).2.2

/-- Partial composition in `StreetOneCat.ofEnrichedSucc C n` on cells in a common fiber `(u, v)`. -/
@[simp] lemma StreetOneCat.ofEnrichedSucc_comp_same {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) {u v : C} (x y : u ⟶[OmegaPlusCat.{u}] v)
    (h : (StreetOneCat.ofEnrichedSucc C n).src ⟨u, v, x⟩ =
      (StreetOneCat.ofEnrichedSucc C n).tgt ⟨u, v, y⟩) :
    (StreetOneCat.ofEnrichedSucc C n).comp ⟨u, v, x⟩ ⟨u, v, y⟩ h =
      ⟨u, v, (u ⟶[OmegaPlusCat.{u}] v).str.comp n x y
        (StreetOneCat.ofEnrichedSucc_cell_eq h)⟩ := rfl

end CategoryTheory

end EnrichedToOmegaPlus

end

section

namespace CategoryTheory

open MonoidalCategory

universe u

private lemma isStreetTwoCat_ofEnriched_zero_succ (C : Type u)
    [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) :
    IsStreetTwoCat (StreetOneCat.ofEnrichedZero C) (StreetOneCat.ofEnrichedSucc C n) := by
  rw [isStreetTwoCat_iff_minimal]
  refine ⟨fun ⟨u, _, _⟩ ↦ EnrichedOmegaSigma.mk_eq_same (EnrichedOmegaSigma.src_idElem u n),
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl,
    ?_, ?_, ?_⟩
  · rintro ⟨v', w, y⟩ ⟨u, v, x⟩ h
    cases EnrichedOmegaSigma.idCell_inj h
    exact ⟨rfl, EnrichedOmegaSigma.mk_eq_same (EnrichedOmegaSigma.src_eCompElem n x y)⟩
  · rintro ⟨v', w, y⟩ ⟨u, v, x⟩ h
    cases EnrichedOmegaSigma.idCell_inj h
    exact ⟨rfl, EnrichedOmegaSigma.mk_eq_same (EnrichedOmegaSigma.tgt_eCompElem n x y)⟩
  · rintro ⟨v₁, w₁, y₁⟩ ⟨v₂, w₂, y₂⟩ ⟨u₁, v₁', x₁⟩ ⟨u₂, v₂', x₂⟩ hy hx hvy
    cases (congrArg EnrichedOmegaSigma.dom hy : v₁ = v₂)
    cases (congrArg EnrichedOmegaSigma.cod hy : w₁ = w₂)
    cases (congrArg EnrichedOmegaSigma.dom hx : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod hx : v₁' = v₂')
    cases EnrichedOmegaSigma.idCell_inj hvy
    have hy' := StreetOneCat.ofEnrichedSucc_cell_eq hy
    have hx' := StreetOneCat.ofEnrichedSucc_cell_eq hx
    have hxy : (u₁ ⟶[OmegaPlusCat.{u}] w₁).str.src n (EnrichedOmegaSigma.eCompElem x₁ y₁) =
        (u₁ ⟶[OmegaPlusCat.{u}] w₁).str.tgt n (EnrichedOmegaSigma.eCompElem x₂ y₂) := by
      rw [EnrichedOmegaSigma.src_eCompElem, EnrichedOmegaSigma.tgt_eCompElem, hx', hy']
    exact ⟨rfl, rfl, EnrichedOmegaSigma.mk_eq_same hxy,
      EnrichedOmegaSigma.mk_eq_same (EnrichedOmegaSigma.comp_eCompElem n hx' hy' hxy)⟩

private lemma isStreetTwoCat_ofEnriched_succ_succ (C : Type u)
    [EnrichedCategory OmegaPlusCat.{u} C] {m n : ℕ} (hmn : m < n) :
    IsStreetTwoCat (StreetOneCat.ofEnrichedSucc C m) (StreetOneCat.ofEnrichedSucc C n) := by
  rw [isStreetTwoCat_iff_minimal]
  refine ⟨fun ⟨u, v, x⟩ ↦ EnrichedOmegaSigma.mk_eq_same
      (((u ⟶[OmegaPlusCat.{u}] v).str.twoCat hmn).src_high_src_low x),
    fun ⟨u, v, x⟩ ↦ EnrichedOmegaSigma.mk_eq_same
      (((u ⟶[OmegaPlusCat.{u}] v).str.twoCat hmn).src_low_src_high x),
    fun ⟨u, v, x⟩ ↦ EnrichedOmegaSigma.mk_eq_same
      (((u ⟶[OmegaPlusCat.{u}] v).str.twoCat hmn).src_low_tgt_high x),
    fun ⟨u, v, x⟩ ↦ EnrichedOmegaSigma.mk_eq_same
      (((u ⟶[OmegaPlusCat.{u}] v).str.twoCat hmn).tgt_low_src_high x),
    fun ⟨u, v, x⟩ ↦ EnrichedOmegaSigma.mk_eq_same
      (((u ⟶[OmegaPlusCat.{u}] v).str.twoCat hmn).tgt_low_tgt_high x),
    ?_, ?_, ?_⟩
  · rintro ⟨u₁, v₁, x⟩ ⟨u₂, v₂, y⟩ h
    cases (congrArg EnrichedOmegaSigma.dom h : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod h : v₁ = v₂)
    obtain ⟨hc, he⟩ := ((u₁ ⟶[OmegaPlusCat.{u}] v₁).str.twoCat hmn).exists_src_high_comp_low
      (StreetOneCat.ofEnrichedSucc_cell_eq h)
    exact ⟨EnrichedOmegaSigma.mk_eq_same hc, EnrichedOmegaSigma.mk_eq_same he⟩
  · rintro ⟨u₁, v₁, x⟩ ⟨u₂, v₂, y⟩ h
    cases (congrArg EnrichedOmegaSigma.dom h : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod h : v₁ = v₂)
    obtain ⟨hc, he⟩ := ((u₁ ⟶[OmegaPlusCat.{u}] v₁).str.twoCat hmn).exists_tgt_high_comp_low
      (StreetOneCat.ofEnrichedSucc_cell_eq h)
    exact ⟨EnrichedOmegaSigma.mk_eq_same hc, EnrichedOmegaSigma.mk_eq_same he⟩
  · rintro ⟨u₁, v₁, a⟩ ⟨u₂, v₂, b⟩ ⟨u₃, v₃, c⟩ ⟨u₄, v₄, d⟩ hab hcd hac
    cases (congrArg EnrichedOmegaSigma.dom hab : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod hab : v₁ = v₂)
    cases (congrArg EnrichedOmegaSigma.dom hcd : u₃ = u₄)
    cases (congrArg EnrichedOmegaSigma.cod hcd : v₃ = v₄)
    cases (congrArg EnrichedOmegaSigma.dom hac : u₁ = u₃)
    cases (congrArg EnrichedOmegaSigma.cod hac : v₁ = v₃)
    have hab' := StreetOneCat.ofEnrichedSucc_cell_eq hab
    have hcd' := StreetOneCat.ofEnrichedSucc_cell_eq hcd
    have hac' := StreetOneCat.ofEnrichedSucc_cell_eq hac
    have h2 := (u₁ ⟶[OmegaPlusCat.{u}] v₁).str.twoCat hmn
    have hbd' := h2.src_low_eq_tgt_low_of_composable hab' hcd' hac'
    obtain ⟨ho₀, ho₁, heq⟩ := h2.exists_interchange hab' hcd' hac' hbd'
    exact ⟨EnrichedOmegaSigma.mk_eq_same hbd', EnrichedOmegaSigma.mk_eq_same ho₀,
      EnrichedOmegaSigma.mk_eq_same ho₁, EnrichedOmegaSigma.mk_eq_same heq⟩

end CategoryTheory

end

@[expose] public section

section EnrichedToOmegaPlus

namespace CategoryTheory

open MonoidalCategory

universe u

/-- Single-sorted $\omega^+$-category structure on `EnrichedOmegaSigma C` associated to an
`OmegaPlusCat.{u}`-enriched category `C`. -/
def StreetOmegaPlusCat.ofEnriched (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    StreetOmegaPlusCat (EnrichedOmegaSigma C) where
  level | 0 => StreetOneCat.ofEnrichedZero C | n + 1 => StreetOneCat.ofEnrichedSucc C n
  twoCat {m n} hmn := by
    match m, n with
    | 0, 0 => exact absurd hmn (Nat.lt_irrefl 0)
    | 0, k + 1 => exact isStreetTwoCat_ofEnriched_zero_succ C k
    | _ + 1, 0 => exact absurd hmn (Nat.not_lt_zero _)
    | _ + 1, _ + 1 => exact isStreetTwoCat_ofEnriched_succ_succ C (Nat.lt_of_succ_lt_succ hmn)

/-- Unfolding equation for `StreetOmegaPlusCat.ofEnriched`. -/
lemma StreetOmegaPlusCat.ofEnriched_def (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    StreetOmegaPlusCat.ofEnriched C =
      { level := fun | 0 => StreetOneCat.ofEnrichedZero C
                     | n + 1 => StreetOneCat.ofEnrichedSucc C n
        twoCat := (StreetOmegaPlusCat.ofEnriched C).twoCat } := rfl

/-- Level $0$ of `StreetOmegaPlusCat.ofEnriched C`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.ofEnriched_level_zero (C : Type u)
    [EnrichedCategory OmegaPlusCat.{u} C] :
    (StreetOmegaPlusCat.ofEnriched C).level 0 = StreetOneCat.ofEnrichedZero C := rfl

/-- Level `n + 1` of `StreetOmegaPlusCat.ofEnriched C`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.ofEnriched_level_succ (C : Type u)
    [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) :
    (StreetOmegaPlusCat.ofEnriched C).level (n + 1) = StreetOneCat.ofEnrichedSucc C n := rfl

/-- Level-$0$ source map of `StreetOmegaPlusCat.ofEnriched C`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.ofEnriched_src_zero {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (a : EnrichedOmegaSigma C) :
    (StreetOmegaPlusCat.ofEnriched C).src 0 a = EnrichedOmegaSigma.idCell a.dom := rfl

/-- Level-$0$ target map of `StreetOmegaPlusCat.ofEnriched C`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.ofEnriched_tgt_zero {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (a : EnrichedOmegaSigma C) :
    (StreetOmegaPlusCat.ofEnriched C).tgt 0 a = EnrichedOmegaSigma.idCell a.cod := rfl

/-- Level-$(n + 1)$ source map of `StreetOmegaPlusCat.ofEnriched C`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.ofEnriched_src_succ {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    (StreetOmegaPlusCat.ofEnriched C).src (n + 1) ⟨u, v, x⟩ =
      ⟨u, v, (u ⟶[OmegaPlusCat.{u}] v).str.src n x⟩ := rfl

/-- Level-$(n + 1)$ target map of `StreetOmegaPlusCat.ofEnriched C`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.ofEnriched_tgt_succ {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] (n : ℕ) (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    (StreetOmegaPlusCat.ofEnriched C).tgt (n + 1) ⟨u, v, x⟩ =
      ⟨u, v, (u ⟶[OmegaPlusCat.{u}] v).str.tgt n x⟩ := rfl

/-- Bundled `OmegaPlusCat.{u}` object associated to an `OmegaPlusCat.{u}`-enriched category `C`. -/
def OmegaPlusCat.ofEnriched (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    OmegaPlusCat.{u} :=
  OmegaPlusCat.of (EnrichedOmegaSigma C) (StreetOmegaPlusCat.ofEnriched C)

/-- Unfolding equation for `OmegaPlusCat.ofEnriched`. -/
lemma OmegaPlusCat.ofEnriched_def (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    OmegaPlusCat.ofEnriched C =
      OmegaPlusCat.of (EnrichedOmegaSigma C) (StreetOmegaPlusCat.ofEnriched C) := rfl

/-- Underlying carrier type of `OmegaPlusCat.ofEnriched C`. -/
@[simp, grind =] lemma OmegaPlusCat.ofEnriched_carrier (C : Type u)
    [EnrichedCategory OmegaPlusCat.{u} C] :
    (OmegaPlusCat.ofEnriched C).Carrier = EnrichedOmegaSigma C := rfl

/-- Underlying $\omega^+$-category structure of `OmegaPlusCat.ofEnriched C`. -/
@[simp, grind =] lemma OmegaPlusCat.ofEnriched_str (C : Type u)
    [EnrichedCategory OmegaPlusCat.{u} C] :
    (OmegaPlusCat.ofEnriched C).str = StreetOmegaPlusCat.ofEnriched C := rfl

/-- Action of an `OmegaPlusCat.{u}`-enriched functor `F : EnrichedFunctor OmegaPlusCat.{u} C D`
on `EnrichedOmegaSigma`. -/
def EnrichedOmegaSigma.mapEnrichedFunctor {C D : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] [EnrichedCategory OmegaPlusCat.{u} D]
    (F : EnrichedFunctor OmegaPlusCat.{u} C D) (a : EnrichedOmegaSigma C) :
    EnrichedOmegaSigma D :=
  ⟨F.obj a.dom, F.obj a.cod, (F.map a.dom a.cod).fn a.cell⟩

/-- Unfolding equation for `EnrichedOmegaSigma.mapEnrichedFunctor`. -/
lemma EnrichedOmegaSigma.mapEnrichedFunctor_def {C D : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] [EnrichedCategory OmegaPlusCat.{u} D]
    (F : EnrichedFunctor OmegaPlusCat.{u} C D) (a : EnrichedOmegaSigma C) :
    EnrichedOmegaSigma.mapEnrichedFunctor F a =
      ⟨F.obj a.dom, F.obj a.cod, (F.map a.dom a.cod).fn a.cell⟩ := rfl

/-- Domain object of `EnrichedOmegaSigma.mapEnrichedFunctor F a`. -/
@[simp, grind =] lemma EnrichedOmegaSigma.mapEnrichedFunctor_dom {C D : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] [EnrichedCategory OmegaPlusCat.{u} D]
    (F : EnrichedFunctor OmegaPlusCat.{u} C D) (a : EnrichedOmegaSigma C) :
    (EnrichedOmegaSigma.mapEnrichedFunctor F a).dom = F.obj a.dom := rfl

/-- Codomain object of `EnrichedOmegaSigma.mapEnrichedFunctor F a`. -/
@[simp, grind =] lemma EnrichedOmegaSigma.mapEnrichedFunctor_cod {C D : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] [EnrichedCategory OmegaPlusCat.{u} D]
    (F : EnrichedFunctor OmegaPlusCat.{u} C D) (a : EnrichedOmegaSigma C) :
    (EnrichedOmegaSigma.mapEnrichedFunctor F a).cod = F.obj a.cod := rfl

/-- Underlying cell of `EnrichedOmegaSigma.mapEnrichedFunctor F a`. -/
@[simp] lemma EnrichedOmegaSigma.mapEnrichedFunctor_cell {C D : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] [EnrichedCategory OmegaPlusCat.{u} D]
    (F : EnrichedFunctor OmegaPlusCat.{u} C D) (a : EnrichedOmegaSigma C) :
    (EnrichedOmegaSigma.mapEnrichedFunctor F a).cell = (F.map a.dom a.cod).fn a.cell := rfl

/-- For any `OmegaPlusCat.{u}`-enriched functor `F`, `EnrichedOmegaSigma.mapEnrichedFunctor F` is
an $\omega^+$-functor from `StreetOmegaPlusCat.ofEnriched C` to
`StreetOmegaPlusCat.ofEnriched D`. -/
lemma isOmegaPlusFunctor_mapEnrichedFunctor {C D : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C] [EnrichedCategory OmegaPlusCat.{u} D]
    (F : EnrichedFunctor OmegaPlusCat.{u} C D) :
    IsOmegaPlusFunctor (StreetOmegaPlusCat.ofEnriched C) (StreetOmegaPlusCat.ofEnriched D)
      (EnrichedOmegaSigma.mapEnrichedFunctor F) := by
  rw [isOmegaPlusFunctor_iff]
  intro k
  match k with
  | 0 =>
    rw [isStreetOneFunctor_iff]
    refine ⟨fun ⟨u, v, _⟩ ↦ EnrichedOmegaSigma.mk_eq_same
        (congrFun (congrArg OmegaPlusCat.Hom.fn (F.map_id u)) PUnit.unit),
      fun ⟨u, v, _⟩ ↦ EnrichedOmegaSigma.mk_eq_same
        (congrFun (congrArg OmegaPlusCat.Hom.fn (F.map_id v)) PUnit.unit),
      fun ⟨v', w, y⟩ ⟨u, v, x⟩ h ↦ ?_⟩
    cases EnrichedOmegaSigma.idCell_inj h
    exact ⟨rfl, EnrichedOmegaSigma.mk_eq_same
      (congrFun (congrArg OmegaPlusCat.Hom.fn (F.map_comp u v' w)) (x, y))⟩
  | n + 1 =>
    rw [isStreetOneFunctor_iff]
    refine ⟨fun ⟨u, v, x⟩ ↦ EnrichedOmegaSigma.mk_eq_same ((F.map u v).isFunctor.map_src n x),
      fun ⟨u, v, x⟩ ↦ EnrichedOmegaSigma.mk_eq_same ((F.map u v).isFunctor.map_tgt n x),
      fun ⟨u₁, v₁, x⟩ ⟨u₂, v₂, y⟩ h ↦ ?_⟩
    cases (congrArg EnrichedOmegaSigma.dom h : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod h : v₁ = v₂)
    obtain ⟨hc, he⟩ :=
      ((F.map u₁ v₁).isFunctor n).exists_map_comp (StreetOneCat.ofEnrichedSucc_cell_eq h)
    exact ⟨EnrichedOmegaSigma.mk_eq_same hc, EnrichedOmegaSigma.mk_eq_same he⟩

/-- Canonical functor $\Sigma : (\omega^+\text{-}\mathbf{Cat})\text{-}\mathbf{Cat} \to
\omega^+\text{-}\mathbf{Cat}$ sending an `OmegaPlusCat.{u}`-enriched category to its disjoint-union
$\omega^+$-category. -/
@[simps]
def enrichedOmegaPlusToOmegaPlus :
    EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u} ⥤ OmegaPlusCat.{u} where
  obj A := OmegaPlusCat.ofEnriched A
  map f := OmegaPlusCat.Hom.mk' (EnrichedOmegaSigma.mapEnrichedFunctor f)
    (isOmegaPlusFunctor_mapEnrichedFunctor f)
  map_id _ := OmegaPlusCat.Hom.ext_fn (funext fun ⟨_, _, _⟩ ↦ rfl)
  map_comp _ _ := OmegaPlusCat.Hom.ext_fn (funext fun ⟨_, _, _⟩ ↦ rfl)

/-- Unfolding equation for `CategoryTheory.enrichedOmegaPlusToOmegaPlus`. -/
lemma enrichedOmegaPlusToOmegaPlus_def :
    enrichedOmegaPlusToOmegaPlus.{u} =
      { obj := fun A ↦ OmegaPlusCat.ofEnriched A, map := enrichedOmegaPlusToOmegaPlus.map,
        map_id := enrichedOmegaPlusToOmegaPlus.map_id,
        map_comp := enrichedOmegaPlusToOmegaPlus.map_comp } := rfl

end CategoryTheory

end EnrichedToOmegaPlus

section OmegaPlusToEnriched

namespace CategoryTheory

open MonoidalCategory

universe u

namespace OmegaPlusCat

/-- Object carrier of $0$-cells $\{u \in X \mid s_0(u) = u\}$ extracted from a bundled
single-sorted $\omega^+$-category `X : OmegaPlusCat.{u}`. -/
@[ext]
structure ZeroCellObj (X : OmegaPlusCat.{u}) : Type u where
  /-- Underlying element in `X`. -/
  val : X
  /-- Proof that `val` is a $0$-cell at level $0$. -/
  isZeroCell : (X.str.level 0).IsZeroCell val

/-- Underlying cell projection of `ZeroCellObj.mk`. -/
@[simp] lemma ZeroCellObj.mk_val {X : OmegaPlusCat.{u}} (x : X)
    (hx : (X.str.level 0).IsZeroCell x) : (ZeroCellObj.mk x hx).val = x := rfl

/-- Every `u : ZeroCellObj X` is fixed by the level-$0$ source map of `X`. -/
lemma ZeroCellObj.src_zero {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) :
    X.str.src 0 u.val = u.val := u.isZeroCell

/-- Every `u : ZeroCellObj X` is fixed by the level-$0$ target map of `X`. -/
lemma ZeroCellObj.tgt_zero {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) :
    X.str.tgt 0 u.val = u.val :=
  ((X.str.level 0).isZeroCell_iff_tgt_eq_self u.val).mp u.isZeroCell

/-- Every `u : ZeroCellObj X` is fixed by the level-$k$ source map of `X` for every
$k \in \mathbb{N}$. -/
lemma ZeroCellObj.src_all {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) (k : ℕ) :
    X.str.src k u.val = u.val :=
  X.str.isNCell_mono (Nat.zero_le k) u.isZeroCell

/-- Every `u : ZeroCellObj X` is fixed by the level-$k$ target map of `X` for every
$k \in \mathbb{N}$. -/
lemma ZeroCellObj.tgt_all {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) (k : ℕ) :
    X.str.tgt k u.val = u.val :=
  ((X.str.level k).isZeroCell_iff_tgt_eq_self u.val).mp (u.src_all k)

/-- Hom-subobject carrier $\{x \in X \mid s_0(x) = u \text{ and } t_0(x) = v\}$ between two
$0$-cells `u, v : ZeroCellObj X`. -/
@[ext]
structure HomSubCarrier (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) : Type u where
  /-- Underlying cell in `X`. -/
  val : X
  /-- Level-$0$ source condition `X.str.src 0 val = u.val`. -/
  src_eq : X.str.src 0 val = u.val
  /-- Level-$0$ target condition `X.str.tgt 0 val = v.val`. -/
  tgt_eq : X.str.tgt 0 val = v.val

/-- Underlying cell projection of `HomSubCarrier.mk`. -/
@[simp] lemma HomSubCarrier.mk_val {X : OmegaPlusCat.{u}} {u v : ZeroCellObj X} (x : X)
    (hs : X.str.src 0 x = u.val) (ht : X.str.tgt 0 x = v.val) :
    (HomSubCarrier.mk x hs ht).val = x := rfl

/-- Shifted single-sorted $1$-category level $n$ on `HomSubCarrier X u v`, induced by level
$n + 1$ of `X`. -/
def homSubLevel (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) (n : ℕ) :
    StreetOneCat (HomSubCarrier X u v) where
  src x := ⟨X.str.src (n + 1) x.val,
    (X.str.src_low_src_high (Nat.zero_lt_succ n) x.val).trans x.src_eq,
    (X.str.tgt_low_src_high (Nat.zero_lt_succ n) x.val).trans x.tgt_eq⟩
  tgt x := ⟨X.str.tgt (n + 1) x.val,
    (X.str.src_low_tgt_high (Nat.zero_lt_succ n) x.val).trans x.src_eq,
    (X.str.tgt_low_tgt_high (Nat.zero_lt_succ n) x.val).trans x.tgt_eq⟩
  comp a b h :=
    have hab : X.str.src (n + 1) a.val = X.str.tgt (n + 1) b.val := congrArg HomSubCarrier.val h
    ⟨X.str.comp (n + 1) a.val b.val hab,
     (X.str.src_low_comp_high (Nat.zero_lt_succ n) hab).trans a.src_eq,
     (X.str.tgt_low_comp_high (Nat.zero_lt_succ n) hab).trans a.tgt_eq⟩
  src_src a := HomSubCarrier.ext (X.str.src_src (n + 1) a.val)
  tgt_src a := HomSubCarrier.ext (X.str.tgt_src (n + 1) a.val)
  tgt_tgt a := HomSubCarrier.ext (X.str.tgt_tgt (n + 1) a.val)
  src_tgt a := HomSubCarrier.ext (X.str.src_tgt (n + 1) a.val)
  src_comp h := HomSubCarrier.ext (X.str.src_comp (n + 1) (congrArg HomSubCarrier.val h))
  tgt_comp_eq h := HomSubCarrier.ext (X.str.tgt_comp_eq (n + 1) (congrArg HomSubCarrier.val h))
  comp_right_id hy h := HomSubCarrier.ext
    (X.str.comp_right_id (n + 1) (congrArg HomSubCarrier.val hy) (congrArg HomSubCarrier.val h))
  comp_left_id hx h := HomSubCarrier.ext
    (X.str.comp_left_id (n + 1) (congrArg HomSubCarrier.val hx) (congrArg HomSubCarrier.val h))
  comp_assoc' hab hbc _ _ := HomSubCarrier.ext
    (X.str.comp_assoc' (n + 1) (congrArg HomSubCarrier.val hab)
      (congrArg HomSubCarrier.val hbc) _ _)

/-- Unfolding equation for `OmegaPlusCat.homSubLevel`. -/
lemma homSubLevel_def (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) (n : ℕ) :
    homSubLevel X u v n =
      { src := (homSubLevel X u v n).src, tgt := (homSubLevel X u v n).tgt,
        comp := (homSubLevel X u v n).comp, src_src := (homSubLevel X u v n).src_src,
        tgt_src := (homSubLevel X u v n).tgt_src, tgt_tgt := (homSubLevel X u v n).tgt_tgt,
        src_tgt := (homSubLevel X u v n).src_tgt, src_comp := (homSubLevel X u v n).src_comp,
        tgt_comp_eq := (homSubLevel X u v n).tgt_comp_eq,
        comp_right_id := (homSubLevel X u v n).comp_right_id,
        comp_left_id := (homSubLevel X u v n).comp_left_id,
        comp_assoc' := (homSubLevel X u v n).comp_assoc' } := rfl

/-- Underlying cell of `(homSubLevel X u v n).src x`. -/
@[simp, grind =] lemma homSubLevel_src_val {X : OmegaPlusCat.{u}} {u v : ZeroCellObj X} (n : ℕ)
    (x : HomSubCarrier X u v) : ((homSubLevel X u v n).src x).val = X.str.src (n + 1) x.val := rfl

/-- Underlying cell of `(homSubLevel X u v n).tgt x`. -/
@[simp, grind =] lemma homSubLevel_tgt_val {X : OmegaPlusCat.{u}} {u v : ZeroCellObj X} (n : ℕ)
    (x : HomSubCarrier X u v) : ((homSubLevel X u v n).tgt x).val = X.str.tgt (n + 1) x.val := rfl

/-- Underlying cell of `(homSubLevel X u v n).comp a b h`. -/
@[simp, grind =] lemma homSubLevel_comp_val {X : OmegaPlusCat.{u}} {u v : ZeroCellObj X} (n : ℕ)
    (a b : HomSubCarrier X u v) (h : (homSubLevel X u v n).src a = (homSubLevel X u v n).tgt b) :
    ((homSubLevel X u v n).comp a b h).val =
      X.str.comp (n + 1) a.val b.val (congrArg HomSubCarrier.val h) := rfl

/-- Shifted single-sorted $\omega^+$-category structure on `HomSubCarrier X u v` using levels
$n + 1$ of `X`. -/
def homSub (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) :
    StreetOmegaPlusCat (HomSubCarrier X u v) where
  level n := homSubLevel X u v n
  twoCat {m n} hmn := by
    rw [isStreetTwoCat_iff_minimal]
    have h2 := X.str.twoCat (Nat.succ_lt_succ hmn)
    refine ⟨fun a ↦ HomSubCarrier.ext (h2.src_high_src_low a.val),
      fun a ↦ HomSubCarrier.ext (h2.src_low_src_high a.val),
      fun a ↦ HomSubCarrier.ext (h2.src_low_tgt_high a.val),
      fun a ↦ HomSubCarrier.ext (h2.tgt_low_src_high a.val),
      fun a ↦ HomSubCarrier.ext (h2.tgt_low_tgt_high a.val),
      fun a b h ↦ ?_, fun a b h ↦ ?_, fun a b c d hab hcd hac ↦ ?_⟩
    · obtain ⟨hc, he⟩ := h2.exists_src_high_comp_low (congrArg HomSubCarrier.val h)
      exact ⟨HomSubCarrier.ext hc, HomSubCarrier.ext he⟩
    · obtain ⟨hc, he⟩ := h2.exists_tgt_high_comp_low (congrArg HomSubCarrier.val h)
      exact ⟨HomSubCarrier.ext hc, HomSubCarrier.ext he⟩
    · have hab' := congrArg HomSubCarrier.val hab
      have hcd' := congrArg HomSubCarrier.val hcd
      have hac' := congrArg HomSubCarrier.val hac
      have hbd' := h2.src_low_eq_tgt_low_of_composable hab' hcd' hac'
      obtain ⟨ho₀, ho₁, heq⟩ := h2.exists_interchange hab' hcd' hac' hbd'
      exact ⟨HomSubCarrier.ext hbd', HomSubCarrier.ext ho₀, HomSubCarrier.ext ho₁,
        HomSubCarrier.ext heq⟩

/-- Unfolding equation for `OmegaPlusCat.homSub`. -/
lemma homSub_def (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) :
    homSub X u v = { level := fun n ↦ homSubLevel X u v n, twoCat := (homSub X u v).twoCat } := rfl

/-- Level-$n$ $1$-category structure of `OmegaPlusCat.homSub X u v`. -/
@[simp, grind =] lemma homSub_level (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) (n : ℕ) :
    (homSub X u v).level n = homSubLevel X u v n := rfl

/-- Underlying cell of `(homSub X u v).src n x`. -/
@[simp, grind =] lemma homSub_src_val {X : OmegaPlusCat.{u}} {u v : ZeroCellObj X} (n : ℕ)
    (x : HomSubCarrier X u v) : ((homSub X u v).src n x).val = X.str.src (n + 1) x.val := rfl

/-- Underlying cell of `(homSub X u v).tgt n x`. -/
@[simp, grind =] lemma homSub_tgt_val {X : OmegaPlusCat.{u}} {u v : ZeroCellObj X} (n : ℕ)
    (x : HomSubCarrier X u v) : ((homSub X u v).tgt n x).val = X.str.tgt (n + 1) x.val := rfl

/-- Underlying cell of `(homSub X u v).comp n a b h`. -/
@[simp, grind =] lemma homSub_comp_val {X : OmegaPlusCat.{u}} {u v : ZeroCellObj X} (n : ℕ)
    (a b : HomSubCarrier X u v) (h : (homSub X u v).src n a = (homSub X u v).tgt n b) :
    ((homSub X u v).comp n a b h).val =
      X.str.comp (n + 1) a.val b.val (congrArg HomSubCarrier.val h) := rfl

/-- Bundled hom-$\omega^+$-category $\mathcal{E}(X)(u, v)$ between two $0$-cells of `X`. -/
def homSubObj (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) : OmegaPlusCat.{u} :=
  OmegaPlusCat.of (HomSubCarrier X u v) (homSub X u v)

/-- Unfolding equation for `OmegaPlusCat.homSubObj`. -/
lemma homSubObj_def (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) :
    homSubObj X u v = OmegaPlusCat.of (HomSubCarrier X u v) (homSub X u v) := rfl

/-- Underlying carrier type of `OmegaPlusCat.homSubObj X u v`. -/
@[simp, grind =] lemma homSubObj_carrier (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) :
    (homSubObj X u v).Carrier = HomSubCarrier X u v := rfl

/-- Underlying $\omega^+$-category structure of `OmegaPlusCat.homSubObj X u v`. -/
@[simp, grind =] lemma homSubObj_str (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) :
    (homSubObj X u v).str = homSub X u v := rfl

/-- Underlying element of `homSubObj X u u` corresponding to `u : ZeroCellObj X`. -/
def homSubIdElem {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) : HomSubCarrier X u u :=
  ⟨u.val, u.src_zero, u.tgt_zero⟩

/-- Unfolding equation for `OmegaPlusCat.homSubIdElem`. -/
lemma homSubIdElem_def {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) :
    homSubIdElem u = ⟨u.val, u.src_zero, u.tgt_zero⟩ := rfl

/-- Underlying cell of `OmegaPlusCat.homSubIdElem u`. -/
@[simp, grind =] lemma homSubIdElem_val {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) :
    (homSubIdElem u).val = u.val := rfl

/-- Enriched identity morphism $\mathbf{1} \to \mathcal{E}(X)(u, u)$ sending $\star \mapsto u$. -/
def homSubId {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) :
    chosenTerminal.{u} ⟶ homSubObj X u u :=
  Hom.mk' (fun _ ↦ homSubIdElem u)
    ((isOmegaPlusFunctor_iff chosenTerminal.str (homSubObj X u u).str _).mpr fun n ↦
      (isStreetOneFunctor_iff _ _ _).mpr
        ⟨fun _ ↦ HomSubCarrier.ext (u.src_all (n + 1)).symm,
         fun _ ↦ HomSubCarrier.ext (u.tgt_all (n + 1)).symm,
         fun _ _ _ ↦ ⟨HomSubCarrier.ext ((u.src_all (n + 1)).trans (u.tgt_all (n + 1)).symm),
           HomSubCarrier.ext (X.str.comp_left_id (n + 1) (u.src_all (n + 1)) _).symm⟩⟩)

/-- Unfolding equation for `OmegaPlusCat.homSubId`. -/
lemma homSubId_def {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) :
    homSubId u =
      Hom.mk' (X := chosenTerminal.{u}) (Y := homSubObj X u u)
        (fun _ ↦ homSubIdElem u) (homSubId u).isFunctor := rfl

/-- Underlying cell of `(homSubId u).fn p`. -/
@[simp, grind =] lemma homSubId_fn_val {X : OmegaPlusCat.{u}} (u : ZeroCellObj X)
    (p : PUnit.{u + 1}) : ((homSubId u).fn p).val = u.val := rfl

/-- Underlying map of enriched composition $\mathcal{E}(X)(u, v) \times \mathcal{E}(X)(v, w) \to
\mathcal{E}(X)(u, w)$ given by $(x, y) \mapsto y *_0 x$. -/
def homSubCompMap {X : OmegaPlusCat.{u}} {u v w : ZeroCellObj X}
    (p : HomSubCarrier X u v × HomSubCarrier X v w) : HomSubCarrier X u w :=
  ⟨X.str.comp 0 p.2.val p.1.val (p.2.src_eq.trans p.1.tgt_eq.symm),
   (X.str.src_comp 0 _).trans p.1.src_eq, (X.str.tgt_comp_eq 0 _).trans p.2.tgt_eq⟩

/-- Unfolding equation for `OmegaPlusCat.homSubCompMap`. -/
lemma homSubCompMap_def {X : OmegaPlusCat.{u}} {u v w : ZeroCellObj X}
    (p : HomSubCarrier X u v × HomSubCarrier X v w) :
    homSubCompMap p =
      ⟨X.str.comp 0 p.2.val p.1.val (p.2.src_eq.trans p.1.tgt_eq.symm),
       (X.str.src_comp 0 _).trans p.1.src_eq, (X.str.tgt_comp_eq 0 _).trans p.2.tgt_eq⟩ := rfl

/-- Underlying cell of `OmegaPlusCat.homSubCompMap p`. -/
@[simp, grind =] lemma homSubCompMap_val {X : OmegaPlusCat.{u}} {u v w : ZeroCellObj X}
    (p : HomSubCarrier X u v × HomSubCarrier X v w) :
    (homSubCompMap p).val = X.str.comp 0 p.2.val p.1.val (p.2.src_eq.trans p.1.tgt_eq.symm) := rfl

/-- Level-$0$ composition `homSubCompMap` is an $\omega^+$-functor from the product of shifted
hom-$\omega^+$-categories `(homSub X u v).prod (homSub X v w)` to `homSub X u w`. -/
lemma isOmegaPlusFunctor_homSubCompMap {X : OmegaPlusCat.{u}} (u v w : ZeroCellObj X) :
    IsOmegaPlusFunctor ((homSub X u v).prod (homSub X v w)) (homSub X u w) homSubCompMap := by
  rw [isOmegaPlusFunctor_iff]; intro n
  have h2 := X.str.twoCat (Nat.zero_lt_succ n)
  rw [isStreetOneFunctor_iff]
  refine ⟨fun ⟨x, y⟩ ↦ ?_, fun ⟨x, y⟩ ↦ ?_, fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ ?_⟩
  · have hs : (X.str.level 0).src ((X.str.level (n + 1)).src y.val) =
        (X.str.level 0).tgt ((X.str.level (n + 1)).src x.val) :=
      (h2.src_low_src_high y.val).trans
        ((y.src_eq.trans x.tgt_eq.symm).trans (h2.tgt_low_src_high x.val).symm)
    exact HomSubCarrier.ext (h2.src_high_comp_low (y.src_eq.trans x.tgt_eq.symm) hs).symm
  · have ht : (X.str.level 0).src ((X.str.level (n + 1)).tgt y.val) =
        (X.str.level 0).tgt ((X.str.level (n + 1)).tgt x.val) :=
      (h2.src_low_tgt_high y.val).trans
        ((y.src_eq.trans x.tgt_eq.symm).trans (h2.tgt_low_tgt_high x.val).symm)
    exact HomSubCarrier.ext (h2.tgt_high_comp_low (y.src_eq.trans x.tgt_eq.symm) ht).symm
  · have hx : X.str.src (n + 1) x₁.val = X.str.tgt (n + 1) x₂.val :=
      congrArg HomSubCarrier.val (_root_.congrArg _root_.Prod.fst h)
    have hy : X.str.src (n + 1) y₁.val = X.str.tgt (n + 1) y₂.val :=
      congrArg HomSubCarrier.val (_root_.congrArg _root_.Prod.snd h)
    obtain ⟨_, ho₁, heq⟩ := h2.exists_interchange hy hx
      (y₁.src_eq.trans x₁.tgt_eq.symm) (y₂.src_eq.trans x₂.tgt_eq.symm)
    exact ⟨HomSubCarrier.ext ho₁, HomSubCarrier.ext heq⟩

/-- Enriched composition morphism $\mathcal{E}(X)(u, v) \otimes \mathcal{E}(X)(v, w) \to
\mathcal{E}(X)(u, w)$. -/
def homSubComp {X : OmegaPlusCat.{u}} (u v w : ZeroCellObj X) :
    (homSubObj X u v ⊗ homSubObj X v w) ⟶ homSubObj X u w :=
  Hom.mk' homSubCompMap (isOmegaPlusFunctor_homSubCompMap u v w)

/-- Unfolding equation for `OmegaPlusCat.homSubComp`. -/
lemma homSubComp_def {X : OmegaPlusCat.{u}} (u v w : ZeroCellObj X) :
    homSubComp u v w =
      Hom.mk' (X := homSubObj X u v ⊗ homSubObj X v w) (Y := homSubObj X u w)
        homSubCompMap (isOmegaPlusFunctor_homSubCompMap u v w) := rfl

/-- Underlying cell of `(homSubComp u v w).fn (x, y)`. -/
@[simp, grind =] lemma homSubComp_fn_val {X : OmegaPlusCat.{u}} (u v w : ZeroCellObj X)
    (x : HomSubCarrier X u v) (y : HomSubCarrier X v w) :
    ((homSubComp u v w).fn (x, y)).val =
      X.str.comp 0 y.val x.val (y.src_eq.trans x.tgt_eq.symm) := rfl

/-- Canonical `EnrichedCategory OmegaPlusCat.{u}` structure on the $0$-cells `ZeroCellObj X` of a
single-sorted $\omega^+$-category `X`. -/
instance instEnrichedCategoryZeroCellObj (X : OmegaPlusCat.{u}) :
    EnrichedCategory OmegaPlusCat.{u} (ZeroCellObj X) where
  Hom u v := homSubObj X u v
  id u := homSubId u
  comp u v w := homSubComp u v w
  id_comp _ _ := Hom.ext_fn (funext fun _ ↦ HomSubCarrier.ext
    (X.str.comp_right_id 0 (ZeroCellObj.tgt_zero _) _))
  comp_id _ _ := Hom.ext_fn (funext fun _ ↦ HomSubCarrier.ext
    (X.str.comp_left_id 0 (ZeroCellObj.src_zero _) _))
  assoc _ _ _ _ := Hom.ext_fn (funext fun ⟨x, y, z⟩ ↦ HomSubCarrier.ext
    (X.str.comp_assoc' 0 (z.src_eq.trans y.tgt_eq.symm) (y.src_eq.trans x.tgt_eq.symm) _ _))

/-- Enriched hom-object between `u, v : ZeroCellObj X` reduces to `homSubObj X u v`. -/
@[simp, defeq, grind =] lemma zeroCellObj_eHom (X : OmegaPlusCat.{u}) (u v : ZeroCellObj X) :
    (u ⟶[OmegaPlusCat.{u}] v) = homSubObj X u v := rfl

/-- Enriched identity morphism on `u : ZeroCellObj X` reduces to `homSubId u`. -/
@[simp, defeq, grind =] lemma zeroCellObj_eId {X : OmegaPlusCat.{u}} (u : ZeroCellObj X) :
    eId OmegaPlusCat.{u} u = homSubId u := rfl

/-- Enriched composition on `ZeroCellObj X` reduces to `homSubComp u v w`. -/
@[simp, defeq, grind =] lemma zeroCellObj_eComp {X : OmegaPlusCat.{u}} (u v w : ZeroCellObj X) :
    eComp OmegaPlusCat.{u} u v w = homSubComp u v w := rfl

/-- Action of an $\omega^+$-functor `F : X ⟶ Y` on $0$-cells. -/
def mapZeroCellObj {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y) (u : ZeroCellObj X) : ZeroCellObj Y :=
  ⟨F.fn u.val, (F.isFunctor 0).map_isZeroCell u.isZeroCell⟩

/-- Unfolding equation for `OmegaPlusCat.mapZeroCellObj`. -/
lemma mapZeroCellObj_def {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y) (u : ZeroCellObj X) :
    mapZeroCellObj F u = ⟨F.fn u.val, (F.isFunctor 0).map_isZeroCell u.isZeroCell⟩ := rfl

/-- Underlying cell of `OmegaPlusCat.mapZeroCellObj F u`. -/
@[simp, grind =] lemma mapZeroCellObj_val {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y) (u : ZeroCellObj X) :
    (mapZeroCellObj F u).val = F.fn u.val := rfl

/-- Action of an $\omega^+$-functor `F : X ⟶ Y` on hom-subobject carriers. -/
def mapHomSubCarrier {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y) {u v : ZeroCellObj X}
    (x : HomSubCarrier X u v) : HomSubCarrier Y (mapZeroCellObj F u) (mapZeroCellObj F v) :=
  ⟨F.fn x.val, (F.isFunctor.map_src 0 x.val).symm.trans (congrArg F.fn x.src_eq),
   (F.isFunctor.map_tgt 0 x.val).symm.trans (congrArg F.fn x.tgt_eq)⟩

/-- Unfolding equation for `OmegaPlusCat.mapHomSubCarrier`. -/
lemma mapHomSubCarrier_def {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y) {u v : ZeroCellObj X}
    (x : HomSubCarrier X u v) :
    mapHomSubCarrier F x =
      ⟨F.fn x.val, (F.isFunctor.map_src 0 x.val).symm.trans (congrArg F.fn x.src_eq),
       (F.isFunctor.map_tgt 0 x.val).symm.trans (congrArg F.fn x.tgt_eq)⟩ := rfl

/-- Underlying cell of `OmegaPlusCat.mapHomSubCarrier F x`. -/
@[simp, grind =] lemma mapHomSubCarrier_val {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y)
    {u v : ZeroCellObj X} (x : HomSubCarrier X u v) :
    (mapHomSubCarrier F x).val = F.fn x.val := rfl

/-- Enriched functor `ZeroCellObj X ⟶ ZeroCellObj Y` induced by an $\omega^+$-functor
`F : X ⟶ Y`. -/
def toEnrichedFunctor {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y) :
    EnrichedFunctor OmegaPlusCat.{u} (ZeroCellObj X) (ZeroCellObj Y) where
  obj := mapZeroCellObj F
  map u v := Hom.mk' (mapHomSubCarrier F (u := u) (v := v))
    ((isOmegaPlusFunctor_iff (homSubObj X u v).str _ _).mpr fun n ↦
      (isStreetOneFunctor_iff _ _ _).mpr
        ⟨fun x ↦ HomSubCarrier.ext (F.isFunctor.map_src (n + 1) x.val),
         fun x ↦ HomSubCarrier.ext (F.isFunctor.map_tgt (n + 1) x.val),
         fun a b h ↦ by
           obtain ⟨hc, he⟩ := (F.isFunctor (n + 1)).exists_map_comp (congrArg HomSubCarrier.val h)
           exact ⟨HomSubCarrier.ext hc, HomSubCarrier.ext he⟩⟩)
  map_id _ := Hom.ext_fn (funext fun _ ↦ HomSubCarrier.ext rfl)
  map_comp _ _ _ := Hom.ext_fn (funext fun ⟨x, y⟩ ↦ HomSubCarrier.ext
    (F.isFunctor.map_comp 0 (y.src_eq.trans x.tgt_eq.symm) _))

/-- Unfolding equation for `OmegaPlusCat.toEnrichedFunctor`. -/
lemma toEnrichedFunctor_def {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y) :
    toEnrichedFunctor F =
      { obj := mapZeroCellObj F, map := (toEnrichedFunctor F).map,
        map_id := (toEnrichedFunctor F).map_id, map_comp := (toEnrichedFunctor F).map_comp } := rfl

/-- Object action of `OmegaPlusCat.toEnrichedFunctor F`. -/
@[simp, grind =] lemma toEnrichedFunctor_obj {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y)
    (u : ZeroCellObj X) : (toEnrichedFunctor F).obj u = mapZeroCellObj F u := rfl

/-- Underlying cell evaluation of `(OmegaPlusCat.toEnrichedFunctor F).map u v`. -/
@[simp, grind =] lemma toEnrichedFunctor_map_fn_val {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y)
    (u v : ZeroCellObj X) (x : HomSubCarrier X u v) :
    (((toEnrichedFunctor F).map u v).fn x).val = F.fn x.val := rfl

end OmegaPlusCat

/-- Canonical functor $\mathcal{E} : \omega^+\text{-}\mathbf{Cat} \to
(\omega^+\text{-}\mathbf{Cat})\text{-}\mathbf{Cat}$ sending a single-sorted $\omega^+$-category `X`
to its $0$-cell-indexed `OmegaPlusCat.{u}`-enriched category `OmegaPlusCat.ZeroCellObj X`. -/
def omegaPlusToEnrichedOmegaPlus :
    OmegaPlusCat.{u} ⥤ EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u} where
  obj X := EnrichedCat.of OmegaPlusCat.{u} (OmegaPlusCat.ZeroCellObj X)
  map F := OmegaPlusCat.toEnrichedFunctor F
  map_id X := EnrichedFunctor.ext OmegaPlusCat.{u} (fun _ ↦ OmegaPlusCat.ZeroCellObj.ext rfl)
    (fun u v ↦ OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ by
      cases (OmegaPlusCat.ZeroCellObj.ext rfl : (OmegaPlusCat.toEnrichedFunctor (𝟙 X)).obj u = u)
      cases (OmegaPlusCat.ZeroCellObj.ext rfl : (OmegaPlusCat.toEnrichedFunctor (𝟙 X)).obj v = v)
      rfl))
  map_comp {_ _ _} F G := EnrichedFunctor.ext OmegaPlusCat.{u}
    (fun _ ↦ OmegaPlusCat.ZeroCellObj.ext rfl)
    (fun u v ↦ OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ by
      cases (OmegaPlusCat.ZeroCellObj.ext rfl : (OmegaPlusCat.toEnrichedFunctor (F ≫ G)).obj u =
        (OmegaPlusCat.toEnrichedFunctor G).obj ((OmegaPlusCat.toEnrichedFunctor F).obj u))
      cases (OmegaPlusCat.ZeroCellObj.ext rfl : (OmegaPlusCat.toEnrichedFunctor (F ≫ G)).obj v =
        (OmegaPlusCat.toEnrichedFunctor G).obj ((OmegaPlusCat.toEnrichedFunctor F).obj v))
      rfl))

/-- Unfolding equation for `CategoryTheory.omegaPlusToEnrichedOmegaPlus`. -/
lemma omegaPlusToEnrichedOmegaPlus_def :
    omegaPlusToEnrichedOmegaPlus.{u} =
      { obj := fun X ↦ EnrichedCat.of OmegaPlusCat.{u} (OmegaPlusCat.ZeroCellObj X),
        map := fun F ↦ OmegaPlusCat.toEnrichedFunctor F,
        map_id := omegaPlusToEnrichedOmegaPlus.map_id,
        map_comp := omegaPlusToEnrichedOmegaPlus.map_comp } := rfl

/-- Object action of `CategoryTheory.omegaPlusToEnrichedOmegaPlus`. -/
@[simp, grind =] lemma omegaPlusToEnrichedOmegaPlus_obj (X : OmegaPlusCat.{u}) :
    omegaPlusToEnrichedOmegaPlus.obj X =
      EnrichedCat.of OmegaPlusCat.{u} (OmegaPlusCat.ZeroCellObj X) := rfl

/-- Morphism action of `CategoryTheory.omegaPlusToEnrichedOmegaPlus`. -/
@[simp, grind =] lemma omegaPlusToEnrichedOmegaPlus_map {X Y : OmegaPlusCat.{u}} (F : X ⟶ Y) :
    omegaPlusToEnrichedOmegaPlus.map F = OmegaPlusCat.toEnrichedFunctor F := rfl

end CategoryTheory

end OmegaPlusToEnriched
