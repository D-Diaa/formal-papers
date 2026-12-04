module

public import PaperLib.CategoryTheory.Functor.DiscreteProfinite
public import PaperLib.GroupTheory.PGroup.ElemAbelian

/-!
# Representation Presheaves and the Quillen Coend

Building on `PaperLib.GroupTheory.PGroup.ElemAbelian` and
`PaperLib.CategoryTheory.Functor.DiscreteProfinite`, this module defines the finite set
$\mathrm{Rep}_p(V, G)$ of $G$-conjugacy classes of homomorphisms
$\mathrm{Multiplicative}\,V \to^* G$ and assembles the profinite representation presheaf
$\mathrm{Rep}(-, G)$ on `(FGModuleCat (ZMod p))ᵒᵖ`.
For any finite-set presheaf $F$ on $\mathcal{A}_p(G)$, we construct the Quillen coend profinite
presheaf $\int_{\mathcal{A}_p(G)} F$, establish its universal cowedge bijection, and prove the
canonical Quillen colimit isomorphism
$\int_{\mathcal{A}_p(G)} \underline{\ast} \cong \mathrm{Rep}(-, G)$.

## Main declarations

- `QuillenCategory.conjSetoid`, `QuillenCategory.Rep`, `QuillenCategory.repMk`,
  `QuillenCategory.repLift`, `QuillenCategory.repMap`, `CategoryTheory.repPresheaf`:
  conjugacy classes of homomorphisms $\mathrm{Multiplicative}\,V \to^* G$ and the profinite
  representation presheaf $\mathrm{Rep}(-, G)$.
- `QuillenCategory.CoendQuot`, `QuillenCategory.coendMk`, `QuillenCategory.coendLift`,
  `CategoryTheory.quillenCoend`: the Quillen coend profinite presheaf $\int_{\mathcal{A}_p(G)} F$.
- `CategoryTheory.IsQuillenCowedge`, `CategoryTheory.quillenCoendDesc`,
  `CategoryTheory.quillenCoendDesc_unique`, `CategoryTheory.quillenCoendHomEquiv`: universal
  cowedge property of `CategoryTheory.quillenCoend`.
- `CategoryTheory.quillenCoendConstToRepPresheaf`, `CategoryTheory.repPresheafToQuillenCoendConst`,
  `CategoryTheory.quillenCoendConstIsoRepPresheaf`: canonical natural isomorphism
  $\int_{\mathcal{A}_p(G)} \underline{\ast} \cong \mathrm{Rep}(-, G)$.
-/

@[expose] public section

open CategoryTheory Opposite

/-! ### 1. Representation Presheaf $\mathrm{Rep}(-, G)$ -/

section RepPresheafSection

universe v u

namespace QuillenCategory

/-- Conjugacy equivalence relation on group homomorphisms `Multiplicative V →* G`. -/
@[instance_reducible]
def conjSetoid (V : Type v) [AddCommGroup V] (G : Type u) [Group G] :
    Setoid (Multiplicative V →* G) where
  r φ₁ φ₂ := ∃ g : G, ∀ x : Multiplicative V, φ₂ x = g * φ₁ x * g⁻¹
  iseqv :=
    ⟨fun _ ↦ ⟨1, fun x ↦ by simp⟩,
     fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun x ↦ by rw [hg x]; group⟩,
     fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, fun x ↦ by rw [hg₂ x, hg₁ x]; group⟩⟩

lemma conjSetoid_rel_iff (V : Type v) [AddCommGroup V]
    (G : Type u) [Group G] (φ₁ φ₂ : Multiplicative V →* G) :
    (conjSetoid V G).r φ₁ φ₂ ↔ ∃ g : G, ∀ x : Multiplicative V, φ₂ x = g * φ₁ x * g⁻¹ :=
  Iff.rfl

/-- Set $\mathrm{Rep}(V, G)$ of $G$-conjugacy classes of homomorphisms `Multiplicative V →* G`. -/
def Rep (V : Type v) [AddCommGroup V] (G : Type u) [Group G] :
    Type (max v u) :=
  Quotient (conjSetoid V G)

lemma rep_def (V : Type v) [AddCommGroup V] (G : Type u) [Group G] :
    Rep V G = Quotient (conjSetoid V G) := rfl

/-- Conjugacy class constructor `QuillenCategory.repMk` in `Rep V G`. -/
def repMk {V : Type v} [AddCommGroup V] {G : Type u} [Group G]
    (φ : Multiplicative V →* G) : Rep V G :=
  Quotient.mk (conjSetoid V G) φ

lemma repMk_def {V : Type v} [AddCommGroup V] {G : Type u} [Group G]
    (φ : Multiplicative V →* G) :
    repMk φ = Quotient.mk (conjSetoid V G) φ := rfl

@[simp, grind =]
lemma repMk_eq_iff {V : Type v} [AddCommGroup V] {G : Type u}
    [Group G] {φ₁ φ₂ : Multiplicative V →* G} :
    repMk φ₁ = repMk φ₂ ↔
      ∃ g : G, ∀ x : Multiplicative V, φ₂ x = g * φ₁ x * g⁻¹ :=
  Quotient.eq (r := conjSetoid V G)

/-- Descent out of `Rep V G` for conjugation-invariant functions. -/
def repLift {V : Type v} [AddCommGroup V] {G : Type u} [Group G]
    {α : Type*} (f : (Multiplicative V →* G) → α)
    (hf : ∀ φ₁ φ₂ : Multiplicative V →* G,
      (∃ g : G, ∀ x : Multiplicative V, φ₂ x = g * φ₁ x * g⁻¹) → f φ₁ = f φ₂) :
    Rep V G → α :=
  Quotient.lift (s := conjSetoid V G) f hf

@[simp, grind =]
lemma repLift_repMk {V : Type v} [AddCommGroup V] {G : Type u}
    [Group G] {α : Type*} (f : (Multiplicative V →* G) → α)
    (hf : ∀ φ₁ φ₂, (∃ g : G, ∀ x, φ₂ x = g * φ₁ x * g⁻¹) → f φ₁ = f φ₂)
    (φ : Multiplicative V →* G) :
    repLift f hf (repMk φ) = f φ := rfl

/-- Finiteness of `Rep V G` when `V` and `G` are finite. -/
instance instFiniteRep {V : Type v} [AddCommGroup V] [Finite V] (G : Type u) [Group G]
    [Finite G] : Finite (Rep V G) := by
  have : Finite (Multiplicative V) := ‹Finite V›
  have : Finite (Multiplicative V →* G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Quotient.finite (conjSetoid V G)

/-- Finiteness of `Rep ↥W G` for `W : FGModuleCat (ZMod p)` and finite `G`. -/
instance instFiniteRepFGModuleCat {p : ℕ} [Fact p.Prime] (W : FGModuleCat.{v} (ZMod p))
    (G : Type u) [Group G] [Finite G] : Finite (Rep ↥W G) := by
  have : Finite ↥W := Module.finite_of_finite (ZMod p)
  exact instFiniteRep G

/-- Pullback of a multiplicative homomorphism along `u : V₁ →ₗ[ZMod p] V₂`. -/
def precompLinear {p : ℕ} {V₁ V₂ : Type v} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] {G : Type u} [Group G]
    (u : V₁ →ₗ[ZMod p] V₂) (φ : Multiplicative V₂ →* G) : Multiplicative V₁ →* G where
  toFun x := φ (Multiplicative.ofAdd (u (Multiplicative.toAdd x)))
  map_one' := by rw [toAdd_one, map_zero, ofAdd_zero, map_one]
  map_mul' x y := by rw [toAdd_mul, map_add, ofAdd_add, map_mul]

@[simp, grind =]
lemma precompLinear_apply {p : ℕ} {V₁ V₂ : Type v} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] {G : Type u} [Group G]
    (u : V₁ →ₗ[ZMod p] V₂) (φ : Multiplicative V₂ →* G) (x : Multiplicative V₁) :
    precompLinear u φ x = φ (Multiplicative.ofAdd (u (Multiplicative.toAdd x))) := rfl

/-- Contravariant pullback map `Rep V₂ G → Rep V₁ G` along `u : V₁ →ₗ[ZMod p] V₂`. -/
def repMap (p : ℕ) (G : Type u) [Group G] {V₁ V₂ : Type v} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] (u : V₁ →ₗ[ZMod p] V₂) :
    Rep V₂ G → Rep V₁ G :=
  repLift (fun φ ↦ repMk (precompLinear u φ))
    fun _ _ ⟨g, hg⟩ ↦ repMk_eq_iff.mpr ⟨g, fun x ↦
      hg (Multiplicative.ofAdd (u (Multiplicative.toAdd x)))⟩

@[simp, grind =]
lemma repMap_repMk (p : ℕ) (G : Type u) [Group G] {V₁ V₂ : Type v} [AddCommGroup V₁]
    [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂] (u : V₁ →ₗ[ZMod p] V₂)
    (φ : Multiplicative V₂ →* G) :
    repMap p G u (repMk φ) = repMk (precompLinear u φ) := rfl

end QuillenCategory

namespace CategoryTheory

/-- Profinite representation presheaf $\mathrm{Rep}(-, G)$ sending $V$ to the finite discrete
profinite space of $G$-conjugacy classes of homomorphisms `Multiplicative V →* G`. -/
def repPresheaf (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ Profinite.{max v u} where
  obj V := discreteFiniteProfinite (QuillenCategory.Rep ↥(unop V) G)
  map f := discreteFiniteProfiniteHom (QuillenCategory.repMap p G f.unop.hom.hom)
  map_id _ := by
    ext q
    exact Quotient.inductionOn q fun _ ↦
      congrArg (QuillenCategory.repMk) (MonoidHom.ext fun _ ↦ rfl)
  map_comp _ _ := by
    ext q
    exact Quotient.inductionOn q fun _ ↦
      congrArg (QuillenCategory.repMk) (MonoidHom.ext fun _ ↦ rfl)

lemma repPresheaf_obj_coe (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime]
    (V : FGModuleCat.{v} (ZMod p)) :
    ((repPresheaf p G).obj (op V) : Type (max v u)) = QuillenCategory.Rep ↥V G := rfl

@[simp, grind =]
lemma repPresheaf_map_repMk (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime]
    {V₁ V₂ : FGModuleCat.{v} (ZMod p)} (f : V₁ ⟶ V₂) (φ : Multiplicative ↥V₂ →* G) :
    (repPresheaf p G).map f.op
      (QuillenCategory.repMk φ : (repPresheaf p G).obj (op V₂)) =
      (QuillenCategory.repMk (QuillenCategory.precompLinear f.hom.hom φ) :
        (repPresheaf p G).obj (op V₁)) := rfl

lemma repPresheaf_map_repMk_eq_iff (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime]
    {V₁ V₂ : FGModuleCat.{v} (ZMod p)} (f : V₁ ⟶ V₂) (φ₁ φ₂ : Multiplicative ↥V₂ →* G) :
    (repPresheaf p G).map f.op
        (QuillenCategory.repMk φ₁ : (repPresheaf p G).obj (op V₂)) =
      (repPresheaf p G).map f.op
        (QuillenCategory.repMk φ₂ : (repPresheaf p G).obj (op V₂)) ↔
      ∃ g : G, ∀ x : Multiplicative ↥V₁,
        φ₂ (Multiplicative.ofAdd (f.hom.hom (Multiplicative.toAdd x))) =
          g * φ₁ (Multiplicative.ofAdd (f.hom.hom (Multiplicative.toAdd x))) * g⁻¹ := by
  rw [repPresheaf_map_repMk, repPresheaf_map_repMk]
  exact QuillenCategory.repMk_eq_iff

end CategoryTheory

end RepPresheafSection

/-! ### 2. The Quillen Coend $\int_{\mathcal{A}_p(G)} F$ and Colimit Isomorphism -/

section QuillenCoendSection

universe w v u

namespace QuillenCategory

/-- Sections of a constant finite-valued presheaf on `(QuillenCategory p G)ᵒᵖ` are finite. -/
instance instFiniteFunctorConstObj (p : ℕ) (G : Type u) [Group G] (α : Type w) [Finite α]
    (E : QuillenCategory p G) :
    Finite (((Functor.const (QuillenCategory p G)ᵒᵖ).obj α).obj (op E)) :=
  ‹Finite α›

/-- Raw sigma carrier `(E : QuillenCategory p G) × F.obj (op E) × (V →ₗ Additive E.subgroup)`
underlying the Quillen coend at $V$. -/
abbrev CoendRaw (p : ℕ) (G : Type u) [Group G] (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w)
    (V : Type v) [AddCommGroup V] [Module (ZMod p) V] : Type (max w v u) :=
  (E : QuillenCategory p G) × F.obj (op E) × (V →ₗ[ZMod p] Additive ↥E.subgroup)

/-- Elementary generating step `⟨E₂, y, j ∘ f⟩ ~ ⟨E₁, F.map j.op y, f⟩` of the Quillen coend
equivalence relation along a morphism `j : E₁ ⟶ E₂` in `QuillenCategory p G`. -/
def CoendStep (p : ℕ) (G : Type u) [Group G] (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w)
    (V : Type v) [AddCommGroup V] [Module (ZMod p) V] (q₁ q₂ : CoendRaw p G F V) : Prop :=
  ∃ (E₁ E₂ : QuillenCategory p G) (j : E₁ ⟶ E₂) (y : F.obj (op E₂))
    (f : V →ₗ[ZMod p] Additive ↥E₁.subgroup),
    q₁ = ⟨E₂, y, j.toLinearMap.comp f⟩ ∧ q₂ = ⟨E₁, F.map j.op y, f⟩

/-- Equivalence relation generated by `QuillenCategory.CoendStep`. -/
@[instance_reducible]
def coendSetoid (p : ℕ) (G : Type u) [Group G] (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w)
    (V : Type v) [AddCommGroup V] [Module (ZMod p) V] : Setoid (CoendRaw p G F V) :=
  Relation.EqvGen.setoid (CoendStep p G F V)

/-- Quotient set of `CoendRaw p G F V` modulo `QuillenCategory.coendSetoid`. -/
def CoendQuot (p : ℕ) (G : Type u) [Group G] (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w)
    (V : Type v) [AddCommGroup V] [Module (ZMod p) V] : Type (max w v u) :=
  Quotient (coendSetoid p G F V)

/-- Quotient class constructor `coendMk` for `QuillenCategory.CoendQuot`. -/
def coendMk {p : ℕ} {G : Type u} [Group G] {F : (QuillenCategory p G)ᵒᵖ ⥤ Type w}
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    (E : QuillenCategory p G) (y : F.obj (op E))
    (f : V →ₗ[ZMod p] Additive ↥E.subgroup) : CoendQuot p G F V :=
  Quotient.mk (coendSetoid p G F V) ⟨E, y, f⟩

lemma coendMk_def {p : ℕ} {G : Type u} [Group G] {F : (QuillenCategory p G)ᵒᵖ ⥤ Type w}
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    (E : QuillenCategory p G) (y : F.obj (op E))
    (f : V →ₗ[ZMod p] Additive ↥E.subgroup) :
    coendMk (F := F) E y f = Quotient.mk (coendSetoid p G F V) ⟨E, y, f⟩ := rfl

/-- Fundamental coend identification `[E₂, y, j ∘ f] = [E₁, F.map j.op y, f]` for `j : E₁ ⟶ E₂`. -/
theorem coendMk_comp_eq {p : ℕ} {G : Type u} [Group G] {F : (QuillenCategory p G)ᵒᵖ ⥤ Type w}
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {E₁ E₂ : QuillenCategory p G} (j : E₁ ⟶ E₂) (y : F.obj (op E₂))
    (f : V →ₗ[ZMod p] Additive ↥E₁.subgroup) :
    coendMk (F := F) E₂ y (j.toLinearMap.comp f) = coendMk (F := F) E₁ (F.map j.op y) f :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨E₁, E₂, j, y, f, rfl, rfl⟩)

/-- Universal descent out of `CoendQuot p G F V` for any Quillen-morphism-invariant family. -/
def coendLift {p : ℕ} {G : Type u} [Group G] {F : (QuillenCategory p G)ᵒᵖ ⥤ Type w}
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V] {α : Type*}
    (ω : ∀ E : QuillenCategory p G, F.obj (op E) → (V →ₗ[ZMod p] Additive ↥E.subgroup) → α)
    (hω : ∀ {E₁ E₂ : QuillenCategory p G} (j : E₁ ⟶ E₂) (y : F.obj (op E₂))
      (f : V →ₗ[ZMod p] Additive ↥E₁.subgroup),
      ω E₂ y (j.toLinearMap.comp f) = ω E₁ (F.map j.op y) f) :
    CoendQuot p G F V → α :=
  Quotient.lift (s := coendSetoid p G F V) (fun q ↦ ω q.1 q.2.1 q.2.2) fun _ _ hab ↦ by
    induction hab with
    | rel _ _ h => rcases h with ⟨_, _, j, y, f, rfl, rfl⟩; exact hω j y f
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp, grind =]
lemma coendLift_coendMk {p : ℕ} {G : Type u} [Group G] {F : (QuillenCategory p G)ᵒᵖ ⥤ Type w}
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V] {α : Type*}
    (ω : ∀ E : QuillenCategory p G, F.obj (op E) → (V →ₗ[ZMod p] Additive ↥E.subgroup) → α)
    (hω : ∀ {E₁ E₂ : QuillenCategory p G} (j : E₁ ⟶ E₂) (y : F.obj (op E₂))
      (f : V →ₗ[ZMod p] Additive ↥E₁.subgroup),
      ω E₂ y (j.toLinearMap.comp f) = ω E₁ (F.map j.op y) f)
    (E : QuillenCategory p G) (y : F.obj (op E)) (f : V →ₗ[ZMod p] Additive ↥E.subgroup) :
    coendLift ω hω (coendMk (F := F) E y f) = ω E y f := rfl

/-- Finiteness of `CoendQuot p G F V` when $p$ is prime, $G$ and each $F(E)$ are finite, and $V$
is finitely generated. -/
instance instFiniteCoendQuot (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G]
    (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w) [∀ E, Finite (F.obj (op E))]
    (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V] :
    Finite (CoendQuot p G F V) := by
  have : Finite V := Module.finite_of_finite (ZMod p)
  have : ∀ E : QuillenCategory p G, Finite (V →ₗ[ZMod p] Additive ↥E.subgroup) := fun E ↦ by
    have : Finite (Additive ↥E.subgroup) := inferInstanceAs (Finite ↥E.subgroup)
    exact Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Quotient.finite (coendSetoid p G F V)

/-- Contravariant restriction map `CoendQuot p G F V₂ → CoendQuot p G F V₁` along
`u : V₁ →ₗ[ZMod p] V₂`. -/
def coendMap (p : ℕ) (G : Type u) [Group G] (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w)
    {V₁ V₂ : Type v} [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    (u : V₁ →ₗ[ZMod p] V₂) : CoendQuot p G F V₂ → CoendQuot p G F V₁ :=
  coendLift (fun E y f ↦ coendMk (F := F) E y (f.comp u)) fun j y f ↦ by
    rw [LinearMap.comp_assoc, coendMk_comp_eq]

@[simp, grind =]
lemma coendMap_coendMk (p : ℕ) (G : Type u) [Group G] (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w)
    {V₁ V₂ : Type v} [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    (u : V₁ →ₗ[ZMod p] V₂) (E : QuillenCategory p G) (y : F.obj (op E))
    (f : V₂ →ₗ[ZMod p] Additive ↥E.subgroup) :
    coendMap p G F u (coendMk (F := F) E y f) = coendMk (F := F) E y (f.comp u) := rfl

end QuillenCategory

namespace CategoryTheory

/-- The Quillen coend profinite presheaf $\int_{\mathcal{A}_p(G)} F$ associated to a finite-set
presheaf `F : (QuillenCategory p G)ᵒᵖ ⥤ Type w`. -/
def quillenCoend (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime]
    (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w) [∀ E, Finite (F.obj (op E))] :
    (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ Profinite.{max w v u} where
  obj V := discreteFiniteProfinite (QuillenCategory.CoendQuot p G F ↥(unop V))
  map f := discreteFiniteProfiniteHom (QuillenCategory.coendMap p G F f.unop.hom.hom)
  map_id _ := by ext q; exact Quotient.inductionOn q fun _ ↦ rfl
  map_comp _ _ := by ext q; exact Quotient.inductionOn q fun _ ↦ rfl

@[simp, grind =]
lemma quillenCoend_map_coendMk (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime]
    (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w) [∀ E, Finite (F.obj (op E))]
    {V₁ V₂ : FGModuleCat.{v} (ZMod p)} (u : V₁ ⟶ V₂) (E : QuillenCategory p G)
    (y : F.obj (op E)) (f : ↥V₂ →ₗ[ZMod p] Additive ↥E.subgroup) :
    (quillenCoend p G F).map u.op
      (QuillenCategory.coendMk (F := F) E y f : (quillenCoend p G F).obj (op V₂)) =
      (QuillenCategory.coendMk (F := F) E y (f.comp u.hom.hom) :
        (quillenCoend p G F).obj (op V₁)) := rfl

/-- Cowedge compatibility condition for a family of maps from
`F.obj (op E) × (V →ₗ[ZMod p] Additive E.subgroup)` into a profinite presheaf `P`. -/
def IsQuillenCowedge (p : ℕ) (G : Type u) [Group G]
    (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w)
    (P : (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ Profinite.{max w v u})
    (ω : ∀ (V : FGModuleCat.{v} (ZMod p)) (E : QuillenCategory p G),
      F.obj (op E) → (↥V →ₗ[ZMod p] Additive ↥E.subgroup) → P.obj (op V)) : Prop :=
  (∀ {V₁ V₂ : FGModuleCat.{v} (ZMod p)} (u : V₁ ⟶ V₂) (E : QuillenCategory p G)
      (y : F.obj (op E)) (f : ↥V₂ →ₗ[ZMod p] Additive ↥E.subgroup),
      P.map u.op (ω V₂ E y f) = ω V₁ E y (f.comp u.hom.hom)) ∧
    (∀ (V : FGModuleCat.{v} (ZMod p)) {E₁ E₂ : QuillenCategory p G} (j : E₁ ⟶ E₂)
      (y : F.obj (op E₂)) (f : ↥V →ₗ[ZMod p] Additive ↥E₁.subgroup),
      ω V E₂ y (j.toLinearMap.comp f) = ω V E₁ (F.map j.op y) f)

/-- Universal coend descent `quillenCoend p G F ⟶ P` induced by a cowedge into `P`. -/
def quillenCoendDesc {p : ℕ} {G : Type u} [Group G] [Finite G] [Fact p.Prime]
    {F : (QuillenCategory p G)ᵒᵖ ⥤ Type w} [∀ E, Finite (F.obj (op E))]
    {P : (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ Profinite.{max w v u}}
    (ω : ∀ (V : FGModuleCat.{v} (ZMod p)) (E : QuillenCategory p G),
      F.obj (op E) → (↥V →ₗ[ZMod p] Additive ↥E.subgroup) → P.obj (op V))
    (hω : IsQuillenCowedge p G F P ω) :
    quillenCoend p G F ⟶ P where
  app V := ConcreteCategory.ofHom (C := Profinite.{max w v u})
    ⟨QuillenCategory.coendLift (ω (unop V)) (hω.2 (unop V)), continuous_bot⟩
  naturality {_ _} u := by
    ext q
    exact Quotient.inductionOn q fun x ↦ (hω.1 u.unop x.1 x.2.1 x.2.2).symm

@[simp, grind =]
lemma quillenCoendDesc_app_coendMk {p : ℕ} {G : Type u} [Group G] [Finite G] [Fact p.Prime]
    {F : (QuillenCategory p G)ᵒᵖ ⥤ Type w} [∀ E, Finite (F.obj (op E))]
    {P : (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ Profinite.{max w v u}}
    (ω : ∀ (V : FGModuleCat.{v} (ZMod p)) (E : QuillenCategory p G),
      F.obj (op E) → (↥V →ₗ[ZMod p] Additive ↥E.subgroup) → P.obj (op V))
    (hω : IsQuillenCowedge p G F P ω) (V : FGModuleCat.{v} (ZMod p))
    (E : QuillenCategory p G) (y : F.obj (op E)) (f : ↥V →ₗ[ZMod p] Additive ↥E.subgroup) :
    (quillenCoendDesc ω hω).app (op V)
      (QuillenCategory.coendMk (F := F) E y f : (quillenCoend p G F).obj (op V)) =
      ω V E y f := rfl

/-- Uniqueness of universal coend descent out of `quillenCoend p G F`. -/
theorem quillenCoendDesc_unique {p : ℕ} {G : Type u} [Group G] [Finite G] [Fact p.Prime]
    {F : (QuillenCategory p G)ᵒᵖ ⥤ Type w} [∀ E, Finite (F.obj (op E))]
    {P : (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ Profinite.{max w v u}}
    (ω : ∀ (V : FGModuleCat.{v} (ZMod p)) (E : QuillenCategory p G),
      F.obj (op E) → (↥V →ₗ[ZMod p] Additive ↥E.subgroup) → P.obj (op V))
    (hω : IsQuillenCowedge p G F P ω) {η : quillenCoend p G F ⟶ P}
    (hη : ∀ (V : FGModuleCat.{v} (ZMod p)) (E : QuillenCategory p G) (y : F.obj (op E))
      (f : ↥V →ₗ[ZMod p] Additive ↥E.subgroup),
      η.app (op V) (QuillenCategory.coendMk (F := F) E y f :
        (quillenCoend p G F).obj (op V)) = ω V E y f) :
    η = quillenCoendDesc ω hω := by
  ext V q
  exact Quotient.inductionOn q fun x ↦ hη (unop V) x.1 x.2.1 x.2.2

/-- Universal coend bijection between morphisms `quillenCoend p G F ⟶ P` and cowedges into `P`. -/
def quillenCoendHomEquiv (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime]
    (F : (QuillenCategory p G)ᵒᵖ ⥤ Type w) [∀ E, Finite (F.obj (op E))]
    (P : (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ Profinite.{max w v u}) :
    (quillenCoend p G F ⟶ P) ≃
      { ω : ∀ (V : FGModuleCat.{v} (ZMod p)) (E : QuillenCategory p G),
          F.obj (op E) → (↥V →ₗ[ZMod p] Additive ↥E.subgroup) → P.obj (op V) //
        IsQuillenCowedge p G F P ω } where
  toFun η := ⟨fun V E y f ↦ η.app (op V)
      (QuillenCategory.coendMk (F := F) E y f : (quillenCoend p G F).obj (op V)),
    ⟨fun {_ _} u E y f ↦
      (ConcreteCategory.congr_hom (η.naturality u.op)
        (QuillenCategory.coendMk (F := F) E y f : (quillenCoend p G F).obj _)).symm,
     fun V {_ _} j y f ↦
      congrArg (η.app (op V)) (QuillenCategory.coendMk_comp_eq j y f)⟩⟩
  invFun ω := quillenCoendDesc ω.1 ω.2
  left_inv _ := (quillenCoendDesc_unique _ _ fun _ _ _ _ ↦ rfl).symm
  right_inv _ := Subtype.ext rfl

/-- Forward natural transformation from `quillenCoend p G ((Functor.const _).obj PUnit)` to
`repPresheaf p G`. -/
def quillenCoendConstToRepPresheaf (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    quillenCoend.{0, v, u} p G ((Functor.const (QuillenCategory p G)ᵒᵖ).obj PUnit.{1}) ⟶
      repPresheaf.{v, u} p G :=
  quillenCoendDesc
    (fun V E _ f ↦ QuillenCategory.repMk
      (E.subgroup.subtype.comp (zmodLinearMapEquivMonoidHom p ↥V ↥E.subgroup f)))
    ⟨fun _ _ _ _ ↦ congrArg (QuillenCategory.repMk) (MonoidHom.ext fun _ ↦ rfl),
     fun V {E₁ _} j _ f ↦ by
      obtain ⟨g, hg⟩ := j.exists_conj
      exact ((QuillenCategory.repMk_eq_iff).mpr ⟨g, fun x ↦
        hg (zmodLinearMapEquivMonoidHom p ↥V ↥E₁.subgroup f x)⟩).symm⟩

@[simp, grind =]
lemma quillenCoendConstToRepPresheaf_app_coendMk (p : ℕ) (G : Type u) [Group G] [Finite G]
    [Fact p.Prime] (V : FGModuleCat.{v} (ZMod p)) (E : QuillenCategory p G) (y : PUnit.{1})
    (f : ↥V →ₗ[ZMod p] Additive ↥E.subgroup) :
    (quillenCoendConstToRepPresheaf.{v, u} p G).app (op V)
      (QuillenCategory.coendMk (F := (Functor.const (QuillenCategory p G)ᵒᵖ).obj PUnit.{1})
        E y f : (quillenCoend.{0, v, u} p G _).obj (op V)) =
      (QuillenCategory.repMk
        (E.subgroup.subtype.comp (zmodLinearMapEquivMonoidHom p ↥V ↥E.subgroup f)) :
        (repPresheaf.{v, u} p G).obj (op V)) := rfl

/-- Inverse natural transformation from `repPresheaf p G` to
`quillenCoend p G ((Functor.const _).obj PUnit)`. -/
def repPresheafToQuillenCoendConst (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    repPresheaf.{v, u} p G ⟶
      quillenCoend.{0, v, u} p G ((Functor.const (QuillenCategory p G)ᵒᵖ).obj PUnit.{1}) where
  app V := discreteFiniteProfiniteHom <|
    QuillenCategory.repLift
      (fun φ ↦ QuillenCategory.coendMk
        (F := (Functor.const (QuillenCategory p G)ᵒᵖ).obj PUnit.{1})
        (QuillenCategory.rangeObj p φ) PUnit.unit (QuillenCategory.rangeLinearMap p φ))
      fun φ₁ φ₂ ⟨g, hg⟩ ↦ by
        have hconj : ∀ x ∈ (QuillenCategory.rangeObj p φ₁).subgroup,
            g * x * g⁻¹ ∈ (QuillenCategory.rangeObj p φ₂).subgroup := by
          rintro _ ⟨w, rfl⟩; exact ⟨w, hg w⟩
        let j := QuillenCategory.ofConj g hconj
        have hf : j.toLinearMap.comp (QuillenCategory.rangeLinearMap p φ₁) =
            QuillenCategory.rangeLinearMap p φ₂ :=
          LinearMap.ext fun w ↦ Additive.toMul.injective
            (Subtype.ext (hg (Multiplicative.ofAdd w)).symm)
        rw [← hf]
        exact (QuillenCategory.coendMk_comp_eq
          (F := (Functor.const (QuillenCategory p G)ᵒᵖ).obj PUnit.{1})
          j PUnit.unit (QuillenCategory.rangeLinearMap p φ₁)).symm
  naturality {_ _} u := by
    ext q
    refine Quotient.inductionOn q fun φ ↦ ?_
    let φ' := QuillenCategory.precompLinear u.unop.hom.hom φ
    have hle : (QuillenCategory.rangeObj p φ').subgroup ≤
        (QuillenCategory.rangeObj p φ).subgroup := by
      rintro _ ⟨x, rfl⟩
      exact ⟨Multiplicative.ofAdd (u.unop.hom.hom (Multiplicative.toAdd x)), rfl⟩
    let ι := QuillenCategory.ofLE hle
    have hf : ι.toLinearMap.comp (QuillenCategory.rangeLinearMap p φ') =
        (QuillenCategory.rangeLinearMap p φ).comp u.unop.hom.hom :=
      LinearMap.ext fun _ ↦ Additive.toMul.injective (Subtype.ext rfl)
    change QuillenCategory.coendMk (F := (Functor.const _).obj PUnit.{1})
        (QuillenCategory.rangeObj p φ') PUnit.unit (QuillenCategory.rangeLinearMap p φ') =
      QuillenCategory.coendMk (F := (Functor.const _).obj PUnit.{1})
        (QuillenCategory.rangeObj p φ) PUnit.unit
        ((QuillenCategory.rangeLinearMap p φ).comp u.unop.hom.hom)
    rw [← hf, QuillenCategory.coendMk_comp_eq]
    rfl

@[simp, grind =]
lemma repPresheafToQuillenCoendConst_app_repMk (p : ℕ) (G : Type u) [Group G] [Finite G]
    [Fact p.Prime] (V : FGModuleCat.{v} (ZMod p)) (φ : Multiplicative ↥V →* G) :
    (repPresheafToQuillenCoendConst.{v, u} p G).app (op V)
      (QuillenCategory.repMk φ : (repPresheaf.{v, u} p G).obj (op V)) =
      (QuillenCategory.coendMk (F := (Functor.const (QuillenCategory p G)ᵒᵖ).obj PUnit.{1})
        (QuillenCategory.rangeObj p φ) PUnit.unit (QuillenCategory.rangeLinearMap p φ) :
        (quillenCoend.{0, v, u} p G _).obj (op V)) := rfl

/-- **Quillen colimit isomorphism**: for the constant singleton presheaf on $\mathcal{A}_p(G)$,
$\int_{\mathcal{A}_p(G)} \underline{\ast} \cong \mathrm{Rep}(-, G)$ in
`(FGModuleCat (ZMod p))ᵒᵖ ⥤ Profinite`. -/
def quillenCoendConstIsoRepPresheaf (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    quillenCoend.{0, v, u} p G ((Functor.const (QuillenCategory p G)ᵒᵖ).obj PUnit.{1}) ≅
      repPresheaf.{v, u} p G where
  hom := quillenCoendConstToRepPresheaf p G
  inv := repPresheafToQuillenCoendConst p G
  hom_inv_id := by
    ext V q
    refine Quotient.inductionOn q fun x ↦ ?_
    rcases x with ⟨E, y, f⟩
    let c₀ : (quillenCoend.{0, v, u} p G
        ((Functor.const (QuillenCategory p G)ᵒᵖ).obj PUnit.{1})).obj (op (unop V)) :=
      QuillenCategory.coendMk (F := (Functor.const (QuillenCategory p G)ᵒᵖ).obj PUnit.{1}) E y f
    change ((quillenCoendConstToRepPresheaf.{v, u} p G ≫
        repPresheafToQuillenCoendConst.{v, u} p G).app (op (unop V))) c₀ = c₀
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    dsimp only [c₀]
    rw [quillenCoendConstToRepPresheaf_app_coendMk, repPresheafToQuillenCoendConst_app_repMk]
    let φ : Multiplicative ↥(unop V) →* G :=
      E.subgroup.subtype.comp (zmodLinearMapEquivMonoidHom p ↥(unop V) ↥E.subgroup f)
    have hle : (QuillenCategory.rangeObj p φ).subgroup ≤ E.subgroup := by
      rintro _ ⟨w, rfl⟩
      exact (zmodLinearMapEquivMonoidHom p ↥(unop V) ↥E.subgroup f w).2
    let ι := QuillenCategory.ofLE hle
    have hf : ι.toLinearMap.comp (QuillenCategory.rangeLinearMap p φ) = f :=
      LinearMap.ext fun _ ↦ Additive.toMul.injective (Subtype.ext rfl)
    have hy : y = PUnit.unit := PUnit.ext y PUnit.unit
    change QuillenCategory.coendMk (F := (Functor.const _).obj PUnit.{1})
        (QuillenCategory.rangeObj p φ) PUnit.unit (QuillenCategory.rangeLinearMap p φ) =
      QuillenCategory.coendMk (F := (Functor.const _).obj PUnit.{1}) E y f
    rw [hy, ← hf, QuillenCategory.coendMk_comp_eq]
    rfl
  inv_hom_id := by
    ext V q
    refine Quotient.inductionOn q fun φ ↦ ?_
    let r₀ : (repPresheaf.{v, u} p G).obj (op (unop V)) := QuillenCategory.repMk φ
    change ((repPresheafToQuillenCoendConst.{v, u} p G ≫
        quillenCoendConstToRepPresheaf.{v, u} p G).app (op (unop V))) r₀ = r₀
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    dsimp only [r₀]
    rw [repPresheafToQuillenCoendConst_app_repMk, quillenCoendConstToRepPresheaf_app_coendMk]
    exact congrArg (fun ψ ↦ (QuillenCategory.repMk ψ : (repPresheaf.{v, u} p G).obj _))
      (MonoidHom.ext fun _ ↦ rfl)

end CategoryTheory

end QuillenCoendSection
