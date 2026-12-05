module

public import PaperLib.GroupTheory.Semigroup.OperatorSemigroup.Defs
public import Mathlib.Data.Part
public import Mathlib.Data.Set.Prod
public import Mathlib.Topology.Bases
import Mathlib.Logic.Function.Iterate

/-!
# Operator-Relation Morphisms, Arrow Constructions, and Relation Topologies

Extends `PaperLib.GroupTheory.Semigroup.OperatorSemigroup.Defs` with operator-relation
morphisms (`IsThetaMorphism`, `IsThetaIso`), arrow-based constructibility (`ArrowSingle`,
`BiArrowSingle`, `ArrowSet`, `BiArrowSet`, `ThetaArrowSet`, `ThetaBiArrowSet`,
`IsThetaDistributive`, `IsConstructibleBy`, `IsThetaConstructibleBy`), the relation topology
(`basicRelation`, `basicRelationOn`, `relationTopology`, `relDom`, `relToFun`), and finite
witnesses on `Fin 2` and `Fin 3`. All declarations use only standard Lean axioms.
-/

public section

namespace Semigroup.OperatorSemigroup

private lemma range_coe_equiv {D₁ D₂ : Type*} {U : Set D₁} {V : Set D₂} (α : U ≃ V) :
    Set.range (fun u : U ↦ (α u : D₂)) = V :=
  Set.ext fun y ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ (α u).2,
    fun hy ↦ ⟨α.symm ⟨y, hy⟩, congrArg Subtype.val (α.apply_symm_apply ⟨y, hy⟩)⟩⟩

/-! ### 1. Operator Relations and Partial Evaluation -/

section OperatorRelations
variable {D₁ D₂ : Type*}

/-- Relational inverse of an operator relation `θ`, obtained by swapping coordinates. -/
def relInv (θ : Set ((D₁ → D₁) × (D₂ → D₂))) : Set ((D₂ → D₂) × (D₁ → D₁)) := Prod.swap '' θ

theorem relInv_def (θ : Set ((D₁ → D₁) × (D₂ → D₂))) : relInv θ = Prod.swap '' θ := by rfl

/-- Pointwise single-valuedness of an operator relation `θ` on a subset `A : Set D₂`. -/
def IsThetaMapOn (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (A : Set D₂) : Prop :=
  ∀ ⦃f g₁ g₂⦄, (f, g₁) ∈ θ → (f, g₂) ∈ θ → Set.EqOn g₁ g₂ A

theorem isThetaMapOn_def (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (A : Set D₂) :
    IsThetaMapOn θ A = (∀ ⦃f g₁ g₂⦄, (f, g₁) ∈ θ → (f, g₂) ∈ θ → Set.EqOn g₁ g₂ A) := by rfl

/-- Canonical partial evaluation of `θ` at `(f, a)`. -/
noncomputable def thetaEval (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (f : D₁ → D₁) (a : D₂) : Part D₂ where
  Dom := (∃ g, (f, g) ∈ θ) ∧ ∃ y : D₂, ∀ g, (f, g) ∈ θ → g a = y
  get h := Classical.choose h.2

theorem thetaEval_def (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (f : D₁ → D₁) (a : D₂) :
    thetaEval θ f a = ⟨(∃ g, (f, g) ∈ θ) ∧ ∃ y : D₂, ∀ g, (f, g) ∈ θ → g a = y,
      fun h ↦ Classical.choose h.2⟩ := by rfl

section
variable {θ : Set ((D₁ → D₁) × (D₂ → D₂))}

@[simp, grind =] theorem mem_relInv_iff {g : D₂ → D₂} {f : D₁ → D₁} :
    (g, f) ∈ relInv θ ↔ (f, g) ∈ θ := by
  simp only [relInv_def, Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨by rintro ⟨a, b, hab, rfl, rfl⟩; exact hab, fun h ↦ ⟨f, g, h, rfl, rfl⟩⟩

@[simp] theorem relInv_relInv (θ : Set ((D₁ → D₁) × (D₂ → D₂))) : relInv (relInv θ) = θ := by
  ext ⟨f, g⟩; simp

@[simp] theorem fst_image_relInv (θ : Set ((D₁ → D₁) × (D₂ → D₂))) :
    Prod.fst '' relInv θ = Prod.snd '' θ := by ext g; simp

@[simp] theorem snd_image_relInv (θ : Set ((D₁ → D₁) × (D₂ → D₂))) :
    Prod.snd '' relInv θ = Prod.fst '' θ := by ext f; simp

theorem relInv_subset_prod {A : Set (D₁ → D₁)} {B : Set (D₂ → D₂)} (hθ : θ ⊆ A ×ˢ B) :
    relInv θ ⊆ B ×ˢ A :=
  fun _ hgf ↦ ⟨(hθ (mem_relInv_iff.mp hgf)).2, (hθ (mem_relInv_iff.mp hgf)).1⟩

@[simp, grind =] theorem isThetaMapOn_iff {A : Set D₂} :
    IsThetaMapOn θ A ↔ ∀ ⦃f g₁ g₂⦄, (f, g₁) ∈ θ → (f, g₂) ∈ θ → Set.EqOn g₁ g₂ A := by rfl

theorem IsThetaMapOn.mono {A B : Set D₂} (hB : IsThetaMapOn θ B) (hAB : A ⊆ B) :
    IsThetaMapOn θ A := fun _ _ _ h₁ h₂ _ ha ↦ hB h₁ h₂ (hAB ha)

@[simp, grind =] theorem thetaEval_dom (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (f : D₁ → D₁) (a : D₂) :
    (thetaEval θ f a).Dom ↔ (∃ g, (f, g) ∈ θ) ∧ ∃ y : D₂, ∀ g, (f, g) ∈ θ → g a = y := by rfl

@[simp, grind =] theorem mem_thetaEval_iff {f : D₁ → D₁} {a y : D₂} :
    y ∈ thetaEval θ f a ↔ (∃ g, (f, g) ∈ θ) ∧ ∀ g, (f, g) ∈ θ → g a = y := by
  refine ⟨fun ⟨h, hy⟩ ↦ ⟨h.1, hy ▸ h.2.choose_spec⟩, fun ⟨hg, h⟩ ↦ ⟨⟨hg, y, h⟩, ?_⟩⟩
  rcases hg with ⟨g₀, hg₀⟩
  exact (Classical.choose_spec (⟨y, h⟩ : ∃ y₀, ∀ g, (f, g) ∈ θ → g a = y₀) g₀ hg₀).symm.trans
    (h g₀ hg₀)

theorem thetaEval_get_eq {f : D₁ → D₁} {a : D₂} (h : (thetaEval θ f a).Dom) {g : D₂ → D₂}
    (hfg : (f, g) ∈ θ) : (thetaEval θ f a).get h = g a := (h.2.choose_spec g hfg).symm

theorem eq_of_mem_thetaEval {f : D₁ → D₁} {a y : D₂} (hy : y ∈ thetaEval θ f a) {g : D₂ → D₂}
    (hfg : (f, g) ∈ θ) : g a = y := (mem_thetaEval_iff.mp hy).2 g hfg

/-- `IsThetaMapOn θ A` holds iff `thetaEval θ f a` is defined on `Prod.fst '' θ` and `A`. -/
theorem isThetaMapOn_iff_dom_thetaEval {A : Set D₂} :
    IsThetaMapOn θ A ↔ ∀ f ∈ Prod.fst '' θ, ∀ a ∈ A, (thetaEval θ f a).Dom := by
  refine ⟨by rintro h f ⟨⟨_, g₀⟩, hg₀, rfl⟩ a ha; exact ⟨⟨g₀, hg₀⟩, g₀ a, fun g hg ↦ h hg hg₀ ha⟩,
    fun h f g₁ g₂ h₁ h₂ a ha ↦ ?_⟩
  rcases ((thetaEval_dom θ f a).mp (h f ⟨(f, g₁), h₁, rfl⟩ a ha)).2 with ⟨y, hy⟩
  exact (hy g₁ h₁).trans (hy g₂ h₂).symm
end
end OperatorRelations

/-! ### 2. θ-Morphisms and θ-Isomorphisms -/

section ThetaMorphism
variable {D D₁ D₂ : Type*}

/-- A map `φ : S₁ → S₂` is a *`θ`-morphism* between `T₁` and `T₂` if `S₁` is a `T₁`-space,
`S₂` is a `T₂`-space, `θ ⊆ T₁ ×ˢ T₂`, and `φ (f a)` belongs to `thetaEval θ f (φ a)`. -/
def IsThetaMorphism (T₁ : OperatorSemigroup D₁) (T₂ : OperatorSemigroup D₂)
    (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (S₁ : Set D₁) (S₂ : Set D₂) (φ : S₁ → S₂) : Prop :=
  T₁.IsTSpace S₁ ∧ T₂.IsTSpace S₂ ∧ θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _) ∧
    ∀ f ∈ Prod.fst '' θ, ∀ a : S₁, ∀ ha : f a.1 ∈ S₁,
      ∃ y : D₂, y ∈ thetaEval θ f (φ a : D₂) ∧ (φ ⟨f a.1, ha⟩ : D₂) = y

theorem isThetaMorphism_def (T₁ : OperatorSemigroup D₁) (T₂ : OperatorSemigroup D₂)
    (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (S₁ : Set D₁) (S₂ : Set D₂) (φ : S₁ → S₂) :
    IsThetaMorphism T₁ T₂ θ S₁ S₂ φ =
      (T₁.IsTSpace S₁ ∧ T₂.IsTSpace S₂ ∧ θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _) ∧
        ∀ f ∈ Prod.fst '' θ, ∀ a : S₁, ∀ ha : f a.1 ∈ S₁,
          ∃ y : D₂, y ∈ thetaEval θ f (φ a : D₂) ∧ (φ ⟨f a.1, ha⟩ : D₂) = y) := by rfl

/-- An equivalence `e : S₁ ≃ S₂` is a *`θ`-isomorphism* if it is a `θ`-morphism. -/
def IsThetaIso (T₁ : OperatorSemigroup D₁) (T₂ : OperatorSemigroup D₂)
    (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (S₁ : Set D₁) (S₂ : Set D₂) (e : S₁ ≃ S₂) : Prop :=
  IsThetaMorphism T₁ T₂ θ S₁ S₂ e

theorem isThetaIso_def (T₁ : OperatorSemigroup D₁) (T₂ : OperatorSemigroup D₂)
    (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (S₁ : Set D₁) (S₂ : Set D₂) (e : S₁ ≃ S₂) :
    IsThetaIso T₁ T₂ θ S₁ S₂ e = IsThetaMorphism T₁ T₂ θ S₁ S₂ e := by rfl

section
variable {T₁ : OperatorSemigroup D₁} {T₂ : OperatorSemigroup D₂}
  {θ : Set ((D₁ → D₁) × (D₂ → D₂))} {S₁ : Set D₁} {S₂ : Set D₂}

theorem isThetaMorphism_iff {φ : S₁ → S₂} : IsThetaMorphism T₁ T₂ θ S₁ S₂ φ ↔
    T₁.IsTSpace S₁ ∧ T₂.IsTSpace S₂ ∧ θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _) ∧
      ∀ f ∈ Prod.fst '' θ, ∀ a : S₁, ∀ ha : f a.1 ∈ S₁,
        ∃ y : D₂, y ∈ thetaEval θ f (φ a : D₂) ∧ (φ ⟨f a.1, ha⟩ : D₂) = y := by rfl

theorem IsThetaMorphism.isTSpace_dom {φ : S₁ → S₂} (hφ : IsThetaMorphism T₁ T₂ θ S₁ S₂ φ) :
    T₁.IsTSpace S₁ := hφ.1

theorem IsThetaMorphism.isTSpace_cod {φ : S₁ → S₂} (hφ : IsThetaMorphism T₁ T₂ θ S₁ S₂ φ) :
    T₂.IsTSpace S₂ := hφ.2.1

theorem IsThetaMorphism.subset_prod {φ : S₁ → S₂} (hφ : IsThetaMorphism T₁ T₂ θ S₁ S₂ φ) :
    θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _) := hφ.2.2.1

theorem IsThetaMorphism.apply_mem_thetaEval {φ : S₁ → S₂} (hφ : IsThetaMorphism T₁ T₂ θ S₁ S₂ φ)
    {f : D₁ → D₁} (hf : f ∈ Prod.fst '' θ) (a : S₁) (ha : f a.1 ∈ S₁) :
    (φ ⟨f a.1, ha⟩ : D₂) ∈ thetaEval θ f (φ a : D₂) :=
  let ⟨_, hy, heq⟩ := hφ.2.2.2 f hf a ha; heq ▸ hy

/-- Equivariance of a `θ`-morphism at any pair `(f, g) ∈ θ`. -/
theorem IsThetaMorphism.coe_apply {φ : S₁ → S₂} (hφ : IsThetaMorphism T₁ T₂ θ S₁ S₂ φ)
    {f : D₁ → D₁} {g : D₂ → D₂} (hfg : (f, g) ∈ θ) (a : S₁) :
    (φ ⟨f a.1, hφ.isTSpace_dom.apply_mem a.2 (hφ.subset_prod hfg).1⟩ : D₂) = g (φ a : D₂) :=
  (eq_of_mem_thetaEval (hφ.apply_mem_thetaEval ⟨(f, g), hfg, rfl⟩ a
    (hφ.isTSpace_dom.apply_mem a.2 (hφ.subset_prod hfg).1)) hfg).symm

/-- Characterization of `IsThetaMorphism` when `S₁`, `S₂`, and `θ ⊆ T₁ ×ˢ T₂` are known. -/
theorem isThetaMorphism_iff_of_isTSpace (hS₁ : T₁.IsTSpace S₁) (hS₂ : T₂.IsTSpace S₂)
    (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _)) {φ : S₁ → S₂} : IsThetaMorphism T₁ T₂ θ S₁ S₂ φ ↔
      ∀ ⦃f g⦄, (hfg : (f, g) ∈ θ) → ∀ a : S₁,
        (φ ⟨f a.1, hS₁.apply_mem a.2 (hθ hfg).1⟩ : D₂) = g (φ a : D₂) :=
  ⟨fun hφ _ _ hfg a ↦ hφ.coe_apply hfg a, fun h ↦ ⟨hS₁, hS₂, hθ,
    fun _ ⟨⟨_, g₀⟩, hg₀, rfl⟩ a _ ↦
      ⟨_, mem_thetaEval_iff.mpr ⟨⟨g₀, hg₀⟩, fun _ hg ↦ (h hg a).symm⟩, rfl⟩⟩⟩

/-- Specialization of `IsThetaMorphism` to the graph of `θ₀ : (D₁ → D₁) → (D₂ → D₂)` on `T₁`. -/
theorem isThetaMorphism_graphOn_iff {θ₀ : (D₁ → D₁) → (D₂ → D₂)}
    (hθ₀ : θ₀ '' (T₁ : Set _) ⊆ (T₂ : Set _)) {φ : S₁ → S₂} :
    IsThetaMorphism T₁ T₂ ((T₁ : Set _).graphOn θ₀) S₁ S₂ φ ↔ T₁.IsTSpace S₁ ∧ T₂.IsTSpace S₂ ∧
      ∀ f ∈ T₁, ∀ a : S₁, ∀ ha : f a.1 ∈ S₁, (φ ⟨f a.1, ha⟩ : D₂) = θ₀ f (φ a : D₂) := by
  have hsub : (T₁ : Set _).graphOn θ₀ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _) := fun ⟨f, _⟩ hfg ↦
    let ⟨hf, hEq⟩ := Set.mem_graphOn.mp hfg; ⟨hf, hEq ▸ hθ₀ ⟨f, hf, rfl⟩⟩
  refine ⟨fun hφ ↦ ⟨hφ.isTSpace_dom, hφ.isTSpace_cod, fun f hf a _ ↦
    hφ.coe_apply (Set.mem_graphOn.mpr ⟨hf, rfl⟩) a⟩, fun ⟨hS₁, hS₂, h⟩ ↦
      (isThetaMorphism_iff_of_isTSpace hS₁ hS₂ hsub).mpr fun f g hfg a ↦
        let ⟨hf, hEq⟩ := Set.mem_graphOn.mp hfg
        (h f hf a (hS₁.apply_mem a.2 hf)).trans (congrFun hEq _)⟩

/-- The operator relation of a `θ`-morphism is single-valued on the range of `φ`. -/
theorem IsThetaMorphism.isThetaMapOn_range {φ : S₁ → S₂} (hφ : IsThetaMorphism T₁ T₂ θ S₁ S₂ φ) :
    IsThetaMapOn θ (Set.range (Subtype.val ∘ φ)) := by
  intro f g₁ g₂ h₁ h₂
  rintro x ⟨a, rfl⟩
  exact (hφ.coe_apply h₁ a).symm.trans (hφ.coe_apply h₂ a)

@[simp, grind =] theorem isThetaIso_iff {e : S₁ ≃ S₂} :
    IsThetaIso T₁ T₂ θ S₁ S₂ e ↔ IsThetaMorphism T₁ T₂ θ S₁ S₂ e := by rfl

theorem IsThetaIso.isThetaMorphism {e : S₁ ≃ S₂} (he : IsThetaIso T₁ T₂ θ S₁ S₂ e) :
    IsThetaMorphism T₁ T₂ θ S₁ S₂ e := he

/-- The inverse relation `relInv θ` of a `θ`-isomorphism `e : S₁ ≃ S₂` is single-valued on `S₁`. -/
theorem IsThetaIso.isThetaMapOn_relInv {e : S₁ ≃ S₂} (he : IsThetaIso T₁ T₂ θ S₁ S₂ e) :
    IsThetaMapOn (relInv θ) S₁ := by
  rintro g f₁ f₂ h₁ h₂ x hx; rw [mem_relInv_iff] at h₁ h₂
  exact congrArg Subtype.val (e.injective (Subtype.ext
    ((he.coe_apply h₁ ⟨x, hx⟩).trans (he.coe_apply h₂ ⟨x, hx⟩).symm)))

/-- The inverse of a `θ`-isomorphism is a `relInv θ`-isomorphism. -/
theorem IsThetaIso.symm {e : S₁ ≃ S₂} (he : IsThetaIso T₁ T₂ θ S₁ S₂ e) :
    IsThetaIso T₂ T₁ (relInv θ) S₂ S₁ e.symm := by
  refine (isThetaMorphism_iff_of_isTSpace he.isTSpace_cod he.isTSpace_dom
    (relInv_subset_prod he.subset_prod)).mpr fun g f hgf b ↦ ?_
  rw [mem_relInv_iff] at hgf
  have hsub : e ⟨f (e.symm b).1, he.isTSpace_dom.apply_mem (e.symm b).2 (he.subset_prod hgf).1⟩ =
      ⟨g b.1, he.isTSpace_cod.apply_mem b.2 (he.subset_prod hgf).2⟩ :=
    Subtype.ext (by simpa [e.apply_symm_apply b] using he.coe_apply hgf (e.symm b))
  simpa [e.symm_apply_apply] using congrArg (fun z : S₂ ↦ (e.symm z : D₁)) hsub.symm
end

/-- For the identity graph on `T`, `IsThetaMorphism` reduces to `T.IsTMorphism`. -/
theorem isThetaMorphism_id_graphOn_iff_isTMorphism {T : OperatorSemigroup D}
    {S₁ S₂ : Set D} {σ : S₁ → S₂} :
    IsThetaMorphism T T ((T : Set _).graphOn _root_.id) S₁ S₂ σ ↔ T.IsTMorphism S₁ S₂ σ := by
  rw [isThetaMorphism_graphOn_iff (by simp), isTMorphism_def]; rfl
end ThetaMorphism

/-! ### 3. Single-Element and Set Arrow Constructions -/

section Arrows
variable {D : Type*}

/-- Single-element arrow relation relative to `M`: operators agreeing at `u` agree at `v`. -/
def ArrowSingle (M : Set (D → D)) (u v : D) : Prop := ∀ f ∈ M, ∀ g ∈ M, f u = g u → f v = g v

theorem arrowSingle_def (M : Set (D → D)) (u v : D) :
    ArrowSingle M u v = (∀ f ∈ M, ∀ g ∈ M, f u = g u → f v = g v) := by rfl

@[simp, grind =] theorem arrowSingle_iff {M : Set (D → D)} {u v : D} :
    ArrowSingle M u v ↔ ∀ f ∈ M, ∀ g ∈ M, f u = g u → f v = g v := by rfl

/-- Symmetric single-element arrow relation `ArrowSingle M u v ∧ ArrowSingle M v u`. -/
def BiArrowSingle (M : Set (D → D)) (u v : D) : Prop := ArrowSingle M u v ∧ ArrowSingle M v u

theorem biArrowSingle_def (M : Set (D → D)) (u v : D) :
    BiArrowSingle M u v = (ArrowSingle M u v ∧ ArrowSingle M v u) := by rfl

@[grind =] theorem biArrowSingle_iff {M : Set (D → D)} {u v : D} :
    BiArrowSingle M u v ↔ ArrowSingle M u v ∧ ArrowSingle M v u := by rfl

/-- The upper arrow set of `u` relative to `M`. -/
def arrowUpper (M : Set (D → D)) (u : D) : Set D := {v | ArrowSingle M u v}

theorem arrowUpper_def (M : Set (D → D)) (u : D) :
    arrowUpper M u = {v | ArrowSingle M u v} := by rfl

@[simp, grind =] theorem mem_arrowUpper_iff {M : Set (D → D)} {u v : D} :
    v ∈ arrowUpper M u ↔ ∀ f ∈ M, ∀ g ∈ M, f u = g u → f v = g v := by rfl

/-- The bidirectional arrow equivalence class of `u` relative to `M`. -/
def biArrowClass (M : Set (D → D)) (u : D) : Set D := {v | BiArrowSingle M u v}

theorem biArrowClass_def (M : Set (D → D)) (u : D) :
    biArrowClass M u = {v | BiArrowSingle M u v} := by rfl

@[simp, grind =] theorem mem_biArrowClass_iff {M : Set (D → D)} {u v : D} :
    v ∈ biArrowClass M u ↔ BiArrowSingle M u v := by rfl

/-- Set-level arrow condition relative to `M : Set (D → D)` for `α : U → D`. -/
def ArrowSet (M : Set (D → D)) (U : Set D) (α : U → D) : Prop :=
  ∀ f ∈ M, ∀ g ∈ M, ∀ u w : U, f u.1 = g w.1 → f (α u) = g (α w)

theorem arrowSet_def (M : Set (D → D)) (U : Set D) (α : U → D) : ArrowSet M U α =
    (∀ f ∈ M, ∀ g ∈ M, ∀ u w : U, f u.1 = g w.1 → f (α u) = g (α w)) := by rfl

@[simp, grind =] theorem arrowSet_iff {M : Set (D → D)} {U : Set D} {α : U → D} :
    ArrowSet M U α ↔ ∀ f ∈ M, ∀ g ∈ M, ∀ u w : U, f u.1 = g w.1 → f (α u) = g (α w) := by rfl

/-- Bidirectional set-level arrow condition for an equivalence `α : U ≃ V`. -/
def BiArrowSet (M : Set (D → D)) (U V : Set D) (α : U ≃ V) : Prop :=
  ArrowSet M U (fun u ↦ (α u : D)) ∧ ArrowSet M V (fun v ↦ (α.symm v : D))

theorem biArrowSet_def (M : Set (D → D)) (U V : Set D) (α : U ≃ V) : BiArrowSet M U V α =
    (ArrowSet M U (fun u ↦ (α u : D)) ∧ ArrowSet M V (fun v ↦ (α.symm v : D))) := by rfl

@[grind =] theorem biArrowSet_iff {M : Set (D → D)} {U V : Set D} {α : U ≃ V} :
    BiArrowSet M U V α ↔
      ArrowSet M U (fun u ↦ (α u : D)) ∧ ArrowSet M V (fun v ↦ (α.symm v : D)) := by rfl

/-- A map `σ : T.tSpan U → S₂` is *constructible by `α : U → D`* if `σ (f u) = f (α u)` for
all `u ∈ U` and `f ∈ T`. -/
def IsConstructibleBy (T : OperatorSemigroup D) (U : Set D) {S₂ : Set D}
    (σ : T.tSpan U → S₂) (α : U → D) : Prop :=
  ∀ u : U, ∀ f (hf : f ∈ T), (σ ⟨f u.1, mem_tSpan_iff.mpr ⟨f, hf, u.1, u.2, rfl⟩⟩ : D) = f (α u)

theorem isConstructibleBy_def (T : OperatorSemigroup D) (U : Set D) {S₂ : Set D}
    (σ : T.tSpan U → S₂) (α : U → D) : IsConstructibleBy T U σ α = (∀ u : U, ∀ f (hf : f ∈ T),
      (σ ⟨f u.1, mem_tSpan_iff.mpr ⟨f, hf, u.1, u.2, rfl⟩⟩ : D) = f (α u)) := by rfl

@[simp, grind =] theorem isConstructibleBy_iff {T : OperatorSemigroup D} {U : Set D}
    {S₂ : Set D} {σ : T.tSpan U → S₂} {α : U → D} : IsConstructibleBy T U σ α ↔
      ∀ u : U, ∀ f (hf : f ∈ T),
        (σ ⟨f u.1, mem_tSpan_iff.mpr ⟨f, hf, u.1, u.2, rfl⟩⟩ : D) = f (α u) := by rfl

theorem ArrowSingle.refl (M : Set (D → D)) (u : D) : ArrowSingle M u u := fun _ _ _ _ h ↦ h

theorem ArrowSingle.trans {M : Set (D → D)} {u v w : D} (h₁ : ArrowSingle M u v)
    (h₂ : ArrowSingle M v w) : ArrowSingle M u w := fun f hf g hg h ↦ h₂ f hf g hg (h₁ f hf g hg h)

theorem BiArrowSingle.refl (M : Set (D → D)) (u : D) : BiArrowSingle M u u :=
  ⟨fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h⟩

theorem BiArrowSingle.symm {M : Set (D → D)} {u v : D} (h : BiArrowSingle M u v) :
    BiArrowSingle M v u := ⟨h.2, h.1⟩

theorem BiArrowSingle.trans {M : Set (D → D)} {u v w : D} (h₁ : BiArrowSingle M u v)
    (h₂ : BiArrowSingle M v w) : BiArrowSingle M u w := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

section
variable {T : OperatorSemigroup D}

/-- Applying an operator `f ∈ T` preserves `ArrowSingle`. -/
theorem ArrowSingle.apply {u v : D} (h : ArrowSingle (T : Set (D → D)) u v) {f : D → D}
    (hf : f ∈ T) : ArrowSingle (T : Set (D → D)) (f u) (f v) :=
  fun g₁ hg₁ g₂ hg₂ hEq ↦ h (g₁ ∘ f) (T.comp_mem hg₁ hf) (g₂ ∘ f) (T.comp_mem hg₂ hf) hEq

theorem BiArrowSingle.apply {u v : D} (h : BiArrowSingle (T : Set (D → D)) u v) {f : D → D}
    (hf : f ∈ T) : BiArrowSingle (T : Set (D → D)) (f u) (f v) := ⟨h.1.apply hf, h.2.apply hf⟩

/-- Every `T`-morphism relates `u` to `σ u` by `ArrowSingle`. -/
theorem IsTMorphism.arrowSingle {S₁ S₂ : Set D} {σ : S₁ → S₂} (hσ : T.IsTMorphism S₁ S₂ σ)
    (u : S₁) : ArrowSingle (T : Set (D → D)) u.1 (σ u).1 := by
  intro f hf g hg hfg; have h1 := hσ.coe_apply hf u
  rw [(Subtype.ext hfg : (⟨f u.1, hσ.isTSpace_dom.apply_mem u.2 hf⟩ : S₁) =
    ⟨g u.1, hσ.isTSpace_dom.apply_mem u.2 hg⟩)] at h1
  exact h1.symm.trans (hσ.coe_apply hg u)

/-- Every injective `T`-morphism relates `u` to `σ u` by `BiArrowSingle`. -/
theorem IsTMorphism.biArrowSingle_of_injective {S₁ S₂ : Set D} {σ : S₁ → S₂}
    (hσ : T.IsTMorphism S₁ S₂ σ) (hinj : Function.Injective σ) (u : S₁) :
    BiArrowSingle (T : Set (D → D)) u.1 (σ u).1 :=
  ⟨hσ.arrowSingle u, fun _ hf _ hg hfg ↦ congrArg Subtype.val (hinj (Subtype.ext
    ((hσ.coe_apply hf u).trans (hfg.trans (hσ.coe_apply hg u).symm))))⟩

/-- Any map out of `T.tSpan U` constructible by `α` into a `T`-space is a `T`-morphism. -/
theorem IsConstructibleBy.isTMorphism {U S₂ : Set D} (hS₂ : T.IsTSpace S₂) {α : U → D}
    {σ : T.tSpan U → S₂} (hcons : IsConstructibleBy T U σ α) : T.IsTMorphism (T.tSpan U) S₂ σ := by
  refine (isTMorphism_iff_of_isTSpace (T.isTSpace_tSpan U) hS₂).mpr fun g hg a ↦ ?_
  rcases mem_tSpan_iff.mp a.2 with ⟨f, hf, u, hu, hfa⟩
  have h1 : a = ⟨f u, mem_tSpan_iff.mpr ⟨f, hf, u, hu, rfl⟩⟩ := Subtype.ext hfa.symm
  have h2 : (⟨g a.1, (T.isTSpace_tSpan U).apply_mem a.2 hg⟩ : T.tSpan U) =
      ⟨(g ∘ f) u, mem_tSpan_iff.mpr ⟨g ∘ f, T.comp_mem hg hf, u, hu, rfl⟩⟩ :=
    Subtype.ext (congrArg g hfa.symm)
  rw [h2, hcons ⟨u, hu⟩ (g ∘ f) (T.comp_mem hg hf), h1, hcons ⟨u, hu⟩ f hf]; rfl

private lemma exists_constructible_of_arrowSet {U : Set D} {α : U → D}
    (hα : ArrowSet (T : Set (D → D)) U α) :
    ∃ σ : T.tSpan U → T.tSpan (Set.range α), IsConstructibleBy T U σ α := by
  have hex : ∀ a : T.tSpan U, ∃ b ∈ T.tSpan (Set.range α),
      ∀ f (_ : f ∈ T), ∀ u : U, f u.1 = a.1 → b = f (α u) := fun a ↦ by
    rcases mem_tSpan_iff.mp a.2 with ⟨f₀, hf₀, u₀, hu₀, hfa⟩
    exact ⟨f₀ (α ⟨u₀, hu₀⟩), mem_tSpan_iff.mpr ⟨f₀, hf₀, α ⟨u₀, hu₀⟩, ⟨⟨u₀, hu₀⟩, rfl⟩, rfl⟩,
      fun f hf u hfu ↦ hα f₀ hf₀ f hf ⟨u₀, hu₀⟩ u (hfa.trans hfu.symm)⟩
  choose σval hσ_span hσ_eq using hex
  exact ⟨fun a ↦ ⟨σval a, hσ_span a⟩, fun u f hf ↦ hσ_eq _ f hf u rfl⟩

private lemma arrowSet_of_isConstructibleBy {U S₂ : Set D} {α : U → D} {σ : T.tSpan U → S₂}
    (hc : IsConstructibleBy T U σ α) : ArrowSet (T : Set (D → D)) U α := fun f hf g hg u w hfw ↦
  (hc u f hf).symm.trans (by
    rw [(Subtype.ext hfw : (⟨f u.1, mem_tSpan_iff.mpr ⟨f, hf, u.1, u.2, rfl⟩⟩ : T.tSpan U) =
      ⟨g w.1, mem_tSpan_iff.mpr ⟨g, hg, w.1, w.2, rfl⟩⟩)]; exact hc w g hg)

private lemma constructible_left_inv {U V : Set D} {α : U → V} {β : V → U}
    (hβα : ∀ u, β (α u) = u) {σ₀ : T.tSpan U → T.tSpan (Set.range fun u : U ↦ (α u : D))}
    {τ₀ : T.tSpan V → T.tSpan (Set.range fun v : V ↦ (β v : D))}
    (hσ₀ : IsConstructibleBy T U σ₀ (fun u ↦ (α u : D)))
    (hτ₀ : IsConstructibleBy T V τ₀ (fun v ↦ (β v : D)))
    (hV : Set.range (fun u : U ↦ (α u : D)) ⊆ V) (a : T.tSpan U) :
    (τ₀ ⟨(σ₀ a : D), T.tSpan_mono hV (σ₀ a).2⟩ : D) = a.1 := by
  rcases mem_tSpan_iff.mp a.2 with ⟨f, hf, u, hu, hfa⟩
  have hσa : (⟨(σ₀ a : D), T.tSpan_mono hV (σ₀ a).2⟩ : T.tSpan V) =
      ⟨f (α ⟨u, hu⟩ : D), mem_tSpan_iff.mpr ⟨f, hf, _, (α ⟨u, hu⟩).2, rfl⟩⟩ := Subtype.ext <| by
    rw [(Subtype.ext hfa.symm : a = ⟨f u, mem_tSpan_iff.mpr ⟨f, hf, u, hu, rfl⟩⟩)]
    exact hσ₀ ⟨u, hu⟩ f hf
  rw [hσa, hτ₀ (α ⟨u, hu⟩) f hf]; dsimp only; rw [hβα ⟨u, hu⟩, hfa]

/-- `ArrowSingle T u v` holds iff there is a `T`-morphism `T.tSpan {u} → T.tSpan {v}` mapping
`f u` to `f v` for all `f ∈ T`. -/
theorem arrowSingle_iff_exists_morphism {u v : D} : ArrowSingle (T : Set (D → D)) u v ↔
    ∃ σ : T.tSpan {u} → T.tSpan {v}, T.IsTMorphism (T.tSpan {u}) (T.tSpan {v}) σ ∧
      ∀ f (hf : f ∈ T), (σ ⟨f u, mem_tSpan_iff.mpr ⟨f, hf, u, rfl, rfl⟩⟩ : D) = f v := by
  refine ⟨fun huv ↦ ?_, fun ⟨σ, _, hc⟩ f hf g hg hfg ↦ (hc f hf).symm.trans (by
    rw [(Subtype.ext hfg : (⟨f u, mem_tSpan_iff.mpr ⟨f, hf, u, rfl, rfl⟩⟩ : T.tSpan {u}) =
      ⟨g u, mem_tSpan_iff.mpr ⟨g, hg, u, rfl, rfl⟩⟩)]; exact hc g hg)⟩
  rcases exists_constructible_of_arrowSet (T := T) (U := {u}) (α := fun _ ↦ v)
    (fun f hf g hg ⟨_, rfl⟩ ⟨_, rfl⟩ hfw ↦ huv f hf g hg hfw) with ⟨σ₀, hcons₀⟩
  exact ⟨fun a ↦ ⟨(σ₀ a : D), T.tSpan_mono (by rintro _ ⟨_, rfl⟩; rfl) (σ₀ a).2⟩,
    hcons₀.isTMorphism (T.isTSpace_tSpan {v}), fun f hf ↦ hcons₀ ⟨u, rfl⟩ f hf⟩

/-- Every `T`-morphism restricts on any `U ⊆ S₁` to an `ArrowSet` relation. -/
theorem IsTMorphism.arrowSet {S₁ S₂ : Set D} {σ : S₁ → S₂} (hσ : T.IsTMorphism S₁ S₂ σ)
    {U : Set D} (hU : U ⊆ S₁) : ArrowSet (T : Set (D → D)) U (fun u ↦ (σ ⟨u.1, hU u.2⟩ : D)) := by
  intro f hf g hg u w hfw; have h1 := hσ.coe_apply hf ⟨u.1, hU u.2⟩
  rw [(Subtype.ext hfw : (⟨f u.1, hσ.isTSpace_dom.apply_mem (hU u.2) hf⟩ : S₁) =
    ⟨g w.1, hσ.isTSpace_dom.apply_mem (hU w.2) hg⟩)] at h1
  exact h1.symm.trans (hσ.coe_apply hg ⟨w.1, hU w.2⟩)

/-- `ArrowSet T U α` holds iff there is a `T`-morphism `T.tSpan U → T.tSpan (Set.range α)`
constructible by `α`. -/
theorem arrowSet_iff_exists_morphism {U : Set D} {α : U → D} : ArrowSet (T : Set (D → D)) U α ↔
    ∃ σ : T.tSpan U → T.tSpan (Set.range α),
      T.IsTMorphism (T.tSpan U) (T.tSpan (Set.range α)) σ ∧ IsConstructibleBy T U σ α :=
  ⟨fun hα ↦ let ⟨σ, hc⟩ := exists_constructible_of_arrowSet hα
    ⟨σ, hc.isTMorphism (T.isTSpace_tSpan _), hc⟩, fun ⟨_, _, hc⟩ ↦ arrowSet_of_isConstructibleBy hc⟩

/-- `BiArrowSet T U V α` holds iff there is a `T`-isomorphism `T.tSpan U ≃ T.tSpan V`
constructible by `α`. -/
theorem biArrowSet_iff_exists_iso {U V : Set D} {α : U ≃ V} : BiArrowSet (T : Set (D → D)) U V α ↔
    ∃ e : T.tSpan U ≃ T.tSpan V, T.IsTMorphism (T.tSpan U) (T.tSpan V) e ∧
      IsConstructibleBy T U e (fun u ↦ (α u : D)) := by
  have hV := range_coe_equiv α; have hU := range_coe_equiv α.symm
  refine ⟨fun ⟨hUV, hVU⟩ ↦ ?_, fun ⟨e, _, hc⟩ ↦ ⟨arrowSet_of_isConstructibleBy hc,
    arrowSet_of_isConstructibleBy (fun v f hf ↦ by
      have hsub : e ⟨f (α.symm v : D), mem_tSpan_iff.mpr ⟨f, hf, _, (α.symm v).2, rfl⟩⟩ =
          ⟨f v.1, mem_tSpan_iff.mpr ⟨f, hf, v.1, v.2, rfl⟩⟩ :=
        Subtype.ext (by simpa [α.apply_symm_apply v] using hc (α.symm v) f hf)
      simpa [e.symm_apply_apply] using congrArg (fun z : T.tSpan V ↦ (e.symm z : D)) hsub.symm)⟩⟩
  rcases exists_constructible_of_arrowSet hUV with ⟨σ₀, hσ₀⟩
  rcases exists_constructible_of_arrowSet hVU with ⟨τ₀, hτ₀⟩
  exact ⟨Equiv.mk (fun a ↦ ⟨(σ₀ a : D), T.tSpan_mono hV.subset (σ₀ a).2⟩)
      (fun b ↦ ⟨(τ₀ b : D), T.tSpan_mono hU.subset (τ₀ b).2⟩)
      (fun a ↦ Subtype.ext (constructible_left_inv α.symm_apply_apply hσ₀ hτ₀ hV.subset a))
      (fun b ↦ Subtype.ext (constructible_left_inv α.apply_symm_apply hτ₀ hσ₀ hU.subset b)),
    hσ₀.isTMorphism (T.isTSpace_tSpan V), hσ₀⟩

/-- `BiArrowSingle T u v` holds iff there is an equivalence `T.tSpan {u} ≃ T.tSpan {v}` that
is a `T`-morphism mapping `f u` to `f v` for all `f ∈ T`. -/
theorem biArrowSingle_iff_exists_iso {u v : D} : BiArrowSingle (T : Set (D → D)) u v ↔
    ∃ e : T.tSpan {u} ≃ T.tSpan {v}, T.IsTMorphism (T.tSpan {u}) (T.tSpan {v}) e ∧
      ∀ f (hf : f ∈ T), (e ⟨f u, mem_tSpan_iff.mpr ⟨f, hf, u, rfl, rfl⟩⟩ : D) = f v := by
  let α : ({u} : Set D) ≃ ({v} : Set D) := ⟨fun _ ↦ ⟨v, rfl⟩, fun _ ↦ ⟨u, rfl⟩,
    fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm, fun ⟨_, hy⟩ ↦ Subtype.ext hy.symm⟩
  have hbi : BiArrowSingle (T : Set (D → D)) u v ↔ BiArrowSet (T : Set (D → D)) {u} {v} α :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun f hf g hg ⟨_, hu⟩ ⟨_, hw⟩ h ↦ by subst hu hw; exact h1 f hf g hg h,
       fun f hf g hg ⟨_, hu⟩ ⟨_, hw⟩ h ↦ by subst hu hw; exact h2 f hf g hg h⟩,
     fun ⟨h1, h2⟩ ↦ ⟨fun f hf g hg h ↦ h1 f hf g hg ⟨u, rfl⟩ ⟨u, rfl⟩ h,
       fun f hf g hg h ↦ h2 f hf g hg ⟨v, rfl⟩ ⟨v, rfl⟩ h⟩⟩
  rw [hbi, biArrowSet_iff_exists_iso]
  exact ⟨fun ⟨e, he, hc⟩ ↦ ⟨e, he, fun f hf ↦ hc ⟨u, rfl⟩ f hf⟩,
    fun ⟨e, he, hc⟩ ↦ ⟨e, he, fun ⟨_, hu⟩ f hf ↦ by cases hu; exact hc f hf⟩⟩

/-- Any `T`-morphism out of `T.tSpan U` is constructible whenever `U ⊆ T.tSpan U`. -/
theorem isConstructibleBy_of_subset_tSpan {U S₂ : Set D} {σ : T.tSpan U → S₂}
    (hσ : T.IsTMorphism (T.tSpan U) S₂ σ) (hU : U ⊆ T.tSpan U) :
    IsConstructibleBy T U σ (fun u ↦ (σ ⟨u.1, hU u.2⟩ : D)) :=
  fun u _ hf ↦ hσ.coe_apply hf ⟨u.1, hU u.2⟩
end
end Arrows

/-! ### 4. θ-Arrow Constructions, Distributivity, and Constructibility -/

section ThetaArrows
variable {D D₁ D₂ : Type*}

/-- `θ`-arrow relation on `U : Set D₁` relative to `α : U → D₂`. -/
def ThetaArrowSet (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (U : Set D₁) (α : U → D₂) : Prop :=
  ∀ f ∈ Prod.fst '' θ, ∀ g ∈ Prod.fst '' θ, ∀ u w : U,
    f u.1 = g w.1 → ∃ y : D₂, y ∈ thetaEval θ f (α u) ∧ y ∈ thetaEval θ g (α w)

theorem thetaArrowSet_def (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (U : Set D₁) (α : U → D₂) :
    ThetaArrowSet θ U α = (∀ f ∈ Prod.fst '' θ, ∀ g ∈ Prod.fst '' θ, ∀ u w : U,
      f u.1 = g w.1 → ∃ y : D₂, y ∈ thetaEval θ f (α u) ∧ y ∈ thetaEval θ g (α w)) := by rfl

@[simp, grind =] theorem thetaArrowSet_iff {θ : Set ((D₁ → D₁) × (D₂ → D₂))}
    {U : Set D₁} {α : U → D₂} : ThetaArrowSet θ U α ↔
      ∀ f ∈ Prod.fst '' θ, ∀ g ∈ Prod.fst '' θ, ∀ u w : U,
        f u.1 = g w.1 → ∃ y : D₂, y ∈ thetaEval θ f (α u) ∧ y ∈ thetaEval θ g (α w) := by rfl

/-- Bidirectional `θ`-arrow condition for an equivalence `α : U ≃ V`. -/
def ThetaBiArrowSet (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (U : Set D₁) (V : Set D₂)
    (α : U ≃ V) : Prop :=
  ThetaArrowSet θ U (fun u ↦ (α u : D₂)) ∧ ThetaArrowSet (relInv θ) V (fun v ↦ (α.symm v : D₁))

theorem thetaBiArrowSet_def (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (U : Set D₁) (V : Set D₂)
    (α : U ≃ V) : ThetaBiArrowSet θ U V α = (ThetaArrowSet θ U (fun u ↦ (α u : D₂)) ∧
      ThetaArrowSet (relInv θ) V (fun v ↦ (α.symm v : D₁))) := by rfl

@[grind =] theorem thetaBiArrowSet_iff {θ : Set ((D₁ → D₁) × (D₂ → D₂))} {U : Set D₁}
    {V : Set D₂} {α : U ≃ V} : ThetaBiArrowSet θ U V α ↔
      ThetaArrowSet θ U (fun u ↦ (α u : D₂)) ∧
        ThetaArrowSet (relInv θ) V (fun v ↦ (α.symm v : D₁)) := by rfl

/-- Distributivity of an operator relation `θ` on `A : Set D₂` under operator composition. -/
def IsThetaDistributive (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (A : Set D₂) : Prop :=
  ∀ f ∈ Prod.fst '' θ, ∀ g ∈ Prod.fst '' θ, ∀ a ∈ A,
    ∃ y z : D₂, y ∈ thetaEval θ g a ∧ z ∈ thetaEval θ f y ∧ z ∈ thetaEval θ (f ∘ g) a

theorem isThetaDistributive_def (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (A : Set D₂) :
    IsThetaDistributive θ A = (∀ f ∈ Prod.fst '' θ, ∀ g ∈ Prod.fst '' θ, ∀ a ∈ A,
      ∃ y z : D₂, y ∈ thetaEval θ g a ∧ z ∈ thetaEval θ f y ∧ z ∈ thetaEval θ (f ∘ g) a) := by rfl

@[simp, grind =] theorem isThetaDistributive_iff {θ : Set ((D₁ → D₁) × (D₂ → D₂))}
    {A : Set D₂} : IsThetaDistributive θ A ↔
      ∀ f ∈ Prod.fst '' θ, ∀ g ∈ Prod.fst '' θ, ∀ a ∈ A,
        ∃ y z : D₂, y ∈ thetaEval θ g a ∧ z ∈ thetaEval θ f y ∧ z ∈ thetaEval θ (f ∘ g) a := by rfl

theorem IsThetaDistributive.mono {θ : Set ((D₁ → D₁) × (D₂ → D₂))} {A B : Set D₂}
    (hB : IsThetaDistributive θ B) (hAB : A ⊆ B) : IsThetaDistributive θ A :=
  fun f hf g hg a ha ↦ hB f hf g hg a (hAB ha)

theorem IsThetaDistributive.isThetaMapOn {θ : Set ((D₁ → D₁) × (D₂ → D₂))} {A : Set D₂}
    (hθ : IsThetaDistributive θ A) : IsThetaMapOn θ A :=
  isThetaMapOn_iff_dom_thetaEval.mpr fun f hf a ha ↦
    let ⟨y, _, hy, _⟩ := hθ f hf f hf a ha; Part.dom_iff_mem.mpr ⟨y, hy⟩

/-- A map `φ : T₁.tSpan U → S₂` is *`θ`-constructible by `α : U → D₂`* if
`(φ (f u) : D₂) ∈ thetaEval θ f (α u)` for all `u ∈ U` and `f ∈ T₁`. -/
def IsThetaConstructibleBy (T₁ : OperatorSemigroup D₁)
    (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (U : Set D₁) {S₂ : Set D₂}
    (φ : T₁.tSpan U → S₂) (α : U → D₂) : Prop :=
  ∀ u : U, ∀ f (hf : f ∈ T₁),
    (φ ⟨f u.1, mem_tSpan_iff.mpr ⟨f, hf, u.1, u.2, rfl⟩⟩ : D₂) ∈ thetaEval θ f (α u)

theorem isThetaConstructibleBy_def (T₁ : OperatorSemigroup D₁)
    (θ : Set ((D₁ → D₁) × (D₂ → D₂))) (U : Set D₁) {S₂ : Set D₂}
    (φ : T₁.tSpan U → S₂) (α : U → D₂) : IsThetaConstructibleBy T₁ θ U φ α =
      (∀ u : U, ∀ f (hf : f ∈ T₁),
        (φ ⟨f u.1, mem_tSpan_iff.mpr ⟨f, hf, u.1, u.2, rfl⟩⟩ : D₂) ∈ thetaEval θ f (α u)) := by rfl

@[simp, grind =] theorem isThetaConstructibleBy_iff {T₁ : OperatorSemigroup D₁}
    {θ : Set ((D₁ → D₁) × (D₂ → D₂))} {U : Set D₁} {S₂ : Set D₂}
    {φ : T₁.tSpan U → S₂} {α : U → D₂} : IsThetaConstructibleBy T₁ θ U φ α ↔
      ∀ u : U, ∀ f (hf : f ∈ T₁),
        (φ ⟨f u.1, mem_tSpan_iff.mpr ⟨f, hf, u.1, u.2, rfl⟩⟩ : D₂) ∈ thetaEval θ f (α u) := by rfl

section
variable {T₁ : OperatorSemigroup D₁} {T₂ : OperatorSemigroup D₂}
  {θ : Set ((D₁ → D₁) × (D₂ → D₂))}

/-- Every `θ`-morphism induces a `ThetaArrowSet` relation on any `U ⊆ S₁`. -/
theorem IsThetaMorphism.thetaArrowSet {S₁ : Set D₁} {S₂ : Set D₂} {φ : S₁ → S₂}
    (hφ : IsThetaMorphism T₁ T₂ θ S₁ S₂ φ) {U : Set D₁} (hU : U ⊆ S₁) :
    ThetaArrowSet θ U (fun u ↦ (φ ⟨u.1, hU u.2⟩ : D₂)) := by
  intro f ⟨⟨_, g₁⟩, hg₁, rfl⟩ g ⟨⟨_, g₂⟩, hg₂, rfl⟩ u w hfw
  have hfu := hφ.isTSpace_dom.apply_mem (hU u.2) (hφ.subset_prod hg₁).1
  have hgw := hφ.isTSpace_dom.apply_mem (hU w.2) (hφ.subset_prod hg₂).1
  have h1 := hφ.apply_mem_thetaEval ⟨(_, g₁), hg₁, rfl⟩ ⟨u.1, hU u.2⟩ hfu
  rw [(Subtype.ext hfw : (⟨_, hfu⟩ : S₁) = ⟨_, hgw⟩)] at h1
  exact ⟨_, h1, hφ.apply_mem_thetaEval ⟨(_, g₂), hg₂, rfl⟩ ⟨w.1, hU w.2⟩ hgw⟩

private lemma exists_thetaConstructible_of_thetaArrowSet
    (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _)) (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁)))
    {U : Set D₁} {α : U → D₂} (hα : ThetaArrowSet θ U α) :
    ∃ φ : T₁.tSpan U → T₂.tSpan (Set.range α), IsThetaConstructibleBy T₁ θ U φ α := by
  have hmem : ∀ a : T₁.tSpan U, ∃ y ∈ T₂.tSpan (Set.range α),
      ∀ f (_ : f ∈ T₁), ∀ u : U, f u.1 = a.1 → y ∈ thetaEval θ f (α u) := fun a ↦ by
    rcases mem_tSpan_iff.mp a.2 with ⟨f₀, hf₀, u₀, hu₀, hfa⟩
    rcases hα f₀ (hθ_fst ▸ hf₀) f₀ (hθ_fst ▸ hf₀) ⟨u₀, hu₀⟩ ⟨u₀, hu₀⟩ rfl with ⟨y, hy, _⟩
    rcases (mem_thetaEval_iff.mp hy).1 with ⟨g₀, hg₀⟩
    refine ⟨y, mem_tSpan_iff.mpr ⟨g₀, (hθ hg₀).2, _, ⟨⟨u₀, hu₀⟩, rfl⟩, eq_of_mem_thetaEval hy hg₀⟩,
      fun f hf u hfu ↦ ?_⟩
    rcases hα f₀ (hθ_fst ▸ hf₀) f (hθ_fst ▸ hf) ⟨u₀, hu₀⟩ u (hfa.trans hfu.symm) with ⟨_, hy'₀, hy'⟩
    rwa [Part.mem_unique hy hy'₀]
  choose φval hφ_span hφ_eval using hmem
  exact ⟨fun a ↦ ⟨φval a, hφ_span a⟩, fun u f hf ↦ hφ_eval _ f hf u rfl⟩

private lemma thetaArrowSet_of_isThetaConstructibleBy
    (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁))) {U : Set D₁} {S₂ : Set D₂}
    {α : U → D₂} {φ : T₁.tSpan U → S₂} (hc : IsThetaConstructibleBy T₁ θ U φ α) :
    ThetaArrowSet θ U α := fun f hf g hg u w hfw ↦ by
  have hfT : f ∈ T₁ := by rw [← SetLike.mem_coe, ← hθ_fst]; exact hf
  have hgT : g ∈ T₁ := by rw [← SetLike.mem_coe, ← hθ_fst]; exact hg
  refine ⟨_, hc u f hfT, ?_⟩
  rw [(Subtype.ext hfw : (⟨f u.1, mem_tSpan_iff.mpr ⟨f, hfT, u.1, u.2, rfl⟩⟩ : T₁.tSpan U) =
    ⟨g w.1, mem_tSpan_iff.mpr ⟨g, hgT, w.1, w.2, rfl⟩⟩)]; exact hc w g hgT

private lemma thetaConstructible_left_inv (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _))
    {U : Set D₁} {V : Set D₂} {α : U → V} {β : V → U} (hβα : ∀ u, β (α u) = u)
    {φ₀ : T₁.tSpan U → T₂.tSpan (Set.range fun u : U ↦ (α u : D₂))}
    {ψ₀ : T₂.tSpan V → T₁.tSpan (Set.range fun v : V ↦ (β v : D₁))}
    (hφ₀ : IsThetaConstructibleBy T₁ θ U φ₀ (fun u ↦ (α u : D₂)))
    (hψ₀ : IsThetaConstructibleBy T₂ (relInv θ) V ψ₀ (fun v ↦ (β v : D₁)))
    (hV : Set.range (fun u : U ↦ (α u : D₂)) ⊆ V) (a : T₁.tSpan U) :
    (ψ₀ ⟨(φ₀ a : D₂), T₂.tSpan_mono hV (φ₀ a).2⟩ : D₁) = a.1 := by
  rcases mem_tSpan_iff.mp a.2 with ⟨f, hf, u, hu, hfa⟩
  have hmem : (φ₀ a : D₂) ∈ thetaEval θ f (α ⟨u, hu⟩ : D₂) := by
    rw [(Subtype.ext hfa.symm : a = ⟨f u, mem_tSpan_iff.mpr ⟨f, hf, u, hu, rfl⟩⟩)]
    exact hφ₀ ⟨u, hu⟩ f hf
  rcases (mem_thetaEval_iff.mp hmem).1 with ⟨g, hfg⟩
  rw [(Subtype.ext (eq_of_mem_thetaEval hmem hfg).symm :
    (⟨(φ₀ a : D₂), T₂.tSpan_mono hV (φ₀ a).2⟩ : T₂.tSpan V) =
      ⟨g (α ⟨u, hu⟩ : D₂), mem_tSpan_iff.mpr ⟨g, (hθ hfg).2, _, (α ⟨u, hu⟩).2, rfl⟩⟩)]
  have hEq := eq_of_mem_thetaEval (hψ₀ (α ⟨u, hu⟩) g (hθ hfg).2) (mem_relInv_iff.mpr hfg)
  dsimp only at hEq; rw [hβα ⟨u, hu⟩] at hEq; exact hEq.symm.trans hfa

/-- Under `IsThetaDistributive θ (Set.range α)`, a `θ`-constructible map into a `T₂`-space is
a `θ`-morphism. -/
theorem IsThetaConstructibleBy.isThetaMorphism (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _))
    (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁))) {U : Set D₁} {S₂ : Set D₂}
    (hS₂ : T₂.IsTSpace S₂) {α : U → D₂} (hdist : IsThetaDistributive θ (Set.range α))
    {φ : T₁.tSpan U → S₂} (hcons : IsThetaConstructibleBy T₁ θ U φ α) :
    IsThetaMorphism T₁ T₂ θ (T₁.tSpan U) S₂ φ := by
  refine ⟨T₁.isTSpace_tSpan U, hS₂, hθ, fun f hf a ha ↦ ?_⟩
  have hfT : f ∈ T₁ := by rw [← SetLike.mem_coe, ← hθ_fst]; exact hf
  rcases mem_tSpan_iff.mp a.2 with ⟨g, hg, u, hu, hga⟩
  rcases hdist f hf g (hθ_fst ▸ hg) (α ⟨u, hu⟩) ⟨⟨u, hu⟩, rfl⟩ with ⟨y, z, hyg, hzf, hzfg⟩
  have hy_eq : (φ a : D₂) = y := Part.mem_unique
    (by rw [(Subtype.ext hga.symm : a = ⟨g u, mem_tSpan_iff.mpr ⟨g, hg, u, hu, rfl⟩⟩)]
        exact hcons ⟨u, hu⟩ g hg) hyg
  have hfa_eq : (⟨f a.1, ha⟩ : T₁.tSpan U) =
      ⟨(f ∘ g) u, mem_tSpan_iff.mpr ⟨f ∘ g, T₁.comp_mem hfT hg, u, hu, rfl⟩⟩ :=
    Subtype.ext (congrArg f hga.symm)
  exact ⟨z, hy_eq ▸ hzf,
    Part.mem_unique (by rw [hfa_eq]; exact hcons _ (f ∘ g) (T₁.comp_mem hfT hg)) hzfg⟩

/-- Without distributivity, `ThetaArrowSet θ U α` is equivalent to the existence of a
`θ`-constructible map `T₁.tSpan U → T₂.tSpan (Set.range α)`. -/
theorem thetaArrowSet_iff_exists_constructible (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _))
    (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁))) {U : Set D₁} {α : U → D₂} :
    ThetaArrowSet θ U α ↔
      ∃ φ : T₁.tSpan U → T₂.tSpan (Set.range α), IsThetaConstructibleBy T₁ θ U φ α :=
  ⟨exists_thetaConstructible_of_thetaArrowSet hθ hθ_fst,
   fun ⟨_, hc⟩ ↦ thetaArrowSet_of_isThetaConstructibleBy hθ_fst hc⟩

/-- Under distributivity on `Set.range α`, `ThetaArrowSet θ U α` is equivalent to the
existence of a `θ`-constructible `θ`-morphism `T₁.tSpan U → T₂.tSpan (Set.range α)`. -/
theorem thetaArrowSet_iff_exists_morphism (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _))
    (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁))) {U : Set D₁} {α : U → D₂}
    (hdist : IsThetaDistributive θ (Set.range α)) : ThetaArrowSet θ U α ↔
      ∃ φ : T₁.tSpan U → T₂.tSpan (Set.range α),
        IsThetaMorphism T₁ T₂ θ (T₁.tSpan U) (T₂.tSpan (Set.range α)) φ ∧
          IsThetaConstructibleBy T₁ θ U φ α :=
  ⟨fun hα ↦ let ⟨φ, hc⟩ := exists_thetaConstructible_of_thetaArrowSet hθ hθ_fst hα
    ⟨φ, hc.isThetaMorphism hθ hθ_fst (T₂.isTSpace_tSpan _) hdist, hc⟩,
   fun ⟨_, _, hc⟩ ↦ thetaArrowSet_of_isThetaConstructibleBy hθ_fst hc⟩

/-- Under distributivity on `V`, `ThetaBiArrowSet θ U V α` is equivalent to the existence of
a `θ`-constructible `θ`-isomorphism `T₁.tSpan U ≃ T₂.tSpan V`. -/
theorem thetaBiArrowSet_iff_exists_iso (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _))
    (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁)))
    (hθ_snd : Prod.snd '' θ = (T₂ : Set (D₂ → D₂)))
    {U : Set D₁} {V : Set D₂} {α : U ≃ V} (hdist : IsThetaDistributive θ V) :
    ThetaBiArrowSet θ U V α ↔ ∃ e : T₁.tSpan U ≃ T₂.tSpan V,
      IsThetaIso T₁ T₂ θ (T₁.tSpan U) (T₂.tSpan V) e ∧
        IsThetaConstructibleBy T₁ θ U e (fun u ↦ (α u : D₂)) := by
  have hV := range_coe_equiv α; have hU := range_coe_equiv α.symm
  have hθ_rel : Prod.fst '' relInv θ = (T₂ : Set (D₂ → D₂)) := (fst_image_relInv θ).trans hθ_snd
  constructor
  · rintro ⟨hUV, hVU⟩
    rcases exists_thetaConstructible_of_thetaArrowSet hθ hθ_fst hUV with ⟨φ₀, hφ₀⟩
    rcases exists_thetaConstructible_of_thetaArrowSet (relInv_subset_prod hθ) hθ_rel hVU with
      ⟨ψ₀, hψ₀⟩
    exact ⟨Equiv.mk (fun a ↦ ⟨(φ₀ a : D₂), T₂.tSpan_mono hV.subset (φ₀ a).2⟩)
        (fun b ↦ ⟨(ψ₀ b : D₁), T₁.tSpan_mono hU.subset (ψ₀ b).2⟩)
        (fun a ↦ Subtype.ext
          (thetaConstructible_left_inv hθ α.symm_apply_apply hφ₀ hψ₀ hV.subset a))
        (fun b ↦ Subtype.ext (thetaConstructible_left_inv (relInv_subset_prod hθ)
          α.apply_symm_apply hψ₀ (by simpa [relInv_relInv] using hφ₀) hU.subset b)),
      hφ₀.isThetaMorphism hθ hθ_fst (T₂.isTSpace_tSpan V) (hdist.mono hV.subset), hφ₀⟩
  · rintro ⟨e, _, hcons⟩
    have hcs : IsThetaConstructibleBy T₂ (relInv θ) V e.symm (fun v ↦ (α.symm v : D₁)) :=
      fun v g hg ↦ mem_thetaEval_iff.mpr ⟨by
          rcases (hθ_snd ▸ hg : g ∈ Prod.snd '' θ) with ⟨⟨f, _⟩, hfg', rfl⟩
          exact ⟨f, mem_relInv_iff.mpr hfg'⟩,
        fun f hgf ↦ by
          rw [mem_relInv_iff] at hgf
          have hsub : e ⟨f (α.symm v : D₁),
              mem_tSpan_iff.mpr ⟨f, (hθ hgf).1, _, (α.symm v).2, rfl⟩⟩ =
              ⟨g v.1, mem_tSpan_iff.mpr ⟨g, hg, v.1, v.2, rfl⟩⟩ := Subtype.ext <| by
            have hm := hcons (α.symm v) f (hθ hgf).1; dsimp only at hm
            rw [α.apply_symm_apply v] at hm; exact (eq_of_mem_thetaEval hm hgf).symm
          simpa [e.symm_apply_apply] using congrArg (fun z : T₂.tSpan V ↦ (e.symm z : D₁)) hsub⟩
    exact ⟨thetaArrowSet_of_isThetaConstructibleBy hθ_fst hcons,
      thetaArrowSet_of_isThetaConstructibleBy hθ_rel hcs⟩

/-- Any `θ`-morphism out of `T₁.tSpan U` is `θ`-constructible when `U ⊆ T₁.tSpan U` and
`Prod.fst '' θ = T₁`. -/
theorem isThetaConstructibleBy_of_subset_tSpan (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁)))
    {U : Set D₁} {S₂ : Set D₂} {φ : T₁.tSpan U → S₂}
    (hφ : IsThetaMorphism T₁ T₂ θ (T₁.tSpan U) S₂ φ) (hU : U ⊆ T₁.tSpan U) :
    IsThetaConstructibleBy T₁ θ U φ (fun u ↦ (φ ⟨u.1, hU u.2⟩ : D₂)) := fun u f hf ↦
  hφ.apply_mem_thetaEval (hθ_fst ▸ hf) ⟨u.1, hU u.2⟩ (mem_tSpan_iff.mpr ⟨f, hf, u.1, u.2, rfl⟩)

private lemma mem_generated_singleton_iff_iterate {g f : D → D} :
    f ∈ generated {g} ↔ ∃ k : ℕ, f = g^[k + 1] := by
  refine ⟨fun hf ↦ generated_induction (P := fun h ↦ ∃ k : ℕ, h = g^[k + 1])
    (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact ⟨0, rfl⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
      ⟨a + b + 1, by subst ha hb; rw [← Function.iterate_add]; congr 1; omega⟩) hf, ?_⟩
  rintro ⟨k, rfl⟩; induction k with
  | zero => exact mem_generated_of_mem (Set.mem_singleton g)
  | succ k ih =>
    rw [Function.iterate_succ']; exact (generated {g}).comp_mem (mem_generated_of_mem rfl) ih

/-- Every `θ`-morphism `T₁.tSpan U → T₂.tSpan V` from `T₁ = generated {g}` is `θ`-constructible
by some `α : U → V ∪ T₂.tSpan V` when `Prod.fst '' θ = T₁`, `Prod.snd '' θ = T₂`, and `θ` is
distributive on `V ∪ T₂.tSpan V`. -/
theorem exists_thetaConstructibleBy_of_generated_singleton {g : D₁ → D₁}
    (hT₁ : T₁ = generated {g}) (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁)))
    (hθ_snd : Prod.snd '' θ = (T₂ : Set (D₂ → D₂))) {U : Set D₁} {V : Set D₂}
    (hdist : IsThetaDistributive θ (V ∪ T₂.tSpan V)) {φ : T₁.tSpan U → T₂.tSpan V}
    (hφ : IsThetaMorphism T₁ T₂ θ (T₁.tSpan U) (T₂.tSpan V) φ) :
    ∃ α : U → D₂, (∀ u : U, α u ∈ V ∪ T₂.tSpan V) ∧ IsThetaConstructibleBy T₁ θ U φ α := by
  have hgT₁ : g ∈ T₁ := hT₁ ▸ mem_generated_of_mem (Set.mem_singleton g)
  have hg_fst : g ∈ Prod.fst '' θ := hθ_fst ▸ hgT₁
  have hbase : ∀ u : U, ∃ a ∈ V ∪ T₂.tSpan V,
      (φ ⟨g u.1, mem_tSpan_iff.mpr ⟨g, hgT₁, u.1, u.2, rfl⟩⟩ : D₂) ∈ thetaEval θ g a := fun u ↦ by
    let b := φ ⟨g u.1, mem_tSpan_iff.mpr ⟨g, hgT₁, u.1, u.2, rfl⟩⟩
    rcases mem_tSpan_iff.mp b.2 with ⟨h, hhT₂, v, hv, hbv⟩
    rcases (hθ_snd ▸ hhT₂ : h ∈ Prod.snd '' θ) with ⟨p, hpθ, hph⟩
    have hf₁h : (p.1, h) ∈ θ := hph ▸ hpθ
    rcases mem_generated_singleton_iff_iterate.mp
      (hT₁ ▸ (hφ.subset_prod hf₁h).1 : p.1 ∈ generated {g}) with ⟨m, hm⟩
    rw [hm] at hf₁h; cases m with
    | zero =>
      rcases hdist g hg_fst g hg_fst v (Or.inl hv) with ⟨y, _, hy, _⟩
      exact ⟨v, Or.inl hv, by change b.1 ∈ _; rwa [← hbv, eq_of_mem_thetaEval hy hf₁h]⟩
    | succ r =>
      have hgr : g^[r + 1] ∈ T₁ := hT₁ ▸ mem_generated_singleton_iff_iterate.mpr ⟨r, rfl⟩
      rcases hdist g hg_fst (g^[r + 1]) (hθ_fst ▸ hgr) v (Or.inl hv) with ⟨y, z, hy, hz, hzc⟩
      rcases (mem_thetaEval_iff.mp hy).1 with ⟨h₀, hh₀⟩
      have hzc' : z ∈ thetaEval θ (g^[r + 2]) v := by
        simpa only [← Function.iterate_succ'] using hzc
      refine ⟨y, Or.inr (mem_tSpan_iff.mpr
        ⟨h₀, (hφ.subset_prod hh₀).2, v, hv, eq_of_mem_thetaEval hy hh₀⟩), ?_⟩
      change b.1 ∈ _; rwa [← hbv, eq_of_mem_thetaEval hzc' hf₁h]
  choose α hα_mem hα_base using hbase
  have hiter : ∀ (u : U) (k : ℕ) (hgk : g^[k + 1] ∈ T₁),
      (φ ⟨g^[k + 1] u.1, mem_tSpan_iff.mpr ⟨g^[k + 1], hgk, u.1, u.2, rfl⟩⟩ : D₂) ∈
        thetaEval θ (g^[k + 1]) (α u) := fun u k ↦ by
    induction k with
    | zero => exact fun _ ↦ hα_base u
    | succ k ih =>
      intro hgk2
      have hgk : g^[k + 1] ∈ T₁ := hT₁ ▸ mem_generated_singleton_iff_iterate.mpr ⟨k, rfl⟩
      rcases hdist g hg_fst (g^[k + 1]) (hθ_fst ▸ hgk) (α u) (hα_mem u) with ⟨y, z, hy, hz, hzc⟩
      have hsub : (⟨g^[k + 2] u.1, mem_tSpan_iff.mpr ⟨g^[k + 2], hgk2, u.1, u.2, rfl⟩⟩ :
            T₁.tSpan U) = ⟨g (g^[k + 1] u.1), hφ.isTSpace_dom.apply_mem
              (mem_tSpan_iff.mpr ⟨g^[k + 1], hgk, u.1, u.2, rfl⟩) hgT₁⟩ :=
        Subtype.ext (Function.iterate_succ_apply' g (k + 1) u.1)
      have hstep : (φ ⟨g^[k + 2] u.1, mem_tSpan_iff.mpr ⟨g^[k + 2], hgk2, u.1, u.2, rfl⟩⟩ : D₂) ∈
          thetaEval θ g y := by
        rw [hsub, ← Part.mem_unique (ih hgk) hy]
        exact hφ.apply_mem_thetaEval hg_fst
          ⟨g^[k + 1] u.1, mem_tSpan_iff.mpr ⟨g^[k + 1], hgk, u.1, u.2, rfl⟩⟩ _
      rw [Part.mem_unique hstep hz]; simpa only [← Function.iterate_succ'] using hzc
  exact ⟨α, hα_mem, fun u f hf ↦ by
    rcases mem_generated_singleton_iff_iterate.mp (hT₁ ▸ hf : f ∈ generated {g}) with ⟨k, rfl⟩
    exact hiter u k hf⟩
end

/-- Corollary for `T`-morphisms from `T = generated {g}`: every `T`-morphism
`T.tSpan U → T.tSpan V` is constructible by some `α : U → V ∪ T.tSpan V`. -/
theorem exists_constructibleBy_of_generated_singleton {T : OperatorSemigroup D} {g : D → D}
    (hT : T = generated {g}) {U V : Set D} {σ : T.tSpan U → T.tSpan V}
    (hσ : T.IsTMorphism (T.tSpan U) (T.tSpan V) σ) :
    ∃ α : U → D, (∀ u : U, α u ∈ V ∪ T.tSpan V) ∧ IsConstructibleBy T U σ α := by
  let θ : Set ((D → D) × (D → D)) := (T : Set _).graphOn _root_.id
  have hfst : Prod.fst '' θ = (T : Set (D → D)) := by ext f; simp [θ]
  have hsnd : Prod.snd '' θ = (T : Set (D → D)) := by ext f; simp [θ]
  have hev : ∀ {k : D → D} {x : D}, k ∈ T → k x ∈ thetaEval θ k x := fun {k} {x} hk ↦
    mem_thetaEval_iff.mpr ⟨⟨k, Set.mem_graphOn.mpr ⟨hk, rfl⟩⟩,
      fun _ h ↦ congrFun (Set.mem_graphOn.mp h).2.symm x⟩
  have hdist : IsThetaDistributive θ (V ∪ T.tSpan V) := fun f₁ hf₁ f₂ hf₂ a _ ↦ by
    have h1 : f₁ ∈ T := by rw [← SetLike.mem_coe, ← hfst]; exact hf₁
    have h2 : f₂ ∈ T := by rw [← SetLike.mem_coe, ← hfst]; exact hf₂
    exact ⟨f₂ a, f₁ (f₂ a), hev h2, hev h1, hev (T.comp_mem h1 h2)⟩
  rcases exists_thetaConstructibleBy_of_generated_singleton hT hfst hsnd hdist
    (isThetaMorphism_id_graphOn_iff_isTMorphism.mpr hσ) with ⟨α, hα, hcons⟩
  exact ⟨α, hα, fun u f hf ↦
    (eq_of_mem_thetaEval (hcons u f hf) (Set.mem_graphOn.mpr ⟨hf, rfl⟩)).symm⟩
end ThetaArrows

/-! ### 5. Relation Topology and Graph Characterization -/

section RelationTopology
variable {D : Type*}

/-- The basic relation on `D × D` generated by `(x, y)` under `T`. -/
def basicRelation (T : OperatorSemigroup D) (x y : D) : Set (D × D) :=
  {(x, y)} ∪ {p | ∃ f ∈ T, p = (f x, f y)}

theorem basicRelation_def (T : OperatorSemigroup D) (x y : D) :
    T.basicRelation x y = {(x, y)} ∪ {p | ∃ f ∈ T, p = (f x, f y)} := by rfl

/-- Restriction of `T.basicRelation x.1 y.1` to `S₁ × S₂`. -/
def basicRelationOn (T : OperatorSemigroup D) (S₁ S₂ : Set D) (x : S₁) (y : S₂) :
    Set (S₁ × S₂) := {p : S₁ × S₂ | (p.1.1, p.2.1) ∈ T.basicRelation x.1 y.1}

theorem basicRelationOn_def (T : OperatorSemigroup D) (S₁ S₂ : Set D) (x : S₁) (y : S₂) :
    T.basicRelationOn S₁ S₂ x y =
      {p : S₁ × S₂ | (p.1.1, p.2.1) ∈ T.basicRelation x.1 y.1} := by rfl

/-- The relation topology on `S₁ × S₂` generated by all sets `T.basicRelationOn S₁ S₂ x y`. -/
@[implicit_reducible]
def relationTopology (T : OperatorSemigroup D) (S₁ S₂ : Set D) : TopologicalSpace (S₁ × S₂) :=
  TopologicalSpace.generateFrom (Set.range fun p : S₁ × S₂ ↦ T.basicRelationOn S₁ S₂ p.1 p.2)

theorem relationTopology_def (T : OperatorSemigroup D) (S₁ S₂ : Set D) :
    T.relationTopology S₁ S₂ = TopologicalSpace.generateFrom
      (Set.range fun p : S₁ × S₂ ↦ T.basicRelationOn S₁ S₂ p.1 p.2) := by rfl

/-- The domain in `D` of a relation `R : Set (S₁ × S₂)`. -/
def relDom {S₁ S₂ : Set D} (R : Set (S₁ × S₂)) : Set D :=
  {x : D | ∃ hx : x ∈ S₁, ∃ b : S₂, (⟨x, hx⟩, b) ∈ R}

theorem relDom_def {S₁ S₂ : Set D} (R : Set (S₁ × S₂)) :
    relDom R = {x : D | ∃ hx : x ∈ S₁, ∃ b : S₂, (⟨x, hx⟩, b) ∈ R} := by rfl

@[simp, grind =] theorem mem_relDom_iff {S₁ S₂ : Set D} {R : Set (S₁ × S₂)} {x : D} :
    x ∈ relDom R ↔ ∃ hx : x ∈ S₁, ∃ b : S₂, (⟨x, hx⟩, b) ∈ R := by rfl

theorem relDom_subset {S₁ S₂ : Set D} {R : Set (S₁ × S₂)} : relDom R ⊆ S₁ := fun _ ⟨hx, _⟩ ↦ hx

/-- The partial function `relDom R → S₂` induced by a functional relation `R : Set (S₁ × S₂)`. -/
noncomputable def relToFun {S₁ S₂ : Set D} {R : Set (S₁ × S₂)}
    (_hfunc : ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂) (x : relDom R) : S₂ :=
  Classical.choose (mem_relDom_iff.mp x.2).choose_spec

theorem relToFun_def {S₁ S₂ : Set D} {R : Set (S₁ × S₂)}
    (hfunc : ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂) (x : relDom R) :
    relToFun hfunc x = Classical.choose (mem_relDom_iff.mp x.2).choose_spec := by rfl

section
variable {T : OperatorSemigroup D} {S₁ S₂ : Set D}

@[simp, grind =] theorem mem_basicRelation_iff {x y a b : D} :
    (a, b) ∈ T.basicRelation x y ↔ (a = x ∧ b = y) ∨ ∃ f ∈ T, f x = a ∧ f y = b := by
  simp only [basicRelation_def, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq,
    Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨f, hf, he⟩ ↦ Or.inr ⟨f, hf, he.1.symm, he.2.symm⟩,
    fun h ↦ h.elim Or.inl fun ⟨f, hf, ha, hb⟩ ↦ Or.inr ⟨f, hf, ha.symm, hb.symm⟩⟩

theorem pair_mem_basicRelation (T : OperatorSemigroup D) (x y : D) :
    (x, y) ∈ T.basicRelation x y := mem_basicRelation_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem basicRelation_subset_of_mem {x y a b : D} (hab : (a, b) ∈ T.basicRelation x y) :
    T.basicRelation a b ⊆ T.basicRelation x y := by
  rintro ⟨c, d⟩ hcd; rw [mem_basicRelation_iff] at hab hcd ⊢
  rcases hab with ⟨rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
  · exact hcd
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
    · exact Or.inr ⟨f, hf, rfl, rfl⟩
    · exact Or.inr ⟨g ∘ f, T.comp_mem hg hf, rfl, rfl⟩

@[simp, grind =] theorem mem_basicRelationOn_iff {x a : S₁} {y b : S₂} :
    (a, b) ∈ T.basicRelationOn S₁ S₂ x y ↔
      (a = x ∧ b = y) ∨ ∃ f ∈ T, f x.1 = a.1 ∧ f y.1 = b.1 := by
  simp only [basicRelationOn_def, Set.mem_ofPred_eq, mem_basicRelation_iff, Subtype.ext_iff]

theorem pair_mem_basicRelationOn (T : OperatorSemigroup D) (S₁ S₂ : Set D) (x : S₁) (y : S₂) :
    (x, y) ∈ T.basicRelationOn S₁ S₂ x y := mem_basicRelationOn_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem basicRelationOn_subset_of_mem {x a : S₁} {y b : S₂}
    (hab : (a, b) ∈ T.basicRelationOn S₁ S₂ x y) :
    T.basicRelationOn S₁ S₂ a b ⊆ T.basicRelationOn S₁ S₂ x y :=
  fun _ hp ↦ T.basicRelation_subset_of_mem hab hp

/-- Any intersection of basic relations on `S₁ × S₂` equals the union of the basic relations
at its elements. -/
theorem sInter_basicRelationOn_eq_biUnion (T : OperatorSemigroup D) (S₁ S₂ : Set D)
    {F : Set (Set (S₁ × S₂))}
    (hF : F ⊆ Set.range fun p : S₁ × S₂ ↦ T.basicRelationOn S₁ S₂ p.1 p.2) :
    ⋂₀ F = ⋃ p ∈ ⋂₀ F, T.basicRelationOn S₁ S₂ p.1 p.2 := by
  ext q; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun hq ↦ ⟨q, hq, T.pair_mem_basicRelationOn S₁ S₂ q.1 q.2⟩, fun ⟨p, hp, hqp⟩ U hUF ↦ ?_⟩
  rcases hF hUF with ⟨r, rfl⟩; exact T.basicRelationOn_subset_of_mem (hp _ hUF) hqp

/-- The sets `T.basicRelationOn S₁ S₂ x y` form a topological basis for
`T.relationTopology S₁ S₂`. -/
theorem isTopologicalBasis_basicRelationOn (T : OperatorSemigroup D) (S₁ S₂ : Set D) :
    @TopologicalSpace.IsTopologicalBasis (S₁ × S₂) (T.relationTopology S₁ S₂)
      (Set.range fun p : S₁ × S₂ ↦ T.basicRelationOn S₁ S₂ p.1 p.2) := by
  let _ := T.relationTopology S₁ S₂
  refine (TopologicalSpace.isTopologicalBasis_of_subbasis rfl).isTopologicalBasis_of_exists_subset
    (fun _ hu ↦ TopologicalSpace.isOpen_generateFrom_of_mem hu) ?_
  rintro u ⟨F, ⟨_, hF⟩, rfl⟩ p hp; dsimp only at hp ⊢
  refine ⟨T.basicRelationOn S₁ S₂ p.1 p.2, ⟨p, rfl⟩, T.pair_mem_basicRelationOn S₁ S₂ p.1 p.2, ?_⟩
  rw [T.sInter_basicRelationOn_eq_biUnion S₁ S₂ hF]
  exact Set.subset_biUnion_of_mem (u := fun q : S₁ × S₂ ↦ T.basicRelationOn S₁ S₂ q.1 q.2) hp

/-- A subset `R : Set (S₁ × S₂)` is open in `T.relationTopology S₁ S₂` iff `R` contains
`T.basicRelationOn S₁ S₂ a b` for every `(a, b) ∈ R`. -/
theorem isOpen_relationTopology_iff {R : Set (S₁ × S₂)} :
    @IsOpen (S₁ × S₂) (T.relationTopology S₁ S₂) R ↔
      ∀ p ∈ R, T.basicRelationOn S₁ S₂ p.1 p.2 ⊆ R := by
  let _ := T.relationTopology S₁ S₂
  rw [(T.isTopologicalBasis_basicRelationOn S₁ S₂).isOpen_iff]
  exact ⟨fun h p hp ↦ by
      rcases h p hp with ⟨_, ⟨_, rfl⟩, hpq, hqR⟩
      exact (T.basicRelationOn_subset_of_mem hpq).trans hqR,
    fun h p hp ↦ ⟨_, ⟨p, rfl⟩, T.pair_mem_basicRelationOn S₁ S₂ p.1 p.2, h p hp⟩⟩

/-- A map `σ : S₁ → S₂` between `T`-spaces is a `T`-morphism iff its graph
`Set.univ.graphOn σ` is open in `T.relationTopology S₁ S₂`. -/
theorem isTMorphism_iff_isOpen_graph (hS₁ : T.IsTSpace S₁) (hS₂ : T.IsTSpace S₂) {σ : S₁ → S₂} :
    T.IsTMorphism S₁ S₂ σ ↔
      @IsOpen (S₁ × S₂) (T.relationTopology S₁ S₂) ((Set.univ : Set S₁).graphOn σ) := by
  rw [isTMorphism_iff_of_isTSpace hS₁ hS₂, isOpen_relationTopology_iff]
  refine ⟨fun h ⟨a, b⟩ hab ⟨c, d⟩ hcd ↦ ?_, fun h f hf a ↦ ?_⟩
  · rcases Set.mem_graphOn.mp hab with ⟨_, hσa⟩; dsimp only at hσa
    refine Set.mem_graphOn.mpr ⟨trivial, ?_⟩
    rcases mem_basicRelationOn_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨f, hf, hfa, hfb⟩
    · exact hσa
    · apply Subtype.ext; dsimp only
      rw [(Subtype.ext hfa.symm : c = ⟨f a.1, hS₁.apply_mem a.2 hf⟩), h f hf a, hσa, hfb]
  · have hgr := h (a, σ a) (Set.mem_graphOn.mpr ⟨trivial, rfl⟩)
      (mem_basicRelationOn_iff.mpr (Or.inr ⟨f, hf, rfl, rfl⟩) :
        (⟨f a.1, hS₁.apply_mem a.2 hf⟩, ⟨f (σ a).1, hS₂.apply_mem (σ a).2 hf⟩) ∈
          T.basicRelationOn S₁ S₂ a (σ a))
    rw [Set.mem_graphOn] at hgr; exact congrArg Subtype.val hgr.2

theorem relToFun_mem_rel {R : Set (S₁ × S₂)}
    (hfunc : ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂) (x : relDom R) :
    (⟨x.1, relDom_subset x.2⟩, relToFun hfunc x) ∈ R :=
  Classical.choose_spec (mem_relDom_iff.mp x.2).choose_spec

@[simp] theorem relToFun_eq_iff {R : Set (S₁ × S₂)}
    (hfunc : ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂) {x : relDom R} {b : S₂} :
    relToFun hfunc x = b ↔ (⟨x.1, relDom_subset x.2⟩, b) ∈ R :=
  ⟨fun h ↦ h ▸ relToFun_mem_rel hfunc x, fun hab ↦ hfunc _ _ b (relToFun_mem_rel hfunc x) hab⟩

/-- For a functional relation `R : Set (S₁ × S₂)` whose domain `relDom R` is a `T`-space and
with `S₂` a `T`-space, `relToFun hfunc : relDom R → S₂` is a `T`-morphism iff `R` is open in
`T.relationTopology S₁ S₂`. -/
theorem isTMorphism_graph_iff_isOpen_relationTopology (hS₂ : T.IsTSpace S₂) {R : Set (S₁ × S₂)}
    (hDom : T.IsTSpace (relDom R)) (hfunc : ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂) :
    T.IsTMorphism (relDom R) S₂ (relToFun hfunc) ↔
      @IsOpen (S₁ × S₂) (T.relationTopology S₁ S₂) R := by
  rw [isTMorphism_iff_of_isTSpace hDom hS₂, isOpen_relationTopology_iff]
  refine ⟨fun h ⟨a, b⟩ hab ⟨c, d⟩ hcd ↦ ?_, fun h f hf x ↦ ?_⟩
  · have ha : a.1 ∈ relDom R := ⟨a.2, b, hab⟩
    rcases mem_basicRelationOn_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨f, hf, hfc, hfd⟩
    · exact hab
    · have hfc_dom : c.1 ∈ relDom R := hfc ▸ hDom.apply_mem ha hf
      have hsub : (⟨f a.1, hDom.apply_mem ha hf⟩ : relDom R) = ⟨c.1, hfc_dom⟩ := Subtype.ext hfc
      exact (relToFun_eq_iff hfunc (x := ⟨c.1, hfc_dom⟩)).mp (Subtype.ext <| by
        rw [← hsub, h f hf ⟨a.1, ha⟩, (relToFun_eq_iff hfunc).mpr hab, hfd])
  · have hfx : f x.1 ∈ relDom R := hDom.apply_mem x.2 hf
    let y := relToFun hfunc x
    have hmem := h _ (relToFun_mem_rel hfunc x) (mem_basicRelationOn_iff.mpr
      (Or.inr ⟨f, hf, rfl, rfl⟩) :
        (⟨f x.1, relDom_subset hfx⟩, ⟨f y.1, hS₂.apply_mem y.2 hf⟩) ∈
          T.basicRelationOn S₁ S₂ ⟨x.1, relDom_subset x.2⟩ y)
    exact congrArg Subtype.val ((relToFun_eq_iff hfunc (x := ⟨f x.1, hfx⟩)).mpr hmem)
end
end RelationTopology

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

private def fin2Swap (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

private def fin2Semigroup : OperatorSemigroup (Fin 2) where
  carrier := {_root_.id, fin2Swap}
  comp_mem' := by
    rintro f g (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (funext fun | 0 => rfl | 1 => rfl)

private def fin3H1 (x : Fin 3) : Fin 3 := if x = 2 then 0 else x

private def fin3H2 (x : Fin 3) : Fin 3 := if x = 2 then 1 else x

private def fin3G1 (x : Fin 3) : Fin 3 := if x = 0 then 1 else 0

private def fin3G2 (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 0 else 1

private def fin3Semigroup : OperatorSemigroup (Fin 3) where
  carrier := {fin3H1, fin3H2, fin3G1, fin3G2}
  comp_mem' := by
    have ext3 : ∀ {a b : Fin 3 → Fin 3}, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b :=
      fun h0 h1 h2 ↦ funext fun | 0 => h0 | 1 => h1 | 2 => h2
    rintro f g (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
    all_goals first
      | exact Or.inl (ext3 rfl rfl rfl)
      | exact Or.inr (Or.inl (ext3 rfl rfl rfl))
      | exact Or.inr (Or.inr (Or.inl (ext3 rfl rfl rfl)))
      | exact Or.inr (Or.inr (Or.inr (ext3 rfl rfl rfl)))

/-- Finite witness exhibiting distinct operator semigroups on `Fin 2` and `Fin 3`, a
multi-valued operator relation `θ`, and a nontrivial `θ`-isomorphism. -/
theorem exists_nontrivial_isThetaIso :
    ∃ (T₁ : OperatorSemigroup (Fin 2)) (T₂ : OperatorSemigroup (Fin 3))
      (θ : Set ((Fin 2 → Fin 2) × (Fin 3 → Fin 3)))
      (S₁ : Set (Fin 2)) (S₂ : Set (Fin 3)) (e : S₁ ≃ S₂),
      IsThetaIso T₁ T₂ θ S₁ S₂ e ∧ ¬ IsThetaMapOn θ Set.univ ∧
        IsThetaMapOn (relInv θ) S₁ ∧ ∃ a : S₁, (e a).1.1 ≠ a.1.1 := by
  let S₁ := fin2Semigroup.tSpan {0}; let S₂ := fin3Semigroup.tSpan {0}
  have hS₁ : S₁ = Set.univ := Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    rw [mem_tSpan_iff]; match x with
    | 0 => exact ⟨_root_.id, Or.inl rfl, 0, rfl, rfl⟩
    | 1 => exact ⟨fin2Swap, Or.inr rfl, 0, rfl, rfl⟩⟩
  have hS₂ : S₂ = {(0 : Fin 3), 1} := Set.ext fun x ↦ by
    simp only [S₂, mem_tSpan_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    exact ⟨by rintro ⟨f, hf, _, rfl, rfl⟩; rcases hf with rfl | rfl | rfl | rfl <;> decide,
      fun h ↦ h.elim (fun hx ↦ by subst hx; exact ⟨fin3H1, Or.inl rfl, 0, rfl, rfl⟩)
        (fun hx ↦ by subst hx; exact ⟨fin3G1, Or.inr (Or.inr (Or.inl rfl)), 0, rfl, rfl⟩)⟩
  let e : S₁ ≃ S₂ :=
    ⟨fun a ↦ if a.1 = 0 then ⟨1, hS₂ ▸ Or.inr rfl⟩ else ⟨0, hS₂ ▸ Or.inl rfl⟩,
     fun b ↦ if b.1 = 1 then ⟨0, hS₁ ▸ trivial⟩ else ⟨1, hS₁ ▸ trivial⟩,
     fun ⟨a, _⟩ ↦ by match a with | 0 => rfl | 1 => rfl,
     fun ⟨b, hb⟩ ↦ by rw [hS₂] at hb; rcases hb with rfl | rfl <;> rfl⟩
  let θ : Set ((Fin 2 → Fin 2) × (Fin 3 → Fin 3)) :=
    {(_root_.id, fin3H1), (_root_.id, fin3H2), (fin2Swap, fin3G1), (fin2Swap, fin3G2)}
  have hθ : θ ⊆ (fin2Semigroup : Set _) ×ˢ (fin3Semigroup : Set _) := by
    rintro ⟨f, g⟩ (h | h | h | h) <;> cases h <;>
      exact ⟨by simp [fin2Semigroup], by simp [fin3Semigroup]⟩
  have hiso : IsThetaIso fin2Semigroup fin3Semigroup θ S₁ S₂ e :=
    (isThetaMorphism_iff_of_isTSpace (fin2Semigroup.isTSpace_tSpan {0})
      (fin3Semigroup.isTSpace_tSpan {0}) hθ).mpr fun f g hfg ⟨a, _⟩ ↦ by
      rcases hfg with h | h | h | h <;> cases h <;> match a with | 0 => rfl | 1 => rfl
  refine ⟨fin2Semigroup, fin3Semigroup, θ, S₁, S₂, e, hiso, fun hmap ↦ ?_,
    hiso.isThetaMapOn_relInv, ⟨0, hS₁ ▸ trivial⟩, by simp [e]⟩
  have h2 := hmap (Or.inl rfl) (Or.inr (Or.inl rfl)) (Set.mem_univ (2 : Fin 3))
  simp [fin3H1, fin3H2] at h2

/-- The relation topology on `S₁ × S₂` can be non-discrete while still making the graph of a
nontrivial `T`-morphism open. -/
theorem exists_nonDiscrete_relationTopology_witness :
    ∃ (T : OperatorSemigroup (Fin 2)) (S₁ S₂ : Set (Fin 2)) (σ : S₁ → S₂) (R₀ : Set (S₁ × S₂)),
      T.IsTSpace S₁ ∧ T.IsTSpace S₂ ∧ T.IsTMorphism S₁ S₂ σ ∧
        @IsOpen (S₁ × S₂) (T.relationTopology S₁ S₂) ((Set.univ : Set S₁).graphOn σ) ∧
        ¬ @IsOpen (S₁ × S₂) (T.relationTopology S₁ S₂) R₀ := by
  let U : Set (Fin 2) := Set.univ
  have hS : fin2Semigroup.IsTSpace U := isTSpace_iff.mpr ⟨{0}, Set.ext fun x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ by
      rw [mem_tSpan_iff]; match x with
      | 0 => exact ⟨_root_.id, Or.inl rfl, 0, rfl, rfl⟩
      | 1 => exact ⟨fin2Swap, Or.inr rfl, 0, rfl, rfl⟩⟩⟩
  let σ : U → U := fun a ↦ ⟨fin2Swap a.1, trivial⟩
  have hσ : fin2Semigroup.IsTMorphism U U σ :=
    (isTMorphism_iff_of_isTSpace hS hS).mpr fun f hf ⟨a, _⟩ ↦ by
      rcases hf with rfl | rfl <;> match a with | 0 => rfl | 1 => rfl
  refine ⟨fin2Semigroup, U, U, σ, {(⟨0, trivial⟩, ⟨0, trivial⟩)}, hS, hS, hσ,
    (isTMorphism_iff_isOpen_graph hS hS).mp hσ, ?_⟩
  rw [isOpen_relationTopology_iff]; intro hopen
  have hbad := hopen (⟨0, trivial⟩, ⟨0, trivial⟩) rfl (mem_basicRelationOn_iff.mpr
    (Or.inr ⟨fin2Swap, Or.inr rfl, rfl, rfl⟩) :
      (⟨1, trivial⟩, ⟨1, trivial⟩) ∈ fin2Semigroup.basicRelationOn U U ⟨0, trivial⟩ ⟨0, trivial⟩)
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, and_self] at hbad
  exact absurd (congrArg Subtype.val hbad) (by decide)

end Witnesses

end Semigroup.OperatorSemigroup
