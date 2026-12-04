module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.EnrichedLimits
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Left Adjoint to the Levelwise Nerve and Cocompleteness of Simplicial Categories

This module constructs the left adjoint `levelwiseLeftAdj` to `levelwiseNerve` and proves that
`levelwiseNerve` is reflective, establishing cocompleteness (`HasColimitsOfSize.{u, u}`) of
`EnrichedCat.{u, u + 1, u} SSet.{u}`:

1. **Connected components of simplices**: `piZeroOfSimplex` and its universal property
   `liftPiZeroOfSimplex`.
2. **Simplicial helpers**: elementary face/degeneracy identities and spine morphisms `edgeHomOfLE`,
   `triHomOfLE` shared with the filtered-colimit accessibility proof.
3. **Free/quotient simplicial category `levelwiseLeftObj X`**: objects `SSet.π₀ (X.obj (op ⦋0⦌))`
   and degree-`n` hom-sets obtained as morphisms in the quotient of `Paths (LevelQuivObj X n)` by
   degenerate identities and 2-simplex compositions.
4. **Reflective adjunction & cocompleteness**: `levelwiseAdj : levelwiseLeftAdj ⊣ levelwiseNerve`,
   `Reflective levelwiseNerve`, and `HasColimitsOfSize.{u, u} (EnrichedCat.{u, u + 1, u} SSet.{u})`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open scoped Simplicial

universe u

namespace CategoryTheory.EnrichedCat

/-! ### 1. Connected Components of Simplices -/

/-- Canonical map sending an `n`-simplex of a simplicial set `Y` to its connected component
in `SSet.π₀ Y`. -/
def piZeroOfSimplex {Y : SSet.{u}} {n : SimplexCategoryᵒᵖ} (v : Y.obj n) : SSet.π₀ Y :=
  SSet.π₀.mk (Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op v)

@[simp] lemma piZeroOfSimplex_zero {Y : SSet.{u}} (v : Y _⦋0⦌) :
    piZeroOfSimplex (n := op ⦋0⦌) v = SSet.π₀.mk v := by
  dsimp [piZeroOfSimplex]
  have h : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    congrArg Opposite.op (Subsingleton.elim _ _)
  rw [h, Y.map_id]
  rfl

/-- `piZeroOfSimplex` is invariant under all simplicial operators. -/
lemma piZeroOfSimplex_map {Y : SSet.{u}} {n₁ n₂ : SimplexCategoryᵒᵖ}
    (θ : n₁ ⟶ n₂) (v : Y.obj n₁) :
    piZeroOfSimplex (Y.map θ v) = piZeroOfSimplex v := by
  dsimp [piZeroOfSimplex]
  rw [← types_comp_apply, ← Y.map_comp]
  let j : Fin (n₁.unop.len + 1) := θ.unop.toOrderHom 0
  have hcomp : θ ≫ (SimplexCategory.const ⦋0⦌ n₂.unop 0).op =
      (SimplexCategory.const ⦋0⦌ n₁.unop j).op := by
    apply Quiver.Hom.unop_inj
    ext k
    fin_cases k
    rfl
  rw [hcomp]
  let φ : ⦋1⦌ ⟶ n₁.unop := SimplexCategory.mkHom
    ⟨fun k ↦ if k = 0 then 0 else j, fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact Fin.zero_le j
      · exact absurd hab (by decide)
      · exact le_rfl⟩
  have hsrc : SimplexCategory.δ (1 : Fin 2) ≫ φ = SimplexCategory.const ⦋0⦌ n₁.unop 0 := by
    ext k; fin_cases k; rfl
  have htgt : SimplexCategory.δ (0 : Fin 2) ≫ φ = SimplexCategory.const ⦋0⦌ n₁.unop j := by
    ext k; fin_cases k; rfl
  let e : Y.Edge (Y.map (SimplexCategory.const ⦋0⦌ n₁.unop 0).op v)
      (Y.map (SimplexCategory.const ⦋0⦌ n₁.unop j).op v) :=
    { edge := Y.map φ.op v
      src_eq := by
        change Y.map (SimplexCategory.δ 1).op (Y.map φ.op v) = _
        rw [← types_comp_apply, ← Y.map_comp, ← op_comp, hsrc]
      tgt_eq := by
        change Y.map (SimplexCategory.δ 0).op (Y.map φ.op v) = _
        rw [← types_comp_apply, ← Y.map_comp, ← op_comp, htgt] }
  exact (SSet.π₀.sound e).symm

/-- Universal property of `piZeroOfSimplex`: any simplicial-operator-invariant family
`f : ∀ n, Y.obj n → T` factors through `SSet.π₀ Y`. -/
def liftPiZeroOfSimplex {Y : SSet.{u}} {T : Type u}
    (f : ∀ n : SimplexCategoryᵒᵖ, Y.obj n → T)
    (hf : ∀ ⦃n₁ n₂ : SimplexCategoryᵒᵖ⦄ (θ : n₁ ⟶ n₂) (v : Y.obj n₁), f n₂ (Y.map θ v) = f n₁ v) :
    SSet.π₀ Y → T :=
  SSet.π₀.lift (f (op ⦋0⦌)) fun x₀ x₁ e ↦ by
    have h1 : f (op ⦋0⦌) x₀ = f (op ⦋1⦌) e.edge :=
      (congrArg (f (op ⦋0⦌)) e.src_eq.symm).trans (hf (SimplexCategory.δ (1 : Fin 2)).op e.edge)
    have h2 : f (op ⦋0⦌) x₁ = f (op ⦋1⦌) e.edge :=
      (congrArg (f (op ⦋0⦌)) e.tgt_eq.symm).trans (hf (SimplexCategory.δ (0 : Fin 2)).op e.edge)
    exact h1.trans h2.symm

lemma liftPiZeroOfSimplex_apply {Y : SSet.{u}} {T : Type u}
    (f : ∀ n : SimplexCategoryᵒᵖ, Y.obj n → T)
    (hf : ∀ ⦃n₁ n₂ : SimplexCategoryᵒᵖ⦄ (θ : n₁ ⟶ n₂) (v : Y.obj n₁), f n₂ (Y.map θ v) = f n₁ v)
    {n : SimplexCategoryᵒᵖ} (v : Y.obj n) :
    liftPiZeroOfSimplex f hf (piZeroOfSimplex v) = f n v :=
  hf (SimplexCategory.const ⦋0⦌ n.unop 0).op v

/-! ### 2. Elementary Simplicial Operator and Spine Helpers -/

lemma sim_δ1_σ0 :
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
  ext i; fin_cases i; rfl

lemma sim_δ0_σ0 :
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
  ext i; fin_cases i; rfl

lemma sim_δ1_δ2 :
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
  ext i; fin_cases i; rfl

lemma sim_δ0_δ2 :
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
  ext i; fin_cases i; rfl

lemma sim_δ0_δ0 :
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
  ext i; fin_cases i; rfl

lemma sim_δ2_σ0 :
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
  ext i; fin_cases i <;> rfl

lemma sim_δ0_σ0_two :
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
  ext i; fin_cases i <;> rfl

lemma sim_δ1_σ0_two :
    SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
  ext i; fin_cases i <;> rfl

lemma sim_δ2_σ1_two :
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
  ext i; fin_cases i <;> rfl

lemma sim_δ0_σ1_two :
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
  ext i; fin_cases i <;> rfl

lemma sim_δ1_σ1_two :
    SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
  ext i; fin_cases i <;> rfl

lemma sim_δ2_δ1_three :
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) =
      SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) := by
  ext i; fin_cases i <;> rfl

lemma sim_δ0_δ2_three :
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) =
      SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) := by
  ext i; fin_cases i <;> rfl

lemma sim_δ1_δ1_three :
    SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) =
      SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) := by
  ext i; fin_cases i <;> rfl

lemma bisimp_map_comp_apply (X : SimplicialObject SSet.{u})
    {m₁ m₂ m₃ : SimplexCategoryᵒᵖ} (φ₁ : m₁ ⟶ m₂) (φ₂ : m₂ ⟶ m₃)
    (n : SimplexCategoryᵒᵖ) (x : (X.obj m₁).obj n) :
    (X.map φ₂).app n ((X.map φ₁).app n x) = (X.map (φ₁ ≫ φ₂)).app n x :=
  (types_congr_hom (NatTrans.congr_app (X.map_comp φ₁ φ₂) n) x).symm

lemma src_σ_zero (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (v : (X.obj (op ⦋0⦌)).obj n) :
    (X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
      ((X.map (SimplexCategory.σ (0 : Fin 1)).op).app n v) = v := by
  rw [bisimp_map_comp_apply, ← op_comp, sim_δ1_σ0, op_id, X.map_id]
  rfl

lemma tgt_σ_zero (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (v : (X.obj (op ⦋0⦌)).obj n) :
    (X.map (SimplexCategory.δ (0 : Fin 2)).op).app n
      ((X.map (SimplexCategory.σ (0 : Fin 1)).op).app n v) = v := by
  rw [bisimp_map_comp_apply, ← op_comp, sim_δ0_σ0, op_id, X.map_id]
  rfl

private lemma δ₁_δ₂ (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op ⦋2⦌)).obj n) :
    (X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (2 : Fin 3)).op).app n σ) =
    (X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ) := by
  rw [bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp, sim_δ1_δ2]

private lemma δ₀_δ₂ (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op ⦋2⦌)).obj n) :
    (X.map (SimplexCategory.δ (0 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (2 : Fin 3)).op).app n σ) =
    (X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ) := by
  rw [bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp, sim_δ0_δ2]

private lemma δ₀_δ₀ (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op ⦋2⦌)).obj n) :
    (X.map (SimplexCategory.δ (0 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ) =
    (X.map (SimplexCategory.δ (0 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ) := by
  rw [bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp, sim_δ0_δ0]

/-- Simplicial morphism `⦋1⦌ ⟶ m` sending `0 ↦ i` and `1 ↦ j` for `i ≤ j`. -/
def edgeHomOfLE {m : SimplexCategory} {i j : Fin (m.len + 1)} (h : i ≤ j) : ⦋1⦌ ⟶ m :=
  SimplexCategory.mkHom
    ⟨fun k ↦ if k = 0 then i else j, fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact h
      · exact absurd hab (by decide)
      · exact le_rfl⟩

/-- Simplicial morphism `⦋2⦌ ⟶ m` sending `0 ↦ i`, `1 ↦ j`, `2 ↦ l` for `i ≤ j ≤ l`. -/
def triHomOfLE {m : SimplexCategory} {i j l : Fin (m.len + 1)}
    (h₁ : i ≤ j) (h₂ : j ≤ l) : ⦋2⦌ ⟶ m :=
  SimplexCategory.mkHom
    ⟨fun k ↦ if k = 0 then i else if k = 1 then j else l, fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact h₁
      · exact h₁.trans h₂
      · exact absurd hab (by decide)
      · exact le_rfl
      · exact h₂
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact le_rfl⟩

lemma δ₁_comp_edgeHomOfLE {m : SimplexCategory} {i j : Fin (m.len + 1)} (h : i ≤ j) :
    SimplexCategory.δ (1 : Fin 2) ≫ edgeHomOfLE h = SimplexCategory.const ⦋0⦌ m i := by
  ext k; fin_cases k; rfl

lemma δ₀_comp_edgeHomOfLE {m : SimplexCategory} {i j : Fin (m.len + 1)} (h : i ≤ j) :
    SimplexCategory.δ (0 : Fin 2) ≫ edgeHomOfLE h = SimplexCategory.const ⦋0⦌ m j := by
  ext k; fin_cases k; rfl

lemma edgeHomOfLE_refl {m : SimplexCategory} (i : Fin (m.len + 1)) :
    edgeHomOfLE (le_refl i) = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ m i := by
  ext k; fin_cases k <;> rfl

lemma δ₂_comp_triHomOfLE {m : SimplexCategory} {i j l : Fin (m.len + 1)}
    (h₁ : i ≤ j) (h₂ : j ≤ l) :
    SimplexCategory.δ (2 : Fin 3) ≫ triHomOfLE h₁ h₂ = edgeHomOfLE h₁ := by
  ext k; fin_cases k <;> rfl

lemma δ₀_comp_triHomOfLE {m : SimplexCategory} {i j l : Fin (m.len + 1)}
    (h₁ : i ≤ j) (h₂ : j ≤ l) :
    SimplexCategory.δ (0 : Fin 3) ≫ triHomOfLE h₁ h₂ = edgeHomOfLE h₂ := by
  ext k; fin_cases k <;> rfl

lemma δ₁_comp_triHomOfLE {m : SimplexCategory} {i j l : Fin (m.len + 1)}
    (h₁ : i ≤ j) (h₂ : j ≤ l) :
    SimplexCategory.δ (1 : Fin 3) ≫ triHomOfLE h₁ h₂ = edgeHomOfLE (h₁.trans h₂) := by
  ext k; fin_cases k <;> rfl

/-- Transport a conjugated `ComposableArrows.hom` along an equality of 1-arrows. -/
lemma composableArrows₁_hom_congr {C : Type*} [Category C] {a b : C}
    {c₁ c₂ : ComposableArrows C 1} (hc : c₁ = c₂) (h0 : a = c₁.obj 0) (h1 : c₁.obj 1 = b) :
    eqToHom h0 ≫ c₁.hom ≫ eqToHom h1 = eqToHom (hc ▸ h0) ≫ c₂.hom ≫ eqToHom (hc ▸ h1) := by
  subst hc; rfl

private lemma eqToHom_conj_rfl {C : Type*} [Category C] {a b : C} (f : a ⟶ b)
    (h₁ : a = a) (h₂ : b = b) : eqToHom h₁ ≫ f ≫ eqToHom h₂ = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_conj_cancel {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (f : a₂ ⟶ b₂) :
    eqToHom ha.symm ≫ (eqToHom ha ≫ f ≫ eqToHom hb.symm) ≫ eqToHom hb = f := by
  subst ha hb; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_conj_eq {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₂ = b₁) {f g : a₂ ⟶ b₂} (h : f = g) :
    eqToHom ha ≫ f ≫ eqToHom hb = eqToHom ha ≫ g ≫ eqToHom hb := by
  subst h; rfl

private lemma eqToHom_conj_trans {C : Type*} [Category C] {a₁ a₂ a₃ b₁ b₂ b₃ : C}
    (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₃ = b₂) (hb₂ : b₂ = b₁) (f : a₃ ⟶ b₃) :
    eqToHom ha₁ ≫ (eqToHom ha₂ ≫ f ≫ eqToHom hb₁) ≫ eqToHom hb₂ =
      eqToHom (ha₁.trans ha₂) ≫ f ≫ eqToHom (hb₁.trans hb₂) := by
  subst ha₁ ha₂ hb₁ hb₂; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_id_eqToHom {C : Type*} [Category C] {a b : C}
    (h₁ : a = b) (h₂ : b = a) : eqToHom h₁ ≫ 𝟙 b ≫ eqToHom h₂ = 𝟙 a := by
  subst h₁; simp only [eqToHom_refl, Category.id_comp]

private lemma composableArrows_σ0_hom {C : Type*} [Category C]
    (d : ComposableArrows C 0) :
    ((nerve C).map (SimplexCategory.σ (0 : Fin 1)).op d).hom = 𝟙 (d.obj 0) :=
  d.map_id 0

private lemma levelCatMap_conj {C : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂)
    {a b : LevelCat C n₁} {c : ComposableArrows (LevelCat C n₁) 1}
    (h0 : a = c.obj 0) (h1 : c.obj 1 = b) :
    (levelCatMap C θ).map (eqToHom h0 ≫ c.hom ≫ eqToHom h1) =
      eqToHom (congrArg (levelCatMap C θ).obj h0) ≫
        (((levelwiseNerve.obj C).obj (op ⦋1⦌)).map θ c).hom ≫
        eqToHom (congrArg (levelCatMap C θ).obj h1) := by
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-! ### 3. Free/Quotient Simplicial Category `levelwiseLeftObj X` -/

/-- Object wrapper for the generating quiver at degree `n`. -/
@[ext] structure LevelQuivObj (X : SimplicialObject SSet.{u}) (_ : SimplexCategoryᵒᵖ) :
    Type u where
  /-- Underlying connected component of `X _⦋0⦌`. -/
  val : SSet.π₀ (X.obj (op ⦋0⦌))

/-- Generating quiver at degree `n` for a bisimplicial set `X`: vertices are
`LevelQuivObj X n` and edges are `e ∈ (X.obj (op ⦋1⦌)).obj n` with endpoints
`piZeroOfSimplex (d₁ e)` and `piZeroOfSimplex (d₀ e)`. -/
instance instQuiverLevelQuivObj (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Quiver (LevelQuivObj X n) where
  Hom a b :=
    { e : (X.obj (op ⦋1⦌)).obj n //
      piZeroOfSimplex ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n e) = a.val ∧
      piZeroOfSimplex ((X.map (SimplexCategory.δ (0 : Fin 2)).op).app n e) = b.val }

/-- Congruence generators on `Paths (LevelQuivObj S n)` enforcing degenerate identities and
composition along 2-simplices. -/
inductive LevelRel (S : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    HomRel (Paths (LevelQuivObj S n))
  | id_rel (v : (S.obj (op ⦋0⦌)).obj n) :
      LevelRel S n
        ((Paths.of (LevelQuivObj S n)).map
          (X := LevelQuivObj.mk (piZeroOfSimplex v))
          (Y := LevelQuivObj.mk (piZeroOfSimplex v))
          ⟨(S.map (SimplexCategory.σ (0 : Fin 1)).op).app n v,
            by rw [src_σ_zero], by rw [tgt_σ_zero]⟩)
        (𝟙 ((Paths.of (LevelQuivObj S n)).obj (LevelQuivObj.mk (piZeroOfSimplex v))))
  | comp_rel (σ : (S.obj (op ⦋2⦌)).obj n) :
      LevelRel S n
        (((Paths.of (LevelQuivObj S n)).map
          (X := LevelQuivObj.mk (piZeroOfSimplex ((S.map (SimplexCategory.δ (1 : Fin 2)).op).app n
            ((S.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ))))
          (Y := LevelQuivObj.mk (piZeroOfSimplex ((S.map (SimplexCategory.δ (1 : Fin 2)).op).app n
            ((S.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ))))
          ⟨(S.map (SimplexCategory.δ (2 : Fin 3)).op).app n σ,
            congrArg piZeroOfSimplex (by
              rw [bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp, sim_δ1_δ2]),
            congrArg piZeroOfSimplex (by
              rw [bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp,
                sim_δ0_δ2])⟩) ≫
         ((Paths.of (LevelQuivObj S n)).map
          (X := LevelQuivObj.mk (piZeroOfSimplex ((S.map (SimplexCategory.δ (1 : Fin 2)).op).app n
            ((S.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ))))
          (Y := LevelQuivObj.mk (piZeroOfSimplex ((S.map (SimplexCategory.δ (0 : Fin 2)).op).app n
            ((S.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ))))
          ⟨(S.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ,
            rfl,
            congrArg piZeroOfSimplex (by
              rw [bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp,
                sim_δ0_δ0])⟩))
        ((Paths.of (LevelQuivObj S n)).map
          (X := LevelQuivObj.mk (piZeroOfSimplex ((S.map (SimplexCategory.δ (1 : Fin 2)).op).app n
            ((S.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ))))
          (Y := LevelQuivObj.mk (piZeroOfSimplex ((S.map (SimplexCategory.δ (0 : Fin 2)).op).app n
            ((S.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ))))
          ⟨(S.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ, rfl, rfl⟩)

/-- Helper: transporting an identity relation along an equality of vertices in `LevelQuivObj`. -/
private lemma levelQuot_id_congr {X : SimplicialObject SSet.{u}} {n : SimplexCategoryᵒᵖ}
    {a b : LevelQuivObj X n} (h : a = b)
    {e₁ : a ⟶ a} {e₂ : b ⟶ b}
    (hrel : (CategoryTheory.Quotient.functor (LevelRel X n)).map
      ((Paths.of (LevelQuivObj X n)).map e₂) =
      𝟙 ((CategoryTheory.Quotient.functor (LevelRel X n)).obj
        ((Paths.of (LevelQuivObj X n)).obj b)))
    (hv : e₁.val = e₂.val) :
    (CategoryTheory.Quotient.functor (LevelRel X n)).map
      ((Paths.of (LevelQuivObj X n)).map e₁) =
      𝟙 ((CategoryTheory.Quotient.functor (LevelRel X n)).obj
        ((Paths.of (LevelQuivObj X n)).obj a)) := by
  subst h
  have : e₁ = e₂ := Subtype.ext hv
  subst this
  exact hrel

/-- Helper: transporting a composition relation along equalities of vertices in `LevelQuivObj`. -/
private lemma levelQuot_comp_congr {X : SimplicialObject SSet.{u}} {n : SimplexCategoryᵒᵖ}
    {a₁ a₂ b₁ b₂ c₁ c₂ : LevelQuivObj X n} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {e₁₂ : a₁ ⟶ b₁} {e₂₃ : b₁ ⟶ c₁} {e₁₃ : a₁ ⟶ c₁}
    {f₁₂ : a₂ ⟶ b₂} {f₂₃ : b₂ ⟶ c₂} {f₁₃ : a₂ ⟶ c₂}
    (hrel : (CategoryTheory.Quotient.functor (LevelRel X n)).map
      ((Paths.of (LevelQuivObj X n)).map f₁₂ ≫ (Paths.of (LevelQuivObj X n)).map f₂₃) =
      (CategoryTheory.Quotient.functor (LevelRel X n)).map
      ((Paths.of (LevelQuivObj X n)).map f₁₃))
    (h12 : e₁₂.val = f₁₂.val) (h23 : e₂₃.val = f₂₃.val) (h13 : e₁₃.val = f₁₃.val) :
    (CategoryTheory.Quotient.functor (LevelRel X n)).map
      ((Paths.of (LevelQuivObj X n)).map e₁₂ ≫ (Paths.of (LevelQuivObj X n)).map e₂₃) =
      (CategoryTheory.Quotient.functor (LevelRel X n)).map
      ((Paths.of (LevelQuivObj X n)).map e₁₃) := by
  subst ha hb hc
  have : e₁₂ = f₁₂ := Subtype.ext h12
  have : e₂₃ = f₂₃ := Subtype.ext h23
  have : e₁₃ = f₁₃ := Subtype.ext h13
  subst_vars
  exact hrel

private lemma paths_lift_of_map {V : Type*} [Quiver V] {C : Type*} [Category C]
    (φ : V ⥤q C) {a b : V} (e : a ⟶ b) :
    (Paths.lift φ).map ((Paths.of V).map e) = φ.map e :=
  Paths.lift_toPath φ e

/-- The prefunctor `LevelQuivObj X n₁ ⥤q LevelQuivObj X n₂` induced by `θ : n₁ ⟶ n₂`. -/
@[expose] def levelQuivMap (X : SimplicialObject SSet.{u}) {n₁ n₂ : SimplexCategoryᵒᵖ}
    (θ : n₁ ⟶ n₂) : LevelQuivObj X n₁ ⥤q LevelQuivObj X n₂ where
  obj a := LevelQuivObj.mk a.val
  map {a b} e :=
    ⟨(X.obj (op ⦋1⦌)).map θ e.val,
      by
        have hnat := sset_naturality_apply (X.map (SimplexCategory.δ (1 : Fin 2)).op) θ e.val
        rw [hnat, piZeroOfSimplex_map, e.property.1],
      by
        have hnat := sset_naturality_apply (X.map (SimplexCategory.δ (0 : Fin 2)).op) θ e.val
        rw [hnat, piZeroOfSimplex_map, e.property.2]⟩

/-- The induced functor on quotient categories along `θ : n₁ ⟶ n₂`. -/
@[expose] def levelQuotMap (X : SimplicialObject SSet.{u}) {n₁ n₂ : SimplexCategoryᵒᵖ}
    (θ : n₁ ⟶ n₂) :
    CategoryTheory.Quotient (LevelRel X n₁) ⥤ CategoryTheory.Quotient (LevelRel X n₂) :=
  CategoryTheory.Quotient.lift (LevelRel X n₁)
    (Paths.lift (levelQuivMap X θ ⋙q Paths.of (LevelQuivObj X n₂)) ⋙
      CategoryTheory.Quotient.functor (LevelRel X n₂))
    fun {a b} f g h ↦ by
      cases h with
      | id_rel v =>
        dsimp only [Functor.comp_map]
        rw [paths_lift_of_map, Functor.map_id, Functor.map_id]
        have hnat := sset_naturality_apply (X.map (SimplexCategory.σ (0 : Fin 1)).op) θ v
        let v' : (X.obj (op ⦋0⦌)).obj n₂ := (X.obj (op ⦋0⦌)).map θ v
        have hv' : (LevelQuivObj.mk (piZeroOfSimplex v) : LevelQuivObj X n₂) =
            LevelQuivObj.mk (piZeroOfSimplex v') :=
          congrArg LevelQuivObj.mk (piZeroOfSimplex_map θ v).symm
        have hrel := CategoryTheory.Quotient.sound (LevelRel X n₂) (LevelRel.id_rel v')
        rw [Functor.map_id] at hrel
        exact levelQuot_id_congr hv' hrel hnat.symm
      | comp_rel σ =>
        dsimp only [Functor.comp_map]
        rw [Functor.map_comp, paths_lift_of_map, paths_lift_of_map, paths_lift_of_map]
        let σ' : (X.obj (op ⦋2⦌)).obj n₂ := (X.obj (op ⦋2⦌)).map θ σ
        have hn0 := sset_naturality_apply (X.map (SimplexCategory.δ (0 : Fin 3)).op) θ σ
        have hn1 := sset_naturality_apply (X.map (SimplexCategory.δ (1 : Fin 3)).op) θ σ
        have hn2 := sset_naturality_apply (X.map (SimplexCategory.δ (2 : Fin 3)).op) θ σ
        have hsrc : (LevelQuivObj.mk (piZeroOfSimplex
            ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n₁
              ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n₁ σ))) : LevelQuivObj X n₂) =
          LevelQuivObj.mk (piZeroOfSimplex ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n₂
            ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n₂ σ'))) := by
          have h1 := sset_naturality_apply (X.map (SimplexCategory.δ (1 : Fin 2)).op) θ
            ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n₁ σ)
          exact congrArg LevelQuivObj.mk (by rw [hn1, h1, piZeroOfSimplex_map])
        have hmid : (LevelQuivObj.mk (piZeroOfSimplex
            ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n₁
              ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n₁ σ))) : LevelQuivObj X n₂) =
          LevelQuivObj.mk (piZeroOfSimplex ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n₂
            ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n₂ σ'))) := by
          have h1 := sset_naturality_apply (X.map (SimplexCategory.δ (1 : Fin 2)).op) θ
            ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n₁ σ)
          exact congrArg LevelQuivObj.mk (by rw [hn0, h1, piZeroOfSimplex_map])
        have htgt : (LevelQuivObj.mk (piZeroOfSimplex
            ((X.map (SimplexCategory.δ (0 : Fin 2)).op).app n₁
              ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n₁ σ))) : LevelQuivObj X n₂) =
          LevelQuivObj.mk (piZeroOfSimplex ((X.map (SimplexCategory.δ (0 : Fin 2)).op).app n₂
            ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n₂ σ'))) := by
          have h1 := sset_naturality_apply (X.map (SimplexCategory.δ (0 : Fin 2)).op) θ
            ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n₁ σ)
          exact congrArg LevelQuivObj.mk (by rw [hn1, h1, piZeroOfSimplex_map])
        exact levelQuot_comp_congr hsrc hmid htgt
          (CategoryTheory.Quotient.sound (LevelRel X n₂) (LevelRel.comp_rel σ'))
          hn2.symm hn0.symm hn1.symm

private lemma levelQuotMap_id (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    levelQuotMap X (𝟙 n) = 𝟭 _ := by
  refine CategoryTheory.Quotient.lift_unique' (LevelRel X n) _ _ ?_
  refine Paths.ext_functor (funext fun _ ↦ rfl) fun a b e ↦ ?_
  change (CategoryTheory.Quotient.functor (LevelRel X n)).map
      ((Paths.lift (levelQuivMap X (𝟙 n) ⋙q Paths.of (LevelQuivObj X n))).map
        ((Paths.of (LevelQuivObj X n)).map e)) =
    eqToHom rfl ≫ (CategoryTheory.Quotient.functor (LevelRel X n)).map
      ((Paths.of (LevelQuivObj X n)).map e) ≫ eqToHom rfl
  rw [paths_lift_of_map, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg (fun e' ↦ (CategoryTheory.Quotient.functor (LevelRel X n)).map
      ((Paths.of (LevelQuivObj X n)).map e'))
    (Subtype.ext (types_congr_hom ((X.obj (op ⦋1⦌)).map_id n) e.val))

private lemma levelQuotMap_comp (X : SimplicialObject SSet.{u})
    {n₁ n₂ n₃ : SimplexCategoryᵒᵖ} (θ₁ : n₁ ⟶ n₂) (θ₂ : n₂ ⟶ n₃) :
    levelQuotMap X (θ₁ ≫ θ₂) = levelQuotMap X θ₁ ⋙ levelQuotMap X θ₂ := by
  refine CategoryTheory.Quotient.lift_unique' (LevelRel X n₁) _ _ ?_
  refine Paths.ext_functor (funext fun _ ↦ rfl) fun a b e ↦ ?_
  change (CategoryTheory.Quotient.functor (LevelRel X n₃)).map
      ((Paths.lift (levelQuivMap X (θ₁ ≫ θ₂) ⋙q Paths.of (LevelQuivObj X n₃))).map
        ((Paths.of (LevelQuivObj X n₁)).map e)) =
    eqToHom rfl ≫ (levelQuotMap X θ₂).map
      ((CategoryTheory.Quotient.functor (LevelRel X n₂)).map
        ((Paths.lift (levelQuivMap X θ₁ ⋙q Paths.of (LevelQuivObj X n₂))).map
          ((Paths.of (LevelQuivObj X n₁)).map e))) ≫ eqToHom rfl
  rw [paths_lift_of_map, paths_lift_of_map, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  change (CategoryTheory.Quotient.functor (LevelRel X n₃)).map
      ((Paths.of (LevelQuivObj X n₃)).map ((levelQuivMap X (θ₁ ≫ θ₂)).map e)) =
    (CategoryTheory.Quotient.functor (LevelRel X n₃)).map
      ((Paths.lift (levelQuivMap X θ₂ ⋙q Paths.of (LevelQuivObj X n₃))).map
        ((Paths.of (LevelQuivObj X n₂)).map ((levelQuivMap X θ₁).map e)))
  rw [paths_lift_of_map]
  exact congrArg (fun e' ↦ (CategoryTheory.Quotient.functor (LevelRel X n₃)).map
      ((Paths.of (LevelQuivObj X n₃)).map e'))
    (Subtype.ext (types_congr_hom ((X.obj (op ⦋1⦌)).map_comp θ₁ θ₂) e.val))

/-- The simplicial category `levelwiseLeftObj X` left adjoint to `levelwiseNerve` on objects. -/
@[expose] def levelwiseLeftObj (X : SimplicialObject SSet.{u}) :
    EnrichedCat.{u, u + 1, u} SSet.{u} where
  α := SSet.π₀ (X.obj (op ⦋0⦌))
  str :=
    { Hom a b :=
        { obj n :=
            ((CategoryTheory.Quotient.functor (LevelRel X n)).obj
                ((Paths.of (LevelQuivObj X n)).obj (LevelQuivObj.mk a)) ⟶
              (CategoryTheory.Quotient.functor (LevelRel X n)).obj
                ((Paths.of (LevelQuivObj X n)).obj (LevelQuivObj.mk b)))
          map {n₁ n₂} θ := ↾fun f ↦ (levelQuotMap X θ).map f
          map_id n := by
            ext f
            change (levelQuotMap X (𝟙 n)).map f = f
            exact (Functor.congr_hom (levelQuotMap_id X n) f).trans (eqToHom_conj_rfl f _ _)
          map_comp {n₁ n₂ n₃} θ₁ θ₂ := by
            ext f
            change (levelQuotMap X (θ₁ ≫ θ₂)).map f =
              (levelQuotMap X θ₂).map ((levelQuotMap X θ₁).map f)
            exact (Functor.congr_hom (levelQuotMap_comp X θ₁ θ₂) f).trans
              (eqToHom_conj_rfl _ _ _) }
      id a :=
        { app n :=
            ↾fun _ ↦ 𝟙 ((CategoryTheory.Quotient.functor (LevelRel X n)).obj
              ((Paths.of (LevelQuivObj X n)).obj (LevelQuivObj.mk a)))
          naturality n₁ n₂ θ := by
            ext ⟨⟩
            exact ((levelQuotMap X θ).map_id
              ((CategoryTheory.Quotient.functor (LevelRel X n₁)).obj
                ((Paths.of (LevelQuivObj X n₁)).obj (LevelQuivObj.mk a)))).symm }
      comp a b c :=
        { app n := ↾fun p ↦ p.1 ≫ p.2
          naturality n₁ n₂ θ := by
            ext ⟨f, g⟩
            exact ((levelQuotMap X θ).map_comp f g).symm }
      id_comp a b := by
        refine NatTrans.ext (funext fun n ↦ ?_)
        ext f
        exact Category.id_comp f
      comp_id a b := by
        refine NatTrans.ext (funext fun n ↦ ?_)
        ext f
        exact Category.comp_id f
      assoc a b c d := by
        refine NatTrans.ext (funext fun n ↦ ?_)
        ext p
        exact Category.assoc p.1 p.2.1 p.2.2 }

/-- Class in `levelwiseLeftObj X` represented by a generating edge `e ∈ (X.obj (op ⦋1⦌)).obj n`. -/
def levelwiseEdgeClass (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    {a b : SSet.π₀ (X.obj (op ⦋0⦌))}
    (e : (LevelQuivObj.mk a : LevelQuivObj X n) ⟶ LevelQuivObj.mk b) :
    ((levelwiseLeftObj X).str.Hom a b).obj n :=
  (CategoryTheory.Quotient.functor (LevelRel X n)).map ((Paths.of (LevelQuivObj X n)).map e)

/-- Helper: transporting `F.map` of `levelwiseEdgeClass` along endpoint equalities. -/
private lemma levelwiseEdgeClass_map_congr {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : levelwiseLeftObj X ⟶ C)
    (n : SimplexCategoryᵒᵖ)
    {a₁ a₂ b₁ b₂ : SSet.π₀ (X.obj (op ⦋0⦌))} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (e₁ : (LevelQuivObj.mk a₁ : LevelQuivObj X n) ⟶ LevelQuivObj.mk b₁)
    (e₂ : (LevelQuivObj.mk a₂ : LevelQuivObj X n) ⟶ LevelQuivObj.mk b₂)
    (hv : e₁.val = e₂.val) :
    ((F.map a₁ b₁).app n (levelwiseEdgeClass X n e₁) :
      (LevelCat.mk (F.obj a₁) : LevelCat C n) ⟶ LevelCat.mk (F.obj b₁)) =
    eqToHom (congrArg (fun a ↦ LevelCat.mk (F.obj a)) ha) ≫
      ((F.map a₂ b₂).app n (levelwiseEdgeClass X n e₂) :
        (LevelCat.mk (F.obj a₂) : LevelCat C n) ⟶ LevelCat.mk (F.obj b₂)) ≫
      eqToHom (congrArg (fun b ↦ LevelCat.mk (F.obj b)) hb.symm) := by
  subst ha hb
  exact (congrArg (fun e ↦ ((F.map a₁ b₁).app n (levelwiseEdgeClass X n e) :
      (LevelCat.mk (F.obj a₁) : LevelCat C n) ⟶ LevelCat.mk (F.obj b₁)))
    (Subtype.ext hv)).trans
    (eqToHom_conj_rfl (C := LevelCat C n)
      (a := LevelCat.mk (F.obj a₁)) (b := LevelCat.mk (F.obj b₁))
      ((F.map a₁ b₁).app n (levelwiseEdgeClass X n e₂)) _ _).symm

/-! ### 4. Adjunction `levelwiseLeftAdj ⊣ levelwiseNerve` and Cocompleteness -/

/-- Forward direction of the adjunction bijection `levelwiseLeftObj X ⟶ C` to
`X ⟶ levelwiseNerve.obj C`. -/
def levelwiseHomToNerve {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : levelwiseLeftObj X ⟶ C) :
    X ⟶ levelwiseNerve.obj C where
  app m :=
    { app n := ↾fun x ↦
        { obj i := LevelCat.mk (F.obj (piZeroOfSimplex
            ((X.map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n x)))
          map {i j} hij :=
            let h := leOfHom hij
            let e : (LevelQuivObj.mk (piZeroOfSimplex
                ((X.map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n x)) : LevelQuivObj X n) ⟶
              LevelQuivObj.mk (piZeroOfSimplex
                ((X.map (SimplexCategory.const ⦋0⦌ m.unop j).op).app n x)) :=
              ⟨(X.map (edgeHomOfLE h).op).app n x,
                by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
                by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩
            (F.map _ _).app n (levelwiseEdgeClass X n e)
          map_id i := by
            let v := (X.map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n x
            have he : (X.map (edgeHomOfLE (le_refl i)).op).app n x =
                (X.map (SimplexCategory.σ (0 : Fin 1)).op).app n v := by
              dsimp [v]
              rw [bisimp_map_comp_apply, ← op_comp, ← edgeHomOfLE_refl]
            have hrel := CategoryTheory.Quotient.sound (LevelRel X n) (LevelRel.id_rel v)
            rw [Functor.map_id] at hrel
            let e : (LevelQuivObj.mk (piZeroOfSimplex v) : LevelQuivObj X n) ⟶
                LevelQuivObj.mk (piZeroOfSimplex v) :=
              ⟨(X.map (edgeHomOfLE (le_refl i)).op).app n x,
                by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
                by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩
            have hcls : levelwiseEdgeClass X n e =
                𝟙 ((CategoryTheory.Quotient.functor (LevelRel X n)).obj
                  ((Paths.of (LevelQuivObj X n)).obj (LevelQuivObj.mk (piZeroOfSimplex v)))) :=
              levelQuot_id_congr rfl (e₁ := e) hrel he
            change (F.map (piZeroOfSimplex v) (piZeroOfSimplex v)).app n
                (levelwiseEdgeClass X n e) =
              (eId SSet.{u} (F.obj (piZeroOfSimplex v))).app n PUnit.unit
            rw [hcls]
            exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (F.map_id (piZeroOfSimplex v)) n) PUnit.unit
          map_comp {i j l} f g := by
            let h₁ := leOfHom f
            let h₂ := leOfHom g
            let σ := (X.map (triHomOfLE h₁ h₂).op).app n x
            have hd2 : (X.map (SimplexCategory.δ (2 : Fin 3)).op).app n σ =
                (X.map (edgeHomOfLE h₁).op).app n x := by
              dsimp [σ]
              rw [bisimp_map_comp_apply, ← op_comp, δ₂_comp_triHomOfLE]
            have hd0 : (X.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ =
                (X.map (edgeHomOfLE h₂).op).app n x := by
              dsimp [σ]
              rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_triHomOfLE]
            have hd1 : (X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ =
                (X.map (edgeHomOfLE (h₁.trans h₂)).op).app n x := by
              dsimp [σ]
              rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_triHomOfLE]
            have hsrc : (LevelQuivObj.mk (piZeroOfSimplex
                ((X.map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n x)) : LevelQuivObj X n) =
              LevelQuivObj.mk (piZeroOfSimplex ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
                ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ))) :=
              congrArg LevelQuivObj.mk (by
                rw [hd1, bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE])
            have hmid : (LevelQuivObj.mk (piZeroOfSimplex
                ((X.map (SimplexCategory.const ⦋0⦌ m.unop j).op).app n x)) : LevelQuivObj X n) =
              LevelQuivObj.mk (piZeroOfSimplex ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
                ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ))) :=
              congrArg LevelQuivObj.mk (by
                rw [hd0, bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE])
            have htgt : (LevelQuivObj.mk (piZeroOfSimplex
                ((X.map (SimplexCategory.const ⦋0⦌ m.unop l).op).app n x)) : LevelQuivObj X n) =
              LevelQuivObj.mk (piZeroOfSimplex ((X.map (SimplexCategory.δ (0 : Fin 2)).op).app n
                ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ))) :=
              congrArg LevelQuivObj.mk (by
                rw [hd1, bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE])
            let ai := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n x)
            let aj := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop j).op).app n x)
            let al := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop l).op).app n x)
            let e₁ : (LevelQuivObj.mk ai : LevelQuivObj X n) ⟶ LevelQuivObj.mk aj :=
              ⟨(X.map (edgeHomOfLE h₁).op).app n x,
                by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
                by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩
            let e₂ : (LevelQuivObj.mk aj : LevelQuivObj X n) ⟶ LevelQuivObj.mk al :=
              ⟨(X.map (edgeHomOfLE h₂).op).app n x,
                by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
                by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩
            let e₁₂ : (LevelQuivObj.mk ai : LevelQuivObj X n) ⟶ LevelQuivObj.mk al :=
              ⟨(X.map (edgeHomOfLE (h₁.trans h₂)).op).app n x,
                by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
                by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩
            have hcls : levelwiseEdgeClass X n e₁₂ =
                levelwiseEdgeClass X n e₁ ≫ levelwiseEdgeClass X n e₂ := by
              have hq := levelQuot_comp_congr hsrc hmid htgt
                (e₁₂ := e₁) (e₂₃ := e₂) (e₁₃ := e₁₂)
                (CategoryTheory.Quotient.sound (LevelRel X n) (LevelRel.comp_rel σ))
                hd2.symm hd0.symm hd1.symm
              rw [Functor.map_comp] at hq
              exact hq.symm
            change (F.map ai al).app n (levelwiseEdgeClass X n e₁₂) =
              (eComp SSet.{u} (F.obj ai) (F.obj aj) (F.obj al)).app n
                ((F.map ai aj).app n (levelwiseEdgeClass X n e₁),
                  (F.map aj al).app n (levelwiseEdgeClass X n e₂))
            rw [hcls]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp ai aj al) n)
              ((levelwiseEdgeClass X n e₁, levelwiseEdgeClass X n e₂) :
                (((levelwiseLeftObj X).str.Hom ai aj) ⊗
                  ((levelwiseLeftObj X).str.Hom aj al)).obj n) }
      naturality n₁ n₂ θ := by
        ext x
        refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
        · dsimp
          have hnat := sset_naturality_apply (X.map (SimplexCategory.const ⦋0⦌ m.unop i).op) θ x
          exact congrArg (fun a ↦ LevelCat.mk (F.obj a))
            ((congrArg piZeroOfSimplex hnat).trans (piZeroOfSimplex_map θ _))
        · let i₀ : Fin (m.unop.len + 1) := ⟨i, by omega⟩
          let i₁ : Fin (m.unop.len + 1) := ⟨i + 1, by omega⟩
          have hij : i₀ ≤ i₁ := Nat.le_succ i
          have hnat := sset_naturality_apply (X.map (edgeHomOfLE hij).op) θ x
          have hsrc : piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₀).op).app n₂
              ((X.obj m).map θ x)) =
            piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₀).op).app n₁ x) := by
            have h0 := sset_naturality_apply (X.map (SimplexCategory.const ⦋0⦌ m.unop i₀).op) θ x
            rw [h0, piZeroOfSimplex_map]
          have htgt : piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₁).op).app n₂
              ((X.obj m).map θ x)) =
            piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₁).op).app n₁ x) := by
            have h0 := sset_naturality_apply (X.map (SimplexCategory.const ⦋0⦌ m.unop i₁).op) θ x
            rw [h0, piZeroOfSimplex_map]
          let a₁ := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₀).op).app n₁ x)
          let b₁ := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₁).op).app n₁ x)
          let e₁ : (LevelQuivObj.mk a₁ : LevelQuivObj X n₁) ⟶ LevelQuivObj.mk b₁ :=
            ⟨(X.map (edgeHomOfLE hij).op).app n₁ x,
              by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
              by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩
          let a₂ := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₀).op).app n₂
            ((X.obj m).map θ x))
          let b₂ := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₁).op).app n₂
            ((X.obj m).map θ x))
          let e₂ : (LevelQuivObj.mk a₂ : LevelQuivObj X n₂) ⟶ LevelQuivObj.mk b₂ :=
            ⟨(X.map (edgeHomOfLE hij).op).app n₂ ((X.obj m).map θ x),
              by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
              by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩
          have hFnat := sset_naturality_apply (F.map a₁ b₁) θ (levelwiseEdgeClass X n₁ e₁)
          have hstep := levelwiseEdgeClass_map_congr F n₂ hsrc htgt e₂
            ((levelQuivMap X θ).map e₁) hnat
          have hq : ((levelwiseLeftObj X).str.Hom a₁ b₁).map θ (levelwiseEdgeClass X n₁ e₁) =
              levelwiseEdgeClass X n₂ ((levelQuivMap X θ).map e₁) := by
            dsimp [levelwiseLeftObj, levelwiseEdgeClass, levelQuotMap]
            exact congrArg (CategoryTheory.Quotient.functor (LevelRel X n₂)).map
              (Paths.lift_toPath (levelQuivMap X θ ⋙q Paths.of (LevelQuivObj X n₂)) e₁)
          rw [hq] at hFnat
          exact hstep.trans (eqToHom_conj_eq (C := LevelCat C n₂) _ _ hFnat) }
  naturality m₁ m₂ φ := by
    ext n x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
    · have hc : SimplexCategory.const ⦋0⦌ m₂.unop i ≫ φ.unop =
          SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i) := by
        ext k; fin_cases k; rfl
      have hcomp : φ ≫ (SimplexCategory.const ⦋0⦌ m₂.unop i).op =
          (SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i)).op := by
        rw [← hc, op_comp, Quiver.Hom.op_unop]
      change LevelCat.mk (F.obj (piZeroOfSimplex
          ((X.map (SimplexCategory.const ⦋0⦌ m₂.unop i).op).app n ((X.map φ).app n x)))) =
        LevelCat.mk (F.obj (piZeroOfSimplex
          ((X.map (SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i)).op).app n x)))
      rw [bisimp_map_comp_apply, hcomp]
    · let i₀ : Fin (m₂.unop.len + 1) := ⟨i, by omega⟩
      let i₁ : Fin (m₂.unop.len + 1) := ⟨i + 1, by omega⟩
      have hij : i₀ ≤ i₁ := Nat.le_succ i
      have hc : edgeHomOfLE hij ≫ φ.unop = edgeHomOfLE (φ.unop.toOrderHom.monotone hij) := by
        ext k; fin_cases k <;> rfl
      have hsrc : piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m₂.unop i₀).op).app n
          ((X.map φ).app n x)) =
        piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m₁.unop
          (φ.unop.toOrderHom i₀)).op).app n x) := by
        have h0 : SimplexCategory.const ⦋0⦌ m₂.unop i₀ ≫ φ.unop =
            SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i₀) := by
          ext k; fin_cases k; rfl
        have hcomp : φ ≫ (SimplexCategory.const ⦋0⦌ m₂.unop i₀).op =
            (SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i₀)).op := by
          rw [← h0, op_comp, Quiver.Hom.op_unop]
        rw [bisimp_map_comp_apply, hcomp]
      have htgt : piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m₂.unop i₁).op).app n
          ((X.map φ).app n x)) =
        piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m₁.unop
          (φ.unop.toOrderHom i₁)).op).app n x) := by
        have h0 : SimplexCategory.const ⦋0⦌ m₂.unop i₁ ≫ φ.unop =
            SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i₁) := by
          ext k; fin_cases k; rfl
        have hcomp : φ ≫ (SimplexCategory.const ⦋0⦌ m₂.unop i₁).op =
            (SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i₁)).op := by
          rw [← h0, op_comp, Quiver.Hom.op_unop]
        rw [bisimp_map_comp_apply, hcomp]
      have hedge : (X.map (edgeHomOfLE hij).op).app n ((X.map φ).app n x) =
          (X.map (edgeHomOfLE (φ.unop.toOrderHom.monotone hij)).op).app n x := by
        have hcomp : φ ≫ (edgeHomOfLE hij).op =
            (edgeHomOfLE (φ.unop.toOrderHom.monotone hij)).op := by
          rw [← hc, op_comp, Quiver.Hom.op_unop]
        rw [bisimp_map_comp_apply, hcomp]
      exact levelwiseEdgeClass_map_congr F n hsrc htgt _ _ hedge

private def levelwiseNerveToHomObj {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (α : X ⟶ levelwiseNerve.obj C) :
    SSet.π₀ (X.obj (op ⦋0⦌)) → C :=
  liftPiZeroOfSimplex (fun n v ↦ (((α.app (op ⦋0⦌)).app n v).obj 0).val) fun n₁ n₂ θ v ↦ by
    have hnat := sset_naturality_apply (α.app (op ⦋0⦌)) θ v
    exact congrArg (fun c : ComposableArrows (LevelCat C n₂) 0 ↦ (c.obj 0).val) hnat

private lemma levelwiseNerveToHomObj_apply {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (α : X ⟶ levelwiseNerve.obj C)
    (n : SimplexCategoryᵒᵖ) (v : (X.obj (op ⦋0⦌)).obj n) :
    levelwiseNerveToHomObj α (piZeroOfSimplex v) = (((α.app (op ⦋0⦌)).app n v).obj 0).val :=
  liftPiZeroOfSimplex_apply _ _ v

private lemma levelwiseNerveToHomSrc {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (α : X ⟶ levelwiseNerve.obj C)
    (n : SimplexCategoryᵒᵖ) {a b : LevelQuivObj X n} (e : a ⟶ b) :
    LevelCat.mk (levelwiseNerveToHomObj α a.val) = (((α.app (op ⦋1⦌)).app n e.val).obj 0) := by
  have hnat := bisimp_naturality_apply α (SimplexCategory.δ (1 : Fin 2)).op n e.val
  have h0 := congrArg (fun c : ComposableArrows (LevelCat C n) 0 ↦ (c.obj 0).val) hnat
  have h1 := levelwiseNerveToHomObj_apply α n
    ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n e.val)
  rw [e.property.1] at h1
  exact congrArg LevelCat.mk (h1.trans h0)

private lemma levelwiseNerveToHomTgt {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (α : X ⟶ levelwiseNerve.obj C)
    (n : SimplexCategoryᵒᵖ) {a b : LevelQuivObj X n} (e : a ⟶ b) :
    (((α.app (op ⦋1⦌)).app n e.val).obj 1) = LevelCat.mk (levelwiseNerveToHomObj α b.val) := by
  have hnat := bisimp_naturality_apply α (SimplexCategory.δ (0 : Fin 2)).op n e.val
  have h0 := congrArg (fun c : ComposableArrows (LevelCat C n) 0 ↦ (c.obj 0).val) hnat
  have h1 := levelwiseNerveToHomObj_apply α n
    ((X.map (SimplexCategory.δ (0 : Fin 2)).op).app n e.val)
  rw [e.property.2] at h1
  exact congrArg LevelCat.mk (h0.symm.trans h1.symm)

private def levelwiseNerveToHomPref {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (α : X ⟶ levelwiseNerve.obj C)
    (n : SimplexCategoryᵒᵖ) : LevelQuivObj X n ⥤q LevelCat C n where
  obj a := LevelCat.mk (levelwiseNerveToHomObj α a.val)
  map e :=
    eqToHom (levelwiseNerveToHomSrc α n e) ≫
      ((α.app (op ⦋1⦌)).app n e.val).hom ≫
      eqToHom (levelwiseNerveToHomTgt α n e)

/-- Backward direction of the adjunction bijection `X ⟶ levelwiseNerve.obj C` to
`levelwiseLeftObj X ⟶ C`. -/
def levelwiseNerveToHom {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (α : X ⟶ levelwiseNerve.obj C) :
    levelwiseLeftObj X ⟶ C :=
  let liftF (n : SimplexCategoryᵒᵖ) :
      CategoryTheory.Quotient (LevelRel X n) ⥤ LevelCat C n :=
    CategoryTheory.Quotient.lift (LevelRel X n) (Paths.lift (levelwiseNerveToHomPref α n))
      fun {a b} p q h ↦ by
        cases h with
        | id_rel v =>
          rw [paths_lift_of_map, Functor.map_id]
          dsimp [levelwiseNerveToHomPref]
          let d₀ : ComposableArrows (LevelCat C n) 0 := ((α.app (op ⦋0⦌)).app n) v
          have hnat : ((α.app (op ⦋1⦌)).app n)
              ((X.map (SimplexCategory.σ (0 : Fin 1)).op).app n v) =
              (nerve (LevelCat C n)).map (SimplexCategory.σ (0 : Fin 1)).op d₀ :=
            bisimp_naturality_apply α (SimplexCategory.σ (0 : Fin 1)).op n v
          refine (composableArrows₁_hom_congr hnat _ _).trans ?_
          rw [composableArrows_σ0_hom d₀]
          exact eqToHom_id_eqToHom _ _
        | comp_rel σ =>
          let d₂ : ComposableArrows (LevelCat C n) 2 := (α.app (op ⦋2⦌)).app n σ
          have hd2 : ((α.app (op ⦋1⦌)).app n) ((X.map (SimplexCategory.δ (2 : Fin 3)).op).app n σ) =
              (nerve (LevelCat C n)).map (SimplexCategory.δ (2 : Fin 3)).op d₂ :=
            bisimp_naturality_apply α (SimplexCategory.δ (2 : Fin 3)).op n σ
          have hd0 : ((α.app (op ⦋1⦌)).app n) ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ) =
              (nerve (LevelCat C n)).map (SimplexCategory.δ (0 : Fin 3)).op d₂ :=
            bisimp_naturality_apply α (SimplexCategory.δ (0 : Fin 3)).op n σ
          have hd1 : ((α.app (op ⦋1⦌)).app n) ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ) =
              (nerve (LevelCat C n)).map (SimplexCategory.δ (1 : Fin 3)).op d₂ :=
            bisimp_naturality_apply α (SimplexCategory.δ (1 : Fin 3)).op n σ
          let a0 : LevelQuivObj X n := LevelQuivObj.mk (piZeroOfSimplex
            ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
              ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ)))
          let a1 : LevelQuivObj X n := LevelQuivObj.mk (piZeroOfSimplex
            ((X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
              ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ)))
          let a2 : LevelQuivObj X n := LevelQuivObj.mk (piZeroOfSimplex
            ((X.map (SimplexCategory.δ (0 : Fin 2)).op).app n
              ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ)))
          let e2 : a0 ⟶ a1 := ⟨(X.map (SimplexCategory.δ (2 : Fin 3)).op).app n σ,
            congrArg piZeroOfSimplex (δ₁_δ₂ X n σ), congrArg piZeroOfSimplex (δ₀_δ₂ X n σ)⟩
          let e0 : a1 ⟶ a2 := ⟨(X.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ,
            rfl, congrArg piZeroOfSimplex (δ₀_δ₀ X n σ)⟩
          let e1 : a0 ⟶ a2 := ⟨(X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ, rfl, rfl⟩
          rw [Functor.map_comp, paths_lift_of_map, paths_lift_of_map, paths_lift_of_map]
          dsimp [levelwiseNerveToHomPref]
          have ho0 : LevelCat.mk (levelwiseNerveToHomObj α a0.val) = d₂.obj 0 :=
            (levelwiseNerveToHomSrc α n e2).trans
              (congrArg (fun c : ComposableArrows (LevelCat C n) 1 ↦ c.obj 0) hd2)
          have ho1 : d₂.obj 1 = LevelCat.mk (levelwiseNerveToHomObj α a1.val) :=
            (congrArg (fun c : ComposableArrows (LevelCat C n) 1 ↦ c.obj 1) hd2.symm).trans
              (levelwiseNerveToHomTgt α n e2)
          have ho2 : d₂.obj 2 = LevelCat.mk (levelwiseNerveToHomObj α a2.val) :=
            (congrArg (fun c : ComposableArrows (LevelCat C n) 1 ↦ c.obj 1) hd0.symm).trans
              (levelwiseNerveToHomTgt α n e0)
          have h2 : eqToHom (levelwiseNerveToHomSrc α n e2) ≫
              ((α.app (op ⦋1⦌)).app n e2.val).hom ≫
              eqToHom (levelwiseNerveToHomTgt α n e2) = eqToHom ho0 ≫ d₂.map' 0 1 ≫ eqToHom ho1 :=
            composableArrows₁_hom_congr hd2
              (levelwiseNerveToHomSrc α n e2) (levelwiseNerveToHomTgt α n e2)
          have h0 : eqToHom (levelwiseNerveToHomSrc α n e0) ≫
              ((α.app (op ⦋1⦌)).app n e0.val).hom ≫
              eqToHom (levelwiseNerveToHomTgt α n e0) =
              eqToHom ho1.symm ≫ d₂.map' 1 2 ≫ eqToHom ho2 :=
            composableArrows₁_hom_congr hd0
              (levelwiseNerveToHomSrc α n e0) (levelwiseNerveToHomTgt α n e0)
          have h1 : eqToHom (levelwiseNerveToHomSrc α n e1) ≫
              ((α.app (op ⦋1⦌)).app n e1.val).hom ≫
              eqToHom (levelwiseNerveToHomTgt α n e1) = eqToHom ho0 ≫ d₂.map' 0 2 ≫ eqToHom ho2 :=
            composableArrows₁_hom_congr hd1
              (levelwiseNerveToHomSrc α n e1) (levelwiseNerveToHomTgt α n e1)
          have hmid_step : (eqToHom ho0 ≫ d₂.map' 0 1 ≫ eqToHom ho1) ≫
              (eqToHom ho1.symm ≫ d₂.map' 1 2 ≫ eqToHom ho2) =
              eqToHom ho0 ≫ d₂.map' 0 2 ≫ eqToHom ho2 := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            rw [← Category.assoc (d₂.map' 0 1), ComposableArrows.map'_comp d₂ 0 1 2]
          exact (congrArg₂ CategoryStruct.comp h2 h0).trans (hmid_step.trans h1.symm)
  have hlift_nat {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) :
      levelQuotMap X θ ⋙ liftF n₂ = liftF n₁ ⋙ levelCatMap C θ := by
    refine CategoryTheory.Quotient.lift_unique' (LevelRel X n₁) _ _ ?_
    refine Paths.ext_functor (funext fun _ ↦ rfl) fun a b e ↦ ?_
    change (liftF n₂).map ((CategoryTheory.Quotient.functor (LevelRel X n₂)).map
        ((Paths.lift (levelQuivMap X θ ⋙q Paths.of (LevelQuivObj X n₂))).map
          ((Paths.of (LevelQuivObj X n₁)).map e))) =
      eqToHom rfl ≫ (levelCatMap C θ).map
        ((Paths.lift (levelwiseNerveToHomPref α n₁)).map
          ((Paths.of (LevelQuivObj X n₁)).map e)) ≫ eqToHom rfl
    rw [paths_lift_of_map, paths_lift_of_map, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    change (Paths.lift (levelwiseNerveToHomPref α n₂)).map
        ((Paths.of (LevelQuivObj X n₂)).map ((levelQuivMap X θ).map e)) =
      (levelCatMap C θ).map ((levelwiseNerveToHomPref α n₁).map e)
    rw [paths_lift_of_map]
    have hnat : ((α.app (op ⦋1⦌)).app n₂) ((X.obj (op ⦋1⦌)).map θ e.val) =
        ((levelwiseNerve.obj C).obj (op ⦋1⦌)).map θ (((α.app (op ⦋1⦌)).app n₁) e.val) :=
      sset_naturality_apply (α.app (op ⦋1⦌)) θ e.val
    exact (composableArrows₁_hom_congr hnat
      (levelwiseNerveToHomSrc α n₂ ((levelQuivMap X θ).map e))
      (levelwiseNerveToHomTgt α n₂ ((levelQuivMap X θ).map e))).trans
      (levelCatMap_conj θ
        (levelwiseNerveToHomSrc α n₁ e) (levelwiseNerveToHomTgt α n₁ e)).symm
  { obj := levelwiseNerveToHomObj α
    map a b :=
      { app n := ↾fun f ↦ (liftF n).map f
        naturality n₁ n₂ θ := by
          ext f
          change (liftF n₂).map ((levelQuotMap X θ).map f) =
            (levelCatMap C θ).map ((liftF n₁).map f)
          exact (Functor.congr_hom (hlift_nat θ) f).trans (eqToHom_conj_rfl _ _ _) }
    map_id a := by
      refine NatTrans.ext (funext fun n ↦ ?_)
      ext ⟨⟩
      exact (liftF n).map_id
        ((CategoryTheory.Quotient.functor (LevelRel X n)).obj
          ((Paths.of (LevelQuivObj X n)).obj (LevelQuivObj.mk a)))
    map_comp a b c := by
      refine NatTrans.ext (funext fun n ↦ ?_)
      ext ⟨f, g⟩
      exact (liftF n).map_comp f g }

private lemma levelwiseNerveToHom_obj {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (α : X ⟶ levelwiseNerve.obj C)
    (n : SimplexCategoryᵒᵖ) (v : (X.obj (op ⦋0⦌)).obj n) :
    (levelwiseNerveToHom α).obj (piZeroOfSimplex v) = (((α.app (op ⦋0⦌)).app n v).obj 0).val :=
  levelwiseNerveToHomObj_apply α n v

private lemma levelwiseNerveToHom_map_edge {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (α : X ⟶ levelwiseNerve.obj C)
    (n : SimplexCategoryᵒᵖ) {a b : SSet.π₀ (X.obj (op ⦋0⦌))}
    (e : (LevelQuivObj.mk a : LevelQuivObj X n) ⟶ LevelQuivObj.mk b)
    (h0 : LevelCat.mk ((levelwiseNerveToHom α).obj a) = ((α.app (op ⦋1⦌)).app n e.val).obj 0)
    (h1 : ((α.app (op ⦋1⦌)).app n e.val).obj 1 = LevelCat.mk ((levelwiseNerveToHom α).obj b)) :
    (((levelwiseNerveToHom α).map a b).app n (levelwiseEdgeClass X n e) :
      (LevelCat.mk ((levelwiseNerveToHom α).obj a) : LevelCat C n) ⟶
        LevelCat.mk ((levelwiseNerveToHom α).obj b)) =
      eqToHom h0 ≫ ((α.app (op ⦋1⦌)).app n e.val).hom ≫ eqToHom h1 :=
  paths_lift_of_map (levelwiseNerveToHomPref α n) e

private lemma levelwiseHomToNerve_app_obj {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : levelwiseLeftObj X ⟶ C)
    (m n : SimplexCategoryᵒᵖ) (x : (X.obj m).obj n) (i : Fin (m.unop.len + 1)) :
    (((levelwiseHomToNerve F).app m).app n x).obj i =
      LevelCat.mk (F.obj (piZeroOfSimplex
        ((X.map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n x))) :=
  rfl

private lemma levelwiseHomToNerve_app_edge {X : SimplicialObject SSet.{u}}
    {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : levelwiseLeftObj X ⟶ C)
    (n : SimplexCategoryᵒᵖ) (e : (X.obj (op ⦋1⦌)).obj n) :
    ((((levelwiseHomToNerve F).app (op ⦋1⦌)).app n e).hom :
      (LevelCat.mk (F.obj (piZeroOfSimplex
          ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app n e))) : LevelCat C n) ⟶
        LevelCat.mk (F.obj (piZeroOfSimplex
          ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app n e)))) =
      (F.map (piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app n e))
        (piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app n e))).app n
        (levelwiseEdgeClass X n
          (a := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app n e))
          (b := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app n e))
          ⟨(X.map (edgeHomOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)).op).app n e,
            by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
            by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩) :=
  rfl

/-- Natural bijection `(levelwiseLeftObj X ⟶ C) ≃ (X ⟶ levelwiseNerve.obj C)`. -/
def levelwiseHomEquiv (X : SimplicialObject SSet.{u})
    (C : EnrichedCat.{u, u + 1, u} SSet.{u}) :
    (levelwiseLeftObj X ⟶ C) ≃ (X ⟶ levelwiseNerve.obj C) where
  toFun := levelwiseHomToNerve
  invFun := levelwiseNerveToHom
  left_inv F := by
    have hobj (a : SSet.π₀ (X.obj (op ⦋0⦌))) :
        (levelwiseNerveToHom (levelwiseHomToNerve F)).obj a = F.obj a := by
      induction a using SSet.π₀.rec with
      | mk v =>
        have hv : SSet.π₀.mk v = piZeroOfSimplex (n := op ⦋0⦌) v := (piZeroOfSimplex_zero v).symm
        rw [hv, levelwiseNerveToHom_obj, levelwiseHomToNerve_app_obj]
        have h : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
          congrArg Opposite.op (Subsingleton.elim _ _)
        rw [h, X.map_id]
        rfl
    refine EnrichedFunctor.ext SSet.{u} hobj (fun a b ↦ ?_)
    refine NatTrans.ext (funext fun n ↦ ?_)
    ext f
    let G₁ : CategoryTheory.Quotient (LevelRel X n) ⥤ LevelCat C n :=
      { obj x := LevelCat.mk ((levelwiseNerveToHom (levelwiseHomToNerve F)).obj x.as.val)
        map {x y} g :=
          ((levelwiseNerveToHom (levelwiseHomToNerve F)).map x.as.val y.as.val).app n g
        map_id x := ConcreteCategory.congr_hom
          (NatTrans.congr_app ((levelwiseNerveToHom (levelwiseHomToNerve F)).map_id x.as.val) n)
          PUnit.unit
        map_comp {x y z} g₁ g₂ :=
          (levelCatFunctor (levelwiseNerveToHom (levelwiseHomToNerve F)) n).map_comp
            (X := LevelCat.mk x.as.val) (Y := LevelCat.mk y.as.val) (Z := LevelCat.mk z.as.val)
            g₁ g₂ }
    let G₂ : CategoryTheory.Quotient (LevelRel X n) ⥤ LevelCat C n :=
      { obj x := LevelCat.mk (F.obj x.as.val)
        map {x y} g := (F.map x.as.val y.as.val).app n g
        map_id x := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id x.as.val) n) PUnit.unit
        map_comp {x y z} g₁ g₂ :=
          (levelCatFunctor F n).map_comp
            (X := LevelCat.mk x.as.val) (Y := LevelCat.mk y.as.val) (Z := LevelCat.mk z.as.val)
            g₁ g₂ }
    have hEq : G₁ = G₂ := by
      refine CategoryTheory.Quotient.lift_unique' (LevelRel X n) G₁ G₂ ?_
      refine Paths.ext_functor (funext fun x ↦ congrArg LevelCat.mk (hobj x.val)) fun x y e ↦ ?_
      have h1id : edgeHomOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1) = 𝟙 ⦋1⦌ := by
        ext k; fin_cases k <;> rfl
      have hmap : (X.map (edgeHomOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)).op).app n
          e.val = e.val := by
        rw [h1id, op_id, X.map_id]; rfl
      have hc0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
        ext k; fin_cases k; rfl
      have hc1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
        ext k; fin_cases k; rfl
      have ha : piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app n
          e.val) = x.val := by
        rw [hc0]; exact e.property.1
      have hb : piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app n
          e.val) = y.val := by
        rw [hc1]; exact e.property.2
      have hFmap := levelwiseEdgeClass_map_congr F n ha hb
        ⟨(X.map (edgeHomOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)).op).app n e.val,
          by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
          by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩ e hmap
      have h0 : LevelCat.mk ((levelwiseNerveToHom (levelwiseHomToNerve F)).obj x.val) =
          (((levelwiseHomToNerve F).app (op ⦋1⦌)).app n e.val).obj 0 :=
        congrArg LevelCat.mk ((hobj x.val).trans (congrArg F.obj ha.symm))
      have h1 : (((levelwiseHomToNerve F).app (op ⦋1⦌)).app n e.val).obj 1 =
          LevelCat.mk ((levelwiseNerveToHom (levelwiseHomToNerve F)).obj y.val) :=
        congrArg LevelCat.mk ((congrArg F.obj hb).trans (hobj y.val).symm)
      have hL : (((levelwiseNerveToHom (levelwiseHomToNerve F)).map x.val y.val).app n
            (levelwiseEdgeClass X n e) :
            (LevelCat.mk ((levelwiseNerveToHom (levelwiseHomToNerve F)).obj x.val) :
              LevelCat C n) ⟶
              LevelCat.mk ((levelwiseNerveToHom (levelwiseHomToNerve F)).obj y.val)) =
          eqToHom h0 ≫ (((levelwiseHomToNerve F).app (op ⦋1⦌)).app n e.val).hom ≫ eqToHom h1 :=
        levelwiseNerveToHom_map_edge (levelwiseHomToNerve F) n e h0 h1
      have hstep : eqToHom h0 ≫ (((levelwiseHomToNerve F).app (op ⦋1⦌)).app n e.val).hom ≫
            eqToHom h1 =
          eqToHom (congrArg LevelCat.mk (hobj x.val)) ≫
            ((F.map x.val y.val).app n (levelwiseEdgeClass X n e) :
              (LevelCat.mk (F.obj x.val) : LevelCat C n) ⟶ LevelCat.mk (F.obj y.val)) ≫
            eqToHom (congrArg LevelCat.mk (hobj y.val)).symm := by
        rw [levelwiseHomToNerve_app_edge, hFmap]
        exact eqToHom_conj_trans (C := LevelCat C n) _ _ _ _ _
      exact hL.trans hstep
    have hfun : (((levelwiseNerveToHom (levelwiseHomToNerve F)).map a b).app n f :
        (LevelCat.mk ((levelwiseNerveToHom (levelwiseHomToNerve F)).obj a) : LevelCat C n) ⟶
          LevelCat.mk ((levelwiseNerveToHom (levelwiseHomToNerve F)).obj b)) =
        eqToHom (congrArg LevelCat.mk (hobj a)) ≫
          ((F.map a b).app n f :
            (LevelCat.mk (F.obj a) : LevelCat C n) ⟶ LevelCat.mk (F.obj b)) ≫
          eqToHom (congrArg LevelCat.mk (hobj b)).symm :=
      Functor.congr_hom hEq f
    have hcast : ∀ {u₁ u₂ v₁ v₂ : C} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (g : (u₁ ⟶[SSet.{u}] v₁).obj n),
        ((eqToHom (by rw [hu, hv]) : (u₁ ⟶[SSet.{u}] v₁) ⟶ (u₂ ⟶[SSet.{u}] v₂)).app n g :
            (LevelCat.mk u₂ : LevelCat C n) ⟶ LevelCat.mk v₂) =
          eqToHom (congrArg LevelCat.mk hu).symm ≫
            (g : (LevelCat.mk u₁ : LevelCat C n) ⟶ LevelCat.mk v₁) ≫
            eqToHom (congrArg LevelCat.mk hv) := by
      intro u₁ u₂ v₁ v₂ hu hv g
      subst hu hv
      exact (eqToHom_conj_rfl (C := LevelCat C n)
        (a := LevelCat.mk u₁) (b := LevelCat.mk v₁) g _ _).symm
    change ((eqToHom (by rw [hobj a, hobj b]) : _ ⟶ (F.obj a ⟶[SSet.{u}] F.obj b)).app n
        (((levelwiseNerveToHom (levelwiseHomToNerve F)).map a b).app n f) :
        (LevelCat.mk (F.obj a) : LevelCat C n) ⟶ LevelCat.mk (F.obj b)) =
      (F.map a b).app n f
    rw [hcast (hobj a) (hobj b), hfun]
    exact eqToHom_conj_cancel (congrArg LevelCat.mk (hobj a)) (congrArg LevelCat.mk (hobj b)) _
  right_inv α := by
    refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦ ?_))
    ext x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
    · change LevelCat.mk ((levelwiseNerveToHom α).obj (piZeroOfSimplex
          ((X.map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n x))) =
        (((α.app m).app n) x).obj i
      rw [levelwiseNerveToHom_obj]
      have hnat := bisimp_naturality_apply α (SimplexCategory.const ⦋0⦌ m.unop i).op n x
      exact congrArg (fun c : ComposableArrows (LevelCat C n) 0 ↦ c.obj 0) hnat
    · let i₀ : Fin (m.unop.len + 1) := ⟨i, by omega⟩
      let i₁ : Fin (m.unop.len + 1) := ⟨i + 1, by omega⟩
      have hij : i₀ ≤ i₁ := Nat.le_succ i
      have hnat : ((α.app (op ⦋1⦌)).app n) ((X.map (edgeHomOfLE hij).op).app n x) =
          ((levelwiseNerve.obj C).map (edgeHomOfLE hij).op).app n (((α.app m).app n) x) :=
        bisimp_naturality_apply α (edgeHomOfLE hij).op n x
      let a := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₀).op).app n x)
      let b := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₁).op).app n x)
      let e : (LevelQuivObj.mk a : LevelQuivObj X n) ⟶ LevelQuivObj.mk b :=
        ⟨(X.map (edgeHomOfLE hij).op).app n x,
          by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
          by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩
      have h0 : LevelCat.mk ((levelwiseNerveToHom α).obj a) =
          (((α.app (op ⦋1⦌)).app n) e.val).obj 0 := by
        rw [levelwiseNerveToHom_obj]
        have hn0 := bisimp_naturality_apply α (SimplexCategory.const ⦋0⦌ m.unop i₀).op n x
        have hn1 := congrArg (fun c : ComposableArrows (LevelCat C n) 1 ↦ c.obj 0) hnat
        exact (congrArg (fun c : ComposableArrows (LevelCat C n) 0 ↦ c.obj 0) hn0).trans hn1.symm
      have h1 : (((α.app (op ⦋1⦌)).app n) e.val).obj 1 =
          LevelCat.mk ((levelwiseNerveToHom α).obj b) := by
        rw [levelwiseNerveToHom_obj]
        have hn0 := bisimp_naturality_apply α (SimplexCategory.const ⦋0⦌ m.unop i₁).op n x
        have hn1 := congrArg (fun c : ComposableArrows (LevelCat C n) 1 ↦ c.obj 1) hnat
        exact hn1.trans (congrArg (fun c : ComposableArrows (LevelCat C n) 0 ↦ c.obj 0) hn0).symm
      change ((levelwiseNerveToHom α).map a b).app n (levelwiseEdgeClass X n e) =
        eqToHom _ ≫ (((α.app m).app n) x).map' i (i + 1) ≫ eqToHom _
      rw [levelwiseNerveToHom_map_edge α n e h0 h1]
      refine (composableArrows₁_hom_congr hnat h0 h1).trans ?_
      have hφ : ∀ (d : ComposableArrows (LevelCat C n) m.unop.len)
          {u v : LevelCat C n}
          (hu : u = (((levelwiseNerve.obj C).map (edgeHomOfLE hij).op).app n d).obj 0)
          (hv : (((levelwiseNerve.obj C).map (edgeHomOfLE hij).op).app n d).obj 1 = v)
          (hu' : u = d.obj i₀) (hv' : d.obj i₁ = v),
          eqToHom hu ≫ (((levelwiseNerve.obj C).map (edgeHomOfLE hij).op).app n d).hom ≫
            eqToHom hv = eqToHom hu' ≫ d.map' i (i + 1) ≫ eqToHom hv' := by
        intro d u v hu hv hu' hv'
        rfl
      exact hφ ((α.app m).app n x) _ _ _ _

lemma levelwiseHomEquiv_naturality_right
    (X : SimplicialObject SSet.{u}) (C D : EnrichedCat.{u, u + 1, u} SSet.{u})
    (G : C ⟶ D) (F : levelwiseLeftObj X ⟶ C) :
    levelwiseHomEquiv X D (F ≫ G) =
      levelwiseHomEquiv X C F ≫ levelwiseNerve.map G := by
  refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦ ?_))
  ext x
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
  let i₀ : Fin (m.unop.len + 1) := ⟨i, by omega⟩
  let i₁ : Fin (m.unop.len + 1) := ⟨i + 1, by omega⟩
  have hij : i₀ ≤ i₁ := Nat.le_succ i
  let a := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₀).op).app n x)
  let b := piZeroOfSimplex ((X.map (SimplexCategory.const ⦋0⦌ m.unop i₁).op).app n x)
  let e : (LevelQuivObj.mk a : LevelQuivObj X n) ⟶ LevelQuivObj.mk b :=
    ⟨(X.map (edgeHomOfLE hij).op).app n x,
      by rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE],
      by rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]⟩
  let f : (LevelCat.mk (G.obj (F.obj a)) : LevelCat D n) ⟶ LevelCat.mk (G.obj (F.obj b)) :=
    ((F ≫ G).map a b).app n (levelwiseEdgeClass X n e)
  change f = 𝟙 _ ≫ f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Left adjoint `levelwiseLeftAdj : SimplicialObject SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}`
to the levelwise nerve `levelwiseNerve`. -/
def levelwiseLeftAdj : SimplicialObject SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u} :=
  Adjunction.leftAdjointOfEquiv levelwiseHomEquiv levelwiseHomEquiv_naturality_right

/-- The reflective adjunction `levelwiseLeftAdj ⊣ levelwiseNerve`. -/
def levelwiseAdj : levelwiseLeftAdj.{u} ⊣ levelwiseNerve.{u} :=
  Adjunction.adjunctionOfEquivLeft levelwiseHomEquiv levelwiseHomEquiv_naturality_right

instance instReflectiveLevelwiseNerve : Reflective levelwiseNerve.{u} where
  L := levelwiseLeftAdj
  adj := levelwiseAdj

/-- `EnrichedCat.{u, u + 1, u} SSet.{u}` has all `u`-small colimits via the reflective embedding
`levelwiseNerve`. -/
instance instHasColimitsOfSizeEnrichedCatSSet :
    HasColimitsOfSize.{u, u} (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
  hasColimits_of_reflective levelwiseNerve.{u}

end CategoryTheory.EnrichedCat
