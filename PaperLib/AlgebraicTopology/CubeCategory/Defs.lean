module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort

/-!
# The Cube Category and Eilenberg–Zilber Factorization

This module develops the category `CategoryTheory.Cube` of combinatorial cubes (with faces and
degeneracies, without connections) and proves its strict unique Eilenberg–Zilber
degeneracy–face factorization.

## Main declarations

* `CategoryTheory.Cube`, `CategoryTheory.Cube.Hom`, `CategoryTheory.Cube.instSmallCategory`:
  the cube category and its category structure.
* `CategoryTheory.Cube.pt`, `CategoryTheory.Cube.interval`, `CategoryTheory.Cube.add`,
  `CategoryTheory.Cube.isTerminalPt`: point, interval, dimension addition, and terminality.
* `CategoryTheory.Cube.face`, `CategoryTheory.Cube.degen`, `CategoryTheory.Cube.proj`,
  `CategoryTheory.Cube.sumHom`: elementary face/degeneracy maps, cubical identities,
  terminal projections, and monoidal sum morphisms.
* `CategoryTheory.Cube.IsDegen`, `CategoryTheory.Cube.IsFace`, `CategoryTheory.Cube.degenPart`,
  `CategoryTheory.Cube.facePart`, `CategoryTheory.Cube.existsUnique_degen_comp_face`,
  `CategoryTheory.Cube.IsDegen.exists_section`: Eilenberg–Zilber factorization and sections.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

/-! ### 1. The Cube Category (`CategoryTheory.Cube`) -/

/-- An object of the cube category `Cube`, representing the combinatorial `dim`-cube `□^dim`. -/
@[ext]
structure Cube : Type where
  /-- Combinatorial dimension of the cube. -/
  dim : Nat
  deriving DecidableEq

namespace Cube

/-- The `0`-dimensional point cube `□^0`. -/
def pt : Cube := ⟨0⟩

/-- The `1`-dimensional interval cube `□^1`. -/
def interval : Cube := ⟨1⟩

/-- Monoidal addition of cube dimensions `□^(m + n)`. -/
def add (m n : Cube) : Cube := ⟨m.dim + n.dim⟩

@[simp] lemma mk_dim (n : Nat) : (Cube.mk n).dim = n := rfl

@[simp] lemma pt_dim : pt.dim = 0 := rfl

@[simp] lemma interval_dim : interval.dim = 1 := rfl

@[simp] lemma add_dim (m n : Cube) : (add m n).dim = m.dim + n.dim := rfl

/-- A morphism `m ⟶ n` in `Cube` (contravariantly represented by coordinate projections):
each coordinate `j : Fin n.dim` is either a coordinate `i : Fin m.dim` (`Sum.inl i`) or a
constant endpoint `ε : Bool` (`Sum.inr ε`), such that the selected input coordinates are
strictly increasing. -/
@[ext]
structure Hom (m n : Cube) : Type where
  /-- Coordinate assignment from target dimension `Fin n.dim` to `Fin m.dim ⊕ Bool`. -/
  toFun : Fin n.dim → Fin m.dim ⊕ Bool
  /-- Input coordinates appear in strictly increasing order. -/
  mono : ∀ {j₁ j₂ : Fin n.dim} {i₁ i₂ : Fin m.dim},
    j₁ < j₂ → toFun j₁ = Sum.inl i₁ → toFun j₂ = Sum.inl i₂ → i₁ < i₂

/-- Identity morphism on a cube `m`. -/
def idHom (m : Cube) : Hom m m where
  toFun := Sum.inl
  mono h h₁ h₂ := by
    cases h₁
    cases h₂
    exact h

/-- Composition of morphisms `f : Hom l m` and `g : Hom m n` in `Cube`. -/
def compHom {l m n : Cube} (f : Hom l m) (g : Hom m n) : Hom l n where
  toFun j := Sum.elim f.toFun Sum.inr (g.toFun j)
  mono {j₁ j₂ i₁ i₂} hj h₁ h₂ := by
    cases hg₁ : g.toFun j₁ with
    | inr ε => simp [hg₁] at h₁
    | inl k₁ =>
      cases hg₂ : g.toFun j₂ with
      | inr ε => simp [hg₂] at h₂
      | inl k₂ =>
        simp only [hg₁, Sum.elim_inl] at h₁
        simp only [hg₂, Sum.elim_inl] at h₂
        exact f.mono (g.mono hj hg₁ hg₂) h₁ h₂

instance instSmallCategory : SmallCategory Cube where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp f := by
    ext j
    simp only [compHom, idHom]
    cases h : f.toFun j <;> rfl
  comp_id f := rfl
  assoc f g h := by
    ext j
    simp only [compHom]
    cases h₁ : h.toFun j with
    | inr ε => rfl
    | inl k => cases h₂ : g.toFun k <;> rfl

/-- Extensionality for morphisms `f g : m ⟶ n` in `Cube`. -/
@[ext]
lemma hom_ext {m n : Cube} {f g : m ⟶ n} (h : ∀ j, f.toFun j = g.toFun j) : f = g :=
  Hom.ext (funext h)

/-- Underlying coordinate map of the identity morphism `𝟙 m`. -/
@[simp]
lemma id_toFun (m : Cube) (j : Fin m.dim) : (𝟙 m : m ⟶ m).toFun j = Sum.inl j := rfl

/-- Underlying coordinate map of a composite morphism `f ≫ g`. -/
@[simp]
lemma comp_toFun {l m n : Cube} (f : l ⟶ m) (g : m ⟶ n) (j : Fin n.dim) :
    (f ≫ g).toFun j = Sum.elim f.toFun Sum.inr (g.toFun j) := rfl

/-- Elementary face inclusion `⟨n⟩ ⟶ ⟨n + 1⟩` inserting constant coordinate `ε : Bool` at
position `j : Fin (n + 1)`. -/
def face (n : Nat) (j : Fin (n + 1)) (ε : Bool) : Cube.mk n ⟶ Cube.mk (n + 1) where
  toFun := Fin.insertNth (α := fun _ => Fin n ⊕ Bool) j (Sum.inr ε) Sum.inl
  mono {j₁ j₂ i₁ i₂} hj h₁ h₂ := by
    by_cases hj₁ : j₁ = j
    · subst hj₁; simp at h₁
    · by_cases hj₂ : j₂ = j
      · subst hj₂; simp at h₂
      · obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq hj₁
        obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hj₂
        simp only [Fin.insertNth_apply_succAbove, Sum.inl.injEq] at h₁ h₂
        subst h₁ h₂
        exact (Fin.strictMono_succAbove j).lt_iff_lt.mp hj

/-- Underlying coordinate map of `Cube.face`. -/
@[simp]
lemma face_toFun (n : Nat) (j : Fin (n + 1)) (ε : Bool) :
    (face n j ε).toFun = Fin.insertNth (α := fun _ => Fin n ⊕ Bool) j (Sum.inr ε) Sum.inl :=
  rfl

/-- Evaluating `Cube.face n j ε` at the inserted coordinate `j` yields `Sum.inr ε`. -/
@[simp]
lemma face_toFun_self (n : Nat) (j : Fin (n + 1)) (ε : Bool) :
    (face n j ε).toFun j = Sum.inr ε :=
  Fin.insertNth_apply_same (α := fun _ => Fin n ⊕ Bool) j (Sum.inr ε) Sum.inl

/-- Evaluating `Cube.face n j ε` at `j.succAbove k` yields `Sum.inl k`. -/
@[simp]
lemma face_toFun_succAbove (n : Nat) (j : Fin (n + 1)) (ε : Bool) (k : Fin n) :
    (face n j ε).toFun (j.succAbove k) = Sum.inl k :=
  Fin.insertNth_apply_succAbove (α := fun _ => Fin n ⊕ Bool) j (Sum.inr ε) Sum.inl k

/-- Elementary degeneracy projection `⟨n + 1⟩ ⟶ ⟨n⟩` skipping coordinate `j : Fin (n + 1)`. -/
def degen (n : Nat) (j : Fin (n + 1)) : Cube.mk (n + 1) ⟶ Cube.mk n where
  toFun k := Sum.inl (j.succAbove k)
  mono hj h₁ h₂ := by
    simp only [Sum.inl.injEq] at h₁ h₂
    subst h₁ h₂
    exact Fin.strictMono_succAbove j hj

/-- Underlying coordinate map of `Cube.degen`. -/
@[simp]
lemma degen_toFun (n : Nat) (j : Fin (n + 1)) (k : Fin n) :
    (degen n j).toFun k = Sum.inl (j.succAbove k) := rfl

/-- Terminal projection `⟨n⟩ ⟶ ⟨0⟩` to the `0`-cube. -/
def proj (n : Nat) : Cube.mk n ⟶ Cube.mk 0 where
  toFun := Fin.elim0
  mono {j₁} := Fin.elim0 j₁

/-- Unique morphism from any `m : Cube` to `⟨0⟩` is `Cube.proj m.dim`. -/
lemma eq_proj {m : Cube} (f : m ⟶ Cube.mk 0) : f = proj m.dim := by
  ext j
  exact Fin.elim0 j

instance instUniqueToPt (m : Cube) : Unique (m ⟶ pt) where
  default := proj m.dim
  uniq := eq_proj

/-- `Cube.pt` is terminal in `Cube`. -/
def isTerminalPt : Limits.IsTerminal pt :=
  Limits.IsTerminal.ofUnique pt

/-- Value formula for `Fin.succAbove p i`. -/
lemma val_succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : Nat) = if i.val < p.val then i.val else i.val + 1 := by
  have h : i.castSucc < p ↔ i.val < p.val := by simp [Fin.lt_def]
  rw [Fin.succAbove]
  simp only [h]
  split_ifs <;> rfl

private lemma succAbove_succAbove_of_le {n : Nat} {i j : Fin (n + 1)} (hij : i ≤ j) (k : Fin n) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  ext
  simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

private lemma succ_succAbove_of_le {n : Nat} {i j : Fin (n + 1)} (hij : i ≤ j) :
    j.succ.succAbove i = i.castSucc := by
  ext
  simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

private lemma castSucc_succAbove_of_le {n : Nat} {i j : Fin (n + 1)} (hij : i ≤ j) :
    i.castSucc.succAbove j = j.succ := by
  ext
  simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

private lemma castSucc_succAbove_succ_of_le {n : Nat} {i j : Fin (n + 1)} (hji : j ≤ i) :
    j.castSucc.succAbove i = i.succ := by
  ext
  simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- Cubical face commutation law: for `i ≤ j`, inserting `ε` at `i` then `δ` at `j.succ` agrees
with inserting `δ` at `j` then `ε` at `i.castSucc`. -/
lemma face_comp_face {n : Nat} {i j : Fin (n + 1)} (hij : i ≤ j) (ε δ : Bool) :
    face n i ε ≫ face (n + 1) j.succ δ = face n j δ ≫ face (n + 1) i.castSucc ε := by
  ext x
  by_cases hx₁ : x = j.succ
  · subst hx₁
    have hsub : j.succ = i.castSucc.succAbove j := (castSucc_succAbove_of_le hij).symm
    simp only [comp_toFun, face_toFun_self]
    rw [hsub, face_toFun_succAbove]
    simp
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx₁
    by_cases hy : y = i
    · cases hy
      have hsub : j.succ.succAbove i = i.castSucc := succ_succAbove_of_le hij
      simp only [comp_toFun, face_toFun_succAbove, Sum.elim_inl, face_toFun_self]
      rw [hsub, face_toFun_self]
      rfl
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hy
      simp only [comp_toFun, face_toFun_succAbove, Sum.elim_inl]
      rw [succAbove_succAbove_of_le hij k, face_toFun_succAbove]
      simp

/-- Face followed by degeneracy at the same index is the identity. -/
@[simp]
lemma face_comp_degen_self (n : Nat) (j : Fin (n + 1)) (ε : Bool) :
    face n j ε ≫ degen n j = 𝟙 (Cube.mk n) := by
  ext k
  simp

/-- Cubical face-degeneracy commutation law when the face index is strictly below the degeneracy
index (`i ≤ j`). -/
lemma face_comp_degen_of_le {n : Nat} {i j : Fin (n + 1)} (hij : i ≤ j) (ε : Bool) :
    face (n + 1) i.castSucc ε ≫ degen (n + 1) j.succ = degen n j ≫ face n i ε := by
  ext x
  by_cases hx : x = i
  · subst hx
    simp only [comp_toFun, degen_toFun, Sum.elim_inl, succ_succAbove_of_le hij,
      face_toFun_self, Sum.elim_inr]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hx
    simp only [comp_toFun, degen_toFun, Sum.elim_inl, succAbove_succAbove_of_le hij k,
      face_toFun_succAbove]

/-- Cubical face-degeneracy commutation law when the degeneracy index is strictly below the face
index (`j ≤ i`). -/
lemma face_comp_degen_of_ge {n : Nat} {i j : Fin (n + 1)} (hji : j ≤ i) (ε : Bool) :
    face (n + 1) i.succ ε ≫ degen (n + 1) j.castSucc = degen n j ≫ face n i ε := by
  ext x
  by_cases hx : x = i
  · subst hx
    simp only [comp_toFun, degen_toFun, Sum.elim_inl, castSucc_succAbove_succ_of_le hji,
      face_toFun_self, Sum.elim_inr]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hx
    simp only [comp_toFun, degen_toFun, Sum.elim_inl, ← succAbove_succAbove_of_le hji k,
      face_toFun_succAbove]

/-- Cubical degeneracy commutation law: for `i ≤ j`, skipping `i` then `j.succ` agrees with
skipping `j` then `i.castSucc`. -/
lemma degen_comp_degen {n : Nat} {i j : Fin (n + 1)} (hij : i ≤ j) :
    degen (n + 1) j.succ ≫ degen n i = degen (n + 1) i.castSucc ≫ degen n j := by
  ext k
  simp [succAbove_succAbove_of_le hij k]

/-- Monoidal sum of morphisms `f : m₁ ⟶ n₁` and `g : m₂ ⟶ n₂` in `Cube`. -/
def sumHom {m₁ n₁ m₂ n₂ : Cube} (f : m₁ ⟶ n₁) (g : m₂ ⟶ n₂) :
    Cube.mk (m₁.dim + m₂.dim) ⟶ Cube.mk (n₁.dim + n₂.dim) where
  toFun := Fin.addCases (fun j₁ => Sum.map (Fin.castAdd m₂.dim) id (f.toFun j₁))
    (fun j₂ => Sum.map (Fin.natAdd m₁.dim) id (g.toFun j₂))
  mono {j₁ j₂ i₁ i₂} hj h₁ h₂ := by
    induction j₁ using Fin.addCases with
    | left a₁ =>
      simp only [Fin.addCases_left] at h₁
      cases hf₁ : f.toFun a₁ with
      | inr ε => simp [hf₁] at h₁
      | inl b₁ =>
        simp only [hf₁, Sum.map_inl, Sum.inl.injEq] at h₁; subst h₁
        induction j₂ using Fin.addCases with
        | left a₂ =>
          simp only [Fin.addCases_left] at h₂
          cases hf₂ : f.toFun a₂ with
          | inr ε => simp [hf₂] at h₂
          | inl b₂ =>
            simp only [hf₂, Sum.map_inl, Sum.inl.injEq] at h₂; subst h₂
            have ha : a₁ < a₂ := by rw [Fin.lt_def] at hj ⊢; simpa using hj
            have hb := f.mono ha hf₁ hf₂
            rw [Fin.lt_def] at hb ⊢; simpa using hb
        | right a₂ =>
          simp only [Fin.addCases_right] at h₂
          cases hg₂ : g.toFun a₂ with
          | inr ε => simp [hg₂] at h₂
          | inl b₂ =>
            simp only [hg₂, Sum.map_inl, Sum.inl.injEq] at h₂; subst h₂
            rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
    | right a₁ =>
      simp only [Fin.addCases_right] at h₁
      cases hg₁ : g.toFun a₁ with
      | inr ε => simp [hg₁] at h₁
      | inl b₁ =>
        simp only [hg₁, Sum.map_inl, Sum.inl.injEq] at h₁; subst h₁
        induction j₂ using Fin.addCases with
        | left a₂ =>
          rw [Fin.lt_def] at hj; simp only [Fin.val_natAdd, Fin.val_castAdd] at hj; omega
        | right a₂ =>
          simp only [Fin.addCases_right] at h₂
          cases hg₂ : g.toFun a₂ with
          | inr ε => simp [hg₂] at h₂
          | inl b₂ =>
            simp only [hg₂, Sum.map_inl, Sum.inl.injEq] at h₂; subst h₂
            have ha : a₁ < a₂ := by
              rw [Fin.lt_def] at hj ⊢; simp only [Fin.val_natAdd] at hj; omega
            have hb := g.mono ha hg₁ hg₂
            rw [Fin.lt_def] at hb ⊢; simp only [Fin.val_natAdd]; omega

/-- Action of `Cube.sumHom f g` on left-block coordinates `Fin.castAdd`. -/
lemma sumHom_toFun_castAdd {m₁ n₁ m₂ n₂ : Cube} (f : m₁ ⟶ n₁) (g : m₂ ⟶ n₂)
    (j₁ : Fin n₁.dim) :
    (sumHom f g).toFun (Fin.castAdd n₂.dim j₁) =
      Sum.map (Fin.castAdd m₂.dim) id (f.toFun j₁) := by
  simp [sumHom]

/-- Action of `Cube.sumHom f g` on right-block coordinates `Fin.natAdd`. -/
lemma sumHom_toFun_natAdd {m₁ n₁ m₂ n₂ : Cube} (f : m₁ ⟶ n₁) (g : m₂ ⟶ n₂)
    (j₂ : Fin n₂.dim) :
    (sumHom f g).toFun (Fin.natAdd n₁.dim j₂) =
      Sum.map (Fin.natAdd m₁.dim) id (g.toFun j₂) := by
  simp [sumHom]

/-- Simp-normal form of `Cube.sumHom_toFun_castAdd` on explicit dimensions. -/
@[simp]
lemma sumHom_toFun_mk_castAdd {m₁ n₁ m₂ n₂ : Nat}
    (f : Cube.mk m₁ ⟶ Cube.mk n₁) (g : Cube.mk m₂ ⟶ Cube.mk n₂) (j₁ : Fin n₁) :
    (sumHom f g).toFun (Fin.castAdd n₂ j₁) = Sum.map (Fin.castAdd m₂) id (f.toFun j₁) :=
  sumHom_toFun_castAdd f g j₁

/-- Simp-normal form of `Cube.sumHom_toFun_natAdd` on explicit dimensions. -/
@[simp]
lemma sumHom_toFun_mk_natAdd {m₁ n₁ m₂ n₂ : Nat}
    (f : Cube.mk m₁ ⟶ Cube.mk n₁) (g : Cube.mk m₂ ⟶ Cube.mk n₂) (j₂ : Fin n₂) :
    (sumHom f g).toFun (Fin.natAdd n₁ j₂) = Sum.map (Fin.natAdd m₁) id (g.toFun j₂) :=
  sumHom_toFun_natAdd f g j₂

/-- `Cube.sumHom` preserves identity morphisms. -/
@[simp]
lemma sumHom_id (m₁ m₂ : Cube) :
    sumHom (𝟙 m₁) (𝟙 m₂) = 𝟙 (Cube.mk (m₁.dim + m₂.dim)) := by
  ext j; induction j using Fin.addCases <;> simp

/-- `Cube.sumHom` distributes over composition. -/
lemma sumHom_comp {l₁ m₁ n₁ l₂ m₂ n₂ : Cube}
    (f₁ : l₁ ⟶ m₁) (f₂ : m₁ ⟶ n₁) (g₁ : l₂ ⟶ m₂) (g₂ : m₂ ⟶ n₂) :
    sumHom (f₁ ≫ f₂) (g₁ ≫ g₂) = sumHom f₁ g₁ ≫ sumHom f₂ g₂ := by
  ext j
  induction j using Fin.addCases with
  | left j₁ => simp only [sumHom_toFun_castAdd, comp_toFun]; cases f₂.toFun j₁ <;> simp
  | right j₂ => simp only [sumHom_toFun_natAdd, comp_toFun]; cases g₂.toFun j₂ <;> simp

/-- Left-factor composition law for `Cube.sumHom`. -/
lemma sumHom_comp_left {l₁ m₁ n₁ m₂ n₂ : Cube}
    (f₁ : l₁ ⟶ m₁) (f₂ : m₁ ⟶ n₁) (g : m₂ ⟶ n₂) :
    sumHom (f₁ ≫ f₂) g = sumHom f₁ (𝟙 m₂) ≫ sumHom f₂ g := by
  rw [← sumHom_comp, Category.id_comp]

/-- Right-factor composition law for `Cube.sumHom`. -/
lemma sumHom_comp_right {m₁ n₁ l₂ m₂ n₂ : Cube}
    (f : m₁ ⟶ n₁) (g₁ : l₂ ⟶ m₂) (g₂ : m₂ ⟶ n₂) :
    sumHom f (g₁ ≫ g₂) = sumHom (𝟙 m₁) g₁ ≫ sumHom f g₂ := by
  rw [← sumHom_comp, Category.id_comp]

/-- Right-whiskering an elementary face map with `𝟙 ⟨m⟩` shifts the face index by `m`. -/
lemma sumHom_id_face (m k : Nat) (j : Fin (k + 1)) (ε : Bool) :
    sumHom (𝟙 (Cube.mk m)) (face k j ε) = face (m + k) (Fin.natAdd m j) ε := by
  ext x; have hxlt : x.val < m + (k + 1) := x.isLt
  by_cases hlt : x.val < m
  · let a : Fin m := ⟨x.val, hlt⟩
    have hx₁ : x = Fin.castAdd (k + 1) a := by ext; rfl
    have hx₂ : x = (Fin.natAdd m j).succAbove (Fin.castAdd k a) := by
      ext; simp only [val_succAbove, Fin.val_castAdd, Fin.val_natAdd, a]; split_ifs <;> omega
    conv_lhs => rw [hx₁]
    conv_rhs => rw [hx₂]
    simp
  · let b : Fin (k + 1) := ⟨x.val - m, by omega⟩
    have hx₁ : x = Fin.natAdd m b := by ext; simp [b]; omega
    by_cases hb : b = j
    · subst hb; rw [hx₁]; simp
    · obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hb
      have hx₂ : x = (Fin.natAdd m j).succAbove (Fin.natAdd m c) := by
        ext; have h1 := congrArg Fin.val hx₁; have h2 := congrArg Fin.val hc
        simp only [val_succAbove, Fin.val_natAdd] at h1 h2 ⊢; split_ifs at h2 ⊢ <;> omega
      conv_lhs => rw [hx₁]
      conv_rhs => rw [hx₂]
      rw [sumHom_toFun_mk_natAdd, face_toFun_succAbove, ← hc, face_toFun_succAbove]; rfl

/-- Right-whiskering an elementary degeneracy with `𝟙 ⟨m⟩` shifts the degeneracy index by `m`. -/
lemma sumHom_id_degen (m k : Nat) (j : Fin (k + 1)) :
    sumHom (𝟙 (Cube.mk m)) (degen k j) = degen (m + k) (Fin.natAdd m j) := by
  ext x; have hxlt : x.val < m + k := x.isLt
  by_cases hlt : x.val < m
  · let a : Fin m := ⟨x.val, hlt⟩
    have hx : x = Fin.castAdd k a := by ext; rfl
    rw [hx]; simp only [sumHom_toFun_mk_castAdd, id_toFun, Sum.map_inl, degen_toFun]
    congr 1; ext; simp only [val_succAbove, Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega
  · let b : Fin k := ⟨x.val - m, by omega⟩
    have hx : x = Fin.natAdd m b := by ext; simp [b]; omega
    rw [hx]; simp only [sumHom_toFun_mk_natAdd, degen_toFun, Sum.map_inl]
    congr 1; ext; simp only [val_succAbove, Fin.val_natAdd]; split_ifs <;> omega

private lemma comp_eqToHom_mk_toFun {l N M : Nat} (h : N = M)
    (f : Cube.mk l ⟶ Cube.mk N) (y : Fin M) :
    (f ≫ eqToHom (congrArg Cube.mk h)).toFun y = f.toFun ⟨y.val, by subst h; exact y.isLt⟩ := by
  subst h; simp

private lemma eqToHom_mk_comp_toFun {N M r : Nat} (h : N = M)
    (f : Cube.mk M ⟶ Cube.mk r) (y : Fin r) :
    (eqToHom (congrArg Cube.mk h) ≫ f).toFun y =
      Sum.map (fun z : Fin M => (⟨z.val, by subst h; exact z.isLt⟩ : Fin N)) id (f.toFun y) := by
  subst h; simp only [eqToHom_refl, Category.id_comp]; cases f.toFun y <;> rfl

/-- Left-whiskering an elementary face map with `𝟙 ⟨k⟩` preserves the face index value. -/
lemma sumHom_face_id (m k : Nat) (i : Fin (m + 1)) (ε : Bool) :
    sumHom (face m i ε) (𝟙 (Cube.mk k)) ≫
      eqToHom (congrArg Cube.mk (Nat.add_right_comm m 1 k)) =
      face (m + k) ⟨i.val, by omega⟩ ε := by
  ext x; have hxlt : x.val < (m + k) + 1 := x.isLt
  rw [comp_eqToHom_mk_toFun (Nat.add_right_comm m 1 k)]
  by_cases hx : x.val = i.val
  · have hx₁ : (⟨x.val, by omega⟩ : Fin ((m + 1) + k)) = Fin.castAdd k i := by ext; exact hx
    have hx₂ : x = (⟨i.val, by omega⟩ : Fin ((m + k) + 1)) := by ext; exact hx
    rw [hx₁, hx₂]; simp
  · by_cases hlt : x.val < m + 1
    · let y : Fin (m + 1) := ⟨x.val, hlt⟩
      have hyi : y ≠ i := fun h => hx (congrArg Fin.val h)
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hyi
      have hx₁ : (⟨x.val, by omega⟩ : Fin ((m + 1) + k)) = Fin.castAdd k (i.succAbove a) := by
        ext; simpa [y] using congrArg Fin.val ha.symm
      have hx₂ : x = (⟨i.val, by omega⟩ : Fin ((m + k) + 1)).succAbove (Fin.castAdd k a) := by
        ext; have ha' : (i.succAbove a : Nat) = x.val := congrArg Fin.val ha
        simp only [val_succAbove, Fin.val_castAdd] at ha' ⊢; split_ifs at ha' ⊢ <;> omega
      rw [hx₁, hx₂]; simp
    · let b : Fin k := ⟨x.val - (m + 1), by omega⟩
      have hx₁ : (⟨x.val, by omega⟩ : Fin ((m + 1) + k)) = Fin.natAdd (m + 1) b := by
        ext; simp [b]; omega
      have hx₂ : x = (⟨i.val, by omega⟩ : Fin ((m + k) + 1)).succAbove
          (Fin.natAdd m ⟨b.val, by omega⟩) := by
        ext; simp only [val_succAbove, Fin.val_natAdd, b]; split_ifs <;> omega
      rw [hx₁, hx₂]; simp

/-- Left-whiskering an elementary degeneracy with `𝟙 ⟨k⟩` preserves the degeneracy index value. -/
lemma sumHom_degen_id (m k : Nat) (i : Fin (m + 1)) :
    eqToHom (congrArg Cube.mk (Nat.add_right_comm m 1 k).symm) ≫
      sumHom (degen m i) (𝟙 (Cube.mk k)) =
      degen (m + k) ⟨i.val, by omega⟩ := by
  ext x; have hxlt : x.val < m + k := x.isLt; have hilt : i.val < m + 1 := i.isLt
  rw [eqToHom_mk_comp_toFun (Nat.add_right_comm m 1 k).symm]
  by_cases hlt : x.val < m
  · let a : Fin m := ⟨x.val, hlt⟩
    have hx : x = Fin.castAdd k a := by ext; rfl
    rw [hx]; simp only [sumHom_toFun_mk_castAdd, degen_toFun, Sum.map_inl]
    congr 1; ext; simp only [Fin.val_castAdd, val_succAbove]
  · let b : Fin k := ⟨x.val - m, by omega⟩
    have hx : x = Fin.natAdd m b := by ext; simp [b]; omega
    rw [hx]; simp only [sumHom_toFun_mk_natAdd, id_toFun, Sum.map_inl, degen_toFun]
    congr 1; ext; simp only [val_succAbove, Fin.val_natAdd]; split_ifs <;> omega

/-! #### Unique Eilenberg–Zilber Factorization in `Cube` -/

/-- A morphism `σ : m ⟶ d` in `Cube` is a *degeneracy* if every coordinate of `d` is hit by
some coordinate of `m` (i.e., `σ.toFun` takes no constant `Sum.inr` values). -/
def IsDegen {m d : Cube} (σ : m ⟶ d) : Prop :=
  ∀ i : Fin d.dim, ∃ k : Fin m.dim, σ.toFun i = Sum.inl k

/-- A morphism `δ : d ⟶ n` in `Cube` is a *face map* if every coordinate of `d` appears in
the image of `δ.toFun`. -/
def IsFace {d n : Cube} (δ : d ⟶ n) : Prop :=
  ∀ k : Fin d.dim, ∃ j : Fin n.dim, δ.toFun j = Sum.inl k

/-- Identity morphisms are degeneracies. -/
@[simp]
lemma isDegen_id (m : Cube) : IsDegen (𝟙 m) := fun i => ⟨i, rfl⟩

/-- Degeneracies are closed under composition. -/
lemma isDegen_comp {l m d : Cube} {σ₁ : l ⟶ m} {σ₂ : m ⟶ d}
    (h₁ : IsDegen σ₁) (h₂ : IsDegen σ₂) : IsDegen (σ₁ ≫ σ₂) := by
  intro i
  obtain ⟨j, hj⟩ := h₂ i
  obtain ⟨k, hk⟩ := h₁ j
  exact ⟨k, by simp [hj, hk]⟩

/-- Elementary degeneracies `Cube.degen n j` satisfy `IsDegen`. -/
@[simp]
lemma isDegen_degen (n : Nat) (j : Fin (n + 1)) : IsDegen (degen n j) :=
  fun k => ⟨j.succAbove k, rfl⟩

/-- Identity morphisms are face maps. -/
@[simp]
lemma isFace_id (n : Cube) : IsFace (𝟙 n) := fun k => ⟨k, rfl⟩

/-- Face maps are closed under composition. -/
lemma isFace_comp {d m n : Cube} {δ₁ : d ⟶ m} {δ₂ : m ⟶ n}
    (h₁ : IsFace δ₁) (h₂ : IsFace δ₂) : IsFace (δ₁ ≫ δ₂) := by
  intro k
  obtain ⟨i, hi⟩ := h₁ k
  obtain ⟨j, hj⟩ := h₂ i
  exact ⟨j, by simp [hj, hi]⟩

/-- Elementary face maps `Cube.face n j ε` satisfy `IsFace`. -/
@[simp]
lemma isFace_face (n : Nat) (j : Fin (n + 1)) (ε : Bool) : IsFace (face n j ε) :=
  fun k => ⟨j.succAbove k, face_toFun_succAbove n j ε k⟩

/-- Face maps are monomorphisms in `Cube`: right-cancellation holds. -/
lemma IsFace.comp_cancel {a d n : Cube} {δ : d ⟶ n} (hδ : IsFace δ)
    {f₁ f₂ : a ⟶ d} (h : f₁ ≫ δ = f₂ ≫ δ) : f₁ = f₂ := by
  ext k
  obtain ⟨j, hj⟩ := hδ k
  have hj' := congrArg (fun φ : a ⟶ n => φ.toFun j) h
  simpa [hj] using hj'

instance IsFace.mono_hom {d n : Cube} (δ : d ⟶ n) [Fact (IsFace δ)] : Mono δ where
  right_cancellation _ _ h := IsFace.comp_cancel Fact.out h

private lemma strictMono_surjective_eq {S : Type*} [LinearOrder S] [Finite S]
    {d : Nat} {f g : Fin d → S} (hf : StrictMono f) (hg : StrictMono g)
    (hfS : Function.Surjective f) (hgS : Function.Surjective g) : f = g := by
  classical
  have : Fintype S := Fintype.ofFinite S
  funext k
  have hcard : ∀ (h : Fin d → S), StrictMono h → Function.Surjective h →
      (Finset.univ.filter (fun y : S => y < h k)).card = k.val := by
    intro h hh hhS
    have himg : Finset.univ.filter (fun y : S => y < h k) =
        (Finset.univ.filter (fun x : Fin d => x < k)).image h := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hy => by obtain ⟨x, rfl⟩ := hhS y; exact ⟨x, hh.lt_iff_lt.mp hy, rfl⟩,
        fun ⟨x, hx, hxy⟩ => hxy ▸ hh hx⟩
    have himg2 : (Finset.univ.filter (fun x : Fin d => x < k)).image Fin.val =
        Finset.range k.val := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨x, hx, hxm⟩ => hxm ▸ hx, fun hm => ⟨⟨m, lt_trans hm k.isLt⟩, hm, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective _ hh.injective,
      ← Finset.card_image_of_injective _ Fin.val_injective, himg2, Finset.card_range]
  have hlt : ∀ {f₁ f₂ : Fin d → S}, StrictMono f₁ → StrictMono f₂ →
      Function.Surjective f₁ → Function.Surjective f₂ → ¬ f₁ k < f₂ k := by
    intro f₁ f₂ hf₁ hf₂ hf₁S hf₂S hfg
    have hsub : Finset.univ.filter (fun y : S => y < f₁ k) ⊂
        Finset.univ.filter (fun y : S => y < f₂ k) := by
      rw [Finset.ssubset_iff_of_subset (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact lt_trans hy hfg)]
      exact ⟨f₁ k, by simp [hfg], by simp⟩
    have hc := Finset.card_lt_card hsub
    rw [hcard f₁ hf₁ hf₁S, hcard f₂ hf₂ hf₂S] at hc
    exact Nat.lt_irrefl _ hc
  exact le_antisymm (le_of_not_gt (hlt hg hf hgS hfS)) (le_of_not_gt (hlt hf hg hfS hgS))

private lemma face_preimage_strictMono {d n : Cube} {δ : d ⟶ n} {g : Fin d.dim → Fin n.dim}
    (hg : ∀ k, δ.toFun (g k) = Sum.inl k) : StrictMono g := by
  intro k₁ k₂ hk
  have hinj : Function.Injective g := fun a b hab =>
    Sum.inl.inj ((hg a).symm.trans (hab ▸ hg b))
  by_contra hle
  rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hlt
  · exact absurd (hinj heq.symm) (ne_of_lt hk)
  · exact absurd (δ.mono hlt (hg k₂) (hg k₁)) (not_lt_of_gt hk)

/-- Every degeneracy `σ : m ⟶ d` admits a face section `δ : d ⟶ m` with `δ ≫ σ = 𝟙 d`. -/
theorem IsDegen.exists_section {m d : Cube} {σ : m ⟶ d} (hσ : IsDegen σ) :
    ∃ δ : d ⟶ m, IsFace δ ∧ δ ≫ σ = 𝟙 d := by
  classical
  choose f hf using hσ
  have hf_mono : StrictMono f := fun i₁ i₂ hi => σ.mono hi (hf i₁) (hf i₂)
  refine ⟨⟨fun k => if hk : ∃ i, f i = k then Sum.inl hk.choose else Sum.inr false, ?_⟩, ?_, ?_⟩
  · intro k₁ k₂ i₁ i₂ hk h₁ h₂
    split_ifs at h₁ with hk₁
    · simp only [Sum.inl.injEq] at h₁
      split_ifs at h₂ with hk₂
      · simp only [Sum.inl.injEq] at h₂
        have hi₁ : f i₁ = k₁ := h₁ ▸ hk₁.choose_spec
        have hi₂ : f i₂ = k₂ := h₂ ▸ hk₂.choose_spec
        by_contra hle
        have hfk := hf_mono.monotone (le_of_not_gt hle)
        rw [hi₁, hi₂] at hfk
        exact absurd hk (not_lt_of_ge hfk)
  · intro i
    refine ⟨f i, ?_⟩
    dsimp only; split_ifs with hk
    · exact congrArg Sum.inl (hf_mono.injective hk.choose_spec)
    · exact absurd ⟨i, rfl⟩ hk
  · ext i
    simp only [comp_toFun, hf i, Sum.elim_inl, id_toFun]
    split_ifs with hk
    · exact congrArg Sum.inl (hf_mono.injective hk.choose_spec)
    · exact absurd ⟨i, rfl⟩ hk

/-- Degeneracies are epimorphisms in `Cube`: left-cancellation holds. -/
lemma IsDegen.comp_cancel {m d n : Cube} {σ : m ⟶ d} (hσ : IsDegen σ)
    {g₁ g₂ : d ⟶ n} (h : σ ≫ g₁ = σ ≫ g₂) : g₁ = g₂ := by
  obtain ⟨δ, _, hδσ⟩ := hσ.exists_section
  rw [← Category.id_comp g₁, ← hδσ, Category.assoc, h, ← Category.assoc, hδσ, Category.id_comp]

/-- A degeneracy `σ : m ⟶ d` satisfies `d.dim ≤ m.dim`. -/
lemma IsDegen.dim_le {m d : Cube} {σ : m ⟶ d} (hσ : IsDegen σ) : d.dim ≤ m.dim := by
  classical
  choose f hf using hσ
  have hf_mono : StrictMono f := fun _ _ hi => σ.mono hi (hf _) (hf _)
  simpa using Fintype.card_le_of_injective f hf_mono.injective

/-- A face map `δ : d ⟶ n` satisfies `d.dim ≤ n.dim`. -/
lemma IsFace.dim_le {d n : Cube} {δ : d ⟶ n} (hδ : IsFace δ) : d.dim ≤ n.dim := by
  classical
  choose g hg using hδ
  simpa using Fintype.card_le_of_injective g (face_preimage_strictMono hg).injective

/-- Any endomorphism degeneracy `σ : m ⟶ m` is the identity `𝟙 m`. -/
lemma IsDegen.eq_id_of_dim_eq {m : Cube} {σ : m ⟶ m} (hσ : IsDegen σ) : σ = 𝟙 m := by
  classical
  choose f hf using hσ
  have hf_mono : StrictMono f := fun _ _ hi => σ.mono hi (hf _) (hf _)
  have hid := strictMono_surjective_eq hf_mono strictMono_id
    (Finite.surjective_of_injective hf_mono.injective) Function.surjective_id
  ext i; rw [hf i, hid]; rfl

/-- Any endomorphism face map `δ : n ⟶ n` is the identity `𝟙 n`. -/
lemma IsFace.eq_id_of_dim_eq {n : Cube} {δ : n ⟶ n} (hδ : IsFace δ) : δ = 𝟙 n := by
  classical
  choose g hg using hδ
  have hg_mono := face_preimage_strictMono hg
  have hid := strictMono_surjective_eq hg_mono strictMono_id
    (Finite.surjective_of_injective hg_mono.injective) Function.surjective_id
  ext j; have h1 := hg j; rw [hid] at h1; exact h1

/-- Any proper face map `δ : ⟨d⟩ ⟶ ⟨n + 1⟩` with `d ≤ n` factors through an elementary face
map `Cube.face n j ε`. -/
lemma IsFace.exists_comp_face_of_dim_lt {d n : Nat}
    {δ : Cube.mk d ⟶ Cube.mk (n + 1)} (hδ : IsFace δ) (hd : d ≤ n) :
    ∃ (δ' : Cube.mk d ⟶ Cube.mk n) (j : Fin (n + 1)) (ε : Bool),
      IsFace δ' ∧ δ = δ' ≫ face n j ε := by
  classical
  choose g hg using hδ
  have hnot_surj : ¬ Function.Surjective g := fun hs => by
    have := Fintype.card_le_of_surjective g hs; simp at this; omega
  dsimp [Function.Surjective] at hnot_surj; push Not at hnot_surj
  obtain ⟨j₀, hj₀⟩ := hnot_surj
  have hnot_inl : ∀ k : Fin d, δ.toFun j₀ ≠ Sum.inl k := fun k hk => by
    rcases lt_trichotomy (g k) j₀ with hlt | heq | hgt
    · exact absurd (δ.mono hlt (hg k) hk) (lt_irrefl _)
    · exact hj₀ k heq
    · exact absurd (δ.mono hgt hk (hg k)) (lt_irrefl _)
  cases hval : δ.toFun j₀ with
  | inl k => exact absurd hval (hnot_inl k)
  | inr ε =>
    refine ⟨⟨fun k => δ.toFun (j₀.succAbove k), fun hk h₁ h₂ =>
      δ.mono (Fin.strictMono_succAbove j₀ hk) h₁ h₂⟩, j₀, ε, ?_, ?_⟩
    · intro k
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (fun h => hj₀ k h)
      exact ⟨y, by dsimp; rw [hy, hg k]⟩
    · ext x
      by_cases hx : x = j₀
      · subst hx; simp [hval]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hx; simp

/-- Finset of target coordinates `j : Fin n.dim` where `φ.toFun j` is an input coordinate. -/
def ezFinset {m n : Cube} (φ : m ⟶ n) : Finset (Fin n.dim) :=
  Finset.univ.filter (fun j => (φ.toFun j).isLeft)

/-- Middle dimension object in the Eilenberg–Zilber factorization of `φ : m ⟶ n`. -/
def ezMid {m n : Cube} (φ : m ⟶ n) : Cube := ⟨(ezFinset φ).card⟩

/-- Degeneracy factor `m ⟶ ezMid φ` in the Eilenberg–Zilber factorization of `φ`. -/
def degenPart {m n : Cube} (φ : m ⟶ n) : m ⟶ ezMid φ where
  toFun k := φ.toFun ((ezFinset φ).orderIsoOfFin rfl k).1
  mono hk h₁ h₂ :=
    φ.mono (((ezFinset φ).orderIsoOfFin rfl).strictMono hk) h₁ h₂

/-- Face factor `ezMid φ ⟶ n` in the Eilenberg–Zilber factorization of `φ`. -/
def facePart {m n : Cube} (φ : m ⟶ n) : ezMid φ ⟶ n where
  toFun j :=
    if hj : j ∈ ezFinset φ then
      Sum.inl (((ezFinset φ).orderIsoOfFin rfl).symm ⟨j, hj⟩)
    else
      match φ.toFun j with
      | Sum.inl _ => Sum.inr false
      | Sum.inr ε => Sum.inr ε
  mono {j₁ j₂ _ _} hj h₁ h₂ := by
    split_ifs at h₁ with hj₁
    · injection h₁ with h₁
      split_ifs at h₂ with hj₂
      · injection h₂ with h₂; subst h₁ h₂
        have hlt : (⟨j₁, hj₁⟩ : ezFinset φ) < ⟨j₂, hj₂⟩ := hj
        exact ((ezFinset φ).orderIsoOfFin rfl).symm.strictMono hlt
      · cases hφ : φ.toFun j₂ <;> simp [hφ] at h₂
    · cases hφ : φ.toFun j₁ <;> simp [hφ] at h₁

/-- `Cube.degenPart φ` is a degeneracy. -/
lemma isDegen_degenPart {m n : Cube} (φ : m ⟶ n) : IsDegen (degenPart φ) := by
  intro k
  have hk := ((ezFinset φ).orderIsoOfFin rfl k).2
  simp only [ezFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  cases h : (degenPart φ).toFun k with
  | inl i => exact ⟨i, rfl⟩
  | inr ε =>
    change (φ.toFun ((ezFinset φ).orderIsoOfFin rfl k).1).isLeft = true at hk
    change φ.toFun ((ezFinset φ).orderIsoOfFin rfl k).1 = Sum.inr ε at h
    simp [h] at hk

/-- `Cube.facePart φ` is a face map. -/
lemma isFace_facePart {m n : Cube} (φ : m ⟶ n) : IsFace (facePart φ) := by
  intro k
  let e := (ezFinset φ).orderIsoOfFin rfl
  refine ⟨(e k).1, ?_⟩
  simp only [facePart]; split_ifs with h
  · exact congrArg Sum.inl (e.symm_apply_apply k)
  · exact absurd (e k).2 h

/-- Eilenberg–Zilber factorization identity `degenPart φ ≫ facePart φ = φ`. -/
@[simp]
lemma degenPart_comp_facePart {m n : Cube} (φ : m ⟶ n) :
    degenPart φ ≫ facePart φ = φ := by
  ext j; simp only [comp_toFun, facePart]
  split_ifs with hj
  · simp only [degenPart]
    exact congrArg (fun x : ezFinset φ => φ.toFun x.1)
      (((ezFinset φ).orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
  · have hnot : ¬ (φ.toFun j).isLeft := by simpa [ezFinset] using hj
    cases hφ : φ.toFun j with
    | inl i => simp [hφ] at hnot
    | inr ε => rfl

/-- Strict uniqueness of the Eilenberg–Zilber factorization `φ = σ ≫ δ` in `Cube`. -/
theorem existsUnique_degen_comp_face {m n : Cube} (φ : m ⟶ n) :
    ∃! p : Σ d : Cube, (m ⟶ d) × (d ⟶ n),
      IsDegen p.2.1 ∧ IsFace p.2.2 ∧ p.2.1 ≫ p.2.2 = φ := by
  classical
  refine ⟨⟨ezMid φ, (degenPart φ, facePart φ)⟩,
    ⟨isDegen_degenPart φ, isFace_facePart φ, degenPart_comp_facePart φ⟩, ?_⟩
  rintro ⟨d, σ, δ⟩ ⟨hσ, hδ, hcomp⟩
  have hmem : ∀ j : Fin n.dim, j ∈ ezFinset φ ↔ (δ.toFun j).isLeft = true := by
    intro j
    simp only [ezFinset, Finset.mem_filter, Finset.mem_univ, true_and, ← hcomp, comp_toFun]
    cases hδj : δ.toFun j with
    | inr ε => simp
    | inl k => obtain ⟨i, hi⟩ := hσ k; change σ.toFun k = Sum.inl i at hi; simp [hi]
  choose g hg using hδ
  have hg_mono := face_preimage_strictMono hg
  have hg_unique : ∀ (j : Fin n.dim) (k : Fin d.dim), δ.toFun j = Sum.inl k → g k = j := by
    intro j k hδj
    rcases lt_trichotomy (g k) j with hlt | heq | hgt
    · exact absurd (δ.mono hlt (hg k) hδj) (lt_irrefl _)
    · exact heq
    · exact absurd (δ.mono hgt hδj (hg k)) (lt_irrefl _)
  let g' : Fin d.dim → ezFinset φ := fun k => ⟨g k, by rw [hmem, hg k]; rfl⟩
  have hg'_mono : StrictMono g' := fun _ _ hk => hg_mono hk
  have hg'_surj : Function.Surjective g' := by
    rintro ⟨j, hj⟩; rw [hmem] at hj
    cases hδj : δ.toFun j with
    | inr ε => simp [hδj] at hj
    | inl k => exact ⟨k, Subtype.ext (hg_unique j k hδj)⟩
  have hd : d = ezMid φ :=
    Cube.ext (by simpa [ezMid] using Fintype.card_of_bijective ⟨hg'_mono.injective, hg'_surj⟩)
  subst hd
  have hδ_eq : δ = facePart φ := by
    have hge := strictMono_surjective_eq hg'_mono ((ezFinset φ).orderIsoOfFin rfl).strictMono
      hg'_surj ((ezFinset φ).orderIsoOfFin rfl).surjective
    ext j
    by_cases hj : j ∈ ezFinset φ
    · have hj' := hj; rw [hmem] at hj'
      cases hδj : δ.toFun j with
      | inr ε => simp [hδj] at hj'
      | inl k =>
        have hgk : g' k = ⟨j, hj⟩ := Subtype.ext (hg_unique j k hδj)
        rw [hge] at hgk
        have hk : k = ((ezFinset φ).orderIsoOfFin rfl).symm ⟨j, hj⟩ := by
          rw [← hgk]; exact (((ezFinset φ).orderIsoOfFin rfl).symm_apply_apply k).symm
        simp [facePart, hj, hk]
    · have hj' := hj; rw [hmem] at hj'
      cases hδj : δ.toFun j with
      | inl k => simp [hδj] at hj'
      | inr ε =>
        have hφj : φ.toFun j = Sum.inr ε := by rw [← hcomp]; simp [hδj]
        simp [facePart, hj, hφj]
  subst hδ_eq
  have hσ_eq : σ = degenPart φ :=
    (isFace_facePart φ).comp_cancel (hcomp.trans (degenPart_comp_facePart φ).symm)
  subst hσ_eq
  rfl

/-- Uniqueness of Eilenberg–Zilber factorization up to canonical dimension equality. -/
theorem eq_of_degen_comp_face {m d n : Cube} {φ : m ⟶ n} {σ : m ⟶ d} {δ : d ⟶ n}
    (hσ : IsDegen σ) (hδ : IsFace δ) (hcomp : σ ≫ δ = φ) :
    ∃ h : d = ezMid φ, σ ≫ eqToHom h = degenPart φ ∧ eqToHom h.symm ≫ δ = facePart φ := by
  have uniq := (existsUnique_degen_comp_face φ).unique
    (y₁ := ⟨d, (σ, δ)⟩) (y₂ := ⟨ezMid φ, (degenPart φ, facePart φ)⟩)
    ⟨hσ, hδ, hcomp⟩ ⟨isDegen_degenPart φ, isFace_facePart φ, degenPart_comp_facePart φ⟩
  have hd : d = ezMid φ := congrArg Sigma.fst uniq
  refine ⟨hd, ?_⟩
  subst d; cases uniq; simp

end Cube

end CategoryTheory
