module

public import PaperLib.AlgebraicTopology.PersistentHomology.FiberedBarcode
public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti

/-!
# Bounded-Domain Interleavings, Squeeze Reductions, and Rank/Betti Erosion

This module formulates two-way (`CategoryTheory.BoundedInterleaving`) and three-way
(`CategoryTheory.BoundedThreeWayInterleaving`) shift-`v` interleavings bounded below a scale cutoff
`a₀ : P` in any category `C`, establishes their functorial calculus, global assembly bounds on
`interleavingDist` and `realInterleavingDist`, pairwise squeeze reductions (on `(-∞, a₀]`, from
`(-∞, a₀ + v]`, and on `(-∞, a₀ - v]` over ordered additive groups), categorical transition
factorizations, and bounded-domain cardinal rank and persistent Betti erosion inequalities.

## Main declarations

- `CategoryTheory.BoundedInterleaving`, `CategoryTheory.BoundedThreeWayInterleaving`: two-way and
  three-way shift-`v` interleavings bounded below a scale cutoff `a₀ : P` in any category `C`.
- `CategoryTheory.BoundedInterleaving.refl`, `CategoryTheory.BoundedInterleaving.symm`,
  `CategoryTheory.BoundedInterleaving.monoCutoff`,
  `CategoryTheory.BoundedInterleaving.whiskerRight`,
  `CategoryTheory.BoundedInterleaving.ofInterleaving`,
  `CategoryTheory.BoundedInterleaving.toInterleaving`: algebraic calculus, restriction, and global
  assembly bounding `interleavingDist` and `realInterleavingDist`.
- `CategoryTheory.BoundedThreeWayInterleaving.whiskerRight`,
  `CategoryTheory.BoundedThreeWayInterleaving.toFirstSecond`,
  `CategoryTheory.BoundedThreeWayInterleaving.toSecondThirdOfAdd`,
  `CategoryTheory.BoundedThreeWayInterleaving.toSecondThirdSub`: functorial postcomposition and
  pairwise squeeze reductions (on `(-∞, a₀]`, from `(-∞, a₀ + v]`, and on `(-∞, a₀ - v]` over
  ordered additive groups).
- `CategoryTheory.BoundedInterleaving.map_eq_comp_of_le`,
  `CategoryTheory.BoundedInterleaving.rankInvariant_le`,
  `CategoryTheory.BoundedInterleaving.rankInvariant_add_two_smul_le`,
  `CategoryTheory.BoundedInterleaving.persistentBetti_add_two_smul_le`: bounded-domain transition
  factorization and persistent rank and Betti erosion inequalities.
-/

@[expose] public section

open scoped NNReal ENNReal
open CategoryTheory PaperLib.CategoryTheory

universe w v u

/-! ### Bounded-domain two-way and three-way interleavings and squeeze reductions -/

namespace CategoryTheory

section BoundedInterleavings

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C]

/-- Bounded-domain `v`-interleaving (`0 ≤ v`) on `(-∞, a₀]` between persistence diagrams
`X Y : Preorder.Diagram P C`. -/
@[ext]
structure BoundedInterleaving (X Y : Preorder.Diagram P C) (a₀ : P) {v : P} (hv : 0 ≤ v) where
  /-- Forward shift morphisms `X(a) ⟶ Y(a + v)` for `a ≤ a₀`. -/
  φ : ∀ a : P, a ≤ a₀ → (X.obj a ⟶ Y.obj (a + v))
  /-- Backward shift morphisms `Y(a) ⟶ X(a + v)` for `a ≤ a₀`. -/
  ψ : ∀ a : P, a ≤ a₀ → (Y.obj a ⟶ X.obj (a + v))
  /-- Naturality of `φ` for `a ≤ b ≤ a₀`. -/
  naturality_φ : ∀ {a b : P} (hab : a ≤ b) (hb : b ≤ a₀),
    X.map (homOfLE hab) ≫ φ b hb =
      φ a (hab.trans hb) ≫ Y.map (homOfLE (add_le_add_left hab v))
  /-- Naturality of `ψ` for `a ≤ b ≤ a₀`. -/
  naturality_ψ : ∀ {a b : P} (hab : a ≤ b) (hb : b ≤ a₀),
    Y.map (homOfLE hab) ≫ ψ b hb =
      ψ a (hab.trans hb) ≫ X.map (homOfLE (add_le_add_left hab v))
  /-- Left triangle identity `φ_a ≫ ψ_{a + v} = X(a ≤ a + (v + v))` when `a + v ≤ a₀`. -/
  φ_ψ : ∀ {a : P} (hav : a + v ≤ a₀),
    φ a ((le_add_of_nonneg_right hv).trans hav) ≫ ψ (a + v) hav =
      X.map (homOfLE ((le_add_of_nonneg_right (add_nonneg hv hv)).trans (add_assoc a v v).symm.le))
  /-- Right triangle identity `ψ_a ≫ φ_{a + v} = Y(a ≤ a + (v + v))` when `a + v ≤ a₀`. -/
  ψ_φ : ∀ {a : P} (hav : a + v ≤ a₀),
    ψ a ((le_add_of_nonneg_right hv).trans hav) ≫ φ (a + v) hav =
      Y.map (homOfLE ((le_add_of_nonneg_right (add_nonneg hv hv)).trans (add_assoc a v v).symm.le))

attribute [reassoc] BoundedInterleaving.naturality_φ BoundedInterleaving.naturality_ψ
  BoundedInterleaving.φ_ψ BoundedInterleaving.ψ_φ

/-- Bounded-domain three-way `v`-interleaving (`0 ≤ v`) on `(-∞, a₀]` between persistence diagrams
`X Y Z : Preorder.Diagram P C`. -/
@[ext]
structure BoundedThreeWayInterleaving (X Y Z : Preorder.Diagram P C) (a₀ : P)
    {v : P} (hv : 0 ≤ v) where
  /-- First stage morphism `X(a) ⟶ Y(a)` for `a ≤ a₀`. -/
  f : ∀ a : P, a ≤ a₀ → (X.obj a ⟶ Y.obj a)
  /-- Second stage morphism `Y(a) ⟶ Z(a)` for `a ≤ a₀`. -/
  g : ∀ a : P, a ≤ a₀ → (Y.obj a ⟶ Z.obj a)
  /-- Third stage shift morphism `Z(a) ⟶ X(a + v)` for `a ≤ a₀`. -/
  h : ∀ a : P, a ≤ a₀ → (Z.obj a ⟶ X.obj (a + v))
  /-- Naturality of `f` for `a ≤ b ≤ a₀`. -/
  naturality_f : ∀ {a b : P} (hab : a ≤ b) (hb : b ≤ a₀),
    X.map (homOfLE hab) ≫ f b hb = f a (hab.trans hb) ≫ Y.map (homOfLE hab)
  /-- Naturality of `g` for `a ≤ b ≤ a₀`. -/
  naturality_g : ∀ {a b : P} (hab : a ≤ b) (hb : b ≤ a₀),
    Y.map (homOfLE hab) ≫ g b hb = g a (hab.trans hb) ≫ Z.map (homOfLE hab)
  /-- Naturality of `h` for `a ≤ b ≤ a₀`. -/
  naturality_h : ∀ {a b : P} (hab : a ≤ b) (hb : b ≤ a₀),
    Z.map (homOfLE hab) ≫ h b hb =
      h a (hab.trans hb) ≫ X.map (homOfLE (add_le_add_left hab v))
  /-- First cyclic identity `f_a ≫ g_a ≫ h_a = X(a ≤ a + v)` for `a ≤ a₀`. -/
  f_g_h : ∀ {a : P} (ha : a ≤ a₀),
    f a ha ≫ g a ha ≫ h a ha = X.map (homOfLE (le_add_of_nonneg_right hv))
  /-- Second cyclic identity `g_a ≫ h_a ≫ f_{a + v} = Y(a ≤ a + v)` when `a + v ≤ a₀`. -/
  g_h_f : ∀ {a : P} (hav : a + v ≤ a₀),
    g a ((le_add_of_nonneg_right hv).trans hav) ≫
      h a ((le_add_of_nonneg_right hv).trans hav) ≫ f (a + v) hav =
      Y.map (homOfLE (le_add_of_nonneg_right hv))
  /-- Third cyclic identity `h_a ≫ f_{a + v} ≫ g_{a + v} = Z(a ≤ a + v)` when `a + v ≤ a₀`. -/
  h_f_g : ∀ {a : P} (hav : a + v ≤ a₀),
    h a ((le_add_of_nonneg_right hv).trans hav) ≫ f (a + v) hav ≫ g (a + v) hav =
      Z.map (homOfLE (le_add_of_nonneg_right hv))

attribute [reassoc] BoundedThreeWayInterleaving.naturality_f
  BoundedThreeWayInterleaving.naturality_g BoundedThreeWayInterleaving.naturality_h

/-- Reflexive bounded `0`-interleaving of `X` with itself on `(-∞, a₀]`. -/
def BoundedInterleaving.refl (X : Preorder.Diagram P C) (a₀ : P) :
    BoundedInterleaving X X a₀ (le_refl (0 : P)) where
  φ a _ := X.map (homOfLE (add_zero a).symm.le)
  ψ a _ := X.map (homOfLE (add_zero a).symm.le)
  naturality_φ _ _ := by simp only [← X.map_comp, homOfLE_comp]
  naturality_ψ _ _ := by simp only [← X.map_comp, homOfLE_comp]
  φ_ψ _ := by simp only [← X.map_comp, homOfLE_comp]
  ψ_φ _ := by simp only [← X.map_comp, homOfLE_comp]

/-- Forward component of `CategoryTheory.BoundedInterleaving.refl`. -/
@[simp, grind =] lemma BoundedInterleaving.refl_φ (X : Preorder.Diagram P C) (a₀ a : P)
    (ha : a ≤ a₀) :
    (BoundedInterleaving.refl X a₀).φ a ha = X.map (homOfLE (add_zero a).symm.le) := rfl

/-- Backward component of `CategoryTheory.BoundedInterleaving.refl`. -/
@[simp, grind =] lemma BoundedInterleaving.refl_ψ (X : Preorder.Diagram P C) (a₀ a : P)
    (ha : a ≤ a₀) :
    (BoundedInterleaving.refl X a₀).ψ a ha = X.map (homOfLE (add_zero a).symm.le) := rfl

/-- Symmetry of bounded `v`-interleavings on `(-∞, a₀]`. -/
def BoundedInterleaving.symm {X Y : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (d : BoundedInterleaving X Y a₀ hv) : BoundedInterleaving Y X a₀ hv where
  φ := d.ψ
  ψ := d.φ
  naturality_φ := d.naturality_ψ
  naturality_ψ := d.naturality_φ
  φ_ψ := d.ψ_φ
  ψ_φ := d.φ_ψ

/-- Forward component of `CategoryTheory.BoundedInterleaving.symm`. -/
@[simp, grind =] lemma BoundedInterleaving.symm_φ {X Y : Preorder.Diagram P C} {a₀ v : P}
    {hv : 0 ≤ v} (d : BoundedInterleaving X Y a₀ hv) (a : P) (ha : a ≤ a₀) :
    d.symm.φ a ha = d.ψ a ha := rfl

/-- Backward component of `CategoryTheory.BoundedInterleaving.symm`. -/
@[simp, grind =] lemma BoundedInterleaving.symm_ψ {X Y : Preorder.Diagram P C} {a₀ v : P}
    {hv : 0 ≤ v} (d : BoundedInterleaving X Y a₀ hv) (a : P) (ha : a ≤ a₀) :
    d.symm.ψ a ha = d.φ a ha := rfl

/-- Restricting the scale cutoff of a bounded `v`-interleaving from `a₀` to `a₀' ≤ a₀`. -/
def BoundedInterleaving.monoCutoff {X Y : Preorder.Diagram P C} {a₀' a₀ v : P} {hv : 0 ≤ v}
    (ha : a₀' ≤ a₀) (d : BoundedInterleaving X Y a₀ hv) : BoundedInterleaving X Y a₀' hv where
  φ a h := d.φ a (h.trans ha)
  ψ a h := d.ψ a (h.trans ha)
  naturality_φ hab hb := d.naturality_φ hab (hb.trans ha)
  naturality_ψ hab hb := d.naturality_ψ hab (hb.trans ha)
  φ_ψ hav := d.φ_ψ (hav.trans ha)
  ψ_φ hav := d.ψ_φ (hav.trans ha)

/-- Forward component of `CategoryTheory.BoundedInterleaving.monoCutoff`. -/
@[simp, grind =] lemma BoundedInterleaving.monoCutoff_φ {X Y : Preorder.Diagram P C}
    {a₀' a₀ v : P} {hv : 0 ≤ v} (ha : a₀' ≤ a₀) (d : BoundedInterleaving X Y a₀ hv)
    (a : P) (h : a ≤ a₀') :
    (d.monoCutoff ha).φ a h = d.φ a (h.trans ha) := rfl

/-- Backward component of `CategoryTheory.BoundedInterleaving.monoCutoff`. -/
@[simp, grind =] lemma BoundedInterleaving.monoCutoff_ψ {X Y : Preorder.Diagram P C}
    {a₀' a₀ v : P} {hv : 0 ≤ v} (ha : a₀' ≤ a₀) (d : BoundedInterleaving X Y a₀ hv)
    (a : P) (h : a ≤ a₀') :
    (d.monoCutoff ha).ψ a h = d.ψ a (h.trans ha) := rfl

/-- Right whiskering of a bounded `v`-interleaving along any functor `L : C ⥤ D`. -/
def BoundedInterleaving.whiskerRight {D : Type*} [Category* D] {X Y : Preorder.Diagram P C}
    {a₀ v : P} {hv : 0 ≤ v} (d : BoundedInterleaving X Y a₀ hv) (L : C ⥤ D) :
    BoundedInterleaving (X ⋙ L) (Y ⋙ L) a₀ hv where
  φ a ha := L.map (d.φ a ha)
  ψ a ha := L.map (d.ψ a ha)
  naturality_φ hab hb := by simp only [Functor.comp_map, ← L.map_comp, d.naturality_φ hab hb]
  naturality_ψ hab hb := by simp only [Functor.comp_map, ← L.map_comp, d.naturality_ψ hab hb]
  φ_ψ hav := by simp only [Functor.comp_map, ← L.map_comp, d.φ_ψ hav]
  ψ_φ hav := by simp only [Functor.comp_map, ← L.map_comp, d.ψ_φ hav]

/-- Forward component of `CategoryTheory.BoundedInterleaving.whiskerRight`. -/
@[simp, grind =] lemma BoundedInterleaving.whiskerRight_φ {D : Type*} [Category* D]
    {X Y : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v} (d : BoundedInterleaving X Y a₀ hv)
    (L : C ⥤ D) (a : P) (ha : a ≤ a₀) :
    (d.whiskerRight L).φ a ha = L.map (d.φ a ha) := rfl

/-- Backward component of `CategoryTheory.BoundedInterleaving.whiskerRight`. -/
@[simp, grind =] lemma BoundedInterleaving.whiskerRight_ψ {D : Type*} [Category* D]
    {X Y : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v} (d : BoundedInterleaving X Y a₀ hv)
    (L : C ⥤ D) (a : P) (ha : a ≤ a₀) :
    (d.whiskerRight L).ψ a ha = L.map (d.ψ a ha) := rfl

/-- Restriction of a global `v`-interleaving `I : Interleaving X Y hv` to `(-∞, a₀]`. -/
def BoundedInterleaving.ofInterleaving {X Y : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving X Y hv) (a₀ : P) : BoundedInterleaving X Y a₀ hv where
  φ a _ := I.φ a
  ψ a _ := I.ψ a
  naturality_φ hab _ := I.naturality_φ hab
  naturality_ψ hab _ := I.naturality_ψ hab
  φ_ψ {a} _ := (I.φ_ψ a).trans (congrArg X.map (Subsingleton.elim _ _))
  ψ_φ {a} _ := (I.ψ_φ a).trans (congrArg Y.map (Subsingleton.elim _ _))

/-- Forward component of `CategoryTheory.BoundedInterleaving.ofInterleaving`. -/
@[simp, grind =] lemma BoundedInterleaving.ofInterleaving_φ {X Y : Preorder.Diagram P C} {v : P}
    {hv : 0 ≤ v} (I : Interleaving X Y hv) (a₀ a : P) (ha : a ≤ a₀) :
    (BoundedInterleaving.ofInterleaving I a₀).φ a ha = I.φ a := rfl

/-- Backward component of `CategoryTheory.BoundedInterleaving.ofInterleaving`. -/
@[simp, grind =] lemma BoundedInterleaving.ofInterleaving_ψ {X Y : Preorder.Diagram P C} {v : P}
    {hv : 0 ≤ v} (I : Interleaving X Y hv) (a₀ a : P) (ha : a ≤ a₀) :
    (BoundedInterleaving.ofInterleaving I a₀).ψ a ha = I.ψ a := rfl

/-- Global assembly: a coherent family of bounded `v`-interleavings across all cutoffs `a₀ : P`
assembles into a global `Interleaving X Y hv`. -/
def BoundedInterleaving.toInterleaving {X Y : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (d : ∀ a₀ : P, BoundedInterleaving X Y a₀ hv)
    (hφ : ∀ {a a₀ b₀ : P} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).φ a ha = (d b₀).φ a hb)
    (hψ : ∀ {a a₀ b₀ : P} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).ψ a ha = (d b₀).ψ a hb) :
    Interleaving X Y hv where
  φ a := (d a).φ a le_rfl
  ψ a := (d a).ψ a le_rfl
  naturality_φ {_ b} hab := by rw [hφ le_rfl hab]; exact (d b).naturality_φ hab le_rfl
  naturality_ψ {_ b} hab := by rw [hψ le_rfl hab]; exact (d b).naturality_ψ hab le_rfl
  φ_ψ a := by
    rw [hφ le_rfl (le_add_of_nonneg_right hv)]
    exact ((d (a + v)).φ_ψ le_rfl).trans (congrArg X.map (Subsingleton.elim _ _))
  ψ_φ a := by
    rw [hψ le_rfl (le_add_of_nonneg_right hv)]
    exact ((d (a + v)).ψ_φ le_rfl).trans (congrArg Y.map (Subsingleton.elim _ _))

/-- Forward component of `CategoryTheory.BoundedInterleaving.toInterleaving` at `a`. -/
@[simp, grind =] lemma BoundedInterleaving.toInterleaving_φ {X Y : Preorder.Diagram P C} {v : P}
    {hv : 0 ≤ v} (d : ∀ a₀ : P, BoundedInterleaving X Y a₀ hv)
    (hφ : ∀ {a a₀ b₀ : P} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).φ a ha = (d b₀).φ a hb)
    (hψ : ∀ {a a₀ b₀ : P} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).ψ a ha = (d b₀).ψ a hb) (a : P) :
    (BoundedInterleaving.toInterleaving d hφ hψ).φ a = (d a).φ a le_rfl := rfl

/-- Backward component of `CategoryTheory.BoundedInterleaving.toInterleaving` at `a`. -/
@[simp, grind =] lemma BoundedInterleaving.toInterleaving_ψ {X Y : Preorder.Diagram P C} {v : P}
    {hv : 0 ≤ v} (d : ∀ a₀ : P, BoundedInterleaving X Y a₀ hv)
    (hφ : ∀ {a a₀ b₀ : P} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).φ a ha = (d b₀).φ a hb)
    (hψ : ∀ {a a₀ b₀ : P} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).ψ a ha = (d b₀).ψ a hb) (a : P) :
    (BoundedInterleaving.toInterleaving d hφ hψ).ψ a = (d a).ψ a le_rfl := rfl

/-- A coherent family of bounded `σ δ`-interleavings across all cutoffs `a₀ : P` bounds
`interleavingDist σ hσ X Y ≤ δ`. -/
theorem interleavingDist_le_of_boundedInterleaving_family {σ : ℝ≥0 →+ P} {hσ : Monotone σ}
    {X Y : Preorder.Diagram P C} {δ : ℝ≥0}
    (d : ∀ a₀ : P, BoundedInterleaving X Y a₀ (monotone_shift_nonneg hσ δ))
    (hφ : ∀ {a a₀ b₀ : P} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).φ a ha = (d b₀).φ a hb)
    (hψ : ∀ {a a₀ b₀ : P} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).ψ a ha = (d b₀).ψ a hb) :
    interleavingDist σ hσ X Y ≤ (δ : ℝ≥0∞) :=
  interleavingDist_le_of_interleaving (BoundedInterleaving.toInterleaving d hφ hψ)

/-- A coherent family of bounded `ε`-interleavings across all real cutoffs `a₀ : ℝ` (`0 ≤ ε`)
bounds `realInterleavingDist X Y ≤ ENNReal.ofReal ε`. -/
theorem realInterleavingDist_le_of_boundedInterleaving_family {X Y : ℝ ⥤ C} {ε : ℝ} (hε : 0 ≤ ε)
    (d : ∀ a₀ : ℝ, BoundedInterleaving X Y a₀ hε)
    (hφ : ∀ {a a₀ b₀ : ℝ} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).φ a ha = (d b₀).φ a hb)
    (hψ : ∀ {a a₀ b₀ : ℝ} (ha : a ≤ a₀) (hb : a ≤ b₀), (d a₀).ψ a ha = (d b₀).ψ a hb) :
    realInterleavingDist X Y ≤ ENNReal.ofReal ε := by
  rw [realInterleavingDist_def, ENNReal.ofReal_eq_coe_nnreal hε]
  exact interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay)
    (δ := ⟨ε, hε⟩) (BoundedInterleaving.toInterleaving d hφ hψ)

/-- Right whiskering of a bounded three-way `v`-interleaving along any functor `L : C ⥤ D`. -/
def BoundedThreeWayInterleaving.whiskerRight {D : Type*} [Category* D]
    {X Y Z : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z a₀ hv) (L : C ⥤ D) :
    BoundedThreeWayInterleaving (X ⋙ L) (Y ⋙ L) (Z ⋙ L) a₀ hv where
  f a ha := L.map (S.f a ha)
  g a ha := L.map (S.g a ha)
  h a ha := L.map (S.h a ha)
  naturality_f hab hb := by simp only [Functor.comp_map, ← L.map_comp, S.naturality_f hab hb]
  naturality_g hab hb := by simp only [Functor.comp_map, ← L.map_comp, S.naturality_g hab hb]
  naturality_h hab hb := by simp only [Functor.comp_map, ← L.map_comp, S.naturality_h hab hb]
  f_g_h ha := by simp only [Functor.comp_map, ← L.map_comp, S.f_g_h ha]
  g_h_f hav := by simp only [Functor.comp_map, ← L.map_comp, S.g_h_f hav]
  h_f_g hav := by simp only [Functor.comp_map, ← L.map_comp, S.h_f_g hav]

/-- First stage component of `CategoryTheory.BoundedThreeWayInterleaving.whiskerRight`. -/
@[simp, grind =] lemma BoundedThreeWayInterleaving.whiskerRight_f {D : Type*} [Category* D]
    {X Y Z : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z a₀ hv) (L : C ⥤ D) (a : P) (ha : a ≤ a₀) :
    (S.whiskerRight L).f a ha = L.map (S.f a ha) := rfl

/-- Second stage component of `CategoryTheory.BoundedThreeWayInterleaving.whiskerRight`. -/
@[simp, grind =] lemma BoundedThreeWayInterleaving.whiskerRight_g {D : Type*} [Category* D]
    {X Y Z : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z a₀ hv) (L : C ⥤ D) (a : P) (ha : a ≤ a₀) :
    (S.whiskerRight L).g a ha = L.map (S.g a ha) := rfl

/-- Third stage component of `CategoryTheory.BoundedThreeWayInterleaving.whiskerRight`. -/
@[simp, grind =] lemma BoundedThreeWayInterleaving.whiskerRight_h {D : Type*} [Category* D]
    {X Y Z : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z a₀ hv) (L : C ⥤ D) (a : P) (ha : a ≤ a₀) :
    (S.whiskerRight L).h a ha = L.map (S.h a ha) := rfl

/-- Pairwise first-second squeeze reduction on `(-∞, a₀]` with `φ_a = f_a ≫ Y(a ≤ a + v)` and
`ψ_a = g_a ≫ h_a`. -/
def BoundedThreeWayInterleaving.toFirstSecond {X Y Z : Preorder.Diagram P C} {a₀ v : P}
    {hv : 0 ≤ v} (S : BoundedThreeWayInterleaving X Y Z a₀ hv) :
    BoundedInterleaving X Y a₀ hv where
  φ a ha := S.f a ha ≫ Y.map (homOfLE (le_add_of_nonneg_right hv))
  ψ a ha := S.g a ha ≫ S.h a ha
  naturality_φ hab hb := by
    rw [← Category.assoc, S.naturality_f hab hb, Category.assoc, Category.assoc,
      ← Y.map_comp, ← Y.map_comp, homOfLE_comp, homOfLE_comp]
  naturality_ψ hab hb := by
    rw [← Category.assoc, S.naturality_g hab hb, Category.assoc, S.naturality_h hab hb,
      Category.assoc]
  φ_ψ {a} hav := by
    have ha : a ≤ a₀ := (le_add_of_nonneg_right hv).trans hav
    have hle : a ≤ a + v := le_add_of_nonneg_right hv
    rw [Category.assoc, ← Category.assoc (Y.map _), S.naturality_g hle hav,
      Category.assoc (S.g a ha), S.naturality_h hle hav, ← Category.assoc (S.g a ha),
      ← Category.assoc (S.f a ha), S.f_g_h ha, ← X.map_comp, homOfLE_comp]
  ψ_φ {_} hav := by
    simp_rw [Category.assoc]
    rw [reassoc_of% (S.g_h_f hav), ← Y.map_comp, homOfLE_comp]

/-- Forward component of `CategoryTheory.BoundedThreeWayInterleaving.toFirstSecond`. -/
@[simp, grind =] lemma BoundedThreeWayInterleaving.toFirstSecond_φ
    {X Y Z : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z a₀ hv) (a : P) (ha : a ≤ a₀) :
    S.toFirstSecond.φ a ha = S.f a ha ≫ Y.map (homOfLE (le_add_of_nonneg_right hv)) := rfl

/-- Backward component of `CategoryTheory.BoundedThreeWayInterleaving.toFirstSecond`. -/
@[simp, grind =] lemma BoundedThreeWayInterleaving.toFirstSecond_ψ
    {X Y Z : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z a₀ hv) (a : P) (ha : a ≤ a₀) :
    S.toFirstSecond.ψ a ha = S.g a ha ≫ S.h a ha := rfl

/-- Pairwise second-third squeeze reduction from `(-∞, a₀ + v]` to `(-∞, a₀]` with
`φ'_a = g_a ≫ Z(a ≤ a + v)` and `ψ'_a = h_a ≫ f_{a + v}`. -/
def BoundedThreeWayInterleaving.toSecondThirdOfAdd {X Y Z : Preorder.Diagram P C} {a₀ v : P}
    {hv : 0 ≤ v} (S : BoundedThreeWayInterleaving X Y Z (a₀ + v) hv) :
    BoundedInterleaving Y Z a₀ hv where
  φ a ha :=
    S.g a (ha.trans (le_add_of_nonneg_right hv)) ≫ Z.map (homOfLE (le_add_of_nonneg_right hv))
  ψ a ha :=
    S.h a (ha.trans (le_add_of_nonneg_right hv)) ≫ S.f (a + v) (add_le_add_left ha v)
  naturality_φ hab hb := by
    rw [← Category.assoc, S.naturality_g hab (hb.trans (le_add_of_nonneg_right hv)),
      Category.assoc, Category.assoc, ← Z.map_comp, ← Z.map_comp, homOfLE_comp, homOfLE_comp]
  naturality_ψ hab hb := by
    rw [← Category.assoc, S.naturality_h hab (hb.trans (le_add_of_nonneg_right hv)),
      Category.assoc, S.naturality_f (add_le_add_left hab v) (add_le_add_left hb v),
      Category.assoc]
  φ_ψ {a} hav := by
    have hav' : a + v ≤ a₀ + v := hav.trans (le_add_of_nonneg_right hv)
    have h2v : a + v + v ≤ a₀ + v := add_le_add_left hav v
    have hle : a ≤ a + v := le_add_of_nonneg_right hv
    rw [Category.assoc, ← Category.assoc (Z.map _), S.naturality_h hle hav',
      Category.assoc (S.h a _), S.naturality_f (add_le_add_left hle v) h2v,
      ← Category.assoc (S.h a _), ← Category.assoc (S.g a _), S.g_h_f hav',
      ← Y.map_comp, homOfLE_comp]
  ψ_φ {a} hav := by
    have hav' : a + v ≤ a₀ + v := hav.trans (le_add_of_nonneg_right hv)
    simp_rw [Category.assoc]
    rw [reassoc_of% (S.h_f_g hav'), ← Z.map_comp, homOfLE_comp]

/-- Forward component of `CategoryTheory.BoundedThreeWayInterleaving.toSecondThirdOfAdd`. -/
@[simp, grind =] lemma BoundedThreeWayInterleaving.toSecondThirdOfAdd_φ
    {X Y Z : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z (a₀ + v) hv) (a : P) (ha : a ≤ a₀) :
    S.toSecondThirdOfAdd.φ a ha =
      S.g a (ha.trans (le_add_of_nonneg_right hv)) ≫
        Z.map (homOfLE (le_add_of_nonneg_right hv)) := rfl

/-- Backward component of `CategoryTheory.BoundedThreeWayInterleaving.toSecondThirdOfAdd`. -/
@[simp, grind =] lemma BoundedThreeWayInterleaving.toSecondThirdOfAdd_ψ
    {X Y Z : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z (a₀ + v) hv) (a : P) (ha : a ≤ a₀) :
    S.toSecondThirdOfAdd.ψ a ha =
      S.h a (ha.trans (le_add_of_nonneg_right hv)) ≫ S.f (a + v) (add_le_add_left ha v) := rfl

end BoundedInterleavings

section OrderedAddGroupSqueeze

variable {G : Type*} [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]
variable {C : Type*} [Category* C]

/-- Over an ordered additive group `G`, any bounded three-way `v`-interleaving on `(-∞, a₀]`
induces a bounded two-way `v`-interleaving between `Y` and `Z` on `(-∞, a₀ - v]`. -/
def BoundedThreeWayInterleaving.toSecondThirdSub {X Y Z : Preorder.Diagram G C} {a₀ v : G}
    {hv : 0 ≤ v} (S : BoundedThreeWayInterleaving X Y Z a₀ hv) :
    BoundedInterleaving Y Z (a₀ - v) hv :=
  BoundedThreeWayInterleaving.toSecondThirdOfAdd
    { f := fun a ha ↦ S.f a (ha.trans (sub_add_cancel a₀ v).le)
      g := fun a ha ↦ S.g a (ha.trans (sub_add_cancel a₀ v).le)
      h := fun a ha ↦ S.h a (ha.trans (sub_add_cancel a₀ v).le)
      naturality_f := fun hab hb ↦ S.naturality_f hab (hb.trans (sub_add_cancel a₀ v).le)
      naturality_g := fun hab hb ↦ S.naturality_g hab (hb.trans (sub_add_cancel a₀ v).le)
      naturality_h := fun hab hb ↦ S.naturality_h hab (hb.trans (sub_add_cancel a₀ v).le)
      f_g_h := fun ha ↦ S.f_g_h (ha.trans (sub_add_cancel a₀ v).le)
      g_h_f := fun hav ↦ S.g_h_f (hav.trans (sub_add_cancel a₀ v).le)
      h_f_g := fun hav ↦ S.h_f_g (hav.trans (sub_add_cancel a₀ v).le) }

/-- Forward component of `CategoryTheory.BoundedThreeWayInterleaving.toSecondThirdSub`. -/
@[simp, grind =] lemma BoundedThreeWayInterleaving.toSecondThirdSub_φ
    {X Y Z : Preorder.Diagram G C} {a₀ v : G} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z a₀ hv) (a : G) (ha : a ≤ a₀ - v) :
    S.toSecondThirdSub.φ a ha =
      S.g a ((ha.trans (le_add_of_nonneg_right hv)).trans (sub_add_cancel a₀ v).le) ≫
        Z.map (homOfLE (le_add_of_nonneg_right hv)) := rfl

/-- Backward component of `CategoryTheory.BoundedThreeWayInterleaving.toSecondThirdSub`. -/
@[simp, grind =] lemma BoundedThreeWayInterleaving.toSecondThirdSub_ψ
    {X Y Z : Preorder.Diagram G C} {a₀ v : G} {hv : 0 ≤ v}
    (S : BoundedThreeWayInterleaving X Y Z a₀ hv) (a : G) (ha : a ≤ a₀ - v) :
    S.toSecondThirdSub.ψ a ha =
      S.h a ((ha.trans (le_add_of_nonneg_right hv)).trans (sub_add_cancel a₀ v).le) ≫
        S.f (a + v) ((add_le_add_left ha v).trans (sub_add_cancel a₀ v).le) := rfl

/-- Shifted second cyclic identity at `a - v` over an ordered additive group `G` for `a ≤ a₀`. -/
theorem BoundedThreeWayInterleaving.g_h_f_sub {X Y Z : Preorder.Diagram G C} {a₀ v : G}
    {hv : 0 ≤ v} (S : BoundedThreeWayInterleaving X Y Z a₀ hv) {a : G} (ha : a ≤ a₀) :
    (S.g (a - v) ((sub_le_self a hv).trans ha) ≫
        S.h (a - v) ((sub_le_self a hv).trans ha) ≫
          S.f (a - v + v) ((sub_add_cancel a v).le.trans ha)) ≫
      Y.map (homOfLE (sub_add_cancel a v).le) =
      Y.map (homOfLE (sub_le_self a hv)) := by
  rw [S.g_h_f ((sub_add_cancel a v).le.trans ha), ← Y.map_comp, homOfLE_comp]

/-- Shifted third cyclic identity at `a - v` over an ordered additive group `G` for `a ≤ a₀`. -/
theorem BoundedThreeWayInterleaving.h_f_g_sub {X Y Z : Preorder.Diagram G C} {a₀ v : G}
    {hv : 0 ≤ v} (S : BoundedThreeWayInterleaving X Y Z a₀ hv) {a : G} (ha : a ≤ a₀) :
    (S.h (a - v) ((sub_le_self a hv).trans ha) ≫
        S.f (a - v + v) ((sub_add_cancel a v).le.trans ha) ≫
          S.g (a - v + v) ((sub_add_cancel a v).le.trans ha)) ≫
      Z.map (homOfLE (sub_add_cancel a v).le) =
      Z.map (homOfLE (sub_le_self a hv)) := by
  rw [S.h_f_g ((sub_add_cancel a v).le.trans ha), ← Z.map_comp, homOfLE_comp]

end OrderedAddGroupSqueeze

/-! ### Bounded-domain persistent rank and Betti erosion -/

section BoundedRankErosion

variable {P : Type v} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]

/-- Categorical transition factorization under a bounded `v`-interleaving on `(-∞, a₀]` when
`p + v ≤ r`, `r ≤ s`, `s + v ≤ q`, and `s + v ≤ a₀`. -/
theorem BoundedInterleaving.map_eq_comp_of_le {C : Type*} [Category* C]
    {X Y : Preorder.Diagram P C} {a₀ v : P} {hv : 0 ≤ v}
    (d : BoundedInterleaving X Y a₀ hv) {p r s q : P}
    (hpr : p + v ≤ r) (hrs : r ≤ s) (hsq : s + v ≤ q) (hs : s ≤ a₀) :
    X.map (homOfLE ((le_add_of_nonneg_right hv).trans
      (hpr.trans (hrs.trans ((le_add_of_nonneg_right hv).trans hsq))))) =
      (d.φ p ((le_add_of_nonneg_right hv).trans (hpr.trans (hrs.trans hs))) ≫
          Y.map (homOfLE hpr)) ≫
        Y.map (homOfLE hrs) ≫
          (d.ψ s hs ≫ X.map (homOfLE hsq)) := by
  have hpvs : p + v ≤ s := hpr.trans hrs
  have hpv_le : p + v ≤ a₀ := hpvs.trans hs
  have h1 :
      homOfLE ((le_add_of_nonneg_right hv).trans
        (hpr.trans (hrs.trans ((le_add_of_nonneg_right hv).trans hsq)))) =
        homOfLE ((le_add_of_nonneg_right (add_nonneg hv hv)).trans (add_assoc p v v).symm.le) ≫
          homOfLE (add_le_add_left hpvs v) ≫ homOfLE hsq :=
    Subsingleton.elim _ _
  rw [h1, X.map_comp, X.map_comp, ← d.φ_ψ hpv_le, Category.assoc,
    ← Category.assoc (d.ψ (p + v) hpv_le), ← d.naturality_ψ hpvs hs,
    ← Subsingleton.elim (homOfLE hpr ≫ homOfLE hrs) (homOfLE hpvs), Y.map_comp]
  simp only [Category.assoc]

/-- Bounded-domain cardinal rank erosion over any ring `R` when `p + v ≤ r ≤ s`, `s + v ≤ q`, and
`s ≤ a₀`. -/
theorem BoundedInterleaving.rankInvariant_le {R : Type u} [Ring R]
    {M₁ M₂ : P ⥤ ModuleCat.{u} R} {a₀ v : P} {hv : 0 ≤ v}
    (d : BoundedInterleaving M₁ M₂ a₀ hv) {p r s q : P}
    (hpr : p + v ≤ r) (hrs : r ≤ s) (hsq : s + v ≤ q) (hs : s ≤ a₀) :
    rankInvariant M₁ ((le_add_of_nonneg_right hv).trans
      (hpr.trans (hrs.trans ((le_add_of_nonneg_right hv).trans hsq)))) ≤
      rankInvariant M₂ hrs := by
  rw [rankInvariant_def, rankInvariant_def, d.map_eq_comp_of_le hpr hrs hsq hs,
    ModuleCat.hom_comp, ModuleCat.hom_comp]
  set α := (d.φ p _ ≫ M₂.map (homOfLE hpr)).hom
  set g := (M₂.map (homOfLE hrs)).hom
  set β := (d.ψ s _ ≫ M₁.map (homOfLE hsq)).hom
  have hsub : LinearMap.range (g.comp α) ≤ LinearMap.range g := by
    rintro _ ⟨x, rfl⟩; exact ⟨α x, rfl⟩
  calc
    Module.rank R (LinearMap.range (β.comp (g.comp α)))
      = Module.rank R ((LinearMap.range (g.comp α)).map β) := by rw [LinearMap.range_comp]
    _ ≤ Module.rank R (LinearMap.range (g.comp α)) := rank_map_le β _
    _ ≤ Module.rank R (LinearMap.range g) := Submodule.rank_mono hsub

/-- Two-shift bounded-domain cardinal rank erosion over any ring `R`: for `a ≤ b` and
`b + v ≤ a₀`, `rk_{M₁}(a, b + (v + v)) ≤ rk_{M₂}(a + v, b + v)`. -/
theorem BoundedInterleaving.rankInvariant_add_two_smul_le {R : Type u} [Ring R]
    {M₁ M₂ : P ⥤ ModuleCat.{u} R} {a₀ v : P} {hv : 0 ≤ v}
    (d : BoundedInterleaving M₁ M₂ a₀ hv) {a b : P} (hab : a ≤ b) (hbv : b + v ≤ a₀) :
    rankInvariant M₁ (hab.trans (le_add_of_nonneg_right (add_nonneg hv hv))) ≤
      rankInvariant M₂ (add_le_add_left hab v) :=
  d.rankInvariant_le (le_refl (a + v)) (add_le_add_left hab v) (add_assoc b v v).le hbv

/-- Bounded-domain persistent Betti erosion over a division ring `D`: for `a ≤ b`, `b + v ≤ a₀`,
and `M₂(b + v)` finite-dimensional, `β^{a, b + (v + v)}(M₁) ≤ β^{a + v, b + v}(M₂)`. -/
theorem BoundedInterleaving.persistentBetti_add_two_smul_le {D : Type u} [DivisionRing D]
    {M₁ M₂ : P ⥤ ModuleCat.{w} D} {a₀ v : P} {hv : 0 ≤ v}
    (d : BoundedInterleaving M₁ M₂ a₀ hv) {a b : P} (hab : a ≤ b) (hbv : b + v ≤ a₀)
    [FiniteDimensional D (M₂.obj (b + v))] :
    persistentBetti M₁ (hab.trans (le_add_of_nonneg_right (add_nonneg hv hv))) ≤
      persistentBetti M₂ (add_le_add_left hab v) := by
  rw [persistentBetti_def, persistentBetti_def, persistentSubmodule_def, persistentSubmodule_def]
  have hfac :=
    d.map_eq_comp_of_le (le_refl (a + v)) (add_le_add_left hab v) (add_assoc b v v).le hbv
  have hmor :
      homOfLE (hab.trans (le_add_of_nonneg_right (add_nonneg hv hv))) =
        homOfLE ((le_add_of_nonneg_right hv).trans
          ((le_refl (a + v)).trans ((add_le_add_left hab v).trans
            ((le_add_of_nonneg_right hv).trans (add_assoc b v v).le)))) :=
    Subsingleton.elim _ _
  rw [hmor, hfac, ModuleCat.hom_comp, ModuleCat.hom_comp]
  set α := (d.φ a _ ≫ M₂.map (homOfLE (le_refl (a + v)))).hom
  set g := (M₂.map (homOfLE (add_le_add_left hab v))).hom
  set β := (d.ψ (b + v) _ ≫ M₁.map (homOfLE (add_assoc b v v).le)).hom
  have hsub : LinearMap.range (g.comp α) ≤ LinearMap.range g := by
    rintro _ ⟨x, rfl⟩; exact ⟨α x, rfl⟩
  have : Module.Finite D (LinearMap.range (g.comp α)) :=
    Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
  calc
    Module.finrank D (LinearMap.range (β.comp (g.comp α)))
      = Module.finrank D ((LinearMap.range (g.comp α)).map β) := by rw [LinearMap.range_comp]
    _ ≤ Module.finrank D (LinearMap.range (g.comp α)) := Submodule.finrank_map_le β _
    _ ≤ Module.finrank D (LinearMap.range g) := Submodule.finrank_mono hsub

end BoundedRankErosion

end CategoryTheory

end
