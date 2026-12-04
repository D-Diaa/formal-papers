module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import PaperLib.GroupTheory.Torsion.DivisibleStructure
public import PaperLib.AlgebraicGeometry.GroupScheme.ClosedSubgroupLattice.CartierDual
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Tower
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
public import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# Barsotti–Tate Groups and Cartier Duality

This module develops Barsotti–Tate (`p`-divisible) groups on `TauCeti` finite flat commutative
group schemes, scheme-theoretic `p^n`-torsion identifications, inductive point colimits as
`p`-divisible towers, base change, and Cartier duality.

## Main declarations

* `MessingCrystal.BarsottiTateGroup`, `MessingCrystal.BarsottiTateGroup.IsTorsionExact`,
  `MessingCrystal.BarsottiTateGroup.toTorsionHom`, `MessingCrystal.BarsottiTateGroup.toTorsionIso`,
  `MessingCrystal.BTHom`: `p`-divisible groups on `FiniteFlatCommGroupScheme S`, torsion kernels,
  and morphisms.
* `MessingCrystal.BarsottiTateGroup.PointsColimit`,
  `MessingCrystal.BarsottiTateGroup.pointsColimitMk`,
  `MessingCrystal.BarsottiTateGroup.isPDivisibleTower_of_compatible`: inductive colimits of
  `X`-valued torsion points realizing `AddCommGroup.IsPDivisibleTower`.
* `MessingCrystal.BarsottiTateGroup.baseChange`, `MessingCrystal.BarsottiTateGroup.dual`,
  `MessingCrystal.BarsottiTateGroup.dualDualIso`: base change along arbitrary scheme morphisms and
  Cartier duality involutivity over affine bases `Spec (.of R)`.

## References

* J. Tate, *`p`-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), Springer, 1967.
* W. Messing, *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Ch. I.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace MessingCrystal

universe u v w

/-! ### 1. Barsotti–Tate Groups on `FiniteFlatCommGroupScheme` -/

section BarsottiTate

/-- A Barsotti–Tate (`p`-divisible) group of height `height` over a scheme `S`, represented as an
inductive system of finite flat commutative group schemes `level n = G[p^n]` equipped with
transition inclusions `incl n : G[p^n] → G[p^{n+1}]` and multiplication-by-`p` projections
`proj n : G[p^{n+1}] → G[p^n]`. -/
structure BarsottiTateGroup (S : Scheme.{u}) (p : ℕ) where
  /-- Height `h` of the Barsotti–Tate group, governing the rank `p^{h n}` of `level n`. -/
  height : ℕ
  /-- `p^n`-torsion finite flat commutative group scheme `G[p^n]` over `S`. -/
  level : ℕ → FiniteFlatCommGroupScheme S
  /-- Canonical closed-immersion transition map `G[p^n] ⟶ G[p^{n+1}]`. -/
  incl : ∀ n : ℕ, level n ⟶ level (n + 1)
  /-- Multiplication-by-`p` projection `G[p^{n+1}] ⟶ G[p^n]`. -/
  proj : ∀ n : ℕ, level (n + 1) ⟶ level n
  /-- Fiberwise finite locally free rank `p^{height * n}` of `G[p^n]`. -/
  finrank_level : ∀ (n : ℕ) (s : S), (level n).structureMap.finrank s = p ^ (height * n)
  /-- `G[p^n]` is annihilated by `[p^n]`. -/
  killed_by_pow : ∀ n : ℕ, (𝟙 (level n).toOver) ^ ((p : ℤ) ^ n) = 1
  /-- Composition `incl n ≫ proj n` equals multiplication by `p` on `G[p^n]`. -/
  incl_comp_proj :
    ∀ n : ℕ, (incl n).hom.hom.hom ≫ (proj n).hom.hom.hom = 𝟙 (level n).toOver ^ (p : ℤ)
  /-- Composition `proj n ≫ incl n` equals multiplication by `p` on `G[p^{n+1}]`. -/
  proj_comp_incl :
    ∀ n : ℕ, (proj n).hom.hom.hom ≫ (incl n).hom.hom.hom = 𝟙 (level (n + 1)).toOver ^ (p : ℤ)

namespace BarsottiTateGroup

variable {S : Scheme.{u}} {p : ℕ}

/-- Iterated transition morphism `G[p^m] ⟶ G[p^n]` for `m ≤ n`. -/
def inclOfLE (G : BarsottiTateGroup S p) : ∀ {m n : ℕ}, m ≤ n → (G.level m ⟶ G.level n)
  | m, 0, h =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    eqToHom (congrArg G.level hm)
  | m, n + 1, h =>
    if hmn : m ≤ n then
      G.inclOfLE hmn ≫ G.incl n
    else
      have hm : m = n + 1 := by omega
      eqToHom (congrArg G.level hm)

@[simp]
theorem inclOfLE_self (G : BarsottiTateGroup S p) (n : ℕ) :
    G.inclOfLE (le_refl n) = 𝟙 (G.level n) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [inclOfLE, show ¬ (n + 1 ≤ n) by omega]

theorem inclOfLE_succ_right (G : BarsottiTateGroup S p) {m n : ℕ} (h : m ≤ n) :
    G.inclOfLE (Nat.le_succ_of_le h) = G.inclOfLE h ≫ G.incl n := by
  simp [inclOfLE, h]

theorem inclOfLE_trans (G : BarsottiTateGroup S p) {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    G.inclOfLE hlm ≫ G.inclOfLE hmn = G.inclOfLE (hlm.trans hmn) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    have hl : l = 0 := Nat.eq_zero_of_le_zero (hlm.trans hmn)
    subst hm hl
    simp
  | succ n ih =>
    by_cases hmn' : m ≤ n
    · rw [inclOfLE_succ_right G hmn', ← Category.assoc, ih hmn',
        ← inclOfLE_succ_right G (hlm.trans hmn')]
    · have hm : m = n + 1 := by omega
      subst hm
      rw [inclOfLE_self, Category.comp_id]

private lemma inclOfLE_hom_comp (G : BarsottiTateGroup S p) {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    (G.inclOfLE hlm).hom.hom.hom ≫ (G.inclOfLE hmn).hom.hom.hom =
      (G.inclOfLE (hlm.trans hmn)).hom.hom.hom := by
  rw [← Grp.comp_hom_hom, ← FiniteFlatCommGroupScheme.comp_hom, G.inclOfLE_trans]

/-- Exactness predicate asserting that each `G.incl n : G[p^n] → G[p^{n+1}]` is a monomorphism
identifying `G[p^n]` with the scheme-theoretic `p^n`-torsion kernel of `G[p^{n+1}]`, and each
`G.proj n` is flat. -/
@[expose]
def IsTorsionExact (G : BarsottiTateGroup S p) : Prop :=
  ∀ n : ℕ,
    Mono (G.incl n).hom.hom.hom ∧
    IsPullback (G.incl n).hom.hom.hom (CartesianMonoidalCategory.toUnit _)
      (𝟙 (G.level (n + 1)).toOver ^ ((p : ℤ) ^ n))
      η[(G.level (n + 1)).toOver] ∧
    Flat (G.proj n).hom.hom.hom.left

theorem isTorsionExact_def (G : BarsottiTateGroup S p) :
    G.IsTorsionExact =
      ∀ n : ℕ,
        Mono (G.incl n).hom.hom.hom ∧
        IsPullback (G.incl n).hom.hom.hom (CartesianMonoidalCategory.toUnit _)
          (𝟙 (G.level (n + 1)).toOver ^ ((p : ℤ) ^ n))
          η[(G.level (n + 1)).toOver] ∧
        Flat (G.proj n).hom.hom.hom.left :=
  rfl

/-- Canonical morphism from `G.level n` to
`GroupScheme.torsion (CommGrp.mk (G.level (n + 1)).toOver) (p ^ n)`. -/
@[expose]
def toTorsionHom (G : BarsottiTateGroup S p) (n : ℕ) :
    Grp.mk (G.level n).toOver ⟶
      GroupScheme.torsion (CommGrp.mk (G.level (n + 1)).toOver) ((p : ℤ) ^ n) :=
  Grp.homMk
    (GroupScheme.torsionLift (G := CommGrp.mk (G.level (n + 1)).toOver) (G.incl n).hom.hom.hom
      (by
        rw [← Category.id_comp (G.incl n).hom.hom.hom,
          ← GrpObj.zpow_comp (𝟙 (G.level n).toOver) ((p : ℤ) ^ n) (G.incl n).hom.hom.hom,
          G.killed_by_pow n, MonObj.one_comp]))

theorem toTorsionHom_comp_incl (G : BarsottiTateGroup S p) (n : ℕ) :
    (G.toTorsionHom n).hom.hom ≫
        GroupScheme.torsionι (CommGrp.mk (G.level (n + 1)).toOver) ((p : ℤ) ^ n) =
      (G.incl n).hom.hom.hom :=
  GroupScheme.torsionLift_ι (G := CommGrp.mk (G.level (n + 1)).toOver) (G.incl n).hom.hom.hom _

private lemma isMonHom_of_iso_inv {A B : Over S} [MonObj A] [MonObj B]
    (f : A ⟶ B) [IsMonHom f] (g : B ⟶ A) (hfg : f ≫ g = 𝟙 A) (hgf : g ≫ f = 𝟙 B) :
    IsMonHom g where
  one_hom := by
    calc η[B] ≫ g = (η[A] ≫ f) ≫ g := by rw [IsMonHom.one_hom (f := f)]
      _ = η[A] ≫ (f ≫ g) := by rw [Category.assoc]
      _ = η[A] := by rw [hfg, Category.comp_id]
  mul_hom := by
    have hmul : (MonoidalCategoryStruct.tensorHom g g ≫ μ[A]) ≫ f = μ[B] := by
      calc (MonoidalCategoryStruct.tensorHom g g ≫ μ[A]) ≫ f
          = MonoidalCategoryStruct.tensorHom g g ≫ (μ[A] ≫ f) := by rw [Category.assoc]
        _ = MonoidalCategoryStruct.tensorHom g g ≫
              (MonoidalCategoryStruct.tensorHom f f ≫ μ[B]) := by
          rw [IsMonHom.mul_hom (f := f)]
        _ = (MonoidalCategoryStruct.tensorHom g g ≫
              MonoidalCategoryStruct.tensorHom f f) ≫ μ[B] := by rw [← Category.assoc]
        _ = MonoidalCategoryStruct.tensorHom (g ≫ f) (g ≫ f) ≫ μ[B] := by
          rw [MonoidalCategory.tensorHom_comp_tensorHom]
        _ = μ[B] := by simp [hgf]
    calc μ[B] ≫ g = ((MonoidalCategoryStruct.tensorHom g g ≫ μ[A]) ≫ f) ≫ g := by rw [hmul]
      _ = MonoidalCategoryStruct.tensorHom g g ≫ μ[A] ≫ (f ≫ g) := by
          rw [Category.assoc, Category.assoc]
      _ = MonoidalCategoryStruct.tensorHom g g ≫ μ[A] := by rw [hfg, Category.comp_id]

/-- Under `G.IsTorsionExact`, `G.toTorsionHom n` is an isomorphism in `Grp (Over S)`. -/
def toTorsionIso (G : BarsottiTateGroup S p) (hG : G.IsTorsionExact) (n : ℕ) :
    Grp.mk (G.level n).toOver ≅
      GroupScheme.torsion (CommGrp.mk (G.level (n + 1)).toOver) ((p : ℤ) ^ n) :=
  let hpb₁ := (hG n).2.1
  let eInv :
      (GroupScheme.torsion (CommGrp.mk (G.level (n + 1)).toOver) ((p : ℤ) ^ n)).X ⟶
        (G.level n).toOver :=
    hpb₁.lift (GroupScheme.torsionι _ _) (CartesianMonoidalCategory.toUnit _) (by
      simpa [MonObj.one_eq_one] using
        GroupScheme.torsionι_comp_zpow (CommGrp.mk (G.level (n + 1)).toOver) ((p : ℤ) ^ n))
  let h1 : (G.toTorsionHom n).hom.hom ≫ eInv = 𝟙 (G.level n).toOver :=
    hpb₁.hom_ext (by
      rw [Category.assoc, hpb₁.lift_fst, Category.id_comp]
      exact G.toTorsionHom_comp_incl n) (CartesianMonoidalCategory.toUnit_unique _ _)
  let h2 : eInv ≫ (G.toTorsionHom n).hom.hom =
      𝟙 (GroupScheme.torsion (CommGrp.mk (G.level (n + 1)).toOver) ((p : ℤ) ^ n)).X :=
    GroupScheme.torsion_hom_ext (G := CommGrp.mk (G.level (n + 1)).toOver) (by
      rw [Category.assoc, G.toTorsionHom_comp_incl n, Category.id_comp, hpb₁.lift_fst])
  let _ : IsMonHom eInv := isMonHom_of_iso_inv (G.toTorsionHom n).hom.hom eInv h1 h2
  { hom := G.toTorsionHom n
    inv := Grp.homMk eInv
    hom_inv_id := by ext1; exact h1
    inv_hom_id := by ext1; exact h2 }

/-- The forward morphism of `G.toTorsionIso hG n` is `G.toTorsionHom n`. -/
@[simp]
theorem toTorsionIso_hom (G : BarsottiTateGroup S p) (hG : G.IsTorsionExact) (n : ℕ) :
    (G.toTorsionIso hG n).hom = G.toTorsionHom n := by
  dsimp [toTorsionIso]

/-- Under `G.IsTorsionExact`, the canonical factorization `G.toTorsionHom n` is an
isomorphism. -/
theorem isIso_toTorsionHom (G : BarsottiTateGroup S p) (hG : G.IsTorsionExact) (n : ℕ) :
    IsIso (G.toTorsionHom n) := by
  rw [← G.toTorsionIso_hom hG n]
  infer_instance

/-- Equivalence relation defining the ind-colimit of `X`-points of `G`. -/
@[expose]
def pointsColimitRel (G : BarsottiTateGroup S p) (X : Over S) :
    (Σ n : ℕ, Additive (X ⟶ (G.level n).toOver)) →
      (Σ n : ℕ, Additive (X ⟶ (G.level n).toOver)) → Prop
  | ⟨m, x⟩, ⟨n, y⟩ =>
    ∃ (k : ℕ) (hm : m ≤ k) (hn : n ≤ k),
      x.toMul ≫ (G.inclOfLE hm).hom.hom.hom = y.toMul ≫ (G.inclOfLE hn).hom.hom.hom

theorem pointsColimitRel_equivalence (G : BarsottiTateGroup S p) (X : Over S) :
    Equivalence (pointsColimitRel G X) where
  refl a := ⟨a.1, le_refl a.1, le_refl a.1, rfl⟩
  symm := fun ⟨k, hm, hn, h⟩ ↦ ⟨k, hn, hm, h.symm⟩
  trans := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ⟨k₁, hak, hbk, h₁⟩ ⟨k₂, hbk', hck, h₂⟩
    refine ⟨max k₁ k₂, hak.trans (le_max_left k₁ k₂), hck.trans (le_max_right k₁ k₂), ?_⟩
    have h₁' := congrArg (· ≫ (G.inclOfLE (le_max_left k₁ k₂)).hom.hom.hom) h₁
    have h₂' := congrArg (· ≫ (G.inclOfLE (le_max_right k₁ k₂)).hom.hom.hom) h₂
    dsimp only at h₁' h₂'
    rw [Category.assoc, Category.assoc, inclOfLE_hom_comp, inclOfLE_hom_comp] at h₁' h₂'
    exact h₁'.trans h₂'

/-- Setoid defining compatible point sequences in the inductive system of `G.level n`. -/
@[expose]
def pointsColimitSetoid (G : BarsottiTateGroup S p) (X : Over S) :
    Setoid (Σ n : ℕ, Additive (X ⟶ (G.level n).toOver)) where
  r := pointsColimitRel G X
  iseqv := pointsColimitRel_equivalence G X

/-- Ind-colimit group `G(X) = varinjlim_n Hom_S(X, G[p^n])` of `X`-valued points of `G`. -/
abbrev PointsColimit (G : BarsottiTateGroup S p) (X : Over S) : Type u :=
  Quotient (pointsColimitSetoid G X)

/-- Canonical insertion of a level-`n` section `X ⟶ G[p^n]` into the ind-colimit `PointsColimit`. -/
@[expose]
def pointsColimitMk (G : BarsottiTateGroup S p) (X : Over S) (n : ℕ)
    (x : X ⟶ (G.level n).toOver) : G.PointsColimit X :=
  Quotient.mk (pointsColimitSetoid G X) ⟨n, Additive.ofMul x⟩

private lemma pointsColimitMk_eq_of_le (G : BarsottiTateGroup S p) (X : Over S) {m n : ℕ}
    (h : m ≤ n) (x : X ⟶ (G.level m).toOver) :
    pointsColimitMk G X m x = pointsColimitMk G X n (x ≫ (G.inclOfLE h).hom.hom.hom) :=
  @Quotient.sound _ (pointsColimitSetoid G X) _ _ ⟨n, h, le_refl n, by
    dsimp only [pointsColimitMk]
    simp only [toMul_ofMul]
    rw [inclOfLE_self, FiniteFlatCommGroupScheme.id_hom, Grp.id_hom_hom, Category.comp_id]⟩

theorem pointsColimit_add_wd (G : BarsottiTateGroup S p) (X : Over S)
    {a₁ b₁ a₂ b₂ : Σ n : ℕ, Additive (X ⟶ (G.level n).toOver)}
    (ha : pointsColimitRel G X a₁ a₂) (hb : pointsColimitRel G X b₁ b₂) :
    pointsColimitMk G X (max a₁.1 b₁.1)
      ((a₁.2.toMul ≫ (G.inclOfLE (le_max_left a₁.1 b₁.1)).hom.hom.hom) *
        (b₁.2.toMul ≫ (G.inclOfLE (le_max_right a₁.1 b₁.1)).hom.hom.hom)) =
      pointsColimitMk G X (max a₂.1 b₂.1)
        ((a₂.2.toMul ≫ (G.inclOfLE (le_max_left a₂.1 b₂.1)).hom.hom.hom) *
          (b₂.2.toMul ≫ (G.inclOfLE (le_max_right a₂.1 b₂.1)).hom.hom.hom)) := by
  rcases a₁ with ⟨m₁, x₁⟩
  rcases b₁ with ⟨n₁, y₁⟩
  rcases a₂ with ⟨m₂, x₂⟩
  rcases b₂ with ⟨n₂, y₂⟩
  rcases ha with ⟨k₁, ha₁, ha₂, hx⟩
  rcases hb with ⟨k₂, hb₁, hb₂, hy⟩
  let K := max k₁ k₂
  have hK₁ : max m₁ n₁ ≤ K := max_le (ha₁.trans (le_max_left _ _)) (hb₁.trans (le_max_right _ _))
  have hK₂ : max m₂ n₂ ≤ K := max_le (ha₂.trans (le_max_left _ _)) (hb₂.trans (le_max_right _ _))
  refine @Quotient.sound _ (pointsColimitSetoid G X) _ _ ⟨K, hK₁, hK₂, ?_⟩
  have hx' := congrArg (· ≫ (G.inclOfLE (le_max_left k₁ k₂)).hom.hom.hom) hx
  have hy' := congrArg (· ≫ (G.inclOfLE (le_max_right k₁ k₂)).hom.hom.hom) hy
  dsimp only [pointsColimitMk] at hx' hy' ⊢
  simp only [toMul_ofMul]
  rw [Category.assoc, Category.assoc, inclOfLE_hom_comp, inclOfLE_hom_comp] at hx' hy'
  rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, inclOfLE_hom_comp, inclOfLE_hom_comp,
    inclOfLE_hom_comp, inclOfLE_hom_comp, hx', hy']

private lemma pointsColimit_add_assoc_aux (G : BarsottiTateGroup S p) (X : Over S)
    (a b c : Σ n : ℕ, Additive (X ⟶ (G.level n).toOver)) :
    let ab := (⟨max a.1 b.1, Additive.ofMul
      ((a.2.toMul ≫ (G.inclOfLE (le_max_left a.1 b.1)).hom.hom.hom) *
        (b.2.toMul ≫ (G.inclOfLE (le_max_right a.1 b.1)).hom.hom.hom))⟩ :
      Σ n : ℕ, Additive (X ⟶ (G.level n).toOver))
    let bc := (⟨max b.1 c.1, Additive.ofMul
      ((b.2.toMul ≫ (G.inclOfLE (le_max_left b.1 c.1)).hom.hom.hom) *
        (c.2.toMul ≫ (G.inclOfLE (le_max_right b.1 c.1)).hom.hom.hom))⟩ :
      Σ n : ℕ, Additive (X ⟶ (G.level n).toOver))
    pointsColimitMk G X (max ab.1 c.1)
      ((ab.2.toMul ≫ (G.inclOfLE (le_max_left ab.1 c.1)).hom.hom.hom) *
        (c.2.toMul ≫ (G.inclOfLE (le_max_right ab.1 c.1)).hom.hom.hom)) =
      pointsColimitMk G X (max a.1 bc.1)
        ((a.2.toMul ≫ (G.inclOfLE (le_max_left a.1 bc.1)).hom.hom.hom) *
          (bc.2.toMul ≫ (G.inclOfLE (le_max_right a.1 bc.1)).hom.hom.hom)) := by
  intro ab bc
  let K := max (max a.1 b.1) c.1
  have haK : a.1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hbK : b.1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hcK : c.1 ≤ K := le_max_right _ _
  have habK : ab.1 ≤ K := le_max_left _ _
  have hbcK : bc.1 ≤ K := max_le hbK hcK
  refine @Quotient.sound _ (pointsColimitSetoid G X) _ _ ⟨K, le_refl K, max_le haK hbcK, ?_⟩
  dsimp only [ab, bc, pointsColimitMk]
  simp only [toMul_ofMul, inclOfLE_self, FiniteFlatCommGroupScheme.id_hom, Grp.id_hom_hom,
    Category.comp_id, MonObj.mul_comp, Category.assoc, inclOfLE_hom_comp]
  exact mul_assoc _ _ _

/-- Zero section in the colimit group `G(X) = varinjlim_n G[p^n](X)`. -/
@[expose]
protected def pointsColimitZero (G : BarsottiTateGroup S p) (X : Over S) : G.PointsColimit X :=
  pointsColimitMk G X 0 1

/-- Negation on the colimit group `G(X) = varinjlim_n G[p^n](X)`. -/
@[expose]
protected def pointsColimitNeg (G : BarsottiTateGroup S p) (X : Over S) :
    G.PointsColimit X → G.PointsColimit X :=
  Quotient.lift (fun a ↦ pointsColimitMk G X a.1 (a.2.toMul⁻¹)) (by
    rintro ⟨m, x⟩ ⟨n, y⟩ ⟨k, hm, hn, h⟩
    refine @Quotient.sound _ (pointsColimitSetoid G X) _ _ ⟨k, hm, hn, ?_⟩
    dsimp only [pointsColimitMk]
    simp only [toMul_ofMul]
    rw [GrpObj.inv_comp, GrpObj.inv_comp, h])

/-- Addition on the colimit group `G(X) = varinjlim_n G[p^n](X)`. -/
@[expose]
protected def pointsColimitAdd (G : BarsottiTateGroup S p) (X : Over S) :
    G.PointsColimit X → G.PointsColimit X → G.PointsColimit X :=
  Quotient.lift₂
    (fun a b ↦ pointsColimitMk G X (max a.1 b.1)
      ((a.2.toMul ≫ (G.inclOfLE (le_max_left a.1 b.1)).hom.hom.hom) *
        (b.2.toMul ≫ (G.inclOfLE (le_max_right a.1 b.1)).hom.hom.hom)))
    (fun _ _ _ _ ha hb ↦ pointsColimit_add_wd G X ha hb)

/-- Natural-number scalar multiplication on `G.PointsColimit X`. -/
@[expose]
protected def pointsColimitNsmul (G : BarsottiTateGroup S p) (X : Over S) :
    ℕ → G.PointsColimit X → G.PointsColimit X
  | 0, _ => G.pointsColimitZero X
  | n + 1, a => G.pointsColimitAdd X (G.pointsColimitNsmul X n a) a

/-- Integer scalar multiplication on `G.PointsColimit X`. -/
@[expose]
protected def pointsColimitZsmul (G : BarsottiTateGroup S p) (X : Over S) :
    ℤ → G.PointsColimit X → G.PointsColimit X
  | .ofNat n, a => G.pointsColimitNsmul X n a
  | .negSucc n, a => G.pointsColimitNeg X (G.pointsColimitNsmul X (n + 1) a)

instance instAddCommGroupPointsColimit (G : BarsottiTateGroup S p) (X : Over S) :
    AddCommGroup (G.PointsColimit X) where
  zero := G.pointsColimitZero X
  neg := G.pointsColimitNeg X
  add := G.pointsColimitAdd X
  add_assoc a b c := by
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        induction c using Quotient.inductionOn with
        | h c => exact pointsColimit_add_assoc_aux G X a b c
  zero_add a := by
    induction a using Quotient.inductionOn with
    | h a =>
      refine @Quotient.sound _ (pointsColimitSetoid G X) _ _
        ⟨max 0 a.1, le_refl _, le_max_right 0 a.1, ?_⟩
      dsimp only [pointsColimitMk]
      simp only [toMul_ofMul]
      rw [MonObj.one_comp, one_mul, Category.assoc, inclOfLE_hom_comp]
  add_zero a := by
    induction a using Quotient.inductionOn with
    | h a =>
      refine @Quotient.sound _ (pointsColimitSetoid G X) _ _
        ⟨max a.1 0, le_refl _, le_max_left a.1 0, ?_⟩
      dsimp only [pointsColimitMk]
      simp only [toMul_ofMul]
      rw [MonObj.one_comp, mul_one, Category.assoc, inclOfLE_hom_comp]
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with
    | h a =>
      refine @Quotient.sound _ (pointsColimitSetoid G X) _ _
        ⟨max a.1 a.1, le_refl _, Nat.zero_le _, ?_⟩
      dsimp only [pointsColimitMk]
      simp only [toMul_ofMul]
      rw [inclOfLE_self, FiniteFlatCommGroupScheme.id_hom, Grp.id_hom_hom,
        Category.comp_id, MonObj.one_comp, GrpObj.inv_comp, inv_mul_cancel]
  add_comm a b := by
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        refine @Quotient.sound _ (pointsColimitSetoid G X) _ _
          ⟨max a.1 b.1, le_refl _, max_le (le_max_right _ _) (le_max_left _ _), ?_⟩
        dsimp only [pointsColimitMk]
        simp only [toMul_ofMul]
        rw [inclOfLE_self, FiniteFlatCommGroupScheme.id_hom, Grp.id_hom_hom,
          Category.comp_id, MonObj.mul_comp, Category.assoc, Category.assoc,
          inclOfLE_hom_comp, inclOfLE_hom_comp, mul_comm]
  nsmul := G.pointsColimitNsmul X
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := G.pointsColimitZsmul X
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private lemma nsmul_pointsColimitMk (G : BarsottiTateGroup S p) (X : Over S) (n k : ℕ)
    (x : X ⟶ (G.level k).toOver) :
    n • pointsColimitMk G X k x = pointsColimitMk G X k (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_nsmul, pow_zero]
    change pointsColimitMk G X 0 1 = pointsColimitMk G X k 1
    refine @Quotient.sound _ (pointsColimitSetoid G X) _ _ ⟨k, Nat.zero_le k, le_refl k, ?_⟩
    dsimp only [pointsColimitMk]
    simp only [toMul_ofMul]
    rw [MonObj.one_comp, inclOfLE_self, FiniteFlatCommGroupScheme.id_hom, Grp.id_hom_hom,
      Category.comp_id]
  | succ n ih =>
    rw [succ_nsmul, ih, pow_succ]
    change pointsColimitMk G X (max k k) _ = pointsColimitMk G X k (x ^ n * x)
    refine @Quotient.sound _ (pointsColimitSetoid G X) _ _
      ⟨max k k, le_refl (max k k), le_max_left k k, ?_⟩
    dsimp only [pointsColimitMk]
    simp only [toMul_ofMul]
    rw [inclOfLE_self, FiniteFlatCommGroupScheme.id_hom, Grp.id_hom_hom,
      Category.comp_id, MonObj.mul_comp]

/-- Any projective compatible sequence of `X`-points `u k : X ⟶ G[p^k]` (`proj k (u (k+1)) = u k`)
maps into `PointsColimit G X` as an `AddCommGroup.IsPDivisibleTower p`. -/
theorem isPDivisibleTower_of_compatible (G : BarsottiTateGroup S p) (X : Over S)
    (u : ∀ k : ℕ, X ⟶ (G.level k).toOver)
    (hu : ∀ k : ℕ, u (k + 1) ≫ (G.proj k).hom.hom.hom = u k) :
    AddCommGroup.IsPDivisibleTower p (fun k ↦ pointsColimitMk G X k (u k)) := by
  rw [AddCommGroup.isPDivisibleTower_iff]
  refine ⟨?_, fun k ↦ ?_⟩
  · have h0 := G.killed_by_pow 0
    rw [pow_zero, zpow_one] at h0
    have hu0 : u 0 = 1 := by
      calc u 0 = u 0 ≫ 𝟙 (G.level 0).toOver := (Category.comp_id _).symm
        _ = u 0 ≫ 1 := by rw [h0]
        _ = 1 := MonObj.comp_one _
    change pointsColimitMk G X 0 (u 0) = pointsColimitMk G X 0 1
    rw [hu0]
  · rw [nsmul_pointsColimitMk]
    have hpow : (u (k + 1)) ^ p = u k ≫ (G.incl k).hom.hom.hom := by
      calc (u (k + 1)) ^ p
          = (u (k + 1) ≫ 𝟙 (G.level (k + 1)).toOver) ^ (p : ℤ) := by
            rw [Category.comp_id, zpow_natCast]
        _ = u (k + 1) ≫ (𝟙 (G.level (k + 1)).toOver ^ (p : ℤ)) := by
            rw [← GrpObj.comp_zpow]
        _ = u (k + 1) ≫ ((G.proj k).hom.hom.hom ≫ (G.incl k).hom.hom.hom) := by
            rw [G.proj_comp_incl k]
        _ = (u (k + 1) ≫ (G.proj k).hom.hom.hom) ≫ (G.incl k).hom.hom.hom := by
            rw [Category.assoc]
        _ = u k ≫ (G.incl k).hom.hom.hom := by rw [hu k]
    rw [hpow]
    have hι : G.incl k = G.inclOfLE (Nat.le_succ k) := by
      simpa using (G.inclOfLE_succ_right (le_refl k)).symm
    rw [hι]
    exact (pointsColimitMk_eq_of_le G X (Nat.le_succ k) (u k)).symm

end BarsottiTateGroup

/-- Morphism of Barsotti–Tate groups over `S`: a levelwise compatible family of morphisms of
finite flat commutative group schemes commuting with both `incl` and `proj`. -/
@[ext]
structure BTHom {S : Scheme.{u}} {p : ℕ} (G H : BarsottiTateGroup S p) where
  /-- Levelwise morphism `G[p^n] ⟶ H[p^n]` of finite flat commutative group schemes. -/
  levelMap : ∀ n : ℕ, G.level n ⟶ H.level n
  /-- Compatibility of `levelMap` with the transitions `incl`. -/
  comm_incl : ∀ n : ℕ, levelMap n ≫ H.incl n = G.incl n ≫ levelMap (n + 1)
  /-- Compatibility of `levelMap` with the projections `proj`. -/
  comm_proj : ∀ n : ℕ, levelMap (n + 1) ≫ H.proj n = G.proj n ≫ levelMap n

namespace BTHom

variable {S : Scheme.{u}} {p : ℕ}

/-- Identity morphism on a Barsotti–Tate group. -/
@[expose]
def id (G : BarsottiTateGroup S p) : BTHom G G where
  levelMap n := 𝟙 (G.level n)
  comm_incl n := by simp
  comm_proj n := by simp

/-- Composition of morphisms of Barsotti–Tate groups. -/
@[expose]
def comp {G H K : BarsottiTateGroup S p} (g : BTHom H K) (f : BTHom G H) : BTHom G K where
  levelMap n := f.levelMap n ≫ g.levelMap n
  comm_incl n := by rw [Category.assoc, g.comm_incl, ← Category.assoc, f.comm_incl, Category.assoc]
  comm_proj n := by rw [Category.assoc, g.comm_proj, ← Category.assoc, f.comm_proj, Category.assoc]

end BTHom

instance instCategoryBarsottiTateGroup (S : Scheme.{u}) (p : ℕ) :
    Category (BarsottiTateGroup S p) where
  Hom := BTHom
  id := BTHom.id
  comp f g := BTHom.comp g f
  id_comp _ := BTHom.ext (funext fun _ ↦ Category.id_comp _)
  comp_id _ := BTHom.ext (funext fun _ ↦ Category.comp_id _)
  assoc _ _ _ := BTHom.ext (funext fun _ ↦ Category.assoc _ _ _)

namespace BarsottiTateGroup

private lemma overPullback_map_zpow {S T : Scheme.{u}} (f : T ⟶ S) {X : Over S} [GrpObj X]
    (g : X ⟶ X) :
    let _ : GrpObj ((Over.pullback f).obj X) := Functor.grpObjObj (F := Over.pullback f) (G := X)
    ∀ k : ℤ, (Over.pullback f).map (g ^ k) = ((Over.pullback f).map g) ^ k := by
  intro _ k
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, (Over.pullback f).map_mul, ih, ← pow_succ]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, (Over.pullback f).map_inv']
    congr 1
    induction n + 1 with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, (Over.pullback f).map_mul, ih, ← pow_succ]

private lemma isMonHom_zpow_self {S : Scheme.{u}} (X : Over S) [GrpObj X] [IsCommMonObj X]
    (n : ℤ) : IsMonHom (𝟙 X ^ n) :=
  let φ := (CommGrp.forget₂Grp (Over S)).map (n : End (CommGrp.mk X)).asHom
  (CommGrp.intCast_hom_hom_hom (CommGrp.mk X) n) ▸ φ.hom.isMonHom_hom

private lemma zpow_self_conj_of_iso {S : Scheme.{u}} {X Y : Over S} [GrpObj X] [GrpObj Y]
    (e : X ≅ Y) [IsMonHom e.hom] (n : ℤ) :
    e.inv ≫ (𝟙 X ^ n) ≫ e.hom = 𝟙 Y ^ n := by
  rw [← Category.assoc, GrpObj.comp_zpow, GrpObj.zpow_comp, Category.comp_id, e.inv_hom_id]

private lemma zpow_self_conj_of_iso_symm {S : Scheme.{u}} {X Y : Over S} [GrpObj X] [GrpObj Y]
    (e : X ≅ Y) [IsMonHom e.inv] (n : ℤ) :
    e.hom ≫ (𝟙 Y ^ n) ≫ e.inv = 𝟙 X ^ n :=
  @zpow_self_conj_of_iso _ _ _ _ _ e.symm ‹IsMonHom e.inv› n

private lemma grpOverHom_eq {S : Scheme.{u}} {A B : Grp (Over S)} {u v : A ⟶ B} (h : u = v) :
    u.hom.hom = v.hom.hom :=
  congrArg (fun k : A ⟶ B ↦ k.hom.hom) h

private lemma grpOverHom_comp {S : Scheme.{u}} {A B C : Grp (Over S)} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.hom = f.hom.hom ≫ g.hom.hom := rfl

/-- Base change of a Barsotti–Tate group along a morphism of base schemes `f : T ⟶ S`. -/
def baseChange {S T : Scheme.{u}} {p : ℕ} (G : BarsottiTateGroup S p) (f : T ⟶ S) :
    BarsottiTateGroup T p where
  height := G.height
  level n := (FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level n)
  incl n := (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n)
  proj n := (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n)
  finrank_level n t := by
    have heq : Grp.mk ((G.level n).baseChange f).toOver =
        (Over.pullback f).mapGrp.obj (Grp.mk (G.level n).toOver) :=
      (G.level n).grpMk_baseChange f
    have hfin := congrArg (fun K : Grp (Over T) ↦ K.X.hom.finrank t) heq
    dsimp only at hfin
    change ((G.level n).baseChange f).structureMap.finrank t = p ^ (G.height * n)
    change ((G.level n).baseChange f).toOver.hom.finrank t = _
    rw [hfin]
    change (pullback.snd (G.level n).structureMap f).finrank t = p ^ (G.height * n)
    rw [Scheme.Hom.finrank_pullback_snd]
    exact G.finrank_level n (f t)
  killed_by_pow n := by
    let eIso := (FiniteFlatCommGroupScheme.baseChangeFunctorCompToGrpIso f).app (G.level n)
    let _ : GrpObj ((Over.pullback f).obj (G.level n).toOver) :=
      Functor.grpObjObj (F := Over.pullback f) (G := (G.level n).toOver)
    let eX : ((FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level n)).toOver ≅
        (Over.pullback f).obj (G.level n).toOver :=
      { hom := eIso.hom.hom.hom
        inv := eIso.inv.hom.hom
        hom_inv_id := grpOverHom_eq eIso.hom_inv_id
        inv_hom_id := grpOverHom_eq eIso.inv_hom_id }
    have : IsMonHom eX.hom := eIso.hom.hom.isMonHom_hom
    have : IsMonHom eX.inv := eIso.inv.hom.isMonHom_hom
    rw [← zpow_self_conj_of_iso_symm eX ((p : ℤ) ^ n)]
    have hpow : 𝟙 ((Over.pullback f).obj (G.level n).toOver) ^ ((p : ℤ) ^ n) = 1 := by
      rw [← (Over.pullback f).map_id,
        ← overPullback_map_zpow f (𝟙 (G.level n).toOver) ((p : ℤ) ^ n),
        G.killed_by_pow n, (Over.pullback f).map_one]
    change eX.hom ≫ (𝟙 _ ^ ((p : ℤ) ^ n)) ≫ eX.inv = 1
    rw [hpow, MonObj.one_comp, MonObj.comp_one]
  incl_comp_proj n := by
    let α := FiniteFlatCommGroupScheme.baseChangeFunctorCompToGrpIso f
    have hnat₁ := grpOverHom_eq (α.hom.naturality (G.incl n))
    have hnat₂ := grpOverHom_eq (α.hom.naturality (G.proj n))
    rw [grpOverHom_comp, grpOverHom_comp] at hnat₁ hnat₂
    simp only [FiniteFlatCommGroupScheme.toGrp_map, Functor.comp_map] at hnat₁ hnat₂
    let _ : GrpObj ((Over.pullback f).obj (G.level n).toOver) :=
      Functor.grpObjObj (F := Over.pullback f) (G := (G.level n).toOver)
    let _ : GrpObj ((Over.pullback f).obj (G.level (n + 1)).toOver) :=
      Functor.grpObjObj (F := Over.pullback f) (G := (G.level (n + 1)).toOver)
    let eX : ((FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level n)).toOver ≅
        (Over.pullback f).obj (G.level n).toOver :=
      { hom := (α.hom.app (G.level n)).hom.hom
        inv := (α.inv.app (G.level n)).hom.hom
        hom_inv_id := grpOverHom_eq (α.hom_inv_id_app (G.level n))
        inv_hom_id := grpOverHom_eq (α.inv_hom_id_app (G.level n)) }
    let eY : ((FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level (n + 1))).toOver ≅
        (Over.pullback f).obj (G.level (n + 1)).toOver :=
      { hom := (α.hom.app (G.level (n + 1))).hom.hom
        inv := (α.inv.app (G.level (n + 1))).hom.hom
        hom_inv_id := grpOverHom_eq (α.hom_inv_id_app (G.level (n + 1)))
        inv_hom_id := grpOverHom_eq (α.inv_hom_id_app (G.level (n + 1))) }
    change ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n)).hom.hom.hom ≫
        eY.hom = eX.hom ≫ (Over.pullback f).map (G.incl n).hom.hom.hom at hnat₁
    change ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n)).hom.hom.hom ≫
        eX.hom = eY.hom ≫ (Over.pullback f).map (G.proj n).hom.hom.hom at hnat₂
    have : IsMonHom eX.hom := (α.hom.app (G.level n)).hom.isMonHom_hom
    have : IsMonHom eX.inv := (α.inv.app (G.level n)).hom.isMonHom_hom
    have hcomp : ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n)).hom.hom.hom ≫
        ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n)).hom.hom.hom ≫ eX.hom =
        eX.hom ≫ (Over.pullback f).map ((G.incl n).hom.hom.hom ≫ (G.proj n).hom.hom.hom) := by
      rw [hnat₂, ← Category.assoc, hnat₁, Category.assoc, (Over.pullback f).map_comp]
    rw [G.incl_comp_proj n, overPullback_map_zpow f (𝟙 (G.level n).toOver) (p : ℤ),
      (Over.pullback f).map_id] at hcomp
    calc ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n)).hom.hom.hom ≫
          ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n)).hom.hom.hom
        = (((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n)).hom.hom.hom ≫
            ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n)).hom.hom.hom ≫
              eX.hom) ≫ eX.inv := by
          rw [Category.assoc, Category.assoc, eX.hom_inv_id, Category.comp_id]
      _ = (eX.hom ≫ 𝟙 ((Over.pullback f).obj (G.level n).toOver) ^ (p : ℤ)) ≫ eX.inv := by
          rw [hcomp]
      _ = eX.hom ≫ (𝟙 _ ^ (p : ℤ)) ≫ eX.inv := by rw [Category.assoc]
      _ = 𝟙 _ ^ (p : ℤ) := zpow_self_conj_of_iso_symm eX (p : ℤ)
  proj_comp_incl n := by
    let α := FiniteFlatCommGroupScheme.baseChangeFunctorCompToGrpIso f
    have hnat₁ := grpOverHom_eq (α.hom.naturality (G.proj n))
    have hnat₂ := grpOverHom_eq (α.hom.naturality (G.incl n))
    rw [grpOverHom_comp, grpOverHom_comp] at hnat₁ hnat₂
    simp only [FiniteFlatCommGroupScheme.toGrp_map, Functor.comp_map] at hnat₁ hnat₂
    let _ : GrpObj ((Over.pullback f).obj (G.level (n + 1)).toOver) :=
      Functor.grpObjObj (F := Over.pullback f) (G := (G.level (n + 1)).toOver)
    let _ : GrpObj ((Over.pullback f).obj (G.level n).toOver) :=
      Functor.grpObjObj (F := Over.pullback f) (G := (G.level n).toOver)
    let eX : ((FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level (n + 1))).toOver ≅
        (Over.pullback f).obj (G.level (n + 1)).toOver :=
      { hom := (α.hom.app (G.level (n + 1))).hom.hom
        inv := (α.inv.app (G.level (n + 1))).hom.hom
        hom_inv_id := grpOverHom_eq (α.hom_inv_id_app (G.level (n + 1)))
        inv_hom_id := grpOverHom_eq (α.inv_hom_id_app (G.level (n + 1))) }
    let eY : ((FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level n)).toOver ≅
        (Over.pullback f).obj (G.level n).toOver :=
      { hom := (α.hom.app (G.level n)).hom.hom
        inv := (α.inv.app (G.level n)).hom.hom
        hom_inv_id := grpOverHom_eq (α.hom_inv_id_app (G.level n))
        inv_hom_id := grpOverHom_eq (α.inv_hom_id_app (G.level n)) }
    change ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n)).hom.hom.hom ≫
        eY.hom = eX.hom ≫ (Over.pullback f).map (G.proj n).hom.hom.hom at hnat₁
    change ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n)).hom.hom.hom ≫
        eX.hom = eY.hom ≫ (Over.pullback f).map (G.incl n).hom.hom.hom at hnat₂
    have : IsMonHom eX.hom := (α.hom.app (G.level (n + 1))).hom.isMonHom_hom
    have : IsMonHom eX.inv := (α.inv.app (G.level (n + 1))).hom.isMonHom_hom
    have hcomp : ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n)).hom.hom.hom ≫
        ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n)).hom.hom.hom ≫ eX.hom =
        eX.hom ≫ (Over.pullback f).map ((G.proj n).hom.hom.hom ≫ (G.incl n).hom.hom.hom) := by
      rw [hnat₂, ← Category.assoc, hnat₁, Category.assoc, (Over.pullback f).map_comp]
    rw [G.proj_comp_incl n, overPullback_map_zpow f (𝟙 (G.level (n + 1)).toOver) (p : ℤ),
      (Over.pullback f).map_id] at hcomp
    calc ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n)).hom.hom.hom ≫
          ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n)).hom.hom.hom
        = (((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n)).hom.hom.hom ≫
            ((FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n)).hom.hom.hom ≫
              eX.hom) ≫ eX.inv := by
          rw [Category.assoc, Category.assoc, eX.hom_inv_id, Category.comp_id]
      _ = (eX.hom ≫ 𝟙 ((Over.pullback f).obj (G.level (n + 1)).toOver) ^ (p : ℤ)) ≫ eX.inv := by
          rw [hcomp]
      _ = eX.hom ≫ (𝟙 _ ^ (p : ℤ)) ≫ eX.inv := by rw [Category.assoc]
      _ = 𝟙 _ ^ (p : ℤ) := zpow_self_conj_of_iso_symm eX (p : ℤ)

@[simp]
theorem baseChange_height {S T : Scheme.{u}} {p : ℕ} (G : BarsottiTateGroup S p) (f : T ⟶ S) :
    (G.baseChange f).height = G.height := by
  dsimp [baseChange]

@[simp]
theorem baseChange_level {S T : Scheme.{u}} {p : ℕ} (G : BarsottiTateGroup S p) (f : T ⟶ S)
    (n : ℕ) :
    (G.baseChange f).level n = (FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level n) := by
  dsimp [baseChange]

@[simp]
theorem baseChange_incl {S T : Scheme.{u}} {p : ℕ} (G : BarsottiTateGroup S p) (f : T ⟶ S)
    (n : ℕ) :
    (G.baseChange f).incl n =
      eqToHom (G.baseChange_level f n) ≫
        (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n) ≫
        eqToHom (G.baseChange_level f (n + 1)).symm := by
  have h : (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n) =
      eqToHom (rfl : (FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level n) = _) ≫
        (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.incl n) ≫
        eqToHom (rfl : (FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level (n + 1)) = _) :=
    by simp
  exact h

@[simp]
theorem baseChange_proj {S T : Scheme.{u}} {p : ℕ} (G : BarsottiTateGroup S p) (f : T ⟶ S)
    (n : ℕ) :
    (G.baseChange f).proj n =
      eqToHom (G.baseChange_level f (n + 1)) ≫
        (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n) ≫
        eqToHom (G.baseChange_level f n).symm := by
  have h : (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n) =
      eqToHom (rfl : (FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level (n + 1)) = _) ≫
        (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.proj n) ≫
        eqToHom (rfl : (FiniteFlatCommGroupScheme.baseChangeFunctor f).obj (G.level n) = _) :=
    by simp
  exact h

end BarsottiTateGroup

section AffineDualityAndCanonicalExamples

variable (R : Type u) [CommRing R]

private lemma convolutionDual_map_convOne (H : Type u) [CommRing H] [Bialgebra R H]
    [Module.Finite R H] [Module.Projective R H] [Coalgebra.IsCocomm R H] :
    ConvolutionDual.map R (1 : WithConv (H →ₐc[R] H)).ofConv =
      (1 : WithConv (ConvolutionDual R H →ₐc[R] ConvolutionDual R H)).ofConv := by
  ext phi x
  rw [ConvolutionDual.map_apply_apply]
  change phi.ofConv (algebraMap R H (Coalgebra.counit x)) =
    (algebraMap R (ConvolutionDual R H) (Coalgebra.counit phi)).ofConv x
  simpa [Algebra.algebraMap_eq_smul_one, ConvolutionDual.counit_apply,
    LinearMap.convOne_apply] using mul_comm (Coalgebra.counit (R := R) x) (phi.ofConv 1)

private lemma convMul_eval_aux (H : Type u) [CommRing H] [Bialgebra R H]
    [Module.Finite R H] [Module.Projective R H]
    (f g : H →ₐc[R] H) (phi : ConvolutionDual R H) (z : H ⊗[R] H) :
    phi.ofConv (LinearMap.mul' R H (TensorProduct.map f.toLinearMap g.toLinearMap z)) =
      ConvolutionDual.dualDistribEquiv R H (Coalgebra.comul phi)
        (TensorProduct.map f.toLinearMap g.toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply,
      ConvolutionDual.dualDistribEquiv_comul_apply]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂]

private lemma convMul_dual_eval_aux (H : Type u) [CommRing H] [Bialgebra R H]
    [Module.Finite R H] [Module.Projective R H]
    (f g : H →ₐc[R] H) (w : ConvolutionDual R H ⊗[R] ConvolutionDual R H) (x : H) :
    ConvolutionDual.dualDistribEquiv R H w
        (TensorProduct.map f.toLinearMap g.toLinearMap (Coalgebra.comul x)) =
      (LinearMap.mul' R (ConvolutionDual R H)
        (TensorProduct.map (ConvolutionDual.map R f).toLinearMap
          (ConvolutionDual.map R g).toLinearMap w)).ofConv x := by
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.convMul_apply]
    generalize hz : Coalgebra.comul (R := R) x = z
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
      change ConvolutionDual.dualDistribEquiv R H (a ⊗ₜ[R] b) (f u ⊗ₜ[R] g v) =
        (ConvolutionDual.map R f a).ofConv u * (ConvolutionDual.map R g b).ofConv v
      rw [ConvolutionDual.dualDistribEquiv_tmul_apply,
        ConvolutionDual.map_apply_apply, ConvolutionDual.map_apply_apply]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hw₁, hw₂]

private lemma convolutionDual_map_convMul (H : Type u) [CommRing H] [Bialgebra R H]
    [Module.Finite R H] [Module.Projective R H] [Coalgebra.IsCocomm R H]
    (f g : H →ₐc[R] H) :
    ConvolutionDual.map R (WithConv.toConv f * WithConv.toConv g).ofConv =
      (WithConv.toConv (ConvolutionDual.map R f) *
        WithConv.toConv (ConvolutionDual.map R g)).ofConv := by
  ext phi x
  have h1 : (WithConv.toConv f * WithConv.toConv g).ofConv.toLinearMap =
      (WithConv.toConv f.toLinearMap * WithConv.toConv g.toLinearMap).ofConv :=
    congrArg WithConv.ofConv (BialgHom.toLinearMap_convMul (WithConv.toConv f) (WithConv.toConv g))
  have h2 : (WithConv.toConv (ConvolutionDual.map R f) *
        WithConv.toConv (ConvolutionDual.map R g)).ofConv.toLinearMap =
      (WithConv.toConv (ConvolutionDual.map R f).toLinearMap *
        WithConv.toConv (ConvolutionDual.map R g).toLinearMap).ofConv :=
    congrArg WithConv.ofConv (BialgHom.toLinearMap_convMul
      (WithConv.toConv (ConvolutionDual.map R f)) (WithConv.toConv (ConvolutionDual.map R g)))
  rw [ConvolutionDual.map_apply_apply]
  change phi.ofConv ((WithConv.toConv f * WithConv.toConv g).ofConv.toLinearMap x) =
    ((WithConv.toConv (ConvolutionDual.map R f) *
      WithConv.toConv (ConvolutionDual.map R g)).ofConv.toLinearMap phi).ofConv x
  rw [h1, h2, LinearMap.convMul_apply, LinearMap.convMul_apply,
    convMul_eval_aux R H f g phi (Coalgebra.comul x)]
  exact convMul_dual_eval_aux R H f g (Coalgebra.comul (R := R) phi) x

private lemma convolutionDual_map_convPow_id (H : Type u) [CommRing H] [Bialgebra R H]
    [Module.Finite R H] [Module.Projective R H] [Coalgebra.IsCocomm R H] (n : ℕ) :
    ConvolutionDual.map R ((WithConv.toConv (BialgHom.id R H) ^ n).ofConv) =
      (WithConv.toConv (BialgHom.id R (ConvolutionDual R H)) ^ n).ofConv := by
  induction n with
  | zero =>
    simpa [pow_zero] using convolutionDual_map_convOne R H
  | succ n ih =>
    rw [pow_succ, BialgHom.convMul_def, WithConv.ofConv_toConv]
    change ConvolutionDual.map R
        (WithConv.toConv ((WithConv.toConv (BialgHom.id R H) ^ n).ofConv) *
          WithConv.toConv (BialgHom.id R H)).ofConv = _
    rw [convolutionDual_map_convMul, ih, ConvolutionDual.map_id, WithConv.toConv_ofConv, pow_succ]

private lemma hopfSpec_map_convPow_id (H : CommHopfAlgCat.{u} R) [Coalgebra.IsCocomm R H] (n : ℕ) :
    ((hopfSpec (CommRingCat.of R)).map
        (CommHopfAlgCat.ofHom ((WithConv.toConv (BialgHom.id R H) ^ n).ofConv)).op).hom.hom =
      𝟙 ((hopfSpec (CommRingCat.of R)).obj (op H)).X ^ (n : ℤ) := by
  let φ : WithConv (H →ₐc[R] H) := WithConv.toConv (BialgHom.id R H) ^ n
  change ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom φ.ofConv).op).hom.hom =
    𝟙 ((hopfSpec (CommRingCat.of R)).obj (op H)).X ^ (n : ℤ)
  have hsp : AlgebraicGeometry.Spec.mapMulEquiv (R := R) (S := H) (T := H)
      (WithConv.toConv φ.ofConv.toAlgHom) =
      𝟙 ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) ^ (n : ℤ) := by
    have hpow : WithConv.toConv φ.ofConv.toAlgHom = WithConv.toConv (AlgHom.id R H) ^ n :=
      BialgHom.toAlgHom_convPow (WithConv.toConv (BialgHom.id R H)) n
    rw [hpow, map_pow, zpow_natCast]
    congr 1
    ext1
    simp [Spec.mapMulEquiv]
  rw [zpow_natCast] at hsp ⊢
  ext1
  have hL : ((hopfSpec (CommRingCat.of R)).map
      (CommHopfAlgCat.ofHom φ.ofConv).op).hom.hom.left =
      (AlgebraicGeometry.Spec.mapMulEquiv (R := R) (S := H) (T := H)
        (WithConv.toConv φ.ofConv.toAlgHom)).left := rfl
  exact hL.trans (congrArg Over.Hom.left hsp)

private abbrev flfHomToOver {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
    (f : G ⟶ H) : G.obj.obj.X ⟶ H.obj.obj.X :=
  f.hom.hom.hom.hom

private lemma flfHomToOver_isMonHom
    {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
    (f : G ⟶ H) : IsMonHom (flfHomToOver R f) :=
  f.hom.hom.hom.isMonHom_hom

private def flfOverIso {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
    (e : G ≅ H) : G.obj.obj.X ≅ H.obj.obj.X where
  hom := flfHomToOver R e.hom
  inv := flfHomToOver R e.inv
  hom_inv_id := congrArg (fun k : G ⟶ G ↦ flfHomToOver R k) e.hom_inv_id
  inv_hom_id := congrArg (fun k : H ⟶ H ↦ flfHomToOver R k) e.inv_hom_id

private lemma flf_hom_ext_over {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
    {f g : G ⟶ H} (h : flfHomToOver R f = flfHomToOver R g) : f = g := by
  apply (Functor.FullyFaithful.ofFullyFaithful
    (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R)).map_injective
  ext1
  exact h

private lemma flf_over_of_eq {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
    {f g : G ⟶ H} (h : f = g) : flfHomToOver R f = flfHomToOver R g :=
  congrArg (fun k : G ⟶ H ↦ flfHomToOver R k) h

private lemma flf_comp_over {A B C : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
    (f : A ⟶ B) (g : B ⟶ C) :
    flfHomToOver R (f ≫ g) = flfHomToOver R f ≫ flfHomToOver R g := rfl

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
  (functorCompιIso) in
private lemma functorObj_zpow_hom_left
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (n : ℕ) :
    let E :=
      finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
    let G := E.functor.obj (op H)
    let f : G ⟶ G := E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      ((WithConv.toConv (BialgHom.id R H) ^ n).ofConv)).op
    flfHomToOver R f = 𝟙 G.obj.obj.X ^ (n : ℤ) := by
  intro E G f
  let φ := CommHopfAlgCat.ofHom ((WithConv.toConv (BialgHom.id R H) ^ n).ofConv)
  let α := functorCompιIso R
  let e : G.obj.obj.X ≅ ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X :=
    { hom := (α.hom.app (op H)).hom.hom
      inv := (α.inv.app (op H)).hom.hom
      hom_inv_id := BarsottiTateGroup.grpOverHom_eq (α.hom_inv_id_app (op H))
      inv_hom_id := BarsottiTateGroup.grpOverHom_eq (α.inv_hom_id_app (op H)) }
  have heHom : IsMonHom e.hom := (α.hom.app (op H)).hom.isMonHom_hom
  have heInv : IsMonHom e.inv := (α.inv.app (op H)).hom.isMonHom_hom
  have hnat := BarsottiTateGroup.grpOverHom_eq
    (α.hom.naturality (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      ((WithConv.toConv (BialgHom.id R H) ^ n).ofConv)).op)
  rw [BarsottiTateGroup.grpOverHom_comp, BarsottiTateGroup.grpOverHom_comp] at hnat
  change flfHomToOver R f ≫ e.hom =
    e.hom ≫ ((hopfSpec (CommRingCat.of R)).map φ.op).hom.hom at hnat
  rw [hopfSpec_map_convPow_id R H.obj n] at hnat
  calc flfHomToOver R f
      = flfHomToOver R f ≫ (e.hom ≫ e.inv) := by rw [e.hom_inv_id, Category.comp_id]
    _ = (flfHomToOver R f ≫ e.hom) ≫ e.inv := by rw [Category.assoc]
    _ = (e.hom ≫ 𝟙 _ ^ (n : ℤ)) ≫ e.inv := by rw [hnat]
    _ = e.hom ≫ (𝟙 _ ^ (n : ℤ)) ≫ e.inv := by rw [Category.assoc]
    _ = 𝟙 G.obj.obj.X ^ (n : ℤ) := BarsottiTateGroup.zpow_self_conj_of_iso_symm e (n : ℤ)

private lemma cartierDual_functorObj_zpow (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
    (n : ℕ) :
    let E :=
      finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
    let f₀ : E.functor.obj (op H) ⟶ E.functor.obj (op H) :=
      E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
        ((WithConv.toConv (BialgHom.id R H) ^ n).ofConv)).op
    flfHomToOver R ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map f₀.op) =
      𝟙 ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
        (E.functor.obj (op H))).obj.obj.X) ^ (n : ℤ) := by
  intro E f₀
  let D := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R
  let g := FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
    ((WithConv.toConv (BialgHom.id R H) ^ n).ofConv)
  let u : op H ≅ E.inverse.obj (E.functor.obj (op H)) := E.unitIso.app (op H)
  have hnat_op : g.op ≫ u.hom = u.hom ≫ E.inverse.map (E.functor.map g.op) :=
    E.unitIso.hom.naturality g.op
  have hunop : u.hom.unop ≫ g = (E.inverse.map (E.functor.map g.op)).unop ≫ u.hom.unop :=
    congrArg Quiver.Hom.unop hnat_op
  have hiu : u.hom.unop ≫ u.inv.unop = 𝟙 (E.inverse.obj (E.functor.obj (op H))).unop := by
    rw [← unop_comp, u.inv_hom_id, unop_id]
  have hii : u.inv.unop ≫ u.hom.unop = 𝟙 H := by
    rw [← unop_comp, u.hom_inv_id, unop_id]
  let U : FiniteLocallyFreeBicommutativeHopfAlgCat R :=
    E.rightOp.inverse.obj (op (E.functor.obj (op H)))
  let v : U ≅ H :=
    { hom := u.hom.unop
      inv := u.inv.unop
      hom_inv_id := hiu
      inv_hom_id := hii }
  have hnat : E.rightOp.inverse.map f₀.op = v.hom ≫ g ≫ v.inv := by
    calc E.rightOp.inverse.map f₀.op
        = (E.inverse.map (E.functor.map g.op)).unop := rfl
      _ = (E.inverse.map (E.functor.map g.op)).unop ≫ (v.hom ≫ v.inv) := by
          rw [v.hom_inv_id]
          exact (Category.comp_id _).symm
      _ = ((E.inverse.map (E.functor.map g.op)).unop ≫ v.hom) ≫ v.inv := by
          rw [Category.assoc]
      _ = (v.hom ≫ g) ≫ v.inv := by rw [← hunop]
      _ = v.hom ≫ g ≫ v.inv := by rw [Category.assoc]
  let dH := FiniteLocallyFreeBicommutativeHopfAlgCat.dual H
  let dG : dH ⟶ dH := (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := R)).map g.op
  have hdG : dG = (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      ((WithConv.toConv (BialgHom.id R dH) ^ n).ofConv) : dH ⟶ dH) := by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    change FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        ((FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := R)).map g.op) =
      (WithConv.toConv (BialgHom.id R (ConvolutionDual R H)) ^ n).ofConv
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualFunctor_map]
    exact convolutionDual_map_convPow_id R H n
  let isoHopf : dH ≅ FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.obj (op U) :=
    (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := R)).mapIso v.op
  let isoSch := E.functor.mapIso isoHopf.op
  have hd_map : D.map f₀.op = isoSch.hom ≫ E.functor.map dG.op ≫ isoSch.inv := by
    change E.functor.map ((FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := R)).map
      (E.rightOp.inverse.map f₀.op).op).op =
      E.functor.map isoHopf.hom.op ≫ E.functor.map dG.op ≫ E.functor.map isoHopf.inv.op
    have hcomp1 : (E.rightOp.inverse.map f₀.op).op = v.inv.op ≫ g.op ≫ v.hom.op := by
      rw [hnat, op_comp, op_comp, Category.assoc]
    rw [hcomp1, Functor.map_comp, Functor.map_comp,
      op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
    rfl
  have hdG_flf : flfHomToOver R (E.functor.map dG.op) =
      flfHomToOver R (E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
        ((WithConv.toConv (BialgHom.id R dH) ^ n).ofConv)).op) :=
    congrArg (fun k : dH ⟶ dH ↦ flfHomToOver R (E.functor.map k.op)) hdG
  have hdG_spec : flfHomToOver R (E.functor.map dG.op) =
      𝟙 (E.functor.obj (op dH)).obj.obj.X ^ (n : ℤ) :=
    hdG_flf.trans (functorObj_zpow_hom_left R dH n)
  have hcomp_eq : flfHomToOver R (D.map f₀.op) =
      flfHomToOver R isoSch.hom ≫ flfHomToOver R (E.functor.map dG.op) ≫
        flfHomToOver R isoSch.inv := by
    rw [flf_over_of_eq R hd_map, flf_comp_over, flf_comp_over]
  rw [hcomp_eq, hdG_spec]
  let eY := flfOverIso R isoSch
  have : IsMonHom eY.hom := flfHomToOver_isMonHom R isoSch.hom
  have : IsMonHom eY.inv := flfHomToOver_isMonHom R isoSch.inv
  exact BarsottiTateGroup.zpow_self_conj_of_iso_symm eY (n : ℤ)

private lemma cartierDual_map_zpow_self (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R)))
    (n : ℕ) :
    flfHomToOver R ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map
        (FiniteFlatCommGroupScheme.homMk (by
          let _ : IsMonHom (𝟙 G.toOver ^ (n : ℤ)) :=
            BarsottiTateGroup.isMonHom_zpow_self G.toOver (n : ℤ)
          exact Grp.homMk (𝟙 G.toOver ^ (n : ℤ))))).op) =
      𝟙 ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
        ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj G)).obj.obj.X) ^ (n : ℤ) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let G_aff := (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj G
  let H := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G_aff
  let e : E.functor.obj (op H) ≅ G_aff := E.counitIso.app G_aff
  let g := FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
    ((WithConv.toConv (BialgHom.id R H) ^ n).ofConv)
  let f₀ : E.functor.obj (op H) ⟶ E.functor.obj (op H) := E.functor.map g.op
  let _ : IsMonHom (𝟙 G.toOver ^ (n : ℤ)) :=
    BarsottiTateGroup.isMonHom_zpow_self G.toOver (n : ℤ)
  let f : G_aff ⟶ G_aff :=
    (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map
      (FiniteFlatCommGroupScheme.homMk (Grp.homMk (𝟙 G.toOver ^ (n : ℤ))))
  have hf₀ : flfHomToOver R f₀ = 𝟙 (E.functor.obj (op H)).obj.obj.X ^ (n : ℤ) :=
    functorObj_zpow_hom_left R H n
  have hf : f = e.inv ≫ f₀ ≫ e.hom := by
    apply flf_hom_ext_over
    rw [flf_comp_over, flf_comp_over, hf₀]
    let eX := flfOverIso R e
    have : IsMonHom eX.hom := flfHomToOver_isMonHom R e.hom
    have : IsMonHom eX.inv := flfHomToOver_isMonHom R e.inv
    exact (BarsottiTateGroup.zpow_self_conj_of_iso eX (n : ℤ)).symm
  let D := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R
  have hd : D.map f.op = D.map e.hom.op ≫ D.map f₀.op ≫ D.map e.inv.op := by
    rw [hf, op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
  have hd_eq : flfHomToOver R (D.map f.op) =
      flfHomToOver R (D.map e.hom.op) ≫ flfHomToOver R (D.map f₀.op) ≫
        flfHomToOver R (D.map e.inv.op) := by
    rw [flf_over_of_eq R hd, flf_comp_over, flf_comp_over]
  rw [hd_eq, cartierDual_functorObj_zpow R H n]
  let de := D.mapIso e.op
  let eZ := flfOverIso R de.symm
  have : IsMonHom eZ.hom := flfHomToOver_isMonHom R de.inv
  have : IsMonHom eZ.inv := flfHomToOver_isMonHom R de.hom
  exact BarsottiTateGroup.zpow_self_conj_of_iso eZ (n : ℤ)

private lemma grpOver_zero_hom_hom {S : Scheme.{u}} (A B : Grp (Over S)) :
    (0 : A ⟶ B).hom.hom = (1 : A.X ⟶ B.X) := by
  let T := Grp.trivial (Over S)
  have h0 : (0 : A ⟶ B) = (0 : A ⟶ T) ≫ (0 : T ⟶ B) := by rw [zero_comp]
  have h1 : (0 : A ⟶ T).hom.hom = CartesianMonoidalCategory.toUnit A.X :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have h2 : (0 : T ⟶ B).hom.hom = η[B.X] := by
    have h := IsMonHom.one_hom (f := (0 : T ⟶ B).hom.hom)
    let g0 : T.X ⟶ B.X := (0 : T ⟶ B).hom.hom
    have hη : (η[T.X] : T.X ⟶ T.X) = 𝟙 T.X := CartesianMonoidalCategory.toUnit_unique _ _
    have hid : (𝟙 T.X : T.X ⟶ T.X) ≫ g0 = g0 := Category.id_comp _
    have heq : (η[T.X] : T.X ⟶ T.X) ≫ g0 = g0 := (congrArg (· ≫ g0) hη).trans hid
    exact heq.symm.trans h
  have hcomp : (CartesianMonoidalCategory.toUnit A.X : A.X ⟶ T.X) ≫
      (η[B.X] : T.X ⟶ B.X) = (1 : A.X ⟶ B.X) := by
    let f0 : A.X ⟶ T.X := CartesianMonoidalCategory.toUnit A.X
    have hone : (η[B.X] : T.X ⟶ B.X) = (1 : T.X ⟶ B.X) := MonObj.one_eq_one B.X
    exact (congrArg (f0 ≫ ·) hone).trans (MonObj.comp_one f0)
  rw [h0, Grp.comp_hom_hom, h1, h2]
  exact hcomp

private lemma grpOver_zero_eq_of_hom_hom {S : Scheme.{u}} {A : Grp (Over S)} {f : A ⟶ A}
    (hf : f.hom.hom = (1 : A.X ⟶ A.X)) : f = 0 := by
  ext1
  exact hf.trans (grpOver_zero_hom_hom A A).symm

private lemma flf_toAffine_homMk_zero
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map
      (FiniteFlatCommGroupScheme.homMk (0 : Grp.mk G.toOver ⟶ Grp.mk G.toOver)) = 0 := by
  apply (Functor.FullyFaithful.ofFullyFaithful
    (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R)).map_injective
  rw [Functor.map_zero]
  rfl

/-- Cartier dual of a Barsotti–Tate group over `Spec (.of R)`. The `n`-th level is the Cartier
dual `G[p^n]^D`, transitions reverse `proj` into `incl` and `incl` into `proj`. -/
def BarsottiTateGroup.dual {p : ℕ}
    (G : BarsottiTateGroup (Spec (CommRingCat.of R)) p) :
    BarsottiTateGroup (Spec (CommRingCat.of R)) p where
  height := G.height
  level n := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
    (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n)))
  incl n := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
    ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.proj n)).op)
  proj n := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
    ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.incl n)).op)
  finrank_level n s := by
    change ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
        (G.level n))).obj.obj.X.hom).finrank s = p ^ (G.height * n)
    rw [congrFun (FiniteLocallyFreeCommAffineGroupSchemeCat.finrank_cartierDual R _) s]
    exact G.finrank_level n s
  killed_by_pow n := by
    let _ : IsMonHom (𝟙 (G.level n).toOver ^ ((p ^ n : ℕ) : ℤ)) :=
      BarsottiTateGroup.isMonHom_zpow_self (G.level n).toOver ((p ^ n : ℕ) : ℤ)
    have hpow := G.killed_by_pow n
    rw [← Nat.cast_pow] at hpow
    have hpow' : FiniteFlatCommGroupScheme.homMk
        (Grp.homMk (𝟙 (G.level n).toOver ^ ((p ^ n : ℕ) : ℤ))) =
        FiniteFlatCommGroupScheme.homMk
          (0 : Grp.mk (G.level n).toOver ⟶ Grp.mk (G.level n).toOver) := by
      apply FiniteFlatCommGroupScheme.hom_ext
      exact grpOver_zero_eq_of_hom_hom hpow
    have hcd := cartierDual_map_zpow_self R (G.level n) (p ^ n)
    rw [hpow', flf_toAffine_homMk_zero R (G.level n), op_zero, Functor.map_zero] at hcd
    let X := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))
    change flfHomToOver R (0 : X ⟶ X) = 𝟙 X.obj.obj.X ^ ((p ^ n : ℕ) : ℤ) at hcd
    have hzero : flfHomToOver R (0 : X ⟶ X) = 1 := by
      have hmz : (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R).map (0 : X ⟶ X) = 0 :=
        Functor.map_zero (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R) X X
      have hm := BarsottiTateGroup.grpOverHom_eq hmz
      change flfHomToOver R (0 : X ⟶ X) = (0 : X.obj.obj ⟶ X.obj.obj).hom.hom at hm
      rw [hm, grpOver_zero_hom_hom]
    have hX : 𝟙 X.obj.obj.X ^ ((p : ℤ) ^ n) = 1 := by
      rw [← Nat.cast_pow, ← hcd, hzero]
    let eIso := (FiniteFlatCommGroupScheme.fromAffineCompToGrpIso (CommRingCat.of R)).app X
    let eX : ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj X).toOver ≅
        X.obj.obj.X :=
      { hom := eIso.hom.hom.hom
        inv := eIso.inv.hom.hom
        hom_inv_id := BarsottiTateGroup.grpOverHom_eq eIso.hom_inv_id
        inv_hom_id := BarsottiTateGroup.grpOverHom_eq eIso.inv_hom_id }
    have : IsMonHom eX.hom := eIso.hom.hom.isMonHom_hom
    have : IsMonHom eX.inv := eIso.inv.hom.isMonHom_hom
    rw [← BarsottiTateGroup.zpow_self_conj_of_iso_symm eX ((p : ℤ) ^ n), hX,
      MonObj.one_comp, MonObj.comp_one]
  incl_comp_proj n := by
    rw [← Grp.comp_hom_hom, ← FiniteFlatCommGroupScheme.comp_hom, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← Functor.map_comp]
    let _ : IsMonHom (𝟙 (G.level n).toOver ^ (p : ℤ)) :=
      BarsottiTateGroup.isMonHom_zpow_self (G.level n).toOver (p : ℤ)
    have hcomp : G.incl n ≫ G.proj n =
        FiniteFlatCommGroupScheme.homMk (Grp.homMk (𝟙 (G.level n).toOver ^ (p : ℤ))) := by
      apply FiniteFlatCommGroupScheme.hom_ext
      apply Grp.hom_ext
      exact G.incl_comp_proj n
    rw [hcomp]
    exact cartierDual_map_zpow_self R (G.level n) p
  proj_comp_incl n := by
    rw [← Grp.comp_hom_hom, ← FiniteFlatCommGroupScheme.comp_hom, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← Functor.map_comp]
    let _ : IsMonHom (𝟙 (G.level (n + 1)).toOver ^ (p : ℤ)) :=
      BarsottiTateGroup.isMonHom_zpow_self (G.level (n + 1)).toOver (p : ℤ)
    have hcomp : G.proj n ≫ G.incl n =
        FiniteFlatCommGroupScheme.homMk (Grp.homMk (𝟙 (G.level (n + 1)).toOver ^ (p : ℤ))) := by
      apply FiniteFlatCommGroupScheme.hom_ext
      apply Grp.hom_ext
      exact G.proj_comp_incl n
    rw [hcomp]
    exact cartierDual_map_zpow_self R (G.level (n + 1)) p

@[simp]
theorem BarsottiTateGroup.dual_height {p : ℕ}
    (G : BarsottiTateGroup (Spec (CommRingCat.of R)) p) :
    (G.dual R).height = G.height := by
  dsimp [BarsottiTateGroup.dual]

@[simp]
theorem BarsottiTateGroup.dual_level {p : ℕ}
    (G : BarsottiTateGroup (Spec (CommRingCat.of R)) p) (n : ℕ) :
    (G.dual R).level n = (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
      (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
        ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))) := by
  dsimp [BarsottiTateGroup.dual]

@[simp]
theorem BarsottiTateGroup.dual_incl {p : ℕ}
    (G : BarsottiTateGroup (Spec (CommRingCat.of R)) p) (n : ℕ) :
    (G.dual R).incl n =
      eqToHom (G.dual_level R n) ≫
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
            ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.proj n)).op) ≫
        eqToHom (G.dual_level R (n + 1)).symm := by
  have h : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.proj n)).op) =
      eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))) = _) ≫
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
            ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.proj n)).op) ≫
        eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
          (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
            ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
              (G.level (n + 1)))) = _) := by simp
  exact h

@[simp]
theorem BarsottiTateGroup.dual_proj {p : ℕ}
    (G : BarsottiTateGroup (Spec (CommRingCat.of R)) p) (n : ℕ) :
    (G.dual R).proj n =
      eqToHom (G.dual_level R (n + 1)) ≫
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
            ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.incl n)).op) ≫
        eqToHom (G.dual_level R n).symm := by
  have h : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.incl n)).op) =
      eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
            (G.level (n + 1)))) = _) ≫
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
            ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.incl n)).op) ≫
        eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
          (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
            ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))) = _) := by
    simp
  exact h

/-- Double Cartier duality isomorphism `G ≅ G.dual.dual` for any Barsotti–Tate group over
`Spec (.of R)`. -/
def BarsottiTateGroup.dualDualIso {p : ℕ}
    (G : BarsottiTateGroup (Spec (CommRingCat.of R)) p) :
    G ≅ (G.dual R).dual R where
  hom :=
    { levelMap n :=
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
            ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))).hom
      comm_incl n := by
        dsimp [BarsottiTateGroup.dual]
        rw [FiniteFlatCommGroupScheme.toAffine_map_fromAffine_map]
        conv_rhs =>
          rw [← FiniteFlatCommGroupScheme.fromAffine_map_toAffine_map (CommRingCat.of R) (G.incl n)]
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso_hom_naturality
          R _).symm
      comm_proj n := by
        dsimp [BarsottiTateGroup.dual]
        rw [FiniteFlatCommGroupScheme.toAffine_map_fromAffine_map]
        conv_rhs =>
          rw [← FiniteFlatCommGroupScheme.fromAffine_map_toAffine_map (CommRingCat.of R) (G.proj n)]
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso_hom_naturality
          R _).symm }
  inv :=
    { levelMap n :=
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
            ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))).inv
      comm_incl n := by
        dsimp [BarsottiTateGroup.dual]
        rw [FiniteFlatCommGroupScheme.toAffine_map_fromAffine_map]
        conv_lhs =>
          rw [← FiniteFlatCommGroupScheme.fromAffine_map_toAffine_map (CommRingCat.of R) (G.incl n)]
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        let D := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R
        let fAff := (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.incl n)
        have hnat :=
          FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso_hom_naturality R fAff
        let eG := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))
        let eH := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level (n + 1)))
        calc eG.inv ≫ fAff
            = eG.inv ≫ fAff ≫ (eH.hom ≫ eH.inv) := by rw [eH.hom_inv_id, Category.comp_id]
          _ = eG.inv ≫ (fAff ≫ eH.hom) ≫ eH.inv := by rw [Category.assoc]
          _ = eG.inv ≫ (eG.hom ≫ D.map (D.map fAff.op).op) ≫ eH.inv := by rw [hnat]
          _ = (eG.inv ≫ eG.hom) ≫ D.map (D.map fAff.op).op ≫ eH.inv := by
              simp only [Category.assoc]
          _ = D.map (D.map fAff.op).op ≫ eH.inv := by rw [eG.inv_hom_id, Category.id_comp]
      comm_proj n := by
        dsimp [BarsottiTateGroup.dual]
        rw [FiniteFlatCommGroupScheme.toAffine_map_fromAffine_map]
        conv_lhs =>
          rw [← FiniteFlatCommGroupScheme.fromAffine_map_toAffine_map (CommRingCat.of R) (G.proj n)]
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        let D := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R
        let fAff := (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (G.proj n)
        have hnat :=
          FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso_hom_naturality R fAff
        let eG := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level (n + 1)))
        let eH := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))
        calc eG.inv ≫ fAff
            = eG.inv ≫ fAff ≫ (eH.hom ≫ eH.inv) := by rw [eH.hom_inv_id, Category.comp_id]
          _ = eG.inv ≫ (fAff ≫ eH.hom) ≫ eH.inv := by rw [Category.assoc]
          _ = eG.inv ≫ (eG.hom ≫ D.map (D.map fAff.op).op) ≫ eH.inv := by rw [hnat]
          _ = (eG.inv ≫ eG.hom) ≫ D.map (D.map fAff.op).op ≫ eH.inv := by
              simp only [Category.assoc]
          _ = D.map (D.map fAff.op).op ≫ eH.inv := by rw [eG.inv_hom_id, Category.id_comp] }
  hom_inv_id := by
    apply BTHom.ext
    funext n
    let e := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))
    have h : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map e.hom ≫
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map e.inv =
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          (𝟙 ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))) := by
      rw [← (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map_comp, Iso.hom_inv_id]
    refine h.trans ?_
    rw [← (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map_id,
      FiniteFlatCommGroupScheme.fromAffine_map_toAffine_map]
    rfl
  inv_hom_id := by
    apply BTHom.ext
    funext n
    let e := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))
    have h : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map e.inv ≫
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map e.hom =
        𝟙 ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
          (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
            (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
              ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))))) := by
      rw [← (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map_comp, Iso.inv_hom_id,
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map_id]
    exact h

/-- At each level `n`, `(G.dualDualIso R).hom` is the canonical Cartier biduality isomorphism. -/
@[simp]
theorem BarsottiTateGroup.dualDualIso_hom_levelMap {p : ℕ}
    (G : BarsottiTateGroup (Spec (CommRingCat.of R)) p) (n : ℕ) :
    (G.dualDualIso R).hom.levelMap n =
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))).hom ≫
        eqToHom (by simp only [BarsottiTateGroup.dual_level,
          FiniteFlatCommGroupScheme.toAffine_obj_fromAffine_obj]) := by
  dsimp [BarsottiTateGroup.dualDualIso]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eqToHom_refl _ _).symm)

/-- At each level `n`, `(G.dualDualIso R).inv` is the inverse Cartier biduality isomorphism. -/
@[simp]
theorem BarsottiTateGroup.dualDualIso_inv_levelMap {p : ℕ}
    (G : BarsottiTateGroup (Spec (CommRingCat.of R)) p) (n : ℕ) :
    (G.dualDualIso R).inv.levelMap n =
      eqToHom (by simp only [BarsottiTateGroup.dual_level,
        FiniteFlatCommGroupScheme.toAffine_obj_fromAffine_obj]) ≫
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso R
            ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj (G.level n))).inv := by
  dsimp [BarsottiTateGroup.dualDualIso]
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (eqToHom_refl _ _).symm)

end AffineDualityAndCanonicalExamples

end BarsottiTate

end MessingCrystal
