module

public import PaperLib.Algebra.Order.LatticeGroup.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Hom.Lattice

/-!
# Strong Order Units, Lattice-Group Homomorphisms, and Half-Commutativity

This module develops strong order units (`Order.IsStrongOrderUnit`) and their five-way
characterization in additive lattice-ordered groups, preservation of positive/negative parts and
absolute values by `LatticeHomClass` morphisms, bundled additive lattice-monoid and $\ell$-group
homomorphisms (`LatticeAddMonoidHom`) together with their constructors and universal binary and
indexed product properties, and the two-divisible half-commutativity equivalence
(`half_commutativity_tfae`).

## Main declarations

- `Order.IsStrongOrderUnit`, `Order.isStrongOrderUnit_tfae`, `Order.IsStrongOrderUnit.pos`,
  `Order.IsStrongOrderUnit.map_surjective`: strong order units, five-way `List.TFAE`
  characterization, strict positivity in nontrivial $\ell$-groups, and preservation under surjective
  lattice-group homomorphisms.
- `LatticeHomClass.map_posPart`, `LatticeHomClass.map_negPart`, `LatticeHomClass.map_abs`:
  preservation of `·⁺`, `·⁻`, and `|·|` by lattice-preserving additive homomorphisms.
- `LatticeAddMonoidHom`, `LatticeAddMonoidHom.ofMapSup`, `LatticeAddMonoidHom.ofMapPosPart`,
  `LatticeAddMonoidHom.toOrderAddMonoidIso`, `OrderAddMonoidIso.toLatticeAddMonoidHom`,
  `LatticeAddMonoidHom.prodEquiv`, `LatticeAddMonoidHom.piEquiv`: bundled $\ell$-group
  homomorphisms, group-theoretic constructors, isomorphism bridges, and universal product
  equivalences.
- `half_commutativity_tfae`, `add_comm_of_surjective_two_nsmul_of_half_le`: two-divisible
  half-commutativity equivalence and integer/rational divisibility witnesses.
-/

@[expose] public section

namespace Order

/-- An element `u` of a lattice-ordered additive group `G` is a *strong order unit* if `0 ≤ u` and
every `g : G` satisfies `|g| ≤ n • u` for some `n : ℕ`. -/
def IsStrongOrderUnit {G : Type*} [AddGroup G] [Lattice G] (u : G) : Prop :=
  0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, |g| ≤ n • u

/-- Definitional equality unfolding `Order.IsStrongOrderUnit`. -/
lemma isStrongOrderUnit_def {G : Type*} [AddGroup G] [Lattice G] (u : G) :
    IsStrongOrderUnit u = (0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, |g| ≤ n • u) := rfl

/-- Unfolding characterization of `Order.IsStrongOrderUnit`. -/
@[simp, grind =] theorem isStrongOrderUnit_iff {G : Type*} [AddGroup G] [Lattice G] {u : G} :
    IsStrongOrderUnit u ↔ 0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, |g| ≤ n • u := Iff.rfl

/-- Every strong order unit is nonnegative. -/
theorem IsStrongOrderUnit.nonneg {G : Type*} [AddGroup G] [Lattice G] {u : G}
    (hu : IsStrongOrderUnit u) : 0 ≤ u := hu.1

section LGroupUnits

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]

/-- Symmetric interval characterization of `Order.IsStrongOrderUnit`. -/
theorem isStrongOrderUnit_iff_neg_nsmul_le_and_le {u : G} :
    IsStrongOrderUnit u ↔ 0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, -(n • u) ≤ g ∧ g ≤ n • u :=
  ⟨fun ⟨hu0, h⟩ ↦ ⟨hu0, fun g ↦ let ⟨n, hn⟩ := h g
    ⟨n, neg_le.mpr ((neg_le_abs g).trans hn), (le_abs_self g).trans hn⟩⟩,
   fun ⟨hu0, h⟩ ↦ ⟨hu0, fun g ↦ let ⟨n, h1, h2⟩ := h g; ⟨n, sup_le h2 (neg_le.mp h1)⟩⟩⟩

/-- Upper-bound characterization of `Order.IsStrongOrderUnit`. -/
theorem isStrongOrderUnit_iff_exists_le {u : G} :
    IsStrongOrderUnit u ↔ 0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, g ≤ n • u := by
  rw [isStrongOrderUnit_iff_neg_nsmul_le_and_le]
  refine ⟨fun ⟨hu0, h⟩ ↦ ⟨hu0, fun g ↦ let ⟨n, _, hn⟩ := h g; ⟨n, hn⟩⟩,
    fun ⟨hu0, h⟩ ↦ ⟨hu0, fun g ↦ ?_⟩⟩
  obtain ⟨n₁, hn₁⟩ := h g; obtain ⟨n₂, hn₂⟩ := h (-g)
  exact ⟨max n₁ n₂, neg_le.mp (hn₂.trans (nsmul_le_nsmul_left hu0 (le_max_right n₁ n₂))),
    hn₁.trans (nsmul_le_nsmul_left hu0 (le_max_left n₁ n₂))⟩

/-- Positive-multiple characterization of `Order.IsStrongOrderUnit`. -/
theorem isStrongOrderUnit_iff_exists_pos_nsmul {u : G} :
    IsStrongOrderUnit u ↔ 0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, 1 ≤ n ∧ g ≤ n • u := by
  rw [isStrongOrderUnit_iff_exists_le]
  refine ⟨fun ⟨hu0, h⟩ ↦ ⟨hu0, fun g ↦ ?_⟩,
    fun ⟨hu0, h⟩ ↦ ⟨hu0, fun g ↦ let ⟨n, _, hn⟩ := h g; ⟨n, hn⟩⟩⟩
  obtain ⟨n, hn⟩ := h g
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [zero_nsmul] at hn
    exact ⟨1, le_rfl, hn.trans (by rwa [one_nsmul])⟩
  · exact ⟨n, hpos, hn⟩

/-- Positive-cone characterization of `Order.IsStrongOrderUnit`. -/
theorem isStrongOrderUnit_iff_nonneg {u : G} :
    IsStrongOrderUnit u ↔ 0 ≤ u ∧ ∀ g : G, 0 ≤ g → ∃ n : ℕ, g ≤ n • u := by
  rw [isStrongOrderUnit_iff_exists_le]
  refine ⟨fun ⟨hu0, h⟩ ↦ ⟨hu0, fun g _ ↦ h g⟩, fun ⟨hu0, h⟩ ↦ ⟨hu0, fun g ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := h g⁺ (posPart_nonneg g)
  exact ⟨n, (le_posPart g).trans hn⟩

/-- Five-way equivalence of `Order.IsStrongOrderUnit` characterizations in an $\ell$-group. -/
theorem isStrongOrderUnit_tfae (u : G) :
    [IsStrongOrderUnit u,
     0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, g ≤ n • u,
     0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, 1 ≤ n ∧ g ≤ n • u,
     0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, -(n • u) ≤ g ∧ g ≤ n • u,
     0 ≤ u ∧ ∀ g : G, 0 ≤ g → ∃ n : ℕ, g ≤ n • u].TFAE := by
  tfae_have 1 ↔ 2 := isStrongOrderUnit_iff_exists_le
  tfae_have 1 ↔ 3 := isStrongOrderUnit_iff_exists_pos_nsmul
  tfae_have 1 ↔ 4 := isStrongOrderUnit_iff_neg_nsmul_le_and_le
  tfae_have 1 ↔ 5 := isStrongOrderUnit_iff_nonneg
  tfae_finish

/-- In a nontrivial additive $\ell$-group, `0` is never a strong order unit. -/
theorem not_isStrongOrderUnit_zero [Nontrivial G] : ¬ IsStrongOrderUnit (0 : G) := by
  rintro ⟨_, h⟩
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨n, hn⟩ := h g
  rw [nsmul_zero] at hn
  have habs0 : |g| = 0 := le_antisymm hn (abs_nonneg g)
  exact hg (le_antisymm ((le_abs_self g).trans habs0.le)
    (neg_nonpos.mp ((neg_le_abs g).trans habs0.le)))

/-- In a nontrivial additive $\ell$-group, every strong order unit is strictly positive. -/
theorem IsStrongOrderUnit.pos [Nontrivial G] {u : G} (hu : IsStrongOrderUnit u) : 0 < u :=
  lt_of_le_of_ne hu.1 fun h0 ↦ not_isStrongOrderUnit_zero (h0 ▸ hu)

end LGroupUnits

/-- `1 : ℤ` is a strong order unit of `ℤ`. -/
theorem isStrongOrderUnit_one_int : IsStrongOrderUnit (1 : ℤ) :=
  ⟨by decide, fun g ↦ ⟨g.natAbs, by simp [Int.natCast_natAbs]⟩⟩

/-- `0 : ℤ` is not a strong order unit of `ℤ`. -/
theorem not_isStrongOrderUnit_zero_int : ¬ IsStrongOrderUnit (0 : ℤ) :=
  not_isStrongOrderUnit_zero

/-- `-1 : ℤ` is not a strong order unit of `ℤ`. -/
theorem not_isStrongOrderUnit_neg_one_int : ¬ IsStrongOrderUnit (-1 : ℤ) := by
  rintro ⟨h0, _⟩; omega

end Order

section LatticeHomPreservation

variable {F G H : Type*} [AddGroup G] [Lattice G] [AddGroup H] [Lattice H]
  [FunLike F G H] [AddMonoidHomClass F G H] [LatticeHomClass F G H]

/-- Any morphism in `AddMonoidHomClass` and `LatticeHomClass` preserves positive parts. -/
@[simp] theorem LatticeHomClass.map_posPart (f : F) (x : G) : f x⁺ = (f x)⁺ := by
  rw [posPart_def, posPart_def, map_sup, map_zero]

/-- Any morphism in `AddMonoidHomClass` and `LatticeHomClass` preserves negative parts. -/
@[simp] theorem LatticeHomClass.map_negPart (f : F) (x : G) : f x⁻ = (f x)⁻ := by
  rw [negPart_def, negPart_def, map_sup, map_neg, map_zero]

/-- Any morphism in `AddMonoidHomClass` and `LatticeHomClass` preserves absolute values. -/
theorem LatticeHomClass.map_abs (f : F) (x : G) : f |x| = |f x| := by
  rw [abs, abs, map_sup, map_neg]

export LatticeHomClass (map_posPart map_negPart)

/-- Surjective lattice-preserving additive homomorphisms preserve `Order.IsStrongOrderUnit`. -/
theorem Order.IsStrongOrderUnit.map_surjective {u : G} (hu : Order.IsStrongOrderUnit u) (f : F)
    (hf : Function.Surjective f) : Order.IsStrongOrderUnit (f u) := by
  refine ⟨by simpa using OrderHomClass.mono f hu.1, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨n, hn⟩ := hu.2 x
  exact ⟨n, by simpa [← LatticeHomClass.map_abs] using OrderHomClass.mono f hn⟩

end LatticeHomPreservation

/-- Bundled homomorphism of additive lattice-ordered monoids and groups, preserving `0`, `+`, `⊔`,
and `⊓`. -/
structure LatticeAddMonoidHom (G H : Type*) [AddZeroClass G] [Lattice G]
    [AddZeroClass H] [Lattice H] extends G →+ H, LatticeHom G H

attribute [nolint docBlame] LatticeAddMonoidHom.toLatticeHom

namespace LatticeAddMonoidHom

section Basic

variable {G H : Type*} [AddZeroClass G] [Lattice G] [AddZeroClass H] [Lattice H]

/-- `FunLike` instance for `LatticeAddMonoidHom`. -/
instance instFunLike : FunLike (LatticeAddMonoidHom G H) G H where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `LatticeAddMonoidHom`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (LatticeAddMonoidHom G H) G H where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- `SupHomClass` instance for `LatticeAddMonoidHom`. -/
instance instSupHomClass : SupHomClass (LatticeAddMonoidHom G H) G H where map_sup f := f.map_sup'

/-- `InfHomClass` instance for `LatticeAddMonoidHom`. -/
instance instInfHomClass : InfHomClass (LatticeAddMonoidHom G H) G H where map_inf f := f.map_inf'

/-- `LatticeHomClass` instance for `LatticeAddMonoidHom`. -/
instance instLatticeHomClass : LatticeHomClass (LatticeAddMonoidHom G H) G H where

/-- Extensionality for `LatticeAddMonoidHom`. -/
@[ext] theorem ext {f g : LatticeAddMonoidHom G H} (h : ∀ x : G, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of the underlying `AddMonoidHom` of a `LatticeAddMonoidHom`. -/
@[simp, grind =] lemma toAddMonoidHom_apply (f : LatticeAddMonoidHom G H) (x : G) :
    f.toAddMonoidHom x = f x := rfl

/-- Evaluation of the underlying `LatticeHom` of a `LatticeAddMonoidHom`. -/
@[simp, grind =] lemma toLatticeHom_apply (f : LatticeAddMonoidHom G H) (x : G) :
    f.toLatticeHom x = f x := rfl

/-- Evaluation of a `LatticeAddMonoidHom` constructed via `LatticeAddMonoidHom.mk`. -/
@[simp, grind =] lemma mk_apply (f : G →+ H) (hsup : ∀ a b : G, f (a ⊔ b) = f a ⊔ f b)
    (hinf : ∀ a b : G, f (a ⊓ b) = f a ⊓ f b) (x : G) :
    (LatticeAddMonoidHom.mk f hsup hinf) x = f x := rfl

variable (G) in
/-- Identity `LatticeAddMonoidHom` on `G`. -/
def id : LatticeAddMonoidHom G G := ⟨AddMonoidHom.id G, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Evaluation of `LatticeAddMonoidHom.id G` on an element `x`. -/
@[simp, grind =] lemma id_apply (x : G) : LatticeAddMonoidHom.id G x = x := rfl

/-- Composition of `LatticeAddMonoidHom`s. -/
def comp {K : Type*} [AddZeroClass K] [Lattice K]
    (g : LatticeAddMonoidHom H K) (f : LatticeAddMonoidHom G H) : LatticeAddMonoidHom G K :=
  ⟨g.toAddMonoidHom.comp f.toAddMonoidHom, fun x y ↦ by simp, fun x y ↦ by simp⟩

/-- Evaluation of a composite `g.comp f` of `LatticeAddMonoidHom`s. -/
@[simp, grind =] lemma comp_apply {K : Type*} [AddZeroClass K] [Lattice K]
    (g : LatticeAddMonoidHom H K) (f : LatticeAddMonoidHom G H) (x : G) :
    (g.comp f) x = g (f x) := rfl

/-- Left identity law for `LatticeAddMonoidHom.comp`. -/
@[simp, grind =] lemma id_comp (f : LatticeAddMonoidHom G H) :
    (LatticeAddMonoidHom.id H).comp f = f := ext fun _ ↦ rfl

/-- Right identity law for `LatticeAddMonoidHom.comp`. -/
@[simp, grind =] lemma comp_id (f : LatticeAddMonoidHom G H) :
    f.comp (LatticeAddMonoidHom.id G) = f := ext fun _ ↦ rfl

/-- Associativity of `LatticeAddMonoidHom.comp`. -/
lemma comp_assoc {K L : Type*} [AddZeroClass K] [Lattice K] [AddZeroClass L] [Lattice L]
    (h : LatticeAddMonoidHom K L) (g : LatticeAddMonoidHom H K) (f : LatticeAddMonoidHom G H) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Every bijective `LatticeAddMonoidHom` upgrades to an `OrderAddMonoidIso` (`G ≃+o H`). -/
noncomputable def toOrderAddMonoidIso (f : LatticeAddMonoidHom G H) (hf : Function.Bijective f) :
    G ≃+o H where
  toAddEquiv := AddEquiv.ofBijective f.toAddMonoidHom hf
  map_le_map_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← sup_eq_right, ← sup_eq_right (a := a), ← map_sup f, hf.injective.eq_iff]

/-- Evaluation of `f.toOrderAddMonoidIso hf` agrees with `f`. -/
@[simp, grind =] lemma toOrderAddMonoidIso_apply (f : LatticeAddMonoidHom G H)
    (hf : Function.Bijective f) (x : G) : f.toOrderAddMonoidIso hf x = f x := rfl

end Basic

section GroupConstructors

variable {G H : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  [AddGroup H] [Lattice H] [AddLeftMono H] [AddRightMono H]

/-- An additive homomorphism between $\ell$-groups preserving `⊔` automatically preserves `⊓`. -/
def ofMapSup (f : G →+ H) (hsup : ∀ a b : G, f (a ⊔ b) = f a ⊔ f b) : LatticeAddMonoidHom G H :=
  LatticeAddMonoidHom.mk f hsup fun a b ↦ by
    change f (a ⊓ b) = f a ⊓ f b
    exact neg_injective (by rw [← map_neg, neg_inf, hsup, map_neg, map_neg, neg_inf])

/-- Evaluation of `ofMapSup f hsup` agrees with `f`. -/
@[simp, grind =] lemma ofMapSup_apply (f : G →+ H) (hsup : ∀ a b : G, f (a ⊔ b) = f a ⊔ f b)
    (x : G) : ofMapSup f hsup x = f x := rfl

/-- An additive homomorphism between $\ell$-groups preserving `·⁺` automatically preserves `⊔`
and `⊓`. -/
def ofMapPosPart (f : G →+ H) (hpos : ∀ x : G, f x⁺ = (f x)⁺) : LatticeAddMonoidHom G H :=
  ofMapSup f fun a b ↦ by
    have hab : a ⊔ b = (a - b)⁺ + b := by rw [posPart_def, sup_add, sub_add_cancel, zero_add]
    have hfab : f a ⊔ f b = (f a - f b)⁺ + f b := by
      rw [posPart_def, sup_add, sub_add_cancel, zero_add]
    rw [hab, map_add, hpos, map_sub, hfab]

/-- Evaluation of `ofMapPosPart f hpos` agrees with `f`. -/
@[simp, grind =] lemma ofMapPosPart_apply (f : G →+ H) (hpos : ∀ x : G, f x⁺ = (f x)⁺) (x : G) :
    ofMapPosPart f hpos x = f x := rfl

end GroupConstructors

section ProdAndPi

variable {G H K : Type*} [AddZeroClass G] [Lattice G] [AddZeroClass H] [Lattice H]
  [AddZeroClass K] [Lattice K]

variable (G H) in
/-- First coordinate projection `G × H → G` as a `LatticeAddMonoidHom`. -/
def fst : LatticeAddMonoidHom (G × H) G := ⟨AddMonoidHom.fst G H, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable (G H) in
/-- Second coordinate projection `G × H → H` as a `LatticeAddMonoidHom`. -/
def snd : LatticeAddMonoidHom (G × H) H := ⟨AddMonoidHom.snd G H, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable (G H) in
/-- First factor inclusion `g ↦ (g, 0)` into `G × H` as a `LatticeAddMonoidHom`. -/
def inl : LatticeAddMonoidHom G (G × H) :=
  ⟨AddMonoidHom.inl G H, fun _ _ ↦ Prod.ext rfl (sup_idem (0 : H)).symm,
    fun _ _ ↦ Prod.ext rfl (inf_idem (0 : H)).symm⟩

variable (G H) in
/-- Second factor inclusion `h ↦ (0, h)` into `G × H` as a `LatticeAddMonoidHom`. -/
def inr : LatticeAddMonoidHom H (G × H) :=
  ⟨AddMonoidHom.inr G H, fun _ _ ↦ Prod.ext (sup_idem (0 : G)).symm rfl,
    fun _ _ ↦ Prod.ext (inf_idem (0 : G)).symm rfl⟩

/-- Evaluation of the first coordinate projection `fst G H`. -/
@[simp, grind =] lemma fst_apply (p : G × H) : fst G H p = p.1 := rfl

/-- Evaluation of the second coordinate projection `snd G H`. -/
@[simp, grind =] lemma snd_apply (p : G × H) : snd G H p = p.2 := rfl

/-- Evaluation of the first factor inclusion `inl G H`. -/
@[simp, grind =] lemma inl_apply (g : G) : inl G H g = (g, 0) := rfl

/-- Evaluation of the second factor inclusion `inr G H`. -/
@[simp, grind =] lemma inr_apply (h : H) : inr G H h = (0, h) := rfl

/-- Universal binary pairing of `LatticeAddMonoidHom`s into `G × H`. -/
def prod (f : LatticeAddMonoidHom K G) (g : LatticeAddMonoidHom K H) :
    LatticeAddMonoidHom K (G × H) :=
  ⟨f.toAddMonoidHom.prod g.toAddMonoidHom,
    fun a b ↦ Prod.ext (map_sup f a b) (map_sup g a b),
    fun a b ↦ Prod.ext (map_inf f a b) (map_inf g a b)⟩

/-- Evaluation of the binary product pairing `f.prod g`. -/
@[simp, grind =] lemma prod_apply (f : LatticeAddMonoidHom K G) (g : LatticeAddMonoidHom K H)
    (x : K) : f.prod g x = (f x, g x) := rfl

/-- Composing `f.prod g` with `fst G H` recovers `f`. -/
@[simp, grind =] lemma fst_comp_prod (f : LatticeAddMonoidHom K G) (g : LatticeAddMonoidHom K H) :
    (fst G H).comp (f.prod g) = f := ext fun _ ↦ rfl

/-- Composing `f.prod g` with `snd G H` recovers `g`. -/
@[simp, grind =] lemma snd_comp_prod (f : LatticeAddMonoidHom K G) (g : LatticeAddMonoidHom K H) :
    (snd G H).comp (f.prod g) = g := ext fun _ ↦ rfl

/-- Uniqueness of the binary product pairing `f.prod g`. -/
lemma prod_unique {f : LatticeAddMonoidHom K G} {g : LatticeAddMonoidHom K H}
    {h : LatticeAddMonoidHom K (G × H)} (hf : (fst G H).comp h = f) (hg : (snd G H).comp h = g) :
    h = f.prod g :=
  ext fun x ↦ Prod.ext (DFunLike.congr_fun hf x) (DFunLike.congr_fun hg x)

/-- Universal binary product equivalence for `LatticeAddMonoidHom`. -/
def prodEquiv :
    LatticeAddMonoidHom K (G × H) ≃ LatticeAddMonoidHom K G × LatticeAddMonoidHom K H where
  toFun h := ((fst G H).comp h, (snd G H).comp h)
  invFun p := p.1.prod p.2
  left_inv _ := (prod_unique rfl rfl).symm
  right_inv p := Prod.ext (fst_comp_prod p.1 p.2) (snd_comp_prod p.1 p.2)

/-- Forward evaluation of `prodEquiv`. -/
@[simp, grind =] lemma prodEquiv_apply (h : LatticeAddMonoidHom K (G × H)) :
    prodEquiv h = ((fst G H).comp h, (snd G H).comp h) := rfl

/-- Inverse evaluation of `prodEquiv`. -/
@[simp, grind =]
lemma prodEquiv_symm_apply (p : LatticeAddMonoidHom K G × LatticeAddMonoidHom K H) :
    prodEquiv.symm p = p.1.prod p.2 := rfl

section Indexed

variable {ι : Type*} {F : ι → Type*} [∀ i, AddZeroClass (F i)] [∀ i, Lattice (F i)]

variable (F) in
/-- Coordinate evaluation `(∀ i, F i) → F j` as a `LatticeAddMonoidHom`. -/
def proj (j : ι) : LatticeAddMonoidHom (∀ i, F i) (F j) :=
  ⟨Pi.evalAddMonoidHom F j, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Evaluation of the coordinate projection `proj F j`. -/
@[simp, grind =] lemma proj_apply (j : ι) (x : ∀ i, F i) : proj F j x = x j := rfl

/-- Universal indexed pairing into `∀ i, F i` for `LatticeAddMonoidHom`. -/
def pi (f : ∀ i, LatticeAddMonoidHom K (F i)) : LatticeAddMonoidHom K (∀ i, F i) :=
  ⟨AddMonoidHom.pi fun i ↦ (f i).toAddMonoidHom,
    fun a b ↦ funext fun i ↦ map_sup (f i) a b,
    fun a b ↦ funext fun i ↦ map_inf (f i) a b⟩

/-- Evaluation of the indexed product pairing `pi f` at coordinate `i`. -/
@[simp, grind =] lemma pi_apply (f : ∀ i, LatticeAddMonoidHom K (F i)) (x : K) (i : ι) :
    pi f x i = f i x := rfl

/-- Composing `pi f` with `proj F j` recovers `f j`. -/
@[simp, grind =] lemma proj_comp_pi (f : ∀ i, LatticeAddMonoidHom K (F i)) (j : ι) :
    (proj F j).comp (pi f) = f j := ext fun _ ↦ rfl

/-- Uniqueness of the indexed product pairing `pi f`. -/
lemma pi_unique {f : ∀ i, LatticeAddMonoidHom K (F i)} {h : LatticeAddMonoidHom K (∀ i, F i)}
    (hh : ∀ i, (proj F i).comp h = f i) : h = pi f :=
  ext fun x ↦ funext fun i ↦ DFunLike.congr_fun (hh i) x

/-- Universal indexed product equivalence for `LatticeAddMonoidHom`. -/
def piEquiv : LatticeAddMonoidHom K (∀ i, F i) ≃ ∀ i, LatticeAddMonoidHom K (F i) where
  toFun h i := (proj F i).comp h
  invFun f := pi f
  left_inv _ := (pi_unique fun _ ↦ rfl).symm
  right_inv f := funext fun i ↦ proj_comp_pi f i

/-- Forward evaluation of `piEquiv` at coordinate `i`. -/
@[simp, grind =] lemma piEquiv_apply (h : LatticeAddMonoidHom K (∀ i, F i)) (i : ι) :
    piEquiv h i = (proj F i).comp h := rfl

/-- Inverse evaluation of `piEquiv`. -/
@[simp, grind =] lemma piEquiv_symm_apply (f : ∀ i, LatticeAddMonoidHom K (F i)) :
    piEquiv.symm f = pi f := rfl

end Indexed

end ProdAndPi

end LatticeAddMonoidHom

/-- Underlying `LatticeAddMonoidHom` of an ordered additive monoid isomorphism `G ≃+o H`. -/
def OrderAddMonoidIso.toLatticeAddMonoidHom {G H : Type*} [AddZeroClass G] [Lattice G]
    [AddZeroClass H] [Lattice H] (e : G ≃+o H) : LatticeAddMonoidHom G H :=
  ⟨e.toAddEquiv.toAddMonoidHom, map_sup e, map_inf e⟩

/-- Evaluation of `e.toLatticeAddMonoidHom` agrees with `e`. -/
@[simp, grind =] lemma OrderAddMonoidIso.toLatticeAddMonoidHom_apply {G H : Type*} [AddZeroClass G]
    [Lattice G] [AddZeroClass H] [Lattice H] (e : G ≃+o H) (x : G) :
    e.toLatticeAddMonoidHom x = e x := rfl

section TwoDivisibleHalfCommutativity

/-- Doubling `2 • · : ℚ → ℚ` is surjective on `ℚ`. -/
theorem surjective_two_nsmul_rat : Function.Surjective (2 • · : ℚ → ℚ) :=
  fun q ↦ ⟨q / 2, by dsimp only; rw [two_nsmul, add_halves]⟩

/-- Doubling `2 • · : ℤ → ℤ` is not surjective on `ℤ`. -/
theorem not_surjective_two_nsmul_int : ¬ Function.Surjective (2 • · : ℤ → ℤ) := by
  intro h; obtain ⟨k, hk⟩ := h 1; dsimp only at hk; rw [two_nsmul] at hk; omega

variable {G : Type*}

/-- Any section `half` of an injective doubling map `2 • ·` on an `AddGroup` commutes with
negation. -/
theorem half_neg_eq_of_two_nsmul [AddGroup G] {half : G → G}
    (h_half : ∀ x : G, 2 • half x = x) (h_uniq : Function.Injective (2 • · : G → G)) (x : G) :
    half (-x) = -half x :=
  h_uniq (by dsimp only; rw [h_half, neg_nsmul, h_half])

/-- In a commutative group with injective doubling, any section `half` of `2 • ·` is additive. -/
theorem half_add_eq_of_add_comm [AddGroup G] {half : G → G}
    (h_half : ∀ x : G, 2 • half x = x) (h_uniq : Function.Injective (2 • · : G → G))
    (hcomm : ∀ x y : G, x + y = y + x) (x y : G) :
    half (x + y) = half x + half y := by
  apply h_uniq; dsimp only
  have hc : AddCommute (half x) (half y) := hcomm (half x) (half y)
  rw [h_half, hc.add_nsmul, h_half, h_half]

/-- If a section `half` of `2 • ·` on an `AddGroup` is additive, then the group is commutative. -/
theorem add_comm_of_half_add_eq [AddGroup G] {half : G → G}
    (h_half : ∀ x : G, 2 • half x = x) (h_add : ∀ x y : G, half (x + y) = half x + half y)
    (x y : G) : x + y = y + x := by
  have hmid : half y + half x = half x + half y := by
    have h1 : (half x + half y) + (half x + half y) = (half x + half x) + (half y + half y) := by
      rw [← two_nsmul, ← h_add, h_half, ← two_nsmul, ← two_nsmul, h_half, h_half]
    have h2 : half x + (half y + half x) + half y = half x + (half x + half y) + half y := by
      simpa [add_assoc] using h1
    exact add_left_cancel (add_right_cancel h2)
  rw [← h_half (x + y), ← h_half (y + x), h_add, h_add, hmid]

/-- Superadditivity `half x + half y ≤ half (x + y)` forces additivity when `2 • ·` is injective. -/
theorem half_add_eq_of_add_half_le [AddGroup G] [PartialOrder G] [AddRightMono G]
    {half : G → G} (h_half : ∀ x : G, 2 • half x = x)
    (h_uniq : Function.Injective (2 • · : G → G))
    (hle : ∀ x y : G, half x + half y ≤ half (x + y)) (x y : G) :
    half (x + y) = half x + half y := by
  refine le_antisymm ?_ (hle x y)
  have hsub : ∀ u v : G, half (u - v) ≤ half u - half v := fun u v ↦
    le_sub_iff_add_le.mpr (by simpa only [sub_add_cancel] using hle (u - v) v)
  simpa only [sub_neg_eq_add, half_neg_eq_of_two_nsmul h_half h_uniq y] using hsub x (-y)

/-- Subadditivity `half (x + y) ≤ half x + half y` forces additivity when `2 • ·` is injective. -/
theorem half_add_eq_of_half_add_le [AddGroup G] [PartialOrder G] [AddRightMono G]
    {half : G → G} (h_half : ∀ x : G, 2 • half x = x)
    (h_uniq : Function.Injective (2 • · : G → G))
    (hle : ∀ x y : G, half (x + y) ≤ half x + half y) (x y : G) :
    half (x + y) = half x + half y := by
  refine le_antisymm (hle x y) ?_
  have hsub : ∀ u v : G, half u - half v ≤ half (u - v) := fun u v ↦
    sub_le_iff_le_add.mpr (by simpa only [sub_add_cancel] using hle (u - v) v)
  simpa only [sub_neg_eq_add, half_neg_eq_of_two_nsmul h_half h_uniq y] using hsub x (-y)

/-- Four-way equivalence between commutativity of `G` and additivity, subadditivity, or
superadditivity of a halving map. -/
theorem half_commutativity_tfae [AddGroup G] [PartialOrder G] [AddRightMono G]
    {half : G → G} (h_half : ∀ x : G, 2 • half x = x)
    (h_uniq : Function.Injective (2 • · : G → G)) :
    [∀ x y : G, x + y = y + x,
     ∀ x y : G, half (x + y) = half x + half y,
     ∀ x y : G, half (x + y) ≤ half x + half y,
     ∀ x y : G, half x + half y ≤ half (x + y)].TFAE := by
  tfae_have 1 → 2 := fun h x y ↦ half_add_eq_of_add_comm h_half h_uniq h x y
  tfae_have 2 → 3 := fun h x y ↦ (h x y).le
  tfae_have 3 → 4 := fun h x y ↦ (half_add_eq_of_half_add_le h_half h_uniq h x y).ge
  tfae_have 4 → 1 := fun h x y ↦
    add_comm_of_half_add_eq h_half (half_add_eq_of_add_half_le h_half h_uniq h) x y
  tfae_finish

/-- In a two-divisible (`Function.Surjective (2 • ·)`) partially ordered group with injective
doubling, subadditivity on halves implies commutativity of addition. -/
theorem add_comm_of_surjective_two_nsmul_of_half_le [AddGroup G] [PartialOrder G] [AddRightMono G]
    (hsurj : Function.Surjective (2 • · : G → G)) (hinj : Function.Injective (2 • · : G → G))
    (hle : ∀ ⦃a b c : G⦄, 2 • c = 2 • a + 2 • b → c ≤ a + b) (x y : G) :
    x + y = y + x := by
  choose half h_half using hsurj
  have h_half' : ∀ z : G, 2 • half z = z := h_half
  exact add_comm_of_half_add_eq h_half'
    (half_add_eq_of_half_add_le h_half' hinj fun u v ↦
      hle (by rw [h_half', h_half', h_half'])) x y

end TwoDivisibleHalfCommutativity
