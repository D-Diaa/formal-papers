module

public import PaperLib.Algebra.SkewBrace.Nilpotency

/-!
# Left Braces of Left Nilpotency Class at Most Two

This module develops the bridge between classical left braces (`LeftBrace`, i.e., skew left braces
with abelian additive groups) and `SkewLeftBrace`, the star-product and power calculus for left
braces of left nilpotency class at most two ($B^3 = B \ast (B \ast B) = \bot$), the proof that
$B^3 = \bot$ implies $B^{(4)} = \bot$ (right nilpotency class at most $3$ and central nilpotency),
and sharpness witnesses on $\mathbb{Z}^3$ and $\mathbb{Z}/4\mathbb{Z}$.

## Main declarations

- `LeftBraceHom.toSkewLeftBraceHom`, `SkewLeftBraceHom.toLeftBraceHom`,
  `LeftBraceHom.equivSkewLeftBraceHom`, `LeftBraceEquiv.toSkewLeftBraceEquiv`,
  `SkewLeftBraceEquiv.toLeftBraceEquiv`, `LeftBraceEquiv.equivSkewLeftBraceEquiv`,
  `LeftBrace.instSubbrace`, `LeftBrace.instQuotientIdeal`: morphism and substructure bridges.
- `LeftBrace.mul_eq_add_add_star`, `LeftBrace.add_eq_mul_sub_star`,
  `LeftBrace.star_add_right`, `LeftBrace.star_neg_right`, `LeftBrace.star_sub_right`,
  `LeftBrace.star_nsmul_right`, `LeftBrace.star_zsmul_right`,
  `LeftBrace.starRightAddMonoidHom`, `LeftBrace.finset_sum_star_right`,
  `LeftBrace.isTrivial_iff_skewLeftBrace`, `LeftBrace.mem_center_iff`,
  `LeftBrace.isSocleNilpotent_iff_isRightNilpotent`,
  `LeftBrace.isCentrallyNilpotent_iff_left_and_right`: abelian star identities and center /
  nilpotency characterizations.
- `LeftBrace.star_star_right_eq_zero`, `LeftBrace.star_eq_zero_of_mem_leftPower_one`,
  `LeftBrace.mul_eq_add_of_mem_leftPower_one`, `LeftBrace.inv_eq_neg_of_mem_leftPower_one`,
  `LeftBrace.npow_eq_nsmul_of_mem_leftPower_one`, `LeftBrace.zpow_eq_zsmul_of_mem_leftPower_one`,
  `LeftBrace.mul_star_of_leftPower_two_eq_bot`, `LeftBrace.inv_star_of_leftPower_two_eq_bot`,
  `LeftBrace.npow_star_of_leftPower_two_eq_bot`, `LeftBrace.zpow_star_of_leftPower_two_eq_bot`,
  `LeftBrace.list_prod_star_of_leftPower_two_eq_bot`,
  `LeftBrace.add_eq_mul_star_inv_of_leftPower_two_eq_bot`,
  `LeftBrace.add_star_of_mem_leftPower_one`, `LeftBrace.neg_star_of_mem_leftPower_one`,
  `LeftBrace.sub_star_of_mem_leftPower_one`, `LeftBrace.zsmul_star_of_mem_leftPower_one`,
  `LeftBrace.finset_sum_star_of_mem_leftPower_one`,
  `LeftBrace.npow_eq_nsmul_add_star_self`, `LeftBrace.zpow_eq_zsmul_add_star_self`,
  `LeftBrace.zsmul_eq_zpow_mul_star_self`, `LeftBrace.zsmul_star_of_leftPower_two_eq_bot`,
  `LeftBrace.zsmul_star_zsmul_of_leftPower_two_eq_bot`: power and star calculus under $B^3 = \bot$.
- `LeftBrace.inv_mul_mul_eq_star_sub_star`,
  `LeftBrace.star_star_comm_of_leftPower_two_eq_bot`,
  `LeftBrace.star_mem_leftPower_one_star_eq_zero`,
  `LeftBrace.mem_rightPower_one_iff_mem_leftPower_one`,
  `LeftBrace.star_eq_zero_of_mem_rightPower_two`,
  `LeftBrace.rightPower_three_eq_bot_of_leftPower_two_eq_bot`,
  `LeftBrace.isRightNilpotent_of_leftPower_two_eq_bot`,
  `LeftBrace.isCentrallyNilpotent_of_leftPower_two_eq_bot`: right nilpotency class at most $3$ and
  central nilpotency for left braces with $B^3 = \bot$.
- `LeftBrace.IntCubeClassTwoBrace`,
  `LeftBrace.exists_leftPower_two_eq_bot_and_rightPower_two_ne_bot`,
  `LeftBrace.exists_leftPower_two_eq_bot_and_rightPower_two_eq_bot_not_isTrivial`: concrete
  sharpness witnesses on $\mathbb{Z}^3$ and $\mathbb{Z}/4\mathbb{Z}$.
-/

@[expose] public section

/-! ### 1. Morphism Bridges, Induced Left Brace Structures, and Abelian Star Identities -/

section MorphismBridges

namespace LeftBraceHom

variable {A B : Type*} [LeftBrace A] [LeftBrace B]

/-- Reinterpret a `LeftBraceHom` as a `SkewLeftBraceHom`. -/
def toSkewLeftBraceHom (f : LeftBraceHom A B) : PaperLib.SkewLeftBraceHom A B where
  toFun := f
  map_zero' := f.map_zero'
  map_add' := f.map_add'
  map_one' := f.map_one'
  map_mul' := f.map_mul'

/-- Definitional expansion of `LeftBraceHom.toSkewLeftBraceHom`. -/
theorem toSkewLeftBraceHom_def (f : LeftBraceHom A B) :
    f.toSkewLeftBraceHom =
      { toFun := f
        map_zero' := f.map_zero'
        map_add' := f.map_add'
        map_one' := f.map_one'
        map_mul' := f.map_mul' } :=
  rfl

/-- Evaluation of `LeftBraceHom.toSkewLeftBraceHom`. -/
@[simp, grind =]
theorem toSkewLeftBraceHom_apply (f : LeftBraceHom A B) (a : A) :
    f.toSkewLeftBraceHom a = f a := rfl

end LeftBraceHom

namespace SkewLeftBraceHom

variable {A B : Type*} [LeftBrace A] [LeftBrace B]

/-- Reinterpret a `SkewLeftBraceHom` between left braces as a `LeftBraceHom`. -/
def toLeftBraceHom (f : PaperLib.SkewLeftBraceHom A B) : LeftBraceHom A B where
  toFun := f
  map_zero' := f.map_zero'
  map_add' := f.map_add'
  map_one' := f.map_one'
  map_mul' := f.map_mul'

/-- Definitional expansion of `SkewLeftBraceHom.toLeftBraceHom`. -/
theorem toLeftBraceHom_def (f : PaperLib.SkewLeftBraceHom A B) :
    SkewLeftBraceHom.toLeftBraceHom f =
      { toFun := f
        map_zero' := f.map_zero'
        map_add' := f.map_add'
        map_one' := f.map_one'
        map_mul' := f.map_mul' } :=
  rfl

/-- Evaluation of `SkewLeftBraceHom.toLeftBraceHom`. -/
@[simp, grind =]
theorem toLeftBraceHom_apply (f : PaperLib.SkewLeftBraceHom A B) (a : A) :
    SkewLeftBraceHom.toLeftBraceHom f a = f a := rfl

end SkewLeftBraceHom

namespace LeftBraceHom

variable {A B : Type*} [LeftBrace A] [LeftBrace B]

/-- Canonical equivalence between `LeftBraceHom A B` and `SkewLeftBraceHom A B`. -/
def equivSkewLeftBraceHom : LeftBraceHom A B ≃ PaperLib.SkewLeftBraceHom A B where
  toFun := LeftBraceHom.toSkewLeftBraceHom
  invFun := SkewLeftBraceHom.toLeftBraceHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `LeftBraceHom.equivSkewLeftBraceHom`. -/
theorem equivSkewLeftBraceHom_def :
    (equivSkewLeftBraceHom (A := A) (B := B)) =
      ⟨LeftBraceHom.toSkewLeftBraceHom, SkewLeftBraceHom.toLeftBraceHom,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Evaluation of `LeftBraceHom.equivSkewLeftBraceHom`. -/
@[simp, grind =]
theorem equivSkewLeftBraceHom_apply (f : LeftBraceHom A B) :
    equivSkewLeftBraceHom f = f.toSkewLeftBraceHom := rfl

/-- Evaluation of `(LeftBraceHom.equivSkewLeftBraceHom).symm`. -/
@[simp, grind =]
theorem equivSkewLeftBraceHom_symm_apply (f : PaperLib.SkewLeftBraceHom A B) :
    (equivSkewLeftBraceHom (A := A) (B := B)).symm f =
      _root_.SkewLeftBraceHom.toLeftBraceHom f := rfl

end LeftBraceHom

namespace LeftBraceEquiv

variable {A B : Type*} [LeftBrace A] [LeftBrace B]

/-- Reinterpret a `LeftBraceEquiv` as a `SkewLeftBraceEquiv`. -/
def toSkewLeftBraceEquiv (e : LeftBraceEquiv A B) : PaperLib.SkewLeftBraceEquiv A B where
  toAddEquiv := e.toAddEquiv
  map_mul' := e.map_mul'

/-- Definitional expansion of `LeftBraceEquiv.toSkewLeftBraceEquiv`. -/
theorem toSkewLeftBraceEquiv_def (e : LeftBraceEquiv A B) :
    e.toSkewLeftBraceEquiv =
      { toAddEquiv := e.toAddEquiv
        map_mul' := e.map_mul' } :=
  rfl

/-- Evaluation of `LeftBraceEquiv.toSkewLeftBraceEquiv`. -/
@[simp, grind =]
theorem toSkewLeftBraceEquiv_apply (e : LeftBraceEquiv A B) (a : A) :
    e.toSkewLeftBraceEquiv a = e a := rfl

/-- Evaluation of the inverse of `LeftBraceEquiv.toSkewLeftBraceEquiv`. -/
@[simp, grind =]
theorem toSkewLeftBraceEquiv_symm_apply (e : LeftBraceEquiv A B) (b : B) :
    e.toSkewLeftBraceEquiv.symm b = e.symm b := rfl

end LeftBraceEquiv

namespace SkewLeftBraceEquiv

variable {A B : Type*} [LeftBrace A] [LeftBrace B]

/-- Reinterpret a `SkewLeftBraceEquiv` between left braces as a `LeftBraceEquiv`. -/
def toLeftBraceEquiv (e : PaperLib.SkewLeftBraceEquiv A B) : LeftBraceEquiv A B where
  toAddEquiv := e.toAddEquiv
  map_mul' := e.map_mul'

/-- Definitional expansion of `SkewLeftBraceEquiv.toLeftBraceEquiv`. -/
theorem toLeftBraceEquiv_def (e : PaperLib.SkewLeftBraceEquiv A B) :
    SkewLeftBraceEquiv.toLeftBraceEquiv e =
      { toAddEquiv := e.toAddEquiv
        map_mul' := e.map_mul' } :=
  rfl

/-- Evaluation of `SkewLeftBraceEquiv.toLeftBraceEquiv`. -/
@[simp, grind =]
theorem toLeftBraceEquiv_apply (e : PaperLib.SkewLeftBraceEquiv A B) (a : A) :
    SkewLeftBraceEquiv.toLeftBraceEquiv e a = e a := rfl

/-- Evaluation of the inverse of `SkewLeftBraceEquiv.toLeftBraceEquiv`. -/
@[simp, grind =]
theorem toLeftBraceEquiv_symm_apply (e : PaperLib.SkewLeftBraceEquiv A B) (b : B) :
    (SkewLeftBraceEquiv.toLeftBraceEquiv e).symm b = e.symm b := rfl

end SkewLeftBraceEquiv

namespace LeftBraceEquiv

variable {A B : Type*} [LeftBrace A] [LeftBrace B]

/-- Canonical equivalence between `LeftBraceEquiv A B` and `SkewLeftBraceEquiv A B`. -/
def equivSkewLeftBraceEquiv : LeftBraceEquiv A B ≃ PaperLib.SkewLeftBraceEquiv A B where
  toFun := LeftBraceEquiv.toSkewLeftBraceEquiv
  invFun := SkewLeftBraceEquiv.toLeftBraceEquiv
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `LeftBraceEquiv.equivSkewLeftBraceEquiv`. -/
theorem equivSkewLeftBraceEquiv_def :
    (equivSkewLeftBraceEquiv (A := A) (B := B)) =
      ⟨LeftBraceEquiv.toSkewLeftBraceEquiv, SkewLeftBraceEquiv.toLeftBraceEquiv,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Evaluation of `LeftBraceEquiv.equivSkewLeftBraceEquiv`. -/
@[simp, grind =]
theorem equivSkewLeftBraceEquiv_apply (e : LeftBraceEquiv A B) :
    equivSkewLeftBraceEquiv e = e.toSkewLeftBraceEquiv := rfl

/-- Evaluation of `(LeftBraceEquiv.equivSkewLeftBraceEquiv).symm`. -/
@[simp, grind =]
theorem equivSkewLeftBraceEquiv_symm_apply (e : PaperLib.SkewLeftBraceEquiv A B) :
    (equivSkewLeftBraceEquiv (A := A) (B := B)).symm e =
      _root_.SkewLeftBraceEquiv.toLeftBraceEquiv e := rfl

end LeftBraceEquiv

end MorphismBridges

namespace LeftBrace

section InducedAndAbelianStar

variable {B : Type*} [LeftBrace B]

/-- Every subbrace `S : SkewLeftBrace.Subbrace B` of a left brace $B$ inherits a canonical
`LeftBrace` structure on `↥S`. -/
instance instSubbrace (S : PaperLib.SkewLeftBrace.Subbrace B) : LeftBrace S where
  add_comm x y := Subtype.ext (add_comm x.1 y.1)
  mul_add_add_self x y z := Subtype.ext (LeftBrace.mul_add_add_self x.1 y.1 z.1)

/-- Every ideal quotient `B ⧸ I.toAddSubgroup` of a left brace $B$ inherits a canonical
`LeftBrace` structure. -/
instance instQuotientIdeal (I : PaperLib.SkewLeftBrace.Ideal B) :
    LeftBrace (B ⧸ I.toAddSubgroup) where
  add_comm x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg QuotientAddGroup.mk (add_comm a b)
  mul_add_add_self x y z := Quotient.inductionOn₃' x y z fun a b c ↦
    congrArg QuotientAddGroup.mk (LeftBrace.mul_add_add_self a b c)

/-- In a left brace $B$, $a \cdot b = a + b + (a \ast b)$. -/
theorem mul_eq_add_add_star (a b : B) : a * b = a + b + PaperLib.SkewLeftBrace.star a b := by
  rw [PaperLib.SkewLeftBrace.mul_eq_add_star_add, add_assoc,
    add_comm (PaperLib.SkewLeftBrace.star a b) b, ← add_assoc]

/-- In a left brace $B$, $a + b = a \cdot b - (a \ast b)$. -/
theorem add_eq_mul_sub_star (a b : B) : a + b = a * b - PaperLib.SkewLeftBrace.star a b := by
  rw [mul_eq_add_add_star, add_sub_cancel_right]

/-- Right additivity of the star product in a left brace:
$a \ast (b + c) = a \ast b + a \ast c$. -/
@[grind =]
theorem star_add_right (a b c : B) :
    PaperLib.SkewLeftBrace.star a (b + c) =
      PaperLib.SkewLeftBrace.star a b + PaperLib.SkewLeftBrace.star a c := by
  rw [PaperLib.SkewLeftBrace.star_add, sub_eq_add_neg]
  abel

/-- Right negation of the star product in a left brace:
$a \ast (-b) = -(a \ast b)$. -/
@[grind =]
theorem star_neg_right (a b : B) :
    PaperLib.SkewLeftBrace.star a (-b) = -PaperLib.SkewLeftBrace.star a b := by
  rw [PaperLib.SkewLeftBrace.star_neg, sub_eq_add_neg, add_assoc,
    add_comm (-PaperLib.SkewLeftBrace.star a b) b, neg_add_cancel_left]

/-- Right subtraction of the star product in a left brace:
$a \ast (b - c) = a \ast b - a \ast c$. -/
@[grind =]
theorem star_sub_right (a b c : B) :
    PaperLib.SkewLeftBrace.star a (b - c) =
      PaperLib.SkewLeftBrace.star a b - PaperLib.SkewLeftBrace.star a c := by
  rw [sub_eq_add_neg, star_add_right, star_neg_right, sub_eq_add_neg]

/-- The additive endomorphism $b \mapsto a \ast b$ of $(B, +)$ for fixed $a$ in a left brace $B$. -/
def starRightAddMonoidHom (a : B) : B →+ B where
  toFun b := PaperLib.SkewLeftBrace.star a b
  map_zero' := PaperLib.SkewLeftBrace.star_zero_right a
  map_add' := star_add_right a

/-- Definitional expansion of `LeftBrace.starRightAddMonoidHom`. -/
theorem starRightAddMonoidHom_def (a : B) :
    starRightAddMonoidHom a =
      { toFun := fun b ↦ PaperLib.SkewLeftBrace.star a b
        map_zero' := PaperLib.SkewLeftBrace.star_zero_right a
        map_add' := star_add_right a } :=
  rfl

/-- Evaluation of `LeftBrace.starRightAddMonoidHom`. -/
@[simp, grind =]
theorem starRightAddMonoidHom_apply (a b : B) :
    starRightAddMonoidHom a b = PaperLib.SkewLeftBrace.star a b := rfl

/-- Natural-number scalar law on the right of star in a left brace:
$a \ast (n \cdot b) = n \cdot (a \ast b)$. -/
@[grind =]
theorem star_nsmul_right (a : B) (n : ℕ) (b : B) :
    PaperLib.SkewLeftBrace.star a (n • b) = n • PaperLib.SkewLeftBrace.star a b :=
  (starRightAddMonoidHom a).map_nsmul n b

/-- Integer scalar law on the right of star in a left brace:
$a \ast (n \cdot b) = n \cdot (a \ast b)$. -/
@[grind =]
theorem star_zsmul_right (a : B) (n : ℤ) (b : B) :
    PaperLib.SkewLeftBrace.star a (n • b) = n • PaperLib.SkewLeftBrace.star a b :=
  (starRightAddMonoidHom a).map_zsmul n b

/-- Finite sum distribution on the right of star in a left brace:
$a \ast \sum_{i \in s} f(i) = \sum_{i \in s} (a \ast f(i))$. -/
theorem finset_sum_star_right {ι : Type*} (a : B) (s : Finset ι) (f : ι → B) :
    PaperLib.SkewLeftBrace.star a (∑ i ∈ s, f i) =
      ∑ i ∈ s, PaperLib.SkewLeftBrace.star a (f i) :=
  map_sum (starRightAddMonoidHom a) f s

/-- Equivalence between `LeftBrace.IsTrivial B` and `SkewLeftBrace.IsTrivial B`. -/
theorem isTrivial_iff_skewLeftBrace : LeftBrace.IsTrivial B ↔ SkewLeftBrace.IsTrivial B :=
  Iff.rfl

/-- Center characterization in a left brace $B$:
$b \in \zeta(B) \iff \forall a \in B,\; a + b = b \cdot a \land b \cdot a = a \cdot b$. -/
theorem mem_center_iff {b : B} :
    b ∈ SkewLeftBrace.center B ↔ ∀ a : B, a + b = b * a ∧ b * a = a * b := by
  rw [SkewLeftBrace.mem_center_iff_eq]
  constructor
  · intro h a
    obtain ⟨h1, h2, h3⟩ := h a
    -- h1 : b * a = b + a, h2 : b + a = a + b, h3 : b * a = a * b
    exact ⟨h2.symm.trans h1.symm, h3⟩
  · intro h a
    obtain ⟨h1, h2⟩ := h a
    -- h1 : a + b = b * a, h2 : b * a = a * b
    exact ⟨h1.symm.trans (add_comm a b), add_comm b a, h2⟩

/-- In a left brace $B$, socle nilpotency is equivalent to right nilpotency because $(B, +)$ is
abelian. -/
theorem isSocleNilpotent_iff_isRightNilpotent :
    SkewLeftBrace.IsSocleNilpotent B ↔ SkewLeftBrace.IsRightNilpotent B := by
  rw [SkewLeftBrace.isSocleNilpotent_iff_isRightNilpotent_and_isNilpotent]
  have hnil : Group.IsNilpotent (Multiplicative B) := inferInstance
  exact and_iff_left hnil

/-- In a left brace $B$, central nilpotency is equivalent to simultaneous left and right
nilpotency. -/
theorem isCentrallyNilpotent_iff_left_and_right :
    SkewLeftBrace.IsCentrallyNilpotent B ↔
      SkewLeftBrace.IsLeftNilpotent B ∧ SkewLeftBrace.IsRightNilpotent B := by
  rw [SkewLeftBrace.isCentrallyNilpotent_iff_isSocleNilpotent_and_isLeftNilpotent,
    isSocleNilpotent_iff_isRightNilpotent]
  exact and_comm

end InducedAndAbelianStar

/-! ### 2. Power and Star Calculus under Left Nilpotency Class at Most Two ($B^3 = \bot$) -/

section ClassTwoIdentities

variable {B : Type*} [LeftBrace B]

/-- If $B^3 = \bot$, then $a \ast (b \ast c) = 0$ for all $a, b, c \in B$. -/
theorem star_star_right_eq_zero (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a b c : B) :
    PaperLib.SkewLeftBrace.star a (PaperLib.SkewLeftBrace.star b c) = 0 := by
  have hbc : PaperLib.SkewLeftBrace.star b c ∈ SkewLeftBrace.leftPower B 1 := by
    rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
    refine PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ b) ?_
    rw [SkewLeftBrace.leftSeries_zero, AddSubgroup.closure_univ]
    exact AddSubgroup.mem_top c
  have habc : PaperLib.SkewLeftBrace.star a (PaperLib.SkewLeftBrace.star b c) ∈
      SkewLeftBrace.leftPower B 2 := by
    rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
    exact PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ a) hbc
  rwa [hB3, PaperLib.SkewLeftBrace.Subbrace.mem_bot] at habc

/-- If $B^3 = \bot$ and $u \in B^2$ (`leftPower B 1`), then $a \ast u = 0$ for every $a \in B$. -/
theorem star_eq_zero_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a : B)
    {u : B} (hu : u ∈ SkewLeftBrace.leftPower B 1) :
    PaperLib.SkewLeftBrace.star a u = 0 := by
  have hau : PaperLib.SkewLeftBrace.star a u ∈ SkewLeftBrace.leftPower B 2 := by
    rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
    exact PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ a) hu
  rwa [hB3, PaperLib.SkewLeftBrace.Subbrace.mem_bot] at hau

/-- If $B^3 = \bot$ and $u \in B^2$, then $a \cdot u = a + u$ for every $a \in B$. -/
theorem mul_eq_add_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a : B)
    {u : B} (hu : u ∈ SkewLeftBrace.leftPower B 1) : a * u = a + u := by
  rw [mul_eq_add_add_star, star_eq_zero_of_mem_leftPower_one hB3 a hu, add_zero]

/-- If $B^3 = \bot$ and $u \in B^2$, then $u^{-1} = -u$. -/
theorem inv_eq_neg_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    {u : B} (hu : u ∈ SkewLeftBrace.leftPower B 1) : u⁻¹ = -u := by
  apply inv_eq_of_mul_eq_one_left
  rw [mul_eq_add_of_mem_leftPower_one hB3 (-u) hu, neg_add_cancel, SkewLeftBrace.one_eq_zero]

/-- If $B^3 = \bot$ and $u \in B^2$, then $u^m = m \cdot u$ for all $m \in \mathbb{N}$. -/
theorem npow_eq_nsmul_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    {u : B} (hu : u ∈ SkewLeftBrace.leftPower B 1) (m : ℕ) : u ^ m = m • u := by
  induction m with
  | zero => rw [pow_zero, zero_nsmul, SkewLeftBrace.one_eq_zero]
  | succ m ih =>
    rw [pow_succ, ih, mul_eq_add_of_mem_leftPower_one hB3 (m • u) hu, succ_nsmul]

/-- If $B^3 = \bot$ and $u \in B^2$, then $u^m = m \cdot u$ for all $m \in \mathbb{Z}$. -/
theorem zpow_eq_zsmul_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    {u : B} (hu : u ∈ SkewLeftBrace.leftPower B 1) (m : ℤ) : u ^ m = m • u := by
  cases m with
  | ofNat n =>
    change u ^ (n : ℤ) = (n : ℤ) • u
    rw [zpow_natCast, natCast_zsmul]
    exact npow_eq_nsmul_of_mem_leftPower_one hB3 hu n
  | negSucc n =>
    rw [zpow_negSucc, inv_eq_neg_of_mem_leftPower_one hB3
      (pow_mem hu (n + 1)), npow_eq_nsmul_of_mem_leftPower_one hB3 hu (n + 1), negSucc_zsmul]

/-- Left multiplicativity of star when $B^3 = \bot$:
$(a \cdot b) \ast c = a \ast c + b \ast c$. -/
theorem mul_star_of_leftPower_two_eq_bot (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a b c : B) :
    PaperLib.SkewLeftBrace.star (a * b) c =
      PaperLib.SkewLeftBrace.star a c + PaperLib.SkewLeftBrace.star b c := by
  rw [PaperLib.SkewLeftBrace.mul_star, star_star_right_eq_zero hB3 a b c, zero_add, add_comm]

/-- Left inversion of star when $B^3 = \bot$: $a^{-1} \ast c = -(a \ast c)$. -/
theorem inv_star_of_leftPower_two_eq_bot (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a c : B) :
    PaperLib.SkewLeftBrace.star a⁻¹ c = -PaperLib.SkewLeftBrace.star a c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mul_star_of_leftPower_two_eq_bot hB3 a⁻¹ a c, inv_mul_cancel,
    PaperLib.SkewLeftBrace.star_one_left]

/-- Left $\mathbb{N}$-power law of star when $B^3 = \bot$:
$(a^m) \ast c = m \cdot (a \ast c)$. -/
theorem npow_star_of_leftPower_two_eq_bot (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a : B)
    (m : ℕ) (c : B) :
    PaperLib.SkewLeftBrace.star (a ^ m) c = m • PaperLib.SkewLeftBrace.star a c := by
  induction m with
  | zero => rw [pow_zero, zero_nsmul, PaperLib.SkewLeftBrace.star_one_left]
  | succ m ih =>
    rw [pow_succ, mul_star_of_leftPower_two_eq_bot hB3 (a ^ m) a c, ih, succ_nsmul]

/-- Left $\mathbb{Z}$-power law of star when $B^3 = \bot$:
$(a^m) \ast c = m \cdot (a \ast c)$. -/
theorem zpow_star_of_leftPower_two_eq_bot (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a : B)
    (m : ℤ) (c : B) :
    PaperLib.SkewLeftBrace.star (a ^ m) c = m • PaperLib.SkewLeftBrace.star a c := by
  cases m with
  | ofNat n =>
    change PaperLib.SkewLeftBrace.star (a ^ (n : ℤ)) c =
      (n : ℤ) • PaperLib.SkewLeftBrace.star a c
    rw [zpow_natCast, natCast_zsmul]
    exact npow_star_of_leftPower_two_eq_bot hB3 a n c
  | negSucc n =>
    rw [zpow_negSucc, inv_star_of_leftPower_two_eq_bot hB3 (a ^ (n + 1)) c,
      npow_star_of_leftPower_two_eq_bot hB3 a (n + 1) c, negSucc_zsmul]

/-- Left list-product law of star when $B^3 = \bot$:
$(L.\mathrm{prod}) \ast c = (L.\mathrm{map}\, (\cdot \ast c)).\mathrm{sum}$. -/
theorem list_prod_star_of_leftPower_two_eq_bot (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    (L : List B) (c : B) :
    PaperLib.SkewLeftBrace.star L.prod c =
      (L.map (fun x ↦ PaperLib.SkewLeftBrace.star x c)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, mul_star_of_leftPower_two_eq_bot hB3 a L.prod c, ih, List.map_cons,
      List.sum_cons]

/-- Multiplicative inversion formula for sums when $B^3 = \bot$:
$a + b = a \cdot b \cdot (a \ast b)^{-1}$. -/
theorem add_eq_mul_star_inv_of_leftPower_two_eq_bot (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    (a b : B) :
    a + b = a * b * (PaperLib.SkewLeftBrace.star a b)⁻¹ := by
  have hab : PaperLib.SkewLeftBrace.star a b ∈ SkewLeftBrace.leftPower B 1 := by
    rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
    refine PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ a) ?_
    rw [SkewLeftBrace.leftSeries_zero, AddSubgroup.closure_univ]
    exact AddSubgroup.mem_top b
  have hinv : (PaperLib.SkewLeftBrace.star a b)⁻¹ ∈ SkewLeftBrace.leftPower B 1 :=
    (SkewLeftBrace.leftPower B 1).inv_mem' hab
  rw [mul_eq_add_of_mem_leftPower_one hB3 (a * b) hinv, inv_eq_neg_of_mem_leftPower_one hB3 hab,
    mul_eq_add_add_star, add_neg_cancel_right]

/-- Left additivity of star on $B^2$ when $B^3 = \bot$:
$(u + v) \ast c = u \ast c + v \ast c$ for $u, v \in B^2$. -/
theorem add_star_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) {u v : B}
    (_hu : u ∈ SkewLeftBrace.leftPower B 1) (hv : v ∈ SkewLeftBrace.leftPower B 1) (c : B) :
    PaperLib.SkewLeftBrace.star (u + v) c =
      PaperLib.SkewLeftBrace.star u c + PaperLib.SkewLeftBrace.star v c := by
  rw [← mul_eq_add_of_mem_leftPower_one hB3 u hv, mul_star_of_leftPower_two_eq_bot hB3 u v c]

/-- Left negation of star on $B^2$ when $B^3 = \bot$:
$(-u) \ast c = -(u \ast c)$ for $u \in B^2$. -/
theorem neg_star_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) {u : B}
    (hu : u ∈ SkewLeftBrace.leftPower B 1) (c : B) :
    PaperLib.SkewLeftBrace.star (-u) c = -PaperLib.SkewLeftBrace.star u c := by
  rw [← inv_eq_neg_of_mem_leftPower_one hB3 hu, inv_star_of_leftPower_two_eq_bot hB3 u c]

/-- Left subtraction of star on $B^2$ when $B^3 = \bot$:
$(u - v) \ast c = u \ast c - v \ast c$ for $u, v \in B^2$. -/
theorem sub_star_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) {u v : B}
    (hu : u ∈ SkewLeftBrace.leftPower B 1) (hv : v ∈ SkewLeftBrace.leftPower B 1) (c : B) :
    PaperLib.SkewLeftBrace.star (u - v) c =
      PaperLib.SkewLeftBrace.star u c - PaperLib.SkewLeftBrace.star v c := by
  rw [sub_eq_add_neg,
    add_star_of_mem_leftPower_one hB3 hu ((SkewLeftBrace.leftPower B 1).neg_mem' hv),
    neg_star_of_mem_leftPower_one hB3 hv, sub_eq_add_neg]

/-- Left integer scalar law of star on $B^2$ when $B^3 = \bot$:
$(m \cdot u) \ast c = m \cdot (u \ast c)$ for $u \in B^2$. -/
theorem zsmul_star_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (m : ℤ)
    {u : B} (hu : u ∈ SkewLeftBrace.leftPower B 1) (c : B) :
    PaperLib.SkewLeftBrace.star (m • u) c = m • PaperLib.SkewLeftBrace.star u c := by
  rw [← zpow_eq_zsmul_of_mem_leftPower_one hB3 hu m, zpow_star_of_leftPower_two_eq_bot hB3 u m c]

/-- Left finite sum law of star on $B^2$ when $B^3 = \bot$:
$(\sum_{i \in s} f(i)) \ast c = \sum_{i \in s} (f(i) \ast c)$ when $f(i) \in B^2$ for all
$i \in s$. -/
theorem finset_sum_star_of_mem_leftPower_one (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    {ι : Type*} (s : Finset ι) (f : ι → B) (hf : ∀ i ∈ s, f i ∈ SkewLeftBrace.leftPower B 1)
    (c : B) :
    PaperLib.SkewLeftBrace.star (∑ i ∈ s, f i) c =
      ∑ i ∈ s, PaperLib.SkewLeftBrace.star (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hmem : ∑ j ∈ s, f j ∈ SkewLeftBrace.leftPower B 1 :=
      (SkewLeftBrace.leftPower B 1).toAddSubgroup.sum_mem fun j hj ↦
        hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      add_star_of_mem_leftPower_one hB3 (hf i (Finset.mem_insert_self i s)) hmem,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma two_dvd_mul_pred_int (m : ℤ) : (2 : ℤ) ∣ m * (m - 1) := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private lemma int_tri_succ (m : ℤ) :
    (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
  have hdiv : (2 : ℤ) ∣ m * (m - 1) := two_dvd_mul_pred_int m
  have h1 : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by ring
  rw [h1, Int.add_ediv_of_dvd_left hdiv, Int.mul_ediv_cancel_left _ (by decide)]

private lemma int_tri_nat (m : ℕ) :
    ((m : ℤ) * ((m : ℤ) - 1) / 2) = ↑(m * (m - 1) / 2) := by
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    have hm1 : (↑(m + 1) : ℤ) * (↑(m + 1) - 1) = ↑((m + 1) * m) := by push_cast; ring
    have h2 : (2 : ℤ) = ↑(2 : ℕ) := rfl
    rw [hm1, h2, ← Int.natCast_ediv]

/-- Quadratic $\mathbb{Z}$-power law when $B^3 = \bot$:
$a^m = m \cdot a + \frac{m(m - 1)}{2} \cdot (a \ast a)$. -/
theorem zpow_eq_zsmul_add_star_self (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a : B) (m : ℤ) :
    a ^ m = m • a + (m * (m - 1) / 2) • PaperLib.SkewLeftBrace.star a a := by
  have hinv_a : a⁻¹ = -a + PaperLib.SkewLeftBrace.star a a := by
    have h0 : a⁻¹ * a = 0 := by rw [inv_mul_cancel, SkewLeftBrace.one_eq_zero]
    rw [mul_eq_add_add_star, inv_star_of_leftPower_two_eq_bot hB3 a a] at h0
    have h1 := congrArg (fun x ↦ x + (-a + PaperLib.SkewLeftBrace.star a a)) h0
    rw [zero_add] at h1
    have h2 :
        a⁻¹ + a + -PaperLib.SkewLeftBrace.star a a + (-a + PaperLib.SkewLeftBrace.star a a) =
          a⁻¹ := by
      abel
    rw [h2] at h1
    exact h1
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, mul_eq_add_add_star,
      zpow_star_of_leftPower_two_eq_bot hB3 a (m : ℤ) a, ih, int_tri_succ, add_zsmul, add_zsmul,
      one_zsmul]
    abel
  | pred m ih =>
    rw [zpow_sub, zpow_one, mul_eq_add_add_star,
      zpow_star_of_leftPower_two_eq_bot hB3 a (-(m : ℤ)) a⁻¹, hinv_a, star_add_right,
      star_neg_right, star_star_right_eq_zero hB3 a a a, add_zero, smul_neg, ih]
    have hstep : (-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2 =
        (-(m : ℤ)) * (-(m : ℤ) - 1) / 2 + 1 + (m : ℤ) := by
      have h1 : (-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) =
          (-(m : ℤ)) * (-(m : ℤ) - 1) + 2 * (1 + (m : ℤ)) := by ring
      have hdiv : (2 : ℤ) ∣ (-(m : ℤ)) * (-(m : ℤ) - 1) := two_dvd_mul_pred_int (-(m : ℤ))
      rw [h1, Int.add_ediv_of_dvd_left hdiv, Int.mul_ediv_cancel_left _ (by decide), add_assoc]
    have hgoal : (-(m : ℤ) - 1) • a +
          ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2) • PaperLib.SkewLeftBrace.star a a =
        (-(m : ℤ) • a +
            (-(m : ℤ) * (-(m : ℤ) - 1) / 2) • PaperLib.SkewLeftBrace.star a a) +
          (-a + PaperLib.SkewLeftBrace.star a a) +
          -(-(m : ℤ) • PaperLib.SkewLeftBrace.star a a) := by
      rw [hstep, add_zsmul, add_zsmul, one_zsmul,
        show (-(m : ℤ) - 1 : ℤ) = -(m : ℤ) + (-1 : ℤ) by ring,
        add_zsmul, neg_one_zsmul, neg_smul, neg_smul, neg_neg]
      abel
    exact hgoal.symm

/-- Quadratic $\mathbb{N}$-power law when $B^3 = \bot$:
$a^m = m \cdot a + \frac{m(m - 1)}{2} \cdot (a \ast a)$. -/
theorem npow_eq_nsmul_add_star_self (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a : B) (m : ℕ) :
    a ^ m = m • a + (m * (m - 1) / 2) • PaperLib.SkewLeftBrace.star a a := by
  have hz := zpow_eq_zsmul_add_star_self hB3 a (m : ℤ)
  rw [zpow_natCast, natCast_zsmul, int_tri_nat, natCast_zsmul] at hz
  exact hz

/-- Multiplicative expression for $m \cdot a$ when $B^3 = \bot$:
$m \cdot a = a^m \cdot (a \ast a)^{-(m(m - 1)/2)}$. -/
theorem zsmul_eq_zpow_mul_star_self (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (a : B) (m : ℤ) :
    m • a = a ^ m * PaperLib.SkewLeftBrace.star a a ^ (-(m * (m - 1) / 2)) := by
  have haa : PaperLib.SkewLeftBrace.star a a ∈ SkewLeftBrace.leftPower B 1 := by
    rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
    refine PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ a) ?_
    rw [SkewLeftBrace.leftSeries_zero, AddSubgroup.closure_univ]
    exact AddSubgroup.mem_top a
  have hpow_mem :
      PaperLib.SkewLeftBrace.star a a ^ (-(m * (m - 1) / 2)) ∈ SkewLeftBrace.leftPower B 1 :=
    (SkewLeftBrace.leftPower B 1).toSubgroup.zpow_mem haa _
  rw [mul_eq_add_of_mem_leftPower_one hB3 (a ^ m) hpow_mem,
    zpow_eq_zsmul_of_mem_leftPower_one hB3 haa, zpow_eq_zsmul_add_star_self hB3 a m, neg_smul,
    add_neg_cancel_right]

/-- Left scalar formula for star when $B^3 = \bot$:
$(m \cdot a) \ast c = m \cdot (a \ast c) - \frac{m(m - 1)}{2} \cdot ((a \ast a) \ast c)$. -/
theorem zsmul_star_of_leftPower_two_eq_bot (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (m : ℤ)
    (a c : B) :
    PaperLib.SkewLeftBrace.star (m • a) c =
      m • PaperLib.SkewLeftBrace.star a c -
        (m * (m - 1) / 2) •
          PaperLib.SkewLeftBrace.star (PaperLib.SkewLeftBrace.star a a) c := by
  rw [zsmul_eq_zpow_mul_star_self hB3 a m, mul_star_of_leftPower_two_eq_bot hB3,
    zpow_star_of_leftPower_two_eq_bot hB3, zpow_star_of_leftPower_two_eq_bot hB3,
    neg_smul, ← sub_eq_add_neg]

/-- Bilinear-quadratic integer scalar star law when $B^3 = \bot$:
$(m \cdot a) \ast (n \cdot c) = (n m) \cdot (a \ast c) -
\frac{n m (m - 1)}{2} \cdot ((a \ast a) \ast c)$. -/
theorem zsmul_star_zsmul_of_leftPower_two_eq_bot (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    (m n : ℤ) (a c : B) :
    PaperLib.SkewLeftBrace.star (m • a) (n • c) =
      (n * m) • PaperLib.SkewLeftBrace.star a c -
        (n * m * (m - 1) / 2) •
          PaperLib.SkewLeftBrace.star (PaperLib.SkewLeftBrace.star a a) c := by
  have hdiv : (2 : ℤ) ∣ m * (m - 1) := two_dvd_mul_pred_int m
  have hmul_div : n * m * (m - 1) / 2 = n * (m * (m - 1) / 2) := by
    rw [mul_assoc, Int.mul_ediv_assoc _ hdiv]
  rw [star_zsmul_right, zsmul_star_of_leftPower_two_eq_bot hB3 m a c, smul_sub, ← mul_smul,
    ← mul_smul, hmul_div]

end ClassTwoIdentities

/-! ### 3. Star-Symmetry, Right Nilpotency Class Bound $B^{(4)} = \bot$, and Sharpness -/

section RightClassThree

variable {B : Type*} [LeftBrace B]

/-- Commutator identity in $(B, \cdot)$ when $B^3 = \bot$:
$(y \cdot x)^{-1} \cdot (x \cdot y) = x \ast y - y \ast x$. -/
theorem inv_mul_mul_eq_star_sub_star (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) (x y : B) :
    (y * x)⁻¹ * (x * y) =
      PaperLib.SkewLeftBrace.star x y - PaperLib.SkewLeftBrace.star y x := by
  have hdiff :
      PaperLib.SkewLeftBrace.star x y - PaperLib.SkewLeftBrace.star y x ∈
        SkewLeftBrace.leftPower B 1 := by
    rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
    refine (PaperLib.SkewLeftBrace.starSubgroup (Set.univ : Set B) _).sub_mem ?_ ?_ <;>
      · refine PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ _) ?_
        rw [SkewLeftBrace.leftSeries_zero, AddSubgroup.closure_univ]
        exact AddSubgroup.mem_top _
  symm
  apply eq_inv_mul_of_mul_eq
  rw [mul_eq_add_of_mem_leftPower_one hB3 (y * x) hdiff, mul_eq_add_add_star y x,
    mul_eq_add_add_star x y]
  abel

/-- Star-symmetry in the first two arguments when $B^3 = \bot$:
$(x \ast y) \ast z = (y \ast x) \ast z$. -/
theorem star_star_comm_of_leftPower_two_eq_bot (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    (x y z : B) :
    PaperLib.SkewLeftBrace.star (PaperLib.SkewLeftBrace.star x y) z =
      PaperLib.SkewLeftBrace.star (PaperLib.SkewLeftBrace.star y x) z := by
  have hxy : PaperLib.SkewLeftBrace.star x y ∈ SkewLeftBrace.leftPower B 1 := by
    rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
    refine PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ x) ?_
    rw [SkewLeftBrace.leftSeries_zero, AddSubgroup.closure_univ]
    exact AddSubgroup.mem_top y
  have hyx : PaperLib.SkewLeftBrace.star y x ∈ SkewLeftBrace.leftPower B 1 := by
    rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
    refine PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ y) ?_
    rw [SkewLeftBrace.leftSeries_zero, AddSubgroup.closure_univ]
    exact AddSubgroup.mem_top x
  apply sub_eq_zero.mp
  rw [← sub_star_of_mem_leftPower_one hB3 hxy hyx z, ← inv_mul_mul_eq_star_sub_star hB3 x y,
    mul_star_of_leftPower_two_eq_bot hB3, inv_star_of_leftPower_two_eq_bot hB3,
    mul_star_of_leftPower_two_eq_bot hB3, mul_star_of_leftPower_two_eq_bot hB3]
  abel

/-- For $u \in B^2$ and $y, z \in B$, $(u \ast y) \ast z = 0$ when $B^3 = \bot$. -/
theorem star_mem_leftPower_one_star_eq_zero (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    {u : B} (hu : u ∈ SkewLeftBrace.leftPower B 1) (y z : B) :
    PaperLib.SkewLeftBrace.star (PaperLib.SkewLeftBrace.star u y) z = 0 := by
  rw [star_star_comm_of_leftPower_two_eq_bot hB3 u y z,
    star_eq_zero_of_mem_leftPower_one hB3 y hu, PaperLib.SkewLeftBrace.star_zero_left]

/-- Equality of $B^{(2)}$ and $B^2$ (`rightPower B 1` and `leftPower B 1`). -/
theorem mem_rightPower_one_iff_mem_leftPower_one {x : B} :
    x ∈ SkewLeftBrace.rightPower B 1 ↔ x ∈ SkewLeftBrace.leftPower B 1 := by
  rw [SkewLeftBrace.mem_rightPower_iff, SkewLeftBrace.mem_leftPower_iff,
    SkewLeftBrace.rightSeries_succ, SkewLeftBrace.leftSeries_succ,
    SkewLeftBrace.rightSeries_zero, SkewLeftBrace.leftSeries_zero, AddSubgroup.closure_univ]
  rfl

/-- For any $w \in B^{(3)}$ (`rightPower B 2`) and $z \in B$, $w \ast z = 0$ when $B^3 = \bot$. -/
theorem star_eq_zero_of_mem_rightPower_two (hB3 : SkewLeftBrace.leftPower B 2 = ⊥)
    {w : B} (hw : w ∈ SkewLeftBrace.rightPower B 2) (z : B) :
    PaperLib.SkewLeftBrace.star w z = 0 := by
  let L : AddSubgroup B :=
    { carrier := {a : B |
        a ∈ SkewLeftBrace.leftPower B 1 ∧ PaperLib.SkewLeftBrace.star a z = 0}
      zero_mem' := ⟨zero_mem _, PaperLib.SkewLeftBrace.star_zero_left z⟩
      add_mem' := fun {a b} ha hb ↦ ⟨add_mem ha.1 hb.1, by
        change PaperLib.SkewLeftBrace.star (a + b) z = 0
        rw [add_star_of_mem_leftPower_one hB3 ha.1 hb.1 z, ha.2, hb.2, add_zero]⟩
      neg_mem' := fun {a} ha ↦ ⟨neg_mem ha.1, by
        change PaperLib.SkewLeftBrace.star (-a) z = 0
        rw [neg_star_of_mem_leftPower_one hB3 ha.1 z, ha.2, neg_zero]⟩ }
  have hle :
      PaperLib.SkewLeftBrace.starSubgroup (SkewLeftBrace.rightPower B 1 : Set B) Set.univ ≤ L := by
    rw [PaperLib.SkewLeftBrace.starSubgroup_le_iff]
    intro u hu y _
    have hu' : u ∈ SkewLeftBrace.leftPower B 1 := mem_rightPower_one_iff_mem_leftPower_one.mp hu
    have hmem : PaperLib.SkewLeftBrace.star u y ∈ SkewLeftBrace.leftPower B 1 := by
      rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
      refine PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ u) ?_
      rw [SkewLeftBrace.leftSeries_zero, AddSubgroup.closure_univ]
      exact AddSubgroup.mem_top y
    exact ⟨hmem, star_mem_leftPower_one_star_eq_zero hB3 hu' y z⟩
  have hw' : w ∈ L := hle (by
    rw [← SkewLeftBrace.toAddSubgroup_rightPower_succ]
    exact hw)
  exact hw'.2

/-- **Main bound**: every left brace $B$ with $B^3 = \bot$ satisfies $B^{(4)} = \bot$
(`rightPower B 3 = ⊥`). -/
theorem rightPower_three_eq_bot_of_leftPower_two_eq_bot
    (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) :
    SkewLeftBrace.rightPower B 3 = ⊥ := by
  apply PaperLib.SkewLeftBrace.Ideal.toAddSubgroup_injective
  rw [SkewLeftBrace.toAddSubgroup_rightPower_succ,
    PaperLib.SkewLeftBrace.Ideal.toAddSubgroup_bot,
    eq_bot_iff, PaperLib.SkewLeftBrace.starSubgroup_le_iff]
  intro w hw z _
  rw [AddSubgroup.mem_bot]
  exact star_eq_zero_of_mem_rightPower_two hB3 hw z

/-- Every left brace $B$ with $B^3 = \bot$ is right nilpotent. -/
theorem isRightNilpotent_of_leftPower_two_eq_bot
    (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) :
    SkewLeftBrace.IsRightNilpotent B :=
  ⟨⟨3, rightPower_three_eq_bot_of_leftPower_two_eq_bot hB3⟩⟩

/-- Every left brace $B$ with $B^3 = \bot$ is centrally nilpotent. -/
theorem isCentrallyNilpotent_of_leftPower_two_eq_bot
    (hB3 : SkewLeftBrace.leftPower B 2 = ⊥) :
    SkewLeftBrace.IsCentrallyNilpotent B :=
  isCentrallyNilpotent_iff_left_and_right.mpr
    ⟨⟨⟨2, hB3⟩⟩, isRightNilpotent_of_leftPower_two_eq_bot hB3⟩

end RightClassThree

/-! ### 4. Sharpness Witnesses on $\mathbb{Z}^3$ and $\mathbb{Z}/4\mathbb{Z}$ -/

section SharpnessWitnesses

/-- Carrier for the sharpness left brace on $\mathbb{Z}^3$ with multiplication
$(d_1, d_2, d_3) \cdot (e_1, e_2, e_3) = (d_1 + e_1,\; d_2 + e_2 + d_1 e_1,\;
d_3 + e_3 + (d_2 - d_1(d_1 - 1)/2) e_1)$, which has $B^3 = \bot$ and $B^{(3)} \ne \bot$. -/
structure IntCubeClassTwoBrace where
  /-- Construct an element of `IntCubeClassTwoBrace` from a triple in $\mathbb{Z} \times
  \mathbb{Z} \times \mathbb{Z}$. -/
  mk ::
  /-- Underlying triple $(d_1, d_2, d_3) \in \mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}$. -/
  val : ℤ × ℤ × ℤ
  deriving DecidableEq

namespace IntCubeClassTwoBrace

private def tri (x : ℤ) : ℤ := x * (x - 1) / 2

private theorem tri_add (x y : ℤ) : tri (x + y) = tri x + tri y + x * y := by
  have hx : (2 : ℤ) ∣ x * (x - 1) := two_dvd_mul_pred_int x
  have hy : (2 : ℤ) ∣ y * (y - 1) := two_dvd_mul_pred_int y
  have hxy : (x + y) * (x + y - 1) = x * (x - 1) + y * (y - 1) + 2 * (x * y) := by ring
  dsimp only [tri]
  rw [hxy, Int.add_ediv_of_dvd_left (dvd_add hx hy), Int.add_ediv_of_dvd_left hx,
    Int.mul_ediv_cancel_left _ (by decide)]

private theorem tri_neg_add (x : ℤ) : tri (-x) + tri x = x * x := by
  have hx := tri_add (-x) x
  have h0 : tri 0 = 0 := by decide
  rw [neg_add_cancel, h0] at hx
  linarith

private theorem tri_zero : tri 0 = 0 := by decide

/-- Extensionality for `IntCubeClassTwoBrace`. -/
@[ext]
theorem ext {x y : IntCubeClassTwoBrace} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Equivalence between `IntCubeClassTwoBrace` and `ℤ × ℤ × ℤ`. -/
def equiv : IntCubeClassTwoBrace ≃ ℤ × ℤ × ℤ := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional expansion of `IntCubeClassTwoBrace.equiv`. -/
theorem equiv_def : equiv = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `IntCubeClassTwoBrace.equiv`. -/
@[simp, grind =]
theorem equiv_apply (x : IntCubeClassTwoBrace) : equiv x = x.val := rfl

/-- Evaluation of `(IntCubeClassTwoBrace.equiv).symm`. -/
@[simp, grind =]
theorem equiv_symm_apply (v : ℤ × ℤ × ℤ) : equiv.symm v = mk v := rfl

/-- `IntCubeClassTwoBrace` is nontrivial. -/
instance instNontrivial : Nontrivial IntCubeClassTwoBrace :=
  ⟨⟨mk (0, 0, 0), mk (1, 0, 0), by decide⟩⟩

/-- Additive commutative group structure on `IntCubeClassTwoBrace` inherited from `ℤ × ℤ × ℤ`. -/
instance instAddCommGroup : AddCommGroup IntCubeClassTwoBrace where
  zero := mk 0
  add x y := mk (x.val + y.val)
  neg x := mk (-x.val)
  sub x y := mk (x.val - y.val)
  nsmul n x := mk (n • x.val)
  zsmul n x := mk (n • x.val)
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  add_comm x y := ext (add_comm x.val y.val)

/-- Multiplicative group structure on `IntCubeClassTwoBrace`. -/
instance instGroup : Group IntCubeClassTwoBrace where
  one := mk (0, 0, 0)
  mul d e :=
    mk (d.val.1 + e.val.1,
      d.val.2.1 + e.val.2.1 + d.val.1 * e.val.1,
      d.val.2.2 + e.val.2.2 + (d.val.2.1 - d.val.1 * (d.val.1 - 1) / 2) * e.val.1)
  inv d :=
    mk (-d.val.1,
      -d.val.2.1 + d.val.1 * d.val.1,
      -d.val.2.2 + (d.val.2.1 - d.val.1 * (d.val.1 - 1) / 2) * d.val.1)
  mul_assoc d e f := by
    ext
    · change d.val.1 + e.val.1 + f.val.1 = d.val.1 + (e.val.1 + f.val.1)
      ring
    · change d.val.2.1 + e.val.2.1 + d.val.1 * e.val.1 + f.val.2.1 +
          (d.val.1 + e.val.1) * f.val.1 =
        d.val.2.1 + (e.val.2.1 + f.val.2.1 + e.val.1 * f.val.1) +
          d.val.1 * (e.val.1 + f.val.1)
      ring
    · change d.val.2.2 + e.val.2.2 + (d.val.2.1 - tri d.val.1) * e.val.1 + f.val.2.2 +
          (d.val.2.1 + e.val.2.1 + d.val.1 * e.val.1 - tri (d.val.1 + e.val.1)) * f.val.1 =
        d.val.2.2 + (e.val.2.2 + f.val.2.2 + (e.val.2.1 - tri e.val.1) * f.val.1) +
          (d.val.2.1 - tri d.val.1) * (e.val.1 + f.val.1)
      rw [tri_add]
      ring
  one_mul d := by
    ext
    · change (0 : ℤ) + d.val.1 = d.val.1
      ring
    · change (0 : ℤ) + d.val.2.1 + 0 * d.val.1 = d.val.2.1
      ring
    · change (0 : ℤ) + d.val.2.2 + (0 - tri 0) * d.val.1 = d.val.2.2
      rw [tri_zero]
      ring
  mul_one d := by
    ext
    · change d.val.1 + 0 = d.val.1
      ring
    · change d.val.2.1 + 0 + d.val.1 * 0 = d.val.2.1
      ring
    · change d.val.2.2 + 0 + (d.val.2.1 - tri d.val.1) * 0 = d.val.2.2
      ring
  inv_mul_cancel d := by
    ext
    · change -d.val.1 + d.val.1 = 0
      ring
    · change -d.val.2.1 + d.val.1 * d.val.1 + d.val.2.1 + (-d.val.1) * d.val.1 = 0
      ring
    · change -d.val.2.2 + (d.val.2.1 - tri d.val.1) * d.val.1 + d.val.2.2 +
          (-d.val.2.1 + d.val.1 * d.val.1 - tri (-d.val.1)) * d.val.1 = 0
      have hq : tri (-d.val.1) = d.val.1 * d.val.1 - tri d.val.1 := by
        linarith [tri_neg_add d.val.1]
      rw [hq]
      ring

/-- Left brace structure on `IntCubeClassTwoBrace`. -/
instance instLeftBrace : LeftBrace IntCubeClassTwoBrace where
  mul_add_add_self d e f := by
    ext
    · change d.val.1 + (e.val.1 + f.val.1) + d.val.1 =
        (d.val.1 + e.val.1) + (d.val.1 + f.val.1)
      ring
    · change d.val.2.1 + (e.val.2.1 + f.val.2.1) + d.val.1 * (e.val.1 + f.val.1) + d.val.2.1 =
        (d.val.2.1 + e.val.2.1 + d.val.1 * e.val.1) +
          (d.val.2.1 + f.val.2.1 + d.val.1 * f.val.1)
      ring
    · change d.val.2.2 + (e.val.2.2 + f.val.2.2) +
          (d.val.2.1 - d.val.1 * (d.val.1 - 1) / 2) * (e.val.1 + f.val.1) + d.val.2.2 =
        (d.val.2.2 + e.val.2.2 + (d.val.2.1 - d.val.1 * (d.val.1 - 1) / 2) * e.val.1) +
          (d.val.2.2 + f.val.2.2 + (d.val.2.1 - d.val.1 * (d.val.1 - 1) / 2) * f.val.1)
      ring

/-- Star product formula in `IntCubeClassTwoBrace`:
$d \ast e = (0,\; d_1 e_1,\; (d_2 - d_1(d_1 - 1)/2) e_1)$. -/
@[grind =]
theorem val_star (d e : IntCubeClassTwoBrace) :
    (PaperLib.SkewLeftBrace.star d e).val =
      (0, d.val.1 * e.val.1, (d.val.2.1 - d.val.1 * (d.val.1 - 1) / 2) * e.val.1) := by
  change (-d + d * e - e).val = _
  ext
  · change -d.val.1 + (d.val.1 + e.val.1) - e.val.1 = 0
    ring
  · change -d.val.2.1 + (d.val.2.1 + e.val.2.1 + d.val.1 * e.val.1) - e.val.2.1 =
      d.val.1 * e.val.1
    ring
  · change -d.val.2.2 +
        (d.val.2.2 + e.val.2.2 + (d.val.2.1 - tri d.val.1) * e.val.1) - e.val.2.2 =
      (d.val.2.1 - tri d.val.1) * e.val.1
    ring

/-- Every star product in `IntCubeClassTwoBrace` has first coordinate $0$. -/
theorem leftPower_one_fst_eq_zero {u : IntCubeClassTwoBrace}
    (hu : u ∈ SkewLeftBrace.leftPower IntCubeClassTwoBrace 1) : u.val.1 = 0 := by
  have hle : (SkewLeftBrace.leftPower IntCubeClassTwoBrace 1).toAddSubgroup ≤
      { carrier := {x : IntCubeClassTwoBrace | x.val.1 = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by
          change a.val.1 + b.val.1 = 0
          rw [ha, hb, add_zero]
        neg_mem' := fun {a} ha ↦ by
          change -a.val.1 = 0
          rw [ha, neg_zero] } := by
    rw [SkewLeftBrace.toAddSubgroup_leftPower, SkewLeftBrace.leftSeries_succ,
      PaperLib.SkewLeftBrace.starSubgroup_le_iff]
    intro d _ e _
    change (PaperLib.SkewLeftBrace.star d e).val.1 = 0
    rw [val_star]
  exact hle hu

/-- `IntCubeClassTwoBrace` has left nilpotency class at most two ($B^3 = \bot$). -/
theorem leftPower_two_eq_bot : SkewLeftBrace.leftPower IntCubeClassTwoBrace 2 = ⊥ := by
  apply PaperLib.SkewLeftBrace.Subbrace.toAddSubgroup_injective
  rw [SkewLeftBrace.toAddSubgroup_leftPower_succ, PaperLib.SkewLeftBrace.Subbrace.toAddSubgroup_bot,
    eq_bot_iff, PaperLib.SkewLeftBrace.starSubgroup_le_iff]
  intro d _ u hu
  rw [AddSubgroup.mem_bot]
  apply ext
  rw [val_star, leftPower_one_fst_eq_zero hu]
  change (0, d.val.1 * 0, (d.val.2.1 - tri d.val.1) * 0) = ((0, 0, 0) : ℤ × ℤ × ℤ)
  simp

/-- In `IntCubeClassTwoBrace`, $B^{(3)} \ne \bot$. -/
theorem rightPower_two_ne_bot : SkewLeftBrace.rightPower IntCubeClassTwoBrace 2 ≠ ⊥ := by
  intro hbot
  have h12 : PaperLib.SkewLeftBrace.star (mk (1, 0, 0)) (mk (1, 0, 0)) = mk (0, 1, 0) := by
    apply ext
    rw [val_star]
    decide
  have hmem1 : mk (0, 1, 0) ∈ SkewLeftBrace.rightPower IntCubeClassTwoBrace 1 := by
    rw [← h12, SkewLeftBrace.mem_rightPower_iff, SkewLeftBrace.rightSeries_succ]
    refine PaperLib.SkewLeftBrace.star_mem_starSubgroup ?_ (Set.mem_univ _)
    rw [SkewLeftBrace.rightSeries_zero, AddSubgroup.closure_univ]
    exact AddSubgroup.mem_top _
  have h23 : PaperLib.SkewLeftBrace.star (mk (0, 1, 0)) (mk (1, 0, 0)) = mk (0, 0, 1) := by
    apply ext
    rw [val_star]
    decide
  have hmem2 : mk (0, 0, 1) ∈ SkewLeftBrace.rightPower IntCubeClassTwoBrace 2 := by
    rw [← h23, ← PaperLib.SkewLeftBrace.Ideal.mem_toAddSubgroup,
      SkewLeftBrace.toAddSubgroup_rightPower_succ]
    exact PaperLib.SkewLeftBrace.star_mem_starSubgroup hmem1 (Set.mem_univ _)
  rw [hbot, PaperLib.SkewLeftBrace.Ideal.mem_bot] at hmem2
  have hval : (mk (0, 0, 1)).val = (0 : ℤ × ℤ × ℤ) := congrArg val hmem2
  revert hval
  decide

end IntCubeClassTwoBrace

/-- **Sharpness witness (right nilpotency class $3$)**: there exists a nontrivial left brace $B$
satisfying $B^3 = \bot$ and $B^{(3)} \ne \bot$. -/
theorem exists_leftPower_two_eq_bot_and_rightPower_two_ne_bot :
    ∃ (B : Type) (_ : LeftBrace B),
      Nontrivial B ∧ SkewLeftBrace.leftPower B 2 = ⊥ ∧ SkewLeftBrace.rightPower B 2 ≠ ⊥ :=
  ⟨IntCubeClassTwoBrace, inferInstance, inferInstance,
    IntCubeClassTwoBrace.leftPower_two_eq_bot, IntCubeClassTwoBrace.rightPower_two_ne_bot⟩

/-- **Sharpness witness (non-trivial left brace of left and right class $2$)**: on
`ZMod4LeftBrace`, $B^2 \ne \bot$ while $B^3 = \bot$ and $B^{(3)} = \bot$. -/
theorem exists_leftPower_two_eq_bot_and_rightPower_two_eq_bot_not_isTrivial :
    ∃ (B : Type) (_ : LeftBrace B),
      Nontrivial B ∧ SkewLeftBrace.leftPower B 1 ≠ ⊥ ∧
        SkewLeftBrace.leftPower B 2 = ⊥ ∧ SkewLeftBrace.rightPower B 2 = ⊥ := by
  have hstar_two : ∀ x y z : ZMod4LeftBrace,
      PaperLib.SkewLeftBrace.star x (PaperLib.SkewLeftBrace.star y z) = 0 ∧
        PaperLib.SkewLeftBrace.star (PaperLib.SkewLeftBrace.star x y) z = 0 := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    constructor <;> (ext; revert x y z; decide)
  have h1_ne : SkewLeftBrace.leftPower ZMod4LeftBrace 1 ≠ ⊥ := by
    intro h
    have hmem :
        PaperLib.SkewLeftBrace.star (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1) ∈
          SkewLeftBrace.leftPower ZMod4LeftBrace 1 := by
      rw [SkewLeftBrace.mem_leftPower_iff, SkewLeftBrace.leftSeries_succ]
      refine PaperLib.SkewLeftBrace.star_mem_starSubgroup (Set.mem_univ _) ?_
      rw [SkewLeftBrace.leftSeries_zero, AddSubgroup.closure_univ]
      exact AddSubgroup.mem_top _
    rw [h, PaperLib.SkewLeftBrace.Subbrace.mem_bot] at hmem
    have hval :
        (PaperLib.SkewLeftBrace.star (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1)).val = 0 :=
      congrArg ZMod4LeftBrace.val hmem
    revert hval
    decide
  have hl2 : SkewLeftBrace.leftPower ZMod4LeftBrace 2 = ⊥ := by
    apply PaperLib.SkewLeftBrace.Subbrace.toAddSubgroup_injective
    rw [SkewLeftBrace.toAddSubgroup_leftPower_succ,
      PaperLib.SkewLeftBrace.Subbrace.toAddSubgroup_bot,
      eq_bot_iff, PaperLib.SkewLeftBrace.starSubgroup_le_iff]
    intro x _ y hy
    have hle : (SkewLeftBrace.leftPower ZMod4LeftBrace 1).toAddSubgroup ≤
        { carrier := {w : ZMod4LeftBrace | PaperLib.SkewLeftBrace.star x w = 0}
          zero_mem' := by rw [Set.mem_ofPred_eq, PaperLib.SkewLeftBrace.star_zero_right]
          add_mem' := fun {u v} hu hv ↦ by
            change PaperLib.SkewLeftBrace.star x (u + v) = 0
            rw [star_add_right, hu, hv, add_zero]
          neg_mem' := fun {u} hu ↦ by
            change PaperLib.SkewLeftBrace.star x (-u) = 0
            rw [star_neg_right, hu, neg_zero] } := by
      rw [SkewLeftBrace.toAddSubgroup_leftPower, SkewLeftBrace.leftSeries_succ,
        PaperLib.SkewLeftBrace.starSubgroup_le_iff]
      intro a _ b _
      exact (hstar_two x a b).1
    exact AddSubgroup.mem_bot.mpr (hle hy)
  have hr2 : SkewLeftBrace.rightPower ZMod4LeftBrace 2 = ⊥ := by
    apply PaperLib.SkewLeftBrace.Ideal.toAddSubgroup_injective
    rw [SkewLeftBrace.toAddSubgroup_rightPower_succ,
      PaperLib.SkewLeftBrace.Ideal.toAddSubgroup_bot,
      eq_bot_iff, PaperLib.SkewLeftBrace.starSubgroup_le_iff]
    intro x hx z _
    have hle : (SkewLeftBrace.rightPower ZMod4LeftBrace 1).toAddSubgroup ≤
        { carrier := {w : ZMod4LeftBrace |
            w ∈ SkewLeftBrace.rightPower ZMod4LeftBrace 1 ∧
              PaperLib.SkewLeftBrace.star w z = 0}
          zero_mem' := ⟨zero_mem _, PaperLib.SkewLeftBrace.star_zero_left z⟩
          add_mem' := fun {u v} hu hv ↦ ⟨add_mem hu.1 hv.1, by
            change PaperLib.SkewLeftBrace.star (u + v) z = 0
            rw [add_star_of_mem_leftPower_one hl2
                (mem_rightPower_one_iff_mem_leftPower_one.mp hu.1)
                (mem_rightPower_one_iff_mem_leftPower_one.mp hv.1) z,
              hu.2, hv.2, add_zero]⟩
          neg_mem' := fun {u} hu ↦ ⟨neg_mem hu.1, by
            change PaperLib.SkewLeftBrace.star (-u) z = 0
            rw [neg_star_of_mem_leftPower_one hl2
                (mem_rightPower_one_iff_mem_leftPower_one.mp hu.1) z,
              hu.2, neg_zero]⟩ } := by
      rw [SkewLeftBrace.toAddSubgroup_rightPower, SkewLeftBrace.rightSeries_succ,
        PaperLib.SkewLeftBrace.starSubgroup_le_iff]
      intro a _ b _
      refine ⟨?_, (hstar_two a b z).2⟩
      rw [SkewLeftBrace.mem_rightPower_iff, SkewLeftBrace.rightSeries_succ]
      refine PaperLib.SkewLeftBrace.star_mem_starSubgroup ?_ (Set.mem_univ b)
      rw [SkewLeftBrace.rightSeries_zero, AddSubgroup.closure_univ]
      exact AddSubgroup.mem_top a
    exact AddSubgroup.mem_bot.mpr (hle hx).2
  exact ⟨ZMod4LeftBrace, inferInstance, inferInstance, h1_ne, hl2, hr2⟩

end SharpnessWitnesses

end LeftBrace
