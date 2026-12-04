module

public import PaperLib.Algebra.Quandle.RightAction
public import PaperLib.Algebra.LeftBrace.YangBaxter

/-!
# Right-Action Ternary Shelves, Ternary Racks, and Right-Crossing Yang--Baxter Solutions

This module develops right-action ternary shelves and ternary racks together with the bidirectional
bridges to binary right-action shelves and racks and the Andruskiewitsch--Graña characterization of
right-crossing set-theoretic solutions of the Yang--Baxter equation:

- **Ternary shelves and racks**: `PaperLib.RightTernaryShelf`, `PaperLib.RightTernaryRack`,
  right-translation equivalences `PaperLib.RightTernaryRack.actEquiv`, cancellation laws, inverse
  self-distributivity, direct products, bundled morphisms `PaperLib.RightTernaryShelfHom`, bundled
  equivalences `PaperLib.RightTernaryShelfEquiv`, automorphism groups, and inner automorphisms
  `PaperLib.RightTernaryRack.innerAut`.
- **Binary-to-ternary and ternary-to-binary bridges**: `PaperLib.Quandle.RightRack.ToTernary`
  equipping a binary right shelf or rack with the iterated operation $T(x, y, z) = x \triangleright
  (y \triangleright z)$ (Elhamdadi--Green--Makhlouf), and `PaperLib.RightTernaryRack.ProdSquare`
  equipping the Cartesian square $X \times X$ of a ternary right shelf or rack with the binary
  operation $(x_1, x_2) \triangleright (y_1, y_2) = (T(x_1, y_1, y_2), T(x_2, y_1, y_2))$
  (Elhamdadi--Saito--Zappala), together with functorial action on morphisms and equivalences.
- **Right-crossing Yang--Baxter braiding**: `PaperLib.YangBaxter.rightCrossingBraiding` mapping
  $(x, y) \mapsto (y, x \triangleright y)$, equivalence of the Yang--Baxter equation with right
  self-distributivity and of bijectivity with right-rack invertibility, set-theoretic Yang--Baxter
  homomorphisms `PaperLib.YangBaxter.IsYBEHom`, functoriality of
  `PaperLib.Quandle.RightShelf.rightCrossingBraiding`, and nontrivial witnesses from the
  three-element dihedral quandle.

## Main definitions

- `PaperLib.RightTernaryShelf`, `PaperLib.RightTernaryRack`,
  `PaperLib.RightTernaryRack.actEquiv`, `PaperLib.RightTernaryShelfHom`,
  `PaperLib.RightTernaryShelfEquiv`, `PaperLib.RightTernaryShelf.IsTrivial`,
  `PaperLib.RightTernaryRack.innerAut`.
- `PaperLib.Quandle.RightRack.ToTernary`, `PaperLib.Quandle.RightRack.ToTernary.equiv`,
  `PaperLib.Quandle.RightRack.ToTernary.mapHom`,
  `PaperLib.Quandle.RightRack.ToTernary.mapEquiv`.
- `PaperLib.RightTernaryRack.ProdSquare`, `PaperLib.RightTernaryRack.ProdSquare.equiv`,
  `PaperLib.RightTernaryRack.ProdSquare.mapHom`,
  `PaperLib.RightTernaryRack.ProdSquare.mapEquiv`.
- `PaperLib.YangBaxter.rightCrossingBraiding`, `PaperLib.YangBaxter.IsYBEHom`,
  `PaperLib.Quandle.RightShelf.rightCrossingBraiding`,
  `PaperLib.Quandle.RightRack.rightCrossingBraidingEquiv`.

## Main results

- `PaperLib.RightTernaryRack.self_distrib₃_inv`, `PaperLib.RightTernaryShelfHom.map_invAct₃`,
  `PaperLib.RightTernaryShelfEquiv.instGroup`,
  `PaperLib.Quandle.RightRack.ToTernary.instRightTernaryShelf`,
  `PaperLib.Quandle.RightRack.ToTernary.instRightTernaryRack`,
  `PaperLib.RightTernaryRack.ProdSquare.instRightShelf`,
  `PaperLib.RightTernaryRack.ProdSquare.instRightRack`.
- `PaperLib.YangBaxter.isYBESolution_rightCrossingBraiding_iff`,
  `PaperLib.YangBaxter.bijective_rightCrossingBraiding_iff`,
  `PaperLib.YangBaxter.isYBESolution_and_bijective_rightCrossingBraiding_iff`,
  `PaperLib.YangBaxter.isYBEHom_rightCrossingBraiding_iff`.
- `PaperLib.Quandle.RightShelf.isYBESolution_rightCrossingBraiding`,
  `PaperLib.Quandle.RightRack.bijective_rightCrossingBraiding`,
  `PaperLib.Quandle.RightShelfHom.isYBEHom_rightCrossingBraiding`,
  `PaperLib.RightTernaryRack.exists_nontrivial_not_isTrivial`, and
  `PaperLib.Quandle.RightQuandle.not_isInvolutiveYBESolution_rightCrossingBraiding_dihedral3`.

## References

- N. Andruskiewitsch and M. Graña, *From racks to pointed Hopf algebras*, Advances in Mathematics
  **178** (2003), 177--243, DOI `10.1016/S0001-8708(02)00071-3`.
- P. Dehornoy, *Braids and Self-Distributivity*, Birkhäuser, Basel, 2000,
  DOI `10.1007/978-3-0348-8442-6`.
- M. Elhamdadi, M. Green, and A. Makhlouf, *Ternary Distributive Structures and Quandles*,
  Kyungpook Mathematical Journal **56** (2016), 1--27, DOI `10.5666/kmj.2016.56.1.1`.
- M. Elhamdadi and S. Nelson, *Quandles*, Student Mathematical Library **74**, American
  Mathematical Society, Providence, RI, 2015, DOI `10.1090/stml/074`.
- M. Elhamdadi, M. Saito, and E. Zappala, *Higher arity self-distributive operations in cascades
  and their cohomology*, Journal of Algebra and Its Applications **20** (2021).
- P. Etingof, T. Schedler, and A. Soloviev, *Set-theoretical solutions to the quantum Yang-Baxter
  equation*, Duke Mathematical Journal **100** (1999), 169--209,
  DOI `10.1215/S0012-7094-99-10007-X`.
-/

public section

namespace PaperLib

open scoped PaperLib.RightQuandles

universe u

/-! ### Right-Action Ternary Shelves and Ternary Racks -/

/-- A right-action ternary shelf: a carrier equipped with a ternary operation `act₃` satisfying
right ternary self-distributivity
`act₃ (act₃ x₁ x₂ x₃) y₁ y₂ = act₃ (act₃ x₁ y₁ y₂) (act₃ x₂ y₁ y₂) (act₃ x₃ y₁ y₂)`. -/
class RightTernaryShelf (α : Type u) where
  /-- Ternary right-action shelf operation $(x_1, x_2, x_3) \mapsto [x_1, x_2, x_3]$. -/
  act₃ : α → α → α → α
  /-- Right ternary self-distributivity:
  `act₃ (act₃ x₁ x₂ x₃) y₁ y₂ = act₃ (act₃ x₁ y₁ y₂) (act₃ x₂ y₁ y₂) (act₃ x₃ y₁ y₂)`. -/
  self_distrib₃ : ∀ x₁ x₂ x₃ y₁ y₂ : α,
    act₃ (act₃ x₁ x₂ x₃) y₁ y₂ = act₃ (act₃ x₁ y₁ y₂) (act₃ x₂ y₁ y₂) (act₃ x₃ y₁ y₂)

/-- A right-action ternary rack: a right-action ternary shelf whose right translation maps
`x ↦ act₃ x y₁ y₂` are bijective for all `y₁, y₂ : α`, witnessed by the inverse operation
`invAct₃`. -/
class RightTernaryRack (α : Type u) extends RightTernaryShelf α where
  /-- Inverse ternary right-action rack operation. -/
  invAct₃ : α → α → α → α
  /-- Left inverse law `invAct₃ (act₃ x y₁ y₂) y₁ y₂ = x`. -/
  left_inv₃ : ∀ y₁ y₂ : α,
    Function.LeftInverse (fun x ↦ invAct₃ x y₁ y₂) (fun x ↦ act₃ x y₁ y₂)
  /-- Right inverse law `act₃ (invAct₃ x y₁ y₂) y₁ y₂ = x`. -/
  right_inv₃ : ∀ y₁ y₂ : α,
    Function.RightInverse (fun x ↦ invAct₃ x y₁ y₂) (fun x ↦ act₃ x y₁ y₂)

/-- Bundled homomorphism between right-action ternary shelves. -/
structure RightTernaryShelfHom (S₁ S₂ : Type*)
    [RightTernaryShelf S₁] [RightTernaryShelf S₂] where
  /-- Underlying function of a ternary shelf homomorphism. -/
  toFun : S₁ → S₂
  /-- Preservation of the ternary shelf operation `act₃`. -/
  map_act₃' : ∀ x y z : S₁,
    toFun (RightTernaryShelf.act₃ x y z) =
      RightTernaryShelf.act₃ (toFun x) (toFun y) (toFun z)

/-- Bundled isomorphism between right-action ternary shelves. -/
structure RightTernaryShelfEquiv (S₁ S₂ : Type*)
    [RightTernaryShelf S₁] [RightTernaryShelf S₂]
    extends S₁ ≃ S₂, RightTernaryShelfHom S₁ S₂

/-- Underlying bijection of a `RightTernaryShelfEquiv`. -/
add_decl_doc RightTernaryShelfEquiv.toEquiv

/-- Underlying `RightTernaryShelfHom` of a `RightTernaryShelfEquiv`. -/
add_decl_doc RightTernaryShelfEquiv.toRightTernaryShelfHom

namespace RightTernaryShelf

/-- A right-action ternary shelf `S` is trivial if `act₃ x y z = x` for all `x, y, z : S`. -/
def IsTrivial (S : Type*) [RightTernaryShelf S] : Prop :=
  ∀ x y z : S, act₃ x y z = x

theorem isTrivial_def (S : Type*) [RightTernaryShelf S] :
    IsTrivial S = (∀ x y z : S, act₃ x y z = x) := by rfl

theorem isTrivial_iff {S : Type*} [RightTernaryShelf S] :
    IsTrivial S ↔ ∀ x y z : S, act₃ x y z = x := by rfl

/-- Coordinatewise right-action ternary shelf structure on a binary product `S₁ × S₂`. -/
instance instProd {S₁ S₂ : Type*} [RightTernaryShelf S₁] [RightTernaryShelf S₂] :
    RightTernaryShelf (S₁ × S₂) where
  act₃ p q r := (act₃ p.1 q.1 r.1, act₃ p.2 q.2 r.2)
  self_distrib₃ p₁ p₂ p₃ q₁ q₂ :=
    Prod.ext (self_distrib₃ p₁.1 p₂.1 p₃.1 q₁.1 q₂.1) (self_distrib₃ p₁.2 p₂.2 p₃.2 q₁.2 q₂.2)

@[simp, grind =]
theorem fst_act₃ {S₁ S₂ : Type*} [RightTernaryShelf S₁] [RightTernaryShelf S₂]
    (p q r : S₁ × S₂) : (act₃ p q r).1 = act₃ p.1 q.1 r.1 := by rfl

@[simp, grind =]
theorem snd_act₃ {S₁ S₂ : Type*} [RightTernaryShelf S₁] [RightTernaryShelf S₂]
    (p q r : S₁ × S₂) : (act₃ p q r).2 = act₃ p.2 q.2 r.2 := by rfl

/-- Coordinatewise right-action ternary shelf structure on an indexed product `∀ i, S i`. -/
instance instPi {ι : Type*} {S : ι → Type*} [∀ i, RightTernaryShelf (S i)] :
    RightTernaryShelf (∀ i, S i) where
  act₃ f g h i := act₃ (f i) (g i) (h i)
  self_distrib₃ f₁ f₂ f₃ g₁ g₂ := funext fun i ↦ self_distrib₃ (f₁ i) (f₂ i) (f₃ i) (g₁ i) (g₂ i)

@[simp, grind =]
theorem pi_act₃_apply {ι : Type*} {S : ι → Type*} [∀ i, RightTernaryShelf (S i)]
    (f g h : ∀ i, S i) (i : ι) : act₃ f g h i = act₃ (f i) (g i) (h i) := by rfl

end RightTernaryShelf

namespace RightTernaryRack

section Basic

variable {α : Type*} [RightTernaryRack α]

/-- Right-translation equivalence `x ↦ act₃ x y₁ y₂` on a right-action ternary rack `α`. -/
def actEquiv (y₁ y₂ : α) : α ≃ α where
  toFun x := RightTernaryShelf.act₃ x y₁ y₂
  invFun x := invAct₃ x y₁ y₂
  left_inv := left_inv₃ y₁ y₂
  right_inv := right_inv₃ y₁ y₂

@[simp, grind =]
theorem actEquiv_apply (y₁ y₂ x : α) :
    actEquiv y₁ y₂ x = RightTernaryShelf.act₃ x y₁ y₂ := by rfl

@[simp, grind =]
theorem actEquiv_symm_apply (y₁ y₂ x : α) :
    (actEquiv y₁ y₂).symm x = invAct₃ x y₁ y₂ := by rfl

@[simp, grind =]
theorem invAct₃_act₃_eq (x y₁ y₂ : α) :
    invAct₃ (RightTernaryShelf.act₃ x y₁ y₂) y₁ y₂ = x :=
  left_inv₃ y₁ y₂ x

@[simp, grind =]
theorem act₃_invAct₃_eq (x y₁ y₂ : α) :
    RightTernaryShelf.act₃ (invAct₃ x y₁ y₂) y₁ y₂ = x :=
  right_inv₃ y₁ y₂ x

/-- Cancellation in the first argument of `act₃` for fixed right arguments `y₁, y₂ : α`. -/
@[simp]
theorem left_cancel₃ {x x' : α} (y₁ y₂ : α) :
    RightTernaryShelf.act₃ x y₁ y₂ = RightTernaryShelf.act₃ x' y₁ y₂ ↔ x = x' :=
  (actEquiv y₁ y₂).apply_eq_iff_eq

/-- Cancellation in the first argument of `invAct₃` for fixed right arguments `y₁, y₂ : α`. -/
@[simp]
theorem left_cancel₃_inv {x x' : α} (y₁ y₂ : α) :
    invAct₃ x y₁ y₂ = invAct₃ x' y₁ y₂ ↔ x = x' :=
  (actEquiv y₁ y₂).symm.apply_eq_iff_eq

/-- Right translation `x ↦ act₃ x y₁ y₂` is bijective in any right-action ternary rack. -/
theorem bijective_act₃ (y₁ y₂ : α) :
    Function.Bijective (fun x ↦ RightTernaryShelf.act₃ x y₁ y₂) :=
  (actEquiv y₁ y₂).bijective

/-- Inverse right translation `x ↦ invAct₃ x y₁ y₂` is bijective in any right-action ternary
rack. -/
theorem bijective_invAct₃ (y₁ y₂ : α) :
    Function.Bijective (fun x ↦ invAct₃ x y₁ y₂) :=
  (actEquiv y₁ y₂).symm.bijective

/-- Inverse right translations distribute over `act₃`. -/
theorem invAct₃_act₃_distrib (x₁ x₂ x₃ y₁ y₂ : α) :
    invAct₃ (RightTernaryShelf.act₃ x₁ x₂ x₃) y₁ y₂ =
      RightTernaryShelf.act₃ (invAct₃ x₁ y₁ y₂) (invAct₃ x₂ y₁ y₂) (invAct₃ x₃ y₁ y₂) := by
  rw [← left_cancel₃ y₁ y₂, act₃_invAct₃_eq, RightTernaryShelf.self_distrib₃,
    act₃_invAct₃_eq, act₃_invAct₃_eq, act₃_invAct₃_eq]

/-- Right ternary self-distributivity of the inverse operation `invAct₃`. -/
theorem self_distrib₃_inv (x₁ x₂ x₃ y₁ y₂ : α) :
    invAct₃ (invAct₃ x₁ x₂ x₃) y₁ y₂ =
      invAct₃ (invAct₃ x₁ y₁ y₂) (invAct₃ x₂ y₁ y₂) (invAct₃ x₃ y₁ y₂) := by
  rw [← left_cancel₃ y₁ y₂, act₃_invAct₃_eq, ← left_cancel₃ x₂ x₃, act₃_invAct₃_eq]
  conv_rhs =>
    rw [← act₃_invAct₃_eq x₂ y₁ y₂, ← act₃_invAct₃_eq x₃ y₁ y₂]
  rw [← RightTernaryShelf.self_distrib₃]
  simp only [act₃_invAct₃_eq]

end Basic

/-- Coordinatewise right-action ternary rack structure on `R₁ × R₂`. -/
instance instProd {R₁ R₂ : Type*} [RightTernaryRack R₁] [RightTernaryRack R₂] :
    RightTernaryRack (R₁ × R₂) where
  invAct₃ p q r := (invAct₃ p.1 q.1 r.1, invAct₃ p.2 q.2 r.2)
  left_inv₃ q r p := Prod.ext (left_inv₃ q.1 r.1 p.1) (left_inv₃ q.2 r.2 p.2)
  right_inv₃ q r p := Prod.ext (right_inv₃ q.1 r.1 p.1) (right_inv₃ q.2 r.2 p.2)

@[simp, grind =]
theorem fst_invAct₃ {R₁ R₂ : Type*} [RightTernaryRack R₁] [RightTernaryRack R₂]
    (p q r : R₁ × R₂) : (invAct₃ p q r).1 = invAct₃ p.1 q.1 r.1 := by rfl

@[simp, grind =]
theorem snd_invAct₃ {R₁ R₂ : Type*} [RightTernaryRack R₁] [RightTernaryRack R₂]
    (p q r : R₁ × R₂) : (invAct₃ p q r).2 = invAct₃ p.2 q.2 r.2 := by rfl

/-- Coordinatewise right-action ternary rack structure on `∀ i, R i`. -/
instance instPi {ι : Type*} {R : ι → Type*} [∀ i, RightTernaryRack (R i)] :
    RightTernaryRack (∀ i, R i) where
  invAct₃ f g h i := invAct₃ (f i) (g i) (h i)
  left_inv₃ g h f := funext fun i ↦ left_inv₃ (g i) (h i) (f i)
  right_inv₃ g h f := funext fun i ↦ right_inv₃ (g i) (h i) (f i)

@[simp, grind =]
theorem pi_invAct₃_apply {ι : Type*} {R : ι → Type*} [∀ i, RightTernaryRack (R i)]
    (f g h : ∀ i, R i) (i : ι) : invAct₃ f g h i = invAct₃ (f i) (g i) (h i) := by rfl

end RightTernaryRack

/-! ### Homomorphisms, Equivalences, Automorphism Groups, and Inner Automorphisms -/

namespace RightTernaryShelfHom

section Shelf

variable {S₁ S₂ S₃ S₄ : Type*}
  [RightTernaryShelf S₁] [RightTernaryShelf S₂] [RightTernaryShelf S₃] [RightTernaryShelf S₄]

/-- `FunLike` instance for `RightTernaryShelfHom`. -/
instance instFunLike : FunLike (RightTernaryShelfHom S₁ S₂) S₁ S₂ where
  coe := toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[ext]
theorem ext {f g : RightTernaryShelfHom S₁ S₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem map_act₃ (f : RightTernaryShelfHom S₁ S₂) (x y z : S₁) :
    f (RightTernaryShelf.act₃ x y z) = RightTernaryShelf.act₃ (f x) (f y) (f z) :=
  f.map_act₃' x y z

/-- Identity homomorphism on a right-action ternary shelf `S`. -/
def id (S : Type*) [RightTernaryShelf S] : RightTernaryShelfHom S S where
  toFun x := x
  map_act₃' _ _ _ := rfl

/-- Inhabited instance on endomorphisms (`RightTernaryShelfHom.id S`). -/
instance instInhabited (S : Type*) [RightTernaryShelf S] :
    Inhabited (RightTernaryShelfHom S S) := ⟨id S⟩

@[simp, grind =]
theorem id_apply (x : S₁) : RightTernaryShelfHom.id S₁ x = x := by rfl

/-- Composition of right-action ternary shelf homomorphisms. -/
def comp (g : RightTernaryShelfHom S₂ S₃) (f : RightTernaryShelfHom S₁ S₂) :
    RightTernaryShelfHom S₁ S₃ where
  toFun := g.toFun ∘ f.toFun
  map_act₃' x y z := by
    dsimp
    rw [f.map_act₃', g.map_act₃']

@[simp, grind =]
theorem comp_apply (g : RightTernaryShelfHom S₂ S₃) (f : RightTernaryShelfHom S₁ S₂) (x : S₁) :
    (g.comp f) x = g (f x) := by rfl

@[simp]
theorem comp_id (f : RightTernaryShelfHom S₁ S₂) :
    f.comp (RightTernaryShelfHom.id S₁) = f := by ext x; simp

@[simp]
theorem id_comp (f : RightTernaryShelfHom S₁ S₂) :
    (RightTernaryShelfHom.id S₂).comp f = f := by ext x; simp

/-- Associativity of composition for right-action ternary shelf homomorphisms. -/
theorem comp_assoc (h : RightTernaryShelfHom S₃ S₄) (g : RightTernaryShelfHom S₂ S₃)
    (f : RightTernaryShelfHom S₁ S₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext x; simp

end Shelf

/-- Every ternary shelf homomorphism between right-action ternary racks preserves `invAct₃`. -/
@[simp, grind =]
theorem map_invAct₃ {R₁ R₂ : Type*} [RightTernaryRack R₁] [RightTernaryRack R₂]
    (f : RightTernaryShelfHom R₁ R₂) (x y z : R₁) :
    f (RightTernaryRack.invAct₃ x y z) = RightTernaryRack.invAct₃ (f x) (f y) (f z) := by
  rw [← RightTernaryRack.left_cancel₃ (f y) (f z), ← f.map_act₃,
    RightTernaryRack.act₃_invAct₃_eq, RightTernaryRack.act₃_invAct₃_eq]

end RightTernaryShelfHom

namespace RightTernaryShelfEquiv

section Shelf

variable {S₁ S₂ S₃ : Type*}
  [RightTernaryShelf S₁] [RightTernaryShelf S₂] [RightTernaryShelf S₃]

/-- `EquivLike` instance for `RightTernaryShelfEquiv`. -/
instance instEquivLike : EquivLike (RightTernaryShelfEquiv S₁ S₂) S₁ S₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr
    exact Equiv.coe_fn_injective h₁

@[ext]
theorem ext {e₁ e₂ : RightTernaryShelfEquiv S₁ S₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem map_act₃ (e : RightTernaryShelfEquiv S₁ S₂) (x y z : S₁) :
    e (RightTernaryShelf.act₃ x y z) = RightTernaryShelf.act₃ (e x) (e y) (e z) :=
  e.map_act₃' x y z

protected theorem bijective (e : RightTernaryShelfEquiv S₁ S₂) : Function.Bijective e :=
  EquivLike.bijective e

protected theorem injective (e : RightTernaryShelfEquiv S₁ S₂) : Function.Injective e :=
  EquivLike.injective e

protected theorem surjective (e : RightTernaryShelfEquiv S₁ S₂) : Function.Surjective e :=
  EquivLike.surjective e

/-- Identity isomorphism on a right-action ternary shelf `S`. -/
@[refl]
def refl (S : Type*) [RightTernaryShelf S] : RightTernaryShelfEquiv S S :=
  { Equiv.refl S with map_act₃' := fun _ _ _ ↦ rfl }

/-- Inhabited instance on automorphisms (`RightTernaryShelfEquiv.refl S`). -/
instance instInhabited (S : Type*) [RightTernaryShelf S] :
    Inhabited (RightTernaryShelfEquiv S S) := ⟨refl S⟩

@[simp, grind =]
theorem refl_apply (x : S₁) : refl S₁ x = x := by rfl

/-- Inverse of a right-action ternary shelf isomorphism. -/
@[symm]
def symm (e : RightTernaryShelfEquiv S₁ S₂) : RightTernaryShelfEquiv S₂ S₁ where
  toEquiv := e.toEquiv.symm
  map_act₃' u v w := e.injective <| by
    have hr : ∀ y, e (e.invFun y) = y := e.right_inv
    change e (e.invFun (RightTernaryShelf.act₃ u v w)) =
      e (RightTernaryShelf.act₃ (e.invFun u) (e.invFun v) (e.invFun w))
    rw [e.map_act₃, hr, hr, hr, hr]

@[simp, grind =]
theorem symm_apply_apply (e : RightTernaryShelfEquiv S₁ S₂) (x : S₁) :
    e.symm (e x) = x := e.left_inv x

@[simp, grind =]
theorem apply_symm_apply (e : RightTernaryShelfEquiv S₁ S₂) (y : S₂) :
    e (e.symm y) = y := e.right_inv y

/-- Composition of right-action ternary shelf isomorphisms in diagram order. -/
@[trans]
def trans (e₁ : RightTernaryShelfEquiv S₁ S₂) (e₂ : RightTernaryShelfEquiv S₂ S₃) :
    RightTernaryShelfEquiv S₁ S₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_act₃' x y z := by
    change e₂ (e₁ (RightTernaryShelf.act₃ x y z)) =
      RightTernaryShelf.act₃ (e₂ (e₁ x)) (e₂ (e₁ y)) (e₂ (e₁ z))
    rw [e₁.map_act₃, e₂.map_act₃]

@[simp, grind =]
theorem trans_apply (e₁ : RightTernaryShelfEquiv S₁ S₂) (e₂ : RightTernaryShelfEquiv S₂ S₃)
    (x : S₁) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

@[simp, grind =]
theorem trans_refl (e : RightTernaryShelfEquiv S₁ S₂) : e.trans (refl S₂) = e := by
  ext x; simp

@[simp, grind =]
theorem refl_trans (e : RightTernaryShelfEquiv S₁ S₂) : (refl S₁).trans e = e := by
  ext x; simp

@[simp, grind =]
theorem symm_trans_self (e : RightTernaryShelfEquiv S₁ S₂) : e.symm.trans e = refl S₂ := by
  ext x; simp

@[simp, grind =]
theorem self_trans_symm (e : RightTernaryShelfEquiv S₁ S₂) : e.trans e.symm = refl S₁ := by
  ext x; simp

/-- Every bijective ternary shelf homomorphism upgrades to a `RightTernaryShelfEquiv`. -/
noncomputable def ofBijective (f : RightTernaryShelfHom S₁ S₂) (hf : Function.Bijective f) :
    RightTernaryShelfEquiv S₁ S₂ :=
  { Equiv.ofBijective f hf with map_act₃' := f.map_act₃ }

@[simp, grind =]
theorem ofBijective_apply (f : RightTernaryShelfHom S₁ S₂) (hf : Function.Bijective f) (x : S₁) :
    ofBijective f hf x = f x := by rfl

end Shelf

/-- Every ternary shelf isomorphism between right-action ternary racks preserves `invAct₃`. -/
@[simp, grind =]
theorem map_invAct₃ {R₁ R₂ : Type*} [RightTernaryRack R₁] [RightTernaryRack R₂]
    (e : RightTernaryShelfEquiv R₁ R₂) (x y z : R₁) :
    e (RightTernaryRack.invAct₃ x y z) = RightTernaryRack.invAct₃ (e x) (e y) (e z) :=
  e.toRightTernaryShelfHom.map_invAct₃ x y z

section AutGroup

variable {S : Type*} [RightTernaryShelf S]

/-- Automorphism group structure on `RightTernaryShelfEquiv S S` under composition
(`(e₁ * e₂) x = e₁ (e₂ x)`). -/
instance instGroup : Group (RightTernaryShelfEquiv S S) where
  mul e₁ e₂ := e₂.trans e₁
  one := refl S
  inv := symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel := self_trans_symm

@[simp, grind =]
theorem one_apply (x : S) : (1 : RightTernaryShelfEquiv S S) x = x := by rfl

@[simp, grind =]
theorem mul_apply (e₁ e₂ : RightTernaryShelfEquiv S S) (x : S) :
    (e₁ * e₂) x = e₁ (e₂ x) := by rfl

@[simp]
theorem inv_apply (e : RightTernaryShelfEquiv S S) (x : S) : e⁻¹ x = e.symm x := by rfl

end AutGroup

end RightTernaryShelfEquiv

namespace RightTernaryRack

/-- Elementary inner automorphism `x ↦ act₃ x y₁ y₂` of a right-action ternary rack `R`. -/
def innerAut {R : Type*} [RightTernaryRack R] (y₁ y₂ : R) : RightTernaryShelfEquiv R R where
  toEquiv := actEquiv y₁ y₂
  map_act₃' x₁ x₂ x₃ := RightTernaryShelf.self_distrib₃ x₁ x₂ x₃ y₁ y₂

@[simp, grind =]
theorem innerAut_apply {R : Type*} [RightTernaryRack R] (y₁ y₂ x : R) :
    innerAut y₁ y₂ x = RightTernaryShelf.act₃ x y₁ y₂ := by rfl

@[simp, grind =]
theorem innerAut_symm_apply {R : Type*} [RightTernaryRack R] (y₁ y₂ x : R) :
    (innerAut y₁ y₂).symm x = invAct₃ x y₁ y₂ := by rfl

end RightTernaryRack

/-! ### Elhamdadi--Green--Makhlouf Bridge: Binary Right Racks to Ternary Right Racks -/

namespace Quandle.RightRack

/-- Type wrapper equipping a binary right-action shelf or rack `X` with the iterated ternary
operation `act₃ x y z = ofVal (x.val ▹ (y.val ▹ z.val))`. -/
@[ext]
structure ToTernary (X : Type*) where
  /-- Wraps an element of `X` into `Quandle.RightRack.ToTernary X`. -/
  ofVal ::
  /-- Underlying element of `X`. -/
  val : X

namespace ToTernary

@[simp]
theorem val_ofVal {X : Type*} (x : X) : (ofVal x).val = x := rfl

@[simp]
theorem ofVal_val {X : Type*} (x : ToTernary X) : ofVal x.val = x := rfl

/-- Canonical bijection between `Quandle.RightRack.ToTernary X` and `X`. -/
def equiv (X : Type*) : ToTernary X ≃ X where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply {X : Type*} (x : ToTernary X) : equiv X x = x.val := by rfl

@[simp, grind =]
theorem equiv_symm_apply {X : Type*} (x : X) : (equiv X).symm x = ofVal x := by rfl

/-- `Nonempty` instance on `Quandle.RightRack.ToTernary X`. -/
instance instNonempty {X : Type*} [h : Nonempty X] : Nonempty (ToTernary X) := h.map ofVal

/-- `Inhabited` instance on `Quandle.RightRack.ToTernary X`. -/
instance instInhabited {X : Type*} [Inhabited X] : Inhabited (ToTernary X) := ⟨ofVal default⟩

/-- `Nontrivial` instance on `Quandle.RightRack.ToTernary X`. -/
instance instNontrivial {X : Type*} [Nontrivial X] : Nontrivial (ToTernary X) :=
  (equiv X).symm.injective.nontrivial

/-- `Subsingleton` instance on `Quandle.RightRack.ToTernary X`. -/
instance instSubsingleton {X : Type*} [Subsingleton X] : Subsingleton (ToTernary X) :=
  (equiv X).injective.subsingleton

/-- `DecidableEq` instance on `Quandle.RightRack.ToTernary X`. -/
instance instDecidableEq {X : Type*} [DecidableEq X] : DecidableEq (ToTernary X) :=
  (equiv X).decidableEq

/-- `Fintype` instance on `Quandle.RightRack.ToTernary X`. -/
instance instFintype {X : Type*} [Fintype X] : Fintype (ToTernary X) :=
  Fintype.ofEquiv X (equiv X).symm

/-- Iterated right-action ternary shelf structure on `Quandle.RightRack.ToTernary X` given by
`act₃ x y z = ofVal (x.val ▹ (y.val ▹ z.val))`. -/
instance instRightTernaryShelf {X : Type*} [RightShelf X] : RightTernaryShelf (ToTernary X) where
  act₃ x y z := ofVal (x.val ▹ (y.val ▹ z.val))
  self_distrib₃ x₁ x₂ x₃ y₁ y₂ := ToTernary.ext <| by
    change (x₁.val ▹ (x₂.val ▹ x₃.val)) ▹ (y₁.val ▹ y₂.val) =
      (x₁.val ▹ (y₁.val ▹ y₂.val)) ▹
        ((x₂.val ▹ (y₁.val ▹ y₂.val)) ▹ (x₃.val ▹ (y₁.val ▹ y₂.val)))
    rw [RightShelf.self_distrib_right (x := x₁.val), RightShelf.self_distrib_right (x := x₂.val)]

theorem act₃_def {X : Type*} [RightShelf X] (x y z : ToTernary X) :
    RightTernaryShelf.act₃ x y z = ofVal (x.val ▹ (y.val ▹ z.val)) := by rfl

@[simp, grind =]
theorem val_act₃ {X : Type*} [RightShelf X] (x y z : ToTernary X) :
    (RightTernaryShelf.act₃ x y z).val = x.val ▹ (y.val ▹ z.val) := by rfl

@[simp, grind =]
theorem ofVal_act₃_ofVal {X : Type*} [RightShelf X] (x y z : X) :
    RightTernaryShelf.act₃ (ofVal x) (ofVal y) (ofVal z) = ofVal (x ▹ (y ▹ z)) := by rfl

/-- Iterated right-action ternary rack structure on `Quandle.RightRack.ToTernary X` given by
`act₃ x y z = ofVal (x.val ▹ (y.val ▹ z.val))` and
`invAct₃ x y z = ofVal (x.val ▹⁻¹ (y.val ▹ z.val))`. -/
instance instRightTernaryRack {X : Type*} [RightRack X] : RightTernaryRack (ToTernary X) where
  invAct₃ x y z := ofVal (x.val ▹⁻¹ (y.val ▹ z.val))
  left_inv₃ y z x := ToTernary.ext (RightRack.invActRight_actRight_eq x.val (y.val ▹ z.val))
  right_inv₃ y z x := ToTernary.ext (RightRack.actRight_invActRight_eq x.val (y.val ▹ z.val))

theorem invAct₃_def {X : Type*} [RightRack X] (x y z : ToTernary X) :
    RightTernaryRack.invAct₃ x y z = ofVal (x.val ▹⁻¹ (y.val ▹ z.val)) := by rfl

@[simp, grind =]
theorem val_invAct₃ {X : Type*} [RightRack X] (x y z : ToTernary X) :
    (RightTernaryRack.invAct₃ x y z).val = x.val ▹⁻¹ (y.val ▹ z.val) := by rfl

@[simp, grind =]
theorem ofVal_invAct₃_ofVal {X : Type*} [RightRack X] (x y z : X) :
    RightTernaryRack.invAct₃ (ofVal x) (ofVal y) (ofVal z) = ofVal (x ▹⁻¹ (y ▹ z)) := by rfl

/-- Functorial lift of a binary right-shelf homomorphism `f : S₁ →▹ S₂` to a ternary shelf
homomorphism `ToTernary S₁ → ToTernary S₂`. -/
def mapHom {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂] (f : S₁ →▹ S₂) :
    RightTernaryShelfHom (ToTernary S₁) (ToTernary S₂) where
  toFun x := ofVal (f x.val)
  map_act₃' x y z := ToTernary.ext <| by simp [f.map_act]

@[simp, grind =]
theorem mapHom_apply {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂] (f : S₁ →▹ S₂)
    (x : ToTernary S₁) : mapHom f x = ofVal (f x.val) := by rfl

@[simp]
theorem mapHom_id (S : Type*) [RightShelf S] :
    mapHom (RightShelfHom.id S) = RightTernaryShelfHom.id (ToTernary S) := by
  ext x; simp

theorem mapHom_comp {S₁ S₂ S₃ : Type*} [RightShelf S₁] [RightShelf S₂] [RightShelf S₃]
    (g : S₂ →▹ S₃) (f : S₁ →▹ S₂) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  ext x; simp

/-- Functorial lift of a binary right-shelf equivalence `e : S₁ ≃▹ S₂` to a ternary shelf
equivalence `ToTernary S₁ ≃ ToTernary S₂`. -/
def mapEquiv {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂] (e : S₁ ≃▹ S₂) :
    RightTernaryShelfEquiv (ToTernary S₁) (ToTernary S₂) where
  toEquiv :=
    { toFun := fun x ↦ ofVal (e x.val)
      invFun := fun y ↦ ofVal (e.symm y.val)
      left_inv := fun x ↦ ToTernary.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ ToTernary.ext (e.apply_symm_apply y.val) }
  map_act₃' x y z := ToTernary.ext <| by simp [e.map_act]

@[simp, grind =]
theorem mapEquiv_apply {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂] (e : S₁ ≃▹ S₂)
    (x : ToTernary S₁) : mapEquiv e x = ofVal (e x.val) := by rfl

@[simp, grind =]
theorem mapEquiv_symm_apply {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂] (e : S₁ ≃▹ S₂)
    (y : ToTernary S₂) : (mapEquiv e).symm y = ofVal (e.symm y.val) := by rfl

end ToTernary

end Quandle.RightRack

/-! ### Elhamdadi--Saito--Zappala Bridge: Ternary Right Racks to Binary Right Racks on $X^2$ -/

namespace RightTernaryRack

/-- Type wrapper around `X × X` equipping the Cartesian square of a ternary right shelf or rack `X`
with the binary right shelf or rack operation
`p ▹ q = ofProd (act₃ p.val.1 q.val.1 q.val.2, act₃ p.val.2 q.val.1 q.val.2)`. -/
@[ext]
structure ProdSquare (X : Type*) where
  /-- Wraps a pair in `X × X` into `RightTernaryRack.ProdSquare X`. -/
  ofProd ::
  /-- Underlying pair in `X × X`. -/
  val : X × X

namespace ProdSquare

@[simp]
theorem val_ofProd {X : Type*} (p : X × X) : (ofProd p).val = p := rfl

@[simp]
theorem ofProd_val {X : Type*} (p : ProdSquare X) : ofProd p.val = p := rfl

/-- Canonical bijection between `RightTernaryRack.ProdSquare X` and `X × X`. -/
def equiv (X : Type*) : ProdSquare X ≃ X × X where
  toFun := val
  invFun := ofProd
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply {X : Type*} (p : ProdSquare X) : equiv X p = p.val := by rfl

@[simp, grind =]
theorem equiv_symm_apply {X : Type*} (p : X × X) : (equiv X).symm p = ofProd p := by rfl

/-- `Nonempty` instance on `RightTernaryRack.ProdSquare X`. -/
instance instNonempty {X : Type*} [Nonempty X] : Nonempty (ProdSquare X) :=
  (inferInstance : Nonempty (X × X)).map ofProd

/-- `Inhabited` instance on `RightTernaryRack.ProdSquare X`. -/
instance instInhabited {X : Type*} [Inhabited X] : Inhabited (ProdSquare X) := ⟨ofProd default⟩

/-- `Nontrivial` instance on `RightTernaryRack.ProdSquare X`. -/
instance instNontrivial {X : Type*} [Nontrivial X] : Nontrivial (ProdSquare X) :=
  (equiv X).symm.injective.nontrivial

/-- `Subsingleton` instance on `RightTernaryRack.ProdSquare X`. -/
instance instSubsingleton {X : Type*} [Subsingleton X] : Subsingleton (ProdSquare X) :=
  (equiv X).injective.subsingleton

/-- `DecidableEq` instance on `RightTernaryRack.ProdSquare X`. -/
instance instDecidableEq {X : Type*} [DecidableEq X] : DecidableEq (ProdSquare X) :=
  (equiv X).decidableEq

/-- `Fintype` instance on `RightTernaryRack.ProdSquare X`. -/
instance instFintype {X : Type*} [Fintype X] : Fintype (ProdSquare X) :=
  Fintype.ofEquiv (X × X) (equiv X).symm

/-- Binary right-shelf structure on `RightTernaryRack.ProdSquare X` induced by a
`RightTernaryShelf X` via
`p ▹ q = ofProd (act₃ p.val.1 q.val.1 q.val.2, act₃ p.val.2 q.val.1 q.val.2)`. -/
instance instRightShelf {X : Type*} [RightTernaryShelf X] :
    Quandle.RightShelf (ProdSquare X) where
  actRight p q := ofProd
    (RightTernaryShelf.act₃ p.val.1 q.val.1 q.val.2,
     RightTernaryShelf.act₃ p.val.2 q.val.1 q.val.2)
  self_distrib_right {p q r} := ProdSquare.ext <| Prod.ext
    (RightTernaryShelf.self_distrib₃ p.val.1 q.val.1 q.val.2 r.val.1 r.val.2)
    (RightTernaryShelf.self_distrib₃ p.val.2 q.val.1 q.val.2 r.val.1 r.val.2)

theorem actRight_def {X : Type*} [RightTernaryShelf X] (p q : ProdSquare X) :
    p ▹ q = ofProd
      (RightTernaryShelf.act₃ p.val.1 q.val.1 q.val.2,
       RightTernaryShelf.act₃ p.val.2 q.val.1 q.val.2) := by rfl

@[simp, grind =]
theorem val_actRight {X : Type*} [RightTernaryShelf X] (p q : ProdSquare X) :
    (p ▹ q).val =
      (RightTernaryShelf.act₃ p.val.1 q.val.1 q.val.2,
       RightTernaryShelf.act₃ p.val.2 q.val.1 q.val.2) := by rfl

@[simp, grind =]
theorem ofProd_actRight_ofProd {X : Type*} [RightTernaryShelf X] (x₁ x₂ y₁ y₂ : X) :
    ofProd (x₁, x₂) ▹ ofProd (y₁, y₂) =
      ofProd (RightTernaryShelf.act₃ x₁ y₁ y₂, RightTernaryShelf.act₃ x₂ y₁ y₂) := by rfl

/-- Binary right-rack structure on `RightTernaryRack.ProdSquare X` induced by a
`RightTernaryRack X` via
`p ▹⁻¹ q = ofProd (invAct₃ p.val.1 q.val.1 q.val.2, invAct₃ p.val.2 q.val.1 q.val.2)`. -/
instance instRightRack {X : Type*} [RightTernaryRack X] :
    Quandle.RightRack (ProdSquare X) where
  invActRight p q := ofProd
    (invAct₃ p.val.1 q.val.1 q.val.2, invAct₃ p.val.2 q.val.1 q.val.2)
  left_inv_right q p := ProdSquare.ext <| Prod.ext
    (left_inv₃ q.val.1 q.val.2 p.val.1) (left_inv₃ q.val.1 q.val.2 p.val.2)
  right_inv_right q p := ProdSquare.ext <| Prod.ext
    (right_inv₃ q.val.1 q.val.2 p.val.1) (right_inv₃ q.val.1 q.val.2 p.val.2)

theorem invActRight_def {X : Type*} [RightTernaryRack X] (p q : ProdSquare X) :
    p ▹⁻¹ q = ofProd
      (invAct₃ p.val.1 q.val.1 q.val.2, invAct₃ p.val.2 q.val.1 q.val.2) := by rfl

@[simp, grind =]
theorem val_invActRight {X : Type*} [RightTernaryRack X] (p q : ProdSquare X) :
    (p ▹⁻¹ q).val =
      (invAct₃ p.val.1 q.val.1 q.val.2, invAct₃ p.val.2 q.val.1 q.val.2) := by rfl

@[simp, grind =]
theorem ofProd_invActRight_ofProd {X : Type*} [RightTernaryRack X] (x₁ x₂ y₁ y₂ : X) :
    ofProd (x₁, x₂) ▹⁻¹ ofProd (y₁, y₂) =
      ofProd (invAct₃ x₁ y₁ y₂, invAct₃ x₂ y₁ y₂) := by rfl

/-- Diagonal morphism `ProdSquare S₁ →▹ ProdSquare S₂` induced by a ternary shelf homomorphism
`f : RightTernaryShelfHom S₁ S₂`. -/
def mapHom {S₁ S₂ : Type*} [RightTernaryShelf S₁] [RightTernaryShelf S₂]
    (f : RightTernaryShelfHom S₁ S₂) : ProdSquare S₁ →▹ ProdSquare S₂ where
  toFun p := ofProd (f p.val.1, f p.val.2)
  map_act' {p q} := ProdSquare.ext <| Prod.ext
    (f.map_act₃ p.val.1 q.val.1 q.val.2) (f.map_act₃ p.val.2 q.val.1 q.val.2)

@[simp, grind =]
theorem mapHom_apply {S₁ S₂ : Type*} [RightTernaryShelf S₁] [RightTernaryShelf S₂]
    (f : RightTernaryShelfHom S₁ S₂) (p : ProdSquare S₁) :
    mapHom f p = ofProd (f p.val.1, f p.val.2) := by rfl

@[simp]
theorem mapHom_id (S : Type*) [RightTernaryShelf S] :
    mapHom (RightTernaryShelfHom.id S) = Quandle.RightShelfHom.id (ProdSquare S) := by
  ext p <;> simp

theorem mapHom_comp {S₁ S₂ S₃ : Type*}
    [RightTernaryShelf S₁] [RightTernaryShelf S₂] [RightTernaryShelf S₃]
    (g : RightTernaryShelfHom S₂ S₃) (f : RightTernaryShelfHom S₁ S₂) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  ext p <;> simp

/-- Diagonal binary right-shelf isomorphism `ProdSquare S₁ ≃▹ ProdSquare S₂` induced by a ternary
shelf isomorphism `e : RightTernaryShelfEquiv S₁ S₂`. -/
def mapEquiv {S₁ S₂ : Type*} [RightTernaryShelf S₁] [RightTernaryShelf S₂]
    (e : RightTernaryShelfEquiv S₁ S₂) : ProdSquare S₁ ≃▹ ProdSquare S₂ where
  toEquiv :=
    { toFun := fun p ↦ ofProd (e p.val.1, e p.val.2)
      invFun := fun q ↦ ofProd (e.symm q.val.1, e.symm q.val.2)
      left_inv := fun p ↦ ProdSquare.ext <|
        Prod.ext (e.symm_apply_apply p.val.1) (e.symm_apply_apply p.val.2)
      right_inv := fun q ↦ ProdSquare.ext <|
        Prod.ext (e.apply_symm_apply q.val.1) (e.apply_symm_apply q.val.2) }
  map_act' {p q} := ProdSquare.ext <|
    Prod.ext (e.map_act₃ p.val.1 q.val.1 q.val.2) (e.map_act₃ p.val.2 q.val.1 q.val.2)

@[simp, grind =]
theorem mapEquiv_apply {S₁ S₂ : Type*} [RightTernaryShelf S₁] [RightTernaryShelf S₂]
    (e : RightTernaryShelfEquiv S₁ S₂) (p : ProdSquare S₁) :
    mapEquiv e p = ofProd (e p.val.1, e p.val.2) := by rfl

@[simp, grind =]
theorem mapEquiv_symm_apply {S₁ S₂ : Type*} [RightTernaryShelf S₁] [RightTernaryShelf S₂]
    (e : RightTernaryShelfEquiv S₁ S₂) (q : ProdSquare S₂) :
    (mapEquiv e).symm q = ofProd (e.symm q.val.1, e.symm q.val.2) :=
  (mapEquiv e).injective <| by
    rw [Quandle.RightShelfEquiv.apply_symm_apply, mapEquiv_apply]
    ext <;> simp

end ProdSquare

end RightTernaryRack

/-! ### Right-Crossing Braiding and Set-Theoretic Yang--Baxter Characterization -/

namespace YangBaxter

/-- Right-crossing braiding $c_{\mathrm{op}}(x, y) = (y, \mathrm{op}(x, y))$ associated to a binary
operation `op : X → X → X`. -/
def rightCrossingBraiding {X : Type*} (op : X → X → X) (p : X × X) : X × X :=
  (p.2, op p.1 p.2)

theorem rightCrossingBraiding_def {X : Type*} (op : X → X → X) (p : X × X) :
    rightCrossingBraiding op p = (p.2, op p.1 p.2) := by rfl

@[simp, grind =]
theorem rightCrossingBraiding_apply {X : Type*} (op : X → X → X) (x y : X) :
    rightCrossingBraiding op (x, y) = (y, op x y) := by rfl

/-- Left component map $\lambda_x = \mathrm{id}_X$ of `YangBaxter.rightCrossingBraiding op`. -/
theorem ybeLeft_rightCrossingBraiding {X : Type*} (op : X → X → X) (x y : X) :
    _root_.YangBaxter.ybeLeft (rightCrossingBraiding op) x y = y := by rfl

/-- Right component map $\rho_y(x) = \mathrm{op}(x, y)$ of `YangBaxter.rightCrossingBraiding op`. -/
theorem ybeRight_rightCrossingBraiding {X : Type*} (op : X → X → X) (y x : X) :
    _root_.YangBaxter.ybeRight (rightCrossingBraiding op) y x = op x y := by rfl

/-- The right-crossing braiding `(x, y) ↦ (y, op x y)` satisfies the set-theoretic Yang--Baxter
equation if and only if `op` is right self-distributive:
`op (op x y) z = op (op x z) (op y z)` for all `x, y, z : X`. -/
theorem isYBESolution_rightCrossingBraiding_iff {X : Type*} (op : X → X → X) :
    _root_.YangBaxter.IsYBESolution (rightCrossingBraiding op) ↔
      ∀ x y z : X, op (op x y) z = op (op x z) (op y z) := by
  rw [_root_.YangBaxter.isYBESolution_iff_forall]
  simp

/-- The right-crossing braiding `(x, y) ↦ (y, op x y)` is bijective on `X × X` if and only if
every right translation `x ↦ op x y` is bijective on `X`. -/
theorem bijective_rightCrossingBraiding_iff {X : Type*} (op : X → X → X) :
    Function.Bijective (rightCrossingBraiding op) ↔
      ∀ y : X, Function.Bijective (fun x ↦ op x y) := by
  refine ⟨fun ⟨hinj, hsurj⟩ y ↦ ⟨fun x₁ x₂ h ↦ ?_, fun z ↦ ?_⟩,
    fun h ↦ ⟨fun p q hpq ↦ ?_, fun ⟨y, z⟩ ↦ ?_⟩⟩
  · have hp : rightCrossingBraiding op (x₁, y) = rightCrossingBraiding op (x₂, y) :=
      Prod.ext rfl h
    exact congrArg Prod.fst (hinj hp)
  · obtain ⟨⟨x, y'⟩, hp⟩ := hsurj (y, z)
    have hy : y' = y := congrArg Prod.fst hp
    subst hy
    exact ⟨x, congrArg Prod.snd hp⟩
  · rcases p with ⟨x₁, y₁⟩
    rcases q with ⟨x₂, y₂⟩
    have hy : y₁ = y₂ := congrArg Prod.fst hpq
    subst hy
    exact Prod.ext ((h y₁).1 (congrArg Prod.snd hpq)) rfl
  · obtain ⟨x, hx⟩ := (h y).2 z
    exact ⟨(x, y), Prod.ext rfl hx⟩

/-- Andruskiewitsch--Graña characterization: the right-crossing braiding `(x, y) ↦ (y, op x y)` is
a bijective set-theoretic solution of the Yang--Baxter equation if and only if `op` satisfies right
self-distributivity and every right translation `x ↦ op x y` is bijective (i.e., `(X, op)` is a
right-action rack). -/
theorem isYBESolution_and_bijective_rightCrossingBraiding_iff {X : Type*} (op : X → X → X) :
    (_root_.YangBaxter.IsYBESolution (rightCrossingBraiding op) ∧
      Function.Bijective (rightCrossingBraiding op)) ↔
      (∀ x y z : X, op (op x y) z = op (op x z) (op y z)) ∧
        ∀ y : X, Function.Bijective (fun x ↦ op x y) :=
  and_congr (isYBESolution_rightCrossingBraiding_iff op) (bijective_rightCrossingBraiding_iff op)

/-- A map `f : X → Y` is a homomorphism of set-theoretic Yang--Baxter operators from `r₁` to `r₂`
if `(f × f) ∘ r₁ = r₂ ∘ (f × f)`. -/
def IsYBEHom {X Y : Type*} (r₁ : X × X → X × X) (r₂ : Y × Y → Y × Y) (f : X → Y) : Prop :=
  Prod.map f f ∘ r₁ = r₂ ∘ Prod.map f f

theorem isYBEHom_def {X Y : Type*} (r₁ : X × X → X × X) (r₂ : Y × Y → Y × Y) (f : X → Y) :
    IsYBEHom r₁ r₂ f = (Prod.map f f ∘ r₁ = r₂ ∘ Prod.map f f) := by rfl

@[simp, grind =]
theorem isYBEHom_iff {X Y : Type*} (r₁ : X × X → X × X) (r₂ : Y × Y → Y × Y) (f : X → Y) :
    IsYBEHom r₁ r₂ f ↔ Prod.map f f ∘ r₁ = r₂ ∘ Prod.map f f := by rfl

/-- Pointwise characterization of `YangBaxter.IsYBEHom`. -/
theorem isYBEHom_iff_forall {X Y : Type*} (r₁ : X × X → X × X) (r₂ : Y × Y → Y × Y)
    (f : X → Y) :
    IsYBEHom r₁ r₂ f ↔ ∀ x y : X, Prod.map f f (r₁ (x, y)) = r₂ (f x, f y) :=
  ⟨fun h x y ↦ congr_fun h (x, y), fun h ↦ funext fun ⟨x, y⟩ ↦ h x y⟩

/-- The identity map is a Yang--Baxter homomorphism from `r` to itself. -/
theorem IsYBEHom.id {X : Type*} (r : X × X → X × X) : IsYBEHom r r _root_.id := by
  rw [isYBEHom_iff_forall]
  intro x y
  simp

/-- Composition of set-theoretic Yang--Baxter homomorphisms. -/
theorem IsYBEHom.comp {X Y Z : Type*} {r₁ : X × X → X × X} {r₂ : Y × Y → Y × Y}
    {r₃ : Z × Z → Z × Z} {g : Y → Z} {f : X → Y}
    (hg : IsYBEHom r₂ r₃ g) (hf : IsYBEHom r₁ r₂ f) :
    IsYBEHom r₁ r₃ (g ∘ f) := by
  rw [isYBEHom_iff_forall] at hg hf ⊢
  intro x y
  have h1 := congrArg (Prod.map g g) (hf x y)
  simp only [Prod.map_map] at h1
  exact h1.trans (hg (f x) (f y))

/-- A map `f : X → Y` intertwines `rightCrossingBraiding op₁` and `rightCrossingBraiding op₂`
if and only if `f (op₁ x y) = op₂ (f x) (f y)` for all `x, y : X`. -/
theorem isYBEHom_rightCrossingBraiding_iff {X Y : Type*}
    (op₁ : X → X → X) (op₂ : Y → Y → Y) (f : X → Y) :
    IsYBEHom (rightCrossingBraiding op₁) (rightCrossingBraiding op₂) f ↔
      ∀ x y : X, f (op₁ x y) = op₂ (f x) (f y) := by
  rw [isYBEHom_iff_forall]
  simp

end YangBaxter

namespace Quandle

namespace RightShelf

/-- Canonical right-crossing braiding `(x, y) ↦ (y, x ▹ y)` of a right-action shelf `S`. -/
def rightCrossingBraiding (S : Type*) [RightShelf S] : S × S → S × S :=
  YangBaxter.rightCrossingBraiding (· ▹ ·)

theorem rightCrossingBraiding_def (S : Type*) [RightShelf S] :
    rightCrossingBraiding S = YangBaxter.rightCrossingBraiding (· ▹ ·) := by rfl

@[simp, grind =]
theorem rightCrossingBraiding_apply {S : Type*} [RightShelf S] (x y : S) :
    rightCrossingBraiding S (x, y) = (y, x ▹ y) := by rfl

/-- Every right-action shelf `S` yields a set-theoretic solution of the Yang--Baxter equation via
`Quandle.RightShelf.rightCrossingBraiding S`. -/
theorem isYBESolution_rightCrossingBraiding (S : Type*) [RightShelf S] :
    _root_.YangBaxter.IsYBESolution (rightCrossingBraiding S) :=
  (YangBaxter.isYBESolution_rightCrossingBraiding_iff (· ▹ ·)).mpr fun _ _ _ ↦ self_distrib_right

end RightShelf

namespace RightRack

/-- Bundled right-crossing braiding equivalence `(x, y) ↦ (y, x ▹ y)` on `R × R` for a right-action
rack `R`, with inverse `(u, v) ↦ (v ▹⁻¹ u, u)`. -/
def rightCrossingBraidingEquiv (R : Type*) [RightRack R] : R × R ≃ R × R where
  toFun := RightShelf.rightCrossingBraiding R
  invFun p := (p.2 ▹⁻¹ p.1, p.1)
  left_inv p := Prod.ext (invActRight_actRight_eq p.1 p.2) rfl
  right_inv p := Prod.ext rfl (actRight_invActRight_eq p.2 p.1)

theorem coe_rightCrossingBraidingEquiv (R : Type*) [RightRack R] :
    ⇑(rightCrossingBraidingEquiv R) = RightShelf.rightCrossingBraiding R := by rfl

@[simp, grind =]
theorem rightCrossingBraidingEquiv_apply {R : Type*} [RightRack R] (x y : R) :
    rightCrossingBraidingEquiv R (x, y) = (y, x ▹ y) := by rfl

@[simp, grind =]
theorem rightCrossingBraidingEquiv_symm_apply {R : Type*} [RightRack R] (u v : R) :
    (rightCrossingBraidingEquiv R).symm (u, v) = (v ▹⁻¹ u, u) := by rfl

/-- For every right-action rack `R`, `Quandle.RightShelf.rightCrossingBraiding R` is bijective on
`R × R`. -/
theorem bijective_rightCrossingBraiding (R : Type*) [RightRack R] :
    Function.Bijective (RightShelf.rightCrossingBraiding R) :=
  (rightCrossingBraidingEquiv R).bijective

end RightRack

namespace RightShelfHom

/-- Every right-shelf homomorphism `f : S₁ →▹ S₂` induces a set-theoretic Yang--Baxter
homomorphism between the associated right-crossing braidings. -/
theorem isYBEHom_rightCrossingBraiding {S₁ S₂ : Type*} [RightShelf S₁] [RightShelf S₂]
    (f : S₁ →▹ S₂) :
    YangBaxter.IsYBEHom
      (RightShelf.rightCrossingBraiding S₁) (RightShelf.rightCrossingBraiding S₂) f :=
  (YangBaxter.isYBEHom_rightCrossingBraiding_iff _ _ f).mpr fun _ _ ↦ f.map_act

end RightShelfHom

end Quandle

namespace RightTernaryRack.ProdSquare

/-- The binary right-shelf structure on `ProdSquare X` of any `RightTernaryShelf X` yields a
set-theoretic solution of the Yang--Baxter equation via `Quandle.RightShelf.rightCrossingBraiding`.
-/
theorem isYBESolution_rightCrossingBraiding (X : Type*) [RightTernaryShelf X] :
    _root_.YangBaxter.IsYBESolution (Quandle.RightShelf.rightCrossingBraiding (ProdSquare X)) :=
  Quandle.RightShelf.isYBESolution_rightCrossingBraiding (ProdSquare X)

/-- For any `RightTernaryRack X`, the right-crossing braiding on `ProdSquare X × ProdSquare X` is
bijective. -/
theorem bijective_rightCrossingBraiding (X : Type*) [RightTernaryRack X] :
    Function.Bijective (Quandle.RightShelf.rightCrossingBraiding (ProdSquare X)) :=
  Quandle.RightRack.bijective_rightCrossingBraiding (ProdSquare X)

/-- Every ternary shelf homomorphism `f` induces a Yang--Baxter homomorphism on `ProdSquare`. -/
theorem isYBEHom_mapHom {S₁ S₂ : Type*} [RightTernaryShelf S₁] [RightTernaryShelf S₂]
    (f : RightTernaryShelfHom S₁ S₂) :
    YangBaxter.IsYBEHom
      (Quandle.RightShelf.rightCrossingBraiding (ProdSquare S₁))
      (Quandle.RightShelf.rightCrossingBraiding (ProdSquare S₂))
      (mapHom f) :=
  Quandle.RightShelfHom.isYBEHom_rightCrossingBraiding (mapHom f)

end RightTernaryRack.ProdSquare

/-! ### Non-Vacuity and Separation Witnesses -/

namespace RightTernaryRack

/-- `Quandle.RightRack.ToTernary (Quandle.RightQuandle.Dihedral 3)` is a nontrivial carrier. -/
theorem dihedral3Ternary_nontrivial :
    Nontrivial (Quandle.RightRack.ToTernary (Quandle.RightQuandle.Dihedral 3)) := by
  have : Fact (1 < 3) := ⟨by decide⟩
  infer_instance

/-- The ternary right-rack induced by `Quandle.RightQuandle.Dihedral 3` has a non-trivial ternary
action (`act₃ 0 0 1 = 1 ≠ 0`). -/
theorem dihedral3Ternary_not_isTrivial :
    ¬ RightTernaryShelf.IsTrivial
      (Quandle.RightRack.ToTernary (Quandle.RightQuandle.Dihedral 3)) := by
  rw [RightTernaryShelf.isTrivial_iff]
  intro h
  have h01 := congrArg (Quandle.RightQuandle.Dihedral.toZMod ∘ Quandle.RightRack.ToTernary.val)
    (h (.ofVal (.ofZMod 0)) (.ofVal (.ofZMod 0)) (.ofVal (.ofZMod 1)))
  exact absurd h01 (by decide)

/-- Non-vacuity witness: there exists a nontrivial right-action ternary rack whose ternary action
is not trivial. -/
theorem exists_nontrivial_not_isTrivial :
    ∃ (X : Type) (_ : RightTernaryRack X), Nontrivial X ∧ ¬ RightTernaryShelf.IsTrivial X :=
  ⟨Quandle.RightRack.ToTernary (Quandle.RightQuandle.Dihedral 3), inferInstance,
    dihedral3Ternary_nontrivial, dihedral3Ternary_not_isTrivial⟩

end RightTernaryRack

namespace Quandle.RightQuandle

/-- The right-crossing braiding of the three-element dihedral quandle `Dihedral 3` is a bijective
set-theoretic Yang--Baxter solution that is not involutive. -/
theorem not_isInvolutiveYBESolution_rightCrossingBraiding_dihedral3 :
    ¬ _root_.YangBaxter.IsInvolutiveYBESolution
        (RightShelf.rightCrossingBraiding (Dihedral 3)) := by
  rw [_root_.YangBaxter.isInvolutiveYBESolution_iff]
  rintro ⟨_, hinv⟩
  have h01 := congrArg (Dihedral.toZMod ∘ Prod.fst) (hinv (.ofZMod 0, .ofZMod 1))
  exact absurd h01 (by decide)

end Quandle.RightQuandle

end PaperLib

end
