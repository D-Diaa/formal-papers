module

public import PaperLib.Algebra.SkewBrace.JordanHolder

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.WellFounded

/-!
# Automorphism Groups, Semidirect Products, Bijective 1-Cocycles, and (Semi)primality of Skew Braces

This module formalizes the Rump--Smoktunowicz--Vendramin semidirect product of skew left braces,
the bijective $1$-cocycle construction of skew left braces, and the basic theory of simple,
Artinian, semiprime, prime, strongly semiprime, and strongly prime skew left braces:

1. **Automorphism group (`SkewLeftBraceAut`)**: the group of skew left brace automorphisms
   $A \simeq A$ under composition, with canonical homomorphisms into `AddAut A` and `MulAut A`,
   plus a constructor `SkewLeftBraceAut.ofMulAut` from additive-preserving multiplicative
   automorphisms.
2. **Semidirect product (`SkewLeftBraceSemidirect`)**: given skew left braces $B_1, B_2$ and a
   multiplicative action $\alpha : (B_2, \cdot) \to \mathrm{Aut}(B_1, +, \cdot)$, equips
   $B_1 \times B_2$ with $(a_1, a_2) + (b_1, b_2) = (a_1 + b_1, a_2 + b_2)$ and
   $(a_1, a_2) \cdot (b_1, b_2) = (a_1 \cdot \alpha_{a_2}(b_1), a_2 \cdot b_2)$, together with
   canonical embeddings `inl`, `inr`, projection `sndHom`, kernel ideal `inlRangeIdeal`, quotient
   identification `quotientInlRangeEquiv`, and the Smoktunowicz--Vendramin--Kinnear ideal transfer
   constructions `mapSnd`, `inrIdeal`, and `inlIdeal`.
3. **Bijective $1$-cocycles (`SkewLeftBrace.ofBijective1Cocycle`)**: constructs a skew left brace
   structure on an additive group $(A, +)$ from a group action
   $\varphi : G \to \mathrm{Multiplicative}(\mathrm{Aut}(A, +))$ and a bijective $1$-cocycle
   $c : G \xrightarrow{\sim} A$.
4. **Abelian type, Artinian, and (strongly) (semi)prime skew left braces**: definitions
   `SkewLeftBrace.IsAbelianType`, `SkewLeftBrace.IsArtinian`,
   `SkewLeftBrace.IteratedStarProdFrom`, `SkewLeftBrace.IsSemiprime`, `SkewLeftBrace.IsPrime`,
   `SkewLeftBrace.IsStronglySemiprime`, and `SkewLeftBrace.IsStronglyPrime`, implication
   hierarchy, equivalence transfer, Kinnear's theorem on semidirect products of semiprime skew left
   braces (`IsSemiprime.semidirect`), and concrete witnesses on $\mathbb{Z}/2\mathbb{Z}$ and
   $\mathbb{Z}$.

## Main declarations

- `SkewLeftBraceAut`, `SkewLeftBraceAut.toAddAutMonoidHom`, `SkewLeftBraceAut.toMulAutMonoidHom`,
  `SkewLeftBraceAut.ofMulAut`: automorphism group of a skew left brace.
- `SkewLeftBraceSemidirect`, `SkewLeftBraceSemidirect.inl`, `SkewLeftBraceSemidirect.inr`,
  `SkewLeftBraceSemidirect.sndHom`, `SkewLeftBraceSemidirect.inlRangeIdeal`,
  `SkewLeftBraceSemidirect.inlRangeEquiv`, `SkewLeftBraceSemidirect.quotientInlRangeEquiv`,
  `SkewLeftBraceSemidirect.mapSnd`, `SkewLeftBraceSemidirect.inrIdeal`,
  `SkewLeftBraceSemidirect.inlIdeal`: semidirect product of skew left braces and ideal transfer.
- `SkewLeftBrace.ofBijective1Cocycle`, `SkewLeftBrace.mulEquivOfBijective1Cocycle`,
  `SkewLeftBrace.lambdaFun_ofBijective1Cocycle`: bijective $1$-cocycle construction.
- `SkewLeftBrace.IsAbelianType`, `SkewLeftBrace.IsArtinian`,
  `SkewLeftBrace.IsArtinian.of_finite`, `SkewLeftBrace.IsArtinian.exists_isMinimal_le`,
  `SkewLeftBrace.IteratedStarProdFrom`, `SkewLeftBrace.IsSemiprime`, `SkewLeftBrace.IsPrime`,
  `SkewLeftBrace.IsStronglySemiprime`, `SkewLeftBrace.IsStronglyPrime`,
  `SkewLeftBrace.IsStronglyPrime.isPrime`, `SkewLeftBrace.IsStronglyPrime.isStronglySemiprime`,
  `SkewLeftBrace.IsPrime.isSemiprime`, `SkewLeftBrace.IsStronglySemiprime.isSemiprime`,
  `SkewLeftBrace.IsStronglyPrime.of_ideals_eq_bot_or_top`,
  `SkewLeftBrace.IsSemiprime.of_ideal_and_quotient`, `SkewLeftBrace.IsSemiprime.semidirect`:
  abelian type, Artinian ideal lattices, (strong) (semi)primality, and Kinnear's theorem.
-/

@[expose] public section

section SkewLeftBraceAutSection

open PaperLib (SkewLeftBraceEquiv)

/-- The **automorphism group** $\mathrm{Aut}(A, +, \cdot)$ of a skew left brace $A$, consisting
of skew left brace isomorphisms $A \simeq A$ under composition. -/
structure SkewLeftBraceAut (A : Type*) [SkewLeftBrace A] extends SkewLeftBraceEquiv A A

namespace SkewLeftBraceAut

variable {A : Type*} [SkewLeftBrace A]

/-- `EquivLike` instance for `SkewLeftBraceAut A`. -/
instance instEquivLike : EquivLike (SkewLeftBraceAut A) A A where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ _ := by
    cases f with
    | mk f =>
      cases g with
      | mk g =>
        congr
        exact DFunLike.ext f g (congr_fun h₁)

/-- Every skew left brace automorphism is an additive equivalence. -/
instance instAddEquivClass : AddEquivClass (SkewLeftBraceAut A) A A where
  map_add f := f.map_add'

/-- Every skew left brace automorphism is a multiplicative equivalence. -/
instance instMulEquivClass : MulEquivClass (SkewLeftBraceAut A) A A where
  map_mul f := f.map_mul'

/-- Extensionality for skew left brace automorphisms. -/
@[ext]
theorem ext {f g : SkewLeftBraceAut A} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Group structure on `SkewLeftBraceAut A` under composition `(f * g) a = f (g a)`. -/
instance instGroup : Group (SkewLeftBraceAut A) where
  one := ⟨SkewLeftBraceEquiv.refl A⟩
  mul f g := ⟨g.toSkewLeftBraceEquiv.trans f.toSkewLeftBraceEquiv⟩
  inv f := ⟨f.toSkewLeftBraceEquiv.symm⟩
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel f := ext fun a ↦ f.toSkewLeftBraceEquiv.symm_apply_apply a

@[simp, grind =]
theorem one_apply (a : A) : (1 : SkewLeftBraceAut A) a = a := rfl

@[simp, grind =]
theorem mul_apply (f g : SkewLeftBraceAut A) (a : A) : (f * g) a = f (g a) := rfl

@[simp, grind =]
theorem inv_apply (f : SkewLeftBraceAut A) (a : A) : f⁻¹ a = f.toSkewLeftBraceEquiv.symm a := rfl

@[grind =]
theorem inv_apply_self (f : SkewLeftBraceAut A) (a : A) : f⁻¹ (f a) = a :=
  f.toSkewLeftBraceEquiv.symm_apply_apply a

@[grind =]
theorem apply_inv_self (f : SkewLeftBraceAut A) (a : A) : f (f⁻¹ a) = a :=
  f.toSkewLeftBraceEquiv.apply_symm_apply a

/-- Forgetful group homomorphism from `SkewLeftBraceAut A` to `Multiplicative (AddAut A)`. -/
def toAddAutMonoidHom : SkewLeftBraceAut A →* Multiplicative (AddAut A) where
  toFun f := Multiplicative.ofAdd f.toAddEquiv
  map_one' := by
    apply Multiplicative.toAdd.injective
    exact AddEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := by
    apply Multiplicative.toAdd.injective
    exact AddEquiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem toAddAutMonoidHom_apply (f : SkewLeftBraceAut A) (a : A) :
    (toAddAutMonoidHom f).toAdd a = f a := rfl

/-- Forgetful group homomorphism from `SkewLeftBraceAut A` to `MulAut A`. -/
def toMulAutMonoidHom : SkewLeftBraceAut A →* MulAut A where
  toFun f := f.toMulEquiv
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem toMulAutMonoidHom_apply (f : SkewLeftBraceAut A) (a : A) :
    toMulAutMonoidHom f a = f a := rfl

/-- Construct a `SkewLeftBraceAut A` from a multiplicative automorphism `e : MulAut A` that
preserves addition. -/
def ofMulAut (e : MulAut A) (hadd : ∀ a b : A, e (a + b) = e a + e b) :
    SkewLeftBraceAut A where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := hadd
  map_mul' := e.map_mul

@[simp, grind =]
theorem ofMulAut_apply (e : MulAut A) (hadd : ∀ a b : A, e (a + b) = e a + e b) (a : A) :
    ofMulAut e hadd a = e a := rfl

@[grind =]
theorem ofMulAut_inv_apply (e : MulAut A) (hadd : ∀ a b : A, e (a + b) = e a + e b) (a : A) :
    (ofMulAut e hadd)⁻¹ a = e.symm a := rfl

end SkewLeftBraceAut

end SkewLeftBraceAutSection

section Bijective1Cocycle

namespace SkewLeftBrace

/-- Equip an additive group $(A, +)$ with a skew left brace structure transported along a bijection
$c : G \xrightarrow{\sim} A$ from a multiplicative group $(G, \cdot)$ satisfying the $1$-cocycle
identity $c(g \cdot h) = c(g) + \varphi_g(c(h))$ for a group action
$\varphi : G \to \mathrm{Multiplicative}(\mathrm{Aut}(A, +))$. -/
@[instance_reducible]
def ofBijective1Cocycle {A G : Type*} [AddGroup A] [Group G]
    (φ : G →* Multiplicative (AddAut A)) (c : G ≃ A)
    (hc : ∀ g h : G, c (g * h) = c g + (φ g).toAdd (c h)) : SkewLeftBrace A where
  mul x y := c (c.symm x * c.symm y)
  one := c 1
  inv x := c (c.symm x)⁻¹
  mul_assoc x y z := by
    change c (c.symm (c (c.symm x * c.symm y)) * c.symm z) =
      c (c.symm x * c.symm (c (c.symm y * c.symm z)))
    simp only [Equiv.symm_apply_apply, mul_assoc]
  one_mul x := by
    change c (c.symm (c 1) * c.symm x) = x
    simp only [Equiv.symm_apply_apply, one_mul, Equiv.apply_symm_apply]
  mul_one x := by
    change c (c.symm x * c.symm (c 1)) = x
    simp only [Equiv.symm_apply_apply, mul_one, Equiv.apply_symm_apply]
  inv_mul_cancel x := by
    change c (c.symm (c (c.symm x)⁻¹) * c.symm x) = c 1
    simp only [Equiv.symm_apply_apply, inv_mul_cancel]
  mul_add x y z := by
    change c (c.symm x * c.symm (y + z)) =
      c (c.symm x * c.symm y) - x + c (c.symm x * c.symm z)
    rw [hc, hc, hc, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, map_add]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

/-- Multiplicative isomorphism $G \simeq_* (A, \cdot)$ for the skew left brace constructed by
`SkewLeftBrace.ofBijective1Cocycle`. -/
def mulEquivOfBijective1Cocycle {A G : Type*} [AddGroup A] [Group G]
    (φ : G →* Multiplicative (AddAut A)) (c : G ≃ A)
    (hc : ∀ g h : G, c (g * h) = c g + (φ g).toAdd (c h)) :
    @MulEquiv G A _ (ofBijective1Cocycle φ c hc).toMul :=
  let _ : SkewLeftBrace A := ofBijective1Cocycle φ c hc
  { toFun := c
    invFun := c.symm
    left_inv := c.left_inv
    right_inv := c.right_inv
    map_mul' := fun g h ↦ by
      change c (g * h) = c (c.symm (c g) * c.symm (c h))
      simp only [Equiv.symm_apply_apply] }

/-- Formula $\lambda_x(y) = \varphi_{c^{-1}(x)}(y)$ for the skew left brace constructed by
`SkewLeftBrace.ofBijective1Cocycle`. -/
theorem lambdaFun_ofBijective1Cocycle {A G : Type*} [AddGroup A] [Group G]
    (φ : G →* Multiplicative (AddAut A)) (c : G ≃ A)
    (hc : ∀ g h : G, c (g * h) = c g + (φ g).toAdd (c h)) (x y : A) :
    @lambdaFun A (ofBijective1Cocycle φ c hc) x y = (φ (c.symm x)).toAdd y := by
  let _ : SkewLeftBrace A := ofBijective1Cocycle φ c hc
  change -x + c (c.symm x * c.symm y) = (φ (c.symm x)).toAdd y
  rw [hc, Equiv.apply_symm_apply, Equiv.apply_symm_apply, neg_add_cancel_left]

end SkewLeftBrace

end Bijective1Cocycle

section SemidirectProduct

/-- The **semidirect product skew left brace** $B_1 \rtimes_\alpha B_2$ associated to skew left
braces $B_1, B_2$ and a multiplicative group homomorphism
$\alpha : (B_2, \cdot) \to \mathrm{Aut}(B_1, +, \cdot)$. -/
structure SkewLeftBraceSemidirect (B₁ B₂ : Type*) [SkewLeftBrace B₁] [SkewLeftBrace B₂]
    (α : B₂ →* SkewLeftBraceAut B₁) where
  /-- First coordinate in $B_1$. -/
  fst : B₁
  /-- Second coordinate in $B_2$. -/
  snd : B₂

namespace SkewLeftBraceSemidirect

open PaperLib (SkewLeftBraceHom SkewLeftBraceEquiv)
open PaperLib.SkewLeftBrace (Ideal star lambdaFun_zero_right star_zero_left)

section Algebra

variable {B₁ B₂ : Type*} [SkewLeftBrace B₁] [SkewLeftBrace B₂]
  {α : B₂ →* SkewLeftBraceAut B₁}

/-- Extensionality for elements of `SkewLeftBraceSemidirect B₁ B₂ α`. -/
@[ext]
theorem ext {x y : SkewLeftBraceSemidirect B₁ B₂ α} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) :
    x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

/-- Equivalence between `SkewLeftBraceSemidirect B₁ B₂ α` and `B₁ × B₂`. -/
def equivProd : SkewLeftBraceSemidirect B₁ B₂ α ≃ B₁ × B₂ where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinite [Finite B₁] [Finite B₂] : Finite (SkewLeftBraceSemidirect B₁ B₂ α) :=
  Finite.of_equiv (B₁ × B₂) equivProd.symm

instance instAddGroup : AddGroup (SkewLeftBraceSemidirect B₁ B₂ α) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)

instance instSkewLeftBrace : SkewLeftBrace (SkewLeftBraceSemidirect B₁ B₂ α) where
  one := ⟨1, 1⟩
  mul x y := ⟨x.fst * α x.snd y.fst, x.snd * y.snd⟩
  inv x := ⟨α x.snd⁻¹ x.fst⁻¹, x.snd⁻¹⟩
  mul_assoc x y z := by
    apply ext
    · change (x.fst * α x.snd y.fst) * α (x.snd * y.snd) z.fst =
        x.fst * α x.snd (y.fst * α y.snd z.fst)
      rw [map_mul, map_mul, SkewLeftBraceAut.mul_apply, mul_assoc]
    · exact mul_assoc _ _ _
  one_mul x := by
    apply ext
    · change 1 * α 1 x.fst = x.fst
      rw [map_one, SkewLeftBraceAut.one_apply, one_mul]
    · exact one_mul _
  mul_one x := by
    apply ext
    · change x.fst * α x.snd 1 = x.fst
      rw [map_one, mul_one]
    · exact mul_one _
  inv_mul_cancel x := by
    apply ext
    · change α x.snd⁻¹ x.fst⁻¹ * α x.snd⁻¹ x.fst = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    · exact inv_mul_cancel _
  mul_add x y z := by
    apply ext
    · change x.fst * α x.snd (y.fst + z.fst) =
        x.fst * α x.snd y.fst - x.fst + x.fst * α x.snd z.fst
      rw [map_add, SkewLeftBrace.mul_add]
    · exact SkewLeftBrace.mul_add _ _ _

@[simp, grind =] theorem zero_fst : (0 : SkewLeftBraceSemidirect B₁ B₂ α).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : SkewLeftBraceSemidirect B₁ B₂ α).snd = 0 := rfl

@[simp, grind =] theorem add_fst (x y : SkewLeftBraceSemidirect B₁ B₂ α) :
    (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem add_snd (x y : SkewLeftBraceSemidirect B₁ B₂ α) :
    (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem neg_fst (x : SkewLeftBraceSemidirect B₁ B₂ α) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem neg_snd (x : SkewLeftBraceSemidirect B₁ B₂ α) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem one_fst : (1 : SkewLeftBraceSemidirect B₁ B₂ α).fst = 1 := rfl

@[simp, grind =] theorem one_snd : (1 : SkewLeftBraceSemidirect B₁ B₂ α).snd = 1 := rfl

@[simp, grind =] theorem mul_fst (x y : SkewLeftBraceSemidirect B₁ B₂ α) :
    (x * y).fst = x.fst * α x.snd y.fst := rfl

@[simp, grind =] theorem mul_snd (x y : SkewLeftBraceSemidirect B₁ B₂ α) :
    (x * y).snd = x.snd * y.snd := rfl

@[simp, grind =] theorem inv_fst (x : SkewLeftBraceSemidirect B₁ B₂ α) :
    x⁻¹.fst = α x.snd⁻¹ x.fst⁻¹ := rfl

@[simp, grind =] theorem inv_snd (x : SkewLeftBraceSemidirect B₁ B₂ α) : x⁻¹.snd = x.snd⁻¹ := rfl

@[simp, grind =]
theorem lambdaFun_fst (x y : SkewLeftBraceSemidirect B₁ B₂ α) :
    (SkewLeftBrace.lambdaFun x y).fst = SkewLeftBrace.lambdaFun x.fst (α x.snd y.fst) := rfl

@[simp, grind =]
theorem lambdaFun_snd (x y : SkewLeftBraceSemidirect B₁ B₂ α) :
    (SkewLeftBrace.lambdaFun x y).snd = SkewLeftBrace.lambdaFun x.snd y.snd := rfl

@[grind =]
theorem star_fst (x y : SkewLeftBraceSemidirect B₁ B₂ α) :
    (star x y).fst = -x.fst + x.fst * α x.snd y.fst - y.fst := rfl

@[grind =]
theorem star_snd (x y : SkewLeftBraceSemidirect B₁ B₂ α) :
    (star x y).snd = star x.snd y.snd := rfl

/-- Canonical first-factor embedding $B_1 \to B_1 \rtimes_\alpha B_2$, $a_1 \mapsto (a_1, 0)$. -/
def inl : SkewLeftBraceHom B₁ (SkewLeftBraceSemidirect B₁ B₂ α) where
  toFun a₁ := ⟨a₁, 0⟩
  map_zero' := rfl
  map_add' _ _ := ext rfl (add_zero 0).symm
  map_one' := ext rfl SkewLeftBrace.one_eq_zero.symm
  map_mul' a₁ b₁ := by
    apply ext
    · rw [mul_fst, ← SkewLeftBrace.one_eq_zero, map_one, SkewLeftBraceAut.one_apply]
    · rw [mul_snd, SkewLeftBrace.mul_zero]

@[simp, grind =]
theorem inl_fst (a₁ : B₁) : (inl (B₁ := B₁) (B₂ := B₂) (α := α) a₁).fst = a₁ := rfl

@[simp, grind =]
theorem inl_snd (a₁ : B₁) : (inl (B₁ := B₁) (B₂ := B₂) (α := α) a₁).snd = 0 := rfl

theorem inl_injective : Function.Injective (inl (B₁ := B₁) (B₂ := B₂) (α := α)) :=
  fun _ _ h ↦ congrArg SkewLeftBraceSemidirect.fst h

/-- Canonical second-factor embedding $B_2 \to B_1 \rtimes_\alpha B_2$, $a_2 \mapsto (0, a_2)$. -/
def inr : SkewLeftBraceHom B₂ (SkewLeftBraceSemidirect B₁ B₂ α) where
  toFun a₂ := ⟨0, a₂⟩
  map_zero' := rfl
  map_add' _ _ := ext (add_zero 0).symm rfl
  map_one' := ext SkewLeftBrace.one_eq_zero.symm rfl
  map_mul' a₂ b₂ := by
    apply ext
    · rw [mul_fst, map_zero, SkewLeftBrace.mul_zero]
    · rfl

@[simp, grind =]
theorem inr_fst (a₂ : B₂) : (inr (B₁ := B₁) (B₂ := B₂) (α := α) a₂).fst = 0 := rfl

@[simp, grind =]
theorem inr_snd (a₂ : B₂) : (inr (B₁ := B₁) (B₂ := B₂) (α := α) a₂).snd = a₂ := rfl

theorem inr_injective : Function.Injective (inr (B₁ := B₁) (B₂ := B₂) (α := α)) :=
  fun _ _ h ↦ congrArg SkewLeftBraceSemidirect.snd h

/-- Canonical second-coordinate projection $B_1 \rtimes_\alpha B_2 \to B_2$,
$(a_1, a_2) \mapsto a_2$. -/
def sndHom : SkewLeftBraceHom (SkewLeftBraceSemidirect B₁ B₂ α) B₂ where
  toFun x := x.snd
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem sndHom_apply (x : SkewLeftBraceSemidirect B₁ B₂ α) : sndHom x = x.snd := rfl

theorem sndHom_surjective :
    Function.Surjective (sndHom (B₁ := B₁) (B₂ := B₂) (α := α)) :=
  fun b ↦ ⟨⟨0, b⟩, rfl⟩

/-! ### Ideals in `SkewLeftBraceSemidirect` -/

/-- The canonical ideal $B_1 \times \{0\} = \ker(\pi_2)$ of $B_1 \rtimes_\alpha B_2$. -/
def inlRangeIdeal : Ideal (SkewLeftBraceSemidirect B₁ B₂ α) :=
  (sndHom (B₁ := B₁) (B₂ := B₂) (α := α)).ker

@[simp, grind =]
theorem mem_inlRangeIdeal_iff {x : SkewLeftBraceSemidirect B₁ B₂ α} :
    x ∈ inlRangeIdeal (B₁ := B₁) (B₂ := B₂) (α := α) ↔ x.snd = 0 := Iff.rfl

theorem inl_mem_inlRangeIdeal (a₁ : B₁) :
    inl (B₁ := B₁) (B₂ := B₂) (α := α) a₁ ∈ inlRangeIdeal := rfl

/-- Canonical skew left brace isomorphism $B_1 \simeq B_1 \times \{0\}$. -/
def inlRangeEquiv : SkewLeftBraceEquiv B₁ (inlRangeIdeal (B₁ := B₁) (B₂ := B₂) (α := α)) where
  toFun a₁ := ⟨inl a₁, inl_mem_inlRangeIdeal a₁⟩
  invFun x := x.1.fst
  left_inv _ := rfl
  right_inv x := Subtype.ext (ext rfl (x.2 : x.1.snd = 0).symm)
  map_add' _ _ := Subtype.ext (ext rfl (add_zero 0).symm)
  map_mul' a₁ b₁ := Subtype.ext ((inl (B₁ := B₁) (B₂ := B₂) (α := α)).map_mul a₁ b₁)

@[simp, grind =]
theorem inlRangeEquiv_apply_coe (a₁ : B₁) :
    (inlRangeEquiv (B₁ := B₁) (B₂ := B₂) (α := α) a₁ : SkewLeftBraceSemidirect B₁ B₂ α) =
      inl a₁ := rfl

@[simp, grind =]
theorem inlRangeEquiv_symm_apply (x : inlRangeIdeal (B₁ := B₁) (B₂ := B₂) (α := α)) :
    (inlRangeEquiv (B₁ := B₁) (B₂ := B₂) (α := α)).symm x = x.1.fst := rfl

/-- Canonical skew left brace isomorphism
$(B_1 \rtimes_\alpha B_2) / (B_1 \times \{0\}) \simeq B_2$. -/
noncomputable def quotientInlRangeEquiv :
    SkewLeftBraceEquiv
      (SkewLeftBraceSemidirect B₁ B₂ α ⧸
        (inlRangeIdeal (B₁ := B₁) (B₂ := B₂) (α := α)).toAddSubgroup) B₂ :=
  (sndHom (B₁ := B₁) (B₂ := B₂) (α := α)).quotientKerEquivOfSurjective sndHom_surjective

@[grind =]
theorem quotientInlRangeEquiv_mk (x : SkewLeftBraceSemidirect B₁ B₂ α) :
    quotientInlRangeEquiv (Ideal.Quotient.mk inlRangeIdeal x) = x.snd := rfl

/-- Second-coordinate projection $\pi_2(I)$ of an ideal $I$ of $B_1 \rtimes_\alpha B_2$ is an
ideal of $B_2$. -/
def mapSnd (I : Ideal (SkewLeftBraceSemidirect B₁ B₂ α)) : Ideal B₂ :=
  I.map sndHom_surjective

@[simp, grind =]
theorem mem_mapSnd_iff {I : Ideal (SkewLeftBraceSemidirect B₁ B₂ α)} {b : B₂} :
    b ∈ mapSnd I ↔ ∃ a : B₁, (⟨a, b⟩ : SkewLeftBraceSemidirect B₁ B₂ α) ∈ I := by
  rw [mapSnd, Ideal.mem_map]
  exact ⟨fun ⟨x, hx, hxb⟩ ↦ ⟨x.fst, by cases x; cases hxb; exact hx⟩,
    fun ⟨a, ha⟩ ↦ ⟨⟨a, b⟩, ha, rfl⟩⟩

/-- For an ideal $J$ of $B_2$ contained in $\ker(\alpha)$, $\{0\} \times J$ is an ideal of
$B_1 \rtimes_\alpha B_2$. -/
def inrIdeal (J : Ideal B₂) (hJ : ∀ b ∈ J, α b = 1) :
    Ideal (SkewLeftBraceSemidirect B₁ B₂ α) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ J}
  zero_mem' := ⟨rfl, J.zero_mem'⟩
  add_mem' hx hy := ⟨by rw [add_fst, hx.1, hy.1, add_zero], J.add_mem' hx.2 hy.2⟩
  neg_mem' hx := ⟨by rw [neg_fst, hx.1, neg_zero], J.neg_mem' hx.2⟩
  mul_mem' hx hy := by
    refine ⟨?_, J.mul_mem' hx.2 hy.2⟩
    rw [mul_fst, hx.1, hy.1, map_zero, SkewLeftBrace.mul_zero]
  inv_mem' hx := by
    refine ⟨?_, J.inv_mem' hx.2⟩
    rw [inv_fst, hx.1, ← SkewLeftBrace.one_eq_zero, inv_one, map_one, SkewLeftBrace.one_eq_zero]
  add_normal' n hn g := by
    refine ⟨?_, J.add_normal' n.snd hn.2 g.snd⟩
    rw [add_fst, add_fst, neg_fst, hn.1, add_zero, add_neg_cancel]
  lambda_mem' a x hx := by
    refine ⟨?_, J.lambda_mem' a.snd x.snd hx.2⟩
    rw [lambdaFun_fst, hx.1, map_zero, lambdaFun_zero_right]
  star_right_mem' u hu a := by
    refine ⟨?_, J.star_right_mem' u.snd hu.2 a.snd⟩
    rw [star_fst, hu.1, hJ u.snd hu.2, SkewLeftBraceAut.one_apply, neg_zero, zero_add,
      SkewLeftBrace.zero_mul, sub_self]

@[simp, grind =]
theorem mem_inrIdeal_iff {J : Ideal B₂} {hJ : ∀ b ∈ J, α b = 1}
    {x : SkewLeftBraceSemidirect B₁ B₂ α} :
    x ∈ inrIdeal J hJ ↔ x.fst = 0 ∧ x.snd ∈ J := Iff.rfl

/-- For an $\alpha$-invariant ideal $J$ of $B_1$, $J \times \{0\}$ is an ideal of
$B_1 \rtimes_\alpha B_2$. -/
def inlIdeal (J : Ideal B₁) (hJ : ∀ b : B₂, ∀ x ∈ J, α b x ∈ J) :
    Ideal (SkewLeftBraceSemidirect B₁ B₂ α) where
  carrier := {x | x.fst ∈ J ∧ x.snd = 0}
  zero_mem' := ⟨J.zero_mem', rfl⟩
  add_mem' hx hy := ⟨J.add_mem' hx.1 hy.1, by rw [add_snd, hx.2, hy.2, add_zero]⟩
  neg_mem' hx := ⟨J.neg_mem' hx.1, by rw [neg_snd, hx.2, neg_zero]⟩
  mul_mem' hx hy := by
    refine ⟨J.mul_mem' hx.1 (hJ _ _ hy.1), ?_⟩
    rw [mul_snd, hx.2, hy.2, SkewLeftBrace.mul_zero]
  inv_mem' hx := by
    refine ⟨hJ _ _ (J.inv_mem' hx.1), ?_⟩
    rw [inv_snd, hx.2, ← SkewLeftBrace.one_eq_zero, inv_one, SkewLeftBrace.one_eq_zero]
  add_normal' n hn g := by
    refine ⟨J.add_normal' n.fst hn.1 g.fst, ?_⟩
    rw [add_snd, add_snd, neg_snd, hn.2, add_zero, add_neg_cancel]
  lambda_mem' a x hx := by
    refine ⟨J.lambda_mem' a.fst (α a.snd x.fst) (hJ a.snd x.fst hx.1), ?_⟩
    rw [lambdaFun_snd, hx.2, lambdaFun_zero_right]
  star_right_mem' u hu a := by
    have h0 : α u.snd a.fst = a.fst := by
      rw [hu.2, ← SkewLeftBrace.one_eq_zero, map_one, SkewLeftBraceAut.one_apply]
    refine ⟨?_, ?_⟩
    · rw [star_fst, h0]
      exact J.star_right_mem' u.fst hu.1 a.fst
    · rw [star_snd, hu.2, star_zero_left]

@[simp, grind =]
theorem mem_inlIdeal_iff {J : Ideal B₁}
    {hJ : ∀ b : B₂, ∀ x ∈ J, α b x ∈ J} {x : SkewLeftBraceSemidirect B₁ B₂ α} :
    x ∈ inlIdeal J hJ ↔ x.fst ∈ J ∧ x.snd = 0 := Iff.rfl

end Algebra

end SkewLeftBraceSemidirect

end SemidirectProduct

section SimpleArtinianSemiprime

namespace SkewLeftBrace

open PaperLib
open PaperLib.SkewLeftBrace

section Definitions

variable (A : Type*) [SkewLeftBrace A]

/-- A skew left brace $A$ is **of abelian type** if its additive group $(A, +)$ is commutative. -/
def IsAbelianType : Prop :=
  ∀ a b : A, a + b = b + a

theorem isAbelianType_def : IsAbelianType A = (∀ a b : A, a + b = b + a) := rfl

/-- A skew left brace $A$ is **Artinian** if its ideal lattice satisfies the descending chain
condition (`WellFounded (· < ·)` on `Ideal A`). -/
def IsArtinian : Prop :=
  WellFounded ((· < ·) : Ideal A → Ideal A → Prop)

theorem isArtinian_def : IsArtinian A = WellFounded ((· < ·) : Ideal A → Ideal A → Prop) := rfl

/-- Inductive closure of a family $\mathcal{S}$ of ideals of $A$ under binary star subgroups
$(H_1, H_2) \mapsto H_1 \ast H_2$, capturing arbitrary parenthesized $\ast$-products of ideals
from $\mathcal{S}$. -/
inductive IteratedStarProdFrom (𝒮 : Set (Ideal A)) : AddSubgroup A → Prop where
  | of_mem {I : Ideal A} (hI : I ∈ 𝒮) : IteratedStarProdFrom 𝒮 I.toAddSubgroup
  | star {H₁ H₂ : AddSubgroup A} (h₁ : IteratedStarProdFrom 𝒮 H₁)
      (h₂ : IteratedStarProdFrom 𝒮 H₂) :
      IteratedStarProdFrom 𝒮 (starSubgroup (H₁ : Set A) (H₂ : Set A))

/-- A skew left brace $A$ is **semiprime** if $I \ast I \ne \{0\}$ for every nonzero ideal $I$
of $A$. -/
def IsSemiprime : Prop :=
  ∀ I : Ideal A, I ≠ ⊥ → starSubgroup (I : Set A) (I : Set A) ≠ ⊥

theorem isSemiprime_def :
    IsSemiprime A = ∀ I : Ideal A, I ≠ ⊥ → starSubgroup (I : Set A) (I : Set A) ≠ ⊥ := rfl

/-- A skew left brace $A$ is **prime** if $I \ast J \ne \{0\}$ for all nonzero ideals $I, J$ of
$A$. -/
def IsPrime : Prop :=
  ∀ I J : Ideal A, I ≠ ⊥ → J ≠ ⊥ → starSubgroup (I : Set A) (J : Set A) ≠ ⊥

theorem isPrime_def :
    IsPrime A = ∀ I J : Ideal A, I ≠ ⊥ → J ≠ ⊥ → starSubgroup (I : Set A) (J : Set A) ≠ ⊥ := rfl

/-- A skew left brace $A$ is **strongly semiprime** if for every nonzero ideal $I$ of $A$, every
iterated $\ast$-product of copies of $I$ is nonzero. -/
def IsStronglySemiprime : Prop :=
  ∀ I : Ideal A, I ≠ ⊥ → ∀ H : AddSubgroup A, IteratedStarProdFrom A {I} H → H ≠ ⊥

theorem isStronglySemiprime_def :
    IsStronglySemiprime A =
      ∀ I : Ideal A, I ≠ ⊥ → ∀ H : AddSubgroup A, IteratedStarProdFrom A {I} H → H ≠ ⊥ := rfl

/-- A skew left brace $A$ is **strongly prime** if every iterated $\ast$-product of nonzero ideals
of $A$ is nonzero. -/
def IsStronglyPrime : Prop :=
  ∀ H : AddSubgroup A, IteratedStarProdFrom A {I : Ideal A | I ≠ ⊥} H → H ≠ ⊥

theorem isStronglyPrime_def :
    IsStronglyPrime A =
      ∀ H : AddSubgroup A, IteratedStarProdFrom A {I : Ideal A | I ≠ ⊥} H → H ≠ ⊥ := rfl

end Definitions

section Properties

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Every finite skew left brace is Artinian. -/
theorem IsArtinian.of_finite [Finite A] : IsArtinian A :=
  Finite.wellFounded_of_trans_of_irrefl _

/-- In an Artinian skew left brace, every nonzero ideal contains a minimal ideal. -/
theorem IsArtinian.exists_isMinimal_le (hA : IsArtinian A) {K : Ideal A} (hK : K ≠ ⊥) :
    ∃ M : Ideal A, SkewLeftBrace.Ideal.IsMinimal M ∧ M ≤ K := by
  have hne : {M : Ideal A | M ≠ ⊥ ∧ M ≤ K}.Nonempty := ⟨K, hK, le_rfl⟩
  obtain ⟨M, ⟨hM0, hMK⟩, hmin⟩ := hA.has_min {M : Ideal A | M ≠ ⊥ ∧ M ≤ K} hne
  refine ⟨M, Ideal.isMinimal_iff.mpr ⟨hM0, fun L hLM ↦ ?_⟩, hMK⟩
  by_cases hL0 : L = ⊥
  · exact Or.inl hL0
  · refine Or.inr (le_antisymm hLM ?_)
    by_contra hnot
    exact hmin L ⟨hL0, hLM.trans hMK⟩ (lt_of_le_of_ne hLM fun h ↦ hnot (le_of_eq h.symm))

theorem IteratedStarProdFrom.mono {𝒮 𝒯 : Set (Ideal A)} (hST : 𝒮 ⊆ 𝒯) {H : AddSubgroup A}
    (hH : IteratedStarProdFrom A 𝒮 H) : IteratedStarProdFrom A 𝒯 H := by
  induction hH with
  | of_mem hI => exact .of_mem (hST hI)
  | star _ _ ih₁ ih₂ => exact .star ih₁ ih₂

/-- Every strongly prime skew left brace is prime. -/
theorem IsStronglyPrime.isPrime (hA : IsStronglyPrime A) : IsPrime A := by
  rw [isStronglyPrime_def] at hA
  rw [isPrime_def]
  intro I J hI hJ
  have hprod : IteratedStarProdFrom A {K : Ideal A | K ≠ ⊥}
      (starSubgroup (I.toAddSubgroup : Set A) (J.toAddSubgroup : Set A)) :=
    IteratedStarProdFrom.star (H₁ := I.toAddSubgroup) (H₂ := J.toAddSubgroup)
      (IteratedStarProdFrom.of_mem hI) (IteratedStarProdFrom.of_mem hJ)
  exact hA _ hprod

/-- Every strongly prime skew left brace is strongly semiprime. -/
theorem IsStronglyPrime.isStronglySemiprime (hA : IsStronglyPrime A) : IsStronglySemiprime A := by
  rw [isStronglyPrime_def] at hA
  rw [isStronglySemiprime_def]
  intro I hI H hH
  have hsub : ({I} : Set (Ideal A)) ⊆ {K : Ideal A | K ≠ ⊥} := by
    intro K hK
    rw [Set.mem_singleton_iff.mp hK]
    exact hI
  exact hA H (hH.mono hsub)

/-- Every prime skew left brace is semiprime. -/
theorem IsPrime.isSemiprime (hA : IsPrime A) : IsSemiprime A := by
  rw [isSemiprime_def]
  intro I hI
  exact hA I I hI hI

/-- Every strongly semiprime skew left brace is semiprime. -/
theorem IsStronglySemiprime.isSemiprime (hA : IsStronglySemiprime A) : IsSemiprime A := by
  rw [isSemiprime_def]
  intro I hI
  have hprod : IteratedStarProdFrom A {I}
      (starSubgroup (I.toAddSubgroup : Set A) (I.toAddSubgroup : Set A)) :=
    IteratedStarProdFrom.star (H₁ := I.toAddSubgroup) (H₂ := I.toAddSubgroup)
      (IteratedStarProdFrom.of_mem (Set.mem_singleton I))
      (IteratedStarProdFrom.of_mem (Set.mem_singleton I))
  exact hA I hI _ hprod

/-- A non-trivial skew left brace whose only ideals are $\bot$ and $\top$ is strongly prime. -/
theorem IsStronglyPrime.of_ideals_eq_bot_or_top (hnt : Nontrivial A)
    (hsimp : ∀ I : Ideal A, I = ⊥ ∨ I = ⊤) (hntriv : ¬ IsTrivial A) : IsStronglyPrime A := by
  have h1 : (rightPower A 1).toAddSubgroup = starSubgroup (Set.univ : Set A) Set.univ := by
    rw [toAddSubgroup_rightPower_succ]
    rfl
  have htop_ideal : rightPower A 1 = ⊤ := by
    rcases hsimp (rightPower A 1) with hbot | htop
    · exfalso
      apply hntriv
      rw [isTrivial_iff_starSubgroup_univ_eq_bot, ← h1, hbot, Ideal.toAddSubgroup_bot]
    · exact htop
  have htop_star : starSubgroup ((⊤ : Ideal A) : Set A) ((⊤ : Ideal A) : Set A) = ⊤ := by
    change starSubgroup (Set.univ : Set A) Set.univ = ⊤
    rw [← h1, htop_ideal, Ideal.toAddSubgroup_top]
  rw [isStronglyPrime_def]
  intro H hH
  have htop : H = ⊤ := by
    induction hH with
    | @of_mem I hI =>
      rcases hsimp I with rfl | rfl
      · exact False.elim (hI rfl)
      · rfl
    | @star H₁ H₂ _ _ ih₁ ih₂ =>
      rw [ih₁, ih₂]
      exact htop_star
  rw [htop]
  intro hbot
  obtain ⟨x, y, hxy⟩ := hnt
  have hx : x = 0 := AddSubgroup.mem_bot.mp (hbot ▸ AddSubgroup.mem_top x)
  have hy : y = 0 := AddSubgroup.mem_bot.mp (hbot ▸ AddSubgroup.mem_top y)
  exact hxy (hx.trans hy.symm)

/-- Transport of `IsAbelianType` along a skew left brace isomorphism. -/
theorem isAbelianType_congr (e : SkewLeftBraceEquiv A B) : IsAbelianType A ↔ IsAbelianType B := by
  rw [isAbelianType_def, isAbelianType_def]
  constructor
  · intro hA b₁ b₂
    obtain ⟨a₁, rfl⟩ := e.surjective b₁
    obtain ⟨a₂, rfl⟩ := e.surjective b₂
    simp only [SkewLeftBraceEquiv.toAddEquiv_apply]
    rw [← e.map_add, hA a₁ a₂, e.map_add]
  · intro hB a₁ a₂
    apply e.injective
    simp only [SkewLeftBraceEquiv.toAddEquiv_apply]
    rw [e.map_add, hB (e a₁) (e a₂), ← e.map_add]

private theorem map_starSubgroup_of_hom (f : SkewLeftBraceHom A B)
    (H₁ H₂ : AddSubgroup A) :
    (starSubgroup (H₁ : Set A) (H₂ : Set A)).map f.toAddMonoidHom =
      starSubgroup ((H₁.map f.toAddMonoidHom : AddSubgroup B) : Set B)
        ((H₂.map f.toAddMonoidHom : AddSubgroup B) : Set B) := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap, starSubgroup_le_iff]
    intro x hx y hy
    rw [AddSubgroup.mem_comap]
    change f (star x y) ∈ _
    rw [f.map_star]
    have hx' : f x ∈ H₁.map f.toAddMonoidHom := by
      rw [AddSubgroup.mem_map]
      exact ⟨x, hx, rfl⟩
    have hy' : f y ∈ H₂.map f.toAddMonoidHom := by
      rw [AddSubgroup.mem_map]
      exact ⟨y, hy, rfl⟩
    exact star_mem_starSubgroup hx' hy'
  · rw [starSubgroup_le_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [AddSubgroup.mem_map]
    exact ⟨star x y, star_mem_starSubgroup hx hy, f.map_star x y⟩

private theorem map_iteratedStarProd_of_surjective (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) {𝒮 : Set (Ideal A)} {H : AddSubgroup A}
    (hH : IteratedStarProdFrom A 𝒮 H) :
    IteratedStarProdFrom B ((fun I : Ideal A ↦ I.map hf) '' 𝒮) (H.map f.toAddMonoidHom) := by
  induction hH with
  | @of_mem I hI =>
    have heq : I.toAddSubgroup.map f.toAddMonoidHom = (I.map hf).toAddSubgroup := rfl
    rw [heq]
    apply IteratedStarProdFrom.of_mem
    rw [Set.mem_image]
    exact ⟨I, hI, rfl⟩
  | @star H₁ H₂ _ _ ih₁ ih₂ =>
    rw [map_starSubgroup_of_hom f H₁ H₂]
    exact .star ih₁ ih₂

private theorem isSemiprime_of_equiv (e : SkewLeftBraceEquiv A B) (hA : IsSemiprime A) :
    IsSemiprime B := by
  rw [isSemiprime_def]
  intro J hJ
  let I : Ideal A := J.comap e.toSkewLeftBraceHom
  have hI : I ≠ ⊥ := by
    intro hbot
    apply hJ
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : e x ∈ J ↔ x = 0 := by
      have hmem : x ∈ I ↔ x = 0 := by rw [hbot]; exact Ideal.mem_bot
      exact hmem
    rw [e.toAddEquiv_apply, Ideal.mem_bot, hx]
    exact ⟨fun h ↦ h ▸ e.map_zero, fun h ↦ e.injective (h.trans e.map_zero.symm)⟩
  have hstar : starSubgroup (I : Set A) (I : Set A) ≠ ⊥ := hA I hI
  intro hJbot
  apply hstar
  rw [eq_bot_iff]
  intro x hx
  have hfx : e.toSkewLeftBraceHom x ∈ starSubgroup (J : Set B) (J : Set B) := by
    have hmap : e.toSkewLeftBraceHom x ∈
        AddSubgroup.map e.toSkewLeftBraceHom.toAddMonoidHom
          (starSubgroup (I.toAddSubgroup : Set A) (I.toAddSubgroup : Set A)) := by
      rw [AddSubgroup.mem_map]
      exact ⟨x, hx, rfl⟩
    rw [map_starSubgroup_of_hom e.toSkewLeftBraceHom I.toAddSubgroup I.toAddSubgroup] at hmap
    have hle : starSubgroup ((I.toAddSubgroup.map e.toSkewLeftBraceHom.toAddMonoidHom :
          AddSubgroup B) : Set B)
        ((I.toAddSubgroup.map e.toSkewLeftBraceHom.toAddMonoidHom :
          AddSubgroup B) : Set B) ≤ starSubgroup (J : Set B) (J : Set B) := by
      rw [starSubgroup_le_iff]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact star_mem_starSubgroup ha hb
    exact hle hmap
  rw [hJbot, AddSubgroup.mem_bot] at hfx
  exact AddSubgroup.mem_bot.mpr (e.injective (hfx.trans e.map_zero.symm))

/-- Transport of `IsSemiprime` along a skew left brace isomorphism. -/
theorem isSemiprime_congr (e : SkewLeftBraceEquiv A B) : IsSemiprime A ↔ IsSemiprime B :=
  ⟨isSemiprime_of_equiv e, isSemiprime_of_equiv e.symm⟩

private theorem isStronglySemiprime_of_equiv (e : SkewLeftBraceEquiv A B)
    (hA : IsStronglySemiprime A) : IsStronglySemiprime B := by
  rw [isStronglySemiprime_def]
  intro J hJ H hH
  let I : Ideal A := J.comap e.toSkewLeftBraceHom
  have hI : I ≠ ⊥ := by
    intro hbot
    apply hJ
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : e x ∈ J ↔ x = 0 := by
      have hmem : x ∈ I ↔ x = 0 := by rw [hbot]; exact Ideal.mem_bot
      exact hmem
    rw [e.toAddEquiv_apply, Ideal.mem_bot, hx]
    exact ⟨fun h ↦ h ▸ e.map_zero, fun h ↦ e.injective (h.trans e.map_zero.symm)⟩
  have hsurj : Function.Surjective e.symm.toSkewLeftBraceHom := e.symm.surjective
  have hH' := map_iteratedStarProd_of_surjective e.symm.toSkewLeftBraceHom hsurj hH
  have hset :
      ((fun K : Ideal B ↦ K.map hsurj) '' ({J} : Set (Ideal B))) = {I} := by
    rw [Set.image_singleton]
    congr 1
    ext x
    rw [Ideal.mem_map, Ideal.mem_comap, SkewLeftBraceEquiv.toSkewLeftBraceHom_apply]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩
    rw [← hyx, SkewLeftBraceEquiv.toSkewLeftBraceHom_apply, e.apply_symm_apply]
    exact hy
  rw [hset] at hH'
  intro hHbot
  apply hA I hI _ hH'
  rw [hHbot, AddSubgroup.map_bot]

/-- Transport of `IsStronglySemiprime` along a skew left brace isomorphism. -/
theorem isStronglySemiprime_congr (e : SkewLeftBraceEquiv A B) :
    IsStronglySemiprime A ↔ IsStronglySemiprime B :=
  ⟨isStronglySemiprime_of_equiv e, isStronglySemiprime_of_equiv e.symm⟩

/-- Extension theorem for semiprimality: if an ideal $I$ of $A$ and the quotient $A / I$ are
semiprime skew left braces, then $A$ is semiprime. -/
theorem IsSemiprime.of_ideal_and_quotient (I : Ideal A) (hI : IsSemiprime I)
    (hQ : IsSemiprime (A ⧸ I.toAddSubgroup)) : IsSemiprime A := by
  intro K hK hKstar
  let Kbar : Ideal (A ⧸ I.toAddSubgroup) := K.map (Ideal.Quotient.mk_surjective I)
  have hKbar_star : starSubgroup (Kbar : Set (A ⧸ I.toAddSubgroup))
      (Kbar : Set (A ⧸ I.toAddSubgroup)) = ⊥ := by
    rw [eq_bot_iff, starSubgroup_le_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : star x y ∈ starSubgroup (K : Set A) (K : Set A) := star_mem_starSubgroup hx hy
    rw [hKstar, AddSubgroup.mem_bot] at hxy
    rw [← (Ideal.Quotient.mk I).map_star, hxy, (Ideal.Quotient.mk I).map_zero,
      AddSubgroup.mem_bot]
  have hKbar_bot : Kbar = ⊥ := by
    by_contra hne
    exact hQ Kbar hne hKbar_star
  have hKI : K ≤ I := by
    intro x hx
    have hmem : Ideal.Quotient.mk I x ∈ Kbar := ⟨x, hx, rfl⟩
    rw [hKbar_bot, Ideal.mem_bot, Ideal.Quotient.mk_eq_zero_iff] at hmem
    exact hmem
  let K₀ : Ideal I := K.comap I.subtype
  have hK₀_ne : K₀ ≠ ⊥ := by
    intro hbot
    apply hK
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (Ideal.mem_bot.mp hx).symm ▸ K.zero_mem'⟩
    have hsub : (⟨x, hKI hx⟩ : I) ∈ K₀ := hx
    rw [hbot, Ideal.mem_bot] at hsub
    exact Ideal.mem_bot.mpr (congrArg Subtype.val hsub)
  have hK₀_star : starSubgroup (K₀ : Set I) (K₀ : Set I) = ⊥ := by
    rw [eq_bot_iff, starSubgroup_le_iff]
    intro x hx y hy
    have hxy : star (x : A) (y : A) ∈ starSubgroup (K : Set A) (K : Set A) :=
      star_mem_starSubgroup hx hy
    rw [hKstar, AddSubgroup.mem_bot] at hxy
    exact AddSubgroup.mem_bot.mpr (Subtype.ext hxy)
  exact hI K₀ hK₀_ne hK₀_star

/-- **Kinnear's Theorem** (Corollary 2.8 of Kinnear 2021): if $B_1$ and $B_2$ are semiprime skew
left braces, then any semidirect product $B_1 \rtimes_\alpha B_2$ is semiprime. -/
theorem IsSemiprime.semidirect {B₁ B₂ : Type*} [SkewLeftBrace B₁] [SkewLeftBrace B₂]
    {α : B₂ →* SkewLeftBraceAut B₁} (h₁ : IsSemiprime B₁) (h₂ : IsSemiprime B₂) :
    IsSemiprime (SkewLeftBraceSemidirect B₁ B₂ α) := by
  apply IsSemiprime.of_ideal_and_quotient (SkewLeftBraceSemidirect.inlRangeIdeal (α := α))
  · exact (isSemiprime_congr (SkewLeftBraceSemidirect.inlRangeEquiv (α := α))).mp h₁
  · exact (isSemiprime_congr (SkewLeftBraceSemidirect.quotientInlRangeEquiv (α := α))).mpr h₂

end Properties

section Witnesses

/-- The trivial skew left brace on $\mathbb{Z}/2\mathbb{Z}$ is nontrivial and its only ideals
are $\bot$ and $\top$. -/
theorem trivialSkewLeftBrace_zmod2_ideals_eq_bot_or_top :
    Nontrivial (TrivialSkewLeftBrace (ZMod 2)) ∧
      ∀ I : Ideal (TrivialSkewLeftBrace (ZMod 2)), I = ⊥ ∨ I = ⊤ := by
  refine ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases congrArg TrivialSkewLeftBrace.toAdd h⟩, fun I ↦ ?_⟩
  by_cases h1 : (⟨1⟩ : TrivialSkewLeftBrace (ZMod 2)) ∈ I
  · right
    ext x
    refine ⟨fun _ ↦ Ideal.mem_top x, fun _ ↦ ?_⟩
    rcases x with ⟨v⟩
    fin_cases v
    · exact I.zero_mem'
    · exact h1
  · left
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (Ideal.mem_bot.mp hx).symm ▸ I.zero_mem'⟩
    rcases x with ⟨v⟩
    fin_cases v
    · rfl
    · exact False.elim (h1 hx)

/-- The trivial skew left brace on $\mathbb{Z}/2\mathbb{Z}$ is not semiprime. -/
theorem trivialSkewLeftBrace_zmod2_not_isSemiprime :
    ¬ IsSemiprime (TrivialSkewLeftBrace (ZMod 2)) := by
  intro hsp
  apply hsp ⊤
  · intro hbot
    have hmem :
        (⟨1⟩ : TrivialSkewLeftBrace (ZMod 2)) ∈ (⊥ : Ideal (TrivialSkewLeftBrace (ZMod 2))) :=
      hbot ▸ Ideal.mem_top _
    rw [Ideal.mem_bot] at hmem
    cases hmem
  · rw [eq_bot_iff, starSubgroup_le_iff]
    intro x _ y _
    rw [AddSubgroup.mem_bot, star_apply, TrivialSkewLeftBrace.isTrivial x y, neg_add_cancel_left,
      sub_self]

/-- The trivial skew left brace on $\mathbb{Z}$ is not Artinian, as witnessed by the strictly
descending chain $(2^n \mathbb{Z})_{n \ge 0}$ of ideals. -/
theorem trivialSkewLeftBrace_int_not_isArtinian : ¬ IsArtinian (TrivialSkewLeftBrace ℤ) := by
  let f : ℕ → Ideal (TrivialSkewLeftBrace ℤ) := fun n ↦
    { carrier := {x : TrivialSkewLeftBrace ℤ | ((2 : ℤ) ^ n) ∣ x.toAdd}
      zero_mem' := dvd_zero _
      add_mem' := fun ha hb ↦ dvd_add ha hb
      neg_mem' := fun ha ↦ dvd_neg.mpr ha
      mul_mem' := fun ha hb ↦ dvd_add ha hb
      inv_mem' := fun ha ↦ dvd_neg.mpr ha
      add_normal' := fun _ hn g ↦ by
        change ((2 : ℤ) ^ n) ∣ (g.toAdd + _ + -g.toAdd)
        simpa [add_comm, add_left_comm] using hn
      lambda_mem' := fun a _ hx ↦ by
        change ((2 : ℤ) ^ n) ∣ (-a.toAdd + (a.toAdd + _))
        simpa using hx
      star_right_mem' := fun u _ a ↦ by
        change ((2 : ℤ) ^ n) ∣ (-u.toAdd + (u.toAdd + a.toAdd) - a.toAdd)
        simp }
  intro hart
  have hanti : ∀ n : ℕ, f (n + 1) < f n := by
    intro n
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      exact dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) hx
    · intro heq
      have hmem : (⟨(2 : ℤ) ^ n⟩ : TrivialSkewLeftBrace ℤ) ∈ f n := dvd_refl _
      rw [← heq] at hmem
      have hdiv : ((2 : ℤ) ^ (n + 1)) ∣ (2 : ℤ) ^ n := hmem
      have hle : ((2 : ℤ) ^ (n + 1)) ≤ (2 : ℤ) ^ n :=
        Int.le_of_dvd (pow_pos (by decide) n) hdiv
      have hlt : ((2 : ℤ) ^ n : ℤ) < (2 : ℤ) ^ (n + 1) :=
        pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self n)
      omega
  have hall : ∀ I : Ideal (TrivialSkewLeftBrace ℤ), ∀ n : ℕ, f n = I → False := by
    intro I
    induction I using hart.induction with
    | h I ih =>
      rintro n rfl
      exact ih (f (n + 1)) (hanti n) (n + 1) rfl
  exact hall (f 0) 0 rfl

end Witnesses

end SkewLeftBrace

end SimpleArtinianSemiprime
