module

public import PaperLib.Algebra.Universal.BarycentricAlgebra.Basic
public import PaperLib.Topology.Order.ScottLawson
public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Order.ScottContinuity
public import Mathlib.Topology.UnitInterval

/-!
# Kegelspitzen and Continuous Kegelspitzen

Foundational theory of pointed barycentric algebras, Kegelspitzen, and continuous Kegelspitzen
(Keimel–Plotkin 2017): closed-interval convex combinations `PaperLib.BarycentricAlgebra.convComb`,
pointed barycentric algebras (`Order.PointedBarycentricAlgebra`) and scalar multiplication
`smulUnit`, Kegelspitzen (`Order.Kegelspitze`), continuous Kegelspitzen
(`Order.ContinuousKegelspitze`), morphisms, equivalences, concrete categories
(`Order.KegelspitzeCat`, `Order.ContinuousKegelspitzeCat`), and canonical instances on
`Set.Icc (0 : ℝ) 1`, indexed products `∀ i, K i`, and `Order.ScottContinuousHom D K`. All proofs
use standard Lean axioms only.

## Main declarations

- `PaperLib.BarycentricAlgebra.convComb`, `convComb_def`, `convComb_of_mem_Ioo`, `convComb_one`,
  `convComb_zero`, `convComb_self`, `convComb_symm`, `convComb_assoc`, `convComb_entropic`,
  `convComb_ofModule`, `convComb_unitInterval`, `convComb_pi_apply`,
  `PaperLib.BarycentricHom.map_convComb`.
- `Order.PointedBarycentricAlgebra`, `Order.PointedBarycentricAlgebra.smulUnit`,
  `Order.PointedBarycentricHom`, `Order.PointedBarycentricEquiv`.
- `Order.Kegelspitze`, `Order.Kegelspitze.bot_le`, `Order.ContinuousKegelspitze`,
  `Order.KegelspitzeHom`, `Order.KegelspitzeEquiv`, `Order.KegelspitzeCat`,
  `Order.ContinuousKegelspitzeCat`, `Order.instContinuousKegelspitzeUnitInterval`,
  `Order.instKegelspitzePi`, `Order.instKegelspitzeScottContinuousHom`.
-/

public section

open PaperLib

universe u v w

/-! ### 1. Closed-Interval Convex Combinations -/

namespace PaperLib.BarycentricAlgebra
section ConvComb
variable {A : Type*} [BarycentricAlgebra A]

/-- Closed-interval convex combination `r • a + (1 - r) • b` for `r ∈ [0, 1]`, extending
`BarycentricAlgebra.op` (which models `(1 - p) • x + p • y` for `p ∈ (0, 1)`). -/
noncomputable def convComb (r : Set.Icc (0 : ℝ) 1) (a b : A) : A :=
  @dite _ ((r : ℝ) = 1) (Classical.propDecidable _) (fun _ ↦ a) fun h1 ↦
    @dite _ ((r : ℝ) = 0) (Classical.propDecidable _) (fun _ ↦ b) fun h0 ↦
      op ⟨1 - (r : ℝ), ⟨sub_pos.2 (lt_of_le_of_ne r.2.2 h1),
        sub_lt_self 1 (lt_of_le_of_ne r.2.1 (Ne.symm h0))⟩⟩ a b

/-- Definitional unfolding of `BarycentricAlgebra.convComb`. -/
theorem convComb_def (r : Set.Icc (0 : ℝ) 1) (a b : A) :
    convComb r a b = @dite _ ((r : ℝ) = 1) (Classical.propDecidable _) (fun _ ↦ a) fun h1 ↦
      @dite _ ((r : ℝ) = 0) (Classical.propDecidable _) (fun _ ↦ b) fun h0 ↦
        op ⟨1 - (r : ℝ), ⟨sub_pos.2 (lt_of_le_of_ne r.2.2 h1),
          sub_lt_self 1 (lt_of_le_of_ne r.2.1 (Ne.symm h0))⟩⟩ a b := by rfl

/-- Evaluation of `convComb` on an interior weight `r ∈ (0, 1)`. -/
theorem convComb_of_mem_Ioo {r : Set.Icc (0 : ℝ) 1} (h0 : 0 < (r : ℝ)) (h1 : (r : ℝ) < 1)
    (a b : A) : convComb r a b = op ⟨1 - (r : ℝ), ⟨sub_pos.2 h1, sub_lt_self 1 h0⟩⟩ a b := by
  classical
  rw [convComb_def]; split_ifs with h1' h0' <;>
    first | exact absurd h1' h1.ne | exact absurd h0' h0.ne' | rfl

@[simp, grind =] theorem convComb_one (a b : A) : convComb 1 a b = a := by
  rw [convComb_def]; exact dite_eq_left_iff.2 fun h ↦ absurd Set.Icc.coe_one h

@[simp, grind =] theorem convComb_zero (a b : A) : convComb 0 a b = b := by
  classical
  rw [convComb_def]; split_ifs with h1 h0 <;>
    first | exact absurd (Set.Icc.coe_zero.symm.trans h1) zero_ne_one |
            exact absurd Set.Icc.coe_zero h0 | rfl

@[simp, grind =] theorem convComb_self (r : Set.Icc (0 : ℝ) 1) (a : A) : convComb r a a = a := by
  classical
  rw [convComb_def]; split_ifs <;> simp

/-- Skew-commutativity of `convComb`: swapping arguments complements the weight. -/
theorem convComb_symm (r : Set.Icc (0 : ℝ) 1) (a b : A) :
    convComb r a b = convComb (unitInterval.symm r) b a := by
  by_cases h1 : (r : ℝ) = 1
  · have hr : r = 1 := Subtype.ext h1; subst hr; simp
  · by_cases h0 : (r : ℝ) = 0
    · have hr : r = 0 := Subtype.ext h0; subst hr; simp
    · rw [convComb_of_mem_Ioo (lt_of_le_of_ne r.2.1 (Ne.symm h0)) (lt_of_le_of_ne r.2.2 h1),
        convComb_of_mem_Ioo (by simp [unitInterval.coe_symm_eq, lt_of_le_of_ne r.2.2 h1])
          (by simp [unitInterval.coe_symm_eq, lt_of_le_of_ne r.2.1 (Ne.symm h0)]), op_symm]
      congr 1; apply Subtype.ext; simp [coe_compl, unitInterval.coe_symm_eq]

/-- Skew-associativity of `convComb` whenever `p * r < 1`. -/
theorem convComb_assoc (r p : Set.Icc (0 : ℝ) 1) (hpr : (p : ℝ) * (r : ℝ) < 1) (a b c : A) :
    convComb r (convComb p a b) c = convComb (p * r) a
      (convComb ⟨((r : ℝ) - (p : ℝ) * (r : ℝ)) / (1 - (p : ℝ) * (r : ℝ)),
        ⟨div_nonneg (by nlinarith [r.2.1, p.2.2]) (sub_pos.2 hpr).le,
         (div_le_one (sub_pos.2 hpr)).2 (by linarith [r.2.2])⟩⟩ b c) := by
  set q : Set.Icc (0 : ℝ) 1 := ⟨((r : ℝ) - (p : ℝ) * (r : ℝ)) / (1 - (p : ℝ) * (r : ℝ)),
    ⟨div_nonneg (by nlinarith [r.2.1, p.2.2]) (sub_pos.2 hpr).le,
     (div_le_one (sub_pos.2 hpr)).2 (by linarith [r.2.2])⟩⟩
  have hden : 0 < 1 - (p : ℝ) * (r : ℝ) := sub_pos.2 hpr
  by_cases hr1 : (r : ℝ) = 1
  · have hr : r = 1 := Subtype.ext hr1
    have hp1 : (p : ℝ) ≠ 1 := by rw [hr1, mul_one] at hpr; exact hpr.ne
    have hq : q = 1 := Subtype.ext (by simp [q, hr1, div_self (sub_ne_zero.2 (Ne.symm hp1))])
    rw [hr, convComb_one, mul_one, hq, convComb_one]
  · by_cases hr0 : (r : ℝ) = 0
    · have hr : r = 0 := Subtype.ext hr0; have hq : q = 0 := Subtype.ext (by simp [q, hr0])
      rw [hr, convComb_zero, mul_zero, hq, convComb_zero, convComb_zero]
    · by_cases hp1 : (p : ℝ) = 1
      · have hp : p = 1 := Subtype.ext hp1; have hq : q = 0 := Subtype.ext (by simp [q, hp1])
        rw [hp, convComb_one, one_mul, hq, convComb_zero]
      · by_cases hp0 : (p : ℝ) = 0
        · have hp : p = 0 := Subtype.ext hp0; have hq : q = r := Subtype.ext (by simp [q, hp0])
          rw [hp, convComb_zero, zero_mul, hq, convComb_zero]
        · have hr0' : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hr0)
          have hr1' : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 hr1
          have hp0' : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp0)
          have hp1' : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
          have hden2 : 1 - (p : ℝ) + (1 - (r : ℝ)) - (1 - (p : ℝ)) * (1 - (r : ℝ)) ≠ 0 := by
            nlinarith
          rw [convComb_of_mem_Ioo hr0' hr1', convComb_of_mem_Ioo hp0' hp1',
            convComb_of_mem_Ioo (mul_pos hp0' hr0') hpr,
            convComb_of_mem_Ioo (div_pos (by nlinarith) hden) ((div_lt_one hden).2 (by linarith)),
            op_assoc]
          congr 1
          · exact Subtype.ext (by simp only [coe_dualMul, Set.Icc.coe_mul]; ring)
          · congr 1; apply Subtype.ext; simp only [coe_divDualMul, q]
            rw [one_sub_div hden.ne', div_eq_div_iff hden2 hden.ne']; ring

/-- Entropic (medial) law for closed-interval convex combinations. -/
theorem convComb_entropic (r p : Set.Icc (0 : ℝ) 1) (a b c d : A) :
    convComb r (convComb p a b) (convComb p c d) =
      convComb p (convComb r a c) (convComb r b d) := by
  by_cases hr1 : (r : ℝ) = 1
  · have hr : r = 1 := Subtype.ext hr1; subst hr; simp
  · by_cases hr0 : (r : ℝ) = 0
    · have hr : r = 0 := Subtype.ext hr0; subst hr; simp
    · by_cases hp1 : (p : ℝ) = 1
      · have hp : p = 1 := Subtype.ext hp1; subst hp; simp
      · by_cases hp0 : (p : ℝ) = 0
        · have hp : p = 0 := Subtype.ext hp0; subst hp; simp
        · simp only [convComb_of_mem_Ioo (lt_of_le_of_ne r.2.1 (Ne.symm hr0))
            (lt_of_le_of_ne r.2.2 hr1), convComb_of_mem_Ioo (lt_of_le_of_ne p.2.1 (Ne.symm hp0))
            (lt_of_le_of_ne p.2.2 hp1)]
          exact op_op_entropic _ _ a b c d

@[simp] theorem convComb_ofModule (E : Type*) [AddCommMonoid E] [Module ℝ E]
    (r : Set.Icc (0 : ℝ) 1) (a b : E) :
    @convComb E (ofModule E) r a b = (r : ℝ) • a + (1 - (r : ℝ)) • b := by
  classical
  let _ := ofModule E; rw [convComb_def]
  split_ifs with h1 h0 <;> [simp [h1]; simp [h0]; (rw [ofModule_op]; simp only [sub_sub_cancel])]

@[simp, norm_cast, grind =] theorem convComb_unitInterval (r a b : Set.Icc (0 : ℝ) 1) :
    ((convComb r a b : Set.Icc (0 : ℝ) 1) : ℝ) = (r : ℝ) * (a : ℝ) + (1 - (r : ℝ)) * (b : ℝ) := by
  classical
  rw [convComb_def]; split_ifs with h1 h0 <;>
    [simp [h1]; simp [h0]; simp only [coe_op_unitInterval, sub_sub_cancel]]

@[simp, grind =] theorem convComb_pi_apply {ι : Type*} {B : ι → Type*}
    [∀ i, BarycentricAlgebra (B i)] (r : Set.Icc (0 : ℝ) 1) (f g : ∀ i, B i) (i : ι) :
    convComb r f g i = convComb r (f i) (g i) := by
  classical
  rw [convComb_def, convComb_def]; split_ifs <;> rfl
end ConvComb
end PaperLib.BarycentricAlgebra

namespace PaperLib.BarycentricHom
@[simp, grind =] theorem map_convComb {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
    (f : BarycentricHom A B) (r : Set.Icc (0 : ℝ) 1) (a b : A) :
    f (BarycentricAlgebra.convComb r a b) = BarycentricAlgebra.convComb r (f a) (f b) := by
  classical
  rw [BarycentricAlgebra.convComb_def, BarycentricAlgebra.convComb_def]
  split_ifs <;> [rfl; rfl; exact f.map_op _ a b]
end PaperLib.BarycentricHom

/-! ### 2. Pointed Barycentric Algebras, Morphisms, and Equivalences -/

namespace Order

/-- A **pointed barycentric algebra** is a barycentric algebra with a distinguished
basepoint `⊥`. -/
class PointedBarycentricAlgebra (A : Type u) extends BarycentricAlgebra A, Bot A

namespace PointedBarycentricAlgebra
variable {A : Type*} [PointedBarycentricAlgebra A]

/-- Unit-interval scalar multiplication `smulUnit r a = convComb r a ⊥`. -/
noncomputable def smulUnit (r : Set.Icc (0 : ℝ) 1) (a : A) : A :=
  BarycentricAlgebra.convComb r a ⊥

theorem smulUnit_def (r : Set.Icc (0 : ℝ) 1) (a : A) :
    smulUnit r a = BarycentricAlgebra.convComb r a ⊥ := by rfl

@[simp, grind =] theorem smulUnit_zero (a : A) : smulUnit 0 a = ⊥ :=
  BarycentricAlgebra.convComb_zero a ⊥

@[simp, grind =] theorem smulUnit_one (a : A) : smulUnit 1 a = a :=
  BarycentricAlgebra.convComb_one a ⊥

@[simp, grind =] theorem smulUnit_bot (r : Set.Icc (0 : ℝ) 1) : smulUnit r (⊥ : A) = ⊥ :=
  BarycentricAlgebra.convComb_self r ⊥

@[simp, grind =] theorem smulUnit_smulUnit (r p : Set.Icc (0 : ℝ) 1) (a : A) :
    smulUnit r (smulUnit p a) = smulUnit (r * p) a := by
  by_cases hpr : (p : ℝ) * (r : ℝ) < 1
  · rw [smulUnit_def, smulUnit_def, BarycentricAlgebra.convComb_assoc r p hpr a ⊥ ⊥,
      BarycentricAlgebra.convComb_self, mul_comm p r, smulUnit_def]
  · have hp1 : p = 1 :=
      Subtype.ext (by simp only [Set.Icc.coe_one]; nlinarith [p.2.1, p.2.2, r.2.1, r.2.2])
    have hr1 : r = 1 :=
      Subtype.ext (by simp only [Set.Icc.coe_one]; nlinarith [p.2.1, p.2.2, r.2.1, r.2.2])
    subst hp1 hr1; simp

theorem smulUnit_convComb (r p : Set.Icc (0 : ℝ) 1) (a b : A) :
    smulUnit r (BarycentricAlgebra.convComb p a b) =
      BarycentricAlgebra.convComb p (smulUnit r a) (smulUnit r b) := by
  rw [smulUnit_def, ← BarycentricAlgebra.convComb_self p (⊥ : A),
    BarycentricAlgebra.convComb_entropic]; rfl
end PointedBarycentricAlgebra

/-- A bundled **homomorphism of pointed barycentric algebras** preserves `op` and `⊥`. -/
structure PointedBarycentricHom (A B : Type*)
    [PointedBarycentricAlgebra A] [PointedBarycentricAlgebra B] extends BarycentricHom A B where
  /-- Preservation of the basepoint `⊥`. -/
  map_bot' : toFun ⊥ = ⊥
/-- Underlying `BarycentricHom` of a `PointedBarycentricHom`. -/
add_decl_doc PointedBarycentricHom.toBarycentricHom

namespace PointedBarycentricHom
variable {A B C D : Type*} [PointedBarycentricAlgebra A] [PointedBarycentricAlgebra B]
  [PointedBarycentricAlgebra C] [PointedBarycentricAlgebra D]
/-- `FunLike` instance for `PointedBarycentricHom`. -/
instance instFunLike : FunLike (PointedBarycentricHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ =>
    cases f; cases g; simp only [mk.injEq, BarycentricHom.mk.injEq]; exact h

@[ext] theorem ext {f g : PointedBarycentricHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_mk (f : BarycentricHom A B) (hb : f ⊥ = ⊥) (x : A) :
    PointedBarycentricHom.mk f hb x = f x := rfl

@[simp, grind =] theorem map_bot (f : PointedBarycentricHom A B) : f ⊥ = ⊥ := f.map_bot'

@[simp, grind =] theorem map_op (f : PointedBarycentricHom A B) (p : Set.Ioo (0 : ℝ) 1) (x y : A) :
    f (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (f x) (f y) :=
  f.toBarycentricHom.map_op p x y

@[simp, grind =] theorem map_convComb (f : PointedBarycentricHom A B) (r : Set.Icc (0 : ℝ) 1)
    (x y : A) : f (BarycentricAlgebra.convComb r x y) = BarycentricAlgebra.convComb r (f x) (f y) :=
  f.toBarycentricHom.map_convComb r x y

@[simp, grind =] theorem map_smulUnit (f : PointedBarycentricHom A B) (r : Set.Icc (0 : ℝ) 1)
    (x : A) :
    f (PointedBarycentricAlgebra.smulUnit r x) = PointedBarycentricAlgebra.smulUnit r (f x) := by
  rw [PointedBarycentricAlgebra.smulUnit_def, map_convComb, map_bot,
    PointedBarycentricAlgebra.smulUnit_def]
section
variable (A)
/-- Identity morphism of a pointed barycentric algebra `A`. -/
def id : PointedBarycentricHom A A where
  toFun a := a; map_op' _ _ _ := rfl; map_bot' := rfl

theorem id_def : (id A : A → A) = _root_.id := by rfl
end
@[simp, grind =] theorem id_apply (a : A) : id A a = a := by rfl

/-- Composition of pointed barycentric homomorphisms. -/
def comp (g : PointedBarycentricHom B C) (f : PointedBarycentricHom A B) :
    PointedBarycentricHom A C where
  toFun x := g (f x); map_op' p x y := by rw [f.map_op, g.map_op]
  map_bot' := by rw [f.map_bot, g.map_bot]

theorem comp_def (g : PointedBarycentricHom B C) (f : PointedBarycentricHom A B) :
    (g.comp f : A → C) = g ∘ f := by rfl

@[simp, grind =] theorem comp_apply (g : PointedBarycentricHom B C) (f : PointedBarycentricHom A B)
    (x : A) : (g.comp f) x = g (f x) := by rfl

@[simp, grind =] theorem comp_id (f : PointedBarycentricHom A B) : f.comp (id A) = f :=
  ext fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : PointedBarycentricHom A B) : (id B).comp f = f :=
  ext fun _ ↦ rfl

theorem comp_assoc (h : PointedBarycentricHom C D) (g : PointedBarycentricHom B C)
    (f : PointedBarycentricHom A B) : (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl
end PointedBarycentricHom

/-- A bundled **isomorphism** of pointed barycentric algebras. -/
structure PointedBarycentricEquiv (A B : Type*)
    [PointedBarycentricAlgebra A] [PointedBarycentricAlgebra B]
    extends A ≃ B, PointedBarycentricHom A B
/-- Underlying bijection of a `PointedBarycentricEquiv`. -/
add_decl_doc PointedBarycentricEquiv.toEquiv
/-- Underlying `PointedBarycentricHom` of a `PointedBarycentricEquiv`. -/
add_decl_doc PointedBarycentricEquiv.toPointedBarycentricHom

namespace PointedBarycentricEquiv
variable {A B C : Type*} [PointedBarycentricAlgebra A] [PointedBarycentricAlgebra B]
  [PointedBarycentricAlgebra C]
/-- `EquivLike` instance for `PointedBarycentricEquiv`. -/
instance instEquivLike : EquivLike (PointedBarycentricEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[ext] theorem ext {e₁ e₂ : PointedBarycentricEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toEquiv (e : PointedBarycentricEquiv A B) (x : A) : e.toEquiv x = e x := rfl

@[simp] theorem coe_toPointedBarycentricHom (e : PointedBarycentricEquiv A B) (x : A) :
    e.toPointedBarycentricHom x = e x := rfl

@[simp, grind =] theorem map_bot (e : PointedBarycentricEquiv A B) : e ⊥ = ⊥ := e.map_bot'

@[simp, grind =] theorem map_op (e : PointedBarycentricEquiv A B) (p : Set.Ioo (0 : ℝ) 1)
    (x y : A) : e (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (e x) (e y) :=
  e.map_op' p x y

@[simp, grind =] theorem map_convComb (e : PointedBarycentricEquiv A B) (r : Set.Icc (0 : ℝ) 1)
    (x y : A) : e (BarycentricAlgebra.convComb r x y) = BarycentricAlgebra.convComb r (e x) (e y) :=
  e.toPointedBarycentricHom.map_convComb r x y

@[simp, grind =] theorem map_smulUnit (e : PointedBarycentricEquiv A B) (r : Set.Icc (0 : ℝ) 1)
    (x : A) :
    e (PointedBarycentricAlgebra.smulUnit r x) = PointedBarycentricAlgebra.smulUnit r (e x) :=
  e.toPointedBarycentricHom.map_smulUnit r x
section
variable (A)
/-- Reflexivity of pointed barycentric equivalence. -/
def refl : PointedBarycentricEquiv A A where
  toEquiv := Equiv.refl A; map_op' _ _ _ := rfl; map_bot' := rfl

theorem refl_def : (refl A).toEquiv = Equiv.refl A := by rfl
end
@[simp, grind =] theorem refl_apply (a : A) : refl A a = a := by rfl

/-- Inverse of a pointed barycentric equivalence. -/
@[expose] def symm (e : PointedBarycentricEquiv A B) : PointedBarycentricEquiv B A where
  toEquiv := e.toEquiv.symm
  map_op' p x y := e.toEquiv.injective <| by
    change e (e.toEquiv.symm (BarycentricAlgebra.op p x y)) =
      e (BarycentricAlgebra.op p (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [e.map_op]
    exact (e.right_inv _).trans (congrArg₂ _ (e.right_inv x).symm (e.right_inv y).symm)
  map_bot' := e.toEquiv.injective <| by
    change e (e.toEquiv.symm ⊥) = e ⊥; rw [e.map_bot]; exact e.right_inv ⊥

theorem symm_def (e : PointedBarycentricEquiv A B) : e.symm.toEquiv = e.toEquiv.symm := by rfl

@[simp] theorem coe_toEquiv_symm (e : PointedBarycentricEquiv A B) (b : B) :
    e.toEquiv.symm b = e.symm b := rfl

theorem symm_apply (e : PointedBarycentricEquiv A B) (b : B) :
    e.symm b = e.toEquiv.symm b := rfl

@[simp, grind =] theorem symm_apply_apply (e : PointedBarycentricEquiv A B) (a : A) :
    e.symm (e a) = a := e.left_inv a

@[simp, grind =] theorem apply_symm_apply (e : PointedBarycentricEquiv A B) (b : B) :
    e (e.symm b) = b := e.right_inv b

/-- Composition of pointed barycentric equivalences. -/
def trans (e₁ : PointedBarycentricEquiv A B) (e₂ : PointedBarycentricEquiv B C) :
    PointedBarycentricEquiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_op' p x y := by
    change e₂ (e₁ (BarycentricAlgebra.op p x y)) =
      BarycentricAlgebra.op p (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_op, e₂.map_op]
  map_bot' := by change e₂ (e₁ ⊥) = ⊥; rw [e₁.map_bot, e₂.map_bot]

theorem trans_def (e₁ : PointedBarycentricEquiv A B) (e₂ : PointedBarycentricEquiv B C) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by rfl

@[simp, grind =] theorem trans_apply (e₁ : PointedBarycentricEquiv A B)
    (e₂ : PointedBarycentricEquiv B C) (a : A) : (e₁.trans e₂) a = e₂ (e₁ a) := by rfl
end PointedBarycentricEquiv

/-! ### 3. Kegelspitzen, Continuous Kegelspitzen, Morphisms, and Equivalences -/

/-- A **Kegelspitze** (Keimel–Plotkin 2017) is a directed-complete partial order equipped with a
pointed barycentric algebra structure such that unit-interval scalar multiplication and binary
convex combinations are Scott-continuous. -/
class Kegelspitze (K : Type u) extends PartialOrder K, IsDirectedComplete K,
    PointedBarycentricAlgebra K where
  /-- Scalar multiplication `(r, a) ↦ r · a` is jointly Scott-continuous. -/
  scottContinuous_smulUnit :
    ScottContinuous (fun p : Set.Icc (0 : ℝ) 1 × K ↦ PointedBarycentricAlgebra.smulUnit p.1 p.2)
  /-- For every weight `r ∈ [0, 1]`, `(a, b) ↦ convComb r a b` is jointly Scott-continuous. -/
  scottContinuous_convComb (r : Set.Icc (0 : ℝ) 1) :
    ScottContinuous (fun p : K × K ↦ BarycentricAlgebra.convComb r p.1 p.2)

/-- A **continuous Kegelspitze** is a Kegelspitze whose underlying dcpo is a continuous domain. -/
class ContinuousKegelspitze (K : Type u) extends Kegelspitze K, IsContinuousPreorder K

namespace Kegelspitze
variable {K : Type*} [Kegelspitze K]
theorem smulUnit_mono_left {r₁ r₂ : Set.Icc (0 : ℝ) 1} (hr : r₁ ≤ r₂) (a : K) :
    PointedBarycentricAlgebra.smulUnit r₁ a ≤ PointedBarycentricAlgebra.smulUnit r₂ a :=
  Kegelspitze.scottContinuous_smulUnit.monotone (show (r₁, a) ≤ (r₂, a) from ⟨hr, le_rfl⟩)

theorem smulUnit_mono_right (r : Set.Icc (0 : ℝ) 1) {a₁ a₂ : K} (ha : a₁ ≤ a₂) :
    PointedBarycentricAlgebra.smulUnit r a₁ ≤ PointedBarycentricAlgebra.smulUnit r a₂ :=
  Kegelspitze.scottContinuous_smulUnit.monotone (show (r, a₁) ≤ (r, a₂) from ⟨le_rfl, ha⟩)

theorem convComb_mono (r : Set.Icc (0 : ℝ) 1) {a₁ a₂ b₁ b₂ : K} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    BarycentricAlgebra.convComb r a₁ b₁ ≤ BarycentricAlgebra.convComb r a₂ b₂ :=
  (Kegelspitze.scottContinuous_convComb r).monotone (show (a₁, b₁) ≤ (a₂, b₂) from ⟨ha, hb⟩)

/-- In every Kegelspitze, the basepoint `⊥` is the least element. -/
theorem bot_le (a : K) : (⊥ : K) ≤ a := by
  calc (⊥ : K) = PointedBarycentricAlgebra.smulUnit 0 a :=
        (PointedBarycentricAlgebra.smulUnit_zero a).symm
    _ ≤ PointedBarycentricAlgebra.smulUnit 1 a :=
        smulUnit_mono_left (show (0 : Set.Icc (0 : ℝ) 1) ≤ 1 from zero_le_one) a
    _ = a := PointedBarycentricAlgebra.smulUnit_one a
end Kegelspitze

/-- A bundled **morphism of Kegelspitzen** (Scott-continuous linear map). -/
structure KegelspitzeHom (K L : Type*) [Kegelspitze K] [Kegelspitze L]
    extends PointedBarycentricHom K L where
  /-- Scott-continuity of the underlying function. -/
  scottContinuous' : ScottContinuous toFun
/-- Underlying `PointedBarycentricHom` of a `KegelspitzeHom`. -/
add_decl_doc KegelspitzeHom.toPointedBarycentricHom

namespace KegelspitzeHom
variable {K L M N : Type*} [Kegelspitze K] [Kegelspitze L] [Kegelspitze M] [Kegelspitze N]
/-- `FunLike` instance for `KegelspitzeHom`. -/
instance instFunLike : FunLike (KegelspitzeHom K L) K L where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ =>
    cases f with | mk f _ => cases g with | mk g _ =>
    cases f; cases g
    simp only [mk.injEq, PointedBarycentricHom.mk.injEq, BarycentricHom.mk.injEq]; exact h

@[ext] theorem ext {f g : KegelspitzeHom K L} (h : ∀ x : K, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem coe_mk (f : PointedBarycentricHom K L) (hf : ScottContinuous f) (x : K) :
    KegelspitzeHom.mk f hf x = f x := rfl

theorem scottContinuous (f : KegelspitzeHom K L) : ScottContinuous f := f.scottContinuous'

theorem monotone (f : KegelspitzeHom K L) : Monotone f := f.scottContinuous'.monotone

@[simp, grind =] theorem map_bot (f : KegelspitzeHom K L) : f ⊥ = ⊥ :=
  f.toPointedBarycentricHom.map_bot

@[simp, grind =] theorem map_op (f : KegelspitzeHom K L) (p : Set.Ioo (0 : ℝ) 1) (x y : K) :
    f (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (f x) (f y) :=
  f.toPointedBarycentricHom.map_op p x y

@[simp, grind =] theorem map_convComb (f : KegelspitzeHom K L) (r : Set.Icc (0 : ℝ) 1) (x y : K) :
    f (BarycentricAlgebra.convComb r x y) = BarycentricAlgebra.convComb r (f x) (f y) :=
  f.toPointedBarycentricHom.map_convComb r x y

@[simp, grind =] theorem map_smulUnit (f : KegelspitzeHom K L) (r : Set.Icc (0 : ℝ) 1) (x : K) :
    f (PointedBarycentricAlgebra.smulUnit r x) = PointedBarycentricAlgebra.smulUnit r (f x) :=
  f.toPointedBarycentricHom.map_smulUnit r x

/-- Forget the barycentric structure to view a `KegelspitzeHom` as a `ScottContinuousHom`. -/
def toScottContinuousHom (f : KegelspitzeHom K L) : ScottContinuousHom K L where
  toFun := f; scottContinuous' := f.scottContinuous'

theorem toScottContinuousHom_def (f : KegelspitzeHom K L) :
    f.toScottContinuousHom = ⟨f, f.scottContinuous'⟩ := by rfl

@[simp, grind =] theorem toScottContinuousHom_apply (f : KegelspitzeHom K L) (x : K) :
    f.toScottContinuousHom x = f x := by rfl
section
variable (K)
/-- Identity morphism of a Kegelspitze `K`. -/
def id : KegelspitzeHom K K where
  toFun x := x; map_op' _ _ _ := rfl; map_bot' := rfl; scottContinuous' := ScottContinuous.id

theorem id_def : (id K : K → K) = _root_.id := by rfl
end
@[simp, grind =] theorem id_apply (x : K) : id K x = x := by rfl

/-- Composition of Kegelspitze morphisms. -/
def comp (g : KegelspitzeHom L M) (f : KegelspitzeHom K L) : KegelspitzeHom K M where
  toFun x := g (f x); map_op' p x y := by rw [f.map_op, g.map_op]
  map_bot' := by rw [f.map_bot, g.map_bot]
  scottContinuous' := f.scottContinuous'.comp g.scottContinuous'

theorem comp_def (g : KegelspitzeHom L M) (f : KegelspitzeHom K L) :
    (g.comp f : K → M) = g ∘ f := by rfl

@[simp, grind =] theorem comp_apply (g : KegelspitzeHom L M) (f : KegelspitzeHom K L) (x : K) :
    (g.comp f) x = g (f x) := by rfl

@[simp, grind =] theorem comp_id (f : KegelspitzeHom K L) : f.comp (id K) = f := ext fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : KegelspitzeHom K L) : (id L).comp f = f := ext fun _ ↦ rfl

theorem comp_assoc (h : KegelspitzeHom M N) (g : KegelspitzeHom L M) (f : KegelspitzeHom K L) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl
end KegelspitzeHom

/-- A bundled **isomorphism** of Kegelspitzen. -/
structure KegelspitzeEquiv (K L : Type*) [Kegelspitze K] [Kegelspitze L]
    extends K ≃ L, KegelspitzeHom K L where
  /-- Scott-continuity of the inverse map. -/
  scottContinuous_invFun' : ScottContinuous invFun
/-- Underlying bijection of a `KegelspitzeEquiv`. -/
add_decl_doc KegelspitzeEquiv.toEquiv
/-- Underlying `KegelspitzeHom` of a `KegelspitzeEquiv`. -/
add_decl_doc KegelspitzeEquiv.toKegelspitzeHom

namespace KegelspitzeEquiv
variable {K L M : Type*} [Kegelspitze K] [Kegelspitze L] [Kegelspitze M]
/-- `EquivLike` instance for `KegelspitzeEquiv`. -/
instance instEquivLike : EquivLike (KegelspitzeEquiv K L) K L where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[ext] theorem ext {e₁ e₂ : KegelspitzeEquiv K L} (h : ∀ x : K, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toEquiv (e : KegelspitzeEquiv K L) (x : K) : e.toEquiv x = e x := rfl

@[simp] theorem coe_toKegelspitzeHom (e : KegelspitzeEquiv K L) (x : K) :
    e.toKegelspitzeHom x = e x := rfl

theorem scottContinuous (e : KegelspitzeEquiv K L) : ScottContinuous e := e.scottContinuous'

theorem scottContinuous_invFun (e : KegelspitzeEquiv K L) : ScottContinuous e.invFun :=
  e.scottContinuous_invFun'

@[simp, grind =] theorem map_bot (e : KegelspitzeEquiv K L) : e ⊥ = ⊥ := e.map_bot'

@[simp, grind =] theorem map_op (e : KegelspitzeEquiv K L) (p : Set.Ioo (0 : ℝ) 1) (x y : K) :
    e (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (e x) (e y) := e.map_op' p x y

@[simp, grind =] theorem map_convComb (e : KegelspitzeEquiv K L) (r : Set.Icc (0 : ℝ) 1)
    (x y : K) : e (BarycentricAlgebra.convComb r x y) = BarycentricAlgebra.convComb r (e x) (e y) :=
  e.toKegelspitzeHom.map_convComb r x y

@[simp, grind =] theorem map_smulUnit (e : KegelspitzeEquiv K L) (r : Set.Icc (0 : ℝ) 1) (x : K) :
    e (PointedBarycentricAlgebra.smulUnit r x) = PointedBarycentricAlgebra.smulUnit r (e x) :=
  e.toKegelspitzeHom.map_smulUnit r x
section
variable (K)
/-- Reflexivity of Kegelspitze equivalence. -/
def refl : KegelspitzeEquiv K K where
  toEquiv := Equiv.refl K; map_op' _ _ _ := rfl; map_bot' := rfl
  scottContinuous' := ScottContinuous.id; scottContinuous_invFun' := ScottContinuous.id

theorem refl_def : (refl K).toEquiv = Equiv.refl K := by rfl
end
@[simp, grind =] theorem refl_apply (x : K) : refl K x = x := by rfl

/-- Inverse of a Kegelspitze equivalence. -/
@[expose] def symm (e : KegelspitzeEquiv K L) : KegelspitzeEquiv L K where
  toEquiv := e.toEquiv.symm
  map_op' p x y := e.toEquiv.injective <| by
    change e (e.toEquiv.symm (BarycentricAlgebra.op p x y)) =
      e (BarycentricAlgebra.op p (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [e.map_op]
    exact (e.right_inv _).trans (congrArg₂ _ (e.right_inv x).symm (e.right_inv y).symm)
  map_bot' := e.toEquiv.injective <| by
    change e (e.toEquiv.symm ⊥) = e ⊥; rw [e.map_bot]; exact e.right_inv ⊥
  scottContinuous' := e.scottContinuous_invFun'; scottContinuous_invFun' := e.scottContinuous'

theorem symm_def (e : KegelspitzeEquiv K L) : e.symm.toEquiv = e.toEquiv.symm := by rfl

@[simp] theorem coe_toEquiv_symm (e : KegelspitzeEquiv K L) (y : L) :
    e.toEquiv.symm y = e.symm y := rfl

theorem symm_apply (e : KegelspitzeEquiv K L) (y : L) :
    e.symm y = e.toEquiv.symm y := rfl

@[simp, grind =] theorem symm_apply_apply (e : KegelspitzeEquiv K L) (x : K) :
    e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : KegelspitzeEquiv K L) (y : L) :
    e (e.symm y) = y := e.right_inv y

/-- Composition of Kegelspitze equivalences. -/
def trans (e₁ : KegelspitzeEquiv K L) (e₂ : KegelspitzeEquiv L M) : KegelspitzeEquiv K M where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_op' p x y := by
    change e₂ (e₁ (BarycentricAlgebra.op p x y)) =
      BarycentricAlgebra.op p (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_op, e₂.map_op]
  map_bot' := by change e₂ (e₁ ⊥) = ⊥; rw [e₁.map_bot, e₂.map_bot]
  scottContinuous' := e₁.scottContinuous'.comp e₂.scottContinuous'
  scottContinuous_invFun' := e₂.scottContinuous_invFun'.comp e₁.scottContinuous_invFun'

theorem trans_def (e₁ : KegelspitzeEquiv K L) (e₂ : KegelspitzeEquiv L M) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by rfl

@[simp, grind =] theorem trans_apply (e₁ : KegelspitzeEquiv K L) (e₂ : KegelspitzeEquiv L M)
    (x : K) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Forget the barycentric structure to obtain an order isomorphism `K ≃o L`. -/
def toOrderIso (e : KegelspitzeEquiv K L) : K ≃o L where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} :=
    ⟨fun h ↦ by simpa [e.left_inv a, e.left_inv b] using e.scottContinuous_invFun'.monotone h,
     fun h ↦ e.scottContinuous'.monotone h⟩

theorem toOrderIso_def (e : KegelspitzeEquiv K L) : e.toOrderIso.toEquiv = e.toEquiv := by rfl

@[simp, grind =] theorem toOrderIso_apply (e : KegelspitzeEquiv K L) (x : K) :
    e.toOrderIso x = e x := by rfl
end KegelspitzeEquiv

/-! ### 4. Concrete Instances: Unit Interval, Indexed Products, and Scott-Continuous Maps -/

private lemma isLUB_prod_fst {P Q : Type*} [Preorder P] [Preorder Q]
    {D : Set (P × Q)} {u : P} {v : Q} (h : IsLUB D (u, v)) : IsLUB (Prod.fst '' D) u :=
  ⟨fun _ ⟨_, hp, hpe⟩ ↦ hpe ▸ (h.1 hp).1, fun b hb ↦ (h.2 (show (b, v) ∈ upperBounds D from
    fun p hp ↦ ⟨hb ⟨p, hp, rfl⟩, (h.1 hp).2⟩)).1⟩

private lemma isLUB_prod_snd {P Q : Type*} [Preorder P] [Preorder Q]
    {D : Set (P × Q)} {u : P} {v : Q} (h : IsLUB D (u, v)) : IsLUB (Prod.snd '' D) v :=
  ⟨fun _ ⟨_, hp, hpe⟩ ↦ hpe ▸ (h.1 hp).2, fun b hb ↦ (h.2 (show (u, b) ∈ upperBounds D from
    fun p hp ↦ ⟨(h.1 hp).1, hb ⟨p, hp, rfl⟩⟩)).2⟩

/-- Pointwise Scott-continuity criterion for operations factoring through coordinatewise maps. -/
theorem scottContinuous_of_eval {A B C ι : Type*} [Preorder A] [Preorder B] [Preorder C]
    {A' B' C' : ι → Type*} [∀ i, Preorder (A' i)] [∀ i, Preorder (B' i)] [∀ i, Preorder (C' i)]
    (evA : A → ∀ i, A' i) (evB : B → ∀ i, B' i) (evC : C → ∀ i, C' i)
    (op : A → B → C) (op' : ∀ i, A' i → B' i → C' i)
    (h_op : ∀ a b i, evC (op a b) i = op' i (evA a i) (evB b i))
    (h_sc : ∀ i, ScottContinuous (fun p : A' i × B' i ↦ op' i p.1 p.2))
    (hA_mono : ∀ i, Monotone (fun a ↦ evA a i)) (hB_mono : ∀ i, Monotone (fun b ↦ evB b i))
    (hA_lub : ∀ {S : Set A} {u : A}, S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S u →
      ∀ i, IsLUB ((fun a ↦ evA a i) '' S) (evA u i))
    (hB_lub : ∀ {S : Set B} {v : B}, S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S v →
      ∀ i, IsLUB ((fun b ↦ evB b i) '' S) (evB v i))
    (hC_lub : ∀ {S : Set C} {w : C},
      (∀ i, IsLUB ((fun c ↦ evC c i) '' S) (evC w i)) → IsLUB S w) :
    ScottContinuous (fun p : A × B ↦ op p.1 p.2) := by
  intro D hne hdir ⟨u, v⟩ hD; refine hC_lub fun i ↦ ?_
  let π : A × B → A' i × B' i := fun p ↦ (evA p.1 i, evB p.2 i)
  have hπ : IsLUB (π '' D) (evA u i, evB v i) :=
    ⟨fun _ ⟨_, hp, hpe⟩ ↦ hpe ▸ ⟨hA_mono i (hD.1 hp).1, hB_mono i (hD.1 hp).2⟩, fun ⟨_, _⟩ hb ↦
      ⟨(hA_lub (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.1))
          (isLUB_prod_fst hD) i).2 (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact (hb ⟨p, hp, rfl⟩).1),
       (hB_lub (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.2))
          (isLUB_prod_snd hD) i).2 (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact (hb ⟨p, hp, rfl⟩).2)⟩⟩
  have hres := h_sc i (hne.image π)
    (directedOn_image.mpr (hdir.mono fun _ _ h ↦ ⟨hA_mono i h.1, hB_mono i h.2⟩)) hπ
  have himg : (fun c ↦ evC c i) '' ((fun p : A × B ↦ op p.1 p.2) '' D) =
      (fun q : A' i × B' i ↦ op' i q.1 q.2) '' (π '' D) := by simp only [Set.image_image, h_op]; rfl
  rw [himg, h_op]; exact hres

/-- Canonical pointed barycentric algebra structure on `Set.Icc (0 : ℝ) 1` with basepoint `0`. -/
instance instPointedBarycentricAlgebraUnitInterval :
    PointedBarycentricAlgebra (Set.Icc (0 : ℝ) 1) where

@[simp, norm_cast, grind =]
theorem PointedBarycentricAlgebra.coe_smulUnit_unitInterval (r a : Set.Icc (0 : ℝ) 1) :
    ((PointedBarycentricAlgebra.smulUnit r a : Set.Icc (0 : ℝ) 1) : ℝ) = (r : ℝ) * (a : ℝ) := by
  rw [PointedBarycentricAlgebra.smulUnit_def, BarycentricAlgebra.convComb_unitInterval]
  change (r : ℝ) * (a : ℝ) + (1 - (r : ℝ)) * (0 : ℝ) = (r : ℝ) * (a : ℝ); ring

private lemma exists_gt_sub_of_isLUB_unitInterval {S : Set (Set.Icc (0 : ℝ) 1)}
    (hne : S.Nonempty) {u : Set.Icc (0 : ℝ) 1} (hu : IsLUB S u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ S, (u : ℝ) - δ < (s : ℝ) := by
  by_contra h; push Not at h; rcases hne with ⟨s₀, hs₀⟩
  let m : Set.Icc (0 : ℝ) 1 :=
    ⟨max 0 ((u : ℝ) - δ), ⟨le_max_left _ _, max_le zero_le_one (by linarith [u.2.2])⟩⟩
  have hle : (u : ℝ) ≤ (m : ℝ) := Subtype.coe_le_coe.2
    (hu.2 fun s hs ↦ Subtype.coe_le_coe.1 (le_trans (h s hs) (le_max_right _ _)))
  change (u : ℝ) ≤ max 0 ((u : ℝ) - δ) at hle
  rcases max_cases (0 : ℝ) ((u : ℝ) - δ) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax] at hle; linarith [h s₀ hs₀, s₀.2.1, u.2.1]
  · rw [hmax] at hle; linarith

private lemma exists_dir_pair_gt_sub
    {D : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) {u v : Set.Icc (0 : ℝ) 1} (hDlub : IsLUB D (u, v))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ p ∈ D, (u : ℝ) - δ < (p.1 : ℝ) ∧ (v : ℝ) - δ < (p.2 : ℝ) := by
  obtain ⟨_, ⟨p₁, hp₁, rfl⟩, h₁⟩ :=
    exists_gt_sub_of_isLUB_unitInterval (hne.image _) (isLUB_prod_fst hDlub) hδ
  obtain ⟨_, ⟨p₂, hp₂, rfl⟩, h₂⟩ :=
    exists_gt_sub_of_isLUB_unitInterval (hne.image _) (isLUB_prod_snd hDlub) hδ
  obtain ⟨p, hpD, hp₁p, hp₂p⟩ := hdir p₁ hp₁ p₂ hp₂
  exact ⟨p, hpD, lt_of_lt_of_le h₁ (Subtype.coe_le_coe.2 hp₁p.1),
    lt_of_lt_of_le h₂ (Subtype.coe_le_coe.2 hp₂p.2)⟩

/-- The closed unit interval `Set.Icc (0 : ℝ) 1` is a continuous Kegelspitze. -/
instance instContinuousKegelspitzeUnitInterval : ContinuousKegelspitze (Set.Icc (0 : ℝ) 1) where
  scottContinuous_smulUnit := fun D hne hdir ⟨u, v⟩ hDlub ↦ by
    refine ⟨fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸ Subtype.coe_le_coe.1 ?_, fun b hb ↦ Subtype.coe_le_coe.1 ?_⟩
    · simp only [PointedBarycentricAlgebra.coe_smulUnit_unitInterval]
      exact mul_le_mul (Subtype.coe_le_coe.2 (hDlub.1 hp).1)
        (Subtype.coe_le_coe.2 (hDlub.1 hp).2) p.2.2.1 u.2.1
    · dsimp only; rw [PointedBarycentricAlgebra.coe_smulUnit_unitInterval]
      by_contra hlt; push Not at hlt
      let δ : ℝ := ((u : ℝ) * (v : ℝ) - (b : ℝ)) / 2
      obtain ⟨p, hpD, hp1, hp2⟩ := exists_dir_pair_gt_sub hne hdir hDlub δ (by dsimp [δ]; linarith)
      have hpu : (p.1 : ℝ) ≤ (u : ℝ) := Subtype.coe_le_coe.2 (hDlub.1 hpD).1
      have hpv : (p.2 : ℝ) ≤ (v : ℝ) := Subtype.coe_le_coe.2 (hDlub.1 hpD).2
      have hpb : (p.1 : ℝ) * (p.2 : ℝ) ≤ (b : ℝ) := by
        simpa [PointedBarycentricAlgebra.coe_smulUnit_unitInterval] using
          Subtype.coe_le_coe.2 (hb ⟨p, hpD, rfl⟩)
      have h1' : ((u : ℝ) - (p.1 : ℝ)) * (v : ℝ) < δ := by nlinarith [v.2.1, v.2.2]
      have h2' : (p.1 : ℝ) * ((v : ℝ) - (p.2 : ℝ)) < δ := by nlinarith [p.1.2.1, p.1.2.2]
      dsimp [δ] at h1' h2'; nlinarith
  scottContinuous_convComb r := fun D hne hdir ⟨u, v⟩ hDlub ↦ by
    refine ⟨fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸ Subtype.coe_le_coe.1 ?_, fun b hb ↦ Subtype.coe_le_coe.1 ?_⟩
    · simp only [BarycentricAlgebra.convComb_unitInterval]
      have h1 : (p.1 : ℝ) ≤ (u : ℝ) := Subtype.coe_le_coe.2 (hDlub.1 hp).1
      have h2 : (p.2 : ℝ) ≤ (v : ℝ) := Subtype.coe_le_coe.2 (hDlub.1 hp).2
      nlinarith [r.2.1, r.2.2]
    · dsimp only; rw [BarycentricAlgebra.convComb_unitInterval]
      by_contra hlt; push Not at hlt
      let δ : ℝ := (r : ℝ) * (u : ℝ) + (1 - (r : ℝ)) * (v : ℝ) - (b : ℝ)
      obtain ⟨p, hpD, hp1, hp2⟩ := exists_dir_pair_gt_sub hne hdir hDlub δ (by dsimp [δ]; linarith)
      have hpb : (r : ℝ) * (p.1 : ℝ) + (1 - (r : ℝ)) * (p.2 : ℝ) ≤ (b : ℝ) := by
        simpa [BarycentricAlgebra.convComb_unitInterval] using
          Subtype.coe_le_coe.2 (hb ⟨p, hpD, rfl⟩)
      by_cases hr0 : (r : ℝ) = 0
      · dsimp [δ] at hp2; rw [hr0] at hp2 hpb hlt; linarith
      · have h1' : (r : ℝ) * ((u : ℝ) - δ) < (r : ℝ) * (p.1 : ℝ) :=
          mul_lt_mul_of_pos_left hp1 (lt_of_le_of_ne r.2.1 (Ne.symm hr0))
        have h2' : (1 - (r : ℝ)) * ((v : ℝ) - δ) ≤ (1 - (r : ℝ)) * (p.2 : ℝ) :=
          mul_le_mul_of_nonneg_left hp2.le (sub_nonneg.2 r.2.2)
        dsimp [δ] at h1' h2'; linarith

/-- Coordinatewise pointed barycentric algebra structure on an indexed product `∀ i, A i`. -/
instance instPointedBarycentricAlgebraPi {ι : Type*} {A : ι → Type*}
    [∀ i, PointedBarycentricAlgebra (A i)] : PointedBarycentricAlgebra (∀ i, A i) where

@[simp, grind =] theorem PointedBarycentricAlgebra.smulUnit_pi_apply {ι : Type*} {A : ι → Type*}
    [∀ i, PointedBarycentricAlgebra (A i)] (r : Set.Icc (0 : ℝ) 1) (f : ∀ i, A i) (i : ι) :
    PointedBarycentricAlgebra.smulUnit r f i = PointedBarycentricAlgebra.smulUnit r (f i) :=
  BarycentricAlgebra.convComb_pi_apply r f ⊥ i

/-- Coordinatewise Kegelspitze structure on an indexed product `∀ i, K i`. -/
instance instKegelspitzePi {ι : Type*} {K : ι → Type*} [∀ i, Kegelspitze (K i)] :
    Kegelspitze (∀ i, K i) where
  scottContinuous_smulUnit := scottContinuous_of_eval (fun r _ ↦ r) (fun f i ↦ f i) (fun f i ↦ f i)
    PointedBarycentricAlgebra.smulUnit (fun _ ↦ PointedBarycentricAlgebra.smulUnit)
    PointedBarycentricAlgebra.smulUnit_pi_apply (fun _ ↦ Kegelspitze.scottContinuous_smulUnit)
    (fun _ ↦ monotone_id) (fun i _ _ h ↦ h i) (fun _ _ h _ ↦ by simpa using h)
    (fun _ _ h i ↦ isLUB_pi.1 h i) (fun h ↦ isLUB_pi.2 h)
  scottContinuous_convComb r := scottContinuous_of_eval (fun f i ↦ f i) (fun f i ↦ f i)
    (fun f i ↦ f i) (BarycentricAlgebra.convComb r) (fun _ ↦ BarycentricAlgebra.convComb r)
    (BarycentricAlgebra.convComb_pi_apply r) (fun _ ↦ Kegelspitze.scottContinuous_convComb r)
    (fun i _ _ h ↦ h i) (fun i _ _ h ↦ h i) (fun _ _ h i ↦ isLUB_pi.1 h i)
    (fun _ _ h i ↦ isLUB_pi.1 h i) (fun h ↦ isLUB_pi.2 h)

private lemma exists_scottContinuous_pointwise_lub {D K : Type*} [Preorder D] [Kegelspitze K]
    {S : Set (ScottContinuousHom D K)} (hne : S.Nonempty)
    (hdir : DirectedOn (fun f g : ScottContinuousHom D K ↦ ∀ x, f x ≤ g x) S) :
    ∃ u : ScottContinuousHom D K,
      ∀ x : D, IsLUB ((fun f : ScottContinuousHom D K ↦ f x) '' S) (u x) := by
  let ufun : D → K := fun x ↦ Order.directedSup ((fun f : ScottContinuousHom D K ↦ f x) '' S)
    (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h x))
  have hu : ∀ x : D, IsLUB ((fun f : ScottContinuousHom D K ↦ f x) '' S) (ufun x) :=
    fun x ↦ Order.isLUB_directedSup _ _
  refine ⟨⟨ufun, fun E hEne hEdir d hEd ↦ ⟨?_, ?_⟩⟩, hu⟩
  · rintro _ ⟨e, he, rfl⟩
    exact (hu e).2 (by rintro _ ⟨f, hf, rfl⟩
                       exact (f.monotone (hEd.1 he)).trans ((hu d).1 ⟨f, hf, rfl⟩))
  · exact fun b hb ↦ (hu d).2 (by
      rintro _ ⟨f, hf, rfl⟩
      exact (f.scottContinuous hEne hEdir hEd).2 (by
        rintro _ ⟨e, he, rfl⟩; exact ((hu e).1 ⟨f, hf, rfl⟩).trans (hb ⟨e, he, rfl⟩)))

/-- Pointwise Kegelspitze structure on `ScottContinuousHom D K`. -/
instance instKegelspitzeScottContinuousHom {D K : Type*} [Preorder D] [Kegelspitze K] :
    Kegelspitze (ScottContinuousHom D K) :=
  let instPO : PartialOrder (ScottContinuousHom D K) :=
    PartialOrder.lift (DFunLike.coe : ScottContinuousHom D K → D → K) DFunLike.coe_injective
  let instDC : IsDirectedComplete (ScottContinuousHom D K) :=
    ⟨fun S hne hdir ↦ by
      obtain ⟨u, hu⟩ := exists_scottContinuous_pointwise_lub hne hdir
      exact ⟨u, ⟨fun f hf x ↦ (hu x).1 ⟨f, hf, rfl⟩,
        fun b hb x ↦ (hu x).2 (by rintro _ ⟨f, hf, rfl⟩; exact hb hf x)⟩⟩⟩
  let instBA : BarycentricAlgebra (ScottContinuousHom D K) :=
    { op := fun p f g ↦ ⟨fun x ↦ BarycentricAlgebra.op p (f x) (g x), by
        let r : Set.Icc (0 : ℝ) 1 := ⟨1 - (p : ℝ), ⟨sub_nonneg.2 p.2.2.le, sub_le_self 1 p.2.1.le⟩⟩
        have hfun : (fun x : D ↦ BarycentricAlgebra.op p (f x) (g x)) =
            (fun q : K × K ↦ BarycentricAlgebra.convComb r q.1 q.2) ∘ (fun x : D ↦ (f x, g x)) := by
          funext x; change BarycentricAlgebra.op p (f x) (g x) = BarycentricAlgebra.convComb r _ _
          rw [BarycentricAlgebra.convComb_of_mem_Ioo (sub_pos.2 p.2.2) (sub_lt_self 1 p.2.1)]
          congr 1; exact Subtype.ext (by simp [r])
        rw [hfun]
        exact (ScottContinuous.prodMk f.scottContinuous g.scottContinuous).comp
          (Kegelspitze.scottContinuous_convComb r)⟩
      op_self := fun p f ↦ DFunLike.ext _ _ fun x ↦ BarycentricAlgebra.op_self p (f x)
      op_symm := fun p f g ↦ DFunLike.ext _ _ fun x ↦ BarycentricAlgebra.op_symm p (f x) (g x)
      op_assoc := fun p r f g h ↦
        DFunLike.ext _ _ fun x ↦ BarycentricAlgebra.op_assoc p r (f x) (g x) (h x) }
  let instBot : Bot (ScottContinuousHom D K) :=
    ⟨⟨fun _ ↦ (⊥ : K), fun _ hne _ _ _ ↦ by
      rw [Set.Nonempty.image_const hne (⊥ : K)]; exact isLUB_singleton⟩⟩
  let instPBA : PointedBarycentricAlgebra (ScottContinuousHom D K) := {}
  have hconv : ∀ (r : Set.Icc (0 : ℝ) 1) (f g : ScottContinuousHom D K) (x : D),
      BarycentricAlgebra.convComb r f g x = BarycentricAlgebra.convComb r (f x) (g x) := by
    classical
    intro r f g x; rw [BarycentricAlgebra.convComb_def, BarycentricAlgebra.convComb_def]
    split_ifs <;> rfl
  have hpw : ∀ {S : Set (ScottContinuousHom D K)} {u : ScottContinuousHom D K},
      S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S u →
      ∀ x : D, IsLUB ((fun f : ScottContinuousHom D K ↦ f x) '' S) (u x) := by
    intro S u hne hdir hS x; obtain ⟨u₀, hu₀⟩ := exists_scottContinuous_pointwise_lub hne hdir
    exact (hS.unique ⟨fun f hf y ↦ (hu₀ y).1 ⟨f, hf, rfl⟩,
      fun b hb y ↦ (hu₀ y).2 (by rintro _ ⟨f, hf, rfl⟩; exact hb hf y)⟩) ▸ hu₀ x
  have hof : ∀ {S : Set (ScottContinuousHom D K)} {w : ScottContinuousHom D K},
      (∀ x : D, IsLUB ((fun f : ScottContinuousHom D K ↦ f x) '' S) (w x)) → IsLUB S w :=
    fun h ↦ ⟨fun f hf x ↦ (h x).1 ⟨f, hf, rfl⟩,
      fun b hb x ↦ (h x).2 (by rintro _ ⟨f, hf, rfl⟩; exact hb hf x)⟩
  { toPartialOrder := instPO, toIsDirectedComplete := instDC, toPointedBarycentricAlgebra := instPBA
    scottContinuous_smulUnit := scottContinuous_of_eval (fun r _ ↦ r) (fun f x ↦ f x)
      (fun f x ↦ f x) PointedBarycentricAlgebra.smulUnit
      (fun _ ↦ PointedBarycentricAlgebra.smulUnit)
      (fun r f x ↦ by
        rw [PointedBarycentricAlgebra.smulUnit_def, PointedBarycentricAlgebra.smulUnit_def]
        exact hconv r f ⊥ x)
      (fun _ ↦ Kegelspitze.scottContinuous_smulUnit) (fun _ ↦ monotone_id)
      (fun x _ _ h ↦ h x) (fun _ _ h _ ↦ by simpa using h) hpw hof
    scottContinuous_convComb := fun r ↦ scottContinuous_of_eval (fun f x ↦ f x) (fun f x ↦ f x)
      (fun f x ↦ f x) (BarycentricAlgebra.convComb r) (fun _ ↦ BarycentricAlgebra.convComb r)
      (hconv r) (fun _ ↦ Kegelspitze.scottContinuous_convComb r) (fun x _ _ h ↦ h x)
      (fun x _ _ h ↦ h x) hpw hpw hof }

theorem scottContinuousHom_le_iff {D K : Type*} [Preorder D] [Kegelspitze K]
    {f g : ScottContinuousHom D K} : f ≤ g ↔ ∀ x : D, f x ≤ g x := by rfl

@[simp, grind =] theorem scottContinuousHom_bot_apply {D K : Type*} [Preorder D] [Kegelspitze K]
    (x : D) : (⊥ : ScottContinuousHom D K) x = ⊥ := rfl

@[simp, grind =]
theorem scottContinuousHom_convComb_apply {D K : Type*} [Preorder D] [Kegelspitze K]
    (r : Set.Icc (0 : ℝ) 1) (f g : ScottContinuousHom D K) (x : D) :
    BarycentricAlgebra.convComb r f g x = BarycentricAlgebra.convComb r (f x) (g x) := by
  classical
  rw [BarycentricAlgebra.convComb_def, BarycentricAlgebra.convComb_def]; split_ifs <;> rfl

@[simp, grind =]
theorem scottContinuousHom_smulUnit_apply {D K : Type*} [Preorder D] [Kegelspitze K]
    (r : Set.Icc (0 : ℝ) 1) (f : ScottContinuousHom D K) (x : D) :
    PointedBarycentricAlgebra.smulUnit r f x = PointedBarycentricAlgebra.smulUnit r (f x) := by
  rw [PointedBarycentricAlgebra.smulUnit_def, PointedBarycentricAlgebra.smulUnit_def,
    scottContinuousHom_convComb_apply, scottContinuousHom_bot_apply]

/-! ### 5. Concrete Categories `KegelspitzeCat` and `ContinuousKegelspitzeCat` -/

open CategoryTheory

/-- The concrete category of Kegelspitzen and Scott-continuous linear maps. -/
structure KegelspitzeCat : Type (u + 1) where
  /-- Bundle a type carrying `[Kegelspitze]` as an object of `Order.KegelspitzeCat`. -/
  of ::
  /-- The underlying Kegelspitze. -/
  carrier : Type u
  [str : Kegelspitze carrier]
attribute [instance] KegelspitzeCat.str

namespace KegelspitzeCat
instance instCoeSort : CoeSort KegelspitzeCat.{u} (Type u) := ⟨KegelspitzeCat.carrier⟩

@[simp] theorem coe_of (K : Type u) [Kegelspitze K] :
    ((of K : KegelspitzeCat.{u}) : Type u) = K := rfl

instance instInhabited : Inhabited KegelspitzeCat.{u} := ⟨of (PEmpty.{u + 1} → Set.Icc (0 : ℝ) 1)⟩

/-- Morphisms in `Order.KegelspitzeCat` are `KegelspitzeHom`s. -/
@[ext] structure Hom (K L : KegelspitzeCat.{u}) where
  /-- The underlying `KegelspitzeHom`. -/
  hom' : KegelspitzeHom K L

instance instCategory : Category KegelspitzeCat.{u} where
  Hom K L := Hom K L; id _ := ⟨KegelspitzeHom.id _⟩
  comp f g := ⟨KegelspitzeHom.comp g.hom' f.hom'⟩

instance instConcreteCategory : ConcreteCategory KegelspitzeCat.{u} (KegelspitzeHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk

/-- Recover the underlying `KegelspitzeHom` of a morphism in `Order.KegelspitzeCat`. -/
abbrev Hom.hom {K L : KegelspitzeCat.{u}} (f : K ⟶ L) : KegelspitzeHom K L :=
  ConcreteCategory.hom (C := KegelspitzeCat.{u}) f

/-- Bundle a `KegelspitzeHom` as a morphism in `Order.KegelspitzeCat`. -/
abbrev ofHom {K L : Type u} [Kegelspitze K] [Kegelspitze L] (f : KegelspitzeHom K L) :
    of K ⟶ of L := ConcreteCategory.ofHom (C := KegelspitzeCat.{u}) f

@[ext] theorem hom_ext {K L : KegelspitzeCat.{u}} {f g : K ⟶ L} (h : ∀ x : K, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ h

@[simp] theorem hom_id (K : KegelspitzeCat.{u}) : (𝟙 K : K ⟶ K).hom = KegelspitzeHom.id K := rfl

@[simp] theorem hom_comp {K L M : KegelspitzeCat.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    (f ≫ g).hom = KegelspitzeHom.comp g.hom f.hom := rfl

@[simp] theorem ofHom_apply {K L : Type u} [Kegelspitze K] [Kegelspitze L]
    (f : KegelspitzeHom K L) (x : K) : (ofHom f) x = f x := rfl

/-- Construct an isomorphism in `Order.KegelspitzeCat` from a `KegelspitzeEquiv`. -/
def isoMk {K L : KegelspitzeCat.{u}} (e : KegelspitzeEquiv K L) : K ≅ L where
  hom := ofHom e.toKegelspitzeHom; inv := ofHom e.symm.toKegelspitzeHom
  hom_inv_id := hom_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := hom_ext fun y ↦ e.apply_symm_apply y

@[simp] theorem isoMk_hom {K L : KegelspitzeCat.{u}} (e : KegelspitzeEquiv K L) :
    (isoMk e).hom = ofHom e.toKegelspitzeHom := by rfl

@[simp] theorem isoMk_inv {K L : KegelspitzeCat.{u}} (e : KegelspitzeEquiv K L) :
    (isoMk e).inv = ofHom e.symm.toKegelspitzeHom := by rfl
end KegelspitzeCat

/-- The concrete category of continuous Kegelspitzen and Scott-continuous linear maps. -/
structure ContinuousKegelspitzeCat : Type (u + 1) where
  /-- Bundle a `[ContinuousKegelspitze]` as an object of `Order.ContinuousKegelspitzeCat`. -/
  of ::
  /-- The underlying continuous Kegelspitze. -/
  carrier : Type u
  [str : ContinuousKegelspitze carrier]
attribute [instance] ContinuousKegelspitzeCat.str

namespace ContinuousKegelspitzeCat
instance instCoeSort : CoeSort ContinuousKegelspitzeCat.{u} (Type u) :=
  ⟨ContinuousKegelspitzeCat.carrier⟩

@[simp] theorem coe_of (K : Type u) [ContinuousKegelspitze K] :
    ((of K : ContinuousKegelspitzeCat.{u}) : Type u) = K := rfl

instance instInhabited : Inhabited ContinuousKegelspitzeCat.{u} :=
  ⟨@of (PEmpty.{u + 1} → Set.Icc (0 : ℝ) 1)
    { toKegelspitze := inferInstance
      nonempty_wayBelow := fun a ↦ ⟨a, fun _ _ hne _ _ _ ↦ by
        rcases hne with ⟨d, hd⟩; exact ⟨d, hd, fun x ↦ False.elim (PEmpty.elim x)⟩⟩
      directedOn_wayBelow := fun a _ _ _ _ ↦ ⟨a, fun _ _ hne _ _ _ ↦ by
        rcases hne with ⟨d, hd⟩; exact ⟨d, hd, fun x ↦ False.elim (PEmpty.elim x)⟩,
        fun x ↦ False.elim (PEmpty.elim x), fun x ↦ False.elim (PEmpty.elim x)⟩
      isLUB_wayBelow := fun _ ↦ ⟨fun _ _ x ↦ False.elim (PEmpty.elim x),
        fun _ _ x ↦ False.elim (PEmpty.elim x)⟩ }⟩

/-- Morphisms in `Order.ContinuousKegelspitzeCat` are `KegelspitzeHom`s. -/
@[ext] structure Hom (K L : ContinuousKegelspitzeCat.{u}) where
  /-- The underlying `KegelspitzeHom`. -/
  hom' : KegelspitzeHom K L

instance instCategory : Category ContinuousKegelspitzeCat.{u} where
  Hom K L := Hom K L; id _ := ⟨KegelspitzeHom.id _⟩
  comp f g := ⟨KegelspitzeHom.comp g.hom' f.hom'⟩

instance instConcreteCategory :
    ConcreteCategory ContinuousKegelspitzeCat.{u} (KegelspitzeHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk

/-- Recover the underlying `KegelspitzeHom` of a morphism in `Order.ContinuousKegelspitzeCat`. -/
abbrev Hom.hom {K L : ContinuousKegelspitzeCat.{u}} (f : K ⟶ L) : KegelspitzeHom K L :=
  ConcreteCategory.hom (C := ContinuousKegelspitzeCat.{u}) f

/-- Bundle a `KegelspitzeHom` as a morphism in `Order.ContinuousKegelspitzeCat`. -/
abbrev ofHom {K L : Type u} [ContinuousKegelspitze K] [ContinuousKegelspitze L]
    (f : KegelspitzeHom K L) : of K ⟶ of L :=
  ConcreteCategory.ofHom (C := ContinuousKegelspitzeCat.{u}) f

@[ext] theorem hom_ext {K L : ContinuousKegelspitzeCat.{u}} {f g : K ⟶ L} (h : ∀ x : K, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ h

@[simp] theorem hom_id (K : ContinuousKegelspitzeCat.{u}) :
    (𝟙 K : K ⟶ K).hom = KegelspitzeHom.id K := rfl

@[simp] theorem hom_comp {K L M : ContinuousKegelspitzeCat.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    (f ≫ g).hom = KegelspitzeHom.comp g.hom f.hom := rfl

@[simp] theorem ofHom_apply {K L : Type u} [ContinuousKegelspitze K] [ContinuousKegelspitze L]
    (f : KegelspitzeHom K L) (x : K) : (ofHom f) x = f x := rfl

/-- Construct an isomorphism in `Order.ContinuousKegelspitzeCat` from a `KegelspitzeEquiv`. -/
def isoMk {K L : ContinuousKegelspitzeCat.{u}} (e : KegelspitzeEquiv K L) : K ≅ L where
  hom := ofHom e.toKegelspitzeHom; inv := ofHom e.symm.toKegelspitzeHom
  hom_inv_id := hom_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := hom_ext fun y ↦ e.apply_symm_apply y

@[simp] theorem isoMk_hom {K L : ContinuousKegelspitzeCat.{u}} (e : KegelspitzeEquiv K L) :
    (isoMk e).hom = ofHom e.toKegelspitzeHom := by rfl

@[simp] theorem isoMk_inv {K L : ContinuousKegelspitzeCat.{u}} (e : KegelspitzeEquiv K L) :
    (isoMk e).inv = ofHom e.symm.toKegelspitzeHom := by rfl
end ContinuousKegelspitzeCat

end Order
