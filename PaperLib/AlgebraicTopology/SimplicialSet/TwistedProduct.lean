module

public import PaperLib.AlgebraicTopology.SimplicialSet.Cohomology
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid

/-!
# Twisted Cartesian Products of Simplicial Sets

This module develops the twisted Cartesian product `SSet.twistedProduct X A γ hγ_norm hγ_cocycle`
(`NA ×_γ X`) associated to a normalized `2`-cocycle `γ : SSet.Cochain X A 2` on a simplicial set
`X` with coefficients in an additive abelian group `A`, where
`NA = nerve (SingleObj (ULift.{u} (Multiplicative A)))`.

## Main declarations

* `SSet.nerveAddGroup`, `SSet.nerveAddGroup.eval`, `SSet.nerveAddGroup.mk`,
  `SSet.nerveAddGroup.edgeEquiv`, `SSet.nerveAddGroup.mk₂`, `SSet.nerveAddGroupSimplexEquiv`:
  degreewise abelian group structure and coordinate APIs on `N(A)`.
* `SSet.twistingFunc`, `SSet.twistingFunc_eval`, `SSet.twistingFunc_two`, `SSet.twistMap`:
  twisting function `η_γ : X _⦋n + 1⦌ → NA _⦋n⦌` and simplicial twist map `twistMap γ φ x`.
* `SSet.twistedProduct`, `SSet.twistedProduct.proj`, `SSet.twistedProduct.fiberIncl`,
  `SSet.twistedProduct.act`, `SSet.twistedProduct.fibration_proj`:
  twisted product `X_γ = NA ×_γ X`, projection, fiber inclusion, free transitive `NA`-action, and
  Kan fibration proof (`HomotopicalAlgebra.Fibration`).
* `SSet.twistedProduct.pullbackMap`, `SSet.twistedProduct.pullbackIsPullback`,
  `SSet.twistedProduct.pullbackIso`, `SSet.twistedProduct.isoOfCoboundary`,
  `SSet.twistedProduct.sectionEquiv`, `SSet.twistedProduct.exists_section_iff`:
  pullback isomorphism, coboundary isomorphism, section-cochain bijection, and section torsor.
* `SSet.twistedProduct.centralHom`, `SSet.twistedProduct.conj_fiber_eq`,
  `SSet.twistedProduct.centralHom_mem_center`, `SSet.twistedProduct.pi1_twisted_rel`,
  `SSet.twistedProduct.pi1ZModTwoTrivialIso`,
  `SSet.twistedProduct.pi1ZModTwoNontrivialIso`:
  algebraic fundamental group structure of `X_γ` and `ZMod 2 × ZMod 2` vs `ZMod 4` witnesses.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace SSet

lemma simplexMap_comp {X : SSet.{u}} {k m n : SimplexCategory} (f : k ⟶ m) (g : m ⟶ n)
    (h : k ⟶ n) (hcomp : f ≫ g = h) (x : X.obj (op n)) :
    X.map f.op (X.map g.op x) = X.map h.op x := by
  rw [← hcomp, op_comp, Functor.map_comp]; rfl

section NerveAddGroup

/-- The nerve `N(A) := nerve (SingleObj (ULift.{u} (Multiplicative A)))` of `A`. -/
abbrev nerveAddGroup (A : Type v) [AddCommGroup A] : SSet.{max u v} :=
  nerve (SingleObj (ULift.{u} (Multiplicative A)))

namespace nerveAddGroup

variable {A : Type v} [AddCommGroup A]

/-- Extract the additive `A`-value on the interval `i ≤ j` of an `n`-simplex of `N(A)`. -/
def eval {n : ℕ} (a : (nerveAddGroup.{u} A) _⦋n⦌) (i j : Fin (n + 1)) (hij : i ≤ j) : A :=
  Multiplicative.toAdd (a.map (homOfLE hij)).down

@[simp]
lemma eval_self {n : ℕ} (a : (nerveAddGroup.{u} A) _⦋n⦌) (i : Fin (n + 1)) :
    eval a i i le_rfl = 0 := by
  change Multiplicative.toAdd (a.map (𝟙 i)).down = 0; rw [a.map_id]; rfl

lemma eval_add {n : ℕ} (a : (nerveAddGroup.{u} A) _⦋n⦌) {i j k : Fin (n + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) : eval a i j hij + eval a j k hjk = eval a i k (hij.trans hjk) := by
  have h := congrArg (fun x : ULift.{u} (Multiplicative A) ↦ Multiplicative.toAdd x.down)
    (a.map_comp (homOfLE hij) (homOfLE hjk))
  change eval a i k (hij.trans hjk) = eval a j k hjk + eval a i j hij at h; rw [h, add_comm]

lemma eval_eq_sub_zero {n : ℕ} (a : (nerveAddGroup.{u} A) _⦋n⦌) (i j : Fin (n + 1)) (hij : i ≤ j) :
    eval a i j hij = eval a 0 j (Fin.zero_le j) - eval a 0 i (Fin.zero_le i) :=
  eq_sub_of_add_eq' (eval_add a (Fin.zero_le i) hij)

lemma eval_map {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (a : (nerveAddGroup.{u} A).obj m)
    (i j : Fin (n.unop.len + 1)) (hij : i ≤ j) : eval ((nerveAddGroup.{u} A).map φ a) i j hij =
      eval a (φ.unop.toOrderHom i) (φ.unop.toOrderHom j) (φ.unop.toOrderHom.monotone hij) := rfl

lemma eval_δ {n : ℕ} (k : Fin (n + 2)) (a : (nerveAddGroup.{u} A) _⦋n + 1⦌) (i j : Fin (n + 1))
    (hij : i ≤ j) : eval ((nerveAddGroup.{u} A).δ k a) i j hij =
      eval a (k.succAbove i) (k.succAbove j) (k.succAboveOrderEmb.monotone hij) := rfl

lemma eval_σ {n : ℕ} (k : Fin (n + 1)) (a : (nerveAddGroup.{u} A) _⦋n⦌) (i j : Fin (n + 2))
    (hij : i ≤ j) : eval ((nerveAddGroup.{u} A).σ k a) i j hij =
      eval a (k.predAbove i) (k.predAbove j) (Fin.predAbove_right_monotone k hij) := rfl

/-- Construct an `n`-simplex of `nerveAddGroup.{u} A` from an additive interval function. -/
def mk {n : ℕ} (f : ∀ i j : Fin (n + 1), i ≤ j → A) (h0 : ∀ i, f i i le_rfl = 0)
    (hadd : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k), f i j hij + f j k hjk = f i k (hij.trans hjk)) :
    (nerveAddGroup.{u} A) _⦋n⦌ where
  obj _ := SingleObj.star (ULift.{u} (Multiplicative A))
  map {i j} hij := ULift.up.{u} (Multiplicative.ofAdd (f i j hij.le))
  map_id i := by
    change ULift.up.{u} (Multiplicative.ofAdd (f i i le_rfl)) =
      ULift.up.{u} (Multiplicative.ofAdd (0 : A)); rw [h0 i]
  map_comp {i j k} hij hjk := by
    change ULift.up.{u} (Multiplicative.ofAdd (f i k (hij.le.trans hjk.le))) =
      ULift.up.{u} (Multiplicative.ofAdd (f j k hjk.le + f i j hij.le))
    exact congrArg (fun x : A ↦ ULift.up.{u} (Multiplicative.ofAdd x))
      ((hadd hij.le hjk.le).symm.trans (add_comm _ _))

@[simp]
lemma eval_mk {n : ℕ} (f : ∀ i j : Fin (n + 1), i ≤ j → A) (h0 : ∀ i, f i i le_rfl = 0)
    (hadd : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k), f i j hij + f j k hjk = f i k (hij.trans hjk))
    (i j : Fin (n + 1)) (hij : i ≤ j) : eval (mk f h0 hadd) i j hij = f i j hij := rfl

lemma ext_eval {n : ℕ} {a b : (nerveAddGroup.{u} A) _⦋n⦌}
    (h : ∀ (i j : Fin (n + 1)) (hij : i ≤ j), eval a i j hij = eval b i j hij) : a = b := by
  refine ComposableArrows.ext (fun _ ↦ rfl) fun k hk ↦ ?_
  have hk' := h ⟨k, Nat.lt_succ_of_lt hk⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ (Nat.le_succ k)
  change a.map (homOfLE (Nat.le_succ k)) = 𝟙 _ ≫ b.map (homOfLE (Nat.le_succ k)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact congrArg (fun x : Multiplicative A ↦ ULift.up.{u} x) (Multiplicative.toAdd.injective hk')

/-- Construct an `n`-simplex of `nerveAddGroup.{u} A` from vertex potentials `g : Fin (n + 1) → A`.
-/
def ofPotential {n : ℕ} (g : Fin (n + 1) → A) : (nerveAddGroup.{u} A) _⦋n⦌ :=
  mk (fun i j _ ↦ g j - g i) (fun i ↦ sub_self (g i)) (fun _ _ ↦ by abel)

@[simp]
lemma eval_ofPotential {n : ℕ} (g : Fin (n + 1) → A) (i j : Fin (n + 1)) (hij : i ≤ j) :
    eval (ofPotential g) i j hij = g j - g i := rfl

/-- Degreewise abelian group structure on `(nerveAddGroup.{u} A).obj n`. -/
instance instAddCommGroupObj (n : SimplexCategoryᵒᵖ) :
    AddCommGroup ((nerveAddGroup.{u} A).obj n) where
  zero := mk (fun _ _ _ ↦ 0) (fun _ ↦ rfl) (fun _ _ ↦ add_zero 0)
  add a b := mk (fun i j hij ↦ eval a i j hij + eval b i j hij) (fun _ ↦ by simp)
    (fun hij hjk ↦ by rw [← eval_add a hij hjk, ← eval_add b hij hjk]; abel)
  neg a := mk (fun i j hij ↦ -eval a i j hij) (fun _ ↦ by simp)
    (fun hij hjk ↦ by rw [← eval_add a hij hjk, neg_add])
  add_assoc _ _ _ := ext_eval fun _ _ _ ↦ add_assoc _ _ _
  zero_add _ := ext_eval fun _ _ _ ↦ zero_add _
  add_zero _ := ext_eval fun _ _ _ ↦ add_zero _
  add_comm _ _ := ext_eval fun _ _ _ ↦ add_comm _ _
  neg_add_cancel _ := ext_eval fun _ _ _ ↦ neg_add_cancel _
  nsmul k a := mk (fun i j hij ↦ k • eval a i j hij) (fun _ ↦ by simp)
    (fun hij hjk ↦ by rw [← nsmul_add, eval_add])
  nsmul_zero _ := ext_eval fun _ _ _ ↦ zero_nsmul _
  nsmul_succ k _ := ext_eval fun _ _ _ ↦ succ_nsmul _ k
  zsmul k a := mk (fun i j hij ↦ k • eval a i j hij) (fun _ ↦ by simp)
    (fun hij hjk ↦ by rw [← zsmul_add, eval_add])
  zsmul_zero' _ := ext_eval fun _ _ _ ↦ zero_zsmul _
  zsmul_succ' k _ := ext_eval fun _ _ _ ↦ SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k _ := ext_eval fun _ _ _ ↦ SubNegMonoid.zsmul_neg' k _

instance instUniqueZero : Unique ((nerveAddGroup.{u} A) _⦋0⦌) where
  default := 0
  uniq _ := ext_eval fun i j _ ↦ by fin_cases i; fin_cases j; simp

@[simp]
lemma eval_zero {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) :
    eval (0 : (nerveAddGroup.{u} A) _⦋n⦌) i j hij = 0 := rfl

@[simp]
lemma eval_add_simp {n : ℕ} (a b : (nerveAddGroup.{u} A) _⦋n⦌) (i j : Fin (n + 1)) (hij : i ≤ j) :
    eval (a + b) i j hij = eval a i j hij + eval b i j hij := rfl

@[simp]
lemma eval_neg {n : ℕ} (a : (nerveAddGroup.{u} A) _⦋n⦌) (i j : Fin (n + 1)) (hij : i ≤ j) :
    eval (-a) i j hij = -eval a i j hij := rfl

@[simp]
lemma eval_sub {n : ℕ} (a b : (nerveAddGroup.{u} A) _⦋n⦌) (i j : Fin (n + 1)) (hij : i ≤ j) :
    eval (a - b) i j hij = eval a i j hij - eval b i j hij := by
  rw [sub_eq_add_neg, eval_add_simp, eval_neg, ← sub_eq_add_neg]

lemma map_zero {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) :
    (nerveAddGroup.{u} A).map φ 0 = 0 := ext_eval fun _ _ _ ↦ rfl

lemma map_add {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (a b : (nerveAddGroup.{u} A).obj m) :
    (nerveAddGroup.{u} A).map φ (a + b) =
      (nerveAddGroup.{u} A).map φ a + (nerveAddGroup.{u} A).map φ b := ext_eval fun _ _ _ ↦ rfl

lemma map_sub {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (a b : (nerveAddGroup.{u} A).obj m) :
    (nerveAddGroup.{u} A).map φ (a - b) =
      (nerveAddGroup.{u} A).map φ a - (nerveAddGroup.{u} A).map φ b :=
  ext_eval fun _ _ _ ↦ by rw [eval_sub, eval_map, eval_map, eval_map, eval_sub]

/-- Degree-`1` additive equivalence between edges of `nerveAddGroup.{u} A` and elements of `A`. -/
def edgeEquiv : (nerveAddGroup.{u} A) _⦋1⦌ ≃+ A where
  toFun a := eval a 0 1 (by decide)
  invFun x := ComposableArrows.mk₁ (X₀ := SingleObj.star (ULift.{u} (Multiplicative A)))
    (X₁ := SingleObj.star (ULift.{u} (Multiplicative A))) (ULift.up.{u} (Multiplicative.ofAdd x))
  left_inv a := ext_eval fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact (eval_self a _).symm | rfl | exact absurd hij (by decide)
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma edgeEquiv_apply (a : (nerveAddGroup.{u} A) _⦋1⦌) :
    edgeEquiv a = eval a 0 1 (by decide) := rfl

@[simp]
lemma eval_edgeEquiv_symm (x : A) :
    eval (edgeEquiv.symm x : (nerveAddGroup.{u} A) _⦋1⦌) 0 1 (by decide) = x := rfl

@[simp]
lemma σ_zero_zero :
    (nerveAddGroup.{u} A).σ 0 (0 : (nerveAddGroup.{u} A) _⦋0⦌) = edgeEquiv.symm 0 :=
  ext_eval fun i j hij ↦ by
    rw [eval_σ, eval_zero]; fin_cases i <;> fin_cases j <;>
      first | exact (eval_self _ _).symm | exact (eval_edgeEquiv_symm 0).symm
            | exact absurd hij (by decide)

/-- Construct a `2`-simplex of `nerveAddGroup.{u} A` with `d₂ ↦ x`, `d₀ ↦ y`, and `d₁ ↦ x + y`. -/
def mk₂ (x y : A) : (nerveAddGroup.{u} A) _⦋2⦌ :=
  ComposableArrows.mk₂ (X₀ := SingleObj.star (ULift.{u} (Multiplicative A)))
    (X₁ := SingleObj.star (ULift.{u} (Multiplicative A)))
    (X₂ := SingleObj.star (ULift.{u} (Multiplicative A)))
    (ULift.up.{u} (Multiplicative.ofAdd x)) (ULift.up.{u} (Multiplicative.ofAdd y))

@[simp]
lemma δ₂_mk₂ (x y : A) : (nerveAddGroup.{u} A).δ 2 (mk₂ x y) = edgeEquiv.symm x :=
  nerve.δ₂_mk₂_eq _ _

@[simp]
lemma δ₀_mk₂ (x y : A) : (nerveAddGroup.{u} A).δ 0 (mk₂ x y) = edgeEquiv.symm y :=
  nerve.δ₀_mk₂_eq _ _

@[simp]
lemma δ₁_mk₂ (x y : A) : (nerveAddGroup.{u} A).δ 1 (mk₂ x y) = edgeEquiv.symm (x + y) :=
  ext_eval fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (eval_self _ 0).trans (eval_self _ 0).symm
    · change eval (mk₂ x y) 0 2 (by decide) = eval (edgeEquiv.symm (x + y)) 0 1 (by decide)
      rw [eval_edgeEquiv_symm]
      exact (eval_add (mk₂ x y) (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)).symm
    · exact absurd hij (by decide)
    · exact (eval_self _ 1).trans (eval_self _ 1).symm

end nerveAddGroup

/-- Interval sum of `v : Fin n → A` over `i ≤ k < j`. -/
def intervalSum {A : Type v} [AddCommGroup A] {n : ℕ} (v : Fin n → A) (i j : Fin (n + 1)) : A :=
  ∑ k : Fin n, if i.val ≤ k.val ∧ k.val < j.val then v k else 0

lemma intervalSum_self {A : Type v} [AddCommGroup A] {n : ℕ} (v : Fin n → A) (i : Fin (n + 1)) :
    intervalSum v i i = 0 := Finset.sum_eq_zero fun _ _ ↦ by rw [ite_eq_right_iff]; intro _; omega

lemma intervalSum_add {A : Type v} [AddCommGroup A] {n : ℕ} (v : Fin n → A) {i j k : Fin (n + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) : intervalSum v i j + intervalSum v j k = intervalSum v i k := by
  unfold intervalSum; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hij' : i.val ≤ j.val := hij; have hjk' : j.val ≤ k.val := hjk
  split_ifs <;> first | exact add_zero _ | exact zero_add _ | omega

lemma intervalSum_step {A : Type v} [AddCommGroup A] {n : ℕ} (v : Fin n → A) (k : Fin n) :
    intervalSum v k.castSucc k.succ = v k := by
  unfold intervalSum
  rw [Finset.sum_eq_single k (fun r _ hr ↦ by
    rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext (by simp at h; omega)) hr)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

/-- Degreewise additive equivalence between `n`-simplices of `nerveAddGroup.{u} A` and `Fin n → A`.
-/
def nerveAddGroupSimplexEquiv {A : Type v} [AddCommGroup A] (n : ℕ) :
    (nerveAddGroup.{u} A) _⦋n⦌ ≃+ (Fin n → A) where
  toFun a k := nerveAddGroup.eval a k.castSucc k.succ (Fin.castSucc_le_succ k)
  invFun v := nerveAddGroup.mk (fun i j _ ↦ intervalSum v i j) (intervalSum_self v)
    (fun hij hjk ↦ intervalSum_add v hij hjk)
  left_inv a := by
    apply nerveAddGroup.ext_eval; intro i j hij
    suffices h : ∀ d : ℕ, ∀ (u w : Fin (n + 1)) (huw : u ≤ w), u.val + d = w.val →
        intervalSum (fun k : Fin n ↦ nerveAddGroup.eval a k.castSucc k.succ
          (Fin.castSucc_le_succ k)) u w = nerveAddGroup.eval a u w huw from
      h (j.val - i.val) i j hij (Nat.add_sub_of_le hij)
    intro d; induction d with
    | zero =>
        intro u w huw h; have heq : u = w := Fin.ext (by omega); subst heq
        rw [intervalSum_self, nerveAddGroup.eval_self]
    | succ d ih =>
        intro u w huw h; let k : Fin n := ⟨u.val, by omega⟩
        have hkw : k.succ ≤ w := by simp [Fin.le_def, k]; omega
        have heval : nerveAddGroup.eval a u w huw =
            nerveAddGroup.eval a k.castSucc w (k.castSucc_le_succ.trans hkw) := rfl
        have hsum : intervalSum (fun r : Fin n ↦ nerveAddGroup.eval a r.castSucc r.succ
            (Fin.castSucc_le_succ r)) u w = intervalSum (fun r : Fin n ↦
              nerveAddGroup.eval a r.castSucc r.succ (Fin.castSucc_le_succ r)) k.castSucc w := rfl
        rw [heval, hsum, ← intervalSum_add _ (Fin.castSucc_le_succ k) hkw, intervalSum_step,
          ih k.succ w hkw (by simp [k]; omega), nerveAddGroup.eval_add]
  right_inv v := funext fun k ↦ intervalSum_step v k
  map_add' _ _ := rfl

end NerveAddGroup

section TwistingAndProduct

/-- Expansion of the degree-`2` coboundary on a `3`-simplex `τ : X _⦋3⦌`. -/
lemma coboundary_two_apply {X : SSet.{u}} {A : Type v} [AddCommGroup A] (γ : Cochain X A 2)
    (τ : X _⦋3⦌) : coboundary γ τ = γ (X.δ 0 τ) - γ (X.δ 1 τ) + γ (X.δ 2 τ) - γ (X.δ 3 τ) := by
  simp [coboundary_apply, Fin.sum_univ_four, sub_eq_add_neg, add_assoc]

private def simplex3OfLe {n : ℕ} (a b c d : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) : ⦋3⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨![a, b, c, d], fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact le_rfl | exact hab | exact hbc | exact hcd
      | exact hab.trans hbc | exact hbc.trans hcd
      | exact (hab.trans hbc).trans hcd | exact absurd hij (by decide)⟩

/-- On `x : X _⦋n⦌` and `a ≤ b ≤ c ≤ d`, `coboundary γ = 0` yields the `4`-vertex cocycle relation.
-/
lemma cocycle_two_four_verts {X : SSet.{u}} {A : Type v} [AddCommGroup A] {γ : Cochain X A 2}
    (hγ : coboundary γ = 0) {n : ℕ} (x : X _⦋n⦌) {a b c d : Fin (n + 1)} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) :
    γ (X.map (SimplexCategory.mkOfLeComp b c d hbc hcd).op x) -
      γ (X.map (SimplexCategory.mkOfLeComp a c d (hab.trans hbc) hcd).op x) +
      γ (X.map (SimplexCategory.mkOfLeComp a b d hab (hbc.trans hcd)).op x) -
      γ (X.map (SimplexCategory.mkOfLeComp a b c hab hbc).op x) = 0 := by
  let θ := simplex3OfLe a b c d hab hbc hcd
  have h := congrFun hγ (X.map θ.op x); rw [coboundary_two_apply] at h
  have h0 : X.δ 0 (X.map θ.op x) = X.map (SimplexCategory.mkOfLeComp b c d hbc hcd).op x :=
    simplexMap_comp (SimplexCategory.δ 0) θ _ (by ext k; fin_cases k <;> rfl) x
  have h1 : X.δ 1 (X.map θ.op x) =
      X.map (SimplexCategory.mkOfLeComp a c d (hab.trans hbc) hcd).op x :=
    simplexMap_comp (SimplexCategory.δ 1) θ _ (by ext k; fin_cases k <;> rfl) x
  have h2 : X.δ 2 (X.map θ.op x) =
      X.map (SimplexCategory.mkOfLeComp a b d hab (hbc.trans hcd)).op x :=
    simplexMap_comp (SimplexCategory.δ 2) θ _ (by ext k; fin_cases k <;> rfl) x
  have h3 : X.δ 3 (X.map θ.op x) = X.map (SimplexCategory.mkOfLeComp a b c hab hbc).op x :=
    simplexMap_comp (SimplexCategory.δ 3) θ _ (by ext k; fin_cases k <;> rfl) x
  rw [h0, h1, h2, h3] at h; exact h

lemma normalized_two_left_eq {X : SSet.{u}} {A : Type v} [AddCommGroup A] {γ : Cochain X A 2}
    (hγ : IsNormalizedCochain γ) {n : ℕ} (x : X _⦋n⦌) {a b : Fin (n + 1)} (hab : a ≤ b) :
    γ (X.map (SimplexCategory.mkOfLeComp a a b le_rfl hab).op x) = 0 := by
  rw [← simplexMap_comp (SimplexCategory.σ 0) (SimplexCategory.mkOfLe a b hab) _
    (by ext k; fin_cases k <;> rfl) x]; exact ((isNormalizedCochain_two_iff γ).mp hγ).1 _

lemma normalized_two_right_eq {X : SSet.{u}} {A : Type v} [AddCommGroup A] {γ : Cochain X A 2}
    (hγ : IsNormalizedCochain γ) {n : ℕ} (x : X _⦋n⦌) {a b : Fin (n + 1)} (hab : a ≤ b) :
    γ (X.map (SimplexCategory.mkOfLeComp a b b hab le_rfl).op x) = 0 := by
  rw [← simplexMap_comp (SimplexCategory.σ 1) (SimplexCategory.mkOfLe a b hab) _
    (by ext k; fin_cases k <;> rfl) x]; exact ((isNormalizedCochain_two_iff γ).mp hγ).2 _

/-- General simplicial twist element `twistMap γ φ x ∈ (nerveAddGroup.{u} A).obj (op m)` given by
vertex potentials `k ↦ γ(0, φ 0, φ k)`. -/
def twistMap {X : SSet.{u}} {A : Type v} [AddCommGroup A] (γ : Cochain X A 2)
    {m n : SimplexCategory} (φ : m ⟶ n) (x : X.obj (op n)) : (nerveAddGroup.{u} A).obj (op m) :=
  nerveAddGroup.ofPotential fun k : Fin (m.len + 1) ↦
    γ (X.map (SimplexCategory.mkOfLeComp (0 : Fin (n.len + 1)) (φ.toOrderHom 0) (φ.toOrderHom k)
      (Fin.zero_le _) (φ.toOrderHom.monotone (Fin.zero_le k))).op x)

@[simp]
lemma twistMap_eval {X : SSet.{u}} {A : Type v} [AddCommGroup A] (γ : Cochain X A 2)
    {m n : SimplexCategory} (φ : m ⟶ n) (x : X.obj (op n)) (i j : Fin (m.len + 1)) (hij : i ≤ j) :
    nerveAddGroup.eval (twistMap γ φ x) i j hij =
      γ (X.map (SimplexCategory.mkOfLeComp (0 : Fin (n.len + 1)) (φ.toOrderHom 0) (φ.toOrderHom j)
        (Fin.zero_le _) (φ.toOrderHom.monotone (Fin.zero_le j))).op x) -
      γ (X.map (SimplexCategory.mkOfLeComp (0 : Fin (n.len + 1)) (φ.toOrderHom 0) (φ.toOrderHom i)
        (Fin.zero_le _) (φ.toOrderHom.monotone (Fin.zero_le i))).op x) := rfl

lemma twistMap_eq_zero_of_map_zero {X : SSet.{u}} {A : Type v} [AddCommGroup A] {γ : Cochain X A 2}
    (hγ : IsNormalizedCochain γ) {m n : SimplexCategory} (φ : m ⟶ n) (hφ : φ.toOrderHom 0 = 0)
    (x : X.obj (op n)) : twistMap γ φ x = 0 := by
  apply nerveAddGroup.ext_eval; intro i j hij; rw [twistMap_eval, nerveAddGroup.eval_zero]
  have hmk : ∀ k : Fin (m.len + 1),
      SimplexCategory.mkOfLeComp (0 : Fin (n.len + 1)) (φ.toOrderHom 0) (φ.toOrderHom k)
        (Fin.zero_le _) (φ.toOrderHom.monotone (Fin.zero_le k)) =
      SimplexCategory.mkOfLeComp 0 0 (φ.toOrderHom k) le_rfl (Fin.zero_le _) := fun _ ↦ by
    ext t; fin_cases t <;> simp [hφ]
  rw [hmk j, hmk i, normalized_two_left_eq hγ x, normalized_two_left_eq hγ x, sub_self]

lemma twistMap_id {X : SSet.{u}} {A : Type v} [AddCommGroup A] {γ : Cochain X A 2}
    (hγ : IsNormalizedCochain γ) (n : SimplexCategory) (x : X.obj (op n)) :
    twistMap γ (𝟙 n) x = 0 := twistMap_eq_zero_of_map_zero hγ (𝟙 n) rfl x

lemma twistMap_comp {X : SSet.{u}} {A : Type v} [AddCommGroup A] {γ : Cochain X A 2}
    (hγ : coboundary γ = 0) {k m n : SimplexCategory} (ψ : k ⟶ m) (φ : m ⟶ n) (x : X.obj (op n)) :
    twistMap γ (ψ ≫ φ) x =
      twistMap γ ψ (X.map φ.op x) + (nerveAddGroup.{u} A).map ψ.op (twistMap γ φ x) := by
  apply nerveAddGroup.ext_eval; intro i j hij
  rw [twistMap_eval, nerveAddGroup.eval_add_simp, twistMap_eval, nerveAddGroup.eval_map,
    twistMap_eval]
  let u := φ.toOrderHom 0; let v := φ.toOrderHom (ψ.toOrderHom 0)
  let r := φ.toOrderHom (ψ.toOrderHom i); let s := φ.toOrderHom (ψ.toOrderHom j)
  have huv : u ≤ v := φ.toOrderHom.monotone (Fin.zero_le _)
  have hvr : v ≤ r := φ.toOrderHom.monotone (ψ.toOrderHom.monotone (Fin.zero_le i))
  have hvs : v ≤ s := φ.toOrderHom.monotone (ψ.toOrderHom.monotone (Fin.zero_le j))
  have hcomp_eq : ∀ (a b c : Fin (m.len + 1)) (hab : a ≤ b) (hbc : b ≤ c),
      X.map (SimplexCategory.mkOfLeComp a b c hab hbc).op (X.map φ.op x) =
        X.map (SimplexCategory.mkOfLeComp (φ.toOrderHom a) (φ.toOrderHom b) (φ.toOrderHom c)
          (φ.toOrderHom.monotone hab) (φ.toOrderHom.monotone hbc)).op x :=
    fun _ _ _ _ _ ↦ simplexMap_comp _ φ _ (by ext t; fin_cases t <;> rfl) x
  rw [hcomp_eq 0 (ψ.toOrderHom 0) (ψ.toOrderHom j), hcomp_eq 0 (ψ.toOrderHom 0) (ψ.toOrderHom i)]
  have h4s := cocycle_two_four_verts hγ x (Fin.zero_le u) huv hvs
  have h4r := cocycle_two_four_verts hγ x (Fin.zero_le u) huv hvr
  let A1 := γ (X.map (SimplexCategory.mkOfLeComp u v s huv hvs).op x)
  let A2 := γ (X.map (SimplexCategory.mkOfLeComp 0 v s (Fin.zero_le v) hvs).op x)
  let A3 := γ (X.map (SimplexCategory.mkOfLeComp 0 u s (Fin.zero_le u) (huv.trans hvs)).op x)
  let B1 := γ (X.map (SimplexCategory.mkOfLeComp u v r huv hvr).op x)
  let B2 := γ (X.map (SimplexCategory.mkOfLeComp 0 v r (Fin.zero_le v) hvr).op x)
  let B3 := γ (X.map (SimplexCategory.mkOfLeComp 0 u r (Fin.zero_le u) (huv.trans hvr)).op x)
  let C := γ (X.map (SimplexCategory.mkOfLeComp 0 u v (Fin.zero_le u) huv).op x)
  change A2 - B2 = (A1 - B1) + (A3 - B3)
  have h4s' : A1 - A2 + A3 - C = 0 := h4s; have h4r' : B1 - B2 + B3 - C = 0 := h4r
  rw [← sub_eq_zero, show (A2 - B2) - ((A1 - B1) + (A3 - B3)) =
      -((A1 - A2 + A3 - C) - (B1 - B2 + B3 - C)) by abel, h4s', h4r', sub_zero, neg_zero]

/-- The twisting function `η_γ : X _⦋n + 1⦌ → (nerveAddGroup.{u} A) _⦋n⦌` associated to `γ`. -/
def twistingFunc {X : SSet.{u}} {A : Type v} [AddCommGroup A] (γ : Cochain X A 2) {n : ℕ}
    (x : X _⦋n + 1⦌) : (nerveAddGroup.{u} A) _⦋n⦌ :=
  twistMap γ (SimplexCategory.δ (0 : Fin (n + 2))) x

@[simp]
lemma twistingFunc_eval {X : SSet.{u}} {A : Type v} [AddCommGroup A] (γ : Cochain X A 2) {n : ℕ}
    (x : X _⦋n + 1⦌) (i j : Fin (n + 1)) (hij : i ≤ j) :
    nerveAddGroup.eval (twistingFunc γ x) i j hij =
      γ (X.map (SimplexCategory.mkOfLeComp (0 : Fin (n + 2)) 1 j.succ
        (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))).op x) -
      γ (X.map (SimplexCategory.mkOfLeComp (0 : Fin (n + 2)) 1 i.succ
        (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))).op x) := rfl

lemma twistingFunc_succ_eval {X : SSet.{u}} {A : Type v} [AddCommGroup A] {γ : Cochain X A 2}
    (hγ : coboundary γ = 0) {n : ℕ} (x : X _⦋n + 1⦌) (k : Fin n) :
    nerveAddGroupSimplexEquiv n (twistingFunc γ x) k =
      γ (X.map (SimplexCategory.mkOfLeComp (0 : Fin (n + 2)) k.castSucc.succ k.succ.succ
        (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr k.castSucc_le_succ)).op x) -
      γ (X.map (SimplexCategory.mkOfLeComp (1 : Fin (n + 2)) k.castSucc.succ k.succ.succ
        (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
        (Fin.succ_le_succ_iff.mpr k.castSucc_le_succ)).op x) := by
  change nerveAddGroup.eval (twistingFunc γ x) k.castSucc k.succ (Fin.castSucc_le_succ k) = _
  rw [twistingFunc_eval, ← sub_eq_zero]
  have h4 := cocycle_two_four_verts hγ x (Fin.zero_le 1)
    (Fin.succ_le_succ_iff.mpr (Fin.zero_le k.castSucc))
    (Fin.succ_le_succ_iff.mpr k.castSucc_le_succ)
  rw [show (γ _ - γ _) - (γ _ - γ _) =
      γ (X.map (SimplexCategory.mkOfLeComp 1 k.castSucc.succ k.succ.succ
        (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
        (Fin.succ_le_succ_iff.mpr k.castSucc_le_succ)).op x) -
      γ (X.map (SimplexCategory.mkOfLeComp 0 k.castSucc.succ k.succ.succ
        (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr k.castSucc_le_succ)).op x) +
      γ (X.map (SimplexCategory.mkOfLeComp 0 1 k.succ.succ
        (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr (Fin.zero_le k.succ))).op x) -
      γ (X.map (SimplexCategory.mkOfLeComp 0 1 k.castSucc.succ
        (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr (Fin.zero_le k.castSucc))).op x) by abel, h4]

@[simp]
lemma twistingFunc_two {X : SSet.{u}} {A : Type v} [AddCommGroup A] {γ : Cochain X A 2}
    (hγ : IsNormalizedCochain γ) (σ : X _⦋2⦌) :
    twistingFunc γ σ = nerveAddGroup.edgeEquiv.symm (γ σ) := by
  apply nerveAddGroup.ext_eval; intro i j hij; fin_cases i <;> fin_cases j
  · rw [twistingFunc_eval, sub_self, nerveAddGroup.eval_self]
  · change γ (X.map (SimplexCategory.mkOfLeComp (0 : Fin 3) 1 2 (by decide) (by decide)).op σ) -
        γ (X.map (SimplexCategory.mkOfLeComp (0 : Fin 3) 1 1 (by decide) le_rfl).op σ) = γ σ
    have hid : SimplexCategory.mkOfLeComp (0 : Fin 3) 1 2 (by decide) (by decide) = 𝟙 ⦋2⦌ := by
      ext k; fin_cases k <;> rfl
    rw [hid, op_id, X.map_id, normalized_two_right_eq hγ σ (by decide), sub_zero]; rfl
  · exact absurd hij (by decide)
  · rw [twistingFunc_eval, sub_self, nerveAddGroup.eval_self]

/-- The twisted Cartesian product `X_γ = NA ×_γ X` associated to a normalized `2`-cocycle `γ`. -/
def twistedProduct (X : SSet.{u}) (A : Type u) [AddCommGroup A] (γ : Cochain X A 2)
    (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0) : SSet.{u} where
  obj n := (nerveAddGroup.{u} A).obj n × X.obj n
  map φ := ↾fun p ↦ (twistMap γ φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1, X.map φ p.2)
  map_id n := by
    apply ConcreteCategory.hom_ext; intro p
    refine Prod.ext ?_ (ConcreteCategory.congr_hom (X.map_id n) p.2)
    change twistMap γ (𝟙 n.unop) p.2 + (nerveAddGroup.{u} A).map (𝟙 n) p.1 = p.1
    rw [twistMap_id hγ_norm, zero_add]
    exact ConcreteCategory.congr_hom ((nerveAddGroup.{u} A).map_id n) p.1
  map_comp {n m k} φ ψ := by
    apply ConcreteCategory.hom_ext; intro p
    refine Prod.ext ?_ (ConcreteCategory.congr_hom (X.map_comp φ ψ) p.2)
    change twistMap γ (ψ.unop ≫ φ.unop) p.2 + (nerveAddGroup.{u} A).map (φ ≫ ψ) p.1 =
      twistMap γ ψ.unop (X.map φ p.2) +
        (nerveAddGroup.{u} A).map ψ (twistMap γ φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1)
    rw [twistMap_comp hγ_cocycle ψ.unop φ.unop p.2, nerveAddGroup.map_add, add_assoc]; congr 1

namespace twistedProduct

variable {X Y : SSet.{u}} {A : Type u} [AddCommGroup A]

/-- The canonical projection `proj : twistedProduct X A γ hγ_norm hγ_cocycle ⟶ X`. -/
def proj (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0) :
    twistedProduct X A γ hγ_norm hγ_cocycle ⟶ X where
  app _ := ↾Prod.snd
  naturality _ _ _ := rfl

@[simp]
lemma proj_app {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ} {hγ_cocycle : coboundary γ = 0}
    (n : SimplexCategoryᵒᵖ) (p : (twistedProduct X A γ hγ_norm hγ_cocycle).obj n) :
    (proj γ hγ_norm hγ_cocycle).app n p = p.2 := rfl

lemma proj_surjective (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((proj γ hγ_norm hγ_cocycle).app n) := fun x ↦ ⟨(0, x), rfl⟩

@[simp]
lemma δ_zero_apply {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} {n : ℕ} (a : (nerveAddGroup.{u} A) _⦋n + 1⦌)
    (x : X _⦋n + 1⦌) : (twistedProduct X A γ hγ_norm hγ_cocycle).δ 0 (a, x) =
      (twistingFunc γ x + (nerveAddGroup.{u} A).δ 0 a, X.δ 0 x) := rfl

@[simp]
lemma δ_succ_apply {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} {n : ℕ} (i : Fin (n + 1)) (a : (nerveAddGroup.{u} A) _⦋n + 1⦌)
    (x : X _⦋n + 1⦌) : (twistedProduct X A γ hγ_norm hγ_cocycle).δ i.succ (a, x) =
      ((nerveAddGroup.{u} A).δ i.succ a, X.δ i.succ x) := by
  have h0 : (SimplexCategory.δ i.succ).toOrderHom (0 : Fin (n + 1)) = 0 :=
    Fin.succAbove_of_castSucc_lt i.succ (0 : Fin (n + 1)) (Fin.succ_pos i)
  refine Prod.ext ?_ rfl
  change twistMap γ (SimplexCategory.δ i.succ) x + (nerveAddGroup.{u} A).δ i.succ a = _
  rw [twistMap_eq_zero_of_map_zero hγ_norm _ h0 x, zero_add]

@[simp]
lemma σ_apply {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} {n : ℕ} (j : Fin (n + 1)) (a : (nerveAddGroup.{u} A) _⦋n⦌)
    (x : X _⦋n⦌) : (twistedProduct X A γ hγ_norm hγ_cocycle).σ j (a, x) =
      ((nerveAddGroup.{u} A).σ j a, X.σ j x) := by
  have h0 : (SimplexCategory.σ j).toOrderHom (0 : Fin (n + 2)) = 0 :=
    Fin.predAbove_of_le_castSucc j 0 (Nat.zero_le _)
  refine Prod.ext ?_ rfl
  change twistMap γ (SimplexCategory.σ j) x + (nerveAddGroup.{u} A).σ j a = _
  rw [twistMap_eq_zero_of_map_zero hγ_norm _ h0 x, zero_add]

/-- The canonical fiber inclusion `nerveAddGroup.{u} A ⟶ twistedProduct X A γ` over `x₀`. -/
def fiberIncl (x₀ : X _⦋0⦌) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    nerveAddGroup.{u} A ⟶ twistedProduct X A γ hγ_norm hγ_cocycle where
  app n := ↾fun a ↦ (a, X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x₀)
  naturality n m φ := by
    apply ConcreteCategory.hom_ext; intro a; refine Prod.ext ?_ ?_
    · change (nerveAddGroup.{u} A).map φ a =
        twistMap γ φ.unop (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x₀) +
          (nerveAddGroup.{u} A).map φ a
      have htw : twistMap γ φ.unop (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x₀) = 0 := by
        apply nerveAddGroup.ext_eval; intro i j hij; rw [twistMap_eval, nerveAddGroup.eval_zero]
        have hconst : ∀ (u v w : Fin (n.unop.len + 1)) (huv : u ≤ v) (hvw : v ≤ w),
            X.map (SimplexCategory.mkOfLeComp u v w huv hvw).op
              (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x₀) =
            X.map (SimplexCategory.mkOfLeComp (0 : Fin 1) 0 0 le_rfl le_rfl).op x₀ :=
          fun _ _ _ _ _ ↦ simplexMap_comp _ (SimplexCategory.const n.unop ⦋0⦌ 0) _
            (by ext k; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)) x₀
        rw [hconst, hconst, sub_self]
      rw [htw, zero_add]
    · exact (simplexMap_comp φ.unop (SimplexCategory.const n.unop ⦋0⦌ 0)
        (SimplexCategory.const m.unop ⦋0⦌ 0)
        (by ext k; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)) x₀).symm

@[simp]
lemma fiberIncl_app (x₀ : X _⦋0⦌) {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{u} A).obj n) :
    (fiberIncl x₀ γ hγ_norm hγ_cocycle).app n a =
      (a, X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x₀) := rfl

lemma fiberIncl_comp_proj (x₀ : X _⦋0⦌) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    fiberIncl x₀ γ hγ_norm hγ_cocycle ≫ proj γ hγ_norm hγ_cocycle = const x₀ := by ext ⟨n⟩ a; rfl

/-- Left action of `nerveAddGroup.{u} A` on `twistedProduct X A γ` by fiber translation. -/
def act {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ} {hγ_cocycle : coboundary γ = 0}
    (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{u} A).obj n)
    (p : (twistedProduct X A γ hγ_norm hγ_cocycle).obj n) :
    (twistedProduct X A γ hγ_norm hγ_cocycle).obj n := (a + p.1, p.2)

@[simp]
lemma act_apply {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{u} A).obj n)
    (p : (twistedProduct X A γ hγ_norm hγ_cocycle).obj n) : act n a p = (a + p.1, p.2) := rfl

lemma proj_act {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{u} A).obj n)
    (p : (twistedProduct X A γ hγ_norm hγ_cocycle).obj n) :
    (proj γ hγ_norm hγ_cocycle).app n (act n a p) = (proj γ hγ_norm hγ_cocycle).app n p := rfl

lemma zero_act {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (n : SimplexCategoryᵒᵖ)
    (p : (twistedProduct X A γ hγ_norm hγ_cocycle).obj n) : act n 0 p = p :=
  Prod.ext (zero_add p.1) rfl

lemma add_act {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (n : SimplexCategoryᵒᵖ) (a b : (nerveAddGroup.{u} A).obj n)
    (p : (twistedProduct X A γ hγ_norm hγ_cocycle).obj n) :
    act n (a + b) p = act n a (act n b p) := Prod.ext (add_assoc a b p.1) rfl

lemma map_act {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ} {hγ_cocycle : coboundary γ = 0}
    {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (a : (nerveAddGroup.{u} A).obj m)
    (p : (twistedProduct X A γ hγ_norm hγ_cocycle).obj m) :
    (twistedProduct X A γ hγ_norm hγ_cocycle).map φ (act m a p) =
      act n ((nerveAddGroup.{u} A).map φ a)
        ((twistedProduct X A γ hγ_norm hγ_cocycle).map φ p) := by
  refine Prod.ext ?_ rfl
  change twistMap γ φ.unop p.2 + (nerveAddGroup.{u} A).map φ (a + p.1) =
    (nerveAddGroup.{u} A).map φ a + (twistMap γ φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1)
  rw [nerveAddGroup.map_add]; abel

lemma act_unique_of_proj_eq {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (n : SimplexCategoryᵒᵖ)
    {p q : (twistedProduct X A γ hγ_norm hγ_cocycle).obj n}
    (hpq : (proj γ hγ_norm hγ_cocycle).app n p = (proj γ hγ_norm hγ_cocycle).app n q) :
    ∃! a : (nerveAddGroup.{u} A).obj n, act n a p = q :=
  ⟨q.1 - p.1, Prod.ext (sub_add_cancel q.1 p.1) hpq,
    fun _ ha ↦ eq_sub_of_add_eq (congrArg Prod.fst ha)⟩

/-- The projection `proj : twistedProduct B A γ hγ_norm hγ_cocycle ⟶ B` is a Kan fibration. -/
theorem fibration_proj {B : SSet.{u}} (γ : Cochain B A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    HomotopicalAlgebra.Fibration (proj γ hγ_norm hγ_cocycle) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi; simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi; refine ⟨fun {a b} sq ↦ ?_⟩
  let x : B _⦋n + 1⦌ := SSet.yonedaEquiv b
  have hb_app : ∀ (m : SimplexCategoryᵒᵖ) (φ : (Δ[n + 1] : SSet.{u}).obj m),
      b.app m φ = B.map (stdSimplex.objEquiv φ).op x := fun m φ ↦ by
    have hb : b = SSet.yonedaEquiv.symm x := (SSet.yonedaEquiv.symm_apply_apply b).symm
    conv_lhs => rw [hb]
    rfl
  have ha_snd : ∀ (m : SimplexCategoryᵒᵖ) (t : (Λ[n + 1, k] : SSet.{u}).obj m),
      (a.app m t).2 = B.map (stdSimplex.objEquiv t.val).op x := fun m t ↦ by
    have hw : (a.app m t).2 = b.app m t.val := by
      simpa [proj_app] using ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) t
    exact hw.trans (hb_app m t.val)
  let u : (Λ[n + 1, k] : SSet.{u}) ⟶ nerveAddGroup.{u} A :=
    { app m := ↾fun t ↦ (a.app m t).1 - twistMap γ (stdSimplex.objEquiv t.val) x
      naturality m r ψ := by
        apply ConcreteCategory.hom_ext; intro t
        have hfst : (a.app r ((Λ[n + 1, k] : SSet.{u}).map ψ t)).1 =
            twistMap γ ψ.unop (a.app m t).2 + (nerveAddGroup.{u} A).map ψ (a.app m t).1 :=
          congrArg Prod.fst (NatTrans.naturality_apply a ψ t)
        change (a.app r ((Λ[n + 1, k] : SSet.{u}).map ψ t)).1 -
            twistMap γ (stdSimplex.objEquiv ((Λ[n + 1, k] : SSet.{u}).map ψ t).val) x =
          (nerveAddGroup.{u} A).map ψ ((a.app m t).1 - twistMap γ (stdSimplex.objEquiv t.val) x)
        have hval : stdSimplex.objEquiv ((Λ[n + 1, k] : SSet.{u}).map ψ t).val =
            ψ.unop ≫ stdSimplex.objEquiv t.val := rfl
        rw [hfst, ha_snd m t, hval, twistMap_comp hγ_cocycle ψ.unop _ x, nerveAddGroup.map_sub]
        abel }
  obtain ⟨c', hc'⟩ := SSet.KanComplex.hornFilling u
  let c : (nerveAddGroup.{u} A) _⦋n + 1⦌ := SSet.yonedaEquiv c'
  have hc'_app : ∀ (m : SimplexCategoryᵒᵖ) (φ : (Δ[n + 1] : SSet.{u}).obj m),
      c'.app m φ = (nerveAddGroup.{u} A).map (stdSimplex.objEquiv φ).op c := fun m φ ↦ by
    have hc'' : c' = SSet.yonedaEquiv.symm c := (SSet.yonedaEquiv.symm_apply_apply c').symm
    conv_lhs => rw [hc'']
    rfl
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm (c, x), fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext m t; refine Prod.ext ?_ (ha_snd m t).symm
    have hct : c'.app m t.val = (a.app m t).1 - twistMap γ (stdSimplex.objEquiv t.val) x :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hc' m) t).symm
    change twistMap γ (stdSimplex.objEquiv t.val) x +
      (nerveAddGroup.{u} A).map (stdSimplex.objEquiv t.val).op c = (a.app m t).1
    rw [← hc'_app m t.val, hct]; abel
  · ext m φ; exact (hb_app m φ).symm

/-- Natural base-change map `twistedProduct Y A (cochainPullback f 2 γ) ⟶ twistedProduct X A γ`. -/
def pullbackMap (f : Y ⟶ X) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    twistedProduct Y A (cochainPullback f 2 γ) (isNormalizedCochain_cochainPullback f hγ_norm)
      (by rw [← cochainPullback_coboundary, hγ_cocycle, map_zero]) ⟶
    twistedProduct X A γ hγ_norm hγ_cocycle where
  app n := ↾fun p ↦ (p.1, f.app n p.2)
  naturality n m φ := by
    apply ConcreteCategory.hom_ext; intro p
    have hsnd : f.app m (Y.map φ p.2) = X.map φ (f.app n p.2) := NatTrans.naturality_apply f φ p.2
    refine Prod.ext ?_ hsnd
    change twistMap (cochainPullback f 2 γ) φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1 =
      twistMap γ φ.unop (f.app n p.2) + (nerveAddGroup.{u} A).map φ p.1
    congr 1; apply nerveAddGroup.ext_eval; intro i j hij
    simp only [twistMap_eval, cochainPullback_apply, NatTrans.naturality_apply]

@[simp]
lemma pullbackMap_app (f : Y ⟶ X) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) (n : SimplexCategoryᵒᵖ)
    (p : (twistedProduct Y A (cochainPullback f 2 γ) _ _).obj n) :
    (pullbackMap f γ hγ_norm hγ_cocycle).app n p = (p.1, f.app n p.2) := rfl

lemma pullbackMap_comp_proj (f : Y ⟶ X) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    pullbackMap f γ hγ_norm hγ_cocycle ≫ proj γ hγ_norm hγ_cocycle =
      proj (cochainPullback f 2 γ) _ _ ≫ f := rfl

/-- Pullback square identifying `twistedProduct Y A (cochainPullback f 2 γ)` with the pullback. -/
theorem pullbackIsPullback (f : Y ⟶ X) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    IsPullback (pullbackMap f γ hγ_norm hγ_cocycle)
      (proj (cochainPullback f 2 γ) (isNormalizedCochain_cochainPullback f hγ_norm)
        (by rw [← cochainPullback_coboundary, hγ_cocycle, map_zero]))
      (proj γ hγ_norm hγ_cocycle) f :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (pullbackMap_comp_proj f γ _ _)
    (fun s ↦
      { app n := ↾fun w ↦ ((s.fst.app n w).1, s.snd.app n w)
        naturality n m φ := by
          apply ConcreteCategory.hom_ext; intro w
          have hfst : (s.fst.app m (s.pt.map φ w)).1 =
              twistMap γ φ.unop (s.fst.app n w).2 +
                (nerveAddGroup.{u} A).map φ (s.fst.app n w).1 :=
            congrArg Prod.fst (NatTrans.naturality_apply s.fst φ w)
          have hsnd : s.snd.app m (s.pt.map φ w) = Y.map φ (s.snd.app n w) :=
            NatTrans.naturality_apply s.snd φ w
          have hcond : (s.fst.app n w).2 = f.app n (s.snd.app n w) := by
            simpa [proj_app] using ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) w
          refine Prod.ext ?_ hsnd
          change (s.fst.app m (s.pt.map φ w)).1 =
            twistMap (cochainPullback f 2 γ) φ.unop (s.snd.app n w) +
              (nerveAddGroup.{u} A).map φ (s.fst.app n w).1
          rw [hfst, hcond]; congr 1; apply nerveAddGroup.ext_eval; intro i j hij
          simp only [twistMap_eval, cochainPullback_apply, NatTrans.naturality_apply] })
    (fun s ↦ by
      ext n w; refine Prod.ext rfl ?_; change f.app n (s.snd.app n w) = (s.fst.app n w).2
      simpa [proj_app] using (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) w).symm)
    (fun _ ↦ by ext n w; rfl)
    (fun s m hm₁ hm₂ ↦ by
      ext n w
      have h₁ : (m.app n w).1 = (s.fst.app n w).1 :=
        congrArg Prod.fst (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ n) w)
      have h₂ : (m.app n w).2 = s.snd.app n w := by
        simpa [proj_app] using ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ n) w
      exact Prod.ext h₁ h₂))

/-- Canonical isomorphism `pullback (proj γ ...) f ≅ twistedProduct Y A (cochainPullback f 2 γ)`. -/
noncomputable def pullbackIso (f : Y ⟶ X) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    Limits.pullback (proj γ hγ_norm hγ_cocycle) f ≅
      twistedProduct Y A (cochainPullback f 2 γ) (isNormalizedCochain_cochainPullback f hγ_norm)
        (by rw [← cochainPullback_coboundary, hγ_cocycle, map_zero]) :=
  (pullbackIsPullback f γ hγ_norm hγ_cocycle).isoPullback.symm

lemma pullbackIso_hom_comp_proj (f : Y ⟶ X) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    (pullbackIso f γ hγ_norm hγ_cocycle).hom ≫ proj (cochainPullback f 2 γ) _ _ =
      Limits.pullback.snd (proj γ hγ_norm hγ_cocycle) f :=
  (pullbackIsPullback f γ hγ_norm hγ_cocycle).isoPullback_inv_snd

/-- The `NA`-simplex attached to a `1`-cochain `α` and `x : X _⦋n⦌` with potential `k ↦ α(0, k)`. -/
def cochainOneSimplex (α : Cochain X A 1) {n : ℕ} (x : X _⦋n⦌) : (nerveAddGroup.{u} A) _⦋n⦌ :=
  nerveAddGroup.ofPotential fun k : Fin (n + 1) ↦
    α (X.map (SimplexCategory.mkOfLe (0 : Fin (n + 1)) k (Fin.zero_le k)).op x)

@[simp]
lemma cochainOneSimplex_eval (α : Cochain X A 1) {n : ℕ} (x : X _⦋n⦌) (i j : Fin (n + 1))
    (hij : i ≤ j) : nerveAddGroup.eval (cochainOneSimplex α x) i j hij =
      α (X.map (SimplexCategory.mkOfLe (0 : Fin (n + 1)) j (Fin.zero_le j)).op x) -
      α (X.map (SimplexCategory.mkOfLe (0 : Fin (n + 1)) i (Fin.zero_le i)).op x) := rfl

lemma cochainOneSimplex_sub_map (α : Cochain X A 1) {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m)
    (x : X.obj n) :
    cochainOneSimplex α (X.map φ x) - (nerveAddGroup.{u} A).map φ (cochainOneSimplex α x) =
      twistMap (coboundary α) φ.unop x := by
  apply nerveAddGroup.ext_eval; intro i j hij
  rw [nerveAddGroup.eval_sub, cochainOneSimplex_eval, nerveAddGroup.eval_map,
    cochainOneSimplex_eval, twistMap_eval]
  have hcomp : ∀ k : Fin (m.unop.len + 1),
      X.map (SimplexCategory.mkOfLe (0 : Fin (m.unop.len + 1)) k (Fin.zero_le k)).op (X.map φ x) =
        X.map (SimplexCategory.mkOfLe (φ.unop.toOrderHom 0) (φ.unop.toOrderHom k)
          (φ.unop.toOrderHom.monotone (Fin.zero_le k))).op x :=
    fun _ ↦ simplexMap_comp _ φ.unop _ (by ext t; fin_cases t <;> rfl) x
  have hcb : ∀ (u t : Fin (n.unop.len + 1)) (hut : u ≤ t),
      coboundary α (X.map (SimplexCategory.mkOfLeComp (0 : Fin (n.unop.len + 1)) u t
        (Fin.zero_le u) hut).op x) =
      α (X.map (SimplexCategory.mkOfLe u t hut).op x) -
      α (X.map (SimplexCategory.mkOfLe 0 t (Fin.zero_le t)).op x) +
      α (X.map (SimplexCategory.mkOfLe 0 u (Fin.zero_le u)).op x) := fun u t hut ↦ by
    rw [coboundary_one_apply]
    have hd0 : X.δ 0 (X.map (SimplexCategory.mkOfLeComp 0 u t (Fin.zero_le u) hut).op x) =
        X.map (SimplexCategory.mkOfLe u t hut).op x :=
      simplexMap_comp (SimplexCategory.δ 0) _ _ (by ext r; fin_cases r <;> rfl) x
    have hd1 : X.δ 1 (X.map (SimplexCategory.mkOfLeComp 0 u t (Fin.zero_le u) hut).op x) =
        X.map (SimplexCategory.mkOfLe 0 t (Fin.zero_le t)).op x :=
      simplexMap_comp (SimplexCategory.δ 1) _ _ (by ext r; fin_cases r <;> rfl) x
    have hd2 : X.δ 2 (X.map (SimplexCategory.mkOfLeComp 0 u t (Fin.zero_le u) hut).op x) =
        X.map (SimplexCategory.mkOfLe 0 u (Fin.zero_le u)).op x :=
      simplexMap_comp (SimplexCategory.δ 2) _ _ (by ext r; fin_cases r <;> rfl) x
    rw [hd0, hd1, hd2]
  rw [hcomp j, hcomp i, hcb (φ.unop.toOrderHom 0) (φ.unop.toOrderHom j),
    hcb (φ.unop.toOrderHom 0) (φ.unop.toOrderHom i)]; abel

private lemma twistMap_coboundary_add {γ γ' : Cochain X A 2} {α : Cochain X A 1}
    (hα : γ' - γ = coboundary α) {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : X.obj n) :
    cochainOneSimplex α (X.map φ x) + twistMap γ φ.unop x =
      twistMap γ' φ.unop x + (nerveAddGroup.{u} A).map φ (cochainOneSimplex α x) := by
  have hdiff : twistMap γ' φ.unop x - twistMap γ φ.unop x = twistMap (coboundary α) φ.unop x := by
    apply nerveAddGroup.ext_eval; intro i j hij
    rw [nerveAddGroup.eval_sub, twistMap_eval, twistMap_eval, twistMap_eval, ← hα]
    change (γ' _ - γ' _) - (γ _ - γ _) = (γ' _ - γ _) - (γ' _ - γ _); abel
  exact sub_eq_sub_iff_add_eq_add.mp ((cochainOneSimplex_sub_map α φ x).trans hdiff.symm)

/-- If `γ' - γ = coboundary α`, then `twistedProduct X A γ ≅ twistedProduct X A γ'` over `X`. -/
def isoOfCoboundary {γ γ' : Cochain X A 2} (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) (hγ'_norm : IsNormalizedCochain γ')
    (hγ'_cocycle : coboundary γ' = 0) (α : Cochain X A 1) (hα : γ' - γ = coboundary α) :
    twistedProduct X A γ hγ_norm hγ_cocycle ≅ twistedProduct X A γ' hγ'_norm hγ'_cocycle where
  hom :=
    { app n := ↾fun p ↦ (p.1 + cochainOneSimplex α p.2, p.2)
      naturality n m φ := by
        apply ConcreteCategory.hom_ext; intro p; refine Prod.ext ?_ rfl
        have hsum := twistMap_coboundary_add hα φ p.2
        change twistMap γ φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1 +
            cochainOneSimplex α (X.map φ p.2) =
          twistMap γ' φ.unop p.2 + (nerveAddGroup.{u} A).map φ (p.1 + cochainOneSimplex α p.2)
        rw [nerveAddGroup.map_add, show twistMap γ φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1 +
            cochainOneSimplex α (X.map φ p.2) =
          (cochainOneSimplex α (X.map φ p.2) + twistMap γ φ.unop p.2) +
            (nerveAddGroup.{u} A).map φ p.1 by abel, hsum]; abel }
  inv :=
    { app n := ↾fun p ↦ (p.1 - cochainOneSimplex α p.2, p.2)
      naturality n m φ := by
        apply ConcreteCategory.hom_ext; intro p; refine Prod.ext ?_ rfl
        have hsum := twistMap_coboundary_add hα φ p.2
        change twistMap γ' φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1 -
            cochainOneSimplex α (X.map φ p.2) =
          twistMap γ φ.unop p.2 + (nerveAddGroup.{u} A).map φ (p.1 - cochainOneSimplex α p.2)
        rw [nerveAddGroup.map_sub]; apply sub_eq_of_eq_add
        rw [show twistMap γ' φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1 =
          (twistMap γ' φ.unop p.2 + (nerveAddGroup.{u} A).map φ (cochainOneSimplex α p.2)) +
            ((nerveAddGroup.{u} A).map φ p.1 -
              (nerveAddGroup.{u} A).map φ (cochainOneSimplex α p.2)) by abel, ← hsum]; abel }
  hom_inv_id := by ext n p; exact Prod.ext (add_sub_cancel_right p.1 _) rfl
  inv_hom_id := by ext n p; exact Prod.ext (sub_add_cancel p.1 _) rfl

@[simp]
lemma isoOfCoboundary_hom_app {γ γ' : Cochain X A 2} (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) (hγ'_norm : IsNormalizedCochain γ')
    (hγ'_cocycle : coboundary γ' = 0) (α : Cochain X A 1) (hα : γ' - γ = coboundary α)
    (n : SimplexCategoryᵒᵖ) (p : (twistedProduct X A γ hγ_norm hγ_cocycle).obj n) :
    (isoOfCoboundary hγ_norm hγ_cocycle hγ'_norm hγ'_cocycle α hα).hom.app n p =
      (p.1 + cochainOneSimplex α p.2, p.2) := rfl

lemma isoOfCoboundary_hom_comp_proj {γ γ' : Cochain X A 2} (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) (hγ'_norm : IsNormalizedCochain γ')
    (hγ'_cocycle : coboundary γ' = 0) (α : Cochain X A 1) (hα : γ' - γ = coboundary α) :
    (isoOfCoboundary hγ_norm hγ_cocycle hγ'_norm hγ'_cocycle α hα).hom ≫
      proj γ' hγ'_norm hγ'_cocycle = proj γ hγ_norm hγ_cocycle := rfl

lemma isoOfCoboundary_act {γ γ' : Cochain X A 2} (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) (hγ'_norm : IsNormalizedCochain γ')
    (hγ'_cocycle : coboundary γ' = 0) (α : Cochain X A 1) (hα : γ' - γ = coboundary α)
    (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{u} A).obj n)
    (p : (twistedProduct X A γ hγ_norm hγ_cocycle).obj n) :
    (isoOfCoboundary hγ_norm hγ_cocycle hγ'_norm hγ'_cocycle α hα).hom.app n (act n a p) =
      act n a ((isoOfCoboundary hγ_norm hγ_cocycle hγ'_norm hγ'_cocycle α hα).hom.app n p) :=
  Prod.ext (add_assoc a p.1 (cochainOneSimplex α p.2)) rfl

lemma isNormalizedCochain_of_coboundary_normalized {α : Cochain X A 1}
    (h : IsNormalizedCochain (coboundary α)) : IsNormalizedCochain α := by
  rw [isNormalizedCochain_one_iff]; intro v
  have h0 := h _ (X.σ_mem_degenerate 0 (X.σ 0 v)); rw [coboundary_one_apply] at h0
  have hd0 : X.δ 0 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := X.δ_comp_σ_self_apply (0 : Fin 2) _
  have hd1 : X.δ 1 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := X.δ_comp_σ_succ_apply (0 : Fin 2) _
  have hd2 : X.δ 2 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := by
    have hσ := X.σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl v
    change X.σ 0 (X.σ 0 v) = X.σ 1 (X.σ 0 v) at hσ
    rw [hσ]; exact X.δ_comp_σ_succ_apply (1 : Fin 2) _
  rw [hd0, hd1, hd2, sub_self, zero_add] at h0; exact h0

private lemma section_fst_eq_cochainOneSimplex {γ : Cochain X A 2} (hγ_norm : IsNormalizedCochain γ)
    {hγ_cocycle : coboundary γ = 0} (s : X ⟶ twistedProduct X A γ hγ_norm hγ_cocycle)
    (hs : s ≫ proj γ hγ_norm hγ_cocycle = 𝟙 X) {n : ℕ} (x : X _⦋n⦌) :
    (s.app (op ⦋n⦌) x).1 =
      cochainOneSimplex (fun e ↦ nerveAddGroup.edgeEquiv (s.app (op ⦋1⦌) e).1) x := by
  apply nerveAddGroup.ext_eval; intro i j hij
  rw [nerveAddGroup.eval_eq_sub_zero, cochainOneSimplex_eval]
  have h0k : ∀ k : Fin (n + 1),
      nerveAddGroup.eval (s.app (op ⦋n⦌) x).1 0 k (Fin.zero_le k) =
        nerveAddGroup.edgeEquiv (s.app (op ⦋1⦌)
          (X.map (SimplexCategory.mkOfLe (0 : Fin (n + 1)) k (Fin.zero_le k)).op x)).1 := fun k ↦ by
    let ψ : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe 0 k (Fin.zero_le k)
    have hnat := congrArg Prod.fst (ConcreteCategory.congr_hom (s.naturality ψ.op) x)
    have hsec : (s.app (op ⦋n⦌) x).2 = x := by
      simpa [proj_app] using ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋n⦌)) x
    change (s.app (op ⦋1⦌) (X.map ψ.op x)).1 =
      twistMap γ ψ (s.app (op ⦋n⦌) x).2 +
        (nerveAddGroup.{u} A).map ψ.op (s.app (op ⦋n⦌) x).1 at hnat
    rw [hsec, twistMap_eq_zero_of_map_zero hγ_norm ψ rfl x, zero_add] at hnat
    exact (congrArg (fun a ↦ nerveAddGroup.eval a 0 1 (by decide)) hnat).symm
  rw [h0k j, h0k i]

/-- Sections `s : X ⟶ twistedProduct X A γ` of `proj` are in bijection with normalized
`1`-cochains `α` satisfying `coboundary α = γ`. -/
def sectionEquiv (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    {s : X ⟶ twistedProduct X A γ hγ_norm hγ_cocycle // s ≫ proj γ hγ_norm hγ_cocycle = 𝟙 X} ≃
    {α : normalizedCochainSubgroup X A 1 // coboundary α.1 = γ} where
  toFun s :=
    let α : Cochain X A 1 := fun e ↦ nerveAddGroup.edgeEquiv (s.1.app (op ⦋1⦌) e).1
    have hcb : coboundary α = γ := by
      funext τ
      have hsec : (s.1.app (op ⦋2⦌) τ).2 = τ := by
        simpa [proj_app] using ConcreteCategory.congr_hom (NatTrans.congr_app s.2 (op ⦋2⦌)) τ
      have hnat := congrArg Prod.fst
        (ConcreteCategory.congr_hom (s.1.naturality (SimplexCategory.δ (0 : Fin 3)).op) τ)
      change (s.1.app (op ⦋1⦌) (X.δ 0 τ)).1 =
        twistingFunc γ (s.1.app (op ⦋2⦌) τ).2 +
          (nerveAddGroup.{u} A).δ 0 (s.1.app (op ⦋2⦌) τ).1 at hnat
      rw [hsec, twistingFunc_two hγ_norm τ, section_fst_eq_cochainOneSimplex hγ_norm s.1 s.2 τ]
        at hnat
      have hev := congrArg nerveAddGroup.edgeEquiv hnat
      simp only [map_add, AddEquiv.apply_symm_apply] at hev
      have hd0 : nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 0 (cochainOneSimplex α τ)) =
          α (X.δ 1 τ) - α (X.δ 2 τ) := by
        change nerveAddGroup.eval (cochainOneSimplex α τ) 1 2 (by decide) = _
        rw [cochainOneSimplex_eval,
          show SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide) =
            SimplexCategory.δ (1 : Fin 3) from by ext k; fin_cases k <;> rfl,
          show SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide) =
            SimplexCategory.δ (2 : Fin 3) from by ext k; fin_cases k <;> rfl]; rfl
      rw [hd0] at hev; rw [coboundary_one_apply]
      have hev' : α (X.δ 0 τ) = γ τ + (α (X.δ 1 τ) - α (X.δ 2 τ)) := hev
      rw [hev']; abel
    ⟨⟨α, isNormalizedCochain_of_coboundary_normalized (hcb ▸ hγ_norm)⟩, hcb⟩
  invFun α :=
    ⟨{ app n := ↾fun x ↦ (cochainOneSimplex α.1.1 x, x)
       naturality n m φ := by
         apply ConcreteCategory.hom_ext; intro x; refine Prod.ext ?_ rfl
         change cochainOneSimplex α.1.1 (X.map φ x) =
           twistMap γ φ.unop x + (nerveAddGroup.{u} A).map φ (cochainOneSimplex α.1.1 x)
         have hsub := cochainOneSimplex_sub_map α.1.1 φ x
         rw [α.2] at hsub; rw [← hsub]; abel },
     by ext n x; rfl⟩
  left_inv s := by
    apply Subtype.ext; ext ⟨n⟩ x
    have hsec : (s.1.app (op n) x).2 = x := by
      simpa [proj_app] using ConcreteCategory.congr_hom (NatTrans.congr_app s.2 (op n)) x
    exact Prod.ext (section_fst_eq_cochainOneSimplex hγ_norm s.1 s.2 x).symm hsec.symm
  right_inv α := by
    apply Subtype.ext; apply Subtype.ext; funext e
    change nerveAddGroup.eval (cochainOneSimplex α.1.1 e) 0 1 (by decide) = α.1.1 e
    rw [cochainOneSimplex_eval,
      show SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl,
      op_id, X.map_id,
      show SimplexCategory.mkOfLe (0 : Fin 2) 0 le_rfl =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by
          ext k; fin_cases k <;> rfl, op_comp, Functor.map_comp]
    have hnorm := (isNormalizedCochain_one_iff α.1.1).mp α.1.2
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)
    change α.1.1 e - α.1.1 (X.σ 0 (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)) = α.1.1 e
    rw [hnorm, sub_zero]

/-- `proj : twistedProduct X A γ ⟶ X` admits a section iff `[γ] = 0` in `NormalizedCohomology`. -/
theorem exists_section_iff (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    (∃ s : X ⟶ twistedProduct X A γ hγ_norm hγ_cocycle, s ≫ proj γ hγ_norm hγ_cocycle = 𝟙 X) ↔
      normalizedCohomologyMk (X := X) (A := A)
        ⟨⟨γ, hγ_norm⟩, (mem_normalizedCocycleSubgroup_iff).mpr hγ_cocycle⟩ = 0 := by
  rw [normalizedCohomologyMk_eq_zero_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨(sectionEquiv γ hγ_norm hγ_cocycle ⟨s, hs⟩).1,
      Subtype.ext (sectionEquiv γ hγ_norm hγ_cocycle ⟨s, hs⟩).2⟩,
    fun ⟨α, hα⟩ ↦ ⟨((sectionEquiv γ hγ_norm hγ_cocycle).symm ⟨α, congrArg Subtype.val hα⟩).1,
      ((sectionEquiv γ hγ_norm hγ_cocycle).symm ⟨α, congrArg Subtype.val hα⟩).2⟩⟩

/-- The set of sections of `proj : X_γ ⟶ X` is a torsor for `normalizedCocycleSubgroup X A 1`. -/
theorem section_torsor (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0)
    (s₁ s₂ : {s : X ⟶ twistedProduct X A γ hγ_norm hγ_cocycle //
      s ≫ proj γ hγ_norm hγ_cocycle = 𝟙 X}) :
    ∃! c : normalizedCocycleSubgroup X A 1,
      ((sectionEquiv γ hγ_norm hγ_cocycle s₂).1 : normalizedCochainSubgroup X A 1) =
        c.1 + (sectionEquiv γ hγ_norm hγ_cocycle s₁).1 := by
  let α₁ := sectionEquiv γ hγ_norm hγ_cocycle s₁; let α₂ := sectionEquiv γ hγ_norm hγ_cocycle s₂
  have hc_mem : α₂.1 - α₁.1 ∈ normalizedCocycleSubgroup X A 1 := by
    rw [mem_normalizedCocycleSubgroup_iff]
    change coboundary (α₂.1.1 - α₁.1.1) = 0; rw [map_sub, α₂.2, α₁.2, sub_self]
  exact ⟨⟨α₂.1 - α₁.1, hc_mem⟩, by simp [α₁, α₂],
    fun _ hc ↦ Subtype.ext (eq_sub_of_add_eq hc.symm)⟩

end twistedProduct
end TwistingAndProduct

section FundamentalGroup

namespace twistedProduct

variable {X : SSet.{u}} {A : Type u} [AddCommGroup A]

/-- Shorthand for the generator `pi1.of (edgeEquiv.symm a, e)` of `pi1 (twistedProduct X A γ)`. -/
def pi1Gen (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0)
    (a : A) (e : X _⦋1⦌) : pi1 (twistedProduct X A γ hγ_norm hγ_cocycle) :=
  pi1.of (X := twistedProduct X A γ hγ_norm hγ_cocycle) (nerveAddGroup.edgeEquiv.symm a, e)

/-- The fundamental `2`-simplex relation in `pi1 (twistedProduct X A γ)`. -/
lemma pi1Gen_rel {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (a₀ a₁ : A) (τ : X _⦋2⦌) :
    pi1Gen γ hγ_norm hγ_cocycle (γ τ + a₁) (X.δ 0 τ) *
      pi1Gen γ hγ_norm hγ_cocycle a₀ (X.δ 2 τ) =
      pi1Gen γ hγ_norm hγ_cocycle (a₀ + a₁) (X.δ 1 τ) := by
  let T := twistedProduct X A γ hγ_norm hγ_cocycle
  have hrel := pi1.of_δ_zero_mul_δ_two (X := T) (nerveAddGroup.mk₂ a₀ a₁, τ)
  have h0 : T.δ 0 (nerveAddGroup.mk₂ a₀ a₁, τ) =
      (nerveAddGroup.edgeEquiv.symm (γ τ + a₁), X.δ 0 τ) := by
    rw [δ_zero_apply, twistingFunc_two hγ_norm τ, nerveAddGroup.δ₀_mk₂, ← map_add]
  have h2 : T.δ (1 : Fin 2).succ (nerveAddGroup.mk₂ a₀ a₁, τ) =
      (nerveAddGroup.edgeEquiv.symm a₀, X.δ 2 τ) := by
    rw [δ_succ_apply]; exact Prod.ext (nerveAddGroup.δ₂_mk₂ a₀ a₁) rfl
  have h1 : T.δ (0 : Fin 2).succ (nerveAddGroup.mk₂ a₀ a₁, τ) =
      (nerveAddGroup.edgeEquiv.symm (a₀ + a₁), X.δ 1 τ) := by
    rw [δ_succ_apply]; exact Prod.ext (nerveAddGroup.δ₁_mk₂ a₀ a₁) rfl
  rw [h0] at hrel; change pi1.of _ * pi1.of (T.δ (1 : Fin 2).succ _) =
    pi1.of (T.δ (0 : Fin 2).succ _) at hrel; rw [h2, h1] at hrel; exact hrel

lemma pi1Gen_eq_mul_src {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (a : A) (e : X _⦋1⦌) :
    pi1Gen γ hγ_norm hγ_cocycle 0 e * pi1Gen γ hγ_norm hγ_cocycle a (X.σ 0 (X.δ 1 e)) =
      pi1Gen γ hγ_norm hγ_cocycle a e := by
  have h := pi1Gen_rel (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle) a 0 (X.σ 0 e)
  have hd0 : X.δ 0 (X.σ 0 e) = e := X.δ_comp_σ_self_apply (0 : Fin 2) e
  have hd1 : X.δ 1 (X.σ 0 e) = e := X.δ_comp_σ_succ_apply (0 : Fin 2) e
  have hd2 : X.δ 2 (X.σ 0 e) = X.σ 0 (X.δ 1 e) :=
    X.δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) e
  rw [((isNormalizedCochain_two_iff γ).mp hγ_norm).1 e, zero_add, add_zero, hd0, hd1, hd2] at h
  exact h

lemma pi1Gen_eq_tgt_mul {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (a : A) (e : X _⦋1⦌) :
    pi1Gen γ hγ_norm hγ_cocycle a (X.σ 0 (X.δ 0 e)) * pi1Gen γ hγ_norm hγ_cocycle 0 e =
      pi1Gen γ hγ_norm hγ_cocycle a e := by
  have h := pi1Gen_rel (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle) 0 a (X.σ 1 e)
  have hd0 : X.δ 0 (X.σ 1 e) = X.σ 0 (X.δ 0 e) :=
    X.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e
  have hd1 : X.δ 1 (X.σ 1 e) = e := X.δ_comp_σ_self_apply (1 : Fin 2) e
  have hd2 : X.δ 2 (X.σ 1 e) = e := X.δ_comp_σ_succ_apply (1 : Fin 2) e
  rw [((isNormalizedCochain_two_iff γ).mp hγ_norm).2 e, zero_add, hd0, hd1, hd2] at h; exact h

/-- Edge-conjugation identity in `pi1 (twistedProduct X A γ)`. -/
theorem conj_fiber_eq {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (a : A) (e : X _⦋1⦌) :
    pi1Gen γ hγ_norm hγ_cocycle a (X.σ 0 (X.δ 0 e)) =
      pi1Gen γ hγ_norm hγ_cocycle 0 e * pi1Gen γ hγ_norm hγ_cocycle a (X.σ 0 (X.δ 1 e)) *
        (pi1Gen γ hγ_norm hγ_cocycle 0 e)⁻¹ :=
  eq_mul_inv_of_mul_eq ((pi1Gen_eq_tgt_mul a e).trans (pi1Gen_eq_mul_src a e).symm)

/-- The canonical fiber homomorphism `Multiplicative A →* pi1 (twistedProduct X A γ)` at `x₀`. -/
def centralHom (x₀ : X _⦋0⦌) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    Multiplicative A →* pi1 (twistedProduct X A γ hγ_norm hγ_cocycle) where
  toFun a := pi1Gen γ hγ_norm hγ_cocycle (Multiplicative.toAdd a) (X.σ 0 x₀)
  map_one' := by
    let T := twistedProduct X A γ hγ_norm hγ_cocycle
    have hσ : T.σ 0 ((0 : (nerveAddGroup.{u} A) _⦋0⦌), x₀) =
        (nerveAddGroup.edgeEquiv.symm 0, X.σ 0 x₀) := by rw [σ_apply, nerveAddGroup.σ_zero_zero]
    change pi1.of (X := T) (nerveAddGroup.edgeEquiv.symm 0, X.σ 0 x₀) = 1
    rw [← hσ]; exact pi1.of_σ_zero (X := T) (0, x₀)
  map_mul' a b := by
    have h := pi1Gen_rel (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle)
      (Multiplicative.toAdd b) (Multiplicative.toAdd a) (X.σ 0 (X.σ 0 x₀))
    have hd0 : X.δ 0 (X.σ 0 (X.σ 0 x₀)) = X.σ 0 x₀ := X.δ_comp_σ_self_apply (0 : Fin 2) _
    have hd1 : X.δ 1 (X.σ 0 (X.σ 0 x₀)) = X.σ 0 x₀ := X.δ_comp_σ_succ_apply (0 : Fin 2) _
    have hd2 : X.δ 2 (X.σ 0 (X.σ 0 x₀)) = X.σ 0 x₀ := by
      have hσ := X.σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl x₀
      change X.σ 0 (X.σ 0 x₀) = X.σ 1 (X.σ 0 x₀) at hσ
      rw [hσ]; exact X.δ_comp_σ_succ_apply (1 : Fin 2) _
    rw [((isNormalizedCochain_two_iff γ).mp hγ_norm).1 _, zero_add, hd0, hd1, hd2,
      add_comm (Multiplicative.toAdd b)] at h; exact h.symm

@[simp]
lemma centralHom_apply {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (x₀ : X _⦋0⦌) (a : Multiplicative A) :
    centralHom x₀ γ hγ_norm hγ_cocycle a =
      pi1Gen γ hγ_norm hγ_cocycle (Multiplicative.toAdd a) (X.σ 0 x₀) := rfl

/-- When `X` is `0`-reduced (`Subsingleton (X _⦋0⦌)`), the image of `centralHom x₀` is central. -/
theorem centralHom_mem_center {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} [Subsingleton (X _⦋0⦌)] (x₀ : X _⦋0⦌)
    (a : Multiplicative A) :
    centralHom x₀ γ hγ_norm hγ_cocycle a ∈
      Subgroup.center (pi1 (twistedProduct X A γ hγ_norm hγ_cocycle)) := by
  rw [Subgroup.mem_center_iff]; intro g
  let T := twistedProduct X A γ hγ_norm hγ_cocycle
  let z : pi1 T := centralHom x₀ γ hγ_norm hγ_cocycle a
  let q : FreeGroup (T _⦋1⦌) →* pi1 T := QuotientGroup.mk' (Subgroup.normalClosure (pi1Rels T))
  refine QuotientGroup.induction_on g fun w ↦ ?_; change q w * z = z * q w
  induction w using FreeGroup.induction_on with
  | one => rw [map_one, one_mul, mul_one]
  | of p =>
      rcases p with ⟨b, e⟩; let b' : A := nerveAddGroup.edgeEquiv b
      change pi1.of (X := T) (b, e) * z = z * pi1.of (X := T) (b, e)
      rw [← nerveAddGroup.edgeEquiv.symm_apply_apply b]
      have h0e : X.δ 0 e = x₀ := Subsingleton.elim _ _
      have h1e : X.δ 1 e = x₀ := Subsingleton.elim _ _
      have hdecomp : pi1Gen γ hγ_norm hγ_cocycle b' e =
          pi1Gen γ hγ_norm hγ_cocycle 0 e *
            centralHom x₀ γ hγ_norm hγ_cocycle (Multiplicative.ofAdd b') := by
        have h := pi1Gen_eq_mul_src (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle) b' e
        rw [h1e] at h; exact h.symm
      have hcomm0 : pi1Gen γ hγ_norm hγ_cocycle 0 e * z = z * pi1Gen γ hγ_norm hγ_cocycle 0 e := by
        have h1 := pi1Gen_eq_mul_src (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle)
          (Multiplicative.toAdd a) e
        have h2 := pi1Gen_eq_tgt_mul (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle)
          (Multiplicative.toAdd a) e
        rw [h1e] at h1; rw [h0e] at h2; exact h1.trans h2.symm
      have hcommA : centralHom x₀ γ hγ_norm hγ_cocycle (Multiplicative.ofAdd b') * z =
          z * centralHom x₀ γ hγ_norm hγ_cocycle (Multiplicative.ofAdd b') := by
        change centralHom x₀ γ hγ_norm hγ_cocycle _ * centralHom x₀ γ hγ_norm hγ_cocycle a =
          centralHom x₀ γ hγ_norm hγ_cocycle a * centralHom x₀ γ hγ_norm hγ_cocycle _
        rw [← map_mul, ← map_mul, mul_comm]
      change pi1Gen γ hγ_norm hγ_cocycle b' e * z = z * pi1Gen γ hγ_norm hγ_cocycle b' e
      rw [hdecomp, mul_assoc, hcommA, ← mul_assoc, hcomm0, mul_assoc]
  | inv_of p hp =>
      rw [map_inv]
      calc (q (FreeGroup.of p))⁻¹ * z
          = (q (FreeGroup.of p))⁻¹ * (z * q (FreeGroup.of p)) * (q (FreeGroup.of p))⁻¹ := by
              rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
        _ = (q (FreeGroup.of p))⁻¹ * (q (FreeGroup.of p) * z) * (q (FreeGroup.of p))⁻¹ := by rw [hp]
        _ = z * (q (FreeGroup.of p))⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- Twisted `2`-simplex relation in `pi1 (twistedProduct X A γ)` for `0`-reduced `X`. -/
theorem pi1_twisted_rel {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} [Subsingleton (X _⦋0⦌)] (x₀ : X _⦋0⦌) (τ : X _⦋2⦌) :
    centralHom x₀ γ hγ_norm hγ_cocycle (Multiplicative.ofAdd (γ τ)) *
      pi1Gen γ hγ_norm hγ_cocycle 0 (X.δ 0 τ) * pi1Gen γ hγ_norm hγ_cocycle 0 (X.δ 2 τ) =
      pi1Gen γ hγ_norm hγ_cocycle 0 (X.δ 1 τ) := by
  have hrel := pi1Gen_rel (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle) 0 0 τ
  have hfac := pi1Gen_eq_tgt_mul (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle)
    (γ τ) (X.δ 0 τ)
  rw [add_zero, add_zero] at hrel
  rw [show X.δ 0 (X.δ 0 τ) = x₀ from Subsingleton.elim _ _] at hfac; rw [← hfac] at hrel; exact hrel

end twistedProduct
end FundamentalGroup

section Witnesses

/-- The canonical nontrivial normalized `2`-cocycle on `N(ZMod 2)` with coefficients in `ZMod 2`. -/
def zmodTwoNontrivialCocycle : Cochain (nerveAddGroup.{0} (ZMod 2)) (ZMod 2) 2 :=
  fun τ ↦ if nerveAddGroup.eval τ 0 1 (by decide) = 1 ∧ nerveAddGroup.eval τ 1 2 (by decide) = 1
    then 1 else 0

lemma isNormalizedCochain_zmodTwoNontrivialCocycle :
    IsNormalizedCochain zmodTwoNontrivialCocycle := by
  rw [isNormalizedCochain_two_iff]; constructor <;> intro e
  · have h0 : nerveAddGroup.eval ((nerveAddGroup.{0} (ZMod 2)).σ 0 e) 0 1 (by decide) = 0 := by
      rw [nerveAddGroup.eval_σ]; exact nerveAddGroup.eval_self e 0
    simp [zmodTwoNontrivialCocycle, h0]
  · have h1 : nerveAddGroup.eval ((nerveAddGroup.{0} (ZMod 2)).σ 1 e) 1 2 (by decide) = 0 := by
      rw [nerveAddGroup.eval_σ]; exact nerveAddGroup.eval_self e 1
    simp [zmodTwoNontrivialCocycle, h1]

private lemma zmodTwo_cocycle_aux (a b c : ZMod 2) :
    ((if b = 1 ∧ c = 1 then (1 : ZMod 2) else 0) - (if a + b = 1 ∧ c = 1 then 1 else 0) +
      (if a = 1 ∧ b + c = 1 then 1 else 0) - (if a = 1 ∧ b = 1 then 1 else 0)) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma coboundary_zmodTwoNontrivialCocycle : coboundary zmodTwoNontrivialCocycle = 0 := by
  funext σ; rw [coboundary_two_apply]
  have hab := (nerveAddGroup.eval_add σ (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2))
  have hbc := (nerveAddGroup.eval_add σ (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3))
  change ((if nerveAddGroup.eval σ 1 2 (by decide) = 1 ∧
        nerveAddGroup.eval σ 2 3 (by decide) = 1 then (1 : ZMod 2) else 0) -
      (if nerveAddGroup.eval σ 0 2 (by decide) = 1 ∧
        nerveAddGroup.eval σ 2 3 (by decide) = 1 then 1 else 0) +
      (if nerveAddGroup.eval σ 0 1 (by decide) = 1 ∧
        nerveAddGroup.eval σ 1 3 (by decide) = 1 then 1 else 0) -
      (if nerveAddGroup.eval σ 0 1 (by decide) = 1 ∧
        nerveAddGroup.eval σ 1 2 (by decide) = 1 then 1 else 0)) = 0
  rw [← hab, ← hbc]; exact zmodTwo_cocycle_aux _ _ _

/-- Lift `(a, b) : ZMod 2 × ZMod 2` to `2 * a + b : ZMod 4`. -/
def zmodFourLift (a b : ZMod 2) : ZMod 4 := 2 * (a.val : ZMod 4) + (b.val : ZMod 4)

private lemma zmodFourLift_rel (a₀ a₁ b₀ b₁ : ZMod 2) :
    zmodFourLift ((if b₀ = 1 ∧ b₁ = 1 then 1 else 0) + a₁) b₁ + zmodFourLift a₀ b₀ =
      zmodFourLift (a₀ + a₁) (b₀ + b₁) := by
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b₀ <;> fin_cases b₁ <;> decide

/-- Positive witness:
`pi1 (twistedProduct N(ZMod 2) (ZMod 2) 0) ≃* Multiplicative (ZMod 2 × ZMod 2)`. -/
def twistedProduct.pi1ZModTwoTrivialIso :
    pi1 (twistedProduct (nerveAddGroup.{0} (ZMod 2)) (ZMod 2) 0
      isNormalizedCochain_zero (map_zero _)) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  let T := twistedProduct (nerveAddGroup.{0} (ZMod 2)) (ZMod 2) 0
    isNormalizedCochain_zero (map_zero _)
  let toProd : pi1 T →* Multiplicative (ZMod 2 × ZMod 2) :=
    pi1.lift (X := T) (fun p ↦ Multiplicative.ofAdd
      (nerveAddGroup.edgeEquiv p.1, nerveAddGroup.edgeEquiv p.2)) fun τ ↦ by
      have h0 : nerveAddGroup.edgeEquiv (T.δ 0 τ).1 = nerveAddGroup.eval τ.1 1 2 (by decide) := by
        change nerveAddGroup.eval (twistingFunc (0 : Cochain _ _ 2) τ.2 +
          (nerveAddGroup.{0} (ZMod 2)).δ 0 τ.1) 0 1 (by decide) = _
        rw [twistingFunc_two isNormalizedCochain_zero τ.2,
          show (0 : Cochain (nerveAddGroup.{0} (ZMod 2)) (ZMod 2) 2) τ.2 = 0 from rfl,
          map_zero, zero_add]; rfl
      have h1 : nerveAddGroup.edgeEquiv (T.δ 1 τ).1 = nerveAddGroup.eval τ.1 0 2 (by decide) := by
        rw [show T.δ 1 τ = T.δ (0 : Fin 2).succ (τ.1, τ.2) from rfl, twistedProduct.δ_succ_apply]
        rfl
      have h2 : nerveAddGroup.edgeEquiv (T.δ 2 τ).1 = nerveAddGroup.eval τ.1 0 1 (by decide) := by
        rw [show T.δ 2 τ = T.δ (1 : Fin 2).succ (τ.1, τ.2) from rfl, twistedProduct.δ_succ_apply]
        rfl
      rw [← ofAdd_add]; congr 1; refine Prod.ext ?_ ?_
      · change nerveAddGroup.edgeEquiv (T.δ 0 τ).1 + nerveAddGroup.edgeEquiv (T.δ 2 τ).1 =
          nerveAddGroup.edgeEquiv (T.δ 1 τ).1
        rw [h0, h1, h2, add_comm, nerveAddGroup.eval_add]
      · change nerveAddGroup.eval τ.2 1 2 (by decide) + nerveAddGroup.eval τ.2 0 1 (by decide) =
          nerveAddGroup.eval τ.2 0 2 (by decide)
        rw [add_comm, nerveAddGroup.eval_add]
  let fromProd : Multiplicative (ZMod 2 × ZMod 2) →* pi1 T :=
    { toFun := fun p ↦ twistedProduct.pi1Gen 0 isNormalizedCochain_zero (map_zero _)
        (Multiplicative.toAdd p).1 (nerveAddGroup.edgeEquiv.symm (Multiplicative.toAdd p).2)
      map_one' := by
        have hσ : T.σ 0 ((0 : (nerveAddGroup.{0} (ZMod 2)) _⦋0⦌),
            (0 : (nerveAddGroup.{0} (ZMod 2)) _⦋0⦌)) =
            (nerveAddGroup.edgeEquiv.symm 0, nerveAddGroup.edgeEquiv.symm 0) := by
          rw [twistedProduct.σ_apply, nerveAddGroup.σ_zero_zero]
        change pi1.of (X := T) (nerveAddGroup.edgeEquiv.symm 0, nerveAddGroup.edgeEquiv.symm 0) = 1
        rw [← hσ]; exact pi1.of_σ_zero (X := T) (0, 0)
      map_mul' := fun p q ↦ by
        rcases h1 : Multiplicative.toAdd p with ⟨a₁, b₁⟩
        rcases h2 : Multiplicative.toAdd q with ⟨a₂, b₂⟩
        have h := twistedProduct.pi1Gen_rel
          (γ := (0 : Cochain (nerveAddGroup.{0} (ZMod 2)) (ZMod 2) 2))
          (hγ_norm := isNormalizedCochain_zero) (hγ_cocycle := map_zero _)
          a₂ a₁ (nerveAddGroup.mk₂ b₂ b₁)
        simp only [Pi.zero_apply, zero_add, nerveAddGroup.δ₀_mk₂, nerveAddGroup.δ₁_mk₂,
          nerveAddGroup.δ₂_mk₂] at h
        simp only [toAdd_mul, h1, h2, Prod.fst_add, Prod.snd_add]
        rw [add_comm a₁ a₂, add_comm b₁ b₂]; exact h.symm }
  MonoidHom.toMulEquiv toProd fromProd
    (by
      ext ⟨a, b⟩
      have hto : toProd (pi1.of (X := T) (a, b)) =
          Multiplicative.ofAdd (nerveAddGroup.edgeEquiv a, nerveAddGroup.edgeEquiv b) :=
        pi1.lift_of (X := T) _ _ (a, b)
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hto, fromProd, MonoidHom.coe_mk,
        OneHom.coe_mk, toAdd_ofAdd, twistedProduct.pi1Gen, AddEquiv.symm_apply_apply])
    (by
      apply MonoidHom.ext; intro p
      have hto : toProd (fromProd p) = Multiplicative.ofAdd
          (nerveAddGroup.edgeEquiv (nerveAddGroup.edgeEquiv.symm (Multiplicative.toAdd p).1),
            nerveAddGroup.edgeEquiv (nerveAddGroup.edgeEquiv.symm (Multiplicative.toAdd p).2)) :=
        pi1.lift_of (X := T) _ _ _
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hto, AddEquiv.apply_symm_apply,
        Prod.mk.eta, ofAdd_toAdd])

/-- Separation witness: `pi1 (twistedProduct N(ZMod 2) (ZMod 2) zmodTwoNontrivialCocycle) ≃*
Multiplicative (ZMod 4)`. -/
def twistedProduct.pi1ZModTwoNontrivialIso :
    pi1 (twistedProduct (nerveAddGroup.{0} (ZMod 2)) (ZMod 2) zmodTwoNontrivialCocycle
      isNormalizedCochain_zmodTwoNontrivialCocycle coboundary_zmodTwoNontrivialCocycle) ≃*
    Multiplicative (ZMod 4) :=
  let γ := zmodTwoNontrivialCocycle; let hn := isNormalizedCochain_zmodTwoNontrivialCocycle
  let hc := coboundary_zmodTwoNontrivialCocycle
  let T := twistedProduct (nerveAddGroup.{0} (ZMod 2)) (ZMod 2) γ hn hc
  let g : pi1 T := twistedProduct.pi1Gen γ hn hc 0 (nerveAddGroup.edgeEquiv.symm 1)
  let j : pi1 T := twistedProduct.pi1Gen γ hn hc 1 (nerveAddGroup.edgeEquiv.symm 0)
  have hj1 : j = twistedProduct.centralHom 0 γ hn hc (Multiplicative.ofAdd (1 : ZMod 2)) := by
    rw [twistedProduct.centralHom_apply, nerveAddGroup.σ_zero_zero]; rfl
  have htriv : twistedProduct.pi1Gen γ hn hc 0 (nerveAddGroup.edgeEquiv.symm 0) = 1 := by
    have h1' := (twistedProduct.centralHom 0 γ hn hc).map_one
    rw [twistedProduct.centralHom_apply, nerveAddGroup.σ_zero_zero] at h1'; exact h1'
  have hj2 : j ^ 2 = 1 := by
    rw [hj1, ← map_pow]
    change twistedProduct.centralHom 0 γ hn hc (Multiplicative.ofAdd ((1 : ZMod 2) + 1)) = 1
    rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact map_one _
  have hg2 : g ^ 2 = j := by
    have hrel := twistedProduct.pi1_twisted_rel (γ := γ) (hγ_norm := hn) (hγ_cocycle := hc)
      0 (nerveAddGroup.mk₂ (1 : ZMod 2) 1)
    have h1 : (nerveAddGroup.{0} (ZMod 2)).δ 1 (nerveAddGroup.mk₂ (1 : ZMod 2) 1) =
        nerveAddGroup.edgeEquiv.symm 0 := by
      rw [nerveAddGroup.δ₁_mk₂, show (1 : ZMod 2) + 1 = 0 by decide]
    rw [show γ (nerveAddGroup.mk₂ (1 : ZMod 2) 1) = 1 by decide, nerveAddGroup.δ₀_mk₂,
      nerveAddGroup.δ₂_mk₂, h1, ← hj1, htriv] at hrel
    have hmul : j * g ^ 2 = 1 := by simpa [sq, mul_assoc, g] using hrel
    calc g ^ 2 = j * (j * g ^ 2) := by rw [← mul_assoc, ← sq, hj2, one_mul]
      _ = j := by rw [hmul, mul_one]
  have hg4 : g ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hg2, hj2]
  let toZ4 : pi1 T →* Multiplicative (ZMod 4) :=
    pi1.lift (X := T) (fun p ↦ Multiplicative.ofAdd
      (zmodFourLift (nerveAddGroup.edgeEquiv p.1) (nerveAddGroup.edgeEquiv p.2))) fun τ ↦ by
      have ha12 := (nerveAddGroup.eval_add τ.1 (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2)).symm
      have hb12 := (nerveAddGroup.eval_add τ.2 (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2)).symm
      have h0 : nerveAddGroup.edgeEquiv (T.δ 0 τ).1 =
          γ τ.2 + nerveAddGroup.eval τ.1 1 2 (by decide) := by
        change nerveAddGroup.eval (twistingFunc γ τ.2 +
          (nerveAddGroup.{0} (ZMod 2)).δ 0 τ.1) 0 1 (by decide) = _
        rw [twistingFunc_two hn τ.2]; rfl
      have h1 : nerveAddGroup.edgeEquiv (T.δ 1 τ).1 =
          nerveAddGroup.eval τ.1 0 1 (by decide) + nerveAddGroup.eval τ.1 1 2 (by decide) := by
        rw [show T.δ 1 τ = T.δ (0 : Fin 2).succ (τ.1, τ.2) from rfl, twistedProduct.δ_succ_apply]
        exact ha12
      have h2 : nerveAddGroup.edgeEquiv (T.δ 2 τ).1 = nerveAddGroup.eval τ.1 0 1 (by decide) := by
        rw [show T.δ 2 τ = T.δ (1 : Fin 2).succ (τ.1, τ.2) from rfl, twistedProduct.δ_succ_apply]
        rfl
      rw [← ofAdd_add]; congr 1
      change zmodFourLift (nerveAddGroup.edgeEquiv (T.δ 0 τ).1)
            (nerveAddGroup.eval τ.2 1 2 (by decide)) +
          zmodFourLift (nerveAddGroup.edgeEquiv (T.δ 2 τ).1)
            (nerveAddGroup.eval τ.2 0 1 (by decide)) =
        zmodFourLift (nerveAddGroup.edgeEquiv (T.δ 1 τ).1)
          (nerveAddGroup.eval τ.2 0 2 (by decide))
      rw [h0, h1, h2, hb12]; exact zmodFourLift_rel _ _ _ _
  have hto_of : ∀ a b : (nerveAddGroup.{0} (ZMod 2)) _⦋1⦌, toZ4 (pi1.of (X := T) (a, b)) =
      Multiplicative.ofAdd (zmodFourLift (nerveAddGroup.edgeEquiv a) (nerveAddGroup.edgeEquiv b)) :=
    fun a b ↦ pi1.lift_of (X := T) _ _ (a, b)
  let fromZ4 : Multiplicative (ZMod 4) →* pi1 T :=
    { toFun := fun z ↦ g ^ (Multiplicative.toAdd z).val
      map_one' := by change g ^ (0 : ZMod 4).val = 1; simp
      map_mul' := fun z₁ z₂ ↦ by
        change g ^ ((Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂ : ZMod 4).val) =
          g ^ (Multiplicative.toAdd z₁).val * g ^ (Multiplicative.toAdd z₂).val
        rw [← pow_add, ZMod.val_add]
        let s := (Multiplicative.toAdd z₁).val + (Multiplicative.toAdd z₂).val
        have hmod : 4 * (s / 4) + s % 4 = s := Nat.div_add_mod s 4
        change g ^ (s % 4) = g ^ s; conv_rhs => rw [← hmod]
        rw [pow_add, pow_mul, hg4, one_pow, one_mul] }
  MonoidHom.toMulEquiv toZ4 fromZ4
    (by
      ext ⟨a, b⟩
      have h11 : twistedProduct.pi1Gen γ hn hc 1 (nerveAddGroup.edgeEquiv.symm 1) = j * g := by
        have h := twistedProduct.pi1Gen_eq_tgt_mul (γ := γ) (hγ_norm := hn) (hγ_cocycle := hc)
          1 (nerveAddGroup.edgeEquiv.symm 1)
        rw [show (nerveAddGroup.{0} (ZMod 2)).δ 0 (nerveAddGroup.edgeEquiv.symm 1) = 0 from
          Subsingleton.elim _ _, nerveAddGroup.σ_zero_zero] at h; exact h.symm
      have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hto_of, fromZ4, MonoidHom.coe_mk,
        OneHom.coe_mk, toAdd_ofAdd]
      rw [← nerveAddGroup.edgeEquiv.symm_apply_apply a,
        ← nerveAddGroup.edgeEquiv.symm_apply_apply b]
      generalize nerveAddGroup.edgeEquiv a = a'; generalize nerveAddGroup.edgeEquiv b = b'
      change g ^ (zmodFourLift a' b').val =
        twistedProduct.pi1Gen γ hn hc a' (nerveAddGroup.edgeEquiv.symm b')
      rcases hcases a' with rfl | rfl <;> rcases hcases b' with rfl | rfl
      · rw [show (zmodFourLift 0 0).val = 0 by decide, pow_zero, htriv]
      · rw [show (zmodFourLift 0 1).val = 1 by decide, pow_one]
      · rw [show (zmodFourLift 1 0).val = 2 by decide, hg2]
      · rw [show (zmodFourLift 1 1).val = 2 + 1 by decide, pow_add, pow_one, hg2, h11])
    (by
      apply MonoidHom.ext; intro z
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromZ4, MonoidHom.coe_mk, OneHom.coe_mk,
        map_pow]
      have htg : toZ4 g = Multiplicative.ofAdd (1 : ZMod 4) :=
        (hto_of _ _).trans (by simp only [AddEquiv.apply_symm_apply]; decide)
      rw [htg, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd])

end Witnesses

end SSet
