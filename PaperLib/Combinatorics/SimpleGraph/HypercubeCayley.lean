module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.MultiCayley
public import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Hypercube Cayley Realizations over Elementary Abelian $2$-Groups

This module establishes canonical graph and group isomorphisms between Cayley graphs of elementary
abelian $2$-groups $(\mathbb{Z}/2\mathbb{Z})^n$ and the $n$-dimensional hypercube graph
`SimpleGraph.hypercubeGraph n`:

* `SimpleGraph.zmodTwoEquivBool`: canonical equivalence `ZMod 2 ≃ Bool` mapping `0 ↦ false` and
  `1 ↦ true`, intertwining addition/subtraction on `ZMod 2` with Boolean `xor`.
* Algebraic and generating-set properties (`SimpleGraph.zmodTwo_sq_eq_one`,
  `SimpleGraph.zmodTwo_mul_comm`, `SimpleGraph.zmodTwo_inv_range_eq`,
  `SimpleGraph.zmodTwo_one_notMem_range`, `SimpleGraph.zmodTwo_gen_injective`,
  `SimpleGraph.zmodTwo_ncard_range`, `SimpleGraph.zmodTwoBasisMulEquiv`,
  `SimpleGraph.existsUnique_prod_pow_eq_of_zmodTwo`).
* Graph isomorphisms (`SimpleGraph.mulCayleyZmodTwoIsoHypercubeGraph`,
  `SimpleGraph.leftMulCayleyZmodTwoIsoHypercubeGraph`,
  `SimpleGraph.addCayleyZmodTwoIsoHypercubeGraph`) and regularity / cardinality /
  vertex-transitivity corollaries (`SimpleGraph.zmodTwo_natCard_eq`,
  `SimpleGraph.ncard_neighborSet_mulCayley_zmodTwo`, `SimpleGraph.degree_mulCayley_zmodTwo`,
  `SimpleGraph.isRegularOfDegree_mulCayley_zmodTwo`,
  `SimpleGraph.isVertexTransitive_mulCayley_zmodTwo`).

## Main declarations

* `SimpleGraph.zmodTwoEquivBool`, `SimpleGraph.zmodTwoEquivBool_def`,
  `SimpleGraph.zmodTwoEquivBool_add`, `SimpleGraph.zmodTwoEquivBool_neg`,
  `SimpleGraph.zmodTwoEquivBool_sub`.
* `SimpleGraph.zmodTwo_sq_eq_one`, `SimpleGraph.zmodTwo_mul_comm`,
  `SimpleGraph.zmodTwo_inv_range_eq`, `SimpleGraph.zmodTwo_one_notMem_range`,
  `SimpleGraph.zmodTwo_gen_injective`, `SimpleGraph.zmodTwo_ncard_range`.
* `SimpleGraph.zmodTwoBasisMulEquiv`, `SimpleGraph.zmodTwoBasisMulEquiv_apply`,
  `SimpleGraph.existsUnique_prod_pow_eq_of_zmodTwo`.
* `SimpleGraph.mulCayleyZmodTwoIsoHypercubeGraph`,
  `SimpleGraph.mulCayleyZmodTwoIsoHypercubeGraph_one`,
  `SimpleGraph.mulCayleyZmodTwoIsoHypercubeGraph_gen`,
  `SimpleGraph.mulCayleyZmodTwoIsoHypercubeGraph_mul`,
  `SimpleGraph.mulCayleyZmodTwoIsoHypercubeGraph_symm_falseVec`,
  `SimpleGraph.mulCayleyZmodTwoIsoHypercubeGraph_symm_update_true`,
  `SimpleGraph.leftMulCayleyZmodTwoIsoHypercubeGraph`.
* `SimpleGraph.addCayleyZmodTwoIsoHypercubeGraph`,
  `SimpleGraph.addCayleyZmodTwoIsoHypercubeGraph_zero`,
  `SimpleGraph.addCayleyZmodTwoIsoHypercubeGraph_gen`,
  `SimpleGraph.addCayleyZmodTwoIsoHypercubeGraph_add`,
  `SimpleGraph.addCayleyZmodTwoIsoHypercubeGraph_symm_falseVec`,
  `SimpleGraph.addCayleyZmodTwoIsoHypercubeGraph_symm_update_true`.
* `SimpleGraph.zmodTwo_natCard_eq`, `SimpleGraph.ncard_neighborSet_mulCayley_zmodTwo`,
  `SimpleGraph.degree_mulCayley_zmodTwo`, `SimpleGraph.isRegularOfDegree_mulCayley_zmodTwo`,
  `SimpleGraph.isVertexTransitive_mulCayley_zmodTwo`.
-/

public section

open Finset Function
open scoped Pointwise

namespace SimpleGraph

/-! ### Hypercube Cayley isomorphisms over `ZMod 2` -/

section HypercubeIso

/-- Canonical equivalence `ZMod 2 ≃ Bool` sending `0 ↦ false` and `1 ↦ true`. -/
def zmodTwoEquivBool : ZMod 2 ≃ Bool where
  toFun x := x == 1
  invFun b := bif b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Definitional expansion of `SimpleGraph.zmodTwoEquivBool`. -/
theorem zmodTwoEquivBool_def : zmodTwoEquivBool =
    { toFun := fun x ↦ x == 1
      invFun := fun b ↦ bif b then 1 else 0
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl } := by rfl

@[simp] theorem zmodTwoEquivBool_zero : zmodTwoEquivBool 0 = false := by rfl

@[simp] theorem zmodTwoEquivBool_one : zmodTwoEquivBool 1 = true := by rfl

@[simp] theorem zmodTwoEquivBool_symm_false : zmodTwoEquivBool.symm false = 0 := by rfl

@[simp] theorem zmodTwoEquivBool_symm_true : zmodTwoEquivBool.symm true = 1 := by rfl

@[simp] theorem zmodTwoEquivBool_add (x y : ZMod 2) :
    zmodTwoEquivBool (x + y) = xor (zmodTwoEquivBool x) (zmodTwoEquivBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Negation in `ZMod 2` is the identity, so `SimpleGraph.zmodTwoEquivBool` is invariant under
negation. -/
theorem zmodTwoEquivBool_neg (x : ZMod 2) :
    zmodTwoEquivBool (-x) = zmodTwoEquivBool x := by
  fin_cases x <;> rfl

/-- Subtraction in `ZMod 2` corresponds to Boolean `xor` under `SimpleGraph.zmodTwoEquivBool`. -/
theorem zmodTwoEquivBool_sub (x y : ZMod 2) :
    zmodTwoEquivBool (x - y) = xor (zmodTwoEquivBool x) (zmodTwoEquivBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Canonical graph isomorphism between the Cayley graph `mulCayley (Set.range a)` of a group
isomorphic to `Multiplicative (Fin n → ZMod 2)` with respect to any generating `n`-tuple `a` and
the `n`-dimensional hypercube graph `hypercubeGraph n`. -/
noncomputable def mulCayleyZmodTwoIsoHypercubeGraph {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    mulCayley (Set.range a) ≃g hypercubeGraph n :=
  let hspan : ⊤ ≤ Submodule.span (ZMod 2) (Set.range fun i ↦ (e (a i)).toAdd) := by
    intro w _
    let h : H := e.symm (Multiplicative.ofAdd w)
    have hmem : h ∈ Subgroup.closure (Set.range a) := by
      rw [hgen]; exact Subgroup.mem_top h
    have hspan_all : ∀ g, g ∈ Subgroup.closure (Set.range a) →
        (e g).toAdd ∈ Submodule.span (ZMod 2) (Set.range fun i ↦ (e (a i)).toAdd) := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span ⟨i, rfl⟩
      | one =>
        simp [map_one, toAdd_one]
      | mul x y _ _ hx hy =>
        simpa [map_mul, toAdd_mul] using Submodule.add_mem _ hx hy
      | inv x _ hx =>
        simpa [map_inv, toAdd_inv] using Submodule.neg_mem _ hx
    simpa [h] using hspan_all h hmem
  let hcard : Fintype.card (Fin n) = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
    have : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
    rw [Module.finrank_pi (ZMod 2)]
  let b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2) :=
    basisOfTopLeSpanOfCardEqFinrank (fun i ↦ (e (a i)).toAdd) hspan hcard
  { toFun := fun x i ↦ zmodTwoEquivBool (b.equivFun (e x).toAdd i)
    invFun := fun f ↦
      e.symm (Multiplicative.ofAdd (b.equivFun.symm fun i ↦ zmodTwoEquivBool.symm (f i)))
    left_inv := fun x ↦ by
      simp only [Equiv.symm_apply_apply]
      have hfun : (fun i ↦ b.equivFun (e x).toAdd i) = b.equivFun (e x).toAdd := rfl
      rw [hfun, b.equivFun.symm_apply_apply, ofAdd_toAdd, e.symm_apply_apply]
    right_inv := fun f ↦ by
      ext i
      simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd,
        LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    map_rel_iff' := by
      intro x y
      let φ : H → (Fin n → Bool) := fun z i ↦ zmodTwoEquivBool (b.equivFun (e z).toAdd i)
      change (hypercubeGraph n).Adj (φ x) (φ y) ↔ (mulCayley (Set.range a)).Adj x y
      have hφ_inj : Function.Injective φ := by
        intro z₁ z₂ hz
        apply e.injective
        apply Multiplicative.toAdd.injective
        apply b.equivFun.injective
        ext i
        exact zmodTwoEquivBool.injective (congrFun hz i)
      have hφ_one : φ 1 = fun _ ↦ false := by
        ext i; simp [φ]
      have hb_eq : ∀ j : Fin n, b j = (e (a j)).toAdd := fun j ↦
        congrFun (coe_basisOfTopLeSpanOfCardEqFinrank (fun i ↦ (e (a i)).toAdd)
          hspan hcard) j
      have hφ_gen : ∀ j : Fin n, φ (a j) = Function.update (fun _ ↦ false) j true := by
        intro j; ext i
        change zmodTwoEquivBool (b.equivFun (e (a j)).toAdd i) = _
        rw [← hb_eq j, b.equivFun_self j i]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Function.update_of_ne (Ne.symm hij)]
      have hφ_mul : ∀ z₁ z₂ : H, ∀ i : Fin n, φ (z₁ * z₂) i = xor (φ z₁ i) (φ z₂ i) := by
        intro z₁ z₂ i
        simp [φ, map_mul, toAdd_mul]
      have hφ_inv : ∀ z : H, φ z⁻¹ = φ z := by
        intro z; ext i
        simp [φ, map_inv, toAdd_inv]
      have ha_ne_one : ∀ j : Fin n, a j ≠ 1 := by
        intro j hj
        have hval := congrFun ((hφ_gen j).symm.trans (hj ▸ hφ_one)) j
        simp at hval
      have hmul_comm : ∀ z₁ z₂ : H, z₁⁻¹ * z₂ = z₂⁻¹ * z₁ := by
        intro z₁ z₂
        apply hφ_inj
        ext i
        rw [hφ_mul, hφ_inv, hφ_mul, hφ_inv, Bool.xor_comm]
      rw [hypercubeGraph_adj_iff_exists_update_not, mulCayley_adj]
      constructor
      · rintro ⟨j, hy⟩
        have hxor : φ (x⁻¹ * y) = φ (a j) := by
          ext i
          rw [hφ_mul, hφ_inv, hy, hφ_gen j]
          by_cases hij : i = j
          · subst hij; cases φ x i <;> simp
          · simp [hij]
        have hxy : x⁻¹ * y = a j := hφ_inj hxor
        have hne : x ≠ y := by
          rintro rfl
          rw [inv_mul_cancel] at hxy
          exact ha_ne_one j hxy.symm
        exact ⟨hne, Or.inl ⟨j, hxy.symm⟩⟩
      · rintro ⟨_, hmem | hmem⟩
        · obtain ⟨j, hj⟩ := hmem
          refine ⟨j, funext fun i ↦ ?_⟩
          have hxor := congrFun (congrArg φ hj) i
          rw [hφ_gen j, hφ_mul, hφ_inv] at hxor
          by_cases hij : i = j
          · subst hij
            cases hx : φ x i <;> cases hy : φ y i <;> simp_all
          · cases hx : φ x i <;> cases hy : φ y i <;> simp_all
        · rw [← hmul_comm] at hmem
          obtain ⟨j, hj⟩ := hmem
          refine ⟨j, funext fun i ↦ ?_⟩
          have hxor := congrFun (congrArg φ hj) i
          rw [hφ_gen j, hφ_mul, hφ_inv] at hxor
          by_cases hij : i = j
          · subst hij
            cases hx : φ x i <;> cases hy : φ y i <;> simp_all
          · cases hx : φ x i <;> cases hy : φ y i <;> simp_all }

@[simp]
theorem mulCayleyZmodTwoIsoHypercubeGraph_one {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    mulCayleyZmodTwoIsoHypercubeGraph e a hgen 1 = fun _ ↦ false := by
  ext i
  change zmodTwoEquivBool ((basisOfTopLeSpanOfCardEqFinrank _ _ _).equivFun (e 1).toAdd i) = false
  simp

private lemma zmodTwo_span_eq_top {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    ⊤ ≤ Submodule.span (ZMod 2) (Set.range fun i ↦ (e (a i)).toAdd) := by
  intro w _
  let h : H := e.symm (Multiplicative.ofAdd w)
  have hmem : h ∈ Subgroup.closure (Set.range a) := by
    rw [hgen]; exact Subgroup.mem_top h
  have hspan_all : ∀ g, g ∈ Subgroup.closure (Set.range a) →
      (e g).toAdd ∈ Submodule.span (ZMod 2) (Set.range fun i ↦ (e (a i)).toAdd) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | one => simp [map_one, toAdd_one]
    | mul x y _ _ hx hy =>
      simpa [map_mul, toAdd_mul] using Submodule.add_mem _ hx hy
    | inv x _ hx =>
      simpa [map_inv, toAdd_inv] using Submodule.neg_mem _ hx
  simpa [h] using hspan_all h hmem

private lemma zmodTwo_card_eq_finrank (n : ℕ) :
    Fintype.card (Fin n) = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
  have : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  rw [Module.finrank_pi (ZMod 2)]

@[simp]
theorem mulCayleyZmodTwoIsoHypercubeGraph_gen {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) (i : Fin n) :
    mulCayleyZmodTwoIsoHypercubeGraph e a hgen (a i) =
      Function.update (fun _ ↦ false) i true := by
  ext j
  let b := basisOfTopLeSpanOfCardEqFinrank (fun k ↦ (e (a k)).toAdd)
    (zmodTwo_span_eq_top e a hgen) (zmodTwo_card_eq_finrank n)
  change zmodTwoEquivBool (b.equivFun (e (a i)).toAdd j) = _
  have hb : b i = (e (a i)).toAdd := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank
    (fun k ↦ (e (a k)).toAdd) (zmodTwo_span_eq_top e a hgen) (zmodTwo_card_eq_finrank n)) i
  rw [← hb, b.equivFun_self i j]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Function.update_of_ne (Ne.symm hij)]

@[simp]
theorem mulCayleyZmodTwoIsoHypercubeGraph_mul {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) (x y : H) (i : Fin n) :
    mulCayleyZmodTwoIsoHypercubeGraph e a hgen (x * y) i =
      xor (mulCayleyZmodTwoIsoHypercubeGraph e a hgen x i)
        (mulCayleyZmodTwoIsoHypercubeGraph e a hgen y i) := by
  dsimp [mulCayleyZmodTwoIsoHypercubeGraph]
  simp [map_mul, toAdd_mul]

@[simp]
theorem mulCayleyZmodTwoIsoHypercubeGraph_symm_falseVec {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    (mulCayleyZmodTwoIsoHypercubeGraph e a hgen).symm (fun _ ↦ false) = 1 := by
  apply (mulCayleyZmodTwoIsoHypercubeGraph e a hgen).injective
  simp

@[simp]
theorem mulCayleyZmodTwoIsoHypercubeGraph_symm_update_true {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) (i : Fin n) :
    (mulCayleyZmodTwoIsoHypercubeGraph e a hgen).symm
      (Function.update (fun _ ↦ false) i true) = a i := by
  apply (mulCayleyZmodTwoIsoHypercubeGraph e a hgen).injective
  simp

private lemma subgroup_closure_preimage_toAdd {n : ℕ} {A : Type*} [AddGroup A] (a : Fin n → A)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) :
    Subgroup.closure (Set.range (Multiplicative.ofAdd ∘ a)) = ⊤ := by
  have hset : Set.range (Multiplicative.ofAdd ∘ a) = Multiplicative.toAdd ⁻¹' Set.range a := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_preimage]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi, ofAdd_toAdd]⟩
  rw [hset, ← AddSubgroup.toSubgroup_closure, hgen]
  rfl

/-- Additive counterpart of `SimpleGraph.mulCayleyZmodTwoIsoHypercubeGraph` for any generating
`n`-tuple in an additive group isomorphic to `Fin n → ZMod 2`. -/
noncomputable def addCayleyZmodTwoIsoHypercubeGraph {n : ℕ} {A : Type*} [AddGroup A]
    (e : A ≃+ (Fin n → ZMod 2)) (a : Fin n → A)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) :
    addCayley (Set.range a) ≃g hypercubeGraph n :=
  let isoAddMul : addCayley (Set.range a) ≃g mulCayley (Set.range (Multiplicative.ofAdd ∘ a)) :=
    { toEquiv := Multiplicative.ofAdd
      map_rel_iff' := by
        intro u v
        simp [mulCayley_adj, addCayley_adj, ← ofAdd_neg, ← ofAdd_add] }
  let hgen' : Subgroup.closure (Set.range (Multiplicative.ofAdd ∘ a)) = ⊤ := by
    have hset : Set.range (Multiplicative.ofAdd ∘ a) = Multiplicative.toAdd ⁻¹' Set.range a := by
      ext x
      simp only [Set.mem_range, Function.comp_apply, Set.mem_preimage]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi, ofAdd_toAdd]⟩
    rw [hset, ← AddSubgroup.toSubgroup_closure, hgen]
    rfl
  isoAddMul.trans (mulCayleyZmodTwoIsoHypercubeGraph (AddEquiv.toMultiplicative e)
    (Multiplicative.ofAdd ∘ a) hgen')

@[simp]
theorem addCayleyZmodTwoIsoHypercubeGraph_zero {n : ℕ} {A : Type*} [AddGroup A]
    (e : A ≃+ (Fin n → ZMod 2)) (a : Fin n → A)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) :
    addCayleyZmodTwoIsoHypercubeGraph e a hgen 0 = fun _ ↦ false :=
  mulCayleyZmodTwoIsoHypercubeGraph_one (AddEquiv.toMultiplicative e)
    (Multiplicative.ofAdd ∘ a) (subgroup_closure_preimage_toAdd a hgen)

@[simp]
theorem addCayleyZmodTwoIsoHypercubeGraph_gen {n : ℕ} {A : Type*} [AddGroup A]
    (e : A ≃+ (Fin n → ZMod 2)) (a : Fin n → A)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) (i : Fin n) :
    addCayleyZmodTwoIsoHypercubeGraph e a hgen (a i) =
      Function.update (fun _ ↦ false) i true :=
  mulCayleyZmodTwoIsoHypercubeGraph_gen (AddEquiv.toMultiplicative e)
    (Multiplicative.ofAdd ∘ a) (subgroup_closure_preimage_toAdd a hgen) i

@[simp]
theorem addCayleyZmodTwoIsoHypercubeGraph_add {n : ℕ} {A : Type*} [AddGroup A]
    (e : A ≃+ (Fin n → ZMod 2)) (a : Fin n → A)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) (x y : A) (i : Fin n) :
    addCayleyZmodTwoIsoHypercubeGraph e a hgen (x + y) i =
      xor (addCayleyZmodTwoIsoHypercubeGraph e a hgen x i)
        (addCayleyZmodTwoIsoHypercubeGraph e a hgen y i) :=
  mulCayleyZmodTwoIsoHypercubeGraph_mul (AddEquiv.toMultiplicative e)
    (Multiplicative.ofAdd ∘ a) (subgroup_closure_preimage_toAdd a hgen)
    (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) i

@[simp]
theorem addCayleyZmodTwoIsoHypercubeGraph_symm_falseVec {n : ℕ} {A : Type*} [AddGroup A]
    (e : A ≃+ (Fin n → ZMod 2)) (a : Fin n → A)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) :
    (addCayleyZmodTwoIsoHypercubeGraph e a hgen).symm (fun _ ↦ false) = 0 := by
  apply (addCayleyZmodTwoIsoHypercubeGraph e a hgen).injective
  simp

@[simp]
theorem addCayleyZmodTwoIsoHypercubeGraph_symm_update_true {n : ℕ} {A : Type*} [AddGroup A]
    (e : A ≃+ (Fin n → ZMod 2)) (a : Fin n → A)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) (i : Fin n) :
    (addCayleyZmodTwoIsoHypercubeGraph e a hgen).symm
      (Function.update (fun _ ↦ false) i true) = a i := by
  apply (addCayleyZmodTwoIsoHypercubeGraph e a hgen).injective
  simp

/-- Every element of a group `H` isomorphic to `Multiplicative (Fin n → ZMod 2)` has square `1`. -/
theorem zmodTwo_sq_eq_one {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (h : H) : h ^ 2 = 1 := by
  apply e.injective
  rw [map_pow, map_one, sq]
  apply Multiplicative.toAdd.injective
  ext i
  apply zmodTwoEquivBool.injective
  simp [toAdd_mul]

/-- Multiplication in any group `H` isomorphic to `Multiplicative (Fin n → ZMod 2)` is
commutative. -/
theorem zmodTwo_mul_comm {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (x y : H) : x * y = y * x :=
  e.injective (by rw [map_mul, map_mul, mul_comm])

/-- Any subset `Set.range a` of a group `H` isomorphic to `Multiplicative (Fin n → ZMod 2)` is
closed under inversion: `(Set.range a)⁻¹ = Set.range a`. -/
theorem zmodTwo_inv_range_eq {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H) :
    (Set.range a)⁻¹ = Set.range a := by
  have hinv : ∀ h : H, h⁻¹ = h := fun h ↦
    inv_eq_iff_mul_eq_one.mpr (by simpa [sq] using zmodTwo_sq_eq_one e h)
  ext x
  simp only [Set.mem_inv, Set.mem_range, hinv]

/-- No element of a generating `n`-tuple `a : Fin n → H` of `H ≃* Multiplicative (Fin n → ZMod 2)`
equals `1`. -/
theorem zmodTwo_one_notMem_range {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    (1 : H) ∉ Set.range a := by
  rintro ⟨i, hi⟩
  have h := congrFun (mulCayleyZmodTwoIsoHypercubeGraph_gen e a hgen i) i
  rw [hi, mulCayleyZmodTwoIsoHypercubeGraph_one] at h
  simp at h

/-- Any generating `n`-tuple `a : Fin n → H` of `H ≃* Multiplicative (Fin n → ZMod 2)` is
injective. -/
theorem zmodTwo_gen_injective {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    Function.Injective a := by
  intro i j hij
  have h := congrFun (congrArg (mulCayleyZmodTwoIsoHypercubeGraph e a hgen) hij) i
  rw [mulCayleyZmodTwoIsoHypercubeGraph_gen, mulCayleyZmodTwoIsoHypercubeGraph_gen] at h
  by_contra hne
  simp [Function.update_of_ne hne] at h

/-- The range of any generating `n`-tuple `a : Fin n → H` of
`H ≃* Multiplicative (Fin n → ZMod 2)` has cardinality `n`. -/
theorem zmodTwo_ncard_range {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    (Set.range a).ncard = n := by
  rw [Set.ncard_range_of_injective (zmodTwo_gen_injective e a hgen), Nat.card_fin]

/-- Canonical group isomorphism `Multiplicative (Fin n → ZMod 2) ≃* H` sending coordinate basis
elements to the generators `a i`. -/
noncomputable def zmodTwoBasisMulEquiv {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    Multiplicative (Fin n → ZMod 2) ≃* H :=
  let b := basisOfTopLeSpanOfCardEqFinrank (fun k ↦ (e (a k)).toAdd)
    (zmodTwo_span_eq_top e a hgen) (zmodTwo_card_eq_finrank n)
  b.equivFun.symm.toAddEquiv.toMultiplicative.trans e.symm

private lemma prod_list_zmodTwoGen_eq_symm {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) (x : Fin n → Bool) :
    ((List.finRange n).map (fun i ↦ a i ^ (if x i then (1 : ℕ) else 0))).prod =
      (mulCayleyZmodTwoIsoHypercubeGraph e a hgen).symm x := by
  let iso := mulCayleyZmodTwoIsoHypercubeGraph e a hgen
  have hlist : ∀ (l : List (Fin n)), l.Nodup → ∀ j : Fin n,
      iso ((l.map (fun i ↦ a i ^ (if x i then (1 : ℕ) else 0))).prod) j =
        (decide (j ∈ l) && x j) := by
    intro l hl
    induction l with
    | nil => intro j; simp [iso]
    | cons k ks ih =>
      rw [List.nodup_cons] at hl
      intro j
      rw [List.map_cons, List.prod_cons, mulCayleyZmodTwoIsoHypercubeGraph_mul, ih hl.2]
      by_cases hjk : j = k
      · subst hjk
        cases x j <;> simp [hl.1]
      · cases x k <;> simp [hjk]
  apply iso.injective
  rw [iso.apply_symm_apply]
  ext j
  simpa [List.mem_finRange j] using hlist (List.finRange n) (List.nodup_finRange n) j

/-- Evaluation of `SimpleGraph.zmodTwoBasisMulEquiv` as the ordered generator product
`a_1^{x_1} ⋯ a_n^{x_n}`. -/
theorem zmodTwoBasisMulEquiv_apply {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) (w : Multiplicative (Fin n → ZMod 2)) :
    zmodTwoBasisMulEquiv e a hgen w =
      ((List.finRange n).map fun i ↦
        a i ^ (if zmodTwoEquivBool (Multiplicative.toAdd w i) then (1 : ℕ) else 0)).prod := by
  rw [prod_list_zmodTwoGen_eq_symm e a hgen]
  apply (mulCayleyZmodTwoIsoHypercubeGraph e a hgen).injective
  rw [RelIso.apply_symm_apply]
  ext i
  let b := basisOfTopLeSpanOfCardEqFinrank (fun k ↦ (e (a k)).toAdd)
    (zmodTwo_span_eq_top e a hgen) (zmodTwo_card_eq_finrank n)
  change zmodTwoEquivBool (b.equivFun (e (e.symm (Multiplicative.ofAdd
    (b.equivFun.symm (Multiplicative.toAdd w))))).toAdd i) =
      zmodTwoEquivBool (Multiplicative.toAdd w i)
  simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd, LinearEquiv.apply_symm_apply]

/-- Unique binary product representation: every `h : H` in `H ≃* Multiplicative (Fin n → ZMod 2)`
is uniquely expressible as `a_1^{x_1} ⋯ a_n^{x_n}` for `x : Fin n → Bool`. -/
theorem existsUnique_prod_pow_eq_of_zmodTwo {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) (h : H) :
    ∃! x : Fin n → Bool,
      ((List.finRange n).map (fun i ↦ a i ^ (if x i then (1 : ℕ) else 0))).prod = h := by
  let iso := mulCayleyZmodTwoIsoHypercubeGraph e a hgen
  refine ⟨iso h, ?_, fun x hx ↦ ?_⟩
  · dsimp only
    rw [prod_list_zmodTwoGen_eq_symm e a hgen, iso.symm_apply_apply]
  · rw [← hx, prod_list_zmodTwoGen_eq_symm e a hgen, iso.apply_symm_apply]

/-- Canonical graph isomorphism between the left-multiplication Cayley graph
`leftMulCayley (Set.range a)` of `H ≃* Multiplicative (Fin n → ZMod 2)` and `hypercubeGraph n`. -/
noncomputable def leftMulCayleyZmodTwoIsoHypercubeGraph {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    leftMulCayley (Set.range a) ≃g hypercubeGraph n :=
  (leftMulCayleyIsoMulCayleySymm (zmodTwo_inv_range_eq e a)).trans
    (mulCayleyZmodTwoIsoHypercubeGraph e a hgen)

/-- Every group `H` isomorphic to `Multiplicative (Fin n → ZMod 2)` has cardinality `2 ^ n`. -/
theorem zmodTwo_natCard_eq {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) :
    Nat.card H = 2 ^ n := by
  calc Nat.card H = Nat.card (Multiplicative (Fin n → ZMod 2)) := Nat.card_congr e.toEquiv
    _ = Fintype.card (Fin n → ZMod 2) := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
    _ = 2 ^ n := by simp

/-- Every vertex in `mulCayley (Set.range a)` over `H ≃* Multiplicative (Fin n → ZMod 2)` has
exactly `n` neighbors. -/
theorem ncard_neighborSet_mulCayley_zmodTwo {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    (hgen : Subgroup.closure (Set.range a) = ⊤) (x : H) :
    ((mulCayley (Set.range a)).neighborSet x).ncard = n := by
  let iso := mulCayleyZmodTwoIsoHypercubeGraph e a hgen
  have himg : iso '' (mulCayley (Set.range a)).neighborSet x =
      (hypercubeGraph n).neighborSet (iso x) := by
    ext y
    simp only [Set.mem_image, mem_neighborSet]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ iso.map_adj_iff.mpr hz, fun hy ↦
      ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩⟩
    exact iso.map_adj_iff.mp (by simpa using hy)
  rw [← Set.ncard_image_of_injective _ iso.injective, himg, Set.ncard_eq_toFinset_card']
  change #((hypercubeGraph n).neighborFinset (iso x)) = n
  rw [card_neighborFinset_eq_degree, degree_hypercubeGraph]

/-- Degree of every vertex in `mulCayley (Set.range a)` over
`H ≃* Multiplicative (Fin n → ZMod 2)`. -/
theorem degree_mulCayley_zmodTwo {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    [(mulCayley (Set.range a)).LocallyFinite]
    (hgen : Subgroup.closure (Set.range a) = ⊤) (x : H) :
    (mulCayley (Set.range a)).degree x = n := by
  have h := (mulCayleyZmodTwoIsoHypercubeGraph e a hgen).degree_eq x
  rwa [degree_hypercubeGraph, eq_comm] at h

/-- `mulCayley (Set.range a)` over `H ≃* Multiplicative (Fin n → ZMod 2)` is `n`-regular. -/
theorem isRegularOfDegree_mulCayley_zmodTwo {n : ℕ} {H : Type*} [Group H]
    (e : H ≃* Multiplicative (Fin n → ZMod 2)) (a : Fin n → H)
    [(mulCayley (Set.range a)).LocallyFinite]
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    (mulCayley (Set.range a)).IsRegularOfDegree n :=
  fun x ↦ degree_mulCayley_zmodTwo e a hgen x

/-- `mulCayley (Set.range a)` is vertex-transitive. -/
theorem isVertexTransitive_mulCayley_zmodTwo {n : ℕ} {H : Type*} [Group H] (a : Fin n → H) :
    (mulCayley (Set.range a)).IsVertexTransitive :=
  isVertexTransitive_mulCayley (Set.range a)

end HypercubeIso

end SimpleGraph
