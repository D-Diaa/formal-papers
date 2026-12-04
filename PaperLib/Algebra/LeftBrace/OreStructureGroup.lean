module

public import PaperLib.Algebra.LeftBrace.StructureMonoid
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.GroupTheory.FreeAbelianGroup

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Structure Group and Bijective 1-Cocycle of a Yang--Baxter Solution

This module formalizes the structure group $G(X, r)$ of an arbitrary-cardinality involutive
non-degenerate set-theoretic Yang--Baxter solution $(X, r)$, constructed as the group of right
Ore fractions of `YangBaxter.BraidedStructureMonoid r`. We establish the injective embedding
$M(X, r) \hookrightarrow G(X, r)$, the extension of the left permutation action
$\Lambda : G(X, r) \to \mathrm{Sym}(X)$, the generation of $G(X, r)$ by $X$, and the canonical
bijective $1$-cocycle $\pi : G(X, r) \simeq \mathbb{Z}^{(X)}$ onto `FreeAbelianGroup X`.

## Main declarations

- `YangBaxter.OreStructureGroup.multisetToFreeAbelian`,
  `YangBaxter.OreStructureGroup.freeAbelianSplit`,
  `YangBaxter.OreStructureGroup.jMonoid`, `YangBaxter.OreStructureGroup.kMonoid`,
  `YangBaxter.OreStructureGroup.cPair`, `YangBaxter.OreStructureGroup.lambdaPair`,
  `YangBaxter.OreStructureGroup.rightOreRel`, `YangBaxter.OreStructureGroup.rightOreSetoid`,
  `YangBaxter.OreStructureGroup.oreWitnessL`, `YangBaxter.OreStructureGroup.oreWitnessR`,
  `YangBaxter.OreStructureGroup.mulPair`: right Ore equivalence, common-multiple witnesses, and
  cocycle data on $M(X, r) \times M(X, r)$.
- `YangBaxter.OreStructureGroup`, `YangBaxter.OreStructureGroup.instGroup`,
  `YangBaxter.OreStructureGroup.ofMonoid`, `YangBaxter.OreStructureGroup.ofMonoid_injective`,
  `YangBaxter.OreStructureGroup.of`, `YangBaxter.OreStructureGroup.of_injective`,
  `YangBaxter.OreStructureGroup.exists_eq_ofMonoid_mul_inv`: right-Ore structure group $G(X, r)$,
  embeddings of $M(X, r)$ and $X$, and fraction decomposition.
- `YangBaxter.OreStructureGroup.leftAction`, `YangBaxter.OreStructureGroup.leftAction_of`,
  `YangBaxter.OreStructureGroup.cocycleEquiv`, `YangBaxter.OreStructureGroup.cocycleEquiv_one`,
  `YangBaxter.OreStructureGroup.cocycleEquiv_of`, `YangBaxter.OreStructureGroup.cocycleEquiv_mul`,
  `YangBaxter.OreStructureGroup.subgroup_closure_range_of`: permutation action, bijective
  $1$-cocycle onto `FreeAbelianGroup X`, and generation by $X$.
-/

@[expose] public section

namespace YangBaxter

universe u

namespace OreStructureGroup

/-- Evaluation of `FreeAbelianGroup.equivOfEquiv` on a generator `FreeAbelianGroup.of x`. -/
theorem equivOfEquiv_of {α β : Type*} (f : α ≃ β) (x : α) :
    FreeAbelianGroup.equivOfEquiv f (FreeAbelianGroup.of x) = FreeAbelianGroup.of (f x) :=
  FreeAbelianGroup.map_of_apply (f := f) x

/-- Evaluation of `FreeAbelianGroup.equivOfEquiv (Equiv.refl α)`. -/
theorem equivOfEquiv_refl {α : Type*} (z : FreeAbelianGroup α) :
    FreeAbelianGroup.equivOfEquiv (Equiv.refl α) z = z :=
  FreeAbelianGroup.map_id_apply z

/-- Composition law for `FreeAbelianGroup.equivOfEquiv` under `Equiv.trans`. -/
theorem equivOfEquiv_trans {α β γ : Type*} (f : α ≃ β) (g : β ≃ γ) (z : FreeAbelianGroup α) :
    FreeAbelianGroup.equivOfEquiv (f.trans g) z =
      FreeAbelianGroup.equivOfEquiv g (FreeAbelianGroup.equivOfEquiv f z) :=
  @FreeAbelianGroup.map_comp_apply _ _ _ f g z

/-- Canonical embedding of `Multiset X` into `FreeAbelianGroup X`. -/
noncomputable def multisetToFreeAbelian {X : Type u} (m : Multiset X) :
    FreeAbelianGroup X :=
  (m.map FreeAbelianGroup.of).sum

/-- Zero preservation for `multisetToFreeAbelian`. -/
theorem multisetToFreeAbelian_zero {X : Type u} :
    multisetToFreeAbelian (0 : Multiset X) = 0 :=
  rfl

/-- Singleton evaluation for `multisetToFreeAbelian`. -/
theorem multisetToFreeAbelian_singleton {X : Type u} (x : X) :
    multisetToFreeAbelian ({x} : Multiset X) = FreeAbelianGroup.of x := by
  simp only [multisetToFreeAbelian, Multiset.map_singleton, Multiset.sum_singleton]

/-- Additivity of `multisetToFreeAbelian`. -/
theorem multisetToFreeAbelian_add {X : Type u} (m₁ m₂ : Multiset X) :
    multisetToFreeAbelian (m₁ + m₂) =
      multisetToFreeAbelian m₁ + multisetToFreeAbelian m₂ := by
  simp only [multisetToFreeAbelian, Multiset.map_add, Multiset.sum_add]

/-- Equivariance of `multisetToFreeAbelian` under permutations. -/
theorem multisetToFreeAbelian_map {X : Type u} (π : Equiv.Perm X) (m : Multiset X) :
    multisetToFreeAbelian (m.map π) =
      FreeAbelianGroup.equivOfEquiv π (multisetToFreeAbelian m) := by
  induction m using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, multisetToFreeAbelian_zero, map_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, multisetToFreeAbelian, Multiset.sum_cons, map_add,
      equivOfEquiv_of] at ih ⊢
    rw [ih]

private theorem multisetToFreeAbelian_toFinsupp_apply {X : Type u} [DecidableEq X]
    (m : Multiset X) (x : X) :
    (FreeAbelianGroup.toFinsupp (multisetToFreeAbelian m)) x = (m.count x : ℤ) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [multisetToFreeAbelian_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      Multiset.count_zero, Nat.cast_zero]
  | cons a s ih =>
    simp only [multisetToFreeAbelian, Multiset.map_cons, Multiset.sum_cons, map_add,
      FreeAbelianGroup.toFinsupp_of, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Multiset.count_cons, Nat.cast_add]
    change (if a = x then (1 : ℤ) else 0) +
        (FreeAbelianGroup.toFinsupp (multisetToFreeAbelian s)) x =
      (s.count x : ℤ) + ((if x = a then 1 else 0 : ℕ) : ℤ)
    rw [ih]
    by_cases hax : a = x
    · simp only [hax, ite_true, Nat.cast_one]; omega
    · simp only [hax, Ne.symm hax, ite_false, Nat.cast_zero]; omega

/-- Injectivity of `multisetToFreeAbelian`. -/
theorem multisetToFreeAbelian_injective {X : Type u} :
    Function.Injective (multisetToFreeAbelian : Multiset X → FreeAbelianGroup X) := by
  classical
  intro m₁ m₂ h
  ext x
  have hx := congrArg (fun f : FreeAbelianGroup X ↦ FreeAbelianGroup.toFinsupp f x) h
  rw [multisetToFreeAbelian_toFinsupp_apply m₁ x,
    multisetToFreeAbelian_toFinsupp_apply m₂ x] at hx
  exact Int.ofNat.inj hx

/-- Canonical decomposition of an element of `FreeAbelianGroup X` into positive and negative
multiset parts via `FreeAbelianGroup.toFinsupp`. -/
noncomputable def freeAbelianSplit {X : Type u} (z : FreeAbelianGroup X) :
    Multiset X × Multiset X :=
  let f := FreeAbelianGroup.toFinsupp z
  ((f.mapRange Int.toNat rfl).toMultiset, ((-f).mapRange Int.toNat rfl).toMultiset)

/-- Reconstruction identity for `freeAbelianSplit`. -/
theorem multisetToFreeAbelian_freeAbelianSplit {X : Type u} (z : FreeAbelianGroup X) :
    multisetToFreeAbelian (freeAbelianSplit z).1 -
      multisetToFreeAbelian (freeAbelianSplit z).2 = z := by
  classical
  apply EquivLike.injective (FreeAbelianGroup.equivFinsupp (X := X))
  ext x
  change (FreeAbelianGroup.toFinsupp
      (multisetToFreeAbelian (freeAbelianSplit z).1 -
        multisetToFreeAbelian (freeAbelianSplit z).2)) x =
    (FreeAbelianGroup.toFinsupp z) x
  simp only [freeAbelianSplit, map_sub, Finsupp.coe_sub, Pi.sub_apply,
    multisetToFreeAbelian_toFinsupp_apply, Finsupp.count_toMultiset,
    Finsupp.mapRange_apply, Finsupp.coe_neg, Pi.neg_apply]
  omega

/-- Image of `BraidedStructureMonoid.uEquiv` in `FreeAbelianGroup X`. -/
noncomputable def jMonoid {X : Type u} {r : InvolutiveNondegenerateYBESolution X}
    (s : BraidedStructureMonoid r) : FreeAbelianGroup X :=
  multisetToFreeAbelian (BraidedStructureMonoid.uEquiv s)

/-- Image of `BraidedStructureMonoid.wEquiv` in `FreeAbelianGroup X`. -/
noncomputable def kMonoid {X : Type u} {r : InvolutiveNondegenerateYBESolution X}
    (s : BraidedStructureMonoid r) : FreeAbelianGroup X :=
  multisetToFreeAbelian (BraidedStructureMonoid.wEquiv s)

/-- Relating `jMonoid` and `kMonoid` via the inverse left action. -/
theorem equiv_inv_jMonoid_eq_kMonoid {X : Type u}
    {r : InvolutiveNondegenerateYBESolution X} (s : BraidedStructureMonoid r) :
    FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction s)⁻¹ (jMonoid s) =
      kMonoid s := by
  induction s using BraidedStructureMonoid.induction_on with
  | one =>
    change FreeAbelianGroup.equivOfEquiv (Equiv.refl X) (jMonoid (1 : BraidedStructureMonoid r)) =
      kMonoid 1
    simp only [jMonoid, kMonoid, BraidedStructureMonoid.uEquiv_one,
      BraidedStructureMonoid.wEquiv_one,
      multisetToFreeAbelian_zero, map_zero]
  | mul_of x s ih =>
    simp only [jMonoid, kMonoid, BraidedStructureMonoid.uEquiv_mul,
      BraidedStructureMonoid.wEquiv_mul,
      BraidedStructureMonoid.uEquiv_of, BraidedStructureMonoid.wEquiv_of, multisetToFreeAbelian_add,
      multisetToFreeAbelian_map, multisetToFreeAbelian_singleton, map_mul, mul_inv_rev,
      map_add, BraidedStructureMonoid.leftAction_of] at ih ⊢
    have heq1 :
        FreeAbelianGroup.equivOfEquiv
            ((BraidedStructureMonoid.leftAction s)⁻¹ * (r.leftPerm x)⁻¹) (FreeAbelianGroup.of x) =
          FreeAbelianGroup.equivOfEquiv
            (BraidedStructureMonoid.leftAction s)⁻¹ (FreeAbelianGroup.of (r.sigmaPerm x x)) := by
      have hcomp :
          ((BraidedStructureMonoid.leftAction s)⁻¹ * (r.leftPerm x)⁻¹ : Equiv.Perm X) =
            ((r.leftPerm x)⁻¹.trans (BraidedStructureMonoid.leftAction s)⁻¹ : Equiv.Perm X) := rfl
      rw [hcomp, equivOfEquiv_trans, equivOfEquiv_of]
      rfl
    have heq2 :
        FreeAbelianGroup.equivOfEquiv
            ((BraidedStructureMonoid.leftAction s)⁻¹ * (r.leftPerm x)⁻¹)
            (FreeAbelianGroup.equivOfEquiv (r.leftPerm x)
              (multisetToFreeAbelian (BraidedStructureMonoid.uEquiv s))) =
          multisetToFreeAbelian (BraidedStructureMonoid.wEquiv s) := by
      rw [← ih, ← equivOfEquiv_trans]
      congr 2
      ext z
      rw [Equiv.trans_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (r.leftPerm x)⁻¹,
        inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
    rw [heq1, heq2, add_comm]

/-- Cocycle value on a pair `(a, b)` in $M(X, r) \times M(X, r)$. -/
noncomputable def cPair {X : Type u} {r : InvolutiveNondegenerateYBESolution X}
    (p : BraidedStructureMonoid r × BraidedStructureMonoid r) : FreeAbelianGroup X :=
  jMonoid p.1 - FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.1) (kMonoid p.2)

/-- Left permutation action on a pair `(a, b)` in $M(X, r) \times M(X, r)$. -/
noncomputable def lambdaPair {X : Type u} {r : InvolutiveNondegenerateYBESolution X}
    (p : BraidedStructureMonoid r × BraidedStructureMonoid r) : Equiv.Perm X :=
  BraidedStructureMonoid.leftAction p.1 * (BraidedStructureMonoid.leftAction p.2)⁻¹

/-- Right Ore equivalence relation on $M(X, r) \times M(X, r)$. -/
def rightOreRel {X : Type u} (r : InvolutiveNondegenerateYBESolution X)
    (p q : BraidedStructureMonoid r × BraidedStructureMonoid r) : Prop :=
  ∃ u v : BraidedStructureMonoid r, p.1 * u = q.1 * v ∧ p.2 * u = q.2 * v

/-- Invariance of `cPair` and `lambdaPair` under `rightOreRel`. -/
theorem cPair_eq_of_rightOreRel {X : Type u}
    {r : InvolutiveNondegenerateYBESolution X}
    {p q : BraidedStructureMonoid r × BraidedStructureMonoid r} (h : rightOreRel r p q) :
    cPair p = cPair q ∧ lambdaPair p = lambdaPair q := by
  rcases h with ⟨u, v, h1, h2⟩
  have hl1 := congrArg BraidedStructureMonoid.leftAction h1
  have hl2 := congrArg BraidedStructureMonoid.leftAction h2
  rw [map_mul, map_mul] at hl1 hl2
  have hlam : lambdaPair p = lambdaPair q := by
    calc
      lambdaPair p = (BraidedStructureMonoid.leftAction p.1 * BraidedStructureMonoid.leftAction u) *
          (BraidedStructureMonoid.leftAction p.2 * BraidedStructureMonoid.leftAction u)⁻¹ := by
        simp only [lambdaPair, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      _ = (BraidedStructureMonoid.leftAction q.1 * BraidedStructureMonoid.leftAction v) *
          (BraidedStructureMonoid.leftAction q.2 * BraidedStructureMonoid.leftAction v)⁻¹ := by
        rw [hl1, hl2]
      _ = lambdaPair q := by
        simp only [lambdaPair, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have hj_exp : ∀ s t : BraidedStructureMonoid r,
      jMonoid (s * t) =
        jMonoid s + FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction s) (jMonoid t)
          :=
    fun s t ↦ by
      simp only [jMonoid, BraidedStructureMonoid.uEquiv_mul, multisetToFreeAbelian_add,
        multisetToFreeAbelian_map]
  have hsub : ∀ x y : BraidedStructureMonoid r,
      cPair (x, y) = jMonoid x - FreeAbelianGroup.equivOfEquiv
        (BraidedStructureMonoid.leftAction x * (BraidedStructureMonoid.leftAction y)⁻¹) (jMonoid y)
          := by
    intro x y
    simp only [cPair, ← equiv_inv_jMonoid_eq_kMonoid, ← equivOfEquiv_trans]
    rfl
  have hlhs : cPair p = jMonoid (p.1 * u) -
      FreeAbelianGroup.equivOfEquiv (lambdaPair p) (jMonoid (p.2 * u)) := by
    rw [hsub, hj_exp, hj_exp, map_add]
    have hcancel :
        FreeAbelianGroup.equivOfEquiv (lambdaPair p)
          (FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.2) (jMonoid u)) =
        FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.1) (jMonoid u) := by
      rw [← equivOfEquiv_trans]
      congr 2
      ext z
      rw [Equiv.trans_apply, lambdaPair, ← Equiv.Perm.mul_apply, inv_mul_cancel_right]
    rw [hcancel]
    abel
  have hrhs : cPair q = jMonoid (q.1 * v) -
      FreeAbelianGroup.equivOfEquiv (lambdaPair q) (jMonoid (q.2 * v)) := by
    rw [hsub, hj_exp, hj_exp, map_add]
    have hcancel :
        FreeAbelianGroup.equivOfEquiv (lambdaPair q)
          (FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction q.2) (jMonoid v)) =
        FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction q.1) (jMonoid v) := by
      rw [← equivOfEquiv_trans]
      congr 2
      ext z
      rw [Equiv.trans_apply, lambdaPair, ← Equiv.Perm.mul_apply, inv_mul_cancel_right]
    rw [hcancel]
    abel
  refine ⟨?_, hlam⟩
  rw [hlhs, hrhs, h1, h2, hlam]

/-- Characterization of `rightOreRel` by equality of cocycle values `cPair`. -/
theorem rightOreRel_iff_cPair_eq {X : Type u}
    {r : InvolutiveNondegenerateYBESolution X}
      (p q : BraidedStructureMonoid r × BraidedStructureMonoid r) :
    rightOreRel r p q ↔ cPair p = cPair q := by
  refine ⟨fun h ↦ (cPair_eq_of_rightOreRel h).1, fun hc ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := BraidedStructureMonoid.exists_common_right_mul p.1 q.1
  have hp : rightOreRel r p (p.1 * u, p.2 * u) :=
    ⟨u, 1, (mul_one _).symm, (mul_one _).symm⟩
  have hq : rightOreRel r q (q.1 * v, q.2 * v) :=
    ⟨v, 1, (mul_one _).symm, (mul_one _).symm⟩
  have hcp := (cPair_eq_of_rightOreRel hp).1.symm.trans (hc.trans (cPair_eq_of_rightOreRel hq).1)
  simp only [cPair, huv, sub_eq_add_neg] at hcp
  have hkeq : kMonoid (p.2 * u) = kMonoid (q.2 * v) :=
    (FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction (q.1 * v))).injective
      (neg_inj.mp (add_left_cancel hcp))
  have hweq : p.2 * u = q.2 * v :=
    BraidedStructureMonoid.wEquiv.injective (multisetToFreeAbelian_injective hkeq)
  exact ⟨u, v, huv, hweq⟩

/-- Setoid structure on $M(X, r) \times M(X, r)$ for right Ore fractions. -/
def rightOreSetoid {X : Type u} (r : InvolutiveNondegenerateYBESolution X) :
    Setoid (BraidedStructureMonoid r × BraidedStructureMonoid r) where
  r := rightOreRel r
  iseqv :=
    { refl := fun _ ↦ ⟨1, 1, rfl, rfl⟩
      symm := fun ⟨u, v, h1, h2⟩ ↦ ⟨v, u, h1.symm, h2.symm⟩
      trans := fun h₁₂ h₂₃ ↦
        (rightOreRel_iff_cPair_eq _ _).mpr
          (((rightOreRel_iff_cPair_eq _ _).mp h₁₂).trans
            ((rightOreRel_iff_cPair_eq _ _).mp h₂₃)) }

/-- Left right-Ore witness for `a, b : BraidedStructureMonoid r`. -/
noncomputable def oreWitnessL {X : Type u} {r : InvolutiveNondegenerateYBESolution X}
    (a b : BraidedStructureMonoid r) : BraidedStructureMonoid r :=
  Classical.choose (BraidedStructureMonoid.exists_common_right_mul a b)

/-- Right right-Ore witness for `a, b : BraidedStructureMonoid r`. -/
noncomputable def oreWitnessR {X : Type u} {r : InvolutiveNondegenerateYBESolution X}
    (a b : BraidedStructureMonoid r) : BraidedStructureMonoid r :=
  Classical.choose (Classical.choose_spec (BraidedStructureMonoid.exists_common_right_mul a b))

/-- Right-Ore equality `a * oreWitnessL a b = b * oreWitnessR a b`. -/
theorem oreWitness_eq {X : Type u} {r : InvolutiveNondegenerateYBESolution X}
    (a b : BraidedStructureMonoid r) : a * oreWitnessL a b = b * oreWitnessR a b :=
  Classical.choose_spec (Classical.choose_spec (BraidedStructureMonoid.exists_common_right_mul a b))

/-- Pair-level right-Ore fraction multiplication on $M(X, r) \times M(X, r)$. -/
noncomputable def mulPair {X : Type u} {r : InvolutiveNondegenerateYBESolution X}
    (p q : BraidedStructureMonoid r × BraidedStructureMonoid r)
      : BraidedStructureMonoid r × BraidedStructureMonoid r :=
  (p.1 * oreWitnessL p.2 q.1, q.2 * oreWitnessR p.2 q.1)

/-- Cocycle and left-action laws for `mulPair`. -/
theorem cPair_mulPair {X : Type u} {r : InvolutiveNondegenerateYBESolution X}
    (p q : BraidedStructureMonoid r × BraidedStructureMonoid r) :
    cPair (mulPair p q) =
        cPair p + FreeAbelianGroup.equivOfEquiv (lambdaPair p) (cPair q) ∧
      lambdaPair (mulPair p q) = lambdaPair p * lambdaPair q := by
  let u := oreWitnessL p.2 q.1
  let v := oreWitnessR p.2 q.1
  have huv : p.2 * u = q.1 * v := oreWitness_eq p.2 q.1
  have huv_l : BraidedStructureMonoid.leftAction p.2 * BraidedStructureMonoid.leftAction u =
      BraidedStructureMonoid.leftAction q.1 * BraidedStructureMonoid.leftAction v := by
    have h := congrArg BraidedStructureMonoid.leftAction huv
    simpa only [map_mul] using h
  have hlam : lambdaPair (mulPair p q) = lambdaPair p * lambdaPair q := by
    change BraidedStructureMonoid.leftAction (p.1 * u) *
        (BraidedStructureMonoid.leftAction (q.2 * v))⁻¹ =
      (BraidedStructureMonoid.leftAction p.1 * (BraidedStructureMonoid.leftAction p.2)⁻¹) *
        (BraidedStructureMonoid.leftAction q.1 * (BraidedStructureMonoid.leftAction q.2)⁻¹)
    simp only [map_mul, mul_inv_rev]
    have hmid :
        BraidedStructureMonoid.leftAction u * (BraidedStructureMonoid.leftAction v)⁻¹ =
          (BraidedStructureMonoid.leftAction p.2)⁻¹ * BraidedStructureMonoid.leftAction q.1 := by
      have h1 : BraidedStructureMonoid.leftAction u =
          (BraidedStructureMonoid.leftAction p.2)⁻¹ *
            (BraidedStructureMonoid.leftAction q.1 * BraidedStructureMonoid.leftAction v) :=
        eq_inv_mul_of_mul_eq huv_l
      rw [h1]
      group
    rw [mul_assoc (BraidedStructureMonoid.leftAction p.1),
      ← mul_assoc (BraidedStructureMonoid.leftAction u) (BraidedStructureMonoid.leftAction v)⁻¹
        (BraidedStructureMonoid.leftAction q.2)⁻¹,
      hmid]
    group
  have hj_exp : ∀ s t : BraidedStructureMonoid r,
      jMonoid (s * t) =
        jMonoid s + FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction s) (jMonoid t)
          :=
    fun s t ↦ by
      simp only [jMonoid, BraidedStructureMonoid.uEquiv_mul, multisetToFreeAbelian_add,
        multisetToFreeAbelian_map]
  have hsub : ∀ x y : BraidedStructureMonoid r,
      cPair (x, y) = jMonoid x - FreeAbelianGroup.equivOfEquiv
        (lambdaPair (x, y)) (jMonoid y) := by
    intro x y
    simp only [cPair, lambdaPair, ← equiv_inv_jMonoid_eq_kMonoid, ← equivOfEquiv_trans]
    rfl
  have huv_j := congrArg jMonoid huv
  rw [hj_exp, hj_exp] at huv_j
  have huv_lp := congrArg (FreeAbelianGroup.equivOfEquiv (lambdaPair p)) huv_j
  rw [map_add, map_add, ← equivOfEquiv_trans, ← equivOfEquiv_trans] at huv_lp
  have hp2_trans :
      ((BraidedStructureMonoid.leftAction p.2).trans (lambdaPair p) : Equiv.Perm X) =
        BraidedStructureMonoid.leftAction p.1 := by
    ext z
    rw [Equiv.trans_apply, lambdaPair, ← Equiv.Perm.mul_apply, inv_mul_cancel_right]
  have hlamp2_u :
      FreeAbelianGroup.equivOfEquiv (lambdaPair p)
          (FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.2) (jMonoid u)) =
        FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.1) (jMonoid u) := by
    rw [← equivOfEquiv_trans, hp2_trans]
  have huv_lp' :
      FreeAbelianGroup.equivOfEquiv (lambdaPair p) (jMonoid p.2) +
          FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.1) (jMonoid u) =
        FreeAbelianGroup.equivOfEquiv (lambdaPair p) (jMonoid q.1) +
          FreeAbelianGroup.equivOfEquiv
            ((BraidedStructureMonoid.leftAction q.1).trans (lambdaPair p)) (jMonoid v) := by
    simpa only [equivOfEquiv_trans, hlamp2_u] using huv_lp
  have hmul_j :
      FreeAbelianGroup.equivOfEquiv (lambdaPair (mulPair p q)) (jMonoid (q.2 * v)) =
        FreeAbelianGroup.equivOfEquiv (lambdaPair p)
            (FreeAbelianGroup.equivOfEquiv (lambdaPair q) (jMonoid q.2)) +
          FreeAbelianGroup.equivOfEquiv
            ((BraidedStructureMonoid.leftAction q.1).trans (lambdaPair p)) (jMonoid v) := by
    rw [hlam, hj_exp, map_add]
    have h1 :
        FreeAbelianGroup.equivOfEquiv (lambdaPair p * lambdaPair q) (jMonoid q.2) =
          FreeAbelianGroup.equivOfEquiv (lambdaPair p)
            (FreeAbelianGroup.equivOfEquiv (lambdaPair q) (jMonoid q.2)) := by
      rw [← equivOfEquiv_trans]
      rfl
    have h2 :
        FreeAbelianGroup.equivOfEquiv (lambdaPair p * lambdaPair q)
            (FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction q.2) (jMonoid v)) =
          FreeAbelianGroup.equivOfEquiv
            ((BraidedStructureMonoid.leftAction q.1).trans (lambdaPair p)) (jMonoid v) := by
      rw [← equivOfEquiv_trans]
      congr 2
      ext z
      rw [Equiv.trans_apply, Equiv.trans_apply, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        lambdaPair]
      congr 1
      simp only [lambdaPair]
      group
    rw [h1, h2]
  have hmain : cPair (mulPair p q) =
      cPair p + FreeAbelianGroup.equivOfEquiv (lambdaPair p) (cPair q) := by
    rw [hsub (mulPair p q).1 (mulPair p q).2, hsub p.1 p.2, hsub q.1 q.2]
    change jMonoid (p.1 * u) -
        FreeAbelianGroup.equivOfEquiv (lambdaPair (mulPair p q)) (jMonoid (q.2 * v)) = _
    rw [hj_exp p.1 u, hmul_j, map_sub]
    have hdiff :
        FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.1) (jMonoid u) -
            FreeAbelianGroup.equivOfEquiv
              ((BraidedStructureMonoid.leftAction q.1).trans (lambdaPair p)) (jMonoid v) =
          FreeAbelianGroup.equivOfEquiv (lambdaPair p) (jMonoid q.1) -
            FreeAbelianGroup.equivOfEquiv (lambdaPair p) (jMonoid p.2) :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (FreeAbelianGroup.equivOfEquiv
        (lambdaPair p) (jMonoid p.2)), huv_lp', add_comm])
    calc
      jMonoid p.1 + FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.1)
        (jMonoid u) -
          (FreeAbelianGroup.equivOfEquiv (lambdaPair p)
              (FreeAbelianGroup.equivOfEquiv (lambdaPair q) (jMonoid q.2)) +
            FreeAbelianGroup.equivOfEquiv
              ((BraidedStructureMonoid.leftAction q.1).trans (lambdaPair p)) (jMonoid v))
        = (jMonoid p.1 - FreeAbelianGroup.equivOfEquiv (lambdaPair p)
              (FreeAbelianGroup.equivOfEquiv (lambdaPair q) (jMonoid q.2))) +
            (FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.1) (jMonoid u) -
              FreeAbelianGroup.equivOfEquiv
                ((BraidedStructureMonoid.leftAction q.1).trans (lambdaPair p)) (jMonoid v)) := by
                  abel
      _ = (jMonoid p.1 - FreeAbelianGroup.equivOfEquiv (lambdaPair p)
              (FreeAbelianGroup.equivOfEquiv (lambdaPair q) (jMonoid q.2))) +
            (FreeAbelianGroup.equivOfEquiv (lambdaPair p) (jMonoid q.1) -
              FreeAbelianGroup.equivOfEquiv (lambdaPair p) (jMonoid p.2)) := by rw [hdiff]
      _ = (jMonoid p.1 - FreeAbelianGroup.equivOfEquiv (lambdaPair p) (jMonoid p.2)) +
            (FreeAbelianGroup.equivOfEquiv (lambdaPair p) (jMonoid q.1) -
              FreeAbelianGroup.equivOfEquiv (lambdaPair p)
                (FreeAbelianGroup.equivOfEquiv (lambdaPair q) (jMonoid q.2))) := by abel
  exact ⟨hmain, hlam⟩

end OreStructureGroup

/-- The **structure group** $G(X, r)$ of an involutive non-degenerate Yang--Baxter solution
$(X, r)$, constructed as the group of right Ore fractions of
`YangBaxter.BraidedStructureMonoid` $r$. -/
def OreStructureGroup {X : Type u} (r : InvolutiveNondegenerateYBESolution X) : Type u :=
  Quotient (OreStructureGroup.rightOreSetoid r)

namespace OreStructureGroup

variable {X : Type u} {r : InvolutiveNondegenerateYBESolution X}

/-- Descended cocycle map $G(X, r) \to \mathbb{Z}^{(X)}$. -/
noncomputable def cocycleAux (g : OreStructureGroup r) : FreeAbelianGroup X :=
  Quotient.lift cPair (fun _ _ h ↦ (cPair_eq_of_rightOreRel h).1) g

/-- Injectivity of `cocycleAux`. -/
theorem cocycleAux_injective :
    Function.Injective (cocycleAux : OreStructureGroup r → FreeAbelianGroup X) := by
  intro a b h
  refine Quotient.inductionOn₂ a b (fun p q hpq ↦ ?_) h
  exact Quotient.sound ((rightOreRel_iff_cPair_eq p q).mpr hpq)

/-- Canonical `Group` instance on `YangBaxter.OreStructureGroup r`. -/
noncomputable instance instGroup : Group (OreStructureGroup r) where
  one := Quotient.mk (rightOreSetoid r) (1, 1)
  mul := Quotient.lift₂ (fun p q ↦ Quotient.mk (rightOreSetoid r) (mulPair p q))
    fun p₁ p₂ q₁ q₂ hp hq ↦ by
      apply cocycleAux_injective
      change cPair (mulPair p₁ p₂) = cPair (mulPair q₁ q₂)
      rw [(cPair_mulPair p₁ p₂).1, (cPair_mulPair q₁ q₂).1,
        (cPair_eq_of_rightOreRel hp).1, (cPair_eq_of_rightOreRel hp).2,
        (cPair_eq_of_rightOreRel hq).1]
  inv := Quotient.lift (fun p ↦ Quotient.mk (rightOreSetoid r) (p.2, p.1))
    fun p q ⟨u, v, h1, h2⟩ ↦ Quotient.sound ⟨u, v, h2, h1⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun p q s ↦ by
    apply cocycleAux_injective
    change cPair (mulPair (mulPair p q) s) = cPair (mulPair p (mulPair q s))
    rw [(cPair_mulPair (mulPair p q) s).1, (cPair_mulPair p q).1, (cPair_mulPair p q).2,
      (cPair_mulPair p (mulPair q s)).1, (cPair_mulPair q s).1, map_add, ← equivOfEquiv_trans]
    have hmul : ((lambdaPair q).trans (lambdaPair p) : Equiv.Perm X) =
        lambdaPair p * lambdaPair q := rfl
    rw [hmul, add_assoc]
  one_mul a := Quotient.inductionOn a fun p ↦ by
    apply cocycleAux_injective
    change cPair (mulPair (1, 1) p) = cPair p
    rw [(cPair_mulPair (1, 1) p).1]
    have hc1 : cPair ((1, 1) : BraidedStructureMonoid r × BraidedStructureMonoid r) = 0 := by
      simp only [cPair, jMonoid, kMonoid, BraidedStructureMonoid.uEquiv_one,
        BraidedStructureMonoid.wEquiv_one,
        multisetToFreeAbelian_zero, map_zero, sub_self]
    have hl1 : lambdaPair ((1, 1) : BraidedStructureMonoid r × BraidedStructureMonoid r) =
      Equiv.refl X := by
      simp only [lambdaPair, map_one, inv_one, mul_one]
      rfl
    rw [hc1, hl1, zero_add, equivOfEquiv_refl]
  mul_one a := Quotient.inductionOn a fun p ↦ by
    apply cocycleAux_injective
    change cPair (mulPair p (1, 1)) = cPair p
    rw [(cPair_mulPair p (1, 1)).1]
    have hc1 : cPair ((1, 1) : BraidedStructureMonoid r × BraidedStructureMonoid r) = 0 := by
      simp only [cPair, jMonoid, kMonoid, BraidedStructureMonoid.uEquiv_one,
        BraidedStructureMonoid.wEquiv_one,
        multisetToFreeAbelian_zero, map_zero, sub_self]
    rw [hc1, map_zero, add_zero]
  inv_mul_cancel a := Quotient.inductionOn a fun p ↦ by
    apply cocycleAux_injective
    change cPair (mulPair (p.2, p.1) p) =
      cPair ((1, 1) : BraidedStructureMonoid r × BraidedStructureMonoid r)
    rw [(cPair_mulPair (p.2, p.1) p).1]
    have hc1 : cPair ((1, 1) : BraidedStructureMonoid r × BraidedStructureMonoid r) = 0 := by
      simp only [cPair, jMonoid, kMonoid, BraidedStructureMonoid.uEquiv_one,
        BraidedStructureMonoid.wEquiv_one,
        multisetToFreeAbelian_zero, map_zero, sub_self]
    have hinv_c : cPair (p.2, p.1) + FreeAbelianGroup.equivOfEquiv (lambdaPair (p.2, p.1))
        (cPair p) = 0 := by
      have hsub : ∀ x y : BraidedStructureMonoid r,
          cPair (x, y) = jMonoid x - FreeAbelianGroup.equivOfEquiv
            (lambdaPair (x, y)) (jMonoid y) := fun x y ↦ by
        simp only [cPair, lambdaPair, ← equiv_inv_jMonoid_eq_kMonoid, ← equivOfEquiv_trans]
        rfl
      rw [hsub p.2 p.1, hsub p.1 p.2, map_sub, ← equivOfEquiv_trans]
      have heq1 : ((lambdaPair p).trans (lambdaPair (p.2, p.1)) : Equiv.Perm X) =
          Equiv.refl X := by
        ext z
        rw [Equiv.trans_apply, ← Equiv.Perm.mul_apply, lambdaPair, lambdaPair]
        have h1 : (BraidedStructureMonoid.leftAction p.2 *
            (BraidedStructureMonoid.leftAction p.1)⁻¹) *
            (BraidedStructureMonoid.leftAction p.1 *
              (BraidedStructureMonoid.leftAction p.2)⁻¹) = 1 := by
          group
        rw [h1, Equiv.Perm.coe_one, id_eq, Equiv.refl_apply]
      rw [heq1, equivOfEquiv_refl]
      abel
    rw [hinv_c, hc1]

/-- Canonical monoid embedding $M(X, r) \hookrightarrow G(X, r)$. -/
noncomputable def ofMonoid : BraidedStructureMonoid r →* OreStructureGroup r where
  toFun a := Quotient.mk (rightOreSetoid r) (a, 1)
  map_one' := rfl
  map_mul' a b := by
    apply cocycleAux_injective
    change cPair (a * b, (1 : BraidedStructureMonoid r)) = cPair (mulPair (a, 1) (b, 1))
    rw [(cPair_mulPair (a, 1) (b, 1)).1]
    have hsub : ∀ s : BraidedStructureMonoid r, cPair (s, (1 : BraidedStructureMonoid r)) =
      jMonoid s := by
      intro s
      simp only [cPair, kMonoid, BraidedStructureMonoid.wEquiv_one, multisetToFreeAbelian_zero,
        map_zero,
        sub_zero]
    rw [hsub, hsub, hsub]
    have hl : lambdaPair ((a, 1) : BraidedStructureMonoid r × BraidedStructureMonoid r) =
        BraidedStructureMonoid.leftAction a := by
      simp only [lambdaPair, map_one, inv_one, mul_one]
    rw [hl]
    simp only [jMonoid, BraidedStructureMonoid.uEquiv_mul, multisetToFreeAbelian_add,
      multisetToFreeAbelian_map]

/-- Injectivity of `ofMonoid : BraidedStructureMonoid r → OreStructureGroup r`. -/
theorem ofMonoid_injective :
    Function.Injective (ofMonoid : BraidedStructureMonoid r → OreStructureGroup r) := by
  intro a b h
  have hc := congrArg cocycleAux h
  have hsub : ∀ s : BraidedStructureMonoid r, cocycleAux (ofMonoid s) = jMonoid s := fun s ↦ by
    change cPair (s, (1 : BraidedStructureMonoid r)) = jMonoid s
    simp only [cPair, kMonoid, BraidedStructureMonoid.wEquiv_one, multisetToFreeAbelian_zero,
      map_zero,
      sub_zero]
  rw [hsub, hsub] at hc
  exact BraidedStructureMonoid.uEquiv.injective (multisetToFreeAbelian_injective hc)

/-- Canonical generator embedding $X \to G(X, r)$. -/
noncomputable def of (x : X) : OreStructureGroup r :=
  ofMonoid (BraidedStructureMonoid.of x)

/-- The canonical left-action homomorphism $\Lambda : G(X, r) \to \mathrm{Sym}(X)$. -/
noncomputable def leftAction : OreStructureGroup r →* Equiv.Perm X where
  toFun := Quotient.lift lambdaPair fun _ _ h ↦ (cPair_eq_of_rightOreRel h).2
  map_one' := by
    change lambdaPair ((1, 1) : BraidedStructureMonoid r × BraidedStructureMonoid r) = 1
    simp only [lambdaPair, map_one, inv_one, mul_one]
  map_mul' a b := Quotient.inductionOn₂ a b fun p q ↦ by
    change lambdaPair (mulPair p q) = lambdaPair p * lambdaPair q
    exact (cPair_mulPair p q).2

@[simp, grind =]
theorem leftAction_of (x : X) : leftAction (of x : OreStructureGroup r) = r.leftPerm x := by
  change BraidedStructureMonoid.leftAction (BraidedStructureMonoid.of x) *
      (BraidedStructureMonoid.leftAction (1 : BraidedStructureMonoid r))⁻¹ = r.leftPerm x
  simp only [map_one, inv_one, mul_one, BraidedStructureMonoid.leftAction_of]

private theorem equivOfEquiv_self_inv_mul {α : Type*} (g : Equiv.Perm α)
    (z : FreeAbelianGroup α) :
    FreeAbelianGroup.equivOfEquiv g (FreeAbelianGroup.equivOfEquiv g⁻¹ z) = z := by
  rw [← equivOfEquiv_trans]
  have hrefl : ((g⁻¹.trans g : Equiv.Perm α)) = Equiv.refl α := by
    ext x
    rw [Equiv.trans_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq,
      Equiv.refl_apply]
  rw [hrefl, equivOfEquiv_refl]

/-- Canonical bijective $1$-cocycle $G(X, r) \simeq \mathbb{Z}^{(X)}$ satisfying
$\pi(a \cdot b) = \pi(a) + \Lambda_a(\pi(b))$. -/
noncomputable def cocycleEquiv : OreStructureGroup r ≃ FreeAbelianGroup X where
  toFun := cocycleAux
  invFun f :=
    let pq := freeAbelianSplit f
    let a := BraidedStructureMonoid.uEquiv.symm pq.1
    let b := BraidedStructureMonoid.wEquiv.symm (pq.2.map ⇑(BraidedStructureMonoid.leftAction a)⁻¹)
    Quotient.mk (rightOreSetoid r) (a, b)
  left_inv a := by
    apply cocycleAux_injective
    dsimp only
    change cPair _ = cocycleAux a
    simp only [cPair, jMonoid, kMonoid, Equiv.apply_symm_apply, multisetToFreeAbelian_map]
    rw [equivOfEquiv_self_inv_mul]
    exact multisetToFreeAbelian_freeAbelianSplit (cocycleAux a)
  right_inv z := by
    change cPair _ = z
    simp only [cPair, jMonoid, kMonoid, Equiv.apply_symm_apply, multisetToFreeAbelian_map]
    rw [equivOfEquiv_self_inv_mul]
    exact multisetToFreeAbelian_freeAbelianSplit z

@[simp, grind =]
theorem cocycleEquiv_one : cocycleEquiv (1 : OreStructureGroup r) = 0 := by
  change cPair ((1, 1) : BraidedStructureMonoid r × BraidedStructureMonoid r) = 0
  simp only [cPair, jMonoid, kMonoid, BraidedStructureMonoid.uEquiv_one,
    BraidedStructureMonoid.wEquiv_one,
    multisetToFreeAbelian_zero, map_zero, sub_self]

@[simp, grind =]
theorem cocycleEquiv_of (x : X) :
    cocycleEquiv (of x : OreStructureGroup r) = FreeAbelianGroup.of x := by
  change cPair (BraidedStructureMonoid.of x, (1 : BraidedStructureMonoid r)) = FreeAbelianGroup.of x
  simp only [cPair, jMonoid, kMonoid, BraidedStructureMonoid.uEquiv_of,
    BraidedStructureMonoid.wEquiv_one,
    multisetToFreeAbelian_singleton, multisetToFreeAbelian_zero, map_zero, sub_zero]

@[simp, grind =]
theorem cocycleEquiv_mul (a b : OreStructureGroup r) :
    cocycleEquiv (a * b) =
      cocycleEquiv a + FreeAbelianGroup.equivOfEquiv (leftAction a) (cocycleEquiv b) :=
  Quotient.inductionOn₂ a b fun p q ↦ (cPair_mulPair p q).1

/-- Injectivity of the generator embedding `of : X → OreStructureGroup r`. -/
theorem of_injective : Function.Injective (of : X → OreStructureGroup r) := by
  intro x y h
  have hc := congrArg cocycleEquiv h
  rw [cocycleEquiv_of, cocycleEquiv_of] at hc
  exact FreeAbelianGroup.of_injective hc

/-- Every element of `OreStructureGroup r` is a right fraction `ofMonoid a * (ofMonoid b)⁻¹`. -/
theorem exists_eq_ofMonoid_mul_inv (g : OreStructureGroup r) :
    ∃ a b : BraidedStructureMonoid r, g = ofMonoid a * (ofMonoid b)⁻¹ := by
  induction g using Quotient.inductionOn with
  | _ p =>
    refine ⟨p.1, p.2, ?_⟩
    apply cocycleAux_injective
    change cPair p = cocycleEquiv (ofMonoid p.1 * (ofMonoid p.2)⁻¹)
    rw [cocycleEquiv_mul]
    have hinv : cocycleEquiv (ofMonoid p.2)⁻¹ =
        -(FreeAbelianGroup.equivOfEquiv (leftAction (ofMonoid p.2))⁻¹
          (cocycleEquiv (ofMonoid p.2))) := by
      have h0 := cocycleEquiv_mul (ofMonoid p.2)⁻¹ (ofMonoid p.2)
      rw [inv_mul_cancel, cocycleEquiv_one, MonoidHom.map_inv] at h0
      exact eq_neg_of_add_eq_zero_left h0.symm
    rw [hinv]
    have hsub : ∀ s : BraidedStructureMonoid r, cocycleEquiv (ofMonoid s) = jMonoid s := fun s ↦ by
      change cPair (s, (1 : BraidedStructureMonoid r)) = jMonoid s
      simp only [cPair, kMonoid, BraidedStructureMonoid.wEquiv_one, multisetToFreeAbelian_zero,
        map_zero, sub_zero]
    have hl : ∀ s : BraidedStructureMonoid r,
        leftAction (ofMonoid s) = BraidedStructureMonoid.leftAction s := fun s ↦ by
      change BraidedStructureMonoid.leftAction s *
          (BraidedStructureMonoid.leftAction (1 : BraidedStructureMonoid r))⁻¹ =
        BraidedStructureMonoid.leftAction s
      simp only [map_one, inv_one, mul_one]
    rw [hsub, hsub, hl, hl]
    change cPair p = jMonoid p.1 +
        FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.1)
          (-(FreeAbelianGroup.equivOfEquiv (BraidedStructureMonoid.leftAction p.2)⁻¹
            (jMonoid p.2)))
    rw [map_neg, equiv_inv_jMonoid_eq_kMonoid]
    exact sub_eq_add_neg _ _

/-- The image of $X$ generates the structure group $G(X, r)$. -/
theorem subgroup_closure_range_of :
    Subgroup.closure (Set.range (of : X → OreStructureGroup r)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hmon : ∀ s : BraidedStructureMonoid r,
      ofMonoid s ∈ Subgroup.closure (Set.range (of : X → OreStructureGroup r)) := by
    intro s
    induction s using BraidedStructureMonoid.induction_on with
    | one =>
      rw [map_one]
      exact one_mem _
    | mul_of x s ih =>
      rw [map_mul]
      exact mul_mem (Subgroup.subset_closure ⟨x, rfl⟩) ih
  obtain ⟨a, b, rfl⟩ := exists_eq_ofMonoid_mul_inv g
  exact mul_mem (hmon a) (inv_mem (hmon b))

end OreStructureGroup

end YangBaxter
