module

public import PaperLib.Algebra.Order.Hoop.Filter
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Logic.Propositional.BasicLogic.Specialization

/-!
# Finite Hoops, Wajsberg–Chang Equivalence, and the Blok–Ferreirim Simplicity Theorem

This module develops the bounded distributive lattice API (`PaperLib.Hoop.finBot`,
`PaperLib.Hoop.finSup`) of finite Bosbach–Büchi–Owens hoops (`PaperLib.Hoop`), introduces simple
hoops (`PaperLib.Hoop.IsSimple`), Wajsberg hoops (`PaperLib.Hoop.IsWajsberg`), and MV-chain hoops
(`PaperLib.Hoop.IsMVChainHoop`), establishes the bidirectional equivalence between bounded Wajsberg
hoops and Chang `MVAlgebra`s together with the characterization `idempotents M = {⊥, 1}` for
MV-chain hoops, proves the Blok–Ferreirim simplicity theorem `IsSimple A ↔ IsMVChainHoop A` for
finite hoops along with nilpotence of non-unit elements, and constructs the concrete
`(n + 1)`-element Łukasiewicz MV-chain hoops `PaperLib.Hoop.LukasiewiczChain n`.

## Main definitions

- `PaperLib.Hoop.finiteBoundedOrder`, `PaperLib.Hoop.finBot`, `PaperLib.Hoop.finSup`,
  `PaperLib.HoopEquiv.filterOrderIso`.
- `PaperLib.Hoop.IsSimple`, `PaperLib.Hoop.IsWajsberg`, `PaperLib.Hoop.IsMVChainHoop`.
- `PaperLib.Hoop.IsWajsberg.toMVAlgebra`, `PaperLib.Hoop.IsWajsberg.equivAsHoop`.
- `PaperLib.Hoop.LukasiewiczChain`, `PaperLib.Hoop.Lukasiewicz3Hoop`.

## Main results

- `PaperLib.Hoop.isLUB_finSup`, `PaperLib.Hoop.mul_finSup`, `PaperLib.Hoop.finSup_imp`,
  `PaperLib.Hoop.inf_finSup_left`, `PaperLib.Hoop.finSup_inf_left`,
  `PaperLib.Hoop.Filter.mkQuot_finSup`, `PaperLib.HoopEquiv.map_finBot`,
  `PaperLib.HoopEquiv.map_finSup`.
- `PaperLib.Hoop.isSimple_iff_card_filter`, `PaperLib.HoopEquiv.isSimple_iff`,
  `PaperLib.Hoop.IsWajsberg.isLUB_imp_imp`, `PaperLib.HoopEquiv.isWajsberg_iff`,
  `PaperLib.HoopEquiv.isMVChainHoop_iff`.
- `PaperLib.MVAlgebra.isWajsberg_asHoop`, `PaperLib.MVAlgebra.isMVChainHoop_asHoop_iff`,
  `PaperLib.Hoop.isMVChainHoop_iff_exists_mvAlgebra`,
  `PaperLib.Hoop.isMVChainHoop_iff_exists_finite_mvAlgebra`.
- `PaperLib.Hoop.IsMVChainHoop.idempotents_eq`, `PaperLib.Hoop.IsMVChainHoop.idempotents_eq_finBot`,
  `PaperLib.Hoop.IsMVChainHoop.exists_pow_eq_finBot`, `PaperLib.Hoop.IsSimple.exists_pow_eq_bot`,
  `PaperLib.Hoop.IsSimple.exists_pow_eq_finBot`, `PaperLib.Hoop.isSimple_iff_isMVChainHoop`.
- `PaperLib.Hoop.card_lukasiewiczChain`, `PaperLib.Hoop.isMVChainHoop_lukasiewiczChain`,
  `PaperLib.Hoop.isSimple_lukasiewiczChain`, `PaperLib.Hoop.isMVChainHoop_bool`,
  `PaperLib.Hoop.isSimple_bool`, `PaperLib.Hoop.exists_mul_self_ne_lukasiewicz3Hoop`.

## References

- W. J. Blok and I. M. A. Ferreirim, *On the structure of hoops*, Algebra Universalis 43 (2000),
  233–257, DOI `10.1007/s000120050156`.
- C. C. Chang, *Algebraic analysis of many valued logics*, Transactions of the American
  Mathematical Society 88 (1958), 467–490, DOI `10.1090/s0002-9947-1958-0094302-9`.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Elsevier, Amsterdam, 2007, DOI `10.1016/s0049-237x(07)x8002-9`.
-/

public section

namespace PaperLib

open scoped Hoop

namespace Hoop

/-! ### Bounded Hoop Calculus (`[OrderBot A]`) and Antitonicity of Powers -/

section OrderBotCalculus
variable {A : Type*} [Hoop A]

/-- Consecutive natural powers in any hoop decrease: `x ^ (n + 1) ≤ x ^ n`. -/
theorem pow_succ_le_pow (x : A) (n : ℕ) : x ^ (n + 1) ≤ x ^ n :=
  pow_succ x n ▸ mul_le_left (x ^ n) x

/-- The power map `n ↦ x ^ n` on any hoop is antitone. -/
theorem pow_anti (x : A) : Antitone (fun n : ℕ ↦ x ^ n) :=
  antitone_nat_of_succ_le (pow_succ_le_pow x)

section WithOrderBot
variable [OrderBot A]

@[simp, grind =] theorem bot_imp (x : A) : (⊥ : A) ⇝ x = 1 :=
  le_iff_imp_eq_one.mp bot_le

@[simp, grind =] theorem mul_bot (x : A) : x * (⊥ : A) = ⊥ :=
  le_bot_iff.mp (mul_le_right x ⊥)

@[simp, grind =] theorem bot_mul (x : A) : (⊥ : A) * x = ⊥ :=
  le_bot_iff.mp (mul_le_left ⊥ x)

/-- The least element `⊥` of a bounded hoop is idempotent. -/
theorem bot_mem_idempotents : (⊥ : A) ∈ idempotents A := mul_bot ⊥

/-- In a nontrivial bounded hoop, `⊥ ≠ 1`. -/
theorem bot_ne_one [Nontrivial A] : (⊥ : A) ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : A)
  exact hx (one_le_iff.mp (h ▸ bot_le))

end WithOrderBot
end OrderBotCalculus

/-! ### Canonical Finite Hoop Bottom (`finBot`) and Binary Join (`finSup`) API -/

section FiniteHoopAPI

/-- Every finite hoop carries a canonical `BoundedOrder` combining `Hoop.finiteOrderBot` and
`OrderTop A`. -/
@[expose, instance_reducible]
noncomputable def finiteBoundedOrder (A : Type*) [Hoop A] [Finite A] : BoundedOrder A :=
  { finiteOrderBot A, (inferInstance : OrderTop A) with }

/-- Canonical least element of a finite hoop `A`, defined as `(Hoop.finiteOrderBot A).bot` without
installing a global `OrderBot A` instance that could conflict on concrete carriers. -/
@[expose] noncomputable def finBot (A : Type*) [Hoop A] [Finite A] : A :=
  (finiteOrderBot A).bot

/-- Definitional expansion of `Hoop.finBot`. -/
theorem finBot_def (A : Type*) [Hoop A] [Finite A] : finBot A = (finiteOrderBot A).bot := rfl

section FinBotLemmas
variable {A : Type*} [Hoop A] [Finite A]

@[simp] theorem finBot_le (x : A) : finBot A ≤ x := (finiteOrderBot A).bot_le x

@[simp, grind =] theorem le_finBot_iff {x : A} : x ≤ finBot A ↔ x = finBot A :=
  ⟨fun h ↦ le_antisymm h (finBot_le x), fun h ↦ h ▸ le_rfl⟩

@[simp, grind =] theorem finBot_imp (x : A) : finBot A ⇝ x = 1 :=
  le_iff_imp_eq_one.mp (finBot_le x)

@[simp, grind =] theorem mul_finBot (x : A) : x * finBot A = finBot A :=
  le_finBot_iff.mp (mul_le_right x (finBot A))

@[simp, grind =] theorem finBot_mul (x : A) : finBot A * x = finBot A :=
  le_finBot_iff.mp (mul_le_left (finBot A) x)

/-- The canonical least element `finBot A` of a finite hoop is idempotent. -/
theorem finBot_mem_idempotents : finBot A ∈ idempotents A := mul_finBot (finBot A)

/-- In any nontrivial finite hoop, `finBot A ≠ 1`. -/
theorem finBot_ne_one [Nontrivial A] : finBot A ≠ 1 := by
  let _ := finiteOrderBot A
  exact bot_ne_one

/-- When `A` already carries a compatible `OrderBot A`, `finBot A` equals `⊥`. -/
theorem finBot_eq_bot [OrderBot A] : finBot A = ⊥ :=
  le_antisymm (finBot_le ⊥) bot_le

end FinBotLemmas

/-- Canonical binary join in a finite hoop `A`, defined via `(Hoop.finiteDistribLattice A).toMax`
without installing a global `SemilatticeSup A` instance that could conflict on concrete carriers. -/
@[expose] noncomputable def finSup {A : Type*} [Hoop A] [Finite A] (x y : A) : A :=
  @Max.max A (finiteDistribLattice A).toMax x y

/-- Definitional expansion of `Hoop.finSup`. -/
theorem finSup_def {A : Type*} [Hoop A] [Finite A] (x y : A) :
    finSup x y = @Max.max A (finiteDistribLattice A).toMax x y := rfl

section FinSupLemmas
variable {A : Type*} [Hoop A] [Finite A]

@[simp] theorem le_finSup_left (x y : A) : x ≤ finSup x y :=
  @le_sup_left A (finiteDistribLattice A).toSemilatticeSup x y

@[simp] theorem le_finSup_right (x y : A) : y ≤ finSup x y :=
  @le_sup_right A (finiteDistribLattice A).toSemilatticeSup x y

/-- Least-upper-bound eliminator for `finSup`: `x ≤ z → y ≤ z → finSup x y ≤ z`. -/
theorem finSup_le {x y z : A} (hx : x ≤ z) (hy : y ≤ z) : finSup x y ≤ z :=
  @sup_le A (finiteDistribLattice A).toSemilatticeSup x y z hx hy

@[simp, grind =] theorem finSup_le_iff {x y z : A} : finSup x y ≤ z ↔ x ≤ z ∧ y ≤ z :=
  @sup_le_iff A (finiteDistribLattice A).toSemilatticeSup x y z

/-- `finSup x y` is the least upper bound of `{x, y}` in the natural order of a finite hoop. -/
theorem isLUB_finSup (x y : A) : IsLUB {x, y} (finSup x y) :=
  ⟨by rintro t (rfl | rfl); exacts [le_finSup_left t y, le_finSup_right x t],
   fun _ hz ↦ finSup_le (hz (Set.mem_insert x {y})) (hz (Set.mem_insert_of_mem x rfl))⟩

/-- Commutativity of `finSup` in a finite hoop. -/
theorem finSup_comm (x y : A) : finSup x y = finSup y x :=
  @sup_comm A (finiteDistribLattice A).toSemilatticeSup x y

/-- Associativity of `finSup` in a finite hoop. -/
theorem finSup_assoc (x y z : A) : finSup (finSup x y) z = finSup x (finSup y z) :=
  @sup_assoc A (finiteDistribLattice A).toSemilatticeSup x y z

@[simp, grind =] theorem finSup_idem (x : A) : finSup x x = x :=
  @sup_idem A (finiteDistribLattice A).toSemilatticeSup x

@[simp, grind =] theorem finSup_one (x : A) : finSup x 1 = 1 :=
  le_antisymm (le_one _) (le_finSup_right x 1)

@[simp, grind =] theorem one_finSup (x : A) : finSup 1 x = 1 :=
  le_antisymm (le_one _) (le_finSup_left 1 x)

@[simp, grind =] theorem finSup_finBot (x : A) : finSup x (finBot A) = x :=
  le_antisymm (finSup_le le_rfl (finBot_le x)) (le_finSup_left x _)

@[simp, grind =] theorem finBot_finSup (x : A) : finSup (finBot A) x = x :=
  le_antisymm (finSup_le (finBot_le x) le_rfl) (le_finSup_right _ x)

/-- `finSup x y = y` holds iff `x ≤ y`. -/
theorem finSup_eq_right_iff {x y : A} : finSup x y = y ↔ x ≤ y :=
  ⟨fun h ↦ h ▸ le_finSup_left x y, fun h ↦ le_antisymm (finSup_le h le_rfl) (le_finSup_right x y)⟩

/-- `finSup x y = x` holds iff `y ≤ x`. -/
theorem finSup_eq_left_iff {x y : A} : finSup x y = x ↔ y ≤ x :=
  ⟨fun h ↦ h ▸ le_finSup_right x y, fun h ↦ le_antisymm (finSup_le le_rfl h) (le_finSup_left x y)⟩

/-- Left distributivity of hoop multiplication over `finSup`. -/
theorem mul_finSup (x y z : A) : x * finSup y z = finSup (x * y) (x * z) :=
  mul_sup_of_isLUB (isLUB_finSup y z) (isLUB_finSup (x * y) (x * z))

/-- Right distributivity of hoop multiplication over `finSup`. -/
theorem finSup_mul (x y z : A) : finSup x y * z = finSup (x * z) (y * z) := by
  rw [mul_comm, mul_finSup, mul_comm z x, mul_comm z y]

/-- Residuation out of `finSup` turns binary joins into binary meets. -/
theorem finSup_imp (x y z : A) : finSup x y ⇝ z = (x ⇝ z) ⊓ (y ⇝ z) :=
  imp_of_isLUB z (isLUB_finSup x y)

/-- Left distributivity of meet `⊓` over `finSup` in a finite hoop. -/
theorem inf_finSup_left (x y z : A) : x ⊓ finSup y z = finSup (x ⊓ y) (x ⊓ z) :=
  inf_sup_left_of_isLUB (isLUB_finSup y z) (isLUB_finSup (x ⊓ y) (x ⊓ z))

/-- Right distributivity of meet `⊓` over `finSup` in a finite hoop. -/
theorem inf_finSup_right (x y z : A) : finSup x y ⊓ z = finSup (x ⊓ z) (y ⊓ z) := by
  rw [inf_comm, inf_finSup_left, inf_comm z x, inf_comm z y]

/-- Left distributivity of `finSup` over meet `⊓` in a finite hoop. -/
theorem finSup_inf_left (x y z : A) : finSup x (y ⊓ z) = finSup x y ⊓ finSup x z :=
  @sup_inf_left A (finiteDistribLattice A) x y z

/-- Right distributivity of `finSup` over meet `⊓` in a finite hoop. -/
theorem finSup_inf_right (x y z : A) : finSup (x ⊓ y) z = finSup x z ⊓ finSup y z :=
  @sup_inf_right A (finiteDistribLattice A) x y z

/-- When `A` carries a compatible join `⊔` (`Std.LawfulOrderSup A`), `finSup` agrees with `⊔`. -/
theorem finSup_eq_sup [Max A] [Std.LawfulOrderSup A] (x y : A) :
    finSup x y = x ⊔ y :=
  le_antisymm
    (finSup_le ((Std.LawfulOrderSup.max_le_iff x y (x ⊔ y)).mp le_rfl).1
      ((Std.LawfulOrderSup.max_le_iff x y (x ⊔ y)).mp le_rfl).2)
    ((Std.LawfulOrderSup.max_le_iff x y (finSup x y)).mpr
      ⟨le_finSup_left x y, le_finSup_right x y⟩)

end FinSupLemmas

/-- Quotient projections on finite hoops preserve `finSup`. -/
@[simp, grind =] theorem Filter.mkQuot_finSup {A : Type*} [Hoop A] [Finite A]
    (F : Filter A) (x y : A) :
    F.mkQuot (finSup x y) = finSup (F.mkQuot x) (F.mkQuot y) :=
  (F.isLUB_mkQuot (isLUB_finSup x y)).unique (isLUB_finSup (F.mkQuot x) (F.mkQuot y))

/-- The filter lattice `Filter A` of a finite hoop `A` is finite. -/
instance Filter.instFinite {A : Type*} [Hoop A] [Finite A] : Finite (Filter A) :=
  Finite.of_injective (SetLike.coe : Filter A → Set A) SetLike.coe_injective

end FiniteHoopAPI
end Hoop

namespace HoopEquiv
section FinitePreservation
variable {A B : Type*} [Hoop A] [Hoop B]

/-- Every hoop isomorphism induces an order isomorphism on filter lattices via `Filter.comap`. -/
@[expose] def filterOrderIso (e : A ≃ₕ B) : Hoop.Filter A ≃o Hoop.Filter B where
  toFun F := Hoop.Filter.comap e.symm.toHoopHom F
  invFun G := Hoop.Filter.comap e.toHoopHom G
  left_inv F := Hoop.Filter.ext fun x ↦ by simp
  right_inv G := Hoop.Filter.ext fun y ↦ by simp
  map_rel_iff' {F₁ F₂} :=
    ⟨fun h x hx ↦ by
      have hx' : e.symm (e x) ∈ F₁ := (e.symm_apply_apply x).symm ▸ hx
      exact (e.symm_apply_apply x) ▸ h hx',
     fun h y hy ↦ h hy⟩

@[simp, grind =] theorem mem_filterOrderIso_iff (e : A ≃ₕ B) {F : Hoop.Filter A} {y : B} :
    y ∈ e.filterOrderIso F ↔ e.symm y ∈ F := Iff.rfl

@[simp, grind =] theorem filterOrderIso_symm (e : A ≃ₕ B) :
    e.filterOrderIso.symm = e.symm.filterOrderIso := rfl

/-- Hoop isomorphisms between finite hoops preserve `Hoop.finBot`. -/
@[simp, grind =] theorem map_finBot [Finite A] [Finite B] (e : A ≃ₕ B) :
    e (Hoop.finBot A) = Hoop.finBot B :=
  le_antisymm
    (by rw [← e.apply_symm_apply (Hoop.finBot B), e.map_le_map_iff]; exact Hoop.finBot_le _)
    (Hoop.finBot_le _)

/-- Hoop isomorphisms between finite hoops preserve `Hoop.finSup`. -/
@[simp, grind =] theorem map_finSup [Finite A] [Finite B] (e : A ≃ₕ B) (x y : A) :
    e (Hoop.finSup x y) = Hoop.finSup (e x) (e y) :=
  (e.map_isLUB_pair (Hoop.isLUB_finSup x y)).unique (Hoop.isLUB_finSup (e x) (e y))

end FinitePreservation
end HoopEquiv

/-! ### Simple Hoops, Wajsberg Hoops, and MV-Chain Hoops -/

namespace Hoop
open scoped Hoop

/-- A hoop `A` is *simple* if it is nontrivial and its only multiplicative filters are `⊥ = {1}`
and `⊤ = Set.univ`. -/
@[expose] def IsSimple (A : Type*) [Hoop A] : Prop :=
  Nontrivial A ∧ ∀ F : Filter A, F = ⊥ ∨ F = ⊤

/-- Definitional expansion of `Hoop.IsSimple`. -/
theorem isSimple_def (A : Type*) [Hoop A] :
    IsSimple A = (Nontrivial A ∧ ∀ F : Filter A, F = ⊥ ∨ F = ⊤) := rfl

@[grind =] theorem isSimple_iff {A : Type*} [Hoop A] :
    IsSimple A ↔ Nontrivial A ∧ ∀ F : Filter A, F = ⊥ ∨ F = ⊤ := Iff.rfl

/-- Every simple hoop is nontrivial. -/
theorem IsSimple.nontrivial {A : Type*} [Hoop A] (h : IsSimple A) : Nontrivial A := h.1

/-- Every filter of a simple hoop equals either `⊥` or `⊤`. -/
theorem IsSimple.eq_bot_or_eq_top {A : Type*} [Hoop A] (h : IsSimple A) (F : Filter A) :
    F = ⊥ ∨ F = ⊤ := h.2 F

/-- No subsingleton hoop is simple. -/
theorem not_isSimple_of_subsingleton (A : Type*) [Hoop A] [Subsingleton A] : ¬ IsSimple A :=
  fun h ↦ @false_of_nontrivial_of_subsingleton A h.nontrivial _

/-- A hoop `A` is simple if and only if its filter lattice has cardinality `2`. -/
theorem isSimple_iff_card_filter {A : Type*} [Hoop A] :
    IsSimple A ↔ Nat.card (Filter A) = 2 := by
  refine ⟨fun ⟨hnt, hF⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · have hbt : (⊥ : Filter A) ≠ ⊤ := by
      obtain ⟨x, hx⟩ := @exists_ne A hnt 1
      intro h
      exact hx (Filter.mem_bot_iff.mp (h.symm ▸ Filter.mem_top x))
    classical
    let e : Bool ≃ Filter A :=
      { toFun b := cond b ⊤ ⊥
        invFun F := decide (F = ⊤)
        left_inv b := by cases b <;> simp [hbt]
        right_inv F := by
          rcases hF F with rfl | rfl <;> simp [hbt] }
    exact (Nat.card_congr e.symm).trans (by simp)
  · have hfin : Finite (Filter A) := Nat.finite_of_card_ne_zero (by omega)
    have hnt : Nontrivial A := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hsubF : Subsingleton (Filter A) :=
        ⟨fun F G ↦ Filter.ext fun x ↦ by
          rw [@Subsingleton.elim A hsub x 1]
          exact ⟨fun _ ↦ G.one_mem, fun _ ↦ F.one_mem⟩⟩
      have h1 : Nat.card (Filter A) = 1 := @Nat.card_unique (Filter A) ⟨⊥⟩ hsubF
      omega
    refine ⟨hnt, fun F ↦ ?_⟩
    by_contra! hF
    obtain ⟨hFb, hFt⟩ := hF
    have hbt : (⊥ : Filter A) ≠ ⊤ := by
      obtain ⟨x, hx⟩ := @exists_ne A hnt 1
      intro h
      exact hx (Filter.mem_bot_iff.mp (h.symm ▸ Filter.mem_top x))
    let f : Fin 3 → Filter A := fun i ↦
      if i.1 = 0 then ⊥ else if i.1 = 1 then ⊤ else F
    have hinj : Function.Injective f := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> try omega
      all_goals dsimp [f] at hij
      · exact (hbt hij).elim
      · exact (hFb hij.symm).elim
      · exact (hbt hij.symm).elim
      · exact (hFt hij.symm).elim
      · exact (hFb hij).elim
      · exact (hFt hij).elim
    have hle : Nat.card (Fin 3) ≤ Nat.card (Filter A) := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_fin] at hle
    omega

/-- A hoop `A` is a *Wajsberg hoop* if `(x ⇝ y) ⇝ y = (y ⇝ x) ⇝ x` holds for all `x, y : A`. -/
@[expose] def IsWajsberg (A : Type*) [Hoop A] : Prop :=
  ∀ x y : A, (x ⇝ y) ⇝ y = (y ⇝ x) ⇝ x

/-- Definitional expansion of `Hoop.IsWajsberg`. -/
theorem isWajsberg_def (A : Type*) [Hoop A] :
    IsWajsberg A = (∀ x y : A, (x ⇝ y) ⇝ y = (y ⇝ x) ⇝ x) := rfl

@[grind =] theorem isWajsberg_iff {A : Type*} [Hoop A] :
    IsWajsberg A ↔ ∀ x y : A, (x ⇝ y) ⇝ y = (y ⇝ x) ⇝ x := Iff.rfl

/-- In any Wajsberg hoop, `(x ⇝ y) ⇝ y` is the least upper bound of `{x, y}`. -/
theorem IsWajsberg.isLUB_imp_imp {A : Type*} [Hoop A] (h : IsWajsberg A) (x y : A) :
    IsLUB {x, y} ((x ⇝ y) ⇝ y) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro t (rfl | rfl)
    · exact le_imp_imp_self t y
    · exact le_imp (x ⇝ t) t
  · have hxz : x ≤ z := hz (Set.mem_insert x {y})
    have hyz : y ≤ z := hz (Set.mem_insert_of_mem x rfl)
    calc
      (x ⇝ y) ⇝ y ≤ (z ⇝ y) ⇝ y := imp_le_imp_right (imp_le_imp_right hxz y) y
      _ = (y ⇝ z) ⇝ z := h z y
      _ = z := by rw [le_iff_imp_eq_one.mp hyz, one_imp]

/-- In a finite Wajsberg hoop, `(x ⇝ y) ⇝ y` equals `finSup x y`. -/
theorem IsWajsberg.imp_imp_eq_finSup {A : Type*} [Hoop A] [Finite A]
    (h : IsWajsberg A) (x y : A) :
    (x ⇝ y) ⇝ y = finSup x y :=
  (h.isLUB_imp_imp x y).unique (isLUB_finSup x y)

/-- A hoop `A` is an *MV-chain hoop* if it is nontrivial, possesses a least element, is totally
ordered by `≤`, and satisfies the Wajsberg identity. -/
@[expose] def IsMVChainHoop (A : Type*) [Hoop A] : Prop :=
  Nontrivial A ∧ (∃ b : A, ∀ x : A, b ≤ x) ∧ Std.Total (· ≤ · : A → A → Prop) ∧ IsWajsberg A

/-- Definitional expansion of `Hoop.IsMVChainHoop`. -/
theorem isMVChainHoop_def (A : Type*) [Hoop A] :
    IsMVChainHoop A =
      (Nontrivial A ∧ (∃ b : A, ∀ x : A, b ≤ x) ∧
        Std.Total (· ≤ · : A → A → Prop) ∧ IsWajsberg A) := rfl

@[grind =] theorem isMVChainHoop_iff {A : Type*} [Hoop A] :
    IsMVChainHoop A ↔
      Nontrivial A ∧ (∃ b : A, ∀ x : A, b ≤ x) ∧
        Std.Total (· ≤ · : A → A → Prop) ∧ IsWajsberg A := Iff.rfl

/-- Every MV-chain hoop is nontrivial. -/
theorem IsMVChainHoop.nontrivial {A : Type*} [Hoop A] (h : IsMVChainHoop A) : Nontrivial A := h.1

/-- Every MV-chain hoop possesses a least element. -/
theorem IsMVChainHoop.exists_bot {A : Type*} [Hoop A] (h : IsMVChainHoop A) :
    ∃ b : A, ∀ x : A, b ≤ x := h.2.1

/-- The natural order of an MV-chain hoop is total (`Std.Total`). -/
theorem IsMVChainHoop.total {A : Type*} [Hoop A] (h : IsMVChainHoop A) :
    Std.Total (· ≤ · : A → A → Prop) := h.2.2.1

/-- Any two elements of an MV-chain hoop are comparable under `≤`. -/
theorem IsMVChainHoop.le_total {A : Type*} [Hoop A] (h : IsMVChainHoop A) (x y : A) :
    x ≤ y ∨ y ≤ x := h.2.2.1.total x y

/-- Every MV-chain hoop satisfies the Wajsberg identity. -/
theorem IsMVChainHoop.isWajsberg {A : Type*} [Hoop A] (h : IsMVChainHoop A) : IsWajsberg A :=
  h.2.2.2

end Hoop

namespace HoopEquiv
section PredicateInvariance
variable {A B : Type*} [Hoop A] [Hoop B]

/-- Hoop isomorphisms preserve simplicity (`Hoop.IsSimple`). -/
theorem isSimple_iff (e : A ≃ₕ B) : Hoop.IsSimple A ↔ Hoop.IsSimple B := by
  refine ⟨fun ⟨hnt, hF⟩ ↦ ⟨e.toEquiv.symm.nontrivial, fun G ↦ ?_⟩,
    fun ⟨hnt, hG⟩ ↦ ⟨e.toEquiv.nontrivial, fun F ↦ ?_⟩⟩
  · rcases hF (e.filterOrderIso.symm G) with h | h
    · left
      exact (e.filterOrderIso.apply_symm_apply G).symm.trans
        (by rw [h]; exact e.filterOrderIso.map_bot)
    · right
      exact (e.filterOrderIso.apply_symm_apply G).symm.trans
        (by rw [h]; exact e.filterOrderIso.map_top)
  · rcases hG (e.filterOrderIso F) with h | h
    · left
      exact (e.filterOrderIso.symm_apply_apply F).symm.trans
        (by rw [h]; exact e.filterOrderIso.symm.map_bot)
    · right
      exact (e.filterOrderIso.symm_apply_apply F).symm.trans
        (by rw [h]; exact e.filterOrderIso.symm.map_top)

/-- Hoop isomorphisms preserve the Wajsberg identity (`Hoop.IsWajsberg`). -/
theorem isWajsberg_iff (e : A ≃ₕ B) : Hoop.IsWajsberg A ↔ Hoop.IsWajsberg B :=
  ⟨fun h x y ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.map_imp, ← e.map_imp,
      ← e.map_imp, ← e.map_imp, h],
   fun h x y ↦ by
    rw [← e.symm_apply_apply ((x ⇝ y) ⇝ y), ← e.symm_apply_apply ((y ⇝ x) ⇝ x),
      e.map_imp, e.map_imp, e.map_imp, e.map_imp, h]⟩

/-- Hoop isomorphisms preserve `Hoop.IsMVChainHoop`. -/
theorem isMVChainHoop_iff (e : A ≃ₕ B) : Hoop.IsMVChainHoop A ↔ Hoop.IsMVChainHoop B := by
  refine ⟨fun ⟨hnt, ⟨b, hb⟩, ⟨htot⟩, hW⟩ ↦
    ⟨e.toEquiv.symm.nontrivial,
     ⟨e b, fun y ↦ by rw [← e.apply_symm_apply y, e.map_le_map_iff]; exact hb _⟩,
     ⟨fun x y ↦ by
       rcases htot (e.symm x) (e.symm y) with h | h
       · left; rwa [← e.map_le_map_iff, e.apply_symm_apply, e.apply_symm_apply] at h
       · right; rwa [← e.map_le_map_iff, e.apply_symm_apply, e.apply_symm_apply] at h⟩,
     e.isWajsberg_iff.mp hW⟩,
    fun ⟨hnt, ⟨b, hb⟩, ⟨htot⟩, hW⟩ ↦
    ⟨e.toEquiv.nontrivial,
     ⟨e.symm b, fun x ↦ by rw [← e.map_le_map_iff, e.apply_symm_apply]; exact hb _⟩,
     ⟨fun x y ↦ by
       rcases htot (e x) (e y) with h | h
       · left; exact e.map_le_map_iff.mp h
       · right; exact e.map_le_map_iff.mp h⟩,
     e.isWajsberg_iff.mpr hW⟩⟩

end PredicateInvariance
end HoopEquiv

/-! ### Wajsberg–Chang MV-Algebra Equivalence and Idempotents of MV-Chain Hoops -/

namespace Hoop
open scoped Hoop

section WajsbergChang
variable {A : Type*} [Hoop A] [OrderBot A]

/-- Double residual negation `(x ⇝ ⊥) ⇝ ⊥ = x` in a bounded Wajsberg hoop. -/
theorem IsWajsberg.imp_bot_imp_bot (hW : IsWajsberg A) (x : A) : (x ⇝ ⊥) ⇝ ⊥ = x := by
  rw [hW x ⊥, bot_imp, one_imp]

/-- Contraposition `(x ⇝ ⊥) ⇝ (y ⇝ ⊥) = y ⇝ x` in a bounded Wajsberg hoop. -/
theorem IsWajsberg.imp_bot_imp_imp_bot (hW : IsWajsberg A) (x y : A) :
    (x ⇝ ⊥) ⇝ (y ⇝ ⊥) = y ⇝ x := by
  rw [imp_swap, hW.imp_bot_imp_bot]

/-- Every bounded Wajsberg hoop `(A, *, ⇝, 1, ⊥)` forms a Chang `MVAlgebra` with `mvZero := ⊥`,
`mvNeg x := x ⇝ ⊥`, and `mvAdd x y := (x ⇝ ⊥) ⇝ y`. -/
@[expose, instance_reducible]
def IsWajsberg.toMVAlgebra (hW : IsWajsberg A) : MVAlgebra A where
  mvAdd x y := (x ⇝ ⊥) ⇝ y
  mvNeg x := x ⇝ ⊥
  mvZero := ⊥
  mvAdd_assoc x y z := by
    calc
      (((x ⇝ ⊥) ⇝ y) ⇝ ⊥) ⇝ z
          = ((((x ⇝ ⊥) ⇝ ((y ⇝ ⊥) ⇝ ⊥)) ⇝ ⊥) ⇝ z) := by rw [hW.imp_bot_imp_bot y]
      _ = ((((x ⇝ ⊥) * (y ⇝ ⊥)) ⇝ ⊥) ⇝ ⊥) ⇝ z := by rw [mul_imp]
      _ = ((x ⇝ ⊥) * (y ⇝ ⊥)) ⇝ z := by rw [hW.imp_bot_imp_bot]
      _ = (x ⇝ ⊥) ⇝ ((y ⇝ ⊥) ⇝ z) := mul_imp _ _ _
  mvAdd_comm x y := by
    calc
      (x ⇝ ⊥) ⇝ y = (x ⇝ ⊥) ⇝ ((y ⇝ ⊥) ⇝ ⊥) := by rw [hW.imp_bot_imp_bot y]
      _ = (y ⇝ ⊥) ⇝ ((x ⇝ ⊥) ⇝ ⊥) := imp_swap _ _ _
      _ = (y ⇝ ⊥) ⇝ x := by rw [hW.imp_bot_imp_bot x]
  mvAdd_zero x := hW.imp_bot_imp_bot x
  mvNeg_neg x := hW.imp_bot_imp_bot x
  mvAdd_neg_zero x := by rw [imp_self, imp_one]
  lukasiewicz x y := by
    rw [hW.imp_bot_imp_bot x, hW.imp_bot_imp_bot y,
      hW.imp_bot_imp_bot (x ⇝ y), hW.imp_bot_imp_bot (y ⇝ x)]
    exact hW x y

@[simp, grind =] theorem IsWajsberg.mvZero_toMVAlgebra (hW : IsWajsberg A) :
    @_root_.MVAlgebra.mvZero A hW.toMVAlgebra = ⊥ := rfl

@[simp, grind =] theorem IsWajsberg.mvNeg_toMVAlgebra (hW : IsWajsberg A) (x : A) :
    @_root_.MVAlgebra.mvNeg A hW.toMVAlgebra x = x ⇝ ⊥ := rfl

@[simp, grind =] theorem IsWajsberg.mvAdd_toMVAlgebra (hW : IsWajsberg A) (x y : A) :
    @_root_.MVAlgebra.mvAdd A hW.toMVAlgebra x y = (x ⇝ ⊥) ⇝ y := rfl

@[simp, grind =] theorem IsWajsberg.mvOne_toMVAlgebra (hW : IsWajsberg A) :
    @_root_.MVAlgebra.mvOne A hW.toMVAlgebra = 1 :=
  imp_self (⊥ : A)

@[simp, grind =] theorem IsWajsberg.mvImp_toMVAlgebra (hW : IsWajsberg A) (x y : A) :
    @_root_.MVAlgebra.mvImp A hW.toMVAlgebra x y = x ⇝ y := by
  change ((x ⇝ ⊥) ⇝ ⊥) ⇝ y = x ⇝ y
  rw [hW.imp_bot_imp_bot]

@[simp, grind =] theorem IsWajsberg.mvMul_toMVAlgebra (hW : IsWajsberg A) (x y : A) :
    @_root_.MVAlgebra.mvMul A hW.toMVAlgebra x y = x * y := by
  change (((x ⇝ ⊥) ⇝ ⊥) ⇝ (y ⇝ ⊥)) ⇝ ⊥ = x * y
  rw [hW.imp_bot_imp_bot x, ← mul_imp, hW.imp_bot_imp_bot]

@[simp, grind =] theorem IsWajsberg.mvLe_toMVAlgebra_iff (hW : IsWajsberg A) (x y : A) :
    @_root_.MVAlgebra.mvLe A hW.toMVAlgebra x y ↔ x ≤ y := by
  let _ : MVAlgebra A := hW.toMVAlgebra
  rw [_root_.MVAlgebra.mvLe_iff_mvImp_eq_one, hW.mvImp_toMVAlgebra, hW.mvOne_toMVAlgebra,
    imp_eq_one_iff]

@[simp, grind =] theorem IsWajsberg.mvSup_toMVAlgebra (hW : IsWajsberg A) (x y : A) :
    @_root_.MVAlgebra.mvSup A hW.toMVAlgebra x y = (x ⇝ y) ⇝ y := by
  let _ : MVAlgebra A := hW.toMVAlgebra
  rw [_root_.MVAlgebra.mvSup_def, ← _root_.MVAlgebra.mvImp_def, ← _root_.MVAlgebra.mvImp_def,
    hW.mvImp_toMVAlgebra, hW.mvImp_toMVAlgebra]

@[simp, grind =] theorem IsWajsberg.mvInf_toMVAlgebra (hW : IsWajsberg A) (x y : A) :
    @_root_.MVAlgebra.mvInf A hW.toMVAlgebra x y = x ⊓ y := by
  let _ : MVAlgebra A := hW.toMVAlgebra
  rw [_root_.MVAlgebra.mvInf_eq_mvMul_mvImp, hW.mvMul_toMVAlgebra, hW.mvImp_toMVAlgebra,
    ← inf_eq_mul_imp]

/-- Canonical hoop isomorphism between a bounded Wajsberg hoop `A` and the hoop reduct
`MVAlgebra.AsHoop A` of `hW.toMVAlgebra`. -/
@[expose] def IsWajsberg.equivAsHoop (hW : IsWajsberg A) :
    @HoopEquiv A (MVAlgebra.AsHoop A) _ (@MVAlgebra.AsHoop.instHoop A hW.toMVAlgebra) :=
  let _ : MVAlgebra A := hW.toMVAlgebra
  { toEquiv := MVAlgebra.AsHoop.equiv A
    map_mul' x y := congrArg MVAlgebra.AsHoop.toHoop (hW.mvMul_toMVAlgebra x y).symm
    map_imp' x y := congrArg MVAlgebra.AsHoop.toHoop (hW.mvImp_toMVAlgebra x y).symm }

@[simp, grind =] theorem IsWajsberg.equivAsHoop_apply (hW : IsWajsberg A) (x : A) :
    hW.equivAsHoop x = MVAlgebra.AsHoop.toHoop x := rfl

@[simp, grind =] theorem IsWajsberg.equivAsHoop_symm_apply (hW : IsWajsberg A)
    (x : MVAlgebra.AsHoop A) :
    @HoopEquiv.symm A (MVAlgebra.AsHoop A) _ (@MVAlgebra.AsHoop.instHoop A hW.toMVAlgebra)
      hW.equivAsHoop x = MVAlgebra.AsHoop.ofHoop x := rfl

/-- A bounded Wajsberg hoop `A` is an MV-chain hoop iff its induced `MVAlgebra` is a nontrivial
MV-chain. -/
theorem IsWajsberg.isMVChainHoop_iff_toMVAlgebra (hW : IsWajsberg A) :
    IsMVChainHoop A ↔ Nontrivial A ∧ Std.Total (@_root_.MVAlgebra.mvLe A hW.toMVAlgebra) :=
  ⟨fun ⟨hnt, _, ⟨htot⟩, _⟩ ↦
    ⟨hnt, ⟨fun x y ↦ by
      rw [hW.mvLe_toMVAlgebra_iff, hW.mvLe_toMVAlgebra_iff]; exact htot x y⟩⟩,
   fun ⟨hnt, ⟨htot⟩⟩ ↦
    ⟨hnt, ⟨⊥, fun _ ↦ bot_le⟩,
     ⟨fun x y ↦ by
       have h := htot x y
       rwa [hW.mvLe_toMVAlgebra_iff, hW.mvLe_toMVAlgebra_iff] at h⟩,
     hW⟩⟩

end WajsbergChang
end Hoop

namespace MVAlgebra

/-- Compatibility of `⊔` and `≤` (`Std.LawfulOrderSup`) on `MVAlgebra.AsHoop M`. -/
instance AsHoop.instLawfulOrderSup {M : Type*} [MVAlgebra M] :
    Std.LawfulOrderSup (MVAlgebra.AsHoop M) where
  max_le_iff _ _ _ := sup_le_iff

/-- The hoop reduct `MVAlgebra.AsHoop M` of every Chang `MVAlgebra` satisfies `Hoop.IsWajsberg`. -/
theorem isWajsberg_asHoop (M : Type*) [MVAlgebra M] : Hoop.IsWajsberg (MVAlgebra.AsHoop M) :=
  fun x y ↦
    AsHoop.ofHoop_injective (_root_.MVAlgebra.lukasiewicz (AsHoop.ofHoop x) (AsHoop.ofHoop y))

/-- The hoop reduct `MVAlgebra.AsHoop M` of a Chang `MVAlgebra` is an MV-chain hoop iff `M` is
nontrivial and totally ordered by `MVAlgebra.mvLe`. -/
theorem isMVChainHoop_asHoop_iff (M : Type*) [MVAlgebra M] :
    Hoop.IsMVChainHoop (MVAlgebra.AsHoop M) ↔
      Nontrivial M ∧ Std.Total (_root_.MVAlgebra.mvLe (A := M)) :=
  ⟨fun ⟨hnt, _, ⟨htot⟩, _⟩ ↦
    ⟨(AsHoop.equiv M).nontrivial_congr.mp hnt,
     ⟨fun x y ↦ htot (AsHoop.toHoop x) (AsHoop.toHoop y)⟩⟩,
   fun ⟨hnt, ⟨htot⟩⟩ ↦
    ⟨(AsHoop.equiv M).nontrivial_congr.mpr hnt,
     ⟨⊥, fun _ ↦ bot_le⟩,
     ⟨fun x y ↦ htot (AsHoop.ofHoop x) (AsHoop.ofHoop y)⟩,
     isWajsberg_asHoop M⟩⟩

end MVAlgebra

namespace Hoop
open scoped Hoop

/-- A hoop `A` is an MV-chain hoop iff it is isomorphic to the hoop reduct `MVAlgebra.AsHoop M` of
some nontrivial totally ordered Chang `MVAlgebra M`. -/
theorem isMVChainHoop_iff_exists_mvAlgebra.{u} {A : Type u} [Hoop A] :
    IsMVChainHoop A ↔
      ∃ (M : Type u) (_ : MVAlgebra M),
        Nontrivial M ∧ Std.Total (_root_.MVAlgebra.mvLe (A := M)) ∧
          Nonempty (A ≃ₕ MVAlgebra.AsHoop M) := by
  refine ⟨fun hA ↦ ?_, fun ⟨M, instM, hnt, htot, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hA.exists_bot
    let instOB : OrderBot A := { bot := b, bot_le := hb }
    let instMV : MVAlgebra A := @IsWajsberg.toMVAlgebra A _ instOB hA.isWajsberg
    refine ⟨A, instMV, hA.nontrivial, ?_, ⟨@IsWajsberg.equivAsHoop A _ instOB hA.isWajsberg⟩⟩
    exact (@IsWajsberg.isMVChainHoop_iff_toMVAlgebra A _ instOB hA.isWajsberg |>.mp hA).2
  · exact e.isMVChainHoop_iff.mpr ((MVAlgebra.isMVChainHoop_asHoop_iff M).mpr ⟨hnt, htot⟩)

/-- Finite specialization: a finite hoop `A` is an MV-chain hoop iff it is isomorphic to the hoop
reduct of a finite nontrivial totally ordered Chang `MVAlgebra`. -/
theorem isMVChainHoop_iff_exists_finite_mvAlgebra.{u} {A : Type u} [Hoop A] [Finite A] :
    IsMVChainHoop A ↔
      ∃ (M : Type u) (_ : MVAlgebra M) (_ : Finite M),
        Nontrivial M ∧ Std.Total (_root_.MVAlgebra.mvLe (A := M)) ∧
          Nonempty (A ≃ₕ MVAlgebra.AsHoop M) := by
  refine ⟨fun hA ↦ ?_, fun ⟨M, instM, _, hnt, htot, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hA.exists_bot
    let instOB : OrderBot A := { bot := b, bot_le := hb }
    let instMV : MVAlgebra A := @IsWajsberg.toMVAlgebra A _ instOB hA.isWajsberg
    refine ⟨A, instMV, inferInstance, hA.nontrivial, ?_,
      ⟨@IsWajsberg.equivAsHoop A _ instOB hA.isWajsberg⟩⟩
    exact (@IsWajsberg.isMVChainHoop_iff_toMVAlgebra A _ instOB hA.isWajsberg |>.mp hA).2
  · exact e.isMVChainHoop_iff.mpr ((MVAlgebra.isMVChainHoop_asHoop_iff M).mpr ⟨hnt, htot⟩)

section MVChainIdempotents

/-- In any MV-chain hoop equipped with `OrderBot`, `⊥ ≠ 1`. -/
theorem IsMVChainHoop.bot_ne_one {M : Type*} [Hoop M] [OrderBot M] (hM : IsMVChainHoop M) :
    (⊥ : M) ≠ 1 :=
  @Hoop.bot_ne_one M _ _ hM.nontrivial

/-- An element of a bounded MV-chain hoop is idempotent iff it equals `⊥` or `1`. -/
theorem IsMVChainHoop.mem_idempotents_iff {M : Type*} [Hoop M] [OrderBot M]
    (hM : IsMVChainHoop M) {x : M} :
    x ∈ idempotents M ↔ x = ⊥ ∨ x = 1 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [Hoop.mem_idempotents_iff] at hx
    have hlub := hM.isWajsberg.isLUB_imp_imp x (x ⇝ ⊥)
    have hjoin : ((x ⇝ (x ⇝ ⊥)) ⇝ (x ⇝ ⊥)) = 1 := by
      rw [← mul_imp x x ⊥, hx, imp_self]
    rw [hjoin] at hlub
    rcases hM.le_total x (x ⇝ ⊥) with hle | hle
    · left
      have h1 : 1 ≤ x ⇝ ⊥ := hlub.2 (by rintro t (rfl | rfl); exacts [hle, le_rfl])
      exact le_bot_iff.mp (imp_eq_one_iff.mp (one_le_iff.mp h1))
    · right
      have h1 : 1 ≤ x := hlub.2 (by rintro t (rfl | rfl); exacts [le_rfl, hle])
      exact one_le_iff.mp h1
  · rintro (rfl | rfl)
    · exact bot_mem_idempotents
    · exact one_mem_idempotents

/-- In every bounded MV-chain hoop `M`, the idempotent set is `{⊥, 1}`. -/
theorem IsMVChainHoop.idempotents_eq {M : Type*} [Hoop M] [OrderBot M] (hM : IsMVChainHoop M) :
    idempotents M = {⊥, 1} := by
  ext x
  simp only [hM.mem_idempotents_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- In any finite MV-chain hoop `M`, `finBot M ≠ 1`. -/
theorem IsMVChainHoop.finBot_ne_one {M : Type*} [Hoop M] [Finite M] (hM : IsMVChainHoop M) :
    finBot M ≠ 1 :=
  @Hoop.finBot_ne_one M _ _ hM.nontrivial

/-- An element of a finite MV-chain hoop is idempotent iff it equals `finBot M` or `1`. -/
theorem IsMVChainHoop.mem_idempotents_iff_finBot {M : Type*} [Hoop M] [Finite M]
    (hM : IsMVChainHoop M) {x : M} :
    x ∈ idempotents M ↔ x = finBot M ∨ x = 1 := by
  let _ := finiteOrderBot M
  exact hM.mem_idempotents_iff

/-- In every finite MV-chain hoop `M`, the idempotent set is `{finBot M, 1}`. -/
theorem IsMVChainHoop.idempotents_eq_finBot {M : Type*} [Hoop M] [Finite M]
    (hM : IsMVChainHoop M) :
    idempotents M = {finBot M, 1} := by
  let _ := finiteOrderBot M
  exact hM.idempotents_eq

end MVChainIdempotents

/-! ### Nilpotence and the Blok–Ferreirim Simplicity Theorem -/

section BlokFerreirim

private lemma exists_pow_mem_idempotents_and_le {A : Type*} [Hoop A] [Finite A] (x : A) :
    ∃ n : ℕ, x ^ n ∈ idempotents A ∧ x ^ n ≤ x := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ x ^ k)
  have hstep : ∃ m : ℕ, x ^ (m + 1) = x ^ m := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, le_antisymm (pow_succ_le_pow x i) (heq ▸ pow_anti x (Nat.succ_le_of_lt hlt))⟩
    · exact ⟨j, le_antisymm (pow_succ_le_pow x j) (heq.symm ▸ pow_anti x (Nat.succ_le_of_lt hgt))⟩
  obtain ⟨m, hm⟩ := hstep
  have hmul : ∀ k : ℕ, x ^ m * x ^ k = x ^ m := by
    intro k
    induction k with
    | zero => rw [pow_zero, mul_one]
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, ← pow_succ, hm]
  refine ⟨m + 1, ?_, ?_⟩
  · rw [mem_idempotents_iff, hm]
    exact hmul m
  · simpa only [pow_one] using pow_anti x (Nat.succ_le_succ (Nat.zero_le m))

/-- Every non-unit element `x ≠ 1` of a finite MV-chain hoop is nilpotent
(`∃ n, x ^ n = finBot M`). -/
theorem IsMVChainHoop.exists_pow_eq_finBot {M : Type*} [Hoop M] [Finite M]
    (hM : IsMVChainHoop M) {x : M} (hx : x ≠ 1) :
    ∃ n : ℕ, x ^ n = finBot M := by
  obtain ⟨n, hidem, hle⟩ := exists_pow_mem_idempotents_and_le x
  rcases hM.mem_idempotents_iff_finBot.mp hidem with hbot | hone
  · exact ⟨n, hbot⟩
  · exact (hx (one_le_iff.mp (hone ▸ hle))).elim

/-- Bounded variant: every non-unit element `x ≠ 1` of a finite bounded MV-chain hoop satisfies
`∃ n, x ^ n = ⊥`. -/
theorem IsMVChainHoop.exists_pow_eq_bot {M : Type*} [Hoop M] [OrderBot M] [Finite M]
    (hM : IsMVChainHoop M) {x : M} (hx : x ≠ 1) :
    ∃ n : ℕ, x ^ n = ⊥ := by
  obtain ⟨n, hn⟩ := hM.exists_pow_eq_finBot hx
  exact ⟨n, hn.trans finBot_eq_bot⟩

/-- In any simple bounded hoop `A`, every non-unit element `x ≠ 1` is nilpotent
(`∃ n, x ^ n = ⊥`). -/
theorem IsSimple.exists_pow_eq_bot {A : Type*} [Hoop A] [OrderBot A]
    (hS : IsSimple A) {x : A} (hx : x ≠ 1) :
    ∃ n : ℕ, x ^ n = ⊥ := by
  have hne : Filter.principal x ≠ ⊥ :=
    Filter.ne_bot_iff.mpr ⟨x, Filter.self_mem_principal x, hx⟩
  have htop : Filter.principal x = ⊤ := (hS.eq_bot_or_eq_top _).resolve_left hne
  have hbot : (⊥ : A) ∈ Filter.principal x := htop ▸ Filter.mem_top ⊥
  obtain ⟨n, hn⟩ := Filter.mem_principal_iff.mp hbot
  exact ⟨n, le_bot_iff.mp hn⟩

/-- In any simple finite hoop `A`, every non-unit element `x ≠ 1` satisfies
`∃ n, x ^ n = finBot A`. -/
theorem IsSimple.exists_pow_eq_finBot {A : Type*} [Hoop A] [Finite A]
    (hS : IsSimple A) {x : A} (hx : x ≠ 1) :
    ∃ n : ℕ, x ^ n = finBot A := by
  let _ := finiteOrderBot A
  exact hS.exists_pow_eq_bot hx

private lemma finSup_mul_eq_one {A : Type*} [Hoop A] [Finite A] {r s t : A}
    (hrs : finSup r s = 1) (hrt : finSup r t = 1) :
    finSup r (s * t) = 1 := by
  have hs : s ≤ finSup r (s * t) := by
    calc
      s = s * 1 := (mul_one s).symm
      _ = s * finSup r t := by rw [hrt]
      _ = finSup (s * r) (s * t) := mul_finSup s r t
      _ ≤ finSup r (s * t) :=
          finSup_le ((mul_le_right s r).trans (le_finSup_left _ _)) (le_finSup_right _ _)
  exact one_le_iff.mp (hrs ▸ finSup_le (le_finSup_left r (s * t)) hs)

private lemma finSup_pow_right_eq_one {A : Type*} [Hoop A] [Finite A] {r s : A}
    (hrs : finSup r s = 1) : ∀ n : ℕ, finSup r (s ^ n) = 1
  | 0 => by rw [pow_zero, finSup_one]
  | n + 1 => pow_succ s n ▸ finSup_mul_eq_one (finSup_pow_right_eq_one hrs n) hrs

private lemma IsSimple.eq_one_or_eq_one_of_finSup_eq_one {A : Type*} [Hoop A] [Finite A]
    (hS : IsSimple A) {r s : A} (hrs : finSup r s = 1) :
    r = 1 ∨ s = 1 := by
  by_contra! h
  obtain ⟨hr1, hs1⟩ := h
  obtain ⟨m, hm⟩ := hS.exists_pow_eq_finBot hr1
  obtain ⟨n, hn⟩ := hS.exists_pow_eq_finBot hs1
  have h1 : finSup (s ^ n) r = 1 :=
    (finSup_comm r (s ^ n)).symm.trans (finSup_pow_right_eq_one hrs n)
  have h2 : finSup (s ^ n) (r ^ m) = 1 := finSup_pow_right_eq_one h1 m
  rw [hm, hn, finSup_idem] at h2
  exact (@finBot_ne_one A _ _ hS.nontrivial) h2

private lemma IsSimple.imp_imp_eq_finSup {A : Type*} [Hoop A] [Finite A]
    (hS : IsSimple A) (a b : A) :
    (a ⇝ b) ⇝ b = finSup a b := by
  set c := (a ⇝ b) ⇝ b
  set d := finSup a b
  have hdc : d ≤ c := finSup_le (le_imp_imp_self a b) (le_imp (a ⇝ b) b)
  set w := c ⇝ b
  have hdb : d ⇝ b = w := by
    change finSup a b ⇝ b = ((a ⇝ b) ⇝ b) ⇝ b
    rw [finSup_imp, imp_self, ← top_eq_one, inf_top_eq, imp_imp_imp_self]
  set u := c ⇝ d
  have hcu : c * u = d := by
    rw [← inf_eq_mul_imp, inf_eq_right.mpr hdc]
  have huw : u ⇝ w = w := by
    calc
      u ⇝ w = u ⇝ (c ⇝ b) := rfl
      _ = (u * c) ⇝ b := (mul_imp u c b).symm
      _ = (c * u) ⇝ b := by rw [mul_comm u c]
      _ = d ⇝ b := by rw [hcu]
      _ = w := hdb
  have hpow : ∀ n : ℕ, u ^ n ⇝ w = w := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_imp]
    | succ n ih => rw [pow_succ, mul_imp, huw, ih]
  have hu1 : u = 1 := by
    by_contra hu
    obtain ⟨n, hn⟩ := hS.exists_pow_eq_finBot hu
    have hw1 : w = 1 := by
      have h := hpow n
      rw [hn, finBot_imp] at h
      exact h.symm
    have hcb : c ≤ b := imp_eq_one_iff.mp hw1
    have hcd : c ≤ d := hcb.trans (le_finSup_right a b)
    exact hu (le_iff_imp_eq_one.mp hcd)
  exact le_antisymm (imp_eq_one_iff.mp hu1) hdc

/-- **Blok–Ferreirim Theorem**: a finite hoop `A` is simple if and only if it is an MV-chain
hoop. -/
theorem isSimple_iff_isMVChainHoop {A : Type*} [Hoop A] [Finite A] :
    IsSimple A ↔ IsMVChainHoop A := by
  refine ⟨fun hS ↦ ?_, fun hM ↦ ?_⟩
  · have hW : IsWajsberg A := fun x y ↦ by
      rw [hS.imp_imp_eq_finSup x y, hS.imp_imp_eq_finSup y x, finSup_comm]
    let instOB : OrderBot A := finiteOrderBot A
    let instMV : MVAlgebra A := @IsWajsberg.toMVAlgebra A _ instOB hW
    have htot : Std.Total (· ≤ · : A → A → Prop) := ⟨fun x y ↦ by
      have hpre := @PaperLib.MVAlgebra.mvSup_mvImp_mvImp A instMV x y
      rw [@IsWajsberg.mvImp_toMVAlgebra A _ instOB hW x y,
        @IsWajsberg.mvImp_toMVAlgebra A _ instOB hW y x,
        @IsWajsberg.mvSup_toMVAlgebra A _ instOB hW (x ⇝ y) (y ⇝ x),
        @IsWajsberg.mvOne_toMVAlgebra A _ instOB hW,
        hW.imp_imp_eq_finSup (x ⇝ y) (y ⇝ x)] at hpre
      rcases hS.eq_one_or_eq_one_of_finSup_eq_one hpre with hxy | hyx
      · exact Or.inl (imp_eq_one_iff.mp hxy)
      · exact Or.inr (imp_eq_one_iff.mp hyx)⟩
    exact ⟨hS.nontrivial, ⟨finBot A, finBot_le⟩, htot, hW⟩
  · refine ⟨hM.nontrivial, fun F ↦ ?_⟩
    by_cases hF : F = ⊥
    · exact Or.inl hF
    · right
      obtain ⟨x, hxF, hx1⟩ := Filter.ne_bot_iff.mp hF
      obtain ⟨n, hn⟩ := hM.exists_pow_eq_finBot hx1
      have hbot : finBot A ∈ F := hn ▸ F.pow_mem hxF n
      exact Filter.eq_top_iff_forall.mpr fun z ↦ F.mem_of_le hbot (finBot_le z)

end BlokFerreirim

/-! ### Concrete Finite Łukasiewicz MV-Chain Hoops (`LukasiewiczChain`) and Non-Vacuity -/

section LukasiewiczChain

private def iccIntEquivFin (n : ℕ) : Set.Icc (0 : ℤ) (n : ℤ) ≃ Fin (n + 1) where
  toFun x := ⟨x.1.toNat, by have := x.2.1; have := x.2.2; omega⟩
  invFun k := ⟨(k.1 : ℤ), Int.natCast_nonneg k.1, by omega⟩
  left_inv x := Subtype.ext (Int.toNat_of_nonneg x.2.1)
  right_inv k := Fin.ext (Int.toNat_natCast k.1)

/-- The finite `(n + 1)`-element Łukasiewicz chain hoop `Ł_{n+1}` on `{0, 1, …, n} ⊆ ℤ`,
realized as the hoop reduct `MVAlgebra.AsHoop (Set.Icc (0 : ℤ) (n : ℤ))`. -/
@[expose] def LukasiewiczChain (n : ℕ) : Type :=
  MVAlgebra.AsHoop (Set.Icc (0 : ℤ) (n : ℤ))

/-- Finiteness of the `(n + 1)`-element Łukasiewicz chain hoop `LukasiewiczChain n`. -/
instance instFiniteLukasiewiczChain (n : ℕ) : Finite (LukasiewiczChain n) :=
  Finite.of_equiv (Fin (n + 1))
    ((iccIntEquivFin n).symm.trans (MVAlgebra.AsHoop.equiv (Set.Icc (0 : ℤ) (n : ℤ))))

/-- Nontriviality of `LukasiewiczChain n` for `n ≠ 0`. -/
instance instNontrivialLukasiewiczChain (n : ℕ) [NeZero n] : Nontrivial (LukasiewiczChain n) where
  exists_pair_ne :=
    ⟨MVAlgebra.AsHoop.toHoop ⟨0, le_rfl, Int.natCast_nonneg n⟩,
     MVAlgebra.AsHoop.toHoop ⟨(n : ℤ), Int.natCast_nonneg n, le_rfl⟩, fun h ↦ by
      have hv : (0 : ℤ) = (n : ℤ) :=
        congrArg (fun z : Set.Icc (0 : ℤ) (n : ℤ) ↦ (z : ℤ)) (MVAlgebra.AsHoop.toHoop_injective h)
      exact NeZero.ne n (by omega)⟩

/-- Decidable equality on `LukasiewiczChain n`. -/
instance instDecidableEqLukasiewiczChain (n : ℕ) : DecidableEq (LukasiewiczChain n) :=
  MVAlgebra.AsHoop.instDecidableEq

/-- `LukasiewiczChain n` is inhabited by its top element `1`. -/
instance instInhabitedLukasiewiczChain (n : ℕ) : Inhabited (LukasiewiczChain n) :=
  let _ : Fact (0 ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
  MVAlgebra.AsHoop.instInhabited

/-- Canonical `DistribLattice` structure on `LukasiewiczChain n`. -/
instance instDistribLatticeLukasiewiczChain (n : ℕ) : DistribLattice (LukasiewiczChain n) :=
  let _ : Fact (0 ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
  MVAlgebra.AsHoop.instDistribLattice

/-- Canonical `OrderBot` structure on `LukasiewiczChain n`. -/
instance instOrderBotLukasiewiczChain (n : ℕ) : OrderBot (LukasiewiczChain n) :=
  let _ : Fact (0 ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
  MVAlgebra.AsHoop.instOrderBot

/-- Canonical `Hoop` structure on `LukasiewiczChain n`, sharing `SemilatticeInf` definitionally
with `instDistribLatticeLukasiewiczChain`. -/
instance instHoopLukasiewiczChain (n : ℕ) : Hoop (LukasiewiczChain n) :=
  let _ : Fact (0 ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
  MVAlgebra.AsHoop.instHoop

/-- The three-element Łukasiewicz hoop `Ł_3 = LukasiewiczChain 2`. -/
abbrev Lukasiewicz3Hoop : Type := LukasiewiczChain 2

/-- `LukasiewiczChain n` has cardinality `n + 1`. -/
theorem card_lukasiewiczChain (n : ℕ) :
    Nat.card (LukasiewiczChain n) = n + 1 := by
  have heq : LukasiewiczChain n ≃ Fin (n + 1) :=
    (MVAlgebra.AsHoop.equiv (Set.Icc (0 : ℤ) (n : ℤ))).symm.trans (iccIntEquivFin n)
  exact (Nat.card_congr heq).trans (Nat.card_fin (n + 1))

/-- `Lukasiewicz3Hoop` has cardinality `3`. -/
theorem card_lukasiewicz3Hoop : Nat.card Lukasiewicz3Hoop = 3 :=
  card_lukasiewiczChain 2

/-- Every `LukasiewiczChain n` (`n ≠ 0`) is a finite MV-chain hoop. -/
theorem isMVChainHoop_lukasiewiczChain (n : ℕ) [NeZero n] :
    IsMVChainHoop (LukasiewiczChain n) := by
  let _ : Fact (0 ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
  have hnt : Nontrivial (Set.Icc (0 : ℤ) (n : ℤ)) :=
    (MVAlgebra.AsHoop.equiv (Set.Icc (0 : ℤ) (n : ℤ))).nontrivial_congr.mpr
      (instNontrivialLukasiewiczChain n)
  exact (MVAlgebra.isMVChainHoop_asHoop_iff (Set.Icc (0 : ℤ) (n : ℤ))).mpr
    ⟨hnt, ⟨fun x y ↦ by rw [mvLe_icc_iff, mvLe_icc_iff]; exact le_total x y⟩⟩

/-- Every `LukasiewiczChain n` (`n ≠ 0`) is a simple hoop. -/
theorem isSimple_lukasiewiczChain (n : ℕ) [NeZero n] :
    IsSimple (LukasiewiczChain n) :=
  isSimple_iff_isMVChainHoop.mpr (isMVChainHoop_lukasiewiczChain n)

/-- `Lukasiewicz3Hoop` is an MV-chain hoop. -/
theorem isMVChainHoop_lukasiewicz3Hoop : IsMVChainHoop Lukasiewicz3Hoop :=
  isMVChainHoop_lukasiewiczChain 2

/-- `Lukasiewicz3Hoop` is a simple hoop. -/
theorem isSimple_lukasiewicz3Hoop : IsSimple Lukasiewicz3Hoop :=
  isSimple_lukasiewiczChain 2

/-- The two-element Boolean hoop `Bool` is an MV-chain hoop. -/
theorem isMVChainHoop_bool : IsMVChainHoop Bool :=
  ⟨inferInstance,
   ⟨false, fun x ↦ by cases x <;> decide⟩,
   ⟨fun x y ↦ by cases x <;> cases y <;> decide⟩,
   fun x y ↦ by cases x <;> cases y <;> rfl⟩

/-- The two-element Boolean hoop `Bool` is simple. -/
theorem isSimple_bool : IsSimple Bool :=
  isSimple_iff_isMVChainHoop.mpr isMVChainHoop_bool

/-- `Lukasiewicz3Hoop` is non-idempotent (`∃ x, x * x ≠ x`), witnessing a genuine non-Boolean
simple finite MV-chain hoop. -/
theorem exists_mul_self_ne_lukasiewicz3Hoop : ∃ x : Lukasiewicz3Hoop, x * x ≠ x := by
  let _ : Fact (0 ≤ ((2 : ℕ) : ℤ)) := ⟨Int.natCast_nonneg 2⟩
  let c : Set.Icc (0 : ℤ) ((2 : ℕ) : ℤ) := ⟨1, by decide, by decide⟩
  refine ⟨MVAlgebra.AsHoop.toHoop c, fun h ↦ ?_⟩
  have h' : (MVAlgebra.AsHoop.toHoop c : MVAlgebra.AsHoop (Set.Icc (0 : ℤ) ((2 : ℕ) : ℤ))) *
      MVAlgebra.AsHoop.toHoop c = MVAlgebra.AsHoop.toHoop c := h
  have hv := congrArg
    (fun z : MVAlgebra.AsHoop (Set.Icc (0 : ℤ) ((2 : ℕ) : ℤ)) ↦
      ((MVAlgebra.AsHoop.ofHoop z : Set.Icc (0 : ℤ) ((2 : ℕ) : ℤ)) : ℤ))
    h'
  rw [MVAlgebra.AsHoop.ofHoop_mul, coe_mvMul_icc, MVAlgebra.AsHoop.ofHoop_toHoop] at hv
  norm_num [c] at hv

/-- Negative benchmark witness: the Boolean product hoop `Bool × Bool` is not simple. -/
theorem not_isSimple_prod_bool : ¬ IsSimple (Bool × Bool) :=
  fun h ↦ (h.eq_bot_or_eq_top (HoopHom.fst Bool Bool).ker).elim ker_fst_bool_ne_bot
    ker_fst_bool_ne_top

/-- Negative benchmark witness: `Bool × Bool` is not an MV-chain hoop. -/
theorem not_isMVChainHoop_prod_bool : ¬ IsMVChainHoop (Bool × Bool) :=
  mt isSimple_iff_isMVChainHoop.mpr not_isSimple_prod_bool

end LukasiewiczChain
end Hoop

end PaperLib
