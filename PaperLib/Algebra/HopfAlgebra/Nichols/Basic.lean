module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import Mathlib.RingTheory.Bialgebra.Equiv

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Nichols Hopf Algebras $\mathbb{H}_{2^{m+1}}$

This module constructs the Nichols Hopf algebras $\mathbb{H}_{2^{m+1}}$
(`HopfAlgebra.NicholsHopf R m`) over an arbitrary commutative ring `R` and natural number `m : ℕ`,
generalizing Sweedler's four-dimensional Hopf algebra $H_4(R)$ (recovered at `m = 1`).

As an `R`-module, `HopfAlgebra.NicholsHopf R m` is free of rank $2^{m+1}$ with canonical basis
`basisElem b S` indexed by `(b, S) : Bool × Finset (Fin m)`, representing the monomial
$g^b x_{i_1} \cdots x_{i_k}$ for $S = \{i_1 < \dots < i_k\}$. Its algebra, coalgebra, bialgebra,
and Hopf algebra structures are determined over any commutative ring `R` (with no characteristic
assumption) by the generators $g$ and $x_0, \dots, x_{m-1}$ satisfying:

- $g^2 = 1$, $x_i^2 = 0$, $x_i g = -g x_i$, and $x_i x_j = -x_j x_i$ ($i \neq j$);
- $\Delta(g) = g \otimes g$, $\varepsilon(g) = 1$, $\Delta(x_i) = g \otimes x_i + x_i \otimes 1$,
  $\varepsilon(x_i) = 0$;
- $S(g) = g$ and $S(x_i) = -g x_i$.

## Main declarations

- `HopfAlgebra.NicholsHopf`: coordinate carrier of the Nichols Hopf algebra $\mathbb{H}_{2^{m+1}}$.
- `HopfAlgebra.NicholsHopf.invCount`: inversion count between two subsets of `Fin m`.
- `HopfAlgebra.NicholsHopf.basisElem`, `HopfAlgebra.NicholsHopf.basis`,
  `HopfAlgebra.NicholsHopf.rank_eq`, `HopfAlgebra.NicholsHopf.finrank_eq`: canonical
  `Bool × Finset (Fin m)` basis and rank-$2^{m+1}$ theorems.
- `HopfAlgebra.NicholsHopf.g`, `HopfAlgebra.NicholsHopf.x`, `HopfAlgebra.NicholsHopf.gx`,
  `HopfAlgebra.NicholsHopf.basisElem_eq_mul_listProd`: distinguished generators and normal-form
  monomial factorization.
- `HopfAlgebra.NicholsHopf.liftAlgHom`, `HopfAlgebra.NicholsHopf.algHom_ext`,
  `HopfAlgebra.NicholsHopf.liftAlgHom_unique`: universal algebra property out of
  `NicholsHopf R m`.
- `HopfAlgebra.NicholsHopf.instBialgebra`, `HopfAlgebra.NicholsHopf.comul_basisElem`,
  `HopfAlgebra.NicholsHopf.counit_basisElem`, `HopfAlgebra.NicholsHopf.isGroupLikeElem_g`,
  `HopfAlgebra.NicholsHopf.isSkewPrimitiveElem_x`: bialgebra structure and explicit coproduct.
- `HopfAlgebra.NicholsHopf.instHopfAlgebra`, `HopfAlgebra.NicholsHopf.antipode_basisElem`,
  `HopfAlgebra.NicholsHopf.antipode_antipode_basisElem`: Hopf algebra structure and antipode.
- `HopfAlgebra.NicholsHopf.sweedlerFourBialgEquiv`: canonical bialgebra equivalence
  `NicholsHopf R 1 ≃ₐc[R] HopfAlgebra.SweedlerFour R`.
-/

@[expose] public section

open Coalgebra Bialgebra TensorProduct

universe u

namespace HopfAlgebra

/-- The Nichols Hopf algebra $\mathbb{H}_{2^{m+1}}$ over a commutative ring `R`, represented by
its coordinates in the canonical monomial basis `Bool × Finset (Fin m)` corresponding to
`g ^ b * x_S` (`b : Bool`, `S : Finset (Fin m)`). -/
@[ext]
structure NicholsHopf (R : Type u) (m : ℕ) where
  /-- Coordinate function assigning to each basis label `(b, S)` its coefficient in `R`. -/
  coeff : Bool × Finset (Fin m) → R

namespace NicholsHopf

/-! ### 1. Inversion counts on `Finset (Fin m)` -/

section InvCount

variable {m : ℕ}

/-- The number of inverted pairs `(a, b) ∈ S₁ ×ˢ S₂` with `b < a`. -/
def invCount (S₁ S₂ : Finset (Fin m)) : ℕ :=
  ((S₁ ×ˢ S₂).filter (fun p ↦ p.2 < p.1)).card

theorem invCount_def (S₁ S₂ : Finset (Fin m)) :
    invCount S₁ S₂ = ((S₁ ×ˢ S₂).filter (fun p ↦ p.2 < p.1)).card := rfl

@[simp, grind =] theorem invCount_empty_left (S : Finset (Fin m)) : invCount ∅ S = 0 := by
  simp [invCount_def]

@[simp, grind =] theorem invCount_empty_right (S : Finset (Fin m)) : invCount S ∅ = 0 := by
  simp [invCount_def]

/-- Inversion count of a singleton `{i}` against `S` equals `(S.filter (· < i)).card`. -/
@[simp, grind =]
theorem invCount_singleton_left (i : Fin m) (S : Finset (Fin m)) :
    invCount {i} S = (S.filter (· < i)).card := by
  rw [invCount_def, Finset.singleton_product]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_map] at hp ⊢
    rcases hp with ⟨⟨b, hb, rfl⟩, hlt⟩; exact ⟨hb, hlt⟩
  · simp only [Finset.mem_filter, Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨⟨_, _, rfl⟩, _⟩; rcases hp₂ with ⟨⟨_, _, rfl⟩, _⟩; exact Prod.ext rfl h
  · simp only [Finset.mem_filter] at hb; exact ⟨(i, b), by simp [hb.1, hb.2], rfl⟩

/-- Inversion count of `S` against a singleton `{j}` equals `(S.filter (j < ·)).card`. -/
@[simp, grind =]
theorem invCount_singleton_right (S : Finset (Fin m)) (j : Fin m) :
    invCount S {j} = (S.filter (j < ·)).card := by
  rw [invCount_def, Finset.product_singleton]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_map] at hp ⊢
    rcases hp with ⟨⟨a, ha, rfl⟩, hlt⟩; exact ⟨ha, hlt⟩
  · simp only [Finset.mem_filter, Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨⟨_, _, rfl⟩, _⟩; rcases hp₂ with ⟨⟨_, _, rfl⟩, _⟩; exact Prod.ext h rfl
  · simp only [Finset.mem_filter] at ha; exact ⟨(a, j), by simp [ha.1, ha.2], rfl⟩

/-- Inversion count between two singletons `{i}` and `{j}` is `1` if `j < i` and `0` otherwise. -/
theorem invCount_singleton_singleton (i j : Fin m) :
    invCount {i} {j} = if j < i then 1 else 0 := by
  rw [invCount_singleton_left, Finset.filter_singleton]
  split_ifs <;> simp

/-- Additivity of `invCount` in the left argument over disjoint unions. -/
theorem invCount_union_left {S₁ S₂ T : Finset (Fin m)} (h : Disjoint S₁ S₂) :
    invCount (S₁ ∪ S₂) T = invCount S₁ T + invCount S₂ T := by
  rw [invCount_def, invCount_def, invCount_def, Finset.union_product, Finset.filter_union]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  exact Finset.disjoint_left.mp h hp₁.1.1 hp₂.1.1

/-- Additivity of `invCount` in the right argument over disjoint unions. -/
theorem invCount_union_right {S T₁ T₂ : Finset (Fin m)} (h : Disjoint T₁ T₂) :
    invCount S (T₁ ∪ T₂) = invCount S T₁ + invCount S T₂ := by
  rw [invCount_def, invCount_def, invCount_def, Finset.product_union, Finset.filter_union]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  exact Finset.disjoint_left.mp h hp₁.1.2 hp₂.1.2

/-- Inserting a fresh element into the left argument of `invCount`. -/
theorem invCount_insert_left {i : Fin m} {S T : Finset (Fin m)} (hi : i ∉ S) :
    invCount (insert i S) T = (T.filter (· < i)).card + invCount S T := by
  rw [Finset.insert_eq, invCount_union_left (Finset.disjoint_singleton_left.mpr hi),
    invCount_singleton_left]

/-- Inserting a fresh element into the right argument of `invCount`. -/
theorem invCount_insert_right {j : Fin m} {S T : Finset (Fin m)} (hj : j ∉ T) :
    invCount S (insert j T) = (S.filter (j < ·)).card + invCount S T := by
  rw [Finset.insert_eq, invCount_union_right (Finset.disjoint_singleton_left.mpr hj),
    invCount_singleton_right]

/-- If every element of `S₁` is at most every element of `S₂`, then `invCount S₁ S₂ = 0`. -/
theorem invCount_eq_zero_of_le {S₁ S₂ : Finset (Fin m)} (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a ≤ b) :
    invCount S₁ S₂ = 0 := by
  rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.mem_product] at hp
  exact not_lt_of_ge (h p.1 hp.1 p.2 hp.2)

/-- Strong induction on finite subsets of `Fin m` by peeling off the minimum element. -/
theorem finset_induction_min {P : Finset (Fin m) → Prop} (h0 : P ∅)
    (hstep : ∀ (a : Fin m) (S : Finset (Fin m)), (∀ b ∈ S, a < b) → P S → P (insert a S))
    (S : Finset (Fin m)) : P S := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact h0
    · let a := S.min' hne
      let T := S.erase a
      have haS : a ∈ S := Finset.min'_mem S hne
      have hTcard : T.card < n := hcard ▸ Finset.card_erase_lt_of_mem haS
      have hlt : ∀ b ∈ T, a < b := fun b hb ↦
        lt_of_le_of_ne (Finset.min'_le S b (Finset.mem_erase.mp hb).2)
          (Finset.mem_erase.mp hb).1.symm
      rw [← Finset.insert_erase haS]
      exact hstep a T hlt (ih T.card hTcard T rfl)

end InvCount

/-! ### 2. Scalar multiplication, module structure, basis, and multiplication -/

section SMul

variable {R : Type u} {S : Type*} [SMul S R] {m : ℕ}

/-- Coordinatewise scalar multiplication on `HopfAlgebra.NicholsHopf R m`. -/
instance instSMul : SMul S (NicholsHopf R m) := ⟨fun s u ↦ ⟨fun p ↦ s • u.coeff p⟩⟩

@[simp, grind =] theorem smul_coeff (s : S) (u : NicholsHopf R m) (p : Bool × Finset (Fin m)) :
    (s • u).coeff p = s • u.coeff p := rfl

end SMul

section RingAndAlgebra

variable {R : Type u} [CommRing R] {m : ℕ}

/-- Zero element of `HopfAlgebra.NicholsHopf R m`. -/
instance instZero : Zero (NicholsHopf R m) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Multiplicative identity `1` (supported at `(false, ∅)`) of `HopfAlgebra.NicholsHopf R m`. -/
instance instOne : One (NicholsHopf R m) := ⟨⟨fun p ↦ if p = (false, ∅) then 1 else 0⟩⟩

/-- Coordinatewise addition on `HopfAlgebra.NicholsHopf R m`. -/
instance instAdd : Add (NicholsHopf R m) := ⟨fun u v ↦ ⟨fun p ↦ u.coeff p + v.coeff p⟩⟩

/-- Coordinatewise negation on `HopfAlgebra.NicholsHopf R m`. -/
instance instNeg : Neg (NicholsHopf R m) := ⟨fun u ↦ ⟨fun p ↦ -u.coeff p⟩⟩

/-- Coordinatewise subtraction on `HopfAlgebra.NicholsHopf R m`. -/
instance instSub : Sub (NicholsHopf R m) := ⟨fun u v ↦ ⟨fun p ↦ u.coeff p - v.coeff p⟩⟩

/-- Natural-number cast into the `(false, ∅)`-coordinate of `HopfAlgebra.NicholsHopf R m`. -/
instance instNatCast : NatCast (NicholsHopf R m) :=
  ⟨fun n ↦ ⟨fun p ↦ if p = (false, ∅) then (n : R) else 0⟩⟩

/-- Integer cast into the `(false, ∅)`-coordinate of `HopfAlgebra.NicholsHopf R m`. -/
instance instIntCast : IntCast (NicholsHopf R m) :=
  ⟨fun z ↦ ⟨fun p ↦ if p = (false, ∅) then (z : R) else 0⟩⟩

@[simp, grind =] theorem zero_coeff (p : Bool × Finset (Fin m)) :
    (0 : NicholsHopf R m).coeff p = 0 := rfl

@[simp, grind =] theorem one_coeff (p : Bool × Finset (Fin m)) :
    (1 : NicholsHopf R m).coeff p = if p = (false, ∅) then 1 else 0 := rfl

@[simp, grind =] theorem add_coeff (u v : NicholsHopf R m) (p : Bool × Finset (Fin m)) :
    (u + v).coeff p = u.coeff p + v.coeff p := rfl

@[simp, grind =] theorem neg_coeff (u : NicholsHopf R m) (p : Bool × Finset (Fin m)) :
    (-u).coeff p = -u.coeff p := rfl

@[simp, grind =] theorem sub_coeff (u v : NicholsHopf R m) (p : Bool × Finset (Fin m)) :
    (u - v).coeff p = u.coeff p - v.coeff p := rfl

@[simp, grind =] theorem natCast_coeff (n : ℕ) (p : Bool × Finset (Fin m)) :
    (n : NicholsHopf R m).coeff p = if p = (false, ∅) then (n : R) else 0 := rfl

@[simp, grind =] theorem intCast_coeff (z : ℤ) (p : Bool × Finset (Fin m)) :
    (z : NicholsHopf R m).coeff p = if p = (false, ∅) then (z : R) else 0 := rfl

/-- Additive commutative group structure on `HopfAlgebra.NicholsHopf R m`. -/
instance instAddCommGroup : AddCommGroup (NicholsHopf R m) where
  add_assoc u v w := by ext p; exact add_assoc _ _ _
  zero_add u := by ext p; exact zero_add _
  add_zero u := by ext p; exact add_zero _
  add_comm u v := by ext p; exact add_comm _ _
  neg_add_cancel u := by ext p; exact neg_add_cancel _
  sub_eq_add_neg u v := by ext p; exact sub_eq_add_neg _ _
  nsmul n u := n • u
  nsmul_zero u := by ext p; exact zero_smul ℕ _
  nsmul_succ n u := by ext p; exact succ_nsmul _ n
  zsmul z u := z • u
  zsmul_zero' u := by ext p; exact zero_smul ℤ _
  zsmul_succ' n u := by ext p; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n u := by ext p; exact SubNegMonoid.zsmul_neg' n _

/-- `R`-module structure on `HopfAlgebra.NicholsHopf R m`. -/
instance instModule : Module R (NicholsHopf R m) where
  one_smul u := by ext p; exact one_smul R _
  mul_smul r s u := by ext p; exact mul_smul r s _
  smul_zero r := by ext p; exact smul_zero r
  smul_add r u v := by ext p; exact smul_add r _ _
  add_smul r s u := by ext p; exact add_smul r s _
  zero_smul u := by ext p; exact zero_smul R _

@[simp, grind =]
theorem finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → NicholsHopf R m)
    (p : Bool × Finset (Fin m)) : (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical basis element `g^b x_S` of `HopfAlgebra.NicholsHopf R m` supported at `(b, S)`. -/
def basisElem (b : Bool) (S : Finset (Fin m)) : NicholsHopf R m :=
  ⟨fun p ↦ if p = (b, S) then 1 else 0⟩

theorem basisElem_def (b : Bool) (S : Finset (Fin m)) :
    (basisElem b S : NicholsHopf R m) = ⟨fun p ↦ if p = (b, S) then 1 else 0⟩ := rfl

@[simp, grind =] theorem basisElem_coeff (b : Bool) (S : Finset (Fin m))
    (p : Bool × Finset (Fin m)) :
    (basisElem b S : NicholsHopf R m).coeff p = if p = (b, S) then 1 else 0 := rfl

@[simp, grind =] theorem basisElem_false_empty : (basisElem false ∅ : NicholsHopf R m) = 1 := rfl

/-- Every element of `HopfAlgebra.NicholsHopf R m` expands uniquely in `basisElem`. -/
theorem basis_decomp (u : NicholsHopf R m) :
    ∑ p : Bool × Finset (Fin m), u.coeff p • basisElem p.1 p.2 = u := by
  ext q
  simp only [finset_sum_coeff, smul_coeff, basisElem_coeff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ q]
  simp

/-- Coordinate `R`-linear equivalence `NicholsHopf R m ≃ₗ[R] (Bool × Finset (Fin m) → R)`. -/
def coordEquiv : NicholsHopf R m ≃ₗ[R] (Bool × Finset (Fin m) → R) where
  toFun u := u.coeff
  invFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem coordEquiv_def (u : NicholsHopf R m) : coordEquiv u = u.coeff := rfl

@[simp, grind =] theorem coordEquiv_apply (u : NicholsHopf R m) (p : Bool × Finset (Fin m)) :
    coordEquiv u p = u.coeff p := rfl

@[simp, grind =] theorem coordEquiv_symm_apply (f : Bool × Finset (Fin m) → R) :
    (coordEquiv.symm f : NicholsHopf R m) = ⟨f⟩ := rfl

/-- Canonical free `R`-basis of `HopfAlgebra.NicholsHopf R m` indexed by `Bool × Finset (Fin m)`.
-/
noncomputable def basis : Module.Basis (Bool × Finset (Fin m)) R (NicholsHopf R m) :=
  Module.Basis.ofRepr
    (coordEquiv.trans (Finsupp.linearEquivFunOnFinite R R (Bool × Finset (Fin m))).symm)

theorem basis_def :
    (basis : Module.Basis (Bool × Finset (Fin m)) R (NicholsHopf R m)) =
      Module.Basis.ofRepr
        (coordEquiv.trans (Finsupp.linearEquivFunOnFinite R R (Bool × Finset (Fin m))).symm) :=
  rfl

@[simp, grind =] theorem basis_apply (b : Bool) (S : Finset (Fin m)) :
    (basis : Module.Basis (Bool × Finset (Fin m)) R (NicholsHopf R m)) (b, S) = basisElem b S := by
  ext p
  simp [basis_def, Pi.single_apply]

@[simp, grind =] theorem basis_repr_apply (u : NicholsHopf R m) (p : Bool × Finset (Fin m)) :
    (basis : Module.Basis (Bool × Finset (Fin m)) R (NicholsHopf R m)).repr u p = u.coeff p := by
  simp [basis_def]

@[grind =] theorem basis_coord_apply (p : Bool × Finset (Fin m)) (u : NicholsHopf R m) :
    (basis : Module.Basis (Bool × Finset (Fin m)) R (NicholsHopf R m)).coord p u = u.coeff p :=
  basis_repr_apply u p

/-- `HopfAlgebra.NicholsHopf R m` is a free `R`-module. -/
instance instModuleFree : Module.Free R (NicholsHopf R m) :=
  Module.Free.of_basis (basis (R := R) (m := m))

/-- `HopfAlgebra.NicholsHopf R m` is a finitely generated `R`-module. -/
instance instModuleFinite : Module.Finite R (NicholsHopf R m) :=
  Module.Finite.of_basis (basis (R := R) (m := m))

/-- Over any nontrivial commutative ring `R`, `HopfAlgebra.NicholsHopf R m` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (NicholsHopf R m) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (α := R) (by
    simpa using congrArg (fun (u : NicholsHopf R m) ↦ u.coeff (false, ∅)) h)⟩⟩

/-- Two `R`-linear maps out of `HopfAlgebra.NicholsHopf R m` coincide if they agree on all basis
elements `basisElem b S`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f₁ f₂ : NicholsHopf R m →ₗ[R] M}
    (h : ∀ b S, f₁ (basisElem b S) = f₂ (basisElem b S)) : f₁ = f₂ := by
  ext u
  rw [← basis_decomp u]
  simp only [map_sum, map_smul, h]

/-- Over any commutative ring `R` satisfying `StrongRankCondition`, `NicholsHopf R m` has cardinal
`R`-module rank `2 ^ (m + 1)`. -/
theorem rank_eq [StrongRankCondition R] : Module.rank R (NicholsHopf R m) = 2 ^ (m + 1) := by
  rw [rank_eq_card_basis (basis (R := R) (m := m)), Fintype.card_prod, Fintype.card_bool,
    Fintype.card_finset, Fintype.card_fin]
  norm_cast
  ring

/-- Over any commutative ring `R` satisfying `StrongRankCondition`, `NicholsHopf R m` has finite
`R`-module rank `2 ^ (m + 1)`. -/
theorem finrank_eq [StrongRankCondition R] : Module.finrank R (NicholsHopf R m) = 2 ^ (m + 1) := by
  rw [Module.finrank_eq_card_basis (basis (R := R) (m := m)), Fintype.card_prod,
    Fintype.card_bool, Fintype.card_finset, Fintype.card_fin]
  ring

/-- Associative multiplication on `HopfAlgebra.NicholsHopf R m`. -/
instance instMul : Mul (NicholsHopf R m) where
  mul u v := ⟨fun p ↦
    ∑ b₁ : Bool, ∑ S₁ ∈ p.2.powerset,
      (-1 : R) ^ (invCount S₁ (p.2 \ S₁) + if xor b₁ p.1 then S₁.card else 0) *
        u.coeff (b₁, S₁) * v.coeff (xor b₁ p.1, p.2 \ S₁)⟩

/-- Coordinate formula for multiplication in `HopfAlgebra.NicholsHopf R m`. -/
theorem mul_coeff (u v : NicholsHopf R m) (b : Bool) (S : Finset (Fin m)) :
    (u * v).coeff (b, S) =
      ∑ b₁ : Bool, ∑ S₁ ∈ S.powerset,
        (-1 : R) ^ (invCount S₁ (S \ S₁) + if xor b₁ b then S₁.card else 0) *
          u.coeff (b₁, S₁) * v.coeff (xor b₁ b, S \ S₁) := rfl

private lemma left_distrib_raw (u v w : NicholsHopf R m) : u * (v + w) = u * v + u * w := by
  ext ⟨b, S⟩; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]

private lemma right_distrib_raw (u v w : NicholsHopf R m) : (u + v) * w = u * w + v * w := by
  ext ⟨b, S⟩; simp only [mul_coeff, add_coeff, mul_add, add_mul, Finset.sum_add_distrib]

private lemma smul_mul_raw (r : R) (u v : NicholsHopf R m) : (r • u) * v = r • (u * v) := by
  ext ⟨b, S⟩
  simp only [mul_coeff, smul_coeff, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_smul_raw (r : R) (u v : NicholsHopf R m) : u * (r • v) = r • (u * v) := by
  ext ⟨b, S⟩
  simp only [mul_coeff, smul_coeff, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finset_sum_mul_raw {ι : Type*} (s : Finset ι) (f : ι → NicholsHopf R m)
    (v : NicholsHopf R m) : (∑ i ∈ s, f i) * v = ∑ i ∈ s, f i * v := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨b, S⟩; simp [mul_coeff]
  | insert a s ha ih => rw [Finset.sum_insert ha, right_distrib_raw, ih, Finset.sum_insert ha]

private lemma mul_finset_sum_raw {ι : Type*} (u : NicholsHopf R m) (s : Finset ι)
    (f : ι → NicholsHopf R m) : u * (∑ i ∈ s, f i) = ∑ i ∈ s, u * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨b, S⟩; simp [mul_coeff]
  | insert a s ha ih => rw [Finset.sum_insert ha, left_distrib_raw, ih, Finset.sum_insert ha]

/-- Multiplication formula on canonical basis elements of `HopfAlgebra.NicholsHopf R m`. -/
theorem basisElem_mul_basisElem (b₁ : Bool) (S₁ : Finset (Fin m))
    (b₂ : Bool) (S₂ : Finset (Fin m)) :
    (basisElem b₁ S₁ : NicholsHopf R m) * basisElem b₂ S₂ =
      if Disjoint S₁ S₂ then
        (-1 : R) ^ (invCount S₁ S₂ + if b₂ then S₁.card else 0) •
          basisElem (xor b₁ b₂) (S₁ ∪ S₂)
      else 0 := by
  ext ⟨b, S⟩
  rw [mul_coeff]
  rw [Finset.sum_eq_single b₁]
  · by_cases hsub : S₁ ⊆ S
    · rw [Finset.sum_eq_single S₁]
      · simp only [basisElem_coeff, ↓reduceIte, mul_one, Prod.mk.injEq]
        by_cases hcond : xor b₁ b = b₂ ∧ S \ S₁ = S₂
        · rcases hcond with ⟨hxor, hsdiff⟩
          have hb : b = xor b₁ b₂ := by cases b₁ <;> cases b₂ <;> cases b <;> simp_all
          have hdisj : Disjoint S₁ S₂ := hsdiff ▸ Finset.disjoint_sdiff
          have hunion : S = S₁ ∪ S₂ := hsdiff ▸ (Finset.union_sdiff_of_subset hsub).symm
          rw [hxor, hsdiff]
          simp [hdisj, hb, hunion]
        · have hnot : ¬ (Disjoint S₁ S₂ ∧ b = xor b₁ b₂ ∧ S = S₁ ∪ S₂) := by
            rintro ⟨hdisj, rfl, rfl⟩
            exact hcond ⟨by cases b₁ <;> cases b₂ <;> rfl, Finset.union_sdiff_cancel_left hdisj⟩
          by_cases hd : Disjoint S₁ S₂
          · have hpair : ¬ (b = xor b₁ b₂ ∧ S = S₁ ∪ S₂) := fun h ↦ hnot ⟨hd, h.1, h.2⟩
            simp [hcond, hd, hpair]
          · simp [hcond, hd]
      · intro S' _ hne; simp [basisElem_coeff, hne]
      · intro h; exact absurd (Finset.mem_powerset.mpr hsub) h
    · have hzero : (∑ S' ∈ S.powerset,
          (-1 : R) ^ (invCount S' (S \ S') + if xor b₁ b then S'.card else 0) *
            (basisElem b₁ S₁ : NicholsHopf R m).coeff (b₁, S') *
            (basisElem b₂ S₂ : NicholsHopf R m).coeff (xor b₁ b, S \ S')) = 0 :=
        Finset.sum_eq_zero fun S' hS' ↦ by
          have hne : S' ≠ S₁ := fun heq ↦ hsub (heq ▸ Finset.mem_powerset.mp hS')
          simp [basisElem_coeff, hne]
      rw [hzero]
      have hne : S ≠ S₁ ∪ S₂ := fun heq ↦ hsub (heq ▸ Finset.subset_union_left)
      by_cases hd : Disjoint S₁ S₂ <;> simp [hd, hne]
  · intro b' _ hne
    exact Finset.sum_eq_zero fun S' _ ↦ by simp [basisElem_coeff, hne]
  · intro h; exact absurd (Finset.mem_univ b₁) h

private lemma basisElem_mul_assoc (b₁ : Bool) (S₁ : Finset (Fin m))
    (b₂ : Bool) (S₂ : Finset (Fin m)) (b₃ : Bool) (S₃ : Finset (Fin m)) :
    ((basisElem b₁ S₁ : NicholsHopf R m) * basisElem b₂ S₂) * basisElem b₃ S₃ =
      basisElem b₁ S₁ * (basisElem b₂ S₂ * basisElem b₃ S₃) := by
  rw [basisElem_mul_basisElem, basisElem_mul_basisElem]
  by_cases h12 : Disjoint S₁ S₂
  · by_cases h23 : Disjoint S₂ S₃
    · by_cases h13 : Disjoint S₁ S₃
      · have h12_3 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
        have h1_23 : Disjoint S₁ (S₂ ∪ S₃) := Finset.disjoint_union_right.mpr ⟨h12, h13⟩
        simp only [h12, h23, ↓reduceIte, smul_mul_raw, mul_smul_raw,
          basisElem_mul_basisElem, h12_3, h1_23, smul_smul, ← pow_add,
          invCount_union_left h12, invCount_union_right h23,
          Finset.card_union_of_disjoint h12, Bool.xor_assoc, Finset.union_assoc]
        congr 1
        cases b₂ <;> cases b₃
        · congr 1; simp; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_true, Bool.not_false]
          congr 1; omega
        · simp only [↓reduceIte, Bool.false_eq_true, Bool.xor_false]
          congr 1; omega
        · simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true, add_zero]
          have h1 : invCount S₁ S₂ + S₁.card +
              (invCount S₁ S₃ + invCount S₂ S₃ + (S₁.card + S₂.card)) =
              (invCount S₂ S₃ + S₂.card + (invCount S₁ S₂ + invCount S₁ S₃)) + 2 * S₁.card := by
            omega
          rw [h1, pow_add, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow, mul_one]
      · have h12_3 : ¬ Disjoint (S₁ ∪ S₂) S₃ := fun h ↦ h13 (Finset.disjoint_union_left.mp h).1
        have h1_23 : ¬ Disjoint S₁ (S₂ ∪ S₃) := fun h ↦ h13 (Finset.disjoint_union_right.mp h).2
        simp [h12, h23, smul_mul_raw, mul_smul_raw, basisElem_mul_basisElem, h12_3, h1_23]
    · have h12_3 : ¬ Disjoint (S₁ ∪ S₂) S₃ := fun h ↦ h23 (Finset.disjoint_union_left.mp h).2
      simp only [h12, h23, ↓reduceIte, smul_mul_raw, basisElem_mul_basisElem, h12_3, smul_zero]
      ext ⟨b, S⟩; simp [mul_coeff]
  · by_cases h23 : Disjoint S₂ S₃
    · have h1_23 : ¬ Disjoint S₁ (S₂ ∪ S₃) := fun h ↦ h12 (Finset.disjoint_union_right.mp h).1
      simp only [h12, h23, ↓reduceIte, mul_smul_raw, basisElem_mul_basisElem, h1_23, smul_zero]
      ext ⟨b, S⟩; simp [mul_coeff]
    · simp only [h12, h23, ↓reduceIte]
      ext ⟨b, S⟩; simp [mul_coeff]

/-- Associative unital ring structure on `HopfAlgebra.NicholsHopf R m`. -/
instance instRing : Ring (NicholsHopf R m) where
  left_distrib u v w := by exact left_distrib_raw u v w
  right_distrib u v w := by exact right_distrib_raw u v w
  zero_mul u := by ext ⟨b, S⟩; simp [mul_coeff]
  mul_zero u := by ext ⟨b, S⟩; simp [mul_coeff]
  mul_assoc u v w := by
    rw [← basis_decomp u, ← basis_decomp v, ← basis_decomp w]
    simp only [finset_sum_mul_raw, mul_finset_sum_raw, smul_mul_raw, mul_smul_raw,
      Finset.smul_sum, basisElem_mul_assoc]
  one_mul u := by
    rw [← basis_decomp u, mul_finset_sum_raw]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_smul_raw, ← basisElem_false_empty, basisElem_mul_basisElem]
    simp [Finset.disjoint_empty_left]
  mul_one u := by
    rw [← basis_decomp u, finset_sum_mul_raw]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_mul_raw, ← basisElem_false_empty, basisElem_mul_basisElem]
    simp [Finset.disjoint_empty_right]
  natCast_zero := by ext p; simp
  natCast_succ n := by ext p; simp only [natCast_coeff, add_coeff, one_coeff]; split_ifs <;> simp
  intCast_ofNat n := by ext p; simp
  intCast_negSucc n := by
    ext p; simp only [intCast_coeff, neg_coeff, natCast_coeff]; split_ifs <;> simp

/-- Associative `R`-algebra structure on `HopfAlgebra.NicholsHopf R m`. -/
instance instAlgebra : Algebra R (NicholsHopf R m) :=
  Algebra.ofModule (fun r u v ↦ by exact smul_mul_raw r u v)
    (fun r u v ↦ by exact mul_smul_raw r u v)

@[simp, grind =] theorem algebraMap_coeff (r : R) (p : Bool × Finset (Fin m)) :
    (algebraMap R (NicholsHopf R m) r).coeff p = if p = (false, ∅) then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [smul_coeff, one_coeff, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-! ### 3. Distinguished generators, relations, and universal property -/

/-- Distinguished group-like involution generator `g = basisElem true ∅` of `NicholsHopf R m`. -/
def g : NicholsHopf R m := basisElem true ∅

/-- Distinguished `(g, 1)`-skew-primitive generator `x i = basisElem false {i}`. -/
def x (i : Fin m) : NicholsHopf R m := basisElem false {i}

/-- Distinguished basis product `gx i = basisElem true {i} = g * x i`. -/
def gx (i : Fin m) : NicholsHopf R m := basisElem true {i}

theorem g_def : (g : NicholsHopf R m) = basisElem true ∅ := rfl

theorem x_def (i : Fin m) : (x i : NicholsHopf R m) = basisElem false {i} := rfl

theorem gx_def (i : Fin m) : (gx i : NicholsHopf R m) = basisElem true {i} := rfl

@[simp, grind =] theorem g_coeff (p : Bool × Finset (Fin m)) :
    (g : NicholsHopf R m).coeff p = if p = (true, ∅) then 1 else 0 := rfl

@[simp, grind =] theorem x_coeff (i : Fin m) (p : Bool × Finset (Fin m)) :
    (x i : NicholsHopf R m).coeff p = if p = (false, {i}) then 1 else 0 := rfl

@[simp, grind =] theorem gx_coeff (i : Fin m) (p : Bool × Finset (Fin m)) :
    (gx i : NicholsHopf R m).coeff p = if p = (true, {i}) then 1 else 0 := rfl

@[simp, grind =] theorem g_mul_g : (g : NicholsHopf R m) * g = 1 := by
  rw [g_def, basisElem_mul_basisElem]; simp

@[simp, grind =] theorem x_mul_x (i : Fin m) : (x i : NicholsHopf R m) * x i = 0 := by
  rw [x_def, basisElem_mul_basisElem]; simp

@[simp, grind =] theorem g_mul_x (i : Fin m) : (g : NicholsHopf R m) * x i = gx i := by
  rw [g_def, x_def, gx_def, basisElem_mul_basisElem]; simp

@[simp, grind =] theorem x_mul_g (i : Fin m) : (x i : NicholsHopf R m) * g = -(gx i) := by
  rw [x_def, g_def, gx_def, basisElem_mul_basisElem]; simp

@[simp, grind =] theorem g_mul_gx (i : Fin m) : (g : NicholsHopf R m) * gx i = x i := by
  rw [g_def, gx_def, x_def, basisElem_mul_basisElem]; simp

@[simp, grind =] theorem gx_mul_g (i : Fin m) : (gx i : NicholsHopf R m) * g = -(x i) := by
  rw [gx_def, g_def, x_def, basisElem_mul_basisElem]; simp

@[simp, grind =] theorem x_mul_gx_self (i : Fin m) : (x i : NicholsHopf R m) * gx i = 0 := by
  rw [x_def, gx_def, basisElem_mul_basisElem]; simp

@[simp, grind =] theorem gx_mul_x_self (i : Fin m) : (gx i : NicholsHopf R m) * x i = 0 := by
  rw [gx_def, x_def, basisElem_mul_basisElem]; simp

@[simp, grind =] theorem gx_mul_gx_self (i : Fin m) : (gx i : NicholsHopf R m) * gx i = 0 := by
  rw [gx_def, basisElem_mul_basisElem]; simp

/-- Anti-commutation relation `x i * x j = -(x j * x i)` for distinct `i ≠ j`. -/
theorem x_mul_x_comm {i j : Fin m} (hij : i ≠ j) :
    (x i : NicholsHopf R m) * x j = -(x j * x i) := by
  have hdisj1 : Disjoint ({i} : Finset (Fin m)) {j} := Finset.disjoint_singleton.mpr hij
  have hdisj2 : Disjoint ({j} : Finset (Fin m)) {i} := hdisj1.symm
  rw [x_def, x_def, basisElem_mul_basisElem, basisElem_mul_basisElem]
  simp only [hdisj1, hdisj2, ↓reduceIte, Bool.false_eq_true, add_zero, Bool.xor_false,
    Finset.union_comm {j} {i}, invCount_singleton_singleton]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simp [hlt, not_lt_of_gt hlt]
  · simp [hgt, not_lt_of_gt hgt]

/-- Universal anti-commutation `x i * x j + x j * x i = 0` for all `i j : Fin m`. -/
theorem x_mul_x_add_swap (i j : Fin m) : (x i : NicholsHopf R m) * x j + x j * x i = 0 := by
  by_cases h : i = j
  · subst h; simp
  · rw [x_mul_x_comm h, neg_add_cancel]

/-- Left multiplication of `basisElem b S` by `g` flips the boolean parity `b`. -/
theorem g_mul_basisElem (b : Bool) (S : Finset (Fin m)) :
    (g : NicholsHopf R m) * basisElem b S = basisElem (!b) S := by
  rw [g_def, basisElem_mul_basisElem]; simp

/-- Right multiplication of `basisElem b S` by `g` flips `b` and introduces `(-1) ^ S.card`. -/
theorem basisElem_mul_g (b : Bool) (S : Finset (Fin m)) :
    (basisElem b S : NicholsHopf R m) * g = (-1 : R) ^ S.card • basisElem (!b) S := by
  rw [g_def, basisElem_mul_basisElem]; simp

/-- Left multiplication of `basisElem false S` by `x a` when `a` is strictly smaller than every
element of `S`. -/
theorem x_mul_basisElem_of_lt {a : Fin m} {S : Finset (Fin m)} (h : ∀ b ∈ S, a < b) :
    (x a : NicholsHopf R m) * basisElem false S = basisElem false (insert a S) := by
  have ha : a ∉ S := fun haS ↦ lt_irrefl a (h a haS)
  have hdisj : Disjoint ({a} : Finset (Fin m)) S := Finset.disjoint_singleton_left.mpr ha
  have hinv : invCount {a} S = 0 := invCount_eq_zero_of_le fun u hu v hv ↦ by
    rw [Finset.mem_singleton.mp hu]; exact le_of_lt (h v hv)
  rw [x_def, basisElem_mul_basisElem]
  simp only [hdisj, ↓reduceIte, hinv, Bool.false_eq_true, add_zero, pow_zero, one_smul,
    Bool.xor_false, Finset.singleton_union]

/-- Every canonical basis element `basisElem b S` factors as `(if b then g else 1)` times the
sorted product of `x i` over `i ∈ S`. -/
theorem basisElem_eq_mul_listProd (b : Bool) (S : Finset (Fin m)) :
    (basisElem b S : NicholsHopf R m) =
      (if b then g else 1) * ((S.sort (· ≤ ·)).map x).prod := by
  suffices hfalse : (basisElem false S : NicholsHopf R m) = ((S.sort (· ≤ ·)).map x).prod by
    cases b
    · simp [hfalse]
    · simp only [↓reduceIte, ← hfalse, g_mul_basisElem]; rfl
  induction S using finset_induction_min with
  | h0 => simp
  | hstep a T hlt ih =>
    have ha : a ∉ T := fun haT ↦ lt_irrefl a (hlt a haT)
    rw [Finset.sort_insert (· ≤ ·) (fun b hb ↦ le_of_lt (hlt b hb)) ha, List.map_cons,
      List.prod_cons, ← ih, x_mul_basisElem_of_lt hlt]

section UniversalProperty

variable {A : Type*} [Ring A] [Algebra R A]

/-- Sorted generator monomial `(if b then G else 1) * ∏_{i ∈ S} X i` in an `R`-algebra `A`. -/
def liftElem (G : A) (X : Fin m → A) (b : Bool) (S : Finset (Fin m)) : A :=
  (if b then G else 1) * ((S.sort (· ≤ ·)).map X).prod

theorem liftElem_def (G : A) (X : Fin m → A) (b : Bool) (S : Finset (Fin m)) :
    liftElem G X b S = (if b then G else 1) * ((S.sort (· ≤ ·)).map X).prod := rfl

/-- Underlying `R`-linear map of the universal algebra lift out of `HopfAlgebra.NicholsHopf R m`.
-/
def liftLinearMap (G : A) (X : Fin m → A) : NicholsHopf R m →ₗ[R] A where
  toFun u := ∑ p : Bool × Finset (Fin m), u.coeff p • liftElem G X p.1 p.2
  map_add' u v := by simp only [add_coeff, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [smul_coeff, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem liftLinearMap_def (G : A) (X : Fin m → A) (u : NicholsHopf R m) :
    liftLinearMap (R := R) G X u =
      ∑ p : Bool × Finset (Fin m), u.coeff p • liftElem G X p.1 p.2 := rfl

@[simp, grind =] theorem liftLinearMap_basisElem (G : A) (X : Fin m → A)
    (b : Bool) (S : Finset (Fin m)) :
    liftLinearMap (R := R) G X (basisElem b S) = liftElem G X b S := by
  rw [liftLinearMap_def]
  simp only [basisElem_coeff, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (b, S)]
  simp

private lemma listProd_mul_G (G : A) (X : Fin m → A) (hXG : ∀ i, X i * G = -(G * X i)) :
    ∀ L : List (Fin m), (L.map X).prod * G = (-1 : R) ^ L.length • (G * (L.map X).prod)
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc,
      listProd_mul_G G X hXG l, mul_smul_comm]
    rw [← mul_assoc (X a) G, hXG a, neg_mul, mul_assoc, smul_neg, ← neg_smul,
      show -((-1 : R) ^ l.length) = (-1 : R) ^ (l.length + 1) by rw [pow_succ]; ring]

private lemma X_mul_sortProd (X : Fin m → A)
    (hX_sq : ∀ i, X i * X i = 0)
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) (i : Fin m) (S : Finset (Fin m)) :
    X i * ((S.sort (· ≤ ·)).map X).prod =
      if i ∈ S then 0
      else (-1 : R) ^ (S.filter (· < i)).card • (((insert i S).sort (· ≤ ·)).map X).prod := by
  induction S using finset_induction_min with
  | h0 => simp
  | hstep a T hlt ih =>
    have ha : a ∉ T := fun haT ↦ lt_irrefl a (hlt a haT)
    rw [Finset.sort_insert (· ≤ ·) (fun b hb ↦ le_of_lt (hlt b hb)) ha,
      List.map_cons, List.prod_cons]
    rcases lt_trichotomy i a with hia | rfl | hai
    · have hiS : i ∉ insert a T := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨ne_of_lt hia, fun hiT ↦ lt_irrefl i (lt_trans hia (hlt i hiT))⟩
      have hfilt : (insert a T).filter (· < i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact not_lt_of_gt hia
        · exact not_lt_of_gt (lt_trans hia (hlt b hbT))
      have hmin : ∀ b ∈ insert a T, i ≤ b := fun b hb ↦
        (Finset.mem_insert.mp hb).elim (fun h ↦ le_of_lt (h ▸ hia))
          (fun hbT ↦ le_of_lt (lt_trans hia (hlt b hbT)))
      simp only [hiS, ↓reduceIte, hfilt, Finset.card_empty, pow_zero, one_smul]
      rw [Finset.sort_insert (· ≤ ·) hmin hiS, List.map_cons, List.prod_cons,
        Finset.sort_insert (· ≤ ·) (fun b hb ↦ le_of_lt (hlt b hb)) ha,
        List.map_cons, List.prod_cons]
    · simp only [Finset.mem_insert_self, ↓reduceIte, ← mul_assoc, hX_sq i, zero_mul]
    · rw [← mul_assoc, hXX i a (ne_of_gt hai), neg_mul, mul_assoc, ih]
      by_cases hiT : i ∈ T
      · simp [hiT]
      · have hiS : i ∉ insert a T := by simp [ne_of_gt hai, hiT]
        have hmin : ∀ b ∈ insert i T, a ≤ b := fun b hb ↦
          (Finset.mem_insert.mp hb).elim (fun h ↦ le_of_lt (h ▸ hai))
            (fun hbT ↦ le_of_lt (hlt b hbT))
        have ha' : a ∉ insert i T := by simp [ne_of_lt hai, ha]
        have hfilt : (insert a T).filter (· < i) = insert a (T.filter (· < i)) := by
          rw [Finset.filter_insert]; simp [hai]
        have ha_filt : a ∉ T.filter (· < i) := fun h ↦ ha (Finset.mem_filter.mp h).1
        simp only [hiT, hiS, ↓reduceIte, mul_smul_comm, ← neg_smul, hfilt,
          Finset.card_insert_of_notMem ha_filt]
        rw [show -((-1 : R) ^ (T.filter (· < i)).card) =
          (-1 : R) ^ ((T.filter (· < i)).card + 1) by rw [pow_succ]; ring,
          Finset.insert_comm i a T, Finset.sort_insert (· ≤ ·) hmin ha',
          List.map_cons, List.prod_cons]

private lemma sortProd_mul_sortProd (X : Fin m → A)
    (hX_sq : ∀ i, X i * X i = 0)
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) (S₁ S₂ : Finset (Fin m)) :
    ((S₁.sort (· ≤ ·)).map X).prod * ((S₂.sort (· ≤ ·)).map X).prod =
      if Disjoint S₁ S₂ then
        (-1 : R) ^ invCount S₁ S₂ • (((S₁ ∪ S₂).sort (· ≤ ·)).map X).prod
      else 0 := by
  induction S₁ using finset_induction_min with
  | h0 => simp
  | hstep a T hlt ih =>
    have ha : a ∉ T := fun haT ↦ lt_irrefl a (hlt a haT)
    rw [Finset.sort_insert (· ≤ ·) (fun b hb ↦ le_of_lt (hlt b hb)) ha,
      List.map_cons, List.prod_cons, mul_assoc, ih]
    by_cases hT : Disjoint T S₂
    · simp only [hT, ↓reduceIte, mul_smul_comm, X_mul_sortProd (R := R) X hX_sq hXX a (T ∪ S₂)]
      by_cases haS : a ∈ S₂
      · have hnd : ¬ Disjoint (insert a T) S₂ := fun h ↦
          Finset.disjoint_left.mp h (Finset.mem_insert_self a T) haS
        simp [haS, hnd]
      · have haTS : a ∉ T ∪ S₂ := by simp [ha, haS]
        have hd : Disjoint (insert a T) S₂ := Finset.disjoint_insert_left.mpr ⟨haS, hT⟩
        have hfilt : (T ∪ S₂).filter (· < a) = S₂.filter (· < a) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_union]
          exact ⟨fun ⟨hb, hba⟩ ↦ ⟨hb.resolve_left fun hbT ↦ not_lt_of_gt (hlt b hbT) hba, hba⟩,
            fun ⟨hb, hba⟩ ↦ ⟨Or.inr hb, hba⟩⟩
        simp only [haTS, hd, ↓reduceIte, smul_smul, hfilt, invCount_insert_left ha, pow_add,
          mul_comm ((-1 : R) ^ invCount T S₂), Finset.insert_union]
    · have hnd : ¬ Disjoint (insert a T) S₂ := fun h ↦ hT (Finset.disjoint_insert_left.mp h).2
      simp [hT, hnd]

private lemma liftElem_mul_liftElem (G : A) (X : Fin m → A)
    (hG : G * G = 1) (hX_sq : ∀ i, X i * X i = 0)
    (hXG : ∀ i, X i * G = -(G * X i))
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i))
    (b₁ : Bool) (S₁ : Finset (Fin m)) (b₂ : Bool) (S₂ : Finset (Fin m)) :
    liftElem G X b₁ S₁ * liftElem G X b₂ S₂ =
      if Disjoint S₁ S₂ then
        (-1 : R) ^ (invCount S₁ S₂ + if b₂ then S₁.card else 0) •
          liftElem G X (xor b₁ b₂) (S₁ ∪ S₂)
      else 0 := by
  simp only [liftElem_def]
  have hmove :
      ((S₁.sort (· ≤ ·)).map X).prod * (if b₂ then G else 1) =
        (-1 : R) ^ (if b₂ then S₁.card else 0) •
          ((if b₂ then G else 1) * ((S₁.sort (· ≤ ·)).map X).prod) := by
    cases b₂
    · simp
    · simpa [Finset.length_sort] using listProd_mul_G (R := R) G X hXG (S₁.sort (· ≤ ·))
  have hGmul : (if b₁ then G else 1) * (if b₂ then G else 1) = if xor b₁ b₂ then G else 1 := by
    cases b₁ <;> cases b₂ <;> simp [hG]
  calc
    (if b₁ then G else 1) * ((S₁.sort (· ≤ ·)).map X).prod *
        ((if b₂ then G else 1) * ((S₂.sort (· ≤ ·)).map X).prod)
      = (if b₁ then G else 1) * (((S₁.sort (· ≤ ·)).map X).prod * (if b₂ then G else 1)) *
          ((S₂.sort (· ≤ ·)).map X).prod := by simp only [mul_assoc]
    _ = (-1 : R) ^ (if b₂ then S₁.card else 0) • ((if xor b₁ b₂ then G else 1) *
          (((S₁.sort (· ≤ ·)).map X).prod * ((S₂.sort (· ≤ ·)).map X).prod)) := by
        rw [hmove, mul_smul_comm, smul_mul_assoc, ← mul_assoc (if b₁ then G else 1), hGmul,
          mul_assoc]
    _ = if Disjoint S₁ S₂ then
          (-1 : R) ^ (invCount S₁ S₂ + if b₂ then S₁.card else 0) •
            ((if xor b₁ b₂ then G else 1) * (((S₁ ∪ S₂).sort (· ≤ ·)).map X).prod)
        else 0 := by
        rw [sortProd_mul_sortProd (R := R) X hX_sq hXX S₁ S₂]
        by_cases h : Disjoint S₁ S₂
        · simp only [h, ↓reduceIte, mul_smul_comm, smul_smul, ← pow_add, add_comm]
        · simp only [h, ↓reduceIte, mul_zero, smul_zero]

/-- Universal `R`-algebra homomorphism out of `HopfAlgebra.NicholsHopf R m` sending `g ↦ G` and
`x i ↦ X i` for any `G : A` and `X : Fin m → A` satisfying the Nichols algebra relations. -/
def liftAlgHom (G : A) (X : Fin m → A)
    (hG : G * G = 1) (hX_sq : ∀ i, X i * X i = 0)
    (hXG : ∀ i, X i * G = -(G * X i))
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) :
    NicholsHopf R m →ₐ[R] A :=
  AlgHom.ofLinearMap (liftLinearMap G X)
    (by rw [← basisElem_false_empty, liftLinearMap_basisElem, liftElem_def]; simp) <| by
    have hm : (LinearMap.mul R (NicholsHopf R m)).compr₂ (liftLinearMap (R := R) G X) =
        (LinearMap.mul R A).compl₁₂ (liftLinearMap (R := R) G X) (liftLinearMap (R := R) G X) := by
      refine linearMap_ext fun b₁ S₁ ↦ linearMap_ext fun b₂ S₂ ↦ ?_
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
        basisElem_mul_basisElem, liftLinearMap_basisElem]
      rw [liftElem_mul_liftElem (R := R) G X hG hX_sq hXG hXX]
      split_ifs <;> simp
    exact fun u v ↦ LinearMap.congr_fun (LinearMap.congr_fun hm u) v

theorem liftAlgHom_def (G : A) (X : Fin m → A)
    (hG : G * G = 1) (hX_sq : ∀ i, X i * X i = 0)
    (hXG : ∀ i, X i * G = -(G * X i))
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) (u : NicholsHopf R m) :
    liftAlgHom (R := R) G X hG hX_sq hXG hXX u =
      ∑ p : Bool × Finset (Fin m), u.coeff p • liftElem G X p.1 p.2 := rfl

@[simp, grind =] theorem liftAlgHom_basisElem (G : A) (X : Fin m → A)
    (hG : G * G = 1) (hX_sq : ∀ i, X i * X i = 0)
    (hXG : ∀ i, X i * G = -(G * X i))
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) (b : Bool) (S : Finset (Fin m)) :
    liftAlgHom (R := R) G X hG hX_sq hXG hXX (basisElem b S) = liftElem G X b S :=
  liftLinearMap_basisElem G X b S

@[simp, grind =] theorem liftAlgHom_g (G : A) (X : Fin m → A)
    (hG : G * G = 1) (hX_sq : ∀ i, X i * X i = 0)
    (hXG : ∀ i, X i * G = -(G * X i))
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) :
    liftAlgHom (R := R) G X hG hX_sq hXG hXX g = G := by
  rw [g_def, liftAlgHom_basisElem, liftElem_def]; simp

@[simp, grind =] theorem liftAlgHom_x (G : A) (X : Fin m → A)
    (hG : G * G = 1) (hX_sq : ∀ i, X i * X i = 0)
    (hXG : ∀ i, X i * G = -(G * X i))
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) (i : Fin m) :
    liftAlgHom (R := R) G X hG hX_sq hXG hXX (x i) = X i := by
  rw [x_def, liftAlgHom_basisElem, liftElem_def]; simp

@[simp, grind =] theorem liftAlgHom_gx (G : A) (X : Fin m → A)
    (hG : G * G = 1) (hX_sq : ∀ i, X i * X i = 0)
    (hXG : ∀ i, X i * G = -(G * X i))
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) (i : Fin m) :
    liftAlgHom (R := R) G X hG hX_sq hXG hXX (gx i) = G * X i := by
  rw [gx_def, liftAlgHom_basisElem, liftElem_def]; simp

/-- Two `R`-algebra homomorphisms out of `HopfAlgebra.NicholsHopf R m` coincide whenever they
agree on `g` and all `x i`. -/
@[ext]
theorem algHom_ext {f₁ f₂ : NicholsHopf R m →ₐ[R] A}
    (hg : f₁ g = f₂ g) (hx : ∀ i, f₁ (x i) = f₂ (x i)) : f₁ = f₂ := by
  apply AlgHom.toLinearMap_injective
  refine linearMap_ext fun b S ↦ ?_
  change f₁ (basisElem b S) = f₂ (basisElem b S)
  rw [basisElem_eq_mul_listProd, map_mul, map_mul, map_list_prod, map_list_prod,
    List.map_map, List.map_map]
  have hmap : (f₁ ∘ x) = (f₂ ∘ x) := funext hx
  rw [hmap]
  cases b <;> simp [hg]

/-- Uniqueness of `liftAlgHom`: any `R`-algebra homomorphism sending `g ↦ G` and `x i ↦ X i`
equals `liftAlgHom G X ...`. -/
theorem liftAlgHom_unique (G : A) (X : Fin m → A)
    (hG : G * G = 1) (hX_sq : ∀ i, X i * X i = 0)
    (hXG : ∀ i, X i * G = -(G * X i))
    (hXX : ∀ i j, i ≠ j → X i * X j = -(X j * X i))
    {f : NicholsHopf R m →ₐ[R] A} (hg : f g = G) (hx : ∀ i, f (x i) = X i) :
    f = liftAlgHom G X hG hX_sq hXG hXX :=
  algHom_ext (hg.trans (liftAlgHom_g G X hG hX_sq hXG hXX).symm)
    fun i ↦ (hx i).trans (liftAlgHom_x G X hG hX_sq hXG hXX i).symm

end UniversalProperty

/-! ### 4. Coalgebra, bialgebra, and Hopf algebra structure -/

/-- Comultiplication `R`-algebra homomorphism on `HopfAlgebra.NicholsHopf R m` determined by
`Δ(g) = g ⊗ g` and `Δ(x i) = g ⊗ x i + x i ⊗ 1`. -/
noncomputable def comulAlgHom :
    NicholsHopf R m →ₐ[R] NicholsHopf R m ⊗[R] NicholsHopf R m :=
  liftAlgHom (g ⊗ₜ[R] g) (fun i ↦ g ⊗ₜ[R] x i + x i ⊗ₜ[R] 1)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, g_mul_g]; rfl)
    (fun i ↦ by
      rw [add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, g_mul_g, x_mul_x, g_mul_x, x_mul_g,
        mul_one, one_mul, tmul_zero, zero_tmul, neg_tmul]
      abel)
    (fun i ↦ by
      rw [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, g_mul_g, g_mul_x, x_mul_g, mul_one, one_mul,
        tmul_neg, neg_tmul]
      abel)
    (fun i j hij ↦ by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        g_mul_g, g_mul_x, x_mul_g, mul_one, one_mul, x_mul_x_comm hij, tmul_neg, neg_tmul]
      abel)

/-- Counit `R`-algebra homomorphism on `HopfAlgebra.NicholsHopf R m` sending `g ↦ 1` and
`x i ↦ 0`. -/
def counitAlgHom : NicholsHopf R m →ₐ[R] R :=
  liftAlgHom (R := R) (1 : R) (fun _ ↦ 0) (by simp) (by simp) (by simp) (by simp)

@[simp, grind =] theorem comulAlgHom_g :
    comulAlgHom (g : NicholsHopf R m) = g ⊗ₜ[R] g := liftAlgHom_g _ _ _ _ _ _

@[simp, grind =] theorem comulAlgHom_x (i : Fin m) :
    comulAlgHom (x i : NicholsHopf R m) = g ⊗ₜ[R] x i + x i ⊗ₜ[R] 1 := liftAlgHom_x _ _ _ _ _ _ i

@[simp, grind =] theorem comulAlgHom_gx (i : Fin m) :
    comulAlgHom (gx i : NicholsHopf R m) = 1 ⊗ₜ[R] gx i + gx i ⊗ₜ[R] g := by
  rw [← g_mul_x, map_mul, comulAlgHom_g, comulAlgHom_x, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    g_mul_g, g_mul_x, mul_one]

@[simp, grind =] theorem counitAlgHom_g : counitAlgHom (g : NicholsHopf R m) = 1 :=
  liftAlgHom_g _ _ _ _ _ _

@[simp, grind =] theorem counitAlgHom_x (i : Fin m) : counitAlgHom (x i : NicholsHopf R m) = 0 :=
  liftAlgHom_x _ _ _ _ _ _ i

@[simp, grind =] theorem counitAlgHom_gx (i : Fin m) :
    counitAlgHom (gx i : NicholsHopf R m) = 0 := by
  rw [← g_mul_x, map_mul, counitAlgHom_g, counitAlgHom_x, mul_zero]

/-- Canonical `R`-bialgebra structure on `HopfAlgebra.NicholsHopf R m`. -/
noncomputable instance instBialgebra : Bialgebra R (NicholsHopf R m) :=
  Bialgebra.ofAlgHom comulAlgHom counitAlgHom
    (algHom_ext (by simp) fun i ↦ by
      simp only [AlgHom.comp_apply, comulAlgHom_x, map_add, Algebra.TensorProduct.map_tmul,
        comulAlgHom_g, map_one, Algebra.TensorProduct.one_def, add_tmul, tmul_add]
      abel)
    (algHom_ext (by simp) fun i ↦ by simp)
    (algHom_ext (by simp) fun i ↦ by simp)

@[simp, grind =] theorem comul_g : comul (R := R) (g : NicholsHopf R m) = g ⊗ₜ[R] g :=
  comulAlgHom_g (R := R) (m := m)

@[simp, grind =] theorem comul_x (i : Fin m) :
    comul (R := R) (x i : NicholsHopf R m) = g ⊗ₜ[R] x i + x i ⊗ₜ[R] 1 := comulAlgHom_x i

@[simp, grind =] theorem comul_gx (i : Fin m) :
    comul (R := R) (gx i : NicholsHopf R m) = 1 ⊗ₜ[R] gx i + gx i ⊗ₜ[R] g := comulAlgHom_gx i

@[simp, grind =] theorem counit_g : counit (R := R) (g : NicholsHopf R m) = 1 :=
  counitAlgHom_g (R := R) (m := m)

@[simp, grind =] theorem counit_x (i : Fin m) : counit (R := R) (x i : NicholsHopf R m) = 0 :=
  counitAlgHom_x i

@[simp, grind =] theorem counit_gx (i : Fin m) : counit (R := R) (gx i : NicholsHopf R m) = 0 :=
  counitAlgHom_gx i

/-- Explicit counit formula on canonical basis elements of `HopfAlgebra.NicholsHopf R m`. -/
@[simp, grind =]
theorem counit_basisElem (b : Bool) (S : Finset (Fin m)) :
    counit (R := R) (basisElem b S : NicholsHopf R m) = if S = ∅ then 1 else 0 := by
  change counitAlgHom (basisElem b S) = _
  rw [basisElem_eq_mul_listProd, map_mul, map_list_prod]
  have hb : counitAlgHom (if b then (g : NicholsHopf R m) else 1) = 1 := by cases b <;> simp
  rw [hb, one_mul]
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · simp only [Finset.ne_empty_of_mem ha, ↓reduceIte]
    refine List.prod_eq_zero (List.mem_map.mpr ⟨x a, ?_, counitAlgHom_x a⟩)
    exact List.mem_map.mpr ⟨a, (Finset.mem_sort (· ≤ ·)).mpr ha, rfl⟩

/-- Explicit powerset formula for comultiplication on canonical basis elements of
`HopfAlgebra.NicholsHopf R m`. -/
theorem comul_basisElem (b : Bool) (S : Finset (Fin m)) :
    comul (R := R) (basisElem b S : NicholsHopf R m) =
      ∑ T ∈ S.powerset, (-1 : R) ^ invCount T (S \ T) •
        (basisElem (xor b (T.card % 2 == 1)) (S \ T) ⊗ₜ[R] basisElem b T) := by
  suffices hfalse :
      comul (R := R) (basisElem false S : NicholsHopf R m) =
        ∑ T ∈ S.powerset, (-1 : R) ^ invCount T (S \ T) •
          (basisElem (T.card % 2 == 1) (S \ T) ⊗ₜ[R] basisElem false T) by
    cases b
    · simpa using hfalse
    · have hmul : (basisElem true S : NicholsHopf R m) = g * basisElem false S := by
        rw [g_mul_basisElem]; rfl
      rw [hmul, Bialgebra.comul_mul, comul_g, hfalse, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, g_mul_basisElem, g_mul_basisElem]
      simp
  induction S using finset_induction_min with
  | h0 => simp [Algebra.TensorProduct.one_def]
  | hstep a U hlt ih =>
    have ha : a ∉ U := fun haU ↦ lt_irrefl a (hlt a haU)
    rw [← x_mul_basisElem_of_lt hlt, Bialgebra.comul_mul, comul_x, ih, Finset.mul_sum,
      Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦ by
        have h1 : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
        have h2 : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
        simpa [h1, h2] using congrArg (fun s ↦ s.erase a) heq)]
      rw [← Finset.sum_add_distrib, add_comm]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTU : T ⊆ U := Finset.mem_powerset.mp hT
      have haT : a ∉ T := fun h ↦ ha (hTU h)
      have haUT : a ∉ U \ T := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      rw [mul_smul_comm, add_mul, smul_add, add_comm]
      rw [add_comm ((_ : NicholsHopf R m ⊗[R] NicholsHopf R m))]
      congr 1
      · have hdisj : Disjoint ({a} : Finset (Fin m)) (U \ T) :=
          Finset.disjoint_singleton_left.mpr haUT
        have hinv1 : invCount {a} (U \ T) = 0 := invCount_eq_zero_of_le fun u hu v hv ↦ by
          rw [Finset.mem_singleton.mp hu]; exact le_of_lt (hlt v (Finset.mem_sdiff.mp hv).1)
        have hsdiff : insert a U \ T = insert a (U \ T) := Finset.insert_sdiff_of_notMem U haT
        have hinv2 : invCount T (insert a U \ T) = T.card + invCount T (U \ T) := by
          rw [hsdiff, invCount_insert_right haUT,
            Finset.filter_true_of_mem fun b hb ↦ hlt b (hTU hb)]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, x_def, basisElem_mul_basisElem]
        simp only [hdisj, ↓reduceIte, hinv1, Finset.card_singleton, zero_add, smul_tmul',
          smul_smul, ← pow_add, Bool.false_xor, Finset.singleton_union, ← hsdiff]
        congr 1
        rw [hinv2, pow_add, pow_add, mul_comm ((-1 : R) ^ T.card)]
        congr 1
        rcases Nat.even_or_odd T.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hmod : (T.card % 2 == 1) = false := by
            have : T.card % 2 = 0 := by omega
            simp [this]
          have hpow : (-1 : R) ^ T.card = 1 := by
            rw [hk, ← two_mul, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow]
          rw [hmod, hpow]; simp
        · have hmod : (T.card % 2 == 1) = true := by
            have : T.card % 2 = 1 := by omega
            simp [this]
          have hpow : (-1 : R) ^ T.card = -1 := by
            rw [hk, pow_succ, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow, one_mul]
          rw [hmod, hpow]; simp
      · have hsdiff : insert a U \ insert a T = U \ T := by
          ext b; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨hb, hnb⟩ ↦ ⟨hb.resolve_left fun h ↦ hnb (Or.inl h),
              fun hbT ↦ hnb (Or.inr hbT)⟩,
            fun ⟨hbU, hnb⟩ ↦ ⟨Or.inr hbU, fun h ↦ h.elim (fun hba ↦ ha (hba ▸ hbU)) hnb⟩⟩
        have hfilt : (U \ T).filter (· < a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro b hb
          exact not_lt_of_gt (hlt b (Finset.mem_sdiff.mp hb).1)
        have hinv : invCount (insert a T) (insert a U \ insert a T) = invCount T (U \ T) := by
          rw [hsdiff, invCount_insert_left haT, hfilt]
          simp
        have hpar : (!(T.card % 2 == 1)) = ((insert a T).card % 2 == 1) := by
          rw [Finset.card_insert_of_notMem haT]
          rcases Nat.mod_two_eq_zero_or_one T.card with h | h <;> simp [Nat.add_mod, h]
        rw [Algebra.TensorProduct.tmul_mul_tmul, g_mul_basisElem,
          x_mul_basisElem_of_lt (fun b hb ↦ hlt b (hTU hb)), hinv, hsdiff, hpar]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))

/-- The generator `g` of `HopfAlgebra.NicholsHopf R m` is group-like. -/
theorem isGroupLikeElem_g : IsGroupLikeElem R (g : NicholsHopf R m) := ⟨counit_g, comul_g⟩

/-- Each generator `x i` of `HopfAlgebra.NicholsHopf R m` is `(g, 1)`-skew-primitive. -/
theorem isSkewPrimitiveElem_x (i : Fin m) :
    IsSkewPrimitiveElem R (g : NicholsHopf R m) 1 (x i) := ⟨counit_x i, comul_x i⟩

/-- Anti-algebra homomorphism `NicholsHopf R m →ₐ[R] (NicholsHopf R m)ᵐᵒᵖ` implementing the
antipode on `g ↦ op g` and `x i ↦ op (-gx i)`. -/
def antipodeOpAlgHom : NicholsHopf R m →ₐ[R] (NicholsHopf R m)ᵐᵒᵖ :=
  liftAlgHom (MulOpposite.op (g : NicholsHopf R m))
    (fun i ↦ MulOpposite.op (-(gx i : NicholsHopf R m)))
    (by rw [← MulOpposite.op_mul, g_mul_g]; rfl)
    (fun i ↦ by rw [← MulOpposite.op_mul, neg_mul_neg, gx_mul_gx_self]; rfl)
    (fun i ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_neg,
        mul_neg, g_mul_gx, neg_mul, gx_mul_g, neg_neg])
    (fun i j hij ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_neg,
        neg_mul_neg, neg_mul_neg]
      congr 1
      have hgx : ∀ a b : Fin m, a ≠ b → (gx a : NicholsHopf R m) * gx b = x b * x a :=
        fun a b hab ↦ by
          rw [← g_mul_x a, ← g_mul_x b, mul_assoc g (x a), ← mul_assoc (x a) g, x_mul_g,
            ← g_mul_x a, neg_mul, mul_neg, ← mul_assoc g (g * x a), ← mul_assoc g g, g_mul_g,
            one_mul, x_mul_x_comm hab.symm]
      rw [hgx j i hij.symm, hgx i j hij, x_mul_x_comm hij])

/-- Underlying `R`-linear antipode map on `HopfAlgebra.NicholsHopf R m`. -/
def antipodeLinearMap : NicholsHopf R m →ₗ[R] NicholsHopf R m :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ antipodeOpAlgHom.toLinearMap

theorem antipodeLinearMap_def (u : NicholsHopf R m) :
    antipodeLinearMap u = MulOpposite.unop (antipodeOpAlgHom u) := rfl

/-- `antipodeLinearMap` is anti-multiplicative (`S(u * v) = S(v) * S(u)`). -/
theorem antipodeLinearMap_mul (u v : NicholsHopf R m) :
    antipodeLinearMap (u * v) = antipodeLinearMap v * antipodeLinearMap u := by
  simp [antipodeLinearMap_def, map_mul]

@[simp, grind =] theorem antipodeLinearMap_one : antipodeLinearMap (1 : NicholsHopf R m) = 1 := by
  simp [antipodeLinearMap_def]

@[simp, grind =] theorem antipodeLinearMap_g : antipodeLinearMap (g : NicholsHopf R m) = g := by
  simp [antipodeLinearMap_def, antipodeOpAlgHom]

@[simp, grind =] theorem antipodeLinearMap_x (i : Fin m) :
    antipodeLinearMap (x i : NicholsHopf R m) = -(gx i) := by
  simp [antipodeLinearMap_def, antipodeOpAlgHom]

@[simp, grind =] theorem antipodeLinearMap_gx (i : Fin m) :
    antipodeLinearMap (gx i : NicholsHopf R m) = x i := by
  rw [← g_mul_x, antipodeLinearMap_mul, antipodeLinearMap_x, antipodeLinearMap_g,
    neg_mul, gx_mul_g, neg_neg]

private lemma antipode_rTensor_mul {u v : NicholsHopf R m}
    (hu : LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.rTensor _ (comul (R := R) u)) =
      algebraMap R _ (counit (R := R) u))
    (hv : LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.rTensor _ (comul (R := R) v)) =
      algebraMap R _ (counit (R := R) v)) :
    LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.rTensor _ (comul (R := R) (u * v))) =
      algebraMap R _ (counit (R := R) (u * v)) := by
  rw [Bialgebra.comul_mul, Bialgebra.counit_mul]
  have hgen : ∀ z₁ z₂ : NicholsHopf R m ⊗[R] NicholsHopf R m,
      LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.rTensor _ (z₁ * z₂)) =
      LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.rTensor _
        ((1 ⊗ₜ[R] LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.rTensor _ z₁)) * z₂)) := by
    intro z₁ z₂
    induction z₂ using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ => simp only [mul_add, map_add, hw₁, hw₂]
    | tmul b₁ b₂ =>
      induction z₁ using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ => simp only [add_mul, map_add, tmul_add, hw₁, hw₂]
      | tmul a₁ a₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, antipodeLinearMap_mul, one_mul, mul_assoc]
  have hcomm : ∀ (r : R) (w : NicholsHopf R m ⊗[R] NicholsHopf R m),
      ((1 : NicholsHopf R m) ⊗ₜ[R] algebraMap R (NicholsHopf R m) r) * w = r • w := fun r w ↦ by
    rw [Algebra.algebraMap_eq_smul_one, tmul_smul, ← Algebra.TensorProduct.one_def, smul_mul_assoc,
      one_mul]
  rw [hgen (comul (R := R) u) (comul (R := R) v), hu, hcomm, map_smul, map_smul, hv,
    map_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
    smul_mul_smul_comm, mul_one]

private lemma antipode_lTensor_mul {u v : NicholsHopf R m}
    (hu : LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.lTensor _ (comul (R := R) u)) =
      algebraMap R _ (counit (R := R) u))
    (hv : LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.lTensor _ (comul (R := R) v)) =
      algebraMap R _ (counit (R := R) v)) :
    LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.lTensor _ (comul (R := R) (u * v))) =
      algebraMap R _ (counit (R := R) (u * v)) := by
  rw [Bialgebra.comul_mul, Bialgebra.counit_mul]
  have hgen : ∀ z₁ z₂ : NicholsHopf R m ⊗[R] NicholsHopf R m,
      LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.lTensor _ (z₁ * z₂)) =
      LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.lTensor _
        (z₁ * (LinearMap.mul' R (NicholsHopf R m) (antipodeLinearMap.lTensor _ z₂) ⊗ₜ[R] 1))) := by
    intro z₁ z₂
    induction z₁ using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ => simp only [add_mul, map_add, hw₁, hw₂]
    | tmul a₁ a₂ =>
      induction z₂ using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ => simp only [mul_add, map_add, add_tmul, hw₁, hw₂]
      | tmul b₁ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, antipodeLinearMap_mul, mul_one, mul_assoc]
  have hcomm : ∀ (r : R) (w : NicholsHopf R m ⊗[R] NicholsHopf R m),
      w * (algebraMap R (NicholsHopf R m) r ⊗ₜ[R] (1 : NicholsHopf R m)) = r • w := fun r w ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul, tmul_smul,
      ← Algebra.TensorProduct.one_def, mul_smul_comm, mul_one]
  rw [hgen (comul (R := R) u) (comul (R := R) v), hv, hcomm, map_smul, map_smul, hu,
    map_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
    smul_mul_smul_comm, mul_one, mul_comm (counit u)]

/-- Canonical `R`-Hopf algebra structure on `HopfAlgebra.NicholsHopf R m`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (NicholsHopf R m) where
  antipode := antipodeLinearMap
  mul_antipode_rTensor_comul := by
    refine linearMap_ext fun b S ↦ ?_
    change LinearMap.mul' R _ (antipodeLinearMap.rTensor _ (comul (R := R) (basisElem b S))) =
      algebraMap R _ (counit (R := R) (basisElem b S))
    rw [basisElem_eq_mul_listProd]
    refine antipode_rTensor_mul (by cases b <;> simp [Algebra.TensorProduct.one_def]) ?_
    induction (S.sort (· ≤ ·)) with
    | nil => simp [Algebra.TensorProduct.one_def]
    | cons a l ih => exact antipode_rTensor_mul (by simp [map_add, neg_tmul]) ih
  mul_antipode_lTensor_comul := by
    refine linearMap_ext fun b S ↦ ?_
    change LinearMap.mul' R _ (antipodeLinearMap.lTensor _ (comul (R := R) (basisElem b S))) =
      algebraMap R _ (counit (R := R) (basisElem b S))
    rw [basisElem_eq_mul_listProd]
    refine antipode_lTensor_mul (by cases b <;> simp [Algebra.TensorProduct.one_def]) ?_
    induction (S.sort (· ≤ ·)) with
    | nil => simp [Algebra.TensorProduct.one_def]
    | cons a l ih => exact antipode_lTensor_mul (by simp [map_add, tmul_neg]) ih

@[simp, grind =] theorem antipode_g : HopfAlgebra.antipode R (g : NicholsHopf R m) = g :=
  antipodeLinearMap_g

@[simp, grind =] theorem antipode_x (i : Fin m) :
    HopfAlgebra.antipode R (x i : NicholsHopf R m) = -(gx i) := antipodeLinearMap_x i

@[simp, grind =] theorem antipode_gx (i : Fin m) :
    HopfAlgebra.antipode R (gx i : NicholsHopf R m) = x i := antipodeLinearMap_gx i

/-- Explicit antipode formula on canonical basis elements of `HopfAlgebra.NicholsHopf R m`. -/
theorem antipode_basisElem (b : Bool) (S : Finset (Fin m)) :
    HopfAlgebra.antipode R (basisElem b S : NicholsHopf R m) =
      (-1 : R) ^ (if b then 0 else S.card) • basisElem (xor b (S.card % 2 == 1)) S := by
  suffices hfalse :
      HopfAlgebra.antipode R (basisElem false S : NicholsHopf R m) =
        (-1 : R) ^ S.card • basisElem (S.card % 2 == 1) S by
    cases b
    · simpa using hfalse
    · have hmul : (basisElem true S : NicholsHopf R m) = g * basisElem false S := by
        rw [g_mul_basisElem]; rfl
      change antipodeLinearMap (basisElem true S) = _
      rw [hmul, antipodeLinearMap_mul, antipodeLinearMap_g]
      change antipode R (basisElem false S) * g = _
      rw [hfalse, smul_mul_assoc, basisElem_mul_g, smul_smul, ← pow_add, ← two_mul, pow_mul,
        show (-1 : R) ^ 2 = 1 by ring, one_pow]
      simp
  induction S using finset_induction_min with
  | h0 => simp
  | hstep a U hlt ih =>
    have ha : a ∉ U := fun haU ↦ lt_irrefl a (hlt a haU)
    change antipodeLinearMap (basisElem false (insert a U)) = _
    rw [← x_mul_basisElem_of_lt hlt, antipodeLinearMap_mul, antipodeLinearMap_x]
    change antipode R (basisElem false U) * -(gx a) = _
    rw [ih, smul_mul_assoc, mul_neg, ← g_mul_x, ← mul_assoc, basisElem_mul_g, smul_mul_assoc,
      smul_neg, smul_smul, ← neg_smul, x_def, basisElem_mul_basisElem]
    have hdisj : Disjoint U ({a} : Finset (Fin m)) := Finset.disjoint_singleton_right.mpr ha
    have hinv : invCount U {a} = U.card := by
      rw [invCount_singleton_right, Finset.filter_true_of_mem hlt]
    have hpar : (!(U.card % 2 == 1)) = ((insert a U).card % 2 == 1) := by
      rw [Finset.card_insert_of_notMem ha]
      rcases Nat.mod_two_eq_zero_or_one U.card with h | h <;> simp [Nat.add_mod, h]
    simp only [hdisj, ↓reduceIte, hinv, Bool.false_eq_true, add_zero, smul_smul, Bool.xor_false,
      Finset.union_singleton, hpar, Finset.card_insert_of_notMem ha]
    congr 1
    have h2 : (-1 : R) ^ (U.card + U.card) = 1 := by
      rw [← two_mul, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow]
    calc
      -((-1 : R) ^ U.card * (-1 : R) ^ U.card) * (-1 : R) ^ U.card
        = -((-1 : R) ^ (U.card + U.card)) * (-1 : R) ^ U.card := by rw [pow_add]
      _ = (-1 : R) ^ (U.card + 1) := by rw [h2, pow_succ]; ring

/-- Applying the antipode twice to `basisElem b S` multiplies by `(-1) ^ S.card`. -/
theorem antipode_antipode_basisElem (b : Bool) (S : Finset (Fin m)) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (basisElem b S : NicholsHopf R m)) =
      (-1 : R) ^ S.card • basisElem b S := by
  rw [antipode_basisElem, map_smul, antipode_basisElem, smul_smul, Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false]
  congr 1
  rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmod : (S.card % 2 == 1) = false := by
      have : S.card % 2 = 0 := by omega
      simp [this]
    have hpow : (-1 : R) ^ S.card = 1 := by
      rw [hk, ← two_mul, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow]
    cases b <;> simp [hmod, hpow]
  · have hmod : (S.card % 2 == 1) = true := by
      have : S.card % 2 = 1 := by omega
      simp [this]
    cases b <;> simp [hmod]

/-- Applying the antipode twice to `x i` negates `x i`. -/
theorem antipode_sq_x (i : Fin m) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (x i : NicholsHopf R m)) = -(x i) := by simp

/-! ### 5. Equivalence with Sweedler's four-dimensional Hopf algebra (`m = 1`) -/

/-- Canonical `R`-bialgebra equivalence between `NicholsHopf R 1` and Sweedler's four-dimensional
Hopf algebra `HopfAlgebra.SweedlerFour R`, sending `g ↦ SweedlerFour.g` and
`x 0 ↦ SweedlerFour.x`. -/
noncomputable def sweedlerFourBialgEquiv : NicholsHopf R 1 ≃ₐc[R] SweedlerFour R :=
  let fwd : NicholsHopf R 1 →ₐ[R] SweedlerFour R :=
    liftAlgHom SweedlerFour.g (fun _ ↦ SweedlerFour.x)
      SweedlerFour.g_mul_g (fun _ ↦ SweedlerFour.x_mul_x)
      (fun _ ↦ by rw [SweedlerFour.x_mul_g, SweedlerFour.g_mul_x])
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  let bwd : SweedlerFour R →ₐ[R] NicholsHopf R 1 :=
    SweedlerFour.liftAlgHom g (x 0)
      (by rw [x_mul_g, g_mul_x]) (by rw [sq, g_mul_g]) (by rw [sq, x_mul_x])
  let eAlg : NicholsHopf R 1 ≃ₐ[R] SweedlerFour R :=
    AlgEquiv.ofAlgHom fwd bwd
      (SweedlerFour.algHom_ext (by simp [fwd, bwd]) (by simp [fwd, bwd]))
      (algHom_ext (by simp [fwd, bwd]) fun i ↦ by rw [Subsingleton.elim i 0]; simp [fwd, bwd])
  BialgEquiv.ofAlgEquiv eAlg
    (algHom_ext (by simp [eAlg, fwd]) fun i ↦ by simp [eAlg, fwd])
    (algHom_ext (by simp [eAlg, fwd]) fun i ↦ by simp [eAlg, fwd])

theorem sweedlerFourBialgEquiv_def :
    ((sweedlerFourBialgEquiv : NicholsHopf R 1 ≃ₐc[R] SweedlerFour R) :
        NicholsHopf R 1 →ₐ[R] SweedlerFour R) =
      liftAlgHom SweedlerFour.g (fun _ ↦ SweedlerFour.x)
        SweedlerFour.g_mul_g (fun _ ↦ SweedlerFour.x_mul_x)
        (fun _ ↦ by rw [SweedlerFour.x_mul_g, SweedlerFour.g_mul_x])
        (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) := rfl

@[simp, grind =] theorem sweedlerFourBialgEquiv_g :
    sweedlerFourBialgEquiv (g : NicholsHopf R 1) = SweedlerFour.g := by
  change ((sweedlerFourBialgEquiv : NicholsHopf R 1 ≃ₐc[R] SweedlerFour R) :
      NicholsHopf R 1 →ₐ[R] SweedlerFour R) g = SweedlerFour.g
  rw [sweedlerFourBialgEquiv_def, liftAlgHom_g]

@[simp, grind =] theorem sweedlerFourBialgEquiv_x :
    sweedlerFourBialgEquiv (x 0 : NicholsHopf R 1) = SweedlerFour.x := by
  change ((sweedlerFourBialgEquiv : NicholsHopf R 1 ≃ₐc[R] SweedlerFour R) :
      NicholsHopf R 1 →ₐ[R] SweedlerFour R) (x 0) = SweedlerFour.x
  rw [sweedlerFourBialgEquiv_def, liftAlgHom_x]

@[simp, grind =] theorem sweedlerFourBialgEquiv_gx :
    sweedlerFourBialgEquiv (gx 0 : NicholsHopf R 1) = SweedlerFour.gx := by
  rw [← g_mul_x, map_mul, sweedlerFourBialgEquiv_g, sweedlerFourBialgEquiv_x, SweedlerFour.g_mul_x]

@[simp, grind =] theorem sweedlerFourBialgEquiv_symm_g :
    (sweedlerFourBialgEquiv (R := R)).symm (SweedlerFour.g : SweedlerFour R) = g := by
  rw [← sweedlerFourBialgEquiv_g, BialgEquiv.symm_apply_apply]

@[simp, grind =] theorem sweedlerFourBialgEquiv_symm_x :
    (sweedlerFourBialgEquiv (R := R)).symm (SweedlerFour.x : SweedlerFour R) = x 0 := by
  rw [← sweedlerFourBialgEquiv_x, BialgEquiv.symm_apply_apply]

@[simp, grind =] theorem sweedlerFourBialgEquiv_symm_gx :
    (sweedlerFourBialgEquiv (R := R)).symm (SweedlerFour.gx : SweedlerFour R) = gx 0 := by
  rw [← sweedlerFourBialgEquiv_gx, BialgEquiv.symm_apply_apply]

end RingAndAlgebra

end NicholsHopf

end HopfAlgebra
