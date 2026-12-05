module

public import PaperLib.Algebra.Octonion.CayleyDickson

import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# Iterated Cayley--Dickson Tower, Star-Preserving Embeddings, and Coordinate Projections

Iterated Cayley--Dickson doubling tower `CayleyDicksonIter A k` over an arbitrary base carrier `A`,
coherence-preserving recursive algebraic, star-ring, module, scalar-tower, and finiteness instances
for all `k : ℕ`, rank-doubling formula `finrank_cayleyDicksonIter`, canonical star-preserving
ring embeddings (`stepEmbed`, `iterEmbed`, `iterEmbedLe`), index-transport ring equivalences
(`castRingEquiv`), and `R`-linear coordinate projections (`stepProj`, `baseProj`), proved under
standard Lean axioms.

## Main declarations

* `CayleyDicksonTower.CayleyDicksonIter`, `CayleyDicksonTower.mkIter`: the `k`-th iterated
  Cayley--Dickson double `CayleyDicksonIter A 0 = A`,
  `CayleyDicksonIter A (k + 1) = CayleyDickson (CayleyDicksonIter A k)`, with recursive
  `AddCommGroupWithOne`, `NonAssocRing`, `StarRing`, `Module R`, `SMulCommClass`, `IsScalarTower`,
  `PaperLib.StructurableAlgebra.IsLinearStar`, `Nontrivial`, `Module.Free`, and `Module.Finite`
  instances.
* `CayleyDicksonTower.zeroLinearEquiv`, `CayleyDicksonTower.linearEquivProdIter`,
  `CayleyDicksonTower.finrank_cayleyDicksonIter`: canonical `R`-linear identifications at levels
  `0` and `k + 1` and the rank-doubling formula
  `Module.finrank R (CayleyDicksonIter A k) = 2 ^ k * Module.finrank R A`.
* `CayleyDicksonTower.stepEmbed`, `CayleyDicksonTower.iterEmbed`,
  `CayleyDicksonTower.castRingEquiv`, `CayleyDicksonTower.iterEmbedLe`: canonical star- and
  scalar-preserving injective ring homomorphisms and transport equivalences along the tower, with
  directed-system functoriality `iterEmbed_add` and `iterEmbedLe_comp`.
* `CayleyDicksonTower.stepProj`, `CayleyDicksonTower.baseProj`: canonical `R`-linear coordinate
  projections onto the predecessor level and the base algebra `A`, satisfying `stepProj_mul_star`,
  `baseProj_iterEmbed_zero`, `baseProj_iterEmbedLe_zero`, `baseProj_star`, and `baseProj_one`.

## Source correspondence

* L. E. Dickson, *On quaternions and their generalization and the history of the eight square
  theorem*, Ann. of Math. (2) **20** (1919), 155--171; R. D. Schafer, *An Introduction to
  Nonassociative Algebras*, Academic Press (1966), Chapter III, Section 4.
-/

@[expose] public section

namespace CayleyDicksonTower

open TauCeti TauCeti.CayleyDickson

universe u v

/-! ### 1. Iterated Cayley--Dickson tower and coherence-preserving typeclass instances -/

/-- The `k`-th iterated Cayley--Dickson double of `A`: `CayleyDicksonIter A 0 = A` and
`CayleyDicksonIter A (k + 1) = CayleyDickson (CayleyDicksonIter A k)`. -/
def CayleyDicksonIter (A : Type u) : ℕ → Type u
  | 0 => A
  | k + 1 => CayleyDickson (CayleyDicksonIter A k)

/-- Definitional equality at level `0` of `CayleyDicksonIter`. -/
theorem cayleyDicksonIter_zero (A : Type u) : CayleyDicksonIter A 0 = A := rfl

/-- Definitional equality at level `k + 1` of `CayleyDicksonIter`. -/
theorem cayleyDicksonIter_succ (A : Type u) (k : ℕ) :
    CayleyDicksonIter A (k + 1) = CayleyDickson (CayleyDicksonIter A k) := rfl

section TowerInstances

variable {A : Type u}

/-- Zero element of `CayleyDicksonIter A k`, defined recursively from `[Zero A]`. -/
instance instZeroIter [Zero A] : ∀ k, Zero (CayleyDicksonIter A k)
  | 0 => (inferInstance : Zero A)
  | k + 1 => ⟨⟨(instZeroIter k).zero, (instZeroIter k).zero⟩⟩

/-- Inhabited instance on `CayleyDicksonIter A k`, defined recursively from `[Zero A]`. -/
instance instInhabitedIter [Zero A] : ∀ k, Inhabited (CayleyDicksonIter A k)
  | 0 => ⟨(0 : A)⟩
  | k + 1 => ⟨⟨(instZeroIter k).zero, (instZeroIter k).zero⟩⟩

/-- Multiplicative identity of `CayleyDicksonIter A k`, defined recursively from
`[Zero A] [One A]`. -/
instance instOneIter [Zero A] [One A] : ∀ k, One (CayleyDicksonIter A k)
  | 0 => (inferInstance : One A)
  | k + 1 => ⟨⟨(instOneIter k).one, (instZeroIter k).zero⟩⟩

/-- Addition on `CayleyDicksonIter A k`, defined recursively from `[Add A]`. -/
instance instAddIter [Add A] : ∀ k, Add (CayleyDicksonIter A k)
  | 0 => (inferInstance : Add A)
  | k + 1 => ⟨fun x y ↦ ⟨(instAddIter k).add x.fst y.fst, (instAddIter k).add x.snd y.snd⟩⟩

/-- Negation on `CayleyDicksonIter A k`, defined recursively from `[Neg A]`. -/
instance instNegIter [Neg A] : ∀ k, Neg (CayleyDicksonIter A k)
  | 0 => (inferInstance : Neg A)
  | k + 1 => ⟨fun x ↦ ⟨(instNegIter k).neg x.fst, (instNegIter k).neg x.snd⟩⟩

/-- Subtraction on `CayleyDicksonIter A k`, defined recursively from `[Sub A]`. -/
instance instSubIter [Sub A] : ∀ k, Sub (CayleyDicksonIter A k)
  | 0 => (inferInstance : Sub A)
  | k + 1 => ⟨fun x y ↦ ⟨(instSubIter k).sub x.fst y.fst, (instSubIter k).sub x.snd y.snd⟩⟩

/-- Natural-number cast on `CayleyDicksonIter A k`. -/
instance instNatCastIter [Zero A] [NatCast A] : ∀ k, NatCast (CayleyDicksonIter A k)
  | 0 => (inferInstance : NatCast A)
  | k + 1 => ⟨fun n ↦ ⟨(instNatCastIter k).natCast n, (instZeroIter k).zero⟩⟩

/-- Integer cast on `CayleyDicksonIter A k`. -/
instance instIntCastIter [Zero A] [IntCast A] : ∀ k, IntCast (CayleyDicksonIter A k)
  | 0 => (inferInstance : IntCast A)
  | k + 1 => ⟨fun z ↦ ⟨(instIntCastIter k).intCast z, (instZeroIter k).zero⟩⟩

/-- Componentwise scalar multiplication on `CayleyDicksonIter A k`. -/
instance instSMulIter {R : Type v} [SMul R A] : ∀ k, SMul R (CayleyDicksonIter A k)
  | 0 => (inferInstance : SMul R A)
  | k + 1 => ⟨fun r x ↦ ⟨(instSMulIter k).smul r x.fst, (instSMulIter k).smul r x.snd⟩⟩

/-- Cayley--Dickson star involution on `CayleyDicksonIter A k`. -/
instance instStarIter [Neg A] [Star A] : ∀ k, Star (CayleyDicksonIter A k)
  | 0 => (inferInstance : Star A)
  | k + 1 => ⟨fun x ↦ ⟨(instStarIter k).star x.fst, (instNegIter k).neg x.snd⟩⟩

/-- Cayley--Dickson multiplication on `CayleyDicksonIter A k`. -/
instance instMulIter [Mul A] [Add A] [Sub A] [Neg A] [Star A] :
    ∀ k, Mul (CayleyDicksonIter A k)
  | 0 => (inferInstance : Mul A)
  | k + 1 => ⟨fun x y ↦
    ⟨(instSubIter k).sub ((instMulIter k).mul x.fst y.fst)
        ((instMulIter k).mul ((instStarIter k).star y.snd) x.snd),
      (instAddIter k).add ((instMulIter k).mul y.snd x.fst)
        ((instMulIter k).mul x.snd ((instStarIter k).star y.fst))⟩⟩

@[simp] theorem zero_fst_iter [Zero A] (k : ℕ) : (0 : CayleyDicksonIter A (k + 1)).fst = 0 := rfl

@[simp] theorem zero_snd_iter [Zero A] (k : ℕ) : (0 : CayleyDicksonIter A (k + 1)).snd = 0 := rfl

@[simp] theorem one_fst_iter [Zero A] [One A] (k : ℕ) :
    (1 : CayleyDicksonIter A (k + 1)).fst = 1 := rfl

@[simp] theorem one_snd_iter [Zero A] [One A] (k : ℕ) :
    (1 : CayleyDicksonIter A (k + 1)).snd = 0 := rfl

@[simp] theorem add_fst_iter [Add A] (k : ℕ) (x y : CayleyDicksonIter A (k + 1)) :
    (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem add_snd_iter [Add A] (k : ℕ) (x y : CayleyDicksonIter A (k + 1)) :
    (x + y).snd = x.snd + y.snd := rfl

@[simp] theorem neg_fst_iter [Neg A] (k : ℕ) (x : CayleyDicksonIter A (k + 1)) :
    (-x).fst = -x.fst := rfl

@[simp] theorem neg_snd_iter [Neg A] (k : ℕ) (x : CayleyDicksonIter A (k + 1)) :
    (-x).snd = -x.snd := rfl

@[simp] theorem sub_fst_iter [Sub A] (k : ℕ) (x y : CayleyDicksonIter A (k + 1)) :
    (x - y).fst = x.fst - y.fst := rfl

@[simp] theorem sub_snd_iter [Sub A] (k : ℕ) (x y : CayleyDicksonIter A (k + 1)) :
    (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem smul_fst_iter {R : Type v} [SMul R A] (k : ℕ) (r : R)
    (x : CayleyDicksonIter A (k + 1)) : (r • x).fst = r • x.fst := rfl

@[simp] theorem smul_snd_iter {R : Type v} [SMul R A] (k : ℕ) (r : R)
    (x : CayleyDicksonIter A (k + 1)) : (r • x).snd = r • x.snd := rfl

@[simp] theorem star_fst_iter [Neg A] [Star A] (k : ℕ) (x : CayleyDicksonIter A (k + 1)) :
    (star x).fst = star x.fst := rfl

@[simp] theorem star_snd_iter [Neg A] [Star A] (k : ℕ) (x : CayleyDicksonIter A (k + 1)) :
    (star x).snd = -x.snd := rfl

@[simp] theorem mul_fst_iter [Mul A] [Add A] [Sub A] [Neg A] [Star A] (k : ℕ)
    (x y : CayleyDicksonIter A (k + 1)) :
    (x * y).fst = x.fst * y.fst - star y.snd * x.snd := rfl

@[simp] theorem mul_snd_iter [Mul A] [Add A] [Sub A] [Neg A] [Star A] (k : ℕ)
    (x y : CayleyDicksonIter A (k + 1)) :
    (x * y).snd = y.snd * x.fst + x.snd * star y.fst := rfl

@[simp] theorem star_zero_iter [Neg A] [Star A] [TrivialStar A] (x : CayleyDicksonIter A 0) :
    star x = x := star_trivial (R := A) x

/-- Pair constructor for `CayleyDicksonIter A (k + 1)` staying strictly at type
`CayleyDicksonIter A (k + 1)`. -/
def mkIter {k : ℕ} (a b : CayleyDicksonIter A k) : CayleyDicksonIter A (k + 1) := ⟨a, b⟩

/-- Definitional pair constructor formula for `mkIter`. -/
theorem mkIter_def {k : ℕ} (a b : CayleyDicksonIter A k) : mkIter a b = ⟨a, b⟩ := rfl

@[simp] theorem mkIter_fst {k : ℕ} (a b : CayleyDicksonIter A k) : (mkIter a b).fst = a := rfl

@[simp] theorem mkIter_snd {k : ℕ} (a b : CayleyDicksonIter A k) : (mkIter a b).snd = b := rfl

@[simp] theorem mkIter_star [Neg A] [Star A] {k : ℕ} (a b : CayleyDicksonIter A k) :
    star (mkIter a b) = mkIter (star a) (-b) := rfl

@[simp] theorem mkIter_mul [Mul A] [Add A] [Sub A] [Neg A] [Star A] {k : ℕ}
    (a b c d : CayleyDicksonIter A k) :
    mkIter a b * mkIter c d = mkIter (a * c - star d * b) (d * a + b * star c) := rfl

@[simp] theorem mkIter_add [Add A] {k : ℕ} (a b c d : CayleyDicksonIter A k) :
    mkIter a b + mkIter c d = mkIter (a + c) (b + d) := rfl

@[simp] theorem mkIter_sub [Sub A] {k : ℕ} (a b c d : CayleyDicksonIter A k) :
    mkIter a b - mkIter c d = mkIter (a - c) (b - d) := rfl

@[simp] theorem mkIter_neg [Neg A] {k : ℕ} (a b : CayleyDicksonIter A k) :
    -mkIter a b = mkIter (-a) (-b) := rfl

/-- Recursive `AddCommMonoid` structure on `CayleyDicksonIter A k`. -/
instance instAddCommMonoidIter [AddCommMonoid A] (k : ℕ) :
    AddCommMonoid (CayleyDicksonIter A k) where
  add := (instAddIter k).add
  zero := (instZeroIter k).zero
  nsmul := (instSMulIter (R := ℕ) k).smul
  add_assoc := by induction k with
    | zero => exact fun x y z ↦ add_assoc (G := A) x y z
    | succ k ih => exact fun x y z ↦ CayleyDickson.ext (ih _ _ _) (ih _ _ _)
  zero_add := by induction k with
    | zero => exact fun x ↦ zero_add (M := A) x
    | succ k ih => exact fun x ↦ CayleyDickson.ext (ih _) (ih _)
  add_zero := by induction k with
    | zero => exact fun x ↦ add_zero (M := A) x
    | succ k ih => exact fun x ↦ CayleyDickson.ext (ih _) (ih _)
  nsmul_zero := by induction k with
    | zero => exact fun x ↦ zero_nsmul (M := A) x
    | succ k ih => exact fun x ↦ CayleyDickson.ext (ih _) (ih _)
  nsmul_succ := by induction k with
    | zero => exact fun n x ↦ succ_nsmul (M := A) x n
    | succ k ih => exact fun n x ↦ CayleyDickson.ext (ih _ _) (ih _ _)
  add_comm := by induction k with
    | zero => exact fun x y ↦ add_comm (G := A) x y
    | succ k ih => exact fun x y ↦ CayleyDickson.ext (ih _ _) (ih _ _)

/-- Recursive `AddCommGroup` structure on `CayleyDicksonIter A k`. -/
instance instAddCommGroupIter [AddCommGroup A] (k : ℕ) :
    AddCommGroup (CayleyDicksonIter A k) where
  __ := instAddCommMonoidIter k
  neg := (instNegIter k).neg
  sub := (instSubIter k).sub
  zsmul := (instSMulIter (R := ℤ) k).smul
  neg_add_cancel := by induction k with
    | zero => exact fun x ↦ neg_add_cancel (G := A) x
    | succ k ih => exact fun x ↦ CayleyDickson.ext (ih _) (ih _)
  sub_eq_add_neg := by induction k with
    | zero => exact fun x y ↦ sub_eq_add_neg (G := A) x y
    | succ k ih => exact fun x y ↦ CayleyDickson.ext (ih _ _) (ih _ _)
  zsmul_zero' := by induction k with
    | zero => exact fun x ↦ zero_zsmul (G := A) x
    | succ k ih => exact fun x ↦ CayleyDickson.ext (ih _) (ih _)
  zsmul_succ' := by induction k with
    | zero => exact fun n x ↦ SubNegMonoid.zsmul_succ' (G := A) n x
    | succ k ih => exact fun n x ↦ CayleyDickson.ext (ih _ _) (ih _ _)
  zsmul_neg' := by induction k with
    | zero => exact fun n x ↦ SubNegMonoid.zsmul_neg' (G := A) n x
    | succ k ih => exact fun n x ↦ CayleyDickson.ext (ih _ _) (ih _ _)

/-- Recursive `AddCommGroupWithOne` structure on `CayleyDicksonIter A k`. -/
instance instAddCommGroupWithOneIter [AddCommGroupWithOne A] (k : ℕ) :
    AddCommGroupWithOne (CayleyDicksonIter A k) where
  __ := instAddCommGroupIter k
  one := (instOneIter k).one
  natCast := (instNatCastIter k).natCast
  intCast := (instIntCastIter k).intCast
  natCast_zero := by induction k with
    | zero => exact Nat.cast_zero (R := A) | succ k ih => exact CayleyDickson.ext ih rfl
  natCast_succ n := by induction k with
    | zero => exact Nat.cast_succ (R := A) n
    | succ k ih =>
      refine CayleyDickson.ext ih ?_
      change (0 : CayleyDicksonIter A k) = 0 + 0; exact (add_zero (0 : CayleyDicksonIter A k)).symm
  intCast_ofNat n := by induction k with
    | zero => exact Int.cast_natCast (R := A) n | succ k ih => exact CayleyDickson.ext ih rfl
  intCast_negSucc n := by induction k with
    | zero => exact Int.cast_negSucc (R := A) n
    | succ k ih =>
      refine CayleyDickson.ext ih ?_
      change (0 : CayleyDicksonIter A k) = -(0 : CayleyDicksonIter A k); exact neg_zero.symm

/-- Recursive `StarAddMonoid` structure on `CayleyDicksonIter A k`. -/
instance instStarAddMonoidIter [NonAssocRing A] [StarRing A] (k : ℕ) :
    StarAddMonoid (CayleyDicksonIter A k) where
  star_involutive := by induction k with
    | zero => exact fun x ↦ star_star (R := A) x
    | succ k ih => exact fun x ↦ CayleyDickson.ext (ih _) (neg_neg _)
  star_add := by induction k with
    | zero => exact fun x y ↦ star_add (R := A) x y
    | succ k ih => exact fun x y ↦ CayleyDickson.ext (ih _ _) (neg_add _ _)

private theorem ring_axioms_iter [NonAssocRing A] [StarRing A] (k : ℕ) :
    star (1 : CayleyDicksonIter A k) = 1 ∧
      (∀ x : CayleyDicksonIter A k, 0 * x = 0) ∧ (∀ x : CayleyDicksonIter A k, x * 0 = 0) ∧
      (∀ x : CayleyDicksonIter A k, 1 * x = x) ∧ (∀ x : CayleyDicksonIter A k, x * 1 = x) ∧
      (∀ x y z : CayleyDicksonIter A k, x * (y + z) = x * y + x * z) ∧
      (∀ x y z : CayleyDicksonIter A k, (x + y) * z = x * z + y * z) := by
  induction k with
  | zero =>
    exact ⟨star_one A, zero_mul (M₀ := A), mul_zero (M₀ := A), one_mul (M := A), mul_one (M := A),
      left_distrib (R := A), right_distrib (R := A)⟩
  | succ k ih =>
    obtain ⟨hs, hzL, hzR, hoL, hoR, hl, hr⟩ := ih
    refine ⟨CayleyDickson.ext hs neg_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; refine CayleyDickson.ext ?_ ?_ <;> simp [hzL, hzR]
    · intro x; refine CayleyDickson.ext ?_ ?_ <;> simp [hzL, hzR]
    · intro x; refine CayleyDickson.ext ?_ ?_ <;> simp [hoL, hoR, hzL, hzR]
    · intro x; refine CayleyDickson.ext ?_ ?_ <;> simp [hoR, hzL, hs]
    · intro x y z; refine CayleyDickson.ext ?_ ?_ <;> simp [hl, hr, star_add] <;> abel
    · intro x y z; refine CayleyDickson.ext ?_ ?_ <;> simp [hl, hr] <;> abel

/-- Recursive `NonAssocRing` structure on `CayleyDicksonIter A k`. -/
instance instNonAssocRingIter [NonAssocRing A] [StarRing A] (k : ℕ) :
    NonAssocRing (CayleyDicksonIter A k) where
  __ := instAddCommGroupWithOneIter k
  mul := (instMulIter k).mul
  left_distrib := by exact (ring_axioms_iter (A := A) k).2.2.2.2.2.1
  right_distrib := by exact (ring_axioms_iter (A := A) k).2.2.2.2.2.2
  zero_mul := by exact (ring_axioms_iter (A := A) k).2.1
  mul_zero := by exact (ring_axioms_iter (A := A) k).2.2.1
  one_mul := by exact (ring_axioms_iter (A := A) k).2.2.2.1
  mul_one := by exact (ring_axioms_iter (A := A) k).2.2.2.2.1

/-- Recursive `StarRing` structure on `CayleyDicksonIter A k`. -/
instance instStarRingIter [NonAssocRing A] [StarRing A] (k : ℕ) :
    StarRing (CayleyDicksonIter A k) where
  __ := instStarAddMonoidIter k
  star_mul := fun x y ↦ by induction k with
    | zero => exact star_mul (R := A) x y
    | succ k ih => refine CayleyDickson.ext (by simp [ih, neg_mul, mul_neg]) (by simp [add_comm])

/-- Nontriviality propagates across all levels of `CayleyDicksonIter A k`. -/
instance instNontrivialIter [Nontrivial A] (k : ℕ) : Nontrivial (CayleyDicksonIter A k) := by
  induction k with
  | zero => exact (inferInstance : Nontrivial A) | succ k _ => exact CayleyDickson.instNontrivial

section ModuleAndScalars

variable {R : Type v}

/-- Recursive `DistribMulAction R` structure on `CayleyDicksonIter A k`. -/
instance instDistribMulActionIter [Monoid R] [AddCommMonoid A] [DistribMulAction R A] (k : ℕ) :
    DistribMulAction R (CayleyDicksonIter A k) where
  smul := (instSMulIter (R := R) k).smul
  one_smul := by induction k with
    | zero => exact fun (x : A) ↦ one_smul R x
    | succ k ih => exact fun x ↦ CayleyDickson.ext (ih _) (ih _)
  mul_smul := by induction k with
    | zero => exact fun r s (x : A) ↦ mul_smul r s x
    | succ k ih => exact fun r s x ↦ CayleyDickson.ext (ih _ _ _) (ih _ _ _)
  smul_zero := by induction k with
    | zero => exact fun (r : R) ↦ smul_zero (A := A) r
    | succ k ih => exact fun r ↦ CayleyDickson.ext (ih _) (ih _)
  smul_add := by induction k with
    | zero => exact fun (r : R) (x y : A) ↦ smul_add r x y
    | succ k ih => exact fun r x y ↦ CayleyDickson.ext (ih _ _ _) (ih _ _ _)

/-- Recursive `Module R` structure on `CayleyDicksonIter A k`. -/
instance instModuleIter [Semiring R] [AddCommMonoid A] [Module R A] (k : ℕ) :
    Module R (CayleyDicksonIter A k) where
  __ := instDistribMulActionIter k
  add_smul := by induction k with
    | zero => exact fun r s (x : A) ↦ add_smul r s x
    | succ k ih => exact fun r s x ↦ CayleyDickson.ext (ih _ _ _) (ih _ _ _)
  zero_smul := by induction k with
    | zero => exact fun (x : A) ↦ zero_smul R x
    | succ k ih => exact fun x ↦ CayleyDickson.ext (ih _) (ih _)

/-- Scalar linearity of `star` propagates across all levels of `CayleyDicksonIter A k`. -/
instance instIsLinearStarIter [Monoid R] [NonAssocRing A] [StarRing A] [DistribMulAction R A]
    [PaperLib.StructurableAlgebra.IsLinearStar R A] (k : ℕ) :
    PaperLib.StructurableAlgebra.IsLinearStar R (CayleyDicksonIter A k) where
  star_smul r x := by induction k with
    | zero => exact PaperLib.StructurableAlgebra.star_smul (R := R) (A := A) r x
    | succ k ih => exact CayleyDickson.ext (ih _) (smul_neg r x.snd).symm

private theorem scalar_compat_iter [Monoid R] [NonAssocRing A] [StarRing A] [DistribMulAction R A]
    [SMulCommClass R A A] [IsScalarTower R A A]
    [PaperLib.StructurableAlgebra.IsLinearStar R A] (k : ℕ) :
    (∀ (r : R) (x y : CayleyDicksonIter A k), (r • x) * y = r • (x * y)) ∧
      (∀ (r : R) (x y : CayleyDicksonIter A k), x * (r • y) = r • (x * y)) := by
  induction k with
  | zero =>
    exact ⟨fun (r : R) (x y : A) ↦ smul_mul_assoc r x y,
      fun (r : R) (x y : A) ↦ mul_smul_comm r x y⟩
  | succ k ih =>
    obtain ⟨hL, hR⟩ := ih
    refine ⟨fun r x y ↦ CayleyDickson.ext ?_ ?_, fun r x y ↦ CayleyDickson.ext ?_ ?_⟩ <;>
      simp [hL, hR, PaperLib.StructurableAlgebra.star_smul, smul_sub, smul_add]

/-- Scalar tower compatibility `IsScalarTower R (CayleyDicksonIter A k) (CayleyDicksonIter A k)`
for all `k : ℕ`. -/
instance instIsScalarTowerIter [Monoid R] [NonAssocRing A] [StarRing A] [DistribMulAction R A]
    [SMulCommClass R A A] [IsScalarTower R A A]
    [PaperLib.StructurableAlgebra.IsLinearStar R A] (k : ℕ) :
    IsScalarTower R (CayleyDicksonIter A k) (CayleyDicksonIter A k) where
  smul_assoc r x y := (scalar_compat_iter (R := R) (A := A) k).1 r x y

/-- Right scalar commutativity `SMulCommClass R (CayleyDicksonIter A k) (CayleyDicksonIter A k)`
for all `k : ℕ`. -/
instance instSMulCommClassIter [Monoid R] [NonAssocRing A] [StarRing A] [DistribMulAction R A]
    [SMulCommClass R A A] [IsScalarTower R A A]
    [PaperLib.StructurableAlgebra.IsLinearStar R A] (k : ℕ) :
    SMulCommClass R (CayleyDicksonIter A k) (CayleyDicksonIter A k) where
  smul_comm r x y := ((scalar_compat_iter (R := R) (A := A) k).2 r x y).symm

/-- Canonical `R`-linear identification `CayleyDicksonIter A 0 ≃ₗ[R] A`. -/
def zeroLinearEquiv (R : Type v) (A : Type u) [Semiring R] [AddCommMonoid A] [Module R A] :
    CayleyDicksonIter A 0 ≃ₗ[R] A where
  toFun x := x; invFun x := x; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem zeroLinearEquiv_apply {R : Type v} {A : Type u} [Semiring R] [AddCommMonoid A]
    [Module R A] (x : CayleyDicksonIter A 0) : zeroLinearEquiv R A x = x := rfl

@[simp] theorem zeroLinearEquiv_symm_apply {R : Type v} {A : Type u} [Semiring R] [AddCommMonoid A]
    [Module R A] (x : A) : (zeroLinearEquiv R A).symm x = x := rfl

/-- Canonical `R`-linear coordinate splitting
`CayleyDicksonIter A (k + 1) ≃ₗ[R] CayleyDicksonIter A k × CayleyDicksonIter A k`. -/
def linearEquivProdIter (R : Type v) (A : Type u) [Semiring R] [AddCommMonoid A] [Module R A]
    (k : ℕ) : CayleyDicksonIter A (k + 1) ≃ₗ[R] CayleyDicksonIter A k × CayleyDicksonIter A k where
  toFun x := (x.fst, x.snd); invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem linearEquivProdIter_apply {R : Type v} {A : Type u} [Semiring R] [AddCommMonoid A]
    [Module R A] (k : ℕ) (x : CayleyDicksonIter A (k + 1)) :
    linearEquivProdIter R A k x = (x.fst, x.snd) := rfl

@[simp] theorem linearEquivProdIter_symm_apply {R : Type v} {A : Type u} [Semiring R]
    [AddCommMonoid A] [Module R A] (k : ℕ) (p : CayleyDicksonIter A k × CayleyDicksonIter A k) :
    (linearEquivProdIter R A k).symm p = ⟨p.1, p.2⟩ := rfl

/-- Freeness over `R` propagates across all levels of `CayleyDicksonIter A k`. -/
instance instModuleFreeIter [Semiring R] [AddCommMonoid A] [Module R A] [Module.Free R A]
    (k : ℕ) : Module.Free R (CayleyDicksonIter A k) := by
  induction k with
  | zero => exact Module.Free.of_equiv (zeroLinearEquiv R A).symm
  | succ k ih => have := ih; exact Module.Free.of_equiv (linearEquivProdIter R A k).symm

/-- Finiteness over `R` propagates across all levels of `CayleyDicksonIter A k`. -/
instance instModuleFiniteIter [Semiring R] [AddCommMonoid A] [Module R A] [Module.Finite R A]
    (k : ℕ) : Module.Finite R (CayleyDicksonIter A k) := by
  induction k with
  | zero => exact Module.Finite.equiv (zeroLinearEquiv R A).symm
  | succ k ih => have := ih; exact Module.Finite.equiv (linearEquivProdIter R A k).symm

/-- **Rank doubling formula**: `Module.finrank R (CayleyDicksonIter A k) = 2 ^ k * finrank R A`
for any free `R`-module `A` over a semiring `R` satisfying `StrongRankCondition R`. -/
theorem finrank_cayleyDicksonIter (R : Type v) (A : Type u) [Semiring R] [StrongRankCondition R]
    [AddCommMonoid A] [Module R A] [Module.Free R A] (k : ℕ) :
    Module.finrank R (CayleyDicksonIter A k) = 2 ^ k * Module.finrank R A := by
  induction k with
  | zero => rw [(zeroLinearEquiv R A).finrank_eq, pow_zero, one_mul]
  | succ k ih =>
    rw [(linearEquivProdIter R A k).finrank_eq, Module.finrank_prod_self, ih, pow_succ', mul_assoc]

end ModuleAndScalars

end TowerInstances

/-! ### 2. Star-preserving embeddings and coordinate projections along the tower -/

section EmbeddingsAndProjections

section Embeddings

variable {R A : Type*} [NonAssocRing A] [StarRing A]

/-- Canonical one-step star-preserving ring embedding
`CayleyDicksonIter A k →+* CayleyDicksonIter A (k + 1)` given by `CayleyDickson.inl`. -/
def stepEmbed (k : ℕ) : CayleyDicksonIter A k →+* CayleyDicksonIter A (k + 1) where
  toFun a := mkIter a 0
  map_one' := CayleyDickson.ext rfl rfl
  map_mul' _ _ := CayleyDickson.ext (by simp [mkIter_mul]) (by simp [mkIter_mul])
  map_zero' := CayleyDickson.ext rfl rfl
  map_add' _ _ := CayleyDickson.ext rfl (add_zero (0 : CayleyDicksonIter A k)).symm

/-- Definitional characterization of `stepEmbed` as `CayleyDickson.inl`. -/
theorem stepEmbed_def (k : ℕ) (x : CayleyDicksonIter A k) :
    stepEmbed k x = CayleyDickson.inl x := by
  rw [CayleyDickson.inl_def]; rfl

/-- Coordinate pair evaluation of `stepEmbed`. -/
@[grind =] theorem stepEmbed_apply (k : ℕ) (x : CayleyDicksonIter A k) :
    stepEmbed k x = ⟨x, 0⟩ := rfl

@[simp, grind =] theorem stepEmbed_fst (k : ℕ) (x : CayleyDicksonIter A k) :
    (stepEmbed k x).fst = x := rfl

@[simp, grind =] theorem stepEmbed_snd (k : ℕ) (x : CayleyDicksonIter A k) :
    (stepEmbed k x).snd = 0 := rfl

@[simp, grind =] theorem star_stepEmbed (k : ℕ) (x : CayleyDicksonIter A k) :
    star (stepEmbed k x) = stepEmbed k (star x) :=
  CayleyDickson.ext rfl neg_zero

@[simp, grind =] theorem stepEmbed_smul [Monoid R] [DistribMulAction R A]
    (k : ℕ) (r : R) (x : CayleyDicksonIter A k) :
    stepEmbed k (r • x) = r • stepEmbed k x :=
  CayleyDickson.ext rfl (smul_zero r).symm

/-- The one-step embedding `stepEmbed k` is injective. -/
theorem stepEmbed_injective (k : ℕ) : Function.Injective (stepEmbed (A := A) k) :=
  fun _ _ h ↦ congrArg CayleyDickson.fst h

@[simp, grind =] theorem stepEmbed_inj (k : ℕ) {x y : CayleyDicksonIter A k} :
    stepEmbed k x = stepEmbed k y ↔ x = y :=
  (stepEmbed_injective k).eq_iff

/-- Iterated star-preserving ring embedding
`CayleyDicksonIter A m →+* CayleyDicksonIter A (m + k)` built from `k` steps of `stepEmbed`. -/
def iterEmbed (m : ℕ) : (k : ℕ) → CayleyDicksonIter A m →+* CayleyDicksonIter A (m + k)
  | 0 => RingHom.id (CayleyDicksonIter A m)
  | k + 1 => (stepEmbed (m + k)).comp (iterEmbed m k)

@[simp] theorem iterEmbed_zero (m : ℕ) (x : CayleyDicksonIter A m) : iterEmbed m 0 x = x := rfl

@[simp] theorem iterEmbed_succ (m k : ℕ) (x : CayleyDicksonIter A m) :
    iterEmbed m (k + 1) x = stepEmbed (m + k) (iterEmbed m k x) := rfl

@[simp, grind =] theorem star_iterEmbed (m k : ℕ) (x : CayleyDicksonIter A m) :
    star (iterEmbed m k x) = iterEmbed m k (star x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterEmbed_succ, star_stepEmbed, ih, iterEmbed_succ]

@[simp, grind =] theorem iterEmbed_smul [Monoid R] [DistribMulAction R A] (m k : ℕ) (r : R)
    (x : CayleyDicksonIter A m) : iterEmbed m k (r • x) = r • iterEmbed m k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterEmbed_succ, ih, stepEmbed_smul, iterEmbed_succ]

/-- The iterated embedding `iterEmbed m k` is injective. -/
theorem iterEmbed_injective (m k : ℕ) : Function.Injective (iterEmbed (A := A) m k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih => exact (stepEmbed_injective (m + k)).comp ih

@[simp, grind =] theorem iterEmbed_inj (m k : ℕ) {x y : CayleyDicksonIter A m} :
    iterEmbed m k x = iterEmbed m k y ↔ x = y :=
  (iterEmbed_injective m k).eq_iff

/-- Transport ring isomorphism `CayleyDicksonIter A a ≃+* CayleyDicksonIter A b` along a
natural-number equality `h : a = b`. -/
def castRingEquiv {a b : ℕ} (h : a = b) : CayleyDicksonIter A a ≃+* CayleyDicksonIter A b := by
  subst h; exact RingEquiv.refl _

@[simp] theorem castRingEquiv_rfl {a : ℕ} (x : CayleyDicksonIter A a) :
    castRingEquiv rfl x = x := rfl

@[simp] theorem castRingEquiv_symm {a b : ℕ} (h : a = b) :
    (castRingEquiv (A := A) h).symm = castRingEquiv h.symm := by subst h; rfl

@[simp] theorem castRingEquiv_map_star {a b : ℕ} (h : a = b) (x : CayleyDicksonIter A a) :
    castRingEquiv h (star x) = star (castRingEquiv h x) := by subst h; rfl

@[simp] theorem castRingEquiv_map_smul [Monoid R] [DistribMulAction R A] {a b : ℕ} (h : a = b)
    (r : R) (x : CayleyDicksonIter A a) :
    castRingEquiv h (r • x) = r • castRingEquiv h x := by subst h; rfl

/-- Transitivity of `castRingEquiv`. -/
theorem castRingEquiv_trans {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : CayleyDicksonIter A a) :
    castRingEquiv h₂ (castRingEquiv h₁ x) = castRingEquiv (h₁.trans h₂) x := by subst h₁ h₂; rfl

/-- Compatibility of `castRingEquiv` with `stepEmbed`. -/
theorem castRingEquiv_stepEmbed {a b : ℕ} (h : a = b) (x : CayleyDicksonIter A a) :
    castRingEquiv (congrArg (· + 1) h) (stepEmbed a x) = stepEmbed b (castRingEquiv h x) := by
  subst h; rfl

/-- Compatibility of `castRingEquiv` with `iterEmbed`. -/
theorem castRingEquiv_iterEmbed {a b : ℕ} (h : a = b) (k : ℕ) (x : CayleyDicksonIter A a) :
    iterEmbed b k (castRingEquiv h x) = castRingEquiv (congrArg (· + k) h) (iterEmbed a k x) := by
  subst h; rfl

/-- Composition law for `iterEmbed`: `iterEmbed (m + k) l ∘ iterEmbed m k` agrees with
`iterEmbed m (k + l)` modulo `Nat.add_assoc`. -/
theorem iterEmbed_add (m k l : ℕ) (x : CayleyDicksonIter A m) :
    castRingEquiv (Nat.add_assoc m k l) (iterEmbed (m + k) l (iterEmbed m k x)) =
      iterEmbed m (k + l) x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change castRingEquiv (congrArg (· + 1) (Nat.add_assoc m k l))
        (stepEmbed (m + k + l) (iterEmbed (m + k) l (iterEmbed m k x))) =
      stepEmbed (m + (k + l)) (iterEmbed m (k + l) x)
    rw [castRingEquiv_stepEmbed (Nat.add_assoc m k l), ih]

/-- Order-indexed star-preserving ring embedding `CayleyDicksonIter A m →+* CayleyDicksonIter A n`
for any `m ≤ n`. -/
def iterEmbedLe {m n : ℕ} (h : m ≤ n) : CayleyDicksonIter A m →+* CayleyDicksonIter A n :=
  (castRingEquiv (Nat.add_sub_cancel' h)).toRingHom.comp (iterEmbed m (n - m))

/-- Definitional formula for `iterEmbedLe`. -/
theorem iterEmbedLe_def {m n : ℕ} (h : m ≤ n) (x : CayleyDicksonIter A m) :
    iterEmbedLe h x = castRingEquiv (Nat.add_sub_cancel' h) (iterEmbed m (n - m) x) := rfl

@[simp] theorem iterEmbedLe_refl (m : ℕ) (x : CayleyDicksonIter A m) :
    iterEmbedLe (le_refl m) x = x := by
  rw [iterEmbedLe_def]
  have h1 : ∀ (d : ℕ) (hd : d = 0) (h : m + d = m),
      castRingEquiv h (iterEmbed m d x) = x := fun d hd _ ↦ by subst hd; rfl
  exact h1 (m - m) (Nat.sub_self m) (Nat.add_sub_cancel' (le_refl m))

@[simp] theorem iterEmbedLe_add_right (m k : ℕ) (x : CayleyDicksonIter A m) :
    iterEmbedLe (Nat.le_add_right m k) x = iterEmbed m k x := by
  rw [iterEmbedLe_def]
  have h1 : ∀ (d : ℕ) (hd : d = k) (h : m + d = m + k),
      castRingEquiv h (iterEmbed m d x) = iterEmbed m k x := fun d hd _ ↦ by subst hd; rfl
  exact h1 (m + k - m) (Nat.add_sub_cancel_left m k) (Nat.add_sub_cancel' (Nat.le_add_right m k))

/-- One-step specialization of `iterEmbedLe`. -/
theorem iterEmbedLe_succ (m : ℕ) (x : CayleyDicksonIter A m) :
    iterEmbedLe (Nat.le_succ m) x = stepEmbed m x := by simp

/-- Functoriality of `iterEmbedLe` under transitivity `m ≤ n ≤ p`. -/
theorem iterEmbedLe_comp {m n p : ℕ} (hmn : m ≤ n) (hnp : n ≤ p) (x : CayleyDicksonIter A m) :
    iterEmbedLe hnp (iterEmbedLe hmn x) = iterEmbedLe (hmn.trans hnp) x := by
  rw [iterEmbedLe_def, iterEmbedLe_def, iterEmbedLe_def,
    castRingEquiv_iterEmbed, castRingEquiv_trans]
  have hadd : iterEmbed (m + (n - m)) (p - n) (iterEmbed m (n - m) x) =
      castRingEquiv (Nat.add_assoc m (n - m) (p - n)).symm
        (iterEmbed m (n - m + (p - n)) x) := by
    rw [← iterEmbed_add m (n - m) (p - n) x, castRingEquiv_trans]; rfl
  rw [hadd, castRingEquiv_trans]
  have hgen : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (h₁ : m + d₁ = p) (h₂ : m + d₂ = p)
      (z : CayleyDicksonIter A m),
      castRingEquiv h₁ (iterEmbed m d₁ z) = castRingEquiv h₂ (iterEmbed m d₂ z) :=
    fun d₁ d₂ hd _ _ z ↦ by subst hd; rfl
  exact hgen (n - m + (p - n)) (p - m) (by omega) _ _ x

@[simp, grind =] theorem star_iterEmbedLe {m n : ℕ} (h : m ≤ n) (x : CayleyDicksonIter A m) :
    star (iterEmbedLe h x) = iterEmbedLe h (star x) := by
  rw [iterEmbedLe_def, iterEmbedLe_def, ← castRingEquiv_map_star, star_iterEmbed]

@[simp, grind =] theorem iterEmbedLe_smul [Monoid R] [DistribMulAction R A] {m n : ℕ}
    (h : m ≤ n) (r : R) (x : CayleyDicksonIter A m) :
    iterEmbedLe h (r • x) = r • iterEmbedLe h x := by
  rw [iterEmbedLe_def, iterEmbedLe_def, ← castRingEquiv_map_smul, iterEmbed_smul]

/-- The order-indexed embedding `iterEmbedLe h` is injective. -/
theorem iterEmbedLe_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (iterEmbedLe (A := A) h) :=
  (castRingEquiv (Nat.add_sub_cancel' h)).injective.comp (iterEmbed_injective m (n - m))

@[simp, grind =] theorem iterEmbedLe_inj {m n : ℕ} (h : m ≤ n) {x y : CayleyDicksonIter A m} :
    iterEmbedLe h x = iterEmbedLe h y ↔ x = y := (iterEmbedLe_injective h).eq_iff

end Embeddings

section Projections

variable (R : Type*) {A : Type*} [Semiring R]

/-- One-step `R`-linear projection `CayleyDicksonIter A (k + 1) →ₗ[R] CayleyDicksonIter A k`
taking the first coordinate `fst`. -/
def stepProj [AddCommMonoid A] [Module R A] (k : ℕ) :
    CayleyDicksonIter A (k + 1) →ₗ[R] CayleyDicksonIter A k where
  toFun x := x.fst; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional formula for `stepProj`. -/
theorem stepProj_def [AddCommMonoid A] [Module R A] (k : ℕ) (x : CayleyDicksonIter A (k + 1)) :
    stepProj R k x = x.fst := rfl

@[simp, grind =] theorem stepProj_apply [AddCommMonoid A] [Module R A] (k : ℕ)
    (x : CayleyDicksonIter A (k + 1)) : stepProj R k x = x.fst := rfl

@[simp, grind =] theorem stepProj_stepEmbed [NonAssocRing A] [StarRing A] [Module R A] (k : ℕ)
    (x : CayleyDicksonIter A k) : stepProj R k (stepEmbed k x) = x := rfl

@[simp, grind =] theorem stepProj_inr [AddCommMonoid A] [Module R A] (k : ℕ)
    (x : CayleyDicksonIter A k) : stepProj R k (⟨0, x⟩ : CayleyDicksonIter A (k + 1)) = 0 := rfl

@[simp, grind =] theorem stepProj_star [NonAssocRing A] [StarRing A] [Module R A] (k : ℕ)
    (x : CayleyDicksonIter A (k + 1)) : stepProj R k (star x) = star (stepProj R k x) := rfl

@[simp, grind =] theorem stepProj_one [AddCommMonoid A] [One A] [Module R A] (k : ℕ) :
    stepProj R k (1 : CayleyDicksonIter A (k + 1)) = 1 := rfl

/-- Product formula for `stepProj R k (x * star y)`. -/
theorem stepProj_mul_star [NonAssocRing A] [StarRing A] [Module R A] (k : ℕ)
    (x y : CayleyDicksonIter A (k + 1)) :
    stepProj R k (x * star y) = x.fst * star y.fst + star y.snd * x.snd := by
  simp [neg_mul, sub_neg_eq_add]

/-- Canonical `R`-linear projection `π_A : CayleyDicksonIter A k →ₗ[R] A` onto the base level
`A`. -/
def baseProj [AddCommMonoid A] [Module R A] : (k : ℕ) → CayleyDicksonIter A k →ₗ[R] A
  | 0 => (zeroLinearEquiv R A).toLinearMap
  | k + 1 => (baseProj k).comp (stepProj R k)

@[simp] theorem baseProj_zero [AddCommMonoid A] [Module R A] (a : CayleyDicksonIter A 0) :
    baseProj R 0 a = a := rfl

@[simp] theorem baseProj_succ [AddCommMonoid A] [Module R A] (k : ℕ)
    (x : CayleyDicksonIter A (k + 1)) : baseProj R (k + 1) x = baseProj R k x.fst := rfl

/-- Compatibility of `baseProj` with `castRingEquiv`. -/
theorem baseProj_castRingEquiv [NonAssocRing A] [StarRing A] [Module R A] {a b : ℕ} (h : a = b)
    (x : CayleyDicksonIter A a) : baseProj R b (castRingEquiv h x) = baseProj R a x := by
  subst h; rfl

@[simp, grind =] theorem baseProj_iterEmbed_zero [NonAssocRing A] [StarRing A] [Module R A]
    (k : ℕ) (a : A) : baseProj R (0 + k) (iterEmbed 0 k a) = a := by
  induction k with | zero => rfl | succ k ih => exact ih

@[simp, grind =] theorem baseProj_iterEmbedLe_zero [NonAssocRing A] [StarRing A] [Module R A]
    (k : ℕ) (a : A) : baseProj R k (iterEmbedLe (Nat.zero_le k) a) = a := by
  let a0 : CayleyDicksonIter A 0 := a
  change baseProj R k (iterEmbedLe (Nat.zero_le k) a0) = a0
  rw [iterEmbedLe_def, baseProj_castRingEquiv]
  have hsub : ∀ (d : ℕ) (_ : d = k), baseProj R (0 + d) (iterEmbed 0 d a0) = a0 := by
    intro d hd; subst hd; exact baseProj_iterEmbed_zero R d a0
  exact hsub (k - 0) (Nat.sub_zero k)

@[simp, grind =] theorem baseProj_star [NonAssocRing A] [StarRing A] [Module R A] (k : ℕ)
    (x : CayleyDicksonIter A k) : baseProj R k (star x) = star (baseProj R k x) := by
  induction k with | zero => rfl | succ k ih => exact ih x.fst

@[simp, grind =] theorem baseProj_one [AddCommMonoid A] [One A] [Module R A] (k : ℕ) :
    baseProj R k (1 : CayleyDicksonIter A k) = 1 := by
  induction k with | zero => rfl | succ k ih => exact ih

/-- `baseProj` is invariant under the one-step embedding `stepEmbed`. -/
theorem baseProj_stepEmbed [NonAssocRing A] [StarRing A] [Module R A] (k : ℕ)
    (x : CayleyDicksonIter A k) : baseProj R (k + 1) (stepEmbed k x) = baseProj R k x := rfl

/-- `baseProj` vanishes on elements in the upper half `mkIter 0 x`. -/
theorem baseProj_inr [AddCommMonoid A] [Module R A] (k : ℕ) (x : CayleyDicksonIter A k) :
    baseProj R (k + 1) (mkIter 0 x) = 0 := by
  rw [baseProj_succ, mkIter_fst]; exact map_zero (baseProj R k)

end Projections

end EmbeddingsAndProjections

end CayleyDicksonTower
