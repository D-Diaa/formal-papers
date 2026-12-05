/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cyclic Frobenius Shift, Idempotents, and Norm Equations on Product Rings

For a ring or field $E$ and $f \in \mathbb{N}$, the product ring $E^f$ (`Fin f → E`) carries the
left cyclic shift $\varphi(x_0, x_1, \dots, x_{f-1}) = (x_1, \dots, x_{f-1}, x_0)$, modeling
$\tau \otimes 1_E$ on $L_0 \otimes_{\mathbb{Q}_p} E \cong E^f$ for an unramified extension
$L_0 / \mathbb{Q}_p$ of degree $f$.

## Main declarations

* Cyclic shift & constant vectors: `cyclicNext`, `cyclicPrev`, `cyclicPerm`, `frobShift`,
  `frobShiftRingEquiv`, `constVec`, `constVecRingHom`, `frobShift_eq_self_iff`,
  `frobShift_eq_self_iff_exists_constVec`.
* Idempotents, supports & right permutation action: `basisIdemp`, `subsetIdemp`, `suppFinset`,
  `permActVec`, `permActRingEquiv`, `permActFinset`.
* Block repetition: `repeatIndex`, `repeatVec`, `repeatVecRingHom`.
* Norm, trace & geometric twists: `phiNorm`, `phiNormHom`, `phiTrace`, `phiTraceHom`, `geomVec`.
* Twisted norm equation: `partialRatioProd`, `normSolVec`, `exists_twisted_frobShift_solution_iff`,
  `mul_eq_mul_frobShift_iff_exists_normSolVec`, `norm_lemma_solvability`,
  `constVec_mul_eq_constVec_mul_frobShift_iff`.
* Additive & inhomogeneous equations: `exists_sub_frobShift_eq_iff_phiTrace_eq_zero`,
  `exists_frobShift_sub_eq_iff_phiTrace_eq_zero`, `inhomogeneous_frobShift_geomVec_iff`,
  `frobShift_mul_eq_zero_or_all_ne_zero`, `one_of_frobShift_mul`.
-/

@[expose] public section

namespace PadicHodge

/-! ### 1. Cyclic shift on `Fin f` and product-ring Frobenius -/

section CyclicShift
variable {f : ℕ} {E : Type*}

/-- Forward cyclic successor `i ↦ (i + 1) mod f` on `Fin f`. -/
def cyclicNext (i : Fin f) : Fin f := ⟨(i.1 + 1) % f, Nat.mod_lt _ i.pos⟩

/-- Backward cyclic predecessor `i ↦ (i + f - 1) mod f` on `Fin f`. -/
def cyclicPrev (i : Fin f) : Fin f := ⟨(i.1 + f - 1) % f, Nat.mod_lt _ i.pos⟩

theorem cyclicNext_def (i : Fin f) : cyclicNext i = ⟨(i.1 + 1) % f, Nat.mod_lt _ i.pos⟩ := rfl

theorem cyclicPrev_def (i : Fin f) : cyclicPrev i = ⟨(i.1 + f - 1) % f, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =] theorem cyclicNext_val (i : Fin f) : (cyclicNext i).1 = (i.1 + 1) % f := rfl

@[simp, grind =] theorem cyclicPrev_val (i : Fin f) : (cyclicPrev i).1 = (i.1 + f - 1) % f := rfl

@[simp, grind =]
theorem cyclicPrev_cyclicNext (i : Fin f) : cyclicPrev (cyclicNext i) = i := by
  have hf : 0 < f := i.pos
  apply Fin.ext; change ((i.1 + 1) % f + f - 1) % f = i.1
  by_cases h : i.1 + 1 < f
  · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + f - 1 = i.1 + f by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · rw [show i.1 + 1 = f by omega, Nat.mod_self, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : f - 1 < f)]; omega

@[simp, grind =]
theorem cyclicNext_cyclicPrev (i : Fin f) : cyclicNext (cyclicPrev i) = i := by
  have hf : 0 < f := i.pos
  apply Fin.ext; change ((i.1 + f - 1) % f + 1) % f = i.1
  by_cases h : i.1 = 0
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : f - 1 < f),
      show f - 1 + 1 = f by omega, Nat.mod_self]
  · rw [show i.1 + f - 1 = (i.1 - 1) + f by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.1 - 1 < f),
      show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.isLt]

@[simp, grind =]
theorem cyclicNext_iterate_val (k : ℕ) (i : Fin f) : (cyclicNext^[k] i).1 = (i.1 + k) % f := by
  induction k with
  | zero => simpa using (Nat.mod_eq_of_lt i.isLt).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicNext_val, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- The cyclic shift permutation `i ↦ (i + 1) mod f` on `Fin f`. -/
def cyclicPerm (f : ℕ) : Equiv.Perm (Fin f) :=
  ⟨cyclicNext, cyclicPrev, cyclicPrev_cyclicNext, cyclicNext_cyclicPrev⟩

theorem cyclicPerm_def (f : ℕ) :
    cyclicPerm f = ⟨cyclicNext, cyclicPrev, cyclicPrev_cyclicNext, cyclicNext_cyclicPrev⟩ := rfl

@[simp, grind =] theorem cyclicPerm_apply (i : Fin f) : cyclicPerm f i = cyclicNext i := rfl

@[simp, grind =] theorem cyclicPerm_symm_apply (i : Fin f) :
    (cyclicPerm f).symm i = cyclicPrev i := rfl

@[simp, grind =] theorem cyclicPerm_pow_apply (k : ℕ) (i : Fin f) :
    (cyclicPerm f ^ k) i = ⟨(i.1 + k) % f, Nat.mod_lt _ i.pos⟩ := by
  apply Fin.ext; rw [Equiv.Perm.coe_pow]; exact cyclicNext_iterate_val k i

/-- The `f`-th power of `cyclicPerm f` is the identity permutation. -/
@[simp, grind =] theorem cyclicPerm_pow_f (f : ℕ) : cyclicPerm f ^ f = 1 := by
  ext i; rw [cyclicPerm_pow_apply]
  exact (Nat.add_mod_right i.1 f).trans (Nat.mod_eq_of_lt i.isLt)

/-- Left cyclic shift `(x₀, x₁, ..., x_{f-1}) ↦ (x₁, ..., x_{f-1}, x₀)` on `Fin f → E`. -/
def frobShift (v : Fin f → E) : Fin f → E := fun i ↦ v (cyclicNext i)

theorem frobShift_def (v : Fin f → E) : frobShift v = fun i ↦ v (cyclicNext i) := rfl

@[simp, grind =] theorem frobShift_apply (v : Fin f → E) (i : Fin f) :
    frobShift v i = v (cyclicNext i) := rfl

/-- Constant vector `(a, a, ..., a) : Fin f → E`. -/
def constVec (f : ℕ) (a : E) : Fin f → E := fun _ ↦ a

theorem constVec_def (a : E) : constVec f a = fun _ ↦ a := rfl

@[simp, grind =] theorem constVec_apply (a : E) (i : Fin f) : constVec f a i = a := rfl

@[simp, grind =] theorem frobShift_constVec (a : E) : frobShift (constVec f a) = constVec f a := rfl

/-- `constVec f` is injective whenever `0 < f`. -/
theorem constVec_injective (hf : 0 < f) : Function.Injective (constVec f (E := E)) :=
  fun _ _ h ↦ by simpa using congr_fun h ⟨0, hf⟩

/-- A vector is fixed by `frobShift` if and only if all of its coordinates are equal. -/
theorem frobShift_eq_self_iff {v : Fin f → E} : frobShift v = v ↔ ∀ i j : Fin f, v i = v j := by
  refine ⟨fun hv ↦ ?_, fun h ↦ funext fun i ↦ h (cyclicNext i) i⟩
  have hzero : ∀ n (hn : n < f), v ⟨n, hn⟩ = v ⟨0, Nat.zero_lt_of_lt hn⟩ := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; have hstep := congr_fun hv ⟨n, Nat.lt_of_succ_lt hn⟩
      simp only [frobShift_apply, cyclicNext_def, Nat.mod_eq_of_lt hn] at hstep
      exact hstep.trans (ih (Nat.lt_of_succ_lt hn))
  exact fun i j ↦ by rw [hzero i.1 i.isLt, hzero j.1 j.isLt]

/-- For `0 < f`, a vector is fixed by `frobShift` iff it is a constant vector. -/
theorem frobShift_eq_self_iff_exists_constVec (hf : 0 < f) {v : Fin f → E} :
    frobShift v = v ↔ ∃ c : E, v = constVec f c := by
  rw [frobShift_eq_self_iff]
  exact ⟨fun h ↦ ⟨v ⟨0, hf⟩, funext fun i ↦ h i ⟨0, hf⟩⟩, fun ⟨_, hc⟩ _ _ ↦ by rw [hc]; rfl⟩

@[simp, grind =]
theorem frobShift_iterate_apply (k : ℕ) (v : Fin f → E) (i : Fin f) :
    (frobShift^[k] v) i = v ⟨(i.1 + k) % f, Nat.mod_lt _ i.pos⟩ := by
  induction k generalizing i with
  | zero => simpa using congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)
  | succ k ih =>
    rw [Function.iterate_succ_apply', frobShift_apply, ih]; refine congrArg v (Fin.ext ?_)
    change ((i.1 + 1) % f + k) % f = (i.1 + (k + 1)) % f
    rw [Nat.mod_add_mod, show i.1 + 1 + k = i.1 + (k + 1) by omega]

@[simp, grind =] theorem frobShift_iterate_constVec (k : ℕ) (a : E) :
    frobShift^[k] (constVec f a) = constVec f a := by ext i; simp

@[simp, grind =] theorem frobShift_iterate_f (v : Fin f → E) : frobShift^[f] v = v := by
  ext i; rw [frobShift_iterate_apply]
  exact congrArg v (Fin.ext ((Nat.add_mod_right i.1 f).trans (Nat.mod_eq_of_lt i.isLt)))

/-- `frobShift` is injective on `Fin f → E`. -/
theorem frobShift_injective : Function.Injective (frobShift (f := f) (E := E)) := fun _ _ h ↦
  funext fun i ↦ by simpa [frobShift_apply, cyclicNext_cyclicPrev] using congr_fun h (cyclicPrev i)

@[simp, grind =] theorem frobShift_zero [Zero E] : frobShift (0 : Fin f → E) = 0 := rfl

@[simp, grind =] theorem frobShift_one [One E] : frobShift (1 : Fin f → E) = 1 := rfl

@[simp, grind =] theorem frobShift_add [Add E] (u v : Fin f → E) :
    frobShift (u + v) = frobShift u + frobShift v := rfl

@[simp, grind =] theorem frobShift_mul [Mul E] (u v : Fin f → E) :
    frobShift (u * v) = frobShift u * frobShift v := rfl

@[simp, grind =] theorem frobShift_neg [Neg E] (v : Fin f → E) :
    frobShift (-v) = -frobShift v := rfl

@[simp, grind =] theorem frobShift_sub [Sub E] (u v : Fin f → E) :
    frobShift (u - v) = frobShift u - frobShift v := rfl

@[simp, grind =] theorem frobShift_smul {R : Type*} [SMul R E] (c : R) (v : Fin f → E) :
    frobShift (c • v) = c • frobShift v := rfl

@[simp, grind =] theorem frobShift_iterate_zero [Zero E] (k : ℕ) :
    frobShift^[k] (0 : Fin f → E) = 0 := by ext i; simp

@[simp, grind =] theorem frobShift_iterate_one [One E] (k : ℕ) :
    frobShift^[k] (1 : Fin f → E) = 1 := by ext i; simp

@[simp, grind =] theorem frobShift_iterate_add [Add E] (k : ℕ) (u v : Fin f → E) :
    frobShift^[k] (u + v) = frobShift^[k] u + frobShift^[k] v := by ext i; simp

@[simp, grind =] theorem frobShift_iterate_mul [Mul E] (k : ℕ) (u v : Fin f → E) :
    frobShift^[k] (u * v) = frobShift^[k] u * frobShift^[k] v := by ext i; simp

theorem frobShift_iterate_const_mul [Mul E] (k : ℕ) (c : E) (v : Fin f → E) :
    frobShift^[k] (constVec f c * v) = constVec f c * frobShift^[k] v := by
  rw [frobShift_iterate_mul, frobShift_iterate_constVec]

@[simp, grind =] theorem constVec_zero [Zero E] : constVec f (0 : E) = 0 := rfl

@[simp, grind =] theorem constVec_one [One E] : constVec f (1 : E) = 1 := rfl

@[simp, grind =] theorem constVec_add [Add E] (a b : E) :
    constVec f (a + b) = constVec f a + constVec f b := rfl

@[simp, grind =] theorem constVec_mul [Mul E] (a b : E) :
    constVec f (a * b) = constVec f a * constVec f b := rfl

theorem constVec_mul_eq_smul [Mul E] (a : E) (v : Fin f → E) : constVec f a * v = a • v := rfl

/-- `frobShift` bundled as a ring automorphism of `Fin f → E`. -/
def frobShiftRingEquiv (f : ℕ) (E : Type*) [Semiring E] : (Fin f → E) ≃+* (Fin f → E) :=
  { toFun := frobShift, invFun := fun v i ↦ v (cyclicPrev i),
    left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Diagonal constant-vector embedding `E →+* (Fin f → E)`. -/
def constVecRingHom (f : ℕ) (E : Type*) [Semiring E] : E →+* (Fin f → E) :=
  { toFun := constVec f, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

theorem frobShiftRingEquiv_def [Semiring E] : ⇑(frobShiftRingEquiv f E) = frobShift := rfl

@[simp, grind =] theorem frobShiftRingEquiv_apply [Semiring E] (v : Fin f → E) :
    frobShiftRingEquiv f E v = frobShift v := rfl

@[simp, grind =] theorem frobShiftRingEquiv_symm_apply [Semiring E] (v : Fin f → E) (i : Fin f) :
    (frobShiftRingEquiv f E).symm v i = v (cyclicPrev i) := rfl

theorem constVecRingHom_def [Semiring E] : ⇑(constVecRingHom f E) = constVec f := rfl

@[simp, grind =] theorem constVecRingHom_apply [Semiring E] (a : E) :
    constVecRingHom f E a = constVec f a := rfl
end CyclicShift

/-! ### 2. Idempotents, supports, and right permutation actions -/

section IdempotentsAndPermutations
variable {m : ℕ} {E : Type*}

section ZeroOne
variable [Zero E] [One E]

/-- Standard coordinate idempotent `e_j` in `Fin m → E`, equal to `1` at `j` and `0` elsewhere. -/
def basisIdemp (j : Fin m) : Fin m → E := fun i ↦ if i = j then 1 else 0

theorem basisIdemp_def (j : Fin m) :
    (basisIdemp j : Fin m → E) = fun i ↦ if i = j then 1 else 0 := rfl

@[simp, grind =] theorem basisIdemp_apply (j i : Fin m) :
    (basisIdemp j : Fin m → E) i = if i = j then 1 else 0 := rfl

/-- Subset idempotent `f_J` in `Fin m → E`, equal to `1` on `J` and `0` outside `J`. -/
def subsetIdemp (J : Finset (Fin m)) : Fin m → E := fun i ↦ if i ∈ J then 1 else 0

theorem subsetIdemp_def (J : Finset (Fin m)) :
    (subsetIdemp J : Fin m → E) = fun i ↦ if i ∈ J then 1 else 0 := rfl

@[simp, grind =] theorem subsetIdemp_apply (J : Finset (Fin m)) (i : Fin m) :
    (subsetIdemp J : Fin m → E) i = if i ∈ J then 1 else 0 := rfl

@[simp, grind =] theorem subsetIdemp_empty :
    (subsetIdemp (∅ : Finset (Fin m)) : Fin m → E) = 0 := by ext i; simp

@[simp, grind =] theorem subsetIdemp_univ :
    (subsetIdemp (Finset.univ : Finset (Fin m)) : Fin m → E) = 1 := by ext i; simp
end ZeroOne

/-- Multiplication of subset idempotents corresponds to intersection of subsets. -/
@[simp, grind =] theorem subsetIdemp_inter [MulZeroOneClass E] (J₁ J₂ : Finset (Fin m)) :
    (subsetIdemp J₁ : Fin m → E) * subsetIdemp J₂ = subsetIdemp (J₁ ∩ J₂) := by
  ext i; by_cases h₁ : i ∈ J₁ <;> by_cases h₂ : i ∈ J₂ <;> simp [h₁, h₂]

theorem subsetIdemp_mul_self [MulZeroOneClass E] (J : Finset (Fin m)) :
    (subsetIdemp J : Fin m → E) * subsetIdemp J = subsetIdemp J := by
  rw [subsetIdemp_inter, Finset.inter_self]

/-- Every subset idempotent decomposes as the sum of the coordinate idempotents in `J`. -/
theorem subsetIdemp_eq_sum_basisIdemp [AddCommMonoid E] [One E] (J : Finset (Fin m)) :
    (subsetIdemp J : Fin m → E) = ∑ j ∈ J, (basisIdemp j : Fin m → E) := by
  ext i; rw [subsetIdemp_apply, Finset.sum_apply]; simp [basisIdemp_apply]

section Support
variable [Zero E] [DecidableEq E]

/-- Support finset `{i : Fin m | v i ≠ 0}` of a vector `v : Fin m → E`. -/
def suppFinset (v : Fin m → E) : Finset (Fin m) := Finset.univ.filter fun i ↦ v i ≠ 0

theorem suppFinset_def (v : Fin m → E) : suppFinset v = Finset.univ.filter fun i ↦ v i ≠ 0 := rfl

@[simp, grind =] theorem mem_suppFinset {v : Fin m → E} {i : Fin m} :
    i ∈ suppFinset v ↔ v i ≠ 0 := by simp [suppFinset_def]

@[simp, grind =] theorem suppFinset_zero : suppFinset (0 : Fin m → E) = ∅ := by ext i; simp

theorem suppFinset_eq_empty_iff {v : Fin m → E} : suppFinset v = ∅ ↔ v = 0 :=
  ⟨fun h ↦ funext fun i ↦ by_contra fun hi ↦ by have := mem_suppFinset.mpr hi; simp [h] at this,
    fun h ↦ by simp [h]⟩
end Support

/-- Over a nontrivial `MulZeroOneClass`, the support of `subsetIdemp J` is `J`. -/
@[simp, grind =] theorem suppFinset_subsetIdemp [MulZeroOneClass E] [Nontrivial E] [DecidableEq E]
    (J : Finset (Fin m)) : suppFinset (subsetIdemp J : Fin m → E) = J := by
  ext i; by_cases hi : i ∈ J <;> simp [hi]

/-- Multiplying a vector by the idempotent of its support leaves the vector unchanged. -/
@[simp, grind =] theorem subsetIdemp_suppFinset_mul [MulZeroOneClass E] [DecidableEq E]
    (v : Fin m → E) : subsetIdemp (suppFinset v) * v = v := by
  ext i; by_cases hi : v i = 0 <;> simp [hi]

/-- Right pullback action `(permActVec π v) i = v (π i)` of `π : Equiv.Perm (Fin m)`. -/
def permActVec (π : Equiv.Perm (Fin m)) (v : Fin m → E) : Fin m → E := fun i ↦ v (π i)

theorem permActVec_def (π : Equiv.Perm (Fin m)) (v : Fin m → E) :
    permActVec π v = fun i ↦ v (π i) := rfl

@[simp, grind =] theorem permActVec_apply (π : Equiv.Perm (Fin m)) (v : Fin m → E) (i : Fin m) :
    permActVec π v i = v (π i) := rfl

@[simp, grind =] theorem permActVec_one (v : Fin m → E) : permActVec 1 v = v := rfl

@[simp, grind =] theorem permActVec_mul (π₁ π₂ : Equiv.Perm (Fin m)) (v : Fin m → E) :
    permActVec (π₁ * π₂) v = permActVec π₂ (permActVec π₁ v) := rfl

theorem permActVec_cyclicPerm (v : Fin m → E) : permActVec (cyclicPerm m) v = frobShift v := rfl

/-- Bundled ring automorphism induced by the permutation pullback `permActVec π`. -/
def permActRingEquiv (π : Equiv.Perm (Fin m)) (E : Type*) [Semiring E] :
    (Fin m → E) ≃+* (Fin m → E) :=
  { toFun := permActVec π, invFun := permActVec π⁻¹,
    left_inv := fun _ ↦ funext fun _ ↦ by simp [permActVec_apply],
    right_inv := fun _ ↦ funext fun _ ↦ by simp [permActVec_apply],
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

theorem permActRingEquiv_def (π : Equiv.Perm (Fin m)) (E : Type*) [Semiring E] :
    ⇑(permActRingEquiv π E) = permActVec π := rfl

@[simp, grind =] theorem permActRingEquiv_apply [Semiring E] (π : Equiv.Perm (Fin m))
    (v : Fin m → E) : permActRingEquiv π E v = permActVec π v := rfl

@[simp, grind =] theorem permActRingEquiv_symm_apply [Semiring E] (π : Equiv.Perm (Fin m))
    (v : Fin m → E) : (permActRingEquiv π E).symm v = permActVec π⁻¹ v := rfl

/-- Right inverse-image action of `π : Equiv.Perm (Fin m)` on `J : Finset (Fin m)`:
`i ∈ permActFinset π J ↔ π i ∈ J`. -/
def permActFinset (π : Equiv.Perm (Fin m)) (J : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ π i ∈ J

theorem permActFinset_def (π : Equiv.Perm (Fin m)) (J : Finset (Fin m)) :
    permActFinset π J = Finset.univ.filter fun i ↦ π i ∈ J := rfl

@[simp, grind =] theorem mem_permActFinset (π : Equiv.Perm (Fin m)) (J : Finset (Fin m))
    (i : Fin m) : i ∈ permActFinset π J ↔ π i ∈ J := by simp [permActFinset_def]

@[simp, grind =] theorem permActFinset_one (J : Finset (Fin m)) :
    permActFinset 1 J = J := by ext i; simp

@[simp, grind =] theorem permActFinset_mul (π₁ π₂ : Equiv.Perm (Fin m)) (J : Finset (Fin m)) :
    permActFinset (π₁ * π₂) J = permActFinset π₂ (permActFinset π₁ J) := by
  ext i; simp [Equiv.Perm.mul_apply]

/-- `permActFinset π J` coincides with the inverse image `J.image π.symm`. -/
theorem permActFinset_eq_image_symm (π : Equiv.Perm (Fin m)) (J : Finset (Fin m)) :
    permActFinset π J = J.image π.symm := by
  ext i; simp only [mem_permActFinset, Finset.mem_image]
  exact ⟨fun hi ↦ ⟨π i, hi, π.symm_apply_apply i⟩, fun ⟨_, hj, h⟩ ↦ by simpa [← h] using hj⟩

/-- `permActVec` acts on subset idempotents via `permActFinset`. -/
@[simp, grind =] theorem permActVec_subsetIdemp [Zero E] [One E]
    (π : Equiv.Perm (Fin m)) (J : Finset (Fin m)) :
    permActVec π (subsetIdemp J : Fin m → E) = subsetIdemp (permActFinset π J) := by ext i; simp

/-- Product of a permuted subset idempotent with another subset idempotent. -/
theorem permActVec_subsetIdemp_mul [MulZeroOneClass E]
    (π : Equiv.Perm (Fin m)) (J₁ J₂ : Finset (Fin m)) :
    permActVec π (subsetIdemp J₁ : Fin m → E) * subsetIdemp J₂ =
      subsetIdemp (permActFinset π J₁ ∩ J₂) := by rw [permActVec_subsetIdemp, subsetIdemp_inter]

/-- Support finsets commute with the permutation pullback action. -/
@[simp, grind =] theorem suppFinset_permActVec [Zero E] [DecidableEq E]
    (π : Equiv.Perm (Fin m)) (v : Fin m → E) :
    suppFinset (permActVec π v) = permActFinset π (suppFinset v) := by ext i; simp

/-- `permActFinset` distributes over finite set intersection. -/
@[simp, grind =] theorem permActFinset_inter (π : Equiv.Perm (Fin m)) (J₁ J₂ : Finset (Fin m)) :
    permActFinset π (J₁ ∩ J₂) = permActFinset π J₁ ∩ permActFinset π J₂ := by ext i; simp
end IdempotentsAndPermutations

/-! ### 3. Block repetition embeddings (`repeatVec`) -/

section BlockRepetition
variable {e f : ℕ} {E : Type*}

/-- Projection `s ↦ s mod f` from `Fin (e * f)` to `Fin f`. -/
def repeatIndex (s : Fin (e * f)) : Fin f :=
  ⟨s.1 % f, Nat.mod_lt _ (Nat.pos_of_mul_pos_left s.pos)⟩

theorem repeatIndex_def (s : Fin (e * f)) :
    repeatIndex s = ⟨s.1 % f, Nat.mod_lt _ (Nat.pos_of_mul_pos_left s.pos)⟩ := rfl

@[simp, grind =] theorem repeatIndex_val (s : Fin (e * f)) : (repeatIndex s).1 = s.1 % f := rfl

/-- Repeat `v : Fin f → E` cyclically `e` times to obtain a vector in `Fin (e * f) → E`. -/
def repeatVec (e : ℕ) {f : ℕ} {E : Type*} (v : Fin f → E) : Fin (e * f) → E :=
  fun s ↦ v (repeatIndex s)

theorem repeatVec_def (v : Fin f → E) : repeatVec e v = fun s ↦ v (repeatIndex s) := rfl

@[simp, grind =] theorem repeatVec_apply (v : Fin f → E) (s : Fin (e * f)) :
    repeatVec e v s = v (repeatIndex s) := rfl

@[simp, grind =] theorem repeatVec_constVec (a : E) :
    repeatVec e (constVec f a) = constVec (e * f) a := rfl

@[simp, grind =] theorem repeatVec_zero [Zero E] : repeatVec e (0 : Fin f → E) = 0 := rfl

@[simp, grind =] theorem repeatVec_one [One E] : repeatVec e (1 : Fin f → E) = 1 := rfl

@[simp, grind =] theorem repeatVec_add [Add E] (u v : Fin f → E) :
    repeatVec e (u + v) = repeatVec e u + repeatVec e v := rfl

@[simp, grind =] theorem repeatVec_mul [Mul E] (u v : Fin f → E) :
    repeatVec e (u * v) = repeatVec e u * repeatVec e v := rfl

/-- `repeatVec e` is injective whenever `0 < e`. -/
theorem repeatVec_injective (he : 0 < e) :
    Function.Injective (repeatVec e (f := f) (E := E)) := fun _ _ h ↦ funext fun i ↦ by
  have hlt : i.1 < e * f := lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left f he)
  have hidx : repeatIndex (e := e) ⟨i.1, hlt⟩ = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa [repeatVec_apply, hidx] using congr_fun h ⟨i.1, hlt⟩

theorem repeatVec_eq_zero_iff [Zero E] (he : 0 < e) {v : Fin f → E} : repeatVec e v = 0 ↔ v = 0 :=
  ⟨fun h ↦ repeatVec_injective he (by simpa using h), fun h ↦ by simp [h]⟩

theorem repeatVec_ne_zero_iff [Zero E] (he : 0 < e) {v : Fin f → E} : repeatVec e v ≠ 0 ↔ v ≠ 0 :=
  not_congr (repeatVec_eq_zero_iff he)

/-- `repeatVec` intertwines the cyclic shifts on `Fin f` and `Fin (e * f)`. -/
theorem frobShift_repeatVec (v : Fin f → E) :
    frobShift (repeatVec e v) = repeatVec e (frobShift v) := by
  ext s; simp only [frobShift_apply, repeatVec_apply]; refine congrArg v (Fin.ext ?_)
  change ((s.1 + 1) % (e * f)) % f = (s.1 % f + 1) % f
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left f e), Nat.mod_add_mod]

/-- Block repetition bundled as a ring homomorphism `(Fin f → E) →+* (Fin (e * f) → E)`. -/
def repeatVecRingHom (e f : ℕ) (E : Type*) [Semiring E] : (Fin f → E) →+* (Fin (e * f) → E) :=
  { toFun := repeatVec e, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

theorem repeatVecRingHom_def (e f : ℕ) (E : Type*) [Semiring E] :
    ⇑(repeatVecRingHom e f E) = repeatVec e := rfl

@[simp, grind =] theorem repeatVecRingHom_apply [Semiring E] (v : Fin f → E) :
    repeatVecRingHom e f E v = repeatVec e v := rfl
end BlockRepetition

/-! ### 4. Frobenius norm, trace, and geometric twist vectors -/

private lemma frobShift_iterate_eq_cyclicPerm_pow {f : ℕ} {E : Type*}
    (v : Fin f → E) (i k : Fin f) : (frobShift^[k.1] v) i = v ((cyclicPerm f ^ i.1) k) := by
  rw [frobShift_iterate_apply, cyclicPerm_pow_apply]
  exact congrArg v (Fin.ext (by simp [Nat.add_comm]))

section NormTraceGeom
variable {f : ℕ} {E : Type*}

/-- Scalar Frobenius norm `∏ i : Fin f, v i` of a vector `v : Fin f → E`. -/
def phiNorm [CommMonoid E] (v : Fin f → E) : E := ∏ i : Fin f, v i

theorem phiNorm_def [CommMonoid E] (v : Fin f → E) : phiNorm v = ∏ i : Fin f, v i := rfl

/-- `phiNorm` bundled as a monoid homomorphism `(Fin f → E) →* E`. -/
def phiNormHom (f : ℕ) (E : Type*) [CommMonoid E] : (Fin f → E) →* E :=
  { toFun := phiNorm, map_one' := by simp [phiNorm_def],
    map_mul' := fun _ _ ↦ by simp [phiNorm_def, Finset.prod_mul_distrib] }

section Norm
variable [CommMonoid E]
theorem phiNormHom_def : ⇑(phiNormHom f E) = phiNorm := rfl

@[simp, grind =] theorem phiNormHom_apply (v : Fin f → E) : phiNormHom f E v = phiNorm v := rfl

@[simp, grind =] theorem phiNorm_one : phiNorm (1 : Fin f → E) = 1 := (phiNormHom f E).map_one

@[simp, grind =] theorem phiNorm_mul (u v : Fin f → E) :
    phiNorm (u * v) = phiNorm u * phiNorm v := (phiNormHom f E).map_mul u v

@[simp, grind =] theorem phiNorm_pow (v : Fin f → E) (n : ℕ) :
    phiNorm (v ^ n) = phiNorm v ^ n := (phiNormHom f E).map_pow v n

@[simp, grind =] theorem phiNorm_constVec (a : E) :
    phiNorm (constVec f a) = a ^ f := by simp [phiNorm_def]

@[simp, grind =] theorem phiNorm_frobShift (v : Fin f → E) :
    phiNorm (frobShift v) = phiNorm v := Equiv.prod_comp (cyclicPerm f) v

@[simp, grind =] theorem phiNorm_frobShift_iterate (k : ℕ) (v : Fin f → E) :
    phiNorm (frobShift^[k] v) = phiNorm v :=
  Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', phiNorm_frobShift, ih]) k

/-- The product of all cyclic shifts of `v` is the constant vector `constVec f (phiNorm v)`. -/
theorem prod_frobShift_iterate_eq_constVec_phiNorm (v : Fin f → E) :
    (∏ k : Fin f, frobShift^[k.1] v) = constVec f (phiNorm v) := by
  ext i; rw [Finset.prod_apply, constVec_apply, phiNorm_def]
  simp_rw [frobShift_iterate_eq_cyclicPerm_pow]; exact Equiv.prod_comp (cyclicPerm f ^ i.1) v
end Norm

/-- Over a nontrivial commutative monoid with zero and no zero divisors, `phiNorm v ≠ 0` iff
every coordinate of `v` is nonzero. -/
theorem phiNorm_ne_zero_iff [CommMonoidWithZero E] [NoZeroDivisors E] [Nontrivial E]
    {v : Fin f → E} : phiNorm v ≠ 0 ↔ ∀ i : Fin f, v i ≠ 0 := by
  simp [phiNorm_def, Finset.prod_ne_zero_iff]

/-- Scalar Frobenius trace `∑ i : Fin f, v i` of a vector `v : Fin f → E`. -/
def phiTrace [AddCommMonoid E] (v : Fin f → E) : E := ∑ i : Fin f, v i

theorem phiTrace_def [AddCommMonoid E] (v : Fin f → E) : phiTrace v = ∑ i : Fin f, v i := rfl

/-- `phiTrace` bundled as an additive monoid homomorphism `(Fin f → E) →+ E`. -/
def phiTraceHom (f : ℕ) (E : Type*) [AddCommMonoid E] : (Fin f → E) →+ E :=
  { toFun := phiTrace, map_zero' := by simp [phiTrace_def],
    map_add' := fun _ _ ↦ by simp [phiTrace_def, Finset.sum_add_distrib] }

section Trace
variable [AddCommMonoid E]
theorem phiTraceHom_def : ⇑(phiTraceHom f E) = phiTrace := rfl

@[simp, grind =] theorem phiTraceHom_apply (v : Fin f → E) : phiTraceHom f E v = phiTrace v := rfl

@[simp, grind =] theorem phiTrace_zero : phiTrace (0 : Fin f → E) = 0 := (phiTraceHom f E).map_zero

@[simp, grind =] theorem phiTrace_add (u v : Fin f → E) :
    phiTrace (u + v) = phiTrace u + phiTrace v := (phiTraceHom f E).map_add u v

@[simp, grind =] theorem phiTrace_constVec (a : E) :
    phiTrace (constVec f a) = f • a := by simp [phiTrace_def]

@[simp, grind =] theorem phiTrace_frobShift (v : Fin f → E) :
    phiTrace (frobShift v) = phiTrace v := Equiv.sum_comp (cyclicPerm f) v

@[simp, grind =] theorem phiTrace_frobShift_iterate (k : ℕ) (v : Fin f → E) :
    phiTrace (frobShift^[k] v) = phiTrace v :=
  Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', phiTrace_frobShift, ih]) k

/-- Sum of shifted coordinates equals sum of original coordinates. -/
theorem sum_frobShift_eq_sum (v : Fin f → E) :
    ∑ i : Fin f, frobShift v i = ∑ i : Fin f, v i := phiTrace_frobShift v

/-- The sum of all cyclic shifts of `v` is the constant vector `constVec f (phiTrace v)`. -/
theorem sum_frobShift_iterate_eq_constVec_phiTrace (v : Fin f → E) :
    (∑ k : Fin f, frobShift^[k.1] v) = constVec f (phiTrace v) := by
  ext i; rw [Finset.sum_apply, constVec_apply, phiTrace_def]
  simp_rw [frobShift_iterate_eq_cyclicPerm_pow]; exact Equiv.sum_comp (cyclicPerm f ^ i.1) v
end Trace

theorem phiTrace_constVec_eq_natCast_mul [Semiring E] (a : E) :
    phiTrace (constVec f a) = (f : E) * a := by rw [phiTrace_constVec, nsmul_eq_mul]

@[simp, grind =] theorem phiTrace_neg [AddCommGroup E] (v : Fin f → E) :
    phiTrace (-v) = -phiTrace v := by simp [phiTrace_def]

@[simp, grind =] theorem phiTrace_sub [AddCommGroup E] (u v : Fin f → E) :
    phiTrace (u - v) = phiTrace u - phiTrace v := by simp [phiTrace_def]

section Geom
variable [Monoid E]

/-- Geometric twist vector `(1, μ, μ^2, ..., μ^{f-1}) : Fin f → E`. -/
def geomVec (f : ℕ) (μ : E) : Fin f → E := fun i ↦ μ ^ i.1

theorem geomVec_def (μ : E) : geomVec f μ = fun i ↦ μ ^ i.1 := rfl

@[simp, grind =] theorem geomVec_apply (μ : E) (i : Fin f) : geomVec f μ i = μ ^ i.1 := rfl

theorem geomVec_zero_idx (hf : 0 < f) (μ : E) : geomVec f μ ⟨0, hf⟩ = 1 := by simp

@[simp, grind =] theorem geomVec_one : geomVec f (1 : E) = 1 := by ext i; simp

/-- If `μ ^ f = 1`, then `geomVec f μ` is a `μ`-eigenvector of `frobShift`. -/
theorem frobShift_geomVec_of_pow_eq_one {μ : E} (hμ : μ ^ f = 1) :
    frobShift (geomVec f μ) = constVec f μ * geomVec f μ := by
  ext i; simp only [frobShift_apply, geomVec_apply, Pi.mul_apply, constVec_apply, cyclicNext_val]
  by_cases h : i.1 + 1 < f
  · rw [Nat.mod_eq_of_lt h, pow_succ']
  · have heq : i.1 + 1 = f := by omega
    rw [heq, Nat.mod_self, pow_zero, ← hμ, ← congrArg (μ ^ ·) heq, pow_succ']

/-- Iterated action of `frobShift` on `geomVec f μ` when `μ ^ f = 1`. -/
theorem frobShift_iterate_geomVec_of_pow_eq_one {μ : E} (hμ : μ ^ f = 1) (k : ℕ) :
    frobShift^[k] (geomVec f μ) = constVec f (μ ^ k) * geomVec f μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, frobShift_mul, frobShift_constVec,
      frobShift_geomVec_of_pow_eq_one hμ, ← mul_assoc, ← constVec_mul, pow_succ]
end Geom

theorem geomVec_ne_zero_of_ne_zero [MonoidWithZero E] [NoZeroDivisors E]
    {μ : E} (hμ : μ ≠ 0) (i : Fin f) : geomVec f μ i ≠ 0 := pow_ne_zero i.1 hμ

theorem geomVec_mul [CommMonoid E] (μ₁ μ₂ : E) :
    geomVec f (μ₁ * μ₂) = geomVec f μ₁ * geomVec f μ₂ := by ext i; simp [mul_pow]

end NormTraceGeom

/-! ### 5. Twisted norm lemma (`α * γ = β * frobShift γ`) -/

private lemma filter_lt_succ_eq_insert {f : ℕ} (i : Fin f) :
    Finset.univ.filter (fun j : Fin f ↦ j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin f ↦ j.1 < i.1)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun hj ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim Or.inr (Or.inl ∘ Fin.ext),
    fun h ↦ h.elim (fun r ↦ r ▸ Nat.lt_succ_self _) Nat.lt_succ_of_lt⟩

private lemma insert_filter_lt_eq_univ {f : ℕ} (i : Fin f) (hi : i.1 + 1 = f) :
    insert i (Finset.univ.filter (fun j : Fin f ↦ j.1 < i.1)) = Finset.univ := by
  rw [← filter_lt_succ_eq_insert]; ext j; simp [hi]

private lemma card_filter_lt_fin (f n : ℕ) (hn : n < f) :
    (Finset.univ.filter (fun j : Fin f ↦ j.1 < n)).card = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : n < f := Nat.lt_of_succ_lt hn
    rw [filter_lt_succ_eq_insert (⟨n, hlt⟩ : Fin f), Finset.card_insert_of_notMem (by simp), ih hlt]

section TwistedNormLemma
variable {f : ℕ} {E : Type*} [Field E]

/-- Prefix product `∏_{j < i} (α j / β j)` in the explicit solution to `α * γ = β * frobShift γ`. -/
def partialRatioProd (α β : Fin f → E) (i : Fin f) : E :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin f ↦ j.1 < i.1), (α j / β j)

theorem partialRatioProd_def (α β : Fin f → E) (i : Fin f) :
    partialRatioProd α β i = ∏ j ∈ Finset.univ.filter (fun j : Fin f ↦ j.1 < i.1), (α j / β j) :=
  rfl

@[simp, grind =] theorem partialRatioProd_zero (hf : 0 < f) (α β : Fin f → E) :
    partialRatioProd α β ⟨0, hf⟩ = 1 := by simp [partialRatioProd_def]

/-- Inductive step for `partialRatioProd` at `i + 1 < f`. -/
theorem partialRatioProd_succ (α β : Fin f → E) (i : Fin f) (hi : i.1 + 1 < f) :
    partialRatioProd α β ⟨i.1 + 1, hi⟩ = partialRatioProd α β i * (α i / β i) := by
  rw [partialRatioProd_def, partialRatioProd_def, filter_lt_succ_eq_insert,
    Finset.prod_insert (by simp), mul_comm]

/-- Completing `partialRatioProd` at the last index `i.1 + 1 = f` yields `phiNorm α / phiNorm β`. -/
theorem partialRatioProd_last (α β : Fin f → E) (i : Fin f) (hi : i.1 + 1 = f) :
    partialRatioProd α β i * (α i / β i) = phiNorm α / phiNorm β := by
  have hmem : i ∉ Finset.univ.filter (fun j : Fin f ↦ j.1 < i.1) := by simp
  rw [partialRatioProd_def, mul_comm, ← Finset.prod_insert (f := fun j : Fin f ↦ α j / β j) hmem,
    insert_filter_lt_eq_univ i hi, Finset.prod_div_distrib, phiNorm_def, phiNorm_def]

/-- `partialRatioProd α β i` is nonzero whenever `α` and `β` are nowhere-zero. -/
theorem partialRatioProd_ne_zero {α β : Fin f → E}
    (hα : ∀ i : Fin f, α i ≠ 0) (hβ : ∀ i : Fin f, β i ≠ 0) (i : Fin f) :
    partialRatioProd α β i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero (hα j) (hβ j)

/-- Explicit candidate solution `i ↦ c * partialRatioProd α β i` to `α * γ = β * frobShift γ`. -/
def normSolVec (α β : Fin f → E) (c : E) : Fin f → E := fun i ↦ c * partialRatioProd α β i

theorem normSolVec_def (α β : Fin f → E) (c : E) :
    normSolVec α β c = fun i ↦ c * partialRatioProd α β i := rfl

@[simp, grind =] theorem normSolVec_apply (α β : Fin f → E) (c : E) (i : Fin f) :
    normSolVec α β c i = c * partialRatioProd α β i := rfl

@[simp, grind =] theorem normSolVec_zero_scalar (α β : Fin f → E) :
    normSolVec α β 0 = 0 := by ext i; simp

theorem normSolVec_zero_idx (hf : 0 < f) (α β : Fin f → E) (c : E) :
    normSolVec α β c ⟨0, hf⟩ = c := by simp

theorem normSolVec_eq_zero_iff (hf : 0 < f) (α β : Fin f → E) (c : E) :
    normSolVec α β c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by simpa using congr_fun h ⟨0, hf⟩, fun h ↦ by simp [h]⟩

/-- On constant vectors `constVec f a` and `constVec f b`, `normSolVec` equals
`c • geomVec f (a / b)`. -/
theorem normSolVec_constVec (a b c : E) :
    normSolVec (constVec f a) (constVec f b) c = c • geomVec f (a / b) := by
  ext i
  simp only [normSolVec_apply, partialRatioProd_def, constVec_apply, Finset.prod_const,
    card_filter_lt_fin f i.1 i.isLt, Pi.smul_apply, smul_eq_mul, geomVec_apply]

/-- Every solution to `α * γ = β * frobShift γ` (`0 < f`, nowhere-zero `β`) equals
`normSolVec α β (γ ⟨0, hf⟩)`. -/
theorem eq_normSolVec_of_mul_eq_mul_frobShift (hf : 0 < f) {α β γ : Fin f → E}
    (hβ : ∀ i : Fin f, β i ≠ 0) (h : α * γ = β * frobShift γ) :
    γ = normSolVec α β (γ ⟨0, hf⟩) := by
  have hind : ∀ n (hn : n < f), γ ⟨n, hn⟩ = normSolVec α β (γ ⟨0, hf⟩) ⟨n, hn⟩ := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn; let i : Fin f := ⟨n, Nat.lt_of_succ_lt hn⟩
      have hcoord := congr_fun h i
      simp only [Pi.mul_apply, frobShift_apply, cyclicNext_def,
        show (i.1 + 1) % f = n + 1 from Nat.mod_eq_of_lt hn] at hcoord
      have hnext : γ ⟨n + 1, hn⟩ = γ i * (α i / β i) := by
        have hβi : β i ≠ 0 := hβ i; field_simp [hβi]; rw [mul_comm _ (β i), ← hcoord, mul_comm]
      rw [hnext, ih (Nat.lt_of_succ_lt hn), normSolVec_apply, normSolVec_apply,
        partialRatioProd_succ α β i hn, mul_assoc]
  exact funext fun i ↦ hind i.1 i.isLt

/-- For `c ≠ 0` and nowhere-zero `β`, `normSolVec α β c` solves `α * γ = β * frobShift γ` iff
`phiNorm α = phiNorm β`. -/
theorem mul_normSolVec_eq_mul_frobShift_iff (hf : 0 < f) {α β : Fin f → E}
    (hβ : ∀ i : Fin f, β i ≠ 0) {c : E} (hc : c ≠ 0) :
    α * normSolVec α β c = β * frobShift (normSolVec α β c) ↔ phiNorm α = phiNorm β := by
  have hphiβ : phiNorm β ≠ 0 := phiNorm_ne_zero_iff.mpr hβ
  let last : Fin f := ⟨f - 1, by omega⟩
  have hlast_eq : last.1 + 1 = f := Nat.sub_add_cancel hf
  constructor
  · intro h; have hcoord := congr_fun h last
    simp only [Pi.mul_apply, frobShift_apply, normSolVec_apply, cyclicNext_def,
      hlast_eq, Nat.mod_self, partialRatioProd_zero hf, mul_one] at hcoord
    have hmul : partialRatioProd α β last * α last = β last := mul_left_cancel₀ hc <| by
      rw [show c * (partialRatioProd α β last * α last) =
        α last * (c * partialRatioProd α β last) by ring, hcoord, mul_comm]
    have hprod : partialRatioProd α β last * (α last / β last) = 1 := by
      rw [← mul_div_assoc, hmul, div_self (hβ last)]
    rw [partialRatioProd_last α β last hlast_eq] at hprod
    exact (div_eq_one_iff_eq hphiβ).mp hprod
  · intro hnorm; ext i; simp only [Pi.mul_apply, frobShift_apply, normSolVec_apply]
    by_cases hi : i.1 + 1 < f
    · rw [show cyclicNext i = ⟨i.1 + 1, hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi),
        partialRatioProd_succ α β i hi]
      have hβi : β i ≠ 0 := hβ i; field_simp [hβi]
    · have heq : i.1 + 1 = f := by omega
      rw [show cyclicNext i = ⟨0, hf⟩ from Fin.ext (by simp [heq]),
        partialRatioProd_zero hf, mul_one]
      have hprod := partialRatioProd_last α β i heq
      rw [hnorm, div_self hphiβ, ← mul_div_assoc, div_eq_one_iff_eq (hβ i)] at hprod
      rw [show α i * (c * partialRatioProd α β i) = c * (partialRatioProd α β i * α i) by ring,
        hprod, mul_comm]

/-- A nonzero solution to `α * γ = β * frobShift γ` (`0 < f`, nowhere-zero `β`) exists iff
`phiNorm α = phiNorm β`. -/
theorem exists_twisted_frobShift_solution_iff (hf : 0 < f) {α β : Fin f → E}
    (hβ : ∀ i : Fin f, β i ≠ 0) :
    (∃ γ : Fin f → E, γ ≠ 0 ∧ α * γ = β * frobShift γ) ↔ phiNorm α = phiNorm β := by
  constructor
  · rintro ⟨γ, hγ, heq⟩
    have hsol := eq_normSolVec_of_mul_eq_mul_frobShift hf hβ heq
    have hc : γ ⟨0, hf⟩ ≠ 0 := fun h0 ↦ hγ (by rw [hsol, h0, normSolVec_zero_scalar])
    rw [hsol] at heq; exact (mul_normSolVec_eq_mul_frobShift_iff hf hβ hc).mp heq
  · exact fun hnorm ↦ ⟨normSolVec α β 1,
      fun h0 ↦ one_ne_zero ((normSolVec_eq_zero_iff hf α β 1).mp h0),
      (mul_normSolVec_eq_mul_frobShift_iff hf hβ one_ne_zero).mpr hnorm⟩

/-- Every coordinate of a nonzero solution `γ` to `α * γ = β * frobShift γ` (nowhere-zero `β`)
is automatically nonzero (and `α` is automatically nowhere-zero as well). -/
theorem coord_ne_zero_of_mul_eq_mul_frobShift {α β γ : Fin f → E}
    (hβ : ∀ i : Fin f, β i ≠ 0) (h : α * γ = β * frobShift γ) (hγ : γ ≠ 0) :
    ∀ i : Fin f, γ i ≠ 0 := by
  obtain ⟨i₀, _⟩ : ∃ i₀ : Fin f, γ i₀ ≠ 0 := Function.ne_iff.mp hγ
  have hf : 0 < f := i₀.pos
  have hnorm := (exists_twisted_frobShift_solution_iff hf hβ).mp ⟨γ, hγ, h⟩
  have hα : ∀ i : Fin f, α i ≠ 0 := phiNorm_ne_zero_iff.mp (hnorm ▸ phiNorm_ne_zero_iff.mpr hβ)
  have hsol := eq_normSolVec_of_mul_eq_mul_frobShift hf hβ h
  have hc : γ ⟨0, hf⟩ ≠ 0 := fun h0 ↦ hγ (by rw [hsol, h0, normSolVec_zero_scalar])
  intro i; rw [hsol, normSolVec_apply]; exact mul_ne_zero hc (partialRatioProd_ne_zero hα hβ i)

/-- Under `phiNorm α = phiNorm β` (`0 < f`, nowhere-zero `β`), the solutions to
`α * γ = β * frobShift γ` are precisely `normSolVec α β c` for `c : E`. -/
theorem mul_eq_mul_frobShift_iff_exists_normSolVec (hf : 0 < f) {α β γ : Fin f → E}
    (hβ : ∀ i : Fin f, β i ≠ 0) (hnorm : phiNorm α = phiNorm β) :
    α * γ = β * frobShift γ ↔ ∃ c : E, γ = normSolVec α β c := by
  refine ⟨fun h ↦ ⟨γ ⟨0, hf⟩, eq_normSolVec_of_mul_eq_mul_frobShift hf hβ h⟩, ?_⟩
  rintro ⟨c, rfl⟩; by_cases hc : c = 0
  · simp [hc]
  · exact (mul_normSolVec_eq_mul_frobShift_iff hf hβ hc).mpr hnorm

/-- Full solvability and parameterization theorem for `α * γ = β * frobShift γ` over a field `E`
(`0 < f`, nowhere-zero `β`). -/
theorem norm_lemma_solvability (hf : 0 < f) {α β : Fin f → E} (hβ : ∀ i : Fin f, β i ≠ 0) :
    ((∃ γ : Fin f → E, γ ≠ 0 ∧ α * γ = β * frobShift γ) ↔ phiNorm α = phiNorm β) ∧
      (phiNorm α = phiNorm β →
        ∀ γ : Fin f → E, α * γ = β * frobShift γ ↔ ∃ c : E, γ = normSolVec α β c) :=
  ⟨exists_twisted_frobShift_solution_iff hf hβ,
    fun hnorm _ ↦ mul_eq_mul_frobShift_iff_exists_normSolVec hf hβ hnorm⟩

/-- Constant-vector specialization of `exists_twisted_frobShift_solution_iff`. -/
theorem exists_ne_zero_constVec_mul_eq_constVec_mul_frobShift_iff (hf : 0 < f) {a b : E}
    (hb : b ≠ 0) :
    (∃ γ : Fin f → E, γ ≠ 0 ∧ constVec f a * γ = constVec f b * frobShift γ) ↔ a ^ f = b ^ f := by
  simpa [phiNorm_constVec] using
    exists_twisted_frobShift_solution_iff hf (α := constVec f a) (β := constVec f b) (fun _ ↦ hb)

/-- Constant-vector specialization: when `a ^ f ≠ b ^ f` (`b ≠ 0`, `0 < f`), only `γ = 0` solves
`constVec f a * γ = constVec f b * frobShift γ`. -/
theorem eq_zero_of_constVec_mul_eq_constVec_mul_frobShift (hf : 0 < f) {a b : E}
    (hb : b ≠ 0) (hne : a ^ f ≠ b ^ f) {γ : Fin f → E}
    (h : constVec f a * γ = constVec f b * frobShift γ) : γ = 0 :=
  by_contra fun hγ ↦ hne <|
    (exists_ne_zero_constVec_mul_eq_constVec_mul_frobShift_iff hf hb).mp ⟨γ, hγ, h⟩

/-- Constant-vector specialization: when `a ^ f = b ^ f` (`b ≠ 0`, `0 < f`), solutions to
`constVec f a * γ = constVec f b * frobShift γ` are precisely `c • geomVec f (a / b)`. -/
theorem constVec_mul_eq_constVec_mul_frobShift_iff (hf : 0 < f) {a b : E}
    (hb : b ≠ 0) (hpow : a ^ f = b ^ f) (γ : Fin f → E) :
    constVec f a * γ = constVec f b * frobShift γ ↔ ∃ c : E, γ = c • geomVec f (a / b) := by
  simpa [normSolVec_constVec] using
    mul_eq_mul_frobShift_iff_exists_normSolVec hf (α := constVec f a) (β := constVec f b)
      (γ := γ) (fun _ ↦ hb) (by simpa [phiNorm_constVec] using hpow)

end TwistedNormLemma

/-! ### 6. Additive and inhomogeneous Frobenius difference lemmas -/

section AdditiveAndInhomogeneous
variable {f : ℕ} {E : Type*}

/-- Additive Hilbert 90 for the cyclic shift: for `0 < f` over any `AddCommGroup E`,
`θ - frobShift θ = γ` is solvable if and only if `phiTrace γ = 0`. -/
theorem exists_sub_frobShift_eq_iff_phiTrace_eq_zero [AddCommGroup E] (hf : 0 < f)
    (γ : Fin f → E) : (∃ θ : Fin f → E, θ - frobShift θ = γ) ↔ phiTrace γ = 0 := by
  refine ⟨fun ⟨θ, h⟩ ↦ by rw [← h, phiTrace_sub, phiTrace_frobShift, sub_self], fun htr ↦ ?_⟩
  let S (k : ℕ) : Finset (Fin f) := Finset.univ.filter fun j : Fin f ↦ j.1 < k
  refine ⟨fun i ↦ -∑ j ∈ S i.1, γ j, funext fun i ↦ ?_⟩
  simp only [Pi.sub_apply, frobShift_apply]
  by_cases hi : i.1 + 1 < f
  · rw [show cyclicNext i = ⟨i.1 + 1, hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]
    change -(∑ j ∈ S i.1, γ j) - -(∑ j ∈ S (i.1 + 1), γ j) = γ i
    rw [show S (i.1 + 1) = insert i (S i.1) from filter_lt_succ_eq_insert i,
      Finset.sum_insert (by simp [S]), sub_neg_eq_add, add_comm (γ i), neg_add_cancel_left]
  · have heq : i.1 + 1 = f := by omega
    rw [show cyclicNext i = ⟨0, hf⟩ from Fin.ext (by simp [heq])]
    have hsum : γ i + ∑ j ∈ S i.1, γ j = 0 := by
      rw [← Finset.sum_insert (by simp [S]), insert_filter_lt_eq_univ i heq]; exact htr
    change -(∑ j ∈ S i.1, γ j) - -(∑ j ∈ S 0, γ j) = γ i
    rw [show S 0 = ∅ by ext j; simp [S], Finset.sum_empty, neg_zero, sub_zero]
    exact (eq_neg_of_add_eq_zero_left hsum).symm

/-- Sign-reversed additive Hilbert 90: for `0 < f` over any `AddCommGroup E`,
`frobShift θ - θ = γ` is solvable if and only if `phiTrace γ = 0`. -/
theorem exists_frobShift_sub_eq_iff_phiTrace_eq_zero [AddCommGroup E] (hf : 0 < f)
    (γ : Fin f → E) : (∃ θ : Fin f → E, frobShift θ - θ = γ) ↔ phiTrace γ = 0 := by
  refine ⟨fun ⟨θ, h⟩ ↦ by rw [← h, phiTrace_sub, phiTrace_frobShift, sub_self], fun htr ↦ ?_⟩
  rcases (exists_sub_frobShift_eq_iff_phiTrace_eq_zero hf (-γ)).mpr
    (by rw [phiTrace_neg, htr, neg_zero]) with ⟨θ, hθ⟩
  exact ⟨θ, by rw [← neg_sub, hθ, neg_neg]⟩

/-- Inhomogeneous geometric Frobenius difference equation over an arbitrary field `E`:
when `0 < f`, `α₂ ≠ 0`, and `α₁ ^ f = α₂ ^ f` (forcing `α₁ ≠ 0`), the equation
`constVec f α₂ * frobShift c - constVec f α₁ * c = d • geomVec f (α₁ / α₂)` has a solution iff
`(f : E) * d = 0`. -/
theorem inhomogeneous_frobShift_geomVec_iff [Field E] (hf : 0 < f)
    {α₁ α₂ : E} (hα₂ : α₂ ≠ 0) (hpow : α₁ ^ f = α₂ ^ f) (d : E) :
    (∃ c : Fin f → E,
        constVec f α₂ * frobShift c - constVec f α₁ * c = d • geomVec f (α₁ / α₂)) ↔
      (f : E) * d = 0 := by
  have hα₁ : α₁ ≠ 0 := fun h0 ↦
    pow_ne_zero f hα₂ (by rw [h0, zero_pow hf.ne'] at hpow; exact hpow.symm)
  let μ : E := α₁ / α₂
  have hμ : μ ≠ 0 := div_ne_zero hα₁ hα₂
  have hμ_pow : μ ^ f = 1 := by simp only [μ, div_pow, hpow, div_self (pow_ne_zero f hα₂)]
  let g : Fin f → E := geomVec f μ
  have hg_shift : ∀ i : Fin f, g (cyclicNext i) = μ * g i := fun i ↦
    congr_fun (frobShift_geomVec_of_pow_eq_one hμ_pow) i
  have hαμ : α₂ * μ = α₁ := mul_div_cancel₀ α₁ hα₂
  have hstep : (∃ c : Fin f → E, constVec f α₂ * frobShift c - constVec f α₁ * c = d • g) ↔
      ∃ θ : Fin f → E, frobShift θ - θ = constVec f (d / α₁) := by
    constructor
    · rintro ⟨c, hc⟩; refine ⟨fun i ↦ c i / g i, funext fun i ↦ ?_⟩
      have hi := congr_fun hc i
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constVec_apply,
        frobShift_apply] at hi ⊢
      have hgi : g i ≠ 0 := geomVec_ne_zero_of_ne_zero hμ i
      rw [hg_shift i]; field_simp [hgi, hμ, hα₁]
      rw [show (c (cyclicNext i) - μ * c i) * α₁ =
        μ * (α₂ * c (cyclicNext i) - α₁ * c i) by rw [← hαμ]; ring, hi]; ring
    · rintro ⟨θ, hθ⟩; refine ⟨fun i ↦ θ i * g i, funext fun i ↦ ?_⟩
      have hi := congr_fun hθ i
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constVec_apply,
        frobShift_apply] at hi ⊢
      rw [hg_shift i, show α₂ * (θ (cyclicNext i) * (μ * g i)) - α₁ * (θ i * g i) =
        α₁ * g i * (θ (cyclicNext i) - θ i) by rw [← hαμ]; ring, hi]
      field_simp [hα₁]
  rw [hstep, exists_frobShift_sub_eq_iff_phiTrace_eq_zero hf, phiTrace_constVec_eq_natCast_mul,
    ← mul_div_assoc, div_eq_zero_iff]; simp [hα₁]

/-- When `(f : E) ≠ 0`, the inhomogeneous geometric Frobenius equation is solvable iff `d = 0`. -/
theorem inhomogeneous_frobShift_geomVec_iff_eq_zero [Field E] (hf : 0 < f)
    (hfE : (f : E) ≠ 0) {α₁ α₂ : E} (hα₂ : α₂ ≠ 0) (hpow : α₁ ^ f = α₂ ^ f) (d : E) :
    (∃ c : Fin f → E,
        constVec f α₂ * frobShift c - constVec f α₁ * c = d • geomVec f (α₁ / α₂)) ↔
      d = 0 := by
  rw [inhomogeneous_frobShift_geomVec_iff hf hα₂ hpow, mul_eq_zero]; simp [hfE]

/-- Dichotomy for twisted Frobenius eigenvectors over a field: if `v * x = u * frobShift x` with
nowhere-zero `u`, then either `x = 0` or every coordinate of `x` is nonzero. -/
theorem frobShift_mul_eq_zero_or_all_ne_zero [Field E] {u v x : Fin f → E}
    (hu : ∀ i : Fin f, u i ≠ 0) (h : v * x = u * frobShift x) :
    x = 0 ∨ ∀ i : Fin f, x i ≠ 0 :=
  em (x = 0) |>.imp_right (coord_ne_zero_of_mul_eq_mul_frobShift hu h)

/-- If a predicate `P` on `Fin f → E` (over a field `E`) is closed under `0`, `+`, left
multiplication by `Fin f → E`, and `a ↦ u * frobShift a` for nowhere-zero `u`, then containing a
nonzero vector forces `P 1`. -/
theorem one_of_frobShift_mul [Field E] {P : (Fin f → E) → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ c a, P a → P (c * a))
    {u : Fin f → E} (hu : ∀ i : Fin f, u i ≠ 0) (hfrob : ∀ a, P a → P (u * frobShift a))
    {x : Fin f → E} (hx : P x) (hne : x ≠ 0) : P 1 := by
  have hbasis : ∀ {y : Fin f → E} {j : Fin f}, P y → y j ≠ 0 → P (basisIdemp j) := by
    intro y j hy hyj
    exact (show (fun i ↦ if i = j then (y j)⁻¹ else 0) * y = basisIdemp j by
      ext i; by_cases hij : i = j <;> simp [hij, hyj]) ▸ hsmul _ y hy
  obtain ⟨i₀, hxi₀⟩ : ∃ i₀ : Fin f, x i₀ ≠ 0 := Function.ne_iff.mp hne
  have hstep : ∀ (k : ℕ) (j : Fin f), P (basisIdemp (cyclicNext^[k] j)) → P (basisIdemp j) := by
    intro k; induction k with
    | zero => exact fun _ hj ↦ hj
    | succ k ih =>
      intro j hj; rw [Function.iterate_succ_apply] at hj
      exact hbasis (hfrob _ (ih (cyclicNext j) hj))
        (by simpa [frobShift_apply, basisIdemp_apply] using hu j)
  have hall : ∀ j : Fin f, P (basisIdemp j) := fun j ↦ by
    let k : ℕ := if j.1 ≤ i₀.1 then i₀.1 - j.1 else i₀.1 + f - j.1
    have hreach : cyclicNext^[k] j = i₀ := by
      apply Fin.ext; rw [cyclicNext_iterate_val]; dsimp only [k]; split_ifs with hle
      · rw [show j.1 + (i₀.1 - j.1) = i₀.1 by omega, Nat.mod_eq_of_lt i₀.isLt]
      · rw [show j.1 + (i₀.1 + f - j.1) = i₀.1 + f by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
    exact hstep k j (hreach.symm ▸ hbasis hx hxi₀)
  have hsum : ∀ s : Finset (Fin f), P (∑ j ∈ s, (basisIdemp j : Fin f → E)) := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact hadd _ _ (hall a) ih
  exact (show (1 : Fin f → E) = ∑ j ∈ (Finset.univ : Finset (Fin f)), (basisIdemp j : Fin f → E) by
    rw [← subsetIdemp_eq_sum_basisIdemp, subsetIdemp_univ]) ▸ hsum Finset.univ

end AdditiveAndInhomogeneous

/-! ### 7. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- On the 3-cycle `cyclicPerm 3` acting on `Fin 3 → ℚ`, `permActFinset π {0} = {2}` matches
`permActVec π (subsetIdemp {0})`, while forward image `{0}.image π = {1}` fails equivariance. -/
theorem witness_permActFinset_ne_image_fin3 :
    let π : Equiv.Perm (Fin 3) := cyclicPerm 3; let J : Finset (Fin 3) := {0}
    permActVec π (subsetIdemp J : Fin 3 → ℚ) = subsetIdemp (permActFinset π J) ∧
      permActVec π (subsetIdemp J : Fin 3 → ℚ) ≠ subsetIdemp (J.image π) := by
  refine ⟨permActVec_subsetIdemp (cyclicPerm 3) {0}, fun h ↦ ?_⟩
  have h2 := congr_fun h (2 : Fin 3)
  norm_num [permActVec_apply, subsetIdemp_apply, cyclicPerm_apply, cyclicNext_def] at h2

/-- Positive non-vacuity witness for `exists_twisted_frobShift_solution_iff` on `Fin 2 → ℚ`. -/
theorem witness_norm_lemma_solvable_fin2 :
    let α : Fin 2 → ℚ := fun i ↦ if i.1 = 0 then 2 else (2 : ℚ)⁻¹
    ∃ γ : Fin 2 → ℚ, γ ≠ 0 ∧ α * γ = constVec 2 (1 : ℚ) * frobShift γ := by
  intro α; refine (exists_twisted_frobShift_solution_iff (by decide : 0 < 2) (α := α)
    (β := constVec 2 1) (fun _ ↦ one_ne_zero)).mpr (by simp [α, phiNorm_def, Fin.prod_univ_two])

/-- Negative sharpness witness for `exists_twisted_frobShift_solution_iff` on `Fin 2 → ℚ`. -/
theorem witness_norm_lemma_unsolvable_fin2 :
    ¬ ∃ γ : Fin 2 → ℚ, γ ≠ 0 ∧ constVec 2 (2 : ℚ) * γ = constVec 2 (1 : ℚ) * frobShift γ := by
  rw [exists_ne_zero_constVec_mul_eq_constVec_mul_frobShift_iff (by decide : 0 < 2) one_ne_zero]
  norm_num

/-- Positive witness for `exists_sub_frobShift_eq_iff_phiTrace_eq_zero` on `Fin 2 → ℚ`. -/
theorem witness_sub_frobShift_solvable_fin2 :
    let γ : Fin 2 → ℚ := fun i ↦ if i.1 = 0 then 1 else -1
    ∃ θ : Fin 2 → ℚ, θ - frobShift θ = γ := by
  intro γ; exact (exists_sub_frobShift_eq_iff_phiTrace_eq_zero (by decide : 0 < 2) γ).mpr
    (by simp [γ, phiTrace_def, Fin.sum_univ_two])

/-- Negative witness for `exists_sub_frobShift_eq_iff_phiTrace_eq_zero` on `Fin 2 → ℚ`. -/
theorem witness_sub_frobShift_unsolvable_fin2 :
    ¬ ∃ θ : Fin 2 → ℚ, θ - frobShift θ = constVec 2 (1 : ℚ) := by
  rw [exists_sub_frobShift_eq_iff_phiTrace_eq_zero (by decide : 0 < 2)]
  norm_num [phiTrace_def, Fin.sum_univ_two]

/-- Over `ℚ`, the inhomogeneous equation with `d = 1` has no solution since `(2 : ℚ) * 1 ≠ 0`. -/
theorem witness_inhomogeneous_geomVec_unsolvable_rat :
    ¬ ∃ c : Fin 2 → ℚ, constVec 2 (-1 : ℚ) * frobShift c - constVec 2 (1 : ℚ) * c =
      (1 : ℚ) • geomVec 2 ((1 : ℚ) / (-1 : ℚ)) := by
  rw [inhomogeneous_frobShift_geomVec_iff (by decide : 0 < 2) (by norm_num : (-1 : ℚ) ≠ 0)
    (by norm_num : (1 : ℚ) ^ 2 = (-1 : ℚ) ^ 2)]; norm_num

/-- Over `ZMod 2`, the inhomogeneous equation with `d = 1` is solvable because `(2 : ZMod 2) = 0`,
witnessing sharpness of the arbitrary-characteristic condition `(f : E) * d = 0`. -/
theorem witness_inhomogeneous_geomVec_solvable_zmod2 :
    ∃ c : Fin 2 → ZMod 2, constVec 2 (1 : ZMod 2) * frobShift c - constVec 2 (1 : ZMod 2) * c =
      (1 : ZMod 2) • geomVec 2 ((1 : ZMod 2) / (1 : ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [inhomogeneous_frobShift_geomVec_iff (by decide : 0 < 2) one_ne_zero rfl, mul_one]
  exact ZMod.natCast_self 2
end Witnesses

end PadicHodge
