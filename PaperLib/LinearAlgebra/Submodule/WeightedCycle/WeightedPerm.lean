module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.GroupTheory.Perm.Cycle.Coeff

import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.WeightedCycle.Family.SignedPerm

/-!
# Weighted Permutations of Bases, Monodromy Cocycle, and Characteristic-Two Dimension Jump

For a permutation `π : Equiv.Perm α` and weights `s : α → M` in a commutative monoid, the
prefix cycle coefficients `π.cycleCoeff s x r` satisfy the multiplicative cocycle law
`π.cycleCoeff s x (p + q) = π.cycleCoeff s x p * π.cycleCoeff s ((π ^ p) x) q`, and iterating
across full periods raises the monodromy `π.monodromy s x` to powers. When `α` is finite,
monodromy is constant on `π`-cycles and descends to
`PaperLib.Equiv.Perm.quotientMonodromy π s` on `Quotient (Equiv.Perm.SameCycle.setoid π)`.

Given a basis `b : Module.Basis ι A V` and an endomorphism `f : V →ₗ[A] V` with
`f (b i) = s i • b (π i)`, fixed-vector coordinates satisfy
`b.repr v.val ((π ^ r) x) = π.cycleCoeff s x r * b.repr v.val x` over any commutative semiring
without finiteness assumptions on `ι`, and `(π.monodromy s x - 1) * b.repr v.val x = 0` at
periodic points over any commutative ring. When `ι` is finite, `f.fixedSubmodule` identifies
linearly with `∀ j, Submodule.torsionBy A A (π.monodromy s (rep j) - 1)` along any cycle
transversal `rep` (and canonically over `Quotient (Equiv.Perm.SameCycle.setoid π)`). For integral
signs `ε : ι → ℤˣ`, positive cycles contribute free coordinates in `A` while negative cycles
contribute `Submodule.torsionBy A A 2`.

Over a field `K`, unit-monodromy cycles index an explicit orbit-sum basis
`PaperLib.Module.Basis.fixedBasisWeightedPerm` of `f.fixedSubmodule`. For signed basis
permutations, `Module.finrank K f.fixedSubmodule` counts positive cycles when `(2 : K) ≠ 0`,
whereas in characteristic two it jumps to the total cycle count `Nat.card J`. On `Fin 3`, the
signed swap of `0` and `1` with `ε 0 = -1`, `ε 1 = 1`, `ε 2 = 1` has fixed-subspace dimension `1`
over `ℚ` and `2` over `ZMod 2`.

## Main declarations

* `PaperLib.Equiv.Perm.cycleCoeff_add`, `PaperLib.Equiv.Perm.cycleCoeff_mul_minimalPeriod`:
  cocycle additivity and multi-period power law for `Equiv.Perm.cycleCoeff` and
  `Equiv.Perm.monodromy`.
* `PaperLib.Equiv.Perm.map_monodromy`, `PaperLib.Equiv.Perm.SameCycle.monodromy_eq`,
  `PaperLib.Equiv.Perm.quotientMonodromy`: monoid-homomorphism compatibility, cycle-invariance,
  and quotient monodromy.
* `PaperLib.Module.Basis.repr_pow_eq_cycleCoeff_mul`,
  `PaperLib.Module.Basis.monodromy_sub_one_mul_repr_eq_zero_of_mem_periodicPts`,
  `PaperLib.Module.Basis.monodromy_sub_one_mul_repr_eq_zero`: coordinate propagation and monodromy
  torsion.
* `PaperLib.Module.Basis.fixedEquivPiTorsionOfPerm`,
  `PaperLib.Module.Basis.fixedEquivQuotientTorsionOfPerm`,
  `PaperLib.Module.Basis.fixedEquivSignedPerm`: transversal, quotient, and signed-permutation
  fixed-vector classifications over commutative rings.
* `PaperLib.Module.Basis.fixedBasisWeightedPerm`,
  `PaperLib.Module.Basis.finrank_fixedSubmodule_weightedPerm`,
  `PaperLib.Module.Basis.finrank_fixedSubmodule_signedPerm_of_two_ne_zero`,
  `PaperLib.Module.Basis.finrank_fixedSubmodule_signedPerm_of_char_two`,
  `PaperLib.Module.Basis.finrank_fixedSubmodule_signedPerm_eq_add_of_char_two`: field basis and
  characteristic-two dimension dichotomy.
* `PaperLib.Equiv.Perm.weightedPermLinearMap`, `PaperLib.Equiv.Perm.signedJumpLinearMap`,
  `PaperLib.Equiv.Perm.finrank_fixedSubmodule_signedJumpLinearMap_rat`,
  `PaperLib.Equiv.Perm.finrank_fixedSubmodule_signedJumpLinearMap_zmod_two`,
  `PaperLib.Equiv.Perm.exists_signedPerm_finrank_jump_char_two`: characteristic-two jump witness on
  `Fin 3`.

## References

* [J. Oxley, *Matroid Theory*][oxley2011] (2011), Oxford University Press,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer,
  doi:10.1007/978-1-4613-0041-0.
* [T. Zaslavsky, *Biased graphs. I. Bias, balance, and gains*][zaslavsky1989] (1989),
  Journal of Combinatorial Theory, Series B, doi:10.1016/0095-8956(89)90063-4.
-/

public section

open Function

/-! ### Cocycle additivity and cycle-invariance of permutation monodromy -/

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section CommMonoid

variable {α M : Type*} [CommMonoid M] (π : Perm α) (s : α → M)

/-- At length `1`, the cycle coefficient at `x` is the weight `s x`. -/
@[simp, grind =]
theorem cycleCoeff_one_right (x : α) : π.cycleCoeff s x 1 = s x := by
  rw [← zero_add 1, cycleCoeff_succ, cycleCoeff_zero, one_mul, pow_zero, one_apply]

/-- Multiplicative cocycle law for permutation cycle coefficients: advancing by `p + q` steps
factors into the first `p` steps from `x` times the next `q` steps from `(π ^ p) x`. -/
theorem cycleCoeff_add (x : α) (p q : ℕ) :
    π.cycleCoeff s x (p + q) = π.cycleCoeff s x p * π.cycleCoeff s ((π ^ p) x) q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← add_assoc, cycleCoeff_succ, ih, cycleCoeff_succ, mul_assoc, add_comm p q, pow_add,
      Perm.mul_apply]

/-- Front-step recurrence for cycle coefficients: `c_{r + 1}(x) = s(x) * c_r(π x)`. -/
theorem cycleCoeff_succ' (x : α) (r : ℕ) :
    π.cycleCoeff s x (r + 1) = s x * π.cycleCoeff s (π x) r := by
  rw [add_comm, cycleCoeff_add, cycleCoeff_one_right, pow_one]

/-- Cycle coefficients distribute over pointwise multiplication of weight functions. -/
theorem cycleCoeff_mul (t : α → M) (x : α) (r : ℕ) :
    π.cycleCoeff (s * t) x r = π.cycleCoeff s x r * π.cycleCoeff t x r := by
  simp [cycleCoeff_def, Finset.prod_mul_distrib]

/-- Under the identity permutation, the `r`-th cycle coefficient at `x` is `s x ^ r`. -/
@[simp]
theorem cycleCoeff_one_perm (x : α) (r : ℕ) : (1 : Perm α).cycleCoeff s x r = s x ^ r := by
  simp [cycleCoeff_def]

/-- Shifting the step count by one minimal period multiplies the cycle coefficient by the
monodromy at `x`. -/
theorem cycleCoeff_add_minimalPeriod (x : α) (r : ℕ) :
    π.cycleCoeff s x (minimalPeriod π x + r) = π.monodromy s x * π.cycleCoeff s x r := by
  have hfix : (π ^ minimalPeriod π x) x = x := by rw [coe_pow]; exact iterate_minimalPeriod
  rw [cycleCoeff_add, monodromy_def, hfix]

/-- Traversing `q` complete minimal periods from `x` yields `π.monodromy s x ^ q`. -/
theorem cycleCoeff_mul_minimalPeriod (x : α) (q : ℕ) :
    π.cycleCoeff s x (minimalPeriod π x * q) = π.monodromy s x ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, add_comm, cycleCoeff_add_minimalPeriod, ih, pow_succ']

/-- At a fixed point of `π`, the monodromy equals the weight at that point. -/
theorem monodromy_of_isFixedPt {x : α} (hx : IsFixedPt π x) : π.monodromy s x = s x := by
  have hper : IsPeriodicPt π 1 x := hx
  rw [monodromy_def, Nat.dvd_one.mp hper.minimalPeriod_dvd, cycleCoeff_one_right]

/-- Under the identity permutation, the monodromy at `x` is `s x`. -/
@[simp]
theorem monodromy_one_perm (x : α) : (1 : Perm α).monodromy s x = s x :=
  monodromy_of_isFixedPt (1 : Perm α) s rfl

/-- Monoid homomorphisms commute with permutation monodromy. -/
theorem map_monodromy {N F : Type*} [CommMonoid N] [FunLike F M N] [MonoidHomClass F M N] (φ : F)
    (x : α) : φ (π.monodromy s x) = π.monodromy (φ ∘ s) x := by
  rw [monodromy_def, map_cycleCoeff, monodromy_def]

section Finite

variable [Finite α]

/-- On a finite type, points in the same cycle of `π` have equal monodromy. -/
theorem SameCycle.monodromy_eq {π : Perm α} {x y : α} (h : π.SameCycle x y) (s : α → M) :
    π.monodromy s x = π.monodromy s y := by
  classical
  cases nonempty_fintype α
  rw [π.monodromy_eq_prod s x, π.monodromy_eq_prod s y]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h.symm.trans, h.trans⟩

/-- Cycle-quotient monodromy of a weighted permutation on a finite type, descending
`Equiv.Perm.monodromy` along `PaperLib.Equiv.Perm.SameCycle.monodromy_eq`. -/
noncomputable def quotientMonodromy : Quotient (SameCycle.setoid π) → M :=
  Quotient.lift (π.monodromy s) fun _ _ (h : π.SameCycle _ _) ↦ SameCycle.monodromy_eq h s

/-- Explicit definition of `PaperLib.Equiv.Perm.quotientMonodromy` via `Quotient.lift`. -/
theorem quotientMonodromy_def :
    quotientMonodromy π s =
      Quotient.lift (π.monodromy s) fun _ _ (h : π.SameCycle _ _) ↦
        SameCycle.monodromy_eq h s := by rfl

/-- Evaluating `PaperLib.Equiv.Perm.quotientMonodromy` on the cycle class `⟦x⟧` returns
`π.monodromy s x`. -/
@[simp, grind =]
theorem quotientMonodromy_mk (x : α) : quotientMonodromy π s ⟦x⟧ = π.monodromy s x := by rfl

/-- Evaluating `π.monodromy s` at `O.out` recovers
`PaperLib.Equiv.Perm.quotientMonodromy π s O`. -/
theorem monodromy_out (O : Quotient (SameCycle.setoid π)) :
    π.monodromy s O.out = quotientMonodromy π s O := by
  rw [← quotientMonodromy_mk, Quotient.out_eq]

/-- With unit weights `1`, every cycle in the quotient has monodromy `1`. -/
@[simp, grind =]
theorem quotientMonodromy_one (O : Quotient (SameCycle.setoid π)) :
    quotientMonodromy π (1 : α → M) O = 1 := by
  induction O using Quotient.ind; simp

/-- Monoid homomorphisms commute with `PaperLib.Equiv.Perm.quotientMonodromy`. -/
theorem map_quotientMonodromy {N F : Type*} [CommMonoid N] [FunLike F M N] [MonoidHomClass F M N]
    (φ : F) (O : Quotient (SameCycle.setoid π)) :
    φ (quotientMonodromy π s O) = quotientMonodromy π (φ ∘ s) O := by
  induction O using Quotient.ind; simp [map_monodromy]

end Finite

end CommMonoid

end PaperLib.Equiv.Perm

/-! ### Representative-free coordinates and weighted basis permutations -/

namespace PaperLib.Module.Basis

section CommSemiring

variable {ι A V : Type*} [CommSemiring A] [AddCommMonoid V] [Module A V]

/-- **Transversal-free coordinate propagation for weighted basis permutations.** Over any
commutative semiring `A` and potentially infinite index type `ι`, if `f (b i) = s i • b (π i)`
on a basis `b` and `v ∈ f.fixedSubmodule`, then `b.repr v.val ((π ^ r) x)` equals
`π.cycleCoeff s x r * b.repr v.val x`. -/
theorem repr_pow_eq_cycleCoeff_mul (b : _root_.Module.Basis ι A V) (π : _root_.Equiv.Perm ι)
    (s : ι → A) (f : V →ₗ[A] V) (h : ∀ i, f (b i) = s i • b (π i)) (v : f.fixedSubmodule)
    (x : ι) (r : ℕ) :
    b.repr v.val ((π ^ r) x) = π.cycleCoeff s x r * b.repr v.val x := by
  classical
  have hv : (f ^ r) v.val = v.val := LinearMap.pow_apply_of_mem_fixedSubmodule f v.property r
  conv_lhs => rw [← hv, ← b.linearCombination_repr v.val, Finsupp.linearCombination_apply]
  rw [map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
  simp only [map_smul, Module.End.pow_apply_of_apply_eq_smul f π s b h, b.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, (π ^ r).injective.eq_iff]
  rw [Finsupp.sum, Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro i _ hix; exact ite_eq_right hix
  · intro hxnot; simp [Finsupp.notMem_support_iff.mp hxnot]

end CommSemiring

section PeriodicCommRing

variable {ι A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

/-- At any `k`-periodic basis index `x` of `π`, the coordinate `b.repr v.val x` of a fixed vector
`v ∈ f.fixedSubmodule` is annihilated by `π.cycleCoeff s x k - 1`. -/
theorem cycleCoeff_sub_one_mul_repr_eq_zero_of_isPeriodicPt (b : _root_.Module.Basis ι A V)
    (π : _root_.Equiv.Perm ι) (s : ι → A) (f : V →ₗ[A] V) (h : ∀ i, f (b i) = s i • b (π i))
    (v : f.fixedSubmodule) {x : ι} {k : ℕ} (hk : IsPeriodicPt π k x) :
    (π.cycleCoeff s x k - 1) * b.repr v.val x = 0 := by
  have hpow : (π ^ k) x = x := by rw [_root_.Equiv.Perm.coe_pow]; exact hk
  have hrepr := repr_pow_eq_cycleCoeff_mul b π s f h v x k
  rw [hpow] at hrepr
  rw [sub_mul, one_mul, ← hrepr, sub_self]

/-- At any periodic basis index `x ∈ Function.periodicPts π`, the coordinate `b.repr v.val x` of
a fixed vector `v ∈ f.fixedSubmodule` is annihilated by `π.monodromy s x - 1`. -/
theorem monodromy_sub_one_mul_repr_eq_zero_of_mem_periodicPts (b : _root_.Module.Basis ι A V)
    (π : _root_.Equiv.Perm ι) (s : ι → A) (f : V →ₗ[A] V) (h : ∀ i, f (b i) = s i • b (π i))
    (v : f.fixedSubmodule) {x : ι} (hx : x ∈ periodicPts π) :
    (π.monodromy s x - 1) * b.repr v.val x = 0 := by
  have hstep : minimalPeriod π x - 1 + 1 = minimalPeriod π x :=
    Nat.sub_add_cancel (minimalPeriod_pos_of_mem_periodicPts hx)
  have hper : IsPeriodicPt π (minimalPeriod π x - 1 + 1) x := by
    rw [hstep]; exact isPeriodicPt_minimalPeriod π x
  have hzero := cycleCoeff_sub_one_mul_repr_eq_zero_of_isPeriodicPt b π s f h v hper
  rwa [hstep, ← _root_.Equiv.Perm.monodromy_def] at hzero

/-- When `ι` is finite, every coordinate `b.repr v.val x` of `v ∈ f.fixedSubmodule` satisfies
`(π.monodromy s x - 1) * b.repr v.val x = 0`. -/
theorem monodromy_sub_one_mul_repr_eq_zero [Finite ι] (b : _root_.Module.Basis ι A V)
    (π : _root_.Equiv.Perm ι) (s : ι → A) (f : V →ₗ[A] V) (h : ∀ i, f (b i) = s i • b (π i))
    (v : f.fixedSubmodule) (x : ι) :
    (π.monodromy s x - 1) * b.repr v.val x = 0 :=
  monodromy_sub_one_mul_repr_eq_zero_of_mem_periodicPts b π s f h v
    (π.injective.mem_periodicPts x)

end PeriodicCommRing

private theorem prod_sigmaCycleEquiv_eq_monodromy {ι A J : Type*} [Finite ι] [CommMonoid A]
    (π : _root_.Equiv.Perm ι) (s : ι → A) (rep : J → ι)
    (hrep : ∀ x, ∃! j, π.SameCycle (rep j) x) (j : J) :
    (∏ i, s (π.sigmaCycleEquiv rep hrep ⟨j, i⟩)) = π.monodromy s (rep j) := by
  rw [_root_.Equiv.Perm.monodromy_def, _root_.Equiv.Perm.cycleCoeff_def]
  exact π.prod_sigmaCycleEquiv_eq_prod_range rep hrep s j

private theorem cast_cycleCoeff_intUnits {ι A : Type*} [CommRing A] (π : _root_.Equiv.Perm ι)
    (ε : ι → ℤˣ) (x : ι) (r : ℕ) :
    ((π.cycleCoeff ε x r : ℤˣ) : A) = π.cycleCoeff (fun i ↦ (ε i : A)) x r :=
  π.map_cycleCoeff ε ((Int.castRingHom A).toMonoidHom.comp (Units.coeHom ℤ)) x r

section PermTorsion

variable {ι A V J : Type*} [Finite ι] [CommRing A] [AddCommGroup V] [Module A V]
  (b : _root_.Module.Basis ι A V) (π : _root_.Equiv.Perm ι) (s : ι → A) (f : V →ₗ[A] V)
  (h : ∀ i, f (b i) = s i • b (π i)) (rep : J → ι)
  (hrep : ∀ x, ∃! j, π.SameCycle (rep j) x)

include h in
private theorem apply_sigmaCycleEquiv_smul
    (j : J) (i : Fin (minimalPeriod π (rep j) - 1 + 1)) :
    f (b (π.sigmaCycleEquiv rep hrep ⟨j, i⟩)) =
      s (π.sigmaCycleEquiv rep hrep ⟨j, i⟩) •
        b (π.sigmaCycleEquiv rep hrep ⟨j, finRotate _ i⟩) := by
  rw [h, _root_.Equiv.Perm.sigmaCycleEquiv_finRotate]

/-- **Fixed submodule of a general weighted basis permutation.** Given a finite basis `b`, weights
`s : ι → A` over a commutative ring `A`, `f (b i) = s i • b (π i)`, and a cycle transversal
`rep`, reading coordinates on `rep j` identifies `f.fixedSubmodule` linearly with
`∀ j, Submodule.torsionBy A A (π.monodromy s (rep j) - 1)`. -/
noncomputable def fixedEquivPiTorsionOfPerm :
    f.fixedSubmodule ≃ₗ[A] ∀ j, Submodule.torsionBy A A (π.monodromy s (rep j) - 1) :=
  have := π.finite_of_existsUnique_sameCycle rep hrep
  (b.fixedEquivPiTorsionOfBasis (π.sigmaCycleEquiv rep hrep)
    (fun j i ↦ s (π.sigmaCycleEquiv rep hrep ⟨j, i⟩)) f
    (apply_sigmaCycleEquiv_smul b π s f h rep hrep)).trans
    (LinearEquiv.piCongrRight fun j ↦
      LinearEquiv.ofEq _ _
        (congrArg (fun m ↦ Submodule.torsionBy A A (m - 1))
          (prod_sigmaCycleEquiv_eq_monodromy π s rep hrep j)))

/-- Evaluating `PaperLib.Module.Basis.fixedEquivPiTorsionOfPerm` on `v` at cycle index `j` reads
the basis coordinate `b.repr v.val (rep j)`. -/
@[simp, grind =]
theorem fixedEquivPiTorsionOfPerm_apply (v : f.fixedSubmodule) (j : J) :
    (fixedEquivPiTorsionOfPerm b π s f h rep hrep v j : A) = b.repr v.val (rep j) := by
  have := π.finite_of_existsUnique_sameCycle rep hrep
  simp [fixedEquivPiTorsionOfPerm]

/-- At the cycle representative `rep j`, the inverse of
`PaperLib.Module.Basis.fixedEquivPiTorsionOfPerm` recovers `(t j).val`. -/
theorem fixedEquivPiTorsionOfPerm_symm_repr_rep
    (t : ∀ j, Submodule.torsionBy A A (π.monodromy s (rep j) - 1)) (j : J) :
    b.repr ((fixedEquivPiTorsionOfPerm b π s f h rep hrep).symm t).val (rep j) = (t j).val := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (fixedEquivPiTorsionOfPerm_apply b π s f h rep hrep
      ((fixedEquivPiTorsionOfPerm b π s f h rep hrep).symm t) j).symm

/-- Along the cycle of `rep j`, the inverse of `PaperLib.Module.Basis.fixedEquivPiTorsionOfPerm`
has basis coordinate `π.cycleCoeff s (rep j) r * (t j).val` at `(π ^ r) (rep j)` for every
`r : ℕ`. -/
theorem fixedEquivPiTorsionOfPerm_symm_repr_pow
    (t : ∀ j, Submodule.torsionBy A A (π.monodromy s (rep j) - 1)) (j : J) (r : ℕ) :
    b.repr ((fixedEquivPiTorsionOfPerm b π s f h rep hrep).symm t).val ((π ^ r) (rep j)) =
      π.cycleCoeff s (rep j) r * (t j).val := by
  rw [repr_pow_eq_cycleCoeff_mul b π s f h
    ((fixedEquivPiTorsionOfPerm b π s f h rep hrep).symm t) (rep j) r,
    fixedEquivPiTorsionOfPerm_symm_repr_rep]

/-- Basis coordinate of the inverse of `PaperLib.Module.Basis.fixedEquivPiTorsionOfPerm` at an
arbitrary index `x : ι`, expressed via `Equiv.Perm.sigmaCycleEquiv` and
`Equiv.Perm.cycleCoeff`. -/
@[simp, grind =]
theorem fixedEquivPiTorsionOfPerm_symm_repr
    (t : ∀ j, Submodule.torsionBy A A (π.monodromy s (rep j) - 1)) (x : ι) :
    b.repr ((fixedEquivPiTorsionOfPerm b π s f h rep hrep).symm t).val x =
      π.cycleCoeff s (rep ((π.sigmaCycleEquiv rep hrep).symm x).1)
        ((π.sigmaCycleEquiv rep hrep).symm x).2 *
        (t ((π.sigmaCycleEquiv rep hrep).symm x).1).val := by
  set p := (π.sigmaCycleEquiv rep hrep).symm x
  have hx : x = (π ^ (p.2 : ℕ)) (rep p.1) := by
    rw [← _root_.Equiv.Perm.sigmaCycleEquiv_apply π rep hrep,
      ← (π.sigmaCycleEquiv rep hrep).apply_symm_apply x]
  conv_lhs => rw [hx]
  exact fixedEquivPiTorsionOfPerm_symm_repr_pow b π s f h rep hrep t p.1 p.2

/-- Inverse of `PaperLib.Module.Basis.fixedEquivPiTorsionOfPerm` as an explicit weighted-orbit
sum in `b`. -/
theorem fixedEquivPiTorsionOfPerm_symm_apply [Fintype J]
    (t : ∀ j, Submodule.torsionBy A A (π.monodromy s (rep j) - 1)) :
    ((fixedEquivPiTorsionOfPerm b π s f h rep hrep).symm t).val =
      ∑ j, ∑ r ∈ Finset.range (minimalPeriod π (rep j)),
        (π.cycleCoeff s (rep j) r * (t j).val) • b ((π ^ r) (rep j)) := by
  rw [fixedEquivPiTorsionOfPerm, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    b.fixedEquivPiTorsionOfBasis_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← π.sum_fin_eq_sum_range_minimalPeriod (rep j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [π.partialProd_init_sigmaCycleEquiv rep hrep s j i, ← _root_.Equiv.Perm.cycleCoeff_def,
    _root_.Equiv.Perm.sigmaCycleEquiv_apply]
  rfl

/-- **Transversal-free quotient classification of fixed vectors.** Identifies `f.fixedSubmodule`
with `∀ O : Quotient (Equiv.Perm.SameCycle.setoid π),`
`Submodule.torsionBy A A (PaperLib.Equiv.Perm.quotientMonodromy π s O - 1)`. -/
noncomputable def fixedEquivQuotientTorsionOfPerm :
    f.fixedSubmodule ≃ₗ[A]
      ∀ O : Quotient (_root_.Equiv.Perm.SameCycle.setoid π),
        Submodule.torsionBy A A (PaperLib.Equiv.Perm.quotientMonodromy π s O - 1) :=
  (fixedEquivPiTorsionOfPerm b π s f h Quotient.out π.existsUnique_sameCycle_out).trans
    (LinearEquiv.piCongrRight fun O ↦
      LinearEquiv.ofEq _ _
        (congrArg (fun m ↦ Submodule.torsionBy A A (m - 1))
          (PaperLib.Equiv.Perm.monodromy_out π s O)))

/-- Evaluating `PaperLib.Module.Basis.fixedEquivQuotientTorsionOfPerm` on `v` at cycle class `O`
reads the basis coordinate `b.repr v.val O.out`. -/
@[simp, grind =]
theorem fixedEquivQuotientTorsionOfPerm_apply (v : f.fixedSubmodule)
    (O : Quotient (_root_.Equiv.Perm.SameCycle.setoid π)) :
    (fixedEquivQuotientTorsionOfPerm b π s f h v O : A) = b.repr v.val O.out := by
  simp [fixedEquivQuotientTorsionOfPerm]

/-- At the chosen representative `O.out`, the inverse of
`PaperLib.Module.Basis.fixedEquivQuotientTorsionOfPerm` recovers `(t O).val`. -/
@[simp, grind =]
theorem fixedEquivQuotientTorsionOfPerm_symm_repr
    (t : ∀ O : Quotient (_root_.Equiv.Perm.SameCycle.setoid π),
      Submodule.torsionBy A A (PaperLib.Equiv.Perm.quotientMonodromy π s O - 1))
    (O : Quotient (_root_.Equiv.Perm.SameCycle.setoid π)) :
    b.repr ((fixedEquivQuotientTorsionOfPerm b π s f h).symm t).val O.out = (t O).val := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (fixedEquivQuotientTorsionOfPerm_apply b π s f h
      ((fixedEquivQuotientTorsionOfPerm b π s f h).symm t) O).symm

/-- Along the cycle of `O.out`, the inverse of
`PaperLib.Module.Basis.fixedEquivQuotientTorsionOfPerm` has basis coordinate
`π.cycleCoeff s O.out r * (t O).val` at `(π ^ r) O.out`. -/
theorem fixedEquivQuotientTorsionOfPerm_symm_repr_pow
    (t : ∀ O : Quotient (_root_.Equiv.Perm.SameCycle.setoid π),
      Submodule.torsionBy A A (PaperLib.Equiv.Perm.quotientMonodromy π s O - 1))
    (O : Quotient (_root_.Equiv.Perm.SameCycle.setoid π)) (r : ℕ) :
    b.repr ((fixedEquivQuotientTorsionOfPerm b π s f h).symm t).val ((π ^ r) O.out) =
      π.cycleCoeff s O.out r * (t O).val := by
  rw [repr_pow_eq_cycleCoeff_mul b π s f h
    ((fixedEquivQuotientTorsionOfPerm b π s f h).symm t) O.out r,
    fixedEquivQuotientTorsionOfPerm_symm_repr]

/-- Inverse of `PaperLib.Module.Basis.fixedEquivQuotientTorsionOfPerm` expanded over the cycle
quotient. -/
theorem fixedEquivQuotientTorsionOfPerm_symm_apply
    [Fintype (Quotient (_root_.Equiv.Perm.SameCycle.setoid π))]
    (t : ∀ O : Quotient (_root_.Equiv.Perm.SameCycle.setoid π),
      Submodule.torsionBy A A (PaperLib.Equiv.Perm.quotientMonodromy π s O - 1)) :
    ((fixedEquivQuotientTorsionOfPerm b π s f h).symm t).val =
      ∑ O : Quotient (_root_.Equiv.Perm.SameCycle.setoid π),
        ∑ r ∈ Finset.range (minimalPeriod π O.out),
          (π.cycleCoeff s O.out r * (t O).val) • b ((π ^ r) O.out) := by
  rw [fixedEquivQuotientTorsionOfPerm, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    fixedEquivPiTorsionOfPerm_symm_apply]
  rfl

end PermTorsion

/-! ### Signed basis permutations over arbitrary commutative rings -/

section SignedPerm

variable {ι A V J : Type*} [Finite ι] [CommRing A] [AddCommGroup V] [Module A V]
  (b : _root_.Module.Basis ι A V) (π : _root_.Equiv.Perm ι) (ε : ι → ℤˣ) (f : V →ₗ[A] V)
  (h : ∀ i, f (b i) = (ε i : A) • b (π i)) (rep : J → ι)
  (hrep : ∀ x, ∃! j, π.SameCycle (rep j) x)

private theorem prod_sigmaCycleEquiv_intUnits_eq_iff (j : J) (u : ℤˣ) :
    (∏ i, (ε (π.sigmaCycleEquiv rep hrep ⟨j, i⟩) : ℤ)) = u ↔
      π.monodromy ε (rep j) = u := by
  rw [← Units.coe_prod, prod_sigmaCycleEquiv_eq_monodromy, Units.val_inj]

/-- **Fixed submodule of a signed basis permutation over an arbitrary commutative ring.** Positive
cycles (`π.monodromy ε (rep j) = 1`) contribute free coordinates in `A`, whereas negative cycles
(`π.monodromy ε (rep j) = -1`) contribute `2`-torsion coordinates in
`Submodule.torsionBy A A 2`. -/
noncomputable def fixedEquivSignedPerm :
    f.fixedSubmodule ≃ₗ[A]
      ({j // π.monodromy ε (rep j) = 1} → A) ×
        ({j // π.monodromy ε (rep j) = -1} → Submodule.torsionBy A A 2) :=
  have := π.finite_of_existsUnique_sameCycle rep hrep
  (b.fixedEquivSignedFamily (π.sigmaCycleEquiv rep hrep)
    (fun j i ↦ (ε (π.sigmaCycleEquiv rep hrep ⟨j, i⟩) : ℤ))
    (fun _ _ ↦ Int.isUnit_eq_one_or (Units.isUnit _)) f
    (apply_sigmaCycleEquiv_smul b π (fun i ↦ (ε i : A)) f h rep hrep)).trans
    ((LinearEquiv.piCongrLeft' A (fun _ ↦ A)
        (_root_.Equiv.subtypeEquivRight fun j ↦
          prod_sigmaCycleEquiv_intUnits_eq_iff π ε rep hrep j 1)).prodCongr
      (LinearEquiv.piCongrLeft' A (fun _ ↦ Submodule.torsionBy A A 2)
        (_root_.Equiv.subtypeEquivRight fun j ↦
          prod_sigmaCycleEquiv_intUnits_eq_iff π ε rep hrep j (-1))))

/-- On a positive-monodromy cycle `j`, the first component of
`PaperLib.Module.Basis.fixedEquivSignedPerm` reads the basis coordinate
`b.repr v.val (rep j.val)`. -/
@[simp, grind =]
theorem fixedEquivSignedPerm_apply_pos (v : f.fixedSubmodule)
    (j : {j // π.monodromy ε (rep j) = 1}) :
    (fixedEquivSignedPerm b π ε f h rep hrep v).1 j = b.repr v.val (rep j.val) := by
  have := π.finite_of_existsUnique_sameCycle rep hrep
  simp [fixedEquivSignedPerm]

/-- On a negative-monodromy cycle `j`, the second component of
`PaperLib.Module.Basis.fixedEquivSignedPerm` reads the basis coordinate
`b.repr v.val (rep j.val)`. -/
@[simp, grind =]
theorem fixedEquivSignedPerm_apply_neg (v : f.fixedSubmodule)
    (j : {j // π.monodromy ε (rep j) = -1}) :
    ((fixedEquivSignedPerm b π ε f h rep hrep v).2 j : A) = b.repr v.val (rep j.val) := by
  have := π.finite_of_existsUnique_sameCycle rep hrep
  simp [fixedEquivSignedPerm]

/-- Along a positive-monodromy cycle, the inverse of `PaperLib.Module.Basis.fixedEquivSignedPerm`
has basis coordinate `((π.cycleCoeff ε (rep j.val) r : ℤˣ) : A) * t.1 j` at
`(π ^ r) (rep j.val)`. -/
theorem fixedEquivSignedPerm_symm_repr_pos
    (t : ({j // π.monodromy ε (rep j) = 1} → A) ×
      ({j // π.monodromy ε (rep j) = -1} → Submodule.torsionBy A A 2))
    (j : {j // π.monodromy ε (rep j) = 1}) (r : ℕ) :
    b.repr ((fixedEquivSignedPerm b π ε f h rep hrep).symm t).val ((π ^ r) (rep j.val)) =
      ((π.cycleCoeff ε (rep j.val) r : ℤˣ) : A) * t.1 j := by
  have hrep_pos : b.repr ((fixedEquivSignedPerm b π ε f h rep hrep).symm t).val (rep j.val) =
      t.1 j := by
    simpa only [LinearEquiv.apply_symm_apply] using
      (fixedEquivSignedPerm_apply_pos b π ε f h rep hrep
        ((fixedEquivSignedPerm b π ε f h rep hrep).symm t) j).symm
  rw [repr_pow_eq_cycleCoeff_mul b π (fun i ↦ (ε i : A)) f h
    ((fixedEquivSignedPerm b π ε f h rep hrep).symm t) (rep j.val) r, hrep_pos,
    ← cast_cycleCoeff_intUnits]

/-- Along a negative-monodromy cycle, the inverse of `PaperLib.Module.Basis.fixedEquivSignedPerm`
has basis coordinate `((π.cycleCoeff ε (rep j.val) r : ℤˣ) : A) * (t.2 j).val` at
`(π ^ r) (rep j.val)`. -/
theorem fixedEquivSignedPerm_symm_repr_neg
    (t : ({j // π.monodromy ε (rep j) = 1} → A) ×
      ({j // π.monodromy ε (rep j) = -1} → Submodule.torsionBy A A 2))
    (j : {j // π.monodromy ε (rep j) = -1}) (r : ℕ) :
    b.repr ((fixedEquivSignedPerm b π ε f h rep hrep).symm t).val ((π ^ r) (rep j.val)) =
      ((π.cycleCoeff ε (rep j.val) r : ℤˣ) : A) * (t.2 j).val := by
  have hrep_neg : b.repr ((fixedEquivSignedPerm b π ε f h rep hrep).symm t).val (rep j.val) =
      (t.2 j).val := by
    simpa only [LinearEquiv.apply_symm_apply] using
      (fixedEquivSignedPerm_apply_neg b π ε f h rep hrep
        ((fixedEquivSignedPerm b π ε f h rep hrep).symm t) j).symm
  rw [repr_pow_eq_cycleCoeff_mul b π (fun i ↦ (ε i : A)) f h
    ((fixedEquivSignedPerm b π ε f h rep hrep).symm t) (rep j.val) r, hrep_neg,
    ← cast_cycleCoeff_intUnits]

/-- Inverse of `PaperLib.Module.Basis.fixedEquivSignedPerm` as the sum of positive-cycle scalar
orbit sums and negative-cycle `2`-torsion orbit sums in the original basis `b`. -/
theorem fixedEquivSignedPerm_symm_apply [Fintype J]
    (t : ({j // π.monodromy ε (rep j) = 1} → A) ×
      ({j // π.monodromy ε (rep j) = -1} → Submodule.torsionBy A A 2)) :
    ((fixedEquivSignedPerm b π ε f h rep hrep).symm t).val =
      (∑ j : {j // π.monodromy ε (rep j) = 1},
        ∑ r ∈ Finset.range (minimalPeriod π (rep j.val)),
          (((π.cycleCoeff ε (rep j.val) r : ℤˣ) : A) * t.1 j) • b ((π ^ r) (rep j.val))) +
      ∑ j : {j // π.monodromy ε (rep j) = -1},
        ∑ r ∈ Finset.range (minimalPeriod π (rep j.val)),
          (((π.cycleCoeff ε (rep j.val) r : ℤˣ) : A) * (t.2 j).val) •
            b ((π ^ r) (rep j.val)) := by
  classical
  set v := (fixedEquivSignedPerm b π ε f h rep hrep).symm t
  have hv := fixedEquivPiTorsionOfPerm_symm_apply b π (fun i ↦ (ε i : A)) f h rep hrep
    (fixedEquivPiTorsionOfPerm b π (fun i ↦ (ε i : A)) f h rep hrep v)
  rw [LinearEquiv.symm_apply_apply] at hv
  rw [hv, ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ π.monodromy ε (rep j) = 1)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hj := fixedEquivSignedPerm_symm_repr_pos b π ε f h rep hrep t j 0
    simp only [pow_zero, _root_.Equiv.Perm.one_apply, _root_.Equiv.Perm.cycleCoeff_zero,
      Units.val_one, Int.cast_one, one_mul] at hj
    simp [v, hj, cast_cycleCoeff_intUnits]
  · rw [← (_root_.Equiv.subtypeEquivRight fun _ ↦ Int.units_ne_iff_eq_neg).sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    let j' : {k // π.monodromy ε (rep k) = -1} :=
      _root_.Equiv.subtypeEquivRight (fun _ ↦ Int.units_ne_iff_eq_neg) j
    have hj := fixedEquivSignedPerm_symm_repr_neg b π ε f h rep hrep t j' 0
    simp only [pow_zero, _root_.Equiv.Perm.one_apply, _root_.Equiv.Perm.cycleCoeff_zero,
      Units.val_one, Int.cast_one, one_mul] at hj
    change (π.cycleCoeff (fun i ↦ (ε i : A)) (rep j'.val) r *
      ↑(fixedEquivPiTorsionOfPerm b π (fun i ↦ (ε i : A)) f h rep hrep v j'.val)) •
        b ((π ^ r) (rep j'.val)) =
      (((π.cycleCoeff ε (rep j'.val) r : ℤˣ) : A) * (t.2 j').val) • b ((π ^ r) (rep j'.val))
    simp [v, hj, cast_cycleCoeff_intUnits]

end SignedPerm

/-! ### Field basis and characteristic-two dimension jump -/

section Field

variable {K V ι J : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]

section WeightedPermField

variable (b : _root_.Module.Basis ι K V) (π : _root_.Equiv.Perm ι) (s : ι → K) (f : V →ₗ[K] V)
  (h : ∀ i, f (b i) = s i • b (π i)) (rep : J → ι)
  (hrep : ∀ x, ∃! j, π.SameCycle (rep j) x)

/-- Over a field `K`, evaluating basis coordinates at the representatives of unit-monodromy cycles
identifies `f.fixedSubmodule` linearly with `{j // π.monodromy s (rep j) = 1} → K`. -/
noncomputable def fixedEquivWeightedPermField :
    f.fixedSubmodule ≃ₗ[K] ({j // π.monodromy s (rep j) = 1} → K) := by
  classical
  have : ∀ j : {j // ¬π.monodromy s (rep j) = 1},
      Subsingleton (Submodule.torsionBy K K (π.monodromy s (rep j.val) - 1)) := fun j ↦
    Submodule.subsingleton_iff_eq_bot.mpr <|
      (isSMulRegular_iff_torsionBy_eq_bot K _).mp
        ((sub_ne_zero.mpr j.property).isUnit.isSMulRegular (M := K))
  let _ : Unique (∀ j : {j // ¬π.monodromy s (rep j) = 1},
      Submodule.torsionBy K K (π.monodromy s (rep j.val) - 1)) :=
    uniqueOfSubsingleton 0
  exact (fixedEquivPiTorsionOfPerm b π s f h rep hrep).trans
    (((LinearEquiv.piEquivPiSubtypeProd K (fun j ↦ π.monodromy s (rep j) = 1)
      (fun j ↦ Submodule.torsionBy K K (π.monodromy s (rep j) - 1))).trans
        ((LinearEquiv.piCongrRight fun j ↦
          LinearEquiv.ofTop _ ((Module.isTorsionBy_iff_torsionBy_eq_top _).mp fun x ↦ by
            rw [sub_eq_zero.mpr j.property, zero_smul])).prodCongr
          (LinearEquiv.refl K _))).trans LinearEquiv.prodUnique)

/-- On a unit-monodromy cycle `j`, `PaperLib.Module.Basis.fixedEquivWeightedPermField` reads the
basis coordinate `b.repr v.val (rep j.val)`. -/
@[simp, grind =]
theorem fixedEquivWeightedPermField_apply (v : f.fixedSubmodule)
    (j : {j // π.monodromy s (rep j) = 1}) :
    fixedEquivWeightedPermField b π s f h rep hrep v j = b.repr v.val (rep j.val) := by
  simp [fixedEquivWeightedPermField]

/-- Along a unit-monodromy cycle, the inverse of
`PaperLib.Module.Basis.fixedEquivWeightedPermField` has basis coordinate
`π.cycleCoeff s (rep j.val) r * t j` at `(π ^ r) (rep j.val)`. -/
theorem fixedEquivWeightedPermField_symm_repr_pow
    (t : {j // π.monodromy s (rep j) = 1} → K)
    (j : {j // π.monodromy s (rep j) = 1}) (r : ℕ) :
    b.repr ((fixedEquivWeightedPermField b π s f h rep hrep).symm t).val ((π ^ r) (rep j.val)) =
      π.cycleCoeff s (rep j.val) r * t j := by
  have hrep_j :
      b.repr ((fixedEquivWeightedPermField b π s f h rep hrep).symm t).val (rep j.val) = t j := by
    simpa only [LinearEquiv.apply_symm_apply] using
      (fixedEquivWeightedPermField_apply b π s f h rep hrep
        ((fixedEquivWeightedPermField b π s f h rep hrep).symm t) j).symm
  rw [repr_pow_eq_cycleCoeff_mul b π s f h
    ((fixedEquivWeightedPermField b π s f h rep hrep).symm t) (rep j.val) r, hrep_j]

/-- Inverse of `PaperLib.Module.Basis.fixedEquivWeightedPermField` expanded as a sum of weighted
orbit sums over unit-monodromy cycles. -/
theorem fixedEquivWeightedPermField_symm_apply [Fintype J] [DecidableEq K]
    (t : {j // π.monodromy s (rep j) = 1} → K) :
    ((fixedEquivWeightedPermField b π s f h rep hrep).symm t).val =
      ∑ j : {j // π.monodromy s (rep j) = 1},
        ∑ r ∈ Finset.range (minimalPeriod π (rep j.val)),
          (π.cycleCoeff s (rep j.val) r * t j) • b ((π ^ r) (rep j.val)) := by
  classical
  set v := (fixedEquivWeightedPermField b π s f h rep hrep).symm t
  have hv := fixedEquivPiTorsionOfPerm_symm_apply b π s f h rep hrep
    (fixedEquivPiTorsionOfPerm b π s f h rep hrep v)
  rw [LinearEquiv.symm_apply_apply] at hv
  rw [hv, ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ π.monodromy s (rep j) = 1)]
  have hneg :
      (∑ j : {j // ¬π.monodromy s (rep j) = 1},
        ∑ r ∈ Finset.range (minimalPeriod π (rep j.val)),
          (π.cycleCoeff s (rep j.val) r *
            (fixedEquivPiTorsionOfPerm b π s f h rep hrep v j.val).val) •
            b ((π ^ r) (rep j.val))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    have hk : b.repr v.val (rep j.val) = 0 :=
      (mul_eq_zero.mp (monodromy_sub_one_mul_repr_eq_zero b π s f h v (rep j.val))).resolve_left
        (sub_ne_zero.mpr j.property)
    simp [hk]
  rw [hneg, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hj := fixedEquivWeightedPermField_symm_repr_pow b π s f h rep hrep t j 0
  simp only [pow_zero, _root_.Equiv.Perm.one_apply, _root_.Equiv.Perm.cycleCoeff_zero,
    one_mul] at hj
  simp [v, hj]

/-- **Field basis of the fixed submodule of a weighted basis permutation.** Over a field `K`, the
cycles of unit monodromy `π.monodromy s (rep j) = 1` index a `K`-basis of `f.fixedSubmodule`
consisting of weighted orbit sums. -/
noncomputable def fixedBasisWeightedPerm :
    _root_.Module.Basis {j // π.monodromy s (rep j) = 1} K f.fixedSubmodule :=
  have := π.finite_of_existsUnique_sameCycle rep hrep
  _root_.Module.Basis.ofEquivFun (fixedEquivWeightedPermField b π s f h rep hrep)

/-- The `j`-th coordinate of `v ∈ f.fixedSubmodule` in
`PaperLib.Module.Basis.fixedBasisWeightedPerm` equals `b.repr v.val (rep j.val)`. -/
@[simp, grind =]
theorem fixedBasisWeightedPerm_repr (v : f.fixedSubmodule)
    (j : {j // π.monodromy s (rep j) = 1}) :
    (fixedBasisWeightedPerm b π s f h rep hrep).repr v j = b.repr v.val (rep j.val) := by
  have := π.finite_of_existsUnique_sameCycle rep hrep
  simp [fixedBasisWeightedPerm]

/-- Each vector of `PaperLib.Module.Basis.fixedBasisWeightedPerm` is the weighted orbit sum
`∑_{r < l_j} c_r • b ((π ^ r) (rep j))` along the corresponding unit-monodromy cycle. -/
theorem fixedBasisWeightedPerm_apply (j : {j // π.monodromy s (rep j) = 1}) :
    (fixedBasisWeightedPerm b π s f h rep hrep j : V) =
      ∑ r ∈ Finset.range (minimalPeriod π (rep j.val)),
        π.cycleCoeff s (rep j.val) r • b ((π ^ r) (rep j.val)) := by
  classical
  have := π.finite_of_existsUnique_sameCycle rep hrep
  cases nonempty_fintype J
  rw [fixedBasisWeightedPerm, _root_.Module.Basis.coe_ofEquivFun]
  set v := (fixedEquivWeightedPermField b π s f h rep hrep).symm (Pi.single j 1)
  have hv := fixedEquivPiTorsionOfPerm_symm_apply b π s f h rep hrep
    (fixedEquivPiTorsionOfPerm b π s f h rep hrep v)
  rw [LinearEquiv.symm_apply_apply] at hv
  rw [hv, Finset.sum_eq_single j.val]
  · have hj : b.repr v.val (rep j.val) = 1 := by
      rw [← fixedEquivWeightedPermField_apply b π s f h rep hrep v j]
      simp only [v, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [hj]
  · intro k _ hkj
    have hk : b.repr v.val (rep k) = 0 := by
      by_cases hmon : π.monodromy s (rep k) = 1
      · have hne : (⟨k, hmon⟩ : {j // π.monodromy s (rep j) = 1}) ≠ j :=
          fun heq ↦ hkj (congrArg Subtype.val heq)
        rw [← fixedEquivWeightedPermField_apply b π s f h rep hrep v ⟨k, hmon⟩]
        simp only [v, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hne]
      · exact (mul_eq_zero.mp
            (monodromy_sub_one_mul_repr_eq_zero b π s f h v (rep k))).resolve_left
          (sub_ne_zero.mpr hmon)
    simp [hk]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ j.val))

include b h hrep in
/-- **Dimension of the fixed subspace of a weighted basis permutation over a field.** Equals the
number of cycles of `π` whose monodromy is `1`. -/
theorem finrank_fixedSubmodule_weightedPerm :
    Module.finrank K f.fixedSubmodule = Nat.card {j // π.monodromy s (rep j) = 1} := by
  have := π.finite_of_existsUnique_sameCycle rep hrep
  cases nonempty_fintype {j // π.monodromy s (rep j) = 1}
  rw [Module.finrank_eq_card_basis (fixedBasisWeightedPerm b π s f h rep hrep),
    Nat.card_eq_fintype_card]

include b h hrep in
/-- `Finset.filter` cardinality form of
`PaperLib.Module.Basis.finrank_fixedSubmodule_weightedPerm` when `J` carries a `Fintype` instance
and `K` has decidable equality. -/
theorem finrank_fixedSubmodule_weightedPerm_eq_card_filter [Fintype J] [DecidableEq K] :
    Module.finrank K f.fixedSubmodule =
      (Finset.univ.filter fun j : J ↦ π.monodromy s (rep j) = 1).card := by
  rw [finrank_fixedSubmodule_weightedPerm b π s f h rep hrep, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

include b h in
/-- **Transversal-free cycle-quotient dimension formula.** Over a field `K`, the dimension of
`f.fixedSubmodule` equals the number of cycles `O : Quotient (Equiv.Perm.SameCycle.setoid π)` with
`PaperLib.Equiv.Perm.quotientMonodromy π s O = 1`. -/
theorem finrank_fixedSubmodule_weightedPerm_eq_quotient :
    Module.finrank K f.fixedSubmodule =
      Nat.card {O : Quotient (_root_.Equiv.Perm.SameCycle.setoid π) //
        PaperLib.Equiv.Perm.quotientMonodromy π s O = 1} := by
  rw [finrank_fixedSubmodule_weightedPerm b π s f h Quotient.out π.existsUnique_sameCycle_out]
  exact Nat.card_congr (_root_.Equiv.subtypeEquivRight fun O ↦ by
    rw [PaperLib.Equiv.Perm.monodromy_out])

end WeightedPermField

section SignedPermField

variable (b : _root_.Module.Basis ι K V) (π : _root_.Equiv.Perm ι) (ε : ι → ℤˣ) (f : V →ₗ[K] V)
  (h : ∀ i, f (b i) = (ε i : K) • b (π i)) (rep : J → ι)
  (hrep : ∀ x, ∃! j, π.SameCycle (rep j) x)

include b h hrep in
/-- **Signed-permutation fixed dimension outside characteristic two.** Over a field `K` with
`(2 : K) ≠ 0`, negative-monodromy cycles carry no nonzero `2`-torsion, so
`Module.finrank K f.fixedSubmodule` counts only the cycles with `π.monodromy ε (rep j) = 1`. -/
theorem finrank_fixedSubmodule_signedPerm_of_two_ne_zero (h2 : (2 : K) ≠ 0) :
    Module.finrank K f.fixedSubmodule = Nat.card {j // π.monodromy ε (rep j) = 1} := by
  have := π.finite_of_existsUnique_sameCycle rep hrep
  let _ : Subsingleton (Submodule.torsionBy K K 2) :=
    Submodule.subsingleton_iff_eq_bot.mpr <|
      (isSMulRegular_iff_torsionBy_eq_bot K 2).mp (h2.isUnit.isSMulRegular (M := K))
  let _ : Unique ({j // π.monodromy ε (rep j) = -1} → Submodule.torsionBy K K 2) :=
    uniqueOfSubsingleton 0
  let e : f.fixedSubmodule ≃ₗ[K] ({j // π.monodromy ε (rep j) = 1} → K) :=
    (fixedEquivSignedPerm b π ε f h rep hrep).trans LinearEquiv.prodUnique
  cases nonempty_fintype {j // π.monodromy ε (rep j) = 1}
  rw [e.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

include b h hrep in
/-- **Characteristic-two dimension jump (positive + negative split).** Over a field `K` of
characteristic `2`, `Submodule.torsionBy K K 2` is all of `K`, so both positive-monodromy and
negative-monodromy cycles contribute one dimension each to `f.fixedSubmodule`. -/
theorem finrank_fixedSubmodule_signedPerm_eq_add_of_char_two [CharP K 2] :
    Module.finrank K f.fixedSubmodule =
      Nat.card {j // π.monodromy ε (rep j) = 1} +
        Nat.card {j // π.monodromy ε (rep j) = -1} := by
  have := π.finite_of_existsUnique_sameCycle rep hrep
  let e2 : Submodule.torsionBy K K 2 ≃ₗ[K] K :=
    LinearEquiv.ofTop _ ((Module.isTorsionBy_iff_torsionBy_eq_top (2 : K)).mp fun x ↦ by
      rw [show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_smul])
  let e : f.fixedSubmodule ≃ₗ[K]
      ({j // π.monodromy ε (rep j) = 1} → K) × ({j // π.monodromy ε (rep j) = -1} → K) :=
    (fixedEquivSignedPerm b π ε f h rep hrep).trans
      ((LinearEquiv.refl K _).prodCongr (LinearEquiv.piCongrRight fun _ ↦ e2))
  cases nonempty_fintype {j // π.monodromy ε (rep j) = 1}
  cases nonempty_fintype {j // π.monodromy ε (rep j) = -1}
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

include b h hrep in
/-- **Characteristic-two dimension jump (total cycle count).** Over a field `K` of characteristic
`2`, `Module.finrank K f.fixedSubmodule` equals the total number `Nat.card J` of cycles of `π`. -/
theorem finrank_fixedSubmodule_signedPerm_of_char_two [CharP K 2] :
    Module.finrank K f.fixedSubmodule = Nat.card J := by
  rw [finrank_fixedSubmodule_signedPerm_eq_add_of_char_two b π ε f h rep hrep]
  classical
  have := π.finite_of_existsUnique_sameCycle rep hrep
  cases nonempty_fintype J
  rw [Nat.card_congr (_root_.Equiv.subtypeEquivRight fun _ ↦ Int.units_ne_iff_eq_neg).symm,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _)]

end SignedPermField

end Field

end PaperLib.Module.Basis

/-! ### Concrete characteristic-two dimension-jump witness -/

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section CoordinateWeightedPerm

/-- Coordinate-space weighted permutation endomorphism on `ι → R` sending the `i`-th standard
coordinate vector `Pi.single i 1` to `s i • Pi.single (π i) 1`. -/
def weightedPermLinearMap (R : Type*) [CommSemiring R] {ι : Type*} (π : Perm ι) (s : ι → R) :
    (ι → R) →ₗ[R] (ι → R) :=
  LinearMap.pi fun j ↦ s (π.symm j) • LinearMap.proj (π.symm j)

/-- Explicit definition of `PaperLib.Equiv.Perm.weightedPermLinearMap`. -/
theorem weightedPermLinearMap_def (R : Type*) [CommSemiring R] {ι : Type*} (π : Perm ι)
    (s : ι → R) :
    weightedPermLinearMap R π s =
      LinearMap.pi fun j ↦ s (π.symm j) • LinearMap.proj (π.symm j) := by rfl

/-- Pointwise evaluation of `PaperLib.Equiv.Perm.weightedPermLinearMap` at coordinate `j`. -/
@[simp, grind =]
theorem weightedPermLinearMap_apply (R : Type*) [CommSemiring R] {ι : Type*} (π : Perm ι)
    (s : ι → R) (v : ι → R) (j : ι) :
    weightedPermLinearMap R π s v j = s (π.symm j) * v (π.symm j) := by rfl

/-- At `π i`, `weightedPermLinearMap R π s v` reads `s i * v i`. -/
theorem weightedPermLinearMap_apply_perm (R : Type*) [CommSemiring R] {ι : Type*} (π : Perm ι)
    (s : ι → R) (v : ι → R) (i : ι) :
    weightedPermLinearMap R π s v (π i) = s i * v i := by
  simp

/-- `weightedPermLinearMap R π s` sends `Pi.single i c` to `Pi.single (π i) (s i * c)`. -/
@[simp]
theorem weightedPermLinearMap_single (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (π : Perm ι) (s : ι → R) (i : ι) (c : R) :
    weightedPermLinearMap R π s (Pi.single i c) = Pi.single (π i) (s i * c) := by
  ext j
  simp only [weightedPermLinearMap_apply, Pi.single_apply]
  by_cases hj : π.symm j = i
  · have hji : j = π i := (Equiv.symm_apply_eq π).mp hj
    rw [ite_eq_left hj, ite_eq_left hji, hj]
  · have hji : j ≠ π i := fun h ↦ hj ((Equiv.symm_apply_eq π).mpr h)
    rw [ite_eq_right hj, ite_eq_right hji, mul_zero]

/-- On the standard basis `Pi.basisFun R ι` of `ι → R`, `weightedPermLinearMap R π s` sends the
`i`-th basis vector to `s i • Pi.basisFun R ι (π i)`. -/
theorem weightedPermLinearMap_basisFun (R : Type*) [CommSemiring R] {ι : Type*} [Finite ι]
    (π : Perm ι) (s : ι → R) (i : ι) :
    weightedPermLinearMap R π s (Pi.basisFun R ι i) = s i • Pi.basisFun R ι (π i) := by
  classical
  cases nonempty_fintype ι
  rw [Pi.basisFun_apply, Pi.basisFun_apply, weightedPermLinearMap_single]
  ext j
  simp [Pi.single_apply]

end CoordinateWeightedPerm

section JumpWitness

/-- The transposition `Equiv.swap (0 : Fin 3) 1` on `Fin 3` used in the characteristic-two
dimension-jump witness. -/
def signedJumpPerm : Perm (Fin 3) := Equiv.swap 0 1

/-- Explicit definition of `PaperLib.Equiv.Perm.signedJumpPerm`. -/
theorem signedJumpPerm_def : signedJumpPerm = Equiv.swap (0 : Fin 3) 1 := by rfl

/-- Sign assignment `ε : Fin 3 → ℤˣ` with `ε 0 = -1`, `ε 1 = 1`, `ε 2 = 1`. -/
def signedJumpSign : Fin 3 → ℤˣ := fun i ↦ if i = 0 then -1 else 1

/-- Explicit definition of `PaperLib.Equiv.Perm.signedJumpSign`. -/
theorem signedJumpSign_def : signedJumpSign = fun i : Fin 3 ↦ if i = 0 then -1 else 1 := by rfl

/-- The witness sign `signedJumpSign` assigns `-1` to `0 : Fin 3`. -/
@[simp] theorem signedJumpSign_zero : signedJumpSign 0 = -1 := by rfl

/-- The witness sign `signedJumpSign` assigns `1` to `1 : Fin 3`. -/
@[simp] theorem signedJumpSign_one : signedJumpSign 1 = 1 := by rfl

/-- The witness sign `signedJumpSign` assigns `1` to `2 : Fin 3`. -/
@[simp] theorem signedJumpSign_two : signedJumpSign 2 = 1 := by rfl

/-- Cycle transversal `Fin 2 → Fin 3` for `signedJumpPerm = Equiv.swap 0 1`, picking `0` on
`{0, 1}` and `2` on `{2}`. -/
def signedJumpRep : Fin 2 → Fin 3 := fun j ↦ if j = 0 then 0 else 2

/-- Explicit definition of `PaperLib.Equiv.Perm.signedJumpRep`. -/
theorem signedJumpRep_def : signedJumpRep = fun j : Fin 2 ↦ if j = 0 then 0 else 2 := by rfl

/-- The cycle transversal `signedJumpRep` sends `0 : Fin 2` to `0 : Fin 3`. -/
@[simp] theorem signedJumpRep_zero : signedJumpRep 0 = 0 := by rfl

/-- The cycle transversal `signedJumpRep` sends `1 : Fin 2` to `2 : Fin 3`. -/
@[simp] theorem signedJumpRep_one : signedJumpRep 1 = 2 := by rfl

private theorem not_sameCycle_signedJumpPerm_two {x : Fin 3} (hx : (2 : Fin 3) ≠ x) :
    ¬signedJumpPerm.SameCycle 2 x := fun ⟨k, hk⟩ ↦
  hx ((IsFixedPt.perm_zpow (by decide : IsFixedPt signedJumpPerm 2) k) ▸ hk)

/-- `signedJumpRep` picks a unique representative in every cycle of `signedJumpPerm`. -/
theorem existsUnique_sameCycle_signedJumpRep (x : Fin 3) :
    ∃! j : Fin 2, signedJumpPerm.SameCycle (signedJumpRep j) x := by
  fin_cases x <;> dsimp only
  · refine ⟨0, SameCycle.refl _ _, fun j hj ↦ ?_⟩
    fin_cases j <;> [rfl; exact (not_sameCycle_signedJumpPerm_two (by decide) hj).elim]
  · refine ⟨0, ⟨1, by decide⟩, fun j hj ↦ ?_⟩
    fin_cases j <;> [rfl; exact (not_sameCycle_signedJumpPerm_two (by decide) hj).elim]
  · refine ⟨1, SameCycle.refl _ _, fun j hj ↦ ?_⟩
    fin_cases j <;> [exact (not_sameCycle_signedJumpPerm_two (by decide) hj.symm).elim; rfl]

/-- The `2`-cycle `{0, 1}` represented by `signedJumpRep 0 = 0` has negative monodromy `-1`. -/
theorem monodromy_signedJumpRep_zero :
    signedJumpPerm.monodromy signedJumpSign (signedJumpRep 0) = -1 := by
  rw [signedJumpRep_zero, monodromy_eq_prod]
  have hfilter : (Finset.univ.filter fun y : Fin 3 ↦ signedJumpPerm.SameCycle 0 y) = {0, 1} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases y <;> dsimp only
    · simp [SameCycle.refl]
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, by decide⟩⟩
    · exact ⟨fun h ↦ False.elim (not_sameCycle_signedJumpPerm_two (by decide) h.symm),
        fun h ↦ by nomatch h⟩
  rw [hfilter, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), signedJumpSign_zero,
    signedJumpSign_one, mul_one]

/-- The fixed-point cycle `{2}` represented by `signedJumpRep 1 = 2` has positive monodromy `1`. -/
theorem monodromy_signedJumpRep_one :
    signedJumpPerm.monodromy signedJumpSign (signedJumpRep 1) = 1 := by
  rw [signedJumpRep_one]
  exact monodromy_of_isFixedPt signedJumpPerm signedJumpSign (by decide)

/-- The signed permutation linear map on `Fin 3 → R` associated to `π = Equiv.swap 0 1` and signs
`ε 0 = -1`, `ε 1 = 1`, `ε 2 = 1`. -/
def signedJumpLinearMap (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  weightedPermLinearMap R signedJumpPerm (fun i ↦ (signedJumpSign i : R))

/-- Explicit definition of `PaperLib.Equiv.Perm.signedJumpLinearMap`. -/
theorem signedJumpLinearMap_def (R : Type*) [CommRing R] :
    signedJumpLinearMap R =
      weightedPermLinearMap R signedJumpPerm (fun i ↦ (signedJumpSign i : R)) := by rfl

/-- Pointwise evaluation of `PaperLib.Equiv.Perm.signedJumpLinearMap` at coordinate `j`. -/
@[simp, grind =]
theorem signedJumpLinearMap_apply (R : Type*) [CommRing R] (v : Fin 3 → R) (j : Fin 3) :
    signedJumpLinearMap R v j = (signedJumpSign (signedJumpPerm.symm j) : R) *
      v (signedJumpPerm.symm j) := by rfl

/-- Over `ℚ`, the fixed subspace of `signedJumpLinearMap ℚ` on `Fin 3 → ℚ` has dimension
`1`. -/
theorem finrank_fixedSubmodule_signedJumpLinearMap_rat :
    Module.finrank ℚ (signedJumpLinearMap ℚ).fixedSubmodule = 1 := by
  have hfin := PaperLib.Module.Basis.finrank_fixedSubmodule_signedPerm_of_two_ne_zero (K := ℚ)
    (Pi.basisFun ℚ (Fin 3)) signedJumpPerm signedJumpSign (signedJumpLinearMap ℚ)
    (weightedPermLinearMap_basisFun ℚ signedJumpPerm (fun i ↦ (signedJumpSign i : ℚ)))
    signedJumpRep existsUnique_sameCycle_signedJumpRep (by norm_num)
  rw [hfin]
  have huniq :
      Unique {j : Fin 2 // signedJumpPerm.monodromy signedJumpSign (signedJumpRep j) = 1} :=
    { default := ⟨1, monodromy_signedJumpRep_one⟩
      uniq := fun ⟨j, hj⟩ ↦ by
        fin_cases j
        · simp only [Fin.zero_eta] at hj
          rw [monodromy_signedJumpRep_zero] at hj
          exact absurd hj (by decide)
        · rfl }
  exact Nat.card_unique

/-- Over `ZMod 2`, the fixed subspace of `signedJumpLinearMap (ZMod 2)` on `Fin 3 → ZMod 2` jumps
to dimension `2`, acquiring a second invariant line `(1, 1, 0)` on the negative-monodromy cycle. -/
theorem finrank_fixedSubmodule_signedJumpLinearMap_zmod_two :
    Module.finrank (ZMod 2) (signedJumpLinearMap (ZMod 2)).fixedSubmodule = 2 := by
  have hfin := PaperLib.Module.Basis.finrank_fixedSubmodule_signedPerm_of_char_two (K := ZMod 2)
    (Pi.basisFun (ZMod 2) (Fin 3)) signedJumpPerm signedJumpSign (signedJumpLinearMap (ZMod 2))
    (weightedPermLinearMap_basisFun (ZMod 2) signedJumpPerm
      (fun i ↦ (signedJumpSign i : ZMod 2)))
    signedJumpRep existsUnique_sameCycle_signedJumpRep
  rw [hfin, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Characteristic-two dimension-jump witness.** There exist a permutation `π` of `Fin 3` and
integral signs `ε : Fin 3 → ℤˣ` whose induced signed permutation linear endomorphism has
fixed-subspace dimension `1` over `ℚ` and `2` over `ZMod 2`. -/
theorem exists_signedPerm_finrank_jump_char_two :
    ∃ (π : Perm (Fin 3)) (ε : Fin 3 → ℤˣ),
      Module.finrank ℚ
          (weightedPermLinearMap ℚ π (fun i ↦ (ε i : ℚ))).fixedSubmodule = 1 ∧
        Module.finrank (ZMod 2)
          (weightedPermLinearMap (ZMod 2) π (fun i ↦ (ε i : ZMod 2))).fixedSubmodule = 2 :=
  ⟨signedJumpPerm, signedJumpSign, finrank_fixedSubmodule_signedJumpLinearMap_rat,
    finrank_fixedSubmodule_signedJumpLinearMap_zmod_two⟩

end JumpWitness

end PaperLib.Equiv.Perm
