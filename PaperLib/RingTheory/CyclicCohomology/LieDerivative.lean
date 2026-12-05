module

public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.RingTheory.CyclicCohomology.Cohomology
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Periodic

import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Cochain Lie Derivatives and Inner-Derivation Homotopy

For an associative `R`-algebra `A`, an `R`-module `M`, and a derivation `D ∈ Der_R(A)`
(`TauCeti.derivationLieAlgebra R A`), differentiating multilinear cochains slot-by-slot defines the
cochain Lie derivative `L_D` (`TauCeti.cochainLieDeriv`). This module proves equivariance of `L_D`
with respect to `λ`, `N`, `b'`, `b`, `s`, and `B`, descends `L_D` to `HH^n`, `HC^n`, and
`HP_norm^i`, constructs the inner contraction `ι_z` (`TauCeti.cochainInnerContraction`), proves the
inner Cartan homotopy formula and triviality of inner derivations on `HH^n` and `HC^n`, and exhibits
an outer separation witness via `d/dX` on `HC⁰(R[X]; R)`.

## Main declarations

* `TauCeti.cochainSlotMap`, `TauCeti.cochainLieDeriv`, `TauCeti.cyclicLieDeriv`,
  `TauCeti.normalizedLieDeriv`, `TauCeti.normalizedMixedLieDeriv`,
  `TauCeti.normalizedPeriodicLieDeriv`.
* `TauCeti.hochschildCohomology.lieDeriv`, `TauCeti.cyclicCohomology.lieDeriv`,
  `TauCeti.normalizedPeriodicCohomology.lieDeriv`.
* `TauCeti.cochainInnerContraction`,
  `TauCeti.cochainInnerContraction_hochschildCoboundary_zero`,
  `TauCeti.hochschildCoboundary_cochainInnerContraction_add`,
  `TauCeti.hochschildCohomology.lieDeriv_innerDerivation_eq_zero`,
  `TauCeti.cyclicCohomology.lieDeriv_innerDerivation_eq_zero`.
* `TauCeti.polynomialDerivativeLie`,
  `TauCeti.cyclicCohomology.lieDeriv_polynomialDerivativeLie_zero_ne_zero`,
  `TauCeti.cyclicCohomology.lieDeriv_polynomialDerivative_rat_zero_ne_zero`.
-/

public section
open Function
namespace TauCeti

/-! ### Slot-wise Lie derivative on multilinear cochains -/

section LieDeriv
section SlotMap
variable {R A M : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid M]
  [Module R M]

/-- Slot-wise action of an `R`-linear endomorphism `f` on the `i`-th argument of an
`(n + 1)`-multilinear cochain. -/
def cochainSlotMap (f : Module.End R A) (n : ℕ) (i : Fin (n + 1)) :
    Module.End R ((Fin (n + 1) → A) →ₘₗ[R] M) :=
  MultilinearMap.compLinearMapₗ (update (fun _ : Fin (n + 1) ↦ LinearMap.id) i f)

/-- Definitional equation for `cochainSlotMap`. -/
theorem cochainSlotMap_def (f : Module.End R A) (n : ℕ) (i : Fin (n + 1)) :
    cochainSlotMap (M := M) f n i =
      MultilinearMap.compLinearMapₗ (update (fun _ : Fin (n + 1) ↦ LinearMap.id) i f) := (rfl)

/-- Evaluation formula for `cochainSlotMap` on an `(n + 1)`-tuple `a`. -/
@[simp, grind =]
theorem cochainSlotMap_apply (f : Module.End R A) (n : ℕ) (i : Fin (n + 1))
    (φ : (Fin (n + 1) → A) →ₘₗ[R] M) (a : Fin (n + 1) → A) :
    cochainSlotMap f n i φ a = φ (update a i (f (a i))) := by
  simp only [cochainSlotMap_def, MultilinearMap.compLinearMapₗ_apply,
    MultilinearMap.compLinearMap_apply]
  congr 1; ext k; rcases eq_or_ne k i with rfl | hki; · simp
  simp [update_of_ne hki]
end SlotMap

section AddCommMonoid
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommMonoid M] [Module R M]
  (D : derivationLieAlgebra R A)

/-- The cochain Lie derivative `L_D` of `D ∈ Der_R(A)` on `(n + 1)`-multilinear cochains. -/
def cochainLieDeriv (n : ℕ) :
    Module.End R (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :=
  ∑ i : Fin (n + 1), cochainSlotMap (D : Module.End R A) n i

/-- Definitional equation for `cochainLieDeriv`. -/
theorem cochainLieDeriv_def (n : ℕ) :
    cochainLieDeriv (M := M) D n =
      ∑ i : Fin (n + 1), cochainSlotMap (D : Module.End R A) n i := (rfl)

/-- Evaluation formula for `cochainLieDeriv` as a sum over all `n + 1` slots. -/
@[simp, grind =]
theorem cochainLieDeriv_apply (n : ℕ)
    (φ : (Fin (n + 1) → A) →ₘₗ[R] M) (a : Fin (n + 1) → A) :
    cochainLieDeriv D n φ a =
      ∑ i : Fin (n + 1), φ (update a i ((D : Module.End R A) (a i))) := by
  simp [cochainLieDeriv_def, LinearMap.sum_apply, cochainSlotMap_apply]
end AddCommMonoid

section NonUnitalNonAssoc
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup M] [Module R M]
  (D : derivationLieAlgebra R A)

/-- The cochain Lie derivative commutes with the signed cyclic rotation operator `λ`. -/
theorem cochainLieDeriv_cyclicOperator (n : ℕ)
    (φ : (Fin (n + 1) → A) →ₘₗ[R] M) :
    cochainLieDeriv D n (cyclicOperator R A M n φ) =
      cyclicOperator R A M n (cochainLieDeriv D n φ) := by
  ext a; simp only [cochainLieDeriv_apply, cyclicOperator_apply, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (finRotate (n + 1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_apply, Equiv.symm_apply_apply]; congr 2
  exact update_comp_equiv a (finRotate (n + 1)).symm i ((D : Module.End R A) (a i))

private theorem commute_cochainLieDeriv_cyclicOperator (n : ℕ) :
    Commute (cochainLieDeriv (M := M) D n) (cyclicOperator R A M n) :=
  LinearMap.ext (cochainLieDeriv_cyclicOperator D n)

/-- The cochain Lie derivative commutes with the cyclic norm `N = ∑_{k=0}^n λ^k`. -/
theorem cochainLieDeriv_cyclicNorm (n : ℕ)
    (φ : (Fin (n + 1) → A) →ₘₗ[R] M) :
    cochainLieDeriv D n (cyclicNorm R A M n φ) = cyclicNorm R A M n (cochainLieDeriv D n φ) := by
  have hc : Commute (cochainLieDeriv (M := M) D n) (cyclicNorm R A M n) := by
    rw [cyclicNorm_def]
    exact Commute.sum_right _ _ _ fun k _ ↦ (commute_cochainLieDeriv_cyclicOperator D n).pow_right k
  exact LinearMap.congr_fun hc.eq φ

/-- The cochain Lie derivative preserves cyclic cochains. -/
theorem cochainLieDeriv_mem_cyclicCochains (n : ℕ)
    {φ : (Fin (n + 1) → A) →ₘₗ[R] M} (hφ : φ ∈ cyclicCochains R A M n) :
    cochainLieDeriv D n φ ∈ cyclicCochains R A M n := by
  rw [mem_cyclicCochains_iff_cyclicOperator_apply_eq_self] at hφ ⊢
  rw [← cochainLieDeriv_cyclicOperator, hφ]

private theorem cochainLieDeriv_coface_zero (n : ℕ)
    (φ : (Fin (n + 1) → A) →ₘₗ[R] M) :
    cochainLieDeriv D (n + 1) (hochschildCoface R A M 0 φ) =
      hochschildCoface R A M 0 (cochainLieDeriv D n φ) := by
  ext a
  obtain ⟨x₀, t, rfl⟩ : ∃ x₀ t, a = Fin.cons x₀ t := ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
  obtain ⟨x₁, b, rfl⟩ : ∃ x₁ b, t = Fin.cons x₁ b := ⟨t 0, Fin.tail t, (Fin.cons_self_tail t).symm⟩
  have hf₀ (u v : A) (c : Fin n → A) :
      hochschildFace 0 (Fin.cons u (Fin.cons v c)) = Fin.cons (u * v) c := by
    rw [← Fin.castSucc_zero, hochschildFace_castSucc, Fin.castSucc_zero,
      Fin.contractNth_zero_cons, Fin.cons_zero, Fin.tail_cons]
  simp only [cochainLieDeriv_apply, hochschildCoface_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hf₀, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update, hf₀,
    derivationLieAlgebra.leibniz, ← add_assoc]
  congr 1; exact (φ.cons_add b _ _).symm

/-- The cochain Lie derivative commutes with every Hochschild coface `δ_i`. -/
theorem cochainLieDeriv_hochschildCoface (n : ℕ)
    (i : Fin (n + 2)) (φ : (Fin (n + 1) → A) →ₘₗ[R] M) :
    cochainLieDeriv D (n + 1) (hochschildCoface R A M i φ) =
      hochschildCoface R A M i (cochainLieDeriv D n φ) := by
  rcases i with ⟨k, hk⟩
  have hpow : (cyclicOperator R A M (n + 1) ^ (n + 2 - k)) *
      (cyclicOperator R A M (n + 1) ^ k) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hk.le, cyclicOperator_pow_eq_one]
  have h₁ := ((commute_cochainLieDeriv_cyclicOperator (M := M) D (n + 1)).pow_right k).eq
  have h₀ := ((commute_cochainLieDeriv_cyclicOperator (M := M) D n).pow_right k).eq
  have key : (cyclicOperator R A M (n + 1) ^ k)
      (cochainLieDeriv D (n + 1) (hochschildCoface R A M ⟨k, hk⟩ φ)) =
      (cyclicOperator R A M (n + 1) ^ k)
        (hochschildCoface R A M ⟨k, hk⟩ (cochainLieDeriv D n φ)) := by
    rw [← _root_.mul_apply_eq_comp, ← h₁, _root_.mul_apply_eq_comp,
      cyclicOperator_pow_hochschildCoface, map_zsmul, cochainLieDeriv_coface_zero,
      ← _root_.mul_apply_eq_comp (cochainLieDeriv D n), h₀, _root_.mul_apply_eq_comp,
      ← cyclicOperator_pow_hochschildCoface]
  have h := congrArg (cyclicOperator R A M (n + 1) ^ (n + 2 - k)) key
  rwa [← _root_.mul_apply_eq_comp (cyclicOperator R A M (n + 1) ^ (n + 2 - k)),
    ← _root_.mul_apply_eq_comp (cyclicOperator R A M (n + 1) ^ (n + 2 - k)), hpow,
    _root_.one_apply_eq_self, _root_.one_apply_eq_self] at h

/-- The cochain Lie derivative commutes with the bar coboundary `b'`. -/
theorem cochainLieDeriv_barCoboundary (n : ℕ)
    (φ : (Fin (n + 1) → A) →ₘₗ[R] M) :
    cochainLieDeriv D (n + 1) (barCoboundary R A M n φ) =
      barCoboundary R A M n (cochainLieDeriv D n φ) := by
  have hb (ψ : (Fin (n + 1) → A) →ₘₗ[R] M) : barCoboundary R A M n ψ =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • hochschildCoface R A M i.castSucc ψ := by ext; simp
  rw [hb, hb, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, cochainLieDeriv_hochschildCoface]

/-- The cochain Lie derivative commutes with the Hochschild coboundary `b`. -/
theorem cochainLieDeriv_hochschildCoboundary (n : ℕ)
    (φ : (Fin (n + 1) → A) →ₘₗ[R] M) :
    cochainLieDeriv D (n + 1) (hochschildCoboundary R A M n φ) =
      hochschildCoboundary R A M n (cochainLieDeriv D n φ) := by
  rw [hochschildCoboundary_eq_barCoboundary_add, hochschildCoboundary_eq_barCoboundary_add,
    map_add, map_zsmul, cochainLieDeriv_barCoboundary, cochainLieDeriv_hochschildCoface]

/-- The `R`-linear Lie derivative induced by `D ∈ Der_R(A)` on `C_λ^n(A; M)`. -/
def cyclicLieDeriv (n : ℕ) : Module.End R (cyclicCochains R A M n) :=
  (cochainLieDeriv D n).restrict fun _ ↦ cochainLieDeriv_mem_cyclicCochains D n

/-- Definitional equation for `cyclicLieDeriv`. -/
theorem cyclicLieDeriv_def (n : ℕ) : cyclicLieDeriv (M := M) D n =
    (cochainLieDeriv D n).restrict fun _ ↦ cochainLieDeriv_mem_cyclicCochains D n := (rfl)

/-- Coercing `cyclicLieDeriv D n φ` to a multilinear cochain yields `cochainLieDeriv D n φ`. -/
@[simp, grind =]
theorem coe_cyclicLieDeriv_apply (n : ℕ)
    (φ : cyclicCochains R A M n) :
    (cyclicLieDeriv D n φ : (Fin (n + 1) → A) →ₘₗ[R] M) = cochainLieDeriv D n φ := (rfl)

/-- The cyclic Lie derivative preserves cyclic cocycles. -/
theorem cyclicLieDeriv_mem_cyclicCocycles (n : ℕ)
    {φ : cyclicCochains R A M n} (hφ : φ ∈ cyclicCocycles R A M n) :
    cyclicLieDeriv D n φ ∈ cyclicCocycles R A M n := by
  rw [mem_cyclicCocycles_iff] at hφ ⊢
  rw [coe_cyclicLieDeriv_apply, ← cochainLieDeriv_hochschildCoboundary, hφ, map_zero]

private theorem cyclicLieDeriv_mem_cyclicCoboundaries (n : ℕ)
    {φ : cyclicCochains R A M n} (hφ : φ ∈ cyclicCoboundaries R A M n) :
    cyclicLieDeriv D n φ ∈ cyclicCoboundaries R A M n := by
  cases n with
  | zero => rw [cyclicCoboundaries_zero, Submodule.mem_bot] at hφ ⊢; rw [hφ, map_zero]
  | succ n =>
    obtain ⟨ψ, rfl⟩ := (mem_cyclicCoboundaries_succ_iff R A M).1 hφ
    exact (mem_cyclicCoboundaries_succ_iff R A M).2 ⟨cyclicLieDeriv D n ψ,
      Subtype.ext (by simpa using (cochainLieDeriv_hochschildCoboundary D n ψ.1).symm)⟩
end NonUnitalNonAssoc

section UnitalNormalizedMonoid
variable {R A M : Type*} [CommRing R] [NonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommMonoid M] [Module R M]
  (D : derivationLieAlgebra R A)

/-- When `A` is unital, `cochainLieDeriv` preserves normalized Hochschild cochains. -/
theorem cochainLieDeriv_mem_normalizedHochschildCochains (n : ℕ)
    {φ : (Fin (n + 1) → A) →ₘₗ[R] M} (hφ : φ ∈ normalizedHochschildCochains R A M n) :
    cochainLieDeriv D n φ ∈ normalizedHochschildCochains R A M n := by
  rw [mem_normalizedHochschildCochains_iff] at hφ ⊢
  intro a k hk ha; rw [cochainLieDeriv_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_ne i k with rfl | hik
  · rw [ha, derivationLieAlgebra.apply_one_eq_zero, φ.map_update_zero]
  · exact hφ _ k hk (by rw [update_of_ne hik.symm, ha])

/-- The `R`-linear Lie derivative induced by `D ∈ Der_R(A)` on `C_norm^n(A; M)`. -/
def normalizedLieDeriv (n : ℕ) :
    Module.End R (normalizedHochschildCochains R A M n) :=
  (cochainLieDeriv D n).restrict fun _ ↦ cochainLieDeriv_mem_normalizedHochschildCochains D n

/-- Definitional equation for `normalizedLieDeriv`. -/
theorem normalizedLieDeriv_def (n : ℕ) :
    normalizedLieDeriv (M := M) D n = (cochainLieDeriv D n).restrict
      fun _ ↦ cochainLieDeriv_mem_normalizedHochschildCochains D n := (rfl)

/-- Coercing `normalizedLieDeriv D n φ` to a multilinear cochain yields `cochainLieDeriv D n φ`. -/
@[simp, grind =]
theorem coe_normalizedLieDeriv_apply (n : ℕ)
    (φ : normalizedHochschildCochains R A M n) :
    (normalizedLieDeriv D n φ : (Fin (n + 1) → A) →ₘₗ[R] M) = cochainLieDeriv D n φ := (rfl)

/-- Componentwise `R`-linear Lie derivative on `Π₀ n, normalizedHochschildCochains R A M n`. -/
def normalizedMixedLieDeriv :
    Module.End R (Π₀ n, normalizedHochschildCochains R A M n) :=
  DFinsupp.mapRange.linearMap fun n ↦ normalizedLieDeriv D n

/-- Definitional equation for `normalizedMixedLieDeriv`. -/
theorem normalizedMixedLieDeriv_def :
    normalizedMixedLieDeriv (M := M) D =
      DFinsupp.mapRange.linearMap fun n ↦ normalizedLieDeriv D n := (rfl)

/-- Evaluating `normalizedMixedLieDeriv D φ` in degree `n` gives `normalizedLieDeriv D n (φ n)`. -/
@[simp, grind =]
theorem normalizedMixedLieDeriv_apply
    (φ : Π₀ n, normalizedHochschildCochains R A M n) (n : ℕ) :
    normalizedMixedLieDeriv D φ n = normalizedLieDeriv D n (φ n) := by
  simp [normalizedMixedLieDeriv]

/-- Componentwise `R`-linear Lie derivative on normalized periodic cochains of parity `i`. -/
def normalizedPeriodicLieDeriv (i : ZMod 2) :
    Module.End R (normalizedPeriodicCochains R A M i) :=
  DFinsupp.mapRange.linearMap fun n : {n : ℕ // (n : ZMod 2) = i} ↦ normalizedLieDeriv D n.1

/-- Definitional equation for `normalizedPeriodicLieDeriv`. -/
theorem normalizedPeriodicLieDeriv_def (i : ZMod 2) :
    normalizedPeriodicLieDeriv (M := M) D i = DFinsupp.mapRange.linearMap
      fun n : {n : ℕ // (n : ZMod 2) = i} ↦ normalizedLieDeriv D n.1 := (rfl)

/-- Evaluating `normalizedPeriodicLieDeriv D i φ` at `n` gives `normalizedLieDeriv D n.1 (φ n)`. -/
@[simp, grind =]
theorem normalizedPeriodicLieDeriv_apply (i : ZMod 2)
    (φ : normalizedPeriodicCochains R A M i) (n : {n : ℕ // (n : ZMod 2) = i}) :
    normalizedPeriodicLieDeriv D i φ n = normalizedLieDeriv D n.1 (φ n) := by
  simp [normalizedPeriodicLieDeriv]

/-- Inclusion of parity-`i` periodic cochains intertwines `normalizedPeriodicLieDeriv` with
`normalizedMixedLieDeriv`. -/
@[simp]
theorem normalizedPeriodicCochainsι_normalizedPeriodicLieDeriv
    (i : ZMod 2) (φ : normalizedPeriodicCochains R A M i) :
    normalizedPeriodicCochainsι R A M i (normalizedPeriodicLieDeriv D i φ) =
      normalizedMixedLieDeriv D (normalizedPeriodicCochainsι R A M i φ) := by
  ext m : 1; by_cases hm : (m : ZMod 2) = i <;> simp [hm]
end UnitalNormalizedMonoid

section UnitalNonAssoc
variable {R A M : Type*} [CommRing R] [NonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup M] [Module R M]
  (D : derivationLieAlgebra R A)

/-- When `A` is unital, the cochain Lie derivative commutes with the bar contraction `s`. -/
theorem cochainLieDeriv_barContraction (n : ℕ)
    (φ : (Fin (n + 2) → A) →ₘₗ[R] M) :
    cochainLieDeriv D n (barContraction R A M n φ) =
      barContraction R A M n (cochainLieDeriv D (n + 1) φ) := by
  ext a; simp only [cochainLieDeriv_apply, barContraction_apply]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, derivationLieAlgebra.apply_one_eq_zero,
    Fin.update_cons_zero, ← Fin.cons_update]
  rw [φ.map_coord_zero 0 rfl, zero_add]

/-- When `A` is unital, the cochain Lie derivative commutes with Connes' operator `B`. -/
theorem cochainLieDeriv_connesB (n : ℕ)
    (φ : (Fin (n + 2) → A) →ₘₗ[R] M) :
    cochainLieDeriv D n (connesB R A M n φ) = connesB R A M n (cochainLieDeriv D (n + 1) φ) := by
  rw [connesB_apply, connesB_apply, cochainLieDeriv_cyclicNorm, cochainLieDeriv_barContraction,
    map_sub, cochainLieDeriv_cyclicOperator]

private theorem normalizedMixedLieDeriv_differential
    (φ : Π₀ n, normalizedHochschildCochains R A M n) :
    normalizedMixedLieDeriv D (normalizedMixedDifferential R A M φ) =
      normalizedMixedDifferential R A M (normalizedMixedLieDeriv D φ) := by
  ext (_ | n) : 1 <;> apply Subtype.ext <;>
    simp [normalizedMixedDifferential_apply_zero, normalizedMixedDifferential_apply_succ,
      cochainLieDeriv_hochschildCoboundary, cochainLieDeriv_connesB]

private theorem normalizedPeriodicLieDeriv_differential
    (i j : ZMod 2) (φ : normalizedPeriodicCochains R A M i) :
    normalizedPeriodicLieDeriv D j (normalizedPeriodicDifferential R A M i j φ) =
      normalizedPeriodicDifferential R A M i j (normalizedPeriodicLieDeriv D i φ) := by
  ext ⟨m, hm⟩ : 1
  simp [normalizedPeriodicDifferential_apply, ← normalizedMixedLieDeriv_differential]
end UnitalNonAssoc

section HochschildCohomology
variable {R A : Type*} (M : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]

variable {M} in
/-- The cochain Lie derivative preserves Hochschild cocycles. -/
theorem cochainLieDeriv_mem_hochschildCocycles (D : derivationLieAlgebra R A) (n : ℕ)
    {φ : (Fin (n + 1) → A) →ₘₗ[R] M} (hφ : φ ∈ hochschildCocycles R A M n) :
    cochainLieDeriv D n φ ∈ hochschildCocycles R A M n := by
  rw [mem_hochschildCocycles_iff] at hφ ⊢; rw [← cochainLieDeriv_hochschildCoboundary, hφ, map_zero]

variable {M} in
private theorem cochainLieDeriv_mem_hochschildCoboundaries (D : derivationLieAlgebra R A) (n : ℕ)
    {φ : (Fin (n + 1) → A) →ₘₗ[R] M} (hφ : φ ∈ hochschildCoboundaries R A M n) :
    cochainLieDeriv D n φ ∈ hochschildCoboundaries R A M n := by
  cases n with
  | zero => rw [hochschildCoboundaries_zero, Submodule.mem_bot] at hφ ⊢; rw [hφ, map_zero]
  | succ n =>
    obtain ⟨ψ, rfl⟩ := mem_hochschildCoboundaries_succ_iff.1 hφ
    exact mem_hochschildCoboundaries_succ_iff.2
      ⟨cochainLieDeriv D n ψ, (cochainLieDeriv_hochschildCoboundary D n ψ).symm⟩

/-- The `R`-linear Lie derivative induced by `D ∈ Der_R(A)` on `HH^n(A, Hom_R(A, M))`. -/
noncomputable def hochschildCohomology.lieDeriv (D : derivationLieAlgebra R A) (n : ℕ) :
    Module.End R (hochschildCohomology R A M n) :=
  hochschildCohomology.desc n (hochschildCohomology.mk R A M n ∘ₗ
    (cochainLieDeriv D n).restrict fun _ ↦ cochainLieDeriv_mem_hochschildCocycles D n)
    fun _ hφ ↦ (hochschildCohomology.mk_eq_zero_iff R A M n _).2
      (cochainLieDeriv_mem_hochschildCoboundaries D n hφ)

/-- Action of `hochschildCohomology.lieDeriv` on a cocycle class `mk R A M n φ`. -/
@[simp, grind =]
theorem hochschildCohomology.lieDeriv_mk (D : derivationLieAlgebra R A) {n : ℕ}
    (φ : hochschildCocycles R A M n) :
    hochschildCohomology.lieDeriv M D n (hochschildCohomology.mk R A M n φ) =
      hochschildCohomology.mk R A M n
        ⟨cochainLieDeriv D n φ, cochainLieDeriv_mem_hochschildCocycles D n φ.2⟩ :=
  hochschildCohomology.desc_mk _ _ _ φ
end HochschildCohomology

section CyclicCohomology
variable {R A : Type*} (M : Type*) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- The `R`-linear Lie derivative induced by `D ∈ Der_R(A)` on cyclic cohomology `HC^n(A; M)`. -/
noncomputable def cyclicCohomology.lieDeriv (D : derivationLieAlgebra R A) (n : ℕ) :
    Module.End R (cyclicCohomology R A M n) :=
  cyclicCohomology.desc n (cyclicCohomology.mk R A M n ∘ₗ
    (cyclicLieDeriv D n).restrict fun _ ↦ cyclicLieDeriv_mem_cyclicCocycles D n)
    fun _ hφ ↦ (cyclicCohomology.mk_eq_zero_iff R A M n _).2
      (cyclicLieDeriv_mem_cyclicCoboundaries D n hφ)

/-- Action of `cyclicCohomology.lieDeriv` on a cyclic cocycle class `mk R A M n φ`. -/
@[simp, grind =]
theorem cyclicCohomology.lieDeriv_mk (D : derivationLieAlgebra R A) {n : ℕ}
    (φ : cyclicCocycles R A M n) :
    cyclicCohomology.lieDeriv M D n (cyclicCohomology.mk R A M n φ) =
      cyclicCohomology.mk R A M n
        ⟨cyclicLieDeriv D n φ, cyclicLieDeriv_mem_cyclicCocycles D n φ.2⟩ :=
  cyclicCohomology.desc_mk _ _ _ φ
end CyclicCohomology

section PeriodicCohomology
variable {R A : Type*} (M : Type*) [CommRing R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]

variable {M} in
/-- The periodic Lie derivative preserves normalized periodic cocycles. -/
theorem normalizedPeriodicLieDeriv_mem_normalizedPeriodicCocycles
    (D : derivationLieAlgebra R A) (i : ZMod 2)
    {φ : normalizedPeriodicCochains R A M i} (hφ : φ ∈ normalizedPeriodicCocycles R A M i) :
    normalizedPeriodicLieDeriv D i φ ∈ normalizedPeriodicCocycles R A M i := by
  rw [mem_normalizedPeriodicCocycles_iff] at hφ ⊢
  rw [← normalizedPeriodicLieDeriv_differential, hφ, map_zero]

/-- The `R`-linear Lie derivative induced by `D ∈ Der_R(A)` on `HP_norm^i(A; M)`. -/
noncomputable def normalizedPeriodicCohomology.lieDeriv (D : derivationLieAlgebra R A)
    (i : ZMod 2) : Module.End R (normalizedPeriodicCohomology R A M i) :=
  (normalizedPeriodicCohomology.mk R A M i).liftOfSurjective
    (normalizedPeriodicCohomology.mk_surjective i)
    ⟨normalizedPeriodicCohomology.mk R A M i ∘ₗ (normalizedPeriodicLieDeriv D i).restrict
        (fun _ ↦ normalizedPeriodicLieDeriv_mem_normalizedPeriodicCocycles D i),
      fun φ hφ ↦ by
        obtain ⟨ψ, hψ⟩ := (normalizedPeriodicCohomology.mk_eq_zero_iff φ).1 (LinearMap.mem_ker.1 hφ)
        exact LinearMap.mem_ker.2 <| (normalizedPeriodicCohomology.mk_eq_zero_iff _).2
          ⟨normalizedPeriodicLieDeriv D (i + 1) ψ,
            by rw [← normalizedPeriodicLieDeriv_differential, hψ]; rfl⟩⟩

/-- Action of `normalizedPeriodicCohomology.lieDeriv` on a periodic cocycle class
`mk R A M i φ`. -/
@[simp, grind =]
theorem normalizedPeriodicCohomology.lieDeriv_mk (D : derivationLieAlgebra R A) {i : ZMod 2}
    (φ : normalizedPeriodicCocycles R A M i) :
    normalizedPeriodicCohomology.lieDeriv M D i (normalizedPeriodicCohomology.mk R A M i φ) =
      normalizedPeriodicCohomology.mk R A M i ⟨normalizedPeriodicLieDeriv D i φ,
        normalizedPeriodicLieDeriv_mem_normalizedPeriodicCocycles D i φ.2⟩ :=
  LinearMap.equivOfSurjective_apply _ _
end PeriodicCohomology
end LieDeriv

/-! ### Inner contraction and the inner Cartan identity -/

section InnerContraction
section NatTuple
variable {B : Type*}
private def nIns (p : ℕ) (z : B) (b : ℕ → B) (k : ℕ) : B :=
  if k < p then b k else if k = p then z else b (k - 1)

private def nRot (n : ℕ) (b : ℕ → B) (k : ℕ) : B := if k = 0 then b n else b (k - 1)

private def nCon [Mul B] (i : ℕ) (b : ℕ → B) (k : ℕ) : B :=
  if k < i then b k else if k = i then b k * b (k + 1) else b (k + 1)

private theorem ins_val {m : ℕ} (p : Fin (m + 1)) (z : B) (b : ℕ → B) :
    p.insertNth z (fun k : Fin m ↦ b k) = fun k : Fin (m + 1) ↦ nIns p z b k := by
  funext k; rcases lt_trichotomy k p with h | rfl | h
  · rw [Fin.insertNth_apply_below h]; simp [nIns, Fin.lt_def.1 h]
  · simp [nIns]
  · rw [Fin.insertNth_apply_above h]
    have hk₁ : ¬(k : ℕ) < (p : ℕ) := not_lt.2 (Fin.lt_def.1 h).le
    have hk₂ : (k : ℕ) ≠ (p : ℕ) := (Fin.lt_def.1 h).ne'
    cases k using Fin.cases with
    | zero => exact absurd h (not_lt.2 (Fin.zero_le p))
    | succ u => rw [Fin.val_succ] at hk₁ hk₂ ⊢; simp [nIns, hk₁, hk₂]

private theorem rot_val {m : ℕ} (b : ℕ → B) :
    (fun k : Fin (m + 1) ↦ b k) ∘ (finRotate (m + 1)).symm = fun k : Fin (m + 1) ↦ nRot m b k := by
  funext k; cases k using Fin.cases with
  | zero => rw [comp_apply, Fin.finRotate_symm_zero]; simp [nRot]
  | succ u => rw [comp_apply, Fin.finRotate_symm_succ]; simp [nRot]

private theorem nIns_one_nRot {n : ℕ} (z : B) (b : ℕ → B) {k : ℕ} (hk : k ≤ n + 1) :
    nIns 1 z (nRot n b) k = nRot (n + 1) (nRot (n + 1) (nIns (n + 1) z b)) k := by
  rcases k with _ | _ | k <;> simp only [nIns, nRot] <;> split_ifs <;> first | omega | simp_all

private theorem nIns_succ_nRot {n j : ℕ} (hj : j < n) (z : B) (b : ℕ → B) {k : ℕ} (hk : k ≤ n + 1) :
    nIns (j + 2) z (nRot n b) k = nRot (n + 1) (nIns (j + 1) z b) k := by
  rcases k with _ | k <;> simp only [nIns, nRot] <;> split_ifs <;> first | omega | simp_all

private theorem face_cast_val [Mul B] {m : ℕ} (j : Fin (m + 1)) (b : ℕ → B) :
    hochschildFace j.castSucc (fun k : Fin (m + 2) ↦ b k) = fun k : Fin (m + 1) ↦ nCon j b k := by
  rw [hochschildFace_castSucc]; funext k; simp [Fin.contractNth, nCon]

private theorem face_last_val [Mul B] {m : ℕ} (b : ℕ → B) :
    hochschildFace (Fin.last (m + 1)) (fun k : Fin (m + 2) ↦ b k) =
      fun k : Fin (m + 1) ↦ nCon 0 (nRot (m + 1) b) k := by
  rw [hochschildFace_last]; funext k; cases k using Fin.cases <;> simp [nCon, nRot]

private theorem nCon_zero_last [Mul B] {n : ℕ} (z : B) (b : ℕ → B) {k : ℕ} (hk : k ≤ n + 1) :
    nCon 0 (nRot (n + 2) (nIns (n + 2) z b)) k = if k = 0 then z * b 0 else b k := by
  rcases k with _ | k <;> simp only [nCon, nRot, nIns] <;> split_ifs <;> first | omega | simp_all

private theorem nCon_succ_same [Mul B] {j : ℕ} (z : B) (b : ℕ → B) (k : ℕ) :
    nCon (j + 1) (nIns (j + 1) z b) k = if k = j + 1 then z * b (j + 1) else b k := by
  simp only [nCon, nIns]; split_ifs <;> first | omega | simp_all

private theorem nCon_succ_lt [Mul B] {q u : ℕ} (hqu : q < u) (z : B) (b : ℕ → B) (k : ℕ) :
    nCon (u + 1) (nIns (q + 1) z b) k = nIns (q + 1) z (nCon u b) k := by
  rcases k with _ | k <;> simp only [nCon, nIns] <;> split_ifs <;> first | omega | simp_all

private theorem nCon_zero_lt [Mul B] {n q : ℕ} (hq : q < n + 1) (z : B) (b : ℕ → B)
    {k : ℕ} (hk : k ≤ n + 1) :
    nCon 0 (nRot (n + 2) (nIns (q + 1) z b)) k = nIns (q + 1) z (nCon 0 (nRot (n + 1) b)) k := by
  rcases k with _ | k <;> simp only [nCon, nRot, nIns] <;> split_ifs <;> first | omega | simp_all

private theorem nCon_ge [Mul B] {u q : ℕ} (huq : u ≤ q) (z : B) (b : ℕ → B) (k : ℕ) :
    nCon u (nIns (q + 2) z b) k = nIns (q + 1) z (nCon u b) k := by
  rcases k with _ | k <;> simp only [nCon, nIns] <;> split_ifs <;> first | omega | simp_all
end NatTuple

section Def
variable {R A M : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommGroup M] [Module R M]

/-- The inner contraction `ι_z : C^{n+1}(A; M) →ₗ[R] C^n(A; M)` inserting `z` at slots `≥ 1`. -/
def cochainInnerContraction (z : A) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • (LinearMap.applyₗ z ∘ₗ
    (MultilinearMap.curryMidLinearEquiv (RingHom.id R)
      (fun _ : Fin (n + 2) ↦ A) M j.succ).toLinearMap)

/-- Definitional equation for `cochainInnerContraction`. -/
theorem cochainInnerContraction_def (z : A) (n : ℕ) :
    cochainInnerContraction (R := R) (M := M) z n = ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
      (LinearMap.applyₗ z ∘ₗ
        (MultilinearMap.curryMidLinearEquiv (RingHom.id R)
          (fun _ : Fin (n + 2) ↦ A) M j.succ).toLinearMap) :=
  (rfl)

/-- Evaluation formula for `cochainInnerContraction` inserting `z` at slots `≥ 1`. -/
@[simp, grind =]
theorem cochainInnerContraction_apply (z : A) (n : ℕ)
    (φ : (Fin (n + 2) → A) →ₘₗ[R] M) (a : Fin (n + 1) → A) :
    cochainInnerContraction z n φ a =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • φ (j.succ.insertNth z a) := by
  simp [cochainInnerContraction_def]

/-- The inner contraction `ι_z` maps cyclic `(n + 1)`-cochains into cyclic `n`-cochains. -/
theorem cochainInnerContraction_mem_cyclicCochains (z : A) (n : ℕ)
    {φ : (Fin (n + 2) → A) →ₘₗ[R] M} (hφ : φ ∈ cyclicCochains R A M (n + 1)) :
    cochainInnerContraction z n φ ∈ cyclicCochains R A M n := by
  rw [mem_cyclicCochains_iff] at hφ ⊢; intro a
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin (n + 1) ↦ b k := hb.symm
  rw [cochainInnerContraction_apply, cochainInnerContraction_apply, Finset.smul_sum,
    Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := n)]
  have hzero : (0 : Fin (n + 1)).succ.insertNth z
      ((fun k : Fin (n + 1) ↦ b k) ∘ (finRotate (n + 1)).symm) =
      (((Fin.last n).succ.insertNth z (fun k : Fin (n + 1) ↦ b k) ∘
        (finRotate (n + 2)).symm) ∘ (finRotate (n + 2)).symm) := by
    rw [rot_val, ins_val, ins_val, rot_val, rot_val]
    exact funext fun m ↦ nIns_one_nRot z b (Nat.le_of_lt_succ m.isLt)
  have hsucc (k : Fin n) : k.succ.succ.insertNth z
      ((fun m : Fin (n + 1) ↦ b m) ∘ (finRotate (n + 1)).symm) =
      (k.castSucc.succ.insertNth z (fun m : Fin (n + 1) ↦ b m)) ∘ (finRotate (n + 2)).symm := by
    rw [rot_val, ins_val, ins_val, rot_val]
    exact funext fun m ↦ by
      simpa only [Fin.val_succ, Fin.val_castSucc] using
        nIns_succ_nRot k.isLt z b (Nat.le_of_lt_succ m.isLt)
  have hsq : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hs₀ : (-1 : ℤ) ^ n * (-1 : ℤ) ^ ((Fin.last n : ℕ) + 1) = (-1 : ℤ) ^ 1 := by
    rw [Fin.val_last, ← pow_add]; exact (Odd.neg_one_pow ⟨n, by omega⟩).trans (pow_one _).symm
  rw [hzero, hφ _, hφ _, smul_smul ((-1 : ℤ) ^ (n + 1)), hsq, one_smul, Fin.val_zero, zero_add,
    smul_smul ((-1 : ℤ) ^ n), hs₀, add_comm]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsucc k, hφ _, smul_smul, smul_smul, Fin.val_succ, Fin.val_castSucc]; congr 1
  have h2 : (-1 : ℤ) ^ (k.val + 1 + 1) * (-1 : ℤ) ^ (n + 1) =
      (-1 : ℤ) ^ (n + (k.val + 1)) * (-1 : ℤ) ^ (2 * 1) := by simp only [← pow_add]; congr 1; omega
  rw [h2, pow_mul, neg_one_sq, one_pow, mul_one, pow_add]
end Def

section CartanInner
variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- Degree-zero inner Cartan identity: `ι_z(b_0 φ) = L_{ad_z} φ` for every `0`-cochain `φ`. -/
theorem cochainInnerContraction_hochschildCoboundary_zero (z : A) (φ : (Fin 1 → A) →ₘₗ[R] M) :
    cochainInnerContraction z 0 (hochschildCoboundary R A M 0 φ) =
      cochainLieDeriv (innerDerivation R z) 0 φ := by
  ext a; rw [cochainInnerContraction_apply, cochainLieDeriv_apply, Fin.sum_univ_one,
    Fin.sum_univ_one, hochschildCoboundary_zero_apply]
  have h1 : ((0 : Fin 1).succ.insertNth z a : Fin 2 → A) 1 = z := by
    rw [← Fin.succ_zero_eq_one, Fin.insertNth_apply_same]
  have hupd (x : A) : (fun _ : Fin 1 ↦ x) = update a 0 x := by funext i; fin_cases i; simp
  rw [show ((0 : Fin 1).succ.insertNth z a : Fin 2 → A) 0 = a 0 by simp, h1, hupd (a 0 * z),
    hupd (z * a 0)]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, coe_innerDerivation,
    LieAlgebra.ad_apply, Ring.lie_def, ← φ.map_update_sub, ← φ.map_update_neg, neg_sub]

private theorem face_succ_ins {B : Type*} [Mul B] {n : ℕ}
    (j : Fin (n + 2)) (z : B) (a : Fin (n + 2) → B) :
    hochschildFace j.succ (j.succ.insertNth z a) =
      update a (finRotate (n + 2) j) (z * a (finRotate (n + 2) j)) := by
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin (n + 2) ↦ b k := hb.symm
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, finRotate_last, ins_val, face_last_val]
    funext m; simp only [update_apply, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    exact nCon_zero_last z b (Nat.le_of_lt_succ m.isLt)
  | cast k =>
    rw [Fin.finRotate_castSucc, Fin.succ_castSucc k, ins_val, face_cast_val]
    funext m; simp only [update_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    exact nCon_succ_same z b m

private theorem face_offDiag_ins {B : Type*} [Mul B] {n : ℕ}
    (p : Fin (n + 2)) (q : Fin (n + 1)) (z : B) (a : Fin (n + 2) → B) :
    hochschildFace ((p.succAbove q).succ.succAbove ((p.succAbove q).succAbove (q.predAbove p)))
      ((p.succAbove q).succ.insertNth z a) = q.succ.insertNth z (hochschildFace p a) := by
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin (n + 2) ↦ b k := hb.symm
  rcases lt_or_ge (q : ℕ) (p : ℕ) with hqp | hpq
  · have hjp : p.succAbove q = q.castSucc := Fin.succAbove_of_castSucc_lt p q (Fin.lt_def.2 hqp)
    have hr : (q.predAbove p : ℕ) = (p : ℕ) - 1 := by
      rw [Fin.val_predAbove, ite_eq_left_iff.2 fun h ↦ absurd hqp h]
    have hidx : (p.succAbove q).succ.succAbove
        ((p.succAbove q).succAbove (q.predAbove p)) = p.succ := by
      ext; simp only [hjp, Fin.val_succAbove, Fin.val_succ, Fin.val_castSucc, hr]
      split_ifs <;> omega
    rw [hidx, hjp, ins_val]
    induction p using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, face_last_val, face_last_val, ins_val]
      exact funext fun m ↦ by simpa using nCon_zero_lt q.isLt z b (Nat.le_of_lt_succ m.isLt)
    | cast u =>
      rw [Fin.succ_castSucc, face_cast_val, face_cast_val, ins_val]; rw [Fin.val_castSucc] at hqp
      exact funext fun m ↦ by simpa using nCon_succ_lt hqp z b m
  · obtain ⟨u, rfl⟩ : ∃ u : Fin (n + 1), p = u.castSucc := ⟨⟨p, lt_of_le_of_lt hpq q.isLt⟩, rfl⟩
    rw [Fin.val_castSucc] at hpq
    have hjp : u.castSucc.succAbove q = q.succ :=
      Fin.succAbove_of_le_castSucc u.castSucc q (Fin.le_def.2 hpq)
    have hr : (q.predAbove u.castSucc : ℕ) = (u : ℕ) := by
      rw [Fin.val_predAbove, Fin.val_castSucc, ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hpq)]
    have hidx : (u.castSucc.succAbove q).succ.succAbove
        ((u.castSucc.succAbove q).succAbove (q.predAbove u.castSucc)) = u.castSucc.castSucc := by
      ext; simp only [hjp, Fin.val_succAbove, Fin.val_succ, Fin.val_castSucc, hr]
      split_ifs <;> omega
    rw [hidx, hjp, ins_val, face_cast_val, face_cast_val, ins_val]
    exact funext fun m ↦ by simpa using nCon_ge hpq z b m

private theorem offDiagSwap_invol {n : ℕ} (pq : Fin (n + 2) × Fin (n + 1)) :
    ((pq.1.succAbove pq.2).succAbove (pq.2.predAbove pq.1),
      (pq.2.predAbove pq.1).predAbove (pq.1.succAbove pq.2)) = pq := by
  rcases pq with ⟨p, q⟩; have := p.isLt; have := q.isLt
  ext <;> simp only [Fin.val_succAbove, Fin.val_predAbove] <;> split_ifs <;> omega

/-- Positive-degree inner Cartan identity: `b_n(ι_z φ) + ι_z(b_{n+1} φ) = L_{ad_z} φ`. -/
theorem hochschildCoboundary_cochainInnerContraction_add
    (z : A) (n : ℕ) (φ : (Fin (n + 2) → A) →ₘₗ[R] M) :
    hochschildCoboundary R A M n (cochainInnerContraction z n φ) +
      cochainInnerContraction z (n + 1) (hochschildCoboundary R A M (n + 1) φ) =
      cochainLieDeriv (innerDerivation R z) (n + 1) φ := by
  ext a; simp only [_root_.add_apply, hochschildCoboundary_apply, cochainInnerContraction_apply,
    cochainLieDeriv_apply, Finset.smul_sum, smul_smul]
  let off (j : Fin (n + 2)) (r : Fin (n + 1)) := j.succ.succAbove (j.succAbove r)
  let otm (j : Fin (n + 2)) (r : Fin (n + 1)) :=
    ((-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ (off j r : ℕ)) •
      φ (hochschildFace (off j r) (j.succ.insertNth z a))
  have hcast (j : Fin (n + 2)) :
      hochschildFace j.castSucc (j.succ.insertNth z a) = update a j (a j * z) := by
    rw [hochschildFace_castSucc, Fin.contractNth_castSucc_eq_update_removeNth_succ,
      Fin.removeNth_insertNth, Fin.insertNth_succ_apply_castSucc, Fin.insertNth_apply_same]
  have hsp (j : Fin (n + 2)) : (∑ i : Fin (n + 3), ((-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ (i : ℕ)) •
        φ (hochschildFace i (j.succ.insertNth z a))) =
      φ (update a (finRotate (n + 2) j) (z * a (finRotate (n + 2) j))) - φ (update a j (a j * z)) +
        ∑ r : Fin (n + 1), otm j r := by
    rw [Fin.sum_univ_succAbove _ j.succ, Fin.sum_univ_succAbove _ j, Fin.succAbove_succ_self,
      face_succ_ins, hcast]
    have hs₁ : (-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ (j.succ : ℕ) = 1 := by
      rw [Fin.val_succ, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hs₂ : (-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ (j.castSucc : ℕ) = -1 := by
      rw [Fin.val_castSucc, ← pow_add]; exact Odd.neg_one_pow ⟨j, by omega⟩
    rw [hs₁, one_smul, hs₂, neg_one_smul, ← add_assoc, ← sub_eq_add_neg]
  simp_rw [hsp]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate (n + 2)) fun j ↦ φ (update a j (z * a j))]
  let sw : (Fin (n + 2) × Fin (n + 1)) ≃ (Fin (n + 2) × Fin (n + 1)) :=
    ⟨fun pq ↦ (pq.1.succAbove pq.2, pq.2.predAbove pq.1),
      fun jr ↦ (jr.1.succAbove jr.2, jr.2.predAbove jr.1), offDiagSwap_invol, offDiagSwap_invol⟩
  have hoff : (∑ p : Fin (n + 2), ∑ q : Fin (n + 1),
        ((-1 : ℤ) ^ (p : ℕ) * (-1 : ℤ) ^ ((q : ℕ) + 1)) •
          φ (q.succ.insertNth z (hochschildFace p a))) +
      ∑ j : Fin (n + 2), ∑ r : Fin (n + 1), otm j r = 0 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    conv_lhs => arg 2; rw [← Equiv.sum_comp sw]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun ⟨p, q⟩ _ ↦ ?_
    simp only [sw, Equiv.coe_fn_mk, otm, off]; rw [face_offDiag_ins]
    have hexp : ((p.succAbove q : ℕ) + 1) + (off (p.succAbove q) (q.predAbove p) : ℕ) =
        (p : ℕ) + ((q : ℕ) + 1) + 1 := by
      have := p.isLt; have := q.isLt
      simp only [off, Fin.val_succAbove, Fin.val_predAbove, Fin.val_succ]; split_ifs <;> omega
    dsimp [off] at hexp
    rw [← pow_add, ← pow_add, hexp, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  have hlie : (∑ j : Fin (n + 2), φ (update a j (z * a j)) -
      ∑ j : Fin (n + 2), φ (update a j (a j * z))) =
      ∑ j : Fin (n + 2), φ (update a j ((innerDerivation R z : Module.End R A) (a j))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, φ.map_update_sub]
  rw [← hlie, ← sub_eq_zero]; convert hoff using 1; abel

variable (M) in
/-- Every inner derivation `ad_z` induces the zero endomorphism on `HH^n(A, Hom_R(A, M))`. -/
theorem hochschildCohomology.lieDeriv_innerDerivation_eq_zero (z : A) (n : ℕ) :
    hochschildCohomology.lieDeriv M (innerDerivation R z) n = 0 := by
  apply hochschildCohomology.linearMap_ext; ext φ
  simp only [LinearMap.comp_apply, hochschildCohomology.lieDeriv_mk, LinearMap.zero_apply,
    hochschildCohomology.mk_eq_zero_iff]
  have hφ : hochschildCoboundary R A M n φ.1 = 0 := mem_hochschildCocycles_iff.1 φ.2
  cases n with
  | zero =>
    rw [hochschildCoboundaries_zero, Submodule.mem_bot]
    change cochainLieDeriv (innerDerivation R z) 0 φ.1 = 0
    rw [← cochainInnerContraction_hochschildCoboundary_zero, hφ, map_zero]
  | succ m =>
    refine mem_hochschildCoboundaries_succ_iff.2 ⟨cochainInnerContraction z m φ.1, ?_⟩
    have hc := hochschildCoboundary_cochainInnerContraction_add z m φ.1
    rwa [hφ, map_zero, add_zero] at hc

variable (M) in
/-- Every inner derivation `ad_z` induces the zero endomorphism on `HC^n(A; M)`. -/
theorem cyclicCohomology.lieDeriv_innerDerivation_eq_zero (z : A) (n : ℕ) :
    cyclicCohomology.lieDeriv M (innerDerivation R z) n = 0 := by
  apply cyclicCohomology.linearMap_ext; ext φ
  simp only [LinearMap.comp_apply, cyclicCohomology.lieDeriv_mk, LinearMap.zero_apply,
    cyclicCohomology.mk_eq_zero_iff]
  have hφ : hochschildCoboundary R A M n (φ.1 : MultilinearMap (RingHom.id R) _ M) = 0 :=
    (mem_cyclicCocycles_iff R A M).1 φ.2
  cases n with
  | zero =>
    rw [cyclicCoboundaries_zero, Submodule.mem_bot]; apply Subtype.ext
    change cochainLieDeriv (innerDerivation R z) 0 (φ.1 : MultilinearMap (RingHom.id R) _ M) = 0
    rw [← cochainInnerContraction_hochschildCoboundary_zero, hφ, map_zero]
  | succ m =>
    refine (mem_cyclicCoboundaries_succ_iff R A M).2 ⟨⟨cochainInnerContraction z m φ.1,
      cochainInnerContraction_mem_cyclicCochains z m φ.1.2⟩, Subtype.ext ?_⟩
    rw [coe_cyclicHochschildCoboundary_apply, coe_cyclicLieDeriv_apply]
    have hc := hochschildCoboundary_cochainInnerContraction_add z m
      (φ.1 : MultilinearMap (RingHom.id R) _ M)
    rwa [hφ, map_zero, add_zero] at hc
end CartanInner

section OuterSeparationWitness
/-- Formal polynomial differentiation `d/dX` as an element of `derivationLieAlgebra R R[X]`. -/
noncomputable def polynomialDerivativeLie (R : Type*) [CommRing R] :
    derivationLieAlgebra R (Polynomial R) :=
  ⟨Polynomial.derivative, mem_derivationLieAlgebra.2 fun _ _ ↦ Polynomial.derivative_mul⟩

/-- Definitional equation for `polynomialDerivativeLie`. -/
theorem polynomialDerivativeLie_def (R : Type*) [CommRing R] : polynomialDerivativeLie R =
    ⟨Polynomial.derivative, mem_derivationLieAlgebra.2 fun _ _ ↦ Polynomial.derivative_mul⟩ := (rfl)

/-- The underlying `R`-linear endomorphism of `polynomialDerivativeLie R` is
`Polynomial.derivative`. -/
@[simp, grind =]
theorem coe_polynomialDerivativeLie (R : Type*) [CommRing R] :
    (polynomialDerivativeLie R : Module.End R (Polynomial R)) = Polynomial.derivative := (rfl)

/-- Over any nontrivial commutative ring `R`, `d/dX` acts nontrivially on `HC⁰(R[X]; R)`. -/
theorem cyclicCohomology.lieDeriv_polynomialDerivativeLie_zero_ne_zero
    (R : Type*) [CommRing R] [Nontrivial R] :
    cyclicCohomology.lieDeriv R (polynomialDerivativeLie R) 0 ≠ 0 := by
  intro hzero
  let φ₀ : (Fin 1 → Polynomial R) →ₘₗ[R] R :=
    MultilinearMap.ofSubsingleton (RingHom.id R) (Polynomial R) R 0 (Polynomial.lcoeff R 0)
  have htr : φ₀ ∈ hochschildCocycles R (Polynomial R) R 0 :=
    mem_hochschildCocycles_zero_iff.2 fun p q ↦ by rw [mul_comm]
  let c₀ : cyclicCocycles R (Polynomial R) R 0 := ⟨⟨φ₀, by simp⟩,
    (mem_cyclicCocycles_iff R (Polynomial R) R).2 (mem_hochschildCocycles_iff.1 htr)⟩
  have hmk := LinearMap.congr_fun hzero (cyclicCohomology.mk R (Polynomial R) R 0 c₀)
  rw [cyclicCohomology.lieDeriv_mk, LinearMap.zero_apply, cyclicCohomology.mk_eq_zero_iff,
    cyclicCoboundaries_zero, Submodule.mem_bot] at hmk
  have heval := DFunLike.congr_fun (congrArg Subtype.val hmk) (fun _ ↦ Polynomial.X)
  rw [coe_cyclicLieDeriv_apply, cochainLieDeriv_apply, Fin.sum_univ_one] at heval
  have hupd : update (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial R)) 0
      ((polynomialDerivativeLie R : Module.End R (Polynomial R)) Polynomial.X) = fun _ ↦ 1 := by
    funext i; fin_cases i; simp
  rw [hupd] at heval; change φ₀ (fun _ ↦ 1) = 0 at heval; simp [φ₀] at heval

/-- Concrete `[Nontrivial]` separation witness over `ℚ`: `d/dX` on `ℚ[X]` acts nontrivially on
`HC⁰(ℚ[X]; ℚ)`. -/
theorem cyclicCohomology.lieDeriv_polynomialDerivative_rat_zero_ne_zero :
    cyclicCohomology.lieDeriv ℚ (polynomialDerivativeLie ℚ) 0 ≠ 0 :=
  cyclicCohomology.lieDeriv_polynomialDerivativeLie_zero_ne_zero ℚ
end OuterSeparationWitness
end InnerContraction

end TauCeti
