module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Localization.FractionRing
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneLocalSpread
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneQuillenAxiom
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneReesAlgebra

/-!
# Bass–Connell–Wright / Quillen Patching for Locally Plane PID Algebras

This module completes the Bass–Connell–Wright / Quillen patching argument for flat finite-type
algebras over a principal ideal domain `R` whose localizations at all prime ideals are isomorphic
to bivariate polynomial algebras `MvPolynomial (Fin 2) (Localization.AtPrime p)`.

Combining the global embedding, local spreading out, and two-element cotangent generator theorem
from `PlaneLocalSpread` with the extended Rees algebra construction from `PlaneReesAlgebra` and
Quillen's Axiom (Q) from `PlaneQuillenAxiom`, we construct the extended Rees algebra `C`, prove
that the Quillen ideal `IQ` of elements `s ∈ R` over which `C_s` admits a normalized polynomial
trivialization is the unit ideal, and specialize at `X = 1` to obtain a global `R`-algebra
isomorphism `B ≃ₐ[R] MvPolynomial (Fin 2) R`.

## Main declarations

- `Polynomial.PlaneFibration.nonempty_algEquiv_mvPolynomial_fin_two_of_locally_plane_pid`:
  Bass–Connell–Wright / Quillen patching theorem for locally `𝔸²` algebras over a PID.
-/

open scoped Polynomial TensorProduct

namespace Polynomial.PlaneFibration

universe u

section Helpers

private def rSub (R : Type u) [CommRing R] : Subring (FractionRing R) :=
  (algebraMap R (FractionRing R)).range

variable {R : Type u} [CommRing R] [IsDomain R]

private def rOf (r : R) : rSub R :=
  ⟨algebraMap R (FractionRing R) r, r, rfl⟩

omit [IsDomain R] in
private lemma halgMap_subalgebra_val (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (r : R) :
    (algebraMap R A r : MvPolynomial (Fin 2) (FractionRing R)) =
      MvPolynomial.C (algebraMap R (FractionRing R) r) := by
  rw [Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply R (FractionRing R) (MvPolynomial (Fin 2) (FractionRing R)),
    MvPolynomial.algebraMap_eq]

/-- The extended Rees algebra `A[X, I·X⁻¹]` inside `K[X₀, X₁][X, X⁻¹]`. -/
private noncomputable def reesLaurent (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A) : Subring (LaurentPolynomial (MvPolynomial (Fin 2) (FractionRing R))) where
  carrier := { g | (∀ n : ℤ, g.coeff n ∈ A) ∧
    (∀ d : ℕ, ∃ a : A, a ∈ I ^ d ∧
      (a : MvPolynomial (Fin 2) (FractionRing R)) = g.coeff (-(d : ℤ))) }
  mul_mem' := by
    classical
    rintro g₁ g₂ ⟨hg₁A, hg₁I⟩ ⟨hg₂A, hg₂I⟩
    have hmul_coeff : ∀ n : ℤ, (g₁ * g₂).coeff n =
        ∑ p ∈ g₁.coeff.support, ∑ q ∈ g₂.coeff.support,
          if p + q = n then g₁.coeff p * g₂.coeff q else 0 := fun n ↦ by
      simp only [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    have hmul_A : ∀ n : ℤ, (g₁ * g₂).coeff n ∈ A := fun n ↦ by
      rw [hmul_coeff n]
      refine A.sum_mem fun p _ ↦ A.sum_mem fun q _ ↦ ?_
      split_ifs
      · exact A.mul_mem (hg₁A p) (hg₂A q)
      · exact A.zero_mem
    refine ⟨hmul_A, fun d ↦ ?_⟩
    have hterm_mem : ∀ (p q : ℤ), p + q = -(d : ℤ) →
        ∃ a : A, a ∈ I ^ d ∧
          (a : MvPolynomial (Fin 2) (FractionRing R)) = g₁.coeff p * g₂.coeff q := by
      intro p q hpq
      let d₁ : ℕ := (-p).toNat
      let d₂ : ℕ := (-q).toNat
      have hdle : d ≤ d₁ + d₂ := by omega
      have hp_mem : ∃ a₁ : A, a₁ ∈ I ^ d₁ ∧
          (a₁ : MvPolynomial (Fin 2) (FractionRing R)) = g₁.coeff p := by
        by_cases hp : p < 0
        · have hp_eq : p = -(d₁ : ℤ) := by omega
          rw [hp_eq]; exact hg₁I d₁
        · have hd₁0 : d₁ = 0 := by omega
          rw [hd₁0, pow_zero]
          exact ⟨⟨g₁.coeff p, hg₁A p⟩, by rw [Ideal.one_eq_top]; trivial, rfl⟩
      have hq_mem : ∃ a₂ : A, a₂ ∈ I ^ d₂ ∧
          (a₂ : MvPolynomial (Fin 2) (FractionRing R)) = g₂.coeff q := by
        by_cases hq : q < 0
        · have hq_eq : q = -(d₂ : ℤ) := by omega
          rw [hq_eq]; exact hg₂I d₂
        · have hd₂0 : d₂ = 0 := by omega
          rw [hd₂0, pow_zero]
          exact ⟨⟨g₂.coeff q, hg₂A q⟩, by rw [Ideal.one_eq_top]; trivial, rfl⟩
      obtain ⟨a₁, ha₁, h1⟩ := hp_mem
      obtain ⟨a₂, ha₂, h2⟩ := hq_mem
      refine ⟨a₁ * a₂, Ideal.pow_le_pow_right hdle ?_, by rw [Subalgebra.coe_mul, h1, h2]⟩
      rw [pow_add]
      exact Ideal.mul_mem_mul ha₁ ha₂
    refine ⟨⟨(g₁ * g₂).coeff (-(d : ℤ)), hmul_A (-(d : ℤ))⟩, ?_, rfl⟩
    have hsum_eq : (⟨(g₁ * g₂).coeff (-(d : ℤ)), hmul_A (-(d : ℤ))⟩ : A) =
        ∑ p ∈ g₁.coeff.support, ∑ q ∈ g₂.coeff.support,
          if hpq : p + q = -(d : ℤ) then Classical.choose (hterm_mem p q hpq) else 0 := by
      apply Subtype.ext
      change (g₁ * g₂).coeff (-(d : ℤ)) = A.val _
      rw [hmul_coeff (-(d : ℤ)), map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with hpq
      · exact (Classical.choose_spec (hterm_mem p q hpq)).2.symm
      · rfl
    rw [hsum_eq]
    refine (I ^ d).sum_mem fun p _ ↦ (I ^ d).sum_mem fun q _ ↦ ?_
    split_ifs with hpq
    · exact (Classical.choose_spec (hterm_mem p q hpq)).1
    · exact (I ^ d).zero_mem
  one_mem' := by
    refine ⟨fun n ↦ ?_, fun d ↦ ?_⟩
    · rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
      split_ifs
      · exact A.one_mem
      · exact A.zero_mem
    · rcases d with _ | d'
      · refine ⟨1, by simp, ?_⟩
        rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]; simp
      · refine ⟨0, (I ^ (d' + 1)).zero_mem, ?_⟩
        rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
        have hne : (0 : ℤ) ≠ -((d' + 1 : ℕ) : ℤ) := by omega
        simp only [hne, ↓reduceIte, ZeroMemClass.coe_zero]
  add_mem' := by
    rintro g₁ g₂ ⟨hg₁A, hg₁I⟩ ⟨hg₂A, hg₂I⟩
    refine ⟨fun n ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact A.add_mem (hg₁A n) (hg₂A n),
      fun d ↦ ?_⟩
    obtain ⟨a₁, ha₁, h1⟩ := hg₁I d
    obtain ⟨a₂, ha₂, h2⟩ := hg₂I d
    exact ⟨a₁ + a₂, (I ^ d).add_mem ha₁ ha₂, by
      rw [Subalgebra.coe_add, h1, h2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]⟩
  zero_mem' := ⟨fun _ ↦ by simp [A.zero_mem], fun d ↦ ⟨0, (I ^ d).zero_mem, by simp⟩⟩
  neg_mem' := by
    rintro g ⟨hgA, hgI⟩
    refine ⟨fun n ↦ by
      rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact A.neg_mem (hgA n),
      fun d ↦ ?_⟩
    obtain ⟨a, ha, h1⟩ := hgI d
    exact ⟨-a, (I ^ d).neg_mem ha, by
      rw [NegMemClass.coe_neg, h1, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]⟩

private noncomputable def reesSubring (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A) : Subring (MvPolynomial (Fin 2) (FractionRing R)[X]) :=
  (reesLaurent A I).comap reesEmbed

private lemma algebraMap_mem_reesSubring (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A)
    (hR_mem_A : ∀ r : R, MvPolynomial.C (algebraMap R (FractionRing R) r) ∈ A) (r : R) :
    MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) r)) ∈ reesSubring A I := by
  change reesEmbed (MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) r))) ∈
    reesLaurent A I
  rw [reesEmbed_C_C]
  refine ⟨fun n ↦ ?_, fun d ↦ ?_⟩
  · rw [LaurentPolynomial.C_apply]
    split_ifs
    · exact hR_mem_A r
    · exact A.zero_mem
  · rcases d with _ | d'
    · refine ⟨algebraMap R A r, by simp, ?_⟩
      rw [LaurentPolynomial.C_apply]; simp
    · refine ⟨0, (I ^ (d' + 1)).zero_mem, ?_⟩
      rw [LaurentPolynomial.C_apply]
      have hne : -((d' + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [hne, ↓reduceIte, ZeroMemClass.coe_zero]

/-- Localization of the extended Rees subring `C` at a single element `s ∈ R`. -/
private noncomputable def locReesSubring (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A)
    (hR_mem_A : ∀ r : R, MvPolynomial.C (algebraMap R (FractionRing R) r) ∈ A)
    (s : R) : Subring (MvPolynomial (Fin 2) (FractionRing R)[X]) where
  carrier :=
    { F | ∃ n : ℕ, MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) (s ^ n))) * F ∈
        reesSubring A I }
  mul_mem' := by
    rintro F G ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have heq : MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) (s ^ (m + n)))) *
          (F * G) =
        (MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) (s ^ m))) * F) *
          (MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) (s ^ n))) * G) := by
      rw [pow_add, map_mul, map_mul, map_mul]; ring
    rw [heq]; exact (reesSubring A I).mul_mem hm hn
  one_mem' := ⟨0, by simp [(reesSubring A I).one_mem]⟩
  add_mem' := by
    rintro F G ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have heq : MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) (s ^ (m + n)))) *
          (F + G) =
        MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) (s ^ n))) *
          (MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) (s ^ m))) * F) +
        MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) (s ^ m))) *
          (MvPolynomial.C (Polynomial.C (algebraMap R (FractionRing R) (s ^ n))) * G) := by
      rw [pow_add, map_mul, map_mul, map_mul]; ring
    rw [heq]
    exact (reesSubring A I).add_mem
      ((reesSubring A I).mul_mem (algebraMap_mem_reesSubring A I hR_mem_A _) hm)
      ((reesSubring A I).mul_mem (algebraMap_mem_reesSubring A I hR_mem_A _) hn)
  zero_mem' := ⟨0, by simp [(reesSubring A I).zero_mem]⟩
  neg_mem' := by
    rintro F ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [mul_neg]; exact (reesSubring A I).neg_mem hm

/-- Predicate stating that `locReesSubring A I s` admits a normalized `K[X]`-automorphism
mapping it onto `polySub (locRing (rSub R) (rOf s))`. -/
private def HasNormTriv (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A)
    (hR_mem_A : ∀ r : R, MvPolynomial.C (algebraMap R (FractionRing R) r) ∈ A)
    (x : Fin 2 → A) (s : R) : Prop :=
  ∃ ψ : MvPolynomial (Fin 2) (FractionRing R)[X] ≃ₐ[(FractionRing R)[X]]
      MvPolynomial (Fin 2) (FractionRing R)[X],
    (∀ F : MvPolynomial (Fin 2) (FractionRing R)[X],
      F ∈ locReesSubring A I hR_mem_A s ↔ ψ F ∈ polySub (locRing (rSub R) (rOf s))) ∧
    (∀ i : Fin 2,
      evalAtMap 0 (ψ (xiOf (x i : MvPolynomial (Fin 2) (FractionRing R)))) = MvPolynomial.X i)

/-- Step 7: Lifting a local polynomial trivialization `α` over `R_f` to a normalized
trivialization of the localized extended Rees algebra `locReesSubring A I f`. -/
private lemma exists_local_norm_triv
    (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A) (x : Fin 2 → A)
    (hI_iff : ∀ a : A, a ∈ I ↔ (a : MvPolynomial (Fin 2) (FractionRing R)).coeff 0 = 0)
    (hR_mem_A : ∀ r : R, MvPolynomial.C (algebraMap R (FractionRing R) r) ∈ A)
    (hx_mem : ∀ i : Fin 2, x i ∈ I)
    (hI2_iff : ∀ a : A, a ∈ I →
      (a ∈ I ^ 2 ↔ ∀ i : Fin 2,
        (a : MvPolynomial (Fin 2) (FractionRing R)).coeff (Finsupp.single i 1) = 0))
    (hx_span : ∀ a : A, a ∈ I →
      ∃ c : Fin 2 → R, a - (algebraMap R A (c 0) * x 0 + algebraMap R A (c 1) * x 1) ∈ I ^ 2)
    (f : R) (hf0 : f ≠ 0)
    (α : MvPolynomial (Fin 2) (FractionRing R) ≃ₐ[FractionRing R]
      MvPolynomial (Fin 2) (FractionRing R))
    (hα0 : ∀ P, (α P).coeff 0 = P.coeff 0)
    (hα0' : ∀ P, (α.symm P).coeff 0 = P.coeff 0)
    (hαloc : ∀ P,
      (∃ n : ℕ, MvPolynomial.C (algebraMap R (FractionRing R) (f ^ n)) * P ∈ A) ↔
        α.symm P ∈ poly2Sub (locRing (rSub R) (rOf f))) :
    HasNormTriv A I hR_mem_A x f := by
  classical
  let K := FractionRing R
  have hRK_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hfK : algebraMap R K f ≠ 0 := fun h0 ↦ hf0 (hRK_inj (by rw [h0, map_zero]))
  let Tf : Subring K := locRing (rSub R) (rOf f)
  have hαX0 : ∀ i : Fin 2, (α (MvPolynomial.X i)).coeff 0 = 0 := fun i ↦ by
    rw [hα0, MvPolynomial.coeff_zero_X]
  have hα'X0 : ∀ i : Fin 2, (α.symm (MvPolynomial.X i)).coeff 0 = 0 := fun i ↦ by
    rw [hα0', MvPolynomial.coeff_zero_X]
  let M : Fin 2 → Fin 2 → K := fun i j ↦
    (α.symm (x i : MvPolynomial (Fin 2) K)).coeff (Finsupp.single j 1)
  have hM_mem : ∀ i j : Fin 2, M i j ∈ Tf := fun i j ↦
    mem_poly2Sub_iff.mp ((hαloc (x i : MvPolynomial (Fin 2) K)).mp ⟨0, by simp [(x i).2]⟩) _
  have hαX_A : ∀ k : Fin 2, ∃ n : ℕ,
      MvPolynomial.C (algebraMap R K (f ^ n)) * α (MvPolynomial.X k) ∈ A := fun k ↦
    (hαloc (α (MvPolynomial.X k))).mpr (by
      rw [AlgEquiv.symm_apply_apply]
      exact mem_poly2Sub_iff.mpr fun m ↦ by
        rw [MvPolynomial.coeff_X]; split_ifs <;> [exact Tf.one_mem; exact Tf.zero_mem])
  have hN_row : ∀ k : Fin 2, ∃ (n : ℕ) (c : Fin 2 → R),
      ∀ j : Fin 2, (algebraMap R K (c 0) / algebraMap R K (f ^ n)) * M 0 j +
        (algebraMap R K (c 1) / algebraMap R K (f ^ n)) * M 1 j = if k = j then 1 else 0 := by
    intro k
    obtain ⟨n, hn⟩ := hαX_A k
    let yk : A := ⟨MvPolynomial.C (algebraMap R K (f ^ n)) * α (MvPolynomial.X k), hn⟩
    have hykI : yk ∈ I := (hI_iff yk).mpr (by
      change (MvPolynomial.C (algebraMap R K (f ^ n)) * α (MvPolynomial.X k)).coeff 0 = 0
      rw [MvPolynomial.coeff_C_mul, hαX0 k, mul_zero])
    obtain ⟨c, hc⟩ := hx_span yk hykI
    refine ⟨n, c, fun j ↦ ?_⟩
    let diff : A := yk - (algebraMap R A (c 0) * x 0 + algebraMap R A (c 1) * x 1)
    have hdiffI : diff ∈ I := I.sub_mem hykI
      (I.add_mem (I.mul_mem_left _ (hx_mem 0)) (I.mul_mem_left _ (hx_mem 1)))
    have hdiff0 := (hI2_iff diff hdiffI).mp hc
    have hαdiff : (α.symm (diff : MvPolynomial (Fin 2) K)).coeff (Finsupp.single j 1) = 0 :=
      coeff_single_map_eq_zero_of_origin α.symm.toAlgHom hα'X0
        ((hI_iff diff).mp hdiffI) hdiff0 j
    have hαC : ∀ a : K, α.symm (MvPolynomial.C a) = MvPolynomial.C a := fun a ↦ by
      rw [← MvPolynomial.algebraMap_eq, α.symm.commutes, MvPolynomial.algebraMap_eq]
    have hval : α.symm (diff : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (algebraMap R K (f ^ n)) * MvPolynomial.X k -
          (MvPolynomial.C (algebraMap R K (c 0)) * α.symm (x 0 : MvPolynomial (Fin 2) K) +
            MvPolynomial.C (algebraMap R K (c 1)) * α.symm (x 1 : MvPolynomial (Fin 2) K)) := by
      simp only [diff, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
        halgMap_subalgebra_val, yk, map_sub, map_add, map_mul, hαC, AlgEquiv.symm_apply_apply]
      rfl
    rw [hval, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, sub_eq_zero] at hαdiff
    have hfnK : algebraMap R K (f ^ n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero n hfK
    have heq : (algebraMap R K (c 0) * M 0 j + algebraMap R K (c 1) * M 1 j) /
        algebraMap R K (f ^ n) = if k = j then 1 else 0 := by
      rw [div_eq_iff hfnK]
      by_cases hkj : k = j
      · subst hkj; simpa using hαdiff.symm
      · have hne : (Finsupp.single k 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single j 1 := by
          intro h; have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g k) h
          simp [hkj] at this
        simpa [hkj, hne] using hαdiff.symm
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, heq]
  let nRow (k : Fin 2) : ℕ := Classical.choose (hN_row k)
  let cRow (k : Fin 2) : Fin 2 → R := Classical.choose (Classical.choose_spec (hN_row k))
  let N : Fin 2 → Fin 2 → K := fun k i ↦
    algebraMap R K (cRow k i) / algebraMap R K (f ^ nRow k)
  have hN_spec : ∀ k j : Fin 2, N k 0 * M 0 j + N k 1 * M 1 j = if k = j then 1 else 0 :=
    fun k j ↦ Classical.choose_spec (Classical.choose_spec (hN_row k)) j
  have hN_mem : ∀ k i : Fin 2, N k i ∈ Tf := by
    intro k i
    rw [mem_locRing_iff]
    refine ⟨nRow k, cRow k i, ?_⟩
    have hfnK : algebraMap R K (f ^ nRow k) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hfK
    change algebraMap R K (cRow k i) =
      algebraMap R K f ^ nRow k * (algebraMap R K (cRow k i) / algebraMap R K (f ^ nRow k))
    rw [← map_pow]
    exact (mul_div_cancel₀ _ hfnK).symm
  let L : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K := linAut hN_spec
  have hL_pres : ∀ P : MvPolynomial (Fin 2) K, P ∈ poly2Sub Tf ↔ L P ∈ poly2Sub Tf := by
    have hgen : ∀ (e : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
        (_ : ∀ i : Fin 2, e (MvPolynomial.X i) ∈ poly2Sub Tf) (P : MvPolynomial (Fin 2) K),
        P ∈ poly2Sub Tf → e P ∈ poly2Sub Tf := by
      intro e he P hP
      rw [MvPolynomial.as_sum P, map_sum]
      refine (poly2Sub Tf).sum_mem fun m _ ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, e.commutes,
        MvPolynomial.algebraMap_eq]
      refine (poly2Sub Tf).mul_mem ?_ ?_
      · exact mem_poly2Sub_iff.mpr fun m' ↦ by
          rw [MvPolynomial.coeff_C]; split_ifs
          · exact mem_poly2Sub_iff.mp hP m
          · exact Tf.zero_mem
      · rw [Finsupp.prod, map_prod]
        exact (poly2Sub Tf).prod_mem fun i _ ↦ by
          rw [map_pow]; exact (poly2Sub Tf).pow_mem (he i) _
    have hLX : ∀ i : Fin 2, L (MvPolynomial.X i) ∈ poly2Sub Tf := fun i ↦ by
      rw [linAut_X]
      refine (poly2Sub Tf).add_mem ((poly2Sub Tf).mul_mem ?_ ?_) ((poly2Sub Tf).mul_mem ?_ ?_) <;>
        refine mem_poly2Sub_iff.mpr fun m ↦ ?_
      · rw [MvPolynomial.coeff_C]; split_ifs <;> [exact hN_mem i 0; exact Tf.zero_mem]
      · rw [MvPolynomial.coeff_X]; split_ifs <;> [exact Tf.one_mem; exact Tf.zero_mem]
      · rw [MvPolynomial.coeff_C]; split_ifs <;> [exact hN_mem i 1; exact Tf.zero_mem]
      · rw [MvPolynomial.coeff_X]; split_ifs <;> [exact Tf.one_mem; exact Tf.zero_mem]
    have hL'X : ∀ i : Fin 2, L.symm (MvPolynomial.X i) ∈ poly2Sub Tf := fun i ↦ by
      rw [linAut_symm_X]
      refine (poly2Sub Tf).add_mem ((poly2Sub Tf).mul_mem ?_ ?_) ((poly2Sub Tf).mul_mem ?_ ?_) <;>
        refine mem_poly2Sub_iff.mpr fun m ↦ ?_
      · rw [MvPolynomial.coeff_C]; split_ifs <;> [exact hM_mem i 0; exact Tf.zero_mem]
      · rw [MvPolynomial.coeff_X]; split_ifs <;> [exact Tf.one_mem; exact Tf.zero_mem]
      · rw [MvPolynomial.coeff_C]; split_ifs <;> [exact hM_mem i 1; exact Tf.zero_mem]
      · rw [MvPolynomial.coeff_X]; split_ifs <;> [exact Tf.one_mem; exact Tf.zero_mem]
    exact fun P ↦ ⟨hgen L.toAlgHom hLX P, fun h ↦ by
      simpa using hgen L.symm.toAlgHom hL'X (L P) h⟩
  have hLX0 : ∀ i : Fin 2, (L (MvPolynomial.X i)).coeff 0 = 0 := fun i ↦ by
    rw [linAut_X, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_X, MvPolynomial.coeff_zero_X]
    simp
  have hL'X0 : ∀ i : Fin 2, (L.symm (MvPolynomial.X i)).coeff 0 = 0 := fun i ↦ by
    rw [linAut_symm_X, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_X, MvPolynomial.coeff_zero_X]
    simp
  let β : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K := α.symm.trans L
  have hβ_coeff0 : ∀ P : MvPolynomial (Fin 2) K, (β P).coeff 0 = P.coeff 0 := fun P ↦
    (coeff_zero_map_of_origin L.toAlgHom hLX0 _).trans (hα0' P)
  have hβ'_coeff0 : ∀ P : MvPolynomial (Fin 2) K, (β.symm P).coeff 0 = P.coeff 0 := fun P ↦
    (hα0 _).trans (coeff_zero_map_of_origin L.symm.toAlgHom hL'X0 P)
  have hβX0 : ∀ i : Fin 2, (β (MvPolynomial.X i)).coeff 0 = 0 := fun i ↦ by
    rw [hβ_coeff0, MvPolynomial.coeff_zero_X]
  have hβ'X0 : ∀ i : Fin 2, (β.symm (MvPolynomial.X i)).coeff 0 = 0 := fun i ↦ by
    rw [hβ'_coeff0, MvPolynomial.coeff_zero_X]
  have hβ_loc : ∀ P : MvPolynomial (Fin 2) K,
      (∃ n : ℕ, MvPolynomial.C (algebraMap R K (f ^ n)) * P ∈ A) ↔
        β P ∈ poly2Sub Tf := fun P ↦
    (hαloc P).trans (hL_pres (α.symm P))
  let ψ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X] :=
    reesLift β hβX0 hβ'X0
  have hψ_loc : ∀ F : MvPolynomial (Fin 2) K[X],
      F ∈ locReesSubring A I hR_mem_A f ↔ ψ F ∈ polySub Tf := by
    intro F
    constructor
    · rintro ⟨n, hn⟩
      rw [mem_polySub_iff_reesEmbed]
      intro k
      rw [reesEmbed_reesLift, coeff_laurentMap]
      refine (hβ_loc _).mp ⟨n, ?_⟩
      have h1 : MvPolynomial.C (algebraMap R K (f ^ n)) * (reesEmbed F).coeff k =
          (reesEmbed (MvPolynomial.C (Polynomial.C (algebraMap R K (f ^ n))) * F)).coeff k := by
        rw [map_mul, reesEmbed_C_C, laurent_coeff_C_mul]
      rw [h1]
      exact hn.1 k
    · intro hψF
      have hG_mem : ∀ n : ℤ, (reesEmbed (ψ F)).coeff n ∈ poly2Sub Tf :=
        mem_polySub_iff_reesEmbed.mp hψF
      have hF_locA : ∀ n : ℤ,
          ∃ k : ℕ, MvPolynomial.C (algebraMap R K (f ^ k)) * (reesEmbed F).coeff n ∈ A :=
        fun n ↦ (hβ_loc _).mpr (by
          have h1 := hG_mem n
          rw [reesEmbed_reesLift, coeff_laurentMap] at h1
          exact h1)
      let kA (n : ℤ) : ℕ := Classical.choose (hF_locA n)
      let NA : ℕ := (reesEmbed F).coeff.support.sup kA
      have hβ'X_loc : ∀ i : Fin 2, ∃ r : ℕ,
          MvPolynomial.C (algebraMap R K (f ^ r)) * β.symm (MvPolynomial.X i) ∈ A := fun i ↦
        (hβ_loc _).mpr (by
          rw [AlgEquiv.apply_symm_apply]
          exact mem_poly2Sub_iff.mpr fun m ↦ by
            rw [MvPolynomial.coeff_X]; split_ifs <;> [exact Tf.one_mem; exact Tf.zero_mem])
      obtain ⟨r0, hr0⟩ := hβ'X_loc 0
      obtain ⟨r1, hr1⟩ := hβ'X_loc 1
      let rX : ℕ := max r0 r1
      have hrX : ∀ i : Fin 2, ∃ u : A, u ∈ I ∧
          (u : MvPolynomial (Fin 2) K) =
            MvPolynomial.C (algebraMap R K (f ^ rX)) * β.symm (MvPolynomial.X i) := by
        intro i
        have hmem :
            MvPolynomial.C (algebraMap R K (f ^ rX)) * β.symm (MvPolynomial.X i) ∈ A := by
          fin_cases i
          · change MvPolynomial.C (algebraMap R K (f ^ rX)) * β.symm (MvPolynomial.X 0) ∈ A
            have heq : MvPolynomial.C (algebraMap R K (f ^ rX)) * β.symm (MvPolynomial.X 0) =
                MvPolynomial.C (algebraMap R K (f ^ (rX - r0))) *
                  (MvPolynomial.C (algebraMap R K (f ^ r0)) * β.symm (MvPolynomial.X 0)) := by
              rw [← mul_assoc, ← map_mul, ← map_mul, ← pow_add,
                Nat.sub_add_cancel (le_max_left _ _)]
            rw [heq]; exact A.mul_mem (hR_mem_A _) hr0
          · change MvPolynomial.C (algebraMap R K (f ^ rX)) * β.symm (MvPolynomial.X 1) ∈ A
            have heq : MvPolynomial.C (algebraMap R K (f ^ rX)) * β.symm (MvPolynomial.X 1) =
                MvPolynomial.C (algebraMap R K (f ^ (rX - r1))) *
                  (MvPolynomial.C (algebraMap R K (f ^ r1)) * β.symm (MvPolynomial.X 1)) := by
              rw [← mul_assoc, ← map_mul, ← map_mul, ← pow_add,
                Nat.sub_add_cancel (le_max_right _ _)]
            rw [heq]; exact A.mul_mem (hR_mem_A _) hr1
        refine ⟨⟨_, hmem⟩, (hI_iff _).mpr ?_, rfl⟩
        change (MvPolynomial.C (algebraMap R K (f ^ rX)) * β.symm (MvPolynomial.X i)).coeff 0 = 0
        rw [MvPolynomial.coeff_C_mul, hβ'X0 i, mul_zero]
      have hneg_I : ∀ d : ℕ, ∃ k : ℕ, ∃ a : A, a ∈ I ^ d ∧
          (a : MvPolynomial (Fin 2) K) =
            MvPolynomial.C (algebraMap R K (f ^ k)) * (reesEmbed F).coeff (-(d : ℤ)) := by
        intro d
        let Q : MvPolynomial (Fin 2) K := (reesEmbed (ψ F)).coeff (-(d : ℤ))
        have hQ_Tf : Q ∈ poly2Sub Tf := hG_mem (-(d : ℤ))
        have hF_eq : (reesEmbed F).coeff (-(d : ℤ)) = β.symm Q := by
          change _ = β.symm ((reesEmbed (ψ F)).coeff (-(d : ℤ)))
          rw [reesEmbed_reesLift, coeff_laurentMap]; exact (β.symm_apply_apply _).symm
        have hmon_I : ∀ m ∈ Q.support, ∃ k : ℕ, ∃ a : A, a ∈ I ^ d ∧
            (a : MvPolynomial (Fin 2) K) =
              MvPolynomial.C (algebraMap R K (f ^ k)) *
                β.symm (MvPolynomial.monomial m (Q.coeff m)) := by
          intro m hm
          have hdeg : d ≤ m 0 + m 1 := by
            have hnz : Q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
            have hcf := coeff_coeff_reesEmbed (ψ F) (-(d : ℤ)) m
            change Q.coeff m = _ at hcf
            by_contra hlt
            have hneg : ¬ (0 ≤ -(d : ℤ) + ((m 0 + m 1 : ℕ) : ℤ)) := by omega
            simp only [hneg, ↓reduceIte] at hcf
            exact hnz hcf
          obtain ⟨k₁, ⟨r₁, hr₁⟩⟩ := mem_locRing_iff.mp (mem_poly2Sub_iff.mp hQ_Tf m)
          obtain ⟨u₀, hu₀I, hu₀⟩ := hrX 0
          obtain ⟨u₁, hu₁I, hu₁⟩ := hrX 1
          let m0 := m 0
          let m1 := m 1
          have hprod_mem : u₀ ^ m0 * u₁ ^ m1 ∈ I ^ d := by
            refine Ideal.pow_le_pow_right hdeg ?_
            rw [pow_add]
            exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu₀I m0) (Ideal.pow_mem_pow hu₁I m1)
          refine ⟨k₁ + rX * (m0 + m1), algebraMap R A r₁ * (u₀ ^ m0 * u₁ ^ m1),
            (I ^ d).mul_mem_left _ hprod_mem, ?_⟩
          have hmon : MvPolynomial.monomial m (Q.coeff m) =
              MvPolynomial.C (Q.coeff m) * MvPolynomial.X 0 ^ m0 * MvPolynomial.X 1 ^ m1 := by
            rw [MvPolynomial.monomial_eq]
            have hsub : m.support ⊆ Finset.univ := Finset.subset_univ _
            rw [Finsupp.prod, Finset.prod_subset hsub (fun i _ hi ↦ by
              simp [Finsupp.notMem_support_iff.mp hi]), Fin.prod_univ_two, mul_assoc]
          rw [hmon, map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq,
            β.symm.commutes, MvPolynomial.algebraMap_eq]
          simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, halgMap_subalgebra_val, hu₀, hu₁]
          have hfr : (MvPolynomial.C (algebraMap R K r₁) : MvPolynomial (Fin 2) K) =
              MvPolynomial.C (algebraMap R K (f ^ k₁)) * MvPolynomial.C (Q.coeff m) := by
            rw [← map_mul, map_pow]
            exact congr_arg MvPolynomial.C hr₁
          rw [hfr, mul_pow, mul_pow]
          simp only [map_pow, mul_add, pow_add, pow_mul]
          ring
        let km (m : Fin 2 →₀ ℕ) : ℕ :=
          if hm : m ∈ Q.support then Classical.choose (hmon_I m hm) else 0
        let Kd : ℕ := Q.support.sup km
        refine ⟨Kd, ∑ m ∈ Q.support, if hm : m ∈ Q.support then
            algebraMap R A (f ^ (Kd - km m)) *
              Classical.choose (Classical.choose_spec (hmon_I m hm))
          else 0, (I ^ d).sum_mem fun m hm ↦ by
            simp only [hm, ↓reduceDIte]
            exact (I ^ d).mul_mem_left _
              (Classical.choose_spec (Classical.choose_spec (hmon_I m hm))).1,
          ?_⟩
        have hβQ : β.symm Q =
            ∑ m ∈ Q.support, β.symm (MvPolynomial.monomial m (Q.coeff m)) := by
          rw [← map_sum, ← MvPolynomial.as_sum Q]
        change A.val _ = _
        rw [hF_eq, hβQ, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [hm, ↓reduceDIte]
        have hspec := Classical.choose_spec (Classical.choose_spec (hmon_I m hm))
        change (algebraMap R A (f ^ (Kd - km m)) : MvPolynomial (Fin 2) K) * _ = _
        rw [halgMap_subalgebra_val, hspec.2]
        have hle : km m ≤ Kd := Finset.le_sup (f := km) hm
        have hkeq : km m = Classical.choose (hmon_I m hm) := by simp only [km, hm, ↓reduceDIte]
        rw [← mul_assoc, ← map_mul, ← map_mul, ← pow_add, ← hkeq, Nat.sub_add_cancel hle]
      let kI (n : ℤ) : ℕ := if n < 0 then Classical.choose (hneg_I (-n).toNat) else 0
      let NI : ℕ := (reesEmbed F).coeff.support.sup kI
      let Ntot : ℕ := max NA NI
      refine ⟨Ntot, ?_⟩
      change reesEmbed (MvPolynomial.C (Polynomial.C (algebraMap R K (f ^ Ntot))) * F) ∈
        reesLaurent A I
      rw [map_mul, reesEmbed_C_C]
      refine ⟨fun n ↦ ?_, fun d ↦ ?_⟩
      · rw [laurent_coeff_C_mul]
        by_cases hn : n ∈ (reesEmbed F).coeff.support
        · have hle : kA n ≤ Ntot := le_trans (Finset.le_sup (f := kA) hn) (le_max_left _ _)
          have heq : MvPolynomial.C (algebraMap R K (f ^ Ntot)) * (reesEmbed F).coeff n =
              MvPolynomial.C (algebraMap R K (f ^ (Ntot - kA n))) *
                (MvPolynomial.C (algebraMap R K (f ^ kA n)) * (reesEmbed F).coeff n) := by
            rw [← mul_assoc, ← map_mul, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
          rw [heq]
          exact A.mul_mem (hR_mem_A _) (Classical.choose_spec (hF_locA n))
        · rw [Finsupp.notMem_support_iff.mp hn, mul_zero]; exact A.zero_mem
      · rw [laurent_coeff_C_mul]
        by_cases hd0 : d = 0
        · subst hd0
          have hA0 :
              MvPolynomial.C (algebraMap R K (f ^ Ntot)) * (reesEmbed F).coeff 0 ∈ A := by
            by_cases h0 : (0 : ℤ) ∈ (reesEmbed F).coeff.support
            · have hle : kA 0 ≤ Ntot := le_trans (Finset.le_sup (f := kA) h0) (le_max_left _ _)
              have heq : MvPolynomial.C (algebraMap R K (f ^ Ntot)) * (reesEmbed F).coeff 0 =
                  MvPolynomial.C (algebraMap R K (f ^ (Ntot - kA 0))) *
                    (MvPolynomial.C (algebraMap R K (f ^ kA 0)) * (reesEmbed F).coeff 0) := by
                rw [← mul_assoc, ← map_mul, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
              rw [heq]
              exact A.mul_mem (hR_mem_A _) (Classical.choose_spec (hF_locA 0))
            · rw [Finsupp.notMem_support_iff.mp h0, mul_zero]; exact A.zero_mem
          exact ⟨⟨_, hA0⟩, by simp, by simp⟩
        · by_cases hmem : -(d : ℤ) ∈ (reesEmbed F).coeff.support
          · have hneg : -(d : ℤ) < 0 := by omega
            have htoNat : (-(-(d : ℤ))).toNat = d := by omega
            have hle : Classical.choose (hneg_I d) ≤ Ntot := by
              have h1 : kI (-(d : ℤ)) ≤ NI := Finset.le_sup (f := kI) hmem
              simp only [kI, hneg, ↓reduceIte, htoNat] at h1
              exact le_trans h1 (le_max_right _ _)
            let a0 := Classical.choose (Classical.choose_spec (hneg_I d))
            have ha0 := Classical.choose_spec (Classical.choose_spec (hneg_I d))
            refine ⟨algebraMap R A (f ^ (Ntot - Classical.choose (hneg_I d))) * a0,
              (I ^ d).mul_mem_left _ ha0.1, ?_⟩
            rw [Subalgebra.coe_mul, halgMap_subalgebra_val, ha0.2, ← mul_assoc, ← map_mul,
              ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
          · refine ⟨0, (I ^ d).zero_mem, ?_⟩
            rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]; rfl
  have hψ_norm : ∀ i : Fin 2,
      evalAtMap 0 (ψ (xiOf (x i : MvPolynomial (Fin 2) K))) = MvPolynomial.X i := by
    intro i
    have hx0 : (x i : MvPolynomial (Fin 2) K).coeff 0 = 0 := (hI_iff (x i)).mp (hx_mem i)
    have hβx0 : (β (x i : MvPolynomial (Fin 2) K)).coeff 0 = 0 := (hβ_coeff0 _).trans hx0
    rw [reesLift_xiOf β hβX0 hβ'X0 hx0 hβx0, evalAtMap_zero_xiOf hβx0]
    have hlin : ∀ j : Fin 2,
        (β (x i : MvPolynomial (Fin 2) K)).coeff (Finsupp.single j 1) =
          if i = j then 1 else 0 := by
      intro j
      change (L.toAlgHom (α.symm (x i : MvPolynomial (Fin 2) K))).coeff (Finsupp.single j 1) = _
      rw [coeff_single_map_linear L.toAlgHom hLX0 ((hα0' _).trans hx0) j]
      have hLcoeff : ∀ k : Fin 2,
          (L.toAlgHom (MvPolynomial.X k)).coeff (Finsupp.single j 1) = N k j := by
        intro k
        change (L (MvPolynomial.X k)).coeff (Finsupp.single j 1) = N k j
        rw [linAut_X, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
        have hne : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
          intro h; have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simp at this
        fin_cases j
        · simp [hne.symm]
        · simp [hne]
      rw [hLcoeff 0, hLcoeff 1]
      exact two_by_two_mul_comm_one hN_spec i j
    rw [hlin 0, hlin 1]
    fin_cases i <;> simp
  exact ⟨ψ, hψ_loc, hψ_norm⟩

/-- Step 8a: Passing a Rees trivialization from `R_a` to `R_{b * a}`. -/
private lemma locRees_mul_iff
    (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A)
    (hR_mem_A : ∀ r : R, MvPolynomial.C (algebraMap R (FractionRing R) r) ∈ A)
    (ψ : MvPolynomial (Fin 2) (FractionRing R)[X] ≃ₐ[(FractionRing R)[X]]
      MvPolynomial (Fin 2) (FractionRing R)[X])
    (a b : R)
    (hψa : ∀ F, F ∈ locReesSubring A I hR_mem_A a ↔
      ψ F ∈ polySub (locRing (rSub R) (rOf a)))
    (F : MvPolynomial (Fin 2) (FractionRing R)[X]) :
    F ∈ locReesSubring A I hR_mem_A (b * a) ↔
      ψ F ∈ polySub (locRing (rSub R) (rOf (b * a))) := by
  classical
  let K := FractionRing R
  constructor
  · rintro ⟨n, hn⟩
    have h1 : MvPolynomial.C (Polynomial.C (algebraMap R K (b ^ n))) * F ∈
        locReesSubring A I hR_mem_A a := by
      refine ⟨n, ?_⟩
      have heq : MvPolynomial.C (Polynomial.C (algebraMap R K (a ^ n))) *
          (MvPolynomial.C (Polynomial.C (algebraMap R K (b ^ n))) * F) =
          MvPolynomial.C (Polynomial.C (algebraMap R K ((b * a) ^ n))) * F := by
        rw [mul_pow, map_mul, map_mul, map_mul]; ring
      rw [heq]; exact hn
    have h2 := (hψa _).mp h1
    rw [map_mul, ← MvPolynomial.algebraMap_eq, ψ.commutes, MvPolynomial.algebraMap_eq] at h2
    rw [mem_polySub_iff] at h2 ⊢
    intro m k
    have h2mk := h2 m k
    rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul] at h2mk
    obtain ⟨l, hl⟩ := mem_locRing_iff.mp h2mk
    rw [mem_locRing_iff]
    refine ⟨l + n, ?_⟩
    have heq : (rOf (b * a) : K) ^ (l + n) * ((ψ F).coeff m).coeff k =
        algebraMap R K (b ^ l * a ^ n) *
          ((rOf a : K) ^ l * (algebraMap R K (b ^ n) * ((ψ F).coeff m).coeff k)) := by
      change algebraMap R K (b * a) ^ (l + n) * ((ψ F).coeff m).coeff k =
        algebraMap R K (b ^ l * a ^ n) *
          (algebraMap R K a ^ l * (algebraMap R K (b ^ n) * ((ψ F).coeff m).coeff k))
      simp only [mul_pow, pow_add, map_mul, map_pow]; ring
    rw [heq]; exact (rSub R).mul_mem ⟨_, rfl⟩ hl
  · intro hψF
    have hclear : ∀ m k, ∃ n : ℕ,
        (algebraMap R K (b * a)) ^ n * ((ψ F).coeff m).coeff k ∈ rSub R :=
      fun m k ↦ mem_locRing_iff.mp (mem_polySub_iff.mp hψF m k)
    let nOf (m : Fin 2 →₀ ℕ) (k : ℕ) : ℕ := Classical.choose (hclear m k)
    let N : ℕ := (ψ F).support.sup fun m ↦ ((ψ F).coeff m).support.sup fun k ↦ nOf m k
    have hscale : ψ (MvPolynomial.C (Polynomial.C (algebraMap R K (b ^ N))) * F) ∈
        polySub (locRing (rSub R) (rOf a)) := by
      rw [map_mul, ← MvPolynomial.algebraMap_eq, ψ.commutes, MvPolynomial.algebraMap_eq,
        mem_polySub_iff]
      intro m k
      rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, mem_locRing_iff]
      by_cases hm : m ∈ (ψ F).support
      · by_cases hk : k ∈ ((ψ F).coeff m).support
        · have hle : nOf m k ≤ N := le_trans
            (Finset.le_sup (f := fun k' ↦ nOf m k') hk)
            (Finset.le_sup
              (f := fun m' ↦ ((ψ F).coeff m').support.sup fun k' ↦ nOf m' k') hm)
          refine ⟨N, ?_⟩
          have heq : (rOf a : K) ^ N * (algebraMap R K (b ^ N) * ((ψ F).coeff m).coeff k) =
              algebraMap R K ((b * a) ^ (N - nOf m k)) *
                ((algebraMap R K (b * a)) ^ nOf m k * ((ψ F).coeff m).coeff k) := by
            change algebraMap R K a ^ N * (algebraMap R K (b ^ N) * ((ψ F).coeff m).coeff k) = _
            simp only [map_pow, map_mul, mul_pow]
            have hpow : algebraMap R K (b * a) ^ N =
                algebraMap R K (b * a) ^ (N - nOf m k) *
                  algebraMap R K (b * a) ^ nOf m k := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            rw [mul_assoc, ← mul_assoc (algebraMap R K a ^ N), ← mul_pow,
              mul_comm (algebraMap R K a), ← map_mul, hpow, map_mul, mul_pow, mul_pow]
            ring
          rw [heq]
          exact (rSub R).mul_mem ⟨_, rfl⟩ (Classical.choose_spec (hclear m k))
        · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
          exact ⟨0, by simp [(rSub R).zero_mem]⟩
      · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero, mul_zero]
        exact ⟨0, by simp [(rSub R).zero_mem]⟩
    obtain ⟨M, hM⟩ := (hψa _).mpr hscale
    refine ⟨M + N, ?_⟩
    have heq : MvPolynomial.C (Polynomial.C (algebraMap R K ((b * a) ^ (M + N)))) * F =
        MvPolynomial.C (Polynomial.C (algebraMap R K (b ^ M * a ^ N))) *
          (MvPolynomial.C (Polynomial.C (algebraMap R K (a ^ M))) *
            (MvPolynomial.C (Polynomial.C (algebraMap R K (b ^ N))) * F)) := by
      simp only [pow_add, mul_pow, map_mul, map_pow]; ring
    rw [heq]; exact (reesSubring A I).mul_mem (algebraMap_mem_reesSubring A I hR_mem_A _) hM

/-- Step 8b: Quillen patching for the sum of two elements in the Quillen ideal `IQ`. -/
private lemma hasNormTriv_add
    (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A)
    (hR_mem_A : ∀ r : R, MvPolynomial.C (algebraMap R (FractionRing R) r) ∈ A)
    (x : Fin 2 → A) {s t : R} (hu0 : s + t ≠ 0)
    (hts : HasNormTriv A I hR_mem_A x s) (htt : HasNormTriv A I hR_mem_A x t) :
    HasNormTriv A I hR_mem_A x (s + t) := by
  let K := FractionRing R
  have hRK_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let u : R := s + t
  have huK : algebraMap R K u ≠ 0 := fun h0 ↦ hu0 (hRK_inj (by rw [h0, map_zero]))
  let S : Subring K := locRing (rSub R) (rOf u)
  let s' : S := ⟨algebraMap R K s / algebraMap R K u,
    mem_locRing_iff.mpr ⟨1, s, by
      change algebraMap R K s = algebraMap R K u ^ 1 * (algebraMap R K s / algebraMap R K u)
      rw [pow_one]; exact (mul_div_cancel₀ _ huK).symm⟩⟩
  let t' : S := ⟨algebraMap R K t / algebraMap R K u,
    mem_locRing_iff.mpr ⟨1, t, by
      change algebraMap R K t = algebraMap R K u ^ 1 * (algebraMap R K t / algebraMap R K u)
      rw [pow_one]; exact (mul_div_cancel₀ _ huK).symm⟩⟩
  have hcop : IsCoprime s' t' := by
    refine ⟨1, 1, ?_⟩
    apply Subtype.ext
    simp only [one_mul, Subring.coe_add, Subring.coe_one, s', t']
    rw [← add_div, ← map_add, div_self huK]
  have hloc_eq : ∀ (a : R) (a' : S) (m : ℕ),
      (a' : K) = algebraMap R K a / algebraMap R K (u ^ m) → 1 ≤ m →
      locRing S a' = locRing (rSub R) (rOf (u * a)) := by
    intro a a' m ha' hm1
    ext z
    rw [mem_locRing_iff, mem_locRing_iff]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨k, hk⟩ := mem_locRing_iff.mp hn
      refine ⟨k + m * n, ?_⟩
      have heq : (rOf (u * a) : K) ^ (k + m * n) * z =
          algebraMap R K (u ^ (2 * m * n) * a ^ (k + (m - 1) * n)) *
            ((rOf u : K) ^ k * ((a' : K) ^ n * z)) := by
        have hmn : (m - 1) * n + n = m * n := by
          calc (m - 1) * n + n = (m - 1 + 1) * n := by ring
            _ = m * n := by rw [Nat.sub_add_cancel hm1]
        have hpow_u : algebraMap R K u ^ (2 * m * n) * algebraMap R K u ^ k =
            algebraMap R K u ^ (k + m * n) * (algebraMap R K u ^ m) ^ n := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
        have hpow_a : algebraMap R K a ^ (k + (m - 1) * n) * algebraMap R K a ^ n =
            algebraMap R K a ^ (k + m * n) := by
          rw [← pow_add]; congr 1; omega
        have hu_pow : (algebraMap R K u ^ m) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero m huK)
        change algebraMap R K (u * a) ^ (k + m * n) * z =
          algebraMap R K (u ^ (2 * m * n) * a ^ (k + (m - 1) * n)) *
            (algebraMap R K u ^ k * ((a' : K) ^ n * z))
        rw [ha', div_pow, map_pow]
        simp only [map_mul, map_pow, mul_pow]
        calc algebraMap R K u ^ (k + m * n) * algebraMap R K a ^ (k + m * n) * z
            = (algebraMap R K u ^ (k + m * n) * algebraMap R K a ^ (k + m * n) * z) *
                (algebraMap R K u ^ m) ^ n / (algebraMap R K u ^ m) ^ n :=
              (mul_div_cancel_right₀ _ hu_pow).symm
          _ = (algebraMap R K u ^ (k + m * n) * (algebraMap R K u ^ m) ^ n) *
                algebraMap R K a ^ (k + m * n) * z / (algebraMap R K u ^ m) ^ n := by ring
          _ = (algebraMap R K u ^ (2 * m * n) * algebraMap R K u ^ k) *
                (algebraMap R K a ^ (k + (m - 1) * n) * algebraMap R K a ^ n) * z /
                  (algebraMap R K u ^ m) ^ n := by rw [← hpow_u, ← hpow_a]
          _ = algebraMap R K u ^ (2 * m * n) * algebraMap R K a ^ (k + (m - 1) * n) *
                (algebraMap R K u ^ k *
                  (algebraMap R K a ^ n / (algebraMap R K u ^ m) ^ n * z)) := by ring
      rw [heq]
      exact (rSub R).mul_mem ⟨_, rfl⟩ hk
    · rintro ⟨n, hn⟩
      refine ⟨n, mem_locRing_iff.mpr ⟨(m + 1) * n, ?_⟩⟩
      have heq : (rOf u : K) ^ ((m + 1) * n) * ((a' : K) ^ n * z) =
          (rOf (u * a) : K) ^ n * z := by
        have hu_pow : (algebraMap R K u ^ m) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero m huK)
        have hpow : algebraMap R K u ^ ((m + 1) * n) =
            algebraMap R K u ^ n * (algebraMap R K u ^ m) ^ n := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        change algebraMap R K u ^ ((m + 1) * n) * ((a' : K) ^ n * z) =
          algebraMap R K (u * a) ^ n * z
        rw [ha', div_pow, map_mul, map_pow, mul_pow, hpow]
        calc algebraMap R K u ^ n * (algebraMap R K u ^ m) ^ n *
              (algebraMap R K a ^ n / (algebraMap R K u ^ m) ^ n * z)
            = algebraMap R K u ^ n *
                (((algebraMap R K u ^ m) ^ n * algebraMap R K a ^ n) /
                  (algebraMap R K u ^ m) ^ n) * z := by ring
          _ = algebraMap R K u ^ n * algebraMap R K a ^ n * z := by
                rw [mul_div_cancel_left₀ _ hu_pow]
      rw [heq]; exact hn
  have hSs' : locRing S s' = locRing (rSub R) (rOf (u * s)) :=
    hloc_eq s s' 1 (by simp [s']) le_rfl
  have hSt' : locRing S t' = locRing (rSub R) (rOf (u * t)) :=
    hloc_eq t t' 1 (by simp [t']) le_rfl
  have hSst' : locRing S (s' * t') = locRing (rSub R) (rOf (u * (s * t))) :=
    hloc_eq (s * t) (s' * t') 2 (by
      simp only [Subring.coe_mul, s', t', map_mul, sq]; ring) (by decide)
  obtain ⟨ψs, hψs_loc, hψs_norm⟩ := hts
  obtain ⟨ψt, hψt_loc, hψt_norm⟩ := htt
  have hψs_s' : ∀ F, F ∈ locReesSubring A I hR_mem_A (u * s) ↔
      ψs F ∈ polySub (locRing S s') := by
    rw [hSs']; exact locRees_mul_iff A I hR_mem_A ψs s u hψs_loc
  have hψt_t' : ∀ F, F ∈ locReesSubring A I hR_mem_A (u * t) ↔
      ψt F ∈ polySub (locRing S t') := by
    rw [hSt']; exact locRees_mul_iff A I hR_mem_A ψt t u hψt_loc
  have hψs_st' : ∀ F, F ∈ locReesSubring A I hR_mem_A (u * (s * t)) ↔
      ψs F ∈ polySub (locRing S (s' * t')) := by
    rw [hSst']
    have hmul : u * (s * t) = (u * t) * s := by ring
    rw [hmul]
    exact locRees_mul_iff A I hR_mem_A ψs s (u * t) hψs_loc
  have hψt_st' : ∀ F, F ∈ locReesSubring A I hR_mem_A (u * (s * t)) ↔
      ψt F ∈ polySub (locRing S (s' * t')) := by
    rw [hSst']
    have hmul : u * (s * t) = (u * s) * t := by ring
    rw [hmul]
    exact locRees_mul_iff A I hR_mem_A ψt t (u * s) hψt_loc
  let σ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X] := ψt.symm.trans ψs
  have hσ_st : ∀ F, F ∈ polySub (locRing S (s' * t')) ↔
      σ F ∈ polySub (locRing S (s' * t')) := by
    intro F
    have h1 := hψt_st' (ψt.symm F)
    rw [AlgEquiv.apply_symm_apply] at h1
    exact h1.symm.trans (hψs_st' (ψt.symm F))
  have hσ_0 : evalAtAut 0 σ = AlgEquiv.refl := by
    apply AlgEquiv.coe_toAlgHom_injective
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change evalAtAut 0 σ (MvPolynomial.X i) = MvPolynomial.X i
    calc evalAtAut 0 σ (MvPolynomial.X i)
        = evalAtAut 0 σ (evalAtMap 0 (ψt (xiOf (x i : MvPolynomial (Fin 2) K)))) := by
          rw [hψt_norm i]
      _ = evalAtMap 0 (σ (ψt (xiOf (x i : MvPolynomial (Fin 2) K)))) :=
          (evalAtMap_comp_aut 0 σ _).symm
      _ = evalAtMap 0 (ψs (xiOf (x i : MvPolynomial (Fin 2) K))) := by
          simp [σ]
      _ = MvPolynomial.X i := hψs_norm i
  obtain ⟨σ₁, σ₂, hσ₁_s, hσ₂_t, hσ₁_0, _, hσ_eq⟩ :=
    quillen_axiom_q_fin_two hcop σ hσ_st hσ_0
  let ψ : MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X] := ψs.trans σ₁.symm
  have hψ_eq_t : ψ = ψt.trans σ₂ := by
    apply AlgEquiv.ext
    intro F
    have h1 := congr_arg (fun e ↦ e (ψt F)) hσ_eq
    simp only [AlgEquiv.trans_apply, σ, AlgEquiv.symm_apply_apply] at h1
    change σ₁.symm (ψs F) = σ₂ (ψt F)
    rw [← h1, AlgEquiv.symm_apply_apply]
  have hlocC_inf : ∀ F, F ∈ locReesSubring A I hR_mem_A u ↔
      F ∈ locReesSubring A I hR_mem_A (u * s) ∧ F ∈ locReesSubring A I hR_mem_A (u * t) := by
    intro F
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨⟨n, ?_⟩, ⟨n, ?_⟩⟩
      · have heq : MvPolynomial.C (Polynomial.C (algebraMap R K ((u * s) ^ n))) * F =
            MvPolynomial.C (Polynomial.C (algebraMap R K (s ^ n))) *
              (MvPolynomial.C (Polynomial.C (algebraMap R K (u ^ n))) * F) := by
          rw [mul_pow, map_mul, map_mul, map_mul]; ring
        rw [heq]; exact (reesSubring A I).mul_mem (algebraMap_mem_reesSubring A I hR_mem_A _) hn
      · have heq : MvPolynomial.C (Polynomial.C (algebraMap R K ((u * t) ^ n))) * F =
            MvPolynomial.C (Polynomial.C (algebraMap R K (t ^ n))) *
              (MvPolynomial.C (Polynomial.C (algebraMap R K (u ^ n))) * F) := by
          rw [mul_pow, map_mul, map_mul, map_mul]; ring
        rw [heq]; exact (reesSubring A I).mul_mem (algebraMap_mem_reesSubring A I hR_mem_A _) hn
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      obtain ⟨a, b, hab⟩ := IsCoprime.pow (m := m) (n := n) hcop
      obtain ⟨p₁, ⟨ra, hra⟩⟩ := mem_locRing_iff.mp a.2
      obtain ⟨p₂, ⟨rb, hrb⟩⟩ := mem_locRing_iff.mp b.2
      let p := max p₁ p₂
      have habK : (a : K) * (s' : K) ^ m + (b : K) * (t' : K) ^ n = 1 := by
        simpa only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow,
          Subring.coe_one] using congr_arg Subtype.val hab
      refine ⟨p + 2 * m + 2 * n, ?_⟩
      have hid : algebraMap R K (u ^ (p + 2 * m + 2 * n)) =
          algebraMap R K (ra * u ^ (p - p₁ + 2 * n)) * algebraMap R K ((u * s) ^ m) +
          algebraMap R K (rb * u ^ (p - p₂ + 2 * m)) * algebraMap R K ((u * t) ^ n) := by
        have ha' : algebraMap R K ra = algebraMap R K u ^ p₁ * (a : K) := hra
        have hb' : algebraMap R K rb = algebraMap R K u ^ p₂ * (b : K) := hrb
        have h1 : algebraMap R K (ra * u ^ (p - p₁ + 2 * n)) * algebraMap R K ((u * s) ^ m) =
            algebraMap R K u ^ (p + 2 * m + 2 * n) * ((a : K) * (s' : K) ^ m) := by
          simp only [map_mul, map_pow, mul_pow, ha', s', div_pow]
          have hpp₁ : p₁ + (p - p₁ + 2 * n) + m + m = p + 2 * m + 2 * n := by
            have := Nat.add_sub_of_le (le_max_left p₁ p₂); omega
          have hum : algebraMap R K u ^ m ≠ 0 := pow_ne_zero m huK
          have hpow : algebraMap R K u ^ p₁ * algebraMap R K u ^ (p - p₁ + 2 * n) *
              algebraMap R K u ^ m * algebraMap R K u ^ m =
              algebraMap R K u ^ (p + 2 * m + 2 * n) := by
            rw [← pow_add, ← pow_add, ← pow_add, hpp₁]
          calc algebraMap R K u ^ p₁ * (a : K) * algebraMap R K u ^ (p - p₁ + 2 * n) *
                (algebraMap R K u ^ m * algebraMap R K s ^ m)
              = (algebraMap R K u ^ p₁ * (a : K) * algebraMap R K u ^ (p - p₁ + 2 * n) *
                  (algebraMap R K u ^ m * algebraMap R K s ^ m)) *
                    algebraMap R K u ^ m / algebraMap R K u ^ m :=
                (mul_div_cancel_right₀ _ hum).symm
            _ = (algebraMap R K u ^ p₁ * algebraMap R K u ^ (p - p₁ + 2 * n) *
                  algebraMap R K u ^ m * algebraMap R K u ^ m) *
                    ((a : K) * (algebraMap R K s ^ m / algebraMap R K u ^ m)) := by ring
            _ = algebraMap R K u ^ (p + 2 * m + 2 * n) *
                  ((a : K) * (algebraMap R K s ^ m / algebraMap R K u ^ m)) := by rw [hpow]
        have h2 : algebraMap R K (rb * u ^ (p - p₂ + 2 * m)) * algebraMap R K ((u * t) ^ n) =
            algebraMap R K u ^ (p + 2 * m + 2 * n) * ((b : K) * (t' : K) ^ n) := by
          simp only [map_mul, map_pow, mul_pow, hb', t', div_pow]
          have hpp₂ : p₂ + (p - p₂ + 2 * m) + n + n = p + 2 * m + 2 * n := by
            have := Nat.add_sub_of_le (le_max_right p₁ p₂); omega
          have hun : algebraMap R K u ^ n ≠ 0 := pow_ne_zero n huK
          have hpow : algebraMap R K u ^ p₂ * algebraMap R K u ^ (p - p₂ + 2 * m) *
              algebraMap R K u ^ n * algebraMap R K u ^ n =
              algebraMap R K u ^ (p + 2 * m + 2 * n) := by
            rw [← pow_add, ← pow_add, ← pow_add, hpp₂]
          calc algebraMap R K u ^ p₂ * (b : K) * algebraMap R K u ^ (p - p₂ + 2 * m) *
                (algebraMap R K u ^ n * algebraMap R K t ^ n)
              = (algebraMap R K u ^ p₂ * (b : K) * algebraMap R K u ^ (p - p₂ + 2 * m) *
                  (algebraMap R K u ^ n * algebraMap R K t ^ n)) *
                    algebraMap R K u ^ n / algebraMap R K u ^ n :=
                (mul_div_cancel_right₀ _ hun).symm
            _ = (algebraMap R K u ^ p₂ * algebraMap R K u ^ (p - p₂ + 2 * m) *
                  algebraMap R K u ^ n * algebraMap R K u ^ n) *
                    ((b : K) * (algebraMap R K t ^ n / algebraMap R K u ^ n)) := by ring
            _ = algebraMap R K u ^ (p + 2 * m + 2 * n) *
                  ((b : K) * (algebraMap R K t ^ n / algebraMap R K u ^ n)) := by rw [hpow]
        rw [h1, h2, ← mul_add, habK, mul_one, map_pow]
      have hF_eq :
          MvPolynomial.C (Polynomial.C (algebraMap R K (u ^ (p + 2 * m + 2 * n)))) * F =
          MvPolynomial.C (Polynomial.C (algebraMap R K (ra * u ^ (p - p₁ + 2 * n)))) *
            (MvPolynomial.C (Polynomial.C (algebraMap R K ((u * s) ^ m))) * F) +
          MvPolynomial.C (Polynomial.C (algebraMap R K (rb * u ^ (p - p₂ + 2 * m)))) *
            (MvPolynomial.C (Polynomial.C (algebraMap R K ((u * t) ^ n))) * F) := by
        rw [hid]
        simp only [map_add, map_mul]
        ring
      rw [hF_eq]
      exact (reesSubring A I).add_mem
        ((reesSubring A I).mul_mem (algebraMap_mem_reesSubring A I hR_mem_A _) hm)
        ((reesSubring A I).mul_mem (algebraMap_mem_reesSubring A I hR_mem_A _) hn)
  refine ⟨ψ, fun F ↦ ?_, fun i ↦ ?_⟩
  · have hs_iff : F ∈ locReesSubring A I hR_mem_A (u * s) ↔
        ψ F ∈ polySub (locRing S s') := by
      rw [hψs_s' F]
      change _ ↔ σ₁.symm (ψs F) ∈ _
      have h1 := hσ₁_s (σ₁.symm (ψs F))
      rw [AlgEquiv.apply_symm_apply] at h1
      exact h1.symm
    have ht_iff : F ∈ locReesSubring A I hR_mem_A (u * t) ↔
        ψ F ∈ polySub (locRing S t') := by
      rw [hψt_t' F, hψ_eq_t]
      exact hσ₂_t (ψt F)
    rw [hlocC_inf F, hs_iff, ht_iff]
    have hinf : polySub (locRing S s') ⊓ polySub (locRing S t') = polySub S := by
      rw [← polySub_inf, locRing_inf_eq_of_isCoprime hcop]
    exact ⟨fun h ↦ hinf ▸ h, fun h ↦ by
      have : ψ F ∈ polySub (locRing S s') ⊓ polySub (locRing S t') := hinf.symm ▸ h
      exact this⟩
  · change evalAtMap 0 (σ₁.symm (ψs (xiOf (x i : MvPolynomial (Fin 2) K)))) = MvPolynomial.X i
    rw [evalAtMap_comp_aut, evalAtAut_symm, hσ₁_0, hψs_norm i]
    rfl

/-- Steps 9–10: Specializing a global Rees trivialization (`HasNormTriv 1`) at `X = 1`
produces an `R`-algebra isomorphism `A ≃ₐ[R] MvPolynomial (Fin 2) R`. -/
private lemma nonempty_algEquiv_of_global_rees_triv
    (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A)
    (hR_mem_A : ∀ r : R, MvPolynomial.C (algebraMap R (FractionRing R) r) ∈ A)
    (x : Fin 2 → A)
    (htriv1 : HasNormTriv A I hR_mem_A x 1) :
    Nonempty (A ≃ₐ[R] MvPolynomial (Fin 2) R) := by
  classical
  let K := FractionRing R
  have hRK_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨ψ, hψ_loc, _⟩ := htriv1
  have hC_iff : ∀ F : MvPolynomial (Fin 2) K[X],
      F ∈ reesSubring A I ↔ ψ F ∈ polySub (rSub R) := by
    intro F
    have h1 := hψ_loc F
    have hlocC1 : F ∈ locReesSubring A I hR_mem_A 1 ↔ F ∈ reesSubring A I :=
      ⟨fun ⟨n, hn⟩ ↦ by rwa [one_pow, map_one, map_one, map_one, one_mul] at hn,
       fun h ↦ ⟨0, by rwa [pow_zero, map_one, map_one, map_one, one_mul]⟩⟩
    have hr1 : rOf (1 : R) = 1 := Subtype.ext (map_one _)
    rw [hlocC1, hr1, locRing_one] at h1
    exact h1
  let θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K := evalAtAut 1 ψ
  have hθ_iff : ∀ P : MvPolynomial (Fin 2) K, P ∈ A ↔ θ P ∈ poly2Sub (rSub R) := by
    intro P
    constructor
    · intro hP
      let F : MvPolynomial (Fin 2) K[X] := zeroReesOf P
      have hFC : F ∈ reesSubring A I := by
        change reesEmbed (zeroReesOf P) ∈ reesLaurent A I
        rw [reesEmbed_zeroReesOf]
        refine ⟨fun n ↦ ?_, fun d ↦ ?_⟩
        · rw [LaurentPolynomial.C_apply]; split_ifs <;> [exact hP; exact A.zero_mem]
        · rcases d with _ | d'
          · exact ⟨⟨P, hP⟩, by simp, by rw [LaurentPolynomial.C_apply]; simp⟩
          · refine ⟨0, (I ^ (d' + 1)).zero_mem, ?_⟩
            rw [LaurentPolynomial.C_apply]
            have hne : -((d' + 1 : ℕ) : ℤ) ≠ 0 := by omega
            simp only [hne, ↓reduceIte, ZeroMemClass.coe_zero]
      have hF1 : evalAtMap 1 F = P := by
        rw [← laurentEvalOne_reesEmbed, reesEmbed_zeroReesOf, laurentEvalOne_C]
      have hψF : ψ F ∈ polySub (rSub R) := (hC_iff F).mp hFC
      have hθP : θ P = evalAtMap 1 (ψ F) := by
        rw [← hF1, evalAtMap_comp_aut]
      rw [hθP]
      refine mem_poly2Sub_iff.mpr fun m ↦ ?_
      have hmem := mem_polySub_iff.mp hψF m
      have hcoeff : (evalAtMap 1 (ψ F)).coeff m = ((ψ F).coeff m).eval 1 := by
        have hterm : ∀ m' ∈ (ψ F).support,
            (evalAtMap 1 (MvPolynomial.monomial m' ((ψ F).coeff m'))).coeff m =
              if m' = m then ((ψ F).coeff m').eval 1 else 0 := fun m' _ ↦ by
          rw [evalAtMap_monomial, MvPolynomial.coeff_monomial]
        calc (evalAtMap 1 (ψ F)).coeff m
            = (evalAtMap 1 (∑ m' ∈ (ψ F).support,
                MvPolynomial.monomial m' ((ψ F).coeff m'))).coeff m := by
              rw [← MvPolynomial.as_sum (ψ F)]
          _ = ∑ m' ∈ (ψ F).support,
                (evalAtMap 1 (MvPolynomial.monomial m' ((ψ F).coeff m'))).coeff m := by
              rw [map_sum, MvPolynomial.coeff_sum]
          _ = ∑ m' ∈ (ψ F).support, if m' = m then ((ψ F).coeff m').eval 1 else 0 :=
              Finset.sum_congr rfl hterm
          _ = ((ψ F).coeff m).eval 1 := by
              by_cases hm : m ∈ (ψ F).support
              · rw [Finset.sum_eq_single m]
                · simp
                · intro b _ hbm; simp [hbm]
                · intro h; exact absurd hm h
              · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.eval_zero]
                refine Finset.sum_eq_zero fun b hb ↦ ?_
                have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
                simp [hbm]
      rw [hcoeff, Polynomial.eval_eq_sum_range]
      refine (rSub R).sum_mem fun k _ ↦
        (rSub R).mul_mem (hmem k) ((rSub R).pow_mem (rSub R).one_mem k)
    · intro hθP
      let G : MvPolynomial (Fin 2) K[X] := MvPolynomial.map Polynomial.C (θ P)
      have hG_mem : G ∈ polySub (rSub R) := by
        rw [mem_polySub_iff]
        intro m k
        rw [MvPolynomial.coeff_map, Polynomial.coeff_C]
        split_ifs
        · exact mem_poly2Sub_iff.mp hθP m
        · exact (rSub R).zero_mem
      have hG1 : evalAtMap 1 G = θ P := by
        have hmap1 : ∀ Q : MvPolynomial (Fin 2) K,
            evalAtMap 1 (MvPolynomial.map Polynomial.C Q) = Q := fun Q ↦ by
          induction Q using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq => simp only [map_add, hp, hq]
          | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, evalAtMap_X, hp]
        exact hmap1 (θ P)
      let F : MvPolynomial (Fin 2) K[X] := ψ.symm G
      have hFC : F ∈ reesSubring A I := (hC_iff F).mpr (by simpa [F] using hG_mem)
      have hθ_eq : θ (evalAtMap 1 F) = θ P := by
        change evalAtAut 1 ψ (evalAtMap 1 F) = θ P
        rw [← evalAtMap_comp_aut, AlgEquiv.apply_symm_apply, hG1]
      have hP_eq : P = evalAtMap 1 F := (θ.injective hθ_eq).symm
      rw [hP_eq, ← laurentEvalOne_reesEmbed, laurentEvalOne_eq_sum]
      exact A.sum_mem fun n _ ↦ hFC.1 n
  let eRsub : R ≃+* rSub R := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun x y h ↦ hRK_inj (congr_arg Subtype.val h), (algebraMap R K).rangeRestrict_surjective⟩
  let polyRtoK : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) K :=
    MvPolynomial.mapAlgHom (Algebra.ofId R K)
  have hpolyR_inj : Function.Injective polyRtoK :=
    MvPolynomial.map_injective (algebraMap R K) hRK_inj
  have hpolyR_mem : ∀ Q : MvPolynomial (Fin 2) R, polyRtoK Q ∈ poly2Sub (rSub R) := by
    intro Q
    refine mem_poly2Sub_iff.mpr fun m ↦ ?_
    change (MvPolynomial.map (algebraMap R K) Q).coeff m ∈ rSub R
    rw [MvPolynomial.coeff_map]
    exact ⟨Q.coeff m, rfl⟩
  have hpolyR_surj : ∀ P : MvPolynomial (Fin 2) K, P ∈ poly2Sub (rSub R) →
      ∃ Q : MvPolynomial (Fin 2) R, polyRtoK Q = P := by
    intro P hP
    refine ⟨MvPolynomial.map eRsub.symm.toRingHom
      (∑ m ∈ P.support,
        MvPolynomial.monomial m (⟨P.coeff m, mem_poly2Sub_iff.mp hP m⟩ : rSub R)),
      ?_⟩
    ext m
    change (MvPolynomial.map (algebraMap R K) _).coeff m = P.coeff m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]
        exact congr_arg Subtype.val
          (eRsub.apply_symm_apply ⟨P.coeff m, mem_poly2Sub_iff.mp hP m⟩)
      · intro b _ hbm; simp [hbm]
      · intro h; exact absurd hm h
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      have h0 : (∑ b ∈ P.support, if b = m then
          (⟨P.coeff b, mem_poly2Sub_iff.mp hP b⟩ : rSub R) else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
          simp [hbm]
      rw [h0, map_zero, map_zero]
  let fwdFun : A → MvPolynomial (Fin 2) R := fun a ↦
    Classical.choose (hpolyR_surj (θ (a : MvPolynomial (Fin 2) K)) ((hθ_iff _).mp a.2))
  have hfwd_spec : ∀ a : A, polyRtoK (fwdFun a) = θ (a : MvPolynomial (Fin 2) K) := fun a ↦
    Classical.choose_spec (hpolyR_surj (θ (a : MvPolynomial (Fin 2) K)) ((hθ_iff _).mp a.2))
  let bwdFun : MvPolynomial (Fin 2) R → A := fun Q ↦
    ⟨θ.symm (polyRtoK Q),
      (hθ_iff _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact hpolyR_mem Q)⟩
  exact ⟨
    { toFun := fwdFun
      invFun := bwdFun
      left_inv := fun a ↦ Subtype.ext (by
        change θ.symm (polyRtoK (fwdFun a)) = (a : MvPolynomial (Fin 2) K)
        rw [hfwd_spec, AlgEquiv.symm_apply_apply])
      right_inv := fun Q ↦ hpolyR_inj (by
        rw [hfwd_spec]; change θ (θ.symm (polyRtoK Q)) = polyRtoK Q
        exact AlgEquiv.apply_symm_apply θ _)
      map_mul' := fun x y ↦ hpolyR_inj (by
        rw [map_mul, hfwd_spec, hfwd_spec, hfwd_spec, Subalgebra.coe_mul, map_mul])
      map_add' := fun x y ↦ hpolyR_inj (by
        rw [map_add, hfwd_spec, hfwd_spec, hfwd_spec, Subalgebra.coe_add, map_add])
      commutes' := fun r ↦ hpolyR_inj (by
        rw [hfwd_spec, halgMap_subalgebra_val, ← MvPolynomial.algebraMap_eq, θ.commutes,
          MvPolynomial.algebraMap_eq, polyRtoK.commutes]
        rfl) }⟩

end Helpers

section MainTheorem

/-- **Bass–Connell–Wright / Quillen Patching for Locally Plane Algebras over a PID**:
if `R` is a principal ideal domain and `B` is a flat finite-type `R`-algebra whose localization
at every prime ideal `p` of `R` is isomorphic to `MvPolynomial (Fin 2) (Localization.AtPrime p)`,
then `B ≃ₐ[R] MvPolynomial (Fin 2) R`. -/
public theorem nonempty_algEquiv_mvPolynomial_fin_two_of_locally_plane_pid
    {R B : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [Module.Flat R B]
    (hloc : ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((Localization.AtPrime p ⊗[R] B) ≃ₐ[Localization.AtPrime p]
        MvPolynomial (Fin 2) (Localization.AtPrime p))) :
    Nonempty (B ≃ₐ[R] MvPolynomial (Fin 2) R) := by
  classical
  obtain ⟨A, eBA, I, x, hI_iff, hR_mem_A, hx_mem, hI2_iff, hx_span, hspread⟩ :=
    exists_embedded_spread_and_cotangent_generators hloc
  let IQ : Ideal R :=
    { carrier := { s : R | s = 0 ∨ HasNormTriv A I hR_mem_A x s }
      zero_mem' := Or.inl rfl
      smul_mem' := fun r {s} hs ↦ by
        change r * s = 0 ∨ HasNormTriv A I hR_mem_A x (r * s)
        by_cases hr : r = 0
        · exact Or.inl (by rw [hr, zero_mul])
        · rcases hs with rfl | ⟨ψ, hψ_loc, hψ_norm⟩
          · exact Or.inl (mul_zero r)
          · exact Or.inr ⟨ψ, locRees_mul_iff A I hR_mem_A ψ s r hψ_loc, hψ_norm⟩
      add_mem' := fun {s t} hs ht ↦ by
        rcases hs with rfl | hts
        · simpa using ht
        · rcases ht with rfl | htt
          · simpa using Or.inr hts
          · by_cases hu0 : s + t = 0
            · exact Or.inl hu0
            · exact Or.inr (hasNormTriv_add A I hR_mem_A x hu0 hts htt) }
  have hIQ_top : IQ = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪_max, hIQle⟩ := Ideal.exists_le_maximal IQ hne
    have h𝔪_prime : 𝔪.IsPrime := h𝔪_max.isPrime
    obtain ⟨f, hf𝔪, α, hα0, hα0', hαloc⟩ := hspread 𝔪
    have hf0 : f ≠ 0 := fun h0 ↦ hf𝔪 (h0 ▸ 𝔪.zero_mem)
    have htriv : HasNormTriv A I hR_mem_A x f :=
      exists_local_norm_triv A I x hI_iff hR_mem_A hx_mem hI2_iff hx_span f hf0 α hα0 hα0' hαloc
    exact hf𝔪 (hIQle (Or.inr htriv))
  have h1_mem : (1 : R) ∈ IQ := by rw [hIQ_top]; trivial
  have htriv1 : HasNormTriv A I hR_mem_A x 1 := h1_mem.resolve_left one_ne_zero
  obtain ⟨eAPoly⟩ := nonempty_algEquiv_of_global_rees_triv A I hR_mem_A x htriv1
  exact ⟨eBA.trans eAPoly⟩

end MainTheorem

end Polynomial.PlaneFibration
