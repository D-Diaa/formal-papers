module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.LatticeTwists

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The Bernstein–Lusztig Bases and Faithfulness of the Coweight Subalgebra

This module completes the Bernstein–Lusztig structure theorem for any `R`-algebra `A` equipped with
an `IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A` over an arbitrary commutative ring `R` and unit
`qHalf : Rˣ`:

1. **Dominant and alcove-shift factorizations**: for every dominant coweight `ν` (and in particular
   every strictly dominant coweight) and permutation `σ ∈ S_n`,
   `H.basis (coweightElem ν) * H.basis (finiteWeylElem σ) = H.basis ⟨ν, σ⟩`, while
   `T_{omegaShift n}` and `T_{(omegaShift n)⁻¹}` factor as single monomials
   `qHalf^c • Θ_{±e_k} * T_{γ^{±1}}`.
2. **Unitriangular finite-Weyl length filtration**: with respect to the finite Weyl length
   filtration `F_{< m} = span { Θ_ν T_τ | ℓ(τ) < m }`, every right product `T_σ Θ_lam` is congruent
   modulo `F_{< ℓ(σ)}` to `Θ_{σ(lam)} T_σ`.
3. **Left and right Bernstein–Lusztig bases and injectivity**: `(lam, σ) ↦ Θ_lam T_σ` and
   `(σ, lam) ↦ T_σ Θ_lam` form `R`-linear bases `PadicGroups.bernsteinLeftBasis` and
   `PadicGroups.bernsteinRightBasis` of `A`, and `PadicGroups.bernsteinSubalgHom` is injective
   (`PadicGroups.bernsteinSubalgHom_injective`).

## Main declarations

* `PadicGroups.bernsteinBasis_coweight_mul_finiteWeyl`,
  `PadicGroups.bernsteinBasis_strictDominant_mul_finiteWeyl`
* `PadicGroups.bernsteinBasis_omegaShift`, `PadicGroups.bernsteinBasis_omegaShift_inv`
* `PadicGroups.bernsteinLeftFamily`, `PadicGroups.bernsteinLeftBasis`
* `PadicGroups.bernsteinRightFamily`, `PadicGroups.bernsteinRightBasis`
* `PadicGroups.bernsteinSubalgHom_injective`

## References

* G. Lusztig (1989), *Affine Hecke algebras and their graded version*, J. Amer. Math. Soc. 2,
  599–635.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
* A. Ram (2003), *Affine Hecke algebras and generalized standard Young tableaux*, J. Algebra 260,
  367–415.
-/

@[expose] public section

namespace PadicGroups

private lemma isDominantCoweight_iff {n : ℕ} {μ : CoweightLattice n} :
    IsDominantCoweight μ ↔ ∀ i j : Fin n, i ≤ j → μ j ≤ μ i :=
  Iff.rfl

private lemma coweightElem_coweight {n : ℕ} (μ : CoweightLattice n) :
    (coweightElem μ).coweight = μ :=
  rfl

private lemma coweightElem_perm {n : ℕ} (μ : CoweightLattice n) :
    (coweightElem μ).perm = 1 :=
  rfl

private lemma finiteWeylElem_coweight {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (finiteWeylElem σ).coweight = 0 :=
  rfl

private lemma finiteWeylElem_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (finiteWeylElem σ).perm = σ :=
  rfl

private lemma simpleFiniteRefl_coweight {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).coweight = 0 :=
  rfl

private lemma simpleFiniteRefl_perm {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).perm = Equiv.swap i ⟨i.val + 1, hi⟩ :=
  rfl

private lemma omegaShift_coweight {n : ℕ} [NeZero n] (k : Fin n) :
    (omegaShift n).coweight k = if k.val = n - 1 then 1 else 0 :=
  rfl

private lemma omegaShift_perm {n : ℕ} [NeZero n] :
    (omegaShift n).perm = omegaPerm n :=
  rfl

section BernsteinBases

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-! ### 1. Dominant Coweight × Finite Weyl Factorizations and Alcove Shift Monomials -/

/-- For any dominant coweight `ν` and finite Weyl permutation `σ`,
`T_{(ν, 1)} * T_{(0, σ)} = T_{(ν, σ)}`. -/
theorem bernsteinBasis_coweight_mul_finiteWeyl (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {ν : CoweightLattice n} (hν : IsDominantCoweight ν) (σ : Equiv.Perm (Fin n)) :
    H.basis (coweightElem ν) * H.basis (finiteWeylElem σ) = H.basis ⟨ν, σ⟩ := by
  have _ := qHalf
  have hlen : iwahoriLength (coweightElem ν * finiteWeylElem σ) =
      iwahoriLength (coweightElem ν) + iwahoriLength (finiteWeylElem σ) := by
    rw [coweightElem_mul_finiteWeylElem]
    exact bernsteinIwahoriLength_coweight_mul_finiteWeyl hν σ
  rw [H.mul_of_length_add _ _ hlen, coweightElem_mul_finiteWeylElem]

/-- Strictly dominant coweight specialization `T_{(ν, 1)} * T_{(0, σ)} = T_{(ν, σ)}`. -/
theorem bernsteinBasis_strictDominant_mul_finiteWeyl (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {ν : CoweightLattice n} (hν : ∀ a b : Fin n, a < b → ν b + 1 ≤ ν a)
    (σ : Equiv.Perm (Fin n)) :
    H.basis (coweightElem ν) * H.basis (finiteWeylElem σ) = H.basis ⟨ν, σ⟩ := by
  have hdom : IsDominantCoweight ν := by
    rw [isDominantCoweight_iff]
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 := hν a b hlt
      omega
  exact bernsteinBasis_coweight_mul_finiteWeyl qHalf H hdom σ

/-- Explicit factorization of `T_{omegaShift n}` as a left Bernstein–Lusztig monomial. -/
theorem bernsteinBasis_omegaShift [NeZero n] (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    let eLast : CoweightLattice n := Pi.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1
    H.basis (omegaShift n) =
      algebraMap R A ((qHalf ^ (-twoRhoEval (-eLast)) : Rˣ) : R) *
        bernsteinTheta qHalf H eLast *
        H.basis (finiteWeylElem (omegaPerm n)) := by
  intro eLast
  let zn : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have heLast : eLast = Pi.single zn 1 := rfl
  have hdom : IsDominantCoweight (-eLast) := by
    rw [isDominantCoweight_iff, heLast]
    intro i j hij
    simp only [Pi.neg_apply]
    by_cases hiz : i = zn
    · have hijv : i.val ≤ j.val := hij
      have hjlt : j.val < n := j.isLt
      have hizv : i.val = n - 1 := congrArg Fin.val hiz
      have hjz : j = zn := Fin.ext (by omega)
      rw [hiz, hjz]
    · rw [Pi.single_eq_of_ne hiz, neg_zero]
      by_cases hjz : j = zn
      · rw [hjz, Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hjz, neg_zero]
  have hprod : finiteWeylElem (omegaPerm n) * (omegaShift n)⁻¹ = coweightElem (-eLast) := by
    apply ExtendedAffineWeyl.ext
    · funext k
      rw [heLast]
      simp only [ExtendedAffineWeyl.mul_coweight, finiteWeylElem_coweight, finiteWeylElem_perm,
        ExtendedAffineWeyl.inv_coweight, omegaShift_perm, Pi.add_apply, Pi.zero_apply, zero_add,
        coweightPermAct_apply, Pi.neg_apply, omegaShift_coweight, coweightElem_coweight]
      by_cases hk : k = zn
      · subst hk
        rw [Pi.single_eq_same]
        simp [zn]
      · have hkv : k.val ≠ n - 1 := fun h ↦ hk (Fin.ext h)
        rw [Pi.single_eq_of_ne hk]
        simp [hkv]
    · simp [finiteWeylElem_perm, omegaShift_perm, coweightElem_perm]
  have hlen_inv : iwahoriLength ((omegaShift n)⁻¹) = 0 := by
    rw [← one_mul ((omegaShift n)⁻¹), bernsteinIwahoriLength_mul_omegaShift_inv, iwahoriLength_one]
  have hlen_add :
      iwahoriLength (finiteWeylElem (omegaPerm n) * (omegaShift n)⁻¹) =
        iwahoriLength (finiteWeylElem (omegaPerm n)) + iwahoriLength ((omegaShift n)⁻¹) := by
    rw [bernsteinIwahoriLength_mul_omegaShift_inv, hlen_inv, add_zero]
  have hmul_hecke :
      H.basis (finiteWeylElem (omegaPerm n)) * H.basis ((omegaShift n)⁻¹) =
        H.basis (coweightElem (-eLast)) := by
    rw [H.mul_of_length_add _ _ hlen_add, hprod]
  have hom_cancel : H.basis ((omegaShift n)⁻¹) * H.basis (omegaShift n) = 1 := by
    have hl : iwahoriLength ((omegaShift n)⁻¹ * omegaShift n) =
        iwahoriLength ((omegaShift n)⁻¹) + iwahoriLength (omegaShift n) := by
      rw [inv_mul_cancel, iwahoriLength_one, hlen_inv, iwahoriLength_omegaShift]
    rw [H.mul_of_length_add _ _ hl, inv_mul_cancel, H.basis_one]
  have hγ_eq :
      H.basis (finiteWeylElem (omegaPerm n)) =
        algebraMap R A ((qHalf ^ (twoRhoEval (-eLast)) : Rˣ) : R) *
          bernsteinTheta qHalf H (-eLast) * H.basis (omegaShift n) := by
    calc
      H.basis (finiteWeylElem (omegaPerm n))
        = H.basis (finiteWeylElem (omegaPerm n)) *
            (H.basis ((omegaShift n)⁻¹) * H.basis (omegaShift n)) := by
          rw [hom_cancel, mul_one]
      _ = H.basis (coweightElem (-eLast)) * H.basis (omegaShift n) := by
          rw [← mul_assoc, hmul_hecke]
      _ = algebraMap R A ((qHalf ^ (twoRhoEval (-eLast)) : Rˣ) : R) *
            bernsteinTheta qHalf H (-eLast) * H.basis (omegaShift n) := by
          rw [bernsteinBasis_coweightElem_of_isDominant qHalf H hdom]
  let sc : A := algebraMap R A ((qHalf ^ (-twoRhoEval (-eLast)) : Rˣ) : R)
  let scPos : A := algebraMap R A ((qHalf ^ (twoRhoEval (-eLast)) : Rˣ) : R)
  have hsc_mul : sc * scPos = 1 := by
    dsimp [sc, scPos]
    rw [← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]
  have hcomm_scPos : bernsteinTheta qHalf H eLast * scPos =
      scPos * bernsteinTheta qHalf H eLast :=
    (Algebra.commutes _ _).symm
  calc
    H.basis (omegaShift n) = 1 * H.basis (omegaShift n) := (one_mul _).symm
    _ = (sc * scPos) * (bernsteinTheta qHalf H eLast * bernsteinTheta qHalf H (-eLast)) *
          H.basis (omegaShift n) := by
        rw [hsc_mul, bernsteinTheta_mul_neg, mul_one]
    _ = sc * bernsteinTheta qHalf H eLast *
          (scPos * bernsteinTheta qHalf H (-eLast) * H.basis (omegaShift n)) := by
        calc
          (sc * scPos) * (bernsteinTheta qHalf H eLast * bernsteinTheta qHalf H (-eLast)) *
              H.basis (omegaShift n)
            = sc * (scPos * bernsteinTheta qHalf H eLast) *
                bernsteinTheta qHalf H (-eLast) * H.basis (omegaShift n) := by
              simp [mul_assoc]
          _ = sc * (bernsteinTheta qHalf H eLast * scPos) *
                bernsteinTheta qHalf H (-eLast) * H.basis (omegaShift n) := by
              rw [hcomm_scPos]
          _ = sc * bernsteinTheta qHalf H eLast *
                (scPos * bernsteinTheta qHalf H (-eLast) * H.basis (omegaShift n)) := by
              simp [mul_assoc]
    _ = sc * bernsteinTheta qHalf H eLast * H.basis (finiteWeylElem (omegaPerm n)) := by
        rw [← hγ_eq]

/-- Explicit factorization of `T_{(omegaShift n)⁻¹}` as a left Bernstein–Lusztig monomial. -/
theorem bernsteinBasis_omegaShift_inv [NeZero n] (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    let eFirst : CoweightLattice n := Pi.single ⟨0, NeZero.pos n⟩ 1
    H.basis ((omegaShift n)⁻¹) =
      algebraMap R A ((qHalf ^ (-twoRhoEval eFirst) : Rˣ) : R) *
        bernsteinTheta qHalf H (-eFirst) *
        H.basis (finiteWeylElem (omegaPerm n)⁻¹) := by
  intro eFirst
  have heFirst : eFirst = Pi.single (0 : Fin n) 1 := rfl
  have hdom : IsDominantCoweight eFirst := by
    rw [isDominantCoweight_iff, heFirst]
    intro i j hij
    by_cases hjz : j = 0
    · have hijv : i.val ≤ j.val := hij
      have hjzv : j.val = 0 := congrArg Fin.val hjz
      have hiz : i = 0 := Fin.ext (by omega)
      rw [hiz, hjz]
    · rw [Pi.single_eq_of_ne hjz]
      by_cases hiz : i = 0
      · rw [hiz, Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hiz]
  have hprod : finiteWeylElem (omegaPerm n)⁻¹ * omegaShift n = coweightElem eFirst := by
    apply ExtendedAffineWeyl.ext
    · funext k
      rw [heFirst]
      simp only [ExtendedAffineWeyl.mul_coweight, finiteWeylElem_coweight, finiteWeylElem_perm,
        Pi.add_apply, Pi.zero_apply, zero_add, coweightPermAct_apply, inv_inv,
        omegaShift_coweight, coweightElem_coweight]
      by_cases hk : k = 0
      · subst hk
        have hzp : (omegaPerm n 0).val = n - 1 := omegaPerm_apply_val_zero n rfl
        rw [hzp, Pi.single_eq_same]
        simp
      · have hkv : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        have hpv : (omegaPerm n k).val = k.val - 1 := omegaPerm_apply_val_ne_zero n hkv
        have hklt : k.val < n := k.isLt
        have hne : (omegaPerm n k).val ≠ n - 1 := by omega
        rw [Pi.single_eq_of_ne hk]
        simp [hne]
    · simp [finiteWeylElem_perm, omegaShift_perm, coweightElem_perm]
  have hlen_inv : iwahoriLength ((omegaShift n)⁻¹) = 0 := by
    rw [← one_mul ((omegaShift n)⁻¹), bernsteinIwahoriLength_mul_omegaShift_inv, iwahoriLength_one]
  have hlen_add :
      iwahoriLength (finiteWeylElem (omegaPerm n)⁻¹ * omegaShift n) =
        iwahoriLength (finiteWeylElem (omegaPerm n)⁻¹) + iwahoriLength (omegaShift n) := by
    rw [bernsteinIwahoriLength_mul_omegaShift, iwahoriLength_omegaShift, add_zero]
  have hmul_hecke :
      H.basis (finiteWeylElem (omegaPerm n)⁻¹) * H.basis (omegaShift n) =
        H.basis (coweightElem eFirst) := by
    rw [H.mul_of_length_add _ _ hlen_add, hprod]
  have hom_cancel : H.basis (omegaShift n) * H.basis ((omegaShift n)⁻¹) = 1 := by
    have hl : iwahoriLength (omegaShift n * (omegaShift n)⁻¹) =
        iwahoriLength (omegaShift n) + iwahoriLength ((omegaShift n)⁻¹) := by
      rw [mul_inv_cancel, iwahoriLength_one, iwahoriLength_omegaShift, hlen_inv]
    rw [H.mul_of_length_add _ _ hl, mul_inv_cancel, H.basis_one]
  have hγ_eq :
      H.basis (finiteWeylElem (omegaPerm n)⁻¹) =
        algebraMap R A ((qHalf ^ (twoRhoEval eFirst) : Rˣ) : R) *
          bernsteinTheta qHalf H eFirst * H.basis ((omegaShift n)⁻¹) := by
    calc
      H.basis (finiteWeylElem (omegaPerm n)⁻¹)
        = H.basis (finiteWeylElem (omegaPerm n)⁻¹) *
            (H.basis (omegaShift n) * H.basis ((omegaShift n)⁻¹)) := by
          rw [hom_cancel, mul_one]
      _ = H.basis (coweightElem eFirst) * H.basis ((omegaShift n)⁻¹) := by
          rw [← mul_assoc, hmul_hecke]
      _ = algebraMap R A ((qHalf ^ (twoRhoEval eFirst) : Rˣ) : R) *
            bernsteinTheta qHalf H eFirst * H.basis ((omegaShift n)⁻¹) := by
          rw [bernsteinBasis_coweightElem_of_isDominant qHalf H hdom]
  let sc : A := algebraMap R A ((qHalf ^ (-twoRhoEval eFirst) : Rˣ) : R)
  let scPos : A := algebraMap R A ((qHalf ^ (twoRhoEval eFirst) : Rˣ) : R)
  have hsc_mul : sc * scPos = 1 := by
    dsimp [sc, scPos]
    rw [← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]
  have hcomm_scPos : bernsteinTheta qHalf H (-eFirst) * scPos =
      scPos * bernsteinTheta qHalf H (-eFirst) :=
    (Algebra.commutes _ _).symm
  calc
    H.basis ((omegaShift n)⁻¹) = 1 * H.basis ((omegaShift n)⁻¹) := (one_mul _).symm
    _ = (sc * scPos) * (bernsteinTheta qHalf H (-eFirst) * bernsteinTheta qHalf H eFirst) *
          H.basis ((omegaShift n)⁻¹) := by
        rw [hsc_mul, bernsteinTheta_neg_mul, mul_one]
    _ = sc * bernsteinTheta qHalf H (-eFirst) *
          (scPos * bernsteinTheta qHalf H eFirst * H.basis ((omegaShift n)⁻¹)) := by
        calc
          (sc * scPos) * (bernsteinTheta qHalf H (-eFirst) * bernsteinTheta qHalf H eFirst) *
              H.basis ((omegaShift n)⁻¹)
            = sc * (scPos * bernsteinTheta qHalf H (-eFirst)) *
                bernsteinTheta qHalf H eFirst * H.basis ((omegaShift n)⁻¹) := by
              simp [mul_assoc]
          _ = sc * (bernsteinTheta qHalf H (-eFirst) * scPos) *
                bernsteinTheta qHalf H eFirst * H.basis ((omegaShift n)⁻¹) := by
              rw [hcomm_scPos]
          _ = sc * bernsteinTheta qHalf H (-eFirst) *
                (scPos * bernsteinTheta qHalf H eFirst * H.basis ((omegaShift n)⁻¹)) := by
              simp [mul_assoc]
    _ = sc * bernsteinTheta qHalf H (-eFirst) * H.basis (finiteWeylElem (omegaPerm n)⁻¹) := by
        rw [← hγ_eq]

/-! ### 2. Left Bernstein–Lusztig Family, Linear Independence, and Filtration Closure -/

/-- Left Bernstein–Lusztig family `(lam, σ) ↦ Θ_lam * T_{(0, σ)}`. -/
noncomputable def bernsteinLeftFamily (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (p : CoweightLattice n × Equiv.Perm (Fin n)) : A :=
  bernsteinTheta qHalf H p.1 * H.basis (finiteWeylElem p.2)

/-- Right Bernstein–Lusztig family `(σ, lam) ↦ T_{(0, σ)} * Θ_lam`. -/
noncomputable def bernsteinRightFamily (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (p : Equiv.Perm (Fin n) × CoweightLattice n) : A :=
  H.basis (finiteWeylElem p.1) * bernsteinTheta qHalf H p.2

/-- Linear independence of the left Bernstein–Lusztig family `(lam, σ) ↦ Θ_lam * T_σ`. -/
theorem bernsteinLeftFamily_linearIndependent (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    LinearIndependent R (bernsteinLeftFamily qHalf H) := by
  rw [linearIndependent_iff']
  intro s g hsum p₀ hp₀
  let B : ℕ := ∑ p ∈ s, ∑ k : Fin n, (p.1 k).natAbs
  let μ : CoweightLattice n := fun k ↦ ((n - 1 - k.val : ℕ) : ℤ) * ((B : ℤ) + 1)
  have hdom_shift : ∀ p ∈ s, IsDominantCoweight (μ + p.1) := by
    intro p hp
    refine bernsteinIsDominant_of_adjacent fun a ha ↦ ?_
    let b : Fin n := ⟨a.val + 1, ha⟩
    have hab_ne : a ≠ b := fun h ↦ by
      have hv := congrArg Fin.val h
      change a.val = a.val + 1 at hv
      omega
    have hp_le_B : ∑ k : Fin n, (p.1 k).natAbs ≤ B :=
      Finset.single_le_sum (f := fun q : CoweightLattice n × Equiv.Perm (Fin n) ↦
        ∑ k : Fin n, (q.1 k).natAbs) (fun _ _ ↦ Nat.zero_le _) hp
    have hpair : (p.1 a).natAbs + (p.1 b).natAbs ≤ ∑ k : Fin n, (p.1 k).natAbs := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun k : Fin n ↦ (p.1 k).natAbs) (fun _ _ _ ↦ Nat.zero_le _)
      rwa [Finset.sum_pair hab_ne] at hs
    have hdiff : p.1 b - p.1 a ≤ (B : ℤ) + 1 := by omega
    have hstep_nat :
        ((n - 1 - a.val : ℕ) : ℤ) = ((n - 1 - (a.val + 1) : ℕ) : ℤ) + 1 := by omega
    change ((n - 1 - (a.val + 1) : ℕ) : ℤ) * ((B : ℤ) + 1) + p.1 b ≤
      ((n - 1 - a.val : ℕ) : ℤ) * ((B : ℤ) + 1) + p.1 a
    rw [hstep_nat, add_one_mul]
    linarith
  have hmul_zero :
      bernsteinTheta qHalf H μ * ∑ p ∈ s, g p • bernsteinLeftFamily qHalf H p = 0 := by
    rw [hsum, mul_zero]
  rw [Finset.mul_sum] at hmul_zero
  let φ : CoweightLattice n × Equiv.Perm (Fin n) → ExtendedAffineWeyl n :=
    fun p ↦ ⟨μ + p.1, p.2⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨lam₁, σ₁⟩ ⟨lam₂, σ₂⟩ heq
    have hcw : μ + lam₁ = μ + lam₂ := congrArg ExtendedAffineWeyl.coweight heq
    have hpm : σ₁ = σ₂ := congrArg ExtendedAffineWeyl.perm heq
    exact Prod.ext (add_left_cancel hcw) hpm
  have hterm : ∀ p ∈ s,
      bernsteinTheta qHalf H μ * (g p • bernsteinLeftFamily qHalf H p) =
        (g p * ((qHalf ^ (-twoRhoEval (μ + p.1)) : Rˣ) : R)) • H.basis (φ p) := by
    intro p hp
    have hd := hdom_shift p hp
    unfold bernsteinLeftFamily
    rw [mul_smul_comm, ← mul_assoc, ← bernsteinTheta_add,
      bernsteinTheta_of_isDominant qHalf H hd, mul_assoc,
      bernsteinBasis_coweight_mul_finiteWeyl qHalf H hd p.2,
      ← Algebra.smul_def, smul_smul]
  rw [Finset.sum_congr rfl hterm] at hmul_zero
  have hli_φ : LinearIndependent R (H.basis ∘ φ) := H.basis.linearIndependent.comp φ hφ_inj
  have hcoeff_zero :
      g p₀ * ((qHalf ^ (-twoRhoEval (μ + p₀.1)) : Rˣ) : R) = 0 :=
    linearIndependent_iff'.mp hli_φ s
      (fun p ↦ g p * ((qHalf ^ (-twoRhoEval (μ + p.1)) : Rˣ) : R)) hmul_zero p₀ hp₀
  calc
    g p₀ = g p₀ *
        (((qHalf ^ (-twoRhoEval (μ + p₀.1)) : Rˣ) : R) *
          ((qHalf ^ (twoRhoEval (μ + p₀.1)) : Rˣ) : R)) := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
    _ = (g p₀ * ((qHalf ^ (-twoRhoEval (μ + p₀.1)) : Rˣ) : R)) *
          ((qHalf ^ (twoRhoEval (μ + p₀.1)) : Rˣ) : R) := by rw [mul_assoc]
    _ = 0 := by rw [hcoeff_zero, zero_mul]

private noncomputable def leftFiltration (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) (m : ℕ) : Submodule R A :=
  Submodule.span R
    { x : A | ∃ (lam : CoweightLattice n) (τ : Equiv.Perm (Fin n)),
        iwahoriLength (finiteWeylElem τ) < m ∧ x = bernsteinLeftFamily qHalf H (lam, τ) }

private lemma leftFiltration_mono (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    leftFiltration qHalf H m₁ ≤ leftFiltration qHalf H m₂ := by
  refine Submodule.span_mono ?_
  rintro x ⟨lam, τ, hlt, rfl⟩
  exact ⟨lam, τ, lt_of_lt_of_le hlt hle, rfl⟩

private lemma leftFiltration_le_span (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) (m : ℕ) :
    leftFiltration qHalf H m ≤ Submodule.span R (Set.range (bernsteinLeftFamily qHalf H)) := by
  refine Submodule.span_mono ?_
  rintro x ⟨lam, τ, _, rfl⟩
  exact ⟨(lam, τ), rfl⟩

private lemma mem_leftFiltration_gen (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (lam : CoweightLattice n) (τ : Equiv.Perm (Fin n)) {m : ℕ}
    (hlt : iwahoriLength (finiteWeylElem τ) < m) :
    bernsteinLeftFamily qHalf H (lam, τ) ∈ leftFiltration qHalf H m :=
  Submodule.subset_span ⟨lam, τ, hlt, rfl⟩

private lemma leftSpan_theta_mul (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) (ν : CoweightLattice n)
    {x : A} (hx : x ∈ Submodule.span R (Set.range (bernsteinLeftFamily qHalf H))) :
    bernsteinTheta qHalf H ν * x ∈
      Submodule.span R (Set.range (bernsteinLeftFamily qHalf H)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨lam, τ⟩, rfl⟩
    unfold bernsteinLeftFamily
    rw [← mul_assoc, ← bernsteinTheta_add]
    exact Submodule.subset_span ⟨(ν + lam, τ), rfl⟩
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  · intro r y _ hy
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hy

private lemma basis_finiteWeyl_mul_simpleFiniteRefl (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (τ : Equiv.Perm (Fin n)) (i : Fin n) (hi : i.val + 1 < n) :
    let s := Equiv.swap i ⟨i.val + 1, hi⟩
    (iwahoriLength (finiteWeylElem (τ * s)) = iwahoriLength (finiteWeylElem τ) + 1 ∧
        H.basis (finiteWeylElem τ) * H.basis (simpleFiniteRefl i hi) =
          H.basis (finiteWeylElem (τ * s))) ∨
      (iwahoriLength (finiteWeylElem τ) = iwahoriLength (finiteWeylElem (τ * s)) + 1 ∧
        H.basis (finiteWeylElem τ) * H.basis (simpleFiniteRefl i hi) =
          ((qHalf : R) ^ 2 - 1) • H.basis (finiteWeylElem τ) +
            ((qHalf : R) ^ 2) • H.basis (finiteWeylElem (τ * s))) := by
  intro s
  have hprod1 : finiteWeylElem τ * simpleFiniteRefl i hi = finiteWeylElem (τ * s) := by
    apply ExtendedAffineWeyl.ext
    · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
    · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, s]
  rcases bernsteinFiniteWeyl_mul_swap_cases τ i hi with ⟨_, hinc⟩ | ⟨_, hdec⟩
  · left
    refine ⟨hinc, ?_⟩
    have hl : iwahoriLength (finiteWeylElem τ * simpleFiniteRefl i hi) =
        iwahoriLength (finiteWeylElem τ) + iwahoriLength (simpleFiniteRefl i hi) := by
      rw [hprod1, hinc, bernsteinIwahoriLength_simpleFiniteRefl]
    rw [H.mul_of_length_add _ _ hl, hprod1]
  · right
    refine ⟨hdec, ?_⟩
    have hprod2 : finiteWeylElem (τ * s) * simpleFiniteRefl i hi = finiteWeylElem τ := by
      apply ExtendedAffineWeyl.ext
      · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
      · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, s, mul_assoc]
    have hl2 : iwahoriLength (finiteWeylElem (τ * s) * simpleFiniteRefl i hi) =
        iwahoriLength (finiteWeylElem (τ * s)) + iwahoriLength (simpleFiniteRefl i hi) := by
      rw [hprod2, hdec, bernsteinIwahoriLength_simpleFiniteRefl]
    have hTτ : H.basis (finiteWeylElem τ) =
        H.basis (finiteWeylElem (τ * s)) * H.basis (simpleFiniteRefl i hi) := by
      rw [H.mul_of_length_add _ _ hl2, hprod2]
    have hsq := bernsteinSimpleFiniteRefl_sq_eq qHalf H i hi
    calc
      H.basis (finiteWeylElem τ) * H.basis (simpleFiniteRefl i hi)
        = H.basis (finiteWeylElem (τ * s)) *
            (H.basis (simpleFiniteRefl i hi) * H.basis (simpleFiniteRefl i hi)) := by
          rw [← mul_assoc, ← hTτ]
      _ = H.basis (finiteWeylElem (τ * s)) *
            (algebraMap R A ((qHalf : R) ^ 2 - 1) * H.basis (simpleFiniteRefl i hi) +
              algebraMap R A ((qHalf : R) ^ 2)) := by
          rw [hsq]
      _ = ((qHalf : R) ^ 2 - 1) • H.basis (finiteWeylElem τ) +
            ((qHalf : R) ^ 2) • H.basis (finiteWeylElem (τ * s)) := by
          rw [mul_add, Algebra.smul_def, Algebra.smul_def]
          have hc1 : H.basis (finiteWeylElem (τ * s)) * algebraMap R A ((qHalf : R) ^ 2 - 1) =
              algebraMap R A ((qHalf : R) ^ 2 - 1) * H.basis (finiteWeylElem (τ * s)) :=
            (Algebra.commutes _ _).symm
          have hc2 : H.basis (finiteWeylElem (τ * s)) * algebraMap R A ((qHalf : R) ^ 2) =
              algebraMap R A ((qHalf : R) ^ 2) * H.basis (finiteWeylElem (τ * s)) :=
            (Algebra.commutes _ _).symm
          rw [← mul_assoc, hc1, mul_assoc, ← hTτ, hc2]

private lemma leftFiltration_mul_simpleFiniteRefl (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {m : ℕ} {x : A} (hx : x ∈ leftFiltration qHalf H m) (i : Fin n) (hi : i.val + 1 < n) :
    x * H.basis (simpleFiniteRefl i hi) ∈ leftFiltration qHalf H (m + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨lam, τ, hlt, rfl⟩
    unfold bernsteinLeftFamily
    dsimp only
    rw [mul_assoc]
    rcases basis_finiteWeyl_mul_simpleFiniteRefl qHalf H τ i hi with ⟨hinc, heq⟩ | ⟨hdec, heq⟩
    · rw [heq]
      exact mem_leftFiltration_gen qHalf H lam _ (by omega)
    · rw [heq, mul_add, mul_smul_comm, mul_smul_comm]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact mem_leftFiltration_gen qHalf H lam τ (by omega)
      · exact mem_leftFiltration_gen qHalf H lam _ (by omega)
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [add_mul]
    exact Submodule.add_mem _ hy hz
  · intro r y _ hy
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hy

private lemma leftSpan_mul_finiteWeyl (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (σ : Equiv.Perm (Fin n)) {x : A}
    (hx : x ∈ Submodule.span R (Set.range (bernsteinLeftFamily qHalf H))) :
    x * H.basis (finiteWeylElem σ) ∈
      Submodule.span R (Set.range (bernsteinLeftFamily qHalf H)) := by
  have hind : ∀ m : ℕ, ∀ τ : Equiv.Perm (Fin n), iwahoriLength (finiteWeylElem τ) = m →
      ∀ {y : A}, y ∈ Submodule.span R (Set.range (bernsteinLeftFamily qHalf H)) →
        y * H.basis (finiteWeylElem τ) ∈
          Submodule.span R (Set.range (bernsteinLeftFamily qHalf H)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro τ hτ y hy
        by_cases hm0 : m = 0
        · subst hm0
          have hτ1 : τ = 1 := bernsteinFiniteWeyl_eq_one_of_length_zero hτ
          rw [hτ1, finiteWeylElem_one, H.basis_one, mul_one]
          exact hy
        · have hpos : 0 < iwahoriLength (finiteWeylElem τ) := by omega
          rcases bernsteinFiniteWeyl_right_descent hpos with ⟨i, hi, hdec⟩
          let s := Equiv.swap i ⟨i.val + 1, hi⟩
          let ρ := τ * s
          have hρs : ρ * s = τ := by simp [ρ, s, mul_assoc]
          have hρ_lt : iwahoriLength (finiteWeylElem ρ) < m := by
            dsimp [ρ, s]
            omega
          have hprod : finiteWeylElem ρ * simpleFiniteRefl i hi = finiteWeylElem τ := by
            apply ExtendedAffineWeyl.ext
            · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
            · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, ρ, s, mul_assoc]
          have hl : iwahoriLength (finiteWeylElem ρ * simpleFiniteRefl i hi) =
              iwahoriLength (finiteWeylElem ρ) + iwahoriLength (simpleFiniteRefl i hi) := by
            rw [hprod, bernsteinIwahoriLength_simpleFiniteRefl]
            dsimp [ρ, s]
            omega
          have hTτ : H.basis (finiteWeylElem τ) =
              H.basis (finiteWeylElem ρ) * H.basis (simpleFiniteRefl i hi) := by
            rw [H.mul_of_length_add _ _ hl, hprod]
          have hyρ := ih _ hρ_lt ρ rfl hy
          rw [hTτ, ← mul_assoc]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hyρ
          · rintro _ ⟨⟨lam, π⟩, rfl⟩
            exact leftFiltration_le_span qHalf H (iwahoriLength (finiteWeylElem π) + 2)
              (leftFiltration_mul_simpleFiniteRefl qHalf H
                (mem_leftFiltration_gen qHalf H lam π (Nat.lt_succ_self _)) i hi)
          · rw [zero_mul]
            exact Submodule.zero_mem _
          · intro a b _ _ ha hb
            rw [add_mul]
            exact Submodule.add_mem _ ha hb
          · intro r a _ ha
            rw [smul_mul_assoc]
            exact Submodule.smul_mem _ r ha
  exact hind (iwahoriLength (finiteWeylElem σ)) σ rfl hx

/-- Unitriangular finite-Weyl transition: `T_σ * Θ_lam - Θ_{σ(lam)} * T_σ` lies in the strictly
lower finite-Weyl length filtration `leftFiltration qHalf H (iwahoriLength (finiteWeylElem σ))`. -/
private lemma right_sub_left_mem_filtration (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (σ : Equiv.Perm (Fin n)) (lam : CoweightLattice n) :
    bernsteinRightFamily qHalf H (σ, lam) -
        bernsteinLeftFamily qHalf H (coweightPermAct σ lam, σ) ∈
      leftFiltration qHalf H (iwahoriLength (finiteWeylElem σ)) := by
  have hind : ∀ m : ℕ, ∀ τ : Equiv.Perm (Fin n), iwahoriLength (finiteWeylElem τ) = m →
      ∀ μ : CoweightLattice n,
        bernsteinRightFamily qHalf H (τ, μ) -
            bernsteinLeftFamily qHalf H (coweightPermAct τ μ, τ) ∈
          leftFiltration qHalf H m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro τ hτ μ
        by_cases hm0 : m = 0
        · subst hm0
          have hτ1 : τ = 1 := bernsteinFiniteWeyl_eq_one_of_length_zero hτ
          rw [hτ1]
          unfold bernsteinRightFamily bernsteinLeftFamily
          rw [coweightPermAct_one, finiteWeylElem_one, H.basis_one, one_mul, mul_one, sub_self]
          exact Submodule.zero_mem _
        · have hpos : 0 < iwahoriLength (finiteWeylElem τ) := by omega
          rcases bernsteinFiniteWeyl_right_descent hpos with ⟨i, hi, hdec⟩
          let s := Equiv.swap i ⟨i.val + 1, hi⟩
          let ρ := τ * s
          let k := iwahoriLength (finiteWeylElem ρ)
          have hmk : m = k + 1 := by
            dsimp [k, ρ, s]
            omega
          have hk_lt : k < m := by omega
          have hρs : ρ * s = τ := by simp [ρ, s, mul_assoc]
          have hprod : finiteWeylElem ρ * simpleFiniteRefl i hi = finiteWeylElem τ := by
            apply ExtendedAffineWeyl.ext
            · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
            · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, ρ, s, mul_assoc]
          have hl : iwahoriLength (finiteWeylElem ρ * simpleFiniteRefl i hi) =
              iwahoriLength (finiteWeylElem ρ) + iwahoriLength (simpleFiniteRefl i hi) := by
            rw [hprod, bernsteinIwahoriLength_simpleFiniteRefl, hτ, hmk]
          have hTτ : H.basis (finiteWeylElem τ) =
              H.basis (finiteWeylElem ρ) * H.basis (simpleFiniteRefl i hi) := by
            rw [H.mul_of_length_add _ _ hl, hprod]
          have hcomm_i := sub_eq_iff_eq_add.mp (bernsteinTheta_commutation_single qHalf H i hi μ)
          have hright_ρ_mem : ∀ η : CoweightLattice n,
              H.basis (finiteWeylElem ρ) * bernsteinTheta qHalf H η ∈
                leftFiltration qHalf H m := by
            intro η
            have hdiff := leftFiltration_mono qHalf H (le_of_lt hk_lt) (ih k hk_lt ρ rfl η)
            have hlead : bernsteinLeftFamily qHalf H (coweightPermAct ρ η, ρ) ∈
                leftFiltration qHalf H m :=
              mem_leftFiltration_gen qHalf H _ ρ hk_lt
            have hsum := Submodule.add_mem _ hdiff hlead
            simpa [bernsteinRightFamily, sub_add_cancel] using hsum
          have hsubalg_mem : ∀ f : MonoidAlgebra R (Multiplicative (CoweightLattice n)),
              H.basis (finiteWeylElem ρ) * bernsteinSubalgHom qHalf H f ∈
                leftFiltration qHalf H m := by
            intro f
            let ψ : MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R] A :=
              (LinearMap.mulLeft R (H.basis (finiteWeylElem ρ))).comp
                (bernsteinSubalgHom qHalf H).toLinearMap
            change ψ f ∈ leftFiltration qHalf H m
            have hrange : LinearMap.range ψ ≤ leftFiltration qHalf H m := by
              rw [← Submodule.map_top, ← (MonoidAlgebra.basis
                (Multiplicative (CoweightLattice n)) R).span_eq, Submodule.map_span_le]
              rintro _ ⟨x, rfl⟩
              dsimp [ψ]
              have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := (ofAdd_toAdd x).symm
              rw [hx, bernsteinSubalgHom_single, map_one, one_mul]
              exact hright_ρ_mem (Multiplicative.toAdd x)
            exact hrange ⟨f, rfl⟩
          have hpiece_B :
              H.basis (finiteWeylElem ρ) *
                  (algebraMap R A ((qHalf : R) ^ 2 - 1) *
                    bernsteinSubalgHom qHalf H (demazureCoweight R i hi μ)) ∈
                leftFiltration qHalf H m := by
            have hc : H.basis (finiteWeylElem ρ) * algebraMap R A ((qHalf : R) ^ 2 - 1) =
                algebraMap R A ((qHalf : R) ^ 2 - 1) * H.basis (finiteWeylElem ρ) :=
              (Algebra.commutes _ _).symm
            rw [← mul_assoc, hc, mul_assoc, ← Algebra.smul_def]
            exact Submodule.smul_mem _ _ (hsubalg_mem _)
          have hih_sμ := ih k hk_lt ρ rfl (coweightPermAct s μ)
          have hpiece_A :
              (bernsteinRightFamily qHalf H (ρ, coweightPermAct s μ) -
                  bernsteinLeftFamily qHalf H (coweightPermAct ρ (coweightPermAct s μ), ρ)) *
                H.basis (simpleFiniteRefl i hi) ∈ leftFiltration qHalf H m := by
            rw [hmk]
            exact leftFiltration_mul_simpleFiniteRefl qHalf H hih_sμ i hi
          have hact_eq : coweightPermAct ρ (coweightPermAct s μ) = coweightPermAct τ μ := by
            rw [← coweightPermAct_mul, hρs]
          have hident :
              bernsteinRightFamily qHalf H (τ, μ) -
                  bernsteinLeftFamily qHalf H (coweightPermAct τ μ, τ) =
                (bernsteinRightFamily qHalf H (ρ, coweightPermAct s μ) -
                    bernsteinLeftFamily qHalf H (coweightPermAct ρ (coweightPermAct s μ), ρ)) *
                  H.basis (simpleFiniteRefl i hi) +
                  H.basis (finiteWeylElem ρ) *
                    (algebraMap R A ((qHalf : R) ^ 2 - 1) *
                      bernsteinSubalgHom qHalf H (demazureCoweight R i hi μ)) := by
            unfold bernsteinRightFamily bernsteinLeftFamily
            rw [hact_eq, hTτ]
            calc
              (H.basis (finiteWeylElem ρ) * H.basis (simpleFiniteRefl i hi)) *
                  bernsteinTheta qHalf H μ -
                bernsteinTheta qHalf H (coweightPermAct τ μ) *
                  (H.basis (finiteWeylElem ρ) * H.basis (simpleFiniteRefl i hi))
                = H.basis (finiteWeylElem ρ) *
                    (H.basis (simpleFiniteRefl i hi) * bernsteinTheta qHalf H μ) -
                  bernsteinTheta qHalf H (coweightPermAct τ μ) *
                    H.basis (finiteWeylElem ρ) * H.basis (simpleFiniteRefl i hi) := by
                  simp [mul_assoc]
              _ = (H.basis (finiteWeylElem ρ) * bernsteinTheta qHalf H (coweightPermAct s μ) -
                    bernsteinTheta qHalf H (coweightPermAct τ μ) * H.basis (finiteWeylElem ρ)) *
                  H.basis (simpleFiniteRefl i hi) +
                  H.basis (finiteWeylElem ρ) *
                    (algebraMap R A ((qHalf : R) ^ 2 - 1) *
                      bernsteinSubalgHom qHalf H (demazureCoweight R i hi μ)) := by
                  rw [hcomm_i, mul_add, add_comm]
                  noncomm_ring
          rw [hident]
          exact Submodule.add_mem _ hpiece_A hpiece_B
  exact hind (iwahoriLength (finiteWeylElem σ)) σ rfl lam

/-! ### 3. Spanning, Bernstein–Lusztig Left and Right Bases, and Injectivity -/

/-- Spanning of `A` by the left Bernstein–Lusztig family `(lam, σ) ↦ Θ_lam * T_σ`. -/
theorem bernsteinLeftFamily_span_eq_top (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    ⊤ ≤ Submodule.span R (Set.range (bernsteinLeftFamily qHalf H)) := by
  let S := Submodule.span R (Set.range (bernsteinLeftFamily qHalf H))
  have h1_mem : (1 : A) ∈ S := by
    have h01 : bernsteinLeftFamily qHalf H (0, 1) = 1 := by
      unfold bernsteinLeftFamily
      rw [bernsteinTheta_zero, finiteWeylElem_one, H.basis_one, mul_one]
    rw [← h01]
    exact Submodule.subset_span ⟨(0, 1), rfl⟩
  have hright_in_S : ∀ (σ : Equiv.Perm (Fin n)) (μ : CoweightLattice n),
      H.basis (finiteWeylElem σ) * bernsteinTheta qHalf H μ ∈ S := by
    intro σ μ
    have hd := leftFiltration_le_span qHalf H _ (right_sub_left_mem_filtration qHalf H σ μ)
    have hl : bernsteinLeftFamily qHalf H (coweightPermAct σ μ, σ) ∈ S :=
      Submodule.subset_span ⟨(coweightPermAct σ μ, σ), rfl⟩
    have hsum := Submodule.add_mem S hd hl
    simpa [bernsteinRightFamily, sub_add_cancel] using hsum
  have hmul_om : ∀ [NeZero n] {x : A}, x ∈ S → x * H.basis (omegaShift n) ∈ S := by
    intro _ x hx
    rw [bernsteinBasis_omegaShift qHalf H]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨lam, σ⟩, rfl⟩
      unfold bernsteinLeftFamily
      dsimp only
      let eLast : CoweightLattice n := Pi.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1
      let r0 : R := ((qHalf ^ (-twoRhoEval (-eLast)) : Rˣ) : R)
      have hc : (bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) * algebraMap R A r0 =
          algebraMap R A r0 * (bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) :=
        (Algebra.commutes _ _).symm
      have hrw :
          (bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) *
            (algebraMap R A r0 * bernsteinTheta qHalf H eLast *
              H.basis (finiteWeylElem (omegaPerm n))) =
            r0 • ((bernsteinTheta qHalf H lam *
              (H.basis (finiteWeylElem σ) * bernsteinTheta qHalf H eLast)) *
              H.basis (finiteWeylElem (omegaPerm n))) := by
        calc
          (bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) *
              (algebraMap R A r0 * bernsteinTheta qHalf H eLast *
                H.basis (finiteWeylElem (omegaPerm n)))
            = ((bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) * algebraMap R A r0) *
                bernsteinTheta qHalf H eLast * H.basis (finiteWeylElem (omegaPerm n)) := by
              simp [mul_assoc]
          _ = r0 • ((bernsteinTheta qHalf H lam *
                (H.basis (finiteWeylElem σ) * bernsteinTheta qHalf H eLast)) *
                H.basis (finiteWeylElem (omegaPerm n))) := by
              rw [hc, Algebra.smul_def]
              simp [mul_assoc]
      rw [hrw]
      refine Submodule.smul_mem S r0 ?_
      exact leftSpan_mul_finiteWeyl qHalf H (omegaPerm n)
        (leftSpan_theta_mul qHalf H lam (hright_in_S σ eLast))
    · rw [zero_mul]
      exact Submodule.zero_mem S
    · intro a b _ _ ha hb
      rw [add_mul]
      exact Submodule.add_mem S ha hb
    · intro r a _ ha
      rw [smul_mul_assoc]
      exact Submodule.smul_mem S r ha
  have hmul_om_inv : ∀ [NeZero n] {x : A}, x ∈ S → x * H.basis ((omegaShift n)⁻¹) ∈ S := by
    intro _ x hx
    rw [bernsteinBasis_omegaShift_inv qHalf H]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨lam, σ⟩, rfl⟩
      unfold bernsteinLeftFamily
      dsimp only
      let eFirst : CoweightLattice n := Pi.single ⟨0, NeZero.pos n⟩ 1
      let r0 : R := ((qHalf ^ (-twoRhoEval eFirst) : Rˣ) : R)
      have hc : (bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) * algebraMap R A r0 =
          algebraMap R A r0 * (bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) :=
        (Algebra.commutes _ _).symm
      have hrw :
          (bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) *
            (algebraMap R A r0 * bernsteinTheta qHalf H (-eFirst) *
              H.basis (finiteWeylElem (omegaPerm n)⁻¹)) =
            r0 • ((bernsteinTheta qHalf H lam *
              (H.basis (finiteWeylElem σ) * bernsteinTheta qHalf H (-eFirst))) *
              H.basis (finiteWeylElem (omegaPerm n)⁻¹)) := by
        calc
          (bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) *
              (algebraMap R A r0 * bernsteinTheta qHalf H (-eFirst) *
                H.basis (finiteWeylElem (omegaPerm n)⁻¹))
            = ((bernsteinTheta qHalf H lam * H.basis (finiteWeylElem σ)) * algebraMap R A r0) *
                bernsteinTheta qHalf H (-eFirst) * H.basis (finiteWeylElem (omegaPerm n)⁻¹) := by
              simp [mul_assoc]
          _ = r0 • ((bernsteinTheta qHalf H lam *
                (H.basis (finiteWeylElem σ) * bernsteinTheta qHalf H (-eFirst))) *
                H.basis (finiteWeylElem (omegaPerm n)⁻¹)) := by
              rw [hc, Algebra.smul_def]
              simp [mul_assoc]
      rw [hrw]
      refine Submodule.smul_mem S r0 ?_
      exact leftSpan_mul_finiteWeyl qHalf H (omegaPerm n)⁻¹
        (leftSpan_theta_mul qHalf H lam (hright_in_S σ (-eFirst)))
    · rw [zero_mul]
      exact Submodule.zero_mem S
    · intro a b _ _ ha hb
      rw [add_mul]
      exact Submodule.add_mem S ha hb
    · intro r a _ ha
      rw [smul_mul_assoc]
      exact Submodule.smul_mem S r ha
  have hom_zpow_mem : ∀ [NeZero n] (k : ℤ), H.basis ((omegaShift n) ^ k) ∈ S := by
    intro _ k
    induction k using Int.induction_on with
    | zero =>
        rw [zpow_zero, H.basis_one]
        exact h1_mem
    | succ m ih =>
        have hl : iwahoriLength ((omegaShift n) ^ (m : ℤ) * omegaShift n) =
            iwahoriLength ((omegaShift n) ^ (m : ℤ)) + iwahoriLength (omegaShift n) := by
          rw [bernsteinIwahoriLength_mul_omegaShift, iwahoriLength_omegaShift, add_zero]
        rw [zpow_add_one, ← H.mul_of_length_add _ _ hl]
        exact hmul_om ih
    | pred m ih =>
        have hexp : (omegaShift n) ^ (-(m : ℤ) - 1) =
            (omegaShift n) ^ (-(m : ℤ)) * (omegaShift n)⁻¹ := by
          have hsub : -(m : ℤ) - 1 = -(m : ℤ) + (-1) := by ring
          rw [hsub, zpow_add, zpow_neg_one]
        have hl : iwahoriLength ((omegaShift n) ^ (-(m : ℤ)) * (omegaShift n)⁻¹) =
            iwahoriLength ((omegaShift n) ^ (-(m : ℤ))) + iwahoriLength ((omegaShift n)⁻¹) := by
          have hlinv : iwahoriLength ((omegaShift n)⁻¹) = 0 := by
            rw [← one_mul ((omegaShift n)⁻¹), bernsteinIwahoriLength_mul_omegaShift_inv,
              iwahoriLength_one]
          rw [bernsteinIwahoriLength_mul_omegaShift_inv, hlinv, add_zero]
        rw [hexp, ← H.mul_of_length_add _ _ hl]
        exact hmul_om_inv ih
  have hbasis_mem : ∀ w : ExtendedAffineWeyl n, H.basis w ∈ S := by
    intro w
    by_cases hn0 : n = 0
    · subst hn0
      have hw1 : w = 1 := by
        apply ExtendedAffineWeyl.ext
        · funext i
          exact Fin.elim0 i
        · ext i
          exact Fin.elim0 i
      rw [hw1, H.basis_one]
      exact h1_mem
    · have _hne : NeZero n := ⟨hn0⟩
      have hind : ∀ m : ℕ, ∀ u : ExtendedAffineWeyl n, iwahoriLength u = m → H.basis u ∈ S := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
            intro u hu
            by_cases hm0 : m = 0
            · subst hm0
              rcases (bernsteinIwahoriLength_eq_zero_iff u).mp hu with ⟨k, rfl⟩
              exact hom_zpow_mem k
            · have hpos : 0 < iwahoriLength u := by omega
              rcases bernsteinRightCoxeterDescent hpos with ⟨i, hi, hdec⟩ | ⟨i, hi, hdec⟩
              · have hv_eq : (u * simpleFiniteRefl i hi) * simpleFiniteRefl i hi = u := by
                  rw [mul_assoc, simpleFiniteRefl_mul_self, mul_one]
                have hv_lt : iwahoriLength (u * simpleFiniteRefl i hi) < m := by omega
                have hl : iwahoriLength ((u * simpleFiniteRefl i hi) * simpleFiniteRefl i hi) =
                    iwahoriLength (u * simpleFiniteRefl i hi) +
                      iwahoriLength (simpleFiniteRefl i hi) := by
                  rw [hv_eq, bernsteinIwahoriLength_simpleFiniteRefl]
                  omega
                have hs_eq : simpleFiniteRefl i hi =
                    finiteWeylElem (Equiv.swap i ⟨i.val + 1, hi⟩) := rfl
                rw [← hv_eq, ← H.mul_of_length_add _ _ hl, hs_eq]
                exact leftSpan_mul_finiteWeyl qHalf H _ (ih _ hv_lt _ rfl)
              · have hu'_len : iwahoriLength (u * (omegaShift n)⁻¹) = m := by
                  rw [bernsteinIwahoriLength_mul_omegaShift_inv, hu]
                have hv_eq :
                    (u * (omegaShift n)⁻¹ * simpleFiniteRefl i hi) * simpleFiniteRefl i hi =
                      u * (omegaShift n)⁻¹ := by
                  rw [mul_assoc, simpleFiniteRefl_mul_self, mul_one]
                have hv_lt :
                    iwahoriLength (u * (omegaShift n)⁻¹ * simpleFiniteRefl i hi) < m := by omega
                have hl1 : iwahoriLength
                      ((u * (omegaShift n)⁻¹ * simpleFiniteRefl i hi) * simpleFiniteRefl i hi) =
                    iwahoriLength (u * (omegaShift n)⁻¹ * simpleFiniteRefl i hi) +
                      iwahoriLength (simpleFiniteRefl i hi) := by
                  rw [hv_eq, bernsteinIwahoriLength_simpleFiniteRefl]
                  omega
                have hu_eq : (u * (omegaShift n)⁻¹) * omegaShift n = u := by
                  rw [mul_assoc, inv_mul_cancel, mul_one]
                have hl2 : iwahoriLength ((u * (omegaShift n)⁻¹) * omegaShift n) =
                    iwahoriLength (u * (omegaShift n)⁻¹) + iwahoriLength (omegaShift n) := by
                  rw [hu_eq, iwahoriLength_omegaShift, add_zero, hu, hu'_len]
                have hs_eq : simpleFiniteRefl i hi =
                    finiteWeylElem (Equiv.swap i ⟨i.val + 1, hi⟩) := rfl
                have hu'_mem : H.basis (u * (omegaShift n)⁻¹) ∈ S := by
                  rw [← hv_eq, ← H.mul_of_length_add _ _ hl1, hs_eq]
                  exact leftSpan_mul_finiteWeyl qHalf H _ (ih _ hv_lt _ rfl)
                rw [← hu_eq, ← H.mul_of_length_add _ _ hl2]
                exact hmul_om hu'_mem
      exact hind (iwahoriLength w) w rfl
  rw [← H.basis.span_eq, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact hbasis_mem w

/-- **Left Bernstein–Lusztig Basis**: `(lam, σ) ↦ Θ_lam * T_{(0, σ)}` is an `R`-linear basis of
`A`. -/
noncomputable def bernsteinLeftBasis (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    Module.Basis (CoweightLattice n × Equiv.Perm (Fin n)) R A :=
  Module.Basis.mk (bernsteinLeftFamily_linearIndependent qHalf H)
    (bernsteinLeftFamily_span_eq_top qHalf H)

@[simp]
theorem bernsteinLeftBasis_apply (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (p : CoweightLattice n × Equiv.Perm (Fin n)) :
    bernsteinLeftBasis qHalf H p = bernsteinTheta qHalf H p.1 * H.basis (finiteWeylElem p.2) := by
  unfold bernsteinLeftBasis
  rw [Module.Basis.mk_apply]
  rfl

private lemma repr_eq_zero_of_mem_leftFiltration (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {m : ℕ} {x : A} (hx : x ∈ leftFiltration qHalf H m)
    (μ : CoweightLattice n) {σ : Equiv.Perm (Fin n)}
    (hge : m ≤ iwahoriLength (finiteWeylElem σ)) :
    (bernsteinLeftBasis qHalf H).repr x (μ, σ) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨lam, τ, hlt, rfl⟩
    have hne : (lam, τ) ≠ (μ, σ) := by
      intro heq
      have hτσ : τ = σ := congrArg Prod.snd heq
      rw [hτσ] at hlt
      omega
    have hb : bernsteinLeftFamily qHalf H (lam, τ) = bernsteinLeftBasis qHalf H (lam, τ) :=
      (bernsteinLeftBasis_apply qHalf H (lam, τ)).symm
    rw [hb, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
  · simp
  · intro a b _ _ ha hb
    simp [ha, hb]
  · intro r a _ ha
    simp [ha]

/-- Linear independence of the right Bernstein–Lusztig family `(σ, lam) ↦ T_σ * Θ_lam`. -/
theorem bernsteinRightFamily_linearIndependent (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    LinearIndependent R (bernsteinRightFamily qHalf H) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum p₀ hp₀
  by_contra hgp₀
  let s' := s.filter (fun p ↦ g p ≠ 0)
  have hs'_ne : s'.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hgp₀⟩⟩
  have hsum' : ∑ p ∈ s', g p • bernsteinRightFamily qHalf H p = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun p hp hnot ↦ ?_
    have hgz : g p = 0 := by
      by_contra hnz
      exact hnot (Finset.mem_filter.mpr ⟨hp, hnz⟩)
    rw [hgz, zero_smul]
  rcases Finset.exists_max_image s' (fun p ↦ iwahoriLength (finiteWeylElem p.1)) hs'_ne with
    ⟨q₀, hq₀_mem, hq₀_max⟩
  let target : CoweightLattice n × Equiv.Perm (Fin n) := (coweightPermAct q₀.1 q₀.2, q₀.1)
  let evalTarget : (CoweightLattice n × Equiv.Perm (Fin n) →₀ R) →ₗ[R] R :=
    Finsupp.lapply target
  have heval :
      evalTarget ((bernsteinLeftBasis qHalf H).repr
        (∑ p ∈ s', g p • bernsteinRightFamily qHalf H p)) = 0 := by
    rw [hsum', map_zero, map_zero]
  rw [map_sum, map_sum] at heval
  have hcoord : ∀ p ∈ s',
      evalTarget ((bernsteinLeftBasis qHalf H).repr (g p • bernsteinRightFamily qHalf H p)) =
        if p = q₀ then g q₀ else 0 := by
    intro p hp
    dsimp [evalTarget]
    have hle : iwahoriLength (finiteWeylElem p.1) ≤ iwahoriLength (finiteWeylElem q₀.1) :=
      hq₀_max p hp
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hrem_zero := repr_eq_zero_of_mem_leftFiltration qHalf H
      (right_sub_left_mem_filtration qHalf H p.1 p.2) (coweightPermAct q₀.1 q₀.2) hle
    have hrepr_eq :
        (bernsteinLeftBasis qHalf H).repr (bernsteinRightFamily qHalf H p) target =
          (bernsteinLeftBasis qHalf H).repr
            (bernsteinLeftFamily qHalf H (coweightPermAct p.1 p.2, p.1)) target := by
      have hsub := congrArg (fun f ↦ f target)
        (map_sub (bernsteinLeftBasis qHalf H).repr (bernsteinRightFamily qHalf H p)
          (bernsteinLeftFamily qHalf H (coweightPermAct p.1 p.2, p.1)))
      dsimp at hsub
      rw [hrem_zero] at hsub
      exact sub_eq_zero.mp hsub.symm
    rw [hrepr_eq]
    have hb : bernsteinLeftFamily qHalf H (coweightPermAct p.1 p.2, p.1) =
        bernsteinLeftBasis qHalf H (coweightPermAct p.1 p.2, p.1) :=
      (bernsteinLeftBasis_apply qHalf H _).symm
    rw [hb, Module.Basis.repr_self]
    by_cases hpq : p = q₀
    · subst hpq
      simp [target]
    · have hne_idx : (coweightPermAct p.1 p.2, p.1) ≠ target := by
        intro heq
        have hp1 : p.1 = q₀.1 := congrArg Prod.snd heq
        have hp2_act : coweightPermAct p.1 p.2 = coweightPermAct q₀.1 q₀.2 :=
          congrArg Prod.fst heq
        rw [hp1] at hp2_act
        have hp2 : p.2 = q₀.2 := by
          have h := congrArg (coweightPermAct q₀.1⁻¹) hp2_act
          rwa [← coweightPermAct_mul, ← coweightPermAct_mul, inv_mul_cancel,
            coweightPermAct_one, coweightPermAct_one] at h
        exact hpq (Prod.ext hp1 hp2)
      simp [hpq, Finsupp.single_eq_of_ne hne_idx.symm]
  rw [Finset.sum_congr rfl hcoord, Finset.sum_ite_eq' s' q₀] at heval
  simp only [hq₀_mem, ↓reduceIte] at heval
  exact (Finset.mem_filter.mp hq₀_mem).2 heval

/-- Spanning of `A` by the right Bernstein–Lusztig family `(σ, lam) ↦ T_σ * Θ_lam`. -/
theorem bernsteinRightFamily_span_eq_top (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    ⊤ ≤ Submodule.span R (Set.range (bernsteinRightFamily qHalf H)) := by
  let S_r := Submodule.span R (Set.range (bernsteinRightFamily qHalf H))
  have hind : ∀ m : ℕ, ∀ (lam : CoweightLattice n) (σ : Equiv.Perm (Fin n)),
      iwahoriLength (finiteWeylElem σ) = m → bernsteinLeftFamily qHalf H (lam, σ) ∈ S_r := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro lam σ hσ
        have hfilt_le : leftFiltration qHalf H m ≤ S_r := by
          rw [leftFiltration, Submodule.span_le]
          rintro _ ⟨ν, τ, hlt, rfl⟩
          exact ih _ hlt ν τ rfl
        let μ : CoweightLattice n := coweightPermAct σ⁻¹ lam
        have hact : coweightPermAct σ μ = lam := by
          dsimp [μ]
          rw [← coweightPermAct_mul, mul_inv_cancel, coweightPermAct_one]
        have hrem :
            bernsteinRightFamily qHalf H (σ, μ) - bernsteinLeftFamily qHalf H (lam, σ) ∈ S_r := by
          rw [← hact]
          rw [← hσ] at hfilt_le
          exact hfilt_le (right_sub_left_mem_filtration qHalf H σ μ)
        have hright_mem : bernsteinRightFamily qHalf H (σ, μ) ∈ S_r :=
          Submodule.subset_span ⟨(σ, μ), rfl⟩
        have hdiff := Submodule.sub_mem S_r hright_mem hrem
        simpa [sub_sub_cancel] using hdiff
  refine le_trans (bernsteinLeftFamily_span_eq_top qHalf H) ?_
  rw [Submodule.span_le]
  rintro _ ⟨⟨lam, σ⟩, rfl⟩
  exact hind (iwahoriLength (finiteWeylElem σ)) lam σ rfl

/-- **Right Bernstein–Lusztig Basis**: `(σ, lam) ↦ T_{(0, σ)} * Θ_lam` is an `R`-linear basis of
`A`. -/
noncomputable def bernsteinRightBasis (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    Module.Basis (Equiv.Perm (Fin n) × CoweightLattice n) R A :=
  Module.Basis.mk (bernsteinRightFamily_linearIndependent qHalf H)
    (bernsteinRightFamily_span_eq_top qHalf H)

@[simp]
theorem bernsteinRightBasis_apply (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (p : Equiv.Perm (Fin n) × CoweightLattice n) :
    bernsteinRightBasis qHalf H p = H.basis (finiteWeylElem p.1) * bernsteinTheta qHalf H p.2 := by
  unfold bernsteinRightBasis
  rw [Module.Basis.mk_apply]
  rfl

/-- **Faithfulness of Bernstein's Coweight Subalgebra**: `bernsteinSubalgHom qHalf H` embeds
`MonoidAlgebra R (Multiplicative (CoweightLattice n))` injectively into `A`. -/
theorem bernsteinSubalgHom_injective (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    Function.Injective (bernsteinSubalgHom qHalf H) := by
  have hrepr : ∀ (f : MonoidAlgebra R (Multiplicative (CoweightLattice n)))
      (μ : CoweightLattice n),
      (bernsteinLeftBasis qHalf H).repr (bernsteinSubalgHom qHalf H f) (μ, 1) =
        (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).repr f
          (Multiplicative.ofAdd μ) := by
    intro f μ
    let L₁ : MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R] R :=
      (Finsupp.lapply (μ, (1 : Equiv.Perm (Fin n)))).comp
        ((bernsteinLeftBasis qHalf H).repr.toLinearMap.comp
          (bernsteinSubalgHom qHalf H).toLinearMap)
    let L₂ : MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R] R :=
      (Finsupp.lapply (Multiplicative.ofAdd μ)).comp
        (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).repr.toLinearMap
    change L₁ f = L₂ f
    have heq : L₁ = L₂ := by
      refine (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).ext fun x ↦ ?_
      let lam : CoweightLattice n := Multiplicative.toAdd x
      have hx : x = Multiplicative.ofAdd lam := (ofAdd_toAdd x).symm
      rw [hx]
      dsimp [L₁, L₂]
      have hmb : MonoidAlgebra.single (Multiplicative.ofAdd lam) (1 : R) =
          (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R)
            (Multiplicative.ofAdd lam) :=
        (MonoidAlgebra.basis_apply _ _).symm
      rw [bernsteinSubalgHom_single, map_one, one_mul, hmb, Module.Basis.repr_self]
      have hbl : bernsteinTheta qHalf H lam = bernsteinLeftBasis qHalf H (lam, 1) := by
        rw [bernsteinLeftBasis_apply, finiteWeylElem_one, H.basis_one, mul_one]
      rw [hbl, Module.Basis.repr_self]
      by_cases hlm : lam = μ
      · subst hlm
        simp
      · have hne1 : (lam, (1 : Equiv.Perm (Fin n))) ≠ (μ, 1) :=
          fun h ↦ hlm (congrArg Prod.fst h)
        have hne2 : Multiplicative.ofAdd lam ≠ Multiplicative.ofAdd μ :=
          fun h ↦ hlm (Multiplicative.ofAdd.injective h)
        rw [Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne2.symm]
    rw [heq]
  intro f g hfg
  apply (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).repr.injective
  ext x
  let μ : CoweightLattice n := Multiplicative.toAdd x
  have hx : x = Multiplicative.ofAdd μ := (ofAdd_toAdd x).symm
  rw [hx, ← hrepr f μ, ← hrepr g μ, hfg]

end BernsteinBases

end PadicGroups
