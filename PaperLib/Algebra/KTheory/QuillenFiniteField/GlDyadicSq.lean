/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomSolomon
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squaring Bijection and Pairwise Mod-`4` Condition for `DyadicOddQAlg`

Constructs the `𝔽₂`-linear bijection
`eSq N : PolyExtAlg (ZMod 2) N ≃ₗ[ZMod 2] MvPolynomial (Fin N) (ZMod 2)` separating odd and even
exponents, relates `eSq ∘ solomonHom` to `dyadicOddQToElemTwo`, and defines the pairwise
degree-mod-`4` invariant `PairFourCond` governing Quillen's mod-`2` cohomology image when
`q ≡ 3 (mod 4)`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §7, Theorem 5.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

section DyadicThreeImageAlg

/-- Squaring endomorphism `X i ↦ X i ^ 2` on `MvPolynomial α (ZMod 2)`. -/
@[expose] def sqPolyHom (α : Type*) : MvPolynomial α (ZMod 2) →ₐ[ZMod 2] MvPolynomial α (ZMod 2) :=
  MvPolynomial.aeval fun a : α ↦ (MvPolynomial.X a : MvPolynomial α (ZMod 2)) ^ 2

@[simp] theorem sqPolyHom_X {α : Type*} (a : α) :
    sqPolyHom α (MvPolynomial.X a) = (MvPolynomial.X a : MvPolynomial α (ZMod 2)) ^ 2 := by
  simp [sqPolyHom]

/-- Action of `sqPolyHom` on a monomial doubles its multi-index. -/
theorem sqPolyHom_monomial {α : Type*} (d : α →₀ ℕ) (c : ZMod 2) :
    sqPolyHom α (MvPolynomial.monomial d c) = MvPolynomial.monomial (2 • d) c := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap,
    AlgHom.commutes]
  congr 1
  rw [Finsupp.prod, Finsupp.prod, map_prod]
  have hsupp : (2 • d).support = d.support := by
    ext a; simp only [Finsupp.mem_support_iff, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    omega
  rw [hsupp]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [map_pow, sqPolyHom, MvPolynomial.aeval_X, ← pow_mul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]

/-- `sqPolyHom` is injective on `MvPolynomial α (ZMod 2)`. -/
theorem sqPolyHom_injective (α : Type*) : Function.Injective (sqPolyHom α) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have h2d := congrArg (fun q : MvPolynomial α (ZMod 2) ↦ q.coeff (2 • d)) hp
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2d
  rw [MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum] at h2d
  have hterm : ∀ e ∈ p.support,
      (sqPolyHom α (MvPolynomial.monomial e (p.coeff e))).coeff (2 • d) =
        if e = d then p.coeff e else 0 := fun e _ ↦ by
    rw [sqPolyHom_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro h2; apply h; ext a
      have ha := DFunLike.congr_fun h2 a
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at ha; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h2d
  by_cases hd : d ∈ p.support
  · rw [ite_eq_left hd] at h2d; exact h2d
  · exact MvPolynomial.notMem_support_iff.mp hd

private def oddSupp {N : ℕ} (d : Fin N →₀ ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ d i % 2 = 1

private def halfExp {N : ℕ} (d : Fin N →₀ ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ d i / 2

private def indExp {N : ℕ} (I : Finset (Fin N)) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ I then 1 else 0

private lemma indExp_prod_X {N : ℕ} (I : Finset (Fin N)) :
    (∏ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2))) =
      MvPolynomial.monomial (indExp I) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  symm
  rw [← Finset.prod_subset (Finset.subset_univ I)]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    change (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)) ^ (if i ∈ I then 1 else 0) = _
    rw [ite_eq_left hi, pow_one]
  · intro i _ hi
    change (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)) ^ (if i ∈ I then 1 else 0) = 1
    rw [ite_eq_right hi, pow_zero]

/-- `𝔽₂`-linear bijection `PolyExtAlg (ZMod 2) N ≃ₗ[ZMod 2] MvPolynomial (Fin N) (ZMod 2)` sending
`f ↦ ∑ I, sqPolyHom (f.coeff I) * ∏ i ∈ I, X i`. -/
def eSq (N : ℕ) : PolyExtAlg (ZMod 2) N ≃ₗ[ZMod 2] MvPolynomial (Fin N) (ZMod 2) := by
  let fwd : PolyExtAlg (ZMod 2) N →ₗ[ZMod 2] MvPolynomial (Fin N) (ZMod 2) :=
    { toFun := fun f ↦
        ∑ I : Finset (Fin N), sqPolyHom (Fin N) (f.coeff I) * ∏ i ∈ I, MvPolynomial.X i
      map_add' := fun f g ↦ by
        simp only [PolyExtAlg.add_coeff, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [PolyExtAlg.smul_coeff, map_smul, smul_mul_assoc, Finset.smul_sum,
          RingHom.id_apply] }
  let term : (Fin N →₀ ℕ) → ZMod 2 → PolyExtAlg (ZMod 2) N := fun d c ↦
    PolyExtAlg.single (oddSupp d) (MvPolynomial.monomial (halfExp d) c)
  have hterm0 : ∀ d : Fin N →₀ ℕ, term d 0 = 0 := fun d ↦ by
    dsimp only [term]; rw [map_zero, PolyExtAlg.single_zero]
  let inv : MvPolynomial (Fin N) (ZMod 2) →ₗ[ZMod 2] PolyExtAlg (ZMod 2) N :=
    { toFun := fun p ↦ ∑ d ∈ p.support, term d (p.coeff d)
      map_add' := fun p q ↦ by
        have hsub1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
        have hsub2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
        have hsub3 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
        rw [Finset.sum_subset hsub3 (fun d _ hd ↦ by
              rw [MvPolynomial.notMem_support_iff.mp hd, hterm0]),
            Finset.sum_subset hsub1 (fun d _ hd ↦ by
              rw [MvPolynomial.notMem_support_iff.mp hd, hterm0]),
            Finset.sum_subset hsub2 (fun d _ hd ↦ by
              rw [MvPolynomial.notMem_support_iff.mp hd, hterm0]),
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ by
          dsimp only [term]
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, PolyExtAlg.single_add]
      map_smul' := fun r p ↦ by
        have hsm : (r • p).support ⊆ p.support := fun d hd ↦ by
          rw [MvPolynomial.mem_support_iff] at hd ⊢
          intro h0; exact hd (by rw [MvPolynomial.coeff_smul, h0, smul_zero])
        rw [RingHom.id_apply, Finset.smul_sum,
          Finset.sum_subset hsm (fun d _ hd ↦ by
            rw [MvPolynomial.notMem_support_iff.mp hd, hterm0])]
        refine Finset.sum_congr rfl fun d _ ↦ by
          dsimp only [term]
          rw [MvPolynomial.coeff_smul, ← PolyExtAlg.single_smul, MvPolynomial.smul_monomial,
            smul_eq_mul] }
  have hinv_mon : ∀ (d : Fin N →₀ ℕ) (c : ZMod 2),
      inv (MvPolynomial.monomial d c) =
        PolyExtAlg.single (oddSupp d) (MvPolynomial.monomial (halfExp d) c) := fun d c ↦ by
    by_cases hc : c = 0
    · subst hc; simp only [map_zero, PolyExtAlg.single_zero]
    · dsimp only [inv, LinearMap.coe_mk, AddHom.coe_mk]
      rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
        MvPolynomial.coeff_monomial, ite_eq_left rfl]
  have hfwd_single : ∀ (I : Finset (Fin N)) (p : MvPolynomial (Fin N) (ZMod 2)),
      fwd (PolyExtAlg.single I p) = sqPolyHom (Fin N) p * ∏ i ∈ I, MvPolynomial.X i := fun I p ↦ by
    dsimp only [fwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJI; simp [hJI]
    · intro h; exact absurd (Finset.mem_univ I) h
  refine LinearEquiv.ofLinearMap fwd inv ?_ ?_
  · refine LinearMap.ext fun p ↦ ?_
    induction p using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [LinearMap.comp_apply, LinearMap.id_apply, hinv_mon, hfwd_single, sqPolyHom_monomial,
        indExp_prod_X, MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun e ↦ MvPolynomial.monomial e c) (Finsupp.ext fun i ↦ ?_)
      change 2 * (d i / 2) + (if i ∈ oddSupp d then 1 else 0) = d i
      simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · refine LinearMap.ext fun f ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, PolyExtAlg.eq_sum_single f, map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [hfwd_single]
    induction (f.coeff I) using MvPolynomial.induction_on' with
    | monomial α c =>
      rw [sqPolyHom_monomial, indExp_prod_X, MvPolynomial.monomial_mul_monomial, mul_one, hinv_mon]
      have hodd : oddSupp (2 • α + indExp I) = I := by
        ext i
        rw [oddSupp, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        change (2 * α i + if i ∈ I then 1 else 0) % 2 = 1 ↔ i ∈ I
        by_cases hi : i ∈ I
        · simp only [hi, ite_true, iff_true]; omega
        · simp only [hi, ite_false, iff_false]; omega
      have hhalf : halfExp (2 • α + indExp I) = α := by
        ext i
        change (2 * α i + if i ∈ I then 1 else 0) / 2 = α i
        split_ifs <;> omega
      rw [hodd, hhalf]
    | add p₁ p₂ h₁ h₂ =>
      rw [PolyExtAlg.single_add, map_add, add_mul, map_add, h₁, h₂]

/-- Expansion of `eSq` as a sum over exterior subsets. -/
theorem eSq_apply {N : ℕ} (f : PolyExtAlg (ZMod 2) N) :
    eSq N f = ∑ I : Finset (Fin N), sqPolyHom (Fin N) (f.coeff I) * ∏ i ∈ I, MvPolynomial.X i := by
  rfl

/-- Value of `eSq` on a single exterior basis term. -/
theorem eSq_single {N : ℕ} (I : Finset (Fin N)) (p : MvPolynomial (Fin N) (ZMod 2)) :
    eSq N (PolyExtAlg.single I p) = sqPolyHom (Fin N) p * ∏ i ∈ I, MvPolynomial.X i := by
  rw [eSq_apply, Finset.sum_eq_single I]
  · simp
  · intro J _ hJI; simp [hJI]
  · intro h; exact absurd (Finset.mem_univ I) h

/-- `eSq` restricts on `PolyExtAlg.polyIncl` to `sqPolyHom`. -/
theorem eSq_polyIncl {N : ℕ} (p : MvPolynomial (Fin N) (ZMod 2)) :
    eSq N (PolyExtAlg.polyIncl p) = sqPolyHom (Fin N) p := by
  have h : PolyExtAlg.polyIncl p = PolyExtAlg.single ∅ p := by
    apply PolyExtAlg.ext; intro I; rw [PolyExtAlg.polyIncl_coeff, PolyExtAlg.single_coeff]
  rw [h, eSq_single, Finset.prod_empty, mul_one]

/-- Product formula for `eSq` on `single I p * single J q`: the exterior subset is the symmetric
difference `(I \ J) ∪ (J \ I)` and the overlap `I ∩ J` moves into the squared polynomial part! -/
theorem eSq_symm_mul_eSq_single {N : ℕ} (I J : Finset (Fin N))
    (p q : MvPolynomial (Fin N) (ZMod 2)) :
    (eSq N).symm (eSq N (PolyExtAlg.single I p) * eSq N (PolyExtAlg.single J q)) =
      PolyExtAlg.single ((I \ J) ∪ (J \ I)) (p * q * ∏ i ∈ I ∩ J, MvPolynomial.X i) := by
  apply (eSq N).injective
  rw [LinearEquiv.apply_symm_apply, eSq_single, eSq_single, eSq_single, map_mul, map_mul,
    map_prod]
  have hsq_inter : (∏ i ∈ I ∩ J, sqPolyHom (Fin N) (MvPolynomial.X i)) =
      ∏ i ∈ I ∩ J, (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)) ^ 2 :=
    Finset.prod_congr rfl fun i _ ↦ by simp [sqPolyHom]
  rw [hsq_inter]
  have hI : (∏ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2))) =
      (∏ i ∈ I \ J, MvPolynomial.X i) * ∏ i ∈ I ∩ J, MvPolynomial.X i := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter I J), Finset.sdiff_union_inter]
  have hJ : (∏ i ∈ J, (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2))) =
      (∏ i ∈ J \ I, MvPolynomial.X i) * ∏ i ∈ I ∩ J, MvPolynomial.X i := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter J I),
      Finset.sdiff_union_inter]
  have hdisj : Disjoint (I \ J) (J \ I) := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [Finset.prod_union hdisj, hI, hJ]
  have hsqp : (∏ i ∈ I ∩ J, (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)) ^ 2) =
      (∏ i ∈ I ∩ J, (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2))) ^ 2 :=
    Finset.prod_pow (s := I ∩ J) (n := 2)
      (f := fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)))
  rw [hsqp]
  ring

/-- Top exterior degree compatibility of multiplication under `eSq`: if `f₁` has exterior degree
`≤ k₁` and `f₂` has exterior degree `≤ k₂`, then `eSq⁻¹(eSq f₁ * eSq f₂)` has exterior degree
`≤ k₁ + k₂` and agrees in exterior degree `k₁ + k₂` with `f₁ * f₂` in `PolyExtAlg (ZMod 2) N`! -/
theorem eSq_symm_mul_top {N k₁ k₂ : ℕ} {f₁ f₂ : PolyExtAlg (ZMod 2) N}
    (h1 : ∀ I, k₁ < I.card → f₁.coeff I = 0) (h2 : ∀ J, k₂ < J.card → f₂.coeff J = 0) :
    (∀ K, k₁ + k₂ < K.card → ((eSq N).symm (eSq N f₁ * eSq N f₂)).coeff K = 0) ∧
    (∀ K, K.card = k₁ + k₂ →
      ((eSq N).symm (eSq N f₁ * eSq N f₂)).coeff K = (f₁ * f₂).coeff K) := by
  have hexp : (eSq N).symm (eSq N f₁ * eSq N f₂) =
      ∑ I : Finset (Fin N), ∑ J : Finset (Fin N),
        PolyExtAlg.single ((I \ J) ∪ (J \ I))
          (f₁.coeff I * f₂.coeff J * ∏ i ∈ I ∩ J, MvPolynomial.X i) := by
    conv_lhs => rw [PolyExtAlg.eq_sum_single f₁, PolyExtAlg.eq_sum_single f₂, map_sum, map_sum,
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ ↦ eSq_symm_mul_eSq_single I J _ _
  have hcard_sym : ∀ I J : Finset (Fin N),
      ((I \ J) ∪ (J \ I)).card + 2 * (I ∩ J).card = I.card + J.card := fun I J ↦ by
    have hdisj : Disjoint (I \ J) (J \ I) := Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hI := Finset.card_sdiff_add_card_inter I J
    have hJ := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm] at hJ
    rw [Finset.card_union_of_disjoint hdisj]; omega
  constructor
  · intro K hK
    rw [hexp, PolyExtAlg.sum_coeff]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    rw [PolyExtAlg.sum_coeff]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    by_cases hI : k₁ < I.card
    · rw [h1 I hI, zero_mul, zero_mul, PolyExtAlg.single_zero, PolyExtAlg.zero_coeff]
    · by_cases hJ : k₂ < J.card
      · rw [h2 J hJ, mul_zero, zero_mul, PolyExtAlg.single_zero, PolyExtAlg.zero_coeff]
      · rw [PolyExtAlg.single_coeff, ite_eq_right]
        intro hEq; have := hcard_sym I J; rw [← hEq] at this; omega
  · intro K hK
    rw [hexp, PolyExtAlg.sum_coeff, PolyExtAlg.mul_coeff]
    -- Split the double sum: only `I ⊆ K` with `J = K \ I` can give `(I \ J) ∪ (J \ I) = K`
    -- when `I.card ≤ k₁`, `J.card ≤ k₂`, `K.card = k₁ + k₂`!
    have houter : ∀ I : Finset (Fin N),
        (∑ J : Finset (Fin N), (PolyExtAlg.single ((I \ J) ∪ (J \ I))
            (f₁.coeff I * f₂.coeff J * ∏ i ∈ I ∩ J, MvPolynomial.X i)).coeff K) =
          if I ⊆ K then
            ((finExtSign I (K \ I) : ℤ) : MvPolynomial (Fin N) (ZMod 2)) *
              f₁.coeff I * f₂.coeff (K \ I)
          else 0 := fun I ↦ by
      have hsign : ((finExtSign I (K \ I) : ℤ) : MvPolynomial (Fin N) (ZMod 2)) = 1 := by
        rcases Int.units_eq_one_or (finExtSign I (K \ I)) with h | h
        · rw [h]; simp
        · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
          rw [← map_one MvPolynomial.C, ← map_neg MvPolynomial.C,
            show (-1 : ZMod 2) = 1 from rfl]
      by_cases hIK : I ⊆ K
      · rw [ite_eq_left hIK, hsign, one_mul]
        rw [Finset.sum_eq_single (K \ I)]
        · have hdisj : Disjoint I (K \ I) := Finset.disjoint_sdiff
          have hI1 : I \ (K \ I) = I := Finset.sdiff_eq_self_of_disjoint hdisj
          have hJ1 : (K \ I) \ I = K \ I := Finset.sdiff_eq_self_of_disjoint hdisj.symm
          have hu : (I \ (K \ I)) ∪ ((K \ I) \ I) = K := by
            rw [hI1, hJ1, Finset.union_sdiff_of_subset hIK]
          have hinter : I ∩ (K \ I) = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
          rw [hu, hinter, Finset.prod_empty, mul_one, PolyExtAlg.single_coeff, ite_eq_left rfl]
        · intro J _ hJne
          by_cases hIgt : k₁ < I.card
          · rw [h1 I hIgt, zero_mul, zero_mul, PolyExtAlg.single_zero, PolyExtAlg.zero_coeff]
          · by_cases hJgt : k₂ < J.card
            · rw [h2 J hJgt, mul_zero, zero_mul, PolyExtAlg.single_zero, PolyExtAlg.zero_coeff]
            · rw [PolyExtAlg.single_coeff, ite_eq_right]
              intro hEq
              have hc := hcard_sym I J; rw [← hEq] at hc
              have hinter0 : (I ∩ J).card = 0 := by omega
              have hdisj : Disjoint I J :=
                Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
              have hu : I ∪ J = K := by
                rw [Finset.sdiff_eq_self_of_disjoint hdisj,
                  Finset.sdiff_eq_self_of_disjoint hdisj.symm] at hEq
                exact hEq.symm
              exact hJne (by rw [← hu, Finset.union_sdiff_cancel_left hdisj])
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hIK]
        refine Finset.sum_eq_zero fun J _ ↦ ?_
        by_cases hIgt : k₁ < I.card
        · rw [h1 I hIgt, zero_mul, zero_mul, PolyExtAlg.single_zero, PolyExtAlg.zero_coeff]
        · by_cases hJgt : k₂ < J.card
          · rw [h2 J hJgt, mul_zero, zero_mul, PolyExtAlg.single_zero, PolyExtAlg.zero_coeff]
          · rw [PolyExtAlg.single_coeff, ite_eq_right]
            intro hEq
            have hc := hcard_sym I J; rw [← hEq] at hc
            have hinter0 : (I ∩ J).card = 0 := by omega
            have hdisj : Disjoint I J :=
              Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
            have hu : I ∪ J = K := by
              rw [Finset.sdiff_eq_self_of_disjoint hdisj,
                Finset.sdiff_eq_self_of_disjoint hdisj.symm] at hEq
              exact hEq.symm
            exact hIK (hu ▸ Finset.subset_union_left)
    simp_rw [PolyExtAlg.sum_coeff, houter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext I; simp [Finset.mem_powerset]

/-- `eSq` sends `solomonHom (yGen k)` to `dyadicOddQToElemTwo (dyadicE k)`. -/
theorem eSq_solomonHom_yGen (N : ℕ) (k : Fin N) :
    eSq N (solomonHom (ZMod 2) N (PolyExtAlg.yGen k)) = dyadicOddQToElemTwo N (dyadicE N k) := by
  have hpb : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) N) (PolyExtAlg.yGen k) =
      PolyExtAlg.yGen k := by
    apply PolyExtAlg.ext; intro I; rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.yGen_coeff]
    split_ifs <;> simp
  rw [solomonHom_apply, hpb, PolyExtAlg.extMap_yGen, map_sum, dyadicOddQToElemTwo_dyadicE]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : PolyExtAlg.polyIncl (esymmJacobian (ZMod 2) N i k) * PolyExtAlg.yGen i =
      PolyExtAlg.single {i} (esymmJacobian (ZMod 2) N i k) := by
    rw [PolyExtAlg.single_eq_polyIncl_mul]
    congr 1
    apply PolyExtAlg.ext; intro L; rw [PolyExtAlg.yGen_coeff, PolyExtAlg.single_coeff]
  rw [hs, eSq_single, Finset.prod_singleton, mul_comm, esymmJacobian_apply]
  congr 1
  -- Compute `pderiv i (esymm (Fin N) (ZMod 2) (k + 1))`:
  have hpd : MvPolynomial.pderiv i (MvPolynomial.esymm (Fin N) (ZMod 2) (k.val + 1)) =
      ∑ s ∈ (Finset.univ.erase i).powersetCard k.val, ∏ j ∈ s, MvPolynomial.X j := by
    unfold MvPolynomial.esymm; rw [map_sum]
    have hp : ∀ s : Finset (Fin N),
        MvPolynomial.pderiv i (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin N) (ZMod 2))) =
          if i ∈ s then ∏ j ∈ s.erase i, MvPolynomial.X j else 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, MvPolynomial.pderiv_mul, ih]
        by_cases hai : a = i
        · subst hai; simp [hat, Finset.erase_insert hat]
        · rw [MvPolynomial.pderiv_X_of_ne hai, zero_mul, zero_add]
          by_cases hit : i ∈ t
          · have hins : i ∈ insert a t := Finset.mem_insert_of_mem hit
            have hat' : a ∉ t.erase i := fun h ↦ hat (Finset.mem_of_mem_erase h)
            simp only [hit, hins, ↓reduceIte, Finset.erase_insert_of_ne hai,
              Finset.prod_insert hat']
          · have hins : i ∉ insert a t := by simp [Ne.symm hai, hit]
            simp [hit, hins]
    rw [Finset.sum_congr rfl fun s _ ↦ hp s, ← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs
      rw [Finset.mem_powersetCard]
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩,
        by rw [Finset.card_erase_of_mem hs.2, hs.1.2]; omega⟩
    · intro s₁ hs₁ s₂ hs₂ hEq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, hEq]
    · intro t ht; rw [Finset.mem_powersetCard] at ht
      have hit : i ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
      exact ⟨insert i t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hit, ht.2]⟩,
        Finset.mem_insert_self i t⟩, Finset.erase_insert hit⟩
  rw [hpd, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ by simp [sqPolyHom]

/-- `eSq` sends `solomonHom (polyIncl p)` to `dyadicOddQToElemTwo (aeval dyadicC p)`. -/
theorem eSq_solomonHom_polyIncl (N : ℕ) (p : MvPolynomial (Fin N) (ZMod 2)) :
    eSq N (solomonHom (ZMod 2) N (PolyExtAlg.polyIncl p)) =
      dyadicOddQToElemTwo N (MvPolynomial.aeval (dyadicC N) p) := by
  have hpb : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) N) (PolyExtAlg.polyIncl p) =
      PolyExtAlg.polyIncl (esymmPolyHom (ZMod 2) N p) := by
    apply PolyExtAlg.ext; intro I
    rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.polyIncl_coeff, PolyExtAlg.polyIncl_coeff]
    split_ifs <;> simp
  rw [solomonHom_apply, hpb, PolyExtAlg.extMap_polyIncl, eSq_polyIncl]
  clear hpb
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X p₁ k hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, esymmPolyHom_X, MvPolynomial.aeval_X,
      dyadicOddQToElemTwo_dyadicC]
    congr 1
    -- `sqPolyHom (Fin N) (esymm (Fin N) (ZMod 2) (k + 1)) = (esymmExt N (k + 1)) ^ 2` in char 2:
    have h2R : (2 : MvPolynomial (Fin N) (ZMod 2)) = 0 := by
      rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    have hsum_sq : ∀ (S : Finset (Finset (Fin N)))
        (f : Finset (Fin N) → MvPolynomial (Fin N) (ZMod 2)),
        (∑ a ∈ S, f a) ^ 2 = ∑ a ∈ S, (f a) ^ 2 := fun S f ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        calc (f a + ∑ x ∈ s, f x) ^ 2
            = f a ^ 2 + 2 * (f a * ∑ x ∈ s, f x) + (∑ x ∈ s, f x) ^ 2 := by ring
          _ = f a ^ 2 + (∑ x ∈ s, f x) ^ 2 := by rw [h2R, zero_mul, add_zero]
    rw [esymmExt_eq, MvPolynomial.esymm, map_sum, hsum_sq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_prod]
    exact (Finset.prod_congr rfl fun j _ ↦ by simp [sqPolyHom]).trans
      (Finset.prod_pow s 2 fun j ↦ (MvPolynomial.X j : MvPolynomial (Fin N) (ZMod 2)))

/-- Specialization `w_0 = w_1 = w`, `w_{j+2} = u_j` (`N ≥ 2`), targeting
`MvPolynomial (Option (Fin (N - 2))) (ZMod 2)`. -/
@[expose] def evalEq01 {N : ℕ} (h2 : 2 ≤ N) :
    MvPolynomial (Fin N) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Option (Fin (N - 2))) (ZMod 2) :=
  MvPolynomial.aeval fun i : Fin N ↦
    if hi : i.val < 2 then MvPolynomial.X none
    else MvPolynomial.X (some ⟨i.val - 2, by omega⟩)

@[simp] theorem evalEq01_X {N : ℕ} (h2 : 2 ≤ N) (i : Fin N) :
    evalEq01 h2 (MvPolynomial.X i) =
      if hi : i.val < 2 then MvPolynomial.X none
      else MvPolynomial.X (some ⟨i.val - 2, by omega⟩) := by
  simp [evalEq01]

/-- Pairwise degree-mod-`4` condition on `P ∈ (ZMod 2)[w_1, …, w_N]` (`N ≥ 2`): every monomial of
`evalEq01 h2 P` has `X none`-exponent divisible by `4`. -/
@[expose] def PairFourCond {N : ℕ} (h2 : 2 ≤ N) (P : MvPolynomial (Fin N) (ZMod 2)) : Prop :=
  ∀ d ∈ (evalEq01 h2 P).support, 4 ∣ d none

/-- Zero satisfies `PairFourCond`. -/
theorem pairFourCond_zero {N : ℕ} (h2 : 2 ≤ N) : PairFourCond h2 0 := by
  intro d hd
  rw [map_zero, MvPolynomial.support_zero] at hd
  exact absurd hd (Finset.notMem_empty d)

/-- One satisfies `PairFourCond`. -/
theorem pairFourCond_one {N : ℕ} (h2 : 2 ≤ N) : PairFourCond h2 1 := by
  intro d hd
  rw [map_one] at hd
  have hd0 : d = 0 := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hd
      (by rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)])
  subst hd0; simp

/-- `PairFourCond` is closed under addition. -/
theorem pairFourCond_add {N : ℕ} (h2 : 2 ≤ N) {P Q : MvPolynomial (Fin N) (ZMod 2)}
    (hP : PairFourCond h2 P) (hQ : PairFourCond h2 Q) : PairFourCond h2 (P + Q) := by
  intro d hd
  rw [map_add] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2'
  · exact hP d h1
  · exact hQ d h2'

/-- `PairFourCond` is closed under multiplication. -/
theorem pairFourCond_mul {N : ℕ} (h2 : 2 ≤ N) {P Q : MvPolynomial (Fin N) (ZMod 2)}
    (hP : PairFourCond h2 P) (hQ : PairFourCond h2 Q) : PairFourCond h2 (P * Q) := by
  intro d hd
  rw [map_mul] at hd
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨a, ha, b, hb, rfl⟩
  exact dvd_add (hP a ha) (hQ b hb)

/-- Any `(ZMod 2)`-polynomial invariant under swapping coordinates `0` and `1` maps under
`evalEq01 h2` into polynomials whose `X none`-exponents are all EVEN! -/
theorem evalEq01_even_of_swap_inv {N : ℕ} (h2 : 2 ≤ N)
    {q : MvPolynomial (Fin N) (ZMod 2)}
    (hswap : MvPolynomial.rename (Equiv.swap (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩) q = q) :
    ∀ d ∈ (evalEq01 h2 q).support, 2 ∣ d none := by
  let p0 : Fin N := ⟨0, by omega⟩
  let p1 : Fin N := ⟨1, by omega⟩
  let τ : Equiv.Perm (Fin N) := Equiv.swap p0 p1
  have _hτ_inv : ∀ a : Fin N, τ (τ a) = a := Equiv.swap_apply_self p0 p1
  -- Image of a monomial exponent `e` under `evalEq01 h2`:
  let imgExp : (Fin N →₀ ℕ) → (Option (Fin (N - 2)) →₀ ℕ) := fun e ↦
    Finsupp.equivFunOnFinite.symm fun
      | none => e p0 + e p1
      | some j => e ⟨j.val + 2, by omega⟩
  have hev_mon : ∀ (e : Fin N →₀ ℕ) (c : ZMod 2),
      evalEq01 h2 (MvPolynomial.monomial e c) = MvPolynomial.monomial (imgExp e) c := fun e c ↦ by
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap,
      AlgHom.commutes, MvPolynomial.C_eq_algebraMap]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fintype.prod_option]
    have hsplit : (Finset.univ : Finset (Fin N)) =
        insert p0 (insert p1 (Finset.univ.image fun j : Fin (N - 2) ↦
          (⟨j.val + 2, by omega⟩ : Fin N))) := by
      ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      by_cases h0 : a.val = 0
      · left; exact Fin.ext h0
      · by_cases h1 : a.val = 1
        · right; left; exact Fin.ext h1
        · right; right; exact ⟨⟨a.val - 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    have hp01 : p0 ≠ p1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
    have hp0_not : p0 ∉ insert p1 (Finset.univ.image fun j : Fin (N - 2) ↦
        (⟨j.val + 2, by omega⟩ : Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
      exact ⟨hp01, fun ⟨j, hj⟩ ↦ by have := congrArg Fin.val hj; dsimp only [p0] at this; omega⟩
    have hp1_not : p1 ∉ (Finset.univ.image fun j : Fin (N - 2) ↦
        (⟨j.val + 2, by omega⟩ : Fin N)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp only [p1] at this; omega
    have hinj : Function.Injective (fun j : Fin (N - 2) ↦ (⟨j.val + 2, by omega⟩ : Fin N)) :=
      fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
    rw [hsplit, Finset.prod_insert hp0_not, Finset.prod_insert hp1_not, Finset.prod_image
      (fun _ _ _ _ h ↦ hinj h), ← mul_assoc]
    congr 1
    · rw [map_pow, map_pow, evalEq01, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        dite_eq_left (by dsimp only [p0]; omega : p0.val < 2),
        dite_eq_left (by dsimp only [p1]; omega : p1.val < 2), ← pow_add]
      rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_pow, evalEq01, MvPolynomial.aeval_X, dite_eq_right (by omega : ¬ j.val + 2 < 2)]
      congr 2
  have hcoeff_swap : ∀ e : Fin N →₀ ℕ, q.coeff (e.equivMapDomain τ) = q.coeff e := fun e ↦ by
    have h := congrArg (fun p : MvPolynomial (Fin N) (ZMod 2) ↦ p.coeff (e.equivMapDomain τ)) hswap
    rw [Finsupp.equivMapDomain_eq_mapDomain] at h ⊢
    rw [MvPolynomial.coeff_rename_mapDomain _ τ.injective] at h
    exact h.symm
  have himg_swap : ∀ e : Fin N →₀ ℕ, imgExp (e.equivMapDomain τ) = imgExp e := fun e ↦ by
    ext v; rcases v with _ | j
    · change e.equivMapDomain τ p0 + e.equivMapDomain τ p1 = e p0 + e p1
      have hp0 : e.equivMapDomain τ p0 = e p1 := by
        rw [Finsupp.equivMapDomain_apply]; simp [τ, p0, p1]
      have hp1 : e.equivMapDomain τ p1 = e p0 := by
        rw [Finsupp.equivMapDomain_apply]; simp [τ, p0, p1]
      rw [hp0, hp1, add_comm]
    · change e.equivMapDomain τ ⟨j.val + 2, by omega⟩ = e ⟨j.val + 2, by omega⟩
      rw [Finsupp.equivMapDomain_apply]
      have hne0 : (⟨j.val + 2, by omega⟩ : Fin N) ≠ p0 := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [p0] at this; omega
      have hne1 : (⟨j.val + 2, by omega⟩ : Fin N) ≠ p1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [p1] at this; omega
      simp [τ, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  intro d hd
  by_contra hodd
  have hcoeff0 : (evalEq01 h2 q).coeff d = 0 := by
    rw [MvPolynomial.as_sum q, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ e ∈ q.support,
        (evalEq01 h2 (MvPolynomial.monomial e (q.coeff e))).coeff d =
          if imgExp e = d then q.coeff e else 0 := fun e _ ↦ by
      rw [hev_mon, MvPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    let S := q.support.filter fun e ↦ imgExp e = d
    -- Every `e ∈ S` has `e p0 ≠ e p1` (since `e p0 + e p1 = d none` is odd!), so `e ↦ e ∘ τ` is a
    -- fixed-point-free involution on `S` preserving `q.coeff`!
    have hτS : ∀ e ∈ S, e.equivMapDomain τ ∈ S := fun e he ↦ by
      have he' := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨?_, by rw [himg_swap, he'.2]⟩
      rw [MvPolynomial.mem_support_iff, hcoeff_swap]
      exact MvPolynomial.mem_support_iff.mp he'.1
    have _hτne : ∀ e ∈ S, e.equivMapDomain τ ≠ e := fun e he hEq ↦ by
      have hd_eq := (Finset.mem_filter.mp he).2
      have h01 := DFunLike.congr_fun hEq p0
      rw [Finsupp.equivMapDomain_apply] at h01
      simp only [τ, Equiv.symm_swap, Equiv.swap_apply_left] at h01
      have hsum : d none = e p0 + e p1 := (DFunLike.congr_fun hd_eq none).symm
      rw [h01, ← two_mul] at hsum
      exact hodd ⟨e p0, hsum⟩
    have hpair : ∑ e ∈ S, q.coeff e =
        ∑ e ∈ S.filter (fun e ↦ e p0 < e p1), (q.coeff e + q.coeff (e.equivMapDomain τ)) := by
      let Slt := S.filter fun e ↦ e p0 < e p1
      let Sgt := S.filter fun e ↦ e p1 < e p0
      have hdisj : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : S = Slt ∪ Sgt := by
        ext e; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          have hne : e p0 ≠ e p1 := fun h01 ↦ by
            have hsum : d none = e p0 + e p1 :=
              (DFunLike.congr_fun (Finset.mem_filter.mp he).2 none).symm
            rw [h01, ← two_mul] at hsum; exact hodd ⟨e p1, hsum⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨he, hlt⟩
          · exact Or.inr ⟨he, hgt⟩
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun e _ ↦ e.equivMapDomain τ) ?_ ?_ ?_
        (fun e _ ↦ by rw [hcoeff_swap, hcoeff_swap])
      · intro e he
        have he' := Finset.mem_filter.mp he
        refine Finset.mem_filter.mpr ⟨hτS e he'.1, ?_⟩
        rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
        simp only [τ, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact he'.2
      · intro e₁ _ e₂ _ hEq
        have := congrArg (fun f : Fin N →₀ ℕ ↦ f.equivMapDomain τ) hEq
        have hinv : ∀ f : Fin N →₀ ℕ, (f.equivMapDomain τ).equivMapDomain τ = f := fun f ↦ by
          ext a; rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]; simp [τ]
        rwa [hinv, hinv] at this
      · intro e he
        have he' := Finset.mem_filter.mp he
        refine ⟨e.equivMapDomain τ, Finset.mem_filter.mpr ⟨hτS e he'.1, ?_⟩, ?_⟩
        · rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
          simp only [τ, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact he'.2
        · ext a; rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]; simp [τ]
    rw [hpair]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [hcoeff_swap, CharTwo.add_self_eq_zero]
  exact MvPolynomial.mem_support_iff.mp hd hcoeff0

/-- Every element in the image of `dyadicOddQToElemTwo N` (`N ≥ 2`) satisfies `PairFourCond h2`. -/
theorem pairFourCond_dyadicOddQToElemTwo {N : ℕ} (h2 : 2 ≤ N) (a : DyadicOddQAlg N) :
    PairFourCond h2 (dyadicOddQToElemTwo N a) := by
  let S : Subalgebra (ZMod 2) (MvPolynomial (Fin N) (ZMod 2)) :=
    { carrier := {P | PairFourCond h2 P}
      mul_mem' := pairFourCond_mul h2
      one_mem' := pairFourCond_one h2
      add_mem' := pairFourCond_add h2
      zero_mem' := pairFourCond_zero h2
      algebraMap_mem' := fun c ↦ by
        by_cases hc : c = 0
        · rw [hc, map_zero]; exact pairFourCond_zero h2
        · have hc1 : c = 1 := by
            have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
            exact (h01 c).resolve_left hc
          rw [hc1, map_one]; exact pairFourCond_one h2 }
  suffices hgen : (∀ k : Fin N, dyadicOddQToElemTwo N (dyadicC N k) ∈ S) ∧
      (∀ k : Fin N, dyadicOddQToElemTwo N (dyadicE N k) ∈ S) by
    let liftS : DyadicOddQAlg N →ₐ[ZMod 2] S :=
      dyadicOddQLift N (fun k ↦ ⟨dyadicOddQToElemTwo N (dyadicC N k), hgen.1 k⟩)
        (fun k ↦ ⟨dyadicOddQToElemTwo N (dyadicE N k), hgen.2 k⟩) fun k ↦ Subtype.ext <| by
          have hsq := congrArg (dyadicOddQToElemTwo N) (dyadicE_sq N k)
          rw [map_pow] at hsq
          refine hsq.trans ?_
          rw [strictPairSum_eq, strictPairSum_eq, map_sum]
          change _ = S.val (∑ _ ∈ _, _)
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, map_mul]
          have hseq : ∀ t : ℕ, dyadicOddQToElemTwo N (dyadicCExt N t) =
              (dyadicSeqExt N (fun i ↦ (⟨dyadicOddQToElemTwo N (dyadicC N i), hgen.1 i⟩ : S))
                t).1 := by
            intro t; cases t with
            | zero =>
              rw [dyadicCExt_zero, dyadicSeqExt_zero]
              exact map_one (dyadicOddQToElemTwo N)
            | succ m =>
              rw [dyadicCExt_succ, dyadicSeqExt_succ]
              split_ifs <;> simp
          rw [hseq, hseq]
          rfl
    have hcomp : S.val.comp liftS = dyadicOddQToElemTwo N :=
      dyadicOddQAlg_hom_ext (fun k ↦ by simp [liftS]) (fun k ↦ by simp [liftS])
    have ha : dyadicOddQToElemTwo N a = (liftS a).1 := by
      rw [← hcomp]; rfl
    rw [ha]; exact (liftS a).2
  constructor
  · intro k
    change PairFourCond h2 (dyadicOddQToElemTwo N (dyadicC N k))
    rw [dyadicOddQToElemTwo_dyadicC]
    intro d hd
    rw [map_pow] at hd
    have hsq : ∀ p : MvPolynomial (Option (Fin (N - 2))) (ZMod 2),
        p ^ 2 = sqPolyHom _ p := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, ← map_pow]
        have hcz : c ^ 2 = c := by
          have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases h01 c with rfl | rfl <;> decide
        rw [hcz]
      | add a b ha hb =>
        rw [map_add, ← ha, ← hb]
        have h2R : (2 : MvPolynomial (Option (Fin (N - 2))) (ZMod 2)) = 0 := by
          rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
        calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
          _ = a ^ 2 + b ^ 2 := by rw [h2R, zero_mul, add_zero]
      | mul_X a u ha =>
        rw [mul_pow, ha, map_mul, sqPolyHom, MvPolynomial.aeval_X]
    rw [hsq] at hd
    have hev := evalEq01_even_of_swap_inv h2 (q := esymmExt N (k.val + 1)) (by
      rw [esymmExt_eq]; exact MvPolynomial.esymm_isSymmetric (Fin N) (ZMod 2) (k.val + 1) _)
    rw [MvPolynomial.as_sum (evalEq01 h2 (esymmExt N (k.val + 1))), map_sum] at hd
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨e, he, hde⟩
    rw [sqPolyHom_monomial] at hde
    have hde_eq : d = 2 • e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hde)
    rw [hde_eq, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rcases hev e he with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  · intro k
    change PairFourCond h2 (dyadicOddQToElemTwo N (dyadicE N k))
    rw [dyadicOddQToElemTwo_dyadicE]
    intro d hd
    rw [map_sum] at hd
    -- Split `∑ i : Fin N`: `i = 0` and `i = 1` cancel mod 2; for `i ≥ 2` the inner sum is
    -- `swap 0 1`-symmetric squares so every exponent of `X none` is `0` or `4`!
    let p0 : Fin N := ⟨0, by omega⟩
    let p1 : Fin N := ⟨1, by omega⟩
    let τ : Equiv.Perm (Fin N) := Equiv.swap p0 p1
    let term : Fin N → MvPolynomial (Fin N) (ZMod 2) := fun i ↦
      MvPolynomial.X i *
        ∑ s ∈ (Finset.univ.erase i).powersetCard k.val, ∏ j ∈ s, (MvPolynomial.X j) ^ 2
    have h01_eq : evalEq01 h2 (term p0) = evalEq01 h2 (term p1) := by
      have hcomp : (evalEq01 h2).comp (MvPolynomial.rename τ) = evalEq01 h2 := by
        refine MvPolynomial.algHom_ext fun a ↦ ?_
        rw [AlgHom.comp_apply, MvPolynomial.rename_X, evalEq01, MvPolynomial.aeval_X,
          MvPolynomial.aeval_X]
        by_cases ha0 : a = p0
        · subst ha0; simp [τ, p0, p1]
        · by_cases ha1 : a = p1
          · subst ha1; simp [τ, p0, p1]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne ha0 ha1]
      have hren : MvPolynomial.rename τ (term p0) = term p1 := by
        dsimp only [term]
        rw [map_mul, MvPolynomial.rename_X, map_sum]
        refine congrArg₂ (· * ·) (by simp [τ]) ?_
        refine Finset.sum_bij (fun s _ ↦ s.map τ.toEmbedding) ?_ ?_ ?_ (fun s _ ↦ by
          rw [map_prod, Finset.prod_map]
          refine Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, MvPolynomial.rename_X]; rfl)
        · intro s hs; rw [Finset.mem_powersetCard] at hs ⊢
          refine ⟨fun x hx ↦ ?_, by rw [Finset.card_map, hs.2]⟩
          rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
          have hj0 := (Finset.mem_erase.mp (hs.1 hj)).1
          exact Finset.mem_erase.mpr ⟨fun h ↦ hj0 (τ.injective (by simpa [τ] using h)),
            Finset.mem_univ _⟩
        · intro s₁ _ s₂ _ hEq; exact Finset.map_injective τ.toEmbedding hEq
        · intro t ht; rw [Finset.mem_powersetCard] at ht
          refine ⟨t.map τ.toEmbedding, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
            by rw [Finset.card_map, ht.2]⟩, by ext x; simp [τ]⟩
          rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
          have hj1 := (Finset.mem_erase.mp (ht.1 hj)).1
          exact Finset.mem_erase.mpr ⟨fun h ↦ hj1 (τ.injective (by simpa [τ] using h)),
            Finset.mem_univ _⟩
      rw [← hren, ← AlgHom.comp_apply, hcomp]
    have hsplit : (∑ i : Fin N, evalEq01 h2 (term i)) =
        ∑ i ∈ (Finset.univ.erase p0).erase p1, evalEq01 h2 (term i) := by
      have hp0 : p0 ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ p0
      have hp1 : p1 ∈ (Finset.univ : Finset (Fin N)).erase p0 :=
        Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [p0, p1] at this; omega,
          Finset.mem_univ p1⟩
      have hadd0 : ∀ u : MvPolynomial (Option (Fin (N - 2))) (ZMod 2), u + u = 0 := fun u ↦ by
        have h2R : (2 : MvPolynomial (Option (Fin (N - 2))) (ZMod 2)) = 0 := by
          rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
        rw [← two_mul, h2R, zero_mul]
      rw [← Finset.add_sum_erase _ _ hp0, ← Finset.add_sum_erase _ _ hp1, ← add_assoc, h01_eq,
        hadd0, zero_add]
    change d ∈ (∑ i : Fin N, evalEq01 h2 (term i)).support at hd
    rw [hsplit] at hd
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨i, hi, hdi⟩
    have hi0 : i ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi1 : i ≠ p1 := (Finset.mem_erase.mp hi).1
    have hi_ge : ¬ i.val < 2 := by
      intro hlt
      have : i = p0 ∨ i = p1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
        · exact Or.inl (Fin.ext (by dsimp only [p0]; omega))
        · exact Or.inr (Fin.ext (by dsimp only [p1]; omega))
      exact this.elim hi0 hi1
    dsimp only [term] at hdi
    rw [map_mul, evalEq01, MvPolynomial.aeval_X, dite_eq_right hi_ge] at hdi
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hdi) with ⟨a, ha, b, hb, rfl⟩
    have ha_eq : a = Finsupp.single (some ⟨i.val - 2, by omega⟩) 1 := by
      rw [MvPolynomial.X] at ha
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    rw [ha_eq, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add]
    -- The inner factor is `sqPolyHom (∑ s ∈ (univ.erase i).powersetCard k, ∏ j ∈ s, X j)`:
    set g : MvPolynomial (Fin N) (ZMod 2) :=
      ∑ s ∈ (Finset.univ.erase i).powersetCard k.val, ∏ j ∈ s, MvPolynomial.X j
    have hinner : (∑ s ∈ (Finset.univ.erase i).powersetCard k.val,
        ∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin N) (ZMod 2)) ^ 2) =
        sqPolyHom (Fin N) g := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ by simp [sqPolyHom]
    have hcomm_sq : (evalEq01 h2).comp (sqPolyHom (Fin N)) =
        (sqPolyHom (Option (Fin (N - 2)))).comp (evalEq01 h2) := by
      refine MvPolynomial.algHom_ext fun a ↦ ?_
      simp only [AlgHom.comp_apply, sqPolyHom, evalEq01, map_pow, MvPolynomial.aeval_X]
      split_ifs <;> simp
    have hg_swap : MvPolynomial.rename τ g = g := by
      dsimp only [g]; rw [map_sum]
      refine Finset.sum_bij (fun s _ ↦ s.map τ.toEmbedding) ?_ ?_ ?_ (fun s _ ↦ by
        rw [map_prod, Finset.prod_map]
        exact Finset.prod_congr rfl fun j _ ↦ MvPolynomial.rename_X τ j)
      · intro s hs; rw [Finset.mem_powersetCard] at hs ⊢
        refine ⟨fun x hx ↦ ?_, by rw [Finset.card_map, hs.2]⟩
        rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
        have hji := (Finset.mem_erase.mp (hs.1 hj)).1
        have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hi0 hi1
        exact Finset.mem_erase.mpr ⟨fun h ↦ hji (τ.injective (h.trans hτi.symm)),
          Finset.mem_univ _⟩
      · intro s₁ _ s₂ _ hEq; exact Finset.map_injective τ.toEmbedding hEq
      · intro t ht; rw [Finset.mem_powersetCard] at ht
        have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hi0 hi1
        refine ⟨t.map τ.toEmbedding, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
          by rw [Finset.card_map, ht.2]⟩, by ext x; simp [τ]⟩
        rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
        have hji := (Finset.mem_erase.mp (ht.1 hj)).1
        exact Finset.mem_erase.mpr ⟨fun h ↦ hji (τ.injective (h.trans hτi.symm)),
          Finset.mem_univ _⟩
    change b ∈ (evalEq01 h2 _).support at hb
    rw [hinner, ← AlgHom.comp_apply, hcomm_sq, AlgHom.comp_apply,
      MvPolynomial.as_sum (evalEq01 h2 g), map_sum] at hb
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hb) with ⟨e, he, hbe⟩
    rw [sqPolyHom_monomial] at hbe
    have hbe_eq : b = 2 • e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hbe)
    rw [hbe_eq, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rcases evalEq01_even_of_swap_inv h2 hg_swap e he with ⟨t, ht⟩
    exact ⟨t, by omega⟩

/-- Symmetry of `P` corresponds directly to `IsPermInvariant (eSq.symm P)`. -/
theorem isPermInvariant_eSq_symm {N : ℕ} {P : MvPolynomial (Fin N) (ZMod 2)}
    (hP : P.IsSymmetric) : IsPermInvariant ((eSq N).symm P) := by
  rw [isPermInvariant_iff]
  intro σ
  apply (eSq N).injective
  have hcomm_ren : ∀ f : PolyExtAlg (ZMod 2) N,
      eSq N (permAct σ f) = MvPolynomial.rename σ (eSq N f) := fun f ↦ by
    rw [eSq_apply, eSq_apply, map_sum]
    refine Finset.sum_bij (fun I _ ↦ I.map σ⁻¹.toEmbedding) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro I₁ _ I₂ _ hEq; exact Finset.map_injective σ⁻¹.toEmbedding hEq
    · intro J _; exact ⟨J.map σ.toEmbedding, Finset.mem_univ _, by
        ext x; simp [Equiv.Perm.inv_def]⟩
    · intro I _
      rw [permAct_coeff, map_mul, map_mul, map_prod]
      have hsign : ((permSetSign σ (I.map σ⁻¹.toEmbedding) : ℤ) : MvPolynomial (Fin N) (ZMod 2)) =
          1 := by
        rcases Int.units_eq_one_or (permSetSign σ (I.map σ⁻¹.toEmbedding)) with h | h
        · rw [h]; simp
        · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
          rw [← map_one MvPolynomial.C, ← map_neg MvPolynomial.C,
            show (-1 : ZMod 2) = 1 from rfl]
      rw [hsign, map_one, one_mul]
      have hsq_ren : (sqPolyHom (Fin N)).comp (MvPolynomial.rename σ) =
          (MvPolynomial.rename σ).comp (sqPolyHom (Fin N)) := by
        refine MvPolynomial.algHom_ext fun a ↦ by simp [sqPolyHom]
      rw [← AlgHom.comp_apply, hsq_ren, AlgHom.comp_apply]
      congr 1
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp [MvPolynomial.rename_X]
  rw [hcomm_ren, LinearEquiv.apply_symm_apply, hP σ]


end DyadicThreeImageAlg

end PaperLib.Algebra.KTheory.QuillenFiniteField
