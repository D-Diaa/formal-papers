/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType

import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension

/-!
# Smooth Complete Intersection Equations at the Identity

This module establishes the local algebraic complete-intersection presentation at the identity
point (counit) of a smooth finite-type affine algebraic group `G` over a field `F`:

1. `PaperLib.RepresentationTheory.SemisimpleLocal.counit_aeval_eq_eval_zero`: evaluation of a
   polynomial in augmentation-ideal generators under the counit agrees with evaluation at `0`.
2. `PaperLib.RepresentationTheory.SemisimpleLocal.pderivAnnihilator` and
   `PaperLib.RepresentationTheory.SemisimpleLocal.derivationEquivAnnihilator`: identification of
   the Lie algebra `Derivation F H (Bialgebra.CounitAlgebra F H F)` with the tangent kernel of
   the defining ideal at `0`.
3. `PaperLib.RepresentationTheory.SemisimpleLocal.exists_smooth_complete_intersection_equations`:
   smoothness produces `n - d` defining polynomials `(g_k)` and `d` coordinate indices `σ` whose
   Jacobian at `0` is a linear isomorphism and which cut out the defining ideal `I` in a principal
   open neighborhood `{h ≠ 0}` around `0` (`h(0) ≠ 0`).
-/

public section

open CategoryTheory TauCeti

namespace PaperLib.RepresentationTheory.SemisimpleLocal

universe u

section SmoothCompleteIntersection

/-- Evaluating a polynomial in augmentation-ideal generators `(a i)` under the counit equals
evaluating the polynomial at `0`. -/
theorem counit_aeval_eq_eval_zero {F : Type u} [Field F]
    {H : Type u} [CommRing H] [HopfAlgebra F H] {n : ℕ} (a : Fin n → H)
    (ha : ∀ i, Bialgebra.counitAlgHom F H (a i) = 0) (p : MvPolynomial (Fin n) F) :
    Bialgebra.counitAlgHom F H (MvPolynomial.aeval a p) = MvPolynomial.eval (0 : Fin n → F) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Pi.zero_apply, mul_zero]
      rw [ha i, mul_zero]

private lemma algEquivSelf_smul {F : Type u} [Field F] {H : Type u} [CommRing H] [HopfAlgebra F H]
    (h : H) (z : Bialgebra.CounitAlgebra F H F) :
    (Bialgebra.CounitAlgebra.algEquivSelf F H F) (h • z) =
      Bialgebra.counitAlgHom F H h * (Bialgebra.CounitAlgebra.algEquivSelf F H F) z := by
  have h1 : h • z =
      algebraMap F (Bialgebra.CounitAlgebra F H F) (Bialgebra.counitAlgHom F H h) * z := by
    rw [Algebra.smul_def, Bialgebra.CounitAlgebra.algebraMap_apply]
    rfl
  rw [h1, map_mul, AlgEquiv.commutes]
  rfl

private lemma derivation_aeval_eq_sum {F : Type u} [Field F]
    {H : Type u} [CommRing H] [HopfAlgebra F H] {n : ℕ} (a : Fin n → H)
    (ha : ∀ i, Bialgebra.counitAlgHom F H (a i) = 0)
    (D : Derivation F H (Bialgebra.CounitAlgebra F H F)) (p : MvPolynomial (Fin n) F) :
    (Bialgebra.CounitAlgebra.algEquivSelf F H F) (D (MvPolynomial.aeval a p)) =
      ∑ i : Fin n, (MvPolynomial.pderiv i p).eval (0 : Fin n → F) *
        (Bialgebra.CounitAlgebra.algEquivSelf F H F) (D (a i)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      have hC : (MvPolynomial.aeval a) (MvPolynomial.C c) = algebraMap F H c := by simp
      rw [hC, Derivation.map_algebraMap, map_zero]
      simp only [MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
      have hmul : (MvPolynomial.aeval a) (p * MvPolynomial.X i) = MvPolynomial.aeval a p * a i := by
        simp
      rw [hmul, Derivation.leibniz, map_add, algEquivSelf_smul, algEquivSelf_smul,
        counit_aeval_eq_eval_zero a ha, ha i, zero_mul, add_zero]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        MvPolynomial.eval_X, Pi.zero_apply, mul_zero, zero_add, Pi.single_apply,
        apply_ite (MvPolynomial.eval (0 : Fin n → F)), map_zero, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma exists_augmentation_generators {F : Type u} [Field F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) :
    ∃ (n : ℕ) (a : Fin n → G.obj),
      (∀ i, Bialgebra.counitAlgHom F G.obj (a i) = 0) ∧
      Algebra.adjoin F (Set.range a) = ⊤ := by
  have hfg : (⊤ : Subalgebra F G.obj).FG := Algebra.FiniteType.out
  rw [Subalgebra.fg_def] at hfg
  obtain ⟨t, ht_fin, ht_gen⟩ := hfg
  let s : Finset G.obj := ht_fin.toFinset
  have hs_gen : Algebra.adjoin F (s : Set G.obj) = ⊤ := by
    simpa [s, ht_fin.coe_toFinset] using ht_gen
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let a : Fin s.card → G.obj := fun i ↦
    (e i : G.obj) - algebraMap F G.obj (Bialgebra.counitAlgHom F G.obj (e i : G.obj))
  refine ⟨s.card, a, fun i ↦ ?_, ?_⟩
  · simp [a]
  · rw [eq_top_iff, ← hs_gen]
    refine Algebra.adjoin_le fun x hx ↦ ?_
    let i : Fin s.card := e.symm ⟨x, hx⟩
    have hxi : (e i : G.obj) = x := by simp [i]
    have hx_eq : x = a i + algebraMap F G.obj (Bialgebra.counitAlgHom F G.obj x) := by
      simp [a, hxi]
    rw [hx_eq]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨i, rfl⟩) (algebraMap_mem _ _)

/-- Surjectivity of `MvPolynomial.aeval a` when `Set.range a` generates `H` as an `F`-algebra. -/
theorem aeval_surjective_of_adjoin_eq_top {F : Type u} [Field F]
    {H : Type u} [CommRing H] [Algebra F H] {n : ℕ} {a : Fin n → H}
    (ha : Algebra.adjoin F (Set.range a) = ⊤) :
    Function.Surjective (MvPolynomial.aeval (R := F) a) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← ha]
  refine Algebra.adjoin_le fun x hx ↦ ?_
  obtain ⟨i, rfl⟩ := hx
  exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X a i⟩

private lemma ideal_mem_mul_of_formallySmooth {F : Type u} [Field F]
    {H : Type u} [CommRing H] [HopfAlgebra F H] [Algebra.Smooth F H]
    {n : ℕ} (a : Fin n → H)
    (ha_counit : ∀ i, Bialgebra.counitAlgHom F H (a i) = 0)
    (ha_gen : Algebra.adjoin F (Set.range a) = ⊤) :
    let P := MvPolynomial (Fin n) F
    let π : P →ₐ[F] H := MvPolynomial.aeval a
    let I : Ideal P := RingHom.ker π.toRingHom
    let m0 : Ideal P := RingHom.ker (MvPolynomial.eval (0 : Fin n → F))
    I ≤ m0 ∧
    ∀ f ∈ I, (∀ i, (MvPolynomial.pderiv i f).eval (0 : Fin n → F) = 0) → f ∈ m0 * I := by
  intro P π I m0
  have hIm0 : I ≤ m0 := by
    intro f hf
    change MvPolynomial.eval (0 : Fin n → F) f = 0
    rw [← counit_aeval_eq_eval_zero a ha_counit f]
    have hπf : π f = 0 := hf
    change (Bialgebra.counitAlgHom F H) (π f) = 0
    rw [hπf, map_zero]
  refine ⟨hIm0, fun f hfI hpf ↦ ?_⟩
  have hsurj : Function.Surjective π := aeval_surjective_of_adjoin_eq_top ha_gen
  let ePI_hom : (P ⧸ I) →ₐ[F] H := Ideal.Quotient.liftₐ I π fun _ hx ↦ hx
  have hePI_bij : Function.Bijective ePI_hom := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | H x =>
          induction y using Submodule.Quotient.induction_on with
          | H y =>
              apply Ideal.Quotient.eq.mpr
              change π (x - y) = 0
              rw [map_sub]
              exact sub_eq_zero.mpr hxy
    · intro y
      obtain ⟨p, rfl⟩ := hsurj y
      exact ⟨Ideal.Quotient.mk I p, rfl⟩
  let ePI : (P ⧸ I) ≃ₐ[F] H := AlgEquiv.ofBijective ePI_hom hePI_bij
  let mk2 : P →ₐ[F] (P ⧸ I ^ 2) := Ideal.Quotient.mkₐ F (I ^ 2)
  let I_B : Ideal (P ⧸ I ^ 2) := Ideal.map mk2.toRingHom I
  have hIB2_bot : I_B ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    change mk2 x = 0
    simpa [mk2, Ideal.Quotient.eq_zero_iff_mem] using hx
  have hNil : IsNilpotent I_B := ⟨2, hIB2_bot⟩
  let qB : (P ⧸ I ^ 2) →ₐ[F] (P ⧸ I) :=
    Ideal.Quotient.factorₐ F (Ideal.pow_le_self (by decide : 2 ≠ 0))
  have hqB_ker : ∀ z, qB z = 0 ↔ z ∈ I_B := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H p =>
        change Ideal.Quotient.mk I p = 0 ↔ mk2 p ∈ Ideal.map mk2.toRingHom I
        rw [Ideal.Quotient.eq_zero_iff_mem]
        constructor
        · intro hp
          exact Ideal.mem_map_of_mem mk2.toRingHom hp
        · intro hp
          rcases (Ideal.mem_map_iff_of_surjective mk2.toRingHom Ideal.Quotient.mk_surjective).mp hp
            with ⟨y, hyI, hy_eq⟩
          have hsub : p - y ∈ I ^ 2 := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
            exact sub_eq_zero.mpr hy_eq.symm
          have hsubI : p - y ∈ I := Ideal.pow_le_self (by decide : 2 ≠ 0) hsub
          simpa using I.add_mem hsubI hyI
  let liftQB : ((P ⧸ I ^ 2) ⧸ I_B) →ₐ[F] (P ⧸ I) :=
    Ideal.Quotient.liftₐ I_B qB fun z hz ↦ (hqB_ker z).mpr hz
  let φ_quot : ((P ⧸ I ^ 2) ⧸ I_B) →ₐ[F] H := ePI.toAlgHom.comp liftQB
  have hφ_bij : Function.Bijective φ_quot := by
    constructor
    · intro x y hxy
      have hxy1 : liftQB x = liftQB y := ePI.injective hxy
      induction x using Submodule.Quotient.induction_on with
      | H x =>
          induction y using Submodule.Quotient.induction_on with
          | H y =>
              apply Ideal.Quotient.eq.mpr
              rw [← hqB_ker, map_sub]
              exact sub_eq_zero.mpr hxy1
    · intro y
      obtain ⟨p, rfl⟩ := hsurj y
      exact ⟨Ideal.Quotient.mk I_B (mk2 p), rfl⟩
  let φ_equiv : ((P ⧸ I ^ 2) ⧸ I_B) ≃ₐ[F] H := AlgEquiv.ofBijective φ_quot hφ_bij
  have : Algebra.FormallySmooth F H := Algebra.Smooth.formallySmooth
  let s0 : H →ₐ[F] (P ⧸ I ^ 2) := Algebra.FormallySmooth.lift I_B hNil φ_equiv.symm.toAlgHom
  let s : P →ₐ[F] (P ⧸ I ^ 2) := s0.comp π
  let δ : P → (P ⧸ I ^ 2) := fun p ↦ mk2 p - s p
  have hδ_mem : ∀ p : P, δ p ∈ I_B := by
    intro p
    rw [← hqB_ker, map_sub]
    apply sub_eq_zero.mpr
    have hcomp := AlgHom.congr_fun
      (Algebra.FormallySmooth.comp_lift I_B hNil φ_equiv.symm.toAlgHom) (π p)
    have hq_eq : Ideal.Quotient.mkₐ F I_B (s p) = φ_equiv.symm (π p) := hcomp
    have hePI_qB : ePI (qB (mk2 p)) = π p := rfl
    have hePI_s : ePI (qB (s p)) = π p := by
      have h1 : φ_equiv (Ideal.Quotient.mkₐ F I_B (s p)) =
          φ_equiv (φ_equiv.symm (π p)) := congrArg φ_equiv hq_eq
      rw [AlgEquiv.apply_symm_apply] at h1
      exact h1
    exact ePI.injective (hePI_qB.trans hePI_s.symm)
  have hδ_mul_zero : ∀ p q : P, δ p * δ q = 0 := by
    intro p q
    have hpq : δ p * δ q ∈ I_B ^ 2 := by
      simpa only [sq] using Ideal.mul_mem_mul (hδ_mem p) (hδ_mem q)
    rwa [hIB2_bot] at hpq
  have hδ_leibniz : ∀ p q : P, δ (p * q) = s p * δ q + s q * δ p := by
    intro p q
    have h0 : (mk2 p - s p) * (mk2 q - s q) = 0 := hδ_mul_zero p q
    have hexp : mk2 (p * q) - s (p * q) =
        s p * (mk2 q - s q) + s q * (mk2 p - s p) + (mk2 p - s p) * (mk2 q - s q) := by
      simp only [map_mul]
      ring
    rw [← add_zero (s p * δ q + s q * δ p), ← h0]
    exact hexp
  have hδ_sum : ∀ p : P, δ p = ∑ i : Fin n, s (MvPolynomial.pderiv i p) * δ (MvPolynomial.X i) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
        have hC : mk2 (MvPolynomial.C c) = algebraMap F (P ⧸ I ^ 2) c := rfl
        have hsC : s (MvPolynomial.C c) = algebraMap F (P ⧸ I ^ 2) c := by
          change s0 (π (algebraMap F P c)) = algebraMap F (P ⧸ I ^ 2) c
          rw [AlgHom.commutes π, AlgHom.commutes s0]
        simp [δ, hC, hsC]
    | add p q hp hq =>
        have hδ_add : δ (p + q) = δ p + δ q := by simp only [δ, map_add]; ring
        rw [hδ_add, hp, hq]
        simp only [map_add, add_mul, Finset.sum_add_distrib]
    | mul_X p j hp =>
        rw [hδ_leibniz, hp, Finset.mul_sum]
        simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
          Pi.single_apply, apply_ite s, map_one, map_zero]
        have hsplit : ∑ i : Fin n,
            (s (MvPolynomial.pderiv i p) * s (MvPolynomial.X j) +
              s p * (if j = i then (1 : P ⧸ I ^ 2) else 0)) * δ (MvPolynomial.X i) =
            (∑ i : Fin n, s p * (if j = i then (1 : P ⧸ I ^ 2) else 0) * δ (MvPolynomial.X i)) +
              ∑ i : Fin n, s (MvPolynomial.pderiv i p) *
                s (MvPolynomial.X j) * δ (MvPolynomial.X i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hsplit]
        congr 1
        · have hite : (∑ i : Fin n,
              s p * (if j = i then (1 : P ⧸ I ^ 2) else 0) * δ (MvPolynomial.X i)) =
              ∑ i : Fin n, (if j = i then s p * δ (MvPolynomial.X i) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
          rw [hite, Finset.sum_ite_eq Finset.univ j (fun i ↦ s p * δ (MvPolynomial.X i))]
          simp
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hf_delta : mk2 f = ∑ i : Fin n, s (MvPolynomial.pderiv i f) * δ (MvPolynomial.X i) := by
    have hs_f : s f = 0 := by simp [s, show π f = 0 from hfI]
    have hδf : δ f = mk2 f := by simp [δ, hs_f]
    rw [← hδf, hδ_sum f]
  have hs_pderiv_mem : ∀ i : Fin n, s (MvPolynomial.pderiv i f) ∈ Ideal.map mk2.toRingHom m0 := by
    intro i
    have hp_m0 : MvPolynomial.pderiv i f ∈ m0 := hpf i
    have hmk_mem : mk2 (MvPolynomial.pderiv i f) ∈ Ideal.map mk2.toRingHom m0 :=
      Ideal.mem_map_of_mem mk2.toRingHom hp_m0
    have hδ_m0 : δ (MvPolynomial.pderiv i f) ∈ Ideal.map mk2.toRingHom m0 :=
      Ideal.map_mono hIm0 (hδ_mem (MvPolynomial.pderiv i f))
    have hs_eq : s (MvPolynomial.pderiv i f) =
        mk2 (MvPolynomial.pderiv i f) - δ (MvPolynomial.pderiv i f) := by
      simp [δ]
    rw [hs_eq]
    exact Ideal.sub_mem _ hmk_mem hδ_m0
  have hmk_mem : mk2 f ∈ Ideal.map mk2.toRingHom (m0 * I) := by
    rw [hf_delta, Ideal.map_mul]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    exact Ideal.mul_mem_mul (hs_pderiv_mem i) (hδ_mem (MvPolynomial.X i))
  have hmk_surj : Function.Surjective mk2.toRingHom := Ideal.Quotient.mk_surjective
  rw [Ideal.mem_map_iff_of_surjective mk2.toRingHom hmk_surj] at hmk_mem
  rcases hmk_mem with ⟨y, hy_m0I, hy_eq⟩
  have hf_sub : f - y ∈ I ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact sub_eq_zero.mpr hy_eq.symm
  have hI2_le : I ^ 2 ≤ m0 * I := by
    rw [sq]
    exact Ideal.mul_mono_left hIm0
  simpa using (m0 * I).add_mem (hI2_le hf_sub) hy_m0I

/-- The subspace of vectors `v : Fin n → F` annihilated by the Jacobian at `0` of every
polynomial in an ideal `I ⊆ MvPolynomial (Fin n) F`. -/
@[expose]
def pderivAnnihilator {F : Type*} [Field F] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) F)) : Submodule F (Fin n → F) where
  carrier := {v : Fin n → F | ∀ f ∈ I, ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * v i = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun {u v} hu hv f hf ↦ by
    change ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * (u i + v i) = 0
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hu f hf, hv f hf, add_zero]
  smul_mem' := fun c {v} hv f hf ↦ by
    change ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * (c * v i) = 0
    calc ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * (c * v i)
        = c * ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * v i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 0 := by rw [hv f hf, mul_zero]

/-- Membership characterization for `pderivAnnihilator I`. -/
theorem mem_pderivAnnihilator_iff {F : Type*} [Field F] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) F)} {v : Fin n → F} :
    v ∈ pderivAnnihilator I ↔
      ∀ f ∈ I, ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * v i = 0 :=
  Iff.rfl

/-- Quotient isomorphism `(P ⧸ ker π) ≃ₐ[F] H` for a surjective `F`-algebra homomorphism `π`. -/
noncomputable def quotIsoAlgebraOfSurj {F : Type u} [Field F]
    {P H : Type u} [CommRing P] [CommRing H] [Algebra F P] [Algebra F H]
    (π : P →ₐ[F] H) (hsurj : Function.Surjective π) :
    (P ⧸ RingHom.ker (π : P →+* H)) ≃ₐ[F] H :=
  let I := RingHom.ker (π : P →+* H)
  let f : (P ⧸ I) →ₐ[F] H := Ideal.Quotient.liftₐ I π fun _ hx ↦ hx
  AlgEquiv.ofBijective f
    ⟨fun x y hxy ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H x =>
          induction y using Submodule.Quotient.induction_on with
          | H y =>
              apply Ideal.Quotient.eq.mpr
              change π (x - y) = 0
              rw [map_sub]
              exact sub_eq_zero.mpr hxy,
     fun y ↦ by obtain ⟨p, rfl⟩ := hsurj y; exact ⟨Ideal.Quotient.mk I p, rfl⟩⟩

/-- Evaluation formula for `quotIsoAlgebraOfSurj` on a quotient class. -/
@[simp]
theorem quotIsoAlgebraOfSurj_mk {F : Type u} [Field F]
    {P H : Type u} [CommRing P] [CommRing H] [Algebra F P] [Algebra F H]
    (π : P →ₐ[F] H) (hsurj : Function.Surjective π) (p : P) :
    quotIsoAlgebraOfSurj π hsurj (Ideal.Quotient.mk (RingHom.ker (π : P →+* H)) p) = π p := by
  rfl

private noncomputable def annihilatorToDerivation {F : Type u} [Field F]
    {H : Type u} [CommRing H] [HopfAlgebra F H]
    {n : ℕ} (a : Fin n → H)
    (ha_counit : ∀ i, Bialgebra.counitAlgHom F H (a i) = 0)
    (ha_gen : Algebra.adjoin F (Set.range a) = ⊤)
    (v : pderivAnnihilator (RingHom.ker (MvPolynomial.aeval (R := F) a).toRingHom)) :
    Derivation F H (Bialgebra.CounitAlgebra F H F) := by
  let P := MvPolynomial (Fin n) F
  let π : P →ₐ[F] H := MvPolynomial.aeval (R := F) a
  let I : Ideal P := RingHom.ker π.toRingHom
  let Isub : Submodule F P := I.restrictScalars F
  let hsurj := aeval_surjective_of_adjoin_eq_top ha_gen
  let ePI : (P ⧸ I) ≃ₐ[F] H := quotIsoAlgebraOfSurj π hsurj
  have hePI_symm_mk : ∀ p : P, ePI.symm (π p) = Submodule.Quotient.mk (p := Isub) p := fun p ↦ by
    apply ePI.injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  let e := Bialgebra.CounitAlgebra.algEquivSelf F H F
  let D0 : P →ₗ[F] F :=
    { toFun := fun p ↦ ∑ i : Fin n, (MvPolynomial.pderiv i p).eval 0 * v.1 i
      map_add' := fun p q ↦ by simp only [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [MvPolynomial.smul_eq_C_mul]
        simp only [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  have hIsub : Isub ≤ LinearMap.ker D0 := fun f hf ↦ LinearMap.mem_ker.mpr (v.2 f hf)
  let Dq : (P ⧸ Isub) →ₗ[F] F := Isub.liftQ D0 hIsub
  let Dlin : H →ₗ[F] Bialgebra.CounitAlgebra F H F :=
    e.symm.toLinearMap.comp (Dq.comp ePI.symm.toLinearMap)
  refine
    { toLinearMap := Dlin
      map_one_eq_zero' := by
        have h1 : ePI.symm 1 = Submodule.Quotient.mk (p := Isub) 1 := by
          rw [← map_one π]; exact hePI_symm_mk 1
        change e.symm (Isub.liftQ D0 hIsub (ePI.symm 1)) = 0
        rw [h1, Submodule.liftQ_apply]
        simp [D0]
      leibniz' := fun x y ↦ by
        obtain ⟨p, rfl⟩ := hsurj x
        obtain ⟨q, rfl⟩ := hsurj y
        have hp : ePI.symm (π p) = Submodule.Quotient.mk (p := Isub) p := hePI_symm_mk p
        have hq : ePI.symm (π q) = Submodule.Quotient.mk (p := Isub) q := hePI_symm_mk q
        have hpq : ePI.symm (π p * π q) = Submodule.Quotient.mk (p := Isub) (p * q) := by
          rw [← map_mul]; exact hePI_symm_mk (p * q)
        apply e.injective
        change e (e.symm (Dq (ePI.symm (π p * π q)))) =
          e (π p • e.symm (Dq (ePI.symm (π q))) + π q • e.symm (Dq (ePI.symm (π p))))
        rw [hp, hq, hpq, map_add, algEquivSelf_smul, algEquivSelf_smul]
        change e (e.symm (Isub.liftQ D0 hIsub (Submodule.Quotient.mk (p * q)))) =
          Bialgebra.counitAlgHom F H (π p) *
              e (e.symm (Isub.liftQ D0 hIsub (Submodule.Quotient.mk q))) +
            Bialgebra.counitAlgHom F H (π q) *
              e (e.symm (Isub.liftQ D0 hIsub (Submodule.Quotient.mk p)))
        rw [Submodule.liftQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
          counit_aeval_eq_eval_zero a ha_counit p, counit_aeval_eq_eval_zero a ha_counit q]
        change ∑ i : Fin n, (MvPolynomial.pderiv i (p * q)).eval 0 * v.1 i =
          p.eval 0 * ∑ i : Fin n, (MvPolynomial.pderiv i q).eval 0 * v.1 i +
          q.eval 0 * ∑ i : Fin n, (MvPolynomial.pderiv i p).eval 0 * v.1 i
        simp only [MvPolynomial.pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
        rw [Finset.mul_sum, Finset.mul_sum]
        rw [add_comm]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring }

private lemma annihilatorToDerivation_apply {F : Type u} [Field F]
    {H : Type u} [CommRing H] [HopfAlgebra F H]
    {n : ℕ} (a : Fin n → H)
    (ha_counit : ∀ i, Bialgebra.counitAlgHom F H (a i) = 0)
    (ha_gen : Algebra.adjoin F (Set.range a) = ⊤)
    (v : pderivAnnihilator (RingHom.ker (MvPolynomial.aeval (R := F) a).toRingHom))
    (p : MvPolynomial (Fin n) F) :
    (Bialgebra.CounitAlgebra.algEquivSelf F H F)
        (annihilatorToDerivation a ha_counit ha_gen v (MvPolynomial.aeval (R := F) a p)) =
      ∑ i : Fin n, (MvPolynomial.pderiv i p).eval 0 * v.1 i := by
  let P := MvPolynomial (Fin n) F
  let π : P →ₐ[F] H := MvPolynomial.aeval (R := F) a
  let I : Ideal P := RingHom.ker π.toRingHom
  let Isub : Submodule F P := I.restrictScalars F
  let hsurj := aeval_surjective_of_adjoin_eq_top ha_gen
  let ePI : (P ⧸ I) ≃ₐ[F] H := quotIsoAlgebraOfSurj π hsurj
  have hePI_symm_mk : ∀ q : P, ePI.symm (π q) = Submodule.Quotient.mk (p := Isub) q := fun q ↦ by
    apply ePI.injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  let D0 : P →ₗ[F] F :=
    { toFun := fun q ↦ ∑ i : Fin n, (MvPolynomial.pderiv i q).eval 0 * v.1 i
      map_add' := fun p q ↦ by simp only [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [MvPolynomial.smul_eq_C_mul]
        simp only [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  have hIsub : Isub ≤ LinearMap.ker D0 := fun f hf ↦ LinearMap.mem_ker.mpr (v.2 f hf)
  change (Bialgebra.CounitAlgebra.algEquivSelf F H F)
      ((Bialgebra.CounitAlgebra.algEquivSelf F H F).symm
        (Isub.liftQ D0 hIsub (ePI.symm (π p)))) = D0 p
  rw [hePI_symm_mk p, Submodule.liftQ_apply, AlgEquiv.apply_symm_apply]

/-- Linear equivalence between counit derivations `Derivation F H (CounitAlgebra F H F)` and the
Jacobian annihilator `pderivAnnihilator (ker (MvPolynomial.aeval a))` at `0`. -/
noncomputable def derivationEquivAnnihilator {F : Type u} [Field F]
    {H : Type u} [CommRing H] [HopfAlgebra F H]
    {n : ℕ} (a : Fin n → H)
    (ha_counit : ∀ i, Bialgebra.counitAlgHom F H (a i) = 0)
    (ha_gen : Algebra.adjoin F (Set.range a) = ⊤) :
    Derivation F H (Bialgebra.CounitAlgebra F H F) ≃ₗ[F]
      pderivAnnihilator (RingHom.ker (MvPolynomial.aeval (R := F) a).toRingHom) := by
  let P := MvPolynomial (Fin n) F
  let π : P →ₐ[F] H := MvPolynomial.aeval (R := F) a
  let I : Ideal P := RingHom.ker π.toRingHom
  let e := Bialgebra.CounitAlgebra.algEquivSelf F H F
  have hsurj : Function.Surjective π := aeval_surjective_of_adjoin_eq_top ha_gen
  have htoFun_mem : ∀ D : Derivation F H (Bialgebra.CounitAlgebra F H F),
      (fun i : Fin n ↦ e (D (a i))) ∈ pderivAnnihilator I := by
    intro D f hf
    have hπf : π f = 0 := hf
    have hD0 : e (D (π f)) = 0 := by rw [hπf, map_zero, map_zero]
    rw [derivation_aeval_eq_sum a ha_counit D f] at hD0
    exact hD0
  refine
    { toFun := fun D ↦ ⟨fun i ↦ e (D (a i)), htoFun_mem D⟩
      map_add' := fun D₁ D₂ ↦ Subtype.ext <| funext fun i ↦ by
        change e ((D₁ + D₂) (a i)) = e (D₁ (a i)) + e (D₂ (a i))
        rw [add_apply, map_add]
      map_smul' := fun c D ↦ Subtype.ext <| funext fun i ↦ by
        change e ((c • D) (a i)) = c * e (D (a i))
        rw [smul_apply, map_smul, smul_eq_mul]
      invFun := annihilatorToDerivation a ha_counit ha_gen
      left_inv := fun D ↦ by
        ext x
        obtain ⟨p, rfl⟩ := hsurj x
        apply e.injective
        change e (annihilatorToDerivation a ha_counit ha_gen ⟨fun i ↦ e (D (a i)), _⟩ (π p)) =
          e (D (π p))
        rw [annihilatorToDerivation_apply]
        exact (derivation_aeval_eq_sum a ha_counit D p).symm
      right_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
        change e (annihilatorToDerivation a ha_counit ha_gen v (a i)) = v.1 i
        have ha_eq : a i = π (MvPolynomial.X i) := (MvPolynomial.aeval_X a i).symm
        rw [ha_eq, annihilatorToDerivation_apply]
        simp only [MvPolynomial.pderiv_X, Pi.single_apply,
          apply_ite (MvPolynomial.eval (0 : Fin n → F)), map_one, map_zero, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] }

/-- Explicit evaluation formula for the inverse of `derivationEquivAnnihilator` on `π p`. -/
theorem derivationEquivAnnihilator_symm_apply {F : Type u} [Field F]
    {H : Type u} [CommRing H] [HopfAlgebra F H]
    {n : ℕ} (a : Fin n → H)
    (ha_counit : ∀ i, Bialgebra.counitAlgHom F H (a i) = 0)
    (ha_gen : Algebra.adjoin F (Set.range a) = ⊤)
    (v : pderivAnnihilator (RingHom.ker (MvPolynomial.aeval (R := F) a).toRingHom))
    (p : MvPolynomial (Fin n) F) :
    (Bialgebra.CounitAlgebra.algEquivSelf F H F)
        ((derivationEquivAnnihilator a ha_counit ha_gen).symm v (MvPolynomial.aeval a p)) =
      ∑ i : Fin n, (MvPolynomial.pderiv i p).eval 0 * v.1 i :=
  annihilatorToDerivation_apply a ha_counit ha_gen v p

private noncomputable def dotProductDualEquiv (F : Type*) [Field F] (n : ℕ) :
    (Fin n → F) ≃ₗ[F] Module.Dual F (Fin n → F) where
  toFun v :=
    { toFun := fun w ↦ ∑ i : Fin n, v i * w i
      map_add' := fun w₁ w₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  map_add' v₁ v₂ := LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' c v := LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  invFun φ i := φ (Pi.single i 1)
  left_inv v := funext fun i ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simpa only [Finset.mem_univ, ↓reduceIte] using Finset.sum_ite_eq' Finset.univ i v
  right_inv φ := LinearMap.ext fun w ↦ by
    have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Complete-intersection presentation of a smooth finite-type affine algebraic group `G` over `F`
in a principal open neighborhood `{h ≠ 0}` around the identity (`h(0) ≠ 0`). -/
theorem exists_smooth_complete_intersection_equations {F : Type u} [Field F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) (hG : Algebra.Smooth F G.obj) :
    let d := Module.finrank F (Module.Dual F (Bialgebra.CotangentSpace F G.obj))
    ∃ (n r : ℕ) (a : Fin n → G.obj) (g : Fin r → MvPolynomial (Fin n) F)
      (σ : Fin d ↪ Fin n) (h : MvPolynomial (Fin n) F)
      (L : (Fin n → F) ≃ₗ[F] (Fin d → F) × (Fin r → F)),
      d + r = n ∧
      (∀ i, Bialgebra.counitAlgHom F G.obj (a i) = 0) ∧
      Algebra.adjoin F (Set.range a) = ⊤ ∧
      (∀ k, MvPolynomial.aeval (R := F) a (g k) = 0) ∧
      h.eval 0 ≠ 0 ∧
      (∀ f : MvPolynomial (Fin n) F, MvPolynomial.aeval (R := F) a f = 0 →
        h * f ∈ Ideal.span (Set.range g)) ∧
      (∀ v : Fin n → F,
        L v = (fun j ↦ v (σ j),
          fun k ↦ ∑ i : Fin n, (MvPolynomial.pderiv i (g k)).eval 0 * v i)) := by
  intro d
  obtain ⟨n, a, ha_counit, ha_gen⟩ := exists_augmentation_generators G
  let P := MvPolynomial (Fin n) F
  let π : P →ₐ[F] G.obj := MvPolynomial.aeval (R := F) a
  let I : Ideal P := RingHom.ker π.toRingHom
  let m0 : Ideal P := RingHom.ker (MvPolynomial.eval (0 : Fin n → F))
  let M0 : I.restrictScalars F →ₗ[F] (Fin n → F) :=
    { toFun := fun f i ↦ (MvPolynomial.pderiv i f.1).eval 0
      map_add' := fun f₁ f₂ ↦ funext fun i ↦ by simp
      map_smul' := fun c f ↦ funext fun i ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [MvPolynomial.smul_eq_C_mul]
        simp }
  let W : Submodule F (Fin n → F) := LinearMap.range M0
  let res : Module.Dual F (Fin n → F) →ₗ[F] Module.Dual F W := W.subtype.dualMap
  have hres_surj : Function.Surjective res :=
    (LinearMap.dualMap_surjective_iff).mpr Subtype.val_injective
  have hres_range : LinearMap.range res = ⊤ := LinearMap.range_eq_top.mpr hres_surj
  let dEquiv := dotProductDualEquiv F n
  have hker_equiv : pderivAnnihilator I ≃ₗ[F] LinearMap.ker res :=
    { toFun := fun v ↦ ⟨dEquiv v.1, by
        rw [LinearMap.mem_ker]
        ext ⟨w, hwW⟩
        obtain ⟨f, rfl⟩ := hwW
        change ∑ i : Fin n, v.1 i * (MvPolynomial.pderiv i f.1).eval 0 = 0
        have hsum := v.2 f.1 f.2
        rw [← hsum]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
      map_add' := fun u v ↦ Subtype.ext (map_add dEquiv u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul dEquiv c v.1)
      invFun := fun φ ↦ ⟨dEquiv.symm φ.1, fun f hf ↦ by
        have hφ0 := LinearMap.congr_fun (LinearMap.mem_ker.mp φ.2)
          ⟨fun i ↦ (MvPolynomial.pderiv i f).eval 0, ⟨⟨f, hf⟩, rfl⟩⟩
        change φ.1 (fun i ↦ (MvPolynomial.pderiv i f).eval 0) = 0 at hφ0
        have hdot := LinearMap.congr_fun (dEquiv.apply_symm_apply φ.1)
          (fun i ↦ (MvPolynomial.pderiv i f).eval 0)
        change ∑ i : Fin n, dEquiv.symm φ.1 i * (MvPolynomial.pderiv i f).eval 0 =
          φ.1 (fun i ↦ (MvPolynomial.pderiv i f).eval 0) at hdot
        rw [hφ0] at hdot
        calc ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * dEquiv.symm φ.1 i
            = ∑ i : Fin n, dEquiv.symm φ.1 i * (MvPolynomial.pderiv i f).eval 0 :=
                Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          _ = 0 := hdot⟩
      left_inv := fun v ↦ Subtype.ext (dEquiv.symm_apply_apply v.1)
      right_inv := fun φ ↦ Subtype.ext (dEquiv.apply_symm_apply φ.1) }
  have hfin_rank : Module.finrank F W + Module.finrank F (pderivAnnihilator I) = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker res
    rw [hres_range, finrank_top, Subspace.dual_finrank_eq, ← hker_equiv.finrank_eq,
      Subspace.dual_finrank_eq, Module.finrank_fin_fun] at h1
    exact h1
  have hd_eq : d = Module.finrank F (pderivAnnihilator I) :=
    ((Derivation.cotangentLinearEquiv (R := F) (A := G.obj) (B := F)).trans
      (derivationEquivAnnihilator a ha_counit ha_gen)).finrank_eq
  let r := Module.finrank F W
  have hdr : d + r = n := by omega
  let bW : Module.Basis (Fin r) F W := Module.finBasis F W
  have hg_ex : ∀ k : Fin r, ∃ f : P, ∃ hfI : f ∈ I, M0 ⟨f, hfI⟩ = (bW k : Fin n → F) := by
    intro k
    obtain ⟨⟨f, hfI⟩, hfk⟩ := (bW k).2
    exact ⟨f, hfI, hfk⟩
  choose g hgI hgM using hg_ex
  let V := Module.Dual F (Fin n → F)
  let α : Fin r → V := fun k ↦ dEquiv (bW k : Fin n → F)
  let U : Submodule F V := Submodule.span F (Set.range α)
  have hU_eq : U = Submodule.map dEquiv.toLinearMap W := by
    have hW_span : Submodule.span F (Set.range fun k : Fin r ↦ (bW k : Fin n → F)) = W := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        exact (bW k).2
      · intro w hw
        have hrepr := bW.sum_repr ⟨w, hw⟩
        have hcoe : w = ∑ k : Fin r, bW.repr ⟨w, hw⟩ k • (bW k : Fin n → F) := by
          have := congrArg (fun x : W ↦ (x : Fin n → F)) hrepr.symm
          simpa only [Submodule.coe_sum, SetLike.val_smul] using this
        rw [hcoe]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [← hW_span, Submodule.map_span, ← Set.range_comp]
    rfl
  have hfin_U : Module.finrank F U = r := by
    rw [hU_eq]
    exact (Submodule.equivMapOfInjective dEquiv.toLinearMap dEquiv.injective W).symm.finrank_eq
  have hfin_VU : Module.finrank F (V ⧸ U) = d := by
    have hq := Submodule.finrank_quotient_add_finrank U
    rw [hfin_U, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hq
    omega
  let β : Fin n → V := fun i ↦ LinearMap.proj i
  have hβ_span : Submodule.span F (Set.range β) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    have hφ : φ = ∑ i : Fin n, φ (Pi.single i 1) • β i := by
      refine LinearMap.ext fun w ↦ ?_
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : F) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hL : φ w = ∑ i : Fin n, w i * φ (Pi.single i 1) := by
        conv_lhs => rw [hw]
        simp [smul_eq_mul]
      have hR : (∑ i : Fin n, φ (Pi.single i 1) • β i) w =
          ∑ i : Fin n, φ (Pi.single i 1) * w i := by
        rw [LinearMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.smul_apply, smul_eq_mul]
        rfl
      rw [hL, hR]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hφ]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hqβ_span : Submodule.span F (Set.range (U.mkQ ∘ β)) = ⊤ := by
    have : Set.range (U.mkQ ∘ β) = U.mkQ '' Set.range β := Set.range_comp _ _
    rw [this, ← Submodule.map_span, hβ_span, Submodule.map_top, LinearMap.range_eq_top]
    exact Submodule.mkQ_surjective U
  let s_quot : Set (V ⧸ U) :=
    (linearIndepOn_empty F id).extend (Set.empty_subset (Set.range (U.mkQ ∘ β)))
  have hs_lin : LinearIndepOn F id s_quot :=
    (linearIndepOn_empty F id).linearIndepOn_extend (Set.empty_subset (Set.range (U.mkQ ∘ β)))
  have hs_span : Submodule.span F s_quot = ⊤ := by
    rw [(linearIndepOn_empty F id).span_extend_eq_span (Set.empty_subset (Set.range (U.mkQ ∘ β)))]
    exact hqβ_span
  have hs_sub : s_quot ⊆ Set.range (U.mkQ ∘ β) :=
    (linearIndepOn_empty F id).extend_subset (Set.empty_subset (Set.range (U.mkQ ∘ β)))
  have hs_fin : Finite s_quot := (Set.finite_range (U.mkQ ∘ β)).subset hs_sub
  let b_quot := Module.Basis.mk hs_lin.linearIndependent (by simpa [Set.range_id] using hs_span.ge)
  have hcard : Nat.card s_quot = d := by
    rw [← Module.finrank_eq_nat_card_basis b_quot, hfin_VU]
  let equiv_s : Fin d ≃ s_quot := (Finite.equivFinOfCardEq hcard).symm
  have hmem_range : ∀ j : Fin d, ∃ i : Fin n, U.mkQ (β i) = (equiv_s j : V ⧸ U) := fun j ↦
    hs_sub (equiv_s j).2
  choose σ hσ using hmem_range
  have hσ_inj : Function.Injective σ := by
    intro j₁ j₂ hj
    apply equiv_s.injective
    apply Subtype.ext
    rw [← hσ j₁, ← hσ j₂, hj]
  let σ_emb : Fin d ↪ Fin n := ⟨σ, hσ_inj⟩
  have hqσ_lin : LinearIndependent F (fun j : Fin d ↦ U.mkQ (β (σ_emb j))) := by
    have hb_eq : ∀ q : s_quot, b_quot q = (q : V ⧸ U) := fun q ↦
      Module.Basis.mk_apply hs_lin.linearIndependent (by simpa [Set.range_id] using hs_span.ge) q
    have h1 : (fun j : Fin d ↦ U.mkQ (β (σ_emb j))) = fun j ↦ b_quot (equiv_s j) :=
      funext fun j ↦ (hσ j).trans (hb_eq _).symm
    rw [h1]
    exact b_quot.linearIndependent.comp equiv_s equiv_s.injective
  have hα_lin : LinearIndependent F α := by
    have hW_lin : LinearIndependent F (fun k : Fin r ↦ (bW k : Fin n → F)) :=
      bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    exact hW_lin.map' dEquiv.toLinearMap dEquiv.ker
  let γ : Fin d ⊕ Fin r → V := Sum.elim (fun j ↦ β (σ_emb j)) α
  have hγ_lin : LinearIndependent F γ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_quot : ∑ j : Fin d, c (Sum.inl j) • U.mkQ (β (σ_emb j)) = 0 := by
      have hmap := congrArg U.mkQ hc
      rw [map_zero, map_sum, Fintype.sum_sum_type] at hmap
      have hα0 : ∑ k : Fin r, U.mkQ (c (Sum.inr k) • α k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr
            (Submodule.subset_span ⟨k, rfl⟩), smul_zero]
      change ∑ j : Fin d, U.mkQ (c (Sum.inl j) • β (σ_emb j)) +
          ∑ k : Fin r, U.mkQ (c (Sum.inr k) • α k) = 0 at hmap
      rw [hα0, add_zero] at hmap
      simpa [map_smul] using hmap
    have hc_inl : ∀ j : Fin d, c (Sum.inl j) = 0 :=
      (Fintype.linearIndependent_iff.mp hqσ_lin) (fun j ↦ c (Sum.inl j)) hc_quot
    have hc_inr_sum : ∑ k : Fin r, c (Sum.inr k) • α k = 0 := by
      rw [Fintype.sum_sum_type] at hc
      have h0 : ∑ j : Fin d, c (Sum.inl j) • β (σ_emb j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hc_inl j, zero_smul]
      simpa [γ, h0] using hc
    have hc_inr : ∀ k : Fin r, c (Sum.inr k) = 0 :=
      (Fintype.linearIndependent_iff.mp hα_lin) (fun k ↦ c (Sum.inr k)) hc_inr_sum
    intro x
    cases x with
    | inl j => exact hc_inl j
    | inr k => exact hc_inr k
  have hγ_card : Fintype.card (Fin d ⊕ Fin r) = Module.finrank F V := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdr, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun]
  let M_lin : (Fin n → F) →ₗ[F] (Fin d → F) × (Fin r → F) :=
    { toFun := fun v ↦ (fun j ↦ v (σ_emb j),
        fun k ↦ ∑ i : Fin n, (MvPolynomial.pderiv i (g k)).eval 0 * v i)
      map_add' := fun v₁ v₂ ↦ by
        ext <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext j
        · simp [smul_eq_mul]
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring }
  have hM_inj : Function.Injective M_lin := by
    by_cases hn0 : n = 0
    · intro u v _; ext i; exact Fin.elim0 (hn0 ▸ i)
    · have : Nonempty (Fin d ⊕ Fin r) := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · exact ⟨Sum.inr ⟨0, by omega⟩⟩
        · exact ⟨Sum.inl ⟨0, hdpos⟩⟩
      let bV : Module.Basis (Fin d ⊕ Fin r) F V :=
        basisOfLinearIndependentOfCardEqFinrank hγ_lin hγ_card
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv1 : ∀ j : Fin d, β (σ_emb j) v = 0 := fun j ↦
        congrArg (fun p : (Fin d → F) × (Fin r → F) ↦ p.1 j) hv
      have hv2 : ∀ k : Fin r, α k v = 0 := fun k ↦ by
        have hk := congrArg (fun p : (Fin d → F) × (Fin r → F) ↦ p.2 k) hv
        change ∑ i : Fin n, (MvPolynomial.pderiv i (g k)).eval 0 * v i = 0 at hk
        have hM0 : (bW k : Fin n → F) = fun i ↦ (MvPolynomial.pderiv i (g k)).eval 0 :=
          (hgM k).symm
        change ∑ i : Fin n, (bW k : Fin n → F) i * v i = 0
        simpa only [hM0] using hk
      have hφ_zero : ∀ φ : V, φ v = 0 := fun φ ↦ by
        have hrepr := bV.sum_repr φ
        rw [← hrepr, LinearMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [LinearMap.smul_apply, smul_eq_mul]
        cases x with
        | inl j => change bV.repr φ (Sum.inl j) * (bV (Sum.inl j)) v = 0; simp [bV, γ, hv1 j]
        | inr k => change bV.repr φ (Sum.inr k) * (bV (Sum.inr k)) v = 0; simp [bV, γ, hv2 k]
      ext i
      exact hφ_zero (LinearMap.proj i)
  have hfin_eq : Module.finrank F (Fin n → F) = Module.finrank F ((Fin d → F) × (Fin r → F)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun, hdr]
  have hM_bij : Function.Bijective M_lin :=
    ⟨hM_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hM_inj⟩
  let L : (Fin n → F) ≃ₗ[F] (Fin d → F) × (Fin r → F) := LinearEquiv.ofBijective M_lin hM_bij
  have hI_le_add : I ≤ Ideal.span (Set.range g) + m0 * I := by
    obtain ⟨_, hI_form⟩ := ideal_mem_mul_of_formallySmooth a ha_counit ha_gen
    intro f hf
    let w : W := ⟨M0 ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩⟩
    let c := bW.repr w
    let f' : P := f - ∑ k : Fin r, MvPolynomial.C (c k) * g k
    have hf'_I : f' ∈ I := by
      refine I.sub_mem hf (I.sum_mem fun k _ ↦ I.mul_mem_left _ (hgI k))
    have hf'_pderiv : ∀ i : Fin n, (MvPolynomial.pderiv i f').eval 0 = 0 := fun i ↦ by
      have hM_sub : M0 ⟨f', hf'_I⟩ i = M0 ⟨f, hf⟩ i - ∑ k : Fin r, c k * M0 ⟨g k, hgI k⟩ i := by
        simp [f', M0, c, map_sub, map_sum]
      have hbw : (w : Fin n → F) i = ∑ k : Fin r, c k * (bW k : Fin n → F) i := by
        have hrepr := bW.sum_repr w
        have hcoe := congrArg (fun x : W ↦ (x : Fin n → F) i) hrepr.symm
        change (w : Fin n → F) i = (∑ k : Fin r, c k • bW k : W).1 i at hcoe
        simpa [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul] using hcoe
      have hMg : ∀ k : Fin r, M0 ⟨g k, hgI k⟩ i = (bW k : Fin n → F) i := fun k ↦
        congrFun (hgM k) i
      change M0 ⟨f', hf'_I⟩ i = 0
      rw [hM_sub]
      simp_rw [hMg]
      change (w : Fin n → F) i - ∑ k : Fin r, c k * (bW k : Fin n → F) i = 0
      rw [hbw, sub_self]
    have hf'_mem : f' ∈ m0 * I := hI_form f' hf'_I hf'_pderiv
    have hsum_J : (∑ k : Fin r, MvPolynomial.C (c k) * g k) ∈ Ideal.span (Set.range g) :=
      Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
    have hf_eq : f = (∑ k : Fin r, MvPolynomial.C (c k) * g k) + f' := by
      dsimp only [f']
      ring
    rw [hf_eq]
    exact Submodule.add_mem_sup hsum_J hf'_mem
  let J : Ideal P := Ideal.span (Set.range g)
  have hm0_prime : m0.IsPrime := Ideal.Quotient.isDomain_iff_prime m0 |>.mp (by
    let q : (P ⧸ m0) →+* F := Ideal.Quotient.lift m0 (MvPolynomial.eval 0) fun _ hx ↦ hx
    have hq_inj : Function.Injective q := by
      intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | H x =>
          induction y using Submodule.Quotient.induction_on with
          | H y =>
              apply Ideal.Quotient.eq.mpr
              change MvPolynomial.eval 0 (x - y) = 0
              rw [map_sub]
              exact sub_eq_zero.mpr hxy
    exact hq_inj.isDomain q)
  let R_loc := Localization.AtPrime m0
  let f_loc := algebraMap P R_loc
  have hI_loc_le : Ideal.map f_loc I ≤ Ideal.map f_loc J := by
    let J_loc : Ideal R_loc := Ideal.map f_loc J
    let I_loc : Ideal R_loc := Ideal.map f_loc I
    let Jsub : Submodule R_loc R_loc := J_loc.restrictScalars R_loc
    let N : Submodule R_loc (R_loc ⧸ Jsub) := Submodule.map Jsub.mkQ (I_loc.restrictScalars R_loc)
    have hN_fg : N.FG := by
      have : IsNoetherianRing P := MvPolynomial.isNoetherianRing
      have : IsNoetherianRing R_loc :=
        IsLocalization.isNoetherianRing m0.primeCompl R_loc inferInstance
      exact IsNoetherian.noetherian N
    have hN_le : N ≤ IsLocalRing.maximalIdeal R_loc • N := by
      intro x hx
      rcases Submodule.mem_map.mp hx with ⟨y, hyI_loc, rfl⟩
      have hyI_loc' : y ∈ I_loc := hyI_loc
      have hmap_le : I_loc ≤ J_loc + Ideal.map f_loc m0 * I_loc := by
        calc I_loc = Ideal.map f_loc I := rfl
          _ ≤ Ideal.map f_loc (J + m0 * I) := Ideal.map_mono hI_le_add
          _ = J_loc + Ideal.map f_loc m0 * I_loc := by
              rw [Submodule.add_eq_sup, Ideal.map_sup, Ideal.map_mul]; rfl
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal m0 R_loc] at hmap_le
      have hy' := hmap_le hyI_loc'
      rcases Submodule.mem_sup.mp hy' with ⟨j, hj, z, hz, rfl⟩
      have hj0 : Jsub.mkQ j = 0 := (Submodule.Quotient.mk_eq_zero Jsub).mpr hj
      rw [map_add, hj0, zero_add]
      have hz_sub : z ∈ (IsLocalRing.maximalIdeal R_loc) • (I_loc.restrictScalars R_loc) := by
        simpa [Ideal.smul_eq_mul] using hz
      refine Submodule.smul_induction_on hz_sub
        (fun r hr m hm ↦ ?_) (fun u v hu hv ↦ ?_)
      · rw [map_smul]
        exact Submodule.smul_mem_smul hr (Submodule.mem_map_of_mem hm)
      · rw [map_add]
        exact Submodule.add_mem _ hu hv
    have hmax_le_jac : IsLocalRing.maximalIdeal R_loc ≤ Ring.jacobson R_loc := by
      rw [← Ideal.jacobson_bot]
      exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R_loc)
    have hN_bot : N = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R_loc) N hN_fg hN_le
        hmax_le_jac
    intro y hy
    have hy0 : Jsub.mkQ y ∈ N := Submodule.mem_map_of_mem hy
    rw [hN_bot, Submodule.mem_bot] at hy0
    change Submodule.Quotient.mk y = 0 at hy0
    rwa [Submodule.Quotient.mk_eq_zero] at hy0
  have hI_fg : I.FG := by
    have : IsNoetherianRing P := MvPolynomial.isNoetherianRing
    exact IsNoetherian.noetherian I
  obtain ⟨S, hS_gen⟩ := hI_fg
  have hS_sub : (S : Set P) ⊆ I := by
    rw [← hS_gen]
    exact Ideal.subset_span
  have hclear : ∀ p ∈ S, ∃ hp : P, hp ∉ m0 ∧ hp * p ∈ J := by
    intro p hpS
    have hp_loc : f_loc p ∈ Ideal.map f_loc J := hI_loc_le (Ideal.mem_map_of_mem f_loc (hS_sub hpS))
    rw [IsLocalization.mem_map_algebraMap_iff m0.primeCompl R_loc] at hp_loc
    rcases hp_loc with ⟨⟨⟨y, hyJ⟩, ⟨s, hs_mem⟩⟩, h_eq⟩
    change f_loc p * f_loc s = f_loc y at h_eq
    rw [← map_mul] at h_eq
    obtain ⟨⟨t, ht_mem⟩, ht_eq⟩ := (IsLocalization.eq_iff_exists m0.primeCompl R_loc).mp h_eq
    refine ⟨t * s, m0.primeCompl.mul_mem ht_mem hs_mem, ?_⟩
    have hmul : t * (p * s) = t * y := ht_eq
    have hts_eq : t * s * p = t * y := by linear_combination hmul
    rw [hts_eq]
    exact J.mul_mem_left t hyJ
  choose hs hhs_nmem hhs_mem using fun p : S ↦ hclear p.1 p.2
  let h : P := ∏ p ∈ S.attach, hs p
  have hh_nmem : h ∉ m0 := by
    change h ∈ (m0.primeCompl : Set P)
    exact Submonoid.prod_mem m0.primeCompl fun p _ ↦ hhs_nmem p
  have hh_eval : h.eval 0 ≠ 0 := fun hev ↦ hh_nmem hev
  have hh_mul : ∀ f : P, π f = 0 → h * f ∈ J := by
    intro f hf
    have hfI : f ∈ Submodule.span P (S : Set P) := by
      rw [Ideal.submodule_span_eq, hS_gen]
      exact hf
    rw [Submodule.mem_span_finset] at hfI
    rcases hfI with ⟨c, _, rfl⟩
    rw [Finset.mul_sum]
    refine J.sum_mem fun p hpS ↦ ?_
    have hprod_mem : h * p ∈ J := by
      have hp_dvd : hs ⟨p, hpS⟩ ∣ h := Finset.dvd_prod_of_mem _ (Finset.mem_attach S ⟨p, hpS⟩)
      rcases hp_dvd with ⟨q, hq⟩
      rw [hq, mul_assoc, mul_left_comm (hs ⟨p, hpS⟩) q p]
      exact J.mul_mem_left q (hhs_mem ⟨p, hpS⟩)
    rw [show h * (c p • p) = c p * (h * p) from by rw [smul_eq_mul]; ring]
    exact J.mul_mem_left (c p) hprod_mem
  exact ⟨n, r, a, g, σ_emb, h, L, hdr, ha_counit, ha_gen, hgI, hh_eval, hh_mul, fun _ ↦ rfl⟩

end SmoothCompleteIntersection

end PaperLib.RepresentationTheory.SemisimpleLocal
