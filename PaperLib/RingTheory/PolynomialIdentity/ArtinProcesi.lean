/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PolynomialIdentity.AltRazmyslovCramer
public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import PaperLib.Algebra.BrauerGroup.Azumaya.Characterization
import PaperLib.Algebra.PolynomialIdentity.Kaplansky
import PaperLib.LinearAlgebra.Projective.DualBasis
import PaperLib.RingTheory.PolynomialIdentity.PosnerOrder
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# The Artin–Procesi Theorem and the Azumaya Locus of a Prime PI-Ring

We formalize the characteristic-free Artin–Procesi characterization of Azumaya algebras of constant
rank `n ^ 2` and describe the Azumaya locus of a prime `PI`-ring via evaluations of multilinear
central polynomials, following Artin (1969), Razmyslov (1973), Rowen (1980, Chapter 1, §1.8),
Braun (1984, §3), and McConnell–Robson (2001, §13.7). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.PolynomialIdentity.azumayaLocus`: the Azumaya locus
  `{p ∈ PrimeSpectrum (Subring.center A) | IsAzumaya Z_p (Z_p ⊗[Z] A)}`.

## Main results

* `moduleFinite_and_projective_baseChange_of_altRazmyslovCenterIdeal_map_eq_top`,
  `moduleFinite_and_projective_of_altRazmyslovCenterIdeal_eq_top`: finite projective dual bases.
* `isAzumaya_baseChange_of_altRazmyslovCenterIdeal_map_eq_top`,
  `isAzumaya_of_altRazmyslovCenterIdeal_eq_top`,
  `altRazmyslovCenterIdeal_eq_top_iff_razmyslovCenterIdeal_eq_top`, `artinProcesi_tfae`.
* `nonempty_basis_localizationAway_of_altRazmyslovEval`,
  `isAzumaya_localizationAway_of_altRazmyslovEval`.
* `isAzumaya_localizationAway_of_mem_razmyslovCenterIdeal`,
  `mem_azumayaLocus_iff_not_le_razmyslovCenterIdeal`,
  `mem_azumayaLocus_iff_not_le_altRazmyslovCenterIdeal`, `azumayaLocus_eq_compl_zeroLocus`,
  `isOpen_azumayaLocus`, `azumayaLocus_nonempty`.

## References

* M. Artin, *On Azumaya algebras and finite dimensional representations of rings*, J. Algebra 11
  (1969), 532–563. DOI: `10.1016/0021-8693(69)90091-x`.
* Yu. P. Razmyslov, *On a problem of Kaplansky*, Math. USSR-Izv. 7 (1973), 479–496. DOI:
  `10.1070/im1973v007n03abeh001952`.
* L. H. Rowen, *Polynomial Identities in Ring Theory*, Pure and Applied Mathematics, vol. 84,
  Academic Press, New York, 1980, Ch. 1, §1.8. DOI: `10.1016/s0079-8169(08)x6032-5`.
* A. Braun, *The nilpotency of the radical in a finitely generated PI ring*, J. Algebra 89 (1984),
  375–396, §3. DOI: `10.1016/0021-8693(84)90224-2`.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics, vol. 30, Amer. Math. Soc., Providence, RI, 2001, §13.7. DOI: `10.1090/gsm/030`.
-/

public section

open scoped TensorProduct

namespace PaperLib.RingTheory.PolynomialIdentity

universe u v

/-! ### 1. Finite Projectivity and Faithfulness via Cramer's Identity -/

section FiniteProjective

private lemma faithfulSMul_baseChange_of_flat {A : Type u} [Ring A] (S : Type v) [CommRing S]
    [Algebra (Subring.center A) S] [Module.Flat (Subring.center A) S] :
    FaithfulSMul S (S ⊗[Subring.center A] A) := by
  let Z := Subring.center A
  have hinj_lTensor : Function.Injective (LinearMap.lTensor S (Algebra.linearMap Z A)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (Algebra.linearMap Z A) Subtype.coe_injective
  let f : S →ₗ[Z] S ⊗[Z] A := (LinearMap.lTensor S (Algebra.linearMap Z A)).comp
    ((TensorProduct.rid Z S).symm.toLinearMap.restrictScalars Z)
  refine ⟨fun {s₁ s₂} hs ↦ hinj_lTensor.comp (TensorProduct.rid Z S).symm.injective ?_⟩
  simpa [f, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
    hs (1 : S ⊗[Z] A)

private noncomputable def altRazmyslovSlotLinearMap {A : Type*} [Ring A] {n : ℕ}
    (hA : SatisfiesMatrixMultilinearIdentities A n)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A)
    (i : Fin (n ^ 2)) : A →ₗ[Subring.center A] Subring.center A where
  toFun a := ⟨altRazmyslovEval n (Function.update x i a) y w,
    altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ y w⟩
  map_add' a b := Subtype.ext (altRazmyslovEval_update_add x i a b y w)
  map_smul' z a := Subtype.ext (altRazmyslovEval_update_center_mul x i z.2 a y w)

private lemma exists_altRazmyslovCenter_decomp_one {A : Type u} [Ring A] {n : ℕ}
    (hA : SatisfiesMatrixMultilinearIdentities A n)
    (S : Type v) [CommRing S] [Algebra (Subring.center A) S]
    (hmap : Ideal.map (algebraMap (Subring.center A) S) (altRazmyslovCenterIdeal A n) = ⊤) :
    ∃ (k : ℕ) (s : Fin k → S) (x : Fin k → Fin (n ^ 2) → A) (y : Fin k → Fin (n ^ 2 - 1) → A)
      (w : Fin k → AltRazmyslovRestVar n → A),
      ∑ r : Fin k, s r * algebraMap (Subring.center A) S ⟨altRazmyslovEval n (x r) (y r) (w r),
        altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ _ _⟩ = 1 := by
  classical
  let Z := Subring.center A
  have h1 : (1 : S) ∈ Ideal.span (algebraMap Z S '' {z : Z | ∃ (x : Fin (n ^ 2) → A)
      (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A),
      altRazmyslovEval n x y w = z.1}) := by
    rw [← Ideal.map_span, ← altRazmyslovCenterIdeal_def, hmap]; exact Submodule.mem_top
  rw [Ideal.span, Submodule.mem_span_set] at h1; obtain ⟨c, hc_supp, hc_sum⟩ := h1
  let e : Fin (Fintype.card c.support) ≃ c.support := (Fintype.equivFin c.support).symm
  have hmem : ∀ r : Fin (Fintype.card c.support), ∃ (x : Fin (n ^ 2) → A)
      (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A),
      algebraMap Z S ⟨altRazmyslovEval n x y w,
        altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ _ _⟩ =
        (e r : S) := fun r ↦ by
    obtain ⟨z, ⟨x, y, w, hz⟩, hze⟩ := hc_supp (e r).2
    exact ⟨x, y, w, by
      rw [show (⟨altRazmyslovEval n x y w,
        altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ _ _⟩ : Z) = z
        from Subtype.ext hz, hze]⟩
  choose x y w hxyw using hmem; refine ⟨Fintype.card c.support, fun r ↦ c (e r), x, y, w, ?_⟩
  rw [← hc_sum, Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact Fintype.sum_equiv e (fun r ↦ c (e r) * algebraMap Z S ⟨altRazmyslovEval n (x r) (y r) (w r),
    altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ _ _⟩)
    (fun u ↦ c u • (u : S)) (fun r ↦ by rw [hxyw r, smul_eq_mul])

private lemma baseChangeDual_smul_tmul {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring A] [Algebra R A] (ψ : A →ₗ[R] R) (t s : S) (a b : A) :
    (Module.Dual.baseChange S ψ (t ⊗ₜ[R] a)) • (s • ((1 : S) ⊗ₜ[R] b)) =
      (t * s) • ((1 : S) ⊗ₜ[R] (algebraMap R A (ψ a) * b)) := by
  have h1 : Module.Dual.baseChange S ψ (t ⊗ₜ[R] a) = t * algebraMap R S (ψ a) := by
    simp [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_comm]
  rw [h1, smul_smul, mul_assoc, mul_comm (algebraMap R S (ψ a)) s, ← mul_assoc, mul_smul,
    IsScalarTower.algebraMap_smul S, ← TensorProduct.tmul_smul]
  congr 2; exact Algebra.smul_def (ψ a) b

/-- When `Ideal.map (algebraMap (Subring.center A) S) (altRazmyslovCenterIdeal A n) = ⊤` for a
commutative `Subring.center A`-algebra `S` (`1 ≤ n`, `SatisfiesMatrixMultilinearIdentities A n`),
Cramer's identity produces a finite `S`-dual basis for `S ⊗[Subring.center A] A`, proving it is
finitely generated and projective over `S`. -/
theorem moduleFinite_and_projective_baseChange_of_altRazmyslovCenterIdeal_map_eq_top
    {A : Type u} [Ring A] {n : ℕ} (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n)
    (S : Type v) [CommRing S] [Algebra (Subring.center A) S]
    (hmap : Ideal.map (algebraMap (Subring.center A) S) (altRazmyslovCenterIdeal A n) = ⊤) :
    Module.Finite S (S ⊗[Subring.center A] A) ∧
      Module.Projective S (S ⊗[Subring.center A] A) := by
  classical
  let Z := Subring.center A; let B := S ⊗[Z] A; let i0 : Fin (n ^ 2) := ⟨0, pow_pos hn 2⟩
  obtain ⟨k, s, x, y, w, hsum1⟩ := exists_altRazmyslovCenter_decomp_one hA S hmap
  let vec : Fin k × Fin (n ^ 2) → B := fun p ↦
    if p.2 = i0 then s p.1 • ((1 : S) ⊗ₜ[Z] x p.1 p.2) else (1 : S) ⊗ₜ[Z] x p.1 p.2
  let coord : Fin k × Fin (n ^ 2) → B →ₗ[S] S := fun p ↦ if p.2 = i0 then
    Module.Dual.baseChange S (altRazmyslovSlotLinearMap hA (x p.1) (y p.1) (w p.1) p.2)
    else s p.1 • Module.Dual.baseChange S (altRazmyslovSlotLinearMap hA (x p.1) (y p.1) (w p.1) p.2)
  have hrecon : ∀ b : B, ∑ p : Fin k × Fin (n ^ 2), coord p b • vec p = b := fun b ↦ by
    induction b using TensorProduct.inductionOn with
    | tmul t a =>
      have hterm : ∀ r : Fin k, ∑ i : Fin (n ^ 2), coord (r, i) (t ⊗ₜ[Z] a) • vec (r, i) =
          (t * (s r * algebraMap Z S ⟨altRazmyslovEval n (x r) (y r) (w r),
            altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ _ _⟩)) •
            ((1 : S) ⊗ₜ[Z] a) := fun r ↦ by
        have hinner : ∀ i : Fin (n ^ 2), coord (r, i) (t ⊗ₜ[Z] a) • vec (r, i) =
            (t * s r) • ((1 : S) ⊗ₜ[Z]
              (altRazmyslovEval n (Function.update (x r) i a) (y r) (w r) * x r i)) := fun i ↦ by
          by_cases hi : i = i0
          · simp only [coord, vec, hi, ↓reduceIte]; exact baseChangeDual_smul_tmul _ t (s r) a _
          · simp only [coord, vec, hi, ↓reduceIte]
            calc (s r • Module.Dual.baseChange S
                  (altRazmyslovSlotLinearMap hA (x r) (y r) (w r) i)) (t ⊗ₜ[Z] a) •
                  ((1 : S) ⊗ₜ[Z] x r i)
                = (Module.Dual.baseChange S (altRazmyslovSlotLinearMap hA (x r) (y r) (w r) i)
                    (t ⊗ₜ[Z] a)) • (s r • ((1 : S) ⊗ₜ[Z] x r i)) := by
                  simp only [LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_comm]
              _ = (t * s r) • ((1 : S) ⊗ₜ[Z]
                    (altRazmyslovEval n (Function.update (x r) i a) (y r) (w r) * x r i)) :=
                  baseChangeDual_smul_tmul _ t (s r) a (x r i)
        simp_rw [hinner, ← Finset.smul_sum]; rw [← TensorProduct.tmul_sum,
          ← altRazmyslov_cramer_of_satisfiesMatrixMultilinearIdentities hn hA a (x r) (y r) (w r)]
        have ha_sm : (1 : S) ⊗ₜ[Z] (altRazmyslovEval n (x r) (y r) (w r) * a) =
            (⟨altRazmyslovEval n (x r) (y r) (w r),
              altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ _ _⟩ : Z) •
              ((1 : S) ⊗ₜ[Z] a) := by rw [← TensorProduct.tmul_smul]; rfl
        rw [ha_sm, ← IsScalarTower.algebraMap_smul S (R := Z), smul_smul, mul_assoc]
      rw [Fintype.sum_prod_type]; simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum]
      rw [hsum1, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add b₁ b₂ hb₁ hb₂ => simp_rw [map_add, add_smul, Finset.sum_add_distrib, hb₁, hb₂]
  let pdb : Module.ProjectiveDualBasis (Fin k × Fin (n ^ 2)) S B :=
    Module.ProjectiveDualBasis.ofFintype vec coord hrecon
  exact ⟨pdb.finite, pdb.projective⟩

/-- If `A` satisfies all multilinear integer identities of `M_n(ℤ)` (`n ≥ 1`) and
`altRazmyslovCenterIdeal A n = ⊤`, then `A` is a finitely generated projective module over
`Subring.center A`. -/
theorem moduleFinite_and_projective_of_altRazmyslovCenterIdeal_eq_top
    {A : Type u} [Ring A] {n : ℕ} (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n)
    (htop : altRazmyslovCenterIdeal A n = ⊤) :
    Module.Finite (Subring.center A) A ∧ Module.Projective (Subring.center A) A := by
  let Z := Subring.center A
  have hmap : Ideal.map (algebraMap Z Z) (altRazmyslovCenterIdeal A n) = ⊤ := by
    rw [Algebra.algebraMap_self, Ideal.map_id, htop]
  obtain ⟨_, _⟩ :=
    moduleFinite_and_projective_baseChange_of_altRazmyslovCenterIdeal_map_eq_top hn hA Z hmap
  let e : (Z ⊗[Z] A) ≃ₗ[Z] A := (Algebra.TensorProduct.lid Z A).toLinearEquiv
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

end FiniteProjective

/-! ### 2. Maximal-Fiber Dimension Squeeze and the Artin–Procesi Theorem -/

section ArtinProcesiMain

private lemma smul_top_ne_top_of_maximal_quotient_subsingleton {S B : Type*} [CommRing S] [Ring B]
    [Algebra S B] (𝔪 : Ideal S) (hsub : Subsingleton ((S ⧸ 𝔪) ⊗[S] B)) :
    𝔪 • (⊤ : Submodule S B) = ⊤ := by
  let M : Submodule S B := 𝔪 • ⊤
  let g : S →ₗ[S] B →ₗ[S] B ⧸ M := (LinearMap.compRight S M.mkQ).comp (LinearMap.lsmul S B)
  have hg : 𝔪 ≤ LinearMap.ker g := fun s hs ↦ LinearMap.ext fun b ↦ by
    simp only [g, LinearMap.coe_comp, Function.comp_apply, LinearMap.compRight_apply,
      LinearMap.lsmul_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero M).mpr (Submodule.smul_mem_smul hs Submodule.mem_top)
  refine le_antisymm Submodule.smul_le_right fun b _ ↦ ?_
  have h0 : ((1 : S ⧸ 𝔪) ⊗ₜ[S] b : (S ⧸ 𝔪) ⊗[S] B) = 0 := Subsingleton.elim _ _
  have h1 := congrArg (TensorProduct.lift (𝔪.liftQ g hg)) h0; rw [map_zero] at h1
  change 𝔪.liftQ g hg (Ideal.Quotient.mk 𝔪 1) b = 0 at h1
  change g 1 b = 0 at h1; simpa [g, M] using h1

private lemma nontrivial_maximal_fiber_of_finite_faithful {S B : Type*} [CommRing S] [Ring B]
    [Algebra S B] [Module.Finite S B] [FaithfulSMul S B] (𝔪 : Ideal S) [h𝔪 : 𝔪.IsMaximal] :
    Nontrivial ((S ⧸ 𝔪) ⊗[S] B) := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  have hle : (⊤ : Submodule S B) ≤ 𝔪 • (⊤ : Submodule S B) :=
    (smul_top_ne_top_of_maximal_quotient_subsingleton 𝔪 hsub).symm.le
  obtain ⟨s, hs𝔪, hs0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 ⊤ Module.Finite.fg_top hle
  have hs : s = 0 := eq_of_smul_eq_smul (α := B) fun b ↦ by rw [hs0 b Submodule.mem_top, zero_smul]
  exact h𝔪.ne_top (𝔪.eq_top_of_isUnit_mem (by simpa [hs] using 𝔪.neg_mem hs𝔪) isUnit_one)

private noncomputable def cancelBaseChangeAlgEquiv (R S K A : Type*) [CommRing R] [CommRing S]
    [CommRing K] [Ring A] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R A] : (K ⊗[S] (S ⊗[R] A)) ≃ₐ[K] (K ⊗[R] A) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K A) (fun k₁ k₂ x₁ x₂ ↦ by
      induction x₁ using TensorProduct.inductionOn with
      | tmul s₁ a₁ =>
        induction x₂ using TensorProduct.inductionOn with
        | tmul s₂ a₂ => simp [Algebra.TensorProduct.tmul_mul_tmul, smul_smul, mul_comm]
        | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.tmul_add, mul_add, map_add]; rw [hu₁, hu₂]
      | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.tmul_add, add_mul, map_add]; rw [hu₁, hu₂])
    (by
      change TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K A
        ((1 : K) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (1 : A))) = (1 : K) ⊗ₜ[R] (1 : A)
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul])

private noncomputable def twoSidedQuotientMkAlgHom (R B : Type*) [CommRing R] [Ring B]
    [Algebra R B] (M : TwoSidedIdeal B) : B →ₐ[R] B ⧸ M where
  toRingHom := TwoSidedIdeal.Quotient.mkRingHom M
  commutes' r := by
    change TwoSidedIdeal.Quotient.mkRingHom M (algebraMap R B r) = algebraMap R (B ⧸ M) r
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
    change TwoSidedIdeal.Quotient.mk M (algebraMap R B r) =
      Ideal.Quotient.mk M.asIdeal (algebraMap R B r)
    exact (TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk M (algebraMap R B r)).symm

private lemma twoSidedQuotientMkAlgHom_surjective (R B : Type*) [CommRing R] [Ring B]
    [Algebra R B] (M : TwoSidedIdeal B) : Function.Surjective (twoSidedQuotientMkAlgHom R B M) :=
  fun q ↦ by
    obtain ⟨b, hb⟩ := TwoSidedIdeal.Quotient.mk_surjective M q
    exact ⟨b, by
      change TwoSidedIdeal.Quotient.mkRingHom M b = q
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom]; exact hb⟩

private lemma exists_altRazmyslovEval_notMem_maximal {A : Type u} [Ring A] {n : ℕ}
    (hA : SatisfiesMatrixMultilinearIdentities A n)
    (S : Type v) [CommRing S] [Algebra (Subring.center A) S]
    (hmap : Ideal.map (algebraMap (Subring.center A) S) (altRazmyslovCenterIdeal A n) = ⊤)
    (𝔪 : Ideal S) [h𝔪 : 𝔪.IsMaximal] :
    ∃ (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A),
      algebraMap (Subring.center A) S ⟨altRazmyslovEval n x y w,
        altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩ ∉ 𝔪 := by
  let Z := Subring.center A
  have hnotle : ¬ altRazmyslovCenterIdeal A n ≤ Ideal.comap (algebraMap Z S) 𝔪 := fun hle ↦
    h𝔪.ne_top (eq_top_iff.mpr (hmap ▸ Ideal.map_le_iff_le_comap.mpr hle))
  by_contra hno; push Not at hno; apply hnotle; rw [altRazmyslovCenterIdeal_def, Ideal.span_le]
  rintro z ⟨x, y, w, hz⟩
  rw [← show (⟨altRazmyslovEval n x y w,
    altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩ : Z) = z
    from Subtype.ext hz]
  exact hno x y w

private lemma finite_and_finrank_le_of_altRazmyslovEval_unit {A : Type u} [Ring A] {n : ℕ}
    (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n)
    (K : Type v) [Field K] [Algebra (Subring.center A) K]
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A)
    (hcK : algebraMap (Subring.center A) K ⟨altRazmyslovEval n x y w,
      altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩ ≠ 0) :
    Module.Finite K (K ⊗[Subring.center A] A) ∧
      Module.finrank K (K ⊗[Subring.center A] A) ≤ n ^ 2 := by
  classical
  let Z := Subring.center A
  let cZ : Z := ⟨altRazmyslovEval n x y w,
    altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩
  let cK : K := algebraMap Z K cZ; let spanVec : Fin (n ^ 2) → (K ⊗[Z] A) := fun i ↦ 1 ⊗ₜ[Z] x i
  have hspan : Submodule.span K (Set.range spanVec) = ⊤ := by
    rw [eq_top_iff]; intro u _
    induction u using TensorProduct.inductionOn with
    | tmul k a =>
      have h1a : (1 : K) ⊗ₜ[Z] a = ∑ i : Fin (n ^ 2),
          (cK⁻¹ * algebraMap Z K (altRazmyslovSlotLinearMap hA x y w i a)) • spanVec i := by
        have hcr := congrArg (fun a0 : A ↦ (1 : K) ⊗ₜ[Z] a0)
          (altRazmyslov_cramer_of_satisfiesMatrixMultilinearIdentities hn hA a x y w)
        have hlhs : (1 : K) ⊗ₜ[Z] (altRazmyslovEval n x y w * a) = cK • ((1 : K) ⊗ₜ[Z] a) := by
          have h0 : (1 : K) ⊗ₜ[Z] (altRazmyslovEval n x y w * a) = cZ • ((1 : K) ⊗ₜ[Z] a) := by
            rw [← TensorProduct.tmul_smul]; rfl
          rw [h0, ← IsScalarTower.algebraMap_smul K]
        have hrhs : (1 : K) ⊗ₜ[Z] (∑ i : Fin (n ^ 2),
            altRazmyslovEval n (Function.update x i a) y w * x i) = ∑ i : Fin (n ^ 2),
              (algebraMap Z K (altRazmyslovSlotLinearMap hA x y w i a)) • spanVec i := by
          rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h0 : (1 : K) ⊗ₜ[Z] (altRazmyslovEval n (Function.update x i a) y w * x i) =
              (altRazmyslovSlotLinearMap hA x y w i a) • ((1 : K) ⊗ₜ[Z] x i) := by
            rw [← TensorProduct.tmul_smul]; rfl
          rw [h0, ← IsScalarTower.algebraMap_smul K]
        rw [hlhs, hrhs] at hcr; have hcr' := congrArg (cK⁻¹ • ·) hcr
        rw [smul_smul, inv_mul_cancel₀ hcK, one_smul, Finset.smul_sum] at hcr'
        exact hcr'.trans (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul])
      rw [show k ⊗ₜ[Z] a = k • ((1 : K) ⊗ₜ[Z] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      refine Submodule.smul_mem _ k ?_; rw [h1a]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | add u₁ u₂ hu₁ hu₂ => exact Submodule.add_mem _ (hu₁ Submodule.mem_top) (hu₂ Submodule.mem_top)
  have hfin : Module.Finite K (K ⊗[Z] A) := by
    rw [Module.finite_def, ← hspan]; exact Submodule.fg_span (Set.finite_range spanVec)
  have hle : Module.finrank K (K ⊗[Z] A) ≤ n ^ 2 := by
    have h1 := finrank_range_le_card spanVec (R := K)
    change Module.finrank K (Submodule.span K (Set.range spanVec)) ≤ Fintype.card (Fin (n ^ 2))
      at h1
    rw [hspan, finrank_top, Fintype.card_fin] at h1; exact h1
  exact ⟨hfin, hle⟩

private lemma finrank_le_of_surjective {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)
    (hf : Function.Surjective f) : Module.finrank K N ≤ Module.finrank K M := by
  have h1 := LinearMap.finrank_range_le f; rwa [LinearMap.range_eq_top.mpr hf, finrank_top] at h1

@[instance_reducible]
private noncomputable def centerAlgebraOfField {K Q : Type*} [Field K] [Ring Q] [Algebra K Q] :
    Algebra K (Subring.center Q) where
  smul k l := ⟨k • l.1, Subring.mem_center_iff.mpr fun q ↦ by
    rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes k q, mul_assoc,
      Subring.mem_center_iff.mp l.2 q, ← mul_assoc]⟩
  algebraMap :=
    { toFun := fun k ↦ ⟨algebraMap K Q k,
        Subring.mem_center_iff.mpr fun q ↦ (Algebra.commutes k q).symm⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  commutes' k l := Subtype.ext (Subring.mem_center_iff.mp l.2 (algebraMap K Q k))
  smul_def' k l := Subtype.ext (Algebra.smul_def k l.1)

private lemma isSimpleRing_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    [IsSimpleRing R] : IsSimpleRing S := by
  have _ : Nontrivial S := ⟨⟨e 0, e 1, fun h ↦ zero_ne_one (e.injective h)⟩⟩
  refine ⟨⟨fun I ↦ ?_⟩⟩
  rcases eq_bot_or_eq_top (I.comap e.toRingHom) with h | h
  · left; ext x; obtain ⟨r, rfl⟩ := e.surjective x
    have hmem : e r ∈ I ↔ r ∈ I.comap e.toRingHom :=
      (TwoSidedIdeal.mem_comap (f := e.toRingHom) (I := I) (x := r)).symm
    rw [hmem, h]; simp [e.map_eq_zero_iff]
  · right; ext x; obtain ⟨r, rfl⟩ := e.surjective x
    have hmem : e r ∈ I ↔ r ∈ I.comap e.toRingHom :=
      (TwoSidedIdeal.mem_comap (f := e.toRingHom) (I := I) (x := r)).symm
    rw [hmem, h]; simp

private lemma central_simple_finrank_of_field_tower {K L Q : Type*} [Field K] [Field L] [Ring Q]
    [Algebra K L] [Algebra L Q] [Algebra K Q] [IsScalarTower K L Q] [Module.Finite K Q]
    [IsSimpleRing Q] [Algebra.IsCentral L Q] [FiniteDimensional L Q]
    {n : ℕ} (hn : 1 ≤ n) (hdeg : n ≤ TauCeti.Algebra.deg L Q) (hle : Module.finrank K Q ≤ n ^ 2) :
    Module.finrank K L = 1 ∧ Module.finrank K Q = n ^ 2 := by
  have _ : Module.Finite K L := Module.Finite.of_injective
    ((Algebra.linearMap L Q).restrictScalars K) (algebraMap L Q).injective
  have hdeg_sq : TauCeti.Algebra.deg L Q ^ 2 = Module.finrank L Q := TauCeti.Algebra.deg_sq L Q
  have hmul : Module.finrank K L * Module.finrank L Q = Module.finrank K Q :=
    Module.finrank_mul_finrank K L Q
  have hsq_le : n ^ 2 ≤ Module.finrank L Q := by
    rw [← hdeg_sq]; exact Nat.pow_le_pow_left hdeg 2
  have h1 : Module.finrank K L * n ^ 2 ≤ 1 * n ^ 2 := by
    rw [one_mul]
    calc Module.finrank K L * n ^ 2 ≤ Module.finrank K L * Module.finrank L Q :=
          Nat.mul_le_mul_left _ hsq_le
      _ = Module.finrank K Q := hmul
      _ ≤ n ^ 2 := hle
  have hKL : Module.finrank K L = 1 :=
    le_antisymm (Nat.le_of_mul_le_mul_right h1 (pow_pos hn 2)) Module.finrank_pos
  have hLQ : Module.finrank L Q = n ^ 2 := le_antisymm
    (calc Module.finrank L Q = Module.finrank K L * Module.finrank L Q := by rw [hKL, one_mul]
      _ = Module.finrank K Q := hmul
      _ ≤ n ^ 2 := hle) hsq_le
  exact ⟨hKL, by rw [← hmul, hKL, hLQ, one_mul]⟩

private lemma deg_ge_of_quotient_altRazmyslovEval {A : Type u} [Ring A] {n : ℕ}
    (hA : SatisfiesMatrixMultilinearIdentities A n)
    (K : Type v) [Field K] [Algebra (Subring.center A) K]
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A)
    (hcK_ne : algebraMap (Subring.center A) K ⟨altRazmyslovEval n x y w,
      altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩ ≠ 0)
    (M : TwoSidedIdeal (K ⊗[Subring.center A] A))
    (L : Type*) [Field L] [Algebra L ((K ⊗[Subring.center A] A) ⧸ M)]
    [IsSimpleRing ((K ⊗[Subring.center A] A) ⧸ M)]
    [Algebra.IsCentral L ((K ⊗[Subring.center A] A) ⧸ M)]
    [FiniteDimensional L ((K ⊗[Subring.center A] A) ⧸ M)] :
    n ≤ TauCeti.Algebra.deg L ((K ⊗[Subring.center A] A) ⧸ M) := by
  let Z := Subring.center A; let B' := K ⊗[Z] A; let Q := B' ⧸ M
  let qHom : B' →ₐ[K] Q := twoSidedQuotientMkAlgHom K B' M
  by_contra hlt
  have hsatL := satisfiesPoly_altRazmyslovCentralPoly_of_deg_lt L Q (not_le.mp hlt)
  let vL : AltRazmyslovVar n → Q :=
    Sum.elim (Sum.elim (fun i ↦ qHom ((1 : K) ⊗ₜ[Z] x i))
      (fun j ↦ qHom ((1 : K) ⊗ₜ[Z] y j))) (fun r ↦ qHom ((1 : K) ⊗ₜ[Z] w r))
  have h0 := hsatL vL; rw [lift_altRazmyslovCentralPoly] at h0
  let cZ : Z := ⟨altRazmyslovEval n x y w,
    altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩
  have hmap_q : qHom ((1 : K) ⊗ₜ[Z] altRazmyslovEval n x y w) =
      altRazmyslovEval n (fun i ↦ vL (Sum.inl (Sum.inl i)))
        (fun j ↦ vL (Sum.inl (Sum.inr j))) (fun r ↦ vL (Sum.inr r)) := by
    simpa [vL, Function.comp_def] using map_altRazmyslovEval (qHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[Z] K ⊗[Z] A).toRingHom) n x y w
  have h1z : (1 : K) ⊗ₜ[Z] altRazmyslovEval n x y w = algebraMap K B' (algebraMap Z K cZ) := by
    have hcZ_sm : altRazmyslovEval n x y w = cZ • (1 : A) := (mul_one cZ.1).symm
    change (1 : K) ⊗ₜ[Z] altRazmyslovEval n x y w = (algebraMap Z K cZ) ⊗ₜ[Z] (1 : A)
    rw [hcZ_sm, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← hmap_q, h1z, AlgHom.commutes] at h0
  exact hcK_ne ((algebraMap K Q).injective (h0.trans (map_zero _).symm))

private lemma central_simple_finrank_quotient_of_altRazmyslovEval_ne_zero {A : Type u} [Ring A]
    {n : ℕ} (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n)
    (K : Type v) [Field K] [Algebra (Subring.center A) K]
    (hfinB : Module.Finite K (K ⊗[Subring.center A] A))
    (hdimB : Module.finrank K (K ⊗[Subring.center A] A) ≤ n ^ 2)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A)
    (hcK_ne : algebraMap (Subring.center A) K ⟨altRazmyslovEval n x y w,
      altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩ ≠ 0)
    (M : TwoSidedIdeal (K ⊗[Subring.center A] A)) (hM : M.IsMaximal) :
    Algebra.IsCentral K ((K ⊗[Subring.center A] A) ⧸ M) ∧
      Module.finrank K ((K ⊗[Subring.center A] A) ⧸ M) = n ^ 2 ∧
      Module.finrank K (K ⊗[Subring.center A] A) = n ^ 2 := by
  let Z := Subring.center A; let B' := K ⊗[Z] A; let Q := B' ⧸ M
  have _ : IsSimpleRing Q := TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp hM
  let qHom : B' →ₐ[K] Q := twoSidedQuotientMkAlgHom K B' M
  have hq_surj : Function.Surjective qHom := twoSidedQuotientMkAlgHom_surjective K B' M
  have _ : Module.Finite K Q := Module.Finite.of_surjective qHom.toLinearMap hq_surj
  have hfin_Q_le : Module.finrank K Q ≤ Module.finrank K B' :=
    finrank_le_of_surjective qHom.toLinearMap hq_surj
  let _ : Field (Subring.center Q) := (IsSimpleRing.isField_center Q).toField
  let _ : Algebra K (Subring.center Q) := centerAlgebraOfField
  let _ : IsScalarTower K (Subring.center Q) Q := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional (Subring.center Q) Q :=
    Module.Finite.of_restrictScalars_finite K (Subring.center Q) Q
  have _ : Algebra.IsCentral (Subring.center Q) Q :=
    ⟨fun q hq ↦ ⟨⟨q, Subring.mem_center_iff.mpr fun r ↦ Subalgebra.mem_center_iff.mp hq r⟩, rfl⟩⟩
  obtain ⟨hKL, hQ⟩ := central_simple_finrank_of_field_tower (K := K) (L := Subring.center Q)
    (Q := Q) hn (deg_ge_of_quotient_altRazmyslovEval hA K x y w hcK_ne M (Subring.center Q))
    (hfin_Q_le.trans hdimB)
  have hQ_central_K : Algebra.IsCentral K Q := by
    have _ : Module.Finite K (Subring.center Q) := Module.Finite.of_injective
      ((Algebra.linearMap (Subring.center Q) Q).restrictScalars K) Subtype.coe_injective
    have hsurj : Function.Surjective (Algebra.linearMap K (Subring.center Q)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Algebra.linearMap K (Subring.center Q))
        (by rw [Module.finrank_self, hKL])).mp (algebraMap K (Subring.center Q)).injective
    refine ⟨fun q hq ↦ ?_⟩
    obtain ⟨k, hk⟩ := hsurj
      ⟨q, Subring.mem_center_iff.mpr fun r ↦ Subalgebra.mem_center_iff.mp hq r⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  exact ⟨hQ_central_K, hQ, le_antisymm hdimB (hQ ▸ hfin_Q_le)⟩

/-- Under the base-changed Artin–Procesi hypotheses (`1 ≤ n`,
`SatisfiesMatrixMultilinearIdentities A n`, `FaithfulSMul S (S ⊗[Subring.center A] A)`, and
`Ideal.map (algebraMap (Subring.center A) S) (altRazmyslovCenterIdeal A n) = ⊤`), every maximal
fiber `(S ⧸ 𝔪) ⊗[S] (S ⊗[Subring.center A] A)` is central simple over `S ⧸ 𝔪` of dimension
`n ^ 2`. -/
theorem maximal_fiber_central_simple_and_finrank {A : Type u} [Ring A] {n : ℕ}
    (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n)
    (S : Type v) [CommRing S] [Algebra (Subring.center A) S]
    [FaithfulSMul S (S ⊗[Subring.center A] A)]
    (hmap : Ideal.map (algebraMap (Subring.center A) S) (altRazmyslovCenterIdeal A n) = ⊤)
    (𝔪 : Ideal S) [𝔪.IsMaximal] :
    let _ : Field (S ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    Algebra.IsCentral (S ⧸ 𝔪) ((S ⧸ 𝔪) ⊗[S] (S ⊗[Subring.center A] A)) ∧
      IsSimpleRing ((S ⧸ 𝔪) ⊗[S] (S ⊗[Subring.center A] A)) ∧
      Module.finrank (S ⧸ 𝔪) ((S ⧸ 𝔪) ⊗[S] (S ⊗[Subring.center A] A)) = n ^ 2 := by
  let Z := Subring.center A; let K := S ⧸ 𝔪
  let _ : Field K := Ideal.Quotient.field 𝔪
  let _ : IsScalarTower Z S K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, _⟩ :=
    moduleFinite_and_projective_baseChange_of_altRazmyslovCenterIdeal_map_eq_top hn hA S hmap
  have _ : Nontrivial (K ⊗[S] (S ⊗[Z] A)) := nontrivial_maximal_fiber_of_finite_faithful 𝔪
  let eB : (K ⊗[S] (S ⊗[Z] A)) ≃ₐ[K] (K ⊗[Z] A) := cancelBaseChangeAlgEquiv Z S K A
  have _ : Nontrivial (K ⊗[Z] A) := ⟨⟨eB 0, eB 1, fun h ↦ zero_ne_one (eB.injective h)⟩⟩
  obtain ⟨x, y, w, _⟩ := exists_altRazmyslovEval_notMem_maximal hA S hmap 𝔪
  have hcK_ne : algebraMap Z K ⟨altRazmyslovEval n x y w,
      altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩ ≠ 0 := by
    change Ideal.Quotient.mk 𝔪 (algebraMap Z S _) ≠ 0
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨hfinB', hdimB'⟩ := finite_and_finrank_le_of_altRazmyslovEval_unit hn hA K x y w hcK_ne
  obtain ⟨M, hM⟩ := TwoSidedIdeal.exists_isMaximal (K ⊗[Z] A)
  have _ : IsSimpleRing ((K ⊗[Z] A) ⧸ M) :=
    TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp hM
  obtain ⟨hQ_central_K, hfin_Q_eq, hfin_B'_eq⟩ :=
    central_simple_finrank_quotient_of_altRazmyslovEval_ne_zero hn hA K hfinB' hdimB' x y w
      hcK_ne M hM
  let qHom := twoSidedQuotientMkAlgHom K (K ⊗[Z] A) M
  have hq_surj := twoSidedQuotientMkAlgHom_surjective K (K ⊗[Z] A) M
  have _ : Module.Finite K (K ⊗[Z] A) := hfinB'
  have _ : Module.Finite K ((K ⊗[Z] A) ⧸ M) := Module.Finite.of_surjective qHom.toLinearMap hq_surj
  have hq_inj : Function.Injective qHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := qHom.toLinearMap)
      (by rw [hfin_B'_eq, hfin_Q_eq])).mpr hq_surj
  let eBQ : (K ⊗[S] (S ⊗[Z] A)) ≃ₐ[K] ((K ⊗[Z] A) ⧸ M) :=
    eB.trans (AlgEquiv.ofBijective qHom ⟨hq_inj, hq_surj⟩)
  have hB_central : Algebra.IsCentral K (K ⊗[S] (S ⊗[Z] A)) :=
    ⟨fun b hb ↦ by
      have hbQ : eBQ b ∈ Subalgebra.center K ((K ⊗[Z] A) ⧸ M) := by
        rw [Subalgebra.mem_center_iff]; intro q; obtain ⟨b', rfl⟩ := eBQ.surjective q
        rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hb b']
      obtain ⟨k, hk⟩ := hQ_central_K.out hbQ; exact ⟨k, eBQ.injective (by simpa using hk)⟩⟩
  exact ⟨hB_central, isSimpleRing_of_ringEquiv eBQ.symm.toRingEquiv,
    by rw [eBQ.toLinearEquiv.finrank_eq, hfin_Q_eq]⟩

/-- **Base-changed Artin–Procesi sufficiency**: if `A` satisfies all multilinear integer identities
of `M_n(ℤ)` (`n ≥ 1`), `S` is a commutative `Subring.center A`-algebra with
`FaithfulSMul S (S ⊗[Subring.center A] A)`, and
`Ideal.map (algebraMap (Subring.center A) S) (altRazmyslovCenterIdeal A n) = ⊤`, then
`S ⊗[Subring.center A] A` is an Azumaya `S`-algebra. -/
theorem isAzumaya_baseChange_of_altRazmyslovCenterIdeal_map_eq_top
    {A : Type u} [Ring A] {n : ℕ} (hn : 1 ≤ n)
    (hA : SatisfiesMatrixMultilinearIdentities A n)
    (S : Type v) [CommRing S] [Algebra (Subring.center A) S]
    [FaithfulSMul S (S ⊗[Subring.center A] A)]
    (hmap : Ideal.map (algebraMap (Subring.center A) S) (altRazmyslovCenterIdeal A n) = ⊤) :
    IsAzumaya S (S ⊗[Subring.center A] A) := by
  obtain ⟨_, _⟩ :=
    moduleFinite_and_projective_baseChange_of_altRazmyslovCenterIdeal_map_eq_top hn hA S hmap
  refine PaperLib.IsAzumaya.of_forall_isMaximal_baseChange fun 𝔪 _ ↦ ?_
  have h := maximal_fiber_central_simple_and_finrank hn hA S hmap 𝔪
  exact ⟨h.1, h.2.1⟩

/-- **Artin–Procesi sufficiency**: if `A` satisfies all multilinear integer identities of `M_n(ℤ)`
(`n ≥ 1`) and `altRazmyslovCenterIdeal A n = ⊤`, then `A` is an Azumaya
`(Subring.center A)`-algebra. -/
theorem isAzumaya_of_altRazmyslovCenterIdeal_eq_top {A : Type u} [Ring A] {n : ℕ}
    (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n)
    (htop : altRazmyslovCenterIdeal A n = ⊤) : IsAzumaya (Subring.center A) A := by
  let Z := Subring.center A; let e : (Z ⊗[Z] A) ≃ₐ[Z] A := Algebra.TensorProduct.lid Z A
  have _ : FaithfulSMul Z (Z ⊗[Z] A) := ⟨fun {z₁ z₂} h ↦ eq_of_smul_eq_smul (α := A) fun a ↦ by
    simpa [e] using congrArg e (h (1 ⊗ₜ[Z] a))⟩
  have hmap : Ideal.map (algebraMap Z Z) (altRazmyslovCenterIdeal A n) = ⊤ := by
    rw [Algebra.algebraMap_self, Ideal.map_id, htop]
  have _ : IsAzumaya Z (Z ⊗[Z] A) :=
    isAzumaya_baseChange_of_altRazmyslovCenterIdeal_map_eq_top hn hA Z hmap
  exact IsAzumaya.of_AlgEquiv Z (Z ⊗[Z] A) A e

private lemma freeAlgebra_eq_sum_wordCoeff {R X : Type*} [CommSemiring R] (f : FreeAlgebra R X) :
    f = ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
      FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι R)).prod := by
  classical
  refine FreeAlgebra.ext fun u ↦ ?_; rw [FreeAlgebra.wordCoeff_sum]
  by_cases hm : u ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
  · rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [show u.toList ≠ w.toList from
      fun h ↦ hwu (FreeMonoid.ext h).symm]) (fun h ↦ absurd hm h)]; simp
  · rw [show FreeAlgebra.wordCoeff f u = 0 by simpa [FreeAlgebra.wordCoeff_def] using hm]; symm
    exact Finset.sum_eq_zero fun w hw ↦ by
      simp [show u.toList ≠ w.toList from fun h ↦ hm ((FreeMonoid.ext h) ▸ hw)]

private lemma lift_eq_sum_wordCoeff {R X B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (u : X → B) (f : FreeAlgebra R X) : FreeAlgebra.lift R u f =
      ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
        FreeAlgebra.wordCoeff f w • (w.toList.map u).prod := by
  conv_lhs => rw [freeAlgebra_eq_sum_wordCoeff f]
  rw [map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [map_smul]; congr 1
  induction w.toList with | nil => simp | cons a t ih => simp [map_mul, ih]

private lemma word_split_update {X B : Type*} [DecidableEq X] [Fintype X] {R : Type*} [CommRing R]
    {f : FreeAlgebra R X} (hf : FreeAlgebra.IsMultilinearOn Finset.univ f) (v : X → B) (x₀ : X)
    {w : FreeMonoid X} (hw : w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support) :
    ∃ l₁ l₂ : List X, w.toList = l₁ ++ x₀ :: l₂ ∧
      (∀ b, l₁.map (Function.update v x₀ b) = l₁.map v) ∧
      (∀ b, l₂.map (Function.update v x₀ b) = l₂.map v) := by
  obtain ⟨hnd, hmem⟩ := hf w (by simpa [FreeAlgebra.wordCoeff_def] using hw)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((hmem x₀).mpr (Finset.mem_univ x₀)); rw [hl] at hnd
  have hx1 : x₀ ∉ l₁ := fun h ↦ ((List.nodup_append.mp hnd).2.2 x₀ h x₀ List.mem_cons_self) rfl
  have hx2 : x₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  exact ⟨l₁, l₂, hl, fun b ↦ List.map_congr_left fun x hx ↦
      Function.update_of_ne (fun h ↦ hx1 (by subst h; exact hx)) _ _,
    fun b ↦ List.map_congr_left fun x hx ↦
      Function.update_of_ne (fun h ↦ hx2 (by subst h; exact hx)) _ _⟩

private lemma lift_update_add_of_isMultilinearOn {R X B : Type*} [CommRing R] [Ring B]
    [Algebra R B] [Fintype X] [DecidableEq X] {f : FreeAlgebra R X}
    (hf : FreeAlgebra.IsMultilinearOn Finset.univ f) (v : X → B) (x₀ : X) (b₁ b₂ : B) :
    FreeAlgebra.lift R (Function.update v x₀ (b₁ + b₂)) f =
      FreeAlgebra.lift R (Function.update v x₀ b₁) f +
        FreeAlgebra.lift R (Function.update v x₀ b₂) f := by
  rw [lift_eq_sum_wordCoeff, lift_eq_sum_wordCoeff, lift_eq_sum_wordCoeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_; rw [← smul_add]; congr 1
  obtain ⟨l₁, l₂, hl, hm1, hm2⟩ := word_split_update hf v x₀ hw
  rw [hl]; simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    Function.update_self, hm1, hm2, mul_add, add_mul]

private lemma lift_update_zero_of_isMultilinearOn {R X B : Type*} [CommRing R] [Ring B]
    [Algebra R B] [Fintype X] [DecidableEq X] {f : FreeAlgebra R X}
    (hf : FreeAlgebra.IsMultilinearOn Finset.univ f) (v : X → B) (x₀ : X) :
    FreeAlgebra.lift R (Function.update v x₀ 0) f = 0 := by
  have h := lift_update_add_of_isMultilinearOn hf v x₀ 0 0; rw [add_zero] at h
  exact add_eq_left.mp h.symm

private lemma lift_update_smul_of_isMultilinearOn {R X B : Type*} [CommRing R] [Ring B]
    [Algebra R B] [Fintype X] [DecidableEq X] {f : FreeAlgebra R X}
    (hf : FreeAlgebra.IsMultilinearOn Finset.univ f) (v : X → B) (x₀ : X) (r : R) (b : B) :
    FreeAlgebra.lift R (Function.update v x₀ (r • b)) f =
      r • FreeAlgebra.lift R (Function.update v x₀ b) f := by
  rw [lift_eq_sum_wordCoeff, lift_eq_sum_wordCoeff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_; rw [smul_comm]; congr 1
  obtain ⟨l₁, l₂, hl, hm1, hm2⟩ := word_split_update hf v x₀ hw
  rw [hl]; simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    Function.update_self, hm1, hm2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

private lemma satisfiesPoly_of_isMultilinearOn_span {R X B : Type*} [CommRing R] [Ring B]
    [Algebra R B] [Fintype X] {f : FreeAlgebra R X}
    (hf : FreeAlgebra.IsMultilinearOn Finset.univ f) {S : Set B} (hspan : Submodule.span R S = ⊤)
    (hgen : ∀ v : X → B, (∀ x : X, v x ∈ S) → FreeAlgebra.lift R v f = 0) :
    Algebra.SatisfiesPoly R B f := by
  classical
  have hP : ∀ T : Finset X, ∀ v : X → B, (∀ x : X, x ∉ T → v x ∈ S) →
      FreeAlgebra.lift R v f = 0 := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => exact fun v hv ↦ hgen v fun x ↦ hv x (Finset.notMem_empty x)
    | @insert x₀ T _ ih =>
      intro v hv
      have hupd : FreeAlgebra.lift R (Function.update v x₀ (v x₀)) f = 0 := by
        refine Submodule.span_induction (p := fun b _ ↦
            FreeAlgebra.lift R (Function.update v x₀ b) f = 0) ?_ ?_ ?_ ?_
            (hspan ▸ Submodule.mem_top)
        · intro s hs; apply ih; intro x hx
          by_cases hxx₀ : x = x₀
          · subst hxx₀; simpa using hs
          · simp only [Function.update_of_ne hxx₀]
            exact hv x fun hmem ↦ (Finset.mem_insert.mp hmem).elim hxx₀ hx
        · exact lift_update_zero_of_isMultilinearOn hf v x₀
        · intro b₁ b₂ _ _ hb₁ hb₂
          rw [lift_update_add_of_isMultilinearOn hf v x₀ b₁ b₂, hb₁, hb₂, add_zero]
        · intro r b _ hb
          rw [lift_update_smul_of_isMultilinearOn hf v x₀ r b, hb, smul_zero]
      simpa using hupd
  exact fun v ↦ hP Finset.univ v fun x hx ↦ absurd (Finset.mem_univ x) hx

private lemma span_one_tmul_eq_top (K A : Type*) [CommRing K] [Ring A] {Z : Type*}
    [CommRing Z] [Algebra Z K] [Algebra Z A] :
    Submodule.span K (Set.range fun a : A ↦ (1 : K) ⊗ₜ[Z] a) = ⊤ := by
  rw [eq_top_iff]; intro u _
  induction u using TensorProduct.inductionOn with
  | tmul k a =>
    rw [show k ⊗ₜ[Z] a = k • ((1 : K) ⊗ₜ[Z] a) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ k (Submodule.subset_span ⟨a, rfl⟩)
  | add u₁ u₂ hu₁ hu₂ => exact Submodule.add_mem _ (hu₁ Submodule.mem_top) (hu₂ Submodule.mem_top)

private lemma ringHom_map_lift_int_local {A B X : Type*} [Ring A] [Ring B] [Algebra ℤ A]
    [Algebra ℤ B] (φ : A →+* B) (v : X → A) (f : FreeAlgebra ℤ X) :
    φ (FreeAlgebra.lift ℤ v f) = FreeAlgebra.lift ℤ (φ ∘ v) f := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [eq_intCast] | grade1 _ => simp
  | add _ _ iha ihb => simp [map_add, iha, ihb] | mul _ _ iha ihb => simp [map_mul, iha, ihb]

private lemma mapRingHom_capelliFreePoly_local {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) : FreeAlgebra.mapRingHom φ (capelliFreePoly R m) = capelliFreePoly S m := by
  simp only [capelliFreePoly_def, map_sum, map_zsmul, map_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 2
  · rw [map_list_prod, List.map_ofFn]; exact congrArg List.prod (congrArg List.ofFn
      (funext fun i ↦ by simp [map_mul, FreeAlgebra.mapRingHom_ι]))
  · exact FreeAlgebra.mapRingHom_ι φ _

private lemma satisfiesPoly_razmyslov_of_map_eq_zero {A : Type u} [Ring A] {n : ℕ}
    (K : Type*) [Field K] [Algebra (Subring.center A) K]
    (hA : SatisfiesMatrixMultilinearIdentities A n)
    (hzero : ∀ v : RazmyslovVar n → A,
      algebraMap (Subring.center A) K ⟨FreeAlgebra.lift ℤ v (razmyslovCentralPoly ℤ n),
        razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA v⟩ = 0) :
    Algebra.SatisfiesPoly K (K ⊗[Subring.center A] A) (razmyslovCentralPoly K n) := by
  let Z := Subring.center A; let B := K ⊗[Z] A
  refine satisfiesPoly_of_isMultilinearOn_span (isMultilinearOn_razmyslovCentralPoly K n)
    (span_one_tmul_eq_top K A) fun v hv ↦ ?_
  choose v0 hv0 using hv
  have hv' : v = (Algebra.TensorProduct.includeRight (R := Z) (A := K) (B := A)) ∘ v0 :=
    funext fun r ↦ (hv0 r).symm
  rw [hv', ← mapRingHom_razmyslovCentralPoly (Int.castRingHom K),
    FreeAlgebra.lift_mapRingHom_intCast]
  let ι : A →+* B := (Algebra.TensorProduct.includeRight : A →ₐ[Z] B).toRingHom
  have hmap := (@ringHom_map_lift_int_local A B (RazmyslovVar n) _ _ (Ring.toIntAlgebra A)
    (Ring.toIntAlgebra B) ι v0 (razmyslovCentralPoly ℤ n)).symm
  have hgoal : @FreeAlgebra.lift ℤ (RazmyslovVar n) _ B _ (Ring.toIntAlgebra B) (ι ∘ v0)
      (razmyslovCentralPoly ℤ n) = 0 := by
    rw [hmap]
    let z : Z := ⟨FreeAlgebra.lift ℤ v0 (razmyslovCentralPoly ℤ n),
      razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA v0⟩
    change (1 : K) ⊗ₜ[Z] z.1 = 0
    rw [show (1 : K) ⊗ₜ[Z] z.1 = (1 : K) ⊗ₜ[Z] (z • (1 : A)) from
        congrArg ((1 : K) ⊗ₜ[Z] ·) (mul_one z.1).symm,
      TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K, hzero v0, zero_smul]
  convert hgoal

private lemma satisfiesPoly_altRazmyslov_of_map_eq_zero {A : Type u} [Ring A] {n : ℕ}
    (K Q : Type*) [Field K] [Ring Q] [Algebra K Q] [Algebra (Subring.center A) K]
    (qHom : (K ⊗[Subring.center A] A) →ₐ[K] Q) (hq_surj : Function.Surjective qHom)
    (hA : SatisfiesMatrixMultilinearIdentities A n)
    (hzero : ∀ (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A),
      algebraMap (Subring.center A) K ⟨altRazmyslovEval n x y w,
        altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩ = 0) :
    Algebra.SatisfiesPoly K Q (altRazmyslovCentralPoly K n) := by
  let Z := Subring.center A; let B := K ⊗[Z] A
  have hspanQ : Submodule.span K (Set.range fun a : A ↦ qHom ((1 : K) ⊗ₜ[Z] a)) = ⊤ := by
    have h1 := congrArg (Submodule.map qHom.toLinearMap) (span_one_tmul_eq_top K A (Z := Z))
    rwa [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr hq_surj,
      ← Set.range_comp] at h1
  refine satisfiesPoly_of_isMultilinearOn_span
    (isMultilinearOn_altRazmyslovCentralPoly K n) hspanQ fun v hv ↦ ?_
  choose v0 hv0 using hv
  have hv' : v = (qHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[Z] B).toRingHom) ∘ v0 :=
    funext fun r ↦ (hv0 r).symm
  rw [hv', ← mapRingHom_altRazmyslovCentralPoly (Int.castRingHom K),
    FreeAlgebra.lift_mapRingHom_intCast]
  let ι : A →+* Q := qHom.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[Z] B).toRingHom
  have hgoal : @FreeAlgebra.lift ℤ (AltRazmyslovVar n) _ Q _ (Ring.toIntAlgebra Q) (ι ∘ v0)
      (altRazmyslovCentralPoly ℤ n) = 0 := by
    have h1 : @FreeAlgebra.lift ℤ (AltRazmyslovVar n) _ Q _ (Ring.toIntAlgebra Q) (ι ∘ v0)
        (altRazmyslovCentralPoly ℤ n) =
        altRazmyslovEval n (ι ∘ fun i ↦ v0 (Sum.inl (Sum.inl i)))
          (ι ∘ fun j ↦ v0 (Sum.inl (Sum.inr j))) (ι ∘ fun r ↦ v0 (Sum.inr r)) := by
      simpa only [Function.comp_def] using
        (by convert lift_altRazmyslovCentralPoly n (ι ∘ v0) :
          @FreeAlgebra.lift ℤ (AltRazmyslovVar n) _ Q _ (Ring.toIntAlgebra Q) (ι ∘ v0)
            (altRazmyslovCentralPoly ℤ n) =
            altRazmyslovEval n (fun i ↦ (ι ∘ v0) (Sum.inl (Sum.inl i)))
              (fun j ↦ (ι ∘ v0) (Sum.inl (Sum.inr j))) (fun r ↦ (ι ∘ v0) (Sum.inr r)))
    rw [h1, ← map_altRazmyslovEval ι n]
    let z : Z := ⟨altRazmyslovEval n (fun i ↦ v0 (Sum.inl (Sum.inl i)))
        (fun j ↦ v0 (Sum.inl (Sum.inr j))) (fun r ↦ v0 (Sum.inr r)),
      altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ _ _⟩
    change qHom ((1 : K) ⊗ₜ[Z] z.1) = 0
    rw [show (1 : K) ⊗ₜ[Z] z.1 = (1 : K) ⊗ₜ[Z] (z • (1 : A)) from
        congrArg ((1 : K) ⊗ₜ[Z] ·) (mul_one z.1).symm,
      TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K, hzero _ _ _, zero_smul, map_zero]
  convert hgoal

private lemma razmyslovCenterIdeal_eq_top_of_azumaya {A : Type u} [Ring A] {n : ℕ}
    (hA : SatisfiesMatrixMultilinearIdentities A n) [IsAzumaya (Subring.center A) A]
    (hdim : ∀ (𝔪 : Ideal (Subring.center A)) [𝔪.IsMaximal],
      Module.finrank (Subring.center A ⧸ 𝔪)
        ((Subring.center A ⧸ 𝔪) ⊗[Subring.center A] A) = n ^ 2) :
    razmyslovCenterIdeal A n = ⊤ := by
  let Z := Subring.center A; by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (razmyslovCenterIdeal A n) hne
  let K := Z ⧸ 𝔪; let _ : Field K := Ideal.Quotient.field 𝔪; let B := K ⊗[Z] A
  have hcs := PaperLib.IsAzumaya.isCentral_and_isSimpleRing_baseChange_of_isMaximal Z A 𝔪
  have _ : Algebra.IsCentral K B := hcs.1; have _ : IsSimpleRing B := hcs.2
  have _ : FiniteDimensional K B :=
    (PaperLib.IsAzumaya.isCentral_and_isSimpleRing_baseChange_of_field Z A K).2.2
  have hsq : TauCeti.Algebra.deg K B ^ 2 = n ^ 2 := by rw [TauCeti.Algebra.deg_sq K B, hdim 𝔪]
  have hcent := isCentralPoly_razmyslovCentralPoly_of_isSimpleRing K B
    (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq)
  exact hcent.2.2 (satisfiesPoly_razmyslov_of_map_eq_zero K hA fun v ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (hle (by rw [razmyslovCenterIdeal_def]; exact Ideal.subset_span ⟨v, rfl⟩)))

private lemma razmyslovCenterIdeal_le_of_smul_top_eq_top {A : Type u} [Ring A] {n : ℕ}
    (hA : SatisfiesMatrixMultilinearIdentities A n) (𝔪 : Ideal (Subring.center A))
    (htop : 𝔪 • (⊤ : Submodule (Subring.center A) A) = ⊤) :
    razmyslovCenterIdeal A n ≤ 𝔪 := by
  let Z := Subring.center A
  have hadd : ∀ (X₁ X₂ : A) (u : (Fin (n ^ 2 - 1) × Bool) ⊕ Fin (n ^ 2 - 1) → A),
      FreeAlgebra.lift ℤ (Option.elim' (X₁ + X₂) u) (razmyslovCentralPoly ℤ n) =
        FreeAlgebra.lift ℤ (Option.elim' X₁ u) (razmyslovCentralPoly ℤ n) +
          FreeAlgebra.lift ℤ (Option.elim' X₂ u) (razmyslovCentralPoly ℤ n) := fun X₁ X₂ u ↦ by
    let v' : RazmyslovVar n → A := Option.elim' 0 u
    have hupd : ∀ X, Option.elim' X u = Function.update v' none X := fun X ↦ by
      ext r; cases r <;> simp [v']
    rw [hupd, hupd, hupd]
    exact lift_update_add_of_isMultilinearOn (isMultilinearOn_razmyslovCentralPoly ℤ n) v' none
      X₁ X₂
  have hsmul : ∀ (c : Z) (b : A) (u : (Fin (n ^ 2 - 1) × Bool) ⊕ Fin (n ^ 2 - 1) → A),
      FreeAlgebra.lift ℤ (Option.elim' (c.1 * b) u) (razmyslovCentralPoly ℤ n) =
        c.1 * FreeAlgebra.lift ℤ (Option.elim' b u) (razmyslovCentralPoly ℤ n) := fun c b u ↦ by
    rw [← FreeAlgebra.lift_mapRingHom_intCast (R := Z) (Option.elim' (c.1 * b) u)
        (razmyslovCentralPoly ℤ n),
      ← FreeAlgebra.lift_mapRingHom_intCast (R := Z) (Option.elim' b u) (razmyslovCentralPoly ℤ n),
      mapRingHom_razmyslovCentralPoly (Int.castRingHom Z)]
    let v' : RazmyslovVar n → A := Option.elim' 0 u
    have hupd : ∀ X, Option.elim' X u = Function.update v' none X := fun X ↦ by
      ext r; cases r <;> simp [v']
    rw [hupd, hupd]
    exact lift_update_smul_of_isMultilinearOn (isMultilinearOn_razmyslovCentralPoly Z n) v'
      none c b
  have hmem_ind : ∀ a ∈ 𝔪 • (⊤ : Submodule Z A),
      ∀ (X : A) (u : (Fin (n ^ 2 - 1) × Bool) ⊕ Fin (n ^ 2 - 1) → A),
      (⟨FreeAlgebra.lift ℤ (Option.elim' (X * a) u) (razmyslovCentralPoly ℤ n),
        razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _⟩ : Z) ∈
        𝔪 := fun a ha ↦ by
    refine Submodule.smul_induction_on ha ?_ ?_
    · intro m hm b _ X u
      have hXb : X * (m • b) = m.1 * (X * b) := by
        change X * (m.1 * b) = m.1 * (X * b)
        rw [← mul_assoc, Subring.mem_center_iff.mp m.2 X, mul_assoc]
      have hz : (⟨FreeAlgebra.lift ℤ (Option.elim' (X * (m • b)) u) (razmyslovCentralPoly ℤ n),
          razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _⟩ : Z) =
          m * ⟨FreeAlgebra.lift ℤ (Option.elim' (X * b) u) (razmyslovCentralPoly ℤ n),
            razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _⟩ :=
        Subtype.ext (by rw [hXb]; exact hsmul m (X * b) u)
      rw [hz]; exact 𝔪.mul_mem_right _ hm
    · intro a₁ a₂ h₁ h₂ X u
      have hz : (⟨FreeAlgebra.lift ℤ (Option.elim' (X * (a₁ + a₂)) u) (razmyslovCentralPoly ℤ n),
          razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _⟩ : Z) =
          ⟨FreeAlgebra.lift ℤ (Option.elim' (X * a₁) u) (razmyslovCentralPoly ℤ n),
            razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _⟩ +
          ⟨FreeAlgebra.lift ℤ (Option.elim' (X * a₂) u) (razmyslovCentralPoly ℤ n),
            razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _⟩ :=
        Subtype.ext (by rw [mul_add]; exact hadd (X * a₁) (X * a₂) u)
      rw [hz]; exact 𝔪.add_mem (h₁ X u) (h₂ X u)
  rw [razmyslovCenterIdeal_def, Ideal.span_le]; rintro z ⟨v, hv⟩
  have hv_eq : Option.elim' (v none * 1) (fun r ↦ v (some r)) = v := by ext r; cases r <;> simp
  have hz_eq : z = ⟨FreeAlgebra.lift ℤ (Option.elim' (v none * 1) (fun r ↦ v (some r)))
      (razmyslovCentralPoly ℤ n),
      razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _⟩ :=
    Subtype.ext (by rw [← hv, hv_eq])
  rw [hz_eq]; exact hmem_ind 1 (by rw [htop]; exact Submodule.mem_top) (v none) (fun r ↦ v (some r))

private lemma nontrivial_maximal_fiber_of_razmyslovCenterIdeal_eq_top {A : Type u} [Ring A] {n : ℕ}
    (hA : SatisfiesMatrixMultilinearIdentities A n) (hraz : razmyslovCenterIdeal A n = ⊤)
    (𝔪 : Ideal (Subring.center A)) [h𝔪 : 𝔪.IsMaximal] :
    Nontrivial (((Subring.center A) ⧸ 𝔪) ⊗[Subring.center A] A) := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  have hle_raz := razmyslovCenterIdeal_le_of_smul_top_eq_top hA 𝔪
    (smul_top_ne_top_of_maximal_quotient_subsingleton 𝔪 hsub)
  rw [hraz, top_le_iff] at hle_raz; exact h𝔪.ne_top hle_raz

private lemma altRazmyslovCenterIdeal_eq_top_of_razmyslovCenterIdeal_eq_top {A : Type u} [Ring A]
    {n : ℕ} (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n)
    (hraz : razmyslovCenterIdeal A n = ⊤) : altRazmyslovCenterIdeal A n = ⊤ := by
  let Z := Subring.center A; by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (altRazmyslovCenterIdeal A n) hne
  let K := Z ⧸ 𝔪; let _ : Field K := Ideal.Quotient.field 𝔪; let B := K ⊗[Z] A
  have _ : Nontrivial B := nontrivial_maximal_fiber_of_razmyslovCenterIdeal_eq_top hA hraz 𝔪
  obtain ⟨M, hM⟩ := TwoSidedIdeal.exists_isMaximal B; let Q := B ⧸ M
  have _ : IsSimpleRing Q := TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp hM
  let qHom : B →ₐ[K] Q := twoSidedQuotientMkAlgHom K B M
  have hq_surj : Function.Surjective qHom := twoSidedQuotientMkAlgHom_surjective K B M
  have hQ_cap : Algebra.SatisfiesPoly ℤ Q (capelliFreePoly ℤ (n ^ 2)) :=
    satisfiesPoly_capelli_of_satisfiesMatrixMultilinearIdentities
      (satisfiesMatrixMultilinearIdentities_of_surjective qHom.toRingHom hq_surj
        (satisfiesMatrixMultilinearIdentities_baseChange hA))
  have hQ_pi_int : @Algebra.IsPI ℤ Q _ _ (Ring.toIntAlgebra Q) :=
    @Algebra.IsPI.of_satisfiesPoly ℤ Q _ _ (Ring.toIntAlgebra Q) (Fin (n ^ 2 + 1) ⊕ Fin (n ^ 2))
      (capelliFreePoly ℤ (n ^ 2)) (hasUnitWordCoeff_capelliFreePoly ℤ (n ^ 2)) fun v ↦ by
        rw [Subsingleton.elim (Ring.toIntAlgebra Q) (TwoSidedIdeal.Quotient.algebra M)]
        exact hQ_cap v
  have hkap := @kaplansky_leftPrimitive_pi Q _ _ hQ_pi_int
  let L := Subring.center Q; let _ : Field L := hkap.2.2.1.toField
  have _ : Algebra.IsCentral L Q := hkap.2.2.2.1; have _ : FiniteDimensional L Q := hkap.2.2.2.2.1
  have hQ_cap_L : Algebra.SatisfiesPoly L Q (capelliFreePoly L (n ^ 2)) := fun v ↦ by
    rw [← mapRingHom_capelliFreePoly_local (Int.castRingHom L) (n ^ 2),
      FreeAlgebra.lift_mapRingHom_intCast]; exact hQ_cap v
  have hdeg_le : TauCeti.Algebra.deg L Q ≤ n := by
    have hsq : TauCeti.Algebra.deg L Q ^ 2 ≤ n ^ 2 := by
      rw [TauCeti.Algebra.deg_sq L Q]
      exact ((capelliPolynomial_vanishes_iff_boundedDim L Q (n ^ 2)).mp hQ_cap_L).2
    nlinarith
  have hraz_not_sat : ¬ Algebra.SatisfiesPoly L Q (razmyslovCentralPoly L n) := fun hsat ↦ by
    have h1Z : (1 : Z) ∈ razmyslovCenterIdeal A n := hraz ▸ Submodule.mem_top
    rw [razmyslovCenterIdeal_def, Ideal.span, Submodule.mem_span_set] at h1Z
    obtain ⟨c, hc_supp, hc_sum⟩ := h1Z
    let φZQ : Z →+* Q := qHom.toRingHom.comp (algebraMap Z B)
    have hzero : (1 : Q) = 0 := by
      calc (1 : Q) = φZQ 1 := (map_one φZQ).symm
        _ = c.sum fun mi r ↦ φZQ r * φZQ mi := by
            rw [← hc_sum, Finsupp.sum, map_sum]
            refine Finset.sum_congr rfl fun mi _ ↦ ?_; rw [smul_eq_mul, map_mul]
        _ = 0 := Finset.sum_eq_zero fun mi hmi ↦ by
            obtain ⟨v, hv⟩ := hc_supp hmi
            let ι : A →+* Q :=
              qHom.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[Z] B).toRingHom
            have hvQ : φZQ mi = @FreeAlgebra.lift ℤ (RazmyslovVar n) _ Q _
                (TwoSidedIdeal.Quotient.algebra M) (ι ∘ v) (razmyslovCentralPoly ℤ n) := by
              have hrl := (@ringHom_map_lift_int_local A Q (RazmyslovVar n) _ _
                (Ring.toIntAlgebra A) (TwoSidedIdeal.Quotient.algebra M) ι v
                (razmyslovCentralPoly ℤ n)).symm
              change qHom (algebraMap Z B mi) = _; rw [hrl, hv]
              have hmi_sm : mi.1 = mi • (1 : A) := (mul_one mi.1).symm
              change qHom ((algebraMap Z K mi) ⊗ₜ[Z] (1 : A)) = qHom ((1 : K) ⊗ₜ[Z] mi.1)
              rw [hmi_sm, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K,
                TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            have hv0 := hsat (ι ∘ v)
            rw [← mapRingHom_razmyslovCentralPoly (Int.castRingHom L),
              FreeAlgebra.lift_mapRingHom_intCast] at hv0
            rw [Subsingleton.elim (TwoSidedIdeal.Quotient.algebra M : Algebra ℤ Q)
              (Ring.toIntAlgebra Q)] at hvQ
            have hv0' : @FreeAlgebra.lift ℤ (RazmyslovVar n) _ Q _ (Ring.toIntAlgebra Q)
                (ι ∘ v) (razmyslovCentralPoly ℤ n) = 0 := by convert hv0
            change φZQ (c mi) * φZQ mi = 0; rw [hvQ, hv0', mul_zero]
    exact one_ne_zero hzero
  have hdeg_ge : n ≤ TauCeti.Algebra.deg L Q := by
    by_contra hlt
    exact hraz_not_sat (satisfiesPoly_razmyslovCentralPoly_of_deg_lt L Q (not_le.mp hlt))
  have halt_cent := isCentralPoly_altRazmyslovCentralPoly_of_isSimpleRing L Q
    (le_antisymm hdeg_le hdeg_ge)
  have halt_not_sat_K : ¬ Algebra.SatisfiesPoly K Q (altRazmyslovCentralPoly K n) := fun hsatK ↦
    halt_cent.2.2 fun v ↦ by
      rw [← mapRingHom_altRazmyslovCentralPoly (Int.castRingHom L),
        FreeAlgebra.lift_mapRingHom_intCast]
      have h0 := hsatK v
      rw [← mapRingHom_altRazmyslovCentralPoly (Int.castRingHom K),
        FreeAlgebra.lift_mapRingHom_intCast] at h0
      exact h0.trans rfl
  exact halt_not_sat_K (satisfiesPoly_altRazmyslov_of_map_eq_zero K Q qHom hq_surj hA fun x y w ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (hle (by rw [altRazmyslovCenterIdeal_def]; exact Ideal.subset_span ⟨x, y, w, rfl⟩)))

/-- For any ring `A` satisfying `SatisfiesMatrixMultilinearIdentities A n` (`n ≥ 1`), the
alternating Razmyslov central ideal equals the unit ideal if and only if the Razmyslov central
ideal equals the unit ideal. -/
theorem altRazmyslovCenterIdeal_eq_top_iff_razmyslovCenterIdeal_eq_top
    {A : Type u} [Ring A] {n : ℕ} (hn : 1 ≤ n)
    (hA : SatisfiesMatrixMultilinearIdentities A n) :
    altRazmyslovCenterIdeal A n = ⊤ ↔ razmyslovCenterIdeal A n = ⊤ :=
  ⟨fun h ↦ top_le_iff.mp (h ▸ altRazmyslovCenterIdeal_le_razmyslovCenterIdeal A n),
    fun h ↦ altRazmyslovCenterIdeal_eq_top_of_razmyslovCenterIdeal_eq_top hn hA h⟩

/-- **Artin–Procesi Characterization Theorem**: for any ring `A` with center `Z = Subring.center A`
and `n ≥ 1` satisfying `SatisfiesMatrixMultilinearIdentities A n`, the following are equivalent:
1. `A` is an Azumaya `Z`-algebra and every maximal fiber `(Z ⧸ 𝔪) ⊗[Z] A` has dimension `n ^ 2`;
2. `razmyslovCenterIdeal A n = ⊤`;
3. `altRazmyslovCenterIdeal A n = ⊤`. -/
theorem artinProcesi_tfae (A : Type u) [Ring A] {n : ℕ} (hn : 1 ≤ n)
    (hA : SatisfiesMatrixMultilinearIdentities A n) :
    List.TFAE
      [IsAzumaya (Subring.center A) A ∧
          ∀ (𝔪 : Ideal (Subring.center A)) [𝔪.IsMaximal],
            Module.finrank (Subring.center A ⧸ 𝔪)
              ((Subring.center A ⧸ 𝔪) ⊗[Subring.center A] A) = n ^ 2,
        razmyslovCenterIdeal A n = ⊤,
        altRazmyslovCenterIdeal A n = ⊤] := by
  tfae_have 1 → 2 := fun ⟨_, hdim⟩ ↦ razmyslovCenterIdeal_eq_top_of_azumaya hA hdim
  tfae_have 2 → 3 :=
    fun hraz ↦ altRazmyslovCenterIdeal_eq_top_of_razmyslovCenterIdeal_eq_top hn hA hraz
  tfae_have 3 → 1 := fun halt ↦ by
    let Z := Subring.center A; let e : (Z ⊗[Z] A) ≃ₐ[Z] A := Algebra.TensorProduct.lid Z A
    have _ : FaithfulSMul Z (Z ⊗[Z] A) := ⟨fun {z₁ z₂} h ↦ eq_of_smul_eq_smul (α := A) fun a ↦ by
      simpa [e] using congrArg e (h (1 ⊗ₜ[Z] a))⟩
    have hmap : Ideal.map (algebraMap Z Z) (altRazmyslovCenterIdeal A n) = ⊤ := by
      rw [Algebra.algebraMap_self, Ideal.map_id, halt]
    refine ⟨isAzumaya_of_altRazmyslovCenterIdeal_eq_top hn hA halt, fun 𝔪 _ ↦ ?_⟩
    have hmf := (maximal_fiber_central_simple_and_finrank hn hA Z hmap 𝔪).2.2
    let eM : ((Z ⧸ 𝔪) ⊗[Z] (Z ⊗[Z] A)) ≃ₐ[Z ⧸ 𝔪] ((Z ⧸ 𝔪) ⊗[Z] A) :=
      cancelBaseChangeAlgEquiv Z Z (Z ⧸ 𝔪) A
    rwa [← eM.toLinearEquiv.finrank_eq]
  tfae_finish

end ArtinProcesiMain

/-! ### 3. Single-Evaluation Free Azumaya Localization -/

section SingleEvaluationLocalization

/-- If `A` satisfies `SatisfiesMatrixMultilinearIdentities A n` (`n ≥ 1`) and
`c = altRazmyslovEval n x y w ∈ Subring.center A`, then `Localization.Away c ⊗[Subring.center A] A`
is a free `Localization.Away c`-module of rank `n ^ 2` with basis
`{1 ⊗ₜ x i}_{i : Fin (n ^ 2)}`. -/
theorem nonempty_basis_localizationAway_of_altRazmyslovEval {A : Type u} [Ring A] {n : ℕ}
    (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    let c : Subring.center A :=
      ⟨altRazmyslovEval n x y w,
        altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩
    let S := Localization.Away c
    ∃ b : Module.Basis (Fin (n ^ 2)) S (S ⊗[Subring.center A] A),
      ∀ i : Fin (n ^ 2), b i = (1 : S) ⊗ₜ[Subring.center A] x i := by
  classical
  let Z := Subring.center A
  let c : Z := ⟨altRazmyslovEval n x y w,
    altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩
  let S := Localization.Away c; let B := S ⊗[Z] A; let cInv : S := IsLocalization.Away.invSelf c
  have hcInv : cInv * algebraMap Z S c = 1 := by
    simpa [cInv, mul_comm] using IsLocalization.Away.mul_invSelf (S := S) c
  let vec : Fin (n ^ 2) → B := fun i ↦ (1 : S) ⊗ₜ[Z] x i
  let coord : Fin (n ^ 2) → B →ₗ[S] S :=
    fun j ↦ cInv • Module.Dual.baseChange S (altRazmyslovSlotLinearMap hA x y w j)
  have hsum : ∀ b : B, ∑ i : Fin (n ^ 2), coord i b • vec i = b := fun b ↦ by
    induction b using TensorProduct.inductionOn with
    | tmul t a =>
      have hinner : ∀ i : Fin (n ^ 2), coord i (t ⊗ₜ[Z] a) • vec i = (t * cInv) • ((1 : S) ⊗ₜ[Z]
          (altRazmyslovEval n (Function.update x i a) y w * x i)) := fun i ↦ by
        calc coord i (t ⊗ₜ[Z] a) • vec i
            = (Module.Dual.baseChange S (altRazmyslovSlotLinearMap hA x y w i) (t ⊗ₜ[Z] a)) •
                (cInv • ((1 : S) ⊗ₜ[Z] x i)) := by
              simp only [coord, vec, LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_comm]
          _ = (t * cInv) • ((1 : S) ⊗ₜ[Z]
                (altRazmyslovEval n (Function.update x i a) y w * x i)) :=
              baseChangeDual_smul_tmul _ t cInv a (x i)
      simp_rw [hinner, ← Finset.smul_sum]; rw [← TensorProduct.tmul_sum,
        ← altRazmyslov_cramer_of_satisfiesMatrixMultilinearIdentities hn hA a x y w]
      have h1 : (1 : S) ⊗ₜ[Z] (altRazmyslovEval n x y w * a) = c • ((1 : S) ⊗ₜ[Z] a) := by
        rw [← TensorProduct.tmul_smul]; rfl
      rw [h1, ← IsScalarTower.algebraMap_smul S (R := Z), smul_smul, mul_assoc, hcInv, mul_one,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add b₁ b₂ hb₁ hb₂ => simp_rw [map_add, add_smul, Finset.sum_add_distrib, hb₁, hb₂]
  let pdb : Module.ProjectiveDualBasis (Fin (n ^ 2)) S B :=
    Module.ProjectiveDualBasis.ofFintype vec coord hsum
  have hgram : pdb.gramMatrix = 1 := by
    ext i j; rw [Module.ProjectiveDualBasis.gramMatrix_def, Matrix.of_apply,
      Module.ProjectiveDualBasis.ofFintype_coord, Module.ProjectiveDualBasis.ofFintype_vec]
    change coord j (vec i) = (1 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) S) i j
    simp only [coord, vec, LinearMap.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one]
    by_cases hij : i = j
    · subst hij
      have hslot : altRazmyslovSlotLinearMap hA x y w i (x i) = c := Subtype.ext (by
        change altRazmyslovEval n (Function.update x i (x i)) y w = c.1
        rw [Function.update_eq_self])
      rw [hslot, hcInv]; simp
    · have h0 : altRazmyslovEval n (Function.update x j (x i)) y w = 0 :=
        altRazmyslovEval_eq_zero_of_eq (Ne.symm hij) (by simp [hij]) y w
      have hslot : altRazmyslovSlotLinearMap hA x y w j (x i) = 0 := Subtype.ext h0
      rw [hslot, map_zero, mul_zero]; simp [hij]
  refine ⟨pdb.basisOfGramMatrixEqOne hgram, fun i ↦ ?_⟩
  rw [Module.ProjectiveDualBasis.basisOfGramMatrixEqOne_apply,
    Module.ProjectiveDualBasis.ofFintype_vec]

/-- If `A` satisfies `SatisfiesMatrixMultilinearIdentities A n` (`n ≥ 1`) and
`c = altRazmyslovEval n x y w ∈ Subring.center A`, then `Localization.Away c ⊗[Subring.center A] A`
is an Azumaya `Localization.Away c`-algebra. -/
theorem isAzumaya_localizationAway_of_altRazmyslovEval {A : Type u} [Ring A] {n : ℕ}
    (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    let c : Subring.center A :=
      ⟨altRazmyslovEval n x y w,
        altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩
    IsAzumaya (Localization.Away c) (Localization.Away c ⊗[Subring.center A] A) := by
  let Z := Subring.center A
  let c : Z := ⟨altRazmyslovEval n x y w,
    altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w⟩
  let S := Localization.Away c
  have _ : Module.Flat Z S := Localization.flat (R := Z) (S := Z) (Submonoid.powers c)
  have _ : FaithfulSMul S (S ⊗[Z] A) := faithfulSMul_baseChange_of_flat S
  have hmem : c ∈ altRazmyslovCenterIdeal A n := by
    rw [altRazmyslovCenterIdeal_def]; exact Ideal.subset_span ⟨x, y, w, rfl⟩
  have hmap : Ideal.map (algebraMap Z S) (altRazmyslovCenterIdeal A n) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem)
      (IsLocalization.Away.algebraMap_isUnit c)
  exact isAzumaya_baseChange_of_altRazmyslovCenterIdeal_map_eq_top hn hA S hmap

end SingleEvaluationLocalization

/-! ### 4. The Azumaya Locus of a Prime PI-Ring -/

section AzumayaLocus

/-- The **Azumaya locus** of a ring `A` inside `PrimeSpectrum (Subring.center A)`: the set of prime
ideals `p` of `Subring.center A` for which `Localization.AtPrime p.asIdeal ⊗[Subring.center A] A`
is an Azumaya `Localization.AtPrime p.asIdeal`-algebra. -/
noncomputable def azumayaLocus (A : Type u) [Ring A] :
    Set (PrimeSpectrum (Subring.center A)) :=
  {p : PrimeSpectrum (Subring.center A) |
    IsAzumaya (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[Subring.center A] A)}

/-- Membership in `azumayaLocus A` unfolds to `IsAzumaya` of the localization at `p.asIdeal`. -/
theorem mem_azumayaLocus_iff {A : Type u} [Ring A] (p : PrimeSpectrum (Subring.center A)) :
    p ∈ azumayaLocus A ↔ IsAzumaya (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[Subring.center A] A) :=
  Iff.rfl

private lemma isAzumaya_of_ringEquiv_base {R S B : Type*} [CommRing R] [CommRing S] [Ring B]
    [Algebra R B] [Algebra S B] (e : R ≃+* S)
    (he : ∀ r : R, algebraMap S B (e r) = algebraMap R B r) [IsAzumaya R B] :
    IsAzumaya S B := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have _ : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun r ↦ (he r).symm
  have _ : IsAzumaya S (S ⊗[R] B) := IsAzumaya.baseChange S
  let fwd : (S ⊗[R] B) →ₐ[S] B :=
    Algebra.TensorProduct.lift (Algebra.ofId S B)
      { toRingHom := RingHom.id B, commutes' := fun _ ↦ rfl } fun s b ↦ by
        change algebraMap S B s * b = b * algebraMap S B s; exact Algebra.commutes s b
  let bwd : B →ₐ[S] (S ⊗[R] B) :=
    { toRingHom := (Algebra.TensorProduct.includeRight : B →ₐ[R] (S ⊗[R] B)).toRingHom
      commutes' := fun s ↦ by
        obtain ⟨r, rfl⟩ := e.surjective s
        have h1 : (1 : S) ⊗ₜ[R] (algebraMap R B r) = (1 : S) ⊗ₜ[R] (r • (1 : B)) := by
          rw [Algebra.smul_def, mul_one]
        change (1 : S) ⊗ₜ[R] (algebraMap S B (e r)) = (e r) ⊗ₜ[R] (1 : B)
        rw [he r, h1, ← TensorProduct.smul_tmul]
        change ((r : R) • (1 : S)) ⊗ₜ[R] (1 : B) = (e r) ⊗ₜ[R] (1 : B)
        rw [Algebra.smul_def, mul_one]; rfl }
  let eqv : (S ⊗[R] B) ≃ₐ[S] B := AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun b ↦ by simp [fwd, bwd])
    (Algebra.TensorProduct.ext (AlgHom.ext fun s ↦ by
      change bwd (fwd (s ⊗ₜ[R] (1 : B))) = s ⊗ₜ[R] (1 : B)
      have h1 : fwd (s ⊗ₜ[R] (1 : B)) = algebraMap S B s := by simp [fwd]
      rw [h1, bwd.commutes]; rfl) (AlgHom.ext fun b ↦ by simp [fwd, bwd]))
  exact IsAzumaya.of_AlgEquiv S (S ⊗[R] B) B eqv

private lemma localization_tensor_denom_clear {A : Type u} [Ring A]
    (M : Submonoid (Subring.center A))
    (S : Type v) [CommRing S] [Algebra (Subring.center A) S] [IsLocalization M S]
    (x : S ⊗[Subring.center A] A) :
    ∃ (m : M) (a : A),
      (algebraMap (Subring.center A) S m.1) • x = (1 : S) ⊗ₜ[Subring.center A] a := by
  let Z := Subring.center A
  have hpush : ∀ (r : Z) (a : A), (algebraMap Z S r) ⊗ₜ[Z] a = (1 : S) ⊗ₜ[Z] (r • a) :=
    fun r a ↦ by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    obtain ⟨⟨z, m⟩, hzm⟩ := IsLocalization.surj M s; refine ⟨m, z • a, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm (algebraMap Z S m.1), hzm, hpush]
  | add x₁ x₂ hx₁ hx₂ =>
    obtain ⟨m₁, a₁, h₁⟩ := hx₁; obtain ⟨m₂, a₂, h₂⟩ := hx₂
    refine ⟨m₁ * m₂, m₂.1 • a₁ + m₁.1 • a₂, ?_⟩; rw [smul_add, TensorProduct.tmul_add]
    have h1' : (algebraMap Z S (m₁ * m₂ : M).1) • x₁ = (1 : S) ⊗ₜ[Z] (m₂.1 • a₁) := by
      rw [Submonoid.coe_mul, map_mul, mul_comm, mul_smul, h₁, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, hpush]
    have h2' : (algebraMap Z S (m₁ * m₂ : M).1) • x₂ = (1 : S) ⊗ₜ[Z] (m₁.1 • a₂) := by
      rw [Submonoid.coe_mul, map_mul, mul_smul, h₂, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, hpush]
    rw [h1', h2']

private lemma map_center_localization_eq_center {A : Type u} [Ring A] [IsPrimeRing A]
    (M : Submonoid (Subring.center A)) (hM : M ≤ nonZeroDivisors (Subring.center A))
    (S : Type v) [CommRing S] [Algebra (Subring.center A) S] [IsLocalization M S] :
    ∃ e : S ≃+* Subring.center (S ⊗[Subring.center A] A),
      ∀ s : S, (e s).1 = algebraMap S (S ⊗[Subring.center A] A) s := by
  let Z := Subring.center A; let Q := IsPrimeRing.PosnerQuotient A
  let fF : S →+* FractionRing Z :=
    IsLocalization.lift (M := M) (g := algebraMap Z (FractionRing Z)) fun m ↦
      IsLocalization.map_units (FractionRing Z) ⟨m.1, hM m.2⟩
  let fQ : S →+* Q := (Subring.center Q).subtype.comp
    ((IsPrimeRing.centerPosnerQuotientRingEquivFractionRing A).symm.toRingHom.comp fF)
  have hfQ_alg : ∀ z : Z, fQ (algebraMap Z S z) = OreLocalization.numeratorRingHom z.1 := fun z ↦ by
    change ((IsPrimeRing.centerPosnerQuotientRingEquivFractionRing A).symm
      (fF (algebraMap Z S z))).1 = _
    rw [IsLocalization.lift_eq,
      IsPrimeRing.centerPosnerQuotientRingEquivFractionRing_symm_algebraMap]
  let fS_alg : S →ₐ[Z] Q := { fQ with commutes' := fun z ↦ hfQ_alg z }
  let fA_alg : A →ₐ[Z] Q :=
    { toRingHom := OreLocalization.numeratorRingHom, commutes' := fun _ ↦ rfl }
  let Φ : (S ⊗[Z] A) →ₐ[Z] Q := Algebra.TensorProduct.lift fS_alg fA_alg fun s a ↦ by
    change fQ s * OreLocalization.numeratorRingHom a = OreLocalization.numeratorRingHom a * fQ s
    exact (Subring.mem_center_iff.mp (Subtype.coe_prop _) (OreLocalization.numeratorRingHom a)).symm
  have _ : Module.Flat Z S := IsLocalization.flat S M
  have _ : FaithfulSMul S (S ⊗[Z] A) := faithfulSMul_baseChange_of_flat S
  let fwd : S →+* Subring.center (S ⊗[Z] A) :=
    (algebraMap S (S ⊗[Z] A)).codRestrict _ fun s ↦
      Subring.mem_center_iff.mpr fun b ↦ (Algebra.commutes s b).symm
  have hfwd_inj : Function.Injective fwd := fun _ _ h ↦
    FaithfulSMul.algebraMap_injective S (S ⊗[Z] A) (congrArg Subtype.val h)
  have hfwd_surj : Function.Surjective fwd := fun b ↦ by
    obtain ⟨m, a, ha⟩ := localization_tensor_denom_clear M S b.1
    have ha_center : a ∈ Z := Subring.mem_center_iff.mpr fun x ↦ by
      have hbx : ((algebraMap Z S m.1) • b.1) * ((1 : S) ⊗ₜ[Z] x) =
          ((1 : S) ⊗ₜ[Z] x) * ((algebraMap Z S m.1) • b.1) := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          Subring.mem_center_iff.mp b.2 ((1 : S) ⊗ₜ[Z] x)]
      rw [ha, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, ← sub_eq_zero, ← TensorProduct.tmul_sub] at hbx
      have hΦ := congrArg Φ hbx; simp only [Φ, fS_alg, fA_alg, map_zero] at hΦ
      have hΦ' : (OreLocalization.numeratorRingHom (a * x - x * a) : Q) =
          OreLocalization.numeratorRingHom 0 := by
        have h1 : Φ ((1 : S) ⊗ₜ[Z] (a * x - x * a)) =
            OreLocalization.numeratorRingHom (a * x - x * a) := by
          change fS_alg 1 * fA_alg (a * x - x * a) =
            OreLocalization.numeratorRingHom (a * x - x * a)
          rw [map_one, one_mul]; rfl
        rw [← h1, hΦ, map_zero]
      exact (sub_eq_zero.mp (IsPrimeRing.numeratorRingHom_centerNonZero_injective A hΦ')).symm
    obtain ⟨u, hu⟩ := IsLocalization.map_units S m
    refine ⟨(↑u⁻¹ : S) * algebraMap Z S ⟨a, ha_center⟩, Subtype.ext ?_⟩
    have h1a : (1 : S) ⊗ₜ[Z] a =
        algebraMap S (S ⊗[Z] A) (algebraMap Z S ⟨a, ha_center⟩) := by
      have hsm : (1 : S) ⊗ₜ[Z] a = (1 : S) ⊗ₜ[Z] ((⟨a, ha_center⟩ : Z) • (1 : A)) :=
        congrArg ((1 : S) ⊗ₜ[Z] ·) (mul_one a).symm
      change (1 : S) ⊗ₜ[Z] a = (algebraMap Z S ⟨a, ha_center⟩) ⊗ₜ[Z] (1 : A)
      rw [hsm, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    calc algebraMap S (S ⊗[Z] A) ((↑u⁻¹ : S) * algebraMap Z S ⟨a, ha_center⟩)
        = (↑u⁻¹ : S) • algebraMap S (S ⊗[Z] A) (algebraMap Z S ⟨a, ha_center⟩) := by
          rw [map_mul, Algebra.smul_def]
      _ = (↑u⁻¹ : S) • ((1 : S) ⊗ₜ[Z] a) := by rw [h1a]
      _ = (↑u⁻¹ : S) • ((↑u : S) • b.1) := by rw [← ha, hu]
      _ = b.1 := by rw [smul_smul, Units.inv_mul, one_smul]
  exact ⟨RingEquiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩, fun _ ↦ rfl⟩

private lemma isAzumaya_localization_of_razmyslovCenterIdeal_map_eq_top {A : Type u} [Ring A]
    [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (M : Submonoid (Subring.center A)) (hM : M ≤ nonZeroDivisors (Subring.center A))
    (S : Type v) [CommRing S] [Algebra (Subring.center A) S] [IsLocalization M S]
    (hmap : Ideal.map (algebraMap (Subring.center A) S)
      (razmyslovCenterIdeal A (Algebra.piDegree A)) = ⊤) :
    IsAzumaya S (S ⊗[Subring.center A] A) := by
  let Z := Subring.center A; let n := Algebra.piDegree A; let B := S ⊗[Z] A
  obtain ⟨hn, _, _, _, _⟩ := exists_monic_multilinear_satisfiesPoly_of_isPrimeRing (A := A)
  have hB_mat : SatisfiesMatrixMultilinearIdentities B n :=
    satisfiesMatrixMultilinearIdentities_baseChange
      (satisfiesMatrixMultilinearIdentities_of_isPrimeRing A)
  obtain ⟨e, he⟩ := map_center_localization_eq_center M hM S
  have hrazB : razmyslovCenterIdeal B n = ⊤ := by
    have hle : Ideal.map (e.toRingHom.comp (algebraMap Z S)) (razmyslovCenterIdeal A n) ≤
        razmyslovCenterIdeal B n := by
      rw [Ideal.map_le_iff_le_comap, razmyslovCenterIdeal_def, Ideal.span_le]
      rintro z ⟨v, hv⟩
      change z ∈ Ideal.comap (e.toRingHom.comp (algebraMap Z S)) (razmyslovCenterIdeal B n)
      rw [Ideal.mem_comap]
      let ι : A →+* B := (Algebra.TensorProduct.includeRight : A →ₐ[Z] B).toRingHom
      have hz_eq : (e.toRingHom.comp (algebraMap Z S)) z =
          ⟨@FreeAlgebra.lift ℤ (RazmyslovVar n) _ B _ (Ring.toIntAlgebra B) (ι ∘ v)
              (razmyslovCentralPoly ℤ n),
            razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities
              hB_mat _⟩ := Subtype.ext <| by
        have hrl := (@ringHom_map_lift_int_local A B (RazmyslovVar n) _ _
          (Ring.toIntAlgebra A) (Ring.toIntAlgebra B) ι v (razmyslovCentralPoly ℤ n)).symm
        dsimp only
        rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he, hrl, hv]
        change (algebraMap Z S z) ⊗ₜ[Z] (1 : A) = (1 : S) ⊗ₜ[Z] z.1
        rw [← mul_one (algebraMap Z S z), ← Algebra.smul_def, TensorProduct.smul_tmul]
        change (1 : S) ⊗ₜ[Z] (z • (1 : A)) = (1 : S) ⊗ₜ[Z] z.1
        rw [show z • (1 : A) = z.1 from mul_one z.1]
      have hz_mem : (e.toRingHom.comp (algebraMap Z S)) z ∈ razmyslovCenterIdeal B n := by
        rw [hz_eq, razmyslovCenterIdeal_def]; exact Ideal.subset_span ⟨ι ∘ v, rfl⟩
      exact hz_mem
    have hmap_top :
        Ideal.map (e.toRingHom.comp (algebraMap Z S)) (razmyslovCenterIdeal A n) = ⊤ := by
      rw [← Ideal.map_map, hmap, Ideal.map_top]
    exact top_le_iff.mp (hmap_top ▸ hle)
  have haltB : altRazmyslovCenterIdeal B n = ⊤ :=
    (altRazmyslovCenterIdeal_eq_top_iff_razmyslovCenterIdeal_eq_top hn hB_mat).mpr hrazB
  have _ : IsAzumaya (Subring.center B) B :=
    isAzumaya_of_altRazmyslovCenterIdeal_eq_top hn hB_mat haltB
  exact isAzumaya_of_ringEquiv_base e.symm fun c ↦ by
    have h1 := he (e.symm c); rw [e.apply_symm_apply] at h1; exact h1.symm

/-- For every nonzero element `c ∈ razmyslovCenterIdeal A (Algebra.piDegree A)` in a prime
`PI`-ring `A`, `Localization.Away c ⊗[Subring.center A] A` is an Azumaya
`Localization.Away c`-algebra. -/
theorem isAzumaya_localizationAway_of_mem_razmyslovCenterIdeal
    {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    {c : Subring.center A} (hc : c ∈ razmyslovCenterIdeal A (Algebra.piDegree A))
    (hc0 : c ≠ 0) :
    IsAzumaya (Localization.Away c) (Localization.Away c ⊗[Subring.center A] A) := by
  have hM : Submonoid.powers c ≤ nonZeroDivisors (Subring.center A) := by
    rintro s ⟨k, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hc0) k
  have hmap : Ideal.map (algebraMap (Subring.center A) (Localization.Away c))
      (razmyslovCenterIdeal A (Algebra.piDegree A)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hc)
      (IsLocalization.Away.algebraMap_isUnit c)
  exact isAzumaya_localization_of_razmyslovCenterIdeal_map_eq_top (Submonoid.powers c) hM
    (Localization.Away c) hmap

private noncomputable def fractionRingTensorEquivPosnerQuotient
    (A : Type u) [Ring A] [IsPrimeRing A]
    [Algebra (FractionRing (Subring.center A)) (IsPrimeRing.PosnerQuotient A)]
    (hfF_eq : ∀ f : FractionRing (Subring.center A),
      algebraMap (FractionRing (Subring.center A)) (IsPrimeRing.PosnerQuotient A) f =
        ((IsPrimeRing.centerPosnerQuotientRingEquivFractionRing A).symm f :
          IsPrimeRing.PosnerQuotient A)) :
    (FractionRing (Subring.center A) ⊗[Subring.center A] A) ≃ₐ[FractionRing (Subring.center A)]
      IsPrimeRing.PosnerQuotient A := by
  let Z := Subring.center A; let F := FractionRing Z; let Q := IsPrimeRing.PosnerQuotient A
  let eC : Subring.center Q ≃+* F := IsPrimeRing.centerPosnerQuotientRingEquivFractionRing A
  have hfF_alg : ∀ z : Z,
      algebraMap F Q (algebraMap Z F z) = OreLocalization.numeratorRingHom z.1 := fun z ↦ by
    rw [hfF_eq, IsPrimeRing.centerPosnerQuotientRingEquivFractionRing_symm_algebraMap]
  let _ : IsScalarTower Z F Q := ⟨fun z f q ↦ by
    rw [Algebra.smul_def (R := F), Algebra.smul_def (R := F), Algebra.smul_def (R := Z) (A := F),
      map_mul, mul_assoc, hfF_alg z]
    change algebraMap Z Q z * (algebraMap F Q f * q) = z • (algebraMap F Q f * q)
    rw [← Algebra.smul_def]⟩
  let fA_alg : A →ₐ[Z] Q :=
    { toRingHom := OreLocalization.numeratorRingHom, commutes' := fun _ ↦ rfl }
  let Φ : (F ⊗[Z] A) →ₐ[F] Q :=
    Algebra.TensorProduct.lift (Algebra.ofId F Q) fA_alg fun f a ↦ by
      rw [Algebra.ofId_apply, hfF_eq]
      exact (Subring.mem_center_iff.mp (Subtype.coe_prop (eC.symm f))
        (OreLocalization.numeratorRingHom a)).symm
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨m, a, ha⟩ := localization_tensor_denom_clear (nonZeroDivisors Z) F u
    have hΦa : Φ ((1 : F) ⊗ₜ[Z] a) = 0 := by rw [← ha, map_smul, hu, smul_zero]
    simp only [Φ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, fA_alg, AlgHom.coe_mk] at hΦa
    have hΦa' : OreLocalization.numeratorRingHom a = OreLocalization.numeratorRingHom 0 :=
      hΦa.trans (map_zero _).symm
    rw [IsPrimeRing.numeratorRingHom_centerNonZero_injective A hΦa', TensorProduct.tmul_zero] at ha
    have hm0 : algebraMap Z F m.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero m.2
      ((FaithfulSMul.algebraMap_injective Z F) (by simp [h0]))
    have hmu := congrArg ((algebraMap Z F m.1)⁻¹ • ·) ha
    simp only [smul_smul, smul_zero] at hmu
    change ((algebraMap Z F m.1)⁻¹ * algebraMap Z F m.1) • u = 0 at hmu
    rw [inv_mul_cancel₀ hm0, one_smul] at hmu; exact hmu
  have hsurj : Function.Surjective Φ := fun q ↦ by
    induction q using OreLocalization.ind with
    | c a s =>
      let sZ : Z := ⟨s.1, ((IsPrimeRing.mem_centerNonZero_iff A).mp s.2).1⟩
      have hs0 : sZ ≠ 0 := fun h ↦
        ((IsPrimeRing.mem_centerNonZero_iff A).mp s.2).2 (congrArg Subtype.val h)
      refine ⟨(algebraMap Z F sZ)⁻¹ ⊗ₜ[Z] a, ?_⟩
      simp only [Φ, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, fA_alg, AlgHom.coe_mk]
      have hinv : algebraMap F Q (algebraMap Z F sZ)⁻¹ * OreLocalization.numeratorRingHom s.1 =
          1 := by
        rw [← hfF_alg sZ, ← map_mul, inv_mul_cancel₀ (fun h ↦ hs0
          ((FaithfulSMul.algebraMap_injective Z F) (by simp [h]))), map_one]
      have h1 : (OreLocalization.numeratorRingHom s.1 : Q) * ((1 : A) /ₒ s) = 1 := by
        rw [OreLocalization.numeratorRingHom_apply]; exact OreLocalization.mul_inv s 1
      have h2 : ((1 : A) /ₒ s) * (OreLocalization.numeratorRingHom s.1 : Q) = 1 := by
        rw [OreLocalization.numeratorRingHom_apply]; exact OreLocalization.mul_inv 1 s
      have hinv_eq : algebraMap F Q (algebraMap Z F sZ)⁻¹ = (1 : A) /ₒ s := by
        rw [← mul_one (algebraMap F Q (algebraMap Z F sZ)⁻¹), ← h1, ← mul_assoc, hinv, one_mul]
      have hc : (OreLocalization.numeratorRingHom s.1 : Q) * (a /ₒ 1) =
          (a /ₒ 1) * OreLocalization.numeratorRingHom s.1 :=
        (Subring.mem_center_iff.mp (OreLocalization.numeratorRingHom_mem_center
          ((IsPrimeRing.mem_centerNonZero_iff A).mp s.2).1) (a /ₒ 1)).symm
      have hcomm : (1 : A) /ₒ s * (a /ₒ 1) = (a /ₒ 1) * ((1 : A) /ₒ s) := by
        rw [← mul_one ((1 : A) /ₒ s * (a /ₒ 1)), ← h1, mul_assoc ((1 : A) /ₒ s),
          ← mul_assoc (a /ₒ 1), ← hc, ← mul_assoc ((1 : A) /ₒ s),
          ← mul_assoc ((1 : A) /ₒ s), h2, one_mul]
      rw [hinv_eq, OreLocalization.numeratorRingHom_apply, hcomm,
        OreLocalization.oreDiv_mul_char a 1 1 s a s
          (Subring.mem_center_iff.mp ((IsPrimeRing.mem_centerNonZero_iff A).mp s.2).1 a).symm]
      simp
  exact AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩

private lemma finrank_eq_of_ringEquiv_center {F L Q : Type*} [Field F] [Field L] [Ring Q]
    [Algebra F Q] [Algebra L Q] (e : L ≃+* F)
    (he : ∀ l : L, algebraMap F Q (e l) = algebraMap L Q l) [FiniteDimensional L Q] :
    Module.finrank F Q = Module.finrank L Q := by
  let b := Module.finBasis L Q; let d := Module.finrank L Q
  let g : Q ≃ₗ[F] (Fin d → F) :=
    { toFun := fun q i ↦ e (b.repr q i)
      invFun := fun v ↦ ∑ i : Fin d, e.symm (v i) • b i
      left_inv := fun q ↦ by simp only [e.symm_apply_apply]; exact b.sum_repr q
      right_inv := fun v ↦ by ext i; simp [Finsupp.single_apply]
      map_add' := fun q₁ q₂ ↦ by ext i; simp [map_add]
      map_smul' := fun f q ↦ by
        ext i
        have hsm : f • q = e.symm f • q := by
          rw [Algebra.smul_def, Algebra.smul_def, ← he (e.symm f), e.apply_symm_apply]
        rw [RingHom.id_apply, hsm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          map_mul, e.apply_symm_apply, Pi.smul_apply, smul_eq_mul] }
  rw [g.finrank_eq, Module.finrank_fin_fun]

private lemma fiber_residueField_central_simple_deg_eq {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (p : PrimeSpectrum (Subring.center A)) (hp : p ∈ azumayaLocus A) :
    let K := IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)
    IsAzumaya K (K ⊗[Subring.center A] A) ∧
      TauCeti.Algebra.deg K (K ⊗[Subring.center A] A) = Algebra.piDegree A := by
  let Z := Subring.center A; let Zp := Localization.AtPrime p.asIdeal; let Bp := Zp ⊗[Z] A
  have _ : IsAzumaya Zp Bp := hp; have _ : Module.Finite Zp Bp := inferInstance
  have _ : Module.Free Zp Bp := Module.free_of_flat_of_isLocalRing
  let F := FractionRing Z
  have hM : p.asIdeal.primeCompl ≤ nonZeroDivisors Z := fun s hs ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs (h0 ▸ p.asIdeal.zero_mem)
  let _ : Algebra Zp F := (IsLocalization.lift (M := p.asIdeal.primeCompl)
    (g := algebraMap Z F) fun m ↦ IsLocalization.map_units F ⟨m.1, hM m.2⟩).toAlgebra
  let _ : IsScalarTower Z Zp F := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change algebraMap Z F z = IsLocalization.lift _ (algebraMap Z Zp z); rw [IsLocalization.lift_eq]
  let Q := IsPrimeRing.PosnerQuotient A
  let eC : Subring.center Q ≃+* F := IsPrimeRing.centerPosnerQuotientRingEquivFractionRing A
  have hpos := IsPrimeRing.posner_theorem (A := A)
  let _ : Field (Subring.center Q) := IsPrimeRing.isField_center_posnerQuotient.toField
  let _ : Algebra F Q := RingHom.toAlgebra' ((Subring.center Q).subtype.comp eC.symm.toRingHom)
    fun r q ↦ (Subring.mem_center_iff.mp (Subtype.coe_prop (eC.symm r)) q).symm
  have _ : FiniteDimensional (Subring.center Q) Q := hpos.2.1
  have hfin_Q_F : Module.finrank F Q = (Algebra.piDegree A) ^ 2 := by
    rw [finrank_eq_of_ringEquiv_center eC (fun l ↦ by
      change (eC.symm (eC l)).1 = l.1; rw [eC.symm_apply_apply]), hpos.2.2.2.2.2]
  let eFp : (F ⊗[Zp] Bp) ≃ₐ[F] Q :=
    (cancelBaseChangeAlgEquiv Z Zp F A).trans (fractionRingTensorEquivPosnerQuotient A fun _ ↦ rfl)
  have hfin_Bp : Module.finrank Zp Bp = (Algebra.piDegree A) ^ 2 := by
    rw [← Module.finrank_baseChange (R := F) (S := Zp) (M' := Bp),
      eFp.toLinearEquiv.finrank_eq, hfin_Q_F]
  let K := IsLocalRing.ResidueField Zp
  have _ : IsAzumaya K (K ⊗[Zp] Bp) := IsAzumaya.baseChange K
  let eK : (K ⊗[Zp] Bp) ≃ₐ[K] (K ⊗[Z] A) := cancelBaseChangeAlgEquiv Z Zp K A
  have hAzK : IsAzumaya K (K ⊗[Z] A) := IsAzumaya.of_AlgEquiv K (K ⊗[Zp] Bp) (K ⊗[Z] A) eK
  have _ : IsSimpleRing (K ⊗[Z] A) :=
    (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := K ⊗[Z] A)).mpr (Field.toIsField K)
  have hfin_BK : Module.finrank K (K ⊗[Z] A) = (Algebra.piDegree A) ^ 2 := by
    rw [← eK.toLinearEquiv.finrank_eq, Module.finrank_baseChange, hfin_Bp]
  have hsq : TauCeti.Algebra.deg K (K ⊗[Z] A) ^ 2 = (Algebra.piDegree A) ^ 2 := by
    rw [TauCeti.Algebra.deg_sq K (K ⊗[Z] A), hfin_BK]
  exact ⟨hAzK, Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq⟩

/-- For a prime `PI`-ring `A` of PI-degree `n` with center `Z = Subring.center A`, a prime ideal
`p : PrimeSpectrum Z` lies in `azumayaLocus A` if and only if
`¬ razmyslovCenterIdeal A n ≤ p.asIdeal`. -/
theorem mem_azumayaLocus_iff_not_le_razmyslovCenterIdeal {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (p : PrimeSpectrum (Subring.center A)) :
    p ∈ azumayaLocus A ↔ ¬ razmyslovCenterIdeal A (Algebra.piDegree A) ≤ p.asIdeal := by
  let Z := Subring.center A; let n := Algebra.piDegree A; constructor
  · intro hp hle
    let Zp := Localization.AtPrime p.asIdeal; let K := IsLocalRing.ResidueField Zp
    obtain ⟨_, hdeg⟩ := fiber_residueField_central_simple_deg_eq p hp
    have _ : IsSimpleRing (K ⊗[Z] A) :=
      (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := K ⊗[Z] A)).mpr (Field.toIsField K)
    have hcent := isCentralPoly_razmyslovCentralPoly_of_isSimpleRing K (K ⊗[Z] A) hdeg
    exact hcent.2.2 (satisfiesPoly_razmyslov_of_map_eq_zero K
      (satisfiesMatrixMultilinearIdentities_of_isPrimeRing A) fun v ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff Zp p.asIdeal _).mpr
            (hle (by rw [razmyslovCenterIdeal_def]; exact Ideal.subset_span ⟨v, rfl⟩))))
  · intro hnotle
    obtain ⟨c, hc_mem, hc_not_p⟩ : ∃ c ∈ razmyslovCenterIdeal A n, c ∉ p.asIdeal := by
      by_contra hno; push Not at hno; exact hnotle hno
    have hM : p.asIdeal.primeCompl ≤ nonZeroDivisors Z := fun s hs ↦
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs (h0 ▸ p.asIdeal.zero_mem)
    have hmap : Ideal.map (algebraMap Z (Localization.AtPrime p.asIdeal))
        (razmyslovCenterIdeal A n) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hc_mem)
        ((IsLocalization.AtPrime.isUnit_to_map_iff _ p.asIdeal c).mpr hc_not_p)
    exact isAzumaya_localization_of_razmyslovCenterIdeal_map_eq_top p.asIdeal.primeCompl hM _ hmap

/-- For a prime `PI`-ring `A` of PI-degree `n` with center `Z = Subring.center A`, a prime ideal
`p : PrimeSpectrum Z` lies in `azumayaLocus A` if and only if
`¬ altRazmyslovCenterIdeal A n ≤ p.asIdeal`. -/
theorem mem_azumayaLocus_iff_not_le_altRazmyslovCenterIdeal {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (p : PrimeSpectrum (Subring.center A)) :
    p ∈ azumayaLocus A ↔ ¬ altRazmyslovCenterIdeal A (Algebra.piDegree A) ≤ p.asIdeal := by
  let Z := Subring.center A; let n := Algebra.piDegree A; constructor
  · intro hp hle
    let Zp := Localization.AtPrime p.asIdeal; let K := IsLocalRing.ResidueField Zp
    obtain ⟨_, hdeg⟩ := fiber_residueField_central_simple_deg_eq p hp
    have _ : IsSimpleRing (K ⊗[Z] A) :=
      (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := K ⊗[Z] A)).mpr (Field.toIsField K)
    have hcent := isCentralPoly_altRazmyslovCentralPoly_of_isSimpleRing K (K ⊗[Z] A) hdeg
    exact hcent.2.2 (satisfiesPoly_altRazmyslov_of_map_eq_zero K (K ⊗[Z] A)
      (AlgHom.id K _) Function.surjective_id
      (satisfiesMatrixMultilinearIdentities_of_isPrimeRing A) fun x y w ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff Zp p.asIdeal _).mpr
            (hle (by rw [altRazmyslovCenterIdeal_def]; exact Ideal.subset_span ⟨x, y, w, rfl⟩))))
  · intro hnotle; exact (mem_azumayaLocus_iff_not_le_razmyslovCenterIdeal p).mpr fun hle ↦
      hnotle ((altRazmyslovCenterIdeal_le_razmyslovCenterIdeal A n).trans hle)

/-- `azumayaLocus A` is the Zariski open complement `(PrimeSpectrum.zeroLocus I)ᶜ` of the
Razmyslov central ideal `I = razmyslovCenterIdeal A (Algebra.piDegree A)`. -/
theorem azumayaLocus_eq_compl_zeroLocus (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    azumayaLocus A = (PrimeSpectrum.zeroLocus
      (razmyslovCenterIdeal A (Algebra.piDegree A) : Set (Subring.center A)))ᶜ := by
  ext p; rw [mem_azumayaLocus_iff_not_le_razmyslovCenterIdeal, Set.mem_compl_iff,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]

/-- The Azumaya locus of any prime `PI`-ring is Zariski open in `PrimeSpectrum (Subring.center A)`.
-/
theorem isOpen_azumayaLocus (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    IsOpen (azumayaLocus A) := by
  rw [azumayaLocus_eq_compl_zeroLocus]; exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- The Azumaya locus of any prime `PI`-ring is nonempty (containing the zero prime ideal `⊥`). -/
theorem azumayaLocus_nonempty (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    (azumayaLocus A).Nonempty := by
  let _ : IsDomain (Subring.center A) := IsPrimeRing.instIsDomainCenter A
  let p0 : PrimeSpectrum (Subring.center A) := ⟨⊥, Ideal.isPrime_bot⟩
  exact ⟨p0, (mem_azumayaLocus_iff_not_le_razmyslovCenterIdeal p0).mpr fun hle ↦
    razmyslovCenterIdeal_ne_bot_of_isPrimeRing A (le_bot_iff.mp hle)⟩

end AzumayaLocus
/-! ### 5. Concrete Non-Degenerate Witness -/
example : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) ∧ Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
    IsOpen (azumayaLocus (Matrix (Fin 2) (Fin 2) ℤ)) ∧
    (azumayaLocus (Matrix (Fin 2) (Fin 2) ℤ)).Nonempty := by
  have _ : IsPrimeRing ℤ := Int.isPrimeRing
  have _ : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) := matrix_isPrimeRing_iff.mpr inferInstance
  have hpi : Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) ℤ) := by
    have h1 : 1 ≤ Algebra.minPIDegree (Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [Matrix.minPIDegree_and_piDegree_fin_two_int.1]; omega
    obtain ⟨_, _, f, hf_m, _, hsat⟩ :=
      Algebra.mem_monicPIDegreeSet_iff.mp (Algebra.minPIDegree_mem_of_one_le h1)
    rw [Subsingleton.elim (Matrix.instAlgebra : Algebra ℤ (Matrix (Fin 2) (Fin 2) ℤ))
      (Ring.toIntAlgebra _)]
    exact @Algebra.IsPI.of_satisfiesPoly_fin ℤ _ _ _ (Ring.toIntAlgebra _) _ f
      hf_m.hasUnitWordCoeff hsat
  exact ⟨inferInstance, hpi, @isOpen_azumayaLocus _ _ _ hpi, @azumayaLocus_nonempty _ _ _ hpi⟩
end PaperLib.RingTheory.PolynomialIdentity
