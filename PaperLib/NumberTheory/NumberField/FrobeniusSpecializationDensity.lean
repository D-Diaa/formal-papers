module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.RingTheory.Frobenius
public import PaperLib.NumberTheory.NumberField.RegularSpecialization
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Discriminant
import PaperLib.FieldTheory.Galois.BertiniNoether
import PaperLib.FieldTheory.Galois.BivariateSpecialization
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldChebotarev
import PaperLib.NumberTheory.FunctionField.ReductionChebotarev
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Canonical Specialization Galois Equivariance and Mod-`p` Frobenius Density

This module establishes the core mod-`p` Frobenius specialization density theorem for integral
monic regular Galois models `f : (ℤ[X])[X]` for nontrivial groups `G` over `ℚ`: there exists a
canonical family `e` of Galois identifications and a threshold `lam : ℕ` such that for every
prime `p ≥ lam` and every conjugacy class `cg : ConjClasses G`, at least `p / (2 * |G|)` residue
classes `a : ZMod p` force every specialization `t₀ ≡ a (mod p)` with `HasGaloisSpecialization`
to be unramified at `p` with Frobenius conjugacy class `cg` under `e`.

## Main results

* `PaperLib.discr_dvd_pow_of_bezout`: discriminant divisibility from an integral Bézout identity.
* `PaperLib.notMem_ramifiedPrimes_of_not_dvd_discr`: primes not dividing `NumberField.discr E`
  are unramified in `E / ℚ`.
* `PaperLib.exists_canonical_galoisEquiv_and_modp_frobenius_density`: canonical Galois
  identification `e` together with the uniform `p / (2 * |G|)` mod-`p` Frobenius density lower
  bound via Bertini–Noether reduction and explicit function-field Chebotarev.

## References

* P. Dèbes (2017), "On the Malle conjecture and the self-twisted cover", *Israel J. Math.*
  **218**, no. 1, 101–131, Theorem 1.3 (DOI: `10.1007/s11856-017-1461-7`).
* J.-P. Serre (2008), *Topics in Galois Theory*, 2nd ed., Research Notes in Mathematics **1**,
  A K Peters/CRC Press (eBook 2011; DOI: `10.1201/b10588`), Ch. 3.
* S. D. Cohen (1981), "The distribution of Galois groups and Hilbert's irreducibility theorem",
  *Proc. London Math. Soc.* (3) **43**, no. 2, 227–250 (DOI: `10.1112/plms/s3-43.2.227`).
-/

public section

open Finset IsDedekindDomain NumberField Polynomial TauCeti
open scoped BigOperators IntermediateField NumberField

namespace PaperLib

/-! ### 1. Discriminant Divisibility and Unramifiedness -/

section DiscriminantUnramified

private lemma discr_dvd_of_basis_isIntegral {E : Type*} [Field E] [NumberField E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ E)
    (hb : ∀ i, IsIntegral ℤ (b i)) {z : ℤ} (hz : Algebra.discr ℚ (b : ι → E) = (z : ℚ)) :
    NumberField.discr E ∣ z := by
  classical
  set c := NumberField.integralBasis E with hc
  obtain ⟨e, -⟩ : ∃ _ : Module.Free.ChooseBasisIndex ℤ (𝓞 E) ≃ ι, True := by
    refine ⟨Fintype.equivOfCardEq ?_, trivial⟩
    rw [← Module.finrank_eq_card_basis c, ← Module.finrank_eq_card_basis b]
  set P : Matrix ι ι ℚ := (c.reindex e).toMatrix b with hPdef
  have hdiscc : Algebra.discr ℚ (c.reindex e) = (NumberField.discr E : ℚ) := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, hc, NumberField.coe_discr]
  have hP : Algebra.discr ℚ b = P.det ^ 2 * (NumberField.discr E : ℚ) := by
    rw [← hdiscc]
    convert Algebra.discr_of_matrix_vecMul (c.reindex e) P using 2
    convert (Module.Basis.toMatrix_map_vecMul (c.reindex e) b).symm using 1
  obtain ⟨d, hd⟩ : ∃ d : ℤ, P.det = (d : ℚ) := by
    have hP_int : ∀ i j, ∃ w : ℤ, P i j = (w : ℚ) := by
      intro i j
      obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, b j = algebraMap (𝓞 E) E y := ⟨⟨b j, hb j⟩, rfl⟩
      refine ⟨(NumberField.RingOfIntegers.basis E).repr y (e.symm i), ?_⟩
      rw [hPdef, Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, hc, hy]
      simp
    choose f hf using hP_int
    exact ⟨(Matrix.of f).det, by simp [hf, Matrix.det_apply']⟩
  have hq : ((d ^ 2 * NumberField.discr E : ℤ) : ℚ) = (z : ℚ) := by
    push_cast
    rw [← hd, ← hP, hz]
  exact ⟨d ^ 2, by rw [mul_comm]; exact (Int.cast_injective hq).symm⟩

/-- If `E = ℚ(β₀)` with `minpoly ℚ β₀ = g₀.map (algebraMap ℤ ℚ)` for monic `g₀ : ℤ[X]` satisfying
an integral Bézout identity `A * g₀ + B * g₀' = C Δ`, then `NumberField.discr E ∣ Δ ^ g₀.natDegree`.
-/
theorem discr_dvd_pow_of_bezout {E : Type*} [Field E] [NumberField E]
    {g₀ A B : ℤ[X]} {Δ : ℤ} (hg₀ : g₀.Monic) (hbez : A * g₀ + B * derivative g₀ = C Δ)
    {β₀ : E} (hmin : minpoly ℚ β₀ = g₀.map (algebraMap ℤ ℚ)) (htop : ℚ⟮β₀⟯ = ⊤) :
    NumberField.discr E ∣ Δ ^ g₀.natDegree := by
  have hβ_intZ : IsIntegral ℤ β₀ := by
    refine ⟨g₀, hg₀, ?_⟩
    have h0 := minpoly.aeval ℚ β₀
    rwa [hmin, Polynomial.aeval_map_algebraMap] at h0
  have hβ_intQ : IsIntegral ℚ β₀ := hβ_intZ.tower_top
  let pb₀ := IntermediateField.adjoin.powerBasis hβ_intQ
  let eTop : ℚ⟮β₀⟯ ≃ₐ[ℚ] E :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let pb : PowerBasis ℚ E := pb₀.map eTop
  have hpb_gen : pb.gen = β₀ := by
    change eTop pb₀.gen = β₀
    simp [eTop, pb₀, IntermediateField.adjoin.powerBasis_gen]
  have hpb_dim : pb.dim = g₀.natDegree := by
    change pb₀.dim = g₀.natDegree
    rw [IntermediateField.adjoin.powerBasis_dim, hmin, hg₀.natDegree_map]
  have hpb_int : ∀ i : Fin pb.dim, IsIntegral ℤ (pb.basis i) := fun i ↦ by
    rw [PowerBasis.basis_eq_pow, hpb_gen]
    exact hβ_intZ.pow _
  let β_int : 𝓞 E := ⟨β₀, hβ_intZ⟩
  let g'_int : 𝓞 E := Polynomial.aeval β_int (derivative g₀)
  let B_int : 𝓞 E := Polynomial.aeval β_int B
  have hβ_root_int : Polynomial.aeval β_int g₀ = 0 := by
    apply Subtype.ext
    change algebraMap (𝓞 E) E (Polynomial.aeval β_int g₀) = 0
    have hval := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 E) E) β_int g₀
    have h0 := minpoly.aeval ℚ β₀
    rw [hmin, Polynomial.aeval_map_algebraMap] at h0
    exact hval.symm.trans h0
  have hprod_int : B_int * g'_int = algebraMap ℤ (𝓞 E) Δ := by
    have h1 := congrArg (Polynomial.aeval β_int) hbez
    rw [map_add, map_mul, map_mul, hβ_root_int, mul_zero, zero_add, Polynomial.aeval_C] at h1
    exact h1
  have hnorm_dvd : Algebra.norm ℤ g'_int ∣ Δ ^ g₀.natDegree := by
    have h1 := congrArg (Algebra.norm ℤ) hprod_int
    rw [map_mul, Algebra.norm_algebraMap] at h1
    have hrank : Module.finrank ℤ (𝓞 E) = g₀.natDegree := by
      rw [NumberField.RingOfIntegers.rank, PowerBasis.finrank pb, hpb_dim]
    rw [hrank] at h1
    exact ⟨Algebra.norm ℤ B_int, by rw [mul_comm, h1]⟩
  have hnorm_coe :
      Algebra.norm ℚ (Polynomial.aeval β₀ (derivative (minpoly ℚ β₀))) =
        ((Algebra.norm ℤ g'_int : ℤ) : ℚ) := by
    have hval_g' : (algebraMap (𝓞 E) E) g'_int =
        Polynomial.aeval β₀ (derivative (minpoly ℚ β₀)) := by
      rw [hmin, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 E) E) β_int
        (derivative g₀)).symm
    rw [← hval_g', Algebra.coe_norm_int]
  have hdiscr_eq :
      Algebra.discr ℚ (pb.basis : Fin pb.dim → E) =
        (((-1 : ℤ) ^ (pb.dim * (pb.dim - 1) / 2) * Algebra.norm ℤ g'_int : ℤ) : ℚ) := by
    rw [Algebra.discr_powerBasis_eq_norm ℚ pb, hpb_gen, hnorm_coe, PowerBasis.finrank pb]
    push_cast; rfl
  have hdvd1 := discr_dvd_of_basis_isIntegral pb.basis hpb_int hdiscr_eq
  exact ((isUnit_one.neg.pow _).dvd_mul_left.mp hdvd1).trans hnorm_dvd

/-- If a rational prime `p` does not divide `NumberField.discr E`, then any prime `𝔭` of `𝓞 ℚ`
of absolute norm `p` is unramified in `E / ℚ`. -/
theorem notMem_ramifiedPrimes_of_not_dvd_discr {E : Type*} [Field E] [NumberField E]
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ ((p : ℤ) ∣ NumberField.discr E))
    (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (h𝔭norm : Ideal.absNorm 𝔭.asIdeal = p) :
    𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ E := by
  rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not]
  intro Q hQprime hQlo
  have hQloℤ : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
    have h1 := Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 Q; rwa [h𝔭norm] at h1
  have hQmax : Q.IsMaximal :=
    hQprime.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q)
  have hurZ : Algebra.IsUnramifiedAt ℤ Q :=
    (NumberField.not_dvd_discr_iff_forall_liesOver E (𝓞 E)
      (Nat.prime_iff_prime_int.mp hp)).mp hndvd Q hQmax hQloℤ
  have hramQ : Q.ramificationIdx (𝓞 ℚ) = 1 := by
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int, Ideal.ramificationIdx_eq_one_iff.mpr hurZ]
  exact Ideal.ramificationIdx_eq_one_iff.mp hramQ

end DiscriminantUnramified

/-! ### 2. Polynomial Composition, Factorization, Power-Basis Action, and Residue Matching -/

section AlgebraicHelpers

private lemma isConj_map_monoidHom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {a b : G₁} (h : IsConj a b) (f : G₁ →* G₂) : IsConj (f a) (f b) := by
  rcases isConj_iff.mp h with ⟨c, hc⟩
  exact isConj_iff.mpr ⟨f c, by rw [← map_inv, ← map_mul, ← map_mul, hc]⟩

private lemma aeval_bivariateToRatFunc_eq_eval₂ {k R : Type*} [Field k] [CommSemiring R]
    [Algebra (RatFunc k) R] (x : R) (H : k[X][X]) :
    Polynomial.aeval x (bivariateToRatFunc H) =
      Polynomial.eval₂ ((algebraMap (RatFunc k) R).comp (algebraMap k[X] (RatFunc k))) x H := by
  rw [Polynomial.aeval_def, bivariateToRatFunc_def, Polynomial.eval₂_map]

private lemma aeval_genericRatFunc_eq_eval₂ {R : Type*} [CommSemiring R]
    [Algebra (RatFunc ℚ) R] (x : R) (H : (ℤ[X])[X]) :
    Polynomial.aeval x (genericRatFunc H) =
      Polynomial.eval₂ ((algebraMap (RatFunc ℚ) R).comp intPolyToRatFunc) x H := by
  rw [Polynomial.aeval_def, genericRatFunc_def, Polynomial.eval₂_map, intPolyToRatFunc_def]

private noncomputable def compPoly {Γ : Type*} (D₁ : ℤ[X]) (P : Γ → (ℤ[X])[X])
    (σ τ : Γ) : (ℤ[X])[X] :=
  ∑ i ∈ Finset.range ((P σ).natDegree + 1),
    C (D₁ ^ ((P σ).natDegree - i) * (P σ).coeff i) * (P τ) ^ i

private lemma eval_compPoly_field {Γ : Type*} {F : Type*} [Field F]
    (D₁ : ℤ[X]) (P : Γ → (ℤ[X])[X]) (σ τ : Γ) (ψ : ℤ[X] →+* F)
    (hd₁ : ψ D₁ ≠ 0) (y : F) :
    Polynomial.eval y ((compPoly D₁ P σ τ).map ψ) =
      (ψ D₁) ^ (P σ).natDegree *
        Polynomial.eval (Polynomial.eval y ((P τ).map ψ) / ψ D₁) ((P σ).map ψ) := by
  let d : ℕ := (P σ).natDegree
  have hdeg_le : ((P σ).map ψ).natDegree ≤ d := Polynomial.natDegree_map_le
  rw [compPoly, Polynomial.map_sum]
  change Polynomial.evalRingHom y _ = _
  rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.eval_C, map_mul, map_pow, Polynomial.coeff_map, div_pow]
  have hpow : (ψ D₁) ^ (d - i) * (ψ D₁) ^ i = (ψ D₁) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  have hne : (ψ D₁) ^ i ≠ 0 := pow_ne_zero i hd₁
  calc (ψ D₁) ^ (d - i) * ψ ((P σ).coeff i) * Polynomial.eval y ((P τ).map ψ) ^ i
      = ((ψ D₁) ^ (d - i) * (ψ D₁) ^ i) *
          (ψ ((P σ).coeff i) * (Polynomial.eval y ((P τ).map ψ) ^ i / (ψ D₁) ^ i)) := by
          field_simp [hne]
    _ = (ψ D₁) ^ d *
          (ψ ((P σ).coeff i) * (Polynomial.eval y ((P τ).map ψ) ^ i / (ψ D₁) ^ i)) := by
          rw [hpow]

private lemma map_eq_prod_and_inj_of_dvd_gProd {Γ : Type*} [Fintype Γ] {F : Type*} [Field F]
    {g : (ℤ[X])[X]} {D₁ : ℤ[X]} {P : Γ → (ℤ[X])[X]}
    (hN_eq : g.natDegree = Fintype.card Γ)
    (hdvd_gProd : ∀ k : ℕ, g ∣ (C (D₁ ^ g.natDegree * g.coeff k) -
      (∏ σ : Γ, (C (C D₁) * X - C (P σ))).coeff k))
    (ψ : ℤ[X] →+* F) (hd₁ : ψ D₁ ≠ 0) {y : F}
    (hy_root : Polynomial.eval y (g.map ψ) = 0) :
    g.map ψ = ∏ σ : Γ, (X - C (Polynomial.eval y ((P σ).map ψ) / ψ D₁)) := by
  let ev_y : (ℤ[X])[X] →+* F := Polynomial.eval₂RingHom ψ y
  let gProdY : ((ℤ[X])[X])[X] := ∏ σ : Γ, (C (C D₁) * X - C (P σ))
  have hev_dvd : ∀ H : (ℤ[X])[X], g ∣ H → Polynomial.eval y (H.map ψ) = 0 := by
    rintro H ⟨Q, rfl⟩
    rw [Polynomial.map_mul, Polynomial.eval_mul, hy_root, zero_mul]
  have h1 : gProdY.map ev_y = C ((ψ D₁) ^ g.natDegree) * (g.map ψ) := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h0 := hev_dvd _ (hdvd_gProd k)
    rw [Polynomial.map_sub, Polynomial.eval_sub, sub_eq_zero,
      Polynomial.map_C, Polynomial.eval_C, map_mul, map_pow] at h0
    have hev_k : ev_y (gProdY.coeff k) = Polynomial.eval y ((gProdY.coeff k).map ψ) := by
      simp [ev_y, Polynomial.eval_map]
    rw [hev_k]
    exact h0.symm
  have h2 : gProdY.map ev_y =
      C ((ψ D₁) ^ g.natDegree) *
        ∏ σ : Γ, (X - C (Polynomial.eval y ((P σ).map ψ) / ψ D₁)) := by
    simp only [gProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    have hfac : ∀ σ : Γ, C (ev_y (C D₁)) * X - C (ev_y (P σ)) =
        C (ψ D₁) * (X - C (Polynomial.eval y ((P σ).map ψ) / ψ D₁)) := fun σ ↦ by
      have hc : ev_y (C D₁) = ψ D₁ := by simp [ev_y]
      have hp : ev_y (P σ) = Polynomial.eval y ((P σ).map ψ) := by simp [ev_y, Polynomial.eval_map]
      rw [hc, hp, mul_sub, ← map_mul, mul_div_cancel₀ _ hd₁]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← map_pow, hN_eq]
  have hC_ne : (C ((ψ D₁) ^ g.natDegree) : Polynomial F) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ hd₁)
  exact mul_left_cancel₀ hC_ne (h1.symm.trans h2)

private lemma injective_of_separable_prod {Γ : Type*} [Fintype Γ] {F : Type*} [Field F]
    {p : Polynomial F} {φ : Γ → F} (hsep : p.Separable) (hprod : p = ∏ σ : Γ, (X - C (φ σ))) :
    Function.Injective φ := by
  classical
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
  rw [hprod, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Polynomial.X_sub_C_ne_zero _)] at hnodup
  simp only [Polynomial.roots_X_sub_C] at hnodup
  have hbind : (Finset.univ.val.bind fun σ : Γ ↦ ({φ σ} : Multiset F)) =
      Finset.univ.val.map φ := by simp [Multiset.bind_singleton]
  rw [hbind] at hnodup
  intro σ₁ σ₂ heq
  by_contra hne
  have hdup : φ σ₁ ∈ (Finset.univ.val.erase σ₁).map φ :=
    Multiset.mem_map.mpr ⟨σ₂, (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr (Finset.mem_univ σ₂),
      heq.symm⟩
  have hnd2 := (Multiset.nodup_cons.mp
    (by rwa [← Multiset.cons_erase (Finset.mem_univ σ₁), Multiset.map_cons] at hnodup)).1
  exact hnd2 hdup

private lemma mulEquiv_of_powerBasis_action {K F : Type*} [Field K] [Field F] [Algebra K F]
    {Γ : Type*} [Group Γ] [Fintype Γ] (pb : PowerBasis K F) (φ : Γ → F)
    (hcard : Fintype.card Γ = pb.dim)
    (hmin_roots : ∀ σ : Γ, Polynomial.aeval (φ σ) (minpoly K pb.gen) = 0)
    (hφ_inj : Function.Injective φ)
    (hcomp : ∀ σ τ : Γ, pb.lift (φ τ) (hmin_roots τ) (φ σ) = φ (τ * σ)) :
    ∃ Φ : Γ ≃* (F ≃ₐ[K] F), ∀ σ : Γ, Φ σ pb.gen = φ σ := by
  classical
  have hdim_eq : Module.finrank K F = pb.dim := pb.finrank
  have _ : FiniteDimensional K F := Module.Finite.of_basis pb.basis
  have hmap_eq : (minpoly K pb.gen).map (algebraMap K F) = ∏ σ : Γ, (X - C (φ σ)) := by
    have hmin_monic : (minpoly K pb.gen).Monic := minpoly.monic pb.isIntegral_gen
    have hprod_dvd : (∏ σ : Γ, (X - C (φ σ))) ∣ (minpoly K pb.gen).map (algebraMap K F) :=
      Finset.prod_dvd_of_coprime (fun _ _ _ _ hne ↦ Polynomial.pairwise_coprime_X_sub_C hφ_inj hne)
        (fun σ _ ↦ by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map,
            ← Polynomial.aeval_def]; exact hmin_roots σ)
    have hprod_monic : (∏ σ : Γ, (X - C (φ σ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hprod_deg : (∏ σ : Γ, (X - C (φ σ))).natDegree = Fintype.card Γ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
    have hmap_deg : ((minpoly K pb.gen).map (algebraMap K F)).natDegree = Fintype.card Γ := by
      rw [hmin_monic.natDegree_map, pb.natDegree_minpoly, hcard]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_monic (hmin_monic.map _) hprod_dvd
      (by rw [hprod_deg, hmap_deg])
  have hsep : (minpoly K pb.gen).Separable := by
    rw [← Polynomial.separable_map (algebraMap K F), hmap_eq]
    exact Polynomial.separable_prod'
      (fun _ _ _ _ hne ↦ Polynomial.pairwise_coprime_X_sub_C hφ_inj hne)
      (fun _ _ ↦ Polynomial.separable_X_sub_C)
  have _ : IsGalois K F := by
    have hsf : (minpoly K pb.gen).IsSplittingField K F := by
      refine ⟨by rw [hmap_eq]; exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _,
        eq_top_iff.mpr fun z _ ↦ ?_⟩
      have hz : z ∈ Algebra.adjoin K ({pb.gen} : Set F) := pb.adjoin_gen_eq_top ▸ trivial
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin
        ((Polynomial.mem_rootSet_of_ne (minpoly.monic pb.isIntegral_gen).ne_zero).mpr
          (minpoly.aeval K pb.gen)))) hz
    exact IsGalois.of_separable_splitting_field hsep
  let toAut : Γ → (F ≃ₐ[K] F) := fun σ ↦
    let fσ : F →ₐ[K] F := pb.lift (φ σ) (hmin_roots σ)
    AlgEquiv.ofBijective fσ ⟨fσ.injective, LinearMap.injective_iff_surjective.mp fσ.injective⟩
  have htoAut_gen : ∀ σ : Γ, toAut σ pb.gen = φ σ := fun σ ↦ pb.lift_gen (φ σ) (hmin_roots σ)
  have htoAut_mul : ∀ τ σ : Γ, toAut (τ * σ) = toAut τ * toAut σ := fun τ σ ↦ by
    apply AlgEquiv.coe_toAlgHom_injective; apply pb.algHom_ext
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, htoAut_gen, htoAut_gen]
    exact (hcomp σ τ).symm
  have htoAut_one : toAut 1 = 1 := by
    have hmul := htoAut_mul 1 1; rw [mul_one] at hmul
    exact mul_left_cancel (hmul.symm.trans (mul_one _).symm)
  let Φ_hom : Γ →* (F ≃ₐ[K] F) := ⟨⟨toAut, htoAut_one⟩, htoAut_mul⟩
  have hΦ_inj : Function.Injective Φ_hom := fun σ₁ σ₂ h ↦ by
    have h1 : toAut σ₁ pb.gen = toAut σ₂ pb.gen := AlgEquiv.congr_fun h pb.gen
    rw [htoAut_gen, htoAut_gen] at h1; exact hφ_inj h1
  have hcard_eq : Fintype.card Γ = Fintype.card (F ≃ₐ[K] F) := by
    rw [hcard, ← hdim_eq, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K F]
  exact ⟨MulEquiv.ofBijective Φ_hom
    ((Fintype.bijective_iff_injective_and_card Φ_hom).mpr ⟨hΦ_inj, hcard_eq⟩), htoAut_gen⟩

private lemma eval_residue_of_adicOfIrreducible_X_sub_C {Fq : Type*} [Field Fq]
    {L : Type*} [Field L] [Algebra Fq L] [Algebra (RatFunc Fq) L]
    [IsScalarTower Fq (RatFunc Fq) L] [Algebra.IsIntegral (RatFunc Fq) L]
    {a : Fq} {Q : Place Fq L}
    (hQ : Q.restrict Fq (RatFunc Fq) = Place.adicOfIrreducible (irreducible_X_sub_C a))
    (c : Fq[X])
    (hc : algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) c) ∈ Q.integers) :
    IsLocalRing.residue Q.integers ⟨_, hc⟩ = algebraMap Fq Q.ResidueField (c.eval a) := by
  let P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hpoly_P : ∀ p : Fq[X], algebraMap Fq[X] (RatFunc Fq) p ∈ P.integers := fun p ↦ by
    rw [P.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap]
    exact Nat.cast_nonneg _
  have hpoly_Q : ∀ p : Fq[X],
      algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) p) ∈ Q.integers := fun p ↦
    (Place.mem_integers_restrict_iff Fq (RatFunc Fq) Q _).mp (hQ.symm ▸ hpoly_P p)
  have hstep : ∀ p : Fq[X],
      IsLocalRing.residue Q.integers
        ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) p), hpoly_Q p⟩ =
        algebraMap Fq Q.ResidueField (p.eval a) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      have hsub : (⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (p₁ + p₂)),
          hpoly_Q (p₁ + p₂)⟩ : Q.integers) =
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) p₁), hpoly_Q p₁⟩ +
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) p₂), hpoly_Q p₂⟩ := by
        ext; simp
      rw [hsub, map_add, hp₁, hp₂, Polynomial.eval_add, map_add]
    | monomial n r =>
      have hC_eq : IsLocalRing.residue Q.integers
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (C r)), hpoly_Q (C r)⟩ =
          algebraMap Fq Q.ResidueField r := by
        have hsub : (⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (C r)),
            hpoly_Q (C r)⟩ : Q.integers) = algebraMap Fq Q.integers r := by
          ext; change algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (C r)) =
            algebraMap Fq L r
          rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
            ← IsScalarTower.algebraMap_apply Fq (RatFunc Fq) L]
        rw [hsub]; rfl
      have hX_eq : IsLocalRing.residue Q.integers
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) X), hpoly_Q X⟩ =
          algebraMap Fq Q.ResidueField a := by
        rw [← sub_eq_zero]
        have hA : (algebraMap Fq Q.ResidueField a) =
            IsLocalRing.residue Q.integers (algebraMap Fq Q.integers a) := rfl
        rw [hA, ← map_sub, Q.residue_eq_zero_iff_valuation_lt_one]
        have hval_sub : ((⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) X),
            hpoly_Q X⟩ - algebraMap Fq Q.integers a : Q.integers) : L) =
            algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (X - C a)) := by
          change algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) X) - algebraMap Fq L a = _
          rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) L, RatFunc.algebraMap_eq_C,
            ← RatFunc.algebraMap_C, ← map_sub, ← map_sub]
        rw [hval_sub, Place.valuation_algebraMap_restrict Fq (RatFunc Fq) Q, hQ]
        have hlt1 : P.valuation (algebraMap Fq[X] (RatFunc Fq) (X - C a)) < 1 := by
          have hne : algebraMap Fq[X] (RatFunc Fq) (X - C a) ≠ 0 := fun h0 ↦
            Polynomial.X_sub_C_ne_zero a
              (FaithfulSMul.algebraMap_injective Fq[X] (RatFunc Fq) (h0.trans (map_zero _).symm))
          rw [P.valuation_eq_exp_neg_ord hne, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          have hord1 : P.ord (algebraMap Fq[X] (RatFunc Fq) (X - C a)) = 1 := by
            simp [P, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
          omega
        exact pow_lt_one₀ zero_le hlt1 (Place.ramificationIdx_pos (RatFunc Fq) Q).ne'
      have hmon : (⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (monomial n r)),
          hpoly_Q (monomial n r)⟩ : Q.integers) =
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (C r)), hpoly_Q (C r)⟩ *
          (⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) X), hpoly_Q X⟩) ^ n := by
        ext; simp [← Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, map_mul, map_pow, hC_eq, hX_eq, Polynomial.eval_monomial, map_mul, map_pow]
  exact hstep c

private lemma frobenius_conjClasses_match_over_algClosure
    {Γ : Type*} [Group Γ] [Fintype Γ]
    {p : ℕ} [Fact p.Prime] {a : ZMod p}
    {g A_g B_g : (ℤ[X])[X]} {Δ_g D₁ : ℤ[X]} {P : Γ → (ℤ[X])[X]}
    (hN_eq : g.natDegree = Fintype.card Γ)
    (hbez : A_g * g + B_g * derivative g = C Δ_g)
    (hdvd_gProd : ∀ k : ℕ, g ∣ (C (D₁ ^ g.natDegree * g.coeff k) -
      (∏ σ : Γ, (C (C D₁) * X - C (P σ))).coeff k))
    (hdvd_comp : ∀ σ τ : Γ,
      g ∣ (compPoly D₁ P σ τ - C (D₁ ^ (P σ).natDegree) * P (τ * σ)))
    (hD₁a : (D₁.map (Int.castRingHom (ZMod p))).eval a ≠ 0)
    (hΔa : (Δ_g.map (Int.castRingHom (ZMod p))).eval a ≠ 0)
    {k₁ k₂ : Type*} [Field k₁] [Algebra (ZMod p) k₁] [Algebra.IsAlgebraic (ZMod p) k₁]
    [Field k₂] [Algebra (ZMod p) k₂] [Algebra.IsAlgebraic (ZMod p) k₂]
    {y₁ : k₁} {y₂ : k₂} {τ₁ σ₀ : Γ}
    (hy₁_root : Polynomial.aeval y₁
      ((mapIntBivariate (ZMod p) g).map (Polynomial.evalRingHom a)) = 0)
    (hy₂_root : Polynomial.aeval y₂
      ((mapIntBivariate (ZMod p) g).map (Polynomial.evalRingHom a)) = 0)
    (hy₁_frob : algebraMap (ZMod p) k₁ ((D₁.map (Int.castRingHom (ZMod p))).eval a) * y₁ ^ p =
      Polynomial.aeval y₁ ((mapIntBivariate (ZMod p) (P τ₁)).map (Polynomial.evalRingHom a)))
    (hy₂_frob : algebraMap (ZMod p) k₂ ((D₁.map (Int.castRingHom (ZMod p))).eval a) * y₂ ^ p =
      Polynomial.aeval y₂ ((mapIntBivariate (ZMod p) (P σ₀)).map (Polynomial.evalRingHom a))) :
    ConjClasses.mk σ₀ = ConjClasses.mk τ₁ := by
  let Ω := AlgebraicClosure (ZMod p)
  let ι₁ : k₁ →ₐ[ZMod p] Ω := IsAlgClosed.lift
  let ι₂ : k₂ →ₐ[ZMod p] Ω := IsAlgClosed.lift
  let y_Ω : Ω := ι₁ y₁
  let b_Ω : Ω := ι₂ y₂
  let ev_a : ℤ[X] →+* ZMod p :=
    (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
  let ψ_Ω : ℤ[X] →+* Ω := (algebraMap (ZMod p) Ω).comp ev_a
  have hmap_eq : ∀ H : (ℤ[X])[X],
      H.map ψ_Ω = ((mapIntBivariate (ZMod p) H).map (Polynomial.evalRingHom a)).map
        (algebraMap (ZMod p) Ω) := fun H ↦ by
    simp [ψ_Ω, ev_a, mapIntBivariate_def, Polynomial.map_map]
  let d₁_Ω : Ω := ψ_Ω D₁
  have hd₁_Ω_ne : d₁_Ω ≠ 0 := by
    change algebraMap (ZMod p) Ω ((D₁.map (Int.castRingHom (ZMod p))).eval a) ≠ 0
    exact (_root_.map_ne_zero _).mpr hD₁a
  have hy_Ω_root : Polynomial.eval y_Ω (g.map ψ_Ω) = 0 := by
    rw [hmap_eq, Polynomial.eval_map, ← Polynomial.aeval_def,
      show y_Ω = ι₁ y₁ from rfl, Polynomial.aeval_algHom_apply, hy₁_root, map_zero]
  have hb_Ω_root : Polynomial.eval b_Ω (g.map ψ_Ω) = 0 := by
    rw [hmap_eq, Polynomial.eval_map, ← Polynomial.aeval_def,
      show b_Ω = ι₂ y₂ from rfl, Polynomial.aeval_algHom_apply, hy₂_root, map_zero]
  have hev_dvd : ∀ H : (ℤ[X])[X], g ∣ H → Polynomial.eval y_Ω (H.map ψ_Ω) = 0 := by
    rintro H ⟨Q, rfl⟩
    rw [Polynomial.map_mul, Polynomial.eval_mul, hy_Ω_root, zero_mul]
  let φ : Γ → Ω → Ω := fun σ x ↦ Polynomial.eval x ((P σ).map ψ_Ω) / d₁_Ω
  have hy_Ω_frob : y_Ω ^ p = φ τ₁ y_Ω := by
    have h1 := congrArg ι₁ hy₁_frob
    rw [map_mul, map_pow, AlgHom.commutes, ← Polynomial.aeval_algHom_apply] at h1
    have h2 : d₁_Ω * y_Ω ^ p = Polynomial.eval y_Ω ((P τ₁).map ψ_Ω) := by
      rw [hmap_eq, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact h1
    rw [eq_div_iff hd₁_Ω_ne, mul_comm]
    exact h2
  have hb_Ω_frob : b_Ω ^ p = φ σ₀ b_Ω := by
    have h1 := congrArg ι₂ hy₂_frob
    rw [map_mul, map_pow, AlgHom.commutes, ← Polynomial.aeval_algHom_apply] at h1
    have h2 : d₁_Ω * b_Ω ^ p = Polynomial.eval b_Ω ((P σ₀).map ψ_Ω) := by
      rw [hmap_eq, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact h1
    rw [eq_div_iff hd₁_Ω_ne, mul_comm]
    exact h2
  have hcomp_Ω : ∀ σ τ : Γ, φ σ (φ τ y_Ω) = φ (τ * σ) y_Ω := fun σ τ ↦ by
    have h0 := hev_dvd _ (hdvd_comp σ τ)
    rw [Polynomial.map_sub, Polynomial.eval_sub, sub_eq_zero,
      eval_compPoly_field D₁ P σ τ ψ_Ω hd₁_Ω_ne y_Ω,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, map_pow] at h0
    have h1 := mul_left_cancel₀ (pow_ne_zero _ hd₁_Ω_ne) h0
    dsimp only [φ]
    rw [h1]
  have hg_prod_Ω : g.map ψ_Ω = ∏ σ : Γ, (X - C (φ σ y_Ω)) :=
    map_eq_prod_and_inj_of_dvd_gProd hN_eq hdvd_gProd ψ_Ω hd₁_Ω_ne hy_Ω_root
  have hsep_Ω : (g.map ψ_Ω).Separable := by
    have hbez_Ω : A_g.map ψ_Ω * g.map ψ_Ω + B_g.map ψ_Ω * derivative (g.map ψ_Ω) =
        C (ψ_Ω Δ_g) := by
      have h1 := congrArg (Polynomial.map ψ_Ω) hbez
      simpa [Polynomial.derivative_map] using h1
    have hΔ_Ω_ne : ψ_Ω Δ_g ≠ 0 := by
      change algebraMap (ZMod p) Ω ((Δ_g.map (Int.castRingHom (ZMod p))).eval a) ≠ 0
      exact (_root_.map_ne_zero _).mpr hΔa
    refine ⟨C (ψ_Ω Δ_g)⁻¹ * A_g.map ψ_Ω, C (ψ_Ω Δ_g)⁻¹ * B_g.map ψ_Ω, ?_⟩
    calc C (ψ_Ω Δ_g)⁻¹ * A_g.map ψ_Ω * g.map ψ_Ω +
          C (ψ_Ω Δ_g)⁻¹ * B_g.map ψ_Ω * derivative (g.map ψ_Ω)
        = C (ψ_Ω Δ_g)⁻¹ * (A_g.map ψ_Ω * g.map ψ_Ω + B_g.map ψ_Ω * derivative (g.map ψ_Ω)) := by
          ring
      _ = C (ψ_Ω Δ_g)⁻¹ * C (ψ_Ω Δ_g) := by rw [hbez_Ω]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hΔ_Ω_ne, map_one]
  have hφ_inj : Function.Injective (fun σ : Γ ↦ φ σ y_Ω) :=
    injective_of_separable_prod hsep_Ω hg_prod_Ω
  obtain ⟨γ, -, hγ⟩ : ∃ γ ∈ (Finset.univ : Finset Γ), b_Ω = φ γ y_Ω := by
    rw [hg_prod_Ω, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hb_Ω_root
    obtain ⟨γ, hγ_mem, hγ0⟩ := hb_Ω_root
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hγ0
    exact ⟨γ, hγ_mem, hγ0⟩
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ZMod p) Ω).injective p
  have hφ_pow : ∀ (γ : Γ) (x : Ω), (φ γ x) ^ p = φ γ (x ^ p) := fun γ x ↦ by
    dsimp only [φ]
    rw [div_pow]
    have hd₁_pow : d₁_Ω ^ p = d₁_Ω := by
      change (algebraMap (ZMod p) Ω (ev_a D₁)) ^ p = algebraMap (ZMod p) Ω (ev_a D₁)
      rw [← map_pow, ZMod.pow_card]
    rw [hd₁_pow]
    congr 1
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    change frobenius Ω p _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (((P γ).map ψ_Ω).coeff i * x ^ i) ^ p = _
    rw [mul_pow, Polynomial.coeff_map]
    have hc_pow : (ψ_Ω ((P γ).coeff i)) ^ p = ψ_Ω ((P γ).coeff i) := by
      change (algebraMap (ZMod p) Ω (ev_a ((P γ).coeff i))) ^ p =
        algebraMap (ZMod p) Ω (ev_a ((P γ).coeff i))
      rw [← map_pow, ZMod.pow_card]
    rw [hc_pow, ← pow_mul, mul_comm i p, pow_mul]
  have h1 : b_Ω ^ p = φ (γ * σ₀) y_Ω := by rw [hb_Ω_frob, hγ, hcomp_Ω]
  have h2 : b_Ω ^ p = φ (τ₁ * γ) y_Ω := by rw [hγ, hφ_pow, hy_Ω_frob, hcomp_Ω]
  have hconj_eq : γ * σ₀ = τ₁ * γ := hφ_inj (h1.symm.trans h2)
  have hisConj : IsConj τ₁ σ₀ := by
    rw [isConj_iff]
    refine ⟨γ⁻¹, ?_⟩
    rw [inv_inv]
    calc γ⁻¹ * τ₁ * γ = γ⁻¹ * (τ₁ * γ) := by group
      _ = γ⁻¹ * (γ * σ₀) := by rw [← hconj_eq]
      _ = σ₀ := by group
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hisConj).symm

end AlgebraicHelpers

/-! ### 3. Core Canonical Specialization and Mod-`p` Frobenius Density Theorem -/

section CoreDensity

private lemma spec_galoisEquiv_of_ne_zero.{u}
    {f g A_g B_g : (ℤ[X])[X]} {Δ_g D₁ D_r D_bad₀ : ℤ[X]}
    {Γ : Type*} [Group Γ] [Fintype Γ] {G : Type u} [Group G]
    (eG : Γ ≃* G) {R : Fin f.natDegree → (ℤ[X])[X]} {P : Γ → (ℤ[X])[X]}
    (hf_monic : f.Monic) (hg_monic : g.Monic)
    (hg_deg_ge2 : 2 ≤ g.natDegree) (hN_eq_fintype : g.natDegree = Fintype.card Γ)
    (hN_eq_G : Nat.card G = g.natDegree)
    (hbez_g : A_g * g + B_g * derivative g = C Δ_g)
    (hD_bad₀ : ∀ t₀ : ℤ, D_bad₀.eval t₀ ≠ 0 → D₁.eval t₀ ≠ 0 ∧ Δ_g.eval t₀ ≠ 0)
    (hdvd_fProd : ∀ k : ℕ, g ∣ (C (D_r ^ f.natDegree * f.coeff k) -
      (∏ j : Fin f.natDegree, (C (C D_r) * X - C (R j))).coeff k))
    (hdvd_gProd : ∀ k : ℕ, g ∣ (C (D₁ ^ g.natDegree * g.coeff k) -
      (∏ σ : Γ, (C (C D₁) * X - C (P σ))).coeff k))
    (hdvd_comp : ∀ σ τ : Γ, g ∣ (compPoly D₁ P σ τ - C (D₁ ^ (P σ).natDegree) * P (τ * σ)))
    (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀)
    (hD_spec_t : (D_bad₀ * D_r * D₁ * Δ_g).eval t₀ ≠ 0) :
    ∃ (β_E : specSplittingField f t₀)
      (e_t : (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G),
      minpoly ℚ β_E = specRat g t₀ ∧
      ℚ⟮β_E⟯ = ⊤ ∧
      (∀ frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀,
        algebraMap ℤ (specSplittingField f t₀) (D₁.eval t₀) * frob β_E =
          Polynomial.aeval β_E (specRat (P (eG.symm (e_t frob))) t₀)) := by
  classical
  let fProdY : ((ℤ[X])[X])[X] := ∏ j : Fin f.natDegree, (C (C D_r) * X - C (R j))
  have hD_spec_mul : D_bad₀.eval t₀ * D_r.eval t₀ * D₁.eval t₀ * Δ_g.eval t₀ ≠ 0 := by
    simpa [Polynomial.eval_mul] using hD_spec_t
  have hD_bad_t : D_bad₀.eval t₀ ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hD_spec_mul))
  have hD_r_t : D_r.eval t₀ ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hD_spec_mul))
  obtain ⟨hD₁_t, hΔ_t⟩ := hD_bad₀ t₀ hD_bad_t
  let E := specSplittingField f t₀
  have _ : FiniteDimensional ℚ E := finiteDimensional_specSplittingField f t₀
  have _ : IsGalois ℚ E := isGalois_specSplittingField ht.1
  have hg_t_monic : (specRat g t₀).Monic := monic_specRat hg_monic t₀
  have hg_t_deg : (specRat g t₀).natDegree = g.natDegree :=
    natDegree_specRat_of_monic hg_monic t₀
  have hg_t_deg_ne0 :
      ((specRat g t₀).map (algebraMap ℚ (AlgebraicClosure ℚ))).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hg_t_monic.ne_zero, hg_t_deg]
    exact_mod_cast (by omega : g.natDegree ≠ 0)
  obtain ⟨β₀, hβ₀_eval⟩ :=
    IsAlgClosed.exists_root ((specRat g t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)))
      hg_t_deg_ne0
  have hβ₀_root : Polynomial.aeval β₀ (specRat g t₀) = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hβ₀_eval
  have hE_le : E ≤ ℚ⟮β₀⟯ := by
    dsimp only [E]
    rw [specSplittingField_def, IntermediateField.adjoin_le_iff]
    intro z hz
    have hz_root : Polynomial.aeval z (specRat f t₀) = 0 :=
      (Polynomial.mem_rootSet_of_ne (monic_specRat hf_monic t₀).ne_zero).mp hz
    let d_rA : AlgebraicClosure ℚ :=
      algebraMap ℚ (AlgebraicClosure ℚ) ((D_r.eval t₀ : ℤ) : ℚ)
    have hd_rA_ne : d_rA ≠ 0 := (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hD_r_t)
    let ev_β₀ : (ℤ[X])[X] →+* AlgebraicClosure ℚ :=
      (Polynomial.aeval β₀).toRingHom.comp
        ((Polynomial.mapRingHom (Int.castRingHom ℚ)).comp
          (Polynomial.mapRingHom (Polynomial.evalRingHom t₀)))
    have hev_β₀ : ∀ H : (ℤ[X])[X],
        ev_β₀ H = Polynomial.aeval β₀ (specRat H t₀) := fun H ↦ by
      simp [ev_β₀, specRat_def, specializeInt_def, Polynomial.map_map]
    have hf_prod_t : (specRat f t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        ∏ j : Fin f.natDegree, (X - C (ev_β₀ (R j) / d_rA)) := by
      have h1 : fProdY.map ev_β₀ =
          C (d_rA ^ f.natDegree) *
            (specRat f t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)) := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
        have h0 := eval_specRat_zero_of_dvd (hdvd_fProd k) hβ₀_root
        have hsub : specRat (C (D_r ^ f.natDegree * f.coeff k) - fProdY.coeff k) t₀ =
            specRat (C (D_r ^ f.natDegree * f.coeff k)) t₀ -
              specRat (fProdY.coeff k) t₀ :=
          map_sub (specRatRingHom t₀) _ _
        rw [hsub, map_sub, sub_eq_zero] at h0
        rw [hev_β₀, ← h0]
        simp [d_rA, specRat_def, specializeInt_def, Polynomial.coeff_map, map_mul, map_pow]
      have h2 : fProdY.map ev_β₀ =
          C (d_rA ^ f.natDegree) * ∏ j : Fin f.natDegree, (X - C (ev_β₀ (R j) / d_rA)) := by
        simp only [fProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X]
        have hfac : ∀ j : Fin f.natDegree, C (ev_β₀ (C D_r)) * X - C (ev_β₀ (R j)) =
            C d_rA * (X - C (ev_β₀ (R j) / d_rA)) := fun j ↦ by
          have hc : ev_β₀ (C D_r) = d_rA := by simp [hev_β₀, d_rA, specRat_def, specializeInt_def]
          rw [hc, mul_sub, ← map_mul, mul_div_cancel₀ _ hd_rA_ne]
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← map_pow]
      have hC_ne : (C (d_rA ^ f.natDegree) : Polynomial (AlgebraicClosure ℚ)) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero _ hd_rA_ne)
      exact mul_left_cancel₀ hC_ne (h1.symm.trans h2)
    have hz_eval : Polynomial.eval z
        ((specRat f t₀).map (algebraMap ℚ (AlgebraicClosure ℚ))) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hz_root
    rw [hf_prod_t, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz_eval
    obtain ⟨j, -, hj⟩ := hz_eval
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    rw [hj, hev_β₀]
    refine div_mem ?_ (IntermediateField.algebraMap_mem _ _)
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ ↦ SMulMemClass.smul_mem _
      (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ β₀) i)
  have hβ₀_intQ : IsIntegral ℚ β₀ := ⟨specRat g t₀, hg_t_monic, hβ₀_root⟩
  have _ : FiniteDimensional ℚ ℚ⟮β₀⟯ := IntermediateField.adjoin.finiteDimensional hβ₀_intQ
  have hfin_E : Module.finrank ℚ E = g.natDegree := by
    obtain ⟨e_ht⟩ := ht.2
    rw [← IsGalois.card_aut_eq_finrank ℚ E, Nat.card_congr e_ht.toEquiv, hN_eq_G]
  have hmin_dvd : minpoly ℚ β₀ ∣ specRat g t₀ := minpoly.dvd ℚ β₀ hβ₀_root
  have hfin_β₀_le : Module.finrank ℚ ℚ⟮β₀⟯ ≤ g.natDegree := by
    rw [IntermediateField.adjoin.finrank hβ₀_intQ, ← hg_t_deg]
    exact Polynomial.natDegree_le_of_dvd hmin_dvd hg_t_monic.ne_zero
  have hfin_le : Module.finrank ℚ E ≤ Module.finrank ℚ ℚ⟮β₀⟯ :=
    Submodule.finrank_mono (show E.toSubmodule ≤ ℚ⟮β₀⟯.toSubmodule from hE_le)
  have hE_eq : E = ℚ⟮β₀⟯ := by
    have hsub_eq : E.toSubmodule = ℚ⟮β₀⟯.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hE_le (le_antisymm hfin_le (hfin_β₀_le.trans_eq hfin_E.symm))
    exact SetLike.ext' (congrArg (SetLike.coe : Submodule ℚ (AlgebraicClosure ℚ) → Set _) hsub_eq)
  have hβ₀_mem : β₀ ∈ E := hE_eq ▸ IntermediateField.mem_adjoin_simple_self ℚ β₀
  let β_E : E := ⟨β₀, hβ₀_mem⟩
  have hmin_eq_β₀ : minpoly ℚ β₀ = specRat g t₀ := by
    have hdeg_eq : (minpoly ℚ β₀).natDegree = (specRat g t₀).natDegree := by
      rw [← IntermediateField.adjoin.finrank hβ₀_intQ, hg_t_deg]
      exact le_antisymm hfin_β₀_le (hfin_E ▸ hfin_le)
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβ₀_intQ) hg_t_monic
      hmin_dvd hdeg_eq.ge).symm
  have hmin_E : minpoly ℚ β_E = specRat g t₀ := by
    rw [← hmin_eq_β₀]
    exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ E (AlgebraicClosure ℚ))
      (IsScalarTower.toAlgHom ℚ E (AlgebraicClosure ℚ)).injective β_E).symm
  have hβ_E_intQ : IsIntegral ℚ β_E := ⟨specRat g t₀, hg_t_monic, by
    rw [← hmin_E]; exact minpoly.aeval ℚ β_E⟩
  have hβ_E_top : ℚ⟮β_E⟯ = ⊤ := by
    have hfin_ad : Module.finrank ℚ ℚ⟮β_E⟯ = Module.finrank ℚ E := by
      rw [IntermediateField.adjoin.finrank hβ_E_intQ, hmin_E, hg_t_deg, hfin_E]
    have hsub_top : (ℚ⟮β_E⟯).toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hfin_ad
    exact SetLike.ext' (congrArg (SetLike.coe : Submodule ℚ E → Set E) hsub_top)
  let pb₀ := IntermediateField.adjoin.powerBasis hβ_E_intQ
  let eTop : ℚ⟮β_E⟯ ≃ₐ[ℚ] E :=
    (IntermediateField.equivOfEq hβ_E_top).trans IntermediateField.topEquiv
  let pb : PowerBasis ℚ E := pb₀.map eTop
  have hpb_gen : pb.gen = β_E := by
    change eTop pb₀.gen = β_E
    simp [eTop, pb₀, IntermediateField.adjoin.powerBasis_gen]
  have hpb_dim : pb.dim = Fintype.card Γ := by
    change pb₀.dim = Fintype.card Γ
    rw [IntermediateField.adjoin.powerBasis_dim, hmin_E, hg_t_deg, hN_eq_fintype]
  let ψ_E : ℤ[X] →+* E := (algebraMap ℤ E).comp (Polynomial.evalRingHom t₀)
  have hd₁E_ne : ψ_E D₁ ≠ 0 := by
    change algebraMap ℤ E (D₁.eval t₀) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℤ ℚ E]
    exact (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hD₁_t)
  have hmap_E_poly : ∀ H : (ℤ[X])[X],
      H.map ψ_E = (specRat H t₀).map (algebraMap ℚ E) := fun H ↦ by
    rw [specRat_def, specializeInt_def, Polynomial.map_map, Polynomial.map_map]
    rfl
  have hmap_E : ∀ H : (ℤ[X])[X],
      Polynomial.eval β_E (H.map ψ_E) = Polynomial.aeval β_E (specRat H t₀) := fun H ↦ by
    rw [hmap_E_poly H, Polynomial.eval_map, ← Polynomial.aeval_def]
  let φ : Γ → E := fun σ ↦ Polynomial.eval β_E ((P σ).map ψ_E) / ψ_E D₁
  have hg_E_root : Polynomial.eval β_E (g.map ψ_E) = 0 := by
    rw [hmap_E, ← hmin_E]; exact minpoly.aeval ℚ β_E
  have hev_dvd_E : ∀ H : (ℤ[X])[X], g ∣ H → Polynomial.eval β_E (H.map ψ_E) = 0 := by
    rintro H ⟨Q, rfl⟩
    rw [Polynomial.map_mul, Polynomial.eval_mul, hg_E_root, zero_mul]
  have hg_prod_E : (specRat g t₀).map (algebraMap ℚ E) = ∏ σ : Γ, (X - C (φ σ)) := by
    rw [← hmap_E_poly g]
    exact map_eq_prod_and_inj_of_dvd_gProd hN_eq_fintype hdvd_gProd ψ_E hd₁E_ne hg_E_root
  have hmin_roots : ∀ σ : Γ, Polynomial.aeval (φ σ) (minpoly ℚ pb.gen) = 0 := fun σ ↦ by
    rw [hpb_gen, hmin_E, Polynomial.aeval_def, ← Polynomial.eval_map, hg_prod_E,
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hsep_E : (specRat g t₀).Separable := separable_specRat_of_bezout hbez_g hΔ_t
  have hφ_inj : Function.Injective φ :=
    injective_of_separable_prod (hsep_E.map (f := algebraMap ℚ E)) hg_prod_E
  have hcomp_E : ∀ σ τ : Γ, pb.lift (φ τ) (hmin_roots τ) (φ σ) = φ (τ * σ) := fun σ τ ↦ by
    let fτ : E →ₐ[ℚ] E := pb.lift (φ τ) (hmin_roots τ)
    have hfτ_β : fτ β_E = φ τ := by rw [← hpb_gen]; exact pb.lift_gen (φ τ) (hmin_roots τ)
    have h0 := hev_dvd_E _ (hdvd_comp σ τ)
    rw [Polynomial.map_sub, Polynomial.eval_sub, sub_eq_zero,
      eval_compPoly_field D₁ P σ τ ψ_E hd₁E_ne β_E,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, map_pow] at h0
    have h1 := mul_left_cancel₀ (pow_ne_zero _ hd₁E_ne) h0
    change fτ (Polynomial.eval β_E ((P σ).map ψ_E) / ψ_E D₁) =
      Polynomial.eval β_E ((P (τ * σ)).map ψ_E) / ψ_E D₁
    rw [map_div₀, hmap_E, ← Polynomial.aeval_algHom_apply, hfτ_β,
      Polynomial.aeval_def, ← Polynomial.eval_map, ← hmap_E_poly]
    have hcomm_d₁ : fτ (ψ_E D₁) = ψ_E D₁ := by
      change fτ (algebraMap ℚ E ((D₁.eval t₀ : ℤ) : ℚ)) =
        algebraMap ℚ E ((D₁.eval t₀ : ℤ) : ℚ)
      exact fτ.commutes _
    rw [hcomm_d₁, h1]
  obtain ⟨Φ_E, hΦ_E⟩ :=
    mulEquiv_of_powerBasis_action pb φ hpb_dim.symm hmin_roots hφ_inj hcomp_E
  refine ⟨β_E, Φ_E.symm.trans eG, hmin_E, hβ_E_top, fun frob ↦ ?_⟩
  have hσ_eq : eG.symm ((Φ_E.symm.trans eG) frob) = Φ_E.symm frob := by simp
  rw [hσ_eq]
  have hfrob_eq : frob = Φ_E (Φ_E.symm frob) := (Φ_E.apply_symm_apply frob).symm
  have hact : frob β_E = φ (Φ_E.symm frob) := by
    conv_lhs => rw [hfrob_eq, ← hpb_gen]
    exact hΦ_E (Φ_E.symm frob)
  rw [hact, ← hmap_E]
  exact mul_div_cancel₀ _ hd₁E_ne

private def GoodFrobAt {f : (ℤ[X])[X]} {G : Type*} [Group G]
    (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G)
    (p : ℕ) (cg : ConjClasses G) (a : ZMod p) : Prop :=
  ∀ (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀), (t₀ : ZMod p) = a →
    let _ : FiniteDimensional ℚ (specSplittingField f t₀) :=
      finiteDimensional_specSplittingField f t₀
    let _ : NumberField (specSplittingField f t₀) :=
      NumberField.of_module_finite ℚ (specSplittingField f t₀)
    let _ : IsGalois ℚ (specSplittingField f t₀) := isGalois_specSplittingField ht.1
    ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)), Ideal.absNorm 𝔭.asIdeal = p →
      𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ (specSplittingField f t₀) ∧
      ∀ (Q : HeightOneSpectrum (𝓞 (specSplittingField f t₀))) [Q.asIdeal.LiesOver 𝔭.asIdeal]
        (frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀),
        IsArithFrobAt (𝓞 ℚ) frob Q.asIdeal → ConjClasses.mk (e t₀ ht frob) = cg

private lemma frobenius_conjClasses_of_numberField_action
    {g A_g B_g : (ℤ[X])[X]} {Δ_g D₁ : ℤ[X]}
    {Γ : Type*} [Group Γ] [Fintype Γ] {P : Γ → (ℤ[X])[X]}
    (hg_monic : g.Monic) (hN_eq_fintype : g.natDegree = Fintype.card Γ)
    (hbez_g : A_g * g + B_g * derivative g = C Δ_g)
    (hdvd_gProd : ∀ k : ℕ, g ∣ (C (D₁ ^ g.natDegree * g.coeff k) -
      (∏ σ : Γ, (C (C D₁) * X - C (P σ))).coeff k))
    (hdvd_comp : ∀ σ τ : Γ, g ∣ (compPoly D₁ P σ τ - C (D₁ ^ (P σ).natDegree) * P (τ * σ)))
    {p : ℕ} [hpFact : Fact p.Prime] {a : ZMod p}
    (hD₁a_ne : (D₁.map (Int.castRingHom (ZMod p))).eval a ≠ 0)
    (hΔa_ne : (Δ_g.map (Int.castRingHom (ZMod p))).eval a ≠ 0)
    {k₁ : Type*} [Field k₁] [Algebra (ZMod p) k₁] [Algebra.IsAlgebraic (ZMod p) k₁]
    {y_bar : k₁} {τ₁ : Γ}
    (hy_bar_root : Polynomial.aeval y_bar
      ((mapIntBivariate (ZMod p) g).map (Polynomial.evalRingHom a)) = 0)
    (hy_bar_frob : algebraMap (ZMod p) k₁ ((D₁.map (Int.castRingHom (ZMod p))).eval a) *
        y_bar ^ p = Polynomial.aeval y_bar
          ((mapIntBivariate (ZMod p) (P τ₁)).map (Polynomial.evalRingHom a)))
    {E : Type*} [Field E] [NumberField E]
    {t₀ : ℤ} (ht₀_mod : (t₀ : ZMod p) = a)
    {β_E : E} (hmin_E : minpoly ℚ β_E = specRat g t₀)
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} (h𝔭norm : Ideal.absNorm 𝔭.asIdeal = p)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    {frob : E ≃ₐ[ℚ] E} (hfrob : IsArithFrobAt (𝓞 ℚ) frob Q.asIdeal) {σ₀ : Γ}
    (hfrob_act : algebraMap ℤ E (D₁.eval t₀) * frob β_E =
      Polynomial.aeval β_E (specRat (P σ₀) t₀)) :
    ConjClasses.mk σ₀ = ConjClasses.mk τ₁ := by
  classical
  have hp : p.Prime := hpFact.out
  have heval_mod : ∀ H : ℤ[X],
      (H.map (Int.castRingHom (ZMod p))).eval a = ((H.eval t₀ : ℤ) : ZMod p) := fun H ↦ by
    rw [← ht₀_mod, Polynomial.eval_map,
      show (t₀ : ZMod p) = (Int.castRingHom (ZMod p)) t₀ from rfl]
    exact (Polynomial.hom_eval₂ H (RingHom.id ℤ) (Int.castRingHom (ZMod p)) t₀).symm
  have _ : Q.asIdeal.IsMaximal := Q.isMaximal
  let _ : Field (𝓞 E ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  have hQloℤ : Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    have h1 := Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 Q.asIdeal; rwa [h𝔭norm] at h1
  have hp_zero_quot : ((p : ℕ) : 𝓞 E ⧸ Q.asIdeal) = 0 := by
    change Ideal.Quotient.mk Q.asIdeal (p : 𝓞 E) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hp_mem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span (Set.mem_singleton _)
    have hunder : Ideal.span {(p : ℤ)} = Q.asIdeal.under ℤ := Ideal.LiesOver.over
    rw [hunder] at hp_mem; simpa [Ideal.mem_under] using hp_mem
  have _ : CharP (𝓞 E ⧸ Q.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp_zero_quot
  let _ : Algebra (ZMod p) (𝓞 E ⧸ Q.asIdeal) := ZMod.algebra (𝓞 E ⧸ Q.asIdeal) p
  have _ : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
  have _ : Algebra.IsAlgebraic (ZMod p) (𝓞 E ⧸ Q.asIdeal) :=
    Algebra.IsAlgebraic.of_finite (ZMod p) (𝓞 E ⧸ Q.asIdeal)
  let g₀ : ℤ[X] := g.map (Polynomial.evalRingHom t₀)
  have hmin_E' : minpoly ℚ β_E = g₀.map (algebraMap ℤ ℚ) := by
    rw [hmin_E, specRat_def, specializeInt_def]
  have hβ_intZ : IsIntegral ℤ β_E := ⟨g₀, hg_monic.map _, by
    have h0 := minpoly.aeval ℚ β_E; rwa [hmin_E', Polynomial.aeval_map_algebraMap] at h0⟩
  let β_int : 𝓞 E := ⟨β_E, hβ_intZ⟩
  let b_bar : 𝓞 E ⧸ Q.asIdeal := Ideal.Quotient.mk Q.asIdeal β_int
  have hmk_int : ∀ z : ℤ, Ideal.Quotient.mk Q.asIdeal (algebraMap ℤ (𝓞 E) z) =
      algebraMap (ZMod p) (𝓞 E ⧸ Q.asIdeal) (z : ZMod p) := fun _ ↦ by
    rw [eq_intCast, map_intCast, map_intCast]
  have hmk_eval : ∀ H : (ℤ[X])[X],
      Ideal.Quotient.mk Q.asIdeal
        (Polynomial.aeval β_int (H.map (Polynomial.evalRingHom t₀))) =
      Polynomial.aeval b_bar ((mapIntBivariate (ZMod p) H).map (Polynomial.evalRingHom a)) :=
    fun H ↦ by
      have h1 : (mapIntBivariate (ZMod p) H).map (Polynomial.evalRingHom a) =
          (H.map (Polynomial.evalRingHom t₀)).map (Int.castRingHom (ZMod p)) := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
        simp only [Polynomial.coeff_map, mapIntBivariate_def, Polynomial.coe_evalRingHom,
          Polynomial.coe_mapRingHom]
        exact heval_mod (H.coeff i)
      have hhom : (Ideal.Quotient.mk Q.asIdeal).comp (algebraMap ℤ (𝓞 E)) =
          (algebraMap (ZMod p) (𝓞 E ⧸ Q.asIdeal)).comp (Int.castRingHom (ZMod p)) :=
        RingHom.ext_int _ _
      rw [h1, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hhom]
      exact (Polynomial.eval₂_map _ _ _).symm
  have hb_bar_root :
      Polynomial.aeval b_bar ((mapIntBivariate (ZMod p) g).map (Polynomial.evalRingHom a)) = 0 := by
    rw [← hmk_eval g]
    have h0 : Polynomial.aeval β_int g₀ = 0 := by
      apply Subtype.ext
      change algebraMap (𝓞 E) E (Polynomial.aeval β_int g₀) = 0
      have hval := (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 E) E) β_int g₀).symm
      have hmin0 := minpoly.aeval ℚ β_E
      rw [hmin_E', Polynomial.aeval_map_algebraMap] at hmin0
      exact hval.trans hmin0
    change Ideal.Quotient.mk Q.asIdeal (Polynomial.aeval β_int g₀) = 0; rw [h0, map_zero]
  have hact_int : algebraMap ℤ (𝓞 E) (D₁.eval t₀) * (frob • β_int) =
      Polynomial.aeval β_int ((P σ₀).map (Polynomial.evalRingHom t₀)) := by
    apply Subtype.ext
    change algebraMap ℤ E (D₁.eval t₀) * frob β_E =
      algebraMap (𝓞 E) E (Polynomial.aeval β_int ((P σ₀).map (Polynomial.evalRingHom t₀)))
    have hval := (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 E) E) β_int
      ((P σ₀).map (Polynomial.evalRingHom t₀))).symm
    change algebraMap (𝓞 E) E _ = _ at hval
    rw [hval]
    refine hfrob_act.trans ?_
    rw [specRat_def, specializeInt_def, Polynomial.aeval_map_algebraMap]; rfl
  have hfrob_b_bar : Ideal.Quotient.mk Q.asIdeal (frob • β_int) = b_bar ^ p := by
    have hmem := hfrob β_int
    rw [show Q.asIdeal.under (𝓞 ℚ) = 𝔭.asIdeal from Ideal.LiesOver.over.symm,
      MulSemiringAction.toAlgHom_apply, show Nat.card (𝓞 ℚ ⧸ 𝔭.asIdeal) = p by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, h𝔭norm]] at hmem
    have hsub0 : Ideal.Quotient.mk Q.asIdeal (frob • β_int - β_int ^ p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rwa [map_sub, map_pow, sub_eq_zero] at hsub0
  have hb_bar_frob :
      algebraMap (ZMod p) (𝓞 E ⧸ Q.asIdeal) ((D₁.map (Int.castRingHom (ZMod p))).eval a) *
        b_bar ^ p = Polynomial.aeval b_bar
          ((mapIntBivariate (ZMod p) (P σ₀)).map (Polynomial.evalRingHom a)) := by
    have h1 := congrArg (Ideal.Quotient.mk Q.asIdeal) hact_int
    rw [map_mul, hmk_int, hfrob_b_bar, hmk_eval (P σ₀)] at h1
    rwa [← heval_mod D₁] at h1
  exact frobenius_conjClasses_match_over_algClosure hN_eq_fintype hbez_g hdvd_gProd
    hdvd_comp hD₁a_ne hΔa_ne hy_bar_root hb_bar_root hy_bar_frob hb_bar_frob

private lemma frobenius_at_spec_of_good_residue.{u}
    {f g A_g B_g : (ℤ[X])[X]} {Δ_g D₁ D_spec : ℤ[X]}
    {Γ : Type*} [Group Γ] [Fintype Γ] {G : Type u} [Group G]
    (eG : Γ ≃* G) {P : Γ → (ℤ[X])[X]}
    (hg_monic : g.Monic) (hN_eq_fintype : g.natDegree = Fintype.card Γ)
    (hbez_g : A_g * g + B_g * derivative g = C Δ_g)
    (hdvd_gProd : ∀ k : ℕ, g ∣ (C (D₁ ^ g.natDegree * g.coeff k) -
      (∏ σ : Γ, (C (C D₁) * X - C (P σ))).coeff k))
    (hdvd_comp : ∀ σ τ : Γ, g ∣ (compPoly D₁ P σ τ - C (D₁ ^ (P σ).natDegree) * P (τ * σ)))
    (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G)
    (he_spec : ∀ (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀), D_spec.eval t₀ ≠ 0 →
      ∃ β_E : specSplittingField f t₀, minpoly ℚ β_E = specRat g t₀ ∧ ℚ⟮β_E⟯ = ⊤ ∧
        (∀ frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀,
          algebraMap ℤ (specSplittingField f t₀) (D₁.eval t₀) * frob β_E =
            Polynomial.aeval β_E (specRat (P (eG.symm (e t₀ ht frob))) t₀)))
    {p : ℕ} [hpFact : Fact p.Prime] {a : ZMod p}
    (hDspec_a : (D_spec.map (Int.castRingHom (ZMod p))).eval a ≠ 0)
    (hD₁a_ne : (D₁.map (Int.castRingHom (ZMod p))).eval a ≠ 0)
    (hΔa_ne : (Δ_g.map (Int.castRingHom (ZMod p))).eval a ≠ 0)
    {k₁ : Type*} [Field k₁] [Algebra (ZMod p) k₁] [Algebra.IsAlgebraic (ZMod p) k₁]
    {y_bar : k₁} {τ₁ : Γ} {cg : ConjClasses G} (hτ₁_conj : ConjClasses.mk (eG τ₁) = cg)
    (hy_bar_root : Polynomial.aeval y_bar
      ((mapIntBivariate (ZMod p) g).map (Polynomial.evalRingHom a)) = 0)
    (hy_bar_frob : algebraMap (ZMod p) k₁ ((D₁.map (Int.castRingHom (ZMod p))).eval a) *
        y_bar ^ p = Polynomial.aeval y_bar
          ((mapIntBivariate (ZMod p) (P τ₁)).map (Polynomial.evalRingHom a))) :
    GoodFrobAt e p cg a := by
  have hp : p.Prime := hpFact.out
  intro t₀ ht ht₀_mod _ _ _ 𝔭 h𝔭norm
  have heval_mod : ∀ H : ℤ[X],
      (H.map (Int.castRingHom (ZMod p))).eval a = ((H.eval t₀ : ℤ) : ZMod p) := fun H ↦ by
    rw [← ht₀_mod, Polynomial.eval_map,
      show (t₀ : ZMod p) = (Int.castRingHom (ZMod p)) t₀ from rfl]
    exact (Polynomial.hom_eval₂ H (RingHom.id ℤ) (Int.castRingHom (ZMod p)) t₀).symm
  have hDspec_t : D_spec.eval t₀ ≠ 0 := fun h0 ↦ hDspec_a <| by
    rw [heval_mod D_spec, h0, Int.cast_zero]
  obtain ⟨β_E, hmin_E, hβ_E_top, hfrob_act⟩ := he_spec t₀ ht hDspec_t
  have hbez₀ : A_g.map (Polynomial.evalRingHom t₀) * g.map (Polynomial.evalRingHom t₀) +
      B_g.map (Polynomial.evalRingHom t₀) *
        derivative (g.map (Polynomial.evalRingHom t₀)) = C (Δ_g.eval t₀) := by
    have h1 := congrArg (Polynomial.map (Polynomial.evalRingHom t₀)) hbez_g
    simpa [Polynomial.derivative_map] using h1
  have hdiscr_dvd := discr_dvd_pow_of_bezout (hg_monic.map _) hbez₀
    (by rw [hmin_E, specRat_def, specializeInt_def]) hβ_E_top
  have hp_ndvd_Δ₀ : ¬ ((p : ℤ) ∣ Δ_g.eval t₀) := fun hdvd ↦ hΔa_ne <| by
    rw [heval_mod Δ_g, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd]
  have hp_ndvd_discr : ¬ ((p : ℤ) ∣ NumberField.discr (specSplittingField f t₀)) := fun hdvd ↦
    hp_ndvd_Δ₀ ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (hdvd.trans hdiscr_dvd))
  refine ⟨notMem_ramifiedPrimes_of_not_dvd_discr hp hp_ndvd_discr 𝔭 h𝔭norm,
    fun Q hQlo frob hfrob ↦ ?_⟩
  have hconj_gal := frobenius_conjClasses_of_numberField_action hg_monic hN_eq_fintype hbez_g
    hdvd_gProd hdvd_comp hD₁a_ne hΔa_ne hy_bar_root hy_bar_frob ht₀_mod hmin_E h𝔭norm Q hfrob
    (hfrob_act frob)
  have hisConj_G : IsConj (e t₀ ht frob) (eG τ₁) := by
    have h1 := isConj_map_monoidHom (ConjClasses.mk_eq_mk_iff_isConj.mp hconj_gal) eG.toMonoidHom
    rwa [show eG.toMonoidHom (eG.symm (e t₀ ht frob)) = e t₀ ht frob from eG.apply_symm_apply _]
      at h1
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hisConj_G).trans hτ₁_conj

private lemma modp_frobenius_density_at_prime.{u}
    {f g A_g B_g : (ℤ[X])[X]} {Δ_g D₁ D_spec : ℤ[X]}
    {Γ : Type*} [Group Γ] [Fintype Γ] {G : Type u} [Group G]
    (eG : Γ ≃* G) {P : Γ → (ℤ[X])[X]}
    (hg_monic : g.Monic) (hg_deg_ge2 : 2 ≤ g.natDegree)
    (hN_eq_fintype : g.natDegree = Fintype.card Γ) (hN_eq_G : Nat.card G = g.natDegree)
    (hbez_g : A_g * g + B_g * derivative g = C Δ_g)
    (hdvd_gProd : ∀ k : ℕ, g ∣ (C (D₁ ^ g.natDegree * g.coeff k) -
      (∏ σ : Γ, (C (C D₁) * X - C (P σ))).coeff k))
    (hdvd_comp : ∀ σ τ : Γ, g ∣ (compPoly D₁ P σ τ - C (D₁ ^ (P σ).natDegree) * P (τ * σ)))
    (hD_spec_dvd_D₁ : D₁ ∣ D_spec) (hD_spec_dvd_Δg : Δ_g ∣ D_spec)
    (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G)
    (he_spec : ∀ (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀), D_spec.eval t₀ ≠ 0 →
      ∃ β_E : specSplittingField f t₀,
        minpoly ℚ β_E = specRat g t₀ ∧ ℚ⟮β_E⟯ = ⊤ ∧
        (∀ frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀,
          algebraMap ℤ (specSplittingField f t₀) (D₁.eval t₀) * frob β_E =
            Polynomial.aeval β_E (specRat (P (eG.symm (e t₀ ht frob))) t₀)))
    {p : ℕ} [hpFact : Fact p.Prime]
    (hgp_alg_irr : Irreducible ((mapIntBivariate (ZMod p) g).map
      (Polynomial.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))
    (hD₁p_ne : D₁.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hΔgp_ne : Δ_g.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hDspecp_ne : D_spec.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hp_large :
      (2 * (g.natDegree : ℝ) *
        ((1 + 2 * ((((Finset.range (g.natDegree + 1)).sup
            (fun j ↦ (g.coeff j).natDegree)) * g.natDegree ^ 2 : ℕ) : ℝ)) +
          (g.natDegree : ℝ) ^ 2 * ((Δ_g.natDegree + 1 : ℕ) : ℝ) +
          (g.natDegree : ℝ) ^ 2 * 4 + ((D_spec.natDegree + 1 : ℕ) : ℝ))) ^ 2 < (p : ℝ))
    (cg : ConjClasses G) :
    (p : ℝ) / (2 * (Nat.card G : ℝ)) ≤ (({a : ZMod p | GoodFrobAt e p cg a}).ncard : ℝ) := by
  classical
  have hp : p.Prime := hpFact.out
  let N : ℕ := g.natDegree
  let M_g : ℕ := (Finset.range (N + 1)).sup (fun j ↦ (g.coeff j).natDegree)
  let C_err : ℝ := (1 + 2 * ((M_g * N ^ 2 : ℕ) : ℝ)) +
    (N : ℝ) ^ 2 * ((Δ_g.natDegree + 1 : ℕ) : ℝ) +
    (N : ℝ) ^ 2 * 4 + ((D_spec.natDegree + 1 : ℕ) : ℝ)
  let g_p : (ZMod p)[X][X] := mapIntBivariate (ZMod p) g
  have hgp_monic : g_p.Monic := mapIntBivariate_monic (ZMod p) hg_monic
  have hgp_deg : g_p.natDegree = N := natDegree_mapIntBivariate (ZMod p) hg_monic
  have hgp_irr : Irreducible (bivariateToRatFunc g_p) :=
    irreducible_bivariateToRatFunc_of_irreducible_algClosure hgp_monic hgp_alg_irr
  have _ : Fact (Irreducible (bivariateToRatFunc g_p)) := ⟨hgp_irr⟩
  let L_p := AdjoinRoot (bivariateToRatFunc g_p)
  let y_p : L_p := AdjoinRoot.root (bivariateToRatFunc g_p)
  have hgp_geom : IsIntegrallyClosedIn (ZMod p) L_p :=
    isIntegrallyClosedIn_adjoinRoot_of_irreducible_algClosure hgp_monic hgp_alg_irr
  let Δg_p : (ZMod p)[X] := Δ_g.map (Int.castRingHom (ZMod p))
  let D₁_p : (ZMod p)[X] := D₁.map (Int.castRingHom (ZMod p))
  let D_spec_p : (ZMod p)[X] := D_spec.map (Int.castRingHom (ZMod p))
  have hbez_gp : mapIntBivariate (ZMod p) A_g * g_p +
      mapIntBivariate (ZMod p) B_g * derivative g_p = C Δg_p := by
    have h1 := congrArg (mapIntBivariate (ZMod p)) hbez_g
    simpa [g_p, Δg_p, mapIntBivariate_def, Polynomial.derivative_map] using h1
  have hsep_gp : (bivariateToRatFunc g_p).Separable :=
    separable_bivariateToRatFunc_of_bezout hΔgp_ne hbez_gp
  let pb_p : PowerBasis (RatFunc (ZMod p)) L_p := AdjoinRoot.powerBasis hgp_irr.ne_zero
  have hpb_p_gen : pb_p.gen = y_p := AdjoinRoot.powerBasis_gen hgp_irr.ne_zero
  have hmin_p : minpoly (RatFunc (ZMod p)) y_p = bivariateToRatFunc g_p :=
    (minpoly.eq_of_irreducible_of_monic hgp_irr
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      (bivariateToRatFunc_monic hgp_monic)).symm
  have hpb_p_dim : pb_p.dim = Fintype.card Γ := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_bivariateToRatFunc hgp_monic, hgp_deg]
    exact hN_eq_fintype
  let ψ_p : ℤ[X] →+* L_p :=
    (algebraMap (RatFunc (ZMod p)) L_p).comp
      ((algebraMap (ZMod p)[X] (RatFunc (ZMod p))).comp
        (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
  have hd₁p_ne : ψ_p D₁ ≠ 0 := by
    intro h0
    have h1 : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D₁_p = 0 :=
      FaithfulSMul.algebraMap_injective _ _ (h0.trans (map_zero _).symm)
    exact hD₁p_ne (FaithfulSMul.algebraMap_injective _ _ (h1.trans (map_zero _).symm))
  have hmap_p_poly : ∀ H : (ℤ[X])[X],
      H.map ψ_p = (bivariateToRatFunc (mapIntBivariate (ZMod p) H)).map
        (algebraMap (RatFunc (ZMod p)) L_p) := fun H ↦ by
    simp [ψ_p, bivariateToRatFunc_def, mapIntBivariate_def, Polynomial.map_map]
  have hmap_p : ∀ H : (ℤ[X])[X],
      Polynomial.eval y_p (H.map ψ_p) =
        Polynomial.aeval y_p (bivariateToRatFunc (mapIntBivariate (ZMod p) H)) := fun H ↦ by
    rw [hmap_p_poly H, Polynomial.eval_map, ← Polynomial.aeval_def]
  have hev_dvd_p : ∀ H : (ℤ[X])[X], g ∣ H → Polynomial.eval y_p (H.map ψ_p) = 0 := fun H hdvd ↦ by
    rw [hmap_p]; exact eval_modp_zero_of_dvd p hdvd hgp_irr
  let φ_p : Γ → L_p := fun σ ↦ Polynomial.eval y_p ((P σ).map ψ_p) / ψ_p D₁
  have hgp_root_y : Polynomial.eval y_p (g.map ψ_p) = 0 := by
    rw [hmap_p, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hgp_prod : (bivariateToRatFunc g_p).map (algebraMap (RatFunc (ZMod p)) L_p) =
      ∏ σ : Γ, (X - C (φ_p σ)) := by
    rw [← hmap_p_poly g]
    exact map_eq_prod_and_inj_of_dvd_gProd hN_eq_fintype hdvd_gProd ψ_p hd₁p_ne hgp_root_y
  have hmin_p_roots :
      ∀ σ : Γ, Polynomial.aeval (φ_p σ) (minpoly (RatFunc (ZMod p)) pb_p.gen) = 0 := fun σ ↦ by
    rw [hpb_p_gen, hmin_p, Polynomial.aeval_def, ← Polynomial.eval_map, hgp_prod,
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hφ_p_inj : Function.Injective φ_p :=
    injective_of_separable_prod (hsep_gp.map (f := algebraMap (RatFunc (ZMod p)) L_p)) hgp_prod
  have hcomp_p : ∀ σ τ : Γ,
      pb_p.lift (φ_p τ) (hmin_p_roots τ) (φ_p σ) = φ_p (τ * σ) := fun σ τ ↦ by
    let fτ : L_p →ₐ[RatFunc (ZMod p)] L_p := pb_p.lift (φ_p τ) (hmin_p_roots τ)
    have hfτ_y : fτ y_p = φ_p τ := by
      rw [← hpb_p_gen]; exact pb_p.lift_gen (φ_p τ) (hmin_p_roots τ)
    have h0 := hev_dvd_p _ (hdvd_comp σ τ)
    rw [Polynomial.map_sub, Polynomial.eval_sub, sub_eq_zero,
      eval_compPoly_field D₁ P σ τ ψ_p hd₁p_ne y_p,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, map_pow] at h0
    have h1 := mul_left_cancel₀ (pow_ne_zero _ hd₁p_ne) h0
    change fτ (Polynomial.eval y_p ((P σ).map ψ_p) / ψ_p D₁) =
      Polynomial.eval y_p ((P (τ * σ)).map ψ_p) / ψ_p D₁
    rw [map_div₀, hmap_p, ← Polynomial.aeval_algHom_apply, hfτ_y,
      Polynomial.aeval_def, ← Polynomial.eval_map, ← hmap_p_poly]
    have hcomm_d₁ : fτ (ψ_p D₁) = ψ_p D₁ := fτ.commutes _
    rw [hcomm_d₁, h1]
  obtain ⟨Φ_p, hΦ_p⟩ :=
    mulEquiv_of_powerBasis_action pb_p φ_p hpb_p_dim.symm hmin_p_roots hφ_p_inj hcomp_p
  have _ : FiniteDimensional (RatFunc (ZMod p)) L_p := Module.Finite.of_basis pb_p.basis
  have _ : IsGalois (RatFunc (ZMod p)) L_p := by
    have hsf : (bivariateToRatFunc g_p).IsSplittingField (RatFunc (ZMod p)) L_p := by
      refine ⟨by rw [hgp_prod]; exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _,
        eq_top_iff.mpr fun z _ ↦ ?_⟩
      have hz : z ∈ Algebra.adjoin (RatFunc (ZMod p)) ({y_p} : Set L_p) := by
        rw [← hpb_p_gen, pb_p.adjoin_gen_eq_top]; trivial
      have hmem : y_p ∈ (bivariateToRatFunc g_p).rootSet L_p :=
        (Polynomial.mem_rootSet_of_ne hgp_irr.ne_zero).mpr
          (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin hmem)) hz
    exact IsGalois.of_separable_splitting_field hsep_gp
  obtain ⟨g₀, hg₀_eq⟩ := ConjClasses.mk_surjective cg
  let τ₀ : Γ := eG.symm g₀
  let σ_p : L_p ≃ₐ[RatFunc (ZMod p)] L_p := Φ_p τ₀
  let S_p : Set (Place (ZMod p) (RatFunc (ZMod p))) :=
    insert (Place.infty (ZMod p))
      {P | ∃ a : ZMod p, D_spec_p.eval a = 0 ∧
        P = Place.adicOfIrreducible (irreducible_X_sub_C a)}
  have hS_fin : S_p.Finite := Set.Finite.insert _ <|
    ((Set.toFinite {a : ZMod p | D_spec_p.eval a = 0}).image
      (fun a ↦ Place.adicOfIrreducible (irreducible_X_sub_C a))).subset
      (by rintro P ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)
  have hS_card : S_p.ncard ≤ D_spec.natDegree + 1 := by
    let Z_set : Set (ZMod p) := {a : ZMod p | D_spec_p.eval a = 0}
    have hZ_fin : Z_set.Finite := Set.toFinite _
    have hZ_card : Z_set.ncard ≤ D_spec.natDegree := by
      have hsub : Z_set ⊆ (D_spec_p.roots.toFinset : Set (ZMod p)) := fun a ha ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hDspecp_ne]; exact ha
      have h1 : Z_set.ncard ≤ D_spec_p.roots.toFinset.card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      exact ((h1.trans (Multiset.toFinset_card_le _)).trans
        (Polynomial.card_roots' D_spec_p)).trans Polynomial.natDegree_map_le
    have himg_eq :
        {P : Place (ZMod p) (RatFunc (ZMod p)) | ∃ a : ZMod p, D_spec_p.eval a = 0 ∧
          P = Place.adicOfIrreducible (irreducible_X_sub_C a)} =
        (fun a : ZMod p ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) '' Z_set := by
      ext P; simp [Z_set, eq_comm]
    calc S_p.ncard
        ≤ ({P : Place (ZMod p) (RatFunc (ZMod p)) | ∃ a : ZMod p, D_spec_p.eval a = 0 ∧
            P = Place.adicOfIrreducible (irreducible_X_sub_C a)}).ncard + 1 :=
          Set.ncard_insert_le _ _
      _ ≤ Z_set.ncard + 1 := by
          rw [himg_eq]; exact Nat.add_le_add_right (Set.ncard_image_le hZ_fin) 1
      _ ≤ D_spec.natDegree + 1 := Nat.add_le_add_right hZ_card 1
  have hcomp_ch := TauCeti.FunctionField.isFrobeniusCompatibleAtDeg_of_isIntegrallyClosedIn
    (K := RatFunc (ZMod p)) hgp_geom σ_p (1 : ℤ)
  have hcheb := TauCeti.FunctionField.effective_chebotarev_functionField_explicit
    (IsFunctionField.ratFunc (ZMod p)) hS_fin σ_p (n := 1) le_rfl hcomp_ch
  have hM_gp : ∀ j, (g_p.coeff j).natDegree ≤ M_g := fun j ↦ by
    have h1 : (g_p.coeff j).natDegree ≤ (g.coeff j).natDegree := by
      rw [show g_p.coeff j = (g.coeff j).map (Int.castRingHom (ZMod p)) by
        simp [g_p, mapIntBivariate_def]]
      exact Polynomial.natDegree_map_le
    by_cases hj : j < N + 1
    · exact h1.trans (Finset.le_sup (f := fun i ↦ (g.coeff i).natDegree) (Finset.mem_range.mpr hj))
    · rw [show g.coeff j = 0 from Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.natDegree_zero] at h1
      exact h1.trans (Nat.zero_le _)
  have hfinrank_Lp : Module.finrank (RatFunc (ZMod p)) L_p = N := by
    rw [pb_p.finrank, hpb_p_dim, ← hN_eq_fintype]
  have hfL : Module.finrank (ZMod p) (algebraicClosure (ZMod p) L_p) = 1 := by
    rw [algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hgp_geom,
      IntermediateField.finrank_bot]
  have hgeom_rf : IsIntegrallyClosedIn (ZMod p) (RatFunc (ZMod p)) :=
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp (algebraicClosure_ratFunc (ZMod p))
  have hfK : Module.finrank (ZMod p) (algebraicClosure (ZMod p) (RatFunc (ZMod p))) = 1 := by
    rw [algebraicClosure_ratFunc (ZMod p), IntermediateField.finrank_bot]
  have hgK : genus (algebraicClosure (ZMod p) (RatFunc (ZMod p))) (RatFunc (ZMod p)) = 0 := by
    rw [genus_algebraicClosure_eq_of_isIntegrallyClosedIn hgeom_rf, genus_ratFunc]
  have hgL : genus (algebraicClosure (ZMod p) L_p) L_p ≤ M_g * N ^ 2 := by
    have h1 := genus_algebraicClosure_adjoinRoot_le_of_monic hgp_monic
      (by omega : 0 < g_p.natDegree) hM_gp hgp_irr hgp_geom
    rwa [hgp_deg] at h1
  have hbr : (Place.branchPlaces (k := ZMod p) (F := RatFunc (ZMod p)) (ZMod p) L_p).ncard ≤
      Δ_g.natDegree + 1 :=
    (ncard_branchPlaces_adjoinRoot_le hgp_monic hgp_irr hΔgp_ne hbez_gp).trans
      (Nat.add_le_add_right Polynomial.natDegree_map_le 1)
  have hconj_ge1 : (1 : ℝ) ≤ (Nat.card (ConjClasses.carrier (ConjClasses.mk σ_p)) : ℝ) := by
    have _ : Nonempty (ConjClasses.carrier (ConjClasses.mk σ_p)) :=
      ⟨⟨σ_p, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
    exact_mod_cast Nat.card_pos (α := ConjClasses.carrier (ConjClasses.mk σ_p))
  let goodPlaces : Set (Place (ZMod p) (RatFunc (ZMod p))) :=
    {P | P ∉ S_p ∧ P.degree = 1 ∧
      P ∈ TauCeti.FunctionField.placeFrobeniusSet (ZMod p) (RatFunc (ZMod p)) L_p
        (ConjClasses.mk σ_p)}
  have hgood_ge : (p : ℝ) / (2 * (Nat.card G : ℝ)) ≤ (goodPlaces.ncard : ℝ) := by
    have hp_card : (Nat.card (ZMod p) : ℝ) = (p : ℝ) := by rw [Nat.card_zmod]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hsqrt : (Nat.card (ZMod p) : ℝ) ^ ((1 : ℕ) / (2 : ℝ)) = Real.sqrt (p : ℝ) := by
      rw [hp_card, Nat.cast_one, Real.sqrt_eq_rpow]
    have hmain_ge : (p : ℝ) / (N : ℝ) ≤
        ((Module.finrank (ZMod p) (algebraicClosure (ZMod p) L_p) : ℝ) *
          (Nat.card (ConjClasses.carrier (ConjClasses.mk σ_p)) : ℝ) /
          (Module.finrank (RatFunc (ZMod p)) L_p : ℝ)) *
          ((Nat.card (ZMod p) : ℝ) ^ 1 / (1 : ℕ)) := by
      rw [hfL, hfinrank_Lp, hp_card]
      simp only [Nat.cast_one, one_mul, pow_one, div_one]
      calc (p : ℝ) / (N : ℝ) = (1 / (N : ℝ)) * (p : ℝ) := by ring
        _ ≤ ((Nat.card (ConjClasses.carrier (ConjClasses.mk σ_p)) : ℝ) / (N : ℝ)) * (p : ℝ) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hconj_ge1 hN_pos.le) hp_pos.le
    have herr_le :
        ((Module.finrank (ZMod p) (algebraicClosure (ZMod p) L_p) : ℝ) *
            (1 + 2 * (genus (algebraicClosure (ZMod p) L_p) L_p : ℝ)) +
          (Module.finrank (ZMod p) (algebraicClosure (ZMod p) L_p) : ℝ) *
            (Module.finrank (RatFunc (ZMod p)) L_p : ℝ) ^ 2 *
            ((Place.branchPlaces (k := ZMod p) (F := RatFunc (ZMod p)) (ZMod p) L_p).ncard : ℝ) +
          (Module.finrank (ZMod p) (algebraicClosure (ZMod p) L_p) : ℝ) *
            (Module.finrank (RatFunc (ZMod p)) L_p : ℝ) ^ 2 *
            (2 * (Module.finrank (ZMod p) (algebraicClosure (ZMod p) (RatFunc (ZMod p))) : ℝ) *
              (2 + 2 * (genus (algebraicClosure (ZMod p) (RatFunc (ZMod p)))
                (RatFunc (ZMod p)) : ℝ))) +
          (S_p.ncard : ℝ)) ≤ C_err := by
      rw [hfL, hfK, hgK, hfinrank_Lp]
      have hgL' : (genus (algebraicClosure (ZMod p) L_p) L_p : ℝ) ≤ ((M_g * N ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hgL
      have hbr' :
          ((Place.branchPlaces (k := ZMod p) (F := RatFunc (ZMod p)) (ZMod p) L_p).ncard : ℝ) ≤
            ((Δ_g.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast hbr
      have hS' : (S_p.ncard : ℝ) ≤ ((D_spec.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast hS_card
      dsimp only [C_err]
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, mul_zero, add_zero]
      nlinarith [sq_nonneg (N : ℝ)]
    have hcount_eq :
        TauCeti.FunctionField.chebotarevPlaceCount (ZMod p) (RatFunc (ZMod p)) L_p S_p
          (ConjClasses.mk σ_p) 1 = goodPlaces.ncard :=
      TauCeti.FunctionField.chebotarevPlaceCount_def (ZMod p) (RatFunc (ZMod p)) L_p S_p
        (ConjClasses.mk σ_p) 1
    have h2 := (abs_sub_le_iff.mp hcheb).2
    rw [hsqrt, hcount_eq] at h2
    have h3 := mul_le_mul_of_nonneg_right herr_le (Real.sqrt_nonneg (p : ℝ))
    have hC_err_nn : 0 ≤ C_err := by positivity
    have hsq_lt : 2 * (N : ℝ) * C_err ≤ Real.sqrt (p : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hp_large.le; rwa [Real.sqrt_sq (by positivity)] at h1
    have hsqrt_le : C_err * Real.sqrt (p : ℝ) ≤ (p : ℝ) / (2 * (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hsq_lt (Real.sqrt_nonneg (p : ℝ))
      rw [Real.mul_self_sqrt hp_pos.le] at hmul; linarith
    rw [hN_eq_G]
    have hhalf : (p : ℝ) / (N : ℝ) - (p : ℝ) / (2 * (N : ℝ)) = (p : ℝ) / (2 * (N : ℝ)) := by ring
    linarith
  let goodRes : Set (ZMod p) := {a : ZMod p | GoodFrobAt e p cg a}
  have hsub_places : goodPlaces ⊆
      (fun a : ZMod p ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) '' goodRes := by
    intro P_pl ⟨hPnotS, hPdeg, hPfrob⟩
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hPdeg with rfl | ⟨a, rfl⟩
    · exact absurd (Set.mem_insert _ _) hPnotS
    refine ⟨a, ?_, rfl⟩
    have hDspec_a : D_spec_p.eval a ≠ 0 := fun h0 ↦
      hPnotS (Set.mem_insert_of_mem _ ⟨a, h0, rfl⟩)
    have hD₁a_ne : D₁_p.eval a ≠ 0 := by
      rcases hD_spec_dvd_D₁ with ⟨q, hq⟩
      intro h0; apply hDspec_a
      have h1 := congrArg (fun u : ℤ[X] ↦ (u.map (Int.castRingHom (ZMod p))).eval a) hq
      simp only [Polynomial.map_mul, Polynomial.eval_mul] at h1
      change (D_spec.map (Int.castRingHom (ZMod p))).eval a = 0
      rw [h1, show (D₁.map (Int.castRingHom (ZMod p))).eval a = 0 from h0, zero_mul]
    have hΔa_ne : Δg_p.eval a ≠ 0 := by
      rcases hD_spec_dvd_Δg with ⟨q, hq⟩
      intro h0; apply hDspec_a
      have h1 := congrArg (fun u : ℤ[X] ↦ (u.map (Int.castRingHom (ZMod p))).eval a) hq
      simp only [Polynomial.map_mul, Polynomial.eval_mul] at h1
      change (D_spec.map (Int.castRingHom (ZMod p))).eval a = 0
      rw [h1, show (Δ_g.map (Int.castRingHom (ZMod p))).eval a = 0 from h0, zero_mul]
    obtain ⟨τ_p, hτp_conj, hτp_art⟩ := hPfrob
    let τ₁ : Γ := Φ_p.symm τ_p
    have hτ₁_eq : Φ_p τ₁ = τ_p := Φ_p.apply_symm_apply τ_p
    have hτ₁_conj : ConjClasses.mk (eG τ₁) = cg := by
      have h2 : IsConj τ_p σ_p :=
        ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hτp_conj)
      have h3 : IsConj τ₁ τ₀ := by
        have h := isConj_map_monoidHom h2 Φ_p.symm.toMonoidHom
        rwa [show Φ_p.symm.toMonoidHom σ_p = τ₀ from Φ_p.symm_apply_apply τ₀] at h
      have h4 : IsConj (eG τ₁) g₀ := by
        have h := isConj_map_monoidHom h3 eG.toMonoidHom
        rwa [show eG.toMonoidHom τ₀ = g₀ from eG.apply_symm_apply g₀] at h
      exact (ConjClasses.mk_eq_mk_iff_isConj.mpr h4).trans hg₀_eq
    obtain ⟨_, Q_p, hQp_res, hτp_dec, hfrob_Qp⟩ := hτp_art
    have hpoly_Qp : ∀ c : (ZMod p)[X],
        algebraMap (RatFunc (ZMod p)) L_p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) c) ∈
          Q_p.integers := fun c ↦ by
      refine (Place.mem_integers_restrict_iff (ZMod p) (RatFunc (ZMod p)) Q_p _).mp ?_
      rw [hQp_res, (Place.adicOfIrreducible (irreducible_X_sub_C a)).mem_integers_iff_ord_nonneg,
        Place.ord_adicOfIrreducible_algebraMap]
      exact Nat.cast_nonneg _
    let liftHom : (ZMod p)[X] →+* Q_p.integers :=
      { toFun := fun c ↦
          ⟨algebraMap (RatFunc (ZMod p)) L_p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) c),
            hpoly_Qp c⟩
        map_one' := by ext; simp
        map_mul' := fun x y ↦ by ext; simp
        map_zero' := by ext; simp
        map_add' := fun x y ↦ by ext; simp }
    have heval₂_lift : ∀ H : (ZMod p)[X][X],
        Polynomial.eval₂ ((algebraMap Q_p.integers L_p).comp liftHom) y_p H =
          Polynomial.aeval y_p (bivariateToRatFunc H) := fun H ↦
      (aeval_bivariateToRatFunc_eq_eval₂ y_p H).symm
    have hy_p_int : y_p ∈ Q_p.integers := by
      have hg_int : IsIntegral Q_p.integers y_p := ⟨g_p.map liftHom, hgp_monic.map liftHom, by
        rw [Polynomial.eval₂_map, heval₂_lift g_p, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]⟩
      exact IsIntegrallyClosed.isIntegral_iff.mp hg_int |>.elim fun x hx ↦ hx ▸ x.2
    let y_p_int : Q_p.integers := ⟨y_p, hy_p_int⟩
    let y_bar : Q_p.ResidueField := IsLocalRing.residue Q_p.integers y_p_int
    have hres_eval : ∀ H : (ZMod p)[X][X],
        IsLocalRing.residue Q_p.integers (Polynomial.eval₂ liftHom y_p_int H) =
          Polynomial.aeval y_bar (H.map (Polynomial.evalRingHom a)) := fun H ↦ by
      rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      congr 1
      exact eval_residue_of_adicOfIrreducible_X_sub_C hQp_res (H.coeff i) (hpoly_Qp (H.coeff i))
    have hy_bar_root : Polynomial.aeval y_bar (g_p.map (Polynomial.evalRingHom a)) = 0 := by
      rw [← hres_eval g_p]
      have h0 : Polynomial.eval₂ liftHom y_p_int g_p = 0 := by
        apply Subtype.ext
        change algebraMap Q_p.integers L_p (Polynomial.eval₂ liftHom y_p_int g_p) = 0
        rw [Polynomial.hom_eval₂, show algebraMap Q_p.integers L_p y_p_int = y_p from rfl,
          heval₂_lift g_p, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [h0, map_zero]
    have hy_bar_frob : algebraMap (ZMod p) Q_p.ResidueField (D₁_p.eval a) * y_bar ^ p =
        Polynomial.aeval y_bar
          ((mapIntBivariate (ZMod p) (P τ₁)).map (Polynomial.evalRingHom a)) := by
      let g_dec : Q_p.integers.decompositionSubgroup (RatFunc (ZMod p)) := ⟨τ_p, hτp_dec⟩
      have hid_int : liftHom D₁_p * (g_dec • y_p_int) =
          Polynomial.eval₂ liftHom y_p_int (mapIntBivariate (ZMod p) (P τ₁)) := by
        apply Subtype.ext
        change algebraMap Q_p.integers L_p (liftHom D₁_p * (g_dec • y_p_int)) =
          algebraMap Q_p.integers L_p
            (Polynomial.eval₂ liftHom y_p_int (mapIntBivariate (ZMod p) (P τ₁)))
        rw [map_mul, Polynomial.hom_eval₂, show algebraMap Q_p.integers L_p y_p_int = y_p from rfl,
          heval₂_lift]
        have hact : algebraMap Q_p.integers L_p (g_dec • y_p_int) = φ_p τ₁ := by
          change τ_p y_p = φ_p τ₁
          rw [← hτ₁_eq, ← hpb_p_gen]; exact hΦ_p τ₁
        change ψ_p D₁ * algebraMap Q_p.integers L_p (g_dec • y_p_int) = _
        rw [hact, mul_div_cancel₀ _ hd₁p_ne, hmap_p]
      have hres := congrArg (IsLocalRing.residue Q_p.integers) hid_int
      rw [map_mul, hres_eval,
        ← Place.residueAut_residue (RatFunc (ZMod p)) Q_p g_dec y_p_int,
        hfrob_Qp y_bar, Place.degree_adicOfIrreducible_X_sub_C a, pow_one, ZMod.card p] at hres
      have hd₁_res : IsLocalRing.residue Q_p.integers (liftHom D₁_p) =
          algebraMap (ZMod p) Q_p.ResidueField (D₁_p.eval a) :=
        eval_residue_of_adicOfIrreducible_X_sub_C hQp_res D₁_p (hpoly_Qp D₁_p)
      rwa [hd₁_res] at hres
    have _ : FiniteDimensional (ZMod p) Q_p.ResidueField :=
      Q_p.finiteDimensional_residueField
        ((isFunctionField_iff_functionField (k := ZMod p) (F := L_p)).mpr inferInstance)
    exact frobenius_at_spec_of_good_residue eG hg_monic hN_eq_fintype hbez_g hdvd_gProd hdvd_comp
      e he_spec hDspec_a hD₁a_ne hΔa_ne hτ₁_conj hy_bar_root hy_bar_frob
  have hgoodRes_fin : goodRes.Finite := Set.toFinite _
  have himg_fin :
      ((fun a : ZMod p ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) '' goodRes).Finite :=
    hgoodRes_fin.image _
  calc (p : ℝ) / (2 * (Nat.card G : ℝ))
      ≤ (goodPlaces.ncard : ℝ) := hgood_ge
    _ ≤ (((fun a : ZMod p ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) ''
          goodRes).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub_places himg_fin
    _ ≤ (goodRes.ncard : ℝ) := by exact_mod_cast Set.ncard_image_le hgoodRes_fin

/-- **Core canonical Galois equivariance and mod-`p` Frobenius density theorem** for integral monic
regular Galois models `f : (ℤ[X])[X]` for nontrivial groups `G` over `ℚ`. -/
theorem exists_canonical_galoisEquiv_and_modp_frobenius_density.{u}
    {f : (ℤ[X])[X]} {G : Type u} [Group G] [Nontrivial G]
    (hf : IsRegularGaloisModel f G) :
    ∃ (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
        (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G)
      (lam : ℕ),
      ∀ (p : ℕ), p.Prime → lam ≤ p → ∀ (cg : ConjClasses G),
        (p : ℝ) / (2 * (Nat.card G : ℝ)) ≤
          (({a : ZMod p |
            ∀ (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀),
              (t₀ : ZMod p) = a →
              let _ : FiniteDimensional ℚ (specSplittingField f t₀) :=
                finiteDimensional_specSplittingField f t₀
              let _ : NumberField (specSplittingField f t₀) :=
                NumberField.of_module_finite ℚ (specSplittingField f t₀)
              let _ : IsGalois ℚ (specSplittingField f t₀) :=
                isGalois_specSplittingField ht.1
              ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)), Ideal.absNorm 𝔭.asIdeal = p →
                𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ (specSplittingField f t₀) ∧
                ∀ (Q : HeightOneSpectrum (𝓞 (specSplittingField f t₀)))
                  [Q.asIdeal.LiesOver 𝔭.asIdeal]
                  (frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀),
                  IsArithFrobAt (𝓞 ℚ) frob Q.asIdeal →
                    ConjClasses.mk (e t₀ ht frob) = cg}).ncard : ℝ) := by
  classical
  rcases hf with ⟨hf_monic, hf_irr, hreg_L₀, ⟨eG⟩⟩
  let K₀ := RatFunc ℚ
  let L₀ := (genericRatFunc f).SplittingField
  have _ : FiniteDimensional K₀ L₀ :=
    Polynomial.IsSplittingField.finiteDimensional L₀ (genericRatFunc f)
  have _ : IsGalois K₀ L₀ := IsGalois.of_separable_splitting_field hf_irr.separable
  let Gal₀ := L₀ ≃ₐ[K₀] L₀
  have hf_full : IsRegularGaloisModel f G := ⟨hf_monic, hf_irr, hreg_L₀, ⟨eG⟩⟩
  obtain ⟨β, g, A_g, B_g, Δ_g, D₁, D_bad₀, P,
      hβ_int, hβ_top, hg_monic, hg_min, _, hg_abs_irr, hg_deg_ge2, hg_deg_eq,
      hΔ_ne, hbez_g, hD₁_ne, hD_bad₀_ne, hD_bad₀, hP_spec, hdvd_gProd, _, _⟩ :=
    exists_regularGaloisModel_primitiveData hf_full
  let N : ℕ := g.natDegree
  have hN_eq_fintype : N = Fintype.card Gal₀ := by
    rw [← Nat.card_eq_fintype_card]; exact hg_deg_eq
  have hN_eq_G : Nat.card G = N := by
    rw [← Nat.card_congr eG.toEquiv]; exact hg_deg_eq.symm
  obtain ⟨r, _, hf_prod⟩ := exists_splitting_prod_eq_of_roots_nodup
    (monic_genericRatFunc hf_monic) hf_irr.separable
    (Polynomial.IsSplittingField.splits L₀ (genericRatFunc f))
  have hfr_deg : (genericRatFunc f).natDegree = f.natDegree :=
    natDegree_genericRatFunc_of_monic hf_monic
  let r' : Fin f.natDegree → L₀ := fun j ↦ r (finCongr hfr_deg.symm j)
  have hf_prod' : (genericRatFunc f).map (algebraMap K₀ L₀) =
      ∏ j : Fin f.natDegree, (X - C (r' j)) := by
    rw [hf_prod]
    exact (Fintype.prod_equiv (finCongr hfr_deg.symm) _ _ fun _ ↦ rfl).symm
  obtain ⟨D_r, R, hD_r_ne, hR_spec⟩ := exists_poly_repr_of_mem_adjoin hβ_int hβ_top r'
  let fProdY : ((ℤ[X])[X])[X] := ∏ j : Fin f.natDegree, (C (C D_r) * X - C (R j))
  have hdvd_fProd : ∀ k : ℕ,
      g ∣ (C (D_r ^ f.natDegree * f.coeff k) - fProdY.coeff k) := fun k ↦ by
    refine dvd_of_aeval_root_eq_zero hg_monic hg_min ?_
    let ev_β : (ℤ[X])[X] →+* L₀ :=
      (Polynomial.aeval β).toRingHom.comp (Polynomial.mapRingHom intPolyToRatFunc)
    have hev_β : ∀ H : (ℤ[X])[X], ev_β H = Polynomial.aeval β (genericRatFunc H) := fun H ↦ by
      simp [ev_β, map_intPolyToRatFunc_eq_genericRatFunc]
    have hev_C : ∀ c : ℤ[X], ev_β (C c) = algebraMap K₀ L₀ (intPolyToRatFunc c) := fun c ↦ by
      simp [ev_β]; rfl
    let d_rL : L₀ := algebraMap K₀ L₀ (intPolyToRatFunc D_r)
    have hfProd_map : fProdY.map ev_β =
        C (d_rL ^ f.natDegree) * (genericRatFunc f).map (algebraMap K₀ L₀) := by
      rw [hf_prod']
      simp only [fProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      have hfac : ∀ j : Fin f.natDegree,
          C (ev_β (C D_r)) * X - C (ev_β (R j)) = C d_rL * (X - C (r' j)) := fun j ↦ by
        rw [hev_C, hev_β, ← hR_spec j, mul_sub, ← map_mul]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← map_pow]
    have hcoeff := congrArg (fun p : L₀[X] ↦ p.coeff k) hfProd_map
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, hev_β] at hcoeff
    have hfc : (genericRatFunc f).coeff k = intPolyToRatFunc (f.coeff k) := by
      rw [← map_intPolyToRatFunc_eq_genericRatFunc f, Polynomial.coeff_map]
    rw [map_sub genericRatFunc, map_sub, hcoeff, ← hev_β, hev_C, map_mul, map_pow,
      map_mul, map_pow, hfc, sub_self]
  have hdvd_comp : ∀ σ τ : Gal₀,
      g ∣ (compPoly D₁ P σ τ - C (D₁ ^ (P σ).natDegree) * P (τ * σ)) := fun σ τ ↦ by
    refine dvd_of_aeval_root_eq_zero hg_monic hg_min ?_
    let ψ_L₀ : ℤ[X] →+* L₀ := (algebraMap K₀ L₀).comp intPolyToRatFunc
    have hd₁L_ne : ψ_L₀ D₁ ≠ 0 := by
      intro h0
      have h1 : intPolyToRatFunc D₁ = 0 :=
        FaithfulSMul.algebraMap_injective K₀ L₀ (h0.trans (map_zero _).symm)
      exact hD₁_ne (intPolyToRatFunc_injective (h1.trans intPolyToRatFunc.map_zero.symm))
    have hmap_aeval : ∀ (x : L₀) (H : (ℤ[X])[X]),
        Polynomial.aeval x (genericRatFunc H) = Polynomial.eval x (H.map ψ_L₀) := fun x H ↦ by
      rw [Polynomial.eval_map]; exact aeval_genericRatFunc_eq_eval₂ x H
    have hP_eval : ∀ γ : Gal₀, Polynomial.eval β ((P γ).map ψ_L₀) = ψ_L₀ D₁ * γ β := fun γ ↦ by
      rw [← hmap_aeval, ← hP_spec γ]; rfl
    have hcomp_val : Polynomial.eval β ((compPoly D₁ P σ τ).map ψ_L₀) =
        (ψ_L₀ D₁) ^ (P σ).natDegree * (ψ_L₀ D₁ * (τ * σ) β) := by
      rw [eval_compPoly_field D₁ P σ τ ψ_L₀ hd₁L_ne β, hP_eval τ, mul_div_cancel_left₀ _ hd₁L_ne]
      congr 1
      have h1 := congrArg τ (hP_spec σ)
      rw [map_mul, AlgEquiv.commutes, ← Polynomial.aeval_algHom_apply] at h1
      change ψ_L₀ D₁ * (τ * σ) β = Polynomial.aeval (τ β) (genericRatFunc (P σ)) at h1
      rw [h1, hmap_aeval]
    rw [hmap_aeval, Polynomial.map_sub, Polynomial.eval_sub, hcomp_val, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, map_pow, hP_eval (τ * σ), sub_self]
  let D_spec : ℤ[X] := D_bad₀ * D_r * D₁ * Δ_g
  have hD_spec_ne : D_spec ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD_bad₀_ne hD_r_ne) hD₁_ne) hΔ_ne
  let hspec_data := spec_galoisEquiv_of_ne_zero eG hf_monic hg_monic hg_deg_ge2 hN_eq_fintype
    hN_eq_G hbez_g hD_bad₀ hdvd_fProd hdvd_gProd hdvd_comp
  let e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G := fun t₀ ht ↦
    if hD : D_spec.eval t₀ ≠ 0 then (hspec_data t₀ ht hD).choose_spec.choose
    else Classical.choice ht.2
  have he_spec : ∀ (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀), D_spec.eval t₀ ≠ 0 →
      ∃ β_E : specSplittingField f t₀, minpoly ℚ β_E = specRat g t₀ ∧ ℚ⟮β_E⟯ = ⊤ ∧
        (∀ frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀,
          algebraMap ℤ (specSplittingField f t₀) (D₁.eval t₀) * frob β_E =
            Polynomial.aeval β_E (specRat (P (eG.symm (e t₀ ht frob))) t₀)) :=
    fun t₀ ht hD ↦ ⟨(hspec_data t₀ ht hD).choose, by
      have heq : e t₀ ht = (hspec_data t₀ ht hD).choose_spec.choose :=
        dite_eq_left_of_eq_true (eq_true hD)
      simpa [heq] using (hspec_data t₀ ht hD).choose_spec.choose_spec⟩
  obtain ⟨BN_g, hBg_pos, hBg_bn⟩ := bertini_noether_exists_bound hg_monic hg_abs_irr
  let B_all : ℕ :=
    BN_g * D₁.leadingCoeff.natAbs * Δ_g.leadingCoeff.natAbs * D_spec.leadingCoeff.natAbs
  have hB_pos : 0 < B_all :=
    mul_pos (mul_pos (mul_pos hBg_pos (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr
      hD₁_ne))) (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hΔ_ne)))
      (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hD_spec_ne))
  let M_g : ℕ := (Finset.range (N + 1)).sup (fun j ↦ (g.coeff j).natDegree)
  let C_err : ℝ := (1 + 2 * ((M_g * N ^ 2 : ℕ) : ℝ)) +
    (N : ℝ) ^ 2 * ((Δ_g.natDegree + 1 : ℕ) : ℝ) +
    (N : ℝ) ^ 2 * 4 + ((D_spec.natDegree + 1 : ℕ) : ℝ)
  let lam : ℕ := max (B_all + 1) (Nat.ceil ((2 * (N : ℝ) * C_err) ^ 2) + 1)
  refine ⟨e, lam, fun p hp hlam cg ↦ ?_⟩
  have _ : Fact p.Prime := ⟨hp⟩
  have hndvd_B : ¬ (p ∣ B_all) := fun h ↦ by
    have hle := Nat.le_of_dvd hB_pos h
    have hgt : B_all < p := lt_of_lt_of_le (Nat.lt_succ_self B_all) ((le_max_left _ _).trans hlam)
    omega
  have hgp_alg_irr : Irreducible ((mapIntBivariate (ZMod p) g).map
      (Polynomial.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) := by
    rw [← mapIntBivariate_algClosure_zmod p g]
    exact hBg_bn p (fun h ↦ hndvd_B (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h _) _) _))
  have hp_large : (2 * (N : ℝ) * C_err) ^ 2 < (p : ℝ) :=
    (Nat.le_ceil _).trans_lt (by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hlam))
  exact modp_frobenius_density_at_prime eG hg_monic hg_deg_ge2 hN_eq_fintype hN_eq_G
    hbez_g hdvd_gProd hdvd_comp ⟨D_bad₀ * D_r * Δ_g, by dsimp only [D_spec]; ring⟩
    ⟨D_bad₀ * D_r * D₁, by dsimp only [D_spec]; ring⟩ e he_spec hgp_alg_irr
    (map_intCast_ne_zero_of_not_dvd_leadingCoeff p fun h ↦ hndvd_B (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _) _) _))
    (map_intCast_ne_zero_of_not_dvd_leadingCoeff p fun h ↦ hndvd_B (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _) _))
    (map_intCast_ne_zero_of_not_dvd_leadingCoeff p fun h ↦
      hndvd_B (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _))
    hp_large cg

end CoreDensity

end PaperLib
