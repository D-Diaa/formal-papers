/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.GrothendieckResidue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Basic
import PaperLib.AlgebraicGeometry.Singularity.KoszulBezoutian

/-!
# Algebraic Construction of the Grothendieck Local Residue Trace

Provides a self-contained algebraic construction of the Grothendieck local residue trace on the
Milnor algebra `RingTheory.MilnorAlgebra (partialDeriv 0) f` of any isolated complex hypersurface
singularity germ `f : TauCeti.analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))`, proved wholly
under standard Lean axioms via the Scheja–Storch method:

1. **Monomial residue functional** (`PaperLib.SingularityTheory.monomialResidueFunc`):
   rescaling the Brieskorn–Pham residue trace of `∑ z_i^{M + 1}` yields a functional `ρ_M` on
   `analyticGerms ℂ 0` vanishing on `(z_0^M, …, z_n^M)` and extracting the `(M-1, …, M-1)` Taylor
   coefficient on polynomials.
2. **Algebraic Grothendieck local residue trace**
   (`PaperLib.SingularityTheory.grothendieckLocalResidueTrace`):
   defined via any monomial transition matrix `z_i^M = ∑_j A_{ij} ∂_j f` by `h ↦ ρ_M (det A * h)`.
   Koszul determinant uniqueness (`PaperLib.SingularityTheory.koszul_det_sub_det_mem_span`) proves
   independence of `(M, A)`, the Jacobian transformation law, Brieskorn–Pham normalization, and
   Morse specialization.
3. **Scheja–Storch Bezoutian proof of Gorenstein nondegeneracy and Hessian trace formula**
   (`PaperLib.SingularityTheory.isGorensteinTrace_and_det_hessian_grothendieckLocalResidueTrace`):
   polynomial approximation modulo a high power of the maximal ideal together with
   `PaperLib.SingularityTheory.isGorensteinTrace_and_trace_eval_of_reproducing` establishes both
   `Algebra.IsGorensteinTrace (grothendieckLocalResidueTrace hf)` and `τ([det H(f)]) = μ(f)`.

## Main definitions

- `PaperLib.SingularityTheory.monomialResidueFunc`
- `PaperLib.SingularityTheory.grothendieckLocalResidueTrace`

## Main results

- `PaperLib.SingularityTheory.grothendieckLocalResidueTrace_eq_of_matrix`
- `PaperLib.SingularityTheory.grothendieckLocalResidueTrace_transformation`
- `PaperLib.SingularityTheory.grothendieckLocalResidueTrace_brieskornPhamGerm`
- `PaperLib.SingularityTheory.grothendieckLocalResidueTrace_eq_morseResidueTrace`
- `PaperLib.SingularityTheory.isGorensteinTrace_and_det_hessian_grothendieckLocalResidueTrace`
- `PaperLib.SingularityTheory.exists_grothendieckLocalResidueTrace`

## References

- G. Scheja & U. Storch (1975), *Über Spurfunktionen bei vollständigen Durchschnitten*,
  J. Reine Angew. Math. 278/279, pp. 174–190, doi:10.1515/crll.1975.278-279.174.
- P. Griffiths & J. Harris (1994), *Principles of Algebraic Geometry*, Wiley Classics Library,
  Ch. 5, §1, pp. 655–662, doi:10.1002/9781118032527.
-/

public section

open Finset Function Set
open scoped BigOperators

namespace PaperLib.SingularityTheory

noncomputable section AlgebraicGrothendieckTrace

open TauCeti TauCeti.analyticGerms

private abbrev GermRing (n : ℕ) :=
  analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))

private lemma equivFunOnFinite_symm_apply {α : Type*} [Finite α] (f : α → ℕ) (i : α) :
    Finsupp.equivFunOnFinite.symm f i = f i := rfl

private lemma monomial_single_one {m : ℕ} (k : Fin m) (r : ℕ) :
    MvPolynomial.monomial (Finsupp.single k r) (1 : ℂ) = MvPolynomial.X k ^ r := by
  rw [MvPolynomial.X_pow_eq_monomial]

private lemma exists_aeval_sub_mem_maximalIdeal_pow_aux {n : ℕ} :
    ∀ (N : ℕ) (φ : GermRing n), ∃ P : MvPolynomial (Fin (n + 1)) ℂ,
      φ - MvPolynomial.aeval (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))) P ∈
        IsLocalRing.maximalIdeal (GermRing n) ^ N
  | 0, _ => ⟨0, by simp⟩
  | N + 1, φ => by
    let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
    let c₀ : ℂ := analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) φ
    have hmem : φ - algebraMap ℂ _ c₀ ∈ IsLocalRing.maximalIdeal (GermRing n) := by
      rw [mem_maximalIdeal_iff, map_sub, eval_algebraMap, sub_self]
    rw [maximalIdeal_eq_span_euclideanCoord, Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨q, hq⟩ := hmem
    choose Q hQ using fun i ↦ exists_aeval_sub_mem_maximalIdeal_pow_aux N (q i)
    refine ⟨MvPolynomial.C c₀ + ∑ i : Fin (n + 1), MvPolynomial.X i * Q i, ?_⟩
    have hφ : φ = algebraMap ℂ _ c₀ + ∑ i : Fin (n + 1), q i * z i :=
      (eq_add_of_sub_eq hq.symm).trans (add_comm _ _)
    have hexp : φ - MvPolynomial.aeval z
        (MvPolynomial.C c₀ + ∑ i : Fin (n + 1), MvPolynomial.X i * Q i) =
        ∑ i : Fin (n + 1), z i * (q i - MvPolynomial.aeval z (Q i)) := by
      conv_lhs => rw [hφ]
      simp only [map_add, MvPolynomial.aeval_C, map_sum, map_mul, MvPolynomial.aeval_X]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, pow_succ']
    exact sum_mem fun i _ ↦ Ideal.mul_mem_mul (euclideanCoord_mem_maximalIdeal 0 i) (hQ i)

private lemma maximalIdeal_pow_le_span_coord_pow {n : ℕ} (M : ℕ) :
    IsLocalRing.maximalIdeal (GermRing n) ^ ((n + 1) * M + 1) ≤
      Ideal.span (Set.range fun i : Fin (n + 1) ↦
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ M) := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  have hpow_span : ∀ k : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal (GermRing n) ^ k,
      x ∈ Ideal.span (Set.range fun r : Fin k → Fin (n + 1) ↦ ∏ m : Fin k, z (r m)) := by
    intro k; induction k with
    | zero =>
      intro x _; rw [← mul_one x]
      exact Ideal.mul_mem_left _ x (Ideal.subset_span ⟨Fin.elim0, by simp⟩)
    | succ k ih =>
      intro x hx; rw [pow_succ'] at hx
      refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_) (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      rw [maximalIdeal_eq_span_euclideanCoord] at hu; have hv' := ih v hv
      refine Submodule.span_induction (fun _ hux ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁) hu
      obtain ⟨i, rfl⟩ := hux
      refine Submodule.span_induction (fun _ hvy ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁) hv'
      obtain ⟨r, rfl⟩ := hvy; refine Ideal.subset_span ⟨Fin.cons i r, ?_⟩
      dsimp only; rw [Fin.prod_univ_succ]; rfl
  intro x hx; refine Ideal.span_le.mpr ?_ (hpow_span ((n + 1) * M + 1) x hx)
  rintro _ ⟨r, rfl⟩
  let cnt : Fin (n + 1) → ℕ := fun i ↦ (Finset.univ.filter fun m ↦ r m = i).card
  have hsum_cnt : ∑ i : Fin (n + 1), cnt i = (n + 1) * M + 1 := by
    simpa [cnt] using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin ((n + 1) * M + 1)))) (f := r)
      (t := Finset.univ) (fun m _ ↦ Finset.mem_univ (r m))).symm
  have hex : ∃ i : Fin (n + 1), M ≤ cnt i := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_lt
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hprod_eq : (∏ m : Fin ((n + 1) * M + 1), z (r m)) = ∏ i : Fin (n + 1), z i ^ cnt i := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := r)
      (fun m _ ↦ Finset.mem_univ (r m))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl fun m hm ↦ show z (r m) = z i by rw [(Finset.mem_filter.mp hm).2],
      Finset.prod_const]
  dsimp only; rw [hprod_eq]
  obtain ⟨q, hq⟩ := (pow_dvd_pow (z i₀) hi₀).trans
    (Finset.dvd_prod_of_mem (fun i ↦ z i ^ cnt i) (Finset.mem_univ i₀))
  rw [hq, mul_comm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₀, rfl⟩)

/-- **Monomial residue functional** `ρ_M : analyticGerms ℂ 0 →ₗ[ℂ] ℂ` for `M ≥ 1`, obtained by
rescaling the Brieskorn–Pham residue trace of `∑_{i=0}^n z_i^{M + 1}` by `(M + 1)^{n + 1}`. -/
def monomialResidueFunc (n M : ℕ) (hM : 1 ≤ M) :
    analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) →ₗ[ℂ] ℂ :=
  ((M + 1 : ℂ) ^ (n + 1)) •
    ((_root_.SingularityTheory.brieskornPhamGermResidueTrace (n := n) (fun _ ↦ M + 1)
        (fun _ ↦ by omega)).comp
      (RingTheory.mkMilnor (partialDeriv 0)
        (_root_.SingularityTheory.brieskornPhamGerm (n := n) (fun _ ↦ M + 1))).toLinearMap)

private lemma monomialResidueFunc_eq_zero_of_mem_span {n M : ℕ} (hM : 1 ≤ M) {h : GermRing n}
    (hh : h ∈ Ideal.span (Set.range fun i : Fin (n + 1) ↦
      euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ M)) :
    monomialResidueFunc n M hM h = 0 := by
  let g := _root_.SingularityTheory.brieskornPhamGerm (n := n) (fun _ ↦ M + 1)
  have hJ : RingTheory.jacobianIdeal (partialDeriv 0) g =
      Ideal.span (Set.range fun i : Fin (n + 1) ↦
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ M) := by
    simpa only [g, Nat.add_sub_cancel] using
      _root_.SingularityTheory.jacobianIdeal_brieskornPhamGerm (n := n)
        (a := fun _ ↦ M + 1) (fun _ ↦ by omega)
  have hmk : RingTheory.mkMilnor (partialDeriv 0) g h = 0 := by
    rw [← map_zero (RingTheory.mkMilnor (partialDeriv 0) g), RingTheory.mkMilnor_eq_iff, sub_zero,
      hJ]
    exact hh
  simp only [monomialResidueFunc, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]
  change (M + 1 : ℂ) ^ (n + 1) •
    _root_.SingularityTheory.brieskornPhamGermResidueTrace (fun _ ↦ M + 1) (fun _ ↦ by omega)
      (RingTheory.mkMilnor (partialDeriv 0) g h) = 0
  rw [hmk, map_zero, smul_zero]

private lemma monomialResidueFunc_aeval {n M : ℕ} (hM : 1 ≤ M)
    (P : MvPolynomial (Fin (n + 1)) ℂ) :
    monomialResidueFunc n M hM
        (MvPolynomial.aeval (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))) P) =
      P.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ M - 1) := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let topDeg : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ M - 1
  change _ = P.coeff topDeg
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmon_aeval : MvPolynomial.aeval z (MvPolynomial.monomial d c) =
        c • ∏ i : Fin (n + 1), z i ^ d i := by
      rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
      congr 1
      rw [Finsupp.prod]
      exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hmon_aeval, map_smul, MvPolynomial.coeff_monomial]
    by_cases hlt : ∀ i : Fin (n + 1), d i < M
    · let m : ∀ _i : Fin (n + 1), Fin ((M + 1) - 1) := fun i ↦ ⟨d i, by have := hlt i; omega⟩
      have htr := _root_.SingularityTheory.brieskornPhamGermResidueTrace_monomial
        (n := n) (a := fun _ ↦ M + 1) (fun _ ↦ by omega) m
      have hne : ((M + 1 : ℂ) ^ (n + 1)) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_add_one_ne_zero M)
      have hval : monomialResidueFunc n M hM (∏ i : Fin (n + 1), z i ^ d i) =
          if m = MvPolynomial.brieskornPhamSocleIndex (fun _ : Fin (n + 1) ↦ (by omega : 2 ≤ M + 1))
          then 1 else 0 := by
        simp only [monomialResidueFunc, LinearMap.smul_apply, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, smul_eq_mul]
        change (M + 1 : ℂ) ^ (n + 1) *
          _root_.SingularityTheory.brieskornPhamGermResidueTrace (fun _ ↦ M + 1) (fun _ ↦ by omega)
            (RingTheory.mkMilnor (partialDeriv 0) _ (∏ i : Fin (n + 1), z i ^ (m i : ℕ))) = _
        rw [htr]
        split_ifs
        · simp only [Nat.cast_add, Nat.cast_one, Finset.prod_const, Finset.card_fin]
          exact mul_inv_cancel₀ hne
        · rw [mul_zero]
      have hiff : m = MvPolynomial.brieskornPhamSocleIndex
          (fun _ : Fin (n + 1) ↦ (by omega : 2 ≤ M + 1)) ↔ d = topDeg := by
        constructor
        · intro hm
          ext i
          have hi := congrArg (fun f : (∀ _ : Fin (n + 1), Fin ((M + 1) - 1)) ↦ (f i : ℕ)) hm
          simp only [m, MvPolynomial.brieskornPhamSocleIndex_val, topDeg,
            equivFunOnFinite_symm_apply] at hi ⊢
          omega
        · intro hd
          funext i; apply Fin.ext
          have hi := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i) hd
          simp only [topDeg, equivFunOnFinite_symm_apply] at hi
          simp only [m, MvPolynomial.brieskornPhamSocleIndex_val, hi]
          omega
      rw [hval, smul_eq_mul]
      by_cases hd : d = topDeg
      · simp only [hiff.mpr hd, hd, ↓reduceIte, mul_one]
      · simp only [mt hiff.mp hd, hd, ↓reduceIte, mul_zero]
    · push Not at hlt
      obtain ⟨i₀, hi₀⟩ := hlt
      have hmem : (∏ i : Fin (n + 1), z i ^ d i) ∈
          Ideal.span (Set.range fun i : Fin (n + 1) ↦ z i ^ M) := by
        obtain ⟨q, hq⟩ := (pow_dvd_pow (z i₀) hi₀).trans
          (Finset.dvd_prod_of_mem (fun i ↦ z i ^ d i) (Finset.mem_univ i₀))
        rw [hq, mul_comm]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₀, rfl⟩)
      have hne : d ≠ topDeg := fun hd ↦ by
        have hi := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i₀) hd
        simp only [topDeg, equivFunOnFinite_symm_apply] at hi
        omega
      simp only [monomialResidueFunc_eq_zero_of_mem_span hM hmem, smul_zero, hne, ↓reduceIte]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]

private lemma monomialResidueFunc_mul_prod_pow {n M M' : ℕ} (hM : 1 ≤ M) (hle : M ≤ M')
    (h : GermRing n) :
    monomialResidueFunc n M' (le_trans hM hle)
        ((∏ i : Fin (n + 1),
          euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ (M' - M)) * h) =
      monomialResidueFunc n M hM h := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  obtain ⟨P, hP⟩ := exists_aeval_sub_mem_maximalIdeal_pow_aux ((n + 1) * M + 1) h
  have hP_span : h - MvPolynomial.aeval z P ∈
      Ideal.span (Set.range fun i : Fin (n + 1) ↦ z i ^ M) :=
    maximalIdeal_pow_le_span_coord_pow M hP
  have hprod_span : (∏ i : Fin (n + 1), z i ^ (M' - M)) * (h - MvPolynomial.aeval z P) ∈
      Ideal.span (Set.range fun i : Fin (n + 1) ↦ z i ^ M') := by
    rw [Ideal.mem_span_range_iff_exists_fun] at hP_span
    obtain ⟨c, hc⟩ := hP_span
    rw [← hc, Finset.mul_sum]
    refine sum_mem fun i _ ↦ ?_
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j : Fin (n + 1) ↦ z j ^ (M' - M))
      (Finset.mem_univ i)
    have hexp : M' - M + M = M' := Nat.sub_add_cancel hle
    have hmul : (∏ j : Fin (n + 1), z j ^ (M' - M)) * (c i * z i ^ M) =
        (q * c i) * z i ^ M' := by
      conv_rhs => rw [← hexp, pow_add]
      rw [hq]
      ring
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hL : monomialResidueFunc n M' (le_trans hM hle)
      ((∏ i : Fin (n + 1), z i ^ (M' - M)) * h) =
      monomialResidueFunc n M' (le_trans hM hle)
        ((∏ i : Fin (n + 1), z i ^ (M' - M)) * MvPolynomial.aeval z P) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← mul_sub]
    exact monomialResidueFunc_eq_zero_of_mem_span (le_trans hM hle) hprod_span
  have hR : monomialResidueFunc n M hM h =
      monomialResidueFunc n M hM (MvPolynomial.aeval z P) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact monomialResidueFunc_eq_zero_of_mem_span hM hP_span
  rw [hL, hR]
  let dShift : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ M' - M
  have hprod_aeval : (∏ i : Fin (n + 1), z i ^ (M' - M)) * MvPolynomial.aeval z P =
      MvPolynomial.aeval z (MvPolynomial.monomial dShift (1 : ℂ) * P) := by
    rw [map_mul, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
    congr 1
    exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      have h0 : M' - M = 0 := Finsupp.notMem_support_iff.mp hi
      rw [h0, pow_zero]).symm
  rw [hprod_aeval, monomialResidueFunc_aeval, monomialResidueFunc_aeval]
  have hdeg : (Finsupp.equivFunOnFinite.symm fun _ : Fin (n + 1) ↦ M' - 1) =
      dShift + Finsupp.equivFunOnFinite.symm fun _ ↦ M - 1 := by
    ext i
    simp only [dShift, Finsupp.add_apply, equivFunOnFinite_symm_apply]
    omega
  rw [hdeg, MvPolynomial.coeff_monomial_mul', one_mul]
  simp only [le_self_add, ↓reduceIte, add_tsub_cancel_left]

private lemma monomialResidueFunc_one {n : ℕ} (h : GermRing n) :
    monomialResidueFunc n 1 le_rfl h =
      analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) h := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  have hsub : h - algebraMap ℂ (GermRing n) (analyticGerms.eval 0 h) ∈
      Ideal.span (Set.range fun i : Fin (n + 1) ↦ z i ^ 1) := by
    simp only [pow_one]
    rw [← maximalIdeal_eq_span_euclideanCoord, mem_maximalIdeal_iff, map_sub, eval_algebraMap,
      sub_self]
  have h0 := monomialResidueFunc_eq_zero_of_mem_span (n := n) (M := 1) le_rfl hsub
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  have hc : algebraMap ℂ (GermRing n) (analyticGerms.eval 0 h) =
      MvPolynomial.aeval z (MvPolynomial.C (analyticGerms.eval 0 h)) := by simp
  rw [hc, monomialResidueFunc_aeval]
  have hzero : (Finsupp.equivFunOnFinite.symm fun _ : Fin (n + 1) ↦ 1 - 1) = 0 := by
    ext i; simp
  simp only [hzero, MvPolynomial.coeff_C, ↓reduceIte]

private lemma det_mul_mem_span_of_eq_sum {R : Type*} [CommRing R] {m : ℕ}
    {x y : Fin m → R} {A : Matrix (Fin m) (Fin m) R}
    (hA : ∀ i, y i = ∑ j, A i j * x j) {h : R} (hh : h ∈ Ideal.span (Set.range x)) :
    A.det * h ∈ Ideal.span (Set.range y) := by
  rw [Ideal.mem_span_range_iff_exists_fun] at hh
  obtain ⟨c, rfl⟩ := hh
  rw [Finset.mul_sum]
  refine sum_mem fun k _ ↦ ?_
  have hk : A.det * x k = ∑ i : Fin m, A.adjugate k i * y i := by
    calc A.det * x k
        = ∑ j : Fin m, (A.det • (1 : Matrix (Fin m) (Fin m) R)) k j * x j := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Ne.symm hjk]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
      _ = ∑ j : Fin m, (A.adjugate * A) k j * x j := by rw [Matrix.adjugate_mul]
      _ = ∑ j : Fin m, ∑ i : Fin m, (A.adjugate k i * A i j) * x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ i : Fin m, ∑ j : Fin m, A.adjugate k i * (A i j * x j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      _ = ∑ i : Fin m, A.adjugate k i * y i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, ← hA i]
  rw [show A.det * (c k * x k) = c k * (A.det * x k) by ring, hk, Finset.mul_sum]
  exact sum_mem fun i _ ↦ by
    rw [← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma exists_monomial_transition {n : ℕ} {f : GermRing n}
    (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f) :
    ∃ (M : ℕ) (_ : 1 ≤ M) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n)),
      ∀ i : Fin (n + 1),
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ M =
          ∑ j : Fin (n + 1), A i j * partialDeriv 0 j f := by
  have hlen : Module.length ℂ
      (GermRing n ⧸ RingTheory.jacobianIdeal (partialDeriv 0) f) < ⊤ := by
    rw [← (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).toLinearEquiv.length_eq,
      ← RingTheory.milnorNumber_def]
    exact hf.milnorNumber_lt_top
  obtain ⟨N, -, hN⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_length_lt_top hlen
  let M := max N 1
  have hM : 1 ≤ M := le_max_right N 1
  have hmem : ∀ i : Fin (n + 1),
      euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ M ∈
        Ideal.span (Set.range fun j : Fin (n + 1) ↦ partialDeriv 0 j f) := fun i ↦ by
    rw [← RingTheory.jacobianIdeal_def]
    exact hN (Ideal.pow_le_pow_right (le_max_left N 1)
      (Ideal.pow_mem_pow (euclideanCoord_mem_maximalIdeal 0 i) M))
  choose A hA using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hmem i)
  exact ⟨M, hM, Matrix.of A, fun i ↦ (hA i).symm⟩

/-- **Algebraic Grothendieck local residue trace** on `MilnorAlgebra (partialDeriv 0) f`, defined
by lifting `h ↦ monomialResidueFunc n M hM (A.det * h)` along any monomial transition matrix `A`
with `z_i^M = ∑_j A_{ij} ∂_j f`. -/
def grothendieckLocalResidueTrace {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f) :
    RingTheory.MilnorAlgebra (partialDeriv 0) f →ₗ[ℂ] ℂ :=
  let M := (exists_monomial_transition hf).choose
  let hM := (exists_monomial_transition hf).choose_spec.choose
  let A := (exists_monomial_transition hf).choose_spec.choose_spec.choose
  let hA := (exists_monomial_transition hf).choose_spec.choose_spec.choose_spec
  RingTheory.liftMilnorLinear (partialDeriv 0) f
    ((monomialResidueFunc n M hM).comp ((LinearMap.mulLeft ℂ A.det)))
    fun h hh ↦ by
      rw [RingTheory.jacobianIdeal_def] at hh
      exact monomialResidueFunc_eq_zero_of_mem_span hM (det_mul_mem_span_of_eq_sum hA hh)

/-- **Independence of monomial transition matrix**: for any `M ≥ 1` and any matrix `B` with
`z_i^M = ∑_j B_{ij} ∂_j f`, `grothendieckLocalResidueTrace hf [h] = ρ_M (det B * h)`. -/
theorem grothendieckLocalResidueTrace_eq_of_matrix {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f)
    {M : ℕ} (hM : 1 ≤ M)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))))
    (hB : ∀ i : Fin (n + 1),
      euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ M =
        ∑ j : Fin (n + 1), B i j * partialDeriv 0 j f)
    (h : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    grothendieckLocalResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f h) =
      monomialResidueFunc n M hM (B.det * h) := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let M₀ := (exists_monomial_transition hf).choose
  let hM₀ := (exists_monomial_transition hf).choose_spec.choose
  let A₀ := (exists_monomial_transition hf).choose_spec.choose_spec.choose
  have hA₀ : ∀ i : Fin (n + 1), z i ^ M₀ = ∑ j, A₀ i j * partialDeriv 0 j f :=
    (exists_monomial_transition hf).choose_spec.choose_spec.choose_spec
  unfold grothendieckLocalResidueTrace
  rw [RingTheory.liftMilnorLinear_mkMilnor]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  change monomialResidueFunc n M₀ hM₀ (A₀.det * h) = monomialResidueFunc n M hM (B.det * h)
  let L := max M₀ M
  have hL₀ : M₀ ≤ L := le_max_left M₀ M
  have hL : M ≤ L := le_max_right M₀ M
  have hL1 : 1 ≤ L := le_trans hM₀ hL₀
  let D₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n) :=
    Matrix.diagonal fun i ↦ z i ^ (L - M₀)
  let D₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n) :=
    Matrix.diagonal fun i ↦ z i ^ (L - M)
  have hD₁A : ∀ i : Fin (n + 1), z i ^ L = ∑ j, (D₁ * A₀) i j * partialDeriv 0 j f := fun i ↦ by
    simp only [D₁, Matrix.diagonal_mul, mul_assoc, ← Finset.mul_sum, ← hA₀ i, ← pow_add,
      Nat.sub_add_cancel hL₀]
  have hD₂B : ∀ i : Fin (n + 1), z i ^ L = ∑ j, (D₂ * B) i j * partialDeriv 0 j f := fun i ↦ by
    simp only [D₂, z, Matrix.diagonal_mul, mul_assoc, ← Finset.mul_sum, ← hB i, ← pow_add,
      Nat.sub_add_cancel hL]
  have hdet_sub : (D₁ * A₀).det - (D₂ * B).det ∈
      Ideal.span (Set.range fun i : Fin (n + 1) ↦ z i ^ L) :=
    koszul_det_sub_det_mem_span (fun j ↦ partialDeriv 0 j f) (fun i ↦ z i ^ L)
      hf.isRegular_partialDeriv.toIsWeaklyRegular (D₁ * A₀) (D₂ * B) hD₁A hD₂B
  have hdiff0 : monomialResidueFunc n L hL1 (((D₁ * A₀).det - (D₂ * B).det) * h) = 0 :=
    monomialResidueFunc_eq_zero_of_mem_span hL1 (Ideal.mul_mem_right h _ hdet_sub)
  rw [sub_mul, map_sub, sub_eq_zero] at hdiff0
  rw [← monomialResidueFunc_mul_prod_pow hM₀ hL₀ (A₀.det * h),
    ← monomialResidueFunc_mul_prod_pow hM hL (B.det * h)]
  have h1 : (∏ i : Fin (n + 1), z i ^ (L - M₀)) * (A₀.det * h) = (D₁ * A₀).det * h := by
    rw [Matrix.det_mul, Matrix.det_diagonal, mul_assoc]
  have h2 : (∏ i : Fin (n + 1), z i ^ (L - M)) * (B.det * h) = (D₂ * B).det * h := by
    rw [Matrix.det_mul, Matrix.det_diagonal, mul_assoc]
  rw [h1, h2, hdiff0]

/-- **Jacobian transformation law** for `grothendieckLocalResidueTrace`. -/
theorem grothendieckLocalResidueTrace_transformation {n : ℕ}
    {f g : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f)
    (hg : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm g)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))))
    (hC : ∀ i : Fin (n + 1), partialDeriv 0 i g = ∑ j, C i j * partialDeriv 0 j f)
    (h : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    grothendieckLocalResidueTrace hg (RingTheory.mkMilnor (partialDeriv 0) g (C.det * h)) =
      grothendieckLocalResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f h) := by
  obtain ⟨M, hM, B, hB⟩ := exists_monomial_transition hg
  have hBC : ∀ i : Fin (n + 1),
      euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ M =
        ∑ k : Fin (n + 1), (B * C) i k * partialDeriv 0 k f := fun i ↦ by
    calc euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ M
        = ∑ j, B i j * partialDeriv 0 j g := hB i
      _ = ∑ j, B i j * ∑ k, C j k * partialDeriv 0 k f :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hC j]
      _ = ∑ j, ∑ k, (B i j * C j k) * partialDeriv 0 k f :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ k, (∑ j, B i j * C j k) * partialDeriv 0 k f := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ k, (B * C) i k * partialDeriv 0 k f := rfl
  rw [grothendieckLocalResidueTrace_eq_of_matrix hg hM B hB,
    grothendieckLocalResidueTrace_eq_of_matrix hf hM (B * C) hBC,
    Matrix.det_mul, mul_assoc]

/-- **Brieskorn–Pham normalization** of `grothendieckLocalResidueTrace`. -/
theorem grothendieckLocalResidueTrace_brieskornPhamGerm {n : ℕ}
    (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i) :
    grothendieckLocalResidueTrace
        (_root_.SingularityTheory.isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha) =
      _root_.SingularityTheory.brieskornPhamGermResidueTrace a ha := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let M : ℕ := Finset.univ.sup a
  have hM_ge : ∀ i : Fin (n + 1), a i ≤ M := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  have hM1 : 1 ≤ M := le_trans (by have := ha 0; omega) (hM_ge 0)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n) :=
    Matrix.diagonal fun i ↦ algebraMap ℂ _ (a i : ℂ)⁻¹ * z i ^ (M - (a i - 1))
  have hA : ∀ i : Fin (n + 1), z i ^ M =
      ∑ j, A i j * partialDeriv 0 j (_root_.SingularityTheory.brieskornPhamGerm a) := fun i ↦ by
    have ha_ne : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha i; omega)
    rw [Finset.sum_eq_single i]
    · simp only [A, Matrix.diagonal_apply_eq,
        _root_.SingularityTheory.partialDeriv_brieskornPhamGerm]
      have hexp : M - (a i - 1) + (a i - 1) = M := Nat.sub_add_cancel (by have := hM_ge i; omega)
      calc z i ^ M = 1 * z i ^ (M - (a i - 1) + (a i - 1)) := by rw [one_mul, hexp]
        _ = (algebraMap ℂ (GermRing n) (a i : ℂ)⁻¹ * algebraMap ℂ _ (a i : ℂ)) *
              (z i ^ (M - (a i - 1)) * z i ^ (a i - 1)) := by
            rw [← map_mul, inv_mul_cancel₀ ha_ne, map_one, pow_add]
        _ = (algebraMap ℂ (GermRing n) (a i : ℂ)⁻¹ * z i ^ (M - (a i - 1))) *
              (algebraMap ℂ _ (a i : ℂ) * z i ^ (a i - 1)) := by ring
    · intro j _ hji; simp [A, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  refine (_root_.SingularityTheory.brieskornPhamGermMilnorBasis a
    (fun i ↦ by have := ha i; omega)).ext fun m ↦ ?_
  rw [_root_.SingularityTheory.brieskornPhamGermMilnorBasis_apply,
    grothendieckLocalResidueTrace_eq_of_matrix _ hM1 A hA,
    _root_.SingularityTheory.brieskornPhamGermResidueTrace_monomial]
  have hdet : A.det * (∏ i : Fin (n + 1), z i ^ (m i : ℕ)) =
      ((∏ i : Fin (n + 1), (a i : ℂ))⁻¹) •
        (∏ i : Fin (n + 1), z i ^ (M - (a i - 1) + (m i : ℕ))) := by
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, mul_assoc, ← Finset.prod_mul_distrib,
      Algebra.smul_def, ← map_prod, ← Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (pow_add _ _ _).symm
  rw [hdet, map_smul]
  let d : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ M - (a i - 1) + (m i : ℕ)
  have hprod_aeval : (∏ i : Fin (n + 1), z i ^ (M - (a i - 1) + (m i : ℕ))) =
      MvPolynomial.aeval z (MvPolynomial.monomial d (1 : ℂ)) := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
    exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      have h0 : M - (a i - 1) + (m i : ℕ) = 0 := Finsupp.notMem_support_iff.mp hi
      rw [h0, pow_zero]).symm
  rw [hprod_aeval, monomialResidueFunc_aeval, MvPolynomial.coeff_monomial, smul_eq_mul]
  have hiff : d = Finsupp.equivFunOnFinite.symm (fun _ : Fin (n + 1) ↦ M - 1) ↔
      m = MvPolynomial.brieskornPhamSocleIndex ha := by
    constructor
    · intro hd
      funext i; apply Fin.ext
      have hi := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i) hd
      simp only [d, equivFunOnFinite_symm_apply] at hi
      rw [MvPolynomial.brieskornPhamSocleIndex_val]
      have := hM_ge i; have := ha i; omega
    · intro hm
      ext i
      have hi := congrArg (fun f : (∀ j : Fin (n + 1), Fin (a j - 1)) ↦ (f i : ℕ)) hm
      simp only [d, equivFunOnFinite_symm_apply,
        MvPolynomial.brieskornPhamSocleIndex_val] at hi ⊢
      have := hM_ge i; have := ha i; omega
  by_cases hm : m = MvPolynomial.brieskornPhamSocleIndex ha
  · simp only [hiff.mpr hm, hm, ↓reduceIte, mul_one]
  · simp only [mt hiff.mp hm, hm, ↓reduceIte, mul_zero]

/-- **Morse Hessian specialization** of `grothendieckLocalResidueTrace`. -/
theorem grothendieckLocalResidueTrace_eq_morseResidueTrace {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f)
    (hM : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1)))
      (Matrix.det (TauCeti.hessian (partialDeriv 0) f)) ≠ 0) :
    grothendieckLocalResidueTrace hf =
      _root_.SingularityTheory.morseResidueTrace hf.mem_maximalIdeal_sq := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  have hmem : ∀ i : Fin (n + 1),
      partialDeriv 0 i f ∈ Ideal.span (Set.range z) := fun i ↦ by
    rw [← maximalIdeal_eq_span_euclideanCoord]
    exact hf.jacobianIdeal_le_maximalIdeal (RingTheory.derivation_mem_jacobianIdeal _ _ i)
  choose B hB using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hmem i)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n) := Matrix.of B
  have hM_eq : ∀ i, partialDeriv 0 i f = ∑ j, M i j * z j := fun i ↦ (hB i).symm
  have hM_eval : ∀ i k : Fin (n + 1),
      analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) (M i k) =
        analyticGerms.eval 0 (TauCeti.hessian (partialDeriv 0) f k i) := fun i k ↦ by
    have hderiv := congrArg (fun g ↦ analyticGerms.eval 0 (partialDeriv 0 k g)) (hM_eq i)
    rw [map_sum, map_sum] at hderiv
    have hsum : ∑ j : Fin (n + 1), analyticGerms.eval 0 (partialDeriv 0 k (M i j * z j)) =
        analyticGerms.eval 0 (M i k) := by
      rw [Finset.sum_eq_single k]
      · simp [z, Derivation.leibniz, partialDeriv_euclideanCoord, eval_euclideanCoord]
      · intro j _ hjk
        simp [z, Derivation.leibniz, partialDeriv_euclideanCoord, eval_euclideanCoord, Ne.symm hjk]
      · intro hnk; exact absurd (Finset.mem_univ k) hnk
    rw [hsum] at hderiv
    rw [TauCeti.hessian_apply]
    exact hderiv.symm
  have hdet_eval : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) M.det =
      analyticGerms.eval 0 (Matrix.det (TauCeti.hessian (partialDeriv 0) f)) := by
    let ev0 : GermRing n →+* ℂ :=
      (analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1)))).toRingHom
    change ev0 M.det = ev0 (TauCeti.hessian (partialDeriv 0) f).det
    rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_transpose]
    congr 1; ext i k
    exact hM_eval k i
  have hunit : IsUnit M.det := isUnit_iff.mpr (by rw [hdet_eval]; exact hM)
  have hinv_z : ∀ i : Fin (n + 1), z i ^ 1 = ∑ j, M⁻¹ i j * partialDeriv 0 j f := fun i ↦ by
    rw [pow_one]
    calc z i = ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n)) i j * z j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hni; exact absurd (Finset.mem_univ i) hni
      _ = ∑ j, (M⁻¹ * M) i j * z j := by rw [Matrix.nonsing_inv_mul M hunit]
      _ = ∑ j, ∑ k, (M⁻¹ i k * M k j) * z j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ k, ∑ j, M⁻¹ i k * (M k j * z j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      _ = ∑ k, M⁻¹ i k * partialDeriv 0 k f :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, ← hM_eq k]
  refine RingTheory.milnorAlgebra_linearMap_ext (LinearMap.ext fun h ↦ ?_)
  change grothendieckLocalResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f h) =
    _root_.SingularityTheory.morseResidueTrace hf.mem_maximalIdeal_sq
      (RingTheory.mkMilnor (partialDeriv 0) f h)
  rw [grothendieckLocalResidueTrace_eq_of_matrix hf le_rfl M⁻¹ hinv_z h,
    monomialResidueFunc_one, map_mul, _root_.SingularityTheory.morseResidueTrace_mkMilnor]
  congr 1
  have hmul : analyticGerms.eval 0 M⁻¹.det * analyticGerms.eval 0 M.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Matrix.nonsing_inv_mul M hunit, Matrix.det_one, map_one]
  rw [hdet_eval] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

/-! #### Scheja–Storch Bezoutian Proof of Gorenstein Nondegeneracy and Hessian Trace Formula -/

private lemma partialDeriv_mem_maximalIdeal_pow {n : ℕ} (j : Fin (n + 1)) :
    ∀ (r : ℕ) {h : GermRing n},
      h ∈ IsLocalRing.maximalIdeal (GermRing n) ^ (r + 1) →
      partialDeriv 0 j h ∈ IsLocalRing.maximalIdeal (GermRing n) ^ r
  | 0, _, _ => by rw [pow_zero, Ideal.one_eq_top]; trivial
  | r + 1, h, hh => by
    rw [pow_succ] at hh
    refine Submodule.mul_induction_on hh (fun u hu v hv ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 : u * partialDeriv 0 j v ∈ IsLocalRing.maximalIdeal (GermRing n) ^ (r + 1) :=
      Ideal.mul_mem_right _ _ hu
    have h2 : v * partialDeriv 0 j u ∈ IsLocalRing.maximalIdeal (GermRing n) ^ (r + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hv (partialDeriv_mem_maximalIdeal_pow j r hu)
    exact add_mem h1 h2

private lemma partialDeriv_pow_mem_maximalIdeal_pow {n : ℕ} (j : Fin (n + 1)) :
    ∀ (k r : ℕ) {h : GermRing n},
      h ∈ IsLocalRing.maximalIdeal (GermRing n) ^ (r + k) →
      ((partialDeriv 0 j).toLinearMap ^ k) h ∈ IsLocalRing.maximalIdeal (GermRing n) ^ r
  | 0, r, _, hh => by simpa using hh
  | k + 1, r, h, hh => by
    rw [pow_succ', mul_apply_eq_comp]
    change partialDeriv 0 j (((partialDeriv 0 j).toLinearMap ^ k) h) ∈ _
    have hprev := partialDeriv_pow_mem_maximalIdeal_pow j k (r + 1)
      (by rwa [show r + 1 + k = r + (k + 1) by omega])
    exact partialDeriv_mem_maximalIdeal_pow j r hprev

private lemma partialDeriv_aeval {n : ℕ} (j : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) ℂ) :
    partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) j
        (MvPolynomial.aeval (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))) P) =
      MvPolynomial.aeval (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))))
        (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q ihP ihQ => simp [ihP, ihQ]
  | mul_X P i ihP =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, ihP, smul_eq_mul,
      partialDeriv_euclideanCoord, MvPolynomial.pderiv_X, Pi.single_apply, map_add]
    by_cases hji : j = i
    · subst hji; simp [mul_comm]
    · simp [hji, Ne.symm hji]

private def iterPartialDeriv {n : ℕ} (m : Fin (n + 1) → ℕ) :
    List (Fin (n + 1)) → (GermRing n →ₗ[ℂ] GermRing n)
  | [] => LinearMap.id
  | i :: tl => ((partialDeriv 0 i).toLinearMap ^ m i).comp (iterPartialDeriv m tl)

private def iterPderiv {n : ℕ} (m : Fin (n + 1) → ℕ) :
    List (Fin (n + 1)) → (MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
  | [] => LinearMap.id
  | i :: tl => ((MvPolynomial.pderiv (R := ℂ) i).toLinearMap ^ m i).comp (iterPderiv m tl)

private lemma iterPartialDeriv_mem_maximalIdeal_pow {n : ℕ} (m : Fin (n + 1) → ℕ) :
    ∀ (l : List (Fin (n + 1))) (r : ℕ) {h : GermRing n},
      h ∈ IsLocalRing.maximalIdeal (GermRing n) ^ (r + (l.map m).sum) →
      iterPartialDeriv m l h ∈ IsLocalRing.maximalIdeal (GermRing n) ^ r
  | [], r, _, hh => by simpa [iterPartialDeriv] using hh
  | i :: tl, r, h, hh => by
    simp only [List.map_cons, List.sum_cons, iterPartialDeriv, LinearMap.comp_apply] at hh ⊢
    have htl := iterPartialDeriv_mem_maximalIdeal_pow m tl (r + m i)
      (by rwa [show r + m i + (tl.map m).sum = r + (m i + (tl.map m).sum) by omega])
    exact partialDeriv_pow_mem_maximalIdeal_pow i (m i) r htl

private lemma partialDeriv_pow_aeval {n : ℕ} (j : Fin (n + 1)) :
    ∀ (k : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ),
      ((partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) j).toLinearMap ^ k)
          (MvPolynomial.aeval (euclideanCoord 0) P) =
        MvPolynomial.aeval (euclideanCoord 0)
          (((MvPolynomial.pderiv j).toLinearMap ^ k) P)
  | 0, _ => rfl
  | k + 1, P => by
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
      partialDeriv_pow_aeval j k P]
    exact partialDeriv_aeval j _

private lemma pderiv_pow_monomial {m : ℕ} (j : Fin m) :
    ∀ (k : ℕ) (d : Fin m →₀ ℕ) (c : ℂ),
      (((MvPolynomial.pderiv (R := ℂ) j).toLinearMap ^ k) (MvPolynomial.monomial d c)) =
        MvPolynomial.monomial (d - Finsupp.single j k)
          ((Nat.descFactorial (d j) k : ℂ) * c)
  | 0, d, c => by simp
  | k + 1, d, c => by
    rw [pow_succ', mul_apply_eq_comp, pderiv_pow_monomial j k d c]
    change MvPolynomial.pderiv j _ = _
    rw [MvPolynomial.pderiv_monomial]
    by_cases hle : d j ≤ k
    · have h0 : (d - Finsupp.single j k) j = 0 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [h0, Nat.cast_zero, mul_zero, map_zero,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul, map_zero]
    · have hsub : d - Finsupp.single j k - Finsupp.single j 1 = d - Finsupp.single j (k + 1) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hij]
      rw [hsub]
      congr 1
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.descFactorial_succ, Nat.cast_mul]
      ring

private lemma iterPderiv_eval_zero {n : ℕ} (m : Fin (n + 1) → ℕ)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1)))
        (iterPartialDeriv m (List.finRange (n + 1))
          (MvPolynomial.aeval (euclideanCoord 0) Q)) =
      (∏ i : Fin (n + 1), ((m i).factorial : ℂ)) *
        Q.coeff (Finsupp.equivFunOnFinite.symm m) := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  have hcomm : ∀ l : List (Fin (n + 1)), ∀ P : MvPolynomial (Fin (n + 1)) ℂ,
      iterPartialDeriv m l (MvPolynomial.aeval z P) = MvPolynomial.aeval z (iterPderiv m l P) := by
    intro l
    induction l with
    | nil => intro P; rfl
    | cons i tl ih =>
      intro P
      simp only [iterPartialDeriv, iterPderiv, LinearMap.comp_apply, ih]
      exact partialDeriv_pow_aeval i (m i) _
  rw [hcomm]
  have heval0 : ∀ P : MvPolynomial (Fin (n + 1)) ℂ,
      analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) (MvPolynomial.aeval z P) =
        MvPolynomial.constantCoeff P := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X P₁ i ih₁ => simp [z, ih₁]
  rw [heval0]
  have hmon : ∀ (l : List (Fin (n + 1))), l.Nodup →
      ∀ (d : Fin (n + 1) →₀ ℕ) (c : ℂ),
        iterPderiv m l (MvPolynomial.monomial d c) =
          MvPolynomial.monomial (d - (l.map fun i ↦ Finsupp.single i (m i)).sum)
            ((l.map fun i ↦ (Nat.descFactorial (d i) (m i) : ℂ)).prod * c) := by
    intro l
    induction l with
    | nil => intro _ d c; simp [iterPderiv]
    | cons i tl ih =>
      intro hnd d c
      obtain ⟨hi_not, hnd_tl⟩ := List.nodup_cons.mp hnd
      simp only [iterPderiv, LinearMap.comp_apply, ih hnd_tl d c, pderiv_pow_monomial,
        List.map_cons, List.sum_cons, List.prod_cons]
      have hsub_i : (d - (tl.map fun j ↦ Finsupp.single j (m j)).sum) i = d i := by
        have h0 : ((tl.map fun j ↦ Finsupp.single j (m j)).sum) i = 0 := by
          clear ih hnd hnd_tl
          induction tl with
          | nil => simp
          | cons j tl' iht =>
            rw [List.mem_cons, not_or] at hi_not
            simp [hi_not.1, iht hi_not.2]
        simp [h0]
      have hsub_eq : d - (tl.map fun j ↦ Finsupp.single j (m j)).sum - Finsupp.single i (m i) =
          d - (Finsupp.single i (m i) + (tl.map fun j ↦ Finsupp.single j (m j)).sum) := by
        ext j
        simp only [Finsupp.tsub_apply, Finsupp.add_apply]
        omega
      rw [hsub_i, hsub_eq, mul_assoc]
  induction Q using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [hmon _ (List.nodup_finRange (n + 1)), MvPolynomial.constantCoeff_monomial,
      MvPolynomial.coeff_monomial]
    have hsum_single : ((List.finRange (n + 1)).map fun i ↦ Finsupp.single i (m i)).sum =
        Finsupp.equivFunOnFinite.symm m := by
      ext j
      have haux : ∀ (l : List (Fin (n + 1))), l.Nodup →
          ((l.map fun i ↦ Finsupp.single i (m i)).sum) j = if j ∈ l then m j else 0 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons i tl ih =>
          intro hnd
          obtain ⟨hi, htl⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih htl, List.mem_cons]
          by_cases hji : j = i
          · subst hji; simp [hi]
          · simp [hji]
      rw [haux _ (List.nodup_finRange (n + 1)), equivFunOnFinite_symm_apply]
      simp [List.mem_finRange j]
    rw [hsum_single]
    by_cases hd : d = Finsupp.equivFunOnFinite.symm m
    · subst hd
      simp only [tsub_self, ↓reduceIte]
      congr 1
      rw [← Fin.prod_univ_def]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp [Nat.descFactorial_self]
    · simp only [hd, ↓reduceIte, mul_zero]
      by_cases hle : d ≤ Finsupp.equivFunOnFinite.symm m
      · rw [tsub_eq_zero_iff_le.mpr hle]
        simp only [↓reduceIte]
        have hex : ∃ i : Fin (n + 1), d i < m i := by
          by_contra! hge
          apply hd; ext i
          exact le_antisymm (hle i) (hge i)
        obtain ⟨i₀, hi₀⟩ := hex
        have hprod0 : ((List.finRange (n + 1)).map
            fun i ↦ (Nat.descFactorial (d i) (m i) : ℂ)).prod = 0 :=
          List.prod_eq_zero (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, by
            rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi₀, Nat.cast_zero]⟩)
        rw [hprod0, zero_mul]
      · have hne : d - Finsupp.equivFunOnFinite.symm m ≠ 0 := mt tsub_eq_zero_iff_le.mp hle
        simp [hne]
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, ih₁, ih₂]

private lemma coeff_eq_zero_of_aeval_mem_maximalIdeal_pow {n K : ℕ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ}
    (hQ : MvPolynomial.aeval (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))) Q ∈
      IsLocalRing.maximalIdeal (GermRing n) ^ K)
    {d : Fin (n + 1) →₀ ℕ} (hd : ∑ i : Fin (n + 1), d i < K) :
    Q.coeff d = 0 := by
  let m : Fin (n + 1) → ℕ := fun i ↦ d i
  have hm_sum : ((List.finRange (n + 1)).map m).sum = ∑ i : Fin (n + 1), d i := by
    rw [← Fin.sum_univ_def]
  have hmem : iterPartialDeriv m (List.finRange (n + 1))
      (MvPolynomial.aeval (euclideanCoord 0) Q) ∈
      IsLocalRing.maximalIdeal (GermRing n) ^ 1 :=
    iterPartialDeriv_mem_maximalIdeal_pow m (List.finRange (n + 1)) 1
      (Ideal.pow_le_pow_right (by omega : 1 + ((List.finRange (n + 1)).map m).sum ≤ K) hQ)
  rw [pow_one, mem_maximalIdeal_iff] at hmem
  rw [iterPderiv_eval_zero] at hmem
  have hfac : (∏ i : Fin (n + 1), ((m i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h0 := (mul_eq_zero.mp hmem).resolve_left hfac
  have heq : Finsupp.equivFunOnFinite.symm m = d := by ext i; simp [m]
  rwa [heq] at h0

private lemma exists_eq_sum_mul_X_pow_of_aeval_mem_pow {n M : ℕ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ}
    (hQ : MvPolynomial.aeval (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))) Q ∈
      IsLocalRing.maximalIdeal (GermRing n) ^ (2 * (n + 1) * M + 1)) :
    ∃ row : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ,
      (∀ k, row k ∈ Ideal.span (Set.range fun j : Fin (n + 1) ↦
        (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℂ) ^ M)) ∧
      Q = ∑ k : Fin (n + 1), row k * MvPolynomial.X k ^ M := by
  classical
  have hdeg : ∀ d ∈ Q.support, ∃ k : Fin (n + 1), 2 * M ≤ d k := fun d hd ↦ by
    have hge : 2 * (n + 1) * M + 1 ≤ ∑ i : Fin (n + 1), d i := by
      by_contra! hlt
      exact MvPolynomial.mem_support_iff.mp hd
        (coeff_eq_zero_of_aeval_mem_maximalIdeal_pow hQ hlt)
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_lt
    nlinarith
  choose idx hidx using fun d : Q.support ↦ hdeg d.1 d.2
  let row : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun k ↦
    ∑ d ∈ Q.support.attach.filter (fun d ↦ idx d = k),
      MvPolynomial.monomial (d.1 - Finsupp.single k M) (Q.coeff d.1)
  refine ⟨row, fun k ↦ sum_mem fun d hd ↦ ?_, ?_⟩
  · have hdk : idx d = k := (Finset.mem_filter.mp hd).2
    have h2M : 2 * M ≤ d.1 k := hdk ▸ hidx d
    have hdecomp : d.1 - Finsupp.single k M =
        (d.1 - Finsupp.single k (2 * M)) + Finsupp.single k M := by
      ext i
      by_cases hik : i = k
      · subst hik
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      · simp [hik]
    rw [hdecomp, ← mul_one (Q.coeff d.1), ← MvPolynomial.monomial_mul_monomial, monomial_single_one]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · conv_lhs => rw [MvPolynomial.as_sum Q]
    rw [← Finset.sum_attach (s := Q.support)]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := idx)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdk : idx d = k := (Finset.mem_filter.mp hd).2
    have h2M : 2 * M ≤ d.1 k := hdk ▸ hidx d
    rw [← monomial_single_one, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e ↦ MvPolynomial.monomial e (Q.coeff d.1)) ?_
    ext i
    by_cases hik : i = k
    · subst hik
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [hik]

private lemma one_sub_matrix_det_sub_one_mem {R : Type*} [CommRing R] {m : ℕ}
    (I : Ideal R) (D : Matrix (Fin m) (Fin m) R) (hD : ∀ i j, D i j ∈ I) :
    (1 - D).det - 1 ∈ I := by
  let π := Ideal.Quotient.mk I
  have hπM : π.mapMatrix (1 - D) = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.one_apply, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hD i j), sub_zero]
    split_ifs <;> simp
  have hπdet : π (1 - D).det = 1 := by
    rw [RingHom.map_det, hπM, Matrix.det_one]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hπdet, map_one, sub_self]

private lemma sum_one_mul_vec {R : Type*} [Semiring R] {m : ℕ} (v : Fin m → R) (i : Fin m) :
    ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) R) i j * v j = v i := by
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp

private lemma sum_mul_matrix_vec {R : Type*} [Semiring R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) (v : Fin m → R) (i : Fin m) :
    ∑ k, (A * B) i k * v k = ∑ j, A i j * ∑ k, B j k * v k := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma exists_mem_jacobianIdeal_sq_rep {n : ℕ} {f : GermRing n}
    {x : GermRing n} (hx : x ∈ RingTheory.jacobianIdeal (partialDeriv 0) f ^ 2) :
    ∃ row : Fin (n + 1) → GermRing n,
      (∀ j, row j ∈ RingTheory.jacobianIdeal (partialDeriv 0) f) ∧
      x = ∑ j, row j * partialDeriv 0 j f := by
  rw [sq] at hx
  refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_)
    (fun _ _ ⟨r₁, hr₁, hx₁⟩ ⟨r₂, hr₂, hx₂⟩ ↦
      ⟨r₁ + r₂, fun j ↦ add_mem (hr₁ j) (hr₂ j), by
        rw [hx₁, hx₂, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (add_mul _ _ _).symm⟩)
  rw [RingTheory.jacobianIdeal_def] at hv
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv
  exact ⟨fun j ↦ u * c j, fun j ↦ Ideal.mul_mem_right _ _ hu, by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm⟩

private lemma trace_eq_of_unit_perturb {n M : ℕ} {f : GermRing n}
    (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f) (hM1 : 1 ≤ M)
    (T C : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n))
    (g : Fin (n + 1) → GermRing n)
    (hT : ∀ i, euclideanCoord 0 i ^ M = ∑ j, T i j * partialDeriv 0 j f)
    (h1C_eq : ∀ i, g i = ∑ j, (1 + C) i j * partialDeriv 0 j f)
    (h1C_det_sub : (1 + C).det - 1 ∈ RingTheory.jacobianIdeal (partialDeriv 0) f)
    (h1C_unit : IsUnit (1 + C).det) :
    (∀ i, euclideanCoord 0 i ^ M = ∑ j, (T * (1 + C)⁻¹) i j * g j) ∧
    (∀ h : GermRing n,
      grothendieckLocalResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f h) =
        monomialResidueFunc n M hM1 ((T * (1 + C)⁻¹).det * h)) := by
  have hAhat_mul : (T * (1 + C)⁻¹) * (1 + C) = T := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1C_unit, Matrix.mul_one]
  have hAhat : ∀ i, euclideanCoord 0 i ^ M = ∑ j, (T * (1 + C)⁻¹) i j * g j := fun i ↦ by
    conv_lhs => rw [hT i, ← hAhat_mul, sum_mul_matrix_vec]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← h1C_eq j]
  refine ⟨hAhat, fun h ↦ ?_⟩
  have hAhat_T : (T * (1 + C)⁻¹).det * (1 + C).det = T.det := by
    rw [← Matrix.det_mul, hAhat_mul]
  rw [grothendieckLocalResidueTrace_eq_of_matrix hf hM1 T hT h]
  apply sub_eq_zero.mp; rw [← map_sub]
  refine monomialResidueFunc_eq_zero_of_mem_span hM1 ?_
  have hJ_le : RingTheory.jacobianIdeal (partialDeriv 0) f ≤ Ideal.span (Set.range g) := by
    rw [RingTheory.jacobianIdeal_def]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have hfk : partialDeriv 0 k f = ∑ j, (1 + C)⁻¹ k j * g j := by
      conv_lhs => rw [← sum_one_mul_vec (fun l ↦ partialDeriv 0 l f) k,
        ← Matrix.nonsing_inv_mul (1 + C) h1C_unit, sum_mul_matrix_vec]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← h1C_eq j]
    dsimp only; rw [hfk]
    exact sum_mem fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hdet_mul := det_mul_mem_span_of_eq_sum hAhat
    (hJ_le (Ideal.mul_mem_right h _ h1C_det_sub))
  have heq : (T * (1 + C)⁻¹).det * (((1 + C).det - 1) * h) =
      T.det * h - (T * (1 + C)⁻¹).det * h := by
    rw [sub_mul, one_mul, mul_sub, ← mul_assoc, hAhat_T]
  rwa [heq] at hdet_mul

private lemma exists_poly_approx_P {n : ℕ} {f : GermRing n}
    (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f) :
    ∃ (M : ℕ) (hM1 : 1 ≤ M)
      (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
      (Ahat : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n)),
      IsLocalRing.maximalIdeal (GermRing n) ^ M ≤ RingTheory.jacobianIdeal (partialDeriv 0) f ∧
      (∀ i, MvPolynomial.aeval (euclideanCoord 0) (P i) - partialDeriv 0 i f ∈
        IsLocalRing.maximalIdeal (GermRing n) ^ (2 * (n + 1) * M + 1)) ∧
      (∀ i, MvPolynomial.aeval (euclideanCoord 0) (P i) ∈
        RingTheory.jacobianIdeal (partialDeriv 0) f) ∧
      (∀ i, euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ M =
        ∑ j, Ahat i j * MvPolynomial.aeval (euclideanCoord 0) (P j)) ∧
      (∀ h : GermRing n,
        grothendieckLocalResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f h) =
          monomialResidueFunc n M hM1 (Ahat.det * h)) := by
  have hlen : Module.length ℂ (GermRing n ⧸ RingTheory.jacobianIdeal (partialDeriv 0) f) < ⊤ := by
    rw [← (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).toLinearEquiv.length_eq,
      ← RingTheory.milnorNumber_def]
    exact hf.milnorNumber_lt_top
  obtain ⟨N, -, hN⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_length_lt_top hlen
  let M : ℕ := max N 1
  have hM1 : 1 ≤ M := le_max_right N 1
  have h𝔪M_le : IsLocalRing.maximalIdeal (GermRing n) ^ M ≤
      RingTheory.jacobianIdeal (partialDeriv 0) f :=
    le_trans (Ideal.pow_le_pow_right (le_max_left N 1)) hN
  have hzM_mem : ∀ i : Fin (n + 1),
      euclideanCoord 0 i ^ M ∈ Ideal.span (Set.range fun j : Fin (n + 1) ↦ partialDeriv 0 j f) :=
    fun i ↦ by
      rw [← RingTheory.jacobianIdeal_def]
      exact h𝔪M_le (Ideal.pow_mem_pow (euclideanCoord_mem_maximalIdeal 0 i) M)
  choose T_row hT_row using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hzM_mem i)
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n) := Matrix.of T_row
  have hT : ∀ i, euclideanCoord 0 i ^ M = ∑ j, T i j * partialDeriv 0 j f :=
    fun i ↦ (hT_row i).symm
  let K : ℕ := 2 * (n + 1) * M + 1
  choose P hP using fun i : Fin (n + 1) ↦
    exists_aeval_sub_mem_maximalIdeal_pow_aux K (partialDeriv 0 i f)
  have hP_sub : ∀ i, MvPolynomial.aeval (euclideanCoord 0) (P i) - partialDeriv 0 i f ∈
      IsLocalRing.maximalIdeal (GermRing n) ^ K := fun i ↦ by
    have hneg := neg_mem (hP i); rwa [neg_sub] at hneg
  have hP_sub_sq : ∀ i : Fin (n + 1),
      MvPolynomial.aeval (euclideanCoord 0) (P i) - partialDeriv 0 i f ∈
        RingTheory.jacobianIdeal (partialDeriv 0) f ^ 2 := fun i ↦ by
    have hsq : IsLocalRing.maximalIdeal (GermRing n) ^ K ≤
        RingTheory.jacobianIdeal (partialDeriv 0) f ^ 2 := by
      calc IsLocalRing.maximalIdeal (GermRing n) ^ K
          ≤ IsLocalRing.maximalIdeal (GermRing n) ^ (2 * M) :=
            Ideal.pow_le_pow_right (by dsimp only [K]; nlinarith)
        _ = (IsLocalRing.maximalIdeal (GermRing n) ^ M) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ RingTheory.jacobianIdeal (partialDeriv 0) f ^ 2 := by
            rw [sq, sq]; exact Ideal.mul_mono h𝔪M_le h𝔪M_le
    exact hsq (hP_sub i)
  choose C_row hC_mem hC_eq using fun i ↦ exists_mem_jacobianIdeal_sq_rep (hP_sub_sq i)
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) (GermRing n) := Matrix.of C_row
  have h1C_eq : ∀ i, MvPolynomial.aeval (euclideanCoord 0) (P i) =
      ∑ j, (1 + C) i j * partialDeriv 0 j f := fun i ↦ by
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      sum_one_mul_vec (fun j ↦ partialDeriv 0 j f) i, C, Matrix.of_apply, ← hC_eq i,
      add_sub_cancel]
  have h1C_det_sub : (1 + C).det - 1 ∈ RingTheory.jacobianIdeal (partialDeriv 0) f := by
    have h := one_sub_matrix_det_sub_one_mem (RingTheory.jacobianIdeal (partialDeriv 0) f) (-C)
      (fun i j ↦ neg_mem (hC_mem i j))
    rwa [sub_neg_eq_add] at h
  have h1C_unit : IsUnit (1 + C).det := by
    refine isUnit_iff.mpr ?_
    have hev := mem_maximalIdeal_iff.mp (hf.jacobianIdeal_le_maximalIdeal h1C_det_sub)
    rw [map_sub, map_one, sub_eq_zero] at hev
    rw [hev]; exact one_ne_zero
  obtain ⟨hAhat, hτ⟩ := trace_eq_of_unit_perturb hf hM1 T C
    (fun i ↦ MvPolynomial.aeval (euclideanCoord 0) (P i)) hT h1C_eq h1C_det_sub h1C_unit
  refine ⟨M, hM1, P, T * (1 + C)⁻¹, h𝔪M_le, hP_sub, ?_, hAhat, hτ⟩
  intro i; rw [h1C_eq i]
  exact sum_mem fun j _ ↦ Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ _ j)

private lemma exists_poly_approx_data {n : ℕ} {f : GermRing n}
    (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f) :
    ∃ (M : ℕ) (hM1 : 1 ≤ M)
      (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
      (AtildeMat D : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℂ)),
      IsLocalRing.maximalIdeal (GermRing n) ^ M ≤ RingTheory.jacobianIdeal (partialDeriv 0) f ∧
      (∀ i, MvPolynomial.aeval (euclideanCoord 0) (P i) - partialDeriv 0 i f ∈
        IsLocalRing.maximalIdeal (GermRing n) ^ (2 * (n + 1) * M + 1)) ∧
      (∀ i, MvPolynomial.aeval (euclideanCoord 0) (P i) ∈
        RingTheory.jacobianIdeal (partialDeriv 0) f) ∧
      (∀ i j, D i j ∈ Ideal.span (Set.range fun k : Fin (n + 1) ↦
        (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ^ M)) ∧
      (∀ i, ∑ k, (1 - D) i k * MvPolynomial.X k ^ M = ∑ j, AtildeMat i j * P j) ∧
      (∀ h : GermRing n,
        grothendieckLocalResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f h) =
          monomialResidueFunc n M hM1
            (MvPolynomial.aeval (euclideanCoord 0) AtildeMat.det * h)) := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  obtain ⟨M, hM1, P, Ahat, h𝔪M_le, hP_sub, hP_memJ, hAhat, hτ_Ahat⟩ := exists_poly_approx_P hf
  let K : ℕ := 2 * (n + 1) * M + 1
  choose Atilde hAtilde using fun (i j : Fin (n + 1)) ↦
    exists_aeval_sub_mem_maximalIdeal_pow_aux K (Ahat i j)
  let AtildeMat : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℂ) :=
    Matrix.of Atilde
  let Q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun i ↦
    MvPolynomial.X i ^ M - ∑ j, Atilde i j * P j
  have hQ_mem : ∀ i, MvPolynomial.aeval z (Q i) ∈ IsLocalRing.maximalIdeal (GermRing n) ^ K := by
    intro i
    have hQi : MvPolynomial.aeval z (Q i) =
        ∑ j, (Ahat i j - MvPolynomial.aeval z (Atilde i j)) * MvPolynomial.aeval z (P j) := by
      simp only [Q, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, map_mul]
      rw [show z i ^ M = ∑ j, Ahat i j * MvPolynomial.aeval z (P j) from hAhat i,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
    rw [hQi]
    exact sum_mem fun j _ ↦ Ideal.mul_mem_right _ _ (hAtilde i j)
  choose D_row hD_mem hD_eq using fun i ↦ exists_eq_sum_mul_X_pow_of_aeval_mem_pow (hQ_mem i)
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℂ) := Matrix.of D_row
  refine ⟨M, hM1, P, AtildeMat, D, h𝔪M_le, hP_sub, hP_memJ, hD_mem, ?_, ?_⟩
  · intro i
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      sum_one_mul_vec (fun k : Fin (n + 1) ↦
        (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ^ M) i,
      D, Matrix.of_apply, ← hD_eq i, Q, sub_sub_cancel, AtildeMat]
  · intro h
    have hAtilde_sub_Ahat : MvPolynomial.aeval z AtildeMat.det - Ahat.det ∈
        Ideal.span (Set.range fun j : Fin (n + 1) ↦ z j ^ M) := by
      let J_M := Ideal.span (Set.range fun j : Fin (n + 1) ↦ z j ^ M)
      let πM := Ideal.Quotient.mk J_M
      have hmap_eq : πM.mapMatrix ((MvPolynomial.aeval z).toRingHom.mapMatrix AtildeMat) =
          πM.mapMatrix Ahat := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, AtildeMat, Matrix.of_apply]
        rw [Ideal.Quotient.eq]
        have hmem := neg_mem (hAtilde i j); rw [neg_sub] at hmem
        exact maximalIdeal_pow_le_span_coord_pow M
          (Ideal.pow_le_pow_right (by dsimp only [K]; nlinarith) hmem)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      change πM ((MvPolynomial.aeval z).toRingHom AtildeMat.det) = πM Ahat.det
      rw [RingHom.map_det, RingHom.map_det, RingHom.map_det, hmap_eq]
    have hstep1 : monomialResidueFunc n M hM1 (MvPolynomial.aeval z AtildeMat.det * h) =
        monomialResidueFunc n M hM1 (Ahat.det * h) := by
      apply sub_eq_zero.mp; rw [← map_sub, ← sub_mul]
      exact monomialResidueFunc_eq_zero_of_mem_span hM1
        (Ideal.mul_mem_right h _ hAtilde_sub_Ahat)
    rw [hτ_Ahat h, hstep1]

private lemma bezoutian_det_congruence {n M : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (a : Fin (n + 1) → A) (haM_zero : ∀ k, a k ^ M = 0)
    (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (hPa_zero : ∀ j, MvPolynomial.aeval a (P j) = 0)
    (AtildeMat D : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℂ))
    (hD_mem : ∀ i j, D i j ∈ Ideal.span (Set.range fun k : Fin (n + 1) ↦
      (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ^ M))
    (hW_eq : ∀ i, ∑ k, (1 - D) i k * MvPolynomial.X k ^ M = ∑ j, AtildeMat i j * P j)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A))
    (hB_eq : ∀ j, MvPolynomial.C (MvPolynomial.aeval a (P j)) -
        MvPolynomial.map (algebraMap ℂ A) (P j) =
      ∑ l, B j l * (MvPolynomial.C (a l) - MvPolynomial.X l)) :
    (Matrix.diagonal fun k : Fin (n + 1) ↦
        ∑ r ∈ Finset.range M, MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - 1 - r)).det -
      MvPolynomial.map (algebraMap ℂ A) AtildeMat.det * B.det ∈
    Ideal.map (MvPolynomial.map (algebraMap ℂ A))
      (Ideal.span (Set.range fun k : Fin (n + 1) ↦
        (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ^ M)) := by
  let ι : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin (n + 1)) A :=
    MvPolynomial.map (algebraMap ℂ A)
  let I_M : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    Ideal.span (Set.range fun k : Fin (n + 1) ↦
      (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ^ M)
  let W : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun i ↦
    ∑ k, (1 - D) i k * MvPolynomial.X k ^ M
  let Bmon : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    Matrix.diagonal fun k ↦
      ∑ r ∈ Finset.range M, MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - 1 - r)
  let M1D : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    ι.mapMatrix (1 - D)
  let MAt : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    ι.mapMatrix AtildeMat
  have h1D_det : (1 - D).det - 1 ∈ I_M := one_sub_matrix_det_sub_one_mem I_M D hD_mem
  have hW_mem : ∀ i, W i ∈ I_M := fun i ↦
    sum_mem fun k _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hBmon_mul : ∀ k : Fin (n + 1),
      (∑ r ∈ Finset.range M, MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - 1 - r)) *
        (MvPolynomial.C (a k) - MvPolynomial.X k) = -MvPolynomial.X k ^ M := fun k ↦ by
    have htele : (∑ r ∈ Finset.range M, MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - 1 - r)) *
        (MvPolynomial.C (a k) - MvPolynomial.X k) =
        MvPolynomial.C (a k ^ M) - MvPolynomial.X k ^ M := by
      rw [Finset.sum_mul]
      have hsplit : ∀ r ∈ Finset.range M,
          (MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - 1 - r)) *
            (MvPolynomial.C (a k) - MvPolynomial.X k) =
          MvPolynomial.C (a k ^ (r + 1)) * MvPolynomial.X k ^ (M - (r + 1)) -
            MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - r) := fun r hr ↦ by
        have hr' : r < M := Finset.mem_range.mp hr
        have h1 : M - 1 - r = M - (r + 1) := by omega
        have h2 : M - (r + 1) + 1 = M - r := by omega
        rw [mul_sub, show MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - 1 - r) *
            MvPolynomial.C (a k) =
            MvPolynomial.C (a k ^ r * a k) * MvPolynomial.X k ^ (M - 1 - r) by
              rw [map_mul]; ring,
          ← pow_succ, h1, mul_assoc, ← pow_succ, h2]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_range_sub (f := fun r ↦
        MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - r))]
      simp
    rw [htele, haM_zero k, map_zero, zero_sub]
  have hWay1 : ∀ i : Fin (n + 1),
      -ι (W i) = ∑ l, (M1D * Bmon) i l *
        (MvPolynomial.C (a l) - MvPolynomial.X l) := fun i ↦ by
    simp only [W, map_sum, map_mul, map_pow, ι, MvPolynomial.map_X, ← Finset.sum_neg_distrib]
    calc ∑ k : Fin (n + 1), -(MvPolynomial.map (algebraMap ℂ A) ((1 - D) i k) *
            MvPolynomial.X k ^ M)
        = ∑ k : Fin (n + 1), MvPolynomial.map (algebraMap ℂ A) ((1 - D) i k) *
            (-MvPolynomial.X k ^ M) := Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin (n + 1), (MvPolynomial.map (algebraMap ℂ A) ((1 - D) i k) *
            (∑ r ∈ Finset.range M, MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - 1 - r))) *
            (MvPolynomial.C (a k) - MvPolynomial.X k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← hBmon_mul k, mul_assoc]
      _ = ∑ l : Fin (n + 1), (M1D * Bmon) i l *
            (MvPolynomial.C (a l) - MvPolynomial.X l) :=
          Finset.sum_congr rfl fun l _ ↦ by
            simp only [M1D, Bmon, Matrix.mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply, ι]
  have hWay2 : ∀ i : Fin (n + 1),
      -ι (W i) = ∑ l, (MAt * B) i l *
        (MvPolynomial.C (a l) - MvPolynomial.X l) := fun i ↦ by
    change -ι (∑ k, (1 - D) i k * MvPolynomial.X k ^ M) = _
    rw [hW_eq i]
    simp only [map_sum, map_mul, ι, ← Finset.sum_neg_distrib]
    calc ∑ j : Fin (n + 1), -(MvPolynomial.map (algebraMap ℂ A) (AtildeMat i j) *
            MvPolynomial.map (algebraMap ℂ A) (P j))
        = ∑ j : Fin (n + 1), MvPolynomial.map (algebraMap ℂ A) (AtildeMat i j) *
            (MvPolynomial.C (MvPolynomial.aeval a (P j)) -
              MvPolynomial.map (algebraMap ℂ A) (P j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hPa_zero j, map_zero, zero_sub]; ring
      _ = ∑ j : Fin (n + 1), MvPolynomial.map (algebraMap ℂ A) (AtildeMat i j) *
            ∑ l, B j l * (MvPolynomial.C (a l) - MvPolynomial.X l) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hB_eq j]
      _ = ∑ j : Fin (n + 1), ∑ l, (MvPolynomial.map (algebraMap ℂ A) (AtildeMat i j) * B j l) *
            (MvPolynomial.C (a l) - MvPolynomial.X l) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ l : Fin (n + 1), (MAt * B) i l *
            (MvPolynomial.C (a l) - MvPolynomial.X l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_mul, Matrix.mul_apply]; rfl
  have hkoszul := koszul_det_sub_det_mem_span
    (fun l ↦ MvPolynomial.C (a l) - MvPolynomial.X l) (fun i ↦ -ι (W i))
    (isWeaklyRegular_C_sub_X a) (M1D * Bmon) (MAt * B) hWay1 hWay2
  have hspan_le : Ideal.span (Set.range fun i : Fin (n + 1) ↦ -ι (W i)) ≤
      Ideal.map ι I_M := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact neg_mem (Ideal.mem_map_of_mem ι (hW_mem i)))
  have hcong_raw : (M1D * Bmon).det - (MAt * B).det ∈ Ideal.map ι I_M := hspan_le hkoszul
  simp only [M1D, MAt, Matrix.det_mul, ← RingHom.map_det] at hcong_raw
  have h1 : (1 - ι (1 - D).det) * Bmon.det ∈ Ideal.map ι I_M := by
    have hmem := neg_mem (Ideal.mem_map_of_mem ι h1D_det)
    rw [map_sub, map_one, neg_sub] at hmem
    exact Ideal.mul_mem_right Bmon.det _ hmem
  have heq : Bmon.det - ι AtildeMat.det * B.det =
      (1 - ι (1 - D).det) * Bmon.det + (ι (1 - D).det * Bmon.det - ι AtildeMat.det * B.det) := by
    ring
  rw [heq]
  exact add_mem h1 hcong_raw

private lemma coeffWeightedEval_mul_Bmon_det {n M : ℕ} (hM1 : 1 ≤ M)
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (a : Fin (n + 1) → A) (haM_zero : ∀ k, a k ^ M = 0)
    (q : MvPolynomial (Fin (n + 1)) ℂ) :
    coeffWeightedEval
        ((monomialResidueFunc n M hM1).comp
          (MvPolynomial.aeval (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))))).toLinearMap)
        (MvPolynomial.map (algebraMap ℂ A) q *
          (Matrix.diagonal fun k : Fin (n + 1) ↦
            ∑ r ∈ Finset.range M, MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - 1 - r)).det) =
      MvPolynomial.aeval a q := by
  let ι : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin (n + 1)) A :=
    MvPolynomial.map (algebraMap ℂ A)
  let φ_M : MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] ℂ :=
    (monomialResidueFunc n M hM1).comp
      (MvPolynomial.aeval (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))))).toLinearMap
  have hBmon_det : (Matrix.diagonal fun k : Fin (n + 1) ↦
      ∑ r ∈ Finset.range M, MvPolynomial.C (a k ^ r) * MvPolynomial.X k ^ (M - 1 - r)).det =
      ∑ r : Fin (n + 1) → Fin M,
        MvPolynomial.C (∏ i : Fin (n + 1), a i ^ (r i : ℕ)) *
          ι (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun i ↦ M - 1 - (r i : ℕ)) 1) := by
    rw [Matrix.det_diagonal, Finset.prod_sum]
    refine Finset.sum_bij (fun (r : ∀ _ ∈ (Finset.univ : Finset (Fin (n + 1))), ℕ) hr ↦
        fun i : Fin (n + 1) ↦ ⟨r i (Finset.mem_univ i),
          Finset.mem_range.mp (Finset.mem_pi.mp hr i (Finset.mem_univ i))⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ heq
      funext i hi
      exact congrArg (fun f : Fin (n + 1) → Fin M ↦ (f i : ℕ)) heq
    · intro r _
      refine ⟨fun i _ ↦ (r i : ℕ), Finset.mem_pi.mpr fun i _ ↦
        Finset.mem_range.mpr (r i).isLt, by funext i; exact Fin.ext rfl⟩
    · intro r hr
      rw [Finset.prod_mul_distrib, ← map_prod]
      congr 1
      · exact congrArg MvPolynomial.C
          (Finset.prod_attach Finset.univ fun i ↦ a i ^ r i (Finset.mem_univ i))
      · rw [Finset.prod_attach Finset.univ fun i ↦
            (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ^ (M - 1 - r i (Finset.mem_univ i)),
          show ι (MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun i ↦ M - 1 - r i (Finset.mem_univ i)) 1) =
            MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun i ↦ M - 1 - r i (Finset.mem_univ i)) 1 by
            simp [ι],
          MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
        exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
          have h0 : M - 1 - r i (Finset.mem_univ i) = 0 := Finsupp.notMem_support_iff.mp hi
          rw [h0, pow_zero]).symm
  change coeffWeightedEval φ_M (ι q * _) = _
  rw [hBmon_det, Finset.mul_sum, map_sum]
  have hterm : ∀ r : Fin (n + 1) → Fin M,
      coeffWeightedEval φ_M (ι q *
        (MvPolynomial.C (∏ i : Fin (n + 1), a i ^ (r i : ℕ)) *
          ι (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun i ↦ M - 1 - (r i : ℕ)) 1))) =
        q.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (r i : ℕ)) •
          ∏ i : Fin (n + 1), a i ^ (r i : ℕ) := fun r ↦ by
    rw [mul_left_comm, ← map_mul, coeffWeightedEval_C_mul_map]
    congr 1
    simp only [φ_M, LinearMap.comp_apply, AlgHom.toLinearMap_apply, monomialResidueFunc_aeval]
    have hdeg : (Finsupp.equivFunOnFinite.symm fun _ : Fin (n + 1) ↦ M - 1) =
        (Finsupp.equivFunOnFinite.symm fun i ↦ M - 1 - (r i : ℕ)) +
          (Finsupp.equivFunOnFinite.symm fun i ↦ (r i : ℕ)) := by
      ext i; simp only [Finsupp.add_apply, equivFunOnFinite_symm_apply]
      have := (r i).isLt; omega
    rw [mul_comm, hdeg, MvPolynomial.coeff_monomial_mul', one_mul]
    simp only [le_self_add, ↓reduceIte, add_tsub_cancel_left]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
  symm
  conv_lhs => rw [MvPolynomial.as_sum q]
  rw [map_sum]
  have hsplit : ∀ d ∈ q.support,
      MvPolynomial.aeval a (MvPolynomial.monomial d (q.coeff d)) =
        if ∀ i : Fin (n + 1), d i < M then
          q.coeff d • ∏ i : Fin (n + 1), a i ^ d i
        else 0 := fun d _ ↦ by
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]
    have hprod : ∏ i ∈ d.support, a i ^ d i = ∏ i : Fin (n + 1), a i ^ d i :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hprod]
    split_ifs with hlt
    · rfl
    · push Not at hlt
      obtain ⟨i₀, hi₀⟩ := hlt
      obtain ⟨c, hc⟩ := pow_dvd_pow (a i₀) hi₀
      have h0 : a i₀ ^ d i₀ = 0 := by rw [hc, haM_zero i₀, zero_mul]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]
  rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun d hd _ ↦
      fun i : Fin (n + 1) ↦ ⟨d i, (Finset.mem_filter.mp hd).2 i⟩) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro d₁ _ _ d₂ _ _ heq
    ext i
    exact congrArg (fun f : Fin (n + 1) → Fin M ↦ (f i : ℕ)) heq
  · intro r _ hne
    let d : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (r i : ℕ)
    have hcoeff_ne : q.coeff d ≠ 0 := fun hc ↦ hne (by simp [d, hc])
    refine ⟨d, Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hcoeff_ne,
      fun i ↦ by simp [d]⟩, ?_, ?_⟩
    · intro h0; apply hne
      simpa [d] using h0
    · funext i; apply Fin.ext; simp [d]
  · intro d hd _
    have heq : (Finsupp.equivFunOnFinite.symm fun i : Fin (n + 1) ↦ d i) = d := by
      ext i; simp
    simp [heq]

/-- **Scheja–Storch Gorenstein Nondegeneracy and Hessian Trace Formula**: for every isolated
hypersurface singularity germ `f`, `grothendieckLocalResidueTrace hf` is a `GorensteinTrace` over
`ℂ` and sends `[det H(f)]` to `μ(f)`. -/
theorem isGorensteinTrace_and_det_hessian_grothendieckLocalResidueTrace {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f) :
    Algebra.IsGorensteinTrace (grothendieckLocalResidueTrace hf) ∧
      grothendieckLocalResidueTrace hf
        (RingTheory.mkMilnor (partialDeriv 0) f
          (Matrix.det (TauCeti.hessian (partialDeriv 0) f))) =
        ((RingTheory.milnorNumber (partialDeriv 0) f).toNat : ℂ) := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let A := RingTheory.MilnorAlgebra (partialDeriv 0) f
  let mkA : GermRing n →ₐ[ℂ] A := RingTheory.mkMilnor (partialDeriv 0) f
  let a : Fin (n + 1) → A := fun i ↦ mkA (z i)
  let _ : FiniteDimensional ℂ A := hf.finiteDimensional_milnorAlgebra
  obtain ⟨M, hM1, P, AtildeMat, D, h𝔪M_le, hP_sub, hP_memJ, hD_mem, hW_eq, hτ_eq_Atilde⟩ :=
    exists_poly_approx_data hf
  have hcomp_aeval : ∀ Q : MvPolynomial (Fin (n + 1)) ℂ,
      MvPolynomial.aeval a Q = mkA (MvPolynomial.aeval z Q) := fun Q ↦ by
    have hfun : (mkA.comp (MvPolynomial.aeval z)) = MvPolynomial.aeval a :=
      MvPolynomial.algHom_ext fun i ↦ by simp [a]
    exact (AlgHom.congr_fun hfun Q).symm
  have haM_zero : ∀ k : Fin (n + 1), a k ^ M = 0 := fun k ↦ by
    change mkA (z k) ^ M = 0
    rw [← map_pow, ← map_zero mkA, RingTheory.mkMilnor_eq_iff, sub_zero]
    exact h𝔪M_le (Ideal.pow_mem_pow (euclideanCoord_mem_maximalIdeal 0 k) M)
  have hPa_zero : ∀ j : Fin (n + 1), MvPolynomial.aeval a (P j) = 0 := fun j ↦ by
    rw [hcomp_aeval, ← map_zero mkA, RingTheory.mkMilnor_eq_iff, sub_zero]
    exact hP_memJ j
  choose B_row hB_eq hB_eval using fun i ↦ exists_bezoutian_row a (P i)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) := Matrix.of B_row
  have hcong := bezoutian_det_congruence a haM_zero P hPa_zero AtildeMat D hD_mem hW_eq B hB_eq
  let ι : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin (n + 1)) A :=
    MvPolynomial.map (algebraMap ℂ A)
  let I_M : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    Ideal.span (Set.range fun k : Fin (n + 1) ↦
      (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ^ M)
  let φ_M : MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] ℂ :=
    (monomialResidueFunc n M hM1).comp (MvPolynomial.aeval z).toLinearMap
  have hφ_I_M : ∀ q ∈ I_M, φ_M q = 0 := fun q hq ↦ by
    simp only [φ_M, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    refine monomialResidueFunc_eq_zero_of_mem_span hM1 ?_
    have hmap : Ideal.map (MvPolynomial.aeval z).toRingHom I_M ≤
        Ideal.span (Set.range fun j : Fin (n + 1) ↦ z j ^ M) := by
      rw [Ideal.map_le_iff_le_comap]; refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_pow, MvPolynomial.aeval_X]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact hmap (Ideal.mem_map_of_mem _ hq)
  have hrep : ∀ x : A,
      ∑ d ∈ B.det.support,
        grothendieckLocalResidueTrace hf
          (x * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ))) • B.det.coeff d = x := by
    intro x
    obtain ⟨h, rfl⟩ := RingTheory.mkMilnor_surjective (partialDeriv 0) f x
    obtain ⟨q, hq⟩ := exists_aeval_sub_mem_maximalIdeal_pow_aux M h
    have hq_mk : mkA h = MvPolynomial.aeval a q := by
      rw [hcomp_aeval, RingTheory.mkMilnor_eq_iff]; exact h𝔪M_le hq
    have hzero := coeffWeightedEval_eq_zero_of_mem_ideal_map φ_M I_M hφ_I_M
      (Ideal.mul_mem_left (Ideal.map ι I_M) (ι q) hcong)
    rw [mul_sub, map_sub, sub_eq_zero] at hzero
    have hRHS : coeffWeightedEval φ_M (ι q * (ι AtildeMat.det * B.det)) =
        ∑ d ∈ B.det.support,
          grothendieckLocalResidueTrace hf
            (MvPolynomial.aeval a q * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℂ))) •
            B.det.coeff d := by
      conv_lhs => rw [MvPolynomial.as_sum B.det]
      rw [Finset.mul_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hmon : MvPolynomial.monomial d (B.det.coeff d) =
          MvPolynomial.C (B.det.coeff d) * ι (MvPolynomial.monomial d (1 : ℂ)) := by
        simp [ι, MvPolynomial.C_mul_monomial]
      rw [hmon, show ι q * (ι AtildeMat.det * (MvPolynomial.C (B.det.coeff d) *
          ι (MvPolynomial.monomial d (1 : ℂ)))) =
          MvPolynomial.C (B.det.coeff d) *
            ι (AtildeMat.det * (q * MvPolynomial.monomial d (1 : ℂ))) by
            rw [map_mul, map_mul]; ring,
        coeffWeightedEval_C_mul_map]
      congr 1; rw [← map_mul, hcomp_aeval, hτ_eq_Atilde]; simp [φ_M, z, map_mul]
    rw [hq_mk, ← hRHS, ← hzero]
    exact coeffWeightedEval_mul_Bmon_det hM1 a haM_zero q
  obtain ⟨hGor, htr_eval⟩ := isGorensteinTrace_and_trace_eval_of_reproducing a
    (grothendieckLocalResidueTrace hf) B.det hrep
  refine ⟨hGor, ?_⟩
  have heval_B : MvPolynomial.eval a B.det =
      mkA (Matrix.det (TauCeti.hessian (partialDeriv 0) f)) := by
    let evA : MvPolynomial (Fin (n + 1)) A →+* A := MvPolynomial.eval a
    change evA B.det = mkA.toRingHom (TauCeti.hessian (partialDeriv 0) f).det
    rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_transpose]
    congr 1; ext i j
    simp only [evA, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, B, Matrix.of_apply, Matrix.transpose_apply, TauCeti.hessian_apply]
    rw [hB_eval j i, hcomp_aeval, ← partialDeriv_aeval i (P j), RingTheory.mkMilnor_eq_iff]
    have hdiff := partialDeriv_mem_maximalIdeal_pow i (2 * (n + 1) * M) (hP_sub j)
    rw [map_sub] at hdiff
    exact le_trans (Ideal.pow_le_pow_right (by nlinarith : M ≤ 2 * (n + 1) * M)) h𝔪M_le hdiff
  rw [← heval_B, htr_eval, hf.finrank_milnorAlgebra]

/-- **Master Theorem (Griffiths–Harris and Scheja–Storch Grothendieck Local Residue Trace)**,
proved wholly under standard Lean axioms. -/
theorem exists_grothendieckLocalResidueTrace (n : ℕ) :
    ∃ tau : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))},
        _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f →
          (RingTheory.MilnorAlgebra (partialDeriv 0) f →ₗ[ℂ] ℂ),
      (∀ {f} (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f),
        Algebra.IsGorensteinTrace (tau hf)) ∧
      (∀ {f g} (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f)
        (hg : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm g)
        (A : Matrix (Fin (n + 1)) (Fin (n + 1))
          (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))),
        (∀ i, partialDeriv 0 i g = ∑ j, A i j * partialDeriv 0 j f) →
        ∀ h, tau hg (RingTheory.mkMilnor (partialDeriv 0) g (Matrix.det A * h)) =
          tau hf (RingTheory.mkMilnor (partialDeriv 0) f h)) ∧
      (∀ {f} (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f),
        tau hf (RingTheory.mkMilnor (partialDeriv 0) f
          (Matrix.det (TauCeti.hessian (partialDeriv 0) f))) =
          ((RingTheory.milnorNumber (partialDeriv 0) f).toNat : ℂ)) ∧
      (∀ {f} (hf : _root_.SingularityTheory.IsIsolatedHypersurfaceGerm f),
        analyticGerms.eval 0 (Matrix.det (TauCeti.hessian (partialDeriv 0) f)) ≠ 0 →
          tau hf = _root_.SingularityTheory.morseResidueTrace hf.mem_maximalIdeal_sq) ∧
      (∀ (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i),
        tau (_root_.SingularityTheory.isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha) =
          _root_.SingularityTheory.brieskornPhamGermResidueTrace a ha) :=
  ⟨fun hf ↦ grothendieckLocalResidueTrace hf,
    fun hf ↦ (isGorensteinTrace_and_det_hessian_grothendieckLocalResidueTrace hf).1,
    fun hf hg A hA h ↦ grothendieckLocalResidueTrace_transformation hf hg A hA h,
    fun hf ↦ (isGorensteinTrace_and_det_hessian_grothendieckLocalResidueTrace hf).2,
    fun hf hM ↦ grothendieckLocalResidueTrace_eq_morseResidueTrace hf hM,
    fun a ha ↦ grothendieckLocalResidueTrace_brieskornPhamGerm a ha⟩

end AlgebraicGrothendieckTrace

end PaperLib.SingularityTheory
