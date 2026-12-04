/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilBase
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerBaseLift
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerSpreadSmooth

import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transverse Dual Lines over Finite Subfields and Proper Hypersurface Spreading-Out

Provides the arithmetic-combinatorial and spreading-out infrastructure for Katz's Lefschetz pencil
existence theorem (*SGA 7 II*, Exposé XVII, Theorem 2.5) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- finite-subset Schwartz–Zippel non-vanishing (`exists_eval_ne_zero_in_finset`);
- generic dual-line coprimality avoidance (`exists_coprime_dualLine_poly`) and two-stage transverse
  dual-line polynomial construction (`exists_pencil_inf_poly`, `exists_pencil_zero_poly`);
- monic irreducible closed points of `ℙ¹_F \ S` and the divisor-sum bound
  `∑_{d ∣ n} d · |U_deg d| ≤ |F|^n + 1` (`sum_divisors_mul_card_projLineClosedPtsDeg_le`);
- valuation-ring residue algebraicity and finite-subfield monotonicity;
- single- and double-step proper hypersurface smoothness spreading-out to principal localizations
  `Localization.Away g` (`exists_away_smooth_hyperplaneSlice`,
  `exists_away_smooth_hyperplane_pair`).
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Opposite
open TopologicalSpace IsLocalRing PaperLib
open CommRingCat (ofHom)
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped BigOperators LinearAlgebra.Projectivization TensorProduct

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Section 1: Finite-Subset Schwartz–Zippel, Transverse Dual Lines, and `ℙ¹_F \ S` Points -/
section FiniteSubsetDualLine

/-- **Finite-subset Schwartz–Zippel**: nonzero `P` with `totalDegree < |S|` avoids `S^n`. -/
theorem exists_eval_ne_zero_in_finset {K : Type*} [Field K] (S : Finset K) :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) K}, P ≠ 0 → P.totalDegree < S.card →
      ∃ v : Fin n → K, (∀ i, v i ∈ S) ∧ eval v P ≠ 0
  | 0, P, hP, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun h0 ↦ hP <| by
      have hC : P = C (P.coeff 0) := by ext s; rw [Subsingleton.elim s 0, coeff_C]; simp
      rw [hC, eval_C] at h0; rw [hC, h0, map_zero]⟩
  | n + 1, P, hP, hdeg => by
    classical
    let Q := finSuccEquiv K n P
    have hlc0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦
      hP ((finSuccEquiv K n).map_eq_zero_iff.mp h0)
    have hlc_deg : Q.leadingCoeff.totalDegree + Q.natDegree ≤ P.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree hlc0
    obtain ⟨v', hv'S, hv'⟩ := exists_eval_ne_zero_in_finset S hlc0 (by omega)
    let p₁ : Polynomial K := Q.map (eval v')
    have hp₁_deg : p₁.natDegree = Q.natDegree := le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by simpa [p₁, Polynomial.coeff_map] using hv'))
    have hp₁0 : p₁ ≠ 0 := fun h0 ↦ hv' (by
      simpa [p₁, Polynomial.coeff_map] using congrArg (·.coeff Q.natDegree) h0)
    have hcard : p₁.roots.toFinset.card < S.card :=
      lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p₁)) (by omega)
    obtain ⟨a, haS, ha⟩ : ∃ a ∈ S, a ∉ p₁.roots.toFinset := by
      by_contra! hall; have := Finset.card_le_card (s := S) (t := p₁.roots.toFinset) hall; omega
    exact ⟨Fin.cons a v', Fin.cases haS hv'S, fun h0 ↦ ha (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hp₁0).mpr (by
        simpa [p₁, Q, Polynomial.eval_map, eval_eq_eval_mv_eval'] using h0)))⟩

private lemma map_eval_genericPencilPoly' {K : Type*} [CommRing K] {M : ℕ}
    (H₀ H_inf : Fin (M + 1) → K) (Δ : MvPolynomial (Fin (M + 1)) K) :
    (genericPencilPoly H_inf Δ).map (eval H₀) = dualLinePoly H₀ H_inf Δ :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext (fun _ ↦ by simp [MvPolynomial.algebraMap_eq])
    (fun _ ↦ by simp) : (Polynomial.mapRingHom (eval H₀)).comp (aeval (R := K) fun i ↦
      Polynomial.C (X i) + Polynomial.C (C (H_inf i)) * Polynomial.X).toRingHom =
      (aeval (R := K) fun i ↦
        Polynomial.C (H₀ i) + Polynomial.C (H_inf i) * Polynomial.X).toRingHom) Δ

private lemma exists_bezout_denom_of_isCoprime {K : Type*} [Field K] {M : ℕ}
    {P Q : Polynomial (MvPolynomial (Fin (M + 1)) K)}
    (hcop : IsCoprime (P.map (algebraMap _ (FractionRing (MvPolynomial (Fin (M + 1)) K))))
      (Q.map (algebraMap _ (FractionRing (MvPolynomial (Fin (M + 1)) K))))) :
    ∃ D : MvPolynomial (Fin (M + 1)) K, D ≠ 0 ∧
      ∀ H₀ : Fin (M + 1) → K, eval H₀ D ≠ 0 → IsCoprime (P.map (eval H₀)) (Q.map (eval H₀)) := by
  let R := MvPolynomial (Fin (M + 1)) K; let ιF := algebraMap R (FractionRing R)
  obtain ⟨A_L, B_L, hAB⟩ := hcop
  let A_R := IsLocalization.integerNormalization (nonZeroDivisors R) A_L
  let B_R := IsLocalization.integerNormalization (nonZeroDivisors R) B_L
  obtain ⟨dA, hdA0, hAR⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) A_L
  obtain ⟨dB, hdB0, hBR⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) B_L
  have hbez_R : (Polynomial.C dB * A_R) * P + (Polynomial.C dA * B_R) * Q =
      Polynomial.C (dA * dB) := by
    apply Polynomial.map_injective ιF (IsFractionRing.injective R (FractionRing R))
    have hsm (c : R) (p : Polynomial (FractionRing R)) : Polynomial.C (ιF c) * p = c • p := by
      ext k; simp [ιF, Algebra.smul_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    change Polynomial.C (ιF dB) * A_R.map ιF * P.map ιF +
      Polynomial.C (ιF dA) * B_R.map ιF * Q.map ιF = _
    rw [hAR, hBR, ← hsm dA A_L, ← hsm dB B_L, show Polynomial.C (ιF dB) * (Polynomial.C (ιF dA) *
        A_L) * P.map ιF + Polynomial.C (ιF dA) * (Polynomial.C (ιF dB) * B_L) * Q.map ιF =
        Polynomial.C (ιF (dA * dB)) * (A_L * P.map ιF + B_L * Q.map ιF) by
      rw [map_mul, Polynomial.C_mul]; ring, hAB, mul_one]
  refine ⟨dA * dB, mul_ne_zero (nonZeroDivisors.ne_zero hdA0) (nonZeroDivisors.ne_zero hdB0),
    fun H₀ hH₀ ↦ ?_⟩
  have hbez_K := congrArg (Polynomial.map (eval H₀)) hbez_R
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hbez_K
  let cI := Polynomial.C (eval H₀ (dA * dB))⁻¹
  refine ⟨cI * (Polynomial.C (eval H₀ dB) * A_R.map (eval H₀)),
    cI * (Polynomial.C (eval H₀ dA) * B_R.map (eval H₀)), ?_⟩
  linear_combination cI * hbez_K + (by
    rw [← map_mul, inv_mul_cancel₀ hH₀, map_one] : cI * Polynomial.C (eval H₀ (dA * dB)) = 1)

/-- **Generic dual-line coprimality avoidance** for `Δ` and `B` with `¬ Δ ∣ B`. -/
theorem exists_coprime_dualLine_poly {K : Type*} [Field K] {M δ : ℕ}
    {Δ B : MvPolynomial (Fin (M + 1)) K} (hΔ_irr : Irreducible Δ) (hΔ_hom : Δ.IsHomogeneous δ)
    (hδ : 1 ≤ δ) {H_inf : Fin (M + 1) → K} (hinf : eval H_inf Δ ≠ 0)
    (hdir : (∑ i : Fin (M + 1), C (H_inf i) * pderiv i Δ) ≠ 0) (hndvd : ¬ Δ ∣ B) :
    ∃ D : MvPolynomial (Fin (M + 1)) K, D ≠ 0 ∧
      ∀ H₀ : Fin (M + 1) → K, eval H₀ D ≠ 0 →
        IsCoprime (dualLinePoly H₀ H_inf Δ) (dualLinePoly H₀ H_inf B) := by
  let R := MvPolynomial (Fin (M + 1)) K; let ι := algebraMap R (FractionRing R)
  let Q := genericPencilPoly H_inf Δ; let P_B := genericPencilPoly H_inf B
  obtain ⟨_, hQ_lc, hQL_irr, _⟩ :=
    irreducible_and_coprime_genericPencilPoly hΔ_irr hΔ_hom hδ hinf hdir
  have hprim : Q.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨g, hg⟩ ↦ by
    have hcl := congrArg (·.coeff Q.natDegree) hg
    rw [Polynomial.coeff_C_mul, show Q.coeff Q.natDegree = C (eval H_inf Δ) from hQ_lc] at hcl
    exact isUnit_of_dvd_unit ⟨g.coeff Q.natDegree, hcl⟩ ((isUnit_iff_ne_zero.mpr hinf).map C)
  let sh (s : K) : R →+* Polynomial R := (aeval (R := K) fun i ↦
    Polynomial.C (X i) + Polynomial.C (C (s * H_inf i)) * Polynomial.X).toRingHom
  have hshC (s c : K) : sh s (C c) = Polynomial.C (C c) := (aeval_C _ c).trans rfl
  have hshX (s : K) (i : Fin (M + 1)) : sh s (X i) =
      Polynomial.C (X i) + Polynomial.C (C (s * H_inf i)) * Polynomial.X := aeval_X _ i
  have hcomp (s : K) : (Polynomial.eval₂RingHom (sh s) Polynomial.X).comp
      (Polynomial.eval₂RingHom (sh (-s)) Polynomial.X) = RingHom.id _ :=
    Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun c ↦ by simp [hshC])
      (fun i ↦ by simp [hshX, hshC, neg_mul, map_neg])) (by simp)
  let eΦ : Polynomial R ≃+* Polynomial R :=
    { Polynomial.eval₂RingHom (sh 1) Polynomial.X with
      invFun := Polynomial.eval₂RingHom (sh (-1)) Polynomial.X
      left_inv := fun p ↦ by simpa using RingHom.congr_fun (hcomp (-1)) p
      right_inv := fun p ↦ RingHom.congr_fun (hcomp 1) p }
  have hsh1 (p : R) : eΦ (Polynomial.C p) = genericPencilPoly H_inf p :=
    (Polynomial.eval₂_C _ _).trans <| RingHom.congr_fun (MvPolynomial.ringHom_ext
      (fun c ↦ by simp [sh, R, MvPolynomial.algebraMap_eq]) (fun i ↦ by simp [sh])) p
  have hnot_dvd_L : ¬ Q.map ι ∣ P_B.map ι := fun hdvd ↦ hndvd <| by
    obtain ⟨G, hG⟩ :=
      (hprim.dvd_iff_fraction_map_dvd_fraction_map (K := FractionRing R) (q := P_B)).mpr hdvd
    have hC_eq := congrArg eΦ.symm hG; dsimp only [Q, P_B] at hC_eq
    rw [map_mul, ← hsh1 Δ, ← hsh1 B, eΦ.symm_apply_apply, eΦ.symm_apply_apply] at hC_eq
    exact ⟨(eΦ.symm G).coeff 0, by
      simpa [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul] using congrArg (·.coeff 0) hC_eq⟩
  obtain ⟨D, hD0, hD⟩ :=
    exists_bezout_denom_of_isCoprime (hQL_irr.coprime_iff_not_dvd.mpr hnot_dvd_L)
  exact ⟨D, hD0, fun H₀ hH₀ ↦ by simpa only [Q, P_B, map_eval_genericPencilPoly'] using hD H₀ hH₀⟩

/-- **Stage 1 of two-stage finite-subset dual line**: nonzero `D_inf` avoiding `G_inf`, `Δ j`. -/
theorem exists_pencil_inf_poly {K : Type*} [Field K] [Infinite K] {M c : ℕ}
    (Δ : Fin c → MvPolynomial (Fin (M + 1)) K) (hΔ_ne : ∀ j, Δ j ≠ 0)
    (hΔ_pd : ∀ j, ∃ i₀ : Fin (M + 1), pderiv i₀ (Δ j) ≠ 0)
    (G_inf : MvPolynomial (Fin (M + 1)) K) (hG_inf : G_inf ≠ 0) :
    ∃ D_inf : MvPolynomial (Fin (M + 1)) K, D_inf ≠ 0 ∧
      ∀ H_inf : Fin (M + 1) → K, eval H_inf D_inf ≠ 0 → eval H_inf G_inf ≠ 0 ∧
        ∀ j : Fin c, eval H_inf (Δ j) ≠ 0 ∧
          (∑ i : Fin (M + 1), C (H_inf i) * pderiv i (Δ j)) ≠ 0 := by
  classical
  have hLw (j : Fin c) : ∃ L : MvPolynomial (Fin (M + 1)) K, L ≠ 0 ∧
      ∀ H_inf : Fin (M + 1) → K, eval H_inf L ≠ 0 →
        (∑ i : Fin (M + 1), C (H_inf i) * pderiv i (Δ j)) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hΔ_pd j
    obtain ⟨w, hw⟩ : ∃ w, eval w (pderiv i₀ (Δ j)) ≠ 0 := by
      by_contra! h0; exact hi₀ (MvPolynomial.funext h0)
    let L_w : MvPolynomial (Fin (M + 1)) K := ∑ i, C (eval w (pderiv i (Δ j))) * X i
    refine ⟨L_w, fun h0 ↦ hw ?_, fun H_inf hne h0 ↦ hne <| by
      simpa [L_w, map_sum, map_mul, mul_comm] using congrArg (eval w) h0⟩
    have hc := congrArg (eval (Pi.single i₀ (1 : K))) h0
    simp only [L_w, map_sum, map_mul, eval_C, eval_X, map_zero] at hc
    rw [Finset.sum_eq_single i₀ (fun i _ hii ↦ by simp [Pi.single_eq_of_ne hii])
      (fun h ↦ (h (Finset.mem_univ i₀)).elim)] at hc; simpa using hc
  choose L hL_ne hL using hLw
  refine ⟨G_inf * ∏ j : Fin c, (Δ j * L j), mul_ne_zero hG_inf
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero (hΔ_ne j) (hL_ne j)), fun H_inf hne ↦ ?_⟩
  rw [map_mul, map_prod] at hne; refine ⟨left_ne_zero_of_mul hne, fun j ↦ ?_⟩
  have hj : eval H_inf (Δ j) * eval H_inf (L j) ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hne
    (Finset.prod_eq_zero (Finset.mem_univ j) (by rwa [map_mul]))
  exact ⟨left_ne_zero_of_mul hj, hL j H_inf (right_ne_zero_of_mul hj)⟩

private lemma isCoprime_prod_derivative {K ι : Type*} [CommRing K] (s : Finset ι)
    (f : ι → Polynomial K) (hsep : ∀ a ∈ s, IsCoprime (f a) (f a).derivative)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → IsCoprime (f a) (f b)) :
    IsCoprime (∏ j ∈ s, f j) (∏ j ∈ s, f j).derivative := by
  classical
  induction s using Finset.induction with
  | empty => simp [isCoprime_one_left]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul]; set g := f a; set P := ∏ j ∈ t, f j
    have hcop : IsCoprime g P := IsCoprime.prod_right fun j hj ↦
      hpair a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))
    obtain ⟨u₁, v₁, h₁⟩ := (hsep a (Finset.mem_insert_self _ _)).mul_right hcop
    obtain ⟨u₂, v₂, h₂⟩ := hcop.symm.mul_right (ih (fun j hj ↦ hsep j (Finset.mem_insert_of_mem hj))
      fun j₁ hj₁ j₂ hj₂ ↦ hpair j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂))
    exact IsCoprime.mul_left ⟨u₁ - v₁ * P.derivative, v₁, by linear_combination h₁⟩
      ⟨u₂ - v₂ * g.derivative, v₂, by linear_combination h₂⟩

/-- **Stage 2 of two-stage finite-subset dual line**: nonzero `D₀` ensuring transversality,
pairwise coprimality, avoidance of `B` and `G₀`, and linear independence of `H₀, H_∞`. -/
theorem exists_pencil_zero_poly {K : Type*} [Field K] {M c : ℕ}
    (Δ : Fin c → MvPolynomial (Fin (M + 1)) K) (δ : Fin c → ℕ)
    (hΔ_irr : ∀ j, Irreducible (Δ j)) (hΔ_hom : ∀ j, (Δ j).IsHomogeneous (δ j))
    (hδ : ∀ j, 1 ≤ δ j) (hpair : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ Associated (Δ j₁) (Δ j₂))
    {H_inf : Fin (M + 1) → K} (hHinf_ne : H_inf ≠ 0) (hinf : ∀ j, eval H_inf (Δ j) ≠ 0)
    (hdir : ∀ j, (∑ i : Fin (M + 1), C (H_inf i) * pderiv i (Δ j)) ≠ 0)
    (B : Fin c → MvPolynomial (Fin (M + 1)) K) (hB : ∀ j, ¬ Δ j ∣ B j)
    (G₀ : MvPolynomial (Fin (M + 1)) K) (hG₀ : G₀ ≠ 0) :
    ∃ D₀ : MvPolynomial (Fin (M + 1)) K, D₀ ≠ 0 ∧
      ∀ H₀ : Fin (M + 1) → K, eval H₀ D₀ ≠ 0 →
        eval H₀ G₀ ≠ 0 ∧ (∀ j, eval H₀ (Δ j) ≠ 0) ∧
        (1 ≤ M → LinearIndependent K ![H₀, H_inf]) ∧
        (∀ j, (dualLinePoly H₀ H_inf (Δ j)).natDegree = δ j ∧
          IsCoprime (dualLinePoly H₀ H_inf (Δ j)) (dualLinePoly H₀ H_inf (Δ j)).derivative ∧
          IsCoprime (dualLinePoly H₀ H_inf (Δ j)) (dualLinePoly H₀ H_inf (B j))) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ →
          IsCoprime (dualLinePoly H₀ H_inf (Δ j₁)) (dualLinePoly H₀ H_inf (Δ j₂))) ∧
        (dualLinePoly H₀ H_inf (∏ j : Fin c, Δ j)).natDegree = ∑ j : Fin c, δ j ∧
        IsCoprime (dualLinePoly H₀ H_inf (∏ j : Fin c, Δ j))
          (dualLinePoly H₀ H_inf (∏ j : Fin c, Δ j)).derivative := by
  classical
  have hsep (j : Fin c) : ∃ D : MvPolynomial (Fin (M + 1)) K, D ≠ 0 ∧ ∀ H₀ : Fin (M + 1) → K,
      eval H₀ D ≠ 0 → IsCoprime (dualLinePoly H₀ H_inf (Δ j))
        (dualLinePoly H₀ H_inf (Δ j)).derivative := by
    obtain ⟨_, _, _, hcop⟩ :=
      irreducible_and_coprime_genericPencilPoly (hΔ_irr j) (hΔ_hom j) (hδ j) (hinf j) (hdir j)
    rw [Polynomial.derivative_map] at hcop
    obtain ⟨D, hD0, hD⟩ := exists_bezout_denom_of_isCoprime hcop
    exact ⟨D, hD0, fun H₀ hH₀ ↦ by
      simpa [← Polynomial.derivative_map, map_eval_genericPencilPoly'] using hD H₀ hH₀⟩
  choose D_sep hDsep_ne hDsep using hsep
  choose D_B hDB_ne hDB using fun j ↦
    exists_coprime_dualLine_poly (hΔ_irr j) (hΔ_hom j) (hδ j) (hinf j) (hdir j) (hB j)
  have hCross (p : Fin c × Fin c) : ∃ D : MvPolynomial (Fin (M + 1)) K, D ≠ 0 ∧
      ∀ H₀ : Fin (M + 1) → K, eval H₀ D ≠ 0 → p.1 ≠ p.2 →
        IsCoprime (dualLinePoly H₀ H_inf (Δ p.1)) (dualLinePoly H₀ H_inf (Δ p.2)) := by
    by_cases hne : p.1 = p.2
    · exact ⟨1, one_ne_zero, fun _ _ h ↦ absurd hne h⟩
    · obtain ⟨D, hD0, hD⟩ := exists_coprime_dualLine_poly (hΔ_irr p.1) (hΔ_hom p.1) (hδ p.1)
        (hinf p.1) (hdir p.1) fun hd ↦
          hpair p.1 p.2 hne ((hΔ_irr p.1).associated_of_dvd (hΔ_irr p.2) hd)
      exact ⟨D, hD0, fun H₀ hH₀ _ ↦ hD H₀ hH₀⟩
  choose D_cr hDcr_ne hDcr using hCross
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin (M + 1), H_inf j₁ ≠ 0 := Function.ne_iff.mp hHinf_ne
  let j₂ (hM : 1 ≤ M) : Fin (M + 1) := if j₁ = 0 then ⟨1, by omega⟩ else 0
  let L_dep : MvPolynomial (Fin (M + 1)) K :=
    if hM : 1 ≤ M then C (H_inf j₁) * X (j₂ hM) - C (H_inf (j₂ hM)) * X j₁ else 1
  have hLdep_ne : L_dep ≠ 0 := by
    by_cases hM : 1 ≤ M
    · simp only [L_dep, hM, ↓reduceDIte]
      have hj₂₁ : j₂ hM ≠ j₁ := by
        dsimp only [j₂]; split_ifs with h0 <;> [subst h0; skip] <;> simp [Fin.ext_iff, Ne.symm, *]
      intro h0; have hev := congrArg (eval (Pi.single (j₂ hM) (1 : K))) h0
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hj₂₁.symm, hj₁] at hev
    · simp [L_dep, hM]
  refine ⟨G₀ * L_dep * (∏ j : Fin c, (Δ j * D_sep j * D_B j)) * (∏ p : Fin c × Fin c, D_cr p),
    mul_ne_zero (mul_ne_zero (mul_ne_zero hG₀ hLdep_ne) (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero (mul_ne_zero (hΔ_irr j).ne_zero (hDsep_ne j)) (hDB_ne j)))
      (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hDcr_ne p), fun H₀ hH₀ ↦ ?_⟩
  simp only [map_mul, map_prod] at hH₀
  have h1 := left_ne_zero_of_mul hH₀; have hcr_all := right_ne_zero_of_mul hH₀
  have h2 := left_ne_zero_of_mul h1; have hj_all := right_ne_zero_of_mul h1
  have hj_each (j : Fin c) : eval H₀ (Δ j) ≠ 0 ∧ eval H₀ (D_sep j) ≠ 0 ∧ eval H₀ (D_B j) ≠ 0 := by
    have hjj : eval H₀ (Δ j) * eval H₀ (D_sep j) * eval H₀ (D_B j) ≠ 0 := fun h0 ↦
      hj_all (Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [map_mul] using h0))
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hjj),
      right_ne_zero_of_mul (left_ne_zero_of_mul hjj), right_ne_zero_of_mul hjj⟩
  have hdeg_j (j : Fin c) : (dualLinePoly H₀ H_inf (Δ j)).natDegree = δ j := by
    obtain ⟨hQ_deg, hQ_lc, _, _⟩ :=
      irreducible_and_coprime_genericPencilPoly (hΔ_irr j) (hΔ_hom j) (hδ j) (hinf j) (hdir j)
    rw [← map_eval_genericPencilPoly']
    refine le_antisymm (Polynomial.natDegree_map_le.trans hQ_deg.le)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_map, ← hQ_deg]
    change eval H₀ (genericPencilPoly H_inf (Δ j)).leadingCoeff ≠ 0
    rw [hQ_lc, eval_C]; exact hinf j
  have hcr (j₁' j₂' : Fin c) (hne : j₁' ≠ j₂') :=
    hDcr (j₁', j₂') H₀ (fun h0 ↦ hcr_all (Finset.prod_eq_zero (Finset.mem_univ (j₁', j₂')) h0)) hne
  have hprod_map : dualLinePoly H₀ H_inf (∏ j : Fin c, Δ j) =
      ∏ j : Fin c, dualLinePoly H₀ H_inf (Δ j) := map_prod _ _ _
  have hne_j (j : Fin c) : dualLinePoly H₀ H_inf (Δ j) ≠ 0 := fun h0 ↦ by
    have := hdeg_j j; rw [h0, Polynomial.natDegree_zero] at this; have := hδ j; omega
  refine ⟨left_ne_zero_of_mul h2, fun j ↦ (hj_each j).1, fun hM ↦ ?_,
    fun j ↦ ⟨hdeg_j j, hDsep j H₀ (hj_each j).2.1, hDB j H₀ (hj_each j).2.2⟩, hcr,
    by rw [hprod_map, Polynomial.natDegree_prod _ _ fun j _ ↦ hne_j j]
       exact Finset.sum_congr rfl fun j _ ↦ hdeg_j j,
    by rw [hprod_map]; exact isCoprime_prod_derivative Finset.univ
         (fun j ↦ dualLinePoly H₀ H_inf (Δ j)) (fun j _ ↦ hDsep j H₀ (hj_each j).2.1)
         (fun j₁' _ j₂' _ hne ↦ hcr j₁' j₂' hne)⟩
  have hdet : H_inf j₁ * H₀ (j₂ hM) - H_inf (j₂ hM) * H₀ j₁ ≠ 0 := by
    simpa [L_dep, hM] using right_ne_zero_of_mul h2
  rw [Fintype.linearIndependent_iff]; intro coef hc i
  have ha := congrFun hc j₁; have hb := congrFun hc (j₂ hM)
  simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply] at ha hb
  have hc0 : coef 0 = 0 := (mul_eq_zero.mp (show (H_inf j₁ * H₀ (j₂ hM) - H_inf (j₂ hM) * H₀ j₁) *
    coef 0 = 0 by linear_combination H_inf j₁ * hb - H_inf (j₂ hM) * ha)).resolve_left hdet
  have hc1 : coef 1 = 0 := (mul_eq_zero.mp (by simpa [hc0] using ha)).resolve_right hj₁
  fin_cases i <;> assumption

/-- Monic polynomial `X ^ d + ∑ i : Fin d, c i · X ^ i` with prescribed lower coefficients. -/
@[expose] def monicPolyOfCoeffs {F : Type*} [CommRing F] {d : ℕ} (c : Fin d → F) : Polynomial F :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

/-- Finite set of all monic irreducible polynomials of degree `d` over a finite field `F`. -/
@[expose] def monicIrredFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Finset (Polynomial F) := by
  classical exact (Finset.univ.image (monicPolyOfCoeffs (F := F) (d := d))).filter Irreducible

/-- Every element of `monicIrredFinset F d` is monic, irreducible, and of degree `d`. -/
theorem mem_monicIrredFinset_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    {f : Polynomial F} : f ∈ monicIrredFinset F d ↔ f.Monic ∧ f.natDegree = d ∧ Irreducible f := by
  classical
  have hmd (c : Fin d → F) : (monicPolyOfCoeffs c).Monic ∧ (monicPolyOfCoeffs c).natDegree = d := by
    cases d with
    | zero => simp [monicPolyOfCoeffs]
    | succ d =>
      have hlt : (∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree <
          (Polynomial.X ^ (d + 1) : Polynomial F).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        exact Nat.lt_succ_of_le <| Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
          ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le i)).trans
            (Nat.le_of_lt_succ i.2)
      exact ⟨(Polynomial.monic_X_pow _).add_of_left (Polynomial.degree_lt_degree hlt),
        (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans (Polynomial.natDegree_X_pow _)⟩
  simp only [monicIrredFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨c, hc⟩, hi⟩ ↦ ⟨hc ▸ (hmd c).1, hc ▸ (hmd c).2, hi⟩,
    fun ⟨hm, hd, hi⟩ ↦ ⟨⟨fun i ↦ f.coeff i, ?_⟩, hi⟩⟩
  ext k
  have hsum : (∑ i : Fin d, Polynomial.C (f.coeff i) * Polynomial.X ^ (i : ℕ)).coeff k =
      ∑ i : Fin d, if k = (i : ℕ) then f.coeff i else 0 := by
    change (Polynomial.lcoeff F k) _ = _; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [monicPolyOfCoeffs, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum]
  by_cases hk : k < d
  · rw [ite_eq_right (by omega), zero_add, Finset.sum_eq_single ⟨k, hk⟩
      (fun i _ hi ↦ ite_eq_right fun h ↦ hi (Fin.ext h.symm))
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega), add_zero]
    by_cases hkd : k = d
    · subst hkd; rw [ite_eq_left rfl, ← hd]; exact hm.leadingCoeff.symm
    · rw [ite_eq_right hkd]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Degree-`d` closed points of `ℙ¹_F \ S_excl` (`none` = `∞`, `some f` = monic irreducible `f`). -/
@[expose] def projLineClosedPtsDeg (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (S_excl : Finset (Option (Polynomial F))) : ℕ → Finset (Option (Polynomial F))
  | 0 => ∅ | 1 => (insert none ((monicIrredFinset F 1).image some)) \ S_excl
  | d + 2 => ((monicIrredFinset F (d + 2)).image some) \ S_excl

@[simp] theorem projLineClosedPtsDeg_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (S_excl : Finset (Option (Polynomial F))) : projLineClosedPtsDeg F S_excl 0 = ∅ := rfl

@[simp] theorem projLineClosedPtsDeg_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (S_excl : Finset (Option (Polynomial F))) :
    projLineClosedPtsDeg F S_excl 1 = (insert none ((monicIrredFinset F 1).image some)) \ S_excl :=
  rfl

/-- Every element `x` of a finite field `E` satisfies `x ^ (|E| ^ k) = x` for all `k ≥ 1`. -/
theorem pow_card_mul_eq_self {E : Type*} [Field E] [Fintype E] (x : E) :
    ∀ k : ℕ, 1 ≤ k → x ^ (Fintype.card E) ^ k = x
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simpa using FiniteField.pow_card x
  | k + 2, _ => by
    rw [pow_succ, pow_mul, pow_card_mul_eq_self x (k + 1) (by omega), FiniteField.pow_card x]

/-- **Closed-point divisor-sum bound on `ℙ¹_F \ S_excl`**. -/
theorem sum_divisors_mul_card_projLineClosedPtsDeg_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (S_excl : Finset (Option (Polynomial F))) {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ Nat.divisors n, d * (projLineClosedPtsDeg F S_excl d).card) ≤
      Fintype.card F ^ n + 1 := by
  classical
  have hcard_le (d : ℕ) : (projLineClosedPtsDeg F S_excl d).card ≤
      (monicIrredFinset F d).card + if d = 1 then 1 else 0 := match d with
    | 0 => by simp [projLineClosedPtsDeg]
    | 1 => (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_insert_le _ _).trans
        (by simpa [add_comm] using
          Nat.add_le_add_right (Finset.card_image_le (f := some) (s := monicIrredFinset F 1)) 1))
    | d + 2 => by
        change (((monicIrredFinset F (d + 2)).image some) \ S_excl).card ≤ _
        simpa using (Finset.card_le_card Finset.sdiff_subset).trans
          (Finset.card_image_le (f := some) (s := monicIrredFinset F (d + 2)))
  have hsum_le : (∑ d ∈ Nat.divisors n, d * (projLineClosedPtsDeg F S_excl d).card) ≤
      (∑ d ∈ Nat.divisors n, d * (monicIrredFinset F d).card) + 1 := by
    refine (Finset.sum_le_sum fun d _ ↦ Nat.mul_le_mul_left d (hcard_le d)).trans ?_
    simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    exact Nat.add_le_add_left (by
      rw [Finset.sum_eq_single 1 (fun d _ hd1 ↦ by simp [hd1])
        (fun h ↦ (h (Nat.one_mem_divisors.mpr (by omega))).elim)]; simp) _
  refine hsum_le.trans (Nat.add_le_add_right ?_ 1)
  let T : Finset (Σ _ : ℕ, Polynomial F) := (Nat.divisors n).sigma (monicIrredFinset F)
  have hpair : Set.Pairwise (T : Set (Σ _ : ℕ, Polynomial F)) fun p₁ p₂ ↦ IsCoprime p₁.2 p₂.2 := by
    intro p₁ hp₁ p₂ hp₂ hpq
    obtain ⟨hm₁, hd₁, hi₁⟩ := mem_monicIrredFinset_iff.mp (Finset.mem_sigma.mp hp₁).2
    obtain ⟨hm₂, hd₂, hi₂⟩ := mem_monicIrredFinset_iff.mp (Finset.mem_sigma.mp hp₂).2
    refine hi₁.coprime_iff_not_dvd.mpr fun hdvd ↦ hpq ?_
    have heq := Polynomial.eq_of_monic_of_associated hm₁ hm₂ (hi₁.associated_of_dvd hi₂ hdvd)
    cases p₁; cases p₂; dsimp only at heq hd₁ hd₂; subst heq; congr 1; omega
  have hdvd_all : (∏ p ∈ T, p.2) ∣ Polynomial.X ^ (Fintype.card F ^ n) - Polynomial.X :=
    Finset.prod_dvd_of_coprime hpair fun p hp ↦ by
      obtain ⟨_, hdeg, hirr⟩ := mem_monicIrredFinset_iff.mp (Finset.mem_sigma.mp hp).2
      have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1
      have : Fact (Irreducible p.2) := ⟨hirr⟩
      have hfin : Module.finrank F (AdjoinRoot p.2) = p.1 :=
        hdeg ▸ (AdjoinRoot.powerBasis hirr.ne_zero).finrank
      have : FiniteDimensional F (AdjoinRoot p.2) := Module.finite_of_finrank_pos
        (by rw [hfin]; exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hdiv; omega)
      have : Finite (AdjoinRoot p.2) := Module.finite_of_finite F
      let _ : Fintype (AdjoinRoot p.2) := Fintype.ofFinite _
      have hcardE : Fintype.card (AdjoinRoot p.2) = Fintype.card F ^ p.1 := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Module.natCard_eq_pow_finrank (K := F), hfin]
      obtain ⟨k, hk⟩ := hdiv
      have hroot : (AdjoinRoot.root p.2) ^ (Fintype.card F ^ n) = AdjoinRoot.root p.2 := by
        rw [hk, pow_mul, ← hcardE]
        exact pow_card_mul_eq_self _ k (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk; omega)
      exact AdjoinRoot.mk_eq_zero.mp (by rw [← AdjoinRoot.aeval_eq]; simp [hroot])
  have hQn2 : 2 ≤ Fintype.card F ^ n :=
    le_trans Fintype.one_lt_card (Nat.le_self_pow (by omega : n ≠ 0) (Fintype.card F))
  have hXsub_deg :
      (Polynomial.X ^ (Fintype.card F ^ n) - (Polynomial.X : Polynomial F)).natDegree =
        Fintype.card F ^ n := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  have hP_deg : (∏ p ∈ T, p.2).natDegree =
      ∑ d ∈ Nat.divisors n, d * (monicIrredFinset F d).card := by
    rw [Polynomial.natDegree_prod T (fun p ↦ p.2) fun p hp ↦
      (mem_monicIrredFinset_iff.mp (Finset.mem_sigma.mp hp).2).2.2.ne_zero, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [Finset.sum_congr rfl (fun f hf ↦ (mem_monicIrredFinset_iff.mp hf).2.1),
        Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hP_deg, ← hXsub_deg]
  exact Polynomial.natDegree_le_of_dvd hdvd_all fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hXsub_deg; omega


end FiniteSubsetDualLine

/-! ### Section 2: Proper Hypersurface Spreading-Out to Principal Localizations -/
section HypersurfaceSpreadingOut

private lemma linearHomogIdeal_map_eq {R S : CommRingCat.{0}} (ψ : R ⟶ S) {M : ℕ}
    (H : Fin (M + 1) → R) :
    (linearHomogIdeal (fun r ↦ ψ.hom (H r))).toIdeal =
      (linearHomogIdeal H).toIdeal.map (MvPolynomial.map ψ.hom) := by
  rw [linearHomogIdeal_toIdeal, linearHomogIdeal_toIdeal, Ideal.map_span, Set.image_singleton]
  congr 2; rw [linearFormPoly_eq, linearFormPoly_eq, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

/-- Proper single-hyperplane spreading-out: if `Y ∩ V₊(H)` is smooth of relative dimension `d`
over the fiber `φ : R ⟶ K`, it spreads out to `Localization.Away g` for some `g` with `φ g ≠ 0`.
-/
theorem exists_away_smooth_hyperplaneSlice {R : CommRingCat.{0}} [IsNoetherianRing R]
    {K : Type} [Field K] (φ : R ⟶ CommRingCat.of K) {M d : ℕ} {Y : Over (Spec R)} [IsProper Y.hom]
    [SmoothOfRelativeDimension (d + 1) Y.hom] (i_Y : Y.left ⟶ Proj (projSpaceGraded R M))
    [IsClosedImmersion i_Y] (hi_Y : i_Y ≫ Proj.toSpecCoeff (projSpaceGraded R M) = Y.hom)
    (H : Fin (M + 1) → R)
    (hsm_fib : SmoothOfRelativeDimension d
      (hyperplaneSliceProj (baseChangeProjEmb φ i_Y hi_Y) (fun r ↦ φ.hom (H r)) ≫
        pullback.snd Y.hom (Spec.map φ))) :
    ∃ g : R, φ.hom g ≠ 0 ∧
      let f_g : R ⟶ CommRingCat.of (Localization.Away g) :=
        ofHom (algebraMap R (Localization.Away g))
      SmoothOfRelativeDimension d
        (hyperplaneSliceProj (baseChangeProjEmb f_g i_Y hi_Y)
            (fun r ↦ algebraMap R (Localization.Away g) (H r)) ≫
          pullback.snd Y.hom (Spec.map f_g)) := by
  let j := hyperplaneSliceProj i_Y H
  obtain ⟨e_K, heK_snd, _⟩ := homogSliceRing_baseChange_iso φ i_Y hi_Y (linearHomogIdeal H)
    (linearHomogIdeal (fun r ↦ φ.hom (H r))) (linearHomogIdeal_map_eq φ H)
  have hsm_pbK : SmoothOfRelativeDimension d (pullback.snd (j ≫ Y.hom) (Spec.map φ)) := by
    rw [← heK_snd]; simpa using smoothOfRelativeDimension_comp 0 d e_K.hom _
  let p : PrimeSpectrum R := ⟨RingHom.ker φ.hom, RingHom.ker_isPrime φ.hom⟩
  have _ : p.asIdeal.IsPrime := p.isPrime
  let κ := p.asIdeal.ResidueField
  let ψ₀ : κ →+* K :=
    Ideal.ResidueField.lift p.asIdeal φ.hom le_rfl fun _ hx ↦ isUnit_iff_ne_zero.mpr hx
  let ι_κ : R ⟶ CommRingCat.of κ := ofHom (algebraMap R κ)
  have hfac : ι_κ ≫ ofHom ψ₀ = φ := CommRingCat.hom_ext <| RingHom.ext fun r ↦
    Ideal.ResidueField.lift_algebraMap p.asIdeal φ.hom le_rfl
      (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx) r
  have hsm_pbκ : SmoothOfRelativeDimension d (pullback.snd (j ≫ Y.hom) (Spec.map ι_κ)) := by
    have hpb0 := (IsPullback.of_hasPullback (pullback.snd (j ≫ Y.hom) (Spec.map ι_κ))
      (Spec.map (ofHom ψ₀))).paste_horiz (IsPullback.of_hasPullback (j ≫ Y.hom) (Spec.map ι_κ))
    have hpb : IsPullback
        (pullback.fst (pullback.snd (j ≫ Y.hom) (Spec.map ι_κ)) (Spec.map (ofHom ψ₀)) ≫
          pullback.fst (j ≫ Y.hom) (Spec.map ι_κ))
        (pullback.snd (pullback.snd (j ≫ Y.hom) (Spec.map ι_κ)) (Spec.map (ofHom ψ₀)))
        (j ≫ Y.hom) (Spec.map φ) := by rwa [← Spec.map_comp, hfac] at hpb0
    have _ : SmoothOfRelativeDimension d
        (pullback.snd (pullback.snd (j ≫ Y.hom) (Spec.map ι_κ)) (Spec.map (ofHom ψ₀))) := by
      rw [← hpb.isoPullback_hom_snd]
      simpa using smoothOfRelativeDimension_comp 0 d hpb.isoPullback.hom
        (pullback.snd (j ≫ Y.hom) (Spec.map φ))
    exact smoothOfRelativeDimension_of_baseChange_field ψ₀
      (pullback.snd (j ≫ Y.hom) (Spec.map ι_κ)) d
  have _ : IsProper (j ≫ Y.hom) := inferInstance
  obtain ⟨g, hgp, hsm_g⟩ :=
    exists_away_smoothOfRelativeDimension_of_open_cover (j ≫ Y.hom) p d fun z hz ↦ by
      obtain ⟨l, hl⟩ := Opens.mem_iSup.mp
        (by rw [iSup_basicOpen_projSpace_eq_top]; trivial :
          i_Y (j z) ∈ ⨆ l, Proj.basicOpen (projSpaceGraded R M) (X l))
      let V : Y.left.Opens := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l)
      have hV : IsAffineOpen V :=
        (Proj.isAffineOpen_basicOpen (projSpaceGraded R M) (X l)
          (X_mem_projSpaceGraded R M l) one_pos).preimage i_Y
      have hzV : j z ∈ V := hl
      let B := Γ(Y.left, V)
      let h : B := ringChartCoordHom i_Y l V le_rfl (dehomogenize l (linearFormPoly H))
      obtain ⟨e₀, he₀⟩ := homogSliceRing_chart_iso i_Y (linearHomogIdeal H) l V hV le_rfl
      have hJeq : ((linearHomogIdeal H).toIdeal.map (dehomogenize l)).map
          (ringChartCoordHom i_Y l V le_rfl) = Ideal.span {h} := by
        rw [linearHomogIdeal_toIdeal, Ideal.map_span, Set.image_singleton, Ideal.map_span,
          Set.image_singleton]
      let Bq := B ⧸ Ideal.span {h}
      let e : (j ⁻¹ᵁ V : Scheme.{0}) ≅ Spec (.of Bq) :=
        e₀ ≪≫ Scheme.Spec.mapIso
          (Ideal.quotientEquivAlgOfEq B hJeq.symm).toRingEquiv.toCommRingCatIso.op
      have he : e.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk (Ideal.span {h}))) =
          (j ∣_ V) ≫ hV.isoSpec.hom := by
        rw [Iso.trans_hom, Category.assoc]
        exact (congrArg (e₀.hom ≫ ·) (by
          change Spec.map _ ≫ Spec.map _ = _; rw [← Spec.map_comp]; congr 1)).trans he₀
      let φ_V : R ⟶ B := (Scheme.ΓSpecIso R).inv ≫ Y.hom.appLE ⊤ V le_top
      let _ : Algebra R B := φ_V.hom.toAlgebra
      have hV_spec : hV.fromSpec ≫ Y.hom = Spec.map φ_V := fromSpec_comp_eq_SpecMap Y.hom hV
      let φ_Bq : R ⟶ CommRingCat.of Bq := φ_V ≫ ofHom (Ideal.Quotient.mk (Ideal.span {h}))
      have hq_spec : (j ⁻¹ᵁ V).ι ≫ j ≫ Y.hom = e.hom ≫ Spec.map φ_Bq := by
        rw [Spec.map_comp, ← Category.assoc e.hom, he, Category.assoc, ← hV_spec,
          hV.isoSpec_hom_fromSpec_assoc, morphismRestrict_ι_assoc]
      have _ : Algebra.SmoothOfRelativeDimension (d + 1) R B :=
        smooth_algebra_of_isAffineOpen (d := d + 1) Y.hom hV
      have _ : Algebra.SmoothOfRelativeDimension d κ
          (p.asIdeal.Fiber B ⧸ Ideal.span {(1 : κ) ⊗ₜ[R] h}) := by
        have hpb_open :
            SmoothOfRelativeDimension d (pullback.snd (Spec.map φ_Bq) (Spec.map ι_κ)) := by
          have hsm_open : SmoothOfRelativeDimension d
              (pullback.snd ((j ⁻¹ᵁ V).ι ≫ j ≫ Y.hom) (Spec.map ι_κ)) := by
            let e_pb := pullbackRightPullbackFstIso (j ≫ Y.hom) (Spec.map ι_κ) (j ⁻¹ᵁ V).ι
            rw [show pullback.snd ((j ⁻¹ᵁ V).ι ≫ j ≫ Y.hom) (Spec.map ι_κ) =
                (e_pb.inv ≫ pullback.snd (j ⁻¹ᵁ V).ι (pullback.fst (j ≫ Y.hom) (Spec.map ι_κ))) ≫
                  pullback.snd (j ≫ Y.hom) (Spec.map ι_κ) by
              rw [Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd]]
            have _ : SmoothOfRelativeDimension 0
                (e_pb.inv ≫ pullback.snd (j ⁻¹ᵁ V).ι (pullback.fst (j ≫ Y.hom) (Spec.map ι_κ))) :=
              inferInstance
            simpa using smoothOfRelativeDimension_comp 0 d
              (e_pb.inv ≫ pullback.snd (j ⁻¹ᵁ V).ι (pullback.fst (j ≫ Y.hom) (Spec.map ι_κ)))
              (pullback.snd (j ≫ Y.hom) (Spec.map ι_κ))
          rw [hq_spec] at hsm_open
          let e_pb := pullbackRightPullbackFstIso (Spec.map φ_Bq) (Spec.map ι_κ) e.hom
          let snd_e := pullback.snd e.hom (pullback.fst (Spec.map φ_Bq) (Spec.map ι_κ))
          have _ : IsIso snd_e := inferInstance
          have hhom : e_pb.hom ≫ pullback.snd (e.hom ≫ Spec.map φ_Bq) (Spec.map ι_κ) =
              snd_e ≫ pullback.snd (Spec.map φ_Bq) (Spec.map ι_κ) := by
            rw [← pullbackRightPullbackFstIso_inv_snd_snd, Iso.hom_inv_id_assoc]
          rw [show pullback.snd (Spec.map φ_Bq) (Spec.map ι_κ) =
              (inv snd_e ≫ e_pb.hom) ≫ pullback.snd (e.hom ≫ Spec.map φ_Bq) (Spec.map ι_κ) by
            rw [Category.assoc, hhom, IsIso.inv_hom_id_assoc]]
          have _ : SmoothOfRelativeDimension 0 (inv snd_e ≫ e_pb.hom) := inferInstance
          simpa using smoothOfRelativeDimension_comp 0 d (inv snd_e ≫ e_pb.hom)
            (pullback.snd (e.hom ≫ Spec.map φ_Bq) (Spec.map ι_κ))
        have _ : Algebra.SmoothOfRelativeDimension d κ (κ ⊗[R] Bq) := by
          let e_sp := (pullbackSymmetry (Spec.map φ_Bq) (Spec.map ι_κ)).trans
            (pullbackSpecIso R κ Bq)
          refine algSmoothOfSpec d ?_
          rw [show Spec.map (ofHom (algebraMap κ (κ ⊗[R] Bq))) =
              e_sp.inv ≫ pullback.snd (Spec.map φ_Bq) (Spec.map ι_κ) by
            dsimp only [e_sp]; rw [Iso.trans_inv, Category.assoc, pullbackSymmetry_inv_comp_snd]
            exact (pullbackSpecIso_inv_fst R κ Bq).symm]
          simpa using smoothOfRelativeDimension_comp 0 d e_sp.inv
            (pullback.snd (Spec.map φ_Bq) (Spec.map ι_κ))
        exact Algebra.SmoothOfRelativeDimension.of_algEquiv <|
          (Algebra.TensorProduct.tensorQuotientEquiv (R := R) κ B κ (Ideal.span {h})).trans
            (Ideal.quotientEquivAlgOfEq κ (by rw [Ideal.map_span, Set.image_singleton]; rfl))
      let q_pt : PrimeSpectrum Bq := e.hom ⟨z, hzV⟩
      have hcomap_p : q_pt.asIdeal.comap (algebraMap R Bq) = p.asIdeal := by
        have h1 : Spec.map φ_Bq q_pt = p := by
          change (e.hom ≫ Spec.map φ_Bq) ⟨z, hzV⟩ = p; rw [← hq_spec]; exact hz
        exact congrArg PrimeSpectrum.asIdeal h1
      obtain ⟨s, hs_nmem, hsm_s⟩ := exists_notMem_smoothOfRelativeDimension_quotient_of_fiber
        (R := R) (d := d) h p.asIdeal q_pt.asIdeal hcomap_p
      let u_loc : Spec (.of (Localization.Away s)) ⟶ Spec (.of Bq) :=
        Spec.map (ofHom (algebraMap Bq (Localization.Away s)))
      let u_X : Spec (.of (Localization.Away s)) ⟶ hyperplaneSlice i_Y H :=
        u_loc ≫ e.inv ≫ (j ⁻¹ᵁ V).ι
      have _ : IsOpenImmersion u_X := inferInstance
      have hu_comp : u_X ≫ j ≫ Y.hom = Spec.map (ofHom (algebraMap R (Localization.Away s))) := by
        dsimp only [u_X, u_loc]
        rw [Category.assoc, Category.assoc, hq_spec, ← Category.assoc e.inv, Iso.inv_hom_id,
          Category.id_comp, ← Spec.map_comp]; rfl
      obtain ⟨w, hw⟩ : q_pt ∈ Set.range u_loc :=
        (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).symm ▸ hs_nmem
      have huw : u_X w = z := by
        change (j ⁻¹ᵁ V).ι (e.inv (u_loc w)) = z; rw [hw]
        change (j ⁻¹ᵁ V).ι ((e.hom ≫ e.inv) ⟨z, hzV⟩) = z; rw [Iso.hom_inv_id]; rfl
      have hsm_u : SmoothOfRelativeDimension d (u_X ≫ j ≫ Y.hom) := by
        rw [hu_comp]; exact specSmoothOfAlg (R := R) (S := Localization.Away s) d
      obtain ⟨U₀, hU₀, V₀, hV₀, hwV₀, e₀', hst₀⟩ := hsm_u.1 w
      let V₁ : (hyperplaneSlice i_Y H).Opens := u_X ''ᵁ V₀
      have hV₁ : IsAffineOpen V₁ := hV₀.image_of_isOpenImmersion u_X
      have hzV₁ : z ∈ V₁ := ⟨w, hwV₀, huw⟩
      have e₁ : V₁ ≤ (j ≫ Y.hom) ⁻¹ᵁ U₀ := by rintro _ ⟨y, hy, rfl⟩; exact e₀' hy
      have hheq : (u_X ≫ j ≫ Y.hom).appLE U₀ V₀ e₀' =
          (j ≫ Y.hom).appLE U₀ V₁ e₁ ≫ (u_X.appIso V₀).hom := by
        rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
      rw [hheq] at hst₀
      exact ⟨U₀, hU₀, V₁, hV₁, hzV₁, e₁,
        (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).cancel_right_isIso _ _
          |>.mp hst₀⟩
  refine ⟨g, fun h0 ↦ hgp (RingHom.mem_ker.mpr h0), ?_⟩
  dsimp only
  let f_g : R ⟶ CommRingCat.of (Localization.Away g) := ofHom (algebraMap R (Localization.Away g))
  obtain ⟨e_g, heg_snd, _⟩ := homogSliceRing_baseChange_iso f_g i_Y hi_Y (linearHomogIdeal H)
    (linearHomogIdeal (fun r ↦ algebraMap R (Localization.Away g) (H r)))
    (linearHomogIdeal_map_eq f_g H)
  rw [show hyperplaneSliceProj (baseChangeProjEmb f_g i_Y hi_Y)
        (fun r ↦ algebraMap R (Localization.Away g) (H r)) ≫ pullback.snd Y.hom (Spec.map f_g) =
      e_g.inv ≫ pullback.snd (j ≫ Y.hom) (Spec.map f_g) from (Iso.eq_inv_comp _).mpr heg_snd]
  simpa using smoothOfRelativeDimension_comp 0 d e_g.inv (pullback.snd (j ≫ Y.hom) (Spec.map f_g))

/-- Double-step proper hypersurface spreading-out for both `Y_t = Y ∩ V₊(H_∞)` (`dim d + 1`) and
`W = Y_t ∩ V₊(H₀)` (`dim d`) to a single principal localization `Localization.Away g` (`φ g ≠ 0`).
-/
theorem exists_away_smooth_hyperplane_pair {R : CommRingCat.{0}} [IsNoetherianRing R]
    {K : Type} [Field K] (φ : R ⟶ CommRingCat.of K) {M d : ℕ} {Y : Over (Spec R)} [IsProper Y.hom]
    [SmoothOfRelativeDimension (d + 2) Y.hom] (i_Y : Y.left ⟶ Proj (projSpaceGraded R M))
    [IsClosedImmersion i_Y] (hi_Y : i_Y ≫ Proj.toSpecCoeff (projSpaceGraded R M) = Y.hom)
    (H₀ H_inf : Fin (M + 1) → R)
    (hsm1 : SmoothOfRelativeDimension (d + 1)
      (hyperplaneSliceProj (baseChangeProjEmb φ i_Y hi_Y) (fun r ↦ φ.hom (H_inf r)) ≫
        pullback.snd Y.hom (Spec.map φ)))
    (hsm2 : SmoothOfRelativeDimension d
      (hyperplaneSliceProj (hyperplaneSliceProj (baseChangeProjEmb φ i_Y hi_Y)
            (fun r ↦ φ.hom (H_inf r)) ≫ baseChangeProjEmb φ i_Y hi_Y)
          (fun r ↦ φ.hom (H₀ r)) ≫
        hyperplaneSliceProj (baseChangeProjEmb φ i_Y hi_Y) (fun r ↦ φ.hom (H_inf r)) ≫
          pullback.snd Y.hom (Spec.map φ))) :
    ∃ g : R, φ.hom g ≠ 0 ∧
      let f_g : R ⟶ CommRingCat.of (Localization.Away g) :=
        ofHom (algebraMap R (Localization.Away g))
      let i_g := baseChangeProjEmb f_g i_Y hi_Y
      let H₀_g := fun r ↦ algebraMap R (Localization.Away g) (H₀ r)
      let H_inf_g := fun r ↦ algebraMap R (Localization.Away g) (H_inf r)
      SmoothOfRelativeDimension (d + 1)
        (hyperplaneSliceProj i_g H_inf_g ≫ pullback.snd Y.hom (Spec.map f_g)) ∧
      SmoothOfRelativeDimension d
        (hyperplaneSliceProj (hyperplaneSliceProj i_g H_inf_g ≫ i_g) H₀_g ≫
          hyperplaneSliceProj i_g H_inf_g ≫ pullback.snd Y.hom (Spec.map f_g)) := by
  obtain ⟨g₁, hg₁, hsm_t1⟩ := exists_away_smooth_hyperplaneSlice φ i_Y hi_Y H_inf hsm1
  let R₁ := CommRingCat.of (Localization.Away g₁)
  have _ : IsNoetherianRing R₁ :=
    IsLocalization.isNoetherianRing (Submonoid.powers g₁) R₁ inferInstance
  let f₁ : R ⟶ R₁ := ofHom (algebraMap R (Localization.Away g₁))
  let Y₁ : Over (Spec R₁) := baseChangeOver f₁ Y
  let i₁ : Y₁.left ⟶ Proj (projSpaceGraded R₁ M) := baseChangeProjEmb f₁ i_Y hi_Y
  have _ : IsClosedImmersion i₁ := instIsClosedImmersion_baseChangeProjEmb f₁ i_Y hi_Y
  let H_inf1 := fun r ↦ f₁.hom (H_inf r); let H₀1 := fun r ↦ f₁.hom (H₀ r)
  let j_t1 := hyperplaneSliceProj i₁ H_inf1
  let Y_t1 : Over (Spec R₁) := Over.mk (j_t1 ≫ Y₁.hom)
  have _ : SmoothOfRelativeDimension (d + 1) Y_t1.hom := hsm_t1
  have _ : IsProper Y₁.hom := inferInstanceAs (IsProper (pullback.snd Y.hom (Spec.map f₁)))
  have _ : IsProper Y_t1.hom :=
    MorphismProperty.comp_mem _ _ _ (inferInstanceAs (IsProper j_t1))
      (inferInstanceAs (IsProper Y₁.hom))
  let φ₁ : R₁ ⟶ CommRingCat.of K :=
    ofHom (IsLocalization.Away.lift g₁ (g := φ.hom) (isUnit_iff_ne_zero.mpr hg₁))
  have hf₁φ₁ : f₁ ≫ φ₁ = φ := CommRingCat.hom_ext <| RingHom.ext fun r ↦
    IsLocalization.Away.lift_eq g₁ (isUnit_iff_ne_zero.mpr hg₁) r
  have hi_t1 : (j_t1 ≫ i₁) ≫ Proj.toSpecCoeff (projSpaceGraded R₁ M) = Y_t1.hom :=
    (Category.assoc _ _ _).trans (congrArg (j_t1 ≫ ·) (baseChangeProjEmb_toSpecCoeff f₁ i_Y hi_Y))
  obtain ⟨e_tK, hetK_emb, hetK_snd⟩ :=
    hyperplaneSlice_baseChange_comp_iso f₁ φ₁ hf₁φ₁ i_Y hi_Y H_inf
  have hsm2_t1 : SmoothOfRelativeDimension d
      (hyperplaneSliceProj (baseChangeProjEmb φ₁ (Y := Y_t1) (j_t1 ≫ i₁) hi_t1)
          (fun r ↦ φ₁.hom (H₀1 r)) ≫ pullback.snd Y_t1.hom (Spec.map φ₁)) :=
    smooth_hyperplaneSlice_of_iso (X₁ := baseChangeOver φ₁ Y_t1)
      (X₂ := Over.mk (hyperplaneSliceProj (baseChangeProjEmb φ i_Y hi_Y) (fun r ↦ φ.hom (H_inf r)) ≫
        pullback.snd Y.hom (Spec.map φ)))
      (baseChangeProjEmb φ₁ (Y := Y_t1) (j_t1 ≫ i₁) hi_t1) _ e_tK hetK_emb hetK_snd _ _
      (funext fun r ↦ ConcreteCategory.congr_hom hf₁φ₁ (H₀ r)) hsm2
  obtain ⟨g₂, hg₂, hsm_w2⟩ :=
    exists_away_smooth_hyperplaneSlice φ₁ (Y := Y_t1) (j_t1 ≫ i₁) hi_t1 H₀1 hsm2_t1
  obtain ⟨k, a₂, ha₂⟩ := IsLocalization.Away.surj g₁ g₂
  have ha₂_ne : φ.hom a₂ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg φ₁.hom ha₂; rw [map_mul, map_pow] at h1
    change φ₁.hom g₂ * φ₁.hom (f₁.hom g₁) ^ k = φ₁.hom (f₁.hom a₂) at h1
    rw [show φ₁.hom (f₁.hom a₂) = φ.hom a₂ from ConcreteCategory.congr_hom hf₁φ₁ a₂,
      show φ₁.hom (f₁.hom g₁) = φ.hom g₁ from ConcreteCategory.congr_hom hf₁φ₁ g₁, h0] at h1
    exact mul_ne_zero hg₂ (pow_ne_zero k hg₁) h1
  let g : R := g₁ * a₂
  have hg_ne : φ.hom g ≠ 0 := by rw [map_mul]; exact mul_ne_zero hg₁ ha₂_ne
  let R₂ := CommRingCat.of (Localization.Away g₂); let R' := CommRingCat.of (Localization.Away g)
  have _ : IsLocalization.Away (algebraMap R (Localization.Away g₁) a₂) (Localization.Away g₂) := by
    rw [← ha₂]
    exact IsLocalization.Away.mul_of_isUnit g₂ (algebraMap R (Localization.Away g₁) g₁ ^ k)
      (by rw [map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit g₁).map _).pow k)
  have _ : IsLocalization.Away g (Localization.Away g₂) :=
    IsLocalization.Away.mul' (Localization.Away g₁) (Localization.Away g₂) g₁ a₂
  let e_loc : Localization.Away g ≃ₐ[R] Localization.Away g₂ :=
    IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) (Localization.Away g₂)
  let f₂ : R₁ ⟶ R₂ := ofHom (algebraMap R₁ (Localization.Away g₂))
  let f_g : R ⟶ R' := ofHom (algebraMap R (Localization.Away g))
  let e_iso : R₂ ⟶ R' := ofHom e_loc.symm.toRingHom
  let f_1' : R₁ ⟶ R' := f₂ ≫ e_iso
  have hf1g : f₁ ≫ f_1' = f_g := CommRingCat.hom_ext <| RingHom.ext fun r ↦ e_loc.symm.commutes r
  obtain ⟨e_t', het'_emb, het'_snd⟩ :=
    hyperplaneSlice_baseChange_comp_iso f₁ f_1' hf1g i_Y hi_Y H_inf
  have _ : IsIso e_t'.inv := Iso.isIso_inv e_t'
  have _ : SmoothOfRelativeDimension (d + 1) (pullback.snd Y_t1.hom (Spec.map f_1')) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (d + 1)).of_isPullback
      (IsPullback.of_hasPullback Y_t1.hom (Spec.map f_1')) hsm_t1
  have hsm_t' : SmoothOfRelativeDimension (d + 1)
      (hyperplaneSliceProj (baseChangeProjEmb f_g i_Y hi_Y) (fun r ↦ f_g.hom (H_inf r)) ≫
        pullback.snd Y.hom (Spec.map f_g)) := by
    rw [show hyperplaneSliceProj (baseChangeProjEmb f_g i_Y hi_Y) (fun r ↦ f_g.hom (H_inf r)) ≫
          pullback.snd Y.hom (Spec.map f_g) =
        e_t'.inv ≫ pullback.snd Y_t1.hom (Spec.map f_1') from (Iso.eq_inv_comp _).mpr het'_snd]
    simpa using smoothOfRelativeDimension_comp 0 (d + 1) e_t'.inv
      (pullback.snd Y_t1.hom (Spec.map f_1'))
  obtain ⟨e_w', _, hew'_snd⟩ :=
    hyperplaneSlice_baseChange_comp_iso f₂ e_iso rfl (Y := Y_t1) (j_t1 ≫ i₁) hi_t1 H₀1
  have _ : IsIso e_w'.inv := Iso.isIso_inv e_w'
  let g_pb := pullback.snd (hyperplaneSliceProj (baseChangeProjEmb f₂ (Y := Y_t1) (j_t1 ≫ i₁) hi_t1)
    (fun r ↦ f₂.hom (H₀1 r)) ≫ (baseChangeOver f₂ Y_t1).hom) (Spec.map e_iso)
  have hsm_pb2 : SmoothOfRelativeDimension d g_pb :=
    (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback
      (IsPullback.of_hasPullback _ (Spec.map e_iso)) hsm_w2
  have hsm_1' : SmoothOfRelativeDimension d
      (hyperplaneSliceProj (baseChangeProjEmb f_1' (Y := Y_t1) (j_t1 ≫ i₁) hi_t1)
          (fun r ↦ f_1'.hom (H₀1 r)) ≫ pullback.snd Y_t1.hom (Spec.map f_1')) := by
    rw [show hyperplaneSliceProj (baseChangeProjEmb f_1' (Y := Y_t1) (j_t1 ≫ i₁) hi_t1)
            (fun r ↦ f_1'.hom (H₀1 r)) ≫ pullback.snd Y_t1.hom (Spec.map f_1') =
        e_w'.inv ≫ g_pb from (Iso.eq_inv_comp _).mpr hew'_snd]
    simpa using smoothOfRelativeDimension_comp 0 d e_w'.inv g_pb (hg := hsm_pb2)
  have hsm_w' : SmoothOfRelativeDimension d
      (hyperplaneSliceProj (hyperplaneSliceProj (baseChangeProjEmb f_g i_Y hi_Y)
            (fun r ↦ f_g.hom (H_inf r)) ≫ baseChangeProjEmb f_g i_Y hi_Y) (fun r ↦ f_g.hom (H₀ r)) ≫
        hyperplaneSliceProj (baseChangeProjEmb f_g i_Y hi_Y) (fun r ↦ f_g.hom (H_inf r)) ≫
          pullback.snd Y.hom (Spec.map f_g)) :=
    smooth_hyperplaneSlice_of_iso
      (X₁ := Over.mk (hyperplaneSliceProj (baseChangeProjEmb f_g i_Y hi_Y)
        (fun r ↦ f_g.hom (H_inf r)) ≫ pullback.snd Y.hom (Spec.map f_g)))
      (X₂ := baseChangeOver f_1' Y_t1) _ (baseChangeProjEmb f_1' (Y := Y_t1) (j_t1 ≫ i₁) hi_t1)
      e_t'.symm ((Iso.inv_comp_eq _).mpr het'_emb.symm) ((Iso.inv_comp_eq _).mpr het'_snd.symm) _ _
      (funext fun r ↦ (ConcreteCategory.congr_hom hf1g (H₀ r)).symm) hsm_1'
  exact ⟨g, hg_ne, hsm_t', hsm_w'⟩

end HypersurfaceSpreadingOut

end PaperLib.AlgebraicGeometry.Cohomology.Etale
