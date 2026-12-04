/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.KleimanAmpleness
public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreDuality
public import PaperLib.AlgebraicGeometry.TangentPositivity.SnapperPositivity
public import PaperLib.AlgebraicGeometry.Variety.AffineProper
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import PaperLib.AlgebraicGeometry.Variety.GenericSequence
public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import PaperLib.AlgebraicGeometry.Variety.SpreadingOutCount

import PaperLib.AlgebraicGeometry.Cohomology.KodairaVanishing
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Hilbert Polynomial and Global Section Dimensions for High Fano Index

This module combines characteristic-zero Kodaira vanishing (`KodairaVanishing`), Kleiman ampleness
(`KleimanAmpleness`), Serre duality (`SerreDuality`), and Snapper–Kleiman intersection theory
(`SnapperIntersection`, `SnapperPositivity`) to compute the degree $L^n$ and the exact global
section dimensions $h^0(X, L^{\otimes t})$ for all $t \in \mathbb{N}$ on a smooth projective
variety $X$ of dimension $n \ge 1$ over an algebraically closed field $K$ of characteristic zero:

- **Projective-space branch** (`-K_X ≥ (n + 1) L`): $L^n = 1$ and
  $h^0(X, L^{\otimes t}) = \binom{t + n}{n}$ for all $t \in \mathbb{N}$.
- **Hyperquadric branch** (`-K_X ≡ n L`): $L^n \in \{1, 2\}$, with
  $h^0(X, L^{\otimes t}) = \binom{t + n}{n}$ if $L^n = 1$, and
  $h^0(X, L^{\otimes t}) = \binom{t + n}{n} + \binom{t + n - 1}{n}$ if $L^n = 2$.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

noncomputable section

section PolynomialInterpolation

private lemma prod_Icc_eval_zero (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (j : ℚ))).eval 0 =
      (k.factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hmem, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, ih, Nat.factorial_succ]
    push_cast; ring

private lemma prod_Icc_monic (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (j : ℚ))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C (j : ℚ)

private lemma prod_Icc_natDegree (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (j : ℚ))).natDegree = k := by
  rw [Polynomial.natDegree_prod_of_monic (Finset.Icc 1 k)
    (fun j : ℕ ↦ Polynomial.X + Polynomial.C (j : ℚ))
    fun j _ ↦ Polynomial.monic_X_add_C (j : ℚ)]
  simp_rw [Polynomial.natDegree_X_add_C]
  simp

private lemma prod_Icc_dvd_of_roots (P : Polynomial ℚ) :
    ∀ k : ℕ, (∀ j ∈ Finset.Icc 1 k, P.eval (-(j : ℚ)) = 0) →
      (∏ j ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (j : ℚ))) ∣ P
  | 0, _ => by simp
  | k + 1, hroots => by
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hroots_k : ∀ j ∈ Finset.Icc 1 k, P.eval (-(j : ℚ)) = 0 := fun j hj ↦
      hroots j (by rw [hIcc]; exact Finset.mem_insert_of_mem hj)
    obtain ⟨R, hR⟩ := prod_Icc_dvd_of_roots P k hroots_k
    let Q := ∏ j ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (j : ℚ))
    have hQ_ne : Q.eval (-((k + 1 : ℕ) : ℚ)) ≠ 0 := by
      dsimp only [Q]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hlt : (j : ℚ) < ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.lt_succ_of_le hjk
      linarith
    have hP0 : P.eval (-((k + 1 : ℕ) : ℚ)) = 0 :=
      hroots (k + 1) (by rw [hIcc]; exact Finset.mem_insert_self _ _)
    have hR0 : R.eval (-((k + 1 : ℕ) : ℚ)) = 0 := by
      rw [hR, Polynomial.eval_mul] at hP0
      exact (mul_eq_zero.mp hP0).resolve_left hQ_ne
    have hdvd : (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) ∣ R := by
      have hsub : Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ) =
          Polynomial.X - Polynomial.C (-((k + 1 : ℕ) : ℚ)) := by
        rw [map_neg, sub_neg_eq_add]
      rw [hsub, Polynomial.dvd_iff_isRoot]
      exact hR0
    obtain ⟨R', hR'⟩ := hdvd
    refine ⟨R', ?_⟩
    rw [hIcc, Finset.prod_insert hmem, hR, hR']
    ring

private lemma poly_eq_of_roots_Icc_n {P : Polynomial ℚ} {n : ℕ}
    (hdeg : P.natDegree ≤ n) (hroots : ∀ j ∈ Finset.Icc 1 n, P.eval (-(j : ℚ)) = 0) :
    P = Polynomial.C (P.coeff n) *
      ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ)) := by
  let Q := ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ))
  obtain ⟨R, hR⟩ := prod_Icc_dvd_of_roots P n hroots
  have hRQ : P = Q * R := hR
  by_cases hR0 : R = 0
  · subst hR0; simp [hR]
  · have hQ_monic : Q.Monic := prod_Icc_monic n
    have hQ_deg : Q.natDegree = n := prod_Icc_natDegree n
    have hRdeg : R.natDegree = 0 := by
      have hmul : P.natDegree = Q.natDegree + R.natDegree := by
        rw [hRQ, Polynomial.natDegree_mul hQ_monic.ne_zero hR0]
      omega
    have hR_eq : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
    have hcoeff : P.coeff n = R.coeff 0 := by
      calc P.coeff n = (Q * Polynomial.C (R.coeff 0)).coeff n := by rw [hRQ, ← hR_eq]
        _ = Q.coeff Q.natDegree * R.coeff 0 := by rw [Polynomial.coeff_mul_C, hQ_deg]
        _ = R.coeff 0 := by rw [hQ_monic.coeff_natDegree, one_mul]
    calc P = Q * R := hRQ
      _ = Q * Polynomial.C (R.coeff 0) := by rw [← hR_eq]
      _ = Polynomial.C (P.coeff n) * Q := by rw [← hcoeff, mul_comm]

private lemma poly_eq_of_roots_Icc_pred {P : Polynomial ℚ} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : P.natDegree ≤ n) (hroots : ∀ j ∈ Finset.Icc 1 (n - 1), P.eval (-(j : ℚ)) = 0) :
    P = (Polynomial.C (P.coeff n) * Polynomial.X +
          Polynomial.C (P.eval 0 / ((n - 1).factorial : ℚ))) *
        ∏ j ∈ Finset.Icc 1 (n - 1), (Polynomial.X + Polynomial.C (j : ℚ)) := by
  let Q := ∏ j ∈ Finset.Icc 1 (n - 1), (Polynomial.X + Polynomial.C (j : ℚ))
  obtain ⟨R, hR⟩ := prod_Icc_dvd_of_roots P (n - 1) hroots
  have hRQ : P = Q * R := hR
  have hQ_monic : Q.Monic := prod_Icc_monic (n - 1)
  have hQ_deg : Q.natDegree = n - 1 := prod_Icc_natDegree (n - 1)
  have hQ_eval0 : Q.eval 0 = ((n - 1).factorial : ℚ) := prod_Icc_eval_zero (n - 1)
  have hfac_ne : ((n - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 1)
  by_cases hR0 : R = 0
  · subst hR0; simp [hR]
  · have hRdeg : R.natDegree ≤ 1 := by
      have hmul : P.natDegree = Q.natDegree + R.natDegree := by
        rw [hRQ, Polynomial.natDegree_mul hQ_monic.ne_zero hR0]
      omega
    have hR_eq : R = Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k + 2)]
    have hcoeff1 : P.coeff n = R.coeff 1 := by
      have hdecomp : P = Polynomial.C (R.coeff 1) * (Q * Polynomial.X) +
          Polynomial.C (R.coeff 0) * Q := by
        calc P = Q * R := hRQ
          _ = Q * (Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0)) := by
              congr 1
          _ = Polynomial.C (R.coeff 1) * (Q * Polynomial.X) + Polynomial.C (R.coeff 0) * Q := by
              ring
      have hns : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      have hQ_zero : Q.coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg]; omega)
      calc P.coeff n
          = R.coeff 1 * (Q * Polynomial.X).coeff n + R.coeff 0 * Q.coeff n := by
              rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        _ = R.coeff 1 * Q.coeff (n - 1) + 0 := by
              rw [hQ_zero, mul_zero]
              conv_lhs => rw [hns, Polynomial.coeff_mul_X]
        _ = R.coeff 1 := by
              rw [add_zero, ← hQ_deg, hQ_monic.coeff_natDegree, mul_one]
    have hcoeff0 : P.eval 0 / ((n - 1).factorial : ℚ) = R.coeff 0 := by
      have hev : P.eval 0 = ((n - 1).factorial : ℚ) * R.coeff 0 := by
        calc P.eval 0 = (Q * R).eval 0 := by rw [hRQ]
          _ = Q.eval 0 *
                (Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0)).eval 0 := by
              rw [Polynomial.eval_mul, ← hR_eq]
          _ = ((n - 1).factorial : ℚ) * R.coeff 0 := by rw [hQ_eval0]; simp
      rw [hev, mul_div_cancel_left₀ _ hfac_ne]
    calc P = Q * R := hRQ
      _ = (Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0)) * Q := by
          rw [mul_comm, ← hR_eq]
      _ = (Polynomial.C (P.coeff n) * Polynomial.X +
            Polynomial.C (P.eval 0 / ((n - 1).factorial : ℚ))) * Q := by
          rw [hcoeff1, hcoeff0]

private lemma prod_Icc_eval_nat (k t : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (j : ℚ))).eval (t : ℚ) /
        (k.factorial : ℚ) =
      (Nat.choose (t + k) k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hmem, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Nat.factorial_succ]
    have hk1_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfac_ne : (k.factorial : ℚ) ≠ 0 := by positivity
    have hmul_div :
        ((t : ℚ) + ((k + 1 : ℕ) : ℚ)) *
            (∏ j ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (j : ℚ))).eval (t : ℚ) /
          (((k + 1) * k.factorial : ℕ) : ℚ) =
        ((t : ℚ) + ((k + 1 : ℕ) : ℚ)) / ((k + 1 : ℕ) : ℚ) *
          ((∏ j ∈ Finset.Icc 1 k, (Polynomial.X + Polynomial.C (j : ℚ))).eval (t : ℚ) /
            (k.factorial : ℚ)) := by
      push_cast; field_simp
    rw [hmul_div, ih]
    have hch : (Nat.choose (t + (k + 1)) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        ((t + (k + 1) : ℕ) : ℚ) * (Nat.choose (t + k) k : ℚ) := by
      have hnat : (t + (k + 1)) * Nat.choose (t + k) k =
          Nat.choose (t + (k + 1)) (k + 1) * (k + 1) := by
        simpa [Nat.add_assoc, Nat.mul_comm] using Nat.add_one_mul_choose_eq (t + k) k
      exact_mod_cast hnat.symm
    have hdiv : ((t : ℚ) + ((k + 1 : ℕ) : ℚ)) / ((k + 1 : ℕ) : ℚ) *
        (Nat.choose (t + k) k : ℚ) =
        (((t + (k + 1) : ℕ) : ℚ) * (Nat.choose (t + k) k : ℚ)) / ((k + 1 : ℕ) : ℚ) := by
      push_cast; ring
    rw [hdiv, ← hch, mul_div_cancel_right₀ _ hk1_ne]

private lemma prod_Icc_eval_neg (n : ℕ) (hn : 1 ≤ n) :
    (∏ j ∈ Finset.Icc 1 (n - 1), (Polynomial.X + Polynomial.C (j : ℚ))).eval (-(n : ℚ)) =
      (-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) := by
  rw [Polynomial.eval_prod]
  have hrew : ∀ j ∈ Finset.Icc 1 (n - 1),
      (Polynomial.X + Polynomial.C (j : ℚ)).eval (-(n : ℚ)) = (-1 : ℚ) * ((n - j : ℕ) : ℚ) := by
    intro j hj
    have hjn : j ≤ n := by have := (Finset.mem_Icc.mp hj).2; omega
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_sub hjn]
    ring
  rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  have hcard : n - 1 + 1 - 1 = n - 1 := by omega
  rw [hcard]
  congr 1
  have hbij : ∏ j ∈ Finset.Icc 1 (n - 1), ((n - j : ℕ) : ℚ) =
      ∏ i ∈ Finset.Icc 1 (n - 1), (i : ℚ) := by
    refine Finset.prod_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_Icc.mp hj₁).2
      have h2 := (Finset.mem_Icc.mp hj₂).2
      omega
    · intro i hi
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
      exact ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  have hfact : ∀ k : ℕ, ∏ i ∈ Finset.Icc 1 k, (i : ℚ) = (k.factorial : ℚ) := fun k ↦ by
    have h0 := prod_Icc_eval_zero k
    rw [Polynomial.eval_prod] at h0
    simpa using h0
  exact hfact (n - 1)

end PolynomialInterpolation

section CohomologyAndEulerChar

private lemma finrank_cohomology_zero_unit {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] [IsIntegral X] :
    Module.finrank K (Cohomology (𝟙_ X.Modules) 0) = 1 := by
  rw [Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K]
  have hbij : Function.Bijective (X ↘ Spec (.of K)).appTop :=
    X.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace K
  have hbase : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K X) := by
    have hcomp : Scheme.Modules.baseRingToGlobalSections K X =
        (X ↘ Spec (.of K)).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom := by
      ext c
      exact Scheme.Modules.baseRingToGlobalSections_apply K X c
    rw [hcomp]
    exact hbij.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv)
  let eLin : K ≃ₗ[K] Γ(𝟙_ X.Modules, ⊤) :=
    { toFun := fun c ↦ (Scheme.Modules.baseRingToGlobalSections K X c : Γ(X, ⊤))
      invFun := Function.surjInv hbase.2
      left_inv := Function.leftInverse_surjInv hbase
      right_inv := Function.rightInverse_surjInv hbase.2
      map_add' := fun a b ↦ map_add (Scheme.Modules.baseRingToGlobalSections K X) a b
      map_smul' := fun a b ↦ by
        change Scheme.Modules.baseRingToGlobalSections K X (a * b) =
          Scheme.Modules.baseRingToGlobalSections K X a *
            Scheme.Modules.baseRingToGlobalSections K X b
        exact map_mul (Scheme.Modules.baseRingToGlobalSections K X) a b }
  rw [← eLin.finrank_eq, Module.finrank_self]

private lemma eulerCharBelow_eq_sum_range {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.Modules) (N : ℕ) :
    Scheme.Modules.eulerCharBelow K X M N =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank K (Cohomology M i) : ℤ) := by
  induction N with
  | zero => simp [Scheme.Modules.eulerCharBelow_zero]
  | succ N ih => rw [Scheme.Modules.eulerCharBelow_succ, ih, Finset.sum_range_succ]

private lemma sheafChi_eq_finrank_zero {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.Modules)
    (hpos : ∀ q : ℕ, 0 < q → Subsingleton (Cohomology M q)) :
    sheafChi K M = (Module.finrank K (Cohomology M 0) : ℤ) := by
  rw [sheafChi_eq_eulerCharBelow K M 1 (fun i hi ↦ hpos i (by omega)),
    eulerCharBelow_eq_sum_range]
  simp

private lemma sheafChi_eq_zero_of_forall_subsingleton {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.Modules)
    (hvan : ∀ q : ℕ, Subsingleton (Cohomology M q)) :
    sheafChi K M = 0 := by
  rw [sheafChi_eq_eulerCharBelow K M 0 (fun i _ ↦ hvan i), Scheme.Modules.eulerCharBelow_zero]

private lemma sheafChi_eq_top_of_subsingleton_ne {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.Modules) (n : ℕ)
    (hne : ∀ q : ℕ, q ≠ n → Subsingleton (Cohomology M q)) :
    sheafChi K M = (-1 : ℤ) ^ n * (Module.finrank K (Cohomology M n) : ℤ) := by
  rw [sheafChi_eq_eulerCharBelow K M (n + 1) (fun i hi ↦ hne i (by omega)),
    eulerCharBelow_eq_sum_range, Finset.sum_eq_single n]
  · intro q _ hqn
    have _ : Subsingleton (Cohomology M q) := hne q hqn
    simp [Module.finrank_zero_of_subsingleton]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

private lemma subsingleton_cohomology_zpow_pos {K : Type u} [Field K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) (m t : ℤ)
    (hge : X.NumericalAnticanonicalGeMul K m (LineBundleClass.mk L))
    (ht : 1 - m ≤ t) (q : ℕ) (hq : 0 < q) :
    Subsingleton (Cohomology (L.zpow t).obj q) := by
  have _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
  let A : InvertibleSheaf X := (L.zpow t).tensorProduct (anticanonicalSheaf K X)
  have hA : A.IsAmple :=
    isAmple_zpow_tensor_anticanonical_of_numericalAnticanonicalGeMul K L hL m t hge ht
  have hvan : Subsingleton (Cohomology ((canonicalSheaf K X).tensorProduct A).obj q) :=
    PaperLib.AlgebraicGeometry.kodaira_vanishing_char_zero_tensorProduct n A hA q hq
  have hmk : LineBundleClass.mk ((canonicalSheaf K X).tensorProduct A) =
      LineBundleClass.mk (L.zpow t) := by
    dsimp only [A]
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      anticanonicalSheaf_def, ← LineBundleClass.inv_mk, mul_left_comm, mul_inv_cancel, mul_one]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e.symm q).toEquiv.subsingleton

private lemma subsingleton_cohomology_zpow_neg (K : Type u) [Field K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) {t : ℤ} (ht : t < 0) {q : ℕ} (hq : q < n) :
    Subsingleton (Cohomology (L.zpow t).obj q) := by
  let r : ℕ := (-t).toNat
  have hr_pos : 0 < r := by omega
  have hr_cast : (r : ℤ) = -t := Int.toNat_of_nonneg (by omega)
  have hA : (L.npow r).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, InvertibleSheaf.mk_npow]
    exact (LineBundleClass.isAmple_pow_iff hr_pos).mpr (InvertibleSheaf.isAmple_iff.mp hL)
  have hvan : Subsingleton (Cohomology (L.npow r).dual.obj q) :=
    PaperLib.AlgebraicGeometry.subsingleton_cohomology_dual_ample_char_zero (K := K) n (L.npow r)
      hA q hq
  have hmk : LineBundleClass.mk (L.npow r).dual = LineBundleClass.mk (L.zpow t) := by
    rw [← LineBundleClass.inv_mk, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_zpow,
      ← zpow_natCast, ← zpow_neg, hr_cast, neg_neg]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e.symm q).toEquiv.subsingleton

private lemma hilbertPoly_eval_zpow (K : Type u) [Field K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) (t : ℤ) :
    (hilbertPoly K n (𝟙_ X.Modules) L).eval (t : ℚ) =
      (sheafChi K (L.zpow t).obj : ℚ) := by
  have _ : IsIntegral X :=
    (inferInstance : X.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have _ : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
  have hdim : topologicalKrullDim X = (n : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ↘ Spec (.of K))
  have hsupp : supportDim (𝟙_ X.Modules) ≤ (n : WithBot ℕ∞) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le).trans hdim.le
  rw [hilbertPoly_eval_int K L hL n (𝟙_ X.Modules) hsupp L t,
    sheafChi_congr K (λ_ (L.zpow t).obj)]

private lemma hilbertPoly_eval_zero {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) (m : ℤ) (hm : 1 ≤ m)
    (hge : X.NumericalAnticanonicalGeMul K m (LineBundleClass.mk L)) :
    (hilbertPoly K n (𝟙_ X.Modules) L).eval 0 = 1 := by
  have _ : IsIntegral X :=
    (inferInstance : X.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have hev := hilbertPoly_eval_zpow K n L hL 0
  rw [Int.cast_zero] at hev
  rw [hev, sheafChi_eq_finrank_zero (L.zpow 0).obj
    (fun q hq ↦ subsingleton_cohomology_zpow_pos n L hL m 0 hge (by omega) q hq)]
  have hmk : LineBundleClass.mk (L.zpow 0) = 1 := by
    rw [InvertibleSheaf.mk_zpow, zpow_zero]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp hmk
  rw [Scheme.Modules.finrank_cohomology_congr K e 0, finrank_cohomology_zero_unit]
  norm_num

private lemma hilbertPoly_eval_nat_eq_finrank {K : Type u} [Field K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) (m : ℤ) (hm : 1 ≤ m)
    (hge : X.NumericalAnticanonicalGeMul K m (LineBundleClass.mk L)) (t : ℕ) :
    (hilbertPoly K n (𝟙_ X.Modules) L).eval (t : ℚ) =
      (Module.finrank K Γ((L.npow t).obj, ⊤) : ℚ) := by
  have hev := hilbertPoly_eval_zpow K n L hL (t : ℤ)
  rw [Int.cast_natCast] at hev
  rw [hev, sheafChi_eq_finrank_zero (L.zpow (t : ℤ)).obj
    (fun q hq ↦ subsingleton_cohomology_zpow_pos n L hL m (t : ℤ) hge (by omega) q hq)]
  have hmk : LineBundleClass.mk (L.zpow (t : ℤ)) = LineBundleClass.mk (L.npow t) := by
    rw [InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_npow, zpow_natCast]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  rw [Scheme.Modules.finrank_cohomology_congr K e 0,
    Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K]
  norm_cast

end CohomologyAndEulerChar

section MainHilbertFormulas

/-- **Projective-space Hilbert values**: on a smooth projective variety $X$ of dimension $n \ge 1$
over an algebraically closed field $K$ of characteristic zero with ample $L$ satisfying
$-K_X \ge (n + 1) L$, the self-intersection degree is $L^n = 1$ and
$\dim_K H^0(X, L^{\otimes t}) = \binom{t + n}{n}$ for all $t \in \mathbb{N}$. -/
theorem hilbert_values_of_numericalAnticanonicalGeMul_succ
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (hge : X.NumericalAnticanonicalGeMul K ((n : ℤ) + 1) (LineBundleClass.mk L)) :
    snapperDiff K (List.replicate n L) (𝟙_ X.Modules) = 1 ∧
      ∀ t : ℕ, Module.finrank K Γ((L.npow t).obj, ⊤) = Nat.choose (t + n) n := by
  let P := hilbertPoly K n (𝟙_ X.Modules) L
  have hdeg : P.natDegree ≤ n := hilbertPoly_natDegree_le K n (𝟙_ X.Modules) L
  have htop : P.coeff n =
      ((snapperDiff K (List.replicate n L) (𝟙_ X.Modules) : ℤ) : ℚ) / (n.factorial : ℚ) :=
    hilbertPoly_coeff_top K n (𝟙_ X.Modules) L
  have hP0 : P.eval 0 = 1 := hilbertPoly_eval_zero n L hL ((n : ℤ) + 1) (by omega) hge
  have hroots : ∀ j ∈ Finset.Icc 1 n, P.eval (-(j : ℚ)) = 0 := by
    intro j hj
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hev := hilbertPoly_eval_zpow K n L hL (-(j : ℤ))
    rw [Int.cast_neg, Int.cast_natCast] at hev
    change P.eval (-(j : ℚ)) = 0
    rw [hev, sheafChi_eq_zero_of_forall_subsingleton]
    · simp
    · intro q
      by_cases hq : q = 0
      · subst hq
        exact subsingleton_cohomology_zpow_neg K n L hL (by omega : -(j : ℤ) < 0) (by omega)
      · exact subsingleton_cohomology_zpow_pos n L hL ((n : ℤ) + 1) (-(j : ℤ)) hge
          (by omega) q (by omega)
  have hP_eq := poly_eq_of_roots_Icc_n hdeg hroots
  have hdeg_one : snapperDiff K (List.replicate n L) (𝟙_ X.Modules) = 1 := by
    have hev0 := congrArg (Polynomial.eval 0) hP_eq
    rw [hP0, Polynomial.eval_mul, Polynomial.eval_C, htop, prod_Icc_eval_zero] at hev0
    have hfac_ne : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hfac_ne] at hev0
    exact_mod_cast hev0.symm
  refine ⟨hdeg_one, fun t ↦ ?_⟩
  have hevt := congrArg (Polynomial.eval (t : ℚ)) hP_eq
  rw [hilbertPoly_eval_nat_eq_finrank n L hL ((n : ℤ) + 1) (by omega) hge t,
    Polynomial.eval_mul, Polynomial.eval_C, htop, hdeg_one, Int.cast_one, one_div,
    inv_mul_eq_div, prod_Icc_eval_nat] at hevt
  exact_mod_cast hevt

/-- **Hyperquadric-branch Hilbert values**: on a smooth projective variety $X$ of dimension
$n \ge 1$ over an algebraically closed field $K$ of characteristic zero with ample $L$ satisfying
$-K_X \equiv n L$, the self-intersection degree $d = L^n$ satisfies $d \in \{1, 2\}$, with
- if $d = 1$: $\dim_K H^0(X, L^{\otimes t}) = \binom{t + n}{n}$ for all $t \in \mathbb{N}$;
- if $d = 2$: $\dim_K H^0(X, L^{\otimes t}) = \binom{t + n}{n} + \binom{t + n - 1}{n}$ for all
  $t \in \mathbb{N}$. -/
theorem hilbert_values_of_numericalAnticanonicalEqMul
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (heq : X.NumericalAnticanonicalEqMul K (n : ℤ) (LineBundleClass.mk L)) :
    let d := snapperDiff K (List.replicate n L) (𝟙_ X.Modules)
    (d = 1 ∨ d = 2) ∧
      (d = 1 → ∀ t : ℕ, Module.finrank K Γ((L.npow t).obj, ⊤) = Nat.choose (t + n) n) ∧
      (d = 2 → ∀ t : ℕ,
        Module.finrank K Γ((L.npow t).obj, ⊤) =
          Nat.choose (t + n) n + Nat.choose (t + n - 1) n) := by
  have _ : IsIntegral X :=
    (inferInstance : X.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let d := snapperDiff K (List.replicate n L) (𝟙_ X.Modules)
  let P := hilbertPoly K n (𝟙_ X.Modules) L
  have hdeg : P.natDegree ≤ n := hilbertPoly_natDegree_le K n (𝟙_ X.Modules) L
  have htop : P.coeff n = (d : ℚ) / (n.factorial : ℚ) :=
    hilbertPoly_coeff_top K n (𝟙_ X.Modules) L
  have hP0 : P.eval 0 = 1 := hilbertPoly_eval_zero n L hL (n : ℤ) (by omega) heq.ge
  have hroots : ∀ j ∈ Finset.Icc 1 (n - 1), P.eval (-(j : ℚ)) = 0 := by
    intro j hj
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hev := hilbertPoly_eval_zpow K n L hL (-(j : ℤ))
    rw [Int.cast_neg, Int.cast_natCast] at hev
    change P.eval (-(j : ℚ)) = 0
    rw [hev, sheafChi_eq_zero_of_forall_subsingleton]
    · simp
    · intro q
      by_cases hq : q = 0
      · subst hq
        exact subsingleton_cohomology_zpow_neg K n L hL (by omega : -(j : ℤ) < 0) (by omega)
      · exact subsingleton_cohomology_zpow_pos n L hL (n : ℤ) (-(j : ℤ)) heq.ge
          (by omega) q (by omega)
  have hP_eq := poly_eq_of_roots_Icc_pred hn hdeg hroots
  rw [htop, hP0] at hP_eq
  -- Compute `(-1)^n * P(-n) = d - 1` algebraically and `= h⁰(L^n ⊗ ω_X) ≤ 1` cohomologically.
  have hfac_n : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    have hnat : n.factorial = n * (n - 1).factorial :=
      (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    exact_mod_cast hnat
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := by positivity
  have hfac1_ne : ((n - 1).factorial : ℚ) ≠ 0 := by positivity
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hP_neg_n_alg : (-1 : ℚ) ^ n * P.eval (-(n : ℚ)) = (d : ℚ) - 1 := by
    have hev := congrArg (Polynomial.eval (-(n : ℚ))) hP_eq
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_C, prod_Icc_eval_neg n hn] at hev
    rw [hev]
    have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 1) = -1 := by
      have h1 : (-1 : ℚ) ^ n = (-1 : ℚ) * (-1 : ℚ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      rw [h1, mul_assoc, ← pow_two, ← pow_mul, mul_comm (n - 1) 2, pow_mul]
      norm_num
    calc (-1 : ℚ) ^ n *
          (((d : ℚ) / (n.factorial : ℚ) * -(n : ℚ) + 1 / ((n - 1).factorial : ℚ)) *
            ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ)))
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 1)) *
            (((d : ℚ) / ((n : ℚ) * ((n - 1).factorial : ℚ)) * -(n : ℚ) +
              1 / ((n - 1).factorial : ℚ)) * ((n - 1).factorial : ℚ)) := by
          rw [hfac_n]; ring
      _ = (-1) * (-(d : ℚ) + 1) := by
          rw [hsign]
          congr 1
          field_simp
      _ = (d : ℚ) - 1 := by ring
  have hdim_succ : topologicalKrullDim X = (((n - 1) + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Nat.sub_add_cancel hn]
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ↘ Spec (.of K))
  have hd_pos : 0 < d := by
    have hpos := snapperDiff_replicate_pos_of_isAmple K hdim_succ L hL
    rwa [Nat.sub_add_cancel hn] at hpos
  have hd_le_two : d ≤ 2 := by
    have hP_neg_n_coh : (-1 : ℚ) ^ n * P.eval (-(n : ℚ)) =
        (Module.finrank K (Cohomology ((L.zpow (n : ℤ)).tensorProduct (canonicalSheaf K X)).obj 0)
          : ℚ) := by
      have hev := hilbertPoly_eval_zpow K n L hL (-(n : ℤ))
      rw [Int.cast_neg, Int.cast_natCast] at hev
      change (-1 : ℚ) ^ n * P.eval (-(n : ℚ)) = _
      rw [hev, sheafChi_eq_top_of_subsingleton_ne (L.zpow (-(n : ℤ))).obj n]
      · have hserre := finrank_cohomology_serre_duality_tensorProduct K n (L.zpow (-(n : ℤ))) n
          le_rfl
        rw [Nat.sub_self] at hserre
        have hmk :
            LineBundleClass.mk ((L.zpow (-(n : ℤ))).dual.tensorProduct (canonicalSheaf K X)) =
              LineBundleClass.mk ((L.zpow (n : ℤ)).tensorProduct (canonicalSheaf K X)) := by
          rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
            ← LineBundleClass.inv_mk, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
            zpow_neg, inv_inv]
        obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
        rw [Scheme.Modules.finrank_cohomology_congr K e 0] at hserre
        rw [hserre]
        push_cast
        rw [← mul_assoc, ← mul_pow]
        norm_num
      · intro q hqn
        rcases lt_or_gt_of_ne hqn with hlt | hgt
        · exact subsingleton_cohomology_zpow_neg K n L hL (by omega : -(n : ℤ) < 0) hlt
        · have _ : (L.zpow (-(n : ℤ))).obj.IsQuasicoherent :=
            let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf)
                (L.zpow (-(n : ℤ))).obj := (L.zpow (-(n : ℤ))).property
            let F : _root_.SheafOfModules X.ringCatSheaf := (L.zpow (-(n : ℤ))).obj
            inferInstanceAs F.IsQuasicoherent
          have _ : (L.zpow (-(n : ℤ))).obj.IsFiniteType :=
            let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf)
                (L.zpow (-(n : ℤ))).obj := (L.zpow (-(n : ℤ))).property
            let F : _root_.SheafOfModules X.ringCatSheaf := (L.zpow (-(n : ℤ))).obj
            inferInstanceAs F.IsFiniteType
          have _ : (L.zpow (-(n : ℤ))).obj.IsCoherent :=
            (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
              ⟨inferInstance, inferInstance⟩
          exact subsingleton_cohomology_of_gt K n (L.zpow (-(n : ℤ))).obj q hgt
    have hsnap0 := snapperDiff_zpow_tensor_canonical_eq_zero_of_numericalAnticanonicalEqMul K
      hdim_succ L hL (n : ℤ) heq
    have hle1 : Module.finrank K
        (Cohomology ((L.zpow (n : ℤ)).tensorProduct (canonicalSheaf K X)).obj 0) ≤ 1 :=
      finrank_cohomology_zero_le_one_of_snapperDiff_eq_zero K hdim_succ L hL
        ((L.zpow (n : ℤ)).tensorProduct (canonicalSheaf K X)) hsnap0
    have hq : (d : ℚ) - 1 ≤ 1 := by
      rw [← hP_neg_n_alg, hP_neg_n_coh]
      exact_mod_cast hle1
    have hd_q : (d : ℚ) ≤ 2 := by linarith
    exact_mod_cast hd_q
  have hd_cases : d = 1 ∨ d = 2 := by omega
  -- Helper: evaluate `P(t)` for general `d` and `t : ℕ`.
  have hP_eval_nat : ∀ t : ℕ,
      (Module.finrank K Γ((L.npow t).obj, ⊤) : ℚ) =
        ((d : ℚ) * (t : ℚ) + (n : ℚ)) / (n : ℚ) * (Nat.choose (t + (n - 1)) (n - 1) : ℚ) := by
    intro t
    have hevt := congrArg (Polynomial.eval (t : ℚ)) hP_eq
    rw [hilbertPoly_eval_nat_eq_finrank n L hL (n : ℤ) (by omega) heq.ge t,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_C] at hevt
    rw [hevt, ← prod_Icc_eval_nat (n - 1) t, hfac_n]
    field_simp
  refine ⟨hd_cases, fun hd1 t ↦ ?_, fun hd2 t ↦ ?_⟩
  · change d = 1 at hd1
    have ht := hP_eval_nat t
    rw [hd1, Int.cast_one, one_mul] at ht
    have hch : ((t : ℚ) + (n : ℚ)) / (n : ℚ) * (Nat.choose (t + (n - 1)) (n - 1) : ℚ) =
        (Nat.choose (t + n) n : ℚ) := by
      have hnat : (t + n) * Nat.choose (t + (n - 1)) (n - 1) = Nat.choose (t + n) n * n := by
        have h := Nat.add_one_mul_choose_eq (t + (n - 1)) (n - 1)
        have h1 : t + (n - 1) + 1 = t + n := by omega
        have h2 : n - 1 + 1 = n := by omega
        rw [h1, h2] at h
        linarith
      have hq : ((t : ℚ) + (n : ℚ)) * (Nat.choose (t + (n - 1)) (n - 1) : ℚ) =
          (Nat.choose (t + n) n : ℚ) * (n : ℚ) := by exact_mod_cast hnat
      rw [div_mul_eq_mul_div, hq, mul_div_cancel_right₀ _ hn_ne]
    rw [hch] at ht
    exact_mod_cast ht
  · change d = 2 at hd2
    have ht := hP_eval_nat t
    rw [hd2, Int.cast_ofNat] at ht
    have hsplit : (2 * (t : ℚ) + (n : ℚ)) / (n : ℚ) =
        ((t : ℚ) + (n : ℚ)) / (n : ℚ) + (t : ℚ) / (n : ℚ) := by ring
    rw [hsplit, add_mul] at ht
    have hterm1 : ((t : ℚ) + (n : ℚ)) / (n : ℚ) * (Nat.choose (t + (n - 1)) (n - 1) : ℚ) =
        (Nat.choose (t + n) n : ℚ) := by
      have hnat : (t + n) * Nat.choose (t + (n - 1)) (n - 1) = Nat.choose (t + n) n * n := by
        have h := Nat.add_one_mul_choose_eq (t + (n - 1)) (n - 1)
        have h1 : t + (n - 1) + 1 = t + n := by omega
        have h2 : n - 1 + 1 = n := by omega
        rw [h1, h2] at h
        linarith
      have hq : ((t : ℚ) + (n : ℚ)) * (Nat.choose (t + (n - 1)) (n - 1) : ℚ) =
          (Nat.choose (t + n) n : ℚ) * (n : ℚ) := by exact_mod_cast hnat
      rw [div_mul_eq_mul_div, hq, mul_div_cancel_right₀ _ hn_ne]
    have hterm2 : (t : ℚ) / (n : ℚ) * (Nat.choose (t + (n - 1)) (n - 1) : ℚ) =
        (Nat.choose (t + n - 1) n : ℚ) := by
      rcases t with _ | t
      · have hzero : Nat.choose (n - 1) n = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hzero]
      · have hnat : (t + 1) * Nat.choose (t + 1 + (n - 1)) (n - 1) =
            Nat.choose (t + 1 + n - 1) n * n := by
          have h1 : t + 1 + n - 1 = t + n := by omega
          have h2 : t + 1 + (n - 1) = t + n := by omega
          have h3 : n - 1 + 1 = n := by omega
          have h4 : t + n - (n - 1) = t + 1 := by omega
          rw [h1, h2]
          have hr := Nat.choose_succ_right_eq (t + n) (n - 1)
          rw [h3, h4] at hr
          linarith
        have hq : ((t + 1 : ℕ) : ℚ) * (Nat.choose (t + 1 + (n - 1)) (n - 1) : ℚ) =
            (Nat.choose (t + 1 + n - 1) n : ℚ) * (n : ℚ) := by exact_mod_cast hnat
        rw [div_mul_eq_mul_div, hq, mul_div_cancel_right₀ _ hn_ne]
    rw [hterm1, hterm2] at ht
    exact_mod_cast ht

end MainHilbertFormulas

end

end AlgebraicGeometry
