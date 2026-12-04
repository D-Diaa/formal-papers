/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
public import TauCeti.RingTheory.Norm.Units

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.GaloisCohomology.Cyclic
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.FieldTheory.GaloisCohomology.Inflation
import TauCeti.GroupTheory.Solvable
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow
import TauCeti.RingTheory.MvPolynomial.CommonZero

/-!
# Tsen's $C_1$ Theorem, Tsen–Lang Finite Closure, Norm Surjectivity, and Brauer Vanishing

Following C. C. Tsen (*J. Chinese Math. Soc.* **1** (1936), 81–92), S. Lang (*Ann. of Math.* **55**
(1952), 373–390), J.-P. Serre (*Galois Cohomology*, Ch. II, §3.3), and SGA 4 Exposé X §2, this
module proves unconditionally (ZERO uninstantiated hypotheses, ZERO `sorry`, ZERO `axiom`, ZERO
`import all`):

1. **$C_1$ (Quasi-Algebraically Closed) Fields & Tsen's Theorem for $K(t)$**
   (`IsC1Field`, `isC1Field_of_isAlgClosed`, `isC1Field_ratFunc`):
   using Krull's height theorem and the Nullstellensatz
   (`MvPolynomial.exists_ne_zero_forall_aeval_eq_zero` in
   `TauCeti.RingTheory.MvPolynomial.CommonZero`), proves that for every algebraically closed
   field `K`, the rational function field `RatFunc K` satisfies `IsC1Field (RatFunc K)`.
2. **Tsen–Lang Finite-Extension Closure & Universal Norm Surjectivity**
   (`isC1Field_of_finite`, `algebra_norm_surjective_of_isC1Field`,
   `normGroup_eq_top_of_isC1Field`):
   constructs the homogeneous norm polynomial `normPoly` over any finite basis
   `b : Basis (Fin m) F M` via `Matrix.det` and `Algebra.norm_eq_matrix_det`, proving that every
   finite extension of a $C_1$ field is $C_1$ (in arbitrary characteristic, without separability
   hypotheses) and that the field norm `Algebra.norm F : L → F` is surjective for every finite
   extension `L / F`.
3. **Tsen's Cohomological Brauer & Kummer $H^2$ Vanishing Theorem**
   (`subsingleton_groupCohomology_two_units_of_isC1Field`, `subsingleton_Br_of_isC1Field`,
   `subsingleton_Br_ratFunc`, `subsingleton_h2_kummer_of_isC1Field`,
   `subsingleton_h2_kummer_ratFunc`):
   combines cyclic norm-quotient cohomology (`TauCeti.cyclicClass_surjective`,
   `TauCeti.cyclicClass_eq_zero_iff`), solvable inflation–restriction descent
   (`TauCeti.mem_range_map_unitsInflationHom_two_iff`), Sylow $p$-subgroup reduction
   (`TauCeti.groupCohomology.isZero_of_isZero_sylow`), finite-layer Brauer inflation
   (`TauCeti.ClassFieldTheory.exists_relBrInfl_eq`), and the Kummer Brauer-torsion injection
   (`TauCeti.h2KummerToUnits_injective`) to prove `Br F = 0` and `H²(G_F, μ_n) = 0` (`n ∈ Fˣ`) for
   every $C_1$ field `F`, and in particular for `RatFunc K` over any algebraically closed field `K`.
4. **Concrete Ground Witness (`K = ℂ`, `n = 5`)** (`ground_tsenFunctionField`):
   certifies `IsC1Field (RatFunc ℂ)`, `Subsingleton (Br (RatFunc ℂ))`, and
   `Subsingleton (H²(G_{ℂ(t)}, μ_5))`.
-/

public noncomputable section

open CategoryTheory Matrix MvPolynomial Polynomial TauCeti TauCeti.ClassFieldTheory
open TauCeti.ContCohomology
open scoped BigOperators nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.TsenFunctionField

/-! ### 1. $C_1$ (Quasi-Algebraically Closed) Fields and Tsen's Theorem for $K(t)$ -/

section C1DefinitionAndTsen

/-- **Tsen–Lang $C_1$ (Quasi-Algebraically Closed) Field Predicate** (`\label{def:sct-tff-c1}`):
every homogeneous polynomial of positive degree `d` in `n > d` variables over `F` admits a
nontrivial zero in `F^n`. -/
@[expose] def IsC1Field (F : Type*) [Field F] : Prop :=
  ∀ (n d : ℕ) (P : MvPolynomial (Fin n) F),
    P.IsHomogeneous d → 0 < d → d < n →
    ∃ v : Fin n → F, v ≠ 0 ∧ MvPolynomial.eval v P = 0

/-- Every algebraically closed field is $C_1$ (`\label{thm:sct-tff-tsen}`). -/
theorem isC1Field_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] : IsC1Field K := by
  classical
  intro n d P hP hd hdn
  have hconst : MvPolynomial.constantCoeff P = 0 := by
    rw [MvPolynomial.constantCoeff_eq]
    exact hP.coeff_eq_zero (by simp; omega)
  have hcard : ({P} : Finset (MvPolynomial (Fin n) K)).card < Nat.card (Fin n) := by
    rw [Finset.card_singleton, Nat.card_fin]
    omega
  obtain ⟨v, hv, hzero⟩ := MvPolynomial.exists_ne_zero_forall_aeval_eq_zero (K := K) hcard
    (fun q hq ↦ by
      rw [Finset.mem_singleton.mp hq]
      exact hconst)
  exact ⟨v, hv, by simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hzero P (by simp)⟩

/-- Helper: `IsC1Field` passes along any field isomorphism `e : F₁ ≃+* F₂`
(`\label{thm:sct-tff-tsen}`). -/
theorem isC1Field_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (hF₁ : IsC1Field F₁) : IsC1Field F₂ := by
  intro n d P hP hd hdn
  let Q : MvPolynomial (Fin n) F₁ := MvPolynomial.map e.symm.toRingHom P
  have hQ : Q.IsHomogeneous d := hP.map e.symm.toRingHom
  obtain ⟨u, hu, huQ⟩ := hF₁ n d Q hQ hd hdn
  refine ⟨fun i ↦ e (u i), ?_, ?_⟩
  · intro h0
    apply hu
    funext i
    have hi : e (u i) = 0 := congrFun h0 i
    exact e.injective (hi.trans (map_zero e).symm)
  · have hev : MvPolynomial.eval (fun i ↦ e (u i)) P = e (MvPolynomial.eval u Q) := by
      have hcomp : P = MvPolynomial.map e.toRingHom Q := by
        dsimp only [Q]
        rw [MvPolynomial.map_map]
        have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id F₂ :=
          RingHom.ext fun x ↦ e.apply_symm_apply x
        rw [hid, MvPolynomial.map_id]
      conv_lhs => rw [hcomp]
      rw [MvPolynomial.eval_map]
      exact (MvPolynomial.hom_eval₂ Q (RingHom.id F₁) e.toRingHom u).symm
    rw [hev, huQ, map_zero]

private theorem coeff_eval₂_poly_zero {K : Type*} [Field K] {n d D : ℕ}
    (Q : MvPolynomial (Fin n) (Polynomial K)) (hQ : Q.IsHomogeneous d) (hd : 0 < d)
    (f : Fin n → Polynomial (MvPolynomial (Fin n × Fin (D + 1)) K))
    (hf0 : ∀ i, Polynomial.map (MvPolynomial.eval (0 : Fin n × Fin (D + 1) → K)) (f i) = 0)
    (k : ℕ) :
    MvPolynomial.constantCoeff
      ((MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) f Q).coeff k) = 0 := by
  let ev0 : MvPolynomial (Fin n × Fin (D + 1)) K →+* K :=
    MvPolynomial.eval (0 : Fin n × Fin (D + 1) → K)
  have hconst : ∀ p : MvPolynomial (Fin n × Fin (D + 1)) K,
      MvPolynomial.constantCoeff p = ev0 p := fun p ↦ by
    dsimp only [ev0]
    rw [MvPolynomial.eval_zero]
  rw [hconst, ← Polynomial.coeff_map]
  have hmap : Polynomial.map ev0
        (MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) f Q) =
      MvPolynomial.eval (0 : Fin n → Polynomial K) Q := by
    have h1 := MvPolynomial.hom_eval₂ Q (Polynomial.mapRingHom MvPolynomial.C)
      (Polynomial.mapRingHom ev0) f
    change Polynomial.mapRingHom ev0
      (MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) f Q) = _
    rw [h1]
    have hcoeff : (Polynomial.mapRingHom ev0).comp (Polynomial.mapRingHom MvPolynomial.C) =
        RingHom.id (Polynomial K) := by
      ext c
      · simp [ev0]
      · simp
    have hfzero : (fun i ↦ Polynomial.mapRingHom ev0 (f i)) = (0 : Fin n → Polynomial K) := by
      funext i
      exact hf0 i
    rw [hcoeff, hfzero]
    rfl
  rw [hmap, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
    hQ.coeff_eq_zero (by simp; omega), Polynomial.coeff_zero]

private theorem natDegree_eval₂_poly_le {K : Type*} [Field K] {n d D M : ℕ}
    (Q : MvPolynomial (Fin n) (Polynomial K)) (hQ : Q.IsHomogeneous d)
    (hM : ∀ α ∈ Q.support, (Q.coeff α).natDegree ≤ M)
    (f : Fin n → Polynomial (MvPolynomial (Fin n × Fin (D + 1)) K))
    (hf : ∀ i, (f i).natDegree ≤ D) :
    (MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) f Q).natDegree ≤ d * D + M := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
  have hαdeg : ∑ i ∈ α.support, α i = d := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using
      hQ (MvPolynomial.mem_support_iff.mp hα)
  have h1 : (Polynomial.mapRingHom (MvPolynomial.C (σ := Fin n × Fin (D + 1)) (R := K))
      (Q.coeff α)).natDegree ≤ M :=
    Polynomial.natDegree_map_le.trans (hM α hα)
  have h2 : (∏ i ∈ α.support, (f i) ^ (α i)).natDegree ≤ d * D := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ α.support, ((f i) ^ (α i)).natDegree
        ≤ ∑ i ∈ α.support, α i * (f i).natDegree :=
          Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
      _ ≤ ∑ i ∈ α.support, α i * D :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hf i)
      _ = (∑ i ∈ α.support, α i) * D := (Finset.sum_mul _ _ _).symm
      _ = d * D := by rw [hαdeg]
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- **Tsen's Theorem for Rational Function Fields $K(t)$** (`\label{thm:sct-tff-tsen}`):
for every algebraically closed field `K`, the rational function field `RatFunc K` is $C_1$. -/
theorem isC1Field_ratFunc (K : Type*) [Field K] [IsAlgClosed K] : IsC1Field (RatFunc K) := by
  classical
  intro n d P hP hd hdn
  -- Step 1: Clear denominators of all coefficients of `P` to obtain a homogeneous `Q` over `K[t]`.
  let ιK : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective (Polynomial K) (RatFunc K)
  obtain ⟨denom, hdenom⟩ := IsLocalization.exist_integer_multiples (Polynomial K)⁰
    (P.support.image P.coeff : Finset (RatFunc K)) id
  let coeffQ : (Fin n →₀ ℕ) → Polynomial K := fun α ↦
    if hα : α ∈ P.support then
      (hdenom (P.coeff α) (Finset.mem_image_of_mem _ hα)).choose
    else 0
  have hcoeffQ : ∀ α, ιK (coeffQ α) = ιK denom.1 * P.coeff α := fun α ↦ by
    by_cases hα : α ∈ P.support
    · simp only [coeffQ, dite_eq_left hα]
      have hspec := (hdenom (P.coeff α) (Finset.mem_image_of_mem _ hα)).choose_spec
      simpa only [id_eq, Algebra.smul_def] using hspec
    · simp only [coeffQ, dite_eq_right hα, map_zero]
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]
  let Q : MvPolynomial (Fin n) (Polynomial K) :=
    ∑ α ∈ P.support, MvPolynomial.monomial α (coeffQ α)
  have hQ_coeff : ∀ α, Q.coeff α = coeffQ α := fun α ↦ by
    dsimp only [Q]
    rw [MvPolynomial.coeff_sum]
    by_cases hα : α ∈ P.support
    · rw [Finset.sum_eq_single α]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro β _ hβα
        rw [MvPolynomial.coeff_monomial, ite_eq_right hβα]
      · intro hnot
        exact absurd hα hnot
    · rw [Finset.sum_eq_zero]
      · simp only [coeffQ, dite_eq_right hα]
      · intro β hβ
        have hne : β ≠ α := fun h ↦ hα (h ▸ hβ)
        rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
  have hQ_map : MvPolynomial.map ιK Q = MvPolynomial.C (ιK denom.1) * P := by
    ext α
    rw [MvPolynomial.coeff_map, hQ_coeff, hcoeffQ, MvPolynomial.coeff_C_mul]
  have hQ_hom : Q.IsHomogeneous d := by
    refine MvPolynomial.IsHomogeneous.of_map hιK_inj ?_
    rw [hQ_map]
    exact hP.C_mul (ιK denom.1)
  -- Step 2: Set degree bound `M` on coefficients of `Q` and ansatz degree `D = M + 1`.
  let M : ℕ := Q.support.sup fun α ↦ (Q.coeff α).natDegree
  have hM : ∀ α ∈ Q.support, (Q.coeff α).natDegree ≤ M := fun α hα ↦
    Finset.le_sup (f := fun β ↦ (Q.coeff β).natDegree) hα
  let D : ℕ := M + 1
  -- Step 3: Form the universal degree-`D` polynomial ansatz `f_i(t) = ∑_{j ≤ D} Y_{i,j} t^j`.
  let σ := Fin n × Fin (D + 1)
  let f : Fin n → Polynomial (MvPolynomial σ K) := fun i ↦
    ∑ j : Fin (D + 1), Polynomial.C (MvPolynomial.X (i, j)) * Polynomial.X ^ j.val
  have hf_deg : ∀ i, (f i).natDegree ≤ D := fun i ↦ by
    dsimp only [f]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    omega
  have hf0 : ∀ i, Polynomial.map (MvPolynomial.eval (0 : σ → K)) (f i) = 0 := fun i ↦ by
    dsimp only [f]
    rw [Polynomial.map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  let R : Polynomial (MvPolynomial σ K) :=
    MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) f Q
  have hR_deg : R.natDegree ≤ d * D + M := natDegree_eval₂_poly_le Q hQ_hom hM f hf_deg
  -- Step 4: Apply Krull's height theorem + Nullstellensatz (`exists_ne_zero_forall_aeval_eq_zero`).
  let s : Finset (MvPolynomial σ K) := (Finset.range (d * D + M + 1)).image R.coeff
  have hs_card : s.card < Nat.card σ := by
    have hle : s.card ≤ d * D + M + 1 := (Finset.card_image_le).trans (by simp)
    have hcardσ : Nat.card σ = n * (D + 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcardσ]
    have hdn1 : d + 1 ≤ n := hdn
    have hmul : (d + 1) * (M + 1) ≤ n * (M + 1) := Nat.mul_le_mul_right _ hdn1
    have hnpos : 0 < n := by omega
    dsimp only [D] at hle ⊢
    nlinarith
  have hs0 : ∀ p ∈ s, MvPolynomial.constantCoeff p = 0 := by
    intro p hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    exact coeff_eval₂_poly_zero Q hQ_hom hd f hf0 k
  obtain ⟨x, hx0, hxs⟩ := MvPolynomial.exists_ne_zero_forall_aeval_eq_zero (K := K) hs_card hs0
  -- Step 5: Build the nonzero polynomial vector `g : Fin n → K[t]` killing `Q`, hence `P`.
  let g : Fin n → Polynomial K := fun i ↦
    ∑ j : Fin (D + 1), Polynomial.C (x (i, j)) * Polynomial.X ^ j.val
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hx0
    funext ⟨i, j⟩
    have hi0 : g i = 0 := congrFun hg0 i
    have hcj : (g i).coeff j.val = x (i, j) := by
      dsimp only [g]
      change (Polynomial.lcoeff K j.val)
        (∑ j' : Fin (D + 1), Polynomial.C (x (i, j')) * Polynomial.X ^ j'.val) = x (i, j)
      rw [map_sum]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        change (Polynomial.C (x (i, j')) * Polynomial.X ^ j'.val).coeff j.val = 0
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        exact fun h ↦ hj' (Fin.ext h.symm)
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    rw [hi0, Polynomial.coeff_zero] at hcj
    exact hcj.symm
  have hQ_g : MvPolynomial.eval g Q = 0 := by
    have hmap : Polynomial.map (MvPolynomial.eval x) R = MvPolynomial.eval g Q := by
      dsimp only [R]
      have h1 := MvPolynomial.hom_eval₂ Q (Polynomial.mapRingHom MvPolynomial.C)
        (Polynomial.mapRingHom (MvPolynomial.eval x)) f
      change Polynomial.mapRingHom (MvPolynomial.eval x)
        (MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) f Q) = _
      rw [h1]
      have hcoeff : (Polynomial.mapRingHom (MvPolynomial.eval x)).comp
            (Polynomial.mapRingHom MvPolynomial.C) = RingHom.id (Polynomial K) := by
        ext c
        · simp
        · simp
      have hfg : (fun i ↦ Polynomial.mapRingHom (MvPolynomial.eval x) (f i)) = g := by
        funext i
        dsimp only [f, g]
        change Polynomial.map (MvPolynomial.eval x) _ = _
        rw [Polynomial.map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [hcoeff, hfg]
      rfl
    rw [← hmap]
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hk : k < d * D + M + 1
    · have hmem : R.coeff k ∈ s := Finset.mem_image_of_mem R.coeff (Finset.mem_range.mpr hk)
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hxs (R.coeff k) hmem
    · have hklt : R.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hklt, map_zero]
  let v : Fin n → RatFunc K := fun i ↦ ιK (g i)
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hg_ne
    funext i
    exact hιK_inj ((congrFun hv0 i).trans (map_zero ιK).symm)
  have hv_zero : MvPolynomial.eval v P = 0 := by
    have hprod : ιK denom.1 * MvPolynomial.eval v P = 0 := by
      calc ιK denom.1 * MvPolynomial.eval v P
          = MvPolynomial.eval v (MvPolynomial.C (ιK denom.1) * P) := by simp
        _ = MvPolynomial.eval v (MvPolynomial.map ιK Q) := by rw [hQ_map]
        _ = ιK (MvPolynomial.eval g Q) := by
            rw [MvPolynomial.eval_map]
            exact (MvPolynomial.hom_eval₂ Q (RingHom.id (Polynomial K)) ιK g).symm
        _ = 0 := by rw [hQ_g, map_zero]
    have hdenom_ne : ιK denom.1 ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero denom.2 (hιK_inj (h0.trans (map_zero ιK).symm))
    exact (mul_eq_zero.mp hprod).resolve_left hdenom_ne
  exact ⟨v, hv_ne, hv_zero⟩

end C1DefinitionAndTsen

/-! ### 2. Norm Polynomials, Tsen–Lang Finite Closure, and Universal Norm Surjectivity -/

section TsenLangAndNorm

variable {F M : Type*} [Field F] [Field M] [Algebra F M]

/-- Coordinate extraction `coordPoly b k q : MvPolynomial σ F` reading off the `k`-th `b`-coordinate
of every monomial coefficient of `q : MvPolynomial σ M` (`\label{def:sct-tff-normpoly}`). -/
private def coordPoly {σ : Type*} {m : ℕ} (b : Module.Basis (Fin m) F M) (k : Fin m)
    (q : MvPolynomial σ M) : MvPolynomial σ F :=
  ∑ α ∈ q.support, MvPolynomial.monomial α (b.repr (q.coeff α) k)

private theorem coeff_coordPoly {σ : Type*} {m : ℕ} (b : Module.Basis (Fin m) F M) (k : Fin m)
    (q : MvPolynomial σ M) (α : σ →₀ ℕ) :
    (coordPoly b k q).coeff α = b.repr (q.coeff α) k := by
  classical
  dsimp only [coordPoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α ∈ q.support
  · rw [Finset.sum_eq_single α]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro β _ hβα
      rw [MvPolynomial.coeff_monomial, ite_eq_right hβα]
    · intro hnot
      exact absurd hα hnot
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hα, map_zero, Finsupp.zero_apply]
    · intro β hβ
      have hne : β ≠ α := fun h ↦ hα (h ▸ hβ)
      rw [MvPolynomial.coeff_monomial, ite_eq_right hne]

private theorem isHomogeneous_coordPoly {σ : Type*} {m d : ℕ} (b : Module.Basis (Fin m) F M)
    (k : Fin m) {q : MvPolynomial σ M} (hq : q.IsHomogeneous d) :
    (coordPoly b k q).IsHomogeneous d := by
  intro α hα
  rw [coeff_coordPoly] at hα
  have hqα : q.coeff α ≠ 0 := by
    intro h0
    rw [h0, map_zero, Finsupp.zero_apply] at hα
    exact hα rfl
  exact hq hqα

private theorem finsupp_sum_apply {ι α A : Type*} [AddCommMonoid A] (s : Finset ι)
    (f : ι → α →₀ A) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

private theorem eval_coordPoly {σ : Type*} {m : ℕ} (b : Module.Basis (Fin m) F M) (k : Fin m)
    (q : MvPolynomial σ M) (u : σ → F) :
    MvPolynomial.eval u (coordPoly b k q) =
      b.repr (MvPolynomial.eval (fun s ↦ algebraMap F M (u s)) q) k := by
  dsimp only [coordPoly]
  rw [map_sum, MvPolynomial.eval_eq, map_sum, finsupp_sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  have hsmul : q.coeff α * ∏ s ∈ α.support, (algebraMap F M (u s)) ^ (α s) =
      (∏ s ∈ α.support, (u s) ^ (α s)) • q.coeff α := by
    rw [Algebra.smul_def, mul_comm, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun s _ ↦ by rw [map_pow]
  rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- **Homogeneous Norm Polynomial** `normPoly b q : MvPolynomial σ F` associated to a basis
`b : Module.Basis (Fin m) F M` and `q : MvPolynomial σ M` (`\label{def:sct-tff-normpoly}`). -/
def normPoly {σ : Type*} {m : ℕ} (b : Module.Basis (Fin m) F M)
    (q : MvPolynomial σ M) : MvPolynomial σ F :=
  Matrix.det (Matrix.of fun k l : Fin m ↦ coordPoly b k (q * MvPolynomial.C (b l)))

private theorem isHomogeneous_zsmul {σ R : Type*} [CommRing R] {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) (z : ℤ) : (z • p).IsHomogeneous d := by
  rw [zsmul_eq_mul, ← map_intCast (MvPolynomial.C (σ := σ) (R := R)) z]
  exact hp.C_mul (z : R)

/-- `normPoly b q` is homogeneous of degree `m * d` whenever `q` is homogeneous of degree `d`
(`\label{thm:sct-tff-tsen-lang}`). -/
theorem isHomogeneous_normPoly {σ : Type*} {m d : ℕ} (b : Module.Basis (Fin m) F M)
    {q : MvPolynomial σ M} (hq : q.IsHomogeneous d) :
    (normPoly b q).IsHomogeneous (m * d) := by
  dsimp only [normPoly]
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
  refine isHomogeneous_zsmul ?_ _
  simp only [Matrix.of_apply]
  have hprod : (∏ i : Fin m, coordPoly b (π i) (q * MvPolynomial.C (b i))).IsHomogeneous
      (∑ _i : Fin m, d) := by
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ ↦ d) fun i _ ↦ ?_
    refine isHomogeneous_coordPoly b (π i) ?_
    simpa only [add_zero] using hq.mul (MvPolynomial.isHomogeneous_C σ (b i))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hprod

/-- Pointwise evaluation identity: `eval u (normPoly b q) = Algebra.norm F (eval (ι ∘ u) q)`
(`\label{thm:sct-tff-tsen-lang}`). -/
theorem eval_normPoly {σ : Type*} {m : ℕ} (b : Module.Basis (Fin m) F M)
    (q : MvPolynomial σ M) (u : σ → F) :
    MvPolynomial.eval u (normPoly b q) =
      Algebra.norm F (MvPolynomial.eval (fun s ↦ algebraMap F M (u s)) q) := by
  dsimp only [normPoly]
  rw [RingHom.map_det, Algebra.norm_eq_matrix_det b]
  congr 1
  ext k l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [eval_coordPoly, map_mul, MvPolynomial.eval_C, Algebra.leftMulMatrix_eq_repr_mul]

/-- **Tsen–Lang Finite-Extension Closure Theorem** (`\label{thm:sct-tff-tsen-lang}`):
every finite field extension `M / F` of a $C_1$ field `F` is again $C_1$ (in arbitrary
characteristic, without any separability assumption). -/
theorem isC1Field_of_finite [FiniteDimensional F M] (hF : IsC1Field F) : IsC1Field M := by
  intro n d P hP hd hdn
  let m : ℕ := Module.finrank F M
  have hm_pos : 0 < m := Module.finrank_pos
  let b : Module.Basis (Fin m) F M := Module.finBasis F M
  let y : Fin n → MvPolynomial (Fin n × Fin m) M := fun i ↦
    ∑ j : Fin m, MvPolynomial.C (b j) * MvPolynomial.X (i, j)
  have hy_hom : ∀ i, (y i).IsHomogeneous 1 := fun i ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ MvPolynomial.isHomogeneous_C_mul_X (b j) (i, j)
  let q : MvPolynomial (Fin n × Fin m) M := MvPolynomial.eval₂ MvPolynomial.C y P
  have hq_hom : q.IsHomogeneous d := by
    simpa only [one_mul] using hP.eval₂ MvPolynomial.C y
      (fun r ↦ MvPolynomial.isHomogeneous_C _ r) hy_hom
  let Nq : MvPolynomial (Fin n × Fin m) F := normPoly b q
  have hNq_hom : Nq.IsHomogeneous (m * d) := isHomogeneous_normPoly b hq_hom
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let Nfin : MvPolynomial (Fin (n * m)) F := MvPolynomial.rename e Nq
  have hNfin_hom : Nfin.IsHomogeneous (m * d) := hNq_hom.rename_isHomogeneous
  have hmd_pos : 0 < m * d := Nat.mul_pos hm_pos hd
  have hmd_lt : m * d < n * m := by
    rw [mul_comm n m]
    exact Nat.mul_lt_mul_of_pos_left hdn hm_pos
  obtain ⟨w, hw_ne, hw_zero⟩ := hF (n * m) (m * d) Nfin hNfin_hom hmd_pos hmd_lt
  let u : Fin n × Fin m → F := w ∘ e
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hw_ne
    funext t
    have := congrFun hu0 (e.symm t)
    simpa [u] using this
  let v : Fin n → M := fun i ↦ ∑ j : Fin m, u (i, j) • b j
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hu_ne
    funext ⟨i, j⟩
    have hi0 : ∑ j' : Fin m, u (i, j') • b j' = 0 := congrFun hv0 i
    have hrepr := congrArg (fun z ↦ b.repr z j) hi0
    rw [map_sum, map_zero, finsupp_sum_apply, Finsupp.zero_apply] at hrepr
    have hterm : ∑ j' : Fin m, (b.repr (u (i, j') • b j')) j = u (i, j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [hj'.symm]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    exact hterm.symm.trans hrepr
  have hNq_u : MvPolynomial.eval u Nq = 0 := by
    simpa only [Nfin, MvPolynomial.eval_rename] using hw_zero
  have hnorm_eq : Algebra.norm F (MvPolynomial.eval v P) = 0 := by
    have h1 := eval_normPoly b q u
    rw [hNq_u] at h1
    have hqv : MvPolynomial.eval (fun s ↦ algebraMap F M (u s)) q = MvPolynomial.eval v P := by
      dsimp only [q]
      rw [MvPolynomial.eval_eval₂]
      have hC : (MvPolynomial.eval (fun s ↦ algebraMap F M (u s))).comp MvPolynomial.C =
          RingHom.id M := RingHom.ext fun c ↦ MvPolynomial.eval_C c
      have hyv : (fun i ↦ MvPolynomial.eval (fun s ↦ algebraMap F M (u s)) (y i)) = v := by
        funext i
        dsimp only [y, v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Algebra.smul_def, mul_comm]
      rw [hC, hyv]
      rfl
    rw [hqv] at h1
    exact h1.symm
  exact ⟨v, hv_ne, Algebra.norm_eq_zero_iff.mp hnorm_eq⟩

/-- **Universal Norm Surjectivity over $C_1$ Fields** (`\label{thm:sct-tff-norm-surj}`):
if `F` is a $C_1$ field and `M / F` is any finite field extension, then `Algebra.norm F : M → F`
is surjective. -/
theorem algebra_norm_surjective_of_isC1Field [FiniteDimensional F M] (hF : IsC1Field F) :
    Function.Surjective (Algebra.norm F : M → F) := by
  intro a
  by_cases ha : a = 0
  · subst ha
    exact ⟨0, Algebra.norm_eq_zero_iff.mpr rfl⟩
  let m : ℕ := Module.finrank F M
  have hm_pos : 0 < m := Module.finrank_pos
  let b : Module.Basis (Fin m) F M := Module.finBasis F M
  let q : MvPolynomial (Fin (m + 1)) M :=
    ∑ j : Fin m, MvPolynomial.C (b j) * MvPolynomial.X (Fin.castSucc j)
  have hq_hom : q.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
      MvPolynomial.isHomogeneous_C_mul_X (b j) (Fin.castSucc j)
  have hNq_hom : (normPoly b q).IsHomogeneous m := by
    simpa only [mul_one] using isHomogeneous_normPoly b hq_hom
  let Q : MvPolynomial (Fin (m + 1)) F :=
    normPoly b q - MvPolynomial.C a * (MvPolynomial.X (Fin.last m)) ^ m
  have hQ_hom : Q.IsHomogeneous m :=
    hNq_hom.sub (MvPolynomial.isHomogeneous_C_mul_X_pow a (Fin.last m) m)
  obtain ⟨u, hu_ne, hu_zero⟩ := hF (m + 1) m Q hQ_hom hm_pos (Nat.lt_succ_self m)
  let z : M := ∑ j : Fin m, u (Fin.castSucc j) • b j
  have hqz : MvPolynomial.eval (fun s ↦ algebraMap F M (u s)) q = z := by
    dsimp only [q, z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Algebra.smul_def, mul_comm]
  have heq : Algebra.norm F z = a * (u (Fin.last m)) ^ m := by
    have hsub : MvPolynomial.eval u (normPoly b q) - a * (u (Fin.last m)) ^ m = 0 := by
      simpa only [Q, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X] using
        hu_zero
    rw [eval_normPoly, hqz] at hsub
    exact sub_eq_zero.mp hsub
  have hlast_ne : u (Fin.last m) ≠ 0 := by
    intro hlast0
    rw [hlast0, zero_pow hm_pos.ne', mul_zero] at heq
    have hz0 : z = 0 := Algebra.norm_eq_zero_iff.mp heq
    apply hu_ne
    funext s
    refine Fin.lastCases hlast0 (fun j ↦ ?_) s
    have hrepr := congrArg (fun w ↦ b.repr w j) hz0
    rw [map_sum, map_zero, finsupp_sum_apply, Finsupp.zero_apply] at hrepr
    have hterm : ∑ j' : Fin m, (b.repr (u (Fin.castSucc j') • b j')) j = u (Fin.castSucc j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [hj'.symm]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    exact hterm.symm.trans hrepr
  refine ⟨(u (Fin.last m))⁻¹ • z, ?_⟩
  rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, heq]
  have hpow : ((u (Fin.last m))⁻¹) ^ m * (u (Fin.last m)) ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hlast_ne, one_pow]
  calc ((u (Fin.last m))⁻¹) ^ m * (a * (u (Fin.last m)) ^ m)
      = a * (((u (Fin.last m))⁻¹) ^ m * (u (Fin.last m)) ^ m) := by ring
    _ = a := by rw [hpow, mul_one]

/-- Every unit of a $C_1$ field `F` lies in the norm group `TauCeti.normGroup F M` of any finite
extension `M / F` (`\label{thm:sct-tff-norm-surj}`). -/
theorem mem_normGroup_of_isC1Field [FiniteDimensional F M] (hF : IsC1Field F) (a : Fˣ) :
    a ∈ TauCeti.normGroup F M := by
  obtain ⟨y, hy⟩ := algebra_norm_surjective_of_isC1Field (M := M) hF (a : F)
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, Algebra.norm_eq_zero_iff.mpr rfl] at hy
    exact a.ne_zero hy.symm
  exact (TauCeti.mem_normGroup_iff (K := F) (L := M)).mpr ⟨Units.mk0 y hy_ne, hy⟩

/-- The norm group of any finite extension `M / F` of a $C_1$ field `F` is the whole unit group
`⊤` (`\label{thm:sct-tff-norm-surj}`). -/
theorem normGroup_eq_top_of_isC1Field [FiniteDimensional F M] (hF : IsC1Field F) :
    TauCeti.normGroup F M = ⊤ :=
  eq_top_iff.mpr fun a _ ↦ mem_normGroup_of_isC1Field hF a

end TsenLangAndNorm

/-! ### 3. Tsen's Cohomological Brauer and Kummer $H^2$ Vanishing Theorem -/

section BrauerAndKummerVanishing

local instance instLocallyCompactAbsoluteGaloisGroup {K : Type*} [Field K] :
    LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- For a cyclic finite Galois extension `L / F` of a $C_1$ field `F`, the relative Brauer group
`H²(Gal(L/F), Lˣ)` vanishes (`\label{thm:sct-tff-brauer}`). -/
theorem subsingleton_groupCohomology_two_units_of_isCyclic {F L : Type} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)]
    (hF : IsC1Field F) :
    Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(L/F) Lˣ) 2) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/F))
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨a, rfl⟩ := TauCeti.cyclicClass_surjective hg x
  obtain ⟨u, rfl⟩ := Additive.ofMul.surjective a
  exact (TauCeti.cyclicClass_eq_zero_iff hg).mpr (mem_normGroup_of_isC1Field (M := L) hF u)

private theorem subsingleton_groupCohomology_two_units_of_solvable_aux :
    ∀ (n : ℕ) {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
      [IsGalois F L] [Group.IsSolvable Gal(L/F)],
      IsC1Field F → Module.finrank F L = n →
      Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(L/F) Lˣ) 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F L _ _ _ _ _ _ hF hdeg
    rcases subsingleton_or_nontrivial Gal(L/F) with hsub | hnt
    · have _ : IsCyclic Gal(L/F) := ⟨1, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
      exact subsingleton_groupCohomology_two_units_of_isCyclic hF
    · obtain ⟨N, hN_norm, hN_prime⟩ := Group.IsSolvable.exists_normal_index_prime Gal(L/F)
      let E : IntermediateField F L := IntermediateField.fixedField N
      have hEF_gal : IsGalois F E := IsGalois.of_fixedField_normal_subgroup N
      have hEL_gal : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
      have hcard_E : Nat.card Gal(E/F) = N.index := by
        let eQ : Gal(L/F) ⧸ N ≃* Gal(E/F) := IsGalois.normalAutEquivQuotient N
        rw [← Nat.card_congr eQ.toEquiv]
        rfl
      have hcyc_E : IsCyclic Gal(E/F) := by
        have _ : Fact (Nat.card Gal(E/F)).Prime := ⟨hcard_E ▸ hN_prime⟩
        exact isCyclic_of_prime_card (p := Nat.card Gal(E/F)) rfl
      have hsub_E : Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(E/F) Eˣ) 2) :=
        subsingleton_groupCohomology_two_units_of_isCyclic hF
      have hE_c1 : IsC1Field E := isC1Field_of_finite hF
      have hEL_solv : Group.IsSolvable Gal(L/E) :=
        Group.isSolvable_of_isSolvable_injective (f := AlgEquiv.restrictScalarsHom F)
          (AlgEquiv.restrictScalarsHom_injective F)
      have hlt : Module.finrank E L < n := by
        have hmul := Module.finrank_mul_finrank F E L
        have hFE_gt : 1 < Module.finrank F E := by
          rw [← IsGalois.card_aut_eq_finrank, hcard_E]
          exact hN_prime.one_lt
        have hEL_pos : 0 < Module.finrank E L := Module.finrank_pos
        nlinarith
      have hsub_EL : Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(L/E) Lˣ) 2) :=
        ih (Module.finrank E L) hlt hE_c1 rfl
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      have hres0 : groupCohomology.map
            ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom F))
            (TauCeti.unitsBaseChangeHom F L E L) 2 x = 0 :=
        Subsingleton.elim _ 0
      obtain ⟨y, hy⟩ := (TauCeti.mem_range_map_unitsInflationHom_two_iff F E L x).mpr hres0
      rw [← hy, Subsingleton.elim y 0, map_zero]

/-- **Vanishing of the Relative Brauer Group of ANY Finite Galois Extension of a $C_1$ Field**
(`\label{thm:sct-tff-brauer}`):
for every $C_1$ field `F` and EVERY finite Galois extension `L / F` (with arbitrary, not
necessarily solvable Galois group), `H²(Gal(L/F), Lˣ) = 0`. -/
theorem subsingleton_groupCohomology_two_units_of_isC1Field {F L : Type} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] (hF : IsC1Field F) :
    Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(L/F) Lˣ) 2) := by
  refine ModuleCat.subsingleton_of_isZero ?_
  refine TauCeti.groupCohomology.isZero_of_isZero_sylow
    (Rep.ofMulDistribMulAction Gal(L/F) Lˣ) 1 fun p hp _ ↦ ?_
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p Gal(L/F)))
  refine ⟨P, ?_⟩
  let E : IntermediateField F L :=
    IntermediateField.fixedField (P : Subgroup Gal(L/F)).subtype.range
  have hP_iso := TauCeti.groupCohomologyResUnitsIso (K := F) (L := L)
    (P : Subgroup Gal(L/F)).subtype_injective 2
  refine Limits.IsZero.of_iso ?_ hP_iso
  have hE_c1 : IsC1Field E := isC1Field_of_finite hF
  have hgal_eq : P ≃* Gal(L/E) :=
    TauCeti.galEquivOfInjective (P : Subgroup Gal(L/F)).subtype_injective
  have _ : Group.IsNilpotent P := P.isPGroup.isNilpotent
  have _ : Group.IsSolvable Gal(L/E) :=
    (MulEquiv.isSolvable_congr hgal_eq).mp inferInstance
  have _ : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  have _ := subsingleton_groupCohomology_two_units_of_solvable_aux
    (Module.finrank E L) hE_c1 rfl
  exact ModuleCat.isZero_of_subsingleton _

/-- **Tsen's Cohomological Brauer Vanishing Theorem for $C_1$ Fields**
(`\label{thm:sct-tff-brauer}`):
for every $C_1$ field `F`, the cohomological Brauer group `TauCeti.ClassFieldTheory.Br F` is
trivial. -/
theorem subsingleton_Br_of_isC1Field {F : Type} [Field F] (hF : IsC1Field F) :
    Subsingleton (TauCeti.ClassFieldTheory.Br F) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨E, _, _, y, rfl⟩ := TauCeti.ClassFieldTheory.exists_relBrInfl_eq x
  have _ : Algebra.IsSeparable F E :=
    Algebra.IsSeparable.of_algHom F (SeparableClosure F) E.val
  have _ : IsGalois F E := {}
  have _ := subsingleton_groupCohomology_two_units_of_isC1Field (F := F) (L := E) hF
  rw [Subsingleton.elim y 0, map_zero]

/-- **Tsen's Theorem for Rational Function Fields** (`\label{thm:sct-tff-brauer}`):
for every algebraically closed field `K`, the cohomological Brauer group
`TauCeti.ClassFieldTheory.Br (RatFunc K)` vanishes. -/
theorem subsingleton_Br_ratFunc (K : Type) [Field K] [IsAlgClosed K] :
    Subsingleton (TauCeti.ClassFieldTheory.Br (RatFunc K)) :=
  subsingleton_Br_of_isC1Field (isC1Field_ratFunc K)

/-- **Kummer $H^2(G_F, \mu_n)$ Vanishing for $C_1$ Fields** (`\label{thm:sct-tff-kummer}`):
for every $C_1$ field `F` and every `n : ℕ` invertible in `F`,
`H²(Gal(Fˢ/F), μ_n) = 0`. -/
theorem subsingleton_h2_kummer_of_isC1Field {F : Type} [Field F] (hF : IsC1Field F)
    {n : ℕ} (hn : IsUnit (n : F)) :
    Subsingleton (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (KummerCoeff F n))) := by
  have _ : Subsingleton (TauCeti.ClassFieldTheory.Br F) := subsingleton_Br_of_isC1Field hF
  have _ : Subsingleton (H2 (AbsoluteGaloisGroup F) (UnitsCoeff F)) :=
    (TauCeti.ClassFieldTheory.unitsRepH2Equiv F).injective.subsingleton
  have _ : Subsingleton (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (UnitsCoeff F))) :=
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
      (UnitsCoeff F)).symm.injective.subsingleton
  exact (TauCeti.h2KummerToUnits_injective hn).subsingleton

/-- **Tsen's Kummer $H^2(G_{K(t)}, \mu_n)$ Vanishing Theorem** (`\label{thm:sct-tff-kummer}`):
for every algebraically closed field `K` and every `n : ℕ` invertible in `RatFunc K` (in particular
every `n ≠ 0` when `CharZero K`), `H²(Gal(K(t)ˢ/K(t)), μ_n) = 0`. -/
theorem subsingleton_h2_kummer_ratFunc (K : Type) [Field K] [IsAlgClosed K]
    {n : ℕ} (hn : IsUnit (n : RatFunc K)) :
    Subsingleton (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup (RatFunc K)) (KummerCoeff (RatFunc K) n))) :=
  subsingleton_h2_kummer_of_isC1Field (isC1Field_ratFunc K) hn

end BrauerAndKummerVanishing

/-! ### 4. Concrete Ground Witness (`K = ℂ`, `n = 5`) -/

section GroundWitness

/-- **Concrete Ground Witness (`K = ℂ`, `n = 5`)** (`\label{prop:sct-tff-ground}`):
certifies unconditionally that `RatFunc ℂ` is $C_1$, that `Br (RatFunc ℂ)` vanishes, and that
`H²(Gal(ℂ(t)ˢ/ℂ(t)), μ_5)` vanishes. -/
theorem ground_tsenFunctionField :
    IsC1Field (RatFunc ℂ) ∧
    Subsingleton (TauCeti.ClassFieldTheory.Br (RatFunc ℂ)) ∧
    Subsingleton (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup (RatFunc ℂ)) (KummerCoeff (RatFunc ℂ) 5))) := by
  have h5 : IsUnit ((5 : ℕ) : RatFunc ℂ) := by
    refine IsUnit.mk0 _ ?_
    exact_mod_cast (by decide : (5 : ℕ) ≠ 0)
  exact ⟨isC1Field_ratFunc ℂ, subsingleton_Br_ratFunc ℂ, subsingleton_h2_kummer_ratFunc ℂ h5⟩

end GroundWitness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.TsenFunctionField
