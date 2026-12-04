/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelThetaChar

import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Igusa Thetanullwerte, Formal Riemann Quartic Identities, and Even-Weight Ring Structure

Formalizes genus-$2$ Igusa thetanullwerte and the even-weight graded ring of Siegel modular forms
(Igusa 1962/1964; Igusa, *Theta Functions*, Ch. II & V; Bruinier–van der Geer–Harder–Zagier):

1. **Thetanullwerte Coordinates & Grading**: `ThetaCoordRing`, `ThetaQuarticRing`, `quarticLift`,
   and exact mod-$4$ ideal pullback.
2. **Thomae–Specht Realization & Riemann Relations**: $\mathrm{Sp}_{4}(\mathbb{F}_{2})$-equivariant
   `thomaeEval`, the $5$-generator Riemann ideal, and $\mathrm{Sp}_{4}(\mathbb{F}_{2})$-invariance.
3. **Igusa Generators $\psi_{4}, \psi_{6}, \chi_{10}, \chi_{12}$**: weights $(4,6,10,12)$, strict
   $\mathrm{Sp}_{4}(\mathbb{F}_{2})$-invariance, cusp values $(1,1,0,0)$, $H_{1}$-restrictions,
   and exact order-$2$ vanishing $\theta_{(1,1;1,1)}^{2} \mid \chi_{10}$,
   $\theta_{(1,1;1,1)}^{3} \nmid \chi_{10}$.
4. **Algebraic Independence & Graded Ring**: Jacobian criterion, dual-number certificate
   $\det(J) \equiv 8 \pmod{17}$, independence modulo `riemannThetaIdeal`, `igusaWeightedAlgEquiv`,
   and $(1 - X^{4})(1 - X^{6})(1 - X^{10})(1 - X^{12}) \sum_{k} d_{k} X^{k} = 1$.
-/

open Finset Matrix MvPolynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold
public section

/-! ### Section 1: Thetanullwerte Coordinate Ring, Quartic Lift, and Weight Grading -/

/-- The polynomial rings $\mathbb{Q}[\theta_{m}]$ and $\mathbb{Q}[y_{m}]$ ($m$ even, $10$ vars). -/
abbrev ThetaCoordRing : Type := MvPolynomial EvenThetaChar2 ℚ
/-- Polynomial ring $\mathbb{Q}[y_{m}]$ in the ten quartic theta variables. -/
abbrev ThetaQuarticRing : Type := MvPolynomial EvenThetaChar2 ℚ

/-- Generators $\theta_{m}$ and $y_{m}$, modular weight $k$, and `quarticLift : y_m ↦ θ_m^4`. -/
@[expose] noncomputable def thetaVar (m : EvenThetaChar2) : ThetaCoordRing := X m
/-- The quartic theta variable $y_{m}$ for an even theta characteristic $m$. -/
@[expose] noncomputable def quarticVar (m : EvenThetaChar2) : ThetaQuarticRing := X m
/-- Predicate that a theta polynomial $P$ has modular weight $k$ (degree $2k$). -/
@[expose] def IsThetaWeight (k : ℕ) (P : ThetaCoordRing) : Prop := P.IsHomogeneous (2 * k)
/-- Algebra homomorphism sending each quartic variable $y_{m}$ to $\theta_{m}^{4}$. -/
@[expose] noncomputable def quarticLift : ThetaQuarticRing →ₐ[ℚ] ThetaCoordRing :=
  aeval fun m => thetaVar m ^ 4
@[simp] theorem quarticLift_X (m : EvenThetaChar2) :
    quarticLift (quarticVar m) = thetaVar m ^ 4 := by simp [quarticLift, quarticVar]
theorem isThetaWeight_add {k : ℕ} {P Q : ThetaCoordRing}
    (hP : IsThetaWeight k P) (hQ : IsThetaWeight k Q) : IsThetaWeight k (P + Q) := hP.add hQ
theorem isThetaWeight_mul {k₁ k₂ : ℕ} {P Q : ThetaCoordRing}
    (hP : IsThetaWeight k₁ P) (hQ : IsThetaWeight k₂ Q) : IsThetaWeight (k₁ + k₂) (P * Q) := by
  rw [IsThetaWeight, Nat.mul_add]; exact hP.mul hQ
theorem isThetaWeight_smul {k : ℕ} (c : ℚ) {P : ThetaCoordRing} (hP : IsThetaWeight k P) :
    IsThetaWeight k (c • P) := by
  rw [Algebra.smul_def, IsThetaWeight]; simpa using (isHomogeneous_C _ c).mul hP
theorem isThetaWeight_pow {k n : ℕ} {P : ThetaCoordRing} (hP : IsThetaWeight k P) :
    IsThetaWeight (n * k) (P ^ n) := by
  rw [IsThetaWeight, show 2 * (n * k) = 2 * k * n by ring]; exact hP.pow n
theorem quarticLift_isThetaWeight {d : ℕ} {P : ThetaQuarticRing} (hP : P.IsHomogeneous d) :
    IsThetaWeight (2 * d) (quarticLift P) := by
  rw [P.as_sum, map_sum]; refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  have hdeg : ∑ m ∈ μ.support, μ m = d := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using
      hP (mem_support_iff.mp hμ)
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod, quarticLift, aeval_C]
  have hprod : (∏ x ∈ μ.support, (aeval (fun m => thetaVar m ^ 4))
      ((X x : ThetaQuarticRing) ^ μ x)).IsHomogeneous (∑ x ∈ μ.support, 4 * μ x) :=
    IsHomogeneous.prod _ _ _ fun x _ => by
      have h4 : (thetaVar x ^ 4 : ThetaCoordRing).IsHomogeneous 4 := by
        simpa [thetaVar] using (isHomogeneous_X ℚ x).pow 4
      simpa [map_pow] using h4.pow (μ x)
  rw [show ∑ x ∈ μ.support, 4 * μ x = 2 * (2 * d) by rw [← mul_sum, hdeg]; ring] at hprod
  simpa using (isHomogeneous_C _ (P.coeff μ)).mul hprod
private noncomputable def projMod4 (P : ThetaCoordRing) : ThetaQuarticRing :=
  P.support.sum fun d => if ∀ m : EvenThetaChar2, 4 ∣ d m then
    monomial (d.mapRange (· / 4) (Nat.zero_div 4)) (P.coeff d) else 0
private lemma projMod4_add (P Q : ThetaCoordRing) : projMod4 (P + Q) = projMod4 P + projMod4 Q := by
  unfold projMod4
  have hs (R : ThetaCoordRing) (hsR : R.support ⊆ P.support ∪ Q.support) :
      R.support.sum (fun d => if ∀ m, 4 ∣ d m then
        monomial (d.mapRange (· / 4) (Nat.zero_div 4)) (R.coeff d) else 0) =
      (P.support ∪ Q.support).sum (fun d => if ∀ m, 4 ∣ d m then
        monomial (d.mapRange (· / 4) (Nat.zero_div 4)) (R.coeff d) else 0) :=
    sum_subset hsR fun d _ hd => by simp [notMem_support_iff.mp hd]
  rw [hs (P + Q) support_add, hs P subset_union_left, hs Q subset_union_right, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> simp [map_add]
private lemma projMod4_monomial (d : EvenThetaChar2 →₀ ℕ) (c : ℚ) :
    projMod4 (monomial d c) = if ∀ m : EvenThetaChar2, 4 ∣ d m then
      monomial (d.mapRange (· / 4) (Nat.zero_div 4)) c else 0 := by
  by_cases hc : c = 0 <;> simp [projMod4, support_monomial, hc]
private lemma prod_monomial_one (s : Finset EvenThetaChar2)
    (f : EvenThetaChar2 → EvenThetaChar2 →₀ ℕ) :
    ∏ i ∈ s, monomial (f i) (1 : ℚ) = monomial (∑ i ∈ s, f i) 1 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, monomial_mul_monomial, mul_one]
private lemma quarticLift_monomial (a : EvenThetaChar2 →₀ ℕ) (c : ℚ) :
    quarticLift (monomial a c) = monomial (4 • a) c := by
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod, quarticLift, aeval_C]
  have h1 (m : EvenThetaChar2) : (aeval fun m => thetaVar m ^ 4)
      ((X m : ThetaQuarticRing) ^ a m) = monomial (Finsupp.single m (4 * a m)) (1 : ℚ) := by
    rw [map_pow, aeval_X, thetaVar, ← pow_mul, X_pow_eq_monomial]
  simp_rw [h1, prod_monomial_one]
  have hsum (s : Finset EvenThetaChar2) (g : EvenThetaChar2 → EvenThetaChar2 →₀ ℕ)
      (m : EvenThetaChar2) : (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x t hx ih => rw [sum_insert hx, sum_insert hx, Finsupp.add_apply, ih]
  have hsupp : ∑ m ∈ a.support, Finsupp.single m (4 * a m) = 4 • a := by
    ext m; rw [hsum, Finsupp.smul_apply, smul_eq_mul]
    simp only [Finsupp.single_apply, sum_ite_eq', Finsupp.mem_support_iff]
    split_ifs with h <;> [rfl; (push Not at h; simp [h])]
  rw [hsupp, ← C_eq_algebraMap, C_mul_monomial, mul_one]
private lemma projMod4_quarticLift_mul (P : ThetaQuarticRing) (Q : ThetaCoordRing) :
    projMod4 (quarticLift P * Q) = P * projMod4 Q := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial b c' =>
      rw [quarticLift_monomial, monomial_mul_monomial, projMod4_monomial, projMod4_monomial]
      have hdiv : (∀ m, 4 ∣ (4 • a + b) m) ↔ (∀ m, 4 ∣ b m) := by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact forall_congr' fun m => Nat.dvd_add_right (Nat.dvd_mul_right 4 (a m))
      by_cases hb : ∀ m, 4 ∣ b m
      · rw [ite_eq_left_iff.mpr fun h => absurd (hdiv.mpr hb) h,
          ite_eq_left_iff.mpr fun h => absurd hb h, monomial_mul_monomial]
        refine congrArg (fun d => monomial d (c * c')) (Finsupp.ext fun m => ?_)
        simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact Nat.mul_add_div (by decide : 0 < 4) _ _
      · rw [ite_eq_right_iff.mpr fun h => absurd (hdiv.mp h) hb,
          ite_eq_right_iff.mpr fun h => absurd h hb, mul_zero]
    | add _ _ ih1 ih2 => rw [mul_add, projMod4_add, projMod4_add, mul_add, ih1, ih2]
  | add _ _ ih1 ih2 => rw [map_add, add_mul, projMod4_add, add_mul, ih1, ih2]
private lemma projMod4_quarticLift (P : ThetaQuarticRing) : projMod4 (quarticLift P) = P := by
  have h1 : projMod4 (1 : ThetaCoordRing) = 1 := by
    have h0 : (1 : ThetaCoordRing) = monomial 0 1 := rfl
    rw [h0, projMod4_monomial, ite_eq_left_iff.mpr fun h => absurd (fun m => by simp) h]
    exact congrArg (fun d => monomial d (1 : ℚ)) (Finsupp.ext fun m => by simp)
  simpa [h1] using projMod4_quarticLift_mul P 1
theorem quarticLift_injective : Function.Injective quarticLift := fun P Q h => by
  have := congrArg projMod4 h; simpa [projMod4_quarticLift] using this

/-- Exact pullback of any quartic ideal along `quarticLift : y_m ↦ θ_m^4`. -/
theorem quarticLift_mem_ideal_map_iff (I : Ideal ThetaQuarticRing) (P : ThetaQuarticRing) :
    quarticLift P ∈ Ideal.map quarticLift I ↔ P ∈ I := by
  refine ⟨fun h => ?_, Ideal.mem_map_of_mem quarticLift⟩
  have hproj : ∀ z ∈ Ideal.map quarticLift I, ∀ r : ThetaCoordRing, projMod4 (r * z) ∈ I := by
    intro z hz; rw [Ideal.map] at hz
    refine Submodule.span_induction (s := quarticLift '' (I : Set ThetaQuarticRing))
      (p := fun w _ => ∀ r : ThetaCoordRing, projMod4 (r * w) ∈ I) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨y, hy, rfl⟩ r; rw [mul_comm, projMod4_quarticLift_mul]; exact I.mul_mem_right _ hy
    · intro r; rw [mul_zero]; have : (0 : ThetaCoordRing) = monomial 0 0 := by simp
      rw [this, projMod4_monomial]; split_ifs <;> simp
    · intro _ _ _ _ ha hb r; rw [mul_add, projMod4_add]; exact I.add_mem (ha r) (hb r)
    · intro s _ _ ha r; rw [smul_eq_mul, ← mul_assoc]; exact ha (r * s)
  simpa [projMod4_quarticLift] using hproj (quarticLift P) h 1

/-! ### Section 2: Thomae–Specht Realization, $\mathrm{Sp}_{4}(\mathbb{F}_{2})$-Action, and
Formal Riemann Quartic Relations -/
private lemma sum_fin10 {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ k : Fin 10, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
private lemma sum_fin15 {M : Type*} [AddCommMonoid M] (f : Fin 15 → M) :
    ∑ k : Fin 15, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
private lemma prod_fin10 {M : Type*} [CommMonoid M] (f : Fin 10 → M) :
    ∏ k : Fin 10, f k = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
  simp only [Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]; rfl
private lemma finset_prod_smul {ι R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (s : Finset ι) (c : ι → R) (f : ι → A) :
    ∏ i ∈ s, c i • f i = (∏ i ∈ s, c i) • ∏ i ∈ s, f i := by
  simp only [Algebra.smul_def, prod_mul_distrib, map_prod]

/-- The unique even characteristic vanishing on $H_{1}$, `Fin 10` indexing, and $3$-subsets. -/
@[expose] def ev1111 : EvenThetaChar2 := ⟨((1, 1), (1, 1)), by decide⟩
/-- Enumeration of the ten even genus-$2$ theta characteristics by `Fin 10`. -/
@[expose] def evenFin10 : Fin 10 → EvenThetaChar2
  | 0 => ⟨((0, 0), (0, 0)), by decide⟩ | 1 => ⟨((0, 0), (0, 1)), by decide⟩
  | 2 => ⟨((0, 0), (1, 0)), by decide⟩ | 3 => ⟨((0, 0), (1, 1)), by decide⟩
  | 4 => ⟨((0, 1), (0, 0)), by decide⟩ | 5 => ⟨((0, 1), (1, 0)), by decide⟩
  | 6 => ⟨((1, 0), (0, 0)), by decide⟩ | 7 => ⟨((1, 0), (0, 1)), by decide⟩
  | 8 => ⟨((1, 1), (0, 0)), by decide⟩ | 9 => ev1111
/-- Inverse index in `Fin 10` of an even genus-$2$ theta characteristic. -/
@[expose] def evenToFin10 (m : EvenThetaChar2) : Fin 10 :=
  match m.1.1.1.val, m.1.1.2.val, m.1.2.1.val, m.1.2.2.val with
  | 0, 0, 0, 0 => 0 | 0, 0, 0, 1 => 1 | 0, 0, 1, 0 => 2 | 0, 0, 1, 1 => 3 | 0, 1, 0, 0 => 4
  | 0, 1, 1, 0 => 5 | 1, 0, 0, 0 => 6 | 1, 0, 0, 1 => 7 | 1, 1, 0, 0 => 8 | 1, 1, 1, 1 => 9
  | _, _, _, _ => 0
@[simp] theorem evenToFin10_evenFin10 (k : Fin 10) : evenToFin10 (evenFin10 k) = k := by
  fin_cases k <;> rfl
@[simp] theorem evenFin10_evenToFin10 (m : EvenThetaChar2) : evenFin10 (evenToFin10 m) = m := by
  rcases m with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hm⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | rfl | exact absurd hm (by decide)
/-- Equivalence between `Fin 10` and the ten even genus-$2$ theta characteristics. -/
@[expose] def evenFin10Equiv : Fin 10 ≃ EvenThetaChar2 :=
  ⟨evenFin10, evenToFin10, evenToFin10_evenFin10, evenFin10_evenToFin10⟩
/-- The $3$-subset of `Fin 6` containing $0$ attached to index $k \in \mathrm{Fin}\, 10$. -/
@[expose] def part6Fin10 : Fin 10 → Finset (Fin 6)
  | 0 => {0, 3, 5} | 1 => {0, 2, 5} | 2 => {0, 2, 4} | 3 => {0, 3, 4} | 4 => {0, 2, 3}
  | 5 => {0, 4, 5} | 6 => {0, 1, 2} | 7 => {0, 1, 3} | 8 => {0, 1, 5} | 9 => {0, 1, 4}
/-- The canonical $3$-subset of `Fin 6` associated to an even theta characteristic. -/
@[expose] def evenToPart6 (m : EvenThetaChar2) : Finset (Fin 6) := part6Fin10 (evenToFin10 m)
theorem evenToPart6_eq_symm (m : EvenThetaChar2) :
    evenToPart6 m = (partitionHalf6EquivEven.symm m).1 := by
  have hk : ∀ k : Fin 10, (part6Fin10 k).card = 3 ∧ (0 : Fin 6) ∈ part6Fin10 k ∧
      ∑ i ∈ part6Fin10 k, oddCharFin6 i = (evenFin10 k).1 := by decide
  have hm := hk (evenToFin10 m); rw [evenFin10_evenToFin10] at hm
  have hP : partitionHalf6EquivEven ⟨evenToPart6 m, hm.1, hm.2.1⟩ = m := Subtype.ext hm.2.2
  exact (congrArg (fun x : PartitionHalf6 => x.1)
    (partitionHalf6EquivEven.symm_apply_eq.mpr hP.symm)).symm

/-- Thomae sign $\eta(m) = (-1)^{m'_{0}}$ and computable $S_{6}$-action on even characteristics. -/
@[expose] def thomaeSign (m : EvenThetaChar2) : ℤ := if m.1.1.1 = 1 then -1 else 1
@[simp] theorem thomaeSign_sq (m : EvenThetaChar2) : thomaeSign m ^ 2 = 1 := by
  unfold thomaeSign; split_ifs <;> norm_num
/-- Action of $S_{6}$ on $3+3$ partitions of `Fin 6`, normalized to contain $0$. -/
@[expose] def s6ActPart (σ : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) : Finset (Fin 6) :=
  if (0 : Fin 6) ∈ S.image σ then S.image σ else (S.image σ)ᶜ
/-- Inverse index in `Fin 10` of a $3$-subset of `Fin 6` containing $0$. -/
@[expose] def part6ToFin10 (S : Finset (Fin 6)) : Fin 10 :=
  ∑ k : Fin 10, if part6Fin10 k = S then k else 0
/-- Induced action of $S_{6}$ on `Fin 10` via $3+3$ partitions of `Fin 6`. -/
@[expose] def s6ActFin10 (σ : Equiv.Perm (Fin 6)) (k : Fin 10) : Fin 10 :=
  part6ToFin10 (s6ActPart σ (part6Fin10 k))
/-- Induced action of $S_{6}$ on even genus-$2$ theta characteristics. -/
@[expose] def s6EvenAct (σ : Equiv.Perm (Fin 6)) (m : EvenThetaChar2) : EvenThetaChar2 :=
  evenFin10 (s6ActFin10 σ (evenToFin10 m))
theorem evenToPart6_s6EvenAct (σ : Equiv.Perm (Fin 6)) (m : EvenThetaChar2) :
    evenToPart6 (s6EvenAct σ m) = s6ActPart σ (evenToPart6 m) := by
  have h3 : (part6Fin10 (evenToFin10 m)).card = 3 :=
    (by decide : ∀ k : Fin 10, (part6Fin10 k).card = 3) _
  have hSc : (s6ActPart σ (part6Fin10 (evenToFin10 m))).card = 3 := by
    unfold s6ActPart; split_ifs
    · rw [card_image_of_injective _ σ.injective, h3]
    · rw [card_compl, Fintype.card_fin, card_image_of_injective _ σ.injective, h3]
  have h0 : (0 : Fin 6) ∈ s6ActPart σ (part6Fin10 (evenToFin10 m)) := by
    unfold s6ActPart; split_ifs with h <;> [exact h; exact mem_compl.mpr h]
  simp only [evenToPart6, s6EvenAct, s6ActFin10, evenToFin10_evenFin10]
  have hall : ∀ T ∈ partitionHalf6Finset, part6Fin10 (part6ToFin10 T) = T := by decide
  exact hall _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, h0⟩)
theorem s6EvenAct_eq_sp4ToPermEven (M : symplecticGroup (Fin 2) (ZMod 2)) (m : EvenThetaChar2) :
    s6EvenAct (sp4ZMod2EquivPermFin6 M) m = sp4ZMod2ToPermEven M m := by
  apply Subtype.ext
  have hsum_k : ∀ k : Fin 10, ∑ i ∈ part6Fin10 k, oddCharFin6 i = (evenFin10 k).1 := by decide
  have hsum_act : (s6EvenAct (sp4ZMod2EquivPermFin6 M) m).1 =
      ∑ i ∈ (evenToPart6 m).image (sp4ZMod2EquivPermFin6 M), oddCharFin6 i := by
    have h1 := hsum_k (s6ActFin10 (sp4ZMod2EquivPermFin6 M) (evenToFin10 m))
    have h2 : part6Fin10 (s6ActFin10 (sp4ZMod2EquivPermFin6 M) (evenToFin10 m)) =
        s6ActPart (sp4ZMod2EquivPermFin6 M) (evenToPart6 m) := by
      simpa [evenToPart6, s6EvenAct] using evenToPart6_s6EvenAct (sp4ZMod2EquivPermFin6 M) m
    rw [h2] at h1; rw [s6EvenAct, ← h1]; unfold s6ActPart
    split_ifs <;> [rfl; exact sum_compl_oddCharFin6 _]
  obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := card_eq_three.mp (show (evenToPart6 m).card = 3 by
    rw [evenToPart6_eq_symm]; exact (partitionHalf6EquivEven.symm m).2.1)
  have hsum_m : ∑ i ∈ evenToPart6 m, oddCharFin6 i = m.1 := by
    rw [evenToPart6_eq_symm]; exact sum_partitionHalf6EquivEven_symm m
  have h1 : m.1 = oddCharFin6 a + oddCharFin6 b + oddCharFin6 c := by
    rw [← hsum_m, heq, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]),
      sum_singleton, add_assoc]
  change (s6EvenAct (sp4ZMod2EquivPermFin6 M) m).1 = sp4ZMod2Act M m.1
  rw [hsum_act, h1, sp4ZMod2Act_add3, sp4ZMod2Act_oddCharFin6, sp4ZMod2Act_oddCharFin6,
    sp4ZMod2Act_oddCharFin6, heq, image_insert, image_insert, image_singleton,
    sum_insert (by simp [(sp4ZMod2EquivPermFin6 M).injective.ne hab,
      (sp4ZMod2EquivPermFin6 M).injective.ne hac]),
    sum_insert (by simp [(sp4ZMod2EquivPermFin6 M).injective.ne hbc]), sum_singleton, add_assoc]

/-- Thomae Vandermonde product $P_{S}(x)$ and inversion sign $\varepsilon(\sigma, S)$. -/
@[expose] noncomputable def thomaePartPoly (S : Finset (Fin 6)) : MvPolynomial (Fin 6) ℚ :=
  ∏ i : Fin 6, ∏ j : Fin 6, if i < j ∧ (i ∈ S ↔ j ∈ S) then (X i - X j) else 1
/-- Inversion sign of a permutation $\sigma \in S_{6}$ on the Thomae polynomial of $S$. -/
@[expose] def thomaeInvSign (σ : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) : ℤ :=
  ∏ i : Fin 6, ∏ j : Fin 6, if i < j ∧ (i ∈ S ↔ j ∈ S) ∧ σ j < σ i then (-1 : ℤ) else 1
theorem thomaePartPoly_compl (S : Finset (Fin 6)) : thomaePartPoly Sᶜ = thomaePartPoly S := by
  unfold thomaePartPoly
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => by simp only [mem_compl, not_iff_not]
private lemma thomaePartPoly_ne_zero (S : Finset (Fin 6)) : thomaePartPoly S ≠ 0 := fun h0 => by
  have hev := congrArg (eval (fun i : Fin 6 => (i.val : ℚ))) h0
  rw [map_zero, thomaePartPoly, map_prod] at hev
  simp only [map_prod, apply_ite (eval _), map_sub, eval_X, map_one] at hev
  exact (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => by
    split_ifs with h
    · exact sub_ne_zero.mpr (Nat.cast_injective.ne (ne_of_lt h.1))
    · exact one_ne_zero) hev
theorem rename_thomaePartPoly (σ : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) :
    rename σ (thomaePartPoly S) = (thomaeInvSign σ S : ℚ) • thomaePartPoly (S.image σ) := by
  let U := univ.filter fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S)
  let V := univ.filter fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ (p.1 ∈ S.image σ ↔ p.2 ∈ S.image σ)
  have hmem (x : Fin 6) : σ x ∈ S.image σ ↔ x ∈ S :=
    ⟨fun h => by obtain ⟨y, hy, hyx⟩ := mem_image.mp h; exact σ.injective hyx ▸ hy,
      mem_image_of_mem σ⟩
  have hpoly (T : Finset (Fin 6)) : thomaePartPoly T =
      ∏ p ∈ univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ (p.1 ∈ T ↔ p.2 ∈ T)),
        (X p.1 - X p.2) := by rw [thomaePartPoly, ← prod_product', ← prod_filter]; rfl
  have hsign : (thomaeInvSign σ S : ℚ) = ∏ p ∈ U, if σ p.2 < σ p.1 then (-1 : ℚ) else 1 := by
    rw [thomaeInvSign, ← prod_product', univ_product_univ, Int.cast_prod,
      ← prod_subset (subset_univ U)]
    · exact prod_congr rfl fun p hp => by
        have hU := (mem_filter.mp hp).2; by_cases hlt : σ p.2 < σ p.1 <;> simp [hU.1, hU.2, hlt]
    · intro p _ hp; simp only [U, mem_filter, mem_univ, true_and] at hp
      simp [show ¬ (p.1 < p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S) ∧ σ p.2 < σ p.1) from fun h => hp ⟨h.1, h.2.1⟩]
  let f (p : Fin 6 × Fin 6) := if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  rw [hpoly S, hpoly (S.image σ), map_prod, hsign, Algebra.smul_def, map_prod]
  have hbij : ∏ p ∈ U, rename σ (X p.1 - X p.2) =
      ∏ p ∈ U, (algebraMap ℚ (MvPolynomial (Fin 6) ℚ) (if σ p.2 < σ p.1 then (-1 : ℚ) else 1)) *
        (X (f p).1 - X (f p).2) :=
    prod_congr rfl fun p hp => by
      have hne : σ p.1 ≠ σ p.2 := σ.injective.ne (ne_of_lt (mem_filter.mp hp).2.1)
      rw [map_sub, rename_X, rename_X]; dsimp only [f]
      rcases lt_or_gt_of_ne hne with h1 | h2
      · simp [h1, not_lt.mpr (le_of_lt h1)]
      · simp [h2, not_lt.mpr (le_of_lt h2)]
  change ∏ p ∈ U, rename σ (X p.1 - X p.2) =
    (∏ p ∈ U, algebraMap ℚ _ (if σ p.2 < σ p.1 then (-1 : ℚ) else 1)) * ∏ p ∈ V, (X p.1 - X p.2)
  rw [hbij, prod_mul_distrib]; congr 1
  refine prod_bij (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; have hU := (mem_filter.mp hp).2
    have hiff : σ p.1 ∈ S.image σ ↔ σ p.2 ∈ S.image σ := by rw [hmem, hmem]; exact hU.2
    dsimp only [f]; split_ifs with h1
    · exact mem_filter.mpr ⟨mem_univ _, h1, hiff⟩
    · exact mem_filter.mpr ⟨mem_univ _,
        lt_of_le_of_ne (not_lt.mp h1) (σ.injective.ne (ne_of_lt hU.1)).symm, hiff.symm⟩
  · intro p₁ hp₁ p₂ hp₂ hf
    have h1 := (mem_filter.mp hp₁).2.1; have h2 := (mem_filter.mp hp₂).2.1
    dsimp only [f] at hf; split_ifs at hf with c1 c2 c2
    · exact Prod.ext (σ.injective (congrArg Prod.fst hf)) (σ.injective (congrArg Prod.snd hf))
    · have := σ.injective (congrArg Prod.fst hf); have := σ.injective (congrArg Prod.snd hf); omega
    · have := σ.injective (congrArg Prod.fst hf); have := σ.injective (congrArg Prod.snd hf); omega
    · exact Prod.ext (σ.injective (congrArg Prod.snd hf)) (σ.injective (congrArg Prod.fst hf))
  · intro q hq; have hV := (mem_filter.mp hq).2
    have hiff : σ.symm q.1 ∈ S ↔ σ.symm q.2 ∈ S := by
      have h1 := hmem (σ.symm q.1); have h2 := hmem (σ.symm q.2)
      rw [Equiv.apply_symm_apply] at h1 h2; rw [← h1, ← h2]; exact hV.2
    rcases lt_or_gt_of_ne (σ.symm.injective.ne (ne_of_lt hV.1)) with h1 | h2
    · exact ⟨(σ.symm q.1, σ.symm q.2), mem_filter.mpr ⟨mem_univ _, h1, hiff⟩, by simp [f, hV.1]⟩
    · exact ⟨(σ.symm q.2, σ.symm q.1), mem_filter.mpr ⟨mem_univ _, h2, hiff.symm⟩,
        by simp [f, not_lt.mpr (le_of_lt hV.1)]⟩

/-- Signed Thomae quartic image, `thomaeEval`, and signed
$S_{6}$ / $\mathrm{Sp}_{4}(\mathbb{F}_{2})$ actions. -/
@[expose] noncomputable def thomaeQuartic (m : EvenThetaChar2) : MvPolynomial (Fin 6) ℚ :=
  (thomaeSign m : ℚ) • thomaePartPoly (evenToPart6 m)
/-- Thomae evaluation homomorphism sending $y_{m}$ to the Specht polynomial of $m$. -/
@[expose] noncomputable def thomaeEval : ThetaQuarticRing →ₐ[ℚ] MvPolynomial (Fin 6) ℚ :=
  aeval thomaeQuartic
@[simp] theorem thomaeEval_X (m : EvenThetaChar2) :
    thomaeEval (quarticVar m) = thomaeQuartic m := by simp [thomaeEval, quarticVar]
/-- Signed cocycle of $S_{6}$ acting on the quartic theta variables $y_{m}$. -/
@[expose] def s6QuarticSign (σ : Equiv.Perm (Fin 6)) (m : EvenThetaChar2) : ℤ :=
  thomaeSign m * thomaeSign (s6EvenAct σ m) * thomaeInvSign σ (evenToPart6 m)
/-- Signed action of $S_{6}$ by $\mathbb{Q}$-algebra endomorphisms of `ThetaQuarticRing`. -/
@[expose] noncomputable def s6QuarticAct (σ : Equiv.Perm (Fin 6)) :
    ThetaQuarticRing →ₐ[ℚ] ThetaQuarticRing :=
  aeval fun m => (s6QuarticSign σ m : ℚ) • quarticVar (s6EvenAct σ m)
/-- Action of $\mathrm{Sp}_{4}(\mathbb{F}_{2})$ on `ThetaQuarticRing` via $S_{6}$. -/
@[expose] noncomputable def sp4QuarticAct (M : symplecticGroup (Fin 2) (ZMod 2)) :
    ThetaQuarticRing →ₐ[ℚ] ThetaQuarticRing := s6QuarticAct (sp4ZMod2EquivPermFin6 M)

/-- Exact $S_{6}$-equivariance of the Thomae–Specht homomorphism. -/
theorem thomaeEval_s6QuarticAct (σ : Equiv.Perm (Fin 6)) (P : ThetaQuarticRing) :
    thomaeEval (s6QuarticAct σ P) = rename σ (thomaeEval P) := by
  refine AlgHom.congr_fun (algHom_ext (f := thomaeEval.comp (s6QuarticAct σ))
    (g := (rename σ).comp thomaeEval) fun m => ?_) P
  simp only [AlgHom.comp_apply, s6QuarticAct, aeval_X, map_smul, thomaeEval_X,
    show thomaeEval (X m) = thomaeQuartic m from by simp [thomaeEval],
    thomaeQuartic, rename_thomaePartPoly, evenToPart6_s6EvenAct, smul_smul]
  have hP : thomaePartPoly (s6ActPart σ (evenToPart6 m)) =
      thomaePartPoly ((evenToPart6 m).image σ) := by
    unfold s6ActPart; split_ifs <;> [rfl; exact thomaePartPoly_compl _]
  rw [hP]; congr 1; simp only [s6QuarticSign, Int.cast_mul]
  have hsq : (thomaeSign (s6EvenAct σ m) : ℚ) ^ 2 = 1 := by exact_mod_cast thomaeSign_sq _
  calc _ = (thomaeSign m : ℚ) * (thomaeInvSign σ (evenToPart6 m) : ℚ) *
        (thomaeSign (s6EvenAct σ m) : ℚ) ^ 2 := by ring
    _ = _ := by rw [hsq, mul_one]
theorem s6EvenAct_mul (σ τ : Equiv.Perm (Fin 6)) (m : EvenThetaChar2) :
    s6EvenAct (σ * τ) m = s6EvenAct σ (s6EvenAct τ m) := by
  have h1 := s6EvenAct_eq_sp4ToPermEven (sp4ZMod2EquivPermFin6.symm (σ * τ)) m
  have h2 := s6EvenAct_eq_sp4ToPermEven (sp4ZMod2EquivPermFin6.symm σ) (s6EvenAct τ m)
  have h3 := s6EvenAct_eq_sp4ToPermEven (sp4ZMod2EquivPermFin6.symm τ) m
  rw [MulEquiv.apply_symm_apply] at h1 h2 h3; rw [h1, h2, h3, map_mul, map_mul]; rfl
theorem s6QuarticSign_mul (σ τ : Equiv.Perm (Fin 6)) (m : EvenThetaChar2) :
    s6QuarticSign (σ * τ) m = s6QuarticSign σ (s6EvenAct τ m) * s6QuarticSign τ m := by
  have h1 := thomaeEval_s6QuarticAct (σ * τ) (quarticVar m)
  have h2 := thomaeEval_s6QuarticAct σ (s6QuarticAct τ (quarticVar m))
  have h3 := thomaeEval_s6QuarticAct τ (quarticVar m)
  rw [show rename (σ * τ) (thomaeEval (quarticVar m)) =
      rename σ (rename τ (thomaeEval (quarticVar m))) from by rw [rename_rename]; rfl,
    ← h3, ← h2] at h1
  simp only [s6QuarticAct, quarticVar, aeval_X, map_smul, s6EvenAct_mul, smul_smul,
    show ∀ x, thomaeEval (X x) = thomaeQuartic x from fun _ => by simp [thomaeEval],
    thomaeQuartic] at h1
  have hsub : ((s6QuarticSign (σ * τ) m : ℚ) * (thomaeSign (s6EvenAct σ (s6EvenAct τ m)) : ℚ) -
      (s6QuarticSign τ m : ℚ) * (s6QuarticSign σ (s6EvenAct τ m) : ℚ) *
        (thomaeSign (s6EvenAct σ (s6EvenAct τ m)) : ℚ)) •
      thomaePartPoly (evenToPart6 (s6EvenAct σ (s6EvenAct τ m))) = 0 := by
    rw [sub_smul, h1, sub_self]
  have hq := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (thomaePartPoly_ne_zero _))
  have hts : (thomaeSign (s6EvenAct σ (s6EvenAct τ m)) : ℚ) ≠ 0 := by
    unfold thomaeSign; split_ifs <;> norm_num
  exact_mod_cast mul_right_cancel₀ hts (by linarith : (s6QuarticSign (σ * τ) m : ℚ) *
    (thomaeSign (s6EvenAct σ (s6EvenAct τ m)) : ℚ) =
      ((s6QuarticSign σ (s6EvenAct τ m) : ℚ) * (s6QuarticSign τ m : ℚ)) *
        (thomaeSign (s6EvenAct σ (s6EvenAct τ m)) : ℚ))
theorem s6QuarticAct_mul (σ τ : Equiv.Perm (Fin 6)) (P : ThetaQuarticRing) :
    s6QuarticAct (σ * τ) P = s6QuarticAct σ (s6QuarticAct τ P) :=
  AlgHom.congr_fun (algHom_ext (f := s6QuarticAct (σ * τ))
    (g := (s6QuarticAct σ).comp (s6QuarticAct τ)) fun m => by
      simp only [AlgHom.comp_apply, s6QuarticAct, quarticVar, aeval_X, map_smul,
        s6EvenAct_mul, s6QuarticSign_mul, smul_smul, Int.cast_mul, mul_comm]) P
@[simp] theorem s6QuarticAct_one (P : ThetaQuarticRing) : s6QuarticAct 1 P = P :=
  AlgHom.congr_fun (algHom_ext (f := s6QuarticAct 1) (g := AlgHom.id ℚ _) fun m => by
    have hm : s6EvenAct 1 m = m := by have h := s6EvenAct_eq_sp4ToPermEven 1 m; simpa using h
    have hs : s6QuarticSign 1 m = 1 := by
      unfold s6QuarticSign thomaeInvSign; rw [hm]
      have h1 : (∏ i : Fin 6, ∏ j : Fin 6,
          if i < j ∧ (i ∈ evenToPart6 m ↔ j ∈ evenToPart6 m) ∧ (1 : Equiv.Perm (Fin 6)) j <
            (1 : Equiv.Perm (Fin 6)) i then (-1 : ℤ) else 1) = 1 :=
        prod_eq_one fun i _ => prod_eq_one fun j _ => by
          simp [show ¬ (i < j ∧ (i ∈ evenToPart6 m ↔ j ∈ evenToPart6 m) ∧ j < i) from
            fun ⟨h1, _, h2⟩ => lt_asymm h1 h2]
      rw [h1, mul_one, ← sq, thomaeSign_sq]
    simp [s6QuarticAct, quarticVar, hm, hs]) P

/-- The $5$ generating formal Riemann quartic theta relations and their ideals. -/
@[expose] noncomputable def riemannRelQuartic : Fin 5 → ThetaQuarticRing
  | 0 => quarticVar (evenFin10 1) - quarticVar (evenFin10 2) + quarticVar (evenFin10 4) -
      quarticVar (evenFin10 6)
  | 1 => quarticVar (evenFin10 0) - quarticVar (evenFin10 3) - quarticVar (evenFin10 4) -
      quarticVar (evenFin10 7)
  | 2 => -quarticVar (evenFin10 2) + quarticVar (evenFin10 3) + quarticVar (evenFin10 4) -
      quarticVar (evenFin10 8)
  | 3 => quarticVar (evenFin10 0) - quarticVar (evenFin10 1) - quarticVar (evenFin10 4) -
      quarticVar (evenFin10 9)
  | 4 => quarticVar (evenFin10 2) - quarticVar (evenFin10 3) + quarticVar (evenFin10 9) -
      quarticVar (evenFin10 5)
/-- Ideal in `ThetaQuarticRing` generated by the five linear Riemann theta relations. -/
@[expose] noncomputable def riemannQuarticIdeal : Ideal ThetaQuarticRing :=
  Ideal.span (Set.range riemannRelQuartic)
/-- Ideal in `ThetaCoordRing` generated by the quartic Riemann theta relations. -/
@[expose] noncomputable def riemannThetaIdeal : Ideal ThetaCoordRing :=
  Ideal.map quarticLift riemannQuarticIdeal
theorem thomaeEval_riemannRelQuartic (i : Fin 5) : thomaeEval (riemannRelQuartic i) = 0 := by
  have hq (k : Fin 10) : thomaeQuartic (evenFin10 k) =
      (thomaeSign (evenFin10 k) : ℚ) • thomaePartPoly (part6Fin10 k) := by
    simp [thomaeQuartic, evenToPart6]
  fin_cases i <;>
    (simp only [riemannRelQuartic, map_sub, map_add, map_neg, thomaeEval_X, hq]
     simp only [thomaePartPoly, thomaeSign, evenFin10, ev1111, part6Fin10, Fin.prod_univ_six]
     norm_num; ring)
theorem thomaeEval_eq_zero_of_mem_riemannQuarticIdeal {P : ThetaQuarticRing}
    (hP : P ∈ riemannQuarticIdeal) : thomaeEval P = 0 := by
  refine Submodule.span_induction (p := fun Q _ => thomaeEval Q = 0) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨i, rfl⟩; exact thomaeEval_riemannRelQuartic i
  · exact map_zero _
  · intro _ _ _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro _ _ _ ha; rw [smul_eq_mul, map_mul, ha, mul_zero]

/-- A linear form $\sum_{m} c_{m} y_{m}$ lies in `riemannQuarticIdeal` iff it vanishes under
`thomaeEval`. -/
theorem linear_mem_riemannQuarticIdeal_iff (c : EvenThetaChar2 → ℚ) :
    (∑ m : EvenThetaChar2, c m • quarticVar m) ∈ riemannQuarticIdeal ↔
      thomaeEval (∑ m : EvenThetaChar2, c m • quarticVar m) = 0 := by
  refine ⟨thomaeEval_eq_zero_of_mem_riemannQuarticIdeal, fun h0 => ?_⟩
  let ck (k : Fin 10) : ℚ := c (evenFin10 k)
  let w0 := ck 0 + ck 7 + ck 9 + ck 5; let w1 := ck 1 + ck 6 - ck 9 - ck 5
  let w2 := ck 2 - ck 6 - ck 8 + ck 5; let w3 := ck 3 - ck 7 + ck 8 - ck 5
  let w4 := ck 4 + ck 6 - ck 7 + ck 8 - ck 9 - ck 5
  let rem : ThetaQuarticRing := w0 • quarticVar (evenFin10 0) + w1 • quarticVar (evenFin10 1) +
    w2 • quarticVar (evenFin10 2) + w3 • quarticVar (evenFin10 3) + w4 • quarticVar (evenFin10 4)
  have hdecomp : (∑ m : EvenThetaChar2, c m • quarticVar m) - rem =
      (-ck 6) • riemannRelQuartic 0 + (-ck 7) • riemannRelQuartic 1 +
      (-ck 8) • riemannRelQuartic 2 + (-(ck 9 + ck 5)) • riemannRelQuartic 3 +
      (-ck 5) • riemannRelQuartic 4 := by
    rw [← Equiv.sum_comp evenFin10Equiv]
    simp only [sum_fin10, evenFin10Equiv, Equiv.coe_fn_mk, rem, w0, w1, w2, w3, w4, ck,
      riemannRelQuartic, smul_sub, smul_add, smul_neg, neg_smul, add_smul, sub_smul]; ring
  have hgen (q : ℚ) (i : Fin 5) : q • riemannRelQuartic i ∈ riemannQuarticIdeal := by
    rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  have hdiff_mem : (∑ m : EvenThetaChar2, c m • quarticVar m) - rem ∈ riemannQuarticIdeal := by
    rw [hdecomp]; exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (hgen _ 0) (hgen _ 1)) (hgen _ 2)) (hgen _ 3)) (hgen _ 4)
  have hrem0 : thomaeEval rem = 0 := by
    have hs := thomaeEval_eq_zero_of_mem_riemannQuarticIdeal hdiff_mem
    rw [map_sub, h0, zero_sub, neg_eq_zero] at hs; exact hs
  have hts : thomaeSign (evenFin10 0) = 1 ∧ thomaeSign (evenFin10 1) = 1 ∧
      thomaeSign (evenFin10 2) = 1 ∧ thomaeSign (evenFin10 3) = 1 ∧
      thomaeSign (evenFin10 4) = 1 := by decide
  have hpt (p : Fin 6 → ℚ) :
      w0 * eval p (thomaePartPoly (part6Fin10 0)) + w1 * eval p (thomaePartPoly (part6Fin10 1)) +
      w2 * eval p (thomaePartPoly (part6Fin10 2)) + w3 * eval p (thomaePartPoly (part6Fin10 3)) +
      w4 * eval p (thomaePartPoly (part6Fin10 4)) = 0 := by
    have hp := congrArg (eval p) hrem0; rw [map_zero] at hp
    simp only [rem, map_add, map_smul, thomaeEval_X, thomaeQuartic, evenToPart6,
      evenToFin10_evenFin10, hts.1, hts.2.1, hts.2.2.1, hts.2.2.2.1, hts.2.2.2.2] at hp
    simpa only [Algebra.smul_def, map_mul, ← C_eq_algebraMap, eval_C, Int.cast_one, one_mul]
      using hp
  have h0e := hpt ![0, 1, 0, 2, 2, 1]; have h1e := hpt ![0, 1, 2, 0, 2, 1]
  have h2e := hpt ![0, 1, 2, 0, 1, 2]; have h3e := hpt ![0, 1, 0, 2, 1, 2]
  have h4e := hpt ![0, 0, 1, 2, 1, 2]
  simp only [thomaePartPoly, part6Fin10, Fin.prod_univ_six] at h0e h1e h2e h3e h4e
  norm_num at h0e h1e h2e h3e h4e
  have hrem_zero : rem = 0 := by
    have hw : w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0 ∧ w4 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    simp [rem, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2]
  rwa [hrem_zero, sub_zero] at hdiff_mem

/-- The formal Riemann quartic ideal is invariant under $\mathrm{Sp}_{4}(\mathbb{F}_{2})$. -/
theorem sp4QuarticAct_mem_riemannQuarticIdeal (M : symplecticGroup (Fin 2) (ZMod 2))
    {P : ThetaQuarticRing} (hP : P ∈ riemannQuarticIdeal) :
    sp4QuarticAct M P ∈ riemannQuarticIdeal := by
  have hlin4 (s₁ s₂ s₃ s₄ : ℚ) (a b c d : EvenThetaChar2) :
      s₁ • quarticVar a + s₂ • quarticVar b + s₃ • quarticVar c + s₄ • quarticVar d =
        ∑ m : EvenThetaChar2, ((if m = a then s₁ else 0) + (if m = b then s₂ else 0) +
          (if m = c then s₃ else 0) + (if m = d then s₄ else 0)) • quarticVar m := by
    simp only [add_smul, ite_smul, zero_smul, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  refine Submodule.span_induction (p := fun Q _ => sp4QuarticAct M Q ∈ riemannQuarticIdeal)
    ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨i, rfl⟩
    have hvan : thomaeEval (sp4QuarticAct M (riemannRelQuartic i)) = 0 := by
      rw [sp4QuarticAct, thomaeEval_s6QuarticAct, thomaeEval_riemannRelQuartic, map_zero]
    have hform : ∃ c : EvenThetaChar2 → ℚ,
        sp4QuarticAct M (riemannRelQuartic i) = ∑ m : EvenThetaChar2, c m • quarticVar m := by
      fin_cases i <;>
        (simp only [riemannRelQuartic, sp4QuarticAct, s6QuarticAct, quarticVar, map_add, map_neg,
          aeval_X, sub_eq_add_neg, ← neg_smul]; exact ⟨_, hlin4 _ _ _ _ _ _ _ _⟩)
    obtain ⟨c, hc⟩ := hform; rw [hc, linear_mem_riemannQuarticIdeal_iff, ← hc]; exact hvan
  · rw [map_zero]; exact Ideal.zero_mem _
  · intro _ _ _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
  · intro _ _ _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha

/-! ### Section 3: Igusa Symmetric Generators $\psi_{4}, \psi_{6}, \chi_{10}, \chi_{12}$ -/

/-- Even-characteristic indices (`Fin 10`) and Igusa signs (`±1`) for the $15$ synthemes. -/
@[expose] def synthemeQuadData : Fin 15 → Fin 4 → Fin 10 × ℤ
  | 0 => ![(2, 1), (1, 1), (3, 1), (0, 1)]     | 1 => ![(4, 1), (1, -1), (3, -1), (5, 1)]
  | 2 => ![(4, -1), (2, -1), (0, -1), (5, -1)] | 3 => ![(9, -1), (8, -1), (3, -1), (0, -1)]
  | 4 => ![(7, -1), (8, 1), (3, 1), (5, -1)]   | 5 => ![(7, 1), (9, 1), (0, 1), (5, 1)]
  | 6 => ![(9, 1), (8, 1), (2, -1), (1, -1)]   | 7 => ![(6, -1), (8, -1), (2, 1), (5, 1)]
  | 8 => ![(6, 1), (9, -1), (1, 1), (5, -1)]   | 9 => ![(7, 1), (8, -1), (4, -1), (1, 1)]
  | 10 => ![(6, 1), (8, 1), (4, 1), (0, 1)]    | 11 => ![(6, -1), (7, -1), (1, -1), (0, -1)]
  | 12 => ![(7, -1), (9, -1), (4, 1), (2, 1)]  | 13 => ![(6, -1), (9, 1), (4, -1), (3, 1)]
  | 14 => ![(6, 1), (7, 1), (2, -1), (3, -1)]

/-- Even Göpel tetrad, syzygetic triples, and Igusa signs for the $i$-th syntheme. -/
@[expose] def evenGopelFin10 (i : Fin 15) : Finset (Fin 10) :=
  {(synthemeQuadData i 0).1, (synthemeQuadData i 1).1,
    (synthemeQuadData i 2).1, (synthemeQuadData i 3).1}
/-- Syzygetic triple of even characteristics obtained by deleting entry $j$ from Göpel $i$. -/
@[expose] def syzTripleFin10 (i : Fin 15) (j : Fin 4) : Finset (Fin 10) :=
  (evenGopelFin10 i).erase (synthemeQuadData i j).1
/-- Product of the remaining three syntheme signs for syzygetic triple $(i, j)$. -/
@[expose] def syzTripleSignFin10 (i : Fin 15) (j : Fin 4) : ℤ :=
  ∏ t ∈ (univ : Finset (Fin 4)).erase j, (synthemeQuadData i t).2
private lemma prod_syzTripleFin10 {R : Type*} [CommMonoid R] (f : Fin 10 → R)
    (i : Fin 15) (j : Fin 4) :
    ∏ k ∈ syzTripleFin10 i j, f k =
      ∏ t : Fin 4, if t ≠ j then f (synthemeQuadData i t).1 else 1 := by
  have hinj : Function.Injective (fun t : Fin 4 => (synthemeQuadData i t).1) :=
    (by decide : ∀ i' : Fin 15, ∀ t₁ t₂ : Fin 4,
      (synthemeQuadData i' t₁).1 = (synthemeQuadData i' t₂).1 → t₁ = t₂) i
  have himg : syzTripleFin10 i j =
      ((univ : Finset (Fin 4)).erase j).image (fun t => (synthemeQuadData i t).1) := by
    ext x; simp only [syzTripleFin10, evenGopelFin10, mem_erase, mem_insert, mem_singleton,
      mem_image, mem_univ, and_true]
    exact ⟨fun ⟨hne, h⟩ => by
        rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, fun h' => hne (by subst h'; rfl), rfl⟩,
      fun ⟨t, htj, hx⟩ => ⟨by subst hx; exact fun h => htj (hinj h), by
        subst hx; fin_cases t <;> simp⟩⟩
  rw [himg, prod_image (fun _ _ _ _ h => hinj h), ← prod_filter]; congr 1; ext t; simp [ne_comm]
private lemma syzTripleSignFin10_eq (i : Fin 15) (j : Fin 4) :
    syzTripleSignFin10 i j = ∏ t : Fin 4, if t ≠ j then (synthemeQuadData i t).2 else 1 := by
  rw [syzTripleSignFin10, ← prod_filter]; congr 1; ext t; simp [ne_comm]

/-- Quartic and theta-coordinate Igusa generators $(\psi_{4}, \psi_{6}, \chi_{10}, \chi_{12})$. -/
@[expose] noncomputable def igusaPsi4Q : ThetaQuarticRing :=
  (1 / 4 : ℚ) • ∑ m : EvenThetaChar2, quarticVar m ^ 2
/-- Quartic theta polynomial representing Igusa's weight-$6$ Eisenstein series $\psi_{6}$. -/
@[expose] noncomputable def igusaPsi6Q : ThetaQuarticRing :=
  (1 / 4 : ℚ) • ∑ i : Fin 15, ∑ j : Fin 4,
    (syzTripleSignFin10 i j : ℚ) • ∏ k ∈ syzTripleFin10 i j, quarticVar (evenFin10 k)
/-- Quartic theta polynomial representing the square $\chi_{10}^{2}$ of weight $20$. -/
@[expose] noncomputable def igusaChi10SqQ : ThetaQuarticRing :=
  (1 / (2 ^ 28 : ℚ)) • ∏ m : EvenThetaChar2, quarticVar m
/-- Quartic theta polynomial representing Igusa's weight-$12$ cusp form $\chi_{12}$. -/
@[expose] noncomputable def igusaChi12Q : ThetaQuarticRing :=
  (1 / ((2 ^ 17 : ℚ) * 3)) • ∑ i : Fin 15,
    ∏ k : Fin 10, if k ∉ evenGopelFin10 i then quarticVar (evenFin10 k) else 1
/-- Igusa's weight-$4$ Siegel Eisenstein series $\psi_{4}$ in theta coordinates. -/
@[expose] noncomputable def igusaPsi4 : ThetaCoordRing :=
  (1 / 4 : ℚ) • ∑ m : EvenThetaChar2, thetaVar m ^ 8
/-- Igusa's weight-$6$ Siegel Eisenstein series $\psi_{6}$ in theta coordinates. -/
@[expose] noncomputable def igusaPsi6 : ThetaCoordRing := quarticLift igusaPsi6Q
/-- Igusa's weight-$10$ Siegel cusp form $\chi_{10}$ in theta coordinates. -/
@[expose] noncomputable def igusaChi10 : ThetaCoordRing :=
  -(1 / (2 ^ 14 : ℚ)) • ∏ m : EvenThetaChar2, thetaVar m ^ 2
/-- Igusa's weight-$12$ Siegel cusp form $\chi_{12}$ in theta coordinates. -/
@[expose] noncomputable def igusaChi12 : ThetaCoordRing := quarticLift igusaChi12Q
/-- The four even-weight Igusa generators $(\psi_{4}, \psi_{6}, \chi_{10}, \chi_{12})$. -/
@[expose] noncomputable def igusaGenerators : Fin 4 → ThetaCoordRing :=
  ![igusaPsi4, igusaPsi6, igusaChi10, igusaChi12]
/-- Modular weights $(4, 6, 10, 12)$ of the four even-weight Igusa generators. -/
@[expose] def igusaWeights : Fin 4 → ℕ := ![4, 6, 10, 12]

/-- Exact match between `evenGopelFin10 i` and `synthemeToEvenGopel (synthemeFin15 i)`. -/
theorem evenGopelFin10_image_eq (i : Fin 15) :
    (evenGopelFin10 i).image (fun k => (evenFin10 k).1) =
      synthemeToEvenGopel (synthemeFin15 i) := by
  have hP := mem_synthemes6.mp (mem_image_of_mem synthemeFin15 (mem_univ i))
  ext x; rw [mem_synthemeToEvenGopel_of_isSyntheme hP, mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩; refine ⟨(evenFin10 k).2, part6Fin10 k, ?_⟩
    exact (by intro j; fin_cases j <;> decide : ∀ j : Fin 15, ∀ t ∈ evenGopelFin10 j,
      (part6Fin10 t).card = 3 ∧ (∀ e ∈ synthemeFin15 j, (part6Fin10 t ∩ e).card = 1) ∧
        ∑ u ∈ part6Fin10 t, oddCharFin6 u = (evenFin10 t).1) i k hk
  · rintro ⟨_, S, hSc, hSi, rfl⟩
    let S' : Finset (Fin 6) := if (0 : Fin 6) ∈ S then S else Sᶜ
    have hS'mem : S' ∈ partitionHalf6Finset := by
      dsimp only [S']; split_ifs with h0
      · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, h0⟩
      · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          by rw [card_compl, Fintype.card_fin, hSc]⟩, mem_compl.mpr h0⟩
    have hS'inter : ∀ e ∈ synthemeFin15 i, (S' ∩ e).card = 1 := fun e he => by
      dsimp only [S']; split_ifs
      · exact hSi e he
      · have htot := card_inter_add_card_sdiff e S
        rw [inter_comm, hSi e he, sdiff_eq_inter_compl, inter_comm, hP.2.1 e he] at htot; omega
    have hS'sum : ∑ u ∈ S', oddCharFin6 u = ∑ u ∈ S, oddCharFin6 u := by
      dsimp only [S']; split_ifs <;> [rfl; exact sum_compl_oddCharFin6 S]
    obtain ⟨k, hk, hkeq⟩ := (by intro j; fin_cases j <;> decide :
      ∀ j : Fin 15, ∀ T ∈ partitionHalf6Finset, (∀ e ∈ synthemeFin15 j, (T ∩ e).card = 1) →
        ∃ k ∈ evenGopelFin10 j, (evenFin10 k).1 = ∑ u ∈ T, oddCharFin6 u) i S' hS'mem hS'inter
    exact ⟨k, hk, hkeq.trans hS'sum⟩

@[simp] theorem quarticLift_igusaPsi4Q : quarticLift igusaPsi4Q = igusaPsi4 := by
  simp only [igusaPsi4Q, igusaPsi4, map_smul, map_sum, map_pow, quarticLift_X, ← pow_mul]
@[simp] theorem quarticLift_igusaPsi6Q : quarticLift igusaPsi6Q = igusaPsi6 := rfl
@[simp] theorem quarticLift_igusaChi10SqQ : quarticLift igusaChi10SqQ = igusaChi10 ^ 2 := by
  simp only [igusaChi10SqQ, igusaChi10, map_smul, map_prod, quarticLift_X, smul_pow, neg_sq,
    prod_pow, ← pow_mul]; congr 1; norm_num
@[simp] theorem quarticLift_igusaChi12Q : quarticLift igusaChi12Q = igusaChi12 := rfl

private lemma isHomogeneous_smul_rat {d : ℕ} (c : ℚ) {P : ThetaQuarticRing}
    (hP : P.IsHomogeneous d) : (c • P).IsHomogeneous d := by
  rw [Algebra.smul_def, ← C_eq_algebraMap]
  simpa only [zero_add] using (isHomogeneous_C EvenThetaChar2 c).mul hP
theorem igusaPsi4_isThetaWeight : IsThetaWeight 4 igusaPsi4 := by
  rw [← quarticLift_igusaPsi4Q]
  exact quarticLift_isThetaWeight (d := 2) (isHomogeneous_smul_rat _
    (IsHomogeneous.sum _ _ 2 fun m _ => (isHomogeneous_X ℚ m).pow 2))
theorem igusaPsi6_isThetaWeight : IsThetaWeight 6 igusaPsi6 := by
  rw [← quarticLift_igusaPsi6Q]; refine quarticLift_isThetaWeight (d := 3) ?_
  have hcard3 : ∀ i : Fin 15, ∀ j : Fin 4, (syzTripleFin10 i j).card = 3 := by decide
  refine isHomogeneous_smul_rat _ (IsHomogeneous.sum _ _ 3 fun i _ =>
    IsHomogeneous.sum _ _ 3 fun j _ => isHomogeneous_smul_rat _ ?_)
  have hp : (∏ k ∈ syzTripleFin10 i j, quarticVar (evenFin10 k)).IsHomogeneous
      (∑ _k ∈ syzTripleFin10 i j, 1) := IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X ℚ _
  rwa [sum_const, smul_eq_mul, mul_one, hcard3 i j] at hp
theorem igusaChi10_isThetaWeight : IsThetaWeight 10 igusaChi10 := by
  rw [igusaChi10]; refine isThetaWeight_smul _ ?_; rw [IsThetaWeight]
  have hp : (∏ m : EvenThetaChar2, thetaVar m ^ 2).IsHomogeneous (∑ _m : EvenThetaChar2, 2) :=
    IsHomogeneous.prod _ _ _ fun m _ => (isHomogeneous_X ℚ m).pow 2
  rwa [show ∑ _m : EvenThetaChar2, 2 = 2 * 10 by
    rw [sum_const, card_univ, card_evenThetaChar2]; rfl] at hp
theorem igusaChi12_isThetaWeight : IsThetaWeight 12 igusaChi12 := by
  rw [← quarticLift_igusaChi12Q]; refine quarticLift_isThetaWeight (d := 6) ?_
  have hcard6 : ∀ i : Fin 15, (∑ k : Fin 10, if k ∉ evenGopelFin10 i then (1 : ℕ) else 0) = 6 :=
    by decide
  refine isHomogeneous_smul_rat _ (IsHomogeneous.sum _ _ 6 fun i _ => ?_)
  have hp : (∏ k : Fin 10,
      if k ∉ evenGopelFin10 i then quarticVar (evenFin10 k) else 1).IsHomogeneous
      (∑ k : Fin 10, if k ∉ evenGopelFin10 i then 1 else 0) :=
    IsHomogeneous.prod _ _ _ fun _ _ => by
      split_ifs
      · exact isHomogeneous_one EvenThetaChar2 ℚ
      · exact isHomogeneous_X ℚ _
  rwa [hcard6 i] at hp

/-- $\theta_{(1,1;1,1)}^{2}$ divides $\chi_{10}$, while $\theta_{(1,1;1,1)}^{3}$ does not. -/
theorem thetaVar_ev1111_sq_dvd_igusaChi10 : thetaVar ev1111 ^ 2 ∣ igusaChi10 :=
  ⟨-(1 / (2 ^ 14 : ℚ)) • ∏ m ∈ (univ : Finset EvenThetaChar2).erase ev1111, thetaVar m ^ 2,
    by rw [igusaChi10, mul_smul_comm, ← mul_prod_erase univ (fun m => thetaVar m ^ 2) (mem_univ _)]⟩

theorem not_thetaVar_ev1111_cube_dvd_igusaChi10 : ¬ thetaVar ev1111 ^ 3 ∣ igusaChi10 := by
  rintro ⟨Q, hQ⟩
  let φ : ThetaCoordRing →ₐ[ℚ] MvPolynomial Unit ℚ := aeval fun m => if m = ev1111 then X () else 1
  have hφ := congrArg φ hQ
  have hprod : φ (∏ m : EvenThetaChar2, thetaVar m ^ 2) = X () ^ 2 := by
    rw [map_prod, prod_eq_single ev1111]
    · simp [φ, thetaVar]
    · intro m _ hm; simp [φ, thetaVar, hm]
    · exact fun h => absurd (mem_univ _) h
  rw [igusaChi10, map_smul, hprod, map_mul, map_pow,
    show φ (thetaVar ev1111) = X () by simp [φ, thetaVar]] at hφ
  have hcoeff := congrArg (fun P : MvPolynomial Unit ℚ => P.coeff (Finsupp.single () 2)) hφ
  have hnot : ¬ Finsupp.single () 3 ≤ Finsupp.single () 2 := fun h => by have := h (); simp at this
  rw [coeff_smul, X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial_mul']
    at hcoeff
  simp only [↓reduceIte, hnot, smul_eq_mul, mul_one] at hcoeff; norm_num at hcoeff

/-! #### Strict $\mathrm{Sp}_{4}(\mathbb{F}_{2})$-Invariance, Cusp, and $H_{1}$ Restriction -/

private def s6Gen : Bool → Equiv.Perm (Fin 6)
  | false => Equiv.swap (0 : Fin 6) 1 | true => Equiv.addRight (1 : Fin 6)
private def s6GenAct : Bool → Fin 10 → Fin 10
  | false => ![2, 3, 0, 1, 5, 4, 6, 7, 8, 9] | true => ![9, 7, 2, 4, 1, 8, 5, 0, 6, 3]
private def s6GenActInv : Bool → Fin 10 → Fin 10
  | false => ![2, 3, 0, 1, 5, 4, 6, 7, 8, 9] | true => ![7, 4, 2, 9, 3, 6, 8, 1, 5, 0]
private def s6GenSign : Bool → Fin 10 → ℤ
  | false => ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1] | true => ![-1, -1, 1, 1, 1, -1, -1, -1, 1, -1]
private def s6GenGopel : Bool → Fin 15 → Fin 15
  | false => ![0, 1, 2, 6, 9, 12, 3, 10, 13, 4, 7, 14, 5, 8, 11]
  | true => ![12, 9, 6, 13, 10, 3, 14, 7, 4, 11, 8, 5, 0, 1, 2]

private lemma s6GenAct_eq (b : Bool) (x : Fin 10) : s6ActFin10 (s6Gen b) x = s6GenAct b x := by
  cases b <;> fin_cases x <;> decide
private lemma s6GenSign_eq (b : Bool) (x : Fin 10) :
    s6QuarticSign (s6Gen b) (evenFin10 x) = s6GenSign b x := by cases b <;> fin_cases x <;> decide
private lemma s6GenAct_leftInv (b : Bool) (x : Fin 10) : s6GenActInv b (s6GenAct b x) = x := by
  cases b <;> fin_cases x <;> decide
private lemma s6GenAct_rightInv (b : Bool) (x : Fin 10) : s6GenAct b (s6GenActInv b x) = x := by
  cases b <;> fin_cases x <;> decide

private lemma s6QuarticAct_gen_X (b : Bool) (x : Fin 10) :
    s6QuarticAct (s6Gen b) (quarticVar (evenFin10 x)) =
      (s6GenSign b x : ℚ) • quarticVar (evenFin10 (s6GenAct b x)) := by
  simp only [s6QuarticAct, quarticVar, aeval_X, s6EvenAct, evenToFin10_evenFin10,
    s6GenAct_eq, s6GenSign_eq]

private lemma sp4QuarticAct_invariant_of_gens (P : ThetaQuarticRing)
    (hgen : ∀ b : Bool, s6QuarticAct (s6Gen b) P = P)
    (M : symplecticGroup (Fin 2) (ZMod 2)) : sp4QuarticAct M P = P := by
  have hmul : ∀ σ τ, s6QuarticAct σ P = P → s6QuarticAct τ P = P →
      s6QuarticAct (σ * τ) P = P := fun σ τ hσ hτ => by rw [s6QuarticAct_mul, hτ, hσ]
  let c := s6Gen true; let c5 := Equiv.addRight (5 : Fin 6)
  have hs := hgen false; have hc := hgen true
  have hc5 : s6QuarticAct c5 P = P := by
    rw [show c5 = c * c * c * c * c by decide]
    exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ hc hc) hc) hc) hc
  have hconj (a b : Fin 6) (h : s6QuarticAct (Equiv.swap a b) P = P) :
      s6QuarticAct (Equiv.swap (a + 1) (b + 1)) P = P := by
    rw [show Equiv.swap (a + 1) (b + 1) = c * Equiv.swap a b * c5 by
      fin_cases a <;> fin_cases b <;> decide]
    exact hmul _ _ (hmul _ _ hc h) hc5
  have hstep (a b : Fin 6) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
      (h0a : s6QuarticAct (Equiv.swap 0 a) P = P) (h' : s6QuarticAct (Equiv.swap a b) P = P) :
      s6QuarticAct (Equiv.swap 0 b) P = P := by
    rw [show Equiv.swap 0 b = Equiv.swap a b * Equiv.swap 0 a * Equiv.swap a b by
      revert ha hb hab; fin_cases a <;> fin_cases b <;> decide]
    exact hmul _ _ (hmul _ _ h' h0a) h'
  have ha12 := hconj 0 1 hs; have ha23 := hconj 1 2 ha12
  have ha34 := hconj 2 3 ha23; have ha45 := hconj 3 4 ha34
  have h02 := hstep 1 2 (by decide) (by decide) (by decide) hs ha12
  have h03 := hstep 2 3 (by decide) (by decide) (by decide) h02 ha23
  have h04 := hstep 3 4 (by decide) (by decide) (by decide) h03 ha34
  have h05 := hstep 4 5 (by decide) (by decide) (by decide) h04 ha45
  have h0 (k : Fin 6) : s6QuarticAct (Equiv.swap (0 : Fin 6) k) P = P := match k with
    | 0 => by rw [Equiv.swap_self]; exact s6QuarticAct_one P
    | 1 => hs | 2 => h02 | 3 => h03 | 4 => h04 | 5 => h05
  suffices hall : ∀ σ : Equiv.Perm (Fin 6), s6QuarticAct σ P = P from hall (sp4ZMod2EquivPermFin6 M)
  intro σ; induction σ using Equiv.Perm.swap_induction_on with
  | one => exact s6QuarticAct_one P
  | swap_mul f a b hab ih =>
    refine hmul _ _ ?_ ih
    by_cases ha : a = 0
    · subst ha; exact h0 b
    · by_cases hb : b = 0
      · subst hb; rw [Equiv.swap_comm]; exact h0 a
      · have hd : Equiv.swap a b = Equiv.swap 0 a * Equiv.swap 0 b * Equiv.swap 0 a := by
          revert ha hb hab; fin_cases a <;> fin_cases b <;> decide
        rw [hd]; exact hmul _ _ (hmul _ _ (h0 a) (h0 b)) (h0 a)

theorem sp4QuarticAct_igusaPsi4Q (M : symplecticGroup (Fin 2) (ZMod 2)) :
    sp4QuarticAct M igusaPsi4Q = igusaPsi4Q := by
  refine sp4QuarticAct_invariant_of_gens igusaPsi4Q (fun b => ?_) M
  have hsq : ∀ x : Fin 10, s6GenSign b x ^ 2 = 1 := by cases b <;> decide
  simp only [igusaPsi4Q, map_smul, map_sum, map_pow]; congr 1
  rw [← Equiv.sum_comp evenFin10Equiv, ← Equiv.sum_comp evenFin10Equiv]
  refine sum_bij (fun x _ => s6GenAct b x) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Function.LeftInverse.injective (s6GenAct_leftInv b) h)
    (fun y _ => ⟨s6GenActInv b y, mem_univ _, s6GenAct_rightInv b y⟩) fun x _ => by
      simp only [evenFin10Equiv, Equiv.coe_fn_mk, s6QuarticAct_gen_X, smul_pow]
      have hq : (s6GenSign b x : ℚ) ^ 2 = 1 := by exact_mod_cast hsq x
      rw [hq, one_smul]

theorem sp4QuarticAct_igusaPsi6Q (M : symplecticGroup (Fin 2) (ZMod 2)) :
    sp4QuarticAct M igusaPsi6Q = igusaPsi6Q := by
  refine sp4QuarticAct_invariant_of_gens igusaPsi6Q (fun b => ?_) M
  let jMap (i : Fin 15) (j : Fin 4) : Fin 4 :=
    let a := s6GenAct b (synthemeQuadData i j).1; let i' := s6GenGopel b i
    if (synthemeQuadData i' 0).1 = a then 0 else if (synthemeQuadData i' 1).1 = a then 1
    else if (synthemeQuadData i' 2).1 = a then 2 else 3
  let π (p : Fin 15 × Fin 4) : Fin 15 × Fin 4 := (s6GenGopel b p.1, jMap p.1 p.2)
  have hGmem : ∀ (i : Fin 15) (x : Fin 10),
      s6GenAct b x ∈ evenGopelFin10 (s6GenGopel b i) ↔ x ∈ evenGopelFin10 i := by cases b <;> decide
  have hjMap : ∀ (i : Fin 15) (j : Fin 4),
      (synthemeQuadData (s6GenGopel b i) (jMap i j)).1 = s6GenAct b (synthemeQuadData i j).1 := by
    cases b <;> decide
  have hGinj : Function.Injective (s6GenGopel b) := fun _ _ =>
    (by cases b <;> decide : ∀ i₁ i₂ : Fin 15, s6GenGopel b i₁ = s6GenGopel b i₂ → i₁ = i₂) _ _
  have hqinj : ∀ (i : Fin 15), Function.Injective (fun t : Fin 4 => (synthemeQuadData i t).1) :=
    fun i => (by decide : ∀ i' : Fin 15, ∀ t₁ t₂ : Fin 4,
      (synthemeQuadData i' t₁).1 = (synthemeQuadData i' t₂).1 → t₁ = t₂) i
  have hActInj := Function.LeftInverse.injective (s6GenAct_leftInv b)
  have hπ_img (p : Fin 15 × Fin 4) :
      (syzTripleFin10 p.1 p.2).image (s6GenAct b) = syzTripleFin10 (π p).1 (π p).2 := by
    ext y; simp only [mem_image, syzTripleFin10, mem_erase]
    refine ⟨fun ⟨x, ⟨hne, hmem⟩, hy⟩ =>
        ⟨by subst hy; rw [hjMap]; exact hActInj.ne hne, by subst hy; exact (hGmem p.1 x).mpr hmem⟩,
      fun ⟨hne, hmem⟩ => ⟨s6GenActInv b y,
        ⟨fun h => hne (by rw [hjMap, ← h, s6GenAct_rightInv]),
          (hGmem p.1 _).mp (by rwa [s6GenAct_rightInv])⟩, s6GenAct_rightInv b y⟩⟩
  have hπ_sign : ∀ (i : Fin 15) (j : Fin 4),
      (∏ t : Fin 4, if t ≠ j then (synthemeQuadData i t).2 else 1) *
        (∏ t : Fin 4, if t ≠ j then s6GenSign b (synthemeQuadData i t).1 else 1) =
        ∏ t : Fin 4, if t ≠ jMap i j then (synthemeQuadData (s6GenGopel b i) t).2 else 1 := by
    intro i j; cases b <;> fin_cases i <;> fin_cases j <;> decide
  have hπ_inj : Function.Injective π := fun p₁ p₂ h => by
    have hi : p₁.1 = p₂.1 := hGinj (congrArg Prod.fst h)
    have hj : jMap p₁.1 p₁.2 = jMap p₁.1 p₂.2 := by simpa [π, hi] using congrArg Prod.snd h
    have hq := congrArg (fun t => (synthemeQuadData (s6GenGopel b p₁.1) t).1) hj
    rw [hjMap, hjMap] at hq; exact Prod.ext hi (hqinj p₁.1 (hActInj hq))
  have hπ_surj := ((Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ_inj, rfl⟩).2
  rw [igusaPsi6Q, map_smul, map_sum]; congr 1
  simp_rw [map_sum]; rw [← sum_product', ← sum_product', univ_product_univ]
  refine sum_bij (fun p _ => π p) (fun _ _ => mem_univ _) (fun _ _ _ _ h => hπ_inj h)
    (fun q _ => by obtain ⟨p, rfl⟩ := hπ_surj q; exact ⟨p, mem_univ p, rfl⟩) fun p _ => ?_
  simp only [map_smul, map_prod, s6QuarticAct_gen_X, finset_prod_smul, smul_smul]
  have hsq : (syzTripleSignFin10 p.1 p.2 : ℚ) *
      ∏ x ∈ syzTripleFin10 p.1 p.2, (s6GenSign b x : ℚ) =
      (syzTripleSignFin10 (π p).1 (π p).2 : ℚ) := by
    rw [← Int.cast_prod, ← Int.cast_mul, syzTripleSignFin10_eq, syzTripleSignFin10_eq,
      prod_syzTripleFin10]; exact_mod_cast hπ_sign p.1 p.2
  rw [hsq]; congr 1; rw [← hπ_img p, prod_image (fun _ _ _ _ h => hActInj h)]

theorem sp4QuarticAct_igusaChi10SqQ (M : symplecticGroup (Fin 2) (ZMod 2)) :
    sp4QuarticAct M igusaChi10SqQ = igusaChi10SqQ := by
  refine sp4QuarticAct_invariant_of_gens igusaChi10SqQ (fun b => ?_) M
  have hprod : ∏ x : Fin 10, s6GenSign b x = 1 := by cases b <;> decide
  simp only [igusaChi10SqQ, map_smul]; congr 1
  rw [← Equiv.prod_comp evenFin10Equiv, map_prod]
  simp only [evenFin10Equiv, Equiv.coe_fn_mk, s6QuarticAct_gen_X, finset_prod_smul]
  have hq : (∏ x : Fin 10, (s6GenSign b x : ℚ)) = 1 := by rw [← Int.cast_prod]; exact_mod_cast hprod
  rw [hq, one_smul]
  exact prod_bij (fun x _ => s6GenAct b x) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Function.LeftInverse.injective (s6GenAct_leftInv b) h)
    (fun y _ => ⟨s6GenActInv b y, mem_univ _, s6GenAct_rightInv b y⟩) (fun _ _ => rfl)

theorem sp4QuarticAct_igusaChi12Q (M : symplecticGroup (Fin 2) (ZMod 2)) :
    sp4QuarticAct M igusaChi12Q = igusaChi12Q := by
  refine sp4QuarticAct_invariant_of_gens igusaChi12Q (fun b => ?_) M
  have hmem : ∀ (i : Fin 15) (x : Fin 10),
      s6GenAct b x ∈ evenGopelFin10 (s6GenGopel b i) ↔ x ∈ evenGopelFin10 i := by cases b <;> decide
  have hsign : ∀ i : Fin 15,
      (∏ x : Fin 10, if x ∉ evenGopelFin10 i then s6GenSign b x else 1) = 1 := by cases b <;> decide
  have hinj : Function.Injective (s6GenGopel b) := fun _ _ =>
    (by cases b <;> decide : ∀ i₁ i₂ : Fin 15, s6GenGopel b i₁ = s6GenGopel b i₂ → i₁ = i₂) _ _
  have hsurj := ((Fintype.bijective_iff_injective_and_card (s6GenGopel b)).mpr ⟨hinj, rfl⟩).2
  simp only [igusaChi12Q, map_smul, map_sum, map_prod]; congr 1
  refine sum_bij (fun i _ => s6GenGopel b i) (fun _ _ => mem_univ _) (fun _ _ _ _ h => hinj h)
    (fun j _ => by obtain ⟨i, rfl⟩ := hsurj j; exact ⟨i, mem_univ i, rfl⟩) fun i _ => ?_
  have hterm (x : Fin 10) :
      s6QuarticAct (s6Gen b) (if x ∉ evenGopelFin10 i then quarticVar (evenFin10 x) else 1) =
      ((if x ∉ evenGopelFin10 i then s6GenSign b x else 1 : ℤ) : ℚ) •
      (if s6GenAct b x ∉ evenGopelFin10 (s6GenGopel b i) then
        quarticVar (evenFin10 (s6GenAct b x)) else 1) := by
    by_cases hx : x ∈ evenGopelFin10 i
    · simp [hx, (hmem i x).mpr hx]
    · simp [hx, mt (hmem i x).mp hx, s6QuarticAct_gen_X]
  simp_rw [hterm, finset_prod_smul]
  have hq : (∏ x : Fin 10, ((if x ∉ evenGopelFin10 i then s6GenSign b x else 1 : ℤ) : ℚ)) = 1 := by
    rw [← Int.cast_prod]; exact_mod_cast hsign i
  rw [hq, one_smul]
  exact prod_bij (fun x _ => s6GenAct b x) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Function.LeftInverse.injective (s6GenAct_leftInv b) h)
    (fun y _ => ⟨s6GenActInv b y, mem_univ _, s6GenAct_rightInv b y⟩) (fun _ _ => rfl)

/-- Standard cusp evaluation and cusp values $(\psi_{4}, \psi_{6}, \chi_{10}, \chi_{12}) \mapsto
(1, 1, 0, 0)$. -/
@[expose] noncomputable def cuspEval : ThetaCoordRing →ₐ[ℚ] ℚ :=
  aeval fun m => if m.1.1 = (0, 0) then (1 : ℚ) else 0

theorem cuspEval_igusaGenerators :
    cuspEval igusaPsi4 = 1 ∧ cuspEval igusaPsi6 = 1 ∧
    cuspEval igusaChi10 = 0 ∧ cuspEval igusaChi12 = 0 := by
  have hc (k : Fin 10) : cuspEval (thetaVar (evenFin10 k) ^ 4) =
      if k.val < 4 then (1 : ℚ) else 0 := by
    fin_cases k <;> simp [cuspEval, thetaVar, evenFin10, ev1111]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [igusaPsi4, map_smul, map_sum, ← Equiv.sum_comp evenFin10Equiv, sum_fin10]
    simp [cuspEval, thetaVar, evenFin10Equiv, evenFin10, ev1111]; norm_num
  · rw [igusaPsi6, igusaPsi6Q, map_smul, map_smul, map_sum, map_sum]
    have hsum : (∑ i : Fin 15, ∑ j : Fin 4, syzTripleSignFin10 i j *
        ∏ k ∈ syzTripleFin10 i j, if k.val < 4 then (1 : ℤ) else 0) = 4 := by decide
    have hq : (∑ i : Fin 15, cuspEval (quarticLift (∑ j : Fin 4, (syzTripleSignFin10 i j : ℚ) •
        ∏ k ∈ syzTripleFin10 i j, quarticVar (evenFin10 k)))) = 4 := by
      simp only [map_sum, map_smul, map_prod, quarticLift_X, hc, smul_eq_mul]
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_prod, apply_ite Int.cast, Int.cast_one,
        Int.cast_zero, Int.cast_ofNat] using congrArg (Int.cast (R := ℚ)) hsum
    rw [hq]; norm_num
  · rw [igusaChi10, map_smul, map_prod,
      prod_eq_zero (mem_univ ev1111) (by simp [cuspEval, thetaVar, ev1111]), smul_zero]
  · rw [igusaChi12, igusaChi12Q, map_smul, map_smul, map_sum, map_sum]
    have h0 : ∀ i : Fin 15, ∃ k : Fin 10, k ∉ evenGopelFin10 i ∧ ¬ k.val < 4 := by decide
    rw [sum_eq_zero fun i _ => by
      obtain ⟨k, hkG, hk4⟩ := h0 i; rw [map_prod, map_prod]
      exact prod_eq_zero (mem_univ k) (by simp [hkG, hc k, hk4]), smul_zero]

/-- Diagonal $H_{1}$ quartic restriction and genus-$1$ Eisenstein / discriminant polynomials. -/
@[expose] noncomputable def diagH1Eval : ThetaQuarticRing →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
  let g1 (a b : ZMod 2) (u v : MvPolynomial (Fin 4) ℚ) : MvPolynomial (Fin 4) ℚ :=
    match a.val, b.val with | 0, 0 => u + v | 0, 1 => u | 1, 0 => v | _, _ => 0
  aeval fun m => g1 m.1.1.1 m.1.2.1 (X 0) (X 1) * g1 m.1.1.2 m.1.2.2 (X 2) (X 3)

/-- Genus-$1$ weight-$4$ Eisenstein polynomial $E_{4}(u, v) = u^{2} + uv + v^{2}$. -/
@[expose] noncomputable def genus1E4 (u v : MvPolynomial (Fin 4) ℚ) : MvPolynomial (Fin 4) ℚ :=
  u ^ 2 + u * v + v ^ 2
/-- Genus-$1$ weight-$6$ Eisenstein polynomial $E_{6}(u, v)$ in fourth powers of theta. -/
@[expose] noncomputable def genus1E6 (u v : MvPolynomial (Fin 4) ℚ) : MvPolynomial (Fin 4) ℚ :=
  (1 / 2 : ℚ) • ((2 • u + v) * (u + 2 • v) * (u - v))
/-- Genus-$1$ discriminant polynomial $\Delta(u, v) = \frac{1}{256}(uv(u+v))^{2}$. -/
@[expose] noncomputable def genus1Delta (u v : MvPolynomial (Fin 4) ℚ) : MvPolynomial (Fin 4) ℚ :=
  (1 / 256 : ℚ) • (u * v * (u + v)) ^ 2

/-- Along $H_{1}$ ($\tau_{2} = 0$), all Riemann relations vanish and the Igusa generators restrict
to $(E_{4}^{(1)} E_{4}^{(2)}, E_{6}^{(1)} E_{6}^{(2)}, 0, \Delta^{(1)} \Delta^{(2)})$. -/
theorem diagH1Eval_riemann_and_igusa :
    (∀ i : Fin 5, diagH1Eval (riemannRelQuartic i) = 0) ∧
    diagH1Eval igusaPsi4Q = genus1E4 (X 0) (X 1) * genus1E4 (X 2) (X 3) ∧
    diagH1Eval igusaPsi6Q = genus1E6 (X 0) (X 1) * genus1E6 (X 2) (X 3) ∧
    diagH1Eval igusaChi10SqQ = 0 ∧
    diagH1Eval igusaChi12Q = genus1Delta (X 0) (X 1) * genus1Delta (X 2) (X 3) := by
  have hd (k : Fin 10) : diagH1Eval (quarticVar (evenFin10 k)) = match k with
      | 0 => (X 0 + X 1) * (X 2 + X 3) | 1 => (X 0 + X 1) * X 2 | 2 => X 0 * (X 2 + X 3)
      | 3 => X 0 * X 2 | 4 => (X 0 + X 1) * X 3 | 5 => X 0 * X 3
      | 6 => X 1 * (X 2 + X 3) | 7 => X 1 * X 2 | 8 => X 1 * X 3 | 9 => 0 := by
    fin_cases k <;> simp [diagH1Eval, quarticVar, evenFin10, ev1111, ZMod.val_one]
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> (simp only [riemannRelQuartic, map_sub, map_add, map_neg, hd]; ring)
  · rw [igusaPsi4Q, map_smul, map_sum, ← Equiv.sum_comp evenFin10Equiv]
    have h4 : (∑ k : Fin 10, diagH1Eval (quarticVar (evenFin10Equiv k) ^ 2)) =
        (4 : ℚ) • (genus1E4 (X 0) (X 1) * genus1E4 (X 2) (X 3)) := by
      simp only [evenFin10Equiv, Equiv.coe_fn_mk, map_pow, hd, sum_fin10, genus1E4,
        Algebra.smul_def, map_ofNat]; ring
    rw [h4, smul_smul]; norm_num
  · rw [igusaPsi6Q, map_smul, map_sum, genus1E6, genus1E6, smul_mul_assoc, mul_smul_comm, smul_smul]
    norm_num
    simp only [prod_syzTripleFin10, syzTripleSignFin10_eq, hd, sum_fin15, Fin.sum_univ_four,
      Fin.prod_univ_four, synthemeQuadData, Algebra.smul_def, map_intCast]; norm_num; ring
  · rw [igusaChi10SqQ, map_smul, map_prod,
      prod_eq_zero (mem_univ ev1111) (by simpa [evenFin10] using hd 9), smul_zero]
  · rw [igusaChi12Q, map_smul, map_sum, genus1Delta, genus1Delta, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    have h6 : (∑ i : Fin 15, diagH1Eval (∏ k : Fin 10,
        if k ∉ evenGopelFin10 i then quarticVar (evenFin10 k) else 1)) =
        (6 : ℚ) • ((X 0 * X 1 * (X 0 + X 1)) ^ 2 * (X 2 * X 3 * (X 2 + X 3)) ^ 2) := by
      simp_rw [map_prod, apply_ite diagH1Eval, map_one, hd]
      simp only [sum_fin15, prod_fin10, evenGopelFin10, synthemeQuadData, mem_insert,
        mem_singleton, Algebra.smul_def, map_ofNat]; norm_num; ring
    rw [h6, smul_smul]; norm_num

/-! ### Section 4: Jacobian Criterion, Algebraic Independence, and Graded Ring Structure -/

private lemma pderiv_aeval {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) ℚ)
    (F : MvPolynomial (Fin n) ℚ) (x : Fin m) :
    pderiv x (aeval f F) = ∑ i : Fin n, aeval f (pderiv i F) * pderiv x (f i) := by
  induction F using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihP ihQ => simp only [map_add, ihP, ihQ, add_mul, sum_add_distrib]
  | mul_X P j ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, ih, pderiv_X, Pi.single_apply, smul_eq_mul,
      map_add, apply_ite (aeval f), map_one, map_zero, add_mul, sum_add_distrib, mul_sum]
    congr 1
    · simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    · exact sum_congr rfl fun _ _ => by ring

private lemma exists_pderiv_ne_zero_of_totalDegree_pos {n : ℕ} {F : MvPolynomial (Fin n) ℚ}
    (hpos : 0 < F.totalDegree) : ∃ i : Fin n, pderiv i F ≠ 0 := by
  by_contra hall; push Not at hall
  have hne : F.support.Nonempty := nonempty_iff_ne_empty.mpr fun h => by
    rw [totalDegree, h] at hpos; simp at hpos
  obtain ⟨d, hd, hmax⟩ := exists_max_image F.support (fun d => d.sum fun _ e => e) hne
  have hdeg : d.sum (fun _ e => e) = F.totalDegree :=
    le_antisymm (le_sup (f := fun b : Fin n →₀ ℕ => b.sum fun _ e => e) hd)
      (Finset.sup_le fun b hb => hmax b hb)
  have hne0 : ∃ i : Fin n, 0 < d i := by
    by_contra h0; push Not at h0
    have hd0 : d.sum (fun _ e => e) = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h0 i)
    omega
  obtain ⟨i, hi⟩ := hne0
  have hcoeff := congrArg (fun P : MvPolynomial (Fin n) ℚ => P.coeff (d - Finsupp.single i 1))
    (hall i)
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
    ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simp
  have hdi : (((d - Finsupp.single i 1 : Fin n →₀ ℕ) i) : ℚ) + 1 = (d i : ℚ) := by
    exact_mod_cast (show (d - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = d i by simp; omega)
  rw [hadd, hdi] at hcoeff
  exact mem_support_iff.mp hd
    ((mul_eq_zero.mp hcoeff).resolve_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi)))

private lemma totalDegree_pderiv_lt {n : ℕ} {F : MvPolynomial (Fin n) ℚ} {i : Fin n}
    (hne : pderiv i F ≠ 0) : (pderiv i F).totalDegree < F.totalDegree := by
  have hne' : (pderiv i F).support.Nonempty := by
    rwa [nonempty_iff_ne_empty, ne_eq, support_eq_empty]
  obtain ⟨d, hd, hmax⟩ := exists_max_image (pderiv i F).support (fun d => d.sum fun _ e => e) hne'
  have hdeg : (pderiv i F).totalDegree = d.sum (fun _ e => e) :=
    le_antisymm (Finset.sup_le fun b hb => hmax b hb)
      (le_sup (f := fun b : Fin n →₀ ℕ => b.sum fun _ e => e) hd)
  rw [mem_support_iff, coeff_pderiv] at hd
  have hle : (d + Finsupp.single i 1).sum (fun _ e => e) ≤ F.totalDegree :=
    le_sup (f := fun b : Fin n →₀ ℕ => b.sum fun _ e => e)
      (mem_support_iff.mpr fun h => hd (by rw [h, zero_mul]))
  have hsum : (d + Finsupp.single i 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

/-- General Jacobian criterion for algebraic independence over $\mathbb{Q}$. -/
theorem algebraicIndependent_of_jacobian_det_ne_zero {n m : ℕ}
    (f : Fin n → MvPolynomial (Fin m) ℚ) (ι : Fin n → Fin m) (a : Fin m → ℚ)
    (hdet : (Matrix.of fun i j : Fin n => eval a (pderiv (ι j) (f i))).det ≠ 0) :
    AlgebraicIndependent ℚ f := by
  rw [algebraicIndependent_iff_injective_aeval]
  let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ) :=
    Matrix.of fun i j => pderiv (ι j) (f i)
  have hJdet_ne : J.det ≠ 0 := fun h0 => hdet <| by
    have hev := congrArg (eval a) h0; rw [RingHom.map_det, map_zero] at hev; exact hev
  suffices hker : ∀ F : MvPolynomial (Fin n) ℚ, aeval f F = 0 → F = 0 by
    intro P Q hPQ; exact sub_eq_zero.mp (hker (P - Q) (by rw [map_sub, hPQ, sub_self]))
  intro F; induction hn : F.totalDegree using Nat.strong_induction_on generalizing F with
  | ind deg ih =>
    intro hF0
    by_cases hpos : 0 < deg
    · exfalso
      let v : Fin n → MvPolynomial (Fin m) ℚ := fun i => aeval f (pderiv i F)
      have hvJ : vecMul v J = 0 := by
        funext j; have hp := congrArg (pderiv (ι j)) hF0
        rw [map_zero, pderiv_aeval] at hp; simpa [vecMul, dotProduct, v, J] using hp
      have hdetv : J.det • v = 0 := by
        have := congrArg (fun u => vecMul u J.adjugate) hvJ
        rwa [vecMul_vecMul, mul_adjugate, zero_vecMul, vecMul_smul, vecMul_one] at this
      have hv0 (i : Fin n) : v i = 0 := (mul_eq_zero.mp (congrFun hdetv i)).resolve_left hJdet_ne
      obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_totalDegree_pos (hn ▸ hpos)
      exact hi (ih _ (hn ▸ totalDegree_pderiv_lt hi) (pderiv i F) rfl (hv0 i))
    · have hC : F = C (F.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      rw [hC, aeval_C] at hF0
      have hc0 : F.coeff 0 = 0 := by have := congrArg (eval a) hF0; simpa using this
      rw [hC, hc0, map_zero]

private lemma dual_eval_snd {m : ℕ} {R : Type} [CommRing R] (a : Fin m → R) (j : Fin m)
    (P : MvPolynomial (Fin m) ℤ) :
    TrivSqZeroExt.snd (eval₂ ((TrivSqZeroExt.inlHom R R).comp (Int.castRingHom R))
      (fun k => TrivSqZeroExt.inl (a k) + if k = j then DualNumber.eps else 0) P) =
      eval a (MvPolynomial.map (Int.castRingHom R) (pderiv j P)) := by
  let φ : ℤ →+* DualNumber R := (TrivSqZeroExt.inlHom R R).comp (Int.castRingHom R)
  let x : Fin m → DualNumber R :=
    fun k => TrivSqZeroExt.inl (a k) + if k = j then DualNumber.eps else 0
  have hfst (Q : MvPolynomial (Fin m) ℤ) :
      TrivSqZeroExt.fst (eval₂ φ x Q) = eval a (MvPolynomial.map (Int.castRingHom R) Q) := by
    induction Q using MvPolynomial.induction_on with
    | C _ => rw [eval₂_C]; simp [φ]
    | add _ _ ih1 ih2 => simp [eval₂_add, ih1, ih2]
    | mul_X _ k ih =>
      rw [eval₂_mul, eval₂_X, map_mul, map_mul, map_X, eval_X, TrivSqZeroExt.fst_mul, ih]
      dsimp only [x]; split_ifs
      · simp only [DualNumber.eps, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero]
      · simp only [TrivSqZeroExt.fst_inl, add_zero]
  induction P using MvPolynomial.induction_on with
  | C _ => rw [eval₂_C]; simp
  | add _ _ ih1 ih2 => simp [eval₂_add, ih1, ih2]
  | mul_X _ k ih =>
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul,
      smul_eq_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_X, eval_X,
      TrivSqZeroExt.snd_mul, ih, hfst]
    split_ifs with hk
    · subst hk
      simp only [DualNumber.eps, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, add_zero, zero_add, map_one, mul_one, smul_eq_mul,
        op_smul_eq_mul]; ring
    · simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, add_zero, map_zero, mul_zero,
        zero_add, smul_eq_mul, op_smul_eq_mul]; ring

private def thomaePtZ : Fin 6 → ℤ := ![0, 1, 2, 3, 5, 7]
private def thomaeIota : Fin 4 → Fin 6 := ![2, 3, 4, 5]
private def dn17 (u v : ZMod 17) : DualNumber (ZMod 17) :=
  TrivSqZeroExt.inl u + TrivSqZeroExt.inr v
private def evalY17 (c : Fin 4) (k : Fin 10) : DualNumber (ZMod 17) :=
  let xd (x : Fin 6) : DualNumber (ZMod 17) :=
    TrivSqZeroExt.inl (thomaePtZ x : ZMod 17) + if x = thomaeIota c then DualNumber.eps else 0
  TrivSqZeroExt.inl (thomaeSign (evenFin10 k) : ZMod 17) * ∏ a : Fin 6, ∏ b : Fin 6,
    if a < b ∧ (a ∈ part6Fin10 k ↔ b ∈ part6Fin10 k) then xd a - xd b else 1
private def evalY17Lit : Fin 4 → Fin 10 → DualNumber (ZMod 17)
  | 0 => ![dn17 5 9, dn17 15 13, dn17 12 2, dn17 16 6, dn17 16 9,
      dn17 4 0, dn17 2 3, dn17 7 11, dn17 3 13, dn17 8 4]
  | 1 => ![dn17 5 16, dn17 15 0, dn17 12 3, dn17 16 3, dn17 16 10,
      dn17 4 6, dn17 2 7, dn17 7 3, dn17 3 10, dn17 8 6]
  | 2 => ![dn17 5 10, dn17 15 7, dn17 12 3, dn17 16 1, dn17 16 13,
      dn17 4 9, dn17 2 0, dn17 7 13, dn17 3 11, dn17 8 7]
  | 3 => ![dn17 5 5, dn17 15 10, dn17 12 5, dn17 16 7, dn17 16 5,
      dn17 4 5, dn17 2 10, dn17 7 10, dn17 3 7, dn17 8 7]
private lemma evalY17_eq (c : Fin 4) (k : Fin 10) : evalY17 c k = evalY17Lit c k := by
  apply TrivSqZeroExt.ext <;> (fin_cases c <;> fin_cases k <;> decide)
private def thomaeJ17 : Matrix (Fin 4) (Fin 4) (ZMod 17) := Matrix.of fun r c =>
  TrivSqZeroExt.snd <| match r with
    | 0 => ∑ k : Fin 10, evalY17 c k ^ 2
    | 1 => ∑ i : Fin 15, ∑ j : Fin 4, TrivSqZeroExt.inl (syzTripleSignFin10 i j : ZMod 17) *
        ∏ t : Fin 4, if t ≠ j then evalY17 c (synthemeQuadData i t).1 else 1
    | 2 => ∏ k : Fin 10, evalY17 c k
    | 3 => ∑ i : Fin 15, ∏ k : Fin 10, if k ∉ evenGopelFin10 i then evalY17 c k else 1
private lemma thomaeJ17_det_ne_zero : thomaeJ17.det ≠ 0 := by
  let lit : Matrix (Fin 4) (Fin 4) (ZMod 17) :=
    ![![7, 4, 4, 4], ![13, 6, 9, 11], ![16, 7, 15, 5], ![0, 5, 10, 3]]
  have heq : thomaeJ17 = lit := by
    ext r c; simp only [thomaeJ17, of_apply, evalY17_eq]; fin_cases r <;> fin_cases c <;> decide
  rw [heq]; decide

/-- Algebraic independence of the $4$ Thomae images of
$(\psi_{4}, \psi_{6}, \chi_{10}^{2}, \chi_{12})$ over $\mathbb{Q}$, certified by
$\det(J) \equiv 8 \not\equiv 0 \pmod{17}$ at $x = (0, 1, 2, 3, 5, 7)$. -/
theorem thomaeEval_igusaQuartics_algebraicIndependent :
    AlgebraicIndependent ℚ
      ![thomaeEval igusaPsi4Q, thomaeEval igusaPsi6Q,
        thomaeEval igusaChi10SqQ, thomaeEval igusaChi12Q] := by
  let P_int (S : Finset (Fin 6)) : MvPolynomial (Fin 6) ℤ :=
    ∏ i : Fin 6, ∏ j : Fin 6, if i < j ∧ (i ∈ S ↔ j ∈ S) then (X i - X j) else 1
  let y_int (k : Fin 10) : MvPolynomial (Fin 6) ℤ :=
    C (thomaeSign (evenFin10 k)) * P_int (part6Fin10 k)
  let gInt : Fin 4 → MvPolynomial (Fin 6) ℤ :=
    ![∑ k : Fin 10, y_int k ^ 2,
      ∑ i : Fin 15, ∑ j : Fin 4, C (syzTripleSignFin10 i j) * ∏ k ∈ syzTripleFin10 i j, y_int k,
      ∏ k : Fin 10, y_int k,
      ∑ i : Fin 15, ∏ k : Fin 10, if k ∉ evenGopelFin10 i then y_int k else 1]
  let ptQ : Fin 6 → ℚ := fun k => (thomaePtZ k : ℚ)
  let pt17 : Fin 6 → ZMod 17 := fun k => (thomaePtZ k : ZMod 17)
  let gQ : Fin 4 → MvPolynomial (Fin 6) ℚ := fun i => MvPolynomial.map (Int.castRingHom ℚ) (gInt i)
  have heval_cast {R : Type} [CommRing R] (Q : MvPolynomial (Fin 6) ℤ) :
      eval (fun k => (thomaePtZ k : R)) (MvPolynomial.map (Int.castRingHom R) Q) =
        (eval thomaePtZ Q : R) := by
    induction Q using MvPolynomial.induction_on with
    | C _ => simp | add _ _ h1 h2 => simp [h1, h2] | mul_X _ _ h => simp [h]
  have hgQ_indep : AlgebraicIndependent ℚ gQ := by
    refine algebraicIndependent_of_jacobian_det_ne_zero gQ thomaeIota ptQ ?_
    let JZ : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of fun r c => eval thomaePtZ (pderiv (thomaeIota c) (gInt r))
    have hJQ : (Matrix.of fun r c : Fin 4 => eval ptQ (pderiv (thomaeIota c) (gQ r))) =
        (Int.castRingHom ℚ).mapMatrix JZ := by
      ext r c; simp only [JZ, gQ, of_apply, RingHom.mapMatrix_apply, map_apply, Int.coe_castRingHom]
      have hcomm : pderiv (thomaeIota c) (MvPolynomial.map (Int.castRingHom ℚ) (gInt r)) =
          MvPolynomial.map (Int.castRingHom ℚ) (pderiv (thomaeIota c) (gInt r)) := by
        induction gInt r using MvPolynomial.induction_on with
        | C _ => simp | add _ _ h1 h2 => simp [h1, h2]
        | mul_X _ _ ih =>
          simp only [map_mul, map_X, Derivation.leibniz, pderiv_X, Pi.single_apply, ih, map_add,
            smul_eq_mul]; split_ifs <;> simp
      rw [hcomm]; exact heval_cast _
    have hJ17_map : thomaeJ17 = (Int.castRingHom (ZMod 17)).mapMatrix JZ := by
      ext r c; have hd := dual_eval_snd pt17 (thomaeIota c) (gInt r)
      have hmod := heval_cast (R := ZMod 17) (pderiv (thomaeIota c) (gInt r))
      rw [RingHom.mapMatrix_apply, map_apply, Int.coe_castRingHom]
      change thomaeJ17 r c = (eval thomaePtZ (pderiv (thomaeIota c) (gInt r)) : ZMod 17)
      rw [← hmod, ← hd]
      have hevInt (x : Fin 6 → DualNumber (ZMod 17)) (z : ℤ) :
          eval₂ ((TrivSqZeroExt.inlHom (ZMod 17) (ZMod 17)).comp (Int.castRingHom (ZMod 17))) x
            (z : MvPolynomial (Fin 6) ℤ) = TrivSqZeroExt.inl (z : ZMod 17) := by
        change eval₂Hom _ _ (z : MvPolynomial (Fin 6) ℤ) = _; simp
      fin_cases r
      · simp [thomaeJ17, evalY17, pt17, gInt, y_int, P_int, eval₂_sum, eval₂_pow, eval₂_mul,
          eval₂_prod, eval₂_sub, eval₂_X, eval₂_one, hevInt, apply_ite]
      · dsimp only [thomaeJ17, gInt, of_apply, cons_val_one, cons_val_zero]
        simp_rw [prod_syzTripleFin10]
        simp [evalY17, pt17, y_int, P_int, eval₂_sum, eval₂_mul, eval₂_prod, eval₂_sub, eval₂_X,
          eval₂_one, hevInt, apply_ite]
      · simp [thomaeJ17, evalY17, pt17, gInt, y_int, P_int, eval₂_mul, eval₂_prod, eval₂_sub,
          eval₂_X, eval₂_one, hevInt, apply_ite]
      · simp [thomaeJ17, evalY17, pt17, gInt, y_int, P_int, eval₂_sum, eval₂_mul, eval₂_prod,
          eval₂_sub, eval₂_X, eval₂_one, hevInt, apply_ite]
    intro h0; rw [hJQ, ← RingHom.map_det] at h0
    have hZ0 : JZ.det = 0 := by simpa using h0
    exact thomaeJ17_det_ne_zero (by rw [hJ17_map, ← RingHom.map_det, hZ0, map_zero])
  let scales : Fin 4 → ℚ := ![1 / 4, 1 / 4, 1 / (2 ^ 28 : ℚ), 1 / ((2 ^ 17 : ℚ) * 3)]
  have hy (k : Fin 10) : thomaeQuartic (evenFin10 k) =
      MvPolynomial.map (Int.castRingHom ℚ) (y_int k) := by
    simp [thomaeQuartic, thomaePartPoly, evenToPart6, y_int, P_int, Algebra.smul_def, map_prod,
      apply_ite]
  have hrel (i : Fin 4) : (![thomaeEval igusaPsi4Q, thomaeEval igusaPsi6Q,
      thomaeEval igusaChi10SqQ, thomaeEval igusaChi12Q] i) = scales i • gQ i := by
    fin_cases i
    · change thomaeEval igusaPsi4Q = (1 / 4 : ℚ) • MvPolynomial.map (Int.castRingHom ℚ) (gInt 0)
      rw [igusaPsi4Q, map_smul, map_sum, ← Equiv.sum_comp evenFin10Equiv]
      dsimp only [gInt, cons_val_zero]; rw [map_sum]; congr 1
      exact sum_congr rfl fun k _ => by simp [evenFin10Equiv, hy k]
    · change thomaeEval igusaPsi6Q = (1 / 4 : ℚ) • MvPolynomial.map (Int.castRingHom ℚ) (gInt 1)
      rw [igusaPsi6Q, map_smul, map_sum]; dsimp only [gInt, cons_val_one, cons_val_zero]
      rw [map_sum]; congr 1; exact sum_congr rfl fun _ _ => by
        rw [map_sum, map_sum]; exact sum_congr rfl fun _ _ => by
          simp [map_mul, map_prod, Algebra.smul_def, hy]
    · change thomaeEval igusaChi10SqQ =
        (1 / (2 ^ 28 : ℚ)) • MvPolynomial.map (Int.castRingHom ℚ) (gInt 2)
      rw [igusaChi10SqQ, map_smul, map_prod, ← Equiv.prod_comp evenFin10Equiv]
      dsimp only [gInt, Matrix.cons_val]; rw [map_prod]; congr 1
      exact prod_congr rfl fun k _ => by simp [evenFin10Equiv, hy k]
    · change thomaeEval igusaChi12Q =
        (1 / ((2 ^ 17 : ℚ) * 3)) • MvPolynomial.map (Int.castRingHom ℚ) (gInt 3)
      rw [igusaChi12Q, map_smul, map_sum]; dsimp only [gInt, Matrix.cons_val]; rw [map_sum]; congr 1
      exact sum_congr rfl fun _ _ => by simp [map_prod, apply_ite, hy]
  rw [algebraicIndependent_iff_injective_aeval] at hgQ_indep ⊢; intro F G hFG
  let rescale : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ := aeval fun i => scales i • X i
  let unscale : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
    aeval fun i => (scales i)⁻¹ • X i
  have hres_inj : Function.Injective rescale := Function.LeftInverse.injective (g := unscale)
    fun P => AlgHom.congr_fun (algHom_ext (f := unscale.comp rescale) (g := AlgHom.id ℚ _)
      fun i => by simp [rescale, unscale, smul_smul,
        mul_inv_cancel₀ (by fin_cases i <;> norm_num [scales] : scales i ≠ 0)]) P
  have hcomp : aeval ![thomaeEval igusaPsi4Q, thomaeEval igusaPsi6Q,
      thomaeEval igusaChi10SqQ, thomaeEval igusaChi12Q] = (aeval gQ).comp rescale :=
    algHom_ext fun i => by simp [rescale, hrel i]
  rw [hcomp] at hFG; exact hres_inj (hgQ_indep hFG)

/-- Algebraic independence of $(\psi_{4}, \psi_{6}, \chi_{10}, \chi_{12})$ modulo the formal
Riemann quartic theta ideal. -/
theorem igusaGenerators_algebraicIndependent_mod_riemann :
    AlgebraicIndependent ℚ (fun i : Fin 4 =>
      Ideal.Quotient.mk riemannThetaIdeal (igusaGenerators i)) := by
  rw [algebraicIndependent_iff_injective_aeval]
  suffices hker : ∀ F : MvPolynomial (Fin 4) ℚ,
      aeval igusaGenerators F ∈ riemannThetaIdeal → F = 0 by
    intro P Q hPQ
    have hcomm : aeval (fun i => Ideal.Quotient.mk riemannThetaIdeal (igusaGenerators i)) =
        (Ideal.Quotient.mkₐ ℚ riemannThetaIdeal).comp (aeval igusaGenerators) :=
      algHom_ext fun _ => by simp
    have hsub : Ideal.Quotient.mk riemannThetaIdeal (aeval igusaGenerators (P - Q)) = 0 := by
      rw [map_sub]
      change (Ideal.Quotient.mkₐ ℚ riemannThetaIdeal).comp (aeval igusaGenerators) P -
        (Ideal.Quotient.mkₐ ℚ riemannThetaIdeal).comp (aeval igusaGenerators) Q = 0
      rw [← hcomm, hPQ, sub_self]
    exact sub_eq_zero.mp (hker (P - Q) (Ideal.Quotient.eq_zero_iff_mem.mp hsub))
  intro F hF; by_contra hFne
  let flip2 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
    aeval ![X 0, X 1, (-1 : ℚ) • X 2, X 3]
  have hflip2_inv : ∀ P, flip2 (flip2 P) = P := fun P =>
    AlgHom.congr_fun (algHom_ext (f := flip2.comp flip2) (g := AlgHom.id ℚ _)
      fun i => by fin_cases i <;> simp [flip2]) P
  let G : MvPolynomial (Fin 4) ℚ := F * flip2 F
  have hGne : G ≠ 0 := mul_ne_zero hFne fun h0 => hFne (by simpa [h0] using (hflip2_inv F).symm)
  have hGfix : flip2 G = G := by rw [map_mul, hflip2_inv, mul_comm]
  have hflip_coeff (P : MvPolynomial (Fin 4) ℚ) (d : Fin 4 →₀ ℕ) :
      (flip2 P).coeff d = (-1 : ℚ) ^ (d 2) * P.coeff d := by
    induction P using MvPolynomial.induction_on' with
    | monomial a c =>
      have hfm : flip2 (monomial a c) = monomial a (((-1 : ℚ) ^ (a 2)) * c) := by
        rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
        have h1 (i : Fin 4) : flip2 ((X i : MvPolynomial (Fin 4) ℚ) ^ a i) =
            (if i = 2 then (-1 : ℚ) ^ (a 2) else 1) • X i ^ a i := by
          match i with
          | 0 | 1 | 3 => simp [flip2]
          | 2 => dsimp only [flip2]; rw [map_pow, aeval_X]; change ((-1 : ℚ) • X 2) ^ a 2 = _
                 rw [smul_pow]; rfl
        simp_rw [h1, finset_prod_smul, monomial_eq, Finsupp.prod]
        have hpr : (∏ i ∈ a.support, if i = 2 then (-1 : ℚ) ^ (a 2) else 1) = (-1 : ℚ) ^ (a 2) := by
          rw [prod_ite_eq']; split_ifs with h <;> [rfl; simp [Finsupp.notMem_support_iff.mp h]]
        dsimp only [flip2]; rw [aeval_C, hpr, Algebra.smul_def, ← C_eq_algebraMap, ← mul_assoc,
          ← map_mul, mul_comm c]
      rw [hfm, coeff_monomial, coeff_monomial]; split_ifs with h <;> [subst h; simp]; ring
    | add _ _ ih1 ih2 =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih1, ih2]; ring
  have hGeven : ∀ d ∈ G.support, Even (d 2) := fun d hd => by
    have hcoeff := congrArg (fun P : MvPolynomial (Fin 4) ℚ => P.coeff d) hGfix
    rw [hflip_coeff] at hcoeff
    by_contra hodd; rw [Nat.not_even_iff_odd] at hodd; rw [Odd.neg_one_pow hodd] at hcoeff
    exact mem_support_iff.mp hd (by linarith)
  let sq2 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ := aeval ![X 0, X 1, X 2 ^ 2, X 3]
  let halve (d : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Function.update d 2 (d 2 / 2))
  let H : MvPolynomial (Fin 4) ℚ := G.support.sum fun d => monomial (halve d) (G.coeff d)
  have hsq2_H : sq2 H = G := by
    rw [map_sum]; conv_rhs => rw [G.as_sum]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨k, hk⟩ := hGeven d hd
    rw [monomial_eq, monomial_eq, Finsupp.prod, Finsupp.prod, map_mul, map_prod]
    dsimp only [sq2]; rw [aeval_C, ← C_eq_algebraMap]; congr 1
    rw [prod_subset (subset_univ (halve d).support)
        (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi]; simp),
      prod_subset (subset_univ d.support)
        (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi]; simp)]
    exact prod_congr rfl fun i _ => by
      fin_cases i <;> simp [halve, Function.update, ← pow_mul, hk]
      congr 1; omega
  have hHne : H ≠ 0 := fun h0 => hGne (by rw [← hsq2_H, h0, map_zero])
  let gQ4 : Fin 4 → ThetaQuarticRing := ![igusaPsi4Q, igusaPsi6Q, igusaChi10SqQ, igusaChi12Q]
  have hcomp_lift : (aeval igusaGenerators).comp sq2 = quarticLift.comp (aeval gQ4) :=
    algHom_ext fun i => by fin_cases i <;> simp [sq2, igusaGenerators, gQ4]
  have hHq_mem : aeval gQ4 H ∈ riemannQuarticIdeal := by
    rw [← quarticLift_mem_ideal_map_iff, ← riemannThetaIdeal]
    change (quarticLift.comp (aeval gQ4)) H ∈ riemannThetaIdeal
    rw [← hcomp_lift]; simpa [hsq2_H, G] using Ideal.mul_mem_right _ _ hF
  have hH_th0 : aeval ![thomaeEval igusaPsi4Q, thomaeEval igusaPsi6Q,
      thomaeEval igusaChi10SqQ, thomaeEval igusaChi12Q] H = 0 := by
    have hcomp_th : aeval ![thomaeEval igusaPsi4Q, thomaeEval igusaPsi6Q,
        thomaeEval igusaChi10SqQ, thomaeEval igusaChi12Q] = thomaeEval.comp (aeval gQ4) :=
      algHom_ext fun i => by fin_cases i <;> simp [gQ4]
    rw [hcomp_th]; exact thomaeEval_eq_zero_of_mem_riemannQuarticIdeal hHq_mem
  exact hHne ((algebraicIndependent_iff_injective_aeval.mp
    thomaeEval_igusaQuartics_algebraicIndependent) (by rw [hH_th0, map_zero]))

/-- Algebraic independence of $(\psi_{4}, \psi_{6}, \chi_{10}, \chi_{12})$ in `ThetaCoordRing`. -/
theorem igusaGenerators_algebraicIndependent : AlgebraicIndependent ℚ igusaGenerators := by
  have hmod := algebraicIndependent_iff_injective_aeval.mp
    igusaGenerators_algebraicIndependent_mod_riemann
  rw [algebraicIndependent_iff_injective_aeval]
  intro P Q hPQ; refine hmod ?_
  have hcomm : aeval (fun i => Ideal.Quotient.mk riemannThetaIdeal (igusaGenerators i)) =
      (Ideal.Quotient.mkₐ ℚ riemannThetaIdeal).comp (aeval igusaGenerators) :=
    algHom_ext fun _ => by simp
  rw [hcomm]; exact congrArg (Ideal.Quotient.mkₐ ℚ riemannThetaIdeal) hPQ

/-- Even-weight Igusa subalgebra and weighted graded isomorphism. -/
@[expose] noncomputable def igusaEvenSubalgebra : Subalgebra ℚ ThetaCoordRing :=
  Algebra.adjoin ℚ (Set.range igusaGenerators)
/-- Polynomial algebra isomorphism from $\mathbb{Q}[X_{0},\dots,X_{3}]$ to the Igusa ring. -/
@[expose] noncomputable def igusaWeightedAlgEquiv :
    MvPolynomial (Fin 4) ℚ ≃ₐ[ℚ] igusaEvenSubalgebra :=
  igusaGenerators_algebraicIndependent.aevalEquiv

theorem igusaWeightedAlgEquiv_preserves_weight {k : ℕ} {F : MvPolynomial (Fin 4) ℚ}
    (hF : IsWeightedHomogeneous igusaWeights F k) :
    IsThetaWeight k (igusaWeightedAlgEquiv F).1 := by
  change IsThetaWeight k (aeval igusaGenerators F)
  rw [F.as_sum, map_sum]; refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  have hwt : Finsupp.weight igusaWeights μ = k := hF (mem_support_iff.mp hμ)
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod, aeval_C]
  have hgen (i : Fin 4) : IsThetaWeight (igusaWeights i) (igusaGenerators i) := match i with
    | 0 => igusaPsi4_isThetaWeight | 1 => igusaPsi6_isThetaWeight
    | 2 => igusaChi10_isThetaWeight | 3 => igusaChi12_isThetaWeight
  have hprod : (∏ i ∈ μ.support, (aeval igusaGenerators)
      ((X i : MvPolynomial (Fin 4) ℚ) ^ μ i)).IsHomogeneous
        (∑ i ∈ μ.support, 2 * (μ i * igusaWeights i)) :=
    IsHomogeneous.prod _ _ _ fun i _ => by
      simpa [IsThetaWeight, map_pow] using isThetaWeight_pow (n := μ i) (hgen i)
  have hsum : ∑ i ∈ μ.support, 2 * (μ i * igusaWeights i) = 2 * k := by
    rw [← mul_sum, show ∑ i ∈ μ.support, μ i * igusaWeights i = k from hwt]
  rw [hsum] at hprod; simpa using (isHomogeneous_C _ (F.coeff μ)).mul hprod

/-- Weight-$k$ dimension $d_{k}$, odd vanishing, low-weight table, and Hilbert–Poincaré series. -/
@[expose] def igusaWeightDim (k : ℕ) : ℕ :=
  ((range (k / 4 + 1) ×ˢ range (k / 6 + 1) ×ˢ range (k / 10 + 1) ×ˢ range (k / 12 + 1)).filter
    fun ⟨a, b, c, d⟩ => 4 * a + 6 * b + 10 * c + 12 * d = k).card

theorem igusaWeightDim_odd {k : ℕ} (hk : Odd k) : igusaWeightDim k = 0 := by
  rw [igusaWeightDim, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨a, b, c, d⟩ _ heq; obtain ⟨m, rfl⟩ := hk; omega

theorem igusaWeightDim_low_weights :
    igusaWeightDim 0 = 1 ∧ igusaWeightDim 2 = 0 ∧ igusaWeightDim 4 = 1 ∧
    igusaWeightDim 6 = 1 ∧ igusaWeightDim 8 = 1 ∧ igusaWeightDim 10 = 2 ∧
    igusaWeightDim 12 = 3 ∧ igusaWeightDim 14 = 2 ∧ igusaWeightDim 16 = 4 := by decide

/-- Hilbert--Poincaré series $\sum_{k \ge 0} \dim M_{k}(\mathrm{Sp}_{4}(\mathbb{Z})) t^{k}$. -/
@[expose] noncomputable def igusaHilbertSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k => (igusaWeightDim k : ℤ)
private noncomputable def geomStepSeries (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => if w ∣ k then 1 else 0

private lemma one_sub_X_pow_mul_geomStepSeries {w : ℕ} (hw : 0 < w) :
    (1 - PowerSeries.X ^ w) * geomStepSeries w = 1 := by
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [geomStepSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0; simp [show ¬ w ≤ 0 by omega]
  · simp only [hn0, ↓reduceIte]; by_cases hle : w ≤ n
    · have hiff : w ∣ n - w ↔ w ∣ n :=
        ⟨fun ⟨q, hq⟩ => ⟨q + 1, by rw [Nat.mul_add, mul_one]; omega⟩,
          fun h => Nat.dvd_sub h dvd_rfl⟩
      by_cases hd : w ∣ n <;> simp [hle, hd, hiff]
    · have hnd : ¬ w ∣ n := fun ⟨q, hq⟩ => by
        rcases q with _ | q <;> [simp at hq; rw [Nat.mul_add, mul_one] at hq] <;> omega
      simp [hle, hnd]

private lemma coeff_mul_geomStepSeries (F : PowerSeries ℤ) {w : ℕ} (hw : 0 < w)
    {k m : ℕ} (hkm : k / w ≤ m) :
    PowerSeries.coeff k (F * geomStepSeries w) =
      ∑ a ∈ range (m + 1), if w * a ≤ k then PowerSeries.coeff (k - w * a) F else 0 := by
  rw [PowerSeries.coeff_mul]
  have hsub : (antidiagonal k).filter (fun p => w ∣ p.2) =
      ((range (m + 1)).filter (fun a => w * a ≤ k)).image (fun a => (k - w * a, w * a)) := by
    ext ⟨u, v⟩; simp only [mem_filter, mem_antidiagonal, mem_image, mem_range]
    exact ⟨fun ⟨huv, ⟨a, hv⟩⟩ => ⟨a, ⟨by
        have := (Nat.le_div_iff_mul_le hw).mpr (by nlinarith [huv] : a * w ≤ k); omega, by omega⟩,
        Prod.ext (by omega) hv.symm⟩,
      fun ⟨a, ⟨_, _⟩, h⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨by omega, ⟨a, rfl⟩⟩⟩
  rw [← sum_subset (filter_subset (fun p : ℕ × ℕ => w ∣ p.2) _)]
  · rw [hsub, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hw (congrArg Prod.snd h)),
      ← sum_filter (p := fun a => w * a ≤ k)]
    exact sum_congr rfl fun a _ => by simp [geomStepSeries, Nat.dvd_mul_right w a]
  · intro p hp hnf
    simp [geomStepSeries, show ¬ w ∣ p.2 from fun h => hnf (mem_filter.mpr ⟨hp, h⟩)]

private lemma igusaHilbertSeries_eq_prod :
    igusaHilbertSeries =
      geomStepSeries 12 * geomStepSeries 10 * geomStepSeries 6 * geomStepSeries 4 := by
  ext n
  have h12 (k : ℕ) (hkn : k ≤ n) : PowerSeries.coeff k (geomStepSeries 12) =
      ∑ d ∈ range (n / 12 + 1), if 12 * d = k then (1 : ℤ) else 0 := by
    simp only [geomStepSeries, PowerSeries.coeff_mk]; by_cases hd : 12 ∣ k
    · obtain ⟨q, rfl⟩ := hd; simp only [dvd_mul_right, ↓reduceIte]
      rw [sum_eq_single q (fun b _ hbq => by simp [show 12 * b ≠ 12 * q by omega])
        (fun hq => absurd (mem_range.mpr (by omega)) hq)]; simp
    · simp only [hd, ↓reduceIte]
      exact (sum_eq_zero fun b _ => by simp [show 12 * b ≠ k from fun h => hd ⟨b, h.symm⟩]).symm
  rw [coeff_mul_geomStepSeries _ (by decide) le_rfl]
  simp only [igusaHilbertSeries, igusaWeightDim, PowerSeries.coeff_mk]
  have h4 : ∀ a ∈ range (n / 4 + 1),
      (if 4 * a ≤ n then PowerSeries.coeff (n - 4 * a)
        (geomStepSeries 12 * geomStepSeries 10 * geomStepSeries 6) else 0) =
      ∑ b ∈ range (n / 6 + 1), ∑ c ∈ range (n / 10 + 1), ∑ d ∈ range (n / 12 + 1),
        if 4 * a + 6 * b + 10 * c + 12 * d = n then (1 : ℤ) else 0 := fun a _ => by
    by_cases ha : 4 * a ≤ n
    · simp only [ha, ↓reduceIte]
      rw [coeff_mul_geomStepSeries _ (by decide) (Nat.div_le_div_right (Nat.sub_le _ _))]
      refine sum_congr rfl fun b _ => ?_; by_cases hb : 6 * b ≤ n - 4 * a
      · simp only [hb, ↓reduceIte]
        rw [coeff_mul_geomStepSeries _ (by decide)
          (Nat.div_le_div_right (by omega : n - 4 * a - 6 * b ≤ n))]
        refine sum_congr rfl fun c _ => ?_; by_cases hc : 10 * c ≤ n - 4 * a - 6 * b
        · simp only [hc, ↓reduceIte]; rw [h12 (n - 4 * a - 6 * b - 10 * c) (by omega)]
          exact sum_congr rfl fun d _ => by
            simp [show 4 * a + 6 * b + 10 * c + 12 * d = n ↔
              12 * d = n - 4 * a - 6 * b - 10 * c by omega]
        · simp [hc, show ∀ d, 4 * a + 6 * b + 10 * c + 12 * d ≠ n from fun _ => by omega]
      · simp [hb, show ∀ c d, 4 * a + 6 * b + 10 * c + 12 * d ≠ n from fun _ _ => by omega]
    · simp [ha, show ∀ b c d, 4 * a + 6 * b + 10 * c + 12 * d ≠ n from fun _ _ _ => by omega]
  rw [sum_congr rfl h4, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_product]

/-- Exact Igusa Hilbert–Poincaré generating function identity:
$(1 - X^{4})(1 - X^{6})(1 - X^{10})(1 - X^{12}) \sum_{k \ge 0} d_{k} X^{k} = 1$. -/
theorem igusaHilbertSeries_mul_denom :
    (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 6) *
      (1 - PowerSeries.X ^ 10) * (1 - PowerSeries.X ^ 12) * igusaHilbertSeries = 1 := by
  rw [igusaHilbertSeries_eq_prod]
  calc _ = ((1 - PowerSeries.X ^ 4) * geomStepSeries 4) *
        ((1 - PowerSeries.X ^ 6) * geomStepSeries 6) *
        ((1 - PowerSeries.X ^ 10) * geomStepSeries 10) *
        ((1 - PowerSeries.X ^ 12) * geomStepSeries 12) := by ring
    _ = 1 := by
      rw [one_sub_X_pow_mul_geomStepSeries (by decide : 0 < 4),
        one_sub_X_pow_mul_geomStepSeries (by decide : 0 < 6),
        one_sub_X_pow_mul_geomStepSeries (by decide : 0 < 10),
        one_sub_X_pow_mul_geomStepSeries (by decide : 0 < 12)]; ring

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
