/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Index
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelParamodBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Paramodular Subgroup Indices, Level-Raising Operators, and Generic Dimensions for $\mathrm{GSp}_4$

Develops the local paramodular coset indices, level-raising operators, and representation-theoretic
dimension formulas of Roberts and Schmidt for $\mathrm{GSp}_4(\mathbb{Q}_p)$ on top of
`SiegelParamodBase`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Exact Paramodular Subgroup Index Formulas**: establishes explicit bijections for the left
   coset spaces $K(p^{n+1}) / (K(p^{n+1}) \cap K(p^n)) \simeq \mathbb{P}^1(\mathbb{F}_p)$
   ($n \ge 0$), $K(1) / (K(1) \cap K(p)) \simeq \mathbb{P}^3(\mathbb{F}_p)$, and
   $K(p^n) / (K(p^n) \cap K(p^{n+1})) \simeq \mathbb{F}_p^3 \sqcup \mathbb{F}_p^2$ ($n \ge 1$),
   proving $[K(1) : K(1) \cap K(p)] = (p + 1)(p^2 + 1) = p^3 + p^2 + p + 1$,
   $[K(p^{n+1}) : K(p^{n+1}) \cap K(p^n)] = p + 1$, and
   $[K(p^n) : K(p^n) \cap K(p^{n+1})] = p^2(p + 1)$, together with the Haar volume ratio
   $\mathrm{vol}(K(1)) / \mathrm{vol}(K(p^n)) = (p^2 + 1) p^{2(n-1)}$.
2. **Level-Raising Operators $\theta, \theta', \eta$**: constructs the level-$2$ raising matrix
   $\eta_{\mathrm{mat}} = \mathrm{diag}(1, p^{-1}, 1, p)$ and the $p + 1$ coset matrices for
   $\theta$ and $\theta'$, builds the linear operators
   `paramodEtaOp : V(n) →ₗ V(n + 2)`, `paramodThetaPrimeOp : V(n) →ₗ V(n + 1)`, and
   `paramodThetaOp : V(n) →ₗ V(n + 1)` on $K(p^n)$-fixed subspaces of any representation of
   $\mathrm{GSp}_4(\mathbb{Q}_p)$, proves injectivity of $\eta$, and establishes exact
   commutation $\eta \circ \theta = \theta \circ \eta$ and
   $\eta \circ \theta' = \theta' \circ \eta$.
3. **Generic Dimension Formula and Iwahori-Spherical Classification**: formalizes
   $\dim V^{K(p^n)} = \lfloor (n - a + 2)^2 / 4 \rfloor$ (`paramodGenericDim`), proves its
   exact bijection with degree-$(n - a)$ oldspace monomials $\theta^i (\theta')^j \eta^k$ and
   Bruhat--Tits flag orbits, and verifies Roberts--Schmidt Table A.12 across all $17$ irreducible
   Iwahori-spherical constituents (Groups I--VI) with exact Grothendieck-group additivity.
4. **Prime-Parametric Ground Realizations ($p = 2, 3, 5, 7$) and Sharpness Suite**: verifies
   explicit indices and volume ratios at $p \in \{2, 3, 5, 7\}$ alongside four sharpness
   obstructions.

## Main definitions

* `paramodVolRatio`, `paramodEtaMat`, `paramodThetaCoset`, `paramodThetaPrimeCoset`,
  `paramodFixedSubspace`, `paramodEtaOp`, `paramodThetaPrimeOp`, `paramodThetaOp`.
* `paramodGenericDim`, `paramodSiegelDim`, `paramodKlingenDim`, `paramodMonomialSet`,
  `ParamodIwahoriType`, `paramodIwahoriIsGeneric`, `paramodIwahoriConductor`, `paramodIwahoriDim`.

## Main results

* `paramod_relIndex_Kpn1_Kpn`, `paramod_relIndex_K1_Kp`, `paramod_relIndex_Kpn_Kpn1`,
  `paramod_volRatio_recurrence`.
* `paramod_etaMat_conj_mem`, `paramod_etaOp_injective`, `paramod_level_raising_eta_comm`.
* `paramod_monomial_card_eq_genericDim`, `paramod_genericDim_recurrence_and_flag_sum`,
  `paramod_iwahori_generic_and_grothendieck_additivity`.
* `paramod_ground_realizations_primes`, `paramod_sharpness_suite`.

## References

* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Mathematics
  **1918**, Springer-Verlag, Berlin, 2007, Ch. 2--5 and Table A.12,
  doi:10.1007/978-3-540-73324-9.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-642-70341-6.
* J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Universitext, Springer-Verlag, Berlin, 2008, doi:10.1007/978-3-540-74119-0.
* W. Casselman, *On some results of Atkin and Lehner*, Math. Ann. **201** (1973), 301--314,
  doi:10.1007/BF01428197.

## Tags

paramodular group, subgroup index, Klingen parabolic, level-raising operators,
Roberts-Schmidt, generic representations, Iwahori-spherical classification
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Exact Paramodular Coset Bijections and Subgroup Index Formulas -/

section ParamodularIndices

private lemma paramod_Kpn1_coset_bijective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let H := (paramodGroup p n).subgroupOf (paramodGroup p (n + 1))
    Function.Bijective (fun o : Option (ZMod p) ↦
      (QuotientGroup.mk
        (match o with
         | some c => ⟨paramodCosetR p n c, paramodCosetR_mem p n c⟩
         | none => ⟨paramodCosetS p (n + 1), paramodCosetS_mem p (n + 1)⟩) :
        paramodGroup p (n + 1) ⧸ H)) := by
  intro H
  have hp1 := paramod_padic_one_lt_real p
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  have hlt_n : (p : ℝ) ^ (n : ℤ) < (p : ℝ) ^ ((n : ℤ) + 1) := zpow_lt_zpow_right₀ hp1 (by omega)
  constructor
  · intro o₁ o₂ heq
    rw [QuotientGroup.eq] at heq
    change _ ∈ paramodGroup p n at heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some c =>
        exfalso
        have h13 := (paramod_mem_Kpn_of_Kpn1_iff
          (mul_mem (inv_mem (paramodCosetS_mem p (n + 1))) (paramodCosetR_mem p n c))).mp heq
        have hapi := paramod_cosetRS_entry13_api p n c (paramodCosetR p n c)
        rw [hapi.2.1, hapi.2.2.2.1, mul_one, Padic.norm_p_zpow, neg_neg] at h13
        linarith
    | some c₁ =>
      cases o₂ with
      | none =>
        exfalso
        have h13 := (paramod_mem_Kpn_of_Kpn1_iff
          (mul_mem (inv_mem (paramodCosetR_mem p n c₁)) (paramodCosetS_mem p (n + 1)))).mp heq
        have hapi := paramod_cosetRS_entry13_api p n c₁ (paramodCosetS p (n + 1))
        rw [hapi.1, hapi.2.2.2.2.1, hapi.2.2.2.2.2, mul_zero, sub_zero, norm_neg,
          Padic.norm_p_zpow, neg_neg] at h13
        linarith
      | some c₂ =>
        congr 1
        have h13 := (paramod_mem_Kpn_of_Kpn1_iff
          (mul_mem (inv_mem (paramodCosetR_mem p n c₁)) (paramodCosetR_mem p n c₂))).mp heq
        have hapi1 := paramod_cosetRS_entry13_api p n c₁ (paramodCosetR p n c₂)
        have hapi2 := paramod_cosetRS_entry13_api p n c₂ (paramodCosetR p n c₂)
        rw [hapi1.1, hapi2.2.2.1, hapi2.2.2.2.1, mul_one] at h13
        exact paramod_zmod_scale_eq (k := (n + 1 : ℤ)) (u := 1) (by simp)
          (by simpa [one_mul, add_sub_cancel_right] using h13)
  · intro q
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
    have hblk := ((paramod_mem_iff_blockChar_and_lattice p (n + 1) g).1.mp hg).2
    by_cases h33 : ‖g.mat 3 3‖ < 1
    · refine ⟨none, ?_⟩
      rw [QuotientGroup.eq]
      change (paramodCosetS p (n + 1))⁻¹ * g ∈ paramodGroup p n
      rw [paramod_mem_Kpn_of_Kpn1_iff (mul_mem (inv_mem (paramodCosetS_mem p (n + 1))) hg),
        (paramod_cosetRS_entry13_api p n 0 g).2.1, norm_mul, Padic.norm_p_zpow, neg_neg]
      calc (p : ℝ) ^ (n + 1 : ℤ) * ‖g.mat 3 3‖
          ≤ (p : ℝ) ^ (n + 1 : ℤ) * (p : ℝ) ^ (-1 : ℤ) :=
            mul_le_mul_of_nonneg_left (paramod_norm_lt_one_le_inv h33)
              (paramod_padic_zpow_nonneg p _)
        _ = (p : ℝ) ^ (n : ℤ) := by rw [← zpow_add₀ hp0]; congr 1; ring
    · have h33eq : ‖g.mat 3 3‖ = 1 := le_antisymm hblk.2.2.2.2.2.2 (not_lt.mp h33)
      have h13le : ‖g.mat 1 3‖ ≤ (p : ℝ) ^ (n + 1 : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hblk.2.1.2.2.2
      have hy : ‖(p : ℚ_[p]) ^ (-(n + 1 : ℤ)) * g.mat 3 3‖ = (p : ℝ) ^ (n + 1 : ℤ) := by
        rw [norm_mul, Padic.norm_p_zpow, neg_neg, h33eq, mul_one]
      obtain ⟨c, hc⟩ := paramod_approx_div h13le hy
      refine ⟨some c, ?_⟩
      rw [QuotientGroup.eq]
      change (paramodCosetR p n c)⁻¹ * g ∈ paramodGroup p n
      rw [paramod_mem_Kpn_of_Kpn1_iff (mul_mem (inv_mem (paramodCosetR_mem p n c)) hg),
        (paramod_cosetRS_entry13_api p n c g).1]
      simpa [mul_assoc, add_sub_cancel_right] using hc

/-- Exact ascending paramodular intersection index $[K(p^{n+1}) : K(p^{n+1}) \cap K(p^n)] = p + 1$
for every prime $p$ and every level $n \ge 0$. -/
theorem paramod_relIndex_Kpn1_Kpn (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ((paramodGroup p n).subgroupOf (paramodGroup p (n + 1))).index = p + 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have heq := Equiv.ofBijective _ (paramod_Kpn1_coset_bijective p n)
  rw [Subgroup.index_eq_card, ← Nat.card_congr heq, Nat.card_eq_fintype_card,
    Fintype.card_option, ZMod.card]

private lemma paramod_K1_coset_bijective (p : ℕ) [Fact p.Prime] :
    let H := (paramodGroup p 1).subgroupOf (paramodGroup p 0)
    let ι := (ZMod p × ZMod p × ZMod p) ⊕ (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit
    let rep : ι → paramodGroup p 0 := fun x ↦
      match x with
      | Sum.inl (a, b, c) => ⟨paramodCosetT p 0 a b c, paramodCosetT_mem p 0 a b c⟩
      | Sum.inr (Sum.inl (a, b)) =>
          ⟨paramodCosetU p a b * paramodCosetS p 0,
            mul_mem (paramodCosetU_mem p 0 a b) (paramodCosetS_mem p 0)⟩
      | Sum.inr (Sum.inr (Sum.inl a)) =>
          ⟨paramodShear02 ℚ_[p] (a.val : ℚ_[p]) * paramodWeyl02 ℚ_[p] * paramodSwapW ℚ_[p],
            mul_mem (mul_mem (paramodShear02_mem_K1 p a) (paramodWeyl02_mem_K1 p))
              (paramodSwapW_mem_K1 p)⟩
      | Sum.inr (Sum.inr (Sum.inr ())) => ⟨paramodSwapW ℚ_[p], paramodSwapW_mem_K1 p⟩
    Function.Bijective (fun x : ι ↦ (QuotientGroup.mk (rep x) : paramodGroup p 0 ⧸ H)) := by
  intro H ι rep
  have hlt1 : (p : ℝ) ^ (-1 : ℤ) < 1 := by
    simpa using zpow_lt_zpow_right₀ (paramod_padic_one_lt_real p) (by norm_num : (-1 : ℤ) < 0)
  have hcol : ∀ x : ι,
      match x with
      | Sum.inl (a, b, c) => (rep x).1.mat 0 1 = (a.val : ℚ_[p]) ∧ (rep x).1.mat 1 1 = 1 ∧
          (rep x).1.mat 2 1 = (b.val : ℚ_[p]) ∧ (rep x).1.mat 3 1 = (c.val : ℚ_[p])
      | Sum.inr (Sum.inl (a, b)) => (rep x).1.mat 0 1 = (a.val : ℚ_[p]) ∧ (rep x).1.mat 1 1 = 0 ∧
          (rep x).1.mat 2 1 = (b.val : ℚ_[p]) ∧ (rep x).1.mat 3 1 = 1
      | Sum.inr (Sum.inr (Sum.inl a)) => (rep x).1.mat 0 1 = (a.val : ℚ_[p]) ∧
          (rep x).1.mat 1 1 = 0 ∧ (rep x).1.mat 2 1 = 1 ∧ (rep x).1.mat 3 1 = 0
      | Sum.inr (Sum.inr (Sum.inr ())) => (rep x).1.mat 0 1 = 1 ∧ (rep x).1.mat 1 1 = 0 ∧
          (rep x).1.mat 2 1 = 0 ∧ (rep x).1.mat 3 1 = 0 := by
    intro x
    rcases x with ⟨a, b, c⟩ | (⟨a, b⟩ | (a | ⟨⟩))
    · simpa [rep] using (paramod_coset_col1_api p 0 a b c 1).1
    · simpa [rep] using (paramod_coset_col1_api p 0 a b 0 1).2.1
    · simpa [rep] using (paramod_coset_col1_api p 0 a 0 0 1).2.2.1
    · simpa [rep] using (paramod_coset_col1_api p 0 0 0 0 1).2.2.2.1
  constructor
  · intro x₁ x₂ heq
    rw [QuotientGroup.eq] at heq
    obtain ⟨u, hu1, d0, d1, d2, d3⟩ := paramod_col1_equiv_scale (rep x₁).2 (rep x₂).2 heq
    simp only [Nat.cast_zero, zero_add] at d0 d2 d3
    have h1 := hcol x₁; have h2 := hcol x₂
    have heq0 : ∀ {x y : ZMod p}, ‖u - 1‖ < 1 →
        ‖(y.val : ℚ_[p]) - u * (x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) → x = y := fun hu hxy ↦
      paramod_zmod_scale_eq (k := 0) hu (by simpa using hxy)
    rcases x₁ with ⟨a₁, b₁, c₁⟩ | (⟨a₁, b₁⟩ | (a₁ | ⟨⟩)) <;>
      rcases x₂ with ⟨a₂, b₂, c₂⟩ | (⟨a₂, b₂⟩ | (a₂ | ⟨⟩))
    · simp only [h1, h2, mul_one] at d0 d1 d2 d3
      have hu : ‖u - 1‖ < 1 := by simpa [norm_sub_rev] using d1.trans_lt hlt1
      simp [heq0 hu d0, heq0 hu d2, heq0 hu d3]
    · simp only [h1, h2, mul_one, zero_sub, norm_neg, hu1] at d1; linarith
    · simp only [h1, h2, mul_one, zero_sub, norm_neg, hu1] at d1; linarith
    · simp only [h1, h2, mul_one, zero_sub, norm_neg, hu1] at d1; linarith
    · simp only [h1, h2, mul_zero, sub_zero, norm_one] at d1; linarith
    · simp only [h1, h2, mul_one] at d0 d2 d3
      have hu : ‖u - 1‖ < 1 := by simpa [norm_sub_rev] using d3.trans_lt hlt1
      simp [heq0 hu d0, heq0 hu d2]
    · simp only [h1, h2, mul_one, zero_sub, norm_neg, hu1] at d3; linarith
    · simp only [h1, h2, mul_one, zero_sub, norm_neg, hu1] at d3; linarith
    · simp only [h1, h2, mul_zero, sub_zero, norm_one] at d1; linarith
    · simp only [h1, h2, mul_zero, sub_zero, norm_one] at d3; linarith
    · simp only [h1, h2, mul_one] at d0 d2
      have hu : ‖u - 1‖ < 1 := by simpa [norm_sub_rev] using d2.trans_lt hlt1
      simp [heq0 hu d0]
    · simp only [h1, h2, mul_one, zero_sub, norm_neg, hu1] at d2; linarith
    · simp only [h1, h2, mul_zero, sub_zero, norm_one] at d1; linarith
    · simp only [h1, h2, mul_zero, sub_zero, norm_one] at d3; linarith
    · simp only [h1, h2, mul_zero, sub_zero, norm_one] at d2; linarith
    · rfl
  · intro q
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
    have hg_le := (paramod_level_zero_eq_integral p g).mp hg |>.2
    by_cases h11 : ‖g.mat 1 1‖ < 1
    · by_cases h31 : ‖g.mat 3 1‖ < 1
      · by_cases h21 : ‖g.mat 2 1‖ < 1
        · refine ⟨Sum.inr (Sum.inr (Sum.inr ())), ?_⟩
          rw [QuotientGroup.eq]
          change (paramodSwapW ℚ_[p])⁻¹ * g ∈ paramodGroup p 1
          rw [paramod_mem_Kpn1_of_Kpn_iff (mul_mem (inv_mem (paramodSwapW_mem_K1 p)) hg)]
          have hW := (paramod_coset_col1_api p 0 0 0 0 g).2.2.2.2.1
          rw [hW.1, hW.2.1, hW.2.2]
          exact ⟨paramod_norm_lt_one_le_inv h11, paramod_norm_lt_one_le_inv h31,
            paramod_norm_lt_one_le_inv h21⟩
        · have h21eq : ‖g.mat 2 1‖ = 1 := le_antisymm (hg_le 2 1) (not_lt.mp h21)
          have h0le : ‖g.mat 0 1‖ ≤ (p : ℝ) ^ (0 : ℤ) := by simpa using hg_le 0 1
          have h2eq : ‖g.mat 2 1‖ = (p : ℝ) ^ (0 : ℤ) := by simpa using h21eq
          obtain ⟨a, ha⟩ := paramod_approx_div h0le h2eq
          refine ⟨Sum.inr (Sum.inr (Sum.inl a)), ?_⟩
          rw [QuotientGroup.eq]
          change (paramodShear02 ℚ_[p] (a.val : ℚ_[p]) * paramodWeyl02 ℚ_[p] *
            paramodSwapW ℚ_[p])⁻¹ * g ∈ paramodGroup p 1
          rw [paramod_mem_Kpn1_of_Kpn_iff
            (mul_mem (inv_mem (mul_mem (mul_mem (paramodShear02_mem_K1 p a)
              (paramodWeyl02_mem_K1 p)) (paramodSwapW_mem_K1 p))) hg)]
          have hSW := (paramod_coset_col1_api p 0 a 0 0 g).2.2.2.2.2
          rw [hSW.1, hSW.2.1, hSW.2.2, norm_neg]
          exact ⟨paramod_norm_lt_one_le_inv h11, paramod_norm_lt_one_le_inv h31, by simpa using ha⟩
      · obtain ⟨a, b, hab⟩ := paramod_reduce_US (n := 0) hg h11
          (by simpa using le_antisymm (hg_le 3 1) (not_lt.mp h31))
        exact ⟨Sum.inr (Sum.inl (a, b)), by rw [QuotientGroup.eq]; exact hab⟩
    · obtain ⟨a, b, c, habc⟩ := paramod_reduce_T (n := 0) hg
        (le_antisymm (hg_le 1 1) (not_lt.mp h11))
      exact ⟨Sum.inl (a, b, c), by rw [QuotientGroup.eq]; exact habc⟩

/-- Exact Klingen-parabolic index formula
$[K(1) : K(1) \cap K(p)] = (p + 1)(p^2 + 1) = p^3 + p^2 + p + 1$ for every prime $p$. -/
theorem paramod_relIndex_K1_Kp (p : ℕ) [hp : Fact p.Prime] :
    ((paramodGroup p 1).subgroupOf (paramodGroup p 0)).index = (p + 1) * (p ^ 2 + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have heq := Equiv.ofBijective _ (paramod_K1_coset_bijective p)
  rw [Subgroup.index_eq_card, ← Nat.card_congr heq, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, ZMod.card]
  ring

private lemma paramod_Kpn_coset_bijective (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    let H := (paramodGroup p (n + 1)).subgroupOf (paramodGroup p n)
    let ι := (ZMod p × ZMod p × ZMod p) ⊕ (ZMod p × ZMod p)
    let rep : ι → paramodGroup p n := fun x ↦
      match x with
      | Sum.inl (a, b, c) => ⟨paramodCosetT p n a b c, paramodCosetT_mem p n a b c⟩
      | Sum.inr (a, b) =>
          ⟨paramodCosetU p a b * paramodCosetS p n,
            mul_mem (paramodCosetU_mem p n a b) (paramodCosetS_mem p n)⟩
    Function.Bijective (fun x : ι ↦ (QuotientGroup.mk (rep x) : paramodGroup p n ⧸ H)) := by
  intro H ι rep
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  have hlt1 : (p : ℝ) ^ (-1 : ℤ) < 1 := by
    simpa using zpow_lt_zpow_right₀ (paramod_padic_one_lt_real p) (by norm_num : (-1 : ℤ) < 0)
  have hcol : ∀ x : ι,
      match x with
      | Sum.inl (a, b, c) =>
          (rep x).1.mat 0 1 = (a.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) ∧
          (rep x).1.mat 1 1 = 1 ∧
          (rep x).1.mat 2 1 = (b.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) ∧
          (rep x).1.mat 3 1 = (c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ)
      | Sum.inr (a, b) =>
          (rep x).1.mat 0 1 = (a.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) ∧
          (rep x).1.mat 1 1 = 0 ∧
          (rep x).1.mat 2 1 = (b.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) ∧
          (rep x).1.mat 3 1 = (p : ℚ_[p]) ^ (n : ℤ) := by
    intro x
    rcases x with ⟨a, b, c⟩ | ⟨a, b⟩
    · exact (paramod_coset_col1_api p n a b c 1).1
    · exact (paramod_coset_col1_api p n a b 0 1).2.1
  constructor
  · intro x₁ x₂ heq
    rw [QuotientGroup.eq] at heq
    obtain ⟨u, hu1, d0, d1, d2, d3⟩ := paramod_col1_equiv_scale (rep x₁).2 (rep x₂).2 heq
    have h1 := hcol x₁; have h2 := hcol x₂
    have heq_exp : -(n : ℤ) - 1 = -(n + 1 : ℤ) := by omega
    rcases x₁ with ⟨a₁, b₁, c₁⟩ | ⟨a₁, b₁⟩ <;> rcases x₂ with ⟨a₂, b₂, c₂⟩ | ⟨a₂, b₂⟩
    · simp only [h1, h2, mul_one] at d0 d1 d2 d3
      have hu : ‖u - 1‖ < 1 := by simpa [norm_sub_rev] using d1.trans_lt hlt1
      have da := paramod_zmod_scale_eq (k := -(n : ℤ)) hu (by simpa [heq_exp] using d0)
      have db := paramod_zmod_scale_eq (k := -(n : ℤ)) hu (by simpa [heq_exp] using d2)
      have dc := paramod_zmod_scale_eq (k := -(n : ℤ)) hu (by simpa [heq_exp] using d3)
      simp [da, db, dc]
    · simp only [h1, h2, mul_one, zero_sub, norm_neg, hu1] at d1; linarith
    · simp only [h1, h2, mul_zero, sub_zero, norm_one] at d1; linarith
    · simp only [h1, h2] at d0 d2 d3
      have hu : ‖u - 1‖ < 1 := by
        have hfac : (p : ℚ_[p]) ^ (n : ℤ) - u * (p : ℚ_[p]) ^ (n : ℤ) =
            (1 - u) * (p : ℚ_[p]) ^ (n : ℤ) := by ring
        rw [hfac, norm_mul, Padic.norm_p_zpow] at d3
        have hm := mul_le_mul_of_nonneg_right d3 (paramod_padic_zpow_nonneg p (n : ℤ))
        rw [mul_assoc, ← zpow_add₀ hp0, ← zpow_add₀ hp0] at hm
        have he1 : -(n : ℤ) + (n : ℤ) = 0 := by ring
        have he2 : -(n + 1 : ℤ) + (n : ℤ) = -1 := by ring
        rw [he1, zpow_zero, mul_one, he2] at hm
        simpa [norm_sub_rev] using hm.trans_lt hlt1
      have da := paramod_zmod_scale_eq (k := -(n : ℤ)) hu (by simpa [heq_exp] using d0)
      have db := paramod_zmod_scale_eq (k := -(n : ℤ)) hu (by simpa [heq_exp] using d2)
      simp [da, db]
  · intro q
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
    have hblk := ((paramod_mem_iff_blockChar_and_lattice p n g).1.mp hg).2
    by_cases h11 : ‖g.mat 1 1‖ < 1
    · have h31 : ‖g.mat 3 1‖ = (p : ℝ) ^ (-(n : ℤ)) := by
        have h31le : ‖g.mat 3 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := hblk.2.2.1.2.2.2
        by_contra hne
        have h31lt := lt_of_le_of_ne h31le hne
        have hpn_lt : (p : ℝ) ^ (-(n : ℤ)) < 1 :=
          (paramod_padic_zpow_mono (by omega : -(n : ℤ) ≤ -1)).trans_lt hlt1
        have ht1 : ‖g.mat 0 1 * g.mat 2 3‖ < 1 := by
          rw [norm_mul]
          exact (mul_le_mul hblk.1.2.1 hblk.2.2.2.2.1 (norm_nonneg _)
            (paramod_padic_zpow_nonneg p _)).trans_lt (by rwa [mul_one])
        have ht2 : ‖g.mat 2 1 * g.mat 0 3‖ < 1 := by
          rw [norm_mul]
          exact (mul_le_mul hblk.2.2.1.2.1 hblk.2.1.2.1 (norm_nonneg _)
            (paramod_padic_zpow_nonneg p _)).trans_lt (by rwa [mul_one])
        have ht3 : ‖g.mat 3 1 * g.mat 1 3‖ < 1 := by
          rw [norm_mul]
          calc ‖g.mat 3 1‖ * ‖g.mat 1 3‖ ≤ ‖g.mat 3 1‖ * (p : ℝ) ^ (n : ℤ) :=
                mul_le_mul_of_nonneg_left hblk.2.1.2.2.2 (norm_nonneg _)
            _ < (p : ℝ) ^ (-(n : ℤ)) * (p : ℝ) ^ (n : ℤ) :=
                mul_lt_mul_of_pos_right h31lt (zpow_pos (paramod_padic_pos_real p) _)
            _ = 1 := by rw [← zpow_add₀ hp0, neg_add_cancel, zpow_zero]
        have ht4 : ‖g.mat 1 1 * g.mat 3 3‖ < 1 := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left hblk.2.2.2.2.2.2 (norm_nonneg _)).trans_lt (by linarith)
        have hsum := paramod_padic_four_lt_one ht1 ht4 ht2 ht3
        rw [paramod_sim_eq_col1 g] at hsum
        linarith [(paramodGroup_mem_iff p n g).mp hg |>.1]
      obtain ⟨a, b, hab⟩ := paramod_reduce_US hg h11 h31
      exact ⟨Sum.inr (a, b), by rw [QuotientGroup.eq]; exact hab⟩
    · obtain ⟨a, b, c, habc⟩ := paramod_reduce_T hg (le_antisymm hblk.1.2.2.2 (not_lt.mp h11))
      exact ⟨Sum.inl (a, b, c), by rw [QuotientGroup.eq]; exact habc⟩

/-- Exact descending paramodular intersection index
$[K(p^n) : K(p^n) \cap K(p^{n+1})] = p^2 (p + 1) = p^3 + p^2$ for every prime $p$ and $n \ge 1$. -/
theorem paramod_relIndex_Kpn_Kpn1 (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    ((paramodGroup p (n + 1)).subgroupOf (paramodGroup p n)).index = p ^ 2 * (p + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have heq := Equiv.ofBijective _ (paramod_Kpn_coset_bijective p n hn)
  rw [Subgroup.index_eq_card, ← Nat.card_congr heq, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card]
  ring

/-- Normalized Haar volume ratio $\mathrm{vol}(K(1)) / \mathrm{vol}(K(p^n))$: equals $1$ for
$n = 0$ and $(p^2 + 1) p^{2(n - 1)}$ for $n \ge 1$. -/
@[expose]
def paramodVolRatio (p n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | m + 1 => (p ^ 2 + 1) * p ^ (2 * m)

/-- Base value $\mathrm{vol}(K(1)) / \mathrm{vol}(K(1)) = 1$. -/
@[simp] theorem paramodVolRatio_zero (p : ℕ) : paramodVolRatio p 0 = 1 := rfl

/-- Explicit positive-level volume ratio $\mathrm{vol}(K(1)) / \mathrm{vol}(K(p^{m+1}))$. -/
@[simp] theorem paramodVolRatio_succ (p m : ℕ) :
    paramodVolRatio p (m + 1) = (p ^ 2 + 1) * p ^ (2 * m) := rfl

/-- Exact volume ratio recurrence derived from the proved subgroup index formulas. -/
theorem paramod_volRatio_recurrence (p : ℕ) [Fact p.Prime] :
    ((paramodGroup p 1).subgroupOf (paramodGroup p 0)).index =
        ((paramodGroup p 0).subgroupOf (paramodGroup p 1)).index * paramodVolRatio p 1 ∧
      ∀ n : ℕ, 1 ≤ n →
        ((paramodGroup p (n + 1)).subgroupOf (paramodGroup p n)).index * paramodVolRatio p n =
          ((paramodGroup p n).subgroupOf (paramodGroup p (n + 1))).index *
            paramodVolRatio p (n + 1) := by
  refine ⟨?_, ?_⟩
  · rw [paramod_relIndex_K1_Kp, paramod_relIndex_Kpn1_Kpn]; simp [paramodVolRatio]
  · intro n hn
    cases n with
    | zero => omega
    | succ m =>
      rw [paramod_relIndex_Kpn_Kpn1 p (m + 1) hn, paramod_relIndex_Kpn1_Kpn p (m + 1)]
      simp only [paramodVolRatio]; ring

end ParamodularIndices

/-! ### 2. Level-Raising Operators $\theta, \theta', \eta$ on Representations -/

section LevelRaisingOperators

private lemma sympJ_entry_eq {R : Type*} [Ring R] :
    paramodSympJ R = paramodMat4
      (paramodVec4 0 0 1 0) (paramodVec4 0 0 0 1)
      (paramodVec4 (-1) 0 0 0) (paramodVec4 0 (-1) 0 0) := rfl

private lemma fin4_all {P : Fin 4 → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3) : ∀ i, P i := fun i ↦ by
  fin_cases i; exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma fin4_rev_vals :
    Fin.rev (0 : Fin 4) = 3 ∧ Fin.rev (1 : Fin 4) = 2 ∧
      Fin.rev (2 : Fin 4) = 1 ∧ Fin.rev (3 : Fin 4) = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- The level-2 raising diagonal matrix $\eta_{\mathrm{mat}} = \mathrm{diag}(1, p^{-1}, 1, p)
\in \mathrm{Sp}_4(\mathbb{Q}_p)$. -/
@[expose]
noncomputable def paramodEtaMat (p : ℕ) [hp : Fact p.Prime] : ParamodGSp4 ℚ_[p] where
  mat := paramodMat4
    (paramodVec4 1 0 0 0)
    (paramodVec4 0 (p : ℚ_[p])⁻¹ 0 0)
    (paramodVec4 0 0 1 0)
    (paramodVec4 0 0 0 (p : ℚ_[p]))
  sim := 1
  is_symp := by
    have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    change _ * paramodSympJ ℚ_[p] * _ = _
    rw [sympJ_entry_eq]
    apply Matrix.ext
    refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
      refine fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Fin.sum_univ_four, Units.val_one, one_smul, paramodMat4_apply, paramodVec4_zero,
        paramodVec4_one, paramodVec4_two, paramodVec4_three, mul_zero, zero_mul, add_zero,
        zero_add, one_mul, mul_one, neg_mul, mul_neg, inv_mul_cancel₀ hpq, mul_inv_cancel₀ hpq]

/-- Matrix projection of `paramodEtaMat`. -/
@[simp] theorem paramodEtaMat_mat (p : ℕ) [Fact p.Prime] :
    (paramodEtaMat p).mat = paramodMat4
      (paramodVec4 1 0 0 0) (paramodVec4 0 (p : ℚ_[p])⁻¹ 0 0)
      (paramodVec4 0 0 1 0) (paramodVec4 0 0 0 (p : ℚ_[p])) := rfl

/-- Similitude projection of `paramodEtaMat`. -/
@[simp] theorem paramodEtaMat_sim (p : ℕ) [Fact p.Prime] : (paramodEtaMat p).sim = 1 := rfl

/-- The $p + 1$ coset matrices defining the level-raising operator $\theta : V(n) \to V(n + 1)$
(independent of $n$): $g_c$ ($c \in \mathbb{F}_p$) and $g_\infty$, each of similitude $p$. -/
@[expose]
noncomputable def paramodThetaCoset (p : ℕ) [hp : Fact p.Prime] (o : Option (ZMod p)) :
    ParamodGSp4 ℚ_[p] where
  mat :=
    match o with
    | some c => paramodMat4
        (paramodVec4 1 0 0 0)
        (paramodVec4 0 1 0 0)
        (paramodVec4 (-(c.val : ℚ_[p])) 0 (p : ℚ_[p]) 0)
        (paramodVec4 0 0 0 (p : ℚ_[p]))
    | none => paramodMat4
        (paramodVec4 0 0 (-(p : ℚ_[p])) 0)
        (paramodVec4 0 1 0 0)
        (paramodVec4 1 0 0 0)
        (paramodVec4 0 0 0 (p : ℚ_[p]))
  sim := Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)
  is_symp := by
    change _ * paramodSympJ ℚ_[p] * _ = _
    rw [sympJ_entry_eq]
    cases o with
    | some c =>
      apply Matrix.ext
      refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩
      all_goals
        (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Fin.sum_univ_four, Units.val_mk0, smul_eq_mul, paramodMat4_apply, paramodVec4_zero,
          paramodVec4_one, paramodVec4_two, paramodVec4_three]; ring)
    | none =>
      apply Matrix.ext
      refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩
      all_goals
        (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Fin.sum_univ_four, Units.val_mk0, smul_eq_mul, paramodMat4_apply, paramodVec4_zero,
          paramodVec4_one, paramodVec4_two, paramodVec4_three]; ring)

/-- Matrix projection of `paramodThetaCoset` on finite residues $c \in \mathbb{F}_p$. -/
@[simp] theorem paramodThetaCoset_mat_some (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    (paramodThetaCoset p (some c)).mat = paramodMat4
      (paramodVec4 1 0 0 0) (paramodVec4 0 1 0 0)
      (paramodVec4 (-(c.val : ℚ_[p])) 0 (p : ℚ_[p]) 0) (paramodVec4 0 0 0 (p : ℚ_[p])) := rfl

/-- Matrix projection of `paramodThetaCoset` at infinity. -/
@[simp] theorem paramodThetaCoset_mat_none (p : ℕ) [Fact p.Prime] :
    (paramodThetaCoset p none).mat = paramodMat4
      (paramodVec4 0 0 (-(p : ℚ_[p])) 0) (paramodVec4 0 1 0 0)
      (paramodVec4 1 0 0 0) (paramodVec4 0 0 0 (p : ℚ_[p])) := rfl

/-- Similitude projection of `paramodThetaCoset`. -/
@[simp] theorem paramodThetaCoset_sim (p : ℕ) [Fact p.Prime] (o : Option (ZMod p)) :
    ((paramodThetaCoset p o).sim : ℚ_[p]) = (p : ℚ_[p]) := rfl

/-- The $p + 1$ coset matrices $r_{n+1}(c)$ and $s_{n+1}$ defining the level-raising operator
$\theta' : V(n) \to V(n + 1)$. -/
@[expose]
noncomputable def paramodThetaPrimeCoset (p : ℕ) [Fact p.Prime] (n : ℕ) (o : Option (ZMod p)) :
    ParamodGSp4 ℚ_[p] :=
  match o with
  | some c => paramodCosetR p n c
  | none => paramodCosetS p (n + 1)

/-- Matrix projection of `paramodThetaPrimeCoset` on finite residues $c \in \mathbb{F}_p$. -/
@[simp] theorem paramodThetaPrimeCoset_mat_some (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ZMod p) :
    (paramodThetaPrimeCoset p n (some c)).mat = paramodMat4
      (paramodVec4 1 0 0 0)
      (paramodVec4 0 1 0 ((c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ))))
      (paramodVec4 0 0 1 0) (paramodVec4 0 0 0 1) := rfl

/-- Matrix projection of `paramodThetaPrimeCoset` at infinity. -/
@[simp] theorem paramodThetaPrimeCoset_mat_none (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (paramodThetaPrimeCoset p n none).mat = paramodMat4
      (paramodVec4 1 0 0 0)
      (paramodVec4 0 0 0 (-((p : ℚ_[p]) ^ (-((n + 1 : ℕ) : ℤ)))))
      (paramodVec4 0 0 1 0) (paramodVec4 0 ((p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ)) 0 0) := rfl

/-- Similitude projection of `paramodThetaPrimeCoset`. -/
@[simp] theorem paramodThetaPrimeCoset_sim (p : ℕ) [Fact p.Prime] (n : ℕ) (o : Option (ZMod p)) :
    (paramodThetaPrimeCoset p n o).sim = 1 := by cases o <;> rfl

private lemma paramodExp_eval (n : ℕ) (i j : Fin 4) :
    paramodExp n i j = paramodMat4
      (paramodVec4 0 (n : ℤ) 0 0) (paramodVec4 0 0 0 (-(n : ℤ)))
      (paramodVec4 0 (n : ℤ) 0 0) (paramodVec4 (n : ℤ) (n : ℤ) (n : ℤ) 0) i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Conjugation by $\eta_{\mathrm{mat}}^{-1}$ maps $K(p^{n+2})$ into $K(p^n)$ for every $n \ge 0$,
and $\eta_{\mathrm{mat}}$ commutes entrywise with every $\theta$-coset matrix and shifts every
$\theta'$-coset matrix from level $n$ to level $n + 2$. -/
theorem paramod_etaMat_conj_mem (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (∀ k ∈ paramodGroup p (n + 2),
        (paramodEtaMat p)⁻¹ * k * paramodEtaMat p ∈ paramodGroup p n) ∧
      (∀ o : Option (ZMod p),
        paramodEtaMat p * paramodThetaCoset p o = paramodThetaCoset p o * paramodEtaMat p) ∧
      (∀ o : Option (ZMod p),
        paramodEtaMat p * paramodThetaPrimeCoset p n o =
          paramodThetaPrimeCoset p (n + 2) o * paramodEtaMat p) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [paramodGroup_mem_iff] at hk ⊢
    refine ⟨by simp [hk.1], fun i j ↦ ?_⟩
    have hentry : ∀ i j : Fin 4, ((paramodEtaMat p)⁻¹ * k * paramodEtaMat p).mat i j =
        (p : ℚ_[p]) ^ (paramodVec4 (0 : ℤ) 1 0 (-1) i) * k.mat i j *
          (p : ℚ_[p]) ^ (paramodVec4 (0 : ℤ) (-1) 0 1 j) := by
      refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩
      all_goals
        (simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodEtaMat_mat, paramodEtaMat_sim,
          Units.val_one, inv_one, one_smul, sympJ_entry_eq, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.neg_apply, Fin.sum_univ_four, paramodMat4_apply,
          paramodVec4_zero, paramodVec4_one, paramodVec4_two, paramodVec4_three, zpow_zero,
          zpow_one, zpow_neg_one]; ring)
    rw [hentry i j, norm_mul, norm_mul, Padic.norm_p_zpow, Padic.norm_p_zpow]
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hk.2 i j)
        (paramod_padic_zpow_nonneg p (-(paramodVec4 (0 : ℤ) 1 0 (-1) i))))
      (paramod_padic_zpow_nonneg p (-(paramodVec4 (0 : ℤ) (-1) 0 1 j)))
    rw [← zpow_add₀ hp0, ← zpow_add₀ hp0] at hprod
    refine hprod.trans (paramod_padic_zpow_mono ?_)
    revert i j
    refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
      refine fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals
      (simp only [paramodExp_eval, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
        paramodVec4_two, paramodVec4_three]; omega)
  · intro o
    ext : 1
    · cases o with
      | some c =>
        apply Matrix.ext
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
          refine fin4_all ⟨?_, ?_, ?_, ?_⟩
        all_goals
          (simp only [paramodGSp4_mul_mat, paramodEtaMat_mat, paramodThetaCoset_mat_some,
            paramodMat4_apply, paramodVec4_zero, paramodVec4_one, paramodVec4_two,
            paramodVec4_three, Matrix.mul_apply, Fin.sum_univ_four]; first | done | ring)
      | none =>
        apply Matrix.ext
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
          refine fin4_all ⟨?_, ?_, ?_, ?_⟩
        all_goals
          (simp only [paramodGSp4_mul_mat, paramodEtaMat_mat, paramodThetaCoset_mat_none,
            paramodMat4_apply, paramodVec4_zero, paramodVec4_one, paramodVec4_two,
            paramodVec4_three, Matrix.mul_apply, Fin.sum_univ_four]; first | done | ring)
    · simp [paramodEtaMat_sim]
  · intro o
    have hz1 : (p : ℚ_[p])⁻¹ = (p : ℚ_[p]) ^ (-1 : ℤ) := (zpow_neg_one _).symm
    have hz2 : (p : ℚ_[p]) = (p : ℚ_[p]) ^ (1 : ℤ) := (zpow_one _).symm
    ext : 1
    · cases o with
      | some c =>
        have hc13 : (p : ℚ_[p])⁻¹ * ((c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ))) =
            (c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-((n + 2 : ℕ) + 1 : ℤ)) * (p : ℚ_[p]) := by
          calc (p : ℚ_[p])⁻¹ * ((c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ)))
              = (c.val : ℚ_[p]) * ((p : ℚ_[p]) ^ (-1 : ℤ) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ))) := by
                rw [hz1]; ring
            _ = (c.val : ℚ_[p]) *
                  ((p : ℚ_[p]) ^ (-(n + 2 + 1 : ℤ)) * (p : ℚ_[p]) ^ (1 : ℤ)) := by
                rw [← zpow_add₀ hpq, ← zpow_add₀ hpq]; congr 2; omega
            _ = (c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-((n + 2 : ℕ) + 1 : ℤ)) * (p : ℚ_[p]) := by
                rw [← hz2]; push_cast; ring
        apply Matrix.ext
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
          refine fin4_all ⟨?_, ?_, ?_, ?_⟩
        all_goals
          simp only [paramodGSp4_mul_mat, paramodEtaMat_mat, paramodThetaPrimeCoset_mat_some,
            paramodMat4_apply, paramodVec4_zero, paramodVec4_one, paramodVec4_two,
            paramodVec4_three, Matrix.mul_apply, Fin.sum_univ_four, mul_zero, zero_mul, add_zero,
            zero_add, one_mul, mul_one, hc13]
      | none =>
        have hs13 : -((p : ℚ_[p])⁻¹ * (p : ℚ_[p]) ^ (-((n + 1 : ℕ) : ℤ))) =
            -((p : ℚ_[p]) ^ (-((n + 2 + 1 : ℕ) : ℤ)) * (p : ℚ_[p])) := by
          congr 1; rw [hz1, ← zpow_add₀ hpq]; nth_rw 3 [hz2]
          rw [← zpow_add₀ hpq]; congr 1; omega
        have hs31 : (p : ℚ_[p]) * (p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) =
            (p : ℚ_[p]) ^ ((n + 2 + 1 : ℕ) : ℤ) * (p : ℚ_[p])⁻¹ := by
          nth_rw 1 [hz2]; rw [hz1, ← zpow_add₀ hpq, ← zpow_add₀ hpq]; congr 1; omega
        apply Matrix.ext
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
          refine fin4_all ⟨?_, ?_, ?_, ?_⟩
        all_goals
          simp only [paramodGSp4_mul_mat, paramodEtaMat_mat, paramodThetaPrimeCoset_mat_none,
            paramodMat4_apply, paramodVec4_zero, paramodVec4_one, paramodVec4_two,
            paramodVec4_three, Matrix.mul_apply, Fin.sum_univ_four, mul_zero, zero_mul, add_zero,
            zero_add, mul_one, mul_neg, neg_mul, neg_zero, hs13, hs31]
    · simp [paramodEtaMat_sim, paramodThetaPrimeCoset_sim]

private lemma paramod_coset_perm_thetaPrime {p : ℕ} [Fact p.Prime] (n : ℕ)
    (k : ParamodGSp4 ℚ_[p]) (hk : k ∈ paramodGroup p (n + 1)) :
    ∃ σ : Equiv.Perm (Option (ZMod p)),
      ∀ o : Option (ZMod p),
        (paramodThetaPrimeCoset p n (σ o))⁻¹ * (k * paramodThetaPrimeCoset p n o) ∈
          paramodGroup p n := by
  let H := (paramodGroup p n).subgroupOf (paramodGroup p (n + 1))
  let rep : Option (ZMod p) → paramodGroup p (n + 1) := fun o ↦
    match o with
    | some c => ⟨paramodCosetR p n c, paramodCosetR_mem p n c⟩
    | none => ⟨paramodCosetS p (n + 1), paramodCosetS_mem p (n + 1)⟩
  let e : Option (ZMod p) ≃ (paramodGroup p (n + 1) ⧸ H) :=
    Equiv.ofBijective _ (paramod_Kpn1_coset_bijective p n)
  let mulK : Equiv.Perm (paramodGroup p (n + 1) ⧸ H) :=
    MulAction.toPerm (⟨k, hk⟩ : paramodGroup p (n + 1))
  refine ⟨e.trans (mulK.trans e.symm), fun o ↦ ?_⟩
  have h1 : (QuotientGroup.mk (rep (e.symm (mulK (e o)))) : paramodGroup p (n + 1) ⧸ H) =
      (QuotientGroup.mk (⟨k, hk⟩ * rep o) : paramodGroup p (n + 1) ⧸ H) :=
    e.apply_symm_apply (mulK (e o))
  rw [QuotientGroup.eq] at h1
  have hrep : ∀ x, (rep x).1 = paramodThetaPrimeCoset p n x := fun x ↦ by cases x <;> rfl
  change (rep _).1⁻¹ * (k * (rep o).1) ∈ paramodGroup p n at h1
  simpa [hrep] using h1

private noncomputable def auxAL (p : ℕ) [hp : Fact p.Prime] (m : ℕ) : ParamodGSp4 ℚ_[p] where
  mat := paramodMat4
    (paramodVec4 0 0 0 1)
    (paramodVec4 0 0 1 0)
    (paramodVec4 0 (-((p : ℚ_[p]) ^ (m : ℤ))) 0 0)
    (paramodVec4 (-((p : ℚ_[p]) ^ (m : ℤ))) 0 0 0)
  sim := Units.mk0 ((p : ℚ_[p]) ^ (m : ℤ)) (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  is_symp := by
    change _ * paramodSympJ ℚ_[p] * _ = _
    rw [sympJ_entry_eq]
    apply Matrix.ext
    refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
      refine fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Fin.sum_univ_four, Units.val_mk0, smul_eq_mul, paramodMat4_apply, paramodVec4_zero,
        paramodVec4_one, paramodVec4_two, paramodVec4_three]; ring)

private lemma auxAL_conj_mem {p : ℕ} [hp : Fact p.Prime] (m : ℕ) (k : ParamodGSp4 ℚ_[p]) :
    auxAL p m * k * (auxAL p m)⁻¹ ∈ paramodGroup p m ↔ k ∈ paramodGroup p m := by
  have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  have hinv_l : ((p : ℚ_[p]) ^ (m : ℤ))⁻¹ * (p : ℚ_[p]) ^ (m : ℤ) = 1 :=
    inv_mul_cancel₀ (zpow_ne_zero _ hpq)
  have hcancel : ∀ x : ℚ_[p],
      (p : ℚ_[p]) ^ (m : ℤ) * x * ((p : ℚ_[p]) ^ (m : ℤ))⁻¹ = x := fun x ↦ by
    rw [mul_right_comm, mul_inv_cancel₀ (zpow_ne_zero _ hpq), one_mul]
  have hdir : ∀ g ∈ paramodGroup p m, auxAL p m * g * (auxAL p m)⁻¹ ∈ paramodGroup p m := by
    intro g hg
    rw [paramodGroup_mem_iff] at hg ⊢
    refine ⟨by simp [hg.1], fun i j ↦ ?_⟩
    have hmul : ∀ i j : Fin 4, (auxAL p m * g * (auxAL p m)⁻¹).mat i j =
        (paramodVec4
          (paramodVec4 1 1 (-((p : ℚ_[p]) ^ (-(m : ℤ)))) (-((p : ℚ_[p]) ^ (-(m : ℤ)))) j)
          (paramodVec4 1 1 (-((p : ℚ_[p]) ^ (-(m : ℤ)))) (-((p : ℚ_[p]) ^ (-(m : ℤ)))) j)
          (paramodVec4 (-((p : ℚ_[p]) ^ (m : ℤ))) (-((p : ℚ_[p]) ^ (m : ℤ))) 1 1 j)
          (paramodVec4 (-((p : ℚ_[p]) ^ (m : ℤ))) (-((p : ℚ_[p]) ^ (m : ℤ))) 1 1 j) i) *
          g.mat (Fin.rev i) (Fin.rev j) := by
      refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩
      all_goals
        (simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, auxAL, Units.val_mk0, sympJ_entry_eq,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
          Fin.sum_univ_four, smul_eq_mul, paramodMat4_apply, paramodVec4_zero,
          paramodVec4_one, paramodVec4_two, paramodVec4_three, fin4_rev_vals.1, fin4_rev_vals.2.1,
          fin4_rev_vals.2.2.1, fin4_rev_vals.2.2.2, zpow_neg, mul_zero, zero_mul, add_zero,
          zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg, hinv_l, hcancel];
         first | done | ring)
    rw [hmul i j, norm_mul]
    have hsub := hg.2 (Fin.rev i) (Fin.rev j)
    revert i j
    refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
      refine fin4_all ⟨?_, ?_, ?_, ?_⟩
    all_goals
      (intro hsub
       simp only [paramodExp_eval, paramodMat4_apply, paramodVec4_zero, paramodVec4_one,
         paramodVec4_two, paramodVec4_three, fin4_rev_vals.1, fin4_rev_vals.2.1,
         fin4_rev_vals.2.2.1, fin4_rev_vals.2.2.2] at hsub ⊢
       first
         | (rw [norm_one, one_mul]; exact hsub)
         | (rw [norm_neg, Padic.norm_p_zpow]
            exact (mul_le_mul_of_nonneg_left hsub (paramod_padic_zpow_nonneg p _)).trans
              (by rw [← zpow_add₀ hp0]; exact paramod_padic_zpow_mono (by omega))))
  have hsq : auxAL p m * auxAL p m =
      paramodCenterMat (Units.mk0 (-((p : ℚ_[p]) ^ (m : ℤ)))
        (neg_ne_zero.mpr (zpow_ne_zero _ hpq))) := by
    ext : 1
    · rw [paramodGSp4_mul_mat, paramodCenterMat_mat]
      apply Matrix.ext
      refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩
      all_goals simp [auxAL, Matrix.mul_apply, Fin.sum_univ_four]
    · ext; rw [paramodGSp4_mul_sim, paramodCenterMat_sim]; simp [auxAL]
  have hcomm : auxAL p m * (auxAL p m * k * (auxAL p m)⁻¹) * (auxAL p m)⁻¹ = k := by
    have hc := (paramod_gsp4_center_comm_and_sim ℚ_[p]
      (Units.mk0 (-((p : ℚ_[p]) ^ (m : ℤ))) (neg_ne_zero.mpr (zpow_ne_zero _ hpq))) k).1
    calc auxAL p m * (auxAL p m * k * (auxAL p m)⁻¹) * (auxAL p m)⁻¹
        = (auxAL p m * auxAL p m) * k * (auxAL p m * auxAL p m)⁻¹ := by group
      _ = paramodCenterMat _ * k * (paramodCenterMat _)⁻¹ := by rw [hsq]
      _ = k * paramodCenterMat _ * (paramodCenterMat _)⁻¹ := by rw [hc]
      _ = k := by group
  exact ⟨fun h ↦ hcomm ▸ hdir _ h, hdir k⟩

private lemma paramod_coset_perm_theta {p : ℕ} [hp : Fact p.Prime] (n : ℕ)
    (k : ParamodGSp4 ℚ_[p]) (hk : k ∈ paramodGroup p (n + 1)) :
    ∃ σ : Equiv.Perm (Option (ZMod p)),
      ∀ o : Option (ZMod p),
        (paramodThetaCoset p (σ o))⁻¹ * (k * paramodThetaCoset p o) ∈ paramodGroup p n := by
  have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hid : ∀ o : Option (ZMod p),
      auxAL p (n + 1) * paramodThetaPrimeCoset p n o * (auxAL p n)⁻¹ = paramodThetaCoset p o := by
    intro o
    have hinv_n : ((p : ℚ_[p]) ^ (n : ℤ))⁻¹ * (p : ℚ_[p]) ^ (n : ℤ) = 1 :=
      inv_mul_cancel₀ (zpow_ne_zero _ hpq)
    have hstep : (p : ℚ_[p]) ^ (n : ℤ) * (p : ℚ_[p]) * ((p : ℚ_[p]) ^ (n : ℤ))⁻¹ =
        (p : ℚ_[p]) := by
      rw [mul_comm ((p : ℚ_[p]) ^ (n : ℤ)), mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero _ hpq), mul_one]
    have hpn1 : (p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) * ((p : ℚ_[p]) ^ (n : ℤ))⁻¹ = (p : ℚ_[p]) := by
      rw [Nat.cast_add, Nat.cast_one, zpow_add₀ hpq, zpow_one, hstep]
    ext : 1
    · cases o with
      | some c =>
        have h20 : -((p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) *
            ((c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ)))) = -(c.val : ℚ_[p]) := by
          have hmul : (p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ)) = 1 := by
            rw [Nat.cast_add, Nat.cast_one, ← zpow_add₀ hpq]; norm_num
          calc -((p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) *
                ((c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ))))
              = -(c.val : ℚ_[p]) *
                  ((p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ))) := by ring
            _ = -(c.val : ℚ_[p]) := by rw [hmul, mul_one]
        apply Matrix.ext
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
          refine fin4_all ⟨?_, ?_, ?_, ?_⟩
        all_goals
          simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodThetaPrimeCoset_mat_some,
            paramodThetaCoset_mat_some, auxAL, Units.val_mk0, sympJ_entry_eq, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Fin.sum_univ_four,
            smul_eq_mul, paramodMat4_apply, paramodVec4_zero, paramodVec4_one, paramodVec4_two,
            paramodVec4_three, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
            neg_mul, mul_neg, neg_neg, neg_zero, hinv_n, hpn1, h20]
      | none =>
        have h20 : (p : ℚ_[p]) ^ ((n + 1 : ℕ) : ℤ) * (p : ℚ_[p]) ^ (-((n + 1 : ℕ) : ℤ)) = 1 := by
          rw [← zpow_add₀ hpq, add_neg_cancel, zpow_zero]
        apply Matrix.ext
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
          refine fin4_all ⟨?_, ?_, ?_, ?_⟩
        all_goals
          simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodThetaPrimeCoset_mat_none,
            paramodThetaCoset_mat_none, auxAL, Units.val_mk0, sympJ_entry_eq, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Fin.sum_univ_four,
            smul_eq_mul, paramodMat4_apply, paramodVec4_zero, paramodVec4_one, paramodVec4_two,
            paramodVec4_three, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
            neg_mul, mul_neg, neg_neg, neg_zero, hinv_n, hpn1, h20]
    · ext
      simp only [paramodGSp4_mul_sim, paramodGSp4_inv_sim, Units.val_mul, Units.val_inv_eq_inv_val,
        auxAL, Units.val_mk0, paramodThetaPrimeCoset_sim, paramodThetaCoset_sim, mul_one]
      exact hpn1
  have hk' : (auxAL p (n + 1))⁻¹ * k * auxAL p (n + 1) ∈ paramodGroup p (n + 1) := by
    rw [← auxAL_conj_mem (n + 1)]
    have : auxAL p (n + 1) * ((auxAL p (n + 1))⁻¹ * k * auxAL p (n + 1)) * (auxAL p (n + 1))⁻¹ =
        k := by group
    simpa [this] using hk
  obtain ⟨σ, hσ⟩ := paramod_coset_perm_thetaPrime n _ hk'
  refine ⟨σ, fun o ↦ ?_⟩
  rw [← hid (σ o), ← hid o]
  have heq : (auxAL p (n + 1) * paramodThetaPrimeCoset p n (σ o) * (auxAL p n)⁻¹)⁻¹ *
      (k * (auxAL p (n + 1) * paramodThetaPrimeCoset p n o * (auxAL p n)⁻¹)) =
      auxAL p n * ((paramodThetaPrimeCoset p n (σ o))⁻¹ *
        (((auxAL p (n + 1))⁻¹ * k * auxAL p (n + 1)) * paramodThetaPrimeCoset p n o)) *
      (auxAL p n)⁻¹ := by group
  rw [heq]
  exact (auxAL_conj_mem n _).mpr (hσ o)

/-- The $K(p^n)$-fixed subspace $V(n) = V^{K(p^n)}$ of a representation
$\rho : \mathrm{GSp}_4(\mathbb{Q}_p) \to \mathrm{End}_K(V)$. -/
@[expose]
def paramodFixedSubspace {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) : Submodule K V where
  carrier := { v | ∀ k ∈ paramodGroup p n, ρ k v = v }
  zero_mem' k _ := map_zero (ρ k)
  add_mem' {x y} hx hy k hk := by rw [map_add, hx k hk, hy k hk]
  smul_mem' c {x} hx k hk := by rw [map_smul, hx k hk]

/-- The level-raising operator $\eta : V(n) \to V(n + 2)$ given by
$v \mapsto \rho(\eta_{\mathrm{mat}}) v$. -/
@[expose]
noncomputable def paramodEtaOp {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) :
    paramodFixedSubspace ρ n →ₗ[K] paramodFixedSubspace ρ (n + 2) where
  toFun v :=
    ⟨ρ (paramodEtaMat p) v.1, fun k hk ↦ by
      have hconj := (paramod_etaMat_conj_mem p n).1 k hk
      calc ρ k (ρ (paramodEtaMat p) v.1)
          = ρ (k * paramodEtaMat p) v.1 := by rw [map_mul]; rfl
        _ = ρ (paramodEtaMat p * ((paramodEtaMat p)⁻¹ * k * paramodEtaMat p)) v.1 := by
            congr 1; group
        _ = ρ (paramodEtaMat p) (ρ ((paramodEtaMat p)⁻¹ * k * paramodEtaMat p) v.1) := by
            rw [map_mul]; rfl
        _ = ρ (paramodEtaMat p) v.1 := by rw [v.2 _ hconj]⟩
  map_add' x y := Subtype.ext (map_add (ρ (paramodEtaMat p)) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (ρ (paramodEtaMat p)) c x.1)

private lemma paramod_sum_coset_fixed {p : ℕ} [Fact p.Prime] [NeZero p] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) (f : Option (ZMod p) → ParamodGSp4 ℚ_[p])
    (hperm : ∀ k ∈ paramodGroup p (n + 1), ∃ σ : Equiv.Perm (Option (ZMod p)),
      ∀ o, (f (σ o))⁻¹ * (k * f o) ∈ paramodGroup p n)
    (v : paramodFixedSubspace ρ n) (k : ParamodGSp4 ℚ_[p]) (hk : k ∈ paramodGroup p (n + 1)) :
    ρ k (∑ o : Option (ZMod p), ρ (f o) v.1) = ∑ o : Option (ZMod p), ρ (f o) v.1 := by
  obtain ⟨σ, hσ⟩ := hperm k hk
  rw [map_sum]
  calc ∑ o : Option (ZMod p), ρ k (ρ (f o) v.1)
      = ∑ o : Option (ZMod p), ρ (f (σ o)) v.1 := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        calc ρ k (ρ (f o) v.1) = ρ (k * f o) v.1 := by rw [map_mul]; rfl
          _ = ρ (f (σ o) * ((f (σ o))⁻¹ * (k * f o))) v.1 := by congr 1; group
          _ = ρ (f (σ o)) (ρ ((f (σ o))⁻¹ * (k * f o)) v.1) := by rw [map_mul]; rfl
          _ = ρ (f (σ o)) v.1 := by rw [v.2 _ (hσ o)]
    _ = ∑ o : Option (ZMod p), ρ (f o) v.1 := Equiv.sum_comp σ (fun o ↦ ρ (f o) v.1)

/-- The level-raising operator $\theta' : V(n) \to V(n + 1)$ given by summing over the $p + 1$
left cosets $K(p^{n+1}) / (K(p^{n+1}) \cap K(p^n))$. -/
@[expose]
noncomputable def paramodThetaPrimeOp {p : ℕ} [hp : Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) :
    paramodFixedSubspace ρ n →ₗ[K] paramodFixedSubspace ρ (n + 1) :=
  have : NeZero p := ⟨hp.out.ne_zero⟩
  { toFun := fun v ↦
      ⟨∑ o : Option (ZMod p), ρ (paramodThetaPrimeCoset p n o) v.1,
        fun k hk ↦ by
          exact paramod_sum_coset_fixed ρ n (paramodThetaPrimeCoset p n)
            (paramod_coset_perm_thetaPrime n) v k hk⟩
    map_add' := fun x y ↦ Subtype.ext (by simp [Finset.sum_add_distrib])
    map_smul' := fun c x ↦ Subtype.ext (by simp [Finset.smul_sum]) }

/-- The level-raising operator $\theta : V(n) \to V(n + 1)$ given by summing over the $p + 1$
coset matrices `paramodThetaCoset p o`. -/
@[expose]
noncomputable def paramodThetaOp {p : ℕ} [hp : Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) :
    paramodFixedSubspace ρ n →ₗ[K] paramodFixedSubspace ρ (n + 1) :=
  have : NeZero p := ⟨hp.out.ne_zero⟩
  { toFun := fun v ↦
      ⟨∑ o : Option (ZMod p), ρ (paramodThetaCoset p o) v.1,
        fun k hk ↦ by
          exact paramod_sum_coset_fixed ρ n (paramodThetaCoset p)
            (paramod_coset_perm_theta n) v k hk⟩
    map_add' := fun x y ↦ Subtype.ext (by simp [Finset.sum_add_distrib])
    map_smul' := fun c x ↦ Subtype.ext (by simp [Finset.smul_sum]) }

/-- Action formula for $\eta$ on underlying vectors. -/
@[simp] theorem paramodEtaOp_val {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) (v : paramodFixedSubspace ρ n) :
    (paramodEtaOp ρ n v).1 = ρ (paramodEtaMat p) v.1 := rfl

/-- Action formula for $\theta'$ on underlying vectors. -/
theorem paramodThetaPrimeOp_val {p : ℕ} [hp : Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) (v : paramodFixedSubspace ρ n) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    (paramodThetaPrimeOp ρ n v).1 =
      ∑ o : Option (ZMod p), ρ (paramodThetaPrimeCoset p n o) v.1 := rfl

/-- Action formula for $\theta$ on underlying vectors. -/
theorem paramodThetaOp_val {p : ℕ} [hp : Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) (v : paramodFixedSubspace ρ n) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    (paramodThetaOp ρ n v).1 =
      ∑ o : Option (ZMod p), ρ (paramodThetaCoset p o) v.1 := rfl

/-- The level-2 raising operator $\eta : V(n) \to V(n + 2)$ is always injective. -/
theorem paramod_etaOp_injective {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) :
    Function.Injective (paramodEtaOp ρ n) := by
  intro x y hxy
  have hval : ρ (paramodEtaMat p) x.1 = ρ (paramodEtaMat p) y.1 := congrArg Subtype.val hxy
  apply Subtype.ext
  calc x.1 = ρ (1 : ParamodGSp4 ℚ_[p]) x.1 := by rw [map_one]; rfl
    _ = ρ ((paramodEtaMat p)⁻¹ * paramodEtaMat p) x.1 := by rw [inv_mul_cancel]
    _ = ρ (paramodEtaMat p)⁻¹ (ρ (paramodEtaMat p) x.1) := by rw [map_mul]; rfl
    _ = ρ (paramodEtaMat p)⁻¹ (ρ (paramodEtaMat p) y.1) := by rw [hval]
    _ = ρ ((paramodEtaMat p)⁻¹ * paramodEtaMat p) y.1 := by rw [map_mul]; rfl
    _ = y.1 := by rw [inv_mul_cancel, map_one]; rfl

/-- Exact commutation of the level-raising operators $\theta$ and $\theta'$ with $\eta$ on every
representation of $\mathrm{GSp}_4(\mathbb{Q}_p)$: $\eta \circ \theta = \theta \circ \eta$ and
$\eta \circ \theta' = \theta' \circ \eta$. -/
theorem paramod_level_raising_eta_comm {p : ℕ} [hp : Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) :
    (paramodEtaOp ρ (n + 1)).comp (paramodThetaOp ρ n) =
        (paramodThetaOp ρ (n + 2)).comp (paramodEtaOp ρ n) ∧
      (paramodEtaOp ρ (n + 1)).comp (paramodThetaPrimeOp ρ n) =
        (paramodThetaPrimeOp ρ (n + 2)).comp (paramodEtaOp ρ n) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨?_, ?_⟩
  · ext v
    simp only [LinearMap.comp_apply, paramodEtaOp, paramodThetaOp, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    calc ρ (paramodEtaMat p) (ρ (paramodThetaCoset p o) v.1)
        = ρ (paramodEtaMat p * paramodThetaCoset p o) v.1 := by rw [map_mul]; rfl
      _ = ρ (paramodThetaCoset p o * paramodEtaMat p) v.1 := by
          rw [(paramod_etaMat_conj_mem p n).2.1 o]
      _ = ρ (paramodThetaCoset p o) (ρ (paramodEtaMat p) v.1) := by rw [map_mul]; rfl
  · ext v
    simp only [LinearMap.comp_apply, paramodEtaOp, paramodThetaPrimeOp, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    calc ρ (paramodEtaMat p) (ρ (paramodThetaPrimeCoset p n o) v.1)
        = ρ (paramodEtaMat p * paramodThetaPrimeCoset p n o) v.1 := by rw [map_mul]; rfl
      _ = ρ (paramodThetaPrimeCoset p (n + 2) o * paramodEtaMat p) v.1 := by
          rw [(paramod_etaMat_conj_mem p n).2.2 o]
      _ = ρ (paramodThetaPrimeCoset p (n + 2) o) (ρ (paramodEtaMat p) v.1) := by
          rw [map_mul]; rfl

end LevelRaisingOperators

/-! ### 3. Generic Dimension Formula and Iwahori-Spherical Classification -/

section GenericDimensionFormulaAndIwahoriTable

/-- Roberts--Schmidt paramodular fixed-vector dimension formula
$\dim V^{K(p^n)} = \lfloor (n - a + 2)^2 / 4 \rfloor$ ($n \ge a$) for a generic irreducible
admissible representation of $\mathrm{GSp}_4(\mathbb{Q}_p)$ with paramodular conductor $a$. -/
@[expose]
def paramodGenericDim (a n : ℕ) : ℕ :=
  if n < a then 0 else ((n - a + 2) ^ 2) / 4

/-- Siegel-parabolic (and Saito--Kurokawa) paramodular dimension formula
$\lfloor (n - a) / 2 \rfloor + 1$ ($n \ge a$). -/
@[expose]
def paramodSiegelDim (a n : ℕ) : ℕ :=
  if n < a then 0 else (n - a) / 2 + 1

/-- Klingen-parabolic paramodular dimension formula $n - a + 1$ ($n \ge a$). -/
@[expose]
def paramodKlingenDim (a n : ℕ) : ℕ :=
  if n < a then 0 else n - a + 1

/-- The generic paramodular dimension vanishes strictly below the conductor $a$. -/
@[simp] theorem paramodGenericDim_of_lt {a n : ℕ} (h : n < a) :
    paramodGenericDim a n = 0 := by simp [paramodGenericDim, h]

/-- The generic paramodular dimension at the minimal conductor $n = a$ equals $1$. -/
@[simp] theorem paramodGenericDim_self (a : ℕ) : paramodGenericDim a a = 1 := by
  simp [paramodGenericDim]

/-- Finite set of oldspace operator monomial exponent triples $(i, j, k)$ for
$\theta^i (\theta')^j \eta^k$ of total level shift $i + j + 2 k = m$. -/
@[expose]
def paramodMonomialSet (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ Finset.range (m / 2 + 1)).filter
    (fun t ↦ t.1.1 + t.1.2 + 2 * t.2 = m) |>.map
    ⟨fun t ↦ (t.1.1, t.1.2, t.2), fun a b h ↦ by
      rcases a with ⟨⟨a1, a2⟩, a3⟩; rcases b with ⟨⟨b1, b2⟩, b3⟩; simp_all⟩

private lemma paramod_flag_sum_formula (m : ℕ) :
    ∑ k ∈ Finset.range (m / 2 + 1), (m - 2 * k + 1) = ((m + 2) ^ 2) / 4 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | m' + 2 =>
      have hdiv : (m' + 2) / 2 = m' / 2 + 1 := by omega
      rw [hdiv, Finset.sum_range_succ']
      have hshift : ∑ k ∈ Finset.range (m' / 2 + 1), (m' + 2 - 2 * (k + 1) + 1) =
          ∑ k ∈ Finset.range (m' / 2 + 1), (m' - 2 * k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by omega
      rw [hshift, ih m' (by omega)]
      have hsq : (m' + 2 + 2) ^ 2 = (m' + 2) ^ 2 + 4 * (m' + 3) := by ring
      rw [hsq, Nat.add_mul_div_left _ _ (by norm_num : 0 < 4)]
      simp

/-- Exact combinatorial bijection showing that the number of degree-$m$ oldspace monomials
$\theta^i (\theta')^j \eta^k$ ($i + j + 2k = m$) equals `paramodGenericDim a (a + m)`. -/
theorem paramod_monomial_card_eq_genericDim (a m : ℕ) :
    (paramodMonomialSet m).card = paramodGenericDim a (a + m) := by
  have hgen : paramodGenericDim a (a + m) = ((m + 2) ^ 2) / 4 := by simp [paramodGenericDim]
  rw [hgen, ← paramod_flag_sum_formula m]
  unfold paramodMonomialSet
  rw [Finset.card_map]
  set S := ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ Finset.range (m / 2 + 1)).filter
    (fun t ↦ t.1.1 + t.1.2 + 2 * t.2 = m)
  have hpart : S.card =
      ∑ k ∈ Finset.range (m / 2 + 1), (S.filter (fun t ↦ t.2 = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ht ↦ ⟨t.2,
        Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2, ht, rfl⟩,
        fun ⟨_, _, ht, _⟩ ↦ ht⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ m := by have := Finset.mem_range.mp hk; omega
  have hbij : (S.filter (fun t ↦ t.2 = k)).card = (Finset.range (m - 2 * k + 1)).card := by
    refine Finset.card_bij (fun t _ ↦ t.1.1)
      (fun t ht ↦ by
        have h1 := Finset.mem_filter.mp ht; have h2 := Finset.mem_filter.mp h1.1
        rw [Finset.mem_range]; omega)
      (fun t₁ ht₁ t₂ ht₂ hfst ↦ by
        have h1 := Finset.mem_filter.mp ht₁; have h2 := Finset.mem_filter.mp ht₂
        have e1 := (Finset.mem_filter.mp h1.1).2; have e2 := (Finset.mem_filter.mp h2.1).2
        rcases t₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases t₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only at hfst h1 h2 e1 e2
        have hb : b₁ = b₂ := by omega
        simp [hfst, hb, h1.2, h2.2])
      (fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact ⟨((i, m - 2 * k - i), k), by
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, trivial⟩, rfl⟩)
  rw [hbij, Finset.card_range]

private lemma genericDim_diff_step (m : ℕ) :
    ((m + 1 + 2) ^ 2) / 4 = ((m + 2) ^ 2) / 4 + ((m + 1) / 2 + 1) := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : (r + r + 1 + 2) ^ 2 = 4 * ((r + 1) * (r + 2)) + 1 := by ring
    have h2 : (r + r + 2) ^ 2 = 4 * ((r + 1) * (r + 1)) := by ring
    have h3 : (r + 1) * (r + 2) = (r + 1) * (r + 1) + (r + 1) := by ring
    omega
  · have h1 : (2 * r + 1 + 1 + 2) ^ 2 = 4 * ((r + 2) * (r + 2)) := by ring
    have h2 : (2 * r + 1 + 2) ^ 2 = 4 * ((r + 1) * (r + 2)) + 1 := by ring
    have h3 : (r + 2) * (r + 2) = (r + 1) * (r + 2) + (r + 2) := by ring
    omega

/-- Fundamental recurrences, low-level values ($1, 2, 4, 6, 9$), first-difference Siegel
identity, and Bruhat--Tits flag-orbit sum for `paramodGenericDim`. -/
theorem paramod_genericDim_recurrence_and_flag_sum (a m : ℕ) :
    paramodGenericDim a a = 1 ∧
      paramodGenericDim a (a + 1) = 2 ∧
      paramodGenericDim a (a + 2) = 4 ∧
      paramodGenericDim a (a + 3) = 6 ∧
      paramodGenericDim a (a + 4) = 9 ∧
      paramodGenericDim a (a + m + 2) = paramodGenericDim a (a + m) + (m + 3) ∧
      paramodGenericDim a (a + m + 1) - paramodGenericDim a (a + m) =
        paramodSiegelDim 0 (m + 1) ∧
      paramodGenericDim a (a + m) = ∑ k ∈ Finset.range (m / 2 + 1), (m - 2 * k + 1) := by
  refine ⟨by simp [paramodGenericDim], by simp [paramodGenericDim], by simp [paramodGenericDim],
    by simp [paramodGenericDim], by simp [paramodGenericDim], ?_, ?_, ?_⟩
  · have hlt : ¬ a + m + 2 < a := by omega
    have hsub : a + m + 2 - a = m + 2 := by omega
    have h1 : paramodGenericDim a (a + m + 2) = ((m + 2 + 2) ^ 2) / 4 := by
      simp [paramodGenericDim, hlt, hsub]
    have h2 : paramodGenericDim a (a + m) = ((m + 2) ^ 2) / 4 := by simp [paramodGenericDim]
    rw [h1, h2]
    have hsq : (m + 2 + 2) ^ 2 = (m + 2) ^ 2 + 4 * (m + 3) := by ring
    rw [hsq, Nat.add_mul_div_left _ _ (by norm_num : 0 < 4)]
  · have hlt : ¬ a + m + 1 < a := by omega
    have hsub : a + m + 1 - a = m + 1 := by omega
    have h1 : paramodGenericDim a (a + m + 1) = ((m + 1 + 2) ^ 2) / 4 := by
      simp [paramodGenericDim, hlt, hsub]
    have h2 : paramodGenericDim a (a + m) = ((m + 2) ^ 2) / 4 := by simp [paramodGenericDim]
    rw [h1, h2, genericDim_diff_step m]
    simp [paramodSiegelDim]
  · rw [paramod_flag_sum_formula]; simp [paramodGenericDim]

/-- The $17$ irreducible Iwahori-spherical representation types of $\mathrm{GSp}_4(\mathbb{Q}_p)$
(Sally--Tadić / Roberts--Schmidt Table A.12, Groups I--VI). -/
inductive ParamodIwahoriType : Type
  | typeI
  | typeIIa | typeIIb
  | typeIIIa | typeIIIb
  | typeIVa | typeIVb | typeIVc | typeIVd
  | typeVa | typeVb | typeVc | typeVd
  | typeVIa | typeVIb | typeVIc | typeVId
  deriving DecidableEq

/-- Generic predicate on the $17$ Iwahori-spherical representation types (true for the six
generic constituents I, IIa, IIIa, IVa, Va, VIa). -/
@[expose]
def paramodIwahoriIsGeneric : ParamodIwahoriType → Bool
  | .typeI | .typeIIa | .typeIIIa | .typeIVa | .typeVa | .typeVIa => true
  | _ => false

/-- Minimal paramodular conductor $a(\pi) \in \mathbb{N}$ of each Iwahori-spherical constituent
(`none` for Type VIb, which admits no nonzero paramodular vector at any level). -/
@[expose]
def paramodIwahoriConductor : ParamodIwahoriType → Option ℕ
  | .typeI => some 0
  | .typeIIa => some 1
  | .typeIIb => some 0
  | .typeIIIa => some 2
  | .typeIIIb => some 0
  | .typeIVa => some 3
  | .typeIVb => some 1
  | .typeIVc => some 2
  | .typeIVd => some 0
  | .typeVa => some 2
  | .typeVb => some 1
  | .typeVc => some 1
  | .typeVd => some 0
  | .typeVIa => some 2
  | .typeVIb => none
  | .typeVIc => some 1
  | .typeVId => some 0

/-- Exact paramodular dimension $\dim \pi^{K(p^n)}$ for every Iwahori-spherical irreducible
constituent $\pi$ in Roberts--Schmidt Table A.12. -/
@[expose]
def paramodIwahoriDim : ParamodIwahoriType → ℕ → ℕ
  | .typeI, n => paramodGenericDim 0 n
  | .typeIIa, n => paramodGenericDim 1 n
  | .typeIIb, n => paramodSiegelDim 0 n
  | .typeIIIa, n => paramodGenericDim 2 n
  | .typeIIIb, n => paramodKlingenDim 0 n
  | .typeIVa, n => paramodGenericDim 3 n
  | .typeIVb, n => paramodKlingenDim 1 n
  | .typeIVc, n => paramodSiegelDim 2 n
  | .typeIVd, _ => 1
  | .typeVa, n => paramodGenericDim 2 n
  | .typeVb, n => paramodSiegelDim 1 n
  | .typeVc, n => paramodSiegelDim 1 n
  | .typeVd, n => if n % 2 = 0 then 1 else 0
  | .typeVIa, n => paramodGenericDim 2 n
  | .typeVIb, _ => 0
  | .typeVIc, n => paramodSiegelDim 1 n
  | .typeVId, n => paramodSiegelDim 0 n

/-- Roberts--Schmidt Table A.12 consistency and exact Grothendieck-group additivity across all
five reducible unramified principal series decompositions (Groups II--VI) at every level $n$. -/
theorem paramod_iwahori_generic_and_grothendieck_additivity (n : ℕ) :
    (∀ t : ParamodIwahoriType, paramodIwahoriIsGeneric t = true →
      ∃ a : ℕ, paramodIwahoriConductor t = some a ∧
        paramodIwahoriDim t n = paramodGenericDim a n ∧
        paramodIwahoriDim t a = 1) ∧
      (paramodIwahoriDim .typeI n =
        paramodIwahoriDim .typeIIa n + paramodIwahoriDim .typeIIb n) ∧
      (paramodIwahoriDim .typeI n =
        paramodIwahoriDim .typeIIIa n + paramodIwahoriDim .typeIIIb n) ∧
      (paramodIwahoriDim .typeI n =
        paramodIwahoriDim .typeIVa n + paramodIwahoriDim .typeIVb n +
          paramodIwahoriDim .typeIVc n + paramodIwahoriDim .typeIVd n) ∧
      (paramodIwahoriDim .typeI n =
        paramodIwahoriDim .typeVa n + paramodIwahoriDim .typeVb n +
          paramodIwahoriDim .typeVc n + paramodIwahoriDim .typeVd n) ∧
      (paramodIwahoriDim .typeI n =
        paramodIwahoriDim .typeVIa n + paramodIwahoriDim .typeVIb n +
          paramodIwahoriDim .typeVIc n + paramodIwahoriDim .typeVId n) := by
  have hstep2 : ∀ m : ℕ, ((m + 2 + 2) ^ 2) / 4 = ((m + 2) ^ 2) / 4 + (m + 3) := fun m ↦ by
    have hsq : (m + 2 + 2) ^ 2 = (m + 2) ^ 2 + 4 * (m + 3) := by ring
    rw [hsq, Nat.add_mul_div_left _ _ (by norm_num : 0 < 4)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    cases t <;> simp_all [paramodIwahoriIsGeneric, paramodIwahoriConductor,
      paramodIwahoriDim, paramodGenericDim]
  · simp only [paramodIwahoriDim, paramodGenericDim, paramodSiegelDim]
    cases n with
    | zero => simp
    | succ m =>
      have := genericDim_diff_step m
      have h1 : ¬ m + 1 < 1 := by omega
      simp only [Nat.not_lt_zero, h1, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]; omega
  · simp only [paramodIwahoriDim, paramodGenericDim, paramodKlingenDim]
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have := hstep2 m
      have h2 : ¬ m + 2 < 2 := by omega
      simp only [Nat.not_lt_zero, h2, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]; omega
  · simp only [paramodIwahoriDim, paramodGenericDim, paramodKlingenDim, paramodSiegelDim]
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | m + 3 =>
      have := hstep2 (m + 1)
      have := genericDim_diff_step m
      have h3 : ¬ m + 3 < 3 := by omega
      have h2 : ¬ m + 3 < 2 := by omega
      have h1 : ¬ m + 3 < 1 := by omega
      simp only [Nat.not_lt_zero, h3, h2, h1, ↓reduceIte, Nat.sub_zero]
      have hs1 : m + 3 - 3 = m := by omega
      have hs2 : m + 3 - 1 = m + 2 := by omega
      have hs3 : m + 3 - 2 = m + 1 := by omega
      have ha : m + 3 + 2 = m + 1 + 2 + 2 := by omega
      rw [hs1, hs2, hs3, ha]; omega
  · simp only [paramodIwahoriDim, paramodGenericDim, paramodSiegelDim]
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have := hstep2 m
      have h2 : ¬ m + 2 < 2 := by omega
      have h1 : ¬ m + 2 < 1 := by omega
      simp only [Nat.not_lt_zero, h2, h1, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
      have hs1 : m + 2 - 1 = m + 1 := by omega
      rw [hs1]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h1 : (r + r + 2) % 2 = 0 := by omega
        simp [h1]; omega
      · simp; omega
  · simp only [paramodIwahoriDim, paramodGenericDim, paramodSiegelDim]
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have := hstep2 m
      have h2 : ¬ m + 2 < 2 := by omega
      have h1 : ¬ m + 2 < 1 := by omega
      simp only [Nat.not_lt_zero, h2, h1, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
      have hs1 : m + 2 - 1 = m + 1 := by omega
      rw [hs1]; omega

end GenericDimensionFormulaAndIwahoriTable

/-! ### 4. Prime-Parametric Ground Realizations and Sharpness Suite -/

section GroundRealizationsAndSharpness

/-- Ground realizations at primes $p \in \{2, 3, 5, 7\}$: exact Klingen index
$[K(1) : K(1) \cap K(p)] \in \{15, 40, 156, 400\}$, ascending index
$[K(p) : K(1) \cap K(p)] \in \{3, 4, 6, 8\}$, descending level-$1$ index
$[K(p) : K(p) \cap K(p^2)] \in \{12, 36, 150, 392\}$, and volume ratios
$p^2 + 1 \in \{5, 10, 26, 50\}$. -/
theorem paramod_ground_realizations_primes :
    (have : Fact (Nat.Prime 2) := ⟨by norm_num⟩;
      ((paramodGroup 2 1).subgroupOf (paramodGroup 2 0)).index = 15 ∧
      ((paramodGroup 2 0).subgroupOf (paramodGroup 2 1)).index = 3 ∧
      ((paramodGroup 2 2).subgroupOf (paramodGroup 2 1)).index = 12 ∧
      paramodVolRatio 2 1 = 5) ∧
    (have : Fact (Nat.Prime 3) := ⟨by norm_num⟩;
      ((paramodGroup 3 1).subgroupOf (paramodGroup 3 0)).index = 40 ∧
      ((paramodGroup 3 0).subgroupOf (paramodGroup 3 1)).index = 4 ∧
      ((paramodGroup 3 2).subgroupOf (paramodGroup 3 1)).index = 36 ∧
      paramodVolRatio 3 1 = 10) ∧
    (have : Fact (Nat.Prime 5) := ⟨by norm_num⟩;
      ((paramodGroup 5 1).subgroupOf (paramodGroup 5 0)).index = 156 ∧
      ((paramodGroup 5 0).subgroupOf (paramodGroup 5 1)).index = 6 ∧
      ((paramodGroup 5 2).subgroupOf (paramodGroup 5 1)).index = 150 ∧
      paramodVolRatio 5 1 = 26) ∧
    (have : Fact (Nat.Prime 7) := ⟨by norm_num⟩;
      ((paramodGroup 7 1).subgroupOf (paramodGroup 7 0)).index = 400 ∧
      ((paramodGroup 7 0).subgroupOf (paramodGroup 7 1)).index = 8 ∧
      ((paramodGroup 7 2).subgroupOf (paramodGroup 7 1)).index = 392 ∧
      paramodVolRatio 7 1 = 50) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    rw [paramod_relIndex_K1_Kp 2, paramod_relIndex_Kpn1_Kpn 2 0,
      paramod_relIndex_Kpn_Kpn1 2 1 (le_refl 1)]; simp [paramodVolRatio]
  · dsimp only
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [paramod_relIndex_K1_Kp 3, paramod_relIndex_Kpn1_Kpn 3 0,
      paramod_relIndex_Kpn_Kpn1 3 1 (le_refl 1)]; simp [paramodVolRatio]
  · dsimp only
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [paramod_relIndex_K1_Kp 5, paramod_relIndex_Kpn1_Kpn 5 0,
      paramod_relIndex_Kpn_Kpn1 5 1 (le_refl 1)]; simp [paramodVolRatio]
  · dsimp only
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rw [paramod_relIndex_K1_Kp 7, paramod_relIndex_Kpn1_Kpn 7 0,
      paramod_relIndex_Kpn_Kpn1 7 1 (le_refl 1)]; simp [paramodVolRatio]

/-- Four-way sharpness obstructions for local paramodular theory:
(i) $p I_4$ satisfies integral entry bounds yet fails $K(1)$ membership since
$\|\mu(p I_4)\|_p = p^{-2} \ne 1$;
(ii) $\eta_{\mathrm{mat}} \in \mathrm{Sp}_4(\mathbb{Q}_p)$ fails $K(p^n)$ membership for every
$n \ge 0$;
(iii) the non-generic Type VIb constituent admits zero paramodular vectors at all levels;
(iv) at level $a + 1$, the generic dimension strictly exceeds the Saito--Kurokawa dimension. -/
theorem paramod_sharpness_suite (p : ℕ) [hp : Fact p.Prime] :
    (let cP : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)
     ParamodMemEntries p 0 (paramodCenterMat cP).mat ∧
       paramodCenterMat cP ∉ paramodGroup p 0) ∧
    (∀ n : ℕ, paramodEtaMat p ∉ paramodGroup p n) ∧
    (∀ n : ℕ, paramodIwahoriDim .typeVIb n = 0) ∧
    (∀ a : ℕ, paramodSiegelDim a (a + 1) < paramodGenericDim a (a + 1)) := by
  have hp1 := paramod_padic_one_lt_real p
  refine ⟨?_, ?_, fun _ ↦ rfl, fun a ↦ by simp [paramodSiegelDim, paramodGenericDim]⟩
  · dsimp only
    set cP : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)
    have hcm : (paramodCenterMat cP).mat = (p : ℚ_[p]) • (1 : Matrix (Fin 4) (Fin 4) ℚ_[p]) := rfl
    have hcs : (paramodCenterMat cP).sim = cP * cP := rfl
    refine ⟨?_, fun hmem ↦ ?_⟩
    · refine fin4_all ⟨?_, ?_, ?_, ?_⟩ <;>
        refine fin4_all ⟨?_, ?_, ?_, ?_⟩
      all_goals (rw [hcm, paramodExp_eval]; simp [inv_le_one_of_one_le₀ hp1.le])
    · have hsim := ((paramodGroup_mem_iff p 0 _).mp hmem).1
      rw [hcs] at hsim
      simp only [Units.val_mul, norm_mul, cP, Units.val_mk0, Padic.norm_p] at hsim
      have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (paramod_padic_pos_real p)
      nlinarith
  · intro n hmem
    have h11 := ((paramodGroup_mem_iff p n _).mp hmem).2 1 1
    rw [paramodExp_eval] at h11
    have hval : (paramodEtaMat p).mat 1 1 = (p : ℚ_[p])⁻¹ := rfl
    rw [hval, norm_inv, Padic.norm_p, inv_inv] at h11
    simp only [paramodMat4_apply, paramodVec4_one, neg_zero, zpow_zero] at h11
    linarith

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
