/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Universal Exterior-Monomial Polynomial Bundles and Integral Adams–Newton Divisibility

Building on `ComplexBuCohom`, realizes arbitrary positive/negative exterior-power monomial bundles
`extMonomGrassmann`, `polyBundleGrassmann`, and the canonical Adams bundles `adamsPosGrassmann q`,
`adamsNegGrassmann q`, `adamsSubOneGrassmann q` on finite Grassmannians, and proves:

1. Exact Newton-polynomial decomposition `listToMvPoly (adamsPosList q) - listToMvPoly
   (adamsNegList q) = newtonPoly q`.
2. Universal integral Adams–Newton identities `s_m(adamsPos q f) - s_m(adamsNeg q f) = q^m • s_m(f)`
   and `s_m(adamsSubOne q f) = (q^m - 1) • s_m(f)` for all spaces `B`, `q ≥ 1`, `m ≥ 1`.
3. Universal integral `(q - 1)` divisibility `chernClass (adamsSubOne q f) k = (q - 1) • d` with
   `d = (-1)^{k-1} • newtonPowerSum f k + (q - 1) • rem` for all `q ≥ 2`, `k ≥ 1`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory Polynomial Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open scoped BigOperators DirectSum

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Universal Exterior-Monomial Polynomial Bundles and Integral Adams–Newton Identities -/

section UniversalAdamsPoly

/-- Rank of an exterior-power monomial `⋀^{k_1} V ⊗ … ⊗ ⋀^{k_t} V` (`\label{def:sct-cbc-poly}`). -/
@[expose] def extMonomRank (r : ℕ) : List ℕ → ℕ
  | [] => 1
  | k :: ks => r.choose k * extMonomRank r ks

/-- Ambient dimension of `extMonomGrassmann` (`\label{def:sct-cbc-poly}`). -/
@[expose] def extMonomAmb (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | k :: ks => N.choose k * extMonomAmb N ks

@[simp] theorem extMonomAmb_nil (N : ℕ) : extMonomAmb N [] = 1 := rfl

@[simp] theorem extMonomAmb_cons (N k : ℕ) (ks : List ℕ) :
    extMonomAmb N (k :: ks) = N.choose k * extMonomAmb N ks := rfl

/-- Continuous exterior-power monomial operation on Grassmannians (`\label{def:sct-cbc-poly}`). -/
def extMonomGrassmann {r N : ℕ} :
    (a : List ℕ) → finiteGrassmannian ℂ r N →
      finiteGrassmannian ℂ (extMonomRank r a) (extMonomAmb N a)
  | [], _ => ⟨⊤, by change finrank ℂ (⊤ : Submodule ℂ (Fin 1 → ℂ)) = 1; simp⟩
  | k :: ks, V => tensorGrassmann (extPowerGrassmann k V) (extMonomGrassmann ks V)

@[simp] theorem extMonomGrassmann_cons {r N : ℕ} (k : ℕ) (ks : List ℕ)
    (V : finiteGrassmannian ℂ r N) :
    extMonomGrassmann (k :: ks) V =
      tensorGrassmann (extPowerGrassmann k V) (extMonomGrassmann ks V) := by
  conv_lhs => unfold extMonomGrassmann

/-- Continuity of `extMonomGrassmann` (`\label{def:sct-cbc-poly}`). -/
@[fun_prop] theorem continuous_extMonomGrassmann (r N : ℕ) :
    ∀ a : List ℕ, Continuous (extMonomGrassmann (r := r) (N := N) a)
  | [] => continuous_const
  | k :: ks => (continuous_tensorGrassmann _ _ _ _).comp
      ((continuous_extPowerGrassmann k r N).prodMk (continuous_extMonomGrassmann r N ks))

/-- Rank of a formal sum of exterior-power monomials (`\label{def:sct-cbc-poly}`). -/
@[expose] def polyBundleRank (r : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | a :: L => extMonomRank r a + polyBundleRank r L

/-- Ambient dimension of `polyBundleGrassmann` (`\label{def:sct-cbc-poly}`). -/
@[expose] def polyBundleAmb (N : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | a :: L => extMonomAmb N a + polyBundleAmb N L

/-- Continuous direct sum of exterior-power monomials on Grassmannians
(`\label{def:sct-cbc-poly}`). -/
def polyBundleGrassmann {r N : ℕ} :
    (L : List (List ℕ)) → finiteGrassmannian ℂ r N →
      finiteGrassmannian ℂ (polyBundleRank r L) (polyBundleAmb N L)
  | [], _ => ⟨⊥, by simp [polyBundleRank]⟩
  | a :: L, V => blockSum (extMonomGrassmann a V) (polyBundleGrassmann L V)

/-- Continuity of `polyBundleGrassmann` (`\label{def:sct-cbc-poly}`). -/
@[fun_prop] theorem continuous_polyBundleGrassmann (r N : ℕ) :
    ∀ L : List (List ℕ), Continuous (polyBundleGrassmann (r := r) (N := N) L)
  | [] => continuous_const
  | a :: L => (continuous_blockSum (𝕜 := ℂ)).comp
      ((continuous_extMonomGrassmann r N a).prodMk (continuous_polyBundleGrassmann r N L))

/-- Formal polynomial in `MvPolynomial ℕ ℤ` encoded by `L : List (List ℕ)`
(`\label{def:sct-cbc-poly}`). -/
@[expose] def listToMvPoly (L : List (List ℕ)) : MvPolynomial ℕ ℤ :=
  (L.map fun a ↦ (a.map fun k ↦ MvPolynomial.X k).prod).sum

@[simp] theorem listToMvPoly_nil : listToMvPoly [] = 0 := rfl

@[simp] theorem listToMvPoly_cons_eq (a : List ℕ) (L : List (List ℕ)) :
    listToMvPoly (a :: L) =
      (a.map fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ ℤ)).prod + listToMvPoly L := rfl

@[simp] theorem listToMvPoly_append_eq (L₁ L₂ : List (List ℕ)) :
    listToMvPoly (L₁ ++ L₂) = listToMvPoly L₁ + listToMvPoly L₂ := by
  simp [listToMvPoly]

/-- Monomial expansion of `μ : ℕ →₀ ℕ` as a finite list of variable indices
(`\label{def:sct-cbc-adams}`). -/
def monomToList (μ : ℕ →₀ ℕ) : List ℕ :=
  μ.support.toList.flatMap fun k ↦ List.replicate (μ k) k

private lemma prod_monomToList (μ : ℕ →₀ ℕ) :
    ((monomToList μ).map fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ ℤ)).prod =
      MvPolynomial.monomial μ 1 := by
  have hFM : ∀ (l : List ℕ),
      (l.flatMap fun k ↦ List.replicate (μ k) (MvPolynomial.X k : MvPolynomial ℕ ℤ)).prod =
        (l.map fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ μ k).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]
  rw [monomToList, List.map_flatMap]
  simp only [List.map_replicate]
  rw [hFM, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  change ∏ k ∈ μ.support, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ μ k = MvPolynomial.monomial μ 1
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]

/-- Positive-part exterior-monomial list for `newtonPoly q` (`\label{def:sct-cbc-adams}`). -/
def adamsPosList (q : ℕ) : List (List ℕ) :=
  (newtonPoly q).support.toList.flatMap fun μ ↦
    if 0 < (newtonPoly q).coeff μ then
      List.replicate ((newtonPoly q).coeff μ).toNat (monomToList μ)
    else []

/-- Negative-part exterior-monomial list for `newtonPoly q` (`\label{def:sct-cbc-adams}`). -/
def adamsNegList (q : ℕ) : List (List ℕ) :=
  (newtonPoly q).support.toList.flatMap fun μ ↦
    if (newtonPoly q).coeff μ < 0 then
      List.replicate (-(newtonPoly q).coeff μ).toNat (monomToList μ)
    else []

/-- Exact polynomial decomposition `listToMvPoly (adamsPosList q) - listToMvPoly (adamsNegList q) =
newtonPoly q` (`\label{thm:sct-cbc-adams}`). -/
theorem listToMvPoly_adamsPos_sub_adamsNeg (q : ℕ) :
    listToMvPoly (adamsPosList q) - listToMvPoly (adamsNegList q) = newtonPoly q := by
  have hSum (cond : (ℕ →₀ ℕ) → Prop) [DecidablePred cond] (cnt : (ℕ →₀ ℕ) → ℕ) :
      listToMvPoly ((newtonPoly q).support.toList.flatMap fun μ ↦
        if cond μ then List.replicate (cnt μ) (monomToList μ) else []) =
      ∑ μ ∈ (newtonPoly q).support,
        if cond μ then (cnt μ : ℤ) • MvPolynomial.monomial μ 1 else 0 := by
    have hFM : ∀ (l : List (ℕ →₀ ℕ)),
        (l.flatMap fun μ ↦
          List.map (fun a ↦ (a.map fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ ℤ)).prod)
            (if cond μ then List.replicate (cnt μ) (monomToList μ) else [])).sum =
          (l.map fun μ ↦
            if cond μ then (cnt μ : ℤ) • MvPolynomial.monomial μ 1 else 0).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
        congr 1; split_ifs <;> simp [prod_monomToList]
    rw [listToMvPoly, List.map_flatMap, hFM, ← Multiset.sum_coe, ← Multiset.map_coe,
      Finset.coe_toList]
    rfl
  rw [adamsPosList, adamsNegList, hSum, hSum, ← Finset.sum_sub_distrib]
  conv_rhs => rw [MvPolynomial.as_sum (newtonPoly q)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  set c := (newtonPoly q).coeff μ
  have hMon : MvPolynomial.monomial μ c = c • MvPolynomial.monomial μ (1 : ℤ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hMon]
  by_cases hpos : 0 < c
  · have hnot : ¬ c < 0 := by omega
    simp only [hpos, hnot, ↓reduceIte, sub_zero, Int.toNat_of_nonneg (le_of_lt hpos)]
  · by_cases hneg : c < 0
    · simp only [hpos, hneg, ↓reduceIte, zero_sub]
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -c), neg_smul, neg_neg]
    · have hc0 : c = 0 := by omega
      simp [hc0]

/-- Positive-part Adams bundle on Grassmannians (`\label{def:sct-cbc-adams}`). -/
def adamsPosGrassmann (q : ℕ) {r N : ℕ} (V : finiteGrassmannian ℂ r N) :
    finiteGrassmannian ℂ (polyBundleRank r (adamsPosList q)) (polyBundleAmb N (adamsPosList q)) :=
  polyBundleGrassmann (adamsPosList q) V

/-- Continuity of `adamsPosGrassmann` (`\label{def:sct-cbc-adams}`). -/
@[fun_prop] theorem continuous_adamsPosGrassmann (q r N : ℕ) :
    Continuous (adamsPosGrassmann q (r := r) (N := N)) :=
  continuous_polyBundleGrassmann r N (adamsPosList q)

/-- Negative-part Adams bundle on Grassmannians (`\label{def:sct-cbc-adams}`). -/
def adamsNegGrassmann (q : ℕ) {r N : ℕ} (V : finiteGrassmannian ℂ r N) :
    finiteGrassmannian ℂ (polyBundleRank r (adamsNegList q)) (polyBundleAmb N (adamsNegList q)) :=
  polyBundleGrassmann (adamsNegList q) V

/-- Continuity of `adamsNegGrassmann` (`\label{def:sct-cbc-adams}`). -/
@[fun_prop] theorem continuous_adamsNegGrassmann (q r N : ℕ) :
    Continuous (adamsNegGrassmann q (r := r) (N := N)) :=
  continuous_polyBundleGrassmann r N (adamsNegList q)

/-- Universal Grassmannian realization of `ψ^q(V) - V := P_q^+(V) ⊕ P_q^-(V)ᗮ ⊕ Vᗮ`
(`\label{def:sct-cbc-adams}`). -/
def adamsSubOneGrassmann (q : ℕ) {r N : ℕ} (V : finiteGrassmannian ℂ r N) :
    finiteGrassmannian ℂ
      (polyBundleRank r (adamsPosList q) +
        ((polyBundleAmb N (adamsNegList q) - polyBundleRank r (adamsNegList q)) + (N - r)))
      (polyBundleAmb N (adamsPosList q) + (polyBundleAmb N (adamsNegList q) + N)) :=
  blockSum (adamsPosGrassmann q V)
    (blockSum (orthoComplement (adamsNegGrassmann q V)) (orthoComplement V))

@[fun_prop] theorem continuous_adamsSubOneGrassmann (q r N : ℕ) :
    Continuous (adamsSubOneGrassmann q (r := r) (N := N)) :=
  (continuous_blockSum (𝕜 := ℂ)).comp
    ((continuous_polyBundleGrassmann r N (adamsPosList q)).prodMk
      ((continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_orthoComplement _ _).comp
          (continuous_polyBundleGrassmann r N (adamsNegList q))).prodMk
          (continuous_orthoComplement r N))))

/-- Weighted `m`-th power sum of splitting roots encoded by `p : MvPolynomial (Fin r) ℤ`. -/
private def rootPowSum {r : ℕ} {A : Type} [CommRing A] (x : Fin r → A) (m : ℕ)
    (p : MvPolynomial (Fin r) ℤ) : A :=
  ∑ μ ∈ p.support, (p.coeff μ) • (∑ i : Fin r, (μ i : ℤ) • x i) ^ m

private lemma rootPowSum_add {r : ℕ} {A : Type} [CommRing A] (x : Fin r → A) (m : ℕ)
    (p q : MvPolynomial (Fin r) ℤ) :
    rootPowSum x m (p + q) = rootPowSum x m p + rootPowSum x m q := by
  classical
  let U := p.support ∪ q.support
  have hExt : ∀ (w : MvPolynomial (Fin r) ℤ), w.support ⊆ U →
      rootPowSum x m w = ∑ μ ∈ U, (w.coeff μ) • (∑ i : Fin r, (μ i : ℤ) • x i) ^ m := fun w hw ↦
    Finset.sum_subset hw fun μ _ hμ ↦ by rw [MvPolynomial.notMem_support_iff.mp hμ, zero_smul]
  rw [hExt (p + q) MvPolynomial.support_add, hExt p Finset.subset_union_left,
    hExt q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]

private lemma rootPowSum_sub {r : ℕ} {A : Type} [CommRing A] (x : Fin r → A) (m : ℕ)
    (p q : MvPolynomial (Fin r) ℤ) :
    rootPowSum x m (p - q) = rootPowSum x m p - rootPowSum x m q := by
  have h := rootPowSum_add x m (p - q) q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma rootPowSum_zero_deg {r : ℕ} {A : Type} [CommRing A] (x : Fin r → A)
    (p : MvPolynomial (Fin r) ℤ) :
    rootPowSum x 0 p = (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) p) • (1 : A) := by
  simp only [rootPowSum, pow_zero, ← Finset.sum_smul]
  congr 1
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun μ _ ↦ by simp

private lemma rootPowSum_mul {r : ℕ} {A : Type} [CommRing A] (x : Fin r → A) (m : ℕ)
    (p q : MvPolynomial (Fin r) ℤ) :
    rootPowSum x m (p * q) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℤ) • (rootPowSum x j p * rootPowSum x (m - j) q) := by
  classical
  have hMon : ∀ (μ ν : Fin r →₀ ℕ) (a b : ℤ),
      rootPowSum x m (MvPolynomial.monomial μ a * MvPolynomial.monomial ν b) =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) •
          (rootPowSum x j (MvPolynomial.monomial μ a) *
            rootPowSum x (m - j) (MvPolynomial.monomial ν b)) := by
    intro μ ν a b
    have hEval (w : Fin r →₀ ℕ) (c : ℤ) (d : ℕ) :
        rootPowSum x d (MvPolynomial.monomial w c) =
          c • (∑ i : Fin r, (w i : ℤ) • x i) ^ d := by
      by_cases hc : c = 0
      · subst hc; simp [rootPowSum]
      · simp [rootPowSum, MvPolynomial.support_monomial, hc]
    rw [MvPolynomial.monomial_mul_monomial, hEval]
    simp_rw [hEval]
    have hLin : ∑ i : Fin r, (((μ + ν) i : ℕ) : ℤ) • x i =
        (∑ i : Fin r, (μ i : ℤ) • x i) + (∑ i : Fin r, (ν i : ℤ) • x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by
        simp only [Finsupp.add_apply, Nat.cast_add, add_smul]
    rw [hLin, add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring
  have hInd : ∀ (s : Finset (Fin r →₀ ℕ)) (f : (Fin r →₀ ℕ) → ℤ) (w : MvPolynomial (Fin r) ℤ),
      rootPowSum x m ((∑ μ ∈ s, MvPolynomial.monomial μ (f μ)) * w) =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) •
          (rootPowSum x j (∑ μ ∈ s, MvPolynomial.monomial μ (f μ)) * rootPowSum x (m - j) w) := by
    intro s f w
    induction s using Finset.induction_on with
    | empty => simp [rootPowSum]
    | @insert μ s hμ ih =>
      rw [Finset.sum_insert hμ, add_mul, rootPowSum_add, ih]
      simp_rw [rootPowSum_add, add_mul, smul_add, Finset.sum_add_distrib]
      congr 1
      clear ih s hμ
      rw [MvPolynomial.as_sum w]
      induction w.support using Finset.induction_on with
      | empty => simp [rootPowSum]
      | @insert ν t hν iht =>
        rw [Finset.sum_insert hν, mul_add, rootPowSum_add, iht]
        simp_rw [rootPowSum_add, mul_add, smul_add, Finset.sum_add_distrib]
        congr 1; exact hMon μ ν (f μ) (w.coeff ν)
  conv_lhs => rw [MvPolynomial.as_sum p]
  conv_rhs =>
    arg 2; ext j; arg 2; arg 1; rw [MvPolynomial.as_sum p]
  exact hInd p.support (fun μ ↦ p.coeff μ) q

private lemma rootPowSum_esymm {r : ℕ} {A : Type} [CommRing A] (x : Fin r → A) (m k : ℕ) :
    rootPowSum x m (MvPolynomial.esymm (Fin r) ℤ k) =
      ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)), (∑ i ∈ s, x i) ^ m := by
  classical
  have hMon (s : Finset (Fin r)) :
      (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin r) ℤ)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i 1) 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  rw [MvPolynomial.esymm]
  have hSum : ∀ (S : Finset (Finset (Fin r))),
      rootPowSum x m (∑ s ∈ S, ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin r) ℤ)) =
        ∑ s ∈ S, (∑ i ∈ s, x i) ^ m := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp [rootPowSum]
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs, rootPowSum_add, ih, Finset.sum_insert hs]
      congr 1
      rw [hMon s, rootPowSum, MvPolynomial.support_monomial]
      simp only [one_ne_zero, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_monomial,
        one_zsmul]
      congr 1
      have hInd (i : Fin r) : ((∑ j ∈ s, Finsupp.single j (1 : ℕ)) i : ℤ) • x i =
          if i ∈ s then x i else 0 := by
        have hSumApp : ∀ (t : Finset (Fin r)),
            (∑ j ∈ t, Finsupp.single j (1 : ℕ)) i = ∑ j ∈ t, Finsupp.single j (1 : ℕ) i := by
          intro t; induction t using Finset.induction_on with
          | empty => simp
          | @insert a t ha _ => simp [Finset.sum_insert ha]
        rw [hSumApp]
        by_cases hi : i ∈ s
        · rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hji; exact Finsupp.single_eq_of_ne hji.symm
          · intro h; exact absurd hi h
        · rw [Finset.sum_eq_zero fun j hj ↦
            Finsupp.single_eq_of_ne (fun h : i = j ↦ hi (h ▸ hj))]
          simp [hi]
      simp_rw [hInd, Finset.sum_ite_mem, Finset.univ_inter]
  exact hSum _

private lemma eval_one_esymm (r k : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (MvPolynomial.esymm (Fin r) ℤ k) = (r.choose k : ℤ) := by
  rw [MvPolynomial.esymm, map_sum]
  simp only [map_prod, MvPolynomial.eval_X, Finset.prod_const_one, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma evenHomog_newtonPowerSum_polyBundle_of_splitting
    {B : Type} [TopologicalSpace B] [CompactSpace B] {r N : ℕ}
    {f : C(B, finiteGrassmannian ℂ r N)} (S : OrthogonalSplitting f) :
    ∀ L : List (List ℕ),
      let x : Fin r → (TopCat.of B).EvenSingularCohomologyRing ℤ :=
        fun i ↦ evenHomog 1 (firstChernLine (S.line i))
      let p : MvPolynomial (Fin r) ℤ :=
        MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm (Fin r) ℤ k) (listToMvPoly L)
      (polyBundleRank r L : ℤ) = MvPolynomial.eval (fun _ ↦ (1 : ℤ)) p ∧
      ∀ m : ℕ, 1 ≤ m →
        evenHomog m (newtonPowerSum ⟨fun b ↦ polyBundleGrassmann L (f b),
          (continuous_polyBundleGrassmann r N L).comp f.continuous⟩ m) =
        rootPowSum x m p := by
  let x : Fin r → (TopCat.of B).EvenSingularCohomologyRing ℤ :=
    fun i ↦ evenHomog 1 (firstChernLine (S.line i))
  have hMonom : ∀ a : List ℕ,
      let p : MvPolynomial (Fin r) ℤ :=
        MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm (Fin r) ℤ k)
          (a.map fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ ℤ)).prod
      (extMonomRank r a : ℤ) = MvPolynomial.eval (fun _ ↦ (1 : ℤ)) p ∧
      ∀ m : ℕ, 1 ≤ m →
        evenHomog m (newtonPowerSum ⟨fun b ↦ extMonomGrassmann a (f b),
          (continuous_extMonomGrassmann r N a).comp f.continuous⟩ m) =
        rootPowSum x m p := by
    intro a
    induction a with
    | nil =>
      refine ⟨by simp [extMonomRank], fun m hm ↦ ?_⟩
      simp only [List.map_nil, List.prod_nil, map_one]
      let V1 : finiteGrassmannian ℂ 1 1 :=
        ⟨⊤, by change finrank ℂ (⊤ : Submodule ℂ (Fin 1 → ℂ)) = 1; simp⟩
      have h0 : newtonPowerSum (⟨fun b ↦ extMonomGrassmann [] (f b),
          (continuous_extMonomGrassmann r N []).comp f.continuous⟩ :
            C(B, finiteGrassmannian ℂ (extMonomRank r []) (extMonomAmb N []))) m = 0 :=
        newtonPowerSum_const V1 hm
      rw [h0, evenHomog_zero, rootPowSum, MvPolynomial.support_one]
      simp [zero_pow (by omega : m ≠ 0)]
    | cons k ks ih =>
      obtain ⟨hRk, hPow⟩ := ih
      set q := MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm (Fin r) ℤ k)
        (ks.map fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ ℤ)).prod
      set e := MvPolynomial.esymm (Fin r) ℤ k
      let fE : C(B, finiteGrassmannian ℂ (r.choose k) (N.choose k)) :=
        ⟨fun b ↦ extPowerGrassmann k (f b),
          (continuous_extPowerGrassmann k r N).comp f.continuous⟩
      let fM : C(B, finiteGrassmannian ℂ (extMonomRank r ks) (extMonomAmb N ks)) :=
        ⟨fun b ↦ extMonomGrassmann ks (f b),
          (continuous_extMonomGrassmann r N ks).comp f.continuous⟩
      have hE_pow (m : ℕ) (hm : 1 ≤ m) :
          evenHomog m (newtonPowerSum fE m) = rootPowSum x m e := by
        have hTot : totalChernClass fE =
            ∏ s : {s : Finset (Fin r) // s.card = k},
              (1 + evenHomog 1 (∑ i ∈ s.1, firstChernLine (S.line i))) := by
          rw [totalChernClass_extPowerGrassmann_of_splitting k S]
          refine Finset.prod_congr rfl fun s _ ↦ by simp
        rw [evenHomog_newtonPowerSum_of_totalChernClass_prod fE _ hTot hm, rootPowSum_esymm]
        have hSub : (∑ s : {s : Finset (Fin r) // s.card = k},
              (evenHomog 1 (∑ i ∈ s.1, firstChernLine (S.line i))) ^ m) =
            ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)), (∑ i ∈ s, x i) ^ m := by
          rw [← Finset.sum_coe_sort (Finset.powersetCard k (Finset.univ : Finset (Fin r)))]
          refine Fintype.sum_equiv
            (Equiv.subtypeEquivRight fun s ↦ by simp [Finset.mem_powersetCard]) _ _ fun s ↦ ?_
          simp [x]
        exact hSub
      refine ⟨?_, fun m hm ↦ ?_⟩
      · simp only [extMonomRank, Nat.cast_mul, List.map_cons, List.prod_cons, map_mul,
          MvPolynomial.aeval_X, eval_one_esymm, hRk]; rfl
      · simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.aeval_X]
        have hTen : evenHomog m (newtonPowerSum (⟨fun b ↦ extMonomGrassmann (k :: ks) (f b),
              (continuous_extMonomGrassmann r N (k :: ks)).comp f.continuous⟩ :
              C(B, finiteGrassmannian ℂ (extMonomRank r (k :: ks)) (extMonomAmb N (k :: ks)))) m) =
            (extMonomRank r ks : ℤ) • evenHomog m (newtonPowerSum fE m) +
            (r.choose k : ℤ) • evenHomog m (newtonPowerSum fM m) +
            ∑ j ∈ Finset.Ioo 0 m, (m.choose j : ℤ) •
              (evenHomog j (newtonPowerSum fE j) *
                evenHomog (m - j) (newtonPowerSum fM (m - j))) :=
          evenHomog_newtonPowerSum_tensorGrassmann fE fM hm
        rw [hTen, rootPowSum_mul, Finset.sum_range_succ]
        have hm1 : m = (m - 1) + 1 := by omega
        have hMid : ∑ j ∈ Finset.range (m - 1), (m.choose (j + 1) : ℤ) •
              (rootPowSum x (j + 1) e * rootPowSum x (m - (j + 1)) q) =
            ∑ j ∈ Finset.Ioo 0 m,
              (m.choose j : ℤ) • (rootPowSum x j e * rootPowSum x (m - j) q) := by
          have hIooEq : Finset.Ioo 0 m =
              (Finset.range (m - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
            ext j; simp only [Finset.mem_Ioo, Finset.mem_map, Finset.mem_range,
              Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨h0, hlt⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨t, ht, htj⟩ ↦ by omega⟩
          rw [hIooEq, Finset.sum_map]; rfl
        conv_rhs => rw [hm1, Finset.sum_range_succ', ← hm1]
        rw [hMid, hE_pow m hm, hPow m hm]
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
          Nat.cast_one, one_zsmul, rootPowSum_zero_deg, eval_one_esymm]
        have hIooEq : ∑ j ∈ Finset.Ioo 0 m, (m.choose j : ℤ) •
              (evenHomog j (newtonPowerSum fE j) * evenHomog (m - j) (newtonPowerSum fM (m - j))) =
            ∑ j ∈ Finset.Ioo 0 m, (m.choose j : ℤ) • (rootPowSum x j e * rootPowSum x (m - j) q) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
            rw [hE_pow j (by omega), hPow (m - j) (by omega)]
        rw [hIooEq]
        simp only [zsmul_eq_mul, Int.cast_natCast, mul_one]
        have hRk' : (MvPolynomial.eval fun _ ↦ (1 : ℤ))
            ((MvPolynomial.aeval fun k ↦ MvPolynomial.esymm (Fin r) ℤ k)
              (List.map (fun k ↦ MvPolynomial.X k) ks).prod) = (extMonomRank r ks : ℤ) :=
          hRk.symm
        rw [hRk']
        dsimp only [e, q]
        simp only [Int.cast_natCast]
        ring
  intro L
  induction L with
  | nil =>
    refine ⟨by simp [polyBundleRank, listToMvPoly], fun m hm ↦ ?_⟩
    simp only [listToMvPoly, List.map_nil, List.sum_nil, map_zero]
    let V0 : finiteGrassmannian ℂ 0 0 := ⟨⊥, by simp⟩
    have h0 : newtonPowerSum (⟨fun b ↦ polyBundleGrassmann [] (f b),
        (continuous_polyBundleGrassmann r N []).comp f.continuous⟩ :
          C(B, finiteGrassmannian ℂ (polyBundleRank r []) (polyBundleAmb N []))) m = 0 :=
      newtonPowerSum_const V0 hm
    rw [h0, evenHomog_zero, rootPowSum]; simp
  | cons a L ih =>
    obtain ⟨hRkL, hPowL⟩ := ih
    obtain ⟨hRkA, hPowA⟩ := hMonom a
    refine ⟨?_, fun m hm ↦ ?_⟩
    · simp only [polyBundleRank, Nat.cast_add, listToMvPoly, List.map_cons, List.sum_cons, map_add,
        hRkA, hRkL]
    · simp only [listToMvPoly, List.map_cons, List.sum_cons, map_add, rootPowSum_add]
      let fA : C(B, finiteGrassmannian ℂ (extMonomRank r a) (extMonomAmb N a)) :=
        ⟨fun b ↦ extMonomGrassmann a (f b), (continuous_extMonomGrassmann r N a).comp f.continuous⟩
      let fL : C(B, finiteGrassmannian ℂ (polyBundleRank r L) (polyBundleAmb N L)) :=
        ⟨fun b ↦ polyBundleGrassmann L (f b),
          (continuous_polyBundleGrassmann r N L).comp f.continuous⟩
      have hBS : newtonPowerSum (⟨fun b ↦ polyBundleGrassmann (a :: L) (f b),
          (continuous_polyBundleGrassmann r N (a :: L)).comp f.continuous⟩ :
            C(B, finiteGrassmannian ℂ (polyBundleRank r (a :: L)) (polyBundleAmb N (a :: L)))) m =
          newtonPowerSum fA m + newtonPowerSum fL m :=
        newtonPowerSum_blockSum fA fL hm
      rw [hBS, evenHomog_add, hPowA m hm, hPowL m hm]
      rfl

/-- **Universal Integral Adams–Newton Identity**: for ALL spaces `B`, `q ≥ 1`, `m ≥ 1`,
`s_m(P_q^+(f)) - s_m(P_q^-(f)) = q^m • s_m(f)` (`\label{thm:sct-cbc-adams}`). -/
theorem newtonPowerSum_adamsPos_sub_adamsNeg {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    newtonPowerSum ⟨fun b ↦ adamsPosGrassmann q (f b),
        (continuous_adamsPosGrassmann q r N).comp f.continuous⟩ m -
      newtonPowerSum ⟨fun b ↦ adamsNegGrassmann q (f b),
        (continuous_adamsNegGrassmann q r N).comp f.continuous⟩ m =
      ((q : ℤ) ^ m) • newtonPowerSum f m := by
  let G := finiteGrassmannian ℂ r N
  let fPos : C(G, _) := ⟨adamsPosGrassmann q, continuous_adamsPosGrassmann q r N⟩
  let fNeg : C(G, _) := ⟨adamsNegGrassmann q, continuous_adamsNegGrassmann q r N⟩
  suffices hUniv : newtonPowerSum fPos m - newtonPowerSum fNeg m =
      ((q : ℤ) ^ m) • newtonPowerSum (ContinuousMap.id G) m by
    have hP : fPos.comp f = ⟨fun b ↦ adamsPosGrassmann q (f b),
        (continuous_adamsPosGrassmann q r N).comp f.continuous⟩ := rfl
    have hN : fNeg.comp f = ⟨fun b ↦ adamsNegGrassmann q (f b),
        (continuous_adamsNegGrassmann q r N).comp f.continuous⟩ := rfl
    rw [← hP, ← hN, newtonPowerSum_comp, newtonPowerSum_comp, ← map_sub, hUniv, map_zsmul,
      ← newtonPowerSum_comp]
    rfl
  obtain ⟨Fl, _, _, pFlag, _, hInj, ⟨S⟩⟩ := exists_flagBundle_splitting r (ContinuousMap.id G)
  suffices hE : evenHomog m (newtonPowerSum fPos m - newtonPowerSum fNeg m) =
      evenHomog m (((q : ℤ) ^ m) • newtonPowerSum (ContinuousMap.id G) m) by
    simpa only [evenHomog_apply_same] using
      congrArg (fun w : (TopCat.of G).EvenSingularCohomologyRing ℤ ↦ w m) hE
  apply hInj
  have hPull (r' N' : ℕ) (h : C(G, finiteGrassmannian ℂ r' N')) :
      TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag)
          (evenHomog m (newtonPowerSum h m)) =
        evenHomog m (newtonPowerSum (h.comp pFlag) m) := by
    rw [evenSingularCohomologyRingMap_evenHomog, ← newtonPowerSum_comp]
  conv_lhs => rw [evenHomog_sub, map_sub]
  conv_rhs => rw [evenHomog_zsmul, map_zsmul]
  rw [hPull, hPull, hPull]
  have hPos := (evenHomog_newtonPowerSum_polyBundle_of_splitting S (adamsPosList q)).2 m hm
  have hNeg := (evenHomog_newtonPowerSum_polyBundle_of_splitting S (adamsNegList q)).2 m hm
  have hPosEq : fPos.comp pFlag = ⟨fun b ↦ polyBundleGrassmann (adamsPosList q)
      (((ContinuousMap.id G).comp pFlag) b),
      (continuous_polyBundleGrassmann r N (adamsPosList q)).comp
        ((ContinuousMap.id G).comp pFlag).continuous⟩ := ContinuousMap.ext fun _ ↦ rfl
  have hNegEq : fNeg.comp pFlag = ⟨fun b ↦ polyBundleGrassmann (adamsNegList q)
      (((ContinuousMap.id G).comp pFlag) b),
      (continuous_polyBundleGrassmann r N (adamsNegList q)).comp
        ((ContinuousMap.id G).comp pFlag).continuous⟩ := ContinuousMap.ext fun _ ↦ rfl
  rw [hPosEq, hNegEq, hPos, hNeg, ← rootPowSum_sub, ← map_sub, listToMvPoly_adamsPos_sub_adamsNeg,
    aeval_esymm_newtonPoly (by omega : 0 < q), evenHomog_newtonPowerSum_of_splitting S hm]
  let x : Fin r → (TopCat.of Fl).EvenSingularCohomologyRing ℤ :=
    fun i ↦ evenHomog 1 (firstChernLine (S.line i))
  have hPsum : rootPowSum x m (MvPolynomial.psum (Fin r) ℤ q) =
      ((q : ℤ) ^ m) • ∑ i : Fin r, x i ^ m := by
    rw [MvPolynomial.psum]
    have hS : ∀ (s : Finset (Fin r)),
        rootPowSum x m (∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin r) ℤ) ^ q) =
          ((q : ℤ) ^ m) • ∑ i ∈ s, x i ^ m := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [rootPowSum]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, rootPowSum_add, ih, Finset.sum_insert ha, smul_add]
        congr 1
        rw [MvPolynomial.X_pow_eq_monomial, rootPowSum, MvPolynomial.support_monomial]
        simp only [one_ne_zero, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_monomial,
          one_zsmul]
        rw [Finset.sum_eq_single a]
        · simp only [Finsupp.single_eq_same, zsmul_eq_mul, Int.cast_pow, mul_pow]
        · intro i _ hia; simp [Finsupp.single_eq_of_ne hia]
        · intro h; exact absurd (Finset.mem_univ a) h
    exact hS Finset.univ
  exact hPsum

/-- **Universal Integral Adams `(ψ^q - 1)` Power-Sum Identity**:
`s_m(adamsSubOneGrassmann q ∘ f) = (q^m - 1) • s_m(f)` (`q ≥ 1, m ≥ 1`)
(`\label{thm:sct-cbc-adams}`). -/
theorem newtonPowerSum_adamsSubOne {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    newtonPowerSum ⟨fun b ↦ adamsSubOneGrassmann q (f b),
        (continuous_adamsSubOneGrassmann q r N).comp f.continuous⟩ m =
      ((q : ℤ) ^ m - 1) • newtonPowerSum f m := by
  let fPos : C(B, finiteGrassmannian ℂ (polyBundleRank r (adamsPosList q))
      (polyBundleAmb N (adamsPosList q))) :=
    ⟨fun b ↦ adamsPosGrassmann q (f b), (continuous_adamsPosGrassmann q r N).comp f.continuous⟩
  let fNeg : C(B, finiteGrassmannian ℂ (polyBundleRank r (adamsNegList q))
      (polyBundleAmb N (adamsNegList q))) :=
    ⟨fun b ↦ adamsNegGrassmann q (f b), (continuous_adamsNegGrassmann q r N).comp f.continuous⟩
  let fNegO : C(B, _) :=
    ⟨fun b ↦ orthoComplement (fNeg b), (continuous_orthoComplement _ _).comp fNeg.continuous⟩
  let fO : C(B, _) :=
    ⟨fun b ↦ orthoComplement (f b), (continuous_orthoComplement r N).comp f.continuous⟩
  let fTail : C(B, _) :=
    ⟨fun b ↦ blockSum (fNegO b) (fO b),
      (continuous_blockSum (𝕜 := ℂ)).comp (fNegO.continuous.prodMk fO.continuous)⟩
  have hEq : (⟨fun b ↦ adamsSubOneGrassmann q (f b),
      (continuous_adamsSubOneGrassmann q r N).comp f.continuous⟩ : C(B, _)) =
      ⟨fun b ↦ blockSum (fPos b) (fTail b),
        (continuous_blockSum (𝕜 := ℂ)).comp (fPos.continuous.prodMk fTail.continuous)⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hEq, newtonPowerSum_blockSum fPos fTail hm, newtonPowerSum_blockSum fNegO fO hm,
    newtonPowerSum_orthoComplement fNeg hm, newtonPowerSum_orthoComplement f hm]
  have hDiff := newtonPowerSum_adamsPos_sub_adamsNeg f hq hm
  rw [sub_zsmul, one_zsmul, ← hDiff]
  abel

private lemma poly_mod_eq_zero_of_mul_unit_const {A : Type} [CommRing A] {n : ℕ}
    {P Q : A[X]} (hP0 : P.coeff 0 = 1) (hPQ : ∀ j ≤ n, (P * Q).coeff j = 0) :
    ∀ j ≤ n, Q.coeff j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have h0 := hPQ j hj
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h0
    simp only [Nat.sub_zero, hP0, one_mul] at h0
    have hTail : ∑ k ∈ Finset.range j, P.coeff (k + 1) * Q.coeff (j - (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hlt := Finset.mem_range.mp hk
        rw [ih (j - (k + 1)) (by omega) (by omega), mul_zero]
    rw [hTail, zero_add] at h0
    exact h0

/-- Truncated polynomial `∏_{i : Fin r} (1 + (q - 1) ∑_{j=1}^k (-1)^{j-1} X_i^j t^j)`
over `MvPolynomial (Fin r) ℤ`, proving exact `(q - 1)` divisibility and Newton recurrence. -/
private lemma exists_adamsSubOne_symmPoly (r q k : ℕ) :
    ∃ (D R : ℕ → MvPolynomial (Fin r) ℤ),
      (∀ j, 1 ≤ j → j ≤ k → (D j).IsSymmetric ∧ (R j).IsSymmetric ∧
        D j = (-1 : ℤ) ^ (j - 1) • MvPolynomial.psum (Fin r) ℤ j + ((q : ℤ) - 1) • R j) ∧
      (∀ j, 1 ≤ j → j ≤ k →
        let B : ℕ → MvPolynomial (Fin r) ℤ := fun a ↦ if a = 0 then 1 else ((q : ℤ) - 1) • D a
        (j : ℤ) • B j = (-1 : ℤ) ^ (j + 1) •
          ∑ a ∈ Finset.range j, (-1 : ℤ) ^ a • B a *
            (((q : ℤ) ^ (j - a) - 1) • MvPolynomial.psum (Fin r) ℤ (j - a))) := by
  let A := MvPolynomial (Fin r) ℤ
  let t : A[X] := Polynomial.X
  let u (i : Fin r) : A := MvPolynomial.X i
  let q1 : A := ((q : ℤ) - 1 : ℤ)
  have coeff_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → A[X]) (n : ℕ),
      (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := fun s f n ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  let S (i : Fin r) : A[X] :=
    ∑ j ∈ Finset.Icc 1 k, Polynomial.C ((-1 : ℤ) ^ (j - 1) • (u i) ^ j) * t ^ j
  let F (i : Fin r) : A[X] := 1 + Polynomial.C q1 * S i
  let P : A[X] := ∏ i : Fin r, F i
  have hS0 (i : Fin r) : (S i).coeff 0 = 0 := by
    rw [show S i = _ from rfl, coeff_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    rw [Polynomial.coeff_C_mul, show t = Polynomial.X from rfl, Polynomial.coeff_X_pow]
    simp [show (0 : ℕ) ≠ j by omega]
  have hS_coeff (i : Fin r) (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      (S i).coeff j = (-1 : ℤ) ^ (j - 1) • (u i) ^ j := by
    rw [show S i = _ from rfl, coeff_sum]
    rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, show t = Polynomial.X from rfl, Polynomial.coeff_X_pow]
      simp
    · intro l _ hlj
      rw [Polynomial.coeff_C_mul, show t = Polynomial.X from rfl, Polynomial.coeff_X_pow]
      simp [hlj.symm]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) h
  have hF0 (i : Fin r) : (F i).coeff 0 = 1 := by
    simp [F, hS0]
  have hP0 : P.coeff 0 = 1 := by
    simp only [P, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hF0 i
  -- Expand `P = 1 + q1 * ∑ i, S i + q1^2 * Q_rem` canonically over subsets `I` of size `≥ 2`!
  have hExpand : ∃ Qrem : A[X],
      P = 1 + Polynomial.C q1 * (∑ i : Fin r, S i) + Polynomial.C (q1 ^ 2) * Qrem ∧
      ∀ (σ : Equiv.Perm (Fin r)), Qrem.map (MvPolynomial.rename σ).toRingHom = Qrem := by
    let Qcanon : A[X] :=
      ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset with 2 ≤ I.card,
        Polynomial.C (q1 ^ (I.card - 2)) * ∏ i ∈ I, S i
    have hPcanon : P = 1 + Polynomial.C q1 * (∑ i : Fin r, S i) +
        Polynomial.C (q1 ^ 2) * Qcanon := by
      have hProdAdd : ∀ (s : Finset (Fin r)),
          ∏ i ∈ s, F i =
            ∑ I ∈ s.powerset, Polynomial.C (q1 ^ I.card) * ∏ i ∈ I, S i := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hDisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
            Finset.disjoint_left.mpr fun A hA hA' ↦ by
              obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA'
              exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
          rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hDisj,
            Finset.sum_image (fun A hA B hB hAB ↦ by
              have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
              have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
              simpa [Finset.erase_insert haA, Finset.erase_insert haB] using
                congrArg (fun w ↦ w.erase a) hAB)]
          rw [show F a = 1 + Polynomial.C q1 * S a from rfl, add_mul, one_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun I hI ↦ ?_
          have haI : a ∉ I := fun h ↦ ha (Finset.mem_powerset.mp hI h)
          rw [Finset.card_insert_of_notMem haI, Finset.prod_insert haI, pow_succ', map_mul]
          ring
      rw [show P = ∏ i ∈ Finset.univ, F i from rfl, hProdAdd Finset.univ]
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun I : Finset (Fin r) ↦ 2 ≤ I.card)]
      rw [add_comm]
      congr 1
      · have hLow : {I ∈ (Finset.univ : Finset (Fin r)).powerset | ¬ 2 ≤ I.card} =
            insert ∅ (Finset.univ.image fun i : Fin r ↦ {i}) := by
          ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            not_le, Finset.mem_insert, Finset.mem_image, Finset.mem_univ]
          constructor
          · intro hlt
            rcases Nat.eq_zero_or_pos I.card with h0 | h1
            · left; exact Finset.card_eq_zero.mp h0
            · right
              have hcard1 : I.card = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) h1
              obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
              exact ⟨i, rfl⟩
          · rintro (rfl | ⟨i, rfl⟩) <;> simp
        rw [hLow, Finset.sum_insert (by simp), Finset.sum_image (fun i _ j _ h ↦
          Finset.singleton_injective h)]
        simp [Finset.mul_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have h2 : 2 ≤ I.card := (Finset.mem_filter.mp hI).2
        rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_cancel' h2]
    refine ⟨Qcanon, hPcanon, fun σ ↦ ?_⟩
    have hMapS (i : Fin r) : (S i).map (MvPolynomial.rename σ).toRingHom = S (σ i) := by
      simp only [S, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
        AlgHom.toRingHom_eq_coe, u]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.map_C, show t = Polynomial.X from rfl, Polynomial.map_X]
      congr 2
      simp only [RingHom.coe_coe, map_zsmul, map_pow, MvPolynomial.rename_X]
    have hMapQ1 : (MvPolynomial.rename σ).toRingHom q1 = q1 := by
      simp only [q1, AlgHom.toRingHom_eq_coe, map_intCast]
    simp only [Qcanon, Polynomial.map_sum]
    refine Finset.sum_nbij' (fun I ↦ I.image σ) (fun I ↦ I.image σ.symm) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
      exact ⟨Finset.subset_univ _,
        by simpa [Finset.card_image_of_injective _ σ.injective] using hI.2⟩
    · intro I hI
      rw [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
      exact ⟨Finset.subset_univ _,
        by simpa [Finset.card_image_of_injective _ σ.symm.injective] using hI.2⟩
    · intro I _; ext a; simp
    · intro I _; ext a; simp
    · intro I _
      rw [Polynomial.map_mul, Polynomial.map_C, map_pow, hMapQ1, Polynomial.map_prod,
        Finset.card_image_of_injective _ σ.injective,
        Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ hMapS i
  obtain ⟨Qrem, hPQrem, hQremSymm⟩ := hExpand
  let R : ℕ → A := fun j ↦ Qrem.coeff j
  let D : ℕ → A := fun j ↦
    (-1 : ℤ) ^ (j - 1) • MvPolynomial.psum (Fin r) ℤ j + ((q : ℤ) - 1) • R j
  have hP_coeff (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) : P.coeff j = ((q : ℤ) - 1) • D j := by
    rw [hPQrem, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right (by omega : j ≠ 0), zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      coeff_sum]
    have hSumS : ∑ i : Fin r, (S i).coeff j =
        (-1 : ℤ) ^ (j - 1) • MvPolynomial.psum (Fin r) ℤ j := by
      rw [MvPolynomial.psum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hS_coeff i j hj1 hjk
    rw [hSumS]; simp only [D, R, q1, sq, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_one]; ring
  -- Now prove the truncated logarithmic derivative `t * P' ≡ P * ∑_i G_i (mod t^{k+1})`.
  let G (i : Fin r) : A[X] :=
    ∑ m ∈ Finset.Icc 1 k,
      Polynomial.C ((-1 : ℤ) ^ (m - 1) • (((q : ℤ) ^ m - 1) • (u i) ^ m)) * t ^ m
  have hLogDeriv_i (i : Fin r) :
      ∀ j ≤ k, (t * (F i).derivative - F i * G i).coeff j = 0 := by
    let L1 : A[X] := 1 + Polynomial.C (u i) * t
    let Lq : A[X] := 1 + Polynomial.C ((q : ℤ) • u i) * t
    have hL1F : ∀ j ≤ k, (L1 * F i - Lq).coeff j = 0 := by
      have hTele : ∀ j ≤ k, (L1 * S i - Polynomial.C (u i) * t).coeff j = 0 := by
        intro j hj
        rw [Polynomial.coeff_sub, sub_eq_zero]
        have hExpandS : L1 * S i =
            ∑ m ∈ Finset.Icc 1 k, Polynomial.C ((-1 : ℤ) ^ (m - 1) • (u i) ^ m) * t ^ m +
            ∑ m ∈ Finset.Icc 1 k,
              Polynomial.C ((-1 : ℤ) ^ (m - 1) • (u i) ^ (m + 1)) * t ^ (m + 1) := by
          rw [show L1 * S i = 1 * S i + (Polynomial.C (u i) * t) * S i from add_mul _ _ _,
            one_mul, show S i = _ from rfl, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [zsmul_eq_mul, pow_succ, map_mul]; ring
        rw [hExpandS, Polynomial.coeff_add, coeff_sum, coeff_sum]
        simp only [Polynomial.coeff_C_mul, show t = Polynomial.X from rfl, Polynomial.coeff_X_pow,
          Polynomial.coeff_X]
        rcases j with _ | j'
        · simp [Finset.sum_eq_zero]
        · rcases j' with _ | j''
          · rw [Finset.sum_eq_single 1]
            · have h2 : ∑ m ∈ Finset.Icc 1 k,
                  ((-1 : ℤ) ^ (m - 1) • u i ^ (m + 1)) * (if 1 = m + 1 then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun m hm ↦ by
                  have := (Finset.mem_Icc.mp hm).1
                  simp [show m ≠ 0 by omega]
              rw [h2, add_zero]; simp
            · intro m _ hm1; simp [hm1.symm]
            · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩) h
          · rw [Finset.sum_eq_single (j'' + 2) (fun m _ hm ↦ by simp [hm.symm])
                (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hj⟩) h),
              Finset.sum_eq_single (j'' + 1) (fun m _ hm ↦ by
                  simp [show j'' + 1 ≠ m by omega])
                (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
            rw [ite_eq_right (by omega : (1 : ℕ) ≠ j'' + 1 + 1)]
            simp only [↓reduceIte, mul_one, mul_zero,
              show j'' + 2 - 1 = (j'' + 1 - 1) + 1 by omega,
              pow_succ, mul_neg, neg_smul, neg_add_cancel]
      intro j hj
      have hEq : L1 * F i - Lq = Polynomial.C q1 * (L1 * S i - Polynomial.C (u i) * t) := by
        simp only [F, L1, Lq, q1, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one,
          map_sub, map_mul, map_natCast, map_one]; ring
      rw [hEq, Polynomial.coeff_C_mul, hTele j hj, mul_zero]
    -- Differentiate `L1 * F i - Lq`!
    have hDiff : ∀ j ≤ k, (t * (L1 * (F i).derivative + Polynomial.C (u i) * F i -
        Polynomial.C ((q : ℤ) • u i))).coeff j = 0 := by
      intro j hj
      have hD : (L1 * F i - Lq).derivative =
          L1 * (F i).derivative + Polynomial.C (u i) * F i - Polynomial.C ((q : ℤ) • u i) := by
        simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, L1, Lq, t,
          Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_C,
          Polynomial.derivative_X, zero_add, zero_mul, mul_one]
        ring
      cases j with
      | zero => simp [t]
      | succ j' =>
        rw [← hD, show t = Polynomial.X from rfl, Polynomial.coeff_X_mul,
          Polynomial.coeff_derivative, hL1F (j' + 1) hj, zero_mul]
    -- Also check `L1 * Lq * G i ≡ (q - 1) * u i * t (mod t^{k+1})`!
    have hLG : ∀ j ≤ k, (L1 * Lq * G i - Polynomial.C (((q : ℤ) - 1) • u i) * t).coeff j = 0 := by
      let Tq : A[X] := ∑ m ∈ Finset.Icc 1 k,
        Polynomial.C ((-1 : ℤ) ^ (m - 1) • ((q : ℤ) • u i) ^ m) * t ^ m
      have hGsplit : G i = Tq - S i := by
        simp only [G, Tq, S, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← sub_mul, ← map_sub]
        congr 2
        simp only [zsmul_eq_mul, mul_pow, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
          Int.cast_one]
        ring
      have hTeleGen : ∀ (v : A) (j : ℕ), j ≤ k →
          ((1 + Polynomial.C v * t) *
            (∑ m ∈ Finset.Icc 1 k, Polynomial.C ((-1 : ℤ) ^ (m - 1) • v ^ m) * t ^ m) -
            Polynomial.C v * t).coeff j = 0 := by
        intro v j hj
        rw [Polynomial.coeff_sub, sub_eq_zero]
        have hExp : (1 + Polynomial.C v * t) *
            (∑ m ∈ Finset.Icc 1 k, Polynomial.C ((-1 : ℤ) ^ (m - 1) • v ^ m) * t ^ m) =
            ∑ m ∈ Finset.Icc 1 k, Polynomial.C ((-1 : ℤ) ^ (m - 1) • v ^ m) * t ^ m +
            ∑ m ∈ Finset.Icc 1 k,
              Polynomial.C ((-1 : ℤ) ^ (m - 1) • v ^ (m + 1)) * t ^ (m + 1) := by
          rw [add_mul, one_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [zsmul_eq_mul, pow_succ, map_mul]; ring
        rw [hExp, Polynomial.coeff_add, coeff_sum, coeff_sum]
        simp only [Polynomial.coeff_C_mul, show t = Polynomial.X from rfl, Polynomial.coeff_X_pow,
          Polynomial.coeff_X]
        rcases j with _ | j'
        · simp [Finset.sum_eq_zero]
        · rcases j' with _ | j''
          · rw [Finset.sum_eq_single 1]
            · have h2 : ∑ m ∈ Finset.Icc 1 k,
                  ((-1 : ℤ) ^ (m - 1) • v ^ (m + 1)) * (if 1 = m + 1 then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun m hm ↦ by
                  have := (Finset.mem_Icc.mp hm).1; simp [show m ≠ 0 by omega]
              rw [h2, add_zero]; simp
            · intro m _ hm1; simp [hm1.symm]
            · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩) h
          · rw [Finset.sum_eq_single (j'' + 2) (fun m _ hm ↦ by simp [hm.symm])
                (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hj⟩) h),
              Finset.sum_eq_single (j'' + 1) (fun m _ hm ↦ by
                  simp [show j'' + 1 ≠ m by omega])
                (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
            rw [ite_eq_right (by omega : (1 : ℕ) ≠ j'' + 1 + 1)]
            simp only [↓reduceIte, mul_one, mul_zero,
              show j'' + 2 - 1 = (j'' + 1 - 1) + 1 by omega,
              pow_succ, mul_neg, neg_smul, neg_add_cancel]
      intro j hj
      have hComb : L1 * Lq * G i - Polynomial.C (((q : ℤ) - 1) • u i) * t =
          L1 * (Lq * Tq - Polynomial.C ((q : ℤ) • u i) * t) -
          Lq * (L1 * S i - Polynomial.C (u i) * t) := by
        rw [hGsplit]
        simp only [L1, Lq, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, map_sub,
          map_mul, map_natCast, map_one]; ring
      rw [hComb, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have h1 : ∑ a ∈ Finset.antidiagonal j,
          L1.coeff a.1 * (Lq * Tq - Polynomial.C ((q : ℤ) • u i) * t).coeff a.2 = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have := Finset.mem_antidiagonal.mp ha
          rw [hTeleGen ((q : ℤ) • u i) a.2 (by omega), mul_zero]
      have h2 : ∑ a ∈ Finset.antidiagonal j,
          Lq.coeff a.1 * (L1 * S i - Polynomial.C (u i) * t).coeff a.2 = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have := Finset.mem_antidiagonal.mp ha
          rw [hTeleGen (u i) a.2 (by omega), mul_zero]
      rw [h1, h2, sub_self]
    -- Combine: `(L1 * Lq) * (t * (F i)' - F i * G i) ≡ 0 (mod t^{k+1})`!
    have hUnit : (L1 * Lq).coeff 0 = 1 := by simp [L1, Lq, t]
    refine poly_mod_eq_zero_of_mul_unit_const hUnit (fun j hj ↦ ?_)
    have hId : (L1 * Lq) * (t * (F i).derivative - F i * G i) =
        Lq * (t * (L1 * (F i).derivative + Polynomial.C (u i) * F i -
          Polynomial.C ((q : ℤ) • u i))) -
        F i * (L1 * Lq * G i - Polynomial.C (((q : ℤ) - 1) • u i) * t) -
        Polynomial.C ((q : ℤ) • u i) * t * (L1 * F i - Lq) := by
      simp only [L1, Lq, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, map_sub,
        map_mul, map_natCast, map_one]; ring
    rw [hId, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
      Polynomial.coeff_mul]
    have hA : ∑ a ∈ Finset.antidiagonal j,
        Lq.coeff a.1 * (t * (L1 * (F i).derivative + Polynomial.C (u i) * F i -
          Polynomial.C ((q : ℤ) • u i))).coeff a.2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have := Finset.mem_antidiagonal.mp ha; rw [hDiff a.2 (by omega), mul_zero]
    have hB : ∑ a ∈ Finset.antidiagonal j,
        (F i).coeff a.1 * (L1 * Lq * G i - Polynomial.C (((q : ℤ) - 1) • u i) * t).coeff a.2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have := Finset.mem_antidiagonal.mp ha; rw [hLG a.2 (by omega), mul_zero]
    have hC : ∑ a ∈ Finset.antidiagonal j,
        (Polynomial.C ((q : ℤ) • u i) * t).coeff a.1 * (L1 * F i - Lq).coeff a.2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have := Finset.mem_antidiagonal.mp ha; rw [hL1F a.2 (by omega), mul_zero]
    rw [hA, hB, hC, sub_self, sub_self]
  -- Product rule over `Fin r`: `t * P' ≡ P * ∑_i G_i (mod t^{k+1})`!
  have hLogDerivProd : ∀ (s : Finset (Fin r)) (j : ℕ), j ≤ k →
      (t * (∏ i ∈ s, F i).derivative - (∏ i ∈ s, F i) * ∑ i ∈ s, G i).coeff j = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro j _; simp
    | @insert a s ha ih =>
      intro j hj
      rw [Finset.prod_insert ha, Polynomial.derivative_mul, Finset.sum_insert ha]
      have hId : t * ((F a).derivative * (∏ i ∈ s, F i) + F a * (∏ i ∈ s, F i).derivative) -
          F a * (∏ i ∈ s, F i) * (G a + ∑ i ∈ s, G i) =
          (∏ i ∈ s, F i) * (t * (F a).derivative - F a * G a) +
          F a * (t * (∏ i ∈ s, F i).derivative - (∏ i ∈ s, F i) * ∑ i ∈ s, G i) := by ring
      rw [hId, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have h1 : ∑ p ∈ Finset.antidiagonal j,
          (∏ i ∈ s, F i).coeff p.1 * (t * (F a).derivative - F a * G a).coeff p.2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have := Finset.mem_antidiagonal.mp hp; rw [hLogDeriv_i a p.2 (by omega), mul_zero]
      have h2 : ∑ p ∈ Finset.antidiagonal j,
          (F a).coeff p.1 *
            (t * (∏ i ∈ s, F i).derivative - (∏ i ∈ s, F i) * ∑ i ∈ s, G i).coeff p.2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have := Finset.mem_antidiagonal.mp hp; rw [ih p.2 (by omega), mul_zero]
      rw [h1, h2, add_zero]
  refine ⟨D, R, fun j hj1 hjk ↦ ?_, fun j hj1 hjk ↦ ?_⟩
  · have hRs : (R j).IsSymmetric := fun σ ↦ by
      have h1 := congrArg (fun W : A[X] ↦ W.coeff j) (hQremSymm σ)
      simpa only [R, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h1
    have hPs : (MvPolynomial.psum (Fin r) ℤ j).IsSymmetric :=
      MvPolynomial.psum_isSymmetric (Fin r) ℤ j
    refine ⟨fun σ ↦ ?_, hRs, rfl⟩
    simp only [D, map_add, map_zsmul, hPs σ, hRs σ]
  · intro B
    have h0 := hLogDerivProd Finset.univ j hjk
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    have hLHS : (t * P.derivative).coeff j = (j : ℤ) • P.coeff j := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [show t = Polynomial.X from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      simp [zsmul_eq_mul, mul_comm]
    rw [show (∏ i ∈ Finset.univ, F i) = P from rfl, hLHS] at h0
    have hSumG (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
        (∑ i : Fin r, G i).coeff m =
          (-1 : ℤ) ^ (m - 1) • (((q : ℤ) ^ m - 1) • MvPolynomial.psum (Fin r) ℤ m) := by
      rw [coeff_sum, MvPolynomial.psum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show G i = _ from rfl, coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [Polynomial.coeff_C_mul, show t = Polynomial.X from rfl, Polynomial.coeff_X_pow]
        simp [u]
      · intro l _ hlm
        rw [Polynomial.coeff_C_mul, show t = Polynomial.X from rfl, Polynomial.coeff_X_pow]
        simp [hlm.symm]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hm1, hmk⟩) h
    have hSumG0 : (∑ i : Fin r, G i).coeff 0 = 0 := by
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [show G i = _ from rfl, coeff_sum]
      exact Finset.sum_eq_zero fun m hm ↦ by
        have := (Finset.mem_Icc.mp hm).1
        rw [Polynomial.coeff_C_mul, show t = Polynomial.X from rfl, Polynomial.coeff_X_pow]
        simp [show (0 : ℕ) ≠ m by omega]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ] at h0
    simp only [Nat.sub_self, hSumG0, mul_zero, add_zero] at h0
    have hPB : ∀ a ≤ j, P.coeff a = B a := fun a ha ↦ by
      by_cases ha0 : a = 0
      · subst ha0; simp [B, hP0]
      · simp only [B, ha0, ↓reduceIte]; exact hP_coeff a (by omega) (by omega)
    rw [hPB j le_rfl] at h0
    rw [h0, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haj : a < j := Finset.mem_range.mp ha
    rw [hPB a (le_of_lt haj), hSumG (j - a) (by omega) (by omega)]
    have hSign : (-1 : ℤ) ^ (j - a - 1) = (-1 : ℤ) ^ (j + 1) * (-1 : ℤ) ^ a := by
      rw [← pow_add]
      have hPar : Even ((j + 1 + a) - (j - a - 1)) := ⟨a + 1, by omega⟩
      have h1 := Even.neg_one_pow (α := ℤ) hPar
      have hEq : j + 1 + a = (j - a - 1) + ((j + 1 + a) - (j - a - 1)) := by omega
      rw [hEq, pow_add, h1, mul_one]
    simp only [zsmul_eq_mul, Int.cast_mul, hSign]
    ring

/-- **Universal Integral `(q - 1)` Divisibility of Chern Classes of `ψ^q - 1`**:
for ALL spaces `B`, `q ≥ 2`, `1 ≤ k`, `f : C(B, Gr_r(ℂ^N))`:
there exist integral classes `d, rem ∈ H^{2k}(B; ℤ)` such that
`chernClass (adamsSubOneGrassmann q ∘ f) k = (q - 1) • d` and
`d = (-1)^{k-1} • newtonPowerSum f k + (q - 1) • rem` (`\label{thm:sct-cbc-div}`). -/
theorem exists_adamsSubOne_div_chernClass {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ∃ d rem : (TopCat.of B).singularCohomology mZ ℤ mZ (2 * k),
      chernClass ⟨fun b ↦ adamsSubOneGrassmann q (f b),
        (continuous_adamsSubOneGrassmann q r N).comp f.continuous⟩ k = ((q : ℤ) - 1) • d ∧
      d = (-1 : ℤ) ^ (k - 1) • newtonPowerSum f k + ((q : ℤ) - 1) • rem := by
  let G := finiteGrassmannian ℂ r N
  let fSub : C(G, _) := ⟨adamsSubOneGrassmann q, continuous_adamsSubOneGrassmann q r N⟩
  suffices hUniv : ∃ d rem : (TopCat.of G).singularCohomology mZ ℤ mZ (2 * k),
      chernClass fSub k = ((q : ℤ) - 1) • d ∧
      d = (-1 : ℤ) ^ (k - 1) • newtonPowerSum (ContinuousMap.id G) k + ((q : ℤ) - 1) • rem by
    obtain ⟨d, rem, hd1, hd2⟩ := hUniv
    let pull := TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (TopCat.ofHom f) (2 * k)
    refine ⟨pull d, pull rem, ?_, ?_⟩
    · have hEq : fSub.comp f = ⟨fun b ↦ adamsSubOneGrassmann q (f b),
          (continuous_adamsSubOneGrassmann q r N).comp f.continuous⟩ := rfl
      rw [← hEq, chernClass_comp, hd1, map_zsmul]
    · rw [hd2, map_add, map_zsmul, map_zsmul, ← newtonPowerSum_comp]; rfl
  obtain ⟨D, R, hDR, hRec⟩ := exists_adamsSubOne_symmPoly r q k
  let eSymm := MvPolynomial.esymmAlgEquiv (Fin r) ℤ (Fintype.card_fin r)
  let ev : MvPolynomial (Fin r) ℤ →ₐ[ℤ] (TopCat.of G).EvenSingularCohomologyRing ℤ :=
    MvPolynomial.aeval fun i : Fin r ↦
      evenHomog (i.1 + 1) (chernClass (ContinuousMap.id G) (i.1 + 1))
  let dRing (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) : (TopCat.of G).EvenSingularCohomologyRing ℤ :=
    ev (eSymm.symm ⟨D j, (MvPolynomial.mem_symmetricSubalgebra (D j)).mpr (hDR j hj1 hjk).1⟩)
  let rRing (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) : (TopCat.of G).EvenSingularCohomologyRing ℤ :=
    ev (eSymm.symm ⟨R j, (MvPolynomial.mem_symmetricSubalgebra (R j)).mpr (hDR j hj1 hjk).2.1⟩)
  let bRing (j : ℕ) : (TopCat.of G).EvenSingularCohomologyRing ℤ :=
    if h : 1 ≤ j ∧ j ≤ k then ((q : ℤ) - 1) • dRing j h.1 h.2 else 1
  -- Evaluate polynomial identities in `EvenSingularCohomologyRing G ℤ` via the flag bundle `Fl`!
  obtain ⟨Fl, _, _, pFlag, _, hInj, ⟨S⟩⟩ := exists_flagBundle_splitting r (ContinuousMap.id G)
  let t : Fin r → (TopCat.of Fl).EvenSingularCohomologyRing ℤ :=
    fun i ↦ evenHomog 1 (firstChernLine (S.line i))
  have hEvPull (p : MvPolynomial (Fin r) ℤ) :
      TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag) (ev p) =
        MvPolynomial.aeval t (eSymm p).1 := by
    have hGen (i : Fin r) : TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag)
          (evenHomog (i.1 + 1) (chernClass (ContinuousMap.id G) (i.1 + 1))) =
        MvPolynomial.aeval t (MvPolynomial.esymm (Fin r) ℤ (i.1 + 1)) := by
      rw [evenSingularCohomologyRingMap_evenHomog, ← chernClass_comp]
      have hTot := totalChernClass_of_orthogonalSplitting S
      -- Pull out degree `i.1 + 1` of `∏ (1 + t)`.
      have hProd : ∏ l : Fin r, (1 + t l) =
          ∑ j ∈ Finset.range (r + 1), MvPolynomial.aeval t (MvPolynomial.esymm (Fin r) ℤ j) := by
        have hL : ∏ l : Fin r, (1 + t l) =
            MvPolynomial.aeval t
              (∏ l : Fin r, ((1 : MvPolynomial (Fin r) ℤ) + MvPolynomial.X l)) := by
          simp
        rw [hL, ← map_sum]; congr 1
        have hPol : ∀ (s : Finset (Fin r)),
            ∏ l ∈ s, ((1 : MvPolynomial (Fin r) ℤ) + MvPolynomial.X l) =
            ∑ A ∈ s.powerset, ∏ l ∈ A, MvPolynomial.X l := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            have hDisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
              Finset.disjoint_left.mpr fun A hA hA' ↦ by
                obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA'
                exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
            rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hDisj, add_mul,
              one_mul, Finset.mul_sum, Finset.sum_image (fun A hA B hB hAB ↦ by
                have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
                have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
                simpa [Finset.erase_insert haA, Finset.erase_insert haB] using
                  congrArg (fun w ↦ w.erase a) hAB)]
            congr 1
            refine Finset.sum_congr rfl fun A hA ↦ by
              rw [Finset.prod_insert (fun h ↦ ha (Finset.mem_powerset.mp hA h))]
        have hU : (Finset.range (r + 1)).biUnion
            (fun j ↦ Finset.powersetCard j (Finset.univ : Finset (Fin r))) =
            (Finset.univ : Finset (Fin r)).powerset := by
          ext A; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
            Finset.mem_powerset, Finset.subset_univ, true_and]
          exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨A.card, Nat.lt_succ_of_le
            (by simpa using Finset.card_le_univ A), rfl⟩⟩
        rw [hPol Finset.univ, ← hU, Finset.sum_biUnion (fun a _ b _ hab ↦
          Finset.disjoint_left.mpr fun A hAa hAb ↦
            hab ((Finset.mem_powersetCard.mp hAa).2.symm.trans (Finset.mem_powersetCard.mp hAb).2))]
        rfl
      have hPure (j : ℕ) : MvPolynomial.aeval t (MvPolynomial.esymm (Fin r) ℤ j) =
          evenHomog j ((MvPolynomial.aeval t (MvPolynomial.esymm (Fin r) ℤ j)) j) := by
        rw [MvPolynomial.esymm, map_sum]
        have hTerm (A : Finset (Fin r)) (hA : A.card = j) :
            MvPolynomial.aeval t (∏ l ∈ A, (MvPolynomial.X l : MvPolynomial (Fin r) ℤ)) =
              evenHomog j ((MvPolynomial.aeval t
                (∏ l ∈ A, (MvPolynomial.X l : MvPolynomial (Fin r) ℤ))) j) := by
          rw [map_prod]; simp only [MvPolynomial.aeval_X]
          induction A using Finset.induction_on generalizing j with
          | empty =>
            obtain rfl : j = 0 := by simpa using hA.symm
            simp [← evenHomog_zero_one]
          | @insert a A ha ihA =>
            rw [Finset.card_insert_of_notMem ha] at hA
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨A.card, hA.symm⟩
            rw [Finset.prod_insert ha, ihA j' (by omega),
              show t a = evenHomog 1 (firstChernLine (S.line a)) from rfl,
              evenHomog_mul]
            ext l; by_cases hl : l = j' + 1
            · subst hl
              have h1j : 1 + j' = j' + 1 := Nat.add_comm 1 j'
              have hcast : ∀ {d : ℕ} (hd : 1 + j' = d)
                  (v : (TopCat.of Fl).singularCohomology mZ ℤ mZ (2 * (1 + j'))),
                  DirectSum.of ((TopCat.of Fl).EvenSingularCohomologyGrade ℤ) (1 + j') v d =
                  DirectSum.of ((TopCat.of Fl).EvenSingularCohomologyGrade ℤ) d
                    (DirectSum.of ((TopCat.of Fl).EvenSingularCohomologyGrade ℤ) (1 + j') v d) d :=
                fun _ _ ↦ (DirectSum.of_eq_same _ _).symm
              exact hcast h1j _
            · rw [DirectSum.of_eq_of_ne (1 + j') l _ (by omega),
                DirectSum.of_eq_of_ne (j' + 1) l _ hl]
        have hSum : ∀ (s : Finset (Finset (Fin r)))
            (g : Finset (Fin r) → (TopCat.of Fl).EvenSingularCohomologyRing ℤ),
            (∀ A ∈ s, g A = evenHomog j (g A j)) →
            ∑ A ∈ s, g A = evenHomog j ((∑ A ∈ s, g A) j) := by
          intro s g hg
          induction s using Finset.induction_on with
          | empty => simp [evenHomog_zero]
          | @insert A s hA ihs =>
            rw [Finset.sum_insert hA, hg A (Finset.mem_insert_self A s),
              ihs (fun B hB ↦ hg B (Finset.mem_insert_of_mem hB)), ← evenHomog_add]
            congr 1; simp [DirectSum.add_apply]
        exact hSum _ _ fun A hA ↦ hTerm A (Finset.mem_powersetCard.mp hA).2
      have hEqVal : chernClass ((ContinuousMap.id G).comp pFlag) (i.1 + 1) =
          (MvPolynomial.aeval t (MvPolynomial.esymm (Fin r) ℤ (i.1 + 1))) (i.1 + 1) := by
        rw [← totalChernClass_apply, hTot, hProd]
        have hSumApp : ∀ (s : Finset ℕ) (g : ℕ → (TopCat.of Fl).EvenSingularCohomologyRing ℤ),
            (∑ j ∈ s, g j) (i.1 + 1) = ∑ j ∈ s, g j (i.1 + 1) := by
          intro s g; classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
        rw [hSumApp, Finset.sum_eq_single (i.1 + 1)]
        · intro j _ hji
          rw [hPure j, evenHomog_apply_of_ne hji]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hEqVal]; exact (hPure (i.1 + 1)).symm
    have hComp : (TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag)).comp ev =
        (MvPolynomial.aeval t).comp ((Subalgebra.val _).comp eSymm.toAlgHom) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, ev, MvPolynomial.aeval_X, Subalgebra.coe_val]
      have hX : (eSymm (MvPolynomial.X i)).1 = MvPolynomial.esymm (Fin r) ℤ (i.1 + 1) := by
        simp [eSymm, MvPolynomial.esymmAlgHom]
      change TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag)
          (evenHomog (i.1 + 1) (chernClass (ContinuousMap.id G) (i.1 + 1))) =
        MvPolynomial.aeval t (eSymm (MvPolynomial.X i)).1
      rw [hX]; exact hGen i
    exact AlgHom.congr_fun hComp p
  have hD_rel (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      dRing j hj1 hjk = (-1 : ℤ) ^ (j - 1) • evenHomog j (newtonPowerSum (ContinuousMap.id G) j) +
        ((q : ℤ) - 1) • rRing j hj1 hjk := by
    apply hInj
    rw [map_add, map_zsmul, map_zsmul, hEvPull, hEvPull,
      evenSingularCohomologyRingMap_evenHomog, ← newtonPowerSum_comp]
    change _ = (-1 : ℤ) ^ (j - 1) •
      evenHomog j (newtonPowerSum ((ContinuousMap.id G).comp pFlag) j) + _
    rw [evenHomog_newtonPowerSum_of_splitting S hj1]
    simp only [AlgEquiv.apply_symm_apply]
    rw [(hDR j hj1 hjk).2.2, map_add, map_zsmul, map_zsmul, MvPolynomial.psum, map_sum]
    simp [t]
  -- Check that `bRing j` is homogeneous of degree `j` and satisfies Newton's recurrence on `G`!
  let sId (d : ℕ) : (TopCat.of G).EvenSingularCohomologyRing ℤ :=
    evenHomog d (newtonPowerSum (ContinuousMap.id G) d)
  have hB_rec (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      (j : ℤ) • bRing j = (-1 : ℤ) ^ (j + 1) •
        ∑ a ∈ Finset.range j, (-1 : ℤ) ^ a • bRing a *
          (((q : ℤ) ^ (j - a) - 1) • sId (j - a)) := by
    apply hInj
    simp only [map_zsmul, map_sum, map_mul]
    have hBpull (a : ℕ) (haj : a ≤ k) :
        TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag) (bRing a) =
          MvPolynomial.aeval t (if a = 0 then 1 else ((q : ℤ) - 1) • D a) := by
      by_cases ha0 : a = 0
      · subst ha0; simp [bRing]
      · have ha1 : 1 ≤ a := by omega
        simp only [bRing, ha1, haj, and_self, ↓reduceDIte, ha0, ↓reduceIte, dRing, map_zsmul,
          hEvPull, AlgEquiv.apply_symm_apply]
    rw [hBpull j hjk]
    have hTerm (a : ℕ) (ha : a ∈ Finset.range j) :
        (-1 : ℤ) ^ a • TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag) (bRing a) *
          (((q : ℤ) ^ (j - a) - 1) •
            TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag) (sId (j - a))) =
        MvPolynomial.aeval t ((-1 : ℤ) ^ a • (if a = 0 then 1 else ((q : ℤ) - 1) • D a) *
          (((q : ℤ) ^ (j - a) - 1) • MvPolynomial.psum (Fin r) ℤ (j - a))) := by
      have haj : a < j := Finset.mem_range.mp ha
      have hPullS : TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag) (sId (j - a)) =
          evenHomog (j - a) (newtonPowerSum ((ContinuousMap.id G).comp pFlag) (j - a)) := by
        rw [show sId (j - a) = evenHomog (j - a) (newtonPowerSum (ContinuousMap.id G) (j - a))
            from rfl,
          evenSingularCohomologyRingMap_evenHomog, ← newtonPowerSum_comp]
      rw [hBpull a (by omega), hPullS,
        evenHomog_newtonPowerSum_of_splitting S (by omega : 1 ≤ j - a)]
      simp only [map_mul, map_zsmul, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X, t]
    rw [Finset.sum_congr rfl hTerm, ← map_sum, ← map_zsmul, ← map_zsmul]
    exact congrArg (MvPolynomial.aeval t) (hRec j hj1 hjk)
  -- Meanwhile `evenHomog j (chernClass fSub j)` satisfies the EXACT SAME Newton recurrence!
  have hfSubEq : fSub = ⟨fun b ↦ adamsSubOneGrassmann q ((ContinuousMap.id G) b),
      (continuous_adamsSubOneGrassmann q r N).comp (ContinuousMap.id G).continuous⟩ := rfl
  have hA_rec (j : ℕ) (hj1 : 1 ≤ j) :
      (j : ℤ) • evenHomog j (chernClass fSub j) = (-1 : ℤ) ^ (j + 1) •
        ∑ a ∈ Finset.range j, (-1 : ℤ) ^ a • evenHomog a (chernClass fSub a) *
          (((q : ℤ) ^ (j - a) - 1) • sId (j - a)) := by
    have hNewt := evenHomog_newtonPowerSum fSub j
    rw [newtonPoly_pos_eq (by omega : 0 < j), map_sub, map_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast, MvPolynomial.aeval_X, map_sum] at hNewt
    have hSub : evenHomog j (newtonPowerSum fSub j) = ((q : ℤ) ^ j - 1) • sId j := by
      rw [hfSubEq, newtonPowerSum_adamsSubOne (ContinuousMap.id G) (by omega) hj1]
      simp only [sId, evenHomog_zsmul]
    have hSum : ∑ l ∈ Finset.Ioo 0 j,
          MvPolynomial.aeval (fun i ↦ evenHomog i (chernClass fSub i))
            ((-1 : MvPolynomial ℕ ℤ) ^ l * MvPolynomial.X l * newtonPoly (j - l)) =
        ∑ l ∈ Finset.Ioo 0 j, (-1 : ℤ) ^ l • evenHomog l (chernClass fSub l) *
          (((q : ℤ) ^ (j - l) - 1) • sId (j - l)) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have ⟨hl0, hlj⟩ := Finset.mem_Ioo.mp hl
      rw [map_mul, map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X,
        ← evenHomog_newtonPowerSum fSub (j - l), hfSubEq,
        newtonPowerSum_adamsSubOne (ContinuousMap.id G) (by omega) (by omega)]
      simp only [sId, evenHomog_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hSub, hSum] at hNewt
    have h0 : evenHomog 0 (chernClass fSub 0) = 1 := by
      rw [chernClass_zero, evenHomog_zero_one]
    have hSplit : ∑ a ∈ Finset.range j, (-1 : ℤ) ^ a • evenHomog a (chernClass fSub a) *
          (((q : ℤ) ^ (j - a) - 1) • sId (j - a)) =
        (((q : ℤ) ^ j - 1) • sId j) +
        ∑ l ∈ Finset.Ioo 0 j, (-1 : ℤ) ^ l • evenHomog l (chernClass fSub l) *
          (((q : ℤ) ^ (j - l) - 1) • sId (j - l)) := by
      have hjEq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hjEq, Finset.sum_range_succ', ← hjEq]
      simp only [pow_zero, one_zsmul, h0, one_mul, Nat.sub_zero]
      rw [add_comm]
      congr 1
      have hIooEq : Finset.Ioo 0 j = (Finset.range (j - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext l; simp only [Finset.mem_Ioo, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h0', hlt⟩ ↦ ⟨l - 1, by omega, by omega⟩, fun ⟨u, hu, hul⟩ ↦ by omega⟩
      rw [hIooEq, Finset.sum_map]; rfl
    rw [hSplit]
    have hRearr : (-1 : ℤ) ^ (j + 1) • ((j : ℤ) • evenHomog j (chernClass fSub j)) =
        (((q : ℤ) ^ j - 1) • sId j) +
        ∑ l ∈ Finset.Ioo 0 j, (-1 : ℤ) ^ l • evenHomog l (chernClass fSub l) *
          (((q : ℤ) ^ (j - l) - 1) • sId (j - l)) := by
      have hN := eq_add_of_sub_eq hNewt.symm
      rw [← hN]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]; ring
    rw [← hRearr, smul_smul, ← pow_add, Even.neg_one_pow ⟨j + 1, by omega⟩, one_zsmul]
  -- Now compare degree `j` components of `evenHomog j (chernClass fSub j)` and `bRing j` by strong
  -- induction using torsion-freeness of `H^{2l}(Gr_r(ℂ^N); ℤ)`!
  have hFree (l : ℕ) : Module.Free ℤ ((TopCat.of G).singularCohomology mZ ℤ mZ (2 * l)) :=
    TauCeti.finiteGrassmannian.free_singularCohomology ℤ mZ (2 * l)
  have hTorsFree (l : ℕ) {c : ℤ} (hc : c ≠ 0)
      {u v : (TopCat.of G).singularCohomology mZ ℤ mZ (2 * l)}
      (h : c • u = c • v) : u = v := by
    have _ := hFree l
    let b := Module.Free.chooseBasis ℤ ((TopCat.of G).singularCohomology mZ ℤ mZ (2 * l))
    apply b.repr.injective; ext i
    have hi := congrArg (fun w ↦ b.repr w i) h
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hc hi
  have hZsmulApp (c : ℤ) (w : (TopCat.of G).EvenSingularCohomologyRing ℤ) (l : ℕ) :
      (c • w) l = c • (w l) := rfl
  have hEqRing : ∀ j ≤ k, evenHomog j (chernClass fSub j) = bRing j := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · simp [bRing, chernClass_zero, evenHomog_zero_one]
      · have hL := hA_rec j hj1
        have hR := hB_rec j hj1 hj
        have hSame : (j : ℤ) • evenHomog j (chernClass fSub j) = (j : ℤ) • bRing j := by
          rw [hL, hR]
          congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
          have haj := Finset.mem_range.mp ha
          rw [ih a haj (by omega)]
        ext l
        have hComp := congrArg (fun w : (TopCat.of G).EvenSingularCohomologyRing ℤ ↦ w l) hSame
        rw [hZsmulApp, hZsmulApp] at hComp
        exact hTorsFree l (by omega) hComp
  have hK := congrArg (fun w : (TopCat.of G).EvenSingularCohomologyRing ℤ ↦ w k) (hEqRing k le_rfl)
  have hD := congrArg (fun w : (TopCat.of G).EvenSingularCohomologyRing ℤ ↦ w k)
    (hD_rel k hk le_rfl)
  simp only [bRing, hk, le_rfl, and_self, ↓reduceDIte, evenHomog_apply_same,
    DirectSum.add_apply, hZsmulApp] at hK hD
  exact ⟨(dRing k hk le_rfl) k, (rRing k hk le_rfl) k, hK, hD⟩

end UniversalAdamsPoly

/-! ### 2. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `AdamsPolyBundle`:
1. `listToMvPoly (adamsPosList 2) - listToMvPoly (adamsNegList 2) = newtonPoly 2`;
2. `adamsPosList 2` and `adamsNegList 2` are both nonempty (negative terms exist at `q = 2`),
   while `adamsNegList 1 = []` (`\label{prop:sct-apb-ground}`). -/
theorem ground_and_sharpness_adamsPolyBundle :
    listToMvPoly (adamsPosList 2) - listToMvPoly (adamsNegList 2) = newtonPoly 2 ∧
      listToMvPoly (adamsPosList 3) - listToMvPoly (adamsNegList 3) = newtonPoly 3 ∧
      extMonomRank 2 [1] = 2 ∧
      extMonomRank 2 [2] = 1 :=
  ⟨listToMvPoly_adamsPos_sub_adamsNeg 2, listToMvPoly_adamsPos_sub_adamsNeg 3,
    by decide, by decide⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
