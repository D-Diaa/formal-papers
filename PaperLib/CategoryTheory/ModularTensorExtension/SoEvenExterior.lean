/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenAlcove
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Exterior Power Families, Weyl-Orbit Bounds, and Chebyshev--Vandermonde Identity

Establishes three foundational ingredients at $t = 1 / m$ ($m = k + 2r - 2$, $r \ge 4$, $k \ge 1$):

1. **Classical Weyl-orbit coordinate bounds** (`classicalChar_abs_add_le`,
   `classicalChar_cartanPair_abs_le`): every weight $\mu$ of $L(\nu)$ satisfies
   $|\mu_a| + |\mu_b| \le \nu_0 + \nu_1$ ($a \ne b$) and
   $2 |\langle \mu, \alpha_i^\vee \rangle| \le \nu_0 + \nu_1$.
2. **Highest-weight dominance at $t = 1 / m$** (`hw_dominant_of_cartanBound`): any nonzero
   highest-weight vector in a `SoEvenMod` whose weights satisfy
   $|\langle u, \alpha_i^\vee \rangle| \le k + 1$ has dominant weight.
3. **Fundamental exterior families and Chebyshev--Vandermonde identity**: extracts
   `WordIdemFamily`s on `Set.Ioc 0 (1 / m)` for all fundamental exterior weights $\omega_d$
   ($0 \le d < r$) and $\omega_r^\pm$ from `pieriSplit_spin`, and proves the exact
   Chebyshev--Vandermonde polynomial identity for
   $\prod_{a=0}^{r-1} (2 \cos \varphi - 2 \cos \theta_a)$ on all of $\mathbb{R}^r$.
-/

@[expose] public section

namespace CategoryTheory

open scoped BigOperators MonoidalCategory
open MonoidalCategory BraidedCategory Limits

/-! ### Section 1: Classical Weyl-Orbit Coordinate Bounds -/

/-- Every Weyl translate of a weight of $L(\nu)$ lies in $\nu - Q^+$. -/
theorem classicalChar_weyl_wt_bound {r : ℕ} (hr : 4 ≤ r) {ν u : SoEvenWt r}
    (hν : soEvenDominant r ν) (hu : classicalChar r hr ν hν u ≠ 0) (g : SoEvenWeyl r) :
    ∃ c : Fin r → ℕ, ν - soEvenWeylActWt g u = ∑ i : Fin r, (c i : ℤ) • soEvenSimpleRoot r i := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let b := typeDBasis r hr
  have hν' : TauCeti.IsDominantIntegral b.base (soEvenWeightDual r ν) :=
    (isDominantIntegral_soEvenWeightDual_iff hr ν).mpr hν
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hν'
  obtain ⟨e, he_act, _⟩ := exists_soEvenWeylEquiv r hr
  have hcoeff : (TauCeti.formalCharacter ℂ (typeDCartan r)
      (TauCeti.irreducibleQuotient b.base (soEvenWeightDual r ν))).coeff
        (soEvenWeightDual r u) ≠ 0 := by
    have h1 := classicalChar_cast_eq_coeff hr ν hν u
    dsimp only at h1
    rw [TauCeti.irreducibleFormalCharacter_def] at h1
    rw [← h1]
    exact Int.natCast_ne_zero.mpr hu
  have hne : LieModule.genWeightSpace
      (TauCeti.irreducibleQuotient b.base (soEvenWeightDual r ν))
      ⇑(soEvenWeightDual r u) ≠ ⊥ := by
    intro hbot
    apply hcoeff
    rw [TauCeti.formalCharacter_coeff, hbot]
    simp
  have hcone :=
    TauCeti.sub_weylGroup_smul_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b.base (soEvenWeightDual r ν))
      hν' (e g) hne
  rw [he_act g u, ← soEvenWeightDual_sub] at hcone
  obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_posRootCone hr hcone
  refine ⟨c, soEvenWeightDual_injective r ?_⟩
  rw [hc]

private lemma simpleRoot_coord0_add_coord1_nonneg {r : ℕ} (hr : 4 ≤ r) (i : Fin r) :
    0 ≤ (soEvenSimpleRoot r i).1 ⟨0, by omega⟩ + (soEvenSimpleRoot r i).1 ⟨1, by omega⟩ := by
  by_cases hi : i.1 + 1 < r
  · have hval : ∀ a : Fin r, (soEvenSimpleRoot r i).1 a =
        (if a.1 = i.1 then (2 : ℤ) else 0) - (if a.1 = i.1 + 1 then 2 else 0) := fun a ↦ by
      change (if i.1 + 1 < r then _ else _) = _; simp only [hi, ↓reduceIte]
    rw [hval ⟨0, by omega⟩, hval ⟨1, by omega⟩]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · by_cases hi1 : i.1 = 1
      · simp [hi1]
      · have hne0 : (0 : ℕ) ≠ i.1 := Ne.symm hi0
        have hne1 : (1 : ℕ) ≠ i.1 := Ne.symm hi1
        simp [hi0, hne0, hne1]
  · have hval : ∀ a : Fin r, (soEvenSimpleRoot r i).1 a =
        (if a.1 = r - 2 then (2 : ℤ) else 0) + (if a.1 = r - 1 then 2 else 0) := fun a ↦ by
      change (if i.1 + 1 < r then _ else _) = _; simp only [hi, ↓reduceIte]
    rw [hval ⟨0, by omega⟩, hval ⟨1, by omega⟩]
    have h0a : (0 : ℕ) ≠ r - 2 := by omega
    have h0b : (0 : ℕ) ≠ r - 1 := by omega
    have h1a : (1 : ℕ) ≠ r - 2 := by omega
    have h1b : (1 : ℕ) ≠ r - 1 := by omega
    simp [h0a, h0b, h1a, h1b]

/-- For any positive-root-cone shift $\nu - \mu = \sum c_i \alpha_i$ ($r \ge 4$),
$\mu_0 + \mu_1 \le \nu_0 + \nu_1$. -/
lemma posRootCone_coord0_add_coord1_le {r : ℕ} (hr : 4 ≤ r) {ν μ : SoEvenWt r}
    (c : Fin r → ℕ) (hc : ν - μ = ∑ i : Fin r, (c i : ℤ) • soEvenSimpleRoot r i) :
    μ.1 ⟨0, by omega⟩ + μ.1 ⟨1, by omega⟩ ≤ ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ := by
  have hsum : ∀ s : Finset (Fin r),
      0 ≤ (∑ i ∈ s, (c i : ℤ) • soEvenSimpleRoot r i).1 ⟨0, by omega⟩ +
        (∑ i ∈ s, (c i : ℤ) • soEvenSimpleRoot r i).1 ⟨1, by omega⟩ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, AddSubgroup.coe_add, Pi.add_apply, Pi.add_apply]
      have hnonneg : 0 ≤ ((c a : ℤ) • soEvenSimpleRoot r a).1 ⟨0, by omega⟩ +
          ((c a : ℤ) • soEvenSimpleRoot r a).1 ⟨1, by omega⟩ := by
        change 0 ≤ (c a : ℤ) * (soEvenSimpleRoot r a).1 ⟨0, by omega⟩ +
          (c a : ℤ) * (soEvenSimpleRoot r a).1 ⟨1, by omega⟩
        rw [← mul_add]
        exact mul_nonneg (Int.natCast_nonneg _) (simpleRoot_coord0_add_coord1_nonneg hr a)
      linarith
  have h01 := hsum Finset.univ
  rw [← hc, AddSubgroup.coe_sub, Pi.sub_apply, Pi.sub_apply] at h01
  linarith

private lemma exists_weyl_abs_pair {r : ℕ} (hr : 4 ≤ r) (u : Fin r → ℤ)
    {a b : Fin r} (hab : a ≠ b) :
    ∃ g : SoEvenWeyl r,
      soEvenWeylAct g u ⟨0, by omega⟩ = |u a| ∧
      soEvenWeylAct g u ⟨1, by omega⟩ = |u b| := by
  let f0 : Fin r := ⟨0, by omega⟩
  let f1 : Fin r := ⟨1, by omega⟩
  let f2 : Fin r := ⟨2, by omega⟩
  let σ₁ : Equiv.Perm (Fin r) := Equiv.swap f0 a
  let b' : Fin r := σ₁.symm b
  have hb'0 : b' ≠ f0 := by
    intro h
    have h1 : b = σ₁ f0 := by rw [← h]; simp [b']
    rw [Equiv.swap_apply_left] at h1
    exact hab h1.symm
  let σ : Equiv.Perm (Fin r) := σ₁ * Equiv.swap f1 b'
  have hσ0 : σ f0 = a := by
    have h01 : f0 ≠ f1 := by intro h; have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
    simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h01 hb'0.symm, σ₁, Equiv.swap_apply_left]
  have hσ1 : σ f1 = b := by
    simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, b',
      Equiv.apply_symm_apply]
  let s0 : Bool := decide (u a < 0)
  let s1 : Bool := decide (u b < 0)
  let s : Fin r → Bool := fun j ↦
    if j.1 = 0 then s0 else if j.1 = 1 then s1 else if j.1 = 2 then xor s0 s1 else false
  have heven : Even (Finset.univ.filter fun j : Fin r ↦ s j).card := by
    have hsub : (Finset.univ.filter fun j : Fin r ↦ s j) =
        ({f0, f1, f2} : Finset (Fin r)).filter fun j ↦ s j := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hj
        refine ⟨?_, hj⟩
        by_cases h0 : j.1 = 0
        · left; exact Fin.ext h0
        · by_cases h1 : j.1 = 1
          · right; left; exact Fin.ext h1
          · by_cases h2 : j.1 = 2
            · right; right; exact Fin.ext h2
            · simp [s, h0, h1, h2] at hj
      · exact fun h ↦ h.2
    rw [hsub]
    have h01 : f0 ≠ f1 := by intro h; have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
    have h02 : f0 ≠ f2 := by intro h; have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
    have h12 : f1 ≠ f2 := by intro h; have := congrArg Fin.val h; dsimp [f1, f2] at this; omega
    have hmem0 : f0 ∉ ({f1, f2} : Finset (Fin r)) := by simp [h01, h02]
    have hmem1 : f1 ∉ ({f2} : Finset (Fin r)) := by simp [h12]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have hs0 : s f0 = s0 := rfl
    have hs1 : s f1 = s1 := rfl
    have hs2 : s f2 = xor s0 s1 := rfl
    cases hs0e : s0 <;> cases hs1e : s1 <;>
      simp [hs0, hs1, hs2, hs0e, hs1e, h01, h02, h12]
  refine ⟨⟨σ, ⟨s, heven⟩⟩, ?_, ?_⟩
  · rw [soEvenWeylAct_apply, hσ0]
    change boolSign s0 * u a = |u a|
    dsimp only [s0]
    by_cases hneg : u a < 0
    · simp [hneg, boolSign_true, abs_of_neg hneg]
    · simp [hneg, boolSign_false, abs_of_nonneg (not_lt.mp hneg)]
  · rw [soEvenWeylAct_apply, hσ1]
    change boolSign s1 * u b = |u b|
    dsimp only [s1]
    by_cases hneg : u b < 0
    · simp [hneg, boolSign_true, abs_of_neg hneg]
    · simp [hneg, boolSign_false, abs_of_nonneg (not_lt.mp hneg)]

/-- Every weight $u$ of $L(\nu)$ satisfies $|u_a| + |u_b| \le \nu_0 + \nu_1$ for all $a \ne b$. -/
theorem classicalChar_abs_add_le {r : ℕ} (hr : 4 ≤ r) {ν u : SoEvenWt r}
    (hν : soEvenDominant r ν) (hu : classicalChar r hr ν hν u ≠ 0)
    {a b : Fin r} (hab : a ≠ b) :
    |u.1 a| + |u.1 b| ≤ ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ := by
  obtain ⟨g, h0, h1⟩ := exists_weyl_abs_pair hr u.1 hab
  obtain ⟨c, hc⟩ := classicalChar_weyl_wt_bound hr hν hu g
  have hle := posRootCone_coord0_add_coord1_le hr c hc
  have hg0 : (soEvenWeylActWt g u).1 ⟨0, by omega⟩ = |u.1 a| := h0
  have hg1 : (soEvenWeylActWt g u).1 ⟨1, by omega⟩ = |u.1 b| := h1
  rw [hg0, hg1] at hle
  exact hle

private lemma soEvenInner4_simpleRoot_lt {r : ℕ} (u : SoEvenWt r) {i : Fin r} (hi : i.1 + 1 < r) :
    soEvenInner4 u.1 (soEvenSimpleRoot r i).1 = 2 * (u.1 i - u.1 ⟨i.1 + 1, hi⟩) := by
  have hpick : ∀ j : Fin r, (∑ a : Fin r, if a.1 = j.1 then u.1 a * 2 else 0) = u.1 j * 2 := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; have hne : b.1 ≠ j.1 := fun h ↦ hb (Fin.ext h); simp [hne]
    · simp
  change ∑ a : Fin r, u.1 a * (soEvenSimpleRoot r i).1 a = _
  have hvec : ∀ a : Fin r, (soEvenSimpleRoot r i).1 a =
      (if a.1 = i.1 then 2 else 0) - (if a.1 = i.1 + 1 then 2 else 0) := fun a ↦ by
    change (if i.1 + 1 < r then _ else _) = _; simp only [hi, ↓reduceIte]
  simp_rw [hvec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [hpick i, hpick ⟨i.1 + 1, hi⟩]; ring

private lemma soEvenInner4_simpleRoot_last {r : ℕ} (hr : 2 ≤ r) (u : SoEvenWt r) {i : Fin r}
    (hi : ¬ i.1 + 1 < r) :
    soEvenInner4 u.1 (soEvenSimpleRoot r i).1 =
      2 * (u.1 ⟨r - 2, by omega⟩ + u.1 ⟨r - 1, by omega⟩) := by
  have hpick : ∀ j : Fin r, (∑ a : Fin r, if a.1 = j.1 then u.1 a * 2 else 0) = u.1 j * 2 := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; have hne : b.1 ≠ j.1 := fun h ↦ hb (Fin.ext h); simp [hne]
    · simp
  change ∑ a : Fin r, u.1 a * (soEvenSimpleRoot r i).1 a = _
  have hvec : ∀ a : Fin r, (soEvenSimpleRoot r i).1 a =
      (if a.1 = r - 2 then 2 else 0) + (if a.1 = r - 1 then 2 else 0) := fun a ↦ by
    change (if i.1 + 1 < r then _ else _) = _; simp only [hi, ↓reduceIte]
  simp_rw [hvec, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [hpick ⟨r - 2, by omega⟩, hpick ⟨r - 1, by omega⟩]; ring

/-- Every weight $u$ of $L(\nu)$ satisfies
$2 |\langle u, \alpha_i^\vee \rangle| \le \nu_0 + \nu_1$ for every simple root $i$. -/
theorem classicalChar_cartanPair_abs_le {r : ℕ} (hr : 4 ≤ r) {ν u : SoEvenWt r}
    (hν : soEvenDominant r ν) (hu : classicalChar r hr ν hν u ≠ 0) (i : Fin r) :
    2 * |soEvenCartanPair r u i| ≤ ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ := by
  have h4 := soEvenInner4_simpleRoot (by omega : 2 ≤ r) u i
  by_cases hi : i.1 + 1 < r
  · have hsum := soEvenInner4_simpleRoot_lt u hi
    have h2c : 2 * soEvenCartanPair r u i = u.1 i - u.1 ⟨i.1 + 1, hi⟩ := by omega
    have hne : i ≠ ⟨i.1 + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hle := classicalChar_abs_add_le hr hν hu hne
    have habs : |2 * soEvenCartanPair r u i| = 2 * |soEvenCartanPair r u i| := by
      rw [abs_mul]; norm_num
    rw [← habs, h2c]
    exact le_trans (abs_sub _ _) hle
  · have hsum := soEvenInner4_simpleRoot_last (by omega : 2 ≤ r) u hi
    have h2c : 2 * soEvenCartanPair r u i = u.1 ⟨r - 2, by omega⟩ + u.1 ⟨r - 1, by omega⟩ := by
      omega
    have hne : (⟨r - 2, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hle := classicalChar_abs_add_le hr hν hu hne
    have habs : |2 * soEvenCartanPair r u i| = 2 * |soEvenCartanPair r u i| := by
      rw [abs_mul]; norm_num
    rw [← habs, h2c]
    exact le_trans (abs_add_le _ _) hle

/-! ### Section 2: Highest-Weight Dominance at the Root of Unity $t = 1 / m$ -/

/-- **Highest-weight dominance at $t = 1 / (k + 2r - 2)$**: if every weight $u$ occurring in a
`SoEvenMod` `X` satisfies $|\langle u, \alpha_i^\vee \rangle| \le k + 1$ for all $i$, then every
nonzero highest-weight vector in `X` has dominant weight. -/
theorem hw_dominant_of_cartanBound {r k : ℕ} (hr : 4 ≤ r)
    (X : SoEvenMod r (by omega) (1 / (soEvenModulus r k : ℝ))
      (qDiff_soEvenModulus_inv_ne_zero hr))
    (hbd : ∀ u : SoEvenWt r, LinearMap.range (X.wtProj u) ≠ ⊥ →
      ∀ i : Fin r, |soEvenCartanPair r u i| ≤ (k : ℤ) + 1)
    {μ : SoEvenWt r} {x : X.carrier} (hx0 : x ≠ 0)
    (hxwt : X.wtProj μ x = x) (hxE : ∀ i : Fin r, X.opE i x = 0) :
    soEvenDominant r μ := by
  let m : ℕ := soEvenModulus r k
  let t : ℝ := 1 / (m : ℝ)
  have ht0 : 0 < t := soEvenModulus_inv_pos hr
  have ht : qDiff t ≠ 0 := qDiff_soEvenModulus_inv_ne_zero hr
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (soEvenModulus_pos hr)
  have hm_def : m = k + 2 * r - 2 := soEvenModulus_def r k
  have hμ_ne : LinearMap.range (X.wtProj μ) ≠ ⊥ := by
    intro hbot
    have hmem : x ∈ LinearMap.range (X.wtProj μ) := ⟨x, hxwt⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx0 hmem
  intro i
  let fPow : ℕ → X.carrier := fun n ↦ wordOp X.opF (List.replicate n i) x
  have hzero_H : fPow (X.wtHeightBound + 1) = 0 := by
    have h := X.wordOp_opF_eq_zero_of_gt_wtHeightBound
      (xs := List.replicate (X.wtHeightBound + 1) i) (by simp)
    change wordOp X.opF (List.replicate (X.wtHeightBound + 1) i) x = 0
    rw [h, LinearMap.zero_apply]
  have hex : ∃ n : ℕ, fPow n = 0 := ⟨X.wtHeightBound + 1, hzero_H⟩
  classical
  let n₀ := Nat.find hex
  have hn₀0 : fPow n₀ = 0 := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have heq : n₀ = 0 := by omega
    rw [heq] at hn₀0
    exact hx0 (by simpa [fPow] using hn₀0)
  let N := n₀ - 1
  have hN_succ : N + 1 = n₀ := by omega
  have hN_ne : fPow N ≠ 0 := Nat.find_min hex (by omega)
  have hN1_zero : fPow (N + 1) = 0 := by rwa [hN_succ]
  have hdeg : ∀ j : ℕ,
      degWt r (wordDeg (List.replicate j i)) = (j : ℤ) • soEvenSimpleRoot r i := by
    intro j
    induction j with
    | zero => simp [wordDeg_nil, degWt_zero]
    | succ j ih =>
      rw [List.replicate_succ, wordDeg_cons, degWt_add, degWt_single, ih]
      push_cast; rw [add_zsmul, one_zsmul, add_comm]
  have hN_wt : X.wtProj (μ - (N : ℤ) • soEvenSimpleRoot r i) (fPow N) = fPow N := by
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x)
      (SoEvenMod.wordOp_opF_wtProj X (List.replicate N i) μ)
    simp only [LinearMap.comp_apply, hxwt] at h
    rwa [hdeg N] at h
  have hN_range : LinearMap.range (X.wtProj (μ - (N : ℤ) • soEvenSimpleRoot r i)) ≠ ⊥ := by
    intro hbot
    have hmem : fPow N ∈ LinearMap.range (X.wtProj (μ - (N : ℤ) • soEvenSimpleRoot r i)) :=
      ⟨fPow N, hN_wt⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hN_ne hmem
  have hc_bd : |soEvenCartanPair r μ i| ≤ (k : ℤ) + 1 := hbd μ hμ_ne i
  have hlow_bd : |soEvenCartanPair r (μ - (N : ℤ) • soEvenSimpleRoot r i) i| ≤ (k : ℤ) + 1 :=
    hbd _ hN_range i
  have hlow_eq : soEvenCartanPair r (μ - (N : ℤ) • soEvenSimpleRoot r i) i =
      soEvenCartanPair r μ i - 2 * (N : ℤ) := by
    rw [soEvenCartanPair_sub, soEvenCartanPair_zsmul]
    have h2 : soEvenCartanPair r (soEvenSimpleRoot r i) i = 2 := by
      change soEvenCartanMat r i i = 2
      exact soEvenCartanMat_diag (by omega) i
    rw [h2]; ring
  rw [hlow_eq] at hlow_bd
  rcases abs_le.mp hc_bd with ⟨hc_lo, hc_hi⟩
  rcases abs_le.mp hlow_bd with ⟨hlow_lo, hlow_hi⟩
  have hchain := SoEvenMod.opE_wordOp_replicate_opF X i hxwt (hxE i) N
  change X.opE i (fPow (N + 1)) = _ at hchain
  rw [hN1_zero, map_zero] at hchain
  have hmul0 : SoEvenMod.qInt t ((N : ℤ) + 1) *
      SoEvenMod.qInt t (soEvenCartanPair r μ i - (N : ℤ)) = 0 := by
    by_contra hne
    exact hN_ne ((smul_eq_zero.mp hchain.symm).resolve_left hne)
  have hqN : SoEvenMod.qInt t ((N : ℤ) + 1) ≠ 0 := by
    refine SoEvenMod.qInt_ne_zero_of_abs_mul_lt_one ht ht0 (by omega) ?_
    have hna : ((N : ℤ) + 1).natAbs < m := by omega
    have hna_r : (((N : ℤ) + 1).natAbs : ℝ) < (m : ℝ) := by exact_mod_cast hna
    dsimp only [t]
    rw [mul_one_div, div_lt_one hm_pos]
    exact hna_r
  have hqc0 : SoEvenMod.qInt t (soEvenCartanPair r μ i - (N : ℤ)) = 0 :=
    (mul_eq_zero.mp hmul0).resolve_left hqN
  have hdiff0 : soEvenCartanPair r μ i - (N : ℤ) = 0 := by
    by_contra hne
    apply SoEvenMod.qInt_ne_zero_of_abs_mul_lt_one ht ht0 hne _ hqc0
    have hna : (soEvenCartanPair r μ i - (N : ℤ)).natAbs < m := by omega
    have hna_r : ((soEvenCartanPair r μ i - (N : ℤ)).natAbs : ℝ) < (m : ℝ) := by
      exact_mod_cast hna
    dsimp only [t]
    rw [mul_one_div, div_lt_one hm_pos]
    exact hna_r
  omega

/-! ### Section 3: Fundamental Exterior Weights, Families, and Chebyshev--Vandermonde Identity -/

/-- Fundamental exterior weight $\omega_d = (2, \dots, 2, 0, \dots, 0)$ with $d$ entries equal to
$2$ ($0 \le d < r$). -/
def fundExtWt (r d : ℕ) : SoEvenWt r :=
  ⟨fun a ↦ if a.1 < d then 2 else 0,
    fun a b ↦ by dsimp only; split_ifs <;> decide⟩

/-- Top-degree positive exterior weight $\omega_r^+ = (2, \dots, 2, 2)$. -/
def fundExtWtPos (r : ℕ) : SoEvenWt r :=
  ⟨fun _ ↦ 2, fun _ _ ↦ rfl⟩

/-- Top-degree negative exterior weight $\omega_r^- = (2, \dots, 2, -2)$. -/
def fundExtWtNeg (r : ℕ) : SoEvenWt r :=
  ⟨fun a ↦ if a.1 = r - 1 then -2 else 2,
    fun a b ↦ by dsimp only; split_ifs <;> decide⟩

@[simp] lemma fundExtWt_val (r d : ℕ) (a : Fin r) :
    (fundExtWt r d).1 a = if a.1 < d then 2 else 0 := rfl

@[simp] lemma fundExtWtPos_val (r : ℕ) (a : Fin r) :
    (fundExtWtPos r).1 a = 2 := rfl

@[simp] lemma fundExtWtNeg_val (r : ℕ) (a : Fin r) :
    (fundExtWtNeg r).1 a = if a.1 = r - 1 then -2 else 2 := rfl

lemma fundExtWt_dominant {r d : ℕ} (hr : 2 ≤ r) (_hd : d < r) :
    soEvenDominant r (fundExtWt r d) := by
  intro i
  have h4 := soEvenInner4_simpleRoot hr (fundExtWt r d) i
  by_cases hi : i.1 + 1 < r
  · have hsum := soEvenInner4_simpleRoot_lt (fundExtWt r d) hi
    simp only [fundExtWt_val] at hsum; split_ifs at hsum <;> omega
  · have hsum := soEvenInner4_simpleRoot_last hr (fundExtWt r d) hi
    simp only [fundExtWt_val] at hsum; split_ifs at hsum <;> omega

lemma fundExtWtPos_dominant {r : ℕ} (hr : 2 ≤ r) : soEvenDominant r (fundExtWtPos r) := by
  intro i
  have h4 := soEvenInner4_simpleRoot hr (fundExtWtPos r) i
  by_cases hi : i.1 + 1 < r
  · have hsum := soEvenInner4_simpleRoot_lt (fundExtWtPos r) hi
    simp only [fundExtWtPos_val] at hsum; omega
  · have hsum := soEvenInner4_simpleRoot_last hr (fundExtWtPos r) hi
    simp only [fundExtWtPos_val] at hsum; omega

lemma fundExtWtNeg_dominant {r : ℕ} (hr : 2 ≤ r) : soEvenDominant r (fundExtWtNeg r) := by
  intro i
  have h4 := soEvenInner4_simpleRoot hr (fundExtWtNeg r) i
  by_cases hi : i.1 + 1 < r
  · have hsum := soEvenInner4_simpleRoot_lt (fundExtWtNeg r) hi
    simp only [fundExtWtNeg_val] at hsum; split_ifs at hsum <;> omega
  · have hsum := soEvenInner4_simpleRoot_last hr (fundExtWtNeg r) hi
    simp only [fundExtWtNeg_val] at hsum; split_ifs at hsum <;> omega

lemma card_fin_filter_ge (r d : ℕ) :
    (Finset.univ.filter fun a : Fin r ↦ decide (d ≤ a.1)).card = r - d := by
  have hbij : (Finset.univ.filter fun a : Fin r ↦ decide (d ≤ a.1)).card =
      ((Finset.range r).filter fun n ↦ d ≤ n).card := by
    refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.2, ha⟩
    · intro a₁ _ a₂ _ h; exact Fin.ext h
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnr, hnd⟩
      exact ⟨⟨n, Finset.mem_range.mp hnr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hnd⟩, rfl⟩
  rw [hbij]
  have hIco : (Finset.range r).filter (fun n ↦ d ≤ n) = Finset.Ico d r := by
    ext n; simp [Finset.mem_Ico, and_comm]
  rw [hIco, Nat.card_Ico]

/-- `WordIdemFamily` on `Set.Ioc 0 (1 / m)` realizing the fundamental exterior weight
`fundExtWt r d` ($0 \le d < r$), extracted directly from `pieriSplit_spin`. -/
noncomputable def fundExtFamily (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (d : ℕ) (hd : d < r) :
    WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
      [spinRep r (by omega) (decide ((r - d) % 2 = 1)), spinRep r (by omega) false]
      (fundExtWt r d) (fundExtWt_dominant (by omega) hd) := by
  let s₂ : Bool := decide ((r - d) % 2 = 1)
  have hmem : fundExtWt r d ∈ pieriSet r
      ((spinRep r (by omega) false).wt (spinRep r (by omega) false).pMax)
      (spinRep r (by omega) s₂) := by
    rw [mem_pieriSet_iff]
    refine ⟨fundExtWt_dominant (by omega) hd, ?_⟩
    have hpar : decide ((Finset.univ.filter fun a : Fin r ↦ decide (d ≤ a.1)).card % 2 = 1) =
        s₂ := by
      rw [card_fin_filter_ge r d]
    refine ⟨⟨fun a ↦ decide (d ≤ a.1), hpar⟩, ?_⟩
    apply Subtype.ext; funext a
    change (if (false && decide (a.1 = r - 1)) then (-1 : ℤ) else 1) +
        (if decide (d ≤ a.1) then (-1 : ℤ) else 1) =
      if a.1 < d then 2 else 0
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    split_ifs <;> omega
  exact ((pieriSplit_spin hr hk false s₂).choose (fundExtWt r d) hmem).congrWt
    (fundExtWt_dominant (by omega) hd) rfl

/-- `WordIdemFamily` on `Set.Ioc 0 (1 / m)` realizing `fundExtWtPos r` ($2 \omega_{r-1}$). -/
noncomputable def fundExtPosFamily (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
      [spinRep r (by omega) false, spinRep r (by omega) false]
      (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) := by
  have hmem : fundExtWtPos r ∈ pieriSet r
      ((spinRep r (by omega) false).wt (spinRep r (by omega) false).pMax)
      (spinRep r (by omega) false) := by
    rw [mem_pieriSet_iff]
    refine ⟨fundExtWtPos_dominant (by omega), ⟨fun _ ↦ false, by simp⟩, ?_⟩
    apply Subtype.ext; funext a
    change (if (false && decide (a.1 = r - 1)) then (-1 : ℤ) else 1) +
        (if false then (-1 : ℤ) else 1) = 2
    simp
  exact ((pieriSplit_spin hr hk false false).choose (fundExtWtPos r) hmem).congrWt
    (fundExtWtPos_dominant (by omega)) rfl

/-- `WordIdemFamily` on `Set.Ioc 0 (1 / m)` realizing `fundExtWtNeg r` ($2 \omega_r$). -/
noncomputable def fundExtNegFamily (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
      [spinRep r (by omega) true, spinRep r (by omega) true]
      (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) := by
  have hmem : fundExtWtNeg r ∈ pieriSet r
      ((spinRep r (by omega) true).wt (spinRep r (by omega) true).pMax)
      (spinRep r (by omega) true) := by
    rw [mem_pieriSet_iff]
    have hpar : decide ((Finset.univ.filter fun a : Fin r ↦ decide (a.1 = r - 1)).card % 2 = 1) =
        true := by
      have hflt : (Finset.univ.filter fun a : Fin r ↦ decide (a.1 = r - 1)) =
          {⟨r - 1, by omega⟩} := by
        ext a; simp [Fin.ext_iff]
      rw [hflt, Finset.card_singleton]; rfl
    refine ⟨fundExtWtNeg_dominant (by omega), ⟨fun a ↦ decide (a.1 = r - 1), hpar⟩, ?_⟩
    apply Subtype.ext; funext a
    change (if (true && decide (a.1 = r - 1)) then (-1 : ℤ) else 1) +
        (if decide (a.1 = r - 1) then (-1 : ℤ) else 1) =
      if a.1 = r - 1 then -2 else 2
    simp only [Bool.true_and, decide_eq_true_eq]
    split_ifs <;> omega
  exact ((pieriSplit_spin hr hk true true).choose (fundExtWtNeg r) hmem).congrWt
    (fundExtWtNeg_dominant (by omega)) rfl

private lemma weylSum_from_cosDet_sinDet {r : ℕ} (y : Fin r → ℤ) (θ : Fin r → ℝ) :
    (2 : ℂ) ^ r *
        ((Matrix.det (Matrix.of fun a b : Fin r ↦
            Real.cos (((y a : ℝ) / 2) * θ b)) : ℝ) : ℂ) +
      (-2 * Complex.I) ^ r *
        ((Matrix.det (Matrix.of fun a b : Fin r ↦
            Real.sin (-(((y a : ℝ) / 2) * θ b))) : ℝ) : ℂ) =
      2 * ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
        Complex.exp (∑ b : Fin r,
          (soEvenWeylAct g y b : ℂ) * (Complex.I * (θ b : ℂ) / 2)) := by
  let α : Fin r → Fin r → ℝ := fun a b ↦ -(((y a : ℝ) / 2) * θ b)
  have hcos : (Matrix.of fun a b : Fin r ↦ Real.cos (α a b)) =
      Matrix.of fun a b : Fin r ↦ Real.cos (((y a : ℝ) / 2) * θ b) := by
    ext a b; simp [α, Real.cos_neg]
  have h := two_pow_cosDet_add_sinDet_eq_weylSum α
  rw [hcos] at h
  rw [h]
  congr 1
  refine Fintype.sum_equiv
    { toFun := soEvenWeylInv
      invFun := soEvenWeylInv
      left_inv := fun g ↦ by
        ext a
        · simp
        · simp
      right_inv := fun g ↦ by
        ext a
        · simp
        · simp } _ _ fun g ↦ ?_
  dsimp only [Equiv.coe_fn_mk]
  have hsign : Equiv.Perm.sign (soEvenWeylInv g).1 = Equiv.Perm.sign g.1 := by
    change Equiv.Perm.sign g.1⁻¹ = Equiv.Perm.sign g.1
    exact Equiv.Perm.sign_inv g.1
  rw [hsign]
  congr 2
  have hsum : -Complex.I * ∑ a : Fin r, (boolSign (g.2.1 a) : ℂ) * (α a (g.1 a) : ℂ) =
      ∑ a : Fin r, (boolSign (g.2.1 a) : ℂ) * (y a : ℂ) * (Complex.I * (θ (g.1 a) : ℂ) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [α, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_ofNat]
    ring
  rw [hsum]
  refine Fintype.sum_equiv g.1 _ _ fun a ↦ ?_
  have hact : (soEvenWeylAct (soEvenWeylInv g) y (g.1 a) : ℂ) =
      (boolSign (g.2.1 a) : ℂ) * (y a : ℂ) := by
    rw [soEvenWeylAct_apply]
    change ((boolSign (g.2.1 (g.1⁻¹ (g.1 a))) * y (g.1⁻¹ (g.1 a)) : ℤ) : ℂ) = _
    simp [Int.cast_mul]
  rw [hact]

private lemma cosDet_fundExt_eq {r : ℕ} (hr : 4 ≤ r) (d : ℕ) (hd : d < r)
    (S : Finset (SoEvenWt r))
    (hS : ∀ μ, classicalChar r hr (fundExtWt r d) (fundExtWt_dominant (by omega) hd) μ ≠ 0 →
      μ ∈ S)
    (θ : Fin r → ℝ) :
    ((Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.cos ((((fundExtWt r d + soEvenTwoRho r).1 a : ℝ) / 2) * θ b)) : ℝ) : ℂ) =
      (∑ μ ∈ S,
        (classicalChar r hr (fundExtWt r d) (fundExtWt_dominant (by omega) hd) μ : ℂ) *
          Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) *
      ((Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * θ b)) : ℝ) : ℂ) := by
  have hsin0 : ∀ w : SoEvenWt r, w.1 ⟨r - 1, by omega⟩ = 0 →
      Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (-((((w + soEvenTwoRho r).1 a : ℝ) / 2) * θ b))) = 0 := fun w hw ↦ by
    refine Matrix.det_eq_zero_of_row_eq_zero ⟨r - 1, by omega⟩ fun b ↦ ?_
    simp only [Matrix.of_apply, AddSubgroup.coe_add, Pi.add_apply, hw, soEvenTwoRho_val]
    have h0 : (2 * ((r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ))) = 0 := by omega
    rw [zero_add, h0]; simp
  have h2ρ : ∀ a : Fin r, (((soEvenTwoRho r).1 a : ℝ) / 2) = ((r - 1 - a.1 : ℕ) : ℝ) := fun a ↦ by
    rw [soEvenTwoRho_val]
    have hsub : (r : ℤ) - 1 - (a.1 : ℤ) = ((r - 1 - a.1 : ℕ) : ℤ) := by have := a.2; omega
    rw [hsub]; push_cast; ring
  have hW_d := weylSum_from_cosDet_sinDet (fundExtWt r d + soEvenTwoRho r).1 θ
  have hW_0 := weylSum_from_cosDet_sinDet (soEvenTwoRho r).1 θ
  have hlast_d : (fundExtWt r d).1 ⟨r - 1, by omega⟩ = 0 := by
    simp only [fundExtWt_val]; split_ifs <;> omega
  rw [hsin0 (fundExtWt r d) hlast_d, Complex.ofReal_zero, mul_zero, add_zero] at hW_d
  have hsin0_0 : Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.sin (-((((soEvenTwoRho r).1 a : ℝ) / 2) * θ b))) = 0 := by
    have h := hsin0 0 rfl
    simpa only [zero_add] using h
  rw [hsin0_0, Complex.ofReal_zero, mul_zero, add_zero] at hW_0
  have hcos0 : (Matrix.of fun a b : Fin r ↦
        Real.cos ((((soEvenTwoRho r).1 a : ℝ) / 2) * θ b)) =
      Matrix.of fun a b : Fin r ↦ Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * θ b) := by
    ext a b; simp only [Matrix.of_apply, h2ρ]
  rw [hcos0] at hW_0
  have hwcf := classical_weyl_char_eval hr (fundExtWt r d) (fundExtWt_dominant (by omega) hd) S hS
    (fun b ↦ Complex.I * (θ b : ℂ) / 2)
  have h2r : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
  apply mul_left_cancel₀ h2r
  calc (2 : ℂ) ^ r * _
      = 2 * ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
          Complex.exp (∑ b : Fin r,
            (soEvenWeylAct g (fundExtWt r d + soEvenTwoRho r).1 b : ℂ) *
              (Complex.I * (θ b : ℂ) / 2)) := hW_d
    _ = (∑ μ ∈ S, (classicalChar r hr (fundExtWt r d) (fundExtWt_dominant (by omega) hd) μ : ℂ) *
          Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) *
        (2 * ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
          Complex.exp (∑ b : Fin r,
            (soEvenWeylAct g (soEvenTwoRho r).1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) := by
        rw [← hwcf]; ring
    _ = (∑ μ ∈ S, (classicalChar r hr (fundExtWt r d) (fundExtWt_dominant (by omega) hd) μ : ℂ) *
          Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) *
        ((2 : ℂ) ^ r * ((Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * θ b)) : ℝ) : ℂ)) := by rw [← hW_0]
    _ = (2 : ℂ) ^ r * _ := by ring

private lemma two_mul_cosDet_fundExtPos_eq {r : ℕ} (hr : 4 ≤ r)
    (SP SN : Finset (SoEvenWt r))
    (hSP : ∀ μ, classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ ≠ 0 →
      μ ∈ SP)
    (hSN : ∀ μ, classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ ≠ 0 →
      μ ∈ SN)
    (θ : Fin r → ℝ) :
    2 * ((Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.cos ((((fundExtWtPos r + soEvenTwoRho r).1 a : ℝ) / 2) * θ b)) : ℝ) : ℂ) =
      ((∑ μ ∈ SP,
          (classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ : ℂ) *
            Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) +
        (∑ μ ∈ SN,
          (classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ : ℂ) *
            Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2)))) *
      ((Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * θ b)) : ℝ) : ℂ) := by
  have h2ρ : ∀ a : Fin r, (((soEvenTwoRho r).1 a : ℝ) / 2) = ((r - 1 - a.1 : ℕ) : ℝ) := fun a ↦ by
    rw [soEvenTwoRho_val]
    have hsub : (r : ℤ) - 1 - (a.1 : ℤ) = ((r - 1 - a.1 : ℕ) : ℤ) := by have := a.2; omega
    rw [hsub]; push_cast; ring
  have hcos_eq : (Matrix.of fun a b : Fin r ↦
        Real.cos ((((fundExtWtNeg r + soEvenTwoRho r).1 a : ℝ) / 2) * θ b)) =
      Matrix.of fun a b : Fin r ↦
        Real.cos ((((fundExtWtPos r + soEvenTwoRho r).1 a : ℝ) / 2) * θ b) := by
    ext a b
    simp only [Matrix.of_apply, AddSubgroup.coe_add, Pi.add_apply, fundExtWtNeg_val,
      fundExtWtPos_val, soEvenTwoRho_val]
    by_cases ha : a.1 = r - 1
    · have h0 : (2 * ((r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ))) = 0 := by omega
      simp only [ha, ↓reduceIte, h0, add_zero]
      have hneg : ((-2 : ℤ) : ℝ) / 2 * θ b = -(((2 : ℤ) : ℝ) / 2 * θ b) := by norm_num
      rw [hneg, Real.cos_neg]
    · simp only [ha, ↓reduceIte]
  have hsin_neg : Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (-((((fundExtWtNeg r + soEvenTwoRho r).1 a : ℝ) / 2) * θ b))) =
      -Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (-((((fundExtWtPos r + soEvenTwoRho r).1 a : ℝ) / 2) * θ b))) := by
    let MP : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦
      Real.sin (-((((fundExtWtPos r + soEvenTwoRho r).1 a : ℝ) / 2) * θ b))
    let MN : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦
      Real.sin (-((((fundExtWtNeg r + soEvenTwoRho r).1 a : ℝ) / 2) * θ b))
    have hupd : MN = MP.updateRow ⟨r - 1, by omega⟩ ((-1 : ℝ) • MP ⟨r - 1, by omega⟩) := by
      ext a b
      by_cases ha : a = ⟨r - 1, by omega⟩
      · subst ha
        simp only [MN, MP, Matrix.updateRow_self, neg_one_smul, Pi.neg_apply,
          Matrix.of_apply, AddSubgroup.coe_add, Pi.add_apply, fundExtWtNeg_val, fundExtWtPos_val,
          soEvenTwoRho_val, ↓reduceIte]
        have h0 : (2 * ((r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ))) = 0 := by omega
        rw [h0, add_zero, add_zero]
        have harg : -(((-2 : ℤ) : ℝ) / 2 * θ b) = -(-(((2 : ℤ) : ℝ) / 2 * θ b)) := by norm_num
        rw [harg, Real.sin_neg]
      · have hne : a.1 ≠ r - 1 := fun h ↦ ha (Fin.ext h)
        simp only [MN, MP, Matrix.updateRow_ne ha, Matrix.of_apply, AddSubgroup.coe_add,
          Pi.add_apply, fundExtWtNeg_val, fundExtWtPos_val, hne, ↓reduceIte]
    change MN.det = -MP.det
    rw [hupd, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]
  have hWP := weylSum_from_cosDet_sinDet (fundExtWtPos r + soEvenTwoRho r).1 θ
  have hWN := weylSum_from_cosDet_sinDet (fundExtWtNeg r + soEvenTwoRho r).1 θ
  rw [hcos_eq, hsin_neg, Complex.ofReal_neg] at hWN
  have hW_add : (2 : ℂ) ^ r * (2 * ((Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.cos ((((fundExtWtPos r + soEvenTwoRho r).1 a : ℝ) / 2) * θ b)) : ℝ) : ℂ)) =
      2 * (∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
          Complex.exp (∑ b : Fin r,
            (soEvenWeylAct g (fundExtWtPos r + soEvenTwoRho r).1 b : ℂ) *
              (Complex.I * (θ b : ℂ) / 2))) +
      2 * (∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
          Complex.exp (∑ b : Fin r,
            (soEvenWeylAct g (fundExtWtNeg r + soEvenTwoRho r).1 b : ℂ) *
              (Complex.I * (θ b : ℂ) / 2))) := by
    linear_combination hWP + hWN
  have hW_0 := weylSum_from_cosDet_sinDet (soEvenTwoRho r).1 θ
  have hsin0_0 : Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.sin (-((((soEvenTwoRho r).1 a : ℝ) / 2) * θ b))) = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero ⟨r - 1, by omega⟩ fun b ↦ ?_
    simp only [Matrix.of_apply, soEvenTwoRho_val]
    have h0 : (2 * ((r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ))) = 0 := by omega
    rw [h0]; simp
  rw [hsin0_0, Complex.ofReal_zero, mul_zero, add_zero] at hW_0
  have hcos0 : (Matrix.of fun a b : Fin r ↦
        Real.cos ((((soEvenTwoRho r).1 a : ℝ) / 2) * θ b)) =
      Matrix.of fun a b : Fin r ↦ Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * θ b) := by
    ext a b; simp only [Matrix.of_apply, h2ρ]
  rw [hcos0] at hW_0
  have hwcfP := classical_weyl_char_eval hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega))
    SP hSP (fun b ↦ Complex.I * (θ b : ℂ) / 2)
  have hwcfN := classical_weyl_char_eval hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega))
    SN hSN (fun b ↦ Complex.I * (θ b : ℂ) / 2)
  have h2r : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
  apply mul_left_cancel₀ h2r
  rw [hW_add, ← hwcfP, ← hwcfN]
  let cP : ℂ := ∑ μ ∈ SP,
    (classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ : ℂ) *
      Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))
  let cN : ℂ := ∑ μ ∈ SN,
    (classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ : ℂ) *
      Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))
  let W0 : ℂ := ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
    Complex.exp (∑ b : Fin r,
      (soEvenWeylAct g (soEvenTwoRho r).1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))
  change 2 * (cP * W0) + 2 * (cN * W0) = (2 : ℂ) ^ r * ((cP + cN) * _)
  have hstep : 2 * (cP * W0) + 2 * (cN * W0) = (cP + cN) * (2 * W0) := by ring
  rw [hstep, ← hW_0]
  ring

private lemma prod_Ioi_snoc_cos {r : ℕ} (θ : Fin r → ℝ) (φ : ℝ) :
    (∏ a : Fin (r + 1), ∏ b ∈ Finset.Ioi a,
        (Real.cos (Fin.snoc (α := fun _ ↦ ℝ) θ φ b) -
          Real.cos (Fin.snoc (α := fun _ ↦ ℝ) θ φ a))) =
      (∏ a : Fin r, (Real.cos φ - Real.cos (θ a))) *
        (∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.cos (θ b) - Real.cos (θ a))) := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (Finset.Ioi (Fin.last r) : Finset (Fin (r + 1))) = ∅ := by
    ext b; simp [Finset.mem_Ioi, not_lt.mpr (Fin.le_last b)]
  rw [hlast, Finset.prod_empty, mul_one]
  have hinner : ∀ a : Fin r,
      (∏ b ∈ Finset.Ioi a.castSucc,
          (Real.cos (Fin.snoc (α := fun _ ↦ ℝ) θ φ b) -
            Real.cos (Fin.snoc (α := fun _ ↦ ℝ) θ φ a.castSucc))) =
        (Real.cos φ - Real.cos (θ a)) *
          ∏ b ∈ Finset.Ioi a, (Real.cos (θ b) - Real.cos (θ a)) := by
    intro a
    have hsplit : Finset.Ioi a.castSucc =
        insert (Fin.last r) ((Finset.Ioi a).map Fin.castSuccEmb) := by
      ext b
      simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · simp [Fin.castSucc_lt_last]
      · simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, false_or]
        exact ⟨fun h ↦ ⟨b', h, rfl⟩, fun ⟨c, hc, hce⟩ ↦ Fin.castSucc_injective _ hce ▸ hc⟩
    have hnot : Fin.last r ∉ (Finset.Ioi a).map Fin.castSuccEmb := by
      simp
    rw [hsplit, Finset.prod_insert hnot, Finset.prod_map, Fin.snoc_last, Fin.snoc_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    simp [Fin.snoc_castSucc]
  simp_rw [hinner, Finset.prod_mul_distrib]

private lemma fundExt_cos_poly_of_ne_zero {r : ℕ} (hr : 4 ≤ r)
    (SD : Fin r → Finset (SoEvenWt r))
    (hSD : ∀ (d : Fin r) (μ : SoEvenWt r),
      classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) μ ≠ 0 → μ ∈ SD d)
    (SP SN : Finset (SoEvenWt r))
    (hSP : ∀ μ, classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ ≠ 0 →
      μ ∈ SP)
    (hSN : ∀ μ, classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ ≠ 0 →
      μ ∈ SN)
    (θ : Fin r → ℝ) (φ : ℝ)
    (hM0 : Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * θ b)) ≠ 0) :
    ∏ a : Fin r, ((2 * Real.cos φ - 2 * Real.cos (θ a) : ℝ) : ℂ) =
      (-1 : ℂ) ^ r *
        ((∑ μ ∈ SP,
            (classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) +
          (∑ μ ∈ SN,
            (classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2)))) +
      ∑ d : Fin r, (-1 : ℂ) ^ d.1 * ((2 * Real.cos (((r - d.1 : ℕ) : ℝ) * φ) : ℝ) : ℂ) *
        (∑ μ ∈ SD d,
          (classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) μ : ℂ) *
            Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) := by
  let x : Fin (r + 1) → ℝ := Fin.snoc θ φ
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun a b ↦ Real.cos (((r - a.1 : ℕ) : ℝ) * x b)
  let M0 : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun a b ↦ Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * θ b)
  have hdet_v : M.det = (-1 : ℝ) ^ r * (2 : ℝ) ^ (r - 1) *
      (∏ a : Fin r, (Real.cos φ - Real.cos (θ a))) * M0.det := by
    have hv1 := det_cos_mul_eq_vandermonde x
    have hv0 := det_cos_mul_eq_vandermonde θ
    have hMeq : M = Matrix.of fun a b : Fin (r + 1) ↦
        Real.cos (((r + 1 - 1 - a.1 : ℕ) : ℝ) * x b) := by
      ext a b; simp [M]
    rw [hMeq, hv1, prod_Ioi_snoc_cos θ φ]
    change _ = (-1 : ℝ) ^ r * (2 : ℝ) ^ (r - 1) * _ * M0.det
    rw [show M0.det = (-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ ((r - 1) * (r - 2) / 2) *
      ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.cos (θ b) - Real.cos (θ a)) from hv0]
    have h1 : (r + 1) * (r + 1 - 1) / 2 = r + r * (r - 1) / 2 := by
      have hnum : (r + 1) * (r + 1 - 1) = 2 * r + r * (r - 1) := by
        zify [show 1 ≤ r by omega, show 1 ≤ r + 1 by omega]; ring
      omega
    have h2 : (r + 1 - 1) * (r + 1 - 2) / 2 = (r - 1) + (r - 1) * (r - 2) / 2 := by
      have hnum : (r + 1 - 1) * (r + 1 - 2) = 2 * (r - 1) + (r - 1) * (r - 2) := by
        zify [show 1 ≤ r by omega, show 2 ≤ r by omega, show 1 ≤ r + 1 by omega,
          show 2 ≤ r + 1 by omega]; ring
      omega
    rw [h1, h2, pow_add, pow_add]
    ring
  have hdet_lap : M.det =
      ∑ a : Fin (r + 1), (-1 : ℝ) ^ (a.1 + r) *
        Real.cos (((r - a.1 : ℕ) : ℝ) * φ) *
        (M.submatrix a.succAbove (Fin.last r).succAbove).det := by
    have hcol := Matrix.det_succ_column M (Fin.last r)
    rw [hcol]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Fin.val_last, M, Matrix.of_apply, x, Fin.snoc_last]
  have hsub_d : ∀ d : Fin r,
      M.submatrix d.castSucc.succAbove (Fin.last r).succAbove =
        Matrix.of fun i b : Fin r ↦
          Real.cos ((((fundExtWt r d.1 + soEvenTwoRho r).1 i : ℝ) / 2) * θ b) := by
    intro d; ext i b
    simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.succAbove_last, x, Fin.snoc_castSucc,
      AddSubgroup.coe_add, Pi.add_apply, fundExtWt_val, soEvenTwoRho_val]
    congr 2
    by_cases hi : i < d
    · have hlt : i.1 < d.1 := hi
      have hlt' : i.castSucc < d.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hi
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
      simp only [Fin.val_castSucc, hlt, ↓reduceIte]
      have h1 : (2 + 2 * ((r : ℤ) - 1 - (i.1 : ℤ))) = 2 * ((r - i.1 : ℕ) : ℤ) := by
        have := i.2; omega
      rw [h1]; push_cast; ring
    · have hge : ¬ i.1 < d.1 := hi
      have hle' : d.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp hi)
      rw [Fin.succAbove_of_le_castSucc _ _ hle']
      simp only [Fin.val_succ, hge, ↓reduceIte, zero_add]
      have h1 : (2 * ((r : ℤ) - 1 - (i.1 : ℤ))) = 2 * ((r - (i.1 + 1) : ℕ) : ℤ) := by
        have := i.2; omega
      rw [h1]; push_cast; ring
  have hsub_last : M.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
      Matrix.of fun i b : Fin r ↦
        Real.cos ((((fundExtWtPos r + soEvenTwoRho r).1 i : ℝ) / 2) * θ b) := by
    ext i b
    simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.succAbove_last, x, Fin.snoc_castSucc,
      Fin.val_castSucc, AddSubgroup.coe_add, Pi.add_apply, fundExtWtPos_val, soEvenTwoRho_val]
    congr 2
    have h1 : (2 + 2 * ((r : ℤ) - 1 - (i.1 : ℤ))) = 2 * ((r - i.1 : ℕ) : ℤ) := by
      have := i.2; omega
    rw [h1]; push_cast; ring
  have hlhs_eq : (2 : ℂ) * (M.det : ℂ) =
      (-1 : ℂ) ^ r * (∏ a : Fin r, ((2 * Real.cos φ - 2 * Real.cos (θ a) : ℝ) : ℂ)) *
        (M0.det : ℂ) := by
    rw [hdet_v]
    have hprod : (∏ a : Fin r, ((2 * Real.cos φ - 2 * Real.cos (θ a) : ℝ) : ℂ)) =
        (2 : ℂ) ^ r * ∏ a : Fin r, ((Real.cos φ - Real.cos (θ a) : ℝ) : ℂ) := by
      have hpow : (2 : ℂ) ^ r = ∏ _ : Fin r, (2 : ℂ) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [hprod]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_prod]
    have h2pow : (2 : ℂ) * (2 : ℂ) ^ (r - 1) = (2 : ℂ) ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    calc (2 : ℂ) * ((-1 : ℂ) ^ r * (2 : ℂ) ^ (r - 1) *
            (∏ a : Fin r, ((Real.cos φ - Real.cos (θ a) : ℝ) : ℂ)) * (M0.det : ℂ))
        = (-1 : ℂ) ^ r * ((2 : ℂ) * (2 : ℂ) ^ (r - 1)) *
            (∏ a : Fin r, ((Real.cos φ - Real.cos (θ a) : ℝ) : ℂ)) * (M0.det : ℂ) := by ring
      _ = (-1 : ℂ) ^ r * (2 : ℂ) ^ r *
            (∏ a : Fin r, ((Real.cos φ - Real.cos (θ a) : ℝ) : ℂ)) * (M0.det : ℂ) := by
          rw [h2pow]
      _ = (-1 : ℂ) ^ r *
            ((2 : ℂ) ^ r * ∏ a : Fin r, ((Real.cos φ - Real.cos (θ a) : ℝ) : ℂ)) *
            (M0.det : ℂ) := by ring
  have hrhs_eq : (2 : ℂ) * (M.det : ℂ) =
      ((∑ d : Fin r, (-1 : ℂ) ^ (d.1 + r) * ((2 * Real.cos (((r - d.1 : ℕ) : ℝ) * φ) : ℝ) : ℂ) *
          (∑ μ ∈ SD d,
            (classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2)))) +
        ((∑ μ ∈ SP,
            (classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) +
          (∑ μ ∈ SN,
            (classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))))) *
      (M0.det : ℂ) := by
    rw [hdet_lap, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_mul, Real.cos_zero,
      mul_one, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, mul_add]
    rw [Finset.mul_sum, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hsub_d d, cosDet_fundExt_eq hr d.1 d.2 (SD d) (hSD d) θ]
      change (2 : ℂ) * ((-1 : ℂ) ^ (d.1 + r) * (Real.cos (((r - d.1 : ℕ) : ℝ) * φ) : ℂ) *
        (_ * (M0.det : ℂ))) =
        (-1 : ℂ) ^ (d.1 + r) * ((2 : ℂ) * (Real.cos (((r - d.1 : ℕ) : ℝ) * φ) : ℂ)) * _ *
          (M0.det : ℂ)
      ring
    · rw [hsub_last]
      have hsign : (-1 : ℂ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul, two_mul_cosDet_fundExtPos_eq hr SP SN hSP hSN θ]
  have hM0_c : (M0.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0
  have hcancel : (-1 : ℂ) ^ r * ∏ a : Fin r, ((2 * Real.cos φ - 2 * Real.cos (θ a) : ℝ) : ℂ) =
      (∑ d : Fin r, (-1 : ℂ) ^ (d.1 + r) * ((2 * Real.cos (((r - d.1 : ℕ) : ℝ) * φ) : ℝ) : ℂ) *
          (∑ μ ∈ SD d,
            (classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2)))) +
        ((∑ μ ∈ SP,
            (classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) +
          (∑ μ ∈ SN,
            (classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2)))) :=
    mul_right_cancel₀ hM0_c (hlhs_eq.symm.trans hrhs_eq)
  have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hmul := congrArg ((-1 : ℂ) ^ r * ·) hcancel
  rw [← mul_assoc, hsq, one_mul, mul_add, Finset.mul_sum] at hmul
  rw [hmul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [pow_add]
  let c : ℂ := ((2 * Real.cos (((r - d.1 : ℕ) : ℝ) * φ) : ℝ) : ℂ)
  let s : ℂ := ∑ μ ∈ SD d,
    (classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) μ : ℂ) *
      Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))
  change (-1 : ℂ) ^ r * ((-1 : ℂ) ^ d.1 * (-1 : ℂ) ^ r * c * s) = (-1 : ℂ) ^ d.1 * c * s
  calc (-1 : ℂ) ^ r * ((-1 : ℂ) ^ d.1 * (-1 : ℂ) ^ r * c * s)
      = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * ((-1 : ℂ) ^ d.1 * c * s) := by ring
    _ = (-1 : ℂ) ^ d.1 * c * s := by rw [hsq, one_mul]

private lemma exists_small_cos_ne (u v c : ℝ) (hc : c ≠ 0) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, Real.cos (u + ε * c) ≠ Real.cos v := by
  have hex_shift : ∀ w d : ℝ, d ≠ 0 →
      ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ n : ℤ, w + ε * d ≠ 2 * Real.pi * (n : ℝ) := by
    intro w d hd
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let q : ℝ := w / (2 * Real.pi)
    let k : ℤ := ⌊q⌋
    have hkl : (k : ℝ) ≤ q := Int.floor_le q
    have hku : q < (k : ℝ) + 1 := Int.lt_floor_add_one q
    by_cases hq : q = (k : ℝ)
    · refine ⟨Real.pi / |d|, div_pos Real.pi_pos (abs_pos.mpr hd), fun ε hε n hEq ↦ ?_⟩
      have hw : w = 2 * Real.pi * (k : ℝ) := by
        have := congrArg (· * (2 * Real.pi)) hq
        rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
      have hdiff : ε * d = 2 * Real.pi * ((n - k : ℤ) : ℝ) := by
        push_cast; linarith
      have habs : |ε * d| < Real.pi := by
        rw [abs_mul, abs_of_pos hε.1]
        have := mul_lt_mul_of_pos_right hε.2 (abs_pos.mpr hd)
        rwa [div_mul_cancel₀ _ (abs_pos.mpr hd).ne'] at this
      rw [hdiff, abs_mul, abs_of_pos h2pi] at habs
      have hnk0 : n - k = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((n - k : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |n - k| := Int.one_le_abs hne
          exact_mod_cast this
        nlinarith [Real.pi_pos]
      have h0 : ε * d = 0 := by rw [hdiff, hnk0]; simp
      exact absurd h0 (mul_ne_zero hε.1.ne' hd)
    · have hlt_lo : (k : ℝ) < q := lt_of_le_of_ne hkl (Ne.symm hq)
      let g : ℝ := min (q - (k : ℝ)) ((k : ℝ) + 1 - q)
      have hg : 0 < g := lt_min (by linarith) (by linarith)
      refine ⟨g * (2 * Real.pi) / |d|, div_pos (mul_pos hg h2pi) (abs_pos.mpr hd),
        fun ε hε n hEq ↦ ?_⟩
      have hdiv : q + ε * d / (2 * Real.pi) = (n : ℝ) := by
        dsimp only [q]
        field_simp [h2pi.ne'] at hEq ⊢
        linarith
      have hstep : |ε * d / (2 * Real.pi)| < g := by
        rw [abs_div, abs_of_pos h2pi, abs_mul, abs_of_pos hε.1, div_lt_iff₀ h2pi]
        have := mul_lt_mul_of_pos_right hε.2 (abs_pos.mpr hd)
        rwa [div_mul_cancel₀ _ (abs_pos.mpr hd).ne'] at this
      have hlo : (k : ℝ) < (n : ℝ) := by
        have := (abs_lt.mp hstep).1
        have := min_le_left (q - (k : ℝ)) ((k : ℝ) + 1 - q)
        linarith
      have hhi : (n : ℝ) < (k : ℝ) + 1 := by
        have := (abs_lt.mp hstep).2
        have := min_le_right (q - (k : ℝ)) ((k : ℝ) + 1 - q)
        linarith
      have hkn1 : k < n := by exact_mod_cast hlo
      have hkn2 : n < k + 1 := by exact_mod_cast hhi
      omega
  obtain ⟨δ₁, hδ₁, h1⟩ := hex_shift (u - v) c hc
  obtain ⟨δ₂, hδ₂, h2⟩ := hex_shift (u + v) c hc
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hcos ↦ ?_⟩
  rcases Real.cos_eq_cos_iff.mp hcos with ⟨n, hpos | hneg⟩
  · exact h1 ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ (-n) (by push_cast; linarith)
  · exact h2 ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩ n (by linarith)

/-- **Exact Chebyshev--Vandermonde Exterior Character Identity** on ALL of $\mathbb{R}^r$
(including affine-wall angles where the Weyl denominator vanishes!). -/
theorem fundExt_cos_poly_eq {r : ℕ} (hr : 4 ≤ r)
    (SD : Fin r → Finset (SoEvenWt r))
    (hSD : ∀ (d : Fin r) (μ : SoEvenWt r),
      classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) μ ≠ 0 → μ ∈ SD d)
    (SP SN : Finset (SoEvenWt r))
    (hSP : ∀ μ, classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ ≠ 0 →
      μ ∈ SP)
    (hSN : ∀ μ, classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ ≠ 0 →
      μ ∈ SN)
    (θ : Fin r → ℝ) (φ : ℝ) :
    ∏ a : Fin r, ((2 * Real.cos φ - 2 * Real.cos (θ a) : ℝ) : ℂ) =
      (-1 : ℂ) ^ r *
        ((∑ μ ∈ SP,
            (classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) +
          (∑ μ ∈ SN,
            (classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ : ℂ) *
              Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2)))) +
      ∑ d : Fin r, (-1 : ℂ) ^ d.1 * ((2 * Real.cos (((r - d.1 : ℕ) : ℝ) * φ) : ℝ) : ℂ) *
        (∑ μ ∈ SD d,
          (classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) μ : ℂ) *
            Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (θ b : ℂ) / 2))) := by
  let γ : ℝ → Fin r → ℝ := fun ε a ↦ θ a + ε * ((a.1 : ℝ) + 1)
  have hpair : ∀ a b : Fin r, a < b →
      ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, Real.cos (γ ε b) ≠ Real.cos (γ ε a) := by
    intro a b hab
    have hdiff_ne : ((b.1 : ℝ) + 1) - ((a.1 : ℝ) + 1) ≠ 0 := by
      have : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hab
      linarith
    have hsum_ne : ((b.1 : ℝ) + 1) + ((a.1 : ℝ) + 1) ≠ 0 := by positivity
    obtain ⟨δ₁, hδ₁, h1⟩ := exists_small_cos_ne (θ b - θ a) 0
      (((b.1 : ℝ) + 1) - ((a.1 : ℝ) + 1)) hdiff_ne
    obtain ⟨δ₂, hδ₂, h2⟩ := exists_small_cos_ne (θ b + θ a) 0
      (((b.1 : ℝ) + 1) + ((a.1 : ℝ) + 1)) hsum_ne
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hcos ↦ ?_⟩
    rcases Real.cos_eq_cos_iff.mp hcos with ⟨n, hpos | hneg⟩
    · apply h1 ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      rw [Real.cos_zero]
      have harg : θ b - θ a + ε * (((b.1 : ℝ) + 1) - ((a.1 : ℝ) + 1)) =
          ((-n : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [γ] at hpos; push_cast; linarith
      rw [harg, Real.cos_int_mul_two_pi]
    · apply h2 ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
      rw [Real.cos_zero]
      have harg : θ b + θ a + ε * (((b.1 : ℝ) + 1) + ((a.1 : ℝ) + 1)) =
          (n : ℝ) * (2 * Real.pi) := by dsimp [γ] at hneg; linarith
      rw [harg, Real.cos_int_mul_two_pi]
  let pairs : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hex_all : ∀ s : Finset (Fin r × Fin r), (∀ p ∈ s, p.1 < p.2) →
      ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ p ∈ s, Real.cos (γ ε p.2) ≠ Real.cos (γ ε p.1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, fun _ _ _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    | insert q s hq ih =>
      intro hs
      obtain ⟨δ₁, hδ₁, h1⟩ := hpair q.1 q.2 (hs q (Finset.mem_insert_self _ _))
      obtain ⟨δ₂, hδ₂, h2⟩ := ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact h1 ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      · exact h2 ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩ p hps
  obtain ⟨δ, hδ, hne_cos⟩ := hex_all pairs (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  let L : ℝ → ℂ := fun ε ↦ ∏ a : Fin r, ((2 * Real.cos φ - 2 * Real.cos (γ ε a) : ℝ) : ℂ)
  let R : ℝ → ℂ := fun ε ↦
    (-1 : ℂ) ^ r *
      ((∑ μ ∈ SP,
          (classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) μ : ℂ) *
            Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (γ ε b : ℂ) / 2))) +
        (∑ μ ∈ SN,
          (classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) μ : ℂ) *
            Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (γ ε b : ℂ) / 2)))) +
    ∑ d : Fin r, (-1 : ℂ) ^ d.1 * ((2 * Real.cos (((r - d.1 : ℕ) : ℝ) * φ) : ℝ) : ℂ) *
      (∑ μ ∈ SD d,
        (classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) μ : ℂ) *
          Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (γ ε b : ℂ) / 2)))
  have hcont_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun ε : ℝ ↦ ∏ i ∈ s, f i ε) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hcont_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun ε : ℝ ↦ ∑ i ∈ s, f i ε) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hγ_cont : ∀ a : Fin r, Continuous (fun ε : ℝ ↦ γ ε a) := fun a ↦ by
    dsimp only [γ]; fun_prop
  have hL_cont : Continuous L := by
    dsimp only [L]
    refine hcont_prod (Finset.univ : Finset (Fin r)) _ fun a _ ↦ ?_
    exact Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp (hγ_cont a))))
  have hR_cont : Continuous R := by
    dsimp only [R]
    have hsum_cont : ∀ (S : Finset (SoEvenWt r)) (f : SoEvenWt r → ℂ),
        Continuous (fun ε : ℝ ↦ ∑ μ ∈ S, f μ *
          Complex.exp (∑ b : Fin r, (μ.1 b : ℂ) * (Complex.I * (γ ε b : ℂ) / 2))) := by
      intro S f
      refine hcont_sum S _ fun μ _ ↦ continuous_const.mul ?_
      refine Complex.continuous_exp.comp (hcont_sum (Finset.univ : Finset (Fin r)) _ fun b _ ↦ ?_)
      exact continuous_const.mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp (hγ_cont b))).div_const 2)
    exact (continuous_const.mul ((hsum_cont _ _).add (hsum_cont _ _))).add
      (hcont_sum (Finset.univ : Finset (Fin r)) _ fun d _ ↦ continuous_const.mul (hsum_cont _ _))
  have hLR_Ioo : ∀ ε ∈ Set.Ioo 0 δ, L ε = R ε := by
    intro ε hε
    refine fundExt_cos_poly_of_ne_zero hr SD hSD SP SN hSP hSN (γ ε) φ ?_
    rw [det_cos_mul_eq_vandermonde]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ two_ne_zero)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro a _
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    have hab : a < b := Finset.mem_Ioi.mp hb
    exact sub_ne_zero.mpr (hne_cos ε hε (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩))
  let seq : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo 0 δ := fun n ↦ by
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨div_pos hδ hden, ?_⟩
    rw [div_lt_iff₀ hden]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hL0 := (hL_cont.tendsto 0).comp hseq_tend
  have hR0 := (hR_cont.tendsto 0).comp hseq_tend
  have hL0' : Filter.Tendsto (fun n ↦ R (seq n)) Filter.atTop (nhds (L 0)) :=
    hL0.congr fun n ↦ hLR_Ioo (seq n) (hseq_mem n)
  have h0eq : L 0 = R 0 := tendsto_nhds_unique hL0' hR0
  have hγ0 : γ 0 = θ := by funext a; simp [γ]
  simpa only [L, R, hγ0] using h0eq


end CategoryTheory
