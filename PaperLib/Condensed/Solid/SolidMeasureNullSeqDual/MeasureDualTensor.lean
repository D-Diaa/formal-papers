module

public import PaperLib.Condensed.Solid.SolidMeasureNullSeqDual.NullSequenceShift

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Condensed.Light.Explicit
import Mathlib.Topology.Category.LightProfinite.Basic

/-!
# Specker's Theorem and Internal Hom Duality for Countable Products of `ℤ_disc`

This module formalizes Specker's theorem and internal hom duality in `LightCondAb` on the
canonical `Condensed.NuclearLiquidSolid` carriers (`lightDiscreteInt`, `lightPiDiscreteInt`)
under standard Lean axioms:

* **Specker's theorem**: `Condensed.SixFuncSolidMeasures.speckerHomEquivDirectSum` identifying
  `Hom_ℤ(∏_{i : I} ℤ, ℤ) ≃+ (I →₀ ℤ)` for every countable index type `I`.
* **Finite-support factorization**:
  `Condensed.SixFuncSolidMeasures.hom_lightProdInt_discrete_eq_sum_finset` showing every morphism
  `∏_{i : I} ℤ_disc ⟶ M_disc` in `LightCondAb` evaluates on `*`-sections as a finite linear
  combination over a finite subset of `I`, by compactness of the Cantor cube `I → Bool`.
* **Additive Hom duality**: `Condensed.SixFuncSolidMeasures.homLightProdIntDiscreteEquiv` giving
  `(lightPiDiscreteInt I ⟶ lightDiscrete M) ≃+ (I →₀ M)`.
* **Internal hom duality**:
  `PaperLib.Condensed.Solid.solidInternalHomProdToDiscreteDirectSumIso` proving
  `(ihom (lightPiDiscreteInt I)).obj (lightDiscrete M) ≅`
  `lightDiscrete (ModuleCat.of ℤ (I →₀ M))` in `LightCondAb`.
-/

public section

universe u v w

open CategoryTheory Limits Opposite Condensed
open PaperLib.Condensed.AbExactness Condensed.SolidStability
open MonoidalCategory LightProfinite OnePoint
open scoped ZeroObject Cardinal

namespace Condensed.SixFuncSolidMeasures

open Condensed.NuclearLiquidSolid PaperLib.Condensed.Solid

noncomputable section

/-! ## Section 1: Specker's Theorem -/

section SpeckerTheorem

private lemma specker_nat_eventually_zero (φ : (ℕ → ℤ) →+ ℤ) :
    ∃ N : ℕ, ∀ n ≥ N, φ (Pi.single n (1 : ℤ)) = 0 := by
  classical
  by_contra h
  push Not at h
  let idx : ℕ → ℕ :=
    Nat.rec (motive := fun _ ↦ ℕ) (h 0).choose fun _ prev ↦ (h (prev + 1)).choose
  have hidx_ne : ∀ k : ℕ, φ (Pi.single (idx k) (1 : ℤ)) ≠ 0
    | 0 => (h 0).choose_spec.2
    | k + 1 => (h (idx k + 1)).choose_spec.2
  have hidx_strict : StrictMono idx :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (h (idx k + 1)).choose_spec.1
  let embFun : (ℕ → ℤ) → ℕ → ℤ := fun y n ↦
    @dite ℤ (∃ k, idx k = n) (Classical.propDecidable _) (fun h' ↦ y h'.choose) (fun _ ↦ 0)
  let emb : (ℕ → ℤ) →+ (ℕ → ℤ) :=
    { toFun := embFun
      map_zero' := by funext n; dsimp only [embFun]; split_ifs <;> rfl
      map_add' := fun _ _ ↦ by
        funext n; dsimp only [embFun]; by_cases hn : ∃ k, idx k = n <;> simp [hn] }
  have hemb_single (k : ℕ) : emb (Pi.single k (1 : ℤ)) = Pi.single (idx k) (1 : ℤ) := by
    funext n
    change embFun (Pi.single k (1 : ℤ)) n = (Pi.single (idx k) (1 : ℤ) : ℕ → ℤ) n
    dsimp only [embFun]
    rcases Classical.em (∃ m, idx m = n) with hn | hn
    · rw [dite_eq_left_of_eq_true (eq_true hn)]
      have hk : hn.choose = k ↔ n = idx k :=
        ⟨fun h' ↦ h' ▸ hn.choose_spec.symm,
          fun h' ↦ hidx_strict.injective (hn.choose_spec.trans h')⟩
      by_cases hkn : hn.choose = k
      · rw [hkn, hk.mp hkn, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hkn,
          Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (fun h' ↦ hkn (hk.mpr h'))]
    · rw [dite_eq_right_of_eq_false (eq_false hn)]
      exact (Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (fun h' ↦ hn ⟨k, h'.symm⟩) (1 : ℤ)).symm
  let ψ : (ℕ → ℤ) →+ ℤ := φ.comp emb
  let a : ℕ → ℤ := fun k ↦ ψ (Pi.single k (1 : ℤ))
  have ha_abs_pos (k : ℕ) : 1 ≤ |a k| :=
    Int.one_le_abs (by simpa [a, ψ, hemb_single] using hidx_ne k)
  let stepPair : ℕ → ℤ × ℤ :=
    Nat.rec (1, |a 0|) fun k prev ↦
      let dNext := (3 * prev.2 + 2) * prev.1
      (dNext, prev.2 + |a (k + 1)| * dNext)
  let d : ℕ → ℤ := fun k ↦ (stepPair k).1
  let B : ℕ → ℤ := fun k ↦ (stepPair k).2
  have hd_succ (k : ℕ) : d (k + 1) = (3 * B k + 2) * d k := rfl
  have hB_succ (k : ℕ) : B (k + 1) = B k + |a (k + 1)| * d (k + 1) := rfl
  have hB_eq (k : ℕ) : B k = ∑ j ∈ Finset.range (k + 1), |a j| * d j := by
    induction k with
    | zero => simp [B, d, stepPair]
    | succ k ih => rw [hB_succ, Finset.sum_range_succ, ih]
  have hd_pos_B_pos (k : ℕ) : 1 ≤ d k ∧ 1 ≤ B k := by
    induction k with
    | zero => exact ⟨le_rfl, ha_abs_pos 0⟩
    | succ k ih =>
      have h1 : 1 ≤ d (k + 1) := by rw [hd_succ]; nlinarith [ih.1, ih.2]
      exact ⟨h1, by rw [hB_succ]; have := ha_abs_pos (k + 1); nlinarith [ih.2, h1]⟩
  have hd_pow (k : ℕ) : (2 : ℤ) ^ k ≤ d k := by
    induction k with
    | zero => simp [d, stepPair]
    | succ k ih => rw [hd_succ, pow_succ']; nlinarith [(hd_pos_B_pos k).1, (hd_pos_B_pos k).2]
  have hd_dvd_of_le : ∀ {k j : ℕ}, k ≤ j → d k ∣ d j := by
    intro k j hkj
    induction hkj with
    | refl => exact dvd_refl _
    | step _ ih => exact dvd_trans ih ⟨3 * B _ + 2, by rw [hd_succ, mul_comm]⟩
  let x : ℕ → ℤ := d
  let S (k : ℕ) : ℤ := ∑ j ∈ Finset.range (k + 1), d j * a j
  have hS_dvd (k : ℕ) : d (k + 1) ∣ ψ x - S k := by
    let y : ℕ → ℤ := fun j ↦ if j ≤ k then 0 else d j / d (k + 1)
    have hdecomp : x = (∑ j ∈ Finset.range (k + 1), d j • Pi.single j (1 : ℤ)) +
        d (k + 1) • y := by
      funext j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y]
      by_cases hjk : j ≤ k
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hjk h', mul_zero, add_zero, Finset.sum_eq_single j]
        · simp [x]
        · intro i _ hij; rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (Ne.symm hij), mul_zero]
        · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)) hmem
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hjk]
        have hsum0 : ∑ i ∈ Finset.range (k + 1), d i * (Pi.single i (1 : ℤ) : ℕ → ℤ) j = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ)
              (fun hEq : j = i ↦ hjk (hEq ▸ hik)) (1 : ℤ), mul_zero]
        rw [hsum0, zero_add]
        have hlt : k + 1 ≤ j := by omega
        exact (Int.mul_ediv_cancel' (hd_dvd_of_le hlt)).symm
    have hψx : ψ x = S k + d (k + 1) * ψ y := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_zsmul, zsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
    exact ⟨ψ y, by linarith⟩
  let k : ℕ := (|ψ x|).natAbs + 2
  have hψ_lt_dk : 2 * |ψ x| < d k := by
    have h1 : (|ψ x| : ℤ) ≤ (|ψ x|).natAbs := by
      have := Int.natAbs_of_nonneg (abs_nonneg (ψ x)); omega
    have hpow : ∀ m : ℕ, 2 * (m + 1) ≤ 2 ^ (m + 2) := fun m ↦ by
      induction m with | zero => norm_num | succ m ihm => rw [pow_succ']; omega
    have hpow' : (2 * ((|ψ x|).natAbs + 1) : ℤ) ≤ (2 : ℤ) ^ k :=
      by exact_mod_cast hpow (|ψ x|).natAbs
    linarith [hd_pow k]
  have hS_abs_le (m : ℕ) : |S m| ≤ B m := by
    rw [hB_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (by linarith [(hd_pos_B_pos j).1]), mul_comm]
  have hSk_lb : 3 * |S k| ≥ 2 * d k := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : |d (m + 1) * a (m + 1)| - |S m| ≤ |S (m + 1)| := by
      have hSsplit : S (m + 1) = S m + d (m + 1) * a (m + 1) := Finset.sum_range_succ _ _
      rw [hSsplit, add_comm (S m)]
      simpa [sub_neg_eq_add, abs_neg] using
        abs_sub_abs_le_abs_sub (d (m + 1) * a (m + 1)) (-S m)
    have h2 : d (m + 1) ≤ |d (m + 1) * a (m + 1)| := by
      rw [abs_mul, abs_of_nonneg (by linarith [(hd_pos_B_pos (m + 1)).1])]
      nlinarith [(hd_pos_B_pos (m + 1)).1, ha_abs_pos (m + 1)]
    have h3 : 3 * B m + 2 ≤ d (m + 1) := by
      rw [hd_succ]; nlinarith [(hd_pos_B_pos m).1, (hd_pos_B_pos m).2]
    have h4 := hS_abs_le m
    rw [hm]; linarith
  have hdiff_pos : 0 < |ψ x - S k| := by
    have := abs_sub_abs_le_abs_sub (S k) (ψ x); rw [abs_sub_comm] at this
    linarith [(hd_pos_B_pos k).1]
  have hdiff_lt : |ψ x - S k| < d (k + 1) := by
    have h1 := abs_sub (ψ x) (S k)
    have h2 := hS_abs_le k
    have h3 : d k ≤ B k := by
      rw [hB_eq k, Finset.sum_range_succ]
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range k, |a j| * d j :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (abs_nonneg _) (by linarith [(hd_pos_B_pos j).1])
      nlinarith [(hd_pos_B_pos k).1, ha_abs_pos k]
    have h4 : 3 * B k + 2 ≤ d (k + 1) := by
      rw [hd_succ k]; nlinarith [(hd_pos_B_pos k).1, (hd_pos_B_pos k).2]
    linarith
  have hdvd_le : d (k + 1) ≤ |ψ x - S k| := by
    refine Int.le_of_dvd hdiff_pos ?_
    rcases abs_choice (ψ x - S k) with h' | h' <;> rw [h']
    · exact hS_dvd k
    · exact dvd_neg.mpr (hS_dvd k)
  linarith

private lemma specker_nat_eq_zero_of_single_eq_zero (φ : (ℕ → ℤ) →+ ℤ)
    (h0 : ∀ n : ℕ, φ (Pi.single n (1 : ℤ)) = 0) : φ = 0 := by
  ext x
  let Φ : (ℕ → ℤ) →+ (ℕ → ℤ) :=
    { toFun := fun c n ↦ x n * ∑ k ∈ Finset.range (n + 1), c k
      map_zero' := by funext n; simp
      map_add' := fun _ _ ↦ by funext n; simp [Finset.sum_add_distrib, mul_add] }
  obtain ⟨N, hN⟩ := specker_nat_eventually_zero (φ.comp Φ)
  have hdiff : x - Φ (Pi.single N (1 : ℤ)) =
      ∑ j ∈ Finset.range N, x j • Pi.single j (1 : ℤ) := by
    funext n
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hn : n < N
    · have hsum0 : ∑ k ∈ Finset.range (n + 1), (Pi.single N (1 : ℤ) : ℕ → ℤ) k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℤ)
          (ne_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hn)) (1 : ℤ)
      rw [hsum0, mul_zero, sub_zero, Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (Ne.symm hjn) (1 : ℤ), mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_range.mpr hn) hmem
    · push Not at hn
      have hsum1 : ∑ k ∈ Finset.range (n + 1), (Pi.single N (1 : ℤ) : ℕ → ℤ) k = 1 := by
        rw [Finset.sum_eq_single N]
        · simp
        · intro k _ hkN; exact Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hkN (1 : ℤ)
        · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem
      rw [hsum1, mul_one, sub_self]
      symm
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjlt : j < N := Finset.mem_range.mp hj
        rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (by omega) (1 : ℤ), mul_zero]
  have hzero : φ (x - Φ (Pi.single N (1 : ℤ))) = 0 := by
    rw [hdiff, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_zsmul, h0 j, smul_zero]
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.trans (hN N le_rfl)

private def resI {I : Type u} (e : I ↪ ℕ) : (ℕ → ℤ) →+ (I → ℤ) where
  toFun y j := y (e j)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma resI_single {I : Type u} [DecidableEq I] (e : I ↪ ℕ) (i : I) :
    resI e (Pi.single (e i) (1 : ℤ)) = Pi.single i (1 : ℤ) := by
  funext j
  change (Pi.single (e i) (1 : ℤ) : ℕ → ℤ) (e j) = (Pi.single i (1 : ℤ) : I → ℤ) j
  by_cases hji : j = i
  · subst hji; simp
  · rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hji (1 : ℤ),
      Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (e.injective.ne hji) (1 : ℤ)]

lemma specker_finSupp (I : Type u) [Countable I] [DecidableEq I]
    (φ : (I → ℤ) →+ ℤ) :
    (Function.support (fun i ↦ φ (Pi.single i (1 : ℤ)))).Finite := by
  let e : I ↪ ℕ := by classical exact ⟨_, (Countable.exists_injective_nat I).choose_spec⟩
  obtain ⟨N, hN⟩ := specker_nat_eventually_zero (φ.comp (resI e))
  refine ((Finset.range N).finite_toSet.preimage e.injective.injOn).subset fun i hi ↦ ?_
  by_contra hmem
  have hge : e i ≥ N := by simpa [not_lt] using hmem
  have h0 := hN (e i) hge
  change φ (resI e (Pi.single (e i) (1 : ℤ))) = 0 at h0
  rw [resI_single e i] at h0
  exact hi h0

/-- **Specker's Theorem**: for every countable index type `I`, the dual `Hom_ℤ(∏_I ℤ, ℤ)` is
canonically isomorphic to the free abelian group `⨁_I ℤ = (I →₀ ℤ)` via evaluation on basis
vectors `Pi.single i (1 : ℤ)`. -/
@[expose] def speckerHomEquivDirectSum (I : Type u) [Countable I] :
    ((I → ℤ) →+ ℤ) ≃+ (I →₀ ℤ) where
  toFun φ :=
    let _ := Classical.decEq I
    Finsupp.ofSupportFinite (fun i ↦ φ (Pi.single i (1 : ℤ))) (specker_finSupp I φ)
  invFun f :=
    { toFun := fun x ↦ f.sum fun i c ↦ c * x i
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  map_add' _ _ := by
    let _ := Classical.decEq I
    ext i
    simp [Finsupp.ofSupportFinite_coe]
  left_inv φ := by
    let _ := Classical.decEq I
    let e : I ↪ ℕ := ⟨_, (Countable.exists_injective_nat I).choose_spec⟩
    let extFun : (I → ℤ) → ℕ → ℤ := fun x n ↦
      @dite ℤ (∃ i, e i = n) (Classical.propDecidable _) (fun h ↦ x h.choose) (fun _ ↦ 0)
    let extI : (I → ℤ) →+ (ℕ → ℤ) :=
      { toFun := extFun
        map_zero' := by funext n; dsimp only [extFun]; split_ifs <;> rfl
        map_add' := fun _ _ ↦ by
          funext n; dsimp only [extFun]; by_cases hn : ∃ i, e i = n <;> simp [hn] }
    have hres_ext (x : I → ℤ) : resI e (extI x) = x := by
      funext i; change extFun x (e i) = x i; dsimp only [extFun]
      have hi : ∃ j, e j = e i := ⟨i, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      exact congrArg x (e.injective hi.choose_spec)
    ext x
    let diff : (I → ℤ) →+ ℤ :=
      φ - { toFun := fun y ↦ (Finsupp.ofSupportFinite (fun i ↦ φ (Pi.single i (1 : ℤ)))
                (specker_finSupp I φ)).sum fun i c ↦ c * y i
            map_zero' := by simp
            map_add' := fun _ _ ↦ by
              simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib] }
    have hdiff_single (n : ℕ) : (diff.comp (resI e)) (Pi.single n (1 : ℤ)) = 0 := by
      by_cases hn : ∃ i, e i = n
      · obtain ⟨i, rfl⟩ := hn
        change diff (resI e (Pi.single (e i) (1 : ℤ))) = 0
        rw [resI_single e i]
        dsimp only [diff, AddMonoidHom.sub_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finsupp.sum, Finset.sum_eq_single i]
        · simp [Finsupp.ofSupportFinite_coe]
        · intro j _ hji; rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hji (1 : ℤ), mul_zero]
        · intro hni; rw [Finsupp.notMem_support_iff, Finsupp.ofSupportFinite_coe] at hni
          simp [hni]
      · have hres0 : resI e (Pi.single n (1 : ℤ)) = 0 := by
          funext j; exact Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (fun h' ↦ hn ⟨j, h'⟩) (1 : ℤ)
        change diff (resI e (Pi.single n (1 : ℤ))) = 0
        rw [hres0, map_zero]
    have hx0 := congrArg (fun g : (ℕ → ℤ) →+ ℤ ↦ g (extI x))
      (specker_nat_eq_zero_of_single_eq_zero (diff.comp (resI e)) hdiff_single)
    change diff (resI e (extI x)) = 0 at hx0
    rw [hres_ext] at hx0
    exact (sub_eq_zero.mp hx0).symm
  right_inv f := by
    let _ := Classical.decEq I
    ext i
    simp only [Finsupp.ofSupportFinite_coe, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finsupp.sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hji (1 : ℤ), mul_zero]
    · intro hni; rw [Finsupp.notMem_support_iff.mp hni, zero_mul]

@[simp] lemma speckerHomEquivDirectSum_apply (I : Type u) [Countable I] [DecidableEq I]
    (φ : (I → ℤ) →+ ℤ) (i : I) :
    speckerHomEquivDirectSum I φ i = φ (Pi.single i (1 : ℤ)) := by
  dsimp [speckerHomEquivDirectSum]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

@[simp] lemma speckerHomEquivDirectSum_symm_apply (I : Type u) [Countable I]
    (f : I →₀ ℤ) (x : I → ℤ) :
    (speckerHomEquivDirectSum I).symm f x = f.sum fun i c ↦ c * x i := rfl

end SpeckerTheorem

/-! ## Section 2: Internal Hom Duality for Products of `ℤ_disc` -/

section InternalHomDuality

private lemma freeLight_zero (T : LightProfinite.{0}) (M : LightCondAb) :
    freeLightCondModAdjunctionHomEquiv T M 0 = 0 := by
  have h := freeLightCondModAdjunctionHomEquiv_comp_right T
    (0 : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) (0 : M ⟶ M)
  simpa using h

private lemma freeLight_add (T : LightProfinite.{0}) (M : LightCondAb)
    (u v : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) :
    freeLightCondModAdjunctionHomEquiv T M (u + v) =
      freeLightCondModAdjunctionHomEquiv T M u + freeLightCondModAdjunctionHomEquiv T M v := by
  have hcomp := fun (w : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) ↦
    freeLightCondModAdjunctionHomEquiv_comp_right T (𝟙 _) w
  simp only [Category.id_comp] at hcomp
  rw [hcomp (u + v), hcomp u, hcomp v]
  rfl

private def freeLightAddEquiv (T : LightProfinite.{0}) (M : LightCondAb) :
    ((LightCondensed.free ℤ).obj T.toCondensed ⟶ M) ≃+ M.obj.obj ⟨T⟩ where
  toEquiv := freeLightCondModAdjunctionHomEquiv T M
  map_add' := freeLight_add T M

private lemma freeLight_symm_comp_right (T : LightProfinite.{0}) {M N : LightCondAb}
    (x : M.obj.obj ⟨T⟩) (g : M ⟶ N) :
    (freeLightCondModAdjunctionHomEquiv T M).symm x ≫ g =
      (freeLightCondModAdjunctionHomEquiv T N).symm (g.hom.app ⟨T⟩ x) := by
  apply (freeLightCondModAdjunctionHomEquiv T N).injective
  rw [freeLightCondModAdjunctionHomEquiv_comp_right, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

private lemma freeLight_symm_comp_left {S T : LightProfinite.{0}} (φ : S ⟶ T) (M : LightCondAb)
    (x : M.obj.obj ⟨T⟩) :
    (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map φ) ≫
        (freeLightCondModAdjunctionHomEquiv T M).symm x =
      (freeLightCondModAdjunctionHomEquiv S M).symm (M.obj.map φ.op x) := by
  apply (freeLightCondModAdjunctionHomEquiv S M).injective
  rw [freeLightCondModAdjunctionHomEquiv_comp_left, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

private def lightProdIso' (X Y : LightProfinite.{0}) :
    X ⊗ Y ≅ LightProfinite.of (X × Y) :=
  let fst' : LightProfinite.of (X × Y) ⟶ X := ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩
  let snd' : LightProfinite.of (X × Y) ⟶ Y := ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩
  { hom := ConcreteCategory.ofHom
      ⟨fun z ↦ (CartesianMonoidalCategory.fst X Y z, CartesianMonoidalCategory.snd X Y z),
        (CartesianMonoidalCategory.fst X Y).hom.hom.continuous.prodMk
          (CartesianMonoidalCategory.snd X Y).hom.hom.continuous⟩
    inv := CartesianMonoidalCategory.lift fst' snd'
    hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> (ext z; simp [fst', snd'])
    inv_hom_id := by
      refine ConcreteCategory.hom_ext _ _ fun z ↦ Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst fst' snd') z
      · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd fst' snd') z }

private def freeTensorIso' (X Y : LightProfinite.{0}) :
    (LightCondensed.free ℤ).obj X.toCondensed ⊗ (LightCondensed.free ℤ).obj Y.toCondensed ≅
      (LightCondensed.free ℤ).obj (LightProfinite.of (X × Y)).toCondensed :=
  Functor.Monoidal.μIso (LightCondensed.free ℤ) X.toCondensed Y.toCondensed ≪≫
    (LightCondensed.free ℤ).mapIso (Functor.Monoidal.μIso lightProfiniteToLightCondSet X Y) ≪≫
    (LightCondensed.free ℤ).mapIso (lightProfiniteToLightCondSet.mapIso (lightProdIso' X Y))

private lemma freeTensorIso'_natural_left {X X' Y : LightProfinite.{0}} (f : X ⟶ X') :
    ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map f) ▷
      (LightCondensed.free ℤ).obj Y.toCondensed) ≫ (freeTensorIso' X' Y).hom =
      (freeTensorIso' X Y).hom ≫
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map
          (ConcreteCategory.ofHom
            ⟨Prod.map f id, f.hom.hom.continuous.prodMap continuous_id⟩)) := by
  have hprod :
      f ▷ Y ≫ (lightProdIso' X' Y).hom = (lightProdIso' X Y).hom ≫
        ConcreteCategory.ofHom ⟨Prod.map f id, f.hom.hom.continuous.prodMap continuous_id⟩ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Prod.ext ?_ ?_
    · change (f ▷ Y ≫ CartesianMonoidalCategory.fst X' Y) z =
      f (CartesianMonoidalCategory.fst X Y z)
      rw [CartesianMonoidalCategory.whiskerRight_fst]; rfl
    · change (f ▷ Y ≫ CartesianMonoidalCategory.snd X' Y) z = CartesianMonoidalCategory.snd X Y z
      rw [CartesianMonoidalCategory.whiskerRight_snd]
  dsimp only [freeTensorIso', Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom]
  rw [← Category.assoc, ← Category.assoc, Functor.LaxMonoidal.μ_natural_left (F :=
    LightCondensed.free ℤ)]
  simp only [Category.assoc]
  congr 1
  rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc (F := lightProfiniteToLightCondSet),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hprod]

private lemma freeTensorIso'_natural_right {X Y Y' : LightProfinite.{0}} (g : Y ⟶ Y') :
    ((LightCondensed.free ℤ).obj X.toCondensed ◁
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map g)) ≫
        (freeTensorIso' X Y').hom =
      (freeTensorIso' X Y).hom ≫
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map
          (ConcreteCategory.ofHom
            ⟨Prod.map id g, continuous_id.prodMap g.hom.hom.continuous⟩)) := by
  have hprod :
      X ◁ g ≫ (lightProdIso' X Y').hom = (lightProdIso' X Y).hom ≫
        ConcreteCategory.ofHom ⟨Prod.map id g, continuous_id.prodMap g.hom.hom.continuous⟩ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Prod.ext ?_ ?_
    · change (X ◁ g ≫ CartesianMonoidalCategory.fst X Y') z = CartesianMonoidalCategory.fst X Y z
      rw [CartesianMonoidalCategory.whiskerLeft_fst]
    · change (X ◁ g ≫ CartesianMonoidalCategory.snd X Y') z =
      g (CartesianMonoidalCategory.snd X Y z)
      rw [CartesianMonoidalCategory.whiskerLeft_snd]; rfl
  dsimp only [freeTensorIso', Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom]
  rw [← Category.assoc, ← Category.assoc, Functor.LaxMonoidal.μ_natural_right (F :=
    LightCondensed.free ℤ)]
  simp only [Category.assoc]
  congr 1
  rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc (F := lightProfiniteToLightCondSet),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hprod]

private def lcEvalL {M : ModuleCat.{0} ℤ} {T : LightProfinite.{0}}
    (x : (lightDiscrete M).obj.obj ⟨T⟩) (t : T) : M :=
  let f : LocallyConstant T M := x
  f t

private lemma lcEvalL_ext {M : ModuleCat.{0} ℤ} {T : LightProfinite.{0}}
    {x y : (lightDiscrete M).obj.obj ⟨T⟩} (h : ∀ t : T, lcEvalL x t = lcEvalL y t) :
    x = y :=
  LocallyConstant.ext h

private lemma lcEvalL_sum {M : ModuleCat.{0} ℤ} {T : LightProfinite.{0}} {ι : Type*}
    (s : Finset ι) (f : ι → (lightDiscrete M).obj.obj ⟨T⟩) (t : T) :
    lcEvalL (∑ i ∈ s, f i) t = ∑ i ∈ s, lcEvalL (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (LocallyConstant.add_apply (f a) (∑ i ∈ s, f i) t).trans (congrArg _ ih)

private abbrev ptL : LightProfinite.{0} := LightProfinite.of PUnit

private abbrev evalLight (T : LightProfinite.{0}) : LightCondAb ⥤ ModuleCat.{0} ℤ :=
  sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ) ⋙
    (evaluation LightProfinite.{0}ᵒᵖ (ModuleCat.{0} ℤ)).obj ⟨T⟩

private abbrev prodIntProj {I : Type} (i : I) : lightPiDiscreteInt I ⟶ lightDiscreteInt :=
  Pi.π (fun _ : I ↦ lightDiscreteInt) i

private def discreteIntSecEquiv (T : LightProfinite.{0}) :
    lightDiscreteInt.obj.obj ⟨T⟩ ≃+ LocallyConstant T ℤ where
  toFun x := (eqToHom lightDiscreteInt_def).hom.app ⟨T⟩ x
  invFun x := (eqToIso lightDiscreteInt_def).inv.hom.app ⟨T⟩ x
  left_inv x := by
    change ((eqToIso lightDiscreteInt_def).hom ≫ (eqToIso lightDiscreteInt_def).inv).hom.app
      ⟨T⟩ x = x
    simp
  right_inv x := by
    change ((eqToIso lightDiscreteInt_def).inv ≫ (eqToIso lightDiscreteInt_def).hom).hom.app
      ⟨T⟩ x = x
    simp
    rfl
  map_add' x y := ((eqToHom lightDiscreteInt_def).hom.app ⟨T⟩).hom.map_add x y

private lemma discreteIntSecEquiv_natural {S T : LightProfinite.{0}} (f : S ⟶ T)
    (x : lightDiscreteInt.obj.obj ⟨T⟩) :
    discreteIntSecEquiv S (lightDiscreteInt.obj.map f.op x) =
      (discreteIntSecEquiv T x).comap f.hom.hom :=
  LightCondMod.hom_naturality_apply ℤ (eqToHom lightDiscreteInt_def) f.op x

private def piLightCone {I : Type} (T : LightProfinite.{0})
    (g : I → lightDiscreteInt.obj.obj ⟨T⟩) :
    Cone (Discrete.functor (fun _ : I ↦ lightDiscreteInt) ⋙ evalLight T) where
  pt := ModuleCat.of ℤ ℤ
  π :=
    { app := fun j ↦ ModuleCat.ofHom
        (LinearMap.toSpanSingleton ℤ ((evalLight T).obj lightDiscreteInt) (g j.as))
      naturality := fun {j k} f ↦ by
        cases j; cases k; cases Discrete.eq_of_hom f; rfl }

private def piLightLim {I : Type} (T : LightProfinite.{0}) :
    IsLimit ((evalLight T).mapCone (limit.cone (Discrete.functor (fun _ : I ↦ lightDiscreteInt))))
      :=
  isLimitOfPreserves (evalLight T)
    (limit.isLimit (Discrete.functor (fun _ : I ↦ lightDiscreteInt)))

private def piLightSec {I : Type} (T : LightProfinite.{0})
    (g : I → lightDiscreteInt.obj.obj ⟨T⟩) : (lightPiDiscreteInt I).obj.obj ⟨T⟩ :=
  ConcreteCategory.hom ((piLightLim T).lift (piLightCone T g)) (1 : ℤ)

private lemma piLightSec_pi {I : Type} (T : LightProfinite.{0})
    (g : I → lightDiscreteInt.obj.obj ⟨T⟩) (i : I) :
    (prodIntProj i).hom.app ⟨T⟩ (piLightSec T g) = g i := by
  have hfac := (piLightLim T).fac (piLightCone T g) (Discrete.mk i)
  have h1 : (prodIntProj i).hom.app ⟨T⟩ (piLightSec T g) =
      ConcreteCategory.hom ((piLightLim T).lift (piLightCone T g) ≫
        ((evalLight T).mapCone
          (limit.cone (Discrete.functor (fun _ : I ↦ lightDiscreteInt)))).π.app
          (Discrete.mk i)) (1 : ℤ) := rfl
  rw [h1, hfac]
  change (LinearMap.toSpanSingleton ℤ ((evalLight T).obj lightDiscreteInt) (g i)) 1 = g i
  exact (LinearMap.toSpanSingleton_apply ℤ _ (g i) 1).trans
    (@one_smul ℤ _ _ ((evalLight T).obj lightDiscreteInt).isModule.toMulAction (g i))

private lemma piLightSec_ext {I : Type} (T : LightProfinite.{0})
    {x y : (lightPiDiscreteInt I).obj.obj ⟨T⟩}
    (h : ∀ i : I, (prodIntProj i).hom.app ⟨T⟩ x = (prodIntProj i).hom.app ⟨T⟩ y) :
    x = y := by
  let l (z : (lightPiDiscreteInt I).obj.obj ⟨T⟩) :
      ModuleCat.of ℤ ℤ ⟶ (evalLight T).obj (lightPiDiscreteInt I) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z)
  have hl (z : (lightPiDiscreteInt I).obj.obj ⟨T⟩) : l z (1 : ℤ) = z :=
    (LinearMap.toSpanSingleton_apply ℤ _ z 1).trans
      (@one_smul ℤ _ _ ((evalLight T).obj (lightPiDiscreteInt I)).isModule.toMulAction z)
  have hxy : l x = l y := (piLightLim T).hom_ext fun ⟨i⟩ ↦ by
    refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
    change ((evalLight T).map (prodIntProj i)) (l x (1 : ℤ)) =
      ((evalLight T).map (prodIntProj i)) (l y (1 : ℤ))
    rw [hl x, hl y]
    exact h i
  have h1 := congr_arg
    (fun ψ : ModuleCat.of ℤ ℤ ⟶ (evalLight T).obj (lightPiDiscreteInt I) ↦ ψ (1 : ℤ)) hxy
  exact (hl x).symm.trans (h1.trans (hl y))

private lemma locallyConstant_boolPi_factors_finsetL {I : Type} {M : Type*}
    (f : LocallyConstant (I → Bool) M) :
    ∃ F : Finset I, ∀ t t' : I → Bool, (∀ i ∈ F, t' i = t i) → f t' = f t := by
  classical
  have hloc (t : I → Bool) : ∃ s : Finset I,
      ∀ t' : I → Bool, (∀ i ∈ s, t' i = t i) → f t' = f t := by
    have hopen : IsOpen (f ⁻¹' {f t}) := f.isLocallyConstant.isOpen_fiber (f t)
    rw [isOpen_pi_iff] at hopen
    obtain ⟨s, u, hu, hsub⟩ := hopen t rfl
    exact ⟨s, fun t' ht' ↦ hsub fun i hi ↦ by rw [ht' i hi]; exact (hu i hi).2⟩
  choose s hs using hloc
  let U : (I → Bool) → Set (I → Bool) := fun t ↦ {t' | ∀ i ∈ s t, t' i = t i}
  have hUopen (t : I → Bool) : IsOpen (U t) := by
    have hEq : U t = Set.pi (↑(s t)) (fun i ↦ {t i}) := by ext t'; simp [U]
    rw [hEq]
    exact isOpen_set_pi (s t).finite_toSet (fun _ _ ↦ isOpen_discrete _)
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover U hUopen fun t _ ↦
    Set.mem_iUnion.mpr ⟨t, fun _ _ ↦ rfl⟩
  refine ⟨K.biUnion s, fun t t' htt' ↦ ?_⟩
  obtain ⟨r, hrK, htr⟩ := Set.mem_iUnion₂.mp (hK (Set.mem_univ t))
  exact (hs r t' fun i hi ↦ (htt' i (Finset.mem_biUnion.mpr ⟨r, hrK, hi⟩)).trans (htr i hi)).trans
    (hs r t htr).symm

/-- Every morphism `∏_{i : I} ℤ_disc ⟶ M_disc` in `LightCondAb` (for countable `I`) evaluates on
`*`-sections as a finite linear combination over a finite subset `F ⊆ I`, by compactness of the
Cantor cube `I → Bool`. -/
theorem hom_lightProdInt_discrete_eq_sum_finset {I : Type} [Countable I]
    (M : ModuleCat.{0} ℤ) (φ : lightPiDiscreteInt I ⟶ lightDiscrete M) :
    ∃ (F : Finset I) (m : I → M),
      ∀ x : (lightPiDiscreteInt I).obj.obj ⟨LightProfinite.of PUnit⟩,
        (let f : LocallyConstant (LightProfinite.of PUnit) M :=
          φ.hom.app ⟨LightProfinite.of PUnit⟩ x
         f PUnit.unit) =
          ∑ i ∈ F,
            (let r : LocallyConstant (LightProfinite.of PUnit) ℤ :=
              (eqToHom lightDiscreteInt_def).hom.app ⟨LightProfinite.of PUnit⟩
                ((Pi.π (fun _ : I ↦ lightDiscreteInt) i).hom.app
                  ⟨LightProfinite.of PUnit⟩ x)
             r PUnit.unit) • m i := by
  classical
  let cube : LightProfinite.{0} := LightProfinite.of (I → Bool)
  let evalPt (t : I → Bool) : ptL ⟶ cube :=
    ConcreteCategory.ofHom ⟨fun _ ↦ t, continuous_const⟩
  let constPt (r : ℤ) : lightDiscreteInt.obj.obj ⟨ptL⟩ :=
    (discreteIntSecEquiv ptL).symm (LocallyConstant.const ptL r)
  let mkPt (a : I → ℤ) : (lightPiDiscreteInt I).obj.obj ⟨ptL⟩ :=
    piLightSec ptL (fun i ↦ constPt (a i))
  have hmkPt_pi (a : I → ℤ) (i : I) :
      (prodIntProj i).hom.app ⟨ptL⟩ (mkPt a) = constPt (a i) :=
    piLightSec_pi ptL (fun j ↦ constPt (a j)) i
  have hmkPt_eq (x : (lightPiDiscreteInt I).obj.obj ⟨ptL⟩) :
      x = mkPt (fun i ↦ discreteIntSecEquiv ptL ((prodIntProj i).hom.app ⟨ptL⟩ x) PUnit.unit) :=
    piLightSec_ext ptL fun i ↦ by
      rw [hmkPt_pi]
      apply (discreteIntSecEquiv ptL).injective
      rw [AddEquiv.apply_symm_apply]
      ext ⟨⟩; rfl
  let evalPhi (a : I → ℤ) : M := lcEvalL (φ.hom.app ⟨ptL⟩ (mkPt a)) PUnit.unit
  have hevalPhi_add (a b : I → ℤ) : evalPhi (a + b) = evalPhi a + evalPhi b := by
    have h1 : mkPt (a + b) = mkPt a + mkPt b := piLightSec_ext ptL fun i ↦ by
      rw [map_add, hmkPt_pi, hmkPt_pi, hmkPt_pi]
      apply (discreteIntSecEquiv ptL).injective
      rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply]
      ext ⟨⟩; rfl
    dsimp only [evalPhi]; rw [h1, map_add]; rfl
  have hevalPhi_smul (r : ℤ) (a : I → ℤ) : evalPhi (r • a) = r • evalPhi a := by
    have h1 : mkPt (r • a) = r • mkPt a := piLightSec_ext ptL fun i ↦
      (hmkPt_pi (r • a) i).trans <|
        ((discreteIntSecEquiv ptL).injective <| by
          rw [map_zsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
          ext ⟨⟩; rfl).trans <|
        (congrArg (r • ·) (hmkPt_pi a i).symm).trans
          (map_zsmul ((prodIntProj i).hom.app ⟨ptL⟩).hom.toAddMonoidHom r (mkPt a)).symm
    dsimp only [evalPhi]; rw [h1]
    exact congrArg (fun g ↦ lcEvalL g PUnit.unit)
      (map_zsmul (φ.hom.app ⟨ptL⟩).hom.toAddMonoidHom r (mkPt a))
  have hevalPhi_zero : evalPhi 0 = 0 := by
    have h1 : mkPt 0 = 0 := piLightSec_ext ptL fun i ↦ by
      rw [map_zero, hmkPt_pi]
      apply (discreteIntSecEquiv ptL).injective
      rw [map_zero, AddEquiv.apply_symm_apply]
      ext ⟨⟩; rfl
    dsimp only [evalPhi]; rw [h1, map_zero]; rfl
  have hevalPhi_sum (s : Finset I) (g : I → I → ℤ) :
      evalPhi (∑ i ∈ s, g i) = ∑ i ∈ s, evalPhi (g i) := by
    induction s using Finset.induction_on with
    | empty => simp [hevalPhi_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hevalPhi_add (g a) (∑ i ∈ s, g i), ih]
  have hfactor (a : I → ℤ) : ∃ F : Finset I,
      ∀ t t' : I → Bool, (∀ i ∈ F, t' i = t i) →
        evalPhi (fun i ↦ if t' i then a i else 0) = evalPhi (fun i ↦ if t i then a i else 0) := by
    let ga : I → lightDiscreteInt.obj.obj ⟨cube⟩ := fun i ↦
      (discreteIntSecEquiv cube).symm
        (⟨fun t ↦ if t i then a i else 0,
          ((IsLocallyConstant.iff_continuous (fun t : I → Bool ↦ t i)).mpr
            (continuous_apply i)).comp (fun b : Bool ↦ if b then a i else 0)⟩
              : LocallyConstant cube ℤ)
    let fa : LocallyConstant cube M := φ.hom.app ⟨cube⟩ (piLightSec cube ga)
    obtain ⟨F, hF⟩ := locallyConstant_boolPi_factors_finsetL fa
    refine ⟨F, fun t t' htt' ↦ ?_⟩
    have hpull (u : I → Bool) : fa u = evalPhi (fun i ↦ if u i then a i else 0) := by
      have hnat := congr_arg (fun f : LocallyConstant ptL M ↦ f PUnit.unit)
        (LightCondMod.hom_naturality_apply ℤ φ (evalPt u).op (piLightSec cube ga))
      have hmap : (lightPiDiscreteInt I).obj.map (evalPt u).op (piLightSec cube ga) =
          mkPt (fun i ↦ if u i then a i else 0) :=
        piLightSec_ext ptL fun i ↦ by
          rw [LightCondMod.hom_naturality_apply ℤ, piLightSec_pi, hmkPt_pi]
          apply (discreteIntSecEquiv ptL).injective
          rw [discreteIntSecEquiv_natural, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
          ext ⟨⟩; rfl
      rw [hmap] at hnat
      exact hnat.symm
    rw [← hpull t', ← hpull t]
    exact hF t t' htt'
  let m : I → M := fun i ↦ evalPhi (Pi.single i (1 : ℤ))
  obtain ⟨F₀, hF₀⟩ := hfactor (fun _ ↦ (1 : ℤ))
  let t₀ : I → Bool := fun _ ↦ false
  have hmask_zero {a : I → ℤ} {F : Finset I}
      (hF : ∀ t t' : I → Bool, (∀ i ∈ F, t' i = t i) →
        evalPhi (fun i ↦ if t' i then a i else 0) = evalPhi (fun i ↦ if t i then a i else 0))
      (i : I) (hi : i ∉ F) : a i • m i = 0 := by
    let t₁ : I → Bool := fun j ↦ decide (j = i)
    have h1 := hF t₀ t₁ fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [t₁, t₀, hne]
    have ht₁ : (fun j : I ↦ if t₁ j then a j else 0) = a i • Pi.single i (1 : ℤ) := by
      funext j; by_cases hji : j = i <;> simp [t₁, hji]
    have ht₀ : (fun j : I ↦ if t₀ j then a j else 0) = (0 : I → ℤ) := by
      funext j; simp [t₀]
    rw [ht₁, ht₀, hevalPhi_zero, hevalPhi_smul] at h1
    exact h1
  have hm_zero (i : I) (hi : i ∉ F₀) : m i = 0 := by
    simpa [one_smul] using hmask_zero hF₀ i hi
  refine ⟨F₀, m, fun x ↦ ?_⟩
  change lcEvalL (φ.hom.app ⟨ptL⟩ x) PUnit.unit = _
  let a : I → ℤ := fun i ↦ discreteIntSecEquiv ptL ((prodIntProj i).hom.app ⟨ptL⟩ x) PUnit.unit
  have hx : lcEvalL (φ.hom.app ⟨ptL⟩ x) PUnit.unit = evalPhi a := by
    conv_lhs => rw [hmkPt_eq x]
  rw [hx]
  obtain ⟨Fa, hFa⟩ := hfactor a
  let tTail : I → Bool := fun i ↦ decide (i ∉ Fa)
  have hTail0 : evalPhi (fun i ↦ if tTail i then a i else 0) = 0 := by
    have h1 := hFa t₀ tTail fun i hi ↦ by simp [tTail, t₀, hi]
    have ht₀ : (fun i : I ↦ if t₀ i then a i else 0) = (0 : I → ℤ) := by
      funext i; simp [t₀]
    rw [ht₀, hevalPhi_zero] at h1; exact h1
  have hdecomp :
      a = (∑ i ∈ Fa, a i • Pi.single i (1 : ℤ)) + (fun i ↦ if tTail i then a i else 0) := by
    funext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tTail]
    by_cases hj : j ∈ Fa
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hij; rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (Ne.symm hij), mul_zero]
      · exact fun h ↦ absurd hj h
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro i hi
        rw [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (fun h : j = i ↦ hj (h ▸ hi)), mul_zero]
  rw [hdecomp, hevalPhi_add, hTail0, add_zero, hevalPhi_sum,
    Finset.sum_congr rfl fun i _ ↦ hevalPhi_smul (a i) _]
  rw [Finset.sum_subset Finset.subset_union_left (fun i _ hi ↦ hmask_zero hFa i hi),
    ← Finset.sum_subset Finset.subset_union_right (fun i _ hi ↦ by
      rw [hm_zero i hi]; exact zsmul_zero (a i))]
  rfl

private lemma hom_to_lightDiscrete_eq_zero_of_star {Y : LightCondAb} {M : ModuleCat.{0} ℤ}
    (f : Y ⟶ lightDiscrete M) (hstar : f.hom.app ⟨ptL⟩ = 0) : f = 0 := by
  apply Sheaf.hom_ext; ext T y; apply lcEvalL_ext; intro t
  let ptHom : ptL ⟶ T.unop := ConcreteCategory.ofHom ⟨fun _ ↦ t, continuous_const⟩
  have hnat := congr_arg (fun g ↦ lcEvalL g PUnit.unit)
    (LightCondMod.hom_naturality_apply ℤ f ptHom.op y)
  have hlhs : lcEvalL (f.hom.app ⟨ptL⟩ (Y.obj.map ptHom.op y)) PUnit.unit = 0 := by
    rw [hstar]; rfl
  exact hnat.symm.trans hlhs

private def constIntPt (r : ℤ) : lightDiscreteInt.obj.obj ⟨ptL⟩ :=
  (discreteIntSecEquiv ptL).symm (LocallyConstant.const ptL r)

private def singlePtSec {I : Type} [DecidableEq I] (i : I) :
    (lightPiDiscreteInt I).obj.obj ⟨ptL⟩ :=
  piLightSec ptL (fun j ↦ constIntPt (if j = i then (1 : ℤ) else 0))

private lemma singlePtSec_pi {I : Type} [DecidableEq I] (i j : I) :
    discreteIntSecEquiv ptL ((prodIntProj j).hom.app ⟨ptL⟩ (singlePtSec i)) PUnit.unit =
      if j = i then (1 : ℤ) else 0 := by
  dsimp only [singlePtSec, constIntPt]
  rw [piLightSec_pi, AddEquiv.apply_symm_apply]
  rfl

private lemma singlePtSec_sum_smul {I : Type} [DecidableEq I] {M : Type*} [AddCommGroup M]
    (s : Finset I) (m : I → M) (i : I) :
    ∑ j ∈ s,
        discreteIntSecEquiv ptL ((prodIntProj j).hom.app ⟨ptL⟩ (singlePtSec i)) PUnit.unit • m j =
      if i ∈ s then m i else 0 := by
  by_cases hi : i ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, Finset.sum_eq_single i]
    · rw [singlePtSec_pi, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]
    · intro j _ hji; rw [singlePtSec_pi, ite_eq_right_iff.mpr fun h ↦ absurd h hji, zero_smul]
    · exact fun h ↦ absurd hi h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      rw [singlePtSec_pi, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_smul]

private lemma hom_lightProdInt_finSupp {I : Type} [Countable I] [DecidableEq I]
    {M : ModuleCat.{0} ℤ} (φ : lightPiDiscreteInt I ⟶ lightDiscrete M) :
    (Function.support (fun i ↦ lcEvalL (φ.hom.app ⟨ptL⟩ (singlePtSec i)) PUnit.unit)).Finite := by
  obtain ⟨F, m, hm⟩ := hom_lightProdInt_discrete_eq_sum_finset M φ
  refine F.finite_toSet.subset fun i hi ↦ ?_
  by_contra hiF
  have hiF' : i ∉ F := hiF
  have h0 : lcEvalL (φ.hom.app ⟨ptL⟩ (singlePtSec i)) PUnit.unit =
      ∑ j ∈ F,
        discreteIntSecEquiv ptL ((prodIntProj j).hom.app ⟨ptL⟩ (singlePtSec i)) PUnit.unit • m j :=
    hm (singlePtSec i)
  rw [singlePtSec_sum_smul, ite_eq_right_iff.mpr fun h ↦ absurd h hiF'] at h0
  exact hi h0

private lemma lightDiscreteMap_app_apply {M N : ModuleCat.{0} ℤ} (g : M ⟶ N)
    (T : LightProfinite.{0}) (r : (lightDiscrete M).obj.obj ⟨T⟩) (t : T) :
    lcEvalL (((LightCondMod.LocallyConstant.functor ℤ).map g).hom.app ⟨T⟩ r) t =
      g (lcEvalL r t) :=
  rfl

private def lightDiscreteSpanHom (M : ModuleCat.{0} ℤ) (m : M) :
    lightDiscreteInt ⟶ lightDiscrete M :=
  eqToHom lightDiscreteInt_def ≫
    (LightCondMod.LocallyConstant.functor ℤ).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M m))

private lemma lightDiscreteSpanHom_app_apply (M : ModuleCat.{0} ℤ) (m : M)
    (T : LightProfinite.{0}) (r : lightDiscreteInt.obj.obj ⟨T⟩) (t : T) :
    lcEvalL ((lightDiscreteSpanHom M m).hom.app ⟨T⟩ r) t = discreteIntSecEquiv T r t • m := by
  rw [lightDiscreteSpanHom]
  have hmap := lightDiscreteMap_app_apply
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M m)) T (discreteIntSecEquiv T r) t
  change lcEvalL (((LightCondMod.LocallyConstant.functor ℤ).map
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M m))).hom.app ⟨T⟩
      (discreteIntSecEquiv T r)) t = _
  rw [hmap]
  change (LinearMap.toSpanSingleton ℤ M m) (discreteIntSecEquiv T r t) =
    discreteIntSecEquiv T r t • m
  rw [LinearMap.toSpanSingleton_apply]
  simpa using Int.cast_smul_eq_zsmul ℤ (discreteIntSecEquiv T r t) m

private lemma lightDiscrete_eval_sum {Y : LightCondAb} {M : ModuleCat.{0} ℤ} {ι : Type*}
    (s : Finset ι) (g : ι → (Y ⟶ lightDiscrete M)) (T : LightProfinite.{0})
    (y : Y.obj.obj ⟨T⟩) (t : T) :
    lcEvalL ((∑ i ∈ s, g i).hom.app ⟨T⟩ y) t = ∑ i ∈ s, lcEvalL ((g i).hom.app ⟨T⟩ y) t := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : ((g a + ∑ i ∈ s, g i).hom.app ⟨T⟩ y) =
        (g a).hom.app ⟨T⟩ y + (∑ i ∈ s, g i).hom.app ⟨T⟩ y := rfl
    rw [hadd]
    exact (LocallyConstant.add_apply _ _ t).trans (congrArg _ ih)

/-- Additive equivalence `Hom(∏_I ℤ_disc, M_disc) ≃+ (I →₀ M)` in `LightCondAb` for every
countable index type `I` and `ℤ`-module `M`. -/
def homLightProdIntDiscreteEquiv (I : Type) [Countable I] (M : ModuleCat.{0} ℤ) :
    (lightPiDiscreteInt I ⟶ lightDiscrete M) ≃+ (I →₀ M) := by
  classical
  refine
    { toFun := fun φ ↦
        Finsupp.ofSupportFinite
          (fun i ↦ lcEvalL (φ.hom.app ⟨ptL⟩ (singlePtSec i)) PUnit.unit)
          (hom_lightProdInt_finSupp φ)
      invFun := fun f ↦
        ∑ i ∈ f.support, prodIntProj i ≫ lightDiscreteSpanHom M (f i)
      map_add' := fun φ₁ φ₂ ↦ by
        ext i; simp only [Finsupp.ofSupportFinite_coe, Finsupp.coe_add, Pi.add_apply]; rfl
      left_inv := fun φ ↦ by
        let fφ := Finsupp.ofSupportFinite
          (fun j ↦ lcEvalL (φ.hom.app ⟨ptL⟩ (singlePtSec j)) PUnit.unit)
          (hom_lightProdInt_finSupp φ)
        have hdiff : φ - ∑ i ∈ fφ.support, prodIntProj i ≫ lightDiscreteSpanHom M (fφ i) = 0 := by
          apply hom_to_lightDiscrete_eq_zero_of_star; ext x; apply lcEvalL_ext; intro ⟨⟩
          obtain ⟨F, m, hm⟩ := hom_lightProdInt_discrete_eq_sum_finset M φ
          have hm_eval (i : I) : fφ i = if i ∈ F then m i else 0 := by
            have h1 : lcEvalL (φ.hom.app ⟨ptL⟩ (singlePtSec i)) PUnit.unit = ∑ j ∈ F,
                discreteIntSecEquiv ptL ((prodIntProj j).hom.app ⟨ptL⟩ (singlePtSec i)) PUnit.unit •
                  m j :=
              hm (singlePtSec i)
            simpa [fφ, Finsupp.ofSupportFinite_coe, singlePtSec_sum_smul] using h1
          have hsub : ((φ - ∑ i ∈ fφ.support,
              prodIntProj i ≫ lightDiscreteSpanHom M (fφ i)).hom.app ⟨ptL⟩ x) =
              φ.hom.app ⟨ptL⟩ x - (∑ i ∈ fφ.support,
                prodIntProj i ≫ lightDiscreteSpanHom M (fφ i)).hom.app ⟨ptL⟩ x := rfl
          rw [hsub]
          change lcEvalL (φ.hom.app ⟨ptL⟩ x) PUnit.unit -
              lcEvalL ((∑ i ∈ fφ.support,
                prodIntProj i ≫ lightDiscreteSpanHom M (fφ i)).hom.app ⟨ptL⟩ x)
                PUnit.unit = 0
          have hx : lcEvalL (φ.hom.app ⟨ptL⟩ x) PUnit.unit =
              ∑ i ∈ F,
                discreteIntSecEquiv ptL ((prodIntProj i).hom.app ⟨ptL⟩ x) PUnit.unit • m i :=
            hm x
          rw [hx, lightDiscrete_eval_sum]
          have hU₁ :
              (∑ i ∈ F,
                discreteIntSecEquiv ptL ((prodIntProj i).hom.app ⟨ptL⟩ x) PUnit.unit • m i) =
              ∑ i ∈ F ∪ fφ.support,
                discreteIntSecEquiv ptL ((prodIntProj i).hom.app ⟨ptL⟩ x) PUnit.unit • fφ i := by
            rw [← Finset.sum_subset Finset.subset_union_left]
            · exact Finset.sum_congr rfl fun i hi ↦ by simp [hm_eval i, hi]
            · intro i _ hiF; rw [hm_eval i, ite_eq_right_iff.mpr fun h ↦ absurd h hiF]
              exact zsmul_zero _
          have hU₂ :
              (∑ i ∈ fφ.support, lcEvalL ((prodIntProj i ≫
                lightDiscreteSpanHom M (fφ i)).hom.app ⟨ptL⟩ x) PUnit.unit) =
              ∑ i ∈ F ∪ fφ.support,
                discreteIntSecEquiv ptL ((prodIntProj i).hom.app ⟨ptL⟩ x) PUnit.unit • fφ i := by
            rw [← Finset.sum_subset Finset.subset_union_right]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              change lcEvalL ((lightDiscreteSpanHom M (fφ i)).hom.app ⟨ptL⟩
                ((prodIntProj i).hom.app ⟨ptL⟩ x)) PUnit.unit = _
              rw [lightDiscreteSpanHom_app_apply]
            · intro i _ hiS; rw [Finsupp.notMem_support_iff.mp hiS]; exact zsmul_zero _
          rw [hU₁, hU₂, sub_self]
        exact (sub_eq_zero.mp hdiff).symm
      right_inv := fun f ↦ by
        ext i; simp only [Finsupp.ofSupportFinite_coe]; rw [lightDiscrete_eval_sum]
        have hterm (j : I) :
            lcEvalL ((prodIntProj j ≫ lightDiscreteSpanHom M (f j)).hom.app ⟨ptL⟩
              (singlePtSec i)) PUnit.unit =
            discreteIntSecEquiv ptL
              ((prodIntProj j).hom.app ⟨ptL⟩ (singlePtSec i)) PUnit.unit • f j := by
          change lcEvalL ((lightDiscreteSpanHom M (f j)).hom.app ⟨ptL⟩
            ((prodIntProj j).hom.app ⟨ptL⟩ (singlePtSec i))) PUnit.unit = _
          rw [lightDiscreteSpanHom_app_apply]
        simp_rw [hterm, singlePtSec_sum_smul]
        by_cases hif : i ∈ f.support
        · simp [hif]
        · simp [hif, (Finsupp.notMem_support_iff.mp hif).symm] }

@[simp] theorem homLightProdIntDiscreteEquiv_symm_single {I : Type} [Countable I]
    (M : ModuleCat.{0} ℤ) (i : I) (m : M) :
    (homLightProdIntDiscreteEquiv I M).symm (Finsupp.single i m) =
      Pi.π (fun _ : I ↦ lightDiscreteInt) i ≫ eqToHom lightDiscreteInt_def ≫
        (LightCondMod.LocallyConstant.functor ℤ).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M m)) := by
  classical
  change ∑ j ∈ (Finsupp.single i m).support, prodIntProj j ≫ lightDiscreteSpanHom M
      ((Finsupp.single i m) j) =
    prodIntProj i ≫ lightDiscreteSpanHom M m
  by_cases hm : m = 0
  · subst hm
    simp only [Finsupp.single_zero, Finsupp.support_zero, Finset.sum_empty]
    symm
    apply hom_to_lightDiscrete_eq_zero_of_star
    ext x
    apply lcEvalL_ext
    intro ⟨⟩
    change lcEvalL ((lightDiscreteSpanHom M 0).hom.app ⟨ptL⟩
      ((prodIntProj i).hom.app ⟨ptL⟩ x)) PUnit.unit = 0
    rw [lightDiscreteSpanHom_app_apply]
    exact zsmul_zero _
  · rw [Finsupp.support_single i hm, Finset.sum_singleton, Finsupp.single_eq_same]

@[simp] theorem homLightProdIntDiscreteEquiv_pi {I : Type} [Countable I] (i : I) :
    homLightProdIntDiscreteEquiv I (ModuleCat.of ℤ ℤ)
      (Pi.π (fun _ : I ↦ lightDiscreteInt) i ≫ eqToHom lightDiscreteInt_def) =
      Finsupp.single i (1 : ℤ) := by
  classical
  ext j
  change discreteIntSecEquiv ptL ((prodIntProj i).hom.app ⟨ptL⟩ (singlePtSec j)) PUnit.unit = _
  rw [singlePtSec_pi, Finsupp.single_apply]

@[simp] theorem homLightProdIntDiscreteEquiv_comp_right {I : Type} [Countable I]
    {M N : ModuleCat.{0} ℤ} (φ : lightPiDiscreteInt I ⟶ lightDiscrete M) (g : M ⟶ N) :
    homLightProdIntDiscreteEquiv I N (φ ≫ (LightCondMod.LocallyConstant.functor ℤ).map g) =
      (homLightProdIntDiscreteEquiv I M φ).mapRange g.hom (map_zero g.hom) := by
  classical
  ext i
  rw [Finsupp.mapRange_apply]
  change lcEvalL (((LightCondMod.LocallyConstant.functor ℤ).map g).hom.app ⟨ptL⟩
    (φ.hom.app ⟨ptL⟩ (singlePtSec i))) PUnit.unit = _
  rw [lightDiscreteMap_app_apply]
  rfl

theorem homLightProdIntDiscreteEquiv_apply_single {I : Type} [Countable I]
    (M : ModuleCat.{0} ℤ) (i : I) (m : M) :
    homLightProdIntDiscreteEquiv I M
      (Pi.π (fun _ : I ↦ lightDiscreteInt) i ≫ eqToHom lightDiscreteInt_def ≫
        (LightCondMod.LocallyConstant.functor ℤ).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M m))) =
      Finsupp.single i m :=
  (congrArg (homLightProdIntDiscreteEquiv I M)
    (homLightProdIntDiscreteEquiv_symm_single M i m)).symm.trans
    ((homLightProdIntDiscreteEquiv I M).apply_symm_apply (Finsupp.single i m))

theorem homLightProdIntDiscreteEquiv_app_unit {I : Type} [Countable I]
    (M : ModuleCat.{0} ℤ) (φ : lightPiDiscreteInt I ⟶ lightDiscrete M)
    (x : (lightPiDiscreteInt I).obj.obj ⟨LightProfinite.of PUnit⟩) :
    (let f : LocallyConstant (LightProfinite.of PUnit) M :=
      φ.hom.app ⟨LightProfinite.of PUnit⟩ x
     f PUnit.unit) =
      (homLightProdIntDiscreteEquiv I M φ).sum fun i m ↦
        (let r : LocallyConstant (LightProfinite.of PUnit) ℤ :=
          (eqToHom lightDiscreteInt_def).hom.app ⟨LightProfinite.of PUnit⟩
            ((Pi.π (fun _ : I ↦ lightDiscreteInt) i).hom.app ⟨LightProfinite.of PUnit⟩ x)
         r PUnit.unit) • m := by
  classical
  have hφ : φ = ∑ i ∈ (homLightProdIntDiscreteEquiv I M φ).support,
      prodIntProj i ≫ lightDiscreteSpanHom M (homLightProdIntDiscreteEquiv I M φ i) := by
    simpa [homLightProdIntDiscreteEquiv] using
      ((homLightProdIntDiscreteEquiv I M).symm_apply_apply φ).symm
  conv_lhs => rw [hφ]
  change lcEvalL ((∑ i ∈ (homLightProdIntDiscreteEquiv I M φ).support,
      prodIntProj i ≫ lightDiscreteSpanHom M (homLightProdIntDiscreteEquiv I M φ i)).hom.app
    ⟨ptL⟩ x) PUnit.unit = _
  rw [lightDiscrete_eval_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change lcEvalL ((lightDiscreteSpanHom M (homLightProdIntDiscreteEquiv I M φ i)).hom.app
    ⟨ptL⟩ ((prodIntProj i).hom.app ⟨ptL⟩ x)) PUnit.unit = _
  rw [lightDiscreteSpanHom_app_apply]
  rfl

private def locallyConstantProdEquiv (S T : LightProfinite.{0}) (M : Type) [AddCommGroup M] :
    LocallyConstant (LightProfinite.of (S × T)) M ≃+ LocallyConstant T (LocallyConstant S M) where
  toFun f :=
    { toFun := fun t ↦
        { toFun := fun s ↦ f (s, t)
          isLocallyConstant :=
            f.isLocallyConstant.comp_continuous (continuous_id.prodMk continuous_const) }
      isLocallyConstant := by
        rw [IsLocallyConstant.iff_exists_open]
        intro t₀
        have hopen (s : S) : ∃ U : Set S, ∃ V : Set T,
            IsOpen U ∧ IsOpen V ∧ s ∈ U ∧ t₀ ∈ V ∧
              ∀ s' ∈ U, ∀ t' ∈ V, f (s', t') = f (s, t₀) := by
          have ho := f.isLocallyConstant.isOpen_fiber (f (s, t₀))
          rw [isOpen_prod_iff] at ho
          obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ := ho s t₀ rfl
          exact ⟨U, V, hU, hV, hsU, htV, fun s' hs' t' ht' ↦ hUV (Set.mk_mem_prod hs' ht')⟩
        choose U V hUo hVo hsU htV hUV using hopen
        obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover U hUo fun s _ ↦
          Set.mem_iUnion.mpr ⟨s, hsU s⟩
        let V₀ : Set T := ⋂ s ∈ K, V s
        refine ⟨V₀, isOpen_biInter_finset fun s _ ↦ hVo s, Set.mem_iInter₂.mpr fun s _ ↦ htV s,
          fun t ht ↦ ?_⟩
        ext s
        obtain ⟨r, hrK, hsr⟩ := Set.mem_iUnion₂.mp (hK (Set.mem_univ s))
        exact (hUV r s hsr t (Set.mem_iInter₂.mp ht r hrK)).trans
          (hUV r s hsr t₀ (htV r)).symm }
  invFun g :=
    { toFun := fun p ↦ g p.2 p.1
      isLocallyConstant := by
        rw [IsLocallyConstant.iff_exists_open]
        rintro ⟨s₀, t₀⟩
        obtain ⟨V, hVo, htV, hV⟩ := g.isLocallyConstant.exists_open t₀
        obtain ⟨U, hUo, hsU, hU⟩ := (g t₀).isLocallyConstant.exists_open s₀
        refine ⟨U ×ˢ V, hUo.prod hVo, Set.mk_mem_prod hsU htV, ?_⟩
        rintro ⟨s, t⟩ ⟨hs, ht⟩
        have hg : g t = g t₀ := hV t ht
        have hg' : g t s = g t₀ s := congrArg (fun k : LocallyConstant S M ↦ k s) hg
        exact hg'.trans (hU s hs) }
  map_add' _ _ := rfl
  left_inv f := LocallyConstant.ext fun _ ↦ rfl
  right_inv g := LocallyConstant.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl

private lemma tensorLeft_additive' (Y : LightCondAb) : (tensorLeft Y).Additive := by
  have : HasFiniteBiproducts LightCondAb := Abelian.hasFiniteBiproducts
  have : PreservesFiniteColimits (tensorLeft Y) := inferInstance
  have : PreservesBinaryBiproducts (tensorLeft Y) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft Y)
  have : (tensorLeft Y).PreservesZeroMorphisms := by
    constructor
    intro A B
    have hinit : IsInitial (Y ⊗ (0 : LightCondAb)) :=
      IsInitial.ofUniqueHom
        (fun Z ↦ MonoidalClosed.uncurry (0 : (0 : LightCondAb) ⟶ (ihom Y).obj Z))
        (fun Z m ↦ by
          apply MonoidalClosed.curry_injective
          exact (Limits.isZero_zero _).eq_of_src _ _)
    have h0B : (tensorLeft Y).map (0 : (0 : LightCondAb) ⟶ B) = 0 := hinit.hom_ext _ _
    have hfac : (0 : A ⟶ B) = (0 : A ⟶ (0 : LightCondAb)) ≫ (0 : 0 ⟶ B) := by simp
    rw [hfac, Functor.map_comp, h0B, comp_zero]
  exact Functor.additive_of_preservesBinaryBiproducts (tensorLeft Y)

private def monoidalClosedUncurryAddEquiv (A X Y : LightCondAb) :
    (X ⟶ (ihom A).obj Y) ≃+ (A ⊗ X ⟶ Y) where
  toEquiv := ((ihom.adjunction A).homEquiv X Y).symm
  map_add' f g := by
    have : (tensorLeft A).Additive := tensorLeft_additive' A
    change (tensorLeft A).map (f + g) ≫ (ihom.adjunction A).counit.app Y =
      ((tensorLeft A).map f ≫ (ihom.adjunction A).counit.app Y) +
        ((tensorLeft A).map g ≫ (ihom.adjunction A).counit.app Y)
    rw [(tensorLeft A).map_add, Preadditive.add_comp]

private def precompIsoAddEquiv {X₁ X₂ Y : LightCondAb} (e : X₁ ≅ X₂) :
    (X₂ ⟶ Y) ≃+ (X₁ ⟶ Y) where
  toFun f := e.hom ≫ f
  invFun g := e.inv ≫ g
  left_inv f := by simp
  right_inv g := by simp
  map_add' _ _ := by simp

private def postcompIsoAddEquiv {X Y₁ Y₂ : LightCondAb} (e : Y₁ ≅ Y₂) :
    (X ⟶ Y₁) ≃+ (X ⟶ Y₂) where
  toFun f := f ≫ e.hom
  invFun g := g ≫ e.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' _ _ := by simp

private lemma uncurry_comp_pre' {A B X M : LightCondAb} (u : A ⟶ B)
    (g : X ⟶ (ihom B).obj M) :
    MonoidalClosed.uncurry (g ≫ (MonoidalClosed.pre u).app M) =
      (u ▷ X) ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre]
  simp only [MonoidalClosed.uncurry_eq]
  rw [← MonoidalCategory.whisker_exchange_assoc]

private def moduleIsoOfAddEquiv {A B : ModuleCat.{0} ℤ} (e : A ≃+ B) : A ≅ B :=
  e.toIntLinearEquiv.toModuleIso

private def sheafIsoOfComponents {F G : LightCondAb}
    (app : ∀ T : LightProfinite.{0}ᵒᵖ, F.obj.obj T ≅ G.obj.obj T)
    (nat : ∀ {T₂ T₁ : LightProfinite.{0}ᵒᵖ} (φ : T₂ ⟶ T₁),
      F.obj.map φ ≫ (app T₁).hom = (app T₂).hom ≫ G.obj.map φ) : F ≅ G where
  hom := ⟨{ app := fun T ↦ (app T).hom, naturality := @nat }⟩
  inv := ⟨{
    app := fun T ↦ (app T).inv
    naturality := fun {T₂ T₁} φ ↦ by
      rw [Iso.comp_inv_eq, Category.assoc, nat, Iso.inv_hom_id_assoc] }⟩
  hom_inv_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun T ↦ (app T).hom_inv_id
  inv_hom_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun T ↦ (app T).inv_hom_id

private lemma moduleIsoOfAddEquiv_nat {F G : LightCondAb}
    (sec : ∀ T : LightProfinite.{0}, F.obj.obj ⟨T⟩ ≃+ G.obj.obj ⟨T⟩)
    (hnat : ∀ {T₁ T₂ : LightProfinite.{0}} (φ : T₁ ⟶ T₂) (x : F.obj.obj ⟨T₂⟩),
      sec T₁ (F.obj.map φ.op x) = G.obj.map φ.op (sec T₂ x))
    {T₂ T₁ : LightProfinite.{0}ᵒᵖ} (φ : T₂ ⟶ T₁) :
    F.obj.map φ ≫ (moduleIsoOfAddEquiv (sec T₁.unop)).hom =
      (moduleIsoOfAddEquiv (sec T₂.unop)).hom ≫ G.obj.map φ := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  simpa [ModuleCat.hom_comp, moduleIsoOfAddEquiv] using hnat φ.unop x

private def ihomFreeSecAddEquiv (S T : LightProfinite.{0}) (M : ModuleCat.{0} ℤ) :
    ((ihom ((LightCondensed.free ℤ).obj S.toCondensed)).obj (lightDiscrete M)).obj.obj ⟨T⟩ ≃+
      (lightDiscrete (ModuleCat.of ℤ (LocallyConstant S M))).obj.obj ⟨T⟩ :=
  let F_S := (LightCondensed.free ℤ).obj S.toCondensed
  (freeLightAddEquiv T ((ihom F_S).obj (lightDiscrete M))).symm.trans <|
    (monoidalClosedUncurryAddEquiv F_S ((LightCondensed.free ℤ).obj T.toCondensed)
      (lightDiscrete M)).trans <|
    (precompIsoAddEquiv (freeTensorIso' S T)).symm.trans <|
    (freeLightAddEquiv (LightProfinite.of (S × T)) (lightDiscrete M)).trans
      (locallyConstantProdEquiv S T M)

private lemma freeTensorIso'_inv_natural_left {X X' Y : LightProfinite.{0}} (f : X ⟶ X') :
    (freeTensorIso' X Y).inv ≫ ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map f) ▷
      (LightCondensed.free ℤ).obj Y.toCondensed) =
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map
          (ConcreteCategory.ofHom
            ⟨Prod.map f id, f.hom.hom.continuous.prodMap continuous_id⟩)) ≫
        (freeTensorIso' X' Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact freeTensorIso'_natural_left f

private lemma freeTensorIso'_inv_natural_right {X Y Y' : LightProfinite.{0}} (g : Y ⟶ Y') :
    (freeTensorIso' X Y).inv ≫ ((LightCondensed.free ℤ).obj X.toCondensed ◁
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map g)) =
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map
          (ConcreteCategory.ofHom
            ⟨Prod.map id g, continuous_id.prodMap g.hom.hom.continuous⟩)) ≫
        (freeTensorIso' X Y').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact freeTensorIso'_natural_right g

private lemma ihomFreeSecAddEquiv_apply (S T : LightProfinite.{0}) (M : ModuleCat.{0} ℤ)
    (x : ((ihom ((LightCondensed.free ℤ).obj S.toCondensed)).obj (lightDiscrete M)).obj.obj
      ⟨T⟩) :
    ihomFreeSecAddEquiv S T M x =
      locallyConstantProdEquiv S T M
        (freeLightCondModAdjunctionHomEquiv (LightProfinite.of (S × T)) (lightDiscrete M)
          ((freeTensorIso' S T).inv ≫
            MonoidalClosed.uncurry ((freeLightCondModAdjunctionHomEquiv T _).symm x))) :=
  rfl

private lemma ihomFreeSecAddEquiv_natural (S : LightProfinite.{0}) {T₁ T₂ : LightProfinite.{0}}
    (φ : T₁ ⟶ T₂) (M : ModuleCat.{0} ℤ)
    (x : ((ihom ((LightCondensed.free ℤ).obj S.toCondensed)).obj (lightDiscrete M)).obj.obj
      ⟨T₂⟩) :
    ihomFreeSecAddEquiv S T₁ M
        (((ihom ((LightCondensed.free ℤ).obj S.toCondensed)).obj (lightDiscrete M)).obj.map
          φ.op x) =
      (lightDiscrete (ModuleCat.of ℤ (LocallyConstant S M))).obj.map φ.op
        (ihomFreeSecAddEquiv S T₂ M x) := by
  rw [ihomFreeSecAddEquiv_apply, ihomFreeSecAddEquiv_apply,
    ← freeLight_symm_comp_left φ ((ihom _).obj (lightDiscrete M)) x,
    MonoidalClosed.uncurry_natural_left, ← Category.assoc, freeTensorIso'_inv_natural_right φ,
    Category.assoc, freeLightCondModAdjunctionHomEquiv_comp_left]
  exact LocallyConstant.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl

/-- Internal hom `ihom(ℤ[S], M_disc)` is canonically isomorphic to `LocallyConstant(S, M)_disc`. -/
def ihomFreeLightDiscreteIso (S : LightProfinite.{0}) (M : ModuleCat.{0} ℤ) :
    (ihom ((LightCondensed.free ℤ).obj S.toCondensed)).obj (lightDiscrete M) ≅
      lightDiscrete (ModuleCat.of ℤ (LocallyConstant S M)) :=
  sheafIsoOfComponents (fun T ↦ moduleIsoOfAddEquiv (ihomFreeSecAddEquiv S T.unop M))
    (moduleIsoOfAddEquiv_nat (fun T ↦ ihomFreeSecAddEquiv S T M)
      (fun φ x ↦ ihomFreeSecAddEquiv_natural S φ M x))

private def lcComapHom {S₁ S₂ : LightProfinite.{0}} (g : S₁ ⟶ S₂) (M : ModuleCat.{0} ℤ) :
    ModuleCat.of ℤ (LocallyConstant S₂ M) ⟶ ModuleCat.of ℤ (LocallyConstant S₁ M) :=
  ModuleCat.ofHom
    { toFun := fun f ↦ f.comap g.hom.hom
      map_add' := fun _ _ ↦ LocallyConstant.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LocallyConstant.ext fun _ ↦ rfl }

private lemma ihomFreeLightDiscreteIso_natural {S₁ S₂ : LightProfinite.{0}} (g : S₁ ⟶ S₂)
    (M : ModuleCat.{0} ℤ) :
    (MonoidalClosed.pre ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map g))).app
        (lightDiscrete M) ≫ (ihomFreeLightDiscreteIso S₁ M).hom =
      (ihomFreeLightDiscreteIso S₂ M).hom ≫
        (LightCondMod.LocallyConstant.functor ℤ).map (lcComapHom g M) := by
  apply Sheaf.hom_ext
  ext ⟨T⟩ x
  have hcomp :
      ihomFreeSecAddEquiv S₁ T M
          (((MonoidalClosed.pre ((LightCondensed.free ℤ).map
            (lightProfiniteToLightCondSet.map g))).app (lightDiscrete M)).hom.app ⟨T⟩ x) =
        ((LightCondMod.LocallyConstant.functor ℤ).map (lcComapHom g M)).hom.app ⟨T⟩
          (ihomFreeSecAddEquiv S₂ T M x) := by
    let inner₂ := freeLightCondModAdjunctionHomEquiv (LightProfinite.of (S₂ × T)) (lightDiscrete M)
      ((freeTensorIso' S₂ T).inv ≫ MonoidalClosed.uncurry ((freeLightCondModAdjunctionHomEquiv T
        ((ihom ((LightCondensed.free ℤ).obj S₂.toCondensed)).obj (lightDiscrete M))).symm x))
    let inner₁ := freeLightCondModAdjunctionHomEquiv (LightProfinite.of (S₁ × T)) (lightDiscrete M)
      ((freeTensorIso' S₁ T).inv ≫ MonoidalClosed.uncurry ((freeLightCondModAdjunctionHomEquiv T
        ((ihom ((LightCondensed.free ℤ).obj S₁.toCondensed)).obj (lightDiscrete M))).symm
          (((MonoidalClosed.pre ((LightCondensed.free ℤ).map
            (lightProfiniteToLightCondSet.map g))).app (lightDiscrete M)).hom.app ⟨T⟩ x)))
    have hinner :
        inner₁ = (lightDiscrete M).obj.map (ConcreteCategory.ofHom
          ⟨Prod.map g id, g.hom.hom.continuous.prodMap continuous_id⟩).op inner₂ := by
      dsimp only [inner₁, inner₂]
      rw [← freeLight_symm_comp_right T x ((MonoidalClosed.pre _).app (lightDiscrete M)),
        uncurry_comp_pre', ← Category.assoc, freeTensorIso'_inv_natural_left g, Category.assoc,
        freeLightCondModAdjunctionHomEquiv_comp_left]
      rfl
    rw [ihomFreeSecAddEquiv_apply, ihomFreeSecAddEquiv_apply]
    change locallyConstantProdEquiv S₁ T M inner₁ =
      ((LightCondMod.LocallyConstant.functor ℤ).map (lcComapHom g M)).hom.app ⟨T⟩
        (locallyConstantProdEquiv S₂ T M inner₂)
    rw [hinner]
    apply LocallyConstant.ext; intro t; apply LocallyConstant.ext; intro s
    have hmap := congrArg (fun h : LocallyConstant S₁ M ↦ h s)
      (lightDiscreteMap_app_apply (lcComapHom g M) T (locallyConstantProdEquiv S₂ T M inner₂) t)
    dsimp only [lcEvalL, lcComapHom, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
      LocallyConstant.coe_comap, Function.comp_apply] at hmap
    change ((locallyConstantProdEquiv S₂ T M inner₂) t) (g.hom.hom s) = _
    exact hmap.symm
  simpa [ihomFreeLightDiscreteIso, sheafIsoOfComponents, moduleIsoOfAddEquiv,
    ModuleCat.hom_comp] using hcomp

private lemma lc_finsupp_coord_finite {I : Type} {S : LightProfinite.{0}} {M : Type}
    [AddCommGroup M] (f : LocallyConstant S (I →₀ M)) :
    (Function.support (fun i ↦
      ({ toFun := fun s ↦ f s i
         isLocallyConstant := f.isLocallyConstant.comp (fun v : I →₀ M ↦ v i) } :
        LocallyConstant S M))).Finite := by
  classical
  let vals : Finset (I →₀ M) := f.range_finite.toFinset
  refine (vals.biUnion Finsupp.support).finite_toSet.subset fun i hi ↦ ?_
  by_contra hiF; apply hi; ext s
  have hmem : f s ∈ vals := f.range_finite.mem_toFinset.mpr ⟨s, rfl⟩
  by_contra hne
  exact hiF (Finset.mem_biUnion.mpr ⟨f s, hmem, Finsupp.mem_support_iff.mpr hne⟩)

private lemma finsupp_sum_single_eval {I : Type} {S : LightProfinite.{0}} {M : Type}
    [AddCommGroup M] (g : I →₀ LocallyConstant S M) (s : S) (i : I) :
    (g.sum fun j h ↦ Finsupp.single j (h s)) i = g i s := by
  classical
  rw [Finsupp.sum, Finset.sum_apply']
  by_cases hi : i ∈ g.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
    · exact fun h ↦ absurd hi h
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [Finsupp.single_eq_of_ne (Ne.symm hne)]

private def locallyConstantFinsuppEquiv (I : Type) (S : LightProfinite.{0}) (M : Type)
    [AddCommGroup M] :
    (I →₀ LocallyConstant S M) ≃+ LocallyConstant S (I →₀ M) where
  toFun g :=
    { toFun := fun s ↦ g.sum fun i h ↦ Finsupp.single i (h s)
      isLocallyConstant := by
        rw [IsLocallyConstant.iff_exists_open]
        intro s₀
        have hopen (i : g.support) : ∃ U : Set S,
            IsOpen U ∧ s₀ ∈ U ∧ ∀ s ∈ U, g i.1 s = g i.1 s₀ :=
          (g i.1).isLocallyConstant.exists_open s₀
        choose U hUo hsU hU using hopen
        refine ⟨⋂ i : g.support, U i, isOpen_iInter_of_finite fun i ↦ hUo i,
          Set.mem_iInter.mpr fun i ↦ hsU i, fun s hs ↦ ?_⟩
        rw [Finsupp.sum, Finsupp.sum]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [hU ⟨i, hi⟩ s (Set.mem_iInter.mp hs ⟨i, hi⟩)] }
  invFun f :=
    Finsupp.ofSupportFinite
      (fun i ↦
        { toFun := fun s ↦ f s i
          isLocallyConstant := f.isLocallyConstant.comp (fun v : I →₀ M ↦ v i) })
      (lc_finsupp_coord_finite f)
  map_add' g₁ g₂ := by
    ext s i
    change ((g₁ + g₂).sum fun j h ↦ Finsupp.single j (h s)) i =
      (g₁.sum fun j h ↦ Finsupp.single j (h s)) i +
        (g₂.sum fun j h ↦ Finsupp.single j (h s)) i
    rw [finsupp_sum_single_eval, finsupp_sum_single_eval, finsupp_sum_single_eval]; rfl
  left_inv g := by
    ext i s
    change (g.sum fun j h ↦ Finsupp.single j (h s)) i = g i s
    exact finsupp_sum_single_eval g s i
  right_inv f := by
    ext s i
    change ((Finsupp.ofSupportFinite _ (lc_finsupp_coord_finite f)).sum
      fun j h ↦ Finsupp.single j (h s)) i = f s i
    rw [finsupp_sum_single_eval, Finsupp.ofSupportFinite_coe]; rfl

private def solidInternalHomSecEquiv (I : Type) [Countable I] (M : ModuleCat.{0} ℤ)
    (S : LightProfinite.{0}) :
    ((ihom (lightPiDiscreteInt I)).obj (lightDiscrete M)).obj.obj ⟨S⟩ ≃+
      (lightDiscrete (ModuleCat.of ℤ (I →₀ M))).obj.obj ⟨S⟩ :=
  let P_I := lightPiDiscreteInt I
  let F_S := (LightCondensed.free ℤ).obj S.toCondensed
  (freeLightAddEquiv S ((ihom P_I).obj (lightDiscrete M))).symm.trans <|
    (monoidalClosedUncurryAddEquiv P_I F_S (lightDiscrete M)).trans <|
    (precompIsoAddEquiv (β_ F_S P_I)).trans <|
    (monoidalClosedUncurryAddEquiv F_S P_I (lightDiscrete M)).symm.trans <|
    (postcompIsoAddEquiv (ihomFreeLightDiscreteIso S M)).trans <|
    (homLightProdIntDiscreteEquiv I (ModuleCat.of ℤ (LocallyConstant S M))).trans
      (locallyConstantFinsuppEquiv I S M)

private lemma solidInternalHomSecEquiv_apply (I : Type) [Countable I] (M : ModuleCat.{0} ℤ)
    (S : LightProfinite.{0})
    (x : ((ihom (lightPiDiscreteInt I)).obj (lightDiscrete M)).obj.obj ⟨S⟩) :
    solidInternalHomSecEquiv I M S x =
      locallyConstantFinsuppEquiv I S M
        (homLightProdIntDiscreteEquiv I (ModuleCat.of ℤ (LocallyConstant S M))
          (((ihom.adjunction ((LightCondensed.free ℤ).obj S.toCondensed)).homEquiv
              (lightPiDiscreteInt I) (lightDiscrete M))
            ((β_ ((LightCondensed.free ℤ).obj S.toCondensed) (lightPiDiscreteInt I)).hom ≫
              MonoidalClosed.uncurry ((freeLightCondModAdjunctionHomEquiv S _).symm x)) ≫
            (ihomFreeLightDiscreteIso S M).hom)) :=
  rfl

private lemma solidInternalHomSecEquiv_natural (I : Type) [Countable I] (M : ModuleCat.{0} ℤ)
    {S₁ S₂ : LightProfinite.{0}} (g : S₁ ⟶ S₂)
    (x : ((ihom (lightPiDiscreteInt I)).obj (lightDiscrete M)).obj.obj ⟨S₂⟩) :
    solidInternalHomSecEquiv I M S₁
        (((ihom (lightPiDiscreteInt I)).obj (lightDiscrete M)).obj.map g.op x) =
      (lightDiscrete (ModuleCat.of ℤ (I →₀ M))).obj.map g.op
        (solidInternalHomSecEquiv I M S₂ x) := by
  classical
  let P_I := lightPiDiscreteInt I
  let F₁ := (LightCondensed.free ℤ).obj S₁.toCondensed
  let F₂ := (LightCondensed.free ℤ).obj S₂.toCondensed
  let freeG : F₁ ⟶ F₂ := (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map g)
  let h₂ : P_I ⟶ (ihom F₂).obj (lightDiscrete M) :=
    ((ihom.adjunction F₂).homEquiv P_I (lightDiscrete M))
      ((β_ F₂ P_I).hom ≫
        MonoidalClosed.uncurry
          ((freeLightCondModAdjunctionHomEquiv S₂ ((ihom P_I).obj (lightDiscrete M))).symm x))
  have hcurry :
      ((ihom.adjunction F₁).homEquiv P_I (lightDiscrete M))
          ((β_ F₁ P_I).hom ≫
            MonoidalClosed.uncurry
              ((freeLightCondModAdjunctionHomEquiv S₁ ((ihom P_I).obj (lightDiscrete M))).symm
                (((ihom P_I).obj (lightDiscrete M)).obj.map g.op x))) =
        h₂ ≫ (MonoidalClosed.pre freeG).app (lightDiscrete M) := by
    apply ((ihom.adjunction F₁).homEquiv P_I (lightDiscrete M)).symm.injective
    rw [Equiv.symm_apply_apply]
    change _ = MonoidalClosed.uncurry (h₂ ≫ (MonoidalClosed.pre freeG).app (lightDiscrete M))
    rw [uncurry_comp_pre',
      ← freeLight_symm_comp_left g ((ihom P_I).obj (lightDiscrete M)) x,
      MonoidalClosed.uncurry_natural_left, ← Category.assoc,
      ← BraidedCategory.braiding_naturality_left, Category.assoc]
    congr 1
    exact ((ihom.adjunction F₂).homEquiv P_I (lightDiscrete M)).symm_apply_apply _ |>.symm
  have hcomp :
      solidInternalHomSecEquiv I M S₁
          (((ihom P_I).obj (lightDiscrete M)).obj.map g.op x) =
        locallyConstantFinsuppEquiv I S₁ M
          (homLightProdIntDiscreteEquiv I (ModuleCat.of ℤ (LocallyConstant S₁ M))
            ((h₂ ≫ (ihomFreeLightDiscreteIso S₂ M).hom) ≫
              (LightCondMod.LocallyConstant.functor ℤ).map (lcComapHom g M))) := by
    rw [solidInternalHomSecEquiv_apply, hcurry, Category.assoc, ihomFreeLightDiscreteIso_natural,
      ← Category.assoc]
  rw [hcomp]
  apply LocallyConstant.ext; intro s; ext i
  let a₂ := homLightProdIntDiscreteEquiv I _ (h₂ ≫ (ihomFreeLightDiscreteIso S₂ M).hom)
  change ((homLightProdIntDiscreteEquiv I _
      ((h₂ ≫ (ihomFreeLightDiscreteIso S₂ M).hom) ≫
        (LightCondMod.LocallyConstant.functor ℤ).map (lcComapHom g M))).sum
      fun j h ↦ Finsupp.single j (h s)) i =
    ((locallyConstantFinsuppEquiv I S₂ M a₂).comap g.hom.hom) s i
  rw [finsupp_sum_single_eval, homLightProdIntDiscreteEquiv_comp_right, Finsupp.mapRange_apply]
  dsimp only [lcComapHom, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LocallyConstant.coe_comap, Function.comp_apply, LocallyConstant.coe_comap,
    Function.comp_apply]
  exact (finsupp_sum_single_eval a₂ (g s) i).symm

end InternalHomDuality

end

end Condensed.SixFuncSolidMeasures

namespace PaperLib.Condensed.Solid

open Condensed.NuclearLiquidSolid Condensed.SixFuncSolidMeasures

noncomputable section

/-- **Internal Hom Duality**: for every countable index type `I` and `ℤ`-module `M`,
`ihom(∏_I ℤ_disc, M_disc) ≅ (⨁_I M)_disc` in `LightCondAb`. -/
def solidInternalHomProdToDiscreteDirectSumIso (I : Type) [Countable I]
    (M : ModuleCat.{0} ℤ) :
    (ihom (lightPiDiscreteInt I)).obj (lightDiscrete M) ≅
      lightDiscrete (ModuleCat.of ℤ (I →₀ M)) :=
  sheafIsoOfComponents (fun S ↦ moduleIsoOfAddEquiv (solidInternalHomSecEquiv I M S.unop))
    (moduleIsoOfAddEquiv_nat (fun S ↦ solidInternalHomSecEquiv I M S)
      (fun g x ↦ solidInternalHomSecEquiv_natural I M g x))

end

end PaperLib.Condensed.Solid
