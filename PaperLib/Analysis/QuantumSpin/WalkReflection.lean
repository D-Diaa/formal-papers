/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantumSpin.LatticeWalks
public import PaperLib.Analysis.QuantumSpin.ReflectionPositivity
public import PaperLib.Analysis.QuantumSpin.TorusLattice

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Walk Reflection Positivity and Odd-Mesh Scaling

Reflection positivity of the nearest-neighbour random-walk Green's function kernel
`QuantumSpin.walkKernel` and odd-mesh lattice subsampling invariance:

* `QuantumSpin.IsReflectionPositiveKernel.of_nonneg_tsum`: constructor for reflection positivity
  from a countable nonnegative `tsum` decomposition.
* `QuantumSpin.isReflectionPositiveKernel_walk`: reflection positivity of `walkKernel d c lam`
  for `0 ≤ c` and `0 ≤ lam < 1` via the middle-crossing walk-splitting bijection.
* `QuantumSpin.isReflectionPositiveKernel_oddScale`,
  `QuantumSpin.isReflectionPositiveKernel_oddScale_walk`: reflection positivity of odd-integer
  subsamplings `z ↦ J ((2 * k + 1 : ℤ) • z)` and scaled random-walk kernels on `(2 * k + 1)⁻¹ ℤ^d`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal

namespace QuantumSpin

/-- Constructor for `IsReflectionPositiveKernel` from a countable nonnegative `tsum`
decomposition on each even torus `2 * m`. -/
theorem IsReflectionPositiveKernel.of_nonneg_tsum {d ℓ : ℕ} {J : (Fin d → ℤ) → ℝ}
    (heven : ∀ z, J (-z) = J z)
    (hflip : ∀ dir z, J (Function.update z dir (-z dir)) = J z)
    (hsumm : Summable J)
    (hrep : ∀ (m : ℕ), ℓ = 2 * m → 0 < m → ∀ (dir : Fin d) (cut : Fin m),
      ∃ (I : Type) (_ : Countable I) (p : I → ℝ) (a : I → ℝ)
        (ψ : I → TorusHalf d m dir cut → ℝ),
        (∀ i, 0 < p i) ∧ Summable p ∧ (∀ i, 0 ≤ a i) ∧
        (∀ x y, Summable (fun i ↦ a i * (ψ i x * ψ i y))) ∧
        (∀ x y, periodicCoupling d (2 * m) J (x.1 - torusReflect dir cut y.1) =
          ∑' i, a i * (ψ i x * ψ i y))) :
    IsReflectionPositiveKernel d ℓ J := by
  refine IsReflectionPositiveKernel.of_integrable_sq heven hflip hsumm
    fun m hℓ hm dir cut ↦ ?_
  obtain ⟨I, _, p, a, ψ, hp_pos, hp_sum, ha_nn, hxy_sum, hxy_eq⟩ := hrep m hℓ hm dir cut
  let : MeasurableSpace I := ⊤
  let μ : Measure I := Measure.sum (fun i : I ↦ ENNReal.ofReal (p i) • Measure.dirac i)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact hp_sum.tsum_ofReal_lt_top⟩
  let φ : I → TorusHalf d m dir cut → ℝ := fun i x ↦ Real.sqrt (a i / p i) * ψ i x
  refine ⟨I, inferInstance, μ, hμ_fin, φ, fun _ _ _ ↦ trivial, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
    refine (hxy_sum x x).congr fun i ↦ ?_
    have hp0 : 0 ≤ p i := (hp_pos i).le
    have hap : 0 ≤ a i / p i := div_nonneg (ha_nn i) hp0
    have hpne : p i ≠ 0 := (hp_pos i).ne'
    rw [ENNReal.toReal_ofReal hp0, Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt hap]
    calc a i * (ψ i x * ψ i x) = p i * (a i / p i) * ψ i x ^ 2 := by
          rw [mul_div_cancel₀ _ hpne]; ring
      _ = p i * (a i / p i * ψ i x ^ 2) := by ring
  · have hsum_norm :
        Summable (fun i : I ↦ (ENNReal.ofReal (p i)).toReal * ‖φ i x * φ i y‖) := by
      refine (hxy_sum x y).abs.congr fun i ↦ ?_
      have hp0 : 0 ≤ p i := (hp_pos i).le
      have hap : 0 ≤ a i / p i := div_nonneg (ha_nn i) hp0
      have hpne : p i ≠ 0 := (hp_pos i).ne'
      rw [ENNReal.toReal_ofReal hp0, Real.norm_eq_abs]
      have hprod : p i * |φ i x * φ i y| = |a i * (ψ i x * ψ i y)| := by
        dsimp only [φ]
        rw [show Real.sqrt (a i / p i) * ψ i x * (Real.sqrt (a i / p i) * ψ i y) =
          (Real.sqrt (a i / p i) * Real.sqrt (a i / p i)) * (ψ i x * ψ i y) by ring,
          Real.mul_self_sqrt hap, abs_mul, abs_of_nonneg hap, ← mul_assoc,
          mul_div_cancel₀ _ hpne]
        conv_lhs => rw [← abs_of_nonneg (ha_nn i)]
        rw [← abs_mul]
      exact hprod.symm
    have hint_eq : (∫ i : I, φ i x * φ i y ∂μ) =
        ∑' i : I, (ENNReal.ofReal (p i)).toReal • (φ i x * φ i y) :=
      integral_sum_dirac_eq_tsum (x := fun i : I ↦ i) (c := fun i ↦ ENNReal.ofReal (p i))
        (f := fun i ↦ φ i x * φ i y) (fun _ ↦ ENNReal.ofReal_ne_top) hsum_norm
    rw [hint_eq, hxy_eq x y]
    refine tsum_congr fun i ↦ ?_
    have hp0 : 0 ≤ p i := (hp_pos i).le
    have hap : 0 ≤ a i / p i := div_nonneg (ha_nn i) hp0
    have hpne : p i ≠ 0 := (hp_pos i).ne'
    rw [ENNReal.toReal_ofReal hp0, smul_eq_mul]
    dsimp only [φ]
    calc a i * (ψ i x * ψ i y)
        = (Real.sqrt (a i / p i) * Real.sqrt (a i / p i)) * p i * (ψ i x * ψ i y) := by
          rw [Real.mul_self_sqrt hap, div_mul_cancel₀ _ hpne]
      _ = p i * (Real.sqrt (a i / p i) * ψ i x * (Real.sqrt (a i / p i) * ψ i y)) := by ring

/-! ### Section 1: Middle-Crossing Bijection for Nearest-Neighbour Walks -/

private def targetSite {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (r : ℕ) (u : TorusHalf d m dir cut) : Fin d → ℤ :=
  if Even r then liftRight m dir cut u else liftLeft m dir cut u

private lemma targetSite_injective {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (r : ℕ) :
    Function.Injective (fun p : TorusHalf d m dir cut × (Fin d → ℤ) ↦
      targetSite m dir cut r p.1 + (2 * (m : ℤ)) • p.2) := by
  have hinj_right : Function.Injective (fun p : TorusHalf d m dir cut × (Fin d → ℤ) ↦
      liftRight m dir cut p.1 + (2 * (m : ℤ)) • p.2) := by
    rintro ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ heq
    have hstrip := congrArg (stripIdx m dir cut) heq
    rw [stripIdx_add_two_mul hm, stripIdx_add_two_mul hm,
      stripIdx_liftRight dir cut u₁, stripIdx_liftRight dir cut u₂, zero_add, zero_add] at hstrip
    have hq_eq : q₁ = q₂ := by
      ext j
      by_cases hj : j = dir
      · rw [hj]; exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hstrip
      · have hj_eq := congr_fun heq j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftRight_apply_ne m dir cut _ hj]
          at hj_eq
        have hu1 : (u₁.1 j : ℤ) < 2 * (m : ℤ) := Nat.cast_lt.mpr (u₁.1 j).isLt
        have hu2 : (u₂.1 j : ℤ) < 2 * (m : ℤ) := Nat.cast_lt.mpr (u₂.1 j).isLt
        have hu1_nn : (0 : ℤ) ≤ (u₁.1 j : ℤ) := Int.natCast_nonneg _
        have hu2_nn : (0 : ℤ) ≤ (u₂.1 j : ℤ) := Int.natCast_nonneg _
        have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
        rcases lt_trichotomy (q₁ j) (q₂ j) with h | h | h
        · have : q₁ j + 1 ≤ q₂ j := h; nlinarith
        · exact h
        · have : q₂ j + 1 ≤ q₁ j := h; nlinarith
    subst hq_eq
    have hright : liftRight m dir cut u₁ = liftRight m dir cut u₂ := add_right_cancel heq
    refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) rfl
    change u₁.1 j = u₂.1 j
    by_cases hj : j = dir
    · subst hj
      have hdir := congr_fun hright j
      rw [liftRight_apply_same, liftRight_apply_same] at hdir
      have hcoord : torusHalfCoord j cut u₁.1 = torusHalfCoord j cut u₂.1 := by omega
      rw [torusHalfCoord_def, torusHalfCoord_def] at hcoord
      have h1 : (u₁.1 j : ℕ) < 2 * m := (u₁.1 j).isLt
      have h2 : (u₂.1 j : ℕ) < 2 * m := (u₂.1 j).isLt
      have hc : (cut : ℕ) < m := cut.isLt
      have hmod_eq : ∀ a : ℕ, a < 2 * m →
          (a + 2 * m - (cut : ℕ)) % (2 * m) =
            if (cut : ℕ) ≤ a then a - (cut : ℕ) else a + 2 * m - (cut : ℕ) := fun a ha ↦ by
        split_ifs with hca
        · rw [show a + 2 * m - (cut : ℕ) = (a - (cut : ℕ)) + 2 * m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod_eq _ h1, hmod_eq _ h2] at hcoord
      rw [Fin.ext_iff]; split_ifs at hcoord <;> omega
    · have hj_eq := congr_fun hright j
      rw [liftRight_apply_ne m dir cut u₁ hj, liftRight_apply_ne m dir cut u₂ hj] at hj_eq
      exact Fin.ext (Int.ofNat.inj hj_eq)
  by_cases hr : Even r
  · simpa [targetSite, hr] using hinj_right
  · rintro ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ heq
    simp only [targetSite, hr, ite_false] at heq
    have href := congrArg (reflectZ dir (cut : ℤ)) heq
    have hrew : ∀ u (q : Fin d → ℤ),
        reflectZ dir (cut : ℤ) (liftLeft m dir cut u + (2 * (m : ℤ)) • q) =
          liftRight m dir cut u + (2 * (m : ℤ)) • Function.update q dir (-q dir) := fun u q ↦ by
      ext j
      by_cases hj : j = dir
      · subst hj
        simp only [reflectZ_apply_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          liftLeft_apply_same, liftRight_apply_same, Function.update_self]
        ring
      · simp only [reflectZ_apply_ne _ _ _ hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          liftLeft_apply_ne m dir cut u hj, liftRight_apply_ne m dir cut u hj,
          Function.update_of_ne hj]
    rw [hrew, hrew] at href
    obtain ⟨rfl, hq⟩ := Prod.ext_iff.mp
      (@hinj_right (u₁, Function.update q₁ dir (-q₁ dir))
        (u₂, Function.update q₂ dir (-q₂ dir)) href)
    refine Prod.ext rfl (funext fun j ↦ ?_)
    by_cases hj : j = dir
    · subst hj; have := congr_fun hq j; simp at this; omega
    · have := congr_fun hq j; simpa [hj] using this

private def siteToHalfProdRight {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (p : Fin d → ℤ) (hp : Even (stripIdx m dir cut p)) :
    { x : TorusHalf d m dir cut × (Fin d → ℤ) //
      liftRight m dir cut x.1 + (2 * (m : ℤ)) • x.2 = p } := by
  have hm2 : 0 < 2 * m := by omega
  have hm2Z : (2 * (m : ℤ)) ≠ 0 := by omega
  have hmZ : (m : ℤ) ≠ 0 := by omega
  let s_idx : ℤ := stripIdx m dir cut p
  let rem : ℤ := (p dir - (cut : ℤ)) % (m : ℤ)
  have hrem0 : 0 ≤ rem := Int.emod_nonneg _ hmZ
  have hrem_lt : rem < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hrem_nat : rem.toNat < m := by omega
  let u_dir_nat : ℕ := ((cut : ℕ) + rem.toNat) % (2 * m)
  let u_site : TorusSite d (2 * m) :=
    Function.update (fun j ↦ ⟨((p j % (2 * (m : ℤ)))).toNat, by
      have h1 : 0 ≤ p j % (2 * (m : ℤ)) := Int.emod_nonneg _ hm2Z
      have h2 : p j % (2 * (m : ℤ)) < 2 * (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩) dir ⟨u_dir_nat, Nat.mod_lt _ hm2⟩
  have hu_coord : torusHalfCoord dir cut u_site = rem.toNat := by
    have hlt : (cut : ℕ) + rem.toNat < 2 * m := by have := cut.isLt; omega
    have hu_dir : (u_site dir : ℕ) = (cut : ℕ) + rem.toNat := by
      dsimp only [u_site]
      rw [Function.update_self, Fin.val_mk]
      exact Nat.mod_eq_of_lt hlt
    rw [torusHalfCoord_def, hu_dir,
      show (cut : ℕ) + rem.toNat + 2 * m - (cut : ℕ) = rem.toNat + 2 * m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let u : TorusHalf d m dir cut :=
    ⟨u_site, by change torusHalfCoord dir cut u_site < m; rw [hu_coord]; exact hrem_nat⟩
  let q : Fin d → ℤ := Function.update (fun j ↦ p j / (2 * (m : ℤ))) dir (s_idx / 2)
  refine ⟨(u, q), ?_⟩
  ext j
  by_cases hj : j = dir
  · subst hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftRight_apply_same]
    dsimp only [q]; rw [Function.update_self, hu_coord, Int.toNat_of_nonneg hrem0]
    obtain ⟨k, hk⟩ := hp
    have hs_eq : s_idx = k + k := hk
    have hs_div : s_idx / 2 = k := by omega
    have hdiv : p j - (cut : ℤ) = (m : ℤ) * s_idx + rem := by
      dsimp only [s_idx, rem]; rw [stripIdx_def]
      exact (Int.mul_ediv_add_emod (p j - (cut : ℤ)) (m : ℤ)).symm
    rw [hs_div]
    rw [hs_eq] at hdiv
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftRight_apply_ne m dir cut u hj]
    dsimp only [u, u_site, q]; rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rw [Fin.val_mk, Int.toNat_of_nonneg (Int.emod_nonneg _ hm2Z), add_comm]
    exact Int.mul_ediv_add_emod (p j) (2 * (m : ℤ))

private def siteEquivHalfProd {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (r : ℕ) :
    { p : Fin d → ℤ // Even (stripIdx m dir cut p) ↔ Even r } ≃
      TorusHalf d m dir cut × (Fin d → ℤ) where
  toFun p :=
    if hr : Even r then
      (siteToHalfProdRight hm dir cut p.1 (p.2.mpr hr)).1
    else
      let hp' : Even (stripIdx m dir cut (reflectZ dir (cut : ℤ) p.1)) := by
        rw [stripIdx_reflectZ hm, Int.even_sub_one, even_neg]
        exact fun h ↦ hr (p.2.mp h)
      let res := (siteToHalfProdRight hm dir cut (reflectZ dir (cut : ℤ) p.1) hp').1
      (res.1, Function.update res.2 dir (-res.2 dir))
  invFun x := ⟨targetSite m dir cut r x.1 + (2 * (m : ℤ)) • x.2, by
    dsimp only [targetSite]
    split_ifs with hr
    · rw [stripIdx_add_two_mul hm, stripIdx_liftRight dir cut x.1, zero_add]; simp [hr]
    · rw [stripIdx_add_two_mul hm, stripIdx_liftLeft hm]
      have hodd : ¬ Even (-1 + 2 * x.2 dir) := by rw [add_comm, Int.even_add]; simp
      simp [hr, hodd]⟩
  left_inv p := by
    ext : 1; dsimp only
    by_cases hr : Even r
    · rw [dite_eq_left hr]; dsimp only [targetSite]; rw [ite_eq_left hr]
      exact (siteToHalfProdRight hm dir cut p.1 (p.2.mpr hr)).2
    · rw [dite_eq_right hr]; dsimp only [targetSite]; rw [ite_eq_right hr]
      have hp' : Even (stripIdx m dir cut (reflectZ dir (cut : ℤ) p.1)) := by
        rw [stripIdx_reflectZ hm, Int.even_sub_one, even_neg]
        exact fun h ↦ hr (p.2.mp h)
      have hspec := (siteToHalfProdRight hm dir cut (reflectZ dir (cut : ℤ) p.1) hp').2
      set res := (siteToHalfProdRight hm dir cut (reflectZ dir (cut : ℤ) p.1) hp').1
      have hrefl : reflectZ dir (cut : ℤ) (liftRight m dir cut res.1 + (2 * (m : ℤ)) • res.2) =
          p.1 := by rw [hspec, reflectZ_involutive]
      rw [← hrefl]; ext j
      by_cases hj : j = dir
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftLeft_apply_same,
          Function.update_self, reflectZ_apply_same, liftRight_apply_same]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftLeft_apply_ne m dir cut res.1 hj,
          Function.update_of_ne hj, reflectZ_apply_ne _ _ _ hj,
          liftRight_apply_ne m dir cut res.1 hj]
  right_inv x := by
    apply targetSite_injective hm dir cut r; dsimp only
    by_cases hr : Even r
    · rw [dite_eq_left hr]; dsimp only [targetSite] at *; rw [ite_eq_left hr]
      exact (siteToHalfProdRight hm dir cut _ _).2
    · rw [dite_eq_right hr]
      set p := targetSite m dir cut r x.1 + (2 * (m : ℤ)) • x.2
      have hp' : Even (stripIdx m dir cut (reflectZ dir (cut : ℤ) p)) := by
        rw [stripIdx_reflectZ hm, Int.even_sub_one, even_neg]
        dsimp only [p, targetSite]
        rw [ite_eq_right hr, stripIdx_add_two_mul hm, stripIdx_liftLeft hm,
          add_comm, Int.even_add]
        simp
      have hspec := (siteToHalfProdRight hm dir cut (reflectZ dir (cut : ℤ) p) hp').2
      set res := (siteToHalfProdRight hm dir cut (reflectZ dir (cut : ℤ) p) hp').1
      have hrefl : reflectZ dir (cut : ℤ) (liftRight m dir cut res.1 + (2 * (m : ℤ)) • res.2) =
          p := by rw [hspec, reflectZ_involutive]
      change targetSite m dir cut r res.1 + (2 * (m : ℤ)) • Function.update res.2 dir (-res.2 dir) =
        p
      rw [← hrefl]; ext j
      by_cases hj : j = dir
      · subst hj
        simp only [targetSite, hr, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          liftLeft_apply_same, Function.update_self,
          reflectZ_apply_same, liftRight_apply_same]
        ring
      · simp only [targetSite, hr, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          liftLeft_apply_ne m dir cut res.1 hj,
          Function.update_of_ne hj, reflectZ_apply_ne _ _ _ hj,
          liftRight_apply_ne m dir cut res.1 hj]

private def isCrossingFrom {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (r : ℕ) (u : TorusHalf d m dir cut) (b : Bool) : Prop :=
  stripIdx m dir cut (targetSite m dir cut r u + walkStep d (dir, b)) ≠
    stripIdx m dir cut (targetSite m dir cut r u)

private instance instDecidablePredIsCrossingFrom {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (r : ℕ) (u : TorusHalf d m dir cut) :
    DecidablePred (isCrossingFrom m dir cut r u) :=
  fun b ↦ inferInstanceAs (Decidable
    (stripIdx m dir cut (targetSite m dir cut r u + walkStep d (dir, b)) ≠
      stripIdx m dir cut (targetSite m dir cut r u)))

private lemma isCrossingFrom_add_two_mul {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (r : ℕ) (u : TorusHalf d m dir cut) (q : Fin d → ℤ) (b : Bool) :
    stripIdx m dir cut (targetSite m dir cut r u + (2 * (m : ℤ)) • q + walkStep d (dir, b)) ≠
      stripIdx m dir cut (targetSite m dir cut r u + (2 * (m : ℤ)) • q) ↔
      isCrossingFrom m dir cut r u b := by
  dsimp only [isCrossingFrom]
  rw [add_right_comm, stripIdx_add_two_mul hm, stripIdx_add_two_mul hm]; omega

private def midCrossingQShift {d : ℕ} (dir : Fin d) (r : ℕ) (b : Bool)
    (q : Fin d → ℤ) : Fin d → ℤ :=
  if Even r then
    Function.update q dir (if b then -q dir - 1 else -q dir)
  else
    Function.update q dir (if b then -q dir else -q dir + 1)

private lemma reflectZ_midCrossing {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (r : ℕ) (u : TorusHalf d m dir cut) (q : Fin d → ℤ) (b : Bool)
    (hb : isCrossingFrom m dir cut r u b) :
    reflectZ dir (cut : ℤ)
        (targetSite m dir cut r u + (2 * (m : ℤ)) • q + walkStep d (dir, b)) =
      targetSite m dir cut r u + (2 * (m : ℤ)) • midCrossingQShift dir r b q := by
  have hux_lt : (torusHalfCoord dir cut u.1 : ℤ) < (m : ℤ) :=
    Nat.cast_lt.mpr (torusHalf_lt dir cut u)
  have hux_nn : (0 : ℤ) ≤ (torusHalfCoord dir cut u.1 : ℤ) := Int.natCast_nonneg _
  have hmZ : (m : ℤ) ≠ 0 := by omega
  ext j
  by_cases hj : j = dir
  · subst hj
    dsimp only [targetSite, midCrossingQShift]
    rw [reflectZ_apply_same]
    by_cases hr : Even r
    · rw [ite_eq_left hr, ite_eq_left hr]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self]
      have hdir_val := liftRight_apply_same m j cut u
      dsimp only [isCrossingFrom, targetSite] at hb
      rw [ite_eq_left hr, stripIdx_liftRight j cut u, stripIdx_def] at hb
      cases hb2 : b <;> rw [hb2] at hb
      · have hcoord0 : (torusHalfCoord j cut u.1 : ℤ) = 0 := by
          by_contra hne
          exact hb (by
            rw [show (liftRight m j cut u + walkStep d (j, false)) j - (cut : ℤ) =
              (torusHalfCoord j cut u.1 : ℤ) - 1 by simp [hdir_val]; ring]
            exact Int.ediv_eq_zero_of_lt (by omega) (by omega))
        simp [hdir_val, hcoord0]; ring
      · have hcoordm : (torusHalfCoord j cut u.1 : ℤ) = (m : ℤ) - 1 := by
          by_contra hne
          exact hb (by
            rw [show (liftRight m j cut u + walkStep d (j, true)) j - (cut : ℤ) =
              (torusHalfCoord j cut u.1 : ℤ) + 1 by simp [hdir_val]; ring]
            exact Int.ediv_eq_zero_of_lt (by omega) (by omega))
        simp [hdir_val, hcoordm]; ring
    · rw [ite_eq_right hr, ite_eq_right hr]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self]
      have hdir_val := liftLeft_apply_same m j cut u
      dsimp only [isCrossingFrom, targetSite] at hb
      rw [ite_eq_right hr, stripIdx_liftLeft hm, stripIdx_def] at hb
      cases hb2 : b <;> rw [hb2] at hb
      · have hcoordm : (torusHalfCoord j cut u.1 : ℤ) = (m : ℤ) - 1 := by
          by_contra hne
          have hrem : ((m : ℤ) - 2 - (torusHalfCoord j cut u.1 : ℤ)) / (m : ℤ) = 0 :=
            Int.ediv_eq_zero_of_lt (by omega) (by omega)
          exact hb (by
            rw [show (liftLeft m j cut u + walkStep d (j, false)) j - (cut : ℤ) =
              (m : ℤ) * (-1) + ((m : ℤ) - 2 - (torusHalfCoord j cut u.1 : ℤ)) by
                simp [hdir_val]; ring,
              Int.mul_add_ediv_left _ _ hmZ, hrem, add_zero])
        simp [hdir_val, hcoordm]; ring
      · have hcoord0 : (torusHalfCoord j cut u.1 : ℤ) = 0 := by
          by_contra hne
          have hrem : ((m : ℤ) - (torusHalfCoord j cut u.1 : ℤ)) / (m : ℤ) = 0 :=
            Int.ediv_eq_zero_of_lt (by omega) (by omega)
          exact hb (by
            rw [show (liftLeft m j cut u + walkStep d (j, true)) j - (cut : ℤ) =
              (m : ℤ) * (-1) + ((m : ℤ) - (torusHalfCoord j cut u.1 : ℤ)) by
                simp [hdir_val]; ring,
              Int.mul_add_ediv_left _ _ hmZ, hrem, add_zero])
        simp [hdir_val, hcoord0]; ring
  · dsimp only [midCrossingQShift]
    rw [reflectZ_apply_ne _ _ _ hj]
    by_cases hr : Even r <;> simp [hr, hj]

private abbrev HalfWalk {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (r : ℕ) (u : TorusHalf d m dir cut) (n : ℕ) (x : TorusHalf d m dir cut)
    (q : Fin d → ℤ) : Type :=
  { w : Fin n → Fin d × Bool //
    crossCount m dir cut (liftRight m dir cut x) w = r ∧
      walkPos (liftRight m dir cut x) w n = targetSite m dir cut r u + (2 * (m : ℤ)) • q }

private abbrev FullWalkSigma {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) : Type :=
  Σ N : ℕ, Σ z : Fin d → ℤ,
    { w : Fin N → Fin d × Bool //
      walkPos (liftRight m dir cut x) w N = liftLeft m dir cut y + (2 * (m : ℤ)) • z }

private abbrev SplitWalkSigma {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) : Type :=
  Σ r : ℕ, Σ u : TorusHalf d m dir cut, Σ _b : { b : Bool // isCrossingFrom m dir cut r u b },
    (Σ n₁ : ℕ, Σ q₁ : Fin d → ℤ, HalfWalk m dir cut r u n₁ x q₁) ×
    (Σ n₂ : ℕ, Σ q₂ : Fin d → ℤ, HalfWalk m dir cut r u n₂ y q₂)

private def splitWalk {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) : FullWalkSigma m dir cut x y → SplitWalkSigma m dir cut x y
  | ⟨N, z, ⟨w, hw_end⟩⟩ =>
    let S := Finset.univ.filter (isCrossStep m dir cut (liftRight m dir cut x) w)
    have hS_odd : ¬ Even S.card := by
      have hev := even_stripIdx_walkPos_end hm dir cut (liftRight m dir cut x) w
      rw [hw_end, stripIdx_add_two_mul hm, stripIdx_liftLeft hm,
        stripIdx_liftRight dir cut x] at hev
      have hodd_end : ¬ Even (-1 + 2 * z dir) := by rw [add_comm, Int.even_add]; simp
      intro hSc
      have hcc : Even (crossCount m dir cut (liftRight m dir cut x) w) := by
        simpa [crossCount_def] using hSc
      exact hodd_end (hev.mpr ⟨fun _ ↦ hcc, fun _ ↦ Even.zero⟩)
    let r : ℕ := S.card / 2
    have hS_card : S.card = 2 * r + 1 := by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hS_odd; omega
    let k₀ : Fin N := S.orderEmbOfFin hS_card ⟨r, by omega⟩
    have hk₀_spec := (eq_orderEmbOfFin_iff S hS_card r (by omega) k₀).mp rfl
    have hk₀_cross : isCrossStep m dir cut (liftRight m dir cut x) w k₀ :=
      (Finset.mem_filter.mp hk₀_spec.1).2
    let n₁ : ℕ := k₀.1
    let n₂ : ℕ := N - 1 - k₀.1
    have hN_eq : n₁ + 1 + n₂ = N := by omega
    let w₁ : Fin n₁ → Fin d × Bool := fun i ↦ w ⟨i.1, by omega⟩
    let s : Fin d × Bool := w k₀
    let w₂' : Fin n₂ → Fin d × Bool := fun j ↦ w ⟨n₁ + 1 + j.1, by omega⟩
    have hw_join : ∀ i : Fin (n₁ + 1 + n₂), joinWalk w₁ s w₂' i = w ⟨i.1, by omega⟩ := fun i ↦ by
      have hk₀_eq : (⟨n₁, by omega⟩ : Fin N) = k₀ := Fin.ext rfl
      simpa [w₁, s, w₂', hk₀_eq] using joinWalk_eq_of_splits hN_eq w ⟨i.1, by omega⟩
    have hw₁_pos : ∀ k ≤ n₁,
        walkPos (liftRight m dir cut x) w₁ k = walkPos (liftRight m dir cut x) w k := by
      intro k hk
      rw [← walkPos_joinWalk_le (liftRight m dir cut x) w₁ s w₂' hk]
      exact walkPos_congr_cast (liftRight m dir cut x) hN_eq (joinWalk w₁ s w₂') w hw_join k
    have hs_cross : stripIdx m dir cut (walkPos (liftRight m dir cut x) w₁ n₁ + walkStep d s) ≠
        stripIdx m dir cut (walkPos (liftRight m dir cut x) w₁ n₁) := by
      rw [hw₁_pos n₁ le_rfl]
      have hstep1 : walkPos (liftRight m dir cut x) w k₀.1 + walkStep d s =
          walkPos (liftRight m dir cut x) w (k₀.1 + 1) :=
        (walkPos_step (liftRight m dir cut x) w k₀.1 k₀.isLt).symm
      rw [hstep1]
      exact (isCrossStep_iff m dir cut (liftRight m dir cut x) w k₀).mp hk₀_cross
    let p₁ : Fin d → ℤ := walkPos (liftRight m dir cut x) w₁ n₁
    let p₁' : Fin d → ℤ := p₁ + walkStep d s
    have hw₂'_pos : ∀ k ≤ n₂,
        walkPos p₁' w₂' k = walkPos (liftRight m dir cut x) w (n₁ + 1 + k) := by
      intro k hk
      dsimp only [p₁', p₁]
      rw [← walkPos_joinWalk_add_le (liftRight m dir cut x) w₁ s w₂' hk]
      exact walkPos_congr_cast (liftRight m dir cut x) hN_eq (joinWalk w₁ s w₂') w hw_join
        (n₁ + 1 + k)
    have hw₁_cross : crossCount m dir cut (liftRight m dir cut x) w₁ = r := by
      rw [crossCount_def]
      refine (Finset.card_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin N)) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (fun j hj ↦ ?_)).trans
        hk₀_spec.2
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isCrossStep_iff] at hi ⊢
        rw [hw₁_pos (i.1 + 1) (by omega), hw₁_pos i.1 (by omega)] at hi
        exact ⟨hi, i.isLt⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isCrossStep_iff,
          Fin.lt_def] at hj ⊢
        obtain ⟨hj_cross, hj_lt⟩ := hj
        refine ⟨⟨j.1, hj_lt⟩, ?_, Fin.ext rfl⟩
        rw [hw₁_pos (j.1 + 1) (by omega), hw₁_pos j.1 (by omega)]; exact hj_cross
    have hw₂'_cross : crossCount m dir cut p₁' w₂' = r := by
      have hcc_eq : crossCount m dir cut (liftRight m dir cut x) (joinWalk w₁ s w₂') = S.card := by
        rw [crossCount_def]
        exact crossCount_congr_cast m dir cut (liftRight m dir cut x) hN_eq
          (joinWalk w₁ s w₂') w hw_join
      have hsp := (crossCount_joinWalk m dir cut (liftRight m dir cut x) w₁ s w₂' hs_cross).1
      dsimp only [p₁', p₁]; omega
    have hp₁_even : Even (stripIdx m dir cut p₁) ↔ Even r := by
      have h := even_stripIdx_walkPos_end hm dir cut (liftRight m dir cut x) w₁
      rw [stripIdx_liftRight dir cut x, hw₁_cross] at h; simpa using h
    let uq₁ := siteEquivHalfProd hm dir cut r ⟨p₁, hp₁_even⟩
    let u := uq₁.1
    let q₁ := uq₁.2
    have hp₁_eq : p₁ = targetSite m dir cut r u + (2 * (m : ℤ)) • q₁ :=
      (congrArg Subtype.val ((siteEquivHalfProd hm dir cut r).left_inv ⟨p₁, hp₁_even⟩)).symm
    have hs_dir : s.1 = dir := by
      by_contra hne; apply hs_cross; rw [stripIdx_def, stripIdx_def]
      rw [Pi.add_apply, show walkStep d s dir = 0 by simp [Ne.symm hne], add_zero]
    let b := s.2
    have hs_eq : s = (dir, b) := Prod.ext hs_dir rfl
    have hb_cross : isCrossingFrom m dir cut r u b := by
      rw [← isCrossingFrom_add_two_mul hm dir cut r u q₁ b, ← hp₁_eq, ← hs_eq]; exact hs_cross
    let z' : Fin d → ℤ := Function.update z dir (-z dir)
    let q₂ : Fin d → ℤ := midCrossingQShift dir r b q₁ - z'
    let w₂ : Fin n₂ → Fin d × Bool := revReflectWalk d dir w₂'
    have hw₂'_end : walkPos p₁' w₂' n₂ = liftLeft m dir cut y + (2 * (m : ℤ)) • z := by
      rw [hw₂'_pos n₂ le_rfl, show n₁ + 1 + n₂ = N by omega]; exact hw_end
    have hrefl_end : reflectZ dir (cut : ℤ) (walkPos p₁' w₂' n₂) =
        liftRight m dir cut y + (2 * (m : ℤ)) • z' := by
      rw [hw₂'_end]; ext j
      by_cases hj : j = dir
      · subst hj
        simp only [reflectZ_apply_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          liftLeft_apply_same, liftRight_apply_same, z', Function.update_self]
        ring
      · simp only [reflectZ_apply_ne _ _ _ hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          liftLeft_apply_ne m dir cut y hj, liftRight_apply_ne m dir cut y hj,
          z', Function.update_of_ne hj]
    have hw₂_cross : crossCount m dir cut (liftRight m dir cut y) w₂ = r := by
      rw [← crossCount_add_two_mul hm dir cut (liftRight m dir cut y) z' w₂, ← hrefl_end]
      exact (crossCount_revReflectWalk hm dir cut p₁' w₂').trans hw₂'_cross
    have hw₂_end : walkPos (liftRight m dir cut y) w₂ n₂ =
        targetSite m dir cut r u + (2 * (m : ℤ)) • q₂ := by
      have h1 := walkPos_revReflectWalk d dir (cut : ℤ) p₁' w₂' le_rfl
      rw [Nat.sub_self, walkPos_zero, hrefl_end, walkPos_add] at h1
      have h2 : reflectZ dir (cut : ℤ) p₁' =
          targetSite m dir cut r u + (2 * (m : ℤ)) • midCrossingQShift dir r b q₁ := by
        dsimp only [p₁']; rw [hp₁_eq, hs_eq]
        exact reflectZ_midCrossing hm dir cut r u q₁ b hb_cross
      rw [h2] at h1
      ext j; have hj := congr_fun h1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, q₂] at hj ⊢; linarith
    ⟨r, u, ⟨b, hb_cross⟩, ⟨n₁, q₁, ⟨w₁, hw₁_cross, hp₁_eq⟩⟩,
      ⟨n₂, q₂, ⟨w₂, hw₂_cross, hw₂_end⟩⟩⟩

private def mergeWalk {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) : SplitWalkSigma m dir cut x y → FullWalkSigma m dir cut x y
  | ⟨r, u, ⟨b, hb_cross⟩, ⟨n₁, q₁, ⟨w₁, _, hw₁_end⟩⟩, ⟨n₂, q₂, ⟨w₂, _, hw₂_end⟩⟩⟩ =>
    let z' : Fin d → ℤ := midCrossingQShift dir r b q₁ - q₂
    let z : Fin d → ℤ := Function.update z' dir (-z' dir)
    let w₂' : Fin n₂ → Fin d × Bool := revReflectWalk d dir w₂
    let p₁ : Fin d → ℤ := targetSite m dir cut r u + (2 * (m : ℤ)) • q₁
    let p₁' : Fin d → ℤ := p₁ + walkStep d (dir, b)
    have hrefl_p₁' : reflectZ dir (cut : ℤ) p₁' =
        walkPos (liftRight m dir cut y + (2 * (m : ℤ)) • z') w₂ n₂ := by
      rw [walkPos_add, hw₂_end]
      have h1 := reflectZ_midCrossing hm dir cut r u q₁ b hb_cross
      dsimp only [p₁', p₁]; rw [h1]; ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, z']; ring
    have hw₂'_end : walkPos p₁' w₂' n₂ = liftLeft m dir cut y + (2 * (m : ℤ)) • z := by
      have h1 := walkPos_revReflectWalk d dir (cut : ℤ)
        (liftRight m dir cut y + (2 * (m : ℤ)) • z') w₂ le_rfl
      rw [Nat.sub_self, walkPos_zero, ← hrefl_p₁', reflectZ_involutive] at h1
      rw [h1]; ext j
      by_cases hj : j = dir
      · subst hj
        simp only [reflectZ_apply_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          liftLeft_apply_same, liftRight_apply_same, z, Function.update_self]
        ring
      · simp only [reflectZ_apply_ne _ _ _ hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          liftLeft_apply_ne m dir cut y hj, liftRight_apply_ne m dir cut y hj,
          z, Function.update_of_ne hj]
    let w : Fin (n₁ + 1 + n₂) → Fin d × Bool := joinWalk w₁ (dir, b) w₂'
    have hw_end : walkPos (liftRight m dir cut x) w (n₁ + 1 + n₂) =
        liftLeft m dir cut y + (2 * (m : ℤ)) • z := by
      rw [walkPos_joinWalk_add_le (liftRight m dir cut x) w₁ (dir, b) w₂' le_rfl, hw₁_end]
      exact hw₂'_end
    ⟨n₁ + 1 + n₂, z, ⟨w, hw_end⟩⟩

private lemma mergeWalk_splitWalk {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) (p : FullWalkSigma m dir cut x y) :
    mergeWalk hm dir cut x y (splitWalk hm dir cut x y p) = p := by
  rcases p with ⟨N, z, ⟨w, hw_end⟩⟩
  set S := Finset.univ.filter (isCrossStep m dir cut (liftRight m dir cut x) w)
  have hS_odd : ¬ Even S.card := by
    have hev := even_stripIdx_walkPos_end hm dir cut (liftRight m dir cut x) w
    rw [hw_end, stripIdx_add_two_mul hm, stripIdx_liftLeft hm,
      stripIdx_liftRight dir cut x] at hev
    have hodd_end : ¬ Even (-1 + 2 * z dir) := by rw [add_comm, Int.even_add]; simp
    intro hSc
    have hcc : Even (crossCount m dir cut (liftRight m dir cut x) w) := by
      simpa [crossCount_def] using hSc
    exact hodd_end (hev.mpr ⟨fun _ ↦ hcc, fun _ ↦ Even.zero⟩)
  set r : ℕ := S.card / 2
  have hS_card : S.card = 2 * r + 1 := by
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hS_odd; omega
  set k₀ : Fin N := S.orderEmbOfFin hS_card ⟨r, by omega⟩
  set n₁ : ℕ := k₀.1
  set n₂ : ℕ := N - 1 - k₀.1
  have hN_eq : n₁ + 1 + n₂ = N := by omega
  set w₁ : Fin n₁ → Fin d × Bool := fun i ↦ w ⟨i.1, by omega⟩
  set s : Fin d × Bool := w k₀
  set w₂' : Fin n₂ → Fin d × Bool := fun j ↦ w ⟨n₁ + 1 + j.1, by omega⟩
  have hs1 : s.1 = dir := by
    by_contra hne
    have hk₀_spec := (eq_orderEmbOfFin_iff S hS_card r (by omega) k₀).mp rfl
    have hk₀_cross := (Finset.mem_filter.mp hk₀_spec.1).2
    rw [isCrossStep_iff, walkPos_step (liftRight m dir cut x) w k₀.1 k₀.isLt] at hk₀_cross
    have hk₀_idx : (⟨k₀.1, k₀.isLt⟩ : Fin N) = k₀ := Fin.ext rfl
    rw [hk₀_idx] at hk₀_cross
    apply hk₀_cross; rw [stripIdx_def, stripIdx_def]
    have hstep0 : walkStep d (w k₀) dir = 0 := by
      change walkStep d s dir = 0
      simp [Ne.symm hne]
    rw [Pi.add_apply, hstep0, add_zero]
  have hz_id : ∀ a : Fin d → ℤ,
      Function.update (a - (a - Function.update z dir (-z dir)))
        dir (-(a - (a - Function.update z dir (-z dir))) dir) = z := fun a ↦ by
    ext j
    by_cases hj : j = dir
    · subst hj
      simp only [Function.update_self, Pi.sub_apply]
      ring
    · simp [hj]
  have h_out : ∀ (N_out : ℕ) (hN_out : N_out = N)
      (z_out : Fin d → ℤ) (hz_out : z_out = z)
      (w_out : Fin N_out → Fin d × Bool)
      (hw_out : ∀ i : Fin N_out, w_out i = w ⟨i.1, by omega⟩)
      (hp_out : walkPos (liftRight m dir cut x) w_out N_out =
        liftLeft m dir cut y + (2 * (m : ℤ)) • z_out),
      (⟨N_out, z_out, ⟨w_out, hp_out⟩⟩ : FullWalkSigma m dir cut x y) =
        ⟨N, z, ⟨w, hw_end⟩⟩ := by
    rintro N_out rfl z_out rfl w_out hw_out hp_out
    have hw_eq : w_out = w := funext hw_out
    subst hw_eq; rfl
  dsimp only [splitWalk, mergeWalk]
  refine h_out _ hN_eq _ (hz_id _) _ (fun i ↦ ?_) _
  rw [revReflectWalk_involutive, show (dir, s.2) = s from Prod.ext hs1.symm rfl]
  have hk₀_eq : (⟨n₁, by omega⟩ : Fin N) = k₀ := Fin.ext rfl
  simpa [w₁, s, w₂', hk₀_eq] using joinWalk_eq_of_splits hN_eq w ⟨i.1, by omega⟩

private lemma splitWalk_mergeWalk {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) (q : SplitWalkSigma m dir cut x y) :
    splitWalk hm dir cut x y (mergeWalk hm dir cut x y q) = q := by
  rcases q with ⟨r, u, ⟨b, hb_cross⟩, ⟨n₁, q₁, ⟨w₁, hw₁_cross, hw₁_end⟩⟩,
    ⟨n₂, q₂, ⟨w₂, hw₂_cross, hw₂_end⟩⟩⟩
  dsimp only [mergeWalk, splitWalk]
  set z' : Fin d → ℤ := midCrossingQShift dir r b q₁ - q₂
  set z : Fin d → ℤ := Function.update z' dir (-z' dir)
  set w₂' : Fin n₂ → Fin d × Bool := revReflectWalk d dir w₂
  set w : Fin (n₁ + 1 + n₂) → Fin d × Bool := joinWalk w₁ (dir, b) w₂'
  set S := Finset.univ.filter (isCrossStep m dir cut (liftRight m dir cut x) w)
  have hs_cross : stripIdx m dir cut
      (walkPos (liftRight m dir cut x) w₁ n₁ + walkStep d (dir, b)) ≠
      stripIdx m dir cut (walkPos (liftRight m dir cut x) w₁ n₁) := by
    rw [hw₁_end, isCrossingFrom_add_two_mul hm dir cut r u q₁ b]; exact hb_cross
  have hcc := crossCount_joinWalk m dir cut (liftRight m dir cut x) w₁ (dir, b) w₂' hs_cross
  have h2 : crossCount m dir cut (walkPos (liftRight m dir cut x) w₁ n₁ + walkStep d (dir, b))
      w₂' = r := by
    rw [hw₁_end]
    have h1 := reflectZ_midCrossing hm dir cut r u q₁ b hb_cross
    have h_inv : targetSite m dir cut r u + (2 * (m : ℤ)) • q₁ + walkStep d (dir, b) =
        reflectZ dir (cut : ℤ)
          (walkPos (liftRight m dir cut y + (2 * (m : ℤ)) • z') w₂ n₂) := by
      rw [walkPos_add, hw₂_end, ← reflectZ_involutive dir (cut : ℤ)
        (targetSite m dir cut r u + (2 * (m : ℤ)) • q₁ + walkStep d (dir, b)), h1]
      congr 1; ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, z']; ring
    rw [h_inv]
    have hcc2 := crossCount_revReflectWalk hm dir cut
      (liftRight m dir cut y + (2 * (m : ℤ)) • z') w₂
    dsimp only [w₂']; rw [hcc2, crossCount_add_two_mul hm]; exact hw₂_cross
  have hS_card : S.card = 2 * r + 1 := by
    rw [show S.card = crossCount m dir cut (liftRight m dir cut x) w from rfl,
      hcc.1, hw₁_cross, h2]
    ring
  have hr_out : S.card / 2 = r := by rw [hS_card]; omega
  let k₀_expected : Fin (n₁ + 1 + n₂) := ⟨n₁, by omega⟩
  have hk₀_mem : k₀_expected ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isCrossStep_iff, w, k₀_expected]
    rw [walkPos_joinWalk_succ, walkPos_joinWalk_le _ w₁ (dir, b) w₂' le_rfl]; exact hs_cross
  have hk₀_filt : (S.filter (· < k₀_expected)).card = r := by
    simpa [S, w, k₀_expected, hw₁_cross] using hcc.2
  have hk₀_eq : ∀ hS' : S.card = 2 * (S.card / 2) + 1,
      S.orderEmbOfFin hS' ⟨S.card / 2, by omega⟩ = k₀_expected := fun hS' ↦ by
    symm; refine (eq_orderEmbOfFin_iff S hS' _ _ k₀_expected).mpr ⟨hk₀_mem, ?_⟩
    rw [hr_out]; exact hk₀_filt
  have hq₂_out : midCrossingQShift dir r b q₁ - Function.update z dir (-z dir) = q₂ := by
    ext j
    by_cases hj : j = dir
    · subst hj
      simp only [Pi.sub_apply, Function.update_self, z, z']
      ring
    · simp [z, z', hj]
  have hp₁_ev : Even (stripIdx m dir cut (walkPos (liftRight m dir cut x) w₁ n₁)) ↔ Even r := by
    have h := even_stripIdx_walkPos_end hm dir cut (liftRight m dir cut x) w₁
    rw [stripIdx_liftRight dir cut x, hw₁_cross] at h; simpa using h
  have huq_out : siteEquivHalfProd hm dir cut r
      ⟨walkPos (liftRight m dir cut x) w₁ n₁, hp₁_ev⟩ = (u, q₁) := by
    have hinv := (siteEquivHalfProd hm dir cut r).right_inv (u, q₁)
    have heq_sub : (⟨walkPos (liftRight m dir cut x) w₁ n₁, hp₁_ev⟩ :
        { p : Fin d → ℤ // Even (stripIdx m dir cut p) ↔ Even r }) =
        (siteEquivHalfProd hm dir cut r).symm (u, q₁) := Subtype.ext hw₁_end
    rw [heq_sub]; exact hinv
  have h_eq : ∀ (r' : ℕ) (hr' : r' = r) (k₀ : Fin (n₁ + 1 + n₂)) (hk₀ : k₀ = k₀_expected)
      (hp₁' : Even (stripIdx m dir cut (walkPos (liftRight m dir cut x)
        (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1)) ↔ Even r')
      (hb' : isCrossingFrom m dir cut r'
        (siteEquivHalfProd hm dir cut r' ⟨walkPos (liftRight m dir cut x)
          (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1, hp₁'⟩).1 (w k₀).2)
      (hw₁' : crossCount m dir cut (liftRight m dir cut x)
          (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) = r' ∧
        walkPos (liftRight m dir cut x) (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1 =
          targetSite m dir cut r'
            (siteEquivHalfProd hm dir cut r' ⟨walkPos (liftRight m dir cut x)
              (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1, hp₁'⟩).1 +
            (2 * (m : ℤ)) •
              (siteEquivHalfProd hm dir cut r' ⟨walkPos (liftRight m dir cut x)
                (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1, hp₁'⟩).2)
      (hw₂' : crossCount m dir cut (liftRight m dir cut y)
          (revReflectWalk d dir (fun j : Fin ((n₁ + 1 + n₂) - 1 - k₀.1) ↦
            w ⟨k₀.1 + 1 + j.1, by omega⟩)) = r' ∧
        walkPos (liftRight m dir cut y)
          (revReflectWalk d dir (fun j : Fin ((n₁ + 1 + n₂) - 1 - k₀.1) ↦
            w ⟨k₀.1 + 1 + j.1, by omega⟩)) ((n₁ + 1 + n₂) - 1 - k₀.1) =
          targetSite m dir cut r'
            (siteEquivHalfProd hm dir cut r' ⟨walkPos (liftRight m dir cut x)
              (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1, hp₁'⟩).1 +
            (2 * (m : ℤ)) •
              (midCrossingQShift dir r' (w k₀).2
                (siteEquivHalfProd hm dir cut r' ⟨walkPos (liftRight m dir cut x)
                  (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1, hp₁'⟩).2 -
                Function.update z dir (-z dir))),
      (⟨r',
        (siteEquivHalfProd hm dir cut r' ⟨walkPos (liftRight m dir cut x)
          (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1, hp₁'⟩).1,
        ⟨(w k₀).2, hb'⟩,
        ⟨k₀.1, (siteEquivHalfProd hm dir cut r' ⟨walkPos (liftRight m dir cut x)
          (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1, hp₁'⟩).2,
          ⟨fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩, hw₁'⟩⟩,
        ⟨(n₁ + 1 + n₂) - 1 - k₀.1,
          midCrossingQShift dir r' (w k₀).2
            (siteEquivHalfProd hm dir cut r' ⟨walkPos (liftRight m dir cut x)
              (fun i : Fin k₀.1 ↦ w ⟨i.1, by omega⟩) k₀.1, hp₁'⟩).2 -
            Function.update z dir (-z dir),
          ⟨revReflectWalk d dir (fun j : Fin ((n₁ + 1 + n₂) - 1 - k₀.1) ↦
            w ⟨k₀.1 + 1 + j.1, by omega⟩), hw₂'⟩⟩⟩ :
        SplitWalkSigma m dir cut x y) =
      ⟨r, u, ⟨b, hb_cross⟩, ⟨n₁, q₁, ⟨w₁, hw₁_cross, hw₁_end⟩⟩,
        ⟨n₂, q₂, ⟨w₂, hw₂_cross, hw₂_end⟩⟩⟩ := by
    rintro r rfl k₀ rfl hp₁' hb' hw₁' hw₂'
    dsimp only [k₀_expected] at hp₁' hb' hw₁' hw₂' ⊢
    have hn₂_sub : (n₁ + 1 + n₂) - 1 - n₁ = n₂ := by omega
    have hw₁_eq : (fun i : Fin n₁ ↦ w ⟨i.1, by omega⟩) = w₁ :=
      funext fun i ↦ joinWalk_lt w₁ (dir, b) w₂' i.1 i.isLt
    have hs_eq : w ⟨n₁, by omega⟩ = (dir, b) := joinWalk_mid w₁ (dir, b) w₂'
    have huq_eq : siteEquivHalfProd hm dir cut r ⟨walkPos (liftRight m dir cut x)
        (fun i : Fin n₁ ↦ w ⟨i.1, by omega⟩) n₁, hp₁'⟩ = (u, q₁) := by
      have hsub : (⟨walkPos (liftRight m dir cut x) (fun i : Fin n₁ ↦ w ⟨i.1, by omega⟩) n₁, hp₁'⟩ :
          { p : Fin d → ℤ // Even (stripIdx m dir cut p) ↔ Even r }) =
          ⟨walkPos (liftRight m dir cut x) w₁ n₁, hp₁_ev⟩ := by
        ext1; simp_rw [hw₁_eq]
      rw [hsub]; exact huq_out
    have hu_eq : (siteEquivHalfProd hm dir cut r ⟨walkPos (liftRight m dir cut x)
        (fun i : Fin n₁ ↦ w ⟨i.1, by omega⟩) n₁, hp₁'⟩).1 = u := congrArg Prod.fst huq_eq
    have hq₁_eq : (siteEquivHalfProd hm dir cut r ⟨walkPos (liftRight m dir cut x)
        (fun i : Fin n₁ ↦ w ⟨i.1, by omega⟩) n₁, hp₁'⟩).2 = q₁ := congrArg Prod.snd huq_eq
    have hb_eq : (w ⟨n₁, by omega⟩).2 = b := by rw [hs_eq]
    revert hb' hw₁' hw₂'
    rw [hu_eq, hq₁_eq, hb_eq, hq₂_out]
    intro hb' hw₁' hw₂'
    congr 1
    congr 1
    congr 1
    congr 1
    · congr 1
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hw₁_eq))
    · have hsnd : ∀ (L : ℕ) (hL : L = n₂) (w_sub : Fin L → Fin d × Bool)
          (hw_sub : ∀ j : Fin L, w_sub j = w₂' ⟨j.1, by omega⟩)
          (hw₂_a : crossCount m dir cut (liftRight m dir cut y) (revReflectWalk d dir w_sub) = r ∧
            walkPos (liftRight m dir cut y) (revReflectWalk d dir w_sub) L =
              targetSite m dir cut r u + (2 * (m : ℤ)) • q₂),
          (⟨L, q₂, ⟨revReflectWalk d dir w_sub, hw₂_a⟩⟩ :
            Σ n₂ : ℕ, Σ q₂ : Fin d → ℤ, HalfWalk m dir cut r u n₂ y q₂) =
          ⟨n₂, q₂, ⟨w₂, hw₂_cross, hw₂_end⟩⟩ := by
        rintro L rfl w_sub hw_sub hw₂_a
        congr 1
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        change revReflectWalk d dir w_sub = w₂
        have hwt : w_sub = w₂' := funext hw_sub
        rw [hwt, revReflectWalk_involutive]
      exact hsnd ((n₁ + 1 + n₂) - 1 - n₁) hn₂_sub
        (fun j ↦ w ⟨n₁ + 1 + j.1, by omega⟩)
        (fun j ↦ joinWalk_add w₁ (dir, b) w₂' j.1 (by omega)) hw₂'
  exact h_eq (S.card / 2) hr_out _ (hk₀_eq _) _ _ _ _

private def middleCrossingEquiv {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) :
    FullWalkSigma m dir cut x y ≃ SplitWalkSigma m dir cut x y where
  toFun := splitWalk hm dir cut x y
  invFun := mergeWalk hm dir cut x y
  left_inv := mergeWalk_splitWalk hm dir cut x y
  right_inv := splitWalk_mergeWalk hm dir cut x y

/-! ### Section 2: Reflection Positivity of Random-Walk Kernels -/

private lemma ofReal_halfWalk_tsum {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (dir : Fin d)
    (cut : Fin m) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (r : ℕ) (u : TorusHalf d m dir cut) (v : TorusHalf d m dir cut) :
    let q_step : ℝ := lam / (2 * (d : ℝ))
    let ψ : ℝ := ∑' n : ℕ, ∑' q : Fin d → ℤ,
      q_step ^ n * (Fintype.card (HalfWalk m dir cut r u n v q) : ℝ)
    ENNReal.ofReal ψ =
      ∑' (p₁ : Σ n : ℕ, Σ q : Fin d → ℤ, HalfWalk m dir cut r u n v q),
        ENNReal.ofReal (q_step ^ p₁.1) := by
  intro q_step ψ
  have hq_nn : 0 ≤ q_step := by positivity
  have hterm_sum : ∀ n : ℕ, Summable (fun q : Fin d → ℤ ↦
      q_step ^ n * (Fintype.card (HalfWalk m dir cut r u n v q) : ℝ)) := fun n ↦ by
    let f_dom : (Fin d → ℤ) → ℝ := fun q ↦
      q_step ^ n * (walkCount d n (targetSite m dir cut r u + (2 * (m : ℤ)) • q -
        liftRight m dir cut v) : ℝ)
    have hinj_q : Function.Injective (fun q : Fin d → ℤ ↦
        targetSite m dir cut r u + (2 * (m : ℤ)) • q - liftRight m dir cut v) := by
      intro q₁ q₂ h
      have h1 : (2 * (m : ℤ)) • q₁ = (2 * (m : ℤ)) • q₂ := add_left_cancel (sub_left_inj.mp h)
      ext j; have hj := congr_fun h1 j; simp only [Pi.smul_apply, smul_eq_mul] at hj
      exact mul_left_cancel₀ (by omega : (2 * (m : ℤ)) ≠ 0) hj
    have hdom_sum : Summable f_dom :=
      ((summable_and_tsum_walkCount d n).1.comp_injective hinj_q).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hdom_sum
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [walkCount_eq_card_walks]
    let f : HalfWalk m dir cut r u n v q →
        { w : Fin n → Fin d × Bool //
          (∑ i : Fin n, walkStep d (w i)) =
            targetSite m dir cut r u + (2 * (m : ℤ)) • q - liftRight m dir cut v } :=
      fun ⟨w, _, hw⟩ ↦ ⟨w, by rw [walkPos_end] at hw; exact eq_sub_of_add_eq' hw⟩
    exact_mod_cast Fintype.card_le_of_injective f
      fun ⟨w₁, _⟩ ⟨w₂, _⟩ h ↦ Subtype.ext (by simpa [f] using h)
  have houter_sum : Summable (fun n : ℕ ↦ ∑' q : Fin d → ℤ,
      q_step ^ n * (Fintype.card (HalfWalk m dir cut r u n v q) : ℝ)) := by
    let g_dom : ℕ × (Fin d → ℤ) → ℝ := fun p ↦
      q_step ^ p.1 * (walkCount d p.1 (targetSite m dir cut r u + (2 * (m : ℤ)) • p.2 -
        liftRight m dir cut v) : ℝ)
    have hinj_nq : Function.Injective (fun p : ℕ × (Fin d → ℤ) ↦
        (targetSite m dir cut r u + (2 * (m : ℤ)) • p.2 - liftRight m dir cut v, p.1)) := by
      rintro ⟨n₁, q₁⟩ ⟨n₂, q₂⟩ h
      obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
      have h2 : (2 * (m : ℤ)) • q₁ = (2 * (m : ℤ)) • q₂ := add_left_cancel (sub_left_inj.mp h1)
      refine Prod.ext rfl (funext fun j ↦ ?_)
      have hj := congr_fun h2 j; simp only [Pi.smul_apply, smul_eq_mul] at hj
      exact mul_left_cancel₀ (by omega : (2 * (m : ℤ)) ≠ 0) hj
    have hprod_dom : Summable g_dom :=
      (summable_walkKernel_prod hd hlam0 hlam1).comp_injective hinj_nq
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun n ↦ ?_)
      hprod_dom.prod
    refine (hterm_sum n).tsum_le_tsum (fun q ↦ ?_)
      (hprod_dom.comp_injective (Prod.mk_right_injective n))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [walkCount_eq_card_walks]
    let f : HalfWalk m dir cut r u n v q →
        { w : Fin n → Fin d × Bool //
          (∑ i : Fin n, walkStep d (w i)) =
            targetSite m dir cut r u + (2 * (m : ℤ)) • q - liftRight m dir cut v } :=
      fun ⟨w, _, hw⟩ ↦ ⟨w, by rw [walkPos_end] at hw; exact eq_sub_of_add_eq' hw⟩
    exact_mod_cast Fintype.card_le_of_injective f
      fun ⟨w₁, _⟩ ⟨w₂, _⟩ h ↦ Subtype.ext (by simpa [f] using h)
  dsimp only [ψ]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) houter_sum]
  simp_rw [tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hterm_sum n)]
  refine tsum_congr fun q ↦ ?_
  rw [ENNReal.ofReal_mul (pow_nonneg hq_nn n), ENNReal.ofReal_natCast,
    tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private lemma ofReal_periodicCoupling_walkKernel_eq {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (dir : Fin d) (cut : Fin m) {c lam : ℝ} (hc : 0 ≤ c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (x y : TorusHalf d m dir cut) :
    let q_step : ℝ := lam / (2 * (d : ℝ))
    let ψ : (Σ r : ℕ, Σ u : TorusHalf d m dir cut, { b : Bool // isCrossingFrom m dir cut r u b }) →
        TorusHalf d m dir cut → ℝ :=
      fun ⟨r, u, _⟩ v ↦
        ∑' n : ℕ, ∑' q : Fin d → ℤ, q_step ^ n * (Fintype.card (HalfWalk m dir cut r u n v q) : ℝ)
    ENNReal.ofReal (periodicCoupling d (2 * m) (walkKernel d c lam)
        (x.1 - torusReflect dir cut y.1)) =
      ∑' i, ENNReal.ofReal ((c * q_step) * (ψ i x * ψ i y)) := by
  intro q_step ψ
  have hd0 : d ≠ 0 := hd.ne'
  have hq_nn : 0 ≤ q_step := by positivity
  have ha_nn : 0 ≤ c * q_step := mul_nonneg hc hq_nn
  have hψ_nn : ∀ i v, 0 ≤ ψ i v := fun ⟨r, u, _⟩ v ↦
    tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ by positivity
  rw [periodicCoupling_sub_torusReflect_eq hm (fun z ↦ by simp [hd0, walkCount_even]) dir cut x y]
  have hterm_z : ∀ z : Fin d → ℤ,
      ENNReal.ofReal (walkKernel d c lam (liftLeft m dir cut y + (2 * (m : ℤ)) • z -
        liftRight m dir cut x)) =
      ENNReal.ofReal c * ∑' N : ℕ, ENNReal.ofReal (q_step ^ N *
        (walkCount d N (liftLeft m dir cut y + (2 * (m : ℤ)) • z -
          liftRight m dir cut x) : ℝ)) := fun z ↦ by
    dsimp only [q_step]
    have hN_sum : Summable (fun N : ℕ ↦ (lam / (2 * (d : ℝ))) ^ N *
        (walkCount d N (liftLeft m dir cut y + (2 * (m : ℤ)) • z -
          liftRight m dir cut x) : ℝ)) :=
      (summable_walkKernel_prod hd hlam0 hlam1).comp_injective (Prod.mk_right_injective _)
    rw [walkKernel_apply, ite_eq_right hd0, ENNReal.ofReal_mul hc,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hN_sum]
  have hpc_summ : Summable (fun z : Fin d → ℤ ↦
      walkKernel d c lam (liftLeft m dir cut y + (2 * (m : ℤ)) • z - liftRight m dir cut x)) := by
    refine (summable_walkKernel c hlam0 hlam1).comp_injective fun z₁ z₂ h ↦ ?_
    have h2 : (2 * (m : ℤ)) • z₁ = (2 * (m : ℤ)) • z₂ := add_left_cancel (sub_left_inj.mp h)
    ext j; have hj := congr_fun h2 j; simp only [Pi.smul_apply, smul_eq_mul] at hj
    exact mul_left_cancel₀ (by omega : (2 * (m : ℤ)) ≠ 0) hj
  have hpc_nn : ∀ z : Fin d → ℤ,
      0 ≤ walkKernel d c lam (liftLeft m dir cut y + (2 * (m : ℤ)) • z - liftRight m dir cut x) :=
    fun z ↦ by
      rw [walkKernel_apply, ite_eq_right hd0]
      exact mul_nonneg hc (tsum_nonneg fun _ ↦ by positivity)
  rw [ENNReal.ofReal_tsum_of_nonneg hpc_nn hpc_summ]
  simp_rw [hterm_z, ENNReal.tsum_mul_left]
  rw [tsum_comm]
  have hcard_eq : ∀ (N : ℕ) (z : Fin d → ℤ),
      ENNReal.ofReal (q_step ^ N * (walkCount d N (liftLeft m dir cut y + (2 * (m : ℤ)) • z -
        liftRight m dir cut x) : ℝ)) =
      ∑' (_ : { w : Fin N → Fin d × Bool //
        walkPos (liftRight m dir cut x) w N = liftLeft m dir cut y + (2 * (m : ℤ)) • z }),
        ENNReal.ofReal (q_step ^ N) := fun N z ↦ by
    rw [walkCount_eq_card_walks]
    have heqv : { w : Fin N → Fin d × Bool //
        (∑ i : Fin N, walkStep d (w i)) =
          liftLeft m dir cut y + (2 * (m : ℤ)) • z - liftRight m dir cut x } ≃
        { w : Fin N → Fin d × Bool //
          walkPos (liftRight m dir cut x) w N = liftLeft m dir cut y + (2 * (m : ℤ)) • z } :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w, by rw [walkPos_end, hw]; abel⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w, by rw [walkPos_end] at hw; exact eq_sub_of_add_eq' hw⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr heqv, ENNReal.ofReal_mul (pow_nonneg hq_nn N), ENNReal.ofReal_natCast,
      tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  simp_rw [hcard_eq]
  have hfull : (∑' N : ℕ, ∑' z : Fin d → ℤ, ∑' (_ : { w : Fin N → Fin d × Bool //
      walkPos (liftRight m dir cut x) w N = liftLeft m dir cut y + (2 * (m : ℤ)) • z }),
      ENNReal.ofReal (q_step ^ N)) =
      ∑' p : FullWalkSigma m dir cut x y, ENNReal.ofReal (q_step ^ p.1) := by
    simp_rw [tsum_sigma']
  have hbij : (∑' p : FullWalkSigma m dir cut x y, ENNReal.ofReal (q_step ^ p.1)) =
      ∑' q : SplitWalkSigma m dir cut x y,
        ENNReal.ofReal (q_step ^ ((middleCrossingEquiv hm dir cut x y).symm q).1) :=
    ((middleCrossingEquiv hm dir cut x y).symm.tsum_eq
      (fun p : FullWalkSigma m dir cut x y ↦ ENNReal.ofReal (q_step ^ p.1))).symm
  rw [hfull, hbij]
  have hsymm_fst : ∀ q : SplitWalkSigma m dir cut x y,
      ((middleCrossingEquiv hm dir cut x y).symm q).1 = q.2.2.2.1.1 + 1 + q.2.2.2.2.1 := by
    rintro ⟨r, u, ⟨b, hb⟩, ⟨n₁, q₁, ⟨w₁, h₁⟩⟩, ⟨n₂, q₂, ⟨w₂, h₂⟩⟩⟩; rfl
  simp_rw [hsymm_fst]
  have hsplit_sum : ENNReal.ofReal c *
      (∑' q : SplitWalkSigma m dir cut x y,
        ENNReal.ofReal (q_step ^ (q.2.2.2.1.1 + 1 + q.2.2.2.2.1))) =
      ∑' i : (Σ r : ℕ, Σ u : TorusHalf d m dir cut, { b : Bool // isCrossingFrom m dir cut r u b }),
        ENNReal.ofReal c *
          ∑' (p₁ : Σ n₁ : ℕ, Σ q₁ : Fin d → ℤ, HalfWalk m dir cut i.1 i.2.1 n₁ x q₁)
            (p₂ : Σ n₂ : ℕ, Σ q₂ : Fin d → ℤ, HalfWalk m dir cut i.1 i.2.1 n₂ y q₂),
            ENNReal.ofReal (q_step ^ (p₁.1 + 1 + p₂.1)) := by
    let eSplit : SplitWalkSigma m dir cut x y ≃
        Σ i : (Σ r : ℕ, Σ u : TorusHalf d m dir cut,
          { b : Bool // isCrossingFrom m dir cut r u b }),
        (Σ n₁ : ℕ, Σ q₁ : Fin d → ℤ, HalfWalk m dir cut i.1 i.2.1 n₁ x q₁) ×
        (Σ n₂ : ℕ, Σ q₂ : Fin d → ℤ, HalfWalk m dir cut i.1 i.2.1 n₂ y q₂) :=
      { toFun := fun ⟨r, u, b, p⟩ ↦ ⟨⟨r, u, b⟩, p⟩
        invFun := fun ⟨⟨r, u, b⟩, p⟩ ↦ ⟨r, u, b, p⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
    rw [← eSplit.symm.tsum_eq
      (fun q : SplitWalkSigma m dir cut x y ↦
        ENNReal.ofReal (q_step ^ (q.2.2.2.1.1 + 1 + q.2.2.2.2.1)))]
    rw [tsum_sigma', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [tsum_prod']
    rfl
  rw [hsplit_sum]
  refine tsum_congr fun ⟨r, u, b⟩ ↦ ?_
  dsimp only
  rw [← ENNReal.tsum_mul_left, ENNReal.ofReal_mul ha_nn, ENNReal.ofReal_mul (hψ_nn ⟨r, u, b⟩ x),
    ofReal_halfWalk_tsum hd hm dir cut hlam0 hlam1 r u x,
    ofReal_halfWalk_tsum hd hm dir cut hlam0 hlam1 r u y,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p₁ ↦ ?_
  rw [← mul_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p₂ ↦ ?_
  change ENNReal.ofReal c * ENNReal.ofReal (q_step ^ (p₁.1 + 1 + p₂.1)) =
    ENNReal.ofReal (c * q_step) * ENNReal.ofReal (q_step ^ p₁.1) * ENNReal.ofReal (q_step ^ p₂.1)
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul ha_nn,
    ← ENNReal.ofReal_mul (mul_nonneg ha_nn (pow_nonneg hq_nn p₁.1))]
  congr 1; rw [pow_add, pow_add, pow_one]; ring

/-- Nearest-neighbour random-walk interaction `walkKernel d c lam` is reflection positive for
`0 ≤ c` and `0 ≤ lam < 1`. -/
theorem isReflectionPositiveKernel_walk {d ℓ : ℕ} {c lam : ℝ}
    (hc : 0 ≤ c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    IsReflectionPositiveKernel d ℓ (walkKernel d c lam) := by
  have heven : ∀ z, walkKernel d c lam (-z) = walkKernel d c lam z := fun z ↦ by
    by_cases hd0 : d = 0
    · simp [walkKernel_apply, hd0, neg_eq_zero]
    · simp [walkKernel_apply, hd0, walkCount_even]
  have hflip : ∀ dir z, walkKernel d c lam (Function.update z dir (-z dir)) =
      walkKernel d c lam z := fun dir z ↦ by
    by_cases hd0 : d = 0
    · exact Fin.elim0 (hd0 ▸ dir)
    · simp [walkKernel_apply, hd0, walkCount_flip_invariant]
  rcases eq_or_ne d 0 with rfl | hd0
  · refine ⟨heven, hflip, summable_walkKernel c hlam0 hlam1, fun _ _ _ dir ↦ Fin.elim0 dir⟩
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  refine IsReflectionPositiveKernel.of_nonneg_tsum heven hflip
    (summable_walkKernel c hlam0 hlam1) fun m _ hm dir cut ↦ ?_
  let I := Σ r : ℕ, Σ u : TorusHalf d m dir cut, { b : Bool // isCrossingFrom m dir cut r u b }
  let q_step : ℝ := lam / (2 * (d : ℝ))
  have hq_nn : 0 ≤ q_step := by positivity
  let p : I → ℝ := fun ⟨r, _, _⟩ ↦ (1 / 2 : ℝ) ^ (r + 1)
  have hp_pos : ∀ i : I, 0 < p i := fun _ ↦ by positivity
  have hp_sum : Summable p := by
    let B := (Fin d → Fin (2 * m)) × Bool
    have hgeom : Summable (fun r : ℕ ↦ (Fintype.card B : ℝ) * (1 / 2 : ℝ) ^ (r + 1)) := by
      have h0 : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      refine ((h0.mul_left (1 / 2 : ℝ)).mul_left (Fintype.card B : ℝ)).congr fun r ↦ ?_
      rw [pow_succ]; ring
    have hprod : Summable (fun x : ℕ × B ↦ (1 / 2 : ℝ) ^ (x.1 + 1)) := by
      refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).2
        ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      simpa [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hgeom
    let inj : I → ℕ × B := fun ⟨r, u, ⟨b, _⟩⟩ ↦ (r, (u.1, b))
    have hinj : Function.Injective inj := by
      rintro ⟨r₁, u₁, ⟨b₁, _⟩⟩ ⟨r₂, u₂, ⟨b₂, _⟩⟩ h
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
      obtain ⟨h21, rfl⟩ := Prod.ext_iff.mp h2
      have hu : u₁ = u₂ := Subtype.ext h21
      subst hu; rfl
    exact hprod.comp_injective hinj
  let a : I → ℝ := fun _ ↦ c * q_step
  have ha_nn : ∀ i : I, 0 ≤ a i := fun _ ↦ mul_nonneg hc hq_nn
  let ψ : I → TorusHalf d m dir cut → ℝ := fun ⟨r, u, _⟩ v ↦
    ∑' n : ℕ, ∑' q : Fin d → ℤ, q_step ^ n * (Fintype.card (HalfWalk m dir cut r u n v q) : ℝ)
  have hψ_nn : ∀ (i : I) (v : TorusHalf d m dir cut), 0 ≤ ψ i v := fun ⟨r, u, _⟩ v ↦
    tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ by positivity
  have hsum_xy : ∀ x y : TorusHalf d m dir cut, Summable (fun i : I ↦ a i * (ψ i x * ψ i y)) :=
    fun x y ↦ by
      have heq := ofReal_periodicCoupling_walkKernel_eq hd hm dir cut hc hlam0 hlam1 x y
      have hne_top : (∑' i : I, ENNReal.ofReal (a i * (ψ i x * ψ i y))) ≠ ⊤ := by
        change (∑' i : I, ENNReal.ofReal ((c * q_step) * (ψ i x * ψ i y))) ≠ ⊤
        rw [← heq]; exact ENNReal.ofReal_ne_top
      exact (ENNReal.summable_toReal hne_top).congr fun i ↦
        ENNReal.toReal_ofReal (mul_nonneg (ha_nn i) (mul_nonneg (hψ_nn i x) (hψ_nn i y)))
  refine ⟨I, inferInstance, p, a, ψ, hp_pos, hp_sum, ha_nn, hsum_xy, fun x y ↦ ?_⟩
  have heq := ofReal_periodicCoupling_walkKernel_eq hd hm dir cut hc hlam0 hlam1 x y
  change ENNReal.ofReal (periodicCoupling d (2 * m) (walkKernel d c lam)
      (x.1 - torusReflect dir cut y.1)) = ∑' i : I, ENNReal.ofReal (a i * (ψ i x * ψ i y)) at heq
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i ↦ mul_nonneg (ha_nn i) (mul_nonneg (hψ_nn i x) (hψ_nn i y))) (hsum_xy x y)] at heq
  have hpc_nn : 0 ≤ periodicCoupling d (2 * m) (walkKernel d c lam)
      (x.1 - torusReflect dir cut y.1) := by
    rw [periodicCoupling_def]
    exact tsum_nonneg fun z ↦ by
      rw [walkKernel_apply, ite_eq_right hd0]
      exact mul_nonneg hc (tsum_nonneg fun _ ↦ by positivity)
  have hsum_nn : 0 ≤ ∑' i : I, a i * (ψ i x * ψ i y) :=
    tsum_nonneg fun i ↦ mul_nonneg (ha_nn i) (mul_nonneg (hψ_nn i x) (hψ_nn i y))
  have htoReal := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal hpc_nn, ENNReal.toReal_ofReal hsum_nn] at htoReal

/-! ### Section 3: Odd-Mesh Lattice Subsampling -/

/-- Odd-integer subsampling `z ↦ J (((2 * k + 1 : ℕ) : ℤ) • z)` preserves reflection
positivity: if `J` is reflection positive at scale `ℓ * (2 * k + 1)`, then its `(2 * k + 1)`-mesh
subsampling is reflection positive at scale `ℓ`. -/
theorem isReflectionPositiveKernel_oddScale {d ℓ : ℕ} (k : ℕ) {J : (Fin d → ℤ) → ℝ}
    (hJ : IsReflectionPositiveKernel d (ℓ * (2 * k + 1)) J) :
    IsReflectionPositiveKernel d ℓ (fun z ↦ J (((2 * k + 1 : ℕ) : ℤ) • z)) := by
  let M : ℕ := 2 * k + 1
  have hM_pos : 0 < M := by omega
  have hM_ne : (M : ℤ) ≠ 0 := by omega
  have heven : ∀ z, J ((M : ℤ) • (-z)) = J ((M : ℤ) • z) := fun z ↦ by
    rw [smul_neg, hJ.even]
  have hflip : ∀ dir z, J ((M : ℤ) • Function.update z dir (-z dir)) = J ((M : ℤ) • z) :=
    fun dir z ↦ by
      have hupd : (M : ℤ) • Function.update z dir (-z dir) =
          Function.update ((M : ℤ) • z) dir (-(((M : ℤ) • z) dir)) := by
        ext j; by_cases hj : j = dir <;> simp [hj]
      rw [hupd, hJ.flip_invariant]
  have hsumm : Summable (fun z ↦ J ((M : ℤ) • z)) := by
    refine hJ.summable.comp_injective fun z₁ z₂ h ↦ funext fun j ↦ ?_
    exact mul_left_cancel₀ hM_ne (congr_fun h j)
  refine ⟨heven, hflip, hsumm, fun m hℓ hm dir cut ↦ ?_⟩
  let m' : ℕ := m * M
  have hm' : 0 < m' := Nat.mul_pos hm hM_pos
  have hℓ' : ℓ * (2 * k + 1) = 2 * m' := by rw [hℓ]; dsimp only [m', M]; ring
  let cut' : Fin m' := ⟨M * cut.1, by have := cut.isLt; dsimp only [m']; nlinarith⟩
  obtain ⟨I, _, μ, _, φ', hmeas', hbd', heq'⟩ := hJ.exists_integral_rep m' hℓ' hm' dir cut'
  have h2m' : 2 * m' = M * (2 * m) := by dsimp only [m']; ring
  let liftSite : TorusSite d (2 * m) → TorusSite d (2 * m') := fun x j ↦
    ⟨M * (x j : ℕ) + k, by
      have hx : (x j : ℕ) < 2 * m := (x j).isLt
      have hbound : M * (x j : ℕ) + k ≤ M * (2 * m - 1) + k := by
        gcongr; omega
      have hM_mul : M * (2 * m - 1) + k < M * (2 * m) := by
        have h1 : M * (2 * m - 1) + M = M * (2 * m) := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        dsimp only [M] at h1 ⊢; omega
      exact (hbound.trans_lt hM_mul).trans_eq h2m'.symm⟩
  have hcoord : ∀ x : TorusSite d (2 * m),
      torusHalfCoord dir cut' (liftSite x) = M * torusHalfCoord dir cut x + k := fun x ↦ by
    rw [torusHalfCoord_def, torusHalfCoord_def]
    dsimp only [liftSite, cut']
    have hsplit : M * (x dir : ℕ) + k + 2 * m' - M * (cut : ℕ) =
        M * ((x dir : ℕ) + 2 * m - (cut : ℕ)) + k := by
      have hc1 : (cut : ℕ) ≤ (x dir : ℕ) + 2 * m := by have := cut.isLt; omega
      rw [h2m', Nat.add_right_comm, ← Nat.mul_add,
        Nat.sub_add_comm (Nat.mul_le_mul_left M hc1), ← Nat.mul_sub]
    rw [hsplit]
    have hr_lt : ((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
    have hdiv_mod : (x dir : ℕ) + 2 * m - (cut : ℕ) =
        2 * m * (((x dir : ℕ) + 2 * m - (cut : ℕ)) / (2 * m)) +
          ((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m) := (Nat.div_add_mod _ _).symm
    have hnum : M * ((x dir : ℕ) + 2 * m - (cut : ℕ)) + k =
        (M * (((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m)) + k) +
          2 * m' * (((x dir : ℕ) + 2 * m - (cut : ℕ)) / (2 * m)) := by
      conv_lhs => rw [hdiv_mod]
      rw [h2m']; ring
    have hlt_rem : M * (((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m)) + k < 2 * m' := by
      have h1 : M * (((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m)) + k ≤
          M * (2 * m - 1) + k := by gcongr; omega
      have h2 : M * (2 * m - 1) + k < M * (2 * m) := by
        have hm1 : M * (2 * m - 1) + M = M * (2 * m) := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        dsimp only [M] at hm1 ⊢; omega
      exact (h1.trans_lt h2).trans_eq h2m'.symm
    rw [hnum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
  let ι : TorusHalf d m dir cut → TorusHalf d m' dir cut' := fun x ↦
    ⟨liftSite x.1, by
      change torusHalfCoord dir cut' (liftSite x.1) < m'
      rw [hcoord x.1]
      have hx : torusHalfCoord dir cut x.1 < m := torusHalf_lt dir cut x
      have h1 : M * torusHalfCoord dir cut x.1 + k ≤ M * (m - 1) + k := by gcongr; omega
      have h2 : M * (m - 1) + k < m' := by
        have hm1 : M * (m - 1) + M = M * m := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        dsimp only [m', M] at hm1 ⊢; nlinarith
      exact h1.trans_lt h2⟩
  refine ⟨I, inferInstance, μ, inferInstance, fun i x ↦ φ' i (ι x),
    fun x ↦ hmeas' (ι x), fun i x ↦ hbd' i (ι x), fun x y ↦ ?_⟩
  rw [← heq' (ι x) (ι y), periodicCoupling_def, periodicCoupling_def]
  have hdiff_val : ∀ j : Fin d,
      (((ι x).1 - torusReflect dir cut' (ι y).1) j : Fin (2 * m')) =
        M * (((x.1 - torusReflect dir cut y.1) j : Fin (2 * m)) : ℕ) := fun j ↦ by
    by_cases hj : j = dir
    · subst hj
      rw [sub_torusReflect_dir_val j cut' (ι x) (ι y), sub_torusReflect_dir_val j cut x y]
      change torusHalfCoord j cut' (liftSite x.1) + torusHalfCoord j cut' (liftSite y.1) + 1 = _
      rw [hcoord x.1, hcoord y.1]
      dsimp only [M]; ring
    · simp only [Pi.sub_apply, torusReflect_apply_ne _ _ _ hj]
      let : NeZero (2 * m) := ⟨by omega⟩
      let : NeZero (2 * m') := ⟨by omega⟩
      rw [Fin.val_sub, Fin.val_sub]
      change (2 * m' - (liftSite y.1 j : ℕ) + (liftSite x.1 j : ℕ)) % (2 * m') =
        M * ((2 * m - (y.1 j : ℕ) + (x.1 j : ℕ)) % (2 * m))
      dsimp only [liftSite]
      have hy : (y.1 j : ℕ) < 2 * m := (y.1 j).isLt
      have hle : M * (y.1 j : ℕ) + k ≤ M * (2 * m) := by dsimp only [M]; nlinarith
      have hnum : 2 * m' - (M * (y.1 j : ℕ) + k) + (M * (x.1 j : ℕ) + k) =
          M * (2 * m - (y.1 j : ℕ) + (x.1 j : ℕ)) := by
        rw [h2m']; zify [hle, hy.le]; dsimp only [M]; ring
      rw [hnum, h2m', Nat.mul_mod_mul_left]
  refine tsum_congr fun z ↦ congrArg J (funext fun j ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [hdiff_val j]
  dsimp only [M, m']
  push_cast
  ring

/-- Odd-mesh scaled nearest-neighbour random-walk interactions
`z ↦ walkKernel d c lam ((2*k+1) • z)` are reflection positive at every scale `ℓ` whenever
`0 ≤ c` and `0 ≤ lam < 1`. -/
theorem isReflectionPositiveKernel_oddScale_walk {d ℓ : ℕ} (k : ℕ) {c lam : ℝ}
    (hc : 0 ≤ c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    IsReflectionPositiveKernel d ℓ (fun z ↦ walkKernel d c lam (((2 * k + 1 : ℕ) : ℤ) • z)) :=
  isReflectionPositiveKernel_oddScale k (isReflectionPositiveKernel_walk hc hlam0 hlam1)

end QuantumSpin
