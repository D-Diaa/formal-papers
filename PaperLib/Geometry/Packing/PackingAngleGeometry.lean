module

public import PaperLib.Geometry.Packing.OrientedPackingRigidity

/-!
# Euclidean Angle and Cyclic Permutation Helpers for Circle Packings

This module collects elementary complex-plane angle identities and finite permutation cycle
equivalences used to establish boundary winding and univalence of developing circle packings:
1. `permCycleEquiv`: bijection between `Fin (Function.minimalPeriod σ x)` and the `σ`-cycle of `x`.
2. `sum_ccwAngle_triangle_eq_pi`: interior CCW angles of a positively oriented triangle sum to `π`.
3. `horocycle_pair_turning_angle`: turning-angle identity for two externally tangent horocycles.
4. `ccwAngle_outer_inner_dart_lt`: strict radial ordering of inner neighbor rays at a boundary
   horocycle relative to its outward boundary tangency direction.
5. `sum_ccwAngle_cycle_converse`: a cyclic sequence of nonzero rays with positive consecutive CCW
   angles summing to `2π` is strictly cyclically CCW-ordered.
-/

public section

namespace PaperLib.CirclePacking

open Equiv PlanarPacking

section AngleHelpers

private lemma eq_zero_of_exp_mul_I_eq_one {θ : ℝ}
    (hlo : -2 * Real.pi < θ) (hhi : θ < 2 * Real.pi)
    (hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1) : θ = 0 := by
  have hre : Real.cos θ = 1 := by
    have := congrArg Complex.re hexp
    rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
  have him : Real.sin θ = 0 := by
    have := congrArg Complex.im hexp
    rwa [Complex.exp_ofReal_mul_I_im, Complex.one_im] at this
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · rcases lt_trichotomy θ (-Real.pi) with hlt | rfl | hgt
    · have hsin : Real.sin (θ + 2 * Real.pi) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_add_two_pi] at hsin; linarith
    · rw [Real.cos_neg, Real.cos_pi] at hre; linarith
    · have hsin : Real.sin (-θ) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hsin; linarith
  · rfl
  · rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
    · have := Real.sin_pos_of_pos_of_lt_pi hpos hlt; linarith
    · rw [Real.cos_pi] at hre; linarith
    · have hsin : Real.sin (θ - Real.pi) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hsin; linarith

private lemma eq_of_exp_mul_I_eq_of_Ioo {α β : ℝ}
    (hdiff_lo : -2 * Real.pi < α - β) (hdiff_hi : α - β < 2 * Real.pi)
    (hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I)) :
    α = β := by
  have h1 : Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show ((α - β : ℝ) : ℂ) * Complex.I = (α : ℂ) * Complex.I - (β : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
  linarith [eq_zero_of_exp_mul_I_eq_one hdiff_lo hdiff_hi h1]

lemma unitDir_neg {z : ℂ} (hz : z ≠ 0) : unitDir (-z) = -unitDir z := by
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  rw [unitDir_def, unitDir_def, ite_eq_right (fun h ↦ absurd h hnz),
    ite_eq_right (fun h ↦ absurd h hz), norm_neg, neg_div]

lemma unitDir_unitDir (z : ℂ) : unitDir (unitDir z) = unitDir z := by
  rw [unitDir_def, ite_eq_right (fun h ↦ absurd h (unitDir_ne_zero z)),
    norm_unitDir, Complex.ofReal_one, div_one]

lemma ccwAngle_unitDir_left {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) :
    ccwAngle (unitDir z₁) z₂ = ccwAngle z₁ z₂ := by
  have h1 : z₁ = (‖z₁‖ : ℂ) * unitDir z₁ := (norm_mul_unitDir z₁).symm
  have hpos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  have h := ccwAngle_pos_smul hpos one_pos (z₁ := unitDir z₁) (z₂ := z₂)
  rw [← h1, Complex.ofReal_one, one_mul] at h
  exact h.symm

lemma ccwAngle_unitDir_right {z₁ z₂ : ℂ} (hz₂ : z₂ ≠ 0) :
    ccwAngle z₁ (unitDir z₂) = ccwAngle z₁ z₂ := by
  have h2 : z₂ = (‖z₂‖ : ℂ) * unitDir z₂ := (norm_mul_unitDir z₂).symm
  have hpos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have h := ccwAngle_pos_smul one_pos hpos (z₁ := z₁) (z₂ := unitDir z₂)
  rw [← h2, Complex.ofReal_one, one_mul] at h
  exact h.symm

lemma ccwAngle_eq_pi_of_unitDir_eq_neg {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hneg : unitDir z₂ = -unitDir z₁) : ccwAngle z₁ z₂ = Real.pi := by
  refine ccwAngle_eq_of_exp_eq hz₁ hz₂ Real.pi_pos.le (by linarith [Real.pi_pos]) ?_
  rw [hneg, neg_div, div_self (unitDir_ne_zero z₁), Complex.exp_pi_mul_I]

lemma pi_lt_ccwAngle_of_im_conj_mul_neg {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (him : (starRingEnd ℂ z₁ * z₂).im < 0) :
    Real.pi < ccwAngle z₁ z₂ := by
  have hnn := ccwAngle_nonneg z₁ z₂
  have hdiv := unitDir_div_eq_exp_ccwAngle hz₁ hz₂
  have hmul : starRingEnd ℂ (unitDir z₁) * unitDir z₂ =
      Complex.exp ((ccwAngle z₁ z₂ : ℂ) * Complex.I) := by
    have hu1 : unitDir z₁ * starRingEnd ℂ (unitDir z₁) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitDir z₁]; norm_num
    rw [← hdiv, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hu1, mul_comm]
  have hsin_eq : (starRingEnd ℂ z₁ * z₂).im =
      ‖z₁‖ * ‖z₂‖ * Real.sin (ccwAngle z₁ z₂) := by
    have hz1_eq : z₁ = (‖z₁‖ : ℂ) * unitDir z₁ := (norm_mul_unitDir z₁).symm
    have hz2_eq : z₂ = (‖z₂‖ : ℂ) * unitDir z₂ := (norm_mul_unitDir z₂).symm
    have hprod : starRingEnd ℂ z₁ * z₂ =
        ((‖z₁‖ * ‖z₂‖ : ℝ) : ℂ) * Complex.exp ((ccwAngle z₁ z₂ : ℂ) * Complex.I) := by
      conv_lhs => rw [hz1_eq, hz2_eq]
      rw [map_mul, Complex.conj_ofReal, ← hmul]; push_cast; ring
    rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hsin_neg : Real.sin (ccwAngle z₁ z₂) < 0 := by
    have hnp : 0 < ‖z₁‖ * ‖z₂‖ := mul_pos (norm_pos_iff.mpr hz₁) (norm_pos_iff.mpr hz₂)
    nlinarith
  by_contra hle
  push Not at hle
  linarith [Real.sin_nonneg_of_nonneg_of_le_pi hnn hle]

/-- Equivalence between `Fin (Function.minimalPeriod σ x)` and the `σ`-cycle `{y | σ.SameCycle x y}`
for a permutation `σ` of a finite type. -/
noncomputable def permCycleEquiv {α : Type*} [Finite α] (σ : Perm α) (x : α) :
    Fin (Function.minimalPeriod σ x) ≃ {y : α // σ.SameCycle x y} := by
  let L := Function.minimalPeriod σ x
  have hper : x ∈ Function.periodicPts σ := σ.injective.mem_periodicPts x
  have hL_pos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hL_eq : (σ ^ L) x = x := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  refine Equiv.ofBijective (fun i : Fin L ↦
    ⟨(σ ^ i.1) x, ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩⟩) ⟨?_, ?_⟩
  · intro i j hij
    have h1 : σ^[i.1] x = σ^[j.1] x := by
      simpa [Perm.coe_pow] using congrArg Subtype.val hij
    by_contra hne
    have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    have hdiff : ∀ a b : ℕ, a < b → b < L → σ^[a] x = σ^[b] x → False := by
      intro a b hab hbL heq
      have hfix : σ^[b - a] x = x := by
        have hpow : (σ ^ a) x = (σ ^ b) x := by simpa [Perm.coe_pow] using heq
        have hmul : (σ ^ a) ((σ ^ (b - a)) x) = (σ ^ a) x := by
          rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, ← hpow]
        simpa [Perm.coe_pow] using (σ ^ a).injective hmul
      have hle : L ≤ b - a :=
        Nat.le_of_dvd (by omega) (Function.IsPeriodicPt.minimalPeriod_dvd hfix)
      omega
    rcases lt_or_gt_of_ne hne_val with h | h
    · exact hdiff i.1 j.1 h j.2 h1
    · exact hdiff j.1 i.1 h i.2 h1.symm
  · rintro ⟨y, ⟨m, hm⟩⟩
    have hm_mod : (σ ^ (m % (L : ℤ))) x = y := by
      have hdiv := Int.mul_ediv_add_emod m (L : ℤ)
      have hpowL : (σ ^ ((L : ℤ) * (m / (L : ℤ)))) x = x := by
        rw [zpow_mul, zpow_natCast]
        have hfix : ∀ n : ℤ, ((σ ^ L) ^ n) x = x := fun n ↦
          Int.induction_on n (by simp)
            (fun k ih ↦ by rw [zpow_add_one, Perm.mul_apply, hL_eq, ih])
            (fun k ih ↦ by
              have hinv : (σ ^ L)⁻¹ x = x := (σ ^ L).injective (by simp [hL_eq])
              rw [zpow_sub_one, Perm.mul_apply, hinv, ih])
        exact hfix (m / (L : ℤ))
      calc (σ ^ (m % (L : ℤ))) x
          = (σ ^ (m % (L : ℤ))) ((σ ^ ((L : ℤ) * (m / (L : ℤ)))) x) := by rw [hpowL]
        _ = (σ ^ ((L : ℤ) * (m / (L : ℤ)) + m % (L : ℤ))) x := by
              rw [← Perm.mul_apply, ← zpow_add, add_comm]
        _ = (σ ^ m) x := by rw [hdiv]
        _ = y := hm
    have hnn : 0 ≤ m % (L : ℤ) := Int.emod_nonneg m (by omega)
    have hlt : m % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos m (by omega)
    refine ⟨⟨(m % (L : ℤ)).toNat, by omega⟩, Subtype.ext ?_⟩
    dsimp only
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, hm_mod]

lemma permCycleEquiv_apply {α : Type*} [Finite α] (σ : Perm α) (x : α)
    (i : Fin (Function.minimalPeriod σ x)) :
    (permCycleEquiv σ x i).1 = (σ ^ i.1) x := by
  rfl

lemma permCycleEquiv_next {α : Type*} [Finite α] (σ : Perm α) (x : α)
    (i : Fin (Function.minimalPeriod σ x)) :
    σ (permCycleEquiv σ x i).1 =
      (permCycleEquiv σ x ⟨(i.1 + 1) % Function.minimalPeriod σ x,
        Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts
          (σ.injective.mem_periodicPts x))⟩).1 := by
  have hL_eq : (σ ^ Function.minimalPeriod σ x) x = x := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  simp only [permCycleEquiv_apply]
  by_cases hlt : i.1 + 1 < Function.minimalPeriod σ x
  · rw [Nat.mod_eq_of_lt hlt, pow_succ', Perm.mul_apply]
  · have heq : i.1 + 1 = Function.minimalPeriod σ x := by have := i.2; omega
    rw [heq, Nat.mod_self, pow_zero, Perm.one_apply]
    calc σ ((σ ^ i.1) x) = (σ ^ (i.1 + 1)) x := by rw [pow_succ', Perm.mul_apply]
      _ = (σ ^ Function.minimalPeriod σ x) x := by rw [heq]
      _ = x := hL_eq

/-- For any positively oriented Euclidean triangle `(a, b, d)`, the three interior CCW angles sum
to `π`. -/
lemma sum_ccwAngle_triangle_eq_pi {a b d : ℂ} (hpos : IsPosOrientedTriple a b d) :
    ccwAngle (b - a) (d - a) + ccwAngle (d - b) (a - b) + ccwAngle (a - d) (b - d) = Real.pi := by
  have hpos1 : IsPosOrientedTriple b d a := (isPosOrientedTriple_cyc a b d).mp hpos
  have hpos2 : IsPosOrientedTriple d a b := (isPosOrientedTriple_cyc b d a).mp hpos1
  rw [isPosOrientedTriple_def] at hpos hpos1 hpos2
  have hne_ba : b - a ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul, Complex.zero_im] at hpos; exact lt_irrefl 0 hpos
  have hne_da : d - a ≠ 0 := by
    intro h; rw [h, mul_zero, Complex.zero_im] at hpos; exact lt_irrefl 0 hpos
  have hne_db : d - b ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul, Complex.zero_im] at hpos1; exact lt_irrefl 0 hpos1
  have hne_ab : a - b ≠ 0 := by
    intro h; rw [h, mul_zero, Complex.zero_im] at hpos1; exact lt_irrefl 0 hpos1
  have hne_ad : a - d ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul, Complex.zero_im] at hpos2; exact lt_irrefl 0 hpos2
  have hne_bd : b - d ≠ 0 := by
    intro h; rw [h, mul_zero, Complex.zero_im] at hpos2; exact lt_irrefl 0 hpos2
  have hα := (im_conj_mul_pos_iff_ccwAngle_lt_pi hne_ba hne_da).mp hpos
  have hβ := (im_conj_mul_pos_iff_ccwAngle_lt_pi hne_db hne_ab).mp hpos1
  have hγ := (im_conj_mul_pos_iff_ccwAngle_lt_pi hne_ad hne_bd).mp hpos2
  have hexp :
      Complex.exp (((ccwAngle (b - a) (d - a) + ccwAngle (d - b) (a - b) +
          ccwAngle (a - d) (b - d) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      ← unitDir_div_eq_exp_ccwAngle hne_ba hne_da,
      ← unitDir_div_eq_exp_ccwAngle hne_db hne_ab,
      ← unitDir_div_eq_exp_ccwAngle hne_ad hne_bd,
      Complex.exp_pi_mul_I]
    have h1 : unitDir (a - b) = -unitDir (b - a) := by
      rw [show a - b = -(b - a) by ring]; exact unitDir_neg hne_ba
    have h2 : unitDir (b - d) = -unitDir (d - b) := by
      rw [show b - d = -(d - b) by ring]; exact unitDir_neg hne_db
    have h3 : unitDir (a - d) = -unitDir (d - a) := by
      rw [show a - d = -(d - a) by ring]; exact unitDir_neg hne_da
    rw [h1, h2, h3]
    have hu1 : unitDir (b - a) ≠ 0 := unitDir_ne_zero (b - a)
    have hu2 : unitDir (d - a) ≠ 0 := unitDir_ne_zero (d - a)
    have hu3 : unitDir (d - b) ≠ 0 := unitDir_ne_zero (d - b)
    field_simp [hu1, hu2, hu3]
  exact eq_of_exp_mul_I_eq_of_Ioo (by linarith [hα.1, hβ.1, hγ.1])
    (by linarith [hα.2, hβ.2, hγ.2]) hexp

/-- For two externally tangent horocycles `(c₀, r₀)` and `(c₁, r₁)` internally tangent to `∂𝔻`,
their outward boundary tangency directions `u₀ = unitDir c₀` and `u₁ = unitDir c₁` satisfy
`u₀ ≠ u₁` and `ccwAngle u₀ (c₁ - c₀) + ccwAngle (c₀ - c₁) u₁ = π + ccwAngle u₀ u₁`. -/
lemma horocycle_pair_turning_angle {c₀ c₁ : ℂ} {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hb₀ : ‖c₀‖ + r₀ = 1) (hb₁ : ‖c₁‖ + r₁ = 1)
    (htang : dist c₀ c₁ = r₀ + r₁) :
    unitDir c₀ ≠ unitDir c₁ ∧
      ccwAngle (unitDir c₀) (c₁ - c₀) + ccwAngle (c₀ - c₁) (unitDir c₁) =
        Real.pi + ccwAngle (unitDir c₀) (unitDir c₁) := by
  have hnorm_sub : ‖c₁ - c₀‖ = r₀ + r₁ := by rwa [dist_comm, dist_eq_norm] at htang
  have htri : ‖c₁ - c₀‖ ≤ ‖c₁‖ + ‖c₀‖ := by
    simpa [sub_eq_add_neg, norm_neg] using norm_add_le c₁ (-c₀)
  have hr₀_lt1 : r₀ < 1 := by linarith
  have hr₁_lt1 : r₁ < 1 := by linarith
  have he_ne : c₁ - c₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have he_rev_ne : c₀ - c₁ ≠ 0 := by intro h; exact he_ne (by linear_combination -h)
  set u₀ := unitDir c₀
  set u₁ := unitDir c₁
  have hu₀_ne : u₀ ≠ 0 := unitDir_ne_zero c₀
  have hu₁_ne : u₁ ≠ 0 := unitDir_ne_zero c₁
  have hc₀_eq : c₀ = ((1 - r₀ : ℝ) : ℂ) * u₀ := by
    have : ‖c₀‖ = 1 - r₀ := by linarith
    rw [← this, norm_mul_unitDir]
  have hc₁_eq : c₁ = ((1 - r₁ : ℝ) : ℂ) * u₁ := by
    have : ‖c₁‖ = 1 - r₁ := by linarith
    rw [← this, norm_mul_unitDir]
  have hu_ne : u₀ ≠ u₁ := by
    intro heq
    have hdiff : c₁ - c₀ = ((r₀ - r₁ : ℝ) : ℂ) * u₀ := by
      rw [hc₁_eq, hc₀_eq, ← heq]; push_cast; ring
    have hn : ‖c₁ - c₀‖ = |r₀ - r₁| := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_unitDir c₀, mul_one]
    rcases le_total r₀ r₁ with h | h
    · rw [abs_of_nonpos (by linarith)] at hn; linarith
    · rw [abs_of_nonneg (by linarith)] at hn; linarith
  refine ⟨hu_ne, ?_⟩
  have hφ_pos : 0 < ccwAngle u₀ u₁ := by
    refine lt_of_le_of_ne (ccwAngle_nonneg u₀ u₁) fun h ↦ hu_ne ?_
    have h0 := (ccwAngle_eq_zero_iff_unitDir_eq hu₀_ne hu₁_ne).mp h.symm
    rwa [unitDir_unitDir c₀, unitDir_unitDir c₁] at h0
  have hφ_lt : ccwAngle u₀ u₁ < 2 * Real.pi := ccwAngle_lt_two_pi u₀ u₁
  have him_e : (starRingEnd ℂ u₀ * (c₁ - c₀)).im = (1 - r₁) * (starRingEnd ℂ u₀ * u₁).im := by
    have hcu0 : starRingEnd ℂ u₀ * u₀ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitDir c₀]; norm_num
    have hcalc : starRingEnd ℂ u₀ * (c₁ - c₀) =
        ((1 - r₁ : ℝ) : ℂ) * (starRingEnd ℂ u₀ * u₁) - ((1 - r₀ : ℝ) : ℂ) := by
      rw [hc₁_eq, hc₀_eq, mul_sub]
      calc starRingEnd ℂ u₀ * (((1 - r₁ : ℝ) : ℂ) * u₁) -
            starRingEnd ℂ u₀ * (((1 - r₀ : ℝ) : ℂ) * u₀)
          = ((1 - r₁ : ℝ) : ℂ) * (starRingEnd ℂ u₀ * u₁) -
            ((1 - r₀ : ℝ) : ℂ) * (starRingEnd ℂ u₀ * u₀) := by ring
        _ = ((1 - r₁ : ℝ) : ℂ) * (starRingEnd ℂ u₀ * u₁) - ((1 - r₀ : ℝ) : ℂ) := by
            rw [hcu0, mul_one]
    rw [hcalc, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  have him_er : (starRingEnd ℂ (c₀ - c₁) * u₁).im = (1 - r₀) * (starRingEnd ℂ u₀ * u₁).im := by
    have hcu1 : starRingEnd ℂ u₁ * u₁ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitDir c₁]; norm_num
    have hcalc : starRingEnd ℂ (c₀ - c₁) * u₁ =
        ((1 - r₀ : ℝ) : ℂ) * (starRingEnd ℂ u₀ * u₁) - ((1 - r₁ : ℝ) : ℂ) := by
      rw [hc₀_eq, hc₁_eq, map_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        sub_mul]
      calc ((1 - r₀ : ℝ) : ℂ) * starRingEnd ℂ u₀ * u₁ -
            ((1 - r₁ : ℝ) : ℂ) * starRingEnd ℂ u₁ * u₁
          = ((1 - r₀ : ℝ) : ℂ) * (starRingEnd ℂ u₀ * u₁) -
            ((1 - r₁ : ℝ) : ℂ) * (starRingEnd ℂ u₁ * u₁) := by ring
        _ = ((1 - r₀ : ℝ) : ℂ) * (starRingEnd ℂ u₀ * u₁) - ((1 - r₁ : ℝ) : ℂ) := by
            rw [hcu1, mul_one]
    rw [hcalc, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  have hexp :
      Complex.exp (((ccwAngle u₀ (c₁ - c₀) + ccwAngle (c₀ - c₁) u₁ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi + ccwAngle u₀ u₁ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      ← unitDir_div_eq_exp_ccwAngle hu₀_ne he_ne,
      ← unitDir_div_eq_exp_ccwAngle he_rev_ne hu₁_ne,
      ← unitDir_div_eq_exp_ccwAngle hu₀_ne hu₁_ne,
      Complex.exp_pi_mul_I, unitDir_unitDir c₀, unitDir_unitDir c₁]
    have hneg : unitDir (c₀ - c₁) = -unitDir (c₁ - c₀) := by
      rw [show c₀ - c₁ = -(c₁ - c₀) by ring]; exact unitDir_neg he_ne
    rw [hneg]
    have hue : unitDir (c₁ - c₀) ≠ 0 := unitDir_ne_zero (c₁ - c₀)
    field_simp [hu₀_ne, hue]
  rcases lt_trichotomy (ccwAngle u₀ u₁) Real.pi with hlt | heq | hgt
  · have him_u : 0 < (starRingEnd ℂ u₀ * u₁).im :=
      (im_conj_mul_pos_iff_ccwAngle_lt_pi hu₀_ne hu₁_ne).mpr ⟨hφ_pos, hlt⟩
    have h1 := (im_conj_mul_pos_iff_ccwAngle_lt_pi hu₀_ne he_ne).mp
      (by rw [him_e]; exact mul_pos (by linarith) him_u)
    have h2 := (im_conj_mul_pos_iff_ccwAngle_lt_pi he_rev_ne hu₁_ne).mp
      (by rw [him_er]; exact mul_pos (by linarith) him_u)
    exact eq_of_exp_mul_I_eq_of_Ioo (by linarith [h1.1, h2.1, hlt])
      (by linarith [h1.2, h2.2, hφ_pos]) hexp
  · have hu1_eq : u₁ = -u₀ := by
      have hdiv := unitDir_div_eq_exp_ccwAngle hu₀_ne hu₁_ne
      rw [heq, Complex.exp_pi_mul_I, unitDir_unitDir c₀, unitDir_unitDir c₁] at hdiv
      exact ((div_eq_iff hu₀_ne).mp hdiv).trans (by ring)
    have hpos_sum : 0 < 2 - r₀ - r₁ := by linarith
    have he_eq : c₁ - c₀ = ((2 - r₀ - r₁ : ℝ) : ℂ) * (-u₀) := by
      rw [hc₁_eq, hc₀_eq, hu1_eq]; push_cast; ring
    have hue_eq : unitDir (c₁ - c₀) = -u₀ := by
      rw [unitDir_def, ite_eq_right (fun h ↦ absurd h he_ne), he_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpos_sum.le, norm_neg, norm_unitDir c₀, mul_one,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hpos_sum.ne')]
    have huer_eq : unitDir (c₀ - c₁) = u₀ := by
      rw [show c₀ - c₁ = -(c₁ - c₀) by ring, unitDir_neg he_ne, hue_eq, neg_neg]
    have hθ₀ : ccwAngle u₀ (c₁ - c₀) = Real.pi :=
      ccwAngle_eq_pi_of_unitDir_eq_neg hu₀_ne he_ne (by rw [hue_eq, unitDir_unitDir c₀])
    have hθ₁ : ccwAngle (c₀ - c₁) u₁ = Real.pi :=
      ccwAngle_eq_pi_of_unitDir_eq_neg he_rev_ne hu₁_ne
        (by rw [unitDir_unitDir c₁, huer_eq]; exact hu1_eq)
    rw [hθ₀, hθ₁, heq]
  · have him_u : (starRingEnd ℂ u₀ * u₁).im < 0 := by
      have hdiv := unitDir_div_eq_exp_ccwAngle hu₀_ne hu₁_ne
      rw [unitDir_unitDir c₀, unitDir_unitDir c₁] at hdiv
      have hcu0 : u₀ * starRingEnd ℂ u₀ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitDir c₀]; norm_num
      have hprod : starRingEnd ℂ u₀ * u₁ = Complex.exp ((ccwAngle u₀ u₁ : ℂ) * Complex.I) := by
        rw [← hdiv, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hcu0, mul_comm]
      rw [hprod, Complex.exp_ofReal_mul_I_im]
      have hsin : Real.sin (ccwAngle u₀ u₁ - Real.pi) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hsin; linarith
    have h1 := pi_lt_ccwAngle_of_im_conj_mul_neg hu₀_ne he_ne
      (by rw [him_e]; exact mul_neg_of_pos_of_neg (by linarith) him_u)
    have h2 := pi_lt_ccwAngle_of_im_conj_mul_neg he_rev_ne hu₁_ne
      (by rw [him_er]; exact mul_neg_of_pos_of_neg (by linarith) him_u)
    have h1_lt := ccwAngle_lt_two_pi u₀ (c₁ - c₀)
    have h2_lt := ccwAngle_lt_two_pi (c₀ - c₁) u₁
    exact eq_of_exp_mul_I_eq_of_Ioo (by linarith) (by linarith) hexp

/-- At a horocycle `(c₀, r₀)` (`‖c₀‖ + r₀ = 1`) tangent to two mutually tangent disks `(c₁, r₁)`
and `(c₂, r₂)` in `closedUnitDisk` with `IsPosOrientedTriple c₀ c₁ c₂`, the neighbor rays
`c₁ - c₀` and `c₂ - c₀` satisfy
`0 < ccwAngle (unitDir c₀) (c₁ - c₀) < ccwAngle (unitDir c₀) (c₂ - c₀)`. -/
lemma ccwAngle_outer_inner_dart_lt {c₀ c₁ c₂ : ℂ} {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₀ : ‖c₀‖ + r₀ = 1) (hb₁ : ‖c₁‖ + r₁ ≤ 1) (hb₂ : ‖c₂‖ + r₂ ≤ 1)
    (ht01 : dist c₀ c₁ = r₀ + r₁) (ht02 : dist c₀ c₂ = r₀ + r₂) (ht12 : dist c₁ c₂ = r₁ + r₂)
    (hpos : IsPosOrientedTriple c₀ c₁ c₂) :
    0 < ccwAngle (unitDir c₀) (c₁ - c₀) ∧
      ccwAngle (unitDir c₀) (c₁ - c₀) < ccwAngle (unitDir c₀) (c₂ - c₀) := by
  have hnorm01 : ‖c₁ - c₀‖ = r₀ + r₁ := by rwa [dist_comm, dist_eq_norm] at ht01
  have hnorm02 : ‖c₂ - c₀‖ = r₀ + r₂ := by rwa [dist_comm, dist_eq_norm] at ht02
  have htri01 : ‖c₁ - c₀‖ ≤ ‖c₁‖ + ‖c₀‖ := by
    simpa [sub_eq_add_neg, norm_neg] using norm_add_le c₁ (-c₀)
  have hr₀_lt1 : r₀ < 1 := by linarith
  have h01_ne : c₁ - c₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h02_ne : c₂ - c₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set z₀ : ℂ := unitDir c₀
  set z₁ : ℂ := c₀ + (r₀ : ℂ) * unitDir (c₁ - c₀)
  set z₂ : ℂ := c₀ + (r₀ : ℂ) * unitDir (c₂ - c₀)
  have hz₀_sub : z₀ - c₀ = (r₀ : ℂ) * unitDir c₀ := by
    have hc₀_eq : c₀ = ((1 - r₀ : ℝ) : ℂ) * unitDir c₀ := by
      have : ‖c₀‖ = 1 - r₀ := by linarith
      rw [← this, norm_mul_unitDir]
    calc z₀ - c₀ = unitDir c₀ - ((1 - r₀ : ℝ) : ℂ) * unitDir c₀ :=
          congrArg (z₀ - ·) hc₀_eq
      _ = (r₀ : ℂ) * unitDir c₀ := by push_cast; ring
  have hz₁_sub : z₁ - c₀ = (r₀ : ℂ) * unitDir (c₁ - c₀) := by dsimp only [z₁]; ring
  have hz₂_sub : z₂ - c₀ = (r₀ : ℂ) * unitDir (c₂ - c₀) := by dsimp only [z₂]; ring
  have hz₀_sph : z₀ ∈ Metric.sphere c₀ r₀ := by
    rw [Metric.mem_sphere, dist_eq_norm, hz₀_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr₀.le, norm_unitDir c₀, mul_one]
  have hz₁_sph : z₁ ∈ Metric.sphere c₀ r₀ := by
    rw [Metric.mem_sphere, dist_eq_norm, hz₁_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr₀.le, norm_unitDir (c₁ - c₀), mul_one]
  have hz₂_sph : z₂ ∈ Metric.sphere c₀ r₀ := by
    rw [Metric.mem_sphere, dist_eq_norm, hz₂_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr₀.le, norm_unitDir (c₂ - c₀), mul_one]
  have hne_z₀ : ∀ {c : ℂ} {r : ℝ}, 0 < r → ‖c‖ + r ≤ 1 → dist c₀ c = r₀ + r →
      c₀ + (r₀ : ℂ) * unitDir (c - c₀) ≠ z₀ := by
    intro c r hr hb ht heq
    have hn : ‖c - c₀‖ = r₀ + r := by rwa [dist_comm, dist_eq_norm] at ht
    have hsub_eq : (r₀ : ℂ) * unitDir (c - c₀) = (r₀ : ℂ) * unitDir c₀ := by
      calc (r₀ : ℂ) * unitDir (c - c₀) = (c₀ + (r₀ : ℂ) * unitDir (c - c₀)) - c₀ := by ring
        _ = z₀ - c₀ := by rw [heq]
        _ = (r₀ : ℂ) * unitDir c₀ := hz₀_sub
    have hu_eq : unitDir (c - c₀) = unitDir c₀ :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₀.ne') hsub_eq
    have hc_eq : c = ((1 + r : ℝ) : ℂ) * unitDir c₀ := by
      have hc₀_eq : c₀ = ((1 - r₀ : ℝ) : ℂ) * unitDir c₀ := by
        have : ‖c₀‖ = 1 - r₀ := by linarith
        rw [← this, norm_mul_unitDir]
      have hcc : c - c₀ = ((r₀ + r : ℝ) : ℂ) * unitDir c₀ := by
        rw [← hu_eq, ← hn, norm_mul_unitDir]
      calc c = c₀ + (c - c₀) := by ring
        _ = ((1 - r₀ : ℝ) : ℂ) * unitDir c₀ + ((r₀ + r : ℝ) : ℂ) * unitDir c₀ :=
            congrArg₂ (· + ·) hc₀_eq hcc
        _ = ((1 + r : ℝ) : ℂ) * unitDir c₀ := by push_cast; ring
    have hnc : ‖c‖ = 1 + r := by
      rw [hc_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_unitDir c₀, mul_one]
    linarith
  have hz₀₁ : z₀ ≠ z₁ := (hne_z₀ hr₁ hb₁ ht01).symm
  have hz₀₂ : z₀ ≠ z₂ := (hne_z₀ hr₂ hb₂ ht02).symm
  have hz₁₂ : z₁ ≠ z₂ := by
    intro heq
    have hu_eq : unitDir (c₁ - c₀) = unitDir (c₂ - c₀) := by
      have : (r₀ : ℂ) * unitDir (c₁ - c₀) = (r₀ : ℂ) * unitDir (c₂ - c₀) := by
        rw [← hz₁_sub, ← hz₂_sub, heq]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₀.ne') this
    have h0 := (ccwAngle_eq_zero_iff_unitDir_eq h01_ne h02_ne).mpr hu_eq
    have hpos_im : 0 < (starRingEnd ℂ (c₁ - c₀) * (c₂ - c₀)).im := by
      rwa [← isPosOrientedTriple_def]
    have hlt := (im_conj_mul_pos_iff_ccwAngle_lt_pi h01_ne h02_ne).mp hpos_im
    linarith
  have hpos_01 : 0 < ccwAngle (unitDir c₀) (c₁ - c₀) := by
    refine lt_of_le_of_ne (ccwAngle_nonneg _ _) fun h ↦ hz₀₁ ?_
    have hu_eq := (ccwAngle_eq_zero_iff_unitDir_eq (unitDir_ne_zero c₀) h01_ne).mp h.symm
    rw [unitDir_unitDir c₀] at hu_eq
    have : z₁ - c₀ = z₀ - c₀ := by rw [hz₁_sub, hz₀_sub, hu_eq]
    exact (sub_left_inj.mp this).symm
  refine ⟨hpos_01, ?_⟩
  have hccw1 : ccwAngle (z₀ - c₀) (z₁ - c₀) = ccwAngle (unitDir c₀) (c₁ - c₀) := by
    rw [hz₀_sub, hz₁_sub, ccwAngle_pos_smul hr₀ hr₀, ccwAngle_unitDir_right h01_ne]
  have hccw2 : ccwAngle (z₀ - c₀) (z₂ - c₀) = ccwAngle (unitDir c₀) (c₂ - c₀) := by
    rw [hz₀_sub, hz₂_sub, ccwAngle_pos_smul hr₀ hr₀, ccwAngle_unitDir_right h02_ne]
  rw [← hccw1, ← hccw2, ← isPosOrientedTriple_iff_ccwAngle_of_sphere hr₀ hz₀_sph hz₁_sph hz₂_sph
    hz₀₁ hz₀₂]
  obtain ⟨θ, w, hw, hc₀', hr₀', hc₁', _⟩ :=
    exists_diskMobius_to_canonPair hr₀ hr₁ hb₀.le hb₁ ht01
  have hs₀ : diskParam c₀ r₀ = 0 := (diskParam_eq_zero_iff hr₀ hb₀.le).mpr hb₀
  rw [hs₀] at hc₀' hr₀'
  have hcr0 : canonPairRad 0 = 1 / 2 := by
    have hp0 : 0 < canonPairRad 0 := canonPairRad_pos le_rfl one_pos
    have hle0 : ‖((canonPairRad 0 : ℝ) : ℂ)‖ + canonPairRad 0 ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hp0.le]
      linarith [canonPairRad_le_half (s := 0) le_rfl]
    have hdp := diskParam_canonPair_pos (s := 0) le_rfl one_pos
    have heq := (diskParam_eq_zero_iff hp0 hle0).mp hdp
    rw [Complex.norm_real, Real.norm_of_nonneg hp0.le] at heq
    linarith
  rw [hcr0] at hc₀' hr₀'
  set r₁' := canonPairRad (diskParam c₁ r₁)
  have hr₁'_pos : 0 < r₁' :=
    canonPairRad_pos (diskParam_nonneg hr₁ hb₁) (diskParam_lt_one hr₁ hb₁)
  set c₂' := diskMobiusCenter θ w c₂ r₂
  have hpos' : IsPosOrientedTriple ((1 / 2 : ℝ) : ℂ) (-(r₁' : ℂ)) c₂' := by
    rw [← hc₀', ← hc₁']
    exact diskMobius_preserves_isPosOrientedTriple θ hw hr₀ hr₁ hr₂ hb₀.le hb₁ hb₂
      ht01 ht12 (by rw [dist_comm, ht02, add_comm]) hpos
  have hc₂'_im_neg : c₂'.im < 0 := by
    rw [isPosOrientedTriple_def] at hpos'
    have hreal : starRingEnd ℂ (-(r₁' : ℂ) - ((1 / 2 : ℝ) : ℂ)) =
        ((-(r₁' + 1 / 2) : ℝ) : ℂ) := by
      rw [map_sub, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]; push_cast; ring
    have hcalc : (starRingEnd ℂ (-(r₁' : ℂ) - ((1 / 2 : ℝ) : ℂ)) *
        (c₂' - ((1 / 2 : ℝ) : ℂ))).im = -(r₁' + 1 / 2) * c₂'.im := by
      rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [hcalc] at hpos'
    nlinarith
  have hz₀_img : diskMobius θ w z₀ = 1 := by
    have h := diskMobius_unitDir_of_boundary θ hw hr₀ hr₀_lt1 hb₀
    rw [hc₀'] at h
    have hne_half : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hu : unitDir ((1 / 2 : ℝ) : ℂ) = 1 := by
      rw [unitDir_def, ite_eq_right (fun h ↦ absurd h hne_half), Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      push_cast; norm_num
    rw [hu] at h; exact h
  have hz₁_img : diskMobius θ w z₁ = 0 := by
    have h := diskMobius_tangentPoint θ hw hr₀ hr₁ hb₀.le hb₁ ht01
    rw [hc₀', hr₀', hc₁'] at h
    have hsub : -(r₁' : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((r₁' + 1 / 2 : ℝ) : ℂ) * (-1 : ℂ) := by
      push_cast; ring
    have hsub_ne : -(r₁' : ℂ) - ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [hsub]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) (by norm_num)
    have hu : unitDir (-(r₁' : ℂ) - ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [unitDir_def, ite_eq_right (fun h ↦ absurd h hsub_ne), hsub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), norm_neg, norm_one, mul_one,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
    rw [hu] at h
    calc diskMobius θ w z₁ = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (-1 : ℂ) := h
      _ = 0 := by push_cast; ring
  have hz₂_img : diskMobius θ w z₂ =
      ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * unitDir (c₂' - ((1 / 2 : ℝ) : ℂ)) := by
    have h := diskMobius_tangentPoint θ hw hr₀ hr₂ hb₀.le hb₂ ht02
    rwa [hc₀', hr₀'] at h
  rw [← diskMobius_preserves_isPosOrientedTriple_sphere θ hw hr₀ hb₀.le
    hz₀_sph hz₁_sph hz₂_sph hz₀₁ hz₀₂ hz₁₂, hz₀_img, hz₁_img, hz₂_img, isPosOrientedTriple_def]
  have hc₂'_sub_ne : c₂' - ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
    linarith
  have hnorm_pos : 0 < ‖c₂' - ((1 / 2 : ℝ) : ℂ)‖ := norm_pos_iff.mpr hc₂'_sub_ne
  have him_u : (unitDir (c₂' - ((1 / 2 : ℝ) : ℂ))).im = c₂'.im / ‖c₂' - ((1 / 2 : ℝ) : ℂ)‖ := by
    rw [unitDir_def, ite_eq_right (fun h ↦ absurd h hc₂'_sub_ne), Complex.div_ofReal_im,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hcalc : (starRingEnd ℂ ((0 : ℂ) - 1) *
      (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * unitDir (c₂' - ((1 / 2 : ℝ) : ℂ)) - 1)).im =
      -(1 / 2) * (unitDir (c₂' - ((1 / 2 : ℝ) : ℂ))).im := by
    simp only [zero_sub, map_neg, map_one, neg_mul, one_mul, Complex.neg_im, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.one_im]
    ring
  rw [hcalc, him_u]
  exact mul_pos_of_neg_of_neg (by norm_num) (div_neg_of_neg_of_pos hc₂'_im_neg hnorm_pos)

/-- Converse of `sum_ccwAngle_cycle_eq_two_pi`: if `k ≥ 2` nonzero complex numbers `z : Fin k → ℂ`
have positive consecutive CCW angles summing to `2π`, then their unit directions are pairwise
distinct and strictly cyclically ordered counterclockwise. -/
lemma sum_ccwAngle_cycle_converse {k : ℕ} (hk : 2 ≤ k) (z : Fin k → ℂ)
    (hne0 : ∀ i, z i ≠ 0)
    (hpos : ∀ i : Fin k, 0 < ccwAngle (z i) (z ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hsum : ∑ i : Fin k, ccwAngle (z i) (z ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) =
      2 * Real.pi) :
    Function.Injective (fun i ↦ unitDir (z i)) ∧
      (∀ i j : Fin k, j ≠ i → j ≠ ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ →
        ccwAngle (z i) (z ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) < ccwAngle (z i) (z j)) := by
  have hk_pos : 0 < k := by omega
  have hkey : ∀ i₀ : Fin k,
      (∀ j : Fin k, j ≠ i₀ → 0 < ccwAngle (z i₀) (z j)) ∧
      (∀ j : Fin k, j ≠ i₀ → j ≠ ⟨(i₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ →
        ccwAngle (z i₀) (z ⟨(i₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) < ccwAngle (z i₀) (z j)) := by
    intro i₀
    let shift : Fin k ≃ Fin k :=
      { toFun := fun t ↦ ⟨(i₀.1 + t.1) % k, Nat.mod_lt _ hk_pos⟩
        invFun := fun j ↦ ⟨(j.1 + k - i₀.1) % k, Nat.mod_lt _ hk_pos⟩
        left_inv := fun t ↦ Fin.ext (by
          dsimp only
          have ht := t.2; have hi := i₀.2
          by_cases h : i₀.1 + t.1 < k
          · have h1 : (i₀.1 + t.1) % k = i₀.1 + t.1 := Nat.mod_eq_of_lt h
            rw [h1, show i₀.1 + t.1 + k - i₀.1 = t.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          · have h1 : (i₀.1 + t.1) % k = i₀.1 + t.1 - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h1, show i₀.1 + t.1 - k + k - i₀.1 = t.1 by omega, Nat.mod_eq_of_lt ht])
        right_inv := fun j ↦ Fin.ext (by
          dsimp only
          have hj := j.2; have hi := i₀.2
          by_cases h : j.1 < i₀.1
          · have h1 : (j.1 + k - i₀.1) % k = j.1 + k - i₀.1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, show i₀.1 + (j.1 + k - i₀.1) = j.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have h1 : (j.1 + k - i₀.1) % k = j.1 - i₀.1 := by
              rw [show j.1 + k - i₀.1 = (j.1 - i₀.1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show i₀.1 + (j.1 - i₀.1) = j.1 by omega, Nat.mod_eq_of_lt hj]) }
    let w : Fin k → ℂ := fun t ↦ z (shift t)
    let δ : Fin k → ℝ := fun t ↦
      ccwAngle (w t) (w ⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)
    have hshift_next : ∀ t : Fin k,
        shift ⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ =
          ⟨((shift t).1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := fun t ↦ Fin.ext (by
      simp only [shift, Equiv.coe_fn_mk]
      have h1 : (i₀.1 + (t.1 + 1) % k) % k = (i₀.1 + (t.1 + 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : ((i₀.1 + t.1) % k + 1) % k = ((i₀.1 + t.1) + 1) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h2, add_assoc])
    have hδ_eq : ∀ t : Fin k,
        δ t = ccwAngle (z (shift t))
          (z ⟨((shift t).1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := fun t ↦ by
      simp only [δ, w, hshift_next]
    have hδ_pos : ∀ t : Fin k, 0 < δ t := fun t ↦ by rw [hδ_eq]; exact hpos (shift t)
    have hδ_sum : ∑ t : Fin k, δ t = 2 * Real.pi := by
      calc ∑ t : Fin k, δ t
          = ∑ t : Fin k, ccwAngle (z (shift t))
              (z ⟨((shift t).1 + 1) % k, Nat.mod_lt _ hk_pos⟩) :=
            Finset.sum_congr rfl fun t _ ↦ hδ_eq t
        _ = ∑ i : Fin k, ccwAngle (z i) (z ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) :=
            Equiv.sum_comp shift (fun i : Fin k ↦
              ccwAngle (z i) (z ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩))
        _ = 2 * Real.pi := hsum
    let S : ℕ → ℝ := fun m ↦ ∑ t ∈ Finset.range m, δ ⟨t % k, Nat.mod_lt _ hk_pos⟩
    have hS_step : ∀ m, S (m + 1) = S m + δ ⟨m % k, Nat.mod_lt _ hk_pos⟩ := fun m ↦
      Finset.sum_range_succ _ m
    have hS_zero : S 0 = 0 := Finset.sum_range_zero _
    have hS_k : S k = 2 * Real.pi := by
      rw [← hδ_sum]
      calc S k = ∑ t : Fin k, δ ⟨t.1 % k, Nat.mod_lt _ hk_pos⟩ :=
            (Fin.sum_univ_eq_sum_range (fun t ↦ δ ⟨t % k, Nat.mod_lt _ hk_pos⟩) k).symm
        _ = ∑ t : Fin k, δ t := Finset.sum_congr rfl fun t _ ↦ by
            congr 1; exact Fin.ext (Nat.mod_eq_of_lt t.2)
    have hS_mono : ∀ a b, a < b → S a < S b := by
      intro a b hab
      induction b with
      | zero => omega
      | succ n ih =>
        rw [hS_step n]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with heq | hlt
        · rw [heq]; linarith [hδ_pos ⟨n % k, Nat.mod_lt _ hk_pos⟩]
        · linarith [ih hlt, hδ_pos ⟨n % k, Nat.mod_lt _ hk_pos⟩]
    have hexp_w : ∀ (t : ℕ) (ht : t < k),
        unitDir (w ⟨t, ht⟩) / unitDir (w ⟨0, hk_pos⟩) =
          Complex.exp ((S t : ℂ) * Complex.I) := by
      intro t
      induction t with
      | zero =>
        intro ht
        rw [hS_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          div_self (unitDir_ne_zero _)]
      | succ m ih =>
        intro hm
        have hm' : m < k := by omega
        have hstep := unitDir_div_eq_exp_ccwAngle (hne0 (shift ⟨m, hm'⟩))
          (hne0 (shift ⟨(m + 1) % k, Nat.mod_lt _ hk_pos⟩))
        have hfin_m : (⟨m % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨m, hm'⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hm')
        have hfin_m1 : (⟨(m + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨m + 1, hm⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hm)
        rw [hS_step m, Complex.ofReal_add, add_mul, Complex.exp_add, ← ih hm', hfin_m]
        have hδ_exp : Complex.exp ((δ ⟨m, hm'⟩ : ℂ) * Complex.I) =
            unitDir (w ⟨m + 1, hm⟩) / unitDir (w ⟨m, hm'⟩) := by
          dsimp only [δ]; rw [← hstep, hfin_m1]
        rw [hδ_exp]
        have hu_m : unitDir (w ⟨m, hm'⟩) ≠ 0 := unitDir_ne_zero _
        have hu_0 : unitDir (w ⟨0, hk_pos⟩) ≠ 0 := unitDir_ne_zero _
        field_simp [hu_m, hu_0]
    have hccw_w : ∀ t : Fin k, ccwAngle (w ⟨0, hk_pos⟩) (w t) = S t.1 := by
      intro t
      have hnn : 0 ≤ S t.1 := by
        rcases Nat.eq_zero_or_pos t.1 with h0 | hp
        · rw [h0, hS_zero]
        · exact (hS_zero ▸ hS_mono 0 t.1 hp).le
      have hlt : S t.1 < 2 * Real.pi := by rw [← hS_k]; exact hS_mono t.1 k t.2
      exact ccwAngle_eq_of_exp_eq (hne0 _) (hne0 _) hnn hlt (hexp_w t.1 t.2)
    have hshift0 : shift ⟨0, hk_pos⟩ = i₀ :=
      Fin.ext (by simp [shift, Nat.mod_eq_of_lt i₀.2])
    have hshift1 : shift ⟨1, by omega⟩ = ⟨(i₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ :=
      Fin.ext (by simp [shift])
    have hw0 : w ⟨0, hk_pos⟩ = z i₀ := by simp [w, hshift0]
    have hw1 : w ⟨1, by omega⟩ = z ⟨(i₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := by simp [w, hshift1]
    constructor
    · intro j hj
      set t := shift.symm j
      have ht_ne0 : t.1 ≠ 0 := fun h0 ↦ hj (by
        have ht0 : t = ⟨0, hk_pos⟩ := Fin.ext h0
        have h1 : shift t = j := shift.apply_symm_apply j
        rw [← h1, ht0, hshift0])
      have h := hccw_w t
      rw [hw0, show w t = z j by simp [w, t]] at h
      rw [h, ← hS_zero]
      exact hS_mono 0 t.1 (Nat.pos_of_ne_zero ht_ne0)
    · intro j hj1 hj2
      set t := shift.symm j
      have ht_ne0 : t.1 ≠ 0 := fun h0 ↦ hj1 (by
        have ht0 : t = ⟨0, hk_pos⟩ := Fin.ext h0
        have h1 : shift t = j := shift.apply_symm_apply j
        rw [← h1, ht0, hshift0])
      have ht_ne1 : t.1 ≠ 1 := fun h1 ↦ hj2 (by
        have ht1 : t = ⟨1, by omega⟩ := Fin.ext h1
        have h2 : shift t = j := shift.apply_symm_apply j
        rw [← h2, ht1, hshift1])
      have h1 := hccw_w ⟨1, by omega⟩
      have ht := hccw_w t
      rw [hw0, hw1] at h1
      rw [hw0, show w t = z j by simp [w, t]] at ht
      rw [h1, ht]
      exact hS_mono 1 t.1 (by omega)
  refine ⟨fun i j hij ↦ ?_, fun i j h1 h2 ↦ (hkey i).2 j h1 h2⟩
  by_contra hne
  have hpos_ij := (hkey i).1 j (Ne.symm hne)
  have hzero := (ccwAngle_eq_zero_iff_unitDir_eq (hne0 i) (hne0 j)).mpr hij
  linarith

lemma ccwAngle_eq_two_pi_sub_sub {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : ccwAngle u v < ccwAngle u w) :
    ccwAngle w v = 2 * Real.pi - (ccwAngle u w - ccwAngle u v) := by
  have hsub := ccwAngle_sub_eq hu hv hw hvw
  have hne : unitDir v ≠ unitDir w := fun heq ↦ by
    have h0 := (ccwAngle_eq_zero_iff_unitDir_eq hv hw).mpr heq
    linarith
  linarith [ccwAngle_rev_eq hv hw hne]

end AngleHelpers

end PaperLib.CirclePacking
