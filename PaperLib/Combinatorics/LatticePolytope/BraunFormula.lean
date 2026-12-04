module

public import PaperLib.Combinatorics.LatticePolytope.FreeSum

import Mathlib.Tactic.FinCases

/-!
# Braun's Free-Sum Formula for Ehrhart Series and $h^*$-Polynomials

This module proves Braun's 2006 multiplicative formula for the Ehrhart $h^*$-polynomial of a free
sum when one summand is a reflexive lattice polytope, together with its extensions to finite
indexed free sums and $n$-fold iterated free sums under standard Lean axioms:

1. **Integer Polar Gauge and Shell Decomposition**: for a reflexive polytope $Q_1$ with polar
   vertex set $T$, the integer gauge
   $\gamma_T(z_1) = \max_{w \in T} \max(0, -\langle z_1, w\rangle)$ characterizes dilation
   membership $z_1 \in j Q_1 \cap \mathbb{Z}^\iota \iff \gamma_T(z_1) \le j$
   and yields Braun's shell convolution formula `LatticePolytope.ehrCount_freeSum_eq_sum`.
2. **Ehrhart Series and $h^*$-Polynomial Multiplicativity**:
   $\mathrm{Ehr}_{Q_1 \oplus Q_2}(X) = (1 - X)\,\mathrm{Ehr}_{Q_1}(X)\,\mathrm{Ehr}_{Q_2}(X)$,
   $h^*(Q_1 \oplus Q_2; X) = h^*(Q_1; X)\,h^*(Q_2; X)$, indexed product formulas over arbitrary
   finite index types, and $h^*(Q^{\oplus n}; X) = h^*(Q; X)^n$ for all $n \in \mathbb{N}$.
3. **Witnesses and Sharpness**: explicit Ehrhart counts and $h^*$-polynomials for $[-1, 1]$,
   $[-1, 1] \oplus [-1, 1]$, and $[-1, 2]$, together with the sharpness witness showing
   $[X^1] h^*([-1, 2] \oplus [-1, 2]; X) = 5 \neq 4 = [X^1] (h^*([-1, 2]; X)^2)$.

## Main declarations

- `LatticePolytope.ehrCount_freeSum_eq_sum`, `LatticePolytope.ehrhartSeries_freeSum`.
- `LatticePolytope.hStarPoly_freeSum`, `LatticePolytope.hasEhrhartRationalSeries_freeSum`,
  `LatticePolytope.IsReflexive.hStarPoly_freeSum`,
  `LatticePolytope.IsReflexive.hasEhrhartRationalSeries_freeSum`.
- `LatticePolytope.hStarPoly_reindexPolytope`,
  `LatticePolytope.hasEhrhartRationalSeries_indexedFreeSum`,
  `LatticePolytope.hStarPoly_indexedFreeSum`,
  `LatticePolytope.hasEhrhartRationalSeries_iterFreeSum`,
  `LatticePolytope.hStarPoly_iterFreeSum`.
- `LatticePolytope.ehrCount_symmUnitInterval`, `LatticePolytope.hStarPoly_symmUnitInterval`,
  `LatticePolytope.hStarPoly_freeSum_symmUnitInterval`,
  `LatticePolytope.ehrCount_asymInterval`, `LatticePolytope.hStarPoly_asymInterval`,
  `LatticePolytope.ehrCount_freeSum_asymInterval_one`,
  `LatticePolytope.coeff_one_hStarPoly_freeSum_asymInterval_ne`.
-/

public section

open scoped Pointwise Polynomial

namespace LatticePolytope

/-! ### Braun's free-sum theorem -/

section BraunFreeSum

universe u v

private lemma mem_latticeSet_iff_intCast {α : Type*} (P : Set (α → ℝ)) (q : ℕ) (z : α → ℤ) :
    z ∈ latticeSet P q ↔ intCast z ∈ (q : ℝ) • P := by
  rw [mem_latticeSet]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.trans (funext fun i ↦ (intCast_apply z i).symm)⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.trans (funext fun i ↦ intCast_apply z i)⟩⟩

private lemma sum_smul_intCast {ι : Type*} [Fintype ι] (c : ℝ) (z w : ι → ℤ) :
    ∑ i : ι, (c • intCast z) i * intCast w i = c * ((∑ i : ι, z i * w i : ℤ) : ℝ) := by
  simp only [Pi.smul_apply, smul_eq_mul, intCast_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma eq_zero_of_all_nonneg_pairing {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsReflexive P) {T : Finset (ι → ℤ)}
    (hT : polarDual P = convexHull ℝ (intCast '' (T : Set (ι → ℤ))))
    {z : ι → ℤ} (hall : ∀ w ∈ T, (0 : ℤ) ≤ ∑ i : ι, z i * w i) : z = 0 := by
  by_contra hzne
  have hray : ∀ t : ℝ, 0 ≤ t → t • intCast z ∈ polarDual (polarDual P) := fun t ht ↦ by
    rw [hT, polarDual_convexHull, mem_polarDual_iff]; rintro _ ⟨w, hw, rfl⟩
    rw [Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _), sum_smul_intCast]
    have hnonneg : (0 : ℝ) ≤ ((∑ i : ι, z i * w i : ℤ) : ℝ) := by exact_mod_cast hall w hw
    linarith [mul_nonneg ht hnonneg]
  rw [hP.polarDual_polarDual] at hray
  obtain ⟨M, hM⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP.isIntegralPolytope.isBounded
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, z i₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hzne (funext h0)
  have hzi0 : (1 : ℝ) ≤ |(z i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
  let t₀ : ℝ := max M 0 + 1
  have ht₀ : 0 ≤ t₀ := by positivity
  have hmem := hM (hray t₀ ht₀); rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have h1 : t₀ * 1 ≤ t₀ * |(z i₀ : ℝ)| := mul_le_mul_of_nonneg_left hzi0 ht₀
  have h2 : |(t₀ • intCast z) i₀| ≤ ‖t₀ • intCast z‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (t₀ • intCast z) i₀
  have h3 : |(t₀ • intCast z) i₀| = t₀ * |(z i₀ : ℝ)| := by simp [abs_mul, abs_of_nonneg ht₀]
  linarith [le_max_left M 0]

private def polarGauge {ι : Type*} [Fintype ι] (T : Finset (ι → ℤ)) (z : ι → ℤ) : ℕ :=
  T.sup fun w ↦ (-∑ i : ι, z i * w i).toNat

private lemma polarGauge_zero {ι : Type*} [Fintype ι] (T : Finset (ι → ℤ)) :
    polarGauge T 0 = 0 := by simp [polarGauge]

private lemma neg_sum_le_polarGauge {ι : Type*} [Fintype ι] (T : Finset (ι → ℤ))
    (z : ι → ℤ) {w : ι → ℤ} (hw : w ∈ T) : -∑ i : ι, z i * w i ≤ (polarGauge T z : ℤ) :=
  (Int.self_le_toNat _).trans
    (by exact_mod_cast Finset.le_sup (f := fun u ↦ (-∑ i : ι, z i * u i).toNat) hw)

private lemma exists_neg_sum_eq_polarGauge {ι : Type*} [Fintype ι] {Q₁ : Set (ι → ℝ)}
    (hQ₁ : IsReflexive Q₁) {T : Finset (ι → ℤ)}
    (hT : polarDual Q₁ = convexHull ℝ (intCast '' (T : Set (ι → ℤ)))) (z : ι → ℤ) :
    ∃ w ∈ T, -∑ i : ι, z i * w i = (polarGauge T z : ℤ) := by
  have hTne : T.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := zero_mem_polarDual Q₁
    rw [hT, hemp, Finset.coe_empty, Set.image_empty, convexHull_empty] at h0; exact h0
  have hex_nonneg : ∃ w ∈ T, (0 : ℤ) ≤ -∑ i : ι, z i * w i := by
    by_contra hnone; push Not at hnone
    have hall : ∀ w ∈ T, (0 : ℤ) ≤ ∑ i : ι, z i * w i := fun w hw ↦ by have := hnone w hw; omega
    obtain ⟨w, hw⟩ := hTne; have := hnone w hw
    have hz0 := eq_zero_of_all_nonneg_pairing hQ₁ hT hall; simp [hz0] at this
  obtain ⟨w₀, hw₀T, _⟩ := hex_nonneg
  obtain ⟨w, hwT, hwmax⟩ :=
    Finset.exists_max_image T (fun u ↦ (-∑ i : ι, z i * u i).toNat) hTne
  have hsup_eq : polarGauge T z = (-∑ i : ι, z i * w i).toNat :=
    le_antisymm (Finset.sup_le fun u hu ↦ hwmax u hu)
      (Finset.le_sup (f := fun u ↦ (-∑ i : ι, z i * u i).toNat) hwT)
  have hw0_le : (-∑ i : ι, z i * w₀ i).toNat ≤ (-∑ i : ι, z i * w i).toNat := hwmax w₀ hw₀T
  by_cases hw_neg : -∑ i : ι, z i * w i < 0
  · have hto0 : (-∑ i : ι, z i * w i).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [hto0] at hw0_le
    have hzw0 : -∑ i : ι, z i * w₀ i = 0 := by
      have := Int.toNat_eq_zero.mp (Nat.eq_zero_of_le_zero hw0_le); omega
    exact ⟨w₀, hw₀T, by rw [hsup_eq, hto0, Nat.cast_zero, hzw0]⟩
  · exact ⟨w, hwT, by rw [hsup_eq, Int.toNat_of_nonneg (by omega)]⟩

private lemma intCast_mem_nsmul_iff_polarGauge_le {ι : Type*} [Fintype ι] {Q₁ : Set (ι → ℝ)}
    (hQ₁ : IsReflexive Q₁) {T : Finset (ι → ℤ)}
    (hT : polarDual Q₁ = convexHull ℝ (intCast '' (T : Set (ι → ℤ))))
    (z : ι → ℤ) (j : ℕ) : intCast z ∈ (j : ℝ) • Q₁ ↔ polarGauge T z ≤ j := by
  by_cases hj : j = 0
  · subst hj; rw [Nat.cast_zero, Set.zero_smul_set ⟨0, hQ₁.zero_mem⟩,
      Set.mem_zero, nonpos_iff_eq_zero]
    refine ⟨fun hz0 ↦ ?_, fun hpg ↦ ?_⟩
    · have hz : z = 0 := intCast_injective (hz0.trans intCast_zero.symm)
      subst hz; exact polarGauge_zero T
    · have hz0 : z = 0 := eq_zero_of_all_nonneg_pairing hQ₁ hT (fun u hu ↦ by
        have h1 := neg_sum_le_polarGauge T z hu; rw [hpg] at h1; omega)
      rw [hz0, intCast_zero]
  · have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have hmem_iff : intCast z ∈ (j : ℝ) • Q₁ ↔
        (j : ℝ)⁻¹ • intCast z ∈ polarDual (polarDual Q₁) := by
      rw [hQ₁.polarDual_polarDual, Set.mem_smul_set]
      refine ⟨fun ⟨x, hx, hxj⟩ ↦ ?_,
        fun h ↦ ⟨(j : ℝ)⁻¹ • intCast z, h, by rw [smul_smul, mul_inv_cancel₀ hjpos.ne', one_smul]⟩⟩
      rwa [show (j : ℝ)⁻¹ • intCast z = x by
        rw [← hxj, smul_smul, inv_mul_cancel₀ hjpos.ne', one_smul]]
    rw [hmem_iff, hT, polarDual_convexHull, mem_polarDual_iff]
    refine ⟨fun hall ↦ ?_, fun hle ↦ ?_⟩
    · obtain ⟨w, hwT, hw⟩ := exists_neg_sum_eq_polarGauge hQ₁ hT z
      have hpair := hall (intCast w) ⟨w, hwT, rfl⟩
      rw [Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _), sum_smul_intCast] at hpair
      have hmul : -(j : ℝ) ≤ ((∑ i : ι, z i * w i : ℤ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hpair hjpos.le
        rwa [mul_neg_one, ← mul_assoc, mul_inv_cancel₀ hjpos.ne', one_mul] at this
      have hint : -∑ i : ι, z i * w i ≤ (j : ℤ) := by
        have hle_int : -(j : ℤ) ≤ ∑ i : ι, z i * w i := by exact_mod_cast hmul
        omega
      rw [hw] at hint; exact_mod_cast hint
    · rintro _ ⟨w, hwT, rfl⟩
      have h1 : -∑ i : ι, z i * w i ≤ (j : ℤ) :=
        (neg_sum_le_polarGauge T z hwT).trans (by exact_mod_cast hle)
      have h2 : -(j : ℝ) ≤ ((∑ i : ι, z i * w i : ℤ) : ℝ) := by
        exact_mod_cast (by omega : -(j : ℤ) ≤ ∑ i : ι, z i * w i)
      rw [Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _), sum_smul_intCast]
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hjpos.le)
      rwa [mul_neg, inv_mul_cancel₀ hjpos.ne'] at h3

private lemma mem_latticeSet_freeSum_iff_polarGauge {ι κ : Type*} [Fintype ι]
    {Q₁ : Set (ι → ℝ)} {Q₂ : Set (κ → ℝ)}
    (hQ₁ : IsReflexive Q₁) (hQ₂conv : Convex ℝ Q₂) (hQ₂0 : (0 : κ → ℝ) ∈ Q₂)
    {T : Finset (ι → ℤ)}
    (hT : polarDual Q₁ = convexHull ℝ (intCast '' (T : Set (ι → ℤ))))
    (k : ℕ) (z₁ : ι → ℤ) (z₂ : κ → ℤ) :
    Sum.elim z₁ z₂ ∈ latticeSet (freeSum Q₁ Q₂) k ↔
      polarGauge T z₁ ≤ k ∧ z₂ ∈ latticeSet Q₂ (k - polarGauge T z₁) := by
  by_cases hk : k = 0
  · subst hk
    rw [latticeSet_zero_of_nonempty ⟨0, zero_mem_freeSum_of_left hQ₁.zero_mem⟩,
      Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun ⟨hpg, hz₂⟩ ↦ ?_⟩
    · have hz₁ : z₁ = 0 := funext fun i ↦ congrFun h (Sum.inl i)
      have hz₂ : z₂ = 0 := funext fun j ↦ congrFun h (Sum.inr j)
      subst hz₁; subst hz₂
      rw [polarGauge_zero, Nat.sub_self, latticeSet_zero_of_nonempty ⟨0, hQ₂0⟩]
      exact ⟨le_rfl, rfl⟩
    · have hpg0 : polarGauge T z₁ = 0 := Nat.eq_zero_of_le_zero hpg
      have hz₁ : z₁ = 0 := by
        have hmem := (intCast_mem_nsmul_iff_polarGauge_le hQ₁ hT z₁ 0).mpr hpg
        rw [Nat.cast_zero, Set.zero_smul_set ⟨0, hQ₁.zero_mem⟩, Set.mem_zero] at hmem
        exact intCast_injective (hmem.trans intCast_zero.symm)
      rw [hpg0, Nat.sub_self, latticeSet_zero_of_nonempty ⟨0, hQ₂0⟩, Set.mem_singleton_iff] at hz₂
      subst hz₁; subst hz₂; ext s; cases s <;> rfl
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    set j : ℕ := polarGauge T z₁
    have h_gauge_bound : ∀ {t : ℝ} {x₁ : ι → ℝ}, 0 ≤ t → t ≤ 1 → x₁ ∈ Q₁ →
        ((k : ℝ) * (1 - t)) • x₁ = intCast z₁ → (j : ℝ) ≤ (k : ℝ) * (1 - t) := by
      intro t x₁ ht0 ht1 hx₁ hkz₁
      by_cases h1t : 1 - t = 0
      · have hz₁ : z₁ = 0 := intCast_injective
          ((by rw [← hkz₁, h1t, mul_zero, zero_smul] : intCast z₁ = 0).trans intCast_zero.symm)
        have hj0 : j = 0 := by dsimp [j]; rw [hz₁, polarGauge_zero]
        simp [hj0, h1t]
      · have h1t_pos : 0 < 1 - t := lt_of_le_of_ne (sub_nonneg.mpr ht1) (Ne.symm h1t)
        set r : ℝ := (k : ℝ) * (1 - t)
        have hr_pos : 0 < r := mul_pos hkpos h1t_pos
        have hx₁_eq : r⁻¹ • intCast z₁ = x₁ := by
          rw [← hkz₁, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        obtain ⟨w, hwT, hw⟩ := exists_neg_sum_eq_polarGauge hQ₁ hT z₁
        have hw_mem : intCast w ∈ polarDual Q₁ := hT ▸ subset_convexHull ℝ _ ⟨w, hwT, rfl⟩
        have hpair := mem_polarDual_iff.mp hw_mem x₁ hx₁
        rw [← hx₁_eq, sum_smul_intCast] at hpair
        have hmul : -r ≤ ((∑ i : ι, z₁ i * w i : ℤ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hpair hr_pos.le
          rwa [mul_neg_one, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
        have hcast : ((j : ℕ) : ℝ) = -((∑ i : ι, z₁ i * w i : ℤ) : ℝ) := by
          have : (j : ℤ) = -∑ i : ι, z₁ i * w i := hw.symm; exact_mod_cast this
        linarith
    refine ⟨fun hmem ↦ ?_, fun ⟨hjk, hz₂⟩ ↦ ?_⟩
    · rcases hmem with ⟨z, hz, hkz⟩
      obtain ⟨t, ht, x₁, hx₁, x₂, hx₂, rfl⟩ :=
        (mem_freeSum_iff hQ₁.isIntegralPolytope.convex hQ₂conv hQ₁.zero_mem hQ₂0).mp hz
      have hkz₁ : ((k : ℝ) * (1 - t)) • x₁ = intCast z₁ := funext fun i ↦ by
        have := congrFun hkz (Sum.inl i); simpa [mul_assoc] using this
      have hkz₂ : ((k : ℝ) * t) • x₂ = intCast z₂ := funext fun l ↦ by
        have := congrFun hkz (Sum.inr l); simpa [mul_assoc] using this
      have hjb := h_gauge_bound ht.1 ht.2 hx₁ hkz₁
      have hjk : j ≤ k := by exact_mod_cast (by nlinarith [ht.1, hkpos] : (j : ℝ) ≤ (k : ℝ))
      refine ⟨hjk, ?_⟩
      by_cases hkj : k = j
      · have hkj_real : (k : ℝ) = (j : ℝ) := by exact_mod_cast hkj
        have ht0 : t = 0 :=
          (mul_eq_zero.mp (le_antisymm (by linarith) (mul_nonneg hkpos.le ht.1))).resolve_left
            hkpos.ne'
        rw [hkj, Nat.sub_self, mem_latticeSet_iff_intCast, Nat.cast_zero,
          Set.zero_smul_set ⟨0, hQ₂0⟩, Set.mem_zero, ← hkz₂, ht0, mul_zero, zero_smul]
      · have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub_cast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
        have hkt_le : (k : ℝ) * t ≤ ((k - j : ℕ) : ℝ) := by linarith
        let α : ℝ := ((k : ℝ) * t) / ((k - j : ℕ) : ℝ)
        have hmem2 : α • x₂ ∈ Q₂ := by
          have := hQ₂conv hx₂ hQ₂0 (div_nonneg (mul_nonneg hkpos.le ht.1) hkj_pos.le)
            (sub_nonneg.mpr ((div_le_one hkj_pos).mpr hkt_le)) (add_sub_cancel α 1)
          rwa [smul_zero, add_zero] at this
        refine ⟨α • x₂, hmem2, ?_⟩
        change ((k - j : ℕ) : ℝ) • (α • x₂) = intCast z₂
        rw [smul_smul, mul_div_cancel₀ _ hkj_pos.ne', hkz₂]
    · obtain ⟨x₁, hx₁, hjx₁⟩ :=
        (intCast_mem_nsmul_iff_polarGauge_le hQ₁ hT z₁ j).mpr le_rfl
      rcases hz₂ with ⟨x₂, hx₂, hkjx₂⟩
      let t : ℝ := ((k - j : ℕ) : ℝ) / (k : ℝ)
      have hsub_cast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
      have h1mt : 1 - t = (j : ℝ) / (k : ℝ) := by
        dsimp [t]; rw [one_sub_div hkpos.ne', hsub_cast]; ring
      refine ⟨Sum.elim ((1 - t) • x₁) (t • x₂),
        (mem_freeSum_iff hQ₁.isIntegralPolytope.convex hQ₂conv hQ₁.zero_mem hQ₂0).mpr
          ⟨t, ⟨div_nonneg (Nat.cast_nonneg _) hkpos.le,
            (div_le_one hkpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩,
            x₁, hx₁, x₂, hx₂, rfl⟩, funext fun s ↦ ?_⟩
      cases s with
      | inl i =>
        have h1 : (j : ℝ) * x₁ i = intCast z₁ i := congrFun hjx₁ i
        change (k : ℝ) * ((1 - t) * x₁ i) = intCast z₁ i
        rw [← h1, h1mt]; field_simp [hkpos.ne']
      | inr l =>
        have h2 : ((k - j : ℕ) : ℝ) * x₂ l = intCast z₂ l := congrFun hkjx₂ l
        change (k : ℝ) * (t * x₂ l) = intCast z₂ l
        rw [← h2]; dsimp [t]; field_simp [hkpos.ne']

/-- **Braun's Free-Sum Count Decomposition**:
$\mathrm{ehr}_{Q_1 \oplus Q_2}(k) = \mathrm{ehr}_{Q_2}(k) + \sum_{j=1}^{k}
(\mathrm{ehr}_{Q_1}(j) - \mathrm{ehr}_{Q_1}(j - 1))\,\mathrm{ehr}_{Q_2}(k - j)$. -/
theorem ehrCount_freeSum_eq_sum {ι κ : Type*} [Fintype ι] [Finite κ]
    {Q₁ : Set (ι → ℝ)} {Q₂ : Set (κ → ℝ)}
    (hQ₁ : IsReflexive Q₁)
    (hQ₂conv : Convex ℝ Q₂) (hQ₂bdd : Bornology.IsBounded Q₂) (hQ₂0 : (0 : κ → ℝ) ∈ Q₂)
    (k : ℕ) :
    ehrCount (freeSum Q₁ Q₂) k =
      ehrCount Q₂ k +
        ∑ j ∈ Finset.Icc 1 k,
          (ehrCount Q₁ j - ehrCount Q₁ (j - 1)) * ehrCount Q₂ (k - j) := by
  classical
  obtain ⟨T, hT⟩ := isIntegralPolytope_iff.mp hQ₁.isIntegralPolytope_polarDual
  have hQ₁_fin : ∀ m : ℕ, (latticeSet Q₁ m).Finite := fun m ↦
    finite_latticeSet_of_isBounded hQ₁.isIntegralPolytope.isBounded m
  have hQ₂_fin : ∀ m : ℕ, (latticeSet Q₂ m).Finite := fun m ↦
    finite_latticeSet_of_isBounded hQ₂bdd m
  have hshell_eq : ∀ j : ℕ,
      {z₁ : ι → ℤ | polarGauge T z₁ = j} =
        if j = 0 then latticeSet Q₁ 0 else latticeSet Q₁ j \ latticeSet Q₁ (j - 1) := fun j ↦ by
    ext z₁; split_ifs with hj0
    · subst hj0; simp only [Set.mem_ofPred_eq, mem_latticeSet_iff_intCast,
        intCast_mem_nsmul_iff_polarGauge_le hQ₁ hT]; omega
    · simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_latticeSet_iff_intCast,
        intCast_mem_nsmul_iff_polarGauge_le hQ₁ hT]; omega
  have hshell_card_zero : Set.ncard {z₁ : ι → ℤ | polarGauge T z₁ = 0} = 1 := by
    rw [hshell_eq 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      latticeSet_zero_of_nonempty ⟨0, hQ₁.zero_mem⟩, Set.ncard_singleton]
  have hshell_card_pos : ∀ j : ℕ, 1 ≤ j →
      Set.ncard {z₁ : ι → ℤ | polarGauge T z₁ = j} = ehrCount Q₁ j - ehrCount Q₁ (j - 1) := by
    intro j hj
    rw [hshell_eq j, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      Set.ncard_sdiff' (fun z₁ hz₁ ↦ ?_) (hQ₁_fin j), ehrCount_def, ehrCount_def]
    rw [mem_latticeSet_iff_intCast, intCast_mem_nsmul_iff_polarGauge_le hQ₁ hT] at hz₁ ⊢; omega
  let fib : ℕ → Finset (ι ⊕ κ → ℤ) := fun j ↦
    (((hQ₁_fin j).toFinset.filter fun z₁ ↦ polarGauge T z₁ = j) ×ˢ
      (hQ₂_fin (k - j)).toFinset).image fun p ↦ Sum.elim p.1 p.2
  have hS_coe : (((Finset.range (k + 1)).biUnion fib : Finset (ι ⊕ κ → ℤ)) : Set (ι ⊕ κ → ℤ)) =
      latticeSet (freeSum Q₁ Q₂) k := by
    ext z; simp only [fib, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
      Finset.coe_image, Finset.coe_product, Finset.coe_filter, Set.mem_image, Set.mem_prod,
      Finset.mem_coe, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    have hz_eq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext s; cases s <;> rfl
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨j, hjk, ⟨z₁, z₂⟩, ⟨⟨_, hpg⟩, hz₂⟩, rfl⟩
      dsimp only at hpg hz₂
      exact (mem_latticeSet_freeSum_iff_polarGauge hQ₁ hQ₂conv hQ₂0 hT k z₁ z₂).mpr
        ⟨by omega, by simpa [hpg] using hz₂⟩
    · rw [hz_eq] at hz
      obtain ⟨hjk, hz₂⟩ := (mem_latticeSet_freeSum_iff_polarGauge hQ₁ hQ₂conv hQ₂0 hT k
        (z ∘ Sum.inl) (z ∘ Sum.inr)).mp hz
      refine ⟨polarGauge T (z ∘ Sum.inl), Nat.lt_succ_of_le hjk, (z ∘ Sum.inl, z ∘ Sum.inr),
        ⟨⟨?_, rfl⟩, hz₂⟩, hz_eq.symm⟩
      dsimp only; rw [mem_latticeSet_iff_intCast, intCast_mem_nsmul_iff_polarGauge_le hQ₁ hT]
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) fib := by
    intro j₁ _ j₂ _ hjne; change Disjoint (fib j₁) (fib j₂); rw [Finset.disjoint_left]
    rintro z hz₁ hz₂
    simp only [fib, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hz₁ hz₂
    rcases hz₁ with ⟨⟨a₁, b₁⟩, ⟨⟨_, hpg₁⟩, _⟩, rfl⟩
    rcases hz₂ with ⟨⟨a₂, b₂⟩, ⟨⟨_, hpg₂⟩, _⟩, heq⟩
    dsimp only at hpg₁ hpg₂ heq
    have ha : a₂ = a₁ := funext fun i ↦ congrFun heq (Sum.inl i)
    subst ha; exact hjne (hpg₁.symm.trans hpg₂)
  have hfib_card : ∀ j : ℕ,
      (fib j).card = Set.ncard {z₁ : ι → ℤ | polarGauge T z₁ = j} * ehrCount Q₂ (k - j) := by
    intro j
    have hinj : Set.InjOn (fun p : (ι → ℤ) × (κ → ℤ) ↦ Sum.elim p.1 p.2)
        ↑(((hQ₁_fin j).toFinset.filter fun z₁ ↦ polarGauge T z₁ = j) ×ˢ
          (hQ₂_fin (k - j)).toFinset) := fun _ _ _ _ h ↦ Prod.ext
      (funext fun i ↦ congrFun h (Sum.inl i)) (funext fun l ↦ congrFun h (Sum.inr l))
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    have hset1 : (((hQ₁_fin j).toFinset.filter fun z₁ ↦ polarGauge T z₁ = j) : Set (ι → ℤ)) =
        {z₁ : ι → ℤ | polarGauge T z₁ = j} := by
      ext z₁; simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset,
        and_iff_right_iff_imp]
      intro hpg
      rw [mem_latticeSet_iff_intCast, intCast_mem_nsmul_iff_polarGauge_le hQ₁ hT]; omega
    rw [← Set.ncard_coe_finset, hset1, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset, ehrCount_def]
  have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by ext; simp
  rw [ehrCount_def, ← hS_coe, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl (fun j _ ↦ hfib_card j), Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k),
    hIco, hshell_card_zero, one_mul, Nat.sub_zero]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hshell_card_pos j (Finset.mem_Icc.mp hj).1]

/-- **Braun's Ehrhart Series Identity**:
$\mathrm{Ehr}_{Q_1 \oplus Q_2}(X) = (1 - X)\,\mathrm{Ehr}_{Q_1}(X)\,\mathrm{Ehr}_{Q_2}(X)$. -/
theorem ehrhartSeries_freeSum {ι κ : Type*} [Fintype ι] [Finite κ]
    {Q₁ : Set (ι → ℝ)} {Q₂ : Set (κ → ℝ)}
    (hQ₁ : IsReflexive Q₁)
    (hQ₂conv : Convex ℝ Q₂) (hQ₂bdd : Bornology.IsBounded Q₂) (hQ₂0 : (0 : κ → ℝ) ∈ Q₂) :
    ehrhartSeries (freeSum Q₁ Q₂) =
      (1 - PowerSeries.X) * ehrhartSeries Q₁ * ehrhartSeries Q₂ := by
  ext k
  have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by ext; simp
  rw [coeff_ehrhartSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i ((1 - PowerSeries.X) * ehrhartSeries Q₁) *
        PowerSeries.coeff j (ehrhartSeries Q₂)) k,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k), hIco]
  have hc0 : PowerSeries.coeff 0 ((1 - PowerSeries.X) * ehrhartSeries Q₁) = 1 := by
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
      coeff_ehrhartSeries, ehrCount_zero ⟨0, hQ₁.zero_mem⟩, Nat.cast_one]
  have hcj : ∀ j ∈ Finset.Icc 1 k,
      PowerSeries.coeff j ((1 - PowerSeries.X) * ehrhartSeries Q₁) =
        ((ehrCount Q₁ j - ehrCount Q₁ (j - 1) : ℕ) : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hle : ehrCount Q₁ m ≤ ehrCount Q₁ (m + 1) := by
      have hsub : latticeSet Q₁ m ⊆ latticeSet Q₁ (m + 1) := fun z hz ↦ by
        rw [mem_latticeSet_iff_intCast, Set.mem_smul_set] at hz ⊢; rcases hz with ⟨x, hx, hxm⟩
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have hα1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
          (div_le_one hpos).mpr (Nat.cast_le.mpr (Nat.le_succ m))
        have hmem := hQ₁.isIntegralPolytope.convex hx hQ₁.zero_mem
          (div_nonneg (Nat.cast_nonneg _) hpos.le) (sub_nonneg.mpr hα1) (add_sub_cancel _ _)
        rw [smul_zero, add_zero] at hmem
        exact ⟨((m : ℝ) / ((m + 1 : ℕ) : ℝ)) • x, hmem,
          by rw [smul_smul, mul_div_cancel₀ _ hpos.ne', hxm]⟩
      exact Set.ncard_le_ncard hsub
        (finite_latticeSet_of_isBounded hQ₁.isIntegralPolytope.isBounded (m + 1))
    rw [Nat.succ_eq_add_one, sub_mul, one_mul, map_sub, coeff_ehrhartSeries,
      PowerSeries.coeff_succ_X_mul, coeff_ehrhartSeries, Nat.add_sub_cancel, Nat.cast_sub hle]
  rw [hc0, one_mul, Nat.sub_zero, coeff_ehrhartSeries,
    ehrCount_freeSum_eq_sum hQ₁ hQ₂conv hQ₂bdd hQ₂0 k, Nat.cast_add, Nat.cast_sum]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hcj j hj, coeff_ehrhartSeries, Nat.cast_mul]

private lemma one_sub_X_pow_mul_ehrhartSeries_freeSum {ι κ : Type*} [Fintype ι] [Finite κ]
    {Q₁ : Set (ι → ℝ)} {Q₂ : Set (κ → ℝ)}
    (hQ₁ : IsReflexive Q₁)
    (hQ₂conv : Convex ℝ Q₂) (hQ₂bdd : Bornology.IsBounded Q₂) (hQ₂0 : (0 : κ → ℝ) ∈ Q₂)
    (hQ₁rat : HasEhrhartRationalSeries Q₁) (hQ₂rat : HasEhrhartRationalSeries Q₂) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim (freeSum Q₁ Q₂) + 1) *
      ehrhartSeries (freeSum Q₁ Q₂) =
      ((hStarPoly Q₁ * hStarPoly Q₂ : ℝ[X]) : PowerSeries ℝ) := by
  have hdim : affineDim (freeSum Q₁ Q₂) = affineDim Q₁ + affineDim Q₂ :=
    affineDim_freeSum hQ₁.zero_mem hQ₂0
  rw [hdim, ehrhartSeries_freeSum hQ₁ hQ₂conv hQ₂bdd hQ₂0, Polynomial.coe_mul,
    ← hasEhrhartRationalSeries_iff.mp hQ₁rat, ← hasEhrhartRationalSeries_iff.mp hQ₂rat]
  have hexp : (affineDim Q₁ + affineDim Q₂ + 1) + 1 =
      (affineDim Q₁ + 1) + (affineDim Q₂ + 1) := by ring
  calc
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim Q₁ + affineDim Q₂ + 1) *
        ((1 - PowerSeries.X) * ehrhartSeries Q₁ * ehrhartSeries Q₂)
      = ((1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim Q₁ + affineDim Q₂ + 1) *
          (1 - PowerSeries.X)) * (ehrhartSeries Q₁ * ehrhartSeries Q₂) := by ring
    _ = (1 - PowerSeries.X : PowerSeries ℝ) ^ ((affineDim Q₁ + 1) + (affineDim Q₂ + 1)) *
          (ehrhartSeries Q₁ * ehrhartSeries Q₂) := by rw [← pow_succ, hexp]
    _ = ((1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim Q₁ + 1) * ehrhartSeries Q₁) *
          ((1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim Q₂ + 1) * ehrhartSeries Q₂) := by
        rw [pow_add]; ring

/-- **Braun's Free-Sum $h^*$-Polynomial Theorem**:
$h^*(Q_1 \oplus Q_2; X) = h^*(Q_1; X)\,h^*(Q_2; X)$ when $Q_1$ is reflexive, $Q_2$ is convex,
bounded, and contains $0$, and both have rational Ehrhart series. -/
theorem hStarPoly_freeSum {ι κ : Type*} [Fintype ι] [Finite κ]
    {Q₁ : Set (ι → ℝ)} {Q₂ : Set (κ → ℝ)}
    (hQ₁ : IsReflexive Q₁)
    (hQ₂conv : Convex ℝ Q₂) (hQ₂bdd : Bornology.IsBounded Q₂) (hQ₂0 : (0 : κ → ℝ) ∈ Q₂)
    (hQ₁rat : HasEhrhartRationalSeries Q₁) (hQ₂rat : HasEhrhartRationalSeries Q₂) :
    hStarPoly (freeSum Q₁ Q₂) = hStarPoly Q₁ * hStarPoly Q₂ := by
  have hdeg : (hStarPoly Q₁ * hStarPoly Q₂).natDegree ≤ affineDim (freeSum Q₁ Q₂) := by
    rw [affineDim_freeSum hQ₁.zero_mem hQ₂0]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_hStarPoly_le Q₁) (natDegree_hStarPoly_le Q₂))
  exact hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries rfl hdeg
    (one_sub_X_pow_mul_ehrhartSeries_freeSum hQ₁ hQ₂conv hQ₂bdd hQ₂0 hQ₁rat hQ₂rat)

/-- The free sum $Q_1 \oplus Q_2$ has a rational Ehrhart series when $Q_1$ is reflexive, $Q_2$ is
convex, bounded, and contains $0$, and both summands have rational Ehrhart series. -/
theorem hasEhrhartRationalSeries_freeSum {ι κ : Type*} [Fintype ι] [Finite κ]
    {Q₁ : Set (ι → ℝ)} {Q₂ : Set (κ → ℝ)}
    (hQ₁ : IsReflexive Q₁)
    (hQ₂conv : Convex ℝ Q₂) (hQ₂bdd : Bornology.IsBounded Q₂) (hQ₂0 : (0 : κ → ℝ) ∈ Q₂)
    (hQ₁rat : HasEhrhartRationalSeries Q₁) (hQ₂rat : HasEhrhartRationalSeries Q₂) :
    HasEhrhartRationalSeries (freeSum Q₁ Q₂) := by
  have hdeg : (hStarPoly Q₁ * hStarPoly Q₂).natDegree ≤ affineDim (freeSum Q₁ Q₂) := by
    rw [affineDim_freeSum hQ₁.zero_mem hQ₂0]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_hStarPoly_le Q₁) (natDegree_hStarPoly_le Q₂))
  exact hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries rfl hdeg
    (one_sub_X_pow_mul_ehrhartSeries_freeSum hQ₁ hQ₂conv hQ₂bdd hQ₂0 hQ₁rat hQ₂rat)

/-- For reflexive polytopes $Q_1$ and $Q_2$ with rational Ehrhart series,
$h^*(Q_1 \oplus Q_2; X) = h^*(Q_1; X)\,h^*(Q_2; X)$. -/
theorem IsReflexive.hStarPoly_freeSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q₁ : Set (ι → ℝ)} {Q₂ : Set (κ → ℝ)}
    (hQ₁ : IsReflexive Q₁) (hQ₂ : IsReflexive Q₂)
    (hQ₁rat : HasEhrhartRationalSeries Q₁) (hQ₂rat : HasEhrhartRationalSeries Q₂) :
    hStarPoly (LatticePolytope.freeSum Q₁ Q₂) = hStarPoly Q₁ * hStarPoly Q₂ :=
  LatticePolytope.hStarPoly_freeSum hQ₁ hQ₂.isIntegralPolytope.convex
    hQ₂.isIntegralPolytope.isBounded hQ₂.zero_mem hQ₁rat hQ₂rat

/-- The free sum of two reflexive polytopes with rational Ehrhart series has a rational Ehrhart
series. -/
theorem IsReflexive.hasEhrhartRationalSeries_freeSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q₁ : Set (ι → ℝ)} {Q₂ : Set (κ → ℝ)}
    (hQ₁ : IsReflexive Q₁) (hQ₂ : IsReflexive Q₂)
    (hQ₁rat : HasEhrhartRationalSeries Q₁) (hQ₂rat : HasEhrhartRationalSeries Q₂) :
    HasEhrhartRationalSeries (LatticePolytope.freeSum Q₁ Q₂) :=
  LatticePolytope.hasEhrhartRationalSeries_freeSum hQ₁ hQ₂.isIntegralPolytope.convex
    hQ₂.isIntegralPolytope.isBounded hQ₂.zero_mem hQ₁rat hQ₂rat

/-- Reindexing coordinates by an equivalence $e : \iota \simeq \kappa$ preserves the
$h^*$-polynomial. -/
theorem hStarPoly_reindexPolytope {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    hStarPoly (reindexPolytope e P) = hStarPoly P := by
  have hehr : ehrhartSeries (reindexPolytope e P) = ehrhartSeries P := by
    ext q; rw [coeff_ehrhartSeries, ehrCount_reindexPolytope, coeff_ehrhartSeries]
  rw [hStarPoly_def, affineDim_reindexPolytope, hStarPolyAt_def, hehr, ← hStarPolyAt_def,
    ← hStarPoly_def]

/-- A finite indexed free sum of reflexive polytopes with rational Ehrhart series has a rational
Ehrhart series. -/
theorem hasEhrhartRationalSeries_indexedFreeSum {α : Type u} [Finite α]
    {ι : α → Type v} [∀ a, Fintype (ι a)] {Q : ∀ a, Set (ι a → ℝ)}
    (hQ : ∀ a, IsReflexive (Q a)) (hQrat : ∀ a, HasEhrhartRationalSeries (Q a)) :
    HasEhrhartRationalSeries (indexedFreeSum Q) := by
  have := Fintype.ofFinite α
  refine Fintype.induction_empty_option
    (P := fun (α : Type u) _ ↦ ∀ {ι : α → Type v} [∀ a, Fintype (ι a)]
      {Q : ∀ a, Set (ι a → ℝ)}, (∀ a, IsReflexive (Q a)) →
        (∀ a, HasEhrhartRationalSeries (Q a)) → HasEhrhartRationalSeries (indexedFreeSum Q))
    ?_ ?_ ?_ α hQ hQrat
  · intro β γ _ e ih ι _ Q hQ hQrat
    let _ : Fintype β := Fintype.ofEquiv γ e.symm
    rw [indexedFreeSum_reindex e]
    exact (ih (fun b ↦ hQ (e b)) (fun b ↦ hQrat (e b))).reindexPolytope _
  · intro ι _ Q _ _
    rw [indexedFreeSum_empty]; exact hasEhrhartRationalSeries_singleton_zero _
  · intro β _ ih ι _ Q hQ hQrat
    rw [indexedFreeSum_option_eq_reindexPolytope]
    have htail := isReflexive_indexedFreeSum (fun b ↦ hQ (some b))
    exact ((hQ none).hasEhrhartRationalSeries_freeSum htail (hQrat none)
      (ih (fun b ↦ hQ (some b)) (fun b ↦ hQrat (some b)))).reindexPolytope _

/-- **Multiplicativity of $h^*$-Polynomials on Indexed Free Sums**:
$h^*\bigl(\bigoplus_{a \in \alpha} Q_a; X\bigr) = \prod_{a \in \alpha} h^*(Q_a; X)$ for any
finite family of reflexive polytopes with rational Ehrhart series. -/
theorem hStarPoly_indexedFreeSum {α : Type u} [Fintype α]
    {ι : α → Type v} [∀ a, Fintype (ι a)] {Q : ∀ a, Set (ι a → ℝ)}
    (hQ : ∀ a, IsReflexive (Q a)) (hQrat : ∀ a, HasEhrhartRationalSeries (Q a)) :
    hStarPoly (indexedFreeSum Q) = ∏ a : α, hStarPoly (Q a) := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type u) _ ↦ ∀ {ι : α → Type v} [∀ a, Fintype (ι a)]
      {Q : ∀ a, Set (ι a → ℝ)}, (∀ a, IsReflexive (Q a)) →
        (∀ a, HasEhrhartRationalSeries (Q a)) →
        hStarPoly (indexedFreeSum Q) = ∏ a : α, hStarPoly (Q a))
    ?_ ?_ ?_ α hQ hQrat
  · intro β γ _ e ih ι _ Q hQ hQrat
    let _ : Fintype β := Fintype.ofEquiv γ e.symm
    rw [indexedFreeSum_reindex e, hStarPoly_reindexPolytope,
      ih (fun b ↦ hQ (e b)) (fun b ↦ hQrat (e b)), e.prod_comp (fun a ↦ hStarPoly (Q a))]
  · intro ι _ Q _ _
    rw [indexedFreeSum_empty, hStarPoly_singleton_zero]; simp
  · intro β _ ih ι _ Q hQ hQrat
    rw [Fintype.prod_option, indexedFreeSum_option_eq_reindexPolytope, hStarPoly_reindexPolytope]
    have htail := isReflexive_indexedFreeSum (fun b ↦ hQ (some b))
    rw [(hQ none).hStarPoly_freeSum htail (hQrat none)
      (hasEhrhartRationalSeries_indexedFreeSum (fun b ↦ hQ (some b))
        (fun b ↦ hQrat (some b))),
      ih (fun b ↦ hQ (some b)) (fun b ↦ hQrat (some b))]

/-- Every $n$-fold iterated free sum of a reflexive polytope with rational Ehrhart series has a
rational Ehrhart series. -/
theorem hasEhrhartRationalSeries_iterFreeSum {ι : Type*} [Fintype ι] {Q : Set (ι → ℝ)}
    (hQ : IsReflexive Q) (hQrat : HasEhrhartRationalSeries Q) (n : ℕ) :
    HasEhrhartRationalSeries (iterFreeSum Q n) := by
  rw [iterFreeSum_eq_reindexPolytope_indexedFreeSum]
  exact (hasEhrhartRationalSeries_indexedFreeSum (α := Fin n)
    (fun _ ↦ hQ) (fun _ ↦ hQrat)).reindexPolytope _

/-- **Iterated Braun Formula**: for a reflexive polytope $Q$ with rational Ehrhart series and
every $n \in \mathbb{N}$, $h^*(Q^{\oplus n}; X) = h^*(Q; X)^n$. -/
theorem hStarPoly_iterFreeSum {ι : Type*} [Fintype ι] {Q : Set (ι → ℝ)}
    (hQ : IsReflexive Q) (hQrat : HasEhrhartRationalSeries Q) (n : ℕ) :
    hStarPoly (iterFreeSum Q n) = hStarPoly Q ^ n := by
  rw [iterFreeSum_eq_reindexPolytope_indexedFreeSum, hStarPoly_reindexPolytope,
    hStarPoly_indexedFreeSum (α := Fin n) (fun _ ↦ hQ) (fun _ ↦ hQrat),
    Finset.prod_const, Finset.card_fin]

end BraunFreeSum

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma ehrCount_finOne_Icc (a b : ℕ) (q : ℕ) :
    ehrCount {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-(a : ℝ)) (b : ℝ)} q = (a + b) * q + 1 := by
  let P : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-(a : ℝ)) (b : ℝ)}
  have hset : latticeSet P q = {z : Fin 1 → ℤ | -((a : ℤ) * q) ≤ z 0 ∧ z 0 ≤ (b : ℤ) * q} := by
    ext z; simp only [P, mem_latticeSet, Set.mem_smul_set, Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hlo, hhi⟩, hqx⟩
      have h0 : (z 0 : ℝ) = (q : ℝ) * x 0 := (congrFun hqx 0).symm
      have h1 : -(((a : ℤ) * (q : ℤ) : ℤ) : ℝ) ≤ (z 0 : ℝ) := by
        rw [h0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
      have h2 : (z 0 : ℝ) ≤ (((b : ℤ) * (q : ℤ) : ℤ) : ℝ) := by
        rw [h0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨hlo, hhi⟩
      by_cases hq : q = 0
      · subst hq; have hz0 : z 0 = 0 := by omega
        exact ⟨0, ⟨by simp, by simp⟩, funext fun i ↦ by fin_cases i; simp [hz0]⟩
      · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
        refine ⟨fun _ ↦ (z 0 : ℝ) / (q : ℝ), ⟨?_, ?_⟩, funext fun i ↦ ?_⟩
        · rw [le_div_iff₀ hqpos]
          have : -(((a : ℤ) * (q : ℤ) : ℤ) : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast hlo
          push_cast at this; linarith
        · rw [div_le_iff₀ hqpos]
          have : (z 0 : ℝ) ≤ (((b : ℤ) * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
          push_cast at this; linarith
        · fin_cases i; simp [mul_div_cancel₀ _ hqpos.ne']
  have heq : latticeSet P q ≃ Fin ((a + b) * q + 1) :=
    { toFun := fun z ↦ ⟨(z.1 0 + (a : ℤ) * q).toNat, by
        have hz := (Set.ext_iff.mp hset z.1).mp z.2; dsimp at hz
        have hnn : (0 : ℤ) ≤ z.1 0 + (a : ℤ) * q := by linarith [hz.1]
        zify; rw [Int.toNat_of_nonneg hnn]; nlinarith [hz.2]⟩
      invFun := fun k ↦ ⟨fun _ ↦ (k.1 : ℤ) - (a : ℤ) * q,
        (Set.ext_iff.mp hset _).mpr (by
          dsimp; have hlt := k.isLt; zify at hlt; constructor <;> nlinarith)⟩
      left_inv := fun z ↦ by
        have hz := (Set.ext_iff.mp hset z.1).mp z.2; dsimp at hz
        ext i; fin_cases i; dsimp; omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma hStarPoly_finOne_linear {P : Set (Fin 1 → ℝ)} (hdim : affineDim P = 1)
    (c : ℕ) (hcount : ∀ q : ℕ, ehrCount P q = (c + 1) * q + 1) :
    HasEhrhartRationalSeries P ∧ hStarPoly P = 1 + Polynomial.C (c : ℝ) * Polynomial.X := by
  have hdeg : (1 + Polynomial.C (c : ℝ) * Polynomial.X).natDegree ≤ affineDim P := by
    rw [hdim]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim P + 1) * ehrhartSeries P =
      ((1 + Polynomial.C (c : ℝ) * Polynomial.X : ℝ[X]) : PowerSeries ℝ) := by
    have hsub : (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * ehrhartSeries P =
        (1 - PowerSeries.X) * ehrhartSeries P -
          PowerSeries.X * ((1 - PowerSeries.X) * ehrhartSeries P) := by ring
    rw [hdim]; ext k
    rcases k with _ | _ | k
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_sub, map_one,
        PowerSeries.constantCoeff_X, sub_zero, one_pow, one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ehrhartSeries, hcount]; simp
    · rw [hsub, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X]
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, coeff_ehrhartSeries, hcount]
      simp
    · have h3 : ((1 + Polynomial.C (c : ℝ) * Polynomial.X : ℝ[X]) : PowerSeries ℝ).coeff
          (k + 2) = 0 := by
        rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X]; simp
      rw [h3, hsub]; simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        coeff_ehrhartSeries, hcount]
      push_cast; ring
  exact ⟨hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries rfl hdeg hser,
    hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries rfl hdeg hser⟩

/-- The $q$-th Ehrhart count of $[-1, 1]$ is $2q + 1$. -/
theorem ehrCount_symmUnitInterval (q : ℕ) : ehrCount symmUnitInterval q = 2 * q + 1 := by
  simpa [symmUnitInterval_def] using ehrCount_finOne_Icc 1 1 q

/-- The symmetric unit interval $[-1, 1]$ has a rational Ehrhart series. -/
theorem hasEhrhartRationalSeries_symmUnitInterval : HasEhrhartRationalSeries symmUnitInterval := by
  have hdim : affineDim symmUnitInterval = 1 := by
    simpa using affineDim_eq_card_of_nonempty_interior
      ⟨0, isReflexive_symmUnitInterval.zero_mem_interior⟩
  exact (hStarPoly_finOne_linear hdim 1 ehrCount_symmUnitInterval).1

/-- The $h^*$-polynomial of $[-1, 1]$ is $1 + X$. -/
theorem hStarPoly_symmUnitInterval : hStarPoly symmUnitInterval = 1 + Polynomial.X := by
  have hdim : affineDim symmUnitInterval = 1 := by
    simpa using affineDim_eq_card_of_nonempty_interior
      ⟨0, isReflexive_symmUnitInterval.zero_mem_interior⟩
  simpa using (hStarPoly_finOne_linear hdim 1 ehrCount_symmUnitInterval).2

/-- **Positive Non-Vacuity Witness**: $[-1, 1] \oplus [-1, 1]$ is reflexive with
$h^*([-1, 1] \oplus [-1, 1]; X) = (1 + X)^2$. -/
theorem hStarPoly_freeSum_symmUnitInterval :
    IsReflexive (freeSum symmUnitInterval symmUnitInterval) ∧
      hStarPoly (freeSum symmUnitInterval symmUnitInterval) = (1 + Polynomial.X) ^ 2 := by
  have hrefl := isReflexive_symmUnitInterval
  have hrat := hasEhrhartRationalSeries_symmUnitInterval
  refine ⟨hrefl.freeSum hrefl, ?_⟩
  rw [hrefl.hStarPoly_freeSum hrefl hrat hrat, hStarPoly_symmUnitInterval, sq]

/-- The $q$-th Ehrhart count of $[-1, 2]$ is $3q + 1$. -/
theorem ehrCount_asymInterval (q : ℕ) : ehrCount asymInterval q = 3 * q + 1 := by
  simpa [asymInterval_def] using ehrCount_finOne_Icc 1 2 q

/-- The asymmetric interval $[-1, 2]$ has a rational Ehrhart series. -/
theorem hasEhrhartRationalSeries_asymInterval : HasEhrhartRationalSeries asymInterval := by
  have hdim : affineDim asymInterval = 1 := by
    simpa using affineDim_eq_card_of_nonempty_interior ⟨0, zero_mem_interior_asymInterval⟩
  exact (hStarPoly_finOne_linear hdim 2 ehrCount_asymInterval).1

/-- The $h^*$-polynomial of $[-1, 2]$ is $1 + 2X$. -/
theorem hStarPoly_asymInterval : hStarPoly asymInterval = 1 + 2 * Polynomial.X := by
  have hdim : affineDim asymInterval = 1 := by
    simpa using affineDim_eq_card_of_nonempty_interior ⟨0, zero_mem_interior_asymInterval⟩
  have h := (hStarPoly_finOne_linear hdim 2 ehrCount_asymInterval).2
  simpa only [Nat.cast_ofNat, map_ofNat] using h

/-- The free sum $[-1, 2] \oplus [-1, 2]$ contains exactly $8$ lattice points. -/
theorem ehrCount_freeSum_asymInterval_one :
    ehrCount (freeSum asymInterval asymInterval) 1 = 8 := by
  let P8 : (Fin 1 ⊕ Fin 1 → ℤ) → Prop := fun z ↦
    let a := z (Sum.inl 0); let b := z (Sum.inr 0)
    a + b ≤ 2 ∧ -a - b ≤ 1 ∧ a - 2 * b ≤ 2 ∧ -2 * a + b ≤ 2 ∧
      -1 ≤ a ∧ a ≤ 2 ∧ -1 ≤ b ∧ b ≤ 2
  have hset : latticeSet (freeSum asymInterval asymInterval) 1 = {z | P8 z} := by
    ext z; rw [mem_latticeSet_iff_intCast, Nat.cast_one, one_smul]
    simp only [P8, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ?_, fun ⟨h1, h2, h3, h4, ha0, ha1, hb0, hb1⟩ ↦ ?_⟩
    · rw [freeSum_def] at hz
      have hhalf : ∀ (c₁ c₂ d : ℝ),
          (∀ x ∈ asymInterval, c₁ * x 0 ≤ d) → (∀ y ∈ asymInterval, c₂ * y 0 ≤ d) →
          c₁ * (z (Sum.inl 0) : ℝ) + c₂ * (z (Sum.inr 0) : ℝ) ≤ d := fun c₁ c₂ d hc₁ hc₂ ↦ by
        change intCast z ∈
          {w : Fin 1 ⊕ Fin 1 → ℝ | c₁ * w (Sum.inl 0) + c₂ * w (Sum.inr 0) ≤ d}
        refine convexHull_min ?_ (fun u hu v hv α β hα hβ hαβ ↦ ?_) hz
        · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
          · simpa [intCast_apply] using hc₁ x hx
          · simpa [intCast_apply] using hc₂ y hy
        · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
          calc
            c₁ * (α * u (Sum.inl 0) + β * v (Sum.inl 0)) +
                c₂ * (α * u (Sum.inr 0) + β * v (Sum.inr 0))
              = α * (c₁ * u (Sum.inl 0) + c₂ * u (Sum.inr 0)) +
                  β * (c₁ * v (Sum.inl 0) + c₂ * v (Sum.inr 0)) := by ring
            _ ≤ α * d + β * d :=
                add_le_add (mul_le_mul_of_nonneg_left hu hα) (mul_le_mul_of_nonneg_left hv hβ)
            _ = d := by linear_combination d * hαβ
      have h_ineq : ∀ c₁ c₂ d : ℤ,
          -c₁ ≤ d → 2 * c₁ ≤ d → -c₂ ≤ d → 2 * c₂ ≤ d →
          c₁ * z (Sum.inl 0) + c₂ * z (Sum.inr 0) ≤ d := fun c₁ c₂ d p1 p2 p3 p4 ↦ by
        have hr : (c₁ : ℝ) * (z (Sum.inl 0) : ℝ) + (c₂ : ℝ) * (z (Sum.inr 0) : ℝ) ≤ (d : ℝ) :=
          hhalf c₁ c₂ d
            (fun x hx ↦ by
              simp only [asymInterval_def, Set.mem_ofPred_eq, Set.mem_Icc] at hx
              have h1' : -((c₁ : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast p1
              have h2' : 2 * ((c₁ : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast p2
              nlinarith)
            (fun y hy ↦ by
              simp only [asymInterval_def, Set.mem_ofPred_eq, Set.mem_Icc] at hy
              have h3' : -((c₂ : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast p3
              have h4' : 2 * ((c₂ : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast p4
              nlinarith)
        exact_mod_cast hr
      exact ⟨by have := h_ineq 1 1 2 (by omega) (by omega) (by omega) (by omega); omega,
        by have := h_ineq (-1) (-1) 1 (by omega) (by omega) (by omega) (by omega); omega,
        by have := h_ineq 1 (-2) 2 (by omega) (by omega) (by omega) (by omega); omega,
        by have := h_ineq (-2) 1 2 (by omega) (by omega) (by omega) (by omega); omega,
        by have := h_ineq (-1) 0 1 (by omega) (by omega) (by omega) (by omega); omega,
        by have := h_ineq 1 0 2 (by omega) (by omega) (by omega) (by omega); omega,
        by have := h_ineq 0 (-1) 1 (by omega) (by omega) (by omega) (by omega); omega,
        by have := h_ineq 0 1 2 (by omega) (by omega) (by omega) (by omega); omega⟩
    · have mk_pair : ∀ (a b : ℤ) (t x0 y0 : ℝ)
          (_ : 0 ≤ t := by norm_num) (_ : t ≤ 1 := by norm_num)
          (_ : -1 ≤ x0 := by norm_num) (_ : x0 ≤ 2 := by norm_num)
          (_ : -1 ≤ y0 := by norm_num) (_ : y0 ≤ 2 := by norm_num)
          (_ : (a : ℝ) = (1 - t) * x0 := by norm_num) (_ : (b : ℝ) = t * y0 := by norm_num),
          (fun s : Fin 1 ⊕ Fin 1 ↦ ((if s = Sum.inl 0 then a else b : ℤ) : ℝ)) ∈
            freeSum asymInterval asymInterval := fun a b t x0 y0 ht0 ht1 hx0 hx1 hy0 hy1 ha hb ↦ by
        have heq : (fun s : Fin 1 ⊕ Fin 1 ↦ ((if s = Sum.inl 0 then a else b : ℤ) : ℝ)) =
            (1 - t) • Sum.elim (fun _ : Fin 1 ↦ x0) (0 : Fin 1 → ℝ) +
              t • Sum.elim (0 : Fin 1 → ℝ) (fun _ : Fin 1 ↦ y0) := funext fun s ↦ by
          cases s with
          | inl i => fin_cases i; simp [ha]
          | inr i => fin_cases i; simp [hb]
        rw [heq]
        exact (convex_freeSum _ _)
          (sumElimLeft_mem_freeSum (by simpa [asymInterval_def] using ⟨hx0, hx1⟩))
          (sumElimRight_mem_freeSum (by simpa [asymInterval_def] using ⟨hy0, hy1⟩))
          (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      have hz_if : intCast z = fun s : Fin 1 ⊕ Fin 1 ↦
          ((if s = Sum.inl 0 then z (Sum.inl 0) else z (Sum.inr 0) : ℤ) : ℝ) := funext fun s ↦ by
        cases s with
        | inl i => fin_cases i; simp [intCast_apply]
        | inr i => fin_cases i; simp [intCast_apply]
      rw [hz_if]
      have hcases : (z (Sum.inl 0) = -1 ∧ z (Sum.inr 0) = 0) ∨
          (z (Sum.inl 0) = 0 ∧ z (Sum.inr 0) = -1) ∨
          (z (Sum.inl 0) = 0 ∧ z (Sum.inr 0) = 0) ∨
          (z (Sum.inl 0) = 0 ∧ z (Sum.inr 0) = 1) ∨
          (z (Sum.inl 0) = 0 ∧ z (Sum.inr 0) = 2) ∨
          (z (Sum.inl 0) = 1 ∧ z (Sum.inr 0) = 0) ∨
          (z (Sum.inl 0) = 1 ∧ z (Sum.inr 0) = 1) ∨
          (z (Sum.inl 0) = 2 ∧ z (Sum.inr 0) = 0) := by omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
          ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
      · exact mk_pair (-1) 0 0 (-1) 0
      · exact mk_pair 0 (-1) 1 0 (-1)
      · exact mk_pair 0 0 0 0 0
      · exact mk_pair 0 1 (1 / 2) 0 2
      · exact mk_pair 0 2 1 0 2
      · exact mk_pair 1 0 (1 / 2) 2 0
      · exact mk_pair 1 1 (1 / 2) 2 2
      · exact mk_pair 2 0 0 2 0
  let F : Finset (Fin 1 ⊕ Fin 1 → ℤ) :=
    ((Finset.Icc (-1 : ℤ) 2 ×ˢ Finset.Icc (-1 : ℤ) 2).image
      (fun p : ℤ × ℤ ↦ Sum.elim (fun _ : Fin 1 ↦ p.1) (fun _ : Fin 1 ↦ p.2))).filter P8
  have hF_coe : (F : Set (Fin 1 ⊕ Fin 1 → ℤ)) =
      latticeSet (freeSum asymInterval asymInterval) 1 := by
    rw [hset]; ext z
    simp only [F, P8, Finset.coe_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
      Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro h; exact ⟨(z (Sum.inl 0), z (Sum.inr 0)), ⟨⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
      ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩,
      funext fun s ↦ by
        cases s with
        | inl i => fin_cases i; rfl
        | inr i => fin_cases i; rfl⟩
  rw [ehrCount_def, ← hF_coe, Set.ncard_coe_finset]; decide

/-- **Sharpness Witness**: for $I = [-1, 2]$ ($h^*(I; X) = 1 + 2X$), the linear coefficient of
$h^*(I \oplus I; X)$ equals $5$, whereas $(h^*(I; X))^2$ has linear coefficient $4$. -/
theorem coeff_one_hStarPoly_freeSum_asymInterval_ne :
    (hStarPoly (freeSum asymInterval asymInterval)).coeff 1 = 5 ∧
      ((hStarPoly asymInterval) ^ 2).coeff 1 = 4 ∧
      (hStarPoly (freeSum asymInterval asymInterval)).coeff 1 ≠
        ((hStarPoly asymInterval) ^ 2).coeff 1 := by
  have hdim : affineDim (freeSum asymInterval asymInterval) = 2 := by
    rw [affineDim_freeSum (interior_subset zero_mem_interior_asymInterval)
      (interior_subset zero_mem_interior_asymInterval)]
    have h1 : affineDim asymInterval = 1 := by
      simpa using affineDim_eq_card_of_nonempty_interior ⟨0, zero_mem_interior_asymInterval⟩
    omega
  have hant1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hcoeff1 : (hStarPoly (freeSum asymInterval asymInterval)).coeff 1 = 5 := by
    rw [hStarPoly_def, hdim, coeff_hStarPolyAt_of_le 2 _ (by omega)]
    have hpow : ((1 - PowerSeries.X : PowerSeries ℝ) ^ 3) =
        1 - 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by ring
    rw [hpow, PowerSeries.coeff_mul, hant1, Finset.sum_pair (by decide)]
    simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
      coeff_ehrhartSeries, ehrCount_freeSum_asymInterval_one,
      ehrCount_zero ⟨0, zero_mem_freeSum_of_left (interior_subset zero_mem_interior_asymInterval)⟩]
    norm_num
  have hsq : ((hStarPoly asymInterval) ^ 2).coeff 1 = 4 := by
    rw [hStarPoly_asymInterval, sq, Polynomial.coeff_mul, hant1, Finset.sum_pair (by decide)]
    simp [Polynomial.coeff_one]; norm_num
  exact ⟨hcoeff1, hsq, by linarith⟩

end Witnesses

end LatticePolytope
