module

public import PaperLib.Probability.SingularSPDE.TorusBesov

/-!
# Periodic Bony Paraproduct Algebra and Lacunary Besov Counterexample Profiles

Under standard Lean axioms, periodic Bony paraproduct bilinearity, constant-function Bony product
identification,
and the lacunary Weierstrass distribution family `torusLacunaryDist` on
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$, built on
`PaperLib.Probability.SingularSPDE.TorusBesov` and consumed by
`PaperLib.Probability.SingularSPDE.ParacontrolledCalculus`.

## Main declarations

* Periodic Bony algebra: `torusParaproduct_ofRealConst_right`,
  `torusParaproduct_sub_ofRealConst_right`, `torusParaproduct_val_of_mem`,
  `torusParaproduct_sub_left`, `torusParaproduct_sub_right`, `torusProduct_ofRealConst_right`.
* Lacunary Weierstrass profiles: `torusLacunaryMode`, `torusLacunarySeq`, `torusLacunaryDist`,
  `torusLPBlock_torusLacunaryDist`, `memTorusBesovHolder_torusLacunaryDist`,
  `not_memLittleTorusBesovHolder_torusLacunaryDist`.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus

namespace ProbabilityTheory

section PeriodicBonyAlgebra

variable {d : ℕ}

/-- Coordinate-wise membership characterization of the frequency cube `torusFreqCube d j`. -/
theorem mem_torusFreqCube_iff (j : ℤ) (k : Fin d → ℤ) :
    k ∈ torusFreqCube d j ↔ ∀ i : Fin d, -(3 * (2 : ℤ) ^ j.toNat) ≤ k i ∧
      k i ≤ 3 * (2 : ℤ) ^ j.toNat := by
  change k ∈ Fintype.piFinset _ ↔ _; simp only [Fintype.mem_piFinset, Finset.mem_Icc]

private lemma norm_mFourier_apply' (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

private lemma torusFreqVec_sub (k₁ k₂ : Fin d → ℤ) :
    torusFreqVec (k₁ - k₂) = torusFreqVec k₁ - torusFreqVec k₂ := by
  ext m; simp [torusFreqVec_apply]

/-- For $j \ge 0$, the block product with a real constant in the second argument vanishes. -/
theorem torusBlockMulHat_ofRealConst_right {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i : ℤ) {j : ℤ} (hj : 0 ≤ j)
    (u : TorusDistribution d) (c : ℝ) (k : Fin d → ℤ) :
    torusBlockMulHat χ ϱ i j u (TorusDistribution.ofRealConst c) k = 0 := by
  rw [torusBlockMulHat_def]; refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
  by_cases h0 : k - k₁ = 0
  · simp [h0, lpSymbol_zero hLP, show j ≠ -1 by omega]
  · simp [h0]

/-- The low-high paraproduct with a constant high-frequency input vanishes identically. -/
theorem torusParaproduct_ofRealConst_right {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (u : TorusDistribution d) (c : ℝ) :
    torusParaproduct χ ϱ u (TorusDistribution.ofRealConst c) = 0 := by
  rw [torusParaproduct_def]
  have hz : ∀ (k : Fin d → ℤ) (j : ℕ), ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u (TorusDistribution.ofRealConst c) k = 0 :=
    fun k j ↦ Finset.sum_eq_zero fun i _ ↦ torusBlockMulHat_ofRealConst_right hLP i (by omega) u c k
  simp_rw [hz, tsum_zero]; exact torusDistOfFourierSeq_zero

/-- Subtracting a constant from the right argument leaves the low-high paraproduct unchanged. -/
theorem torusParaproduct_sub_ofRealConst_right {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (u v : TorusDistribution d) (c : ℝ) :
    torusParaproduct χ ϱ u (v - TorusDistribution.ofRealConst c) = torusParaproduct χ ϱ u v := by
  rw [torusParaproduct_def, torusParaproduct_def]; congr 1; funext k; refine tsum_congr fun j ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [torusBlockMulHat_sub_right, torusBlockMulHat_ofRealConst_right hLP i (by omega), sub_zero]

private lemma torusBlockMulHat_paraproduct_eq_zero_of_large {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {i : ℤ} {j : ℕ} (hi_lo : -1 ≤ i) (hi_hi : i ≤ (j : ℤ) - 1)
    (u v : TorusDistribution d) {k : Fin d → ℤ} (hk : 6 * ‖torusFreqVec k‖ < (2 : ℝ) ^ j) :
    torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k = 0 := by
  rw [torusBlockMulHat_def]; refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
  by_cases h1 : lpSymbol χ ϱ i (torusFreqVec k₁) = 0
  · simp [h1]
  by_cases h2 : lpSymbol χ ϱ ((j : ℤ) + 1) (torusFreqVec (k - k₁)) = 0
  · simp [h2]
  exfalso
  have hk₁_le : ‖torusFreqVec k₁‖ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ j := by
    rcases eq_or_lt_of_le hi_lo with rfl | hi0
    · rw [lpSymbol_neg_one] at h1
      have hm := hLP.2.2.1 (subset_tsupport χ h1); simp only [Set.mem_ofPred_eq] at hm
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    · have hi0' : 0 ≤ i := by omega
      rw [lpSymbol_of_nonneg χ ϱ hi0'] at h1
      have hm := (hLP.2.2.2.1 (subset_tsupport ϱ h1)).2
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Int.toNat_of_nonneg hi0', zpow_neg,
        zpow_natCast, inv_mul_le_iff₀ (by positivity)] at hm
      have hpow : (2 : ℝ) ^ i.toNat * 2 ≤ (2 : ℝ) ^ j := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  rw [lpSymbol_of_nonneg χ ϱ (by omega : 0 ≤ (j : ℤ) + 1)] at h2
  have hlow := (hLP.2.2.2.1 (subset_tsupport ϱ h2)).1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), show -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) by
      omega, zpow_neg, zpow_natCast, le_inv_mul_iff₀ (by positivity), pow_succ] at hlow
  have htri : ‖torusFreqVec (k - k₁)‖ ≤ ‖torusFreqVec k‖ + ‖torusFreqVec k₁‖ := by
    rw [torusFreqVec_sub]; exact norm_sub_le _ _
  linarith

private lemma summable_torusParaproduct_mode {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (u v : TorusDistribution d) (k : Fin d → ℤ) :
    Summable fun j : ℕ ↦ ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * ‖torusFreqVec k‖)
  refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦
    Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [Finset.mem_range, not_lt] at hj
  exact torusBlockMulHat_paraproduct_eq_zero_of_large hLP hi.1 hi.2 u v
    (hN.trans_le ((Nat.cast_le.mpr hj).trans (by exact_mod_cast Nat.lt_two_pow_self.le)))

/-- Exact Fourier mode formula for the Bony low-high paraproduct of Besov distributions. -/
theorem torusParaproduct_val_of_mem {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} {u v : TorusDistribution d}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv : MemTorusBesovHolder χ ϱ β v) (k : Fin d → ℤ) :
    (torusParaproduct χ ϱ u v).val k =
      ∑' j : ℕ, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
        torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k := by
  have hu0 := torusBesovNorm_nonneg χ ϱ α u; have hv0 := torusBesovNorm_nonneg χ ϱ β v
  have htemp : IsTemperateFourierSeq fun k ↦ ∑' j : ℕ, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k := by
    let a := Nat.ceil |α|; let b := Nat.ceil |β|
    let K := torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
      (2 : ℝ) ^ (|α| + |β|) * (6 : ℝ) ^ (a + b) * 36
    refine ⟨a + b + 2, K, by positivity, fun m ↦ ?_⟩
    dsimp only; let N := Nat.ceil (6 * ‖torusFreqVec m‖) + 1
    rw [tsum_eq_sum (s := Finset.range N) fun j hj ↦ Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [Finset.mem_range, not_lt] at hj
      exact torusBlockMulHat_paraproduct_eq_zero_of_large hLP hi.1 hi.2 u v <|
        (Nat.le_ceil _).trans_lt <| (Nat.cast_lt.mpr (by omega : Nat.ceil _ < j)).trans
          (by exact_mod_cast Nat.lt_two_pow_self)]
    set B := torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (|α| + |β|) *
      (6 : ℝ) ^ (a + b) * (1 + ‖torusFreqVec m‖) ^ (a + b)
    have hB0 : 0 ≤ B := by positivity
    have hterm : ∀ j ∈ Finset.range N, ∀ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
        ‖torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v m‖ ≤ B := fun j _ i hi ↦ by
      rw [Finset.mem_Icc] at hi
      by_cases hbig : 6 * ‖torusFreqVec m‖ < (2 : ℝ) ^ j
      · rw [torusBlockMulHat_paraproduct_eq_zero_of_large hLP hi.1 hi.2 u v hbig, norm_zero]
        exact hB0
      · push Not at hbig; have h2j : (2 : ℝ) ^ j ≤ 6 * (1 + ‖torusFreqVec m‖) := by linarith
        have hexp : -(i : ℝ) * α + -(((j : ℤ) + 1 : ℤ) : ℝ) * β ≤
            (|α| + |β|) + (j : ℝ) * ((a : ℝ) + (b : ℝ)) := by
          have hi_abs : |(i : ℝ)| ≤ (j : ℝ) + 1 := by
            have : (-1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
            have : (i : ℝ) ≤ (j : ℝ) - 1 := by exact_mod_cast hi.2
            rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
          have hia : -(i : ℝ) * α ≤ |(i : ℝ)| * |α| :=
            (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
          have hjb : -(((j : ℤ) + 1 : ℤ) : ℝ) * β ≤ ((j : ℝ) + 1) * |β| := by
            rw [show (((j : ℤ) + 1 : ℤ) : ℝ) = (j : ℝ) + 1 by push_cast; ring]
            exact (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)])
          nlinarith [Nat.le_ceil |α|, Nat.le_ceil |β|, abs_nonneg α, abs_nonneg β,
            Nat.cast_nonneg (α := ℝ) j]
        refine (norm_torusBlockMulHat_le hLP hu hv hi.1 (by omega) m).trans ?_
        have hrp : (2 : ℝ) ^ (-(i : ℝ) * α + -(((j : ℤ) + 1 : ℤ) : ℝ) * β) ≤
            (2 : ℝ) ^ (|α| + |β|) * ((6 : ℝ) ^ (a + b) * (1 + ‖torusFreqVec m‖) ^ (a + b)) := by
          refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans ?_
          rw [Real.rpow_add two_pos]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [show (j : ℝ) * ((a : ℝ) + (b : ℝ)) = (j : ℝ) * ((a + b : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h2j (a + b)
        exact (mul_le_mul_of_nonneg_left hrp (mul_nonneg hu0 hv0)).trans_eq (by dsimp [B]; ring)
    have hN_le : (N : ℝ) ≤ 6 * (1 + ‖torusFreqVec m‖) := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ 6 * ‖torusFreqVec m‖ by positivity)
      dsimp [N]; push_cast; linarith
    have hsum : ‖∑ j ∈ Finset.range N, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
        torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v m‖ ≤ ((N : ℝ) * (N : ℝ)) * B := by
      refine (norm_sum_le _ _).trans <| (Finset.sum_le_card_nsmul _ _ ((N : ℝ) * B) fun j hj ↦ ?_
        ).trans (by rw [Finset.card_range, nsmul_eq_mul]; ring_nf; exact le_rfl)
      refine (norm_sum_le _ _).trans <| (Finset.sum_le_card_nsmul _ _ B (hterm j hj)).trans ?_
      rw [nsmul_eq_mul, Int.card_Icc]; rw [Finset.mem_range] at hj
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show ((j : ℤ) - 1 + 1 - (-1)).toNat ≤ N by omega)) hB0
    exact hsum.trans <| (mul_le_mul_of_nonneg_right
      (by nlinarith : (N : ℝ) * (N : ℝ) ≤ 36 * (1 + ‖torusFreqVec m‖) ^ 2) hB0
      ).trans_eq (by dsimp [K, B]; rw [pow_add]; ring)
  rw [torusParaproduct_def]; exact congr_fun (torusDistOfFourierSeq_val_of_temperate htemp) k

/-- Left additivity/subtraction law for the Bony low-high paraproduct on Besov spaces. -/
theorem torusParaproduct_sub_left {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} {u₁ u₂ v : TorusDistribution d}
    (hu₁ : MemTorusBesovHolder χ ϱ α u₁) (hu₂ : MemTorusBesovHolder χ ϱ α u₂)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusParaproduct χ ϱ (u₁ - u₂) v = torusParaproduct χ ϱ u₁ v - torusParaproduct χ ϱ u₂ v := by
  ext k; rw [Submodule.coe_sub, Pi.sub_apply, torusParaproduct_val_of_mem hLP (hu₁.sub hu₂) hv,
    torusParaproduct_val_of_mem hLP hu₁ hv, torusParaproduct_val_of_mem hLP hu₂ hv,
    ← Summable.tsum_sub (summable_torusParaproduct_mode hLP u₁ v k)
      (summable_torusParaproduct_mode hLP u₂ v k)]
  exact tsum_congr fun j ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ torusBlockMulHat_sub_left χ ϱ i _ u₁ u₂ v k

/-- Right additivity/subtraction law for the Bony low-high paraproduct on Besov spaces. -/
theorem torusParaproduct_sub_right {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} {u v₁ v₂ : TorusDistribution d}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv₁ : MemTorusBesovHolder χ ϱ β v₁)
    (hv₂ : MemTorusBesovHolder χ ϱ β v₂) :
    torusParaproduct χ ϱ u (v₁ - v₂) = torusParaproduct χ ϱ u v₁ - torusParaproduct χ ϱ u v₂ := by
  ext k; rw [Submodule.coe_sub, Pi.sub_apply, torusParaproduct_val_of_mem hLP hu (hv₁.sub hv₂),
    torusParaproduct_val_of_mem hLP hu hv₁, torusParaproduct_val_of_mem hLP hu hv₂,
    ← Summable.tsum_sub (summable_torusParaproduct_mode hLP u v₁ k)
      (summable_torusParaproduct_mode hLP u v₂ k)]
  exact tsum_congr fun j ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ torusBlockMulHat_sub_right χ ϱ i _ u v₁ v₂ k

/-- Multiplying any Besov distribution on the right by a real constant $c$ recovers $c \cdot u$. -/
theorem torusProduct_ofRealConst_right {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α : ℝ} {u : TorusDistribution d}
    (hu : MemTorusBesovHolder χ ϱ α u) (c : ℝ) :
    torusProduct χ ϱ u (TorusDistribution.ofRealConst c) = (c : ℂ) • u := by
  have hL : ∀ (i j : ℤ) (k : Fin d → ℤ),
      torusBlockMulHat χ ϱ i j (TorusDistribution.ofRealConst c) u k =
        if i = -1 then (c : ℂ) * (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k else 0 :=
    fun i j k ↦ by
      rw [torusBlockMulHat_def]
      have h0m : (0 : Fin d → ℤ) ∈ torusFreqCube d i :=
        (mem_torusFreqCube_iff i 0).mpr fun _ ↦ by
          have hpos : (0 : ℤ) ≤ 3 * (2 : ℤ) ^ i.toNat := by positivity
          simp only [Pi.zero_apply]; constructor <;> omega
      rw [Finset.sum_eq_single (0 : Fin d → ℤ) (fun k₁ _ hk₁ ↦ by simp [hk₁])
        (fun h ↦ absurd h0m h)]
      simp only [TorusDistribution.ofRealConst_val, ↓reduceIte, torusFreqVec_zero,
        lpSymbol_zero hLP, sub_zero]; split_ifs <;> simp
  have hR : ∀ (i j : ℤ) (k : Fin d → ℤ),
      torusBlockMulHat χ ϱ i j u (TorusDistribution.ofRealConst c) k =
        if j = -1 then (lpSymbol χ ϱ i (torusFreqVec k) : ℂ) * u.val k * (c : ℂ) else 0 :=
    fun i j k ↦ by
      rw [torusBlockMulHat_def]
      by_cases hkm : k ∈ torusFreqCube d i
      · rw [Finset.sum_eq_single k (fun k₁ _ hk₁ ↦ by
          simp [show k - k₁ ≠ 0 from sub_ne_zero.mpr hk₁.symm]) (fun h ↦ absurd hkm h)]
        simp only [sub_self, TorusDistribution.ofRealConst_val, ↓reduceIte, torusFreqVec_zero,
          lpSymbol_zero hLP]; split_ifs <;> simp
      · have h0 : lpSymbol χ ϱ i (torusFreqVec k) = 0 :=
          lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP i hkm
        rw [Finset.sum_eq_zero fun k₁ _ ↦ by
          by_cases hsub : k - k₁ = 0
          · have heq : k₁ = k := (sub_eq_zero.mp hsub).symm
            simp [heq, h0]
          · simp [hsub]]
        simp [h0]
  have hres : torusResonant χ ϱ u (TorusDistribution.ofRealConst c) =
      torusDistOfFourierSeq fun k ↦
        ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) + (lpSymbol χ ϱ 0 (torusFreqVec k) : ℂ)) *
          u.val k * (c : ℂ) := by
    have hts : ∀ k, (∑' j : ℕ, ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u (TorusDistribution.ofRealConst c) k) =
        ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) + (lpSymbol χ ϱ 0 (torusFreqVec k) : ℂ)) *
          u.val k * (c : ℂ) := fun k ↦ by
      simp_rw [hR]
      rw [tsum_eq_single (0 : ℕ) fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by
        simp [show (j : ℤ) - 1 ≠ -1 by omega]]
      simp only [Nat.cast_zero, zero_sub, ↓reduceIte, max_eq_left (by omega : (-2 : ℤ) ≤ -1)]
      rw [show Finset.Icc (-1 : ℤ) 0 = {-1, 0} by decide, Finset.sum_pair (by omega : (-1 : ℤ) ≠ 0)]
      ring
    rw [torusResonant_def]; congr 1; funext k; exact hts k
  have hres_temp : IsTemperateFourierSeq fun k : Fin d → ℤ ↦
      ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) + (lpSymbol χ ϱ 0 (torusFreqVec k) : ℂ)) *
        u.val k * (c : ℂ) := by
    let Q := torusFreqCube d (-1) ∪ torusFreqCube d 0
    let f : (Fin d → ℤ) → ℝ := fun m ↦ ‖((lpSymbol χ ϱ (-1) (torusFreqVec m) : ℂ) +
      (lpSymbol χ ϱ 0 (torusFreqVec m) : ℂ)) * u.val m * (c : ℂ)‖
    refine isTemperateFourierSeq_of_bounded (C := ∑ m ∈ Q, f m)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun k ↦ ?_
    by_cases hkm : k ∈ Q
    · exact Finset.single_le_sum (f := f) (fun _ _ ↦ norm_nonneg _) hkm
    · have h1 : lpSymbol χ ϱ (-1) (torusFreqVec k) = 0 :=
        lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP (-1)
          fun h ↦ hkm (Finset.mem_union_left _ h)
      have h2 : lpSymbol χ ϱ 0 (torusFreqVec k) = 0 :=
        lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP 0
          fun h ↦ hkm (Finset.mem_union_right _ h)
      simp only [h1, h2, Complex.ofReal_zero, add_zero, zero_mul, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  ext k
  rw [torusProduct_def, torusParaproduct_ofRealConst_right hLP, zero_add, Submodule.coe_add,
    Pi.add_apply, torusParaproduct_val_of_mem hLP (memTorusBesovHolder_ofRealConst hLP 0 c) hu,
    hres, torusDistOfFourierSeq_val_of_temperate hres_temp, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  have hts_para : (∑' j : ℕ, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) (TorusDistribution.ofRealConst c) u k) =
      (c : ℂ) * ((∑' j : ℕ, lpSymbol χ ϱ ((j : ℤ) + 1) (torusFreqVec k) : ℝ) : ℂ) * u.val k := by
    have hterm : ∀ j : ℕ, (∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
        torusBlockMulHat χ ϱ i ((j : ℤ) + 1) (TorusDistribution.ofRealConst c) u k) =
        (c : ℂ) * (lpSymbol χ ϱ ((j : ℤ) + 1) (torusFreqVec k) : ℂ) * u.val k := fun j ↦ by
      simp_rw [hL]
      rw [Finset.sum_eq_single (-1 : ℤ) (fun i _ hi ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_Icc.mpr (by omega)) h)]
      simp only [↓reduceIte]
    simp_rw [hterm, mul_assoc, tsum_mul_left, tsum_mul_right, ← Complex.ofReal_tsum]
  rw [hts_para]
  have hsum := hasSum_lpSymbol_shifted hLP (torusFreqVec k)
  have htail : HasSum (fun j : ℕ ↦ lpSymbol χ ϱ ((j : ℤ) + 1) (torusFreqVec k))
      (1 - (lpSymbol χ ϱ (-1) (torusFreqVec k) + lpSymbol χ ϱ 0 (torusFreqVec k))) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr hsum
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
    have hfun : (fun j : ℕ ↦ lpSymbol χ ϱ (((j + 2 : ℕ) : ℤ) - 1) (torusFreqVec k)) =
        fun j : ℕ ↦ lpSymbol χ ϱ ((j : ℤ) + 1) (torusFreqVec k) :=
      funext fun j ↦ by congr 1; omega
    have hval : lpSymbol χ ϱ (((0 : ℕ) : ℤ) - 1) (torusFreqVec k) +
        lpSymbol χ ϱ (((1 : ℕ) : ℤ) - 1) (torusFreqVec k) =
        lpSymbol χ ϱ (-1) (torusFreqVec k) + lpSymbol χ ϱ 0 (torusFreqVec k) := by norm_num
    rw [hfun, hval] at h2; exact h2
  rw [htail.tsum_eq]; push_cast; ring

end PeriodicBonyAlgebra

section LacunaryProfiles

variable {d : ℕ}

/-- First-axis lacunary frequency mode $k_m = (3 \cdot 2^m, 0, \dots, 0) \in \mathbb{Z}^d$ landing
exclusively in dyadic shell $j = m + 1$ with `canonicalLPRho` value $1$. -/
def torusLacunaryMode (d m : ℕ) : Fin d → ℤ :=
  fun i ↦ if i.val = 0 then 3 * (2 : ℤ) ^ m else 0

/-- Coordinate evaluation of `torusLacunaryMode`. -/
@[simp, grind =] theorem torusLacunaryMode_apply (d m : ℕ) (i : Fin d) :
    torusLacunaryMode d m i = if i.val = 0 then 3 * (2 : ℤ) ^ m else 0 := rfl

/-- Euclidean norm of the $m$-th lacunary mode: $\|k_m\| = 3 \cdot 2^m$. -/
theorem norm_torusFreqVec_lacunaryMode {hd : 1 ≤ d} (m : ℕ) :
    ‖torusFreqVec (torusLacunaryMode d m)‖ = 3 * (2 : ℝ) ^ m := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [torusFreqVec_apply]
  · intro i _ hi
    simp [torusFreqVec_apply, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Injectivity of the lacunary mode map $m \mapsto k_m$ in dimension $d \ge 1$. -/
theorem torusLacunaryMode_inj {hd : 1 ≤ d} {m n : ℕ}
    (h : torusLacunaryMode d m = torusLacunaryMode d n) : m = n := by
  have h0 : 3 * (2 : ℤ) ^ m = 3 * (2 : ℤ) ^ n := by
    simpa using congr_fun h ⟨0, by omega⟩
  exact Nat.pow_right_injective (by norm_num)
    (by exact_mod_cast (show (2 : ℤ) ^ m = (2 : ℤ) ^ n by omega) : (2 : ℕ) ^ m = (2 : ℕ) ^ n)

/-- Positive lacunary modes never coincide with negated lacunary modes in dimension $d \ge 1$. -/
theorem torusLacunaryMode_ne_neg {hd : 1 ≤ d} (m n : ℕ) :
    torusLacunaryMode d m ≠ -torusLacunaryMode d n := fun h ↦ by
  have h0 := congr_fun h ⟨0, by omega⟩
  simp only [torusLacunaryMode_apply, Pi.neg_apply, ↓reduceIte] at h0
  have hm : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
  have hn : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  omega

/-- Fourier coefficient sequence of `torusLacunaryDist d β`. -/
noncomputable def torusLacunarySeq (d : ℕ) (β : ℝ) (k : Fin d → ℤ) : ℂ := by
  classical
  exact if h : ∃ m : ℕ, k = torusLacunaryMode d m ∨ k = -torusLacunaryMode d m then
    (((2 : ℝ) ^ (-((Nat.find h + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ) else 0

/-- Evaluation of `torusLacunarySeq d β` at the positive lacunary mode $k_m$. -/
theorem torusLacunarySeq_mode {hd : 1 ≤ d} (β : ℝ) (m : ℕ) :
    torusLacunarySeq d β (torusLacunaryMode d m) =
      (((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ) := by
  classical
  have hex : ∃ n : ℕ, torusLacunaryMode d m = torusLacunaryMode d n ∨
      torusLacunaryMode d m = -torusLacunaryMode d n := ⟨m, Or.inl rfl⟩
  have hfind : Nat.find hex = m := le_antisymm (Nat.find_min' hex (Or.inl rfl)) <|
    (Nat.find_spec hex).elim (fun h1 ↦ (torusLacunaryMode_inj (hd := hd) h1).le)
      (fun h2 ↦ absurd h2 (torusLacunaryMode_ne_neg (hd := hd) m _))
  dsimp only [torusLacunarySeq]; rw [dite_eq_left hex, hfind]

/-- Evaluation of `torusLacunarySeq d β` at the negated lacunary mode $-k_m$. -/
theorem torusLacunarySeq_neg_mode {hd : 1 ≤ d} (β : ℝ) (m : ℕ) :
    torusLacunarySeq d β (-torusLacunaryMode d m) =
      (((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ) := by
  classical
  have hex : ∃ n : ℕ, -torusLacunaryMode d m = torusLacunaryMode d n ∨
      -torusLacunaryMode d m = -torusLacunaryMode d n := ⟨m, Or.inr rfl⟩
  have hfind : Nat.find hex = m := le_antisymm (Nat.find_min' hex (Or.inr rfl)) <|
    (Nat.find_spec hex).elim (fun h1 ↦ absurd h1.symm (torusLacunaryMode_ne_neg (hd := hd) _ m))
      (fun h2 ↦ (torusLacunaryMode_inj (hd := hd) (neg_inj.mp h2)).le)
  dsimp only [torusLacunarySeq]; rw [dite_eq_left hex, hfind]

/-- `torusLacunarySeq d β` vanishes outside the lacunary support
$\{\pm k_m : m \in \mathbb{N}\}$. -/
theorem torusLacunarySeq_of_not {k : Fin d → ℤ} (β : ℝ)
    (hk : ¬ ∃ m : ℕ, k = torusLacunaryMode d m ∨ k = -torusLacunaryMode d m) :
    torusLacunarySeq d β k = 0 := by
  classical dsimp only [torusLacunarySeq]; rw [dite_eq_right hk]

/-- Lacunary Weierstrass distribution
$u_\beta(x) = \sum_{m=0}^\infty 2^{-(m+1)\beta}\bigl(e^{2\pi i (3\cdot 2^m) x_0} +
e^{-2\pi i (3\cdot 2^m) x_0}\bigr) \in \mathcal{C}^\beta(\mathbb{T}^d) \setminus
c^\beta(\mathbb{T}^d)$ for arbitrary $\beta \in \mathbb{R}$ and $d \ge 1$. -/
noncomputable def torusLacunaryDist (d : ℕ) (β : ℝ) : TorusDistribution d :=
  ⟨torusLacunarySeq d β, by
    classical
    rcases eq_or_ne d 0 with rfl | hd0
    · refine isTemperateFourierSeq_of_bounded (C := (2 : ℝ) ^ |β|) (by positivity) fun k ↦ ?_
      dsimp only [torusLacunarySeq]; split_ifs with h
      · have hf : Nat.find h = 0 :=
          Nat.eq_zero_of_le_zero (Nat.find_min' h (Or.inl (Subsingleton.elim _ _)))
        rw [hf, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by simp [neg_le_abs])
      · simp only [norm_zero]; positivity
    · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
      let M := Nat.ceil |β|; refine ⟨M, (2 : ℝ) ^ |β|, by positivity, fun k ↦ ?_⟩
      dsimp only [torusLacunarySeq]; split_ifs with h
      · set m := Nat.find h
        have hkm : ‖torusFreqVec k‖ = 3 * (2 : ℝ) ^ m := by
          rcases Nat.find_spec h with hk | hk <;> rw [hk]
          · exact norm_torusFreqVec_lacunaryMode (hd := hd) m
          · rw [torusFreqVec_neg, norm_neg]; exact norm_torusFreqVec_lacunaryMode (hd := hd) m
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hexp : -((m + 1 : ℕ) : ℝ) * β ≤ |β| + (m : ℝ) * (M : ℝ) := by
          have h1 : -((m + 1 : ℕ) : ℝ) * β ≤ ((m + 1 : ℕ) : ℝ) * |β| :=
            (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)])
          push_cast at h1 ⊢; nlinarith [Nat.le_ceil |β|, Nat.cast_nonneg (α := ℝ) m]
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans ?_
        rw [Real.rpow_add two_pos]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast]
        refine pow_le_pow_left₀ (by positivity) ?_ M
        rw [hkm]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
      · simp only [norm_zero]; positivity⟩

/-- Fourier coefficient evaluation of `torusLacunaryDist d β`. -/
@[simp, grind =] theorem torusLacunaryDist_val (d : ℕ) (β : ℝ) (k : Fin d → ℤ) :
    (torusLacunaryDist d β).val k = torusLacunarySeq d β k := rfl

/-- The canonical dyadic symbol isolates the $m$-th lacunary mode at shell $j = m + 1$. -/
theorem lpSymbol_canonical_lacunaryMode {hd : 1 ≤ d} (j : ℤ) (m : ℕ) :
    lpSymbol (canonicalLPChi d) (canonicalLPRho d) j (torusFreqVec (torusLacunaryMode d m)) =
      if j = (m : ℤ) + 1 then 1 else 0 := by
  have hnm := norm_torusFreqVec_lacunaryMode (hd := hd) m
  rcases lt_trichotomy j (-1) with hjlt | rfl | hjgt
  · simp [lpSymbol_of_lt_neg_one _ _ hjlt, show j ≠ (m : ℤ) + 1 by omega]
  · simp only [lpSymbol_neg_one, show (-1 : ℤ) ≠ (m : ℤ) + 1 by omega, ↓reduceIte]
    exact canonicalLPChi_eq_zero_of_le_norm (by
      rw [hnm]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)])
  · have hj0 : 0 ≤ j := by omega
    rw [lpSymbol_of_nonneg _ _ hj0]
    rcases lt_trichotomy j ((m : ℤ) + 1) with hlt | rfl | hgt
    · simp only [hlt.ne, ↓reduceIte]; apply canonicalLPRho_eq_zero_of_le_norm
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hnm, ← Int.toNat_of_nonneg hj0, zpow_neg,
        zpow_natCast, le_inv_mul_iff₀ (by positivity)]
      have hpow : (2 : ℝ) ^ j.toNat ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j.toNat]
    · simp only [↓reduceIte]
      have hsc : ‖((2 : ℝ) ^ (-((m : ℤ) + 1))) • torusFreqVec (torusLacunaryMode d m)‖ = 3 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hnm,
          show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, pow_succ]
        field_simp
      change canonicalLPChi d ((1 / 2 : ℝ) • _) - canonicalLPChi d _ = 1
      rw [canonicalLPChi_eq_one_of_norm_le (by rw [norm_smul, hsc]; norm_num),
        canonicalLPChi_eq_zero_of_le_norm (by linarith), sub_zero]
    · simp only [hgt.ne', ↓reduceIte]; apply canonicalLPRho_eq_zero_of_norm_le
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hnm, ← Int.toNat_of_nonneg hj0, zpow_neg,
        zpow_natCast, inv_mul_le_iff₀ (by positivity)]
      have hpow : (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ j.toNat :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add] at hpow; norm_num at hpow
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]

/-- Even symmetry of the canonical dyadic Littlewood–Paley symbol: $\phi_j(-\xi) = \phi_j(\xi)$. -/
theorem lpSymbol_canonical_neg_vec (j : ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    lpSymbol (canonicalLPChi d) (canonicalLPRho d) j (-ξ) =
      lpSymbol (canonicalLPChi d) (canonicalLPRho d) j ξ := by
  have hchi : ∀ η : EuclideanSpace ℝ (Fin d), canonicalLPChi d (-η) = canonicalLPChi d η :=
    fun η ↦ by change Real.smoothTransition ((25 / 16 - ‖-η‖ ^ 2) / _) = _; rw [norm_neg]; rfl
  rcases lt_trichotomy j (-1) with hlt | rfl | hgt
  · rw [lpSymbol_of_lt_neg_one _ _ hlt, lpSymbol_of_lt_neg_one _ _ hlt]
  · rw [lpSymbol_neg_one, lpSymbol_neg_one, hchi]
  · rw [lpSymbol_of_nonneg _ _ (by omega), lpSymbol_of_nonneg _ _ (by omega), smul_neg]
    change canonicalLPChi d ((1 / 2 : ℝ) • -_) - canonicalLPChi d (-_) =
      canonicalLPChi d ((1 / 2 : ℝ) • _) - canonicalLPChi d _
    rw [smul_neg, hchi, hchi]

/-- Membership of the $m$-th lacunary mode $k_m$ in `torusFreqCube d (m + 1)`. -/
theorem torusLacunaryMode_mem_cube (m : ℕ) :
    torusLacunaryMode d m ∈ torusFreqCube d ((m : ℤ) + 1) :=
  (mem_torusFreqCube_iff _ _).mpr fun i ↦ by
    dsimp [torusLacunaryMode]; split_ifs
    · have h1 : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
      rw [pow_succ]; constructor <;> linarith
    · have h1 : (0 : ℤ) ≤ 3 * (2 : ℤ) ^ (m + 1) := by positivity
      constructor <;> linarith

/-- Membership of the negated $m$-th lacunary mode $-k_m$ in `torusFreqCube d (m + 1)`. -/
theorem neg_torusLacunaryMode_mem_cube (m : ℕ) :
    -torusLacunaryMode d m ∈ torusFreqCube d ((m : ℤ) + 1) :=
  (mem_torusFreqCube_iff _ _).mpr fun i ↦ by
    have h := (mem_torusFreqCube_iff _ _).mp (torusLacunaryMode_mem_cube (d := d) m) i
    simp only [Pi.neg_apply]; omega

/-- Canonical dyadic block formula for any distribution supported on the lacunary modes
$\{\pm k_n : n \in \mathbb{N}\}$. -/
theorem torusLPBlock_lacunary_aux {hd : 1 ≤ d} (w : TorusDistribution d)
    (hw0 : ∀ k, (¬ ∃ n : ℕ, k = torusLacunaryMode d n ∨ k = -torusLacunaryMode d n) → w.val k = 0)
    (j : ℤ) (x : UnitAddTorus (Fin d)) :
    torusLPBlock (canonicalLPChi d) (canonicalLPRho d) j w x =
      if 1 ≤ j then
        let m := (j - 1).toNat
        w.val (torusLacunaryMode d m) * mFourier (torusLacunaryMode d m) x +
          w.val (-torusLacunaryMode d m) * mFourier (-torusLacunaryMode d m) x
      else 0 := by
  classical rw [torusLPBlock_def]
  have hzero : ∀ k, (1 ≤ j → k ≠ torusLacunaryMode d (j - 1).toNat ∧
      k ≠ -torusLacunaryMode d (j - 1).toNat) →
      (lpSymbol (canonicalLPChi d) (canonicalLPRho d) j (torusFreqVec k) : ℂ) *
        w.val k * mFourier k x = 0 := fun k hk ↦ by
    by_cases hex : ∃ n : ℕ, k = torusLacunaryMode d n ∨ k = -torusLacunaryMode d n
    · rcases hex with ⟨n, rfl | rfl⟩
      · have hne : j ≠ (n : ℤ) + 1 := fun h ↦ (hk (by omega)).1 (by congr 1; omega)
        simp [lpSymbol_canonical_lacunaryMode (hd := hd), hne]
      · have hne : j ≠ (n : ℤ) + 1 := fun h ↦ (hk (by omega)).2 (by congr 2; omega)
        simp [torusFreqVec_neg, lpSymbol_canonical_neg_vec,
          lpSymbol_canonical_lacunaryMode (hd := hd), hne]
    · simp [hw0 k hex]
  by_cases hj : 1 ≤ j
  · simp only [hj, ↓reduceIte]; set m := (j - 1).toNat; have hjm : j = (m : ℤ) + 1 := by omega
    let S : Finset (Fin d → ℤ) := {torusLacunaryMode d m, -torusLacunaryMode d m}
    have hsub : S ⊆ torusFreqCube d j := fun k hk ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> rw [hjm]
      · exact torusLacunaryMode_mem_cube m
      · exact neg_torusLacunaryMode_mem_cube m
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (torusLacunaryMode_ne_neg (hd := hd) m m), torusFreqVec_neg,
        lpSymbol_canonical_neg_vec, lpSymbol_canonical_lacunaryMode (hd := hd)]
      simp only [hjm, ↓reduceIte, Complex.ofReal_one, one_mul]
    · intro k _ hkS; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hkS
      exact hzero k fun _ ↦ hkS
  · simp only [hj, ↓reduceIte]; exact Finset.sum_eq_zero fun k _ ↦ hzero k fun h ↦ absurd h hj

/-- Exact Littlewood–Paley block formula for `torusLacunaryDist d β`. -/
theorem torusLPBlock_torusLacunaryDist {hd : 1 ≤ d} (β : ℝ) (j : ℤ) (x : UnitAddTorus (Fin d)) :
    torusLPBlock (canonicalLPChi d) (canonicalLPRho d) j (torusLacunaryDist d β) x =
      if 1 ≤ j then
        let m := (j - 1).toNat
        (((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ) *
          (mFourier (torusLacunaryMode d m) x + mFourier (-torusLacunaryMode d m) x)
      else 0 := by
  rw [torusLPBlock_lacunary_aux (hd := hd) (torusLacunaryDist d β)
    (fun k hk ↦ torusLacunarySeq_of_not β hk)]
  split_ifs with hj
  · change torusLacunarySeq d β _ * _ + torusLacunarySeq d β _ * _ = _
    rw [torusLacunarySeq_mode (hd := hd), torusLacunarySeq_neg_mode (hd := hd)]; ring
  · rfl

/-- At the origin $0 \in \mathbb{T}^d$, the weighted dyadic block norm of `torusLacunaryDist d β`
at shell $m + 1$ equals $2$ for every $m \in \mathbb{N}$. -/
theorem rpow_mul_norm_torusLPBlock_lacunary_zero {hd : 1 ≤ d} (β : ℝ) (m : ℕ) :
    (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * β) *
      ‖torusLPBlock (canonicalLPChi d) (canonicalLPRho d) ((m + 1 : ℕ) : ℤ)
        (torusLacunaryDist d β) 0‖ = 2 := by
  rw [torusLPBlock_torusLacunaryDist (hd := hd)]
  simp only [show (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by omega, ↓reduceIte,
    show (((m + 1 : ℕ) : ℤ) - 1).toNat = m by omega, mFourier, ContinuousMap.coe_mk,
    Pi.zero_apply, fourier_eval_zero, Finset.prod_const_one]
  rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← mul_assoc, ← Real.rpow_add two_pos,
    show ((m + 1 : ℕ) : ℝ) * β + -((m + 1 : ℕ) : ℝ) * β = 0 by ring, Real.rpow_zero, one_mul]

/-- For every $d \ge 1$ and $\beta \in \mathbb{R}$, `torusLacunaryDist d β` belongs to
$\mathcal{C}^\beta(\mathbb{T}^d)$. -/
theorem memTorusBesovHolder_torusLacunaryDist (hd : 1 ≤ d) (β : ℝ) :
    MemTorusBesovHolder (canonicalLPChi d) (canonicalLPRho d) β (torusLacunaryDist d β) := by
  refine ⟨2, by norm_num, fun j _ x ↦ ?_⟩
  rw [torusLPBlock_torusLacunaryDist (hd := hd)]
  split_ifs with hj
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htr : ‖mFourier (torusLacunaryMode d (j - 1).toNat) x +
        mFourier (-torusLacunaryMode d (j - 1).toNat) x‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_mFourier_apply', norm_mFourier_apply']; norm_num)
    have hjm : (((j - 1).toNat + 1 : ℕ) : ℝ) = (j : ℝ) := by
      exact_mod_cast (show (((j - 1).toNat + 1 : ℕ) : ℤ) = j by omega)
    rw [hjm]; exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq (mul_comm _ _)
  · rw [norm_zero]; positivity

/-- For every $d \ge 1$ and $\beta \in \mathbb{R}$, `torusLacunaryDist d β` does NOT belong to the
little Besov–Hölder space $c^\beta(\mathbb{T}^d)$. -/
theorem not_memLittleTorusBesovHolder_torusLacunaryDist (hd : 1 ≤ d) (β : ℝ) :
    ¬ MemLittleTorusBesovHolder (canonicalLPChi d) (canonicalLPRho d) β
      (torusLacunaryDist d β) := by
  rintro ⟨_, hlim⟩; obtain ⟨J, hJ⟩ := hlim 1 zero_lt_one
  have h1 := hJ (J + 1) (Nat.le_succ J) 0
  rw [rpow_mul_norm_torusLPBlock_lacunary_zero (hd := hd) β J] at h1; linarith

end LacunaryProfiles

end ProbabilityTheory
