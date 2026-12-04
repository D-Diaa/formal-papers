module

public import PaperLib.Probability.SingularSPDE.PamBonyBounds

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Pointwise Bony–Young Products and Finite-Frequency Distributions on $\mathbb{T}^2$

This module proves, under standard Lean axioms, the pointwise identification of the Bony–Young
product for
positive-regularity distributions on $\mathbb{T}^2$, linearity of `torusContinuousRep`,
finite-frequency distribution helpers (`torusLPBlockDist`, `torusLPPartialSumDist`), and
uniform Besov bounds on high-frequency Littlewood–Paley tails `u - S_N u`.
-/

@[expose] public section

open scoped MeasureTheory Topology
open MeasureTheory Filter

namespace ProbabilityTheory

section PointwiseProduct

/-- Additivity of `torusFreqVec` on $\mathbb{Z}^2$. -/
theorem torusFreqVec_add_two (k₁ k₂ : Fin 2 → ℤ) :
    torusFreqVec (k₁ + k₂) = torusFreqVec k₁ + torusFreqVec k₂ := by
  ext m; simp [torusFreqVec_apply]

/-- Orthogonality of multivariate Fourier characters on $\mathbb{T}^2$. -/
theorem mFourierCoeff_mFourier_two (m k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ UnitAddTorus.mFourier m x) k =
      if k = m then 1 else 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  let g : Fin 2 → AddCircle (1 : ℝ) → ℂ := fun i t ↦ fourier (-(k i)) t * fourier (m i) t
  rw [show (fun x : UnitAddTorus (Fin 2) ↦
        UnitAddTorus.mFourier (-k) x • UnitAddTorus.mFourier m x) =
      fun x ↦ ∏ i : Fin 2, g i (x i) from funext fun x ↦ by
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, g, smul_eq_mul, Pi.neg_apply,
          ← Finset.prod_mul_distrib],
    MeasureTheory.integral_fintype_prod_eq_prod g]
  have h1 : ∀ i : Fin 2, (∫ t : AddCircle (1 : ℝ), g i t ∂AddCircle.haarAddCircle) =
      if k i = m i then 1 else 0 := fun i ↦ by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    simpa [g, fourierCoeff, smul_eq_mul, Pi.single_apply, eq_comm] using
      congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) (m i)) (k i)
  simp_rw [h1]
  by_cases hkm : k = m
  · subst hkm; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hkm
    simp only [hkm, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Fourier coefficients of a finite trigonometric polynomial on $\mathbb{T}^2$. -/
theorem mFourierCoeff_trigPoly (S : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun x ↦ ∑ m ∈ S, c m * UnitAddTorus.mFourier m x) k =
      if k ∈ S then c k else 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hre : (fun x : UnitAddTorus (Fin 2) ↦
      UnitAddTorus.mFourier (-k) x •
        ∑ m ∈ S, c m * UnitAddTorus.mFourier m x) =
      fun x ↦ ∑ m ∈ S, c m *
        (UnitAddTorus.mFourier (-k) x • UnitAddTorus.mFourier m x) :=
    funext fun x ↦ by
      simp only [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ m ∈ S, Integrable (fun x : UnitAddTorus (Fin 2) ↦
      c m * (UnitAddTorus.mFourier (-k) x • UnitAddTorus.mFourier m x)) volume := fun m _ ↦
    (continuous_const.mul ((UnitAddTorus.mFourier (-k)).continuous.smul
      (UnitAddTorus.mFourier m).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hre, integral_finsetSum S hint]
  have hterm : ∀ m ∈ S, ∫ x : UnitAddTorus (Fin 2),
      c m * (UnitAddTorus.mFourier (-k) x • UnitAddTorus.mFourier m x) =
      if k = m then c m else 0 := fun m _ ↦ by
    rw [integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      mFourierCoeff_mFourier_two]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm.symm]) (fun h ↦ absurd hk h)]
    simp
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have : k ≠ m := fun h ↦ hk (h ▸ hm)
      simp [this]

/-- Absolute summability of the Littlewood–Paley series for `u ∈ C^α` ($\alpha > 0$). -/
theorem summable_torusLPBlock_of_pos {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ}
    (hα : 0 < α) {u : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (x : UnitAddTorus (Fin 2)) :
    Summable (fun n : ℕ ↦ torusLPBlock χ ϱ ((n : ℤ) - 1) u x) := by
  have hr : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  refine Summable.of_norm ?_
  rw [← summable_nat_add_iff 1]
  refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
    (torusBesovNorm χ ϱ α u)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← Real.rpow_natCast,
    ← Real.rpow_mul two_pos.le, mul_comm] using
      hu.norm_torusLPBlock_le (j := (j : ℤ)) (by omega) x

/-- Additivity of `torusContinuousRep` on positive-regularity Besov spaces. -/
theorem torusContinuousRep_add {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ}
    (hα : 0 < α) {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ α v) (x : UnitAddTorus (Fin 2)) :
    torusContinuousRep χ ϱ (u + v) x =
      torusContinuousRep χ ϱ u x + torusContinuousRep χ ϱ v x := by
  rw [pamContRep_apply, pamContRep_apply, pamContRep_apply,
    ← (summable_torusLPBlock_of_pos hα hu x).tsum_add (summable_torusLPBlock_of_pos hα hv x)]
  congr 1; ext n; rw [torusLPBlock_add, Pi.add_apply]

/-- Subtraction linearity of `torusContinuousRep` on positive-regularity Besov spaces. -/
theorem torusContinuousRep_sub {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ}
    (hα : 0 < α) {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ α v) (x : UnitAddTorus (Fin 2)) :
    torusContinuousRep χ ϱ (u - v) x =
      torusContinuousRep χ ϱ u x - torusContinuousRep χ ϱ v x := by
  rw [pamContRep_apply, pamContRep_apply, pamContRep_apply,
    ← (summable_torusLPBlock_of_pos hα hu x).tsum_sub (summable_torusLPBlock_of_pos hα hv x)]
  congr 1; ext n; rw [torusLPBlock_sub, Pi.sub_apply]

/-- **Pointwise identification of the Bony–Young product**: for $\alpha > 0$, $\beta > 0$,
$u \in \mathcal{C}^\alpha$, $v \in \mathcal{C}^\beta$, `torusProduct χ ϱ u v` equals the
distribution of `x ↦ torusContinuousRep χ ϱ u x * torusContinuousRep χ ϱ v x`. -/
theorem torusProduct_eq_ofFun_rep {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusProduct χ ϱ u v =
      TorusDistribution.ofFun
        (fun x ↦ torusContinuousRep χ ϱ u x * torusContinuousRep χ ϱ v x) := by
  ext k
  rw [TorusDistribution.ofFun_val, torusProduct_def, Submodule.coe_add, Submodule.coe_add,
    Pi.add_apply, Pi.add_apply]
  let B : ℕ → ℕ → ℂ := fun m n ↦
    torusBlockMulHat χ ϱ ((m : ℤ) - 1) ((n : ℤ) - 1) u v k
  have hsq_eq : ∀ N : ℕ, 2 ≤ N →
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, B m n) =
      (∑ j ∈ Finset.range (N - 2),
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
          torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k) +
      (∑ j ∈ Finset.range (N - 2),
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
          torusBlockMulHat χ ϱ i ((j : ℤ) + 1) v u k) +
      (∑ j ∈ Finset.range N,
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k) -
      torusBlockMulHat χ ϱ ((N : ℤ) - 1) ((N : ℤ) - 2) u v k := fun N hN ↦ by
    let Q := Finset.range N ×ˢ Finset.range N
    let S₁ := Q.filter (fun p : ℕ × ℕ ↦ p.1 + 2 ≤ p.2)
    let S₂ := Q.filter (fun p : ℕ × ℕ ↦ p.2 + 2 ≤ p.1)
    let S₃ := Q.filter (fun p : ℕ × ℕ ↦ p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1)
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega
    have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun p hp12 hp3 ↦ by
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter] at hp12 hp3
      rcases hp12 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
    have hunion : S₁ ∪ S₂ ∪ S₃ = Q := by
      ext p; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      · intro hp; by_cases h1 : p.1 + 2 ≤ p.2
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · by_cases h2 : p.2 + 2 ≤ p.1
          · exact Or.inl (Or.inr ⟨hp, h2⟩)
          · exact Or.inr ⟨hp, by omega, by omega⟩
    have hsumQ : (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, B m n) =
        (∑ p ∈ S₁, B p.1 p.2) + (∑ p ∈ S₂, B p.1 p.2) +
          (∑ p ∈ S₃, B p.1 p.2) := by
      rw [← Finset.sum_product']
      change ∑ p ∈ Q, B p.1 p.2 = _
      rw [← hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    have hS₁ : ∑ p ∈ S₁, B p.1 p.2 = ∑ j ∈ Finset.range (N - 2),
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
          torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2 - 2, (p.1 : ℤ) - 1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S₁, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [S₁, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        have h1 : p₁.2 - 2 = p₂.2 - 2 := congr_arg Sigma.fst h
        have h2 : (p₁.1 : ℤ) - 1 = (p₂.1 : ℤ) - 1 := eq_of_heq (Sigma.mk.inj h).2
        exact Prod.ext (by omega) (by omega)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
        refine ⟨((q.2 + 1).toNat, q.1 + 2), ?_, ?_⟩
        · simp only [S₁, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))
      · intro p hp
        simp only [S₁, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        dsimp only [B]; congr 1; omega
    have hS₂ : ∑ p ∈ S₂, B p.1 p.2 = ∑ j ∈ Finset.range (N - 2),
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
          torusBlockMulHat χ ϱ i ((j : ℤ) + 1) v u k := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 - 2, (p.2 : ℤ) - 1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S₂, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [S₂, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        have h1 : p₁.1 - 2 = p₂.1 - 2 := congr_arg Sigma.fst h
        have h2 : (p₁.2 : ℤ) - 1 = (p₂.2 : ℤ) - 1 := eq_of_heq (Sigma.mk.inj h).2
        exact Prod.ext (by omega) (by omega)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
        refine ⟨(q.1 + 2, (q.2 + 1).toNat), ?_, ?_⟩
        · simp only [S₂, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))
      · intro p hp
        simp only [S₂, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        dsimp only [B]; rw [pamBlockMulHat_comm hLP]; congr 1; omega
    have hS₃ : ∑ p ∈ S₃, B p.1 p.2 +
        torusBlockMulHat χ ϱ ((N : ℤ) - 1) ((N : ℤ) - 2) u v k =
        ∑ j ∈ Finset.range N,
          ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k := by
      let extra : ℕ × ℕ := (N, N - 1)
      have hnotmem : extra ∉ S₃ := by
        simp only [extra, S₃, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      have hBextra : B extra.1 extra.2 =
          torusBlockMulHat χ ϱ ((N : ℤ) - 1) ((N : ℤ) - 2) u v k := by
        dsimp only [B, extra]; congr 1; omega
      rw [← hBextra, add_comm,
        ← Finset.sum_insert (f := fun p : ℕ × ℕ ↦ B p.1 p.2) hnotmem, Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, (p.1 : ℤ) - 1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_insert, extra, S₃, Q, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
        rcases hp with rfl | ⟨⟨h1, h2⟩, h3, h4⟩ <;> omega
      · intro p₁ _ p₂ _ h
        have h1 : p₁.2 = p₂.2 := congr_arg Sigma.fst h
        have h2 : (p₁.1 : ℤ) - 1 = (p₂.1 : ℤ) - 1 := eq_of_heq (Sigma.mk.inj h).2
        exact Prod.ext (by omega) h1
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
        refine ⟨((q.2 + 1).toNat, q.1), ?_, ?_⟩
        · simp only [Finset.mem_insert, extra, S₃, Q, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range]
          by_cases htop : q.2 = (N : ℤ) - 1
          · left; exact Prod.ext (by omega) (by omega)
          · right; refine ⟨⟨by omega, hq.1⟩, by omega, by omega⟩
        · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
      · intro p _
        dsimp only [B]
    rw [hsumQ, hS₁, hS₂, ← hS₃]; ring
  have hlhs_eq : ∀ N : ℕ, (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, B m n) =
      UnitAddTorus.mFourierCoeff
        (fun x ↦ torusLPPartialSum χ ϱ N u x * torusLPPartialSum χ ϱ N v x) k := fun N ↦ by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hre : (fun x : UnitAddTorus (Fin 2) ↦
        UnitAddTorus.mFourier (-k) x •
          (torusLPPartialSum χ ϱ N u x * torusLPPartialSum χ ϱ N v x)) =
        fun x ↦ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          UnitAddTorus.mFourier (-k) x •
            (torusLPBlock χ ϱ ((m : ℤ) - 1) u x * torusLPBlock χ ϱ ((n : ℤ) - 1) v x) :=
      funext fun x ↦ by
        rw [torusLPPartialSum_apply, torusLPPartialSum_apply, smul_eq_mul, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by simp only [smul_eq_mul]
    have hint : ∀ m n : ℕ, Integrable (fun x : UnitAddTorus (Fin 2) ↦
        UnitAddTorus.mFourier (-k) x •
          (torusLPBlock χ ϱ ((m : ℤ) - 1) u x *
            torusLPBlock χ ϱ ((n : ℤ) - 1) v x)) volume :=
      fun m n ↦ ((UnitAddTorus.mFourier (-k)).continuous.smul
        ((continuous_torusLPBlock χ ϱ _ u).mul (continuous_torusLPBlock χ ϱ _ v))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hre, integral_finsetSum (Finset.range N) fun m _ ↦
      integrable_finsetSum (Finset.range N) fun n _ ↦ hint m n]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum (Finset.range N) fun n _ ↦ hint m n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← torusBlockMulHat_eq_mFourierCoeff hLP]
  have hrα : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hrβ : (2 : ℝ) ^ (-β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ)
  have h1α : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hrα
  have h1β : 0 < 1 - (2 : ℝ) ^ (-β) := sub_pos.mpr hrβ
  have hu0 := torusBesovNorm_nonneg χ ϱ α u
  have hv0 := torusBesovNorm_nonneg χ ϱ β v
  have hlhs_tend :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, B m n)
        atTop (𝓝 (UnitAddTorus.mFourierCoeff
          (fun x ↦ torusContinuousRep χ ϱ u x * torusContinuousRep χ ϱ v x) k)) := by
    simp_rw [hlhs_eq]
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let Cu : ℝ := ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * torusBesovNorm χ ϱ α u + 1
    let Cv : ℝ := ((2 : ℝ) ^ β + (1 - (2 : ℝ) ^ (-β))⁻¹) * torusBesovNorm χ ϱ β v + 1
    have hCu : 0 < Cu := by dsimp only [Cu]; positivity
    have hCv : 0 < Cv := by dsimp only [Cv]; positivity
    have hru : ∀ x, ‖torusContinuousRep χ ϱ u x‖ ≤ Cu := fun x ↦
      (norm_torusContinuousRep_le hα hu x).trans (by dsimp only [Cu]; linarith)
    have hrv : ∀ x, ‖torusContinuousRep χ ϱ v x‖ ≤ Cv := fun x ↦
      (norm_torusContinuousRep_le hβ hv x).trans (by dsimp only [Cv]; linarith)
    have hru_tend : Tendsto (fun N : ℕ ↦
        (1 - (2 : ℝ) ^ (-α))⁻¹ * torusBesovNorm χ ϱ α u * ((2 : ℝ) ^ (-α)) ^ (N - 1))
        atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrα).comp
        (tendsto_sub_atTop_nat 1)).const_mul
        ((1 - (2 : ℝ) ^ (-α))⁻¹ * torusBesovNorm χ ϱ α u)
      rwa [mul_zero] at h
    have hrv_tend : Tendsto (fun N : ℕ ↦
        (1 - (2 : ℝ) ^ (-β))⁻¹ * torusBesovNorm χ ϱ β v * ((2 : ℝ) ^ (-β)) ^ (N - 1))
        atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrβ).comp
        (tendsto_sub_atTop_nat 1)).const_mul
        ((1 - (2 : ℝ) ^ (-β))⁻¹ * torusBesovNorm χ ϱ β v)
      rwa [mul_zero] at h
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hru_tend)
      (ε / (4 * (Cv + 1))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hrv_tend)
      (min 1 (ε / (4 * Cu))) (by positivity)
    refine ⟨max (max N₁ N₂) 2, fun N hN ↦ ?_⟩
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hNge : 1 ≤ N := by omega
    have hdu : ∀ x, ‖torusLPPartialSum χ ϱ N u x - torusContinuousRep χ ϱ u x‖ <
        ε / (4 * (Cv + 1)) := fun x ↦ by
      have hb := norm_torusLPPartialSum_sub_rep_le hα hu hNge x
      have hd := hN₁ N hN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact (hb.trans_eq (by ring)).trans_lt hd
    have hdv : ∀ x, ‖torusLPPartialSum χ ϱ N v x - torusContinuousRep χ ϱ v x‖ <
        min 1 (ε / (4 * Cu)) := fun x ↦ by
      have hb := norm_torusLPPartialSum_sub_rep_le hβ hv hNge x
      have hd := hN₂ N hN2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact (hb.trans_eq (by ring)).trans_lt hd
    rw [dist_eq_norm, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hint1 : Integrable (fun x : UnitAddTorus (Fin 2) ↦
        UnitAddTorus.mFourier (-k) x •
          (torusLPPartialSum χ ϱ N u x * torusLPPartialSum χ ϱ N v x)) volume :=
      ((UnitAddTorus.mFourier (-k)).continuous.smul
        ((continuous_torusLPPartialSum χ ϱ N u).mul (continuous_torusLPPartialSum χ ϱ N v))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin 2) ↦
        UnitAddTorus.mFourier (-k) x •
          (torusContinuousRep χ ϱ u x * torusContinuousRep χ ϱ v x)) volume :=
      ((UnitAddTorus.mFourier (-k)).continuous.smul
        ((hu.hasTorusContinuousRep hLP hα).1.mul (hv.hasTorusContinuousRep hLP hβ).1)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hint1 hint2]
    have hpt : ∀ x : UnitAddTorus (Fin 2),
        ‖UnitAddTorus.mFourier (-k) x •
            (torusLPPartialSum χ ϱ N u x * torusLPPartialSum χ ϱ N v x) -
          UnitAddTorus.mFourier (-k) x •
            (torusContinuousRep χ ϱ u x * torusContinuousRep χ ϱ v x)‖ ≤
          ε / 4 + ε / 4 := fun x ↦ by
      rw [← smul_sub, smul_eq_mul, norm_mul, norm_mFourier_two, one_mul]
      have hsplit : torusLPPartialSum χ ϱ N u x * torusLPPartialSum χ ϱ N v x -
          torusContinuousRep χ ϱ u x * torusContinuousRep χ ϱ v x =
          (torusLPPartialSum χ ϱ N u x - torusContinuousRep χ ϱ u x) *
            torusLPPartialSum χ ϱ N v x +
          torusContinuousRep χ ϱ u x *
            (torusLPPartialSum χ ϱ N v x - torusContinuousRep χ ϱ v x) := by ring
      rw [hsplit]
      have hvN : ‖torusLPPartialSum χ ϱ N v x‖ ≤ Cv + 1 := by
        have h2 := norm_add_le (torusLPPartialSum χ ϱ N v x - torusContinuousRep χ ϱ v x)
          (torusContinuousRep χ ϱ v x)
        rw [sub_add_cancel] at h2
        linarith [(hdv x).le.trans (min_le_left _ _), hrv x]
      have ht1 : ‖(torusLPPartialSum χ ϱ N u x - torusContinuousRep χ ϱ u x) *
          torusLPPartialSum χ ϱ N v x‖ ≤ ε / 4 := by
        rw [norm_mul]
        calc ‖torusLPPartialSum χ ϱ N u x - torusContinuousRep χ ϱ u x‖ *
              ‖torusLPPartialSum χ ϱ N v x‖
            ≤ (ε / (4 * (Cv + 1))) * (Cv + 1) :=
              mul_le_mul (hdu x).le hvN (norm_nonneg _) (by positivity)
          _ = ε / 4 := by field_simp [show Cv + 1 ≠ 0 by linarith]
      have ht2 : ‖torusContinuousRep χ ϱ u x *
          (torusLPPartialSum χ ϱ N v x - torusContinuousRep χ ϱ v x)‖ ≤ ε / 4 := by
        rw [norm_mul]
        calc ‖torusContinuousRep χ ϱ u x‖ *
              ‖torusLPPartialSum χ ϱ N v x - torusContinuousRep χ ϱ v x‖
            ≤ Cu * (ε / (4 * Cu)) :=
              mul_le_mul (hru x) ((hdv x).le.trans (min_le_right _ _)) (norm_nonneg _) hCu.le
          _ = ε / 4 := by field_simp [hCu.ne']
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hbd_int : ‖∫ x : UnitAddTorus (Fin 2),
        (UnitAddTorus.mFourier (-k) x •
            (torusLPPartialSum χ ϱ N u x * torusLPPartialSum χ ϱ N v x) -
          UnitAddTorus.mFourier (-k) x •
            (torusContinuousRep χ ϱ u x * torusContinuousRep χ ϱ v x))‖ ≤
        ε / 4 + ε / 4 := by
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hpt)).trans_eq ?_
      rw [MeasureTheory.integral_const]; simp
    linarith
  have hp1 : HasSum (fun j : ℕ ↦ ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k) ((torusParaproduct χ ϱ u v).val k) := by
    rw [torusParaproduct_val_of_mem hLP hu hv]
    have hs := summable_torusParaShell_val hLP u v k
    simp_rw [torusParaShell_val hLP] at hs
    exact hs.hasSum
  have hp2 : HasSum (fun j : ℕ ↦ ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) v u k) ((torusParaproduct χ ϱ v u).val k) := by
    rw [torusParaproduct_val_of_mem hLP hv hu]
    have hs := summable_torusParaShell_val hLP v u k
    simp_rw [torusParaShell_val hLP] at hs
    exact hs.hasSum
  have hres := hasTorusResonantProduct_of_add_pos hLP (by linarith : 0 < α + β) hu hv k
  have hextra : Tendsto (fun N : ℕ ↦
      torusBlockMulHat χ ϱ ((N : ℤ) - 1) ((N : ℤ) - 2) u v k) atTop (𝓝 0) := by
    have hr : (2 : ℝ) ^ (-(α + β)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (by linarith))
    have ht0 : Tendsto (fun N : ℕ ↦
        torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (α + 2 * β) *
          ((2 : ℝ) ^ (-(α + β))) ^ N) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul
        (torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (α + 2 * β))
      rwa [mul_zero] at h
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hb := norm_torusBlockMulHat_le hLP hu hv (i := (N : ℤ) - 1) (j := (N : ℤ) - 2)
      (by omega) (by omega) k
    have he :
        (2 : ℝ) ^ (-(((N : ℤ) - 1 : ℤ) : ℝ) * α + -(((N : ℤ) - 2 : ℤ) : ℝ) * β) =
        (2 : ℝ) ^ (α + 2 * β) * ((2 : ℝ) ^ (-(α + β))) ^ N := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(α + β))), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    rw [he] at hb
    exact hb.trans_eq (by ring)
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range (N - 2),
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
          torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k) +
      (∑ j ∈ Finset.range (N - 2),
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
          torusBlockMulHat χ ϱ i ((j : ℤ) + 1) v u k) +
      (∑ j ∈ Finset.range N,
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k) -
      torusBlockMulHat χ ϱ ((N : ℤ) - 1) ((N : ℤ) - 2) u v k)
      atTop (𝓝 ((torusParaproduct χ ϱ u v).val k + (torusParaproduct χ ϱ v u).val k +
        (torusResonant χ ϱ u v).val k - 0)) :=
    (((hp1.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 2)).add
      (hp2.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 2))).add
      hres.tendsto_sum_nat).sub hextra
  have hrhs_eq : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, B m n)
      atTop (𝓝 ((torusParaproduct χ ϱ u v).val k + (torusParaproduct χ ϱ v u).val k +
        (torusResonant χ ϱ u v).val k)) := by
    rw [sub_zero] at hrhs_tend
    exact hrhs_tend.congr' (by
      filter_upwards [eventually_ge_atTop 2] with N hN
      exact (hsq_eq N hN).symm)
  exact tendsto_nhds_unique hrhs_eq hlhs_tend

/-- A distribution with finite Fourier support is smooth. -/
theorem isSmoothTorusDist_of_finite_freq (S : Finset (Fin 2 → ℤ)) {u : TorusDistribution 2}
    (hu : ∀ k ∉ S, u.val k = 0) : IsSmoothTorusDist u := by
  let R : ℝ := ∑ k ∈ S, ‖torusFreqVec k‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun m _ ↦ norm_nonneg (torusFreqVec m)
  refine isSmoothTorusDist_of_bounded_freq R hR0 fun k hk ↦ hu k fun hmem ↦ ?_
  have hle : ‖torusFreqVec k‖ ≤ R :=
    Finset.single_le_sum (fun m _ ↦ norm_nonneg (torusFreqVec m)) hmem
  linarith

/-- Explicit finite-sum formula for `torusContinuousRep` of a finite-frequency distribution. -/
theorem torusContinuousRep_of_finite_freq {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (S : Finset (Fin 2 → ℤ)) {u : TorusDistribution 2}
    (hu : ∀ k ∉ S, u.val k = 0) (x : UnitAddTorus (Fin 2)) :
    torusContinuousRep χ ϱ u x = ∑ k ∈ S, u.val k * UnitAddTorus.mFourier k x := by
  let R : ℝ := ∑ k ∈ S, ‖torusFreqVec k‖ + 1
  have hR_pos : 0 < R := by
    dsimp only [R]; linarith [Finset.sum_nonneg (s := S) fun m _ ↦ norm_nonneg (torusFreqVec m)]
  let N₀ : ℕ := Nat.ceil (2 * R) + 2
  have hR_lt : ∀ m : ℕ, N₀ ≤ m → R < (3 / 4 : ℝ) * (2 : ℝ) ^ m := fun m hm ↦ by
    have hpow : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
      have : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil _
    have hm' : (Nat.ceil (2 * R) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hblk_eq : ∀ j : ℤ, torusLPBlock χ ϱ j u x =
      ∑ k ∈ S, (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k *
        UnitAddTorus.mFourier k x := fun j ↦ by
    rw [torusLPBlock_def]
    refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_union_left (s₂ := S)) ?_
      (fun _ _ ↦ rfl)).trans ?_
    · intro k hk
      rw [Finset.mem_sdiff] at hk
      simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hk.2]
    · symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_union_right (s₁ := torusFreqCube 2 j))
        ?_ (fun _ _ ↦ rfl)
      intro k hk
      rw [Finset.mem_sdiff] at hk
      simp [hu k hk.2]
  have hzero_sym : ∀ k ∈ S, ∀ m : ℕ, N₀ + 1 ≤ m →
      lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) = 0 := fun k hk m hm ↦ by
    by_contra hne
    have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega : 0 ≤ (m : ℤ) - 1) hne).1
    have hkm : ‖torusFreqVec k‖ < R := by
      dsimp only [R]
      linarith [Finset.single_le_sum (fun m _ ↦ norm_nonneg (torusFreqVec m)) hk]
    have hpow : (2 : ℝ) ^ ((m : ℤ) - 1) = (2 : ℝ) ^ (m - 1) := by
      rw [← zpow_natCast]; congr 1; omega
    rw [hpow] at hlo
    linarith [hR_lt (m - 1) (by omega)]
  have hzero_blk : ∀ m : ℕ, m ∉ Finset.range (N₀ + 1) →
      torusLPBlock χ ϱ ((m : ℤ) - 1) u x = 0 := fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    rw [hblk_eq]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [hzero_sym k hk m hm]
  rw [pamContRep_apply, (hasSum_sum_of_ne_finset_zero hzero_blk).tsum_eq]
  simp_rw [hblk_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsum1 : ∑ m ∈ Finset.range (N₀ + 1),
      (lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]
    have hts :
        ∑ m ∈ Finset.range (N₀ + 1), lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) = 1 :=
      (hasSum_sum_of_ne_finset_zero fun m hm ↦
        hzero_sym k hk m (not_lt.mp (Finset.mem_range.not.mp hm))).unique
        (hasSum_lpSymbol_shifted hLP (torusFreqVec k))
    rw [hts, Complex.ofReal_one]
  calc ∑ m ∈ Finset.range (N₀ + 1),
        (lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) : ℂ) * u.val k *
          UnitAddTorus.mFourier k x
      = (∑ m ∈ Finset.range (N₀ + 1),
            (lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) : ℂ)) *
          (u.val k * UnitAddTorus.mFourier k x) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = u.val k * UnitAddTorus.mFourier k x := by rw [hsum1, one_mul]

/-- Explicit Fourier-convolution formula and pointwise representative for the product of two
finite-frequency distributions. -/
theorem torusProduct_val_of_finite_freq {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (S₁ S₂ : Finset (Fin 2 → ℤ))
    {u v : TorusDistribution 2}
    (hu : ∀ k ∉ S₁, u.val k = 0) (hv : ∀ k ∉ S₂, v.val k = 0) (k : Fin 2 → ℤ) :
    (torusProduct χ ϱ u v).val k = ∑ k₁ ∈ S₁, u.val k₁ * v.val (k - k₁) := by
  have hu1 := (isSmoothTorusDist_of_finite_freq S₁ hu).memTorusBesovHolder hLP 1
  have hv1 := (isSmoothTorusDist_of_finite_freq S₂ hv).memTorusBesovHolder hLP 1
  rw [torusProduct_eq_ofFun_rep hLP one_pos one_pos hu1 hv1, TorusDistribution.ofFun_val]
  let S : Finset (Fin 2 → ℤ) := S₁.biUnion fun k₁ ↦ S₂.image fun k₂ ↦ k₁ + k₂
  let c : (Fin 2 → ℤ) → ℂ := fun m ↦ ∑ k₁ ∈ S₁, u.val k₁ * v.val (m - k₁)
  have hpoly : (fun x : UnitAddTorus (Fin 2) ↦
      torusContinuousRep χ ϱ u x * torusContinuousRep χ ϱ v x) =
      fun x ↦ ∑ m ∈ S, c m * UnitAddTorus.mFourier m x := funext fun x ↦ by
    rw [torusContinuousRep_of_finite_freq hLP S₁ hu x,
      torusContinuousRep_of_finite_freq hLP S₂ hv x, Finset.sum_mul]
    simp_rw [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun m _ _ ↦ m - k₁) ?_ ?_ ?_ ?_
    · intro m _ hne
      by_contra hnot
      exact hne (by simp [hv (m - k₁) hnot])
    · intro a₁ _ _ a₂ _ _ h; exact sub_left_inj.mp h
    · intro k₂ hk₂ hne
      refine ⟨k₁ + k₂,
        Finset.mem_biUnion.mpr ⟨k₁, hk₁, Finset.mem_image.mpr ⟨k₂, hk₂, rfl⟩⟩,
        ?_, add_sub_cancel_left k₁ k₂⟩
      rw [add_sub_cancel_left, mFourier_add_mode]
      intro hz; apply hne
      linear_combination hz
    · intro m _ _
      have hm : UnitAddTorus.mFourier m x =
          UnitAddTorus.mFourier k₁ x * UnitAddTorus.mFourier (m - k₁) x := by
        rw [← mFourier_add_mode, add_sub_cancel]
      rw [hm]; ring
  rw [hpoly, mFourierCoeff_trigPoly]
  split_ifs with hk
  · rfl
  · symm
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    have hnot : k - k₁ ∉ S₂ := fun hmem ↦ hk <| Finset.mem_biUnion.mpr
      ⟨k₁, hk₁, Finset.mem_image.mpr ⟨k - k₁, hmem, add_sub_cancel k₁ k⟩⟩
    simp [hv (k - k₁) hnot]

/-- Pointwise identity `rep (u · v) = (rep u) * (rep v)` for finite-frequency distributions. -/
theorem torusContinuousRep_torusProduct_of_finite_freq {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (S₁ S₂ : Finset (Fin 2 → ℤ))
    {u v : TorusDistribution 2}
    (hu : ∀ k ∉ S₁, u.val k = 0) (hv : ∀ k ∉ S₂, v.val k = 0)
    (x : UnitAddTorus (Fin 2)) :
    torusContinuousRep χ ϱ (torusProduct χ ϱ u v) x =
      torusContinuousRep χ ϱ u x * torusContinuousRep χ ϱ v x := by
  let S : Finset (Fin 2 → ℤ) := S₁.biUnion fun k₁ ↦ S₂.image fun k₂ ↦ k₁ + k₂
  have hsupp : ∀ k ∉ S, (torusProduct χ ϱ u v).val k = 0 := fun k hk ↦ by
    rw [torusProduct_val_of_finite_freq hLP S₁ S₂ hu hv]
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    have hnot : k - k₁ ∉ S₂ := fun hmem ↦ hk <| Finset.mem_biUnion.mpr
      ⟨k₁, hk₁, Finset.mem_image.mpr ⟨k - k₁, hmem, add_sub_cancel k₁ k⟩⟩
    simp [hv (k - k₁) hnot]
  rw [torusContinuousRep_of_finite_freq hLP S hsupp x,
    torusContinuousRep_of_finite_freq hLP S₁ hu x,
    torusContinuousRep_of_finite_freq hLP S₂ hv x, Finset.sum_mul]
  simp_rw [torusProduct_val_of_finite_freq hLP S₁ S₂ hu hv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun m _ _ ↦ m - k₁) ?_ ?_ ?_ ?_
  · intro m _ hne
    by_contra hnot
    exact hne (by simp [hv (m - k₁) hnot])
  · intro a₁ _ _ a₂ _ _ h; exact sub_left_inj.mp h
  · intro k₂ hk₂ hne
    refine ⟨k₁ + k₂,
      Finset.mem_biUnion.mpr ⟨k₁, hk₁, Finset.mem_image.mpr ⟨k₂, hk₂, rfl⟩⟩,
      ?_, add_sub_cancel_left k₁ k₂⟩
    rw [add_sub_cancel_left, mFourier_add_mode]
    intro hz; apply hne
    linear_combination hz
  · intro m _ _
    have hm : UnitAddTorus.mFourier m x =
        UnitAddTorus.mFourier k₁ x * UnitAddTorus.mFourier (m - k₁) x := by
      rw [← mFourier_add_mode, add_sub_cancel]
    rw [hm]; ring

/-- The continuous representative of `torusBlockMulDist χ ϱ i j u v` is the pointwise product
`(Δ_i u) * (Δ_j v)`. -/
theorem torusContRep_torusBlockMulDist {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (i j : ℤ) (u v : TorusDistribution 2)
    (x : UnitAddTorus (Fin 2)) :
    torusContinuousRep χ ϱ (torusBlockMulDist χ ϱ i j u v) x =
      torusLPBlock χ ϱ i u x * torusLPBlock χ ϱ j v x := by
  let S : Finset (Fin 2 → ℤ) :=
    (torusFreqCube 2 i).biUnion fun k₁ ↦ (torusFreqCube 2 j).image fun k₂ ↦ k₁ + k₂
  have hsupp : ∀ k ∉ S, (torusBlockMulDist χ ϱ i j u v).val k = 0 := fun k hk ↦ by
    rw [torusBlockMulDist_val hLP, torusBlockMulHat_def]
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    have hnot : k - k₁ ∉ torusFreqCube 2 j := fun hmem ↦ hk <| Finset.mem_biUnion.mpr
      ⟨k₁, hk₁, Finset.mem_image.mpr ⟨k - k₁, hmem, add_sub_cancel k₁ k⟩⟩
    simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hnot]
  rw [torusContinuousRep_of_finite_freq hLP S hsupp x]
  simp_rw [torusBlockMulDist_val hLP, torusBlockMulHat_def, Finset.sum_mul]
  rw [Finset.sum_comm, torusLPBlock_def, torusLPBlock_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k - k₁) ?_ ?_ ?_ ?_
  · intro k _ hne
    by_contra hnot
    exact hne (by simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hnot])
  · intro a₁ _ _ a₂ _ _ h; exact sub_left_inj.mp h
  · intro k₂ hk₂ hne
    refine ⟨k₁ + k₂,
      Finset.mem_biUnion.mpr ⟨k₁, hk₁, Finset.mem_image.mpr ⟨k₂, hk₂, rfl⟩⟩,
      ?_, add_sub_cancel_left k₁ k₂⟩
    rw [add_sub_cancel_left]
    intro hz; apply hne
    rw [mFourier_add_mode] at hz
    have hz' : ((lpSymbol χ ϱ i (torusFreqVec k₁) : ℂ) * u.val k₁ *
        UnitAddTorus.mFourier k₁ x) *
        ((lpSymbol χ ϱ j (torusFreqVec k₂) : ℂ) * v.val k₂ *
          UnitAddTorus.mFourier k₂ x) = 0 := by linear_combination hz
    exact hz'
  · intro k _ _
    have hk : UnitAddTorus.mFourier k x =
        UnitAddTorus.mFourier k₁ x * UnitAddTorus.mFourier (k - k₁) x := by
      rw [← mFourier_add_mode, add_sub_cancel]
    rw [hk]; ring

/-- The Littlewood–Paley block `Δ_j u` viewed as a smooth periodic distribution. -/
noncomputable def torusLPBlockDist (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℤ)
    (u : TorusDistribution 2) : TorusDistribution 2 :=
  TorusDistribution.ofFun (torusLPBlock χ ϱ j u)

theorem torusLPBlockDist_val {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (j : ℤ) (u : TorusDistribution 2) (k : Fin 2 → ℤ) :
    (torusLPBlockDist χ ϱ j u).val k = (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k := by
  unfold torusLPBlockDist
  rw [TorusDistribution.ofFun_val, mFourierCoeff_torusLPBlock hLP]

theorem isSmoothTorusDist_torusLPBlockDist {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (j : ℤ) (u : TorusDistribution 2) :
    IsSmoothTorusDist (torusLPBlockDist χ ϱ j u) :=
  isSmoothTorusDist_of_finite_freq (torusFreqCube 2 j) fun k hk ↦ by
    rw [torusLPBlockDist_val hLP,
      lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hk]
    simp

/-- The Littlewood–Paley partial sum `S_N u = ∑_{m < N} Δ_{m-1} u` as a smooth distribution. -/
noncomputable def torusLPPartialSumDist (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℕ)
    (u : TorusDistribution 2) : TorusDistribution 2 :=
  ∑ m ∈ Finset.range N, torusLPBlockDist χ ϱ ((m : ℤ) - 1) u

theorem torusLPPartialSumDist_val {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (N : ℕ) (u : TorusDistribution 2) (k : Fin 2 → ℤ) :
    (torusLPPartialSumDist χ ϱ N u).val k =
      (∑ m ∈ Finset.range N,
        (lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) : ℂ)) * u.val k := by
  unfold torusLPPartialSumDist
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ torusLPBlockDist_val hLP ((m : ℤ) - 1) u k

theorem isSmoothTorusDist_torusLPPartialSumDist {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (N : ℕ) (u : TorusDistribution 2) :
    IsSmoothTorusDist (torusLPPartialSumDist χ ϱ N u) := by
  let S : Finset (Fin 2 → ℤ) :=
    (Finset.range N).biUnion fun m ↦ torusFreqCube 2 ((m : ℤ) - 1)
  refine isSmoothTorusDist_of_finite_freq S fun k hk ↦ ?_
  rw [torusLPPartialSumDist_val hLP]
  have hz :
      ∑ m ∈ Finset.range N, (lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) : ℂ) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hnot : k ∉ torusFreqCube 2 ((m : ℤ) - 1) := fun hmem ↦ hk <|
        Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩
      simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hnot]
  rw [hz, zero_mul]

theorem torusContinuousRep_torusLPPartialSumDist {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (N : ℕ) (u : TorusDistribution 2)
    (x : UnitAddTorus (Fin 2)) :
    torusContinuousRep χ ϱ (torusLPPartialSumDist χ ϱ N u) x =
      torusLPPartialSum χ ϱ N u x := by
  let S : Finset (Fin 2 → ℤ) :=
    (Finset.range N).biUnion fun m ↦ torusFreqCube 2 ((m : ℤ) - 1)
  have hsupp : ∀ k ∉ S, (torusLPPartialSumDist χ ϱ N u).val k = 0 := fun k hk ↦ by
    rw [torusLPPartialSumDist_val hLP]
    have hz :
        ∑ m ∈ Finset.range N, (lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) : ℂ) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hnot : k ∉ torusFreqCube 2 ((m : ℤ) - 1) := fun hmem ↦ hk <|
          Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩
        simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hnot]
    rw [hz, zero_mul]
  rw [torusContinuousRep_of_finite_freq hLP S hsupp x, torusLPPartialSum_apply]
  simp_rw [torusLPPartialSumDist_val hLP, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [torusLPBlock_def]
  symm
  refine Finset.sum_subset_zero_on_sdiff
    (Finset.subset_biUnion_of_mem (u := fun m : ℕ ↦ torusFreqCube 2 ((m : ℤ) - 1)) hm)
    ?_ (fun _ _ ↦ rfl)
  intro k hk
  rw [Finset.mem_sdiff] at hk
  simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hk.2]

/-- Low Littlewood–Paley blocks of the high-frequency tail `u - S_N u` vanish identically:
`Δ_l (u - S_N u) = 0` whenever `l + 2 < N`. -/
theorem torusLPBlock_sub_torusLPPartialSumDist_eq_zero {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {N : ℕ} {l : ℤ} (hlN : l + 2 < (N : ℤ))
    (u : TorusDistribution 2) (x : UnitAddTorus (Fin 2)) :
    torusLPBlock χ ϱ l (u - torusLPPartialSumDist χ ϱ N u) x = 0 := by
  rw [torusLPBlock_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hsym : lpSymbol χ ϱ l (torusFreqVec k) = 0
  · simp [hsym]
  have hzero : ∀ m : ℕ, m ∉ Finset.range N →
      lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) = 0 := fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    have hge : 2 ≤ |l - ((m : ℤ) - 1)| := by
      have h1 : 2 ≤ -((l : ℤ) - ((m : ℤ) - 1)) := by omega
      exact h1.trans (neg_le_abs _)
    have hmul := lpSymbol_mul_lpSymbol_eq_zero_of_abs_sub_ge_two hLP
      (i := l) (j := (m : ℤ) - 1) hge (torusFreqVec k)
    exact (mul_eq_zero.mp hmul).resolve_left hsym
  have hsum1 : ∑ m ∈ Finset.range N, lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) = 1 :=
    (hasSum_sum_of_ne_finset_zero hzero).unique (hasSum_lpSymbol_shifted hLP (torusFreqVec k))
  rw [Submodule.coe_sub, Pi.sub_apply, torusLPPartialSumDist_val hLP, ← Complex.ofReal_sum,
    hsum1, Complex.ofReal_one, one_mul, sub_self, mul_zero, zero_mul]

/-- Uniform Besov bound on the high-frequency tail `u - S_N u` in $\mathcal{C}^\alpha$. -/
theorem memTorusBesovHolder_sub_torusLPPartialSumDist {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} {u : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u) (N : ℕ) :
    MemTorusBesovHolder χ ϱ α (u - torusLPPartialSumDist χ ϱ N u) ∧
      torusBesovNorm χ ϱ α (u - torusLPPartialSumDist χ ϱ N u) ≤
        (1 + 3 * lpKernelConst χ ϱ * (2 : ℝ) ^ |α|) * torusBesovNorm χ ϱ α u := by
  have hK := lpKernelConst_pos χ ϱ
  have hu0 := torusBesovNorm_nonneg χ ϱ α u
  have hSN : ∀ {l : ℤ}, -1 ≤ l → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ l (torusLPPartialSumDist χ ϱ N u) x‖ ≤
        (3 * lpKernelConst χ ϱ * (2 : ℝ) ^ |α| * torusBesovNorm χ ϱ α u) *
          (2 : ℝ) ^ (-(l : ℝ) * α) := fun {l} hl x ↦ by
    have hlin : torusLPBlock χ ϱ l (torusLPPartialSumDist χ ϱ N u) x =
        ∑ m ∈ Finset.range N,
          torusLPBlock χ ϱ l (torusLPBlockDist χ ϱ ((m : ℤ) - 1) u) x := by
      rw [torusLPBlock_def]
      simp_rw [torusLPPartialSumDist_val hLP, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [torusLPBlock_def]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [torusLPBlockDist_val hLP]
    rw [hlin]
    let I := (Finset.range N).filter (fun m : ℕ ↦ |l - ((m : ℤ) - 1)| ≤ 1)
    have hfilt : ∑ m ∈ Finset.range N,
        torusLPBlock χ ϱ l (torusLPBlockDist χ ϱ ((m : ℤ) - 1) u) x =
        ∑ m ∈ I, torusLPBlock χ ϱ l (torusLPBlockDist χ ϱ ((m : ℤ) - 1) u) x := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) ?_ (fun _ _ ↦ rfl)
      intro m hm
      rw [Finset.mem_sdiff, Finset.mem_filter] at hm
      have hge : 2 ≤ |l - ((m : ℤ) - 1)| := by
        have hnot : ¬|l - ((m : ℤ) - 1)| ≤ 1 := fun hle ↦ hm.2 ⟨hm.1, hle⟩
        omega
      rw [torusLPBlock_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [torusLPBlockDist_val hLP, ← mul_assoc, ← Complex.ofReal_mul,
        lpSymbol_mul_lpSymbol_eq_zero_of_abs_sub_ge_two hLP hge (torusFreqVec k)]
      simp
    rw [hfilt]
    have hcard : (I.card : ℝ) ≤ 3 := by
      have hsub : I ⊆ Finset.Icc l.toNat (l + 2).toNat := fun m hm ↦ by
        simp only [I, Finset.mem_filter, Finset.mem_range] at hm
        have hab := abs_le.mp hm.2
        rw [Finset.mem_Icc]; omega
      have hc : I.card ≤ (Finset.Icc l.toNat (l + 2).toNat).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      exact_mod_cast (show I.card ≤ 3 by omega)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ I, ‖torusLPBlock χ ϱ l (torusLPBlockDist χ ϱ ((m : ℤ) - 1) u) x‖
        ≤ ∑ _m ∈ I, lpKernelConst χ ϱ * (2 : ℝ) ^ |α| * torusBesovNorm χ ϱ α u *
            (2 : ℝ) ^ (-(l : ℝ) * α) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          simp only [I, Finset.mem_filter] at hm
          have hbd := norm_torusLPBlock_le_of_finite_freq hLP l hl
            (S := torusFreqCube 2 ((m : ℤ) - 1))
            (fun k hk ↦ by
              rw [torusLPBlockDist_val hLP,
                lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hk]
              simp)
            (M := torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℤ) : ℝ) * α))
            (fun y ↦ by
              have hrew : ∑ k ∈ torusFreqCube 2 ((m : ℤ) - 1),
                  (torusLPBlockDist χ ϱ ((m : ℤ) - 1) u).val k *
                    UnitAddTorus.mFourier k y =
                  torusLPBlock χ ϱ ((m : ℤ) - 1) u y := by
                rw [torusLPBlock_def]
                exact Finset.sum_congr rfl fun k _ ↦ by rw [torusLPBlockDist_val hLP]
              rw [hrew]
              exact hu.norm_torusLPBlock_le (by omega) y) x
          have hexp : -(((m : ℤ) - 1 : ℤ) : ℝ) * α ≤ |α| + -(l : ℝ) * α := by
            have hdiff : |(l : ℝ) - (((m : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 := by
              have : |l - ((m : ℤ) - 1)| ≤ 1 := hm.2
              exact_mod_cast this
            have h1 : ((l : ℝ) - (((m : ℤ) - 1 : ℤ) : ℝ)) * α ≤
                |(l : ℝ) - (((m : ℤ) - 1 : ℤ) : ℝ)| * |α| :=
              (le_abs_self _).trans_eq (abs_mul _ _)
            have h2 : |(l : ℝ) - (((m : ℤ) - 1 : ℤ) : ℝ)| * |α| ≤ 1 * |α| :=
              mul_le_mul_of_nonneg_right hdiff (abs_nonneg α)
            linarith
          have h2le : (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℤ) : ℝ) * α) ≤
              (2 : ℝ) ^ |α| * (2 : ℝ) ^ (-(l : ℝ) * α) :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq (Real.rpow_add two_pos _ _)
          refine hbd.trans ?_
          have hmul := mul_le_mul_of_nonneg_left h2le (mul_nonneg hK.le hu0)
          linarith
      _ = (I.card : ℝ) * (lpKernelConst χ ϱ * (2 : ℝ) ^ |α| * torusBesovNorm χ ϱ α u *
            (2 : ℝ) ^ (-(l : ℝ) * α)) := by simp
      _ ≤ 3 * (lpKernelConst χ ϱ * (2 : ℝ) ^ |α| * torusBesovNorm χ ϱ α u *
            (2 : ℝ) ^ (-(l : ℝ) * α)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (3 * lpKernelConst χ ϱ * (2 : ℝ) ^ |α| * torusBesovNorm χ ϱ α u) *
            (2 : ℝ) ^ (-(l : ℝ) * α) := by ring
  have hmemSN : MemTorusBesovHolder χ ϱ α (torusLPPartialSumDist χ ϱ N u) :=
    ⟨3 * lpKernelConst χ ϱ * (2 : ℝ) ^ |α| * torusBesovNorm χ ϱ α u, by positivity,
      fun _ hl x ↦ hSN hl x⟩
  refine ⟨hu.sub hmemSN, ?_⟩
  have hnormSN := torusBesovNorm_le_of_bound (fun _ hl x ↦ hSN hl x)
  have htri := torusBesovNorm_sub_le α hu hmemSN
  linarith

end PointwiseProduct

end ProbabilityTheory
