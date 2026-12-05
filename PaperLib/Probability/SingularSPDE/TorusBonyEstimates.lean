module

public import PaperLib.Probability.SingularSPDE.TorusKernelBounds

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Periodic Bony Paraproduct Estimates and GIP Paracontrolled Commutator

Pure-proofs under standard Lean axioms of all six conjuncts of
`ProbabilityTheory.gip_paracontrolled_commutator` on
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$:

1. Low-high paraproduct estimate $u \prec v \in \mathcal{C}^\beta$ for $\alpha > 0$.
2. Low-high paraproduct estimate $u \prec v \in \mathcal{C}^{\alpha + \beta}$ for $\alpha < 0$.
3. Resonant product convergence and estimate $u \circ v \in \mathcal{C}^{\alpha + \beta}$ for
   $\alpha + \beta > 0$.
4. Gubinelli–Imkeller–Perkowski commutator convergence and estimate
   $\mathcal{C}(f, g, h) \in \mathcal{C}^{\alpha + \beta + \gamma}$ for
   $0 < \alpha < 1$, $\beta + \gamma < 0$, $\alpha + \beta + \gamma > 0$.
5. Smooth (and general positive-regularity) product consistency
   $u \cdot v = \mathrm{ofFun}(u_{\mathrm{cont}} v_{\mathrm{cont}})$.
6. Smooth commutator identity $\mathcal{C}(f, g, h) = (f \prec g) \circ h - f \cdot (g \circ h)$.

## Main declarations

* `ProbabilityTheory.torusParaproduct_bound_pos`
* `ProbabilityTheory.torusParaproduct_bound_neg`
* `ProbabilityTheory.torusResonant_bound`
* `ProbabilityTheory.torusProduct_eq_ofFun_of_pos`
* `ProbabilityTheory.torusCommutator_eq_smooth`
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped FourierTransform Real SchwartzMap

namespace ProbabilityTheory

section DyadicSeriesHelpers

variable {d : ℕ}

theorem torusContinuousRep_apply (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : TorusDistribution d) (x : UnitAddTorus (Fin d)) :
    torusContinuousRep χ ϱ u x = ∑' n : ℕ, torusLPBlock χ ϱ ((n : ℤ) - 1) u x := rfl

theorem torusBlockMulHat_comm {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (u v : TorusDistribution d) (k : Fin d → ℤ) :
    torusBlockMulHat χ ϱ i j u v k = torusBlockMulHat χ ϱ j i v u k := by
  rw [torusBlockMulHat_eq_mFourierCoeff hLP, torusBlockMulHat_eq_mFourierCoeff hLP]
  congr 1; ext z; ring

theorem torusBlockMulDist_eq_ofFun {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (u v : TorusDistribution d) :
    torusBlockMulDist χ ϱ i j u v =
      TorusDistribution.ofFun (fun z ↦ torusLPBlock χ ϱ i u z * torusLPBlock χ ϱ j v z) := by
  ext k
  rw [torusBlockMulDist_val hLP, torusBlockMulHat_eq_mFourierCoeff hLP,
    TorusDistribution.ofFun_val]

theorem torusContinuousRep_torusBlockMulDist {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i j : ℤ) (u v : TorusDistribution d) :
    torusContinuousRep χ ϱ (torusBlockMulDist χ ϱ i j u v) =
      fun z ↦ torusLPBlock χ ϱ i u z * torusLPBlock χ ϱ j v z := by
  have hsm := isSmoothTorusDist_torusBlockMulDist hLP i j u v
  have hrep := (hsm.memTorusBesovHolder hLP 1).hasTorusContinuousRep hLP zero_lt_one
  refine eq_of_continuous_of_mFourierCoeff_eq hrep.1
    ((continuous_torusLPBlock χ ϱ i u).mul (continuous_torusLPBlock χ ϱ j v)) fun k ↦ ?_
  have h1 := congr_arg (fun w : TorusDistribution d ↦ w.val k) hrep.2
  have h2 := congr_arg (fun w : TorusDistribution d ↦ w.val k)
    (torusBlockMulDist_eq_ofFun hLP i j u v)
  simp only [TorusDistribution.ofFun_val] at h1 h2
  rw [← h1, h2]

theorem norm_mFourierCoeff_le {F : UnitAddTorus (Fin d) → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hFM : ∀ z, ‖F z‖ ≤ M) (k : Fin d → ℤ) :
    ‖mFourierCoeff F k‖ ≤ M := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const M) (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq
      (by rw [MeasureTheory.integral_const]; simp)
  dsimp only
  rw [smul_eq_mul, norm_mul]
  have hmf : ‖mFourier (-k) z‖ = 1 := by
    obtain ⟨x, rfl⟩ := surjective_torusQuot z
    rw [mFourier_torusQuot, Circle.norm_coe]
  rw [hmf, one_mul]
  exact hFM z

theorem mFourierCoeff_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → UnitAddTorus (Fin d) → ℂ} (hFc : ∀ i ∈ s, Continuous (F i)) (k : Fin d → ℤ) :
    mFourierCoeff (fun z ↦ ∑ i ∈ s, F i z) k = ∑ i ∈ s, mFourierCoeff (F i) k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hexp : (fun z : UnitAddTorus (Fin d) ↦ mFourier (-k) z • ∑ i ∈ s, F i z) =
      fun z ↦ ∑ i ∈ s, mFourier (-k) z • F i z := funext fun z ↦ Finset.smul_sum
  have hint : ∀ i ∈ s, Integrable (fun z : UnitAddTorus (Fin d) ↦ mFourier (-k) z • F i z)
      volume := fun i hi ↦
    ((mFourier (-k)).continuous.smul (hFc i hi)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hexp, integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

theorem sum_Icc_two_rpow_neg_le {γ : ℝ} (hγ : 0 < γ) (a b : ℤ) :
    ∑ k ∈ Finset.Icc a b, (2 : ℝ) ^ (-(k : ℝ) * γ) ≤
      (1 - (2 : ℝ) ^ (-γ))⁻¹ * (2 : ℝ) ^ (-(a : ℝ) * γ) := by
  set r : ℝ := (2 : ℝ) ^ (-γ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ)
  have hterm : ∀ k ∈ Finset.Icc a b,
      (2 : ℝ) ^ (-(k : ℝ) * γ) = (2 : ℝ) ^ (-(a : ℝ) * γ) * r ^ (k - a).toNat := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hkn : ((k - a).toNat : ℝ) = (k : ℝ) - (a : ℝ) := by
      have hsub : 0 ≤ k - a := by omega
      exact_mod_cast Int.toNat_of_nonneg hsub
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, hkn]
    congr 1; ring
  have hinj : Set.InjOn (fun k : ℤ ↦ (k - a).toNat) (Finset.Icc a b) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
    dsimp only at hxy; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_rpow_le_inv_one_sub _ _ hinj hr0 hr1) (by positivity)

theorem sum_Icc_two_rpow_pos_le {γ : ℝ} (hγ : 0 < γ) (a b : ℤ) :
    ∑ k ∈ Finset.Icc a b, (2 : ℝ) ^ ((k : ℝ) * γ) ≤
      (1 - (2 : ℝ) ^ (-γ))⁻¹ * (2 : ℝ) ^ ((b : ℝ) * γ) := by
  set r : ℝ := (2 : ℝ) ^ (-γ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ)
  have hterm : ∀ k ∈ Finset.Icc a b,
      (2 : ℝ) ^ ((k : ℝ) * γ) = (2 : ℝ) ^ ((b : ℝ) * γ) * r ^ (b - k).toNat := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hkn : ((b - k).toNat : ℝ) = (b : ℝ) - (k : ℝ) := by
      have hsub : 0 ≤ b - k := by omega
      exact_mod_cast Int.toNat_of_nonneg hsub
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, hkn]
    congr 1; ring
  have hinj : Set.InjOn (fun k : ℤ ↦ (b - k).toNat) (Finset.Icc a b) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
    dsimp only at hxy; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_rpow_le_inv_one_sub _ _ hinj hr0 hr1) (by positivity)

theorem summable_two_rpow_neg_nat {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℝ) * γ)) := by
  have hr : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ)
  have hrew : (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℝ) * γ)) = fun j : ℕ ↦ ((2 : ℝ) ^ (-γ)) ^ j :=
    funext fun j ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  rw [hrew]
  exact summable_geometric_of_lt_one (by positivity) hr

theorem tsum_two_rpow_neg_nat {γ : ℝ} (hγ : 0 < γ) :
    ∑' j : ℕ, (2 : ℝ) ^ (-(j : ℝ) * γ) = (1 - (2 : ℝ) ^ (-γ))⁻¹ := by
  have hr : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ)
  have hrew : (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℝ) * γ)) = fun j : ℕ ↦ ((2 : ℝ) ^ (-γ)) ^ j :=
    funext fun j ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  rw [hrew]
  exact tsum_geometric_of_lt_one (by positivity) hr

private lemma summable_of_norm_le_two_rpow_neg {γ M : ℝ} (hγ : 0 < γ) {a : ℕ → ℂ}
    (hbd : ∀ j : ℕ, ‖a j‖ ≤ M * (2 : ℝ) ^ (-(j : ℝ) * γ)) :
    Summable a :=
  Summable.of_norm_bounded (g := fun j : ℕ ↦ M * (2 : ℝ) ^ (-(j : ℝ) * γ))
    ((summable_two_rpow_neg_nat hγ).mul_left M) hbd

theorem norm_tsum_le_of_norm_le_two_rpow_neg {γ M : ℝ} (hγ : 0 < γ) (_hM : 0 ≤ M) {a : ℕ → ℂ}
    (hbd : ∀ j : ℕ, ‖a j‖ ≤ M * (2 : ℝ) ^ (-(j : ℝ) * γ)) :
    ‖∑' j : ℕ, a j‖ ≤ M * (1 - (2 : ℝ) ^ (-γ))⁻¹ := by
  have hna : Summable (fun j : ℕ ↦ ‖a j‖) :=
    ((summable_two_rpow_neg_nat hγ).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  refine (norm_tsum_le_tsum_norm hna).trans ?_
  refine (hna.tsum_le_tsum hbd ((summable_two_rpow_neg_nat hγ).mul_left M)).trans_eq ?_
  rw [tsum_mul_left, tsum_two_rpow_neg_nat hγ]

/-- Universal shifted tail sum estimate for series vanishing for $j < q - K$. -/
theorem norm_tsum_of_vanish_lt_sub {q : ℤ} {K : ℕ} {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    {a : ℕ → ℂ} (hvan : ∀ j : ℕ, (j : ℤ) < q - (K : ℤ) → a j = 0)
    (hbd : ∀ j : ℕ, ‖a j‖ ≤ M * (2 : ℝ) ^ (-(j : ℝ) * γ)) :
    ‖∑' j : ℕ, a j‖ ≤
      (M * (2 : ℝ) ^ ((K : ℝ) * γ) * (1 - (2 : ℝ) ^ (-γ))⁻¹) * (2 : ℝ) ^ (-(q : ℝ) * γ) := by
  have hsum : Summable a := summable_of_norm_le_two_rpow_neg hγ hbd
  let j₀ : ℕ := (q - (K : ℤ)).toNat
  have hj₀_ge : q - (K : ℤ) ≤ (j₀ : ℤ) := by dsimp [j₀]; omega
  have hhead : ∑ j ∈ Finset.range j₀, a j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hvan j (by rw [Finset.mem_range] at hj; dsimp [j₀] at hj; omega)
  have hshift : ∑' j : ℕ, a j = ∑' n : ℕ, a (j₀ + n) := by
    have h := hsum.sum_add_tsum_nat_add j₀
    rw [hhead, zero_add] at h
    rw [← h]
    exact tsum_congr fun n ↦ by rw [add_comm]
  rw [hshift]
  have hbd' : ∀ n : ℕ, ‖a (j₀ + n)‖ ≤
      (M * (2 : ℝ) ^ ((K : ℝ) * γ) * (2 : ℝ) ^ (-(q : ℝ) * γ)) * (2 : ℝ) ^ (-(n : ℝ) * γ) := by
    intro n
    refine (hbd (j₀ + n)).trans ?_
    have hexp : -(((j₀ + n : ℕ) : ℝ) * γ) ≤
        ((K : ℝ) * γ + -(q : ℝ) * γ) + -(n : ℝ) * γ := by
      have hjr : (q : ℝ) - (K : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀_ge
      push_cast; nlinarith
    have hpow : (2 : ℝ) ^ (-(((j₀ + n : ℕ) : ℝ)) * γ) ≤
        (2 : ℝ) ^ ((K : ℝ) * γ) * (2 : ℝ) ^ (-(q : ℝ) * γ) * (2 : ℝ) ^ (-(n : ℝ) * γ) := by
      have h1 : (2 : ℝ) ^ (-(((j₀ + n : ℕ) : ℝ)) * γ) ≤
          (2 : ℝ) ^ (((K : ℝ) * γ + -(q : ℝ) * γ) + -(n : ℝ) * γ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      refine h1.trans_eq ?_
      rw [Real.rpow_add two_pos, Real.rpow_add two_pos]
    calc M * (2 : ℝ) ^ (-(((j₀ + n : ℕ) : ℝ)) * γ)
        ≤ M * ((2 : ℝ) ^ ((K : ℝ) * γ) * (2 : ℝ) ^ (-(q : ℝ) * γ) *
            (2 : ℝ) ^ (-(n : ℝ) * γ)) := mul_le_mul_of_nonneg_left hpow hM
      _ = (M * (2 : ℝ) ^ ((K : ℝ) * γ) * (2 : ℝ) ^ (-(q : ℝ) * γ)) *
            (2 : ℝ) ^ (-(n : ℝ) * γ) := by ring
  refine (norm_tsum_le_of_norm_le_two_rpow_neg hγ (by positivity) hbd').trans_eq ?_
  ring

theorem hasSum_torusLPBlock_of_modewise {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℕ → TorusDistribution d} {w : TorusDistribution d}
    (hmode : ∀ k : Fin d → ℤ, HasSum (fun j : ℕ ↦ (T j).val k) (w.val k))
    (q : ℤ) (z : UnitAddTorus (Fin d)) :
    HasSum (fun j : ℕ ↦ torusLPBlock χ ϱ q (T j) z) (torusLPBlock χ ϱ q w z) := by
  simp_rw [torusLPBlock_def]
  exact hasSum_sum fun k _ ↦ ((hmode k).mul_left _).mul_right _

theorem memTorusBesovHolder_and_norm_le_of_bound {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {β M : ℝ} (hM : 0 ≤ M) {w : TorusDistribution d}
    (hb : ∀ q : ℤ, -1 ≤ q → ∀ z : UnitAddTorus (Fin d),
      ‖torusLPBlock χ ϱ q w z‖ ≤ M * (2 : ℝ) ^ (-(q : ℝ) * β)) :
    MemTorusBesovHolder χ ϱ β w ∧ torusBesovNorm χ ϱ β w ≤ M :=
  ⟨⟨M, hM, hb⟩, torusBesovNorm_le_of_bound hb⟩

end DyadicSeriesHelpers

section ParaproductEstimates

variable {d : ℕ}

/-- Shell $j \in \mathbb{N}$ of the Bony low-high paraproduct $u \prec v$:
$S_{j-1} u \cdot \Delta_{j+1} v$. -/
noncomputable def torusParaShellFun (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (u v : TorusDistribution d) (z : UnitAddTorus (Fin d)) : ℂ :=
  (∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), torusLPBlock χ ϱ i u z) *
    torusLPBlock χ ϱ ((j : ℤ) + 1) v z

theorem torusParaShellFun_apply (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (u v : TorusDistribution d) (z : UnitAddTorus (Fin d)) :
    torusParaShellFun χ ϱ j u v z =
      (∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), torusLPBlock χ ϱ i u z) *
        torusLPBlock χ ϱ ((j : ℤ) + 1) v z := rfl

theorem hasFiniteFourierSupport_torusParaShellFun {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℕ) (u v : TorusDistribution d) :
    HasFiniteFourierSupport (torusParaShellFun χ ϱ j u v) :=
  (HasFiniteFourierSupport.finset_sum _ fun i _ ↦ hasFiniteFourierSupport_torusLPBlock hLP i u).mul
    (hasFiniteFourierSupport_torusLPBlock hLP ((j : ℤ) + 1) v)

theorem mFourierCoeff_torusParaShellFun {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℕ) (u v : TorusDistribution d) (k : Fin d → ℤ) :
    mFourierCoeff (torusParaShellFun χ ϱ j u v) k =
      ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k := by
  have hexp : torusParaShellFun χ ϱ j u v =
      fun z ↦ ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
        torusLPBlock χ ϱ i u z * torusLPBlock χ ϱ ((j : ℤ) + 1) v z :=
    funext fun z ↦ Finset.sum_mul _ _ _
  rw [hexp, mFourierCoeff_finset_sum _
    (F := fun i z ↦ torusLPBlock χ ϱ i u z * torusLPBlock χ ϱ ((j : ℤ) + 1) v z)
    fun i _ ↦ (continuous_torusLPBlock χ ϱ i u).mul (continuous_torusLPBlock χ ϱ ((j : ℤ) + 1) v)]
  exact Finset.sum_congr rfl fun i _ ↦ (torusBlockMulHat_eq_mFourierCoeff hLP _ _ u v k).symm

/-- Exact finite-shell expansion of $\Delta_q(u \prec v)$ for $q \ge -1$. -/
theorem torusLPBlock_torusParaproduct_eq_sum {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} {u v : TorusDistribution d}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv : MemTorusBesovHolder χ ϱ β v)
    {q : ℤ} (hq : -1 ≤ q) (z : UnitAddTorus (Fin d)) :
    torusLPBlock χ ϱ q (torusParaproduct χ ϱ u v) z =
      ∑ j ∈ Finset.Icc (q - 3).toNat (q + 4).toNat,
        torusLPBlock χ ϱ q (TorusDistribution.ofFun (torusParaShellFun χ ϱ j u v)) z := by
  let J : Finset ℕ := Finset.Icc (q - 3).toNat (q + 4).toNat
  rw [torusLPBlock_def]
  have hrhs : ∑ j ∈ J,
      torusLPBlock χ ϱ q (TorusDistribution.ofFun (torusParaShellFun χ ϱ j u v)) z =
      ∑ k ∈ torusFreqCube d q, (lpSymbol χ ϱ q (torusFreqVec k) : ℂ) *
        (∑ j ∈ J, mFourierCoeff (torusParaShellFun χ ϱ j u v) k) * mFourier k z := by
    simp_rw [torusLPBlock_def, TorusDistribution.ofFun_val]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h0 : lpSymbol χ ϱ q (torusFreqVec k) = 0
  · simp [h0]
  · rw [torusParaproduct_val_of_mem hLP hu hv k]
    have htsum : (∑' j : ℕ, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
        torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k) =
        ∑ j ∈ J, mFourierCoeff (torusParaShellFun χ ϱ j u v) k := by
      rw [tsum_eq_sum (s := J) fun j hj ↦ Finset.sum_eq_zero fun i hi ↦ ?_]
      · exact Finset.sum_congr rfl fun j _ ↦ (mFourierCoeff_torusParaShellFun hLP j u v k).symm
      · by_contra hne
        rw [Finset.mem_Icc] at hi
        have hrange := paraproduct_shell_range hLP hq hi.1 hi.2 h0 hne
        apply hj
        simp only [J, Finset.mem_Icc]
        omega
    rw [htsum]

/-- **Conjunct 1**: Bony paraproduct bound $u \prec v \in \mathcal{C}^\beta$ when $\alpha > 0$. -/
theorem torusParaproduct_bound_pos {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : TorusDistribution d,
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        MemTorusBesovHolder χ ϱ β (torusParaproduct χ ϱ u v) ∧
        torusBesovNorm χ ϱ β (torusParaproduct χ ϱ u v) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
  have hr1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hLPpos : 0 < lpKernelL1Bound hLP := lpKernelL1Bound_pos hLP
  have hinv : 0 < (1 - (2 : ℝ) ^ (-α))⁻¹ := inv_pos.mpr (sub_pos.mpr hr1)
  let C : ℝ := 8 * lpKernelL1Bound hLP * (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ (α + 5 * |β|)
  refine ⟨C, by positivity, fun u v hu hv ↦ ?_⟩
  have hu0 : 0 ≤ torusBesovNorm χ ϱ α u := torusBesovNorm_nonneg _ _ _ _
  have hv0 : 0 ≤ torusBesovNorm χ ϱ β v := torusBesovNorm_nonneg _ _ _ _
  refine memTorusBesovHolder_and_norm_le_of_bound (by positivity) fun q hq z ↦ ?_
  rw [torusLPBlock_torusParaproduct_eq_sum hLP hu hv hq z]
  let J : Finset ℕ := Finset.Icc (q - 3).toNat (q + 4).toNat
  have hcard : (J.card : ℝ) ≤ 8 := by
    have hc : J.card ≤ 8 := by dsimp [J]; rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  have hterm : ∀ j ∈ J,
      ‖torusLPBlock χ ϱ q (TorusDistribution.ofFun (torusParaShellFun χ ϱ j u v)) z‖ ≤
        (lpKernelL1Bound hLP * (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ (α + 5 * |β|) *
          torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) * (2 : ℝ) ^ (-(q : ℝ) * β) := by
    intro j hj
    have hj_rng : q - 3 ≤ (j : ℤ) ∧ (j : ℤ) ≤ q + 4 := by
      simp only [J, Finset.mem_Icc] at hj; omega
    let M : ℝ := (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ (α + 5 * |β|) *
      torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(q : ℝ) * β)
    have hM0 : 0 ≤ M := by positivity
    have hshell : ∀ w : UnitAddTorus (Fin d), ‖torusParaShellFun χ ϱ j u v w‖ ≤ M := fun w ↦ by
      rw [torusParaShellFun, norm_mul]
      have hS : ‖∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), torusLPBlock χ ϱ i u w‖ ≤
          torusBesovNorm χ ϱ α u * ((1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun i hi ↦
          hu.norm_torusLPBlock_le (Finset.mem_Icc.mp hi).1 w).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hu0
        simpa [Int.cast_neg, Int.cast_one] using sum_Icc_two_rpow_neg_le hα (-1) ((j : ℤ) - 1)
      have hv1 : ‖torusLPBlock χ ϱ ((j : ℤ) + 1) v w‖ ≤
          torusBesovNorm χ ϱ β v * ((2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ (-(q : ℝ) * β)) := by
        refine (hv.norm_torusLPBlock_le (by omega) w).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hv0
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hd : |((j : ℝ) + 1) - (q : ℝ)| ≤ 5 := by
          have h1 : (q : ℝ) - 3 ≤ (j : ℝ) := by exact_mod_cast hj_rng.1
          have h2 : (j : ℝ) ≤ (q : ℝ) + 4 := by exact_mod_cast hj_rng.2
          rw [abs_le]; constructor <;> linarith
        have hmul : -(((j : ℝ) + 1) - (q : ℝ)) * β ≤ 5 * |β| := by
          calc -(((j : ℝ) + 1) - (q : ℝ)) * β
              ≤ |-(((j : ℝ) + 1) - (q : ℝ)) * β| := le_abs_self _
            _ = |((j : ℝ) + 1) - (q : ℝ)| * |β| := by rw [abs_mul, abs_neg]
            _ ≤ 5 * |β| := mul_le_mul_of_nonneg_right hd (abs_nonneg β)
        push_cast; linarith
      refine (mul_le_mul hS hv1 (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp [M]; rw [Real.rpow_add two_pos]; ring
    exact (norm_torusLPBlock_ofFun_le hLP hq (hasFiniteFourierSupport_torusParaShellFun hLP j u v)
      hM0 hshell z).trans_eq (by dsimp [M]; ring)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  dsimp [C]; ring

/-- **Conjunct 2**: Bony paraproduct bound $u \prec v \in \mathcal{C}^{\alpha + \beta}$ when
$\alpha < 0$. -/
theorem torusParaproduct_bound_neg {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} (hα : α < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : TorusDistribution d,
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        MemTorusBesovHolder χ ϱ (α + β) (torusParaproduct χ ϱ u v) ∧
        torusBesovNorm χ ϱ (α + β) (torusParaproduct χ ϱ u v) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
  have hnegα : 0 < -α := neg_pos.mpr hα
  have hr1 : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα
  have hLPpos : 0 < lpKernelL1Bound hLP := lpKernelL1Bound_pos hLP
  have hinv : 0 < (1 - (2 : ℝ) ^ α)⁻¹ := inv_pos.mpr (sub_pos.mpr hr1)
  let C : ℝ := 8 * lpKernelL1Bound hLP * (1 - (2 : ℝ) ^ α)⁻¹ *
    (2 : ℝ) ^ (α - β + 4 * |α + β|)
  refine ⟨C, by positivity, fun u v hu hv ↦ ?_⟩
  have hu0 : 0 ≤ torusBesovNorm χ ϱ α u := torusBesovNorm_nonneg _ _ _ _
  have hv0 : 0 ≤ torusBesovNorm χ ϱ β v := torusBesovNorm_nonneg _ _ _ _
  refine memTorusBesovHolder_and_norm_le_of_bound (by positivity) fun q hq z ↦ ?_
  rw [torusLPBlock_torusParaproduct_eq_sum hLP hu hv hq z]
  let J : Finset ℕ := Finset.Icc (q - 3).toNat (q + 4).toNat
  have hcard : (J.card : ℝ) ≤ 8 := by
    have hc : J.card ≤ 8 := by dsimp [J]; rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  have hterm : ∀ j ∈ J,
      ‖torusLPBlock χ ϱ q (TorusDistribution.ofFun (torusParaShellFun χ ϱ j u v)) z‖ ≤
        (lpKernelL1Bound hLP * (1 - (2 : ℝ) ^ α)⁻¹ * (2 : ℝ) ^ (α - β + 4 * |α + β|) *
          torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) * (2 : ℝ) ^ (-(q : ℝ) * (α + β)) := by
    intro j hj
    have hj_rng : q - 3 ≤ (j : ℤ) ∧ (j : ℤ) ≤ q + 4 := by
      simp only [J, Finset.mem_Icc] at hj; omega
    let M : ℝ := (1 - (2 : ℝ) ^ α)⁻¹ * (2 : ℝ) ^ (α - β + 4 * |α + β|) *
      torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(q : ℝ) * (α + β))
    have hM0 : 0 ≤ M := by positivity
    have hshell : ∀ w : UnitAddTorus (Fin d), ‖torusParaShellFun χ ϱ j u v w‖ ≤ M := fun w ↦ by
      rw [torusParaShellFun, norm_mul]
      have hS : ‖∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), torusLPBlock χ ϱ i u w‖ ≤
          torusBesovNorm χ ϱ α u *
            ((1 - (2 : ℝ) ^ α)⁻¹ * (2 : ℝ) ^ (((j : ℤ) - 1 : ℤ) * (-α))) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun i hi ↦
          hu.norm_torusLPBlock_le (Finset.mem_Icc.mp hi).1 w).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hu0
        have hrew : ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), (2 : ℝ) ^ (-(i : ℝ) * α) =
            ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), (2 : ℝ) ^ ((i : ℝ) * (-α)) :=
          Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
        rw [hrew]
        simpa [neg_neg] using sum_Icc_two_rpow_pos_le hnegα (-1) ((j : ℤ) - 1)
      have hv1 := hv.norm_torusLPBlock_le (by omega : -1 ≤ (j : ℤ) + 1) w
      have hcomb : (2 : ℝ) ^ ((((j : ℤ) - 1 : ℤ) : ℝ) * (-α)) *
            (2 : ℝ) ^ (-(((j : ℤ) + 1 : ℤ) : ℝ) * β) ≤
          (2 : ℝ) ^ (α - β + 4 * |α + β|) * (2 : ℝ) ^ (-(q : ℝ) * (α + β)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hd : |(j : ℝ) - (q : ℝ)| ≤ 4 := by
          have h1 : (q : ℝ) - 3 ≤ (j : ℝ) := by exact_mod_cast hj_rng.1
          have h2 : (j : ℝ) ≤ (q : ℝ) + 4 := by exact_mod_cast hj_rng.2
          rw [abs_le]; constructor <;> linarith
        have hmul : -((j : ℝ) - (q : ℝ)) * (α + β) ≤ 4 * |α + β| := by
          calc -((j : ℝ) - (q : ℝ)) * (α + β)
              ≤ |-((j : ℝ) - (q : ℝ)) * (α + β)| := le_abs_self _
            _ = |(j : ℝ) - (q : ℝ)| * |α + β| := by rw [abs_mul, abs_neg]
            _ ≤ 4 * |α + β| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        push_cast; linarith
      calc ‖∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), torusLPBlock χ ϱ i u w‖ *
              ‖torusLPBlock χ ϱ ((j : ℤ) + 1) v w‖
          ≤ (torusBesovNorm χ ϱ α u *
              ((1 - (2 : ℝ) ^ α)⁻¹ * (2 : ℝ) ^ ((((j : ℤ) - 1 : ℤ) : ℝ) * (-α)))) *
              (torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(((j : ℤ) + 1 : ℤ) : ℝ) * β)) :=
            mul_le_mul hS hv1 (norm_nonneg _) (by positivity)
        _ = (1 - (2 : ℝ) ^ α)⁻¹ * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
              ((2 : ℝ) ^ ((((j : ℤ) - 1 : ℤ) : ℝ) * (-α)) *
                (2 : ℝ) ^ (-(((j : ℤ) + 1 : ℤ) : ℝ) * β)) := by ring
        _ ≤ (1 - (2 : ℝ) ^ α)⁻¹ * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
              ((2 : ℝ) ^ (α - β + 4 * |α + β|) * (2 : ℝ) ^ (-(q : ℝ) * (α + β))) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = M := by dsimp [M]; ring
    exact (norm_torusLPBlock_ofFun_le hLP hq (hasFiniteFourierSupport_torusParaShellFun hLP j u v)
      hM0 hshell z).trans_eq (by dsimp [M]; ring)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  dsimp [C]; ring

end ParaproductEstimates

section ResonantEstimates

variable {d : ℕ}

/-- Resonant shell $j \in \mathbb{N}$:
$\sum_{i \in [\max(-1, j-2), j]} \Delta_i u \cdot \Delta_{j-1} v$. -/
noncomputable def torusResShellFun (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (u v : TorusDistribution d) (z : UnitAddTorus (Fin d)) : ℂ :=
  ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
    torusLPBlock χ ϱ i u z * torusLPBlock χ ϱ ((j : ℤ) - 1) v z

theorem torusResShellFun_apply (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (u v : TorusDistribution d) (z : UnitAddTorus (Fin d)) :
    torusResShellFun χ ϱ j u v z =
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusLPBlock χ ϱ i u z * torusLPBlock χ ϱ ((j : ℤ) - 1) v z := rfl

theorem hasFiniteFourierSupport_torusResShellFun {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℕ) (u v : TorusDistribution d) :
    HasFiniteFourierSupport (torusResShellFun χ ϱ j u v) :=
  HasFiniteFourierSupport.finset_sum _ fun i _ ↦
    (hasFiniteFourierSupport_torusLPBlock hLP i u).mul
      (hasFiniteFourierSupport_torusLPBlock hLP ((j : ℤ) - 1) v)

theorem mFourierCoeff_torusResShellFun {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℕ) (u v : TorusDistribution d) (k : Fin d → ℤ) :
    mFourierCoeff (torusResShellFun χ ϱ j u v) k =
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k := by
  have hexp : torusResShellFun χ ϱ j u v =
      fun z ↦ ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusLPBlock χ ϱ i u z * torusLPBlock χ ϱ ((j : ℤ) - 1) v z := rfl
  rw [hexp, mFourierCoeff_finset_sum _
    (F := fun i z ↦ torusLPBlock χ ϱ i u z * torusLPBlock χ ϱ ((j : ℤ) - 1) v z)
    fun i _ ↦ (continuous_torusLPBlock χ ϱ i u).mul (continuous_torusLPBlock χ ϱ ((j : ℤ) - 1) v)]
  exact Finset.sum_congr rfl fun i _ ↦ (torusBlockMulHat_eq_mFourierCoeff hLP _ _ u v k).symm

theorem norm_torusResShellFun_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {α β : ℝ}
    {u v : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) (j : ℕ) (z : UnitAddTorus (Fin d)) :
    ‖torusResShellFun χ ϱ j u v z‖ ≤
      (3 * (2 : ℝ) ^ (2 * |α| + |β|) * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) *
        (2 : ℝ) ^ (-(j : ℝ) * (α + β)) := by
  have hu0 : 0 ≤ torusBesovNorm χ ϱ α u := torusBesovNorm_nonneg _ _ _ _
  have hv0 : 0 ≤ torusBesovNorm χ ϱ β v := torusBesovNorm_nonneg _ _ _ _
  let I : Finset ℤ := Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)
  have hcard : (I.card : ℝ) ≤ 3 := by
    have hc : I.card ≤ 3 := by dsimp [I]; rw [Int.card_Icc]; omega
    exact_mod_cast hc
  have hterm : ∀ i ∈ I, ‖torusLPBlock χ ϱ i u z * torusLPBlock χ ϱ ((j : ℤ) - 1) v z‖ ≤
      ((2 : ℝ) ^ (2 * |α| + |β|) * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) *
        (2 : ℝ) ^ (-(j : ℝ) * (α + β)) := fun i hi ↦ by
    simp only [I, Finset.mem_Icc] at hi
    rw [norm_mul]
    have h1 := hu.norm_torusLPBlock_le (j := i) (le_trans (le_max_left _ _) hi.1) z
    have h2 := hv.norm_torusLPBlock_le (j := (j : ℤ) - 1) (by omega) z
    have hpow : (2 : ℝ) ^ (-(i : ℝ) * α) * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * β) ≤
        (2 : ℝ) ^ (2 * |α| + |β|) * (2 : ℝ) ^ (-(j : ℝ) * (α + β)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hji : 0 ≤ (j : ℝ) - (i : ℝ) ∧ (j : ℝ) - (i : ℝ) ≤ 2 := by
        have h1' : (j : ℝ) - 2 ≤ (i : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hi.1)
        have h2' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi.2
        constructor <;> linarith
      have ha : ((j : ℝ) - (i : ℝ)) * α ≤ 2 * |α| := by
        calc ((j : ℝ) - (i : ℝ)) * α ≤ |((j : ℝ) - (i : ℝ)) * α| := le_abs_self _
          _ = ((j : ℝ) - (i : ℝ)) * |α| := by rw [abs_mul, abs_of_nonneg hji.1]
          _ ≤ 2 * |α| := mul_le_mul_of_nonneg_right hji.2 (abs_nonneg α)
      have hb : β ≤ |β| := le_abs_self β
      push_cast; linarith
    calc ‖torusLPBlock χ ϱ i u z‖ * ‖torusLPBlock χ ϱ ((j : ℤ) - 1) v z‖
        ≤ (torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(i : ℝ) * α)) *
            (torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * β)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
            ((2 : ℝ) ^ (-(i : ℝ) * α) * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * β)) := by ring
      _ ≤ torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
            ((2 : ℝ) ^ (2 * |α| + |β|) * (2 : ℝ) ^ (-(j : ℝ) * (α + β))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((2 : ℝ) ^ (2 * |α| + |β|) * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) *
            (2 : ℝ) ^ (-(j : ℝ) * (α + β)) := by ring
  rw [torusResShellFun]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_; ring

/-- Resonant product convergence (`HasTorusResonantProduct`) and $\mathcal{C}^{\alpha + \beta}$
Besov–Hölder bound for $u \circ v$ when $\alpha + \beta > 0$. -/
theorem torusResonant_bound {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : TorusDistribution d,
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        HasTorusResonantProduct χ ϱ u v (torusResonant χ ϱ u v) ∧
        MemTorusBesovHolder χ ϱ (α + β) (torusResonant χ ϱ u v) ∧
        torusBesovNorm χ ϱ (α + β) (torusResonant χ ϱ u v) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
  have hr1 : (2 : ℝ) ^ (-(α + β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hαβ)
  have hLPpos : 0 < lpKernelL1Bound hLP := lpKernelL1Bound_pos hLP
  have hinv : 0 < (1 - (2 : ℝ) ^ (-(α + β)))⁻¹ := inv_pos.mpr (sub_pos.mpr hr1)
  let C : ℝ := 3 * lpKernelL1Bound hLP * (2 : ℝ) ^ (2 * |α| + |β|) *
    (2 : ℝ) ^ (2 * (α + β)) * (1 - (2 : ℝ) ^ (-(α + β)))⁻¹
  refine ⟨C, by positivity, fun u v hu hv ↦ ?_⟩
  have hu0 : 0 ≤ torusBesovNorm χ ϱ α u := torusBesovNorm_nonneg _ _ _ _
  have hv0 : 0 ≤ torusBesovNorm χ ϱ β v := torusBesovNorm_nonneg _ _ _ _
  let M₀ : ℝ := 3 * (2 : ℝ) ^ (2 * |α| + |β|) * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v
  have hM₀ : 0 ≤ M₀ := by positivity
  have hmode_bd : ∀ (k : Fin d → ℤ) (j : ℕ),
      ‖∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k‖ ≤
        M₀ * (2 : ℝ) ^ (-(j : ℝ) * (α + β)) := fun k j ↦ by
    rw [← mFourierCoeff_torusResShellFun hLP j u v k]
    exact norm_mFourierCoeff_le (by positivity) (norm_torusResShellFun_le hu hv j) k
  let seq : (Fin d → ℤ) → ℂ := fun k ↦ ∑' j : ℕ,
    ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
      torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k
  have htemp : IsTemperateFourierSeq seq :=
    isTemperateFourierSeq_of_bounded (C := M₀ * (1 - (2 : ℝ) ^ (-(α + β)))⁻¹) (by positivity)
      fun k ↦ norm_tsum_le_of_norm_le_two_rpow_neg hαβ hM₀ (hmode_bd k)
  let w : TorusDistribution d := torusDistOfFourierSeq seq
  have hw_val : ∀ k : Fin d → ℤ, w.val k = seq k :=
    congr_fun (torusDistOfFourierSeq_val_of_temperate htemp)
  have hhas : HasTorusResonantProduct χ ϱ u v w := fun k ↦ by
    rw [hw_val k]
    exact (summable_of_norm_le_two_rpow_neg hαβ (hmode_bd k)).hasSum
  have hweq : w = torusResonant χ ϱ u v := hhas.eq_torusResonant
  rw [← hweq]
  refine ⟨hhas, memTorusBesovHolder_and_norm_le_of_bound (by positivity) fun q hq z ↦ ?_⟩
  have hblk_sum := hasSum_torusLPBlock_of_modewise (χ := χ) (ϱ := ϱ)
    (T := fun j : ℕ ↦ TorusDistribution.ofFun (torusResShellFun χ ϱ j u v)) (w := w)
    (fun k ↦ by
      simpa [TorusDistribution.ofFun_val, mFourierCoeff_torusResShellFun hLP] using hhas k)
    q z
  rw [← hblk_sum.tsum_eq]
  have hvan : ∀ j : ℕ, (j : ℤ) < q - (2 : ℕ) →
      torusLPBlock χ ϱ q (TorusDistribution.ofFun (torusResShellFun χ ϱ j u v)) z = 0 := by
    intro j hj
    have hzero : torusLPBlock χ ϱ q (TorusDistribution.ofFun (torusResShellFun χ ϱ j u v)) = 0 := by
      refine torusLPBlock_ofFun_eq_zero_of_freq q fun k hk ↦ ?_
      rw [mFourierCoeff_torusResShellFun hLP]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      by_contra hne
      rw [Finset.mem_Icc] at hi
      have hlow := resonant_shell_lower hLP hq (by omega) hi.2 hk hne
      omega
    rw [hzero, Pi.zero_apply]
  have hbd : ∀ j : ℕ,
      ‖torusLPBlock χ ϱ q (TorusDistribution.ofFun (torusResShellFun χ ϱ j u v)) z‖ ≤
        (lpKernelL1Bound hLP * M₀) * (2 : ℝ) ^ (-(j : ℝ) * (α + β)) := fun j ↦
    (norm_torusLPBlock_ofFun_le hLP hq (hasFiniteFourierSupport_torusResShellFun hLP j u v)
      (by positivity) (norm_torusResShellFun_le hu hv j) z).trans_eq (by ring)
  refine (norm_tsum_of_vanish_lt_sub hαβ (by positivity) hvan hbd).trans_eq ?_
  dsimp [C, M₀]; ring

end ResonantEstimates

section ProductConsistencyAndSmoothCommutator

variable {d : ℕ}

/-- Positive-regularity consistency: for $\alpha > 0$, $\beta > 0$, $u \in \mathcal{C}^\alpha$,
$v \in \mathcal{C}^\beta$, the Bony–Young product $u \cdot v$ equals the pointwise product of
continuous representatives. -/
theorem torusProduct_eq_ofFun_of_pos {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {u v : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusProduct χ ϱ u v =
      TorusDistribution.ofFun (torusContinuousRep χ ϱ u * torusContinuousRep χ ϱ v) := by
  have hu0 : 0 ≤ torusBesovNorm χ ϱ α u := torusBesovNorm_nonneg _ _ _ _
  have hv0 : 0 ≤ torusBesovNorm χ ϱ β v := torusBesovNorm_nonneg _ _ _ _
  have hMu : Summable (fun n : ℕ ↦ torusBesovNorm χ ϱ α u *
      (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * α)) := by
    have hrew : (fun n : ℕ ↦ torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * α)) =
        fun n : ℕ ↦ (torusBesovNorm χ ϱ α u * (2 : ℝ) ^ α) * (2 : ℝ) ^ (-(n : ℝ) * α) :=
      funext fun n ↦ by
        rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; push_cast; ring
    rw [hrew]
    exact (summable_two_rpow_neg_nat hα).mul_left _
  have hMv : Summable (fun m : ℕ ↦ torusBesovNorm χ ϱ β v *
      (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℤ) : ℝ) * β)) := by
    have hrew : (fun m : ℕ ↦ torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℤ) : ℝ) * β)) =
        fun m : ℕ ↦ (torusBesovNorm χ ϱ β v * (2 : ℝ) ^ β) * (2 : ℝ) ^ (-(m : ℝ) * β) :=
      funext fun m ↦ by
        rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; push_cast; ring
    rw [hrew]
    exact (summable_two_rpow_neg_nat hβ).mul_left _
  have hMprod : Summable (fun p : ℕ × ℕ ↦
      (torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(((p.1 : ℤ) - 1 : ℤ) : ℝ) * α)) *
      (torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(((p.2 : ℤ) - 1 : ℤ) : ℝ) * β))) :=
    hMu.mul_of_nonneg hMv (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hres := (torusResonant_bound hLP (add_pos hα hβ)).choose_spec.2 u v hu hv
  ext k
  rw [torusProduct_def, Submodule.coe_add, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
    torusParaproduct_val_of_mem hLP hu hv k, torusParaproduct_val_of_mem hLP hv hu k,
    ← (hres.1 k).tsum_eq, TorusDistribution.ofFun_val,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  let A : ℕ × ℕ → UnitAddTorus (Fin d) → ℂ := fun p z ↦
    mFourier (-k) z • (torusLPBlock χ ϱ ((p.1 : ℤ) - 1) u z *
      torusLPBlock χ ϱ ((p.2 : ℤ) - 1) v z)
  have hpt : ∀ z : UnitAddTorus (Fin d),
      mFourier (-k) z • (torusContinuousRep χ ϱ u * torusContinuousRep χ ϱ v) z =
        ∑' p : ℕ × ℕ, A p z := fun z ↦ by
    have hsu : Summable fun n : ℕ ↦ ‖torusLPBlock χ ϱ ((n : ℤ) - 1) u z‖ :=
      hMu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hu.norm_torusLPBlock_le (by omega) z
    have hsv : Summable fun m : ℕ ↦ ‖torusLPBlock χ ϱ ((m : ℤ) - 1) v z‖ :=
      hMv.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ hv.norm_torusLPBlock_le (by omega) z
    rw [Pi.mul_apply, torusContinuousRep_apply, torusContinuousRep_apply,
      tsum_mul_tsum_of_summable_norm hsu hsv, smul_eq_mul, ← tsum_mul_left]
    rfl
  simp_rw [hpt]
  have hint : ∀ p : ℕ × ℕ, Integrable (A p) volume := fun p ↦
    ((mFourier (-k)).continuous.smul ((continuous_torusLPBlock χ ϱ ((p.1 : ℤ) - 1) u).mul
      (continuous_torusLPBlock χ ϱ ((p.2 : ℤ) - 1) v))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hns : Summable fun p : ℕ × ℕ ↦ ∫ z : UnitAddTorus (Fin d), ‖A p z‖ := by
    refine hMprod.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const ((torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(((p.1 : ℤ) - 1 : ℤ) : ℝ) * α)) *
        (torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(((p.2 : ℤ) - 1 : ℤ) : ℝ) * β))))
      (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq
      (by rw [MeasureTheory.integral_const]; simp)
    dsimp only [A]
    rw [smul_eq_mul, norm_mul, norm_mul]
    have hmf : ‖mFourier (-k) z‖ = 1 := by
      obtain ⟨x, rfl⟩ := surjective_torusQuot z
      rw [mFourier_torusQuot, Circle.norm_coe]
    rw [hmf, one_mul]
    exact mul_le_mul (hu.norm_torusLPBlock_le (j := (p.1 : ℤ) - 1) (by omega) z)
      (hv.norm_torusLPBlock_le (j := (p.2 : ℤ) - 1) (by omega) z)
      (norm_nonneg _) (by positivity)
  rw [← integral_tsum_of_summable_integral_norm hint hns]
  let B : ℕ × ℕ → ℂ := fun p ↦
    torusBlockMulHat χ ϱ ((p.1 : ℤ) - 1) ((p.2 : ℤ) - 1) u v k
  have hAint : ∀ p : ℕ × ℕ, (∫ z : UnitAddTorus (Fin d), A p z) = B p := fun p ↦ by
    dsimp only [A, B]
    rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      torusBlockMulHat_eq_mFourierCoeff hLP]
  simp_rw [hAint]
  have hBsum : Summable B := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦
      (torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(((p.1 : ℤ) - 1 : ℤ) : ℝ) * α)) *
      (torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(((p.2 : ℤ) - 1 : ℤ) : ℝ) * β))) hMprod fun p ↦ ?_
    refine (norm_torusBlockMulHat_le hLP hu hv (by omega) (by omega) k).trans_eq ?_
    rw [Real.rpow_add two_pos]; ring
  classical
  let B₁ : ℕ × ℕ → ℂ := fun p ↦ if p.1 + 2 ≤ p.2 then B p else 0
  let B₂ : ℕ × ℕ → ℂ := fun p ↦ if p.2 + 2 ≤ p.1 then B p else 0
  let B₃ : ℕ × ℕ → ℂ := fun p ↦ if ¬ p.1 + 2 ≤ p.2 ∧ ¬ p.2 + 2 ≤ p.1 then B p else 0
  have hB₁_sum : Summable B₁ :=
    Summable.of_norm_bounded hBsum.norm fun p ↦ by dsimp [B₁]; split_ifs <;> simp
  have hB₂_sum : Summable B₂ :=
    Summable.of_norm_bounded hBsum.norm fun p ↦ by dsimp [B₂]; split_ifs <;> simp
  have hB₃_sum : Summable B₃ :=
    Summable.of_norm_bounded hBsum.norm fun p ↦ by dsimp [B₃]; split_ifs <;> simp
  have hpart : B = fun p ↦ B₁ p + B₂ p + B₃ p := funext fun ⟨n, m⟩ ↦ by
    dsimp [B₁, B₂, B₃]
    by_cases h1 : n + 2 ≤ m
    · have h2 : ¬ m + 2 ≤ n := by omega
      simp [h1, h2]
    · by_cases h2 : m + 2 ≤ n
      · simp [h1, h2]
      · simp [h1, h2]
  have htsum_part : ∑' p : ℕ × ℕ, B p = (∑' p, B₁ p) + (∑' p, B₂ p) + (∑' p, B₃ p) := by
    conv_lhs => rw [hpart]
    rw [Summable.tsum_add (hB₁_sum.add hB₂_sum) hB₃_sum, Summable.tsum_add hB₁_sum hB₂_sum]
  rw [htsum_part]
  have h1 : (∑' j : ℕ, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k) = ∑' p : ℕ × ℕ, B₁ p := by
    have hsw : (∑' p : ℕ × ℕ, B₁ p) = ∑' m : ℕ, ∑' n : ℕ, B₁ (n, m) := by
      have hflip : Summable (fun p : ℕ × ℕ ↦ B₁ (p.2, p.1)) :=
        hB₁_sum.comp_injective fun a b h ↦ Prod.ext (by injection h) (by injection h)
      have heq := (Equiv.prodComm ℕ ℕ).tsum_eq B₁
      rw [← heq]
      exact hflip.tsum_prod
    rw [hsw]
    have hm_sum : Summable fun m : ℕ ↦ ∑' n : ℕ, B₁ (n, m) := by
      have hflip : Summable (fun p : ℕ × ℕ ↦ B₁ (p.2, p.1)) :=
        hB₁_sum.comp_injective fun a b h ↦ Prod.ext (by injection h) (by injection h)
      exact hflip.prod
    have hshift := hm_sum.sum_add_tsum_nat_add 2
    have hhead : ∑ m ∈ Finset.range 2, ∑' n : ℕ, B₁ (n, m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm
        have h0 : ∀ n : ℕ, B₁ (n, m) = 0 := fun n ↦ by
          dsimp [B₁]; exact ite_eq_right_iff.mpr fun h ↦ by omega
        simp [h0]
    rw [hhead, zero_add] at hshift
    rw [← hshift]
    refine tsum_congr fun j ↦ ?_
    have hfin : ∑' n : ℕ, B₁ (n, j + 2) = ∑ n ∈ Finset.range (j + 1), B (n, j + 2) := by
      rw [tsum_eq_sum (s := Finset.range (j + 1)) fun n hn ↦ by
        rw [Finset.mem_range] at hn; dsimp [B₁]; exact ite_eq_right_iff.mpr fun h ↦ by omega]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn; dsimp [B₁]; exact ite_eq_left_iff.mpr fun h ↦ by omega
    rw [hfin]
    refine Finset.sum_bij (fun i _ ↦ (i + 1).toNat) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun n hn ↦ ⟨(n : ℤ) - 1, ?_, by omega⟩) (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at ha hb; omega
    · rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hi
      dsimp only [B]
      have hcast1 : (((i + 1).toNat : ℤ) - 1) = i := by omega
      have hcast2 : (((j + 2 : ℕ) : ℤ) - 1) = (j : ℤ) + 1 := by omega
      rw [hcast1, hcast2]
  have h2 : (∑' j : ℕ, ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) v u k) = ∑' p : ℕ × ℕ, B₂ p := by
    rw [hB₂_sum.tsum_prod]
    have hn_sum : Summable fun n : ℕ ↦ ∑' m : ℕ, B₂ (n, m) := hB₂_sum.prod
    have hshift := hn_sum.sum_add_tsum_nat_add 2
    have hhead : ∑ n ∈ Finset.range 2, ∑' m : ℕ, B₂ (n, m) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [Finset.mem_range] at hn
        have h0 : ∀ m : ℕ, B₂ (n, m) = 0 := fun m ↦ by
          dsimp [B₂]; exact ite_eq_right_iff.mpr fun h ↦ by omega
        simp [h0]
    rw [hhead, zero_add] at hshift
    rw [← hshift]
    refine tsum_congr fun j ↦ ?_
    have hfin : ∑' m : ℕ, B₂ (j + 2, m) = ∑ m ∈ Finset.range (j + 1), B (j + 2, m) := by
      rw [tsum_eq_sum (s := Finset.range (j + 1)) fun m hm ↦ by
        rw [Finset.mem_range] at hm; dsimp [B₂]; exact ite_eq_right_iff.mpr fun h ↦ by omega]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm; dsimp [B₂]; exact ite_eq_left_iff.mpr fun h ↦ by omega
    rw [hfin]
    refine Finset.sum_bij (fun i _ ↦ (i + 1).toNat) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun m hm ↦ ⟨(m : ℤ) - 1, ?_, by omega⟩) (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at ha hb; omega
    · rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hi
      dsimp only [B]
      have hcast1 : (((i + 1).toNat : ℤ) - 1) = i := by omega
      have hcast2 : (((j + 2 : ℕ) : ℤ) - 1) = (j : ℤ) + 1 := by omega
      rw [hcast1, hcast2, torusBlockMulHat_comm hLP]
  have h3 : (∑' j : ℕ, ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
      torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k) = ∑' p : ℕ × ℕ, B₃ p := by
    have hsw : (∑' p : ℕ × ℕ, B₃ p) = ∑' m : ℕ, ∑' n : ℕ, B₃ (n, m) := by
      have hflip : Summable (fun p : ℕ × ℕ ↦ B₃ (p.2, p.1)) :=
        hB₃_sum.comp_injective fun a b h ↦ Prod.ext (by injection h) (by injection h)
      have heq := (Equiv.prodComm ℕ ℕ).tsum_eq B₃
      rw [← heq]
      exact hflip.tsum_prod
    rw [hsw]
    refine tsum_congr fun j ↦ ?_
    let S : Finset ℕ := Finset.Icc (j - 1) (j + 1)
    have hfin : ∑' n : ℕ, B₃ (n, j) = ∑ n ∈ S, B (n, j) := by
      rw [tsum_eq_sum (s := S) fun n hn ↦ by
        simp only [S, Finset.mem_Icc] at hn; dsimp [B₃]
        exact ite_eq_right_iff.mpr fun h ↦ by omega]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [S, Finset.mem_Icc] at hn; dsimp [B₃]
      exact ite_eq_left_iff.mpr fun h ↦ by omega
    rw [hfin]
    refine Finset.sum_bij (fun i _ ↦ (i + 1).toNat) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun n hn ↦ ⟨(n : ℤ) - 1, ?_, by omega⟩) (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi; simp only [S, Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at ha hb; omega
    · simp only [S, Finset.mem_Icc] at hn; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hi
      dsimp only [B]
      have hcast1 : (((i + 1).toNat : ℤ) - 1) = i := by omega
      rw [hcast1]
  rw [h1, h2, h3]

/-- Smooth consistency of the Bony–Young product: for smooth distributions $u, v$,
`torusProduct χ ϱ u v` agrees with the pointwise product of their continuous representatives. -/
theorem torusProduct_eq_ofFun_smooth {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {u v : TorusDistribution d}
    (hu : IsSmoothTorusDist u) (hv : IsSmoothTorusDist v) :
    torusProduct χ ϱ u v =
      TorusDistribution.ofFun (torusContinuousRep χ ϱ u * torusContinuousRep χ ϱ v) :=
  torusProduct_eq_ofFun_of_pos hLP zero_lt_one zero_lt_one
    (hu.memTorusBesovHolder hLP 1) (hv.memTorusBesovHolder hLP 1)

/-- **Conjunct 6**: Smooth commutator consistency identity
$\mathcal{C}(f, g, h) = (f \prec g) \circ h - f \cdot (g \circ h)$. -/
theorem torusCommutator_eq_smooth {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β : ℝ} (hα0 : 0 < α) (_hα1 : α < 1) (hβ0 : 0 < β)
    {f g h : TorusDistribution d} (hf : MemTorusBesovHolder χ ϱ α f)
    (hg : MemTorusBesovHolder χ ϱ β g) (hh : IsSmoothTorusDist h) :
    torusCommutator χ ϱ f g h =
      torusResonant χ ϱ (torusParaproduct χ ϱ f g) h -
        torusProduct χ ϱ f (torusResonant χ ϱ g h) := by
  have hh1 : MemTorusBesovHolder χ ϱ 1 h := hh.memTorusBesovHolder hLP 1
  have hfg : MemTorusBesovHolder χ ϱ β (torusParaproduct χ ϱ f g) :=
    ((torusParaproduct_bound_pos hLP hα0).choose_spec.2 f g hf hg).1
  have hres_fgh : HasTorusResonantProduct χ ϱ (torusParaproduct χ ϱ f g) h
      (torusResonant χ ϱ (torusParaproduct χ ϱ f g) h) :=
    ((torusResonant_bound hLP (by linarith : 0 < β + 1)).choose_spec.2 _ h hfg hh1).1
  have hres_gh_all :=
    (torusResonant_bound hLP (by linarith : 0 < β + 1)).choose_spec.2 g h hg hh1
  have hres_gh : HasTorusResonantProduct χ ϱ g h (torusResonant χ ϱ g h) := hres_gh_all.1
  have hgh_mem : MemTorusBesovHolder χ ϱ (β + 1) (torusResonant χ ϱ g h) := hres_gh_all.2.1
  have hβ1 : 0 < β + 1 := by linarith
  have hg0 : 0 ≤ torusBesovNorm χ ϱ β g := torusBesovNorm_nonneg _ _ _ _
  have hh0 : 0 ≤ torusBesovNorm χ ϱ 1 h := torusBesovNorm_nonneg _ _ _ _
  let M_gh : ℝ := 3 * (2 : ℝ) ^ (2 * |β| + |(1 : ℝ)|) *
    torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ 1 h
  have hM_gh : 0 ≤ M_gh := by positivity
  have hG_sum : Summable (fun j : ℕ ↦ M_gh * (2 : ℝ) ^ (-(j : ℝ) * (β + 1))) :=
    (summable_two_rpow_neg_nat hβ1).mul_left M_gh
  let G : UnitAddTorus (Fin d) → ℂ := fun z ↦ ∑' j : ℕ, torusResShellFun χ ϱ j g h z
  have hG_cont : Continuous G :=
    continuous_tsum (fun j ↦ (hasFiniteFourierSupport_torusResShellFun hLP j g h).1) hG_sum
      fun j z ↦ norm_torusResShellFun_le hg hh1 j z
  have hG_coeff : ∀ k : Fin d → ℤ, mFourierCoeff G k = (torusResonant χ ϱ g h).val k := fun k ↦ by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hpt : ∀ z : UnitAddTorus (Fin d),
        mFourier (-k) z • G z = ∑' j : ℕ, mFourier (-k) z • torusResShellFun χ ϱ j g h z :=
      fun z ↦ by simp only [G, smul_eq_mul, ← tsum_mul_left]
    simp_rw [hpt]
    have hint : ∀ j : ℕ, Integrable (fun z : UnitAddTorus (Fin d) ↦
        mFourier (-k) z • torusResShellFun χ ϱ j g h z) volume := fun j ↦
      ((mFourier (-k)).continuous.smul (hasFiniteFourierSupport_torusResShellFun hLP j g h).1
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hns : Summable fun j : ℕ ↦
        ∫ z : UnitAddTorus (Fin d), ‖mFourier (-k) z • torusResShellFun χ ϱ j g h z‖ := by
      refine hG_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (M_gh * (2 : ℝ) ^ (-(j : ℝ) * (β + 1))))
        (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq
        (by rw [MeasureTheory.integral_const]; simp)
      dsimp only; rw [smul_eq_mul, norm_mul]
      have hmf : ‖mFourier (-k) z‖ = 1 := by
        obtain ⟨x, rfl⟩ := surjective_torusQuot z
        rw [mFourier_torusQuot, Circle.norm_coe]
      rw [hmf, one_mul]
      exact norm_torusResShellFun_le hg hh1 j z
    rw [← integral_tsum_of_summable_integral_norm hint hns]
    have hterm : ∀ j : ℕ,
        (∫ z : UnitAddTorus (Fin d), mFourier (-k) z • torusResShellFun χ ϱ j g h z) =
          ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            torusBlockMulHat χ ϱ i ((j : ℤ) - 1) g h k := fun j ↦ by
      rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        mFourierCoeff_torusResShellFun hLP]
    simp_rw [hterm]
    exact (hres_gh k).tsum_eq
  have hG_eq : G = torusContinuousRep χ ϱ (torusResonant χ ϱ g h) := by
    have hrep := hgh_mem.hasTorusContinuousRep hLP hβ1
    refine eq_of_continuous_of_mFourierCoeff_eq hG_cont hrep.1 fun k ↦ ?_
    have h2 := congr_arg (fun w : TorusDistribution d ↦ w.val k) hrep.2
    simp only [TorusDistribution.ofFun_val] at h2
    rw [hG_coeff k, h2]
  have hf_rep := hf.hasTorusContinuousRep hLP hα0
  have hprod_gh : torusProduct χ ϱ f (torusResonant χ ϱ g h) =
      TorusDistribution.ofFun (torusContinuousRep χ ϱ f * G) := by
    rw [hG_eq]
    exact torusProduct_eq_ofFun_of_pos hLP hα0 hβ1 hf hgh_mem
  have hF_bd : ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ z : UnitAddTorus (Fin d),
      ‖torusContinuousRep χ ϱ f z‖ ≤ M_f := by
    obtain ⟨M_f, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_rep.1.continuousOn
    exact ⟨max 0 M_f, le_max_left 0 _, fun z ↦ (hMf z (Set.mem_univ z)).trans (le_max_right 0 _)⟩
  obtain ⟨M_f, hMf0, hMf⟩ := hF_bd
  symm
  refine HasTorusCommutator.eq_torusCommutator fun k ↦ ?_
  have hshell_eq : ∀ j : ℕ, (torusCommutatorShell χ ϱ j f g h).val k =
      (∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h k) -
      mFourierCoeff (torusContinuousRep χ ϱ f * torusResShellFun χ ϱ j g h) k := fun j ↦ by
    rw [torusCommutatorShell_def]
    have hval_sum : (∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h -
          torusProduct χ ϱ f (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h))).val k =
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          ((torusBlockMulDist χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h).val k -
            (torusProduct χ ϱ f (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)).val k) := by
      simp [Finset.sum_apply]
    rw [hval_sum, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [torusBlockMulDist_val hLP]
    · have hexp : torusContinuousRep χ ϱ f * torusResShellFun χ ϱ j g h =
          fun z ↦ ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            torusContinuousRep χ ϱ f z *
              (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z) :=
        funext fun z ↦ by rw [Pi.mul_apply, torusResShellFun, Finset.mul_sum]
      rw [hexp, mFourierCoeff_finset_sum _
        (F := fun i z ↦ torusContinuousRep χ ϱ f z *
          (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z))
        fun i _ ↦ hf_rep.1.mul
          ((continuous_torusLPBlock χ ϱ i g).mul (continuous_torusLPBlock χ ϱ ((j : ℤ) - 1) h))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpi := torusProduct_eq_ofFun_of_pos hLP hα0 zero_lt_one hf
        ((isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h).memTorusBesovHolder hLP 1)
      rw [hpi, torusContinuousRep_torusBlockMulDist hLP, TorusDistribution.ofFun_val]
      rfl
  simp_rw [hshell_eq]
  have hsub2 : HasSum (fun j : ℕ ↦
      mFourierCoeff (torusContinuousRep χ ϱ f * torusResShellFun χ ϱ j g h) k)
      ((torusProduct χ ϱ f (torusResonant χ ϱ g h)).val k) := by
    rw [hprod_gh, TorusDistribution.ofFun_val,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hpt : ∀ z : UnitAddTorus (Fin d),
        mFourier (-k) z • (torusContinuousRep χ ϱ f * G) z =
          ∑' j : ℕ, mFourier (-k) z •
            (torusContinuousRep χ ϱ f * torusResShellFun χ ϱ j g h) z := fun z ↦ by
      simp only [Pi.mul_apply, G, smul_eq_mul, ← tsum_mul_left]
    simp_rw [hpt]
    have hint : ∀ j : ℕ, Integrable (fun z : UnitAddTorus (Fin d) ↦
        mFourier (-k) z • (torusContinuousRep χ ϱ f * torusResShellFun χ ϱ j g h) z) volume :=
      fun j ↦ ((mFourier (-k)).continuous.smul (hf_rep.1.mul
        (hasFiniteFourierSupport_torusResShellFun hLP j g h).1)
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hns : Summable fun j : ℕ ↦ ∫ z : UnitAddTorus (Fin d),
        ‖mFourier (-k) z • (torusContinuousRep χ ϱ f * torusResShellFun χ ϱ j g h) z‖ := by
      refine (hG_sum.mul_left M_f).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (M_f * (M_gh * (2 : ℝ) ^ (-(j : ℝ) * (β + 1)))))
        (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq
        (by rw [MeasureTheory.integral_const]; simp)
      dsimp only; rw [smul_eq_mul, Pi.mul_apply, norm_mul, norm_mul]
      have hmf : ‖mFourier (-k) z‖ = 1 := by
        obtain ⟨x, rfl⟩ := surjective_torusQuot z
        rw [mFourier_torusQuot, Circle.norm_coe]
      rw [hmf, one_mul]
      exact mul_le_mul (hMf z) (norm_torusResShellFun_le hg hh1 j z) (norm_nonneg _) hMf0
    have hts := integral_tsum_of_summable_integral_norm hint hns
    have hsum_int : Summable fun j : ℕ ↦
        ∫ z : UnitAddTorus (Fin d),
          mFourier (-k) z • (torusContinuousRep χ ϱ f * torusResShellFun χ ϱ j g h) z :=
      Summable.of_norm_bounded hns fun j ↦ norm_integral_le_integral_norm _
    rw [← hts]
    simpa only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] using hsum_int.hasSum
  simpa only [Submodule.coe_sub, Pi.sub_apply] using (hres_fgh k).sub hsub2

end ProductConsistencyAndSmoothCommutator

end ProbabilityTheory
