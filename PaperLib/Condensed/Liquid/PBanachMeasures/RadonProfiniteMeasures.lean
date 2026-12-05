module

public import PaperLib.Condensed.Liquid.PBanachMeasures.PBanachSummability
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.DiscreteQuotient

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.Separation.Regular

/-!
# Radon `p`-Liquid Measures on Profinite Spaces

This module develops finitely supported signed `p`-measures (`FinitePMassMeasure`), profinite
inverse-system `p`-liquid signed measures (`ProfinitePLiquidMeasure`) and `< q`-liquid measures
(`ProfiniteLtLiquidMeasure`) for `0 < p ≤ 1`, their `p`-Banach structures, pushforward
functoriality, exponent comparison, cofiltered convergence (`profinitePLiquidMeasure_limit`),
universal integration of continuous maps (`integrateContinuous`) into arbitrary `p`-Banach spaces
on compact Hausdorff totally disconnected spaces, and concrete witnesses on the Cantor space
`ℕ → Bool`, under standard Lean axioms.
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace PaperLib.Condensed.LiquidNuclear

universe u v w

/-! ### Section 1: Finitely supported signed `p`-measures (`FinitePMassMeasure`) -/

/-- Finitely supported real-valued signed `p`-measures on `I`, represented by `I →₀ ℝ` and
equipped with `p`-variation `μ ↦ ∑ i ∈ μ.toFinsupp.support, |μ i| ^ p`. -/
structure FinitePMassMeasure (I : Type u) (p : ℝ) where
  /-- Underlying finitely supported real-valued weight function. -/
  toFinsupp : I →₀ ℝ

namespace FinitePMassMeasure

section BasicAPI
variable {I : Type u} {J : Type v} {K : Type w} {p : ℝ}

instance instFunLike : FunLike (FinitePMassMeasure I p) I ℝ where
  coe μ := μ.toFinsupp
  coe_injective μ ν h := by cases μ; cases ν; congr; exact DFunLike.coe_injective h

@[simp] theorem toFinsupp_apply (μ : FinitePMassMeasure I p) (i : I) : μ.toFinsupp i = μ i := by
  rfl

@[ext] theorem ext {μ ν : FinitePMassMeasure I p} (h : ∀ i, μ i = ν i) : μ = ν :=
  DFunLike.ext μ ν h

theorem toFinsupp_injective : Function.Injective (@toFinsupp I p) := by
  intro μ ν h; cases μ; cases ν; congr

noncomputable instance instAddCommGroup : AddCommGroup (FinitePMassMeasure I p) where
  zero := ⟨0⟩
  add μ ν := ⟨μ.toFinsupp + ν.toFinsupp⟩
  neg μ := ⟨-μ.toFinsupp⟩
  sub μ ν := ⟨μ.toFinsupp - ν.toFinsupp⟩
  nsmul n μ := ⟨n • μ.toFinsupp⟩
  zsmul n μ := ⟨n • μ.toFinsupp⟩
  add_assoc _ _ _ := toFinsupp_injective (add_assoc _ _ _)
  zero_add _ := toFinsupp_injective (zero_add _)
  add_zero _ := toFinsupp_injective (add_zero _)
  add_comm _ _ := toFinsupp_injective (add_comm _ _)
  sub_eq_add_neg _ _ := toFinsupp_injective (sub_eq_add_neg _ _)
  neg_add_cancel _ := toFinsupp_injective (neg_add_cancel _)
  nsmul_zero _ := toFinsupp_injective (zero_nsmul _)
  nsmul_succ n _ := toFinsupp_injective (succ_nsmul _ n)
  zsmul_zero' _ := toFinsupp_injective (zero_zsmul _)
  zsmul_succ' n a := toFinsupp_injective (by
    change ((n + 1 : ℕ) : ℤ) • a.toFinsupp = (n : ℤ) • a.toFinsupp + a.toFinsupp
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := toFinsupp_injective (negSucc_zsmul a.toFinsupp n)

noncomputable instance instModule : Module ℝ (FinitePMassMeasure I p) where
  smul c μ := ⟨c • μ.toFinsupp⟩
  one_smul _ := toFinsupp_injective (one_smul ℝ _)
  mul_smul c d _ := toFinsupp_injective (mul_smul c d _)
  smul_zero c := toFinsupp_injective (smul_zero c)
  smul_add c _ _ := toFinsupp_injective (smul_add c _ _)
  add_smul c d _ := toFinsupp_injective (add_smul c d _)
  zero_smul _ := toFinsupp_injective (zero_smul ℝ _)

@[simp] theorem coe_zero (i : I) : (0 : FinitePMassMeasure I p) i = 0 := by
  change (0 : I →₀ ℝ) i = 0; simp

@[simp] theorem coe_add (μ ν : FinitePMassMeasure I p) (i : I) : (μ + ν) i = μ i + ν i := by
  change (μ.toFinsupp + ν.toFinsupp) i = μ i + ν i; simp

@[simp] theorem coe_neg (μ : FinitePMassMeasure I p) (i : I) : (-μ) i = -μ i := by
  change (-μ.toFinsupp) i = -μ i; simp

@[simp] theorem coe_sub (μ ν : FinitePMassMeasure I p) (i : I) : (μ - ν) i = μ i - ν i := by
  change (μ.toFinsupp - ν.toFinsupp) i = μ i - ν i; simp

@[simp] theorem coe_smul (c : ℝ) (μ : FinitePMassMeasure I p) (i : I) : (c • μ) i = c * μ i := by
  change (c • μ.toFinsupp) i = c * μ i; simp

@[simp] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → FinitePMassMeasure I p) (i : I) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Dirac point mass at `i : I`. -/
noncomputable def dirac (i : I) : FinitePMassMeasure I p := ⟨Finsupp.single i 1⟩

@[simp] theorem dirac_apply [DecidableEq I] (i j : I) :
    (dirac i : FinitePMassMeasure I p) j = if i = j then 1 else 0 := by
  change Finsupp.single i (1 : ℝ) j = _; exact Finsupp.single_apply

theorem dirac_apply_self (i : I) : (dirac i : FinitePMassMeasure I p) i = 1 := by
  change Finsupp.single i (1 : ℝ) i = 1; exact Finsupp.single_eq_same

theorem dirac_apply_of_ne {i j : I} (h : i ≠ j) : (dirac i : FinitePMassMeasure I p) j = 0 := by
  change Finsupp.single i (1 : ℝ) j = 0; exact Finsupp.single_eq_of_ne h.symm

/-- Decomposition of a finitely supported signed measure into Dirac point masses. -/
theorem eq_sum_dirac (μ : FinitePMassMeasure I p) :
    μ = ∑ i ∈ μ.toFinsupp.support, μ i • dirac i := by
  classical
  ext j
  rw [coe_sum]
  by_cases hj : j ∈ μ.toFinsupp.support
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [dirac_apply_of_ne hkj]) (absurd hj)]; simp
  · rw [← toFinsupp_apply, Finsupp.notMem_support_iff.mp hj]
    exact (Finset.sum_eq_zero fun k hk ↦ by
      simp [dirac_apply_of_ne (fun h : k = j ↦ hj (h ▸ hk))]).symm

/-- The `p`-variation `∑ i ∈ μ.toFinsupp.support, |μ i| ^ p`. -/
noncomputable def pVariation (μ : FinitePMassMeasure I p) : ℝ :=
  μ.toFinsupp.sum (fun _ c ↦ |c| ^ p)

theorem pVariation_def (μ : FinitePMassMeasure I p) :
    μ.pVariation = μ.toFinsupp.sum (fun _ c ↦ |c| ^ p) := by rfl

private lemma pVariation_eq_sum_of_support_subset {p : ℝ} (hp₀ : 0 < p)
    (μ : FinitePMassMeasure I p) {s : Finset I} (hs : μ.toFinsupp.support ⊆ s) :
    μ.pVariation = ∑ i ∈ s, |μ i| ^ p :=
  Finset.sum_subset hs fun _ _ hi ↦ by
    dsimp only; rw [Finsupp.notMem_support_iff.mp hi, abs_zero, Real.zero_rpow hp₀.ne']

/-- On a finite index type, `μ.pVariation = ∑ i, |μ i| ^ p` for `0 < p`. -/
theorem pVariation_eq_sum_fintype [Fintype I] {p : ℝ} (hp₀ : 0 < p)
    (μ : FinitePMassMeasure I p) : μ.pVariation = ∑ i : I, |μ i| ^ p :=
  pVariation_eq_sum_of_support_subset hp₀ μ (Finset.subset_univ _)

@[simp] theorem pVariation_zero : (0 : FinitePMassMeasure I p).pVariation = 0 := by
  change (0 : I →₀ ℝ).sum (fun _ c ↦ |c| ^ p) = 0; exact Finsupp.sum_zero_index

@[simp] theorem pVariation_dirac (i : I) : (dirac i : FinitePMassMeasure I p).pVariation = 1 := by
  change ∑ a ∈ (Finsupp.single i (1 : ℝ)).support, |(Finsupp.single i (1 : ℝ)) a| ^ p = 1
  rw [Finsupp.support_single i one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
    abs_one, Real.one_rpow]

theorem pVariation_nonneg (μ : FinitePMassMeasure I p) : 0 ≤ μ.pVariation :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

@[simp] theorem pVariation_neg (μ : FinitePMassMeasure I p) : (-μ).pVariation = μ.pVariation := by
  change ∑ i ∈ (-μ.toFinsupp).support, |(-μ.toFinsupp) i| ^ p = _
  rw [Finsupp.support_neg]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finsupp.coe_neg, Pi.neg_apply, abs_neg]

@[simp] theorem pVariation_smul {p : ℝ} (hp₀ : 0 < p) (c : ℝ) (μ : FinitePMassMeasure I p) :
    (c • μ).pVariation = |c| ^ p * μ.pVariation := by
  by_cases hc : c = 0
  · subst hc; simp [Real.zero_rpow hp₀.ne']
  · rw [pVariation_eq_sum_of_support_subset hp₀ (c • μ) (fun _ hi ↦ Finsupp.support_smul hi),
      pVariation_def, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [coe_smul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (μ i))]; rfl

@[simp] theorem pVariation_eq_zero {μ : FinitePMassMeasure I p} : μ.pVariation = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ pVariation_zero⟩
  rw [pVariation_def, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p] at h
  ext i
  rw [coe_zero]
  by_contra hi
  have hpos : 0 < |μ.toFinsupp i| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hi) p
  linarith [h i (Finsupp.mem_support_iff.mpr hi)]

/-- Coordinate `p`-variation bound: `|μ i| ^ p ≤ μ.pVariation` for `0 < p`. -/
theorem abs_rpow_le_pVariation {p : ℝ} (hp₀ : 0 < p) (μ : FinitePMassMeasure I p) (i : I) :
    |μ i| ^ p ≤ μ.pVariation := by
  by_cases hi : i ∈ μ.toFinsupp.support
  · exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (μ j)) p) hi
  · rw [← toFinsupp_apply, Finsupp.notMem_support_iff.mp hi, abs_zero, Real.zero_rpow hp₀.ne']
    exact μ.pVariation_nonneg

/-- Subadditivity of `p`-variation for `0 < p ≤ 1`. -/
theorem pVariation_add_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (μ ν : FinitePMassMeasure I p) : (μ + ν).pVariation ≤ μ.pVariation + ν.pVariation := by
  classical
  rw [pVariation_eq_sum_of_support_subset hp₀ (μ + ν)
        (Finsupp.support_add (g₁ := μ.toFinsupp) (g₂ := ν.toFinsupp)),
    pVariation_eq_sum_of_support_subset hp₀ μ Finset.subset_union_left,
    pVariation_eq_sum_of_support_subset hp₀ ν Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (Real.rpow_le_rpow (abs_nonneg _)
    (abs_add_le (μ i) (ν i)) hp₀.le).trans
    (rpow_add_le_add_rpow_of_pos_le_one (abs_nonneg _) (abs_nonneg _) hp₀ hp₁)

/-- Quasi-subadditivity of `p`-variation for any `0 < p`. -/
theorem pVariation_add_le_two_rpow {p : ℝ} (hp₀ : 0 < p) (μ ν : FinitePMassMeasure I p) :
    (μ + ν).pVariation ≤ 2 ^ p * (μ.pVariation + ν.pVariation) := by
  classical
  rw [pVariation_eq_sum_of_support_subset hp₀ (μ + ν)
        (Finsupp.support_add (g₁ := μ.toFinsupp) (g₂ := ν.toFinsupp)),
    pVariation_eq_sum_of_support_subset hp₀ μ Finset.subset_union_left,
    pVariation_eq_sum_of_support_subset hp₀ ν Finset.subset_union_right,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmax : |μ i + ν i| ≤ 2 * max |μ i| |ν i| := by
    linarith [abs_add_le (μ i) (ν i), le_max_left |μ i| |ν i|, le_max_right |μ i| |ν i|]
  have hpow : |μ i + ν i| ^ p ≤ 2 ^ p * (max |μ i| |ν i|) ^ p := by
    rw [← Real.mul_rpow (by positivity) (le_max_of_le_left (abs_nonneg (μ i)))]
    exact Real.rpow_le_rpow (abs_nonneg _) hmax hp₀.le
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total |μ i| |ν i| with hle | hle
  · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg (μ i)) p]
  · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg (ν i)) p]

/-- Finite-sum subadditivity of `p`-variation for `0 < p ≤ 1`. -/
theorem pVariation_sum_le {ι : Type*} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (s : Finset ι) (f : ι → FinitePMassMeasure I p) :
    (∑ k ∈ s, f k).pVariation ≤ ∑ k ∈ s, (f k).pVariation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pVariation_add_le hp₀ hp₁ _ _).trans (add_le_add le_rfl ih)
end BasicAPI

section PNormAndComplete
/-- Canonical `p`-norm on `FinitePMassMeasure I p` for `0 < p ≤ 1`. -/
@[expose] noncomputable def pNorm (I : Type u) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    PNorm ℝ (FinitePMassMeasure I p) p where
  toFun := pVariation
  map_zero' := pVariation_zero
  add_le' := pVariation_add_le hp₀ hp₁
  smul' c μ := by rw [Real.norm_eq_abs]; exact pVariation_smul hp₀ c μ
  eq_zero_of_map_eq_zero' _ h := pVariation_eq_zero.mp h

@[simp] theorem pNorm_apply (I : Type u) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (μ : FinitePMassMeasure I p) : FinitePMassMeasure.pNorm I hp₀ hp₁ μ = μ.pVariation := rfl

/-- Completeness of `FinitePMassMeasure I p` for finite index types `I` and `0 < p ≤ 1`. -/
theorem completeSpace {I : Type u} [Finite I] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    @CompleteSpace (FinitePMassMeasure I p)
      (FinitePMassMeasure.pNorm I hp₀ hp₁).toUniformSpace := by
  let _ : Fintype I := Fintype.ofFinite I
  let m := (FinitePMassMeasure.pNorm I hp₀ hp₁).toMetricSpace
  refine @Metric.complete_of_cauchySeq_tendsto (FinitePMassMeasure I p)
    m.toPseudoMetricSpace fun F hF ↦ ?_
  have hcoord : ∀ i : I, CauchySeq (fun n : ℕ ↦ F n i) := fun i ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ ℕ m.toPseudoMetricSpace _ _ F).mp hF (ε ^ p)
        (Real.rpow_pos_of_pos hε p)
      exact ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ (Real.rpow_lt_rpow_iff (abs_nonneg _) hε.le hp₀).mp
        ((abs_rpow_le_pVariation hp₀ (F m₁ - F n₁) i).trans_lt (hN m₁ hm₁ n₁ hn₁))⟩
  choose c hc using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
  let μ : FinitePMassMeasure I p := ∑ i : I, c i • dirac i
  have hμ : ∀ i : I, μ i = c i := fun i ↦ by
    classical
    dsimp [μ]
    rw [coe_sum, Finset.sum_eq_single i (fun k _ hki ↦ by simp [dirac_apply_of_ne hki])
      (absurd (Finset.mem_univ i))]; simp
  refine ⟨μ, (@Metric.tendsto_atTop (FinitePMassMeasure I p) ℕ m.toPseudoMetricSpace).mpr
    fun ε hε ↦ ?_⟩
  have hpt : ∀ i : I, Tendsto (fun n : ℕ ↦ |F n i - c i| ^ p) atTop (𝓝 0) := fun i ↦ by
    rw [← show |(0 : ℝ)| ^ p = 0 by simp [Real.zero_rpow hp₀.ne']]
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr hp₀.le).continuousAt.tendsto.comp
      (by simpa [sub_self] using (hc i).sub (tendsto_const_nhds (x := c i)))
  have hsum : ∀ s : Finset I, Tendsto (fun n : ℕ ↦ ∑ i ∈ s, |F n i - c i| ^ p) atTop (𝓝 0) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simpa [Finset.sum_insert ha] using (hpt a).add ih
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsum Finset.univ) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  change (F n - μ).pVariation < ε
  rw [pVariation_eq_sum_fintype hp₀, show (∑ i : I, |(F n - μ) i| ^ p) = ∑ i : I, |F n i - c i| ^ p
    from Finset.sum_congr rfl fun i _ ↦ by rw [coe_sub, hμ]]
  simpa [Real.dist_eq, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg (abs_nonneg (F n i - c i)) p)] using hN n hn

/-- For finite `I` and `0 < p ≤ 1`, `FinitePMassMeasure I p` is a `p`-Banach space over `ℝ`. -/
@[expose] noncomputable def pBanachSpace (I : Type u) [Fintype I] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) : PBanachSpace.{0, u} ℝ p :=
  { Carrier := FinitePMassMeasure I p, pNorm := FinitePMassMeasure.pNorm I hp₀ hp₁,
    hp_pos := hp₀, hp_le := hp₁, complete := FinitePMassMeasure.completeSpace hp₀ hp₁ }

@[simp] theorem pBanachSpace_pNorm_apply (I : Type u) [Fintype I] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (μ : FinitePMassMeasure I p) :
    (FinitePMassMeasure.pBanachSpace I hp₀ hp₁).pNorm μ = μ.pVariation := rfl
end PNormAndComplete

section FunctorialityAndComparison
variable {I : Type u} {J : Type v} {K : Type w} {p : ℝ}

/-- Pushforward of finitely supported signed `p`-measures along `f : I → J`. -/
noncomputable def map (f : I → J) : FinitePMassMeasure I p →ₗ[ℝ] FinitePMassMeasure J p where
  toFun μ := ⟨Finsupp.mapDomain f μ.toFinsupp⟩
  map_add' _ _ := toFinsupp_injective Finsupp.mapDomain_add
  map_smul' c μ := toFinsupp_injective (Finsupp.mapDomain_smul c μ.toFinsupp)

@[simp] theorem map_dirac (f : I → J) (i : I) :
    map f (dirac i : FinitePMassMeasure I p) = dirac (f i) :=
  toFinsupp_injective Finsupp.mapDomain_single

@[simp] theorem map_id :
    map (id : I → I) = (LinearMap.id : FinitePMassMeasure I p →ₗ[ℝ] FinitePMassMeasure I p) :=
  LinearMap.ext fun _ ↦ toFinsupp_injective Finsupp.mapDomain_id

theorem map_comp (g : J → K) (f : I → J) :
    (map g : FinitePMassMeasure J p →ₗ[ℝ] FinitePMassMeasure K p).comp (map f) = map (g ∘ f) :=
  LinearMap.ext fun _ ↦ toFinsupp_injective Finsupp.mapDomain_comp.symm

theorem map_map (g : J → K) (f : I → J) (μ : FinitePMassMeasure I p) :
    map g (map f μ) = map (g ∘ f) μ := LinearMap.congr_fun (map_comp g f) μ

/-- Contraction of `p`-variation under pushforward for `0 < p ≤ 1`. -/
theorem pVariation_map_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (f : I → J) (μ : FinitePMassMeasure I p) : (map f μ).pVariation ≤ μ.pVariation := by
  conv_lhs => rw [eq_sum_dirac μ]
  rw [map_sum]
  exact (pVariation_sum_le hp₀ hp₁ _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.map_smul, map_dirac, pVariation_smul hp₀, pVariation_dirac, mul_one]; rfl)

/-- Exponent change map `FinitePMassMeasure I p' →ₗ[ℝ] FinitePMassMeasure I p`. -/
@[expose] def castExponent (I : Type u) (p p' : ℝ) :
    FinitePMassMeasure I p' →ₗ[ℝ] FinitePMassMeasure I p where
  toFun μ := ⟨μ.toFinsupp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem castExponent_apply (I : Type u) (p p' : ℝ) (μ : FinitePMassMeasure I p') (i : I) :
    castExponent I p p' μ i = μ i := rfl

@[simp] theorem castExponent_self (I : Type u) (p : ℝ) (μ : FinitePMassMeasure I p) :
    castExponent I p p μ = μ := rfl

@[simp] theorem castExponent_castExponent (I : Type u) (p₁ p₂ p₃ : ℝ)
    (μ : FinitePMassMeasure I p₃) :
    castExponent I p₁ p₂ (castExponent I p₂ p₃ μ) = castExponent I p₁ p₃ μ := rfl

@[simp] theorem castExponent_dirac (I : Type u) (p p' : ℝ) (i : I) :
    castExponent I p p' (dirac i) = dirac i := by rfl

theorem map_castExponent (f : I → J) (p p' : ℝ) (μ : FinitePMassMeasure I p') :
    map f (castExponent I p p' μ) = castExponent J p p' (map f μ) := by rfl

/-- Monotonicity of `p`-variation under increasing exponent `0 < p' ≤ p`. -/
theorem pVariation_castExponent_le {p' p : ℝ} (hp'₀ : 0 < p') (hp'p : p' ≤ p)
    (μ : FinitePMassMeasure I p') :
    (castExponent I p p' μ).pVariation ≤ μ.pVariation ^ (p / p') := by
  have hp₀ : 0 < p := hp'₀.trans_le hp'p
  have h1 := sum_rpow_rpow_inv_le_of_le μ.toFinsupp.support (fun i ↦ |μ i|)
    (fun _ _ ↦ abs_nonneg _) hp'₀ hp'p
  have hq_nn : 0 ≤ ∑ i ∈ μ.toFinsupp.support, |μ i| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hp_nn : 0 ≤ ∑ i ∈ μ.toFinsupp.support, |μ i| ^ p' :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p'
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hq_nn (1 / p)) h1 hp₀.le
  rwa [← Real.rpow_mul hq_nn, one_div_mul_cancel hp₀.ne', Real.rpow_one,
    ← Real.rpow_mul hp_nn, one_div_mul_eq_div] at h2

/-- Unit-ball exponent monotonicity: `(castExponent I p p' μ).pVariation ≤ μ.pVariation`. -/
theorem pVariation_castExponent_le_self {p' p : ℝ} (hp'₀ : 0 < p') (hp'p : p' ≤ p)
    {μ : FinitePMassMeasure I p'} (hμ : μ.pVariation ≤ 1) :
    (castExponent I p p' μ).pVariation ≤ μ.pVariation :=
  (pVariation_castExponent_le hp'₀ hp'p μ).trans
    (Real.rpow_le_self_of_le_one μ.pVariation_nonneg hμ ((one_le_div hp'₀).mpr hp'p))

/-- Finite-cardinality Hölder bound between `p'`-variation and `p`-variation for `0 < p' ≤ p`. -/
theorem pVariation_le_card_mul_rpow [Fintype I] {p' p : ℝ} (hp'₀ : 0 < p') (hp'p : p' ≤ p)
    (μ : FinitePMassMeasure I p') :
    μ.pVariation ≤
      (Fintype.card I : ℝ) ^ (1 - p' / p) * (castExponent I p p' μ).pVariation ^ (p' / p) := by
  have hp₀ : 0 < p := hp'₀.trans_le hp'p
  rcases eq_or_lt_of_le hp'p with rfl | hlt
  · rw [div_self hp'₀.ne', sub_self, Real.rpow_zero, Real.rpow_one, one_mul, castExponent_self]
  · let q : ℝ := p / p'; let r : ℝ := p / (p - p')
    have hconj : q.HolderConjugate r := Real.holderConjugate_iff.mpr
      ⟨(one_lt_div hp'₀).mpr hlt, by
        dsimp [q, r]; field_simp [hp₀.ne', hp'₀.ne', (sub_pos.mpr hlt).ne']; ring⟩
    rw [pVariation_eq_sum_fintype hp'₀, pVariation_eq_sum_fintype hp₀]
    have hpow_q : ∑ i : I, (|(|μ i| ^ p')| ^ q) = ∑ i : I, |μ i| ^ p :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (μ i)) p'),
          ← Real.rpow_mul (abs_nonneg (μ i))]; dsimp [q]; rw [mul_div_cancel₀ p hp'₀.ne']
    have hpow_r : (∑ _i : I, |(1 : ℝ)| ^ r) = (Fintype.card I : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    calc
      ∑ i : I, |μ i| ^ p' = ∑ i : I, |μ i| ^ p' * 1 := by simp
      _ ≤ (∑ i : I, |(|μ i| ^ p')| ^ q) ^ (1 / q) * (∑ _i : I, |(1 : ℝ)| ^ r) ^ (1 / r) :=
            Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ |μ i| ^ p') (fun _ ↦ 1) hconj
      _ = (Fintype.card I : ℝ) ^ (1 - p' / p) * (∑ i : I, |(castExponent I p p' μ) i| ^ p) ^
            (p' / p) := by
            rw [hpow_q, hpow_r, show 1 / q = p' / p by dsimp [q]; rw [one_div_div],
              show 1 / r = 1 - p' / p by dsimp [r]; field_simp [hp₀.ne'], mul_comm]; rfl
end FunctorialityAndComparison

section Integration
variable {I : Type u} {J : Type v} {V : Type w} [AddCommGroup V] [Module ℝ V] {p : ℝ}

/-- Universal linear integration of `φ : I → V` against finitely supported signed measures. -/
noncomputable def integrate (φ : I → V) : FinitePMassMeasure I p →ₗ[ℝ] V where
  toFun μ := μ.toFinsupp.sum (fun i c ↦ c • φ i)
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' c μ := by
    change (c • μ.toFinsupp).sum (fun i a ↦ a • φ i) = c • μ.toFinsupp.sum (fun i a ↦ a • φ i)
    rw [Finsupp.sum_smul_index' (g := μ.toFinsupp) (h := fun i a ↦ a • φ i)
      (fun _ ↦ zero_smul ℝ _), Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul c (μ i) (φ i)

theorem integrate_def (φ : I → V) (μ : FinitePMassMeasure I p) :
    integrate φ μ = μ.toFinsupp.sum (fun i c ↦ c • φ i) := by rfl

@[simp] theorem integrate_dirac (φ : I → V) (i : I) :
    integrate φ (dirac i : FinitePMassMeasure I p) = φ i := by
  change (Finsupp.single i (1 : ℝ)).sum (fun j c ↦ c • φ j) = φ i
  rw [Finsupp.sum_single_index (h := fun j c ↦ c • φ j) (zero_smul ℝ _), one_smul]

theorem integrate_map (f : I → J) (φ : J → V) (μ : FinitePMassMeasure I p) :
    integrate φ (map f μ) = integrate (φ ∘ f) μ := by
  conv_lhs => rw [eq_sum_dirac μ]
  conv_rhs => rw [eq_sum_dirac μ]
  simp [map_sum]

theorem integrate_sub_fun (φ₁ φ₂ : I → V) (μ : FinitePMassMeasure I p) :
    integrate (φ₁ - φ₂) μ = integrate φ₁ μ - integrate φ₂ μ := by
  conv_lhs => rw [eq_sum_dirac μ]
  conv_rhs => rw [eq_sum_dirac μ]
  simp [map_sum, smul_sub, Finset.sum_sub_distrib]

/-- `p`-norm bound for integration against a finitely supported signed measure. -/
theorem pNorm_integrate_le (q : PNorm ℝ V p) (φ : I → V) {C : ℝ}
    (hC : ∀ i, q (φ i) ≤ C) (μ : FinitePMassMeasure I p) :
    q (integrate φ μ) ≤ C * μ.pVariation := by
  rw [integrate_def, Finsupp.sum, pVariation_def, Finsupp.sum, Finset.mul_sum]
  refine (pNorm_sum_le q _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [pNorm_smul, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC i) (Real.rpow_nonneg (abs_nonneg _) p)

/-- Universal property of `FinitePMassMeasure.integrate`. -/
theorem integrate_unique (φ : I → V) (L : FinitePMassMeasure I p →ₗ[ℝ] V)
    (hL : ∀ i, L (dirac i) = φ i) : L = integrate φ := by
  ext μ
  conv_lhs => rw [eq_sum_dirac μ]
  conv_rhs => rw [eq_sum_dirac μ]
  simp [map_sum, hL]
end Integration

end FinitePMassMeasure

/-! ### Section 2: Profinite inverse-system `p`-liquid signed measures -/

/-- A profinite inverse-system `p`-liquid signed measure on `S` is a compatible family of finitely
supported signed `p`-measures over `DiscreteQuotient S` with uniformly bounded `p`-variation. -/
structure ProfinitePLiquidMeasure (S : Type u) [TopologicalSpace S] (p : ℝ) where
  /-- Projected finite signed `p`-measure on each discrete quotient `Q` of `S`. -/
  projMeasure : (Q : DiscreteQuotient S) → FinitePMassMeasure Q p
  /-- Compatibility with refinement projections `DiscreteQuotient.ofLE`. -/
  compat : ∀ {A B : DiscreteQuotient S} (h : A ≤ B),
    FinitePMassMeasure.map (DiscreteQuotient.ofLE h) (projMeasure A) = projMeasure B
  /-- Uniform upper bound on the `p`-variations over all discrete quotients. -/
  bdd : BddAbove (Set.range fun Q : DiscreteQuotient S ↦ (projMeasure Q).pVariation)

namespace ProfinitePLiquidMeasure

section BasicAPI
variable {S : Type u} [TopologicalSpace S] {p : ℝ}

@[ext] theorem ext {μ ν : ProfinitePLiquidMeasure S p}
    (h : ∀ Q : DiscreteQuotient S, μ.projMeasure Q = ν.projMeasure Q) : μ = ν := by
  cases μ; cases ν; congr; exact funext h

/-- Total `p`-variation `⨆ Q : DiscreteQuotient S, (μ.projMeasure Q).pVariation`. -/
@[expose] noncomputable def totalPVariation (μ : ProfinitePLiquidMeasure S p) : ℝ :=
  ⨆ Q : DiscreteQuotient S, (μ.projMeasure Q).pVariation

/-- Construct a `ProfinitePLiquidMeasure` from a uniformly bounded compatible family. -/
@[expose] def ofCompat (ν : (Q : DiscreteQuotient S) → FinitePMassMeasure Q p)
    (hcompat : ∀ {A B : DiscreteQuotient S} (h : A ≤ B),
      FinitePMassMeasure.map (DiscreteQuotient.ofLE h) (ν A) = ν B)
    {C : ℝ} (hC : ∀ Q : DiscreteQuotient S, (ν Q).pVariation ≤ C) :
    ProfinitePLiquidMeasure S p where
  projMeasure := ν
  compat := hcompat
  bdd := ⟨C, Set.forall_mem_range.mpr hC⟩

@[simp] theorem ofCompat_projMeasure (ν : (Q : DiscreteQuotient S) → FinitePMassMeasure Q p)
    (hcompat : ∀ {A B : DiscreteQuotient S} (h : A ≤ B),
      FinitePMassMeasure.map (DiscreteQuotient.ofLE h) (ν A) = ν B)
    {C : ℝ} (hC : ∀ Q : DiscreteQuotient S, (ν Q).pVariation ≤ C) (Q : DiscreteQuotient S) :
    (ofCompat ν hcompat hC).projMeasure Q = ν Q := rfl

theorem pVariation_projMeasure_le_totalPVariation (μ : ProfinitePLiquidMeasure S p)
    (Q : DiscreteQuotient S) : (μ.projMeasure Q).pVariation ≤ μ.totalPVariation :=
  le_ciSup μ.bdd Q

theorem totalPVariation_le_iff (μ : ProfinitePLiquidMeasure S p) {C : ℝ} :
    μ.totalPVariation ≤ C ↔ ∀ Q : DiscreteQuotient S, (μ.projMeasure Q).pVariation ≤ C := by
  have _ : Nonempty (DiscreteQuotient S) := ⟨⊤⟩
  exact ciSup_le_iff μ.bdd

theorem totalPVariation_nonneg (μ : ProfinitePLiquidMeasure S p) : 0 ≤ μ.totalPVariation :=
  ((μ.projMeasure ⊤).pVariation_nonneg).trans (μ.pVariation_projMeasure_le_totalPVariation ⊤)

/-- Antitonicity of projected `p`-variation under discrete-quotient refinement for `0 < p ≤ 1`. -/
theorem pVariation_projMeasure_antitone {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (μ : ProfinitePLiquidMeasure S p) {A B : DiscreteQuotient S} (h : A ≤ B) :
    (μ.projMeasure B).pVariation ≤ (μ.projMeasure A).pVariation := by
  rw [← μ.compat h]
  exact FinitePMassMeasure.pVariation_map_le hp₀ hp₁ (DiscreteQuotient.ofLE h) (μ.projMeasure A)

/-- Dirac point mass at `x : S`. -/
noncomputable def dirac (x : S) : ProfinitePLiquidMeasure S p :=
  ofCompat (fun Q ↦ FinitePMassMeasure.dirac (Q.proj x))
    (fun h ↦ by rw [FinitePMassMeasure.map_dirac, DiscreteQuotient.ofLE_proj])
    (C := 1) (fun _ ↦ by simp)

@[simp] theorem dirac_projMeasure (x : S) (Q : DiscreteQuotient S) :
    (dirac x : ProfinitePLiquidMeasure S p).projMeasure Q =
      FinitePMassMeasure.dirac (Q.proj x) := by rfl

@[simp] theorem totalPVariation_dirac (x : S) :
    (dirac x : ProfinitePLiquidMeasure S p).totalPVariation = 1 :=
  le_antisymm ((totalPVariation_le_iff (dirac x : ProfinitePLiquidMeasure S p)).mpr fun _ ↦ by simp)
    (by simpa using
      (dirac x : ProfinitePLiquidMeasure S p).pVariation_projMeasure_le_totalPVariation ⊤)
end BasicAPI

section VectorSpace
variable {S : Type u} [TopologicalSpace S] {p : ℝ}

noncomputable instance instAddCommGroup [Fact (0 < p)] :
    AddCommGroup (ProfinitePLiquidMeasure S p) where
  zero := ofCompat (fun _ ↦ 0) (fun _ ↦ map_zero _) (C := 0) (fun _ ↦ by simp)
  neg μ := ofCompat (fun Q ↦ -(μ.projMeasure Q)) (fun h ↦ by rw [map_neg, μ.compat h])
    (C := μ.totalPVariation) (fun Q ↦ by
      rw [FinitePMassMeasure.pVariation_neg]; exact μ.pVariation_projMeasure_le_totalPVariation Q)
  add μ ν := ofCompat (fun Q ↦ μ.projMeasure Q + ν.projMeasure Q)
    (fun h ↦ by rw [map_add, μ.compat h, ν.compat h])
    (C := 2 ^ p * (μ.totalPVariation + ν.totalPVariation))
    (fun Q ↦ (FinitePMassMeasure.pVariation_add_le_two_rpow Fact.out _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (μ.pVariation_projMeasure_le_totalPVariation Q)
        (ν.pVariation_projMeasure_le_totalPVariation Q)) (by positivity)))
  sub μ ν := ofCompat (fun Q ↦ μ.projMeasure Q - ν.projMeasure Q)
    (fun h ↦ by rw [map_sub, μ.compat h, ν.compat h])
    (C := 2 ^ p * (μ.totalPVariation + ν.totalPVariation)) (fun Q ↦ by
      rw [sub_eq_add_neg]
      have h := FinitePMassMeasure.pVariation_add_le_two_rpow (Fact.out : 0 < p)
        (μ.projMeasure Q) (-(ν.projMeasure Q))
      rw [FinitePMassMeasure.pVariation_neg] at h
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
        (μ.pVariation_projMeasure_le_totalPVariation Q)
        (ν.pVariation_projMeasure_le_totalPVariation Q)) (by positivity)))
  nsmul n μ := ofCompat (fun Q ↦ n • μ.projMeasure Q) (fun h ↦ by rw [map_nsmul, μ.compat h])
    (C := |(n : ℝ)| ^ p * μ.totalPVariation) (fun Q ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℝ n, FinitePMassMeasure.pVariation_smul Fact.out]
      exact mul_le_mul_of_nonneg_left (μ.pVariation_projMeasure_le_totalPVariation Q)
        (Real.rpow_nonneg (abs_nonneg _) p))
  zsmul n μ := ofCompat (fun Q ↦ n • μ.projMeasure Q) (fun h ↦ by rw [map_zsmul, μ.compat h])
    (C := |(n : ℝ)| ^ p * μ.totalPVariation) (fun Q ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ n, FinitePMassMeasure.pVariation_smul Fact.out]
      exact mul_le_mul_of_nonneg_left (μ.pVariation_projMeasure_le_totalPVariation Q)
        (Real.rpow_nonneg (abs_nonneg _) p))
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ n _ := ext fun _ ↦ succ_nsmul _ n
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n a := ext fun Q ↦ by
    change ((n + 1 : ℕ) : ℤ) • a.projMeasure Q = (n : ℤ) • a.projMeasure Q + a.projMeasure Q
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n a := ext fun Q ↦ negSucc_zsmul (a.projMeasure Q) n

noncomputable instance instModule [Fact (0 < p)] : Module ℝ (ProfinitePLiquidMeasure S p) where
  smul c μ := ofCompat (fun Q ↦ c • μ.projMeasure Q)
    (fun h ↦ by rw [LinearMap.map_smul, μ.compat h])
    (C := |c| ^ p * μ.totalPVariation) (fun Q ↦ by
      rw [FinitePMassMeasure.pVariation_smul Fact.out]
      exact mul_le_mul_of_nonneg_left (μ.pVariation_projMeasure_le_totalPVariation Q)
        (Real.rpow_nonneg (abs_nonneg c) p))
  one_smul _ := ext fun _ ↦ one_smul ℝ _
  mul_smul c d _ := ext fun _ ↦ mul_smul c d _
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c _ _ := ext fun _ ↦ smul_add c _ _
  add_smul c d _ := ext fun _ ↦ add_smul c d _
  zero_smul _ := ext fun _ ↦ zero_smul ℝ _

@[simp] theorem projMeasure_zero [Fact (0 < p)] (Q : DiscreteQuotient S) :
    (0 : ProfinitePLiquidMeasure S p).projMeasure Q = 0 := by rfl

@[simp] theorem projMeasure_neg [Fact (0 < p)] (μ : ProfinitePLiquidMeasure S p)
    (Q : DiscreteQuotient S) : (-μ).projMeasure Q = -(μ.projMeasure Q) := by rfl

@[simp] theorem projMeasure_add [Fact (0 < p)] (μ ν : ProfinitePLiquidMeasure S p)
    (Q : DiscreteQuotient S) : (μ + ν).projMeasure Q = μ.projMeasure Q + ν.projMeasure Q := by rfl

@[simp] theorem projMeasure_sub [Fact (0 < p)] (μ ν : ProfinitePLiquidMeasure S p)
    (Q : DiscreteQuotient S) : (μ - ν).projMeasure Q = μ.projMeasure Q - ν.projMeasure Q := by rfl

@[simp] theorem projMeasure_smul [Fact (0 < p)] (c : ℝ) (μ : ProfinitePLiquidMeasure S p)
    (Q : DiscreteQuotient S) : (c • μ).projMeasure Q = c • μ.projMeasure Q := by rfl

@[simp] theorem totalPVariation_zero [Fact (0 < p)] :
    (0 : ProfinitePLiquidMeasure S p).totalPVariation = 0 :=
  le_antisymm ((totalPVariation_le_iff 0).mpr fun _ ↦ by simp) (totalPVariation_nonneg 0)

@[simp] theorem totalPVariation_neg [Fact (0 < p)] (μ : ProfinitePLiquidMeasure S p) :
    (-μ).totalPVariation = μ.totalPVariation := by
  simp only [totalPVariation, projMeasure_neg, FinitePMassMeasure.pVariation_neg]

@[simp] theorem totalPVariation_eq_zero [Fact (0 < p)] {μ : ProfinitePLiquidMeasure S p} :
    μ.totalPVariation = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ext fun Q ↦ ?_, fun h ↦ h ▸ totalPVariation_zero⟩
  rw [projMeasure_zero]
  exact FinitePMassMeasure.pVariation_eq_zero.mp (le_antisymm
    ((μ.pVariation_projMeasure_le_totalPVariation Q).trans_eq h)
      (μ.projMeasure Q).pVariation_nonneg)

@[simp] theorem totalPVariation_smul [Fact (0 < p)] (c : ℝ) (μ : ProfinitePLiquidMeasure S p) :
    (c • μ).totalPVariation = |c| ^ p * μ.totalPVariation := by
  have hp₀ : 0 < p := Fact.out
  by_cases hc : c = 0
  · subst hc; simp [Real.zero_rpow hp₀.ne']
  · refine le_antisymm ((totalPVariation_le_iff _).mpr fun Q ↦ by
        rw [projMeasure_smul, FinitePMassMeasure.pVariation_smul hp₀]
        exact mul_le_mul_of_nonneg_left (μ.pVariation_projMeasure_le_totalPVariation Q)
          (Real.rpow_nonneg (abs_nonneg c) p)) ?_
    have hc_pos : 0 < |c| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hc) p
    rw [← le_div_iff₀' hc_pos, totalPVariation_le_iff]
    intro Q
    rw [le_div_iff₀' hc_pos, ← FinitePMassMeasure.pVariation_smul hp₀, ← projMeasure_smul]
    exact (c • μ).pVariation_projMeasure_le_totalPVariation Q

/-- Subadditivity of total `p`-variation for `0 < p ≤ 1`. -/
theorem totalPVariation_add_le [Fact (0 < p)] (hp₁ : p ≤ 1)
    (μ ν : ProfinitePLiquidMeasure S p) :
    (μ + ν).totalPVariation ≤ μ.totalPVariation + ν.totalPVariation :=
  (totalPVariation_le_iff _).mpr fun Q ↦ by
    rw [projMeasure_add]
    exact (FinitePMassMeasure.pVariation_add_le Fact.out hp₁ _ _).trans
      (add_le_add (μ.pVariation_projMeasure_le_totalPVariation Q)
        (ν.pVariation_projMeasure_le_totalPVariation Q))
end VectorSpace

section PNormAndComplete
/-- Canonical `p`-norm on `ProfinitePLiquidMeasure S p` for `0 < p ≤ 1`. -/
@[expose] noncomputable def pNorm (S : Type u) [TopologicalSpace S] {p : ℝ}
    [Fact (0 < p)] (hp₁ : p ≤ 1) : PNorm ℝ (ProfinitePLiquidMeasure S p) p where
  toFun := totalPVariation
  map_zero' := totalPVariation_zero
  add_le' := totalPVariation_add_le hp₁
  smul' c μ := by rw [Real.norm_eq_abs]; exact totalPVariation_smul c μ
  eq_zero_of_map_eq_zero' _ h := totalPVariation_eq_zero.mp h

@[simp] theorem pNorm_apply (S : Type u) [TopologicalSpace S] {p : ℝ}
    [Fact (0 < p)] (hp₁ : p ≤ 1) (μ : ProfinitePLiquidMeasure S p) :
    ProfinitePLiquidMeasure.pNorm S hp₁ μ = μ.totalPVariation := rfl

/-- Completeness of `ProfinitePLiquidMeasure S p` on any compact space `S` for `0 < p ≤ 1`. -/
theorem completeSpace (S : Type u) [TopologicalSpace S] [CompactSpace S] {p : ℝ}
    [Fact (0 < p)] (hp₁ : p ≤ 1) :
    @CompleteSpace (ProfinitePLiquidMeasure S p)
      (ProfinitePLiquidMeasure.pNorm S hp₁).toUniformSpace := by
  have hp₀ : 0 < p := Fact.out
  let m := (ProfinitePLiquidMeasure.pNorm S hp₁).toMetricSpace
  refine @Metric.complete_of_cauchySeq_tendsto (ProfinitePLiquidMeasure S p)
    m.toPseudoMetricSpace fun F hF ↦ ?_
  have hQ_lim : ∀ Q : DiscreteQuotient S, ∃ ν : FinitePMassMeasure Q p,
      @Tendsto ℕ (FinitePMassMeasure Q p) (fun n ↦ (F n).projMeasure Q) atTop
        (@nhds (FinitePMassMeasure Q p)
          (FinitePMassMeasure.pNorm Q hp₀ hp₁).toUniformSpace.toTopologicalSpace ν) := fun Q ↦ by
    let mQ := (FinitePMassMeasure.pNorm Q hp₀ hp₁).toMetricSpace
    let _ : UniformSpace (FinitePMassMeasure Q p) := mQ.toUniformSpace
    let _ : CompleteSpace (FinitePMassMeasure Q p) := FinitePMassMeasure.completeSpace hp₀ hp₁
    refine cauchySeq_tendsto_of_complete
      ((@Metric.cauchySeq_iff _ ℕ mQ.toPseudoMetricSpace _ _ _).mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ ℕ m.toPseudoMetricSpace _ _ F).mp hF ε hε
    exact ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ ((F m₁ -
      F n₁).pVariation_projMeasure_le_totalPVariation Q).trans_lt
      (hN m₁ hm₁ n₁ hn₁)⟩
  choose ν hν_lim using hQ_lim
  have hν_compat : ∀ {A B : DiscreteQuotient S} (h : A ≤ B),
      FinitePMassMeasure.map (DiscreteQuotient.ofLE h) (ν A) = ν B := fun {A B} h ↦ by
    let mA := (FinitePMassMeasure.pNorm A hp₀ hp₁).toMetricSpace
    let _ : MetricSpace (FinitePMassMeasure B p) :=
      (FinitePMassMeasure.pNorm B hp₀ hp₁).toMetricSpace
    have hmap : Tendsto
        (fun n ↦ FinitePMassMeasure.map (DiscreteQuotient.ofLE h) ((F n).projMeasure A))
        atTop (𝓝 (FinitePMassMeasure.map (DiscreteQuotient.ofLE h) (ν A))) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := (@Metric.tendsto_atTop _ ℕ mA.toPseudoMetricSpace).mp (hν_lim A) ε hε
        exact ⟨N, fun n hn ↦ by
          change (FinitePMassMeasure.map (DiscreteQuotient.ofLE h) ((F n).projMeasure A) -
            FinitePMassMeasure.map (DiscreteQuotient.ofLE h) (ν A)).pVariation < ε
          rw [← map_sub]
          exact (FinitePMassMeasure.pVariation_map_le hp₀ hp₁ _ _).trans_lt (hN n hn)⟩
    rw [show (fun n ↦ FinitePMassMeasure.map (DiscreteQuotient.ofLE h) ((F n).projMeasure A)) =
      fun n ↦ (F n).projMeasure B from funext fun n ↦ (F n).compat h] at hmap
    exact tendsto_nhds_unique hmap (hν_lim B)
  obtain ⟨R, _, hR⟩ := @cauchySeq_bdd (ProfinitePLiquidMeasure S p) m.toPseudoMetricSpace F hF
  have hν_bdd : ∀ Q : DiscreteQuotient S, (ν Q).pVariation ≤ R + (F 0).totalPVariation := fun Q ↦ by
    let _ : TopologicalSpace (FinitePMassMeasure Q p) :=
      (FinitePMassMeasure.pNorm Q hp₀ hp₁).toUniformSpace.toTopologicalSpace
    refine le_of_tendsto
      ((FinitePMassMeasure.pNorm Q hp₀ hp₁).continuous.continuousAt.tendsto.comp (hν_lim Q))
      (Eventually.of_forall fun n ↦ ?_)
    have htri := @dist_triangle (ProfinitePLiquidMeasure S p) m.toPseudoMetricSpace (F n) (F 0) 0
    change (F n - 0).totalPVariation ≤
      @dist (ProfinitePLiquidMeasure S p) m.toDist (F n) (F 0) + (F 0 - 0).totalPVariation at htri
    rw [sub_zero, sub_zero] at htri
    exact ((F n).pVariation_projMeasure_le_totalPVariation Q).trans (by linarith [hR n 0])
  let μ : ProfinitePLiquidMeasure S p := ofCompat ν hν_compat hν_bdd
  refine ⟨μ, (@Metric.tendsto_atTop (ProfinitePLiquidMeasure S p) ℕ m.toPseudoMetricSpace).mpr
    fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ ℕ m.toPseudoMetricSpace _ _ F).mp hF
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ((totalPVariation_le_iff (F n - μ)).mpr fun Q ↦ ?_).trans_lt
    (half_lt_self hε)⟩
  let _ : MetricSpace (FinitePMassMeasure Q p) := (FinitePMassMeasure.pNorm Q hp₀ hp₁).toMetricSpace
  have hsub_cont : Continuous (fun z : FinitePMassMeasure Q p ↦
      ((F n).projMeasure Q - z).pVariation) :=
    Metric.continuous_iff.mpr fun z δ hδ ↦ ⟨δ, hδ, fun y hy ↦ by
      rw [Real.dist_eq]
      have htri := pNorm_abs_sub_le (FinitePMassMeasure.pNorm Q hp₀ hp₁)
        ((F n).projMeasure Q - y) ((F n).projMeasure Q - z)
      rw [show ((F n).projMeasure Q - y) - ((F n).projMeasure Q - z) = -(y - z) by abel,
        pNorm_neg] at htri
      exact htri.trans_lt hy⟩
  refine le_of_tendsto (hsub_cont.continuousAt.tendsto.comp (hν_lim Q))
    (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  dsimp only [Function.comp_apply]
  exact ((F n - F k).pVariation_projMeasure_le_totalPVariation Q).trans (hN n hn k hk).le

/-- For any compact space `S` and `0 < p ≤ 1`, `ProfinitePLiquidMeasure S p` is a `p`-Banach
space over `ℝ`. -/
@[expose] noncomputable def pBanachSpace (S : Type u) [TopologicalSpace S] [CompactSpace S]
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) : PBanachSpace.{0, u} ℝ p :=
  let _ : Fact (0 < p) := ⟨hp₀⟩
  { Carrier := ProfinitePLiquidMeasure S p, toAddCommGroup := instAddCommGroup,
    toModule := instModule, pNorm := ProfinitePLiquidMeasure.pNorm S hp₁,
    hp_pos := hp₀, hp_le := hp₁, complete := ProfinitePLiquidMeasure.completeSpace S hp₁ }

@[simp] theorem pBanachSpace_pNorm_apply (S : Type u) [TopologicalSpace S] [CompactSpace S]
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (μ : ProfinitePLiquidMeasure S p) :
    (ProfinitePLiquidMeasure.pBanachSpace S hp₀ hp₁).pNorm μ = μ.totalPVariation := rfl
end PNormAndComplete

section FunctorialityAndExponent
variable {S : Type u} {T : Type v} {U : Type w}
  [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]

/-- Canonical `DiscreteQuotient.LEComap` witness for `Q.comap f` and `Q`. -/
theorem leComap_comap (f : C(S, T)) (Q : DiscreteQuotient T) :
    DiscreteQuotient.LEComap f (Q.comap f) Q := le_rfl

/-- Pushforward of profinite `p`-liquid measures along `f : C(S, T)` for `0 < p ≤ 1`. -/
noncomputable def map {p : ℝ} [Fact (0 < p)] (hp₁ : p ≤ 1) (f : C(S, T)) :
    ProfinitePLiquidMeasure S p →ₗ[ℝ] ProfinitePLiquidMeasure T p where
  toFun μ :=
    ofCompat
      (fun Q : DiscreteQuotient T ↦
        FinitePMassMeasure.map (DiscreteQuotient.map f (leComap_comap f Q))
          (μ.projMeasure (Q.comap f)))
      (fun {A B} h ↦ by
        rw [FinitePMassMeasure.map_map, DiscreteQuotient.ofLE_comp_map,
          ← μ.compat (DiscreteQuotient.comap_mono f h), FinitePMassMeasure.map_map,
          DiscreteQuotient.map_comp_ofLE])
      (C := μ.totalPVariation)
      (fun Q ↦ (FinitePMassMeasure.pVariation_map_le Fact.out hp₁ _ _).trans
        (μ.pVariation_projMeasure_le_totalPVariation (Q.comap f)))
  map_add' μ ν := ext fun Q ↦ by
    rw [ofCompat_projMeasure, projMeasure_add, projMeasure_add, ofCompat_projMeasure,
      ofCompat_projMeasure, map_add]
  map_smul' c μ := ext fun Q ↦ by
    rw [ofCompat_projMeasure, projMeasure_smul, RingHom.id_apply, projMeasure_smul,
      ofCompat_projMeasure, LinearMap.map_smul]

@[simp] theorem map_projMeasure {p : ℝ} [Fact (0 < p)] (hp₁ : p ≤ 1) (f : C(S, T))
    (μ : ProfinitePLiquidMeasure S p) (Q : DiscreteQuotient T) :
    (map hp₁ f μ).projMeasure Q =
      FinitePMassMeasure.map (DiscreteQuotient.map f (leComap_comap f Q))
        (μ.projMeasure (Q.comap f)) := by rfl

@[simp] theorem map_dirac {p : ℝ} [Fact (0 < p)] (hp₁ : p ≤ 1) (f : C(S, T)) (x : S) :
    map hp₁ f (dirac x : ProfinitePLiquidMeasure S p) = dirac (f x) :=
  ext fun Q ↦ by
    rw [map_projMeasure, dirac_projMeasure, dirac_projMeasure, FinitePMassMeasure.map_dirac,
      DiscreteQuotient.map_proj]

@[simp] theorem map_id {p : ℝ} [Fact (0 < p)] (hp₁ : p ≤ 1) :
    map hp₁ (ContinuousMap.id S) =
      (LinearMap.id : ProfinitePLiquidMeasure S p →ₗ[ℝ] ProfinitePLiquidMeasure S p) := by
  refine LinearMap.ext fun μ ↦ ext fun Q ↦ ?_
  rw [map_projMeasure, LinearMap.id_apply]
  have hle : Q.comap (ContinuousMap.id S) ≤ Q := (DiscreteQuotient.comap_id Q).le
  rw [show DiscreteQuotient.map (ContinuousMap.id S) (leComap_comap _ Q) =
      DiscreteQuotient.ofLE hle from funext fun a ↦ by
        obtain ⟨x, rfl⟩ := (Q.comap (ContinuousMap.id S)).proj_surjective a
        rw [DiscreteQuotient.map_proj, DiscreteQuotient.ofLE_proj]; rfl,
    μ.compat hle]

theorem map_comp {p : ℝ} [Fact (0 < p)] (hp₁ : p ≤ 1) (g : C(T, U)) (f : C(S, T)) :
    (map hp₁ g : ProfinitePLiquidMeasure T p →ₗ[ℝ] ProfinitePLiquidMeasure U p).comp
      (map hp₁ f) = map hp₁ (g.comp f) := by
  refine LinearMap.ext fun μ ↦ ext fun Q ↦ ?_
  rw [LinearMap.comp_apply, map_projMeasure, map_projMeasure, map_projMeasure,
    FinitePMassMeasure.map_map,
    ← μ.compat (DiscreteQuotient.comap_comp g f Q).le, FinitePMassMeasure.map_map]
  refine congrArg (fun h ↦ FinitePMassMeasure.map h _) (funext fun a ↦ ?_)
  obtain ⟨x, rfl⟩ := (Q.comap (g.comp f)).proj_surjective a
  dsimp only [Function.comp_apply]
  rw [DiscreteQuotient.ofLE_proj, DiscreteQuotient.map_proj, DiscreteQuotient.map_proj,
    DiscreteQuotient.map_proj]; rfl

/-- Contraction of total `p`-variation under continuous pushforward for `0 < p ≤ 1`. -/
theorem totalPVariation_map_le {p : ℝ} [Fact (0 < p)] (hp₁ : p ≤ 1) (f : C(S, T))
    (μ : ProfinitePLiquidMeasure S p) : (map hp₁ f μ).totalPVariation ≤ μ.totalPVariation :=
  (totalPVariation_le_iff _).mpr fun Q ↦
    (FinitePMassMeasure.pVariation_map_le Fact.out hp₁ _ _).trans
      (μ.pVariation_projMeasure_le_totalPVariation (Q.comap f))

/-- Exponent comparison map `ProfinitePLiquidMeasure S p' →ₗ[ℝ] ProfinitePLiquidMeasure S p`. -/
noncomputable def castExponent {p' p : ℝ} [Fact (0 < p')] [Fact (0 < p)] (hp'p : p' ≤ p) :
    ProfinitePLiquidMeasure S p' →ₗ[ℝ] ProfinitePLiquidMeasure S p where
  toFun μ :=
    ofCompat
      (fun Q ↦ FinitePMassMeasure.castExponent Q p p' (μ.projMeasure Q))
      (fun h ↦ by rw [FinitePMassMeasure.map_castExponent, μ.compat h])
      (C := μ.totalPVariation ^ (p / p'))
      (fun Q ↦ (FinitePMassMeasure.pVariation_castExponent_le Fact.out hp'p _).trans
        (Real.rpow_le_rpow (μ.projMeasure Q).pVariation_nonneg
          (μ.pVariation_projMeasure_le_totalPVariation Q) (div_pos Fact.out Fact.out).le))
  map_add' μ ν := ext fun Q ↦ by
    rw [ofCompat_projMeasure, projMeasure_add, projMeasure_add, ofCompat_projMeasure,
      ofCompat_projMeasure, map_add]
  map_smul' c μ := ext fun Q ↦ by
    rw [ofCompat_projMeasure, projMeasure_smul, RingHom.id_apply, projMeasure_smul,
      ofCompat_projMeasure, LinearMap.map_smul]

@[simp] theorem castExponent_projMeasure {p' p : ℝ} [Fact (0 < p')] [Fact (0 < p)]
    (hp'p : p' ≤ p) (μ : ProfinitePLiquidMeasure S p') (Q : DiscreteQuotient S) :
    (castExponent hp'p μ).projMeasure Q =
      FinitePMassMeasure.castExponent Q p p' (μ.projMeasure Q) := by rfl

@[simp] theorem castExponent_dirac {p' p : ℝ} [Fact (0 < p')] [Fact (0 < p)]
    (hp'p : p' ≤ p) (x : S) :
    castExponent hp'p (dirac x : ProfinitePLiquidMeasure S p') = dirac x :=
  ext fun Q ↦ by rw [castExponent_projMeasure, dirac_projMeasure, dirac_projMeasure,
    FinitePMassMeasure.castExponent_dirac]

/-- Total `p`-variation bound under exponent increase `0 < p' ≤ p`. -/
theorem totalPVariation_castExponent_le {p' p : ℝ} [Fact (0 < p')] [Fact (0 < p)]
    (hp'p : p' ≤ p) (μ : ProfinitePLiquidMeasure S p') :
    (castExponent hp'p μ).totalPVariation ≤ μ.totalPVariation ^ (p / p') :=
  (totalPVariation_le_iff _).mpr fun Q ↦
    (FinitePMassMeasure.pVariation_castExponent_le Fact.out hp'p (μ.projMeasure Q)).trans
      (Real.rpow_le_rpow (μ.projMeasure Q).pVariation_nonneg
        (μ.pVariation_projMeasure_le_totalPVariation Q) (div_pos Fact.out Fact.out).le)

/-- Unit-ball total `p`-variation monotonicity under exponent increase `0 < p' ≤ p`. -/
theorem totalPVariation_castExponent_le_self {p' p : ℝ} [Fact (0 < p')] [Fact (0 < p)]
    (hp'p : p' ≤ p) {μ : ProfinitePLiquidMeasure S p'} (hμ : μ.totalPVariation ≤ 1) :
    (castExponent hp'p μ).totalPVariation ≤ μ.totalPVariation :=
  (totalPVariation_castExponent_le hp'p μ).trans
    (Real.rpow_le_self_of_le_one μ.totalPVariation_nonneg hμ ((one_le_div Fact.out).mpr hp'p))
end FunctorialityAndExponent

end ProfinitePLiquidMeasure

/-- Cofiltered inverse-limit convergence of projected `p`-variations along `Filter.atBot`. -/
theorem profinitePLiquidMeasure_limit {S : Type u} [TopologicalSpace S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (μ : ProfinitePLiquidMeasure S p) :
    Tendsto (fun Q : DiscreteQuotient S ↦ (μ.projMeasure Q).pVariation) atBot
      (𝓝 μ.totalPVariation) := by
  have _ : Nonempty (DiscreteQuotient S) := ⟨⊤⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦
    Eventually.of_forall fun Q ↦ (μ.pVariation_projMeasure_le_totalPVariation Q).trans_lt hb⟩
  obtain ⟨Q₀, hQ₀⟩ := exists_lt_of_lt_ciSup ha
  exact Filter.eventually_atBot.mpr ⟨Q₀, fun Q hQ ↦
    hQ₀.trans_le (μ.pVariation_projMeasure_antitone hp₀ hp₁ hQ)⟩

/-- Universal construction of a profinite `p`-liquid measure from a uniformly bounded compatible
family of finite signed `p`-measures. -/
theorem profinitePLiquidMeasure_ofCompat {S : Type u} [TopologicalSpace S] {p : ℝ}
    (ν : (Q : DiscreteQuotient S) → FinitePMassMeasure Q p)
    (hcompat : ∀ {A B : DiscreteQuotient S} (h : A ≤ B),
      FinitePMassMeasure.map (DiscreteQuotient.ofLE h) (ν A) = ν B)
    {C : ℝ} (hC : ∀ Q : DiscreteQuotient S, (ν Q).pVariation ≤ C) :
    ∃! μ : ProfinitePLiquidMeasure S p,
      (∀ Q : DiscreteQuotient S, μ.projMeasure Q = ν Q) ∧ μ.totalPVariation ≤ C :=
  ⟨ProfinitePLiquidMeasure.ofCompat ν hcompat hC,
    ⟨fun _ ↦ rfl, (ProfinitePLiquidMeasure.totalPVariation_le_iff _).mpr hC⟩,
    fun _ hμ' ↦ ProfinitePLiquidMeasure.ext hμ'.1⟩

/-! ### Section 3: `< q`-liquid measures (`ProfiniteLtLiquidMeasure`) -/

/-- The space `ℳ_{< q}(S)` of `< q`-liquid signed measures on `S`, defined as the union
`⋃_{0 < p < q} ℳ_p(S)` inside `ProfinitePLiquidMeasure S q`. -/
structure ProfiniteLtLiquidMeasure (S : Type u) [TopologicalSpace S] (q : ℝ) : Type u where
  /-- Underlying `q`-liquid measure. -/
  toPLiquid : ProfinitePLiquidMeasure S q
  /-- Witness that the measure has uniformly bounded `p`-variation for some `0 < p < q`. -/
  exists_lt_bdd : ∃ p : ℝ, 0 < p ∧ p < q ∧
    BddAbove (Set.range fun Q : DiscreteQuotient S ↦
      (FinitePMassMeasure.castExponent Q p q (toPLiquid.projMeasure Q)).pVariation)

namespace ProfiniteLtLiquidMeasure
variable {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T] {q : ℝ}

@[ext] theorem ext {μ ν : ProfiniteLtLiquidMeasure S q}
    (h : ∀ Q : DiscreteQuotient S, μ.toPLiquid.projMeasure Q = ν.toPLiquid.projMeasure Q) :
    μ = ν := by cases μ; cases ν; congr; exact ProfinitePLiquidMeasure.ext h

theorem toPLiquid_injective : Function.Injective (@toPLiquid S _ q) := by
  intro μ ν h; cases μ; cases ν; congr

/-- Canonical embedding `ProfinitePLiquidMeasure S p → ProfiniteLtLiquidMeasure S q`. -/
noncomputable def ofPLiquid {p : ℝ} (hp₀ : 0 < p) (hpq : p < q)
    (μ : ProfinitePLiquidMeasure S p) : ProfiniteLtLiquidMeasure S q :=
  let _ : Fact (0 < p) := ⟨hp₀⟩
  let _ : Fact (0 < q) := ⟨hp₀.trans hpq⟩
  ⟨ProfinitePLiquidMeasure.castExponent hpq.le μ, ⟨p, hp₀, hpq, by
    simpa [ProfinitePLiquidMeasure.castExponent_projMeasure] using μ.bdd⟩⟩

@[simp] theorem ofPLiquid_projMeasure {p : ℝ} (hp₀ : 0 < p) (hpq : p < q)
    (μ : ProfinitePLiquidMeasure S p) (Q : DiscreteQuotient S) :
    (ofPLiquid hp₀ hpq μ).toPLiquid.projMeasure Q =
      FinitePMassMeasure.castExponent Q q p (μ.projMeasure Q) := by
  let _ : Fact (0 < p) := ⟨hp₀⟩
  let _ : Fact (0 < q) := ⟨hp₀.trans hpq⟩
  exact ProfinitePLiquidMeasure.castExponent_projMeasure hpq.le μ Q

/-- Dirac point mass in `ProfiniteLtLiquidMeasure S q` for `0 < q`. -/
noncomputable def dirac (hq : 0 < q) (x : S) : ProfiniteLtLiquidMeasure S q :=
  ofPLiquid (half_pos hq) (half_lt_self hq) (ProfinitePLiquidMeasure.dirac x)

@[simp] theorem dirac_toPLiquid (hq : 0 < q) (x : S) :
    (dirac hq x).toPLiquid = ProfinitePLiquidMeasure.dirac x :=
  ProfinitePLiquidMeasure.ext fun Q ↦ by
    rw [dirac, ofPLiquid_projMeasure, ProfinitePLiquidMeasure.dirac_projMeasure,
      ProfinitePLiquidMeasure.dirac_projMeasure, FinitePMassMeasure.castExponent_dirac]

theorem exists_lt_bdd_mono {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (h₁₂ : p₁ ≤ p₂)
    (μ : ProfinitePLiquidMeasure S q)
    (hbdd : BddAbove (Set.range fun Q : DiscreteQuotient S ↦
      (FinitePMassMeasure.castExponent Q p₁ q (μ.projMeasure Q)).pVariation)) :
    BddAbove (Set.range fun Q : DiscreteQuotient S ↦
      (FinitePMassMeasure.castExponent Q p₂ q (μ.projMeasure Q)).pVariation) := by
  obtain ⟨C, hC⟩ := hbdd
  exact ⟨C ^ (p₂ / p₁), Set.forall_mem_range.mpr fun Q ↦
    (FinitePMassMeasure.pVariation_castExponent_le hp₁ h₁₂ _).trans
      (Real.rpow_le_rpow (FinitePMassMeasure.castExponent Q p₁ q _).pVariation_nonneg
        (hC ⟨Q, rfl⟩) (div_pos (hp₁.trans_le h₁₂) hp₁).le)⟩

theorem exists_lt_bdd_add [Fact (0 < q)] (μ ν : ProfiniteLtLiquidMeasure S q) :
    ∃ p : ℝ, 0 < p ∧ p < q ∧ BddAbove (Set.range fun Q : DiscreteQuotient S ↦
      (FinitePMassMeasure.castExponent Q p q
        ((μ.toPLiquid + ν.toPLiquid).projMeasure Q)).pVariation) := by
  obtain ⟨p₁, hp₁, hq₁, hb₁⟩ := μ.exists_lt_bdd
  obtain ⟨p₂, hp₂, hq₂, hb₂⟩ := ν.exists_lt_bdd
  let p : ℝ := max p₁ p₂
  have hp₀ : 0 < p := lt_max_of_lt_left hp₁
  obtain ⟨C₁, hC₁⟩ := exists_lt_bdd_mono hp₁ (le_max_left p₁ p₂) μ.toPLiquid hb₁
  obtain ⟨C₂, hC₂⟩ := exists_lt_bdd_mono hp₂ (le_max_right p₁ p₂) ν.toPLiquid hb₂
  refine ⟨p, hp₀, max_lt hq₁ hq₂, ⟨2 ^ p * (C₁ + C₂), Set.forall_mem_range.mpr fun Q ↦ ?_⟩⟩
  rw [ProfinitePLiquidMeasure.projMeasure_add, map_add]
  exact (FinitePMassMeasure.pVariation_add_le_two_rpow hp₀ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hC₁ ⟨Q, rfl⟩) (hC₂ ⟨Q, rfl⟩)) (by positivity))

theorem exists_lt_bdd_smul [Fact (0 < q)] (c : ℝ) (μ : ProfiniteLtLiquidMeasure S q) :
    ∃ p : ℝ, 0 < p ∧ p < q ∧ BddAbove (Set.range fun Q : DiscreteQuotient S ↦
      (FinitePMassMeasure.castExponent Q p q ((c • μ.toPLiquid).projMeasure Q)).pVariation) := by
  obtain ⟨p, hp₀, hpq, ⟨C, hC⟩⟩ := μ.exists_lt_bdd
  refine ⟨p, hp₀, hpq, ⟨|c| ^ p * C, Set.forall_mem_range.mpr fun Q ↦ ?_⟩⟩
  rw [ProfinitePLiquidMeasure.projMeasure_smul, LinearMap.map_smul,
    FinitePMassMeasure.pVariation_smul hp₀]
  exact mul_le_mul_of_nonneg_left (hC ⟨Q, rfl⟩) (Real.rpow_nonneg (abs_nonneg c) p)

noncomputable instance instAddCommGroup [Fact (0 < q)] :
    AddCommGroup (ProfiniteLtLiquidMeasure S q) where
  zero := ⟨0, ⟨q / 2, half_pos Fact.out, half_lt_self Fact.out,
    ⟨0, Set.forall_mem_range.mpr fun Q ↦ by
      rw [ProfinitePLiquidMeasure.projMeasure_zero, map_zero, FinitePMassMeasure.pVariation_zero]⟩⟩⟩
  neg μ := ⟨-μ.toPLiquid, by simpa using exists_lt_bdd_smul (-1) μ⟩
  add μ ν := ⟨μ.toPLiquid + ν.toPLiquid, exists_lt_bdd_add μ ν⟩
  sub μ ν := ⟨μ.toPLiquid - ν.toPLiquid, by
    simpa [sub_eq_add_neg] using
      exists_lt_bdd_add μ ⟨-ν.toPLiquid, by simpa using exists_lt_bdd_smul (-1) ν⟩⟩
  nsmul n μ := ⟨n • μ.toPLiquid, by
    simpa [Nat.cast_smul_eq_nsmul ℝ n] using exists_lt_bdd_smul (n : ℝ) μ⟩
  zsmul n μ := ⟨n • μ.toPLiquid, by
    simpa [Int.cast_smul_eq_zsmul ℝ n] using exists_lt_bdd_smul (n : ℝ) μ⟩
  add_assoc _ _ _ := toPLiquid_injective (add_assoc _ _ _)
  zero_add _ := toPLiquid_injective (zero_add _)
  add_zero _ := toPLiquid_injective (add_zero _)
  add_comm _ _ := toPLiquid_injective (add_comm _ _)
  sub_eq_add_neg _ _ := toPLiquid_injective (sub_eq_add_neg _ _)
  neg_add_cancel _ := toPLiquid_injective (neg_add_cancel _)
  nsmul_zero _ := toPLiquid_injective (zero_nsmul _)
  nsmul_succ n _ := toPLiquid_injective (succ_nsmul _ n)
  zsmul_zero' _ := toPLiquid_injective (zero_zsmul _)
  zsmul_succ' n a := toPLiquid_injective (by
    change ((n + 1 : ℕ) : ℤ) • a.toPLiquid = (n : ℤ) • a.toPLiquid + a.toPLiquid
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := toPLiquid_injective (by
    change Int.negSucc n • a.toPLiquid = -(((n + 1 : ℕ) : ℤ) • a.toPLiquid)
    rw [natCast_zsmul]; exact negSucc_zsmul a.toPLiquid n)

noncomputable instance instModule [Fact (0 < q)] : Module ℝ (ProfiniteLtLiquidMeasure S q) where
  smul c μ := ⟨c • μ.toPLiquid, exists_lt_bdd_smul c μ⟩
  one_smul _ := toPLiquid_injective (one_smul ℝ _)
  mul_smul c d _ := toPLiquid_injective (mul_smul c d _)
  smul_zero c := toPLiquid_injective (smul_zero c)
  smul_add c _ _ := toPLiquid_injective (smul_add c _ _)
  add_smul c d _ := toPLiquid_injective (add_smul c d _)
  zero_smul _ := toPLiquid_injective (zero_smul ℝ _)

/-- Pushforward of `< q`-liquid measures along `f : C(S, T)` for `0 < q ≤ 1`. -/
noncomputable def map [Fact (0 < q)] (hq₁ : q ≤ 1) (f : C(S, T)) :
    ProfiniteLtLiquidMeasure S q →ₗ[ℝ] ProfiniteLtLiquidMeasure T q where
  toFun μ := ⟨ProfinitePLiquidMeasure.map hq₁ f μ.toPLiquid, by
    obtain ⟨p, hp₀, hpq, ⟨C, hC⟩⟩ := μ.exists_lt_bdd
    refine ⟨p, hp₀, hpq, ⟨C, Set.forall_mem_range.mpr fun Q ↦ ?_⟩⟩
    rw [ProfinitePLiquidMeasure.map_projMeasure, ← FinitePMassMeasure.map_castExponent]
    exact (FinitePMassMeasure.pVariation_map_le hp₀ (hpq.le.trans hq₁) _ _).trans
      (hC ⟨Q.comap f, rfl⟩)⟩
  map_add' _ _ := toPLiquid_injective (map_add (ProfinitePLiquidMeasure.map hq₁ f) _ _)
  map_smul' c _ := toPLiquid_injective (LinearMap.map_smul (ProfinitePLiquidMeasure.map hq₁ f) c _)

@[simp] theorem map_dirac [Fact (0 < q)] (hq₁ : q ≤ 1) (f : C(S, T)) (x : S) :
    ProfiniteLtLiquidMeasure.map hq₁ f (dirac Fact.out x) = dirac Fact.out (f x) :=
  toPLiquid_injective (by
    change ProfinitePLiquidMeasure.map hq₁ f (dirac Fact.out x).toPLiquid =
      (dirac Fact.out (f x)).toPLiquid
    rw [dirac_toPLiquid, dirac_toPLiquid, ProfinitePLiquidMeasure.map_dirac])

/-- Monotone inclusion `ℳ_{< q₁}(S) →ₗ[ℝ] ℳ_{< q₂}(S)` for `0 < q₁ ≤ q₂`. -/
noncomputable def castExponent {q₁ q₂ : ℝ} [Fact (0 < q₁)] [Fact (0 < q₂)] (h : q₁ ≤ q₂) :
    ProfiniteLtLiquidMeasure S q₁ →ₗ[ℝ] ProfiniteLtLiquidMeasure S q₂ where
  toFun μ := ⟨ProfinitePLiquidMeasure.castExponent h μ.toPLiquid, by
    obtain ⟨p, hp₀, hpq₁, hbdd⟩ := μ.exists_lt_bdd
    exact ⟨p, hp₀, hpq₁.trans_le h, by
      simpa [ProfinitePLiquidMeasure.castExponent_projMeasure] using hbdd⟩⟩
  map_add' _ _ := toPLiquid_injective (map_add (ProfinitePLiquidMeasure.castExponent h) _ _)
  map_smul' c _ :=
    toPLiquid_injective (LinearMap.map_smul (ProfinitePLiquidMeasure.castExponent h) c _)
end ProfiniteLtLiquidMeasure

/-! ### Section 4: Integration of locally constant and continuous maps on profinite spaces -/

namespace ProfinitePLiquidMeasure

section LocallyConstantIntegration
variable {S : Type u} [TopologicalSpace S] {V : Type v} [AddCommGroup V] [Module ℝ V] {p : ℝ}

/-- Integration of `g : LocallyConstant S V` against `μ : ProfinitePLiquidMeasure S p`. -/
noncomputable def integrateLocallyConstant (g : LocallyConstant S V)
    (μ : ProfinitePLiquidMeasure S p) : V :=
  FinitePMassMeasure.integrate g.lift (μ.projMeasure g.discreteQuotient)

theorem integrateLocallyConstant_def (g : LocallyConstant S V) (μ : ProfinitePLiquidMeasure S p) :
    integrateLocallyConstant g μ =
      FinitePMassMeasure.integrate g.lift (μ.projMeasure g.discreteQuotient) := by rfl

/-- Independence of the discrete quotient through which a locally constant function factors. -/
theorem integrate_projMeasure_eq_integrateLocallyConstant (g : LocallyConstant S V)
    (μ : ProfinitePLiquidMeasure S p) (Q : DiscreteQuotient S) (h : Q → V)
    (hfactor : ∀ x : S, h (Q.proj x) = g x) :
    FinitePMassMeasure.integrate h (μ.projMeasure Q) = integrateLocallyConstant g μ := by
  let R : DiscreteQuotient S := Q ⊓ g.discreteQuotient
  rw [integrateLocallyConstant_def, ← μ.compat (inf_le_left : R ≤ Q),
    ← μ.compat (inf_le_right : R ≤ g.discreteQuotient),
    FinitePMassMeasure.integrate_map, FinitePMassMeasure.integrate_map]
  refine congrArg (fun f ↦ FinitePMassMeasure.integrate f _) (funext fun r ↦ ?_)
  obtain ⟨x, rfl⟩ := R.proj_surjective r
  dsimp only [Function.comp_apply]
  rw [DiscreteQuotient.ofLE_proj, DiscreteQuotient.ofLE_proj, hfactor]
  exact (congrFun g.lift_comp_proj x).symm

@[simp] theorem integrateLocallyConstant_dirac (g : LocallyConstant S V) (x : S) :
    integrateLocallyConstant g (dirac x : ProfinitePLiquidMeasure S p) = g x := by
  rw [integrateLocallyConstant_def, dirac_projMeasure, FinitePMassMeasure.integrate_dirac]
  exact congrFun g.lift_comp_proj x

@[simp] theorem integrateLocallyConstant_zero [Fact (0 < p)] (g : LocallyConstant S V) :
    integrateLocallyConstant g (0 : ProfinitePLiquidMeasure S p) = 0 := by
  rw [integrateLocallyConstant_def, projMeasure_zero, map_zero]

theorem integrateLocallyConstant_add [Fact (0 < p)] (g : LocallyConstant S V)
    (μ ν : ProfinitePLiquidMeasure S p) :
    integrateLocallyConstant g (μ + ν) =
      integrateLocallyConstant g μ + integrateLocallyConstant g ν := by
  rw [integrateLocallyConstant_def, projMeasure_add, map_add]; rfl

theorem integrateLocallyConstant_smul [Fact (0 < p)] (g : LocallyConstant S V)
    (c : ℝ) (μ : ProfinitePLiquidMeasure S p) :
    integrateLocallyConstant g (c • μ) = c • integrateLocallyConstant g μ := by
  rw [integrateLocallyConstant_def, projMeasure_smul, LinearMap.map_smul]; rfl

theorem integrateLocallyConstant_sub_fun (g₁ g₂ : LocallyConstant S V)
    (μ : ProfinitePLiquidMeasure S p) :
    integrateLocallyConstant
        ⟨fun x ↦ g₁ x - g₂ x, g₁.isLocallyConstant.comp₂ g₂.isLocallyConstant (· - ·)⟩ μ =
      integrateLocallyConstant g₁ μ - integrateLocallyConstant g₂ μ := by
  let Q : DiscreteQuotient S := g₁.discreteQuotient ⊓ g₂.discreteQuotient
  let h₁ : Q → V := fun q ↦ g₁.lift (DiscreteQuotient.ofLE inf_le_left q)
  let h₂ : Q → V := fun q ↦ g₂.lift (DiscreteQuotient.ofLE inf_le_right q)
  have hf₁ : ∀ x : S, h₁ (Q.proj x) = g₁ x := fun x ↦ by
    dsimp [h₁]; rw [DiscreteQuotient.ofLE_proj]; exact congrFun g₁.lift_comp_proj x
  have hf₂ : ∀ x : S, h₂ (Q.proj x) = g₂ x := fun x ↦ by
    dsimp [h₂]; rw [DiscreteQuotient.ofLE_proj]; exact congrFun g₂.lift_comp_proj x
  rw [← integrate_projMeasure_eq_integrateLocallyConstant _ μ Q (h₁ - h₂)
      (fun x ↦ by simp [hf₁ x, hf₂ x]),
    FinitePMassMeasure.integrate_sub_fun,
    integrate_projMeasure_eq_integrateLocallyConstant g₁ μ Q h₁ hf₁,
    integrate_projMeasure_eq_integrateLocallyConstant g₂ μ Q h₂ hf₂]

/-- `p`-norm bound for integrating a locally constant function. -/
theorem pNorm_integrateLocallyConstant_le (q : PNorm ℝ V p) (g : LocallyConstant S V) {C : ℝ}
    (hC : ∀ x : S, q (g x) ≤ C) (μ : ProfinitePLiquidMeasure S p) :
    q (integrateLocallyConstant g μ) ≤ C * μ.totalPVariation := by
  by_cases hS : Nonempty S
  · obtain ⟨x₀⟩ := hS
    have hlift : ∀ a : g.discreteQuotient, q (g.lift a) ≤ C := fun a ↦ by
      obtain ⟨x, rfl⟩ := g.discreteQuotient.proj_surjective a
      rw [show g.lift (g.discreteQuotient.proj x) = g x from congrFun g.lift_comp_proj x]
      exact hC x
    exact (FinitePMassMeasure.pNorm_integrate_le q g.lift hlift
      (μ.projMeasure g.discreteQuotient)).trans (mul_le_mul_of_nonneg_left
        (μ.pVariation_projMeasure_le_totalPVariation g.discreteQuotient)
        ((pNorm_nonneg q (g x₀)).trans (hC x₀)))
  · have hproj0 : ∀ Q : DiscreteQuotient S, μ.projMeasure Q = 0 := fun Q ↦
      FinitePMassMeasure.ext fun a ↦ False.elim (hS ⟨(Q.proj_surjective a).choose⟩)
    have htot0 : μ.totalPVariation = 0 :=
      le_antisymm ((totalPVariation_le_iff μ).mpr fun Q ↦ by rw [hproj0 Q]; simp)
        μ.totalPVariation_nonneg
    rw [integrateLocallyConstant_def, hproj0, map_zero, pNorm_zero, htot0, mul_zero]
end LocallyConstantIntegration

section ContinuousIntegration
variable {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [TotallyDisconnectedSpace S] {p : ℝ}

/-- Uniform approximation of `φ : C(S, V)` on profinite `S` by a locally constant map. -/
theorem exists_locallyConstant_approx (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : LocallyConstant S V, ∀ x : S, V.pNorm (φ x - g x) < ε := by
  let _ : MetricSpace V := V.metricSpace
  obtain ⟨_, f, h, hf_cont, happrox⟩ := φ.exists_finite_approximation_of_mem_nhds_diagonal
    ((isOpen_lt continuous_dist continuous_const).mem_nhdsSet.mpr (by
      rintro ⟨y, z⟩ (rfl : y = z); change dist y y < ε; rwa [dist_self]))
  exact ⟨⟨h ∘ f, ((IsLocallyConstant.iff_continuous f).mpr hf_cont).comp h⟩, happrox⟩

private noncomputable def approxSeq (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace) (n : ℕ) :
    LocallyConstant S V :=
  Classical.choose (exists_locallyConstant_approx V φ (ε := 1 / ((n : ℝ) + 1)) (by positivity))

private lemma approxSeq_spec (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace) (n : ℕ) (x : S) :
    V.pNorm (φ x - approxSeq V φ n x) < 1 / ((n : ℝ) + 1) :=
  Classical.choose_spec
    (exists_locallyConstant_approx V φ (ε := 1 / ((n : ℝ) + 1)) (by positivity)) x

private lemma approxSeq_uniform (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : S, V.pNorm (φ x - approxSeq V φ n x) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun n hn x ↦ (approxSeq_spec V φ n x).trans
    ((show (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) by gcongr).trans_lt hN)⟩

omit [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S] in
private lemma pNorm_sub_integrateLocallyConstant_lt (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace)
    (μ : ProfinitePLiquidMeasure S p) (g₁ g₂ : LocallyConstant S V) {ε : ℝ} (hε : 0 < ε)
    (h₁ : ∀ x : S, V.pNorm (φ x - g₁ x) < ε / (2 * (μ.totalPVariation + 1)))
    (h₂ : ∀ x : S, V.pNorm (φ x - g₂ x) < ε / (2 * (μ.totalPVariation + 1))) :
    V.pNorm (integrateLocallyConstant g₁ μ - integrateLocallyConstant g₂ μ) < ε := by
  let M : ℝ := μ.totalPVariation + 1
  have hM : 0 < M := by linarith [μ.totalPVariation_nonneg]
  rw [← integrateLocallyConstant_sub_fun]
  have hbound : ∀ x : S, V.pNorm (g₁ x - g₂ x) ≤ ε / M := fun x ↦ by
    rw [show g₁ x - g₂ x = -(φ x - g₁ x) + (φ x - g₂ x) by abel]
    have hle := (pNorm_add_le V.pNorm (-(φ x - g₁ x)) (φ x - g₂ x)).trans_eq (by rw [pNorm_neg])
    have hhalf : ε / (2 * M) + ε / (2 * M) = ε / M := by field_simp [hM.ne']; ring
    exact (hle.trans_lt ((add_lt_add (h₁ x) (h₂ x)).trans_eq hhalf)).le
  exact (pNorm_integrateLocallyConstant_le V.pNorm
    ⟨fun x ↦ g₁ x - g₂ x, g₁.isLocallyConstant.comp₂ g₂.isLocallyConstant (· -
      ·)⟩ hbound μ).trans_lt
    (by rw [div_mul_eq_mul_div, div_lt_iff₀ hM]; nlinarith [μ.totalPVariation_nonneg])

/-- Universal integration of `φ : C(S, V)` on profinite `S` into a `p`-Banach space `V`. -/
noncomputable def integrateContinuous (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace)
    (μ : ProfinitePLiquidMeasure S p) : V :=
  @limUnder V V.uniformSpace.toTopologicalSpace ℕ ⟨0⟩ atTop
    (fun n ↦ integrateLocallyConstant (approxSeq V φ n) μ)

/-- Convergence of `integrateLocallyConstant (g n) μ` to `integrateContinuous V φ μ` for any
uniform locally constant approximating sequence `g`. -/
theorem tendsto_integrateLocallyConstant_of_uniform_approx (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace)
    (μ : ProfinitePLiquidMeasure S p) (g : ℕ → LocallyConstant S V)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : S, V.pNorm (φ x - g n x) < ε) :
    @Tendsto ℕ V (fun n ↦ integrateLocallyConstant (g n) μ) atTop
      (@nhds V V.uniformSpace.toTopologicalSpace (integrateContinuous V φ μ)) := by
  let _ : MetricSpace V := V.metricSpace
  let _ : CompleteSpace V := V.complete
  have hM : 0 < μ.totalPVariation + 1 := by linarith [μ.totalPVariation_nonneg]
  have hcauchy : CauchySeq (fun n ↦ integrateLocallyConstant (approxSeq V φ n) μ) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := approxSeq_uniform V φ (div_pos hε (by positivity :
        0 < 2 * (μ.totalPVariation + 1)))
      exact ⟨N, fun m hm n hn ↦
        pNorm_sub_integrateLocallyConstant_lt V φ μ _ _ hε (hN m hm) (hN n hn)⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [show integrateContinuous V φ μ = v from hv.limUnder_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hv (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hg ((ε / 2) / (2 * (μ.totalPVariation + 1)))
    (div_pos (half_pos hε) (by positivity))
  obtain ⟨N₃, hN₃⟩ := approxSeq_uniform V φ
    (div_pos (half_pos hε) (by positivity : 0 < 2 * (μ.totalPVariation + 1)))
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hdiff : dist (integrateLocallyConstant (g n) μ)
      (integrateLocallyConstant (approxSeq V φ n) μ) < ε / 2 :=
    pNorm_sub_integrateLocallyConstant_lt V φ μ _ _ (half_pos hε)
      (hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
      (hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  linarith [dist_triangle (integrateLocallyConstant (g n) μ)
    (integrateLocallyConstant (approxSeq V φ n) μ) v, hN₁ n (le_trans (le_max_left _ _) hn)]

private lemma tendsto_approxSeq (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace)
    (μ : ProfinitePLiquidMeasure S p) :
    @Tendsto ℕ V (fun n ↦ integrateLocallyConstant (approxSeq V φ n) μ) atTop
      (@nhds V V.uniformSpace.toTopologicalSpace (integrateContinuous V φ μ)) :=
  tendsto_integrateLocallyConstant_of_uniform_approx V φ μ (approxSeq V φ)
    (fun _ hε ↦ approxSeq_uniform V φ hε)

@[simp] theorem integrateContinuous_locallyConstant (V : PBanachSpace.{0, v} ℝ p)
    (g : LocallyConstant S V) (μ : ProfinitePLiquidMeasure S p) :
    integrateContinuous V (@LocallyConstant.toContinuousMap S V _
      V.uniformSpace.toTopologicalSpace g) μ = integrateLocallyConstant g μ := by
  let _ : MetricSpace V := V.metricSpace
  exact tendsto_nhds_unique (tendsto_integrateLocallyConstant_of_uniform_approx V
      (@LocallyConstant.toContinuousMap S V _ V.uniformSpace.toTopologicalSpace g) μ (fun _ ↦ g)
      (fun ε hε ↦ ⟨0, fun _ _ x ↦ by
        change V.pNorm (g x - g x) < ε; rw [sub_self, pNorm_zero]; exact hε⟩))
    tendsto_const_nhds

@[simp] theorem integrateContinuous_dirac (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace) (x : S) :
    integrateContinuous V φ (dirac x) = φ x := by
  let _ : MetricSpace V := V.metricSpace
  refine tendsto_nhds_unique (tendsto_approxSeq V φ (dirac x : ProfinitePLiquidMeasure S p))
    (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := approxSeq_uniform V φ hε
  exact ⟨N, fun n hn ↦ by
    rw [integrateLocallyConstant_dirac, PBanachSpace.dist_eq, pNorm_sub_comm]; exact hN n hn x⟩

@[simp] theorem integrateContinuous_zero [Fact (0 < p)] (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace) :
    integrateContinuous V φ 0 = 0 := by
  let _ : MetricSpace V := V.metricSpace
  have hlim := tendsto_approxSeq V φ 0
  simp only [integrateLocallyConstant_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem integrateContinuous_add [Fact (0 < p)] (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace)
    (μ ν : ProfinitePLiquidMeasure S p) :
    integrateContinuous V φ (μ + ν) =
      integrateContinuous V φ μ + integrateContinuous V φ ν := by
  let _ : MetricSpace V := V.metricSpace
  have hμν := tendsto_approxSeq V φ (μ + ν)
  simp only [integrateLocallyConstant_add] at hμν
  refine tendsto_nhds_unique hμν (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_approxSeq V φ μ) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_approxSeq V φ ν) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [PBanachSpace.dist_eq,
    show integrateLocallyConstant (approxSeq V φ n) μ +
        integrateLocallyConstant (approxSeq V φ n) ν -
        (integrateContinuous V φ μ + integrateContinuous V φ ν) =
      (integrateLocallyConstant (approxSeq V φ n) μ - integrateContinuous V φ μ) +
      (integrateLocallyConstant (approxSeq V φ n) ν - integrateContinuous V φ ν) by abel]
  exact (pNorm_add_le V.pNorm _ _).trans_lt
    ((add_lt_add (hN₁ n (le_trans (le_max_left _ _) hn))
      (hN₂ n (le_trans (le_max_right _ _) hn))).trans_eq (add_halves ε))

theorem integrateContinuous_smul [Fact (0 < p)] (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace)
    (c : ℝ) (μ : ProfinitePLiquidMeasure S p) :
    integrateContinuous V φ (c • μ) = c • integrateContinuous V φ μ := by
  let _ : MetricSpace V := V.metricSpace
  have hcμ := tendsto_approxSeq V φ (c • μ)
  simp only [integrateLocallyConstant_smul] at hcμ
  refine tendsto_nhds_unique hcμ (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  by_cases hc : c = 0
  · subst hc; exact ⟨0, fun _ _ ↦ by simpa using hε⟩
  · have hcp : 0 < |c| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hc) p
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_approxSeq V φ μ) (ε / |c| ^ p)
      (div_pos hε hcp)
    exact ⟨N, fun n hn ↦ by
      rw [PBanachSpace.dist_eq, ← smul_sub, pNorm_smul, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_left (hN n hn) hcp).trans_eq (mul_div_cancel₀ ε hcp.ne')⟩

/-- `p`-norm bound for continuous integration on a profinite space. -/
theorem pNorm_integrateContinuous_le (V : PBanachSpace.{0, v} ℝ p)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace) {C : ℝ}
    (hC : ∀ x : S, V.pNorm (φ x) ≤ C) (μ : ProfinitePLiquidMeasure S p) :
    V.pNorm (integrateContinuous V φ μ) ≤ C * μ.totalPVariation := by
  let _ : MetricSpace V := V.metricSpace
  refine le_of_tendsto_of_tendsto
    (V.pNorm.continuous.continuousAt.tendsto.comp (tendsto_approxSeq V φ μ))
    (by simpa [add_zero] using
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const μ.totalPVariation)
    (Eventually.of_forall fun n ↦ pNorm_integrateLocallyConstant_le V.pNorm (approxSeq V φ n)
      (fun x ↦ ?_) μ)
  rw [show approxSeq V φ n x = φ x + -(φ x - approxSeq V φ n x) by abel]
  have hle := (pNorm_add_le V.pNorm (φ x) (-(φ x - approxSeq V φ n x))).trans_eq
    (by rw [pNorm_neg])
  have hsp := approxSeq_spec V φ n x
  rw [one_div] at hsp
  linarith [hC x, hsp]

/-- Uniqueness of continuous integration under uniform `p`-norm approximation. -/
theorem integrateContinuous_unique (V : PBanachSpace.{0, v} ℝ p)
    (μ : ProfinitePLiquidMeasure S p)
    (L : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace → V)
    (hL_lc : ∀ g : LocallyConstant S V,
      L (@LocallyConstant.toContinuousMap S V _ V.uniformSpace.toTopologicalSpace g) =
        integrateLocallyConstant g μ)
    (φ : @ContinuousMap S V _ V.uniformSpace.toTopologicalSpace)
    (hL_cont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ g : LocallyConstant S V, (∀ x : S, V.pNorm (φ x - g x) < δ) →
        V.pNorm (L φ -
          L (@LocallyConstant.toContinuousMap S V _ V.uniformSpace.toTopologicalSpace g)) < ε) :
    L φ = integrateContinuous V φ μ := by
  let _ : MetricSpace V := V.metricSpace
  refine tendsto_nhds_unique (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_) (tendsto_approxSeq V φ μ)
  obtain ⟨δ, hδ, hLδ⟩ := hL_cont ε hε
  obtain ⟨N, hN⟩ := approxSeq_uniform V φ hδ
  exact ⟨N, fun n hn ↦ by
    rw [PBanachSpace.dist_eq, pNorm_sub_comm, ← hL_lc (approxSeq V φ n)]
    exact hLδ (approxSeq V φ n) (hN n hn)⟩
end ContinuousIntegration

end ProfinitePLiquidMeasure

/-! ### Section 5: Non-vacuity witnesses on the Cantor space `ℕ → Bool` -/

section CantorWitness
/-- Non-vacuity witness: `(1 / 2)`-Banach space of liquid measures on the Cantor space. -/
@[expose] noncomputable def cantorPLiquidPBanachSpace : PBanachSpace.{0, 0} ℝ (1 / 2 : ℝ) :=
  ProfinitePLiquidMeasure.pBanachSpace (ℕ → Bool) (by norm_num) (by norm_num)

private lemma cantor_dirac_ne {p : ℝ} :
    (ProfinitePLiquidMeasure.dirac (fun _ : ℕ ↦ false) : ProfinitePLiquidMeasure (ℕ → Bool) p) ≠
    ProfinitePLiquidMeasure.dirac (fun _ : ℕ ↦ true) := by
  intro h
  let ev : LocallyConstant (ℕ → Bool) Bool := LocallyConstant.eval 0
  let Q : DiscreteQuotient (ℕ → Bool) := ev.discreteQuotient
  have hQ := congrArg
    (fun μ : ProfinitePLiquidMeasure (ℕ → Bool) p ↦ μ.projMeasure Q (Q.proj (fun _ ↦ false))) h
  simp only [ProfinitePLiquidMeasure.dirac_projMeasure,
    FinitePMassMeasure.dirac_apply_self] at hQ
  have hne : Q.proj (fun _ ↦ true) ≠ Q.proj (fun _ ↦ false) := fun heq ↦ by
    have h1 : ev (fun _ ↦ true) = ev (fun _ ↦ false) := by
      rw [← congrFun ev.lift_comp_proj _, ← congrFun ev.lift_comp_proj _]
      exact congrArg ev.lift heq
    exact Bool.noConfusion (h1 : true = false)
  rw [FinitePMassMeasure.dirac_apply_of_ne hne] at hQ; norm_num at hQ

/-- Non-vacuity witness: `ProfinitePLiquidMeasure (ℕ → Bool) (1 / 2)` is nontrivial. -/
theorem cantor_profinitePLiquidMeasure_nontrivial :
    Nontrivial (ProfinitePLiquidMeasure (ℕ → Bool) (1 / 2 : ℝ)) := by
  let _ : Profinite := Profinite.of (ℕ → Bool)
  exact ⟨⟨_, _, cantor_dirac_ne⟩⟩

/-- Non-vacuity witness: `ProfiniteLtLiquidMeasure (ℕ → Bool) (1 / 2)` is nontrivial. -/
theorem cantor_profiniteLtLiquidMeasure_nontrivial :
    Nontrivial (ProfiniteLtLiquidMeasure (ℕ → Bool) (1 / 2 : ℝ)) :=
  ⟨⟨ProfiniteLtLiquidMeasure.dirac (by norm_num) (fun _ ↦ false),
    ProfiniteLtLiquidMeasure.dirac (by norm_num) (fun _ ↦ true), fun h ↦
      cantor_dirac_ne (by simpa using congrArg ProfiniteLtLiquidMeasure.toPLiquid h)⟩⟩

/-- Non-vacuity witness: integrating a non-constant continuous map on the Cantor space `ℕ → Bool`
against a signed combination of Dirac measures yields `7`. -/
private theorem cantor_integrateContinuous_witness :
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let V : PBanachSpace.{0, 0} ℝ 1 := PBanachSpace.ofBanach ℝ ℝ
    let x₀ : ℕ → Bool := fun _ ↦ false
    let x₁ : ℕ → Bool := fun _ ↦ true
    let g : LocallyConstant (ℕ → Bool) V :=
      (LocallyConstant.eval 0).map (fun b : Bool ↦ if b then (3 : ℝ) else (-1 : ℝ))
    let φ : @ContinuousMap (ℕ → Bool) V _ V.uniformSpace.toTopologicalSpace :=
      @LocallyConstant.toContinuousMap (ℕ → Bool) V _ V.uniformSpace.toTopologicalSpace g
    ProfinitePLiquidMeasure.integrateContinuous V φ
      ((2 : ℝ) • ProfinitePLiquidMeasure.dirac x₁ - ProfinitePLiquidMeasure.dirac x₀) =
        (7 : ℝ) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  dsimp only
  rw [sub_eq_add_neg, ProfinitePLiquidMeasure.integrateContinuous_add,
    ProfinitePLiquidMeasure.integrateContinuous_smul,
    ← neg_one_smul ℝ (ProfinitePLiquidMeasure.dirac (fun _ : ℕ ↦ false)),
    ProfinitePLiquidMeasure.integrateContinuous_smul,
    ProfinitePLiquidMeasure.integrateContinuous_dirac,
    ProfinitePLiquidMeasure.integrateContinuous_dirac]
  change (2 : ℝ) * (3 : ℝ) + (-1 : ℝ) * (-1 : ℝ) = (7 : ℝ); norm_num
end CantorWitness

end PaperLib.Condensed.LiquidNuclear
