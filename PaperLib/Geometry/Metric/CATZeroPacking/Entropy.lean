module

public import PaperLib.Geometry.Metric.CATZeroPacking.Basic
public import PaperLib.GroupTheory.AsymptoticRigidity.MetricMargulis.Packing
public import Mathlib.Analysis.Subadditive

/-!
# Packing Entropy, Scale Invariance, and Critical Exponent of Uniform Lattices

This module defines the packing entropy (`Metric.packingEntropy`) of a pseudometric space, proves
its scale invariance (`Metric.IsPacked.packingEntropy_eq_of_pos`) and explicit logarithmic upper
bound (`Metric.IsPacked.packingEntropy_le`) on geodesically complete packed $\mathrm{CAT}(0)$
spaces, and proves Cavallucci's lattice critical-exponent theorem (`eq. (1)`): for any metrically
proper cobounded isometric group action on a geodesically complete packed $\mathrm{CAT}(0)$ space,
the normalized logarithmic orbital growth rate converges as $R \to +\infty$ (so
$\liminf = \limsup$) to `Metric.packingEntropy X r`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Packing Entropy and Upper Bounds (`Prop 2.5(ii)`) -/

section PackingEntropy

/-- The **packing entropy** $\mathrm{Ent}(X, r) \in \mathbb{R}$ of a pseudometric space $X$ at scale
$r \in \mathbb{R}$:
$$\mathrm{Ent}(X, r) = \limsup_{R \to +\infty} \frac{\log \max(1, \mathrm{Pack}(R, r))}{R}.$$
Guarding the argument of `Real.log` by `max 1 ...` ensures nonnegativity of the logarithm at all
radii, and on any geodesically complete packed $\mathrm{CAT}(0)$ space `globalPackingCard X R r` is
finite (`IsPacked.globalPackingCard_ne_top`) and $\ge 1$ for $R \ge 0$. -/
noncomputable def packingEntropy (X : Type*) [PseudoMetricSpace X] (r : ℝ) : ℝ :=
  Filter.limsup (fun R : ℝ ↦ Real.log (max 1 ((globalPackingCard X R r).toNat : ℝ)) / R)
    Filter.atTop

/-- Definitional unfolding of `Metric.packingEntropy`. -/
theorem packingEntropy_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    packingEntropy X r =
      Filter.limsup (fun R : ℝ ↦ Real.log (max 1 ((globalPackingCard X R r).toNat : ℝ)) / R)
        Filter.atTop := rfl

private lemma limsup_le_limsup_add_tendsto_zero {f g δ : ℝ → ℝ}
    (hf_cobdd : IsCoboundedUnder (· ≤ ·) atTop f)
    (hg_bdd : IsBoundedUnder (· ≤ ·) atTop g)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hle : ∀ᶠ R in atTop, f R ≤ g R + δ R) :
    Filter.limsup f atTop ≤ Filter.limsup g atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hg_ev : ∀ᶠ R in atTop, g R < Filter.limsup g atTop + ε / 2 :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε)) hg_bdd
  have hδ_ev : ∀ᶠ R in atTop, δ R < ε / 2 :=
    hδ.eventually (gt_mem_nhds (half_pos hε))
  refine limsup_le_of_le hf_cobdd ?_
  filter_upwards [hle, hg_ev, hδ_ev] with R hR hgR hδR
  linarith

private lemma isCoboundedUnder_div_nonneg {f : ℝ → ℝ}
    (hf : ∀ᶠ R in atTop, 0 ≤ f R) :
    IsCoboundedUnder (· ≤ ·) atTop f :=
  ⟨0, fun a ha ↦ by
    have ha' : ∀ᶠ R in atTop, f R ≤ a := eventually_map.mp ha
    obtain ⟨R, hR⟩ := (hf.and ha').exists
    exact hR.1.trans hR.2⟩

private lemma nonneg_log_max_one_div (n : ℕ) {R : ℝ} (hR : 0 < R) :
    0 ≤ Real.log (max 1 (n : ℝ)) / R :=
  div_nonneg (Real.log_nonneg (le_max_left 1 (n : ℝ))) hR.le

/-- **Upper bound on packing entropy (`Prop 2.5(ii)`)** at the reference scale $r_0$: in any
geodesic $(P_0, r_0)$-packed pseudometric space $X$,
`packingEntropy X r₀ ≤ Real.log (1 + P₀) / r₀`. -/
theorem IsPacked.packingEntropy_le_at_scale {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {P₀ r₀ : ℝ} (hpack : IsPacked P₀ r₀ X) :
    packingEntropy X r₀ ≤ Real.log (1 + P₀) / r₀ := by
  rw [packingEntropy_def]
  have hr₀ : 0 < r₀ := hpack.2.1
  have h1P : 1 < 1 + P₀ := by linarith [hpack.1]
  have hlog_pos : 0 < Real.log (1 + P₀) := Real.log_pos h1P
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun R : ℝ ↦ Real.log (max 1 ((globalPackingCard X R r₀).toNat : ℝ)) / R) :=
    isCoboundedUnder_div_nonneg ((eventually_gt_atTop 0).mono fun R hR ↦
      nonneg_log_max_one_div _ hR)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have htend : Tendsto (fun R : ℝ ↦ Real.log (1 + P₀) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine limsup_le_of_le hcobdd ?_
  filter_upwards [eventually_gt_atTop r₀, htend.eventually (gt_mem_nhds hε)] with R hR hεR
  have hR_pos : 0 < R := hr₀.trans hR
  have hglob : (globalPackingCard X R r₀ : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + P₀) ^ ⌈R / r₀⌉₊) :=
    hpack.globalPackingCard_le_pow_ceil R
  have hne_top : globalPackingCard X R r₀ ≠ ⊤ := by
    intro htop
    rw [htop, ENat.toENNReal_top, top_le_iff] at hglob
    exact ENNReal.ofReal_ne_top hglob
  have htoNat_le : ((globalPackingCard X R r₀).toNat : ℝ) ≤ (1 + P₀) ^ ⌈R / r₀⌉₊ := by
    have h1 : (((globalPackingCard X R r₀).toNat : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 + P₀) ^ ⌈R / r₀⌉₊) := by
      have hcast : ((globalPackingCard X R r₀).toNat : ℕ∞) = globalPackingCard X R r₀ :=
        ENat.natCast_toNat hne_top
      rw [← hcast, ENat.toENNReal_coe] at hglob
      exact hglob
    rw [← ENNReal.ofReal_natCast] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hmax_le : max 1 ((globalPackingCard X R r₀).toNat : ℝ) ≤ (1 + P₀) ^ ⌈R / r₀⌉₊ :=
    max_le (one_le_pow₀ h1P.le) htoNat_le
  have hlog_le : Real.log (max 1 ((globalPackingCard X R r₀).toNat : ℝ)) ≤
      (⌈R / r₀⌉₊ : ℝ) * Real.log (1 + P₀) := by
    calc Real.log (max 1 ((globalPackingCard X R r₀).toNat : ℝ))
        ≤ Real.log ((1 + P₀) ^ ⌈R / r₀⌉₊) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
      _ = (⌈R / r₀⌉₊ : ℝ) * Real.log (1 + P₀) := Real.log_pow _ _
  have hceil_lt : (⌈R / r₀⌉₊ : ℝ) ≤ R / r₀ + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hR_pos.le hr₀.le)).le
  have hdiv_le : Real.log (max 1 ((globalPackingCard X R r₀).toNat : ℝ)) / R ≤
      Real.log (1 + P₀) / r₀ + Real.log (1 + P₀) / R := by
    calc Real.log (max 1 ((globalPackingCard X R r₀).toNat : ℝ)) / R
        ≤ ((R / r₀ + 1) * Real.log (1 + P₀)) / R := by
          refine div_le_div_of_nonneg_right ?_ hR_pos.le
          exact hlog_le.trans (mul_le_mul_of_nonneg_right hceil_lt hlog_pos.le)
      _ = Real.log (1 + P₀) / r₀ + Real.log (1 + P₀) / R := by
          field_simp [hR_pos.ne', hr₀.ne']
  change Real.log (1 + P₀) / R < ε at hεR
  linarith

/-- Boundedness above of the packing-entropy ratio for any scale $r > 0$ in a $\mathrm{CAT}(0)$
metric space with `Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`. -/
private lemma isBoundedUnder_packingEntropy_ratio {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) {r : ℝ} (hr : 0 < r) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun R : ℝ ↦ Real.log (max 1 ((globalPackingCard X R r).toNat : ℝ)) / R) := by
  have hr₀ : 0 < r₀ := hpack.2.1
  set C : ℝ := Real.log ((⌊P₀⌋₊ + 1 : ℕ) : ℝ)
  have hC_nonneg : 0 ≤ C := Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
  set m : ℕ := 2 * (⌈Real.logb 2 (r₀ / r)⌉₊ + 1)
  refine ⟨C / r₀ + (1 + (m : ℝ)) * C, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hle_nat : (globalPackingCard X R r).toNat ≤ packingBound P₀ r₀ R r :=
    ENat.toNat_le_of_le_natCast (hpack.globalPackingCard_le_packingBound hray R hr)
  have hmax : max 1 ((globalPackingCard X R r).toNat : ℝ) ≤ (packingBound P₀ r₀ R r : ℝ) :=
    max_le (by exact_mod_cast one_le_packingBound P₀ r₀ R r) (by exact_mod_cast hle_nat)
  have hlog : Real.log (max 1 ((globalPackingCard X R r).toNat : ℝ)) ≤
      ((⌈R / r₀⌉₊ : ℝ) + (m : ℝ)) * C := by
    calc Real.log (max 1 ((globalPackingCard X R r).toNat : ℝ))
        ≤ Real.log (packingBound P₀ r₀ R r : ℝ) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
      _ = ((⌈R / r₀⌉₊ + m : ℕ) : ℝ) * C := by
          have hpb : (packingBound P₀ r₀ R r : ℝ) =
              (((⌊P₀⌋₊ + 1 : ℕ) : ℝ) ^ (⌈R / r₀⌉₊ + m)) := by
            rw [packingBound_def]
            exact Nat.cast_pow (⌊P₀⌋₊ + 1) (⌈R / r₀⌉₊ + m)
          rw [hpb, Real.log_pow]
      _ = ((⌈R / r₀⌉₊ : ℝ) + (m : ℝ)) * C := by push_cast; rfl
  have hceil : (⌈R / r₀⌉₊ : ℝ) ≤ R / r₀ + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hR_pos.le hr₀.le)).le
  calc Real.log (max 1 ((globalPackingCard X R r).toNat : ℝ)) / R
      ≤ ((R / r₀ + 1 + (m : ℝ)) * C) / R := by
        refine div_le_div_of_nonneg_right ?_ hR_pos.le
        exact hlog.trans (mul_le_mul_of_nonneg_right (by linarith) hC_nonneg)
    _ = C / r₀ + ((1 + (m : ℝ)) * C) / R := by
        field_simp [hR_pos.ne', hr₀.ne']
        ring
    _ ≤ C / r₀ + (1 + (m : ℝ)) * C := by
        have hdiv1 : ((1 + (m : ℝ)) * C) / R ≤ (1 + (m : ℝ)) * C :=
          div_le_self (by positivity) hR1
        linarith

/-- Scale comparison for global packing numbers: in a $\mathrm{CAT}(0)$ metric space with
`Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`, for any $r_1, r_2 > 0$ there exists
a constant $M \ge 1$ (independent of $R$) such that
`(globalPackingCard X R r₁).toNat ≤ M * (globalPackingCard X R r₂).toNat` for all $R \ge 0$. -/
private lemma globalPackingCard_toNat_le_mul_of_pos {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {R : ℝ}, 0 ≤ R →
      (globalPackingCard X R r₁).toNat ≤ M * (globalPackingCard X R r₂).toNat := by
  classical
  refine ⟨packingBound P₀ r₀ (2 * r₂) r₁, one_le_packingBound P₀ r₀ (2 * r₂) r₁, fun {R} hR ↦ ?_⟩
  set M := packingBound P₀ r₀ (2 * r₂) r₁
  have hne1 : globalPackingCard X R r₁ ≠ ⊤ := hpack.globalPackingCard_ne_top hray R hr₁
  have hne2 : globalPackingCard X R r₂ ≠ ⊤ := hpack.globalPackingCard_ne_top hray R hr₂
  have hle_enat : globalPackingCard X R r₁ ≤ (M : ℕ∞) * globalPackingCard X R r₂ := by
    rw [globalPackingCard_def, iSup_le_iff]
    intro x
    have hx_ne2 : ballPackingCard x R r₂ ≠ ⊤ :=
      ne_top_of_le_ne_top hne2 (ballPackingCard_le_globalPackingCard x R r₂)
    obtain ⟨F, -, -, hFcard, hFcov⟩ :=
      exists_finset_closedBall_cover_of_ballPackingCard_ne_top x hr₂ hx_ne2
    rw [ballPackingCard_le_enat_iff]
    intro S hsub hsep
    have hScov : (S : Set X) ⊆ ⋃ y ∈ F, closedBall y (2 * r₂) := hsub.trans hFcov
    have hS_union : S ⊆ F.biUnion fun y ↦ S.filter (· ∈ closedBall y (2 * r₂)) := fun z hz ↦ by
      obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hScov (Finset.mem_coe.mpr hz))
      exact Finset.mem_biUnion.mpr ⟨y, hyF, Finset.mem_filter.mpr ⟨hz, hzy⟩⟩
    have hcard_nat : S.card ≤ M * F.card := by
      calc S.card
          ≤ (F.biUnion fun y ↦ S.filter (· ∈ closedBall y (2 * r₂))).card :=
            Finset.card_le_card hS_union
        _ ≤ ∑ y ∈ F, (S.filter (· ∈ closedBall y (2 * r₂))).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ F, M := Finset.sum_le_sum fun y _ ↦ by
            have hle_y := hpack.ballPackingCard_le_packingBound hray y (2 * r₂) hr₁
            exact (ballPackingCard_le_natCast_iff.mp hle_y)
              (S.filter (· ∈ closedBall y (2 * r₂)))
              (fun z hz ↦ (Finset.mem_filter.mp hz).2)
              (hsep.subset fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp hz).1)
        _ = F.card * M := by simp
        _ = M * F.card := mul_comm _ _
    calc (S.card : ℕ∞)
        ≤ ((M * F.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard_nat
      _ = (M : ℕ∞) * (F.card : ℕ∞) := Nat.cast_mul M F.card
      _ ≤ (M : ℕ∞) * ballPackingCard x R r₂ := mul_le_mul_right hFcard (M : ℕ∞)
      _ ≤ (M : ℕ∞) * globalPackingCard X R r₂ :=
          mul_le_mul_right (ballPackingCard_le_globalPackingCard x R r₂) (M : ℕ∞)
  have hcast : ((M * (globalPackingCard X R r₂).toNat : ℕ) : ℕ∞) =
      (M : ℕ∞) * globalPackingCard X R r₂ := by
    rw [Nat.cast_mul, ENat.natCast_toNat hne2]
  exact ENat.toNat_le_of_le_natCast (hle_enat.trans_eq hcast.symm)

/-- **Scale invariance of packing entropy (`[CavS20, Corollary 4.8]`)**: in a $\mathrm{CAT}(0)$
metric space $X$ satisfying `Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`,
`packingEntropy X r₁ = packingEntropy X r₂` for all positive scales $r_1, r_2 > 0$. -/
theorem IsPacked.packingEntropy_eq_of_pos {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ} (hpack : IsPacked P₀ r₀ X)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    packingEntropy X r₁ = packingEntropy X r₂ := by
  have hle : ∀ {a b : ℝ}, 0 < a → 0 < b → packingEntropy X a ≤ packingEntropy X b :=
    fun {a b} ha hb ↦ by
      obtain ⟨M, hM1, hM_mul⟩ := globalPackingCard_toNat_le_mul_of_pos hray hpack ha hb
      have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      rw [packingEntropy_def, packingEntropy_def]
      refine limsup_le_limsup_add_tendsto_zero
        (isCoboundedUnder_div_nonneg ((eventually_gt_atTop 0).mono fun R hR ↦
          nonneg_log_max_one_div _ hR))
        (isBoundedUnder_packingEntropy_ratio hray hpack hb)
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ ↦ Real.log M / R) atTop (𝓝 0))
        ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hmul := hM_mul hR.le
      have hmax_le : max 1 ((globalPackingCard X R a).toNat : ℝ) ≤
          (M : ℝ) * max 1 ((globalPackingCard X R b).toNat : ℝ) := by
        refine max_le ?_ ?_
        · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ (M : ℝ) * max 1 ((globalPackingCard X R b).toNat : ℝ) :=
                mul_le_mul hM_pos (le_max_left _ _) zero_le_one (by positivity)
        · calc ((globalPackingCard X R a).toNat : ℝ)
              ≤ ((M * (globalPackingCard X R b).toNat : ℕ) : ℝ) := by exact_mod_cast hmul
            _ = (M : ℝ) * ((globalPackingCard X R b).toNat : ℝ) := Nat.cast_mul _ _
            _ ≤ (M : ℝ) * max 1 ((globalPackingCard X R b).toNat : ℝ) :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have hlog_le : Real.log (max 1 ((globalPackingCard X R a).toNat : ℝ)) ≤
          Real.log M + Real.log (max 1 ((globalPackingCard X R b).toNat : ℝ)) := by
        calc Real.log (max 1 ((globalPackingCard X R a).toNat : ℝ))
            ≤ Real.log ((M : ℝ) * max 1 ((globalPackingCard X R b).toNat : ℝ)) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
          _ = Real.log M + Real.log (max 1 ((globalPackingCard X R b).toNat : ℝ)) :=
              Real.log_mul (by positivity) (by positivity)
      calc Real.log (max 1 ((globalPackingCard X R a).toNat : ℝ)) / R
          ≤ (Real.log M + Real.log (max 1 ((globalPackingCard X R b).toNat : ℝ))) / R :=
            div_le_div_of_nonneg_right hlog_le hR.le
        _ = Real.log (max 1 ((globalPackingCard X R b).toNat : ℝ)) / R + Real.log M / R := by
            ring
  exact le_antisymm (hle hr₁ hr₂) (hle hr₂ hr₁)

/-- **Upper bound on packing entropy at arbitrary positive scale (`Prop 2.5(ii)`)**: in a
$\mathrm{CAT}(0)$ metric space $X$ with `Metric.HasGeodesicRayExtension` and
`Metric.IsPacked P₀ r₀ X`, `packingEntropy X r ≤ Real.log (1 + P₀) / r₀` for every $r > 0$. -/
theorem IsPacked.packingEntropy_le {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ} (hpack : IsPacked P₀ r₀ X)
    {r : ℝ} (hr : 0 < r) :
    packingEntropy X r ≤ Real.log (1 + P₀) / r₀ := by
  rw [hpack.packingEntropy_eq_of_pos hray hr hpack.2.1]
  exact hpack.packingEntropy_le_at_scale

/-- `Metric.packingEntropy X r` is nonnegative on any $\mathrm{CAT}(0)$ metric space with
`Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`. -/
theorem IsPacked.packingEntropy_nonneg {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) {r : ℝ} (hr : 0 < r) :
    0 ≤ packingEntropy X r := by
  rw [packingEntropy_def]
  exact le_limsup_of_frequently_le
    (((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ nonneg_log_max_one_div _ hR).frequently)
    (isBoundedUnder_packingEntropy_ratio hray hpack hr)

end PackingEntropy

end Metric

/-! ### Cobounded Isometric Actions and Critical Exponent of Uniform Lattices (`eq. (1)`) -/

namespace MulAction

/-- An action of `Γ` on a pseudometric space `X` is **$D$-cobounded** (cocompact of codiameter at
most $D$ when `X` is proper) if $D \ge 0$ and every closed $D$-ball meets every `Γ`-orbit, i.e.,
$\forall x, y \in X,\ \exists g \in \Gamma,\ d(g \cdot x, y) \le D$. -/
def IsCoboundedAction (D : ℝ) (Γ X : Type*) [PseudoMetricSpace X] [SMul Γ X] : Prop :=
  0 ≤ D ∧ ∀ x y : X, ∃ g : Γ, dist (g • x) y ≤ D

/-- Definitional unfolding of `MulAction.IsCoboundedAction`. -/
theorem isCoboundedAction_def (D : ℝ) (Γ X : Type*) [PseudoMetricSpace X] [SMul Γ X] :
    IsCoboundedAction D Γ X = (0 ≤ D ∧ ∀ x y : X, ∃ g : Γ, dist (g • x) y ≤ D) := rfl

/-- Unfolding characterization of `MulAction.IsCoboundedAction`. -/
@[simp, grind =]
theorem isCoboundedAction_iff {D : ℝ} {Γ X : Type*} [PseudoMetricSpace X] [SMul Γ X] :
    IsCoboundedAction D Γ X ↔ 0 ≤ D ∧ ∀ x y : X, ∃ g : Γ, dist (g • x) y ≤ D := Iff.rfl

/-- Monotonicity of `MulAction.IsCoboundedAction` in the codiameter bound $D_1 \le D_2$. -/
theorem IsCoboundedAction.mono {D₁ D₂ : ℝ} {Γ X : Type*} [PseudoMetricSpace X] [SMul Γ X]
    (hD : D₁ ≤ D₂) (h : IsCoboundedAction D₁ Γ X) : IsCoboundedAction D₂ Γ X :=
  ⟨h.1.trans hD, fun x y ↦ let ⟨g, hg⟩ := h.2 x y; ⟨g, hg.trans hD⟩⟩

/-- Constructing `MulAction.IsCoboundedAction (2 * D)` from orbit density of a single basepoint
$x_0 \in X$ under an isometric group action. -/
theorem IsCoboundedAction.of_basepoint {D : ℝ} {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] (hD : 0 ≤ D) (x₀ : X)
    (hx₀ : ∀ y : X, ∃ g : Γ, dist (g • x₀) y ≤ D) :
    IsCoboundedAction (2 * D) Γ X := by
  refine ⟨by positivity, fun x y ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := hx₀ x
  obtain ⟨g₂, hg₂⟩ := hx₀ y
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  have h1 : dist ((g₂ * g₁⁻¹) • x) (g₂ • x₀) = dist x (g₁ • x₀) := by
    rw [mul_smul, dist_smul, ← dist_smul g₁, smul_inv_smul]
  rw [dist_comm] at hg₁
  linarith [dist_triangle ((g₂ * g₁⁻¹) • x) (g₂ • x₀) y]

end MulAction

namespace Metric

section LatticeCriticalExponent

open scoped Pointwise

/-- Geodesic radial stepping in a geodesic space: if $d(z, x) \le A + B$ with $A, B \ge 0$, there
exists $w \in \overline{B}(x, A)$ with $d(z, w) \le B$. -/
private lemma exists_closedBall_mid_of_le_add {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {x z : X} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz : dist z x ≤ A + B) :
    ∃ w ∈ closedBall x A, dist z w ≤ B := by
  by_cases hzx : dist z x ≤ A
  · exact ⟨z, mem_closedBall.mpr hzx, by simpa using hB⟩
  · push Not at hzx
    have hd_pos : 0 < dist x z := by rw [dist_comm]; exact hA.trans_lt hzx
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x z
    set t : ℝ := A / dist x z
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hA hd_pos.le, (div_le_one hd_pos).mpr (by rw [dist_comm]; exact hzx.le)⟩
    refine ⟨γ t, ?_, ?_⟩
    · rw [mem_closedBall, dist_comm, hγ.dist_source_apply ht, div_mul_cancel₀ _ hd_pos.ne']
    · rw [dist_comm, hγ.dist_apply_target ht]
      calc (1 - A / dist x z) * dist x z
          = dist x z - A := by field_simp [hd_pos.ne']
        _ ≤ B := by rw [dist_comm]; linarith

/-- Under a metrically proper action, the intersection of any orbit `MulAction.orbit Γ x` with any
closed ball $\overline{B}(x, R)$ is finite, being the image of `MulAction.orbitReturnSet Γ x R`. -/
theorem finite_orbit_inter_closedBall {Γ X : Type*} [Monoid Γ] [PseudoMetricSpace X]
    [MulAction Γ X] (hprop : MulAction.IsMetricallyProperAction Γ X) (x : X) (R : ℝ) :
    (MulAction.orbit Γ x ∩ closedBall x R).Finite := by
  refine ((hprop x R).image (fun g : Γ ↦ g • x)).subset ?_
  rintro _ ⟨⟨g, rfl⟩, hgR⟩
  exact ⟨g, mem_closedBall.mp hgR, rfl⟩

/-- Under a metrically proper action, the intersection of any orbit `MulAction.orbit Γ x` with any
open ball $B(x, R)$ is finite. -/
theorem finite_orbit_inter_ball {Γ X : Type*} [Monoid Γ] [PseudoMetricSpace X]
    [MulAction Γ X] (hprop : MulAction.IsMetricallyProperAction Γ X) (x : X) (R : ℝ) :
    (MulAction.orbit Γ x ∩ ball x R).Finite :=
  (finite_orbit_inter_closedBall hprop x R).subset
    (inter_subset_inter_right _ ball_subset_closedBall)

/-- Fiber bound comparing `MulAction.orbitReturnSet Γ x R` and
`MulAction.orbit Γ x ∩ closedBall x R`: each orbit point has fiber cardinality at most
`|(MulAction.stabilizer Γ x : Set Γ)|`. -/
private lemma ncard_orbitReturnSet_le_mul_ncard_orbit_inter_closedBall {Γ X : Type*} [Group Γ]
    [PseudoMetricSpace X] [MulAction Γ X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) (x : X) (R : ℝ) :
    (MulAction.orbitReturnSet Γ x R).ncard ≤
      (MulAction.stabilizer Γ x : Set Γ).ncard *
        (MulAction.orbit Γ x ∩ closedBall x R).ncard := by
  classical
  set A := (hprop x R).toFinset
  set B := (finite_orbit_inter_closedBall hprop x R).toFinset
  set K := (hprop.finite_stabilizer x).toFinset
  have hAB : ∀ g ∈ A, g • x ∈ B := fun g hg ↦ by
    rw [Set.Finite.mem_toFinset] at hg ⊢
    exact ⟨⟨g, rfl⟩, mem_closedBall.mpr hg⟩
  have hbiUnion : A ⊆ B.biUnion (fun z ↦ A.filter (fun g ↦ g • x = z)) := fun g hg ↦
    Finset.mem_biUnion.mpr ⟨g • x, hAB g hg, Finset.mem_filter.mpr ⟨hg, rfl⟩⟩
  have hfiber : ∀ z ∈ B, (A.filter (fun g ↦ g • x = z)).card ≤ K.card := fun z _ ↦ by
    by_cases hne : (A.filter (fun g ↦ g • x = z)).Nonempty
    · obtain ⟨g₀, hg₀⟩ := hne
      have hg₀z : g₀ • x = z := (Finset.mem_filter.mp hg₀).2
      have hsub : A.filter (fun g ↦ g • x = z) ⊆ K.image (fun s ↦ g₀ * s) := fun g hg ↦ by
        have hgz : g • x = z := (Finset.mem_filter.mp hg).2
        refine Finset.mem_image.mpr ⟨g₀⁻¹ * g, ?_, by group⟩
        rw [Set.Finite.mem_toFinset, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
          mul_smul, inv_smul_eq_iff, hgz, hg₀z]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hcard : A.card ≤ K.card * B.card := by
    calc A.card
        ≤ (B.biUnion (fun z ↦ A.filter (fun g ↦ g • x = z))).card := Finset.card_le_card hbiUnion
      _ ≤ ∑ z ∈ B, (A.filter (fun g ↦ g • x = z)).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ B, K.card := Finset.sum_le_sum hfiber
      _ = B.card * K.card := by simp
      _ = K.card * B.card := mul_comm _ _
  rwa [← Set.ncard_eq_toFinset_card _ (hprop x R),
    ← Set.ncard_eq_toFinset_card _ (hprop.finite_stabilizer x),
    ← Set.ncard_eq_toFinset_card _ (finite_orbit_inter_closedBall hprop x R)] at hcard

/-- Conversely, `(MulAction.orbit Γ x ∩ closedBall x R).ncard` is bounded by
`(MulAction.orbitReturnSet Γ x R).ncard`. -/
private lemma ncard_orbit_inter_closedBall_le_ncard_orbitReturnSet {Γ X : Type*} [Monoid Γ]
    [PseudoMetricSpace X] [MulAction Γ X] (hprop : MulAction.IsMetricallyProperAction Γ X)
    (x : X) (R : ℝ) :
    (MulAction.orbit Γ x ∩ closedBall x R).ncard ≤ (MulAction.orbitReturnSet Γ x R).ncard := by
  have himg : MulAction.orbit Γ x ∩ closedBall x R ⊆
      (fun g : Γ ↦ g • x) '' MulAction.orbitReturnSet Γ x R := by
    rintro _ ⟨⟨g, rfl⟩, hgR⟩
    exact ⟨g, mem_closedBall.mp hgR, rfl⟩
  exact (Set.ncard_le_ncard himg ((hprop x R).image _)).trans (Set.ncard_image_le (hprop x R))

/-- Pointwise product inclusion for `MulAction.orbitReturnSet` under a $D$-cobounded isometric
action on a geodesic space: for all $R_1, R_2 \ge 0$,
`orbitReturnSet Γ x (R₁ + R₂) ⊆ orbitReturnSet Γ x (R₁ + D) * orbitReturnSet Γ x (R₂ + D)`. -/
private lemma orbitReturnSet_add_subset_mul {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] [MulAction Γ X] [IsIsometricSMul Γ X] {D : ℝ}
    (hcob : MulAction.IsCoboundedAction D Γ X) (x : X) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    MulAction.orbitReturnSet Γ x (R₁ + R₂) ⊆
      MulAction.orbitReturnSet Γ x (R₁ + D) * MulAction.orbitReturnSet Γ x (R₂ + D) := by
  intro g hg
  rw [MulAction.mem_orbitReturnSet_iff] at hg
  obtain ⟨w, hwR₁, hgwR₂⟩ := exists_closedBall_mid_of_le_add hR₁ hR₂ hg
  obtain ⟨h, hhw⟩ := hcob.2 x w
  refine Set.mem_mul.mpr ⟨h, ?_, h⁻¹ * g, ?_, by group⟩
  · rw [MulAction.mem_orbitReturnSet_iff]
    linarith [dist_triangle (h • x) w x, mem_closedBall.mp hwR₁]
  · rw [MulAction.mem_orbitReturnSet_iff, mul_smul, ← dist_smul h, smul_inv_smul]
    rw [dist_comm] at hhw
    linarith [dist_triangle (g • x) w (h • x)]

/-- Upper bound on `(MulAction.orbitReturnSet Γ x R).ncard` in terms of `globalPackingCard X R r`
for any positive scale $r > 0$. -/
private lemma ncard_orbitReturnSet_le_mul_globalPackingCard {Γ X : Type*} [Group Γ]
    [MetricSpace X] [TauCeti.IsCATZeroSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ} (hpack : IsPacked P₀ r₀ X)
    (hprop : MulAction.IsMetricallyProperAction Γ X) (x : X) {r R : ℝ} (hr : 0 < r) :
    (MulAction.orbitReturnSet Γ x R).ncard ≤
      (MulAction.orbitReturnSet Γ x (4 * r)).ncard * (globalPackingCard X R r).toNat := by
  classical
  have hne_glob : globalPackingCard X R r ≠ ⊤ := hpack.globalPackingCard_ne_top hray R hr
  have hne_loc : ballPackingCard x R r ≠ ⊤ :=
    ne_top_of_le_ne_top hne_glob (ballPackingCard_le_globalPackingCard x R r)
  obtain ⟨F, -, -, hFcard, hFcov⟩ :=
    exists_finset_closedBall_cover_of_ballPackingCard_ne_top x hr hne_loc
  set A := (hprop x R).toFinset
  set M := (hprop x (4 * r)).toFinset
  have hA_union : A ⊆ F.biUnion (fun y ↦ A.filter (fun g ↦ g • x ∈ closedBall y (2 * r))) :=
    fun g hg ↦ by
      have hgR : g • x ∈ closedBall x R := mem_closedBall.mpr ((hprop x R).mem_toFinset.mp hg)
      obtain ⟨y, hyF, hgy⟩ := mem_iUnion₂.mp (hFcov hgR)
      exact Finset.mem_biUnion.mpr ⟨y, hyF, Finset.mem_filter.mpr ⟨hg, hgy⟩⟩
  have hpiece : ∀ y ∈ F, (A.filter (fun g ↦ g • x ∈ closedBall y (2 * r))).card ≤ M.card :=
    fun y _ ↦ by
      by_cases hne : (A.filter (fun g ↦ g • x ∈ closedBall y (2 * r))).Nonempty
      · obtain ⟨g₀, hg₀⟩ := hne
        have hg₀y : dist (g₀ • x) y ≤ 2 * r := mem_closedBall.mp (Finset.mem_filter.mp hg₀).2
        have hsub : A.filter (fun g ↦ g • x ∈ closedBall y (2 * r)) ⊆
            M.image (fun m ↦ g₀ * m) := fun g hg ↦ by
          have hgy : dist (g • x) y ≤ 2 * r := mem_closedBall.mp (Finset.mem_filter.mp hg).2
          refine Finset.mem_image.mpr ⟨g₀⁻¹ * g, ?_, by group⟩
          rw [Set.Finite.mem_toFinset, MulAction.mem_orbitReturnSet_iff,
            mul_smul, ← dist_smul g₀, smul_inv_smul]
          linarith [dist_triangle_right (g • x) (g₀ • x) y]
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
  have hF_le : F.card ≤ (globalPackingCard X R r).toNat :=
    ENat.toNat_le_of_le_natCast <| by
      calc (F.card : ℕ∞)
          ≤ ballPackingCard x R r := hFcard
        _ ≤ globalPackingCard X R r := ballPackingCard_le_globalPackingCard x R r
        _ = ((globalPackingCard X R r).toNat : ℕ∞) := (ENat.natCast_toNat hne_glob).symm
  have hcard : A.card ≤ M.card * (globalPackingCard X R r).toNat := by
    calc A.card
        ≤ (F.biUnion (fun y ↦ A.filter (fun g ↦ g • x ∈ closedBall y (2 * r)))).card :=
          Finset.card_le_card hA_union
      _ ≤ ∑ y ∈ F, (A.filter (fun g ↦ g • x ∈ closedBall y (2 * r))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ F, M.card := Finset.sum_le_sum hpiece
      _ = F.card * M.card := by simp
      _ = M.card * F.card := mul_comm _ _
      _ ≤ M.card * (globalPackingCard X R r).toNat := Nat.mul_le_mul_left M.card hF_le
  rwa [← Set.ncard_eq_toFinset_card _ (hprop x R),
    ← Set.ncard_eq_toFinset_card _ (hprop x (4 * r))] at hcard

/-- Lower bound on `(MulAction.orbit Γ x ∩ ball x (R + 2 * D + 1)).ncard` in terms of
`(globalPackingCard X R (D + 1)).toNat` under a $D$-cobounded metrically proper isometric action. -/
private lemma globalPackingCard_toNat_le_ncard_orbit_inter_ball {Γ X : Type*} [Group Γ]
    [MetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    {D : ℝ} (hprop : MulAction.IsMetricallyProperAction Γ X)
    (hcob : MulAction.IsCoboundedAction D Γ X) (x : X) (R : ℝ) :
    (globalPackingCard X R (D + 1)).toNat ≤
      (MulAction.orbit Γ x ∩ ball x (R + 2 * D + 1)).ncard := by
  classical
  have hD : 0 ≤ D := hcob.1
  refine ENat.toNat_le_of_le_natCast ?_
  rw [globalPackingCard_def, iSup_le_iff]
  intro z
  rw [ballPackingCard_le_natCast_iff]
  intro S hSsub hSsep
  obtain ⟨g₀, hg₀⟩ := hcob.2 x z
  -- Translate z near x by g₀⁻¹, then approximate each point of g₀⁻¹ • S by an orbit point of x
  have happrox : ∀ s : S, ∃ w : (finite_orbit_inter_ball hprop x (R + 2 * D + 1)).toFinset,
      dist w.1 (g₀⁻¹ • s.1) ≤ D := fun s ↦ by
    obtain ⟨h, hh⟩ := hcob.2 x (g₀⁻¹ • s.1)
    refine ⟨⟨h • x, ?_⟩, hh⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨h, rfl⟩, mem_ball.mpr ?_⟩
    have hs_dist : dist (g₀⁻¹ • s.1) (g₀⁻¹ • z) ≤ R := by
      rw [dist_smul]
      exact mem_closedBall.mp (hSsub s.2)
    have hgz_dist : dist (g₀⁻¹ • z) x ≤ D := by
      rw [← dist_smul g₀, smul_inv_smul, dist_comm]
      exact hg₀
    have htri1 := dist_triangle (h • x) (g₀⁻¹ • s.1) (g₀⁻¹ • z)
    have htri2 := dist_triangle (h • x) (g₀⁻¹ • z) x
    linarith
  choose φ hφ using happrox
  have hinj : Function.Injective φ := fun s₁ s₂ heq ↦ by
    have hw : (φ s₁).1 = (φ s₂).1 := congrArg Subtype.val heq
    by_contra hne
    have hs_ne : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
    have hgt : 2 * (D + 1) < dist (g₀⁻¹ • s₁.1) (g₀⁻¹ • s₂.1) := by
      rw [dist_smul]
      exact hSsep s₁.1 s₁.2 s₂.1 s₂.2 hs_ne
    have hd1 : dist (φ s₁).1 (g₀⁻¹ • s₁.1) ≤ D := hφ s₁
    have hd2 : dist (φ s₁).1 (g₀⁻¹ • s₂.1) ≤ D := hw ▸ hφ s₂
    rw [dist_comm] at hd1
    linarith [dist_triangle (g₀⁻¹ • s₁.1) (φ s₁).1 (g₀⁻¹ • s₂.1)]
  have hle_card : S.card ≤ (finite_orbit_inter_ball hprop x (R + 2 * D + 1)).toFinset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hinj
  rwa [← Set.ncard_eq_toFinset_card _ (finite_orbit_inter_ball hprop x (R + 2 * D + 1))] at hle_card

private lemma ncard_mul_le_ncard' {G : Type*} [Group G] {U V : Set G} (hU : U.Finite)
    (hV : V.Finite) : (U * V).ncard ≤ U.ncard * V.ncard := by
  rw [← Set.image2_mul, ← Set.image_prod, ← Set.ncard_prod]
  exact Set.ncard_image_le (hU.prod hV)

/-- Existence of the normalized logarithmic orbital growth limit via Fekete's subadditivity lemma
on shifted orbit-return sets `MulAction.orbitReturnSet Γ x (n + 2 * D)`. -/
private lemma exists_tendsto_log_orbit_inter_ball {Γ X : Type*} [Group Γ] [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] [MulAction Γ X] [IsIsometricSMul Γ X] {D : ℝ}
    (hprop : MulAction.IsMetricallyProperAction Γ X) (hcob : MulAction.IsCoboundedAction D Γ X)
    (x : X) :
    ∃ L : ℝ,
      Tendsto (fun R : ℝ ↦ Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ)) / R)
        atTop (𝓝 L) ∧
      Tendsto (fun R : ℝ ↦ Real.log (max 1 ((MulAction.orbitReturnSet Γ x R).ncard : ℝ)) / R)
        atTop (𝓝 L) := by
  have hD : 0 ≤ D := hcob.1
  let retCard : ℝ → ℕ := fun R ↦ (MulAction.orbitReturnSet Γ x R).ncard
  have hret_pos : ∀ {R : ℝ}, 0 ≤ R → 1 ≤ retCard R := fun {R} hR ↦
    (Set.ncard_pos (hprop x R)).mpr ⟨1, MulAction.one_mem_orbitReturnSet hR x⟩
  have hret_mono : ∀ {R₁ R₂ : ℝ}, R₁ ≤ R₂ → retCard R₁ ≤ retCard R₂ := fun hR ↦
    Set.ncard_le_ncard (MulAction.orbitReturnSet_mono hR x) (hprop x _)
  let u : ℕ → ℝ := fun n ↦ Real.log (retCard ((n : ℝ) + 2 * D) : ℝ)
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n ↦
    Real.log_nonneg (by exact_mod_cast hret_pos (by positivity))
  have hsub : Subadditive u := fun m n ↦ by
    have hmul_sub : MulAction.orbitReturnSet Γ x (((m + n : ℕ) : ℝ) + 2 * D) ⊆
        MulAction.orbitReturnSet Γ x ((m : ℝ) + 2 * D) *
          MulAction.orbitReturnSet Γ x ((n : ℝ) + 2 * D) := by
      have heq1 : ((m + n : ℕ) : ℝ) + 2 * D = ((m : ℝ) + D) + ((n : ℝ) + D) := by push_cast; ring
      have heq2 : (m : ℝ) + D + D = (m : ℝ) + 2 * D := by ring
      have heq3 : (n : ℝ) + D + D = (n : ℝ) + 2 * D := by ring
      rw [heq1, ← heq2, ← heq3]
      exact orbitReturnSet_add_subset_mul hcob x (by positivity) (by positivity)
    have hfin_m := hprop x ((m : ℝ) + 2 * D)
    have hfin_n := hprop x ((n : ℝ) + 2 * D)
    have hncard_le : retCard (((m + n : ℕ) : ℝ) + 2 * D) ≤
        retCard ((m : ℝ) + 2 * D) * retCard ((n : ℝ) + 2 * D) :=
      (Set.ncard_le_ncard hmul_sub (Set.Finite.mul hfin_m hfin_n)).trans
        (ncard_mul_le_ncard' hfin_m hfin_n)
    have hm1 : (1 : ℝ) ≤ (retCard ((m : ℝ) + 2 * D) : ℝ) :=
      by exact_mod_cast hret_pos (by positivity)
    have hn1 : (1 : ℝ) ≤ (retCard ((n : ℝ) + 2 * D) : ℝ) :=
      by exact_mod_cast hret_pos (by positivity)
    calc u (m + n)
        ≤ Real.log ((retCard ((m : ℝ) + 2 * D) : ℝ) * (retCard ((n : ℝ) + 2 * D) : ℝ)) := by
          refine Real.log_le_log ?_ ?_
          · exact_mod_cast hret_pos (by positivity)
          · exact_mod_cast hncard_le
      _ = u m + u n := Real.log_mul (by positivity) (by positivity)
  have hbdd : BddBelow (range fun n : ℕ ↦ u n / (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)⟩
  have hu_tendsto : Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 hsub.lim) :=
    hsub.tendsto_lim hbdd
  have hL_nonneg : 0 ≤ hsub.lim :=
    ge_of_tendsto' hu_tendsto fun n ↦ div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)
  -- First show retCard ratio tends to hsub.lim
  have hret_tendsto :
      Tendsto (fun R : ℝ ↦ Real.log (max 1 (retCard R : ℝ)) / R) atTop (𝓝 hsub.lim) := by
    -- Upper bound: R ≤ ⌈R⌉₊ + 2 * D
    have hceil_ratio : Tendsto (fun R : ℝ ↦ (⌈R⌉₊ : ℝ) / R) atTop (𝓝 1) := by
      have hhi_1 : Tendsto (fun R : ℝ ↦ 1 + (1 : ℝ) / R) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ ↦ (1 : ℝ) / R) atTop (𝓝 0))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_1
        ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ (one_le_div hR).mpr (Nat.le_ceil R))
        ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
      calc (⌈R⌉₊ : ℝ) / R ≤ (R + 1) / R :=
            div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hR.le).le hR.le
        _ = 1 + (1 : ℝ) / R := by field_simp [hR.ne']
    have hupper_fun : Tendsto (fun R : ℝ ↦ (u ⌈R⌉₊ / (⌈R⌉₊ : ℝ)) * ((⌈R⌉₊ : ℝ) / R))
        atTop (𝓝 hsub.lim) := by
      simpa using (hu_tendsto.comp tendsto_nat_ceil_atTop).mul hceil_ratio
    -- Lower bound: for R > 2 * D + 2, k(R) = ⌊R - 2 * D⌋₊ satisfies k + 2 * D ≤ R
    let k : ℝ → ℕ := fun R ↦ ⌊R - 2 * D⌋₊
    have hk_atTop : Tendsto k atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hk_ratio : Tendsto (fun R : ℝ ↦ (k R : ℝ) / R) atTop (𝓝 1) := by
      have hlo : Tendsto (fun R : ℝ ↦ 1 - (2 * D + 1) / R) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ 2 * D + 1) atTop (𝓝 (2 * D + 1))).div_atTop
            tendsto_id)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
        ((eventually_gt_atTop (2 * D + 1)).mono fun R hR ↦ ?_)
        ((eventually_gt_atTop (2 * D + 1)).mono fun R hR ↦ ?_)
      · have hR_pos : 0 < R := by linarith
        have hlt : R - 2 * D - 1 < (k R : ℝ) := Nat.sub_one_lt_floor (R - 2 * D)
        calc 1 - (2 * D + 1) / R = (R - 2 * D - 1) / R := by field_simp [hR_pos.ne']; ring
          _ ≤ (k R : ℝ) / R := div_le_div_of_nonneg_right hlt.le hR_pos.le
      · have hR_pos : 0 < R := by linarith
        have hle : (k R : ℝ) ≤ R := (Nat.floor_le (by linarith)).trans (by linarith)
        exact (div_le_one hR_pos).mpr hle
    have hlower_fun : Tendsto (fun R : ℝ ↦ (u (k R) / (k R : ℝ)) * ((k R : ℝ) / R))
        atTop (𝓝 hsub.lim) := by
      simpa using (hu_tendsto.comp hk_atTop).mul hk_ratio
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_fun hupper_fun
      ((eventually_gt_atTop (2 * D + 2)).mono fun R hR ↦ ?_)
      ((eventually_gt_atTop (2 * D + 2)).mono fun R hR ↦ ?_)
    · have hR_pos : 0 < R := by linarith
      have hk_pos : 0 < (k R : ℝ) := by
        have : 1 < R - 2 * D := by linarith
        have : 0 < R - 2 * D - 1 := by linarith
        exact this.trans (Nat.sub_one_lt_floor (R - 2 * D))
      have hk_le : (k R : ℝ) + 2 * D ≤ R := by linarith [Nat.floor_le (by linarith : 0 ≤ R - 2 * D)]
      have hmax_eq : max 1 (retCard R : ℝ) = (retCard R : ℝ) :=
        max_eq_right (by exact_mod_cast hret_pos hR_pos.le)
      have hul : u (k R) ≤ Real.log (max 1 (retCard R : ℝ)) := by
        rw [hmax_eq]
        exact Real.log_le_log (by exact_mod_cast hret_pos (by positivity))
          (by exact_mod_cast hret_mono hk_le)
      calc (u (k R) / (k R : ℝ)) * ((k R : ℝ) / R)
          = u (k R) / R := by field_simp [hk_pos.ne', hR_pos.ne']
        _ ≤ Real.log (max 1 (retCard R : ℝ)) / R := div_le_div_of_nonneg_right hul hR_pos.le
    · have hR_pos : 0 < R := by linarith
      have hc_pos : 0 < (⌈R⌉₊ : ℝ) := hR_pos.trans_le (Nat.le_ceil R)
      have hc_le : R ≤ (⌈R⌉₊ : ℝ) + 2 * D := by linarith [Nat.le_ceil R]
      have hmax_eq : max 1 (retCard R : ℝ) = (retCard R : ℝ) :=
        max_eq_right (by exact_mod_cast hret_pos hR_pos.le)
      have hur : Real.log (max 1 (retCard R : ℝ)) ≤ u ⌈R⌉₊ := by
        rw [hmax_eq]
        exact Real.log_le_log (by exact_mod_cast hret_pos hR_pos.le)
          (by exact_mod_cast hret_mono hc_le)
      calc Real.log (max 1 (retCard R : ℝ)) / R
          ≤ u ⌈R⌉₊ / R := div_le_div_of_nonneg_right hur hR_pos.le
        _ = (u ⌈R⌉₊ / (⌈R⌉₊ : ℝ)) * ((⌈R⌉₊ : ℝ) / R) := by field_simp [hc_pos.ne', hR_pos.ne']
  -- Now deduce orbit ∩ ball ratio tends to hsub.lim via stabilizer fiber bound and R - 1 < R
  refine ⟨hsub.lim, ?_, hret_tendsto⟩
  set K₀ : ℕ := (MulAction.stabilizer Γ x : Set Γ).ncard
  have hK₀_pos : 1 ≤ K₀ :=
    (Set.ncard_pos (hprop.finite_stabilizer x)).mpr ⟨1, one_mem _⟩
  have hlo_orb : Tendsto (fun R : ℝ ↦
      (Real.log (max 1 (retCard (R - 1) : ℝ)) / (R - 1)) * ((R - 1) / R) - Real.log K₀ / R)
      atTop (𝓝 hsub.lim) := by
    have hshift : Tendsto (fun R : ℝ ↦ Real.log (max 1 (retCard (R - 1) : ℝ)) / (R - 1))
        atTop (𝓝 hsub.lim) :=
      hret_tendsto.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hrat1 : Tendsto (fun R : ℝ ↦ (R - 1) / R) atTop (𝓝 1) := by
      have h1 : Tendsto (fun R : ℝ ↦ 1 - 1 / R) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id :
          Tendsto (fun R : ℝ ↦ (1 : ℝ) / R) atTop (𝓝 0))
      refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
      field_simp [hR.ne']
    have herr : Tendsto (fun R : ℝ ↦ Real.log K₀ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (hshift.mul hrat1).sub herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_orb hret_tendsto
    ((eventually_gt_atTop (2 : ℝ)).mono fun R hR ↦ ?_)
    ((eventually_gt_atTop (2 : ℝ)).mono fun R hR ↦ ?_)
  · have hR_pos : 0 < R := by linarith
    have hR1_pos : 0 < R - 1 := by linarith
    have hfib : retCard (R - 1) ≤ K₀ * (MulAction.orbit Γ x ∩ ball x R).ncard := by
      calc retCard (R - 1)
          ≤ K₀ * (MulAction.orbit Γ x ∩ closedBall x (R - 1)).ncard :=
            ncard_orbitReturnSet_le_mul_ncard_orbit_inter_closedBall hprop x (R - 1)
        _ ≤ K₀ * (MulAction.orbit Γ x ∩ ball x R).ncard :=
            Nat.mul_le_mul_left K₀ <| Set.ncard_le_ncard
              (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))
              (finite_orbit_inter_ball hprop x R)
    have hmax_ret : max 1 (retCard (R - 1) : ℝ) ≤
        (K₀ : ℝ) * max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ) := by
      rw [max_eq_right (by exact_mod_cast hret_pos hR1_pos.le)]
      calc (retCard (R - 1) : ℝ)
          ≤ ((K₀ * (MulAction.orbit Γ x ∩ ball x R).ncard : ℕ) : ℝ) := by exact_mod_cast hfib
        _ = (K₀ : ℝ) * ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ) := Nat.cast_mul _ _
        _ ≤ (K₀ : ℝ) * max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hK₀_real : (0 : ℝ) < K₀ := by exact_mod_cast hK₀_pos
    have hlog : Real.log (max 1 (retCard (R - 1) : ℝ)) - Real.log K₀ ≤
        Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ)) := by
      have hle := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_ret
      rw [Real.log_mul hK₀_real.ne' (by positivity)] at hle
      linarith
    calc (Real.log (max 1 (retCard (R - 1) : ℝ)) / (R - 1)) * ((R - 1) / R) - Real.log K₀ / R
        = (Real.log (max 1 (retCard (R - 1) : ℝ)) - Real.log K₀) / R := by
          field_simp [hR_pos.ne', hR1_pos.ne']
      _ ≤ Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ)) / R :=
          div_le_div_of_nonneg_right hlog hR_pos.le
  · have hR_pos : 0 < R := by linarith
    have hle_nat : (MulAction.orbit Γ x ∩ ball x R).ncard ≤ retCard R := by
      calc (MulAction.orbit Γ x ∩ ball x R).ncard
          ≤ (MulAction.orbit Γ x ∩ closedBall x R).ncard :=
            Set.ncard_le_ncard (inter_subset_inter_right _ ball_subset_closedBall)
              (finite_orbit_inter_closedBall hprop x R)
        _ ≤ retCard R := ncard_orbit_inter_closedBall_le_ncard_orbitReturnSet hprop x R
    have hmax_le : max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ) ≤ max 1 (retCard R : ℝ) :=
      max_le_max_left 1 (by exact_mod_cast hle_nat)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le) hR_pos.le

/-- **Cavallucci's Lattice Critical-Exponent Theorem (Cavallucci 2021)**:
for any metrically proper $D$-cobounded isometric group action of $\Gamma$ on a $\mathrm{CAT}(0)$
metric space $X$ satisfying `Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`, for
every basepoint $x \in X$ and every positive scale $r > 0$, the normalized logarithmic orbital
growth rate $\frac{1}{R} \log \max(1, \#(\Gamma x \cap B(x, R)))$ converges as $R \to +\infty$ to
`Metric.packingEntropy X r`. In particular, the $\liminf$ and $\limsup$ coincide and both equal
`Metric.packingEntropy X r`. -/
theorem IsPacked.tendsto_log_ncard_orbit_inter_ball_div {Γ X : Type*} [Group Γ] [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    (hray : HasGeodesicRayExtension X) {P₀ r₀ D : ℝ} (hpack : IsPacked P₀ r₀ X)
    (hprop : MulAction.IsMetricallyProperAction Γ X) (hcob : MulAction.IsCoboundedAction D Γ X)
    (x : X) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun R : ℝ ↦ Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ)) / R)
      atTop (𝓝 (packingEntropy X r)) := by
  obtain ⟨L, hL_orb, hL_ret⟩ := exists_tendsto_log_orbit_inter_ball hprop hcob x
  suffices hLp : packingEntropy X r = L by rwa [hLp]
  have hD : 0 ≤ D := hcob.1
  have hrD : 0 < D + 1 := by linarith
  rw [hpack.packingEntropy_eq_of_pos hray hr hrD, packingEntropy_def]
  -- Show globalPackingCard ratio at scale D + 1 also converges to L!
  have hglob_tendsto : Tendsto
      (fun R : ℝ ↦ Real.log (max 1 ((globalPackingCard X R (D + 1)).toNat : ℝ)) / R)
      atTop (𝓝 L) := by
    set M₀ : ℕ := (MulAction.orbitReturnSet Γ x (4 * (D + 1))).ncard
    have hM₀_pos : 1 ≤ M₀ :=
      (Set.ncard_pos (hprop x (4 * (D + 1)))).mpr
        ⟨1, MulAction.one_mem_orbitReturnSet (by positivity) x⟩
    have hM₀_real : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_pos
    have hlo_g : Tendsto
        (fun R : ℝ ↦ Real.log (max 1 ((MulAction.orbitReturnSet Γ x R).ncard : ℝ)) / R -
          Real.log M₀ / R)
        atTop (𝓝 L) := by
      simpa using hL_ret.sub (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun R : ℝ ↦ Real.log M₀ / R) atTop (𝓝 0))
    have hhi_g : Tendsto
        (fun R : ℝ ↦ (Real.log (max 1
          ((MulAction.orbit Γ x ∩ ball x (R + (2 * D + 1))).ncard : ℝ)) /
          (R + (2 * D + 1))) * ((R + (2 * D + 1)) / R))
        atTop (𝓝 L) := by
      have hshift : Tendsto
          (fun R : ℝ ↦ Real.log (max 1
            ((MulAction.orbit Γ x ∩ ball x (R + (2 * D + 1))).ncard : ℝ)) / (R + (2 * D + 1)))
          atTop (𝓝 L) :=
        hL_orb.comp (tendsto_id.atTop_add tendsto_const_nhds)
      have hrat : Tendsto (fun R : ℝ ↦ (R + (2 * D + 1)) / R) atTop (𝓝 1) := by
        have h1 : Tendsto (fun R : ℝ ↦ 1 + (2 * D + 1) / R) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id :
            Tendsto (fun R : ℝ ↦ (2 * D + 1) / R) atTop (𝓝 0))
        refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
        field_simp [hR.ne']
      simpa using hshift.mul hrat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_g hhi_g
      ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
      ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    · have hle_nat := ncard_orbitReturnSet_le_mul_globalPackingCard hray hpack hprop x hrD (R := R)
      have hret1 : 1 ≤ (MulAction.orbitReturnSet Γ x R).ncard :=
        (Set.ncard_pos (hprop x R)).mpr ⟨1, MulAction.one_mem_orbitReturnSet hR.le x⟩
      have hmax_le : max 1 ((MulAction.orbitReturnSet Γ x R).ncard : ℝ) ≤
          (M₀ : ℝ) * max 1 ((globalPackingCard X R (D + 1)).toNat : ℝ) := by
        rw [max_eq_right (by exact_mod_cast hret1)]
        calc ((MulAction.orbitReturnSet Γ x R).ncard : ℝ)
            ≤ ((M₀ * (globalPackingCard X R (D + 1)).toNat : ℕ) : ℝ) := by exact_mod_cast hle_nat
          _ = (M₀ : ℝ) * ((globalPackingCard X R (D + 1)).toNat : ℝ) := Nat.cast_mul _ _
          _ ≤ (M₀ : ℝ) * max 1 ((globalPackingCard X R (D + 1)).toNat : ℝ) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hM₀_real.le
      have hlog : Real.log (max 1 ((MulAction.orbitReturnSet Γ x R).ncard : ℝ)) - Real.log M₀ ≤
          Real.log (max 1 ((globalPackingCard X R (D + 1)).toNat : ℝ)) := by
        have hle := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
        rw [Real.log_mul hM₀_real.ne' (by positivity)] at hle
        linarith
      calc Real.log (max 1 ((MulAction.orbitReturnSet Γ x R).ncard : ℝ)) / R - Real.log M₀ / R
          = (Real.log (max 1 ((MulAction.orbitReturnSet Γ x R).ncard : ℝ)) - Real.log M₀) / R :=
            (sub_div _ _ _).symm
        _ ≤ Real.log (max 1 ((globalPackingCard X R (D + 1)).toNat : ℝ)) / R :=
            div_le_div_of_nonneg_right hlog hR.le
    · have hR_shift_pos : 0 < R + (2 * D + 1) := by linarith
      have hle_nat := globalPackingCard_toNat_le_ncard_orbit_inter_ball hprop hcob x R
      have hmax_le : max 1 ((globalPackingCard X R (D + 1)).toNat : ℝ) ≤
          max 1 ((MulAction.orbit Γ x ∩ ball x (R + (2 * D + 1))).ncard : ℝ) := by
        rw [show R + (2 * D + 1) = R + 2 * D + 1 by ring]
        exact max_le_max_left 1 (by exact_mod_cast hle_nat)
      have hlog_le : Real.log (max 1 ((globalPackingCard X R (D + 1)).toNat : ℝ)) ≤
          Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x (R + (2 * D + 1))).ncard : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
      calc Real.log (max 1 ((globalPackingCard X R (D + 1)).toNat : ℝ)) / R
          ≤ Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x (R + (2 * D + 1))).ncard : ℝ)) / R :=
            div_le_div_of_nonneg_right hlog_le hR.le
        _ = (Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x (R + (2 * D + 1))).ncard : ℝ)) /
              (R + (2 * D + 1))) * ((R + (2 * D + 1)) / R) := by
            field_simp [hR.ne', hR_shift_pos.ne']
  exact hglob_tendsto.limsup_eq

/-- **Cavallucci's Lattice Critical-Exponent Formula (`eq. (1)` — `limsup` and `liminf` form)**:
for any metrically proper $D$-cobounded isometric group action of $\Gamma$ on a $\mathrm{CAT}(0)$
metric space $X$ with `Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`,
`packingEntropy X r` equals both the `limsup` and the `liminf` as $R \to +\infty$ of
$\frac{1}{R} \log \max(1, \#(\Gamma x \cap B(x, R)))$. -/
theorem IsPacked.packingEntropy_eq_limsup_and_liminf_orbit_inter_ball {Γ X : Type*} [Group Γ]
    [MetricSpace X] [TauCeti.IsCATZeroSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    (hray : HasGeodesicRayExtension X) {P₀ r₀ D : ℝ} (hpack : IsPacked P₀ r₀ X)
    (hprop : MulAction.IsMetricallyProperAction Γ X) (hcob : MulAction.IsCoboundedAction D Γ X)
    (x : X) {r : ℝ} (hr : 0 < r) :
    packingEntropy X r =
        Filter.limsup
          (fun R : ℝ ↦ Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ)) / R)
          atTop ∧
      Filter.liminf
          (fun R : ℝ ↦ Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ)) / R)
          atTop =
        Filter.limsup
          (fun R : ℝ ↦ Real.log (max 1 ((MulAction.orbit Γ x ∩ ball x R).ncard : ℝ)) / R)
          atTop := by
  have ht := hpack.tendsto_log_ncard_orbit_inter_ball_div hray hprop hcob x hr
  exact ⟨ht.limsup_eq.symm, ht.liminf_eq.trans ht.limsup_eq.symm⟩

end LatticeCriticalExponent

end Metric
