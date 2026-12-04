/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCollar
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianRadial
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential

/-!
# Global $k$-Subharmonic Approximation, Universal Wolff Reduction, and Supercritical Bound

This module builds on `KHessianCollar` and `KHessianMollifier` to establish:

1. **Universal Reduction Theorem** (`wolffBound_of_fixedScale_smooth_wolffBound`): reduces the full
   Labutin–Phuc–Verbitsky truncated Wolff potential upper bound for weak Dirichlet solutions on
   bounded uniformly $(k - 1)$-convex $C^2$ domains to a fixed-scale smooth Wolff upper bound on
   bounded open $U \Subset D$ with $\mathrm{vol}(\partial U) = 0$ and
   $v \in C^\infty(\mathbb{R}^N)$.
2. **Supercritical ($2k > N$) Wolff bound** (`labutin_phucVerbitsky_supercritical`): proved
   immediately by combining the Universal Reduction Theorem with `supercritical_smooth_bound`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Polynomial Set Topology
open scoped CompactlySupported ENNReal NNReal Matrix Matrix.Norms.Operator RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 4. Global 3-Region Smooth Approximation, Vague Limits, and Universal Reduction -/

section UniversalReduction

variable {N : ℕ}

/-- Any bounded nonempty open subset of $\mathbb{R}^N$ ($N \ge 1$) has nonempty frontier. -/
private lemma frontier_nonempty_of_isOpen_isBounded_nonempty (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  by_contra hEmp
  rw [Set.not_nonempty_iff_eq_empty] at hEmp
  have hcl : closure Ω = Ω := subset_antisymm (fun x hx ↦ by
    by_contra hxΩ
    exact Set.notMem_empty x (hEmp ▸ ⟨hx, fun hxI ↦ hxΩ (interior_subset hxI)⟩)) subset_closure
  have hclopen : IsClopen Ω := ⟨hcl ▸ isClosed_closure, hΩo⟩
  have hΩ_univ : Ω = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hΩne.ne_empty
  rw [hΩ_univ] at hΩb
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have hmem : ((max R 0 + 1) • e₀) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
    hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < max R 0 + 1)] at hmem
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [he₀, mul_one] at hmem
  linarith [le_max_left R 0]

/-- Countably many level sets of a continuous function inside a finite-volume set can have positive
Lebesgue measure; hence in any nonempty open interval $(a, b)$ there exists $s \in (a, b)$ with
$\mathrm{vol}(\{x \in \Omega : \rho(x) = -s\}) = 0$. -/
private lemma exists_level_measure_zero {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩm : MeasurableSet Ω) (hΩvol : volume Ω < ⊤)
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ : Continuous ρ)
    {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Set.Ioo a b, volume {x ∈ Ω | ρ x = -s} = 0 := by
  let L : ℝ → Set (EuclideanSpace ℝ (Fin N)) := fun s ↦ {x ∈ Ω | ρ x = -s}
  have hLm : ∀ s, MeasurableSet (L s) := fun s ↦
    hΩm.inter (isClosed_eq hρ continuous_const).measurableSet
  have hdisj : Pairwise (Disjoint on L) := fun s₁ s₂ hne ↦ by
    change Disjoint (L s₁) (L s₂)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hne (neg_injective (hx1.2.symm.trans hx2.2))
  let E : Set ℝ := {s | 0 < volume (L s)}
  have hE_count : E.Countable := by
    have hEq : E = ⋃ n : ℕ, {s | ((n : ℝ≥0∞) + 1)⁻¹ ≤ volume (L s)} := by
      ext s
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hpos
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
        exact ⟨n, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le⟩
      · rintro ⟨n, hn⟩
        exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) hn
    rw [hEq]
    refine Set.countable_iUnion fun n ↦ ?_
    set En : Set ℝ := {s | ((n : ℝ≥0∞) + 1)⁻¹ ≤ volume (L s)}
    have hEn_fin : En.Finite := by
      by_contra hinf
      obtain ⟨F, hFsub, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf
        (Nat.floor (volume Ω).toReal * (n + 1) + n + 2))
      have hsum_le : ∑ s ∈ F, volume (L s) ≤ volume Ω := by
        rw [← measure_biUnion_finset (fun s₁ _ s₂ _ hne ↦ hdisj hne) (fun s _ ↦ hLm s)]
        exact measure_mono fun x hx ↦ by
          rcases Set.mem_iUnion₂.mp hx with ⟨s, _, hs⟩; exact hs.1
      have hsum_ge : (F.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ ∑ s ∈ F, volume (L s) := by
        calc (F.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹
            = ∑ _ ∈ F, ((n : ℝ≥0∞) + 1)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ F, volume (L s) := Finset.sum_le_sum fun s hs ↦ hFsub hs
      have hle_fin : ((F.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹).toReal ≤ (volume Ω).toReal :=
        ENNReal.toReal_mono hΩvol.ne (hsum_ge.trans hsum_le)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one, hFcard] at hle_fin
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle_fin hn_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one] at hmul
      have hfl : (volume Ω).toReal < (Nat.floor (volume Ω).toReal : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      push_cast at hmul
      nlinarith
    exact hEn_fin.countable
  have hIoo_uncount : ¬ (Set.Ioo a b).Countable := by
    intro hc
    have h0 : volume (Set.Ioo a b) = 0 := hc.measure_zero volume
    rw [Real.volume_Ioo] at h0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h0
  have hdiff : (Set.Ioo a b \ E).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hIoo_uncount (hE_count.mono hemp)
  obtain ⟨s, hsI, hsE⟩ := hdiff
  refine ⟨s, hsI, ?_⟩
  exact le_antisymm (le_of_not_gt hsE) zero_le

/-- For any finite measure $\mu$ on $\mathbb{R}^N$, at most countably many spheres centered at $x_0$
have positive $\mu$-measure, so a.e. $t > 0$ satisfies
$\mu(\overline{B(x_0, t)}) = \mu(B(x_0, t))$. -/
private lemma ae_measure_closedBall_eq_ball {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : μ Set.univ < ⊤) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ∀ᵐ t : ℝ ∂volume, 0 < t → μ (Metric.closedBall x₀ t) = μ (Metric.ball x₀ t) := by
  let E : Set ℝ := {t | 0 < μ (Metric.sphere x₀ t)}
  have hdisj : Pairwise (Disjoint on fun t : ℝ ↦ Metric.sphere x₀ t) := fun t₁ t₂ hne ↦ by
    change Disjoint (Metric.sphere x₀ t₁) (Metric.sphere x₀ t₂)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [Metric.mem_sphere] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  have hE_count : E.Countable := by
    have hEq : E = ⋃ n : ℕ, {t | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ (Metric.sphere x₀ t)} := by
      ext t
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hpos
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
        exact ⟨n, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le⟩
      · rintro ⟨n, hn⟩
        exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) hn
    rw [hEq]
    refine Set.countable_iUnion fun n ↦ ?_
    set En : Set ℝ := {t | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ (Metric.sphere x₀ t)}
    have hEn_fin : En.Finite := by
      by_contra hinf
      obtain ⟨F, hFsub, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf
        (Nat.floor (μ Set.univ).toReal * (n + 1) + n + 2))
      have hsum_le : ∑ t ∈ F, μ (Metric.sphere x₀ t) ≤ μ Set.univ := by
        rw [← measure_biUnion_finset (fun t₁ _ t₂ _ hne ↦ hdisj hne)
          (fun t _ ↦ Metric.isClosed_sphere.measurableSet)]
        exact measure_mono (Set.subset_univ _)
      have hsum_ge : (F.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ ∑ t ∈ F, μ (Metric.sphere x₀ t) := by
        calc (F.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹
            = ∑ _ ∈ F, ((n : ℝ≥0∞) + 1)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ t ∈ F, μ (Metric.sphere x₀ t) := Finset.sum_le_sum fun t ht ↦ hFsub ht
      have hle_fin : ((F.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹).toReal ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono hμ.ne (hsum_ge.trans hsum_le)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one, hFcard] at hle_fin
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle_fin hn_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one] at hmul
      have hfl : (μ Set.univ).toReal < (Nat.floor (μ Set.univ).toReal : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      push_cast at hmul
      nlinarith
    exact hEn_fin.countable
  have hE_ae : ∀ᵐ t : ℝ ∂volume, t ∉ E :=
    compl_mem_ae_iff.mpr (by simpa using hE_count.measure_zero volume)
  filter_upwards [hE_ae] with t ht _
  have hs0 : μ (Metric.sphere x₀ t) = 0 := le_antisymm (le_of_not_gt ht) zero_le
  refine le_antisymm ?_ (measure_mono Metric.ball_subset_closedBall)
  calc μ (Metric.closedBall x₀ t)
      = μ (Metric.ball x₀ t ∪ Metric.sphere x₀ t) := by rw [Metric.ball_union_sphere]
    _ ≤ μ (Metric.ball x₀ t) + μ (Metric.sphere x₀ t) := measure_union_le _ _
    _ = μ (Metric.ball x₀ t) := by rw [hs0, add_zero]

/-- Vague upper semicontinuity on compact subsets of an open set $\Omega$: if
$\mu_m \rightharpoonup \mu$ vaguely on $\Omega$ with $\mu_m(K_0), \mu(\Omega) < \infty$, then for
every compact $K \subseteq \Omega$
and open $V$ with $K \subseteq V \subseteq \Omega$, $\limsup_m \mu_m(K) \le \mu(V)$. -/
private lemma limsup_measure_compact_le_of_tendstoVaguelyOn
    {Ω K V : Set (EuclideanSpace ℝ (Fin N))} (hVo : IsOpen V) (hKc : IsCompact K)
    (hKV : K ⊆ V) (hVΩ : V ⊆ Ω)
    {μSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμSeq_fin : ∀ m, ∀ L : Set (EuclideanSpace ℝ (Fin N)), IsCompact L → L ⊆ Ω → μSeq m L < ⊤)
    (hμ_fin : ∀ L : Set (EuclideanSpace ℝ (Fin N)), IsCompact L → L ⊆ Ω → μ L < ⊤)
    (hvague : TendstoVaguelyOn Ω μSeq μ) :
    Filter.limsup (fun m ↦ μSeq m K) atTop ≤ μ V := by
  obtain ⟨χ, hχ1, hχcomp, hχsub, hχrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKc hVo hKV
  let φ : C_c(EuclideanSpace ℝ (Fin N), ℝ) := ⟨χ, hχcomp⟩
  have hφ_int : ∀ {η : Measure (EuclideanSpace ℝ (Fin N))},
      (∀ L, IsCompact L → L ⊆ Ω → η L < ⊤) → Integrable φ (η.restrict Ω) := fun {η} hη ↦ by
    refine ⟨φ.continuous.aestronglyMeasurable, ?_⟩
    have hpt : ∀ x, ‖φ x‖ₑ ≤ (tsupport φ).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x :=
      fun x ↦ by
        by_cases hx : x ∈ tsupport φ
        · rw [Set.indicator_of_mem hx, Pi.one_apply, show φ x = χ x from rfl,
            Real.eNorm_eq_ofReal (hχrange x).1]
          exact ENNReal.ofReal_le_one.mpr (hχrange x).2
        · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, eNorm_zero]
    exact ((lintegral_mono_set (Set.subset_univ Ω)).trans ((lintegral_mono hpt).trans_eq
      (by simp [lintegral_indicator (isClosed_tsupport _).measurableSet]))).trans_lt
      (hη _ φ.hasCompactSupport (hχsub.trans hVΩ))
  have hK_le : ∀ m, μSeq m K ≤ ENNReal.ofReal (∫ x in Ω, φ x ∂(μSeq m)) := fun m ↦ by
    have hlint := (ofReal_integral_eq_lintegral_ofReal (hφ_int (hμSeq_fin m))
      (Eventually.of_forall fun x ↦ (hχrange x).1) (μ := (μSeq m).restrict Ω)).symm
    rw [← hlint]
    exact (by simp : μSeq m K = ∫⁻ _ in K, (1 : ℝ≥0∞) ∂(μSeq m)).trans_le
      ((setLIntegral_mono' hKc.measurableSet fun x hx ↦ by
        rw [show φ x = 1 from hχ1 hx, ENNReal.ofReal_one]).trans
        (lintegral_mono_set (hKV.trans hVΩ)))
  have hV_ge : ENNReal.ofReal (∫ x in Ω, φ x ∂μ) ≤ μ V := by
    have hlint := (ofReal_integral_eq_lintegral_ofReal (hφ_int hμ_fin)
      (Eventually.of_forall fun x ↦ (hχrange x).1) (μ := μ.restrict Ω)).symm
    rw [← hlint]
    have hpt : ∀ x, ENNReal.ofReal (φ x) ≤
        V.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x := fun x ↦ by
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact ENNReal.ofReal_le_one.mpr (hχrange x).2
      · rw [Set.indicator_of_notMem hx,
          show φ x = 0 from image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχsub h),
          ENNReal.ofReal_zero]
    exact (lintegral_mono_set (Set.subset_univ Ω)).trans ((lintegral_mono hpt).trans_eq
      (by simp [lintegral_indicator hVo.measurableSet]))
  have htend : Tendsto (fun m ↦ ENNReal.ofReal (∫ x in Ω, φ x ∂(μSeq m))) atTop
      (𝓝 (ENNReal.ofReal (∫ x in Ω, φ x ∂μ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendstoVaguelyOn_iff ..).mp hvague φ (hχsub.trans hVΩ))
  calc Filter.limsup (fun m ↦ μSeq m K) atTop
      ≤ Filter.limsup (fun m ↦ ENNReal.ofReal (∫ x in Ω, φ x ∂(μSeq m))) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hK_le)
    _ = ENNReal.ofReal (∫ x in Ω, φ x ∂μ) := htend.limsup_eq
    _ ≤ μ V := hV_ge

/-- Bounded reverse Fatou lemma for `ℝ≥0∞`-valued measurable functions on a finite-measure space. -/
private lemma limsup_lintegral_le_of_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ < ⊤) {B : ℝ≥0∞} (hB : B ≠ ⊤) {f : ℕ → α → ℝ≥0∞}
    (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, f m x ≤ B) :
    Filter.limsup (fun m ↦ ∫⁻ x, f m x ∂μ) atTop ≤
      ∫⁻ x, Filter.limsup (fun m ↦ f m x) atTop ∂μ := by
  have hB_int : ∫⁻ _ : α, B ∂μ ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hB hμ.ne
  have hsub_pt : ∀ x, B - Filter.limsup (fun m ↦ f m x) atTop ≤
      Filter.liminf (fun m ↦ B - f m x) atTop := fun x ↦ by
    have hlim_le : Filter.limsup (fun m ↦ f m x) atTop ≤ B :=
      Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun m ↦ hfb m x)
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hc_le : c ≤ B := hc.le.trans tsub_le_self
    have hlim_ne : Filter.limsup (fun m ↦ f m x) atTop ≠ ⊤ := ne_top_of_le_ne_top hB hlim_le
    have hadd_lt : c + Filter.limsup (fun m ↦ f m x) atTop < B := by
      have h1 := ENNReal.add_lt_add_right hlim_ne hc
      rwa [tsub_add_cancel_of_le hlim_le] at h1
    have hsup_lt : Filter.limsup (fun m ↦ f m x) atTop < B - c := by
      by_contra h
      have hle := add_le_add_right (not_lt.mp h) c
      rw [add_tsub_cancel_of_le hc_le] at hle
      exact not_le_of_gt hadd_lt hle
    have hev : ∀ᶠ m in atTop, f m x < B - c :=
      Filter.eventually_lt_of_limsup_lt hsup_lt (by isBoundedDefault)
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with m hm
    have hsum : c + f m x ≤ B := by
      have h1 := add_le_add_right hm.le c
      rwa [add_tsub_cancel_of_le hc_le] at h1
    exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hB (hfb m x)) hsum
  have hsub_seq : ∀ (C : ℝ≥0∞) (hC : C ≠ ⊤) (a : ℕ → ℝ≥0∞), (∀ m, a m ≤ C) →
      Filter.liminf (fun m ↦ C - a m) atTop ≤ C - Filter.limsup a atTop := fun C hC a ha ↦ by
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    have hliminf_le : Filter.liminf (fun m ↦ C - a m) atTop ≤ C :=
      Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦ tsub_le_self)
    have hb_le : b ≤ C := hb.le.trans hliminf_le
    have hb_ne : b ≠ ⊤ := ne_top_of_le_ne_top hC hb_le
    have hev : ∀ᶠ m in atTop, b < C - a m :=
      Filter.eventually_lt_of_lt_liminf hb (by isBoundedDefault)
    have hsup_le : Filter.limsup a atTop ≤ C - b := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev] with m hm
      have hsum : a m + b ≤ C := by
        have h1 := add_le_add_right hm.le (a m)
        rwa [add_tsub_cancel_of_le (ha m)] at h1
      exact ENNReal.le_sub_of_add_le_right hb_ne hsum
    have hsup_ne : Filter.limsup a atTop ≠ ⊤ :=
      ne_top_of_le_ne_top hC (hsup_le.trans tsub_le_self)
    have hsum2 : b + Filter.limsup a atTop ≤ C := by
      have h1 := add_le_add_right hsup_le b
      rwa [add_tsub_cancel_of_le hb_le] at h1
    exact ENNReal.le_sub_of_add_le_right hsup_ne hsum2
  have hlim_le_B : ∀ x, Filter.limsup (fun m ↦ f m x) atTop ≤ B := fun x ↦
    Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun m ↦ hfb m x)
  have hlim_meas : Measurable (fun x ↦ Filter.limsup (fun m ↦ f m x) atTop) :=
    Measurable.limsup hfm
  have hlim_int_le : ∫⁻ x, Filter.limsup (fun m ↦ f m x) atTop ∂μ ≤ ∫⁻ _ : α, B ∂μ :=
    lintegral_mono hlim_le_B
  have hseq_int_le : ∀ m, ∫⁻ x, f m x ∂μ ≤ ∫⁻ _ : α, B ∂μ := fun m ↦ lintegral_mono (hfb m)
  have hsup_int_le : Filter.limsup (fun m ↦ ∫⁻ x, f m x ∂μ) atTop ≤ ∫⁻ _ : α, B ∂μ :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hseq_int_le)
  have hchain :
      (∫⁻ _ : α, B ∂μ) - ∫⁻ x, Filter.limsup (fun m ↦ f m x) atTop ∂μ ≤
        (∫⁻ _ : α, B ∂μ) - Filter.limsup (fun m ↦ ∫⁻ x, f m x ∂μ) atTop := by
    calc (∫⁻ _ : α, B ∂μ) - ∫⁻ x, Filter.limsup (fun m ↦ f m x) atTop ∂μ
        = ∫⁻ x, (B - Filter.limsup (fun m ↦ f m x) atTop) ∂μ :=
          (lintegral_sub hlim_meas (ne_top_of_le_ne_top hB_int hlim_int_le)
            (Eventually.of_forall hlim_le_B)).symm
      _ ≤ ∫⁻ x, Filter.liminf (fun m ↦ B - f m x) atTop ∂μ := lintegral_mono hsub_pt
      _ ≤ Filter.liminf (fun m ↦ ∫⁻ x, (B - f m x) ∂μ) atTop :=
          lintegral_liminf_le fun m ↦ measurable_const.sub (hfm m)
      _ = Filter.liminf (fun m ↦ (∫⁻ _ : α, B ∂μ) - ∫⁻ x, f m x ∂μ) atTop := by
          congr 1; ext m
          exact lintegral_sub (hfm m) (ne_top_of_le_ne_top hB_int (hseq_int_le m))
            (Eventually.of_forall (hfb m))
      _ ≤ (∫⁻ _ : α, B ∂μ) - Filter.limsup (fun m ↦ ∫⁻ x, f m x ∂μ) atTop :=
          hsub_seq _ hB_int _ hseq_int_le
  have hadd : ((∫⁻ _ : α, B ∂μ) - ∫⁻ x, Filter.limsup (fun m ↦ f m x) atTop ∂μ) +
      Filter.limsup (fun m ↦ ∫⁻ x, f m x ∂μ) atTop ≤
      ((∫⁻ _ : α, B ∂μ) - ∫⁻ x, Filter.limsup (fun m ↦ f m x) atTop ∂μ) +
        ∫⁻ x, Filter.limsup (fun m ↦ f m x) atTop ∂μ := by
    rw [tsub_add_cancel_of_le hlim_int_le]
    exact (add_le_add hchain le_rfl).trans_eq (tsub_add_cancel_of_le hsup_int_le)
  have hfin_sub : (∫⁻ _ : α, B ∂μ) - ∫⁻ x, Filter.limsup (fun m ↦ f m x) atTop ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hB_int tsub_le_self
  exact (ENNReal.add_le_add_iff_left hfin_sub).mp hadd

/-- From `ContinuousNearBoundaryZero Ω u` on a bounded domain $\Omega = \{\rho < 0\}$ with
$\partial\Omega = \{\rho = 0\}$, for every $\sigma > 0$ there is $\gamma > 0$ such that
$-\sigma \le -u(x)$ on $\{x \in \Omega : -\gamma \le \rho(x)\}$. -/
private lemma exists_collar_lower_bound_of_continuousNearBoundaryZero
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΩb : Bornology.IsBounded Ω) (hρ : Continuous ρ)
    (hΩ_eq : Ω = {x | ρ x < 0}) (hfr_eq : frontier Ω = {x | ρ x = 0})
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hbdry : ContinuousNearBoundaryZero Ω u)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ Ω, -γ ≤ ρ x → (-(σ : EReal)) ≤ -u x := by
  obtain ⟨V, hVo, hfrV, _, hcont, hzero⟩ := (continuousNearBoundaryZero_iff Ω u).mp hbdry
  have hcl_comp : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hcl_le0 : ∀ x ∈ closure Ω, ρ x ≤ 0 := fun x hx ↦
    closure_minimal (fun y hy ↦ by rw [hΩ_eq] at hy; exact hy.le)
      (isClosed_le hρ continuous_const) hx
  have hW_ex : ∀ z ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ V ∧
      ∀ y ∈ Metric.ball z r ∩ closure Ω, u y < (σ : EReal) := by
    intro z hz
    have hzVC : z ∈ V ∩ closure Ω := ⟨hfrV hz, frontier_subset_closure hz⟩
    have hlt : u z < (σ : EReal) := by rw [hzero z hz]; exact EReal.coe_pos.mpr hσ
    have hnhds : {y | u y < (σ : EReal)} ∈ 𝓝[V ∩ closure Ω] z :=
      hcont z hzVC (isOpen_Iio.mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨r₁, hr₁, hball₁⟩ := hnhds
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hVo z (hfrV hz)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂, fun y hy ↦ ?_⟩
    exact hball₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1,
      (Metric.ball_subset_ball (min_le_right _ _) hy.1 |> hball₂), hy.2⟩
  let W : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋃ z ∈ frontier Ω, ⋃ (r : ℝ) (_ : 0 < r ∧ Metric.ball z r ⊆ V ∧
      ∀ y ∈ Metric.ball z r ∩ closure Ω, u y < (σ : EReal)), Metric.ball z r
  have hWo : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦
    isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hfr_sub_W : frontier Ω ⊆ W := fun z hz ↦ by
    obtain ⟨r, hr, hsub, hlt⟩ := hW_ex z hz
    exact Set.mem_biUnion hz (Set.mem_iUnion.mpr ⟨r,
      Set.mem_iUnion.mpr ⟨⟨hr, hsub, hlt⟩, Metric.mem_ball_self hr⟩⟩)
  have hW_lt : ∀ y ∈ W ∩ closure Ω, u y < (σ : EReal) := fun y hy ↦ by
    rcases Set.mem_iUnion₂.mp hy.1 with ⟨z, _, hz'⟩
    rcases Set.mem_iUnion.mp hz' with ⟨r, hr'⟩
    rcases Set.mem_iUnion.mp hr' with ⟨⟨_, _, hlt⟩, hyb⟩
    exact hlt y ⟨hyb, hy.2⟩
  let K : Set (EuclideanSpace ℝ (Fin N)) := closure Ω \ W
  have hK_comp : IsCompact K := hcl_comp.diff hWo
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, one_pos, fun x hx _ ↦ ?_⟩
    have hxW : x ∈ W := by
      by_contra hnot
      have : x ∈ K := ⟨subset_closure hx, hnot⟩
      rw [hK_emp] at this; exact this
    exact EReal.neg_le_neg_iff.mpr (hW_lt x ⟨hxW, subset_closure hx⟩).le
  · obtain ⟨xMax, hxMax_K, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hρ.continuousOn
    have hxMax_neg : ρ xMax < 0 := by
      refine lt_of_le_of_ne (hcl_le0 xMax hxMax_K.1) fun h0 ↦ hxMax_K.2 (hfr_sub_W ?_)
      rw [hfr_eq]; exact h0
    refine ⟨-ρ xMax / 2, by linarith, fun x hx hρx ↦ ?_⟩
    have hxW : x ∈ W := by
      by_contra hnot
      have hle : ρ x ≤ ρ xMax := hmax ⟨subset_closure hx, hnot⟩
      linarith
    exact EReal.neg_le_neg_iff.mpr (hW_lt x ⟨hxW, subset_closure hx⟩).le

/-- Compact-inside-open uniform margin in $\mathbb{R}^N$: if compact $K \subseteq U$ with $U$ open,
there exists $h > 0$ such that $\overline{B(x, h)} \subseteq U$ for every $x \in K$. -/
private lemma exists_closedBall_subset_of_isCompact_subset_isOpen
    {K U : Set (EuclideanSpace ℝ (Fin N))} (hKc : IsCompact K) (hUo : IsOpen U) (hKU : K ⊆ U) :
    ∃ h : ℝ, 0 < h ∧ ∀ x ∈ K, Metric.closedBall x h ⊆ U := by
  obtain ⟨r, hr, hthick⟩ := hKc.exists_thickening_subset_open hUo hKU
  refine ⟨r / 2, half_pos hr, fun x hx y hy ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨x, hx, (Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr)⟩

/-- Single-index three-region smooth $C^2(\Omega) \cap \Phi^k(\Omega)$ approximant agreeing with
the shifted mollification `mollifyOnSet S_m w h_m - 4 / (m + 1)` on the interior region `D` and
with a scaled collar barrier near $\partial\Omega$. -/
private lemma exists_threeRegion_smooth_approx
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω D : Set (EuclideanSpace ℝ (Fin N))} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hρ_cd : ContDiff ℝ 2 ρ) (hΩ_eq : Ω = {x | ρ x < 0}) (hfr_eq : frontier Ω = {x | ρ x = 0})
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hw_ksub : IsKSubharmonicOn k Ω (-u)) (hw_vsub : IsViscSubharmonicOn Ω (-u))
    (hw_le0 : ∀ x ∈ Ω, (-u) x ≤ 0) (hw_ne : ∃ x₁ ∈ Ω, (-u) x₁ ≠ ⊥)
    (hw_ae_ne : ∀ᵐ x ∂(volume.restrict Ω), (-u) x ≠ ⊥)
    (hw_loc : LocallyIntegrableOn (fun x ↦ ((-u) x).toReal) Ω volume)
    (hbdry : ContinuousNearBoundaryZero Ω u)
    {A₀ τ₀ δ₀ r₀ : ℝ} (hA₀_pos : 0 < A₀) (hτ₀_pos : 0 < τ₀) (hδ₀_pos : 0 < δ₀) (hr₀ : 0 < r₀)
    (hD_def : D = {x ∈ Ω | ρ x < -(δ₀ / 2)})
    (hb_adm : ∀ x ∈ closure Ω, -τ₀ ≤ ρ x →
      IsStrictKAdmKW k (euclidHessian (fun y ↦ Real.exp (A₀ * ρ y) - 1) x))
    (m : ℕ) :
    ∃ (S_m : Set (EuclideanSpace ℝ (Fin N))) (h_m : ℝ) (v_m : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < h_m ∧ h_m < min r₀ (1 / ((m : ℝ) + 1)) ∧
      S_m ⊆ Ω ∧ Integrable (S_m.indicator fun y ↦ ((-u) y).toReal) volume ∧
      (∀ x ∈ D, Metric.closedBall x h_m ⊆ Ω ∧ Metric.ball x h_m ⊆ S_m) ∧
      ContDiffOn ℝ 2 v_m Ω ∧
      (∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian v_m x)) ∧
      (∀ x ∈ Ω, v_m x ≤ 1) ∧
      (∀ x ∈ D, v_m x = mollifyOnSet S_m (-u) h_m x - 4 / ((m : ℝ) + 1)) ∧
      (∀ x ∈ Ω, ρ x < -(5 * (1 / ((m : ℝ) + 1)) * min (1 / (5 * A₀)) (δ₀ / 12)) →
        Metric.ball x h_m ⊆ S_m ∧
        v_m x = mollifyOnSet S_m (-u) h_m x - 4 / ((m : ℝ) + 1)) := by
  have hN : 1 ≤ N := hk1.trans hkN
  set w : EuclideanSpace ℝ (Fin N) → EReal := -u
  let b : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Real.exp (A₀ * ρ y) - 1
  have hb_cd : ContDiff ℝ 2 b :=
    (Real.contDiff_exp.comp (contDiff_const.mul hρ_cd)).sub contDiff_const
  have hb_nonpos : ∀ x ∈ Ω, b x ≤ 0 := fun x hx ↦ by
    have hρx : ρ x < 0 := by rw [hΩ_eq] at hx; exact hx
    have : Real.exp (A₀ * ρ x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp only [b]; linarith
  set σ_m : ℝ := 1 / ((m : ℝ) + 1)
  have hσ_pos : 0 < σ_m := by positivity
  have hσ_le1 : σ_m ≤ 1 := by dsimp only [σ_m]; rw [div_le_one (by positivity)]; linarith
  obtain ⟨γ_m, hγ_m_pos, hγ_m⟩ :=
    exists_collar_lower_bound_of_continuousNearBoundaryZero hΩb hρ_cd.continuous hΩ_eq hfr_eq
      hbdry hσ_pos
  set α_m : ℝ := min (min (γ_m / 7) (τ₀ / 12)) (σ_m * min (1 / (5 * A₀)) (δ₀ / 12))
  have hα_pos : 0 < α_m := lt_min (lt_min (by positivity) (by positivity))
    (mul_pos hσ_pos (lt_min (by positivity) (by positivity)))
  have h7α_le_γ : 7 * α_m ≤ γ_m := by
    have : α_m ≤ γ_m / 7 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h12α_le_τ : 12 * α_m ≤ τ₀ := by
    have : α_m ≤ τ₀ / 12 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have h12α_le_δ : 12 * α_m ≤ δ₀ := by
    have h1 : α_m ≤ σ_m * (δ₀ / 12) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hσ_pos.le)
    have h2 : σ_m * (δ₀ / 12) ≤ 1 * (δ₀ / 12) := mul_le_mul_of_nonneg_right hσ_le1 (by positivity)
    linarith
  have h5Aα_le1 : 5 * A₀ * α_m ≤ 1 := by
    have h1 : α_m ≤ σ_m * (1 / (5 * A₀)) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hσ_pos.le)
    have h2 : α_m ≤ 1 / (5 * A₀) :=
      h1.trans (by simpa using mul_le_mul_of_nonneg_right hσ_le1 (by positivity : 0 ≤ 1 / (5 * A₀)))
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5 * A₀)
    rwa [mul_one_div_cancel (by positivity : (5 : ℝ) * A₀ ≠ 0)] at h3
  set S_m : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ closure Ω | ρ x ≤ -(α_m / 2)}
  have hSm_comp : IsCompact S_m := hΩb.isCompact_closure.of_isClosed_subset
    (isClosed_closure.inter (isClosed_le hρ_cd.continuous continuous_const)) (fun _ hx ↦ hx.1)
  have hSm_sub_Ω : S_m ⊆ Ω := fun x hx ↦ by rw [hΩ_eq]; change ρ x < 0; linarith [hx.2]
  have hSm_int : Integrable (S_m.indicator fun y ↦ (w y).toReal) volume :=
    (integrable_indicator_iff hSm_comp.measurableSet).mpr
      (hw_loc.integrableOn_compact_subset hSm_sub_Ω hSm_comp)
  set K₁ : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ closure Ω | ρ x ≤ -α_m}
  have hK₁_comp : IsCompact K₁ := hΩb.isCompact_closure.of_isClosed_subset
    (isClosed_closure.inter (isClosed_le hρ_cd.continuous continuous_const)) (fun _ hx ↦ hx.1)
  have hK₁_sub : K₁ ⊆ {x | ρ x < -(α_m / 2)} := fun x hx ↦ by
    change ρ x < -(α_m / 2); linarith [hx.2]
  obtain ⟨h₁, hh₁_pos, hh₁⟩ := exists_closedBall_subset_of_isCompact_subset_isOpen
    hK₁_comp (isOpen_lt hρ_cd.continuous continuous_const) hK₁_sub
  set K₂ : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ closure Ω | -(6 * α_m) ≤ ρ x ∧ ρ x ≤ -α_m}
  have hK₂_comp : IsCompact K₂ := hΩb.isCompact_closure.of_isClosed_subset
    (isClosed_closure.inter ((isClosed_le continuous_const hρ_cd.continuous).inter
      (isClosed_le hρ_cd.continuous continuous_const))) (fun _ hx ↦ hx.1)
  have hK₂_sub : K₂ ⊆ {x | -(7 * α_m) < ρ x} := fun x hx ↦ by
    change -(7 * α_m) < ρ x; linarith [hx.2.1]
  obtain ⟨h₂, hh₂_pos, hh₂⟩ := exists_closedBall_subset_of_isCompact_subset_isOpen
    hK₂_comp (isOpen_lt continuous_const hρ_cd.continuous) hK₂_sub
  set h_m : ℝ := min (min h₁ h₂) (min r₀ σ_m / 2)
  have hh_pos : 0 < h_m := lt_min (lt_min hh₁_pos hh₂_pos) (half_pos (lt_min hr₀ hσ_pos))
  have hh_lt : h_m < min r₀ σ_m :=
    (min_le_right _ _).trans_lt (half_lt_self (lt_min hr₀ hσ_pos))
  have hball_S : ∀ x ∈ Ω, ρ x ≤ -α_m → Metric.closedBall x h_m ⊆ Ω ∧ Metric.ball x h_m ⊆ S_m := by
    intro x hx hρx
    have hsub : Metric.closedBall x h_m ⊆ {y | ρ y < -(α_m / 2)} :=
      (Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))).trans
        (hh₁ x ⟨subset_closure hx, hρx⟩)
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hρy : ρ y < -(α_m / 2) := hsub hy
      rw [hΩ_eq]; change ρ y < 0; linarith
    · have hρy : ρ y < -(α_m / 2) := hsub (Metric.ball_subset_closedBall hy)
      have hyΩ : y ∈ Ω := by rw [hΩ_eq]; change ρ y < 0; linarith
      exact ⟨subset_closure hyΩ, hρy.le⟩
  let w_m : EuclideanSpace ℝ (Fin N) → ℝ := mollifyOnSet S_m w h_m
  have hwm_cd : ContDiff ℝ (⊤ : ℕ∞) w_m := contDiff_mollifyOnSet hh_pos hSm_int
  have hwm_adm : ∀ x ∈ Ω, ρ x ≤ -α_m → IsKAdmissibleMatrix k (euclidHessian w_m x) :=
    fun x hx hρx ↦
    hessianMatrix_mollifyOnSet_isKAdmissible hk1 hkN hΩo hΩc hw_ksub hw_ne hh_pos hSm_int
      (Metric.ball_subset_closedBall.trans (hball_S x hx hρx).1) (hball_S x hx hρx).2
  have hwm_le0 : ∀ x ∈ Ω, ρ x ≤ -α_m → w_m x ≤ 0 := fun x hx hρx ↦ by
    have hballΩ := Metric.ball_subset_closedBall.trans (hball_S x hx hρx).1
    refine mollifyOnSet_le_const_of_ae_le hh_pos hSm_int (hball_S x hx hρx).2 ?_
    have hae_b := ae_mono (Measure.restrict_mono hballΩ le_rfl) hw_ae_ne
    filter_upwards [hae_b, ae_restrict_mem measurableSet_ball] with y hy_ne hy_b
    have hle := hw_le0 y (hballΩ hy_b)
    have htop : w y ≠ ⊤ := ((isKSubharmonicOn_iff w).mp hw_ksub).1 y (hballΩ hy_b) |>.ne
    rw [← EReal.coe_toReal htop hy_ne, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    exact hle
  have hwm_ge : ∀ x ∈ Ω, -(6 * α_m) ≤ ρ x → ρ x ≤ -α_m → -σ_m ≤ w_m x := fun x hx hρ1 hρ2 ↦ by
    have hle_moll := le_mollifyOnSet_of_closedBall_subset hN hΩo hΩc hw_vsub hw_ne hh_pos
      hSm_int (hball_S x hx hρ2).1 (hball_S x hx hρ2).2
    have hwx_ge : (-(σ_m : EReal)) ≤ w x := hγ_m x hx (by linarith)
    have hcomb : (-(σ_m : EReal)) ≤ (w_m x : EReal) := hwx_ge.trans hle_moll
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at hcomb
    exact hcomb
  set t_m : ℝ := A₀ * α_m
  have htm_pos : 0 < t_m := mul_pos hA₀_pos hα_pos
  have htm_le : t_m ≤ 1 / 5 := by dsimp only [t_m]; linarith
  set β_m : ℝ := 1 - Real.exp (-t_m)
  have hβ_pos : 0 < β_m := by
    have : Real.exp (-t_m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [β_m]; linarith
  set C_m : ℝ := 2 * σ_m / β_m
  have hCm_pos : 0 < C_m := by positivity
  set η_m : ℝ := σ_m / 2
  have hηm_pos : 0 < η_m := by positivity
  have hβ_lb : (5 / 6 : ℝ) * t_m ≤ β_m := by
    have hexp_ge : 1 + t_m ≤ Real.exp t_m := by linarith [Real.add_one_le_exp t_m]
    have hexp_inv : Real.exp (-t_m) ≤ (1 + t_m)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) hexp_ge
    have hfrac : (5 / 6 : ℝ) * t_m ≤ 1 - (1 + t_m)⁻¹ := by
      have hpos : 0 < 1 + t_m := by positivity
      have heq : 1 - (1 + t_m)⁻¹ = t_m / (1 + t_m) := by
        field_simp [hpos.ne']; ring
      rw [heq, le_div_iff₀ hpos]
      have h5 : (5 / 6 : ℝ) * (1 + t_m) ≤ 1 := by linarith
      calc (5 / 6 : ℝ) * t_m * (1 + t_m) = t_m * ((5 / 6 : ℝ) * (1 + t_m)) := by ring
        _ ≤ t_m * 1 := mul_le_mul_of_nonneg_left h5 htm_pos.le
        _ = t_m := mul_one _
    dsimp only [β_m]; linarith
  have hexp_54 : 1 - Real.exp (-(5 / 4 : ℝ) * t_m) ≤ (3 / 2 : ℝ) * β_m := by
    have h1 : 1 - (5 / 4 : ℝ) * t_m ≤ Real.exp (-(5 / 4 : ℝ) * t_m) := by
      linarith [Real.add_one_le_exp (-(5 / 4 : ℝ) * t_m)]
    linarith
  have hexp_5 : 3 * β_m ≤ 1 - Real.exp (-(5 * t_m)) := by
    have hfac : 1 - Real.exp (-(5 * t_m)) =
        β_m * (1 + Real.exp (-t_m) + Real.exp (-(2 * t_m)) + Real.exp (-(3 * t_m)) +
          Real.exp (-(4 * t_m))) := by
      have e2 : Real.exp (-(2 * t_m)) = Real.exp (-t_m) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have e3 : Real.exp (-(3 * t_m)) = Real.exp (-t_m) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have e4 : Real.exp (-(4 * t_m)) = Real.exp (-t_m) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have e5 : Real.exp (-(5 * t_m)) = Real.exp (-t_m) ^ 5 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      dsimp only [β_m]; rw [e2, e3, e4, e5]; ring
    have he1 : 4 / 5 ≤ Real.exp (-t_m) := by linarith [Real.add_one_le_exp (-t_m)]
    have he2 : 3 / 5 ≤ Real.exp (-(2 * t_m)) := by linarith [Real.add_one_le_exp (-(2 * t_m))]
    have he3 : 2 / 5 ≤ Real.exp (-(3 * t_m)) := by linarith [Real.add_one_le_exp (-(3 * t_m))]
    have he4 : 1 / 5 ≤ Real.exp (-(4 * t_m)) := by linarith [Real.add_one_le_exp (-(4 * t_m))]
    have hsum : (3 : ℝ) ≤ 1 + Real.exp (-t_m) + Real.exp (-(2 * t_m)) + Real.exp (-(3 * t_m)) +
        Real.exp (-(4 * t_m)) := by linarith
    rw [hfac, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left hsum hβ_pos.le
  let f_m : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ w_m x - 4 * σ_m
  let g_m : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ C_m * b x
  let v_m : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if ρ x < -(5 * α_m) then f_m x
    else if ρ x < -α_m then smoothMax η_m (f_m x) (g_m x)
    else g_m x
  have hsm_eq_f : ∀ x ∈ Ω, -(6 * α_m) ≤ ρ x → ρ x ≤ -(5 * α_m) →
      smoothMax η_m (f_m x) (g_m x) = f_m x := fun x hx hρ1 hρ2 ↦ by
    refine smoothMax_eq_left_of_le hηm_pos ?_
    have hfm_ge : -(5 * σ_m) ≤ f_m x := by
      dsimp only [f_m]; linarith [hwm_ge x hx hρ1 (by linarith)]
    have hgm_le : g_m x ≤ -(6 * σ_m) := by
      have hb_le : b x ≤ -(3 * β_m) := by
        have harg : A₀ * ρ x ≤ -(5 * t_m) := by
          have := mul_le_mul_of_nonneg_left hρ2 hA₀_pos.le
          dsimp only [t_m]; linarith
        have hexp_le : Real.exp (A₀ * ρ x) ≤ Real.exp (-(5 * t_m)) := Real.exp_le_exp.mpr harg
        dsimp only [b]; linarith
      have h1 : C_m * b x ≤ C_m * (-(3 * β_m)) := mul_le_mul_of_nonneg_left hb_le hCm_pos.le
      have h2 : C_m * (-(3 * β_m)) = -(6 * σ_m) := by
        dsimp only [C_m]; field_simp [hβ_pos.ne']; ring
      dsimp only [g_m]; linarith
    dsimp only [η_m]; linarith
  have hsm_eq_g : ∀ x ∈ Ω, -(5 / 4 * α_m) ≤ ρ x → ρ x ≤ -α_m →
      smoothMax η_m (f_m x) (g_m x) = g_m x := fun x hx hρ1 hρ2 ↦ by
    refine smoothMax_eq_right_of_le hηm_pos ?_
    have hfm_le : f_m x ≤ -(4 * σ_m) := by
      dsimp only [f_m]; linarith [hwm_le0 x hx hρ2]
    have hgm_ge : -(3 * σ_m) ≤ g_m x := by
      have hb_ge : -((3 / 2 : ℝ) * β_m) ≤ b x := by
        have harg : -(5 / 4 : ℝ) * t_m ≤ A₀ * ρ x := by
          have := mul_le_mul_of_nonneg_left hρ1 hA₀_pos.le
          dsimp only [t_m]; linarith
        have hexp_ge : Real.exp (-(5 / 4 : ℝ) * t_m) ≤ Real.exp (A₀ * ρ x) :=
          Real.exp_le_exp.mpr harg
        dsimp only [b]; linarith
      have h1 : C_m * (-((3 / 2 : ℝ) * β_m)) ≤ C_m * b x :=
        mul_le_mul_of_nonneg_left hb_ge hCm_pos.le
      have h2 : C_m * (-((3 / 2 : ℝ) * β_m)) = -(3 * σ_m) := by
        dsimp only [C_m]; field_simp [hβ_pos.ne']
      dsimp only [g_m]; linarith
    dsimp only [η_m]; linarith
  have hfm_cd : ContDiff ℝ 2 f_m := (hwm_cd.of_le (by simp)).sub contDiff_const
  have hgm_cd : ContDiff ℝ 2 g_m := contDiff_const.mul hb_cd
  have hsm_cd : ContDiff ℝ 2 (fun y ↦ smoothMax η_m (f_m y) (g_m y)) := by
    simp_rw [smoothMax_apply]
    exact hgm_cd.add ((contDiff_smoothPosPart η_m).comp (hfm_cd.sub hgm_cd))
  have hvm_loc : ∀ x ∈ Ω, ContDiffAt ℝ 2 v_m x ∧ IsKAdmissibleMatrix k (euclidHessian v_m x) := by
    intro x hx
    by_cases h1 : ρ x < -(5 * α_m)
    · have hO : IsOpen {y | ρ y < -(5 * α_m)} := isOpen_lt hρ_cd.continuous continuous_const
      have heq : v_m =ᶠ[𝓝 x] f_m :=
        Filter.mem_of_superset (hO.mem_nhds h1) fun y hy ↦ by
          have hy' : ρ y < -(5 * α_m) := hy
          change v_m y = f_m y
          simp only [v_m, hy', ↓reduceIte]
      have hhess : euclidHessian v_m x = euclidHessian w_m x := by
        have h1' : euclidHessian v_m x = euclidHessian f_m x := by
          ext i j
          have hfd1 : ∀ᶠ z in 𝓝 x, fderiv ℝ v_m z = fderiv ℝ f_m z :=
            heq.eventuallyEq_nhds.mono fun z hz ↦ hz.fderiv_eq
          have hfd2 : (fun z ↦ fderiv ℝ v_m z (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
              (fun z ↦ fderiv ℝ f_m z (EuclideanSpace.single j 1)) :=
            hfd1.mono fun z hz ↦ congrArg (fun L ↦ L (EuclideanSpace.single j 1)) hz
          simp only [euclidHessian_apply, hfd2.fderiv_eq]
        rw [h1', show f_m = fun y ↦ w_m y + (-4 * σ_m) from
          funext fun y ↦ by dsimp only [f_m]; ring,
          euclidHessian_add_const]
      exact ⟨hfm_cd.contDiffAt.congr_of_eventuallyEq heq,
        hhess ▸ hwm_adm x hx (by linarith)⟩
    · by_cases h2 : ρ x < -α_m
      · have hO : IsOpen {y | -(6 * α_m) < ρ y ∧ ρ y < -α_m} :=
          (isOpen_lt continuous_const hρ_cd.continuous).inter
            (isOpen_lt hρ_cd.continuous continuous_const)
        have hxO : x ∈ {y | -(6 * α_m) < ρ y ∧ ρ y < -α_m} := ⟨by linarith, h2⟩
        have heq : v_m =ᶠ[𝓝 x] fun y ↦ smoothMax η_m (f_m y) (g_m y) :=
          Filter.mem_of_superset (hO.mem_nhds hxO) fun y hy ↦ by
            have hyΩ : y ∈ Ω := by rw [hΩ_eq]; change ρ y < 0; linarith [hy.2]
            change v_m y = smoothMax η_m (f_m y) (g_m y)
            dsimp only [v_m]
            by_cases h5 : ρ y < -(5 * α_m)
            · simp only [h5, ↓reduceIte]; exact (hsm_eq_f y hyΩ hy.1.le h5.le).symm
            · simp only [h5, hy.2, ↓reduceIte]
        have hhess_eq : euclidHessian v_m x =
            euclidHessian (fun y ↦ smoothMax η_m (f_m y) (g_m y)) x := by
          ext i j
          have hfd1 : ∀ᶠ z in 𝓝 x, fderiv ℝ v_m z =
              fderiv ℝ (fun y ↦ smoothMax η_m (f_m y) (g_m y)) z :=
            heq.eventuallyEq_nhds.mono fun z hz ↦ hz.fderiv_eq
          have hfd2 : (fun z ↦ fderiv ℝ v_m z (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
              (fun z ↦ fderiv ℝ (fun y ↦ smoothMax η_m (f_m y) (g_m y)) z
                (EuclideanSpace.single j 1)) :=
            hfd1.mono fun z hz ↦ congrArg (fun L ↦ L (EuclideanSpace.single j 1)) hz
          simp only [euclidHessian_apply, hfd2.fderiv_eq]
        have hfm_adm : IsKAdmissibleMatrix k (euclidHessian f_m x) := by
          rw [show f_m = fun y ↦ w_m y + (-4 * σ_m) from funext fun y ↦ by dsimp only [f_m]; ring,
            euclidHessian_add_const]
          exact hwm_adm x hx h2.le
        have hgm_adm : IsKAdmissibleMatrix k (euclidHessian g_m x) := by
          rw [hessianMatrix_const_mul_of_contDiffAt C_m hb_cd.contDiffAt]
          exact isKAdmissibleMatrix_smul hCm_pos.le
            (hb_adm x (subset_closure hx) (by linarith)).isKAdmissibleMatrix
        exact ⟨hsm_cd.contDiffAt.congr_of_eventuallyEq heq,
          hhess_eq ▸ hessianMatrix_smoothMax_isKAdmissible hkN hηm_pos hfm_cd.contDiffAt
            hgm_cd.contDiffAt hfm_adm hgm_adm⟩
      · have hO : IsOpen {y | -(5 / 4 * α_m) < ρ y ∧ ρ y < 0} :=
          (isOpen_lt continuous_const hρ_cd.continuous).inter
            (isOpen_lt hρ_cd.continuous continuous_const)
        have hxO : x ∈ {y | -(5 / 4 * α_m) < ρ y ∧ ρ y < 0} :=
          ⟨by linarith, by rw [hΩ_eq] at hx; exact hx⟩
        have heq : v_m =ᶠ[𝓝 x] g_m :=
          Filter.mem_of_superset (hO.mem_nhds hxO) fun y hy ↦ by
            have hyΩ : y ∈ Ω := by rw [hΩ_eq]; exact hy.2
            have hnot5 : ¬ ρ y < -(5 * α_m) := by linarith [hy.1]
            change v_m y = g_m y
            dsimp only [v_m]
            simp only [hnot5, ↓reduceIte]
            by_cases h1' : ρ y < -α_m
            · simp only [h1', ↓reduceIte]; exact hsm_eq_g y hyΩ hy.1.le h1'.le
            · simp only [h1', ↓reduceIte]
        have hhess_eq : euclidHessian v_m x = euclidHessian g_m x := by
          ext i j
          have hfd1 : ∀ᶠ z in 𝓝 x, fderiv ℝ v_m z = fderiv ℝ g_m z :=
            heq.eventuallyEq_nhds.mono fun z hz ↦ hz.fderiv_eq
          have hfd2 : (fun z ↦ fderiv ℝ v_m z (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
              (fun z ↦ fderiv ℝ g_m z (EuclideanSpace.single j 1)) :=
            hfd1.mono fun z hz ↦ congrArg (fun L ↦ L (EuclideanSpace.single j 1)) hz
          simp only [euclidHessian_apply, hfd2.fderiv_eq]
        have hgm_adm : IsKAdmissibleMatrix k (euclidHessian g_m x) := by
          rw [hessianMatrix_const_mul_of_contDiffAt C_m hb_cd.contDiffAt]
          exact isKAdmissibleMatrix_smul hCm_pos.le
            (hb_adm x (subset_closure hx) (by linarith)).isKAdmissibleMatrix
        exact ⟨hgm_cd.contDiffAt.congr_of_eventuallyEq heq, hhess_eq ▸ hgm_adm⟩
  have hvm_le1 : ∀ x ∈ Ω, v_m x ≤ 1 := fun x hx ↦ by
    have hgm_le0 : g_m x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hCm_pos.le (hb_nonpos x hx)
    dsimp only [v_m]
    split_ifs with h1 h2
    · dsimp only [f_m]; linarith [hwm_le0 x hx (by linarith)]
    · have hfm_le0 : f_m x ≤ 0 := by dsimp only [f_m]; linarith [hwm_le0 x hx h2.le]
      have hle := smoothMax_le_max_add (a := f_m x) (b := g_m x) hηm_pos
      have hmax0 : max (f_m x) (g_m x) ≤ 0 := max_le hfm_le0 hgm_le0
      dsimp only [η_m] at hle ⊢; linarith
    · linarith
  refine ⟨S_m, h_m, v_m, hh_pos, hh_lt, hSm_sub_Ω, hSm_int,
    fun x hxD ↦ hball_S x (hD_def ▸ hxD).1 (by linarith [(hD_def ▸ hxD).2]),
    fun x hx ↦ (hvm_loc x hx).1.contDiffWithinAt,
    fun x hx ↦ (hvm_loc x hx).2,
    hvm_le1,
    fun x hxD ↦ by
      have hlt5 : ρ x < -(5 * α_m) := by linarith [(hD_def ▸ hxD).2]
      simp only [v_m, f_m, w_m, σ_m, hlt5, ↓reduceIte]; ring,
    fun x hx hρx ↦ by
      have hlt5 : ρ x < -(5 * α_m) := by
        have : α_m ≤ σ_m * min (1 / (5 * A₀)) (δ₀ / 12) := min_le_right _ _
        linarith
      refine ⟨(hball_S x hx (by linarith)).2, ?_⟩
      simp only [v_m, f_m, w_m, σ_m, hlt5, ↓reduceIte]; ring⟩

/-- **Universal Reduction Theorem**: if a fixed-scale smooth Wolff upper bound with dimensional
constants $K > 0$ and $c > 0$ holds on every bounded open $U \Subset D$ with
$\mathrm{vol}(\partial U) = 0$ and every globally smooth $v \in C^\infty(\mathbb{R}^N)$ with
$D^2 v \in \overline{\Gamma}_k$ on $D$ and $v \ge 0$ on $\partial U$, then the full
Labutin–Phuc–Verbitsky truncated Wolff potential upper bound holds for every weak Dirichlet
solution $u$ on every bounded uniformly $(k - 1)$-convex $C^2$ domain $\Omega$. -/
theorem wolffBound_of_fixedScale_smooth_wolffBound
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hsmooth :
      ∀ {U D : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U → IsOpen D →
        Bornology.IsBounded U → IsCompact (closure U) → closure U ⊆ D →
        volume (frontier U) = 0 →
        ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) v →
          (∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x)) →
          (∀ x ∈ frontier U, 0 ≤ v x) →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r₀ : ℝ}, 0 < r₀ →
            Metric.closedBall x₀ r₀ ⊆ U →
            ∀ M : ℝ, (∀ y ∈ Metric.ball x₀ r₀, v y ≤ M) →
              ENNReal.ofReal (-M) ≤ ENNReal.ofReal K *
                ∫⁻ t in Set.Ioc (c * r₀) (2 * Metric.diam U),
                  TauCeti.wolffIntegrand
                    ((volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)).restrict U)
                    (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t) :
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin N))),
      IsUniformlyKMinusOneConvexDomain k Ω →
      ∀ (μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))),
        IsTrudingerWangMeasureOp k Ω μOp →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))), μ Ω < ⊤ →
          ∀ (u : EuclideanSpace ℝ (Fin N) → EReal),
            IsKHessianDirichletSol k Ω μOp μ u →
            ∀ x₀ ∈ Ω,
              u x₀ ≤ ((ENNReal.ofReal K *
                TauCeti.truncatedWolffPotential (μ.restrict Ω)
                  (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
                  (2 * Metric.diam Ω) x₀ : ℝ≥0∞) : EReal) := by
  have hN : 1 ≤ N := hk1.trans hkN
  intro Ω hΩ μOp hTW μ hμ u hsol x₀ hx₀
  obtain ⟨hΩo, hΩc, hΩb, ρ, cρ, hρ_cd, hcρ, hΩ_eq, hfr_eq, hgrad_ne, hshape⟩ :=
    (isUniformlyKMinusOneConvexDomain_iff k Ω).mp hΩ
  obtain ⟨hu_nn, hw_phi, hbdry, hmeas_eq⟩ := (isKHessianDirichletSol_iff k Ω μOp μ u).mp hsol
  set w : EuclideanSpace ℝ (Fin N) → EReal := -u
  have hw_ksub : IsKSubharmonicOn k Ω w := ((mem_phiKSubharmonic_iff w).mp hw_phi).1
  have hw_vsub : IsViscSubharmonicOn Ω w := hw_ksub.isViscSubharmonicOn hk1 hkN
  have hw_le0 : ∀ x ∈ Ω, w x ≤ 0 := fun x hx ↦ by
    change -u x ≤ 0
    simpa using EReal.neg_le_neg_iff.mpr (hu_nn x hx)
  have hw_ne : ∃ x₁ ∈ Ω, w x₁ ≠ ⊥ := ((mem_phiKSubharmonic_iff w).mp hw_phi).2
  obtain ⟨hw_ae_ne, hw_loc, _⟩ := phiKSubharmonic_locallyIntegrableOn hk1 hkN hΩo hΩc hw_ksub hw_ne
  obtain ⟨A₀, τ₀, hA₀_pos, hτ₀_pos, hb_adm⟩ :=
    exists_kAdmissible_collar_barrier hk1 hkN hΩb hρ_cd hcρ hΩ_eq hfr_eq hgrad_ne hshape
  -- Reduce to showing for every real a < u x₀ and ε > 0 that ofReal (a - ε / 2) ≤ ofReal K * W(x₀)
  set Wval : ℝ≥0∞ := ENNReal.ofReal K *
    TauCeti.truncatedWolffPotential (μ.restrict Ω)
      (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) (2 * Metric.diam Ω) x₀
  suffices hreal : ∀ a : ℝ, (a : EReal) < u x₀ → ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (a - ε / 2) ≤ Wval by
    have hreal0 : ∀ a : ℝ, (a : EReal) < u x₀ → ENNReal.ofReal a ≤ Wval := fun a ha ↦ by
      have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (a - (1 / ((n : ℝ) + 1)) / 2)) atTop
          (𝓝 (ENNReal.ofReal a)) := by
        have h1 : Tendsto (fun n : ℕ ↦ a - (1 / ((n : ℝ) + 1)) / 2) atTop (𝓝 (a - 0 / 2)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2)
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦
        hreal a ha (1 / ((n : ℝ) + 1)) (by positivity))
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    obtain ⟨a, hya, hau⟩ := EReal.exists_between_coe_real hy
    refine hya.le.trans ?_
    calc (a : EReal)
        ≤ (ENNReal.ofReal a : EReal) := by
          rw [EReal.coe_ennreal_ofReal]; exact EReal.coe_le_coe_iff.mpr (le_max_left a 0)
      _ ≤ (Wval : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hreal0 a hau)
  intro a ha ε hε
  -- Step 1: Upper semicontinuity of w at x₀ gives r₀ > 0 with B(x₀, 2 r₀) ⊆ Ω and w < -a on it
  have hwx₀_lt : w x₀ < ((-a : ℝ) : EReal) := by
    change -u x₀ < ((-a : ℝ) : EReal)
    rw [EReal.coe_neg]
    exact EReal.neg_lt_neg_iff.mpr ha
  have husc := (isKSubharmonicOn_iff w).mp hw_ksub |>.2.1 x₀ hx₀ ((-a : ℝ) : EReal) hwx₀_lt
  have hmem_nhds : {y | y ∈ Ω → w y < ((-a : ℝ) : EReal)} ∈ 𝓝 x₀ :=
    Filter.eventually_inf_principal.mp husc
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hΩo x₀ hx₀
  set r₀ : ℝ := min r₁ r₂ / 3
  have hr₀ : 0 < r₀ := by positivity
  have hcl_ball_sub : Metric.closedBall x₀ (2 * r₀) ⊆ Ω := fun y hy ↦
    hball₂ ((Metric.mem_closedBall.mp hy).trans_lt (by
      have : 2 * r₀ < r₂ := by dsimp only [r₀]; linarith [min_le_right r₁ r₂]
      exact this))
  have hball_lt_a : ∀ y ∈ Metric.ball x₀ (2 * r₀), w y < ((-a : ℝ) : EReal) := fun y hy ↦
    hball₁ (Metric.ball_subset_ball (by dsimp only [r₀]; linarith [min_le_left r₁ r₂]) hy)
      (hcl_ball_sub (Metric.ball_subset_closedBall hy))
  -- Step 2: Choose fixed interior open U = {ρ < -δ₀} with vol(∂U) = 0, closedBall x₀ (2r₀) ⊆ U,
  -- and w ≥ -ε/4 on ∂U
  obtain ⟨γ_ε, hγ_ε_pos, hγ_ε⟩ :=
    exists_collar_lower_bound_of_continuousNearBoundaryZero hΩb hρ_cd.continuous hΩ_eq hfr_eq
      hbdry (by positivity : 0 < ε / 4)
  obtain ⟨xb, hxb_mem, hxb_max⟩ := (isCompact_closedBall x₀ (2 * r₀)).exists_isMaxOn
    ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩ hρ_cd.continuous.continuousOn
  have hρ_xb_neg : ρ xb < 0 := by
    have hmem := hcl_ball_sub hxb_mem
    rw [hΩ_eq] at hmem
    exact hmem
  set γ_max : ℝ := min (min γ_ε (τ₀ / 2)) (-ρ xb / 2)
  have hγ_max_pos : 0 < γ_max := lt_min (lt_min hγ_ε_pos (by positivity)) (by linarith)
  have hΩ_vol : volume Ω < ⊤ :=
    hΩb.isCompact_closure.measure_lt_top.trans_le' (measure_mono subset_closure)
  obtain ⟨δ₀, hδ₀_Ioo, hδ₀_vol⟩ := exists_level_measure_zero hΩo.measurableSet hΩ_vol
    hρ_cd.continuous (half_lt_self hγ_max_pos)
  have hδ₀_pos : 0 < δ₀ := (half_pos hγ_max_pos).trans hδ₀_Ioo.1
  have hδ₀_le_γε : δ₀ ≤ γ_ε := hδ₀_Ioo.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₀_lt_xb : -δ₀ > ρ xb := by
    have : δ₀ < -ρ xb / 2 := hδ₀_Ioo.2.trans_le (min_le_right _ _)
    linarith
  set U : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Ω | ρ x < -δ₀}
  set D : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Ω | ρ x < -(δ₀ / 2)}
  have hU_eq : U = {x | ρ x < -δ₀} := by
    ext x; simp only [U, Set.mem_ofPred_eq, hΩ_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (by linarith), h⟩⟩
  have hUo : IsOpen U := by rw [hU_eq]; exact isOpen_lt hρ_cd.continuous continuous_const
  have hD_eq : D = {x | ρ x < -(δ₀ / 2)} := by
    ext x; simp only [D, Set.mem_ofPred_eq, hΩ_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (by linarith), h⟩⟩
  have hDo : IsOpen D := by rw [hD_eq]; exact isOpen_lt hρ_cd.continuous continuous_const
  have hU_sub_Ω : U ⊆ Ω := fun _ hx ↦ hx.1
  have hU_bdd : Bornology.IsBounded U := hΩb.subset hU_sub_Ω
  have hU_cl_comp : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hU_cl_le : ∀ x ∈ closure U, ρ x ≤ -δ₀ := fun x hx ↦
    closure_minimal (fun y hy ↦ by rw [hU_eq] at hy; exact hy.le)
      (isClosed_le hρ_cd.continuous continuous_const) hx
  have hU_cl_sub_D : closure U ⊆ D := fun x hx ↦ by
    rw [hD_eq]; exact (hU_cl_le x hx).trans_lt (by linarith)
  have hU_cl_sub_Ω : closure U ⊆ Ω := hU_cl_sub_D.trans fun _ hx ↦ hx.1
  have hU_fr_sub : frontier U ⊆ {x ∈ Ω | ρ x = -δ₀} := fun x hx ↦ by
    have hle : ρ x ≤ -δ₀ := hU_cl_le x hx.1
    have hnot_lt : ¬ ρ x < -δ₀ := fun hlt ↦ hx.2 (by rw [hUo.interior_eq, hU_eq]; exact hlt)
    have heq : ρ x = -δ₀ := le_antisymm hle (le_of_not_gt hnot_lt)
    exact ⟨by rw [hΩ_eq]; change ρ x < 0; linarith, heq⟩
  have hU_fr_vol : volume (frontier U) = 0 :=
    measure_mono_null hU_fr_sub hδ₀_vol
  have hball2_sub_U : Metric.closedBall x₀ (2 * r₀) ⊆ U := fun y hy ↦ by
    rw [hU_eq]
    exact (hxb_max hy).trans_lt hδ₀_lt_xb
  have hball_sub_U : Metric.closedBall x₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball2_sub_U
  -- Step 3: Build sequence of global C²(Ω) ∩ Φ^k(Ω) approximants v_m agreeing with w_m - 4σ_m on D
  have hseq_ex : ∀ m : ℕ, ∃ (S_m : Set (EuclideanSpace ℝ (Fin N))) (h_m : ℝ)
      (v_m : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < h_m ∧ h_m < min r₀ (1 / ((m : ℝ) + 1)) ∧
      S_m ⊆ Ω ∧ Integrable (S_m.indicator fun y ↦ (w y).toReal) volume ∧
      (∀ x ∈ D, Metric.closedBall x h_m ⊆ Ω ∧ Metric.ball x h_m ⊆ S_m) ∧
      ContDiffOn ℝ 2 v_m Ω ∧
      (∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian v_m x)) ∧
      (∀ x ∈ Ω, v_m x ≤ 1) ∧
      (∀ x ∈ D, v_m x = mollifyOnSet S_m w h_m x - 4 / ((m : ℝ) + 1)) ∧
      (∀ x ∈ Ω, ρ x < -(5 * (1 / ((m : ℝ) + 1)) * min (1 / (5 * A₀)) (δ₀ / 12)) →
        Metric.ball x h_m ⊆ S_m ∧
        v_m x = mollifyOnSet S_m w h_m x - 4 / ((m : ℝ) + 1)) := fun m ↦
    exists_threeRegion_smooth_approx hk1 hkN hΩo hΩc hΩb hρ_cd hΩ_eq hfr_eq
      hw_ksub hw_vsub hw_le0 hw_ne hw_ae_ne hw_loc hbdry hA₀_pos hτ₀_pos hδ₀_pos hr₀ rfl hb_adm m
  choose SSeq hSeq vSeq hh_pos hh_lt hS_sub hS_int hD_ball hv_c2 hv_adm hv_le1 hv_eqD hv_eqFar
    using hseq_ex
  -- Step 4: Vague convergence of μ_m := (F_k[v_m] dx)|_Ω to μ|_Ω
  let uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal := fun m x ↦ (vSeq m x : EReal)
  have huSeq_phi : ∀ m, uSeq m ∈ PhiKSubharmonic k Ω := fun m ↦
    (mem_phiKSubharmonic_iff (uSeq m)).mpr
      ⟨kw_isKSubharm_of_contDiffOn hk1 hkN hΩo (hv_c2 m) (hv_adm m),
        x₀, hx₀, EReal.coe_ne_bot _⟩
  have huSeq_bdd : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ m, ∀ x ∈ K, uSeq m x ≤ (C : EReal) := fun _ _ hKΩ ↦
    ⟨1, fun m x hx ↦ EReal.coe_le_coe_iff.mpr (hv_le1 m x (hKΩ hx))⟩
  have huSeq_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (w x)) := by
    filter_upwards [hw_ae_ne, ae_restrict_mem hΩo.measurableSet] with x hx_ne hxΩ
    have hρx_neg : ρ x < 0 := by rw [hΩ_eq] at hxΩ; exact hxΩ
    obtain ⟨rx, hrx_pos, hball_x⟩ := Metric.isOpen_iff.mp hΩo x hxΩ
    set S₀ : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall x (rx / 2)
    have hS₀_sub_Ω : S₀ ⊆ Ω := (Metric.closedBall_subset_ball (half_lt_self hrx_pos)).trans hball_x
    have hS₀_int : Integrable (S₀.indicator fun y ↦ (w y).toReal) volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (hw_loc.integrableOn_compact_subset hS₀_sub_Ω (isCompact_closedBall x (rx / 2)))
    have hx_intS₀ : x ∈ interior S₀ :=
      interior_maximal (Metric.ball_subset_closedBall) Metric.isOpen_ball
        (Metric.mem_ball_self (half_pos hrx_pos))
    have htend_moll : Tendsto (fun h : ℝ ↦ (mollifyOnSet S₀ w h x : EReal)) (𝓝[>] 0) (𝓝 (w x)) :=
      tendsto_mollifyOnSet_of_mem_interior hN hΩo hΩc hS₀_sub_Ω hw_vsub hw_ne hS₀_int hx_intS₀
    have hh_tend : Tendsto hSeq atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hh_pos)
      exact squeeze_zero (fun m ↦ (hh_pos m).le)
        (fun m ↦ (hh_lt m).le.trans (min_le_right _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_S₀ : Tendsto (fun m ↦ (mollifyOnSet S₀ w (hSeq m) x : EReal)) atTop (𝓝 (w x)) :=
      htend_moll.comp hh_tend
    have hwx_top : w x ≠ ⊤ := ((isKSubharmonicOn_iff w).mp hw_ksub).1 x hxΩ |>.ne
    have htend_real : Tendsto (fun m ↦ mollifyOnSet S₀ w (hSeq m) x) atTop (𝓝 (w x).toReal) := by
      rw [← EReal.coe_toReal hwx_top hx_ne] at htend_S₀
      exact EReal.tendsto_coe.mp htend_S₀
    have htend_sub : Tendsto (fun m ↦ mollifyOnSet S₀ w (hSeq m) x - 4 / ((m : ℝ) + 1)) atTop
        (𝓝 (w x).toReal) := by
      have h4 : Tendsto (fun m : ℕ ↦ (4 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
      simpa using htend_real.sub h4
    have hev_eq : ∀ᶠ m in atTop, vSeq m x = mollifyOnSet S₀ w (hSeq m) x - 4 / ((m : ℝ) + 1) := by
      have hconst_pos : 0 < min (1 / (5 * A₀)) (δ₀ / 12) := lt_min (by positivity) (by positivity)
      have hfar : ∀ᶠ m : ℕ in atTop,
          ρ x < -(5 * (1 / ((m : ℝ) + 1)) * min (1 / (5 * A₀)) (δ₀ / 12)) := by
        have ht0 : Tendsto (fun m : ℕ ↦ -(5 * (1 / ((m : ℝ) + 1)) * min (1 / (5 * A₀)) (δ₀ / 12)))
            atTop (𝓝 0) := by
          simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (5 : ℝ)).mul_const
            (min (1 / (5 * A₀)) (δ₀ / 12))).neg
        exact ht0.eventually (isOpen_Ioi.mem_nhds hρx_neg)
      have hsmall : ∀ᶠ m : ℕ in atTop, hSeq m < rx / 2 :=
        (tendsto_nhdsWithin_iff.mp hh_tend).1.eventually (isOpen_Iio.mem_nhds (half_pos hrx_pos))
      filter_upwards [hfar, hsmall] with m hm_far hm_small
      obtain ⟨hball_Sm, hv_eq⟩ := hv_eqFar m x hxΩ hm_far
      rw [hv_eq]
      congr 1
      rw [mollifyOnSet_apply, mollifyOnSet_apply]
      congr 1; ext y
      by_cases hy : y ∈ Metric.ball x (hSeq m)
      · have hyS₀ : y ∈ S₀ := Metric.ball_subset_closedBall (Metric.ball_subset_ball hm_small.le hy)
        rw [Set.indicator_of_mem (hball_Sm hy), Set.indicator_of_mem hyS₀]
      · have hnot : x - y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (hSeq m) := fun hmem ↦ hy (by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm]
          exact mem_ball_zero_iff.mp hmem)
        rw [radialMollifier_eq_zero_of_notMem_ball (hh_pos m) hnot, mul_zero, mul_zero]
    rw [← EReal.coe_toReal hwx_top hx_ne]
    exact EReal.tendsto_coe.mpr (htend_sub.congr' (hev_eq.mono fun _ h ↦ h.symm))
  have hvague_op : TendstoVaguelyOn Ω (fun m ↦ μOp (uSeq m)) (μOp w) :=
    hTW.tendstoVaguelyOn huSeq_phi hw_phi huSeq_bdd huSeq_ae
  let μSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N)) :=
    fun m ↦ (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k (vSeq m) x)).restrict Ω
  have hμSeq_eq : ∀ m, (μOp (uSeq m)).restrict Ω = (μSeq m).restrict Ω := fun m ↦ by
    rw [hTW.classical_consistent (huSeq_phi m) (hv_c2 m) (fun _ _ ↦ rfl),
      Measure.restrict_restrict hΩo.measurableSet, Set.inter_self]
  have hvague : TendstoVaguelyOn Ω μSeq μ :=
    (tendstoVaguelyOn_congr_restrict hμSeq_eq hmeas_eq).mp hvague_op
  -- Step 5: Apply Fixed-Scale Smooth Wolff Bound to w_m + ε/2 on U ⊆ D for each m
  set αW : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1)
  set pW : ℝ := (k : ℝ) + 1
  have hstep_m : ∀ m, ENNReal.ofReal (a - ε / 2) ≤ ENNReal.ofReal K *
      ∫⁻ t in Set.Ioc (c * r₀) (2 * Metric.diam Ω),
        TauCeti.wolffIntegrand ((μSeq m).restrict U) αW pW (N : ℝ) x₀ t := by
    intro m
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ mollifyOnSet (SSeq m) w (hSeq m) y + ε / 2
    have hv_inf : ContDiff ℝ (⊤ : ℕ∞) v :=
      (contDiff_mollifyOnSet (hh_pos m) (hS_int m)).add contDiff_const
    have hv_adm_D : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x) := fun x hxD ↦ by
      rw [show v = fun y ↦ mollifyOnSet (SSeq m) w (hSeq m) y + ε / 2 from rfl,
        euclidHessian_add_const]
      exact hessianMatrix_mollifyOnSet_isKAdmissible hk1 hkN hΩo hΩc hw_ksub hw_ne
        (hh_pos m) (hS_int m)
        (Metric.ball_subset_closedBall.trans (hD_ball m x hxD).1) (hD_ball m x hxD).2
    have hv_fr_nn : ∀ x ∈ frontier U, 0 ≤ v x := fun x hxfr ↦ by
      have hxD : x ∈ D := hU_cl_sub_D (frontier_subset_closure hxfr)
      have hρx : ρ x = -δ₀ := (hU_fr_sub hxfr).2
      have hwx_ge : (-(ε / 4 : ℝ) : EReal) ≤ w x :=
        hγ_ε x (hU_fr_sub hxfr).1 (by linarith)
      have hmoll_ge : w x ≤ (mollifyOnSet (SSeq m) w (hSeq m) x : EReal) :=
        le_mollifyOnSet_of_closedBall_subset hN hΩo hΩc hw_vsub hw_ne (hh_pos m) (hS_int m)
          (hD_ball m x hxD).1 (hD_ball m x hxD).2
      have hle_real : -(ε / 4) ≤ mollifyOnSet (SSeq m) w (hSeq m) x := by
        have h1 := hwx_ge.trans hmoll_ge
        rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at h1
        exact h1
      dsimp only [v]; linarith
    have hv_le_M : ∀ y ∈ Metric.ball x₀ r₀, v y ≤ -a + ε / 2 := fun y hy ↦ by
      have hyD : y ∈ D :=
        hU_cl_sub_D (subset_closure (hball_sub_U (Metric.ball_subset_closedBall hy)))
      have hball_sub_2 : Metric.ball y (hSeq m) ⊆ Metric.ball x₀ (2 * r₀) := fun z hz ↦ by
        rw [Metric.mem_ball] at hy hz ⊢
        have hh_r0 : hSeq m < r₀ := (hh_lt m).trans_le (min_le_left _ _)
        calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
          _ < hSeq m + r₀ := add_lt_add hz hy
          _ < 2 * r₀ := by linarith
      have hae_le : ∀ᵐ z ∂(volume.restrict (Metric.ball y (hSeq m))), (w z).toReal ≤ -a := by
        have hballΩ : Metric.ball y (hSeq m) ⊆ Ω :=
          Metric.ball_subset_closedBall.trans (hD_ball m y hyD).1
        have hae_b := ae_mono (Measure.restrict_mono hballΩ le_rfl) hw_ae_ne
        filter_upwards [hae_b, ae_restrict_mem measurableSet_ball] with z hz_ne hz_b
        have hlt := hball_lt_a z (hball_sub_2 hz_b)
        have htop : w z ≠ ⊤ := ((isKSubharmonicOn_iff w).mp hw_ksub).1 z (hballΩ hz_b) |>.ne
        rw [← EReal.coe_toReal htop hz_ne, EReal.coe_lt_coe_iff] at hlt
        exact hlt.le
      have hm_le := mollifyOnSet_le_const_of_ae_le (hh_pos m) (hS_int m) (hD_ball m y hyD).2 hae_le
      dsimp only [v]; linarith
    have hbd := hsmooth hUo hDo hU_bdd hU_cl_comp hU_cl_sub_D hU_fr_vol hv_inf hv_adm_D hv_fr_nn
      hr₀ hball_sub_U (-a + ε / 2) hv_le_M
    have hnegM : -(-a + ε / 2) = a - ε / 2 := by ring
    rw [hnegM] at hbd
    have hmeas_U :
        (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)).restrict U =
          (μSeq m).restrict U := by
      have hres : (μSeq m).restrict U =
          (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k (vSeq m) x)).restrict U := by
        dsimp only [μSeq]
        rw [Measure.restrict_restrict hUo.measurableSet, Set.inter_eq_left.mpr hU_sub_Ω]
      rw [hres, restrict_withDensity hUo.measurableSet, restrict_withDensity hUo.measurableSet]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem hUo.measurableSet] with x hxU
      have hxD : x ∈ D := hU_cl_sub_D (subset_closure hxU)
      have heq_nhds : vSeq m =ᶠ[𝓝 x] fun y ↦ v y + (-(4 / ((m : ℝ) + 1) + ε / 2)) :=
        Filter.mem_of_superset (hDo.mem_nhds hxD) fun y hyD ↦ by
          change vSeq m y = v y + (-(4 / ((m : ℝ) + 1) + ε / 2))
          rw [hv_eqD m y hyD]; dsimp only [v]; ring
      have hhess : euclidHessian (vSeq m) x = euclidHessian v x := by
        have h1 : euclidHessian (vSeq m) x =
            euclidHessian (fun y ↦ v y + (-(4 / ((m : ℝ) + 1) + ε / 2))) x := by
          ext i j
          have hfd1 : ∀ᶠ z in 𝓝 x, fderiv ℝ (vSeq m) z =
              fderiv ℝ (fun y ↦ v y + (-(4 / ((m : ℝ) + 1) + ε / 2))) z :=
            heq_nhds.eventuallyEq_nhds.mono fun z hz ↦ hz.fderiv_eq
          have hfd2 : (fun z ↦ fderiv ℝ (vSeq m) z (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
              (fun z ↦ fderiv ℝ (fun y ↦ v y + (-(4 / ((m : ℝ) + 1) + ε / 2))) z
                (EuclideanSpace.single j 1)) :=
            hfd1.mono fun z hz ↦ congrArg (fun L ↦ L (EuclideanSpace.single j 1)) hz
          simp only [euclidHessian_apply, hfd2.fderiv_eq]
        rw [h1, euclidHessian_add_const]
      simp only [kHessianOp_def, hhess]
    rw [hmeas_U] at hbd
    have hdiam_le : Metric.diam U ≤ Metric.diam Ω := Metric.diam_mono hU_sub_Ω hΩb
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (lintegral_mono_set fun t ht ↦ ⟨ht.1, ht.2.trans (by linarith)⟩) zero_le)
  -- Step 6: Uniform upper bound on μSeq m (closure U) from vague convergence, then Reverse Fatou
  have hμSeq_fin : ∀ m, ∀ L : Set (EuclideanSpace ℝ (Fin N)), IsCompact L → L ⊆ Ω →
      μSeq m L < ⊤ := fun m L hLc hLΩ ↦ by
    have h1 := hTW.measure_compact_lt_top (huSeq_phi m) hLc hLΩ
    have heq := congrArg (fun η : Measure (EuclideanSpace ℝ (Fin N)) ↦ η L) (hμSeq_eq m)
    rw [Measure.restrict_apply hLc.measurableSet, Measure.restrict_apply hLc.measurableSet,
      Set.inter_eq_left.mpr hLΩ] at heq
    rwa [← heq]
  have hμ_fin : ∀ L : Set (EuclideanSpace ℝ (Fin N)), IsCompact L → L ⊆ Ω → μ L < ⊤ :=
    fun L _ hLΩ ↦ (measure_mono hLΩ).trans_lt hμ
  have hmass_bd : ∃ C₀ : ℝ≥0∞, C₀ ≠ ⊤ ∧ ∀ m, μSeq m (closure U) ≤ C₀ := by
    have hlim_le := limsup_measure_compact_le_of_tendstoVaguelyOn hΩo hU_cl_comp hU_cl_sub_Ω
      subset_rfl hμSeq_fin hμ_fin hvague
    have hlt : Filter.limsup (fun m ↦ μSeq m (closure U)) atTop < ⊤ := hlim_le.trans_lt hμ
    obtain ⟨B₁, hltB₁, hB₁_lt⟩ := exists_between hlt
    have hev : ∀ᶠ m in atTop, μSeq m (closure U) < B₁ :=
      Filter.eventually_lt_of_limsup_lt hltB₁ (by isBoundedDefault)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    set C₀ : ℝ≥0∞ := B₁ + ∑ m ∈ Finset.range M₀, μSeq m (closure U)
    have hC₀_ne : C₀ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hB₁_lt.ne,
      (ENNReal.sum_lt_top.mpr fun m _ ↦ hμSeq_fin m (closure U) hU_cl_comp hU_cl_sub_Ω).ne⟩
    refine ⟨C₀, hC₀_ne, fun m ↦ ?_⟩
    by_cases hm : M₀ ≤ m
    · exact (hM₀ m hm).le.trans le_self_add
    · exact (Finset.single_le_sum (f := fun j ↦ μSeq j (closure U)) (fun _ _ ↦ zero_le)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hm))).trans le_add_self
  obtain ⟨C₀, hC₀_ne, hC₀_bd⟩ := hmass_bd
  set I : Set ℝ := Set.Ioc (c * r₀) (2 * Metric.diam Ω)
  have hI_fin : volume I < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  let gSeq : ℕ → ℝ → ℝ≥0∞ := fun m t ↦
    TauCeti.wolffIntegrand ((μSeq m).restrict U) αW pW (N : ℝ) x₀ t
  have hαp_eq : αW * pW - (N : ℝ) = 2 * (k : ℝ) - (N : ℝ) := by
    dsimp only [αW, pW]
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hk1_ne]
  have hpW_sub : 1 / (pW - 1) = (k : ℝ)⁻¹ := by dsimp only [pW]; simp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Uniform bound on gSeq m t for t ∈ I
  set R_hi : ℝ := max (2 * Metric.diam Ω) (c * r₀)
  have hcr₀_pos : 0 < c * r₀ := mul_pos hc hr₀
  set P_max : ℝ := max ((c * r₀) ^ (2 * (k : ℝ) - (N : ℝ))) (R_hi ^ (2 * (k : ℝ) - (N : ℝ)))
  set B : ℝ≥0∞ := (C₀ * ENNReal.ofReal P_max) ^ ((k : ℝ)⁻¹) / ENNReal.ofReal (c * r₀)
  have hB_ne : B ≠ ⊤ := by
    refine ENNReal.div_ne_top ?_ (ENNReal.ofReal_pos.mpr hcr₀_pos).ne'
    exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hk_pos.le)
      (ENNReal.mul_ne_top hC₀_ne ENNReal.ofReal_ne_top)
  have hg_le_B : ∀ m, ∀ t ∈ I, gSeq m t ≤ B := fun m t ht ↦ by
    have ht_pos : 0 < t := hcr₀_pos.trans ht.1
    have hμ_le : ((μSeq m).restrict U) (Metric.ball x₀ t) ≤ C₀ := by
      rw [Measure.restrict_apply measurableSet_ball]
      exact (measure_mono (Set.inter_subset_right.trans subset_closure)).trans (hC₀_bd m)
    have hpow_le : t ^ (2 * (k : ℝ) - (N : ℝ)) ≤ P_max := by
      have ht_le : t ≤ R_hi := ht.2.trans (le_max_left _ _)
      by_cases hexp : 0 ≤ 2 * (k : ℝ) - (N : ℝ)
      · exact (Real.rpow_le_rpow ht_pos.le ht_le hexp).trans (le_max_right _ _)
      · have hneg : 2 * (k : ℝ) - (N : ℝ) ≤ 0 := (lt_of_not_ge hexp).le
        exact (Real.rpow_le_rpow_of_nonpos hcr₀_pos ht.1.le hneg).trans (le_max_left _ _)
    dsimp only [gSeq, B]
    rw [TauCeti.wolffIntegrand_def, hαp_eq, hpW_sub]
    refine ENNReal.div_le_div ?_ (ENNReal.ofReal_le_ofReal ht.1.le)
    exact ENNReal.rpow_le_rpow
      (mul_le_mul' hμ_le (ENNReal.ofReal_le_ofReal hpow_le)) (inv_nonneg.mpr hk_pos.le)
  have hg_meas : ∀ m, Measurable (fun t : ℝ ↦ I.indicator (gSeq m) t) := fun m ↦ by
    refine Measurable.indicator ?_ measurableSet_Ioc
    have hg_eq : gSeq m = fun t : ℝ ↦
        ((((μSeq m).restrict U) (Metric.ball x₀ t) *
          ENNReal.ofReal (t ^ (αW * pW - (N : ℝ)))) ^ (1 / (pW - 1))) /
          ENNReal.ofReal t := funext fun t ↦ TauCeti.wolffIntegrand_def _ _ _ _ _ _
    rw [hg_eq]
    have hball_mono : Monotone fun t : ℝ ↦ ((μSeq m).restrict U) (Metric.ball x₀ t) :=
      fun s t hst ↦ measure_mono (Metric.ball_subset_ball hst)
    have hm1 : Measurable fun t : ℝ ↦ ((μSeq m).restrict U) (Metric.ball x₀ t) :=
      hball_mono.measurable
    have hm2 : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (αW * pW - (N : ℝ))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    have hm3 : Measurable fun t : ℝ ↦ ENNReal.ofReal t := ENNReal.measurable_ofReal
    exact ((hm1.mul hm2).pow_const _).div hm3
  -- Pointwise limsup bound for a.e. t ∈ I
  have hae_sphere := ae_measure_closedBall_eq_ball (μ := μ.restrict Ω)
    (by rwa [Measure.restrict_apply_univ]) x₀
  have hlimsup_ae : ∀ᵐ t ∂(volume.restrict I),
      Filter.limsup (fun m ↦ gSeq m t) atTop ≤
        TauCeti.wolffIntegrand (μ.restrict Ω) αW pW (N : ℝ) x₀ t := by
    have hae_I := ae_mono (Measure.restrict_le_self (s := I)) hae_sphere
    filter_upwards [hae_I, ae_restrict_mem measurableSet_Ioc] with t hball_eq ht
    have ht_pos : 0 < t := hcr₀_pos.trans ht.1
    have hlim_mass :
        Filter.limsup (fun m ↦ ((μSeq m).restrict U) (Metric.ball x₀ t)) atTop ≤
          (μ.restrict Ω) (Metric.ball x₀ t) := by
      have hK_comp : IsCompact (closure U ∩ Metric.closedBall x₀ t) :=
        hU_cl_comp.inter_right isClosed_closedBall
      have hle_K : ∀ m, ((μSeq m).restrict U) (Metric.ball x₀ t) ≤
          μSeq m (closure U ∩ Metric.closedBall x₀ t) := fun m ↦ by
        rw [Measure.restrict_apply measurableSet_ball]
        exact measure_mono ((Set.inter_subset_inter Metric.ball_subset_closedBall
          subset_closure).trans
          (by rw [Set.inter_comm]))
      have hle_s : ∀ s : ℝ, t < s →
          Filter.limsup (fun m ↦ ((μSeq m).restrict U) (Metric.ball x₀ t)) atTop ≤
            (μ.restrict Ω) (Metric.ball x₀ s) := fun s hs ↦ by
        have hV_open : IsOpen (Ω ∩ Metric.ball x₀ s) := hΩo.inter Metric.isOpen_ball
        have hKV : closure U ∩ Metric.closedBall x₀ t ⊆ Ω ∩ Metric.ball x₀ s :=
          Set.inter_subset_inter hU_cl_sub_Ω (Metric.closedBall_subset_ball hs)
        calc Filter.limsup (fun m ↦ ((μSeq m).restrict U) (Metric.ball x₀ t)) atTop
            ≤ Filter.limsup (fun m ↦ μSeq m (closure U ∩ Metric.closedBall x₀ t)) atTop :=
              Filter.limsup_le_limsup (Eventually.of_forall hle_K)
          _ ≤ μ (Ω ∩ Metric.ball x₀ s) :=
              limsup_measure_compact_le_of_tendstoVaguelyOn hV_open hK_comp hKV
                Set.inter_subset_left hμSeq_fin hμ_fin hvague
          _ = (μ.restrict Ω) (Metric.ball x₀ s) := by
              rw [Measure.restrict_apply measurableSet_ball, Set.inter_comm]
      have hinter : (⋂ n : ℕ, Metric.ball x₀ (t + 1 / ((n : ℝ) + 1))) = Metric.closedBall x₀ t := by
        ext y
        simp only [Set.mem_iInter, Metric.mem_ball, Metric.mem_closedBall]
        constructor
        · intro h
          refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
          exact (h n).le.trans (add_le_add le_rfl hn.le)
        · intro h n
          exact h.trans_lt (lt_add_of_pos_right t (by positivity))
      have hanti : Antitone fun n : ℕ ↦ Metric.ball x₀ (t + 1 / ((n : ℝ) + 1)) := fun i j hij ↦
        Metric.ball_subset_ball (add_le_add le_rfl
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)))
      have hmeas_inf : (μ.restrict Ω) (Metric.closedBall x₀ t) =
          ⨅ n : ℕ, (μ.restrict Ω) (Metric.ball x₀ (t + 1 / ((n : ℝ) + 1))) := by
        rw [← hinter]
        exact hanti.measure_iInter (fun _ ↦ measurableSet_ball.nullMeasurableSet) ⟨0, by
            rw [Measure.restrict_apply measurableSet_ball]
            exact ((measure_mono Set.inter_subset_right).trans_lt hμ).ne⟩
      rw [← hball_eq ht_pos, hmeas_inf]
      exact le_iInf fun n ↦ hle_s (t + 1 / ((n : ℝ) + 1)) (lt_add_of_pos_right t (by positivity))
    -- Pull monotone continuous map `z ↦ (z * C₁)^(1/k) / C₂` through `limsup`
    dsimp only [gSeq]
    simp_rw [TauCeti.wolffIntegrand_def, hαp_eq, hpW_sub]
    set C₁ : ℝ≥0∞ := ENNReal.ofReal (t ^ (2 * (k : ℝ) - (N : ℝ)))
    set C₂ : ℝ≥0∞ := ENNReal.ofReal t
    have hC₁_ne : C₁ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hC₂_pos : C₂ ≠ 0 := (ENNReal.ofReal_pos.mpr ht_pos).ne'
    have hC₂_ne : C₂ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcont_map : Continuous fun z : ℝ≥0∞ ↦ (z * C₁) ^ ((k : ℝ)⁻¹) / C₂ := by
      have hm1 : Continuous fun z : ℝ≥0∞ ↦ z * C₁ := ENNReal.continuous_mul_const hC₁_ne
      have hm2 : Continuous fun z : ℝ≥0∞ ↦ (z * C₁) ^ ((k : ℝ)⁻¹) :=
        (ENNReal.continuous_rpow_const (y := (k : ℝ)⁻¹)).comp hm1
      have hm3 : Continuous fun z : ℝ≥0∞ ↦ (z * C₁) ^ ((k : ℝ)⁻¹) * C₂⁻¹ :=
        (ENNReal.continuous_mul_const (ENNReal.inv_ne_top.mpr hC₂_pos)).comp hm2
      simpa [div_eq_mul_inv] using hm3
    have hmono_map : Monotone fun z : ℝ≥0∞ ↦ (z * C₁) ^ ((k : ℝ)⁻¹) / C₂ := fun z₁ z₂ hz ↦
      ENNReal.div_le_div_right
        (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_right hz zero_le)
          (inv_nonneg.mpr hk_pos.le)) C₂
    set F : ℝ≥0∞ → ℝ≥0∞ := fun z ↦ (z * C₁) ^ ((k : ℝ)⁻¹) / C₂
    set aSeq : ℕ → ℝ≥0∞ := fun m ↦ ((μSeq m).restrict U) (Metric.ball x₀ t)
    have hlimsup_comp :
        Filter.limsup (fun m ↦ F (aSeq m)) atTop ≤ F (Filter.limsup aSeq atTop) := by
      by_cases htop : Filter.limsup aSeq atTop = ⊤
      · rw [htop]
        by_cases hC₁0 : C₁ = 0
        · exfalso
          exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht_pos _)).ne' hC₁0
        · dsimp only [F]
          rw [ENNReal.top_mul hC₁0, ENNReal.top_rpow_of_pos (inv_pos.mpr hk_pos),
            ENNReal.top_div_of_ne_top hC₂_ne]
          exact le_top
      · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
        set L : ℝ≥0∞ := Filter.limsup aSeq atTop
        have hstep_tend : Tendsto (fun n : ℕ ↦ L + ENNReal.ofReal (1 / ((n : ℝ) + 1)))
            atTop (𝓝 L) := by
          have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
            have h0' : Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
                atTop (𝓝 (ENNReal.ofReal 0)) :=
              (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
            simpa [Function.comp_def] using h0'
          simpa using (tendsto_const_nhds (x := L)).add h0
        have hF_tend : Tendsto (fun n : ℕ ↦ F (L + ENNReal.ofReal (1 / ((n : ℝ) + 1))))
            atTop (𝓝 (F L)) :=
          (hcont_map.tendsto L).comp hstep_tend
        obtain ⟨n, hn⟩ := (hF_tend.eventually (isOpen_Iio.mem_nhds hy)).exists
        set b : ℝ≥0∞ := L + ENNReal.ofReal (1 / ((n : ℝ) + 1))
        have hLb : L < b :=
          ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        have hev : ∀ᶠ m in atTop, aSeq m < b :=
          Filter.eventually_lt_of_limsup_lt hLb (by isBoundedDefault)
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hev] with m hm
        exact (hmono_map hm.le).trans hn.le
    exact hlimsup_comp.trans (hmono_map hlim_mass)
  have hlimsup_int :
      Filter.limsup (fun m ↦ ∫⁻ t in I, gSeq m t) atTop ≤
        ∫⁻ t in I, TauCeti.wolffIntegrand (μ.restrict Ω) αW pW (N : ℝ) x₀ t := by
    have h1 := limsup_lintegral_le_of_le_const (μ := volume.restrict I)
      (by rw [Measure.restrict_apply_univ]; exact hI_fin) hB_ne
      (f := fun m t ↦ I.indicator (gSeq m) t) hg_meas (fun m t ↦ by
        by_cases ht : t ∈ I
        · rw [Set.indicator_of_mem ht]; exact hg_le_B m t ht
        · rw [Set.indicator_of_notMem ht]; exact zero_le)
    have heq_m : ∀ m, ∫⁻ t in I, gSeq m t = ∫⁻ t in I, I.indicator (gSeq m) t := fun m ↦
      (setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ Set.indicator_of_mem ht _).symm
    simp_rw [heq_m]
    refine h1.trans (lintegral_mono_ae ?_)
    filter_upwards [hlimsup_ae, ae_restrict_mem measurableSet_Ioc] with t ht_lim htI
    have hEq_t : (fun m ↦ I.indicator (gSeq m) t) = fun m ↦ gSeq m t :=
      funext fun m ↦ Set.indicator_of_mem htI _
    rw [hEq_t]
    exact ht_lim
  calc ENNReal.ofReal (a - ε / 2)
      ≤ Filter.limsup (fun m ↦ ENNReal.ofReal K * ∫⁻ t in I, gSeq m t) atTop :=
        Filter.le_limsup_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨m, hm⟩ := hb.exists
          exact (hstep_m m).trans hm
    _ ≤ ENNReal.ofReal K * Filter.limsup (fun m ↦ ∫⁻ t in I, gSeq m t) atTop := by
        by_cases htop : Filter.limsup (fun m ↦ ∫⁻ t in I, gSeq m t) atTop = ⊤
        · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']; exact le_top
        · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
          have hy_div : Filter.limsup (fun m ↦ ∫⁻ t in I, gSeq m t) atTop < y / ENNReal.ofReal K :=
            (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hK).ne')
              (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
          have hev := Filter.eventually_lt_of_limsup_lt hy_div (by isBoundedDefault)
          refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
          filter_upwards [hev] with m hm
          exact (mul_le_mul_of_nonneg_left hm.le zero_le).trans
            (ENNReal.mul_div_le)
    _ ≤ ENNReal.ofReal K * ∫⁻ t in I, TauCeti.wolffIntegrand (μ.restrict Ω) αW pW (N : ℝ) x₀ t :=
        mul_le_mul_of_nonneg_left hlimsup_int zero_le
    _ ≤ Wval := by
        dsimp only [Wval]
        rw [TauCeti.truncatedWolffPotential_def]
        exact mul_le_mul_of_nonneg_left
          (lintegral_mono_set fun t ht ↦ ⟨hcr₀_pos.trans ht.1, ht.2⟩) zero_le

/-! ### 5. Supercritical ($2k > N$) Labutin–Phuc–Verbitsky Wolff Potential Upper Bound -/

/-- **Supercritical ($2k > N$) Labutin–Phuc–Verbitsky Wolff Potential Upper Bound**:
proved completely by combining the Universal Reduction Theorem with
`supercritical_smooth_bound`. -/
theorem labutin_phucVerbitsky_supercritical
    (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (h2k : N < 2 * k) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin N))),
        IsUniformlyKMinusOneConvexDomain k Ω →
        ∀ (μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))),
          IsTrudingerWangMeasureOp k Ω μOp →
          ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))), μ Ω < ⊤ →
            ∀ (u : EuclideanSpace ℝ (Fin N) → EReal),
              IsKHessianDirichletSol k Ω μOp μ u →
              ∀ x ∈ Ω,
                u x ≤ ((ENNReal.ofReal K *
                  TauCeti.truncatedWolffPotential (μ.restrict Ω)
                    (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
                    (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) := by
  obtain ⟨C, hC_pos, hC⟩ := supercritical_smooth_bound (N := N) hk1 hkN h2k
  set K : ℝ := 2 * C * (2 : ℝ) ^ ((2 * k - N : ℕ) / (k : ℝ))
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, wolffBound_of_fixedScale_smooth_wolffBound hk1 hkN hK_pos one_pos ?_⟩
  intro U D hUo hDo hU_bdd hU_comp hU_sub _ v hv_inf hv_adm hv_fr x₀ r₀ hr₀ hcl_sub M hv_le
  have hN_pos : 0 < N := by omega
  have hx₀ : x₀ ∈ U := hcl_sub (Metric.mem_closedBall_self hr₀.le)
  have hr₀_le_diam : r₀ ≤ Metric.diam U := by
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN_pos⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hy_U : x₀ + r₀ • e₀ ∈ U := hcl_sub (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr₀, he₀, mul_one])
    have hdist : dist x₀ (x₀ + r₀ • e₀) = r₀ := by
      rw [dist_eq_norm, show x₀ - (x₀ + r₀ • e₀) = -(r₀ • e₀) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, he₀, mul_one]
    linarith [Metric.dist_le_diam_of_mem hU_bdd hx₀ hy_U]
  set d : ℝ := Metric.diam U
  have hdiam_pos : 0 < d := hr₀.trans_le hr₀_le_diam
  have hU_sub_ball : U ⊆ Metric.ball x₀ (2 * d) := fun y hy ↦ by
    rw [Metric.mem_ball]
    exact (Metric.dist_le_diam_of_mem hU_bdd hy hx₀).trans_lt (by linarith)
  have hbd := hC hUo hDo hU_comp hU_sub (hv_inf.of_le (by simp)).contDiffOn hv_adm hv_fr hx₀
    (by positivity : 0 < 2 * d) hU_sub_ball
  set μU : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)).restrict U
  have hint_U : IntegrableOn (fun x ↦ kHessianOp k v x) U := by
    have hHv := (contDiffOn_hessianMatrix (n := 1) hDo
      (hv_inf.of_le (by simp)).contDiffOn).continuousOn
    have hcont : ContinuousOn (fun x ↦ kHessianOp k v x) (closure U) := by
      simp_rw [kHessianOp_def]
      exact ((contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) k).continuous
        |>.comp_continuousOn hHv).mono hU_sub
    exact (hcont.integrableOn_compact hU_comp).mono_set subset_closure
  have hSv_nn : ∀ x ∈ U, 0 ≤ kHessianOp k v x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hv_adm x (hU_sub (subset_closure hx)))).2 k hk1 le_rfl
  set I : ℝ := ∫ x in U, kHessianOp k v x
  have hI_nn : 0 ≤ I := setIntegral_nonneg hUo.measurableSet hSv_nn
  have hμU_eq : ∀ r : ℝ, d < r → μU (Metric.ball x₀ r) = ENNReal.ofReal I := fun r hr ↦ by
    have hsub : U ⊆ Metric.ball x₀ r := fun y hy ↦ by
      rw [Metric.mem_ball]
      exact (Metric.dist_le_diam_of_mem hU_bdd hy hx₀).trans_lt hr
    rw [show μU (Metric.ball x₀ r) =
        ((volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)).restrict U)
          (Metric.ball x₀ r) from rfl,
      Measure.restrict_apply measurableSet_ball, Set.inter_eq_right.mpr hsub,
      withDensity_apply _ hUo.measurableSet]
    exact (ofReal_integral_eq_lintegral_ofReal hint_U
      ((ae_restrict_iff' hUo.measurableSet).mpr (Eventually.of_forall hSv_nn))).symm
  have hwolff_ge : ENNReal.ofReal ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹)) ≤
      ∫⁻ t in Set.Ioc (1 * r₀) (2 * d),
        TauCeti.wolffIntegrand μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t := by
    refine le_trans ?_ (lintegral_mono_set (s := Set.Ioc d (2 * d))
      fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
    have hconst_int : ENNReal.ofReal ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹)) =
        ∫⁻ _ in Set.Ioc d (2 * d),
          ENNReal.ofReal ((d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹) / (2 * d)) := by
      rw [setLIntegral_const, Real.volume_Ioc, show 2 * d - d = d by ring,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hdiam_pos.ne']
    rw [hconst_int]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := hdiam_pos.trans ht.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp1 :
        2 * (k : ℝ) / ((k : ℝ) + 1) * ((k : ℝ) + 1) - (N : ℝ) = ((2 * k - N : ℕ) : ℝ) := by
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hk1_ne, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    have hexp2 : 1 / (((k : ℝ) + 1) - 1) = (k : ℝ)⁻¹ := by simp
    rw [TauCeti.wolffIntegrand_def, hμU_eq t ht.1, hexp1, Real.rpow_natCast, hexp2,
      ← ENNReal.ofReal_mul hI_nn, ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (inv_nonneg.mpr hk_pos.le),
      ← ENNReal.ofReal_div_of_pos ht_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnum : (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹) ≤ (I * t ^ (2 * k - N)) ^ ((k : ℝ)⁻¹) := by
      rw [mul_comm I]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdiam_pos.le ht.1.le _) hI_nn)
        (inv_nonneg.mpr hk_pos.le)
    exact (div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * d)).trans
      (div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) ht_pos ht.2)
  have hscale_bd : -M ≤ K * ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹)) := by
    have hvx₀_le : v x₀ ≤ M := hv_le x₀ (Metric.mem_ball_self hr₀)
    have hpow2 : ((2 * d) ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹) =
        (2 : ℝ) ^ ((2 * k - N : ℕ) / (k : ℝ)) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹) := by
      rw [mul_pow, mul_assoc, Real.mul_rpow (pow_nonneg two_pos.le _) (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le, div_eq_mul_inv]
    rw [hpow2] at hbd
    dsimp only [K]
    linarith
  calc ENNReal.ofReal (-M)
      ≤ ENNReal.ofReal (K * ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹))) :=
        ENNReal.ofReal_le_ofReal hscale_bd
    _ = ENNReal.ofReal K * ENNReal.ofReal ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹)) :=
        ENNReal.ofReal_mul hK_pos.le
    _ ≤ ENNReal.ofReal K * ∫⁻ t in Set.Ioc (1 * r₀) (2 * d),
          TauCeti.wolffIntegrand μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t :=
        mul_le_mul_of_nonneg_left hwolff_ge zero_le

end UniversalReduction

end TauCeti.PDE

end
