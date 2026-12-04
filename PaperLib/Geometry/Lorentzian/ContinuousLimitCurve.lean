module

public import PaperLib.Geometry.Lorentzian.ContinuousGlobalCausality

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Limit Curve Theorem for `C^0` Lorentzian Metrics

This module establishes the `C^0` Lorentzian limit curve theorem on compact intervals and `[0, ∞)`
under uniform convergence with uniform Riemannian Lipschitz bounds and positive speed lower
bounds, all under standard Lean axioms.

## Main declarations

* `Lorentzian.isC0FutureCausalCurveOn_of_tendstoUniformlyOn_Icc`,
  `Lorentzian.isC0FutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn`,
  `Lorentzian.exists_c0LimitCurve_Ici`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Lorentzian

open TauCeti (WithMetric)

/-! ### 1. Arzelà--Ascoli Extraction and `C^0` Lorentzian Limit Curve Theorem -/

section LimitCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance instT2SpaceWithMetricContLim
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T2Space (WithMetric g_R) := (WithMetric.homeomorph g_R).symm.t2Space

local instance instPreconnectedSpaceWithMetricContLim
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    [PreconnectedSpace M] : PreconnectedSpace (WithMetric g_R) :=
  PreconnectedSpace.mk <| by
    rw [← (WithMetric.homeomorph g_R).symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ (WithMetric.homeomorph g_R).symm.continuous.continuousOn

local instance instT3SpaceWithMetricContLim
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T3Space (WithMetric g_R) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (WithMetric g_R) :=
    (WithMetric.homeomorph g_R).locallyCompactSpace_iff.mpr this
  infer_instance

omit [FiniteDimensional ℝ E] in
private theorem exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith
    {Y : Type*} [MetricSpace Y] {s : Set ℝ} (hs : IsCompact s) {f : ℕ → ℝ → Y} {C : ℝ≥0}
    (hf : ∀ n, LipschitzOnWith C (f n) s)
    (hcomp : ∀ t ∈ s, ∃ K : Set Y, IsCompact K ∧ ∀ n, f n t ∈ K) :
    ∃ (u : ℝ → Y) (φ : ℕ → ℕ),
      StrictMono φ ∧ LipschitzOnWith C u s ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) u atTop s := by
  classical
  rcases eq_empty_or_nonempty s with rfl | hs_ne
  · exact ⟨fun _ ↦ f 0 0, id, strictMono_id, by simp, by simp [tendstoUniformlyOn_empty]⟩
  let _ : Nonempty ↥s := hs_ne.to_subtype
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (↥s)
  obtain ⟨e, he⟩ := hDc.exists_eq_range hD.nonempty
  have hdiag : ∀ j (ψ : ℕ → ℕ), StrictMono ψ → ∃ y : Y, ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      Tendsto (fun n ↦ f (ψ (ψ' n)) (e j).1) atTop (𝓝 y) := fun j ψ _ ↦ by
    obtain ⟨K, hK, hmem⟩ := hcomp (e j).1 (e j).2
    obtain ⟨y, _, ψ', hψ', hy⟩ := hK.isSeqCompact (fun n ↦ hmem (ψ n))
    exact ⟨y, ψ', hψ', hy⟩
  obtain ⟨φ, hφ_mono, hφ_conv⟩ :=
    TauCeti.extraction_forall_exists_tendsto (x := fun j n ↦ f n (e j).1) hdiag
  choose y hy using hφ_conv
  have hlip_dist : ∀ n {t₁ t₂}, t₁ ∈ s → t₂ ∈ s → dist (f n t₁) (f n t₂) ≤ C * dist t₁ t₂ :=
    fun n {t₁ t₂} ht₁ ht₂ ↦ by
      simpa only [edist_dist, ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg dist_nonneg)] using hf n ht₁ ht₂
  have hcauchy_pt : ∀ t ∈ s, CauchySeq (fun k ↦ f (φ k) t) := fun t ht ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨⟨z, hz⟩, hzD, hzt⟩ := Metric.mem_closure_iff.mp
      (hD.closure_eq ▸ mem_univ (⟨t, ht⟩ : ↥s)) (ε / (3 * (C + 1 : ℝ))) (by positivity)
    obtain ⟨j, hj_eq⟩ := he ▸ hzD
    have hj_dist : dist (e j).1 t < ε / (3 * (C + 1 : ℝ)) := by
      rw [show (e j).1 = z from congrArg Subtype.val hj_eq]
      simpa [Subtype.dist_eq, dist_comm] using hzt
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hy j).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hC_bound : (C : ℝ) * dist (e j).1 t < ε / 3 := calc
      (C : ℝ) * dist (e j).1 t ≤ (C : ℝ) * (ε / (3 * (C + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hj_dist.le C.coe_nonneg
      _ < (C + 1 : ℝ) * (ε / (3 * (C + 1 : ℝ))) := by gcongr; linarith
      _ = ε / 3 := by field_simp
    calc dist (f (φ m) t) (f (φ n) t)
        ≤ dist (f (φ m) t) (f (φ m) (e j).1) + dist (f (φ m) (e j).1) (f (φ n) (e j).1) +
            dist (f (φ n) (e j).1) (f (φ n) t) := dist_triangle4 _ _ _ _
      _ < ε := by
          have hm1 := hlip_dist (φ m) ht (e j).2
          have hn1 := hlip_dist (φ n) (e j).2 ht
          rw [dist_comm t (e j).1] at hm1
          linarith [hN m hm n hn]
  have hlim_ex : ∀ t ∈ s, ∃ z : Y, Tendsto (fun k ↦ f (φ k) t) atTop (𝓝 z) := fun t ht ↦ by
    obtain ⟨K, hK, hmem⟩ := hcomp t ht
    obtain ⟨z, _, ψ', hψ', hz⟩ := hK.isSeqCompact (fun k ↦ hmem (φ k))
    exact ⟨z, tendsto_nhds_of_cauchySeq_of_subseq (hcauchy_pt t ht) hψ'.tendsto_atTop hz⟩
  choose u_s hu_s using fun t : ↥s ↦ hlim_ex t.1 t.2
  let u : ℝ → Y := fun t ↦ if ht : t ∈ s then u_s ⟨t, ht⟩ else f 0 0
  have hu_tend : ∀ t ∈ s, Tendsto (fun k ↦ f (φ k) t) atTop (𝓝 (u t)) := fun t ht ↦ by
    have heq : u t = u_s ⟨t, ht⟩ := by dsimp only [u]; split_ifs; rfl
    rw [heq]; exact hu_s ⟨t, ht⟩
  have hu_lip : LipschitzOnWith C u s := fun t₁ ht₁ t₂ ht₂ ↦ by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg dist_nonneg)]
    exact le_of_tendsto (Filter.Tendsto.dist (hu_tend t₁ ht₁) (hu_tend t₂ ht₂))
      (Eventually.of_forall fun k ↦ hlip_dist (φ k) ht₁ ht₂)
  have hequi : EquicontinuousOn (fun k ↦ f (φ k)) s := fun t ht U hU ↦ by
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_uniformity_dist.mp hU
    refine inter_mem_nhdsWithin s (Metric.ball_mem_nhds t (by positivity : 0 < ε / (C + 1)))
      |> Filter.mem_of_superset <| fun s' ⟨hs'_s, hs'_ball⟩ k ↦ hUε ?_
    rw [Metric.mem_ball, dist_comm s' t] at hs'_ball
    calc dist (f (φ k) t) (f (φ k) s') ≤ C * dist t s' := hlip_dist (φ k) ht hs'_s
      _ ≤ (C : ℝ) * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hs'_ball.le C.coe_nonneg
      _ < (C + 1 : ℝ) * (ε / (C + 1)) := by gcongr; linarith
      _ = ε := by field_simp
  exact ⟨u, φ, hφ_mono, hu_lip, EquicontinuousOn.tendstoUniformlyOn_of_tendsto hequi hs hu_tend⟩

private theorem exists_subseq_tendstoUniformlyOn_Ici_of_tendsto [T2Space M]
    [PreconnectedSpace M] [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    (p : M) {β_seq : ℕ → ℝ → M} (h0 : Tendsto (fun n ↦ β_seq n 0) atTop (𝓝 p))
    (hlip : ∀ n,
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq n) (Ici 0)) :
    ∃ (β : ℝ → M) (φ : ℕ → ℕ),
      StrictMono φ ∧ β 0 = p ∧
      (let _ : MetricSpace (WithMetric g_R) :=
          TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) ∧
        ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
          (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T)) := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have _ : ProperSpace (WithMetric g_R) := TauCeti.Manifold.properSpace_of_completeSpace I
  let p_w : WithMetric g_R := WithMetric.toWithMetric g_R p
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    (((WithMetric.continuous_toWithMetric (g := g_R)).tendsto p).comp h0) 1 zero_lt_one)
  let R₀ : ℝ := max 1 ((Finset.range (N₀ + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
    fun n ↦ dist (WithMetric.toWithMetric g_R (β_seq n 0)) p_w)
  have hR₀ : ∀ n, dist (WithMetric.toWithMetric g_R (β_seq n 0)) p_w ≤ R₀ := fun n ↦ by
    by_cases hn : n ≤ N₀
    · exact (Finset.le_sup' (fun m ↦ dist (WithMetric.toWithMetric g_R (β_seq m 0)) p_w)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · exact ((hN₀ n (le_of_not_ge hn)).le).trans (le_max_left _ _)
  have hcomp_pt : ∀ t ∈ Ici (0 : ℝ), ∃ K : Set (WithMetric g_R),
      IsCompact K ∧ ∀ n, (WithMetric.toWithMetric g_R ∘ β_seq n) t ∈ K := fun t ht ↦
    ⟨closedBall p_w (R₀ + t), isCompact_closedBall p_w (R₀ + t), fun n ↦ by
      have h0n := hlip n (self_mem_Ici : (0 : ℝ) ∈ Ici 0) ht
      rw [Function.comp_apply, Function.comp_apply, edist_dist, edist_dist, ENNReal.coe_one,
        one_mul, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht,
        ENNReal.ofReal_le_ofReal_iff ht, dist_comm] at h0n
      exact Metric.mem_closedBall.mpr
        ((dist_triangle (WithMetric.toWithMetric g_R (β_seq n t))
          (WithMetric.toWithMetric g_R (β_seq n 0)) p_w).trans
          (by linarith [h0n, hR₀ n]))⟩
  have hextract_m : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (u : ℝ → WithMetric g_R) (ψ' : ℕ → ℕ), StrictMono ψ' ∧
        TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (ψ (ψ' k)))
          u atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ψ _ ↦
    let ⟨u, ψ', hψ', _, hunif⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith
      isCompact_Icc (f := fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (ψ k))
      (fun k ↦ (hlip (ψ k)).mono Icc_subset_Ici_self)
      fun t ht ↦ let ⟨K, hK, hm⟩ := hcomp_pt t ht.1; ⟨K, hK, fun k ↦ hm (ψ k)⟩
    ⟨u, ψ', hψ', hunif⟩
  choose u_step ψ_step hψ_step hu_step using hextract_m
  let θ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun m ↦ Nat.rec
    ⟨ψ_step 0 id strictMono_id, hψ_step 0 id strictMono_id⟩
    (fun m θm ↦ ⟨θm.1 ∘ ψ_step (m + 1) θm.1 θm.2, θm.2.comp (hψ_step (m + 1) θm.1 θm.2)⟩) m
  have hθ_unif : ∀ m, ∃ u : ℝ → WithMetric g_R,
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq ((θ m).1 k))
        u atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ match m with
    | 0 => ⟨u_step 0 id strictMono_id, hu_step 0 id strictMono_id⟩
    | m + 1 => ⟨u_step (m + 1) (θ m).1 (θ m).2, hu_step (m + 1) (θ m).1 (θ m).2⟩
  have hsub : ∀ m n, m ≤ n → ∀ a, ∃ b, a ≤ b ∧ (θ n).1 a = (θ m).1 b := fun m n hmn a ↦ by
    induction n, hmn using Nat.le_induction generalizing a with
    | base => exact ⟨a, le_rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨b, hab, hb⟩ := ih (ψ_step (n + 1) (θ n).1 (θ n).2 a)
      exact ⟨b, ((hψ_step _ _ _).id_le a).trans hab, hb⟩
  let φ : ℕ → ℕ := fun k ↦ (θ k).1 k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (θ k).2 (((hψ_step (k + 1) (θ k).1 (θ k).2).id_le (k + 1)).trans_lt' k.lt_succ_self)
  have hconv_Icc : ∀ m : ℕ, ∃ u : ℝ → WithMetric g_R,
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
        u atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ by
    obtain ⟨u, hu⟩ := hθ_unif m
    refine ⟨u, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N', hN'⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
    refine eventually_atTop.mpr ⟨max m N', fun k hk t ht ↦ ?_⟩
    obtain ⟨b, hkb, hbk⟩ := hsub m k (le_trans (le_max_left m N') hk) k
    simpa only [φ, hbk] using hN' b ((le_max_right m N').trans (hk.trans hkb)) t ht
  choose u_m hu_m using hconv_Icc
  have hpt : ∀ t ∈ Ici (0 : ℝ), ∃ z : WithMetric g_R,
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop (𝓝 z) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    exact ⟨u_m m t, (hu_m m).tendsto_at ⟨ht, hm.le.trans (by exact_mod_cast Nat.le_succ m)⟩⟩
  choose u_w hu_w using fun t : ↥(Ici (0 : ℝ)) ↦ hpt t.1 t.2
  let β : ℝ → M := fun t ↦ if ht : 0 ≤ t then WithMetric.ofWithMetric (u_w ⟨t, ht⟩) else p
  have hβ_tend : ∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop
        (𝓝 (WithMetric.toWithMetric g_R (β t))) := fun t ht ↦ by
    have hite : β t = WithMetric.ofWithMetric (u_w ⟨t, ht⟩) := by
      dsimp only [β]; split_ifs with h; exacts [rfl, (h ht).elim]
    rw [congrArg (WithMetric.toWithMetric g_R) hite]; exact hu_w ⟨t, ht⟩
  have hβ0 : β 0 = p := congrArg WithMetric.ofWithMetric (tendsto_nhds_unique
    (hβ_tend 0 self_mem_Ici)
    ((WithMetric.continuous_toWithMetric.tendsto p).comp (h0.comp hφ_mono.tendsto_atTop)))
  have hβ_lip : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg]
      refine le_of_tendsto (Filter.Tendsto.dist (hβ_tend t₁ ht₁) (hβ_tend t₂ ht₂))
        (Eventually.of_forall fun k ↦ ?_)
      have hk := hlip (φ k) ht₁ ht₂
      rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hk
  refine ⟨β, φ, hφ_mono, hβ0, hβ_lip, fun T _ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt T
  have hT_sub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) :=
    Icc_subset_Icc_right (hm.le.trans (by exact_mod_cast Nat.le_succ m))
  exact ((hu_m m).mono hT_sub).congr_right fun t ht ↦
    tendsto_nhds_unique ((hu_m m).tendsto_at (hT_sub ht)) (hβ_tend t ht.1)

private theorem c0_ortho_seminorm_integral_le {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) (x₀ : M) {a b : ℝ} (hab : a ≤ b)
    {z : ℝ → E} (hz_int : IntegrableOn z (Ioc a b))
    (hz_perp : ∀ r ∈ Ioc a b, g x₀ (τ_or x₀) (z r) = 0) :
    Real.sqrt (g x₀ (∫ r in a..b, z r : E) (∫ r in a..b, z r : E)) ≤
      ∫ r in a..b, Real.sqrt (g x₀ (z r) (z r)) := by
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let T₀ : E := τ_or x₀
  have hT : gE T₀ T₀ < 0 := τ_or.timelike x₀
  have hcs : ∀ u w : E, gE T₀ u = 0 → gE T₀ w = 0 → gE u w ^ 2 ≤ gE u u * gE w w :=
    fun u w hu hw ↦ by
      by_cases hu0 : u = 0; · subst hu0; simp
      have huu : 0 < gE u u := hg.pos_of_ortho_timelike hT hu hu0
      set t : ℝ := -gE u w / gE u u
      have hperp : gE T₀ (t • u + w) = 0 := by
        simp only [map_add, map_smul, smul_eq_mul, hu, hw, mul_zero, add_zero]
      have hnn : 0 ≤ gE (t • u + w) (t • u + w) := hg.nonneg_of_ortho_timelike hT hperp
      have hcomm : gE w u = gE u w := g.apply_comm x₀ w u
      have hexpand : gE (t • u + w) (t • u + w) = t ^ 2 * gE u u + 2 * t * gE u w + gE w w := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hcomm]; ring
      have hcalc : (t ^ 2 * gE u u + 2 * t * gE u w + gE w w) * gE u u =
          gE u u * gE w w - gE u w ^ 2 := by dsimp only [t]; field_simp [huu.ne']; ring
      rw [hexpand] at hnn; nlinarith
  set Z : E := ∫ r in a..b, z r
  have hZ_perp : gE T₀ Z = 0 := by
    let L : E →L[ℝ] ℝ := gE T₀
    change L (∫ r in a..b, z r) = 0
    rw [← L.intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hz_int),
      intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_zero_of_forall_eq_zero hz_perp
  have hZ_nn : 0 ≤ gE Z Z := hg.nonneg_of_ortho_timelike hT hZ_perp
  rcases eq_or_lt_of_le hZ_nn with hZ0 | hZ_pos
  · change Real.sqrt (gE Z Z) ≤ _
    rw [← hZ0, Real.sqrt_zero, intervalIntegral.integral_of_le hab]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _
  · set ℓ : E →L[ℝ] ℝ := gE Z
    have hℓ_bound : ∀ r ∈ Ioc a b,
        ℓ (z r) ≤ Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r)) := fun r hr ↦ by
      have hzr_nn : 0 ≤ gE (z r) (z r) := hg.nonneg_of_ortho_timelike hT (hz_perp r hr)
      have hmul : ℓ (z r) ^ 2 ≤ (Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hZ_nn, Real.sq_sqrt hzr_nn]
        exact hcs Z (z r) hZ_perp (hz_perp r hr)
      exact (abs_le_of_sq_le_sq' hmul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
    have hint_norm : IntegrableOn (fun r ↦ Real.sqrt (gE (z r) (z r))) (Ioc a b) := by
      refine (hz_int.norm.const_mul (Real.sqrt ‖gE‖)).mono'
        ((gE.continuous₂.comp (continuous_id.prodMk continuous_id)).sqrt.comp_aestronglyMeasurable
          hz_int.aestronglyMeasurable) (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h3 : ‖(gE (z r)) (z r)‖ ≤ ‖gE‖ * ‖z r‖ ^ 2 := by
        nlinarith only [(gE (z r)).le_opNorm (z r), gE.le_opNorm (z r), norm_nonneg (z r)]
      refine (Real.sqrt_le_sqrt ((le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using h3))).trans_eq ?_
      rw [Real.sqrt_mul (ContinuousLinearMap.opNorm_nonneg gE), Real.sqrt_sq (norm_nonneg _)]
    have hmono : gE Z Z ≤ ∫ r in a..b, Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r)) := by
      have hℓ_int : ∫ r in a..b, ℓ (z r) = gE Z Z := by
        change ∫ r in a..b, ℓ (z r) = ℓ Z
        rw [← ℓ.intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hz_int)]
      nth_rw 1 [← hℓ_int]
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_on (ℓ.integrable_comp hz_int)
        (hint_norm.const_mul (Real.sqrt (gE Z Z))) measurableSet_Ioc hℓ_bound
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_of_mul_le_mul_left (hmono.trans_eq' (Real.mul_self_sqrt hZ_nn).symm)
      (Real.sqrt_pos.mpr hZ_pos)

private theorem c0Chart_cone_integral_bound [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ : M} {U : Set M} {c₁ ε c s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hc₁ : 0 < c₁)
    (hU_src : U ⊆ (chartAt H x₀).source)
    (hcone : ∀ y ∈ U, ∀ v : TangentSpace I y, IsC0FutureCausalVector τ_or y v →
      let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
      let T₀ : E := τ_or x₀
      let a₀ : ℝ := -g x₀ T₀ T₀
      let α : ℝ := (-g x₀ T₀ w) / a₀
      let P : E := w - α • T₀
      c₁ * Real.sqrt (g_R.inner y v v) ≤ -g x₀ T₀ w ∧
      Real.sqrt (g x₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * α)
    {γ : ℝ → M} (hγ : IsC0FutureCausalCurveOn τ_or γ s₁ s₂) (hmaps : MapsTo γ (Icc s₁ s₂) U)
    (hspeed : ∀ᵐ t ∂(volume.restrict (Icc s₁ s₂)),
      c ≤ ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) :
    let φ : ℝ → E := extChartAt I x₀ ∘ γ
    let T₀ : E := τ_or x₀
    let a₀ : ℝ := -g x₀ T₀ T₀
    let Δ : E := φ s₂ - φ s₁
    let αΔ : ℝ := (-g x₀ T₀ Δ) / a₀
    let PΔ : E := Δ - αΔ • T₀
    c₁ * c * (s₂ - s₁) ≤ -g x₀ T₀ Δ ∧
      Real.sqrt (g x₀ PΔ PΔ) ≤ (1 + ε) * Real.sqrt a₀ * αΔ := by
  intro φ T₀ a₀ Δ αΔ PΔ
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  have hAC := isLocalLipschitzCurveOn_absolutelyContinuousOnInterval_extChartAt hs Subset.rfl
    hγ.isLocalLipschitzCurveOn (hmaps.mono_right hU_src)
  have hint_deriv := hAC.intervalIntegrable_deriv_of_finiteDimensional
  have hftc : ∫ r in s₁..s₂, deriv φ r = Δ := hAC.integral_deriv_eq_sub_of_finiteDimensional
  have hae_diff : ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)),
      HasDerivAt φ (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r)
        (TauCeti.Manifold.curveVelocity I γ r)) r ∧
      IsC0FutureCausalVector τ_or (γ r) (TauCeti.Manifold.curveVelocity I γ r) ∧
      c ≤ Real.sqrt (g_R.inner (γ r) (TauCeti.Manifold.curveVelocity I γ r)
        (TauCeti.Manifold.curveVelocity I γ r)) := by
    have hsub : Ioc s₁ s₂ ⊆ Icc s₁ s₂ := Ioc_subset_Icc_self
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
        ((isC0FutureCausalCurveOn_iff τ_or γ s₁ s₂).mp hγ).2.2,
      ae_mono (Measure.restrict_mono hsub le_rfl) hspeed,
      ae_restrict_mem measurableSet_Ioc] with r ⟨hmd, hfc⟩ hsp hr
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_extChartAt (hU_src (hmaps (hsub hr))))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
    rw [norm_curveVelocity_toWithMetric_eq g_R γ r] at hsp
    exact ⟨hd, hfc, hsp⟩
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let L_T : E →L[ℝ] ℝ := -(gE T₀)
  let α_op : E →L[ℝ] ℝ := a₀⁻¹ • L_T
  let P_op : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - α_op.smulRight T₀
  have hα_Δ : α_op Δ = αΔ := by change a₀⁻¹ * -(gE T₀ Δ) = -gE T₀ Δ / a₀; ring
  have hP_Δ : P_op Δ = PΔ := by simp [P_op, hα_Δ, PΔ]
  have hae_cone : ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)),
      c₁ * c ≤ L_T (deriv φ r) ∧
      Real.sqrt (gE (P_op (deriv φ r)) (P_op (deriv φ r))) ≤
        (1 + ε) * Real.sqrt a₀ * α_op (deriv φ r) := by
    filter_upwards [hae_diff, ae_restrict_mem measurableSet_Ioc] with r ⟨hd, hfc, hsp⟩ hr
    rw [hd.deriv]
    set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r) (TauCeti.Manifold.curveVelocity I γ r)
    have hcr := hcone (γ r) (hmaps (Ioc_subset_Icc_self hr))
      (TauCeti.Manifold.curveVelocity I γ r) hfc
    have hαw : α_op w = -g x₀ T₀ w / a₀ := by change a₀⁻¹ * -(gE T₀ w) = -gE T₀ w / a₀; ring
    have hPw : P_op w = w - (-g x₀ T₀ w / a₀) • T₀ := by
      simp only [P_op, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        hαw]
    exact ⟨by change c₁ * c ≤ -g x₀ T₀ w; exact (mul_le_mul_of_nonneg_left hsp hc₁.le).trans hcr.1,
      by rw [hPw, hαw]; exact hcr.2⟩
  have hint_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hint_deriv
  have hint_P : IntegrableOn (fun r ↦ P_op (deriv φ r)) (Ioc s₁ s₂) := P_op.integrable_comp hint_Ioc
  have h_time : c₁ * c * (s₂ - s₁) ≤ -g x₀ T₀ Δ := by
    have hconst : ∫ _ in Ioc s₁ s₂, c₁ * c = c₁ * c * (s₂ - s₁) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hs, smul_eq_mul]; ring
    have hmono := setIntegral_mono_ae_restrict (integrableOn_const (hs := by simp))
      (L_T.integrable_comp hint_Ioc) (hae_cone.mono fun _ h ↦ h.1)
    have hL_int : ∫ r in Ioc s₁ s₂, L_T (deriv φ r) = L_T Δ := by
      rw [← intervalIntegral.integral_of_le hs, L_T.intervalIntegral_comp_comm hint_deriv, hftc]
    rwa [hconst, hL_int] at hmono
  have h_perp : ∀ r ∈ Ioc s₁ s₂, g x₀ (τ_or x₀) (P_op (deriv φ r)) = 0 := fun r _ ↦ by
    change gE T₀ (deriv φ r - (a₀⁻¹ * -(gE T₀ (deriv φ r))) • T₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, show (gE T₀) T₀ = -a₀ from (neg_neg _).symm]
    field_simp [ha₀.ne']; ring
  have h_ortho := c0_ortho_seminorm_integral_le hg τ_or x₀ hs hint_P h_perp
  rw [P_op.intervalIntegral_comp_comm hint_deriv, hftc, hP_Δ] at h_ortho
  have h_rhs_int := (α_op.integrable_comp hint_Ioc).const_mul ((1 + ε) * Real.sqrt a₀)
  have h_q_int : IntegrableOn
      (fun r ↦ Real.sqrt (g x₀ (P_op (deriv φ r)) (P_op (deriv φ r)))) (Ioc s₁ s₂) := by
    refine h_rhs_int.mono' ((gE.continuous₂.comp (continuous_id.prodMk
      continuous_id)).sqrt.comp_aestronglyMeasurable hint_P.aestronglyMeasurable) ?_
    filter_upwards [hae_cone] with r ⟨_, hq⟩; rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h_cone_int : ∫ r in s₁..s₂, Real.sqrt (g x₀ (P_op (deriv φ r)) (P_op (deriv φ r))) ≤
      (1 + ε) * Real.sqrt a₀ * αΔ := by
    rw [intervalIntegral.integral_of_le hs]
    refine (setIntegral_mono_ae_restrict h_q_int h_rhs_int (hae_cone.mono fun _ h ↦ h.2)).trans_eq
      ?_
    rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_const_mul,
      α_op.intervalIntegral_comp_comm hint_deriv, hftc, hα_Δ]
  exact ⟨h_time, h_ortho.trans h_cone_int⟩

private theorem c0_point_cone_bound_of_tendstoUniformlyOn_Icc [T2Space M] [PreconnectedSpace M]
    [I.Boundaryless] {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian)
    (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {β_seq : ℕ → ℝ → M} {β : ℝ → M}
    (hfc : ∀ k, IsC0FutureCausalCurveOn τ_or (β_seq k) a b)
    (hlip : TauCeti.Manifold.IsLocalLipschitzCurveOn I β (Icc a b)) {c : ℝ} (hc : 0 < c)
    (hspeed : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc a b)),
      c ≤ ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖)
    (hunif :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
        (WithMetric.toWithMetric g_R ∘ β) atTop (Icc a b))
    (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I β t₀) {ε : ℝ} (hε : 0 < ε) :
    let x₀ : M := β t₀
    let T₀ : E := τ_or x₀
    let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
    let a₀ : ℝ := -gE T₀ T₀
    let v₀ : E := TauCeti.Manifold.curveVelocity I β t₀
    ∃ c₁ > 0, c₁ * c ≤ -gE T₀ v₀ ∧
      Real.sqrt (gE (v₀ - ((-gE T₀ v₀) / a₀) • T₀) (v₀ - ((-gE T₀ v₀) / a₀) • T₀)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-gE T₀ v₀) / a₀) := by
  intro x₀ T₀ gE a₀ v₀
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hv₀_deriv : HasDerivAt (extChartAt I x₀ ∘ β) v₀ t₀ :=
    TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
  obtain ⟨U, c₁, hU_nhds, hU_src, hc₁_pos, hcone⟩ :=
    exists_nhds_c0Chart_cone_bounds hg τ_or g_R x₀ hε
  have hU_w : WithMetric.ofWithMetric ⁻¹' U ∈ 𝓝 (WithMetric.toWithMetric g_R x₀) :=
    (WithMetric.continuous_ofWithMetric (g := g_R)).continuousAt.preimage_mem_nhds
      (by simpa using hU_nhds)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_w
  have hβ_cont : ContinuousWithinAt (WithMetric.toWithMetric g_R ∘ β) (Icc a b) t₀ :=
    WithMetric.continuous_toWithMetric.continuousAt.comp_continuousWithinAt
      (hlip.continuousOn t₀ (Ioo_subset_Icc_self ht₀))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (hβ_cont.tendsto (Metric.ball_mem_nhds _ (half_pos hr_pos)))
  let δ : ℝ := min (δ₁ / 2) (b - t₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (sub_pos.mpr ht₀.2)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif (r / 2) (half_pos hr_pos))
  have hβ_dist : ∀ t ∈ Icc t₀ (t₀ + δ), t ∈ Icc a b ∧
      dist (WithMetric.toWithMetric g_R (β t)) (WithMetric.toWithMetric g_R x₀) < r / 2 :=
    fun t ht ↦ by
      have ht_Icc : t ∈ Icc a b :=
        ⟨ht₀.1.le.trans ht.1, ht.2.trans (by linarith [min_le_right (δ₁ / 2) (b - t₀)])⟩
      have hlt : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, min_le_left (δ₁ / 2) (b - t₀)]
      exact ⟨ht_Icc, Metric.mem_ball.mp (hδ₁ ⟨Metric.mem_ball.mpr hlt, ht_Icc⟩)⟩
  have hβ_maps : MapsTo β (Icc t₀ (t₀ + δ)) U := fun t ht ↦
    hr_ball (Metric.mem_ball.mpr ((hβ_dist t ht).2.trans (half_lt_self hr_pos)))
  have hk_maps : ∀ k ≥ K, MapsTo (β_seq k) (Icc t₀ (t₀ + δ)) U := fun k hk t ht ↦ by
    obtain ⟨ht_Icc, hdist_β⟩ := hβ_dist t ht
    have hdist_k : dist (WithMetric.toWithMetric g_R (β_seq k t))
        (WithMetric.toWithMetric g_R (β t)) < r / 2 := by rw [dist_comm]; exact hK k hk t ht_Icc
    exact hr_ball (Metric.mem_ball.mpr
      ((dist_triangle _ (WithMetric.toWithMetric g_R (β t)) _).trans_lt (by linarith)))
  have hcont_t : Continuous (fun w : E ↦ -gE T₀ w) := (gE T₀).continuous.neg
  have hcont_P : Continuous (fun w : E ↦ Real.sqrt (gE (w - ((-gE T₀ w) / a₀) • T₀)
      (w - ((-gE T₀ w) / a₀) • T₀))) :=
    let p : E → E := fun w ↦ w - ((-gE T₀ w) / a₀) • T₀
    have hp : Continuous p := continuous_id.sub ((hcont_t.div_const a₀).smul continuous_const)
    (gE.continuous₂.comp (hp.prodMk hp)).sqrt
  have hcont_R : Continuous (fun w : E ↦ (1 + ε) * Real.sqrt a₀ * ((-gE T₀ w) / a₀)) :=
    continuous_const.mul (hcont_t.div_const a₀)
  have h_step : ∀ h ∈ Ioo 0 δ,
      let Δ := (extChartAt I x₀ ∘ β) (t₀ + h) - (extChartAt I x₀ ∘ β) t₀
      c₁ * c * h ≤ -gE T₀ Δ ∧
      Real.sqrt (gE (Δ - ((-gE T₀ Δ) / a₀) • T₀) (Δ - ((-gE T₀ Δ) / a₀) • T₀)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-gE T₀ Δ) / a₀) := fun h hh ↦ by
    have hsub_Icc : Icc t₀ (t₀ + h) ⊆ Icc a b :=
      Icc_subset_Icc ht₀.1.le (by linarith [hh.2, min_le_right (δ₁ / 2) (b - t₀)])
    have hk_bound : ∀ k ≥ K,
        let Δk := (extChartAt I x₀ ∘ β_seq k) (t₀ + h) - (extChartAt I x₀ ∘ β_seq k) t₀
        c₁ * c * h ≤ -gE T₀ Δk ∧
        Real.sqrt (gE (Δk - ((-gE T₀ Δk) / a₀) • T₀) (Δk - ((-gE T₀ Δk) / a₀) • T₀)) ≤
          (1 + ε) * Real.sqrt a₀ * ((-gE T₀ Δk) / a₀) := fun k hk ↦ by
      have h1 := c0Chart_cone_integral_bound hg τ_or g_R (by linarith [hh.1] : t₀ ≤ t₀ + h)
        hc₁_pos hU_src hcone
        ((hfc k).mono ht₀.1.le (by linarith [hh.1])
          (by linarith [hh.2, min_le_right (δ₁ / 2) (b - t₀)]))
        ((hk_maps k hk).mono_left (Icc_subset_Icc_right (by linarith [hh.2])))
        (ae_mono (Measure.restrict_mono hsub_Icc le_rfl) (hspeed k))
      rw [add_sub_cancel_left] at h1; exact h1
    have hpt_tend : ∀ t ∈ Icc t₀ (t₀ + δ),
        Tendsto (fun k ↦ (extChartAt I x₀ ∘ β_seq k) t) atTop
          (𝓝 ((extChartAt I x₀ ∘ β) t)) := fun t ht ↦
      ((continuousOn_extChartAt x₀).continuousAt
        ((isOpen_extChartAt_source (I := I) x₀).mem_nhds
          (by rw [extChartAt_source]; exact hU_src (hβ_maps ht)))).tendsto.comp
        (((WithMetric.continuous_ofWithMetric (g := g_R)).tendsto _).comp
          (hunif.tendsto_at (hβ_dist t ht).1))
    have hΔ_tend := (hpt_tend (t₀ + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩).sub
      (hpt_tend t₀ ⟨le_rfl, by linarith only [hδ_pos]⟩)
    exact ⟨ge_of_tendsto (hcont_t.continuousAt.tendsto.comp hΔ_tend)
        (eventually_atTop.mpr ⟨K, fun k hk ↦ (hk_bound k hk).1⟩),
      le_of_tendsto_of_tendsto (hcont_P.continuousAt.tendsto.comp hΔ_tend)
        (hcont_R.continuousAt.tendsto.comp hΔ_tend)
        (eventually_atTop.mpr ⟨K, fun k hk ↦ (hk_bound k hk).2⟩)⟩
  have h_slope_bound : ∀ h ∈ Ioo 0 δ,
      let wh := h⁻¹ • ((extChartAt I x₀ ∘ β) (t₀ + h) - (extChartAt I x₀ ∘ β) t₀)
      c₁ * c ≤ -gE T₀ wh ∧
      Real.sqrt (gE (wh - ((-gE T₀ wh) / a₀) • T₀) (wh - ((-gE T₀ wh) / a₀) • T₀)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-gE T₀ wh) / a₀) := fun h hh ↦ by
    obtain ⟨ht1, hP1⟩ := h_step h hh
    set Δ := (extChartAt I x₀ ∘ β) (t₀ + h) - (extChartAt I x₀ ∘ β) t₀
    have h1 : c₁ * c ≤ -gE T₀ (h⁻¹ • Δ) := by
      rw [map_smul, smul_eq_mul]
      calc c₁ * c = h⁻¹ * (c₁ * c * h) := by field_simp [hh.1.ne']
        _ ≤ h⁻¹ * -(gE T₀ Δ) := mul_le_mul_of_nonneg_left ht1 (inv_nonneg.mpr hh.1.le)
        _ = -(h⁻¹ * gE T₀ Δ) := by ring
    have hlin_P : h⁻¹ • Δ - ((-gE T₀ (h⁻¹ • Δ)) / a₀) • T₀ =
        h⁻¹ • (Δ - ((-gE T₀ Δ) / a₀) • T₀) := by
      simp only [map_smul, smul_eq_mul, smul_sub, smul_smul]; ring_nf
    have hsq : gE (h⁻¹ • (Δ - ((-gE T₀ Δ) / a₀) • T₀)) (h⁻¹ • (Δ - ((-gE T₀ Δ) / a₀) • T₀)) =
        h⁻¹ ^ 2 * gE (Δ - ((-gE T₀ Δ) / a₀) • T₀) (Δ - ((-gE T₀ Δ) / a₀) • T₀) := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    refine ⟨h1, ?_⟩
    rw [hlin_P, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hh.1.le),
      map_smul, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hP1 (inv_nonneg.mpr hh.1.le),
      show h⁻¹ * ((1 + ε) * Real.sqrt a₀ * (-gE T₀ Δ / a₀)) =
        (1 + ε) * Real.sqrt a₀ * (-(h⁻¹ * gE T₀ Δ) / a₀) by ring]
  have h_slope_tend : Tendsto
      (fun h : ℝ ↦ h⁻¹ • ((extChartAt I x₀ ∘ β) (t₀ + h) - (extChartAt I x₀ ∘ β) t₀))
      (𝓝[>] 0) (𝓝 v₀) := by
    simpa only [slope_def_module, zero_add, sub_zero, add_sub_cancel_left] using
      hv₀_deriv.tendsto_slope_zero_right
  refine ⟨c₁, hc₁_pos,
    ge_of_tendsto (hcont_t.continuousAt.tendsto.comp h_slope_tend)
      (mem_of_superset (Ioo_mem_nhdsGT hδ_pos) fun h hh ↦ (h_slope_bound h hh).1),
    le_of_tendsto_of_tendsto (hcont_P.continuousAt.tendsto.comp h_slope_tend)
      (hcont_R.continuousAt.tendsto.comp h_slope_tend)
      (mem_of_superset (Ioo_mem_nhdsGT hδ_pos) fun h hh ↦ (h_slope_bound h hh).2)⟩

/-- **Local `C^0` Lorentzian limit curve theorem on compact intervals.** A sequence of locally
Lipschitz future-pointing causal curves `β_seq k` on `[a, b]` with uniform positive `g_R`-speed
`c > 0` almost everywhere, converging uniformly on `[a, b]` (in `WithMetric g_R`) to a locally
Lipschitz curve `β`, has a locally Lipschitz future-pointing causal limit `β` on `[a, b]`. -/
theorem isC0FutureCausalCurveOn_of_tendstoUniformlyOn_Icc [T2Space M] [PreconnectedSpace M]
    [I.Boundaryless] {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian)
    (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {a b : ℝ} (hab : a < b) {β_seq : ℕ → ℝ → M} {β : ℝ → M}
    (hfc : ∀ k, IsC0FutureCausalCurveOn τ_or (β_seq k) a b)
    (hlip : TauCeti.Manifold.IsLocalLipschitzCurveOn I β (Icc a b)) {c : ℝ} (hc : 0 < c)
    (hspeed : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc a b)),
      c ≤ ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖)
    (hunif :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
        (WithMetric.toWithMetric g_R ∘ β) atTop (Icc a b)) :
    IsC0FutureCausalCurveOn τ_or β a b := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  rw [isC0FutureCausalCurveOn_iff]
  refine ⟨hab, hlip, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    hlip.ae_mdifferentiableAt_Icc, ae_restrict_mem measurableSet_Ioo] with t₀ hmd ht₀
  let x₀ : M := β t₀
  let T₀ : E := τ_or x₀
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let a₀ : ℝ := -gE T₀ T₀
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  let v₀ : E := TauCeti.Manifold.curveVelocity I β t₀
  have h_eps : ∀ ε > 0, ∃ c₁ > 0, c₁ * c ≤ -gE T₀ v₀ ∧
      Real.sqrt (gE (v₀ - ((-gE T₀ v₀) / a₀) • T₀) (v₀ - ((-gE T₀ v₀) / a₀) • T₀)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-gE T₀ v₀) / a₀) := fun ε hε ↦
    c0_point_cone_bound_of_tendstoUniformlyOn_Icc hg τ_or g_R ht₀ hfc hlip hc hspeed hunif hmd hε
  obtain ⟨c₁, hc₁_pos, h_time, _⟩ := h_eps 1 one_pos
  have hv_time : gE v₀ T₀ < 0 := by
    have hcomm : gE v₀ T₀ = gE T₀ v₀ := g.apply_comm x₀ v₀ T₀
    rw [hcomm]; nlinarith
  have hv_time' : gE T₀ v₀ < 0 := by
    have hcomm : gE T₀ v₀ = gE v₀ T₀ := g.apply_comm x₀ T₀ v₀
    rw [hcomm]; exact hv_time
  set α₀ : ℝ := (-gE T₀ v₀) / a₀
  set P₀ : E := v₀ - α₀ • T₀
  have hP₀_perp : gE T₀ P₀ = 0 := by
    simp only [P₀, map_sub, map_smul, smul_eq_mul, α₀, a₀]
    field_simp [show (gE T₀) T₀ ≠ 0 from (τ_or.timelike x₀).ne]; ring
  have hP₀_le : Real.sqrt (gE P₀ P₀) ≤ Real.sqrt a₀ * α₀ := by
    refine le_of_forall_pos_le_add fun δ' hδ' ↦ ?_
    have hmul_pos : 0 < Real.sqrt a₀ * α₀ :=
      mul_pos (Real.sqrt_pos.mpr ha₀) (div_pos (neg_pos.mpr hv_time') ha₀)
    have hα₀_ne : α₀ ≠ 0 := (div_pos (neg_pos.mpr hv_time') ha₀).ne'
    obtain ⟨_, _, _, hP_eps⟩ := h_eps (δ' / (Real.sqrt a₀ * α₀)) (div_pos hδ' hmul_pos)
    exact hP_eps.trans_eq (by field_simp [hmul_pos.ne', hα₀_ne])
  have hP₀_sq : gE P₀ P₀ ≤ a₀ * α₀ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hP₀_le 2
    have hP₀_nn : 0 ≤ gE P₀ P₀ := hg.nonneg_of_ortho_timelike (τ_or.timelike x₀) hP₀_perp
    rwa [Real.sq_sqrt hP₀_nn, mul_pow, Real.sq_sqrt ha₀.le] at hsq
  have hv_null : gE v₀ v₀ ≤ 0 := by
    have hcomm : gE T₀ P₀ = gE P₀ T₀ := g.apply_comm x₀ T₀ P₀
    have hsplit : gE v₀ v₀ = -a₀ * α₀ ^ 2 + gE P₀ P₀ := by
      conv_lhs => rw [show v₀ = α₀ • T₀ + P₀ by simp [P₀]]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP₀_perp, ← hcomm, a₀]; ring
    linarith
  exact ⟨hmd, (isC0FutureCausalVector_iff τ_or x₀ (TauCeti.Manifold.curveVelocity I β t₀)).mpr
    ⟨hv_null, hv_time⟩⟩

/-- **Global `C^0` Lorentzian limit curve theorem on `[0, ∞)` for a given uniform limit.** A
sequence of locally Lipschitz future-pointing causal curves `β_seq k` on `[0, T]` (`T > 0`) with
uniform positive `g_R`-speed `c > 0` almost everywhere, converging uniformly on every compact
interval `[0, T]` to a locally Lipschitz curve `β`, yields a limit curve `β` that is locally
Lipschitz future-pointing causal on every `[a, b]` (`0 ≤ a < b`) and does not converge to any point
of `M` as `t → +∞`. -/
theorem isC0FutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn [T2Space M]
    [PreconnectedSpace M] [I.Boundaryless] {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {β_seq : ℕ → ℝ → M} {β : ℝ → M}
    (hfc : ∀ k (T : ℝ), 0 < T → IsC0FutureCausalCurveOn τ_or (β_seq k) 0 T)
    (hlip : ∀ T > 0, TauCeti.Manifold.IsLocalLipschitzCurveOn I β (Icc 0 T))
    {c : ℝ} (hc : 0 < c)
    (hspeed : ∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      c ≤ ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖)
    (hunif :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
        (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T)) :
    (∀ a b : ℝ, 0 ≤ a → a < b → IsC0FutureCausalCurveOn τ_or β a b) ∧
      ¬ ∃ p : M, Tendsto β atTop (𝓝 p) := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine ⟨fun a b ha hab ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · have hb : 0 < b := ha.trans_lt hab
    exact isC0FutureCausalCurveOn_of_tendstoUniformlyOn_Icc hg τ_or g_R hab
      (fun k ↦ (hfc k b hb).mono ha hab le_rfl) ((hlip b hb).mono (Icc_subset_Icc_left ha)) hc
      (fun k ↦ ae_mono (Measure.restrict_mono (Icc_subset_Icc_left ha) le_rfl) (hspeed k b hb))
      ((hunif b hb).mono (Icc_subset_Icc_left ha))
  · obtain ⟨U, c₁, hU_nhds, hU_src, hc₁_pos, hcone⟩ :=
      exists_nhds_c0Chart_cone_bounds hg τ_or g_R p one_pos
    have hU_w : WithMetric.ofWithMetric ⁻¹' U ∈ 𝓝 (WithMetric.toWithMetric g_R p) :=
      (WithMetric.continuous_ofWithMetric (g := g_R)).continuousAt.preimage_mem_nhds
        (by simpa using hU_nhds)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_w
    have hp_w : Tendsto (fun t ↦ WithMetric.toWithMetric g_R (β t)) atTop
        (𝓝 (WithMetric.toWithMetric g_R p)) :=
      (WithMetric.continuous_toWithMetric.tendsto p).comp hp
    obtain ⟨T₀', hT₀'⟩ := eventually_atTop.mp (hp_w (Metric.ball_mem_nhds _ (half_pos hr_pos)))
    let T₀ : ℝ := max T₀' 0
    have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
    have hβ_ball : ∀ t ≥ T₀,
        dist (WithMetric.toWithMetric g_R (β t)) (WithMetric.toWithMetric g_R p) < r / 2 :=
      fun t ht ↦ Metric.mem_ball.mp (hT₀' t ((le_max_left T₀' 0).trans ht))
    let gEp : E →L[ℝ] ℝ := g p (τ_or p)
    let u : ℝ → ℝ := fun t ↦ -gEp (extChartAt I p (β t))
    have hN_bound : ∀ N : ℕ, 1 ≤ N → c₁ * c * (N : ℝ) ≤ u (T₀ + N) - u T₀ := fun N hN ↦ by
      have hT_pos : 0 < T₀ + N := by positivity
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif (T₀ + N) hT_pos) (r / 2) (half_pos hr_pos))
      have hk_maps : ∀ k ≥ K, MapsTo (β_seq k) (Icc T₀ (T₀ + N)) U := fun k hk t ht ↦ by
        have hdist_β := hβ_ball t ht.1
        have hdist_k : dist (WithMetric.toWithMetric g_R (β_seq k t))
            (WithMetric.toWithMetric g_R (β t)) < r / 2 := by
          rw [dist_comm]; exact hK k hk t ⟨hT₀_nn.trans ht.1, ht.2⟩
        exact hr_ball (Metric.mem_ball.mpr
          ((dist_triangle _ (WithMetric.toWithMetric g_R (β t)) _).trans_lt (by linarith)))
      have hk_step : ∀ k ≥ K, c₁ * c * (N : ℝ) ≤
          -gEp (extChartAt I p (β_seq k (T₀ + N)) - extChartAt I p (β_seq k T₀)) := fun k hk ↦ by
        have hT_lt : T₀ < T₀ + N :=
          lt_add_of_pos_right T₀ (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
        have h1 := c0Chart_cone_integral_bound hg τ_or g_R hT_lt.le
          hc₁_pos hU_src hcone ((hfc k (T₀ + N) hT_pos).mono hT₀_nn hT_lt le_rfl)
          (hk_maps k hk)
          (ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hT₀_nn) le_rfl)
            (hspeed k (T₀ + N) hT_pos))
        rw [add_sub_cancel_left] at h1; exact h1.1
      have hpt_tend : ∀ t ∈ Icc T₀ (T₀ + N),
          Tendsto (fun k ↦ extChartAt I p (β_seq k t)) atTop (𝓝 (extChartAt I p (β t))) :=
        fun t ht ↦ ((continuousOn_extChartAt p).continuousAt
          ((isOpen_extChartAt_source (I := I) p).mem_nhds
            (by simpa using hU_src (hr_ball (Metric.mem_ball.mpr
              ((hβ_ball t ht.1).trans (half_lt_self hr_pos))))))).tendsto.comp
          (((WithMetric.continuous_ofWithMetric (g := g_R)).tendsto _).comp
            ((hunif (T₀ + N) hT_pos).tendsto_at ⟨hT₀_nn.trans ht.1, ht.2⟩))
      have hΔ_tend : Tendsto
          (fun k ↦ -gEp (extChartAt I p (β_seq k (T₀ + N)) - extChartAt I p (β_seq k T₀)))
          atTop (𝓝 (u (T₀ + N) - u T₀)) := by
        rw [show u (T₀ + N) - u T₀ = -gEp (extChartAt I p (β (T₀ + N)) - extChartAt I p (β T₀)) by
          simp only [u, map_sub]; ring]
        have hT_le : T₀ ≤ T₀ + N := le_add_of_nonneg_right (Nat.cast_nonneg N)
        exact gEp.continuous.neg.continuousAt.tendsto.comp
          ((hpt_tend (T₀ + N) ⟨hT_le, le_rfl⟩).sub (hpt_tend T₀ ⟨le_rfl, hT_le⟩))
      exact ge_of_tendsto hΔ_tend (eventually_atTop.mpr ⟨K, hk_step⟩)
    have hu_tend : Tendsto (fun N : ℕ ↦ u (T₀ + N)) atTop (𝓝 (-gEp (extChartAt I p p))) :=
      (gEp.continuous.neg.continuousAt.tendsto.comp
        ((continuousAt_extChartAt p).tendsto.comp hp)).comp
        (tendsto_atTop_add_const_left atTop T₀ tendsto_natCast_atTop_atTop)
    have hle : (fun N : ℕ ↦ u T₀ + c₁ * c * (N : ℝ)) ≤ᶠ[atTop]
        (fun N : ℕ ↦ u (T₀ + N)) :=
      eventually_atTop.mpr ⟨1, fun N hN ↦ by linarith [hN_bound N hN]⟩
    have htop : Tendsto (fun N : ℕ ↦ u T₀ + c₁ * c * (N : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hc₁_pos hc))
    exact not_tendsto_atTop_of_tendsto_nhds hu_tend (tendsto_atTop_mono' atTop hle htop)

/-- **`C^0` Lorentzian limit curve theorem on `[0, ∞)`.** Given a sequence of `1`-Lipschitz
future-pointing causal curves `β_seq n` on `[0, ∞)` into a complete Riemannian spacetime
`(M, g, τ_or, g_R)` with uniform positive `g_R`-speed `c > 0` almost everywhere and initial points
`β_seq n 0 → p`, there exist a subsequence `φ` and a future-inextendible `1`-Lipschitz
future-pointing causal curve `β : ℝ → M` with `β 0 = p` converging uniformly on every `[0, T]`. -/
theorem exists_c0LimitCurve_Ici [T2Space M] [PreconnectedSpace M] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    (p : M) {β_seq : ℕ → ℝ → M} (h0 : Tendsto (fun n ↦ β_seq n 0) atTop (𝓝 p))
    (hfc : ∀ n (T : ℝ), 0 < T → IsC0FutureCausalCurveOn τ_or (β_seq n) 0 T)
    (hlip : ∀ n,
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq n) (Ici 0))
    {c : ℝ} (hc : 0 < c)
    (hspeed : ∀ n (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      c ≤ ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq n) t‖) :
    ∃ (β : ℝ → M) (φ : ℕ → ℕ),
      StrictMono φ ∧ β 0 = p ∧
      (let _ : MetricSpace (WithMetric g_R) :=
          TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) ∧
        ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
          (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T)) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → IsC0FutureCausalCurveOn τ_or β a b) ∧
      ¬ ∃ q : M, Tendsto β atTop (𝓝 q) := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨β, φ, hφ, hβ0, hβ_lip, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_Ici_of_tendsto g_R hcomp p h0 hlip
  have hβ_loc : ∀ T > 0, TauCeti.Manifold.IsLocalLipschitzCurveOn I β (Icc 0 T) := fun T _ ↦
    TauCeti.Manifold.IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R
      (hβ_lip.mono Icc_subset_Ici_self)
  obtain ⟨hβ_fc, hβ_not⟩ :=
    isC0FutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn hg τ_or g_R
      (fun k T hT ↦ hfc (φ k) T hT) hβ_loc hc (fun k T hT ↦ hspeed (φ k) T hT) hunif
  exact ⟨β, φ, hφ, hβ0, ⟨hβ_lip, hunif⟩, hβ_fc, hβ_not⟩

end LimitCurve

end Lorentzian

end
