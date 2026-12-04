module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CauchyFantappie
public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain

import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Exhaustion Normal-Family Extraction and Hardy–Littlewood Hölder Regularity

Under standard Lean axioms, exhaustion normal-family and Hardy–Littlewood
boundary-distance-to-Hölder machinery on
bounded domains `Ω ⊆ ℂ^{n+1}` with local `C²` defining functions:

* `Complex.infDist_frontier_le_of_subset`: monotonicity of `infDist z (frontier D)` under domain
  inclusion `D₁ ⊆ D₂`.
* `Complex.exists_exhaustion_index_of_isCompact`: every compact subset `K ⊆ Ω` is contained in
  `D k₀` along an increasing open exhaustion `D k ↑ Ω`.
* `Complex.exists_subseq_tendsto_of_bdd_locallyLipschitz`: Cantor diagonalization on a countable
  dense subset extracting a locally uniformly convergent subsequence from uniformly bounded,
  locally uniformly Lipschitz functions along an exhaustion.
* `Complex.norm_sub_le_on_segment_of_exhaustion_fderiv`: passage of the exhaustion gradient bound
  `‖fderiv ℝ (w k) z‖ ≤ C * dist(z, ∂D_k)^{-(1-α)}` to chord increments along convex segments
  `segment ℝ a b ⊆ Ω`.
* `Complex.differentiableAt_complex_of_dbar0_eq_zero` and
  `Complex.differentiableOn_of_tendstoUniformlyOn_holomorphic`: preservation of holomorphicity
  under locally uniform limits via Weyl regularity (`HasWeakDelBarOn`).
* `Complex.exists_global_holder_const_of_definingFunctions`: Hardy–Littlewood globalization from
  local `C²` defining functions via inward cones, dyadic geometric series, and a finite boundary
  cover.
-/

@[expose] public section

open Bornology Filter Finset MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace Complex

/-! ### Part 1: Exhaustion Distances, Cantor Diagonalization, and Holomorphic Limits -/

section ExhaustionNormalLimit

private lemma ball_infDist_frontier_subset {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_open : IsOpen Ω)
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z ∈ Ω) :
    ball z (infDist z (frontier Ω)) ⊆ Ω := by
  intro w hw
  by_contra hw_not
  have hdisj : Disjoint (ball z (infDist z (frontier Ω))) (frontier Ω) :=
    Metric.disjoint_ball_infDist
  have hseg_ball : segment ℝ z w ⊆ ball z (infDist z (frontier Ω)) :=
    (convex_ball z _).segment_subset (mem_ball_self (by
      have hne : (ball z (infDist z (frontier Ω))).Nonempty := ⟨w, hw⟩
      exact (Metric.nonempty_ball).mp hne)) hw
  let γ : ℝ → EuclideanSpace ℂ (Fin (n + 1)) := fun t ↦ (1 - t) • z + t • w
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z (infDist z (frontier Ω)) := fun t ht ↦
    hseg_ball (segment_eq_image ℝ z w ▸ ⟨t, ht, rfl⟩)
  have hconn : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
  let U₁ : Set ℝ := γ ⁻¹' Ω
  let U₂ : Set ℝ := γ ⁻¹' (closure Ω)ᶜ
  have hU₁_open : IsOpen U₁ := hΩ_open.preimage hγ_cont
  have hU₂_open : IsOpen U₂ := isClosed_closure.isOpen_compl.preimage hγ_cont
  have hcov : Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun t ht ↦ by
    by_cases hmem : γ t ∈ Ω
    · exact Or.inl hmem
    · refine Or.inr fun hcl ↦ ?_
      have hfr : γ t ∈ frontier Ω := ⟨hcl, hΩ_open.interior_eq.symm ▸ hmem⟩
      exact disjoint_left.mp hdisj (hγ_mem t ht) hfr
  have hne₁ : (Icc (0 : ℝ) 1 ∩ U₁).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [U₁, γ, hz]⟩
  have hne₂ : (Icc (0 : ℝ) 1 ∩ U₂).Nonempty := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    change γ 1 ∉ closure Ω
    have hγ1 : γ 1 = w := by simp [γ]
    rw [hγ1]
    intro hcl
    have hfr : w ∈ frontier Ω := ⟨hcl, hΩ_open.interior_eq.symm ▸ hw_not⟩
    exact disjoint_left.mp hdisj hw hfr
  obtain ⟨t, _, ht₁, ht₂⟩ := hconn U₁ U₂ hU₁_open hU₂_open hcov hne₁ hne₂
  exact ht₂ (subset_closure ht₁)

private lemma frontier_nonempty_of_isOpen_isBounded {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  obtain ⟨z, hz⟩ := hΩ_ne
  have hpos := infDist_frontier_pos_of_isOpen_isBounded hΩ_open hΩ_bdd hz
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  simp [hne] at hpos

private lemma le_infDist_frontier_of_ball_subset {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {z : EuclideanSpace ℂ (Fin (n + 1))} {r : ℝ}
    (hr : 0 < r) (hsub : ball z r ⊆ Ω) : r ≤ infDist z (frontier Ω) := by
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd ⟨z, hsub (mem_ball_self hr)⟩
  rw [Metric.le_infDist hfr_ne]
  intro ζ hζ
  by_contra hlt
  push Not at hlt
  exact hζ.2 (hΩ_open.interior_eq.symm ▸ hsub (by simpa [mem_ball, dist_comm] using hlt))

/-- Monotonicity of boundary distance under inclusion of bounded open sets `D₁ ⊆ D₂`. -/
theorem infDist_frontier_le_of_subset {n : ℕ}
    {D₁ D₂ : Set (EuclideanSpace ℂ (Fin (n + 1)))}
    (hD₁_open : IsOpen D₁) (hD₁_bdd : Bornology.IsBounded D₁)
    (hD₂_open : IsOpen D₂) (hD₂_bdd : Bornology.IsBounded D₂)
    (hsub : D₁ ⊆ D₂) {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z ∈ D₁) :
    infDist z (frontier D₁) ≤ infDist z (frontier D₂) :=
  le_infDist_frontier_of_ball_subset hD₂_open hD₂_bdd
    (infDist_frontier_pos_of_isOpen_isBounded hD₁_open hD₁_bdd hz)
    ((ball_infDist_frontier_subset hD₁_open hz).trans hsub)

/-- Every compact subset `K ⊆ Ω` is contained in some stage `D k₀` of an increasing open
exhaustion `D k ↑ Ω`. -/
theorem exists_exhaustion_index_of_isCompact {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))}
    {D : ℕ → Set (EuclideanSpace ℂ (Fin (n + 1)))} (hD_open : ∀ k, IsOpen (D k))
    (hD_mono : Monotone D) (hD_iU : (⋃ k, D k) = Ω)
    {K : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hK_cpt : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ k₀ : ℕ, K ⊆ D k₀ := by
  obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover D hD_open (hD_iU.symm ▸ hK_sub)
  refine ⟨t.sup id, ht.trans <| iUnion₂_subset fun k hk ↦ hD_mono (Finset.le_sup (f := id) hk)⟩

private lemma exists_diagonal_subseq_of_bdd {f : ℕ → ℕ → ℂ} {B : ℝ}
    (hf : ∀ k n, ‖f k n‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∃ L : ℂ, Tendsto (fun j ↦ f (φ j) n) atTop (𝓝 L) := by
  have hstep : ∀ (n : ℕ) (s : ℕ → ℕ),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : ℂ, Tendsto (fun k ↦ f (s (ψ k)) n) atTop (𝓝 L) := by
    intro n s
    have hmem : ∀ k, f (s k) n ∈ closedBall (0 : ℂ) B := fun k ↦ by
      rw [mem_closedBall_zero_iff]; exact hf (s k) n
    obtain ⟨L, _, ψ, hψ_mono, hψ_lim⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hmem
    exact ⟨ψ, hψ_mono, L, hψ_lim⟩
  choose ψ hψ_mono hψ_lim using hstep
  let seq : ℕ → ℕ → ℕ := Nat.rec id fun n s ↦ s ∘ ψ n s
  have hseq_mono : ∀ n, StrictMono (seq n) := fun n ↦ by
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact ih.comp (hψ_mono n (seq n))
  have hseq_sub : ∀ n m, n ≤ m → ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq m = seq n ∘ τ := by
    intro n m hnm
    induction hnm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := ih
      exact ⟨τ ∘ ψ m (seq m), hτ_mono.comp (hψ_mono m (seq m)), by
        change seq m ∘ ψ m (seq m) = seq n ∘ (τ ∘ ψ m (seq m)); rw [hτ_eq]; rfl⟩
  let φ : ℕ → ℕ := fun j ↦ seq j j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    change seq j j < seq j (ψ j (seq j) (j + 1))
    exact hseq_mono j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      ((hψ_mono j (seq j)).id_le (j + 1)))
  refine ⟨φ, hφ_mono, fun n ↦ ?_⟩
  obtain ⟨L, hL⟩ := hψ_lim n (seq n)
  refine ⟨L, ?_⟩
  have hidx : ∀ j, n + 1 ≤ j → ∃ m, j ≤ m ∧ φ j = seq (n + 1) m := fun j hj ↦ by
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := hseq_sub (n + 1) j hj
    exact ⟨τ j, hτ_mono.id_le j, congrFun hτ_eq j⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨max N (n + 1), fun j hj ↦ ?_⟩
  obtain ⟨m, hjm, hφj⟩ := hidx j ((le_max_right N (n + 1)).trans hj)
  rw [hφj]
  exact hN m (((le_max_left N (n + 1)).trans hj).trans hjm)

private lemma tendstoUniformlyOn_of_pointwise_lipschitz {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : IsCompact K) {u : ℕ → E → ℂ} {u₀ : E → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hpt : ∀ z ∈ K, Tendsto (fun j ↦ u j z) atTop (𝓝 (u₀ z)))
    (hlip : ∀ᶠ j in atTop, ∀ x ∈ K, ∀ y ∈ K, ‖u j x - u j y‖ ≤ L * dist x y) :
    TendstoUniformlyOn u u₀ atTop K := by
  have hlip0 : ∀ x ∈ K, ∀ y ∈ K, ‖u₀ x - u₀ y‖ ≤ L * dist x y := fun x hx y hy ↦
    le_of_tendsto ((hpt x hx).sub (hpt y hy)).norm
      (hlip.mono fun j hj ↦ hj x hx y hy)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := ε / (3 * (L + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨t, htK, htcov⟩ := hK.elim_nhds_subcover (fun x ↦ ball x δ)
    (fun x _ ↦ Metric.ball_mem_nhds x hδ_pos)
  have hfin : ∀ᶠ j in atTop, ∀ p ∈ t, ‖u₀ p - u j p‖ < ε / 3 := by
    refine Filter.eventually_all_finset t |>.mpr fun p hp ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt p (htK p hp)) (ε / 3) (by positivity)
    filter_upwards [eventually_ge_atTop N] with j hj
    have hlt := hN j hj
    rwa [dist_comm, dist_eq_norm] at hlt
  filter_upwards [hlip, hfin] with j hj_lip hj_fin x hx
  have hx_cov := htcov hx
  simp only [mem_iUnion, exists_prop] at hx_cov
  obtain ⟨p, hpt_mem, hxp⟩ := hx_cov
  have hxp_lt : dist x p < δ := by simpa [mem_ball] using hxp
  have hLδ : L * dist x p < ε / 3 := by
    have h1 : L * dist x p ≤ L * δ := mul_le_mul_of_nonneg_left hxp_lt.le hL
    have h2 : L * δ < (L + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one L) hδ_pos
    have h3 : (L + 1) * δ = ε / 3 := by dsimp [δ]; field_simp [show L + 1 ≠ 0 by linarith]
    linarith
  rw [dist_eq_norm]
  calc ‖u₀ x - u j x‖ = ‖(u₀ x - u₀ p) + (u₀ p - u j p) + (u j p - u j x)‖ := by ring_nf
    _ ≤ ‖u₀ x - u₀ p‖ + ‖u₀ p - u j p‖ + ‖u j p - u j x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ L * dist x p + ‖u₀ p - u j p‖ + L * dist p x :=
        add_le_add (add_le_add (hlip0 x hx p (htK p hpt_mem)) le_rfl)
          (hj_lip p (htK p hpt_mem) x hx)
    _ = L * dist x p + ‖u₀ p - u j p‖ + L * dist x p := by rw [dist_comm p x]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hj_fin p hpt_mem]
    _ = ε := by ring

private lemma cauchySeq_of_dense_tendsto_locallyLipschitz {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_open : IsOpen Ω)
    {S : Set Ω} (hS_dense : Dense S) {q : ℕ → Ω} (hq_surj : S = range q)
    {w : ℕ → EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hq_lim : ∀ m : ℕ, ∃ L : ℂ, Tendsto (fun j ↦ w (φ j) (q m).1) atTop (𝓝 L))
    (hw_lip : ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      ∃ k₀ L, 0 ≤ L ∧ ∀ k ≥ k₀, ∀ y₁ ∈ closedBall x r, ∀ y₂ ∈ closedBall x r,
        ‖w k y₁ - w k y₂‖ ≤ L * dist y₁ y₂)
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z ∈ Ω) :
    CauchySeq (fun j ↦ w (φ j) z) := by
  obtain ⟨r₀, hr₀, hsub₀⟩ := Metric.isOpen_iff.mp hΩ_open z hz
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcl_sub : closedBall z r ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hr₀)).trans hsub₀
  obtain ⟨k₀, L, hL_nn, hL_lip⟩ := hw_lip z r hr hcl_sub
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ := min r (ε / (3 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min hr (by positivity)
  have hz_mem_cl : (⟨z, hz⟩ : Ω) ∈ closure S := hS_dense ⟨z, hz⟩
  have hball_open : IsOpen ((Subtype.val : Ω → _) ⁻¹' ball z δ) :=
    isOpen_ball.preimage continuous_subtype_val
  have hne : (((Subtype.val : Ω → _) ⁻¹' ball z δ) ∩ S).Nonempty :=
    mem_closure_iff.mp hz_mem_cl _ hball_open (Set.mem_preimage.mpr (mem_ball_self hδ_pos))
  obtain ⟨p, hp_mem⟩ := hne
  have hp_ball : p.1 ∈ ball z δ := hp_mem.1
  have hp_S : p ∈ range q := hq_surj ▸ hp_mem.2
  obtain ⟨m, hm⟩ := hp_S
  rw [← hm] at hp_ball
  obtain ⟨Lm, hLm⟩ := hq_lim m
  have hcm := hLm.cauchySeq
  rw [Metric.cauchySeq_iff] at hcm
  obtain ⟨N, hN⟩ := hcm (ε / 3) (by positivity)
  refine ⟨max N k₀, fun i hi j hj ↦ ?_⟩
  have hqi_mem : (q m).1 ∈ closedBall z r :=
    closedBall_subset_closedBall (min_le_left _ _) (ball_subset_closedBall hp_ball)
  have hdist_lt : dist (q m).1 z < ε / (3 * (L + 1)) :=
    (mem_ball.mp hp_ball).trans_le (min_le_right _ _)
  have hLdist : L * dist (q m).1 z < ε / 3 := by
    have h1 : L * dist (q m).1 z ≤ L * (ε / (3 * (L + 1))) :=
      mul_le_mul_of_nonneg_left hdist_lt.le hL_nn
    have h2 : L * (ε / (3 * (L + 1))) < (L + 1) * (ε / (3 * (L + 1))) :=
      mul_lt_mul_of_pos_right (lt_add_one L) (by positivity)
    have h3 : (L + 1) * (ε / (3 * (L + 1))) = ε / 3 := by
      field_simp [show L + 1 ≠ 0 by linarith]
    linarith
  have hi' : k₀ ≤ φ i := ((le_max_right N k₀).trans hi).trans (hφ_mono.id_le i)
  have hj' : k₀ ≤ φ j := ((le_max_right N k₀).trans hj).trans (hφ_mono.id_le j)
  rw [dist_eq_norm]
  calc ‖w (φ i) z - w (φ j) z‖ =
      ‖(w (φ i) z - w (φ i) (q m).1) + (w (φ i) (q m).1 - w (φ j) (q m).1) +
        (w (φ j) (q m).1 - w (φ j) z)‖ := by abel_nf
    _ ≤ ‖w (φ i) z - w (φ i) (q m).1‖ + ‖w (φ i) (q m).1 - w (φ j) (q m).1‖ +
        ‖w (φ j) (q m).1 - w (φ j) z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ L * dist z (q m).1 + ‖w (φ i) (q m).1 - w (φ j) (q m).1‖ + L * dist (q m).1 z :=
        add_le_add (add_le_add (hL_lip (φ i) hi' z (mem_closedBall_self hr.le) (q m).1 hqi_mem)
          le_rfl) (hL_lip (φ j) hj' (q m).1 hqi_mem z (mem_closedBall_self hr.le))
    _ = L * dist (q m).1 z + dist (w (φ i) (q m).1) (w (φ j) (q m).1) +
        L * dist (q m).1 z := by
        rw [dist_comm z (q m).1, ← dist_eq_norm (w (φ i) (q m).1)]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        linarith [hN i ((le_max_left N k₀).trans hi) j ((le_max_left N k₀).trans hj)]
    _ = ε := by ring

/-- Arzelà–Ascoli extraction along an exhaustion `D k ↑ Ω`: a sequence `w k` uniformly bounded by
`B` on `D k` and uniformly locally Lipschitz on every closed ball `closedBall x r ⊆ Ω` admits a
subsequence `w (φ j)` converging locally uniformly to a bounded continuous function `w_inf`. -/
theorem exists_subseq_tendsto_of_bdd_locallyLipschitz {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {D : ℕ → Set (EuclideanSpace ℂ (Fin (n + 1)))}
    (hD_mono : Monotone D) (hD_iU : (⋃ k, D k) = Ω)
    {w : ℕ → EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hw_bdd : ∀ k, ∀ z ∈ D k, ‖w k z‖ ≤ B)
    (hw_lip : ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      ∃ k₀ L, 0 ≤ L ∧ ∀ k ≥ k₀, ∀ y₁ ∈ closedBall x r, ∀ y₂ ∈ closedBall x r,
        ‖w k y₁ - w k y₂‖ ≤ L * dist y₁ y₂) :
    ∃ (φ : ℕ → ℕ) (w_inf : EuclideanSpace ℂ (Fin (n + 1)) → ℂ),
      StrictMono φ ∧
      (∀ z ∈ Ω, Tendsto (fun j ↦ w (φ j) z) atTop (𝓝 (w_inf z))) ∧
      (∀ z ∈ Ω, ‖w_inf z‖ ≤ B) ∧
      ContinuousOn w_inf Ω ∧
      (∀ x r, 0 < r → closedBall x r ⊆ Ω →
        TendstoUniformlyOn (fun j ↦ w (φ j)) w_inf atTop (closedBall x r)) := by
  classical
  let w' : ℕ → EuclideanSpace ℂ (Fin (n + 1)) → ℂ := fun k z ↦ if z ∈ D k then w k z else 0
  have hw'_bdd : ∀ k z, ‖w' k z‖ ≤ B := fun k z ↦ by
    dsimp [w']; split_ifs with hz
    · exact hw_bdd k z hz
    · simpa using hB
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense Ω
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcl : closure (∅ : Set Ω) = univ := hne ▸ hS_dense.closure_eq
    obtain ⟨z₀, hz₀⟩ := hΩ_ne
    have hmem : (⟨z₀, hz₀⟩ : Ω) ∈ closure (∅ : Set Ω) := hcl.symm ▸ trivial
    rw [closure_empty] at hmem
    exact hmem
  obtain ⟨q, hq_surj⟩ := hS_cnt.exists_eq_range hS_ne
  obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
    exists_diagonal_subseq_of_bdd (fun k m ↦ hw'_bdd k (q m).1)
  have hw_eq_w' : ∀ z ∈ Ω, ∀ᶠ j in atTop, w' (φ j) z = w (φ j) z := fun z hz ↦ by
    rw [← hD_iU, mem_iUnion] at hz
    obtain ⟨k₀, hk₀⟩ := hz
    filter_upwards [eventually_ge_atTop k₀] with j hj
    have hmem : z ∈ D (φ j) := hD_mono (hj.trans (hφ_mono.id_le j)) hk₀
    simp [w', hmem]
  have hq_lim : ∀ m : ℕ, ∃ L : ℂ, Tendsto (fun j ↦ w (φ j) (q m).1) atTop (𝓝 L) := fun m ↦ by
    obtain ⟨L, hL⟩ := hφ_lim m
    exact ⟨L, hL.congr' (hw_eq_w' (q m).1 (q m).2)⟩
  have hcauchy : ∀ z ∈ Ω, CauchySeq (fun j ↦ w (φ j) z) := fun z hz ↦
    cauchySeq_of_dense_tendsto_locallyLipschitz hΩ_open hS_dense hq_surj hφ_mono hq_lim hw_lip hz
  obtain ⟨w_inf, hlim⟩ : ∃ w_inf : EuclideanSpace ℂ (Fin (n + 1)) → ℂ,
      ∀ z ∈ Ω, Tendsto (fun j ↦ w (φ j) z) atTop (𝓝 (w_inf z)) := by
    refine ⟨fun z ↦ if hz : z ∈ Ω then
      Classical.choose (cauchySeq_tendsto_of_complete (hcauchy z hz)) else 0, fun z hz ↦ ?_⟩
    simpa [hz] using Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy z hz))
  have hbdd_inf : ∀ z ∈ Ω, ‖w_inf z‖ ≤ B := fun z hz ↦ by
    have hnorm := (hlim z hz).norm
    refine le_of_tendsto hnorm ?_
    rw [← hD_iU, mem_iUnion] at hz
    obtain ⟨k₀, hk₀⟩ := hz
    filter_upwards [eventually_ge_atTop k₀] with j hj
    exact hw_bdd (φ j) z (hD_mono (hj.trans (hφ_mono.id_le j)) hk₀)
  have hunif : ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      TendstoUniformlyOn (fun j ↦ w (φ j)) w_inf atTop (closedBall x r) := fun x r hr hsub ↦ by
    obtain ⟨k₀, L, hL_nn, hL_lip⟩ := hw_lip x r hr hsub
    refine tendstoUniformlyOn_of_pointwise_lipschitz (isCompact_closedBall x r) hL_nn
      (fun z hz ↦ hlim z (hsub hz)) ?_
    filter_upwards [eventually_ge_atTop k₀] with j hj y₁ hy₁ y₂ hy₂
    exact hL_lip (φ j) (hj.trans (hφ_mono.id_le j)) y₁ hy₁ y₂ hy₂
  have hcont : ContinuousOn w_inf Ω := fun z hz ↦ by
    obtain ⟨r₀, hr₀, hsub₀⟩ := Metric.isOpen_iff.mp hΩ_open z hz
    have hcl_sub : closedBall z (r₀ / 2) ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hr₀)).trans hsub₀
    obtain ⟨k₀, L, hL_nn, hL_lip⟩ := hw_lip z (r₀ / 2) (half_pos hr₀) hcl_sub
    have hlip_inf : ∀ y ∈ closedBall z (r₀ / 2), ‖w_inf y - w_inf z‖ ≤ L * dist y z :=
      fun y hy ↦ le_of_tendsto ((hlim y (hcl_sub hy)).sub (hlim z hz)).norm <|
        (eventually_ge_atTop k₀).mono fun j hj ↦
          hL_lip (φ j) (hj.trans (hφ_mono.id_le j)) y hy z (mem_closedBall_self (half_pos hr₀).le)
    refine Metric.continuousAt_iff.mpr (fun ε hε ↦ ?_) |>.continuousWithinAt
    refine ⟨min (r₀ / 2) (ε / (L + 1)), lt_min (half_pos hr₀) (by positivity), fun y hy ↦ ?_⟩
    have hy_cl : y ∈ closedBall z (r₀ / 2) :=
      mem_closedBall.mpr (hy.le.trans (min_le_left _ _))
    have hy_lt : dist y z < ε / (L + 1) := hy.trans_le (min_le_right _ _)
    rw [dist_eq_norm]
    calc ‖w_inf y - w_inf z‖ ≤ L * dist y z := hlip_inf y hy_cl
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy_lt.le hL_nn
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (lt_add_one L) (by positivity)
      _ = ε := by field_simp [show L + 1 ≠ 0 by linarith]
  exact ⟨φ, w_inf, hφ_mono, hlim, hbdd_inf, hcont, hunif⟩

/-- Passage of exhaustion Hardy–Littlewood gradient bounds to chord increments of the limiting
function `w_inf` on any segment `segment ℝ a b ⊆ Ω` at distance at least `d₀` from `frontier Ω`. -/
theorem norm_sub_le_on_segment_of_exhaustion_fderiv {n : ℕ} {α C_grad : ℝ}
    (hα_lt1 : α < 1) (hC_nn : 0 ≤ C_grad)
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_open : IsOpen Ω)
    {D : ℕ → Set (EuclideanSpace ℂ (Fin (n + 1)))}
    (hD_open : ∀ k, IsOpen (D k)) (hD_bdd : ∀ k, Bornology.IsBounded (D k))
    (hD_mono : Monotone D) (hD_iU : (⋃ k, D k) = Ω)
    {w : ℕ → EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (hw_diff : ∀ k, DifferentiableOn ℝ (w k) (D k))
    (hw_grad : ∀ k, ∀ z ∈ D k,
      ‖fderiv ℝ (w k) z‖ ≤ C_grad * infDist z (frontier (D k)) ^ (-(1 - α)))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {w_inf : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (hlim : ∀ z ∈ Ω, Tendsto (fun j ↦ w (φ j) z) atTop (𝓝 (w_inf z)))
    {a b : EuclideanSpace ℂ (Fin (n + 1))} (ha : a ∈ Ω) (hb : b ∈ Ω) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hseg_sub : segment ℝ a b ⊆ Ω)
    (hseg_dist : ∀ z ∈ segment ℝ a b, d₀ ≤ infDist z (frontier Ω)) :
    ‖w_inf b - w_inf a‖ ≤ C_grad * d₀ ^ (-(1 - α)) * ‖b - a‖ := by
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have htheta : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ‖w_inf b - w_inf a‖ ≤ C_grad * (θ * d₀) ^ (-(1 - α)) * ‖b - a‖ := by
    intro θ hθ_pos hθ_lt1
    have hseg_cpt : IsCompact (segment ℝ a b) := by
      rw [segment_eq_image ℝ a b]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    let S : Set (EuclideanSpace ℂ (Fin (n + 1))) :=
      (fun p : EuclideanSpace ℂ (Fin (n + 1)) × EuclideanSpace ℂ (Fin (n + 1)) ↦ p.1 + p.2) ''
        (segment ℝ a b ×ˢ closedBall 0 (θ * d₀))
    have hS_cpt : IsCompact S :=
      (hseg_cpt.prod (isCompact_closedBall 0 (θ * d₀))).image continuous_add
    have hS_sub : S ⊆ Ω := by
      rintro _ ⟨⟨z, v⟩, ⟨hz_seg, hv_cl⟩, rfl⟩
      have hv_lt : dist (z + v) z < infDist z (frontier Ω) := by
        rw [dist_eq_norm, add_sub_cancel_left]
        have hv_le : ‖v‖ ≤ θ * d₀ := mem_closedBall_zero_iff.mp hv_cl
        calc ‖v‖ ≤ θ * d₀ := hv_le
          _ < 1 * d₀ := mul_lt_mul_of_pos_right hθ_lt1 hd₀
          _ = d₀ := one_mul d₀
          _ ≤ infDist z (frontier Ω) := hseg_dist z hz_seg
      exact ball_infDist_frontier_subset hΩ_open (hseg_sub hz_seg) hv_lt
    obtain ⟨k₀, hk₀⟩ := exists_exhaustion_index_of_isCompact hD_open hD_mono hD_iU hS_cpt hS_sub
    have hbound_j : ∀ j ≥ k₀,
        ‖w (φ j) b - w (φ j) a‖ ≤ C_grad * (θ * d₀) ^ (-(1 - α)) * ‖b - a‖ := by
      intro j hj
      set k : ℕ := φ j
      have hk₀_le : k₀ ≤ k := hj.trans (hφ_mono.id_le j)
      have hS_Dk : S ⊆ D k := hk₀.trans (hD_mono hk₀_le)
      have hseg_Dk : segment ℝ a b ⊆ D k := fun z hz ↦
        hS_Dk ⟨⟨z, 0⟩, ⟨hz, mem_closedBall_self (by positivity)⟩, add_zero z⟩
      refine Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hw_diff k) z (hseg_Dk hz)).differentiableAt
          ((hD_open k).mem_nhds (hseg_Dk hz)))
        (fun z hz ↦ ?_) (convex_segment a b) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      have hball_Dk : ball z (θ * d₀) ⊆ D k := fun y hy ↦ by
        have hv : y - z ∈ closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) (θ * d₀) := by
          rw [mem_closedBall_zero_iff, ← dist_eq_norm]
          exact (mem_ball.mp hy).le
        exact hS_Dk ⟨⟨z, y - z⟩, ⟨hz, hv⟩, add_sub_cancel z y⟩
      have hdist_ge : θ * d₀ ≤ infDist z (frontier (D k)) :=
        le_infDist_frontier_of_ball_subset (hD_open k) (hD_bdd k) (by positivity) hball_Dk
      have hrpow_le : infDist z (frontier (D k)) ^ (-(1 - α)) ≤ (θ * d₀) ^ (-(1 - α)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hdist_ge (by linarith)
      exact (hw_grad k z (hseg_Dk hz)).trans (mul_le_mul_of_nonneg_left hrpow_le hC_nn)
    exact le_of_tendsto ((hlim b hb).sub (hlim a ha)).norm
      ((eventually_ge_atTop k₀).mono hbound_j)
  have hcont : Tendsto (fun θ : ℝ ↦ C_grad * (θ * d₀) ^ (-(1 - α)) * ‖b - a‖)
      (𝓝[<] (1 : ℝ)) (𝓝 (C_grad * ((1 : ℝ) * d₀) ^ (-(1 - α)) * ‖b - a‖)) := by
    refine (((continuousAt_id.mul continuousAt_const).rpow continuousAt_const
      (Or.inl (by positivity : (1 : ℝ) * d₀ ≠ 0))).const_mul C_grad |>.mul
        continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  rw [one_mul] at hcont
  refine ge_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ
  exact htheta θ hθ.1 hθ.2

/-- A real-differentiable function whose `(0, 1)`-form `dbar0 h` vanishes at `z` is
complex-differentiable at `z`. -/
theorem differentiableAt_complex_of_dbar0_eq_zero {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hdiff : DifferentiableAt ℝ h z)
    (hdbar : ∀ I : Fin 1 ↪o Fin n, dbar0 h I z = 0) :
    DifferentiableAt ℂ h z := by
  rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hdiff]
  ext v
  have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    simp [Pi.single_apply]
  rw [hv, map_sum]
  change (∑ j : Fin n,
    TauCeti.conjWirtingerDeriv h z (v.ofLp j • EuclideanSpace.single j (1 : ℂ))) = 0
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smulₛₗ]
  have hj : TauCeti.conjWirtingerDeriv h z (EuclideanSpace.single j (1 : ℂ)) = 0 := by
    simpa [dbar0_apply, singleOrderEmb_apply, dbarCoord_def] using hdbar (singleOrderEmb j)
  rw [hj, smul_zero]

/-- A uniform limit of holomorphic functions on an open set `U ⊆ EuclideanSpace ℂ (Fin n)` is
holomorphic on `U`, proved via Weyl regularity (`HasWeakDelBarOn`). -/
theorem differentiableOn_of_tendstoUniformlyOn_holomorphic {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU_open : IsOpen U)
    {h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {h_inf : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh_holo : ∀ j, DifferentiableOn ℂ (h j) U)
    (hunif : TendstoUniformlyOn h h_inf atTop U)
    (hcont : ContinuousOn h_inf U) :
    DifferentiableOn ℂ h_inf U := by
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) := EuclideanSpace.equiv (Fin n) ℂ
  let U' : Set (Fin n → ℂ) := e '' U
  have hU'_open : IsOpen U' := e.toHomeomorph.isOpenMap U hU_open
  let g : ℕ → (Fin n → ℂ) → ℂ := fun j w ↦ h j (e.symm w)
  let g_inf : (Fin n → ℂ) → ℂ := fun w ↦ h_inf (e.symm w)
  have hg_holo : ∀ j, DifferentiableOn ℂ (g j) U' := fun j ↦
    (hh_holo j).comp e.symm.differentiable.differentiableOn fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := hw; simpa using hz
  have hg_cont : ContinuousOn g_inf U' :=
    hcont.comp e.symm.continuous.continuousOn fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := hw; simpa using hz
  have hg_unif : TendstoUniformlyOn g g_inf atTop U' := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with j hj w hw
    obtain ⟨z, hz, rfl⟩ := hw
    simpa [g, g_inf] using hj z hz
  have hweak : HasWeakDelBarOn (volume : Measure (Fin n → ℂ)) U' g_inf 0 := by
    refine ⟨hg_cont.locallyIntegrableOn hU'_open.measurableSet, fun _ ↦ locallyIntegrableOn_zero,
      fun ψ hψ hψc hψU' i ↦ ?_⟩
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
    let dψ : (Fin n → ℂ) → ℂ := fun w ↦ TauCeti.conjWirtingerDeriv ψ w (Pi.single i 1)
    have hdψ_cont : Continuous dψ := by
      have hdf := (hψ.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero
      simp only [dψ, TauCeti.conjWirtingerDeriv_apply]
      exact ((hdf.clm_apply continuous_const).add
        ((hdf.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
    have hdψ_supp : ∀ w, w ∉ tsupport ψ → dψ w = 0 := fun w hw ↦ by
      change TauCeti.conjWirtingerDeriv ψ w (Pi.single i 1) = 0
      rw [(notMem_tsupport_iff_eventuallyEq.mp hw).conjWirtingerDeriv_eq, Pi.zero_def,
        (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]
      rfl
    have hlim_int : Tendsto (fun j ↦ ∫ w, g j w * dψ w ∂(volume : Measure (Fin n → ℂ)))
        atTop (𝓝 (∫ w, g_inf w * dψ w ∂(volume : Measure (Fin n → ℂ)))) := by
      have hK_cpt : IsCompact (tsupport ψ) := hψc.isCompact
      obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, ∀ w ∈ tsupport ψ, ‖g_inf w‖ ≤ M₁ := by
        rcases (tsupport ψ).eq_empty_or_nonempty with h0 | hne
        · exact ⟨0, fun w hw ↦ by rw [h0] at hw; exact False.elim hw⟩
        · obtain ⟨w₀, _, hw₀⟩ := hK_cpt.exists_isMaxOn hne (hg_cont.mono hψU').norm
          exact ⟨‖g_inf w₀‖, fun w hw ↦ hw₀ hw⟩
      obtain ⟨N, hN⟩ :=
        Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hg_unif) 1 zero_lt_one)
      have hM_unif : ∀ j ≥ N, ∀ w ∈ tsupport ψ, ‖g j w‖ ≤ max M₁ 0 + 1 := fun j hj w hw ↦ by
        have h1 : ‖g_inf w - g j w‖ < 1 := by
          simpa [dist_eq_norm] using hN j hj w (hψU' hw)
        have h2 : ‖g j w‖ ≤ ‖g_inf w‖ + ‖g_inf w - g j w‖ := by
          calc ‖g j w‖ = ‖g_inf w - (g_inf w - g j w)‖ := by ring_nf
            _ ≤ ‖g_inf w‖ + ‖g_inf w - g j w‖ := norm_sub_le _ _
        linarith [hM₁ w hw, le_max_left M₁ 0]
      let bound : (Fin n → ℂ) → ℝ := (tsupport ψ).indicator fun w ↦ (max M₁ 0 + 1) * ‖dψ w‖
      have hbound_int : Integrable bound (volume : Measure (Fin n → ℂ)) :=
        (integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr
          ((hdψ_cont.continuousOn.norm.integrableOn_compact hK_cpt).const_mul (max M₁ 0 + 1))
      have hlim_shift : Tendsto (fun k ↦ ∫ w, g (k + N) w * dψ w ∂(volume : Measure (Fin n → ℂ)))
          atTop (𝓝 (∫ w, g_inf w * dψ w ∂(volume : Measure (Fin n → ℂ)))) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence bound
          (fun k ↦ ?_) hbound_int (fun k ↦ ae_of_all _ fun w ↦ ?_) (ae_of_all _ fun w ↦ ?_)
        · have heq : (fun w ↦ g (k + N) w * dψ w) =
              (tsupport ψ).indicator (fun w ↦ g (k + N) w * dψ w) := by
            funext w; by_cases hw : w ∈ tsupport ψ
            · simp [indicator_of_mem hw]
            · simp [indicator_of_notMem hw, hdψ_supp w hw]
          rw [heq]
          have hprod_cont : ContinuousOn (fun w ↦ g (k + N) w * dψ w) (tsupport ψ) :=
            ((hg_holo (k + N)).continuousOn.mono hψU').mul hdψ_cont.continuousOn
          exact (aestronglyMeasurable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr <|
            hprod_cont.aestronglyMeasurable (isClosed_tsupport ψ).measurableSet
        · by_cases hw : w ∈ tsupport ψ
          · dsimp only [bound]
            rw [norm_mul, indicator_of_mem hw]
            exact mul_le_mul_of_nonneg_right (hM_unif (k + N) (Nat.le_add_left N k) w hw)
              (norm_nonneg _)
          · simp [hdψ_supp w hw, bound, indicator_of_notMem hw]
        · by_cases hw : w ∈ tsupport ψ
          · have hpt : Tendsto (fun k ↦ g (k + N) w) atTop (𝓝 (g_inf w)) :=
              (hg_unif.tendsto_at (hψU' hw)).comp (tendsto_add_atTop_nat N)
            exact hpt.mul tendsto_const_nhds
          · simp [hdψ_supp w hw]
      exact (tendsto_add_atTop_iff_nat N).mp hlim_shift
    have hzero : ∀ j, ∫ w, g j w * dψ w ∂(volume : Measure (Fin n → ℂ)) = 0 := fun j ↦ by
      have hwj := (hg_holo j).hasWeakDelBarOn_zero (μ := (volume : Measure (Fin n → ℂ))) hU'_open
      simpa [dψ] using hwj.integral_mul_conjWirtingerDeriv_eq_neg hψ hψc hψU' i
    simp_rw [hzero] at hlim_int
    exact tendsto_nhds_unique hlim_int tendsto_const_nhds
  have hg_inf_holo : DifferentiableOn ℂ g_inf U' :=
    hweak.differentiableOn_of_continuousOn hU'_open hg_cont
  have heq : EqOn h_inf (g_inf ∘ e) U := fun z _ ↦ by simp [g_inf]
  exact (hg_inf_holo.comp e.differentiable.differentiableOn fun z hz ↦ ⟨z, hz, rfl⟩).congr heq

end ExhaustionNormalLimit

/-! ### Part 2: Hardy–Littlewood Boundary-Distance-to-Hölder Regularity on $C^2$-Defined Domains -/

section HardyLittlewoodDefining

private lemma exists_inward_cone_of_isDefiningFunctionAt {n : ℕ}
    {Ω U : Set (EuclideanSpace ℂ (Fin (n + 1)))} {p : EuclideanSpace ℂ (Fin (n + 1))}
    {r : EuclideanSpace ℂ (Fin (n + 1)) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdef : IsDefiningFunctionAt Ω p U r) :
    ∃ (ρ : ℝ) (v : EuclideanSpace ℂ (Fin (n + 1))) (κ A : ℝ),
      0 < ρ ∧ ‖v‖ = 1 ∧ 0 < κ ∧ κ < 1 ∧ 2 < A ∧
      (∀ z ∈ Ω ∩ ball p ρ, ∀ t ∈ Ioc (0 : ℝ) ρ,
        z + t • v ∈ Ω ∧ κ * t ≤ infDist (z + t • v) (frontier Ω)) ∧
      (∀ x ∈ Ω ∩ ball p ρ, ∀ y ∈ Ω ∩ ball p ρ, 0 < ‖x - y‖ → ‖x - y‖ ≤ ρ / A →
        segment ℝ (x + (A * ‖x - y‖) • v) (y + (A * ‖x - y‖) • v) ⊆ Ω ∧
        ∀ ξ ∈ segment ℝ (x + (A * ‖x - y‖) • v) (y + (A * ‖x - y‖) • v),
          ‖x - y‖ ≤ infDist ξ (frontier Ω)) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, fderiv ℝ r p v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hdef.fderiv_ne_zero (ContinuousLinearMap.ext hall)
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv₀ (by simp [h])
  have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let u₀ : EuclideanSpace ℂ (Fin (n + 1)) := (‖v₀‖⁻¹ : ℝ) • v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_norm.le), inv_mul_cancel₀ hv₀_norm.ne']
  have hu₀_ne : fderiv ℝ r p u₀ ≠ 0 := by
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hv₀_norm.ne') hv₀
  let v : EuclideanSpace ℂ (Fin (n + 1)) := if fderiv ℝ r p u₀ < 0 then u₀ else -u₀
  have hv_norm : ‖v‖ = 1 := by dsimp [v]; split_ifs <;> simp [hu₀_norm]
  have hv_neg : fderiv ℝ r p v < 0 := by
    dsimp [v]; split_ifs with hlt
    · exact hlt
    · rw [map_neg]; exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hlt) hu₀_ne.symm)
  let c : ℝ := -(fderiv ℝ r p v) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let M : ℝ := ‖fderiv ℝ r p‖ + 1
  have hM_pos : 0 < M := by positivity
  have h2c_lt_M : 2 * c < M := by
    have h1 : |fderiv ℝ r p v| ≤ ‖fderiv ℝ r p‖ * ‖v‖ := (fderiv ℝ r p).le_opNorm v
    rw [hv_norm, mul_one, abs_of_neg hv_neg] at h1
    dsimp [c, M]; linarith
  let κ : ℝ := c / M
  have hκ_pos : 0 < κ := div_pos hc_pos hM_pos
  have hκ_lt1 : κ < 1 := (div_lt_one hM_pos).mpr (by linarith)
  let A : ℝ := 2 * M / c
  have hA_gt2 : 2 < A := by
    rw [lt_div_iff₀ hc_pos]; linarith
  have hfd_cont : ContinuousAt (fderiv ℝ r) p :=
    ((hdef.contDiffOn.fderiv_of_isOpen hdef.isOpen (m := 1) (by norm_num)).continuousOn.continuousAt
      (hdef.isOpen.mem_nhds hdef.mem_nhd))
  have hU_ev : ∀ᶠ z in 𝓝 p, z ∈ U := hdef.isOpen.mem_nhds hdef.mem_nhd
  have hlt1 : ∀ᶠ z in 𝓝 p, fderiv ℝ r z v < -c := by
    have hcont_v : ContinuousAt (fun z ↦ fderiv ℝ r z v) p :=
      hfd_cont.clm_apply continuousAt_const
    exact hcont_v.eventually (gt_mem_nhds (by dsimp [c]; linarith))
  have hlt2 : ∀ᶠ z in 𝓝 p, ‖fderiv ℝ r z‖ < M :=
    hfd_cont.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.mp
    (hU_ev.and (hlt1.and hlt2))
  let ρ : ℝ := r₀ / 4
  have hρ_pos : 0 < ρ := by positivity
  have h4ρ : ball p (4 * ρ) ⊆ U ∧
      (∀ z ∈ ball p (4 * ρ), fderiv ℝ r z v ≤ -c) ∧
      (∀ z ∈ ball p (4 * ρ), ‖fderiv ℝ r z‖ ≤ M) := by
    have heq : 4 * ρ = r₀ := by dsimp [ρ]; ring
    rw [heq]
    refine ⟨fun z hz ↦ (hball₀ z hz).1, fun z hz ↦ (hball₀ z hz).2.1.le,
      fun z hz ↦ (hball₀ z hz).2.2.le⟩
  have hr_diff : ∀ z ∈ ball p (4 * ρ), DifferentiableAt ℝ r z := fun z hz ↦
    ((hdef.contDiffOn.contDiffAt (hdef.isOpen.mem_nhds (h4ρ.1 hz))).differentiableAt (by norm_num))
  have hr_lip : ∀ a ∈ ball p (4 * ρ), ∀ b ∈ ball p (4 * ρ),
      r b - r a ≤ M * ‖b - a‖ := fun a ha b hb ↦
    (le_abs_self _).trans <| by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
        hr_diff h4ρ.2.2 (convex_ball p (4 * ρ)) ha hb
  have hr_ray : ∀ q ∈ ball p (2 * ρ), ∀ t : ℝ, 0 ≤ t → t ≤ ρ →
      r (q + t • v) - r q ≤ -c * t := by
    intro q hq t ht0 htρ
    let γ : ℝ → EuclideanSpace ℂ (Fin (n + 1)) := fun s ↦ q + s • v
    have hγ_ball : ∀ s ∈ Icc (0 : ℝ) t, γ s ∈ ball p (4 * ρ) := fun s hs ↦ by
      rw [mem_ball, dist_eq_norm]
      have hqp : ‖q - p‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hq
      calc ‖(q + s • v) - p‖ = ‖(q - p) + s • v‖ := by abel_nf
        _ ≤ ‖q - p‖ + ‖s • v‖ := norm_add_le _ _
        _ = ‖q - p‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖q - p‖ + s := by rw [abs_of_nonneg hs.1, hv_norm, mul_one]
        _ < 2 * ρ + ρ := by linarith [hs.2]
        _ < 4 * ρ := by linarith
    have hhas : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivAt (r ∘ γ) (fderiv ℝ r (γ s) v) s := fun s hs ↦ by
      have h1 : HasDerivAt γ v s := by
        have hraw : HasDerivAt γ ((1 : ℝ) • v) s := ((hasDerivAt_id s).smul_const v).const_add q
        rwa [one_smul] at hraw
      exact (hr_diff (γ s) (hγ_ball s hs)).hasFDerivAt.comp_hasDerivAt s h1
    have hcont : ContinuousOn (r ∘ γ) (Icc 0 t) := fun s hs ↦
      (hhas s hs).continuousAt.continuousWithinAt
    have hdiff_int : DifferentiableOn ℝ (r ∘ γ) (interior (Icc 0 t)) := fun s hs ↦
      (hhas s (interior_subset hs)).differentiableAt.differentiableWithinAt
    have hderiv_le : ∀ s ∈ interior (Icc 0 t), deriv (r ∘ γ) s ≤ -c := fun s hs ↦ by
      rw [(hhas s (interior_subset hs)).deriv]
      exact h4ρ.2.1 (γ s) (hγ_ball s (interior_subset hs))
    have hmvt := (convex_Icc (0 : ℝ) t).image_sub_le_mul_sub_of_deriv_le hcont hdiff_int
      hderiv_le 0 ⟨le_rfl, ht0⟩ t ⟨ht0, le_rfl⟩ ht0
    simpa [γ] using hmvt
  refine ⟨ρ, v, κ, A, hρ_pos, hv_norm, hκ_pos, hκ_lt1, hA_gt2, ?_, ?_⟩
  · intro z ⟨hzΩ, hz_ball⟩ t ⟨ht_pos, ht_le⟩
    have hz_2ρ : z ∈ ball p (2 * ρ) := ball_subset_ball (by linarith) hz_ball
    have hrz_neg : r z < 0 :=
      (hdef.mem_inter_iff (h4ρ.1 (ball_subset_ball (by linarith) hz_ball))).mp hzΩ
    have hrzt_lt : r (z + t • v) < -c * t := by linarith [hr_ray z hz_2ρ t ht_pos.le ht_le]
    have hzt_3ρ : ‖(z + t • v) - p‖ < 2 * ρ := by
      have hzp : ‖z - p‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz_ball
      calc ‖(z + t • v) - p‖ = ‖(z - p) + t • v‖ := by abel_nf
        _ ≤ ‖z - p‖ + ‖t • v‖ := norm_add_le _ _
        _ = ‖z - p‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hv_norm, mul_one]
        _ < 2 * ρ := by linarith
    have hball_sub : ball (z + t • v) (κ * t) ⊆ Ω := fun w hw ↦ by
      have hw_dist : ‖w - (z + t • v)‖ < κ * t := by simpa [mem_ball, dist_eq_norm] using hw
      have hw_4ρ : w ∈ ball p (4 * ρ) := by
        rw [mem_ball, dist_eq_norm]
        calc ‖w - p‖ = ‖(w - (z + t • v)) + ((z + t • v) - p)‖ := by abel_nf
          _ ≤ ‖w - (z + t • v)‖ + ‖(z + t • v) - p‖ := norm_add_le _ _
          _ < κ * t + 2 * ρ := add_lt_add hw_dist hzt_3ρ
          _ ≤ 1 * ρ + 2 * ρ := by nlinarith
          _ < 4 * ρ := by linarith
      have hzt_4ρ : z + t • v ∈ ball p (4 * ρ) := by
        rw [mem_ball, dist_eq_norm]; linarith
      have hrw_lt : r w < 0 := by
        have hstep := hr_lip (z + t • v) hzt_4ρ w hw_4ρ
        have hMκ : M * (κ * t) = c * t := by dsimp [κ]; field_simp [hM_pos.ne']
        nlinarith
      exact (hdef.mem_inter_iff (h4ρ.1 hw_4ρ)).mpr hrw_lt
    exact ⟨hball_sub (mem_ball_self (by positivity)),
      le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd (by positivity) hball_sub⟩
  · intro x ⟨hxΩ, hx_ball⟩ y ⟨hyΩ, hy_ball⟩ hd_pos hd_le
    set d : ℝ := ‖x - y‖
    set T : ℝ := A * d
    have hT_pos : 0 < T := by positivity
    have hT_le : T ≤ ρ := by
      have hA_pos : 0 < A := by linarith
      exact (le_div_iff₀' hA_pos).mp hd_le
    have hseg_prop : ∀ ξ ∈ segment ℝ (x + T • v) (y + T • v), ball ξ d ⊆ Ω := by
      intro ξ hξ
      rw [segment_eq_image ℝ] at hξ
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hξ
      let q : EuclideanSpace ℂ (Fin (n + 1)) := (1 - s) • x + s • y
      have hξ_eq : (1 - s) • (x + T • v) + s • (y + T • v) = q + T • v := by
        dsimp only [q]; module
      dsimp only
      rw [hξ_eq]
      have hq_ball : q ∈ ball p ρ :=
        (convex_ball p ρ) hx_ball hy_ball (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
      have hq_2ρ : q ∈ ball p (2 * ρ) := ball_subset_ball (by linarith) hq_ball
      have hq_4ρ : q ∈ ball p (4 * ρ) := ball_subset_ball (by linarith) hq_ball
      have hx_4ρ : x ∈ ball p (4 * ρ) := ball_subset_ball (by linarith) hx_ball
      have hqx_norm : ‖q - x‖ ≤ d := by
        have hsub : q - x = s • (y - x) := by
          dsimp [q]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hs0, norm_sub_rev y x]
        exact mul_le_of_le_one_left hd_pos.le hs1
      have hrx_neg : r x < 0 := (hdef.mem_inter_iff (h4ρ.1 hx_4ρ)).mp hxΩ
      have hrq_lt : r q < M * d := by nlinarith [hr_lip x hx_4ρ q hq_4ρ]
      have hcT : c * T = 2 * M * d := by dsimp [T, A]; field_simp [hc_pos.ne']
      have hrw_lt : r (q + T • v) < -M * d := by linarith [hr_ray q hq_2ρ T hT_pos.le hT_le]
      have hqp : ‖q - p‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hq_ball
      have hwp : ‖(q + T • v) - p‖ < 2 * ρ := by
        calc ‖(q + T • v) - p‖ = ‖(q - p) + T • v‖ := by abel_nf
          _ ≤ ‖q - p‖ + ‖T • v‖ := norm_add_le _ _
          _ = ‖q - p‖ + T := by rw [norm_smul, Real.norm_of_nonneg hT_pos.le, hv_norm, mul_one]
          _ < 2 * ρ := by linarith
      intro ζ hζ
      have hζ_dist : ‖ζ - (q + T • v)‖ < d := by simpa [mem_ball, dist_eq_norm] using hζ
      have hd_lt_ρ : d < ρ := lt_of_le_of_lt hd_le (div_lt_self hρ_pos (by linarith))
      have hζ_4ρ : ζ ∈ ball p (4 * ρ) := by
        rw [mem_ball, dist_eq_norm]
        calc ‖ζ - p‖ = ‖(ζ - (q + T • v)) + ((q + T • v) - p)‖ := by abel_nf
          _ ≤ ‖ζ - (q + T • v)‖ + ‖(q + T • v) - p‖ := norm_add_le _ _
          _ < d + 2 * ρ := add_lt_add hζ_dist hwp
          _ < 4 * ρ := by linarith
      have hw_4ρ : q + T • v ∈ ball p (4 * ρ) := by
        rw [mem_ball, dist_eq_norm]; linarith
      have hrζ_lt : r ζ < 0 := by nlinarith [hr_lip (q + T • v) hw_4ρ ζ hζ_4ρ]
      exact (hdef.mem_inter_iff (h4ρ.1 hζ_4ρ)).mpr hrζ_lt
    exact ⟨fun ξ hξ ↦ hseg_prop ξ hξ (mem_ball_self hd_pos),
      fun ξ hξ ↦ le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd hd_pos (hseg_prop ξ hξ)⟩

private lemma norm_sub_inward_ray_le {n : ℕ} {α C_grad κ ρ T : ℝ}
    (hα_pos : 0 < α) (hC_nn : 0 ≤ C_grad) (hκ_pos : 0 < κ) (hT_pos : 0 < T) (hT_le : T ≤ ρ)
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))}
    {x v : EuclideanSpace ℂ (Fin (n + 1))} (hv_norm : ‖v‖ = 1) (hx : x ∈ Ω)
    (hray : ∀ t ∈ Ioc (0 : ℝ) ρ, x + t • v ∈ Ω ∧ κ * t ≤ infDist (x + t • v) (frontier Ω))
    {w : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (hw_cont : ContinuousOn w Ω)
    (hw_seg : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ d₀ > 0, segment ℝ a b ⊆ Ω →
      (∀ z ∈ segment ℝ a b, d₀ ≤ infDist z (frontier Ω)) →
      ‖w b - w a‖ ≤ C_grad * d₀ ^ (-(1 - α)) * ‖b - a‖) :
    ‖w (x + T • v) - w x‖ ≤ (C_grad * κ ^ (-(1 - α)) / ((2 : ℝ) ^ α - 1)) * T ^ α := by
  let t : ℕ → ℝ := fun k ↦ T / (2 : ℝ) ^ k
  let p : ℕ → EuclideanSpace ℂ (Fin (n + 1)) := fun k ↦ x + t k • v
  have ht_pos : ∀ k, 0 < t k := fun k ↦ div_pos hT_pos (by positivity)
  have ht_le : ∀ k, t k ≤ ρ := fun k ↦
    (div_le_self hT_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hT_le
  have hstep : ∀ k : ℕ, ‖w (p k) - w (p (k + 1))‖ ≤
      C_grad * κ ^ (-(1 - α)) * T ^ α * ((2 : ℝ) ^ (-α)) ^ (k + 1) := by
    intro k
    have htk1_pos : 0 < t (k + 1) := ht_pos (k + 1)
    have hseg_param : ∀ z ∈ segment ℝ (p (k + 1)) (p k),
        ∃ s ∈ Icc (t (k + 1)) (t k), z = x + s • v := by
      intro z hz
      rw [segment_eq_image ℝ] at hz
      obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hz
      refine ⟨(1 - u) * t (k + 1) + u * t k, ⟨?_, ?_⟩, ?_⟩
      · have hle : t (k + 1) ≤ t k := div_le_div_of_nonneg_left hT_pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
        nlinarith
      · have hle : t (k + 1) ≤ t k := div_le_div_of_nonneg_left hT_pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
        nlinarith
      · dsimp only [p]; module
    have hseg_sub : segment ℝ (p (k + 1)) (p k) ⊆ Ω := fun z hz ↦ by
      obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hseg_param z hz
      exact (hray s ⟨htk1_pos.trans_le hs1, hs2.trans (ht_le k)⟩).1
    have hseg_dist : ∀ z ∈ segment ℝ (p (k + 1)) (p k),
        κ * t (k + 1) ≤ infDist z (frontier Ω) := fun z hz ↦ by
      obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hseg_param z hz
      exact (mul_le_mul_of_nonneg_left hs1 hκ_pos.le).trans
        (hray s ⟨htk1_pos.trans_le hs1, hs2.trans (ht_le k)⟩).2
    have hdiff_norm : ‖p k - p (k + 1)‖ = t (k + 1) := by
      have hsub : p k - p (k + 1) = t (k + 1) • v := by
        have ht_diff : t k - t (k + 1) = t (k + 1) := by
          dsimp [t]; rw [pow_succ]; ring
        simp only [p, add_sub_add_left_eq_sub, ← sub_smul, ht_diff]
      rw [hsub, norm_smul, Real.norm_of_nonneg htk1_pos.le, hv_norm, mul_one]
    have h1 := hw_seg (p (k + 1)) (hray (t (k + 1)) ⟨htk1_pos, ht_le (k + 1)⟩).1
      (p k) (hray (t k) ⟨ht_pos k, ht_le k⟩).1 (κ * t (k + 1)) (by positivity) hseg_sub hseg_dist
    rw [hdiff_norm] at h1
    refine h1.trans_eq ?_
    have htk1_comb : t (k + 1) ^ (-(1 - α)) * t (k + 1) = t (k + 1) ^ α := by
      calc t (k + 1) ^ (-(1 - α)) * t (k + 1) =
          t (k + 1) ^ (-(1 - α)) * t (k + 1) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t (k + 1) ^ (-(1 - α) + 1) := (Real.rpow_add htk1_pos _ _).symm
        _ = t (k + 1) ^ α := by congr 1; ring
    have htk1_rpow : t (k + 1) ^ α = T ^ α * ((2 : ℝ) ^ (-α)) ^ (k + 1) := by
      dsimp [t]
      rw [Real.div_rpow hT_pos.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show -(((k + 1 : ℕ) : ℝ) * α) = (-α) * ((k + 1 : ℕ) : ℝ) by ring,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    calc C_grad * (κ * t (k + 1)) ^ (-(1 - α)) * t (k + 1)
        = C_grad * (κ ^ (-(1 - α)) * t (k + 1) ^ (-(1 - α))) * t (k + 1) := by
            rw [Real.mul_rpow hκ_pos.le htk1_pos.le]
      _ = C_grad * κ ^ (-(1 - α)) * (t (k + 1) ^ (-(1 - α)) * t (k + 1)) := by ring
      _ = C_grad * κ ^ (-(1 - α)) * (T ^ α * ((2 : ℝ) ^ (-α)) ^ (k + 1)) := by
            rw [htk1_comb, htk1_rpow]
      _ = C_grad * κ ^ (-(1 - α)) * T ^ α * ((2 : ℝ) ^ (-α)) ^ (k + 1) := by ring
  set r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα_pos)
  have hpow2_gt1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα_pos
  have hN_bound : ∀ N : ℕ, ‖w (p 0) - w (p N)‖ ≤
      (C_grad * κ ^ (-(1 - α)) / ((2 : ℝ) ^ α - 1)) * T ^ α := by
    intro N
    have htele : w (p 0) - w (p N) = ∑ k ∈ Finset.range N, (w (p k) - w (p (k + 1))) := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hsum_geom : ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ r / (1 - r) := by
      have hfactor : ∑ k ∈ Finset.range N, r ^ (k + 1) = r * ∑ k ∈ Finset.range N, r ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      rw [hfactor, geom_sum_eq hr_lt1.ne]
      have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
      have hle : (r ^ N - 1) / (r - 1) ≤ 1 / (1 - r) := by
        rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
          field_simp [h1mr.ne', (sub_ne_zero.mpr hr_lt1.ne)]; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) h1mr.le
      calc r * ((r ^ N - 1) / (r - 1)) ≤ r * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left hle hr_pos.le
        _ = r / (1 - r) := by ring
    have hr_div : r / (1 - r) = 1 / ((2 : ℝ) ^ α - 1) := by
      have hinv : r = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
      rw [hinv]
      have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
      have h2m1 : (2 : ℝ) ^ α - 1 ≠ 0 := sub_ne_zero.mpr hpow2_gt1.ne'
      have h1m : 1 - ((2 : ℝ) ^ α)⁻¹ ≠ 0 := by
        intro h0
        have : ((2 : ℝ) ^ α)⁻¹ = 1 := by linarith
        have : (2 : ℝ) ^ α = 1 := inv_eq_one.mp this
        linarith
      field_simp [h2ne, h2m1, h1m]
    calc ‖w (p 0) - w (p N)‖ =
        ‖∑ k ∈ Finset.range N, (w (p k) - w (p (k + 1)))‖ := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range N, ‖w (p k) - w (p (k + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, C_grad * κ ^ (-(1 - α)) * T ^ α * r ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = C_grad * κ ^ (-(1 - α)) * T ^ α * ∑ k ∈ Finset.range N, r ^ (k + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_grad * κ ^ (-(1 - α)) * T ^ α * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_left hsum_geom (by positivity)
      _ = (C_grad * κ ^ (-(1 - α)) / ((2 : ℝ) ^ α - 1)) * T ^ α := by rw [hr_div]; ring
  have hp_lim : Tendsto p atTop (𝓝 x) := by
    have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [t, div_eq_mul_inv, inv_pow] using h1.const_mul T
    simpa [p] using tendsto_const_nhds.add (ht_lim.smul_const v)
  have hp_mem : ∀ k, p k ∈ Ω := fun k ↦ (hray (t k) ⟨ht_pos k, ht_le k⟩).1
  have hwp_lim : Tendsto (fun N ↦ ‖w (p 0) - w (p N)‖) atTop (𝓝 ‖w (x + T • v) - w x‖) := by
    have hp0 : p 0 = x + T • v := by simp [p, t]
    rw [← hp0]
    have hcw : Tendsto (fun N ↦ w (p N)) atTop (𝓝 (w x)) :=
      (hw_cont x hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
          (Eventually.of_forall hp_mem))
    exact (tendsto_const_nhds.sub hcw).norm
  exact le_of_tendsto hwp_lim (Eventually.of_forall hN_bound)

/-- **Global Hardy–Littlewood Lemma on $C^2$-Defined Domains**: on a bounded open nonempty domain
`Ω ⊆ ℂ^{n+1}` with local `C²` defining functions across `frontier Ω`, there exists a constant
`C_HL ≥ 0` depending only on `(Ω, α, K₁, K₂)` such that every continuous function `w : Ω → ℂ`
bounded by `K₁ * M` and satisfying the interior segment bound `K₂ * M * d₀^{-(1-α)} * ‖b - a‖`
satisfies the global `α`-Hölder bound `‖w x - w y‖ ≤ C_HL * M * ‖x - y‖ ^ α`. -/
theorem exists_global_holder_const_of_definingFunctions {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hdef : ∀ p ∈ frontier Ω, ∃ U r, IsDefiningFunctionAt Ω p U r)
    {α K₁ K₂ : ℝ} (hα_pos : 0 < α) (hα_lt1 : α < 1) (hK₂ : 0 ≤ K₂) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ (M : ℝ) (w : EuclideanSpace ℂ (Fin (n + 1)) → ℂ),
        0 ≤ M → ContinuousOn w Ω →
        (∀ z ∈ Ω, ‖w z‖ ≤ K₁ * M) →
        (∀ a ∈ Ω, ∀ b ∈ Ω, ∀ d₀ > 0, segment ℝ a b ⊆ Ω →
          (∀ z ∈ segment ℝ a b, d₀ ≤ infDist z (frontier Ω)) →
          ‖w b - w a‖ ≤ K₂ * M * d₀ ^ (-(1 - α)) * ‖b - a‖) →
        ∀ x ∈ Ω, ∀ y ∈ Ω, ‖w x - w y‖ ≤ C_HL * M * ‖x - y‖ ^ α := by
  classical
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_ne
  have hlocal : ∀ p ∈ frontier Ω,
      ∃ (ρ : ℝ) (v : EuclideanSpace ℂ (Fin (n + 1))) (κ A : ℝ),
        0 < ρ ∧ ‖v‖ = 1 ∧ 0 < κ ∧ κ < 1 ∧ 2 < A ∧
        (∀ z ∈ Ω ∩ ball p ρ, ∀ t ∈ Ioc (0 : ℝ) ρ,
          z + t • v ∈ Ω ∧ κ * t ≤ infDist (z + t • v) (frontier Ω)) ∧
        (∀ x ∈ Ω ∩ ball p ρ, ∀ y ∈ Ω ∩ ball p ρ, 0 < ‖x - y‖ → ‖x - y‖ ≤ ρ / A →
          segment ℝ (x + (A * ‖x - y‖) • v) (y + (A * ‖x - y‖) • v) ⊆ Ω ∧
          ∀ ξ ∈ segment ℝ (x + (A * ‖x - y‖) • v) (y + (A * ‖x - y‖) • v),
            ‖x - y‖ ≤ infDist ξ (frontier Ω)) := fun p hp ↦ by
    obtain ⟨U, r, hU⟩ := hdef p hp
    exact exists_inward_cone_of_isDefiningFunctionAt hΩ_open hΩ_bdd hU
  choose ρ v κ A hρ_pos hv_norm hκ_pos hκ_lt1 hA_gt2 hray hhoriz using
    fun p : frontier Ω ↦ hlocal p.1 p.2
  obtain ⟨F, hF_cov⟩ := hfr_cpt.elim_finite_subcover (fun p : frontier Ω ↦ ball p.1 (ρ p / 2))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hρ_pos _))⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hfr_ne
    have hmem := hF_cov hp₀
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨q, hqF, _⟩ := hmem
    exact ⟨q, hqF⟩
  let W : Set (EuclideanSpace ℂ (Fin (n + 1))) := ⋃ p ∈ F, ball p.1 (ρ p / 2)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_ball
  let K_int : Set (EuclideanSpace ℂ (Fin (n + 1))) := closure Ω \ W
  have hKint_cpt : IsCompact K_int := hΩ_bdd.isCompact_closure.diff hW_open
  have hKint_sub : K_int ⊆ Ω := fun z ⟨hz_cl, hz_notW⟩ ↦ by
    by_contra hz_notΩ
    exact hz_notW (hF_cov ⟨hz_cl, hΩ_open.interior_eq.symm ▸ hz_notΩ⟩)
  obtain ⟨r₁, hr₁_pos, hr₁_le⟩ :
      ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ z ∈ K_int, 2 * r₁ ≤ infDist z (frontier Ω) := by
    rcases K_int.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, zero_lt_one, fun z hz ↦ by rw [h0] at hz; exact False.elim hz⟩
    · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hKint_cpt.exists_isMinOn hne
        (Metric.continuous_infDist_pt (frontier Ω)).continuousOn
      have hpos : 0 < infDist z₀ (frontier Ω) :=
        infDist_frontier_pos_of_isOpen_isBounded hΩ_open hΩ_bdd (hKint_sub hz₀_mem)
      exact ⟨infDist z₀ (frontier Ω) / 2, half_pos hpos, fun z hz ↦ by
        have hmin : infDist z₀ (frontier Ω) ≤ infDist z (frontier Ω) := hz₀_min hz
        linarith⟩
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ :=
    F.exists_min_image (fun p : frontier Ω ↦ ρ p / A p) hF_ne
  let r₂ : ℝ := ρ p_min / A p_min
  have hr₂_pos : 0 < r₂ := div_pos (hρ_pos p_min) (by linarith [hA_gt2 p_min])
  let δ_glob : ℝ := min r₁ r₂
  have hδ_pos : 0 < δ_glob := lt_min hr₁_pos hr₂_pos
  have hpow2_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα_pos)
  let C_loc : frontier Ω → ℝ := fun p ↦
    2 * (K₂ * (κ p) ^ (-(1 - α)) / ((2 : ℝ) ^ α - 1)) * (A p) ^ α + K₂
  obtain ⟨p_max, hp_max_mem, hp_max_ge⟩ := F.exists_max_image C_loc hF_ne
  let C_HL : ℝ := max (2 * K₁ / δ_glob ^ α) (max (C_loc p_max) K₂)
  have hC_HL_nn : 0 ≤ C_HL := le_trans hK₂ ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C_HL, hC_HL_nn, fun M w hM_nn hw_cont hw_bdd hw_seg x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow hα_pos.ne']
  set d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  by_cases hbig : δ_glob ≤ d
  · have hC1 : 2 * K₁ / δ_glob ^ α ≤ C_HL := le_max_left _ _
    have hpow_le : δ_glob ^ α ≤ d ^ α := Real.rpow_le_rpow hδ_pos.le hbig hα_pos.le
    calc ‖w x - w y‖ ≤ ‖w x‖ + ‖w y‖ := norm_sub_le _ _
      _ ≤ K₁ * M + K₁ * M := add_le_add (hw_bdd x hx) (hw_bdd y hy)
      _ = (2 * K₁ / δ_glob ^ α) * M * δ_glob ^ α := by
          field_simp [(Real.rpow_pos_of_pos hδ_pos α).ne']; ring
      _ ≤ C_HL * M * d ^ α := mul_le_mul (mul_le_mul_of_nonneg_right hC1 hM_nn)
          hpow_le (Real.rpow_nonneg hδ_pos.le α) (mul_nonneg hC_HL_nn hM_nn)
  · push Not at hbig
    by_cases hxW : x ∈ W
    · simp only [W, mem_iUnion, exists_prop] at hxW
      obtain ⟨p, hpF, hxp⟩ := hxW
      have hd_le_p : d ≤ ρ p / A p :=
        hbig.le.trans ((min_le_right r₁ r₂).trans (hp_min_le p hpF))
      have hd_lt_half : d < ρ p / 2 :=
        hd_le_p.trans_lt (div_lt_div_of_pos_left (hρ_pos p) (by norm_num) (hA_gt2 p))
      have hx_ball : x ∈ ball p.1 (ρ p) :=
        ball_subset_ball (half_lt_self (hρ_pos p)).le hxp
      have hy_ball : y ∈ ball p.1 (ρ p) := by
        rw [mem_ball, dist_eq_norm]
        have h1 : ‖x - p.1‖ < ρ p / 2 := by simpa [mem_ball, dist_eq_norm] using hxp
        calc ‖y - p.1‖ = ‖(y - x) + (x - p.1)‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x - p.1‖ := norm_add_le _ _
          _ = d + ‖x - p.1‖ := by rw [norm_sub_rev y x]
          _ < ρ p / 2 + ρ p / 2 := add_lt_add hd_lt_half h1
          _ = ρ p := add_halves _
      set T : ℝ := A p * d
      have hA_pos : 0 < A p := by linarith [hA_gt2 p]
      have hT_pos : 0 < T := mul_pos hA_pos hd_pos
      have hT_le : T ≤ ρ p := (le_div_iff₀' hA_pos).mp hd_le_p
      have hseg_h := hhoriz p x ⟨hx, hx_ball⟩ y ⟨hy, hy_ball⟩ hd_pos hd_le_p
      have hray_x : ‖w (x + T • v p) - w x‖ ≤
          (K₂ * M * (κ p) ^ (-(1 - α)) / ((2 : ℝ) ^ α - 1)) * T ^ α :=
        norm_sub_inward_ray_le hα_pos (mul_nonneg hK₂ hM_nn) (hκ_pos p) hT_pos hT_le
          (hv_norm p) hx (hray p x ⟨hx, hx_ball⟩) hw_cont hw_seg
      have hray_y : ‖w (y + T • v p) - w y‖ ≤
          (K₂ * M * (κ p) ^ (-(1 - α)) / ((2 : ℝ) ^ α - 1)) * T ^ α :=
        norm_sub_inward_ray_le hα_pos (mul_nonneg hK₂ hM_nn) (hκ_pos p) hT_pos hT_le
          (hv_norm p) hy (hray p y ⟨hy, hy_ball⟩) hw_cont hw_seg
      have hmid : ‖w (y + T • v p) - w (x + T • v p)‖ ≤ K₂ * M * d ^ α := by
        have hx'_mem : x + T • v p ∈ Ω := hseg_h.1 (left_mem_segment ℝ _ _)
        have hy'_mem : y + T • v p ∈ Ω := hseg_h.1 (right_mem_segment ℝ _ _)
        have h1 := hw_seg (x + T • v p) hx'_mem (y + T • v p) hy'_mem d hd_pos hseg_h.1 hseg_h.2
        have hnorm_eq : ‖(y + T • v p) - (x + T • v p)‖ = d := by
          rw [add_sub_add_right_eq_sub, norm_sub_rev y x]
        rw [hnorm_eq] at h1
        refine h1.trans_eq ?_
        rw [mul_assoc, show d ^ (-(1 - α)) * d = d ^ α by
          calc d ^ (-(1 - α)) * d = d ^ (-(1 - α)) * d ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = d ^ (-(1 - α) + 1) := (Real.rpow_add hd_pos _ _).symm
            _ = d ^ α := by congr 1; ring]
      have hT_rpow : T ^ α = (A p) ^ α * d ^ α := Real.mul_rpow hA_pos.le hd_pos.le
      have hCloc_le : C_loc p ≤ C_HL :=
        (hp_max_ge p hpF).trans ((le_max_left _ _).trans (le_max_right _ _))
      calc ‖w x - w y‖ =
          ‖(w x - w (x + T • v p)) + (w (x + T • v p) - w (y + T • v p)) +
            (w (y + T • v p) - w y)‖ := by ring_nf
        _ ≤ ‖w x - w (x + T • v p)‖ + ‖w (x + T • v p) - w (y + T • v p)‖ +
            ‖w (y + T • v p) - w y‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = ‖w (x + T • v p) - w x‖ + ‖w (y + T • v p) - w (x + T • v p)‖ +
            ‖w (y + T • v p) - w y‖ := by
            rw [norm_sub_rev (w x) (w (x + T • v p)),
              norm_sub_rev (w (x + T • v p)) (w (y + T • v p))]
        _ ≤ (K₂ * M * (κ p) ^ (-(1 - α)) / ((2 : ℝ) ^ α - 1)) * T ^ α +
            K₂ * M * d ^ α +
            (K₂ * M * (κ p) ^ (-(1 - α)) / ((2 : ℝ) ^ α - 1)) * T ^ α :=
            add_le_add (add_le_add hray_x hmid) hray_y
        _ = C_loc p * M * d ^ α := by rw [hT_rpow]; dsimp [C_loc]; ring
        _ ≤ C_HL * M * d ^ α := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCloc_le hM_nn) (Real.rpow_nonneg hd_pos.le α)
    · have hx_Kint : x ∈ K_int := ⟨subset_closure hx, hxW⟩
      have hx_dist : 2 * r₁ ≤ infDist x (frontier Ω) := hr₁_le x hx_Kint
      have hd_lt_r1 : d < r₁ := hbig.trans_le (min_le_left r₁ r₂)
      have hseg_dist : ∀ z ∈ segment ℝ x y, r₁ ≤ infDist z (frontier Ω) := fun z hz ↦ by
        rw [segment_eq_image ℝ] at hz
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
        have hzx : dist x ((1 - s) • x + s • y) ≤ d := by
          rw [dist_eq_norm, show x - ((1 - s) • x + s • y) = s • (x - y) by
            rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hs0]
          exact mul_le_of_le_one_left hd_pos.le hs1
        linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := (1 - s) • x + s • y)
          (s := frontier Ω)]
      have hseg_sub : segment ℝ x y ⊆ Ω := fun z hz ↦ by
        rw [segment_eq_image ℝ] at hz
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
        have hzx : dist ((1 - s) • x + s • y) x < infDist x (frontier Ω) := by
          rw [dist_eq_norm, show ((1 - s) • x + s • y) - x = s • (y - x) by
            rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hs0,
            norm_sub_rev y x]
          have : s * d ≤ d := mul_le_of_le_one_left hd_pos.le hs1
          linarith
        exact ball_infDist_frontier_subset hΩ_open hx hzx
      have hseg_est := hw_seg x hx y hy r₁ hr₁_pos hseg_sub hseg_dist
      rw [norm_sub_rev (w y) (w x), norm_sub_rev y x] at hseg_est
      have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
      have hpow_le : r₁ ^ (-(1 - α)) * d ≤ d ^ α := by
        have h1 : d ^ (1 - α) ≤ r₁ ^ (1 - α) :=
          Real.rpow_le_rpow hd_pos.le hd_lt_r1.le h1mα_pos.le
        calc r₁ ^ (-(1 - α)) * d = r₁ ^ (-(1 - α)) * (d ^ (1 - α) * d ^ α) := by
              rw [← Real.rpow_add hd_pos]; simp
          _ ≤ r₁ ^ (-(1 - α)) * (r₁ ^ (1 - α) * d ^ α) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
                (Real.rpow_nonneg hd_pos.le α)) (Real.rpow_nonneg hr₁_pos.le _)
          _ = d ^ α := by
              rw [← mul_assoc, ← Real.rpow_add hr₁_pos]; simp
      have hK₂_le : K₂ ≤ C_HL := (le_max_right _ _).trans (le_max_right _ _)
      calc ‖w x - w y‖ ≤ K₂ * M * r₁ ^ (-(1 - α)) * d := hseg_est
        _ = K₂ * M * (r₁ ^ (-(1 - α)) * d) := by ring
        _ ≤ K₂ * M * d ^ α := mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hK₂ hM_nn)
        _ ≤ C_HL * M * d ^ α := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK₂_le hM_nn) (Real.rpow_nonneg hd_pos.le α)

end HardyLittlewoodDefining

end Complex
