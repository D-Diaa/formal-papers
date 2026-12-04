module

public import PaperLib.AlgebraicTopology.Singular.SteenrodHomology
public import PaperLib.GroupTheory.GeometricHyperbolic.RipsComplexAcyclicity
public import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric
public import Mathlib.Data.Nat.Dist

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geodesic Rays, Radial Boundary Projections, and Rips Ball Acyclicity

This module develops discrete geodesic rays to Gromov boundary points, bi-infinite geodesics and
regular asymptotically equivariant radial boundary projections for infinite word-hyperbolic groups,
and closed-ball simplicial acyclicity of the Rips complex $P_t(G, S)$ at scale $t > 4\delta + 4$
under standard Lean axioms.

## Main results

- `PaperLib.Group.exists_geodesicRay_gromovBoundary`,
  `PaperLib.Group.extGromovProduct_geodesicRay_ge`,
  `PaperLib.Group.cayleyWordDist_geodesicRays_le`: discrete geodesic rays to boundary points,
  extended Gromov product lower bounds, and fellow-travelling distance bounds.
- `PaperLib.Group.gromovProduct_mul_add_gromovProduct_inv`,
  `PaperLib.Group.exists_biInfiniteGeodesic_of_infinite`,
  `PaperLib.Group.exists_radialBoundaryProj_of_infinite`: Gromov-product complementarity,
  bi-infinite geodesics, and regular asymptotically equivariant radial boundary projections.
- `PaperLib.Group.exists_ripsClosedBall_boundary_of_reducedCycle`,
  `PaperLib.Group.exists_ripsComplex_boundary_of_reducedCycle_ball`: reduced finite oriented
  simplicial acyclicity of closed word-metric balls in $P_t(G, S)$ for $t > 4\delta + 4$.

## References

* M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory*, Math. Sci. Res. Inst. Publ. 8,
  Springer (1987), 75--263, DOI: 10.1007/978-1-4613-9586-7_3.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren Math.
  Wiss. 319, Springer (1999), Chapter III.H, ISBN 978-3-540-64324-1.
* M. Bestvina, *Local homology properties of boundaries of groups*, *Michigan Math. J.* **43**
  (1996), no. 1, 123--139, DOI: 10.1307/mmj/1029005393.
-/

public section

open Set Filter Topology
open scoped ENNReal
open _root_.Group AbstractSimplicialComplex

namespace PaperLib.Group

universe u v

variable {G : Type u} [Group G] {S : Set G}

/-! ### Auxiliary Lemmas -/

private theorem exists_strictMono_const_subseq {β : Type*} [Finite β] (u : ℕ → β) :
    ∃ (φ : ℕ → ℕ) (y : β), StrictMono φ ∧ ∀ k : ℕ, u (φ k) = y := by
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber u
  have hunb : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ u m = y := fun N ↦ by
    by_contra hbdd; push Not at hbdd
    refine (Set.infinite_coe_iff.mp hy)
      ((Finset.range (N + 1)).finite_toSet.subset fun m hm ↦ ?_)
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hbdd m (by omega) hm
  choose nxt hnxt_gt hnxt_eq using hunb
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (nxt 0) (fun _ prev ↦ nxt prev)
  refine ⟨φ, y, strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (φ k), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnxt_eq 0
  | succ k' => exact hnxt_eq (φ k')

private theorem exists_diag_subseq {α : ℕ → Type*} [∀ r, Finite (α r)] (f : ∀ r, ℕ → α r) :
    ∃ diag : ℕ → ℕ, StrictMono diag ∧ ∀ r j : ℕ, r ≤ j → f r (diag j) = f r (diag r) := by
  have hex : ∀ (r : ℕ) (seq : ℕ → ℕ),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k₁ k₂ : ℕ, f r (seq (ψ k₁)) = f r (seq (ψ k₂)) := by
    intro r seq
    obtain ⟨ψ, _, hψ, hy⟩ := exists_strictMono_const_subseq (fun k ↦ f r (seq k))
    exact ⟨ψ, hψ, fun k₁ k₂ ↦ (hy k₁).trans (hy k₂).symm⟩
  choose ψStep hψ_mono hψ_const using hex
  let seqStage : ℕ → (ℕ → ℕ) := fun r ↦
    Nat.recOn r (ψStep 0 id) (fun r' prev ↦ prev ∘ ψStep (r' + 1) prev)
  have hstage_mono : ∀ r, StrictMono (seqStage r) := fun r ↦ by
    induction r with
    | zero => exact hψ_mono 0 id
    | succ r' ih => exact ih.comp (hψ_mono (r' + 1) (seqStage r'))
  have hstage_const : ∀ r k₁ k₂, f r (seqStage r k₁) = f r (seqStage r k₂) := fun r ↦ by
    cases r with
    | zero => exact hψ_const 0 id
    | succ r' => exact hψ_const (r' + 1) (seqStage r')
  have hstage_sub : ∀ r d x, ∃ idx, seqStage (r + d) x = seqStage r idx := by
    intro r d; induction d with
    | zero => intro x; exact ⟨x, rfl⟩
    | succ d' ih => intro x; exact ih (ψStep (r + d' + 1) (seqStage (r + d')) x)
  refine ⟨fun j ↦ seqStage j j, strictMono_nat_of_lt_succ fun j ↦ ?_, fun r j hrj ↦ ?_⟩
  · change seqStage j j < seqStage j (ψStep (j + 1) (seqStage j) (j + 1))
    exact hstage_mono j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      ((hψ_mono (j + 1) (seqStage j)).id_le (j + 1)))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrj
    obtain ⟨idx, hidx⟩ := hstage_sub r d (r + d)
    change f r (seqStage (r + d) (r + d)) = f r (seqStage r r)
    rw [hidx]; exact hstage_const r idx r

private theorem finite_cayleyWordLength_le (hS : IsFiniteSymmGenSet S) (r : ℕ) :
    Finite { g : G // cayleyWordLength S g ≤ r } := by
  have hsub : { g : G | cayleyWordLength S g ≤ r } ⊆
      @Metric.closedBall G hS.wordMetricSpace.toPseudoMetricSpace (1 : G) r := by
    intro g hg
    change @dist G hS.wordMetricSpace.toDist g 1 ≤ (r : ℝ)
    rw [hS.wordMetricSpace_dist, hS.cayleyWordDist_comm, cayleyWordDist_one_left]
    exact_mod_cast hg
  exact ((hS.finite_closedBall_wordMetricSpace (1 : G) r).subset hsub).to_subtype

private theorem exists_geodesicSegment_wordDist (hS : IsFiniteSymmGenSet S) (x : G) :
    ∃ α : ℕ → G, α 0 = 1 ∧ α (cayleyWordLength S x) = x ∧
      ∀ i j : ℕ, i ≤ cayleyWordLength S x → j ≤ cayleyWordLength S x →
        cayleyWordDist S (α i) (α j) = Nat.dist i j := by
  let _ : MetricSpace G := hS.wordMetricSpace
  obtain ⟨N, α, h0, hN, hα⟩ := hS.isRoughlyGeodesicWith_zero.2 (1 : G) x
  have hdist_le : ∀ i j, i ≤ j → j ≤ N → cayleyWordDist S (α i) (α j) = j - i := by
    intro i j hij hjN
    have habs := hα hij hjN; rw [hS.wordMetricSpace_dist] at habs
    have hreal : (cayleyWordDist S (α i) (α j) : ℝ) = ((j - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hij]
      linarith [abs_nonneg ((j : ℝ) - (i : ℝ) - (cayleyWordDist S (α i) (α j) : ℝ)),
        abs_le.mp habs]
    exact_mod_cast hreal
  have hNeq : N = cayleyWordLength S x := by
    have h0N := hdist_le 0 N (Nat.zero_le N) le_rfl
    rw [h0, hN, cayleyWordDist_one_left, Nat.sub_zero] at h0N; exact h0N.symm
  subst hNeq
  refine ⟨α, h0, hN, fun i j hi hj ↦ ?_⟩
  rcases le_total i j with hij | hji
  · rw [hdist_le i j hij hj, Nat.dist_eq_sub_of_le hij]
  · rw [hS.cayleyWordDist_comm, hdist_le j i hji hi, Nat.dist_eq_sub_of_le_right hji]

private theorem gromovProduct_geodesicRay_eq (hS : IsFiniteSymmGenSet S)
    {γ : ℕ → G} (hγ0 : γ 0 = 1)
    (hγd : ∀ m n : ℕ, cayleyWordDist S (γ m) (γ n) = Nat.dist m n) (m n : ℕ) :
    let _ := hS.wordMetricSpace
    Metric.gromovProduct (1 : G) (γ m) (γ n) = ((min m n : ℕ) : ℝ) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  dsimp only
  rw [Metric.gromovProduct_eq]; simp only [hS.wordMetricSpace_dist]
  have hm : cayleyWordDist S 1 (γ m) = m := by rw [← hγ0, hγd 0 m, Nat.dist_zero_left]
  have hn : cayleyWordDist S 1 (γ n) = n := by rw [← hγ0, hγd 0 n, Nat.dist_zero_left]
  rw [hm, hn, hγd m n]
  rcases le_total m n with hmn | hnm
  · rw [Nat.dist_eq_sub_of_le hmn, min_eq_left hmn, Nat.cast_sub hmn]; ring
  · rw [Nat.dist_eq_sub_of_le_right hnm, min_eq_right hnm, Nat.cast_sub hnm]; ring

private theorem ofReal_sub_le_of_le_add {r c : ℝ} {y : ℝ≥0∞} (hc : 0 ≤ c)
    (h : ENNReal.ofReal r ≤ y + ENNReal.ofReal c) : ENNReal.ofReal (r - c) ≤ y := by
  by_cases hrc : r ≤ c
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hrc)]; exact bot_le
  · push Not at hrc
    have hadd : ENNReal.ofReal (r - c) + ENNReal.ofReal c = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hrc.le) hc, sub_add_cancel]
    rw [← hadd] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h

private theorem ofReal_sub_le_extGromovProduct_trans (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ r : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {z w t : @Metric.GromovCompactification G hS.wordMetricSpace.toPseudoMetricSpace
      (hG.isGromovHyperbolic hS) (1 : G)}
    (h1 : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      ENNReal.ofReal r ≤ Metric.extGromovProduct (1 : G) z w)
    (h2 : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      ENNReal.ofReal r ≤ Metric.extGromovProduct (1 : G) w t) :
    let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
    ENNReal.ofReal (r - 2 * δ) ≤ Metric.extGromovProduct (1 : G) z t := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  exact ofReal_sub_le_of_le_add (by linarith)
    ((le_min h1 h2).trans (Metric.min_extGromovProduct_le hδ (1 : G) z w t))

/-! ### 1. Discrete Geodesic Rays to Gromov Boundary Points -/

section GeodesicRays

/-- Every point `ξ` of the Gromov boundary of a word-hyperbolic group `(G, d_S)` is represented by
a discrete geodesic ray `γ : ℕ → G` starting at `1`. -/
theorem exists_geodesicRay_gromovBoundary (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (ξ : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) :
    ∃ γ : ℕ → G, γ 0 = 1 ∧ (∀ m n : ℕ, cayleyWordDist S (γ m) (γ n) = Nat.dist m n) ∧
      ∃ hγ : @Metric.IsGromovSeq G hS.wordMetricSpace.toPseudoMetricSpace (1 : G) γ,
        @Metric.GromovBoundary.mk G hS.wordMetricSpace.toPseudoMetricSpace
          (hG.isGromovHyperbolic hS) (1 : G) γ hγ = ξ := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := G)
  have hδ_prod := (Metric.isGromovHyperbolicWith_iff.mp hδ).2
  obtain ⟨u, hu, rfl⟩ := Metric.GromovBoundary.exists_rep ξ
  choose α hα0 hαend hαd using fun k : ℕ ↦ exists_geodesicSegment_wordDist hS (u k)
  let N : ℕ → ℕ := fun k ↦ cayleyWordLength S (u k)
  let seg : ℕ → ℕ → G := fun k m ↦ α k (min m (N k))
  have hseg_len : ∀ k m, cayleyWordLength S (seg k m) ≤ m := fun k m ↦ by
    have h0 := hαd k 0 (min m (N k)) (Nat.zero_le _) (min_le_right m (N k))
    rw [hα0 k, cayleyWordDist_one_left, Nat.dist_zero_left] at h0
    exact h0 ▸ min_le_left m (N k)
  let _ : ∀ r, Finite { g : G // cayleyWordLength S g ≤ r } := finite_cayleyWordLength_le hS
  obtain ⟨diag, hdiag_mono, hdiag_const⟩ :=
    exists_diag_subseq (fun r k ↦ (⟨seg k r, hseg_len k r⟩ : { g : G // cayleyWordLength S g ≤ r }))
  have hseg_eq : ∀ r j, r ≤ j → seg (diag j) r = seg (diag r) r := fun r j hrj ↦
    congrArg Subtype.val (hdiag_const r j hrj)
  let γ : ℕ → G := fun m ↦ seg (diag m) m
  have hγ0 : γ 0 = 1 := by change α (diag 0) (min 0 (N (diag 0))) = 1; simp [hα0]
  have hex_large : ∀ R : ℕ, ∃ j : ℕ, R ≤ j ∧ R ≤ N (diag j) := fun R ↦ by
    have hNu : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop := by
      simpa only [hS.wordMetricSpace_dist, cayleyWordDist_one_left] using hu.tendsto_dist_atTop
    have hN : Tendsto (fun j ↦ (N (diag j) : ℝ)) atTop atTop :=
      hNu.comp hdiag_mono.tendsto_atTop
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hN.eventually_ge_atTop (R : ℝ))
    exact ⟨max R J, le_max_left R J, by exact_mod_cast hJ (max R J) (le_max_right R J)⟩
  have hγd : ∀ m n, cayleyWordDist S (γ m) (γ n) = Nat.dist m n := fun m n ↦ by
    obtain ⟨j, hj, hNj⟩ := hex_large (max m n)
    have hγm : γ m = α (diag j) m := by
      change seg (diag m) m = α (diag j) m
      rw [← hseg_eq m j ((le_max_left m n).trans hj)]
      simp [seg, min_eq_left ((le_max_left m n).trans hNj)]
    have hγn : γ n = α (diag j) n := by
      change seg (diag n) n = α (diag j) n
      rw [← hseg_eq n j ((le_max_right m n).trans hj)]
      simp [seg, min_eq_left ((le_max_right m n).trans hNj)]
    rw [hγm, hγn, hαd (diag j) m n ((le_max_left m n).trans hNj) ((le_max_right m n).trans hNj)]
  have hγseq : Metric.IsGromovSeq (1 : G) γ := Metric.isGromovSeq_iff.mpr fun M ↦
    ⟨⌈max M 0⌉₊, fun m hm n hn ↦ by
      rw [gromovProduct_geodesicRay_eq hS hγ0 hγd m n]
      have h1 : M ≤ (⌈max M 0⌉₊ : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
      have h2 : (⌈max M 0⌉₊ : ℝ) ≤ ((min m n : ℕ) : ℝ) := by exact_mod_cast le_min hm hn
      linarith⟩
  refine ⟨γ, hγ0, hγd, hγseq, ?_⟩
  rw [Metric.GromovBoundary.mk_eq_mk_iff, Metric.gromovSeqEquiv_iff]
  intro M
  obtain ⟨N₁, hN₁⟩ := Metric.isGromovSeq_iff.mp hu (M + δ)
  refine ⟨max N₁ ⌈max (M + δ) 0⌉₊, fun m hm j hj ↦ ?_⟩
  obtain ⟨k, hk, hNk⟩ := hex_large (max m N₁)
  have hm_le_Nk : m ≤ N (diag k) := (le_max_left m N₁).trans hNk
  have hγm : γ m = α (diag k) m := by
    change seg (diag m) m = α (diag k) m
    rw [← hseg_eq m k ((le_max_left m N₁).trans hk)]
    simp [seg, min_eq_left hm_le_Nk]
  have hgp_mid : Metric.gromovProduct (1 : G) (γ m) (u (diag k)) = (m : ℝ) := by
    rw [Metric.gromovProduct_eq]; simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left]
    have h1 : cayleyWordLength S (γ m) = m := by
      rw [← cayleyWordDist_one_left, ← hγ0, hγd 0 m, Nat.dist_zero_left]
    have h2 : cayleyWordDist S (γ m) (u (diag k)) = N (diag k) - m := by
      rw [hγm, ← hαend (diag k), hαd (diag k) m (N (diag k)) hm_le_Nk le_rfl,
        Nat.dist_eq_sub_of_le hm_le_Nk]
    rw [h1, h2, Nat.cast_sub hm_le_Nk]
    change ((m : ℝ) + (N (diag k) : ℝ) - ((N (diag k) : ℝ) - (m : ℝ))) / 2 = (m : ℝ); ring
  have h1 : M + δ ≤ (m : ℝ) :=
    ((le_max_left _ 0).trans (Nat.le_ceil _)).trans (by exact_mod_cast (le_max_right N₁ _).trans hm)
  have h2 : M + δ ≤ Metric.gromovProduct (1 : G) (u (diag k)) (u j) :=
    hN₁ (diag k) (((le_max_right m N₁).trans hk).trans (hdiag_mono.id_le k)) j
      ((le_max_left N₁ _).trans hj)
  have htri := hδ_prod (1 : G) (γ m) (u (diag k)) (u j)
  rw [hgp_mid] at htri
  linarith [le_min h1 h2]

/-- Along any discrete geodesic ray `γ` from `1`, the extended Gromov product `(γ(m) | [γ])_1` is
at least `m`. -/
theorem extGromovProduct_geodesicRay_ge (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {γ : ℕ → G} (hγ0 : γ 0 = 1)
    (hγd : ∀ m n : ℕ, cayleyWordDist S (γ m) (γ n) = Nat.dist m n)
    (hγseq : @Metric.IsGromovSeq G hS.wordMetricSpace.toPseudoMetricSpace (1 : G) γ) (m : ℕ) :
    let _ := hS.wordMetricSpace
    let _ := hG.isGromovHyperbolic hS
    ENNReal.ofReal (m : ℝ) ≤
      Metric.extGromovProduct (1 : G) (.inl 1 (γ m))
        (.inr 1 (Metric.GromovBoundary.mk γ hγseq)) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  refine le_trans ?_ (Metric.seqPairLiminf_le_extGromovProduct
    ((Metric.GromovCompactification.isRep_inl_iff (γ m) _).mpr rfl)
    ((Metric.GromovCompactification.isRep_inr_iff _ _).mpr ⟨hγseq, rfl⟩))
  refine Metric.le_seqPairLiminf_of_exists ⟨m, fun _ _ n hn ↦ ?_⟩
  rw [gromovProduct_geodesicRay_eq hS hγ0 hγd m n, min_eq_left hn]

/-- Fellow-travelling estimate: if `min m₁ m₂ + 2δ < ([γ₁] | [γ₂])_1`, then two discrete geodesic
rays from `1` satisfy `d_S(γ₁ m₁, γ₂ m₂) ≤ |m₁ - m₂| + 4δ`. -/
theorem cayleyWordDist_geodesicRays_le (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {γ₁ γ₂ : ℕ → G} (hγ₁0 : γ₁ 0 = 1)
    (hγ₁d : ∀ m n, cayleyWordDist S (γ₁ m) (γ₁ n) = Nat.dist m n)
    (hγ₁seq : @Metric.IsGromovSeq G hS.wordMetricSpace.toPseudoMetricSpace 1 γ₁)
    (hγ₂0 : γ₂ 0 = 1)
    (hγ₂d : ∀ m n, cayleyWordDist S (γ₂ m) (γ₂ n) = Nat.dist m n)
    (hγ₂seq : @Metric.IsGromovSeq G hS.wordMetricSpace.toPseudoMetricSpace 1 γ₂)
    {m₁ m₂ : ℕ}
    (hbound : ENNReal.ofReal ((min m₁ m₂ : ℕ) : ℝ) + ENNReal.ofReal (2 * δ) <
      @Metric.boundaryGromovProduct G hS.wordMetricSpace.toPseudoMetricSpace
        (hG.isGromovHyperbolic hS) 1
        (@Metric.GromovBoundary.mk G hS.wordMetricSpace.toPseudoMetricSpace
          (hG.isGromovHyperbolic hS) 1 γ₁ hγ₁seq)
        (@Metric.GromovBoundary.mk G hS.wordMetricSpace.toPseudoMetricSpace
          (hG.isGromovHyperbolic hS) 1 γ₂ hγ₂seq)) :
    (cayleyWordDist S (γ₁ m₁) (γ₂ m₂) : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| + 4 * δ := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  have hδ_prod := (Metric.isGromovHyperbolicWith_iff.mp hδ).2
  have hlt_lim : ENNReal.ofReal ((min m₁ m₂ : ℕ) : ℝ) < Metric.seqPairLiminf (1 : G) γ₁ γ₂ :=
    (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp
      (lt_of_lt_of_le hbound (Metric.boundaryGromovProduct_le_seqPairLiminf_add hδ hγ₁seq hγ₂seq))
  obtain ⟨N₀, hN₀⟩ := Metric.exists_nat_of_lt_seqPairLiminf hlt_lim
  let N : ℕ := max N₀ (max m₁ m₂)
  have hN_gp : ((min m₁ m₂ : ℕ) : ℝ) < Metric.gromovProduct (1 : G) (γ₁ N) (γ₂ N) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg _)).mp
      (hN₀ N (le_max_left N₀ _) N (le_max_left N₀ _))
  have hgp₁ : Metric.gromovProduct (1 : G) (γ₁ m₁) (γ₁ N) = (m₁ : ℝ) := by
    rw [gromovProduct_geodesicRay_eq hS hγ₁0 hγ₁d m₁ N,
      min_eq_left ((le_max_left m₁ m₂).trans (le_max_right N₀ _))]
  have hgp₂ : Metric.gromovProduct (1 : G) (γ₂ N) (γ₂ m₂) = (m₂ : ℝ) := by
    rw [gromovProduct_geodesicRay_eq hS hγ₂0 hγ₂d N m₂,
      min_eq_right ((le_max_right m₁ m₂).trans (le_max_right N₀ _))]
  have hstep1 := hδ_prod (1 : G) (γ₁ m₁) (γ₁ N) (γ₂ N); rw [hgp₁] at hstep1
  have hmid : ((min m₁ m₂ : ℕ) : ℝ) - δ ≤ Metric.gromovProduct (1 : G) (γ₁ m₁) (γ₂ N) := by
    linarith [le_min (show ((min m₁ m₂ : ℕ) : ℝ) ≤ (m₁ : ℝ) by exact_mod_cast min_le_left m₁ m₂)
      hN_gp.le]
  have hstep2 := hδ_prod (1 : G) (γ₁ m₁) (γ₂ N) (γ₂ m₂); rw [hgp₂] at hstep2
  have hgp12 : ((min m₁ m₂ : ℕ) : ℝ) - 2 * δ ≤ Metric.gromovProduct (1 : G) (γ₁ m₁) (γ₂ m₂) := by
    have hm₂ : ((min m₁ m₂ : ℕ) : ℝ) - δ ≤ (m₂ : ℝ) := by
      have : ((min m₁ m₂ : ℕ) : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast min_le_right m₁ m₂
      linarith
    linarith [le_min hmid hm₂]
  have hd1 : dist (1 : G) (γ₁ m₁) = (m₁ : ℝ) := by
    rw [hS.wordMetricSpace_dist, ← hγ₁0, hγ₁d 0 m₁, Nat.dist_zero_left]
  have hd2 : dist (1 : G) (γ₂ m₂) = (m₂ : ℝ) := by
    rw [hS.wordMetricSpace_dist, ← hγ₂0, hγ₂d 0 m₂, Nat.dist_zero_left]
  rw [Metric.gromovProduct_eq, hd1, hd2, hS.wordMetricSpace_dist] at hgp12
  rcases le_total m₁ m₂ with hle | hle
  · rw [min_eq_left hle] at hgp12
    have habs : |(m₁ : ℝ) - (m₂ : ℝ)| = -((m₁ : ℝ) - (m₂ : ℝ)) :=
      abs_of_nonpos (by linarith [show (m₁ : ℝ) ≤ (m₂ : ℝ) by exact_mod_cast hle])
    linarith
  · rw [min_eq_right hle] at hgp12
    have habs : |(m₁ : ℝ) - (m₂ : ℝ)| = (m₁ : ℝ) - (m₂ : ℝ) :=
      abs_of_nonneg (by linarith [show (m₂ : ℝ) ≤ (m₁ : ℝ) by exact_mod_cast hle])
    linarith

end GeodesicRays

/-! ### 2. Bi-Infinite Geodesics and Radial Boundary Projection -/

section BiInfiniteAndProjection

/-- Exact Gromov-product complementarity identity `(g | g * x)_1 + (g⁻¹ | x)_1 = |g|_S`. -/
theorem gromovProduct_mul_add_gromovProduct_inv (hS : IsFiniteSymmGenSet S) (g x : G) :
    let _ := hS.wordMetricSpace
    Metric.gromovProduct (1 : G) g (g * x) + Metric.gromovProduct (1 : G) g⁻¹ x =
      (cayleyWordLength S g : ℝ) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  dsimp only
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
  simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left]
  have h1 : cayleyWordDist S g (g * x) = cayleyWordLength S x := by
    rw [cayleyWordDist_def, inv_mul_cancel_left]
  have h2 : cayleyWordDist S g⁻¹ x = cayleyWordLength S (g * x) := by
    rw [← cayleyWordDist_mul_left S g g⁻¹ x, mul_inv_cancel, cayleyWordDist_one_left]
  rw [h1, h2, hS.cayleyWordLength_inv]; ring

/-- Every infinite finitely generated group `(G, d_S)` admits a bi-infinite discrete geodesic
`β : ℤ → G` with `β 0 = 1`. -/
theorem exists_biInfiniteGeodesic_of_infinite [Infinite G] (hS : IsFiniteSymmGenSet S) :
    ∃ β : ℤ → G, β 0 = 1 ∧ ∀ i j : ℤ, cayleyWordDist S (β i) (β j) = Int.natAbs (i - j) := by
  have hex_far : ∀ k : ℕ, ∃ g : G, 2 * k ≤ cayleyWordLength S g := fun k ↦ by
    obtain ⟨g, hg⟩ :=
      (Set.infinite_univ.sdiff (hS.finite_closedBall_wordMetricSpace (1 : G) (2 * k : ℕ))).nonempty
    refine ⟨g, ?_⟩; by_contra hlt; push Not at hlt; apply hg.2
    change @dist G hS.wordMetricSpace.toDist g 1 ≤ ((2 * k : ℕ) : ℝ)
    rw [hS.wordMetricSpace_dist, hS.cayleyWordDist_comm, cayleyWordDist_one_left]
    exact_mod_cast hlt.le
  choose gFar hgFar using hex_far
  choose α _ _ hαd using fun k : ℕ ↦ exists_geodesicSegment_wordDist hS (gFar k)
  let βSeq : ℕ → ℤ → G := fun k m ↦
    if m.natAbs ≤ k then (α k k)⁻¹ * α k (k + m).toNat else 1
  have hβSeq_dist : ∀ k i j, i.natAbs ≤ k → j.natAbs ≤ k →
      cayleyWordDist S (βSeq k i) (βSeq k j) = Int.natAbs (i - j) := by
    intro k i j hi hj
    simp only [βSeq, ite_eq_left hi, ite_eq_left hj, cayleyWordDist_mul_left]
    rw [hαd k (k + i).toNat (k + j).toNat
      (le_trans (by omega : (k + i).toNat ≤ 2 * k) (hgFar k))
      (le_trans (by omega : (k + j).toNat ≤ 2 * k) (hgFar k)), Nat.dist]
    omega
  have hβSeq_zero : ∀ k, βSeq k 0 = 1 := fun k ↦ by simp [βSeq]
  have hβSeq_len : ∀ k m, cayleyWordLength S (βSeq k m) ≤ m.natAbs := fun k m ↦ by
    by_cases hm : m.natAbs ≤ k
    · rw [← cayleyWordDist_one_left, ← hβSeq_zero k,
        hβSeq_dist k 0 m (Nat.zero_le k) hm, zero_sub, Int.natAbs_neg]
    · simp [βSeq, ite_eq_right hm]
  let Ball (r : ℕ) := { g : G // cayleyWordLength S g ≤ r }
  let _ : ∀ r, Finite (Ball r) := finite_cayleyWordLength_le hS
  let pairFn : ∀ r, ℕ → Ball r × Ball r := fun r k ↦
    (⟨βSeq k (r : ℤ), by simpa using hβSeq_len k (r : ℤ)⟩,
     ⟨βSeq k (-(r : ℤ)), by simpa using hβSeq_len k (-(r : ℤ))⟩)
  obtain ⟨diag, hdiag_mono, hdiag_const⟩ := exists_diag_subseq pairFn
  let β : ℤ → G := fun m ↦ βSeq (diag m.natAbs) m
  have hβ_agree : ∀ (m : ℤ) (j : ℕ), m.natAbs ≤ j → βSeq (diag j) m = β m := fun m j hmj ↦ by
    have heq := hdiag_const m.natAbs j hmj
    rcases Int.natAbs_eq m with hm | hm
    · simpa only [← hm, β,
      pairFn] using congrArg (fun p : Ball m.natAbs × Ball m.natAbs ↦ p.1.1) heq
    · have hm' : -(m.natAbs : ℤ) = m := by omega
      simpa only [hm', β, pairFn] using congrArg (fun p : Ball m.natAbs × Ball m.natAbs ↦ p.2.1) heq
  refine ⟨β, hβSeq_zero (diag 0), fun i j ↦ ?_⟩
  let K : ℕ := max i.natAbs j.natAbs
  rw [← hβ_agree i K (le_max_left _ _), ← hβ_agree j K (le_max_right _ _)]
  exact hβSeq_dist (diag K) i j
    ((le_max_left i.natAbs j.natAbs).trans (hdiag_mono.id_le K))
    ((le_max_right i.natAbs j.natAbs).trans (hdiag_mono.id_le K))

private theorem gromovProduct_geodesicRay_le_of_seqPairLiminf_le (hS : IsFiniteSymmGenSet S)
    {δ : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {u : ℕ → G} (hu0 : u 0 = 1) (hud : ∀ m n, cayleyWordDist S (u m) (u n) = Nat.dist m n)
    {x : G} {C : ℝ} (hC : 0 ≤ C)
    (hlim : let _ := hS.wordMetricSpace
      Metric.seqPairLiminf (1 : G) (fun _ ↦ x) u ≤ ENNReal.ofReal C)
    {n : ℕ} (hn : cayleyWordLength S x ≤ n) :
    let _ := hS.wordMetricSpace
    Metric.gromovProduct (1 : G) x (u n) ≤ C + δ := by
  let _ : MetricSpace G := hS.wordMetricSpace
  have hδ_prod := (Metric.isGromovHyperbolicWith_iff.mp hδ).2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : Metric.seqPairLiminf (1 : G) (fun _ ↦ x) u < ENNReal.ofReal (C + ε) :=
    lt_of_le_of_lt hlim ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hex_m : ∃ m, n ≤ m ∧ Metric.gromovProduct (1 : G) x (u m) < C + ε := by
    by_contra hall; push Not at hall
    exact not_le_of_gt hlt (Metric.le_seqPairLiminf_of_exists
      ⟨n, fun _ _ m hm ↦ ENNReal.ofReal_le_ofReal (hall m hm)⟩)
  obtain ⟨m, hnm, hm_lt⟩ := hex_m
  have hgp_le_n : Metric.gromovProduct (1 : G) x (u n) ≤ (n : ℝ) := by
    have h1 := Metric.gromovProduct_le_dist_left (1 : G) x (u n)
    rw [hS.wordMetricSpace_dist, cayleyWordDist_one_left] at h1
    exact h1.trans (by exact_mod_cast hn)
  have htri := hδ_prod (1 : G) x (u n) (u m)
  rw [gromovProduct_geodesicRay_eq hS hu0 hud n m, min_eq_left hnm, min_eq_left hgp_le_n] at htri
  linarith

private theorem le_radius_of_visualDist_ge (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ a : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2) {x C ε : ℝ} (hε : 0 < ε)
    {ξ η : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    (hgp : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      ENNReal.ofReal (x - C) ≤ Metric.boundaryGromovProduct (1 : G) ξ η)
    (hd : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      @dist _ (Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ).toDist ξ η ≥ ε) :
    x ≤ max C (C + (-(Real.log ε) + 1) / a) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  by_contra hgt; push Not at hgt
  have hpos : 0 ≤ x - C := by linarith [le_max_left C (C + (-(Real.log ε) + 1) / a)]
  have hdiv : (-(Real.log ε) + 1) / a < x - C := by
    linarith [le_max_right C (C + (-(Real.log ε) + 1) / a)]
  have hlog : -a * (x - C) < Real.log ε := by linarith [(div_lt_iff₀ ha).mp hdiv]
  have h1 : Metric.visualDist (1 : G) a ξ η ≤ Real.exp (-a * (x - C)) := by
    calc Metric.visualDist (1 : G) a ξ η ≤ Metric.visualPremetric (1 : G) a ξ η :=
          Metric.visualDist_le_visualPremetric (1 : G) a ξ η
      _ ≤ Metric.expNegMulENNReal a (ENNReal.ofReal (x - C)) := by
          rw [Metric.visualPremetric_def]; exact Metric.expNegMulENNReal_anti ha.le hgp
      _ = Real.exp (-a * (x - C)) := by
          rw [Metric.expNegMulENNReal_eq_exp_of_ne_top a ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hpos]
  dsimp only at hd
  rw [Metric.dist_metricSpaceOfVisualDist] at hd
  have hexp : Real.exp (-a * (x - C)) < ε := by
    rw [← Real.exp_log hε]; exact Real.exp_lt_exp.mpr hlog
  linarith

/-- For an infinite word-hyperbolic group `(G, d_S)`, there exists a non-constant radial boundary
projection `π : G → ∂_∞ G` satisfying `(g | π(g))_1 ≥ |g|_S - 6δ`, regularity on `P_t(G, S)`, and
asymptotic `G`-equivariance with respect to the visual metric. -/
theorem exists_radialBoundaryProj_of_infinite [Infinite G] (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht : 0 < t) {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2) :
    let _ := hS.wordMetricSpace
    let _ := hG.isGromovHyperbolic hS
    let _ := @MulAction.instMulActionGromovBoundary G G _
      hS.wordMetricSpace.toPseudoMetricSpace _ hS.isIsometricSMul_wordMetricSpace
      (hG.isGromovHyperbolic hS) (1 : G)
    let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
    ∃ π : G → Metric.GromovBoundary (1 : G),
      (∀ g : G, ENNReal.ofReal ((cayleyWordLength S g : ℝ) - 6 * δ) ≤
        Metric.extGromovProduct (1 : G) (.inl 1 g) (.inr 1 (π g))) ∧
      @AbstractSimplicialComplex.IsRegularVertexMap G (Metric.GromovBoundary (1 : G))
        mVis.toPseudoMetricSpace (ripsComplex hS t ht) π ∧
      (∀ (h : G) (ε : ℝ), 0 < ε →
        {g : G | @dist _ mVis.toDist (h • π g) (π (h * g)) ≥ ε}.Finite) ∧
      (∃ g₁ g₂ : G, π g₁ ≠ π g₂) := by
  classical
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  let _ : IsIsometricSMul G G := hS.isIsometricSMul_wordMetricSpace
  let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  obtain ⟨β, hβ0, hβd⟩ := exists_biInfiniteGeodesic_of_infinite hS
  let uPos : ℕ → G := fun n ↦ β (n : ℤ)
  let uNeg : ℕ → G := fun n ↦ β (-(n : ℤ))
  have huPos0 : uPos 0 = 1 := by simp [uPos, hβ0]
  have huNeg0 : uNeg 0 = 1 := by simp [uNeg, hβ0]
  have huPosd : ∀ m n, cayleyWordDist S (uPos m) (uPos n) = Nat.dist m n := fun m n ↦ by
    dsimp only [uPos]; rw [hβd, Nat.dist]; omega
  have huNegd : ∀ m n, cayleyWordDist S (uNeg m) (uNeg n) = Nat.dist m n := fun m n ↦ by
    dsimp only [uNeg]; rw [hβd, Nat.dist]; omega
  have hraySeq : ∀ {u : ℕ → G}, u 0 = 1 →
      (∀ m n, cayleyWordDist S (u m) (u n) = Nat.dist m n) → Metric.IsGromovSeq (1 : G) u :=
    fun hu0 hud ↦ Metric.isGromovSeq_iff.mpr fun M ↦ ⟨⌈max M 0⌉₊, fun m hm n hn ↦ by
      rw [gromovProduct_geodesicRay_eq hS hu0 hud m n]
      have h1 : M ≤ (⌈max M 0⌉₊ : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
      have h2 : (⌈max M 0⌉₊ : ℝ) ≤ ((min m n : ℕ) : ℝ) := by exact_mod_cast le_min hm hn
      linarith⟩
  have huPosSeq := hraySeq huPos0 huPosd
  have huNegSeq := hraySeq huNeg0 huNegd
  let ξPos := Metric.GromovBoundary.mk uPos huPosSeq
  let ξNeg := Metric.GromovBoundary.mk uNeg huNegSeq
  have hlim_pos_neg : Metric.seqPairLiminf (1 : G) uPos uNeg = 0 := by
    have hgp : ∀ m n, Metric.gromovProduct (1 : G) (uPos m) (uNeg n) = 0 := fun m n ↦ by
      rw [Metric.gromovProduct_eq]; simp only [hS.wordMetricSpace_dist]
      have h1 : cayleyWordDist S 1 (uPos m) = m := by rw [← huPos0, huPosd 0 m, Nat.dist_zero_left]
      have h2 : cayleyWordDist S 1 (uNeg n) = n := by rw [← huNeg0, huNegd 0 n, Nat.dist_zero_left]
      have h3 : cayleyWordDist S (uPos m) (uNeg n) = m + n := by
        dsimp only [uPos, uNeg]; rw [hβd]; omega
      rw [h1, h2, h3]; push_cast; ring
    rw [Metric.seqPairLiminf_def]
    refine le_antisymm (iSup_le fun N ↦ iInf₂_le_of_le N le_rfl (iInf₂_le_of_le N le_rfl ?_))
      bot_le
    simp [hgp]
  have hbd_pos_neg : Metric.boundaryGromovProduct (1 : G) ξPos ξNeg ≤ ENNReal.ofReal (2 * δ) := by
    simpa only [hlim_pos_neg, zero_add] using
      Metric.boundaryGromovProduct_le_seqPairLiminf_add hδ huPosSeq huNegSeq
  have hmin_lim : ∀ g : G,
      Metric.seqPairLiminf (1 : G) (fun _ ↦ g⁻¹) uPos ≤ ENNReal.ofReal δ ∨
      Metric.seqPairLiminf (1 : G) (fun _ ↦ g⁻¹) uNeg ≤ ENNReal.ofReal δ := fun g ↦ by
    have h := Metric.min_seqPairLiminf_le hδ (1 : G) uPos (fun _ ↦ g⁻¹) uNeg
    rw [hlim_pos_neg, zero_add, Metric.seqPairLiminf_comm (1 : G) uPos (fun _ ↦ g⁻¹)] at h
    exact min_le_iff.mp h
  let π : G → Metric.GromovBoundary (1 : G) := fun g ↦
    if Metric.seqPairLiminf (1 : G) (fun _ ↦ g⁻¹) uPos ≤ ENNReal.ofReal δ then
      g • ξPos
    else
      g • ξNeg
  have hradial : ∀ g : G, ENNReal.ofReal ((cayleyWordLength S g : ℝ) - 6 * δ) ≤
      Metric.extGromovProduct (1 : G) (.inl 1 g) (.inr 1 (π g)) := by
    intro g
    have hstep : ∀ {u : ℕ → G} (hu0 : u 0 = 1)
        (hud : ∀ m n, cayleyWordDist S (u m) (u n) = Nat.dist m n)
        (huseq : Metric.IsGromovSeq (1 : G) u),
        Metric.seqPairLiminf (1 : G) (fun _ ↦ g⁻¹) u ≤ ENNReal.ofReal δ →
        ENNReal.ofReal ((cayleyWordLength S g : ℝ) - 6 * δ) ≤
          Metric.extGromovProduct (1 : G) (.inl 1 g)
            (.inr 1 (g • Metric.GromovBoundary.mk u huseq)) := by
      intro u hu0 hud huseq hlim
      rw [MulAction.smul_gromovBoundary_mk]
      refine le_trans ?_ (Metric.seqPairLiminf_le_extGromovProduct
        ((Metric.GromovCompactification.isRep_inl_iff g _).mpr rfl)
        ((Metric.GromovCompactification.isRep_inr_iff _ _).mpr
          ⟨MulAction.isGromovSeq_smul g huseq, rfl⟩))
      refine Metric.le_seqPairLiminf_of_exists ⟨cayleyWordLength S g, fun _ _ n hn ↦ ?_⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have hup := gromovProduct_geodesicRay_le_of_seqPairLiminf_le hS hδ hu0 hud hδ0 hlim
        (hS.cayleyWordLength_inv g ▸ hn)
      have hcomp := gromovProduct_mul_add_gromovProduct_inv hS g (u n)
      change (cayleyWordLength S g : ℝ) - 6 * δ ≤ Metric.gromovProduct (1 : G) g (g * u n)
      linarith
    dsimp only [π]
    by_cases hpos : Metric.seqPairLiminf (1 : G) (fun _ ↦ g⁻¹) uPos ≤ ENNReal.ofReal δ
    · rw [ite_eq_left hpos]; exact hstep huPos0 huPosd huPosSeq hpos
    · rw [ite_eq_right hpos]; exact hstep huNeg0 huNegd huNegSeq ((hmin_lim g).resolve_left hpos)
  refine ⟨π, hradial, ?_, ?_, ?_⟩
  · -- Regularity on `ripsComplex hS t ht`
    rw [@AbstractSimplicialComplex.isRegularVertexMap_iff G (Metric.GromovBoundary (1 : G))
      mVis.toPseudoMetricSpace]
    intro ε hε
    let R : ℝ := max (t + 10 * δ) (t + 10 * δ + (-(Real.log ε) + 1) / a)
    refine ((hS.finite_closedBall_wordMetricSpace (1 : G) (R +
      t)).toFinset.powerset.finite_toSet).subset
      fun s ⟨hsFace, hsNot⟩ ↦ ?_
    push Not at hsNot
    obtain ⟨u, hu, v, hv, huv_dist⟩ := hsNot
    have hsMem : s ∈ ripsComplex hS t ht := hsFace
    have huv_word : (cayleyWordDist S u v : ℝ) < t :=
      ((mem_ripsComplex_iff hS).mp hsMem).2 u hu v hv
    have htri_uv : (cayleyWordLength S u : ℝ) ≤ (cayleyWordLength S v : ℝ) + t := by
      have htri := dist_triangle (1 : G) v u
      rw [hS.wordMetricSpace_dist, hS.wordMetricSpace_dist, hS.wordMetricSpace_dist,
        cayleyWordDist_one_left, cayleyWordDist_one_left, hS.cayleyWordDist_comm] at htri
      linarith
    have hgp_πu_v : ENNReal.ofReal ((cayleyWordLength S u : ℝ) - t - 8 * δ) ≤
        Metric.extGromovProduct (1 : G) (.inr 1 (π u)) (.inl 1 v) := by
      have hgp_uv : (cayleyWordLength S u : ℝ) - t ≤ Metric.gromovProduct (1 : G) u v := by
        rw [Metric.gromovProduct_eq]; simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left]
        linarith
      have h1 : ENNReal.ofReal ((cayleyWordLength S u : ℝ) - t - 6 * δ) ≤
          Metric.extGromovProduct (1 : G) (.inr 1 (π u)) (.inl 1 u) := by
        rw [Metric.extGromovProduct_comm]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (hradial u)
      have h2 : ENNReal.ofReal ((cayleyWordLength S u : ℝ) - t - 6 * δ) ≤
          Metric.extGromovProduct (1 : G) (.inl 1 u) (.inl 1 v) := by
        rw [Metric.extGromovProduct_inl_inl]; exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
        (ofReal_sub_le_extGromovProduct_trans hS hG hδ h1 h2)
    have hgp_πu_πv : ENNReal.ofReal ((cayleyWordLength S u : ℝ) - (t + 10 * δ)) ≤
        Metric.boundaryGromovProduct (1 : G) (π u) (π v) := by
      rw [← Metric.extGromovProduct_inr_inr]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
        (ofReal_sub_le_extGromovProduct_trans hS hG hδ hgp_πu_v
          ((ENNReal.ofReal_le_ofReal (by linarith)).trans (hradial v)))
    have hu_le_R := le_radius_of_visualDist_ge hS hG hδ ha haδ hε hgp_πu_πv huv_dist
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro w hw; rw [Set.Finite.mem_toFinset]; change dist w (1 : G) ≤ R + t
    have hwu : dist w u < t := by
      rw [hS.wordMetricSpace_dist]; exact ((mem_ripsComplex_iff hS).mp hsMem).2 w hw u hu
    have hu1 : dist u (1 : G) ≤ R := by
      rw [dist_comm, hS.wordMetricSpace_dist, cayleyWordDist_one_left]; exact hu_le_R
    linarith [dist_triangle w u (1 : G)]
  · -- Asymptotic equivariance
    intro h ε hε
    let Lh : ℝ := (cayleyWordLength S h : ℝ)
    let R : ℝ := max (Lh + 8 * δ) (Lh + 8 * δ + (-(Real.log ε) + 1) / a)
    refine (hS.finite_closedBall_wordMetricSpace (1 : G) R).subset fun g hg ↦ ?_
    change @dist _ mVis.toDist (h • π g) (π (h * g)) ≥ ε at hg
    have hgp1 : ENNReal.ofReal ((cayleyWordLength S g : ℝ) - 6 * δ - Lh) ≤
        Metric.extGromovProduct (1 : G) (.inr 1 (h • π g)) (.inl 1 (h * g)) := by
      have hsmul := MulAction.extGromovProduct_le_smul (1 : G) h (.inl 1 g) (.inr 1 (π g))
      rw [MulAction.smul_inl, MulAction.smul_inr] at hsmul
      have hdist_h : dist (1 : G) (h • (1 : G)) = Lh := by
        change (cayleyWordDist S 1 (h * 1) : ℝ) = Lh; rw [mul_one, cayleyWordDist_one_left]
      rw [hdist_h] at hsmul
      have hsub := ofReal_sub_le_of_le_add (Nat.cast_nonneg _) ((hradial g).trans hsmul)
      rwa [Metric.extGromovProduct_comm] at hsub
    have htri_hg : (cayleyWordLength S g : ℝ) - Lh ≤ (cayleyWordLength S (h * g) : ℝ) := by
      have htri := dist_triangle (1 : G) h⁻¹ g
      simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left, hS.cayleyWordLength_inv] at htri
      have hd : cayleyWordDist S h⁻¹ g = cayleyWordLength S (h * g) := by
        rw [← cayleyWordDist_mul_left S h h⁻¹ g, mul_inv_cancel, cayleyWordDist_one_left]
      rw [hd] at htri; linarith
    have hgp_bd : ENNReal.ofReal ((cayleyWordLength S g : ℝ) - (Lh + 8 * δ)) ≤
        Metric.boundaryGromovProduct (1 : G) (h • π g) (π (h * g)) := by
      rw [← Metric.extGromovProduct_inr_inr]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
        (ofReal_sub_le_extGromovProduct_trans hS hG hδ hgp1
          ((ENNReal.ofReal_le_ofReal (by linarith)).trans (hradial (h * g))))
    change dist g (1 : G) ≤ R
    rw [dist_comm, hS.wordMetricSpace_dist, cayleyWordDist_one_left]
    exact le_radius_of_visualDist_ge hS hG hδ ha haδ hε hgp_bd hg
  · -- Non-constancy
    let n : ℕ := ⌊12 * δ⌋₊ + 2
    have hn_gt : 12 * δ + 1 < (n : ℝ) := by
      dsimp only [n]; push_cast; linarith [Nat.lt_floor_add_one (12 * δ)]
    refine ⟨uPos n, uNeg n, fun heq ↦ ?_⟩
    have hlen_pos : cayleyWordLength S (uPos n) = n := by
      rw [← cayleyWordDist_one_left, ← huPos0, huPosd 0 n, Nat.dist_zero_left]
    have hlen_neg : cayleyWordLength S (uNeg n) = n := by
      rw [← cayleyWordDist_one_left, ← huNeg0, huNegd 0 n, Nat.dist_zero_left]
    have h1 : ENNReal.ofReal ((n : ℝ) - 8 * δ) ≤
        Metric.boundaryGromovProduct (1 : G) ξPos (π (uPos n)) := by
      rw [← Metric.extGromovProduct_inr_inr]
      have ha1 : ENNReal.ofReal ((n : ℝ) - 6 * δ) ≤
          Metric.extGromovProduct (1 : G) (.inr 1 ξPos) (.inl 1 (uPos n)) := by
        rw [Metric.extGromovProduct_comm]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
          (extGromovProduct_geodesicRay_ge hS hG huPos0 huPosd huPosSeq n)
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
        (ofReal_sub_le_extGromovProduct_trans hS hG hδ ha1
          (by simpa only [hlen_pos] using hradial (uPos n)))
    have h2 : ENNReal.ofReal ((n : ℝ) - 8 * δ) ≤
        Metric.boundaryGromovProduct (1 : G) (π (uNeg n)) ξNeg := by
      rw [← Metric.extGromovProduct_inr_inr]
      have hb1 : ENNReal.ofReal ((n : ℝ) - 6 * δ) ≤
          Metric.extGromovProduct (1 : G) (.inr 1 (π (uNeg n))) (.inl 1 (uNeg n)) := by
        rw [Metric.extGromovProduct_comm]; simpa only [hlen_neg] using hradial (uNeg n)
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
        (ofReal_sub_le_extGromovProduct_trans hS hG hδ hb1
          ((ENNReal.ofReal_le_ofReal (by linarith)).trans
            (extGromovProduct_geodesicRay_ge hS hG huNeg0 huNegd huNegSeq n)))
    rw [← heq] at h2
    have h3 : ENNReal.ofReal ((n : ℝ) - 10 * δ) ≤ ENNReal.ofReal (2 * δ) :=
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans
        (ofReal_sub_le_of_le_add (by linarith : 0 ≤ 2 * δ)
          ((le_min h1 h2).trans
            (Metric.min_boundaryGromovProduct_le hδ (1 : G) ξPos (π (uPos n)) ξNeg)))).trans
        hbd_pos_neg
    linarith [(ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h3]

end BiInfiniteAndProjection

/-! ### 3. Closed-Ball Acyclicity of `P_t(G, S)` -/

section RipsBallAcyclicity

private theorem sameContiguityClass_comp_right {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {M : PreAbstractSimplicialComplex γ}
    {f g : PreAbstractSimplicialComplex.SimplicialMap L M}
    (h : PreAbstractSimplicialComplex.SameContiguityClass f g)
    (φ : PreAbstractSimplicialComplex.SimplicialMap K L) :
    PreAbstractSimplicialComplex.SameContiguityClass (f.comp φ) (g.comp φ) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine ih.tail fun σ hσ ↦ ?_
    have hφ : φ.toFun = ⇑φ := rfl
    simpa only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Finset.image_image, hφ] using
      hbc (φ.map_face' hσ)

private theorem orderedChain_diff_mem_range_of_sameContiguityClass
    {α β : Type u} [LinearOrder α] [LinearOrder β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (R : Type v) [Ring R]
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : PreAbstractSimplicialComplex.SameContiguityClass f g) :
    (∀ z : TauCeti.OrderedSimplicialChain K R 0,
      TauCeti.OrderedSimplicialChain.map R g 0 z -
        TauCeti.OrderedSimplicialChain.map R f 0 z ∈
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R 0)) ∧
    (∀ (m : ℕ) (z : TauCeti.OrderedSimplicialChain K R (m + 1)),
      TauCeti.OrderedSimplicialChain.boundary R m z = 0 →
      TauCeti.OrderedSimplicialChain.map R g (m + 1) z -
        TauCeti.OrderedSimplicialChain.map R f (m + 1) z ∈
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R (m + 1))) := by
  induction hfg with
  | refl =>
    exact ⟨fun z ↦ by rw [sub_self]; exact Submodule.zero_mem _,
      fun _ z _ ↦ by rw [sub_self]; exact Submodule.zero_mem _⟩
  | @tail b c _ hbc ih =>
    refine ⟨fun z ↦ ?_, fun m z hz ↦ ?_⟩
    · have h2 : TauCeti.OrderedSimplicialChain.map R c 0 z -
          TauCeti.OrderedSimplicialChain.map R b 0 z ∈
            LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R 0) :=
        ⟨prism R b c 0 z, LinearMap.congr_fun (boundary_comp_prism_zero (R := R) hbc) z⟩
      have heq : TauCeti.OrderedSimplicialChain.map R c 0 z -
          TauCeti.OrderedSimplicialChain.map R f 0 z =
        (TauCeti.OrderedSimplicialChain.map R c 0 z -
          TauCeti.OrderedSimplicialChain.map R b 0 z) +
        (TauCeti.OrderedSimplicialChain.map R b 0 z -
          TauCeti.OrderedSimplicialChain.map R f 0 z) := by abel
      rw [heq]; exact Submodule.add_mem _ h2 (ih.1 z)
    · have h2 : TauCeti.OrderedSimplicialChain.map R c (m + 1) z -
          TauCeti.OrderedSimplicialChain.map R b (m + 1) z ∈
            LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R (m + 1)) := by
        refine ⟨prism R b c (m + 1) z, ?_⟩
        have hid := LinearMap.congr_fun
          (boundary_comp_prism_add_prism_comp_boundary (R := R) hbc m) z
        simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, hz,
          map_zero, add_zero] using hid
      have heq : TauCeti.OrderedSimplicialChain.map R c (m + 1) z -
          TauCeti.OrderedSimplicialChain.map R f (m + 1) z =
        (TauCeti.OrderedSimplicialChain.map R c (m + 1) z -
          TauCeti.OrderedSimplicialChain.map R b (m + 1) z) +
        (TauCeti.OrderedSimplicialChain.map R b (m + 1) z -
          TauCeti.OrderedSimplicialChain.map R f (m + 1) z) := by abel
      rw [heq]; exact Submodule.add_mem _ h2 (ih.2 m z hz)

private theorem orderedChain_diff_mem_range_of_sameContiguityClass_cast
    {α β : Type u} [LinearOrder α] [LinearOrder β] {dβ : DecidableEq β}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (R : Type v) [Ring R]
    {f g : @PreAbstractSimplicialComplex.SimplicialMap α β dβ
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    {f' g' : @PreAbstractSimplicialComplex.SimplicialMap α β LinearOrder.toDecidableEq
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hf : ∀ x, f x = f' x) (hg : ∀ x, g x = g' x)
    (hfg : @PreAbstractSimplicialComplex.SameContiguityClass α β dβ
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex f g) :
    (∀ z : TauCeti.OrderedSimplicialChain K R 0,
      TauCeti.OrderedSimplicialChain.map R g' 0 z -
        TauCeti.OrderedSimplicialChain.map R f' 0 z ∈
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R 0)) ∧
    (∀ (m : ℕ) (z : TauCeti.OrderedSimplicialChain K R (m + 1)),
      TauCeti.OrderedSimplicialChain.boundary R m z = 0 →
      TauCeti.OrderedSimplicialChain.map R g' (m + 1) z -
        TauCeti.OrderedSimplicialChain.map R f' (m + 1) z ∈
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R (m + 1))) := by
  cases Subsingleton.elim dβ LinearOrder.toDecidableEq
  have hfeq : f = f' := DFunLike.ext _ _ hf
  have hgeq : g = g' := DFunLike.ext _ _ hg
  subst hfeq; subst hgeq
  exact orderedChain_diff_mem_range_of_sameContiguityClass R hfg

private noncomputable def ripsBallFinsetComplex (hS : IsFiniteSymmGenSet S) (t : ℝ)
    (ht : 0 < t) (F : Finset G) : AbstractSimplicialComplex ↥F :=
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  vietorisRipsComplex ↥F t ht

private noncomputable def ripsBallFinsetIncl [DecidableEq G] (hS : IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (M : ℕ) (F : Finset G)
    (hFM : ∀ v ∈ F, cayleyWordLength S v ≤ M) :
    PreAbstractSimplicialComplex.SimplicialMap
      (ripsBallFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
      (ripsClosedBallSubcomplex hS t ht M).toPreAbstractSimplicialComplex where
  toFun x := ⟨x.1, hFM x.1 x.2⟩
  map_face' σ hσ := by
    let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
    change Finset.image _ σ ∈ vietorisRipsComplex { g : G // cayleyWordLength S g ≤ M } t ht
    rw [mem_vietorisRipsComplex_iff]
    change σ ∈ vietorisRipsComplex ↥F t ht at hσ; rw [mem_vietorisRipsComplex_iff] at hσ
    refine ⟨hσ.1.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    simpa [Subtype.dist_eq, hS.wordMetricSpace_dist] using hσ.2 x₀ hx₀ y₀ hy₀

private theorem ripsBallFinsetIncl_sameContiguityClass_const [DecidableEq G]
    (hS : IsFiniteSymmGenSet S) {δ t : ℝ} (ht : 0 < t)
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (M M' : ℕ) (hM'M : M' ≤ M) (F : Finset G)
    (h1F : (1 : G) ∈ F) (hMF : ∀ v ∈ F, cayleyWordLength S v ≤ M') :
    let v1 : { g : G // cayleyWordLength S g ≤ M } := ⟨1, by simp⟩
    PreAbstractSimplicialComplex.SameContiguityClass
      (ripsBallFinsetIncl hS t ht M F (fun v hv ↦ (hMF v hv).trans hM'M))
      (PreAbstractSimplicialComplex.SimplicialMap.const
        (ripsBallFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
        (ripsClosedBallSubcomplex hS t ht M).toPreAbstractSimplicialComplex v1
        ((ripsClosedBallSubcomplex hS t ht M).singleton_mem v1)) := by
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  let v1 : { g : G // cayleyWordLength S g ≤ M } := ⟨1, by simp⟩
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  have h4pt := (Metric.isGromovHyperbolicWith_iff_four_point.mp hδ).2
  let k : ℕ := ⌊2 * δ⌋₊ + 1
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_gt_2δ : 2 * δ < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one (2 * δ)
  have hk_le_2δ1 : (k : ℝ) ≤ 2 * δ + 1 := by
    dsimp only [k]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * δ)]
  revert hM'M F h1F hMF
  induction M' using Nat.strong_induction_on with
  | ind M' ihM =>
    intro hM'M
    by_cases hMk : M' < k
    · intro F _ hMF
      refine Relation.ReflTransGen.single fun σ hσ ↦ ?_
      have hσ' := (ripsBallFinsetIncl hS t ht M F (fun v hv ↦ (hMF v hv).trans hM'M)).map_face' hσ
      change _ ∈ vietorisRipsComplex { g : G // cayleyWordLength S g ≤ M } t ht at hσ' ⊢
      rw [mem_vietorisRipsComplex_iff] at hσ' ⊢
      refine ⟨hσ'.1.mono Finset.subset_union_left, fun x hx y hy ↦ ?_⟩
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact hσ'.2 x hx y hy
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
        change (cayleyWordDist S u.1 1 : ℝ) < t
        rw [hS.cayleyWordDist_comm, cayleyWordDist_one_left]
        linarith [show (cayleyWordLength S u.1 : ℝ) < (k : ℝ) by
          exact_mod_cast Nat.lt_of_le_of_lt (hMF u.1 u.2) hMk]
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
        change (cayleyWordDist S 1 u.1 : ℝ) < t; rw [cayleyWordDist_one_left]
        linarith [show (cayleyWordLength S u.1 : ℝ) < (k : ℝ) by
          exact_mod_cast Nat.lt_of_le_of_lt (hMF u.1 u.2) hMk]
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
        change (cayleyWordDist S 1 1 : ℝ) < t; rw [cayleyWordDist_self, Nat.cast_zero]; exact ht
    · push Not at hMk
      suffices hcard : ∀ (c : ℕ) (F : Finset G) (h1F : (1 : G) ∈ F)
          (hMF : ∀ v ∈ F, cayleyWordLength S v ≤ M'),
          (F.filter (fun v ↦ cayleyWordLength S v = M')).card = c →
          PreAbstractSimplicialComplex.SameContiguityClass
            (ripsBallFinsetIncl hS t ht M F (fun v hv ↦ (hMF v hv).trans hM'M))
            (PreAbstractSimplicialComplex.SimplicialMap.const
              (ripsBallFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
              (ripsClosedBallSubcomplex hS t ht M).toPreAbstractSimplicialComplex v1
              ((ripsClosedBallSubcomplex hS t ht M).singleton_mem v1)) by
        intro F h1F hMF; exact hcard _ F h1F hMF rfl
      intro c; induction c with
      | zero =>
        intro F h1F hMF hcard0
        refine ihM (M' - 1) (by omega) (by omega) F h1F fun v hv ↦ ?_
        have hne : cayleyWordLength S v ≠ M' := fun heq ↦ by
          have hmem : v ∈ F.filter (fun u ↦ cayleyWordLength S u = M') :=
            Finset.mem_filter.mpr ⟨hv, heq⟩
          rw [Finset.card_eq_zero.mp hcard0] at hmem; exact Finset.notMem_empty v hmem
        have := hMF v hv; omega
      | succ c' ihc =>
        intro F h1F hMF hcard
        obtain ⟨v₀, hv₀_mem⟩ := Finset.card_pos.mp (by omega :
          0 < (F.filter (fun v ↦ cayleyWordLength S v = M')).card)
        have hv₀F : v₀ ∈ F := (Finset.mem_filter.mp hv₀_mem).1
        have hv₀M : cayleyWordLength S v₀ = M' := (Finset.mem_filter.mp hv₀_mem).2
        have hv₀_ne_1 : v₀ ≠ 1 := fun h1 ↦ by rw [h1, cayleyWordLength_one] at hv₀M; omega
        obtain ⟨γ, hγ0, hγend, hγd⟩ := exists_geodesicSegment_wordDist hS v₀
        let w₀ : G := γ (M' - k)
        have hw₀_len : cayleyWordLength S w₀ = M' - k := by
          have h1 := hγd 0 (M' - k) (Nat.zero_le _) (by omega)
          rwa [hγ0, cayleyWordDist_one_left, Nat.dist_zero_left] at h1
        have hw₀_v₀ : (cayleyWordDist S w₀ v₀ : ℝ) = (k : ℝ) := by
          have h2 := hγd (M' - k) (cayleyWordLength S v₀) (by omega) le_rfl
          rw [hγend, Nat.dist_eq_sub_of_le (by omega), hv₀M,
            show M' - (M' - k) = k by omega] at h2
          exact_mod_cast h2
        have hdom : ∀ u ∈ F, (cayleyWordDist S u v₀ : ℝ) < t →
            (cayleyWordDist S u w₀ : ℝ) < t := fun u huF huv₀ ↦ by
          have h4 := h4pt u w₀ 1 v₀
          simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left] at h4
          rw [hS.cayleyWordDist_comm u 1, hS.cayleyWordDist_comm w₀ 1,
            cayleyWordDist_one_left, cayleyWordDist_one_left, hv₀M, hw₀_len, hw₀_v₀,
            Nat.cast_sub hMk] at h4
          have huM : (cayleyWordLength S u : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hMF u huF
          by_cases hmx : (cayleyWordLength S u : ℝ) + (k : ℝ) ≤
              (cayleyWordDist S u v₀ : ℝ) + ((M' : ℝ) - (k : ℝ))
          · rw [max_eq_right hmx] at h4; linarith
          · push Not at hmx; rw [max_eq_left hmx.le] at h4; linarith
        let F' : Finset G := insert w₀ (F.erase v₀)
        have h1F' : (1 : G) ∈ F' :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv₀_ne_1.symm, h1F⟩)
        have hMF' : ∀ v ∈ F', cayleyWordLength S v ≤ M' := fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hv
          · omega
          · exact hMF v (Finset.mem_of_mem_erase hv)
        have hcard' : (F'.filter (fun v ↦ cayleyWordLength S v = M')).card = c' := by
          have hfilt : F'.filter (fun v ↦ cayleyWordLength S v = M') =
              (F.filter (fun v ↦ cayleyWordLength S v = M')).erase v₀ := by
            ext v; simp only [F', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hne, hvF⟩, hvM⟩
              · omega
              · exact ⟨hne, hvF, hvM⟩
            · rintro ⟨hne, hvF, hvM⟩
              exact ⟨Or.inr ⟨hne, hvF⟩, hvM⟩
          rw [hfilt, Finset.card_erase_of_mem hv₀_mem, hcard]; rfl
        let φFun : ↥F → ↥F' := fun x ↦
          if hx : x.1 = v₀ then ⟨w₀, Finset.mem_insert_self w₀ _⟩
          else ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx, x.2⟩)⟩
        have hcross : ∀ (x y : ↥F), (cayleyWordDist S x.1 y.1 : ℝ) < t →
            (cayleyWordDist S x.1 (φFun y).1 : ℝ) < t := fun x y hxy ↦ by
          dsimp only [φFun]; by_cases hyv : y.1 = v₀
          · rw [dite_eq_left hyv]; exact hdom x.1 x.2 (hyv ▸ hxy)
          · rw [dite_eq_right hyv]; exact hxy
        let φ : PreAbstractSimplicialComplex.SimplicialMap
            (ripsBallFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
            (ripsBallFinsetComplex hS t ht F').toPreAbstractSimplicialComplex :=
          { toFun := φFun
            map_face' := fun σ hσ ↦ by
              change σ.image φFun ∈ vietorisRipsComplex ↥F' t ht
              rw [mem_vietorisRipsComplex_iff]
              change σ ∈ vietorisRipsComplex ↥F t ht at hσ; rw [mem_vietorisRipsComplex_iff] at hσ
              refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
              simp only [Subtype.dist_eq, hS.wordMetricSpace_dist]
              have hxy : (cayleyWordDist S x.1 y.1 : ℝ) < t := by
                simpa [Subtype.dist_eq, hS.wordMetricSpace_dist] using hσ.2 x hx y hy
              dsimp only [φFun]
              by_cases hxv : x.1 = v₀ <;> by_cases hyv : y.1 = v₀
              · simp [hxv, hyv, cayleyWordDist_self, ht]
              · rw [dite_eq_left hxv, dite_eq_right hyv, hS.cayleyWordDist_comm]
                exact hdom y.1 y.2 (by rw [hS.cayleyWordDist_comm, ← hxv]; exact hxy)
              · rw [dite_eq_right hxv, dite_eq_left hyv]; exact hdom x.1 x.2 (hyv ▸ hxy)
              · rw [dite_eq_right hxv, dite_eq_right hyv]; exact hxy }
        have hstep : PreAbstractSimplicialComplex.AreContiguous
            (ripsBallFinsetIncl hS t ht M F (fun v hv ↦ (hMF v hv).trans hM'M))
            ((ripsBallFinsetIncl hS t ht M F' (fun v hv ↦ (hMF' v hv).trans hM'M)).comp φ) := by
          intro σ hσ
          have hσF := (ripsBallFinsetIncl hS t ht M F
            (fun v hv ↦ (hMF v hv).trans hM'M)).map_face' hσ
          have hσF' := ((ripsBallFinsetIncl hS t ht M F'
            (fun v hv ↦ (hMF' v hv).trans hM'M)).comp φ).map_face' hσ
          change _ ∈ vietorisRipsComplex { g : G // cayleyWordLength S g ≤ M } t ht at hσF hσF' ⊢
          rw [mem_vietorisRipsComplex_iff] at hσF hσF' ⊢
          change σ ∈ vietorisRipsComplex ↥F t ht at hσ; rw [mem_vietorisRipsComplex_iff] at hσ
          refine ⟨hσF.1.mono Finset.subset_union_left, fun a ha b hb ↦ ?_⟩
          rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
          · exact hσF.2 a ha b hb
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
              ripsBallFinsetIncl, PreAbstractSimplicialComplex.SimplicialMap.coe_mk,
              Subtype.dist_eq, hS.wordMetricSpace_dist]
            exact hcross x y (by simpa [Subtype.dist_eq,
              hS.wordMetricSpace_dist] using hσ.2 x hx y hy)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
              ripsBallFinsetIncl, PreAbstractSimplicialComplex.SimplicialMap.coe_mk,
              Subtype.dist_eq, hS.wordMetricSpace_dist]
            rw [hS.cayleyWordDist_comm]
            exact hcross y x (by simpa [Subtype.dist_eq,
              hS.wordMetricSpace_dist] using hσ.2 y hy x hx)
          · exact hσF'.2 a ha b hb
        have hih := sameContiguityClass_comp_right (ihc F' h1F' hMF' hcard') φ
        have hconst_eq : (PreAbstractSimplicialComplex.SimplicialMap.const
            (ripsBallFinsetComplex hS t ht F').toPreAbstractSimplicialComplex
            (ripsClosedBallSubcomplex hS t ht M).toPreAbstractSimplicialComplex v1
            ((ripsClosedBallSubcomplex hS t ht M).singleton_mem v1)).comp φ =
          PreAbstractSimplicialComplex.SimplicialMap.const
            (ripsBallFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
            (ripsClosedBallSubcomplex hS t ht M).toPreAbstractSimplicialComplex v1
            ((ripsClosedBallSubcomplex hS t ht M).singleton_mem v1) :=
          DFunLike.ext _ _ fun _ ↦ by
            simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
              PreAbstractSimplicialComplex.SimplicialMap.const_apply]
        rw [hconst_eq] at hih
        exact (Relation.ReflTransGen.single hstep).trans hih

/-- Every reduced finite oriented `p`-cycle in `ripsClosedBallSubcomplex hS t ht M` at scale
`t > 4δ + 4` bounds a finite `(p + 1)`-chain inside the same closed-ball subcomplex. -/
theorem exists_ripsClosedBall_boundary_of_reducedCycle (hS : IsFiniteSymmGenSet S)
    {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (R : Type v) [Ring R] (M p : ℕ)
    (z : (ripsClosedBallSubcomplex hS t ht M).FiniteOrientedChain R p)
    (hz : z ∈ (ripsClosedBallSubcomplex hS t ht M).reducedFiniteOrientedCycles R p) :
    ∃ b : (ripsClosedBallSubcomplex hS t ht M).FiniteOrientedChain R (p + 1),
      (ripsClosedBallSubcomplex hS t ht M).finiteOrientedBoundary R p b = z := by
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  let KB := ripsClosedBallSubcomplex hS t ht M
  let _ : LinearOrder G := PreAbstractSimplicialComplex.wellOrderLinearOrder G
  let _ : LinearOrder { g : G // cayleyWordLength S g ≤ M } := Subtype.instLinearOrder _
  let F : Finset G := (hS.finite_closedBall_wordMetricSpace (1 : G) M).toFinset
  have hmemF : ∀ g : G, g ∈ F ↔ cayleyWordLength S g ≤ M := fun g ↦ by
    rw [Set.Finite.mem_toFinset]
    change @dist G hS.wordMetricSpace.toDist g 1 ≤ (M : ℝ) ↔ _
    rw [hS.wordMetricSpace_dist, hS.cayleyWordDist_comm, cayleyWordDist_one_left]
    exact Nat.cast_le
  have hFM : ∀ v ∈ F, cayleyWordLength S v ≤ M := fun v hv ↦ (hmemF v).mp hv
  let v1 : { g : G // cayleyWordLength S g ≤ M } := ⟨1, by simp⟩
  let e : PreAbstractSimplicialComplex.SimplicialMap KB.toPreAbstractSimplicialComplex
      (ripsBallFinsetComplex hS t ht F).toPreAbstractSimplicialComplex :=
    { toFun := fun x ↦ ⟨x.1, (hmemF x.1).mpr x.2⟩
      map_face' := fun σ hσ ↦ by
        change σ.image _ ∈ vietorisRipsComplex ↥F t ht; rw [mem_vietorisRipsComplex_iff]
        change σ ∈ vietorisRipsComplex { g : G // cayleyWordLength S g ≤ M } t ht at hσ
        rw [mem_vietorisRipsComplex_iff] at hσ
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb; exact hσ.2 x hx y hy }
  have hcont0 := sameContiguityClass_comp_right
    (ripsBallFinsetIncl_sameContiguityClass_const hS ht hδ ht_scale M M le_rfl F
      ((hmemF 1).mpr (by simp)) hFM) e
  let cMap' := @PreAbstractSimplicialComplex.SimplicialMap.const _ _ LinearOrder.toDecidableEq
    KB.toPreAbstractSimplicialComplex KB.toPreAbstractSimplicialComplex v1 (KB.singleton_mem v1)
  let idMap := @PreAbstractSimplicialComplex.SimplicialMap.id _ LinearOrder.toDecidableEq
    KB.toPreAbstractSimplicialComplex
  have hdiff := orderedChain_diff_mem_range_of_sameContiguityClass_cast R
    (f' := idMap) (g' := cMap')
    (fun _ ↦ by
      simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.coe_id, id_eq, ripsBallFinsetIncl,
        PreAbstractSimplicialComplex.SimplicialMap.coe_mk, e, idMap])
    (fun _ ↦ by
      simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.const_apply, cMap']; rfl)
    hcont0
  let zOrd := finiteOrientedChainEquivOrdered KB R p z
  have hmap_id : ∀ (q : ℕ) (u : TauCeti.OrderedSimplicialChain KB R q),
      TauCeti.OrderedSimplicialChain.map R idMap q u = u := by
    intro q u; induction u using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | single d r =>
      rw [TauCeti.OrderedSimplicialChain.map_single]
      have hve : idMap ∘ RealizationCell.vertexEmbedding d =
          RealizationCell.vertexEmbedding d := funext fun i ↦ by
        simp only [Function.comp_apply, idMap, PreAbstractSimplicialComplex.SimplicialMap.coe_id,
          id_eq]
      rw [hve, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, Finsupp.smul_single,
        smul_eq_mul, mul_one]
  cases p with
  | zero =>
    have haug0 : Finsupp.linearCombination R (fun _ ↦ (1 : R)) zOrd = 0 := by
      rw [← finiteOrientedAugmentation_eq_ordered]; exact hz
    have hconst_map : TauCeti.OrderedSimplicialChain.map R cMap' 0 zOrd = 0 := by
      let v1Cell : KB.RealizationCell 0 := ⟨⟨{v1}, KB.singleton_mem v1⟩, by simp⟩
      have hcell1 : ∀ d : KB.RealizationCell 0, ∀ r : R,
          TauCeti.OrderedSimplicialChain.map R cMap' 0 (Finsupp.single d r) =
            Finsupp.single v1Cell r := fun d r ↦ by
        rw [TauCeti.OrderedSimplicialChain.map_single]
        have hve : cMap' ∘ RealizationCell.vertexEmbedding d =
            RealizationCell.vertexEmbedding v1Cell := funext fun i ↦ by
          simp only [Function.comp_apply, cMap',
            PreAbstractSimplicialComplex.SimplicialMap.const_apply]
          exact (Finset.mem_singleton.mp (RealizationCell.vertexEmbedding_mem v1Cell i)).symm
        rw [hve, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      have hzOrd_sum : TauCeti.OrderedSimplicialChain.map R cMap' 0 zOrd =
          Finsupp.single v1Cell (∑ c ∈ zOrd.support, zOrd c) := by
        conv_lhs => rw [← Finsupp.sum_single zOrd]
        rw [Finsupp.sum, map_sum]; simp_rw [hcell1]
        induction zOrd.support using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
          Finsupp.single_add]
      rw [hzOrd_sum, show ∑ c ∈ zOrd.support, zOrd c = 0 by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using haug0, Finsupp.single_zero]
    obtain ⟨bOrd, hbOrd⟩ := hdiff.1 zOrd
    rw [hmap_id 0 zOrd, hconst_map, zero_sub] at hbOrd
    refine ⟨(finiteOrientedChainEquivOrdered KB R 1).symm (-bOrd), ?_⟩
    apply (finiteOrientedChainEquivOrdered KB R 0).injective
    rw [finiteOrientedChainEquivOrdered_boundary, LinearEquiv.apply_symm_apply, map_neg, hbOrd,
      neg_neg]
  | succ m =>
    have hbd_zOrd : TauCeti.OrderedSimplicialChain.boundary R m zOrd = 0 := by
      have hz' : KB.finiteOrientedBoundary R m z = 0 := hz
      rw [← finiteOrientedChainEquivOrdered_boundary, hz', map_zero]
    have hconst_map : TauCeti.OrderedSimplicialChain.map R cMap' (m + 1) zOrd = 0 := by
      conv_lhs => rw [← Finsupp.sum_single zOrd]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [TauCeti.OrderedSimplicialChain.map_single,
        TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective, smul_zero]
      refine fun hinj ↦ Fin.zero_ne_one (hinj ?_)
      simp only [Function.comp_apply, cMap', PreAbstractSimplicialComplex.SimplicialMap.const_apply]
    obtain ⟨bOrd, hbOrd⟩ := hdiff.2 m zOrd hbd_zOrd
    rw [hmap_id (m + 1) zOrd, hconst_map, zero_sub] at hbOrd
    refine ⟨(finiteOrientedChainEquivOrdered KB R (m + 2)).symm (-bOrd), ?_⟩
    apply (finiteOrientedChainEquivOrdered KB R (m + 1)).injective
    rw [finiteOrientedChainEquivOrdered_boundary, LinearEquiv.apply_symm_apply, map_neg, hbOrd,
      neg_neg]

private theorem isLocallyFinite_ripsClosedBallSubcomplex (hS : IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (M : ℕ) : (ripsClosedBallSubcomplex hS t ht M).IsLocallyFinite := by
  let _ : Finite { g : G // cayleyWordLength S g ≤ M } := finite_cayleyWordLength_le hS M
  exact fun _ ↦ Set.toFinite _

private theorem orientedSimplex_mapInjective_injective {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces) {p : ℕ} :
    Function.Injective (OrientedSimplex.mapInjective (K₁ := K₁) (K₂ := K₂) hf hMap (p := p)) := by
  intro σ₁ σ₂ h
  obtain ⟨o₁, ho₁⟩ := σ₁.exists_ofOrdering; obtain ⟨o₂, ho₂⟩ := σ₂.exists_ofOrdering
  rw [← ho₁, ← ho₂, ofOrdering_eq_ofMap, ofOrdering_eq_ofMap] at h ⊢
  rw [mapInjective_ofMap, mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff] at h
  obtain ⟨π, hπ, hcomp⟩ := h
  exact (OrientedSimplex.ofMap_eq_ofMap_iff _ _ _).mpr ⟨π, hπ, funext fun i ↦ hf (congrFun hcomp i)⟩

/-- Every reduced finite oriented `p`-cycle in `ripsComplex hS t ht` ($t > 4\delta + 4$) supported
in the closed word-metric ball of radius `M` around `x₀` bounds a finite `(p + 1)`-chain supported
in the same closed ball. -/
theorem exists_ripsComplex_boundary_of_reducedCycle_ball (hS : IsFiniteSymmGenSet S)
    {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (R : Type v) [Ring R] (x₀ : G) (M p : ℕ)
    (z : (ripsComplex hS t ht).FiniteOrientedChain R p)
    (hz : z ∈ (ripsComplex hS t ht).reducedFiniteOrientedCycles R p)
    (hsupp : ∀ σ, z σ ≠ 0 → ∀ v ∈ σ.face.1.1, cayleyWordDist S x₀ v ≤ M) :
    ∃ b : (ripsComplex hS t ht).FiniteOrientedChain R (p + 1),
      (ripsComplex hS t ht).finiteOrientedBoundary R p b = z ∧
      ∀ σ, b σ ≠ 0 → ∀ v ∈ σ.face.1.1, cayleyWordDist S x₀ v ≤ M := by
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  let K := ripsComplex hS t ht
  let KB := ripsClosedBallSubcomplex hS t ht M
  let ι : { g : G // cayleyWordLength S g ≤ M } → G := fun u ↦ x₀ * u.1
  have hι_inj : Function.Injective ι := fun _ _ huv ↦ Subtype.ext (mul_left_cancel huv)
  have hι_map : ∀ s ∈ KB.faces, Finset.map ⟨ι, hι_inj⟩ s ∈ K.faces := fun s hs ↦ by
    change s ∈ vietorisRipsComplex { g : G // cayleyWordLength S g ≤ M } t ht at hs
    rw [mem_vietorisRipsComplex_iff] at hs
    change Finset.map ⟨ι, hι_inj⟩ s ∈ ripsComplex hS t ht; rw [mem_ripsComplex_iff]
    refine ⟨hs.1.map, fun a ha b hb ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    change (cayleyWordDist S (x₀ * u.1) (x₀ * v.1) : ℝ) < t; rw [cayleyWordDist_mul_left]
    simpa only [Subtype.dist_eq, hS.wordMetricSpace_dist] using hs.2 u hu v hv
  let zB : KB.FiniteOrientedChain R p :=
    { toFun := fun σ ↦ z (OrientedSimplex.mapInjective (K₁ := KB) (K₂ := K) hι_inj hι_map σ)
      map_opposite' := fun hopp ↦ by
        apply z.map_opposite
        rw [OrientedSimplex.isOpposite_iff] at hopp ⊢
        exact ⟨Subtype.ext (Subtype.ext (by rw [mapInjective_face_val, mapInjective_face_val,
          hopp.1])),
          fun heq ↦ hopp.2 (orientedSimplex_mapInjective_injective hι_inj hι_map heq)⟩
      finite_support' := z.finite_support.preimage
        (orientedSimplex_mapInjective_injective (K₁ := KB) (K₂ := K) hι_inj hι_map).injOn }
  have hpush_zB : FiniteOrientedChain.pushforward (K₁ := KB) (K₂ :=
    K) hι_inj hι_map R p zB = z := by
    ext τ
    change LocallyFiniteChain.pushforward hι_inj hι_map R p
        (FiniteOrientedChain.toLocallyFinite KB R p zB) τ = z τ
    by_cases hex : ∃ σ : KB.OrientedSimplex p,
        OrientedSimplex.mapInjective (K₁ := KB) (K₂ := K) hι_inj hι_map σ = τ
    · obtain ⟨σ, rfl⟩ := hex
      exact LocallyFiniteChain.pushforward_apply_mapInjective hι_inj hι_map _ σ
    · rw [LocallyFiniteChain.pushforward_apply_of_not_exists hι_inj hι_map _ τ hex]
      symm; by_contra hnz
      obtain ⟨o, ho⟩ := τ.exists_ofOrdering
      have hmem_o : ∀ i : Fin (p + 1), embOfOrdering o i ∈ τ.face.1.1 := fun i ↦ by
        have hm : embOfOrdering o i ∈ Finset.univ.map (embOfOrdering o) :=
          Finset.mem_map_of_mem _ (Finset.mem_univ i)
        rwa [univ_map_embOfOrdering o] at hm
      let emb : Fin (p + 1) ↪ { g : G // cayleyWordLength S g ≤ M } :=
        { toFun := fun i ↦ ⟨x₀⁻¹ * embOfOrdering o i, by
            have hd := hsupp τ hnz _ (hmem_o i); rwa [cayleyWordDist_def] at hd⟩
          inj' := fun _ _ hij ↦ (embOfOrdering o).injective
            (mul_left_cancel (congrArg Subtype.val hij)) }
      have hemb_mem : Finset.univ.map emb ∈ KB := by
        change Finset.univ.map emb ∈ vietorisRipsComplex { g : G // cayleyWordLength S g ≤ M } t ht
        rw [mem_vietorisRipsComplex_iff]
        refine ⟨(Finset.univ_nonempty (α := Fin (p + 1))).map, fun a ha b hb ↦ ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
        rw [Subtype.dist_eq, hS.wordMetricSpace_dist]
        change (cayleyWordDist S (x₀⁻¹ * embOfOrdering o i) (x₀⁻¹ * embOfOrdering o j) : ℝ) < t
        rw [cayleyWordDist_mul_left]
        exact ((mem_ripsComplex_iff hS).mp τ.face.1.2).2 _ (hmem_o i) _ (hmem_o j)
      refine hex ⟨OrientedSimplex.ofMap KB emb hemb_mem, ?_⟩
      rw [mapInjective_ofMap, ← ho, ofOrdering_eq_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
      refine ⟨1, Subgroup.one_mem _, funext fun i ↦ ?_⟩
      change x₀ * (x₀⁻¹ * embOfOrdering o i) = embOfOrdering o i
      rw [mul_inv_cancel_left]
  have hzB_cyc : zB ∈ KB.reducedFiniteOrientedCycles R p := by
    cases p with
    | zero =>
      change KB.finiteOrientedAugmentation R zB = 0
      rw [← finiteOrientedAugmentation_pushforward hι_inj hι_map R zB, hpush_zB]; exact hz
    | succ m =>
      change KB.finiteOrientedBoundary R m zB = 0
      ext σ
      have hpush_bd := finiteOrientedBoundary_pushforward hι_inj hι_map
        (isLocallyFinite_ripsClosedBallSubcomplex hS t ht M)
        (isLocallyFinite_ripsComplex hS t ht) R m zB
      rw [hpush_zB, show K.finiteOrientedBoundary R m z = 0 from hz] at hpush_bd
      have hval := congrArg (fun c : K.FiniteOrientedChain R m ↦
        c (OrientedSimplex.mapInjective (K₁ := KB) (K₂ := K) hι_inj hι_map σ)) hpush_bd.symm
      have happ := LocallyFiniteChain.pushforward_apply_mapInjective hι_inj hι_map
        (FiniteOrientedChain.toLocallyFinite KB R m (KB.finiteOrientedBoundary R m zB)) σ
      exact happ.symm.trans hval
  obtain ⟨bB, hbB⟩ := exists_ripsClosedBall_boundary_of_reducedCycle hS hδ ht_scale R M p zB hzB_cyc
  refine ⟨FiniteOrientedChain.pushforward (K₁ := KB) (K₂ := K) hι_inj hι_map R (p + 1) bB, ?_, ?_⟩
  · rw [finiteOrientedBoundary_pushforward hι_inj hι_map
      (isLocallyFinite_ripsClosedBallSubcomplex hS t ht M)
      (isLocallyFinite_ripsComplex hS t ht) R p bB, hbB, hpush_zB]
  · intro τ hτ v hv
    by_cases hex : ∃ σ : KB.OrientedSimplex (p + 1),
        OrientedSimplex.mapInjective (K₁ := KB) (K₂ := K) hι_inj hι_map σ = τ
    · obtain ⟨σ, rfl⟩ := hex
      rw [mapInjective_face_val] at hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      change cayleyWordDist S x₀ (x₀ * u.1) ≤ M
      rw [cayleyWordDist_def, inv_mul_cancel_left]; exact u.2
    · exact absurd (LocallyFiniteChain.pushforward_apply_of_not_exists hι_inj hι_map _ τ hex) hτ

end RipsBallAcyclicity

end PaperLib.Group
