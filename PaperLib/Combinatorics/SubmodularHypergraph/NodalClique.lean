module

public import PaperLib.Combinatorics.SubmodularHypergraph.NodalSpace

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eigenvector Balance, Strong Nodal Bounds, and Weak Nodal Clique Coupling

This file proves the global mass-balance identities for `p`-Laplacian eigenvectors, the Courant
nodal upper bound for strong nodal domains across all `1 ≤ p`, and the `eComp` clique-level
absorption, energy-tightness, and disjoint-bridge coefficient-coupling theorems for weak nodal
domains when `1 < p`.

## Main declarations

* `SubmodularHypergraph.muPosPow`, `SubmodularHypergraph.muZeroVol`,
  `SubmodularHypergraph.muNegPow`.
* `SubmodularHypergraph.muPosPow_eq_muNegPow_of_one_lt`,
  `SubmodularHypergraph.abs_muPosPow_sub_muNegPow_le_muZeroVol`,
  `SubmodularHypergraph.isMinOn_lpMuNormPow_sub_const_zero`.
* `SubmodularHypergraph.two_le_card_weakNodalDomains_of_one_lt`,
  `SubmodularHypergraph.two_le_card_strongNodalDomains_of_one_lt`,
  `SubmodularHypergraph.card_strongNodalDomains_le_of_isEigenpair`.
* `SubmodularHypergraph.clique_posWeakNodal_absorbs`,
  `SubmodularHypergraph.clique_negWeakNodal_absorbs`,
  `SubmodularHypergraph.weakNodal_energy_eq_tightness`,
  `SubmodularHypergraph.eq_of_disjoint_eComp_bridge`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Finset InnerProductSpace

namespace SubmodularHypergraph

/-! ### Zero-sum property, negation symmetry, mass balance, and `ℓ_{p,μ}`-median optimality -/

section MedianAndLowerBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Positive weighted `(p - 1)`-power mass `μ_p^+(x) = ∑_{v ∈ posSupport x} μ_v |x_v|^{p - 1}`. -/
def muPosPow (p : ℝ) (x : V → ℝ) : ℝ :=
  ∑ v ∈ posSupport x, G.mu v * |x v| ^ (p - 1)

/-- Definitional formula for `SubmodularHypergraph.muPosPow`. -/
theorem muPosPow_def (p : ℝ) (x : V → ℝ) :
    G.muPosPow p x = ∑ v ∈ posSupport x, G.mu v * |x v| ^ (p - 1) := rfl

/-- Zero-set vertex volume `μ^0(x) = ∑_{v ∈ zeroSupport x} μ_v`. -/
def muZeroVol (x : V → ℝ) : ℝ :=
  ∑ v ∈ zeroSupport x, G.mu v

/-- Definitional formula for `SubmodularHypergraph.muZeroVol`. -/
theorem muZeroVol_def (x : V → ℝ) :
    G.muZeroVol x = ∑ v ∈ zeroSupport x, G.mu v := rfl

/-- Negative weighted `(p - 1)`-power mass `μ_p^-(x) = ∑_{v ∈ negSupport x} μ_v |x_v|^{p - 1}`. -/
def muNegPow (p : ℝ) (x : V → ℝ) : ℝ :=
  ∑ v ∈ negSupport x, G.mu v * |x v| ^ (p - 1)

/-- Definitional formula for `SubmodularHypergraph.muNegPow`. -/
theorem muNegPow_def (p : ℝ) (x : V → ℝ) :
    G.muNegPow p x = ∑ v ∈ negSupport x, G.mu v * |x v| ^ (p - 1) := rfl

/-- Every element `y ∈ G.pLaplacian p x` sums to `0` across `V`: `∑ v, y v = 0`. -/
theorem sum_eq_zero_of_mem_pLaplacian {p : ℝ} {x y : V → ℝ} (hy : y ∈ G.pLaplacian p x) :
    ∑ v : V, y v = 0 := by
  rw [pLaplacian_def] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  trans ∑ v : V, ∑ e ∈ G.edges,
      (if p = 1 then G.edgeScale e else G.edgeScale e * G.edgeLovasz e x ^ (p - 1)) * t e v
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [Pi.smul_apply, smul_eq_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [← Finset.mul_sum]
    have ht0 : ∑ v : V, t e v = 0 :=
      sum_eq_zero_of_mem_lovaszSubdiff (G.edgeCut_empty e) (G.edgeCut_symmSubmodular e he)
        (G.edgeSubdiff_def e x ▸ ht e he)
    rw [ht0, mul_zero]

/-- Negation symmetry of `△_p`-eigenpairs: if `(lam, x)` is an eigenpair, so is `(lam, -x)`. -/
theorem isEigenpair_neg {p lam : ℝ} {x : V → ℝ} (heig : G.IsEigenpair p lam x) :
    G.IsEigenpair p lam (-x) := by
  rw [isEigenpair_def] at heig ⊢
  obtain ⟨hx, y, hyL, u, huS, hyu⟩ := heig
  refine ⟨neg_ne_zero.mpr hx, -y, ?_, -u, ?_,
    by ext v; simpa using congrArg Neg.neg (congrFun hyu v)⟩
  · rw [pLaplacian_def] at hyL ⊢
    obtain ⟨t, ht, rfl⟩ := hyL
    refine ⟨fun e ↦ -t e, fun e he ↦ ?_, ?_⟩
    · rw [edgeSubdiff_def]
      have hmem : (-1 : ℝ) • t e ∈ lovaszSubdiff (G.edgeCut e) ((-1 : ℝ) • x) :=
        signSet_smul_lovaszSubdiff_subset (G.edgeCut_empty e) (G.edgeCut_symmSubmodular e he)
          (-1) x ⟨-1, by simp [realSignSet_of_neg neg_one_lt_zero], t e,
            G.edgeSubdiff_def e x ▸ ht e he, rfl⟩
      simpa using hmem
    · ext v
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G.edgeLovasz_neg]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
  · rw [muPowerSignSet_def] at huS ⊢
    obtain ⟨s, hs, hu_eq⟩ := huS
    refine ⟨-s, fun v ↦ ?_, fun v ↦ by simp [hu_eq v]⟩
    have hsv := hs v
    have hsign_neg : ∀ {c η : ℝ}, η ∈ realSignSet c → -η ∈ realSignSet (-c) := by
      intro c η hη
      by_cases hc_pos : 0 < c
      · rw [realSignSet_of_pos hc_pos, Set.mem_singleton_iff] at hη
        rw [realSignSet_of_neg (neg_lt_zero.mpr hc_pos), Set.mem_singleton_iff, hη]
      · by_cases hc_neg : c < 0
        · rw [realSignSet_of_neg hc_neg, Set.mem_singleton_iff] at hη
          rw [realSignSet_of_pos (neg_pos.mpr hc_neg), Set.mem_singleton_iff, hη, neg_neg]
        · have hc0 : c = 0 := le_antisymm (not_lt.mp hc_pos) (not_lt.mp hc_neg)
          subst hc0; rw [neg_zero]; rw [realSignSet_zero] at hη ⊢
          exact ⟨by linarith [hη.2], by linarith [hη.1]⟩
    by_cases hp1 : p = 1
    · simp only [hp1, ↓reduceIte, Pi.neg_apply] at hsv ⊢
      exact hsign_neg hsv
    · simp only [hp1, ↓reduceIte, Pi.neg_apply] at hsv ⊢
      obtain ⟨η, hη, hs_eq⟩ := hsv
      exact ⟨-η, hsign_neg hη, by rw [abs_neg, hs_eq]; ring⟩

private theorem exists_muPowerSignSet_sum_zero {p lam : ℝ} (hp : 1 ≤ p) (hconn : G.IsConnected)
    {x : V → ℝ} (heig : G.IsEigenpair p lam x) (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    lam ≠ 0 ∧ ∃ u ∈ G.muPowerSignSet p x, ∑ v : V, u v = 0 := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ hnc (G.eq_const_of_isEigenpair_zero hconn hp (h0 ▸ heig))
  rw [isEigenpair_def] at heig
  obtain ⟨_, y, hyL, u, huS, hyu⟩ := heig
  have hy0 := G.sum_eq_zero_of_mem_pLaplacian hyL
  have hsum : lam * ∑ v : V, u v = 0 := by
    rw [Finset.mul_sum, ← hy0]
    exact Finset.sum_congr rfl fun v _ ↦ by
      have hv := congrFun hyu v
      simpa [Pi.smul_apply, smul_eq_mul] using hv
  exact ⟨hlam0, u, huS, (mul_eq_zero.mp hsum).resolve_left hlam0⟩

/-- **Signed power-mass balance (`p > 1`)**: for any nonconstant `△_p`-eigenvector `x` (`1 < p`) on
a connected submodular hypergraph `G`, `G.muPosPow p x = G.muNegPow p x`. -/
theorem muPosPow_eq_muNegPow_of_one_lt (hconn : G.IsConnected) {p lam : ℝ} (hp : 1 < p)
    {x : V → ℝ} (heig : G.IsEigenpair p lam x) (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    G.muPosPow p x = G.muNegPow p x := by
  classical
  obtain ⟨_, u, huS, hsum⟩ := G.exists_muPowerSignSet_sum_zero hp.le hconn heig hnc
  rw [G.muPowerSignSet_eq_singleton_of_one_lt hp, Set.mem_singleton_iff] at huS
  subst huS
  have hpos_eq : posSupport x = Finset.univ.filter (fun v ↦ 0 < x v) := by ext v; simp
  have hneg_eq : negSupport x = Finset.univ.filter (fun v ↦ x v < 0) := by ext v; simp
  have hsplit : (∑ v : V, G.mu v * powerSignVec p x v) =
      G.muPosPow p x - G.muNegPow p x := by
    rw [muPosPow_def, muNegPow_def, hpos_eq, hneg_eq, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [powerSignVec_def]
    by_cases hpos : 0 < x v
    · have hnotneg : ¬x v < 0 := not_lt.mpr hpos.le
      simp [hpos, hnotneg]
    · by_cases hneg : x v < 0
      · simp [hpos, hneg]
      · simp [hpos, hneg]
  linarith

/-- **Signed mass balance (`p = 1`)**: for any nonconstant `△_1`-eigenvector `x` on a connected
submodular hypergraph `G`, `|G.muPosPow 1 x - G.muNegPow 1 x| ≤ G.muZeroVol x`. -/
theorem abs_muPosPow_sub_muNegPow_le_muZeroVol (hconn : G.IsConnected) {lam : ℝ} {x : V → ℝ}
    (heig : G.IsEigenpair 1 lam x) (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    |G.muPosPow 1 x - G.muNegPow 1 x| ≤ G.muZeroVol x := by
  classical
  obtain ⟨_, u, huS, hsum⟩ := G.exists_muPowerSignSet_sum_zero le_rfl hconn heig hnc
  rw [muPowerSignSet_def] at huS
  obtain ⟨s, hs, hu_eq⟩ := huS
  have hpos_eq : posSupport x = Finset.univ.filter (fun v ↦ 0 < x v) := by ext v; simp
  have hneg_eq : negSupport x = Finset.univ.filter (fun v ↦ x v < 0) := by ext v; simp
  have hzero_eq : zeroSupport x = Finset.univ.filter (fun v ↦ x v = 0) := by ext v; simp
  have hsplit : G.muPosPow 1 x - G.muNegPow 1 x =
      -(∑ v ∈ zeroSupport x, G.mu v * s v) := by
    have htot : (∑ v : V, u v) = G.muPosPow 1 x - G.muNegPow 1 x +
        ∑ v ∈ zeroSupport x, G.mu v * s v := by
      rw [muPosPow_def, muNegPow_def, hpos_eq, hneg_eq, hzero_eq, Finset.sum_filter,
        Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hsv : s v ∈ realSignSet (x v) := by simpa [powerSignSet_def] using hs v
      rw [hu_eq v]; simp only [sub_self, Real.rpow_zero, mul_one]
      by_cases hpos : 0 < x v
      · have hs1 : s v = 1 := by rwa [realSignSet_of_pos hpos, Set.mem_singleton_iff] at hsv
        have hnn : ¬x v < 0 := not_lt.mpr hpos.le
        simp [hpos, hnn, hpos.ne', hs1]
      · by_cases hneg : x v < 0
        · have hs1 : s v = -1 := by rwa [realSignSet_of_neg hneg, Set.mem_singleton_iff] at hsv
          simp [hpos, hneg, hneg.ne, hs1]
        · have hz : x v = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
          simp [hz]
    linarith
  rw [hsplit, abs_neg, muZeroVol_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  have hsv : s v ∈ realSignSet (x v) := by simpa [powerSignSet_def] using hs v
  have habs_s := (abs_le_one_and_mul_eq_abs_of_mem_realSignSet hsv).1
  rw [abs_mul, abs_of_pos (G.mu_pos v)]
  exact mul_le_of_le_one_right (G.mu_pos v).le habs_s

/-- **`ℓ_{p,μ}`-median optimality (`p ≥ 1`)**: for any nonconstant `△_p`-eigenvector `x` (`1 ≤ p`)
on a connected submodular hypergraph `G` and every `c : ℝ`,
`G.lpMuNormPow p x ≤ G.lpMuNormPow p (fun v ↦ x v - c)`. -/
theorem lpMuNormPow_le_sub_const_of_isEigenpair (hconn : G.IsConnected) {p lam : ℝ} (hp : 1 ≤ p)
    {x : V → ℝ} (heig : G.IsEigenpair p lam x) (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) (c : ℝ) :
    G.lpMuNormPow p x ≤ G.lpMuNormPow p (fun v ↦ x v - c) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨_, u, huS, hsum⟩ := G.exists_muPowerSignSet_sum_zero hp hconn heig hnc
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let gE : EuclideanSpace ℝ V := WithLp.toLp 2 (p • u)
  have hg_clarke : gE ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow p z.ofLp) xE := by
    by_cases hp1 : p = 1
    · subst hp1
      rw [G.clarkeGradSubdiff_lpMuNormPow_one_eq]
      simpa [gE, xE] using huS
    · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      rw [(G.hasStrictFDerivAt_lpMuNormPow_of_one_lt hp_gt xE).clarkeGradSubdiff_eq_singleton,
        Set.mem_singleton_iff]
      rw [G.muPowerSignSet_eq_singleton_of_one_lt hp_gt, Set.mem_singleton_iff] at huS
      ext v; simp [gE, xE, huS]
  have hconv_eq := VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
    (G.convexOn_lpMuNormPow hp)
    (((G.continuous_lpMuNormPow hp0).comp (PiLp.continuous_ofLp 2 _)).continuousAt (x := xE))
  rw [hconv_eq] at hg_clarke
  have hsubg := hg_clarke (WithLp.toLp 2 (fun v ↦ x v - c))
  have hin0 : ⟪gE, WithLp.toLp 2 (fun v ↦ x v - c) - xE⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    have hterm : ∀ v : V, ⟪gE.ofLp v, (WithLp.toLp 2 (fun w ↦ x w - c) - xE).ofLp v⟫_ℝ =
        (-p * c) * u v := fun v ↦ by
      simp only [gE, xE, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial]
      ring
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, ← Finset.mul_sum, hsum, mul_zero]
  dsimp only [xE] at hsubg
  linarith

/-- Equivalent `IsMinOn` formulation `0 ∈ argmin_{c ∈ ℝ} ‖x - c 1‖_{p,μ}^p` (`1 ≤ p`). -/
theorem isMinOn_lpMuNormPow_sub_const_zero (hconn : G.IsConnected) {p lam : ℝ} (hp : 1 ≤ p)
    {x : V → ℝ} (heig : G.IsEigenpair p lam x) (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    IsMinOn (fun c : ℝ ↦ G.lpMuNormPow p (fun v ↦ x v - c)) Set.univ 0 := by
  intro c _
  change G.lpMuNormPow p (fun v ↦ x v - 0) ≤ G.lpMuNormPow p (fun v ↦ x v - c)
  simpa only [sub_zero] using G.lpMuNormPow_le_sub_const_of_isEigenpair hconn hp heig hnc c

/-- Every nonconstant `△_p`-eigenvector (`1 < p`) on a connected submodular hypergraph takes both
strictly positive and strictly negative values. -/
theorem exists_pos_and_neg_of_isEigenpair_of_one_lt (hconn : G.IsConnected) {p lam : ℝ}
    (hp : 1 < p) {x : V → ℝ} (heig : G.IsEigenpair p lam x)
    (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    (∃ v : V, 0 < x v) ∧ (∃ v : V, x v < 0) := by
  have hbal := G.muPosPow_eq_muNegPow_of_one_lt hconn hp heig hnc
  have hx_ne : x ≠ 0 := (G.isEigenpair_def p lam x ▸ heig).1
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, x v ≠ 0 := Function.ne_iff.mp hx_ne
  rcases lt_or_gt_of_ne hv₀ with hneg₀ | hpos₀
  · have hneg_pos : 0 < G.muNegPow p x := by
      rw [muNegPow_def]
      exact lt_of_lt_of_le
        (mul_pos (G.mu_pos v₀) (Real.rpow_pos_of_pos (abs_pos.mpr hneg₀.ne) _))
        (Finset.single_le_sum (fun v _ ↦ mul_nonneg (G.mu_pos v).le
          (Real.rpow_nonneg (abs_nonneg _) _)) ((mem_negSupport_iff x v₀).mpr hneg₀))
    have hpos_pos : 0 < G.muPosPow p x := hbal.symm ▸ hneg_pos
    rw [muPosPow_def] at hpos_pos
    obtain ⟨v₁, hv₁, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_pos.ne'
    exact ⟨⟨v₁, (mem_posSupport_iff x v₁).mp hv₁⟩, ⟨v₀, hneg₀⟩⟩
  · have hpos_pos : 0 < G.muPosPow p x := by
      rw [muPosPow_def]
      exact lt_of_lt_of_le
        (mul_pos (G.mu_pos v₀) (Real.rpow_pos_of_pos (abs_pos.mpr hpos₀.ne') _))
        (Finset.single_le_sum (fun v _ ↦ mul_nonneg (G.mu_pos v).le
          (Real.rpow_nonneg (abs_nonneg _) _)) ((mem_posSupport_iff x v₀).mpr hpos₀))
    have hneg_pos : 0 < G.muNegPow p x := hbal ▸ hpos_pos
    rw [muNegPow_def] at hneg_pos
    obtain ⟨v₁, hv₁, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneg_pos.ne'
    exact ⟨⟨v₀, hpos₀⟩, ⟨v₁, (mem_negSupport_iff x v₁).mp hv₁⟩⟩

/-- Positive and negative weak nodal domain families of `x` are disjoint as finite sets of subsets.
-/
theorem disjoint_pos_neg_weakNodalDomains (x : V → ℝ) :
    Disjoint (G.posWeakNodalDomains x) (G.negWeakNodalDomains x) := by
  rw [Finset.disjoint_left]
  intro A hAp hAn
  obtain ⟨hmax_p, _⟩ := (G.mem_posWeakNodalDomains_iff x A).mp hAp
  obtain ⟨_, v, hvA, hv_neg⟩ := (G.mem_negWeakNodalDomains_iff x A).mp hAn
  have hv_nn : 0 ≤ x v :=
    (mem_nonnegSupport_iff x v).mp ((G.isMaxConnComponent_def _ A ▸ hmax_p).2.1 hvA)
  linarith

/-- **Lower bound on weak nodal domains (`p > 1`)**: every nonconstant `△_p`-eigenvector (`1 < p`)
on a connected submodular hypergraph induces at least `2` weak nodal domains. -/
theorem two_le_card_weakNodalDomains_of_one_lt (hconn : G.IsConnected) {p lam : ℝ} (hp : 1 < p)
    {x : V → ℝ} (heig : G.IsEigenpair p lam x) (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    2 ≤ (G.weakNodalDomains x).card := by
  obtain ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ :=
    G.exists_pos_and_neg_of_isEigenpair_of_one_lt hconn hp heig hnc
  have hv₁P : v₁ ∈ nonnegSupport x := (mem_nonnegSupport_iff x v₁).mpr hv₁.le
  have hv₂N : v₂ ∈ nonposSupport x := (mem_nonposSupport_iff x v₂).mpr hv₂.le
  have hpos_ne : (G.posWeakNodalDomains x).Nonempty :=
    ⟨G.connCompOf _ v₁ hv₁P, (G.mem_posWeakNodalDomains_iff x _).mpr
      ⟨G.isMaxConnComponent_connCompOf hv₁P, v₁,
        (G.mem_connCompOf_iff hv₁P).mpr ⟨hv₁P, SimpleGraph.Reachable.rfl⟩, hv₁⟩⟩
  have hneg_ne : (G.negWeakNodalDomains x).Nonempty :=
    ⟨G.connCompOf _ v₂ hv₂N, (G.mem_negWeakNodalDomains_iff x _).mpr
      ⟨G.isMaxConnComponent_connCompOf hv₂N, v₂,
        (G.mem_connCompOf_iff hv₂N).mpr ⟨hv₂N, SimpleGraph.Reachable.rfl⟩, hv₂⟩⟩
  rw [weakNodalDomains_def, Finset.card_union_of_disjoint (G.disjoint_pos_neg_weakNodalDomains x)]
  have h1 := Finset.Nonempty.card_pos hpos_ne
  have h2 := Finset.Nonempty.card_pos hneg_ne
  omega

/-- **Lower bound on strong nodal domains (`p > 1`)**: every nonconstant `△_p`-eigenvector (`1 < p`)
on a connected submodular hypergraph induces at least `2` strong nodal domains. -/
theorem two_le_card_strongNodalDomains_of_one_lt (hconn : G.IsConnected) {p lam : ℝ} (hp : 1 < p)
    {x : V → ℝ} (heig : G.IsEigenpair p lam x) (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    2 ≤ (G.strongNodalDomains x).card :=
  (G.two_le_card_weakNodalDomains_of_one_lt hconn hp heig hnc).trans
    (G.card_weakNodalDomains_le_card_strongNodalDomains x)

end MedianAndLowerBound

/-! ### Case 1: Strong nodal domain Courant bound (`p ≥ 1`) -/

section StrongNodalCourant

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Every vector `x : V → ℝ` has at most `Fintype.card V` strong nodal domains. -/
theorem card_strongNodalDomains_le_card (x : V → ℝ) :
    (G.strongNodalDomains x).card ≤ Fintype.card V := by
  have hlin := (G.finrank_strongNodalSpace x).2
  have hle : Module.finrank ℝ (G.strongNodalSpace x) ≤
      Module.finrank ℝ (EuclideanSpace ℝ V) := Submodule.finrank_le _
  rw [hlin, finrank_euclideanSpace] at hle
  exact hle

/-- **Strong nodal domain Courant bound (`p ≥ 1`)**: if `(G.minimaxEigenvalue p k, x)` is a
`△_p`-eigenpair (`1 ≤ p`, `1 ≤ k`, `1 ≤ r`) and
`k + r ≤ Fintype.card V → λ_k^{(p)} < λ_{k+r}^{(p)}`, then `x` induces at most `k + r - 1` strong
nodal domains: `(G.strongNodalDomains x).card ≤ k + r - 1`. -/
theorem card_strongNodalDomains_le_of_isEigenpair {p : ℝ} (hp : 1 ≤ p) {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) {x : V → ℝ}
    (heig : G.IsEigenpair p (G.minimaxEigenvalue p k) x)
    (hgap : k + r ≤ Fintype.card V →
      G.minimaxEigenvalue p k < G.minimaxEigenvalue p (k + r)) :
    (G.strongNodalDomains x).card ≤ k + r - 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let m := (G.strongNodalDomains x).card
  have hm_card : m ≤ Fintype.card V := G.card_strongNodalDomains_le_card x
  by_contra hgt
  have hkr_le_m : k + r ≤ m := by omega
  have hkr_card : k + r ≤ Fintype.card V := hkr_le_m.trans hm_card
  let W := G.strongNodalSpace x
  have hfinW : Module.finrank ℝ W = m := (G.finrank_strongNodalSpace x).2
  let A : Set (EuclideanSpace ℝ V) := (W : Set (EuclideanSpace ℝ V)) ∩ G.lpMuSphereEuc p
  have hA_mem : A ∈ G.sphereGenusFamily p m := by
    rw [← hfinW]; exact G.subspace_inter_mem_sphereGenusFamily hp0 W
  obtain ⟨z₀, hz₀⟩ := G.nonempty_of_mem_sphereGenusFamily (by omega : 1 ≤ m) hA_mem
  have hsup_le : sSup ((fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) '' A) ≤
      G.minimaxEigenvalue p k := by
    refine csSup_le ⟨G.pDirichlet p z₀.ofLp, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨z, ⟨hzW, hzS⟩, rfl⟩
    dsimp only
    have hle := G.pDirichlet_le_of_mem_strongNodalSpace hp heig hzW
    have hpow1 : G.lpMuNormPow p z.ofLp = 1 :=
      (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp0).mp hzS
    rw [hpow1, mul_one] at hle
    exact hle
  have hlam_m_le : G.minimaxEigenvalue p m ≤ G.minimaxEigenvalue p k :=
    (G.minimaxEigenvalue_le_sSup hp (by omega : 1 ≤ m) hA_mem).trans hsup_le
  have hmono := G.minimaxEigenvalue_mono hp (by omega : 1 ≤ k + r) hkr_le_m hm_card
  exact absurd (hmono.trans hlam_m_le) (not_le.mpr (hgap hkr_card))

end StrongNodalCourant

/-! ### Clique-level weak nodal absorption, energy tightness, and disjoint bridge coupling -/

section WeakNodalClique

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Distinct positive weak nodal domains of `x` are vertex-disjoint. -/
theorem disjoint_of_mem_posWeakNodalDomains {x : V → ℝ} {A B : Finset V}
    (hA : A ∈ G.posWeakNodalDomains x) (hB : B ∈ G.posWeakNodalDomains x) (hne : A ≠ B) :
    Disjoint A B :=
  G.disjoint_of_isMaxConnComponent ((G.mem_posWeakNodalDomains_iff x A).mp hA).1
    ((G.mem_posWeakNodalDomains_iff x B).mp hB).1 hne

/-- Distinct negative weak nodal domains of `x` are vertex-disjoint. -/
theorem disjoint_of_mem_negWeakNodalDomains {x : V → ℝ} {A B : Finset V}
    (hA : A ∈ G.negWeakNodalDomains x) (hB : B ∈ G.negWeakNodalDomains x) (hne : A ≠ B) :
    Disjoint A B :=
  G.disjoint_of_isMaxConnComponent ((G.mem_negWeakNodalDomains_iff x A).mp hA).1
    ((G.mem_negWeakNodalDomains_iff x B).mp hB).1 hne

/-- On a connected submodular hypergraph, every vertex belongs to at least one weak nodal domain of
any nonzero vector `x ≠ 0`. -/
theorem exists_mem_weakNodalDomains_of_isConnected (hconn : G.IsConnected)
    {x : V → ℝ} (hx : x ≠ 0) (v : V) :
    ∃ A ∈ G.weakNodalDomains x, v ∈ A := by
  obtain ⟨w₀, hw₀⟩ : ∃ w : V, x w ≠ 0 := Function.ne_iff.mp hx
  have hconn_eff := (@isConnected_iff_effectiveGraph_connected V _ _ G ⟨w₀⟩).mp hconn
  obtain ⟨walk⟩ := hconn_eff v w₀
  have hpt : ∀ {u : V}, x u ≠ 0 → ∃ A ∈ G.weakNodalDomains x, u ∈ A := fun {u} hu0 ↦ by
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · have huN : u ∈ nonposSupport x := (mem_nonposSupport_iff x u).mpr hneg.le
      refine ⟨G.connCompOf _ u huN, ?_,
        (G.mem_connCompOf_iff huN).mpr ⟨huN, SimpleGraph.Reachable.rfl⟩⟩
      rw [weakNodalDomains_def, Finset.mem_union]
      exact Or.inr ((G.mem_negWeakNodalDomains_iff x _).mpr
        ⟨G.isMaxConnComponent_connCompOf huN, u,
          (G.mem_connCompOf_iff huN).mpr ⟨huN, SimpleGraph.Reachable.rfl⟩, hneg⟩)
    · have huP : u ∈ nonnegSupport x := (mem_nonnegSupport_iff x u).mpr hpos.le
      refine ⟨G.connCompOf _ u huP, ?_,
        (G.mem_connCompOf_iff huP).mpr ⟨huP, SimpleGraph.Reachable.rfl⟩⟩
      rw [weakNodalDomains_def, Finset.mem_union]
      exact Or.inl ((G.mem_posWeakNodalDomains_iff x _).mpr
        ⟨G.isMaxConnComponent_connCompOf huP, u,
          (G.mem_connCompOf_iff huP).mpr ⟨huP, SimpleGraph.Reachable.rfl⟩, hpos⟩)
  have hind : ∀ {u w : V}, G.effectiveGraph.Walk u w → x w ≠ 0 →
      ∃ A ∈ G.weakNodalDomains x, u ∈ A := by
    intro u w wk
    induction wk with
    | nil => exact fun hu0 ↦ hpt hu0
    | @cons a b c hab _ ih =>
      intro hc0
      by_cases ha0 : x a = 0
      · obtain ⟨A, hA_mem, hbA⟩ := ih hc0
        rw [weakNodalDomains_def, Finset.mem_union] at hA_mem
        rcases hA_mem with hAp | hAn
        · have hmax := ((G.mem_posWeakNodalDomains_iff x A).mp hAp).1
          have haP : a ∈ nonnegSupport x := (mem_nonnegSupport_iff x a).mpr ha0.ge
          exact ⟨A, (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_left _ hAp,
            G.mem_of_isMaxConnComponent_of_adj hmax hbA haP hab.symm⟩
        · have hmax := ((G.mem_negWeakNodalDomains_iff x A).mp hAn).1
          have haN : a ∈ nonposSupport x := (mem_nonposSupport_iff x a).mpr ha0.le
          exact ⟨A, (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_right _ hAn,
            G.mem_of_isMaxConnComponent_of_adj hmax hbA haN hab.symm⟩
      · exact hpt ha0
  exact hind walk hw₀

/-- If a clique block `C ∈ e.image (G.eComp e)` meets `A ∈ G.posWeakNodalDomains x`, then `A`
absorbs `{w ∈ C | 0 ≤ x w}` and `C` is disjoint from every other positive weak nodal domain. -/
theorem clique_posWeakNodal_absorbs {e C A : Finset V} (he : e ∈ G.edges)
    (hCe : C ∈ e.image (G.eComp e)) {x : V → ℝ} (hA : A ∈ G.posWeakNodalDomains x)
    (hinter : (C ∩ A).Nonempty) :
    (∀ w ∈ C, 0 ≤ x w → w ∈ A) ∧
      ∀ B ∈ G.posWeakNodalDomains x, B ≠ A → Disjoint C B := by
  obtain ⟨u₀, hu₀⟩ := hinter
  rcases Finset.mem_inter.mp hu₀ with ⟨hu₀C, hu₀A⟩
  have hmax := ((G.mem_posWeakNodalDomains_iff x A).mp hA).1
  have habs : ∀ w ∈ C, 0 ≤ x w → w ∈ A := fun w hwC hw_nn ↦ by
    by_cases hwu : w = u₀
    · exact hwu ▸ hu₀A
    · have hadj := G.effectiveGraph_adj_of_mem_eComp he hCe hu₀C hwC (Ne.symm hwu)
      exact G.mem_of_isMaxConnComponent_of_adj hmax hu₀A
        ((mem_nonnegSupport_iff x w).mpr hw_nn) hadj
  refine ⟨habs, fun B hB hBA ↦ Finset.disjoint_left.mpr fun w hwC hwB ↦ ?_⟩
  have hmaxB := ((G.mem_posWeakNodalDomains_iff x B).mp hB).1
  have hw_nn : 0 ≤ x w :=
    (mem_nonnegSupport_iff x w).mp ((G.isMaxConnComponent_def _ B ▸ hmaxB).2.1 hwB)
  exact Finset.disjoint_left.mp (G.disjoint_of_mem_posWeakNodalDomains hA hB hBA.symm)
    (habs w hwC hw_nn) hwB

/-- If a clique block `C ∈ e.image (G.eComp e)` meets `A ∈ G.negWeakNodalDomains x`, then `A`
absorbs `{w ∈ C | x w ≤ 0}` and `C` is disjoint from every other negative weak nodal domain. -/
theorem clique_negWeakNodal_absorbs {e C A : Finset V} (he : e ∈ G.edges)
    (hCe : C ∈ e.image (G.eComp e)) {x : V → ℝ} (hA : A ∈ G.negWeakNodalDomains x)
    (hinter : (C ∩ A).Nonempty) :
    (∀ w ∈ C, x w ≤ 0 → w ∈ A) ∧
      ∀ B ∈ G.negWeakNodalDomains x, B ≠ A → Disjoint C B := by
  obtain ⟨u₀, hu₀⟩ := hinter
  rcases Finset.mem_inter.mp hu₀ with ⟨hu₀C, hu₀A⟩
  have hmax := ((G.mem_negWeakNodalDomains_iff x A).mp hA).1
  have habs : ∀ w ∈ C, x w ≤ 0 → w ∈ A := fun w hwC hw_np ↦ by
    by_cases hwu : w = u₀
    · exact hwu ▸ hu₀A
    · have hadj := G.effectiveGraph_adj_of_mem_eComp he hCe hu₀C hwC (Ne.symm hwu)
      exact G.mem_of_isMaxConnComponent_of_adj hmax hu₀A
        ((mem_nonposSupport_iff x w).mpr hw_np) hadj
  refine ⟨habs, fun B hB hBA ↦ Finset.disjoint_left.mpr fun w hwC hwB ↦ ?_⟩
  have hmaxB := ((G.mem_negWeakNodalDomains_iff x B).mp hB).1
  have hw_np : x w ≤ 0 :=
    (mem_nonposSupport_iff x w).mp ((G.isMaxConnComponent_def _ B ▸ hmaxB).2.1 hwB)
  exact Finset.disjoint_left.mp (G.disjoint_of_mem_negWeakNodalDomains hA hB hBA.symm)
    (habs w hwC hw_np) hwB

/-- On any `eComp` clique block `C ∈ e.image (G.eComp e)`, any strict coordinate inequality
`z w < z u` (`u, w ∈ C`) forces `0 < lovaszExtension (G.blockEdgeCut e C) z`. -/
theorem lovaszExtension_blockEdgeCut_pos_of_ne {e C : Finset V}
    (hCe : C ∈ e.image (G.eComp e)) {z : V → ℝ} {u w : V}
    (hu : u ∈ C) (hw : w ∈ C) (hzw : z w < z u) :
    0 < lovaszExtension (G.blockEdgeCut e C) z := by
  obtain ⟨a₀, ha₀e, rfl⟩ := Finset.mem_image.mp hCe
  have hneV : Nonempty V := ⟨u⟩
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, Fintype.card V = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e_fin : Fin (m + 1) ≃ V := (Fintype.equivFinOfCardEq hm_eq).symm
  let π : Equiv.Perm (Fin (m + 1)) := Tuple.sort (fun i : Fin (m + 1) ↦ -z (e_fin i))
  let σ : Fin (m + 1) ≃ V := π.trans e_fin
  have hσ : Antitone (z ∘ σ) := by
    intro i j hij
    have h : -z (e_fin (π i)) ≤ -z (e_fin (π j)) :=
      Tuple.monotone_sort (fun k : Fin (m + 1) ↦ -z (e_fin k)) hij
    change z (e_fin (π j)) ≤ z (e_fin (π i))
    linarith
  rw [lovaszExtension_eq_sum_chainPrefix (G.blockEdgeCut_empty e _) σ hσ]
  have huniv0 : G.blockEdgeCut e (G.eComp e a₀) Finset.univ = 0 := by
    rw [blockEdgeCut_def, Finset.univ_inter, G.edgeCut_eComp_eq_zero ha₀e]
  rw [huniv0, mul_zero, add_zero]
  let iu := σ.symm u
  let iw := σ.symm w
  have hi_lt : iu < iw := by
    by_contra hge
    have hle := hσ (not_lt.mp hge)
    dsimp only [Function.comp_apply] at hle
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at hle
    linarith
  have hex_step : ∃ j : Fin m, iu ≤ j.castSucc ∧ j.succ ≤ iw ∧
      z (σ j.succ) < z (σ j.castSucc) := by
    by_contra! hconst
    have heq_range : ∀ k : Fin (m + 1), iu ≤ k → k ≤ iw → z (σ k) = z (σ iu) := by
      intro k h1 h2
      obtain ⟨d, hd⟩ : ∃ d : ℕ, k.val = iu.val + d := Nat.exists_eq_add_of_le h1
      induction d generalizing k with
      | zero =>
        have hk : k = iu := Fin.ext (by omega)
        rw [hk]
      | succ d ih =>
        let k' : Fin (m + 1) := ⟨iu.val + d, by omega⟩
        let j : Fin m := ⟨iu.val + d, by omega⟩
        have hstep_le : z (σ j.castSucc) ≤ z (σ j.succ) :=
          hconst j (Fin.le_def.mpr (by dsimp [j]; omega))
            (Fin.le_def.mpr (by dsimp [j]; omega))
        have hstep_ge : z (σ j.succ) ≤ z (σ j.castSucc) := hσ (Fin.castSucc_le_succ j)
        have hkj : k = j.succ := Fin.ext (by dsimp [j]; omega)
        have hk'j : k' = j.castSucc := Fin.ext rfl
        rw [hkj, le_antisymm hstep_ge hstep_le, ← hk'j]
        exact ih k' (Fin.le_def.mpr (by dsimp [k']; omega))
          (Fin.le_def.mpr (by dsimp [k']; omega)) rfl
    have heq_uw := heq_range iw hi_lt.le le_rfl
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at heq_uw
    linarith
  obtain ⟨j, hju, hjw, hj_diff⟩ := hex_step
  let S := chainPrefix σ j.castSucc.succ
  have huS : u ∈ S := by
    rw [mem_chainPrefix_iff]
    have h := Fin.le_def.mp hju
    simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
    exact Nat.lt_succ_of_le h
  have hwS : w ∉ S := by
    rw [mem_chainPrefix_iff]
    have h := Fin.le_def.mp hjw
    simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
    exact not_lt.mpr h
  have hins : G.EdgeInseparable e u w :=
    ((G.mem_eComp_iff ha₀e).mp hu).symm.trans ((G.mem_eComp_iff ha₀e).mp hw)
  have hcut_pos : 0 < G.blockEdgeCut e (G.eComp e a₀) S := by
    rw [blockEdgeCut_def]
    exact (G.edgeInseparable_def e u w ▸ hins).2.2 (S ∩ G.eComp e a₀)
      (Finset.inter_subset_right.trans (G.eComp_subset e a₀))
      (Finset.mem_inter.mpr ⟨huS, hu⟩) (fun h ↦ hwS (Finset.mem_inter.mp h).1)
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hj_diff) hcut_pos)
    (Finset.single_le_sum
      (f := fun i : Fin m ↦
        (z (σ i.castSucc) - z (σ i.succ)) *
          G.blockEdgeCut e (G.eComp e a₀) (chainPrefix σ i.castSucc.succ))
      (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hσ (Fin.castSucc_le_succ i)))
        (by rw [blockEdgeCut_def]; exact G.edgeCut_nonneg e _))
      (Finset.mem_univ j))

private theorem weakNodal_lpMuNormPow_sum {p : ℝ} (hp : 0 < p) (x : V → ℝ) (α : Finset V → ℝ) :
    G.lpMuNormPow p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      ∑ A ∈ G.weakNodalDomains x, |α A| ^ p * G.lpMuNormPow p (restrictVec x A) := by
  rw [lpMuNormPow_def]
  trans ∑ v : V, ∑ A ∈ G.weakNodalDomains x, G.mu v * (|α A| ^ p * |restrictVec x A v| ^ p)
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_apply]
    by_cases hxv0 : x v = 0
    · have hs1 : ∑ A ∈ G.weakNodalDomains x, (α A • restrictVec x A) v = 0 :=
        Finset.sum_eq_zero fun A _ ↦ by simp [restrictVec_def, hxv0]
      have hs2 : ∑ A ∈ G.weakNodalDomains x, G.mu v * (|α A| ^ p * |restrictVec x A v| ^ p) = 0 :=
        Finset.sum_eq_zero fun A _ ↦ by simp [restrictVec_def, hxv0, Real.zero_rpow hp.ne']
      rw [hs1, hs2, abs_zero, Real.zero_rpow hp.ne', mul_zero]
    · by_cases hex : ∃ A ∈ G.weakNodalDomains x, v ∈ A
      · obtain ⟨A₀, hA₀, hvA₀⟩ := hex
        have hnotB : ∀ B ∈ G.weakNodalDomains x, B ≠ A₀ → v ∉ B := fun B hB hBA hvB ↦
          hxv0 (G.apply_eq_zero_of_mem_inter_weakNodalDomains hB hA₀ hBA hvB hvA₀)
        have hs1 : ∑ A ∈ G.weakNodalDomains x, (α A • restrictVec x A) v = α A₀ * x v := by
          rw [Finset.sum_eq_single A₀]
          · simp [hvA₀]
          · intro B hB hBA; simp [hnotB B hB hBA]
          · intro hn; exact absurd hA₀ hn
        have hs2 : ∑ A ∈ G.weakNodalDomains x,
            G.mu v * (|α A| ^ p * |restrictVec x A v| ^ p) =
            G.mu v * (|α A₀| ^ p * |x v| ^ p) := by
          rw [Finset.sum_eq_single A₀]
          · simp [hvA₀]
          · intro B hB hBA; simp [hnotB B hB hBA, Real.zero_rpow hp.ne']
          · intro hn; exact absurd hA₀ hn
        rw [hs1, hs2, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      · push Not at hex
        have hs1 : ∑ A ∈ G.weakNodalDomains x, (α A • restrictVec x A) v = 0 :=
          Finset.sum_eq_zero fun A hA ↦ by simp [hex A hA]
        have hs2 : ∑ A ∈ G.weakNodalDomains x,
            G.mu v * (|α A| ^ p * |restrictVec x A v| ^ p) = 0 :=
          Finset.sum_eq_zero fun A hA ↦ by simp [hex A hA, Real.zero_rpow hp.ne']
        rw [hs1, hs2, abs_zero, Real.zero_rpow hp.ne', mul_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [lpMuNormPow_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring

private theorem lovaszExtension_sum_smul_le {F : Finset V → ℝ} (h0 : F ∅ = 0)
    (hsym : TauCeti.IsSymmSubmodular F) {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (g : ι → V → ℝ) :
    lovaszExtension F (∑ i ∈ s, α i • g i) ≤ ∑ i ∈ s, |α i| * lovaszExtension F (g i) := by
  induction s using Finset.cons_induction with
  | empty =>
    have hzero : lovaszExtension F 0 = 0 := by
      have := lovaszExtension_smul_abs hsym 0 0
      simpa only [zero_smul, abs_zero, zero_mul] using this
    simp [hzero]
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hsub := (isSubmodular_iff_lovaszExtension_subadditive h0).mp hsym.submodular
      (α a • g a) (∑ i ∈ t, α i • g i)
    rw [lovaszExtension_smul_abs hsym] at hsub
    linarith

private theorem weakNodal_edge_jensen_le {p : ℝ} (hp : 1 < p) (x : V → ℝ) (α : Finset V → ℝ)
    {e' : Finset V} (he' : e' ∈ G.edges) :
    (∑ A ∈ G.weakNodalDomains x, |α A| * G.edgeLovasz e' (restrictVec x A)) ^ p ≤
      (∑ A ∈ G.weakNodalDomains x, |α A| ^ p * G.edgeLovasz e' (restrictVec x A)) *
        G.edgeLovasz e' x ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let D := G.weakNodalDomains x
  let W := G.edgeLovasz e' x
  have hW_eq : ∑ A ∈ D, G.edgeLovasz e' (restrictVec x A) = W :=
    (G.edgeLovasz_eq_sum_weakNodalDomains he' x).symm
  rcases eq_or_lt_of_le (G.edgeLovasz_nonneg e' x) with hW0 | hW_pos
  · have hw0 : ∀ A ∈ D, G.edgeLovasz e' (restrictVec x A) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun A _ ↦ G.edgeLovasz_nonneg e' _).mp
        (hW_eq.trans hW0.symm)
    have hl0 : ∑ A ∈ D, |α A| * G.edgeLovasz e' (restrictVec x A) = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by simp [hw0 A hA]
    rw [hl0, Real.zero_rpow hp0.ne']
    exact mul_nonneg (Finset.sum_nonneg fun A _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (G.edgeLovasz_nonneg e' _)) (Real.rpow_nonneg (G.edgeLovasz_nonneg e' x) _)
  · have hj := (convexOn_rpow hp.le).map_sum_le
      (t := D) (w := fun A ↦ G.edgeLovasz e' (restrictVec x A) / W) (p := fun A ↦ |α A|)
      (fun A _ ↦ div_nonneg (G.edgeLovasz_nonneg e' _) hW_pos.le)
      (by rw [← Finset.sum_div, hW_eq, div_self hW_pos.ne'])
      (fun A _ ↦ Set.mem_Ici.mpr (abs_nonneg _))
    have hm := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hW_pos.le p)
    dsimp only [smul_eq_mul] at hm
    have hl : (∑ A ∈ D, G.edgeLovasz e' (restrictVec x A) / W * |α A|) ^ p * W ^ p =
        (∑ A ∈ D, |α A| * G.edgeLovasz e' (restrictVec x A)) ^ p := by
      rw [← Real.mul_rpow (Finset.sum_nonneg fun A _ ↦ mul_nonneg
        (div_nonneg (G.edgeLovasz_nonneg e' _) hW_pos.le) (abs_nonneg _)) hW_pos.le]
      have hW_ne : W ≠ 0 := hW_pos.ne'
      congr 1; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun A _ ↦ by field_simp [hW_ne]
    have hr : (∑ A ∈ D, G.edgeLovasz e' (restrictVec x A) / W * |α A| ^ p) * W ^ p =
        (∑ A ∈ D, |α A| ^ p * G.edgeLovasz e' (restrictVec x A)) * W ^ (p - 1) := by
      have hWp : W ^ p = W * W ^ (p - 1) := by
        calc W ^ p = W ^ (1 : ℝ) * W ^ (p - 1) := by rw [← Real.rpow_add hW_pos, add_sub_cancel]
          _ = W * W ^ (p - 1) := by rw [Real.rpow_one]
      have hW_ne : W ≠ 0 := hW_pos.ne'
      rw [hWp, ← mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun A _ ↦ by field_simp [hW_ne]
    rwa [hl, hr] at hm

private theorem weakNodal_energy_eq_edge {p lam : ℝ} (hp : 1 < p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) {α : Finset V → ℝ}
    (hQp_eq : G.pDirichlet p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      lam * G.lpMuNormPow p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    {e : Finset V} (he : e ∈ G.edges) :
    G.edgeLovasz e (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      (∑ A ∈ G.weakNodalDomains x, |α A| * G.edgeLovasz e (restrictVec x A)) ∧
    (∑ A ∈ G.weakNodalDomains x, |α A| * G.edgeLovasz e (restrictVec x A)) ^ p =
      (∑ A ∈ G.weakNodalDomains x, |α A| ^ p * G.edgeLovasz e (restrictVec x A)) *
        G.edgeLovasz e x ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_ne : p ≠ 1 := hp.ne'
  let D := G.weakNodalDomains x
  let y := ∑ A ∈ D, α A • restrictVec x A
  have hlin_le : ∀ e' : Finset V,
      G.edgeLovasz e' y ≤ ∑ A ∈ D, |α A| * G.edgeLovasz e' (restrictVec x A) := fun e' ↦ by
    simp only [edgeLovasz_def]
    exact lovaszExtension_sum_smul_le (G.edgeCut_empty e') (G.isSymmSubmodular_edgeCut e')
      D α (restrictVec x)
  have hjen_le : ∀ e' ∈ G.edges,
      (∑ A ∈ D, |α A| * G.edgeLovasz e' (restrictVec x A)) ^ p ≤
        (∑ A ∈ D, |α A| ^ p * G.edgeLovasz e' (restrictVec x A)) *
          G.edgeLovasz e' x ^ (p - 1) :=
    fun _ he' ↦ G.weakNodal_edge_jensen_le hp x α he'
  have hrhs_ident : lam * G.lpMuNormPow p y =
      ∑ e' ∈ G.edges, G.edgeScale e' *
        ((∑ A ∈ D, |α A| ^ p * G.edgeLovasz e' (restrictVec x A)) *
          G.edgeLovasz e' x ^ (p - 1)) := by
    rw [isEigenpair_def] at heig
    obtain ⟨_, z, hzp, u, huS, hzu⟩ := heig
    rw [pLaplacian_def] at hzp
    obtain ⟨t, ht, rfl⟩ := hzp
    rw [G.muPowerSignSet_eq_singleton_of_one_lt hp, Set.mem_singleton_iff] at huS
    subst huS
    have hA_pair : ∀ A ∈ D, lam * G.lpMuNormPow p (restrictVec x A) =
        ∑ e' ∈ G.edges, G.edgeScale e' * G.edgeLovasz e' x ^ (p - 1) *
          G.edgeLovasz e' (restrictVec x A) := by
      intro A hA
      have hl : lam * G.lpMuNormPow p (restrictVec x A) =
          ∑ v : V, restrictVec x A v * (lam • fun w ↦ G.mu w * powerSignVec p x w) v := by
        rw [lpMuNormPow_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvA : v ∈ A
        · rw [restrictVec_of_mem x hvA, Pi.smul_apply, smul_eq_mul, powerSignVec_def]
          by_cases hxp : 0 < x v
          · have habs : |x v| = x v := abs_of_pos hxp
            calc lam * (G.mu v * |x v| ^ p)
              _ = lam * (G.mu v * (|x v| ^ (p - 1) * |x v| ^ (1 : ℝ))) := by
                  rw [← Real.rpow_add (abs_pos.mpr hxp.ne'), sub_add_cancel]
              _ = x v * (lam * (G.mu v * |x v| ^ (p - 1))) := by rw [Real.rpow_one, habs]; ring
              _ = _ := by simp [hxp]
          · by_cases hxn : x v < 0
            · have habs : |x v| = -x v := abs_of_neg hxn
              calc lam * (G.mu v * |x v| ^ p)
                _ = lam * (G.mu v * (|x v| ^ (p - 1) * |x v| ^ (1 : ℝ))) := by
                    rw [← Real.rpow_add (abs_pos.mpr hxn.ne), sub_add_cancel]
                _ = x v * (lam * (G.mu v * -(|x v| ^ (p - 1)))) := by
                    rw [Real.rpow_one, habs]; ring
                _ = _ := by simp [hxp, hxn]
            · have hz0 : x v = 0 := le_antisymm (not_lt.mp hxp) (not_lt.mp hxn)
              simp [hz0, Real.zero_rpow hp0.ne']
        · simp [hvA, Real.zero_rpow hp0.ne']
      dsimp only at hzu
      rw [hl, hzu]
      trans ∑ v : V, ∑ e' ∈ G.edges, restrictVec x A v *
          ((G.edgeScale e' * G.edgeLovasz e' x ^ (p - 1)) * t e' v)
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e' _ ↦ by simp [hp1_ne, Pi.smul_apply, smul_eq_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e' he' ↦ ?_
        rw [← G.sum_mul_restrictVec_eq_edgeLovasz he' (ht e' he') (Or.inr hA), Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [G.weakNodal_lpMuNormPow_sum hp0 x α, Finset.mul_sum]
    trans ∑ A ∈ D, ∑ e' ∈ G.edges,
        |α A| ^ p * (G.edgeScale e' * G.edgeLovasz e' x ^ (p - 1) *
          G.edgeLovasz e' (restrictVec x A))
    · refine Finset.sum_congr rfl fun A hA ↦ by
        rw [show lam * (|α A| ^ p * G.lpMuNormPow p (restrictVec x A)) =
          |α A| ^ p * (lam * G.lpMuNormPow p (restrictVec x A)) by ring,
          hA_pair A hA, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ by ring
  have hterm_le : ∀ e' ∈ G.edges,
      G.edgeScale e' * G.edgeLovasz e' y ^ p ≤
        G.edgeScale e' * ((∑ A ∈ D, |α A| ^ p * G.edgeLovasz e' (restrictVec x A)) *
          G.edgeLovasz e' x ^ (p - 1)) := fun e' he' ↦
    mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (G.edgeLovasz_nonneg e' y) (hlin_le e') hp0.le).trans (hjen_le e' he'))
      (G.edgeScale_nonneg e')
  have hsum_eq : ∑ e' ∈ G.edges,
      (G.edgeScale e' * ((∑ A ∈ D, |α A| ^ p * G.edgeLovasz e' (restrictVec x A)) *
        G.edgeLovasz e' x ^ (p - 1)) - G.edgeScale e' * G.edgeLovasz e' y ^ p) = 0 := by
    rw [Finset.sum_sub_distrib, ← hrhs_ident, ← pDirichlet_def, hQp_eq, sub_self]
  have hedge_eq := sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun e' he' ↦ sub_nonneg.mpr (hterm_le e' he')).mp hsum_eq e he)
  have hboth_eq : G.edgeLovasz e y ^ p =
      (∑ A ∈ D, |α A| ^ p * G.edgeLovasz e (restrictVec x A)) * G.edgeLovasz e x ^ (p - 1) :=
    ((mul_right_inj' (G.edgeScale_pos e he).ne').mp hedge_eq).symm
  have hpow_lin_eq : G.edgeLovasz e y ^ p =
      (∑ A ∈ D, |α A| * G.edgeLovasz e (restrictVec x A)) ^ p :=
    le_antisymm (Real.rpow_le_rpow (G.edgeLovasz_nonneg e y) (hlin_le e) hp0.le)
      (hboth_eq ▸ hjen_le e he)
  have hlin_eq : G.edgeLovasz e y = ∑ A ∈ D, |α A| * G.edgeLovasz e (restrictVec x A) := by
    calc G.edgeLovasz e y = (G.edgeLovasz e y ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (G.edgeLovasz_nonneg e y), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = ((∑ A ∈ D, |α A| * G.edgeLovasz e (restrictVec x A)) ^ p) ^ (1 / p) := by
          rw [hpow_lin_eq]
      _ = ∑ A ∈ D, |α A| * G.edgeLovasz e (restrictVec x A) := by
          rw [← Real.rpow_mul (Finset.sum_nonneg fun A _ ↦
            mul_nonneg (abs_nonneg _) (G.edgeLovasz_nonneg e _)),
            mul_one_div_cancel hp0.ne', Real.rpow_one]
  exact ⟨hlin_eq, hpow_lin_eq.symm.trans hboth_eq⟩

/-- **Per-edge tightness on `ξ(x)` (`p > 1`)**: when `Q_p(y) = λ ‖y‖_{p,μ}^p` for
`y = ∑_{A ∈ weakNodalDomains x} α_A x|_A`, every edge `e ∈ G.edges` satisfies subadditivity
equality `f_e(y) = ∑_A |α_A| f_e(x|_A)` and `|α_{A_1}| = |α_{A_2}|` whenever `f_e(x|_{A_1}) > 0`
and `f_e(x|_{A_2}) > 0`. -/
theorem weakNodal_energy_eq_tightness {p lam : ℝ} (hp : 1 < p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) {α : Finset V → ℝ}
    (hQp_eq : G.pDirichlet p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      lam * G.lpMuNormPow p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    {e : Finset V} (he : e ∈ G.edges) :
    G.edgeLovasz e (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      (∑ A ∈ G.weakNodalDomains x, |α A| * G.edgeLovasz e (restrictVec x A)) ∧
    ∀ A₁ ∈ G.weakNodalDomains x, ∀ A₂ ∈ G.weakNodalDomains x,
      0 < G.edgeLovasz e (restrictVec x A₁) → 0 < G.edgeLovasz e (restrictVec x A₂) →
      |α A₁| = |α A₂| := by
  obtain ⟨hlin_eq, hjen_eq⟩ := G.weakNodal_energy_eq_edge hp heig hQp_eq he
  let D := G.weakNodalDomains x
  refine ⟨hlin_eq, fun A₁ hA₁ A₂ hA₂ hpos₁ hpos₂ ↦ ?_⟩
  by_cases hA12 : A₁ = A₂
  · rw [hA12]
  let S_rest := (D.erase A₁).erase A₂
  have hA₂_er : A₂ ∈ D.erase A₁ := Finset.mem_erase.mpr ⟨Ne.symm hA12, hA₂⟩
  let w : Finset V → ℝ := fun A ↦ G.edgeLovasz e (restrictVec x A)
  let W_rest := ∑ A ∈ S_rest, w A
  have hW_rest_nn : 0 ≤ W_rest := Finset.sum_nonneg fun A _ ↦ G.edgeLovasz_nonneg e _
  let U_rest := ∑ A ∈ S_rest, |α A| * w A
  let V_rest := ∑ A ∈ S_rest, |α A| ^ p * w A
  have hsplit_sum : ∀ f : Finset V → ℝ,
      ∑ A ∈ D, f A = f A₁ + f A₂ + ∑ A ∈ S_rest, f A := fun f ↦ by
    rw [← Finset.add_sum_erase D f hA₁, ← Finset.add_sum_erase (D.erase A₁) f hA₂_er, add_assoc]
  let w₁₂ := w A₁ + w A₂
  have hw₁₂_pos : 0 < w₁₂ := add_pos hpos₁ hpos₂
  by_contra hne_abs
  have hnn12 : 0 ≤ |α A₁| * w A₁ + |α A₂| * w A₂ :=
    add_nonneg (mul_nonneg (abs_nonneg _) hpos₁.le) (mul_nonneg (abs_nonneg _) hpos₂.le)
  have hstrict₁₂ : (|α A₁| * w A₁ + |α A₂| * w A₂) ^ p <
      (|α A₁| ^ p * w A₁ + |α A₂| ^ p * w A₂) * w₁₂ ^ (p - 1) := by
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · have h1 := abs_add_rpow_le hp hpos₁.le hpos₂.le (a := |α A₁|) (b := |α A₂|)
      rwa [abs_of_nonneg hnn12, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)] at h1
    · have heq' : abs (abs (α A₁) * w A₁ + abs (α A₂) * w A₂) ^ p =
          (abs (abs (α A₁)) ^ p * w A₁ + abs (abs (α A₂)) ^ p * w A₂) *
            (w A₁ + w A₂) ^ (p - 1) := by
        rwa [abs_of_nonneg hnn12, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)]
      have hiff := (abs_add_rpow_eq_iff hp hpos₁.le hpos₂.le (a := |α A₁|) (b := |α A₂|)).mp heq'
      exact hiff.elim (fun hmul ↦ (mul_ne_zero hpos₁.ne' hpos₂.ne') hmul) hne_abs
  let c₁₂ := (|α A₁| * w A₁ + |α A₂| * w A₂) / w₁₂
  have hc₁₂_nn : 0 ≤ c₁₂ := div_nonneg hnn12 hw₁₂_pos.le
  have hc₁₂_pow : c₁₂ ^ p * w₁₂ = (|α A₁| * w A₁ + |α A₂| * w A₂) ^ p / w₁₂ ^ (p - 1) := by
    rw [Real.div_rpow hnn12 hw₁₂_pos.le]
    have hwp : w₁₂ ^ p = w₁₂ * w₁₂ ^ (p - 1) := by
      calc w₁₂ ^ p = w₁₂ ^ (1 : ℝ) * w₁₂ ^ (p - 1) := by
            rw [← Real.rpow_add hw₁₂_pos, add_sub_cancel]
        _ = w₁₂ * w₁₂ ^ (p - 1) := by rw [Real.rpow_one]
    rw [hwp]; field_simp [hw₁₂_pos.ne', (Real.rpow_pos_of_pos hw₁₂_pos (p - 1)).ne']
  have hc₁₂_lt : c₁₂ ^ p * w₁₂ < |α A₁| ^ p * w A₁ + |α A₂| ^ p * w A₂ := by
    rw [hc₁₂_pow, div_lt_iff₀ (Real.rpow_pos_of_pos hw₁₂_pos (p - 1))]
    exact hstrict₁₂
  rcases eq_or_lt_of_le hW_rest_nn with hWr0 | hWr_pos
  · have hwr_zero : ∀ A ∈ S_rest, w A = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun A _ ↦ G.edgeLovasz_nonneg e _).mp hWr0.symm
    have hU0 : ∑ A ∈ S_rest, |α A| * w A = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by simp [hwr_zero A hA]
    have hV0 : ∑ A ∈ S_rest, |α A| ^ p * w A = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by simp [hwr_zero A hA]
    have hWx : G.edgeLovasz e x = w₁₂ := by
      rw [G.edgeLovasz_eq_sum_weakNodalDomains he x, hsplit_sum w]
      change w A₁ + w A₂ + W_rest = w₁₂
      rw [← hWr0, add_zero]
    rw [hsplit_sum (fun A ↦ |α A| * w A), hsplit_sum (fun A ↦ |α A| ^ p * w A),
      hU0, hV0, add_zero, add_zero, hWx] at hjen_eq
    linarith
  · let c_r := U_rest / W_rest
    have hcr_nn : 0 ≤ c_r :=
      div_nonneg (Finset.sum_nonneg fun A _ ↦ mul_nonneg (abs_nonneg _) (G.edgeLovasz_nonneg e _))
        hWr_pos.le
    have hcr_le : c_r ^ p * W_rest ≤ V_rest := by
      have hj := (convexOn_rpow hp.le).map_sum_le
        (t := S_rest) (w := fun A ↦ w A / W_rest) (p := fun A ↦ |α A|)
        (fun A _ ↦ div_nonneg (G.edgeLovasz_nonneg e _) hWr_pos.le)
        (by rw [← Finset.sum_div, div_self hWr_pos.ne'])
        (fun A _ ↦ Set.mem_Ici.mpr (abs_nonneg _))
      have hm := mul_le_mul_of_nonneg_right hj hWr_pos.le
      dsimp only [smul_eq_mul] at hm
      have hl : (∑ A ∈ S_rest, w A / W_rest * |α A|) ^ p * W_rest = c_r ^ p * W_rest := by
        congr 2; dsimp [c_r, U_rest]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun A _ ↦ by ring
      have hr : (∑ A ∈ S_rest, w A / W_rest * |α A| ^ p) * W_rest = V_rest := by
        dsimp [V_rest]; rw [Finset.sum_mul]
        have hWr_ne : W_rest ≠ 0 := hWr_pos.ne'
        exact Finset.sum_congr rfl fun A _ ↦ by field_simp [hWr_ne]
      rwa [hl, hr] at hm
    have htwo := abs_add_rpow_le hp hw₁₂_pos.le hWr_pos.le (a := c₁₂) (b := c_r)
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hc₁₂_nn hw₁₂_pos.le)
      (mul_nonneg hcr_nn hWr_pos.le)), abs_of_nonneg hc₁₂_nn, abs_of_nonneg hcr_nn] at htwo
    have hlhs_two : c₁₂ * w₁₂ + c_r * W_rest = ∑ A ∈ D, |α A| * w A := by
      rw [hsplit_sum (fun A ↦ |α A| * w A)]
      dsimp [c₁₂, c_r, U_rest]; field_simp [hw₁₂_pos.ne', hWr_pos.ne']
    have hWx : w₁₂ + W_rest = G.edgeLovasz e x := by
      rw [G.edgeLovasz_eq_sum_weakNodalDomains he x, hsplit_sum w]
    rw [hlhs_two, hWx] at htwo
    have hstrict_tot : (c₁₂ ^ p * w₁₂ + c_r ^ p * W_rest) * G.edgeLovasz e x ^ (p - 1) <
        (∑ A ∈ D, |α A| ^ p * w A) * G.edgeLovasz e x ^ (p - 1) := by
      refine mul_lt_mul_of_pos_right ?_
        (Real.rpow_pos_of_pos (hWx ▸ add_pos hw₁₂_pos hWr_pos) _)
      rw [hsplit_sum (fun A ↦ |α A| ^ p * w A)]
      linarith
    linarith

private theorem blockEdgeCut_abs_decomp_of_disjoint {x : V → ℝ} {A₁ A₂ e C : Finset V}
    (hdisj : Disjoint A₁ A₂) (hCe : C ∈ e.image (G.eComp e))
    (habs₁ : ∀ w ∈ C, 0 ≤ x w → w ∈ A₁) (habs₂ : ∀ w ∈ C, x w ≤ 0 → w ∈ A₂)
    (hno_zero : ∀ w ∈ C, x w ≠ 0) {m : ℝ} (hm_pos : 0 < m) (hm_le : ∀ w ∈ C, m ≤ |x w|) :
    lovaszExtension (G.blockEdgeCut e C) (fun w ↦ |x w|) + m * G.edgeCut e (C ∩ A₁) ≤
      lovaszExtension (G.blockEdgeCut e C) (restrictVec x (C ∩ A₁)) +
        lovaszExtension (G.blockEdgeCut e C) (restrictVec x (C ∩ A₂)) := by
  let z₁ : V → ℝ := fun w ↦ if w ∈ C ∩ A₁ then x w - m else 0
  let ind₁ : V → ℝ := fun w ↦ if w ∈ C ∩ A₁ then 1 else 0
  have hpos_CA₁ : ∀ w ∈ C ∩ A₁, 0 < x w := fun w hw ↦ by
    rcases Finset.mem_inter.mp hw with ⟨hwC, hwA₁⟩
    rcases lt_or_gt_of_ne (hno_zero w hwC) with hxn | hxp
    · exact absurd (habs₂ w hwC hxn.le) (Finset.disjoint_left.mp hdisj hwA₁)
    · exact hxp
  have hz₁_nn : ∀ b : V, 0 ≤ z₁ b := fun b ↦ by
    by_cases hb : b ∈ C ∩ A₁
    · simp only [z₁, hb, ↓reduceIte]
      have := hm_le b (Finset.mem_inter.mp hb).1
      rw [abs_of_pos (hpos_CA₁ b hb)] at this; linarith
    · simp only [z₁, hb, ↓reduceIte, le_rfl]
  have hdec₁ : lovaszExtension (G.blockEdgeCut e C) (restrictVec x (C ∩ A₁)) =
      lovaszExtension (G.blockEdgeCut e C) z₁ + m * G.edgeCut e (C ∩ A₁) := by
    obtain ⟨q, hq⟩ := nonempty_lovaszSubdiff (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular (restrictVec x (C ∩ A₁))
    have hc_z₁ : CoordStrictCompatible z₁ (restrictVec x (C ∩ A₁)) := by
      rw [coordStrictCompatible_def]; intro a b hlt
      by_cases ha : a ∈ C ∩ A₁
      · by_cases hb : b ∈ C ∩ A₁
        · simp only [z₁, ha, hb, ↓reduceIte] at hlt
          rw [restrictVec_of_mem _ hb, restrictVec_of_mem _ ha]; linarith
        · rw [restrictVec_of_notMem _ hb, restrictVec_of_mem _ ha]; exact hpos_CA₁ a ha
      · simp only [z₁, ha, ↓reduceIte] at hlt; linarith [hz₁_nn b]
    have hc_ind₁ : CoordStrictCompatible ind₁ (restrictVec x (C ∩ A₁)) := by
      rw [coordStrictCompatible_def]; intro a b hlt
      by_cases ha : a ∈ C ∩ A₁
      · by_cases hb : b ∈ C ∩ A₁
        · simp only [ind₁, ha, hb, ↓reduceIte, lt_self_iff_false] at hlt
        · rw [restrictVec_of_notMem _ hb, restrictVec_of_mem _ ha]; exact hpos_CA₁ a ha
      · by_cases hb : b ∈ C ∩ A₁ <;> simp only [ind₁, ha, hb, ↓reduceIte] at hlt <;> linarith
    have hq_u := sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff hq
    have hq_z := sum_mul_eq_lovaszExtension_of_coordStrictCompatible (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular hc_z₁ hq
    have hq_i := sum_mul_eq_lovaszExtension_of_coordStrictCompatible (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular hc_ind₁ hq
    have hind_val : lovaszExtension (G.blockEdgeCut e C) ind₁ = G.edgeCut e (C ∩ A₁) := by
      dsimp [ind₁]
      rw [lovaszExtension_indicator_of_map_empty (G.blockEdgeCut_empty e C), blockEdgeCut_def,
        Finset.inter_assoc, Finset.inter_comm A₁ C, ← Finset.inter_assoc, Finset.inter_self]
    rw [← hq_u, ← hq_z, ← hind_val, ← hq_i, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ C ∩ A₁
    · simp only [z₁, ind₁, hv, ↓reduceIte, restrictVec_of_mem _ hv]; ring
    · simp only [z₁, ind₁, hv, ↓reduceIte, restrictVec_of_notMem _ hv]; ring
  let z₂ : V → ℝ := fun w ↦ if w ∈ C ∩ A₂ then -x w - m else 0
  let ind₂ : V → ℝ := fun w ↦ if w ∈ C ∩ A₂ then 1 else 0
  have hneg_CA₂ : ∀ w ∈ C ∩ A₂, x w < 0 := fun w hw ↦ by
    rcases Finset.mem_inter.mp hw with ⟨hwC, hwA₂⟩
    rcases lt_or_gt_of_ne (hno_zero w hwC) with hxn | hxp
    · exact hxn
    · exact absurd hwA₂ (Finset.disjoint_left.mp hdisj (habs₁ w hwC hxp.le))
  have hz₂_nn : ∀ b : V, 0 ≤ z₂ b := fun b ↦ by
    by_cases hb : b ∈ C ∩ A₂
    · simp only [z₂, hb, ↓reduceIte]
      have := hm_le b (Finset.mem_inter.mp hb).1
      rw [abs_of_neg (hneg_CA₂ b hb)] at this; linarith
    · simp only [z₂, hb, ↓reduceIte, le_rfl]
  have hdec₂ : lovaszExtension (G.blockEdgeCut e C) z₂ ≤
      lovaszExtension (G.blockEdgeCut e C) (restrictVec x (C ∩ A₂)) := by
    obtain ⟨q, hq⟩ := nonempty_lovaszSubdiff (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular (-(restrictVec x (C ∩ A₂)))
    have hc_z₂ : CoordStrictCompatible z₂ (-(restrictVec x (C ∩ A₂))) := by
      rw [coordStrictCompatible_def]; intro a b hlt
      by_cases ha : a ∈ C ∩ A₂
      · by_cases hb : b ∈ C ∩ A₂
        · simp only [z₂, ha, hb, ↓reduceIte] at hlt
          simp only [Pi.neg_apply, restrictVec_of_mem _ ha, restrictVec_of_mem _ hb]; linarith
        · simp only [Pi.neg_apply, restrictVec_of_mem _ ha, restrictVec_of_notMem _ hb]
          linarith [hneg_CA₂ a ha]
      · simp only [z₂, ha, ↓reduceIte] at hlt; linarith [hz₂_nn b]
    have hc_ind₂ : CoordStrictCompatible ind₂ (-(restrictVec x (C ∩ A₂))) := by
      rw [coordStrictCompatible_def]; intro a b hlt
      by_cases ha : a ∈ C ∩ A₂
      · by_cases hb : b ∈ C ∩ A₂
        · simp only [ind₂, ha, hb, ↓reduceIte, lt_self_iff_false] at hlt
        · simp only [Pi.neg_apply, restrictVec_of_mem _ ha, restrictVec_of_notMem _ hb]
          linarith [hneg_CA₂ a ha]
      · by_cases hb : b ∈ C ∩ A₂ <;> simp only [ind₂, ha, hb, ↓reduceIte] at hlt <;> linarith
    have hq_u := sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff hq
    have hq_z := sum_mul_eq_lovaszExtension_of_coordStrictCompatible (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular hc_z₂ hq
    have hq_i := sum_mul_eq_lovaszExtension_of_coordStrictCompatible (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular hc_ind₂ hq
    have hind_val : lovaszExtension (G.blockEdgeCut e C) ind₂ = G.edgeCut e (C ∩ A₂) := by
      dsimp [ind₂]
      rw [lovaszExtension_indicator_of_map_empty (G.blockEdgeCut_empty e C), blockEdgeCut_def,
        Finset.inter_assoc, Finset.inter_comm A₂ C, ← Finset.inter_assoc, Finset.inter_self]
    rw [lovaszExtension_neg_of_isSymmSubmodular (G.isSymmSubmodular_blockEdgeCut e hCe)] at hq_u
    have heq2 : lovaszExtension (G.blockEdgeCut e C) (restrictVec x (C ∩ A₂)) =
        lovaszExtension (G.blockEdgeCut e C) z₂ + m * G.edgeCut e (C ∩ A₂) := by
      rw [← hq_u, ← hq_z, ← hind_val, ← hq_i, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ C ∩ A₂
      · simp only [z₂, ind₂, hv, ↓reduceIte, Pi.neg_apply, restrictVec_of_mem _ hv]; ring
      · simp only [z₂, ind₂, hv, ↓reduceIte, Pi.neg_apply, restrictVec_of_notMem _ hv]; ring
    linarith [mul_nonneg hm_pos.le (G.edgeCut_nonneg e (C ∩ A₂))]
  have hfC_abs : lovaszExtension (G.blockEdgeCut e C) (fun w ↦ |x w|) =
      lovaszExtension (G.blockEdgeCut e C) (z₁ + z₂) := by
    rw [← lovaszExtension_add_const_of_isSymmSubmodular (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe) (fun w ↦ |x w|) (-m)]
    refine G.lovaszExtension_blockEdgeCut_congr e C fun w hwC ↦ ?_
    rcases lt_or_gt_of_ne (hno_zero w hwC) with hxn | hxp
    · have hwA₂ : w ∈ C ∩ A₂ := Finset.mem_inter.mpr ⟨hwC, habs₂ w hwC hxn.le⟩
      have hnot₁ : w ∉ C ∩ A₁ := fun h ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h).2 (habs₂ w hwC hxn.le)
      simp only [z₁, z₂, hwA₂, hnot₁, ↓reduceIte, Pi.add_apply, abs_of_neg hxn]; ring
    · have hwA₁ : w ∈ C ∩ A₁ := Finset.mem_inter.mpr ⟨hwC, habs₁ w hwC hxp.le⟩
      have hnot₂ : w ∉ C ∩ A₂ := fun h ↦
        Finset.disjoint_left.mp hdisj (habs₁ w hwC hxp.le) (Finset.mem_inter.mp h).2
      simp only [z₁, z₂, hwA₁, hnot₂, ↓reduceIte, Pi.add_apply, abs_of_pos hxp]; ring
  have hsub := (isSubmodular_iff_lovaszExtension_subadditive (G.blockEdgeCut_empty e C)).mp
    (G.isSymmSubmodular_blockEdgeCut e hCe).submodular z₁ z₂
  linarith

/-- **Disjoint `eComp`-bridge coupling (`p > 1`)**: if `A₁ ∈ posWeakNodalDomains x` and
`A₂ ∈ negWeakNodalDomains x` are disjoint (`A₁ ∩ A₂ = ∅`) and both meet some clique block
`C ∈ e.image (G.eComp e)` (`e ∈ G.edges`), then `Q_p(y) = λ ‖y‖_{p,μ}^p` forces `α A₁ = α A₂`. -/
theorem eq_of_disjoint_eComp_bridge {p lam : ℝ} (hp : 1 < p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) {α : Finset V → ℝ}
    (hQp_eq : G.pDirichlet p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) =
      lam * G.lpMuNormPow p (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A))
    {A₁ A₂ e C : Finset V} (hA₁ : A₁ ∈ G.posWeakNodalDomains x)
    (hA₂ : A₂ ∈ G.negWeakNodalDomains x) (hdisj : Disjoint A₁ A₂)
    (he : e ∈ G.edges) (hCe : C ∈ e.image (G.eComp e))
    (hCA₁ : (C ∩ A₁).Nonempty) (hCA₂ : (C ∩ A₂).Nonempty) :
    α A₁ = α A₂ := by
  have hA₁_mem : A₁ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_left _ hA₁
  have hA₂_mem : A₂ ∈ G.weakNodalDomains x :=
    (G.weakNodalDomains_def x).symm ▸ Finset.mem_union_right _ hA₂
  have hA12_ne : A₁ ≠ A₂ := fun h ↦
    Finset.disjoint_left.mp (G.disjoint_pos_neg_weakNodalDomains x) hA₁ (h ▸ hA₂)
  obtain ⟨habs₁, _⟩ := G.clique_posWeakNodal_absorbs he hCe hA₁ hCA₁
  obtain ⟨habs₂, _⟩ := G.clique_negWeakNodal_absorbs he hCe hA₂ hCA₂
  have hno_zero : ∀ w ∈ C, x w ≠ 0 := fun w hwC hw0 ↦
    Finset.disjoint_left.mp hdisj (habs₁ w hwC hw0.ge) (habs₂ w hwC hw0.le)
  obtain ⟨u₁, hu₁⟩ := hCA₁
  obtain ⟨u₂, hu₂⟩ := hCA₂
  rcases Finset.mem_inter.mp hu₁ with ⟨hu₁C, hu₁A₁⟩
  rcases Finset.mem_inter.mp hu₂ with ⟨hu₂C, hu₂A₂⟩
  have hx_u₁ : 0 < x u₁ := lt_of_le_of_ne
    ((mem_nonnegSupport_iff x u₁).mp
      ((G.isMaxConnComponent_def _ A₁ ▸ ((G.mem_posWeakNodalDomains_iff x A₁).mp hA₁).1).2.1 hu₁A₁))
    (hno_zero u₁ hu₁C).symm
  have hx_u₂ : x u₂ < 0 := lt_of_le_of_ne
    ((mem_nonposSupport_iff x u₂).mp
      ((G.isMaxConnComponent_def _ A₂ ▸ ((G.mem_negWeakNodalDomains_iff x A₂).mp hA₂).1).2.1 hu₂A₂))
    (hno_zero u₂ hu₂C)
  have hfC₁_pos : 0 < lovaszExtension (G.blockEdgeCut e C) (restrictVec x A₁) :=
    G.lovaszExtension_blockEdgeCut_pos_of_ne hCe hu₁C hu₂C
      (by
        have hnot₂ : u₂ ∉ A₁ := Finset.disjoint_right.mp hdisj hu₂A₂
        rw [restrictVec_of_notMem x hnot₂, restrictVec_of_mem x hu₁A₁]; exact hx_u₁)
  have hfC₂_pos : 0 < lovaszExtension (G.blockEdgeCut e C) (restrictVec x A₂) :=
    G.lovaszExtension_blockEdgeCut_pos_of_ne hCe hu₁C hu₂C
      (by
        have hnot₁ : u₁ ∉ A₂ := Finset.disjoint_left.mp hdisj hu₁A₁
        rw [restrictVec_of_notMem x hnot₁, restrictVec_of_mem x hu₂A₂]; exact hx_u₂)
  have hfe_ge : ∀ z : V → ℝ, lovaszExtension (G.blockEdgeCut e C) z ≤ G.edgeLovasz e z :=
    fun z ↦ by
      rw [G.edgeLovasz_eq_sum_eComp e z]
      exact Finset.single_le_sum (fun C' hC' ↦
        lovaszExtension_nonneg_of_isSymmSubmodular (G.blockEdgeCut_empty e C')
          (G.isSymmSubmodular_blockEdgeCut e hC') z) hCe
  obtain ⟨hlin_eq, habs_eq_fn⟩ := G.weakNodal_energy_eq_tightness hp heig hQp_eq he
  have habs_eq : |α A₁| = |α A₂| :=
    habs_eq_fn A₁ hA₁_mem A₂ hA₂_mem (hfC₁_pos.trans_le (hfe_ge _))
      (hfC₂_pos.trans_le (hfe_ge _))
  by_contra hne_α
  have hneg_α : α A₂ = -α A₁ :=
    (abs_eq_abs.mp habs_eq.symm).resolve_left (Ne.symm hne_α)
  have hα₁_ne : α A₁ ≠ 0 := fun h0 ↦ hne_α (by simp [h0, hneg_α])
  let y := ∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A
  have hy_on_C : ∀ w ∈ C, y w = (α A₁ • fun z ↦ |x z|) w := by
    intro w hwC
    change (∑ A ∈ G.weakNodalDomains x, α A • restrictVec x A) w = α A₁ * |x w|
    rw [Finset.sum_apply]
    rcases lt_or_gt_of_ne (hno_zero w hwC) with hxn | hxp
    · have hwA₂ : w ∈ A₂ := habs₂ w hwC hxn.le
      rw [Finset.sum_eq_single A₂, abs_of_neg hxn]
      · simp [hwA₂, hneg_α]
      · intro B hB hBA₂
        have hnot : w ∉ B := fun hwB ↦
          hxn.ne (G.apply_eq_zero_of_mem_inter_weakNodalDomains hB hA₂_mem hBA₂ hwB hwA₂)
        simp [hnot]
      · intro hn; exact absurd hA₂_mem hn
    · have hwA₁ : w ∈ A₁ := habs₁ w hwC hxp.le
      rw [Finset.sum_eq_single A₁, abs_of_pos hxp]
      · simp [hwA₁]
      · intro B hB hBA₁
        have hnot : w ∉ B := fun hwB ↦
          hxp.ne' (G.apply_eq_zero_of_mem_inter_weakNodalDomains hB hA₁_mem hBA₁ hwB hwA₁)
        simp [hnot]
      · intro hn; exact absurd hA₁_mem hn
  let m := C.inf' ⟨u₁, hu₁C⟩ (fun w ↦ |x w|)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun w hwC ↦ abs_pos.mpr (hno_zero w hwC)
  have hdecomp := G.blockEdgeCut_abs_decomp_of_disjoint hdisj hCe habs₁ habs₂ hno_zero hm_pos
    (fun w hwC ↦ Finset.inf'_le _ hwC)
  have hcut₁_pos : 0 < G.edgeCut e (C ∩ A₁) := by
    obtain ⟨a₀, ha₀e, hC_eq⟩ := Finset.mem_image.mp hCe
    have hins : G.EdgeInseparable e u₁ u₂ :=
      ((G.mem_eComp_iff ha₀e).mp (hC_eq ▸ hu₁C)).symm.trans
        ((G.mem_eComp_iff ha₀e).mp (hC_eq ▸ hu₂C))
    exact (G.edgeInseparable_def e u₁ u₂ ▸ hins).2.2 (C ∩ A₁)
      (Finset.inter_subset_left.trans (hC_eq ▸ G.eComp_subset e a₀))
      (Finset.mem_inter.mpr ⟨hu₁C, hu₁A₁⟩)
      (fun h ↦ Finset.disjoint_right.mp hdisj hu₂A₂ (Finset.mem_inter.mp h).2)
  have hfC_strict : lovaszExtension (G.blockEdgeCut e C) y <
      ∑ A ∈ G.weakNodalDomains x,
        |α A| * lovaszExtension (G.blockEdgeCut e C) (restrictVec x A) := by
    rw [G.lovaszExtension_blockEdgeCut_congr e C hy_on_C,
      lovaszExtension_smul_abs (G.isSymmSubmodular_blockEdgeCut e hCe)]
    have hr₁ : lovaszExtension (G.blockEdgeCut e C) (restrictVec x (C ∩ A₁)) =
        lovaszExtension (G.blockEdgeCut e C) (restrictVec x A₁) :=
      G.lovaszExtension_blockEdgeCut_congr e C fun w hwC ↦ by
        by_cases hwA : w ∈ A₁ <;> simp [hwC, hwA]
    have hr₂ : lovaszExtension (G.blockEdgeCut e C) (restrictVec x (C ∩ A₂)) =
        lovaszExtension (G.blockEdgeCut e C) (restrictVec x A₂) :=
      G.lovaszExtension_blockEdgeCut_congr e C fun w hwC ↦ by
        by_cases hwA : w ∈ A₂ <;> simp [hwC, hwA]
    have hstrict_sum : |α A₁| * lovaszExtension (G.blockEdgeCut e C) (fun w ↦ |x w|) <
        |α A₁| * lovaszExtension (G.blockEdgeCut e C) (restrictVec x A₁) +
          |α A₂| * lovaszExtension (G.blockEdgeCut e C) (restrictVec x A₂) := by
      rw [← habs_eq, ← hr₁, ← hr₂]
      have hlt_inner : lovaszExtension (G.blockEdgeCut e C) (fun w ↦ |x w|) <
          lovaszExtension (G.blockEdgeCut e C) (restrictVec x (C ∩ A₁)) +
            lovaszExtension (G.blockEdgeCut e C) (restrictVec x (C ∩ A₂)) := by
        linarith [hdecomp, mul_pos hm_pos hcut₁_pos]
      have hmul_lt := mul_lt_mul_of_pos_left hlt_inner (abs_pos.mpr hα₁_ne)
      linarith
    refine hstrict_sum.trans_le ?_
    have hpair_sub : ({A₁, A₂} : Finset (Finset V)) ⊆ G.weakNodalDomains x := by
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB₂
      · exact hA₁_mem
      · exact (Finset.mem_singleton.mp hB₂) ▸ hA₂_mem
    have hpair_eq := Finset.sum_pair (f := fun A ↦
      |α A| * lovaszExtension (G.blockEdgeCut e C) (restrictVec x A)) hA12_ne
    rw [← hpair_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun B _ _ ↦
      mul_nonneg (abs_nonneg _)
        (lovaszExtension_nonneg_of_isSymmSubmodular (G.blockEdgeCut_empty e C)
          (G.isSymmSubmodular_blockEdgeCut e hCe) _)
  have hall_le : ∀ C' ∈ e.image (G.eComp e),
      lovaszExtension (G.blockEdgeCut e C') y ≤
        ∑ A ∈ G.weakNodalDomains x,
          |α A| * lovaszExtension (G.blockEdgeCut e C') (restrictVec x A) := fun C' hC' ↦
    lovaszExtension_sum_smul_le (G.blockEdgeCut_empty e C')
      (G.isSymmSubmodular_blockEdgeCut e hC') (G.weakNodalDomains x) α (restrictVec x)
  have hsum_lt := Finset.sum_lt_sum hall_le ⟨C, hCe, hfC_strict⟩
  have hrhs_swap : (∑ C' ∈ e.image (G.eComp e), ∑ A ∈ G.weakNodalDomains x,
      |α A| * lovaszExtension (G.blockEdgeCut e C') (restrictVec x A)) =
      ∑ A ∈ G.weakNodalDomains x, |α A| * G.edgeLovasz e (restrictVec x A) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.mul_sum, ← G.edgeLovasz_eq_sum_eComp]
  rw [← G.edgeLovasz_eq_sum_eComp e y, hrhs_swap] at hsum_lt
  linarith

end WeakNodalClique

end SubmodularHypergraph
