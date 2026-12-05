module

public import PaperLib.Combinatorics.SubmodularHypergraph.PLaplacian

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Eigenpair Characterizations for Submodular Hypergraph `p`-Laplacians

This file establishes the nonlinear eigenpair theory of the set-valued `p`-Laplacian `△_p` on
finite submodular hypergraphs, characterizing zero-eigenvalue eigenvectors on connected hypergraphs
and proving the variational equivalences between `△_p`-eigenpairs, critical points of the sphere
restriction `Q_p|_{𝒮_{p,μ}}` via metric projection onto the geometric Bouligand tangent cone
`T_x(𝒮_{p,μ})`, and Clarke critical points of the Rayleigh quotient `R_p`.

## Main declarations

* `SubmodularHypergraph.IsEigenpair`: nonlinear eigenpair relation `△_p(x) ∩ (λ • U φ_p(x)) ≠ ∅`
  for `x ≠ 0`.
* `SubmodularHypergraph.sphereTangentCone`, `SubmodularHypergraph.IsSphereCriticalPoint`,
  `SubmodularHypergraph.IsRayleighCriticalPoint`: geometric Bouligand tangent cone `T_x(𝒮_{p,μ})`,
  sphere critical points of `Q_p|_{𝒮_{p,μ}}`, and Clarke critical points `0 ∈ ∂^C R_p(x)`.
* `SubmodularHypergraph.eq_const_of_isEigenpair_zero`,
  `SubmodularHypergraph.isEigenpair_iff_isSphereCriticalPoint`,
  `SubmodularHypergraph.isEigenpair_iff_isRayleighCriticalPoint_of_one_lt`,
  `SubmodularHypergraph.isEigenpair_of_isRayleighCriticalPoint_one`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Finset InnerProductSpace Pointwise Topology

namespace SubmodularHypergraph

/-! ### Nonlinear `△_p`-eigenpairs, zero-eigenvalue constants, and variational equivalences -/

section EigenpairsAndCriticalPoints

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- `(lam, x)` is an *eigenpair* of the set-valued `p`-Laplacian `△_p` if `x ≠ 0` and
`△_p(x) ∩ (lam • U φ_p(x)) ≠ ∅`. -/
def IsEigenpair (p lam : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ (G.pLaplacian p x ∩ (lam • G.muPowerSignSet p x)).Nonempty

/-- Definitional formula for `SubmodularHypergraph.IsEigenpair`. -/
theorem isEigenpair_def (p lam : ℝ) (x : V → ℝ) :
    G.IsEigenpair p lam x =
      (x ≠ 0 ∧ (G.pLaplacian p x ∩ (lam • G.muPowerSignSet p x)).Nonempty) := rfl

/-- Positive scalar invariance of `IsEigenpair` (`1 ≤ p`, `0 < t`). -/
theorem isEigenpair_smul_pos {p lam t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) :
    G.IsEigenpair p lam (t • x) := by
  obtain ⟨hx, y, hyL, u, huS, hyu⟩ := heig
  refine ⟨smul_ne_zero ht.ne' hx, t ^ (p - 1) • y, ?_, t ^ (p - 1) • u, ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hyL
    refine ⟨q, fun e he ↦ ?_, ?_⟩
    · rw [edgeSubdiff_def, lovaszSubdiff_smul_of_ne_zero (G.edgeCut_empty e)
        (G.edgeCut_symmSubmodular e he) ht.ne', realSignSet_of_pos ht]
      exact ⟨1, rfl, q e, hq e he, (one_smul ℝ (q e)).symm⟩
    · ext v
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hp1 : p = 1
      · subst hp1; simp
      · simp only [hp1, ↓reduceIte, G.edgeLovasz_smul, abs_of_pos ht,
          Real.mul_rpow ht.le (G.edgeLovasz_nonneg e x)]
        ring
  · obtain ⟨s, hs, hu_eq⟩ := huS
    refine ⟨t ^ (p - 1) • s, ?_, fun v ↦ by simp [hu_eq v]; ring⟩
    simp only [powerSignSet_def, Set.mem_ofPred_eq] at hs ⊢
    intro v
    have hsign_eq : realSignSet (t * x v) = realSignSet (x v) := by
      by_cases hxpos : 0 < x v
      · rw [realSignSet_of_pos (mul_pos ht hxpos), realSignSet_of_pos hxpos]
      · by_cases hxneg : x v < 0
        · rw [realSignSet_of_neg (mul_neg_of_pos_of_neg ht hxneg), realSignSet_of_neg hxneg]
        · have hxz : x v = 0 := le_antisymm (not_lt.mp hxpos) (not_lt.mp hxneg)
          simp [hxz]
    by_cases hp1 : p = 1
    · subst hp1; simpa [Pi.smul_apply, hsign_eq] using hs v
    · simp only [hp1, ↓reduceIte] at hs ⊢
      obtain ⟨η, hη, hsv⟩ := hs v
      refine ⟨η, by simpa [Pi.smul_apply, smul_eq_mul, hsign_eq] using hη, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht, hsv,
        Real.mul_rpow ht.le (abs_nonneg (x v))]
      ring
  · rw [← hyu, smul_comm]

/-- Every eigenpair `(lam, x)` (`1 ≤ p`) satisfies `lam = G.pRayleigh p x`. -/
theorem rayleigh_eq_of_isEigenpair {p lam : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) :
    lam = G.pRayleigh p x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hx, y, hyL, u, huS, hyu⟩ := heig
  have h1 := G.sum_mul_eq_pDirichlet_of_mem_pLaplacian hp hyL
  have h2 := G.sum_mul_eq_lpMuNormPow_of_mem_muPowerSignSet hp huS
  have hyu' : lam • u = y := hyu
  have h3 : ∑ v : V, x v * y v = lam * ∑ v : V, x v * u v := by
    rw [← hyu', Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
  have hpos := G.lpMuNormPow_pos_of_ne_zero hp0 hx
  rw [h1, h2] at h3
  rw [pRayleigh_def, eq_div_iff hpos.ne']
  linarith

/-- Every nonzero constant vector `fun _ ↦ c` (`c ≠ 0`) is a `0`-eigenpair of `△_p`. -/
theorem isEigenpair_zero_const [Nonempty V] {p c : ℝ} (hc : c ≠ 0) :
    G.IsEigenpair p 0 (fun _ : V ↦ c) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : (fun _ : V ↦ c) ≠ 0 := fun h ↦ hc (congrFun h v₀)
  refine ⟨hne, 0, ?_, ?_⟩
  · refine ⟨fun _ ↦ 0, fun e he ↦ ?_, by simp⟩
    rw [edgeSubdiff_def,
      mem_lovaszSubdiff_iff_mem_basePolyhedron (G.edgeCut_empty e) (G.isSubmodular_edgeCut e)]
    refine ⟨zero_mem_basePolyhedron_of_isSymmSubmodular (G.edgeCut_empty e)
      (G.edgeCut_symmSubmodular e he), ?_⟩
    have hconst : lovaszExtension (G.edgeCut e) (0 + fun _ ↦ c) =
        lovaszExtension (G.edgeCut e) 0 :=
      lovaszExtension_add_const_of_isSymmSubmodular (G.edgeCut_empty e)
        (G.edgeCut_symmSubmodular e he) 0 c
    rw [zero_add, lovaszExtension_zero] at hconst
    simp [hconst]
  · obtain ⟨u, hu⟩ := G.nonempty_muPowerSignSet p (fun _ ↦ c)
    exact ⟨u, hu, zero_smul ℝ u⟩

/-- On a connected submodular hypergraph `G`, every `△_p`-eigenvector (`1 ≤ p`) with eigenvalue
`0` is a constant vector on `V`. -/
theorem eq_const_of_isEigenpair_zero (hconn : G.IsConnected) {p : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (heig : G.IsEigenpair p 0 x) :
    ∃ c : ℝ, x = fun _ ↦ c := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact ⟨0, funext fun v ↦ hE.elim v⟩
  obtain ⟨v₀⟩ := hNE
  have hQ0 : G.pDirichlet p x = 0 := by
    have hray := (G.rayleigh_eq_of_isEigenpair hp heig).symm
    rw [pRayleigh_def, div_eq_zero_iff] at hray
    exact hray.resolve_right (G.lpMuNormPow_pos_of_ne_zero hp0 heig.1).ne'
  have hfe0 : ∀ e ∈ G.edges, G.edgeLovasz e x = 0 := by
    rw [pDirichlet_def, Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (G.edgeScale_nonneg e) (Real.rpow_nonneg (G.edgeLovasz_nonneg e x) p)] at hQ0
    intro e he
    have hm := hQ0 e he
    rcases mul_eq_zero.mp hm with hs | hr
    · linarith [G.edgeScale_pos e he]
    · exact (Real.rpow_eq_zero (G.edgeLovasz_nonneg e x) hp0.ne').mp hr
  have hadj_eq : ∀ u w : V, G.effectiveGraph.Adj u w → x u = x w := by
    intro u w hadj
    obtain ⟨_, e, he, hins⟩ := hadj
    suffices ∀ a b : V, G.EdgeInseparable e a b → ¬ x b < x a by
      exact le_antisymm (not_lt.mp (this u w hins)) (not_lt.mp (this w u hins.symm))
    intro a b hab hlt
    have hpos_card : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos_card.ne'
    obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone x
    let σ : Fin (m + 1) ≃ V := (finCongr hm.symm).trans σ₀
    have hσ : Antitone (x ∘ σ) := fun i j hij ↦ hσ₀ (by simpa [σ] using hij)
    let J : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ x b < x (σ i)
    have haJ : σ.symm a ∈ J := by
      simp [J, hlt]
    let k₀ : Fin (m + 1) := J.max' ⟨σ.symm a, haJ⟩
    have hk₀_lt_b : k₀ < σ.symm b := by
      by_contra hge
      push Not at hge
      have hxb : x b < x (σ k₀) := (Finset.mem_filter.mp (Finset.max'_mem J _)).2
      have hle : x (σ k₀) ≤ x (σ (σ.symm b)) := hσ hge
      rw [Equiv.apply_symm_apply] at hle
      linarith
    have hk₀_lt_m : k₀.val < m := by
      have hb_le : (σ.symm b).val ≤ m := Nat.lt_succ_iff.mp (σ.symm b).isLt
      exact lt_of_lt_of_le (Fin.lt_def.mp hk₀_lt_b) hb_le
    let j : Fin m := ⟨k₀.val, hk₀_lt_m⟩
    have hjk₀ : j.castSucc = k₀ := Fin.ext rfl
    have hsucc_notMem : j.succ ∉ J := by
      intro hmem
      have hle := Finset.le_max' J j.succ hmem
      have hjv : j.val = k₀.val := rfl
      rw [Fin.le_def, Fin.val_succ, hjv] at hle
      omega
    have hxb_ge : x (σ j.succ) ≤ x b := by
      simpa [J] using hsucc_notMem
    have hxb_lt : x b < x (σ j.castSucc) := by
      rw [hjk₀]
      exact (Finset.mem_filter.mp (Finset.max'_mem J _)).2
    have hdiff_pos : 0 < x (σ j.castSucc) - x (σ j.succ) := by linarith
    let S := chainPrefix σ j.castSucc.succ
    have haS : a ∈ S ∩ e := by
      refine Finset.mem_inter.mpr ⟨mem_chainPrefix_iff.mpr ?_, hab.1⟩
      have hle := Finset.le_max' J (σ.symm a) haJ
      rw [Fin.val_succ, hjk₀]
      exact Nat.lt_succ_of_le (Fin.le_def.mp hle)
    have hbS : b ∉ S ∩ e := by
      intro hb_mem
      have hlt' := mem_chainPrefix_iff.mp (Finset.mem_inter.mp hb_mem).1
      rw [Fin.val_succ, hjk₀] at hlt'
      have hlt_b : k₀.val < (σ.symm b).val := Fin.lt_def.mp hk₀_lt_b
      omega
    have hcut_pos : 0 < G.edgeCut e S := by
      rw [← G.edgeCut_inter e S]
      exact hab.2.2 (S ∩ e) Finset.inter_subset_right haS hbS
    have hchoq := hfe0 e he
    rw [edgeLovasz_def, lovaszExtension_eq_sum_chainPrefix (G.edgeCut_empty e) σ hσ,
      G.edgeCut_univ, mul_zero, add_zero] at hchoq
    have hterm_le : (x (σ j.castSucc) - x (σ j.succ)) * G.edgeCut e S ≤ 0 := by
      rw [← hchoq]
      exact Finset.single_le_sum
        (f := fun i : Fin m ↦
          (x (σ i.castSucc) - x (σ i.succ)) * G.edgeCut e (chainPrefix σ i.castSucc.succ))
        (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (by exact hσ (Fin.castSucc_le_succ i)))
          (G.edgeCut_nonneg e _))
        (Finset.mem_univ j)
    linarith [mul_pos hdiff_pos hcut_pos]
  have hreach_eq : ∀ v : V, G.effectiveGraph.Reachable v₀ v → x v = x v₀ := by
    intro v ⟨walk⟩
    induction walk with
    | nil => rfl
    | @cons a b c hab _ ih => exact ih.trans (hadj_eq b a hab.symm)
  have hconn_eff := (@isConnected_iff_effectiveGraph_connected V _ _ G ⟨v₀⟩).mp hconn
  exact ⟨x v₀, funext fun v ↦ hreach_eq v (hconn_eff v₀ v)⟩

/-- Geometric Bouligand (contingent) tangent cone of `G.lpMuSphereEuc p` at `x`:
`d ∈ T_x(𝒮_{p,μ})` if and only if there exist `t_n → 0^+` and `d_n → d` with
`x + t_n • d_n ∈ 𝒮_{p,μ}` for all `n`. -/
def sphereTangentCone (p : ℝ) (x : EuclideanSpace ℝ V) : Set (EuclideanSpace ℝ V) :=
  {d : EuclideanSpace ℝ V | ∃ (t : ℕ → ℝ) (seq : ℕ → EuclideanSpace ℝ V),
    (∀ n, 0 < t n) ∧ Filter.Tendsto t Filter.atTop (𝓝 0) ∧
    Filter.Tendsto seq Filter.atTop (𝓝 d) ∧ ∀ n, x + t n • seq n ∈ G.lpMuSphereEuc p}

/-- Definitional formula for `SubmodularHypergraph.sphereTangentCone`. -/
theorem sphereTangentCone_def (p : ℝ) (x : EuclideanSpace ℝ V) :
    G.sphereTangentCone p x =
      {d : EuclideanSpace ℝ V | ∃ (t : ℕ → ℝ) (seq : ℕ → EuclideanSpace ℝ V),
        (∀ n, 0 < t n) ∧ Filter.Tendsto t Filter.atTop (𝓝 0) ∧
        Filter.Tendsto seq Filter.atTop (𝓝 d) ∧ ∀ n, x + t n • seq n ∈ G.lpMuSphereEuc p} := rfl

/-- `x ∈ 𝒮_{p,μ}` is a *critical point* of `Q_p|_{𝒮_{p,μ}}` if there exists `σ ∈ ∂^C Q_p(x)` whose
Euclidean metric projection onto `G.sphereTangentCone p x` is `0` (`dist σ 0 ≤ dist σ d` for all
`d ∈ T_x(𝒮_{p,μ})`). -/
def IsSphereCriticalPoint (p : ℝ) (x : EuclideanSpace ℝ V) : Prop :=
  x ∈ G.lpMuSphereEuc p ∧
    ∃ σ ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) x,
      ∀ d ∈ G.sphereTangentCone p x, dist σ 0 ≤ dist σ d

/-- Definitional formula for `SubmodularHypergraph.IsSphereCriticalPoint`. -/
theorem isSphereCriticalPoint_def (p : ℝ) (x : EuclideanSpace ℝ V) :
    G.IsSphereCriticalPoint p x =
      (x ∈ G.lpMuSphereEuc p ∧
        ∃ σ ∈ VariationalAnalysis.clarkeGradSubdiff
          (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) x,
          ∀ d ∈ G.sphereTangentCone p x, dist σ 0 ≤ dist σ d) := rfl

/-- `x ≠ 0` is a *critical point* of the Rayleigh quotient `R_p` if `0 ∈ ∂^C R_p(x)`. -/
def IsRayleighCriticalPoint (p : ℝ) (x : EuclideanSpace ℝ V) : Prop :=
  x ≠ 0 ∧ (0 : EuclideanSpace ℝ V) ∈ VariationalAnalysis.clarkeGradSubdiff
    (fun z : EuclideanSpace ℝ V ↦ G.pRayleigh p z.ofLp) x

/-- Definitional formula for `SubmodularHypergraph.IsRayleighCriticalPoint`. -/
theorem isRayleighCriticalPoint_def (p : ℝ) (x : EuclideanSpace ℝ V) :
    G.IsRayleighCriticalPoint p x =
      (x ≠ 0 ∧ (0 : EuclideanSpace ℝ V) ∈ VariationalAnalysis.clarkeGradSubdiff
        (fun z : EuclideanSpace ℝ V ↦ G.pRayleigh p z.ofLp) x) := rfl

private theorem cone_proj_zero_iff {W : Type*} [Fintype W] {K : Set (EuclideanSpace ℝ W)}
    (hcone : ∀ c : ℝ, 0 < c → ∀ d ∈ K, c • d ∈ K) (σ : EuclideanSpace ℝ W) :
    (∀ d ∈ K, dist σ 0 ≤ dist σ d) ↔ ∀ d ∈ K, ⟪σ, d⟫_ℝ ≤ 0 := by
  constructor
  · intro h d hd
    by_contra hpos
    push Not at hpos
    by_cases hd0 : d = 0
    · subst hd0; simp at hpos
    have hd_sq : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
    let c : ℝ := ⟪σ, d⟫_ℝ / ‖d‖ ^ 2
    have hc : 0 < c := div_pos hpos hd_sq
    have hle := h (c • d) (hcone c hc d hd)
    rw [dist_zero_right, dist_eq_norm] at hle
    have hsq : ‖σ‖ ^ 2 ≤ ‖σ - c • d‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow,
      real_inner_smul_right] at hsq
    have hcalc : c ^ 2 * ‖d‖ ^ 2 - 2 * (c * ⟪σ, d⟫_ℝ) = -(⟪σ, d⟫_ℝ ^ 2 / ‖d‖ ^ 2) := by
      dsimp [c]; field_simp [hd_sq.ne']; ring
    have hneg : 0 < ⟪σ, d⟫_ℝ ^ 2 / ‖d‖ ^ 2 := div_pos (sq_pos_of_pos hpos) hd_sq
    linarith
  · intro h d hd
    rw [dist_zero_right, dist_eq_norm]
    have hsq : ‖σ‖ ^ 2 ≤ ‖σ - d‖ ^ 2 := by
      rw [norm_sub_sq_real]
      linarith [h d hd, sq_nonneg ‖d‖]
    rw [sq, sq] at hsq
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq

private theorem sphereTangentCone_smul {p : ℝ} {x d : EuclideanSpace ℝ V} {c : ℝ}
    (hc : 0 < c) (hd : d ∈ G.sphereTangentCone p x) :
    c • d ∈ G.sphereTangentCone p x := by
  obtain ⟨t, seq, ht, ht0, hseq, hmem⟩ := hd
  refine ⟨fun n ↦ t n / c, fun n ↦ c • seq n, fun n ↦ div_pos (ht n) hc, ?_,
    hseq.const_smul c, fun n ↦ ?_⟩
  · simpa [zero_div] using ht0.div_const c
  · have heq : (t n / c) • (c • seq n) = t n • seq n := by
      rw [smul_smul, div_mul_cancel₀ _ hc.ne']
    rw [heq]; exact hmem n

private theorem mem_sphereTangentCone_of_one_lt_iff {p : ℝ} (hp : 1 < p)
    {x d : EuclideanSpace ℝ V} (hx : x ∈ G.lpMuSphereEuc p) :
    d ∈ G.sphereTangentCone p x ↔
      ⟪WithLp.toLp 2 (fun v ↦ G.mu v * powerSignVec p x.ofLp v), d⟫_ℝ = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v ↦ G.mu v * powerSignVec p x.ofLp v)
  have hfderiv := (G.hasStrictFDerivAt_lpMuNormPow_of_one_lt hp x).hasFDerivAt
  have hpu : WithLp.toLp 2 (fun v ↦ p * (G.mu v * powerSignVec p x.ofLp v)) = p • u := by
    ext v; simp [u]
  rw [hpu] at hfderiv
  constructor
  · rintro ⟨t, seq, ht, ht0, hseq, hmem⟩
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (G.lpMuNormPow p (x + t n • seq n).ofLp - G.lpMuNormPow p x.ofLp) / t n)
        Filter.atTop (𝓝 ⟪p • u, d⟫_ℝ) := by
      have hdiff_o := hfderiv.isLittleO.comp_tendsto
        (show Filter.Tendsto (fun n ↦ x + t n • seq n) Filter.atTop (𝓝 x) by
          simpa using tendsto_const_nhds.add (ht0.smul hseq))
      rw [Asymptotics.isLittleO_iff] at hdiff_o
      have hrem : Filter.Tendsto
          (fun n : ℕ ↦ (G.lpMuNormPow p (x + t n • seq n).ofLp - G.lpMuNormPow p x.ofLp -
            ⟪p • u, t n • seq n⟫_ℝ) / t n) Filter.atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨B, hB⟩ := hseq.norm.isBoundedUnder_le
        let M : ℝ := max B 0 + 1
        have hM : 0 < M := by positivity
        filter_upwards [hdiff_o (div_pos hε hM), hB] with n hn hnb
        have htn := ht n
        have hsub : x + t n • seq n - x = t n • seq n := add_sub_cancel_left _ _
        simp only [Function.comp_apply, innerSL_apply_apply] at hn
        rw [hsub, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos htn] at hn
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htn, div_lt_iff₀ htn]
        have hnb' : ‖seq n‖ ≤ B := hnb
        have hseq_lt : ‖seq n‖ < M := by dsimp [M]; linarith [le_max_left B 0, hnb']
        calc |G.lpMuNormPow p (x + t n • seq n).ofLp - G.lpMuNormPow p x.ofLp -
              ⟪p • u, t n • seq n⟫_ℝ|
          _ ≤ (ε / M) * (t n * ‖seq n‖) := hn
          _ = t n * ((ε / M) * ‖seq n‖) := by ring
          _ < t n * ((ε / M) * M) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hseq_lt (div_pos hε hM)) htn
          _ = ε * t n := by rw [div_mul_cancel₀ ε hM.ne', mul_comm]
      have hlin : Filter.Tendsto (fun n : ℕ ↦ ⟪p • u, seq n⟫_ℝ) Filter.atTop (𝓝 ⟪p • u, d⟫_ℝ) :=
        ((innerSL ℝ (p • u)).continuous.tendsto d).comp hseq
      have hsum := hrem.add hlin
      rw [zero_add] at hsum
      refine hsum.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      have htn := (ht n).ne'
      rw [real_inner_smul_right]
      field_simp [htn]
      ring
    have hzero : ∀ n, (G.lpMuNormPow p (x + t n • seq n).ofLp - G.lpMuNormPow p x.ofLp) / t n =
        0 := by
      intro n
      rw [(G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp0).mp (hmem n),
        (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp0).mp hx, sub_self, zero_div]
    have h0 := tendsto_nhds_unique hlim
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hzero n).symm)
    rw [real_inner_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_left hp0.ne'
  · intro north
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have ht : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
    have ht0 : Filter.Tendsto t Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hnorm_tend : Filter.Tendsto (fun n ↦ G.lpMuNorm p (x + t n • d).ofLp) Filter.atTop
        (𝓝 1) := by
      have hc : Continuous (fun z : EuclideanSpace ℝ V ↦ G.lpMuNorm p z.ofLp) :=
        (G.continuous_lpMuNorm hp0).comp (PiLp.continuous_ofLp 2 _)
      have h1 : G.lpMuNorm p x.ofLp = 1 := hx
      rw [← h1]
      exact (hc.tendsto x).comp (by simpa using tendsto_const_nhds.add (ht0.smul_const d))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hnorm_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    let t' : ℕ → ℝ := fun n ↦ t (n + N)
    let z : ℕ → EuclideanSpace ℝ V :=
      fun n ↦ (G.lpMuNorm p (x + t' n • d).ofLp)⁻¹ • (x + t' n • d)
    let seq : ℕ → EuclideanSpace ℝ V := fun n ↦ (t' n)⁻¹ • (z n - x)
    refine ⟨t', seq, fun n ↦ ht (n + N), ht0.comp ( Filter.tendsto_add_atTop_nat N ), ?_,
      fun n ↦ ?_⟩
    · have hslope_norm : Filter.Tendsto
          (fun s : ℝ ↦ (G.lpMuNorm p (x + s • d).ofLp - 1) / s) (𝓝[≠] 0) (𝓝 0) := by
        have hcomp : HasDerivAt (fun s : ℝ ↦ G.lpMuNorm p (x + s • d).ofLp) 0 (0 : ℝ) := by
          have hd1 : HasDerivAt (fun s : ℝ ↦ G.lpMuNormPow p (x + s • d).ofLp) 0 (0 : ℝ) := by
            have hlin_d : HasDerivAt (fun s : ℝ ↦ x + s • d) d (0 : ℝ) := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
            have hfderiv' : HasFDerivAt
                (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow p z.ofLp)
                (innerSL ℝ (p • u)) (x + (0 : ℝ) • d) := by simpa using hfderiv
            have north' : ⟪u, d⟫_ℝ = 0 := north
            have hc := hfderiv'.comp_hasDerivAt (0 : ℝ) hlin_d
            rw [innerSL_apply_apply, real_inner_smul_left, north', mul_zero] at hc
            exact hc
          have hx1 : G.lpMuNormPow p (x + (0 : ℝ) • d).ofLp = 1 := by
            simpa using (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp0).mp hx
          have hrp : HasDerivAt (fun w : ℝ ↦ w ^ (1 / p)) (1 / p * (1 : ℝ) ^ (1 / p - 1))
              (G.lpMuNormPow p (x + (0 : ℝ) • d).ofLp) := by
            rw [hx1]
            exact Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
          have h2 := hrp.comp (0 : ℝ) hd1
          rw [mul_zero] at h2
          exact h2
        have hx_norm : G.lpMuNorm p x.ofLp = 1 := hx
        have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        dsimp only at hsl
        rw [zero_smul, add_zero, hx_norm] at hsl
        exact hsl.congr fun s ↦ by rw [zero_add, smul_eq_mul, div_eq_inv_mul]
      have ht'_nhds : Filter.Tendsto t' Filter.atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht0.comp (Filter.tendsto_add_atTop_nat N),
          Filter.Eventually.of_forall fun n ↦ (ht (n + N)).ne'⟩
      have hq0 := hslope_norm.comp ht'_nhds
      have hn1 : Filter.Tendsto (fun n ↦ G.lpMuNorm p (x + t' n • d).ofLp) Filter.atTop (𝓝 1) :=
        hnorm_tend.comp (Filter.tendsto_add_atTop_nat N)
      have hseq_eq : ∀ n, seq n =
          (G.lpMuNorm p (x + t' n • d).ofLp)⁻¹ • d -
            ((G.lpMuNorm p (x + t' n • d).ofLp)⁻¹ *
              ((G.lpMuNorm p (x + t' n • d).ofLp - 1) / t' n)) • x := by
        intro n
        have htn : t' n ≠ 0 := (ht (n + N)).ne'
        have hnn : 0 < G.lpMuNorm p (x + t' n • d).ofLp := by
          have := Set.mem_Ioi.mp (hN (n + N) (Nat.le_add_left N n))
          linarith
        ext v
        simp only [seq, z, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [htn, hnn.ne']
        ring
      have hlim_seq : Filter.Tendsto seq Filter.atTop
          (𝓝 ((1 : ℝ)⁻¹ • d - ((1 : ℝ)⁻¹ * 0) • x)) := by
        rw [funext hseq_eq]
        exact ((hn1.inv₀ one_ne_zero).smul_const d).sub
          (((hn1.inv₀ one_ne_zero).mul hq0).smul_const x)
      simpa using hlim_seq
    · have htn : t' n ≠ 0 := (ht (n + N)).ne'
      have hadd : x + t' n • seq n = z n := by
        rw [show seq n = (t' n)⁻¹ • (z n - x) from rfl, smul_smul,
          mul_inv_cancel₀ htn, one_smul, add_sub_cancel]
      rw [hadd, lpMuSphereEuc_def, Set.mem_ofPred_eq]
      have hnn : 0 < G.lpMuNorm p (x + t' n • d).ofLp := by
        have := Set.mem_Ioi.mp (hN (n + N) (Nat.le_add_left N n))
        linarith
      change G.lpMuNorm p ((G.lpMuNorm p (x + t' n • d).ofLp)⁻¹ • (x + t' n • d).ofLp) = 1
      rw [G.lpMuNorm_smul hp0, abs_inv, abs_of_pos hnn, inv_mul_cancel₀ hnn.ne']

private theorem mem_sphereTangentCone_one_iff {x d : EuclideanSpace ℝ V}
    (hx : x ∈ G.lpMuSphereEuc 1) :
    d ∈ G.sphereTangentCone 1 x ↔
      (∑ v : V, if x.ofLp v = 0 then G.mu v * |d.ofLp v|
        else G.mu v * (if 0 < x.ofLp v then d.ofLp v else -d.ofLp v)) = 0 := by
  let D : EuclideanSpace ℝ V → ℝ := fun w ↦
    ∑ v : V, if x.ofLp v = 0 then G.mu v * |w.ofLp v|
      else G.mu v * (if 0 < x.ofLp v then w.ofLp v else -w.ofLp v)
  have hD_slope : ∀ w : EuclideanSpace ℝ V,
      ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ →
        (G.lpMuNormPow 1 (x + s • w).ofLp - G.lpMuNormPow 1 x.ofLp) / s = D w := by
    intro w
    let nz : Finset V := Finset.univ.filter fun v ↦ x.ofLp v ≠ 0
    let gap : ℝ := if h : nz.Nonempty then nz.inf' h (fun v ↦ |x.ofLp v|) else 1
    have hgap : 0 < gap := by
      by_cases h : nz.Nonempty
      · simp only [gap, h, ↓reduceDIte, Finset.lt_inf'_iff]
        exact fun v hv ↦ abs_pos.mpr (Finset.mem_filter.mp hv).2
      · simp [gap, h]
    let M : ℝ := 1 + ∑ v : V, |w.ofLp v|
    have hM : 0 < M := by
      linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ abs_nonneg (w.ofLp v)]
    refine ⟨gap / M, div_pos hgap hM, fun s hs_pos hs_lt ↦ ?_⟩
    rw [lpMuNormPow_def, lpMuNormPow_def, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Real.rpow_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hxv : x.ofLp v = 0
    · simp [hxv, abs_mul, abs_of_pos hs_pos]
      field_simp [hs_pos.ne']
    · have hv_gap : gap ≤ |x.ofLp v| := by
        have hmem : v ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxv⟩
        have hne_nz : nz.Nonempty := ⟨v, hmem⟩
        rw [show gap = nz.inf' hne_nz (fun u ↦ |x.ofLp u|) from
          dite_eq_left_of_eq_true (eq_true hne_nz)]
        exact Finset.inf'_le (fun u : V ↦ |x.ofLp u|) hmem
      have hsw : s * |w.ofLp v| < |x.ofLp v| := by
        have hw_le : |w.ofLp v| < M := by
          have h1 : |w.ofLp v| ≤ ∑ u : V, |w.ofLp u| :=
            Finset.single_le_sum (f := fun u : V ↦ |w.ofLp u|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v)
          dsimp [M]; linarith
        calc s * |w.ofLp v| < (gap / M) * M :=
              mul_lt_mul'' hs_lt hw_le hs_pos.le (abs_nonneg _)
          _ = gap := div_mul_cancel₀ gap hM.ne'
          _ ≤ |x.ofLp v| := hv_gap
      by_cases hpos : 0 < x.ofLp v
      · have hxpos' : 0 < x.ofLp v + s * w.ofLp v := by
          rw [abs_of_pos hpos] at hsw
          linarith [neg_abs_le (w.ofLp v),
            mul_le_mul_of_nonneg_left (neg_abs_le (w.ofLp v)) hs_pos.le]
        simp only [hxv, ↓reduceIte, hpos, abs_of_pos hpos, abs_of_pos hxpos']
        field_simp [hs_pos.ne']; ring
      · have hneg : x.ofLp v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hxv
        have hxneg' : x.ofLp v + s * w.ofLp v < 0 := by
          rw [abs_of_neg hneg] at hsw
          linarith [le_abs_self (w.ofLp v),
            mul_le_mul_of_nonneg_left (le_abs_self (w.ofLp v)) hs_pos.le]
        simp only [hxv, ↓reduceIte, hpos, abs_of_neg hneg, abs_of_neg hxneg']
        field_simp [hs_pos.ne']; ring
  constructor
  · rintro ⟨t, seq, ht, ht0, hseq, hmem⟩
    obtain ⟨δ, hδ, hD_eq⟩ := hD_slope d
    have hlip1 : ∀ a b : EuclideanSpace ℝ V,
        |G.lpMuNormPow 1 a.ofLp - G.lpMuNormPow 1 b.ofLp| ≤
          (∑ v : V, G.mu v) * ‖a - b‖ := by
      intro a b
      rw [lpMuNormPow_def, lpMuNormPow_def, ← Finset.sum_sub_distrib]
      calc |∑ v : V, (G.mu v * |a.ofLp v| ^ (1 : ℝ) - G.mu v * |b.ofLp v| ^ (1 : ℝ))|
        _ ≤ ∑ v : V, |G.mu v * |a.ofLp v| ^ (1 : ℝ) - G.mu v * |b.ofLp v| ^ (1 : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : V, G.mu v * ‖a - b‖ := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [Real.rpow_one, Real.rpow_one, ← mul_sub, abs_mul, abs_of_pos (G.mu_pos v)]
          refine mul_le_mul_of_nonneg_left ?_ (G.mu_pos v).le
          exact (abs_abs_sub_abs_le (a.ofLp v) (b.ofLp v)).trans
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) v)
        _ = (∑ v : V, G.mu v) * ‖a - b‖ := (Finset.sum_mul _ _ _).symm
    have hlim : Filter.Tendsto (fun n : ℕ ↦ D d) Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let K : ℝ := ∑ v : V, G.mu v + 1
      have hK : 0 < K := by
        linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ (G.mu_pos v).le]
      filter_upwards [ht0.eventually (Iio_mem_nhds hδ),
        (Metric.tendsto_nhds.mp hseq) (ε / K) (div_pos hε hK)] with n htn hsn
      have ht_pos := ht n
      have h1 := hD_eq (t n) ht_pos (Set.mem_Iio.mp htn)
      have h0 : G.lpMuNormPow 1 (x + t n • seq n).ofLp = G.lpMuNormPow 1 x.ofLp := by
        rw [(G.mem_lpMuSphere_iff_lpMuNormPow_eq_one one_pos).mp (hmem n),
          (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one one_pos).mp hx]
      have hdiff_le := hlip1 (x + t n • d) (x + t n • seq n)
      have hsub : (x + t n • d) - (x + t n • seq n) = t n • (d - seq n) := by
        ext v; simp [PiLp.sub_apply, PiLp.smul_apply]; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hdiff_le
      rw [Real.dist_eq, sub_zero, ← h1, ← h0, abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
      rw [dist_comm, dist_eq_norm] at hsn
      calc |G.lpMuNormPow 1 (x + t n • d).ofLp - G.lpMuNormPow 1 (x + t n • seq n).ofLp|
        _ ≤ (∑ v : V, G.mu v) * (t n * ‖d - seq n‖) := hdiff_le
        _ ≤ (∑ v : V, G.mu v) * (t n * (ε / K)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsn.le ht_pos.le)
            (Finset.sum_nonneg fun v _ ↦ (G.mu_pos v).le)
        _ < K * (t n * (ε / K)) :=
          mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (mul_pos ht_pos (div_pos hε hK))
        _ = ε * t n := by field_simp [hK.ne']
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  · intro hD0
    obtain ⟨δ, hδ, hD_eq⟩ := hD_slope d
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    let t' : ℕ → ℝ := fun n ↦ 1 / ((n + N + 1 : ℕ) : ℝ)
    have ht'_pos : ∀ n, 0 < t' n := fun n ↦ by dsimp [t']; positivity
    have ht'_lt : ∀ n, t' n < δ := by
      intro n
      dsimp [t']
      rw [one_div_lt (by positivity) hδ]
      have hN' : 1 / δ < (N : ℝ) := hN
      have hle : (N : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < n + N + 1)
      exact hN'.trans hle
    refine ⟨t', fun _ ↦ d, ht'_pos, ?_, tendsto_const_nhds, fun n ↦ ?_⟩
    · have hbase : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 := hbase.comp (Filter.tendsto_add_atTop_nat N)
      refine h0.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp [t']; push_cast; ring
    · dsimp only
      have hslope := hD_eq (t' n) (ht'_pos n) (ht'_lt n)
      dsimp only [D] at hslope
      rw [hD0, (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one one_pos).mp hx,
        div_eq_zero_iff] at hslope
      have hpow1 : G.lpMuNormPow 1 (x + t' n • d).ofLp = 1 := by
        linarith [hslope.resolve_right (ht'_pos n).ne']
      exact (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one one_pos).mpr hpow1

private theorem isSphereCriticalPoint_of_isEigenpair {p lam : ℝ} (hp : 1 ≤ p)
    {x : EuclideanSpace ℝ V} (hx : x ∈ G.lpMuSphereEuc p) (heig : G.IsEigenpair p lam x.ofLp) :
    G.IsSphereCriticalPoint p x ∧ lam = G.pDirichlet p x.ofLp := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hlam : lam = G.pDirichlet p x.ofLp := by
    rw [G.rayleigh_eq_of_isEigenpair hp heig, G.pRayleigh_eq_pDirichlet_of_mem_lpMuSphere hp0 hx]
  refine ⟨⟨hx, ?_⟩, hlam⟩
  obtain ⟨_, y, hyL, u, huS, hyu⟩ := heig
  let σ : EuclideanSpace ℝ V := WithLp.toLp 2 (p • y)
  have hσ_mem : σ ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) x := by
    rw [G.clarkeGradSubdiff_pDirichlet_eq hp]
    exact ⟨y, hyL, rfl⟩
  refine ⟨σ, hσ_mem, (cone_proj_zero_iff (fun c hc d hd ↦ G.sphereTangentCone_smul hc hd) σ).mpr
    fun d hd ↦ ?_⟩
  have hlam_nn : 0 ≤ lam := hlam ▸ G.pDirichlet_nonneg p x.ofLp
  by_cases hp1 : p = 1
  · subst hp1
    have hd0 := (G.mem_sphereTangentCone_one_iff hx).mp hd
    obtain ⟨s, hs, hu_eq⟩ := huS
    have hin : ⟪σ, d⟫_ℝ = lam * ∑ v : V, G.mu v * (s v * d.ofLp v) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hyv : y v = lam * (G.mu v * s v) := by
        have := congrFun hyu v; simp only [Pi.smul_apply, smul_eq_mul, hu_eq v] at this
        exact this.symm
      simp only [σ, Pi.smul_apply, one_smul, hyv, RCLike.inner_apply,
        conj_trivial]
      ring
    have hsum_le : ∑ v : V, G.mu v * (s v * d.ofLp v) ≤ 0 := by
      rw [← hd0]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsv : s v ∈ realSignSet (x.ofLp v) := by simpa [powerSignSet_def] using hs v
      by_cases hxv : x.ofLp v = 0
      · simp only [hxv, ↓reduceIte]
        rw [hxv, realSignSet_zero, Set.mem_Icc] at hsv
        have habs : s v * d.ofLp v ≤ |d.ofLp v| := by
          calc s v * d.ofLp v ≤ |s v * d.ofLp v| := le_abs_self _
            _ = |s v| * |d.ofLp v| := abs_mul _ _
            _ ≤ 1 * |d.ofLp v| := mul_le_mul_of_nonneg_right
                (abs_le.mpr ⟨hsv.1, hsv.2⟩) (abs_nonneg _)
            _ = |d.ofLp v| := one_mul _
        exact mul_le_mul_of_nonneg_left habs (G.mu_pos v).le
      · simp only [hxv, ↓reduceIte]
        by_cases hpos : 0 < x.ofLp v
        · rw [realSignSet_of_pos hpos, Set.mem_singleton_iff] at hsv
          simp [hpos, hsv]
        · have hneg : x.ofLp v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hxv
          rw [realSignSet_of_neg hneg, Set.mem_singleton_iff] at hsv
          simp [hpos, hsv]
    rw [hin]
    exact mul_nonpos_of_nonneg_of_nonpos hlam_nn hsum_le
  · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hd0 := (G.mem_sphereTangentCone_of_one_lt_iff hp_gt hx).mp hd
    have hu_eq : u = fun v ↦ G.mu v * powerSignVec p x.ofLp v := by
      rwa [G.muPowerSignSet_eq_singleton_of_one_lt hp_gt, Set.mem_singleton_iff] at huS
    have hσ_eq : σ = (p * lam) • WithLp.toLp 2 u := by
      ext v; simp [σ, ← hyu, mul_assoc]
    rw [hσ_eq, hu_eq, real_inner_smul_left, hd0, mul_zero]

private theorem eq_mul_mu_sgn_of_cone_ortho_one {x : EuclideanSpace ℝ V}
    (hx : x ∈ G.lpMuSphereEuc 1) {σ : EuclideanSpace ℝ V} {y : V → ℝ} (hσy1 : σ.ofLp = y)
    (hcone : ∀ d ∈ G.sphereTangentCone 1 x, ⟪σ, d⟫_ℝ ≤ 0)
    {v₀ : V} (hv₀ : x.ofLp v₀ ≠ 0) :
    let sgn0 : V → ℝ := fun v ↦ if 0 < x.ofLp v then 1 else -1
    let α : ℝ := y v₀ * (G.mu v₀)⁻¹ * sgn0 v₀
    ∀ v : V, x.ofLp v ≠ 0 → y v = α * (G.mu v * sgn0 v) := by
  intro sgn0 α
  have hsgn0_abs : ∀ v, x.ofLp v ≠ 0 →
      x.ofLp v * sgn0 v = |x.ofLp v| ∧ sgn0 v * sgn0 v = 1 := by
    intro v hv
    by_cases hp' : 0 < x.ofLp v
    · simp [sgn0, hp', abs_of_pos hp']
    · have hn' : x.ofLp v < 0 := lt_of_le_of_ne (not_lt.mp hp') hv
      simp [sgn0, hp', abs_of_neg hn']
  intro v hv
  by_cases hvv₀ : v = v₀
  · subst hvv₀
    have h1 := (hsgn0_abs v hv).2
    have hμ := (G.mu_pos v).ne'
    dsimp [α]
    calc y v = y v * 1 * 1 := by ring
      _ = y v * ((G.mu v)⁻¹ * G.mu v) * (sgn0 v * sgn0 v) := by
        rw [inv_mul_cancel₀ hμ, h1]
      _ = y v * (G.mu v)⁻¹ * sgn0 v * (G.mu v * sgn0 v) := by ring
  have htest : ∀ c : ℝ, c * (y v * (G.mu v)⁻¹ * sgn0 v - α) ≤ 0 := by
    intro c
    let d : EuclideanSpace ℝ V := WithLp.toLp 2 fun w ↦
      if w = v then c * (G.mu v)⁻¹ * sgn0 v
      else if w = v₀ then -(c * (G.mu v₀)⁻¹ * sgn0 v₀) else 0
    have hd : d ∈ G.sphereTangentCone 1 x := by
      rw [G.mem_sphereTangentCone_one_iff hx]
      have hterm : ∀ w : V,
          (if x.ofLp w = 0 then G.mu w * |d.ofLp w|
            else G.mu w * (if 0 < x.ofLp w then d.ofLp w else -d.ofLp w)) =
          (if w = v then c else 0) + (if w = v₀ then -c else 0) := by
        intro w
        dsimp only [d]
        by_cases hwv : w = v
        · subst hwv
          by_cases hxp : 0 < x.ofLp w
          · simp [hv, hvv₀, hxp, sgn0]; field_simp [(G.mu_pos w).ne']
          · simp [hv, hvv₀, hxp, sgn0]; field_simp [(G.mu_pos w).ne']
        · by_cases hw0 : w = v₀
          · subst hw0
            by_cases hxp : 0 < x.ofLp w
            · simp [hv₀, hwv, hxp, sgn0]; field_simp [(G.mu_pos w).ne']
            · simp [hv₀, hwv, hxp, sgn0]; field_simp [(G.mu_pos w).ne']
          · simp [hwv, hw0]
      rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_add_distrib]
      simp
    have hin := hcone d hd
    rw [PiLp.inner_apply, hσy1] at hin
    have hsum : ∑ w : V, d.ofLp w * y w = c * (y v * (G.mu v)⁻¹ * sgn0 v - α) := by
      have hterm : ∀ w : V, d.ofLp w * y w =
          (if w = v then c * (y v * (G.mu v)⁻¹ * sgn0 v) else 0) +
          (if w = v₀ then -(c * α) else 0) := by
        intro w
        by_cases hwv : w = v
        · subst hwv; simp [d, hvv₀]; ring
        · by_cases hw0 : w = v₀
          · subst hw0; simp [d, hwv, α]; ring
          · simp [d, hwv, hw0]
      simp [hterm, Finset.sum_add_distrib]; ring
    simpa [RCLike.inner_apply, conj_trivial, hsum] using hin
  have hdiff : y v * (G.mu v)⁻¹ * sgn0 v - α = 0 :=
    le_antisymm (by simpa using htest 1) (by linarith [htest (-1)])
  have heq1 : y v * (G.mu v)⁻¹ * sgn0 v = α := sub_eq_zero.mp hdiff
  have hs2 := (hsgn0_abs v hv).2
  have hμ := (G.mu_pos v).ne'
  calc y v = (y v * (G.mu v)⁻¹ * sgn0 v) * (G.mu v * sgn0 v) := by
        field_simp [hμ]; linear_combination -(y v * hs2)
    _ = α * (G.mu v * sgn0 v) := by rw [heq1]

private theorem mem_smul_muPowerSignSet_of_one_lt_of_cone_ortho {p : ℝ} (hp_gt : 1 < p)
    {x : EuclideanSpace ℝ V} (hx : x ∈ G.lpMuSphereEuc p) (hx_pow : G.lpMuNormPow p x.ofLp = 1)
    {σ : EuclideanSpace ℝ V} {y : V → ℝ} (hσy : p • y = σ.ofLp)
    (hy_pair : ∑ v : V, x.ofLp v * y v = G.pDirichlet p x.ofLp)
    (hcone : ∀ d ∈ G.sphereTangentCone p x, ⟪σ, d⟫_ℝ ≤ 0) :
    y ∈ G.pDirichlet p x.ofLp • G.muPowerSignSet p x.ofLp := by
  have hp0 : 0 < p := zero_lt_one.trans hp_gt
  have hp : 1 ≤ p := hp_gt.le
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v ↦ G.mu v * powerSignVec p x.ofLp v)
  have hu_mem : u.ofLp ∈ G.muPowerSignSet p x.ofLp := by
    rw [G.muPowerSignSet_eq_singleton_of_one_lt hp_gt]; rfl
  have hux : ⟪u, x⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    have hs := G.sum_mul_eq_lpMuNormPow_of_mem_muPowerSignSet hp hu_mem
    rw [hx_pow] at hs
    rw [← hs]
    exact Finset.sum_congr rfl fun v _ ↦ by simp
  have hσx : ⟪σ, x⟫_ℝ = p * G.pDirichlet p x.ofLp := by
    rw [PiLp.inner_apply, ← hy_pair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 : σ.ofLp v = p * y v := congrFun hσy.symm v
    simp only [h1, RCLike.inner_apply, conj_trivial]; ring
  have hσ_eq : σ = (p * G.pDirichlet p x.ofLp) • u := by
    apply ext_inner_right ℝ
    intro z
    let d : EuclideanSpace ℝ V := z - ⟪u, z⟫_ℝ • x
    have hd : d ∈ G.sphereTangentCone p x := by
      rw [G.mem_sphereTangentCone_of_one_lt_iff hp_gt hx]
      change ⟪u, d⟫_ℝ = 0
      simp [d, inner_sub_right, real_inner_smul_right, hux]
    have hnd : -d ∈ G.sphereTangentCone p x := by
      rw [G.mem_sphereTangentCone_of_one_lt_iff hp_gt hx]
      change ⟪u, -d⟫_ℝ = 0
      simp [d, inner_sub_right, real_inner_smul_right, hux]
    have h0 : ⟪σ, d⟫_ℝ = 0 :=
      le_antisymm (hcone d hd)
        (by have := hcone (-d) hnd; rwa [inner_neg_right, neg_nonpos] at this)
    simp only [d, inner_sub_right, real_inner_smul_right, hσx] at h0
    rw [real_inner_smul_left]
    linarith
  refine ⟨u.ofLp, hu_mem, ?_⟩
  ext v
  have h1 : σ.ofLp v = p * y v := congrFun hσy.symm v
  have h2 : σ.ofLp v = p * G.pDirichlet p x.ofLp * u.ofLp v := by
    rw [hσ_eq]; simp [mul_assoc]
  have hp_eq : p * y v = p * (G.pDirichlet p x.ofLp * u.ofLp v) := by linarith
  exact (mul_right_inj' hp0.ne').mp hp_eq.symm

/-- **Variational eigenpair equivalence on `𝒮_{p,μ}` (`p ≥ 1`)**: for any `1 ≤ p` and
`x ∈ G.lpMuSphereEuc p`, `(lam, x)` is an eigenpair of `△_p` if and only if `x` is a critical
point of `Q_p|_{𝒮_{p,μ}}` and `lam = G.pDirichlet p x.ofLp`. -/
theorem isEigenpair_iff_isSphereCriticalPoint {p lam : ℝ} (hp : 1 ≤ p) {x : EuclideanSpace ℝ V}
    (hx : x ∈ G.lpMuSphereEuc p) :
    G.IsEigenpair p lam x.ofLp ↔
      G.IsSphereCriticalPoint p x ∧ lam = G.pDirichlet p x.ofLp := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hx_ne : x.ofLp ≠ 0 := G.ne_zero_of_mem_lpMuSphere hp0 hx
  have hx_pow : G.lpMuNormPow p x.ofLp = 1 :=
    (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp0).mp hx
  constructor
  · exact G.isSphereCriticalPoint_of_isEigenpair hp hx
  · rintro ⟨⟨_, σ, hσ_mem, hproj⟩, rfl⟩
    rw [G.clarkeGradSubdiff_pDirichlet_eq hp] at hσ_mem
    obtain ⟨y, hyL, hσy⟩ := hσ_mem
    have hcone := (cone_proj_zero_iff (fun c hc d hd ↦ G.sphereTangentCone_smul hc hd) σ).mp hproj
    have hy_pair : ∑ v : V, x.ofLp v * y v = G.pDirichlet p x.ofLp :=
      G.sum_mul_eq_pDirichlet_of_mem_pLaplacian hp hyL
    refine ⟨hx_ne, y, hyL, ?_⟩
    by_cases hp1 : p = 1
    · subst hp1
      have hσy1 : σ.ofLp = y := by simpa using hσy.symm
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, x.ofLp v₀ ≠ 0 := Function.ne_iff.mp hx_ne
      let sgn0 : V → ℝ := fun v ↦ if 0 < x.ofLp v then 1 else -1
      have hsgn0_abs : ∀ v, x.ofLp v ≠ 0 →
          x.ofLp v * sgn0 v = |x.ofLp v| ∧ sgn0 v * sgn0 v = 1 := by
        intro v hv
        by_cases hp' : 0 < x.ofLp v
        · simp [sgn0, hp', abs_of_pos hp']
        · have hn' : x.ofLp v < 0 := lt_of_le_of_ne (not_lt.mp hp') hv
          simp [sgn0, hp', abs_of_neg hn']
      let α : ℝ := y v₀ * (G.mu v₀)⁻¹ * sgn0 v₀
      have hy_nz : ∀ v : V, x.ofLp v ≠ 0 → y v = α * (G.mu v * sgn0 v) :=
        G.eq_mul_mu_sgn_of_cone_ortho_one hx hσy1 hcone hv₀
      have hα_eq : α = G.pDirichlet 1 x.ofLp := by
        have hsum : ∑ v : V, x.ofLp v * y v = α * G.lpMuNormPow 1 x.ofLp := by
          rw [lpMuNormPow_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Real.rpow_one]
          by_cases hv : x.ofLp v = 0
          · simp [hv]
          · rw [hy_nz v hv]
            have habs := (hsgn0_abs v hv).1
            calc x.ofLp v * (α * (G.mu v * sgn0 v))
              _ = α * (G.mu v * (x.ofLp v * sgn0 v)) := by ring
              _ = α * (G.mu v * |x.ofLp v|) := by rw [habs]
        rw [hx_pow, mul_one] at hsum
        linarith
      have hy_zero : ∀ u : V, x.ofLp u = 0 → |y u| ≤ α * G.mu u := by
        intro u hu0
        have hu_ne_v₀ : u ≠ v₀ := fun h ↦ hv₀ (h ▸ hu0)
        have htest_eps : ∀ εs : ℝ, |εs| = 1 → εs * (G.mu u)⁻¹ * y u - α ≤ 0 := by
          intro εs hεs
          let d : EuclideanSpace ℝ V := WithLp.toLp 2 fun w ↦
            if w = u then εs * (G.mu u)⁻¹
            else if w = v₀ then -((G.mu v₀)⁻¹ * sgn0 v₀) else 0
          have hd : d ∈ G.sphereTangentCone 1 x := by
            rw [G.mem_sphereTangentCone_one_iff hx]
            have hterm : ∀ w : V,
                (if x.ofLp w = 0 then G.mu w * |d.ofLp w|
                  else G.mu w * (if 0 < x.ofLp w then d.ofLp w else -d.ofLp w)) =
                (if w = u then (1 : ℝ) else 0) + (if w = v₀ then (-1 : ℝ) else 0) := by
              intro w
              dsimp only [d]
              by_cases hwu : w = u
              · subst hwu
                simp [hu0, hu_ne_v₀, abs_mul, hεs, abs_inv, abs_of_pos (G.mu_pos w),
                  mul_inv_cancel₀ (G.mu_pos w).ne']
              · by_cases hw0 : w = v₀
                · subst hw0
                  by_cases hxp : 0 < x.ofLp w
                  · simp [hv₀, hwu, hxp, sgn0]; field_simp [(G.mu_pos w).ne']
                  · simp [hv₀, hwu, hxp, sgn0]; field_simp [(G.mu_pos w).ne']
                · simp [hwu, hw0]
            rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_add_distrib]
            simp
          have hin := hcone d hd
          rw [PiLp.inner_apply, hσy1] at hin
          have hsum : ∑ w : V, d.ofLp w * y w = εs * (G.mu u)⁻¹ * y u - α := by
            have hterm : ∀ w : V, d.ofLp w * y w =
                (if w = u then εs * (G.mu u)⁻¹ * y u else 0) +
                (if w = v₀ then -α else 0) := by
              intro w
              by_cases hwu : w = u
              · subst hwu; simp [d, hu_ne_v₀]
              · by_cases hw0 : w = v₀
                · subst hw0; simp [d, hwu, α]; ring
                · simp [d, hwu, hw0]
            simp [hterm, Finset.sum_add_distrib]; ring
          simpa [RCLike.inner_apply, conj_trivial, hsum] using hin
        have h1 := htest_eps 1 (by norm_num)
        have hm1 := htest_eps (-1) (by norm_num)
        have hμ := G.mu_pos u
        have h1' : y u ≤ α * G.mu u := by
          have hm := mul_le_mul_of_nonneg_right h1 hμ.le
          field_simp [hμ.ne'] at hm
          linarith
        have hm1' : -(α * G.mu u) ≤ y u := by
          have hm := mul_le_mul_of_nonneg_right hm1 hμ.le
          field_simp [hμ.ne'] at hm
          linarith
        exact abs_le.mpr ⟨hm1', h1'⟩
      by_cases hα0 : α = 0
      · obtain ⟨u₀, hu₀⟩ := G.nonempty_muPowerSignSet 1 x.ofLp
        refine ⟨u₀, hu₀, ?_⟩
        dsimp only
        rw [← hα_eq, hα0, zero_smul]
        ext v
        simp only [Pi.zero_apply]
        by_cases hv : x.ofLp v = 0
        · have habs := hy_zero v hv
          rw [hα0, zero_mul] at habs
          exact (abs_nonpos_iff.mp habs).symm
        · rw [hy_nz v hv, hα0, zero_mul]
      · have hα_pos : 0 < α := lt_of_le_of_ne (hα_eq ▸ G.pDirichlet_nonneg 1 x.ofLp) (Ne.symm hα0)
        let s : V → ℝ := fun v ↦ if x.ofLp v = 0 then y v / (α * G.mu v) else sgn0 v
        refine ⟨fun v ↦ G.mu v * s v, ⟨s, ?_, fun _ ↦ rfl⟩, ?_⟩
        · simp only [powerSignSet_def, Set.mem_ofPred_eq, ↓reduceIte]
          intro v
          by_cases hv : x.ofLp v = 0
          · simp only [s, hv, ↓reduceIte, realSignSet_zero, Set.mem_Icc]
            have habs := abs_le.mp (hy_zero v hv)
            have hden : 0 < α * G.mu v := mul_pos hα_pos (G.mu_pos v)
            exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_one hden).mpr habs.2⟩
          · simp only [s, hv, ↓reduceIte]
            by_cases hxp : 0 < x.ofLp v
            · simp [sgn0, hxp, realSignSet_of_pos hxp]
            · have hxn : x.ofLp v < 0 := lt_of_le_of_ne (not_lt.mp hxp) hv
              simp [sgn0, hxp, realSignSet_of_neg hxn]
        · ext v
          rw [← hα_eq]
          simp only [Pi.smul_apply, smul_eq_mul, s]
          by_cases hv : x.ofLp v = 0
          · simp only [hv, ↓reduceIte]
            field_simp [hα_pos.ne', (G.mu_pos v).ne']
          · simp only [hv, ↓reduceIte, hy_nz v hv]
    · exact G.mem_smul_muPowerSignSet_of_one_lt_of_cone_ortho
        (lt_of_le_of_ne hp (Ne.symm hp1)) hx hx_pow hσy hy_pair hcone

private theorem isLocallyLipschitzAt_pRayleigh {p : ℝ} (hp : 1 ≤ p) {x : EuclideanSpace ℝ V}
    (hx : x ≠ 0) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun z : EuclideanSpace ℝ V ↦ G.pRayleigh p z.ofLp) x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hx_ofLp : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have hNx_pos : 0 < G.lpMuNormPow p x.ofLp := G.lpMuNormPow_pos_of_ne_zero hp0 hx_ofLp
  have hQ_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      (G.convexOn_pDirichlet hp)
      ((G.continuous_pDirichlet hp0).comp (PiLp.continuous_ofLp 2 _)).continuousAt
  have hN_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow p z.ofLp) x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      (G.convexOn_lpMuNormPow hp)
      ((G.continuous_lpMuNormPow hp0).comp (PiLp.continuous_ofLp 2 _)).continuousAt
  obtain ⟨KQ, hKQ_nn, UQ, hUQ, hKQ⟩ := hQ_lip
  obtain ⟨KN, hKN_nn, UN, hUN, hKN⟩ := hN_lip
  let m : ℝ := G.lpMuNormPow p x.ofLp / 2
  have hm : 0 < m := half_pos hNx_pos
  have hN_cont : ContinuousAt (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow p z.ofLp) x :=
    ((G.continuous_lpMuNormPow hp0).comp (PiLp.continuous_ofLp 2 _)).continuousAt
  have hQ_cont : ContinuousAt (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) x :=
    ((G.continuous_pDirichlet hp0).comp (PiLp.continuous_ofLp 2 _)).continuousAt
  let MQ : ℝ := G.pDirichlet p x.ofLp + 1
  let MN : ℝ := G.lpMuNormPow p x.ofLp + 1
  have hMQ : 0 < MQ := by dsimp [MQ]; linarith [G.pDirichlet_nonneg p x.ofLp]
  have hMN : 0 < MN := by dsimp [MN]; linarith
  let W : Set (EuclideanSpace ℝ V) :=
    UQ ∩ UN ∩ {z | m < G.lpMuNormPow p z.ofLp} ∩
      {z | G.lpMuNormPow p z.ofLp < MN} ∩ {z | G.pDirichlet p z.ofLp < MQ}
  have hW : W ∈ 𝓝 x := by
    refine Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hUQ hUN) ?_) ?_) ?_
    · exact hN_cont.eventually (Ioi_mem_nhds (by dsimp [m]; linarith))
    · exact hN_cont.eventually (Iio_mem_nhds (by dsimp [MN]; linarith))
    · exact hQ_cont.eventually (Iio_mem_nhds (by dsimp [MQ]; linarith))
  let L : ℝ := (MN * KQ + MQ * KN) / m ^ 2
  refine ⟨L, div_nonneg (by positivity) (sq_nonneg m), W, hW, fun y hy z hz ↦ ?_⟩
  rcases hy with ⟨⟨⟨⟨hyUQ, hyUN⟩, hym⟩, _⟩, _⟩
  rcases hz with ⟨⟨⟨⟨hzUQ, hzUN⟩, hzm⟩, hzMN⟩, hzMQ⟩
  have hNy : 0 < G.lpMuNormPow p y.ofLp := hm.trans hym
  have hNz : 0 < G.lpMuNormPow p z.ofLp := hm.trans hzm
  have hdiff : G.pRayleigh p y.ofLp - G.pRayleigh p z.ofLp =
      (G.lpMuNormPow p z.ofLp * (G.pDirichlet p y.ofLp - G.pDirichlet p z.ofLp) +
        G.pDirichlet p z.ofLp * (G.lpMuNormPow p z.ofLp - G.lpMuNormPow p y.ofLp)) /
        (G.lpMuNormPow p y.ofLp * G.lpMuNormPow p z.ofLp) := by
    rw [pRayleigh_def, pRayleigh_def]; field_simp [hNy.ne', hNz.ne']; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hNy hNz)]
  have hnum : |G.lpMuNormPow p z.ofLp * (G.pDirichlet p y.ofLp - G.pDirichlet p z.ofLp) +
      G.pDirichlet p z.ofLp * (G.lpMuNormPow p z.ofLp - G.lpMuNormPow p y.ofLp)| ≤
      (MN * KQ + MQ * KN) * ‖y - z‖ := by
    have h1 := hKQ y hyUQ z hzUQ
    have h2 := hKN z hzUN y hyUN
    rw [norm_sub_rev] at h2
    have ha : |G.lpMuNormPow p z.ofLp * (G.pDirichlet p y.ofLp - G.pDirichlet p z.ofLp)| ≤
        MN * (KQ * ‖y - z‖) := by
      rw [abs_mul, abs_of_pos hNz]
      exact mul_le_mul (le_of_lt hzMN) h1 (abs_nonneg _) hMN.le
    have hb : |G.pDirichlet p z.ofLp * (G.lpMuNormPow p z.ofLp - G.lpMuNormPow p y.ofLp)| ≤
        MQ * (KN * ‖y - z‖) := by
      rw [abs_mul, abs_of_nonneg (G.pDirichlet_nonneg p z.ofLp)]
      exact mul_le_mul (le_of_lt hzMQ) h2 (abs_nonneg _) hMQ.le
    calc |G.lpMuNormPow p z.ofLp * (G.pDirichlet p y.ofLp - G.pDirichlet p z.ofLp) +
          G.pDirichlet p z.ofLp * (G.lpMuNormPow p z.ofLp - G.lpMuNormPow p y.ofLp)|
      _ ≤ |G.lpMuNormPow p z.ofLp * (G.pDirichlet p y.ofLp - G.pDirichlet p z.ofLp)| +
          |G.pDirichlet p z.ofLp * (G.lpMuNormPow p z.ofLp - G.lpMuNormPow p y.ofLp)| :=
        abs_add_le _ _
      _ ≤ (MN * KQ + MQ * KN) * ‖y - z‖ := by linarith
  have hden : m ^ 2 ≤ G.lpMuNormPow p y.ofLp * G.lpMuNormPow p z.ofLp := by
    rw [sq]; exact mul_le_mul hym.le hzm.le hm.le hNy.le
  calc |G.lpMuNormPow p z.ofLp * (G.pDirichlet p y.ofLp - G.pDirichlet p z.ofLp) +
        G.pDirichlet p z.ofLp * (G.lpMuNormPow p z.ofLp - G.lpMuNormPow p y.ofLp)| /
        (G.lpMuNormPow p y.ofLp * G.lpMuNormPow p z.ofLp)
    _ ≤ ((MN * KQ + MQ * KN) * ‖y - z‖) / m ^ 2 :=
      div_le_div₀ (by positivity) hnum (sq_pos_of_pos hm) hden
    _ = L * ‖y - z‖ := (div_mul_eq_mul_div _ _ _).symm

/-- **Exact bridge on `𝒮_{p,μ}`**: for any `1 ≤ p` and `x ∈ G.lpMuSphereEuc p` with
`lam = G.pRayleigh p x.ofLp`,
`∂^C R_p(x) = ∂^C (Q_p - lam • N_p)(x)`. -/
theorem clarkeGradSubdiff_pRayleigh_eq_on_sphere {p : ℝ} (hp : 1 ≤ p) {x : EuclideanSpace ℝ V}
    (hx : x ∈ G.lpMuSphereEuc p) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun z : EuclideanSpace ℝ V ↦ G.pRayleigh p z.ofLp) x =
      VariationalAnalysis.clarkeGradSubdiff
        (fun z : EuclideanSpace ℝ V ↦
          G.pDirichlet p z.ofLp - G.pRayleigh p x.ofLp * G.lpMuNormPow p z.ofLp) x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hx_ofLp : x.ofLp ≠ 0 := G.ne_zero_of_mem_lpMuSphere hp0 hx
  have hx_ne : x ≠ 0 := fun h ↦ hx_ofLp (by simp [h])
  have hx_pow : G.lpMuNormPow p x.ofLp = 1 :=
    (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp0).mp hx
  let lam := G.pRayleigh p x.ofLp
  let R : EuclideanSpace ℝ V → ℝ := fun z ↦ G.pRayleigh p z.ofLp
  let N : EuclideanSpace ℝ V → ℝ := fun z ↦ G.lpMuNormPow p z.ofLp
  let F : EuclideanSpace ℝ V → ℝ := fun z ↦ G.pDirichlet p z.ofLp - lam * N z
  let h : EuclideanSpace ℝ V → ℝ := fun z ↦ F z - R z
  obtain ⟨KR, hKR_nn, UR, hUR, hKR⟩ := G.isLocallyLipschitzAt_pRayleigh hp hx_ne
  obtain ⟨KN, hKN_nn, UN, hUN, hKN⟩ :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      (G.convexOn_lpMuNormPow hp)
      ((G.continuous_lpMuNormPow hp0).comp (PiLp.continuous_ofLp 2 _)).continuousAt
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hUR hUN) (isOpen_ne.mem_nhds hx_ne))
  have hh_strict : HasStrictFDerivAt h (innerSL ℝ (0 : EuclideanSpace ℝ V)) x := by
    rw [map_zero]
    refine HasStrictFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
    let C : ℝ := 2 * (KN + 1) * (KR + 1)
    have hC : 0 < C := by positivity
    let r : ℝ := min r₀ (ε / C)
    have hr : 0 < r := lt_min hr₀ (div_pos hε hC)
    refine Metric.mem_nhds_iff.mpr ⟨r, hr, ?_⟩
    rintro ⟨y, z⟩ hyz
    have hdist : max (dist y x) (dist z x) < r := by
      simpa [Prod.dist_eq] using Metric.mem_ball.mp hyz
    have hy_r : dist y x < r := (le_max_left _ _).trans_lt hdist
    have hz_r : dist z x < r := (le_max_right _ _).trans_lt hdist
    have hy₀ := hball₀ (Metric.mem_ball.mpr (hy_r.trans_le (min_le_left _ _)))
    have hz₀ := hball₀ (Metric.mem_ball.mpr (hz_r.trans_le (min_le_left _ _)))
    have hx₀ := hball₀ (Metric.mem_ball_self hr₀)
    have hhy : h y = (N y - 1) * (R y - lam) - lam := by
      have hNy : G.lpMuNormPow p y.ofLp ≠ 0 :=
        (G.lpMuNormPow_pos_of_ne_zero hp0 fun h0 ↦ hy₀.2 (WithLp.ofLp_injective 2 h0)).ne'
      dsimp [h, F, R, N]; rw [pRayleigh_def]; field_simp [hNy]; ring
    have hhz : h z = (N z - 1) * (R z - lam) - lam := by
      have hNz : G.lpMuNormPow p z.ofLp ≠ 0 :=
        (G.lpMuNormPow_pos_of_ne_zero hp0 fun h0 ↦ hz₀.2 (WithLp.ofLp_injective 2 h0)).ne'
      dsimp [h, F, R, N]; rw [pRayleigh_def]; field_simp [hNz]; ring
    have hdiff : h y - h z = (N y - N x) * (R y - R z) + (N y - N z) * (R z - R x) := by
      rw [hhy, hhz]
      have hNx1 : N x = 1 := hx_pow
      have hRx : R x = lam := rfl
      rw [hNx1, hRx]; ring
    rw [Set.mem_ofPred_eq]
    dsimp only
    simp only [zero_apply, sub_zero, Real.norm_eq_abs]
    rw [hdiff]
    have h1 : |N y - N x| ≤ KN * r :=
      (hKN y hy₀.1.2 x hx₀.1.2).trans
        (mul_le_mul_of_nonneg_left (dist_eq_norm y x ▸ hy_r.le) hKN_nn)
    have h2 : |R y - R z| ≤ KR * ‖y - z‖ := hKR y hy₀.1.1 z hz₀.1.1
    have h3 : |N y - N z| ≤ KN * ‖y - z‖ := hKN y hy₀.1.2 z hz₀.1.2
    have h4 : |R z - R x| ≤ KR * r :=
      (hKR z hz₀.1.1 x hx₀.1.1).trans
        (mul_le_mul_of_nonneg_left (dist_eq_norm z x ▸ hz_r.le) hKR_nn)
    have hr_le : r ≤ ε / C := min_le_right _ _
    have hCr : C * r ≤ ε := (mul_le_mul_of_nonneg_left hr_le hC.le).trans_eq
      (mul_div_cancel₀ ε hC.ne')
    calc |(N y - N x) * (R y - R z) + (N y - N z) * (R z - R x)|
      _ ≤ |N y - N x| * |R y - R z| + |N y - N z| * |R z - R x| := by
        simpa [abs_mul] using abs_add_le
          ((N y - N x) * (R y - R z)) ((N y - N z) * (R z - R x))
      _ ≤ (KN * r) * (KR * ‖y - z‖) + (KN * ‖y - z‖) * (KR * r) :=
        add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKN_nn hr.le))
          (mul_le_mul h3 h4 (abs_nonneg _) (mul_nonneg hKN_nn (norm_nonneg _)))
      _ = (2 * KN * KR * r) * ‖y - z‖ := by ring
      _ ≤ (C * r) * ‖y - z‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp [C]; nlinarith [hr.le]
      _ ≤ ε * ‖y - z‖ := mul_le_mul_of_nonneg_right hCr (norm_nonneg _)
  have hF_eq : F = R + h := funext fun z ↦ by dsimp [h]; ring
  rw [show (fun z : EuclideanSpace ℝ V ↦
      G.pDirichlet p z.ofLp - G.pRayleigh p x.ofLp * G.lpMuNormPow p z.ofLp) = F from rfl,
    hF_eq, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hh_strict]
  ext g
  simp [R]

/-- **Rayleigh critical point equivalence for `p > 1`**: for `1 < p` and `x ∈ G.lpMuSphereEuc p`,
`(lam, x)` is an eigenpair of `△_p` if and only if `0 ∈ ∂^C R_p(x)` and `lam = R_p(x)`. -/
theorem isEigenpair_iff_isRayleighCriticalPoint_of_one_lt {p lam : ℝ} (hp : 1 < p)
    {x : EuclideanSpace ℝ V} (hx : x ∈ G.lpMuSphereEuc p) :
    G.IsEigenpair p lam x.ofLp ↔
      G.IsRayleighCriticalPoint p x ∧ lam = G.pRayleigh p x.ofLp := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hx_ofLp : x.ofLp ≠ 0 := G.ne_zero_of_mem_lpMuSphere hp0 hx
  have hx_ne : x ≠ 0 := fun h ↦ hx_ofLp (by simp [h])
  let r := G.pRayleigh p x.ofLp
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v ↦ G.mu v * powerSignVec p x.ofLp v)
  have hN_strict : HasStrictFDerivAt
      (fun z : EuclideanSpace ℝ V ↦ -r * G.lpMuNormPow p z.ofLp)
      (innerSL ℝ (-(r * p) • u)) x := by
    have h1 := (G.hasStrictFDerivAt_lpMuNormPow_of_one_lt hp x).const_mul (-r)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    rw [smul_apply, innerSL_apply_apply, innerSL_apply_apply, real_inner_smul_left,
      PiLp.inner_apply, PiLp.inner_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [u]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hsub_eq : VariationalAnalysis.clarkeGradSubdiff
      (fun z : EuclideanSpace ℝ V ↦ G.pRayleigh p z.ofLp) x =
      VariationalAnalysis.clarkeGradSubdiff
        (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) x + {-(r * p) • u} := by
    rw [G.clarkeGradSubdiff_pRayleigh_eq_on_sphere hp1 hx]
    have hfn : (fun z : EuclideanSpace ℝ V ↦
        G.pDirichlet p z.ofLp - r * G.lpMuNormPow p z.ofLp) =
        (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) +
        (fun z : EuclideanSpace ℝ V ↦ -r * G.lpMuNormPow p z.ofLp) :=
      funext fun z ↦ by simp only [Pi.add_apply]; ring
    rw [hfn, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hN_strict]
  constructor
  · intro heig
    have hlam := G.rayleigh_eq_of_isEigenpair hp1 heig
    refine ⟨⟨hx_ne, ?_⟩, hlam⟩
    rw [hsub_eq, G.clarkeGradSubdiff_pDirichlet_eq hp1]
    obtain ⟨_, y, hyL, u', hu'S, hyu⟩ := heig
    have hu'_eq : u' = u.ofLp := by
      rwa [G.muPowerSignSet_eq_singleton_of_one_lt hp, Set.mem_singleton_iff] at hu'S
    refine ⟨WithLp.toLp 2 (p • y), ⟨y, hyL, rfl⟩, -(r * p) • u, rfl, ?_⟩
    ext v
    have hyv : y v = r * u.ofLp v := by
      have := congrFun hyu v
      simp only [Pi.smul_apply, smul_eq_mul, hu'_eq, hlam] at this
      exact this.symm
    simp only [PiLp.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hyv,
      PiLp.zero_apply]
    ring
  · rintro ⟨⟨_, h0_mem⟩, rfl⟩
    rw [hsub_eq, G.clarkeGradSubdiff_pDirichlet_eq hp1] at h0_mem
    obtain ⟨g, ⟨y, hyL, hgy⟩, _, rfl, hg_sum⟩ := h0_mem
    refine ⟨hx_ofLp, y, hyL, u.ofLp, ?_, ?_⟩
    · rw [G.muPowerSignSet_eq_singleton_of_one_lt hp]; rfl
    · ext v
      have hv0 := congrFun (congrArg WithLp.ofLp hg_sum) v
      have hgv := congrFun hgy.symm v
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, Pi.smul_apply,
        smul_eq_mul] at hv0 hgv ⊢
      have hp_eq : p * y v = p * (r * u.ofLp v) := by linarith
      exact (mul_right_inj' hp0.ne').mp hp_eq.symm

/-- **Rayleigh critical point implication at `p = 1`**: for `x ∈ G.lpMuSphereEuc 1`, if
`0 ∈ ∂^C R_1(x)`, then `(R_1(x), x)` is a `△_1`-eigenpair of `G`. -/
theorem isEigenpair_of_isRayleighCriticalPoint_one {x : EuclideanSpace ℝ V}
    (hx : x ∈ G.lpMuSphereEuc 1) (hcrit : G.IsRayleighCriticalPoint 1 x) :
    G.IsEigenpair 1 (G.pRayleigh 1 x.ofLp) x.ofLp := by
  have hx_ofLp : x.ofLp ≠ 0 := G.ne_zero_of_mem_lpMuSphere one_pos hx
  let r := G.pRayleigh 1 x.ofLp
  have h0_mem := hcrit.2
  rw [G.clarkeGradSubdiff_pRayleigh_eq_on_sphere le_rfl hx] at h0_mem
  have hQ_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet 1 z.ofLp) x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      (G.convexOn_pDirichlet le_rfl)
      ((G.continuous_pDirichlet one_pos).comp (PiLp.continuous_ofLp 2 _)).continuousAt
  have hN_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow 1 z.ofLp) x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      (G.convexOn_lpMuNormPow le_rfl)
      ((G.continuous_lpMuNormPow one_pos).comp (PiLp.continuous_ofLp 2 _)).continuousAt
  have hrN_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun z : EuclideanSpace ℝ V ↦ -(r * G.lpMuNormPow 1 z.ofLp)) x := by
    have hsmul : (fun z : EuclideanSpace ℝ V ↦ -(r * G.lpMuNormPow 1 z.ofLp)) =
        (-r) • (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow 1 z.ofLp) := by
      ext z; simp
    obtain ⟨K, hK_nn, U, hU, hK⟩ := hN_lip
    refine ⟨|r| * K, mul_nonneg (abs_nonneg r) hK_nn, U, hU, fun y hy z hz ↦ ?_⟩
    have hsub : -(r * G.lpMuNormPow 1 y.ofLp) - -(r * G.lpMuNormPow 1 z.ofLp) =
        (-r) * (G.lpMuNormPow 1 y.ofLp - G.lpMuNormPow 1 z.ofLp) := by ring
    calc |-(r * G.lpMuNormPow 1 y.ofLp) - -(r * G.lpMuNormPow 1 z.ofLp)|
      _ = |r| * |G.lpMuNormPow 1 y.ofLp - G.lpMuNormPow 1 z.ofLp| := by
        rw [hsub, abs_mul, abs_neg]
      _ ≤ |r| * (K * ‖y - z‖) := mul_le_mul_of_nonneg_left (hK y hy z hz) (abs_nonneg r)
      _ = (|r| * K) * ‖y - z‖ := (mul_assoc _ _ _).symm
  have hfn : (fun z : EuclideanSpace ℝ V ↦
      G.pDirichlet 1 z.ofLp - r * G.lpMuNormPow 1 z.ofLp) =
      (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet 1 z.ofLp) +
      (fun z : EuclideanSpace ℝ V ↦ -(r * G.lpMuNormPow 1 z.ofLp)) :=
    funext fun z ↦ sub_eq_add_neg _ _
  rw [hfn] at h0_mem
  have hadd := VariationalAnalysis.clarkeGradSubdiff_add_subset hQ_lip hrN_lip h0_mem
  obtain ⟨g₁, hg₁, g₂, hg₂, hg_sum⟩ := hadd
  rw [G.clarkeGradSubdiff_pDirichlet_eq le_rfl] at hg₁
  obtain ⟨y, hyL, hgy⟩ := hg₁
  have hsmul_fn : (fun z : EuclideanSpace ℝ V ↦ -(r * G.lpMuNormPow 1 z.ofLp)) =
      (-r) • (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow 1 z.ofLp) :=
    funext fun z ↦ by simp
  rw [hsmul_fn, VariationalAnalysis.clarkeGradSubdiff_smul hN_lip (-r),
    G.clarkeGradSubdiff_lpMuNormPow_one_eq] at hg₂
  obtain ⟨w, hw_mem, hgw⟩ := hg₂
  refine ⟨hx_ofLp, y, hyL, w.ofLp, hw_mem, ?_⟩
  ext v
  have hv0 := congrFun (congrArg WithLp.ofLp hg_sum) v
  have hgv := congrFun hgy.symm v
  have hwv := congrFun (congrArg WithLp.ofLp hgw) v
  have hgy1 : y v = g₁.ofLp v := by simpa using hgv.symm
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hv0 hwv
  simp only [Pi.smul_apply, smul_eq_mul]
  change r * w.ofLp v = y v
  linarith

end EigenpairsAndCriticalPoints

end SubmodularHypergraph

end
