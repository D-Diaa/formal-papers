module

public import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.RipsRetraction
public import PaperLib.Topology.MetricSpace.GromovBoundary.FloydCompletion

/-!
# Floyd-Metric Barycentric Projection on Vietoris–Rips Complexes

This module constructs the Floyd-metric barycentric projection `floydPsi` and its blended affine
extension `floydPhiRealFinsupp` on the Vietoris–Rips complex `X.ripsComplex d` of a connected,
locally finite, Gromov hyperbolic simple graph `X`, together with the four-point diameter
preservation bound (`floydPhiRealFinsupp_mem_realization`, `floydPsi_inr_mem_realization`),
coordinatewise continuity (`continuousAt_floydPsi_coord_of_ge`, `continuous_floydPhiVert_apply`),
and finite-support convergence in `K.SimplicialMetric`. These provide the technical foundation for
the global $\mathcal{Z}$-set contraction of `Metric.GromovCompactification oR` in
`RipsCompactificationContraction.lean` (Bestvina–Mess 1991, *J. Amer. Math. Soc.* 4(3), 469–481,
Theorem 1.2).

## Main declarations

- `PaperLib.instIsUnitGeodesicSpace_withGraphDist`: every connected simple graph with its graph
  metric `X.WithGraphDist` is a unit-geodesic metric space.
- `PaperLib.floydM`, `PaperLib.floydK`, `PaperLib.floydD0`: hyperbolicity-dependent constants.
- `PaperLib.floydPsi`, `PaperLib.floydPhiVert`, `PaperLib.floydPhiRealFinsupp`: Floyd-metric
  barycentric projection and its blended vertex/affine extension.
- `PaperLib.floydPhiRealFinsupp_mem_realization`, `PaperLib.floydPsi_inr_mem_realization`:
  realization membership for all scales `d ≥ floydD0 δ`.
- `PaperLib.tendsto_simplicialMetric_of_finite_support`,
  `PaperLib.continuousAt_floydPsi_coord_of_ge`, `PaperLib.continuous_floydPhiVert_apply`:
  continuity and finite-support convergence estimates.

## References

- Bestvina–Mess (1991), *The boundary of negatively curved groups*, *J. Amer. Math. Soc.* 4(3),
  469–481, Theorem 1.2.
-/

public section

open Filter Set Topology Metric TauCeti TauCeti.SetLike
open scoped unitInterval

namespace PaperLib

universe u

section UnitGeodesicGraph

/-- Every connected simple graph equipped with its graph metric `X.WithGraphDist` is a
unit-geodesic metric space. -/
theorem instIsUnitGeodesicSpace_withGraphDist {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] :
    Metric.IsUnitGeodesicSpace X.WithGraphDist := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist x.toVert y.toVert
  refine ⟨p.length, fun i ↦ SimpleGraph.WithGraphDist.ofVert (p.getVert i), ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, hp]
  · simp
  · simp
  · intro i hi
    rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    have hadj : X.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; simp

private lemma properSpace_withGraphDist {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] :
    ProperSpace X.WithGraphDist := by
  refine Metric.properSpace_of_finite_closedBall fun x r ↦ ?_
  let S := hconn.out.finite_dist_le x.toVert ⌊max r 0⌋₊
  refine (S.image SimpleGraph.WithGraphDist.ofVert).subset fun y hy ↦ ?_
  refine ⟨y.toVert, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_comm, SimpleGraph.dist_withGraphDist,
    SimpleGraph.realDist_def] at hy
  exact Nat.le_floor (hy.trans (le_max_left r 0))

end UnitGeodesicGraph

section FloydBarycentricContraction

private lemma expNegMulENNReal_lt_exp_imp {a r : ℝ} (ha : 0 < a) {t : ENNReal} :
    Metric.expNegMulENNReal a t < Real.exp (-a * r) →
      ENNReal.ofReal r ≤ t := by
  intro hlt
  by_cases htop : t = ⊤
  · subst htop; exact le_top
  · rw [Metric.expNegMulENNReal_eq_exp_of_ne_top a htop] at hlt
    have h1 : -a * t.toReal < -a * r := Real.exp_lt_exp.mp hlt
    have h2 : r < t.toReal := by nlinarith
    exact (ENNReal.ofReal_le_ofReal h2.le).trans (ENNReal.ofReal_toReal_le)

private lemma dist_getVert_le {V : Type u} (X : SimpleGraph V) [hconn : Fact X.Connected]
    {a b : V} (p : X.Walk a b) (i k : ℕ) (hik : i + k ≤ p.length) :
    X.dist (p.getVert i) (p.getVert (i + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : X.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
    have htri : dist (SimpleGraph.WithGraphDist.ofVert (Γ := X) (p.getVert i))
        (.ofVert (p.getVert (i + (k + 1)))) ≤
        dist (SimpleGraph.WithGraphDist.ofVert (Γ := X) (p.getVert i))
          (.ofVert (p.getVert (i + k))) +
        dist (SimpleGraph.WithGraphDist.ofVert (Γ := X) (p.getVert (i + k)))
          (.ofVert (p.getVert (i + (k + 1)))) := dist_triangle _ _ _
    simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at htri
    have htri_nat : X.dist (p.getVert i) (p.getVert (i + (k + 1))) ≤
        X.dist (p.getVert i) (p.getVert (i + k)) +
        X.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) := by
      exact_mod_cast htri
    have := ih (by omega)
    omega

private lemma graph_dist_triangle {V : Type u} (X : SimpleGraph V) [Fact X.Connected]
    (a b c : V) : X.dist a c ≤ X.dist a b + X.dist b c := by
  have h := dist_triangle (SimpleGraph.WithGraphDist.ofVert (Γ := X) a) (.ofVert b) (.ofVert c)
  simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at h
  exact_mod_cast h

private lemma exists_vert_dist_eq_and_extGromovProduct_ge {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (m : ℕ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    (hz : ∀ v : V, z = .inl _ (.ofVert v) → m ≤ X.dist o v) :
    ∃ w : V, X.dist o w = m ∧
      ENNReal.ofReal ((m : ℝ) - 2 * δ) ≤
        Metric.extGromovProduct (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
          (.inl _ (.ofVert w)) z := by
  let oX : X.WithGraphDist := .ofVert o
  have hex_mid : ∀ y : V, m ≤ X.dist o y →
      ∃ w : V, X.dist o w = m ∧ X.dist w y = X.dist o y - m := fun y hmy ↦ by
    obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist o y
    have hmlen : m ≤ p.length := hp.symm ▸ hmy
    let w : V := p.getVert m
    have how_le : X.dist o w ≤ m := by
      simpa using dist_getVert_le X p 0 m (by omega)
    have hwx_le : X.dist w y ≤ p.length - m := by
      have h := dist_getVert_le X p m (p.length - m) (by omega)
      rwa [show m + (p.length - m) = p.length by omega, p.getVert_length] at h
    have htri := graph_dist_triangle X o w y
    exact ⟨w, by omega, by omega⟩
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · have hmx : m ≤ X.dist o x.toVert := hz x.toVert rfl
    obtain ⟨w, hdist_ow, hdist_wx⟩ := hex_mid x.toVert hmx
    refine ⟨w, hdist_ow, ?_⟩
    rw [Metric.extGromovProduct_inl_inl]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Metric.gromovProduct_eq]
    simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, hdist_ow, hdist_wx]
    have hcast : ((X.dist o x.toVert - m : ℕ) : ℝ) = (X.dist o x.toVert : ℝ) - (m : ℝ) :=
      Nat.cast_sub hmx
    rw [hcast]
    linarith [hδ.nonneg]
  · obtain ⟨u, hu, hξ⟩ := Metric.GromovBoundary.exists_rep ξ
    have hdist_top : Tendsto (fun n ↦ dist oX (u n)) atTop atTop :=
      hu.tendsto_dist_atTop
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hdist_top (m : ℝ)).exists_forall_of_atTop
    have hex_w : ∀ n : ℕ, ∃ w : V, X.dist o w = m ∧
        (N ≤ n → X.dist w (u n).toVert = X.dist o (u n).toVert - m) := fun n ↦ by
      by_cases hn : N ≤ n
      · have hm_le : m ≤ X.dist o (u n).toVert := by
          have h1 := hN n hn
          rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at h1
          exact_mod_cast h1
        obtain ⟨w, h1, h2⟩ := hex_mid (u n).toVert hm_le
        exact ⟨w, h1, fun _ ↦ h2⟩
      · have hm_le : m ≤ X.dist o (u N).toVert := by
          have h1 := hN N le_rfl
          rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at h1
          exact_mod_cast h1
        obtain ⟨w, h1, _⟩ := hex_mid (u N).toVert hm_le
        exact ⟨w, h1, fun h ↦ absurd h hn⟩
    choose wseq hw_dist hw_wx using hex_w
    let S : Set V := {v : V | X.dist o v ≤ m}
    have hSfin : S.Finite := hconn.out.finite_dist_le o m
    have _ : Finite S := hSfin.to_subtype
    have hmem : ∀ n, wseq n ∈ S := fun n ↦ (hw_dist n).le
    obtain ⟨w, hinf⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨wseq n, hmem n⟩ : S))
    have hfreq : ∃ᶠ n in atTop, wseq n = w.1 := by
      rw [Filter.frequently_atTop]
      intro M
      have hset_inf : {n : ℕ | wseq n = w.1}.Infinite :=
        (Set.infinite_coe_iff.mp hinf).mono fun n hn ↦ congrArg Subtype.val hn
      obtain ⟨n, hn, hM⟩ := hset_inf.exists_gt M
      exact ⟨n, hM.le, hn⟩
    have hw_eq : X.dist o w.1 = m := by
      obtain ⟨n, _, hn⟩ := (Filter.frequently_atTop.mp hfreq) 0
      exact hn ▸ hw_dist n
    refine ⟨w.1, hw_eq, ?_⟩
    have hgp_eq : ∀ n, N ≤ n → wseq n = w.1 →
        Metric.gromovProduct oX (.ofVert w.1) (u n) = (m : ℝ) := by
      intro n hn hwn
      have hm_le : m ≤ X.dist o (u n).toVert := by
        have h1 := hN n hn
        rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at h1
        exact_mod_cast h1
      have hwx := hwn ▸ hw_wx n hn
      rw [Metric.gromovProduct_eq]
      simp only [oX, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, hw_eq, hwx]
      have hcast : ((X.dist o (u n).toVert - m : ℕ) : ℝ) = (X.dist o (u n).toVert : ℝ) - (m : ℝ) :=
        Nat.cast_sub hm_le
      rw [hcast]; ring
    obtain ⟨K₀, hK₀⟩ := hu (m : ℝ)
    have hle_liminf : ENNReal.ofReal ((m : ℝ) - δ) ≤
        Metric.seqPairLiminf oX (fun _ ↦ .ofVert w.1) u := by
      refine le_iSup_of_le (max N K₀) (le_iInf fun _ ↦ le_iInf fun _ ↦
        le_iInf fun n ↦ le_iInf fun hn ↦ ?_)
      obtain ⟨k, hk, hwk⟩ := (Filter.frequently_atTop.mp hfreq) (max N K₀)
      have h1 : Metric.gromovProduct oX (.ofVert w.1) (u k) = (m : ℝ) :=
        hgp_eq k ((le_max_left _ _).trans hk) hwk
      have h2 : (m : ℝ) ≤ Metric.gromovProduct oX (u k) (u n) :=
        hK₀ k ((le_max_right _ _).trans hk) n ((le_max_right _ _).trans hn)
      have hhyp := hδ.2 oX (.ofVert w.1) (u k) (u n)
      have hmin : (m : ℝ) ≤ min (Metric.gromovProduct oX (.ofVert w.1) (u k))
          (Metric.gromovProduct oX (u k) (u n)) := le_min h1.ge h2
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hrep_w : Metric.GromovCompactification.IsRep (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
        (.inl _ (.ofVert w.1)) (fun _ ↦ .ofVert w.1) :=
      (Metric.GromovCompactification.isRep_inl_iff _ _).mpr rfl
    have hrep_ξ : Metric.GromovCompactification.IsRep (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
        (.inr _ ξ) u := ⟨hu, hξ⟩
    exact ((ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])).trans hle_liminf).trans
      (Metric.seqPairLiminf_le_extGromovProduct hrep_w hrep_ξ)

private noncomputable def floydA (δ : ℝ) : ℝ := Real.log 2 / (δ + 1)

private lemma floydA_pos {δ : ℝ} (hδ0 : 0 ≤ δ) : 0 < floydA δ :=
  div_pos (Real.log_pos one_lt_two) (by linarith)

private lemma floydA_mul_le {δ : ℝ} (hδ0 : 0 ≤ δ) : floydA δ * δ ≤ Real.log 2 := by
  unfold floydA
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

private noncomputable def floydC1 (δ : ℝ) : ℝ := (1 / 4 : ℝ) * Real.exp (-(floydA δ))

private noncomputable def floydC2 (δ : ℝ) : ℝ :=
  (1 + Real.exp (-(floydA δ))) / (1 - Real.exp (-(floydA δ))) * Real.exp (2 * floydA δ * δ)

private noncomputable def floydC3 (δ : ℝ) : ℝ := 2 * floydC2 δ * Real.exp (2 * floydA δ * δ)

/-- Logarithmic Gromov-product slack constant for the Floyd-metric barycentric projection. -/
noncomputable def floydM (δ : ℝ) : ℝ := Real.log (floydC3 δ / floydC1 δ) / floydA δ

/-- Radius shift constant `2 + 2 * δ` separating the blending annulus from the Floyd projection. -/
noncomputable def floydK (δ : ℝ) : ℝ := 2 + 2 * δ

/-- Explicit formula for `floydK`. -/
@[simp]
theorem floydK_eq (δ : ℝ) : floydK δ = 2 + 2 * δ := by
  unfold floydK; linarith

/-- Scale threshold `d₀(δ) ≥ 1` above which the Floyd projection preserves Rips simplices. -/
noncomputable def floydD0 (δ : ℝ) : ℕ :=
  max 1 ⌈floydK δ + 2 + 2 * floydM δ + 4 * δ + 2⌉₊

/-- The Floyd Rips scale threshold is always at least `1`. -/
theorem one_le_floydD0 (δ : ℝ) : 1 ≤ floydD0 δ := by
  exact le_max_left _ _

private lemma floydC1_pos {δ : ℝ} (_hδ0 : 0 ≤ δ) : 0 < floydC1 δ := by
  unfold floydC1; positivity

private lemma floydC2_pos {δ : ℝ} (hδ0 : 0 ≤ δ) : 0 < floydC2 δ := by
  unfold floydC2
  have ha := floydA_pos hδ0
  have hden : 0 < 1 - Real.exp (-(floydA δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  positivity

private lemma floydC3_pos {δ : ℝ} (hδ0 : 0 ≤ δ) : 0 < floydC3 δ := by
  unfold floydC3; have := floydC2_pos hδ0; positivity

private lemma floydC1_lt_floydC3 {δ : ℝ} (hδ0 : 0 ≤ δ) : floydC1 δ < floydC3 δ := by
  have ha := floydA_pos hδ0
  have hexp_lt : Real.exp (-(floydA δ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-(floydA δ)) := sub_pos.mpr hexp_lt
  have hfrac : 1 < (1 + Real.exp (-(floydA δ))) / (1 - Real.exp (-(floydA δ))) := by
    rw [one_lt_div hden]; linarith [Real.exp_pos (-(floydA δ))]
  have he1 : 1 ≤ Real.exp (2 * floydA δ * δ) :=
    Real.one_le_exp (by positivity)
  have hC2 : 1 < floydC2 δ := by
    unfold floydC2
    calc (1 : ℝ) < (1 + Real.exp (-(floydA δ))) / (1 - Real.exp (-(floydA δ))) := hfrac
      _ ≤ _ := le_mul_of_one_le_right (by linarith) he1
  have hC1 : floydC1 δ < 1 := by
    unfold floydC1; linarith
  have hC3 : 2 < floydC3 δ := by
    unfold floydC3
    have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ 2 * floydC2 δ)
    linarith
  linarith

private lemma floydM_pos {δ : ℝ} (hδ0 : 0 ≤ δ) : 0 < floydM δ := by
  unfold floydM
  refine div_pos (Real.log_pos ?_) (floydA_pos hδ0)
  rw [one_lt_div (floydC1_pos hδ0)]
  exact floydC1_lt_floydC3 hδ0

private lemma floydC3_eq_C1_mul_exp {δ : ℝ} (hδ0 : 0 ≤ δ) :
    floydC3 δ = floydC1 δ * Real.exp (floydA δ * floydM δ) := by
  unfold floydM
  have ha := (floydA_pos hδ0).ne'
  rw [mul_div_cancel₀ _ ha, Real.exp_log (div_pos (floydC3_pos hδ0) (floydC1_pos hδ0)),
    mul_div_cancel₀ _ (floydC1_pos hδ0).ne']

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  refine Finset.induction_on s (by simp) fun x t hx _ ↦ by
    simp [Finset.sum_insert hx]

private lemma finsupp_sum_finset_sum_linear {ι α : Type*}
    (s : Finset ι) (f : ι → α →₀ ℝ) :
    (∑ i ∈ s, f i).sum (fun _ r ↦ r) = ∑ i ∈ s, (f i).sum (fun _ r ↦ r) := by
  classical
  refine Finset.induction_on s (by simp) fun x t hx ih ↦ ?_
  rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.sum_add_index (by simp) (by intros; simp),
    ih]

private lemma finsupp_sum_smul_linear {α : Type*} (c : ℝ) (f : α →₀ ℝ) :
    (c • f).sum (fun _ r ↦ r) = c * f.sum (fun _ r ↦ r) := by
  rw [Finsupp.sum_smul_index' (by simp)]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]

/-- Continuous Floyd-metric weight on vertex `w` at radius `t` and target `z ∈ X̄`. -/
private noncomputable def floydWeight {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist)
    (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    (w : V) : ℝ :=
  let _ : Metric.IsUnitGeodesicSpace X.WithGraphDist := instIsUnitGeodesicSpace_withGraphDist X
  let oX : X.WithGraphDist := .ofVert o
  let F := Metric.gromovToFloydCompletion oX (floydA_pos hδ.nonneg)
  max 0 (1 - |(X.dist o w : ℝ) - max 0 t|) *
    max 0 (floydC3 δ * Real.exp (-(floydA δ) * (X.dist o w : ℝ)) -
      dist (F (.inl oX (.ofVert w))) (F z))

private lemma floydWeight_nonneg {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist)
    (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    (w : V) : 0 ≤ floydWeight X hδ o t z w :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

private lemma floydWeight_eq_zero_of_abs_ge_one {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist)
    (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    (w : V) (h : 1 ≤ |(X.dist o w : ℝ) - max 0 t|) :
    floydWeight X hδ o t z w = 0 := by
  unfold floydWeight
  have h0 : max (0 : ℝ) (1 - |(X.dist o w : ℝ) - max 0 t|) = 0 :=
    max_eq_left (by linarith)
  simp [h0]

private lemma floydWeight_pos_imp {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist)
    (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    (w : V) (hpos : 0 < floydWeight X hδ o t z w) :
    |(X.dist o w : ℝ) - max 0 t| < 1 ∧
      ENNReal.ofReal ((X.dist o w : ℝ) - floydM δ) ≤
        Metric.extGromovProduct (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
          (.inl _ (.ofVert w)) z := by
  let _ : Metric.IsUnitGeodesicSpace X.WithGraphDist := instIsUnitGeodesicSpace_withGraphDist X
  let oX : X.WithGraphDist := .ofVert o
  let F := Metric.gromovToFloydCompletion oX (floydA_pos hδ.nonneg)
  have hfac : 0 < max 0 (1 - |(X.dist o w : ℝ) - max 0 t|) ∧
      0 < max 0 (floydC3 δ * Real.exp (-(floydA δ) * (X.dist o w : ℝ)) -
        dist (F (.inl oX (.ofVert w))) (F z)) := by
    by_contra hnot
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · have h1' : max 0 (1 - |(X.dist o w : ℝ) - max 0 t|) = 0 :=
        le_antisymm (not_lt.mp h1) (le_max_left _ _)
      have : floydWeight X hδ o t z w = 0 := by unfold floydWeight; rw [h1', zero_mul]
      linarith
    · have h2' : max 0 (floydC3 δ * Real.exp (-(floydA δ) * (X.dist o w : ℝ)) -
          dist (F (.inl oX (.ofVert w))) (F z)) = 0 :=
        le_antisymm (not_lt.mp h2) (le_max_left _ _)
      have : floydWeight X hδ o t z w = 0 := by
        change max 0 (1 - |(X.dist o w : ℝ) - max 0 t|) *
          max 0 (floydC3 δ * Real.exp (-(floydA δ) * (X.dist o w : ℝ)) -
            dist (F (.inl oX (.ofVert w))) (F z)) = 0
        rw [h2', mul_zero]
      linarith
  have habs : |(X.dist o w : ℝ) - max 0 t| < 1 := by
    rcases lt_max_iff.mp hfac.1 with h0 | h1 <;> linarith
  have hdist : dist (F (.inl oX (.ofVert w))) (F z) <
      floydC3 δ * Real.exp (-(floydA δ) * (X.dist o w : ℝ)) := by
    rcases lt_max_iff.mp hfac.2 with h0 | h1 <;> linarith
  refine ⟨habs, ?_⟩
  by_cases heq : Metric.GromovCompactification.inl oX (.ofVert w) = z
  · rw [← heq, Metric.extGromovProduct_inl_inl, Metric.gromovProduct_self]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    linarith [floydM_pos hδ.nonneg]
  · have hlow := Metric.quarter_exp_neg_le_dist_gromovToFloydCompletion hδ oX
      (floydA_pos hδ.nonneg) (floydA_mul_le hδ.nonneg) heq
    have hlt : floydC1 δ * Metric.expNegMulENNReal (floydA δ)
        (Metric.extGromovProduct oX (.inl oX (.ofVert w)) z) <
        floydC3 δ * Real.exp (-(floydA δ) * (X.dist o w : ℝ)) := lt_of_le_of_lt hlow hdist
    rw [floydC3_eq_C1_mul_exp hδ.nonneg, mul_assoc, ← Real.exp_add] at hlt
    have hlt' : Metric.expNegMulENNReal (floydA δ)
        (Metric.extGromovProduct oX (.inl oX (.ofVert w)) z) <
        Real.exp (-(floydA δ) * ((X.dist o w : ℝ) - floydM δ)) := by
      have hc := lt_of_mul_lt_mul_left hlt (floydC1_pos hδ.nonneg).le
      convert hc using 2; ring
    exact expNegMulENNReal_lt_exp_imp (floydA_pos hδ.nonneg) hlt'

private lemma floydWeight_eq_zero_of_nonpos {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist)
    (o : V) {t : ℝ} (ht : t ≤ 0)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    {w : V} (hw : w ≠ o) : floydWeight X hδ o t z w = 0 := by
  apply floydWeight_eq_zero_of_abs_ge_one
  rw [max_eq_left ht, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
  have hpos : 1 ≤ X.dist o w := by
    by_contra h0
    have hEq0 : X.dist o w = 0 := by omega
    exact hw ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hEq0).resolve_right
      (not_not.mpr ((Fact.out : X.Connected) o w))).symm
  exact_mod_cast hpos

private lemma exists_floydWeight_pos {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    (hz : ∀ v : V, z = .inl _ (.ofVert v) → max 0 t ≤ (X.dist o v : ℝ)) :
    ∃ w : V, 0 < floydWeight X hδ o t z w := by
  let _ : Metric.IsUnitGeodesicSpace X.WithGraphDist := instIsUnitGeodesicSpace_withGraphDist X
  let oX : X.WithGraphDist := .ofVert o
  let t' : ℝ := max 0 t
  have ht' : 0 ≤ t' := le_max_left 0 t
  let m : ℕ := ⌊t'⌋₊
  have hm_le : (m : ℝ) ≤ t' := Nat.floor_le ht'
  have htm_lt : t' < (m : ℝ) + 1 := Nat.lt_floor_add_one t'
  have hzm : ∀ v : V, z = .inl _ (.ofVert v) → m ≤ X.dist o v := fun v hv ↦ by
    have hle : (m : ℝ) ≤ (X.dist o v : ℝ) := hm_le.trans (hz v hv)
    exact_mod_cast hle
  obtain ⟨w, hw_dist, hw_gp⟩ := exists_vert_dist_eq_and_extGromovProduct_ge X hδ o m z hzm
  refine ⟨w, ?_⟩
  unfold floydWeight
  apply mul_pos
  · apply lt_max_of_lt_right
    rw [hw_dist]
    have habs : |(m : ℝ) - t'| = t' - (m : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [habs]; linarith
  · apply lt_max_of_lt_right
    have hup := Metric.dist_gromovToFloydCompletion_le hδ oX (floydA_pos hδ.nonneg)
      (.inl oX (.ofVert w)) z
    have hanti := Metric.expNegMulENNReal_anti (floydA_pos hδ.nonneg).le hw_gp
    have hexp_le : Metric.expNegMulENNReal (floydA δ) (ENNReal.ofReal ((m : ℝ) - 2 * δ)) ≤
        Real.exp (-(floydA δ) * ((m : ℝ) - 2 * δ)) := by
      rw [Metric.expNegMulENNReal_eq_exp_of_ne_top _ ENNReal.ofReal_ne_top]
      apply Real.exp_le_exp.mpr
      have h1 : (m : ℝ) - 2 * δ ≤ (ENNReal.ofReal ((m : ℝ) - 2 * δ)).toReal := by
        rcases le_or_gt ((m : ℝ) - 2 * δ) 0 with hle | hgt
        · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero]; exact hle
        · rw [ENNReal.toReal_ofReal hgt.le]
      nlinarith [floydA_pos hδ.nonneg]
    have hup' : dist
        (Metric.gromovToFloydCompletion oX (floydA_pos hδ.nonneg) (.inl oX (.ofVert w)))
        (Metric.gromovToFloydCompletion oX (floydA_pos hδ.nonneg) z) ≤
        floydC2 δ * Real.exp (2 * floydA δ * δ) * Real.exp (-(floydA δ) * (m : ℝ)) := by
      calc _ ≤ floydC2 δ * Metric.expNegMulENNReal (floydA δ)
            (Metric.extGromovProduct oX (.inl oX (.ofVert w)) z) := hup
        _ ≤ floydC2 δ * Real.exp (-(floydA δ) * ((m : ℝ) - 2 * δ)) :=
            mul_le_mul_of_nonneg_left (hanti.trans hexp_le) (floydC2_pos hδ.nonneg).le
        _ = floydC2 δ * Real.exp (2 * floydA δ * δ) * Real.exp (-(floydA δ) * (m : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hC3_half : floydC2 δ * Real.exp (2 * floydA δ * δ) < floydC3 δ := by
      unfold floydC3
      have : 0 < floydC2 δ * Real.exp (2 * floydA δ * δ) :=
        mul_pos (floydC2_pos hδ.nonneg) (Real.exp_pos _)
      linarith
    rw [hw_dist]
    have hstrict := mul_lt_mul_of_pos_right hC3_half (Real.exp_pos (-(floydA δ) * (m : ℝ)))
    linarith

/-- Finite set of vertices within graph distance `R` of `o`. -/
noncomputable def floydBallFinset {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] (o : V) (R : ℕ) : Finset V :=
  (hconn.out.finite_dist_le o R).toFinset

/-- Membership characterization for `floydBallFinset`. -/
theorem mem_floydBallFinset {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] (o : V) (R : ℕ) {w : V} :
    w ∈ floydBallFinset X o R ↔ X.dist o w ≤ R :=
  Set.Finite.mem_toFinset _

/-- Normalized Floyd barycenter in `V →₀ ℝ`, defaulting to `Finsupp.single o 1` if total weight
is zero. -/
noncomputable def floydPsi {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)) :
    V →₀ ℝ :=
  let S := floydBallFinset X o (⌈max 0 t⌉₊ + 1)
  let tot := ∑ w ∈ S, floydWeight X hδ o t z w
  if tot = 0 then Finsupp.single o 1
  else ∑ w ∈ S, (floydWeight X hδ o t z w / tot) • Finsupp.single w (1 : ℝ)

private lemma floydWeight_support_subset_ball {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    {R : ℕ} (hR : max 0 t + 1 ≤ (R : ℝ)) {w : V} (hw : floydWeight X hδ o t z w ≠ 0) :
    w ∈ floydBallFinset X o R := by
  have hpos : 0 < floydWeight X hδ o t z w :=
    lt_of_le_of_ne (floydWeight_nonneg X hδ o t z w) hw.symm
  have habs := (floydWeight_pos_imp X hδ o t z w hpos).1
  rw [mem_floydBallFinset]
  have hlt : (X.dist o w : ℝ) < (R : ℝ) := by
    have := (abs_lt.mp habs).2; linarith
  exact_mod_cast hlt.le

private lemma floydPsi_sum_pos {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    (hz : ∀ v : V, z = .inl _ (.ofVert v) → max 0 t ≤ (X.dist o v : ℝ)) :
    0 < ∑ w ∈ floydBallFinset X o (⌈max 0 t⌉₊ + 1), floydWeight X hδ o t z w := by
  obtain ⟨w, hw⟩ := exists_floydWeight_pos X hδ o t z hz
  have hw_mem : w ∈ floydBallFinset X o (⌈max 0 t⌉₊ + 1) := by
    refine floydWeight_support_subset_ball X hδ o t z ?_ hw.ne'
    push_cast; linarith [Nat.le_ceil (max 0 t)]
  exact Finset.sum_pos' (fun u _ ↦ floydWeight_nonneg X hδ o t z u) ⟨w, hw_mem, hw⟩

private lemma floydPsi_apply_eq_div {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    {R : ℕ} (hR : max 0 t + 1 ≤ (R : ℝ))
    (htot : 0 < ∑ w ∈ floydBallFinset X o (⌈max 0 t⌉₊ + 1), floydWeight X hδ o t z w) (w : V) :
    floydPsi X hδ o t z w =
      floydWeight X hδ o t z w / (∑ u ∈ floydBallFinset X o R, floydWeight X hδ o t z u) := by
  classical
  let S0 := floydBallFinset X o (⌈max 0 t⌉₊ + 1)
  let SR := floydBallFinset X o R
  have hS0_eq_SR : ∑ u ∈ S0, floydWeight X hδ o t z u = ∑ u ∈ SR, floydWeight X hδ o t z u := by
    refine Finset.sum_bij_ne_zero (fun u _ _ ↦ u) ?_ ?_ ?_ ?_
    · intro u _ hu; exact floydWeight_support_subset_ball X hδ o t z hR hu
    · intro _ _ _ _ _ _ h; exact h
    · intro u _ hu
      refine ⟨u, floydWeight_support_subset_ball X hδ o t z ?_ hu, hu, rfl⟩
      push_cast; linarith [Nat.le_ceil (max 0 t)]
    · intro _ _ _; rfl
  unfold floydPsi
  dsimp only
  simp only [htot.ne', ↓reduceIte]
  rw [finsupp_finset_sum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  rw [show ∑ u ∈ floydBallFinset X o (⌈max 0 t⌉₊ + 1), floydWeight X hδ o t z u =
      ∑ u ∈ SR, floydWeight X hδ o t z u from hS0_eq_SR]
  by_cases hw : w ∈ floydBallFinset X o (⌈max 0 t⌉₊ + 1)
  · simp [hw, SR]
  · simp only [hw, ↓reduceIte]
    have hw0 : floydWeight X hδ o t z w = 0 := by
      by_contra hne
      exact hw (floydWeight_support_subset_ball X hδ o t z
        (by push_cast; linarith [Nat.le_ceil (max 0 t)]) hne)
    rw [hw0, zero_div]

private lemma floydPsi_nonneg {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    (w : V) : 0 ≤ floydPsi X hδ o t z w := by
  classical
  unfold floydPsi
  dsimp only
  split_ifs with h0
  · simp [Finsupp.single_apply]; split_ifs <;> norm_num
  · rw [finsupp_finset_sum_apply]
    refine Finset.sum_nonneg fun u _ ↦ ?_
    have htot_nonneg : 0 ≤ ∑ v ∈ floydBallFinset X o (⌈max 0 t⌉₊ + 1),
        floydWeight X hδ o t z v :=
      Finset.sum_nonneg fun v _ ↦ floydWeight_nonneg X hδ o t z v
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs
    · exact mul_nonneg (div_nonneg (floydWeight_nonneg X hδ o t z u) htot_nonneg) zero_le_one
    · simp

private lemma floydPsi_sum_eq_one {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)) :
    (floydPsi X hδ o t z).sum (fun _ r ↦ r) = 1 := by
  classical
  unfold floydPsi
  dsimp only
  split_ifs with h0
  · simp
  · rw [finsupp_sum_finset_sum_linear]
    simp only [finsupp_sum_smul_linear, Finsupp.sum_single_index, mul_one, ← Finset.sum_div]
    exact div_self h0

/-- For `t ≤ 0`, `floydPsi` collapses to the point mass at `o`. -/
theorem floydPsi_of_nonpos {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {t : ℝ} (ht : t ≤ 0)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)) :
    floydPsi X hδ o t z = Finsupp.single o 1 := by
  classical
  have htot := floydPsi_sum_pos X hδ o t z
    (fun v _ ↦ by rw [max_eq_left ht]; exact Nat.cast_nonneg _)
  have hsum_eq1 : ∑ u ∈ floydBallFinset X o 1, floydWeight X hδ o t z u =
      floydWeight X hδ o t z o := by
    rw [Finset.sum_eq_single o]
    · intro u _ hu; exact floydWeight_eq_zero_of_nonpos X hδ o ht z hu
    · intro hnot
      exfalso; exact hnot (by rw [mem_floydBallFinset]; simp)
  have hwo_pos : 0 < floydWeight X hδ o t z o := by
    have hsum_eq : ∑ u ∈ floydBallFinset X o (⌈max 0 t⌉₊ + 1), floydWeight X hδ o t z u =
        floydWeight X hδ o t z o := by
      rw [Finset.sum_eq_single o]
      · intro u _ hu; exact floydWeight_eq_zero_of_nonpos X hδ o ht z hu
      · intro hnot
        exfalso; exact hnot (by rw [mem_floydBallFinset]; simp)
    linarith
  ext w
  rw [floydPsi_apply_eq_div X hδ o t z (R := 1) (by rw [max_eq_left ht]; norm_num) htot w,
    hsum_eq1]
  by_cases hw : w = o
  · subst hw; simp [div_self hwo_pos.ne']
  · simp [Ne.symm hw, floydWeight_eq_zero_of_nonpos X hδ o ht z hw]

/-- Support points of `floydPsi` lie in the shell `|d_X(o, w) - max 0 t| < 1` and have large
extended Gromov product with `z`. -/
theorem mem_support_floydPsi_imp {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (t : ℝ)
    (z : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o))
    (hz : ∀ v : V, z = .inl _ (.ofVert v) → max 0 t ≤ (X.dist o v : ℝ))
    {w : V} (hw : w ∈ (floydPsi X hδ o t z).support) :
    |(X.dist o w : ℝ) - max 0 t| < 1 ∧
      ENNReal.ofReal ((X.dist o w : ℝ) - floydM δ) ≤
        Metric.extGromovProduct (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
          (.inl _ (.ofVert w)) z := by
  have htot := floydPsi_sum_pos X hδ o t z hz
  have hne : floydPsi X hδ o t z w ≠ 0 := Finsupp.mem_support_iff.mp hw
  rw [floydPsi_apply_eq_div X hδ o t z (R := ⌈max 0 t⌉₊ + 1)
    (by push_cast; linarith [Nat.le_ceil (max 0 t)]) htot w] at hne
  have hwpos : 0 < floydWeight X hδ o t z w := by
    have hwn := floydWeight_nonneg X hδ o t z w
    have hwn0 : floydWeight X hδ o t z w ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_div])
    exact lt_of_le_of_ne hwn hwn0.symm
  exact floydWeight_pos_imp X hδ o t z w hwpos

/-- Blend coefficient `θ(r, v) = clamp_{[0, 1]}(r - d_X(o, v))`. -/
private noncomputable def floydTheta {V : Type u} (X : SimpleGraph V) (o : V) (r : ℝ) (v : V) :
    ℝ :=
  min 1 (max 0 (r - (X.dist o v : ℝ)))

private lemma floydTheta_nonneg {V : Type u} (X : SimpleGraph V) (o : V) (r : ℝ) (v : V) :
    0 ≤ floydTheta X o r v :=
  le_min zero_le_one (le_max_left _ _)

private lemma floydTheta_le_one {V : Type u} (X : SimpleGraph V) (o : V) (r : ℝ) (v : V) :
    floydTheta X o r v ≤ 1 :=
  min_le_left _ _

private lemma floydTheta_eq_one_of_le {V : Type u} (X : SimpleGraph V) (o : V) {r : ℝ} {v : V}
    (h : (X.dist o v : ℝ) ≤ r - 1) : floydTheta X o r v = 1 := by
  unfold floydTheta; rw [max_eq_right (by linarith), min_eq_left (by linarith)]

private lemma floydTheta_eq_zero_of_ge {V : Type u} (X : SimpleGraph V) (o : V) {r : ℝ} {v : V}
    (h : r ≤ (X.dist o v : ℝ)) : floydTheta X o r v = 0 := by
  unfold floydTheta; rw [max_eq_left (by linarith), min_eq_right zero_le_one]

private lemma floydTheta_pos_imp {V : Type u} (X : SimpleGraph V) (o : V) {r : ℝ} {v : V}
    (h : 0 < floydTheta X o r v) : (X.dist o v : ℝ) < r := by
  by_contra hge; push Not at hge
  rw [floydTheta_eq_zero_of_ge X o hge] at h; exact lt_irrefl 0 h

private lemma floydTheta_lt_one_imp {V : Type u} (X : SimpleGraph V) (o : V) {r : ℝ} {v : V}
    (h : floydTheta X o r v < 1) : r - 1 < (X.dist o v : ℝ) := by
  by_contra hle; push Not at hle
  rw [floydTheta_eq_one_of_le X o hle] at h; exact lt_irrefl 1 h

/-- Vertex-level contraction map `Φ_r(v) ∈ V →₀ ℝ`. -/
noncomputable def floydPhiVert {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (r : ℝ) (v : V) :
    V →₀ ℝ :=
  floydTheta X o r v • Finsupp.single v (1 : ℝ) +
    (1 - floydTheta X o r v) • floydPsi X hδ o (r - floydK δ) (.inl _ (.ofVert v))

private lemma floydPhiVert_nonneg {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (r : ℝ) (v w : V) :
    0 ≤ floydPhiVert X hδ o r v w := by
  unfold floydPhiVert
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  refine add_nonneg (mul_nonneg (floydTheta_nonneg X o r v) ?_)
    (mul_nonneg (sub_nonneg.mpr (floydTheta_le_one X o r v)) (floydPsi_nonneg X hδ o _ _ w))
  classical simp [Finsupp.single_apply]; split_ifs <;> norm_num

private lemma floydPhiVert_sum_eq_one {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (r : ℝ) (v : V) :
    (floydPhiVert X hδ o r v).sum (fun _ s ↦ s) = 1 := by
  classical
  unfold floydPhiVert
  rw [Finsupp.sum_add_index (by simp) (by intros; simp),
    finsupp_sum_smul_linear, finsupp_sum_smul_linear,
    Finsupp.sum_single_index (by simp), floydPsi_sum_eq_one]
  ring

/-- Inside the inner ball `d_X(o, v) ≤ r - 1`, `floydPhiVert` fixes `v`. -/
theorem floydPhiVert_eq_single_of_le {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {r : ℝ} {v : V}
    (h : (X.dist o v : ℝ) ≤ r - 1) :
    floydPhiVert X hδ o r v = Finsupp.single v 1 := by
  unfold floydPhiVert
  rw [floydTheta_eq_one_of_le X o h]; simp

/-- Outside the ball `r ≤ d_X(o, v)`, `floydPhiVert` agrees with `floydPsi`. -/
theorem floydPhiVert_eq_psi_of_ge {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {r : ℝ} {v : V}
    (h : r ≤ (X.dist o v : ℝ)) :
    floydPhiVert X hδ o r v = floydPsi X hδ o (r - floydK δ) (.inl _ (.ofVert v)) := by
  unfold floydPhiVert
  rw [floydTheta_eq_zero_of_ge X o h]; simp

/-- Support dichotomy for `floydPhiVert`. -/
theorem mem_support_floydPhiVert_cases {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (r : ℝ) {v w : V}
    (hw : w ∈ (floydPhiVert X hδ o r v).support) :
    (w = v ∧ (X.dist o v : ℝ) < r) ∨
      (r - 1 < (X.dist o v : ℝ) ∧
        w ∈ (floydPsi X hδ o (r - floydK δ) (.inl _ (.ofVert v))).support) := by
  have hne : floydPhiVert X hδ o r v w ≠ 0 := Finsupp.mem_support_iff.mp hw
  unfold floydPhiVert at hne
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hne
  by_cases h1 : floydTheta X o r v * Finsupp.single v (1 : ℝ) w ≠ 0
  · left
    have hθ : floydTheta X o r v ≠ 0 := left_ne_zero_of_mul h1
    have hs : Finsupp.single v (1 : ℝ) w ≠ 0 := right_ne_zero_of_mul h1
    have hwv : w = v := by
      by_contra hne_wv; exact hs (Finsupp.single_eq_of_ne hne_wv)
    exact ⟨hwv, floydTheta_pos_imp X o (lt_of_le_of_ne (floydTheta_nonneg X o r v) hθ.symm)⟩
  · right
    push Not at h1
    rw [h1, zero_add] at hne
    have hθ1 : 1 - floydTheta X o r v ≠ 0 := left_ne_zero_of_mul hne
    have hpsi : floydPsi X hδ o (r - floydK δ) (.inl _ (.ofVert v)) w ≠ 0 :=
      right_ne_zero_of_mul hne
    have hlt1 : floydTheta X o r v < 1 :=
      lt_of_le_of_ne (floydTheta_le_one X o r v) (fun heq ↦ hθ1 (by linarith))
    exact ⟨floydTheta_lt_one_imp X o hlt1, Finsupp.mem_support_iff.mpr hpsi⟩

private lemma gromovProduct_ge_of_mem_support_psi_inl {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {r : ℝ} {v w : V}
    (hv : r - 1 < (X.dist o v : ℝ)) (hrK : 0 < r - floydK δ)
    (hw : w ∈ (floydPsi X hδ o (r - floydK δ) (.inl _ (.ofVert v))).support) :
    |(X.dist o w : ℝ) - (r - floydK δ)| < 1 ∧
      (X.dist o w : ℝ) - floydM δ ≤
        Metric.gromovProduct (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
          (.ofVert w) (.ofVert v) := by
  have hz : ∀ v' : V,
      Metric.GromovCompactification.inl (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) (.ofVert v) =
        .inl _ (.ofVert v') → max 0 (r - floydK δ) ≤ (X.dist o v' : ℝ) := by
    intro v' hv'
    have hEq : v = v' := congrArg SimpleGraph.WithGraphDist.toVert
      (Metric.GromovCompactification.inl_inj.mp hv')
    subst hEq
    rw [max_eq_right hrK.le]
    unfold floydK
    linarith [hδ.nonneg]
  have ⟨habs, hgp⟩ := mem_support_floydPsi_imp X hδ o (r - floydK δ) (.inl _ (.ofVert v)) hz hw
  rw [max_eq_right hrK.le] at habs
  rw [Metric.extGromovProduct_inl_inl] at hgp
  refine ⟨habs, ?_⟩
  have hnonneg : 0 ≤ Metric.gromovProduct (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
      (.ofVert w) (.ofVert v) := Metric.gromovProduct_nonneg _ _ _
  rcases le_or_gt ((X.dist o w : ℝ) - floydM δ) 0 with hle | hgt
  · exact hle.trans hnonneg
  · exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hgp

private lemma dist_le_of_mem_support_floydPhiVert_mixed {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (hd : floydD0 δ ≤ d) {r : ℝ} {u v w₂ : V} (huv : X.dist u v ≤ d)
    (hu : (X.dist o u : ℝ) < r) (hv : r - 1 < (X.dist o v : ℝ))
    (hw₂ : w₂ ∈ (floydPsi X hδ o (r - floydK δ) (.inl _ (.ofVert v))).support) :
    X.dist u w₂ ≤ d := by
  have hd_real : floydK δ + 2 + 2 * floydM δ + 4 * δ + 2 ≤ (d : ℝ) := by
    have h1 : ⌈floydK δ + 2 + 2 * floydM δ + 4 * δ + 2⌉₊ ≤ d := (le_max_right _ _).trans hd
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  by_cases hrK : r - floydK δ ≤ 0
  · rw [floydPsi_of_nonpos X hδ o hrK] at hw₂
    have hw2o : w₂ = o := Finset.mem_singleton.mp (Finsupp.support_single_subset hw₂)
    rw [hw2o]
    have hlt : (X.dist u o : ℝ) < (d : ℝ) := by
      rw [SimpleGraph.dist_comm]
      linarith [floydM_pos hδ.nonneg, hδ.nonneg]
    exact_mod_cast hlt.le
  · push Not at hrK
    obtain ⟨habs, hgp_w2v⟩ := gromovProduct_ge_of_mem_support_psi_inl X hδ o hv hrK hw₂
    let oX : X.WithGraphDist := .ofVert o
    have hhyp := hδ.2 oX (.ofVert u) (.ofVert v) (.ofVert w₂)
    rw [Metric.gromovProduct_comm oX (.ofVert v) (.ofVert w₂)] at hhyp
    have hlt_real : (X.dist u w₂ : ℝ) ≤ (d : ℝ) := by
      rcases le_total (Metric.gromovProduct oX (.ofVert u) (.ofVert v))
          (Metric.gromovProduct oX (.ofVert w₂) (.ofVert v)) with hmin | hmin
      · rw [min_eq_left hmin] at hhyp
        rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq] at hhyp
        simp only [oX, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at hhyp
        have h1 := (abs_lt.mp habs).2
        have huv_r : (X.dist u v : ℝ) ≤ (d : ℝ) := by exact_mod_cast huv
        unfold floydK at h1
        linarith
      · rw [min_eq_right hmin] at hhyp
        have hcomb : (X.dist o w₂ : ℝ) - floydM δ - δ ≤
            Metric.gromovProduct oX (.ofVert u) (.ofVert w₂) := by linarith
        rw [Metric.gromovProduct_eq] at hcomb
        simp only [oX, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at hcomb
        have h1 := (abs_lt.mp habs).1
        unfold floydK at h1 hd_real
        linarith [hδ.nonneg]
    exact_mod_cast hlt_real

/-- Key 4-point diameter preservation: if `X.dist u v ≤ d` with `floydD0 δ ≤ d`, then every pair of
vertices in `supp(Φ_r(u)) ∪ supp(Φ_r(v))` has `X`-distance at most `d`. -/
private lemma dist_le_of_mem_support_floydPhiVert {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (hd : floydD0 δ ≤ d) (r : ℝ) {u v w₁ w₂ : V} (huv : X.dist u v ≤ d)
    (hw₁ : w₁ ∈ (floydPhiVert X hδ o r u).support)
    (hw₂ : w₂ ∈ (floydPhiVert X hδ o r v).support) :
    X.dist w₁ w₂ ≤ d := by
  have hd_real : floydK δ + 2 + 2 * floydM δ + 4 * δ + 2 ≤ (d : ℝ) := by
    have h1 : ⌈floydK δ + 2 + 2 * floydM δ + 4 * δ + 2⌉₊ ≤ d := (le_max_right _ _).trans hd
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  rcases mem_support_floydPhiVert_cases X hδ o r hw₁ with ⟨rfl, hu⟩ | ⟨hu, hpsi₁⟩ <;>
  rcases mem_support_floydPhiVert_cases X hδ o r hw₂ with ⟨rfl, hv⟩ | ⟨hv, hpsi₂⟩
  · exact huv
  · exact dist_le_of_mem_support_floydPhiVert_mixed X hδ o hd huv hu hv hpsi₂
  · rw [SimpleGraph.dist_comm]
    exact dist_le_of_mem_support_floydPhiVert_mixed X hδ o hd
      (by rwa [SimpleGraph.dist_comm]) hv hu hpsi₁
  · by_cases hrK : r - floydK δ ≤ 0
    · rw [floydPsi_of_nonpos X hδ o hrK] at hpsi₁ hpsi₂
      have h1 : w₁ = o := Finset.mem_singleton.mp (Finsupp.support_single_subset hpsi₁)
      have h2 : w₂ = o := Finset.mem_singleton.mp (Finsupp.support_single_subset hpsi₂)
      rw [h1, h2]; simp
    · push Not at hrK
      obtain ⟨habs₁, hgp₁⟩ := gromovProduct_ge_of_mem_support_psi_inl X hδ o hu hrK hpsi₁
      obtain ⟨habs₂, hgp₂⟩ := gromovProduct_ge_of_mem_support_psi_inl X hδ o hv hrK hpsi₂
      let oX : X.WithGraphDist := .ofVert o
      have hhyp1 := hδ.2 oX (.ofVert w₁) (.ofVert u) (.ofVert w₂)
      have hhyp2 := hδ.2 oX (.ofVert u) (.ofVert v) (.ofVert w₂)
      rw [Metric.gromovProduct_comm oX (.ofVert v) (.ofVert w₂)] at hhyp2
      have hlt_real : (X.dist w₁ w₂ : ℝ) ≤ (d : ℝ) := by
        have h1hi := (abs_lt.mp habs₁).2
        have h1lo := (abs_lt.mp habs₁).1
        have h2hi := (abs_lt.mp habs₂).2
        have h2lo := (abs_lt.mp habs₂).1
        have huv_r : (X.dist u v : ℝ) ≤ (d : ℝ) := by exact_mod_cast huv
        rcases le_total (Metric.gromovProduct oX (.ofVert w₁) (.ofVert u))
            (Metric.gromovProduct oX (.ofVert u) (.ofVert w₂)) with hmin1 | hmin1
        · rw [min_eq_left hmin1] at hhyp1
          have hcomb : (X.dist o w₁ : ℝ) - floydM δ - δ ≤
              Metric.gromovProduct oX (.ofVert w₁) (.ofVert w₂) := by linarith
          rw [Metric.gromovProduct_eq] at hcomb
          simp only [oX, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at hcomb
          unfold floydK at hd_real; linarith [hδ.nonneg]
        · rw [min_eq_right hmin1] at hhyp1
          rcases le_total (Metric.gromovProduct oX (.ofVert u) (.ofVert v))
              (Metric.gromovProduct oX (.ofVert w₂) (.ofVert v)) with hmin2 | hmin2
          · rw [min_eq_left hmin2] at hhyp2
            have hcomb : Metric.gromovProduct oX (.ofVert u) (.ofVert v) ≤
                Metric.gromovProduct oX (.ofVert w₁) (.ofVert w₂) + 2 * δ := by linarith
            rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq] at hcomb
            simp only [oX, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at hcomb
            unfold floydK at h1hi h2hi
            linarith
          · rw [min_eq_right hmin2] at hhyp2
            have hcomb : (X.dist o w₂ : ℝ) - floydM δ ≤
                Metric.gromovProduct oX (.ofVert w₁) (.ofVert w₂) + 2 * δ := by linarith
            rw [Metric.gromovProduct_eq] at hcomb
            simp only [oX, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at hcomb
            unfold floydK at hd_real; linarith [hδ.nonneg]
      exact_mod_cast hlt_real

private lemma mem_ripsComplex_of_floydPsi_inr {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (hd : floydD0 δ ≤ d) (t : ℝ)
    (ξ : Metric.GromovBoundary (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)) :
    (floydPsi X hδ o t (.inr _ ξ)).support ∈ X.ripsComplex d := by
  have hd_real : floydK δ + 2 + 2 * floydM δ + 4 * δ + 2 ≤ (d : ℝ) := by
    have h1 : ⌈floydK δ + 2 + 2 * floydM δ + 4 * δ + 2⌉₊ ≤ d := (le_max_right _ _).trans hd
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  rw [SimpleGraph.mem_ripsComplex_iff]
  refine ⟨?_, fun w₁ hw₁ w₂ hw₂ ↦ ⟨hconn.out w₁ w₂, ?_⟩⟩
  · by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := floydPsi_sum_eq_one X hδ o t (.inr _ ξ)
    rw [Finsupp.sum, hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  · have hz : ∀ v : V,
        Metric.GromovCompactification.inr (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) ξ =
          .inl _ (.ofVert v) → max 0 t ≤ (X.dist o v : ℝ) :=
      fun _ h ↦ absurd h (Metric.GromovCompactification.inr_ne_inl _ _)
    obtain ⟨habs₁, hgp₁⟩ := mem_support_floydPsi_imp X hδ o t (.inr _ ξ) hz hw₁
    obtain ⟨habs₂, hgp₂⟩ := mem_support_floydPsi_imp X hδ o t (.inr _ ξ) hz hw₂
    let oX : X.WithGraphDist := .ofVert o
    have hhyp := Metric.min_extGromovProduct_le hδ oX (.inl oX (.ofVert w₁)) (.inr oX ξ)
      (.inl oX (.ofVert w₂))
    rw [Metric.extGromovProduct_comm oX (.inr oX ξ), Metric.extGromovProduct_inl_inl] at hhyp
    have hmin_ge : ENNReal.ofReal (min ((X.dist o w₁ : ℝ) - floydM δ)
        ((X.dist o w₂ : ℝ) - floydM δ)) ≤
        ENNReal.ofReal (Metric.gromovProduct oX (.ofVert w₁) (.ofVert w₂) + 2 * δ) := by
      calc _ = min (ENNReal.ofReal ((X.dist o w₁ : ℝ) - floydM δ))
              (ENNReal.ofReal ((X.dist o w₂ : ℝ) - floydM δ)) := by
            rcases le_total ((X.dist o w₁ : ℝ) - floydM δ) ((X.dist o w₂ : ℝ) - floydM δ) with
              h | h
            · simp [h, ENNReal.ofReal_le_ofReal h]
            · simp [h, ENNReal.ofReal_le_ofReal h]
        _ ≤ min (Metric.extGromovProduct oX (.inl oX (.ofVert w₁)) (.inr oX ξ))
              (Metric.extGromovProduct oX (.inl oX (.ofVert w₂)) (.inr oX ξ)) :=
            min_le_min hgp₁ hgp₂
        _ ≤ ENNReal.ofReal (Metric.gromovProduct oX (.ofVert w₁) (.ofVert w₂)) +
              ENNReal.ofReal (2 * δ) := hhyp
        _ = ENNReal.ofReal (Metric.gromovProduct oX (.ofVert w₁) (.ofVert w₂) + 2 * δ) := by
            rw [← ENNReal.ofReal_add (Metric.gromovProduct_nonneg _ _ _) (by linarith [hδ.nonneg])]
    have hgp_nonneg : 0 ≤ Metric.gromovProduct oX (.ofVert w₁) (.ofVert w₂) + 2 * δ :=
      add_nonneg (Metric.gromovProduct_nonneg _ _ _) (by linarith [hδ.nonneg])
    have hreal : min ((X.dist o w₁ : ℝ) - floydM δ) ((X.dist o w₂ : ℝ) - floydM δ) ≤
        Metric.gromovProduct oX (.ofVert w₁) (.ofVert w₂) + 2 * δ := by
      rcases le_or_gt (min ((X.dist o w₁ : ℝ) - floydM δ) ((X.dist o w₂ : ℝ) - floydM δ)) 0 with
        hle | hgt
      · exact hle.trans hgp_nonneg
      · exact (ENNReal.ofReal_le_ofReal_iff hgp_nonneg).mp hmin_ge
    rw [Metric.gromovProduct_eq] at hreal
    simp only [oX, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at hreal
    have h1hi := (abs_lt.mp habs₁).2; have h1lo := (abs_lt.mp habs₁).1
    have h2hi := (abs_lt.mp habs₂).2; have h2lo := (abs_lt.mp habs₂).1
    have hlt_real : (X.dist w₁ w₂ : ℝ) ≤ (d : ℝ) := by
      rcases le_total ((X.dist o w₁ : ℝ) - floydM δ) ((X.dist o w₂ : ℝ) - floydM δ) with h | h
      · rw [min_eq_left h] at hreal; unfold floydK at hd_real; linarith [hδ.nonneg]
      · rw [min_eq_right h] at hreal; unfold floydK at hd_real; linarith [hδ.nonneg]
    exact_mod_cast hlt_real

/-- Affine extension `Φ_r` on `(X.ripsComplex d).Realization`. -/
noncomputable def floydPhiRealFinsupp {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (r : ℝ) (x : (X.ripsComplex d).Realization) : V →₀ ℝ :=
  ∑ v ∈ x.1.support, x.1 v • floydPhiVert X hδ o r v

/-- Coordinate evaluation formula for `floydPhiRealFinsupp`. -/
theorem floydPhiRealFinsupp_apply {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (r : ℝ) (x : (X.ripsComplex d).Realization) (w : V) :
    floydPhiRealFinsupp X hδ o r x w =
      ∑ v ∈ x.1.support, x.1 v * floydPhiVert X hδ o r v w := by
  unfold floydPhiRealFinsupp
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul]

private lemma floydPhiRealFinsupp_nonneg {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (r : ℝ) (x : (X.ripsComplex d).Realization) (w : V) :
    0 ≤ floydPhiRealFinsupp X hδ o r x w := by
  rw [floydPhiRealFinsupp_apply]
  exact Finset.sum_nonneg fun v _ ↦
    mul_nonneg (AbstractSimplicialComplex.Realization.nonneg _ x v)
      (floydPhiVert_nonneg X hδ o r v w)

private lemma floydPhiRealFinsupp_sum_eq_one {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (r : ℝ) (x : (X.ripsComplex d).Realization) :
    (floydPhiRealFinsupp X hδ o r x).sum (fun _ s ↦ s) = 1 := by
  unfold floydPhiRealFinsupp
  rw [finsupp_sum_finset_sum_linear]
  simp only [finsupp_sum_smul_linear, floydPhiVert_sum_eq_one, mul_one]
  exact AbstractSimplicialComplex.Realization.sum_eq_one _ x

/-- Every vertex in the support of `floydPhiRealFinsupp` belongs to the support of `floydPhiVert`
for some vertex in `supp(x)`. -/
theorem mem_support_floydPhiRealFinsupp {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (r : ℝ) (x : (X.ripsComplex d).Realization) {w : V}
    (hw : w ∈ (floydPhiRealFinsupp X hδ o r x).support) :
    ∃ v ∈ x.1.support, w ∈ (floydPhiVert X hδ o r v).support := by
  have hne : floydPhiRealFinsupp X hδ o r x w ≠ 0 := Finsupp.mem_support_iff.mp hw
  rw [floydPhiRealFinsupp_apply] at hne
  obtain ⟨v, hv, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨v, hv, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hvne)⟩

/-- For `d ≥ floydD0 δ`, `floydPhiRealFinsupp` lands in the realization of `X.ripsComplex d`. -/
theorem floydPhiRealFinsupp_mem_realization {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (hd : floydD0 δ ≤ d) (r : ℝ) (x : (X.ripsComplex d).Realization) :
    floydPhiRealFinsupp X hδ o r x ∈
      (AbstractSimplicialComplex.standardGeometricComplex (X.ripsComplex d)).space := by
  classical
  rw [AbstractSimplicialComplex.mem_realization_iff]
  refine ⟨(floydPhiRealFinsupp X hδ o r x).support, ?_, ?_⟩
  · rw [SimpleGraph.mem_ripsComplex_iff]
    refine ⟨?_, fun w₁ hw₁ w₂ hw₂ ↦ ⟨hconn.out w₁ w₂, ?_⟩⟩
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsum := floydPhiRealFinsupp_sum_eq_one X hδ o r x
      rw [Finsupp.sum, hempty, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    · obtain ⟨u, hu, hwu⟩ := mem_support_floydPhiRealFinsupp X hδ o r x hw₁
      obtain ⟨v, hv, hwv⟩ := mem_support_floydPhiRealFinsupp X hδ o r x hw₂
      have hsupp_mem : x.1.support ∈ X.ripsComplex d :=
        AbstractSimplicialComplex.support_mem (X.ripsComplex d) x
      have huv : X.dist u v ≤ d :=
        ((SimpleGraph.mem_ripsComplex_iff X d x.1.support).mp hsupp_mem).2 u hu v hv |>.2
      exact dist_le_of_mem_support_floydPhiVert X hδ o hd r huv hwu hwv
  · rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
    exact ⟨floydPhiRealFinsupp_nonneg X hδ o r x, floydPhiRealFinsupp_sum_eq_one X hδ o r x,
      Finset.Subset.rfl⟩

/-- For `d ≥ floydD0 δ`, the boundary Floyd barycenter `floydPsi` lands in the realization of
`X.ripsComplex d`. -/
theorem floydPsi_inr_mem_realization {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    (hd : floydD0 δ ≤ d) (t : ℝ)
    (ξ : Metric.GromovBoundary (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)) :
    floydPsi X hδ o t (.inr _ ξ) ∈
      (AbstractSimplicialComplex.standardGeometricComplex (X.ripsComplex d)).space := by
  classical
  rw [AbstractSimplicialComplex.mem_realization_iff]
  refine ⟨(floydPsi X hδ o t (.inr _ ξ)).support,
    mem_ripsComplex_of_floydPsi_inr X hδ o hd t ξ, ?_⟩
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  exact ⟨floydPsi_nonneg X hδ o t (.inr _ ξ), floydPsi_sum_eq_one X hδ o t (.inr _ ξ),
    Finset.Subset.rfl⟩

/-- When every vertex in `supp(x)` lies in `B(o, r - 1)`, `floydPhiRealFinsupp` fixes `x`. -/
theorem floydPhiRealFinsupp_eq_self_of_forall_le {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    {r : ℝ} {x : (X.ripsComplex d).Realization}
    (hx : ∀ v ∈ x.1.support, (X.dist o v : ℝ) ≤ r - 1) :
    floydPhiRealFinsupp X hδ o r x = x.1 := by
  unfold floydPhiRealFinsupp
  have hsum : ∑ v ∈ x.1.support, x.1 v • floydPhiVert X hδ o r v =
      ∑ v ∈ x.1.support, x.1 v • Finsupp.single v (1 : ℝ) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [floydPhiVert_eq_single_of_le X hδ o (hx v hv)]
  rw [hsum]
  simpa [Finsupp.sum] using x.1.sum_single

/-- For `r ≤ 0`, `floydPhiRealFinsupp` collapses every point to the vertex `o`. -/
theorem floydPhiRealFinsupp_eq_single_o_of_nonpos {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) {d : ℕ}
    {r : ℝ} (hr : r ≤ 0) (x : (X.ripsComplex d).Realization) :
    floydPhiRealFinsupp X hδ o r x = Finsupp.single o 1 := by
  unfold floydPhiRealFinsupp
  have hrK : r - floydK δ ≤ 0 := by unfold floydK; linarith [hδ.nonneg]
  have hsum : ∑ v ∈ x.1.support, x.1 v • floydPhiVert X hδ o r v =
      ∑ v ∈ x.1.support, x.1 v • Finsupp.single o (1 : ℝ) :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [floydPhiVert_eq_psi_of_ge X hδ o (hr.trans (Nat.cast_nonneg _)),
        floydPsi_of_nonpos X hδ o hrK]
  rw [hsum, ← Finset.sum_smul]
  have h1 : ∑ v ∈ x.1.support, x.1 v = 1 := AbstractSimplicialComplex.Realization.sum_eq_one _ x
  rw [h1, one_smul]

/-- Coordinatewise convergence on a fixed finite vertex set implies convergence in
`K.SimplicialMetric`. -/
theorem tendsto_simplicialMetric_of_finite_support {V : Type u}
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {α : Type*} {l : Filter α} {f : α → K.SimplicialMetric} {y : K.SimplicialMetric}
    (S : Finset V) (hfS : ∀ᶠ a in l, (f a).toRealization.1.support ⊆ S)
    (hyS : y.toRealization.1.support ⊆ S)
    (hcoord : ∀ w ∈ S, Tendsto (fun a ↦ (f a).toRealization.1 w) l (𝓝 (y.toRealization.1 w))) :
    Tendsto f l (𝓝 y) := by
  classical
  let sub : Set K.Realization := {x : K.Realization | x.1.support ⊆ S}
  have hsub_compact : IsCompact sub := by
    have heq : sub = Set.iUnion (fun (s : {τ : Finset V // τ ∈ S.powerset ∧ τ ∈ K}) ↦
        Set.range (AbstractSimplicialComplex.faceInclusion K ⟨s.1, s.2.2⟩)) := by
      ext x
      simp only [sub, Set.mem_iUnion, Set.mem_range]
      constructor
      · intro hxS
        have hmemK : x.1.support ∈ K := AbstractSimplicialComplex.support_mem K x
        refine ⟨⟨x.1.support, Finset.mem_powerset.mpr hxS, hmemK⟩,
          ⟨x.1, ?_⟩, Subtype.ext (AbstractSimplicialComplex.faceInclusion_val K _ _)⟩
        rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
        exact ⟨AbstractSimplicialComplex.Realization.nonneg K x,
          AbstractSimplicialComplex.Realization.sum_eq_one K x, Finset.Subset.rfl⟩
      · rintro ⟨⟨s, hsS, hsK⟩, z, rfl⟩
        have hval := AbstractSimplicialComplex.faceInclusion_val K ⟨s, hsK⟩ z
        change (AbstractSimplicialComplex.faceInclusion K ⟨s, hsK⟩ z).1.support ⊆ S
        rw [hval]
        exact (AbstractSimplicialComplex.StandardSimplex.support_subset z).trans
          (Finset.mem_powerset.mp hsS)
    rw [heq]
    have _ : Finite {τ : Finset V // τ ∈ S.powerset ∧ τ ∈ K} :=
      Finite.of_injective
        (fun s : {τ : Finset V // τ ∈ S.powerset ∧ τ ∈ K} ↦ (⟨s.1, s.2.1⟩ : S.powerset))
        fun a b h ↦ Subtype.ext (congrArg (fun p : S.powerset ↦ p.1) h)
    refine isCompact_iUnion fun s ↦ ?_
    have hcomp_std : IsCompact (Set.univ : Set (AbstractSimplicialComplex.StandardSimplex s.1)) :=
      isCompact_univ
    simpa [Set.image_univ] using
      hcomp_std.image (AbstractSimplicialComplex.continuous_faceInclusion K ⟨s.1, s.2.2⟩)
  let proj : sub → (S → ℝ) := fun x w ↦ x.1.1 w.1
  have hproj_cont : Continuous proj :=
    continuous_pi fun w ↦
      ((continuous_apply w.1).comp (AbstractSimplicialComplex.continuous_realization_coe K)).comp
        continuous_subtype_val
  have hproj_inj : Function.Injective proj := fun x₁ x₂ h ↦ by
    apply Subtype.ext; apply Subtype.ext; ext w
    by_cases hw : w ∈ S
    · exact congrFun h ⟨w, hw⟩
    · have h1 : x₁.1.1 w = 0 := Finsupp.notMem_support_iff.mp (fun hm ↦ hw (x₁.2 hm))
      have h2 : x₂.1.1 w = 0 := Finsupp.notMem_support_iff.mp (fun hm ↦ hw (x₂.2 hm))
      rw [h1, h2]
  have _ : CompactSpace sub := isCompact_iff_compactSpace.mp hsub_compact
  have hind : Topology.IsInducing proj :=
    (hproj_cont.isClosedEmbedding hproj_inj).isInducing
  have hsub_tendsto : Tendsto (fun a ↦ (f a).toRealization) l (𝓝 y.toRealization) := by
    let ysub : sub := ⟨y.toRealization, hyS⟩
    let g : α → sub := fun a ↦
      if h : (f a).toRealization.1.support ⊆ S then ⟨(f a).toRealization, h⟩ else ysub
    have hg_proj : Tendsto (proj ∘ g) l (𝓝 (proj ysub)) := by
      rw [tendsto_pi_nhds]
      intro w
      have hev : ∀ᶠ a in l, (proj ∘ g) a w = (f a).toRealization.1 w.1 := by
        filter_upwards [hfS] with a ha
        simp [g, proj, ha]
      exact (hcoord w.1 w.2).congr' (hev.mono fun _ h ↦ h.symm)
    have hg_tendsto : Tendsto g l (𝓝 ysub) := hind.tendsto_nhds_iff.mpr hg_proj
    have hval_tendsto : Tendsto (fun a ↦ (g a).1) l (𝓝 y.toRealization) :=
      (continuous_subtype_val.tendsto ysub).comp hg_tendsto
    refine hval_tendsto.congr' ?_
    filter_upwards [hfS] with a ha
    simp [g, ha]
  have hof : Tendsto (fun a ↦ AbstractSimplicialComplex.SimplicialMetric.ofRealization
      (f a).toRealization) l (𝓝 (AbstractSimplicialComplex.SimplicialMetric.ofRealization
        y.toRealization)) :=
    ((AbstractSimplicialComplex.continuous_ofRealization K).tendsto y.toRealization).comp
      hsub_tendsto
  simpa only [AbstractSimplicialComplex.SimplicialMetric.ofRealization_toRealization] using hof

/-- Continuity of the coordinate `floydWeight X hδ o t z w` in `(t, z)`. -/
private lemma continuous_floydWeight {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist)
    (o : V) (w : V) :
    Continuous (fun p : ℝ ×
      Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) ↦
        floydWeight X hδ o p.1 p.2 w) := by
  let _ : Metric.IsUnitGeodesicSpace X.WithGraphDist := instIsUnitGeodesicSpace_withGraphDist X
  let oX : X.WithGraphDist := .ofVert o
  let F := Metric.gromovToFloydCompletion oX (floydA_pos hδ.nonneg)
  have hF : Continuous F := Metric.continuous_gromovToFloydCompletion oX (floydA_pos hδ.nonneg)
  unfold floydWeight
  have h1 : Continuous (fun p : ℝ × Metric.GromovCompactification oX ↦
      max (0 : ℝ) (1 - |(X.dist o w : ℝ) - max 0 p.1|)) :=
    continuous_const.max (continuous_const.sub
      ((continuous_const.sub (continuous_const.max continuous_fst)).abs))
  have h2 : Continuous (fun p : ℝ × Metric.GromovCompactification oX ↦
      max (0 : ℝ) (floydC3 δ * Real.exp (-(floydA δ) * (X.dist o w : ℝ)) -
        dist (F (.inl oX (.ofVert w))) (F p.2))) :=
    continuous_const.max (continuous_const.sub
      (continuous_const.dist (hF.comp continuous_snd)))
  exact h1.mul h2

/-- Continuity of `floydPsi` coordinates at any `(t₀, z₀)` where the total weight is positive. -/
private lemma continuousAt_floydPsi_coord {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (w : V)
    {t₀ : ℝ} {z₀ : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)}
    (htot₀ : 0 < ∑ u ∈ floydBallFinset X o (⌈max 0 t₀⌉₊ + 1), floydWeight X hδ o t₀ z₀ u) :
    ContinuousAt (fun p : ℝ ×
      Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) ↦
        floydPsi X hδ o p.1 p.2 w) (t₀, z₀) := by
  let R : ℕ := ⌈max 0 t₀⌉₊ + 3
  let SR := floydBallFinset X o R
  have hcont_num : Continuous (fun p : ℝ ×
      Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) ↦
        floydWeight X hδ o p.1 p.2 w) := continuous_floydWeight X hδ o w
  have hcont_den : Continuous (fun p : ℝ ×
      Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) ↦
        ∑ u ∈ SR, floydWeight X hδ o p.1 p.2 u) := by
    classical
    refine Finset.induction_on SR (by simpa using continuous_const) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (continuous_floydWeight X hδ o a).add ih
  have hden_pos₀ : 0 < ∑ u ∈ SR, floydWeight X hδ o t₀ z₀ u := by
    have hsub : floydBallFinset X o (⌈max 0 t₀⌉₊ + 1) ⊆ SR := by
      intro u hu; rw [mem_floydBallFinset] at hu ⊢; omega
    exact lt_of_lt_of_le htot₀ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun u _ _ ↦ floydWeight_nonneg X hδ o t₀ z₀ u)
  have hquot_cont : ContinuousAt (fun p : ℝ ×
      Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) ↦
        floydWeight X hδ o p.1 p.2 w / ∑ u ∈ SR, floydWeight X hδ o p.1 p.2 u) (t₀, z₀) :=
    hcont_num.continuousAt.div hcont_den.continuousAt hden_pos₀.ne'
  refine hquot_cont.congr ?_
  have hopen_den : {p : ℝ ×
      Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) |
        0 < ∑ u ∈ SR, floydWeight X hδ o p.1 p.2 u} ∈ 𝓝 (t₀, z₀) :=
    (isOpen_lt continuous_const hcont_den).mem_nhds hden_pos₀
  have hopen_t : {p : ℝ ×
      Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) |
        p.1 < t₀ + 1} ∈ 𝓝 (t₀, z₀) :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds
      (show (t₀, z₀).1 < t₀ + 1 by dsimp; linarith)
  filter_upwards [hopen_den, hopen_t] with p hden hp1
  have hR_p : max 0 p.1 + 1 ≤ (R : ℝ) := by
    have hmax : max 0 p.1 ≤ max 0 t₀ + 1 := max_le (by linarith [le_max_left 0 t₀])
      (by linarith [le_max_right 0 t₀])
    change max 0 p.1 + 1 ≤ ((⌈max 0 t₀⌉₊ + 3 : ℕ) : ℝ)
    push_cast; linarith [Nat.le_ceil (max 0 t₀)]
  have htot_p : 0 < ∑ u ∈ floydBallFinset X o (⌈max 0 p.1⌉₊ + 1),
      floydWeight X hδ o p.1 p.2 u := by
    have heq : ∑ u ∈ floydBallFinset X o (⌈max 0 p.1⌉₊ + 1), floydWeight X hδ o p.1 p.2 u =
        ∑ u ∈ SR, floydWeight X hδ o p.1 p.2 u := by
      refine Finset.sum_bij_ne_zero (fun u _ _ ↦ u) ?_ ?_ ?_ ?_
      · intro u _ hu; exact floydWeight_support_subset_ball X hδ o p.1 p.2 hR_p hu
      · intro _ _ _ _ _ _ h; exact h
      · intro u _ hu
        refine ⟨u, floydWeight_support_subset_ball X hδ o p.1 p.2 ?_ hu, hu, rfl⟩
        push_cast; linarith [Nat.le_ceil (max 0 p.1)]
      · intro _ _ _; rfl
    linarith
  exact (floydPsi_apply_eq_div X hδ o p.1 p.2 hR_p htot_p w).symm

/-- Continuity of `floydPsi` coordinates at `(t₀, z₀)` when `z₀` lies outside `B(o, max 0 t₀)`. -/
theorem continuousAt_floydPsi_coord_of_ge {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (w : V)
    {t₀ : ℝ} {z₀ : Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)}
    (hz : ∀ v : V, z₀ = .inl _ (.ofVert v) → max 0 t₀ ≤ (X.dist o v : ℝ)) :
    ContinuousAt (fun p : ℝ ×
      Metric.GromovCompactification (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) ↦
        floydPsi X hδ o p.1 p.2 w) (t₀, z₀) :=
  continuousAt_floydPsi_coord X hδ o w (floydPsi_sum_pos X hδ o t₀ z₀ hz)

/-- The vertex contraction `r ↦ floydPhiVert X hδ o r v w` is globally continuous in `r`. -/
theorem continuous_floydPhiVert_apply {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V) (v w : V) :
    Continuous (fun r : ℝ ↦ floydPhiVert X hδ o r v w) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  by_cases hlt : (X.dist o v : ℝ) < r₀ - (3 / 2 : ℝ)
  · refine (continuousAt_const (y := Finsupp.single v (1 : ℝ) w)).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds
      (show r₀ - (1 / 2 : ℝ) < r₀ by linarith)] with r hr
    dsimp only [id_eq] at hr
    rw [floydPhiVert_eq_single_of_le X hδ o (by linarith)]
  · push Not at hlt
    have hθ : Continuous (fun r : ℝ ↦ floydTheta X o r v) :=
      continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))
    have hpsi : ContinuousAt (fun r : ℝ ↦
        floydPsi X hδ o (r - floydK δ) (.inl _ (.ofVert v)) w) r₀ := by
      have hz : ∀ u : V, Metric.GromovCompactification.inl
          (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) (.ofVert v) = .inl _ (.ofVert u) →
          max 0 (r₀ - floydK δ) ≤ (X.dist o u : ℝ) := by
        intro u hu
        have hvu : v = u := by
          have := Metric.GromovCompactification.inl_injective _ hu
          exact congrArg SimpleGraph.WithGraphDist.toVert this
        subst hvu
        refine max_le (Nat.cast_nonneg _) ?_
        unfold floydK; linarith [hδ.nonneg]
      have hpair : ContinuousAt (fun r : ℝ ↦ (r - floydK δ,
          Metric.GromovCompactification.inl
            (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) (.ofVert v))) r₀ :=
        ((continuousAt_id.sub continuousAt_const).prodMk continuousAt_const)
      exact ContinuousAt.comp
        (g := fun p : ℝ × Metric.GromovCompactification
          (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) ↦ floydPsi X hδ o p.1 p.2 w)
        (f := fun r : ℝ ↦ (r - floydK δ,
          Metric.GromovCompactification.inl
            (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) (.ofVert v)))
        (continuousAt_floydPsi_coord_of_ge X hδ o w hz) hpair
    have heq : (fun r : ℝ ↦ floydPhiVert X hδ o r v w) = fun r ↦
        floydTheta X o r v * Finsupp.single v (1 : ℝ) w +
          (1 - floydTheta X o r v) * floydPsi X hδ o (r - floydK δ) (.inl _ (.ofVert v)) w := by
      ext r; unfold floydPhiVert
      rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [heq]
    have h1 : ContinuousAt (fun r : ℝ ↦ floydTheta X o r v * Finsupp.single v (1 : ℝ) w) r₀ :=
      hθ.continuousAt.mul continuousAt_const
    have h2 : ContinuousAt (fun r : ℝ ↦ (1 - floydTheta X o r v) *
        floydPsi X hδ o (r - floydK δ) (.inl _ (.ofVert v)) w) r₀ :=
      (continuousAt_const.sub hθ.continuousAt).mul hpsi
    exact h1.add h2


end FloydBarycentricContraction

end PaperLib
