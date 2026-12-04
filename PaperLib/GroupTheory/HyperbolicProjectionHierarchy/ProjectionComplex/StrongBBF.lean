module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBBF.Geodesic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBBF.LowerBound
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceHierarchy.Defs
public import Mathlib.Topology.Connected.PathConnected

/-!
# BBF10 Strong Quasi-Tree Bottleneck and Strong Subsurface Blowups

Building on `ProjectionComplex.StrongBBF.{Defs, Graph, QuasiTree, Geodesic}` (all re-exported via
`public import`), this module proves:

1. **BBF10 Lemma 3.9 in `Metric.StrongQuasiTreeOfSpaces`** (continuous-path bottleneck):
   `Metric.StrongQuasiTreeOfSpaces.exists_path_dist_le_seven_mul_of_gt`:
   for any `Metric.IsBBFProjection θ π`, `D := bbfModDist θ π`, `ξ := 10 * θ`, `5 * ξ ≤ K ≤ L`,
   `y ≠ a` with `ξ < D y a b`, `q ∈ π y a`, and any continuous path
   `γ : Path (pieceIncl D π K L a p_a) (pieceIncl D π K L b p_b)`, there exists `t ∈ [0, 1]`
   with `dist (γ t) (pieceIncl D π K L y q) ≤ 7 * L`.
2. **Strong BBF subsurface blowups** `Group.IsStrongBBFSubsurfaceBlowup` and
   `Group.AdmitsStrongBBFSubsurfaceBlowup`, together with concrete `[Nontrivial]` positive and
   negative witnesses on `Multiplicative ℤ` and `Multiplicative ℚ`.

## Main declarations

- `Metric.StrongQuasiTreeOfSpaces.exists_path_dist_le_seven_mul_of_gt`
- `Group.IsStrongBBFSubsurfaceBlowup`, `Group.AdmitsStrongBBFSubsurfaceBlowup`,
  `Group.admitsStrongBBFSubsurfaceBlowup_multiplicative_int`,
  `Group.not_admitsStrongBBFSubsurfaceBlowup_multiplicative_rat`,
  `Group.not_admitsStrongBBFSubsurfaceBlowup_multiplicative_int_two`
-/

@[expose] public section

open Set

namespace Metric

/-! ### 1. BBF10 Lemma 3.9 in `StrongQuasiTreeOfSpaces` (Continuous-Path Bottleneck) -/

section PathBottleneck

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

private lemma exists_piece_anchor_le_half_L {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    {K L : ℝ} (hL : 0 < L) (z : StrongQuasiTreeOfSpaces D π K L) :
    ∃ (i : ι) (p : X i), dist z (StrongQuasiTreeOfSpaces.pieceIncl D π K L i p) ≤ L / 2 := by
  rcases StrongQuasiTreeOfSpaces.eq_pieceIncl_or_eq_edgeCurve hL.le z with
    ⟨i, p, rfl⟩ | ⟨i, j, hadj, p, hp, q, hq, s, hs, rfl⟩
  · refine ⟨i, p, ?_⟩
    have hle := StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K) hL.le i p p
    rw [dist_self] at hle; linarith
  · by_cases hs' : s ≤ 1 / 2
    · refine ⟨i, p, ?_⟩
      rw [← StrongQuasiTreeOfSpaces.edgeCurve_zero hL.le hadj hp hq,
        StrongQuasiTreeOfSpaces.dist_edgeCurve_eq hL.le hadj hp hq hs
          (left_mem_Icc.mpr zero_le_one), sub_zero, abs_of_nonneg hs.1]
      nlinarith
    · refine ⟨j, q, ?_⟩
      rw [← StrongQuasiTreeOfSpaces.edgeCurve_one hL.le hadj hp hq,
        StrongQuasiTreeOfSpaces.dist_edgeCurve_eq hL.le hadj hp hq hs
          (right_mem_Icc.mpr zero_le_one), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      nlinarith

private lemma dist_lt_L_pieceIncl_eq_or_adj {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K L : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) (hL : 0 < L)
    {z₁ z₂ : StrongQuasiTreeOfSpaces D π K L}
    {i₁ i₂ : ι} {p₁ : X i₁} {p₂ : X i₂}
    (h1 : dist z₁ (StrongQuasiTreeOfSpaces.pieceIncl D π K L i₁ p₁) ≤ L / 2)
    (h2 : dist z₂ (StrongQuasiTreeOfSpaces.pieceIncl D π K L i₂ p₂) ≤ L / 2)
    (h12 : dist z₁ z₂ < L / 2) :
    i₁ = i₂ ∨ (strongProjectionGraph D K).Adj i₁ i₂ := by
  let _ : MetricSpace (StrongQuasiTreeOfSpaces D π K L) :=
    StrongQuasiTreeOfSpaces.metricSpace hπ hconn hL
  have hdist_p : dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L i₁ p₁)
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L i₂ p₂) < 2 * L := by
    have htri := dist_triangle4 (StrongQuasiTreeOfSpaces.pieceIncl D π K L i₁ p₁) z₁ z₂
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L i₂ p₂)
    rw [dist_comm (StrongQuasiTreeOfSpaces.pieceIncl D π K L i₁ p₁) z₁] at htri
    linarith
  obtain ⟨w, hw⟩ := StrongQuasiTreeOfSpaces.exists_walkChain_cost_lt hπ hconn hdist_p
  cases w with
  | single _ _ => exact Or.inl rfl
  | @step _ j _ a ha hadj b hb _ rest =>
    cases rest with
    | single _ _ => exact Or.inr hadj
    | @step _ k _ a' _ _ _ _ _ rest' =>
      simp only [StrongQuasiTreeOfSpaces.WalkChain.cost_step] at hw
      have hnn : 0 ≤ rest'.cost L :=
        le_trans dist_nonneg (StrongQuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost hL.le rest')
      linarith [dist_nonneg (x := p₁) (y := a), dist_nonneg (x := b) (y := a')]

private lemma exists_edge_anchor_of_dist_lt {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K L : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) (hL : 0 < L)
    {i₁ i₂ : ι} {p₁ : X i₁} {p₂ : X i₂} (hne : i₁ ≠ i₂)
    (hdist : dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L i₁ p₁)
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L i₂ p₂) < 2 * L) :
    ∃ (_ : (strongProjectionGraph D K).Adj i₁ i₂) (a : X i₁) (b : X i₂),
      a ∈ π i₁ i₂ ∧ b ∈ π i₂ i₁ ∧ dist p₁ a + L + dist b p₂ < 2 * L := by
  let _ : MetricSpace (StrongQuasiTreeOfSpaces D π K L) :=
    StrongQuasiTreeOfSpaces.metricSpace hπ hconn hL
  obtain ⟨w, hw⟩ := StrongQuasiTreeOfSpaces.exists_walkChain_cost_lt hπ hconn hdist
  cases w with
  | single _ _ => exact (hne rfl).elim
  | @step _ j _ a ha hadj b hb _ rest =>
    cases rest with
    | single _ _ =>
      exact ⟨hadj, a, b, ha, hb, by simpa using hw⟩
    | @step _ k _ a' _ _ _ _ _ rest' =>
      simp only [StrongQuasiTreeOfSpaces.WalkChain.cost_step] at hw
      have hnn : 0 ≤ rest'.cost L :=
        le_trans dist_nonneg (StrongQuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost hL.le rest')
      linarith [dist_nonneg (x := p₁) (y := a), dist_nonneg (x := b) (y := a')]

private lemma exists_walk_of_steps_with_idx {V : Type*} {G : SimpleGraph V} :
    ∀ (N : ℕ) (f : ℕ → V), (∀ k < N, f k = f (k + 1) ∨ G.Adj (f k) (f (k + 1))) →
      ∃ (w : G.Walk (f 0) (f N)) (g : ℕ → ℕ),
        (∀ i ≤ w.length, g i ≤ N ∧ f (g i) = w.getVert i) ∧
        (∀ i < w.length, ∃ k < N, f k = w.getVert i ∧ f (k + 1) = w.getVert (i + 1))
  | 0, f, _ =>
    ⟨.nil, fun _ ↦ 0,
      fun i hi ↦ by
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0; exact ⟨le_rfl, rfl⟩,
      fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | N + 1, f, hstep => by
    obtain ⟨w', g', hg', hedge'⟩ :=
      exists_walk_of_steps_with_idx N f (fun k hk ↦ hstep k (by omega))
    rcases hstep N (Nat.lt_succ_self N) with heq | hadj
    · refine ⟨w'.copy rfl heq, g', fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [SimpleGraph.Walk.length_copy] at hi
        rw [SimpleGraph.Walk.getVert_copy]
        exact ⟨(hg' i hi).1.trans (Nat.le_succ N), (hg' i hi).2⟩
      · rw [SimpleGraph.Walk.length_copy] at hi
        rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_copy]
        obtain ⟨k, hk, h1, h2⟩ := hedge' i hi
        exact ⟨k, by omega, h1, h2⟩
    · refine ⟨w'.append (.cons hadj .nil), fun i ↦ if i ≤ w'.length then g' i else N + 1,
        fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [SimpleGraph.Walk.length_append] at hi
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hi
        by_cases hil : i ≤ w'.length
        · simp only [hil, ↓reduceIte]
          rw [SimpleGraph.Walk.getVert_append]
          rcases lt_or_eq_of_le hil with hlt | rfl
          · simp only [hlt, ↓reduceIte]
            exact ⟨(hg' i hil).1.trans (Nat.le_succ N), (hg' i hil).2⟩
          · simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
            have h := (hg' w'.length le_rfl).2
            rw [SimpleGraph.Walk.getVert_length] at h
            exact ⟨(hg' w'.length le_rfl).1.trans (Nat.le_succ N), h⟩
        · have hieq : i = w'.length + 1 := by omega
          have hlen_app : (w'.append (.cons hadj .nil)).length = w'.length + 1 := by simp
          simp only [hil, ↓reduceIte]
          rw [hieq, ← hlen_app, SimpleGraph.Walk.getVert_length]
          exact ⟨le_rfl, rfl⟩
      · rw [SimpleGraph.Walk.length_append] at hi
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hi
        by_cases hil : i < w'.length
        · obtain ⟨k, hk, h1, h2⟩ := hedge' i hil
          refine ⟨k, by omega, ?_, ?_⟩
          · rw [SimpleGraph.Walk.getVert_append]; simp only [hil, ↓reduceIte]; exact h1
          · rw [SimpleGraph.Walk.getVert_append]
            by_cases h1lt : i + 1 < w'.length
            · simp only [h1lt, ↓reduceIte]; exact h2
            · have heq' : i + 1 = w'.length := by omega
              rw [heq'] at h2 ⊢
              simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
              rwa [SimpleGraph.Walk.getVert_length] at h2
        · have hieq : i = w'.length := by omega
          subst hieq
          refine ⟨N, Nat.lt_succ_self N, ?_, ?_⟩
          · rw [SimpleGraph.Walk.getVert_append]; simp
          · rw [show w'.length + 1 = (w'.append (.cons hadj .nil)).length by simp,
              SimpleGraph.Walk.getVert_length]

private lemma dist_cast_eq {i j : ι} (h : i = j) (p q : X i) :
    dist (h ▸ p) (h ▸ q) = dist p q := by subst h; rfl

omit [∀ i, MetricSpace (X i)] in
private lemma mem_proj_cast {π : ∀ i : ι, ι → Set (X i)} {i j k l : ι} (h1 : i = j) (h2 : k = l)
    {p : X i} (hp : p ∈ π i k) : (h1 ▸ p) ∈ π j l := by subst h1; subst h2; exact hp

omit [∀ i, MetricSpace (X i)] in
private lemma pieceIncl_cast {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    {i j : ι} (h : i = j) (p : X i) :
    StrongQuasiTreeOfSpaces.pieceIncl D π K L i p =
      StrongQuasiTreeOfSpaces.pieceIncl D π K L j (h ▸ p) := by subst h; rfl

private lemma bottleneck_from_avoiding_prefix {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) {K L : ℝ} (hK : 5 * (10 * θ) ≤ K) (hKL : K ≤ L)
    (hconn : (strongProjectionGraph (bbfModDist θ π) K).Connected)
    {a y : ι} (hya : y ≠ a) {q : X y} (hq : q ∈ π y a)
    {M : ℕ} {tPt : ℕ → Icc (0 : ℝ) 1}
    {γ : Icc (0 : ℝ) 1 → StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L}
    {idx : ℕ → ι} {pt : ∀ k, X (idx k)}
    (hidx0 : idx 0 = a) (havoid_idx : ∀ k ≤ M, idx k ≠ y)
    (hgt_end : 10 * θ < bbfModDist θ π y a (idx M))
    (hpt_dist : ∀ k ≤ M,
      @Dist.dist _ (StrongQuasiTreeOfSpaces.metricSpace hBBF.nonempty_proj hconn
        (by linarith [hBBF.theta_pos])).toDist
        (γ (tPt k)) (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L (idx k) (pt k)) ≤
        L / 2)
    (hstep_adj : ∀ k < M, idx k = idx (k + 1) ∨
      (strongProjectionGraph (bbfModDist θ π) K).Adj (idx k) (idx (k + 1)))
    (hdist_pts : ∀ k < M,
      @Dist.dist _ (StrongQuasiTreeOfSpaces.metricSpace hBBF.nonempty_proj hconn
        (by linarith [hBBF.theta_pos])).toDist
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L (idx k) (pt k))
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L (idx (k + 1)) (pt (k + 1))) <
        2 * L) :
    ∃ t : Icc (0 : ℝ) 1,
      @Dist.dist _ (StrongQuasiTreeOfSpaces.metricSpace hBBF.nonempty_proj hconn
        (by linarith [hBBF.theta_pos])).toDist
        (γ t) (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L y q) ≤ 7 * L := by
  have hθ : 0 < θ := hBBF.theta_pos
  have hL : 0 < L := by linarith
  let D := bbfModDist θ π
  have hD : IsStrongBBFDist (10 * θ) D := hBBF.isStrongBBFDist_bbfModDist
  let _ : MetricSpace (StrongQuasiTreeOfSpaces D π K L) :=
    StrongQuasiTreeOfSpaces.metricSpace hBBF.nonempty_proj hconn hL
  obtain ⟨w, g, hg, hedge⟩ := exists_walk_of_steps_with_idx M idx hstep_adj
  let w' := w.copy hidx0 rfl
  have hnot_w' : y ∉ w'.support := by
    intro hy_in
    rw [SimpleGraph.Walk.support_copy] at hy_in
    obtain ⟨i, hi_lt, hgi⟩ := List.mem_iff_getElem.mp hy_in
    have hi_le : i ≤ w.length := by rw [SimpleGraph.Walk.length_support] at hi_lt; omega
    have hgv : w.getVert i = y := by rw [w.getVert_eq_support_getElem hi_le]; exact hgi
    exact havoid_idx (g i) (hg i hi_le).1 ((hg i hi_le).2.trans hgv)
  obtain ⟨r, hr_pos, hr_le, hr_prev, hr_gt, hnear⟩ :=
    hD.exists_step_dist_le_two_of_walk_avoid hK hgt_end w' hnot_w'
  rw [SimpleGraph.Walk.length_copy] at hr_le
  simp only [w', SimpleGraph.Walk.getVert_copy] at hr_prev hr_gt hnear
  obtain ⟨k, hkM, hfk, hfk1⟩ := hedge (r - 1) (by omega)
  rw [Nat.sub_add_cancel hr_pos] at hfk1
  set u := w.getVert (r - 1)
  set v := w.getVert r
  have hu_ne : u ≠ y := fun h ↦ by
    have hmem : y ∈ w.support := h ▸ w.getVert_mem_support (r - 1)
    exact hnot_w' (by simpa [w'] using hmem)
  have hv_ne : v ≠ y := fun h ↦ by
    have hmem : y ∈ w.support := h ▸ w.getVert_mem_support r
    exact hnot_w' (by simpa [w'] using hmem)
  have hadj_uv : (strongProjectionGraph D K).Adj u v := by
    have h := w.adj_getVert_succ (i := r - 1) (by omega)
    rwa [Nat.sub_add_cancel hr_pos] at h
  obtain ⟨_, a_u, b_v, ha_u, hb_v, hchain_uv⟩ :=
    exists_edge_anchor_of_dist_lt hBBF.nonempty_proj hconn hL
      (hfk.symm ▸ hfk1.symm ▸ hadj_uv.1) (hdist_pts k hkM)
  have hDu_raw : bbfDist π y a u ≤ 14 * θ := by
    linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist hya.symm hu_ne]
  rcases hnear with hadj_vy | ⟨h, hadj_uh, hadj_vh, hadj_hy, hD_huy⟩
  · -- Case A: `Adj v y` directly; take `t := tPt (k + 1)` near `pieceIncl v b_v`.
    have hbv_pv : dist (hfk1 ▸ pt (k + 1)) (hfk1 ▸ b_v) < L := by
      rw [dist_cast_eq hfk1, dist_comm]
      linarith [dist_nonneg (x := pt k) (y := a_u)]
    have hbv_mem : (hfk1 ▸ b_v) ∈ π v u := mem_proj_cast hfk1 hfk hb_v
    have hD_vuy : D v u y ≤ 10 * θ := by
      by_contra! hgt_vuy
      have heq := hD.strong_behrstock hv_ne.symm hadj_uv.1.symm hu_ne.symm
        (hD.comm v u y ▸ hgt_vuy) hya.symm
      rw [hD.comm y v a, hD.comm y u a] at heq; linarith
    have hDuv_raw : bbfDist π y u v ≤ K + 4 * θ := by
      have := (hD.strongProjectionGraph_adj_iff.mp hadj_uv).2 y hu_ne.symm hv_ne.symm
      linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist hu_ne hv_ne]
    have hDav_raw : bbfDist π y a v ≤ K + 18 * θ := by
      linarith [hBBF.bbfDist_le_add hya.symm hu_ne hv_ne]
    obtain ⟨qv, hqv⟩ := hBBF.nonempty_proj hv_ne
    obtain ⟨qy, hqy⟩ := hBBF.nonempty_proj hv_ne.symm
    have h1 : dist (hfk1 ▸ b_v) qv ≤ 14 * θ :=
      (hBBF.dist_le_bbfDist hadj_uv.1 hv_ne.symm hbv_mem hqv).trans
        (by linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist hadj_uv.1 hv_ne.symm])
    have h2 : dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L v qv)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y qy) = L :=
      StrongQuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj hL.le hadj_vy hqv hqy
    have h3 : dist qy q ≤ K + 18 * θ := by
      rw [dist_comm]; exact (hBBF.dist_le_bbfDist hya.symm hv_ne hq hqy).trans hDav_raw
    have hbv_q : dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L v (hfk1 ▸ b_v))
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q) ≤ 5 * L := by
      have htri := dist_triangle4 (StrongQuasiTreeOfSpaces.pieceIncl D π K L v (hfk1 ▸ b_v))
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L v qv)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y qy)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q)
      linarith [StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K)
          hL.le v (hfk1 ▸ b_v) qv,
        StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K) hL.le y qy q]
    refine ⟨tPt (k + 1), ?_⟩
    have hpeq := pieceIncl_cast (D := D) (π := π) (K := K) (L := L) hfk1 (pt (k + 1))
    have hpt1 := hpt_dist (k + 1) (by omega)
    rw [hpeq] at hpt1
    have htri := dist_triangle4 (γ (tPt (k + 1)))
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L v (hfk1 ▸ pt (k + 1)))
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L v (hfk1 ▸ b_v))
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q)
    linarith [StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K)
      hL.le v (hfk1 ▸ pt (k + 1)) (hfk1 ▸ b_v)]
  · -- Case B: `Adj u h`, `Adj v h`, `Adj h y`, and `D h u y ≤ 10 * θ`; route `u → h → y`.
    have hau_pu : dist (hfk ▸ pt k) (hfk ▸ a_u) < L := by
      rw [dist_cast_eq hfk]
      linarith [dist_nonneg (x := b_v) (y := pt (k + 1))]
    have hau_mem : (hfk ▸ a_u) ∈ π u v := mem_proj_cast hfk hfk1 ha_u
    obtain ⟨q_uh, hq_uh⟩ := hBBF.nonempty_proj hadj_uh.1
    obtain ⟨q_hu, hq_hu⟩ := hBBF.nonempty_proj hadj_uh.1.symm
    obtain ⟨q_hy, hq_hy⟩ := hBBF.nonempty_proj hadj_hy.1
    obtain ⟨q_yh, hq_yh⟩ := hBBF.nonempty_proj hadj_hy.1.symm
    have hd_u : dist (hfk ▸ a_u) q_uh ≤ K + 4 * θ := by
      have hD_uvh : D u v h ≤ K :=
        (hD.strongProjectionGraph_adj_iff.mp hadj_vh).2 u hadj_uv.1 hadj_uh.1
      have hraw : bbfDist π u v h ≤ K + 4 * θ := by
        linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist hadj_uv.1.symm hadj_uh.1.symm]
      exact (hBBF.dist_le_bbfDist hadj_uv.1.symm hadj_uh.1.symm hau_mem hq_uh).trans hraw
    have hd_uh : dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L u q_uh)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L h q_hu) = L :=
      StrongQuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj hL.le hadj_uh hq_uh hq_hu
    have hd_h : dist q_hu q_hy ≤ 14 * θ := by
      have hraw : bbfDist π h u y ≤ 14 * θ := by
        linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist hadj_uh.1 hadj_hy.1.symm]
      exact (hBBF.dist_le_bbfDist hadj_uh.1 hadj_hy.1.symm hq_hu hq_hy).trans hraw
    have hd_hy : dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L h q_hy)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q_yh) = L :=
      StrongQuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj hL.le hadj_hy hq_hy hq_yh
    have hd_y : dist q_yh q ≤ K + 18 * θ := by
      have hD_yuh : D y u h ≤ K :=
        (hD.strongProjectionGraph_adj_iff.mp hadj_uh).2 y hu_ne.symm hadj_hy.1.symm
      have hraw_uh : bbfDist π y u h ≤ K + 4 * θ := by
        linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist hu_ne hadj_hy.1]
      have hraw_ah : bbfDist π y a h ≤ K + 18 * θ := by
        linarith [hBBF.bbfDist_le_add hya.symm hu_ne hadj_hy.1]
      rw [dist_comm]
      exact (hBBF.dist_le_bbfDist hya.symm hadj_hy.1 hq hq_yh).trans hraw_ah
    have hstep1 : dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L u (hfk ▸ a_u))
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L h q_hu) ≤ K + 4 * θ + L := by
      have htri := dist_triangle (StrongQuasiTreeOfSpaces.pieceIncl D π K L u (hfk ▸ a_u))
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L u q_uh)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L h q_hu)
      linarith [StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K)
        hL.le u (hfk ▸ a_u) q_uh]
    have hstep2 : dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L h q_hu)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q) ≤ 14 * θ + L + (K + 18 * θ) := by
      have htri := dist_triangle4 (StrongQuasiTreeOfSpaces.pieceIncl D π K L h q_hu)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L h q_hy)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q_yh)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q)
      linarith [StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K)
          hL.le h q_hu q_hy,
        StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K) hL.le y q_yh q]
    have hau_q : dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L u (hfk ▸ a_u))
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q) ≤ 2 * K + 2 * L + 36 * θ := by
      have htri := dist_triangle (StrongQuasiTreeOfSpaces.pieceIncl D π K L u (hfk ▸ a_u))
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L h q_hu)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q)
      linarith
    refine ⟨tPt k, ?_⟩
    have hpeq := pieceIncl_cast (D := D) (π := π) (K := K) (L := L) hfk (pt k)
    have hpt0 := hpt_dist k (by omega)
    rw [hpeq] at hpt0
    have htri := dist_triangle4 (γ (tPt k))
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L u (hfk ▸ pt k))
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L u (hfk ▸ a_u))
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L y q)
    linarith [StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K)
      hL.le u (hfk ▸ pt k) (hfk ▸ a_u)]

/-- **BBF10 Lemma 3.9 in `StrongQuasiTreeOfSpaces`** (continuous-path bottleneck):
given `Metric.IsBBFProjection θ π`, `D := bbfModDist θ π`, `ξ := 10 * θ`, `5 * ξ ≤ K ≤ L`,
`y ≠ a` with `ξ < D y a b`, any `p_a : X a`, `p_b : X b`, `q ∈ π y a`, and ANY continuous
path `γ : Path (pieceIncl D π K L a p_a) (pieceIncl D π K L b p_b)` in
`StrongQuasiTreeOfSpaces D π K L`, there exists `t ∈ Set.Icc (0 : ℝ) 1` such that
`dist (γ t) (pieceIncl D π K L y q) ≤ 7 * L`. -/
theorem StrongQuasiTreeOfSpaces.exists_path_dist_le_seven_mul_of_gt {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π) {K L : ℝ}
    (hK : 5 * (10 * θ) ≤ K) (hKL : K ≤ L)
    (hconn : (strongProjectionGraph (bbfModDist θ π) K).Connected)
    {a b y : ι} (hya : y ≠ a) (hgt : 10 * θ < bbfModDist θ π y a b)
    (p_a : X a) (p_b : X b) {q : X y} (hq : q ∈ π y a)
    (γ : @Path (StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L)
      (metricSpace hBBF.nonempty_proj hconn
        (by linarith [hBBF.theta_pos])).toUniformSpace.toTopologicalSpace
      (pieceIncl (bbfModDist θ π) π K L a p_a) (pieceIncl (bbfModDist θ π) π K L b p_b)) :
    ∃ t : Icc (0 : ℝ) 1,
      @Dist.dist _ (metricSpace hBBF.nonempty_proj hconn
        (by linarith [hBBF.theta_pos])).toDist
        (γ t) (pieceIncl (bbfModDist θ π) π K L y q) ≤ 7 * L := by
  classical
  have hθ : 0 < θ := hBBF.theta_pos
  have hL : 0 < L := by linarith
  let D := bbfModDist θ π
  let _ : MetricSpace (StrongQuasiTreeOfSpaces D π K L) :=
    StrongQuasiTreeOfSpaces.metricSpace hBBF.nonempty_proj hconn hL
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (L / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN; linarith [div_pos zero_lt_one hδ_pos]
  let tPt (k : ℕ) : unitInterval :=
    ⟨min 1 ((k : ℝ) / (N : ℝ)),
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), min_le_left _ _⟩
  have ht0 : tPt 0 = 0 := Subtype.ext (by simp [tPt])
  have htN : tPt N = 1 := Subtype.ext (by
    change min 1 ((N : ℝ) / (N : ℝ)) = 1
    rw [div_self (Nat.cast_ne_zero.mpr hN_pos.ne'), min_self])
  have hstep_dist : ∀ k < N, dist (γ (tPt k)) (γ (tPt (k + 1))) < L / 2 := by
    intro k hk
    apply hδ
    have hk_le : (k : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast hk.le)
    have hk1_le : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast (Nat.succ_le_of_lt hk))
    rw [Subtype.dist_eq, Real.dist_eq]
    change |min 1 ((k : ℝ) / (N : ℝ)) - min 1 (((k + 1 : ℕ) : ℝ) / (N : ℝ))| < δ
    rw [min_eq_right hk_le, min_eq_right hk1_le, Nat.cast_add, Nat.cast_one, ← sub_div,
      show (k : ℝ) - ((k : ℝ) + 1) = -1 by ring, neg_div, abs_neg,
      abs_of_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hN_pos))]
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
      (by have := (div_lt_iff₀ hδ_pos).mp hN; linarith)
  have hanchor : ∀ k : ℕ, ∃ (i : ι) (p : X i),
      dist (γ (tPt k)) (pieceIncl D π K L i p) ≤ L / 2 ∧
      (k = 0 → i = a) ∧ (k = N → i = b) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; refine ⟨a, p_a, ?_, fun _ ↦ rfl, fun h ↦ (hN_pos.ne h).elim⟩
      rw [ht0, γ.source, dist_self]; linarith
    · by_cases hkN : k = N
      · subst hkN; refine ⟨b, p_b, ?_, fun h ↦ (hk0 h).elim, fun _ ↦ rfl⟩
        rw [htN, γ.target, dist_self]; linarith
      · obtain ⟨i, p, hp⟩ := exists_piece_anchor_le_half_L hL (γ (tPt k))
        exact ⟨i, p, hp, fun h ↦ (hk0 h).elim, fun h ↦ (hkN h).elim⟩
  choose idx pt hpt_dist hidx0 hidxN using hanchor
  have hstep_adj : ∀ k < N, idx k = idx (k + 1) ∨
      (strongProjectionGraph D K).Adj (idx k) (idx (k + 1)) := fun k hk ↦
    dist_lt_L_pieceIncl_eq_or_adj hBBF.nonempty_proj hconn hL (hpt_dist k) (hpt_dist (k + 1))
      (hstep_dist k hk)
  have hdist_pts : ∀ k < N,
      dist (pieceIncl D π K L (idx k) (pt k)) (pieceIncl D π K L (idx (k + 1)) (pt (k + 1))) <
        2 * L := by
    intro k hk
    have htri := dist_triangle4 (pieceIncl D π K L (idx k) (pt k)) (γ (tPt k))
      (γ (tPt (k + 1))) (pieceIncl D π K L (idx (k + 1)) (pt (k + 1)))
    rw [dist_comm (pieceIncl D π K L (idx k) (pt k)) (γ (tPt k))] at htri
    linarith [hpt_dist k, hpt_dist (k + 1), hstep_dist k hk]
  by_cases hhit : ∃ k ≤ N, idx k = y
  · let H : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ idx k = y
    have hHne : H.Nonempty := by
      obtain ⟨k, hkN, hky⟩ := hhit
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hky⟩⟩
    let k_hit : ℕ := H.min' hHne
    have hk_mem : k_hit ∈ H := Finset.min'_mem H hHne
    have hk_le : k_hit ≤ N :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
    have hk_eq : idx k_hit = y := (Finset.mem_filter.mp hk_mem).2
    have hk_pos : 1 ≤ k_hit := by
      by_contra h0; have hk0 : k_hit = 0 := by omega
      have hya' : y = a := hk_eq.symm.trans ((congrArg idx hk0).trans (hidx0 0 rfl))
      exact hya hya'
    have havoid_pre : ∀ k ≤ k_hit - 1, idx k ≠ y := fun k hk heq ↦ by
      have hmem : k ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      have := Finset.min'_le H k hmem; omega
    by_cases hprev_le : D y a (idx (k_hit - 1)) ≤ 10 * θ
    · let k₀ := k_hit - 1
      have hk0_lt : k₀ < N := by omega
      have hu_ne : idx k₀ ≠ y := havoid_pre k₀ le_rfl
      have hk1_eq : idx (k₀ + 1) = y := by rwa [show k₀ + 1 = k_hit by omega]
      obtain ⟨_, a_u, b_y, _, hb_y, hchain_uy⟩ :=
        exists_edge_anchor_of_dist_lt hBBF.nonempty_proj hconn hL (hk1_eq ▸ hu_ne)
          (hdist_pts k₀ hk0_lt)
      have hb_y' : (hk1_eq ▸ b_y) ∈ π y (idx k₀) := mem_proj_cast hk1_eq rfl hb_y
      have hDu_raw : bbfDist π y a (idx k₀) ≤ 14 * θ := by
        linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist hya.symm hu_ne]
      have hdist_by_q : dist (hk1_eq ▸ b_y) q ≤ 14 * θ := by
        rw [dist_comm]; exact (hBBF.dist_le_bbfDist hya.symm hu_ne hq hb_y').trans hDu_raw
      have hdist_p_by : dist (hk1_eq ▸ pt (k₀ + 1)) (hk1_eq ▸ b_y) < L := by
        rw [dist_cast_eq hk1_eq, dist_comm]
        linarith [dist_nonneg (x := pt k₀) (y := a_u)]
      have hpiece_eq :=
        pieceIncl_cast (D := D) (π := π) (K := K) (L := L) hk1_eq (pt (k₀ + 1))
      refine ⟨tPt (k₀ + 1), ?_⟩
      have h2 : dist (pieceIncl D π K L y (hk1_eq ▸ pt (k₀ + 1))) (pieceIncl D π K L y q) ≤
          dist (hk1_eq ▸ pt (k₀ + 1)) q := StrongQuasiTreeOfSpaces.pieceIncl_dist_le hL.le y _ _
      have htri_y := dist_triangle (hk1_eq ▸ pt (k₀ + 1)) (hk1_eq ▸ b_y) q
      have hpt_k1 := hpt_dist (k₀ + 1)
      rw [hpiece_eq] at hpt_k1
      have htri_tot := dist_triangle (γ (tPt (k₀ + 1)))
        (pieceIncl D π K L y (hk1_eq ▸ pt (k₀ + 1))) (pieceIncl D π K L y q)
      linarith
    · push Not at hprev_le
      exact bottleneck_from_avoiding_prefix hBBF hK hKL hconn hya hq (M := k_hit - 1)
        (hidx0 0 rfl) havoid_pre hprev_le (fun k _ ↦ hpt_dist k)
        (fun k hk ↦ hstep_adj k (by omega)) (fun k hk ↦ hdist_pts k (by omega))
  · push Not at hhit
    exact bottleneck_from_avoiding_prefix hBBF hK hKL hconn hya hq (M := N)
      (hidx0 0 rfl) hhit (by rwa [hidxN N rfl]) (fun k _ ↦ hpt_dist k) hstep_adj hdist_pts

end PathBottleneck

end Metric

/-! ### 2. Strong BBF Subsurface Blowups and `[Nontrivial]` Witnesses -/

namespace Group

section StrongSubsurfaceBlowup

universe u
variable {G : Type u} [Group G] {M : Type u} {V : M → Type u} {A : Type u} [Fintype A]
  {I : A → Type u} {X : ∀ a, I a → Type u} [∀ a i, MetricSpace (X a i)]

/-- A *strong Bestvina–Bromberg–Fujiwara subsurface blowup* for `(G, S)` consists of finiteness
and generation `Subgroup.closure S = ⊤`, `(a)` a finite family `(Γ m)_{m : M}` of subsurface curve
graphs, `(b)` a finite factor type `A`, countable index sets `(I a)_{a : A}`, BBF projection
systems `(π a, θ a)` with `50 * θ a ≤ K a ≤ L a`, connected `strongProjectionGraph` over the
strong modified distance `Metric.bbfModDist (θ a) (π a)`, and geodesic
`Metric.StrongQuasiTreeOfSpaces`, `(c)` uniform `(L₀, C₀)`-quasi-isometric piece embeddings, and
`(d)` a quasi-isometric embedding `Φ` of `(G, d_S)` into the `ℓ^∞` product of strong quasi-trees
of spaces. -/
def IsStrongBBFSubsurfaceBlowup (S : Set G) (Γ : ∀ m : M, SimpleGraph (V m))
    (π : ∀ a (i : I a), I a → Set (X a i)) (θ K L : A → ℝ) (L₀ C₀ : ℝ)
    (μ : ∀ a, I a → M) (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
    (Φ : G → ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
      (π a) (K a) (L a)) : Prop :=
  S.Finite ∧ Finite M ∧ (∀ a : A, Countable (I a)) ∧ ∃ hS : Subgroup.closure S = ⊤,
    ∃ hCurve : ∀ m : M, (Γ m).IsSubsurfaceCurveGraph,
    ∃ hBBF : ∀ a : A, Metric.IsBBFProjection (θ a) (π a),
    (∀ a : A, 50 * θ a ≤ K a) ∧ (∀ a : A, K a ≤ L a) ∧
    ∃ hL : ∀ a : A, 0 < L a,
    ∃ hconn : ∀ a : A, (Metric.strongProjectionGraph (Metric.bbfModDist (θ a) (π a))
      (K a)).Connected,
    (∀ a : A, @TauCeti.IsGeodesicSpace
      (Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a))
      (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBBF a).nonempty_proj (hconn a)
        (hL a)).toPseudoMetricSpace) ∧
    1 ≤ L₀ ∧ 0 ≤ C₀ ∧
    (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (V (μ a i)) inferInstance
      (hCurve (μ a i)).connected.metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb a i)) ∧
    ∃ L_G C_G : ℝ, @Metric.IsQuasiIsometricEmbedding G
      (∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a))
      (wordMetricSpace hS).toPseudoMetricSpace
      (@pseudoMetricSpacePi A (fun a ↦ Metric.StrongQuasiTreeOfSpaces
        (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a)) _
        fun a ↦ (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBBF a).nonempty_proj (hconn a)
          (hL a)).toPseudoMetricSpace)
      L_G C_G Φ

/-- Definitional unfolding of `Group.IsStrongBBFSubsurfaceBlowup`. -/
theorem isStrongBBFSubsurfaceBlowup_def (S : Set G) (Γ : ∀ m : M, SimpleGraph (V m))
    (π : ∀ a (i : I a), I a → Set (X a i)) (θ K L : A → ℝ) (L₀ C₀ : ℝ)
    (μ : ∀ a, I a → M) (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
    (Φ : G → ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
      (π a) (K a) (L a)) :
    IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ =
      (S.Finite ∧ Finite M ∧ (∀ a : A, Countable (I a)) ∧ ∃ hS : Subgroup.closure S = ⊤,
        ∃ hCurve : ∀ m : M, (Γ m).IsSubsurfaceCurveGraph,
        ∃ hBBF : ∀ a : A, Metric.IsBBFProjection (θ a) (π a),
        (∀ a : A, 50 * θ a ≤ K a) ∧ (∀ a : A, K a ≤ L a) ∧
        ∃ hL : ∀ a : A, 0 < L a,
        ∃ hconn : ∀ a : A, (Metric.strongProjectionGraph (Metric.bbfModDist (θ a) (π a))
          (K a)).Connected,
        (∀ a : A, @TauCeti.IsGeodesicSpace
          (Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a))
          (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBBF a).nonempty_proj (hconn a)
            (hL a)).toPseudoMetricSpace) ∧
        1 ≤ L₀ ∧ 0 ≤ C₀ ∧
        (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (V (μ a i)) inferInstance
          (hCurve (μ a i)).connected.metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb a i)) ∧
        ∃ L_G C_G : ℝ, @Metric.IsQuasiIsometricEmbedding G
          (∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
            (π a) (K a) (L a))
          (wordMetricSpace hS).toPseudoMetricSpace
          (@pseudoMetricSpacePi A (fun a ↦ Metric.StrongQuasiTreeOfSpaces
            (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a)) _
            fun a ↦ (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBBF a).nonempty_proj (hconn a)
              (hL a)).toPseudoMetricSpace)
          L_G C_G Φ) := rfl

section Accessors
variable {S : Set G} {Γ : ∀ m : M, SimpleGraph (V m)} {π : ∀ a (i : I a), I a → Set (X a i)}
  {θ K L : A → ℝ} {L₀ C₀ : ℝ} {μ : ∀ a, I a → M}
  {pieceEmb : ∀ a (i : I a), X a i → V (μ a i)}
  {Φ : G → ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
    (π a) (K a) (L a)}

/-- Equivalence characterization of `Group.IsStrongBBFSubsurfaceBlowup`. -/
@[grind =]
theorem isStrongBBFSubsurfaceBlowup_iff :
    IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ ↔
      S.Finite ∧ Finite M ∧ (∀ a : A, Countable (I a)) ∧ ∃ hS : Subgroup.closure S = ⊤,
        ∃ hCurve : ∀ m : M, (Γ m).IsSubsurfaceCurveGraph,
        ∃ hBBF : ∀ a : A, Metric.IsBBFProjection (θ a) (π a),
        (∀ a : A, 50 * θ a ≤ K a) ∧ (∀ a : A, K a ≤ L a) ∧
        ∃ hL : ∀ a : A, 0 < L a,
        ∃ hconn : ∀ a : A, (Metric.strongProjectionGraph (Metric.bbfModDist (θ a) (π a))
          (K a)).Connected,
        (∀ a : A, @TauCeti.IsGeodesicSpace
          (Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a))
          (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBBF a).nonempty_proj (hconn a)
            (hL a)).toPseudoMetricSpace) ∧
        1 ≤ L₀ ∧ 0 ≤ C₀ ∧
        (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (V (μ a i)) inferInstance
          (hCurve (μ a i)).connected.metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb a i)) ∧
        ∃ L_G C_G : ℝ, @Metric.IsQuasiIsometricEmbedding G
          (∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
            (π a) (K a) (L a))
          (wordMetricSpace hS).toPseudoMetricSpace
          (@pseudoMetricSpacePi A (fun a ↦ Metric.StrongQuasiTreeOfSpaces
            (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a)) _
            fun a ↦ (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBBF a).nonempty_proj (hconn a)
              (hL a)).toPseudoMetricSpace)
          L_G C_G Φ := Iff.rfl

/-- Finiteness of `S` in a strong BBF subsurface blowup. -/
theorem IsStrongBBFSubsurfaceBlowup.finite_gen
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : S.Finite := h.1

/-- Finiteness of `M` in a strong BBF subsurface blowup. -/
theorem IsStrongBBFSubsurfaceBlowup.finite_model
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : Finite M := h.2.1

/-- Countability of `I a` in a strong BBF subsurface blowup. -/
theorem IsStrongBBFSubsurfaceBlowup.countable_index
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    Countable (I a) := h.2.2.1 a

/-- Subgroup generation `Subgroup.closure S = ⊤` in a strong BBF subsurface blowup. -/
theorem IsStrongBBFSubsurfaceBlowup.closure_eq_top
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) :
    Subgroup.closure S = ⊤ := h.2.2.2.1

/-- Finite generation `Group.FG G` from a strong BBF subsurface blowup. -/
theorem IsStrongBBFSubsurfaceBlowup.fg
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : Group.FG G :=
  fg_iff.mpr ⟨S, h.closure_eq_top, h.finite_gen⟩

/-- Every model graph `Γ m` in a strong BBF subsurface blowup is a subsurface curve graph. -/
theorem IsStrongBBFSubsurfaceBlowup.isSubsurfaceCurveGraph
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (m : M) :
    (Γ m).IsSubsurfaceCurveGraph := h.2.2.2.2.1 m

/-- Each factor `a : A` carries `Metric.IsBBFProjection (θ a) (π a)`. -/
theorem IsStrongBBFSubsurfaceBlowup.isBBFProjection
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    Metric.IsBBFProjection (θ a) (π a) := h.2.2.2.2.2.1 a

/-- Threshold lower bound `50 * θ a ≤ K a` in each factor. -/
theorem IsStrongBBFSubsurfaceBlowup.fifty_theta_le_K
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    50 * θ a ≤ K a := h.2.2.2.2.2.2.1 a

/-- Edge-length lower bound `K a ≤ L a` in each factor. -/
theorem IsStrongBBFSubsurfaceBlowup.K_le_L
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    K a ≤ L a := h.2.2.2.2.2.2.2.1 a

/-- Positivity `0 < L a` of the attached edge length in each factor. -/
theorem IsStrongBBFSubsurfaceBlowup.L_pos
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    0 < L a := h.2.2.2.2.2.2.2.2.1 a

/-- Connectivity of `Metric.strongProjectionGraph (Metric.bbfModDist (θ a) (π a)) (K a)` in each
factor. -/
theorem IsStrongBBFSubsurfaceBlowup.connected_strongProjectionGraph
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    (Metric.strongProjectionGraph (Metric.bbfModDist (θ a) (π a)) (K a)).Connected :=
  h.2.2.2.2.2.2.2.2.2.1 a

/-- Geodesicity of `Metric.StrongQuasiTreeOfSpaces` in each factor. -/
theorem IsStrongBBFSubsurfaceBlowup.isGeodesicSpace_strongQuasiTree
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    @TauCeti.IsGeodesicSpace
      (Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a))
      (Metric.StrongQuasiTreeOfSpaces.metricSpace (h.isBBFProjection a).nonempty_proj
        (h.connected_strongProjectionGraph a) (h.L_pos a)).toPseudoMetricSpace :=
  h.2.2.2.2.2.2.2.2.2.2.1 a

/-- Uniform piece multiplicative constant lower bound `1 ≤ L₀`. -/
theorem IsStrongBBFSubsurfaceBlowup.one_le_L₀
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : 1 ≤ L₀ :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Uniform piece additive constant nonnegativity `0 ≤ C₀`. -/
theorem IsStrongBBFSubsurfaceBlowup.C₀_nonneg
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : 0 ≤ C₀ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Uniform `(L₀, C₀)`-quasi-isometric embedding of each piece `X a i` into `(V (μ a i), d_Γ)`. -/
theorem IsStrongBBFSubsurfaceBlowup.isQuasiIsometricEmbedding_piece
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) (i : I a) :
    @Metric.IsQuasiIsometricEmbedding (X a i) (V (μ a i)) inferInstance
      (h.isSubsurfaceCurveGraph (μ a i)).connected.metricSpace.toPseudoMetricSpace
      L₀ C₀ (pieceEmb a i) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a i

/-- Quasi-isometric embedding of `(G, d_S)` into the finite `ℓ^∞` product of strong quasi-trees. -/
theorem IsStrongBBFSubsurfaceBlowup.exists_isQuasiIsometricEmbedding_group
    (h : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) :
    ∃ L_G C_G : ℝ, @Metric.IsQuasiIsometricEmbedding G
      (∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a))
      (wordMetricSpace h.closure_eq_top).toPseudoMetricSpace
      (@pseudoMetricSpacePi A (fun a ↦ Metric.StrongQuasiTreeOfSpaces
        (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a)) _
        fun a ↦ (Metric.StrongQuasiTreeOfSpaces.metricSpace (h.isBBFProjection a).nonempty_proj
          (h.connected_strongProjectionGraph a) (h.L_pos a)).toPseudoMetricSpace)
      L_G C_G Φ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end Accessors
end StrongSubsurfaceBlowup

/-- A group `G : Type u` with `S : Set G` *admits a strong Bestvina–Bromberg–Fujiwara subsurface
blowup* if there exist a finite curve-graph model family, geodesic strong BBF quasi-trees of spaces
over `Metric.bbfModDist`, uniform piece embeddings, and a quasi-isometric embedding of `(G, d_S)`
into their `ℓ^∞` product. -/
def AdmitsStrongBBFSubsurfaceBlowup.{u} {G : Type u} [Group G] (S : Set G) : Prop :=
  ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
    (instFinA : Fintype A) (I : A → Type u) (X : ∀ a, I a → Type u)
    (instX : ∀ a i, MetricSpace (X a i)) (π : ∀ a (i : I a), I a → Set (X a i))
    (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
    (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
    (Φ : G → ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
      (π a) (K a) (L a)),
    @IsStrongBBFSubsurfaceBlowup.{u} G _ M V A instFinA I X instX S Γ π θ K L L₀ C₀ μ
      pieceEmb Φ

/-- Definitional unfolding of `Group.AdmitsStrongBBFSubsurfaceBlowup`. -/
theorem admitsStrongBBFSubsurfaceBlowup_def.{u} {G : Type u} [Group G] (S : Set G) :
    AdmitsStrongBBFSubsurfaceBlowup.{u} S =
      ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
        (instFinA : Fintype A) (I : A → Type u) (X : ∀ a, I a → Type u)
        (instX : ∀ a i, MetricSpace (X a i)) (π : ∀ a (i : I a), I a → Set (X a i))
        (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
        (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
        (Φ : G → ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
          (π a) (K a) (L a)),
        @IsStrongBBFSubsurfaceBlowup.{u} G _ M V A instFinA I X instX S Γ π θ K L L₀ C₀ μ
          pieceEmb Φ := rfl

/-- Equivalence characterization of `Group.AdmitsStrongBBFSubsurfaceBlowup`. -/
@[grind =]
theorem admitsStrongBBFSubsurfaceBlowup_iff.{u} {G : Type u} [Group G] {S : Set G} :
    AdmitsStrongBBFSubsurfaceBlowup.{u} S ↔
      ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
        (instFinA : Fintype A) (I : A → Type u) (X : ∀ a, I a → Type u)
        (instX : ∀ a i, MetricSpace (X a i)) (π : ∀ a (i : I a), I a → Set (X a i))
        (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
        (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
        (Φ : G → ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
          (π a) (K a) (L a)),
        @IsStrongBBFSubsurfaceBlowup.{u} G _ M V A instFinA I X instX S Γ π θ K L L₀ C₀ μ
          pieceEmb Φ := Iff.rfl

/-- `AdmitsStrongBBFSubsurfaceBlowup S` entails finiteness of `S`. -/
theorem AdmitsStrongBBFSubsurfaceBlowup.finite_gen.{u} {G : Type u} [Group G] {S : Set G}
    (h : AdmitsStrongBBFSubsurfaceBlowup.{u} S) : S.Finite :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB⟩ := h; hB.finite_gen

/-- `AdmitsStrongBBFSubsurfaceBlowup S` entails `Subgroup.closure S = ⊤`. -/
theorem AdmitsStrongBBFSubsurfaceBlowup.closure_eq_top.{u} {G : Type u} [Group G] {S : Set G}
    (h : AdmitsStrongBBFSubsurfaceBlowup.{u} S) : Subgroup.closure S = ⊤ :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB⟩ := h; hB.closure_eq_top

/-- Every group admitting a strong BBF subsurface blowup is finitely generated (`Group.FG`). -/
theorem AdmitsStrongBBFSubsurfaceBlowup.fg.{u} {G : Type u} [Group G] {S : Set G}
    (h : AdmitsStrongBBFSubsurfaceBlowup.{u} S) : Group.FG G :=
  fg_iff.mpr ⟨S, h.closure_eq_top, h.finite_gen⟩

/-- Unconditional positive `[Nontrivial]` witness: `(Multiplicative ℤ, {Multiplicative.ofAdd 1})`
admits a strong BBF subsurface blowup over a nonempty factor set (`PUnit`), with two metric-graph
pieces `SimpleGraph.MetricGraph (SimpleGraph.addCayley {(1 : ℤ)})`, `θ = 1`, `K = L = 50`. -/
theorem admitsStrongBBFSubsurfaceBlowup_multiplicative_int :
    AdmitsStrongBBFSubsurfaceBlowup.{0}
      ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) := by
  let ΓZ : SimpleGraph ℤ := SimpleGraph.addCayley {(1 : ℤ)}
  have hconnZ : ΓZ.Connected := SimpleGraph.isTree_addCayley_int_singleton_one.connected
  let Xmg := SimpleGraph.MetricGraph ΓZ
  let instXmg : MetricSpace Xmg := SimpleGraph.MetricGraph.metricSpace hconnZ
  let p₀ : Xmg := SimpleGraph.MetricGraph.vertIncl (0 : ℤ)
  let o : Fin 2 → Xmg := fun _ ↦ p₀
  let π : ∀ _ : Fin 2, Fin 2 → Set Xmg := Metric.singletonBBFProj o
  have hBBF : @Metric.IsBBFProjection (Fin 2) (fun _ ↦ Xmg)
      (fun _ ↦ instXmg.toPseudoMetricSpace) 1 π :=
    @Metric.isBBFProjection_singletonBBFProj (Fin 2) (fun _ ↦ Xmg)
      (fun _ ↦ instXmg.toPseudoMetricSpace) o 1 zero_lt_one
  let D := @Metric.bbfModDist (Fin 2) (fun _ ↦ Xmg) (fun _ ↦ instXmg.toPseudoMetricSpace) 1 π
  have hD : Metric.IsStrongBBFDist (10 * 1) D := hBBF.isStrongBBFDist_bbfModDist
  have hconnG : (Metric.strongProjectionGraph D 50).Connected :=
    hD.connected_strongProjectionGraph (by norm_num)
  have hgeod : @TauCeti.IsGeodesicSpace (Metric.StrongQuasiTreeOfSpaces D π 50 50)
      (@Metric.StrongQuasiTreeOfSpaces.metricSpace (Fin 2) (fun _ ↦ Xmg) (fun _ ↦ instXmg) D π
        hBBF.nonempty_proj 50 hconnG 50 (by norm_num)).toPseudoMetricSpace :=
    Metric.StrongQuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph (fun _ ↦ hconnZ)
      hBBF.nonempty_proj (fun _ _ _ hp ↦ ⟨0, Set.mem_singleton_iff.mp hp⟩) hconnG
      (L_nat := 50) (by norm_num)
  let instQT : MetricSpace (Metric.StrongQuasiTreeOfSpaces D π 50 50) :=
    @Metric.StrongQuasiTreeOfSpaces.metricSpace (Fin 2) (fun _ ↦ Xmg) (fun _ ↦ instXmg) D π
      hBBF.nonempty_proj 50 hconnG 50 (by norm_num)
  let Φ : Multiplicative ℤ → ∀ _ : PUnit, Metric.StrongQuasiTreeOfSpaces D π 50 50 :=
    fun g _ ↦ Metric.StrongQuasiTreeOfSpaces.pieceIncl D π 50 50 (0 : Fin 2)
      (SimpleGraph.MetricGraph.vertIncl (Multiplicative.toAdd g))
  have hpiece_iso : ∀ p q : Xmg,
      @Dist.dist _ instQT.toDist (Metric.StrongQuasiTreeOfSpaces.pieceIncl D π 50 50 (0 : Fin 2) p)
        (Metric.StrongQuasiTreeOfSpaces.pieceIncl D π 50 50 (0 : Fin 2) q) =
      @Dist.dist _ instXmg.toDist p q := by
    let _ : ∀ _ : Fin 2, MetricSpace Xmg := fun _ ↦ instXmg
    let _ : MetricSpace Xmg := instXmg
    let _ : MetricSpace (Metric.StrongQuasiTreeOfSpaces D π 50 50) := instQT
    intro p q
    refine le_antisymm
      (Metric.StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := 50)
        (by norm_num : (0 : ℝ) ≤ 50) 0 p q) ?_
    let f : (Σ _ : Fin 2, Xmg) → (Σ _ : Fin 2, Xmg) → ℝ := fun u v ↦
      if u.1 = v.1 then dist u.2 v.2 else dist u.2 p₀ + 50 + dist p₀ v.2
    have hle := Metric.StrongQuasiTreeOfSpaces.le_dist_pieceIncl_of_triangle
      (D := D) (π := π) (K := 50) (L := 50) hBBF.nonempty_proj hconnG (f := f)
      (fun u ↦ by change (if u.1 = u.1 then dist u.2 u.2 else _) ≤ 0; simp)
      (fun u v w ↦ by
        rcases u with ⟨iu, pu⟩; rcases v with ⟨iv, pv⟩; rcases w with ⟨iw, pw⟩
        change (if iu = iw then dist pu pw else dist pu p₀ + 50 + dist p₀ pw) ≤
          (if iu = iv then dist pu pv else dist pu p₀ + 50 + dist p₀ pv) +
          (if iv = iw then dist pv pw else dist pv p₀ + 50 + dist p₀ pw)
        by_cases h1 : iu = iw <;> by_cases h2 : iu = iv <;> by_cases h3 : iv = iw <;>
          simp only [h1, h2, h3, ↓reduceIte]
        · exact dist_triangle pu pv pw
        · exact (h3 (h2.symm.trans h1)).elim
        · exact (h2 (h1.trans h3.symm)).elim
        · have h2' : iw ≠ iv := h1 ▸ h2
          simp only [h2', ↓reduceIte]
          linarith [dist_triangle pu p₀ pw, dist_nonneg (x := p₀) (y := pv),
            dist_nonneg (x := pv) (y := p₀)]
        · exact (h1 (h2.trans h3)).elim
        · linarith [dist_triangle pu pv p₀]
        · linarith [dist_triangle p₀ pv pw]
        · linarith [dist_nonneg (x := p₀) (y := pv), dist_nonneg (x := pv) (y := p₀)])
      (fun i a b ↦ by change (if i = i then dist a b else _) ≤ dist a b; simp)
      (fun i j hadj a ha b hb ↦ by
        change (if i = j then dist a b else dist a p₀ + 50 + dist p₀ b) ≤ 50
        simp only [hadj.1, ↓reduceIte, Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
        change dist p₀ p₀ + 50 + dist p₀ p₀ ≤ 50
        simp)
      0 0 p q
    change (if (0 : Fin 2) = 0 then dist p q else _) ≤ _ at hle
    simpa using hle
  let mZ := wordMetricSpace closure_multiplicative_int_singleton_one
  refine ⟨PUnit, fun _ ↦ ℤ, fun _ ↦ ΓZ, PUnit, inferInstance, fun _ ↦ Fin 2, fun _ _ ↦ Xmg,
    fun _ _ ↦ instXmg, fun _ ↦ π, fun _ ↦ 1, fun _ ↦ 50, fun _ ↦ 50, 1, 1,
    fun _ _ ↦ PUnit.unit, fun _ _ ↦ SimpleGraph.MetricGraph.toVert hconnZ, Φ,
    Set.finite_singleton _, inferInstance, fun _ ↦ inferInstance,
    closure_multiplicative_int_singleton_one,
    fun _ ↦ SimpleGraph.isSubsurfaceCurveGraph_addCayley_int_singleton_one,
    fun _ ↦ hBBF, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ hconnG, fun _ ↦ hgeod, le_rfl, zero_le_one,
    fun _ _ ↦ SimpleGraph.MetricGraph.isQuasiIsometricEmbedding_toVert hconnZ, 1, 0, ?_⟩
  let instPi := @pseudoMetricSpacePi PUnit (fun _ ↦ Metric.StrongQuasiTreeOfSpaces D π 50 50) _
    fun _ ↦ instQT.toPseudoMetricSpace
  refine @Isometry.isQuasiIsometricEmbedding (Multiplicative ℤ)
    (∀ _ : PUnit, Metric.StrongQuasiTreeOfSpaces D π 50 50) mZ.toPseudoMetricSpace instPi Φ
    (@Isometry.of_dist_eq _ _ mZ.toPseudoMetricSpace instPi Φ fun g h ↦ ?_)
  have hpi_eq : @Dist.dist _ instPi.toDist (Φ g) (Φ h) =
      @Dist.dist _ instQT.toDist (Φ g PUnit.unit) (Φ h PUnit.unit) :=
    le_antisymm
      ((@dist_pi_le_iff PUnit _ _ (fun _ ↦ instQT.toPseudoMetricSpace) _ _ _
        (@dist_nonneg _ instQT.toPseudoMetricSpace _ _)).mpr fun _ ↦ le_rfl)
      (@dist_le_pi_dist PUnit _ _ (fun _ ↦ instQT.toPseudoMetricSpace) (Φ g) (Φ h) PUnit.unit)
  rw [hpi_eq]
  dsimp only [Φ]
  rw [hpiece_iso, SimpleGraph.MetricGraph.dist_vertIncl hconnZ,
    SimpleGraph.addCayley_int_singleton_one_dist, wordMetricSpace_dist_eq,
    ← ofAdd_toAdd g, ← ofAdd_toAdd h, signedWordDist_multiplicative_int_singleton_one,
    toAdd_ofAdd, toAdd_ofAdd]

/-- Universal negative `[Nontrivial]` witness: `(Multiplicative ℚ, S)` admits no strong BBF
subsurface blowup for any subset `S : Set (Multiplicative ℚ)`. -/
theorem not_admitsStrongBBFSubsurfaceBlowup_multiplicative_rat (S : Set (Multiplicative ℚ)) :
    ¬ AdmitsStrongBBFSubsurfaceBlowup.{0} S := by
  intro h; have hfg := h.fg
  rw [Group.fg_iff] at hfg; rcases hfg with ⟨T, hT_top, hT_fin⟩; classical
  let s : Finset ℚ := hT_fin.toFinset.image Multiplicative.toAdd
  let d : ℕ := ∏ q ∈ s, q.den
  have hd_pos : 0 < d := Finset.prod_pos fun q _ ↦ q.pos
  let H : Subgroup (Multiplicative ℚ) :=
    { carrier := {g | ∃ z : ℤ, Multiplicative.toAdd g = (z : ℚ) / (d : ℚ)}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨za, hza⟩ ⟨zb, hzb⟩ ↦
        ⟨za + zb, by rw [toAdd_mul, hza, hzb, Int.cast_add, add_div]⟩
      inv_mem' := fun ⟨za, hza⟩ ↦ ⟨-za, by rw [toAdd_inv, hza, Int.cast_neg, neg_div]⟩ }
  have hsub : T ⊆ (H : Set (Multiplicative ℚ)) := fun g hg ↦ by
    let q : ℚ := Multiplicative.toAdd g
    have hq_mem : q ∈ s := Finset.mem_image.mpr ⟨g, hT_fin.mem_toFinset.mpr hg, rfl⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) hq_mem
    have hk_ne : (k : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr fun hk0 ↦ hd_pos.ne' (by simp [d, hk, hk0])
    have hd_eq : (d : ℚ) = (q.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    refine ⟨q.num * (k : ℤ), ?_⟩
    change q = ((q.num * (k : ℤ) : ℤ) : ℚ) / (d : ℚ)
    rw [hd_eq, Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ hk_ne, Rat.num_div_den]
  have htop : H = ⊤ := top_unique (hT_top ▸ (Subgroup.closure_le H).mpr hsub)
  obtain ⟨z, hz⟩ := htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 / ((d : ℚ) + 1)))
  change (1 : ℚ) / ((d : ℚ) + 1) = (z : ℚ) / (d : ℚ) at hz
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd1_pos : (0 : ℚ) < (d : ℚ) + 1 := by positivity
  have hcross : (d : ℚ) = (z : ℚ) * ((d : ℚ) + 1) := by
    have := (div_eq_div_iff hd1_pos.ne' hd_ne).mp hz; linarith
  have heq_int : (d : ℤ) = z * ((d : ℤ) + 1) := by exact_mod_cast hcross
  have hd_int_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  rcases le_or_gt z 0 with hz0 | hz1
  · nlinarith
  · have : 1 ≤ z := hz1; nlinarith

/-- Negative `[Nontrivial]` witness on `Multiplicative ℤ`: `{Multiplicative.ofAdd 2}` admits no
strong BBF subsurface blowup. -/
theorem not_admitsStrongBBFSubsurfaceBlowup_multiplicative_int_two :
    ¬ AdmitsStrongBBFSubsurfaceBlowup.{0}
        ({Multiplicative.ofAdd (2 : ℤ)} : Set (Multiplicative ℤ)) := by
  intro h
  let E : Subgroup (Multiplicative ℤ) :=
    { carrier := {g | Even (Multiplicative.toAdd g)}, one_mem' := by simp
      mul_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, toAdd_mul]; exact ha.add hb
      inv_mem' := fun ha ↦ by rw [Set.mem_ofPred_eq, toAdd_inv]; exact ha.neg }
  have hle : Subgroup.closure ({Multiplicative.ofAdd (2 : ℤ)} : Set (Multiplicative ℤ)) ≤ E :=
    (Subgroup.closure_le E).mpr fun g hg ↦ by rw [Set.mem_singleton_iff.mp hg]; exact ⟨1, rfl⟩
  obtain ⟨k, hk⟩ := hle (h.closure_eq_top ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ℤ)))
  change (1 : ℤ) = k + k at hk; omega

end Group
