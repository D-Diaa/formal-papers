module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBBF.Graph
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricGraph
public import TauCeti.Topology.MetricSpace.Length

/-!
# Strong Quasi-Tree of Spaces

Given metric spaces `(X i)_{i : ι}`, a triple distance function `D : ι → ι → ι → ℝ`, coarse
projections `π i j ⊆ X i`, threshold `K`, and edge length `L`, this module constructs the strong
Bestvina–Bromberg–Fujiwara blowup `Metric.StrongQuasiTreeOfSpaces D π K L` by attaching intervals
`[0, L]` along edges of `Metric.strongProjectionGraph D K`.

## Main declarations

- `Metric.StrongQuasiTreeOfSpaces`, `Metric.StrongQuasiTreeOfSpaces.distFun`,
  `Metric.instDistStrongQuasiTreeOfSpaces`, `Metric.StrongQuasiTreeOfSpaces.metricSpace`.
- `Metric.StrongQuasiTreeOfSpaces.pieceIncl`, `Metric.StrongQuasiTreeOfSpaces.pieceIncl_dist_le`,
  `Metric.StrongQuasiTreeOfSpaces.min_le_dist_pieceIncl`,
  `Metric.StrongQuasiTreeOfSpaces.pieceIncl_dist_eq_of_le`,
  `Metric.StrongQuasiTreeOfSpaces.le_dist_pieceIncl_of_ne`,
  `Metric.StrongQuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj`,
  `Metric.StrongQuasiTreeOfSpaces.le_dist_pieceIncl_of_triangle`.
- `Metric.StrongQuasiTreeOfSpaces.edgeCurve`, `Metric.StrongQuasiTreeOfSpaces.edgeCurve_zero`,
  `Metric.StrongQuasiTreeOfSpaces.edgeCurve_one`, `Metric.StrongQuasiTreeOfSpaces.edgeCurve_symm`,
  `Metric.StrongQuasiTreeOfSpaces.dist_edgeCurve_eq`,
  `Metric.StrongQuasiTreeOfSpaces.dist_pieceIncl_edgeCurve_eq`,
  `Metric.StrongQuasiTreeOfSpaces.eq_pieceIncl_or_eq_edgeCurve`,
  `Metric.StrongQuasiTreeOfSpaces.isGeodesicSegment_edgeCurve`.
- `Metric.StrongQuasiTreeOfSpaces.WalkChain`,
  `Metric.StrongQuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost`,
  `Metric.StrongQuasiTreeOfSpaces.le_dist_pieceIncl_of_walkChain`,
  `Metric.StrongQuasiTreeOfSpaces.exists_walkChain_cost_lt`,
  `Metric.StrongQuasiTreeOfSpaces.exists_sameEdge_or_anchor_dist_eq`.
-/

public section

open Set

namespace Metric

section StrongQuasiTreeOfSpaces

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

private inductive SPieceChain (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) :
    (Σ i, X i) → (Σ i, X i) → Type _
  | refl (u : Σ i, X i) : SPieceChain D π K u u
  | intra {i : ι} (p p' : X i) {v : Σ j, X j} (rest : SPieceChain D π K ⟨i, p'⟩ v) :
      SPieceChain D π K ⟨i, p⟩ v
  | jump {i j : ι} (hadj : (strongProjectionGraph D K).Adj i j) {p : X i} (hp : p ∈ π i j)
      {q : X j} (hq : q ∈ π j i) {v : Σ k, X k} (rest : SPieceChain D π K ⟨j, q⟩ v) :
      SPieceChain D π K ⟨i, p⟩ v

private def SPieceChain.cost {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ)
    {u v : Σ i, X i} : SPieceChain D π K u v → ℝ
  | .refl _ => 0
  | .intra p p' rest => dist p p' + rest.cost L
  | .jump _ _ _ rest => L + rest.cost L

private lemma SPieceChain.cost_nonneg {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 ≤ L) {u v : Σ i, X i} (c : SPieceChain D π K u v) : 0 ≤ c.cost L := by
  induction c with
  | refl _ => exact le_rfl
  | intra p p' _ ih => simp only [SPieceChain.cost]; linarith [dist_nonneg (x := p) (y := p')]
  | jump _ _ _ _ ih => simp only [SPieceChain.cost]; linarith

private def SPieceChain.append {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {u v w : Σ i, X i} : SPieceChain D π K u v → SPieceChain D π K v w → SPieceChain D π K u w
  | .refl _, c₂ => c₂
  | .intra p p' rest, c₂ => .intra p p' (rest.append c₂)
  | .jump hadj hp hq rest, c₂ => .jump hadj hp hq (rest.append c₂)

private lemma SPieceChain.cost_append {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    (L : ℝ) {u v w : Σ i, X i} (c₁ : SPieceChain D π K u v) (c₂ : SPieceChain D π K v w) :
    (c₁.append c₂).cost L = c₁.cost L + c₂.cost L := by
  induction c₁ with
  | refl _ => simp [SPieceChain.append, SPieceChain.cost]
  | intra _ _ _ ih => simp only [SPieceChain.append, SPieceChain.cost, ih]; ring
  | jump _ _ _ _ ih => simp only [SPieceChain.append, SPieceChain.cost, ih]; ring

private def SPieceChain.symm {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {u v : Σ i, X i} : SPieceChain D π K u v → SPieceChain D π K v u
  | .refl u => .refl u
  | .intra p p' rest => rest.symm.append (.intra p' p (.refl _))
  | .jump hadj hp hq rest => rest.symm.append (.jump hadj.symm hq hp (.refl _))

private lemma SPieceChain.cost_symm {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    (L : ℝ) {u v : Σ i, X i} (c : SPieceChain D π K u v) : c.symm.cost L = c.cost L := by
  induction c with
  | refl _ => rfl
  | intra p p' _ ih =>
    simp only [SPieceChain.symm, SPieceChain.cost_append, SPieceChain.cost, ih, dist_comm p' p]
    ring
  | jump _ _ _ _ ih =>
    simp only [SPieceChain.symm, SPieceChain.cost_append, SPieceChain.cost, ih]; ring

private noncomputable def sClampDist (L : ℝ) (i₀ : ι) (p₀ : X i₀) (u : Σ i, X i) : ℝ :=
  by classical exact if h : u.1 = i₀ then min (dist p₀ (h ▸ u.2)) (2 * L) else L

private lemma sClampDist_same (L : ℝ) (i₀ : ι) (p₀ p : X i₀) :
    sClampDist L i₀ p₀ ⟨i₀, p⟩ = min (dist p₀ p) (2 * L) := by simp [sClampDist]

private lemma sClampDist_ne (L : ℝ) (i₀ : ι) (p₀ : X i₀) {j : ι} (hj : j ≠ i₀) (q : X j) :
    sClampDist L i₀ p₀ ⟨j, q⟩ = L := by simp [sClampDist, hj]

private lemma sClampDist_le_cost {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 ≤ L) (i₀ : ι) (p₀ : X i₀) {v : Σ i, X i} (c : SPieceChain D π K ⟨i₀, p₀⟩ v) :
    sClampDist L i₀ p₀ v ≤ c.cost L := by
  suffices ∀ {u w : Σ i, X i} (d : SPieceChain D π K u w),
      sClampDist L i₀ p₀ w ≤ sClampDist L i₀ p₀ u + d.cost L by
    have h := this c; rw [sClampDist_same, dist_self, min_eq_left (by linarith)] at h; linarith
  intro u w d; induction d with
  | refl _ => simp [SPieceChain.cost]
  | @intra i p p' _ _ ih =>
    by_cases hi : i = i₀
    · subst hi; simp only [sClampDist_same, SPieceChain.cost] at ih ⊢
      rcases le_total (dist p₀ p) (2 * L) with hle | hge
      · rw [min_eq_left hle]; linarith [min_le_left (dist p₀ p') (2 * L), dist_triangle p₀ p p']
      · rw [min_eq_right hge]
        linarith [min_le_right (dist p₀ p') (2 * L), dist_nonneg (x := p) (y := p')]
    · simp only [sClampDist_ne L i₀ p₀ hi, SPieceChain.cost] at ih ⊢
      linarith [dist_nonneg (x := p) (y := p')]
  | @jump i j hadj p _ q _ _ _ ih =>
    by_cases hi : i = i₀
    · subst hi; simp only [sClampDist_same, sClampDist_ne L i p₀ hadj.1.symm,
        SPieceChain.cost] at ih ⊢
      linarith [le_min (dist_nonneg (x := p₀) (y := p)) (by linarith : (0 : ℝ) ≤ 2 * L)]
    · by_cases hj : j = i₀
      · subst hj; simp only [sClampDist_ne L j p₀ hi, sClampDist_same, SPieceChain.cost] at ih ⊢
        linarith [min_le_right (dist p₀ q) (2 * L)]
      · simp only [sClampDist_ne L i₀ p₀ hi, sClampDist_ne L i₀ p₀ hj, SPieceChain.cost] at ih ⊢
        linarith

omit [∀ i, MetricSpace (X i)] in
private lemma nonempty_sPieceChain {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) (u v : Σ i, X i) :
    Nonempty (SPieceChain D π K u v) := by
  rcases u with ⟨i, p⟩; rcases v with ⟨j, q⟩; obtain ⟨w⟩ := hconn.preconnected i j
  induction w with
  | nil => exact ⟨.intra p q (.refl _)⟩
  | cons hadj _ ih =>
    obtain ⟨p₀, hp₀⟩ := hπ hadj.1; obtain ⟨q₀, hq₀⟩ := hπ hadj.1.symm; obtain ⟨rest⟩ := ih q₀ q
    exact ⟨.intra p p₀ (.jump hadj hp₀ hq₀ rest)⟩

private def sPieceCostSet (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ)
    (u v : Σ i, X i) : Set ℝ :=
  {r : ℝ | ∃ c : SPieceChain D π K u v, c.cost L = r}

private noncomputable def sPieceDist (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ)
    (u v : Σ i, X i) : ℝ := sInf (sPieceCostSet D π K L u v)

section SPieceDistLemmas
variable {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
private lemma bddBelow_sPieceCostSet (hL : 0 ≤ L) (u v : Σ i, X i) :
    BddBelow (sPieceCostSet D π K L u v) := ⟨0, fun _ ⟨c, hc⟩ ↦ hc ▸ c.cost_nonneg hL⟩

private lemma sPieceDist_nonneg (hL : 0 ≤ L) (u v : Σ i, X i) : 0 ≤ sPieceDist D π K L u v :=
  Real.sInf_nonneg fun _ ⟨c, hc⟩ ↦ hc ▸ c.cost_nonneg hL

private lemma sPieceDist_self (hL : 0 ≤ L) (u : Σ i, X i) : sPieceDist D π K L u u = 0 :=
  le_antisymm (csInf_le (bddBelow_sPieceCostSet hL u u) ⟨.refl u, rfl⟩) (sPieceDist_nonneg hL u u)

private lemma sPieceDist_comm (u v : Σ i, X i) :
    sPieceDist D π K L u v = sPieceDist D π K L v u := by
  have hset : sPieceCostSet D π K L u v = sPieceCostSet D π K L v u := Set.ext fun _ ↦
    ⟨fun ⟨c, hc⟩ ↦ ⟨c.symm, c.cost_symm L ▸ hc⟩, fun ⟨c, hc⟩ ↦ ⟨c.symm, c.cost_symm L ▸ hc⟩⟩
  rw [sPieceDist, sPieceDist, hset]

private lemma sPieceDist_le_dist (hL : 0 ≤ L) (i : ι) (p p' : X i) :
    sPieceDist D π K L ⟨i, p⟩ ⟨i, p'⟩ ≤ dist p p' :=
  csInf_le (bddBelow_sPieceCostSet hL _ _) ⟨.intra p p' (.refl _), by simp [SPieceChain.cost]⟩

private lemma min_le_sPieceDist (hL : 0 ≤ L) (i : ι) (p p' : X i) :
    min (dist p p') (2 * L) ≤ sPieceDist D π K L ⟨i, p⟩ ⟨i, p'⟩ :=
  le_csInf ⟨dist p p', .intra p p' (.refl _), by simp [SPieceChain.cost]⟩ fun _ ⟨c, hr⟩ ↦ by
    simpa [← hr, sClampDist_same] using sClampDist_le_cost hL i p c

private lemma sPieceDist_eq_of_adj (hL : 0 ≤ L) {i j : ι}
    (hadj : (strongProjectionGraph D K).Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) :
    sPieceDist D π K L ⟨i, p⟩ ⟨j, q⟩ = L :=
  le_antisymm
    (csInf_le (bddBelow_sPieceCostSet hL _ _)
      ⟨.jump hadj hp hq (.refl _), by simp [SPieceChain.cost]⟩)
    (le_csInf ⟨L, .jump hadj hp hq (.refl _), by simp [SPieceChain.cost]⟩ fun _ ⟨c, hr⟩ ↦ by
      simpa [← hr, sClampDist_ne L i p hadj.1.symm q] using sClampDist_le_cost hL i p c)

private lemma sPieceDist_jump_le (hL : 0 ≤ L) {i j : ι}
    (hadj : (strongProjectionGraph D K).Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) (w : Σ k, X k) :
    sPieceDist D π K L ⟨i, p⟩ w ≤ L + sPieceDist D π K L ⟨j, q⟩ w := by
  by_cases hne : (sPieceCostSet D π K L ⟨j, q⟩ w).Nonempty
  · have hle : sPieceDist D π K L ⟨i, p⟩ w - L ≤ sPieceDist D π K L ⟨j, q⟩ w :=
      le_csInf hne fun _ ⟨c, hr⟩ ↦ hr ▸ sub_le_iff_le_add'.mpr
        (csInf_le (bddBelow_sPieceCostSet hL ⟨i, p⟩ w) ⟨.jump hadj hp hq c, rfl⟩)
    linarith
  · have hne' : ¬ (sPieceCostSet D π K L ⟨i, p⟩ w).Nonempty := fun ⟨_, c, _⟩ ↦
      hne ⟨L + c.cost L, .jump hadj.symm hq hp c, rfl⟩
    rw [not_nonempty_iff_eq_empty] at hne hne'; simp [sPieceDist, hne, hne', hL]

private lemma sPieceDist_triangle (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : (strongProjectionGraph D K).Connected) (hL : 0 ≤ L) (u v w : Σ i, X i) :
    sPieceDist D π K L u w ≤ sPieceDist D π K L u v + sPieceDist D π K L v w := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨c₁⟩ := nonempty_sPieceChain hπ hconn u v
  obtain ⟨c₂⟩ := nonempty_sPieceChain hπ hconn v w
  obtain ⟨_, ⟨d₁, rfl⟩, hd₁⟩ := exists_lt_of_csInf_lt (s := sPieceCostSet D π K L u v)
    ⟨c₁.cost L, c₁, rfl⟩ (by linarith : sPieceDist D π K L u v < sPieceDist D π K L u v + ε / 2)
  obtain ⟨_, ⟨d₂, rfl⟩, hd₂⟩ := exists_lt_of_csInf_lt (s := sPieceCostSet D π K L v w)
    ⟨c₂.cost L, c₂, rfl⟩ (by linarith : sPieceDist D π K L v w < sPieceDist D π K L v w + ε / 2)
  have hle : sPieceDist D π K L u w ≤ (d₁.append d₂).cost L :=
    csInf_le (bddBelow_sPieceCostSet hL u w) ⟨d₁.append d₂, rfl⟩
  rw [d₁.cost_append] at hle; linarith

private lemma le_sPieceDist_of_ne (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : (strongProjectionGraph D K).Connected) (hL : 0 ≤ L) {i j : ι} (hij : i ≠ j)
    (p : X i) (q : X j) : L ≤ sPieceDist D π K L ⟨i, p⟩ ⟨j, q⟩ := by
  obtain ⟨c₀⟩ := nonempty_sPieceChain hπ hconn ⟨i, p⟩ ⟨j, q⟩
  exact le_csInf ⟨c₀.cost L, c₀, rfl⟩ fun _ ⟨c, hr⟩ ↦ by
    simpa [← hr, sClampDist_ne L i p hij.symm q] using sClampDist_le_cost hL i p c

private lemma eq_of_sPieceDist_eq_zero (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : (strongProjectionGraph D K).Connected) (hL : 0 < L) {u v : Σ i, X i}
    (hd : sPieceDist D π K L u v = 0) : u = v := by
  rcases u with ⟨i, p⟩; rcases v with ⟨j, q⟩
  obtain rfl : i = j := by by_contra hne; linarith [le_sPieceDist_of_ne hπ hconn hL.le hne p q]
  have hpq : dist p q ≤ 0 :=
    (min_le_iff.mp (hd ▸ min_le_sPieceDist hL.le i p q)).elim id fun h ↦ by linarith
  exact congrArg (Sigma.mk i) (eq_of_dist_eq_zero (le_antisymm hpq dist_nonneg))
end SPieceDistLemmas

private abbrev SEdgePair (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) : Type _ :=
  {e : (Σ i, X i) × (Σ i, X i) //
    (strongProjectionGraph D K).Adj e.1.1 e.2.1 ∧ e.1.2 ∈ π e.1.1 e.2.1 ∧ e.2.2 ∈ π e.2.1 e.1.1}

private def SEdgePair.rev {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    (e : SEdgePair D π K) : SEdgePair D π K :=
  ⟨(e.1.2, e.1.1), e.2.1.symm, e.2.2.2, e.2.2.1⟩

omit [∀ i, MetricSpace (X i)] in
private lemma SEdgePair.rev_rev {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    (e : SEdgePair D π K) : e.rev.rev = e := rfl

omit [∀ i, MetricSpace (X i)] in
private lemma SEdgePair.rev_ne_self {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    (e : SEdgePair D π K) : e.rev ≠ e :=
  fun h ↦ e.2.1.1 (congrArg (fun d : SEdgePair D π K ↦ d.1.1.1) h).symm

private lemma sPieceDist_edgePair {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 ≤ L) (e : SEdgePair D π K) : sPieceDist D π K L e.1.1 e.1.2 = L :=
  sPieceDist_eq_of_adj hL e.2.1 e.2.2.1 e.2.2.2

private lemma sPieceDist_edgePair_symm {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 ≤ L) (e : SEdgePair D π K) : sPieceDist D π K L e.1.2 e.1.1 = L := by
  rw [sPieceDist_comm, sPieceDist_edgePair hL e]

private abbrev SRawPoint (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ) : Type _ :=
  (Σ i, X i) ⊕ (SEdgePair D π K × Icc (0 : ℝ) L)

private inductive SRawStep (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ) :
    SRawPoint D π K L → SRawPoint D π K L → Prop
  | attachSrc (e : SEdgePair D π K) (t : Icc (0 : ℝ) L) (ht : (t : ℝ) = 0) :
      SRawStep D π K L (.inr (e, t)) (.inl e.1.1)
  | attachTgt (e : SEdgePair D π K) (t : Icc (0 : ℝ) L) (ht : (t : ℝ) = L) :
      SRawStep D π K L (.inr (e, t)) (.inl e.1.2)
  | revEdge (e : SEdgePair D π K) (t s : Icc (0 : ℝ) L) (hts : (s : ℝ) = L - (t : ℝ)) :
      SRawStep D π K L (.inr (e, t)) (.inr (e.rev, s))

/-- The strong Bestvina–Bromberg–Fujiwara metric quasi-tree of spaces
`Metric.StrongQuasiTreeOfSpaces D π K L`, formed by attaching intervals `[0, L]` to
`Σ i, X i` along edges of `Metric.strongProjectionGraph D K`. -/
def StrongQuasiTreeOfSpaces (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ) : Type _ :=
  Quot (SRawStep D π K L)

private def sMkRaw {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (x : SRawPoint D π K L) : StrongQuasiTreeOfSpaces D π K L := Quot.mk (SRawStep D π K L) x

omit [∀ i, MetricSpace (X i)] in
private lemma exists_sMkRaw {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (z : StrongQuasiTreeOfSpaces D π K L) : ∃ r : SRawPoint D π K L, sMkRaw r = z :=
  Quot.inductionOn z fun r ↦ ⟨r, rfl⟩

section SRawMetric
variable {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
private def sRawAnchor (L : ℝ) (x : SRawPoint D π K L) (a : Bool) : (Σ i, X i) × ℝ :=
  match x, a with
  | .inl u, _ => (u, 0) | .inr (e, t), false => (e.1.1, t) | .inr (e, t), true => (e.1.2, L - t)

omit [∀ i, MetricSpace (X i)] in
private lemma sRawAnchor_snd_nonneg (x : SRawPoint D π K L) (a : Bool) :
    0 ≤ (sRawAnchor L x a).2 := by
  rcases x with _ | ⟨_, t⟩; · exact le_rfl
  cases a <;> [exact t.2.1; exact sub_nonneg.mpr t.2.2]

private lemma sPieceDist_rawAnchor_le (hL : 0 ≤ L) (x : SRawPoint D π K L) (a b : Bool) :
    sPieceDist D π K L (sRawAnchor L x a).1 (sRawAnchor L x b).1 ≤
      (sRawAnchor L x a).2 + (sRawAnchor L x b).2 := by
  rcases x with u | ⟨e, t⟩; · simp [sRawAnchor, sPieceDist_self hL]
  cases a <;> cases b <;>
    simp only [sRawAnchor, sPieceDist_self hL, sPieceDist_edgePair hL e,
      sPieceDist_edgePair_symm hL e] <;> linarith [t.2.1, t.2.2]

private noncomputable def sBridgeBranch (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ)
    (x y : SRawPoint D π K L) (a b : Bool) : ℝ :=
  (sRawAnchor L x a).2 + sPieceDist D π K L (sRawAnchor L x a).1 (sRawAnchor L y b).1 +
    (sRawAnchor L y b).2

private noncomputable def sBridgeDist (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ)
    (x y : SRawPoint D π K L) : ℝ :=
  min (min (sBridgeBranch D π K L x y false false) (sBridgeBranch D π K L x y false true))
      (min (sBridgeBranch D π K L x y true false) (sBridgeBranch D π K L x y true true))

private lemma sBridgeDist_le_branch (x y : SRawPoint D π K L) (a b : Bool) :
    sBridgeDist D π K L x y ≤ sBridgeBranch D π K L x y a b := by
  cases a <;> cases b <;> first
    | exact (min_le_left _ _).trans (min_le_left _ _)
    | exact (min_le_left _ _).trans (min_le_right _ _)
    | exact (min_le_right _ _).trans (min_le_left _ _)
    | exact (min_le_right _ _).trans (min_le_right _ _)

private lemma exists_branch_eq_sBridgeDist (x y : SRawPoint D π K L) :
    ∃ a b : Bool, sBridgeDist D π K L x y = sBridgeBranch D π K L x y a b := by
  rcases min_choice
      (min (sBridgeBranch D π K L x y false false) (sBridgeBranch D π K L x y false true))
      (min (sBridgeBranch D π K L x y true false) (sBridgeBranch D π K L x y true true)) with
      h1 | h2
  · rcases min_choice (sBridgeBranch D π K L x y false false)
        (sBridgeBranch D π K L x y false true) with h11 | h12 <;>
      [exact ⟨false, false, by rw [sBridgeDist, h1, h11]⟩;
       exact ⟨false, true, by rw [sBridgeDist, h1, h12]⟩]
  · rcases min_choice (sBridgeBranch D π K L x y true false)
        (sBridgeBranch D π K L x y true true) with h21 | h22 <;>
      [exact ⟨true, false, by rw [sBridgeDist, h2, h21]⟩;
       exact ⟨true, true, by rw [sBridgeDist, h2, h22]⟩]

private lemma le_sBridgeDist_iff {x y : SRawPoint D π K L} {c : ℝ} :
    c ≤ sBridgeDist D π K L x y ↔ ∀ a b : Bool, c ≤ sBridgeBranch D π K L x y a b :=
  ⟨fun h a b ↦ h.trans (sBridgeDist_le_branch x y a b),
    fun h ↦ let ⟨a, b, hab⟩ := exists_branch_eq_sBridgeDist x y; hab ▸ h a b⟩

private lemma sBridgeDist_comm (x y : SRawPoint D π K L) :
    sBridgeDist D π K L x y = sBridgeDist D π K L y x := by
  have hbr (a b : Bool) : sBridgeBranch D π K L x y a b = sBridgeBranch D π K L y x b a := by
    simp only [sBridgeBranch, sPieceDist_comm (u := (sRawAnchor L x a).1)]; ring
  exact le_antisymm (le_sBridgeDist_iff.mpr fun a b ↦ hbr b a ▸ sBridgeDist_le_branch x y b a)
    (le_sBridgeDist_iff.mpr fun a b ↦ hbr a b ▸ sBridgeDist_le_branch y x b a)

private noncomputable def sRawDist (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ)
    (x y : SRawPoint D π K L) : ℝ :=
  match x, y with
  | .inr (e₁, s), .inr (e₂, t) => by
      classical exact if e₁ = e₂ then |(s : ℝ) - (t : ℝ)|
        else if e₁ = e₂.rev then |(s : ℝ) - (L - (t : ℝ))|
        else sBridgeDist D π K L (.inr (e₁, s)) (.inr (e₂, t))
  | x, y => sBridgeDist D π K L x y

private lemma sRawDist_comm (x y : SRawPoint D π K L) :
    sRawDist D π K L x y = sRawDist D π K L y x := by
  rcases x with u | ⟨e₁, s⟩ <;> rcases y with v | ⟨e₂, t⟩ <;> try exact sBridgeDist_comm _ _
  classical simp only [sRawDist]
  by_cases h1 : e₁ = e₂; · subst h1; simp only [↓reduceIte]; exact abs_sub_comm _ _
  by_cases h2 : e₁ = e₂.rev
  · subst h2; simp only [e₂.rev_ne_self, Ne.symm e₂.rev_ne_self, SEdgePair.rev_rev, ↓reduceIte]
    congr 1; ring
  · have h2' : e₂ ≠ e₁.rev := fun h ↦ h2 (by rw [h, SEdgePair.rev_rev])
    simp only [h1, Ne.symm h1, h2, h2', ↓reduceIte]; exact sBridgeDist_comm _ _

private lemma sBridgeDist_rev_left (e : SEdgePair D π K) (t s : Icc (0 : ℝ) L)
    (hts : (s : ℝ) = L - (t : ℝ)) (z : SRawPoint D π K L) :
    sBridgeDist D π K L (.inr (e, t)) z = sBridgeDist D π K L (.inr (e.rev, s)) z := by
  have hbr (a b : Bool) :
      sBridgeBranch D π K L (.inr (e.rev, s)) z a b =
        sBridgeBranch D π K L (.inr (e, t)) z (!a) b := by
    cases a <;> simp [sBridgeBranch, sRawAnchor, SEdgePair.rev, hts]
  refine le_antisymm (le_sBridgeDist_iff.mpr fun a b ↦ ?_) (le_sBridgeDist_iff.mpr fun a b ↦ ?_)
  · rw [hbr a b]; exact sBridgeDist_le_branch _ z (!a) b
  · simpa [hbr (!a) b] using sBridgeDist_le_branch (.inr (e.rev, s)) z (!a) b

private lemma sRawDist_le_sBridgeDist (hL : 0 ≤ L) (x y : SRawPoint D π K L) :
    sRawDist D π K L x y ≤ sBridgeDist D π K L x y := by
  rcases x with u | ⟨e₁, s⟩ <;> rcases y with v | ⟨e₂, t⟩ <;> try exact le_rfl
  classical
  have hsame (d : SEdgePair D π K) (p q : Icc (0 : ℝ) L) :
      |(p : ℝ) - (q : ℝ)| ≤ sBridgeDist D π K L (.inr (d, p)) (.inr (d, q)) := by
    refine le_sBridgeDist_iff.mpr fun a b ↦ ?_
    cases a <;> cases b <;>
      simp only [sBridgeBranch, sRawAnchor, sPieceDist_self hL, sPieceDist_edgePair hL d,
        sPieceDist_edgePair_symm hL d] <;>
      exact abs_sub_le_iff.mpr ⟨by linarith [p.2.1, p.2.2, q.2.1, q.2.2],
        by linarith [p.2.1, p.2.2, q.2.1, q.2.2]⟩
  simp only [sRawDist]; split_ifs with h1 h2
  · exact h1 ▸ hsame e₁ s t
  · subst h2
    let t' : Icc (0 : ℝ) L := ⟨L - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩
    rw [sBridgeDist_comm, sBridgeDist_rev_left e₂ t t' rfl, sBridgeDist_comm]
    exact hsame e₂.rev s t'
  · exact le_rfl

private lemma sRawDist_revEdge_left (e : SEdgePair D π K) (t s : Icc (0 : ℝ) L)
    (hts : (s : ℝ) = L - (t : ℝ)) (z : SRawPoint D π K L) :
    sRawDist D π K L (.inr (e, t)) z = sRawDist D π K L (.inr (e.rev, s)) z := by
  rcases z with w | ⟨e₂, u⟩; · exact sBridgeDist_rev_left e t s hts (.inl w)
  classical simp only [sRawDist]
  by_cases h1 : e = e₂
  · subst h1; simp only [e.rev_ne_self, ↓reduceIte, hts]; rw [← abs_neg]; congr 1; ring
  · by_cases h2 : e = e₂.rev
    · subst h2; simp only [e₂.rev_ne_self, SEdgePair.rev_rev, ↓reduceIte, hts]
      rw [← abs_neg]; congr 1; ring
    · have hne1 : e.rev ≠ e₂ := fun h ↦ h2 (by rw [← h, SEdgePair.rev_rev])
      have hne2 : e.rev ≠ e₂.rev := fun h ↦ h1 (by
        simpa [SEdgePair.rev_rev] using congrArg SEdgePair.rev h)
      simp only [h1, h2, hne1, hne2, ↓reduceIte]
      exact sBridgeDist_rev_left e t s hts (.inr (e₂, u))

private lemma sRawDist_attachSrc_left (e : SEdgePair D π K) (t : Icc (0 : ℝ) L)
    (ht : (t : ℝ) = 0) (z : SRawPoint D π K L) :
    sRawDist D π K L (.inr (e, t)) z = sRawDist D π K L (.inl e.1.1) z := by
  have hL : 0 ≤ L := t.2.1.trans t.2.2
  have hbr_eq (y : SRawPoint D π K L) :
      sBridgeDist D π K L (.inr (e, t)) y = sBridgeDist D π K L (.inl e.1.1) y := by
    refine le_antisymm (le_sBridgeDist_iff.mpr fun a b ↦ ?_) (le_sBridgeDist_iff.mpr fun a b ↦ ?_)
    · simpa [sBridgeBranch, sRawAnchor, ht] using sBridgeDist_le_branch (.inr (e, t)) y false b
    · cases a
      · simpa [sBridgeBranch, sRawAnchor, ht] using sBridgeDist_le_branch (.inl e.1.1) y false b
      · have hstep := sPieceDist_jump_le hL e.2.1 e.2.2.1 e.2.2.2 (sRawAnchor L y b).1
        have hbase := sBridgeDist_le_branch (.inl e.1.1) y false b
        dsimp only [sBridgeBranch, sRawAnchor] at hstep hbase ⊢; linarith [ht]
  have hsrc (d : SEdgePair D π K) (v : Icc (0 : ℝ) L) :
      sBridgeDist D π K L (.inl d.1.1) (.inr (d, v)) = (v : ℝ) := by
    refine le_antisymm ?_ (le_sBridgeDist_iff.mpr fun a b ↦ ?_)
    · simpa [sBridgeBranch, sRawAnchor, sPieceDist_self hL] using
        sBridgeDist_le_branch (.inl d.1.1) (.inr (d, v)) false false
    · cases a <;> cases b <;>
        simp only [sBridgeBranch, sRawAnchor, sPieceDist_self hL, sPieceDist_edgePair hL d] <;>
        linarith [v.2.2]
  rcases z with w | ⟨e₂, u⟩; · exact hbr_eq (.inl w)
  classical simp only [sRawDist]; split_ifs with h1 h2
  · subst h1; rw [ht, zero_sub, abs_neg, abs_of_nonneg u.2.1, hsrc e u]
  · subst h2
    let u' : Icc (0 : ℝ) L := ⟨L - (u : ℝ), sub_nonneg.mpr u.2.2, sub_le_self _ u.2.1⟩
    rw [ht, zero_sub, abs_neg, abs_of_nonneg u'.2.1, sBridgeDist_comm,
      sBridgeDist_rev_left e₂ u u' rfl, sBridgeDist_comm, hsrc e₂.rev u']
  · exact hbr_eq (.inr (e₂, u))

private lemma sRawDist_step_left {a b : SRawPoint D π K L} (hs : SRawStep D π K L a b)
    (z : SRawPoint D π K L) : sRawDist D π K L a z = sRawDist D π K L b z := by
  rcases hs with ⟨e, t, ht⟩ | ⟨e, t, ht⟩ | ⟨e, t, s, hts⟩
  · exact sRawDist_attachSrc_left e t ht z
  · let z0 : Icc (0 : ℝ) L := ⟨0, le_rfl, t.2.1.trans t.2.2⟩
    exact (sRawDist_revEdge_left e t z0 (by simp [z0, ht]) z).trans
      (sRawDist_attachSrc_left e.rev z0 rfl z)
  · exact sRawDist_revEdge_left e t s hts z

private lemma sRawDist_step_right {a b : SRawPoint D π K L} (hs : SRawStep D π K L a b)
    (z : SRawPoint D π K L) : sRawDist D π K L z a = sRawDist D π K L z b := by
  rw [sRawDist_comm z a, sRawDist_step_left hs z, sRawDist_comm b z]
end SRawMetric

/-- Underlying distance function on `Metric.StrongQuasiTreeOfSpaces D π K L`. -/
noncomputable def StrongQuasiTreeOfSpaces.distFun (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i))
    (K L : ℝ) : StrongQuasiTreeOfSpaces D π K L → StrongQuasiTreeOfSpaces D π K L → ℝ :=
  Quot.lift (fun x ↦ Quot.lift (sRawDist D π K L x) (fun _ _ hs ↦ sRawDist_step_right hs x))
    (fun _ _ hs ↦ funext fun y ↦ Quot.inductionOn y fun z ↦ sRawDist_step_left hs z)

/-- Canonical `Dist` instance on `Metric.StrongQuasiTreeOfSpaces D π K L`. -/
noncomputable instance instDistStrongQuasiTreeOfSpaces (D : ι → ι → ι → ℝ)
    (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ) : Dist (StrongQuasiTreeOfSpaces D π K L) where
  dist := StrongQuasiTreeOfSpaces.distFun D π K L

private lemma dist_sMkRaw {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (x y : SRawPoint D π K L) : dist (sMkRaw x) (sMkRaw y) = sRawDist D π K L x y := rfl

section SMetricProofs
variable {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
private lemma sRawDist_self (hL : 0 ≤ L) (x : SRawPoint D π K L) : sRawDist D π K L x x = 0 := by
  rcases x with u | ⟨e, s⟩
  · refine le_antisymm ?_ (le_sBridgeDist_iff.mpr fun a b ↦ ?_)
    · simpa [sRawDist, sBridgeBranch, sRawAnchor, sPieceDist_self hL] using
        sBridgeDist_le_branch (D := D) (π := π) (K := K) (L := L) (.inl u) (.inl u) false false
    · simp [sBridgeBranch, sRawAnchor, sPieceDist_self hL]
  · classical simp [sRawDist]

private lemma sBridgeDist_triangle (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : (strongProjectionGraph D K).Connected) (hL : 0 ≤ L) (x y z : SRawPoint D π K L) :
    sBridgeDist D π K L x z ≤ sBridgeDist D π K L x y + sBridgeDist D π K L y z := by
  obtain ⟨a, c₁, hxy⟩ := exists_branch_eq_sBridgeDist x y
  obtain ⟨c₂, b, hyz⟩ := exists_branch_eq_sBridgeDist y z; rw [hxy, hyz]
  have hmid := sPieceDist_rawAnchor_le hL y c₁ c₂
  have htri1 := sPieceDist_triangle hπ hconn hL (sRawAnchor L x a).1
    (sRawAnchor L y c₁).1 (sRawAnchor L z b).1
  have htri2 := sPieceDist_triangle hπ hconn hL (sRawAnchor L y c₁).1
    (sRawAnchor L y c₂).1 (sRawAnchor L z b).1
  have hbr := sBridgeDist_le_branch x z a b; simp only [sBridgeBranch] at hbr ⊢; linarith

private def SSameUndirEdge : SRawPoint D π K L → SRawPoint D π K L → Prop
  | .inr (e₁, _), .inr (e₂, _) => e₁ = e₂ ∨ e₁ = e₂.rev | _, _ => False

omit [∀ i, MetricSpace (X i)] in
private lemma sSameUndirEdge_symm {x y : SRawPoint D π K L} (h : SSameUndirEdge x y) :
    SSameUndirEdge y x := by
  rcases x with _ | ⟨e₁, _⟩ <;> rcases y with _ | ⟨e₂, _⟩ <;> try exact h
  exact h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (by rw [h2, SEdgePair.rev_rev]))

omit [∀ i, MetricSpace (X i)] in
private lemma sSameUndirEdge_trans {x y z : SRawPoint D π K L} (hxy : SSameUndirEdge x y)
    (hyz : SSameUndirEdge y z) : SSameUndirEdge x z := by
  rcases x with _ | ⟨e₁, _⟩ <;> rcases y with _ | ⟨e₂, _⟩ <;> rcases z with _ | ⟨e₃, _⟩ <;>
    try exact False.elim hxy
  · exact False.elim hyz
  · rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl <;>
      simp [SSameUndirEdge, SEdgePair.rev_rev]

private lemma sRawDist_eq_sBridgeDist_of_not_same {x y : SRawPoint D π K L}
    (h : ¬ SSameUndirEdge x y) : sRawDist D π K L x y = sBridgeDist D π K L x y := by
  rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> try rfl
  classical simp [sRawDist, show e₁ ≠ e₂ from fun heq ↦ h (Or.inl heq),
    show e₁ ≠ e₂.rev from fun heq ↦ h (Or.inr heq)]

private lemma sBridgeDist_le_same_add_bridge {x y : SRawPoint D π K L} (hxy : SSameUndirEdge x y)
    (z : SRawPoint D π K L) :
    sBridgeDist D π K L x z ≤ sRawDist D π K L x y + sBridgeDist D π K L y z := by
  rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> try exact False.elim hxy
  obtain ⟨c, b, hyz⟩ := exists_branch_eq_sBridgeDist (.inr (e₂, t)) z; rw [hyz]; classical
  rcases hxy with rfl | rfl
  · simp only [sRawDist, ↓reduceIte]; have hbr := sBridgeDist_le_branch (.inr (e₁, s)) z c b
    cases c <;> simp only [sBridgeBranch, sRawAnchor] at hbr ⊢ <;>
      linarith [le_abs_self ((s : ℝ) - (t : ℝ)), neg_le_abs ((s : ℝ) - (t : ℝ))]
  · simp only [sRawDist, e₂.rev_ne_self, ↓reduceIte]
    have hbr := sBridgeDist_le_branch (.inr (e₂.rev, s)) z (!c) b
    cases c <;> simp only [sBridgeBranch, sRawAnchor, SEdgePair.rev, Bool.not_false,
      Bool.not_true] at hbr ⊢ <;>
      linarith [le_abs_self ((s : ℝ) - (L - (t : ℝ))), neg_le_abs ((s : ℝ) - (L - (t : ℝ)))]

private lemma sRawDist_triangle (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : (strongProjectionGraph D K).Connected) (hL : 0 ≤ L) (x y z : SRawPoint D π K L) :
    sRawDist D π K L x z ≤ sRawDist D π K L x y + sRawDist D π K L y z := by
  by_cases hxy : SSameUndirEdge x y <;> by_cases hyz : SSameUndirEdge y z
  · rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> rcases z with _ | ⟨e₃, u⟩ <;>
      try exact False.elim hxy
    · exact False.elim hyz
    · classical
      rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
      · simp only [sRawDist, ↓reduceIte]; exact abs_sub_le (s : ℝ) (t : ℝ) (u : ℝ)
      · simp only [sRawDist, e₃.rev_ne_self, ↓reduceIte]; exact abs_sub_le (s : ℝ) (t : ℝ) (L - u)
      · simp only [sRawDist, e₂.rev_ne_self, ↓reduceIte]
        have htri := abs_sub_le (s : ℝ) (L - (t : ℝ)) (L - (u : ℝ))
        rwa [show (L - (t : ℝ)) - (L - (u : ℝ)) = -((t : ℝ) - (u : ℝ)) by ring, abs_neg] at htri
      · simp only [sRawDist, e₃.rev_ne_self, Ne.symm e₃.rev_ne_self, SEdgePair.rev_rev, ↓reduceIte]
        have htri := abs_sub_le (s : ℝ) (L - (t : ℝ)) (u : ℝ)
        rwa [show (L - (t : ℝ)) - (u : ℝ) = -((t : ℝ) - (L - (u : ℝ))) by ring, abs_neg] at htri
  · have hxz : ¬ SSameUndirEdge x z :=
      fun h ↦ hyz (sSameUndirEdge_trans (sSameUndirEdge_symm hxy) h)
    rw [sRawDist_eq_sBridgeDist_of_not_same hxz, sRawDist_eq_sBridgeDist_of_not_same hyz]
    exact sBridgeDist_le_same_add_bridge hxy z
  · have hxz : ¬ SSameUndirEdge x z :=
      fun h ↦ hxy (sSameUndirEdge_trans h (sSameUndirEdge_symm hyz))
    rw [sRawDist_comm x z, sRawDist_comm x y, sRawDist_comm y z,
      sRawDist_eq_sBridgeDist_of_not_same (mt sSameUndirEdge_symm hxz),
      sRawDist_eq_sBridgeDist_of_not_same (mt sSameUndirEdge_symm hxy)]
    exact (sBridgeDist_le_same_add_bridge (sSameUndirEdge_symm hyz) x).trans_eq (add_comm _ _)
  · rw [sRawDist_eq_sBridgeDist_of_not_same hxy, sRawDist_eq_sBridgeDist_of_not_same hyz]
    exact (sRawDist_le_sBridgeDist hL x z).trans (sBridgeDist_triangle hπ hconn hL x y z)

omit [∀ i, MetricSpace (X i)] in
private lemma sQuot_eq_anchor_of_snd_zero (x : SRawPoint D π K L) (a : Bool)
    (ha : (sRawAnchor L x a).2 = 0) :
    Quot.mk (SRawStep D π K L) x = Quot.mk (SRawStep D π K L) (.inl (sRawAnchor L x a).1) := by
  rcases x with _ | ⟨e, t⟩; · rfl
  cases a
  · exact Quot.sound (SRawStep.attachSrc e t ha)
  · simp only [sRawAnchor] at ha; exact Quot.sound (SRawStep.attachTgt e t (by linarith))

private lemma sQuot_eq_of_sRawDist_eq_zero (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : (strongProjectionGraph D K).Connected) (hL : 0 < L) {x y : SRawPoint D π K L}
    (hd : sRawDist D π K L x y = 0) :
    Quot.mk (SRawStep D π K L) x = Quot.mk (SRawStep D π K L) y := by
  by_cases hsame : SSameUndirEdge x y
  · rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> try exact False.elim hsame
    classical
    rcases hsame with rfl | rfl
    · simp only [sRawDist, ↓reduceIte, abs_eq_zero, sub_eq_zero] at hd; rw [Subtype.ext hd]
    · simp only [sRawDist, e₂.rev_ne_self, ↓reduceIte, abs_eq_zero, sub_eq_zero] at hd
      exact (Quot.sound (SRawStep.revEdge e₂ t s hd)).symm
  · rw [sRawDist_eq_sBridgeDist_of_not_same hsame] at hd
    obtain ⟨a, b, hab⟩ := exists_branch_eq_sBridgeDist x y
    rw [hab] at hd; simp only [sBridgeBranch] at hd
    have hx0 := sRawAnchor_snd_nonneg x a; have hy0 := sRawAnchor_snd_nonneg y b
    have hp0 := sPieceDist_nonneg hL.le (D := D) (π := π) (K := K)
      (sRawAnchor L x a).1 (sRawAnchor L y b).1
    have heq := eq_of_sPieceDist_eq_zero hπ hconn hL
      (u := (sRawAnchor L x a).1) (v := (sRawAnchor L y b).1) (by linarith)
    rw [sQuot_eq_anchor_of_snd_zero x a (by linarith),
      sQuot_eq_anchor_of_snd_zero y b (by linarith), heq]
end SMetricProofs

/-- Metric space structure on `Metric.StrongQuasiTreeOfSpaces D π K L`. -/
@[expose, instance_reducible] noncomputable def StrongQuasiTreeOfSpaces.metricSpace
    {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) {L : ℝ} (hL : 0 < L) :
    MetricSpace (StrongQuasiTreeOfSpaces D π K L) where
  dist_self x := by exact Quot.inductionOn x fun r ↦ sRawDist_self hL.le r
  dist_comm x y := by
    exact Quot.inductionOn x fun r₁ ↦ Quot.inductionOn y fun r₂ ↦ sRawDist_comm r₁ r₂
  dist_triangle x y z := by
    exact Quot.inductionOn x fun r₁ ↦ Quot.inductionOn y fun r₂ ↦
      Quot.inductionOn z fun r₃ ↦ sRawDist_triangle hπ hconn hL.le r₁ r₂ r₃
  eq_of_dist_eq_zero {x y} := by
    exact Quot.inductionOn x fun r₁ ↦ Quot.inductionOn y fun r₂ ↦
      sQuot_eq_of_sRawDist_eq_zero hπ hconn hL

/-- Canonical inclusion of piece `X i` into `Metric.StrongQuasiTreeOfSpaces D π K L`. -/
def StrongQuasiTreeOfSpaces.pieceIncl (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ)
    (i : ι) (p : X i) : StrongQuasiTreeOfSpaces D π K L := sMkRaw (.inl ⟨i, p⟩)

private lemma dist_sPieceIncl_eq_sPieceDist {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    {K L : ℝ} (i j : ι) (p : X i) (q : X j) :
    dist (StrongQuasiTreeOfSpaces.pieceIncl D π K L i p)
      (StrongQuasiTreeOfSpaces.pieceIncl D π K L j q) = sPieceDist D π K L ⟨i, p⟩ ⟨j, q⟩ := by
  rw [StrongQuasiTreeOfSpaces.pieceIncl, StrongQuasiTreeOfSpaces.pieceIncl, dist_sMkRaw]
  dsimp only [sRawDist]
  obtain ⟨a, b, hab⟩ := exists_branch_eq_sBridgeDist (D := D) (π := π) (K := K) (L := L)
    (.inl ⟨i, p⟩) (.inl ⟨j, q⟩)
  rw [hab]; simp [sBridgeBranch, sRawAnchor]

/-- Each piece inclusion into `StrongQuasiTreeOfSpaces` is `1`-Lipschitz when `0 ≤ L`. -/
theorem StrongQuasiTreeOfSpaces.pieceIncl_dist_le {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    {K L : ℝ} (hL : 0 ≤ L) (i : ι) (p p' : X i) :
    dist (pieceIncl D π K L i p) (pieceIncl D π K L i p') ≤ dist p p' := by
  rw [dist_sPieceIncl_eq_sPieceDist]; exact sPieceDist_le_dist hL i p p'

/-- Intra-piece lower bound `min (dist p p') (2 * L) ≤ dist (pieceIncl i p) (pieceIncl i p')`. -/
theorem StrongQuasiTreeOfSpaces.min_le_dist_pieceIncl {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L) (i : ι) (p p' : X i) :
    min (dist p p') (2 * L) ≤ dist (pieceIncl D π K L i p) (pieceIncl D π K L i p') := by
  rw [dist_sPieceIncl_eq_sPieceDist]; exact min_le_sPieceDist hL i p p'

/-- Local isometry up to scale `2 * L` on each piece of `StrongQuasiTreeOfSpaces`. -/
theorem StrongQuasiTreeOfSpaces.pieceIncl_dist_eq_of_le {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} {i : ι} {p p' : X i} (hd : dist p p' ≤ 2 * L) :
    dist (pieceIncl D π K L i p) (pieceIncl D π K L i p') = dist p p' := by
  have hL : 0 ≤ L := by linarith [dist_nonneg (x := p) (y := p')]
  exact le_antisymm (pieceIncl_dist_le hL i p p')
    ((le_min le_rfl hd).trans (min_le_dist_pieceIncl hL i p p'))

/-- Distinct pieces in `StrongQuasiTreeOfSpaces` are separated by distance at least `L`. -/
theorem StrongQuasiTreeOfSpaces.le_dist_pieceIncl_of_ne {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) {L : ℝ} (hL : 0 ≤ L) {i j : ι} (hij : i ≠ j)
    (p : X i) (q : X j) : L ≤ dist (pieceIncl D π K L i p) (pieceIncl D π K L j q) := by
  rw [dist_sPieceIncl_eq_sPieceDist]; exact le_sPieceDist_of_ne hπ hconn hL hij p q

/-- Attached projection points along an edge of `strongProjectionGraph D K` sit at exact
distance `L`. -/
theorem StrongQuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L) {i j : ι}
    (hadj : (strongProjectionGraph D K).Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) :
    dist (pieceIncl D π K L i p) (pieceIncl D π K L j q) = L := by
  rw [dist_sPieceIncl_eq_sPieceDist]; exact sPieceDist_eq_of_adj hL hadj hp hq

/-- Universal lower-bound property of the path metric on `StrongQuasiTreeOfSpaces D π K L`. -/
theorem StrongQuasiTreeOfSpaces.le_dist_pieceIncl_of_triangle {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K L : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) {f : (Σ i, X i) → (Σ i, X i) → ℝ}
    (hdiag : ∀ u, f u u ≤ 0) (htri : ∀ u v w, f u w ≤ f u v + f v w)
    (hintra : ∀ (i : ι) (p p' : X i), f ⟨i, p⟩ ⟨i, p'⟩ ≤ dist p p')
    (hjump : ∀ ⦃i j : ι⦄, (strongProjectionGraph D K).Adj i j →
      ∀ ⦃p : X i⦄, p ∈ π i j → ∀ ⦃q : X j⦄, q ∈ π j i → f ⟨i, p⟩ ⟨j, q⟩ ≤ L)
    (i j : ι) (p : X i) (q : X j) :
    f ⟨i, p⟩ ⟨j, q⟩ ≤ dist (pieceIncl D π K L i p) (pieceIncl D π K L j q) := by
  rw [dist_sPieceIncl_eq_sPieceDist]
  have hcost : ∀ {u v : Σ k, X k} (c : SPieceChain D π K u v), f u v ≤ c.cost L := fun c ↦ by
    induction c with
    | refl u => simpa [SPieceChain.cost] using hdiag u
    | @intra k r r' w _ ih =>
      simp only [SPieceChain.cost]; linarith [htri ⟨k, r⟩ ⟨k, r'⟩ w, hintra k r r']
    | @jump k l hadj r hr s hs w _ ih =>
      simp only [SPieceChain.cost]; linarith [htri ⟨k, r⟩ ⟨l, s⟩ w, hjump hadj hr hs]
  obtain ⟨c₀⟩ := nonempty_sPieceChain hπ hconn ⟨i, p⟩ ⟨j, q⟩
  exact le_csInf ⟨c₀.cost L, c₀, rfl⟩ fun _ ⟨c, hr⟩ ↦ hr ▸ hcost c

/-- Unit-interval parametrization `[0, 1] → StrongQuasiTreeOfSpaces D π K L` of the attached edge
of length `L` from `p ∈ π i j` to `q ∈ π j i`. -/
noncomputable def StrongQuasiTreeOfSpaces.edgeCurve {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    {K : ℝ} (L : ℝ) {i j : ι} (hadj : (strongProjectionGraph D K).Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) (s : ℝ) :
    StrongQuasiTreeOfSpaces D π K L := by
  classical
  exact if hL : 0 ≤ L then sMkRaw (.inr (⟨(⟨i, p⟩, ⟨j, q⟩), hadj, hp, hq⟩,
    ⟨max 0 (min 1 s) * L, mul_nonneg (le_max_left 0 _) hL,
      mul_le_of_le_one_left hL (max_le zero_le_one (min_le_left 1 s))⟩))
  else pieceIncl D π K L i p

omit [∀ i, MetricSpace (X i)] in
private lemma sEdgeCurve_eq_sMkRaw {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 ≤ L) {i j : ι} (hadj : (strongProjectionGraph D K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrongQuasiTreeOfSpaces.edgeCurve L hadj hp hq s =
      sMkRaw (.inr (⟨(⟨i, p⟩, ⟨j, q⟩), hadj, hp, hq⟩,
        ⟨s * L, mul_nonneg hs.1 hL, mul_le_of_le_one_left hL hs.2⟩)) := by
  have hs' : max 0 (min 1 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
  simp only [StrongQuasiTreeOfSpaces.edgeCurve, hL, ↓reduceDIte, hs']

omit [∀ i, MetricSpace (X i)] in
@[simp] theorem StrongQuasiTreeOfSpaces.edgeCurve_zero {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L) {i j : ι}
    (hadj : (strongProjectionGraph D K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) : edgeCurve L hadj hp hq 0 = pieceIncl D π K L i p := by
  rw [sEdgeCurve_eq_sMkRaw hL hadj hp hq (left_mem_Icc.mpr zero_le_one)]
  exact Quot.sound (SRawStep.attachSrc _ _ (by ring))

omit [∀ i, MetricSpace (X i)] in
@[simp] theorem StrongQuasiTreeOfSpaces.edgeCurve_one {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L) {i j : ι}
    (hadj : (strongProjectionGraph D K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) : edgeCurve L hadj hp hq 1 = pieceIncl D π K L j q := by
  rw [sEdgeCurve_eq_sMkRaw hL hadj hp hq (right_mem_Icc.mpr zero_le_one)]
  exact Quot.sound (SRawStep.attachTgt _ _ (by ring))

omit [∀ i, MetricSpace (X i)] in
/-- Reversing the endpoints of `StrongQuasiTreeOfSpaces.edgeCurve` reparametrizes by `1 - s`. -/
theorem StrongQuasiTreeOfSpaces.edgeCurve_symm {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    {K L : ℝ} (hL : 0 ≤ L) {i j : ι} (hadj : (strongProjectionGraph D K).Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeCurve L hadj.symm hq hp s = edgeCurve L hadj hp hq (1 - s) := by
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  rw [sEdgeCurve_eq_sMkRaw hL hadj.symm hq hp hs, sEdgeCurve_eq_sMkRaw hL hadj hp hq hs']
  exact Quot.sound (SRawStep.revEdge _ _ _ (by ring))

/-- Distance along an attached edge curve is `|s - t| * L`. -/
theorem StrongQuasiTreeOfSpaces.dist_edgeCurve_eq {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    {K L : ℝ} (hL : 0 ≤ L) {i j : ι} (hadj : (strongProjectionGraph D K).Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (edgeCurve L hadj hp hq s) (edgeCurve L hadj hp hq t) = |s - t| * L := by
  rw [sEdgeCurve_eq_sMkRaw hL hadj hp hq hs, sEdgeCurve_eq_sMkRaw hL hadj hp hq ht, dist_sMkRaw]
  classical simp only [sRawDist, ↓reduceIte, ← sub_mul, abs_mul, abs_of_nonneg hL]

/-- Distance from a piece point to an attached edge curve point. -/
theorem StrongQuasiTreeOfSpaces.dist_pieceIncl_edgeCurve_eq {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L) (k : ι) (r : X k) {i j : ι}
    (hadj : (strongProjectionGraph D K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (pieceIncl D π K L k r) (edgeCurve L hadj hp hq s) =
      min (dist (pieceIncl D π K L k r) (pieceIncl D π K L i p) + s * L)
        (dist (pieceIncl D π K L k r) (pieceIncl D π K L j q) + (1 - s) * L) := by
  rw [dist_sPieceIncl_eq_sPieceDist, dist_sPieceIncl_eq_sPieceDist,
    sEdgeCurve_eq_sMkRaw hL hadj hp hq hs, pieceIncl, dist_sMkRaw]
  simp only [sRawDist, sBridgeDist, sBridgeBranch, sRawAnchor, zero_add, min_self]; congr 2; ring

omit [∀ i, MetricSpace (X i)] in
/-- Every point of `StrongQuasiTreeOfSpaces D π K L` lies either in a piece or on an attached
edge curve. -/
theorem StrongQuasiTreeOfSpaces.eq_pieceIncl_or_eq_edgeCurve {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L) (z : StrongQuasiTreeOfSpaces D π K L) :
    (∃ (i : ι) (p : X i), z = pieceIncl D π K L i p) ∨
      (∃ (i j : ι) (hadj : (strongProjectionGraph D K).Adj i j)
        (p : X i) (hp : p ∈ π i j) (q : X j) (hq : q ∈ π j i)
        (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ z = edgeCurve L hadj hp hq s) := by
  obtain ⟨r, rfl⟩ := exists_sMkRaw z
  rcases r with ⟨i, p⟩ | ⟨⟨⟨⟨i, p⟩, ⟨j, q⟩⟩, hadj, hp, hq⟩, t⟩
  · exact Or.inl ⟨i, p, rfl⟩
  · rcases eq_or_lt_of_le hL with rfl | hLpos
    · refine Or.inl ⟨i, p, ?_⟩
      exact Quot.sound (SRawStep.attachSrc _ t (le_antisymm t.2.2 t.2.1))
    · have ht : (t : ℝ) / L ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg t.2.1 hL, (div_le_one hLpos).mpr t.2.2⟩
      refine Or.inr ⟨i, j, hadj, p, hp, q, hq, (t : ℝ) / L, ht, ?_⟩
      rw [sEdgeCurve_eq_sMkRaw hL hadj hp hq ht]
      exact congrArg sMkRaw (congrArg Sum.inr (Prod.ext (Subtype.ext rfl)
        (Subtype.ext (div_mul_cancel₀ (t : ℝ) hLpos.ne').symm)))

/-- Every attached edge curve is a `TauCeti.IsGeodesicSegment` of length `L`. -/
theorem StrongQuasiTreeOfSpaces.isGeodesicSegment_edgeCurve {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) {L : ℝ} (hL : 0 < L) {i j : ι}
    (hadj : (strongProjectionGraph D K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) :
    @TauCeti.IsGeodesicSegment (StrongQuasiTreeOfSpaces D π K L)
      (metricSpace hπ hconn hL).toPseudoMetricSpace
      (edgeCurve L hadj hp hq) (pieceIncl D π K L i p) (pieceIncl D π K L j q) :=
  @TauCeti.isGeodesicSegment_of_dist_le (StrongQuasiTreeOfSpaces D π K L)
    (metricSpace hπ hconn hL).toPseudoMetricSpace
    (edgeCurve L hadj hp hq) (pieceIncl D π K L i p) (pieceIncl D π K L j q)
    (edgeCurve_zero hL.le hadj hp hq) (edgeCurve_one hL.le hadj hp hq) fun s hs t ht hst ↦ by
      change dist (edgeCurve L hadj hp hq s) (edgeCurve L hadj hp hq t) ≤
        (t - s) * dist (pieceIncl D π K L i p) (pieceIncl D π K L j q)
      rw [dist_edgeCurve_eq hL.le hadj hp hq hs ht, dist_pieceIncl_eq_of_adj hL.le hadj hp hq,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- Normalized alternating piece-and-jump walk in `Metric.StrongQuasiTreeOfSpaces D π K L`. -/
inductive StrongQuasiTreeOfSpaces.WalkChain (D : ι → ι → ι → ℝ) (π : ∀ i : ι, ι → Set (X i))
    (K : ℝ) : (Σ i, X i) → (Σ i, X i) → Type _
  | single {i : ι} (p q : X i) : WalkChain D π K ⟨i, p⟩ ⟨i, q⟩
  | step {i j : ι} (p : X i) {a : X i} (ha : a ∈ π i j)
      (hadj : (strongProjectionGraph D K).Adj i j) {b : X j} (hb : b ∈ π j i)
      {v : Σ k, X k} (rest : WalkChain D π K ⟨j, b⟩ v) : WalkChain D π K ⟨i, p⟩ v

/-- Total length of a `StrongQuasiTreeOfSpaces.WalkChain`. -/
@[expose] def StrongQuasiTreeOfSpaces.WalkChain.cost {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ) {u v : Σ i, X i} : WalkChain D π K u v → ℝ
  | .single p q => dist p q
  | .step p (a := a) _ _ _ rest => dist p a + L + rest.cost L

@[simp] theorem StrongQuasiTreeOfSpaces.WalkChain.cost_single {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ) {i : ι} (p q : X i) :
    (WalkChain.single (D := D) (π := π) (K := K) p q).cost L = dist p q := rfl

@[simp] theorem StrongQuasiTreeOfSpaces.WalkChain.cost_step {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ) {i j : ι} (p : X i) {a : X i} (ha : a ∈ π i j)
    (hadj : (strongProjectionGraph D K).Adj i j) {b : X j} (hb : b ∈ π j i)
    {v : Σ k, X k} (rest : WalkChain D π K ⟨j, b⟩ v) :
    (WalkChain.step p ha hadj hb rest).cost L = dist p a + L + rest.cost L := rfl

private def StrongQuasiTreeOfSpaces.WalkChain.prependIntra {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {i : ι} (p : X i) {p' : X i} {v : Σ k, X k} :
    WalkChain D π K ⟨i, p'⟩ v → WalkChain D π K ⟨i, p⟩ v
  | .single _ q => .single p q
  | .step _ ha hadj hb rest => .step p ha hadj hb rest

private lemma StrongQuasiTreeOfSpaces.WalkChain.cost_prependIntra {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ) {i : ι} (p p' : X i) {v : Σ k, X k}
    (w : WalkChain D π K ⟨i, p'⟩ v) : (w.prependIntra p).cost L ≤ dist p p' + w.cost L := by
  cases w with
  | single _ q => exact dist_triangle p p' q
  | @step _ _ _ a _ _ _ _ _ _ => simp only [prependIntra, cost]; linarith [dist_triangle p p' a]

private def SPieceChain.toWalkChain {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {u v : Σ i, X i} : SPieceChain D π K u v → StrongQuasiTreeOfSpaces.WalkChain D π K u v
  | .refl ⟨_, p⟩ => .single p p
  | .intra p _ rest => rest.toWalkChain.prependIntra p
  | .jump hadj hp hq rest => .step _ hp hadj hq rest.toWalkChain

private lemma SPieceChain.cost_toWalkChain_le {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    {K : ℝ} (L : ℝ) {u v : Σ i, X i} (c : SPieceChain D π K u v) :
    c.toWalkChain.cost L ≤ c.cost L := by
  induction c with
  | refl u => rcases u with ⟨i, p⟩; simp [toWalkChain, cost]
  | intra p p' rest ih =>
    simp only [toWalkChain, cost]
    exact (rest.toWalkChain.cost_prependIntra L p p').trans (by linarith)
  | jump _ _ _ _ ih =>
    simp only [toWalkChain, StrongQuasiTreeOfSpaces.WalkChain.cost_step, dist_self, zero_add, cost]
    linarith

private def StrongQuasiTreeOfSpaces.WalkChain.toPieceChain {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {u v : Σ i, X i} :
    WalkChain D π K u v → SPieceChain D π K u v
  | .single p q => .intra p q (.refl _)
  | .step p ha hadj hb rest => .intra p _ (.jump hadj ha hb rest.toPieceChain)

private lemma StrongQuasiTreeOfSpaces.WalkChain.cost_toPieceChain {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ) {u v : Σ i, X i} (w : WalkChain D π K u v) :
    w.toPieceChain.cost L = w.cost L := by
  induction w with
  | single p q => simp [toPieceChain, SPieceChain.cost]
  | step _ _ _ _ _ ih => simp only [toPieceChain, SPieceChain.cost, cost_step, ih]; ring

/-- Every `StrongQuasiTreeOfSpaces.WalkChain` upper-bounds piece distance. -/
theorem StrongQuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L) {i j : ι} {p : X i} {q : X j}
    (w : WalkChain D π K ⟨i, p⟩ ⟨j, q⟩) :
    dist (pieceIncl D π K L i p) (pieceIncl D π K L j q) ≤ w.cost L := by
  rw [dist_sPieceIncl_eq_sPieceDist, ← w.cost_toPieceChain L]
  exact csInf_le (bddBelow_sPieceCostSet hL _ _) ⟨w.toPieceChain, rfl⟩

/-- Lower bound on piece distance from a uniform lower bound on all `WalkChain` costs. -/
theorem StrongQuasiTreeOfSpaces.le_dist_pieceIncl_of_walkChain {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) {L r : ℝ} {i j : ι} {p : X i} {q : X j}
    (h : ∀ w : WalkChain D π K ⟨i, p⟩ ⟨j, q⟩, r ≤ w.cost L) :
    r ≤ dist (pieceIncl D π K L i p) (pieceIncl D π K L j q) := by
  rw [dist_sPieceIncl_eq_sPieceDist]
  obtain ⟨c₀⟩ := nonempty_sPieceChain hπ hconn ⟨i, p⟩ ⟨j, q⟩
  exact le_csInf ⟨c₀.cost L, c₀, rfl⟩ fun _ ⟨c, hc⟩ ↦
    hc ▸ (h c.toWalkChain).trans (c.cost_toWalkChain_le L)

/-- Existence of a `WalkChain` of cost strictly less than any upper bound `r`. -/
theorem StrongQuasiTreeOfSpaces.exists_walkChain_cost_lt {D : ι → ι → ι → ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) {L : ℝ} {i j : ι} {p : X i} {q : X j}
    {r : ℝ} (hr : dist (pieceIncl D π K L i p) (pieceIncl D π K L j q) < r) :
    ∃ w : WalkChain D π K ⟨i, p⟩ ⟨j, q⟩, w.cost L < r := by
  rw [dist_sPieceIncl_eq_sPieceDist] at hr
  obtain ⟨c₀⟩ := nonempty_sPieceChain hπ hconn ⟨i, p⟩ ⟨j, q⟩
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ :=
    exists_lt_of_csInf_lt (s := sPieceCostSet D π K L ⟨i, p⟩ ⟨j, q⟩) ⟨c₀.cost L, c₀, rfl⟩ hr
  exact ⟨c.toWalkChain, (c.cost_toWalkChain_le L).trans_lt hc⟩

omit [∀ i, MetricSpace (X i)] in
private lemma sMkRaw_inr_eq_edgeCurve {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 < L) (e : SEdgePair D π K) (t : Icc (0 : ℝ) L) :
    sMkRaw (.inr (e, t)) =
      StrongQuasiTreeOfSpaces.edgeCurve L e.2.1 e.2.2.1 e.2.2.2 ((t : ℝ) / L) := by
  have ht : (t : ℝ) / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg t.2.1 hL.le, (div_le_one hL).mpr t.2.2⟩
  rw [sEdgeCurve_eq_sMkRaw hL.le e.2.1 e.2.2.1 e.2.2.2 ht]
  exact congrArg sMkRaw (congrArg Sum.inr (Prod.ext (Subtype.ext rfl)
    (Subtype.ext (div_mul_cancel₀ (t : ℝ) hL.ne').symm)))

private lemma exists_sGeodesic_to_rawAnchor {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (strongProjectionGraph D K).Connected) {L : ℝ} (hL : 0 < L)
    (r : SRawPoint D π K L) (a : Bool) :
    ∃ γ : ℝ → StrongQuasiTreeOfSpaces D π K L,
      @TauCeti.IsGeodesicSegment _
        (StrongQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace
        γ (sMkRaw r) (StrongQuasiTreeOfSpaces.pieceIncl D π K L
          (sRawAnchor L r a).1.1 (sRawAnchor L r a).1.2) ∧
      dist (sMkRaw r) (StrongQuasiTreeOfSpaces.pieceIncl D π K L
        (sRawAnchor L r a).1.1 (sRawAnchor L r a).1.2) = (sRawAnchor L r a).2 := by
  rcases r with ⟨i, p⟩ | ⟨e, t⟩
  · exact ⟨fun _ ↦ StrongQuasiTreeOfSpaces.pieceIncl D π K L i p,
      @TauCeti.isGeodesicSegment_const _
        (StrongQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace _,
      @dist_self _ (StrongQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace _⟩
  · have hs : (t : ℝ) / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg t.2.1 hL.le, (div_le_one hL).mpr t.2.2⟩
    have hmk := sMkRaw_inr_eq_edgeCurve hL e t
    have hseg := StrongQuasiTreeOfSpaces.isGeodesicSegment_edgeCurve hπ hconn hL e.2.1 e.2.2.1
      e.2.2.2
    cases a
    · have hsub := @TauCeti.IsGeodesicSegment.comp_lineMap _
        (StrongQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace _ _ _ hseg _ _
        hs (left_mem_Icc.mpr zero_le_one)
      rw [← hmk, StrongQuasiTreeOfSpaces.edgeCurve_zero hL.le] at hsub
      refine ⟨_, hsub, ?_⟩; dsimp only [sRawAnchor]
      rw [hmk, ← StrongQuasiTreeOfSpaces.edgeCurve_zero hL.le e.2.1 e.2.2.1 e.2.2.2,
        StrongQuasiTreeOfSpaces.dist_edgeCurve_eq hL.le e.2.1 e.2.2.1 e.2.2.2 hs
          (left_mem_Icc.mpr zero_le_one), sub_zero, abs_of_nonneg hs.1, div_mul_cancel₀ _ hL.ne']
    · have hsub := @TauCeti.IsGeodesicSegment.comp_lineMap _
        (StrongQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace _ _ _ hseg _ _
        hs (right_mem_Icc.mpr zero_le_one)
      rw [← hmk, StrongQuasiTreeOfSpaces.edgeCurve_one hL.le] at hsub
      refine ⟨_, hsub, ?_⟩; dsimp only [sRawAnchor]
      rw [hmk, ← StrongQuasiTreeOfSpaces.edgeCurve_one hL.le e.2.1 e.2.2.1 e.2.2.2,
        StrongQuasiTreeOfSpaces.dist_edgeCurve_eq hL.le e.2.1 e.2.2.1 e.2.2.2 hs
          (right_mem_Icc.mpr zero_le_one), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2),
        sub_mul, one_mul, div_mul_cancel₀ _ hL.ne']

/-- Any two points of `StrongQuasiTreeOfSpaces D π K L` either lie on a common attached edge curve
or are geodesically anchored to piece points whose distance decomposes `dist z₁ z₂` additively. -/
theorem StrongQuasiTreeOfSpaces.exists_sameEdge_or_anchor_dist_eq
    {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    {K : ℝ} (hconn : (strongProjectionGraph D K).Connected) {L : ℝ} (hL : 0 < L)
    (z₁ z₂ : StrongQuasiTreeOfSpaces D π K L) :
    (∃ (i j : ι) (hadj : (strongProjectionGraph D K).Adj i j)
        (p : X i) (hp : p ∈ π i j) (q : X j) (hq : q ∈ π j i)
        (s t : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
        z₁ = edgeCurve L hadj hp hq s ∧ z₂ = edgeCurve L hadj hp hq t) ∨
    (∃ (i₁ : ι) (p₁ : X i₁) (i₂ : ι) (p₂ : X i₂)
        (γ₁ γ₂ : ℝ → StrongQuasiTreeOfSpaces D π K L),
        @TauCeti.IsGeodesicSegment _ (metricSpace hπ hconn hL).toPseudoMetricSpace
          γ₁ z₁ (pieceIncl D π K L i₁ p₁) ∧
        @TauCeti.IsGeodesicSegment _ (metricSpace hπ hconn hL).toPseudoMetricSpace
          γ₂ (pieceIncl D π K L i₂ p₂) z₂ ∧
        dist z₁ z₂ = dist z₁ (pieceIncl D π K L i₁ p₁) +
          dist (pieceIncl D π K L i₁ p₁) (pieceIncl D π K L i₂ p₂) +
          dist (pieceIncl D π K L i₂ p₂) z₂) := by
  obtain ⟨r₁, rfl⟩ := exists_sMkRaw z₁; obtain ⟨r₂, rfl⟩ := exists_sMkRaw z₂
  by_cases hsame : SSameUndirEdge r₁ r₂
  · left
    rcases r₁ with _ | ⟨e₁, t₁⟩ <;> rcases r₂ with _ | ⟨e₂, t₂⟩ <;> try exact False.elim hsame
    have ht₁ : (t₁ : ℝ) / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg t₁.2.1 hL.le, (div_le_one hL).mpr t₁.2.2⟩
    have ht₂ : (t₂ : ℝ) / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg t₂.2.1 hL.le, (div_le_one hL).mpr t₂.2.2⟩
    rcases hsame with rfl | rfl
    · exact ⟨e₁.1.1.1, e₁.1.2.1, e₁.2.1, e₁.1.1.2, e₁.2.2.1, e₁.1.2.2, e₁.2.2.2,
        (t₁ : ℝ) / L, (t₂ : ℝ) / L, ht₁, ht₂,
        sMkRaw_inr_eq_edgeCurve hL e₁ t₁, sMkRaw_inr_eq_edgeCurve hL e₁ t₂⟩
    · refine ⟨e₂.1.1.1, e₂.1.2.1, e₂.2.1, e₂.1.1.2, e₂.2.2.1, e₂.1.2.2, e₂.2.2.2,
        1 - (t₁ : ℝ) / L, (t₂ : ℝ) / L, ⟨sub_nonneg.mpr ht₁.2, sub_le_self _ ht₁.1⟩, ht₂, ?_,
        sMkRaw_inr_eq_edgeCurve hL e₂ t₂⟩
      rw [sMkRaw_inr_eq_edgeCurve hL e₂.rev t₁]
      exact edgeCurve_symm hL.le e₂.2.1 e₂.2.2.1 e₂.2.2.2 ht₁
  · right
    obtain ⟨a, b, hab⟩ := exists_branch_eq_sBridgeDist (D := D) (π := π) (K := K) (L := L) r₁ r₂
    obtain ⟨γ₁, hγ₁, hd₁⟩ := exists_sGeodesic_to_rawAnchor hπ hconn hL r₁ a
    obtain ⟨γ₂, hγ₂, hd₂⟩ := exists_sGeodesic_to_rawAnchor hπ hconn hL r₂ b
    refine ⟨(sRawAnchor L r₁ a).1.1, (sRawAnchor L r₁ a).1.2,
      (sRawAnchor L r₂ b).1.1, (sRawAnchor L r₂ b).1.2, γ₁, fun t ↦ γ₂ (1 - t), hγ₁,
      @TauCeti.IsGeodesicSegment.reverse _ (metricSpace hπ hconn hL).toPseudoMetricSpace _ _ _ hγ₂,
      ?_⟩
    have hd₂' : dist (pieceIncl D π K L (sRawAnchor L r₂ b).1.1 (sRawAnchor L r₂ b).1.2)
        (sMkRaw r₂) = (sRawAnchor L r₂ b).2 := by
      rw [@dist_comm _ (metricSpace hπ hconn hL).toPseudoMetricSpace]; exact hd₂
    rw [dist_sMkRaw, sRawDist_eq_sBridgeDist_of_not_same hsame, hab, sBridgeBranch,
      ← dist_sPieceIncl_eq_sPieceDist, hd₁, hd₂']

end StrongQuasiTreeOfSpaces

end Metric

end
