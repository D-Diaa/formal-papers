module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBBF.QuasiTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionLowerBound

/-!
# Strong Quasi-Tree Distance Formula Lower Bounds

For any singleton-valued Bestvina–Bromberg–Fujiwara projection system `Metric.IsBBFProjection θ π`
on metric spaces `(X i)_{i : ι}` with strong modified projection distance `D := bbfModDist θ π`,
this module proves single-piece and summed distance-formula lower bounds on
`Metric.StrongQuasiTreeOfSpaces D π K L` when `50 * θ ≤ K` and `K + 4 * θ ≤ L`.

## Main declarations

- `Metric.StrongQuasiTreeOfSpaces.dist_projPoint_le_dist_pieceIncl`: `1`-Lipschitz single-piece
  projection lower bound on `StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L` for `K + 4 * θ ≤ L`.
- `Metric.StrongQuasiTreeOfSpaces.sum_bbfDist_le_four_mul_dist`: summed distance-formula lower bound
  `∑ y ∈ bbfInterval π (K + 8 * θ) x z, bbfDist π y x z ≤ 4 * dist (pieceIncl x p) (pieceIncl z q)`
  for `5 * θ ≤ K` and `K + 4 * θ ≤ L`.
-/

@[expose] public section

open Set

namespace Metric

section StrongSingletonLowerBounds

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

private lemma diam_singleton_union_singleton' {M : Type*} [PseudoMetricSpace M] (a b : M) :
    Metric.diam ({a} ∪ {b} : Set M) = dist a b := by
  refine le_antisymm ?_ (Metric.dist_le_diam_of_mem
    ((Bornology.isBounded_singleton (x := a)).union (Bornology.isBounded_singleton (x := b)))
    (Or.inl rfl) (Or.inr rfl))
  refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [dist_nonneg]
  · exact le_rfl
  · rw [dist_comm]
  · simp [dist_nonneg]

private lemma sBbfDist_eq_dist_of_singleton {π : ∀ i : ι, ι → Set (X i)}
    (p_proj : ∀ i : ι, ι → X i) (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    {y x z : ι} (hxy : x ≠ y) (hzy : z ≠ y) :
    bbfDist π y x z = dist (p_proj y x) (p_proj y z) := by
  rw [bbfDist_def, hπ_eq hxy.symm, hπ_eq hzy.symm, diam_singleton_union_singleton']

private lemma sBbfLt_props {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    {x z w y : ι} (hw : w ∈ bbfInterval π (3 * θ) x z) (hy : y ∈ bbfInterval π (3 * θ) x z)
    (hlt : bbfLt π θ x w y) :
    bbfDist π y x w ≤ θ ∧ 2 * θ < bbfDist π y w z ∧
      bbfDist π w y z ≤ θ ∧ 2 * θ < bbfDist π w x y := by
  have hwy : w ≠ y := hlt.1
  have h1 : bbfDist π y x w ≤ θ := by
    rw [bbfDist_comm π y x w]
    exact hBBF.behrstock_of_gt hwy.symm hw.2.1 hy.2.1 (bbfDist_comm π w x y ▸ hlt.2)
  have h2 : 2 * θ < bbfDist π y w z := by
    have htri := hBBF.bbfDist_le_add hy.2.1.symm hwy hy.2.2.1.symm; linarith [hy.2.2.2]
  have h3 : bbfDist π w y z ≤ θ :=
    hBBF.behrstock_of_gt hwy hy.2.2.1 hw.2.2.1 (by linarith [hBBF.theta_pos])
  have h4 : 2 * θ < bbfDist π w x y := by
    have htri := hBBF.bbfDist_le_add hw.2.1.symm hwy.symm hw.2.2.1.symm; linarith [hw.2.2.2]
  exact ⟨h1, h2, h3, h4⟩

private lemma sBbfLt_total {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    {x z w y : ι} (hw : w ∈ bbfInterval π (3 * θ) x z) (hy : y ∈ bbfInterval π (3 * θ) x z)
    (hwy : w ≠ y) : bbfLt π θ x w y ∨ bbfLt π θ x y w := by
  by_cases h : θ < bbfDist π w x y
  · exact Or.inl ⟨hwy, h⟩
  · right
    have htri_w := hBBF.bbfDist_le_add hw.2.1.symm hwy.symm hw.2.2.1.symm
    have hwyz : θ < bbfDist π w y z := by linarith [hw.2.2.2, hBBF.theta_pos]
    have hywz : bbfDist π y w z ≤ θ := by
      rw [bbfDist_comm π y w z]
      exact (bbfDist_comm π y z w) ▸ hBBF.behrstock_of_gt hwy.symm hw.2.2.1 hy.2.2.1 hwyz
    have htri_y := hBBF.bbfDist_le_add hy.2.1.symm hwy hy.2.2.1.symm
    exact ⟨hwy.symm, by linarith [hy.2.2.2, hBBF.theta_pos]⟩

/-- Single-piece projection lower bound on `StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L`: when
`K + 4 * θ ≤ L` and `0 ≤ L`, `⟨i, p⟩ ↦ projPoint p_proj y ⟨i, p⟩` is `1`-Lipschitz. -/
theorem StrongQuasiTreeOfSpaces.dist_projPoint_le_dist_pieceIncl {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π) (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    {K L : ℝ} (hK_le_L : K + 4 * θ ≤ L) (hL_nn : 0 ≤ L)
    (hconn : (strongProjectionGraph (bbfModDist θ π) K).Connected)
    (y i j : ι) (p : X i) (q : X j) :
    dist (projPoint p_proj y ⟨i, p⟩) (projPoint p_proj y ⟨j, q⟩) ≤
      dist (pieceIncl (bbfModDist θ π) π K L i p) (pieceIncl (bbfModDist θ π) π K L j q) := by
  have hD := hBBF.isStrongBBFDist_bbfModDist
  refine le_dist_pieceIncl_of_triangle hBBF.nonempty_proj hconn
    (f := fun u v ↦ dist (projPoint p_proj y u) (projPoint p_proj y v))
    (fun u ↦ by simp) (fun u v w ↦ dist_triangle _ _ _) (fun k r r' ↦ ?_)
    (fun k l hadj r hr s hs ↦ ?_) i j p q
  · by_cases hk : k = y
    · subst hk; simp
    · simp [hk, dist_nonneg]
  · have hkl : k ≠ l := hadj.1
    have hr' : r = p_proj k l := by simpa [hπ_eq hkl] using hr
    have hs' : s = p_proj l k := by simpa [hπ_eq hkl.symm] using hs
    subst hr'; subst hs'
    by_cases hky : k = y
    · subst hky; simp [hkl.symm, hL_nn]
    · by_cases hly : l = y
      · subst hly; simp [hky, hL_nn]
      · simp only [projPoint_ne p_proj hky, projPoint_ne p_proj hly]
        rw [← sBbfDist_eq_dist_of_singleton p_proj hπ_eq hky hly]
        have hmod := (hD.strongProjectionGraph_adj_iff.mp hadj).2 y (Ne.symm hky) (Ne.symm hly)
        linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist hky hly]

private def sWalkLen {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, StrongQuasiTreeOfSpaces.WalkChain D π K u v → ℕ
  | _, _, .single _ _ => 0
  | _, _, .step _ _ _ _ rest => sWalkLen rest + 1

private def sWalkPiece {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, StrongQuasiTreeOfSpaces.WalkChain D π K u v → ℕ → ι
  | _, _, .single (i := i) _ _, _ => i
  | _, _, .step (i := i) _ _ _ _ _, 0 => i
  | _, _, .step _ _ _ _ rest, r + 1 => sWalkPiece rest r

private def sWalkIntra {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, StrongQuasiTreeOfSpaces.WalkChain D π K u v → ℕ → ℝ
  | _, _, .single p q, 0 => dist p q
  | _, _, .single _ _, _ + 1 => 0
  | _, _, .step p (a := a) _ _ _ _, 0 => dist p a
  | _, _, .step _ _ _ _ rest, r + 1 => sWalkIntra rest r

private def sWalkEntry {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, StrongQuasiTreeOfSpaces.WalkChain D π K u v → ℕ → Σ i, X i
  | _, _, .single (i := i) p _, _ => ⟨i, p⟩
  | _, _, .step (i := i) p _ _ _ _, 0 => ⟨i, p⟩
  | _, _, .step _ _ _ _ rest, r + 1 => sWalkEntry rest r

private def sWalkExit {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, StrongQuasiTreeOfSpaces.WalkChain D π K u v → ℕ → Σ i, X i
  | _, _, .single (i := i) _ q, _ => ⟨i, q⟩
  | _, _, .step (i := i) _ (a := a) _ _ _ _, 0 => ⟨i, a⟩
  | _, _, .step _ _ _ _ rest, r + 1 => sWalkExit rest r

omit [∀ i, MetricSpace (X i)] in
private lemma sWalkPiece_zero {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {u v : Σ i, X i} (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v) : sWalkPiece w 0 = u.1 := by
  cases w <;> rfl

omit [∀ i, MetricSpace (X i)] in
private lemma sWalkPiece_len {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {u v : Σ i, X i} (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v) :
    sWalkPiece w (sWalkLen w) = v.1 := by
  induction w with
  | single _ _ => rfl
  | step _ _ _ _ _ ih => exact ih

private lemma sWalkIntra_nonneg {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {u v : Σ i, X i} (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v) (r : ℕ) :
    0 ≤ sWalkIntra w r := by
  induction w generalizing r with
  | single p q => cases r <;> simp [sWalkIntra, dist_nonneg]
  | step p _ _ _ _ ih => cases r <;> [exact dist_nonneg; exact ih _]

private lemma sWalkCost_eq_sum {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ)
    {u v : Σ i, X i} (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v) :
    w.cost L = (sWalkLen w : ℝ) * L + ∑ r ∈ Finset.range (sWalkLen w + 1), sWalkIntra w r := by
  induction w with
  | single p q => simp [sWalkLen, sWalkIntra]
  | step p ha hadj hb rest ih =>
    simp only [StrongQuasiTreeOfSpaces.WalkChain.cost_step, sWalkLen, ih, Nat.cast_add,
      Nat.cast_one]
    rw [Finset.sum_range_succ' (fun r ↦ sWalkIntra (.step p ha hadj hb rest) r)]
    simp only [sWalkIntra]; ring

omit [∀ i, MetricSpace (X i)] in
private lemma sWalkPiece_adj {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {u v : Σ i, X i} (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v) {r : ℕ}
    (hr : r < sWalkLen w) :
    (strongProjectionGraph D K).Adj (sWalkPiece w r) (sWalkPiece w (r + 1)) := by
  induction w generalizing r with
  | single _ _ => simp [sWalkLen] at hr
  | @step _ _ _ _ _ hadj _ _ _ _ ih =>
    cases r with
    | zero => simpa [sWalkPiece, sWalkPiece_zero] using hadj
    | succ _ => exact ih (Nat.succ_lt_succ_iff.mp hr)

omit [∀ i, MetricSpace (X i)] in
private lemma sWalkEntry_fst {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {u v : Σ i, X i} (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v) (r : ℕ) :
    (sWalkEntry w r).1 = sWalkPiece w r := by
  induction w generalizing r with
  | single _ _ => rfl
  | step _ _ _ _ _ ih => cases r <;> [rfl; exact ih _]

omit [∀ i, MetricSpace (X i)] in
private lemma sWalkExit_fst {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {u v : Σ i, X i} (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v) (r : ℕ) :
    (sWalkExit w r).1 = sWalkPiece w r := by
  induction w generalizing r with
  | single _ _ => rfl
  | step _ _ _ _ _ ih => cases r <;> [rfl; exact ih _]

private lemma sProjPoint_intra_step {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    (p_proj : ∀ i : ι, ι → X i) (y : ι) {u v : Σ i, X i}
    (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v) {r : ℕ} (hr : r ≤ sWalkLen w) :
    dist (projPoint p_proj y (sWalkEntry w r)) (projPoint p_proj y (sWalkExit w r)) ≤
      sWalkIntra w r := by
  induction w generalizing r with
  | @single i p q =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr; subst hr0
    by_cases hi : i = y <;> [subst hi; skip] <;> simp [sWalkEntry, sWalkExit, sWalkIntra, *]
  | @step i _ _ _ _ _ _ _ _ _ ih =>
    cases r with
    | zero =>
      by_cases hi : i = y <;> [subst hi; skip] <;> simp [sWalkEntry, sWalkExit, sWalkIntra, *]
    | succ _ => exact ih (Nat.le_of_succ_le_succ hr)

private lemma sProjPoint_jump_step {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) {K L : ℝ} (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    (hK_le_L : K + 4 * θ ≤ L) (hL_nn : 0 ≤ L) (y : ι) {u v : Σ i, X i}
    (w : StrongQuasiTreeOfSpaces.WalkChain (bbfModDist θ π) π K u v) {r : ℕ} (hr : r < sWalkLen w) :
    dist (projPoint p_proj y (sWalkExit w r)) (projPoint p_proj y (sWalkEntry w (r + 1))) ≤ L := by
  have hD := hBBF.isStrongBBFDist_bbfModDist
  induction w generalizing r with
  | single _ _ => simp [sWalkLen] at hr
  | @step i j p a ha hadj b hb v rest ih =>
    cases r with
    | zero =>
      have hij : i ≠ j := hadj.1
      have ha' : a = p_proj i j := by simpa [hπ_eq hij] using ha
      have hb' : b = p_proj j i := by simpa [hπ_eq hij.symm] using hb
      have hentry : sWalkEntry rest 0 = ⟨j, b⟩ := by cases rest <;> rfl
      simp only [sWalkExit, sWalkEntry, hentry, ha', hb']
      by_cases hiy : i = y
      · subst hiy; simp [hij.symm, hL_nn]
      · by_cases hjy : j = y
        · subst hjy; simp [hiy, hL_nn]
        · simp only [projPoint_ne p_proj hiy, projPoint_ne p_proj hjy]
          rw [← sBbfDist_eq_dist_of_singleton p_proj hπ_eq hiy hjy]
          have hmod := (hD.strongProjectionGraph_adj_iff.mp hadj).2 y (Ne.symm hiy) (Ne.symm hjy)
          linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist hiy hjy]
    | succ _ => exact ih (Nat.succ_lt_succ_iff.mp hr)

private lemma dist_sProjPoint_subchain_le {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) {K L : ℝ} (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    (hK_le_L : K + 4 * θ ≤ L) (hL_nn : 0 ≤ L) (y : ι) {u v : Σ i, X i}
    (w : StrongQuasiTreeOfSpaces.WalkChain (bbfModDist θ π) π K u v) {s t : ℕ}
    (hst : s < t) (ht : t ≤ sWalkLen w) :
    dist (projPoint p_proj y (sWalkExit w s)) (projPoint p_proj y (sWalkEntry w t)) ≤
      ((t - s : ℕ) : ℝ) * L + ∑ r ∈ Finset.Ioo s t, sWalkIntra w r := by
  obtain ⟨k, rfl⟩ : ∃ k, t = s + (k + 1) := ⟨t - s - 1, by omega⟩
  induction k with
  | zero =>
    have h1 := sProjPoint_jump_step hBBF p_proj hπ_eq hK_le_L hL_nn y w (r := s) (by omega)
    have hIoo : Finset.Ioo s (s + 1) = ∅ := by
      ext r; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    simpa [Nat.add_sub_cancel_left, hIoo] using h1
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hintra := sProjPoint_intra_step p_proj y w (r := s + (k + 1)) (by omega)
    have hjump :=
      sProjPoint_jump_step hBBF p_proj hπ_eq hK_le_L hL_nn y w (r := s + (k + 1)) (by omega)
    have hadd : s + (k + 1) + 1 = s + (k + 1 + 1) := by omega
    rw [hadd] at hjump
    have htri := dist_triangle4
      (projPoint p_proj y (sWalkExit w s))
      (projPoint p_proj y (sWalkEntry w (s + (k + 1))))
      (projPoint p_proj y (sWalkExit w (s + (k + 1))))
      (projPoint p_proj y (sWalkEntry w (s + (k + 1 + 1))))
    have hIoo : Finset.Ioo s (s + (k + 1 + 1)) =
        insert (s + (k + 1)) (Finset.Ioo s (s + (k + 1))) := by
      ext r; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnotMem : s + (k + 1) ∉ Finset.Ioo s (s + (k + 1)) := by simp
    rw [hIoo, Finset.sum_insert hnotMem]
    have hsub1 : ((s + (k + 1 + 1) - s : ℕ) : ℝ) = ((s + (k + 1) - s : ℕ) : ℝ) + 1 := by
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; push_cast; ring
    rw [hsub1]; linarith

private lemma sBbfDist_walkPiece_le_subcost {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) {K L : ℝ} (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    (hK_le_L : K + 4 * θ ≤ L) (hL_nn : 0 ≤ L) (y : ι) {u v : Σ i, X i}
    (w : StrongQuasiTreeOfSpaces.WalkChain (bbfModDist θ π) π K u v) {s t : ℕ}
    (hst : s < t) (ht : t ≤ sWalkLen w)
    (hs_ne : sWalkPiece w s ≠ y) (ht_ne : sWalkPiece w t ≠ y) :
    bbfDist π y (sWalkPiece w s) (sWalkPiece w t) ≤
      ((t - s : ℕ) : ℝ) * L + ∑ r ∈ Finset.Ioo s t, sWalkIntra w r := by
  have h1 := dist_sProjPoint_subchain_le hBBF p_proj hπ_eq hK_le_L hL_nn y w hst ht
  have hs' : projPoint p_proj y (sWalkExit w s) = p_proj y (sWalkPiece w s) := by
    have hfst : (sWalkExit w s).1 = sWalkPiece w s := sWalkExit_fst w s
    rcases heq : sWalkExit w s with ⟨i, a⟩
    have hi : i = sWalkPiece w s := by rw [← hfst, heq]
    subst hi; exact projPoint_ne p_proj hs_ne a
  have ht' : projPoint p_proj y (sWalkEntry w t) = p_proj y (sWalkPiece w t) := by
    have hfst : (sWalkEntry w t).1 = sWalkPiece w t := sWalkEntry_fst w t
    rcases heq : sWalkEntry w t with ⟨i, a⟩
    have hi : i = sWalkPiece w t := by rw [← hfst, heq]
    subst hi; exact projPoint_ne p_proj ht_ne a
  rw [hs', ht', ← sBbfDist_eq_dist_of_singleton p_proj hπ_eq hs_ne ht_ne] at h1
  exact h1

/-- Strong quasi-tree distance-formula sum lower bound for singleton-valued BBF projections: when
`5 * θ ≤ K` and `K + 4 * θ ≤ L`, the sum of `bbfDist π y x z` over
`y ∈ bbfInterval π (K + 8 * θ) x z` is bounded above by
`4 * dist (pieceIncl (bbfModDist θ π) π K L x p) (pieceIncl (bbfModDist θ π) π K L z q)`. -/
theorem StrongQuasiTreeOfSpaces.sum_bbfDist_le_four_mul_dist {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π) (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    {K L : ℝ} (hK : 5 * θ ≤ K) (hK_le_L : K + 4 * θ ≤ L)
    (hconn : (strongProjectionGraph (bbfModDist θ π) K).Connected)
    (x z : ι) (p : X x) (q : X z) :
    ∑ y ∈ (hBBF.finite_bbfInterval (by linarith [hBBF.theta_pos] : θ ≤ K + 8 * θ)
        x z).toFinset, bbfDist π y x z ≤
      4 * dist (pieceIncl (bbfModDist θ π) π K L x p) (pieceIncl (bbfModDist θ π) π K L z q) := by
  classical
  have hθ : 0 < θ := hBBF.theta_pos
  have hD := hBBF.isStrongBBFDist_bbfModDist
  have hL_nn : 0 ≤ L := by linarith
  let F : Finset ι := (hBBF.finite_bbfInterval (by linarith : θ ≤ K + 8 * θ) x z).toFinset
  have hmemF (y : ι) : y ∈ F ↔ y ∈ bbfInterval π (K + 8 * θ) x z := by simp [F]
  have hF_sub_3 (y : ι) (hy : y ∈ F) : y ∈ bbfInterval π (3 * θ) x z := by
    have hy' := (hmemF y).mp hy
    exact ⟨hy'.1, hy'.2.1, hy'.2.2.1, by linarith [hy'.2.2.2]⟩
  suffices hwalk : ∀ w : WalkChain (bbfModDist θ π) π K ⟨x, p⟩ ⟨z, q⟩,
      (∑ y ∈ F, bbfDist π y x z) / 4 ≤ w.cost L by
    have hle := le_dist_pieceIncl_of_walkChain hBBF.nonempty_proj hconn hwalk
    linarith
  intro w
  let S (y : ι) : Finset ℕ :=
    (Finset.range (sWalkLen w + 1)).filter
      fun r ↦ sWalkPiece w r ≠ y ∧ bbfDist π y x (sWalkPiece w r) ≤ 2 * θ
  have hSne (y : ι) (hy : y ∈ F) : (S y).Nonempty := by
    have hy' := (hmemF y).mp hy
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_, ?_⟩⟩
    · rw [sWalkPiece_zero]; exact hy'.2.1.symm
    · rw [sWalkPiece_zero]; linarith [hBBF.bbfDist_self_le hy'.2.1.symm]
  let sIdx (y : ι) : ℕ := if hy : y ∈ F then (S y).max' (hSne y hy) else 0
  have hs_mem (y : ι) (hy : y ∈ F) : sIdx y ∈ S y := by
    simp only [sIdx, hy, ↓reduceDIte]; exact Finset.max'_mem _ _
  have hs_le_len (y : ι) (hy : y ∈ F) : sIdx y ≤ sWalkLen w :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hs_mem y hy)).1)
  have hs_ne (y : ι) (hy : y ∈ F) : sWalkPiece w (sIdx y) ≠ y :=
    (Finset.mem_filter.mp (hs_mem y hy)).2.1
  have hs_dist (y : ι) (hy : y ∈ F) : bbfDist π y x (sWalkPiece w (sIdx y)) ≤ 2 * θ :=
    (Finset.mem_filter.mp (hs_mem y hy)).2.2
  have hs_max (y : ι) (hy : y ∈ F) {r : ℕ} (hr : r ≤ sWalkLen w)
      (hr_ne : sWalkPiece w r ≠ y) (hr_d : bbfDist π y x (sWalkPiece w r) ≤ 2 * θ) :
      r ≤ sIdx y := by
    simp only [sIdx, hy, ↓reduceDIte]
    exact Finset.le_max' (S y) r
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hr_ne, hr_d⟩)
  have hs_lt_len (y : ι) (hy : y ∈ F) : sIdx y < sWalkLen w := by
    have hy' := (hmemF y).mp hy
    refine lt_of_le_of_ne (hs_le_len y hy) fun heq ↦ ?_
    have hd := hs_dist y hy
    rw [heq, sWalkPiece_len] at hd; linarith [hy'.2.2.2]
  let T (y : ι) : Finset ℕ :=
    (Finset.range (sWalkLen w + 1)).filter
      fun r ↦ sIdx y < r ∧ sWalkPiece w r ≠ y ∧ bbfDist π y (sWalkPiece w r) z ≤ 2 * θ
  have hTne (y : ι) (hy : y ∈ F) : (T y).Nonempty := by
    have hy' := (hmemF y).mp hy
    refine ⟨sWalkLen w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      hs_lt_len y hy, ?_, ?_⟩⟩
    · rw [sWalkPiece_len]; exact hy'.2.2.1.symm
    · rw [sWalkPiece_len]; linarith [hBBF.bbfDist_self_le hy'.2.2.1.symm]
  let tIdx (y : ι) : ℕ := if hy : y ∈ F then (T y).min' (hTne y hy) else 0
  have ht_mem (y : ι) (hy : y ∈ F) : tIdx y ∈ T y := by
    simp only [tIdx, hy, ↓reduceDIte]; exact Finset.min'_mem _ _
  have ht_le_len (y : ι) (hy : y ∈ F) : tIdx y ≤ sWalkLen w :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (ht_mem y hy)).1)
  have hs_lt_t (y : ι) (hy : y ∈ F) : sIdx y < tIdx y :=
    (Finset.mem_filter.mp (ht_mem y hy)).2.1
  have ht_ne (y : ι) (hy : y ∈ F) : sWalkPiece w (tIdx y) ≠ y :=
    (Finset.mem_filter.mp (ht_mem y hy)).2.2.1
  have ht_dist (y : ι) (hy : y ∈ F) : bbfDist π y (sWalkPiece w (tIdx y)) z ≤ 2 * θ :=
    (Finset.mem_filter.mp (ht_mem y hy)).2.2.2
  have ht_min (y : ι) (hy : y ∈ F) {r : ℕ} (hr : r ≤ sWalkLen w) (hsr : sIdx y < r)
      (hr_ne : sWalkPiece w r ≠ y) (hr_d : bbfDist π y (sWalkPiece w r) z ≤ 2 * θ) :
      tIdx y ≤ r := by
    simp only [tIdx, hy, ↓reduceDIte]
    exact Finset.min'_le (T y) r
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hsr, hr_ne, hr_d⟩)
  have hs2_le_t (y : ι) (hy : y ∈ F) : sIdx y + 2 ≤ tIdx y := by
    have hy' := (hmemF y).mp hy
    by_contra! hlt
    have heq : tIdx y = sIdx y + 1 := by have := hs_lt_t y hy; omega
    have hadj := sWalkPiece_adj w (r := sIdx y) (hs_lt_len y hy)
    have hstep : bbfDist π y (sWalkPiece w (sIdx y)) (sWalkPiece w (tIdx y)) ≤ K + 4 * θ := by
      have ht_ne' : sWalkPiece w (sIdx y + 1) ≠ y := heq ▸ ht_ne y hy
      have hmod := (hD.strongProjectionGraph_adj_iff.mp hadj).2 y
        (Ne.symm (hs_ne y hy)) (Ne.symm ht_ne')
      rw [heq]
      linarith [hBBF.bbfDist_sub_four_theta_le_bbfModDist (hs_ne y hy) ht_ne']
    have htri1 := hBBF.bbfDist_le_add hy'.2.1.symm (hs_ne y hy) hy'.2.2.1.symm
    have htri2 := hBBF.bbfDist_le_add (hs_ne y hy) (ht_ne y hy) hy'.2.2.1.symm
    linarith [hs_dist y hy, ht_dist y hy, hy'.2.2.2]
  have hord (y₁ y₂ : ι) (hy₁ : y₁ ∈ F) (hy₂ : y₂ ∈ F)
      (hlt : bbfLt π θ x y₁ y₂) : tIdx y₁ - 1 ≤ sIdx y₂ := by
    have hy₁3 := hF_sub_3 y₁ hy₁
    have hy₂3 := hF_sub_3 y₂ hy₂
    have hp := sBbfLt_props hBBF hy₁3 hy₂3 hlt
    let r : ℕ := tIdx y₁ - 1
    have hsr : sIdx y₁ < r := by have := hs2_le_t y₁ hy₁; omega
    have hrt : r < tIdx y₁ := by have := hs2_le_t y₁ hy₁; omega
    have hr_le : r ≤ sWalkLen w := le_trans hrt.le (ht_le_len y₁ hy₁)
    let u : ι := sWalkPiece w r
    by_cases huy₁ : u = y₁
    · refine hs_max y₂ hy₂ hr_le ?_ ?_
      · change u ≠ y₂; rw [huy₁]; exact hlt.1
      · change bbfDist π y₂ x u ≤ 2 * θ; rw [huy₁]; linarith [hp.1]
    · have hu_gt_z : 2 * θ < bbfDist π y₁ u z := by
        by_contra! hle; exact hrt.not_ge (ht_min y₁ hy₁ hr_le hsr huy₁ hle)
      have huy₂ : u ≠ y₂ := by rintro rfl; linarith [hp.2.2.1]
      have hy₁_uy₂ : θ < bbfDist π y₁ u y₂ := by
        have htri := hBBF.bbfDist_le_add huy₁ hlt.1.symm hy₁3.2.2.1.symm; linarith [hp.2.2.1]
      have hy₂_y₁u : bbfDist π y₂ y₁ u ≤ θ :=
        hBBF.behrstock_of_gt hlt.1.symm (Ne.symm huy₁) (Ne.symm huy₂)
          (bbfDist_comm π y₁ u y₂ ▸ hy₁_uy₂)
      have hy₂_xu : bbfDist π y₂ x u ≤ 2 * θ := by
        have htri := hBBF.bbfDist_le_add hy₂3.2.1.symm hlt.1 huy₂; linarith [hp.1]
      exact hs_max y₂ hy₂ hr_le huy₂ hy₂_xu
  have hdisj : Set.PairwiseDisjoint (F : Set ι) fun y ↦ Finset.Ioo (sIdx y) (tIdx y) := by
    intro y₁ hy₁ y₂ hy₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro r hr₁ hr₂; simp only [Finset.mem_Ioo] at hr₁ hr₂
    rcases sBbfLt_total hBBF (hF_sub_3 y₁ hy₁) (hF_sub_3 y₂ hy₂) hne with hlt | hlt
    · have := hord y₁ y₂ hy₁ hy₂ hlt; omega
    · have := hord y₂ y₁ hy₂ hy₁ hlt; omega
  have hterm (y : ι) (hy : y ∈ F) :
      bbfDist π y x z / 4 ≤
        ((Finset.Ioo (sIdx y) (tIdx y)).card : ℝ) * L +
          ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), sWalkIntra w r := by
    have hy' := (hmemF y).mp hy
    have hsub := sBbfDist_walkPiece_le_subcost hBBF p_proj hπ_eq hK_le_L hL_nn y w
      (hs_lt_t y hy) (ht_le_len y hy) (hs_ne y hy) (ht_ne y hy)
    have htri1 := hBBF.bbfDist_le_add hy'.2.1.symm (hs_ne y hy) hy'.2.2.1.symm
    have htri2 := hBBF.bbfDist_le_add (hs_ne y hy) (ht_ne y hy) hy'.2.2.1.symm
    have hgap : bbfDist π y x z - 4 * θ ≤
        ((tIdx y - sIdx y : ℕ) : ℝ) * L +
          ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), sWalkIntra w r := by
      linarith [hs_dist y hy, ht_dist y hy]
    have hhalf : bbfDist π y x z / 2 ≤ bbfDist π y x z - 4 * θ := by linarith [hy'.2.2.2]
    have hcard : (Finset.Ioo (sIdx y) (tIdx y)).card = tIdx y - 1 - sIdx y := by
      rw [Nat.card_Ioo]; omega
    have hts_le : tIdx y - sIdx y ≤ 2 * (Finset.Ioo (sIdx y) (tIdx y)).card := by
      rw [hcard]; have := hs2_le_t y hy; omega
    have hts_leR :
        ((tIdx y - sIdx y : ℕ) : ℝ) ≤ 2 * ((Finset.Ioo (sIdx y) (tIdx y)).card : ℝ) := by
      exact_mod_cast hts_le
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), sWalkIntra w r :=
      Finset.sum_nonneg fun r _ ↦ sWalkIntra_nonneg w r
    nlinarith
  have hsum_step : (∑ y ∈ F, bbfDist π y x z) / 4 ≤
      (∑ y ∈ F, ((Finset.Ioo (sIdx y) (tIdx y)).card : ℝ) * L) +
        ∑ y ∈ F, ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), sWalkIntra w r := by
    simp_rw [div_eq_mul_inv] at hterm ⊢
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y hy ↦ hterm y hy
  have hbi_sub_len :
      F.biUnion (fun y ↦ Finset.Ioo (sIdx y) (tIdx y)) ⊆ Finset.range (sWalkLen w) := by
    intro r hr
    obtain ⟨y, hy, hry⟩ := Finset.mem_biUnion.mp hr
    rw [Finset.mem_Ioo] at hry
    exact Finset.mem_range.mpr (lt_of_lt_of_le hry.2 (ht_le_len y hy))
  have hbi_sub_succ : F.biUnion (fun y ↦ Finset.Ioo (sIdx y) (tIdx y)) ⊆
      Finset.range (sWalkLen w + 1) :=
    hbi_sub_len.trans (Finset.range_mono (Nat.le_succ _))
  have hcard_sum : ∑ y ∈ F, (Finset.Ioo (sIdx y) (tIdx y)).card ≤ sWalkLen w := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card hbi_sub_len).trans_eq (Finset.card_range _)
  have hcard_sumR : (∑ y ∈ F, ((Finset.Ioo (sIdx y) (tIdx y)).card : ℝ) * L) ≤
      (sWalkLen w : ℝ) * L := by
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sum) hL_nn
  have hintra_sum : (∑ y ∈ F, ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), sWalkIntra w r) ≤
      ∑ r ∈ Finset.range (sWalkLen w + 1), sWalkIntra w r := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub_succ fun r _ _ ↦ sWalkIntra_nonneg w r
  rw [sWalkCost_eq_sum L w]
  linarith

end StrongSingletonLowerBounds

end Metric
