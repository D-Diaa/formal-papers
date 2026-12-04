module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.CurveGraph

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Masur–Minsky Truncated Subsurface Projection Distance Sums

Masur–Minsky truncated subsurface projection distance sums on Bestvina–Bromberg–Fujiwara
projection systems, together with concrete evaluation witnesses and the closed-surface curve-graph
hyperbolicity summary bridge, proved under standard Lean axioms (plus one explicit
`@[megatheorem_corollary]` summary bridge calling
`TopologicalSpace.isSubsurfaceCurveGraph_curveGraph`):

- `Metric.activeSubsurfaces`, `Metric.IsBBFProjection.finite_activeSubsurfaces`, and
  `Metric.subsurfaceDistSum`, with nonnegativity (`Metric.subsurfaceDistSum_nonneg`), symmetry
  (`Metric.subsurfaceDistSum_comm`), diagonal vanishing
  (`Metric.IsBBFProjection.subsurfaceDistSum_self`), threshold antitonicity
  (`Metric.IsBBFProjection.subsurfaceDistSum_anti`), and the coarse triangle inequality
  (`Metric.IsBBFProjection.subsurfaceDistSum_le_two_mul_add`).
- Concrete zero and linear-growth BBF evaluations (`Metric.subsurfaceDistSum_twoLineBBFProj`,
  `Metric.subsurfaceDistSum_intSignBBFProj_zero_natSucc`).
- Closed-surface Masur–Minsky–Bowditch curve-graph connectivity, tight geodesics, and Gromov
  hyperbolicity summary bridge
  `TopologicalSpace.curveGraph_connected_tightGeodesics_gromovHyperbolic_of_two_le_genus`.

## Main declarations

- `Metric.activeSubsurfaces`, `Metric.subsurfaceDistSum`,
  `Metric.IsBBFProjection.finite_activeSubsurfaces`, `Metric.subsurfaceDistSum_nonneg`,
  `Metric.subsurfaceDistSum_comm`, `Metric.IsBBFProjection.subsurfaceDistSum_self`,
  `Metric.IsBBFProjection.subsurfaceDistSum_anti`,
  `Metric.IsBBFProjection.subsurfaceDistSum_le_two_mul_add`,
  `Metric.subsurfaceDistSum_twoLineBBFProj`,
  `Metric.subsurfaceDistSum_intSignBBFProj_zero_natSucc`
- `TopologicalSpace.curveGraph_connected_tightGeodesics_gromovHyperbolic_of_two_le_genus`
-/

public section

namespace Metric
section SubsurfaceSum
variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- Active subsurface set $\mathcal{S}_M(x, z) = \{w \in \iota \setminus \{x, z\} \mid
d_w^\pi(x, z) > M\}$. -/
def activeSubsurfaces (π : ∀ i : ι, ι → Set (X i)) (M : ℝ) (x z : ι) : Set ι :=
  {w : ι | w ≠ x ∧ w ≠ z ∧ M < bbfDist π w x z}

/-- Definitional unfolding of `Metric.activeSubsurfaces`. -/
theorem activeSubsurfaces_def (π : ∀ i : ι, ι → Set (X i)) (M : ℝ) (x z : ι) :
    activeSubsurfaces π M x z = {w : ι | w ≠ x ∧ w ≠ z ∧ M < bbfDist π w x z} := by
  rfl

/-- Membership characterization for `Metric.activeSubsurfaces`. -/
@[simp, grind =] theorem mem_activeSubsurfaces_iff {π : ∀ i : ι, ι → Set (X i)} {M : ℝ}
    {w x z : ι} : w ∈ activeSubsurfaces π M x z ↔ w ≠ x ∧ w ≠ z ∧ M < bbfDist π w x z := by
  exact Iff.rfl

/-- Symmetry `activeSubsurfaces π M x z = activeSubsurfaces π M z x`. -/
theorem activeSubsurfaces_comm (π : ∀ i : ι, ι → Set (X i)) (M : ℝ) (x z : ι) :
    activeSubsurfaces π M x z = activeSubsurfaces π M z x := by
  ext w; simp only [mem_activeSubsurfaces_iff, bbfDist_comm π w x z]; tauto

/-- Antitonicity of `activeSubsurfaces` in the threshold $M_1 \le M_2$. -/
theorem activeSubsurfaces_anti {π : ∀ i : ι, ι → Set (X i)} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂)
    (x z : ι) : activeSubsurfaces π M₂ x z ⊆ activeSubsurfaces π M₁ x z :=
  fun _ hw ↦ ⟨hw.1, hw.2.1, hM.trans_lt hw.2.2⟩

/-- Off the diagonal $x \ne z$, `activeSubsurfaces π M x z = bbfInterval π M x z`. -/
theorem activeSubsurfaces_eq_bbfInterval_of_ne {π : ∀ i : ι, ι → Set (X i)} {M : ℝ} {x z : ι}
    (hxz : x ≠ z) : activeSubsurfaces π M x z = bbfInterval π M x z := by
  ext w; simp [hxz]

/-- Diagonal vanishing `activeSubsurfaces π M x x = ∅` for $\theta \le M$. -/
theorem IsBBFProjection.activeSubsurfaces_self_eq_empty {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (h : IsBBFProjection θ π) {M : ℝ} (hM : θ ≤ M) (x : ι) :
    activeSubsurfaces π M x x = ∅ := by
  ext w; simp only [mem_activeSubsurfaces_iff, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun hwx _ ↦ (h.bbfDist_self_le hwx.symm).trans hM

/-- Finiteness of `activeSubsurfaces π M x z` for every BBF projection family with $\theta \le M$.
-/
theorem IsBBFProjection.finite_activeSubsurfaces {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (h : IsBBFProjection θ π) {M : ℝ} (hM : θ ≤ M) (x z : ι) :
    (activeSubsurfaces π M x z).Finite := by
  by_cases hxz : x = z
  · subst hxz; rw [h.activeSubsurfaces_self_eq_empty hM]; exact Set.finite_empty
  · rw [activeSubsurfaces_eq_bbfInterval_of_ne hxz]; exact h.finite_bbfInterval hM x z

/-- Masur–Minsky truncated subsurface projection distance sum $\Sigma_M(x, z)$. -/
noncomputable def subsurfaceDistSum (π : ∀ i : ι, ι → Set (X i)) (M : ℝ) (x z : ι) : ℝ :=
  ∑ᶠ w ∈ activeSubsurfaces π M x z, bbfDist π w x z

/-- Definitional unfolding of `Metric.subsurfaceDistSum`. -/
theorem subsurfaceDistSum_def (π : ∀ i : ι, ι → Set (X i)) (M : ℝ) (x z : ι) :
    subsurfaceDistSum π M x z = ∑ᶠ w ∈ activeSubsurfaces π M x z, bbfDist π w x z := by
  rfl

/-- Evaluation of `subsurfaceDistSum` as a `Finset.sum` over `finite_activeSubsurfaces`. -/
theorem IsBBFProjection.subsurfaceDistSum_eq_sum_toFinset {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (h : IsBBFProjection θ π) {M : ℝ} (hM : θ ≤ M) (x z : ι) :
    subsurfaceDistSum π M x z =
      ∑ w ∈ (h.finite_activeSubsurfaces hM x z).toFinset, bbfDist π w x z := by
  rw [subsurfaceDistSum_def]
  exact finsum_mem_eq_finite_toFinset_sum _ (h.finite_activeSubsurfaces hM x z)

/-- Nonnegativity $0 \le \Sigma_M(x, z)$ of `subsurfaceDistSum`. -/
theorem subsurfaceDistSum_nonneg (π : ∀ i : ι, ι → Set (X i)) (M : ℝ) (x z : ι) :
    0 ≤ subsurfaceDistSum π M x z := by
  rw [subsurfaceDistSum_def]
  by_cases hfin : (activeSubsurfaces π M x z ∩ Function.support (fun w ↦ bbfDist π w x z)).Finite
  · rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.sum_nonneg fun w _ ↦ bbfDist_nonneg π w x z
  · rw [finsum_mem_def, finsum_of_not_hasFiniteSupport]
    rwa [Function.HasFiniteSupport, Set.support_indicator]

/-- Symmetry $\Sigma_M(x, z) = \Sigma_M(z, x)$ of `subsurfaceDistSum`. -/
theorem subsurfaceDistSum_comm (π : ∀ i : ι, ι → Set (X i)) (M : ℝ) (x z : ι) :
    subsurfaceDistSum π M x z = subsurfaceDistSum π M z x := by
  rw [subsurfaceDistSum_def, subsurfaceDistSum_def]
  exact finsum_mem_congr (activeSubsurfaces_comm π M x z) fun w _ ↦ bbfDist_comm π w x z

/-- Diagonal vanishing $\Sigma_M(x, x) = 0$ for $\theta \le M$. -/
theorem IsBBFProjection.subsurfaceDistSum_self {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (h : IsBBFProjection θ π) {M : ℝ} (hM : θ ≤ M) (x : ι) :
    subsurfaceDistSum π M x x = 0 := by
  rw [subsurfaceDistSum_def, h.activeSubsurfaces_self_eq_empty hM, finsum_mem_empty]

/-- Threshold antitonicity $\Sigma_{M_2}(x, z) \le \Sigma_{M_1}(x, z)$ for $\theta \le M_1 \le M_2$.
-/
theorem IsBBFProjection.subsurfaceDistSum_anti {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (h : IsBBFProjection θ π) {M₁ M₂ : ℝ} (hθ : θ ≤ M₁) (hM : M₁ ≤ M₂) (x z : ι) :
    subsurfaceDistSum π M₂ x z ≤ subsurfaceDistSum π M₁ x z := by
  rw [h.subsurfaceDistSum_eq_sum_toFinset (hθ.trans hM), h.subsurfaceDistSum_eq_sum_toFinset hθ]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ ↦ bbfDist_nonneg π w x z
  intro w hw; rw [Set.Finite.mem_toFinset] at hw ⊢; exact activeSubsurfaces_anti hM x z hw

/-- Coarse triangle inequality: for $\theta \le M'$ and $2 M' \le M$,
$\Sigma_M(x, z) \le 2 \Sigma_{M'}(x, y) + 2 \Sigma_{M'}(y, z) + d_y^\pi(x, z)$. -/
theorem IsBBFProjection.subsurfaceDistSum_le_two_mul_add {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (h : IsBBFProjection θ π) {M' M : ℝ} (hθ : θ ≤ M') (hM : 2 * M' ≤ M) (x y z : ι) :
    subsurfaceDistSum π M x z ≤
      2 * subsurfaceDistSum π M' x y + 2 * subsurfaceDistSum π M' y z + bbfDist π y x z := by
  classical
  have hθM : θ ≤ M := by linarith [h.theta_pos]
  let S := (h.finite_activeSubsurfaces hθM x z).toFinset
  let S₁ := (h.finite_activeSubsurfaces hθ x y).toFinset
  let S₂ := (h.finite_activeSubsurfaces hθ y z).toFinset
  rw [h.subsurfaceDistSum_eq_sum_toFinset hθM x z, h.subsurfaceDistSum_eq_sum_toFinset hθ x y,
    h.subsurfaceDistSum_eq_sum_toFinset hθ y z]
  have hpt : ∀ w ∈ S, bbfDist π w x z ≤ 2 * (if w ∈ S₁ then bbfDist π w x y else 0) +
      2 * (if w ∈ S₂ then bbfDist π w y z else 0) + (if w = y then bbfDist π y x z else 0) := by
    intro w hw; by_cases hwy : w = y
    · subst hwy
      have h1 : (0 : ℝ) ≤ if w ∈ S₁ then bbfDist π w x w else 0 := by
        split_ifs <;> [exact bbfDist_nonneg _ _ _ _; exact le_rfl]
      have h2 : (0 : ℝ) ≤ if w ∈ S₂ then bbfDist π w w z else 0 := by
        split_ifs <;> [exact bbfDist_nonneg _ _ _ _; exact le_rfl]
      simp only [↓reduceIte]; linarith
    · simp only [hwy, ↓reduceIte, add_zero]
      obtain ⟨hwx, hwz, hgt⟩ := (Set.Finite.mem_toFinset _).mp hw
      have htri := h.bbfDist_le_add hwx.symm (Ne.symm hwy) hwz.symm
      by_cases ha : M' < bbfDist π w x y
      · have hm1 : w ∈ S₁ := (Set.Finite.mem_toFinset _).mpr ⟨hwx, hwy, ha⟩
        simp only [hm1, ↓reduceIte]; by_cases hb : M' < bbfDist π w y z
        · have hm2 : w ∈ S₂ := (Set.Finite.mem_toFinset _).mpr ⟨hwy, hwz, hb⟩
          simp only [hm2, ↓reduceIte]; linarith [bbfDist_nonneg π w x y, bbfDist_nonneg π w y z]
        · simp only [not_lt] at hb
          have h2 : (0 : ℝ) ≤ if w ∈ S₂ then bbfDist π w y z else 0 := by
            split_ifs <;> [exact bbfDist_nonneg _ _ _ _; exact le_rfl]
          linarith
      · simp only [not_lt] at ha; have hm2 : w ∈ S₂ :=
          (Set.Finite.mem_toFinset _).mpr ⟨hwy, hwz, by linarith⟩
        simp only [hm2, ↓reduceIte]
        have h1 : (0 : ℝ) ≤ if w ∈ S₁ then bbfDist π w x y else 0 := by
          split_ifs <;> [exact bbfDist_nonneg _ _ _ _; exact le_rfl]
        linarith
  calc ∑ w ∈ S, bbfDist π w x z ≤ _ := Finset.sum_le_sum hpt
    _ = 2 * (∑ w ∈ S, if w ∈ S₁ then bbfDist π w x y else 0) +
          2 * (∑ w ∈ S, if w ∈ S₂ then bbfDist π w y z else 0) +
          (∑ w ∈ S, if w = y then bbfDist π y x z else 0) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (∑ w ∈ S₁, bbfDist π w x y) + 2 * (∑ w ∈ S₂, bbfDist π w y z) + bbfDist π y x z := by
        have hs1 : (∑ w ∈ S, if w ∈ S₁ then bbfDist π w x y else 0) ≤
            ∑ w ∈ S₁, bbfDist π w x y := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
            fun w _ _ ↦ bbfDist_nonneg π w x y
        have hs2 : (∑ w ∈ S, if w ∈ S₂ then bbfDist π w y z else 0) ≤
            ∑ w ∈ S₂, bbfDist π w y z := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
            fun w _ _ ↦ bbfDist_nonneg π w y z
        have hsy : (∑ w ∈ S, if w = y then bbfDist π y x z else 0) ≤ bbfDist π y x z := by
          by_cases hyS : y ∈ S
          · simp [hyS]
          · rw [Finset.sum_eq_zero fun w hw ↦ by
              split_ifs with hwy; exacts [(hyS (hwy ▸ hw)).elim, rfl]]
            exact bbfDist_nonneg π y x z
        linarith

/-- Zero evaluation on `twoLineBBFProj` for `M ≥ 0`. -/
@[simp] theorem subsurfaceDistSum_twoLineBBFProj {M : ℝ} (hM : 0 ≤ M) (x z : Fin 2) :
    subsurfaceDistSum twoLineBBFProj M x z = 0 := by
  have hemp : activeSubsurfaces twoLineBBFProj M x z = ∅ := by ext w; simp [hM.not_gt]
  rw [subsurfaceDistSum_def, hemp, finsum_mem_empty]

/-- Concrete positive evaluation $\Sigma_M(0, n + 1) = 2 n$ on `intSignBBFProj` for
$1 / 2 \le M < 2$. -/
theorem subsurfaceDistSum_intSignBBFProj_zero_natSucc {M : ℝ} (hM_lo : 1 / 2 ≤ M) (hM_hi : M < 2)
    (n : ℕ) : subsurfaceDistSum intSignBBFProj M 0 (n + 1 : ℤ) = 2 * (n : ℝ) := by
  have hact : activeSubsurfaces intSignBBFProj M 0 (n + 1 : ℤ) = Set.Ioo (0 : ℤ) (n + 1) := by
    rw [activeSubsurfaces_eq_bbfInterval_of_ne (by omega),
      bbfInterval_intSignBBFProj_eq (by linarith) hM_hi, min_eq_left (by omega),
      max_eq_right (by omega)]
  rw [isBBFProjection_intSignBBFProj.subsurfaceDistSum_eq_sum_toFinset hM_lo, show
    (isBBFProjection_intSignBBFProj.finite_activeSubsurfaces hM_lo 0 (n + 1 : ℤ)).toFinset =
      Finset.Ioo (0 : ℤ) (n + 1) by ext w; simp [hact]]
  have hval : ∀ w ∈ Finset.Ioo (0 : ℤ) (n + 1), bbfDist intSignBBFProj w 0 (n + 1 : ℤ) = 2 := by
    intro w hw; obtain ⟨hw0, hwn⟩ := Finset.mem_Ioo.mp hw
    have hn0 : ¬ (n + 1 : ℤ) < w := by omega
    rw [bbfDist_def, intSignBBFProj_def, intSignBBFProj_def]
    simp only [hw0, hn0, hwn, ↓reduceIte, Set.singleton_union, Metric.diam_pair]
    norm_num [Real.dist_eq]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, Int.card_Ioo,
    show ((n + 1 : ℤ) - 0 - 1).toNat = n by omega, nsmul_eq_mul]; ring

end SubsurfaceSum
end Metric

namespace TopologicalSpace

/-- Closed-surface Masur–Minsky–Bowditch summary bridge on closed orientable surfaces of genus
`g ≥ 2`. -/
@[megatheorem_corollary]
theorem curveGraph_connected_tightGeodesics_gromovHyperbolic_of_two_le_genus.{u}
    {g : ℕ} (hg : 2 ≤ g) {X : Type u} [TopologicalSpace X]
    (hX : IsOrientableSurfaceOfType g 0 0 X) :
    ∃ hconn : (curveGraph X).Connected, (curveGraph X).HasTightGeodesics ∧
      @Metric.IsGromovHyperbolic (EssentialCurveClass X) hconn.metricSpace.toPseudoMetricSpace :=
  ⟨connected_curveGraph_of_two_le_genus.{u} hg hX,
    hasTightGeodesics_curveGraph_of_two_le_genus.{u} hg hX,
    isGromovHyperbolic_curveGraph_of_two_le_genus.{u} hg hX⟩

end TopologicalSpace
