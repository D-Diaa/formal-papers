module

public import PaperLib.LinearAlgebra.Matrix.SignPattern.Basic

import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Spectral Invariance, Maximal-Count Criterion, and Root Continuity

This module establishes spectral invariance of sign patterns under equivalence, the maximal-count
criterion for consistency, continuity of matrix eigenvalues in separating balls with applications to
the Lin--Olesky--van den Driessche unique-inertia criterion and the Eschenbach--Hall--Li consistency
criterion, and the `4 × 4` star tree counterexample to its converse.

## Main declarations

- `PaperLib.Matrix.SignPattern.perm_mem_qualitativeClass`,
  `PaperLib.Matrix.SignPattern.equiv_preserves_isKConsistent`,
  `PaperLib.Matrix.SignPattern.equiv_preserves_isConsistent`,
  `PaperLib.Matrix.SignPattern.equiv_preserves_maxRealEig`,
  `PaperLib.Matrix.SignPattern.equiv_preserves_maxNonrealEig`,
  `PaperLib.Matrix.SignPattern.equiv_preserves_requiresUniqueInertia`: invariance of consistency,
  extremal eigenvalue counts, and unique inertia under sign-pattern equivalence.
- `PaperLib.Matrix.SignPattern.card_le_maxRealEig_add_maxNonrealEig`,
  `PaperLib.Matrix.SignPattern.isConsistent_iff_maxRealEig_add_maxNonrealEig_eq`,
  `PaperLib.Matrix.SignPattern.not_isConsistent_of_card_lt_add`,
  `PaperLib.Matrix.SignPattern.even_card_of_isKConsistent_two`: maximal-count criterion for
  consistency and even-dimension constraint for `2`-consistent patterns.
- `PaperLib.Matrix.exists_pos_radius_separating_complexRoots`,
  `PaperLib.Matrix.exists_nhds_countP_complexRoots_mem_ball`,
  `PaperLib.Matrix.exists_real_root_in_ball_of_count_eq_one`,
  `PaperLib.Matrix.exists_pos_real_root_in_ball_of_count_eq_one`,
  `PaperLib.Matrix.exists_neg_real_root_in_ball_of_count_eq_one`,
  `PaperLib.Matrix.le_countP_complexRoots_of_ball_count`,
  `PaperLib.Matrix.realEigCount_eq_countP_nonzero_add_rootMultiplicity_zero`,
  `PaperLib.Matrix.le_posRealPartEigCount_of_ball_count`,
  `PaperLib.Matrix.le_negRealPartEigCount_of_ball_count`,
  `PaperLib.Matrix.le_nonrealEigCount_of_ball_count`: continuity of eigenvalues in separating balls
  and persistence of simple real roots and spectral counts.
- `PaperLib.Matrix.SignPattern.requiresUniqueInertia_iff_zeroRealPartEigCount_const`,
  `PaperLib.Matrix.SignPattern.isConsistent_of_not_allowsRepeatedRealEig`: spectral criteria for
  unique inertia and consistency.
- `PaperLib.Matrix.SignPattern.pStar4`, `PaperLib.Matrix.SignPattern.pStar4_isZeroDiag`,
  `PaperLib.Matrix.SignPattern.pStar4_isIrreducible`,
  `PaperLib.Matrix.SignPattern.pStar4_isTree`,
  `PaperLib.Matrix.SignPattern.pStar4_isKConsistent`,
  `PaperLib.Matrix.SignPattern.pStar4_isConsistent`,
  `PaperLib.Matrix.SignPattern.pStar4_allowsRepeatedRealEig`: symmetric `4 × 4` star tree sign
  pattern witnessing failure of the converse to the distinct-real-eigenvalue consistency criterion.
- `PaperLib.Matrix.SignPattern.TridiagonalConsistencyConjecture`,
  `PaperLib.Matrix.SignPattern.tridiagonalConsistencyConjecture_def`,
  `PaperLib.Matrix.SignPattern.tridiagonalConsistencyConjecture_iff`: open tridiagonal consistency
  conjecture asserting equivalence of consistency and unique inertia for zero-diagonal irreducible
  tridiagonal sign patterns.

## References

- Richard A. Brualdi and Bryan L. Shader, *Matrices of Sign-Solvable Linear Systems*, Cambridge
  University Press, 1995, `doi:10.1017/cbo9780511574733`.
- Carolyn A. Eschenbach and Charles R. Johnson, *Sign patterns that require repeated
  eigenvalues*, Linear Algebra and its Applications (1993),
  `doi:10.1016/0024-3795(93)90225-d`.
- Carolyn A. Eschenbach, Frank J. Hall, and Zhongshan Li, *Eigenvalue frequency and consistent
  sign pattern matrices*, Czechoslovak Mathematical Journal (1994),
  `doi:10.21136/cmj.1994.128471`.
- Frank J. Hall and Zhongshan Li, *Sign Pattern Matrices*, in *Handbook of Linear Algebra*,
  Chapman & Hall/CRC, 2006, `doi:10.1201/9781420010572.ch33`.
-/

public section

open Polynomial Filter Metric
open scoped Topology

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Private multiset, topology, and matrix-root helpers -/

private lemma countP_eq_of_iff {α : Type*} {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (s : Multiset α)
    (h : ∀ x ∈ s, p x ↔ q x) :
    @Multiset.countP α p dp s = @Multiset.countP α q dq s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : p a ↔ q a := h a (Multiset.mem_cons_self a s)
    rw [@Multiset.countP_cons _ _ dp, @Multiset.countP_cons _ _ dq,
      ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)]
    by_cases hqa : q a
    · rw [ite_eq_left (ha.mpr hqa), ite_eq_left hqa]
    · rw [ite_eq_right (mt ha.mp hqa), ite_eq_right hqa]

private lemma countP_eq_sum_filter_count {α : Type*} [DecidableEq α] (s : Multiset α)
    (p : α → Prop) (dp : DecidablePred p) :
    @Multiset.countP α p dp s = ∑ z ∈ s.toFinset.filter p, Multiset.count z s := by
  classical
  have hcard : @Multiset.countP α p dp s =
      ∑ z ∈ s.toFinset, Multiset.count z (@Multiset.filter α p dp s) := by
    rw [Multiset.countP_eq_card_filter]
    symm
    refine Multiset.sum_count_eq_card ?_
    intro z hz
    rw [Multiset.mem_toFinset]
    exact (Multiset.mem_filter.mp hz).1
  rw [hcard, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hpz : p z
  · rw [ite_eq_left hpz]
    convert Multiset.count_filter (p := p) (s := s) (a := z) using 1
    rw [ite_eq_left hpz]
  · rw [ite_eq_right hpz]
    convert Multiset.count_filter (p := p) (s := s) (a := z) using 1
    rw [ite_eq_right hpz]

private lemma sum_countP_ball_le_countP {S : Finset ℂ} {δ : ℝ} {s : Multiset ℂ} {p : ℂ → Prop}
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * δ ≤ ‖z - w‖)
    (hp : ∀ z ∈ S, ∀ w ∈ s, w ∈ Metric.ball z δ → p w) :
    ∑ z ∈ S, @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) s ≤
      @Multiset.countP ℂ p (Classical.decPred _) s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih fun z hz w hw ↦ hp z hz w (Multiset.mem_cons_of_mem hw)
    simp_rw [@Multiset.countP_cons _ _ (Classical.decPred _)]
    rw [Finset.sum_add_distrib]
    have huniq : ∀ z ∈ S, ∀ w ∈ S, a ∈ Metric.ball z δ → a ∈ Metric.ball w δ → z = w := by
      intro z hz w hw haz haw
      by_contra hne
      have hdist := hsep z hz w hw hne
      rw [Metric.mem_ball, Complex.dist_eq] at haz haw
      have htri : ‖z - w‖ ≤ ‖a - z‖ + ‖a - w‖ := by
        simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub z a w
      linarith
    by_cases hex : ∃ z ∈ S, a ∈ Metric.ball z δ
    · obtain ⟨z₀, hz₀, ha₀⟩ := hex
      have hsum : ∑ z ∈ S, (if a ∈ Metric.ball z δ then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single z₀
          (fun z hz hzne ↦ ite_eq_right fun haz ↦ hzne (huniq z hz z₀ hz₀ haz ha₀))
          (fun h ↦ (h hz₀).elim), ite_eq_left ha₀]
      have hpa : p a := hp z₀ hz₀ a (Multiset.mem_cons_self a s) ha₀
      rw [hsum, ite_eq_left hpa]
      omega
    · push Not at hex
      have hsum : ∑ z ∈ S, (if a ∈ Metric.ball z δ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun z hz ↦ ite_eq_right (hex z hz)
      rw [hsum, add_zero]
      exact ih'.trans (Nat.le_add_right _ _)

private lemma eq_of_isConnected_of_locally_const {X α : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsConnected s) (f : X → α)
    (hloc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ s, f y = f x)
    {x₀ x : X} (hx₀ : x₀ ∈ s) (hx : x ∈ s) : f x = f x₀ := by
  classical
  let y₀ := f x₀
  choose U hU using hloc
  let V : ∀ x, x ∈ s → Set X := fun x _ ↦ interior (U x ‹x ∈ s›)
  let S₁ : Set X := ⋃ (a : X) (ha : a ∈ s) (_ : f a = y₀), V a ha
  let S₂ : Set X := ⋃ (a : X) (ha : a ∈ s) (_ : f a ≠ y₀), V a ha
  have hS₁_open : IsOpen S₁ :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_interior
  have hS₂_open : IsOpen S₂ :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_interior
  have hsub : s ⊆ S₁ ∪ S₂ := fun a ha ↦ by
    have haV : a ∈ V a ha := mem_interior_iff_mem_nhds.mpr (hU a ha).1
    by_cases hfa : f a = y₀
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion.mpr ⟨hfa, haV⟩⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion.mpr ⟨hfa, haV⟩⟩)
  have hne₁ : (s ∩ S₁).Nonempty :=
    ⟨x₀, hx₀, Set.mem_iUnion₂.mpr ⟨x₀, hx₀, Set.mem_iUnion.mpr
      ⟨rfl, mem_interior_iff_mem_nhds.mpr (hU x₀ hx₀).1⟩⟩⟩
  have hdisj : (s ∩ (S₁ ∩ S₂)).Nonempty → False := by
    rintro ⟨y, hy, hy₁, hy₂⟩
    rcases Set.mem_iUnion.mp hy₁ with ⟨a₁, hy₁'⟩
    rcases Set.mem_iUnion.mp hy₁' with ⟨ha₁, hy₁''⟩
    rcases Set.mem_iUnion.mp hy₁'' with ⟨hfa₁, hya₁⟩
    rcases Set.mem_iUnion.mp hy₂ with ⟨a₂, hy₂'⟩
    rcases Set.mem_iUnion.mp hy₂' with ⟨ha₂, hy₂''⟩
    rcases Set.mem_iUnion.mp hy₂'' with ⟨hfa₂, hya₂⟩
    have heq₁ : f y = f a₁ := (hU a₁ ha₁).2 y ⟨interior_subset hya₁, hy⟩
    have heq₂ : f y = f a₂ := (hU a₂ ha₂).2 y ⟨interior_subset hya₂, hy⟩
    exact hfa₂ (heq₂.symm.trans (heq₁.trans hfa₁))
  have hS₂_empty : ¬ (s ∩ S₂).Nonempty := fun hne₂ ↦
    hdisj (hs.isPreconnected S₁ S₂ hS₁_open hS₂_open hsub hne₁ hne₂)
  by_contra hne
  exact hS₂_empty ⟨x, hx, Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion.mpr
    ⟨hne, mem_interior_iff_mem_nhds.mpr (hU x hx).1⟩⟩⟩

private lemma le_countP_of_complexRoots_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} {δ : ℝ} {p q : ℂ → Prop}
    (hsep : ∀ z ∈ complexRoots A, ∀ w ∈ complexRoots A, z ≠ w → 2 * δ ≤ ‖z - w‖)
    (hMball : ∀ z ∈ complexRoots A,
      @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots M) =
        Multiset.count z (complexRoots A))
    (hpq : ∀ z ∈ complexRoots A, p z → ∀ w ∈ complexRoots M, w ∈ Metric.ball z δ → q w) :
    @Multiset.countP ℂ p (Classical.decPred _) (complexRoots A) ≤
      @Multiset.countP ℂ q (Classical.decPred _) (complexRoots M) := by
  classical
  rw [countP_eq_sum_filter_count]
  calc
    ∑ z ∈ (complexRoots A).toFinset.filter p, Multiset.count z (complexRoots A) =
        ∑ z ∈ (complexRoots A).toFinset.filter p,
          @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots M) :=
      Finset.sum_congr rfl fun z hz ↦
        (hMball z (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)).symm
    _ ≤ @Multiset.countP ℂ q (Classical.decPred _) (complexRoots M) :=
      sum_countP_ball_le_countP
        (fun z hz w hw hzw ↦ hsep z (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
          w (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hw).1) hzw)
        fun z hz w hw_mem hw_ball ↦ by
          have hz' := Finset.mem_filter.mp hz
          exact hpq z (Multiset.mem_toFinset.mp hz'.1) hz'.2 w hw_mem hw_ball

/-! ### Continuity of matrix eigenvalues and real-root persistence -/

section RootContinuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex conjugation preserves the multiset of complex eigenvalues of a real square matrix. -/
theorem conj_mem_complexRoots (A : Matrix ι ι ℝ) {z : ℂ} (hz : z ∈ complexRoots A) :
    starRingEnd ℂ z ∈ complexRoots A := by
  have hp : A.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (A.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  rw [complexRoots_def, Polynomial.mem_roots hp, Polynomial.IsRoot] at hz ⊢
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext r; simp
  have heval : (A.charpoly.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((A.charpoly.map (algebraMap ℝ ℂ)).eval z) := by
    rw [Polynomial.eval_map, Polynomial.eval_map,
      Polynomial.hom_eval₂ A.charpoly (algebraMap ℝ ℂ) (starRingEnd ℂ) z, hcomp]
  rw [heval, hz, map_zero]

/-- The multiplicity of a real number `r` as a root of `A.charpoly` equals its multiplicity in
`complexRoots A`. -/
theorem rootMultiplicity_eq_count_complexRoots (A : Matrix ι ι ℝ) (r : ℝ) :
    A.charpoly.rootMultiplicity r = Multiset.count (r : ℂ) (complexRoots A) := by
  classical
  rw [complexRoots_def, Polynomial.count_roots,
    Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective r]
  rfl

/-- For every real square matrix `A`, there exists a positive radius `δ > 0` separating all
distinct complex eigenvalues of `A` by at least `2 * δ` and keeping nonzero real and imaginary
parts bounded away from `0` by more than `δ`. -/
theorem exists_pos_radius_separating_complexRoots (A : Matrix ι ι ℝ) :
    ∃ δ > 0,
      (∀ z ∈ complexRoots A, ∀ w ∈ complexRoots A, z ≠ w → 2 * δ ≤ ‖z - w‖) ∧
      (∀ z ∈ complexRoots A, z.re ≠ 0 → δ < |z.re|) ∧
      (∀ z ∈ complexRoots A, z.im ≠ 0 → δ < |z.im|) := by
  classical
  let T : Finset ℂ := (complexRoots A).toFinset
  let U : ℂ → Set ℂ := fun z ↦
    {w | (z.re ≠ 0 → ‖w - z‖ < |z.re|) ∧ (z.im ≠ 0 → ‖w - z‖ < |z.im|)}
  have hU : ∀ z ∈ T, U z ∈ 𝓝 z := fun z _ ↦ by
    have h₁ : {w : ℂ | z.re ≠ 0 → ‖w - z‖ < |z.re|} ∈ 𝓝 z := by
      by_cases hre : z.re = 0
      · simp [hre]
      · convert Metric.ball_mem_nhds z (abs_pos.mpr hre) using 1
        ext w
        simp [hre, Complex.dist_eq]
    have h₂ : {w : ℂ | z.im ≠ 0 → ‖w - z‖ < |z.im|} ∈ 𝓝 z := by
      by_cases him : z.im = 0
      · simp [him]
      · convert Metric.ball_mem_nhds z (abs_pos.mpr him) using 1
        ext w
        simp [him, Complex.dist_eq]
    exact Filter.inter_mem h₁ h₂
  obtain ⟨r, hr, hball, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist hU
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro z hz w hw hzw
    have hlt := hsep z (Multiset.mem_toFinset.mpr hz) w (Multiset.mem_toFinset.mpr hw) hzw
    rw [Complex.dist_eq] at hlt
    exact hlt.le
  · intro z hz hre
    have hw : z + (r : ℂ) ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
    have hlt := (hball z (Multiset.mem_toFinset.mpr hz) hw).1 hre
    rwa [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hlt
  · intro z hz him
    have hw : z + r • Complex.I ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left, Complex.real_smul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_pos hr]
    have hlt := (hball z (Multiset.mem_toFinset.mpr hz) hw).2 him
    rwa [add_sub_cancel_left, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_pos hr] at hlt

/-- **Continuity of eigenvalues in separating balls**: if `δ > 0` separates the distinct complex
eigenvalues of a real square matrix `A` (`2 * δ ≤ ‖z - w‖` for distinct eigenvalues `z ≠ w`), then
every matrix `B` in a sufficiently small neighborhood `U ∈ 𝓝 A` has, counted with algebraic
multiplicity, exactly `Multiset.count z (complexRoots A)` eigenvalues in each ball
`Metric.ball z δ`, and every eigenvalue of `B` lies in one of these balls. -/
theorem exists_nhds_countP_complexRoots_mem_ball (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ complexRoots A, ∀ w ∈ complexRoots A, z ≠ w → 2 * δ ≤ ‖z - w‖) :
    ∃ U ∈ 𝓝 A, ∀ B ∈ U,
      (∀ z ∈ complexRoots A,
        @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots B) =
          Multiset.count z (complexRoots A)) ∧
      ∀ w ∈ complexRoots B, ∃ z ∈ complexRoots A, w ∈ Metric.ball z δ := by
  classical
  let f : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hf_monic : f.Monic := A.charpoly_monic.map (algebraMap ℝ ℂ)
  have hf_deg : f.natDegree = Fintype.card ι := by
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, charpoly_natDegree_eq_dim]
  have hsep' : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * δ ≤ ‖z - w‖ := by
    simpa only [f, ← complexRoots_def] using hsep
  obtain ⟨η, hη, hpoly⟩ :=
    hf_monic.exists_countP_roots_mem_ball_eq_rootMultiplicity hδ hsep'
  let U : Set (Matrix ι ι ℝ) :=
    {B | ∀ i < Fintype.card ι, |B.charpoly.coeff i - A.charpoly.coeff i| < η}
  have hU_mem : U ∈ 𝓝 A := by
    have hcoeff : ∀ i ∈ Finset.range (Fintype.card ι),
        {B : Matrix ι ι ℝ | |B.charpoly.coeff i - A.charpoly.coeff i| < η} ∈ 𝓝 A := by
      intro i _
      have hcont : ContinuousAt (fun B : Matrix ι ι ℝ ↦ B.charpoly.coeff i) A :=
        (Matrix.continuous_charpoly_coeff i).continuousAt
      exact (Metric.tendsto_nhds.mp hcont η hη).mono fun B hB ↦ by
        simpa [Real.dist_eq] using hB
    have hinter : (⋂ i ∈ Finset.range (Fintype.card ι),
        {B : Matrix ι ι ℝ | |B.charpoly.coeff i - A.charpoly.coeff i| < η}) ∈ 𝓝 A :=
      (Filter.biInter_finset_mem (Finset.range (Fintype.card ι))).mpr hcoeff
    refine Filter.mem_of_superset hinter fun B hB i hi ↦ ?_
    exact Set.mem_iInter₂.mp hB i (Finset.mem_range.mpr hi)
  refine ⟨U, hU_mem, fun B hB ↦ ?_⟩
  let g : ℂ[X] := B.charpoly.map (algebraMap ℝ ℂ)
  have hg_monic : g.Monic := B.charpoly_monic.map (algebraMap ℝ ℂ)
  have hg_deg : g.natDegree = f.natDegree := by
    rw [hf_deg, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      charpoly_natDegree_eq_dim]
  have hcoeff_lt : ∀ i < f.natDegree, ‖g.coeff i - f.coeff i‖ < η := by
    intro i hi
    rw [hf_deg] at hi
    dsimp only [g, f]
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    change ‖((B.charpoly.coeff i : ℝ) : ℂ) - ((A.charpoly.coeff i : ℝ) : ℂ)‖ < η
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hB i hi
  obtain ⟨hcount, hcover⟩ := hpoly g hg_monic hg_deg hcoeff_lt
  refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · have hz' : z ∈ f.roots := by simpa only [f, ← complexRoots_def] using hz
    have hz_count := hcount z hz'
    dsimp only [f, g] at hz_count
    rw [← Polynomial.count_roots, ← complexRoots_def, ← complexRoots_def] at hz_count
    convert hz_count using 1
  · have hw' : w ∈ g.roots := by simpa only [g, ← complexRoots_def] using hw
    obtain ⟨z, hz, hwz⟩ := hcover w hw'
    exact ⟨z, by simpa only [f, ← complexRoots_def] using hz,
      by simpa [Metric.mem_ball, Complex.dist_eq] using hwz⟩

/-- If a ball centered on the real axis contains exactly one complex eigenvalue of a real square
matrix `B` (counted with algebraic multiplicity), then that eigenvalue is real, algebraically
simple, and unique inside the ball. -/
theorem exists_real_root_in_ball_of_count_eq_one (B : Matrix ι ι ℝ) {r δ : ℝ}
    (hcnt : @Multiset.countP ℂ (· ∈ Metric.ball (r : ℂ) δ) (Classical.decPred _)
      (complexRoots B) = 1) :
    ∃ ζ : ℝ, (ζ : ℂ) ∈ Metric.ball (r : ℂ) δ ∧ (ζ : ℂ) ∈ complexRoots B ∧
      B.charpoly.rootMultiplicity ζ = 1 ∧
      ∀ w ∈ complexRoots B, w ∈ Metric.ball (r : ℂ) δ → w = (ζ : ℂ) := by
  classical
  have hfilt_card :
      (@Multiset.filter ℂ (· ∈ Metric.ball (r : ℂ) δ) (Classical.decPred _)
        (complexRoots B)).card = 1 := by
    rw [← Multiset.countP_eq_card_filter]
    exact hcnt
  obtain ⟨z, hz_eq⟩ := Multiset.card_eq_one.mp hfilt_card
  have hz_mem : z ∈ @Multiset.filter ℂ (· ∈ Metric.ball (r : ℂ) δ) (Classical.decPred _)
      (complexRoots B) := by
    rw [hz_eq]
    exact Multiset.mem_singleton_self z
  obtain ⟨hz_root, hz_ball⟩ := Multiset.mem_filter.mp hz_mem
  have hconj_root : starRingEnd ℂ z ∈ complexRoots B := conj_mem_complexRoots B hz_root
  have hconj_ball : starRingEnd ℂ z ∈ Metric.ball (r : ℂ) δ := by
    rw [Metric.mem_ball, Complex.dist_eq] at hz_ball ⊢
    have hsub : starRingEnd ℂ z - (r : ℂ) = starRingEnd ℂ (z - (r : ℂ)) := by simp
    rwa [hsub, Complex.norm_conj]
  have hconj_mem : starRingEnd ℂ z ∈ @Multiset.filter ℂ (· ∈ Metric.ball (r : ℂ) δ)
      (Classical.decPred _) (complexRoots B) :=
    Multiset.mem_filter.mpr ⟨hconj_root, hconj_ball⟩
  rw [hz_eq, Multiset.mem_singleton] at hconj_mem
  have him : z.im = 0 := Complex.conj_eq_iff_im.mp hconj_mem
  have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
  refine ⟨z.re, hz_real.symm ▸ hz_ball, hz_real.symm ▸ hz_root, ?_, ?_⟩
  · rw [rootMultiplicity_eq_count_complexRoots, hz_real]
    have hcount_filt : Multiset.count z (@Multiset.filter ℂ (· ∈ Metric.ball (r : ℂ) δ)
        (Classical.decPred _) (complexRoots B)) = Multiset.count z (complexRoots B) := by
      convert Multiset.count_filter (p := fun w ↦ w ∈ Metric.ball (r : ℂ) δ)
        (s := complexRoots B) (a := z) using 1
      rw [ite_eq_left hz_ball]
    rw [← hcount_filt, hz_eq, Multiset.count_singleton]
    simp
  · intro w hw hw_ball
    have hw_mem : w ∈ @Multiset.filter ℂ (· ∈ Metric.ball (r : ℂ) δ) (Classical.decPred _)
        (complexRoots B) :=
      Multiset.mem_filter.mpr ⟨hw, hw_ball⟩
    rw [hz_eq, Multiset.mem_singleton] at hw_mem
    exact hw_mem.trans hz_real.symm

/-- If a ball centered at a positive real number `r > 0` with radius `δ ≤ r` contains exactly one
eigenvalue of `B`, then that eigenvalue is a simple positive real eigenvalue of `B`. -/
theorem exists_pos_real_root_in_ball_of_count_eq_one (B : Matrix ι ι ℝ) {r δ : ℝ}
    (_hr : 0 < r) (hδ : δ ≤ r)
    (hcnt : @Multiset.countP ℂ (· ∈ Metric.ball (r : ℂ) δ) (Classical.decPred _)
      (complexRoots B) = 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ (ζ : ℂ) ∈ Metric.ball (r : ℂ) δ ∧ (ζ : ℂ) ∈ complexRoots B ∧
      B.charpoly.rootMultiplicity ζ = 1 := by
  obtain ⟨ζ, hmem, hroot, hmult, _⟩ := exists_real_root_in_ball_of_count_eq_one B hcnt
  have hlt := hmem
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_lt_iff] at hlt
  exact ⟨ζ, by linarith, hmem, hroot, hmult⟩

/-- If a ball centered at a negative real number `r < 0` with radius `δ ≤ -r` contains exactly one
eigenvalue of `B`, then that eigenvalue is a simple negative real eigenvalue of `B`. -/
theorem exists_neg_real_root_in_ball_of_count_eq_one (B : Matrix ι ι ℝ) {r δ : ℝ}
    (_hr : r < 0) (hδ : δ ≤ -r)
    (hcnt : @Multiset.countP ℂ (· ∈ Metric.ball (r : ℂ) δ) (Classical.decPred _)
      (complexRoots B) = 1) :
    ∃ ζ : ℝ, ζ < 0 ∧ (ζ : ℂ) ∈ Metric.ball (r : ℂ) δ ∧ (ζ : ℂ) ∈ complexRoots B ∧
      B.charpoly.rootMultiplicity ζ = 1 := by
  obtain ⟨ζ, hmem, hroot, hmult, _⟩ := exists_real_root_in_ball_of_count_eq_one B hcnt
  have hlt := hmem
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_lt_iff] at hlt
  exact ⟨ζ, by linarith, hmem, hroot, hmult⟩

/-- General lower bound on `@Multiset.countP ℂ p _ (complexRoots B)` from counting eigenvalues of
`B` in pairwise disjoint balls. -/
theorem le_countP_complexRoots_of_ball_count (B : Matrix ι ι ℝ) {S : Finset ℂ} {δ : ℝ}
    {p : ℂ → Prop}
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * δ ≤ ‖z - w‖)
    (hp : ∀ z ∈ S, ∀ w ∈ complexRoots B, w ∈ Metric.ball z δ → p w) :
    ∑ z ∈ S, @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots B) ≤
      @Multiset.countP ℂ p (Classical.decPred _) (complexRoots B) :=
  sum_countP_ball_le_countP hsep hp

/-- Decomposes `realEigCount B` into nonzero real eigenvalues and the algebraic multiplicity of
`0`. -/
theorem realEigCount_eq_countP_nonzero_add_rootMultiplicity_zero (B : Matrix ι ι ℝ) :
    realEigCount B =
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0) (Classical.decPred _) (complexRoots B) +
        B.charpoly.rootMultiplicity 0 := by
  classical
  rw [realEigCount_def, rootMultiplicity_eq_count_complexRoots, Complex.ofReal_zero]
  have hzero : Multiset.count (0 : ℂ) (complexRoots B) =
      @Multiset.countP ℂ (fun z ↦ z = 0) (Classical.decPred _) (complexRoots B) := by
    rw [Multiset.count]; exact countP_eq_of_iff _ _ _ fun _ _ ↦ eq_comm
  rw [hzero]
  induction complexRoots B using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [@Multiset.countP_cons _ _ (Classical.decPred _)]
    by_cases ha0 : a = 0
    · subst ha0; simp [ih]; omega
    · by_cases haim : a.im = 0 <;> simp [ha0, haim, ih]
      omega

/-- Lower bound on `posRealPartEigCount B` from counting eigenvalues of `B` in pairwise disjoint
balls around centers with positive real part. -/
theorem le_posRealPartEigCount_of_ball_count (B : Matrix ι ι ℝ) {S : Finset ℂ} {δ : ℝ}
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * δ ≤ ‖z - w‖)
    (hre : ∀ z ∈ S, 0 < z.re ∧ δ ≤ z.re) :
    ∑ z ∈ S, @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots B) ≤
      posRealPartEigCount B := by
  rw [posRealPartEigCount_def]
  refine le_countP_complexRoots_of_ball_count B hsep fun z hz w _ hw ↦ ?_
  rw [Metric.mem_ball, Complex.dist_eq] at hw
  have hre_abs : |w.re - z.re| < δ :=
    lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hw
  rw [abs_sub_lt_iff] at hre_abs
  linarith [(hre z hz).2]

/-- Lower bound on `negRealPartEigCount B` from counting eigenvalues of `B` in pairwise disjoint
balls around centers with negative real part. -/
theorem le_negRealPartEigCount_of_ball_count (B : Matrix ι ι ℝ) {S : Finset ℂ} {δ : ℝ}
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * δ ≤ ‖z - w‖)
    (hre : ∀ z ∈ S, z.re < 0 ∧ δ ≤ -z.re) :
    ∑ z ∈ S, @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots B) ≤
      negRealPartEigCount B := by
  rw [negRealPartEigCount_def]
  refine le_countP_complexRoots_of_ball_count B hsep fun z hz w _ hw ↦ ?_
  rw [Metric.mem_ball, Complex.dist_eq] at hw
  have hre_abs : |w.re - z.re| < δ :=
    lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hw
  rw [abs_sub_lt_iff] at hre_abs
  linarith [(hre z hz).2]

/-- Lower bound on `nonrealEigCount B` from counting eigenvalues of `B` in pairwise disjoint balls
around nonreal centers avoiding the real axis. -/
theorem le_nonrealEigCount_of_ball_count (B : Matrix ι ι ℝ) {S : Finset ℂ} {δ : ℝ}
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * δ ≤ ‖z - w‖)
    (him : ∀ z ∈ S, z.im ≠ 0 ∧ δ ≤ |z.im|) :
    ∑ z ∈ S, @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots B) ≤
      nonrealEigCount B := by
  rw [nonrealEigCount_def]
  refine le_countP_complexRoots_of_ball_count B hsep fun z hz w _ hw him0 ↦ ?_
  rw [Metric.mem_ball, Complex.dist_eq] at hw
  have him_abs : |z.im| ≤ ‖w - z‖ := by
    simpa [him0, Complex.sub_im] using Complex.abs_im_le_norm (w - z)
  linarith [(him z hz).2]

end RootContinuity

namespace SignPattern

/-! ### Sign-pattern equivalence invariance -/

section EquivInvariance

variable {ι : Type*}

/-- Simultaneous permutation of rows and columns maps `Q(P)` into `Q(P.submatrix σ σ)`. -/
theorem perm_mem_qualitativeClass {P : SignPattern ι} {A : Matrix ι ι ℝ}
    (σ : Equiv.Perm ι) (hA : A ∈ P.qualitativeClass) :
    A.submatrix σ σ ∈ SignPattern.qualitativeClass (P.submatrix σ σ) :=
  submatrix_self_mem_qualitativeClass σ hA

/-- Equivalence characterization for membership in `Q(P.submatrix σ σ)`. -/
theorem perm_mem_qualitativeClass_iff {P : SignPattern ι} {A : Matrix ι ι ℝ}
    (σ : Equiv.Perm ι) :
    A.submatrix σ σ ∈ SignPattern.qualitativeClass (P.submatrix σ σ) ↔ A ∈ P.qualitativeClass := by
  refine ⟨fun h i j ↦ ?_, perm_mem_qualitativeClass σ⟩
  simpa using h (σ.symm i) (σ.symm j)

private lemma equivStep_preserves_eigFreq_range [Fintype ι] [DecidableEq ι]
    {P₁ P₂ : SignPattern ι} (hstep : EquivStep P₁ P₂) (k : ℕ) :
    (∃ A ∈ P₁.qualitativeClass, realEigCount A = k) ↔
      (∃ B ∈ P₂.qualitativeClass, realEigCount B = k) := by
  cases hstep with
  | perm σ =>
    refine ⟨fun ⟨A, hA, hk⟩ ↦ ⟨A.submatrix σ σ, perm_mem_qualitativeClass σ hA, ?_⟩,
      fun ⟨B, hB, hk⟩ ↦ ⟨B.submatrix σ.symm σ.symm, ?_, ?_⟩⟩
    · rw [realEigCount_eq_of_charpoly_eq (charpoly_submatrix_perm σ A), hk]
    · have hB' : (B.submatrix σ.symm σ.symm).submatrix σ σ ∈
          SignPattern.qualitativeClass (P₁.submatrix σ σ) := by
        simpa [Matrix.submatrix_submatrix] using hB
      exact (perm_mem_qualitativeClass_iff σ).mp hB'
    · rw [realEigCount_eq_of_charpoly_eq (charpoly_submatrix_perm σ.symm B), hk]
  | sig s =>
    refine ⟨fun ⟨A, hA, hk⟩ ↦ ⟨sigSimReal s A, sigSimReal_mem_qualitativeClass s hA, ?_⟩,
      fun ⟨B, hB, hk⟩ ↦ ⟨sigSimReal s B, ?_, ?_⟩⟩
    · rw [realEigCount_eq_of_charpoly_eq (charpoly_sigSimReal s A), hk]
    · simpa [sigSim_sigSim] using sigSimReal_mem_qualitativeClass s hB
    · rw [realEigCount_eq_of_charpoly_eq (charpoly_sigSimReal s B), hk]
  | neg =>
    refine ⟨fun ⟨A, hA, hk⟩ ↦ ⟨-A, neg_mem_qualitativeClass_neg hA, ?_⟩,
      fun ⟨B, hB, hk⟩ ↦ ⟨-B, by simpa using neg_mem_qualitativeClass_neg hB, ?_⟩⟩
    · simpa [eigFreq_def, hk] using congrArg Prod.fst (eigFreq_neg A)
    · simpa [eigFreq_def, hk] using congrArg Prod.fst (eigFreq_neg B)
  | transpose =>
    refine ⟨fun ⟨A, hA, hk⟩ ↦ ⟨Aᵀ, transpose_mem_qualitativeClass_transpose hA, ?_⟩,
      fun ⟨B, hB, hk⟩ ↦ ⟨Bᵀ, by simpa using transpose_mem_qualitativeClass_transpose hB, ?_⟩⟩
    · simpa [eigFreq_def, hk] using congrArg Prod.fst (eigFreq_transpose A)
    · simpa [eigFreq_def, hk] using congrArg Prod.fst (eigFreq_transpose B)

private lemma equivStep_preserves_nonrealEigFreq_range [Fintype ι] [DecidableEq ι]
    {P₁ P₂ : SignPattern ι} (hstep : EquivStep P₁ P₂) (k : ℕ) :
    (∃ A ∈ P₁.qualitativeClass, nonrealEigCount A = k) ↔
      (∃ B ∈ P₂.qualitativeClass, nonrealEigCount B = k) := by
  have hiff := equivStep_preserves_eigFreq_range hstep (Fintype.card ι - k)
  refine ⟨fun ⟨A, hA, hk⟩ ↦ ?_, fun ⟨B, hB, hk⟩ ↦ ?_⟩
  · have hsumA := realEigCount_add_nonrealEigCount A
    obtain ⟨B, hB, hBr⟩ := hiff.mp ⟨A, hA, by omega⟩
    exact ⟨B, hB, by have hsumB := realEigCount_add_nonrealEigCount B; omega⟩
  · have hsumB := realEigCount_add_nonrealEigCount B
    obtain ⟨A, hA, hAr⟩ := hiff.mpr ⟨B, hB, by omega⟩
    exact ⟨A, hA, by have hsumA := realEigCount_add_nonrealEigCount A; omega⟩

private lemma equivStep_preserves_isKConsistent [Fintype ι] [DecidableEq ι]
    {P₁ P₂ : SignPattern ι} (hstep : EquivStep P₁ P₂) (k : ℕ) :
    P₁.IsKConsistent k ↔ P₂.IsKConsistent k := by
  rw [isKConsistent_def, isKConsistent_def]
  have hiff := equivStep_preserves_eigFreq_range hstep
  constructor
  · intro h B hB
    obtain ⟨A, hA, hAr⟩ := (hiff (realEigCount B)).mpr ⟨B, hB, rfl⟩
    exact hAr.symm.trans (h A hA)
  · intro h A hA
    obtain ⟨B, hB, hBr⟩ := (hiff (realEigCount A)).mp ⟨A, hA, rfl⟩
    exact hBr.symm.trans (h B hB)

private lemma equivStep_preserves_requiresUniqueInertia [Fintype ι] [DecidableEq ι]
    {P₁ P₂ : SignPattern ι} (hstep : EquivStep P₁ P₂) :
    P₁.RequiresUniqueInertia ↔ P₂.RequiresUniqueInertia := by
  rw [requiresUniqueInertia_def, requiresUniqueInertia_def]
  cases hstep with
  | perm σ =>
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, fun B hB ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, fun A hA ↦ ?_⟩⟩
    · have hB' : B.submatrix σ.symm σ.symm ∈ P₁.qualitativeClass :=
        (perm_mem_qualitativeClass_iff σ).mp (by simpa [Matrix.submatrix_submatrix] using hB)
      rw [← spectralInertia_eq_of_charpoly_eq (charpoly_submatrix_perm σ.symm B)]
      exact ht _ hB'
    · rw [← spectralInertia_eq_of_charpoly_eq (charpoly_submatrix_perm σ A)]
      exact ht _ (perm_mem_qualitativeClass σ hA)
  | sig s =>
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, fun B hB ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, fun A hA ↦ ?_⟩⟩
    · have hB' : sigSimReal s B ∈ P₁.qualitativeClass := by
        simpa [sigSim_sigSim] using sigSimReal_mem_qualitativeClass s hB
      rw [← spectralInertia_eq_of_charpoly_eq (charpoly_sigSimReal s B)]
      exact ht _ hB'
    · rw [← spectralInertia_eq_of_charpoly_eq (charpoly_sigSimReal s A)]
      exact ht _ (sigSimReal_mem_qualitativeClass s hA)
  | neg =>
    constructor
    · rintro ⟨⟨p, q, r⟩, ht⟩
      refine ⟨(q, p, r), fun B hB ↦ ?_⟩
      have hnegB : -B ∈ P₁.qualitativeClass := by simpa using neg_mem_qualitativeClass_neg hB
      have hBn : spectralInertia (-B) = (p, q, r) := ht (-B) hnegB
      rw [spectralInertia_def, Prod.mk.injEq, Prod.mk.injEq] at hBn
      have hin := spectralInertia_neg (-B)
      simp only [neg_neg, hBn.1, hBn.2.1, hBn.2.2] at hin
      exact hin
    · rintro ⟨⟨p, q, r⟩, ht⟩
      refine ⟨(q, p, r), fun A hA ↦ ?_⟩
      have hnA : spectralInertia (-A) = (p, q, r) := ht (-A) (neg_mem_qualitativeClass_neg hA)
      rw [spectralInertia_neg, Prod.mk.injEq, Prod.mk.injEq] at hnA
      rw [spectralInertia_def, hnA.1, hnA.2.1, hnA.2.2]
  | transpose =>
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, fun B hB ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, fun A hA ↦ ?_⟩⟩
    · rw [← spectralInertia_transpose B]
      exact ht Bᵀ (by simpa using transpose_mem_qualitativeClass_transpose hB)
    · rw [← spectralInertia_transpose A]
      exact ht Aᵀ (transpose_mem_qualitativeClass_transpose hA)

private lemma equiv_preserves_eigCount_sets [Fintype ι] [DecidableEq ι]
    {P Q : SignPattern ι} (h : Equiv P Q) :
    {k | ∃ A ∈ P.qualitativeClass, realEigCount A = k} =
      {k | ∃ B ∈ Q.qualitativeClass, realEigCount B = k} ∧
    {k | ∃ A ∈ P.qualitativeClass, nonrealEigCount A = k} =
      {k | ∃ B ∈ Q.qualitativeClass, nonrealEigCount B = k} := by
  rw [equiv_def] at h
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | rel _ _ hstep =>
    exact ⟨Set.ext fun k ↦ equivStep_preserves_eigFreq_range hstep k,
      Set.ext fun k ↦ equivStep_preserves_nonrealEigFreq_range hstep k⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

section SpectralEquiv

variable [Fintype ι] [DecidableEq ι]

/-- Equivalent sign patterns are `k`-consistent for the exact same values of `k`. -/
theorem equiv_preserves_isKConsistent {P Q : SignPattern ι} (h : Equiv P Q) (k : ℕ) :
    P.IsKConsistent k ↔ Q.IsKConsistent k := by
  rw [equiv_def] at h
  induction h with
  | refl => exact Iff.rfl
  | rel _ _ hstep => exact equivStep_preserves_isKConsistent hstep k
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Equivalent sign patterns are consistent together. -/
theorem equiv_preserves_isConsistent {P Q : SignPattern ι} (h : Equiv P Q) :
    P.IsConsistent ↔ Q.IsConsistent := by
  simp only [isConsistent_def]
  exact exists_congr fun k ↦ equiv_preserves_isKConsistent h k

/-- Equivalent sign patterns have the same maximum real eigenvalue count. -/
theorem equiv_preserves_maxRealEig {P Q : SignPattern ι} (h : Equiv P Q) :
    P.maxRealEig = Q.maxRealEig := by
  rw [maxRealEig_def, maxRealEig_def, (equiv_preserves_eigCount_sets h).1]

/-- Equivalent sign patterns have the same maximum nonreal eigenvalue count. -/
theorem equiv_preserves_maxNonrealEig {P Q : SignPattern ι} (h : Equiv P Q) :
    P.maxNonrealEig = Q.maxNonrealEig := by
  rw [maxNonrealEig_def, maxNonrealEig_def, (equiv_preserves_eigCount_sets h).2]

/-- Equivalent sign patterns require a unique inertia together. -/
theorem equiv_preserves_requiresUniqueInertia {P Q : SignPattern ι} (h : Equiv P Q) :
    P.RequiresUniqueInertia ↔ Q.RequiresUniqueInertia := by
  rw [equiv_def] at h
  induction h with
  | refl => exact Iff.rfl
  | rel _ _ hstep => exact equivStep_preserves_requiresUniqueInertia hstep
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end SpectralEquiv

end EquivInvariance

/-! ### Maximal-count criterion for consistency -/

section MaxSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every sign pattern `P` on `ι`, the sum of the maximal real and maximal nonreal eigenvalue
counts is at least `Fintype.card ι`. -/
theorem card_le_maxRealEig_add_maxNonrealEig (P : SignPattern ι) :
    Fintype.card ι ≤ P.maxRealEig + P.maxNonrealEig := by
  obtain ⟨A, hA⟩ := P.qualitativeClass_nonempty
  have hsum := realEigCount_add_nonrealEigCount A
  have hr := P.realEigCount_le_maxRealEig hA
  have hc := P.nonrealEigCount_le_maxNonrealEig hA
  omega

/-- A sign pattern `P` is consistent if and only if `P.maxRealEig + P.maxNonrealEig` equals
`Fintype.card ι`. -/
theorem isConsistent_iff_maxRealEig_add_maxNonrealEig_eq (P : SignPattern ι) :
    P.IsConsistent ↔ P.maxRealEig + P.maxNonrealEig = Fintype.card ι := by
  simp only [isConsistent_def, isKConsistent_def]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨A, hA, hAr⟩ := P.exists_realEigCount_eq_maxRealEig
    obtain ⟨B, hB, hBc⟩ := P.exists_nonrealEigCount_eq_maxNonrealEig
    have hkA := hk A hA
    have hkB := hk B hB
    have hsumB := realEigCount_add_nonrealEigCount B
    omega
  · intro heq
    refine ⟨P.maxRealEig, fun A hA ↦ ?_⟩
    have hsum := realEigCount_add_nonrealEigCount A
    have hr := P.realEigCount_le_maxRealEig hA
    have hc := P.nonrealEigCount_le_maxNonrealEig hA
    omega

/-- If `Fintype.card ι < P.maxRealEig + P.maxNonrealEig`, then `P` is not consistent. -/
theorem not_isConsistent_of_card_lt_add {P : SignPattern ι}
    (hlt : Fintype.card ι < P.maxRealEig + P.maxNonrealEig) : ¬ P.IsConsistent := by
  rw [isConsistent_iff_maxRealEig_add_maxNonrealEig_eq]
  omega

/-- If a sign pattern on `ι` is `k`-consistent, then `k ≤ Fintype.card ι` and `Fintype.card ι - k`
is even. -/
theorem even_card_sub_of_isKConsistent {P : SignPattern ι} {k : ℕ} (hk : P.IsKConsistent k) :
    k ≤ Fintype.card ι ∧ Even (Fintype.card ι - k) := by
  rw [isKConsistent_def] at hk
  obtain ⟨A, hA⟩ := P.qualitativeClass_nonempty
  have hAr : realEigCount A = k := hk A hA
  have hsum := realEigCount_add_nonrealEigCount A
  have heven := even_nonrealEigCount A
  have hsub : Fintype.card ι - k = nonrealEigCount A := by omega
  exact ⟨by omega, hsub ▸ heven⟩

/-- Every `2`-consistent sign pattern has even order at least `2`. -/
theorem even_card_of_isKConsistent_two {P : SignPattern ι} (h2 : P.IsKConsistent 2) :
    Even (Fintype.card ι) ∧ 2 ≤ Fintype.card ι := by
  obtain ⟨hle, hsub⟩ := even_card_sub_of_isKConsistent h2
  have hcard : Fintype.card ι = (Fintype.card ι - 2) + 2 := by omega
  rw [hcard]
  exact ⟨hsub.add (by decide : Even 2), by omega⟩

end MaxSum

/-! ### Spectral criteria for unique inertia and consistency -/

section SpectralCriteria

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lin--Olesky--van den Driessche criterion**: a sign pattern requires a unique inertia if and
only if `zeroRealPartEigCount A` is constant over all `A ∈ Q(P)`. -/
theorem requiresUniqueInertia_iff_zeroRealPartEigCount_const (P : SignPattern ι) :
    P.RequiresUniqueInertia ↔ ∃ c, ∀ A ∈ P.qualitativeClass, zeroRealPartEigCount A = c := by
  rw [requiresUniqueInertia_def]
  constructor
  · rintro ⟨⟨p, q, r⟩, ht⟩
    refine ⟨r, fun A hA ↦ ?_⟩
    have h := ht A hA
    rw [spectralInertia_def, Prod.mk.injEq, Prod.mk.injEq] at h
    exact h.2.2
  · rintro ⟨c, hc⟩
    obtain ⟨A₀, hA₀⟩ := P.qualitativeClass_nonempty
    refine ⟨spectralInertia A₀, fun B hB ↦ ?_⟩
    refine eq_of_isConnected_of_locally_const P.isConnected_qualitativeClass
      spectralInertia (fun A hA ↦ ?_) hA₀ hB
    obtain ⟨δ, hδ, hsep, hre, _⟩ := exists_pos_radius_separating_complexRoots A
    obtain ⟨U, hU, hball⟩ := exists_nhds_countP_complexRoots_mem_ball A hδ hsep
    refine ⟨U, hU, fun M ⟨hMU, hMP⟩ ↦ ?_⟩
    have hMball := (hball M hMU).1
    have hpos_le : posRealPartEigCount A ≤ posRealPartEigCount M := by
      rw [posRealPartEigCount_def, posRealPartEigCount_def]
      refine le_countP_of_complexRoots_ball hsep hMball fun z hz hre_pos w _ hw ↦ ?_
      have hlt := hre z hz (ne_of_gt hre_pos)
      rw [abs_of_pos hre_pos] at hlt
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hre_abs : |w.re - z.re| < δ :=
        lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hw
      rw [abs_sub_lt_iff] at hre_abs
      linarith
    have hneg_le : negRealPartEigCount A ≤ negRealPartEigCount M := by
      rw [negRealPartEigCount_def, negRealPartEigCount_def]
      refine le_countP_of_complexRoots_ball hsep hMball fun z hz hre_neg w _ hw ↦ ?_
      have hlt := hre z hz (ne_of_lt hre_neg)
      rw [abs_of_neg hre_neg] at hlt
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hre_abs : |w.re - z.re| < δ :=
        lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hw
      rw [abs_sub_lt_iff] at hre_abs
      linarith
    have hzeroA : zeroRealPartEigCount A = c := hc A hA
    have hzeroM : zeroRealPartEigCount M = c := hc M hMP
    have hsumA := posRealPartEigCount_add_negRealPartEigCount_add_zeroRealPartEigCount A
    have hsumM := posRealPartEigCount_add_negRealPartEigCount_add_zeroRealPartEigCount M
    rw [spectralInertia_def, spectralInertia_def, Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩

/-- **Eschenbach--Hall--Li criterion**: if a sign pattern `P` does not allow repeated real
eigenvalues, then `P` is consistent. -/
theorem isConsistent_of_not_allowsRepeatedRealEig (P : SignPattern ι)
    (hno : ¬ P.AllowsRepeatedRealEig) : P.IsConsistent := by
  classical
  rw [allowsRepeatedRealEig_def] at hno
  rw [isConsistent_def]
  obtain ⟨A₀, hA₀⟩ := P.qualitativeClass_nonempty
  refine ⟨realEigCount A₀, ?_⟩
  rw [isKConsistent_def]
  intro B hB
  refine eq_of_isConnected_of_locally_const P.isConnected_qualitativeClass
    realEigCount (fun A hA ↦ ?_) hA₀ hB
  obtain ⟨δ, hδ, hsep, _, him⟩ := exists_pos_radius_separating_complexRoots A
  obtain ⟨U, hU, hball⟩ := exists_nhds_countP_complexRoots_mem_ball A hδ hsep
  refine ⟨U, hU, fun M ⟨hMU, _⟩ ↦ ?_⟩
  have hMball := (hball M hMU).1
  have hnoA : ∀ r : ℝ, A.charpoly.rootMultiplicity r < 2 := by
    intro r
    by_contra hle
    exact hno ⟨A, hA, r, not_lt.mp hle⟩
  have hsimple : ∀ z ∈ complexRoots A, z.im = 0 → Multiset.count z (complexRoots A) = 1 := by
    intro z hz him0
    have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simp [him0])
    have hlt : A.charpoly.rootMultiplicity z.re < 2 := hnoA z.re
    rw [rootMultiplicity_eq_count_complexRoots, hz_real] at hlt
    have hpos : 0 < Multiset.count z (complexRoots A) := Multiset.count_pos.mpr hz
    omega
  have hreal_le : realEigCount A ≤ realEigCount M := by
    rw [realEigCount_def, realEigCount_def]
    refine le_countP_of_complexRoots_ball hsep hMball fun z hz him0 w hw_mem hw_ball ↦ ?_
    have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simp [him0])
    have hcnt1 : @Multiset.countP ℂ (· ∈ Metric.ball (z.re : ℂ) δ) (Classical.decPred _)
        (complexRoots M) = 1 := by
      rw [hz_real, hMball z hz]
      exact hsimple z hz him0
    obtain ⟨ζ, _, _, _, huniq⟩ := exists_real_root_in_ball_of_count_eq_one M hcnt1
    have hw_eq : w = (ζ : ℂ) := huniq w hw_mem (hz_real.symm ▸ hw_ball)
    simp [hw_eq]
  have hnon_le : nonrealEigCount A ≤ nonrealEigCount M := by
    rw [nonrealEigCount_def, nonrealEigCount_def]
    refine le_countP_of_complexRoots_ball hsep hMball fun z hz him_nz w _ hw him0 ↦ ?_
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have him_abs : |z.im| ≤ ‖w - z‖ := by
      simpa [him0, Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    linarith [him z hz him_nz]
  have hsumA := realEigCount_add_nonrealEigCount A
  have hsumM := realEigCount_add_nonrealEigCount M
  omega

end SpectralCriteria

/-! ### `4 × 4` symmetric star witness for failure of the converse -/

section StarCounterexample

/-- The `4 × 4` zero-diagonal symmetric star sign pattern centered at `0`. -/
@[expose]
def pStar4 : SignPattern (Fin 4) :=
  Matrix.of fun i j ↦ if i ≠ j ∧ (i = 0 ∨ j = 0) then 1 else 0

theorem pStar4_def :
    pStar4 =
      Matrix.of (fun i j : Fin 4 ↦ if i ≠ j ∧ (i = 0 ∨ j = 0) then (1 : SignType) else 0) :=
  rfl

@[grind =]
theorem pStar4_apply (i j : Fin 4) :
    pStar4 i j = if i ≠ j ∧ (i = 0 ∨ j = 0) then 1 else 0 := rfl

/-- `pStar4` has zero diagonal. -/
theorem pStar4_isZeroDiag : pStar4.IsZeroDiag := by
  rw [isZeroDiag_def]
  intro i
  simp [pStar4_apply]

/-- `pStar4` is irreducible. -/
theorem pStar4_isIrreducible : pStar4.IsIrreducible := by
  rw [isIrreducible_iff]
  intro i j
  have hi0 : Relation.ReflTransGen (fun u v ↦ pStar4 u v ≠ 0) i 0 := by
    by_cases hi : i = 0
    · subst hi; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [pStar4_apply, hi])
  have h0j : Relation.ReflTransGen (fun u v ↦ pStar4 u v ≠ 0) 0 j := by
    by_cases hj : j = 0
    · subst hj; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [pStar4_apply, Ne.symm hj])
  exact hi0.trans h0j

/-- `pStar4` is a tree sign pattern. -/
theorem pStar4_isTree : pStar4.IsTree := by
  rw [isTree_def, isCombinatoriallySymmetric_def]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [pStar4_apply], ?_⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : pStar4.graph.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
    have hu0 : pStar4.graph.Reachable u 0 := by
      by_cases hu : u = 0
      · subst hu; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by simp [pStar4_apply, hu, Ne.symm hu])
    have h0v : pStar4.graph.Reachable 0 v := by
      by_cases hv : v = 0
      · subst hv; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by simp [pStar4_apply, hv, Ne.symm hv])
    exact hu0.trans h0v
  refine ⟨hconn, ?_⟩
  classical
  have hedge : pStar4.graph.edgeFinset = {s(0, 1), s(0, 2), s(0, 3)} := by
    ext e
    induction e using Sym2.ind with | _ a b
    fin_cases a <;> fin_cases b <;> simp [pStar4_apply]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge]
  decide

private lemma charpoly_of_mem_pStar4 {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ pStar4.qualitativeClass) :
    A.charpoly = X ^ 2 * (X ^ 2 - C (A 0 1 * A 1 0 + A 0 2 * A 2 0 + A 0 3 * A 3 0)) ∧
      0 < A 0 1 * A 1 0 + A 0 2 * A 2 0 + A 0 3 * A 3 0 := by
  have hz : ∀ i j : Fin 4, (i = j ∨ (i ≠ 0 ∧ j ≠ 0)) → A i j = 0 := by
    intro i j hij
    refine sign_eq_zero_iff.mp ?_
    have hP : pStar4 i j = 0 := by
      rw [pStar4_apply]
      rcases hij with rfl | ⟨hi, hj⟩
      · simp
      · simp [hi, hj]
    rw [← hP]; exact hA i j
  have hpos : ∀ i : Fin 4, i ≠ 0 → 0 < A 0 i ∧ 0 < A i 0 := fun i hi ↦
    ⟨sign_eq_one_iff.mp (by simpa [pStar4_apply, hi, Ne.symm hi] using hA 0 i),
      sign_eq_one_iff.mp (by simpa [pStar4_apply, hi] using hA i 0)⟩
  have h1 := hpos 1 (by decide); have h2 := hpos 2 (by decide); have h3 := hpos 3 (by decide)
  refine ⟨?_, by linarith [mul_pos h1.1 h1.2, mul_pos h2.1 h2.2, mul_pos h3.1 h3.2]⟩
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Fin.zero_succAbove, Fin.reduceSucc,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl, show (3 : Fin 4).val = 3 from rfl]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, hz 0 0 (Or.inl rfl),
    hz 1 1 (Or.inl rfl), hz 1 2 (Or.inr ⟨by decide, by decide⟩),
    hz 1 3 (Or.inr ⟨by decide, by decide⟩), hz 2 1 (Or.inr ⟨by decide, by decide⟩),
    hz 2 2 (Or.inl rfl), hz 2 3 (Or.inr ⟨by decide, by decide⟩),
    hz 3 1 (Or.inr ⟨by decide, by decide⟩), hz 3 2 (Or.inr ⟨by decide, by decide⟩),
    hz 3 3 (Or.inl rfl), map_zero, sub_zero, ne_eq, Fin.reduceEq, not_false_eq_true,
    pow_zero, one_mul, pow_one, neg_mul, map_add, map_mul]
  ring

/-- `pStar4` is `4`-consistent: every realization has four real eigenvalues `0, 0, ±√c`. -/
theorem pStar4_isKConsistent : pStar4.IsKConsistent 4 := by
  rw [isKConsistent_def]
  intro A hA
  obtain ⟨hcp, hc⟩ := charpoly_of_mem_pStar4 hA
  set c : ℝ := A 0 1 * A 1 0 + A 0 2 * A 2 0 + A 0 3 * A 3 0
  have hmap : A.charpoly.map (algebraMap ℝ ℂ) =
      X * X * (X - C ((Real.sqrt c : ℝ) : ℂ)) * (X - C (-((Real.sqrt c : ℝ) : ℂ))) := by
    rw [hcp]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    have hsq : (algebraMap ℝ ℂ) c = ((Real.sqrt c : ℝ) : ℂ) ^ 2 := by
      rw [← Real.sq_sqrt hc.le]
      simp
    rw [hsq, map_pow, map_neg]
    ring
  have hroots : complexRoots A =
      {(0 : ℂ), (0 : ℂ), ((Real.sqrt c : ℝ) : ℂ), -((Real.sqrt c : ℝ) : ℂ)} := by
    rw [complexRoots_def, hmap]
    have hnz₁ : X ≠ (0 : ℂ[X]) := Polynomial.X_ne_zero
    have hnz₂ : X - C ((Real.sqrt c : ℝ) : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hnz₃ : X - C (-((Real.sqrt c : ℝ) : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hnz₁ hnz₁) hnz₂) hnz₃),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hnz₁ hnz₁) hnz₂),
      Polynomial.roots_mul (mul_ne_zero hnz₁ hnz₁),
      Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [realEigCount_def, hroots]
  change @Multiset.countP ℂ (fun z ↦ z.im = 0) (Classical.decPred _)
    ((0 : ℂ) ::ₘ (0 : ℂ) ::ₘ ((Real.sqrt c : ℝ) : ℂ) ::ₘ (-((Real.sqrt c : ℝ) : ℂ)) ::ₘ 0) = 4
  rw [@Multiset.countP_cons _ _ (Classical.decPred _),
    @Multiset.countP_cons _ _ (Classical.decPred _),
    @Multiset.countP_cons _ _ (Classical.decPred _),
    @Multiset.countP_cons _ _ (Classical.decPred _),
    Multiset.countP_zero]
  simp

/-- `pStar4` is consistent. -/
theorem pStar4_isConsistent : pStar4.IsConsistent :=
  (isConsistent_def pStar4).mpr ⟨4, pStar4_isKConsistent⟩

/-- `pStar4` allows a repeated real eigenvalue (`0` has algebraic multiplicity at least `2` for
every realization). -/
theorem pStar4_allowsRepeatedRealEig : pStar4.AllowsRepeatedRealEig := by
  rw [allowsRepeatedRealEig_def]
  refine ⟨pStar4.toRealMatrix, pStar4.toRealMatrix_mem_qualitativeClass, 0, ?_⟩
  obtain ⟨hcp, _⟩ := charpoly_of_mem_pStar4 pStar4.toRealMatrix_mem_qualitativeClass
  have hne : pStar4.toRealMatrix.charpoly ≠ 0 := pStar4.toRealMatrix.charpoly_monic.ne_zero
  rw [Polynomial.le_rootMultiplicity_iff hne, hcp, map_zero, sub_zero]
  exact dvd_mul_right _ _

end StarCounterexample

section TridiagonalConjecture

/-- **Tridiagonal Consistency Conjecture**: every zero-diagonal irreducible tridiagonal sign
pattern is consistent if and only if it requires a unique inertia. -/
def TridiagonalConsistencyConjecture : Prop :=
  ∀ {n : ℕ} (P : SignPattern (Fin n)),
    P.IsZeroDiag → P.IsTridiagonal → P.IsIrreducible →
      (P.IsConsistent ↔ P.RequiresUniqueInertia)

/-- Definitional characterization of `TridiagonalConsistencyConjecture`. -/
theorem tridiagonalConsistencyConjecture_def :
    TridiagonalConsistencyConjecture ↔
      ∀ {n : ℕ} (P : SignPattern (Fin n)),
        P.IsZeroDiag → P.IsTridiagonal → P.IsIrreducible →
          (P.IsConsistent ↔ P.RequiresUniqueInertia) := Iff.rfl

/-- Characterization of `TridiagonalConsistencyConjecture`. -/
theorem tridiagonalConsistencyConjecture_iff :
    TridiagonalConsistencyConjecture ↔
      ∀ {n : ℕ} (P : SignPattern (Fin n)),
        P.IsZeroDiag → P.IsTridiagonal → P.IsIrreducible →
          (P.IsConsistent ↔ P.RequiresUniqueInertia) := Iff.rfl

end TridiagonalConjecture

end SignPattern

end PaperLib.Matrix
