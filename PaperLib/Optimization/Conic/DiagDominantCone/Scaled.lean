module

public import PaperLib.Optimization.Conic.DiagDominantCone.Basic

/-!
# Scaled Diagonally Dominant Cones, Inner Duality, and Cone Regularity

This module constructs the scaled diagonally dominant (factor-width-two) proper cone
`PaperLib.ProperCone.sddCone` and its Frobenius inner dual `PaperLib.ProperCone.sddDualCone` in
`Matrix.SymmFrobenius ι`, proves closedness of `sddCone` via trace-bounded compactness, establishes
exact Frobenius inner duality and bipolarity, proves the primal–dual cone inclusion chain
`ddCone ι ≤ sddCone ι ≤ psdCone ι ≤ sddDualCone ι ≤ ddDualCone ι`, and establishes cone regularity
(salience and solidity) for all four cones under standard Lean axioms:

1. **Scaled diagonally dominant and dual scaled diagonally dominant cones**:
   `PaperLib.ProperCone.sddCone`, `PaperLib.ProperCone.sddDualCone`, and strict-order
   characterization `PaperLib.ProperCone.mem_sddDualCone_iff_lt`.
2. **Primal–dual cone inclusion chain and Frobenius inner duality**:
   `PaperLib.ProperCone.ddCone_le_sddCone`, `PaperLib.ProperCone.sddCone_le_psdCone`,
   `PaperLib.ProperCone.psdCone_le_sddDualCone`, `PaperLib.ProperCone.sddDualCone_le_ddDualCone`,
   `PaperLib.ProperCone.innerDual_sddCone`, and `PaperLib.ProperCone.innerDual_sddDualCone`.
3. **Cone regularity**:
   `PaperLib.ProperCone.isRegular_ddDualCone`, `PaperLib.ProperCone.isRegular_ddCone`,
   `PaperLib.ProperCone.isRegular_sddDualCone`, and `PaperLib.ProperCone.isRegular_sddCone`.

## Main definitions

- `PaperLib.ProperCone.sddCone`, `PaperLib.ProperCone.sddDualCone`.

## Main results

- `PaperLib.ProperCone.mem_sddDualCone_iff_lt`.
- `PaperLib.ProperCone.ddCone_le_sddCone`, `PaperLib.ProperCone.sddCone_le_psdCone`,
  `PaperLib.ProperCone.psdCone_le_sddDualCone`, `PaperLib.ProperCone.sddDualCone_le_ddDualCone`,
  `PaperLib.ProperCone.innerDual_sddCone`, `PaperLib.ProperCone.innerDual_sddDualCone`.
- `PaperLib.ProperCone.isRegular_ddCone`, `PaperLib.ProperCone.isRegular_ddDualCone`,
  `PaperLib.ProperCone.isRegular_sddCone`, `PaperLib.ProperCone.isRegular_sddDualCone`.

## References

- A. A. Ahmadi and A. Majumdar, *DSOS and SDSOS Optimization: More Tractable Alternatives to Sum
  of Squares and Semidefinite Optimization*, SIAM J. Appl. Algebra Geom. (2019),
  DOI `10.1137/18m118935x`.
- G. Blekherman, P. A. Parrilo, and R. R. Thomas (eds.), *Semidefinite Optimization and Convex
  Algebraic Geometry*, Society for Industrial and Applied Mathematics, 2012,
  DOI `10.1137/1.9781611972290`.
- E. G. Boman, D. Chen, O. Parekh, and S. Toledo, *On factor width and symmetric H-matrices*,
  Linear Algebra Appl. (2005), DOI `10.1016/j.laa.2005.03.029`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
-/

public section

namespace PaperLib.ProperCone

section SDDCones
variable {ι : Type*} [Fintype ι]

/-- Evaluation of the quadratic form of `Y : Matrix.SymmFrobenius ι` on the two-coordinate vector
`a eᵢ + b eⱼ`. -/
private lemma inner_outerSelf_twoCoord [DecidableEq ι] (i j : ι) (a b : ℝ)
    (Y : _root_.Matrix.SymmFrobenius ι) :
    inner ℝ (_root_.Matrix.SymmFrobenius.outerSelf
      (WithLp.toLp 2 (a • Pi.single i (1 : ℝ) + b • Pi.single j 1))) Y =
      a ^ 2 * Y.toMatrix i i + 2 * a * b * Y.toMatrix i j + b ^ 2 * Y.toMatrix j j := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (a • Pi.single i (1 : ℝ) + b • Pi.single j 1)
  change inner ℝ (_root_.Matrix.SymmFrobenius.outerSelf v) Y = _
  rw [_root_.Matrix.SymmFrobenius.inner_outerSelf_left, dotProduct]
  have hv_app : ∀ k : ι, v.ofLp k =
      (if k = i then a else 0) + (if k = j then b else 0) := fun k ↦ by
    simp [v, Pi.single_apply]
  have hmul : ∀ k : ι, (Y.toMatrix.mulVec v.ofLp) k =
      a * Y.toMatrix k i + b * Y.toMatrix k j := fun k ↦ by
    simp only [_root_.Matrix.mulVec, dotProduct, hv_app, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hmul, hv_app]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [Y.toMatrix_apply_comm j i]
  ring

omit [Fintype ι] in
/-- Discriminant lemma: if `0 ≤ a ^ 2 * Yᵢᵢ + 2 a b Yᵢⱼ + b ^ 2 * Yⱼⱼ` for all `a, b : ℝ`, then
`0 ≤ Yᵢᵢ` and `Yᵢⱼ ^ 2 ≤ Yᵢᵢ * Yⱼⱼ`. -/
private lemma diag_nonneg_and_sq_le_of_twoCoord_nonneg {Y : _root_.Matrix.SymmFrobenius ι}
    {i j : ι}
    (hq : ∀ a b : ℝ,
      0 ≤ a ^ 2 * Y.toMatrix i i + 2 * a * b * Y.toMatrix i j + b ^ 2 * Y.toMatrix j j) :
    0 ≤ Y.toMatrix i i ∧ Y.toMatrix i j ^ 2 ≤ Y.toMatrix i i * Y.toMatrix j j := by
  have hii : 0 ≤ Y.toMatrix i i := by simpa using hq 1 0
  have hjj : 0 ≤ Y.toMatrix j j := by simpa using hq 0 1
  refine ⟨hii, ?_⟩
  rcases eq_or_lt_of_le hjj with hjj0 | hjj_pos
  · have h0 : Y.toMatrix i j = 0 := by
      by_contra hne
      have hval := hq 1 (-(Y.toMatrix i i + 1) / (2 * Y.toMatrix i j))
      rw [← hjj0] at hval
      have hcalc : 1 ^ 2 * Y.toMatrix i i +
          2 * 1 * (-(Y.toMatrix i i + 1) / (2 * Y.toMatrix i j)) * Y.toMatrix i j +
          (-(Y.toMatrix i i + 1) / (2 * Y.toMatrix i j)) ^ 2 * 0 = -1 := by
        field_simp [hne]; ring
      linarith
    rw [h0, ← hjj0]; norm_num
  · have hval := hq (Y.toMatrix j j) (-Y.toMatrix i j)
    have hcalc : (Y.toMatrix j j) ^ 2 * Y.toMatrix i i +
        2 * Y.toMatrix j j * (-Y.toMatrix i j) * Y.toMatrix i j +
        (-Y.toMatrix i j) ^ 2 * Y.toMatrix j j =
        Y.toMatrix j j * (Y.toMatrix i i * Y.toMatrix j j - Y.toMatrix i j ^ 2) := by ring
    rw [hcalc] at hval
    have hsub : 0 ≤ Y.toMatrix i i * Y.toMatrix j j - Y.toMatrix i j ^ 2 :=
      nonneg_of_mul_nonneg_right hval hjj_pos
    linarith

/-- Quadratic-form `2 × 2` principal minor inequality for positive semidefinite symmetric matrices:
if `X ∈ psdCone ι`, then `Xᵢᵢ ≥ 0` and `Xᵢⱼ ^ 2 ≤ Xᵢᵢ * Xⱼⱼ` for all `i, j : ι`. -/
private lemma sq_le_diag_mul_of_mem_psdCone {X : _root_.Matrix.SymmFrobenius ι}
    (hX : X ∈ _root_.ProperCone.psdCone ι) (i j : ι) :
    0 ≤ X.toMatrix i i ∧ X.toMatrix i j ^ 2 ≤ X.toMatrix i i * X.toMatrix j j := by
  classical
  refine diag_nonneg_and_sq_le_of_twoCoord_nonneg fun a b ↦ ?_
  rw [← inner_outerSelf_twoCoord i j a b X]
  exact _root_.ProperCone.inner_nonneg_of_mem_psdCone
    (_root_.ProperCone.outerSelf_mem_psdCone _) hX

/-- Frobenius norm of any positive semidefinite matrix is bounded above by its trace. -/
private lemma norm_le_trace_of_mem_psdCone {A : _root_.Matrix.SymmFrobenius ι}
    (hA : A ∈ _root_.ProperCone.psdCone ι) :
    ‖A‖ ≤ A.toMatrix.trace := by
  have htr_nn : 0 ≤ A.toMatrix.trace :=
    Finset.sum_nonneg fun i _ ↦ (sq_le_diag_mul_of_mem_psdCone hA i i).1
  have hsq : ‖A‖ ^ 2 ≤ A.toMatrix.trace ^ 2 := by
    rw [_root_.Matrix.SymmFrobenius.norm_sq_eq_sum_sq, _root_.Matrix.trace]
    calc ∑ i : ι, ∑ j : ι, A.toMatrix i j ^ 2
      _ ≤ ∑ i : ι, ∑ j : ι, A.toMatrix i i * A.toMatrix j j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (sq_le_diag_mul_of_mem_psdCone hA i j).2
      _ = (∑ i : ι, A.toMatrix i i) * ∑ j : ι, A.toMatrix j j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i : ι, A.toMatrix.diag i) ^ 2 := (sq _).symm
  rw [← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_sq htr_nn]
  exact Real.sqrt_le_sqrt hsq

end SDDCones

/-- The **scaled diagonally dominant (factor-width-two) proper cone**
`PaperLib.ProperCone.sddCone ι` in `Matrix.SymmFrobenius ι`, consisting of finite sums
`∑ p : ι × ι, M p` of positive semidefinite symmetric matrices `M p` supported on `{p.1, p.2}`. -/
@[expose] noncomputable def sddCone (ι : Type*) [Fintype ι] :
    _root_.ProperCone ℝ (_root_.Matrix.SymmFrobenius ι) where
  carrier := {X | ∃ M : ι × ι → _root_.Matrix.SymmFrobenius ι,
    (∀ p, M p ∈ _root_.ProperCone.psdCone ι ∧
      ∀ k l : ι, ((k ≠ p.1 ∧ k ≠ p.2) ∨ (l ≠ p.1 ∧ l ≠ p.2)) → (M p).toMatrix k l = 0) ∧
    X = ∑ p : ι × ι, M p}
  add_mem' {X Y} := by
    rintro ⟨MX, hMX, rfl⟩ ⟨MY, hMY, rfl⟩
    refine ⟨fun p ↦ MX p + MY p, fun p ↦ ⟨(_root_.ProperCone.psdCone ι).add_mem
      (hMX p).1 (hMY p).1,
      fun k l hkl ↦ by
        rw [map_add, _root_.Matrix.add_apply, (hMX p).2 k l hkl, (hMY p).2 k l hkl, add_zero]⟩,
      Finset.sum_add_distrib.symm⟩
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ ⟨(_root_.ProperCone.psdCone ι).zero_mem,
    fun _ _ _ ↦ by simp⟩, by simp⟩
  smul_mem' c {X} := by
    rintro ⟨M, hM, rfl⟩
    refine ⟨fun p ↦ (c : ℝ) • M p, fun p ↦ ⟨(_root_.ProperCone.psdCone ι).smul_mem (hM p).1 c.2,
      fun k l hkl ↦ by
        rw [map_smul, _root_.Matrix.smul_apply, smul_eq_mul, (hM p).2 k l hkl, mul_zero]⟩, ?_⟩
    change (c : ℝ) • ∑ p : ι × ι, M p = ∑ p : ι × ι, (c : ℝ) • M p
    exact Finset.smul_sum
  isClosed' := by
    rw [← isSeqClosed_iff_isClosed]
    intro Xs X hXs hlim
    choose Ms hMs hXs_eq using hXs
    have htr_cont : Continuous fun Z : _root_.Matrix.SymmFrobenius ι ↦ Z.toMatrix.trace := by
      simp only [_root_.Matrix.trace, _root_.Matrix.diag_apply]
      fun_prop
    have htr_lim : Filter.Tendsto (fun n ↦ (Xs n).toMatrix.trace) Filter.atTop
        (nhds X.toMatrix.trace) := htr_cont.continuousAt.tendsto.comp hlim
    obtain ⟨B, hB⟩ := htr_lim.isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    obtain ⟨N, hNB⟩ := hB
    let f_abs : ℕ → ℝ := fun m ↦ |(Xs m).toMatrix.trace|
    let R : ℝ := max (max B 0) (∑ m ∈ Finset.range N, f_abs m)
    have htr_le_R : ∀ n : ℕ, (Xs n).toMatrix.trace ≤ R := fun n ↦ by
      by_cases hn : N ≤ n
      · exact (hNB n hn).trans ((le_max_left B 0).trans (le_max_left _ _))
      · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
        have hle_sum : f_abs n ≤ ∑ m ∈ Finset.range N, f_abs m :=
          Finset.single_le_sum (f := f_abs) (fun m _ ↦ abs_nonneg _) hmem
        exact (le_abs_self _).trans (hle_sum.trans (le_max_right _ _))
    have hMs_norm : ∀ (n : ℕ) (q : ι × ι), ‖Ms n q‖ ≤ R := fun n q ↦ by
      have h1 : ‖Ms n q‖ ≤ (Ms n q).toMatrix.trace := norm_le_trace_of_mem_psdCone (hMs n q).1
      have htr_sum : (Xs n).toMatrix.trace = ∑ p : ι × ι, (Ms n p).toMatrix.trace := by
        rw [hXs_eq n, map_sum, _root_.Matrix.trace_sum]
      let g_tr : ι × ι → ℝ := fun p ↦ (Ms n p).toMatrix.trace
      have h2 : g_tr q ≤ ∑ p : ι × ι, g_tr p :=
        Finset.single_le_sum (f := g_tr)
          (fun p _ ↦ Finset.sum_nonneg fun i _ ↦ (sq_le_diag_mul_of_mem_psdCone (hMs n p).1 i i).1)
          (Finset.mem_univ q)
      exact h1.trans (h2.trans (htr_sum ▸ htr_le_R n))
    let Kprod : Set (ι × ι → _root_.Matrix.SymmFrobenius ι) :=
      Set.univ.pi fun _ ↦ Metric.closedBall (0 : _root_.Matrix.SymmFrobenius ι) R
    have hKprod_comp : IsCompact Kprod :=
      isCompact_univ_pi fun _ ↦ ProperSpace.isCompact_closedBall 0 R
    have hMs_mem : ∀ n : ℕ, Ms n ∈ Kprod := fun n q _ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hMs_norm n q
    obtain ⟨Mlim, -, φ, hφ_mono, hφ_lim⟩ := hKprod_comp.tendsto_subseq hMs_mem
    have hcoord_lim : ∀ p : ι × ι,
        Filter.Tendsto (fun n ↦ Ms (φ n) p) Filter.atTop (nhds (Mlim p)) :=
      fun p ↦ (continuous_apply p).tendsto Mlim |>.comp hφ_lim
    refine ⟨Mlim, fun p ↦ ⟨?_, ?_⟩, ?_⟩
    · exact (_root_.ProperCone.psdCone ι).isClosed.mem_of_tendsto (hcoord_lim p)
        (Filter.Eventually.of_forall fun n ↦ (hMs (φ n) p).1)
    · intro k l hkl
      have hev : Filter.Tendsto (fun n ↦ (Ms (φ n) p).toMatrix k l) Filter.atTop
          (nhds ((Mlim p).toMatrix k l)) :=
        (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply k l).tendsto (Mlim p) |>.comp
          (hcoord_lim p)
      have hzero : Filter.Tendsto (fun n ↦ (Ms (φ n) p).toMatrix k l) Filter.atTop (nhds 0) := by
        simpa only [(hMs (φ _) p).2 k l hkl] using tendsto_const_nhds
      exact tendsto_nhds_unique hev hzero
    · have hsum_cont :
          Continuous fun F : ι × ι → _root_.Matrix.SymmFrobenius ι ↦ ∑ p : ι × ι, F p := by
        fun_prop
      have hsum_lim : Filter.Tendsto (fun n ↦ ∑ p : ι × ι, Ms (φ n) p) Filter.atTop
          (nhds (∑ p : ι × ι, Mlim p)) := hsum_cont.tendsto Mlim |>.comp hφ_lim
      have hsub_lim : Filter.Tendsto (fun n ↦ Xs (φ n)) Filter.atTop (nhds X) :=
        hlim.comp hφ_mono.tendsto_atTop
      have heq_seq : (fun n ↦ Xs (φ n)) = fun n ↦ ∑ p : ι × ι, Ms (φ n) p :=
        funext fun n ↦ hXs_eq (φ n)
      exact tendsto_nhds_unique hsub_lim (heq_seq ▸ hsum_lim)

/-- Definitional carrier equality for `PaperLib.ProperCone.sddCone`. -/
lemma sddCone_def (ι : Type*) [Fintype ι] :
    (sddCone ι : Set (_root_.Matrix.SymmFrobenius ι)) =
      {X | ∃ M : ι × ι → _root_.Matrix.SymmFrobenius ι,
        (∀ p, M p ∈ _root_.ProperCone.psdCone ι ∧
          ∀ k l : ι, ((k ≠ p.1 ∧ k ≠ p.2) ∨ (l ≠ p.1 ∧ l ≠ p.2)) → (M p).toMatrix k l = 0) ∧
        X = ∑ p : ι × ι, M p} :=
  rfl

/-- Membership characterization for `PaperLib.ProperCone.sddCone`. -/
@[grind =] lemma mem_sddCone_iff {ι : Type*} [Fintype ι]
    {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ sddCone ι ↔ ∃ M : ι × ι → _root_.Matrix.SymmFrobenius ι,
      (∀ p, M p ∈ _root_.ProperCone.psdCone ι ∧
        ∀ k l : ι, ((k ≠ p.1 ∧ k ≠ p.2) ∨ (l ≠ p.1 ∧ l ≠ p.2)) → (M p).toMatrix k l = 0) ∧
      X = ∑ p : ι × ι, M p :=
  Iff.rfl

/-- The **dual scaled diagonally dominant proper cone** `PaperLib.ProperCone.sddDualCone ι` in
`Matrix.SymmFrobenius ι`, defined by `0 ≤ Xᵢᵢ` for all `i : ι` and `Xᵢⱼ ^ 2 ≤ Xᵢᵢ * Xⱼⱼ` for all
`i, j : ι`. -/
@[expose] noncomputable def sddDualCone (ι : Type*) [Fintype ι] :
    _root_.ProperCone ℝ (_root_.Matrix.SymmFrobenius ι) where
  carrier := {X | (∀ i : ι, 0 ≤ X.toMatrix i i) ∧
    ∀ i j : ι, X.toMatrix i j ^ 2 ≤ X.toMatrix i i * X.toMatrix j j}
  add_mem' {X Y} hX hY := by
    refine ⟨fun i ↦ add_nonneg (hX.1 i) (hY.1 i), fun i j ↦ ?_⟩
    simp only [map_add, _root_.Matrix.add_apply]
    have hx_abs : |X.toMatrix i j| ≤ √(X.toMatrix i i * X.toMatrix j j) :=
      Real.abs_le_sqrt (hX.2 i j)
    have hy_abs : |Y.toMatrix i j| ≤ √(Y.toMatrix i i * Y.toMatrix j j) :=
      Real.abs_le_sqrt (hY.2 i j)
    have hsum_abs : |X.toMatrix i j + Y.toMatrix i j| ≤
        √(X.toMatrix i i * X.toMatrix j j) + √(Y.toMatrix i i * Y.toMatrix j j) :=
      (abs_add_le _ _).trans (add_le_add hx_abs hy_abs)
    have hcs : (√(X.toMatrix i i * X.toMatrix j j) + √(Y.toMatrix i i * Y.toMatrix j j)) ^ 2 ≤
        (X.toMatrix i i + Y.toMatrix i i) * (X.toMatrix j j + Y.toMatrix j j) := by
      have hsq_nn : 0 ≤ (√(X.toMatrix i i * Y.toMatrix j j) -
          √(Y.toMatrix i i * X.toMatrix j j)) ^ 2 := sq_nonneg _
      have hprod1 : √(X.toMatrix i i * X.toMatrix j j) * √(Y.toMatrix i i * Y.toMatrix j j) =
          √(X.toMatrix i i * Y.toMatrix j j) * √(Y.toMatrix i i * X.toMatrix j j) := by
        rw [← Real.sqrt_mul (mul_nonneg (hX.1 i) (hX.1 j)),
          ← Real.sqrt_mul (mul_nonneg (hX.1 i) (hY.1 j))]
        congr 1; ring
      have h1 : √(X.toMatrix i i * X.toMatrix j j) ^ 2 = X.toMatrix i i * X.toMatrix j j :=
        Real.sq_sqrt (mul_nonneg (hX.1 i) (hX.1 j))
      have h2 : √(Y.toMatrix i i * Y.toMatrix j j) ^ 2 = Y.toMatrix i i * Y.toMatrix j j :=
        Real.sq_sqrt (mul_nonneg (hY.1 i) (hY.1 j))
      have h3 : √(X.toMatrix i i * Y.toMatrix j j) ^ 2 = X.toMatrix i i * Y.toMatrix j j :=
        Real.sq_sqrt (mul_nonneg (hX.1 i) (hY.1 j))
      have h4 : √(Y.toMatrix i i * X.toMatrix j j) ^ 2 = Y.toMatrix i i * X.toMatrix j j :=
        Real.sq_sqrt (mul_nonneg (hY.1 i) (hX.1 j))
      nlinarith [hsq_nn]
    calc (X.toMatrix i j + Y.toMatrix i j) ^ 2
      _ = |X.toMatrix i j + Y.toMatrix i j| ^ 2 := (sq_abs _).symm
      _ ≤ (√(X.toMatrix i i * X.toMatrix j j) + √(Y.toMatrix i i * Y.toMatrix j j)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
      _ ≤ (X.toMatrix i i + Y.toMatrix i i) * (X.toMatrix j j + Y.toMatrix j j) := hcs
  zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  smul_mem' c {X} hX := by
    change (∀ i : ι, 0 ≤ ((c : ℝ) • X).toMatrix i i) ∧
      ∀ i j : ι, ((c : ℝ) • X).toMatrix i j ^ 2 ≤
        ((c : ℝ) • X).toMatrix i i * ((c : ℝ) • X).toMatrix j j
    refine ⟨fun i ↦ by
        rw [map_smul, _root_.Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg c.2 (hX.1 i),
      fun i j ↦ ?_⟩
    simp only [map_smul, _root_.Matrix.smul_apply, smul_eq_mul]
    calc ((c : ℝ) * X.toMatrix i j) ^ 2
      _ = (c : ℝ) ^ 2 * X.toMatrix i j ^ 2 := by ring
      _ ≤ (c : ℝ) ^ 2 * (X.toMatrix i i * X.toMatrix j j) :=
          mul_le_mul_of_nonneg_left (hX.2 i j) (sq_nonneg _)
      _ = ((c : ℝ) * X.toMatrix i i) * ((c : ℝ) * X.toMatrix j j) := by ring
  isClosed' := by
    have h1 : IsClosed {X : _root_.Matrix.SymmFrobenius ι | ∀ i : ι, 0 ≤ X.toMatrix i i} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply i i)
    have h2 : IsClosed {X : _root_.Matrix.SymmFrobenius ι |
        ∀ i j : ι, X.toMatrix i j ^ 2 ≤ X.toMatrix i i * X.toMatrix j j} := by
      have heq : {X : _root_.Matrix.SymmFrobenius ι |
          ∀ i j : ι, X.toMatrix i j ^ 2 ≤ X.toMatrix i i * X.toMatrix j j} =
          ⋂ i : ι, ⋂ j : ι, {X : _root_.Matrix.SymmFrobenius ι |
            X.toMatrix i j ^ 2 ≤ X.toMatrix i i * X.toMatrix j j} := by ext X; simp
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le ?_ ?_
      · exact (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply i j).pow 2
      · exact (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply i i).mul
          (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply j j)
    exact h1.inter h2

/-- Definitional carrier equality for `PaperLib.ProperCone.sddDualCone`. -/
lemma sddDualCone_def (ι : Type*) [Fintype ι] :
    (sddDualCone ι : Set (_root_.Matrix.SymmFrobenius ι)) =
      {X | (∀ i : ι, 0 ≤ X.toMatrix i i) ∧
        ∀ i j : ι, X.toMatrix i j ^ 2 ≤ X.toMatrix i i * X.toMatrix j j} :=
  rfl

section SDDProperties
variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `PaperLib.ProperCone.sddDualCone`. -/
@[grind =] lemma mem_sddDualCone_iff {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ sddDualCone ι ↔
      (∀ i : ι, 0 ≤ X.toMatrix i i) ∧
        ∀ i j : ι, X.toMatrix i j ^ 2 ≤ X.toMatrix i i * X.toMatrix j j :=
  Iff.rfl

/-- Strict-order characterization of `PaperLib.ProperCone.sddDualCone ι` when `[LinearOrder ι]`. -/
theorem mem_sddDualCone_iff_lt [LinearOrder ι] {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ sddDualCone ι ↔
      (∀ i : ι, 0 ≤ X.toMatrix i i) ∧
        ∀ i j : ι, i < j → X.toMatrix i j ^ 2 ≤ X.toMatrix i i * X.toMatrix j j := by
  rw [mem_sddDualCone_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j _ ↦ h2 i j⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j ↦ ?_⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h2 i j hij
  · exact le_of_eq (sq _)
  · rw [X.toMatrix_apply_comm i j, mul_comm]
    exact h2 j i hji

/-- Inclusion `PaperLib.ProperCone.ddCone ι ≤ PaperLib.ProperCone.sddCone ι`: every diagonally
dominant matrix with nonnegative diagonal has factor width at most `2`. -/
theorem ddCone_le_sddCone [DecidableEq ι] : ddCone ι ≤ sddCone ι := by
  intro X hX
  rw [mem_ddCone_iff_sum_abs_le] at hX
  rw [mem_sddCone_iff]
  let sgn : ι → ι → ℝ := fun i j ↦ if 0 ≤ X.toMatrix i j then 1 else -1
  let M : ι × ι → _root_.Matrix.SymmFrobenius ι := fun p ↦
    if p.1 = p.2 then
      (X.toMatrix p.1 p.1 - ∑ j ∈ Finset.univ.erase p.1, |X.toMatrix p.1 j|) •
        _root_.Matrix.SymmFrobenius.symmSingle p.1 p.1
    else
      ((1 / 2 : ℝ) * |X.toMatrix p.1 p.2|) •
        _root_.Matrix.SymmFrobenius.outerSelf (signedPairVec p.1 p.2 (sgn p.1 p.2))
  refine ⟨M, fun p ↦ ⟨?_, ?_⟩, ?_⟩
  · dsimp [M]
    split_ifs with hp
    · exact (_root_.ProperCone.psdCone ι).smul_mem
        (_root_.ProperCone.symmSingle_self_mem_psdCone p.1) (sub_nonneg.mpr (hX p.1))
    · exact (_root_.ProperCone.psdCone ι).smul_mem
        (_root_.ProperCone.outerSelf_mem_psdCone _) (by positivity)
  · intro k l hkl
    dsimp [M]
    split_ifs with hp
    · rw [map_smul, _root_.Matrix.smul_apply, smul_eq_mul,
        _root_.Matrix.SymmFrobenius.toMatrix_symmSingle_self, _root_.Matrix.single_apply]
      have hne : ¬ (p.1 = k ∧ p.1 = l) := by
        rintro ⟨rfl, rfl⟩
        rcases hkl with ⟨hk1, _⟩ | ⟨hl1, _⟩
        · exact hk1 rfl
        · exact hl1 rfl
      simp [hne]
    · rw [map_smul, _root_.Matrix.smul_apply, smul_eq_mul,
        _root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
        signedPairVec_apply, signedPairVec_apply]
      rcases hkl with ⟨hk1, hk2⟩ | ⟨hl1, hl2⟩
      · simp [hk1, hk2]
      · simp [hl1, hl2]
  · have hbc : X = (∑ i : ι, (X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, |X.toMatrix i j|) •
          _root_.Matrix.SymmFrobenius.symmSingle i i) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          ((1 / 2 : ℝ) * |X.toMatrix i j|) •
            _root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j (sgn i j)) :=
      barker_carlson_eq X
    rw [hbc, Fintype.sum_prod_type]
    have hsplit : ∀ i : ι, ∑ j : ι, M (i, j) =
        M (i, i) + ∑ j ∈ Finset.univ.erase i, M (i, j) := fun i ↦
      (Finset.add_sum_erase Finset.univ (fun j ↦ M (i, j)) (Finset.mem_univ i)).symm
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [M]; simp only [↓reduceIte]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      dsimp [M]; simp only [hij, ↓reduceIte]

/-- Inclusion `PaperLib.ProperCone.sddCone ι ≤ ProperCone.psdCone ι`: every scaled diagonally
dominant matrix is positive semidefinite. -/
theorem sddCone_le_psdCone : sddCone ι ≤ _root_.ProperCone.psdCone ι := by
  rintro X ⟨M, hM, rfl⟩
  exact Submodule.sum_mem (_root_.ProperCone.psdCone ι).toPointedCone (fun p _ ↦ (hM p).1)

/-- Inclusion `ProperCone.psdCone ι ≤ PaperLib.ProperCone.sddDualCone ι`. -/
theorem psdCone_le_sddDualCone : _root_.ProperCone.psdCone ι ≤ sddDualCone ι := by
  intro X hX
  exact ⟨fun i ↦ (sq_le_diag_mul_of_mem_psdCone hX i i).1,
    fun i j ↦ (sq_le_diag_mul_of_mem_psdCone hX i j).2⟩

/-- Inclusion `PaperLib.ProperCone.sddDualCone ι ≤ PaperLib.ProperCone.ddDualCone ι`. -/
theorem sddDualCone_le_ddDualCone : sddDualCone ι ≤ ddDualCone ι := by
  intro X hX
  rw [mem_sddDualCone_iff] at hX
  rw [mem_ddDualCone_iff]
  intro i j
  have hsq : |2 * X.toMatrix i j| ^ 2 ≤ (X.toMatrix i i + X.toMatrix j j) ^ 2 := by
    rw [sq_abs]
    have hdiff : 0 ≤ (X.toMatrix i i - X.toMatrix j j) ^ 2 := sq_nonneg _
    nlinarith [hX.2 i j, hdiff]
  have habs : |2 * X.toMatrix i j| ≤ X.toMatrix i i + X.toMatrix j j := by
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (add_nonneg (hX.1 i) (hX.1 j))]
    exact Real.sqrt_le_sqrt hsq
  rw [abs_le] at habs
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- **Frobenius inner duality of the scaled diagonally dominant cone**:
`ProperCone.innerDual (sddCone ι : Set (Matrix.SymmFrobenius ι)) = sddDualCone ι`. -/
@[simp] theorem innerDual_sddCone :
    _root_.ProperCone.innerDual (sddCone ι : Set (_root_.Matrix.SymmFrobenius ι)) =
      sddDualCone ι := by
  classical
  ext Y
  rw [_root_.ProperCone.mem_innerDual, mem_sddDualCone_iff]
  refine ⟨fun hY ↦ ?_, fun ⟨hY_diag, hY_minor⟩ X hX ↦ ?_⟩
  · have hquad : ∀ (i j : ι) (a b : ℝ),
        0 ≤ a ^ 2 * Y.toMatrix i i + 2 * a * b * Y.toMatrix i j + b ^ 2 * Y.toMatrix j j := by
      intro i j a b
      rw [← inner_outerSelf_twoCoord i j a b Y]
      let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (a • Pi.single i (1 : ℝ) + b • Pi.single j 1)
      have hv_mem : _root_.Matrix.SymmFrobenius.outerSelf v ∈ sddCone ι := by
        rw [mem_sddCone_iff]
        refine ⟨fun p ↦ if p = (i, j) then _root_.Matrix.SymmFrobenius.outerSelf v else 0,
          fun p ↦ ?_, ?_⟩
        · dsimp only
          split_ifs with hp
          · subst hp
            refine ⟨_root_.ProperCone.outerSelf_mem_psdCone v, fun k l hkl ↦ ?_⟩
            rw [_root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
            rcases hkl with ⟨hk1, hk2⟩ | ⟨hl1, hl2⟩
            · simp [v, hk1, hk2]
            · simp [v, hl1, hl2]
          · exact ⟨(_root_.ProperCone.psdCone ι).zero_mem, fun _ _ _ ↦ by simp⟩
        · simp
      exact hY hv_mem
    exact ⟨fun i ↦ (diag_nonneg_and_sq_le_of_twoCoord_nonneg (hquad i i)).1,
      fun i j ↦ (diag_nonneg_and_sq_le_of_twoCoord_nonneg (hquad i j)).2⟩
  · obtain ⟨M, hM, rfl⟩ := hX
    rw [sum_inner]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    obtain ⟨hMp_psd, hMp_supp⟩ := hM p
    obtain ⟨i, j⟩ := p
    have hM_minor := sq_le_diag_mul_of_mem_psdCone hMp_psd
    rw [_root_.Matrix.SymmFrobenius.inner_eq_sum]
    by_cases hij : i = j
    · subst hij
      have hsingle : (∑ k : ι, ∑ l : ι, (M (i, i)).toMatrix k l * Y.toMatrix k l) =
          (M (i, i)).toMatrix i i * Y.toMatrix i i := by
        rw [Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun l _ ↦ by
            rw [hMp_supp k l (.inl ⟨hki, hki⟩), zero_mul])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
        rw [Finset.sum_eq_single i (fun l _ hli ↦ by
            rw [hMp_supp i l (.inr ⟨hli, hli⟩), zero_mul])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      rw [hsingle]
      exact mul_nonneg (hM_minor i i).1 (hY_diag i)
    · have hpair_sum : (∑ k : ι, ∑ l : ι, (M (i, j)).toMatrix k l * Y.toMatrix k l) =
          (M (i, j)).toMatrix i i * Y.toMatrix i i + (M (i, j)).toMatrix j j * Y.toMatrix j j +
            2 * (M (i, j)).toMatrix i j * Y.toMatrix i j := by
        let S : Finset ι := {i, j}
        have hrow : ∀ k : ι, k ∉ S →
            ∑ l : ι, (M (i, j)).toMatrix k l * Y.toMatrix k l = 0 := fun k hk ↦ by
          have hk' : k ≠ i ∧ k ≠ j := by simpa [S] using hk
          exact Finset.sum_eq_zero fun l _ ↦ by rw [hMp_supp k l (.inl hk'), zero_mul]
        have hcol : ∀ k : ι, ∀ l : ι, l ∉ S →
            (M (i, j)).toMatrix k l * Y.toMatrix k l = 0 := fun k l hl ↦ by
          have hl' : l ≠ i ∧ l ≠ j := by simpa [S] using hl
          rw [hMp_supp k l (.inr hl'), zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk ↦ hrow k hk)]
        have hinner_sub : ∀ k ∈ S, (∑ l : ι, (M (i, j)).toMatrix k l * Y.toMatrix k l) =
            ∑ l ∈ S, (M (i, j)).toMatrix k l * Y.toMatrix k l := fun k _ ↦
          (Finset.sum_subset (Finset.subset_univ S) (fun l _ hl ↦ hcol k l hl)).symm
        rw [Finset.sum_congr rfl hinner_sub]
        simp only [S, Finset.sum_pair hij, (M (i, j)).toMatrix_apply_comm j i,
          Y.toMatrix_apply_comm j i]
        ring
      rw [hpair_sum]
      have hM_abs :
          |(M (i, j)).toMatrix i j| ≤ √((M (i, j)).toMatrix i i * (M (i, j)).toMatrix j j) :=
        Real.abs_le_sqrt (hM_minor i j).2
      have hY_abs : |Y.toMatrix i j| ≤ √(Y.toMatrix i i * Y.toMatrix j j) :=
        Real.abs_le_sqrt (hY_minor i j)
      have hprod_le : |(M (i, j)).toMatrix i j * Y.toMatrix i j| ≤
          √((M (i, j)).toMatrix i i * Y.toMatrix i i) *
            √((M (i, j)).toMatrix j j * Y.toMatrix j j) := by
        rw [abs_mul]
        calc |(M (i, j)).toMatrix i j| * |Y.toMatrix i j|
          _ ≤ √((M (i, j)).toMatrix i i * (M (i, j)).toMatrix j j) *
                √(Y.toMatrix i i * Y.toMatrix j j) :=
              mul_le_mul hM_abs hY_abs (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = √((M (i, j)).toMatrix i i * Y.toMatrix i i) *
                √((M (i, j)).toMatrix j j * Y.toMatrix j j) := by
              rw [← Real.sqrt_mul (mul_nonneg (hM_minor i i).1 (hM_minor j j).1),
                ← Real.sqrt_mul (mul_nonneg (hM_minor i i).1 (hY_diag i))]
              congr 1; ring
      have hneg_le : -((M (i, j)).toMatrix i j * Y.toMatrix i j) ≤
          √((M (i, j)).toMatrix i i * Y.toMatrix i i) *
            √((M (i, j)).toMatrix j j * Y.toMatrix j j) :=
        (neg_le_abs _).trans hprod_le
      have hsq_diff : 0 ≤ (√((M (i, j)).toMatrix i i * Y.toMatrix i i) -
          √((M (i, j)).toMatrix j j * Y.toMatrix j j)) ^ 2 := sq_nonneg _
      have hs1 : √((M (i, j)).toMatrix i i * Y.toMatrix i i) ^ 2 =
          (M (i, j)).toMatrix i i * Y.toMatrix i i :=
        Real.sq_sqrt (mul_nonneg (hM_minor i i).1 (hY_diag i))
      have hs2 : √((M (i, j)).toMatrix j j * Y.toMatrix j j) ^ 2 =
          (M (i, j)).toMatrix j j * Y.toMatrix j j :=
        Real.sq_sqrt (mul_nonneg (hM_minor j j).1 (hY_diag j))
      nlinarith [hsq_diff]

/-- **Bipolar identity for the dual scaled diagonally dominant cone**:
`ProperCone.innerDual (sddDualCone ι : Set (Matrix.SymmFrobenius ι)) = sddCone ι`. -/
@[simp] theorem innerDual_sddDualCone :
    _root_.ProperCone.innerDual (sddDualCone ι : Set (_root_.Matrix.SymmFrobenius ι)) =
      sddCone ι := by
  rw [← innerDual_sddCone, _root_.ProperCone.innerDual_innerDual]

/-- `PaperLib.ProperCone.ddDualCone ι` is salient. -/
private lemma isSalient_ddDualCone : (ddDualCone ι).IsSalient := by
  intro X hX hnX
  ext i j
  have hi_nn : 0 ≤ X.toMatrix i i := diag_nonneg_of_mem_ddDualCone hX i
  have hi_np : X.toMatrix i i ≤ 0 := by
    have h := diag_nonneg_of_mem_ddDualCone hnX i
    rw [map_neg, _root_.Matrix.neg_apply] at h; linarith
  have hii : X.toMatrix i i = 0 := le_antisymm hi_np hi_nn
  have hj_nn : 0 ≤ X.toMatrix j j := diag_nonneg_of_mem_ddDualCone hX j
  have hj_np : X.toMatrix j j ≤ 0 := by
    have h := diag_nonneg_of_mem_ddDualCone hnX j
    rw [map_neg, _root_.Matrix.neg_apply] at h; linarith
  have hjj : X.toMatrix j j = 0 := le_antisymm hj_np hj_nn
  have habs := two_mul_abs_le_add_diag_of_mem_ddDualCone hX i j
  rw [hii, hjj, add_zero] at habs
  have h0 : |X.toMatrix i j| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  simp [abs_eq_zero.mp h0]

/-- `PaperLib.ProperCone.ddDualCone ι` is regular (salient and solid) in
`Matrix.SymmFrobenius ι`. -/
theorem isRegular_ddDualCone : (ddDualCone ι).IsRegular :=
  ⟨isSalient_ddDualCone,
    (_root_.ProperCone.isSolid_psdCone (n := ι)).mono
      (psdCone_le_sddDualCone.trans sddDualCone_le_ddDualCone)⟩

/-- `PaperLib.ProperCone.ddCone ι` is regular (salient and solid) in `Matrix.SymmFrobenius ι`. -/
theorem isRegular_ddCone [DecidableEq ι] : (ddCone ι).IsRegular := by
  rw [← innerDual_ddDualCone, _root_.ProperCone.isRegular_innerDual_iff]
  exact isRegular_ddDualCone

/-- `PaperLib.ProperCone.sddDualCone ι` is regular (salient and solid) in
`Matrix.SymmFrobenius ι`. -/
theorem isRegular_sddDualCone : (sddDualCone ι).IsRegular :=
  ⟨isSalient_ddDualCone.anti sddDualCone_le_ddDualCone,
    (_root_.ProperCone.isSolid_psdCone (n := ι)).mono psdCone_le_sddDualCone⟩

/-- `PaperLib.ProperCone.sddCone ι` is regular (salient and solid) in
`Matrix.SymmFrobenius ι`. -/
theorem isRegular_sddCone : (sddCone ι).IsRegular := by
  rw [← innerDual_sddDualCone, _root_.ProperCone.isRegular_innerDual_iff]
  exact isRegular_sddDualCone

end SDDProperties

end PaperLib.ProperCone
