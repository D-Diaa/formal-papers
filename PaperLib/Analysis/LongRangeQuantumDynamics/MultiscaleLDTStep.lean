module

public import PaperLib.Analysis.LongRangeQuantumDynamics.SchurCartanStep
public import PaperLib.Analysis.LongRangeQuantumDynamics.SemialgebraicLDT

import PaperLib.Analysis.LongRangeQuantumDynamics.CartanSublevel
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Single-Cube Holomorphic Schur–Cartan Multiscale LDT Step (1D)

Under standard Lean axioms, deterministic and holomorphic single-cube multiscale large-deviation
step in 1D, bridging
`CartanSublevel`, `SchurCartanStep`, and `SemialgebraicLDT`:

- Complex strip Lipschitz bounds for real-analytic $\mathbb{Z}^b$-periodic potentials via
  coordinatewise `dslope` and the Maximum Modulus Principle.
- Finite-box operator-matrix bridge identifying `(greenMatrix A V z)_{Λ, Λ}⁻¹` with `greenEntry`
  and bounding `‖greenOp‖` by `|Λ|` times the uniform entry bound.
- Full 4-block Schur-complement off-diagonal decay reconstruction on `latticeBox 1 N = G ∪ B` from
  exponential decay on `G` and a lower bound on `‖(schurComp M G B).det‖`.
- Single-cube Cartan + Schur-complement inductive step producing a small-measure bad set `E_bad`
  inside `cube(x_c, r/3)` off which `‖(schurComp M(x) G B).det‖ ≥ exp (m_low - H_cartan)`.

## Main declarations

- **Holomorphic strip Lipschitz bound**:
  `IsRealAnalyticPeriodic.exists_holomorphic_strip_lipschitz`.
- **Finite-box operator-matrix bridge**: `greenMatrix`, `greenMatrix_def`, `greenMatrix_apply`,
  `det_greenMatrix_ne_zero`, `greenMatrix_inv_eq_greenEntry`, `norm_greenOp_le_card_mul_entry`.
- **4-block Schur-complement reconstruction**: `norm_schurComp_entry_le_of_exp_decay`,
  `greenEntry_union_le_of_goodUnion_and_schurDet`.
- **Single-cube Schur–Cartan step**: `exists_cube_badSet_of_goodUnion_and_goodPoint`.
- **Non-vacuity witnesses**: `exists_holomorphic_strip_lipschitz_cos_two_pi_witness`,
  `greenMatrix_zero_inv_witness`, `exists_cube_badSet_const_potential_witness`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory Metric PaperLib.Analysis.LongRangeQuantumDynamics
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Dynamics

/-! ### 1. Holomorphic Strip Lipschitz Bound -/

private lemma norm_sub_le_of_differentiableOn_ball {g : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ}
    (hr : 0 < r) (hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ (2 * r)))
    (hg_bdd : ∀ z ∈ Metric.ball z₀ (2 * r), ‖g z‖ ≤ M) {z : ℂ} (hz : ‖z - z₀‖ ≤ r) :
    ‖g z - g z₀‖ ≤ (2 * M / r) * ‖z - z₀‖ := by
  by_cases hzz₀ : z = z₀
  · subst hzz₀; simp
  · have hnhds : Metric.ball z₀ (2 * r) ∈ 𝓝 z₀ :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
    have hq_diff : DifferentiableOn ℂ (dslope g z₀) (Metric.ball z₀ (2 * r)) :=
      (Complex.differentiableOn_dslope hnhds).2 hg_diff
    have hcl_sub : closure (Metric.ball z₀ r) ⊆ Metric.ball z₀ (2 * r) :=
      closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
    have hq_dcc : DiffContOnCl ℂ (dslope g z₀) (Metric.ball z₀ r) :=
      ⟨hq_diff.mono (Metric.ball_subset_ball (by linarith)), (hq_diff.mono hcl_sub).continuousOn⟩
    have hq_front : ∀ w ∈ frontier (Metric.ball z₀ r), ‖dslope g z₀ w‖ ≤ 2 * M / r := fun w hw ↦ by
      have hws : w ∈ Metric.sphere z₀ r := frontier_ball_subset_sphere hw
      have hw_dist : ‖w - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hws
      have hw_ne : w ≠ z₀ := fun h ↦ hr.ne' (by simpa [h] using hw_dist.symm)
      have hw_ball : w ∈ Metric.ball z₀ (2 * r) := by
        rw [Metric.mem_ball, dist_eq_norm, hw_dist]; linarith
      rw [dslope_of_ne g hw_ne, slope_def_field, norm_div, hw_dist]
      refine div_le_div_of_nonneg_right ?_ hr.le
      exact (norm_sub_le _ _).trans
        (by linarith [hg_bdd w hw_ball, hg_bdd z₀ (Metric.mem_ball_self (by positivity))])
    have hz_cl : z ∈ closure (Metric.ball z₀ r) := by
      rw [closure_ball z₀ hr.ne', Metric.mem_closedBall, dist_eq_norm]; exact hz
    have hq_z : ‖dslope g z₀ z‖ ≤ 2 * M / r :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hq_dcc hq_front hz_cl
    have hslope : g z - g z₀ = (z - z₀) * dslope g z₀ z := by
      rw [dslope_of_ne g hzz₀, slope_def_field, mul_div_cancel₀ _ (sub_ne_zero.2 hzz₀)]
    rw [hslope, norm_mul, mul_comm ‖z - z₀‖]
    exact mul_le_mul_of_nonneg_right hq_z (norm_nonneg _)

/-- **Holomorphic Strip Lipschitz Bound**: every real-analytic `ℤ^b`-periodic function `v` extends
to a bounded `ℤ^b`-periodic holomorphic function `V` on `{w | ∀ i, |(w i).im| < ρ}` that is
uniformly Lipschitz on `{w | ∀ i, |(w i).im| ≤ ρ / 2}` for `ℓ^∞` steps of size `δ ≤ ρ / 4`. -/
theorem IsRealAnalyticPeriodic.exists_holomorphic_strip_lipschitz {b : ℕ} {v : (Fin b → ℝ) → ℝ}
    (hv : IsRealAnalyticPeriodic b v) :
    ∃ ρ > 0, ∃ M > 0, ∃ L > 0, ∃ V : (Fin b → ℂ) → ℂ,
      DifferentiableOn ℂ V {w | ∀ i, |(w i).im| < ρ} ∧
      (∀ w, (∀ i, |(w i).im| < ρ) → ‖V w‖ ≤ M) ∧
      (∀ x : Fin b → ℝ, V (fun i ↦ (x i : ℂ)) = (v x : ℂ)) ∧
      (∀ (w : Fin b → ℂ) (n : Fin b → ℤ),
        (∀ i, |(w i).im| < ρ) → V (fun i ↦ w i + (n i : ℂ)) = V w) ∧
      (∀ (w₁ w₂ : Fin b → ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ ρ / 4 →
        (∀ i, |(w₁ i).im| ≤ ρ / 2) → (∀ i, |(w₂ i).im| ≤ ρ / 2) →
        (∀ i, ‖w₁ i - w₂ i‖ ≤ δ) → ‖V w₁ - V w₂‖ ≤ L * δ) := by
  obtain ⟨ρ, M₀, V, hρ, hM₀, hVdiff, hVbdd, hVreal, hVper⟩ := hv.exists_holomorphic_strip_extension
  let M : ℝ := M₀ + 1
  have hM : 0 < M := by dsimp only [M]; linarith
  let L : ℝ := 8 * (b : ℝ) * M / ρ + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have hstrip_open : IsOpen {w : Fin b → ℂ | ∀ i, |(w i).im| < ρ} := by
    rw [show {w : Fin b → ℂ | ∀ i, |(w i).im| < ρ} =
      Set.univ.pi fun _ : Fin b ↦ {z : ℂ | |z.im| < ρ} by ext w; simp]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  refine ⟨ρ, hρ, M, hM, L, hL, V, hVdiff,
    fun w hw ↦ (hVbdd w hw).trans (by dsimp only [M]; linarith), hVreal, hVper, ?_⟩
  intro w₁ w₂ δ hδ0 hδ_le hw₁_im hw₂_im hw_dist
  let u : ℕ → Fin b → ℂ := fun k i ↦ if i.1 < k then w₁ i else w₂ i
  have hu_im : ∀ (k : ℕ) (i : Fin b), |(u k i).im| ≤ ρ / 2 := fun k i ↦ by
    dsimp only [u]; split_ifs
    · exact hw₁_im i
    · exact hw₂_im i
  have hstep : ∀ k : ℕ, k ≤ b → ‖V (u k) - V (u 0)‖ ≤ (k : ℝ) * ((8 * M / ρ) * δ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < b := Nat.lt_of_succ_le hk
      let i₀ : Fin b := ⟨k, hk_lt⟩
      let g : ℂ → ℂ := fun z ↦ V (Function.update (u k) i₀ z)
      have hupd_strip : ∀ z ∈ Metric.ball (w₂ i₀) (2 * (ρ / 4)),
          ∀ j : Fin b, |((Function.update (u k) i₀ z) j).im| < ρ := by
        intro z hz j
        by_cases hj : j = i₀
        · subst hj
          rw [Function.update_self]
          have hdz : ‖z - w₂ i₀‖ < ρ / 2 := by
            have hz' := Metric.mem_ball.1 hz
            rw [dist_eq_norm] at hz'; linarith
          have him_diff : |z.im - (w₂ i₀).im| ≤ ‖z - w₂ i₀‖ := by
            simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w₂ i₀)
          have htri : |z.im| ≤ |(w₂ i₀).im| + |z.im - (w₂ i₀).im| := by
            simpa [add_sub_cancel] using abs_add_le (w₂ i₀).im (z.im - (w₂ i₀).im)
          linarith [hw₂_im i₀]
        · rw [Function.update_of_ne hj]
          linarith [hu_im k j]
      have hg_diff : DifferentiableOn ℂ g (Metric.ball (w₂ i₀) (2 * (ρ / 4))) := fun z hz ↦ by
        have hmem := hupd_strip z hz
        have hupd : DifferentiableAt ℂ (fun ζ : ℂ ↦ Function.update (u k) i₀ ζ) z :=
          differentiableAt_pi.2 fun j ↦ by
            by_cases hj : j = i₀
            · subst hj; simp
            · simp only [Function.update_of_ne hj]; exact differentiableAt_const _
        exact ((hVdiff _ hmem).differentiableAt (hstrip_open.mem_nhds hmem)).comp z hupd
          |>.differentiableWithinAt
      have hg_bdd : ∀ z ∈ Metric.ball (w₂ i₀) (2 * (ρ / 4)), ‖g z‖ ≤ M := fun z hz ↦
        (hVbdd _ (hupd_strip z hz)).trans (by dsimp only [M]; linarith)
      have hu_next : u (k + 1) = Function.update (u k) i₀ (w₁ i₀) := by
        ext j; dsimp only [u]
        by_cases hj : j = i₀
        · subst hj; simp [i₀]
        · have hjne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
          rw [Function.update_of_ne hj]
          have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
          simp only [hiff]
      have hu_curr : Function.update (u k) i₀ (w₂ i₀) = u k := by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [u, i₀]
        · rw [Function.update_of_ne hj]
      have h1d : ‖V (u (k + 1)) - V (u k)‖ ≤ (8 * M / ρ) * δ := by
        have hbound := norm_sub_le_of_differentiableOn_ball (r := ρ / 4) (by positivity)
          hg_diff hg_bdd ((hw_dist i₀).trans hδ_le)
        rw [show g (w₁ i₀) = V (u (k + 1)) from by dsimp only [g]; rw [hu_next],
          show g (w₂ i₀) = V (u k) from by dsimp only [g]; rw [hu_curr],
          show 2 * M / (ρ / 4) = 8 * M / ρ by ring] at hbound
        exact hbound.trans (mul_le_mul_of_nonneg_left (hw_dist i₀) (by positivity))
      have htri : ‖V (u (k + 1)) - V (u 0)‖ ≤
          ‖V (u (k + 1)) - V (u k)‖ + ‖V (u k) - V (u 0)‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (V (u (k + 1)) - V (u k)) (V (u k) - V (u 0))
      calc ‖V (u (k + 1)) - V (u 0)‖
          ≤ (8 * M / ρ) * δ + (k : ℝ) * ((8 * M / ρ) * δ) :=
            htri.trans (add_le_add h1d (ih (Nat.le_of_succ_le hk)))
        _ = ((k + 1 : ℕ) : ℝ) * ((8 * M / ρ) * δ) := by push_cast; ring
  have hub : u b = w₁ := funext fun i ↦ ite_eq_left i.2
  have hu0 : u 0 = w₂ := funext fun i ↦ ite_eq_right (Nat.not_lt_zero i.1)
  have hfinal := hstep b le_rfl
  rw [hub, hu0] at hfinal
  exact hfinal.trans (by
    dsimp only [L]
    calc (b : ℝ) * ((8 * M / ρ) * δ) = (8 * (b : ℝ) * M / ρ) * δ := by ring
      _ ≤ (8 * (b : ℝ) * M / ρ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0)

/-! ### 2. Finite-Box Operator-Matrix Bridge -/

/-- Matrix representation `(A + diag(V_c - z))` of a 1D long-range lattice Hamiltonian shifted
by spectral parameter `z : ℂ`. -/
def greenMatrix (A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ) (V_c : (Fin 1 → ℤ) → ℂ) (z : ℂ) :
    Matrix (Fin 1 → ℤ) (Fin 1 → ℤ) ℂ :=
  fun u v ↦ A u v + if u = v then V_c u - z else 0

/-- Definitional equality for `greenMatrix`. -/
lemma greenMatrix_def (A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ) (V_c : (Fin 1 → ℤ) → ℂ) (z : ℂ) :
    greenMatrix A V_c z = fun u v ↦ A u v + if u = v then V_c u - z else 0 := by rfl

/-- Entrywise evaluation of `greenMatrix`. -/
@[simp, grind =]
lemma greenMatrix_apply (A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ) (V_c : (Fin 1 → ℤ) → ℂ) (z : ℂ)
    (u v : Fin 1 → ℤ) :
    greenMatrix A V_c z u v = A u v + if u = v then V_c u - z else 0 := by rfl

private lemma greenMatrix_submatrix_mul_greenEntry {C₁ c₁ : ℝ}
    {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin 1 → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) (Λ : Finset (Fin 1 → ℤ)) :
    let M : Matrix Λ Λ ℂ :=
      (greenMatrix A (fun n ↦ (V n : ℂ)) z).submatrix (Subtype.val : Λ → _) Subtype.val
    let G : Matrix Λ Λ ℂ :=
      fun a c ↦ greenEntry (longRangeOp A V) (Λ : Set (Fin 1 → ℤ)) z a.1 c.1
    M * G = 1 := by
  classical
  intro M G
  let Λs : Set (Fin 1 → ℤ) := (Λ : Set (Fin 1 → ℤ))
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  let e_b : lp (fun _ : Λs ↦ ℂ) 2 := lp.single 2 ⟨b.1, Finset.mem_coe.2 b.2⟩ 1
  let u : lp (fun _ : Λs ↦ ℂ) 2 := greenOp (longRangeOp A V) Λs z e_b
  have hres := congrArg (fun f : lp (fun _ : Λs ↦ ℂ) 2 ↦ f ⟨a.1, Finset.mem_coe.2 a.2⟩)
    (sub_apply_saResolvent (isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA V) Λs) hz e_b)
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, restrictedOp_apply, latticeRestriction_apply,
    longRangeOp_apply hA hV, latticeSubspaceIncl_apply_of_mem _ (Finset.mem_coe.2 a.2),
    ← greenOp_def] at hres
  have htsum_eq : ∑' n' : Fin 1 → ℤ, A a.1 n' * latticeSubspaceIncl Λs u n' =
      ∑ c : Λ, A a.1 c.1 * u ⟨c.1, Finset.mem_coe.2 c.2⟩ := by
    rw [show (fun n' : Fin 1 → ℤ ↦ A a.1 n' * latticeSubspaceIncl Λs u n') =
        Λs.indicator (fun n' ↦ A a.1 n' * latticeSubspaceIncl Λs u n') by
      ext n'; by_cases hn' : n' ∈ Λs
      · rw [Set.indicator_of_mem hn']
      · rw [Set.indicator_of_notMem hn', latticeSubspaceIncl_apply_of_notMem _ hn', mul_zero],
      ← tsum_subtype, tsum_fintype]
    let eSub : Λs ≃ Λ :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_coe.1 x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_coe.2 x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Fintype.sum_equiv eSub _ _ fun x ↦ ?_
    rw [latticeSubspaceIncl_apply_of_mem _ x.2]; rfl
  have hG_eq : ∀ c : Λ, G c b = u ⟨c.1, Finset.mem_coe.2 c.2⟩ := fun c ↦
    greenEntry_apply_of_mem (longRangeOp A V) z (Finset.mem_coe.2 c.2) (Finset.mem_coe.2 b.2)
  have hsum_M : ∑ c : Λ, M a c * G c b =
      (∑ c : Λ, A a.1 c.1 * u ⟨c.1, Finset.mem_coe.2 c.2⟩) +
        ((V a.1 : ℂ) - z) * u ⟨a.1, Finset.mem_coe.2 a.2⟩ := by
    simp_rw [hG_eq]
    simp only [M, greenMatrix_apply, Matrix.submatrix_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Subtype.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsing : e_b ⟨a.1, Finset.mem_coe.2 a.2⟩ = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab; simp [e_b]
    · have hne : (⟨a.1, Finset.mem_coe.2 a.2⟩ : Λs) ≠ ⟨b.1, Finset.mem_coe.2 b.2⟩ :=
        fun h ↦ hab (Subtype.ext (congrArg Subtype.val h))
      rw [ite_eq_right hab]
      exact lp.single_apply_ne _ _ _ hne
  rw [hsum_M, ← htsum_eq, ← hsing, ← hres]; ring

/-- Non-vanishing of the determinant of the restricted finite-box matrix `greenMatrix` for a
bounded real potential and `z.im ≠ 0`. -/
theorem det_greenMatrix_ne_zero {C₁ c₁ : ℝ} {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ}
    (hA : IsLongRangeKernel C₁ c₁ A) {V : (Fin 1 → ℤ) → ℝ}
    (hV : BddAbove (Set.range fun n ↦ |V n|)) {z : ℂ} (hz : z.im ≠ 0) (Λ : Finset (Fin 1 → ℤ)) :
    ((greenMatrix A (fun n ↦ (V n : ℂ)) z).submatrix
      (Subtype.val : Λ → _) Subtype.val).det ≠ 0 := by
  intro h0
  let M : Matrix Λ Λ ℂ :=
    (greenMatrix A (fun n ↦ (V n : ℂ)) z).submatrix (Subtype.val : Λ → _) Subtype.val
  let G : Matrix Λ Λ ℂ :=
    fun a c ↦ greenEntry (longRangeOp A V) (Λ : Set (Fin 1 → ℤ)) z a.1 c.1
  have hMG : M * G = 1 := greenMatrix_submatrix_mul_greenEntry hA hV hz Λ
  have h1 := congrArg Matrix.det hMG
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- Entrywise identification of the matrix inverse of `(greenMatrix A V z)_{Λ, Λ}` with the
restricted Green's function matrix element `greenEntry`. -/
theorem greenMatrix_inv_eq_greenEntry {C₁ c₁ : ℝ} {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ}
    (hA : IsLongRangeKernel C₁ c₁ A) {V : (Fin 1 → ℤ) → ℝ}
    (hV : BddAbove (Set.range fun n ↦ |V n|)) {z : ℂ} (hz : z.im ≠ 0)
    (Λ : Finset (Fin 1 → ℤ)) (a c : Λ) :
    ((greenMatrix A (fun n ↦ (V n : ℂ)) z).submatrix
        (Subtype.val : Λ → _) Subtype.val)⁻¹ a c =
      greenEntry (longRangeOp A V) (Λ : Set (Fin 1 → ℤ)) z a.1 c.1 :=
  congrFun (congrFun (Matrix.inv_eq_right_inv
    (greenMatrix_submatrix_mul_greenEntry hA hV hz Λ)) a) c

/-- Operator-norm bound on a finite region `Λ` from a uniform entrywise bound on `greenEntry`:
`‖greenOp H Λ z‖ ≤ |Λ| * M`. -/
theorem norm_greenOp_le_card_mul_entry {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (Λ : Finset (Fin d → ℤ)) (z : ℂ) {M : ℝ}
    (hM : ∀ u ∈ Λ, ∀ v ∈ Λ, ‖greenEntry H (Λ : Set (Fin d → ℤ)) z u v‖ ≤ M) :
    ‖greenOp H (Λ : Set (Fin d → ℤ)) z‖ ≤ (Λ.card : ℝ) * M := by
  classical
  let Λs : Set (Fin d → ℤ) := (Λ : Set (Fin d → ℤ))
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · have hHS := opNorm_sq_le_hilbertSchmidt (∅ : Finset (Fin d → ℤ)) (greenOp H Λs z)
    have hHS_le := hilbertSchmidt_le_card_mul_opNorm (∅ : Finset (Fin d → ℤ)) (greenOp H Λs z)
    simp only [Finset.card_empty, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul] at hHS_le
    have hnorm0 : ‖greenOp H Λs z‖ = 0 := by nlinarith [norm_nonneg (greenOp H Λs z)]
    simp [Λs, hnorm0]
  · have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM u₀ hu₀ u₀ hu₀)
    have hcard_coe : Fintype.card Λs = Λ.card := by simp [Λs]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hM_nn) fun u ↦ ?_
    have hu_exp : u = ∑ b : Λs, u b • lp.single (E := fun _ : Λs ↦ ℂ) 2 b 1 := by
      ext a
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single a
        (fun b _ hba ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            lp.single_apply_ne _ _ _ hba.symm, mul_zero])
        (by simp)]
      simp
    have hu2 : ∑ b : Λs, ‖u b‖ ^ 2 = ‖u‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] using
        (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u).symm
    refine lp.norm_le_of_forall_sum_le (by norm_num)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM_nn) (norm_nonneg u)) fun s ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hrow (a : Λs) : ‖(greenOp H Λs z u) a‖ ^ 2 ≤ (Λ.card : ℝ) * M ^ 2 * ‖u‖ ^ 2 := by
      rw [show (greenOp H Λs z u) a = ∑ b : Λs, greenEntry H Λs z a.1 b.1 * u b by
        conv_lhs => rw [hu_exp]
        rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          greenEntry_apply_of_mem H z a.2 b.2, mul_comm]]
      have htri : ‖∑ b : Λs, greenEntry H Λs z a.1 b.1 * u b‖ ≤
          ∑ b : Λs, ‖greenEntry H Λs z a.1 b.1‖ * ‖u b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by rw [norm_mul])
      have hcs := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun b : Λs ↦ ‖greenEntry H Λs z a.1 b.1‖) (fun b : Λs ↦ ‖u b‖)).trans_eq (by rw [hu2]))
      have hrow_sum : ∑ b : Λs, ‖greenEntry H Λs z a.1 b.1‖ ^ 2 ≤ (Λ.card : ℝ) * M ^ 2 :=
        (Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (hM a.1 (Finset.mem_coe.1 a.2) b.1 (Finset.mem_coe.1 b.2)) 2).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, hcard_coe, nsmul_eq_mul])
      exact hcs.trans (mul_le_mul_of_nonneg_right hrow_sum (sq_nonneg _))
    exact ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
      (Finset.sum_le_sum fun a _ ↦ hrow a)).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, hcard_coe, nsmul_eq_mul]; ring)

/-! ### 3. Full 4-Block Schur-Complement Reconstruction Bound -/

private lemma norm_matrix_mul_exp_decay {α β γ : Finset (Fin 1 → ℤ)}
    (P : Matrix α β ℂ) (Q : Matrix β γ ℂ) {η K_P K_Q : ℝ}
    (hη : 0 ≤ η) (hKP : 0 ≤ K_P) (hKQ : 0 ≤ K_Q)
    (hP : ∀ a b, ‖P a b‖ ≤ K_P * Real.exp (-η * ‖a.1 - b.1‖))
    (hQ : ∀ b c, ‖Q b c‖ ≤ K_Q * Real.exp (-η * ‖b.1 - c.1‖)) (a : α) (c : γ) :
    ‖(P * Q) a c‖ ≤ (β.card : ℝ) * K_P * K_Q * Real.exp (-η * ‖a.1 - c.1‖) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm (b : β) : ‖P a b * Q b c‖ ≤ K_P * K_Q * Real.exp (-η * ‖a.1 - c.1‖) := by
    rw [norm_mul]
    have htri : ‖a.1 - c.1‖ ≤ ‖a.1 - b.1‖ + ‖b.1 - c.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (a.1 - b.1) (b.1 - c.1)
    have h1 := mul_le_mul (hP a b) (hQ b c) (norm_nonneg _) (by positivity)
    refine h1.trans ?_
    rw [show K_P * Real.exp (-η * ‖a.1 - b.1‖) * (K_Q * Real.exp (-η * ‖b.1 - c.1‖)) =
      K_P * K_Q * Real.exp (-η * (‖a.1 - b.1‖ + ‖b.1 - c.1‖)) by
        rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (mul_nonneg hKP hKQ)
  exact ((Finset.sum_le_sum fun b _ ↦ hterm b).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring))

private lemma norm_schurComp_entry_le_of_bb_and_inv_decay {C₁ c₁ η_G K_BB K_G : ℝ}
    {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V_c : (Fin 1 → ℤ) → ℂ) (z : ℂ) {G B : Finset (Fin 1 → ℤ)} (hdisj : Disjoint G B)
    (hη0 : 0 ≤ η_G) (hη_le : η_G ≤ c₁) (hKG : 0 ≤ K_G)
    (hBB : ∀ a b : B, ‖greenMatrix A V_c z a.1 b.1‖ ≤
      K_BB * Real.exp (-η_G * (goodSiteDist G a.1 b.1 : ℝ)))
    (hGinv : ∀ g₁ g₂ : G,
      ‖((greenMatrix A V_c z).submatrix (Subtype.val : G → _) Subtype.val)⁻¹ g₁ g₂‖ ≤
        K_G * Real.exp (-η_G * ‖g₁.1 - g₂.1‖)) :
    ∀ a b : B, ‖schurComp (greenMatrix A V_c z) G B a b‖ ≤
      (K_BB + (G.card : ℝ) ^ 2 * C₁ ^ 2 * K_G) *
        Real.exp (-η_G * (goodSiteDist G a.1 b.1 : ℝ)) := by
  obtain ⟨hC₁, _, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  let M := greenMatrix A V_c z
  let M_BG : Matrix B G ℂ := M.submatrix Subtype.val Subtype.val
  let M_GG : Matrix G G ℂ := M.submatrix Subtype.val Subtype.val
  let M_GB : Matrix G B ℂ := M.submatrix Subtype.val Subtype.val
  have hBG : ∀ (a : B) (g : G), ‖M_BG a g‖ ≤ C₁ * Real.exp (-η_G * ‖a.1 - g.1‖) := fun a g ↦ by
    have hne : a.1 ≠ g.1 := fun h ↦ Finset.disjoint_right.1 hdisj a.2 (h ▸ g.2)
    change ‖A a.1 g.1 + if a.1 = g.1 then V_c a.1 - z else 0‖ ≤ _
    rw [ite_eq_right hne, add_zero]
    exact (hdec a.1 g.1).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith [norm_nonneg (a.1 - g.1)])) hC₁.le)
  have hGB : ∀ (g : G) (b : B), ‖M_GB g b‖ ≤ C₁ * Real.exp (-η_G * ‖g.1 - b.1‖) := fun g b ↦ by
    have hne : g.1 ≠ b.1 := fun h ↦ Finset.disjoint_left.1 hdisj g.2 (h ▸ b.2)
    change ‖A g.1 b.1 + if g.1 = b.1 then V_c g.1 - z else 0‖ ≤ _
    rw [ite_eq_right hne, add_zero]
    exact (hdec g.1 b.1).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith [norm_nonneg (g.1 - b.1)])) hC₁.le)
  have hprod1 : ∀ (a : B) (g : G),
      ‖(M_BG * M_GG⁻¹) a g‖ ≤ ((G.card : ℝ) * C₁ * K_G) * Real.exp (-η_G * ‖a.1 - g.1‖) :=
    fun a g ↦ norm_matrix_mul_exp_decay M_BG M_GG⁻¹ hη0 hC₁.le hKG hBG hGinv a g
  have hprod1_nn : 0 ≤ (G.card : ℝ) * C₁ * K_G :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁.le) hKG
  have hprod2 : ∀ (a b : B),
      ‖((M_BG * M_GG⁻¹) * M_GB) a b‖ ≤
        ((G.card : ℝ) ^ 2 * C₁ ^ 2 * K_G) * Real.exp (-η_G * ‖a.1 - b.1‖) := fun a b ↦
    (norm_matrix_mul_exp_decay (M_BG * M_GG⁻¹) M_GB hη0 hprod1_nn hC₁.le hprod1 hGB a b
      ).trans_eq (by ring)
  have hprod2_nn : 0 ≤ (G.card : ℝ) ^ 2 * C₁ ^ 2 * K_G :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hKG
  intro a b
  rw [schurComp_def, Matrix.sub_apply, Matrix.submatrix_apply]
  refine (norm_sub_le _ _).trans ?_
  have hexp_le : Real.exp (-η_G * ‖a.1 - b.1‖) ≤
      Real.exp (-η_G * (goodSiteDist G a.1 b.1 : ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith [goodSiteDist_le_norm G a.1 b.1])
  have h2 : ‖(M_BG * M_GG⁻¹ * M_GB) a b‖ ≤
      ((G.card : ℝ) ^ 2 * C₁ ^ 2 * K_G) * Real.exp (-η_G * (goodSiteDist G a.1 b.1 : ℝ)) :=
    (hprod2 a b).trans (mul_le_mul_of_nonneg_left hexp_le hprod2_nn)
  exact (add_le_add (hBB a b) h2).trans_eq (add_mul _ _ _).symm

/-- **Off-diagonal decay of the Schur complement `S = schurComp (greenMatrix A V z) G B`**:
exponential decay on `G` at rate `η_G ∈ [0, c₁]` transfers to `goodSiteDist G`-decay on `S`. -/
theorem norm_schurComp_entry_le_of_exp_decay {C₁ c₁ M_mat K_G η_G : ℝ}
    {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin 1 → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) {G B : Finset (Fin 1 → ℤ)} (hdisj : Disjoint G B)
    (hM_mat : 0 ≤ M_mat)
    (hdiag : ∀ u ∈ B, ‖greenMatrix A (fun n ↦ (V n : ℂ)) z u u‖ ≤ M_mat)
    (hη0 : 0 ≤ η_G) (hη_le : η_G ≤ c₁) (hKG : 0 ≤ K_G)
    (hG : ∀ u ∈ G, ∀ v ∈ G,
      ‖greenEntry (longRangeOp A V) (G : Set (Fin 1 → ℤ)) z u v‖ ≤
        K_G * Real.exp (-η_G * ‖u - v‖)) :
    ∀ a b : B, ‖schurComp (greenMatrix A (fun n ↦ (V n : ℂ)) z) G B a b‖ ≤
      (M_mat + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * K_G) *
        Real.exp (-η_G * (goodSiteDist G a.1 b.1 : ℝ)) := by
  obtain ⟨hC₁, _, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  refine norm_schurComp_entry_le_of_bb_and_inv_decay hA (fun n ↦ (V n : ℂ)) z hdisj hη0 hη_le hKG
    (fun a b ↦ ?_) (fun g₁ g₂ ↦ ?_)
  · by_cases hab : a.1 = b.1
    · rw [hab, goodSiteDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact (hdiag b.1 b.2).trans (by linarith)
    · rw [greenMatrix_apply, ite_eq_right hab, add_zero]
      have hexp : Real.exp (-c₁ * ‖a.1 - b.1‖) ≤ Real.exp (-η_G * (goodSiteDist G a.1 b.1 : ℝ)) :=
        Real.exp_le_exp.2 (by
          nlinarith [goodSiteDist_le_norm G a.1 b.1, norm_nonneg (a.1 - b.1)])
      exact (hdec a.1 b.1).trans
        (mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith))
  · rw [greenMatrix_inv_eq_greenEntry hA hV hz G g₁ g₂]
    exact hG g₁.1 g₁.2 g₂.1 g₂.2

/-- **Full 4-block Schur-complement reconstruction bound**: combining exponential decay on `G`
with a determinant lower bound `det_lb ≤ ‖(schurComp M G B).det‖` yields exponential off-diagonal
decay on the entire box `latticeBox 1 N = G ∪ B`. -/
theorem greenEntry_union_le_of_goodUnion_and_schurDet {N : ℕ}
    {C₁ c₁ M_mat K_G η_G det_lb : ℝ}
    {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin 1 → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) {G B : Finset (Fin 1 → ℤ)}
    (hGB : G ∪ B = latticeBox 1 N) (hdisj : Disjoint G B)
    (hM_mat : 0 ≤ M_mat)
    (hdiag : ∀ u ∈ latticeBox 1 N, ‖greenMatrix A (fun n ↦ (V n : ℂ)) z u u‖ ≤ M_mat)
    (hη0 : 0 ≤ η_G) (hη_le : η_G ≤ c₁) (hKG : 0 ≤ K_G)
    (hG : ∀ u ∈ G, ∀ v ∈ G,
      ‖greenEntry (longRangeOp A V) (G : Set (Fin 1 → ℤ)) z u v‖ ≤
        K_G * Real.exp (-η_G * ‖u - v‖))
    (hdet_pos : 0 < det_lb)
    (hdet_lb : det_lb ≤ ‖(schurComp (greenMatrix A (fun n ↦ (V n : ℂ)) z) G B).det‖) :
    let K_S : ℝ := M_mat + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * K_G
    let K_full : ℝ := K_G + (1 + (G.card : ℝ) * C₁ * K_G) ^ 2 * (B.card : ℝ) ^ 2 *
      (((B.card : ℝ) * K_S) ^ (B.card - 1) / det_lb * Real.exp (η_G * (B.card : ℝ)))
    ∀ u ∈ latticeBox 1 N, ∀ v ∈ latticeBox 1 N,
      ‖greenEntry (longRangeOp A V) (latticeBox 1 N : Set (Fin 1 → ℤ)) z u v‖ ≤
        K_full * Real.exp (-η_G * ‖u - v‖) := by
  intro K_S K_full u hu v hv
  obtain ⟨hC₁, _, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  let M := greenMatrix A (fun n ↦ (V n : ℂ)) z
  let S := schurComp M G B
  have hKS_nn : 0 ≤ K_S :=
    add_nonneg (add_nonneg hM_mat hC₁.le) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hKG)
  have hBKS_pow_nn : 0 ≤ ((B.card : ℝ) * K_S) ^ (B.card - 1) :=
    pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hKS_nn) _
  have hS_det_ne : S.det ≠ 0 := norm_pos_iff.1 (hdet_pos.trans_le hdet_lb)
  have hS_dec := norm_schurComp_entry_le_of_exp_decay hA hV hz hdisj hM_mat
    (fun w hw ↦ hdiag w (hGB ▸ Finset.mem_union_right G hw)) hη0 hη_le hKG hG
  let K_Sinv : ℝ := ((B.card : ℝ) * K_S) ^ (B.card - 1) / det_lb * Real.exp (η_G * (B.card : ℝ))
  have hK_Sinv_nn : 0 ≤ K_Sinv :=
    mul_nonneg (div_nonneg hBKS_pow_nn hdet_pos.le) (Real.exp_pos _).le
  have hSinv_dec : ∀ a b : B, ‖S⁻¹ a b‖ ≤ K_Sinv * Real.exp (-η_G * ‖a.1 - b.1‖) := fun a b ↦ by
    have h1 := norm_schurComp_inv_entry_le_of_exp_decay S hS_det_ne hη0 hKS_nn hS_dec a b
    have hdiv : ((B.card : ℝ) * K_S) ^ (B.card - 1) / ‖S.det‖ ≤
        ((B.card : ℝ) * K_S) ^ (B.card - 1) / det_lb :=
      div_le_div_of_nonneg_left hBKS_pow_nn hdet_pos hdet_lb
    have hgd := norm_sub_card_le_goodSiteDist hGB
      (Finset.mem_union_right G a.2) (Finset.mem_union_right G b.2)
    have hexp : Real.exp (-η_G * (goodSiteDist G a.1 b.1 : ℝ)) ≤
        Real.exp (η_G * (B.card : ℝ)) * Real.exp (-η_G * ‖a.1 - b.1‖) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    exact h1.trans ((mul_le_mul hdiv hexp (Real.exp_pos _).le
      (div_nonneg hBKS_pow_nn hdet_pos.le)).trans_eq (by dsimp only [K_Sinv]; ring))
  let M_GG : Matrix G G ℂ := M.submatrix Subtype.val Subtype.val
  let M_GB : Matrix G B ℂ := M.submatrix Subtype.val Subtype.val
  let M_BG : Matrix B G ℂ := M.submatrix Subtype.val Subtype.val
  have hGGinv : ∀ g₁ g₂ : G, ‖M_GG⁻¹ g₁ g₂‖ ≤ K_G * Real.exp (-η_G * ‖g₁.1 - g₂.1‖) :=
    fun g₁ g₂ ↦ by
      rw [greenMatrix_inv_eq_greenEntry hA hV hz G g₁ g₂]
      exact hG g₁.1 g₁.2 g₂.1 g₂.2
  have hGB_dec : ∀ (g : G) (b : B), ‖M_GB g b‖ ≤ C₁ * Real.exp (-η_G * ‖g.1 - b.1‖) :=
    fun g b ↦ by
      have hne : g.1 ≠ b.1 := fun h ↦ Finset.disjoint_left.1 hdisj g.2 (h ▸ b.2)
      change ‖A g.1 b.1 + if g.1 = b.1 then (V g.1 : ℂ) - z else 0‖ ≤ _
      rw [ite_eq_right hne, add_zero]
      exact (hdec g.1 b.1).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith [norm_nonneg (g.1 - b.1)])) hC₁.le)
  have hBG_dec : ∀ (a : B) (g : G), ‖M_BG a g‖ ≤ C₁ * Real.exp (-η_G * ‖a.1 - g.1‖) :=
    fun a g ↦ by
      have hne : a.1 ≠ g.1 := fun h ↦ Finset.disjoint_right.1 hdisj a.2 (h ▸ g.2)
      change ‖A a.1 g.1 + if a.1 = g.1 then (V a.1 : ℂ) - z else 0‖ ≤ _
      rw [ite_eq_right hne, add_zero]
      exact (hdec a.1 g.1).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith [norm_nonneg (a.1 - g.1)])) hC₁.le)
  have hM_unit : IsUnit (M.submatrix (Subtype.val : (G ∪ B : Finset _) → _) Subtype.val).det :=
    Ne.isUnit (det_greenMatrix_ne_zero hA hV hz (G ∪ B))
  have hG_unit : IsUnit (M.submatrix (Subtype.val : G → _) Subtype.val).det :=
    Ne.isUnit (det_greenMatrix_ne_zero hA hV hz G)
  have hblocks := inv_eq_schurComp_blocks M hdisj hM_unit hG_unit
  let X : ℝ := (G.card : ℝ) * C₁ * K_G
  have hX_nn : 0 ≤ X := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁.le) hKG
  have hX_le_sq : X ≤ (1 + X) ^ 2 := by nlinarith
  have hX2_le_sq : X ^ 2 ≤ (1 + X) ^ 2 := by nlinarith
  have hGK_C1_nn : 0 ≤ (G.card : ℝ) * K_G * C₁ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKG) hC₁.le
  have hB_GK_nn : 0 ≤ (B.card : ℝ) * ((G.card : ℝ) * K_G * C₁) * K_Sinv :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hGK_C1_nn) hK_Sinv_nn
  have hB2_GK_nn : 0 ≤ (B.card : ℝ) * ((B.card : ℝ) * ((G.card : ℝ) * K_G * C₁) * K_Sinv) * C₁ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_GK_nn) hC₁.le
  have hB_KS_C1_nn : 0 ≤ (B.card : ℝ) * K_Sinv * C₁ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK_Sinv_nn) hC₁.le
  have hu' : u ∈ G ∪ B := hGB.symm ▸ hu
  have hv' : v ∈ G ∪ B := hGB.symm ▸ hv
  rw [← hGB, ← greenMatrix_inv_eq_greenEntry hA hV hz (G ∪ B) ⟨u, hu'⟩ ⟨v, hv'⟩]
  have hsub_eq (p q : G ⊕ B) :
      ((M.submatrix (Subtype.val : (G ∪ B : Finset _) → _) Subtype.val)⁻¹)
        (sumEquivUnion G B hdisj p) (sumEquivUnion G B hdisj q) =
      (Matrix.fromBlocks (M_GG⁻¹ + M_GG⁻¹ * M_GB * S⁻¹ * M_BG * M_GG⁻¹)
        (-(M_GG⁻¹ * M_GB * S⁻¹)) (-(S⁻¹ * M_BG * M_GG⁻¹)) S⁻¹) p q :=
    congrFun (congrFun hblocks p) q
  rcases Finset.mem_union.1 hu' with huG | huB <;> rcases Finset.mem_union.1 hv' with hvG | hvB
  · have hblk := hsub_eq (.inl ⟨u, huG⟩) (.inl ⟨v, hvG⟩)
    simp only [sumEquivUnion_inl, Matrix.fromBlocks_apply₁₁] at hblk
    rw [hblk]
    have h1 := fun x y ↦ norm_matrix_mul_exp_decay M_GG⁻¹ M_GB hη0 hKG hC₁.le hGGinv hGB_dec x y
    have h2 := fun x y ↦ norm_matrix_mul_exp_decay (M_GG⁻¹ * M_GB) S⁻¹ hη0 hGK_C1_nn
      hK_Sinv_nn h1 hSinv_dec x y
    have h3 := fun x y ↦ norm_matrix_mul_exp_decay (M_GG⁻¹ * M_GB * S⁻¹) M_BG hη0 hB_GK_nn
      hC₁.le h2 hBG_dec x y
    have h4 := norm_matrix_mul_exp_decay (M_GG⁻¹ * M_GB * S⁻¹ * M_BG) M_GG⁻¹ hη0 hB2_GK_nn
      hKG h3 hGGinv ⟨u, huG⟩ ⟨v, hvG⟩
    have h4' : ‖(M_GG⁻¹ * M_GB * S⁻¹ * M_BG * M_GG⁻¹) ⟨u, huG⟩ ⟨v, hvG⟩‖ ≤
        (1 + X) ^ 2 * (B.card : ℝ) ^ 2 * K_Sinv * Real.exp (-η_G * ‖u - v‖) := by
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have heq : (G.card : ℝ) * ((B.card : ℝ) * ((B.card : ℝ) *
          ((G.card : ℝ) * K_G * C₁) * K_Sinv) * C₁) * K_G =
          X ^ 2 * (B.card : ℝ) ^ 2 * K_Sinv := by dsimp only [X]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX2_le_sq (sq_nonneg _))
        hK_Sinv_nn
    exact ((norm_add_le _ _).trans (add_le_add (hGGinv ⟨u, huG⟩ ⟨v, hvG⟩) h4')).trans_eq
      (by dsimp only [K_full, K_Sinv, X]; ring)
  · have hblk := hsub_eq (.inl ⟨u, huG⟩) (.inr ⟨v, hvB⟩)
    simp only [sumEquivUnion_inl, sumEquivUnion_inr, Matrix.fromBlocks_apply₁₂] at hblk
    rw [hblk, Matrix.neg_apply, norm_neg]
    have h1 := fun x y ↦ norm_matrix_mul_exp_decay M_GG⁻¹ M_GB hη0 hKG hC₁.le hGGinv hGB_dec x y
    have h2 := norm_matrix_mul_exp_decay (M_GG⁻¹ * M_GB) S⁻¹ hη0 hGK_C1_nn hK_Sinv_nn h1
      hSinv_dec ⟨u, huG⟩ ⟨v, hvB⟩
    have hB1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨v, hvB⟩
    have hB_le : (B.card : ℝ) ≤ (B.card : ℝ) ^ 2 := by nlinarith
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have heq : (B.card : ℝ) * ((G.card : ℝ) * K_G * C₁) * K_Sinv =
        X * (B.card : ℝ) * K_Sinv := by dsimp only [X]; ring
    rw [heq]
    have hprod : X * (B.card : ℝ) * K_Sinv ≤ (1 + X) ^ 2 * (B.card : ℝ) ^ 2 * K_Sinv :=
      mul_le_mul_of_nonneg_right (mul_le_mul hX_le_sq hB_le (Nat.cast_nonneg _) (sq_nonneg _))
        hK_Sinv_nn
    dsimp only [K_full, K_Sinv, X] at hprod ⊢; linarith
  · have hblk := hsub_eq (.inr ⟨u, huB⟩) (.inl ⟨v, hvG⟩)
    simp only [sumEquivUnion_inl, sumEquivUnion_inr, Matrix.fromBlocks_apply₂₁] at hblk
    rw [hblk, Matrix.neg_apply, norm_neg]
    have h1 := fun x y ↦ norm_matrix_mul_exp_decay S⁻¹ M_BG hη0 hK_Sinv_nn hC₁.le hSinv_dec
      hBG_dec x y
    have h2 := norm_matrix_mul_exp_decay (S⁻¹ * M_BG) M_GG⁻¹ hη0 hB_KS_C1_nn hKG h1 hGGinv
      ⟨u, huB⟩ ⟨v, hvG⟩
    have hB1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨u, huB⟩
    have hB_le : (B.card : ℝ) ≤ (B.card : ℝ) ^ 2 := by nlinarith
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have heq : (G.card : ℝ) * ((B.card : ℝ) * K_Sinv * C₁) * K_G =
        X * (B.card : ℝ) * K_Sinv := by dsimp only [X]; ring
    rw [heq]
    have hprod : X * (B.card : ℝ) * K_Sinv ≤ (1 + X) ^ 2 * (B.card : ℝ) ^ 2 * K_Sinv :=
      mul_le_mul_of_nonneg_right (mul_le_mul hX_le_sq hB_le (Nat.cast_nonneg _) (sq_nonneg _))
        hK_Sinv_nn
    dsimp only [K_full, K_Sinv, X] at hprod ⊢; linarith
  · have hblk := hsub_eq (.inr ⟨u, huB⟩) (.inr ⟨v, hvB⟩)
    simp only [sumEquivUnion_inr, Matrix.fromBlocks_apply₂₂] at hblk
    rw [hblk]
    have hB1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨u, huB⟩
    have hB2 : (1 : ℝ) ≤ (B.card : ℝ) ^ 2 := by nlinarith
    have h1X2 : (1 : ℝ) ≤ (1 + X) ^ 2 := by nlinarith
    refine (hSinv_dec ⟨u, huB⟩ ⟨v, hvB⟩).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hle : K_Sinv ≤ (1 + X) ^ 2 * (B.card : ℝ) ^ 2 * K_Sinv := by
      have := one_le_mul_of_one_le_of_one_le h1X2 hB2
      nlinarith
    dsimp only [K_full, K_Sinv, X] at hle ⊢; linarith

/-! ### 4. Single-Cube Cartan + Schur-Complement Inductive Step -/

/-- **Single-cube Cartan + Schur-complement inductive step**: given a complex strip extension
`(ρ, M_V, L_V, V)` of a potential `v`, a complex-analytic orbit family `fC` extending `f` with
uniform Lipschitz bound `L_f` on `D(x_c, 2r)`, a disjoint good/bad decomposition
`G ∪ B = latticeBox 1 N` (`B` nonempty), perturbative invertibility of `M_{GG}` around `x_c`,
and a good point `x₀ ∈ cube(x_c, r/3)`, produces a bad set `E_bad ⊆ cube(x_c, r/3)` with
Cartan volume bound off which `‖(schurComp M(x) G B).det‖ ≥ exp (m_low - H_cartan)`. -/
theorem exists_cube_badSet_of_goodUnion_and_goodPoint {b N : ℕ} (hb : 1 ≤ b)
    {C₁ c₁ ρ M_V L_V r L_f K_G0 K_good M_up m_low H_cartan : ℝ}
    {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {v : (Fin b → ℝ) → ℝ} {V : (Fin b → ℂ) → ℂ}
    (hρ : 0 < ρ)
    (hV_diff : DifferentiableOn ℂ V {w | ∀ i, |(w i).im| < ρ})
    (hV_bdd : ∀ w, (∀ i, |(w i).im| < ρ) → ‖V w‖ ≤ M_V)
    (hV_real : ∀ x : Fin b → ℝ, V (fun i ↦ (x i : ℂ)) = (v x : ℂ))
    (hV_lip : ∀ (w₁ w₂ : Fin b → ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ ρ / 4 →
      (∀ i, |(w₁ i).im| ≤ ρ / 2) → (∀ i, |(w₂ i).im| ≤ ρ / 2) →
      (∀ i, ‖w₁ i - w₂ i‖ ≤ δ) → ‖V w₁ - V w₂‖ ≤ L_V * δ)
    {f : (Fin 1 → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)}
    {fC : (Fin 1 → ℤ) → (Fin b → ℂ) → (Fin b → ℂ)}
    (x_c : Fin b → ℝ) (hr : 0 < r) (hLf : 0 ≤ L_f) (h2Lfr : 2 * L_f * r ≤ ρ / 4)
    (hf_real : ∀ n : Fin 1 → ℤ, ∀ x : Fin b → ℝ,
      fC n (fun i ↦ (x i : ℂ)) = fun i ↦ (f n x i : ℂ))
    (hfC_cont : ∀ n ∈ latticeBox 1 N, ContinuousOn (fC n)
      {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (x_c i : ℂ) (3 * r / 2)})
    (hfC_diff : ∀ n ∈ latticeBox 1 N, ∀ w : Fin b → ℂ,
      (∀ i, w i ∈ Metric.closedBall (x_c i : ℂ) (3 * r / 2)) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun ζ ↦ fC n (Function.update w i ζ))
        (Metric.ball (x_c i : ℂ) (2 * r)))
    (hfC_lip : ∀ n ∈ latticeBox 1 N, ∀ w : Fin b → ℂ,
      (∀ i, w i ∈ Metric.ball (x_c i : ℂ) (2 * r)) →
      ∀ i : Fin b, ‖fC n w i - fC n (fun j ↦ (x_c j : ℂ)) i‖ ≤ L_f * (2 * r))
    {z : ℂ} (hz : z.im ≠ 0) {G B : Finset (Fin 1 → ℤ)}
    (hGB : G ∪ B = latticeBox 1 N) (hdisj : Disjoint G B) (hBne : B.Nonempty)
    (hKG0 : 0 ≤ K_G0)
    (hG_xc : ∀ u ∈ G, ∀ v' ∈ G,
      ‖greenEntry (longRangeOp A (fun n ↦ v (f n x_c))) (G : Set (Fin 1 → ℤ)) z u v'‖ ≤ K_G0)
    (hsmall : (G.card : ℝ) * K_G0 * (L_V * (2 * L_f * r)) ≤ 1 / 2)
    (x₀ : Fin b → ℝ) (hx₀_mem : ∀ i, x₀ i ∈ Set.Icc (x_c i - r / 3) (x_c i + r / 3))
    (hKgood : 0 < K_good)
    (hgood_x0 : ∀ u ∈ latticeBox 1 N, ∀ v' ∈ latticeBox 1 N,
      ‖greenEntry (longRangeOp A (fun n ↦ v (f n x₀)))
        (latticeBox 1 N : Set (Fin 1 → ℤ)) z u v'‖ ≤ K_good)
    (hmM : m_low ≤ M_up) (hH : 0 < H_cartan)
    (hM_up : ((B.card : ℝ) *
      (M_V + ‖z‖ + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G0))) ^ B.card ≤ Real.exp M_up)
    (hm_low : Real.exp m_low ≤ ((B.card : ℝ) * K_good) ^ (-(B.card : ℤ))) :
    ∃ E_bad ⊆ {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc (x_c i - r / 3) (x_c i + r / 3)},
      volume E_bad ≤ ENNReal.ofReal (200 * (b : ℝ) * r ^ b *
        Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) *
          (H_cartan / (M_up - m_low + 1)) ^ ((b : ℝ)⁻¹))) ∧
      ∀ x ∈ {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc (x_c i - r / 3) (x_c i + r / 3)} \ E_bad,
        Real.exp (m_low - H_cartan) ≤
          ‖(schurComp (greenMatrix A (fun n ↦ (v (f n x) : ℂ)) z) G B).det‖ := by
  classical
  obtain ⟨hC₁, _, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  have hMV_nn : 0 ≤ M_V := (norm_nonneg (V 0)).trans
    (hV_bdd 0 fun _ ↦ by simpa using hρ)
  have hv_bdd : ∀ x : Fin b → ℝ, BddAbove (Set.range fun n ↦ |v (f n x)|) := fun x ↦
    ⟨M_V, by
      rintro _ ⟨n, rfl⟩
      have h1 := hV_bdd (fun i ↦ (f n x i : ℂ)) fun i ↦ by simpa using hρ
      rwa [hV_real (f n x), Complex.norm_real, Real.norm_eq_abs] at h1⟩
  let P_cl : Set (Fin b → ℂ) :=
    {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (x_c i : ℂ) (3 * r / 2)}
  have hcl_sub : ∀ {w : Fin b → ℂ}, w ∈ P_cl → ∀ i, w i ∈ Metric.ball (x_c i : ℂ) (2 * r) :=
    fun hw i ↦ Metric.closedBall_subset_ball (by linarith) (hw i)
  let w_c : Fin b → ℂ := fun j ↦ (x_c j : ℂ)
  have hfC_strip : ∀ n ∈ latticeBox 1 N, ∀ w : Fin b → ℂ,
      (∀ i, w i ∈ Metric.ball (x_c i : ℂ) (2 * r)) →
      (∀ i, |(fC n w i).im| ≤ ρ / 2) ∧ (∀ i, |(fC n w i).im| < ρ) ∧
        ‖V (fC n w)‖ ≤ M_V ∧ ‖V (fC n w) - (v (f n x_c) : ℂ)‖ ≤ L_V * (2 * L_f * r) := by
    intro n hn w hw
    have hwc_im : ∀ i, |(fC n w_c i).im| ≤ ρ / 2 := fun i ↦ by
      rw [hf_real n x_c]; simp; linarith
    have hdist_i : ∀ i, ‖fC n w i - fC n w_c i‖ ≤ 2 * L_f * r := fun i ↦
      (hfC_lip n hn w hw i).trans_eq (by ring)
    have him_half : ∀ i, |(fC n w i).im| ≤ ρ / 2 := fun i ↦ by
      have him_eq : (fC n w i).im = (fC n w i - fC n w_c i).im := by
        rw [Complex.sub_im, hf_real n x_c]; simp
      rw [him_eq]
      exact (Complex.abs_im_le_norm _).trans ((hdist_i i).trans (by linarith))
    have him_lt : ∀ i, |(fC n w i).im| < ρ := fun i ↦ by linarith [him_half i]
    refine ⟨him_half, him_lt, hV_bdd _ him_lt, ?_⟩
    have hV_wc : V (fC n w_c) = (v (f n x_c) : ℂ) := by
      rw [hf_real n x_c, hV_real (f n x_c)]
    rw [← hV_wc]
    exact hV_lip (fC n w) (fC n w_c) (2 * L_f * r) (by positivity) h2Lfr him_half hwc_im hdist_i
  let M_mat : (Fin b → ℂ) → Matrix (Fin 1 → ℤ) (Fin 1 → ℤ) ℂ := fun w ↦
    greenMatrix A (fun n ↦ if n ∈ latticeBox 1 N then V (fC n w) else 0) z
  have hM_real_schur : ∀ x : Fin b → ℝ,
      schurComp (M_mat (fun i ↦ (x i : ℂ))) G B =
        schurComp (greenMatrix A (fun n ↦ (v (f n x) : ℂ)) z) G B := fun x ↦ by
    have hsub_eq (S₁ S₂ : Finset (Fin 1 → ℤ)) (hS₁ : S₁ ⊆ latticeBox 1 N) :
        (M_mat (fun i ↦ (x i : ℂ))).submatrix (Subtype.val : S₁ → _) (Subtype.val : S₂ → _) =
          (greenMatrix A (fun n ↦ (v (f n x) : ℂ)) z).submatrix
            (Subtype.val : S₁ → _) (Subtype.val : S₂ → _) := by
      ext a b
      simp only [Matrix.submatrix_apply, M_mat, greenMatrix_apply]
      congr 1
      by_cases hab : a.1 = b.1
      · rw [ite_eq_left hab, ite_eq_left hab, ite_eq_left (hS₁ a.2),
          hf_real a.1 x, hV_real (f a.1 x)]
      · rw [ite_eq_right hab, ite_eq_right hab]
    have hG_sub : G ⊆ latticeBox 1 N := hGB ▸ Finset.subset_union_left
    have hB_sub : B ⊆ latticeBox 1 N := hGB ▸ Finset.subset_union_right
    rw [schurComp_def, schurComp_def, hsub_eq B B hB_sub, hsub_eq B G hB_sub,
      hsub_eq G G hG_sub, hsub_eq G B hG_sub]
  have hG_sub : G ⊆ latticeBox 1 N := hGB ▸ Finset.subset_union_left
  have hB_sub : B ⊆ latticeBox 1 N := hGB ▸ Finset.subset_union_right
  have hG_pert : ∀ w : Fin b → ℂ, (∀ i, w i ∈ Metric.ball (x_c i : ℂ) (2 * r)) →
      ((M_mat w).submatrix (Subtype.val : G → _) Subtype.val).det ≠ 0 ∧
        ∀ g₁ g₂ : G,
          ‖((M_mat w).submatrix (Subtype.val : G → _) Subtype.val)⁻¹ g₁ g₂‖ ≤ 2 * K_G0 := by
    intro w hw
    let A₀ : Matrix G G ℂ :=
      (greenMatrix A (fun n ↦ (v (f n x_c) : ℂ)) z).submatrix Subtype.val Subtype.val
    let A_w : Matrix G G ℂ := (M_mat w).submatrix Subtype.val Subtype.val
    have hA₀_det : A₀.det ≠ 0 := det_greenMatrix_ne_zero hA (hv_bdd x_c) hz G
    have hA₀_inv : ∀ g₁ g₂ : G, ‖A₀⁻¹ g₁ g₂‖ ≤ K_G0 := fun g₁ g₂ ↦ by
      rw [greenMatrix_inv_eq_greenEntry hA (hv_bdd x_c) hz G g₁ g₂]
      exact hG_xc g₁.1 g₁.2 g₂.1 g₂.2
    have hdiag_eq : ∀ g₁ g₂ : G, g₁ ≠ g₂ → A_w g₁ g₂ = A₀ g₁ g₂ := fun g₁ g₂ hne ↦ by
      have hne' : g₁.1 ≠ g₂.1 := fun h ↦ hne (Subtype.ext h)
      simp [A_w, A₀, M_mat, greenMatrix_apply, hne']
    have hpert : ∀ g : G, ‖A_w g g - A₀ g g‖ ≤ L_V * (2 * L_f * r) := fun g ↦ by
      have hg_box : g.1 ∈ latticeBox 1 N := hG_sub g.2
      have hdiff : A_w g g - A₀ g g = V (fC g.1 w) - (v (f g.1 x_c) : ℂ) := by
        simp only [A_w, A₀, M_mat, Matrix.submatrix_apply, greenMatrix_apply, ↓reduceIte,
          ite_eq_left hg_box]
        ring
      rw [hdiff]
      exact (hfC_strip g.1 hg_box w hw).2.2.2
    have hcard_eq : (Fintype.card G : ℝ) = (G.card : ℝ) := by exact_mod_cast Fintype.card_coe G
    exact det_ne_zero_of_diag_perturb_le A₀ A_w hA₀_det hKG0 hA₀_inv hdiag_eq hpert
      (by rwa [hcard_eq])
  have hM_cont : ∀ u v' : Fin 1 → ℤ, ContinuousOn (fun w ↦ M_mat w u v') P_cl := by
    intro u v'
    by_cases huv : u = v'
    · subst huv
      by_cases hu : u ∈ latticeBox 1 N
      · have hfn : (fun w ↦ M_mat w u u) = fun w ↦ A u u + (V (fC u w) - z) := by
          ext w
          dsimp only [M_mat]
          rw [greenMatrix_apply, ite_eq_left rfl, ite_eq_left hu]
        rw [hfn]
        exact continuousOn_const.add
          ((hV_diff.continuousOn.comp (hfC_cont u hu)
            fun w hw ↦ (hfC_strip u hu w (hcl_sub hw)).2.1).sub continuousOn_const)
      · have hfn : (fun w ↦ M_mat w u u) = fun _ ↦ A u u + (0 - z) := by
          ext w
          dsimp only [M_mat]
          rw [greenMatrix_apply, ite_eq_left rfl, ite_eq_right hu]
        rw [hfn]; exact continuousOn_const
    · have hfn : (fun w ↦ M_mat w u v') = fun _ ↦ A u v' := by
        ext w
        dsimp only [M_mat]
        rw [greenMatrix_apply, ite_eq_right huv, add_zero]
      rw [hfn]; exact continuousOn_const
  have hM_diff : ∀ (u v' : Fin 1 → ℤ) (w : Fin b → ℂ), w ∈ P_cl → ∀ i : Fin b,
      DifferentiableOn ℂ (fun ζ ↦ M_mat (Function.update w i ζ) u v')
        (Metric.ball (x_c i : ℂ) (2 * r)) := by
    intro u v' w hw i
    by_cases huv : u = v'
    · subst huv
      by_cases hu : u ∈ latticeBox 1 N
      · have hfn : (fun ζ ↦ M_mat (Function.update w i ζ) u u) =
            fun ζ ↦ A u u + (V (fC u (Function.update w i ζ)) - z) := by
          ext ζ
          dsimp only [M_mat]
          rw [greenMatrix_apply, ite_eq_left rfl, ite_eq_left hu]
        rw [hfn]
        refine (differentiableOn_const _).add ((hV_diff.comp (hfC_diff u hu w hw i)
          fun ζ hζ ↦ ?_).sub (differentiableOn_const _))
        refine (hfC_strip u hu (Function.update w i ζ) fun j ↦ ?_).2.1
        by_cases hj : j = i
        · subst hj; simpa [Function.update_self] using hζ
        · rw [Function.update_of_ne hj]; exact hcl_sub hw j
      · have hfn : (fun ζ ↦ M_mat (Function.update w i ζ) u u) = fun _ ↦ A u u + (0 - z) := by
          ext ζ
          dsimp only [M_mat]
          rw [greenMatrix_apply, ite_eq_left rfl, ite_eq_right hu]
        rw [hfn]; exact differentiableOn_const _
    · have hfn : (fun ζ ↦ M_mat (Function.update w i ζ) u v') = fun _ ↦ A u v' := by
        ext ζ
        dsimp only [M_mat]
        rw [greenMatrix_apply, ite_eq_right huv, add_zero]
      rw [hfn]; exact differentiableOn_const _
  let g : (Fin b → ℂ) → ℂ := fun w ↦ (schurComp (M_mat w) G B).det
  obtain ⟨hg_cont, hg_diff⟩ := schurComp_det_holomorphic_on_polydisc w_c
    (r₁ := 3 * r / 2) (r₂ := 2 * r) (by linarith) G B M_mat
    hM_cont hM_diff (fun w hw ↦ (hG_pert w hw).1)
  have hg_M : ∀ w : Fin b → ℂ, w ∈ P_cl → ‖g w‖ ≤ Real.exp M_up := fun w hw ↦ by
    have hw_ball := hcl_sub hw
    have hS_entry : ∀ a b : B,
        ‖schurComp (M_mat w) G B a b‖ ≤
          M_V + ‖z‖ + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G0) := by
      have h0 := norm_schurComp_entry_le_of_bb_and_inv_decay hA
        (fun n ↦ if n ∈ latticeBox 1 N then V (fC n w) else 0) z hdisj le_rfl
        (isLongRangeKernel_iff.1 hA).2.1.le (by positivity : 0 ≤ 2 * K_G0)
        (K_BB := M_V + ‖z‖ + C₁) (fun a b ↦ ?_) (fun g₁ g₂ ↦ ?_)
      · intro a b
        simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using h0 a b
      · simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
        by_cases hab : a.1 = b.1
        · rw [hab, greenMatrix_apply, ite_eq_left rfl, ite_eq_left (hB_sub b.2)]
          have hA0 : ‖A b.1 b.1‖ ≤ C₁ := by
            simpa using hdec b.1 b.1
          have hVw : ‖V (fC b.1 w)‖ ≤ M_V := (hfC_strip b.1 (hB_sub b.2) w hw_ball).2.2.1
          have htri := (norm_add_le (A b.1 b.1) (V (fC b.1 w) - z)).trans
            (add_le_add hA0 (norm_sub_le _ _))
          linarith
        · rw [greenMatrix_apply, ite_eq_right hab, add_zero]
          have hAab : ‖A a.1 b.1‖ ≤ C₁ := (hdec a.1 b.1).trans <|
            mul_le_of_le_one_right hC₁.le (Real.exp_le_one_iff.2
              (by nlinarith [(isLongRangeKernel_iff.1 hA).2.1, norm_nonneg (a.1 - b.1)]))
          linarith [norm_nonneg z]
      · have hg2 := (hG_pert w hw_ball).2 g₁ g₂
        simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hg2
    have hK_entry_nn : 0 ≤ M_V + ‖z‖ + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G0) :=
      add_nonneg (add_nonneg (add_nonneg hMV_nn (norm_nonneg z)) hC₁.le)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg zero_le_two hKG0))
    have hdet := norm_det_le_of_entry_le (schurComp (M_mat w) G B) hK_entry_nn hS_entry
    rw [Fintype.card_coe] at hdet
    exact hdet.trans hM_up
  have hg_m : Real.exp m_low ≤ ‖g (fun i ↦ (x₀ i : ℂ))‖ := by
    let M₀ := greenMatrix A (fun n ↦ (v (f n x₀) : ℂ)) z
    let S₀ := schurComp M₀ G B
    have hg_eq : g (fun i ↦ (x₀ i : ℂ)) = S₀.det := by
      dsimp only [g, S₀, M₀]; rw [hM_real_schur x₀]
    rw [hg_eq]
    have hM₀_unit : IsUnit (M₀.submatrix (Subtype.val : (G ∪ B : Finset _) → _) Subtype.val).det :=
      Ne.isUnit (det_greenMatrix_ne_zero hA (hv_bdd x₀) hz (G ∪ B))
    have hG₀_unit : IsUnit (M₀.submatrix (Subtype.val : G → _) Subtype.val).det :=
      Ne.isUnit (det_greenMatrix_ne_zero hA (hv_bdd x₀) hz G)
    have hS₀_det : S₀.det ≠ 0 := (isUnit_det_schurComp M₀ hdisj hM₀_unit hG₀_unit).ne_zero
    have hS₀_inv : ∀ a b : B, ‖S₀⁻¹ a b‖ ≤ K_good := fun a b ↦ by
      rw [schurComp_inv_eq_submatrix_inv M₀ hdisj hM₀_unit hG₀_unit a b,
        greenMatrix_inv_eq_greenEntry hA (hv_bdd x₀) hz (G ∪ B)]
      have ha_box : a.1 ∈ latticeBox 1 N := hGB ▸ Finset.mem_union_right G a.2
      have hb_box : b.1 ∈ latticeBox 1 N := hGB ▸ Finset.mem_union_right G b.2
      have hge := hgood_x0 a.1 ha_box b.1 hb_box
      simpa only [hGB] using hge
    have hcard_B : 1 ≤ Fintype.card B := by
      rw [Fintype.card_coe]; exact Finset.card_pos.2 hBne
    have hlb := norm_det_ge_of_inv_entry_le S₀ hS₀_det hcard_B hKgood hS₀_inv
    rw [Fintype.card_coe] at hlb
    exact hm_low.trans hlb
  let E_bad : Set (Fin b → ℝ) :=
    {x : Fin b → ℝ | (∀ i, x i ∈ Set.Icc (x_c i - r / 3) (x_c i + r / 3)) ∧
      ‖g (fun i ↦ (x i : ℂ))‖ < Real.exp (m_low - H_cartan)}
  refine ⟨E_bad, fun _ hx ↦ hx.1,
    Complex.volume_sublevel_holomorphic_pi_shifted_le hb x_c hr hg_cont hg_diff hmM hH hg_M
      ⟨x₀, hx₀_mem, hg_m⟩, ?_⟩
  rintro x ⟨hx_cube, hx_not⟩
  have hge : Real.exp (m_low - H_cartan) ≤ ‖g (fun i ↦ (x i : ℂ))‖ :=
    not_lt.1 fun hlt ↦ hx_not ⟨hx_cube, hlt⟩
  simpa only [g, hM_real_schur x] using hge

/-! ### 5. Non-Vacuity Witnesses -/

/-- Positive `[Nontrivial]` witness for `IsRealAnalyticPeriodic.exists_holomorphic_strip_lipschitz`
instantiated at `x ↦ cos (2 * π * x 0)`. -/
theorem exists_holomorphic_strip_lipschitz_cos_two_pi_witness {b : ℕ} [NeZero b] :
    ∃ ρ > 0, ∃ M > 0, ∃ L > 0, ∃ V : (Fin b → ℂ) → ℂ,
      (∀ w, (∀ i, |(w i).im| < ρ) → ‖V w‖ ≤ M) ∧
      (∀ x : Fin b → ℝ,
        V (fun i ↦ (x i : ℂ)) = (Real.cos (2 * Real.pi * x ⟨0, NeZero.pos b⟩) : ℂ)) ∧
      (∀ (w₁ w₂ : Fin b → ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ ρ / 4 →
        (∀ i, |(w₁ i).im| ≤ ρ / 2) → (∀ i, |(w₂ i).im| ≤ ρ / 2) →
        (∀ i, ‖w₁ i - w₂ i‖ ≤ δ) → ‖V w₁ - V w₂‖ ≤ L * δ) := by
  obtain ⟨ρ, hρ, M, hM, L, hL, V, _, hbdd, hreal, _, hlip⟩ :=
    (isRealAnalyticPeriodic_cos_two_pi (b := b)).exists_holomorphic_strip_lipschitz
  exact ⟨ρ, hρ, M, hM, L, hL, V, hbdd, hreal, hlip⟩

/-- Positive `[Nontrivial]` witness for `greenMatrix`, `det_greenMatrix_ne_zero`, and
`greenMatrix_inv_eq_greenEntry` on `latticeBox 1 0 = {0}` with `A = 0`, `V = 0`, `z = I`. -/
theorem greenMatrix_zero_inv_witness :
    let Λ := latticeBox 1 0
    let M := (greenMatrix (fun _ _ ↦ (0 : ℂ)) (fun _ ↦ (0 : ℂ)) Complex.I).submatrix
      (Subtype.val : Λ → _) Subtype.val
    M.det ≠ 0 ∧ M⁻¹ ⟨0, by simp [Λ]⟩ ⟨0, by simp [Λ]⟩ = Complex.I := by
  intro Λ M
  have hA : IsLongRangeKernel 1 1 (fun _ _ : Fin 1 → ℤ ↦ (0 : ℂ)) := isLongRangeKernel_zero 1
  have hV : BddAbove (Set.range fun _ : Fin 1 → ℤ ↦ |(0 : ℝ)|) := ⟨0, by simp⟩
  have hdet : M.det ≠ 0 := det_greenMatrix_ne_zero hA hV (by simp) Λ
  refine ⟨hdet, ?_⟩
  have h0 : (0 : Fin 1 → ℤ) ∈ Λ := by simp [Λ]
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M (Ne.isUnit hdet)) ⟨0, h0⟩) ⟨0, h0⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
  have hsum : ∑ k : Λ, M ⟨0, h0⟩ k * M⁻¹ k ⟨0, h0⟩ =
      M ⟨0, h0⟩ ⟨0, h0⟩ * M⁻¹ ⟨0, h0⟩ ⟨0, h0⟩ := by
    refine Finset.sum_eq_single (⟨0, h0⟩ : Λ) (fun k _ hk ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    exfalso; apply hk; ext i
    have hk0 := mem_latticeBox_iff.1 k.2 i
    change k.1 i = (0 : Fin 1 → ℤ) i
    simp only [Pi.zero_apply]
    omega
  rw [hsum] at hmul
  have hM00 : M ⟨0, h0⟩ ⟨0, h0⟩ = -Complex.I := by simp [M, greenMatrix_apply]
  rw [hM00] at hmul
  calc M⁻¹ ⟨0, h0⟩ ⟨0, h0⟩ = Complex.I * (-Complex.I * M⁻¹ ⟨0, h0⟩ ⟨0, h0⟩) := by
        rw [← mul_assoc]; simp
    _ = Complex.I * 1 := by rw [hmul]
    _ = Complex.I := mul_one _

/-- Positive `[Nontrivial]` witness for `exists_cube_badSet_of_goodUnion_and_goodPoint` with
`b = 1`, `N = 0`, `G = ∅`, `B = {0}`, `v x = cos (2 * π * x 0)`, and `z = I`. -/
theorem exists_cube_badSet_const_potential_witness :
    ∃ r > 0, ∃ M_up : ℝ, ∃ E_bad ⊆ {x : Fin 1 → ℝ | ∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)},
      volume E_bad ≤ ENNReal.ofReal (200 * (1 : ℝ) * r ^ 1 *
        Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (1 - 1)) *
          (1 / (M_up - 0 + 1)) ^ ((1 : ℝ)⁻¹))) ∧
      ∀ x ∈ {x : Fin 1 → ℝ | ∀ i, x i ∈ Set.Icc (-r / 3) (r / 3)} \ E_bad,
        Real.exp (0 - 1) ≤
          ‖(schurComp (greenMatrix (fun _ _ ↦ (0 : ℂ))
            (fun _ ↦ (Real.cos (2 * Real.pi * x 0) : ℂ)) Complex.I)
            ∅ (latticeBox 1 0)).det‖ := by
  obtain ⟨ρ, hρ, M_V, _, L_V, _, V, hV_diff, hV_bdd, hV_real, _, hV_lip⟩ :=
    (isRealAnalyticPeriodic_cos_two_pi (b := 1)).exists_holomorphic_strip_lipschitz
  let r : ℝ := ρ / 8
  have hr : 0 < r := by positivity
  let M_up : ℝ := M_V + 2
  have hA := isLongRangeKernel_zero 1
  have hBne : (latticeBox 1 0).Nonempty := ⟨0, by simp⟩
  have hBcard : (latticeBox 1 0).card = 1 := by
    rw [latticeBox_def, Fintype.card_piFinset]
    simp
  have hgood0 : ∀ u ∈ latticeBox 1 0, ∀ v' ∈ latticeBox 1 0,
      ‖greenEntry (longRangeOp (fun _ _ ↦ (0 : ℂ))
        (fun _ ↦ Real.cos (2 * Real.pi * (0 : Fin 1 → ℝ) 0)))
        (latticeBox 1 0 : Set (Fin 1 → ℤ)) Complex.I u v'‖ ≤ 1 := fun u _ v' _ ↦
    (norm_greenEntry_le_norm_greenOp _ _ _ _ _).trans <|
      (norm_greenOp_le (isSelfAdjoint_longRangeOp hA _) _ (by simp)).trans_eq (by simp)
  have hMup_le : ((latticeBox 1 0).card : ℝ) *
      (M_V + ‖Complex.I‖ + 1 + ((∅ : Finset (Fin 1 → ℤ)).card : ℝ) ^ 2 * 1 ^ 2 * (2 * 0)) ^
        (latticeBox 1 0).card ≤ Real.exp M_up := by
    rw [hBcard]; simp only [Nat.cast_one, pow_one, Complex.norm_I, Finset.card_empty,
      Nat.cast_zero, zero_pow two_ne_zero, zero_mul, add_zero, one_mul]
    have h1 := Real.add_one_le_exp M_up
    dsimp only [M_up] at h1 ⊢; linarith
  obtain ⟨E_bad, hE_sub, hE_vol, hE_good⟩ :=
    exists_cube_badSet_of_goodUnion_and_goodPoint (b := 1) (N := 0) le_rfl (C₁ := 1) (c₁ := 1)
      (ρ := ρ) (M_V := M_V) (L_V := L_V) (r := r) (L_f := 1) (K_G0 := 0) (K_good := 1)
      (M_up := M_up) (m_low := 0) (H_cartan := 1) hA hρ hV_diff hV_bdd hV_real hV_lip
      (f := fun _ x ↦ x) (fC := fun _ w ↦ w) (0 : Fin 1 → ℝ) hr zero_le_one
      (by dsimp only [r]; linarith)
      (fun _ _ ↦ rfl)
      (fun _ _ ↦ continuousOn_id)
      (fun _ _ w _ i ↦ fun ζ _ ↦ by
        have hupd : DifferentiableAt ℂ (fun ξ : ℂ ↦ Function.update w i ξ) ζ :=
          differentiableAt_pi.2 fun j ↦ by
            by_cases hj : j = i
            · subst hj; simp
            · simp only [Function.update_of_ne hj]; exact differentiableAt_const _
        exact hupd.differentiableWithinAt)
      (fun _ _ w hw i ↦ by
        have h1 := Metric.mem_ball.1 (hw i)
        simpa [dist_eq_norm] using h1.le)
      (z := Complex.I) (by simp) (G := ∅) (B := latticeBox 1 0) (by simp)
      (Finset.disjoint_empty_left _) hBne le_rfl (fun _ hu ↦ absurd hu (Finset.notMem_empty _))
      (by simp) (0 : Fin 1 → ℝ) (fun _ ↦ by constructor <;> linarith) zero_lt_one hgood0
      (by dsimp only [M_up]; linarith) zero_lt_one
      (by simpa [hBcard] using hMup_le)
      (by simp [hBcard])
  refine ⟨r, hr, M_up, E_bad, ?_, ?_, ?_⟩
  · simpa only [neg_div, Pi.zero_apply, zero_sub, zero_add] using hE_sub
  · simpa only [Nat.cast_one] using hE_vol
  · intro x hx
    have hx' : x ∈ {x : Fin 1 → ℝ | ∀ i, x i ∈ Set.Icc ((0 : Fin 1 → ℝ) i - r / 3)
        ((0 : Fin 1 → ℝ) i + r / 3)} \ E_bad := by
      simpa only [neg_div, Pi.zero_apply, zero_sub, zero_add] using hx
    simpa only [Fin.mk_zero] using hE_good x hx'

end Dynamics
