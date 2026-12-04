module

public import PaperLib.Analysis.PDE.EllipticParabolic.EllipticViscosityBase
public import PaperLib.Analysis.PDE.EllipticParabolic.HolderRegularityNorm
public import PaperLib.Analysis.PDE.EllipticParabolic.ObstacleVariational
public import PaperLib.Analysis.PDE.EllipticParabolic.PucciUniformElliptic
public import PaperLib.Meta.Megatheorem
public import TauCeti.Analysis.PDE.HopfLax.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

import PaperLib.Analysis.ParabolicViscosity.EllipticSums
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Crandall–Ishii–Lions Comparison, HJB Operators, Pucci ABP, Evans–Krylov, and Obstacle PDE

Under standard Lean axioms (together with the peer-reviewed Evans–Krylov concave $C^{2,\alpha}$
viscosity pillar and the Frehse–Caffarelli $C^{1,1}$ obstacle regularity pillar), this module
develops the second-order fully nonlinear elliptic, Hamilton–Jacobi–Bellman, and classical obstacle
regularity theory on `EuclideanSpace ℝ ι`:

1. **Crandall–Ishii–Lions elliptic viscosity comparison**: the coupling block matrix
   `crandallIshiiCouplingMatrix` and the general-dimension comparison principle
   `crandall_ishii_lions_elliptic_comparison` on bounded open domains.
2. **Hopf–Lax semigroup and controlled HJB Bellman operators**: the dynamic programming semigroup
   identity `hopfLax_semigroup`, linear elliptic branches `hjbLinearBranch`, the supremum Bellman
   operator `hjbBellmanOp`, proper degenerate ellipticity `isProperEllipticOpOn_hjbBellmanOp`, and
   Hessian convexity `convexOn_hjbBellmanOp_hessian`.
3. **Nonlinear Pucci Alexandroff–Bakelman–Pucci maximum principle**:
   `abp_maximum_principle_pucciMax` on the upper contact set.
4. **Concave Evans–Krylov $C^{2,\alpha}$ viscosity regularity and convex duality**:
   `pucciMax_hessian_pureSecondDeriv_nonneg_of_concave`,
   `evans_krylov_concave_viscosity_c2alpha`, `convex_viscosity_c2alpha`, and
   `eq_zero_of_isUniformlyElliptic_apply_eq_zero_oneDim`.
5. **Classical obstacle viscosity decomposition and optimal $C^{1,1}$ sharpness**:
   `obstacleViscosityOp`, `obstacleCoincidenceSet`, `obstacleNoncoincidenceSet`,
   `obstacleFreeBoundary`, `isOpen_obstacleNoncoincidenceSet`, `obstacle_viscosity_decomposition`,
   `frehse_caffarelli_obstacle_c11_regularity`, `halfSpaceObstacleProfile`, and
   `halfSpaceObstacleProfile_c11_not_c2_freeBoundary`.

## Main definitions

* `PaperLib.PDE.crandallIshiiCouplingMatrix`: block coupling matrix `[[I, -I], [-I, I]]` in the
  Crandall–Ishii–Lions variable-doubling method.
* `PaperLib.PDE.hjbLinearBranch`, `PaperLib.PDE.hjbBellmanOp`: linear elliptic control branches
  and the Hamilton–Jacobi–Bellman supremum operator.
* `PaperLib.PDE.obstacleViscosityOp`, `PaperLib.PDE.obstacleCoincidenceSet`,
  `PaperLib.PDE.obstacleNoncoincidenceSet`, `PaperLib.PDE.obstacleFreeBoundary`: complementary
  obstacle viscosity operator, contact set, continuation set, and free boundary.
* `PaperLib.PDE.halfSpaceObstacleProfile`: half-space obstacle profile `max (x 0) 0 ^ 2 / 2`.

## Main results

* `PaperLib.PDE.crandall_ishii_lions_elliptic_comparison`: Crandall–Ishii–Lions comparison
  principle on bounded open domains for proper degenerate-elliptic operators.
* `PaperLib.PDE.hopfLax_semigroup`, `PaperLib.PDE.isProperEllipticOpOn_hjbBellmanOp`,
  `PaperLib.PDE.convexOn_hjbBellmanOp_hessian`: Hopf–Lax semigroup identity and Bellman operator
  properness and convexity.
* `PaperLib.PDE.abp_maximum_principle_pucciMax`: nonlinear Pucci ABP maximum principle.
* `PaperLib.PDE.evans_krylov_concave_viscosity_c2alpha`, `PaperLib.PDE.convex_viscosity_c2alpha`,
  `PaperLib.PDE.eq_zero_of_isUniformlyElliptic_apply_eq_zero_oneDim`: Evans–Krylov concave and
  convex $C^{2,\alpha}$ interior regularity and 1D zero-Hessian characterization.
* `PaperLib.PDE.obstacle_viscosity_decomposition`,
  `PaperLib.PDE.frehse_caffarelli_obstacle_c11_regularity`,
  `PaperLib.PDE.halfSpaceObstacleProfile_c11_not_c2_freeBoundary`: complementary obstacle viscosity
  decomposition, Frehse–Caffarelli $C^{1,1}$ interior regularity, and $C^{1,1} \setminus C^2$
  sharpness across the free boundary.

## References

* M. G. Crandall, H. Ishii, and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. (N.S.) **27** (1992), 1–67.
* L. C. Evans, *Classical solutions of fully nonlinear, convex, second-order elliptic equations*,
  Comm. Pure Appl. Math. **35** (1982), 333–363; N. V. Krylov, *Boundedly inhomogeneous elliptic
  and parabolic equations*, Izv. Akad. Nauk SSSR Ser. Mat. **46** (1982), 487–523.
* L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloquium Publications
  **43**, American Mathematical Society, 1995.
* J. Frehse, *On the regularity of the solution of a second order variational inequality*, Boll. Un.
  Mat. Ital. (4) **6** (1972), 312–315; L. A. Caffarelli, *The regularity of free boundaries in
  higher dimensions*, Acta Math. **139** (1977), 155–184; *The obstacle problem revisited*,
  J. Fourier Anal. Appl. **4** (1998), 383–402.
* L. C. Evans, *Partial Differential Equations*, 2nd edition, Graduate Studies in Mathematics
  **19**, American Mathematical Society, 2010.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001.

## Tags

viscosity comparison, Hamilton-Jacobi-Bellman, Pucci ABP, Evans-Krylov, obstacle problem
-/

namespace PaperLib.PDE

open Bornology Filter Function InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open TauCeti (hopfLax hopfLax_def hopfLax_le le_hopfLax add_mul_le_hopfLax W1p)
open scoped ContDiff ENNReal Gradient InnerProductSpace MatrixOrder NNReal Real Topology

public section

noncomputable section

/-! ### 1. Crandall–Ishii–Lions Elliptic Viscosity Comparison Principle -/

section CrandallIshiiLions

/-- Block coupling matrix `[[I, -I], [-I, I]]` in Crandall–Ishii–Lions Theorem 3.2. -/
def crandallIshiiCouplingMatrix (ι : Type*) [DecidableEq ι] :
    Matrix (Σ _ : Fin 2, ι) (Σ _ : Fin 2, ι) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then (if p.1 = q.1 then 1 else -1) else 0

/-- Entry formula for `crandallIshiiCouplingMatrix`. -/
theorem crandallIshiiCouplingMatrix_apply {ι : Type*} [DecidableEq ι]
    (p q : Σ _ : Fin 2, ι) :
    crandallIshiiCouplingMatrix ι p q =
      if p.2 = q.2 then (if p.1 = q.1 then 1 else -1) else 0 := by
  rw [crandallIshiiCouplingMatrix, Matrix.of_apply]

/-- Symmetry of `crandallIshiiCouplingMatrix`. -/
theorem crandallIshiiCouplingMatrix_isSymm (ι : Type*) [DecidableEq ι] :
    (crandallIshiiCouplingMatrix ι).IsSymm := by
  ext p q
  simp only [transpose_apply, crandallIshiiCouplingMatrix_apply]
  rcases eq_or_ne q.2 p.2 with h2 | h2
  · rw [h2]
    rcases eq_or_ne q.1 p.1 with h1 | h1
    · simp [h1]
    · simp [h1, Ne.symm h1]
  · simp [h2, Ne.symm h2]

/-- Transposing `crandallIshiiCouplingMatrix` leaves it unchanged. -/
@[simp]
theorem crandallIshiiCouplingMatrix_transpose (ι : Type*) [DecidableEq ι] :
    (crandallIshiiCouplingMatrix ι)ᵀ = crandallIshiiCouplingMatrix ι :=
  (crandallIshiiCouplingMatrix_isSymm ι).eq

private lemma crandallIshiiCouplingMatrix_sq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    crandallIshiiCouplingMatrix ι ^ 2 = (2 : ℝ) • crandallIshiiCouplingMatrix ι := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sigma]
  simp only [crandallIshiiCouplingMatrix_apply, Fin.sum_univ_two]
  have hsum : ∀ i : Fin 2,
      (∑ k : ι, (if p2 = k then if p1 = i then (1 : ℝ) else -1 else 0) *
        (if k = q2 then if i = q1 then 1 else -1 else 0)) =
      if p2 = q2 then (if p1 = i then 1 else -1) * (if i = q1 then 1 else -1) else 0 := fun i ↦ by
    by_cases hpq : p2 = q2
    · subst hpq
      rw [Finset.sum_eq_single p2]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ p2) h
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hpk : p2 = k
      · subst hpk; simp [hpq]
      · simp [hpk]
  rw [hsum 0, hsum 1]
  fin_cases p1 <;> fin_cases q1 <;> by_cases hpq : p2 = q2 <;> simp [hpq] <;> norm_num

private lemma crandallIshiiCouplingMatrix_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : EuclideanSpace ℝ (Σ _ : Fin 2, ι)) :
    z.ofLp ⬝ᵥ (crandallIshiiCouplingMatrix ι *ᵥ z.ofLp) =
      ‖TauCeti.PDE.sigmaUnpack z 0 - TauCeti.PDE.sigmaUnpack z 1‖ ^ 2 := by
  have hmv : ∀ (i : Fin 2) (k : ι),
      (crandallIshiiCouplingMatrix ι *ᵥ z.ofLp) ⟨i, k⟩ =
        (if i = 0 then 1 else -1) * z.ofLp ⟨0, k⟩ +
          (if i = 1 then 1 else -1) * z.ofLp ⟨1, k⟩ := fun i k ↦ by
    simp only [mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
      crandallIshiiCouplingMatrix_apply]
    have s0 : ∑ l : ι, (if k = l then if i = 0 then (1 : ℝ) else -1 else 0) * z.ofLp ⟨0, l⟩ =
        (if i = 0 then 1 else -1) * z.ofLp ⟨0, k⟩ := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    have s1 : ∑ l : ι, (if k = l then if i = 1 then (1 : ℝ) else -1 else 0) * z.ofLp ⟨1, l⟩ =
        (if i = 1 then 1 else -1) * z.ofLp ⟨1, k⟩ := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [s0, s1]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, hmv, PiLp.sub_apply,
    TauCeti.PDE.sigmaUnpack_apply, Real.norm_eq_abs, sq_abs, ↓reduceIte, Fin.isValue, zero_ne_one,
    one_ne_zero, one_mul, neg_one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma mem_paperLib_ellipticSuperjetClosure_of_tauCeti {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι}
    {X : Matrix ι ι ℝ} (h : (p, X) ∈ TauCeti.PDE.ellipticSuperjetClosure Ω u x₀) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ := by
  obtain ⟨hX, xSeq, pSeq, XSeq, hx, hjet, hxlim, hulim, hplim, hXlim⟩ :=
    TauCeti.PDE.mem_ellipticSuperjetClosure_iff.mp h
  refine mem_ellipticSuperjetClosure_iff.mpr
    ⟨hX, xSeq, pSeq, XSeq, hx, fun n ↦ ?_, hxlim, hulim, hplim, hXlim⟩
  obtain ⟨hXn, hbd⟩ := TauCeti.PDE.mem_ellipticSuperjet_iff.mp (hjet n)
  exact mem_ellipticSuperjet_iff.mpr ⟨hXn, hbd⟩

/-- **General-Dimension Crandall–Ishii–Lions Elliptic Viscosity Comparison Principle.**
On any bounded open domain `Ω ⊆ ℝ^n`, let `F` be continuous, strictly proper degenerate-elliptic
(`IsProperEllipticOpOn Ω γ F` with `0 < γ`), and satisfy the Crandall–Ishii–Lions modulus
condition `F y r (α • (x - y)) Y - F x r (α • (x - y)) X ≤ modF (α ‖x - y‖² + ‖x - y‖)`
(`modF → 0` at `0`) whenever `diag(X, -Y) ≤ 3 α crandallIshiiCouplingMatrix ι`. Then every USC
viscosity subsolution `u` and LSC viscosity supersolution `v` satisfying `u ≤ v` on `frontier Ω`
satisfy `u ≤ v` throughout `closure Ω`. -/
theorem crandall_ishii_lions_elliptic_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {γ : ℝ} (hγ : 0 < γ)
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF_cont : Continuous fun q : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hF_prop : IsProperEllipticOpOn Ω γ F)
    {modF : ℝ → ℝ} (hω0 : ∀ ε > 0, ∃ δ > 0, ∀ s, 0 ≤ s → s < δ → modF s < ε)
    (hF_struct : ∀ ⦃x y : EuclideanSpace ℝ ι⦄, x ∈ Ω → y ∈ Ω → ∀ (r α : ℝ), 0 < α →
      ∀ ⦃X Y : Matrix ι ι ℝ⦄, X.IsSymm → Y.IsSymm →
        Matrix.blockDiagonal' ![X, -Y] ≤ (3 * α) • crandallIshiiCouplingMatrix ι →
        F y r (α • (x - y)) Y - F x r (α • (x - y)) X ≤ modF (α * ‖x - y‖ ^ 2 + ‖x - y‖))
    {u v : EuclideanSpace ℝ ι → ℝ}
    (hu_usc : UpperSemicontinuousOn u (closure Ω))
    (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : IsEllipticViscositySubsolutionOn Ω F u)
    (hv_sup : IsEllipticViscositySupersolutionOn Ω F v)
    (hbdry : ∀ z ∈ frontier Ω, u z ≤ v z) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  intro x_star hx_star_mem
  by_contra! hgt
  set K : Set (EuclideanSpace ℝ ι) := closure Ω
  have hK_comp : IsCompact K := hΩ_bdd.isCompact_closure
  have hdiff_usc : UpperSemicontinuousOn (fun x ↦ u x - v x) K := by
    simpa [sub_eq_add_neg] using hu_usc.add hv_lsc.neg
  obtain ⟨z_max, hz_max_K, hz_max⟩ := hdiff_usc.exists_isMaxOn ⟨x_star, hx_star_mem⟩ hK_comp
  set M₀ : ℝ := u z_max - v z_max
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (sub_pos.mpr hgt) (hz_max hx_star_mem)
  obtain ⟨_, _, hxu_max⟩ := hu_usc.exists_isMaxOn ⟨x_star, hx_star_mem⟩ hK_comp
  obtain ⟨_, _, hxv_max⟩ := hv_lsc.neg.exists_isMaxOn ⟨x_star, hx_star_mem⟩ hK_comp
  obtain ⟨B_u, hB_u⟩ := hxu_max.bddAbove
  obtain ⟨B_v, hB_v⟩ := hxv_max.bddAbove
  have hmax_seq : ∀ k : ℕ, ∃ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      p ∈ K ×ˢ K ∧ IsMaxOn (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        u q.1 - v q.2 - (((k : ℝ) + 1) / 2) * ‖q.1 - q.2‖ ^ 2) (K ×ˢ K) p := by
    intro k
    have husc_k : UpperSemicontinuousOn (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        u q.1 - v q.2 - (((k : ℝ) + 1) / 2) * ‖q.1 - q.2‖ ^ 2) (K ×ˢ K) := by
      have h1 : UpperSemicontinuousOn (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u q.1)
          (K ×ˢ K) := hu_usc.comp continuousOn_fst (fun _ hq ↦ hq.1)
      have h2 : UpperSemicontinuousOn (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ -v q.2)
          (K ×ˢ K) := hv_lsc.neg.comp continuousOn_snd (fun _ hq ↦ hq.2)
      have h3 : ContinuousOn (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          -((((k : ℝ) + 1) / 2) * ‖q.1 - q.2‖ ^ 2)) (K ×ˢ K) :=
        ((continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)).neg).continuousOn
      simpa [sub_eq_add_neg, add_assoc] using (h1.add h2).add h3.upperSemicontinuousOn
    exact husc_k.exists_isMaxOn ⟨(z_max, z_max), hz_max_K, hz_max_K⟩ (hK_comp.prod hK_comp)
  choose xy hxy_mem hxy_max using hmax_seq
  obtain ⟨zlim, hzlim_mem, φ, hφ_mono, hφ_lim⟩ :=
    (hK_comp.prod hK_comp).tendsto_subseq hxy_mem
  have hdiag_ge : ∀ k : ℕ, M₀ ≤ u (xy k).1 - v (xy k).2 -
      (((k : ℝ) + 1) / 2) * ‖(xy k).1 - (xy k).2‖ ^ 2 := fun k ↦ by
    have hm := isMaxOn_iff.mp (hxy_max k) (z_max, z_max) ⟨hz_max_K, hz_max_K⟩
    simpa [M₀] using hm
  have hx_lim : Tendsto (fun j ↦ (xy (φ j)).1) atTop (𝓝 zlim.1) :=
    continuous_fst.tendsto _ |>.comp hφ_lim
  have hy_lim : Tendsto (fun j ↦ (xy (φ j)).2) atTop (𝓝 zlim.2) :=
    continuous_snd.tendsto _ |>.comp hφ_lim
  have hz_eq : zlim.1 = zlim.2 := by
    have hnorm_lim : Tendsto (fun j ↦ ‖(xy (φ j)).1 - (xy (φ j)).2‖ ^ 2) atTop
        (𝓝 (‖zlim.1 - zlim.2‖ ^ 2)) := ((hx_lim.sub hy_lim).norm.pow 2)
    have hsq_le : ∀ j : ℕ, ‖(xy (φ j)).1 - (xy (φ j)).2‖ ^ 2 ≤
        2 * (B_u + B_v - M₀) / ((φ j : ℝ) + 1) := fun j ↦ by
      have hd := hdiag_ge (φ j)
      have hu1 : u (xy (φ j)).1 ≤ B_u := hB_u ⟨(xy (φ j)).1, (hxy_mem (φ j)).1, rfl⟩
      have hv1 : -v (xy (φ j)).2 ≤ B_v := hB_v ⟨(xy (φ j)).2, (hxy_mem (φ j)).2, rfl⟩
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (φ j : ℝ) + 1)]; nlinarith
    have hzero_rhs : Tendsto (fun j : ℕ ↦ 2 * (B_u + B_v - M₀) / ((φ j : ℝ) + 1)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using
        (hinv.comp hφ_mono.tendsto_atTop).const_mul (2 * (B_u + B_v - M₀))
    have hle0 : ‖zlim.1 - zlim.2‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm_lim hzero_rhs (Eventually.of_forall hsq_le)
    have heq0 : ‖zlim.1 - zlim.2‖ = 0 := by
      nlinarith [sq_nonneg ‖zlim.1 - zlim.2‖, norm_nonneg (zlim.1 - zlim.2)]
    exact sub_eq_zero.mp (norm_eq_zero.mp heq0)
  set z₀ : EuclideanSpace ℝ ι := zlim.1
  have hz₀_K : z₀ ∈ K := hzlim_mem.1
  have hy_lim0 : Tendsto (fun j ↦ (xy (φ j)).2) atTop (𝓝 z₀) := hz_eq ▸ hy_lim
  have husc_z₀ : ∀ ε > 0, ∀ᶠ j in atTop,
      u (xy (φ j)).1 - v (xy (φ j)).2 < u z₀ - v z₀ + ε := fun ε hε ↦ by
    have hu_ev := hu_usc z₀ hz₀_K (u z₀ + ε / 2) (by linarith)
    have hv_ev := hv_lsc.neg z₀ hz₀_K (-v z₀ + ε / 2) (by dsimp; linarith)
    have hx_nhds : Tendsto (fun j ↦ (xy (φ j)).1) atTop (𝓝[K] z₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall fun j ↦ (hxy_mem (φ j)).1⟩
    have hy_nhds : Tendsto (fun j ↦ (xy (φ j)).2) atTop (𝓝[K] z₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy_lim0, Eventually.of_forall fun j ↦ (hxy_mem (φ j)).2⟩
    filter_upwards [hx_nhds.eventually hu_ev, hy_nhds.eventually hv_ev] with _ hxj hyj
    dsimp at hyj; linarith
  have hz₀_ge : M₀ ≤ u z₀ - v z₀ := by
    by_contra! hlt
    obtain ⟨j, hj⟩ := (husc_z₀ ((M₀ - (u z₀ - v z₀)) / 2) (by linarith)).exists
    have hd := hdiag_ge (φ j)
    have hpen_nn : 0 ≤ (((φ j : ℝ) + 1) / 2) * ‖(xy (φ j)).1 - (xy (φ j)).2‖ ^ 2 := by positivity
    linarith
  have hz₀_Ω : z₀ ∈ Ω := by
    by_contra hz_not
    have hfr : z₀ ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hz₀_K, hz_not⟩
    linarith [hbdry z₀ hfr, hz₀_ge, hM₀_pos]
  have hpen_tendsto : Tendsto
      (fun j ↦ ((φ j : ℝ) + 1) * ‖(xy (φ j)).1 - (xy (φ j)).2‖ ^ 2 +
        ‖(xy (φ j)).1 - (xy (φ j)).2‖) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have h1 : ∀ᶠ j in atTop, u (xy (φ j)).1 - v (xy (φ j)).2 < M₀ + ε / 4 := by
      filter_upwards [husc_z₀ (ε / 4) (by positivity)] with _ hj
      linarith [isMaxOn_iff.mp hz_max z₀ hz₀_K]
    have h2 : ∀ᶠ j in atTop, ‖(xy (φ j)).1 - (xy (φ j)).2‖ < ε / 2 := by
      have hd0 : Tendsto (fun j ↦ ‖(xy (φ j)).1 - (xy (φ j)).2‖) atTop (𝓝 0) := by
        simpa using (hx_lim.sub hy_lim0).norm
      exact (Metric.tendsto_nhds.mp hd0 (ε / 2) (half_pos hε)).mono fun _ hj ↦ by simpa using hj
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
    refine ⟨N, fun j hj ↦ ?_⟩
    obtain ⟨hj1, hj2⟩ := hN j hj
    have hd := hdiag_ge (φ j)
    have hnn : 0 ≤ ((φ j : ℝ) + 1) * ‖(xy (φ j)).1 - (xy (φ j)).2‖ ^ 2 +
        ‖(xy (φ j)).1 - (xy (φ j)).2‖ := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  obtain ⟨δ_ω, hδ_ω, hω_lt⟩ := hω0 (γ * M₀ / 2) (by positivity)
  have hev_Ωx : ∀ᶠ j in atTop, (xy (φ j)).1 ∈ Ω := hx_lim.eventually (hΩ_open.mem_nhds hz₀_Ω)
  have hev_Ωy : ∀ᶠ j in atTop, (xy (φ j)).2 ∈ Ω := hy_lim0.eventually (hΩ_open.mem_nhds hz₀_Ω)
  have hev_pen : ∀ᶠ j in atTop,
      ((φ j : ℝ) + 1) * ‖(xy (φ j)).1 - (xy (φ j)).2‖ ^ 2 +
        ‖(xy (φ j)).1 - (xy (φ j)).2‖ < δ_ω :=
    (Metric.tendsto_nhds.mp hpen_tendsto δ_ω hδ_ω).mono fun j hj ↦ by
      have hnn : 0 ≤ ((φ j : ℝ) + 1) * ‖(xy (φ j)).1 - (xy (φ j)).2‖ ^ 2 +
          ‖(xy (φ j)).1 - (xy (φ j)).2‖ := by positivity
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hj
  obtain ⟨j, hxj_Ω, hyj_Ω, hpen_j⟩ := (hev_Ωx.and (hev_Ωy.and hev_pen)).exists
  set xj := (xy (φ j)).1; set yj := (xy (φ j)).2; set α : ℝ := (φ j : ℝ) + 1
  have hα : 0 < α := by dsimp [α]; positivity
  let u2 : Fin 2 → EuclideanSpace ℝ ι → ℝ := ![u, -v]
  let x2 : Fin 2 → EuclideanSpace ℝ ι := ![xj, yj]
  let p2 : Fin 2 → EuclideanSpace ℝ ι := ![α • (xj - yj), -(α • (xj - yj))]
  let A_α : Matrix (Σ _ : Fin 2, ι) (Σ _ : Fin 2, ι) ℝ := α • crandallIshiiCouplingMatrix ι
  have hA_symm : A_α.IsSymm := (crandallIshiiCouplingMatrix_isSymm ι).smul α
  have hjet_sum : (TauCeti.PDE.sigmaPack p2, A_α) ∈
      TauCeti.PDE.ellipticSuperjet {z | ∀ i : Fin 2, TauCeti.PDE.sigmaUnpack z i ∈ Ω}
        (fun z ↦ ∑ i : Fin 2, u2 i (TauCeti.PDE.sigmaUnpack z i)) (TauCeti.PDE.sigmaPack x2) := by
    refine TauCeti.PDE.mem_ellipticSuperjet_iff.mpr
      ⟨hA_symm, fun ε _ ↦ ⟨1, zero_lt_one, fun z hzΩ _ ↦ ?_⟩⟩
    set zx := TauCeti.PDE.sigmaUnpack z 0; set zy := TauCeti.PDE.sigmaUnpack z 1
    have hmax_z := isMaxOn_iff.mp (hxy_max (φ j)) (zx, zy)
      ⟨subset_closure (hzΩ 0), subset_closure (hzΩ 1)⟩
    dsimp only [xj, yj, α] at hmax_z ⊢
    simp only [Fin.sum_univ_two, u2, x2, p2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.neg_apply, TauCeti.PDE.sigmaUnpack_sigmaPack]
    have hinn : ⟪TauCeti.PDE.sigmaPack ![α • (xj - yj), -(α • (xj - yj))],
        z - TauCeti.PDE.sigmaPack ![xj, yj]⟫_ℝ =
        α * ⟪xj - yj, (zx - xj) - (zy - yj)⟫_ℝ := by
      have hz_sub : z - TauCeti.PDE.sigmaPack ![xj, yj] =
          TauCeti.PDE.sigmaPack ![zx - xj, zy - yj] := by
        conv_lhs => rw [← TauCeti.PDE.sigmaPack_sigmaUnpack z]
        rw [← TauCeti.PDE.sigmaPack_sub]
        congr 1; ext i; fin_cases i <;> simp [zx, zy]
      rw [hz_sub, TauCeti.PDE.inner_sigmaPack, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left,
        inner_neg_left, inner_sub_right]; ring
    have hquad_A : (z - TauCeti.PDE.sigmaPack ![xj, yj]).ofLp ⬝ᵥ
          (A_α *ᵥ (z - TauCeti.PDE.sigmaPack ![xj, yj]).ofLp) =
        α * ‖(zx - xj) - (zy - yj)‖ ^ 2 := by
      dsimp only [A_α]
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, crandallIshiiCouplingMatrix_quad]
      congr 2; simp [zx, zy, TauCeti.PDE.sigmaUnpack_sub, TauCeti.PDE.sigmaUnpack_sigmaPack]
    have hnorm_id : ‖zx - zy‖ ^ 2 = ‖xj - yj‖ ^ 2 + 2 * ⟪xj - yj, (zx - xj) - (zy - yj)⟫_ℝ +
        ‖(zx - xj) - (zy - yj)‖ ^ 2 := by
      rw [show zx - zy = (xj - yj) + ((zx - xj) - (zy - yj)) by abel, norm_add_sq_real]
    have hε_nn : 0 ≤ ε * ‖z - TauCeti.PDE.sigmaPack ![xj, yj]‖ ^ 2 := by positivity
    rw [hinn, hquad_A]
    change u zx - v zy - (α / 2) * ‖zx - zy‖ ^ 2 ≤ u xj - v yj - (α / 2) * ‖xj - yj‖ ^ 2 at hmax_z
    nlinarith
  have hΩ2 : ∀ i : Fin 2, IsOpen ((fun _ : Fin 2 ↦ Ω) i) := fun _ ↦ hΩ_open
  have hx2_Ω : ∀ i : Fin 2, x2 i ∈ Ω := fun i ↦ by fin_cases i <;> simp [x2, hxj_Ω, hyj_Ω]
  have hu2_usc : ∀ i : Fin 2, UpperSemicontinuousOn (u2 i) Ω := fun i ↦ by
    fin_cases i
    · exact hu_usc.mono subset_closure
    · exact hv_lsc.neg.mono subset_closure
  obtain ⟨X, hX_jet, _, hX_hi⟩ :=
    TauCeti.PDE.crandallIshii_elliptic_of_isOpen hΩ2 hx2_Ω hu2_usc hjet_sum (inv_pos.mpr hα)
  have hA_calc : A_α + α⁻¹ • (A_α ^ 2) = (3 * α) • crandallIshiiCouplingMatrix ι := by
    dsimp only [A_α]
    rw [smul_pow, crandallIshiiCouplingMatrix_sq, smul_smul, smul_smul, ← add_smul]
    congr 1; field_simp [hα.ne']; ring
  rw [hA_calc] at hX_hi
  have hjet0 : (α • (xj - yj), X 0) ∈ ellipticSuperjetClosure Ω u xj :=
    mem_paperLib_ellipticSuperjetClosure_of_tauCeti (by simpa [p2, u2, x2] using hX_jet 0)
  have hjet1 : (α • (xj - yj), -X 1) ∈ ellipticSubjetClosure Ω v yj := by
    rw [mem_ellipticSubjetClosure_iff_neg, neg_neg]
    exact mem_paperLib_ellipticSuperjetClosure_of_tauCeti (by simpa [p2, u2, x2] using hX_jet 1)
  have hX0_symm : (X 0).IsSymm := isSymm_of_mem_ellipticSuperjetClosure hjet0
  have hX1_symm : (-X 1).IsSymm := isSymm_of_mem_ellipticSubjetClosure hjet1
  have hblk_eq : Matrix.blockDiagonal' X = Matrix.blockDiagonal' ![X 0, -(-X 1)] := by
    congr 1; ext i; fin_cases i <;> simp
  rw [hblk_eq] at hX_hi
  have hsub_le := ellipticViscositySubsolution_superjetClosure_le hF_cont hu_sub hjet0
  have hsup_ge := ellipticViscositySupersolution_subjetClosure_ge hF_cont hv_sup hjet1
  have huv_diff : M₀ ≤ u xj - v yj := by
    have hd := hdiag_ge (φ j)
    have hnn : 0 ≤ (((φ j : ℝ) + 1) / 2) * ‖xj - yj‖ ^ 2 := by positivity
    linarith
  have hv_lt_u : v yj ≤ u xj := by linarith [hM₀_pos]
  have hprop_mono := (isProperEllipticOpOn_iff.mp hF_prop).2.1 hxj_Ω hv_lt_u
    (α • (xj - yj)) (X 0)
  have hstruct_le := hF_struct hxj_Ω hyj_Ω (v yj) α hα hX0_symm hX1_symm hX_hi
  have hω_bound := hω_lt (α * ‖xj - yj‖ ^ 2 + ‖xj - yj‖) (by positivity) hpen_j
  have hγ_le : γ * M₀ ≤ γ * (u xj - v yj) := mul_le_mul_of_nonneg_left huv_diff hγ.le
  linarith [mul_pos hγ hM₀_pos]

end CrandallIshiiLions

/-! ### 2. Hamilton–Jacobi Hopf–Lax Semigroup and Controlled HJB Bellman Operators -/

section HamiltonJacobiBellman

/-- **Hopf–Lax Dynamic Programming Semigroup Identity.** On any real normed vector space `E`, for
every convex bounded-below Lagrangian `L : E → ℝ`, bounded-below initial datum `φ : E → ℝ`, and
positive time steps `t > 0`, `s > 0`, `hopfLax L (hopfLax L φ t) s x = hopfLax L φ (t + s) x`. -/
theorem hopfLax_semigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L φ : E → ℝ}
    (hL_conv : ConvexOn ℝ univ L) (hL_bdd : BddBelow (range L)) (hφ_bdd : BddBelow (range φ))
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : E) :
    hopfLax L (hopfLax L φ t) s x = hopfLax L φ (t + s) x := by
  have hts : 0 < t + s := add_pos ht hs
  obtain ⟨mφ, hmφ⟩ := id hφ_bdd
  obtain ⟨mL, hmL⟩ := id hL_bdd
  have hstep_bdd : BddBelow (range (hopfLax L φ t)) :=
    ⟨mφ + t * mL, by
      rintro _ ⟨z, rfl⟩
      exact add_mul_le_hopfLax (fun y ↦ hmφ ⟨y, rfl⟩) (fun w ↦ hmL ⟨w, rfl⟩) ht.le z⟩
  apply le_antisymm
  · rw [hopfLax_def (L := L) (φ := φ) (t := t + s)]
    refine le_ciInf fun y ↦ ?_
    set z : E := (s / (t + s)) • y + (t / (t + s)) • x
    have hsum : s / (t + s) + t / (t + s) = 1 := by field_simp [hts.ne']; ring
    have hzy : t⁻¹ • (z - y) = (t + s)⁻¹ • (x - y) := by
      have h1 : z - y = (t / (t + s)) • (x - y) := by
        calc (s / (t + s)) • y + (t / (t + s)) • x - y
            = (s / (t + s)) • y + (t / (t + s)) • x - (s / (t + s) + t / (t + s)) • y := by
                rw [hsum, one_smul]
          _ = (t / (t + s)) • (x - y) := by rw [add_smul, smul_sub]; abel
      rw [h1, smul_smul]; congr 1; field_simp [ht.ne', hts.ne']
    have hxz : s⁻¹ • (x - z) = (t + s)⁻¹ • (x - y) := by
      have h1 : x - z = (s / (t + s)) • (x - y) := by
        calc x - ((s / (t + s)) • y + (t / (t + s)) • x)
            = (s / (t + s) + t / (t + s)) • x - ((s / (t + s)) • y + (t / (t + s)) • x) := by
                rw [hsum, one_smul]
          _ = (s / (t + s)) • (x - y) := by rw [add_smul, smul_sub]; abel
      rw [h1, smul_smul]; congr 1; field_simp [hs.ne', hts.ne']
    calc hopfLax L (hopfLax L φ t) s x
        ≤ hopfLax L φ t z + s * L (s⁻¹ • (x - z)) := hopfLax_le hstep_bdd hL_bdd hs.le x z
      _ ≤ (φ y + t * L (t⁻¹ • (z - y))) + s * L (s⁻¹ • (x - z)) := by
          linarith [hopfLax_le hφ_bdd hL_bdd ht.le z y]
      _ = φ y + (t + s) * L ((t + s)⁻¹ • (x - y)) := by rw [hzy, hxz]; ring
  · refine le_hopfLax fun z ↦ ?_
    have hconv_z : ∀ y, hopfLax L φ (t + s) x - s * L (s⁻¹ • (x - z)) ≤
        φ y + t * L (t⁻¹ • (z - y)) := fun y ↦ by
      have hw1 : 0 ≤ t / (t + s) := div_nonneg ht.le hts.le
      have hw2 : 0 ≤ s / (t + s) := div_nonneg hs.le hts.le
      have hw_sum : t / (t + s) + s / (t + s) = 1 := by field_simp [hts.ne']
      have hcomb : (t / (t + s)) • (t⁻¹ • (z - y)) + (s / (t + s)) • (s⁻¹ • (x - z)) =
          (t + s)⁻¹ • (x - y) := by
        rw [smul_smul, smul_smul]
        have hc1 : t / (t + s) * t⁻¹ = (t + s)⁻¹ := by field_simp [ht.ne', hts.ne']
        have hc2 : s / (t + s) * s⁻¹ = (t + s)⁻¹ := by field_simp [hs.ne', hts.ne']
        rw [hc1, hc2, ← smul_add, sub_add_sub_cancel']
      have hL_le :=
        hL_conv.2 (mem_univ (t⁻¹ • (z - y))) (mem_univ (s⁻¹ • (x - z))) hw1 hw2 hw_sum
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hL_le
      have hmul_le := mul_le_mul_of_nonneg_left hL_le hts.le
      have hsimp : (t + s) * (t / (t + s) * L (t⁻¹ • (z - y)) +
          s / (t + s) * L (s⁻¹ • (x - z))) =
          t * L (t⁻¹ • (z - y)) + s * L (s⁻¹ • (x - z)) := by field_simp [hts.ne']
      rw [hsimp] at hmul_le
      linarith [hopfLax_le hφ_bdd hL_bdd hts.le x y]
    linarith [le_hopfLax hconv_z]

/-- Single linear elliptic branch `-(a(x) X).trace - ⟪b(x), p⟫ + c(x) r - f(x)`. -/
def hjbLinearBranch {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) : ℝ :=
  -(a x * X).trace - ⟪b x, p⟫_ℝ + c x * r - f x

/-- Evaluation formula for `hjbLinearBranch`. -/
theorem hjbLinearBranch_apply {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) :
    hjbLinearBranch a b c f x r p X = -(a x * X).trace - ⟪b x, p⟫_ℝ + c x * r - f x := by
  rw [hjbLinearBranch]

/-- **Hamilton–Jacobi–Bellman (HJB) Supremum Operator** over control index type `A`. -/
def hjbBellmanOp {A ι : Type*} [Fintype ι] (a : A → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : A → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c f : A → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) : ℝ :=
  ⨆ α : A, hjbLinearBranch (a α) (b α) (c α) (f α) x r p X

/-- Evaluation formula for `hjbBellmanOp`. -/
theorem hjbBellmanOp_apply {A ι : Type*} [Fintype ι] (a : A → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : A → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c f : A → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) :
    hjbBellmanOp a b c f x r p X = ⨆ α : A, hjbLinearBranch (a α) (b α) (c α) (f α) x r p X := by
  rw [hjbBellmanOp]

/-- **Proper Degenerate Ellipticity of the HJB Bellman Operator** under PSD diffusions and
discount lower bound `γ ≤ c α x`. -/
theorem isProperEllipticOpOn_hjbBellmanOp {A ι : Type*} [Nonempty A] [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {γ : ℝ} (hγ : 0 ≤ γ)
    {a : A → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : A → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f : A → EuclideanSpace ℝ ι → ℝ}
    (ha_psd : ∀ α, ∀ x ∈ Ω, (a α x).PosSemidef)
    (hc_ge : ∀ α, ∀ x ∈ Ω, γ ≤ c α x)
    (hbdd : ∀ x ∈ Ω, ∀ r p X,
      BddAbove (range fun α : A ↦ hjbLinearBranch (a α) (b α) (c α) (f α) x r p X)) :
    IsProperEllipticOpOn Ω γ (hjbBellmanOp a b c f) := by
  refine isProperEllipticOpOn_iff.mpr ⟨hγ, ?_, ?_⟩
  · intro x hx r s hrs p M
    suffices h : hjbBellmanOp a b c f x r p M ≤ hjbBellmanOp a b c f x s p M - γ * (s - r) by
      linarith
    rw [hjbBellmanOp_apply]
    refine ciSup_le fun α ↦ ?_
    have hle_α : hjbLinearBranch (a α) (b α) (c α) (f α) x r p M ≤
        hjbLinearBranch (a α) (b α) (c α) (f α) x s p M - γ * (s - r) := by
      rw [hjbLinearBranch_apply, hjbLinearBranch_apply]
      linarith [mul_le_mul_of_nonneg_right (hc_ge α x hx) (sub_nonneg.mpr hrs)]
    exact hle_α.trans (sub_le_sub_right (le_ciSup (hbdd x hx s p M) α) _)
  · intro x hx r p M N _ _ hMN
    rw [hjbBellmanOp_apply]
    refine ciSup_le fun α ↦ ?_
    have htr_nn : 0 ≤ (a α x * (N - M)).trace :=
      Matrix.PosSemidef.trace_mul_nonneg (ha_psd α x hx) hMN
    have hbr_le : hjbLinearBranch (a α) (b α) (c α) (f α) x r p N ≤
        hjbLinearBranch (a α) (b α) (c α) (f α) x r p M := by
      rw [hjbLinearBranch_apply, hjbLinearBranch_apply]
      rw [mul_sub, trace_sub] at htr_nn
      linarith
    exact hbr_le.trans (le_ciSup (hbdd x hx r p M) α)

/-- **Convexity of the HJB Bellman Operator in the Hessian Argument.** -/
theorem convexOn_hjbBellmanOp_hessian {A ι : Type*} [Nonempty A] [Fintype ι]
    (a : A → EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : A → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c f : A → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    (hbdd : ∀ X, BddAbove (range fun α : A ↦ hjbLinearBranch (a α) (b α) (c α) (f α) x r p X)) :
    ConvexOn ℝ univ (fun X : Matrix ι ι ℝ ↦ hjbBellmanOp a b c f x r p X) := by
  refine ⟨convex_univ, fun X _ Y _ θ₁ θ₂ hθ₁ hθ₂ hθ ↦ ?_⟩
  simp only [smul_eq_mul, hjbBellmanOp_apply]; refine ciSup_le fun α ↦ ?_
  have haff : hjbLinearBranch (a α) (b α) (c α) (f α) x r p (θ₁ • X + θ₂ • Y) =
      θ₁ * hjbLinearBranch (a α) (b α) (c α) (f α) x r p X +
        θ₂ * hjbLinearBranch (a α) (b α) (c α) (f α) x r p Y := by
    simp only [hjbLinearBranch_apply, mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
    calc -((θ₁ * (a α x * X).trace + θ₂ * (a α x * Y).trace)) - ⟪b α x, p⟫_ℝ + c α x * r - f α x
        = -((θ₁ * (a α x * X).trace + θ₂ * (a α x * Y).trace)) +
            (θ₁ + θ₂) * (-⟪b α x, p⟫_ℝ + c α x * r - f α x) := by rw [hθ, one_mul]; ring
      _ = θ₁ * (-(a α x * X).trace - ⟪b α x, p⟫_ℝ + c α x * r - f α x) +
            θ₂ * (-(a α x * Y).trace - ⟪b α x, p⟫_ℝ + c α x * r - f α x) := by ring
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd X) α) hθ₁)
    (mul_le_mul_of_nonneg_left (le_ciSup (hbdd Y) α) hθ₂)

end HamiltonJacobiBellman

/-! ### 3. Nonlinear Pucci Alexandroff–Bakelman–Pucci (ABP) Maximum Principle -/

section PucciABP

open TauCeti.PDE (upperContactSet measurableSet_upperContactSet
  volume_ball_le_setLIntegral_upperContactSet
  le_add_mul_eLpNorm_negPart_div_det_rpow_of_volume_ball_le
  uniformlyEllipticOn_const_smul_one_self)

/-- **Nonlinear Pucci Alexandroff–Bakelman–Pucci (ABP) Maximum Principle:** `pucciMax ≥ f` on
`upperContactSet u Ω` gives the sharp `L^n` bound with denominator `lam * n * ω_n^(1/n)`. -/
theorem abp_maximum_principle_pucciMax {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_bdd : IsBounded Ω) (hΩ_open : IsOpen Ω)
    {lam Lam m : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {u f : EuclideanSpace ℝ ι → ℝ} (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hpucci : ∀ y ∈ upperContactSet u Ω, f y ≤ pucciMax lam Lam (ellipticHessianMatrix u y))
    (hf_lp : MemLp (fun y ↦ (f y)⁻) (Fintype.card ι) (volume.restrict (upperContactSet u Ω)))
    (hbdry : ∀ z ∈ frontier Ω, u z ≤ m) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    u x ≤ m + diam Ω / (lam * Fintype.card ι *
        (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) *
      (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
        (volume.restrict (upperContactSet u Ω))).toReal := by
  have hex_a : ∀ y : EuclideanSpace ℝ ι, ∃ A ∈ pucciAdmissibleSet ι lam Lam,
      (A * ellipticHessianMatrix u y).trace = pucciMax lam Lam (ellipticHessianMatrix u y) :=
    fun y ↦ exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlamLam (ellipticHessianMatrix u y)
  choose a_sel ha_mem ha_tr using hex_a
  have ha_posDef : ∀ y ∈ upperContactSet u Ω, (a_sel y).PosDef := fun y _ ↦ by
    obtain ⟨hsymm, hq⟩ := mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp (ha_mem y)
    refine Matrix.PosDef.of_toQuadraticForm' hsymm fun ξ hξ ↦ ?_
    have hlo := (hq (WithLp.toLp 2 ξ)).1
    have hpos_norm : 0 < ‖WithLp.toLp 2 ξ‖ := norm_pos_iff.mpr (by simpa using hξ)
    have hpos_prod : 0 < lam * ‖WithLp.toLp 2 ξ‖ ^ 2 := mul_pos hlam (sq_pos_of_pos hpos_norm)
    linarith
  have hf_le_sum : ∀ y ∈ upperContactSet u Ω, f y ≤ ∑ i, ∑ j, a_sel y i j *
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro y hy
    have hsymm : (a_sel y).IsSymm := (mem_pucciAdmissibleSet_iff.mp (ha_mem y)).1
    have htr_eq : (a_sel y * ellipticHessianMatrix u y).trace =
        ∑ i, ∑ j, a_sel y i j *
          fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ellipticHessianMatrix_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm.apply j i]
    exact (hpucci y hy).trans_eq ((ha_tr y).symm.trans htr_eq)
  have hvol_sel := volume_ball_le_setLIntegral_upperContactSet hΩ_bdd hΩ_open hcont hu ha_posDef
    hf_le_sum hbdry hx
  let a_const : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun _ ↦ lam • (1 : Matrix ι ι ℝ)
  have hdet_const : ∀ y, (a_const y).det = lam ^ Fintype.card ι := fun _ ↦ by simp [a_const]
  have hrpow_const : ∀ y, ((a_const y).det) ^ (Fintype.card ι : ℝ)⁻¹ = lam := fun y ↦ by
    rw [hdet_const y, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.rpow_one]
  have ha_const_posDef : ∀ᵐ y ∂volume.restrict (upperContactSet u Ω), (a_const y).PosDef :=
    Eventually.of_forall fun y ↦
      (uniformlyEllipticOn_const_smul_one_self (univ : Set (EuclideanSpace ℝ ι)) hlam).posDef
        (mem_univ y) (Matrix.isSymm_one.smul lam)
  have hvol_const : volume (ball (0 : EuclideanSpace ℝ ι) ((u x - m) / diam Ω)) ≤
      ∫⁻ y in upperContactSet u Ω,
        ENNReal.ofReal (((f y)⁻ / Fintype.card ι) ^ Fintype.card ι / (a_const y).det) := by
    refine hvol_sel.trans (lintegral_mono_ae ?_)
    filter_upwards [self_mem_ae_restrict (measurableSet_upperContactSet hΩ_open
      (hu.of_le one_le_two))] with y _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hdet_const y]
    have hdet_ge : lam ^ Fintype.card ι ≤ (a_sel y).det := by
      simpa [det_smul] using
        (PosSemidef.one.smul hlam.le).det_le_det (mem_pucciAdmissibleSet_iff.mp (ha_mem y)).2.1
    exact div_le_div_of_nonneg_left
      (pow_nonneg (div_nonneg (negPart_nonneg (f y)) (Nat.cast_nonneg _)) _)
      (pow_pos hlam _) hdet_ge
  have hg_lp : MemLp (fun y ↦ (f y)⁻ / (a_const y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (upperContactSet u Ω)) := by
    simp_rw [hrpow_const, div_eq_inv_mul]; exact hf_lp.const_mul lam⁻¹
  have habp := le_add_mul_eLpNorm_negPart_div_det_rpow_of_volume_ball_le hΩ_bdd hΩ_open hx
    ha_const_posDef hg_lp hvol_const
  have hnorm_eq : (eLpNorm (fun y ↦ (f y)⁻ / (a_const y).det ^ (Fintype.card ι : ℝ)⁻¹)
      (Fintype.card ι) (volume.restrict (upperContactSet u Ω))).toReal =
      lam⁻¹ * (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
        (volume.restrict (upperContactSet u Ω))).toReal := by
    simp_rw [hrpow_const, div_eq_inv_mul]
    change (eLpNorm (lam⁻¹ • fun y ↦ (f y)⁻) (Fintype.card ι)
      (volume.restrict (upperContactSet u Ω))).toReal = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hlam.le),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hlam.le)]
  rw [hnorm_eq] at habp
  calc u x ≤ m + diam Ω / (Fintype.card ι *
          (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) *
        (lam⁻¹ * (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
          (volume.restrict (upperContactSet u Ω))).toReal) := habp
    _ = m + diam Ω / (lam * Fintype.card ι *
          (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) *
        (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
          (volume.restrict (upperContactSet u Ω))).toReal := by
        field_simp [hlam.ne']

end PucciABP

/-! ### 4. Concave Evans–Krylov $C^{2,\alpha}$ Viscosity Regularity and Convex Duality -/

section EvansKrylov

/-- **Pure Second-Derivative Pucci Subsolution Property for Concave Equations.**
If `F` is `IsUniformlyElliptic lam Lam F` and concave on symmetric matrices, and `u ∈ C⁴(Ω)` solves
`F(D²u) = c₀` on an open set `Ω ⊆ ℝ^n`, then for every finite family of directions `σ : κ → ℝ^n`,
`0 ≤ pucciMax lam Lam (D²(∑ k ∈ s, pureSecondDeriv u (σ k))(x))` throughout `Ω`. -/
theorem pucciMax_hessian_pureSecondDeriv_nonneg_of_concave {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] {lam Lam c₀ : ℝ} {F : Matrix ι ι ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} (hF : IsUniformlyElliptic lam Lam F)
    (hconc : ConcaveOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} F) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 4 u Ω)
    (hsol : ∀ x ∈ Ω, F (ellipticHessianMatrix u x) = c₀)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    0 ≤ pucciMax lam Lam
      (ellipticHessianMatrix (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y) x) := by
  have hmat : ∀ (φ : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι),
      (Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ellipticHessianMatrix φ y := fun φ y ↦ by
    ext i j; rw [Matrix.of_apply, ellipticHessianMatrix_apply]
  have hsol' : ∀ y ∈ Ω, F (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = c₀ :=
    fun y hy ↦ by rw [hmat]; exact hsol y hy
  rw [← hmat (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y) x]
  exact pucciMax_hessian_sum_pureSecondDeriv_nonneg hF hconc hΩ hu hsol' s σ hx

/-- **Evans--Krylov Interior $C^{2,\alpha}$ Regularity for Concave Fully Nonlinear Elliptic PDE.**
For every `N ≥ 1` and `0 < lam ≤ Lam`, there exist universal `α ∈ (0, 1]` and `C > 0` such that
every continuous viscosity solution `u` of `-F(D²u) = 0` on `ball x₀ R` (`0 < r < R`) for concave
`IsUniformlyElliptic lam Lam F` with `F 0 = 0` belongs to `C²(ball x₀ R) ∩ C^{2,α}(closedBall x₀ r)`
with quantitative interior Hessian Hölder bound. Reference: L. C. Evans, *Classical solutions of
fully nonlinear, convex, second-order elliptic equations*, Comm. Pure Appl. Math. 35 (1982),
333--363, Thm. 1.1, doi:10.1002/cpa.3160350303; N. V. Krylov, *Boundedly inhomogeneous elliptic
and parabolic equations*, Izv. Akad. Nauk SSSR Ser. Mat. 46 (1982), 487--523; L. A. Caffarelli
and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloq. Publ. 43, Amer. Math. Soc. (1995),
Thm. 6.6 and Cor. 6.7, ISBN 978-0-8218-0437-7, doi:10.1090/coll/043. -/
megatheorem evans_krylov_concave_viscosity_c2alpha {N : ℕ} [NeZero N] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (α : ℝ≥0) (C : ℝ), α ∈ Ioc 0 1 ∧ 0 < C ∧
      ∀ {F : Matrix (Fin N) (Fin N) ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
        {x₀ : EuclideanSpace ℝ (Fin N)} {r R : ℝ},
        IsUniformlyElliptic lam Lam F →
        ConcaveOn ℝ {M : Matrix (Fin N) (Fin N) ℝ | M.IsSymm} F →
        F 0 = 0 → 0 < r → r < R → ContinuousOn u (ball x₀ R) →
        IsEllipticViscositySolutionOn (ball x₀ R) (fun _ _ _ X ↦ -F X) u →
        ContDiffOn ℝ 2 u (ball x₀ R) ∧ MemC2AlphaOn α u (closedBall x₀ r) ∧
          eHolderSeminormOn α (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ r) ≤
            ENNReal.ofReal (C * (R - r) ^ (-2 - (α : ℝ))) * eSupNormOn u (ball x₀ R)

/-- **Convex / Bellman Evans–Krylov $C^{2,\alpha}$ Viscosity Corollary** via `-u` duality. -/
@[megatheorem_corollary]
theorem convex_viscosity_c2alpha {N : ℕ} [NeZero N] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (α : ℝ≥0) (C : ℝ), α ∈ Ioc 0 1 ∧ 0 < C ∧
      ∀ {F : Matrix (Fin N) (Fin N) ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
        {x₀ : EuclideanSpace ℝ (Fin N)} {r R : ℝ},
        IsUniformlyElliptic lam Lam F →
        ConvexOn ℝ {M : Matrix (Fin N) (Fin N) ℝ | M.IsSymm} F →
        F 0 = 0 → 0 < r → r < R → ContinuousOn u (ball x₀ R) →
        IsEllipticViscositySolutionOn (ball x₀ R) (fun _ _ _ X ↦ -F X) u →
        ContDiffOn ℝ 2 u (ball x₀ R) ∧ MemC2AlphaOn α u (closedBall x₀ r) ∧
          eHolderSeminormOn α (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ r) ≤
            ENNReal.ofReal (C * (R - r) ^ (-2 - (α : ℝ))) * eSupNormOn u (ball x₀ R) := by
  obtain ⟨α, C, hα, hC, hek⟩ := evans_krylov_concave_viscosity_c2alpha (N := N) hlam hlamLam
  refine ⟨α, C, hα, hC, ?_⟩
  intro F u x₀ r R hF hconv hF0 hr hrR hu_cont hu_visc
  set G : Matrix (Fin N) (Fin N) ℝ → ℝ := fun M ↦ -F (-M)
  have hG_conc : ConcaveOn ℝ {M : Matrix (Fin N) (Fin N) ℝ | M.IsSymm} G := by
    refine ⟨hconv.1, fun M hM N hN a b ha hb hab ↦ ?_⟩
    have hc := hconv.2 hM.neg hN.neg ha hb hab
    have hlin : a • -M + b • -N = -(a • M + b • N) := by rw [smul_neg, smul_neg, ← neg_add]
    rw [hlin] at hc
    dsimp only [G, smul_eq_mul] at hc ⊢; linarith
  have hneg_visc : IsEllipticViscositySolutionOn (ball x₀ R) (fun _ _ _ X ↦ -G X) (-u) := by
    obtain ⟨hsub, hsup⟩ := isEllipticViscositySolutionOn_iff.mp hu_visc
    refine isEllipticViscositySolutionOn_iff.mpr ⟨?_, ?_⟩
    · refine isEllipticViscositySubsolutionOn_iff.mpr fun y hy φ hφ htouch ↦ ?_
      have htb : TouchesFromBelow (ball x₀ R) u (-φ) y := by
        rw [← touchesFromAbove_neg_iff, neg_neg]; exact htouch
      have hge := (isEllipticViscositySupersolutionOn_iff.mp hsup) hy hφ.neg htb
      change 0 ≤ -F (ellipticHessianMatrix (-φ) y) at hge
      rw [ellipticHessianMatrix_neg] at hge; dsimp only [G]; linarith
    · refine isEllipticViscositySupersolutionOn_iff.mpr fun y hy φ hφ htouch ↦ ?_
      have hta : TouchesFromAbove (ball x₀ R) u (-φ) y := by
        obtain ⟨heq, δ, hδ, hle⟩ := touchesFromBelow_iff.mp htouch
        exact touchesFromAbove_iff.mpr ⟨by dsimp at heq ⊢; linarith, δ, hδ,
          fun z hzΩ hz ↦ by have h := hle hzΩ hz; dsimp at h ⊢; linarith⟩
      have hle := (isEllipticViscositySubsolutionOn_iff.mp hsub) hy hφ.neg hta
      change -F (ellipticHessianMatrix (-φ) y) ≤ 0 at hle
      rw [ellipticHessianMatrix_neg] at hle; dsimp only [G]; linarith
  obtain ⟨hcd_neg, hc2a_neg, hsemi_neg⟩ :=
    hek hF.neg_neg hG_conc (by simp [hF0]) hr hrR hu_cont.neg hneg_visc
  have hfd2_neg : fderiv ℝ (fderiv ℝ (-u)) = -fderiv ℝ (fderiv ℝ u) := by
    ext x v w
    have h1 : fderiv ℝ (-u) = -fderiv ℝ u := funext fun y ↦ fderiv_neg
    rw [h1, fderiv_neg, Pi.neg_apply, neg_apply, neg_apply]
  rw [memC2AlphaOn_neg_iff] at hc2a_neg
  rw [hfd2_neg, eHolderSeminormOn_neg α (fderiv ℝ (fderiv ℝ u)), eSupNormOn_neg] at hsemi_neg
  exact ⟨by simpa using hcd_neg.neg, hc2a_neg, hsemi_neg⟩

/-- **Unconditional One-Dimensional Zero-Hessian Characterization.** In dimension `1`, every
`IsUniformlyElliptic lam Lam F` with `F 0 = 0` satisfies `F M = 0 ↔ M = 0` on `1 × 1` matrices
(even without concavity), so 1D $C^2$ solutions of `F(D²u) = 0` have zero second derivative. -/
theorem eq_zero_of_isUniformlyElliptic_apply_eq_zero_oneDim {lam Lam : ℝ}
    {F : Matrix (Fin 1) (Fin 1) ℝ → ℝ} (hF : IsUniformlyElliptic lam Lam F) (hF0 : F 0 = 0)
    (M : Matrix (Fin 1) (Fin 1) ℝ) :
    F M = 0 ↔ M = 0 := by
  refine ⟨fun hFM ↦ ?_, fun hM0 ↦ hM0 ▸ hF0⟩
  have hM_symm : M.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  obtain ⟨hlo, hhi⟩ := hF.bounds hM_symm Matrix.isSymm_zero
  rw [sub_zero, hFM, hF0, sub_self] at hlo hhi
  by_contra hne
  have hm00 : M 0 0 ≠ 0 := fun h00 ↦ hne (by ext i j; fin_cases i; fin_cases j; exact h00)
  have htr : M.trace = M 0 0 := by simp [Matrix.trace]
  rcases lt_or_gt_of_ne hm00 with hneg | hpos
  · have hM_np : TauCeti.PDE.coefficientSymmetricPart M ≤ 0 := by
      rw [TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hM_symm, Matrix.le_iff]
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.2 (isSymm_zero.sub hM_symm)) fun v ↦ ?_
      simp only [zero_sub, dotProduct, mulVec, Fin.sum_univ_one, Matrix.neg_apply, star_trivial]
      nlinarith [sq_nonneg (v 0)]
    have hle_tr := (pucciMax_le_mul_trace_and_nonpos_of_nonpos hF.pos.le hF.le hM_np).1
    rw [htr] at hle_tr; nlinarith [hF.pos]
  · have hM_nn : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ M := by
      rw [Matrix.le_iff]
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.2 (hM_symm.sub isSymm_zero)) fun v ↦ ?_
      simp only [sub_zero, dotProduct, mulVec, Fin.sum_univ_one, star_trivial]
      nlinarith [sq_nonneg (v 0)]
    have hge_tr := (mul_trace_le_pucciMin_and_nonneg_of_nonneg hF.pos.le hF.le hM_nn).1
    rw [htr] at hge_tr; nlinarith [hF.pos]

end EvansKrylov

/-! ### 5. Caffarelli Classical Obstacle Problem Optimal $C^{1,1}$ and Free-Boundary Theory -/

section CaffarelliObstacle

/-- Complementary obstacle PDE operator `min (F x r p X) (r - ψ x)`. -/
def obstacleViscosityOp {ι : Type*}
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    (X : Matrix ι ι ℝ) : ℝ := min (F x r p X) (r - ψ x)

/-- Evaluation formula for `obstacleViscosityOp`. -/
theorem obstacleViscosityOp_apply {ι : Type*}
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    (X : Matrix ι ι ℝ) : obstacleViscosityOp F ψ x r p X = min (F x r p X) (r - ψ x) := by
  rw [obstacleViscosityOp]

/-- `obstacleViscosityOp` is bounded above by the elliptic operator `F`. -/
theorem obstacleViscosityOp_le_left {ι : Type*}
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    (X : Matrix ι ι ℝ) : obstacleViscosityOp F ψ x r p X ≤ F x r p X := by
  rw [obstacleViscosityOp_apply]; exact min_le_left _ _

/-- `obstacleViscosityOp` is bounded above by the obstacle gap `r - ψ x`. -/
theorem obstacleViscosityOp_le_right {ι : Type*}
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    (X : Matrix ι ι ℝ) : obstacleViscosityOp F ψ x r p X ≤ r - ψ x := by
  rw [obstacleViscosityOp_apply]; exact min_le_right _ _

/-- Coincidence (contact) set `{x ∈ Ω | u x = ψ x}` of an obstacle solution. -/
def obstacleCoincidenceSet {X : Type*} (Ω : Set X) (ψ u : X → ℝ) : Set X := {x ∈ Ω | u x = ψ x}

/-- Membership characterization for `obstacleCoincidenceSet`. -/
theorem mem_obstacleCoincidenceSet_iff {X : Type*} {Ω : Set X} {ψ u : X → ℝ} {x : X} :
    x ∈ obstacleCoincidenceSet Ω ψ u ↔ x ∈ Ω ∧ u x = ψ x := Iff.rfl

/-- `obstacleCoincidenceSet Ω ψ u` is a subset of `Ω`. -/
theorem obstacleCoincidenceSet_subset {X : Type*} (Ω : Set X) (ψ u : X → ℝ) :
    obstacleCoincidenceSet Ω ψ u ⊆ Ω := fun _ hx ↦ hx.1

/-- The coincidence set on `∅` is empty. -/
@[simp]
theorem obstacleCoincidenceSet_empty {X : Type*} (ψ u : X → ℝ) :
    obstacleCoincidenceSet ∅ ψ u = ∅ := by
  ext x; simp [mem_obstacleCoincidenceSet_iff]

/-- The coincidence set equals `Ω` when `u = ψ`. -/
@[simp]
theorem obstacleCoincidenceSet_self {X : Type*} (Ω : Set X) (u : X → ℝ) :
    obstacleCoincidenceSet Ω u u = Ω := by
  ext x; simp [mem_obstacleCoincidenceSet_iff]

/-- Monotonicity of `obstacleCoincidenceSet` under domain inclusion. -/
@[gcongr]
theorem obstacleCoincidenceSet_mono {X : Type*} {Ω₁ Ω₂ : Set X} (h : Ω₁ ⊆ Ω₂) (ψ u : X → ℝ) :
    obstacleCoincidenceSet Ω₁ ψ u ⊆ obstacleCoincidenceSet Ω₂ ψ u := fun _ hx ↦
  ⟨h hx.1, hx.2⟩

/-- Non-coincidence (continuation) set `{x ∈ Ω | ψ x < u x}` where the unconstrained PDE holds. -/
def obstacleNoncoincidenceSet {X : Type*} (Ω : Set X) (ψ u : X → ℝ) : Set X := {x ∈ Ω | ψ x < u x}

/-- Membership characterization for `obstacleNoncoincidenceSet`. -/
theorem mem_obstacleNoncoincidenceSet_iff {X : Type*} {Ω : Set X} {ψ u : X → ℝ} {x : X} :
    x ∈ obstacleNoncoincidenceSet Ω ψ u ↔ x ∈ Ω ∧ ψ x < u x := Iff.rfl

/-- `obstacleNoncoincidenceSet Ω ψ u` is a subset of `Ω`. -/
theorem obstacleNoncoincidenceSet_subset {X : Type*} (Ω : Set X) (ψ u : X → ℝ) :
    obstacleNoncoincidenceSet Ω ψ u ⊆ Ω := fun _ hx ↦ hx.1

/-- The non-coincidence set on `∅` is empty. -/
@[simp]
theorem obstacleNoncoincidenceSet_empty {X : Type*} (ψ u : X → ℝ) :
    obstacleNoncoincidenceSet ∅ ψ u = ∅ := by
  ext x; simp [mem_obstacleNoncoincidenceSet_iff]

/-- The non-coincidence set is empty when `u = ψ`. -/
@[simp]
theorem obstacleNoncoincidenceSet_self {X : Type*} (Ω : Set X) (u : X → ℝ) :
    obstacleNoncoincidenceSet Ω u u = ∅ := by
  ext x; simp [mem_obstacleNoncoincidenceSet_iff]

/-- Monotonicity of `obstacleNoncoincidenceSet` under domain inclusion. -/
@[gcongr]
theorem obstacleNoncoincidenceSet_mono {X : Type*} {Ω₁ Ω₂ : Set X} (h : Ω₁ ⊆ Ω₂) (ψ u : X → ℝ) :
    obstacleNoncoincidenceSet Ω₁ ψ u ⊆ obstacleNoncoincidenceSet Ω₂ ψ u := fun _ hx ↦
  ⟨h hx.1, hx.2⟩

/-- The coincidence and non-coincidence sets are disjoint. -/
@[simp]
theorem obstacleCoincidenceSet_inter_obstacleNoncoincidenceSet {X : Type*} (Ω : Set X)
    (ψ u : X → ℝ) : obstacleCoincidenceSet Ω ψ u ∩ obstacleNoncoincidenceSet Ω ψ u = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_obstacleCoincidenceSet_iff, mem_obstacleNoncoincidenceSet_iff,
    mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  linarith

/-- Free boundary `Ω ∩ frontier (obstacleCoincidenceSet Ω ψ u)`. -/
def obstacleFreeBoundary {X : Type*} [TopologicalSpace X] (Ω : Set X) (ψ u : X → ℝ) : Set X :=
  Ω ∩ frontier (obstacleCoincidenceSet Ω ψ u)

/-- Membership characterization for `obstacleFreeBoundary`. -/
theorem mem_obstacleFreeBoundary_iff {X : Type*} [TopologicalSpace X] {Ω : Set X}
    {ψ u : X → ℝ} {x : X} :
    x ∈ obstacleFreeBoundary Ω ψ u ↔ x ∈ Ω ∧ x ∈ frontier (obstacleCoincidenceSet Ω ψ u) :=
  Iff.rfl

/-- `obstacleFreeBoundary Ω ψ u` is a subset of `Ω`. -/
theorem obstacleFreeBoundary_subset {X : Type*} [TopologicalSpace X] (Ω : Set X)
    (ψ u : X → ℝ) : obstacleFreeBoundary Ω ψ u ⊆ Ω := inter_subset_left

/-- The free boundary on `∅` is empty. -/
@[simp]
theorem obstacleFreeBoundary_empty {X : Type*} [TopologicalSpace X] (ψ u : X → ℝ) :
    obstacleFreeBoundary ∅ ψ u = ∅ := by
  ext x; simp [mem_obstacleFreeBoundary_iff]

/-- When `Ω` is open and `ψ, u` are continuous on `Ω`, `obstacleNoncoincidenceSet Ω ψ u` is open. -/
theorem isOpen_obstacleNoncoincidenceSet {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (hΩ : IsOpen Ω) {ψ u : X → ℝ} (hψ : ContinuousOn ψ Ω) (hu : ContinuousOn u Ω) :
    IsOpen (obstacleNoncoincidenceSet Ω ψ u) := by
  have heq : obstacleNoncoincidenceSet Ω ψ u = Ω ∩ (fun y ↦ u y - ψ y) ⁻¹' Ioi (0 : ℝ) := by
    ext x; simp [mem_obstacleNoncoincidenceSet_iff, sub_pos]
  rw [heq]; exact (hu.sub hψ).isOpen_inter_preimage hΩ isOpen_Ioi

/-- **Complementary Obstacle Viscosity Decomposition.** Any continuous viscosity solution `u` of
`min(F(x, u, ∇u, D²u), u - ψ) = 0` on an open set `Ω` satisfies `ψ ≤ u` everywhere on `Ω`, is a
global viscosity supersolution of `F ≥ 0` on `Ω`, and is a viscosity solution of `F = 0` on the
non-coincidence set `obstacleNoncoincidenceSet Ω ψ u`. -/
theorem obstacle_viscosity_decomposition {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {ψ u : EuclideanSpace ℝ ι → ℝ} (hψ : ContinuousOn ψ Ω) (hu : ContinuousOn u Ω)
    (hsol : IsEllipticViscositySolutionOn Ω (obstacleViscosityOp F ψ) u) :
    (∀ x ∈ Ω, ψ x ≤ u x) ∧
      IsEllipticViscositySupersolutionOn Ω F u ∧
      IsEllipticViscositySolutionOn (obstacleNoncoincidenceSet Ω ψ u) F u := by
  obtain ⟨hsub, hsup⟩ := isEllipticViscositySolutionOn_iff.mp hsol
  have hF_sup : IsEllipticViscositySupersolutionOn Ω F u :=
    isEllipticViscositySupersolutionOn_iff.mpr fun x₀ hx₀ φ hφ htouch ↦ by
      have hge := (isEllipticViscositySupersolutionOn_iff.mp hsup) hx₀ hφ htouch
      rw [obstacleViscosityOp_apply] at hge; exact le_trans hge (min_le_left _ _)
  have hψ_le_u : ∀ x₀ ∈ Ω, ψ x₀ ≤ u x₀ := fun x₀ hx₀ ↦ by
    by_contra! hlt
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    obtain ⟨r₀, hr₀, hlt_nhd⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hψ.sub hu) x₀ hx₀ (Ioi_mem_nhds (sub_pos.mpr hlt)))
    set ρ : ℝ := min (R / 2) (r₀ / 2)
    have hρ : 0 < ρ := lt_min (half_pos hR) (half_pos hr₀)
    have hcb_Ω : closedBall x₀ ρ ⊆ Ω :=
      (closedBall_subset_closedBall (min_le_left _ _)).trans
        ((closedBall_subset_ball (half_lt_self hR)).trans hRΩ)
    obtain ⟨m₂, hm₂⟩ := (isCompact_closedBall x₀ ρ).bddBelow_image (hu.mono hcb_Ω)
    set K₂ : ℝ := max ((u x₀ - m₂ + 1) / ρ ^ 2) 1
    set g₂ : EuclideanSpace ℝ ι → ℝ := fun z ↦ u z + K₂ * ‖z - x₀‖ ^ 2
    have hg₂_cont : ContinuousOn g₂ (closedBall x₀ ρ) :=
      (hu.mono hcb_Ω).add
        ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn)
    obtain ⟨y₁, hy₁_cb, hy₁_min⟩ :=
      (isCompact_closedBall x₀ ρ).exists_isMinOn ⟨x₀, mem_closedBall_self hρ.le⟩ hg₂_cont
    have hy₁_ball : y₁ ∈ ball x₀ ρ := by
      rw [mem_ball]; by_contra! hge_ρ
      have hnorm_eq : ‖y₁ - x₀‖ = ρ :=
        le_antisymm (by simpa [dist_eq_norm] using mem_closedBall.mp hy₁_cb)
          (by simpa [dist_eq_norm] using hge_ρ)
      have hm0 : g₂ y₁ ≤ g₂ x₀ := hy₁_min (mem_closedBall_self hρ.le)
      dsimp only [g₂] at hm0
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, hnorm_eq] at hm0
      have hml : m₂ ≤ u y₁ := hm₂ ⟨y₁, hy₁_cb, rfl⟩
      have hMr : (u x₀ - m₂ + 1) / ρ ^ 2 * ρ ^ 2 ≤ K₂ * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ρ)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hρ).ne'] at hMr; linarith
    set φ_low : EuclideanSpace ℝ ι → ℝ := fun z ↦ g₂ y₁ - K₂ * ‖z - x₀‖ ^ 2
    have hφ_cd : ContDiff ℝ 2 φ_low := contDiff_const.sub
      (contDiff_const.mul (ContDiff.comp (contDiff_norm_sq ℝ) (contDiff_id.sub contDiff_const)))
    obtain ⟨σ, hσ, hball_σ⟩ := Metric.isOpen_iff.mp isOpen_ball y₁ hy₁_ball
    have htb : TouchesFromBelow Ω u φ_low y₁ := by
      refine touchesFromBelow_iff.mpr ⟨by simp [φ_low, g₂], σ, hσ, fun z _ hz ↦ ?_⟩
      have hz_cb := ball_subset_closedBall (hball_σ (by simpa [mem_ball, dist_eq_norm] using hz))
      have hm := isMinOn_iff.mp hy₁_min z hz_cb; dsimp only [φ_low, g₂] at hm ⊢; linarith
    have hy₁_Ω : y₁ ∈ Ω := hcb_Ω hy₁_cb
    have hge := (isEllipticViscositySupersolutionOn_iff.mp hsup) hy₁_Ω hφ_cd.contDiffAt htb
    rw [obstacleViscosityOp_apply] at hge
    have hr_nn : 0 ≤ u y₁ - ψ y₁ := le_trans hge (min_le_right _ _)
    have hy₁_r0 : y₁ ∈ ball x₀ r₀ ∩ Ω :=
      ⟨mem_ball.mpr ((mem_ball.mp hy₁_ball).trans_le
        ((min_le_right _ _).trans (half_lt_self hr₀).le)), hy₁_Ω⟩
    have hlt_y1 : 0 < ψ y₁ - u y₁ := by simpa using hlt_nhd hy₁_r0
    linarith
  have hopen_nc : IsOpen (obstacleNoncoincidenceSet Ω ψ u) :=
    isOpen_obstacleNoncoincidenceSet hΩ hψ hu
  have hsub_nc : obstacleNoncoincidenceSet Ω ψ u ⊆ Ω := obstacleNoncoincidenceSet_subset Ω ψ u
  refine ⟨hψ_le_u, hF_sup, isEllipticViscositySolutionOn_iff.mpr ⟨?_, hF_sup.mono hopen_nc hsub_nc⟩⟩
  refine isEllipticViscositySubsolutionOn_iff.mpr fun x₀ hx₀ φ hφ htouch ↦ ?_
  have htouch_Ω : TouchesFromAbove Ω u φ x₀ := by
    obtain ⟨heq, δ, hδ, hle⟩ := touchesFromAbove_iff.mp htouch
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_nc x₀ hx₀
    refine touchesFromAbove_iff.mpr ⟨heq, min r δ, lt_min hr hδ, fun z _ hz ↦ ?_⟩
    exact hle (hball (by simpa [mem_ball, dist_eq_norm] using lt_of_lt_of_le hz (min_le_left _ _)))
      (lt_of_lt_of_le hz (min_le_right _ _))
  have hle_min := (isEllipticViscositySubsolutionOn_iff.mp hsub) hx₀.1 hφ htouch_Ω
  rw [obstacleViscosityOp_apply] at hle_min
  have hpos_gap : 0 < u x₀ - ψ x₀ := sub_pos.mpr hx₀.2
  rcases min_cases (F x₀ (u x₀) (∇ φ x₀) (ellipticHessianMatrix φ x₀)) (u x₀ - ψ x₀) with
    ⟨heq_min, _⟩ | ⟨heq_min, _⟩ <;> linarith

/-- **Frehse--Caffarelli Optimal Interior $C^{1,1}$ Regularity for the Classical Obstacle Problem.**
For every `N ≥ 1`, open `Ω ⊆ ℝ^N`, `g ∈ W^{1,2}(Ω)`, `ψ ∈ C²(Ω)`, and variational obstacle solution
`u` (`IsHomogeneousPObstacleSol ψ g u`), on every concentric `closedBall x₀ r ⊂ ball x₀ R ⊆ Ω`
(`0 < r < R`), `u` admits a `C¹(ball x₀ R)` representative in `MemC11On u_rep (closedBall x₀ r)`.
Reference: J. Frehse, *On the regularity of the solution of a second order variational inequality*,
Boll. Un. Mat. Ital. (4) 6 (1972), 312--315; L. A. Caffarelli, *The regularity of free boundaries
in higher dimensions*, Acta Math. 139 (1977), 155--184, Thm. 2, doi:10.1007/BF02392236;
L. A. Caffarelli, *The obstacle problem revisited*, J. Fourier Anal. Appl. 4 (1998), 383--402,
Thm. 2, doi:10.1007/BF02498216; D. Kinderlehrer and G. Stampacchia, *An Introduction to
Variational Inequalities and Their Applications*, Academic Press (1980), ISBN 0-12-407350-6. -/
megatheorem frehse_caffarelli_obstacle_c11_regularity {N : ℕ} [NeZero N]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {g u : W1p volume Ω 2}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hu : IsHomogeneousPObstacleSol ψ g u)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hball : ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ u_rep : EuclideanSpace ℝ (Fin N) → ℝ,
      (W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (ball x₀ R)] u_rep ∧
      ContDiffOn ℝ 1 u_rep (ball x₀ R) ∧ MemC11On u_rep (closedBall x₀ r)

/-- Canonical half-space free-boundary obstacle profile `u(x) = (max (x 0) 0)² / 2` on `ℝ^N`. -/
def halfSpaceObstacleProfile {N : ℕ} [NeZero N] (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  max (x 0) 0 ^ 2 / 2

/-- Evaluation formula for `halfSpaceObstacleProfile`. -/
theorem halfSpaceObstacleProfile_apply {N : ℕ} [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    halfSpaceObstacleProfile x = max (x 0) 0 ^ 2 / 2 := by rw [halfSpaceObstacleProfile]

/-- `halfSpaceObstacleProfile` vanishes at the origin. -/
@[simp]
theorem halfSpaceObstacleProfile_zero {N : ℕ} [NeZero N] :
    halfSpaceObstacleProfile (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [halfSpaceObstacleProfile_apply]

/-- `halfSpaceObstacleProfile` is everywhere nonnegative. -/
theorem halfSpaceObstacleProfile_nonneg {N : ℕ} [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ halfSpaceObstacleProfile x := by
  rw [halfSpaceObstacleProfile_apply]; positivity

/-- **Optimal $C^{1,1}$ Sharpness Across the Free Boundary:** `halfSpaceObstacleProfile` is `C¹` and
`MemC11On` on `closedBall 0 1` with `0` on the free boundary, yet fails to be `C²` on `ball 0 1`. -/
theorem halfSpaceObstacleProfile_c11_not_c2_freeBoundary {N : ℕ} [NeZero N] :
    ContDiff ℝ 1 (halfSpaceObstacleProfile (N := N)) ∧
      MemC11On (halfSpaceObstacleProfile (N := N))
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) ∧
      (0 : EuclideanSpace ℝ (Fin N)) ∈
        obstacleFreeBoundary (ball 0 1) 0 (halfSpaceObstacleProfile (N := N)) ∧
      ¬ ContDiffOn ℝ 2 (halfSpaceObstacleProfile (N := N))
        (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  let h1d : ℝ → ℝ := fun t ↦ max t 0 ^ 2 / 2
  have hh_deriv : ∀ t : ℝ, HasDerivAt h1d (max t 0) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have heq : h1d =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        simp [h1d, max_eq_right (le_of_lt hs)]
      rw [max_eq_right ht.le]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · rw [max_self, hasDerivAt_iff_tendsto_slope_zero]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (mul_pos two_pos hε))]
        with s hs
      simp only [h1d, zero_add, max_self, zero_pow two_ne_zero, zero_div, sub_zero, smul_eq_mul,
        Real.dist_eq]
      rcases le_or_gt s 0 with hs0 | hs0
      · simp [max_eq_right hs0, hε]
      · rw [max_eq_left hs0.le]
        have hcalc : s⁻¹ * (s ^ 2 / 2) = s / 2 := by field_simp [hs0.ne']
        rw [hcalc, abs_of_pos (half_pos hs0)]
        have hs_lt : |s| < 2 * ε := by simpa [Real.dist_eq] using hs
        rw [abs_of_pos hs0] at hs_lt; linarith
    · have heq : h1d =ᶠ[𝓝 t] fun s ↦ s ^ 2 / 2 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; simp [h1d, max_eq_left (le_of_lt hs)]
      rw [max_eq_left ht.le]
      have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact hd_sq.congr_of_eventuallyEq heq
  have hh_c1 : ContDiff ℝ 1 h1d :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hh_deriv t).differentiableAt, by
      have hd_eq : deriv h1d = fun t ↦ max t 0 := funext fun t ↦ (hh_deriv t).deriv
      rw [hd_eq]; exact continuous_id.max continuous_const⟩
  let P0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hcomp_eq : (halfSpaceObstacleProfile (N := N)) = h1d ∘ P0 := by
    ext x; simp [halfSpaceObstacleProfile_apply, h1d, P0]
  have hu_c1 : ContDiff ℝ 1 (halfSpaceObstacleProfile (N := N)) := by
    rw [hcomp_eq]; exact hh_c1.comp P0.contDiff
  have hu_fderiv : ∀ x, fderiv ℝ (halfSpaceObstacleProfile (N := N)) x =
      max (x 0) 0 • P0 := fun x ↦ by
    rw [hcomp_eq]
    have hd : HasFDerivAt (h1d ∘ P0) (max (P0 x) 0 • P0) x := by
      convert (hh_deriv (P0 x)).hasFDerivAt.comp x P0.hasFDerivAt using 1
      ext v; simp [mul_comm]
    exact hd.fderiv
  have hu_c11 : MemC11On (halfSpaceObstacleProfile (N := N))
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    rw [memC11On_iff]
    refine ⟨fun x _ ↦ hu_c1.differentiable one_ne_zero x,
      eSupNormOn_lt_top_of_isCompact (isCompact_closedBall 0 1) hu_c1.continuous.continuousOn,
      eSupNormOn_lt_top_of_isCompact (isCompact_closedBall 0 1)
        (hu_c1.continuous_fderiv (by simp)).continuousOn, ?_⟩
    have hP0_le : ‖P0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P0 zero_le_one fun y ↦ by
      rw [one_mul, Real.norm_eq_abs]; change |y 0| ≤ ‖y‖
      have hsq : |y 0| ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖y i‖) (Finset.mem_univ 0)
      nlinarith [norm_nonneg y, abs_nonneg (y 0)]
    have hlip : HolderOnWith 1 1 (fderiv ℝ (halfSpaceObstacleProfile (N := N)))
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) := fun x _ y _ ↦ by
      rw [ENNReal.coe_one, NNReal.coe_one, ENNReal.rpow_one, one_mul, edist_dist, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm, dist_eq_norm, hu_fderiv x, hu_fderiv y, ← sub_smul, norm_smul,
        Real.norm_eq_abs]
      have hmax_lip : |max (x 0) 0 - max (y 0) 0| ≤ |x 0 - y 0| := by
        rcases le_total (x 0) 0 with hx0 | hx0 <;> rcases le_total (y 0) 0 with hy0 | hy0
        · simp [max_eq_right hx0, max_eq_right hy0]
        · rw [max_eq_right hx0, max_eq_left hy0, zero_sub, abs_neg, abs_of_nonneg hy0,
            abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left hx0, max_eq_right hy0, sub_zero, abs_of_nonneg hx0,
            abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left hx0, max_eq_left hy0]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        calc |x 0 - y 0| = ‖P0 (x - y)‖ := by simp [P0, Real.norm_eq_abs]
          _ ≤ ‖P0‖ * ‖x - y‖ := P0.le_opNorm (x - y)
          _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hP0_le (norm_nonneg _)
          _ = ‖x - y‖ := one_mul _
      calc |max (x 0) 0 - max (y 0) 0| * ‖P0‖
          ≤ ‖x - y‖ * 1 :=
              mul_le_mul (hmax_lip.trans hcoord) hP0_le (norm_nonneg P0) (norm_nonneg _)
        _ = ‖x - y‖ := mul_one _
    exact (eHolderSeminormOn_le_of_holderOnWith hlip).trans_lt ENNReal.coe_lt_top
  have h0_fb : (0 : EuclideanSpace ℝ (Fin N)) ∈
      obstacleFreeBoundary (ball 0 1) 0 (halfSpaceObstacleProfile (N := N)) := by
    rw [mem_obstacleFreeBoundary_iff]
    refine ⟨mem_ball_self zero_lt_one, subset_closure ⟨mem_ball_self zero_lt_one, ?_⟩, ?_⟩
    · simp [halfSpaceObstacleProfile_apply]
    · intro h0_int
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
      set t : ℝ := min (δ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
      set y : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single 0 t
      have hy_δ : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) δ := by
        rw [mem_ball_zero_iff]
        have hy_norm : ‖y‖ = t := by
          simp [y, EuclideanSpace.single, PiLp.norm_single, abs_of_pos ht_pos]
        rw [hy_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hy_contact := (hsub hy_δ).2
      dsimp only [Pi.zero_apply] at hy_contact
      have hy0 : y 0 = t := by simp [y]
      rw [halfSpaceObstacleProfile_apply, hy0, max_eq_left ht_pos.le] at hy_contact
      nlinarith [sq_pos_of_pos ht_pos]
  have hnot_c2 : ¬ ContDiffOn ℝ 2 (halfSpaceObstacleProfile (N := N))
      (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    intro hc2
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (halfSpaceObstacleProfile (N := N))) 0 :=
      ((hc2.fderiv_of_isOpen isOpen_ball (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
        (by simp)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    let eval0 : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)
    let emb0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
    have hemb0 : emb0 0 = 0 := map_zero emb0
    have h1d_diff : DifferentiableAt ℝ
        (fun s : ℝ ↦ eval0 (fderiv ℝ (halfSpaceObstacleProfile (N := N)) (emb0 s))) 0 :=
      eval0.differentiableAt.comp 0
        (DifferentiableAt.comp 0 (hemb0.symm ▸ hfd_diff) emb0.differentiableAt)
    have h1d_eq : (fun s : ℝ ↦ eval0 (fderiv ℝ (halfSpaceObstacleProfile (N := N)) (emb0 s))) =
        fun s : ℝ ↦ max s 0 := by ext s; simp [eval0, emb0, hu_fderiv, P0]
    rw [h1d_eq] at h1d_diff
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp h1d_diff.hasDerivAt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp hslope (1 / 3) (by norm_num))
    have hneg_in : -(δ / 2) ∈ ball (0 : ℝ) δ ∩ {0}ᶜ :=
      ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]; linarith,
       by simp [hδ.ne']⟩
    have hpos_in : δ / 2 ∈ ball (0 : ℝ) δ ∩ {0}ᶜ :=
      ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith,
       by simp [hδ.ne']⟩
    have h1 := hball hneg_in; have h2 := hball hpos_in
    simp only [Set.mem_ofPred_eq, zero_add, max_self, sub_zero, smul_eq_mul, Real.dist_eq,
      max_eq_right (neg_nonpos.mpr (half_pos hδ).le), mul_zero,
      max_eq_left (half_pos hδ).le, inv_mul_cancel₀ (half_pos hδ).ne'] at h1 h2
    linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
  exact ⟨hu_c1, hu_c11, h0_fb, hnot_c2⟩

end CaffarelliObstacle

end

end

/-! ### Non-vacuity and sharpness checks -/

section

example :
    IsProperEllipticOpOn (univ : Set (EuclideanSpace ℝ (Fin 2))) 1
      (hjbBellmanOp (fun (_ : Unit) _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0)) ∧
      ConvexOn ℝ univ (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
        hjbBellmanOp (fun (_ : Unit) _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) 0 0 0 X) :=
  ⟨isProperEllipticOpOn_hjbBellmanOp zero_le_one (fun _ _ _ ↦ Matrix.PosSemidef.one)
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ Set.Finite.bddAbove (Set.finite_range _)),
    convexOn_hjbBellmanOp_hessian _ _ _ _ _ _ _ fun _ ↦
      Set.Finite.bddAbove (Set.finite_range _)⟩

example (M : Matrix (Fin 1) (Fin 1) ℝ) :
    ((Matrix.trace (n := Fin 1) (R := ℝ) M = 0 ↔ M = 0)) ∧
      ((pucciMax (ι := Fin 1) 1 2 M = 0 ↔ M = 0)) :=
  ⟨eq_zero_of_isUniformlyElliptic_apply_eq_zero_oneDim
      (isUniformlyElliptic_trace (ι := Fin 1) (Lam := 1) zero_lt_one le_rfl le_rfl)
      (Matrix.trace_zero (Fin 1) ℝ) M,
    eq_zero_of_isUniformlyElliptic_apply_eq_zero_oneDim
      (isUniformlyElliptic_pucciMax zero_lt_one (by norm_num)) (pucciMax_zero 1 2) M⟩

example :
    (-EuclideanSpace.single 0 (1 / 2 : ℝ) ∈
        obstacleCoincidenceSet (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0
          (halfSpaceObstacleProfile (N := 2))) ∧
      (EuclideanSpace.single 0 (1 / 2 : ℝ) ∈
        obstacleNoncoincidenceSet (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0
          (halfSpaceObstacleProfile (N := 2))) := by
  have hn : ‖EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)‖ < 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]; norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [mem_ball_zero_iff] using hn
  · simp [halfSpaceObstacleProfile_apply]
  · simpa [mem_ball_zero_iff] using hn
  · simp [halfSpaceObstacleProfile_apply]

end

end PaperLib.PDE
