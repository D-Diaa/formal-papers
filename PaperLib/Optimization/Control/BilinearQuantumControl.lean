module

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.NumberTheory.Real.Irrational

/-!
# Bilinear Quantum Control: Star-Cut Lower Bounds and Spanning-Tree Coupling Weights

This module develops the continuous-time controllability framework for finite-dimensional
bilinear Schrödinger systems $\dot{\psi}(t) = (A + u(t) B)\psi(t)$ on the complex unit sphere
$S_{\mathbb{C}}^{d-1} \subset \mathbb{C}^d$ driven by piecewise-continuous real controls
$u : [0, T] \to \mathbb{R}$, together with the sharp star-cut lower bound $\pi / (2 \sqrt{C_j})$
on the state-to-state control time $\tau_{\mathrm{SS}}(A, B)$ and the spanning-tree coupling
weight invariant.

## Main declarations

- `QuantumControl.IsPiecewiseContinuousOn`, `QuantumControl.IsSchrodingerTrajectory`,
  `QuantumControl.norm_eq_of_isSchrodingerTrajectory`, `QuantumControl.CanSteer`,
  `QuantumControl.steeringTime`, `QuantumControl.stateToStateControlTime`: piecewise-continuous
  controls, bilinear Schrödinger ODE trajectories on $S_{\mathbb{C}}^{d-1}$, automatic norm
  preservation under skew-Hermitian generators, and control time $\tau_{\mathrm{SS}}$.
- `QuantumControl.interactionMatrix`, `QuantumControl.starCutCapacity`,
  `QuantumControl.starCutCapacity_diag_imag_eq_variance`,
  `QuantumControl.starCutCapacity_diag_imag_eq_sum_lt`: interaction-picture drift matrix
  $\widetilde{A} = P^\dagger A P$ and star-cut coupling capacities
  $C_j = \sum_{k \ne j} |\widetilde{A}_{kj}|^2$, including the spectral-variance identity when
  $A = i\,\mathrm{diag}(\lambda)$.
- `QuantumControl.treeWeight`, `QuantumControl.mstWeight`, `QuantumControl.pathSpanningTree`,
  `QuantumControl.mstWeight_le_path_sum`: inverse-coupling spanning-tree weight on the complete
  graph $K_d$ and explicit path-tree upper bound.
- `QuantumControl.stateToStateControlTime_eq_top_of_starCutCapacity_eq_zero`,
  `QuantumControl.starCutLowerBound_le_stateToStateControlTime`: unconditional proof from the
  Schrödinger ODE under standard Lean axioms that $\tau_{\mathrm{SS}}(A, B) \ge
  \pi / (2\sqrt{C_j})$ when $C_j > 0$, and $\tau_{\mathrm{SS}}(A, B) = \infty$ when $C_j = 0$.
- `QuantumControl.SpanningTreeTimeUpperBoundHypothesis`, `QuantumControl.witness_twoLevel_sharp`:
  canonical named hypothesis for the spanning-tree upper bound of Chambrion (2026) and an explicit
  two-level Hadamard witness proving exactness of the $\pi / 2$ constant.
-/

public section

open Filter Set SimpleGraph
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace QuantumControl

/-! ### Piecewise-Continuous Controls and Schrödinger ODE Trajectories -/

section Trajectories

/-- A real control `u : ℝ → ℝ` is piecewise continuous on `[a, b]` if `|u|` is bounded above
on `[a, b]` and `u` is continuous outside a finite breakpoint set `s : Finset ℝ`. -/
@[expose] def IsPiecewiseContinuousOn (u : ℝ → ℝ) (a b : ℝ) : Prop :=
  BddAbove ((fun x ↦ |u x|) '' Icc a b) ∧
    ∃ s : Finset ℝ, ContinuousOn u (Icc a b \ (s : Set ℝ))

theorem isPiecewiseContinuousOn_def (u : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseContinuousOn u a b =
      (BddAbove ((fun x ↦ |u x|) '' Icc a b) ∧
        ∃ s : Finset ℝ, ContinuousOn u (Icc a b \ (s : Set ℝ))) :=
  rfl

@[simp, grind =]
theorem isPiecewiseContinuousOn_iff (u : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseContinuousOn u a b ↔
      BddAbove ((fun x ↦ |u x|) '' Icc a b) ∧
        ∃ s : Finset ℝ, ContinuousOn u (Icc a b \ (s : Set ℝ)) :=
  Iff.rfl

/-- Every function continuous on `[a, b]` is piecewise continuous on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.of_continuousOn {u : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) : IsPiecewiseContinuousOn u a b :=
  ⟨(isCompact_Icc.image_of_continuousOn hu.abs).bddAbove, ∅, by simpa using hu⟩

/-- Piecewise-continuous controls on `[a, b]` are closed under pointwise addition. -/
theorem IsPiecewiseContinuousOn.add {u v : ℝ → ℝ} {a b : ℝ}
    (hu : IsPiecewiseContinuousOn u a b) (hv : IsPiecewiseContinuousOn v a b) :
    IsPiecewiseContinuousOn (fun t ↦ u t + v t) a b := by
  classical
  rcases hu with ⟨⟨Mu, hMu⟩, su, hcu⟩
  rcases hv with ⟨⟨Mv, hMv⟩, sv, hcv⟩
  refine ⟨⟨Mu + Mv, ?_⟩, su ∪ sv, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (abs_add_le _ _).trans (add_le_add (hMu ⟨t, ht, rfl⟩) (hMv ⟨t, ht, rfl⟩))
  · exact (hcu.mono (sdiff_subset_sdiff_right
        (Finset.coe_subset.mpr Finset.subset_union_left))).add
      (hcv.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right)))

/-- Piecewise-continuous controls on `[a, b]` are closed under scalar multiplication. -/
theorem IsPiecewiseContinuousOn.const_mul {u : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hu : IsPiecewiseContinuousOn u a b) : IsPiecewiseContinuousOn (fun t ↦ c * u t) a b := by
  rcases hu with ⟨⟨Mu, hMu⟩, su, hcu⟩
  refine ⟨⟨|c| * max 0 Mu, ?_⟩, su, continuousOn_const.mul hcu⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hMu ⟨t, ht, rfl⟩).trans (le_max_right 0 Mu)) (abs_nonneg c)

/-- A continuous curve `ψt : ℝ → EuclideanSpace ℂ (Fin d)` is a bilinear Schrödinger
trajectory on `[0, T]` with drift `A`, control Hamiltonian `B`, and control `u : ℝ → ℝ` if
`0 ≤ T`, `u` is piecewise continuous on `[0, T]` off a finite breakpoint set `s`, `ψt` is
continuous on `[0, T]`, and `ψt` satisfies `ψt'(t) = (A + u(t) B) ψt(t)` at every
`t ∈ (0, T) \ s`. -/
@[expose] def IsSchrodingerTrajectory {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (u : ℝ → ℝ) (T : ℝ) (ψt : ℝ → EuclideanSpace ℂ (Fin d)) : Prop :=
  0 ≤ T ∧
    BddAbove ((fun x ↦ |u x|) '' Icc 0 T) ∧
    ContinuousOn ψt (Icc 0 T) ∧
    ∃ s : Finset ℝ, ContinuousOn u (Icc 0 T \ (s : Set ℝ)) ∧
      ∀ t ∈ Ioo 0 T \ (s : Set ℝ),
        HasDerivAt ψt ((A + (u t : ℂ) • B).toEuclideanLin (ψt t)) t

theorem isSchrodingerTrajectory_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (u : ℝ → ℝ) (T : ℝ) (ψt : ℝ → EuclideanSpace ℂ (Fin d)) :
    IsSchrodingerTrajectory A B u T ψt =
      (0 ≤ T ∧ BddAbove ((fun x ↦ |u x|) '' Icc 0 T) ∧ ContinuousOn ψt (Icc 0 T) ∧
        ∃ s : Finset ℝ, ContinuousOn u (Icc 0 T \ (s : Set ℝ)) ∧
          ∀ t ∈ Ioo 0 T \ (s : Set ℝ),
            HasDerivAt ψt ((A + (u t : ℂ) • B).toEuclideanLin (ψt t)) t) :=
  rfl

@[simp, grind =]
theorem isSchrodingerTrajectory_iff {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (u : ℝ → ℝ) (T : ℝ) (ψt : ℝ → EuclideanSpace ℂ (Fin d)) :
    IsSchrodingerTrajectory A B u T ψt ↔
      0 ≤ T ∧ BddAbove ((fun x ↦ |u x|) '' Icc 0 T) ∧ ContinuousOn ψt (Icc 0 T) ∧
        ∃ s : Finset ℝ, ContinuousOn u (Icc 0 T \ (s : Set ℝ)) ∧
          ∀ t ∈ Ioo 0 T \ (s : Set ℝ),
            HasDerivAt ψt ((A + (u t : ℂ) • B).toEuclideanLin (ψt t)) t :=
  Iff.rfl

private lemma abs_sub_le_mul_of_hasDerivAt_off_finset_aux
    (n : ℕ) (s : Finset ℝ) {f f' : ℝ → ℝ} {M a b : ℝ}
    (hcard : (s.filter (fun x ↦ x ∈ Ioo a b)).card = n)
    (hab : a ≤ b) (hM : 0 ≤ M) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (s : Set ℝ), HasDerivAt f (f' t) t ∧ |f' t| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  classical
  by_cases hne : (s.filter (fun x ↦ x ∈ Ioo a b)).Nonempty
  · obtain ⟨c, hc⟩ := hne
    have hc_mem : c ∈ s ∧ a < c ∧ c < b := by
      simpa [Finset.mem_filter, mem_Ioo] using hc
    have hcard1 : (s.filter (fun x ↦ x ∈ Ioo a c)).card < n := by
      rw [← hcard]
      refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Finset.mem_filter, mem_Ioo] at hx ⊢
        exact ⟨hx.1, hx.2.1, hx.2.2.trans hc_mem.2.2⟩
      · have := hsub hc
        simp only [Finset.mem_filter, mem_Ioo] at this
        exact lt_irrefl c this.2.2
    have hcard2 : (s.filter (fun x ↦ x ∈ Ioo c b)).card < n := by
      rw [← hcard]
      refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Finset.mem_filter, mem_Ioo] at hx ⊢
        exact ⟨hx.1, hc_mem.2.1.trans hx.2.1, hx.2.2⟩
      · have := hsub hc
        simp only [Finset.mem_filter, mem_Ioo] at this
        exact lt_irrefl c this.2.1
    have h1 : |f c - f a| ≤ M * (c - a) :=
      abs_sub_le_mul_of_hasDerivAt_off_finset_aux _ s rfl hc_mem.2.1.le hM
        (hcont.mono (Icc_subset_Icc_right hc_mem.2.2.le))
        (fun t ht ↦ hderiv t ⟨⟨ht.1.1, ht.1.2.trans hc_mem.2.2⟩, ht.2⟩)
    have h2 : |f b - f c| ≤ M * (b - c) :=
      abs_sub_le_mul_of_hasDerivAt_off_finset_aux _ s rfl hc_mem.2.2.le hM
        (hcont.mono (Icc_subset_Icc_left hc_mem.2.1.le))
        (fun t ht ↦ hderiv t ⟨⟨hc_mem.2.1.trans ht.1.1, ht.1.2⟩, ht.2⟩)
    calc
      |f b - f a| = |(f b - f c) + (f c - f a)| := by ring_nf
      _ ≤ |f b - f c| + |f c - f a| := abs_add_le _ _
      _ ≤ M * (b - c) + M * (c - a) := add_le_add h2 h1
      _ = M * (b - a) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hderiv' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t ∧ |f' t| ≤ M := by
        intro t ht
        refine hderiv t ⟨ht, fun hts ↦ ?_⟩
        have hmem : t ∈ s.filter (fun x ↦ x ∈ Ioo a b) :=
          Finset.mem_filter.mpr ⟨hts, ht⟩
        rw [hne] at hmem
        exact Finset.notMem_empty t hmem
      obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope f f' hlt hcont (fun t ht ↦ (hderiv' t ht).1)
      have hfb : f b - f a = f' c * (b - a) := by
        have hne0 : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne0] at hslope ⊢
        linarith
      rw [hfb, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_mul_of_nonneg_right (hderiv' c hc).2 (sub_nonneg.mpr hab)
termination_by n

private lemma abs_sub_le_mul_of_hasDerivAt_off_finset {s : Finset ℝ} {f f' : ℝ → ℝ}
    {M a b : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (s : Set ℝ), HasDerivAt f (f' t) t ∧ |f' t| ≤ M) :
    |f b - f a| ≤ M * (b - a) :=
  abs_sub_le_mul_of_hasDerivAt_off_finset_aux _ s rfl hab hM hcont hderiv

private lemma hasDerivAt_norm_sq_complex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ψ : ℝ → E} {v : E} {t : ℝ} (hψ : HasDerivAt ψ v t) :
    HasDerivAt (fun s ↦ ‖ψ s‖ ^ 2) (2 * (⟪ψ t, v⟫_ℂ).re) t := by
  have h1 : HasDerivAt (fun s ↦ ⟪ψ s, ψ s⟫_ℂ) (⟪ψ t, v⟫_ℂ + ⟪v, ψ t⟫_ℂ) t :=
    hψ.inner ℂ hψ
  have h2 : HasDerivAt (fun s ↦ (⟪ψ s, ψ s⟫_ℂ).re)
      ((⟪ψ t, v⟫_ℂ + ⟪v, ψ t⟫_ℂ).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hfn : (fun s ↦ ‖ψ s‖ ^ 2) = (fun s ↦ (⟪ψ s, ψ s⟫_ℂ).re) := by
    ext s
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ s)).symm
  rw [hfn]
  have hval : (⟪ψ t, v⟫_ℂ + ⟪v, ψ t⟫_ℂ).re = 2 * (⟪ψ t, v⟫_ℂ).re := by
    have hsymm : (⟪v, ψ t⟫_ℂ).re = (⟪ψ t, v⟫_ℂ).re :=
      by simpa using inner_re_symm (𝕜 := ℂ) v (ψ t)
    rw [Complex.add_re, hsymm]
    ring
  rwa [hval] at h2

private lemma inner_skew_hermitian_re_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : Mᴴ = -M) (x : EuclideanSpace ℂ (Fin d)) :
    (⟪x, M.toEuclideanLin x⟫_ℂ).re = 0 := by
  have hadj : ⟪x, M.toEuclideanLin x⟫_ℂ = -⟪M.toEuclideanLin x, x⟫_ℂ := by
    calc
      ⟪x, M.toEuclideanLin x⟫_ℂ
          = ⟪Mᴴ.toEuclideanLin x, x⟫_ℂ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪(-M).toEuclideanLin x, x⟫_ℂ := by rw [hM]
      _ = -⟪M.toEuclideanLin x, x⟫_ℂ := by simp [inner_neg_left]
  have hre := congrArg Complex.re hadj
  have hsymm : (⟪M.toEuclideanLin x, x⟫_ℂ).re = (⟪x, M.toEuclideanLin x⟫_ℂ).re := by
    simpa using inner_re_symm (𝕜 := ℂ) (M.toEuclideanLin x) x
  rw [Complex.neg_re, hsymm] at hre
  linarith

/-- Squared Euclidean norm is constant along any bilinear Schrödinger trajectory with
skew-Hermitian generators `Aᴴ = -A` and `Bᴴ = -B`. -/
theorem norm_sq_eq_of_isSchrodingerTrajectory {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) {u : ℝ → ℝ} {T : ℝ}
    {ψt : ℝ → EuclideanSpace ℂ (Fin d)} (hψ : IsSchrodingerTrajectory A B u T ψt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖ψt t‖ ^ 2 = ‖ψt 0‖ ^ 2 := by
  rcases hψ with ⟨_, _, hcont, s, _, hderiv⟩
  have hnorm_cont : ContinuousOn (fun r ↦ ‖ψt r‖ ^ 2) (Icc 0 t) :=
    (hcont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2
  have hbound : |(‖ψt t‖ ^ 2) - (‖ψt 0‖ ^ 2)| ≤ 0 * (t - 0) := by
    refine abs_sub_le_mul_of_hasDerivAt_off_finset (s := s)
      (f' := fun _ ↦ (0 : ℝ)) ht.1 le_rfl hnorm_cont ?_
    intro r hr
    have hr' : r ∈ Ioo 0 T \ (s : Set ℝ) := ⟨⟨hr.1.1, hr.1.2.trans_le ht.2⟩, hr.2⟩
    have hd := hasDerivAt_norm_sq_complex_inner (hderiv r hr')
    have hgen : (A + (u r : ℂ) • B)ᴴ = -(A + (u r : ℂ) • B) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, hA, hB, smul_neg, neg_add]
    have hzero : 2 * (⟪ψt r, (A + (u r : ℂ) • B).toEuclideanLin (ψt r)⟫_ℂ).re = 0 := by
      rw [inner_skew_hermitian_re_zero hgen, mul_zero]
    exact ⟨hzero ▸ hd, by simp⟩
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at hbound
  exact hbound

/-- Euclidean norm is preserved along any bilinear Schrödinger trajectory with skew-Hermitian
generators `Aᴴ = -A` and `Bᴴ = -B`. -/
theorem norm_eq_of_isSchrodingerTrajectory {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) {u : ℝ → ℝ} {T : ℝ}
    {ψt : ℝ → EuclideanSpace ℂ (Fin d)} (hψ : IsSchrodingerTrajectory A B u T ψt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖ψt t‖ = ‖ψt 0‖ := by
  have hsq := norm_sq_eq_of_isSchrodingerTrajectory hA hB hψ ht
  nlinarith [norm_nonneg (ψt t), norm_nonneg (ψt 0)]

/-- State `ψ` can be steered to `φ` in time `T ≥ 0` on the unit sphere `S_ℂ^{d-1}` via a
piecewise-continuous control if there is a bilinear Schrödinger trajectory `ψt` on `[0, T]` with
`ψt 0 = ψ`, `ψt T = φ`, and `‖ψt t‖ = 1` for all `t ∈ [0, T]`. -/
@[expose] def CanSteer {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (T : ℝ)
    (ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : Prop :=
  ∃ (u : ℝ → ℝ) (ψt : ℝ → EuclideanSpace ℂ (Fin d)),
    IsSchrodingerTrajectory A B u T ψt ∧
      ψt 0 = (ψ : EuclideanSpace ℂ (Fin d)) ∧
      ψt T = (φ : EuclideanSpace ℂ (Fin d)) ∧
      ∀ t ∈ Icc 0 T, ‖ψt t‖ = 1

theorem canSteer_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (T : ℝ)
    (ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    CanSteer A B T ψ φ =
      (∃ (u : ℝ → ℝ) (ψt : ℝ → EuclideanSpace ℂ (Fin d)),
        IsSchrodingerTrajectory A B u T ψt ∧
          ψt 0 = (ψ : EuclideanSpace ℂ (Fin d)) ∧
          ψt T = (φ : EuclideanSpace ℂ (Fin d)) ∧
          ∀ t ∈ Icc 0 T, ‖ψt t‖ = 1) :=
  rfl

@[simp, grind =]
theorem canSteer_iff {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (T : ℝ)
    (ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    CanSteer A B T ψ φ ↔
      ∃ (u : ℝ → ℝ) (ψt : ℝ → EuclideanSpace ℂ (Fin d)),
        IsSchrodingerTrajectory A B u T ψt ∧
          ψt 0 = (ψ : EuclideanSpace ℂ (Fin d)) ∧
          ψt T = (φ : EuclideanSpace ℂ (Fin d)) ∧
          ∀ t ∈ Icc 0 T, ‖ψt t‖ = 1 :=
  Iff.rfl

/-- Every unit state can be steered to itself in time `0`. -/
theorem canSteer_self {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : CanSteer A B 0 ψ ψ := by
  refine ⟨fun _ ↦ 0, fun _ ↦ (ψ : EuclideanSpace ℂ (Fin d)), ?_, rfl, rfl, ?_⟩
  · refine ⟨le_rfl, ⟨0, by rintro _ ⟨x, -, rfl⟩; simp⟩, continuousOn_const, ∅,
      continuousOn_const, fun t ht ↦ by simp at ht⟩
  · intro _ _; exact mem_sphere_zero_iff_norm.mp ψ.2

/-- For skew-Hermitian generators `Aᴴ = -A` and `Bᴴ = -B`, any bilinear Schrödinger trajectory
connecting `ψ` to `φ` on `[0, T]` automatically stays on the unit sphere and certifies
`CanSteer A B T ψ φ`. -/
theorem canSteer_of_isSchrodingerTrajectory {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) {T : ℝ}
    {ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1}
    {u : ℝ → ℝ} {ψt : ℝ → EuclideanSpace ℂ (Fin d)}
    (hψ : IsSchrodingerTrajectory A B u T ψt)
    (h0 : ψt 0 = (ψ : EuclideanSpace ℂ (Fin d)))
    (hT : ψt T = (φ : EuclideanSpace ℂ (Fin d))) :
    CanSteer A B T ψ φ := by
  refine ⟨u, ψt, hψ, h0, hT, fun t ht ↦ ?_⟩
  rw [norm_eq_of_isSchrodingerTrajectory hA hB hψ ht, h0]
  exact mem_sphere_zero_iff_norm.mp ψ.2

/-- Minimum steering time in `ℝ≥0∞` from `ψ` to `φ`
(equal to `⊤` if `φ` is unreachable from `ψ`). -/
@[expose] noncomputable def steeringTime {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : ℝ≥0∞ :=
  ⨅ (T : ℝ≥0) (_ : CanSteer A B (T : ℝ) ψ φ), (T : ℝ≥0∞)

theorem steeringTime_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    steeringTime A B ψ φ =
      ⨅ (T : ℝ≥0) (_ : CanSteer A B (T : ℝ) ψ φ), (T : ℝ≥0∞) :=
  rfl

@[simp]
theorem steeringTime_self {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    steeringTime A B ψ ψ = 0 :=
  le_antisymm (iInf₂_le (0 : ℝ≥0) (by simpa using canSteer_self A B ψ)) bot_le

/-- Any feasible steering horizon `T ≥ 0` bounds `steeringTime A B ψ φ` from above. -/
theorem steeringTime_le_of_canSteer {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {T : ℝ}
    {ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1}
    (hT : 0 ≤ T) (hsteer : CanSteer A B T ψ φ) :
    steeringTime A B ψ φ ≤ ENNReal.ofReal T := by
  let Tnn : ℝ≥0 := ⟨T, hT⟩
  have hcoe : (Tnn : ℝ) = T := rfl
  rw [show ENNReal.ofReal T = (Tnn : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hT]
  exact iInf₂_le Tnn (hcoe.symm ▸ hsteer)

/-- Characterization of lower bounds on `steeringTime A B ψ φ`. -/
theorem le_steeringTime_iff {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1} {a : ℝ≥0∞} :
    a ≤ steeringTime A B ψ φ ↔
      ∀ T : ℝ, 0 ≤ T → CanSteer A B T ψ φ → a ≤ ENNReal.ofReal T := by
  simp only [steeringTime, le_iInf_iff]
  constructor
  · intro h T hT hsteer
    rw [ENNReal.ofReal_eq_coe_nnreal hT]
    exact h ⟨T, hT⟩ hsteer
  · intro h Tnn hsteer
    have h' := h Tnn.1 Tnn.2 hsteer
    rwa [ENNReal.ofReal_eq_coe_nnreal Tnn.2] at h'

/-- State-to-state control time `τ_SS(A, B)` on `S_ℂ^{d-1}`, defined as the supremum of
`steeringTime A B ψ φ` over all pairs of unit states `(ψ, φ)`. -/
@[expose] noncomputable def stateToStateControlTime {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ≥0∞ :=
  ⨆ ψ, ⨆ φ, steeringTime A B ψ φ

theorem stateToStateControlTime_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    stateToStateControlTime A B = ⨆ ψ, ⨆ φ, steeringTime A B ψ φ :=
  rfl

/-- `steeringTime A B ψ φ ≤ stateToStateControlTime A B` for every pair `(ψ, φ)`. -/
theorem steeringTime_le_stateToStateControlTime {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    steeringTime A B ψ φ ≤ stateToStateControlTime A B :=
  le_iSup₂ (f := steeringTime A B) ψ φ

/-- A uniform lower bound on all trajectories steering `ψ` to `φ` bounds
`stateToStateControlTime A B` from below. -/
theorem le_stateToStateControlTime_of_canSteer_imp {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) {a : ℝ≥0∞}
    (h : ∀ T : ℝ, 0 ≤ T → CanSteer A B T ψ φ → a ≤ ENNReal.ofReal T) :
    a ≤ stateToStateControlTime A B :=
  (le_steeringTime_iff.mpr h).trans (steeringTime_le_stateToStateControlTime A B ψ φ)

/-- If some pair `(ψ, φ)` cannot be steered in any nonnegative finite time, then
`stateToStateControlTime A B = ⊤`. -/
theorem stateToStateControlTime_eq_top_of_not_canSteer {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (ψ φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1)
    (h : ∀ T : ℝ, 0 ≤ T → ¬CanSteer A B T ψ φ) :
    stateToStateControlTime A B = ⊤ := by
  rw [eq_top_iff]
  exact le_stateToStateControlTime_of_canSteer_imp ψ φ fun T hT hsteer ↦
    False.elim (h T hT hsteer)

end Trajectories

/-! ### Interaction Matrix, Star-Cut Capacity, and Spanning-Tree Coupling Weight -/

section InteractionCapacity

/-- Interaction-picture drift matrix `Pᴴ * A * P` associated with unitary change of basis `P`. -/
@[expose] def interactionMatrix {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  P.1ᴴ * A * P.1

theorem interactionMatrix_def {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    interactionMatrix P A = P.1ᴴ * A * P.1 :=
  rfl

@[simp, grind =]
theorem interactionMatrix_apply {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    interactionMatrix P A i j = (P.1ᴴ * A * P.1) i j :=
  rfl

/-- Unitary conjugation preserves skew-Hermiticity. -/
theorem isSkewHermitian_interactionMatrix {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (interactionMatrix P A)ᴴ = -interactionMatrix P A := by
  simp [interactionMatrix, Matrix.mul_assoc, hA]

/-- Star-cut coupling capacity `C_j = ∑_{k ≠ j} ‖A_tilde k j‖^2` at vertex `j`. -/
@[expose] noncomputable def starCutCapacity {d : ℕ} (A_tilde : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin d) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, ‖A_tilde k j‖ ^ 2

theorem starCutCapacity_def {d : ℕ} (A_tilde : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    starCutCapacity A_tilde j = ∑ k ∈ Finset.univ.erase j, ‖A_tilde k j‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem starCutCapacity_apply {d : ℕ} (A_tilde : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    starCutCapacity A_tilde j = ∑ k ∈ Finset.univ.erase j, ‖A_tilde k j‖ ^ 2 :=
  rfl

/-- `starCutCapacity` is always nonnegative. -/
theorem starCutCapacity_nonneg {d : ℕ} (A_tilde : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    0 ≤ starCutCapacity A_tilde j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For a skew-Hermitian matrix `A_tildeᴴ = -A_tilde`, the column star-cut capacity equals the
row star-cut capacity `∑_{k ≠ j} ‖A_tilde j k‖^2`. -/
theorem starCutCapacity_eq_sum_row {d : ℕ} {A_tilde : Matrix (Fin d) (Fin d) ℂ}
    (hA : A_tildeᴴ = -A_tilde) (j : Fin d) :
    starCutCapacity A_tilde j = ∑ k ∈ Finset.univ.erase j, ‖A_tilde j k‖ ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : A_tilde k j = -star (A_tilde j k) := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M j k) hA
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    simpa [star_neg, star_involutive] using congrArg star h
  rw [hentry, norm_neg, norm_star]

/-- **Spectral variance formula for star-cut capacity**: when `A = i • diag(eig)`, the star-cut
capacity `C_j` of `Pᴴ A P` equals `∑ m, eig(m)^2 |P_{mj}|^2 - (∑ m, eig(m) |P_{mj}|^2)^2`,
the variance of `eig` with respect to the probability weights `|P_{mj}|^2`. -/
theorem starCutCapacity_diag_imag_eq_variance {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ)
    (eig : Fin d → ℝ) (j : Fin d) :
    starCutCapacity
        (interactionMatrix P (Complex.I • Matrix.diagonal (fun m ↦ (eig m : ℂ)))) j =
      ∑ m, eig m ^ 2 * ‖P.1 m j‖ ^ 2 - (∑ m, eig m * ‖P.1 m j‖ ^ 2) ^ 2 := by
  set A : Matrix (Fin d) (Fin d) ℂ := Complex.I • Matrix.diagonal (fun m ↦ (eig m : ℂ))
  set A_tilde := interactionMatrix P A
  have hcol_norm : ∑ k, (‖A_tilde k j‖ ^ 2 : ℂ) = (A_tildeᴴ * A_tilde) j j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def]
    exact (Complex.conj_mul' (A_tilde k j)).symm
  have hprod : A_tildeᴴ * A_tilde = P.1ᴴ * (Aᴴ * A) * P.1 := by
    have h1 : A_tildeᴴ = P.1ᴴ * Aᴴ * P.1 := by
      simp [A_tilde, interactionMatrix, Matrix.mul_assoc]
    have hPP : P.1 * P.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp P.2
    calc A_tildeᴴ * A_tilde = (P.1ᴴ * Aᴴ * P.1) * (P.1ᴴ * A * P.1) := by rw [h1]; rfl
      _ = P.1ᴴ * Aᴴ * (P.1 * P.1ᴴ) * A * P.1 := by simp only [Matrix.mul_assoc]
      _ = P.1ᴴ * (Aᴴ * A) * P.1 := by rw [hPP]; simp [Matrix.mul_assoc]
  have hAA : Aᴴ * A = Matrix.diagonal (fun m ↦ ((eig m ^ 2 : ℝ) : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [A, Matrix.mul_apply, Matrix.diagonal]; ring_nf; simp [Complex.I_sq]
    · simp [A, Matrix.mul_apply, Matrix.diagonal_apply, hab]
  have htot_c : (∑ k, ((‖A_tilde k j‖ ^ 2 : ℝ) : ℂ)) =
      ∑ m, ((eig m ^ 2 * ‖P.1 m j‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (∑ k, ((‖A_tilde k j‖ ^ 2 : ℝ) : ℂ)) = (A_tildeᴴ * A_tilde) j j by
      simpa using hcol_norm, hprod, hAA]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, mul_comm ((eig m ^ 2 : ℝ) : ℂ) (P.1 m j), ← mul_assoc,
      Complex.star_def, Complex.conj_mul']
    push_cast; ring
  have htot : ∑ k, ‖A_tilde k j‖ ^ 2 = ∑ m, eig m ^ 2 * ‖P.1 m j‖ ^ 2 := by
    simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re htot_c
  have hdiag : A_tilde j j = Complex.I * ∑ m, ((eig m * ‖P.1 m j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [A_tilde, interactionMatrix, A, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def]
    have hsq : (starRingEnd ℂ) (P.1 m j) * P.1 m j = (‖P.1 m j‖ ^ 2 : ℂ) :=
      Complex.conj_mul' _
    calc Complex.I * ((starRingEnd ℂ) (P.1 m j) * (eig m : ℂ) * P.1 m j)
          = Complex.I * ((eig m : ℂ) * ((starRingEnd ℂ) (P.1 m j) * P.1 m j)) := by ring
      _ = Complex.I * ((eig m * ‖P.1 m j‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]; push_cast; ring
  have hdiag_norm : ‖A_tilde j j‖ ^ 2 = (∑ m, eig m * ‖P.1 m j‖ ^ 2) ^ 2 := by
    rw [hdiag, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hsplit :
      ∑ k, ‖A_tilde k j‖ ^ 2 = starCutCapacity A_tilde j + ‖A_tilde j j‖ ^ 2 := by
    rw [starCutCapacity, ← Finset.add_sum_erase Finset.univ (fun k ↦ ‖A_tilde k j‖ ^ 2)
      (Finset.mem_univ j), add_comm]
  linarith

/-- Symmetric pairwise-difference form of the star-cut capacity for `A = i • diag(eig)`:
`C_j = ∑_{m < n} (eig m - eig n)^2 * ‖P_{mj}‖^2 * ‖P_{nj}‖^2`. -/
theorem starCutCapacity_diag_imag_eq_sum_lt {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ)
    (eig : Fin d → ℝ) (j : Fin d) :
    starCutCapacity
        (interactionMatrix P (Complex.I • Matrix.diagonal (fun m ↦ (eig m : ℂ)))) j =
      ∑ m : Fin d, ∑ n ∈ Finset.Ioi m,
        (eig m - eig n) ^ 2 * ‖P.1 m j‖ ^ 2 * ‖P.1 n j‖ ^ 2 := by
  rw [starCutCapacity_diag_imag_eq_variance]
  set w : Fin d → ℝ := fun m ↦ ‖P.1 m j‖ ^ 2
  have hw_sum : ∑ m, w m = 1 := by
    have hP : (P.1ᴴ * P.1) j j = 1 := by
      have h1 : P.1ᴴ * P.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp P.2
      rw [h1, Matrix.one_apply_eq]
    have hP' : ∑ m, (w m : ℂ) = 1 := by
      rw [← hP, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [w]
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.ofReal_pow]
      exact (Complex.conj_mul' (P.1 m j)).symm
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hP'
  have hvar : ∑ m, eig m ^ 2 * w m - (∑ m, eig m * w m) ^ 2 =
      (1 / 2 : ℝ) * ∑ m, ∑ n, (eig m - eig n) ^ 2 * w m * w n := by
    have h1 : ∑ m, ∑ n, (eig m - eig n) ^ 2 * w m * w n =
        ∑ m, ∑ n, (eig m ^ 2 * w m * w n - 2 * (eig m * w m) * (eig n * w n) +
          eig n ^ 2 * w n * w m) :=
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw_sum, mul_one]; ring
  rw [hvar]
  have hsym : ∑ m : Fin d, ∑ n : Fin d, (eig m - eig n) ^ 2 * w m * w n =
      2 * ∑ m : Fin d, ∑ n ∈ Finset.Ioi m, (eig m - eig n) ^ 2 * w m * w n := by
    let f : Fin d → Fin d → ℝ := fun m n ↦ (eig m - eig n) ^ 2 * w m * w n
    have hf_sym : ∀ m n, f m n = f n m := fun m n ↦ by simp only [f]; ring
    have hsplit' : ∀ m : Fin d, ∑ n : Fin d, f m n =
        ∑ n ∈ Finset.Iio m, f m n + ∑ n ∈ Finset.Ioi m, f m n := by
      intro m
      have hdisj : Disjoint (Finset.Iio m) (Finset.Ioi m) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦
          lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
      have huniv : Finset.univ = insert m (Finset.Iio m ∪ Finset.Ioi m) := by
        ext n; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Finset.mem_Iio, Finset.mem_Ioi, true_iff]
        rcases lt_trichotomy n m with h | rfl | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      have hnotmem : m ∉ Finset.Iio m ∪ Finset.Ioi m := fun h ↦
        (Finset.mem_union.mp h).elim (fun h1 ↦ lt_irrefl m (Finset.mem_Iio.mp h1))
          (fun h1 ↦ lt_irrefl m (Finset.mem_Ioi.mp h1))
      rw [huniv, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
      have hf_diag : f m m = 0 := by simp [f]
      rw [hf_diag]; ring
    have hswap : ∑ m : Fin d, ∑ n ∈ Finset.Iio m, f m n =
        ∑ n : Fin d, ∑ m ∈ Finset.Ioi n, f n m := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ by simpa [Finset.mem_sigma, Finset.mem_Iio, Finset.mem_Ioi] using hp)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hpq ↦ by
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at hpq; simp [hpq])
        (fun q hq ↦ ⟨⟨q.2, q.1⟩,
          by simpa [Finset.mem_sigma, Finset.mem_Iio, Finset.mem_Ioi] using hq, rfl⟩)
        (fun p _ ↦ hf_sym p.1 p.2)
    calc ∑ m : Fin d, ∑ n : Fin d, f m n
          = ∑ m : Fin d, (∑ n ∈ Finset.Iio m, f m n + ∑ n ∈ Finset.Ioi m, f m n) :=
            Finset.sum_congr rfl fun m _ ↦ hsplit' m
      _ = ∑ m : Fin d, ∑ n ∈ Finset.Iio m, f m n +
            ∑ m : Fin d, ∑ n ∈ Finset.Ioi m, f m n :=
          Finset.sum_add_distrib
      _ = 2 * ∑ m : Fin d, ∑ n ∈ Finset.Ioi m, f m n := by rw [hswap]; ring
  rw [hsym]; ring

/-- Inverse-coupling weight `(ENNReal.ofReal ‖A_tilde i j‖)⁻¹` on pairs of vertices `(i, j)`.
-/
@[expose] noncomputable def couplingInvWeight {d : ℕ} (A_tilde : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) : ℝ≥0∞ :=
  (ENNReal.ofReal ‖A_tilde i j‖)⁻¹

theorem couplingInvWeight_def {d : ℕ} (A_tilde : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    couplingInvWeight A_tilde i j = (ENNReal.ofReal ‖A_tilde i j‖)⁻¹ :=
  rfl

/-- `couplingInvWeight A_tilde` is symmetric whenever `A_tilde` is skew-Hermitian. -/
theorem couplingInvWeight_symm {d : ℕ} {A_tilde : Matrix (Fin d) (Fin d) ℂ}
    (hA : A_tildeᴴ = -A_tilde) (i j : Fin d) :
    couplingInvWeight A_tilde i j = couplingInvWeight A_tilde j i := by
  have hentry : A_tilde j i = -star (A_tilde i j) := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j) hA
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    simpa [star_neg, star_involutive] using congrArg star h
  simp only [couplingInvWeight, hentry, norm_neg, norm_star]

/-- Spanning-tree inverse-coupling weight `∑_{e ∈ E(T)} ‖A_tilde e.1 e.2‖⁻¹` on `K_d`. -/
@[expose] noncomputable def treeWeight {d : ℕ} (T : (⊤ : SimpleGraph (Fin d)).SpanningTree)
    (A_tilde : Matrix (Fin d) (Fin d) ℂ) : ℝ≥0∞ :=
  let _inst : Fintype T.toSimpleGraph.edgeSet := Fintype.ofFinite _
  ∑ e ∈ T.toSimpleGraph.edgeFinset,
    SimpleGraph.sym2Weight (couplingInvWeight A_tilde) e

theorem treeWeight_def {d : ℕ} (T : (⊤ : SimpleGraph (Fin d)).SpanningTree)
    (A_tilde : Matrix (Fin d) (Fin d) ℂ) :
    treeWeight T A_tilde =
      let _inst : Fintype T.toSimpleGraph.edgeSet := Fintype.ofFinite _
      ∑ e ∈ T.toSimpleGraph.edgeFinset,
        SimpleGraph.sym2Weight (couplingInvWeight A_tilde) e :=
  rfl

theorem treeWeight_apply {d : ℕ} (T : (⊤ : SimpleGraph (Fin d)).SpanningTree)
    [Fintype T.toSimpleGraph.edgeSet] (A_tilde : Matrix (Fin d) (Fin d) ℂ) :
    treeWeight T A_tilde =
      ∑ e ∈ T.toSimpleGraph.edgeFinset,
        SimpleGraph.sym2Weight (couplingInvWeight A_tilde) e := by
  classical
  dsimp only [treeWeight]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp

/-- Minimum spanning-tree coupling weight `mstWeight A_tilde` over all spanning trees of
`(⊤ : SimpleGraph (Fin d))`. -/
@[expose] noncomputable def mstWeight {d : ℕ}
    (A_tilde : Matrix (Fin d) (Fin d) ℂ) : ℝ≥0∞ :=
  ⨅ T : (⊤ : SimpleGraph (Fin d)).SpanningTree, treeWeight T A_tilde

theorem mstWeight_def {d : ℕ} (A_tilde : Matrix (Fin d) (Fin d) ℂ) :
    mstWeight A_tilde = ⨅ T : (⊤ : SimpleGraph (Fin d)).SpanningTree, treeWeight T A_tilde :=
  rfl

/-- Every spanning tree `T` of `K_d` bounds `mstWeight A_tilde` from above. -/
theorem mstWeight_le_treeWeight {d : ℕ} (T : (⊤ : SimpleGraph (Fin d)).SpanningTree)
    (A_tilde : Matrix (Fin d) (Fin d) ℂ) :
    mstWeight A_tilde ≤ treeWeight T A_tilde :=
  iInf_le _ T

/-- Path graph `0 — 1 — ... — (d - 1)` on `Fin d`. -/
@[expose] def pathGraph (d : ℕ) : SimpleGraph (Fin d) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨by rintro _ _ (h | h) <;> [exact Or.inr h; exact Or.inl h]⟩
  loopless := ⟨fun i h ↦ by omega⟩

@[simp]
theorem pathGraph_adj {d : ℕ} (i j : Fin d) :
    (pathGraph d).Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 :=
  Iff.rfl

private lemma reachable_pathGraph_of_le {d : ℕ} {i j : Fin d} (hij : i.1 ≤ j.1) :
    (pathGraph d).Reachable i j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  induction k generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq; exact Reachable.rfl
  | succ k ih =>
    have hi1 : i.1 + 1 < d := by omega
    let i' : Fin d := ⟨i.1 + 1, hi1⟩
    have hadj : (pathGraph d).Adj i i' := Or.inl rfl
    have hreach : (pathGraph d).Reachable i' j :=
      ih (show i'.1 ≤ j.1 by dsimp [i']; omega) (show j.1 = i'.1 + k by dsimp [i']; omega)
    exact hadj.reachable.trans hreach

/-- For `1 ≤ d`, `pathGraph d` is a tree on `Fin d`. -/
theorem isTree_pathGraph {d : ℕ} (hd : 1 ≤ d) : (pathGraph d).IsTree := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨⟨fun i j ↦ ?_⟩, isAcyclic_iff_forall_not_isCycle.mpr fun v c hc ↦ ?_⟩
  · rcases le_total i.1 j.1 with hij | hji
    · exact reachable_pathGraph_of_le hij
    · exact (reachable_pathGraph_of_le hji).symm
  · have hsupp : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset Fin.val hsupp
    rw [List.mem_toFinset] at hm_mem
    let c' := c.rotate m hm_mem
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hm_mem).mpr hc
    have h1 : (pathGraph d).Adj m c'.snd := c'.adj_snd hc'.not_nil
    have h2 : (pathGraph d).Adj m c'.penultimate :=
      (c'.adj_penultimate hc'.not_nil).symm
    have hc'_mem : ∀ x ∈ c'.support, x ∈ c.support := by
      intro x hx
      by_cases hxm : x = m
      · exact hxm ▸ hm_mem
      · have hx_tail : x ∈ c'.support.tail := by
          have hhead : c'.support.head (Walk.support_ne_nil c') = m := Walk.head_support c'
          have hcons := List.cons_head_tail (Walk.support_ne_nil c')
          rw [hhead] at hcons
          rw [← hcons] at hx
          exact (List.mem_cons.mp hx).resolve_left hxm
        rw [(Walk.support_rotate c m hm_mem).perm.mem_iff] at hx_tail
        exact List.mem_of_mem_tail hx_tail
    have hm1 : c'.snd.1 ≤ m.1 :=
      hm_max c'.snd (List.mem_toFinset.mpr (hc'_mem c'.snd (Walk.getVert_mem_support c' 1)))
    have hm2 : c'.penultimate.1 ≤ m.1 :=
      hm_max c'.penultimate
        (List.mem_toFinset.mpr (hc'_mem c'.penultimate (Walk.getVert_mem_support c' _)))
    rw [pathGraph_adj] at h1 h2
    have heq : c'.snd = c'.penultimate := Fin.ext (by omega)
    exact hc'.snd_ne_penultimate heq

/-- Explicit path spanning tree `0 — 1 — ... — (d - 1)` of `(⊤ : SimpleGraph (Fin d))` for
`1 ≤ d`. -/
@[expose] def pathSpanningTree (d : ℕ) (hd : 1 ≤ d) :
    (⊤ : SimpleGraph (Fin d)).SpanningTree where
  toSimpleGraph := pathGraph d
  le := fun _ _ h ↦ h.ne
  isTree := isTree_pathGraph hd

/-- Explicit path-graph upper bound on `mstWeight A_tilde` for skew-Hermitian `A_tilde`:
`mstWeight A_tilde ≤ ∑ i : Fin (d - 1), (ENNReal.ofReal ‖A_tilde i (i + 1)‖)⁻¹`. -/
theorem mstWeight_le_path_sum {d : ℕ} (hd : 1 ≤ d) {A_tilde : Matrix (Fin d) (Fin d) ℂ}
    (hA : A_tildeᴴ = -A_tilde) :
    mstWeight A_tilde ≤
      ∑ i : Fin (d - 1),
        (ENNReal.ofReal ‖A_tilde ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩‖)⁻¹ := by
  refine (mstWeight_le_treeWeight (pathSpanningTree d hd) A_tilde).trans_eq ?_
  classical
  rw [treeWeight_apply]
  let f : Fin (d - 1) → Sym2 (Fin d) := fun i ↦
    s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg (Fin.val : Fin d → ℕ) h1)
    · exfalso
      have h1' : i.1 = j.1 + 1 := congrArg (Fin.val : Fin d → ℕ) h1
      have h2' : i.1 + 1 = j.1 := congrArg (Fin.val : Fin d → ℕ) h2
      omega
  have hedge : (pathSpanningTree d hd).toSimpleGraph.edgeFinset = Finset.univ.image f := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset]
      change (pathGraph d).Adj a b ↔ s(a, b) ∈ Finset.univ.image f
      rw [pathGraph_adj, Finset.mem_image]
      constructor
      · rintro (hab | hba)
        · refine ⟨⟨a.1, by omega⟩, Finset.mem_univ _, ?_⟩
          simp [f, hab]
        · refine ⟨⟨b.1, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_swap]
          simp [f, hba]
      · rintro ⟨i, -, hi⟩
        rw [Sym2.eq_iff] at hi
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have ha : i.1 = a.1 := congrArg (Fin.val : Fin d → ℕ) h1
          have hb : i.1 + 1 = b.1 := congrArg (Fin.val : Fin d → ℕ) h2
          omega
        · right
          have hb : i.1 = b.1 := congrArg (Fin.val : Fin d → ℕ) h1
          have ha : i.1 + 1 = a.1 := congrArg (Fin.val : Fin d → ℕ) h2
          omega
  rw [hedge, Finset.sum_image (fun i _ j _ hij ↦ hf_inj hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact SimpleGraph.sym2Weight_mk_of_symm (couplingInvWeight_symm hA) _ _

end InteractionCapacity

/-! ### Sharp Star-Cut Lower Bound on State-to-State Control Time -/

section StarCutLowerBound

/-- The `j`-th column of unitary `P` viewed as a point on the unit sphere `S_ℂ^{d-1}`. -/
@[expose] noncomputable def unitaryBasisVec {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ)
    (j : Fin d) : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
  ⟨P.1.toEuclideanLin (EuclideanSpace.single j 1), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 = 1 := by
      have hadj : ⟪P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)),
          P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
          ⟪EuclideanSpace.single j (1 : ℂ),
            (P.1ᴴ * P.1).toEuclideanLin (EuclideanSpace.single j 1)⟫_ℂ := by
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_right]
      have hP : P.1ᴴ * P.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp P.2
      have hinner : (⟪P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)),
          P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))⟫_ℂ).re = 1 := by
        rw [hadj, hP, Matrix.toLpLin_one, LinearMap.id_apply]
        have hself := inner_self_eq_norm_sq (𝕜 := ℂ) (EuclideanSpace.single j (1 : ℂ))
        simp [PiLp.norm_single]
      have hself2 := inner_self_eq_norm_sq (𝕜 := ℂ)
        (P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)))
      have hre : (⟪P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)),
          P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))⟫_ℂ).re =
          ‖P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 := by
        simpa using hself2
      linarith
    nlinarith [norm_nonneg (P.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)))]⟩

private lemma unitaryBasisVec_coe {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    (unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)) =
      P.1.toEuclideanLin (EuclideanSpace.single j 1) :=
  rfl

private lemma inner_unitaryBasisVec_self {d : ℕ}
    (P : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    ⟪(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)),
      (unitaryBasisVec P j : EuclideanSpace ℂ (Fin d))⟫_ℂ = 1 := by
  have hnorm : ‖(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (unitaryBasisVec P j).2
  have hre : (⟪(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)),
      (unitaryBasisVec P j : EuclideanSpace ℂ (Fin d))⟫_ℂ).re = 1 := by
    simp [hnorm]
  have him : (⟪(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)),
      (unitaryBasisVec P j : EuclideanSpace ℂ (Fin d))⟫_ℂ).im = 0 := by
    simp
  exact Complex.ext hre him

private lemma inner_unitaryBasisVec_ne {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ)
    {j k : Fin d} (hjk : j ≠ k) :
    ⟪(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)),
      (unitaryBasisVec P k : EuclideanSpace ℂ (Fin d))⟫_ℂ = 0 := by
  have hP : P.1ᴴ * P.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp P.2
  rw [unitaryBasisVec_coe, unitaryBasisVec_coe,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hP,
    Matrix.toLpLin_one, LinearMap.id_apply]
  simp [EuclideanSpace.inner_single_left, hjk]

private lemma inner_unitaryBasisVec_eq_conjTranspose {d : ℕ}
    (P : Matrix.unitaryGroup (Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d)) (k : Fin d) :
    ⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψ⟫_ℂ =
      (P.1ᴴ.toEuclideanLin ψ) k := by
  rw [unitaryBasisVec_coe, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp [EuclideanSpace.inner_single_left]

private lemma sum_norm_sq_inner_unitaryBasisVec {d : ℕ}
    (P : Matrix.unitaryGroup (Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d)) :
    ∑ k : Fin d, ‖⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψ⟫_ℂ‖ ^ 2 =
      ‖ψ‖ ^ 2 := by
  simp_rw [inner_unitaryBasisVec_eq_conjTranspose]
  have hnorm : ‖P.1ᴴ.toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hadj : ⟪P.1ᴴ.toEuclideanLin ψ, P.1ᴴ.toEuclideanLin ψ⟫_ℂ =
        ⟪ψ, (P.1 * P.1ᴴ).toEuclideanLin ψ⟫_ℂ := by
      have h1 : (P.1ᴴ.toEuclideanLin).adjoint = P.1.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_conjTranspose]
      rw [← LinearMap.adjoint_inner_right, h1, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same]
    have hPP : P.1 * P.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp P.2
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hadj, hPP, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_self_eq_norm_sq]
  rw [← hnorm, EuclideanSpace.norm_sq_eq]

private lemma inner_unitaryBasisVec_generator {d : ℕ}
    (P : Matrix.unitaryGroup (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    ⟪(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)), M.toEuclideanLin ψ⟫_ℂ =
      ∑ k : Fin d, (P.1ᴴ * M * P.1) j k *
        ⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψ⟫_ℂ := by
  have h1 : ⟪(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)), M.toEuclideanLin ψ⟫_ℂ =
      ((P.1ᴴ * M).toEuclideanLin ψ) j := by
    have hmul : (P.1ᴴ * M).toEuclideanLin = P.1ᴴ.toEuclideanLin ∘ₗ M.toEuclideanLin :=
      Matrix.toLpLin_mul_same 2 P.1ᴴ M
    rw [unitaryBasisVec_coe, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul, LinearMap.comp_apply]
    simp [EuclideanSpace.inner_single_left]
  have hPP : P.1 * P.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp P.2
  have h2 : P.1ᴴ * M = (P.1ᴴ * M * P.1) * P.1ᴴ := by
    calc
      P.1ᴴ * M = P.1ᴴ * (M * 1) := by rw [Matrix.mul_one]
      _ = P.1ᴴ * (M * (P.1 * P.1ᴴ)) := by rw [hPP]
      _ = (P.1ᴴ * M * P.1) * P.1ᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [h1, h2]
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_apply]
  simp_rw [inner_unitaryBasisVec_eq_conjTranspose]
  simp [Matrix.mulVec, dotProduct]

private lemma schrodinger_overlap_deriv_bound {d : ℕ}
    {A D : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A)
    (hD_diag : D = Matrix.diagonal (Matrix.diag D)) (hD_skew : Dᴴ = -D)
    (P : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d)
    {u : ℝ → ℝ} {T : ℝ} {ψt : ℝ → EuclideanSpace ℂ (Fin d)}
    (hψ : IsSchrodingerTrajectory A (P.1 * D * P.1ᴴ) u T ψt)
    (hsphere : ∀ t ∈ Icc 0 T, ‖ψt t‖ = 1) :
    ∃ s : Finset ℝ,
      ∀ t ∈ Ioo 0 T \ (s : Set ℝ),
        let x : ℝ → ℝ :=
          fun r ↦ ‖⟪(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)), ψt r⟫_ℂ‖ ^ 2
        ∃ x' : ℝ, HasDerivAt x x' t ∧
          |x'| ≤ 2 * Real.sqrt (starCutCapacity (interactionMatrix P A) j) *
            Real.sqrt (x t) * Real.sqrt (1 - x t) := by
  rcases hψ with ⟨_, _, _, s, _, hderiv⟩
  refine ⟨s, fun t ht ↦ ?_⟩
  set p := (unitaryBasisVec P j : EuclideanSpace ℂ (Fin d))
  set c : ℝ → ℂ := fun r ↦ ⟪p, ψt r⟫_ℂ
  set v : EuclideanSpace ℂ (Fin d) :=
    (A + (u t : ℂ) • (P.1 * D * P.1ᴴ)).toEuclideanLin (ψt t)
  have hc_deriv : HasDerivAt c ⟪p, v⟫_ℂ t := by
    have hclm : HasDerivAt (fun r ↦ (innerSL ℂ p) (ψt r)) ((innerSL ℂ p) v) t :=
      ((innerSL ℂ p).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
    simpa [c] using hclm
  have hx_deriv :
      HasDerivAt (fun r ↦ ‖c r‖ ^ 2) (2 * (star (c t) * ⟪p, v⟫_ℂ).re) t := by
    have hre : HasDerivAt (fun r ↦ (c r).re) (⟪p, v⟫_ℂ).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc_deriv
    have him : HasDerivAt (fun r ↦ (c r).im) (⟪p, v⟫_ℂ).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc_deriv
    have hsq : HasDerivAt (fun r ↦ (c r).re ^ 2 + (c r).im ^ 2)
        (2 * (c t).re ^ 1 * (⟪p, v⟫_ℂ).re + 2 * (c t).im ^ 1 * (⟪p, v⟫_ℂ).im) t :=
      (hre.pow 2).add (him.pow 2)
    have hfn : (fun r ↦ ‖c r‖ ^ 2) = (fun r ↦ (c r).re ^ 2 + (c r).im ^ 2) := by
      ext r; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hval : 2 * (c t).re ^ 1 * (⟪p, v⟫_ℂ).re + 2 * (c t).im ^ 1 * (⟪p, v⟫_ℂ).im =
        2 * (star (c t) * ⟪p, v⟫_ℂ).re := by
      simp [Complex.mul_re]; ring
    rw [hfn, ← hval]
    exact hsq
  refine ⟨2 * (star (c t) * ⟪p, v⟫_ℂ).re, hx_deriv, ?_⟩
  have hconj_gen : P.1ᴴ * (A + (u t : ℂ) • (P.1 * D * P.1ᴴ)) * P.1 =
      interactionMatrix P A + (u t : ℂ) • D := by
    have hP1 : P.1ᴴ * P.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp P.2
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      interactionMatrix]
    congr 1
    calc
      (u t : ℂ) • (P.1ᴴ * (P.1 * D * P.1ᴴ) * P.1)
          = (u t : ℂ) • ((P.1ᴴ * P.1) * D * (P.1ᴴ * P.1)) := by
            simp only [Matrix.mul_assoc]
      _ = (u t : ℂ) • D := by rw [hP1, Matrix.one_mul, Matrix.mul_one]
  have hinner_v : ⟪p, v⟫_ℂ =
      ((interactionMatrix P A j j + (u t : ℂ) * D j j) * c t) +
        ∑ k ∈ Finset.univ.erase j,
          interactionMatrix P A j k *
            ⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψt t⟫_ℂ := by
    rw [show v = (A + (u t : ℂ) • (P.1 * D * P.1ᴴ)).toEuclideanLin (ψt t) from rfl,
      inner_unitaryBasisVec_generator P _ (ψt t) j, hconj_gen]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, interactionMatrix_apply]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    have hDjk : D j k = 0 := by
      rw [hD_diag, Matrix.diagonal_apply_ne _ hjk]
    simp [hDjk]
  have hdiag_re : ((interactionMatrix P A j j + (u t : ℂ) * D j j) *
      (star (c t) * c t)).re = 0 := by
    have hA_tilde := isSkewHermitian_interactionMatrix P hA
    have hAjj : (interactionMatrix P A j j).re = 0 := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M j j).re) hA_tilde
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
        Complex.conj_re, Complex.neg_re] at h
      linarith
    have hDjj : (D j j).re = 0 := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M j j).re) hD_skew
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
        Complex.conj_re, Complex.neg_re] at h
      linarith
    have hcc : star (c t) * c t = ((‖c t‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.star_def] using Complex.conj_mul' (c t)
    rw [hcc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hAjj, hDjj, mul_zero, add_zero, zero_mul]
  have hre_eq : (star (c t) * ⟪p, v⟫_ℂ).re =
      (star (c t) * ∑ k ∈ Finset.univ.erase j,
        interactionMatrix P A j k *
          ⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψt t⟫_ℂ).re := by
    rw [hinner_v, mul_add, Complex.add_re]
    have h0 : (star (c t) * ((interactionMatrix P A j j + (u t : ℂ) * D j j) * c t)).re = 0 := by
      rw [show star (c t) * ((interactionMatrix P A j j + (u t : ℂ) * D j j) * c t) =
        (interactionMatrix P A j j + (u t : ℂ) * D j j) * (star (c t) * c t) by ring]
      exact hdiag_re
    rw [h0, zero_add]
  rw [hre_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hre_le : |(star (c t) * ∑ k ∈ Finset.univ.erase j,
      interactionMatrix P A j k *
        ⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψt t⟫_ℂ).re| ≤
      ‖c t‖ * ∑ k ∈ Finset.univ.erase j,
        ‖interactionMatrix P A j k‖ *
          ‖⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψt t⟫_ℂ‖ := by
    calc
      |(star (c t) * _).re| ≤ ‖star (c t) * ∑ k ∈ Finset.univ.erase j, _‖ :=
        Complex.abs_re_le_norm _
      _ = ‖c t‖ * ‖∑ k ∈ Finset.univ.erase j, _‖ := by rw [norm_mul, norm_star]
      _ ≤ ‖c t‖ * ∑ k ∈ Finset.univ.erase j,
            ‖interactionMatrix P A j k *
              ⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψt t⟫_ℂ‖ := by
        gcongr; exact norm_sum_le _ _
      _ = ‖c t‖ * ∑ k ∈ Finset.univ.erase j, _ := by
        refine congrArg (‖c t‖ * ·) (Finset.sum_congr rfl fun k _ ↦ norm_mul _ _)
  have hcs_sq : (∑ k ∈ Finset.univ.erase j,
      ‖interactionMatrix P A j k‖ *
        ‖⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψt t⟫_ℂ‖) ^ 2 ≤
      starCutCapacity (interactionMatrix P A) j * (1 - ‖c t‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase j)
      (fun k ↦ ‖interactionMatrix P A j k‖)
      (fun k ↦ ‖⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψt t⟫_ℂ‖)
    have hrow : ∑ k ∈ Finset.univ.erase j, ‖interactionMatrix P A j k‖ ^ 2 =
        starCutCapacity (interactionMatrix P A) j :=
      (starCutCapacity_eq_sum_row (isSkewHermitian_interactionMatrix P hA) j).symm
    have hrem : ∑ k ∈ Finset.univ.erase j,
        ‖⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψt t⟫_ℂ‖ ^ 2 =
          1 - ‖c t‖ ^ 2 := by
      have htot := sum_norm_sq_inner_unitaryBasisVec P (ψt t)
      rw [hsphere t ⟨ht.1.1.le, ht.1.2.le⟩, one_pow,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at htot
      linarith
    rwa [hrow, hrem] at hcs
  have hcs : ∑ k ∈ Finset.univ.erase j,
      ‖interactionMatrix P A j k‖ *
        ‖⟪(unitaryBasisVec P k : EuclideanSpace ℂ (Fin d)), ψt t⟫_ℂ‖ ≤
      Real.sqrt (starCutCapacity (interactionMatrix P A) j) *
        Real.sqrt (1 - ‖c t‖ ^ 2) := by
    rw [← Real.sqrt_mul (starCutCapacity_nonneg _ _)]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hct_sqrt : ‖c t‖ = Real.sqrt (‖c t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
  calc
    2 * |(star (c t) * _).re|
        ≤ 2 * (‖c t‖ * (Real.sqrt (starCutCapacity (interactionMatrix P A) j) *
            Real.sqrt (1 - ‖c t‖ ^ 2))) := by
      gcongr; exact hre_le.trans (mul_le_mul_of_nonneg_left hcs (norm_nonneg _))
    _ = 2 * Real.sqrt (starCutCapacity (interactionMatrix P A) j) *
          Real.sqrt (‖c t‖ ^ 2) * Real.sqrt (1 - ‖c t‖ ^ 2) := by
      rw [← hct_sqrt]; ring

private lemma exists_ne_of_two_le {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    ∃ k : Fin d, j ≠ k := by
  by_cases hj : j.1 = 0
  · exact ⟨⟨1, hd⟩, fun h ↦ by simp [Fin.ext_iff, hj] at h⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hj (congrArg Fin.val h)⟩

/-- If the star-cut coupling capacity `C_j` vanishes (`2 ≤ d`), then the unitary basis state
`unitaryBasisVec P j` cannot be steered to any orthogonal basis state `unitaryBasisVec P k`
(`k ≠ j`), so `stateToStateControlTime A B = ⊤`. -/
theorem stateToStateControlTime_eq_top_of_starCutCapacity_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {A D : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A)
    (hD_diag : D = Matrix.diagonal (Matrix.diag D)) (hD_skew : Dᴴ = -D)
    (P : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d)
    (hC : starCutCapacity (interactionMatrix P A) j = 0) :
    stateToStateControlTime A (P.1 * D * P.1ᴴ) = ⊤ := by
  obtain ⟨k, hjk⟩ := exists_ne_of_two_le hd j
  refine stateToStateControlTime_eq_top_of_not_canSteer
    (unitaryBasisVec P j) (unitaryBasisVec P k) fun T hT hsteer ↦ ?_
  rcases hsteer with ⟨u, ψt, hψ, h0, hT_end, hsphere⟩
  obtain ⟨s, hbound⟩ := schrodinger_overlap_deriv_bound hA hD_diag hD_skew P j hψ hsphere
  set x : ℝ → ℝ :=
    fun r ↦ ‖⟪(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)), ψt r⟫_ℂ‖ ^ 2
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
      hψ.2.2.1).norm.pow 2
  have hx_const : |x T - x 0| ≤ 0 * (T - 0) := by
    refine abs_sub_le_mul_of_hasDerivAt_off_finset (s := s)
      (f' := fun _ ↦ (0 : ℝ)) hT le_rfl hx_cont fun t ht ↦ ?_
    obtain ⟨x', hxd, hxle⟩ := hbound t ht
    rw [hC, Real.sqrt_zero, mul_zero, zero_mul, zero_mul, abs_nonpos_iff] at hxle
    exact ⟨hxle ▸ hxd, by simp⟩
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at hx_const
  have hx0 : x 0 = 1 := by simp [x, h0]
  have hxT : x T = 0 := by simp [x, hT_end, inner_unitaryBasisVec_ne P hjk]
  linarith

/-- **Sharp star-cut lower bound** (general diagonal skew-Hermitian control): for `2 ≤ d`,
`Aᴴ = -A`, `B = P D Pᴴ` with `D` diagonal skew-Hermitian, and `0 < C_j`,
`stateToStateControlTime A B ≥ π / (2 √C_j)`. -/
theorem starCutLowerBound_le_stateToStateControlTime_of_diag {d : ℕ} (hd : 2 ≤ d)
    {A D : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A)
    (hD_diag : D = Matrix.diagonal (Matrix.diag D)) (hD_skew : Dᴴ = -D)
    (P : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d)
    (hC : 0 < starCutCapacity (interactionMatrix P A) j) :
    ENNReal.ofReal (Real.pi / (2 * Real.sqrt (starCutCapacity (interactionMatrix P A) j))) ≤
      stateToStateControlTime A (P.1 * D * P.1ᴴ) := by
  obtain ⟨k, hjk⟩ := exists_ne_of_two_le hd j
  refine le_stateToStateControlTime_of_canSteer_imp
    (unitaryBasisVec P j) (unitaryBasisVec P k) fun T hT hsteer ↦ ?_
  apply ENNReal.ofReal_le_ofReal
  rcases hsteer with ⟨u, ψt, hψ, h0, hT_end, hsphere⟩
  obtain ⟨s, hbound⟩ := schrodinger_overlap_deriv_bound hA hD_diag hD_skew P j hψ hsphere
  set C := starCutCapacity (interactionMatrix P A) j
  set x : ℝ → ℝ :=
    fun r ↦ ‖⟪(unitaryBasisVec P j : EuclideanSpace ℂ (Fin d)), ψt r⟫_ℂ‖ ^ 2
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
      hψ.2.2.1).norm.pow 2
  have hx0 : x 0 = 1 := by simp [x, h0]
  have hxT : x T = 0 := by simp [x, hT_end, inner_unitaryBasisVec_ne P hjk]
  have hT_pos : 0 < T := by
    rcases eq_or_lt_of_le hT with rfl | hlt
    · linarith
    · exact hlt
  have hsqrtC_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have heps_bound : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      Real.arcsin (Real.sqrt (1 - ε)) - Real.arcsin (Real.sqrt ε) ≤ Real.sqrt C * T := by
    intro ε hε
    set S₁ : Set ℝ := Icc 0 T ∩ x ⁻¹' {1 - ε}
    have hS₁_ne : S₁.Nonempty := by
      have hmem : 1 - ε ∈ Icc (x T) (x 0) := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc' hT hx_cont hmem
      exact ⟨t, ht, hxt⟩
    have hS₁_closed : IsClosed S₁ :=
      hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hS₁_bdd : BddAbove S₁ := ⟨T, fun _ ht ↦ ht.1.2⟩
    set s₁ : ℝ := sSup S₁
    have hs₁_mem : s₁ ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
    have hs₁_le : ∀ t ∈ Icc s₁ T, x t ≤ 1 - ε := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have hmem : 1 - ε ∈ Icc (x T) (x t) := ⟨by linarith [hε.2], by linarith⟩
      obtain ⟨t', ht', hxt'⟩ :=
        intermediate_value_Icc' ht.2
          (hx_cont.mono (Icc_subset_Icc_left (hs₁_mem.1.1.trans ht.1))) hmem
      have ht'_mem : t' ∈ S₁ := ⟨⟨(hs₁_mem.1.1.trans ht.1).trans ht'.1, ht'.2⟩, hxt'⟩
      have ht'_le : t' ≤ s₁ := le_csSup hS₁_bdd ht'_mem
      have hne_s₁ : s₁ < t := lt_of_le_of_ne ht.1 (fun h ↦ by
        have hx_s₁ : x s₁ = 1 - ε := hs₁_mem.2
        rw [← h, hx_s₁] at hlt; exact lt_irrefl _ hlt)
      linarith [ht'.1, ht'_le, hne_s₁]
    set S₂ : Set ℝ := Icc s₁ T ∩ x ⁻¹' {ε}
    have hS₂_ne : S₂.Nonempty := by
      have hx_s₁ : x s₁ = 1 - ε := hs₁_mem.2
      have hmem : ε ∈ Icc (x T) (x s₁) :=
        ⟨by linarith [hε.1], by linarith [hx_s₁, hε.2]⟩
      obtain ⟨t, ht, hxt⟩ :=
        intermediate_value_Icc' hs₁_mem.1.2
          (hx_cont.mono (Icc_subset_Icc_left hs₁_mem.1.1)) hmem
      exact ⟨t, ht, hxt⟩
    have hS₂_closed : IsClosed S₂ :=
      (hx_cont.mono (Icc_subset_Icc_left hs₁_mem.1.1)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hS₂_bdd : BddBelow S₂ := ⟨s₁, fun _ ht ↦ ht.1.1⟩
    set s₂ : ℝ := sInf S₂
    have hs₂_mem : s₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
    have hs₂_ge : ∀ t ∈ Icc s₁ s₂, ε ≤ x t := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have hx_s₁ : x s₁ = 1 - ε := hs₁_mem.2
      have hmem : ε ∈ Icc (x t) (x s₁) := ⟨by linarith, by linarith [hx_s₁, hε.2]⟩
      obtain ⟨t', ht', hxt'⟩ :=
        intermediate_value_Icc' ht.1
          (hx_cont.mono (Icc_subset_Icc hs₁_mem.1.1 (ht.2.trans hs₂_mem.1.2))) hmem
      have ht'_mem : t' ∈ S₂ := ⟨⟨ht'.1, ht'.2.trans (ht.2.trans hs₂_mem.1.2)⟩, hxt'⟩
      have hs₂_le : s₂ ≤ t' := csInf_le hS₂_bdd ht'_mem
      have hne_s₂ : t < s₂ := lt_of_le_of_ne ht.2 (fun h ↦ by
        have hx_s₂ : x s₂ = ε := hs₂_mem.2
        rw [h, hx_s₂] at hlt; exact lt_irrefl _ hlt)
      linarith [ht'.2, hs₂_le, hne_s₂]
    set f : ℝ → ℝ := Real.arcsin ∘ fun r ↦ Real.sqrt (x r)
    have hf_cont : ContinuousOn f (Icc s₁ s₂) :=
      Real.continuous_arcsin.comp_continuousOn
        ((hx_cont.mono (Icc_subset_Icc hs₁_mem.1.1 hs₂_mem.1.2)).sqrt)
    have hf_deriv : ∀ t ∈ Ioo s₁ s₂ \ (s : Set ℝ),
        HasDerivAt f (deriv f t) t ∧ |deriv f t| ≤ Real.sqrt C := by
      intro t ht
      have ht_0T : t ∈ Ioo 0 T \ (s : Set ℝ) :=
        ⟨⟨hs₁_mem.1.1.trans_lt ht.1.1, ht.1.2.trans_le hs₂_mem.1.2⟩, ht.2⟩
      obtain ⟨x', hxd, hxle⟩ := hbound t ht_0T
      have hxt_lo : ε ≤ x t := hs₂_ge t ⟨ht.1.1.le, ht.1.2.le⟩
      have hxt_hi : x t ≤ 1 - ε := hs₁_le t ⟨ht.1.1.le, ht.1.2.le.trans hs₂_mem.1.2⟩
      have hxt_pos : 0 < x t := hε.1.trans_le hxt_lo
      have hxt_lt1 : x t < 1 := hxt_hi.trans_lt (by linarith [hε.1])
      have h1sub_pos : 0 < 1 - x t := sub_pos.mpr hxt_lt1
      have hsqrt_deriv : HasDerivAt (fun r ↦ Real.sqrt (x r))
          (x' / (2 * Real.sqrt (x t))) t := by
        have hcomp := (Real.hasDerivAt_sqrt hxt_pos.ne').comp t hxd
        have heq_val : (1 / (2 * Real.sqrt (x t))) * x' = x' / (2 * Real.sqrt (x t)) := by ring
        exact heq_val ▸ hcomp
      have hsq_lt1 : Real.sqrt (x t) < 1 := by
        rw [Real.sqrt_lt' one_pos]; simpa using hxt_lt1
      have hsq_pos : 0 < Real.sqrt (x t) := Real.sqrt_pos.mpr hxt_pos
      have harcsin_deriv :=
        (Real.hasDerivAt_arcsin (by linarith) hsq_lt1.ne).comp t hsqrt_deriv
      rw [harcsin_deriv.deriv]
      refine ⟨harcsin_deriv, ?_⟩
      have hsq_id : Real.sqrt (1 - Real.sqrt (x t) ^ 2) = Real.sqrt (1 - x t) := by
        rw [Real.sq_sqrt hxt_pos.le]
      have hden_pos : 0 < 2 * Real.sqrt (x t) * Real.sqrt (1 - x t) :=
        mul_pos (mul_pos two_pos hsq_pos) (Real.sqrt_pos.mpr h1sub_pos)
      rw [hsq_id,
        show (1 / Real.sqrt (1 - x t)) * (x' / (2 * Real.sqrt (x t))) =
          x' / (2 * Real.sqrt (x t) * Real.sqrt (1 - x t)) by ring,
        abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      calc
        |x'| ≤ 2 * Real.sqrt C * Real.sqrt (x t) * Real.sqrt (1 - x t) := hxle
        _ = Real.sqrt C * (2 * Real.sqrt (x t) * Real.sqrt (1 - x t)) := by ring
    have hdiff_bound : |f s₂ - f s₁| ≤ Real.sqrt C * (s₂ - s₁) :=
      abs_sub_le_mul_of_hasDerivAt_off_finset hs₂_mem.1.1 (Real.sqrt_nonneg _)
        hf_cont hf_deriv
    have hx_s₁ : x s₁ = 1 - ε := hs₁_mem.2
    have hx_s₂ : x s₂ = ε := hs₂_mem.2
    have hfs₁ : f s₁ = Real.arcsin (Real.sqrt (1 - ε)) := by simp [f, hx_s₁]
    have hfs₂ : f s₂ = Real.arcsin (Real.sqrt ε) := by simp [f, hx_s₂]
    have hle_diff : Real.arcsin (Real.sqrt (1 - ε)) - Real.arcsin (Real.sqrt ε) ≤
        |f s₂ - f s₁| := by
      rw [← hfs₁, ← hfs₂, abs_sub_comm]
      exact le_abs_self _
    have hs_len : s₂ - s₁ ≤ T := by linarith [hs₁_mem.1.1, hs₂_mem.1.2]
    exact hle_diff.trans (hdiff_bound.trans (mul_le_mul_of_nonneg_left hs_len (Real.sqrt_nonneg _)))
  have htend : Tendsto
      (fun ε : ℝ ↦ Real.arcsin (Real.sqrt (1 - ε)) - Real.arcsin (Real.sqrt ε))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ Real.arcsin (Real.sqrt (1 - ε))) (𝓝[>] 0)
        (𝓝 (Real.pi / 2)) := by
      have hc : Continuous (fun ε : ℝ ↦ Real.arcsin (Real.sqrt (1 - ε))) :=
        Real.continuous_arcsin.comp (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have h2 : Tendsto (fun ε : ℝ ↦ Real.arcsin (Real.sqrt ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ Real.arcsin (Real.sqrt ε)) :=
        Real.continuous_arcsin.comp Real.continuous_sqrt
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa using h1.sub h2
  have hpi2 : Real.pi / 2 ≤ Real.sqrt C * T := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact heps_bound ε hε
  rw [div_le_iff₀ (mul_pos two_pos hsqrtC_pos)]
  linarith

/-- **Sharp star-cut lower bound** for `B = P diag(i ω) Pᴴ` (`ω : Fin d → ℝ`):
for `2 ≤ d`, `Aᴴ = -A`, and `0 < starCutCapacity (interactionMatrix P A) j`,
`ENNReal.ofReal (π / (2 √C_j)) ≤ stateToStateControlTime A B`. -/
theorem starCutLowerBound_le_stateToStateControlTime {d : ℕ} (hd : 2 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A)
    (P : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℝ) (j : Fin d)
    (hC : 0 < starCutCapacity (interactionMatrix P A) j) :
    ENNReal.ofReal (Real.pi / (2 * Real.sqrt (starCutCapacity (interactionMatrix P A) j))) ≤
      stateToStateControlTime A
        (P.1 * Matrix.diagonal (fun m ↦ (ω m : ℂ) * Complex.I) * P.1ᴴ) := by
  refine starCutLowerBound_le_stateToStateControlTime_of_diag hd hA ?_ ?_ P j hC
  · ext a b; simp [Matrix.diagonal]
  · ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.diagonal]
    · simp [hab, Ne.symm hab]

end StarCutLowerBound

/-! ### Spanning-Tree Upper Bound Hypothesis and Two-Level Sharpness Witness -/

section SpanningTreeUpperBound

/-- **Spanning-tree upper bound hypothesis** for exact state-to-state control time of a
bilinear Schrödinger system (Chambrion, 2026): whenever `1 ≤ d`, `A` is skew-Hermitian,
`P ∈ U(d)` diagonalizes `B = P diag(i ω) Pᴴ` with `ℚ`-linearly independent eigenvalues `ω`,
the state-to-state control time satisfies `τ_SS(A, B) ≤ (π / 2) * mstWeight (Pᴴ A P)`. -/
@[expose] def SpanningTreeTimeUpperBoundHypothesis : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) (_hA : Aᴴ = -A)
    (P : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℝ)
    (_hlin : LinearIndependent ℚ ω),
    stateToStateControlTime A
        (P.1 * Matrix.diagonal (fun j ↦ (ω j : ℂ) * Complex.I) * P.1ᴴ) ≤
      ENNReal.ofReal (Real.pi / 2) * mstWeight (P.1ᴴ * A * P.1)

theorem spanningTreeTimeUpperBoundHypothesis_def :
    SpanningTreeTimeUpperBoundHypothesis =
      (∀ {d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) (_hA : Aᴴ = -A)
        (P : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℝ)
        (_hlin : LinearIndependent ℚ ω),
        stateToStateControlTime A
            (P.1 * Matrix.diagonal (fun j ↦ (ω j : ℂ) * Complex.I) * P.1ᴴ) ≤
          ENNReal.ofReal (Real.pi / 2) * mstWeight (P.1ᴴ * A * P.1)) :=
  rfl

@[simp, grind =]
theorem spanningTreeTimeUpperBoundHypothesis_iff :
    SpanningTreeTimeUpperBoundHypothesis ↔
      (∀ {d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) (_hA : Aᴴ = -A)
        (P : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℝ)
        (_hlin : LinearIndependent ℚ ω),
        stateToStateControlTime A
            (P.1 * Matrix.diagonal (fun j ↦ (ω j : ℂ) * Complex.I) * P.1ᴴ) ≤
          ENNReal.ofReal (Real.pi / 2) * mstWeight (P.1ᴴ * A * P.1)) :=
  Iff.rfl

/-- Concrete `2 × 2` Hadamard unitary matrix `(1 / √2) • !![1, 1; 1, -1]`. -/
@[expose] noncomputable def hadamardMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 1; 1, -1]

/-- The `2 × 2` Hadamard matrix belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
@[expose] noncomputable def hadamardUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨hadamardMatrix, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hinv :
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hadamardMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_mul, one_div,
        Complex.ofReal_inv, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp [hinv, hhalf]
    · simp
    · simp
    · simp [hinv, hhalf]⟩

/-- Skew-Hermitian two-level drift `A = i diag(-1, 1)`. -/
@[expose] def twoLevelDrift : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (-1 : ℂ) else 1)

theorem isSkewHermitian_twoLevelDrift : twoLevelDriftᴴ = -twoLevelDrift := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoLevelDrift]

/-- `ℚ`-linearly independent control frequencies `![1, √2]` for the two-level witness. -/
@[expose] noncomputable def twoLevelFreq : Fin 2 → ℝ := ![1, Real.sqrt 2]

theorem linearIndependent_twoLevelFreq : LinearIndependent ℚ twoLevelFreq := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : (g 0 : ℝ) * 1 + (g 1 : ℝ) * Real.sqrt 2 = 0 := by
    simpa [Fin.sum_univ_two, twoLevelFreq, Algebra.smul_def] using hg
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hrat : Real.sqrt 2 = ((-g 0 / g 1 : ℚ) : ℝ) := by
      have hg1r : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast
      field_simp [hg1r]
      linarith
    exact irrational_sqrt_two.ne_rat (-g 0 / g 1) hrat
  have hg0 : g 0 = 0 := by
    have : (g 0 : ℝ) = 0 := by simpa [hg1] using hsum
    exact Rat.cast_eq_zero.mp this
  fin_cases i <;> assumption

private lemma interactionMatrix_hadamard_twoLevelDrift :
    interactionMatrix hadamardUnitary twoLevelDrift = !![0, -Complex.I; -Complex.I, 0] := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interactionMatrix, hadamardUnitary, hadamardMatrix, twoLevelDrift,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
    · ring_nf; rw [hsq2]; ring

/-- For the two-level Hadamard system, `C_0 = 1`. -/
theorem starCutCapacity_twoLevel :
    starCutCapacity (interactionMatrix hadamardUnitary twoLevelDrift) 0 = 1 := by
  rw [interactionMatrix_hadamard_twoLevelDrift, starCutCapacity,
    Finset.sum_eq_single 1 (fun k _ hk ↦ by fin_cases k <;> simp_all) (by simp)]
  simp

/-- For the two-level Hadamard system, `mstWeight = 1`. -/
theorem mstWeight_twoLevel :
    mstWeight (interactionMatrix hadamardUnitary twoLevelDrift) = 1 := by
  apply le_antisymm
  · refine (mstWeight_le_treeWeight (pathSpanningTree 2 (by norm_num)) _).trans_eq ?_
    classical
    rw [treeWeight_apply]
    have hedge : (pathSpanningTree 2 (by norm_num)).toSimpleGraph.edgeFinset =
        {s((0 : Fin 2), 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet]
        fin_cases a <;> fin_cases b <;>
          simp [pathSpanningTree, pathGraph_adj]
    rw [hedge, Finset.sum_singleton,
      SimpleGraph.sym2Weight_mk_of_symm
        (couplingInvWeight_symm (isSkewHermitian_interactionMatrix hadamardUnitary
          isSkewHermitian_twoLevelDrift)),
      couplingInvWeight, interactionMatrix_hadamard_twoLevelDrift]
    simp
  · refine le_iInf fun T ↦ ?_
    classical
    rw [treeWeight_apply]
    have hcard : T.toSimpleGraph.edgeFinset.card = 1 := by
      have h := T.isTree.card_edgeFinset
      rw [Fintype.card_fin] at h; omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
    rw [he, Finset.sum_singleton]
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : T.toSimpleGraph.Adj a b := mem_edgeFinset.mp (he ▸ Finset.mem_singleton_self _)
      have hne : a ≠ b := hadj.ne
      rw [SimpleGraph.sym2Weight_mk_of_symm
        (couplingInvWeight_symm (isSkewHermitian_interactionMatrix hadamardUnitary
          isSkewHermitian_twoLevelDrift)),
        couplingInvWeight, interactionMatrix_hadamard_twoLevelDrift]
      fin_cases a <;> fin_cases b <;> simp_all

/-- **Concrete two-level sharpness witness (`d = 2`)**: for `A = i diag(-1, 1)`, Hadamard
`P`, and `ω = ![1, √2]`, unconditionally `C_0 = 1`, `mstWeight = 1`,
`(π / 2) * mstWeight < 2 / √C_0`, and `π / 2 ≤ τ_SS(A, B)`; under
`SpanningTreeTimeUpperBoundHypothesis`, `τ_SS(A, B) = π / 2 < 2 / √C_0`, showing that `π / 2`
cannot be enlarged to `2`. -/
theorem witness_twoLevel_sharp :
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      hadamardUnitary.1 *
        Matrix.diagonal (fun j ↦ (twoLevelFreq j : ℂ) * Complex.I) * hadamardUnitary.1ᴴ
    starCutCapacity (interactionMatrix hadamardUnitary twoLevelDrift) 0 = 1 ∧
      mstWeight (interactionMatrix hadamardUnitary twoLevelDrift) = 1 ∧
      ENNReal.ofReal (Real.pi / 2) *
          mstWeight (interactionMatrix hadamardUnitary twoLevelDrift) <
        ENNReal.ofReal
          (2 / Real.sqrt (starCutCapacity (interactionMatrix hadamardUnitary twoLevelDrift) 0)) ∧
      ENNReal.ofReal (Real.pi / 2) ≤ stateToStateControlTime twoLevelDrift B ∧
      (SpanningTreeTimeUpperBoundHypothesis →
        stateToStateControlTime twoLevelDrift B = ENNReal.ofReal (Real.pi / 2) ∧
          stateToStateControlTime twoLevelDrift B <
            ENNReal.ofReal
              (2 / Real.sqrt
                (starCutCapacity (interactionMatrix hadamardUnitary twoLevelDrift) 0))) := by
  intro B
  have hC0 : starCutCapacity (interactionMatrix hadamardUnitary twoLevelDrift) 0 = 1 :=
    starCutCapacity_twoLevel
  have hmst : mstWeight (interactionMatrix hadamardUnitary twoLevelDrift) = 1 :=
    mstWeight_twoLevel
  have hlt_pi2 : ENNReal.ofReal (Real.pi / 2) <
      ENNReal.ofReal
        (2 / Real.sqrt (starCutCapacity (interactionMatrix hadamardUnitary twoLevelDrift) 0)) := by
    rw [hC0, Real.sqrt_one, div_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hlb : ENNReal.ofReal (Real.pi / 2) ≤ stateToStateControlTime twoLevelDrift B := by
    have h := starCutLowerBound_le_stateToStateControlTime (by norm_num : 2 ≤ 2)
      isSkewHermitian_twoLevelDrift hadamardUnitary twoLevelFreq 0 (by rw [hC0]; norm_num)
    rw [hC0, Real.sqrt_one, mul_one] at h
    exact h
  refine ⟨hC0, hmst, by simpa [hmst] using hlt_pi2, hlb, fun hUB ↦ ?_⟩
  have hub : stateToStateControlTime twoLevelDrift B ≤ ENNReal.ofReal (Real.pi / 2) := by
    have h := hUB (by norm_num : 1 ≤ 2) twoLevelDrift isSkewHermitian_twoLevelDrift
      hadamardUnitary twoLevelFreq linearIndependent_twoLevelFreq
    rw [← interactionMatrix_def, hmst, mul_one] at h
    exact h
  have heq : stateToStateControlTime twoLevelDrift B = ENNReal.ofReal (Real.pi / 2) :=
    le_antisymm hub hlb
  exact ⟨heq, heq ▸ hlt_pi2⟩

end SpanningTreeUpperBound

end QuantumControl
