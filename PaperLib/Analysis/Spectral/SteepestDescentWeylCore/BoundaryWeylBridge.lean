module

public import PaperLib.Analysis.Spectral.SteepestDescentWeylCore.CosineWaveParametrix
public import PaperLib.Analysis.Spectral.SteepestDescentWeylCore.HormanderTauberian
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.PDE.Spectrum.Basic
public import TauCeti.Analysis.PDE.Spectrum.Box
public import TauCeti.Analysis.PDE.Spectrum.Sequence
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Boundary Weyl Bridge: Dirichlet and Robin Tauberian Bridge and $d$-Box Weyl Remainder

Reusable bridge linking Euclidean phase-space Weyl constants, variational Dirichlet and Robin
Laplacian eigenbases on Sobolev spaces, the spectral cosine-wave propagator, and the Hörmander–
Levitan Tauberian theorem to obtain sharp $O(\lambda^{(d-1)/2})$ Weyl remainders, together with an
unconditional $d$-dimensional rectangular-box Dirichlet Laplacian Weyl remainder proof for every
$d \ge 1$ under standard Lean axioms.

## Main declarations
- `SpectralWave.weylLeadingConst`, `weylLeadingConst_def`, `weylLeadingConst_eq_gamma`,
  `weylLeadingConst_pos`, `weylLeadingConst_one`, `weylLeadingConst_two`,
  `weylLeadingConst_three`, `volume_ball_div_two_pi_pow_eq_weylLeadingConst`.
- `SpectralWave.dirichlet_eigenvalue_eq_norm_gradient_sq`, `dirichlet_eigenvalue_nonneg`,
  `dirichlet_eigenvalue_tendsto_atTop`, `robin_eigenvalue_eq_energy`,
  `robin_eigenvalue_nonneg`, `robin_eigenvalue_tendsto_atTop`.
- `SpectralWave.dirichlet_cosineWave_trace_eq_mollified`,
  `dirichlet_weyl_remainder_of_cosine_tauberian`, `robin_weyl_remainder_of_cosine_tauberian`.
- `SpectralWave.boxDirichletCountLe`, `boxDirichletCountLe_def`, `boxDirichletCountLe_apply`,
  `volume_real_boxDomain`, `boxDirichletCountLe_le_weyl`, `weyl_sub_le_boxDirichletCountLe`,
  `boxDirichletCountLe_weyl_remainder`, `unitCube2D_boxDirichlet_weyl_remainder_witness`,
  `unitCube3D_boxDirichlet_weyl_remainder_witness`, `dirichlet_eigenbasis_unitCube_witness`.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace Bornology
open scoped InnerProductSpace ENNReal

namespace SpectralWave

noncomputable section

/-! ### Part 1: Weyl Semiclassical Leading Constant -/

section WeylLeadingConst

private lemma volume_euc_pi_set {d : ℕ} (s : Fin d → Set ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ s i} = ∏ i : Fin d, volume (s i) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ s i} = e ⁻¹' Set.univ.pi s := by
    ext x; simp [e]
  rw [hpre, hmp.measure_preimage_equiv, MeasureTheory.volume_pi_pi]

/-- Semiclassical Weyl leading constant $\omega_d / (2\pi)^d$, where $\omega_d$ is the
$d$-dimensional Lebesgue volume of the Euclidean unit ball. -/
def weylLeadingConst (d : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 * Real.pi) ^ d

/-- Unfolding identity for `weylLeadingConst`. -/
theorem weylLeadingConst_def (d : ℕ) :
    weylLeadingConst d =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 * Real.pi) ^ d := by
  simp only [weylLeadingConst]

/-- Gamma-function representation of the Weyl leading constant:
$\omega_d / (2\pi)^d =
  \bigl((4\pi)^{d/2}\,\Gamma(1 + d/2)\bigr)^{-1}$ for all $d \in \mathbb{N}$. -/
theorem weylLeadingConst_eq_gamma (d : ℕ) :
    weylLeadingConst d = 1 / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2)) := by
  rw [weylLeadingConst_def]
  cases d with
  | zero =>
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 =
        {x : EuclideanSpace ℝ (Fin 0) | ∀ i : Fin 0, x i ∈ (Set.univ : Set ℝ)} := by
      ext x; simp [Metric.mem_ball, Subsingleton.elim x 0]
    rw [Measure.real, hball, volume_euc_pi_set]
    simp [Real.Gamma_one]
  | succ m =>
    have hpi : 0 < Real.pi := Real.pi_pos
    have hGamma : 0 < Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) =
        Real.sqrt Real.pi ^ (m + 1) / Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Measure.real, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
        Fintype.card_fin, add_comm (((m + 1 : ℕ) : ℝ) / 2) 1,
        ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hGamma.le)]
    have hpow : (4 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) = (2 * Real.sqrt Real.pi) ^ (m + 1) := by
      rw [show (4 * Real.pi : ℝ) = (2 * Real.sqrt Real.pi) ^ (2 : ℕ) by
            rw [mul_pow, Real.sq_sqrt hpi.le]; ring,
          ← Real.rpow_natCast (2 * Real.sqrt Real.pi) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / 2) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
    have h2pi : (2 * Real.pi) ^ (m + 1) =
        (2 * Real.sqrt Real.pi) ^ (m + 1) * Real.sqrt Real.pi ^ (m + 1) := by
      rw [← mul_pow, mul_assoc, Real.mul_self_sqrt hpi.le]
    rw [hvol, hpow, h2pi]
    have h1 : (2 * Real.sqrt Real.pi) ^ (m + 1) ≠ 0 := by positivity
    have h2 : Real.sqrt Real.pi ^ (m + 1) ≠ 0 := by positivity
    field_simp [h1, h2, hGamma.ne']

/-- The Weyl leading constant is strictly positive in every dimension. -/
theorem weylLeadingConst_pos (d : ℕ) : 0 < weylLeadingConst d := by
  rw [weylLeadingConst_eq_gamma]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hGamma : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- In dimension $1$, the Weyl leading constant equals $1 / \pi$. -/
theorem weylLeadingConst_one : weylLeadingConst 1 = 1 / Real.pi := by
  rw [weylLeadingConst_eq_gamma, Nat.cast_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pi : (4 * Real.pi) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt Real.pi := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hG : Real.Gamma (1 + (1 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [add_comm, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    ring
  rw [h4pi, hG]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  field_simp [hpi.ne']
  linarith

/-- In dimension $2$, the Weyl leading constant equals $1 / (4\pi)$. -/
theorem weylLeadingConst_two : weylLeadingConst 2 = 1 / (4 * Real.pi) := by
  rw [weylLeadingConst_eq_gamma]
  have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have hG2 : Real.Gamma (1 + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [h1, Real.rpow_one, hG2, mul_one]

/-- In dimension $3$, the Weyl leading constant equals $1 / (6\pi^2)$. -/
theorem weylLeadingConst_three : weylLeadingConst 3 = 1 / (6 * Real.pi ^ 2) := by
  rw [weylLeadingConst_def, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Free-space phase-space ball volume identity expressed directly in terms of
`weylLeadingConst d`. -/
theorem volume_ball_div_two_pi_pow_eq_weylLeadingConst {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 ≤ μ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) μ) / (2 * Real.pi) ^ d =
      weylLeadingConst d * μ ^ d := by
  rw [volume_ball_div_two_pi_pow hd hμ, weylLeadingConst_eq_gamma]

end WeylLeadingConst

/-! ### Part 2: Dirichlet and Robin Laplacian Variational Eigenbasis Properties -/

section VariationalEigenbases

private lemma not_bddAbove_of_compact_lift_orthonormal {E H : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : E →L[ℝ] H) (hT : IsCompactOperator T) (basis : HilbertBasis ℕ ℝ H)
    (u : ℕ → E) (hu : ∀ k, T (u k) = basis k) :
    ∀ M : ℝ, ∃ k : ℕ, M < ‖u k‖ := by
  intro M
  by_contra hall
  push Not at hall
  set R : ℝ := max M 0
  have hR : 0 ≤ R := le_max_right M 0
  have hmem : ∀ k, basis k ∈ closure (T '' Metric.closedBall (0 : E) R) := fun k ↦ by
    rw [← hu k]
    exact subset_closure ⟨u k, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hall k).trans (le_max_left M 0), rfl⟩
  have hcomp : IsCompact (closure (T '' Metric.closedBall (0 : E) R)) :=
    (hT : IsCompactOperator (T : E →ₗ[ℝ] H)).isCompact_closure_image_closedBall R
  obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq 1 zero_lt_one
  have hlt : dist (basis (φ N)) (basis (φ (N + 1))) < 1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  have hdist_sq : dist (basis (φ N)) (basis (φ (N + 1))) ^ 2 = 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      basis.orthonormal.1 (φ N), basis.orthonormal.1 (φ (N + 1)),
      basis.orthonormal.2 hne, basis.orthonormal.2 hne.symm]; norm_num
  nlinarith [dist_nonneg (x := basis (φ N)) (y := basis (φ (N + 1)))]

private lemma tendsto_atTop_of_monotone_of_unbounded {ev : ℕ → ℝ} (hmono : Monotone ev)
    (hunb : ∀ M : ℝ, ∃ k : ℕ, M < ev k) : Tendsto ev atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ let ⟨N, hN⟩ := hunb M; ⟨N, fun _ hk ↦ hN.le.trans (hmono hk)⟩

/-- For a Dirichlet Laplacian variational eigenbasis, each eigenvalue equals the squared $L^2$
norm of the eigenfunction gradient. -/
theorem dirichlet_eigenvalue_eq_norm_gradient_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ev : ℕ → ℝ} (u : ℕ → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = basis k)
    (heig : ∀ k (v : TauCeti.W1p0 volume Ω 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
          (u k : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
        ev k * ⟪TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    (k : ℕ) : ev k = ‖TauCeti.W1p.gradient (u k : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  have h := heig k (u k)
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq, hval k,
    real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one] at h
  exact h.symm

/-- Every Dirichlet Laplacian eigenvalue of a variational eigenbasis is nonnegative. -/
theorem dirichlet_eigenvalue_nonneg {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ev : ℕ → ℝ} (u : ℕ → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = basis k)
    (heig : ∀ k (v : TauCeti.W1p0 volume Ω 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
          (u k : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
        ev k * ⟪TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    (k : ℕ) : 0 ≤ ev k := by
  rw [dirichlet_eigenvalue_eq_norm_gradient_sq basis u hval heig k]; exact sq_nonneg _

/-- A monotone Dirichlet Laplacian variational eigenvalue sequence on a bounded open domain
diverges to $+\infty$ via the Rellich–Kondrachov compactness of $H^1_0(\Omega) \hookrightarrow
L^2(\Omega)$. -/
theorem dirichlet_eigenvalue_tendsto_atTop {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ev : ℕ → ℝ} (u : ℕ → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = basis k)
    (heig : ∀ k (v : TauCeti.W1p0 volume Ω 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
          (u k : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
        ev k * ⟪TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    (hmono : Monotone ev) : Tendsto ev atTop atTop := by
  have hcomp := TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := Ω) (p := 2)
    ENNReal.ofNat_ne_top hΩ
  refine tendsto_atTop_of_monotone_of_unbounded hmono fun M ↦ ?_
  obtain ⟨k, hk⟩ := not_bddAbove_of_compact_lift_orthonormal
    (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) hcomp basis u
    (fun k ↦ by rw [TauCeti.W1p0.valueL_apply, hval k]) (Real.sqrt (1 + max M 0))
  have hnorm_sq : ‖u k‖ ^ 2 = 1 + ev k := by
    change ‖(u k : TauCeti.W1p volume Ω 2)‖ ^ 2 = 1 + ev k
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval k,
      basis.orthonormal.1 k, one_pow,
      ← dirichlet_eigenvalue_eq_norm_gradient_sq basis u hval heig k]
  have hsq_gt := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 + max M 0), norm_nonneg (u k)]) hk
  rw [Real.sq_sqrt (by positivity)] at hsq_gt
  exact ⟨k, by linarith [le_max_left M 0]⟩

/-- For a Robin Laplacian variational eigenbasis with boundary quadratic form `B`, each
eigenvalue equals $\|\nabla u_k\|_{L^2}^2 + B(u_k, u_k)$. -/
theorem robin_eigenvalue_eq_energy {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (B : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ev : ℕ → ℝ} (u : ℕ → TauCeti.W1p volume Ω 2)
    (hval : ∀ k, TauCeti.W1p.value (u k) = basis k)
    (heig : ∀ k (v : TauCeti.W1p volume Ω 2),
      ⟪TauCeti.W1p.gradient (u k), TauCeti.W1p.gradient v⟫_ℝ + B (u k) v =
        ev k * ⟪TauCeti.W1p.value (u k), TauCeti.W1p.value v⟫_ℝ)
    (k : ℕ) : ev k = ‖TauCeti.W1p.gradient (u k)‖ ^ 2 + B (u k) (u k) := by
  have h := heig k (u k)
  rw [real_inner_self_eq_norm_sq, hval k, real_inner_self_eq_norm_sq,
    basis.orthonormal.1 k, one_pow, mul_one] at h
  exact h.symm

/-- Every Robin Laplacian eigenvalue with nonnegative boundary quadratic form is nonnegative. -/
theorem robin_eigenvalue_nonneg {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (B : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ)
    (hB_nonneg : ∀ w, 0 ≤ B w w)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ev : ℕ → ℝ} (u : ℕ → TauCeti.W1p volume Ω 2)
    (hval : ∀ k, TauCeti.W1p.value (u k) = basis k)
    (heig : ∀ k (v : TauCeti.W1p volume Ω 2),
      ⟪TauCeti.W1p.gradient (u k), TauCeti.W1p.gradient v⟫_ℝ + B (u k) v =
        ev k * ⟪TauCeti.W1p.value (u k), TauCeti.W1p.value v⟫_ℝ)
    (k : ℕ) : 0 ≤ ev k := by
  rw [robin_eigenvalue_eq_energy B basis u hval heig k]
  exact add_nonneg (sq_nonneg _) (hB_nonneg (u k))

/-- A monotone Robin Laplacian variational eigenvalue sequence diverges to $+\infty$ whenever the
Sobolev embedding $H^1(\Omega) \hookrightarrow L^2(\Omega)$ is compact and the boundary form
is nonnegative. -/
theorem robin_eigenvalue_tendsto_atTop {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (B : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ)
    (hB_nonneg : ∀ w, 0 ≤ B w w)
    (hcomp : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ev : ℕ → ℝ} (u : ℕ → TauCeti.W1p volume Ω 2)
    (hval : ∀ k, TauCeti.W1p.value (u k) = basis k)
    (heig : ∀ k (v : TauCeti.W1p volume Ω 2),
      ⟪TauCeti.W1p.gradient (u k), TauCeti.W1p.gradient v⟫_ℝ + B (u k) v =
        ev k * ⟪TauCeti.W1p.value (u k), TauCeti.W1p.value v⟫_ℝ)
    (hmono : Monotone ev) : Tendsto ev atTop atTop := by
  refine tendsto_atTop_of_monotone_of_unbounded hmono fun M ↦ ?_
  obtain ⟨k, hk⟩ := not_bddAbove_of_compact_lift_orthonormal
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) hcomp basis u
    (fun k ↦ by rw [TauCeti.W1p.valueL_apply, hval k]) (Real.sqrt (1 + max M 0))
  have hnorm_le : ‖u k‖ ^ 2 ≤ 1 + ev k := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval k,
      basis.orthonormal.1 k, one_pow, robin_eigenvalue_eq_energy B basis u hval heig k]
    linarith [hB_nonneg (u k)]
  have hsq_gt := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 + max M 0), norm_nonneg (u k)]) hk
  rw [Real.sq_sqrt (by positivity)] at hsq_gt
  exact ⟨k, by linarith [le_max_left M 0]⟩

end VariationalEigenbases

/-! ### Part 3: Cosine-Wave Parametrix to Sharp $O(\lambda^{(d-1)/2})$ Weyl Remainder Bridge -/

section CosineTauberianBridge

/-- Exact finite-time trace bridge equating the mollified spectral sum to the bandlimited cosine
transform of the truncated trace of `spectralCosWave`. -/
theorem dirichlet_cosineWave_trace_eq_mollified {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {R : ℝ} (hR : 0 < R) (M : ℕ) (μ : ℝ) :
    (1 / 2 : ℝ) * ∑ k ∈ Finset.range M,
        (MeasureTheory.hormanderMollifierScale R (μ - Real.sqrt (ev k)) +
          MeasureTheory.hormanderMollifierScale R (μ + Real.sqrt (ev k))) =
      ∫ t in (-R : ℝ)..R, ‖MeasureTheory.hormanderSymbol (t / R)‖ ^ 2 *
        Real.cos (2 * Real.pi * t * μ) *
        (∑ k ∈ Finset.range M,
          ⟪basis k, spectralCosWave basis ev (2 * Real.pi * t) (basis k)⟫_ℝ) := by
  rw [MeasureTheory.sum_hormanderMollifierScale_eq_cosine_trace hR M
    (fun k ↦ Real.sqrt (ev k)) μ]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [spectralCosWave_basis, inner_smul_right, real_inner_self_eq_norm_sq,
    basis.orthonormal.1 k, one_pow, mul_one, max_eq_left (hev k)]

/-- Sharp $O(\lambda^{(d-1)/2})$ Weyl remainder for a Dirichlet Laplacian variational eigenbasis
on a bounded open domain $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) from the Hörmander–Levitan
cluster bound and mollified Weyl asymptotic. -/
theorem dirichlet_weyl_remainder_of_cosine_tauberian
    {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ev : ℕ → ℝ} (u : ℕ → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = basis k)
    (heig : ∀ k (v : TauCeti.W1p0 volume Ω 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
          (u k : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
        ev k * ⟪TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    (hmono : Monotone ev) {R C₀ C₁ : ℝ} (hR : 0 < R)
    (hcluster : ∀ μ ≥ 0,
      Summable (fun k ↦ MeasureTheory.hormanderMollifierScale R (μ - Real.sqrt (ev k))) ∧
      ∑' k, MeasureTheory.hormanderMollifierScale R (μ - Real.sqrt (ev k)) ≤
        C₀ * (1 + μ) ^ (d - 1))
    (hasymp : ∀ μ ≥ 0,
      |(∫ s : ℝ, MeasureTheory.hormanderMollifierScale R s *
          (MeasureTheory.spectralCountLe (fun k ↦ Real.sqrt (ev k)) (μ - s) : ℝ)) -
        weylLeadingConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * μ ^ d| ≤
        C₁ * (1 + μ) ^ (d - 1)) :
    (fun lam : ℝ ↦ (MeasureTheory.spectralCountLe ev lam : ℝ) -
        weylLeadingConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          lam ^ ((d : ℝ) / 2)) =O[atTop]
      (fun lam : ℝ ↦ lam ^ (((d : ℝ) - 1) / 2)) :=
  MeasureTheory.eigenvalueCountingLe_weyl_remainder_of_cosine_tauberian hd hR
    (dirichlet_eigenvalue_nonneg basis u hval heig)
    (dirichlet_eigenvalue_tendsto_atTop hΩ basis u hval heig hmono)
    hcluster hasymp

/-- Sharp $O(\lambda^{(d-1)/2})$ Weyl remainder for a Robin Laplacian variational eigenbasis
with nonnegative boundary quadratic form `B` and compact Sobolev embedding
$H^1(\Omega) \hookrightarrow L^2(\Omega)$. -/
theorem robin_weyl_remainder_of_cosine_tauberian
    {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (B : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ)
    (hB_nonneg : ∀ w, 0 ≤ B w w)
    (hcomp : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ev : ℕ → ℝ} (u : ℕ → TauCeti.W1p volume Ω 2)
    (hval : ∀ k, TauCeti.W1p.value (u k) = basis k)
    (heig : ∀ k (v : TauCeti.W1p volume Ω 2),
      ⟪TauCeti.W1p.gradient (u k), TauCeti.W1p.gradient v⟫_ℝ + B (u k) v =
        ev k * ⟪TauCeti.W1p.value (u k), TauCeti.W1p.value v⟫_ℝ)
    (hmono : Monotone ev) {R C₀ C₁ : ℝ} (hR : 0 < R)
    (hcluster : ∀ μ ≥ 0,
      Summable (fun k ↦ MeasureTheory.hormanderMollifierScale R (μ - Real.sqrt (ev k))) ∧
      ∑' k, MeasureTheory.hormanderMollifierScale R (μ - Real.sqrt (ev k)) ≤
        C₀ * (1 + μ) ^ (d - 1))
    (hasymp : ∀ μ ≥ 0,
      |(∫ s : ℝ, MeasureTheory.hormanderMollifierScale R s *
          (MeasureTheory.spectralCountLe (fun k ↦ Real.sqrt (ev k)) (μ - s) : ℝ)) -
        weylLeadingConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * μ ^ d| ≤
        C₁ * (1 + μ) ^ (d - 1)) :
    (fun lam : ℝ ↦ (MeasureTheory.spectralCountLe ev lam : ℝ) -
        weylLeadingConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          lam ^ ((d : ℝ) / 2)) =O[atTop]
      (fun lam : ℝ ↦ lam ^ (((d : ℝ) - 1) / 2)) :=
  MeasureTheory.eigenvalueCountingLe_weyl_remainder_of_cosine_tauberian hd hR
    (robin_eigenvalue_nonneg B hB_nonneg basis u hval heig)
    (robin_eigenvalue_tendsto_atTop B hB_nonneg hcomp basis u hval heig hmono)
    hcluster hasymp

end CosineTauberianBridge

/-! ### Part 4: Unconditional Multi-Dimensional $d$-Box Dirichlet Weyl Remainder -/

section BoxDirichletWeyl

/-- Exact Dirichlet eigenvalue counting function of the rectangular box $\prod_{i=1}^d (0, L_i)$,
counting positive integer lattice modes $k \in \mathbb{N}_+^d$ with
$\sum_i (k_i \pi / L_i)^2 \le \lambda$. -/
def boxDirichletCountLe {d : ℕ} (L : Fin d → ℝ) (lam : ℝ) : ℕ :=
  ({k : Fin d → ℕ | (∀ i, 0 < k i) ∧
    ∑ i : Fin d, ((k i : ℝ) * Real.pi / L i) ^ 2 ≤ lam}).ncard

/-- Unfolding identity for `boxDirichletCountLe`. -/
theorem boxDirichletCountLe_def {d : ℕ} :
    (boxDirichletCountLe (d := d)) = fun L lam ↦
      ({k : Fin d → ℕ | (∀ i, 0 < k i) ∧
        ∑ i : Fin d, ((k i : ℝ) * Real.pi / L i) ^ 2 ≤ lam}).ncard := by
  ext L lam; simp only [boxDirichletCountLe]

/-- Pointwise evaluation of `boxDirichletCountLe`. -/
@[simp, grind =] theorem boxDirichletCountLe_apply {d : ℕ} (L : Fin d → ℝ) (lam : ℝ) :
    boxDirichletCountLe L lam =
      ({k : Fin d → ℕ | (∀ i, 0 < k i) ∧
        ∑ i : Fin d, ((k i : ℝ) * Real.pi / L i) ^ 2 ≤ lam}).ncard := by
  simp only [boxDirichletCountLe]

/-- The Lebesgue volume of the rectangular box `TauCeti.PDE.boxDomain a b` with $a_i \le b_i$ is
$\prod_{i} (b_i - a_i)$. -/
theorem volume_real_boxDomain {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume.real (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) =
      ∏ i : Fin d, (b i - a i) := by
  have hset : (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ioo (a i) (b i)} := by
    ext x; exact TauCeti.PDE.mem_boxDomain
  rw [Measure.real, hset, volume_euc_pi_set]
  simp_rw [Real.volume_Ioo]
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))

private lemma volume_real_boxDomain_zero {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 ≤ L i) :
    volume.real (TauCeti.PDE.boxDomain (0 : Fin d → ℝ) L : Set (EuclideanSpace ℝ (Fin d))) =
      ∏ i : Fin d, L i := by
  simpa only [Pi.zero_apply, sub_zero] using
    volume_real_boxDomain (a := (0 : Fin d → ℝ)) (b := L) hL

private lemma volume_coord_zero {d : ℕ} (i : Fin d) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = 0} = 0 := by
  let s : Fin d → Set ℝ := fun j ↦ if j = i then {0} else Set.univ
  have hsub : {x : EuclideanSpace ℝ (Fin d) | x i = 0} = {x | ∀ j, x j ∈ s j} := by
    ext x; simp only [mem_ofPred_eq, s]; constructor
    · intro hx j; split_ifs with h
      · subst h; exact hx
      · trivial
    · intro h; simpa using h i
  rw [hsub, volume_euc_pi_set]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [s])

private def signFlipEquiv {d : ℕ} (σ : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i ↦ if σ i then x i else -(x i))
  invFun x := WithLp.toLp 2 (fun i ↦ if σ i then x i else -(x i))
  left_inv x := by
    ext i
    change (if σ i then (if σ i then x i else -(x i)) else -(if σ i then x i else -(x i))) = x i
    split_ifs <;> simp
  right_inv x := by
    ext i
    change (if σ i then (if σ i then x i else -(x i)) else -(if σ i then x i else -(x i))) = x i
    split_ifs <;> simp
  map_add' x y := by
    ext i
    change (if σ i then x i + y i else -(x i + y i)) =
      (if σ i then x i else -(x i)) + (if σ i then y i else -(y i))
    split_ifs <;> ring
  map_smul' r x := by
    ext i
    change (if σ i then r * x i else -(r * x i)) = r * (if σ i then x i else -(x i))
    split_ifs <;> ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    change ‖if σ i then x i else -(x i)‖ ^ 2 = ‖x i‖ ^ 2
    split_ifs <;> simp

private lemma volume_posOrthant_inter_ball {d : ℕ} (r : ℝ) :
    volume.real ({x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < x i} ∩ Metric.ball 0 r) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) / 2 ^ d := by
  let P : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, 0 < x i}
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r
  let Q : (Fin d → Bool) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun σ ↦ {x | ∀ i, if σ i then 0 < x i else x i < 0} ∩ B
  have hQ_meas : ∀ σ, MeasurableSet (Q σ) := fun σ ↦ by
    have h1 : {x : EuclideanSpace ℝ (Fin d) | ∀ i, if σ i then 0 < x i else x i < 0} =
        ⋂ i : Fin d, if σ i then {x | 0 < x i} else {x | x i < 0} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter]; refine forall_congr' fun i ↦ ?_
      split_ifs <;> rfl
    rw [show Q σ = _ ∩ B from rfl, h1]
    refine (MeasurableSet.iInter fun i ↦ ?_).inter Metric.isOpen_ball.measurableSet
    split_ifs
    · exact (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).measurableSet
    · exact (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const).measurableSet
  have hQ_disj : Pairwise (Function.onFun Disjoint Q) := by
    intro σ τ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hxσ hxτ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have h1 := hxσ.1 i; have h2 := hxτ.1 i
    cases hσ : σ i <;> cases hτ : τ i <;> simp_all <;> linarith
  have hQ_vol : ∀ σ, volume (Q σ) = volume (P ∩ B) := fun σ ↦ by
    have hpre : signFlipEquiv σ ⁻¹' (P ∩ B) = Q σ := by
      ext x
      simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, dist_zero_right,
        LinearIsometryEquiv.norm_map, P, B, Q, mem_ofPred_eq]
      refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
      change (0 < if σ i then x i else -(x i)) ↔ (if σ i then 0 < x i else x i < 0)
      split_ifs <;> constructor <;> intro h <;> linarith
    have hPB_meas : MeasurableSet (P ∩ B) := by
      simpa [Q, P] using hQ_meas (fun _ ↦ true)
    rw [← hpre, (signFlipEquiv σ).measurePreserving.measure_preimage hPB_meas.nullMeasurableSet]
  have hdiff_zero : volume (B \ ⋃ σ, Q σ) = 0 := by
    refine measure_mono_null (t := ⋃ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i = 0}) ?_ ?_
    · intro x hx
      by_contra hnz
      simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnz
      refine hx.2 (mem_iUnion.mpr ⟨fun i ↦ decide (0 < x i), fun i ↦ ?_, hx.1⟩)
      by_cases hp : 0 < x i
      · simp [hp]
      · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.mp hp) (hnz i)
    · exact measure_iUnion_null fun i ↦ volume_coord_zero i
  have hvol_B : volume B = ∑ σ : Fin d → Bool, volume (Q σ) := by
    calc volume B = volume (⋃ σ, Q σ) :=
          (measure_eq_measure_of_null_sdiff (iUnion_subset fun _ ↦ inter_subset_right)
            hdiff_zero).symm
      _ = ∑' σ : Fin d → Bool, volume (Q σ) := measure_iUnion hQ_disj hQ_meas
      _ = ∑ σ : Fin d → Bool, volume (Q σ) := tsum_fintype _
  have hvol_eq : volume B = (2 ^ d : ENNReal) * volume (P ∩ B) := by
    rw [hvol_B]; simp_rw [hQ_vol]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Measure.real, Measure.real, hvol_eq, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h2]
  rfl

private lemma finite_boxLattice {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (lam : ℝ) :
    ({k : Fin d → ℕ | (∀ i, 0 < k i) ∧
      ∑ i : Fin d, ((k i : ℝ) * Real.pi / L i) ^ 2 ≤ lam}).Finite := by
  let N : Fin d → ℕ := fun i ↦ Nat.floor (Real.sqrt (max lam 0) * L i / Real.pi)
  refine (Set.Finite.pi fun i ↦ Set.finite_Iic (N i)).subset fun k hk i _ ↦ ?_
  simp only [mem_Iic, N]
  have hLi := hL i
  have hsq : ((k i : ℝ) * Real.pi / L i) ^ 2 ≤ max lam 0 :=
    (Finset.single_le_sum (f := fun j ↦ ((k j : ℝ) * Real.pi / L j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hk.2.trans (le_max_left lam 0))
  have h1 : (k i : ℝ) * Real.pi / L i ≤ Real.sqrt (max lam 0) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (k i : ℝ) * Real.pi / L i)]
    exact Real.sqrt_le_sqrt hsq
  have h2 : (k i : ℝ) ≤ Real.sqrt (max lam 0) * L i / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    have h3 := (div_le_iff₀ hLi).mp h1
    linarith
  exact Nat.le_floor h2

private lemma prod_step_mul_box_eq_pi_pow {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    (∏ i : Fin d, Real.pi / L i) * (∏ i : Fin d, L i) = Real.pi ^ d := by
  rw [← Finset.prod_mul_distrib]
  have hpt : ∀ i : Fin d, Real.pi / L i * L i = Real.pi := fun i ↦ div_mul_cancel₀ _ (hL i).ne'
  simp [hpt]

private lemma box_weyl_mul_step {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {r : ℝ} (hr : 0 ≤ r) :
    (weylLeadingConst d *
        volume.real (TauCeti.PDE.boxDomain (0 : Fin d → ℝ) L : Set (EuclideanSpace ℝ (Fin d))) *
        r ^ d) * (∏ i : Fin d, Real.pi / L i) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) / 2 ^ d := by
  rw [volume_real_boxDomain_zero (fun i ↦ (hL i).le), mul_right_comm (weylLeadingConst d),
    ← volume_ball_div_two_pi_pow_eq_weylLeadingConst hd hr, mul_assoc,
    mul_comm (∏ i : Fin d, L i), prod_step_mul_box_eq_pi_pow hL, mul_pow]
  have hpi : Real.pi ^ d ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [hpi, h2]

/-- Unconditional Pólya upper bound for the $d$-dimensional rectangular box Dirichlet counting
function: $N_{\mathrm{box}}(\lambda) \le \omega_d (2\pi)^{-d}\,\mathrm{vol}(B)\,\lambda^{d/2}$
for all $d \ge 1$, $L_i > 0$, and $\lambda \ge 0$. -/
theorem boxDirichletCountLe_le_weyl {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) {lam : ℝ} (hlam : 0 ≤ lam) :
    (boxDirichletCountLe L lam : ℝ) ≤
      weylLeadingConst d *
        volume.real (TauCeti.PDE.boxDomain (0 : Fin d → ℝ) L : Set (EuclideanSpace ℝ (Fin d))) *
        lam ^ ((d : ℝ) / 2) := by
  let step : Fin d → ℝ := fun i ↦ Real.pi / L i
  have hstep : ∀ i, 0 < step i := fun i ↦ div_pos Real.pi_pos (hL i)
  let S : Set (Fin d → ℕ) :=
    {k | (∀ i, 0 < k i) ∧ ∑ i : Fin d, ((k i : ℝ) * Real.pi / L i) ^ 2 ≤ lam}
  have hS_fin : S.Finite := finite_boxLattice hL lam
  let cell : (Fin d → ℕ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ {x | ∀ i, x i ∈ Ioo (((k i : ℝ) - 1) * step i) ((k i : ℝ) * step i)}
  have hcell_meas : ∀ k, MeasurableSet (cell k) := fun k ↦ by
    have h : cell k = ⋂ i : Fin d,
        {x : EuclideanSpace ℝ (Fin d) | ((k i : ℝ) - 1) * step i < x i} ∩
        {x : EuclideanSpace ℝ (Fin d) | x i < (k i : ℝ) * step i} := by
      ext x; simp [cell, mem_Ioo]
    rw [h]
    exact MeasurableSet.iInter fun i ↦
      (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).measurableSet.inter
        (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const).measurableSet
  have hcell_vol : ∀ k, volume (cell k) = ENNReal.ofReal (∏ i : Fin d, step i) := fun k ↦ by
    rw [volume_euc_pi_set]
    simp_rw [Real.volume_Ioo, show ∀ i, (k i : ℝ) * step i - ((k i : ℝ) - 1) * step i = step i
      from fun i ↦ by ring]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hstep i).le]
  have hcell_disj : Pairwise (Function.onFun Disjoint cell) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, hi⟩ : ∃ i, k₁ i ≠ k₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast (show k₁ i + 1 ≤ k₂ i from hlt)
      have h1 := (hx₁ i).2; have h2 := (hx₂ i).1; nlinarith [hstep i]
    · have : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast (show k₂ i + 1 ≤ k₁ i from hgt)
      have h1 := (hx₂ i).2; have h2 := (hx₁ i).1; nlinarith [hstep i]
  have hsub : (⋃ k ∈ hS_fin.toFinset, cell k) ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < x i} ∩ Metric.ball 0 (Real.sqrt lam) := by
    intro x hx
    simp only [mem_iUnion, Set.Finite.mem_toFinset] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hk1 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk.1 i
      exact lt_of_le_of_lt (mul_nonneg (by linarith) (hstep i).le) (hxk i).1
    · rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) ?_
      have hpt : ∀ i : Fin d, ‖x i‖ ^ 2 < ((k i : ℝ) * Real.pi / L i) ^ 2 := fun i ↦ by
        have hk1 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk.1 i
        have hpos : 0 < x i :=
          lt_of_le_of_lt (mul_nonneg (by linarith) (hstep i).le) (hxk i).1
        have hLi := hL i
        rw [Real.norm_eq_abs, abs_of_pos hpos, mul_div_assoc]
        exact (sq_lt_sq₀ hpos.le (by positivity)).mpr (hxk i).2
      exact lt_of_lt_of_le
        (Finset.sum_lt_sum (fun i _ ↦ (hpt i).le) ⟨⟨0, hd⟩, Finset.mem_univ _, hpt ⟨0, hd⟩⟩) hk.2
  have hmeas_le : (hS_fin.toFinset.card : ℝ) * (∏ i : Fin d, step i) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt lam)) / 2 ^ d := by
    rw [← volume_posOrthant_inter_ball]
    have hvol_union : volume (⋃ k ∈ hS_fin.toFinset, cell k) =
        (hS_fin.toFinset.card : ENNReal) * ENNReal.ofReal (∏ i : Fin d, step i) := by
      rw [measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hcell_disj hne) (fun k _ ↦ hcell_meas k)]
      simp_rw [hcell_vol]; rw [Finset.sum_const, nsmul_eq_mul]
    have hfin_ball : volume ({x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < x i} ∩
        Metric.ball 0 (Real.sqrt lam)) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hle := ENNReal.toReal_mono hfin_ball (measure_mono hsub)
    rw [hvol_union, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (hstep i).le)] at hle
    exact hle
  have hsqrt_pow : Real.sqrt lam ^ d = lam ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam, one_div, inv_mul_eq_div]
  rw [boxDirichletCountLe_apply, Set.ncard_eq_toFinset_card S hS_fin, ← hsqrt_pow]
  refine le_of_mul_le_mul_right ?_ (Finset.prod_pos (s := Finset.univ) fun i _ ↦ hstep i)
  rwa [box_weyl_mul_step hd hL (Real.sqrt_nonneg lam)]

/-- Unconditional lattice-covering lower bound for the $d$-dimensional rectangular box Dirichlet
counting function for all $d \ge 1$, $L_i > 0$, and $\lambda \ge 0$. -/
theorem weyl_sub_le_boxDirichletCountLe {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) {lam : ℝ} (hlam : 0 ≤ lam) :
    weylLeadingConst d *
        volume.real (TauCeti.PDE.boxDomain (0 : Fin d → ℝ) L : Set (EuclideanSpace ℝ (Fin d))) *
        (max 0 (Real.sqrt lam - Real.sqrt (∑ i : Fin d, (Real.pi / L i) ^ 2))) ^ d ≤
      (boxDirichletCountLe L lam : ℝ) := by
  let step : Fin d → ℝ := fun i ↦ Real.pi / L i
  have hstep : ∀ i, 0 < step i := fun i ↦ div_pos Real.pi_pos (hL i)
  let δ : ℝ := Real.sqrt (∑ i : Fin d, step i ^ 2)
  let r : ℝ := max 0 (Real.sqrt lam - δ)
  have hr : 0 ≤ r := le_max_left _ _
  by_cases hδ : Real.sqrt lam ≤ δ
  · have hr0 : r = 0 := max_eq_left (sub_nonpos.mpr hδ)
    have hpow0 : r ^ d = 0 := by rw [hr0, zero_pow (by omega)]
    rw [show max 0 (Real.sqrt lam - Real.sqrt (∑ i : Fin d, (Real.pi / L i) ^ 2)) = r from rfl,
      hpow0, mul_zero]
    exact Nat.cast_nonneg _
  · push Not at hδ
    have hr_eq : r = Real.sqrt lam - δ := max_eq_right (sub_nonneg.mpr hδ.le)
    let S : Set (Fin d → ℕ) :=
      {k | (∀ i, 0 < k i) ∧ ∑ i : Fin d, ((k i : ℝ) * Real.pi / L i) ^ 2 ≤ lam}
    have hS_fin : S.Finite := finite_boxLattice hL lam
    let cell : (Fin d → ℕ) → Set (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ {x | ∀ i, x i ∈ Ico (((k i : ℝ) - 1) * step i) ((k i : ℝ) * step i)}
    have hcell_vol : ∀ k, volume (cell k) = ENNReal.ofReal (∏ i : Fin d, step i) := fun k ↦ by
      rw [volume_euc_pi_set]
      simp_rw [Real.volume_Ico, show ∀ i, (k i : ℝ) * step i - ((k i : ℝ) - 1) * step i = step i
        from fun i ↦ by ring]
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hstep i).le]
    have hcover : {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < x i} ∩ Metric.ball 0 r ⊆
        ⋃ k ∈ hS_fin.toFinset, cell k := by
      intro x hx
      let k : Fin d → ℕ := fun i ↦ Nat.floor (x i / step i) + 1
      have hxk : x ∈ cell k := fun i ↦ by
        have hpos : 0 < x i / step i := div_pos (hx.1 i) (hstep i)
        simp only [mem_Ico, k, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        exact ⟨(le_div_iff₀ (hstep i)).mp (Nat.floor_le hpos.le),
          (div_lt_iff₀ (hstep i)).mp (Nat.lt_floor_add_one _)⟩
      have hk_mem : k ∈ S := by
        refine ⟨fun _ ↦ Nat.succ_pos _, ?_⟩
        let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (k i : ℝ) * step i
        let w : EuclideanSpace ℝ (Fin d) := v - x
        have hw_le : ‖w‖ ≤ δ := by
          rw [EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          have hpos : 0 < x i / step i := div_pos (hx.1 i) (hstep i)
          have hlo : 0 < w i := by
            change 0 < (k i : ℝ) * step i - x i
            linarith [(hxk i).2]
          have hhi : w i ≤ step i := by
            change (k i : ℝ) * step i - x i ≤ step i
            have hfl : (Nat.floor (x i / step i) : ℝ) * step i ≤ x i :=
              (le_div_iff₀ (hstep i)).mp (Nat.floor_le hpos.le)
            simp only [k, Nat.cast_add, Nat.cast_one]; linarith
          rw [Real.norm_eq_abs, abs_of_pos hlo]
          exact (sq_le_sq₀ hlo.le (hstep i).le).mpr hhi
        have hv_lt : ‖v‖ < Real.sqrt lam := by
          have hx_lt : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
          have htri : ‖v‖ ≤ ‖x‖ + ‖w‖ := by simpa [w, add_sub_cancel] using norm_add_le x w
          linarith
        have hv_sq : ‖v‖ ^ 2 ≤ lam := by
          have hsq := (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg lam)).mpr hv_lt.le
          rwa [Real.sq_sqrt hlam] at hsq
        have hv_sum : ∑ i : Fin d, ((k i : ℝ) * Real.pi / L i) ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ((k i : ℝ) * Real.pi / L i) ^ 2 = ‖(k i : ℝ) * step i‖ ^ 2
          rw [Real.norm_eq_abs, sq_abs, mul_div_assoc]
        linarith
      exact mem_iUnion₂.mpr ⟨k, hS_fin.mem_toFinset.mpr hk_mem, hxk⟩
    have hmeas_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) / 2 ^ d ≤
        (hS_fin.toFinset.card : ℝ) * (∏ i : Fin d, step i) := by
      rw [← volume_posOrthant_inter_ball]
      have hsum_le : volume ({x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < x i} ∩ Metric.ball 0 r) ≤
          (hS_fin.toFinset.card : ENNReal) * ENNReal.ofReal (∏ i : Fin d, step i) :=
        (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans_eq (by
          simp_rw [hcell_vol]; rw [Finset.sum_const, nsmul_eq_mul]))
      have hne_top : (hS_fin.toFinset.card : ENNReal) * ENNReal.ofReal (∏ i : Fin d, step i) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
      have hle := ENNReal.toReal_mono hne_top hsum_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (hstep i).le)] at hle
      exact hle
    rw [boxDirichletCountLe_apply, Set.ncard_eq_toFinset_card S hS_fin,
      show max 0 (Real.sqrt lam - Real.sqrt (∑ i : Fin d, (Real.pi / L i) ^ 2)) = r from rfl]
    refine le_of_mul_le_mul_right ?_ (Finset.prod_pos (s := Finset.univ) fun i _ ↦ hstep i)
    rwa [box_weyl_mul_step hd hL hr]

private lemma pow_sub_pow_le {a b : ℝ} {d : ℕ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ d - b ^ d ≤ (d : ℝ) * (a - b) * a ^ (d - 1) := by
  cases d with
  | zero => simp
  | succ m =>
    rw [← geom_sum₂_mul a b (m + 1), Nat.add_sub_cancel]
    have hsum : ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m - i) ≤
        ((m + 1 : ℕ) : ℝ) * a ^ m := by
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba (m - i))
        (pow_nonneg (hb.trans hba) i)).trans_eq (by rw [← pow_add, Nat.add_sub_of_le him])
    linarith [mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hba)]

/-- Unconditional sharp $O(\lambda^{(d-1)/2})$ Weyl remainder for the Dirichlet Laplacian on
any $d$-dimensional rectangular box $\prod_{i=1}^d (0, L_i)$ ($d \ge 1$, $L_i > 0$). -/
theorem boxDirichletCountLe_weyl_remainder {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) :
    (fun lam : ℝ ↦ (boxDirichletCountLe L lam : ℝ) -
        weylLeadingConst d *
          volume.real (TauCeti.PDE.boxDomain (0 : Fin d → ℝ) L : Set (EuclideanSpace ℝ (Fin d))) *
          lam ^ ((d : ℝ) / 2)) =O[atTop]
      (fun lam : ℝ ↦ lam ^ (((d : ℝ) - 1) / 2)) := by
  let δ : ℝ := Real.sqrt (∑ i : Fin d, (Real.pi / L i) ^ 2)
  let V : ℝ :=
    volume.real (TauCeti.PDE.boxDomain (0 : Fin d → ℝ) L : Set (EuclideanSpace ℝ (Fin d)))
  have hW_nonneg : 0 ≤ weylLeadingConst d * V :=
    mul_nonneg (weylLeadingConst_pos d).le ENNReal.toReal_nonneg
  rw [Asymptotics.isBigO_iff]
  refine ⟨weylLeadingConst d * V * (d : ℝ) * δ,
    eventually_atTop.mpr ⟨max 1 (δ ^ 2), fun lam hlam ↦ ?_⟩⟩
  have hlam0 : 0 ≤ lam := le_trans zero_le_one ((le_max_left _ _).trans hlam)
  have hδ_le : δ ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le ((le_max_right 1 (δ ^ 2)).trans hlam)
  have hup := boxDirichletCountLe_le_weyl hd hL hlam0
  have hlo := weyl_sub_le_boxDirichletCountLe hd hL hlam0
  rw [show max 0 (Real.sqrt lam - Real.sqrt (∑ i : Fin d, (Real.pi / L i) ^ 2)) =
    Real.sqrt lam - δ from max_eq_right (sub_nonneg.mpr hδ_le)] at hlo
  have hsqrt_pow : Real.sqrt lam ^ d = lam ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam0, one_div, inv_mul_eq_div]
  have hsqrt_pred : Real.sqrt lam ^ (d - 1) = lam ^ (((d : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam0, Nat.cast_sub hd,
      Nat.cast_one, one_div, inv_mul_eq_div]
  have hdiff := pow_sub_pow_le (a := Real.sqrt lam) (b := Real.sqrt lam - δ) (d := d)
    (sub_nonneg.mpr hδ_le) (by linarith [Real.sqrt_nonneg (∑ i : Fin d, (Real.pi / L i) ^ 2)])
  rw [sub_sub_cancel, hsqrt_pred] at hdiff
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hlam0 _), abs_le]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hdiff hW_nonneg
    dsimp only [V] at hlo hmul ⊢; rw [← hsqrt_pow]; linarith
  · have hnonneg : 0 ≤ weylLeadingConst d * V * (d : ℝ) * δ * lam ^ (((d : ℝ) - 1) / 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hW_nonneg (Nat.cast_nonneg d)) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hlam0 _)
    dsimp only [V] at hup hnonneg ⊢; linarith

/-- Non-degenerate 2D unit-square witness for `boxDirichletCountLe_weyl_remainder`. -/
theorem unitCube2D_boxDirichlet_weyl_remainder_witness :
    let L : Fin 2 → ℝ := fun _ ↦ 1
    volume.real (TauCeti.PDE.boxDomain (0 : Fin 2 → ℝ) L : Set (EuclideanSpace ℝ (Fin 2))) = 1 ∧
      weylLeadingConst 2 = 1 / (4 * Real.pi) ∧
      (fun lam : ℝ ↦ (boxDirichletCountLe L lam : ℝ) -
          weylLeadingConst 2 *
            volume.real (TauCeti.PDE.boxDomain (0 : Fin 2 → ℝ) L :
              Set (EuclideanSpace ℝ (Fin 2))) *
            lam ^ ((2 : ℝ) / 2)) =O[atTop]
        (fun lam : ℝ ↦ lam ^ (((2 : ℝ) - 1) / 2)) := by
  intro L
  refine ⟨?_, weylLeadingConst_two, ?_⟩
  · simpa [L] using volume_real_boxDomain (a := (0 : Fin 2 → ℝ)) (b := L) (fun _ ↦ zero_le_one)
  · simpa using boxDirichletCountLe_weyl_remainder (d := 2) (by decide) (L := L)
      (fun _ ↦ zero_lt_one)

/-- Non-degenerate 3D unit-cube witness for `boxDirichletCountLe_weyl_remainder`. -/
theorem unitCube3D_boxDirichlet_weyl_remainder_witness :
    let L : Fin 3 → ℝ := fun _ ↦ 1
    volume.real (TauCeti.PDE.boxDomain (0 : Fin 3 → ℝ) L : Set (EuclideanSpace ℝ (Fin 3))) = 1 ∧
      weylLeadingConst 3 = 1 / (6 * Real.pi ^ 2) ∧
      (fun lam : ℝ ↦ (boxDirichletCountLe L lam : ℝ) -
          weylLeadingConst 3 *
            volume.real (TauCeti.PDE.boxDomain (0 : Fin 3 → ℝ) L :
              Set (EuclideanSpace ℝ (Fin 3))) *
            lam ^ ((3 : ℝ) / 2)) =O[atTop]
        (fun lam : ℝ ↦ lam ^ (((3 : ℝ) - 1) / 2)) := by
  intro L
  refine ⟨?_, weylLeadingConst_three, ?_⟩
  · simpa [L] using volume_real_boxDomain (a := (0 : Fin 3 → ℝ)) (b := L) (fun _ ↦ zero_le_one)
  · simpa using boxDirichletCountLe_weyl_remainder (d := 3) (by decide) (L := L)
      (fun _ ↦ zero_lt_one)

/-- Non-degenerate variational eigenbasis witness on the unit cube $(0, 1)^{n+1}$ combining
`TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone` with the
Dirichlet variational spectral properties. -/
theorem dirichlet_eigenbasis_unitCube_witness (n : ℕ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
      TauCeti.PDE.boxDomain (0 : Fin (n + 1) → ℝ) (fun _ ↦ 1)
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))))
      (ev : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 volume Ω 2),
      Monotone ev ∧
      (∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = basis k) ∧
      (∀ k, ev k = ‖TauCeti.W1p.gradient (u k : TauCeti.W1p volume Ω 2)‖ ^ 2) ∧
      (∀ k, 0 ≤ ev k) ∧
      Tendsto ev atTop atTop := by
  intro Ω
  have hΩ_bdd := TauCeti.PDE.isBounded_boxDomain (0 : Fin (n + 1) → ℝ) (fun _ ↦ 1)
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)), by
      rw [SetLike.mem_coe, TauCeti.PDE.mem_boxDomain]; intro i; simp; norm_num⟩
  obtain ⟨basis, ev, u, _, hmono, _, _, hval, heig, _⟩ :=
    TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone hΩ_bdd hΩ_ne
  exact ⟨basis, ev, u, hmono, hval,
    dirichlet_eigenvalue_eq_norm_gradient_sq basis u hval heig,
    dirichlet_eigenvalue_nonneg basis u hval heig,
    dirichlet_eigenvalue_tendsto_atTop hΩ_bdd basis u hval heig hmono⟩

end BoxDirichletWeyl

end

end SpectralWave
