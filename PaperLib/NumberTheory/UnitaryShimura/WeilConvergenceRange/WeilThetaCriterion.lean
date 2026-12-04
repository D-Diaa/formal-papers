module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import PaperLib.NumberTheory.UnitaryShimura.WeilConvergenceRange.SchwartzMajorant
public import PaperLib.NumberTheory.UnitaryShimura.WeilConvergenceRange.LatticeThetaBound
public import PaperLib.NumberTheory.UnitaryShimura.WeilConvergenceRange.SiegelConeMeasure
public import PaperLib.NumberTheory.UnitaryShimura.WeilConvergenceRange.AnisotropicQuotient
public import PaperLib.NumberTheory.UnitaryShimura.WeilConvergenceRange.BoundaryDivergence

/-!
# Adelic Theta Moderation and Weil's Convergence Range on Unitary Groups

Headline synthesis of absolute convergence, Schwartz–Bruhat moderation, compact-quotient Fubini
interchange, concrete unitary Witt-tower bounds, and boundary/supercritical divergence for unitary
theta integrals attached to reductive dual pairs $(U(n, n), U(V))$ over a quadratic extension
$[E : F] = 2$ (Weil, *Acta Math.* **113** (1965), §§1–36, Kudla–Rallis, *Ann. of Math.* **140**
(1994), §1, Ichino, *Amer. J. Math.* **126** (2004), §1, Yamana, *Compos. Math.* **150** (2014),
§2):

1. **Unitary Weil Convergence Predicate and Dimension Bridge**: Defines `InWeilConvergenceRange U n`
   (`U.r = 0 ∨ n + U.r < U.m`), executable Boolean reflection `decideInWeilConvergenceRange`, and
   Rallis anisotropic-core stabilization `extendAnisotropicCore`, bridging Witt kernel dimension
   `anisotropicDim`, step-exponent negativity `step_exponents_neg_iff_weil_range`, wall-cusp
   exponents `wallExponent_lt_neg_one_iff`, degree antitonicity, and unconditional degree-zero
   convergence.
2. **Adelic Schwartz–Bruhat Moderation and Siegel-Chamber Theta Majorant**: Packages unitary Witt
   signatures, symplectic degrees, positive Siegel cutoffs, and radial factorizable Schwartz–Bruhat
   envelopes in `WeilModerationEnvelope`, defines the Iwasawa Haar density `iwasawaHaarWeight`, the
   mixed-Schrödinger Siegel theta kernel `mixedSiegelThetaKernel`, and the full Witt-lattice Siegel
   theta majorant `siegelThetaMajorant`, proves continuity of `oneDimGaussianTheta` and the
   Siegel-chamber theta kernels, derives Poisson torus scaling of `rankGaussianTheta (2 * n)`, and
   proves two-sided pointwise domination against `weilSiegelKernel` with explicit cutoff constant
   `(1 + 1 / t₀ ^ 2) ^ (2 * n * U.r)`.
3. **Unified Weil Convergence Range Theorem on `U(V)`**: Proves the necessary and sufficient
   Lebesgue integrability criterion on `siegelChamber U.r t₀` simultaneously for
   `weilSiegelKernel`, `mixedSiegelThetaKernel`, and `siegelThetaMajorant` together with explicit
   closed-form integral bounds via `weilChamberClosedForm`, combines compact-quotient Bochner
   integrability and term-by-term lattice summation in the anisotropic regime (`U.r = 0`) for every
   symplectic degree `n : ℕ`, and connects `L²`-unitarity of `weilLeviUnitaryAction` in real
   dimension `2 * U.m` with Witt-torus Poisson scaling of `wittLatticeThetaSeries`.
4. **Concrete Classical Unitary Witnesses**: Instantiates definite anisotropic theta lifts on
   `U(1)` at `n = 3` and `U(2)` at `n = 4` strictly beyond the split bound `m > 2 * n`, and
   computes explicit Siegel-chamber integral bounds on quasi-split `U(2, 1)` (`n = 1`), `U(3, 1)`
   (`n = 1`), and `U(3, 2)` (`n = 0` exact volume `1 / 96`, and `n = 2`).
5. **Sharpness and Boundary/Supercritical Divergence (`m - r ≤ n`)**: Proves the unified
   convergence–divergence dichotomy `weil_convergence_dichotomy`, logarithmic wall growth at the
   critical Kudla–Rallis boundary `m = n + r`, algebraic wall growth in the supercritical regime
   `m < n + r`, and genuine Haar non-integrability of `splitHyperbolicTheta` on split `U(1, 1)` for
   all `n ≥ 1`.

## Main declarations

* `UnitaryShimura.WeilConvergenceRange.InWeilConvergenceRange`,
  `UnitaryShimura.WeilConvergenceRange.decideInWeilConvergenceRange`,
  `UnitaryShimura.WeilConvergenceRange.extendAnisotropicCore`,
  `UnitaryShimura.WeilConvergenceRange.inWeilConvergenceRange_iff_step_exponents_neg`,
  `UnitaryShimura.WeilConvergenceRange.inWeilConvergenceRange_iff_wallExponent_lt_neg_one`.
* `UnitaryShimura.WeilConvergenceRange.WeilModerationEnvelope`,
  `UnitaryShimura.WeilConvergenceRange.iwasawaHaarWeight`,
  `UnitaryShimura.WeilConvergenceRange.mixedSiegelThetaKernel`,
  `UnitaryShimura.WeilConvergenceRange.siegelThetaMajorant`,
  `UnitaryShimura.WeilConvergenceRange.mixedSiegelThetaKernel_le_weilSiegelKernel`,
  `UnitaryShimura.WeilConvergenceRange.siegelThetaMajorant_le_weilSiegelKernel`.
* `UnitaryShimura.WeilConvergenceRange.weilChamberClosedForm`,
  `UnitaryShimura.WeilConvergenceRange.inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel`,
  `UnitaryShimura.WeilConvergenceRange.integrableOn_wittSiegelTheta_of_weilRange`,
  `UnitaryShimura.WeilConvergenceRange.integrableOn_siegelThetaMajorant_iff`,
  `UnitaryShimura.WeilConvergenceRange.anisotropic_all_degree_theta_convergence`,
  `UnitaryShimura.WeilConvergenceRange.weilLeviUnitary_and_torus_scaling`.
* `UnitaryShimura.WeilConvergenceRange.u1_deg3_weil_witness`,
  `UnitaryShimura.WeilConvergenceRange.u2_deg4_weil_witness`,
  `UnitaryShimura.WeilConvergenceRange.u21_deg1_siegel_bounds`,
  `UnitaryShimura.WeilConvergenceRange.u31_deg1_siegel_bounds`,
  `UnitaryShimura.WeilConvergenceRange.u32_deg0_and_deg2_siegel_bounds`.
* `UnitaryShimura.WeilConvergenceRange.weil_convergence_dichotomy`,
  `UnitaryShimura.WeilConvergenceRange.critical_boundary_log_divergence`,
  `UnitaryShimura.WeilConvergenceRange.supercritical_rpow_divergence`,
  `UnitaryShimura.WeilConvergenceRange.splitU11_sharpness_all_pos_deg`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open UnitaryShimura.SchwartzMajorant
open UnitaryShimura.LatticeThetaBound
open UnitaryShimura.SiegelConeMeasure
open UnitaryShimura.AnisotropicQuotient
open UnitaryShimura.BoundaryDivergence
open scoped BigOperators Matrix Real Topology

namespace UnitaryShimura.WeilConvergenceRange

/-! ### 1. Unitary Weil Convergence Predicate and Witt-Tower Dimension Bridge -/

/-- Weil's absolute convergence range predicate for a reductive dual pair `(U(n, n), U(V))`
attached to a unitary Witt signature `U = (m, r)` and symplectic degree `n`: either `V` is
anisotropic (`U.r = 0`) or `dim_E V - r > n` (`n + U.r < U.m`)
(\label{def:us-wcr-in-range}). -/
def InWeilConvergenceRange (U : UnitaryWittSignature) (n : ℕ) : Prop :=
  U.r = 0 ∨ n + U.r < U.m

/-- Unfolding equivalence for `InWeilConvergenceRange` (\label{def:us-wcr-in-range}). -/
@[simp] theorem inWeilConvergenceRange_iff (U : UnitaryWittSignature) (n : ℕ) :
    InWeilConvergenceRange U n ↔ U.r = 0 ∨ n + U.r < U.m := Iff.rfl

/-- Executable Boolean decision procedure for `InWeilConvergenceRange U n`
(\label{def:us-wcr-in-range}). -/
def decideInWeilConvergenceRange (U : UnitaryWittSignature) (n : ℕ) : Bool :=
  decide (U.r = 0) || decide (n + U.r < U.m)

/-- Correctness of `decideInWeilConvergenceRange` (\label{def:us-wcr-in-range}). -/
@[simp] theorem decideInWeilConvergenceRange_eq_true_iff (U : UnitaryWittSignature) (n : ℕ) :
    decideInWeilConvergenceRange U n = true ↔ InWeilConvergenceRange U n := by
  simp [decideInWeilConvergenceRange, InWeilConvergenceRange]

/-- Boolean falsity characterization of `decideInWeilConvergenceRange`
(\label{def:us-wcr-in-range}). -/
@[simp] theorem decideInWeilConvergenceRange_eq_false_iff (U : UnitaryWittSignature) (n : ℕ) :
    decideInWeilConvergenceRange U n = false ↔ ¬ InWeilConvergenceRange U n := by
  simp [decideInWeilConvergenceRange, InWeilConvergenceRange]

/-- Rallis Witt-tower anisotropic-core extension enlarging the ambient Hermitian dimension `m` by
`k` while keeping the Witt index `r` fixed (\label{def:us-wcr-extend-core}). -/
def extendAnisotropicCore (U : UnitaryWittSignature) (k : ℕ) : UnitaryWittSignature :=
  ⟨U.m + k, U.r, by
    have hm := U.two_mul_r_le_m
    omega⟩

/-- Ambient Hermitian dimension of `extendAnisotropicCore U k` (\label{def:us-wcr-extend-core}). -/
@[simp] theorem extendAnisotropicCore_m (U : UnitaryWittSignature) (k : ℕ) :
    (extendAnisotropicCore U k).m = U.m + k := rfl

/-- Witt index invariance under `extendAnisotropicCore U k` (\label{def:us-wcr-extend-core}). -/
@[simp] theorem extendAnisotropicCore_r (U : UnitaryWittSignature) (k : ℕ) :
    (extendAnisotropicCore U k).r = U.r := rfl

/-- Adding `k` to the ambient dimension at fixed Witt index increases `anisotropicDim` by `k`
(\label{def:us-wcr-extend-core}). -/
@[simp]
theorem extendAnisotropicCore_anisotropicDim (U : UnitaryWittSignature) (k : ℕ) :
    (extendAnisotropicCore U k).anisotropicDim = U.anisotropicDim + k := by
  have h1 := (extendAnisotropicCore U k).anisotropicDim_add_two_mul_r
  have h2 := U.anisotropicDim_add_two_mul_r
  rw [extendAnisotropicCore_m, extendAnisotropicCore_r] at h1
  omega

/-- Equivalent subtraction formulation `U.r = 0 ∨ n < U.m - U.r` of `InWeilConvergenceRange`
(\label{prop:us-wcr-characterizations}). -/
theorem inWeilConvergenceRange_iff_sub_gt (U : UnitaryWittSignature) (n : ℕ) :
    InWeilConvergenceRange U n ↔ U.r = 0 ∨ n < U.m - U.r := by
  have hrm := U.r_le_m
  rw [inWeilConvergenceRange_iff]
  omega

/-- Decomposition of Weil's convergence threshold in terms of `U.anisotropicDim` (`m₀ = m - 2r`):
`InWeilConvergenceRange U n ↔ U.r = 0 ∨ n < U.anisotropicDim + U.r`
(\label{prop:us-wcr-characterizations}). -/
theorem inWeilConvergenceRange_iff_anisotropicDim (U : UnitaryWittSignature) (n : ℕ) :
    InWeilConvergenceRange U n ↔ U.r = 0 ∨ n < U.anisotropicDim + U.r := by
  have hdecomp := U.anisotropicDim_add_two_mul_r
  rw [inWeilConvergenceRange_iff]
  omega

/-- On a maximally split isotropic Hermitian space (`U.anisotropicDim = 0` and `1 ≤ U.r`, so
`U.m = 2 * U.r`), Weil's range reduces to the classical split inequality `2 * n < U.m`
(\label{prop:us-wcr-characterizations}). -/
theorem inWeilConvergenceRange_iff_two_mul_lt_of_split {U : UnitaryWittSignature}
    (hsplit : U.anisotropicDim = 0) (hr : 1 ≤ U.r) (n : ℕ) :
    InWeilConvergenceRange U n ↔ 2 * n < U.m := by
  have hdecomp := U.anisotropicDim_add_two_mul_r
  rw [inWeilConvergenceRange_iff]
  omega

/-- Equivalence between `InWeilConvergenceRange U n` and negativity of all integer step exponents
`(n : ℤ) - U.m + k < 0` (`1 ≤ k ≤ U.r`) (\label{prop:us-wcr-characterizations}). -/
theorem inWeilConvergenceRange_iff_step_exponents_neg (U : UnitaryWittSignature) (n : ℕ) :
    InWeilConvergenceRange U n ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ U.r → (n : ℤ) - (U.m : ℤ) + (k : ℤ) < 0 := by
  rw [inWeilConvergenceRange_iff]
  exact (step_exponents_neg_iff_weil_range U n).symm

/-- For every isotropic unitary Witt signature (`1 ≤ U.r`), `InWeilConvergenceRange U n` holds if
and only if the radial cusp exponent satisfies `wallExponent U.m U.r n < -1`
(\label{prop:us-wcr-characterizations}). -/
theorem inWeilConvergenceRange_iff_wallExponent_lt_neg_one {U : UnitaryWittSignature}
    (hr : 1 ≤ U.r) (n : ℕ) :
    InWeilConvergenceRange U n ↔ wallExponent U.m U.r n < -1 := by
  rw [inWeilConvergenceRange_iff_sub_gt, wallExponent_lt_neg_one_iff hr U.r_le_m]
  omega

/-- Characterization of the complement `¬ InWeilConvergenceRange U n` as the boundary-or-beyond
isotropic regime `1 ≤ U.r ∧ U.m ≤ n + U.r` (\label{prop:us-wcr-characterizations}). -/
theorem not_inWeilConvergenceRange_iff (U : UnitaryWittSignature) (n : ℕ) :
    ¬ InWeilConvergenceRange U n ↔ 1 ≤ U.r ∧ U.m ≤ n + U.r := by
  rw [inWeilConvergenceRange_iff]
  omega

/-- Every anisotropic unitary Witt signature (`U.r = 0`) lies in Weil's convergence range for all
symplectic degrees `n : ℕ` (\label{lem:us-wcr-monotonicity}). -/
theorem inWeilConvergenceRange_of_anisotropic {U : UnitaryWittSignature} (hr : U.r = 0) (n : ℕ) :
    InWeilConvergenceRange U n :=
  Or.inl hr

/-- Bridge from an algebraic anisotropic `(K, σ)`-Hermitian space (`IsAnisotropicHermitian H`, Witt
index `r = 0`) of ambient rank `m` to unconditional membership in `InWeilConvergenceRange` for all
`n : ℕ` (\label{lem:us-wcr-monotonicity}). -/
theorem inWeilConvergenceRange_of_isAnisotropicHermitian
    {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V]
    {H : UnitaryShimura.HermitianSpace K σ V} (_hH : IsAnisotropicHermitian H) (m n : ℕ) :
    InWeilConvergenceRange ⟨m, 0, Nat.zero_le m⟩ n :=
  Or.inl rfl

/-- At symplectic degree `n = 0`, every unitary Witt signature `U` lies in Weil's convergence range
because `2 * U.r ≤ U.m` forces `U.r < U.m` whenever `U.r ≥ 1`
(\label{lem:us-wcr-monotonicity}). -/
theorem inWeilConvergenceRange_deg_zero (U : UnitaryWittSignature) :
    InWeilConvergenceRange U 0 := by
  have hm := U.two_mul_r_le_m
  rw [inWeilConvergenceRange_iff]
  omega

/-- Downward monotonicity of `InWeilConvergenceRange U` in the symplectic degree `n' ≤ n`
(\label{lem:us-wcr-monotonicity}). -/
theorem InWeilConvergenceRange.mono_deg {U : UnitaryWittSignature} {n n' : ℕ}
    (h : InWeilConvergenceRange U n) (hle : n' ≤ n) :
    InWeilConvergenceRange U n' := by
  rw [inWeilConvergenceRange_iff] at h ⊢
  omega

/-- Persistence of `InWeilConvergenceRange` under enlarging the anisotropic core by `k`
(\label{lem:us-wcr-monotonicity}). -/
theorem InWeilConvergenceRange.extend_core {U : UnitaryWittSignature} {n : ℕ}
    (h : InWeilConvergenceRange U n) (k : ℕ) :
    InWeilConvergenceRange (extendAnisotropicCore U k) n := by
  rw [inWeilConvergenceRange_iff] at h ⊢
  rw [extendAnisotropicCore_m, extendAnisotropicCore_r]
  omega

/-- Rallis stabilization: enlarging the anisotropic Hermitian core of any `U` by `k ≥ n + 1` places
`(extendAnisotropicCore U k, n)` strictly inside Weil's convergence range
(\label{lem:us-wcr-monotonicity}). -/
theorem inWeilConvergenceRange_extendAnisotropicCore_of_gt (U : UnitaryWittSignature) {n k : ℕ}
    (hk : n < k) :
    InWeilConvergenceRange (extendAnisotropicCore U k) n := by
  have hrm := U.r_le_m
  rw [inWeilConvergenceRange_iff, extendAnisotropicCore_m, extendAnisotropicCore_r]
  omega

/-! ### 2. Adelic Schwartz–Bruhat Moderation and Siegel-Chamber Theta Majorants -/

/-- Adelic theta moderation envelope packaging a unitary Witt signature `sig = (m, r)`, symplectic
degree `deg = n`, positive Siegel chamber cutoff `cutoff = t₀ > 0`, and a radial factorizable
Schwartz–Bruhat majorant on `ℝ^{2 m n}` (\label{def:us-wcr-moderation-envelope}). -/
structure WeilModerationEnvelope where
  /-- Underlying unitary Witt signature `U = (m, r)` with `2 * r ≤ m`. -/
  sig : UnitaryWittSignature
  /-- Symplectic / quasi-split unitary degree `n`. -/
  deg : ℕ
  /-- Positive Siegel Weyl chamber cutoff `t₀ > 0`. -/
  cutoff : ℝ
  /-- Strict positivity of the Siegel chamber cutoff. -/
  cutoff_pos : 0 < cutoff
  /-- Factorizable Schwartz–Bruhat majorant envelope in real dimension `2 * m * n`. -/
  envelope : FactorizableBruhatEnvelope (2 * sig.m * deg)
  /-- Radiality of the archimedean majorant profile under `O(2 m n)` / `U(m) × U(n)` orbits. -/
  isRadial : envelope.IsRadial

/-- Canonical Gaussian `WeilModerationEnvelope` attached to any `(U, n, t₀)` with `t₀ > 0`, using
`archGaussian (2 * U.m * n) π` and the standard integer lattice indicator
(\label{def:us-wcr-moderation-envelope}). -/
def stdGaussianModerationEnvelope (U : UnitaryWittSignature) (n : ℕ) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    WeilModerationEnvelope :=
  ⟨U, n, t₀, ht₀,
    gaussianBruhatEnvelope (2 * U.m * n) Real.pi_pos Nat.one_pos 1
      (zero_mem_fractionalLattice (2 * U.m * n) 1),
    isRadial_gaussianBruhatEnvelope (2 * U.m * n) Real.pi_pos Nat.one_pos 1
      (zero_mem_fractionalLattice (2 * U.m * n) 1)⟩

/-- Rational-damped Hermite–Gaussian `WeilModerationEnvelope` attached to `(U, n, t₀)` (`t₀ > 0`),
providing a non-Gaussian radial Schwartz–Bruhat moderation family
(\label{def:us-wcr-moderation-envelope}). -/
def dampedModerationEnvelope (U : UnitaryWittSignature) (n : ℕ) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    WeilModerationEnvelope :=
  ⟨U, n, t₀, ht₀,
    dampedGaussianBruhatEnvelope (2 * U.m * n) Real.pi_pos Nat.one_pos 1
      (zero_mem_fractionalLattice (2 * U.m * n) 1),
    isRadial_dampedGaussianBruhatEnvelope (2 * U.m * n) Real.pi_pos Nat.one_pos 1
      (zero_mem_fractionalLattice (2 * U.m * n) 1)⟩

/-- Signature projection of `stdGaussianModerationEnvelope`
(\label{def:us-wcr-moderation-envelope}). -/
@[simp] theorem stdGaussianModerationEnvelope_sig (U : UnitaryWittSignature) (n : ℕ) (t₀ : ℝ)
    (ht₀ : 0 < t₀) : (stdGaussianModerationEnvelope U n t₀ ht₀).sig = U := rfl

/-- Degree projection of `stdGaussianModerationEnvelope`
(\label{def:us-wcr-moderation-envelope}). -/
@[simp] theorem stdGaussianModerationEnvelope_deg (U : UnitaryWittSignature) (n : ℕ) (t₀ : ℝ)
    (ht₀ : 0 < t₀) : (stdGaussianModerationEnvelope U n t₀ ht₀).deg = n := rfl

/-- Every `WeilModerationEnvelope` has Lebesgue-integrable archimedean profile and globally
summable adelic lattice evaluation (\label{lem:us-wcr-envelope-integrable}). -/
theorem WeilModerationEnvelope.integrable_and_summable (M : WeilModerationEnvelope) :
    Integrable M.envelope.arch volume ∧
      Summable M.envelope.evalGlobal ∧ Summable M.envelope.evalIntLattice :=
  ⟨M.envelope.integrable_arch, M.envelope.summable_evalGlobal, M.envelope.summable_evalIntLattice⟩

/-- Iwasawa left-Haar torus density `δ_B(U, t)⁻¹ * ∏ i, (t i)⁻¹` against Lebesgue measure `dt` on
the split torus `A(ℝ)⁺ ≅ (0, ∞)^r` (\label{def:us-wcr-siegel-theta-majorant}). -/
def iwasawaHaarWeight (U : UnitaryWittSignature) (t : Fin U.r → ℝ) : ℝ :=
  (modularDelta U t)⁻¹ * ∏ i : Fin U.r, (t i)⁻¹

/-- Mixed-Schrödinger Siegel-chamber theta kernel `(∏ i, Θ_{2n}(t_i⁻¹)) * iwasawaHaarWeight U t`
summing over a maximal isotropic lattice block `Y(O_E)^n`
(\label{def:us-wcr-siegel-theta-majorant}). -/
def mixedSiegelThetaKernel (U : UnitaryWittSignature) (n : ℕ) (t : Fin U.r → ℝ) : ℝ :=
  (∏ i : Fin U.r, rankGaussianTheta (2 * n) (t i)⁻¹) * iwasawaHaarWeight U t

/-- Full Witt-lattice Siegel-chamber theta majorant pairing `wittLatticeThetaSeries` across
`X(O_E)^n × V₀(O_E)^n × Y(O_E)^n` with `iwasawaHaarWeight U t`
(\label{def:us-wcr-siegel-theta-majorant}). -/
def siegelThetaMajorant (U : UnitaryWittSignature) (n : ℕ) (t : Fin U.r → ℝ) : ℝ :=
  wittLatticeThetaSeries U.r U.anisotropicDim n t * iwasawaHaarWeight U t

/-- Normalization `iwasawaHaarWeight U 1 = 1` at the identity torus tuple
(\label{def:us-wcr-siegel-theta-majorant}). -/
@[simp] theorem iwasawaHaarWeight_ones (U : UnitaryWittSignature) :
    iwasawaHaarWeight U (fun _ ↦ (1 : ℝ)) = 1 := by simp [iwasawaHaarWeight]

/-- In the anisotropic case `r = 0`, `iwasawaHaarWeight` is identically `1`
(\label{def:us-wcr-siegel-theta-majorant}). -/
@[simp] theorem iwasawaHaarWeight_zero_rank (m : ℕ) (t : Fin 0 → ℝ) :
    iwasawaHaarWeight ⟨m, 0, Nat.zero_le m⟩ t = 1 := by
  have ht : t = fun _ ↦ (1 : ℝ) := funext fun i ↦ Fin.elim0 i
  rw [ht, iwasawaHaarWeight_ones]

private lemma modularDelta_eq_prod (U : UnitaryWittSignature) (t : Fin U.r → ℝ) :
    modularDelta U t = ∏ i : Fin U.r, (t i) ^ (modularExponent U i : ℝ) := rfl

private lemma weilSiegelKernel_eq_prod (U : UnitaryWittSignature) (n : ℕ) (t : Fin U.r → ℝ) :
    weilSiegelKernel U n t =
      ∏ i : Fin U.r, (t i) ^ (2 * (n : ℝ) - (modularExponent U i : ℝ) - 1) := rfl

private lemma rankGaussianTheta_inv_eq_splitHyperbolicTheta (n : ℕ) (t : ℝ) :
    rankGaussianTheta (2 * n) t⁻¹ = splitHyperbolicTheta n t := rfl

/-- Algebraic torus-exponent identity `(∏ i, (t i)^(2n)) * iwasawaHaarWeight U t =
weilSiegelKernel U n t` for `t ∈ (0, ∞)^r` (\label{lem:us-wcr-torus-haar-identity}). -/
theorem prod_pow_mul_iwasawaHaarWeight_eq (U : UnitaryWittSignature) (n : ℕ)
    {t : Fin U.r → ℝ} (ht : ∀ i : Fin U.r, 0 < t i) :
    (∏ i : Fin U.r, (t i) ^ (2 * n)) * iwasawaHaarWeight U t = weilSiegelKernel U n t := by
  rw [iwasawaHaarWeight, modularDelta_eq_prod, weilSiegelKernel_eq_prod]
  rw [← Finset.prod_inv_distrib, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hti : 0 < t i := ht i
  have h1 : ((t i) ^ (2 * n) : ℝ) = (t i) ^ (2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have h2 : ((t i) ^ (modularExponent U i : ℝ))⁻¹ = (t i) ^ (-(modularExponent U i : ℝ)) :=
    (Real.rpow_neg hti.le (modularExponent U i : ℝ)).symm
  have h3 : (t i)⁻¹ = (t i) ^ (-1 : ℝ) := (Real.rpow_neg_one (t i)).symm
  rw [h1, h2, h3, ← Real.rpow_add hti, ← Real.rpow_add hti]
  exact congrArg ((t i) ^ ·) (by ring)

/-- Nonnegativity of `weilSiegelKernel U n` on `siegelChamber U.r t₀` for `t₀ > 0`
(\label{lem:us-wcr-torus-haar-identity}). -/
theorem weilSiegelKernel_nonneg (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {t : Fin U.r → ℝ} (ht : t ∈ siegelChamber U.r t₀) :
    0 ≤ weilSiegelKernel U n t := by
  rw [weilSiegelKernel_eq_prod]
  have hmem := mem_siegelChamber_iff_antitone.mp ht
  exact Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ht₀.trans_le (hmem.1 i)).le _

/-- Strict positivity of `iwasawaHaarWeight U t` for `t ∈ (0, ∞)^r`
(\label{lem:us-wcr-torus-haar-identity}). -/
theorem iwasawaHaarWeight_pos (U : UnitaryWittSignature) {t : Fin U.r → ℝ}
    (ht : ∀ i : Fin U.r, 0 < t i) :
    0 < iwasawaHaarWeight U t := by
  rw [iwasawaHaarWeight]
  exact mul_pos (inv_pos.mpr (modularDelta_pos U ht))
    (Finset.prod_pos fun i _ ↦ inv_pos.mpr (ht i))

/-- Continuity of `oneDimGaussianTheta` on the positive ray `(0, ∞)` via uniform Gaussian series
domination on closed half-rays `[s₀, ∞)` (\label{lem:us-wcr-theta-continuity}). -/
theorem continuousOn_oneDimGaussianTheta_Ioi :
    ContinuousOn oneDimGaussianTheta (Set.Ioi 0) := by
  have hclosed : ∀ {s₀ : ℝ}, 0 < s₀ → ContinuousOn oneDimGaussianTheta (Set.Ici s₀) := by
    intro s₀ hs₀
    rw [funext oneDimGaussianTheta_def]
    refine continuousOn_tsum
      (fun m ↦ Continuous.continuousOn (by fun_prop))
      (summable_oneDimGaussian hs₀.ne')
      fun m t ht ↦ ?_
    have ht_ge : s₀ ≤ t := ht
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hsq : s₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs₀.le ht_ge 2
    have hmul :
        (Real.pi * (m : ℝ) ^ 2) * s₀ ^ 2 ≤ (Real.pi * (m : ℝ) ^ 2) * t ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg Real.pi_pos.le (sq_nonneg (m : ℝ)))
    exact Real.exp_le_exp.mpr (by linarith)
  intro x hx
  have hx_pos : 0 < x := hx
  have hnhds : Set.Ici (x / 2) ∈ 𝓝 x := Ici_mem_nhds (half_lt_self hx_pos)
  exact ((hclosed (half_pos hx_pos)).continuousAt hnhds).continuousWithinAt

/-- Continuity of `rankGaussianTheta d` on `(0, ∞)` (\label{lem:us-wcr-theta-continuity}). -/
theorem continuousOn_rankGaussianTheta_Ioi (d : ℕ) :
    ContinuousOn (rankGaussianTheta d) (Set.Ioi 0) := by
  rw [funext (rankGaussianTheta_eq_pow d)]
  exact continuousOn_oneDimGaussianTheta_Ioi.pow d

private lemma continuousOn_prod_univ {α : Type*} [TopologicalSpace α] {r : ℕ}
    {f : Fin r → α → ℝ} {s : Set α} (hf : ∀ i : Fin r, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∏ i : Fin r, f i x) s := by
  have heq : (fun x ↦ ∏ i : Fin r, f i x) = ∏ i : Fin r, f i := by
    ext x
    simp
  rw [heq]
  exact Finset.prod_induction f (fun g ↦ ContinuousOn g s)
    (fun _ _ hg₁ hg₂ ↦ hg₁.mul hg₂) continuousOn_const (fun i _ ↦ hf i)

/-- Continuity of `iwasawaHaarWeight U` on `siegelChamber U.r t₀` for `t₀ > 0`
(\label{lem:us-wcr-theta-continuity}). -/
theorem continuousOn_iwasawaHaarWeight (U : UnitaryWittSignature) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (iwasawaHaarWeight U) (siegelChamber U.r t₀) := by
  have hmod : ContinuousOn (modularDelta U) (siegelChamber U.r t₀) := by
    rw [funext (modularDelta_eq_prod U)]
    refine continuousOn_prod_univ fun i ↦ ?_
    refine ContinuousOn.rpow_const (continuous_apply i).continuousOn fun t ht ↦ Or.inl ?_
    have hmem := mem_siegelChamber_iff_antitone.mp ht
    exact (ht₀.trans_le (hmem.1 i)).ne'
  have hinv_mod : ContinuousOn (fun t ↦ (modularDelta U t)⁻¹) (siegelChamber U.r t₀) := by
    refine hmod.inv₀ fun t ht ↦ ?_
    have hmem := mem_siegelChamber_iff_antitone.mp ht
    exact (modularDelta_pos U fun i ↦ ht₀.trans_le (hmem.1 i)).ne'
  have hprod_inv :
      ContinuousOn (fun t : Fin U.r → ℝ ↦ ∏ i : Fin U.r, (t i)⁻¹) (siegelChamber U.r t₀) := by
    refine continuousOn_prod_univ fun i ↦ ?_
    refine (continuous_apply i).continuousOn.inv₀ fun t ht ↦ ?_
    have hmem := mem_siegelChamber_iff_antitone.mp ht
    exact (ht₀.trans_le (hmem.1 i)).ne'
  exact hinv_mod.mul hprod_inv

/-- Continuity of `mixedSiegelThetaKernel U n` and `siegelThetaMajorant U n` on
`siegelChamber U.r t₀` for `t₀ > 0` (\label{lem:us-wcr-theta-continuity}). -/
theorem continuousOn_siegelThetaKernels (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    ContinuousOn (mixedSiegelThetaKernel U n) (siegelChamber U.r t₀) ∧
      ContinuousOn (siegelThetaMajorant U n) (siegelChamber U.r t₀) := by
  have hfac_pos : ∀ i : Fin U.r,
      ContinuousOn (fun t : Fin U.r → ℝ ↦ rankGaussianTheta (2 * n) (t i))
        (siegelChamber U.r t₀) := by
    intro i
    refine (continuousOn_rankGaussianTheta_Ioi (2 * n)).comp (continuous_apply i).continuousOn ?_
    intro t ht
    exact ht₀.trans_le ((mem_siegelChamber_iff_antitone.mp ht).1 i)
  have hfac_inv : ∀ i : Fin U.r,
      ContinuousOn (fun t : Fin U.r → ℝ ↦ rankGaussianTheta (2 * n) (t i)⁻¹)
        (siegelChamber U.r t₀) := by
    intro i
    have hinv_c : ContinuousOn (fun t : Fin U.r → ℝ ↦ (t i)⁻¹) (siegelChamber U.r t₀) :=
      (continuous_apply i).continuousOn.inv₀ fun t ht ↦
        (ht₀.trans_le ((mem_siegelChamber_iff_antitone.mp ht).1 i)).ne'
    refine (continuousOn_rankGaussianTheta_Ioi (2 * n)).comp hinv_c fun t ht ↦ ?_
    exact inv_pos.mpr (ht₀.trans_le ((mem_siegelChamber_iff_antitone.mp ht).1 i))
  have hmixed : ContinuousOn (mixedSiegelThetaKernel U n) (siegelChamber U.r t₀) :=
    (continuousOn_prod_univ hfac_inv).mul (continuousOn_iwasawaHaarWeight U ht₀)
  have hwitt_maj :
      ContinuousOn (wittTorusThetaMajorant U.r U.anisotropicDim n) (siegelChamber U.r t₀) := by
    rw [funext (wittTorusThetaMajorant_def U.r U.anisotropicDim n)]
    exact continuousOn_const.mul (continuousOn_prod_univ fun i ↦ (hfac_inv i).mul (hfac_pos i))
  have hwitt_ser :
      ContinuousOn (wittLatticeThetaSeries U.r U.anisotropicDim n) (siegelChamber U.r t₀) := by
    refine hwitt_maj.congr fun t ht ↦ ?_
    have hnz : ∀ i : Fin U.r, t i ≠ 0 :=
      fun i ↦ (ht₀.trans_le ((mem_siegelChamber_iff_antitone.mp ht).1 i)).ne'
    exact wittLatticeThetaSeries_eq_majorant U.r U.anisotropicDim n hnz
  exact ⟨hmixed, hwitt_ser.mul (continuousOn_iwasawaHaarWeight U ht₀)⟩

/-- Exact Poisson modular inversion `Θ_{2n}(t⁻¹) = t^(2n) * Θ_{2n}(t)` for `t > 0`, together with
quadratic cutoff bound `Θ_{2n}(t) ≤ (1 + 1 / t₀ ^ 2)^(2n)` for `t ≥ t₀ > 0`
(\label{lem:us-wcr-poisson-rank-theta}). -/
theorem rankGaussianTheta_poisson_and_cutoff_sq (n : ℕ) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t) :
    rankGaussianTheta (2 * n) t⁻¹ = t ^ (2 * n) * rankGaussianTheta (2 * n) t ∧
      rankGaussianTheta (2 * n) t ≤ (1 + 1 / t₀ ^ 2) ^ (2 * n) := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hpois : rankGaussianTheta (2 * n) t⁻¹ = t ^ (2 * n) * rankGaussianTheta (2 * n) t := by
    have h1 := rankGaussianTheta_inv_eq_splitHyperbolicTheta n t
    have h2 := rankGaussianTheta_inv_eq_splitHyperbolicTheta n t⁻¹
    rw [inv_inv] at h2
    rw [h1, h2]
    exact splitHyperbolicTheta_poisson_inversion n ht_pos
  refine ⟨hpois, ?_⟩
  have h1d := oneDimGaussianTheta_le_one_add_two_div_pi_sq ht_pos
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have ht0_sq : 0 < t₀ ^ 2 := sq_pos_of_pos ht₀
  have hden : 2 * t₀ ^ 2 ≤ Real.pi * t ^ 2 :=
    mul_le_mul hpi (pow_le_pow_left₀ ht₀.le ht 2) ht0_sq.le Real.pi_pos.le
  have hdiv : 2 / (Real.pi * t ^ 2) ≤ 1 / t₀ ^ 2 := by
    have hle := div_le_div_of_nonneg_left zero_le_two (mul_pos zero_lt_two ht0_sq) hden
    have heq : 2 / (2 * t₀ ^ 2) = 1 / t₀ ^ 2 := by field_simp [ht0_sq.ne']
    exact hle.trans_eq heq
  rw [rankGaussianTheta_eq_pow]
  exact pow_le_pow_left₀ (oneDimGaussianTheta_nonneg t) (by linarith) (2 * n)

/-- Two-sided pointwise domination of `mixedSiegelThetaKernel U n` on `siegelChamber U.r t₀`
(`t₀ > 0`) by `weilSiegelKernel U n` with sharp upper constant `(1 + 1 / t₀ ^ 2) ^ (2 * n * U.r)`
(\label{thm:us-wcr-siegel-domination}). -/
theorem mixedSiegelThetaKernel_le_weilSiegelKernel (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) {t : Fin U.r → ℝ} (ht : t ∈ siegelChamber U.r t₀) :
    weilSiegelKernel U n t ≤ mixedSiegelThetaKernel U n t ∧
      mixedSiegelThetaKernel U n t ≤
        (1 + 1 / t₀ ^ 2) ^ (2 * n * U.r) * weilSiegelKernel U n t := by
  have hmem := mem_siegelChamber_iff_antitone.mp ht
  have ht_pos : ∀ i : Fin U.r, 0 < t i := fun i ↦ ht₀.trans_le (hmem.1 i)
  have hw_pos : 0 < iwasawaHaarWeight U t := iwasawaHaarWeight_pos U ht_pos
  have hlow_prod :
      (∏ i : Fin U.r, (t i) ^ (2 * n)) ≤ ∏ i : Fin U.r, rankGaussianTheta (2 * n) (t i)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (ht_pos i).le _) fun i _ ↦ ?_
    have hp := (rankGaussianTheta_poisson_and_cutoff_sq n ht₀ (hmem.1 i)).1
    have hge1 := one_le_rankGaussianTheta (2 * n) (ht_pos i).ne'
    rw [hp]
    exact le_mul_of_one_le_right (pow_nonneg (ht_pos i).le _) hge1
  have hhigh_prod :
      (∏ i : Fin U.r, rankGaussianTheta (2 * n) (t i)⁻¹) ≤
        (1 + 1 / t₀ ^ 2) ^ (2 * n * U.r) * ∏ i : Fin U.r, (t i) ^ (2 * n) := by
    calc
      (∏ i : Fin U.r, rankGaussianTheta (2 * n) (t i)⁻¹)
        ≤ ∏ i : Fin U.r, ((1 + 1 / t₀ ^ 2) ^ (2 * n) * (t i) ^ (2 * n)) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ rankGaussianTheta_nonneg _ _) fun i _ ↦ ?_
            obtain ⟨hp, hcut⟩ := rankGaussianTheta_poisson_and_cutoff_sq n ht₀ (hmem.1 i)
            rw [hp, mul_comm]
            exact mul_le_mul_of_nonneg_right hcut (pow_nonneg (ht_pos i).le _)
      _ = (1 + 1 / t₀ ^ 2) ^ (2 * n * U.r) * ∏ i : Fin U.r, (t i) ^ (2 * n) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← pow_mul]
  refine ⟨?_, ?_⟩
  · rw [← prod_pow_mul_iwasawaHaarWeight_eq U n ht_pos, mixedSiegelThetaKernel]
    exact mul_le_mul_of_nonneg_right hlow_prod hw_pos.le
  · rw [mixedSiegelThetaKernel]
    calc
      (∏ i : Fin U.r, rankGaussianTheta (2 * n) (t i)⁻¹) * iwasawaHaarWeight U t
        ≤ ((1 + 1 / t₀ ^ 2) ^ (2 * n * U.r) * ∏ i : Fin U.r, (t i) ^ (2 * n)) *
            iwasawaHaarWeight U t :=
            mul_le_mul_of_nonneg_right hhigh_prod hw_pos.le
      _ = (1 + 1 / t₀ ^ 2) ^ (2 * n * U.r) *
            ((∏ i : Fin U.r, (t i) ^ (2 * n)) * iwasawaHaarWeight U t) := by ring
      _ = (1 + 1 / t₀ ^ 2) ^ (2 * n * U.r) * weilSiegelKernel U n t := by
            rw [prod_pow_mul_iwasawaHaarWeight_eq U n ht_pos]

/-- Two-sided pointwise domination of the full Witt-lattice theta majorant `siegelThetaMajorant U n`
on `siegelChamber U.r t₀` (`t₀ > 0`) by `weilSiegelKernel U n`
(\label{thm:us-wcr-siegel-domination}). -/
theorem siegelThetaMajorant_le_weilSiegelKernel (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) {t : Fin U.r → ℝ} (ht : t ∈ siegelChamber U.r t₀) :
    weilSiegelKernel U n t ≤ siegelThetaMajorant U n t ∧
      siegelThetaMajorant U n t ≤
        (2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) *
          weilSiegelKernel U n t := by
  have hmem := mem_siegelChamber_iff_antitone.mp ht
  have ht_pos : ∀ i : Fin U.r, 0 < t i := fun i ↦ ht₀.trans_le (hmem.1 i)
  have ht_nz : ∀ i : Fin U.r, t i ≠ 0 := fun i ↦ (ht_pos i).ne'
  have hw_pos : 0 < iwasawaHaarWeight U t := iwasawaHaarWeight_pos U ht_pos
  have hcore_low : 1 ≤ rankGaussianTheta (2 * U.anisotropicDim * n) 1 :=
    one_le_rankGaussianTheta (2 * U.anisotropicDim * n) one_ne_zero
  have hcore_high :
      rankGaussianTheta (2 * U.anisotropicDim * n) 1 ≤ (2 : ℝ) ^ (2 * U.anisotropicDim * n) := by
    have hc := (rankGaussianTheta_poisson_and_cutoff_sq (U.anisotropicDim * n)
      zero_lt_one le_rfl).2
    have hmul : 2 * (U.anisotropicDim * n) = 2 * U.anisotropicDim * n := by ring
    rw [hmul] at hc
    exact hc.trans_eq (by norm_num)
  have hmixed_le : mixedSiegelThetaKernel U n t ≤ siegelThetaMajorant U n t := by
    rw [siegelThetaMajorant, wittLatticeThetaSeries_eq_majorant _ _ _ ht_nz,
      wittTorusThetaMajorant_def, mixedSiegelThetaKernel]
    refine mul_le_mul_of_nonneg_right ?_ hw_pos.le
    calc
      (∏ i : Fin U.r, rankGaussianTheta (2 * n) (t i)⁻¹)
        = 1 * ∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)⁻¹ * 1) := by simp
      _ ≤ rankGaussianTheta (2 * U.anisotropicDim * n) 1 *
            ∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i)) :=
          mul_le_mul hcore_low
            (Finset.prod_le_prod₀
              (fun i _ ↦ mul_nonneg (rankGaussianTheta_nonneg _ _) zero_le_one) fun i _ ↦
                mul_le_mul_of_nonneg_left (one_le_rankGaussianTheta (2 * n) (ht_nz i))
                  (rankGaussianTheta_nonneg _ _))
            (Finset.prod_nonneg fun i _ ↦ mul_nonneg (rankGaussianTheta_nonneg _ _) zero_le_one)
            (rankGaussianTheta_nonneg _ _)
  have hprod_high :
      (∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i))) ≤
        (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) * ∏ i : Fin U.r, (t i) ^ (2 * n) := by
    calc
      (∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i)))
        ≤ ∏ i : Fin U.r, ((1 + 1 / t₀ ^ 2) ^ (4 * n) * (t i) ^ (2 * n)) := by
            refine Finset.prod_le_prod₀
              (fun i _ ↦ mul_nonneg (rankGaussianTheta_nonneg _ _) (rankGaussianTheta_nonneg _ _))
              fun i _ ↦ ?_
            obtain ⟨hp, hcut⟩ := rankGaussianTheta_poisson_and_cutoff_sq n ht₀ (hmem.1 i)
            have hsq :
                rankGaussianTheta (2 * n) (t i) * rankGaussianTheta (2 * n) (t i) ≤
                  (1 + 1 / t₀ ^ 2) ^ (4 * n) := by
              have hm := mul_le_mul hcut hcut (rankGaussianTheta_nonneg _ _) (by positivity)
              have hexp : 2 * n + 2 * n = 4 * n := by omega
              rwa [← pow_add, hexp] at hm
            rw [hp, mul_assoc, mul_comm ((t i) ^ (2 * n))]
            exact mul_le_mul_of_nonneg_right hsq (pow_nonneg (ht_pos i).le _)
      _ = (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) * ∏ i : Fin U.r, (t i) ^ (2 * n) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← pow_mul]
  refine ⟨(mixedSiegelThetaKernel_le_weilSiegelKernel U n ht₀ ht).1.trans hmixed_le, ?_⟩
  rw [siegelThetaMajorant, wittLatticeThetaSeries_eq_majorant _ _ _ ht_nz,
    wittTorusThetaMajorant_def]
  have hwitt_le :
      rankGaussianTheta (2 * U.anisotropicDim * n) 1 *
          (∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i))) ≤
        (2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) *
          ∏ i : Fin U.r, (t i) ^ (2 * n) := by
    calc
      rankGaussianTheta (2 * U.anisotropicDim * n) 1 *
          (∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i)))
        ≤ (2 : ℝ) ^ (2 * U.anisotropicDim * n) *
            ((1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) * ∏ i : Fin U.r, (t i) ^ (2 * n)) :=
            mul_le_mul hcore_high hprod_high
              (Finset.prod_nonneg fun i _ ↦
                mul_nonneg (rankGaussianTheta_nonneg _ _) (rankGaussianTheta_nonneg _ _))
              (by positivity)
      _ = (2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) *
            ∏ i : Fin U.r, (t i) ^ (2 * n) := by ring
  calc
    (rankGaussianTheta (2 * U.anisotropicDim * n) 1 *
        ∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i))) *
        iwasawaHaarWeight U t
      ≤ ((2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) *
          ∏ i : Fin U.r, (t i) ^ (2 * n)) * iwasawaHaarWeight U t :=
          mul_le_mul_of_nonneg_right hwitt_le hw_pos.le
    _ = (2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) *
          ((∏ i : Fin U.r, (t i) ^ (2 * n)) * iwasawaHaarWeight U t) := by ring
    _ = (2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) *
          weilSiegelKernel U n t := by rw [prod_pow_mul_iwasawaHaarWeight_eq U n ht_pos]

/-! ### 3. Unified Weil Convergence Range Theorem, Compact Quotients, and Levi Unitarity -/

/-- Closed-form value of `∫ t in siegelChamber U.r t₀, weilSiegelKernel U n t` in Weil's
convergence range (\label{def:us-wcr-chamber-closed-form}). -/
def weilChamberClosedForm (U : UnitaryWittSignature) (n : ℕ) (t₀ : ℝ) : ℝ :=
  t₀ ^ (2 * (U.r : ℝ) * ((n : ℝ) - (U.m : ℝ) + (U.r : ℝ))) /
    ∏ k : Fin U.r, (2 * ((k.val : ℝ) + 1) * ((U.m : ℝ) - (n : ℝ) - ((k.val : ℝ) + 1)))

/-- On an anisotropic unitary Witt signature (`r = 0`), `weilChamberClosedForm` evaluates to `1`
(\label{def:us-wcr-chamber-closed-form}). -/
@[simp]
theorem weilChamberClosedForm_zero_rank (m n : ℕ) (t₀ : ℝ) :
    weilChamberClosedForm ⟨m, 0, Nat.zero_le m⟩ n t₀ = 1 := by
  simp [weilChamberClosedForm]

/-- Exact identification of `∫ t in siegelChamber U.r t₀, weilSiegelKernel U n t` with
`weilChamberClosedForm U n t₀` inside Weil's range (\label{def:us-wcr-chamber-closed-form}). -/
theorem integral_weilSiegelKernel_eq_closedForm (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hw : InWeilConvergenceRange U n) :
    (∫ t in siegelChamber U.r t₀, weilSiegelKernel U n t) = weilChamberClosedForm U n t₀ :=
  integral_weilSiegelKernel_eq U n ht₀ hw

/-- **Weil's Absolute Convergence Criterion on Siegel Chambers**: for `t₀ > 0`,
`InWeilConvergenceRange U n` holds if and only if `weilSiegelKernel U n` is Lebesgue integrable on
`siegelChamber U.r t₀` (\label{thm:us-wcr-siegel-criterion}). -/
theorem inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel (U : UnitaryWittSignature)
    (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    InWeilConvergenceRange U n ↔
      IntegrableOn (weilSiegelKernel U n) (siegelChamber U.r t₀) volume := by
  rw [inWeilConvergenceRange_iff, integrableOn_weilSiegelKernel_iff U n ht₀]

/-- In Weil's convergence range, both `mixedSiegelThetaKernel U n` and `siegelThetaMajorant U n`
are Lebesgue integrable on `siegelChamber U.r t₀` (`t₀ > 0`)
(\label{thm:us-wcr-siegel-criterion}). -/
theorem integrableOn_wittSiegelTheta_of_weilRange (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hw : InWeilConvergenceRange U n) :
    IntegrableOn (mixedSiegelThetaKernel U n) (siegelChamber U.r t₀) volume ∧
      IntegrableOn (siegelThetaMajorant U n) (siegelChamber U.r t₀) volume := by
  have hker : IntegrableOn (weilSiegelKernel U n) (siegelChamber U.r t₀) volume :=
    (inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel U n ht₀).mp hw
  have hmeas_chamber : MeasurableSet (siegelChamber U.r t₀) :=
    measurableSet_siegelChamber U.r t₀
  obtain ⟨hcont_mix, hcont_maj⟩ := continuousOn_siegelThetaKernels U n ht₀
  refine ⟨?_, ?_⟩
  · refine (hker.const_mul ((1 + 1 / t₀ ^ 2) ^ (2 * n * U.r))).mono'
      (hcont_mix.aestronglyMeasurable hmeas_chamber) ?_
    filter_upwards [ae_restrict_mem hmeas_chamber] with t ht
    obtain ⟨hlow, hhigh⟩ := mixedSiegelThetaKernel_le_weilSiegelKernel U n ht₀ ht
    have hnn : 0 ≤ mixedSiegelThetaKernel U n t :=
      (weilSiegelKernel_nonneg U n ht₀ ht).trans hlow
    rw [Real.norm_of_nonneg hnn]
    exact hhigh
  · refine (hker.const_mul
      ((2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r))).mono'
      (hcont_maj.aestronglyMeasurable hmeas_chamber) ?_
    filter_upwards [ae_restrict_mem hmeas_chamber] with t ht
    obtain ⟨hlow, hhigh⟩ := siegelThetaMajorant_le_weilSiegelKernel U n ht₀ ht
    have hnn : 0 ≤ siegelThetaMajorant U n t :=
      (weilSiegelKernel_nonneg U n ht₀ ht).trans hlow
    rw [Real.norm_of_nonneg hnn]
    exact hhigh

/-- Necessary and sufficient Weil convergence equivalence for the mixed-Schrödinger Siegel theta
kernel `mixedSiegelThetaKernel U n` on `siegelChamber U.r t₀` (`t₀ > 0`)
(\label{thm:us-wcr-siegel-criterion}). -/
theorem integrableOn_mixedSiegelThetaKernel_iff (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    IntegrableOn (mixedSiegelThetaKernel U n) (siegelChamber U.r t₀) volume ↔
      InWeilConvergenceRange U n := by
  refine ⟨fun hint ↦ ?_, fun hw ↦ (integrableOn_wittSiegelTheta_of_weilRange U n ht₀ hw).1⟩
  rw [inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel U n ht₀]
  have hmeas_chamber : MeasurableSet (siegelChamber U.r t₀) := measurableSet_siegelChamber U.r t₀
  have hker_meas :
      AEStronglyMeasurable (weilSiegelKernel U n) (volume.restrict (siegelChamber U.r t₀)) := by
    rw [weilSiegelKernel_eq_conePowerKernel]
    exact (continuousOn_conePowerKernel (weilCoordExponent U n) ht₀).aestronglyMeasurable
      hmeas_chamber
  refine hint.mono' hker_meas ?_
  filter_upwards [ae_restrict_mem hmeas_chamber] with t ht
  rw [Real.norm_of_nonneg (weilSiegelKernel_nonneg U n ht₀ ht)]
  exact (mixedSiegelThetaKernel_le_weilSiegelKernel U n ht₀ ht).1

/-- Necessary and sufficient Weil convergence equivalence for the full infinite Witt-lattice theta
majorant `siegelThetaMajorant U n` on `siegelChamber U.r t₀` (`t₀ > 0`)
(\label{thm:us-wcr-siegel-criterion}). -/
theorem integrableOn_siegelThetaMajorant_iff (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    IntegrableOn (siegelThetaMajorant U n) (siegelChamber U.r t₀) volume ↔
      InWeilConvergenceRange U n := by
  refine ⟨fun hint ↦ ?_, fun hw ↦ (integrableOn_wittSiegelTheta_of_weilRange U n ht₀ hw).2⟩
  rw [inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel U n ht₀]
  have hmeas_chamber : MeasurableSet (siegelChamber U.r t₀) := measurableSet_siegelChamber U.r t₀
  have hker_meas :
      AEStronglyMeasurable (weilSiegelKernel U n) (volume.restrict (siegelChamber U.r t₀)) := by
    rw [weilSiegelKernel_eq_conePowerKernel]
    exact (continuousOn_conePowerKernel (weilCoordExponent U n) ht₀).aestronglyMeasurable
      hmeas_chamber
  refine hint.mono' hker_meas ?_
  filter_upwards [ae_restrict_mem hmeas_chamber] with t ht
  rw [Real.norm_of_nonneg (weilSiegelKernel_nonneg U n ht₀ ht)]
  exact (siegelThetaMajorant_le_weilSiegelKernel U n ht₀ ht).1

/-- Explicit two-sided closed-form integral bounds on `siegelChamber U.r t₀` inside Weil's
convergence range (\label{thm:us-wcr-siegel-criterion}). -/
theorem integral_siegelTheta_bounds_of_weilRange (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hw : InWeilConvergenceRange U n) :
    weilChamberClosedForm U n t₀ ≤
        (∫ t in siegelChamber U.r t₀, mixedSiegelThetaKernel U n t) ∧
      (∫ t in siegelChamber U.r t₀, mixedSiegelThetaKernel U n t) ≤
        (1 + 1 / t₀ ^ 2) ^ (2 * n * U.r) * weilChamberClosedForm U n t₀ ∧
      weilChamberClosedForm U n t₀ ≤
        (∫ t in siegelChamber U.r t₀, siegelThetaMajorant U n t) ∧
      (∫ t in siegelChamber U.r t₀, siegelThetaMajorant U n t) ≤
        (2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) *
          weilChamberClosedForm U n t₀ := by
  have hker_int : IntegrableOn (weilSiegelKernel U n) (siegelChamber U.r t₀) volume :=
    (inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel U n ht₀).mp hw
  obtain ⟨hmix_int, hmaj_int⟩ := integrableOn_wittSiegelTheta_of_weilRange U n ht₀ hw
  have hmeas : MeasurableSet (siegelChamber U.r t₀) := measurableSet_siegelChamber U.r t₀
  have hclosed := integral_weilSiegelKernel_eq_closedForm U n ht₀ hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hclosed]
    exact setIntegral_mono_on hker_int hmix_int hmeas
      fun t ht ↦ (mixedSiegelThetaKernel_le_weilSiegelKernel U n ht₀ ht).1
  · calc
      (∫ t in siegelChamber U.r t₀, mixedSiegelThetaKernel U n t)
        ≤ ∫ t in siegelChamber U.r t₀,
            (1 + 1 / t₀ ^ 2) ^ (2 * n * U.r) * weilSiegelKernel U n t :=
          setIntegral_mono_on hmix_int (hker_int.const_mul _) hmeas
            fun t ht ↦ (mixedSiegelThetaKernel_le_weilSiegelKernel U n ht₀ ht).2
      _ = (1 + 1 / t₀ ^ 2) ^ (2 * n * U.r) * weilChamberClosedForm U n t₀ := by
          rw [integral_const_mul, hclosed]
  · rw [← hclosed]
    exact setIntegral_mono_on hker_int hmaj_int hmeas
      fun t ht ↦ (siegelThetaMajorant_le_weilSiegelKernel U n ht₀ ht).1
  · calc
      (∫ t in siegelChamber U.r t₀, siegelThetaMajorant U n t)
        ≤ ∫ t in siegelChamber U.r t₀,
            ((2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r)) *
              weilSiegelKernel U n t :=
          setIntegral_mono_on hmaj_int (hker_int.const_mul _) hmeas
            fun t ht ↦ (siegelThetaMajorant_le_weilSiegelKernel U n ht₀ ht).2
      _ = (2 : ℝ) ^ (2 * U.anisotropicDim * n) * (1 + 1 / t₀ ^ 2) ^ (4 * n * U.r) *
            weilChamberClosedForm U n t₀ := by
          rw [integral_const_mul, hclosed]

/-- **Anisotropic Compact-Quotient and Jacobi–Hermitian All-Degree Theta Convergence**: when
`U.r = 0`, absolute lattice summability, compact unitary Haar Bochner integrability, termwise
Fubini–Tonelli integration, and majorant domination hold unconditionally for **every** symplectic
degree `n : ℕ` (\label{thm:us-wcr-anisotropic-convergence}). -/
theorem anisotropic_all_degree_theta_convergence {U : UnitaryWittSignature} (hU : U.r = 0)
    (n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0) {t : ℝ} (ht : 0 < t) (Z : Matrix (Fin U.m) (Fin n) ℂ) :
    InWeilConvergenceRange U n ∧
      (∀ A ∈ unitaryMatrixSet U.m,
        Summable (fun Λ : Matrix (Fin U.m) (Fin n) (ℤ × ℤ) ↦
          weightedGaussianSchwartz U.m n t (A * quadLatticeMatrix ω Λ + Z))) ∧
      Integrable
        (fun u : Matrix.unitaryGroup (Fin U.m) ℂ ↦ jacobiHermitianTheta U.m n ω t Z u.1)
        (unitaryHaarProb U.m) ∧
      compactUnitaryThetaLift U.m n ω Z t =
        (∑' Λ : Matrix (Fin U.m) (Fin n) (ℤ × ℤ),
          ∫ u : Matrix.unitaryGroup (Fin U.m) ℂ,
            weightedGaussianSchwartz U.m n t (u.1 * quadLatticeMatrix ω Λ + Z)
              ∂(unitaryHaarProb U.m)) ∧
      ‖compactUnitaryThetaLift U.m n ω Z t‖ ≤
        ∑' Λ : Matrix (Fin U.m) (Fin n) (ℤ × ℤ), jacobiThetaMajorant U.m n ω t Z Λ :=
  ⟨inWeilConvergenceRange_of_anisotropic hU n,
    fun _ hA ↦ summable_jacobiHermitianTheta U.m n hω ht Z hA,
    integrable_jacobiHermitianTheta_unitaryHaarProb U.m n hω ht Z,
    compactUnitaryThetaLift_tsum_eq U.m n hω ht Z,
    norm_compactUnitaryThetaLift_le U.m n hω ht Z⟩

/-- Nonvanishing and positive real lower bound of the unshifted compact unitary theta lift in every
symplectic degree `n : ℕ`, paired with anisotropy of `definiteComplexHermitian U.m`
(\label{thm:us-wcr-anisotropic-convergence}). -/
theorem anisotropic_zero_shift_lift_nonvanishing {U : UnitaryWittSignature} (hU : U.r = 0)
    (n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0) {t : ℝ} (ht : 0 < t) :
    InWeilConvergenceRange U n ∧
      IsAnisotropicHermitian (definiteComplexHermitian U.m) ∧
      1 ≤ (compactUnitaryThetaLift U.m n ω 0 t).re ∧
      compactUnitaryThetaLift U.m n ω 0 t ≠ 0 :=
  ⟨inWeilConvergenceRange_of_anisotropic hU n,
    isAnisotropicHermitian_definiteComplex U.m,
    one_le_re_compactUnitaryThetaLift_zero_shift U.m n hω ht,
    compactUnitaryThetaLift_zero_shift_ne_zero U.m n hω ht⟩

/-- **Levi–Unitary Invariance of Schwartz Envelopes and Witt-Torus Dilation Scaling**: combines
`L²`-unitarity of the Schrödinger Weil Levi and Levi–unitary actions in real dimension `2 * U.m`
with radial envelope dilation covariance and exact Poisson torus scaling of `wittLatticeThetaSeries`
(\label{thm:us-wcr-levi-unitarity-scaling}). -/
theorem weilLeviUnitary_and_torus_scaling (U : UnitaryWittSignature) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (φ : (Fin (2 * U.m) → ℝ) → ℂ)
    (u : EuclideanSpace ℝ (Fin (2 * U.m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * U.m)))
    (ψ : EuclideanSpace ℝ (Fin (2 * U.m)) → ℂ)
    {t : Fin U.r → ℝ} (ht : ∀ i : Fin U.r, 0 < t i) :
    (∫ x : Fin (2 * U.m) → ℝ, ‖weilLeviAction U.m a φ x‖ ^ 2 =
        ∫ x : Fin (2 * U.m) → ℝ, ‖φ x‖ ^ 2) ∧
      (∫ x : EuclideanSpace ℝ (Fin (2 * U.m)), ‖weilLeviUnitaryAction U.m a u ψ x‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin (2 * U.m)), ‖ψ x‖ ^ 2) ∧
      wittLatticeThetaSeries U.r U.anisotropicDim n (fun i ↦ (t i)⁻¹) =
        wittLatticeThetaSeries U.r U.anisotropicDim n t ∧
      wittLatticeThetaSeries U.r U.anisotropicDim n t =
        (∏ i : Fin U.r, (t i) ^ (2 * n)) * rankGaussianTheta (2 * U.anisotropicDim * n) 1 *
          ∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)) ^ 2 := by
  have ht_nz : ∀ i : Fin U.r, t i ≠ 0 := fun i ↦ (ht i).ne'
  have ht_inv_nz : ∀ i : Fin U.r, (t i)⁻¹ ≠ 0 := fun i ↦ inv_ne_zero (ht_nz i)
  refine ⟨integral_norm_sq_weilLeviAction U.m ha φ,
    integral_norm_sq_weilLeviUnitaryAction U.m ha u ψ, ?_, ?_⟩
  · rw [wittLatticeThetaSeries_eq_majorant _ _ _ ht_inv_nz,
      wittLatticeThetaSeries_eq_majorant _ _ _ ht_nz, wittTorusThetaMajorant_inv]
  · rw [wittLatticeThetaSeries_eq_majorant _ _ _ ht_nz, wittTorusThetaMajorant_def]
    have hprod :
        (∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i))) =
          (∏ i : Fin U.r, (t i) ^ (2 * n)) *
            ∏ i : Fin U.r, (rankGaussianTheta (2 * n) (t i)) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hp := (rankGaussianTheta_poisson_and_cutoff_sq n (ht i) le_rfl).1
      rw [hp]
      ring
    rw [hprod]
    ring

/-- Radial covariance and `L¹` Jacobian scaling of any `WeilModerationEnvelope` under the joint
Levi–unitary Weil action (\label{thm:us-wcr-levi-unitarity-scaling}). -/
theorem WeilModerationEnvelope.leviUnitary_majorization (M : WeilModerationEnvelope) {a : ℝ}
    (ha : 0 < a)
    (u : EuclideanSpace ℝ (Fin (2 * M.sig.m * M.deg)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * M.sig.m * M.deg)))
    {ψ : EuclideanSpace ℝ (Fin (2 * M.sig.m * M.deg)) → ℂ}
    (hmaj : ∀ x, ‖ψ x‖ ≤ M.envelope.arch x) :
    (∀ x, ‖weilLeviUnitaryAction (M.sig.m * M.deg) a u ψ x‖ ≤
        a ^ (M.sig.m * M.deg) * M.envelope.arch (a • x)) ∧
      (∫ x, a ^ (M.sig.m * M.deg) * M.envelope.arch (a • x)) =
        a ^ (M.sig.m * M.deg) * (a ^ (2 * M.sig.m * M.deg))⁻¹ * ∫ x, M.envelope.arch x :=
  ⟨norm_weilLeviUnitaryAction_le_of_radial (M.sig.m * M.deg) ha.le u M.isRadial hmaj,
    integral_weilLevi_radial_majorant (M.sig.m * M.deg) ha M.envelope.arch⟩

/-! ### 4. Concrete Classical Unitary Witnesses Across Definite and Quasi-Split Signatures -/

/-- Definite rank-one unitary signature `U(1) = U(1, 0)` (`m = 1, r = 0`)
(\label{def:us-wcr-classical-signatures}). -/
def anisotropicSigU10 : UnitaryWittSignature := ⟨1, 0, by decide⟩

/-- Definite rank-two unitary signature `U(2) = U(2, 0)` (`m = 2, r = 0`)
(\label{def:us-wcr-classical-signatures}). -/
def anisotropicSigU20 : UnitaryWittSignature := ⟨2, 0, by decide⟩

/-- Quasi-split unitary signature `U(3, 1)` (`m = 4, r = 1`, `anisotropicDim = 2`)
(\label{def:us-wcr-classical-signatures}). -/
def sigU31 : UnitaryWittSignature := ⟨4, 1, by decide⟩

/-- Canonical Eisenstein quadratic-integer generator `ω = (1 + i √3) / 2 ∈ ℂ`
(\label{def:us-wcr-classical-signatures}). -/
def eisensteinGenerator : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Rallis core-extension Witt-tower links `extendAnisotropicCore sigU11 1 = sigU21` and
`extendAnisotropicCore sigU11 2 = sigU31` (\label{def:us-wcr-classical-signatures}). -/
theorem extendAnisotropicCore_split_tower_links :
    extendAnisotropicCore sigU11 1 = sigU21 ∧
      extendAnisotropicCore sigU11 2 = sigU31 ∧
      extendAnisotropicCore anisotropicSigU10 1 = anisotropicSigU20 := ⟨rfl, rfl, rfl⟩

/-- Concrete `WeilModerationEnvelope` for definite `U(1)` at degree `n = 3` (`d = 6`)
(\label{def:us-wcr-classical-envelopes}). -/
def u1Deg3ModerationEnvelope : WeilModerationEnvelope :=
  stdGaussianModerationEnvelope anisotropicSigU10 3 1 zero_lt_one

/-- Concrete `WeilModerationEnvelope` for definite `U(2)` at degree `n = 4` (`d = 16`)
(\label{def:us-wcr-classical-envelopes}). -/
def u2Deg4ModerationEnvelope : WeilModerationEnvelope :=
  stdGaussianModerationEnvelope anisotropicSigU20 4 1 zero_lt_one

/-- Concrete `WeilModerationEnvelope` for quasi-split `U(2, 1)` at degree `n = 1` (`d = 6`)
(\label{def:us-wcr-classical-envelopes}). -/
def u21Deg1ModerationEnvelope : WeilModerationEnvelope :=
  stdGaussianModerationEnvelope sigU21 1 1 zero_lt_one

/-- Concrete `WeilModerationEnvelope` for quasi-split `U(3, 1)` at degree `n = 1` (`d = 8`)
(\label{def:us-wcr-classical-envelopes}). -/
def u31Deg1ModerationEnvelope : WeilModerationEnvelope :=
  dampedModerationEnvelope sigU31 1 1 zero_lt_one

/-- Concrete `WeilModerationEnvelope` for quasi-split `U(3, 2)` at degree `n = 0` (`d = 0`)
(\label{def:us-wcr-classical-envelopes}). -/
def u32Deg0ModerationEnvelope : WeilModerationEnvelope :=
  stdGaussianModerationEnvelope sigU32 0 1 zero_lt_one

/-- Concrete `InWeilConvergenceRange` membership for `U(2, 1)` at `n = 1` (`1 + 1 < 3`)
(\label{def:us-wcr-classical-envelopes}). -/
theorem inWeilConvergenceRange_sigU21_deg1 : InWeilConvergenceRange sigU21 1 := Or.inr (by decide)

/-- Concrete `InWeilConvergenceRange` membership for `U(3, 1)` at `n = 1` (`1 + 1 < 4`)
(\label{def:us-wcr-classical-envelopes}). -/
theorem inWeilConvergenceRange_sigU31_deg1 : InWeilConvergenceRange sigU31 1 := Or.inr (by decide)

/-- Concrete `InWeilConvergenceRange` membership for `U(3, 2)` at `n = 0` and `n = 2`
(\label{def:us-wcr-classical-envelopes}). -/
theorem inWeilConvergenceRange_sigU32_deg0_and_deg2 :
    InWeilConvergenceRange sigU32 0 ∧ InWeilConvergenceRange sigU32 2 :=
  ⟨Or.inr (by decide), Or.inr (by decide)⟩

/-- Concrete `iwasawaHaarWeight` evaluations across `U(2, 1)`, `U(3, 1)`, and `U(1, 1)`
(\label{def:us-wcr-classical-envelopes}). -/
theorem iwasawaHaarWeight_classical_values :
    iwasawaHaarWeight sigU21 (fun _ ↦ (2 : ℝ)) = (2 : ℝ) ^ (-5 : ℝ) ∧
      iwasawaHaarWeight sigU31 (fun _ ↦ (2 : ℝ)) = (2 : ℝ) ^ (-7 : ℝ) ∧
      iwasawaHaarWeight sigU11 (fun _ ↦ (2 : ℝ)) = (2 : ℝ) ^ (-3 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [iwasawaHaarWeight, modularDelta_eq_prod]
    change (∏ i : Fin 1, (2 : ℝ) ^ (modularExponent sigU21 i : ℝ))⁻¹ *
        (∏ _i : Fin 1, (2 : ℝ)⁻¹) = (2 : ℝ) ^ (-5 : ℝ)
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    change ((2 : ℝ) ^ ((4 : ℕ) : ℝ))⁻¹ * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-5 : ℝ)
    norm_num
  · rw [iwasawaHaarWeight, modularDelta_eq_prod]
    change (∏ i : Fin 1, (2 : ℝ) ^ (modularExponent sigU31 i : ℝ))⁻¹ *
        (∏ _i : Fin 1, (2 : ℝ)⁻¹) = (2 : ℝ) ^ (-7 : ℝ)
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    change ((2 : ℝ) ^ ((6 : ℕ) : ℝ))⁻¹ * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-7 : ℝ)
    norm_num
  · rw [iwasawaHaarWeight, modularDelta_eq_prod]
    change (∏ i : Fin 1, (2 : ℝ) ^ (modularExponent sigU11 i : ℝ))⁻¹ *
        (∏ _i : Fin 1, (2 : ℝ)⁻¹) = (2 : ℝ) ^ (-3 : ℝ)
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    change ((2 : ℝ) ^ ((2 : ℕ) : ℝ))⁻¹ * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-3 : ℝ)
    norm_num

/-- **Definite `U(1)` Witness at Symplectic Degree `n = 3`** (`m = 1 < 2 * 3`): combines unit
Gaussian mass of `stdGaussianEnvelopeDim2`, `WeilModerationEnvelope` summability, Siegel-chamber
integrability, and nonvanishing termwise-convergent compact Haar theta lift over `ℤ[i]`
(\label{thm:us-wcr-definite-witnesses}). -/
theorem u1_deg3_weil_witness :
    InWeilConvergenceRange anisotropicSigU10 3 ∧
      decideInWeilConvergenceRange anisotropicSigU10 3 = true ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), stdGaussianEnvelopeDim2.arch x = 1) ∧
      Summable u1Deg3ModerationEnvelope.envelope.evalGlobal ∧
      IntegrableOn (siegelThetaMajorant anisotropicSigU10 3) (siegelChamber 0 1) volume ∧
      1 ≤ (compactUnitaryThetaLift 1 3 Complex.I 0 1).re ∧
      compactUnitaryThetaLift 1 3 Complex.I 0 1 ≠ 0 := by
  have hI : Complex.I.im ≠ 0 := by simp
  have hw : InWeilConvergenceRange anisotropicSigU10 3 := Or.inl rfl
  refine ⟨hw, rfl, integral_arch_stdGaussianEnvelopeDim2,
    u1Deg3ModerationEnvelope.envelope.summable_evalGlobal,
    (integrableOn_wittSiegelTheta_of_weilRange anisotropicSigU10 3 zero_lt_one hw).2,
    one_le_re_compactUnitaryThetaLift_zero_shift 1 3 hI zero_lt_one,
    compactUnitaryThetaLift_zero_shift_ne_zero 1 3 hI zero_lt_one⟩

/-- **Definite `U(2)` Witness at Symplectic Degree `n = 4`** (`m = 2 < 2 * 4`): combines unit
Gaussian mass of `stdGaussianEnvelopeDim4`, `WeilModerationEnvelope` summability, Siegel-chamber
integrability, and nonvanishing Eisenstein compact Haar theta lift
(\label{thm:us-wcr-definite-witnesses}). -/
theorem u2_deg4_weil_witness :
    InWeilConvergenceRange anisotropicSigU20 4 ∧
      decideInWeilConvergenceRange anisotropicSigU20 4 = true ∧
      (∫ x : EuclideanSpace ℝ (Fin 4), stdGaussianEnvelopeDim4.arch x = 1) ∧
      Summable u2Deg4ModerationEnvelope.envelope.evalGlobal ∧
      IntegrableOn (siegelThetaMajorant anisotropicSigU20 4) (siegelChamber 0 1) volume ∧
      1 ≤ (compactUnitaryThetaLift 2 4 eisensteinGenerator 0 1).re ∧
      compactUnitaryThetaLift 2 4 eisensteinGenerator 0 1 ≠ 0 := by
  have hω : eisensteinGenerator.im ≠ 0 := by
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have him : eisensteinGenerator.im = Real.sqrt 3 / 2 := by
      simp [eisensteinGenerator]
    linarith
  have hw : InWeilConvergenceRange anisotropicSigU20 4 := Or.inl rfl
  refine ⟨hw, rfl, integral_arch_stdGaussianEnvelopeDim4,
    u2Deg4ModerationEnvelope.envelope.summable_evalGlobal,
    (integrableOn_wittSiegelTheta_of_weilRange anisotropicSigU20 4 zero_lt_one hw).2,
    one_le_re_compactUnitaryThetaLift_zero_shift 2 4 hω zero_lt_one,
    compactUnitaryThetaLift_zero_shift_ne_zero 2 4 hω zero_lt_one⟩

/-- **Quasi-Split `U(2, 1)` Siegel-Chamber Bounds at Degree `n = 1`**: proves convergence
(`1 + 1 < 3`), `weilChamberClosedForm sigU21 1 1 = 1 / 2`, `1 / 2 ≤ ∫ mixedSiegelThetaKernel ≤ 2`,
and `1 / 2 ≤ ∫ siegelThetaMajorant ≤ 32` on `siegelChamber 1 1`
(\label{prop:us-wcr-quasisplit-witnesses}). -/
theorem u21_deg1_siegel_bounds :
    InWeilConvergenceRange sigU21 1 ∧
      weilChamberClosedForm sigU21 1 1 = 1 / 2 ∧
      IntegrableOn (siegelThetaMajorant sigU21 1) (siegelChamber 1 1) volume ∧
      1 / 2 ≤ (∫ t in siegelChamber 1 1, mixedSiegelThetaKernel sigU21 1 t) ∧
      (∫ t in siegelChamber 1 1, mixedSiegelThetaKernel sigU21 1 t) ≤ 2 ∧
      1 / 2 ≤ (∫ t in siegelChamber 1 1, siegelThetaMajorant sigU21 1 t) ∧
      (∫ t in siegelChamber 1 1, siegelThetaMajorant sigU21 1 t) ≤ 32 := by
  have hw : InWeilConvergenceRange sigU21 1 := inWeilConvergenceRange_sigU21_deg1
  have hr : sigU21.r = 1 := rfl
  have hm : sigU21.m = 3 := rfl
  have hm0 : sigU21.anisotropicDim = 1 := rfl
  have hcf : weilChamberClosedForm sigU21 1 1 = 1 / 2 := by
    rw [weilChamberClosedForm, hr, hm, Fin.prod_univ_one]
    norm_num
  have hb := integral_siegelTheta_bounds_of_weilRange sigU21 1 zero_lt_one hw
  rw [hcf] at hb
  have hup_mix : (1 + 1 / (1 : ℝ) ^ 2) ^ (2 * 1 * sigU21.r) * (1 / 2) = 2 := by
    rw [hr]
    norm_num
  have hup_maj :
      (2 : ℝ) ^ (2 * sigU21.anisotropicDim * 1) *
        (1 + 1 / (1 : ℝ) ^ 2) ^ (4 * 1 * sigU21.r) * (1 / 2) = 32 := by
    rw [hr, hm0]
    norm_num
  exact ⟨hw, hcf,
    (integrableOn_wittSiegelTheta_of_weilRange sigU21 1 zero_lt_one hw).2,
    hb.1, hb.2.1.trans_eq hup_mix, hb.2.2.1, hb.2.2.2.trans_eq hup_maj⟩

/-- **Quasi-Split `U(3, 1)` Siegel-Chamber Bounds at Degree `n = 1`**: proves convergence
(`1 + 1 < 4`), `weilChamberClosedForm sigU31 1 1 = 1 / 4`, `1 / 4 ≤ ∫ mixedSiegelThetaKernel ≤ 1`,
and `1 / 4 ≤ ∫ siegelThetaMajorant ≤ 64` on `siegelChamber 1 1`
(\label{prop:us-wcr-quasisplit-witnesses}). -/
theorem u31_deg1_siegel_bounds :
    InWeilConvergenceRange sigU31 1 ∧
      Summable u31Deg1ModerationEnvelope.envelope.evalGlobal ∧
      weilChamberClosedForm sigU31 1 1 = 1 / 4 ∧
      IntegrableOn (siegelThetaMajorant sigU31 1) (siegelChamber 1 1) volume ∧
      (∫ t in siegelChamber 1 1, mixedSiegelThetaKernel sigU31 1 t) ≤ 1 ∧
      1 / 4 ≤ (∫ t in siegelChamber 1 1, siegelThetaMajorant sigU31 1 t) ∧
      (∫ t in siegelChamber 1 1, siegelThetaMajorant sigU31 1 t) ≤ 64 := by
  have hw : InWeilConvergenceRange sigU31 1 := inWeilConvergenceRange_sigU31_deg1
  have hr : sigU31.r = 1 := rfl
  have hm : sigU31.m = 4 := rfl
  have hm0 : sigU31.anisotropicDim = 2 := rfl
  have hcf : weilChamberClosedForm sigU31 1 1 = 1 / 4 := by
    rw [weilChamberClosedForm, hr, hm, Fin.prod_univ_one]
    norm_num
  have hb := integral_siegelTheta_bounds_of_weilRange sigU31 1 zero_lt_one hw
  rw [hcf] at hb
  have hup_mix : (1 + 1 / (1 : ℝ) ^ 2) ^ (2 * 1 * sigU31.r) * (1 / 4) = 1 := by
    rw [hr]
    norm_num
  have hup_maj :
      (2 : ℝ) ^ (2 * sigU31.anisotropicDim * 1) *
        (1 + 1 / (1 : ℝ) ^ 2) ^ (4 * 1 * sigU31.r) * (1 / 4) = 64 := by
    rw [hr, hm0]
    norm_num
  exact ⟨hw, u31Deg1ModerationEnvelope.envelope.summable_evalGlobal, hcf,
    (integrableOn_wittSiegelTheta_of_weilRange sigU31 1 zero_lt_one hw).2,
    hb.2.1.trans_eq hup_mix, hb.2.2.1, hb.2.2.2.trans_eq hup_maj⟩

/-- **Higher-Rank Quasi-Split `U(3, 2)` Siegel-Chamber Evaluation at Degrees `n = 0` and `n = 2`**:
computes the **exact** 2D Siegel-chamber theta integral `1 / 96` at degree `n = 0` and the explicit
enclosure `1 / 16 ≤ ∫ mixedSiegelThetaKernel ≤ 16` at degree `n = 2`
(\label{prop:us-wcr-quasisplit-witnesses}). -/
theorem u32_deg0_and_deg2_siegel_bounds :
    InWeilConvergenceRange sigU32 0 ∧
      weilChamberClosedForm sigU32 0 1 = 1 / 96 ∧
      (∫ t in siegelChamber 2 1, siegelThetaMajorant sigU32 0 t) = 1 / 96 ∧
      InWeilConvergenceRange sigU32 2 ∧
      weilChamberClosedForm sigU32 2 1 = 1 / 16 ∧
      1 / 16 ≤ (∫ t in siegelChamber 2 1, mixedSiegelThetaKernel sigU32 2 t) ∧
      (∫ t in siegelChamber 2 1, mixedSiegelThetaKernel sigU32 2 t) ≤ 16 := by
  obtain ⟨hw0, hw2⟩ := inWeilConvergenceRange_sigU32_deg0_and_deg2
  have hr : sigU32.r = 2 := rfl
  have hm : sigU32.m = 5 := rfl
  have hm0 : sigU32.anisotropicDim = 1 := rfl
  have hcf0 : weilChamberClosedForm sigU32 0 1 = 1 / 96 := by
    rw [weilChamberClosedForm, hr, hm, Fin.prod_univ_two]
    norm_num
  have hb0 := integral_siegelTheta_bounds_of_weilRange sigU32 0 zero_lt_one hw0
  rw [hcf0] at hb0
  have hup0 :
      (2 : ℝ) ^ (2 * sigU32.anisotropicDim * 0) *
        (1 + 1 / (1 : ℝ) ^ 2) ^ (4 * 0 * sigU32.r) * (1 / 96) = 1 / 96 := by
    rw [hr, hm0]
    norm_num
  have hexact0 : (∫ t in siegelChamber 2 1, siegelThetaMajorant sigU32 0 t) = 1 / 96 :=
    le_antisymm (hb0.2.2.2.trans_eq hup0) hb0.2.2.1
  have hcf2 : weilChamberClosedForm sigU32 2 1 = 1 / 16 := by
    rw [weilChamberClosedForm, hr, hm, Fin.prod_univ_two]
    norm_num
  have hb2 := integral_siegelTheta_bounds_of_weilRange sigU32 2 zero_lt_one hw2
  rw [hcf2] at hb2
  have hup2 : (1 + 1 / (1 : ℝ) ^ 2) ^ (2 * 2 * sigU32.r) * (1 / 16) = 16 := by
    rw [hr]
    norm_num
  exact ⟨hw0, hcf0, hexact0, hw2, hcf2, hb2.1, hb2.2.1.trans_eq hup2⟩

/-! ### 5. Sharpness, Boundary/Supercritical Wall Asymptotics, and Unified Dichotomy -/

/-- At the critical Kudla–Rallis boundary `U.m = n + U.r` with `1 ≤ U.r`, all three Siegel-chamber
kernels fail Lebesgue integrability on `siegelChamber U.r t₀` (`t₀ > 0`) and the truncated radial
wall integral grows logarithmically as `Real.log (T / t₀) → +∞`
(\label{thm:us-wcr-critical-supercritical}). -/
theorem critical_boundary_log_divergence {U : UnitaryWittSignature} {n : ℕ}
    (hr : 1 ≤ U.r) (hcrit : U.m = n + U.r) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ¬ InWeilConvergenceRange U n ∧
      ¬ IntegrableOn (weilSiegelKernel U n) (siegelChamber U.r t₀) volume ∧
      ¬ IntegrableOn (siegelThetaMajorant U n) (siegelChamber U.r t₀) volume ∧
      (∀ T : ℝ, t₀ ≤ T → truncatedWallIntegral U.m U.r n t₀ T = Real.log (T / t₀)) ∧
      Tendsto (truncatedWallIntegral U.m U.r n t₀) atTop atTop := by
  have hnot_weil : ¬ InWeilConvergenceRange U n := by
    rw [not_inWeilConvergenceRange_iff]
    exact ⟨hr, hcrit.le⟩
  have hsub : U.m - U.r = n := by omega
  refine ⟨hnot_weil,
    fun h ↦ hnot_weil ((inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel U n ht₀).mpr h),
    fun h ↦ hnot_weil ((integrableOn_siegelThetaMajorant_iff U n ht₀).mp h),
    fun T hT ↦ truncatedWallIntegral_eq_log_of_boundary hr U.r_le_m hsub ht₀ hT,
    (tendsto_truncatedWallIntegral_atTop_of_boundary hr U.r_le_m hsub ht₀).1⟩

/-- In the supercritical regime `U.m < n + U.r` with `1 ≤ U.r`, all Siegel-chamber kernels fail
Lebesgue integrability on `siegelChamber U.r t₀` (`t₀ > 0`) and the truncated radial wall integral
diverges algebraically with positive exponent `wallExponent U.m U.r n + 1 > 0`
(\label{thm:us-wcr-critical-supercritical}). -/
theorem supercritical_rpow_divergence {U : UnitaryWittSignature} {n : ℕ}
    (hr : 1 ≤ U.r) (hsup : U.m < n + U.r) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ¬ InWeilConvergenceRange U n ∧
      0 < wallExponent U.m U.r n + 1 ∧
      ¬ IntegrableOn (weilSiegelKernel U n) (siegelChamber U.r t₀) volume ∧
      ¬ IntegrableOn (siegelThetaMajorant U n) (siegelChamber U.r t₀) volume ∧
      (∀ T : ℝ, t₀ ≤ T →
        truncatedWallIntegral U.m U.r n t₀ T =
          (T ^ (wallExponent U.m U.r n + 1) - t₀ ^ (wallExponent U.m U.r n + 1)) /
            (wallExponent U.m U.r n + 1)) ∧
      Tendsto (truncatedWallIntegral U.m U.r n t₀) atTop atTop := by
  have hnot_weil : ¬ InWeilConvergenceRange U n := by
    rw [not_inWeilConvergenceRange_iff]
    exact ⟨hr, hsup.le⟩
  have hlt_sub : U.m - U.r < n := by
    have hrm := U.r_le_m
    omega
  have hgt : -1 < wallExponent U.m U.r n :=
    (wallExponent_gt_neg_one_iff hr U.r_le_m).mpr hlt_sub
  refine ⟨hnot_weil, by linarith,
    fun h ↦ hnot_weil ((inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel U n ht₀).mpr h),
    fun h ↦ hnot_weil ((integrableOn_siegelThetaMajorant_iff U n ht₀).mp h),
    fun T hT ↦ truncatedWallIntegral_eq_rpow_of_supercritical hr U.r_le_m hlt_sub ht₀ hT,
    (tendsto_truncatedWallIntegral_atTop_of_supercritical hr U.r_le_m hlt_sub ht₀).1⟩

/-- **Unified Weil Convergence–Divergence Dichotomy**: for every unitary Witt signature `U`,
symplectic degree `n : ℕ`, and positive cutoff `t₀ > 0`, either `(U, n)` lies in Weil's convergence
range (yielding Lebesgue integrability of both `weilSiegelKernel` and `siegelThetaMajorant` on
`siegelChamber U.r t₀`), or `1 ≤ U.r ∧ U.m ≤ n + U.r` (yielding simultaneous non-integrability on
`siegelChamber U.r t₀` and divergence of `truncatedWallIntegral U.m U.r n t₀` to `+∞`)
(\label{thm:us-wcr-dichotomy}). -/
theorem weil_convergence_dichotomy (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (InWeilConvergenceRange U n ∧
        IntegrableOn (weilSiegelKernel U n) (siegelChamber U.r t₀) volume ∧
        IntegrableOn (siegelThetaMajorant U n) (siegelChamber U.r t₀) volume) ∨
      (1 ≤ U.r ∧ U.m ≤ n + U.r ∧
        ¬ IntegrableOn (weilSiegelKernel U n) (siegelChamber U.r t₀) volume ∧
        ¬ IntegrableOn (siegelThetaMajorant U n) (siegelChamber U.r t₀) volume ∧
        Tendsto (truncatedWallIntegral U.m U.r n t₀) atTop atTop) := by
  by_cases hw : InWeilConvergenceRange U n
  · exact Or.inl ⟨hw,
      (inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel U n ht₀).mp hw,
      (integrableOn_wittSiegelTheta_of_weilRange U n ht₀ hw).2⟩
  · right
    obtain ⟨hr, hle⟩ := (not_inWeilConvergenceRange_iff U n).mp hw
    have hout : U.m - U.r ≤ n := by omega
    exact ⟨hr, hle,
      fun h ↦ hw ((inWeilConvergenceRange_iff_integrableOn_weilSiegelKernel U n ht₀).mpr h),
      fun h ↦ hw ((integrableOn_siegelThetaMajorant_iff U n ht₀).mp h),
      (divergence_outside_weilRange hr U.r_le_m hout ht₀).1⟩

/-- **Sharpness on Split `U(1, 1)` Across All Positive Degrees `n ≥ 1`**: outside `n = 0`, both the
multidimensional Witt-lattice majorant `siegelThetaMajorant sigU11 n` on `siegelChamber 1 1` and
the genuine Haar-weighted hyperbolic lattice theta series `splitHyperbolicTheta n t * t ^ (-3)` on
`[1, ∞)` fail to be Lebesgue integrable (\label{thm:us-wcr-split-u11-sharpness}). -/
theorem splitU11_sharpness_all_pos_deg {n : ℕ} (hn : 1 ≤ n) :
    ¬ InWeilConvergenceRange sigU11 n ∧
      decideInWeilConvergenceRange sigU11 n = false ∧
      ¬ IntegrableOn (siegelThetaMajorant sigU11 n) (siegelChamber 1 1) volume ∧
      ¬ IntegrableOn (fun t : ℝ ↦ splitHyperbolicTheta n t * t ^ (-3 : ℝ)) (Set.Ici 1) volume ∧
      Tendsto (truncatedWallIntegral 2 1 n 1) atTop atTop := by
  have hr : sigU11.r = 1 := rfl
  have hm : sigU11.m = 2 := rfl
  have hnot_weil : ¬ InWeilConvergenceRange sigU11 n := by
    rw [not_inWeilConvergenceRange_iff, hr, hm]
    omega
  have hdec : decideInWeilConvergenceRange sigU11 n = false :=
    (decideInWeilConvergenceRange_eq_false_iff sigU11 n).mpr hnot_weil
  exact ⟨hnot_weil, hdec,
    fun h ↦ hnot_weil ((integrableOn_siegelThetaMajorant_iff sigU11 n zero_lt_one).mp h),
    not_integrableOn_splitHyperbolicTheta_haar hn,
    (divergence_outside_weilRange (m := 2) (r := 1) (n := n)
      (by omega) (by omega) (by omega) zero_lt_one).1⟩

/-- Concrete boundary refutations on `U(1, 1)` (`n = 1`, `n = 2`) and `U(2, 1)` (`n = 2`) where
`m = n + r`, contrasting with non-anisotropy of `splitHyperbolicHermitian`
(\label{thm:us-wcr-split-u11-sharpness}). -/
theorem classical_boundary_refutations :
    ¬ InWeilConvergenceRange sigU11 1 ∧
      ¬ InWeilConvergenceRange sigU11 2 ∧
      ¬ InWeilConvergenceRange sigU21 2 ∧
      ¬ IsAnisotropicHermitian splitHyperbolicHermitian ∧
      ¬ IntegrableOn (siegelThetaMajorant sigU21 2) (siegelChamber 1 1) volume := by
  have hnot21 : ¬ InWeilConvergenceRange sigU21 2 := by
    rw [not_inWeilConvergenceRange_iff]
    decide
  exact ⟨(splitU11_sharpness_all_pos_deg (le_refl 1)).1,
    (splitU11_sharpness_all_pos_deg (by omega : 1 ≤ 2)).1,
    hnot21,
    not_isAnisotropicHermitian_splitHyperbolic,
    fun h ↦ hnot21 ((integrableOn_siegelThetaMajorant_iff sigU21 2 zero_lt_one).mp h)⟩

end UnitaryShimura.WeilConvergenceRange
end
