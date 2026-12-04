module

public import PaperLib.NumericalAnalysis.FastFourier.Basic
public import PaperLib.NumericalAnalysis.Approximation.BSpline

/-!
# Multidimensional Cardinal B-Spline Nonequispaced Fast Fourier Transform (NFFT)

This module develops the paper-independent textbook theory of the multidimensional cardinal
B-spline nonequispaced fast Fourier transform (NFFT) on top of `Fourier.cooleyTukeyFFTND` and
`BSpline.basis` / `BSpline.piTensorBasis`:

1. **Centered cardinal B-spline windows (`Fourier.centeredBSpline`, `Fourier.centeredBSplineND`)**:
   univariate centered cardinal B-splines of degree `p : ℕ` on uniform integer knots shifted by
   `-(p + 1) / 2`, nonnegativity, upper bound by `1`, compact half-open support inside
   `[-(p + 1) / 2, (p + 1) / 2)`, concrete low-degree evaluations, and $d$-dimensional
   tensor-product cardinal B-spline windows via `BSpline.piTensorBasis`.
2. **Direct multidimensional NDFT (`Fourier.centeredFreq`, `Fourier.ndftND`)**:
   centered frequency indexing `k ↦ k - ⌊N / 2⌋`, exact multidimensional nonequispaced discrete
   Fourier transform at arbitrary nodes `X : Fin n → (Fin d → ℝ)`, linearity, and
   zero-dimensional reduction.
3. **Three-step cardinal B-spline NFFT (`Fourier.nfftND`) and complexity
   (`Fourier.nfftNDOps`)**:
   local B-spline support window `Fourier.nfftLocalWindow` (proving zero contribution outside the
   `p + 1` active grid indices), periodic frequency/spatial index wrapping, frequency-domain
   deconvolution and zero-padding `Fourier.nfftZeroPad`, canonical B-spline deconvolution weights
   `Fourier.nfftDeconvCoeff`, three-step NFFT via `Fourier.cooleyTukeyFFTND`, exactness on
   oversampled grid nodes for degree `p = 0`, explicit $\mathcal{O}_d(N^d \log N + p^d n)$
   operation count bound `Fourier.nfftNDOps_le`, and a concrete finite non-equidistant witness.

## Main declarations

- **Centered cardinal B-spline windows**:
  `Fourier.centeredBSpline`, `Fourier.centeredBSpline_def`, `Fourier.centeredBSpline_apply`,
  `Fourier.centeredBSpline_nonneg`, `Fourier.centeredBSpline_le_one`,
  `Fourier.mem_Ico_of_centeredBSpline_ne_zero`, `Fourier.centeredBSpline_eq_zero_of_notMem`,
  `Fourier.centeredBSpline_zero_apply`, `Fourier.centeredBSpline_zero_at_zero`,
  `Fourier.centeredBSpline_one_at_zero`, `Fourier.centeredBSplineND`,
  `Fourier.centeredBSplineND_def`, `Fourier.centeredBSplineND_apply`,
  `Fourier.centeredBSplineND_eq_piTensorBasis`, `Fourier.centeredBSplineND_zero`,
  `Fourier.centeredBSplineND_nonneg`, `Fourier.centeredBSplineND_le_one`,
  `Fourier.mem_Ico_of_centeredBSplineND_ne_zero`, `Fourier.centeredBSplineND_eq_zero_of_notMem`.
- **Direct multidimensional NDFT**:
  `Fourier.centeredFreq`, `Fourier.centeredFreq_def`, `Fourier.centeredFreq_apply`,
  `Fourier.centeredFreq_bounds`, `Fourier.centeredFreq_even_bounds`, `Fourier.ndftND`,
  `Fourier.ndftND_def`, `Fourier.ndftND_apply`, `Fourier.ndftND_zero_input`,
  `Fourier.ndftND_add`, `Fourier.ndftND_smul`, `Fourier.ndftND_dim_zero`.
- **Three-step cardinal B-spline NFFT and complexity**:
  `Fourier.nfftLocalWindow`, `Fourier.nfftLocalWindow_def`, `Fourier.nfftLocalWindow_apply`,
  `Fourier.nfftLocalWindow_strictMono`,
  `Fourier.centeredBSpline_eq_zero_of_not_mem_nfftLocalWindow`, `Fourier.centeredGridIndex`,
  `Fourier.centeredGridIndex_def`, `Fourier.centeredGridIndex_apply`,
  `Fourier.centeredGridIndex_injective`, `Fourier.nfftWindowGridIndex`,
  `Fourier.nfftWindowGridIndex_def`, `Fourier.nfftWindowGridIndex_apply`, `Fourier.nfftZeroPad`,
  `Fourier.nfftZeroPad_def`, `Fourier.nfftZeroPad_apply`, `Fourier.nfftZeroPad_zero`,
  `Fourier.nfftZeroPad_add`, `Fourier.nfftZeroPad_smul`,
  `Fourier.nfftZeroPad_centeredGridIndex`, `Fourier.nfftDeconvCoeff`,
  `Fourier.nfftDeconvCoeff_def`, `Fourier.nfftDeconvCoeff_apply`, `Fourier.nfftND`,
  `Fourier.nfftND_def`, `Fourier.nfftND_apply`, `Fourier.nfftND_eq_dftND`,
  `Fourier.nfftND_zero`, `Fourier.nfftND_add`, `Fourier.nfftND_smul`,
  `Fourier.nfftND_eq_ndftND_of_degree_zero_grid`, `Fourier.nfftNDOps`, `Fourier.nfftNDOps_def`,
  `Fourier.nfftNDOps_zero_dim`, `Fourier.nfftNDOps_log_le`, `Fourier.nfftNDOps_le`,
  `Fourier.exists_nfftND_witness`.
-/

@[expose] public section

namespace Fourier

/-! ### 1. Centered Cardinal B-Spline Windows -/

section CenteredBSpline

private noncomputable def centeredKnot (p j : ℕ) : ℝ :=
  (j : ℝ) - ((p + 1 : ℝ) / 2)

private lemma monotone_centeredKnot (p : ℕ) : Monotone (centeredKnot p) := by
  intro i j hij
  unfold centeredKnot
  gcongr

private lemma centeredKnot_zero (p : ℕ) : centeredKnot p 0 = -((p + 1 : ℝ) / 2) := by
  simp [centeredKnot]

private lemma centeredKnot_succ (p : ℕ) : centeredKnot p (0 + p + 1) = (p + 1 : ℝ) / 2 := by
  simp only [centeredKnot, zero_add, Nat.cast_add, Nat.cast_one]
  ring

/-- Univariate centered cardinal B-spline $\varphi_p(x)$ of degree `p : ℕ`, defined as the
degree-`p` Cox–de Boor B-spline at index `0` over the uniform knot sequence
`j ↦ j - (p + 1) / 2`. -/
noncomputable def centeredBSpline (p : ℕ) (x : ℝ) : ℝ :=
  BSpline.basis (fun j : ℕ ↦ (j : ℝ) - ((p + 1 : ℝ) / 2)) p 0 x

/-- Definitional expansion of `Fourier.centeredBSpline`. -/
theorem centeredBSpline_def (p : ℕ) :
    centeredBSpline p = fun x ↦ BSpline.basis (fun j : ℕ ↦ (j : ℝ) - ((p + 1 : ℝ) / 2)) p 0 x :=
  rfl

/-- Pointwise evaluation of `Fourier.centeredBSpline`. -/
@[simp, grind =]
theorem centeredBSpline_apply (p : ℕ) (x : ℝ) :
    centeredBSpline p x = BSpline.basis (fun j : ℕ ↦ (j : ℝ) - ((p + 1 : ℝ) / 2)) p 0 x :=
  rfl

/-- Global nonnegativity of `Fourier.centeredBSpline p x` for all `p : ℕ` and `x : ℝ`. -/
theorem centeredBSpline_nonneg (p : ℕ) (x : ℝ) : 0 ≤ centeredBSpline p x :=
  BSpline.basis_nonneg (monotone_centeredKnot p) p 0 x

/-- Global upper bound `centeredBSpline p x ≤ 1` for all `p : ℕ` and `x : ℝ`. -/
theorem centeredBSpline_le_one (p : ℕ) (x : ℝ) : centeredBSpline p x ≤ 1 :=
  BSpline.basis_le_one (monotone_centeredKnot p) p 0 x

/-- Half-open support containment: if `centeredBSpline p x ≠ 0`, then
`x ∈ Set.Ico (-((p + 1 : ℝ) / 2)) ((p + 1 : ℝ) / 2)`. -/
theorem mem_Ico_of_centeredBSpline_ne_zero {p : ℕ} {x : ℝ} (hx : centeredBSpline p x ≠ 0) :
    x ∈ Set.Ico (-((p + 1 : ℝ) / 2)) ((p + 1 : ℝ) / 2) := by
  have h := BSpline.mem_Ico_of_basis_ne_zero (monotone_centeredKnot p) hx
  rwa [centeredKnot_zero, centeredKnot_succ] at h

/-- Compact support vanishing: `centeredBSpline p x = 0` outside
`Set.Ico (-((p + 1 : ℝ) / 2)) ((p + 1 : ℝ) / 2)`. -/
theorem centeredBSpline_eq_zero_of_notMem {p : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ico (-((p + 1 : ℝ) / 2)) ((p + 1 : ℝ) / 2)) :
    centeredBSpline p x = 0 := by
  apply BSpline.basis_eq_zero_of_notMem (monotone_centeredKnot p)
  rwa [centeredKnot_zero, centeredKnot_succ]

/-- Explicit indicator formula for the degree-`0` centered cardinal B-spline. -/
theorem centeredBSpline_zero_apply (x : ℝ) :
    centeredBSpline 0 x = if -(1 / 2 : ℝ) ≤ x ∧ x < 1 / 2 then 1 else 0 := by
  rw [centeredBSpline_apply, BSpline.basis_zero_apply]
  norm_num

/-- At the origin `x = 0`, the degree-`0` centered cardinal B-spline equals `1`. -/
theorem centeredBSpline_zero_at_zero : centeredBSpline 0 0 = 1 := by
  rw [centeredBSpline_zero_apply]
  norm_num

/-- At the origin `x = 0`, the degree-`1` centered cardinal hat B-spline equals `1`. -/
theorem centeredBSpline_one_at_zero : centeredBSpline 1 0 = 1 := by
  rw [centeredBSpline_apply, BSpline.basis_succ_apply, BSpline.basis_zero_apply,
    BSpline.basis_zero_apply]
  norm_num

/-- Multivariate $d$-dimensional tensor-product centered cardinal B-spline window of degree `p`,
constructed via `BSpline.piTensorBasis`. -/
noncomputable def centeredBSplineND (d p : ℕ) (x : Fin d → ℝ) : ℝ :=
  BSpline.piTensorBasis (fun _ : Fin d ↦ fun _ : Unit ↦ centeredBSpline p) (fun _ ↦ ()) x

/-- Definitional product expansion of `Fourier.centeredBSplineND`. -/
theorem centeredBSplineND_def (d p : ℕ) :
    centeredBSplineND d p = fun x ↦ ∏ r : Fin d, centeredBSpline p (x r) :=
  rfl

/-- Pointwise evaluation of `Fourier.centeredBSplineND`. -/
@[simp, grind =]
theorem centeredBSplineND_apply (d p : ℕ) (x : Fin d → ℝ) :
    centeredBSplineND d p x = ∏ r : Fin d, centeredBSpline p (x r) :=
  rfl

/-- Bridge identity expressing `Fourier.centeredBSplineND` as `BSpline.piTensorBasis`. -/
theorem centeredBSplineND_eq_piTensorBasis (d p : ℕ) (x : Fin d → ℝ) :
    centeredBSplineND d p x =
      BSpline.piTensorBasis (fun _ : Fin d ↦ fun _ : Unit ↦ centeredBSpline p) (fun _ ↦ ()) x :=
  rfl

/-- Zero-dimensional tensor-product centered cardinal B-spline evaluates to `1`. -/
theorem centeredBSplineND_zero (p : ℕ) (x : Fin 0 → ℝ) : centeredBSplineND 0 p x = 1 :=
  rfl

/-- Global nonnegativity of `Fourier.centeredBSplineND d p x`. -/
theorem centeredBSplineND_nonneg (d p : ℕ) (x : Fin d → ℝ) : 0 ≤ centeredBSplineND d p x :=
  BSpline.piTensorBasis_nonneg (fun r _ ↦ centeredBSpline_nonneg p (x r)) (fun _ ↦ ())

/-- Global upper bound `centeredBSplineND d p x ≤ 1`. -/
theorem centeredBSplineND_le_one (d p : ℕ) (x : Fin d → ℝ) : centeredBSplineND d p x ≤ 1 :=
  BSpline.piTensorBasis_le_one (fun r _ ↦ centeredBSpline_nonneg p (x r))
    (fun r _ ↦ centeredBSpline_le_one p (x r)) (fun _ ↦ ())

/-- Coordinatewise half-open support containment for `Fourier.centeredBSplineND`: if
`centeredBSplineND d p x ≠ 0`, then `x r ∈ Set.Ico (-((p + 1 : ℝ) / 2)) ((p + 1 : ℝ) / 2)` for
every axis `r : Fin d`. -/
theorem mem_Ico_of_centeredBSplineND_ne_zero {d p : ℕ} {x : Fin d → ℝ}
    (hx : centeredBSplineND d p x ≠ 0) (r : Fin d) :
    x r ∈ Set.Ico (-((p + 1 : ℝ) / 2)) ((p + 1 : ℝ) / 2) := by
  by_contra hr
  apply hx
  rw [centeredBSplineND_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (centeredBSpline_eq_zero_of_notMem hr)

/-- Compact hypercube support vanishing for `Fourier.centeredBSplineND`: if `x` lies outside
`[-(p + 1) / 2, (p + 1) / 2)^d`, then `centeredBSplineND d p x = 0`. -/
theorem centeredBSplineND_eq_zero_of_notMem {d p : ℕ} {x : Fin d → ℝ}
    (hx : ¬ ∀ r : Fin d, x r ∈ Set.Ico (-((p + 1 : ℝ) / 2)) ((p + 1 : ℝ) / 2)) :
    centeredBSplineND d p x = 0 := by
  push Not at hx
  obtain ⟨r, hr⟩ := hx
  rw [centeredBSplineND_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (centeredBSpline_eq_zero_of_notMem hr)

end CenteredBSpline

/-! ### 2. Direct Multidimensional Nonequispaced DFT (NDFT) -/

section NDFT

/-- Centered signed frequency index `k ↦ (k.1 : ℤ) - (N / 2 : ℕ)` mapping `Fin N` onto
`[-⌊N / 2⌋, N - ⌊N / 2⌋) ∩ ℤ`. -/
def centeredFreq (N : ℕ) (j : Fin N) : ℤ :=
  (j.1 : ℤ) - (N / 2 : ℕ)

/-- Definitional expansion of `Fourier.centeredFreq`. -/
theorem centeredFreq_def (N : ℕ) :
    centeredFreq N = fun j ↦ (j.1 : ℤ) - (N / 2 : ℕ) :=
  rfl

/-- Pointwise evaluation of `Fourier.centeredFreq`. -/
@[simp, grind =]
theorem centeredFreq_apply (N : ℕ) (j : Fin N) :
    centeredFreq N j = (j.1 : ℤ) - (N / 2 : ℕ) :=
  rfl

/-- Exact lower and upper integer bounds for `Fourier.centeredFreq N j`. -/
theorem centeredFreq_bounds (N : ℕ) (j : Fin N) :
    -((N / 2 : ℕ) : ℤ) ≤ centeredFreq N j ∧ centeredFreq N j < ((N - N / 2 : ℕ) : ℤ) := by
  have hj := j.2
  rw [centeredFreq_apply]
  omega

/-- Symmetric frequency range `[-K, K)` for even bandwidth `N = 2 * K`. -/
theorem centeredFreq_even_bounds (K : ℕ) (j : Fin (2 * K)) :
    -(K : ℤ) ≤ centeredFreq (2 * K) j ∧ centeredFreq (2 * K) j < (K : ℤ) := by
  have hj := j.2
  rw [centeredFreq_apply]
  omega

/-- Exact $d$-dimensional nonequispaced discrete Fourier transform (NDFT) evaluating
`∑ k : Fin d → Fin N, y k * exp (2 * π * I * ∑ r, centeredFreq N (k r) * X j r)` at the `j`-th
node `X j : Fin d → ℝ`. -/
noncomputable def ndftND (d N n : ℕ) (X : Fin n → (Fin d → ℝ))
    (y : (Fin d → Fin N) → ℂ) (j : Fin n) : ℂ :=
  ∑ k : Fin d → Fin N,
    y k *
      Complex.exp
        (2 * Real.pi * Complex.I * (∑ r : Fin d, ((centeredFreq N (k r) : ℝ) * X j r)))

/-- Definitional expansion of `Fourier.ndftND`. -/
theorem ndftND_def (d N n : ℕ) (X : Fin n → (Fin d → ℝ)) (y : (Fin d → Fin N) → ℂ) :
    ndftND d N n X y = fun j ↦
      ∑ k : Fin d → Fin N,
        y k *
          Complex.exp
            (2 * Real.pi * Complex.I * (∑ r : Fin d, ((centeredFreq N (k r) : ℝ) * X j r))) :=
  rfl

/-- Pointwise evaluation of `Fourier.ndftND`. -/
@[simp, grind =]
theorem ndftND_apply (d N n : ℕ) (X : Fin n → (Fin d → ℝ))
    (y : (Fin d → Fin N) → ℂ) (j : Fin n) :
    ndftND d N n X y j =
      ∑ k : Fin d → Fin N,
        y k *
          Complex.exp
            (2 * Real.pi * Complex.I * (∑ r : Fin d, ((centeredFreq N (k r) : ℝ) * X j r))) :=
  rfl

/-- Vanishing of `Fourier.ndftND` on the zero frequency array. -/
@[simp]
theorem ndftND_zero_input (d N n : ℕ) (X : Fin n → (Fin d → ℝ)) :
    ndftND d N n X 0 = 0 := by
  ext j
  simp [ndftND_apply]

/-- Additivity of `Fourier.ndftND` in the Fourier coefficient array. -/
theorem ndftND_add (d N n : ℕ) (X : Fin n → (Fin d → ℝ))
    (y₁ y₂ : (Fin d → Fin N) → ℂ) :
    ndftND d N n X (y₁ + y₂) = ndftND d N n X y₁ + ndftND d N n X y₂ := by
  ext j
  simp only [ndftND_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `Fourier.ndftND`. -/
theorem ndftND_smul (d N n : ℕ) (X : Fin n → (Fin d → ℝ))
    (c : ℂ) (y : (Fin d → Fin N) → ℂ) :
    ndftND d N n X (c • y) = c • ndftND d N n X y := by
  ext j
  simp only [ndftND_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Zero-dimensional NDFT evaluates at the unique empty multi-index `Fin.elim0`. -/
theorem ndftND_dim_zero (N n : ℕ) (X : Fin n → (Fin 0 → ℝ))
    (y : (Fin 0 → Fin N) → ℂ) (j : Fin n) :
    ndftND 0 N n X y j = y Fin.elim0 := by
  rw [ndftND_apply]
  rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Fin N)
    (fun k hk ↦ absurd (Subsingleton.elim k Fin.elim0) hk)]
  simp

end NDFT

/-! ### 3. Three-Step Cardinal B-Spline NFFT and Operation Count -/

section NFFT

/-- Local integer grid window of width `p + 1` around `y : ℝ`:
`s ↦ ⌊y - (p + 1) / 2⌋ + 1 + s`. Captures all integer shifts `μ` at which
`centeredBSpline p (y - μ)` can be nonzero. -/
noncomputable def nfftLocalWindow (p : ℕ) (y : ℝ) (s : Fin (p + 1)) : ℤ :=
  ⌊y - ((p + 1 : ℝ) / 2)⌋ + 1 + (s.1 : ℤ)

/-- Definitional expansion of `Fourier.nfftLocalWindow`. -/
theorem nfftLocalWindow_def (p : ℕ) (y : ℝ) :
    nfftLocalWindow p y = fun s ↦ ⌊y - ((p + 1 : ℝ) / 2)⌋ + 1 + (s.1 : ℤ) :=
  rfl

/-- Pointwise evaluation of `Fourier.nfftLocalWindow`. -/
@[simp, grind =]
theorem nfftLocalWindow_apply (p : ℕ) (y : ℝ) (s : Fin (p + 1)) :
    nfftLocalWindow p y s = ⌊y - ((p + 1 : ℝ) / 2)⌋ + 1 + (s.1 : ℤ) :=
  rfl

/-- Strict monotonicity of `Fourier.nfftLocalWindow p y` in the window offset `s : Fin (p + 1)`. -/
theorem nfftLocalWindow_strictMono (p : ℕ) (y : ℝ) : StrictMono (nfftLocalWindow p y) := by
  intro s₁ s₂ hs
  simp only [nfftLocalWindow_apply]
  omega

/-- Exact compact support truncation property: if an integer grid index `μ : ℤ` does not lie in
the `(p + 1)`-point local window `Fourier.nfftLocalWindow p y`, then
`centeredBSpline p (y - μ) = 0`. -/
theorem centeredBSpline_eq_zero_of_not_mem_nfftLocalWindow {p : ℕ} {y : ℝ} {μ : ℤ}
    (hμ : ∀ s : Fin (p + 1), nfftLocalWindow p y s ≠ μ) :
    centeredBSpline p (y - (μ : ℝ)) = 0 := by
  apply centeredBSpline_eq_zero_of_notMem
  rw [Set.mem_Ico, not_and_or, not_le, not_lt]
  let a : ℝ := y - ((p + 1 : ℝ) / 2)
  by_cases hlow : μ < ⌊a⌋ + 1
  · right
    have hle : (μ : ℝ) ≤ a := Int.le_floor.mp (by omega)
    have ha : a = y - ((p + 1 : ℝ) / 2) := rfl
    linarith
  · left
    have hge : ⌊a⌋ + 1 ≤ μ := by omega
    have hgt : ⌊a⌋ + 1 + (p + 1 : ℤ) ≤ μ := by
      by_contra hlt
      have hs : (μ - (⌊a⌋ + 1)).toNat < p + 1 := by omega
      let s₀ : Fin (p + 1) := ⟨(μ - (⌊a⌋ + 1)).toNat, hs⟩
      have hEq := hμ s₀
      have hs₀ : (((μ - (⌊a⌋ + 1)).toNat : ℕ) : ℤ) = μ - (⌊a⌋ + 1) :=
        Int.toNat_of_nonneg (by omega)
      rw [nfftLocalWindow_apply] at hEq
      dsimp only [s₀] at hEq
      have ha : ⌊y - ((p + 1 : ℝ) / 2)⌋ = ⌊a⌋ := rfl
      omega
    have hfloor : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
    have hcast : ((⌊a⌋ : ℝ) + 1) + ((p + 1 : ℕ) : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hgt
    have ha : a = y - ((p + 1 : ℝ) / 2) := rfl
    push_cast at hcast
    linarith

/-- Periodic wrapping of a centered frequency `k : Fin N` onto the oversampled FFT grid
`Fin (2 ^ L)` via `centeredFreq N k mod 2 ^ L`. -/
def centeredGridIndex (N L : ℕ) (k : Fin N) : Fin (2 ^ L) :=
  ⟨(centeredFreq N k % (2 ^ L : ℕ)).toNat, by
    have hpos : (0 : ℤ) < ((2 ^ L : ℕ) : ℤ) := by positivity
    have hmod_nonneg : 0 ≤ centeredFreq N k % ((2 ^ L : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
    have _ : centeredFreq N k % ((2 ^ L : ℕ) : ℤ) < ((2 ^ L : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ hpos
    omega⟩

/-- Definitional expansion of `Fourier.centeredGridIndex`. -/
theorem centeredGridIndex_def (N L : ℕ) :
    centeredGridIndex N L = fun k ↦
      ⟨(centeredFreq N k % (2 ^ L : ℕ)).toNat, by
        have hpos : (0 : ℤ) < ((2 ^ L : ℕ) : ℤ) := by positivity
        have hmod_nonneg : 0 ≤ centeredFreq N k % ((2 ^ L : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
        have _ : centeredFreq N k % ((2 ^ L : ℕ) : ℤ) < ((2 ^ L : ℕ) : ℤ) :=
          Int.emod_lt_of_pos _ hpos
        omega⟩ :=
  rfl

/-- Value of `Fourier.centeredGridIndex N L k` in `ℕ`. -/
@[simp, grind =]
theorem centeredGridIndex_apply (N L : ℕ) (k : Fin N) :
    (centeredGridIndex N L k).1 = (centeredFreq N k % (2 ^ L : ℕ)).toNat :=
  rfl

/-- Injectivity of `Fourier.centeredGridIndex N L` whenever `N ≤ 2 ^ L` (no aliasing on the
oversampled grid). -/
theorem centeredGridIndex_injective {N L : ℕ} (hNL : N ≤ 2 ^ L) :
    Function.Injective (centeredGridIndex N L) := by
  intro k₁ k₂ heq
  have hval : (centeredGridIndex N L k₁).1 = (centeredGridIndex N L k₂).1 :=
    congrArg Fin.val heq
  rw [centeredGridIndex_apply, centeredGridIndex_apply] at hval
  have hpos : (0 : ℤ) < ((2 ^ L : ℕ) : ℤ) := by positivity
  have h1_nonneg : 0 ≤ centeredFreq N k₁ % ((2 ^ L : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
  have h2_nonneg : 0 ≤ centeredFreq N k₂ % ((2 ^ L : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
  have hmod_eq : centeredFreq N k₁ % ((2 ^ L : ℕ) : ℤ) = centeredFreq N k₂ % ((2 ^ L : ℕ) : ℤ) := by
    omega
  have hdvd : ((2 ^ L : ℕ) : ℤ) ∣ centeredFreq N k₁ - centeredFreq N k₂ :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq)
  rw [centeredFreq_apply, centeredFreq_apply] at hdvd
  have hdiff : ((2 ^ L : ℕ) : ℤ) ∣ (k₁.1 : ℤ) - (k₂.1 : ℤ) := by
    convert hdvd using 1
    ring
  obtain ⟨q, hq⟩ := hdiff
  have hk₁ : (k₁.1 : ℤ) < (N : ℤ) := by exact_mod_cast k₁.2
  have hk₂ : (k₂.1 : ℤ) < (N : ℤ) := by exact_mod_cast k₂.2
  have hNLZ : (N : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast hNL
  have hq0 : q = 0 := by nlinarith
  have hk_eq : (k₁.1 : ℤ) = (k₂.1 : ℤ) := by rw [hq0, mul_zero] at hq; omega
  ext
  exact Int.ofNat.inj hk_eq

/-- Periodic wrapping of the `s`-th local window index around `y : ℝ` onto `Fin (2 ^ L)`. -/
noncomputable def nfftWindowGridIndex (L p : ℕ) (y : ℝ) (s : Fin (p + 1)) : Fin (2 ^ L) :=
  ⟨(nfftLocalWindow p y s % (2 ^ L : ℕ)).toNat, by
    have hpos : (0 : ℤ) < ((2 ^ L : ℕ) : ℤ) := by positivity
    have hmod_nonneg : 0 ≤ nfftLocalWindow p y s % ((2 ^ L : ℕ) : ℤ) :=
      Int.emod_nonneg _ hpos.ne'
    have _ : nfftLocalWindow p y s % ((2 ^ L : ℕ) : ℤ) < ((2 ^ L : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ hpos
    omega⟩

/-- Definitional expansion of `Fourier.nfftWindowGridIndex`. -/
theorem nfftWindowGridIndex_def (L p : ℕ) (y : ℝ) :
    nfftWindowGridIndex L p y = fun s ↦
      ⟨(nfftLocalWindow p y s % (2 ^ L : ℕ)).toNat, by
        have hpos : (0 : ℤ) < ((2 ^ L : ℕ) : ℤ) := by positivity
        have hmod_nonneg : 0 ≤ nfftLocalWindow p y s % ((2 ^ L : ℕ) : ℤ) :=
          Int.emod_nonneg _ hpos.ne'
        have _ : nfftLocalWindow p y s % ((2 ^ L : ℕ) : ℤ) < ((2 ^ L : ℕ) : ℤ) :=
          Int.emod_lt_of_pos _ hpos
        omega⟩ :=
  rfl

/-- Value of `Fourier.nfftWindowGridIndex L p y s` in `ℕ`. -/
@[simp, grind =]
theorem nfftWindowGridIndex_apply (L p : ℕ) (y : ℝ) (s : Fin (p + 1)) :
    (nfftWindowGridIndex L p y s).1 = (nfftLocalWindow p y s % (2 ^ L : ℕ)).toNat :=
  rfl

/-- Step 1 of the NFFT: frequency-domain deconvolution scaling `y k ↦ c k * y k` combined with
zero-padded periodic embedding onto the oversampled `(Fin d → Fin (2 ^ L))` grid. -/
def nfftZeroPad (d N L : ℕ) (c : (Fin d → Fin N) → ℂ) (y : (Fin d → Fin N) → ℂ)
    (l : Fin d → Fin (2 ^ L)) : ℂ :=
  ∑ k : Fin d → Fin N, if (∀ r : Fin d, centeredGridIndex N L (k r) = l r) then c k * y k else 0

/-- Definitional expansion of `Fourier.nfftZeroPad`. -/
theorem nfftZeroPad_def (d N L : ℕ) (c : (Fin d → Fin N) → ℂ) (y : (Fin d → Fin N) → ℂ) :
    nfftZeroPad d N L c y = fun l ↦
      ∑ k : Fin d → Fin N,
        if (∀ r : Fin d, centeredGridIndex N L (k r) = l r) then c k * y k else 0 :=
  rfl

/-- Pointwise evaluation of `Fourier.nfftZeroPad`. -/
@[simp, grind =]
theorem nfftZeroPad_apply (d N L : ℕ) (c : (Fin d → Fin N) → ℂ) (y : (Fin d → Fin N) → ℂ)
    (l : Fin d → Fin (2 ^ L)) :
    nfftZeroPad d N L c y l =
      ∑ k : Fin d → Fin N,
        if (∀ r : Fin d, centeredGridIndex N L (k r) = l r) then c k * y k else 0 :=
  rfl

/-- Vanishing of `Fourier.nfftZeroPad` on zero input. -/
@[simp]
theorem nfftZeroPad_zero (d N L : ℕ) (c : (Fin d → Fin N) → ℂ) :
    nfftZeroPad d N L c 0 = 0 := by
  ext l
  simp [nfftZeroPad_apply]

/-- Additivity of `Fourier.nfftZeroPad` in `y`. -/
theorem nfftZeroPad_add (d N L : ℕ) (c : (Fin d → Fin N) → ℂ)
    (y₁ y₂ : (Fin d → Fin N) → ℂ) :
    nfftZeroPad d N L c (y₁ + y₂) = nfftZeroPad d N L c y₁ + nfftZeroPad d N L c y₂ := by
  ext l
  simp only [nfftZeroPad_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Complex scalar homogeneity of `Fourier.nfftZeroPad` in `y`. -/
theorem nfftZeroPad_smul (d N L : ℕ) (c : (Fin d → Fin N) → ℂ)
    (a : ℂ) (y : (Fin d → Fin N) → ℂ) :
    nfftZeroPad d N L c (a • y) = a • nfftZeroPad d N L c y := by
  ext l
  simp only [nfftZeroPad_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Non-aliasing evaluation of `Fourier.nfftZeroPad`: when `N ≤ 2 ^ L`, evaluating at the wrapped
grid multi-index `r ↦ centeredGridIndex N L (k r)` recovers `c k * y k` identically. -/
theorem nfftZeroPad_centeredGridIndex {d N L : ℕ} (hNL : N ≤ 2 ^ L)
    (c : (Fin d → Fin N) → ℂ) (y : (Fin d → Fin N) → ℂ) (k : Fin d → Fin N) :
    nfftZeroPad d N L c y (fun r ↦ centeredGridIndex N L (k r)) = c k * y k := by
  rw [nfftZeroPad_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    have hnot : ¬ ∀ r : Fin d, centeredGridIndex N L (k' r) = centeredGridIndex N L (k r) := by
      intro hall
      exact hk' (funext fun r ↦ centeredGridIndex_injective hNL (hall r))
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

/-- Canonical reciprocal cardinal B-spline Fourier deconvolution weights
`c_k = ∏ r, (sinc (π * centeredFreq N (k r) / 2 ^ L)) ^ (-(p + 1))` (with `1` at zero frequency),
guarded against division by zero. -/
noncomputable def nfftDeconvCoeff (d N L p : ℕ) (k : Fin d → Fin N) : ℂ :=
  ∏ r : Fin d,
    let ξ : ℝ := (centeredFreq N (k r) : ℝ) / (2 ^ L : ℝ)
    let hatPhi : ℝ := if ξ = 0 then 1 else (Real.sin (Real.pi * ξ) / (Real.pi * ξ)) ^ (p + 1)
    if hatPhi = 0 then 0 else ((hatPhi : ℂ))⁻¹

/-- Definitional expansion of `Fourier.nfftDeconvCoeff`. -/
theorem nfftDeconvCoeff_def (d N L p : ℕ) :
    nfftDeconvCoeff d N L p = fun k ↦
      ∏ r : Fin d,
        let ξ : ℝ := (centeredFreq N (k r) : ℝ) / (2 ^ L : ℝ)
        let hatPhi : ℝ := if ξ = 0 then 1 else (Real.sin (Real.pi * ξ) / (Real.pi * ξ)) ^ (p + 1)
        if hatPhi = 0 then 0 else ((hatPhi : ℂ))⁻¹ :=
  rfl

/-- Pointwise evaluation of `Fourier.nfftDeconvCoeff`. -/
@[simp, grind =]
theorem nfftDeconvCoeff_apply (d N L p : ℕ) (k : Fin d → Fin N) :
    nfftDeconvCoeff d N L p k =
      ∏ r : Fin d,
        let ξ : ℝ := (centeredFreq N (k r) : ℝ) / (2 ^ L : ℝ)
        let hatPhi : ℝ := if ξ = 0 then 1 else (Real.sin (Real.pi * ξ) / (Real.pi * ξ)) ^ (p + 1)
        if hatPhi = 0 then 0 else ((hatPhi : ℂ))⁻¹ :=
  rfl

/-- Three-step multidimensional cardinal B-spline nonequispaced fast Fourier transform (NFFT):
1. Deconvolve and zero-pad `y` onto `(Fin d → Fin (2 ^ L))` via `Fourier.nfftZeroPad`.
2. Apply the oversampled $d$-dimensional radix-2 FFT `Fourier.cooleyTukeyFFTND d L`.
3. Evaluate the sparse `(p + 1)^d`-point spatial interpolation sum at each node `X j` weighted by
   `Fourier.centeredBSplineND`. -/
noncomputable def nfftND (d N L p n : ℕ) (c : (Fin d → Fin N) → ℂ)
    (X : Fin n → (Fin d → ℝ)) (y : (Fin d → Fin N) → ℂ) (j : Fin n) : ℂ :=
  let gHat := cooleyTukeyFFTND d L (nfftZeroPad d N L c y)
  ∑ s : Fin d → Fin (p + 1),
    gHat (fun r ↦ nfftWindowGridIndex L p ((2 ^ L : ℝ) * X j r) (s r)) *
      (centeredBSplineND d p
        (fun r ↦
          (2 ^ L : ℝ) * X j r - (nfftLocalWindow p ((2 ^ L : ℝ) * X j r) (s r) : ℝ)) : ℂ)

/-- Definitional expansion of `Fourier.nfftND`. -/
theorem nfftND_def (d N L p n : ℕ) (c : (Fin d → Fin N) → ℂ)
    (X : Fin n → (Fin d → ℝ)) (y : (Fin d → Fin N) → ℂ) :
    nfftND d N L p n c X y = fun j ↦
      let gHat := cooleyTukeyFFTND d L (nfftZeroPad d N L c y)
      ∑ s : Fin d → Fin (p + 1),
        gHat (fun r ↦ nfftWindowGridIndex L p ((2 ^ L : ℝ) * X j r) (s r)) *
          (centeredBSplineND d p
            (fun r ↦
              (2 ^ L : ℝ) * X j r - (nfftLocalWindow p ((2 ^ L : ℝ) * X j r) (s r) : ℝ)) : ℂ) :=
  rfl

/-- Pointwise evaluation of `Fourier.nfftND`. -/
@[simp, grind =]
theorem nfftND_apply (d N L p n : ℕ) (c : (Fin d → Fin N) → ℂ)
    (X : Fin n → (Fin d → ℝ)) (y : (Fin d → Fin N) → ℂ) (j : Fin n) :
    nfftND d N L p n c X y j =
      ∑ s : Fin d → Fin (p + 1),
        cooleyTukeyFFTND d L (nfftZeroPad d N L c y)
            (fun r ↦ nfftWindowGridIndex L p ((2 ^ L : ℝ) * X j r) (s r)) *
          (centeredBSplineND d p
            (fun r ↦
              (2 ^ L : ℝ) * X j r - (nfftLocalWindow p ((2 ^ L : ℝ) * X j r) (s r) : ℝ)) : ℂ) :=
  rfl

/-- Spectral equivalence replacing step 2 (`cooleyTukeyFFTND d L`) by `dftND d (2 ^ L)`. -/
theorem nfftND_eq_dftND (d N L p n : ℕ) (c : (Fin d → Fin N) → ℂ)
    (X : Fin n → (Fin d → ℝ)) (y : (Fin d → Fin N) → ℂ) (j : Fin n) :
    nfftND d N L p n c X y j =
      ∑ s : Fin d → Fin (p + 1),
        dftND d (2 ^ L) (nfftZeroPad d N L c y)
            (fun r ↦ nfftWindowGridIndex L p ((2 ^ L : ℝ) * X j r) (s r)) *
          (centeredBSplineND d p
            (fun r ↦
              (2 ^ L : ℝ) * X j r - (nfftLocalWindow p ((2 ^ L : ℝ) * X j r) (s r) : ℝ)) : ℂ) := by
  simp only [nfftND_apply, cooleyTukeyFFTND_eq_dftND]

/-- Vanishing of `Fourier.nfftND` on zero Fourier coefficients. -/
@[simp]
theorem nfftND_zero (d N L p n : ℕ) (c : (Fin d → Fin N) → ℂ) (X : Fin n → (Fin d → ℝ)) :
    nfftND d N L p n c X 0 = 0 := by
  ext j
  rw [nfftND_eq_dftND]
  simp [dftND_apply]

/-- Additivity of `Fourier.nfftND` in the Fourier coefficient vector `y`. -/
theorem nfftND_add (d N L p n : ℕ) (c : (Fin d → Fin N) → ℂ)
    (X : Fin n → (Fin d → ℝ)) (y₁ y₂ : (Fin d → Fin N) → ℂ) :
    nfftND d N L p n c X (y₁ + y₂) = nfftND d N L p n c X y₁ + nfftND d N L p n c X y₂ := by
  ext j
  simp only [nfftND_eq_dftND, nfftZeroPad_add, dftND_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `Fourier.nfftND` in `y`. -/
theorem nfftND_smul (d N L p n : ℕ) (c : (Fin d → Fin N) → ℂ)
    (X : Fin n → (Fin d → ℝ)) (a : ℂ) (y : (Fin d → Fin N) → ℂ) :
    nfftND d N L p n c X (a • y) = a • nfftND d N L p n c X y := by
  ext j
  simp only [nfftND_eq_dftND, nfftZeroPad_smul, dftND_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]

private lemma cexp_grid_mod_eq (N L : ℕ) (k : Fin N) (m : ℤ) :
    Complex.exp
        (2 * Real.pi * Complex.I *
          (((centeredGridIndex N L k).1 : ℝ) *
            (((m % (2 ^ L : ℕ)).toNat : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ))) =
      Complex.exp
        (2 * Real.pi * Complex.I *
          ((centeredFreq N k : ℝ) * ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)))) := by
  let M : ℤ := (2 ^ L : ℕ)
  have hpos : (0 : ℤ) < M := by positivity
  have hk_nonneg : 0 ≤ centeredFreq N k % M := Int.emod_nonneg _ hpos.ne'
  have hm_nonneg : 0 ≤ m % M := Int.emod_nonneg _ hpos.ne'
  let a : ℤ := centeredFreq N k % M
  let b : ℤ := m % M
  let q₁ : ℤ := centeredFreq N k / M
  let q₂ : ℤ := m / M
  have hk_eq : centeredFreq N k = a + M * q₁ := (Int.emod_add_mul_ediv _ _).symm
  have hm_eq : m = b + M * q₂ := (Int.emod_add_mul_ediv _ _).symm
  let q : ℤ := q₁ * b + a * q₂ + M * q₁ * q₂
  have hprod_int : centeredFreq N k * m = a * b + M * q := by
    calc
      centeredFreq N k * m = (a + M * q₁) * (b + M * q₂) := by rw [hk_eq, hm_eq]
      _ = a * b + M * q := by dsimp [q]; ring
  have h1 : (((centeredGridIndex N L k).1 : ℕ) : ℤ) = a := by
    rw [centeredGridIndex_apply]
    exact Int.toNat_of_nonneg hk_nonneg
  have h2 : (((m % (2 ^ L : ℕ)).toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hm_nonneg
  have h1C : ((centeredGridIndex N L k).1 : ℂ) = (a : ℂ) := by exact_mod_cast h1
  have h2C : (((m % ((2 : ℤ) ^ L)).toNat : ℕ) : ℂ) = (b : ℂ) := by exact_mod_cast h2
  have hprodC : (centeredFreq N k : ℂ) * (m : ℂ) = (a : ℂ) * (b : ℂ) + (M : ℂ) * (q : ℂ) := by
    exact_mod_cast hprod_int
  have h2L_ne : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
  have hexp :
      2 * Real.pi * Complex.I *
          ((centeredFreq N k : ℝ) * ((m : ℝ) / ((2 ^ L : ℕ) : ℝ))) =
        2 * Real.pi * Complex.I *
            (((centeredGridIndex N L k).1 : ℝ) *
              (((m % (2 ^ L : ℕ)).toNat : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ)) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    rw [h1C, h2C, ← mul_div_assoc, hprodC]
    dsimp [M]
    push_cast
    field_simp
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exactness of the degree-`0` cardinal B-spline NFFT on oversampled grid points: when `N ≤ 2 ^ L`,
`p = 0`, unit weights `c = fun _ ↦ 1`, and `X j r = (m j r : ℝ) / (2 ^ L : ℝ)` for integer grid
coordinates `m : Fin n → Fin d → ℤ`, `nfftND` equals `ndftND` identically. -/
theorem nfftND_eq_ndftND_of_degree_zero_grid {d N L n : ℕ} (hNL : N ≤ 2 ^ L)
    (m : Fin n → Fin d → ℤ) (y : (Fin d → Fin N) → ℂ) (j : Fin n) :
    nfftND d N L 0 n (fun _ ↦ 1) (fun i r ↦ (m i r : ℝ) / (2 ^ L : ℝ)) y j =
      ndftND d N n (fun i r ↦ (m i r : ℝ) / (2 ^ L : ℝ)) y j := by
  rw [nfftND_eq_dftND, ndftND_apply]
  have hSub : Subsingleton (Fin d → Fin (0 + 1)) :=
    ⟨fun s₁ s₂ ↦ funext fun r ↦ Fin.ext (by have := (s₁ r).2; have := (s₂ r).2; omega)⟩
  rw [Fintype.sum_eq_single (fun _ : Fin d ↦ (0 : Fin 1))
    (fun s hs ↦ absurd (Subsingleton.elim s _) hs)]
  have h2L_ne : (2 ^ L : ℝ) ≠ 0 := by positivity
  have hcoord : ∀ r : Fin d, (2 ^ L : ℝ) * ((m j r : ℝ) / (2 ^ L : ℝ)) = (m j r : ℝ) := fun r ↦ by
    field_simp
  have hwin : ∀ r : Fin d, nfftLocalWindow 0 (m j r : ℝ) 0 = m j r := by
    intro r
    rw [nfftLocalWindow_apply]
    have hfl : ⌊(m j r : ℝ) - (((0 : ℕ) + 1 : ℝ) / 2)⌋ = m j r - 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hfl]
    simp
  have hbs :
      centeredBSplineND d 0
        (fun r ↦
          (2 ^ L : ℝ) * ((m j r : ℝ) / (2 ^ L : ℝ)) -
            (nfftLocalWindow 0 ((2 ^ L : ℝ) * ((m j r : ℝ) / (2 ^ L : ℝ))) 0 : ℝ)) = 1 := by
    rw [centeredBSplineND_apply]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rw [hcoord r, hwin r, sub_self, centeredBSpline_zero_at_zero]
  rw [hbs, Complex.ofReal_one, mul_one, dftND_apply]
  let φ : (Fin d → Fin N) → (Fin d → Fin (2 ^ L)) := fun k r ↦ centeredGridIndex N L (k r)
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ hk
    exact funext fun r ↦ centeredGridIndex_injective hNL (congrFun hk r)
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin d → Fin N)).image φ))]
  · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hφ_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nfftZeroPad_centeredGridIndex hNL, one_mul]
    congr 1
    simp_rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hgrid :
        (nfftWindowGridIndex L 0 ((2 ^ L : ℝ) * ((m j r : ℝ) / (2 ^ L : ℝ))) 0).1 =
          (m j r % (2 ^ L : ℕ)).toNat := by
      rw [nfftWindowGridIndex_apply, hcoord r, hwin r]
    dsimp only [φ]
    rw [hgrid, Nat.cast_pow, Nat.cast_ofNat]
    simpa [Nat.cast_pow, Nat.cast_ofNat] using cexp_grid_mod_eq N L (k r) (m j r)
  · intro l _ hl
    have hzero : nfftZeroPad d N L (fun _ ↦ 1) y l = 0 := by
      rw [nfftZeroPad_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ ∀ r : Fin d, centeredGridIndex N L (k r) = l r := by
        intro hall
        apply hl
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, funext fun r ↦ hall r⟩
      simp [hnot]
    rw [hzero, zero_mul]

/-- Exact complex arithmetic operation count of the 3-step cardinal B-spline NFFT:
`N ^ d` deconvolution multiplications + `cooleyTukeyFFTNDOps d L` oversampled FFT operations +
`2 * p ^ d * n` spatial window multiply-adds (where `p` is the window support width and `n` is
the number of target nodes). -/
def nfftNDOps (d N L p n : ℕ) : ℕ :=
  N ^ d + cooleyTukeyFFTNDOps d L + 2 * p ^ d * n

/-- Definitional expansion of `Fourier.nfftNDOps`. -/
theorem nfftNDOps_def (d N L p n : ℕ) :
    nfftNDOps d N L p n = N ^ d + cooleyTukeyFFTNDOps d L + 2 * p ^ d * n :=
  rfl

/-- Zero-dimensional NFFT operation count collapses to `1 + 2 * n`. -/
@[simp]
theorem nfftNDOps_zero_dim (N L p n : ℕ) :
    nfftNDOps 0 N L p n = 1 + 2 * n := by
  simp [nfftNDOps]

/-- Logarithmic bound on the oversampling grid level: for `1 ≤ N` and `2 ^ L ≤ 2 * N`,
`L ≤ Nat.log 2 N + 1`. -/
theorem nfftNDOps_log_le {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ^ L ≤ 2 * N) :
    L ≤ Nat.log 2 N + 1 := by
  have hlog_mul : Nat.log 2 (N * 2) = Nat.log 2 N + 1 :=
    Nat.log_mul_base (b := 2) (n := N) (by norm_num) (by omega)
  have hlog_le : L ≤ Nat.log 2 (N * 2) :=
    Nat.le_log_of_pow_le (by norm_num) (by simpa [Nat.mul_comm] using hL)
  omega

/-- Explicit $\mathcal{O}_d(N^d \log N + p^d n)$ complexity bound for the 3-step cardinal B-spline
NFFT under oversampling `2 ^ L ≤ 2 * N` (`1 ≤ N`):
`nfftNDOps d N L p n ≤ (1 + 3 * d * 2 ^ d * (Nat.log 2 N + 1)) * N ^ d + 2 * p ^ d * n`. -/
theorem nfftNDOps_le (d N L p n : ℕ) (hN : 1 ≤ N) (hL : 2 ^ L ≤ 2 * N) :
    nfftNDOps d N L p n ≤ (1 + 3 * d * 2 ^ d * (Nat.log 2 N + 1)) * N ^ d + 2 * p ^ d * n := by
  rw [nfftNDOps_def]
  have hfft : cooleyTukeyFFTNDOps d L ≤ 3 * d * (2 ^ L) ^ d * L :=
    cooleyTukeyFFTNDOps_le d L
  have hpow : (2 ^ L) ^ d ≤ (2 * N) ^ d := Nat.pow_le_pow_left hL d
  have hlog : L ≤ Nat.log 2 N + 1 := nfftNDOps_log_le hN hL
  have hterm1 :
      3 * d * (2 ^ L) ^ d * L ≤ 3 * d * (2 * N) ^ d * (Nat.log 2 N + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) hlog
  have hterm2 :
      3 * d * (2 * N) ^ d * (Nat.log 2 N + 1) =
        (3 * d * 2 ^ d * (Nat.log 2 N + 1)) * N ^ d := by
    rw [mul_pow]
    ring
  have hsum :
      N ^ d + cooleyTukeyFFTNDOps d L ≤
        (1 + 3 * d * 2 ^ d * (Nat.log 2 N + 1)) * N ^ d := by
    calc
      N ^ d + cooleyTukeyFFTNDOps d L
          ≤ N ^ d + (3 * d * 2 ^ d * (Nat.log 2 N + 1)) * N ^ d :=
            Nat.add_le_add_left (hfft.trans (hterm1.trans_eq hterm2)) _
      _ = (1 + 3 * d * 2 ^ d * (Nat.log 2 N + 1)) * N ^ d := by ring
  exact Nat.add_le_add_right hsum _

end NFFT

/-! ### 4. Concrete Non-Equidistant Finite Witness -/

section Witnesses

private noncomputable def knot2 (j : ℕ) : ℝ :=
  (j : ℝ) - (((2 : ℕ) + 1 : ℝ) / 2)

private lemma centeredBSpline_two_eq (x : ℝ) :
    centeredBSpline 2 x = BSpline.basis knot2 2 0 x :=
  rfl

private lemma centeredBSpline_two_at_zero : centeredBSpline 2 0 = 3 / 4 := by
  rw [centeredBSpline_two_eq, BSpline.basis_succ_apply]
  have h1_0 : BSpline.basis knot2 1 0 0 = 1 / 2 := by
    rw [BSpline.basis_succ_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    norm_num [knot2]
  have h1_1 : BSpline.basis knot2 1 1 0 = 1 / 2 := by
    rw [BSpline.basis_succ_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    norm_num [knot2]
  rw [h1_0, h1_1]
  norm_num [knot2]

private lemma centeredBSpline_two_at_neg_one : centeredBSpline 2 (-1) = 1 / 8 := by
  rw [centeredBSpline_two_eq, BSpline.basis_succ_apply]
  have h1_0 : BSpline.basis knot2 1 0 (-1) = 1 / 2 := by
    rw [BSpline.basis_succ_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    norm_num [knot2]
  have h1_1 : BSpline.basis knot2 1 1 (-1) = 0 := by
    rw [BSpline.basis_succ_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    norm_num [knot2]
  rw [h1_0, h1_1]
  norm_num [knot2]

private lemma centeredBSpline_two_at_one : centeredBSpline 2 1 = 1 / 8 := by
  rw [centeredBSpline_two_eq, BSpline.basis_succ_apply]
  have h1_0 : BSpline.basis knot2 1 0 1 = 0 := by
    rw [BSpline.basis_succ_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    norm_num [knot2]
  have h1_1 : BSpline.basis knot2 1 1 1 = 1 / 2 := by
    rw [BSpline.basis_succ_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    norm_num [knot2]
  rw [h1_0, h1_1]
  norm_num [knot2]

/-- Concrete finite witness on `d = 1, N = 2, L = 2, p = 2, n = 2` with non-equidistant nodes
`X = ![0, 1 / 3]`: verifies exact quadratic B-spline partition of unity across the `3`-point local
window `nfftLocalWindow 2 0 = ![-1, 0, 1]` (`1/8 + 3/4 + 1/8 = 1`), exact evaluation
`nfftND 1 2 2 2 2 (fun _ ↦ 1) X (fun _ ↦ 1) 0 = 7 / 4` at `x₀ = 0`, and exact operation count
`nfftNDOps 1 2 2 2 2 = 22` satisfying the complexity bound `nfftNDOps_le`. -/
theorem exists_nfftND_witness :
    let X : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ 0, fun _ ↦ 1 / 3]
    (∀ s : Fin 3, nfftLocalWindow 2 0 s = (s.1 : ℤ) - 1) ∧
      (∑ s : Fin 3, centeredBSpline 2 (0 - (nfftLocalWindow 2 0 s : ℝ)) = 1) ∧
      nfftND 1 2 2 2 2 (fun _ ↦ 1) X (fun _ ↦ 1) 0 = 7 / 4 ∧
      nfftNDOps 1 2 2 2 2 = 22 ∧
      nfftNDOps 1 2 2 2 2 ≤
        (1 + 3 * 1 * 2 ^ 1 * (Nat.log 2 2 + 1)) * 2 ^ 1 + 2 * 2 ^ 1 * 2 := by
  intro X
  have hwin0 : ∀ s : Fin 3, nfftLocalWindow 2 0 s = (s.1 : ℤ) - 1 := by
    intro s
    rw [nfftLocalWindow_apply]
    have hfl : ⌊(0 : ℝ) - (((2 : ℕ) + 1 : ℝ) / 2)⌋ = -2 := by
      rw [Int.floor_eq_iff]
      constructor <;> norm_num
    rw [hfl]
    omega
  have hsum_bs : ∑ s : Fin 3, centeredBSpline 2 (0 - (nfftLocalWindow 2 0 s : ℝ)) = 1 := by
    simp_rw [hwin0]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, CharP.cast_eq_zero, Nat.cast_one,
      Nat.cast_ofNat]
    norm_num [-centeredBSpline_apply]
    rw [centeredBSpline_two_at_one, centeredBSpline_two_at_zero, centeredBSpline_two_at_neg_one]
    norm_num
  have hnfft0 : nfftND 1 2 2 2 2 (fun _ ↦ 1) X (fun _ ↦ 1) 0 = 7 / 4 := by
    rw [nfftND_eq_dftND]
    have hx0 : ∀ r : Fin 1, (2 ^ 2 : ℝ) * X 0 r = 0 := fun r ↦ by
      fin_cases r
      simp [X]
    simp_rw [hx0, hwin0]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _
      (fun s : Fin 3 ↦
        dftND 1 (2 ^ 2) (nfftZeroPad 1 2 2 (fun _ ↦ 1) (fun _ ↦ 1))
            (fun r ↦ nfftWindowGridIndex 2 2 0 s) *
          (centeredBSplineND 1 2 (fun r ↦ 0 - (((s.1 : ℤ) - 1 : ℤ) : ℝ)) : ℂ))
      (fun s ↦ by simp)]
    rw [Fin.sum_univ_three]
    have hpi_half : Complex.exp (2 * Real.pi * Complex.I * (1 / 4 : ℂ)) = Complex.I := by
      convert Complex.exp_pi_div_two_mul_I using 2
      ring
    have hpi_three_half :
        Complex.exp (2 * Real.pi * Complex.I * (3 / 4 : ℂ)) = -Complex.I := by
      have hexp :
          2 * Real.pi * Complex.I * (3 / 4 : ℂ) =
            Real.pi / 2 * Complex.I + Real.pi * Complex.I := by ring
      rw [hexp, Complex.exp_add_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    have hpi_zero : Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ)) = 1 := by simp
    simp only [dftND_apply, nfftZeroPad_apply, centeredBSplineND_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.prod_singleton, nfftWindowGridIndex_apply, hwin0,
      Fin.val_zero, Fin.val_one, Fin.val_two, CharP.cast_eq_zero, Nat.cast_one, Nat.cast_ofNat]
    have hsum14 : ∀ f : (Fin 1 → Fin (2 ^ 2)) → ℂ,
        ∑ x : Fin 1 → Fin (2 ^ 2), f x =
          f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) + f (fun _ ↦ 3) := fun f ↦ by
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin (2 ^ 2))).symm]
      simp only [Nat.reducePow, Fin.sum_univ_four, Equiv.funUnique_symm_apply]
      rfl
    have hsum12 : ∀ f : (Fin 1 → Fin 2) → ℂ,
        ∑ k : Fin 1 → Fin 2, f k = f (fun _ ↦ 0) + f (fun _ ↦ 1) := fun f ↦ by
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm, Fin.sum_univ_two]
      rfl
    simp only [hsum14, hsum12]
    norm_num [-centeredBSpline_apply]
    rw [centeredBSpline_two_at_one, centeredBSpline_two_at_zero, centeredBSpline_two_at_neg_one]
    have hpi_nine_quarter :
        Complex.exp (2 * Real.pi * Complex.I * (9 / 4 : ℂ)) = Complex.I := by
      have hexp :
          2 * Real.pi * Complex.I * (9 / 4 : ℂ) =
            Real.pi / 2 * Complex.I + (2 : ℕ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one,
        Complex.exp_pi_div_two_mul_I]
    norm_num [Fin.ext_iff, centeredGridIndex_apply, centeredFreq_apply, hpi_half, hpi_three_half,
      hpi_zero, hpi_nine_quarter]
    ring
  have hops_eq : nfftNDOps 1 2 2 2 2 = 22 := by
    simp [nfftNDOps]
  exact ⟨hwin0, hsum_bs, hnfft0, hops_eq, nfftNDOps_le 1 2 2 2 2 (by decide) (by decide)⟩

end Witnesses

end Fourier
