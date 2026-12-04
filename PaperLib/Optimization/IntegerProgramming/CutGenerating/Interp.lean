module

public import PaperLib.Analysis.Subadditive.PiecewiseAffine
public import PaperLib.Optimization.IntegerProgramming.CutGenerating.Basic

/-!
# Rational-Grid Piecewise Affine Interpolation for Cut-Generating Functions

Uniform rational-grid piecewise affine interpolation preserving strong minimality on
one-dimensional affine lattices $b + \mathbb{Z}$ and truncated affine lattices $b + \mathbb{Z}_+$,
together with periodic knot-set lifting for $1$-periodic piecewise affine functions:

1. **Rational-grid sampling and interpolation**: `subgroupSample` and `subgroupLinearInterp` built
   directly on `Subadditive.gridAffineInterp`, with exact nodal agreement on $\frac{1}{q}\mathbb{Z}$
   and $\mathbb{Z}$, rational breakpoint piecewise affineness, and preservation of $1$-periodicity,
   subadditivity, and reflection symmetry.
2. **Preservation of strong minimality and uniform approximation**:
   `isStronglyMinimalCGF_affineLattice_subgroupLinearInterp`,
   `isStronglyMinimalCGF_truncatedAffineLattice_subgroupLinearInterp`,
   `exists_isPiecewiseAffine_isStronglyMinimalCGF_affineLattice`, and
   `exists_isPiecewiseAffine_isStronglyMinimalCGF_truncatedAffineLattice`.
3. **Periodic knot-set lifting**: `exists_periodic_base_isKnotSet_of_periodic_one`,
   `exists_periodic_isKnotSet_of_periodic_one`, and
   `exists_periodic_rat_isKnotSet_of_periodic_one`.
4. **Examples on `gomoryTent`**: exact recovery at $q = 2$, rational piecewise affineness,
   strong-minimality preservation on both lattices, and grid-alignment sharpness at $q = 1$.

## Main declarations

All declarations live in `namespace PaperLib.Optimization.CutGenerating`:

* `subgroupSample`, `subgroupLinearInterp`, `subgroupLinearInterp_grid_node`,
  `subgroupLinearInterp_intCast`, `isPiecewiseAffineWith_subgroupLinearInterp`,
  `isPiecewiseAffine_subgroupLinearInterp`, `periodic_one_subgroupLinearInterp`,
  `subadditive_subgroupLinearInterp`, `subgroupLinearInterp_add_reflect_eq`.
* `isStronglyMinimalCGF_affineLattice_subgroupLinearInterp`,
  `isStronglyMinimalCGF_truncatedAffineLattice_subgroupLinearInterp`,
  `exists_isPiecewiseAffine_isStronglyMinimalCGF_affineLattice`,
  `exists_isPiecewiseAffine_isStronglyMinimalCGF_truncatedAffineLattice`.
* `exists_periodic_base_isKnotSet_of_periodic_one`, `exists_periodic_isKnotSet_of_periodic_one`,
  `exists_periodic_rat_isKnotSet_of_periodic_one`.
* `subgroupLinearInterp_two_gomoryTent`, `isPiecewiseAffineWith_gomoryTent`,
  `isPiecewiseAffine_gomoryTent`, `isStronglyMinimalCGF_affineLattice_interp_gomoryTent`,
  `isStronglyMinimalCGF_truncatedAffineLattice_interp_gomoryTent`,
  `subgroupLinearInterp_one_gomoryTent`,
  `not_isStronglyMinimalCGF_affineLattice_interp_one_gomoryTent`,
  `exists_periodic_rat_isKnotSet_gomoryTent`.
-/

public section

namespace PaperLib.Optimization.CutGenerating

open Set

/-! ### 1. Uniform rational-grid sampling and piecewise affine interpolation -/

section SubgroupInterpolation

/-- Sampled discrete profile $i \mapsto \varphi(i / q)$ of a real function
$\varphi : \mathbb{R} \to \mathbb{R}$ on the uniform rational grid $\frac{1}{q}\mathbb{Z}$
(returning $\varphi(0)$ at the degenerate parameter $q = 0$ via totalized division). -/
noncomputable def subgroupSample (q : ℕ) (φ : ℝ → ℝ) (i : ℤ) : ℝ :=
  φ ((i : ℝ) / (q : ℝ))

theorem subgroupSample_def (q : ℕ) (φ : ℝ → ℝ) (i : ℤ) :
    subgroupSample q φ i = φ ((i : ℝ) / (q : ℝ)) := by rfl

@[simp, grind =]
theorem subgroupSample_apply (q : ℕ) (φ : ℝ → ℝ) (i : ℤ) :
    subgroupSample q φ i = φ ((i : ℝ) / (q : ℝ)) := by rfl

/-- Uniform rational-grid piecewise affine interpolant of $\varphi : \mathbb{R} \to \mathbb{R}$ on
the grid $\frac{1}{q}\mathbb{Z}$, built via `Subadditive.gridAffineInterp` at step size $1 / q$
(collapsing to the constant value $\varphi(0)$ when $q = 0$). -/
noncomputable def subgroupLinearInterp (q : ℕ) (φ : ℝ → ℝ) : ℝ → ℝ :=
  Subadditive.gridAffineInterp (1 / (q : ℝ)) (subgroupSample q φ)

theorem subgroupLinearInterp_def (q : ℕ) (φ : ℝ → ℝ) :
    subgroupLinearInterp q φ =
      Subadditive.gridAffineInterp (1 / (q : ℝ)) (subgroupSample q φ) := by rfl

@[simp, grind =]
theorem subgroupLinearInterp_apply (q : ℕ) (φ : ℝ → ℝ) (r : ℝ) :
    subgroupLinearInterp q φ r =
      Subadditive.gridAffineInterp (1 / (q : ℝ)) (subgroupSample q φ) r := by rfl

/-- For $q > 0$, `subgroupLinearInterp q φ` agrees with $\varphi$ at every grid node $i / q$. -/
theorem subgroupLinearInterp_grid_node {q : ℕ} (hq : 0 < q) (φ : ℝ → ℝ) (i : ℤ) :
    subgroupLinearInterp q φ ((i : ℝ) / (q : ℝ)) = φ ((i : ℝ) / (q : ℝ)) := by
  have hstep : (1 / (q : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hq.ne')
  rw [subgroupLinearInterp_apply, ← mul_one_div (i : ℝ) (q : ℝ),
    Subadditive.gridAffineInterp_mul_intCast hstep, subgroupSample_apply, mul_one_div]

/-- For $q > 0$, `subgroupLinearInterp q φ` agrees with $\varphi$ at every integer
$z \in \mathbb{Z}$. -/
theorem subgroupLinearInterp_intCast {q : ℕ} (hq : 0 < q) (φ : ℝ → ℝ) (z : ℤ) :
    subgroupLinearInterp q φ (z : ℝ) = φ (z : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hz : (z : ℝ) = ((z * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
    push_cast
    field_simp [hq_ne]
  conv_lhs => rw [hz]
  rw [subgroupLinearInterp_grid_node hq φ (z * (q : ℤ)), ← hz]

/-- For $q > 0$, `subgroupLinearInterp q φ` is piecewise affine with rational breakpoints in
$\mathbb{Q} \subseteq \mathbb{R}$. -/
theorem isPiecewiseAffineWith_subgroupLinearInterp {q : ℕ} (hq : 0 < q) (φ : ℝ → ℝ) :
    Subadditive.IsPiecewiseAffineWith (Set.range (Rat.cast : ℚ → ℝ))
      (subgroupLinearInterp q φ) := by
  have hstep : 0 < 1 / (q : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hq)
  rw [subgroupLinearInterp_def]
  refine (Subadditive.isPiecewiseAffineWith_gridAffineInterp hstep (subgroupSample q φ)).mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨(i : ℚ) / (q : ℚ), by push_cast; ring⟩

/-- For $q > 0$, `subgroupLinearInterp q φ` is piecewise affine on $\mathbb{R}$. -/
theorem isPiecewiseAffine_subgroupLinearInterp {q : ℕ} (hq : 0 < q) (φ : ℝ → ℝ) :
    Subadditive.IsPiecewiseAffine (subgroupLinearInterp q φ) :=
  (isPiecewiseAffineWith_subgroupLinearInterp hq φ).isPiecewiseAffine

/-- If $q > 0$ and $\varphi : \mathbb{R} \to \mathbb{R}$ is $1$-periodic, then
`subgroupLinearInterp q φ` is $1$-periodic. -/
theorem periodic_one_subgroupLinearInterp {q : ℕ} (hq : 0 < q) {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) :
    Function.Periodic (subgroupLinearInterp q φ) 1 := by
  have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hu : ∀ i : ℤ, subgroupSample q φ (i + (q : ℤ)) = subgroupSample q φ i := fun i ↦ by
    rw [subgroupSample_apply, subgroupSample_apply, Int.cast_add, Int.cast_natCast, add_div,
      div_self hqR, hper]
  simpa only [subgroupLinearInterp_def, Int.cast_natCast] using
    Subadditive.periodic_one_gridAffineInterp_one_div hqZ hu

/-- If $\varphi : \mathbb{R} \to \mathbb{R}$ is subadditive, then `subgroupLinearInterp q φ` is
subadditive for every $q \in \mathbb{N}$. -/
theorem subadditive_subgroupLinearInterp (q : ℕ) {φ : ℝ → ℝ} (hsub : Subadditive φ) :
    Subadditive (subgroupLinearInterp q φ) := by
  rw [subgroupLinearInterp_def]
  refine Subadditive.subadditive_gridAffineInterp (1 / (q : ℝ)) fun i j ↦ ?_
  rw [subgroupSample_apply, subgroupSample_apply, subgroupSample_apply, Int.cast_add, add_div]
  exact hsub _ _

/-- If $q > 0$, $b = N / q$ with $N \in \mathbb{Z}$, and $\varphi(r) + \varphi(b - r) = c$ for
all $r \in \mathbb{R}$, then `subgroupLinearInterp q φ` satisfies the same reflection symmetry. -/
theorem subgroupLinearInterp_add_reflect_eq {q : ℕ} (hq : 0 < q) {N : ℤ} {b c : ℝ}
    (hb : b = (N : ℝ) / (q : ℝ)) {φ : ℝ → ℝ} (hsym : ∀ r : ℝ, φ r + φ (b - r) = c) (r : ℝ) :
    subgroupLinearInterp q φ r + subgroupLinearInterp q φ (b - r) = c := by
  have hstep : 0 < 1 / (q : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hq)
  have hb' : b = (N : ℝ) * (1 / (q : ℝ)) := by rw [hb, mul_one_div]
  rw [subgroupLinearInterp_apply, subgroupLinearInterp_apply, hb']
  refine Subadditive.gridAffineInterp_add_reflect_eq hstep (fun i ↦ ?_) r
  rw [subgroupSample_apply, subgroupSample_apply, Int.cast_sub, sub_div, ← hb]
  exact hsym _

end SubgroupInterpolation

/-! ### 2. Strong-minimality preservation and rational-grid approximation -/

section StrongMinimalityInterpolation

/-- If $q > 0$, $b = N / q$ with $N \in \mathbb{Z}$, and $\varphi : \mathbb{R} \to \mathbb{R}$ is
continuous with `scalarLift φ` strongly minimal for $b + \mathbb{Z}^1$, then
`scalarLift (subgroupLinearInterp q φ)` is also strongly minimal for $b + \mathbb{Z}^1$. -/
theorem isStronglyMinimalCGF_affineLattice_subgroupLinearInterp {q : ℕ} (hq : 0 < q) {N : ℤ}
    {b : ℝ} (hb : b = (N : ℝ) / (q : ℝ)) {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hsm : IsStronglyMinimalCGF (affineLattice (scalarConst b)) (scalarLift φ)) :
    IsStronglyMinimalCGF (affineLattice (scalarConst b))
      (scalarLift (subgroupLinearInterp q φ)) := by
  rcases (isStronglyMinimalCGF_affineLattice_iff
    (continuous_scalarLift_iff.mpr hcont)).mp hsm with ⟨hnn, hz, hsub, hsym⟩
  have hcont_pwl : Continuous (subgroupLinearInterp q φ) :=
    (isPiecewiseAffine_subgroupLinearInterp hq φ).continuous
  rw [isStronglyMinimalCGF_affineLattice_iff (continuous_scalarLift_iff.mpr hcont_pwl)]
  refine ⟨fun r ↦ ?_, fun z ↦ ?_,
    subadditive_scalarLift_iff.mpr
      (subadditive_subgroupLinearInterp q (subadditive_scalarLift_iff.mp hsub)),
    fun r ↦ ?_⟩
  · rw [scalarLift_apply, subgroupLinearInterp_apply]
    have hnn' : ∀ x, 0 ≤ φ x := fun x ↦ by
      simpa [scalarLift_scalarConst] using hnn (scalarConst x)
    exact (le_min (hnn' _) (hnn' _)).trans
      (Subadditive.min_le_gridAffineInterp (1 / (q : ℝ)) (subgroupSample q φ) (r 0))
  · rw [scalarLift_apply, intCastVec_apply, subgroupLinearInterp_intCast hq φ (z 0)]
    simpa [scalarLift_apply, intCastVec_apply] using hz z
  · have hsym' : ∀ x : ℝ, φ x + φ (b - x) = 1 := fun x ↦ by
      simpa [scalarLift_apply, scalarConst_apply] using hsym (scalarConst x)
    simpa [scalarLift_apply, scalarConst_apply] using
      subgroupLinearInterp_add_reflect_eq hq hb hsym' (r 0)

/-- If $q > 0$, $b \le 0$ satisfies $b = N / q$ with $N \in \mathbb{Z}$, and
$\varphi : \mathbb{R} \to \mathbb{R}$ is continuous with `scalarLift φ` strongly minimal for
$b + \mathbb{Z}_+^1$, then `scalarLift (subgroupLinearInterp q φ)` is also strongly minimal for
$b + \mathbb{Z}_+^1$. -/
theorem isStronglyMinimalCGF_truncatedAffineLattice_subgroupLinearInterp {q : ℕ} (hq : 0 < q)
    {N : ℤ} {b : ℝ} (hb_le : b ≤ 0) (hb : b = (N : ℝ) / (q : ℝ)) {φ : ℝ → ℝ}
    (hcont : Continuous φ)
    (hsm : IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst b)) (scalarLift φ)) :
    IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst b))
      (scalarLift (subgroupLinearInterp q φ)) := by
  have hb_vec : scalarConst b ≤ 0 := scalarConst_le_zero_iff.mpr hb_le
  rcases (isStronglyMinimalCGF_truncatedAffineLattice_iff hb_vec
    (continuous_scalarLift_iff.mpr hcont)).mp hsm with ⟨h0, hneg1, hsub, hsym⟩
  have hcont_pwl : Continuous (subgroupLinearInterp q φ) :=
    (isPiecewiseAffine_subgroupLinearInterp hq φ).continuous
  rw [isStronglyMinimalCGF_truncatedAffineLattice_iff hb_vec
    (continuous_scalarLift_iff.mpr hcont_pwl)]
  refine ⟨?_, fun i ↦ ?_,
    subadditive_scalarLift_iff.mpr
      (subadditive_subgroupLinearInterp q (subadditive_scalarLift_iff.mp hsub)),
    fun r ↦ ?_⟩
  · simpa [scalarLift_apply] using
      (subgroupLinearInterp_intCast hq φ 0).trans (by simpa [scalarLift_apply] using h0)
  · fin_cases i
    simpa [scalarLift_apply] using
      (subgroupLinearInterp_intCast hq φ (-1)).trans (by simpa [scalarLift_apply] using hneg1 0)
  · have hsym' : ∀ x : ℝ, φ x + φ (b - x) = 1 := fun x ↦ by
      simpa [scalarLift_apply, scalarConst_apply] using hsym (scalarConst x)
    simpa [scalarLift_apply, scalarConst_apply] using
      subgroupLinearInterp_add_reflect_eq hq hb hsym' (r 0)

private lemma uniformContinuous_of_continuous_subadditive {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hsub : Subadditive φ) (h0 : φ 0 = 0) : UniformContinuous φ := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  have h1 : |φ (x - y)| < ε := by
    simpa [Real.dist_eq, h0] using hball (x := x - y) (by simpa [Real.dist_eq] using hxy)
  have h2 : |φ (y - x)| < ε := by
    simpa [Real.dist_eq, h0] using
      hball (x := y - x) (by simpa [Real.dist_eq, abs_sub_comm] using hxy)
  exact (hsub.abs_sub_le_max x y).trans_lt (max_lt h1 h2)

private lemma exists_grid_denom_and_approx (b : ℚ) {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ}
    (huc : UniformContinuous φ) :
    ∃ q : ℕ, 0 < q ∧ (∃ N : ℤ, (b : ℝ) = (N : ℝ) / (q : ℝ)) ∧
      ∀ r : ℝ, |φ r - subgroupLinearInterp q φ r| ≤ ε := by
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ₀)
  let q : ℕ := (m + 1) * b.den
  have hq_pos : 0 < q := Nat.mul_pos (Nat.succ_pos m) b.den_pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hden_ge : (1 : ℝ) ≤ (b.den : ℝ) := by exact_mod_cast b.den_pos
  have hq_gt : 1 / δ₀ < (q : ℝ) := by
    have hm1 : 1 / δ₀ < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmul : ((m + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by dsimp only [q]; push_cast; nlinarith
    linarith
  have hstep_pos : 0 < 1 / (q : ℝ) := one_div_pos.mpr hqR_pos
  have hstep_lt : 1 / (q : ℝ) < δ₀ :=
    (div_lt_iff₀ hqR_pos).mpr (by linarith [(div_lt_iff₀ hδ₀).mp hq_gt])
  refine ⟨q, hq_pos, ⟨((m + 1 : ℕ) : ℤ) * b.num, ?_⟩, fun r ↦ ?_⟩
  · dsimp only [q]
    rw [Rat.cast_def]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd_ne : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_pos.ne'
    push_cast
    field_simp [hm_ne, hd_ne]
  · rw [abs_sub_comm, subgroupLinearInterp_apply]
    have hfun : subgroupSample q φ = fun i : ℤ ↦ φ ((i : ℝ) * (1 / (q : ℝ))) := by
      ext i
      rw [subgroupSample_apply, mul_one_div]
    rw [hfun]
    refine Subadditive.abs_gridAffineInterp_sample_sub_le hstep_pos (fun x y hxy ↦ ?_) r
    have hlt : dist x y < δ₀ := by rw [Real.dist_eq]; linarith
    exact Real.dist_eq (φ x) (φ y) ▸ (hmod hlt).le

/-- Rational-grid piecewise affine approximation of continuous strongly minimal cut-generating
functions on a one-dimensional rational affine lattice $b + \mathbb{Z}^1$: for $b \in \mathbb{Q}$,
continuous $\varphi : \mathbb{R} \to \mathbb{R}$ with `scalarLift φ` strongly minimal for
$(b : \mathbb{R}) + \mathbb{Z}^1$, and $\varepsilon > 0$, there exists a rational-breakpoint
piecewise affine function $\varphi_{\mathrm{pwl}}$ whose lift is strongly minimal for
$(b : \mathbb{R}) + \mathbb{Z}^1$ and satisfies $|\varphi(r) - \varphi_{\mathrm{pwl}}(r)| \le
\varepsilon$ for all $r \in \mathbb{R}$. -/
theorem exists_isPiecewiseAffine_isStronglyMinimalCGF_affineLattice (b : ℚ) {φ : ℝ → ℝ}
    (hcont : Continuous φ)
    (hsm : IsStronglyMinimalCGF (affineLattice (scalarConst (b : ℝ))) (scalarLift φ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φPwl : ℝ → ℝ,
      Subadditive.IsPiecewiseAffineWith (Set.range (Rat.cast : ℚ → ℝ)) φPwl ∧
      Subadditive.IsPiecewiseAffine φPwl ∧
      IsStronglyMinimalCGF (affineLattice (scalarConst (b : ℝ))) (scalarLift φPwl) ∧
      ∀ r : ℝ, |φ r - φPwl r| ≤ ε := by
  rcases (isStronglyMinimalCGF_affineLattice_iff
    (continuous_scalarLift_iff.mpr hcont)).mp hsm with ⟨_, hz, hsub, _⟩
  have huc : UniformContinuous φ := uniformContinuous_of_continuous_subadditive hcont
    (subadditive_scalarLift_iff.mp hsub) (by simpa [scalarLift_apply] using hz 0)
  obtain ⟨q, hq, ⟨N, hN⟩, happrox⟩ := exists_grid_denom_and_approx b hε huc
  exact ⟨subgroupLinearInterp q φ, isPiecewiseAffineWith_subgroupLinearInterp hq φ,
    isPiecewiseAffine_subgroupLinearInterp hq φ,
    isStronglyMinimalCGF_affineLattice_subgroupLinearInterp hq hN hcont hsm, happrox⟩

/-- Rational-grid piecewise affine approximation of continuous strongly minimal cut-generating
functions on a one-dimensional rational truncated affine lattice $b + \mathbb{Z}_+^1$ ($b \le 0$):
for $b \in \mathbb{Q}$ with $(b : \mathbb{R}) \le 0$, continuous $\varphi : \mathbb{R} \to
\mathbb{R}$ with `scalarLift φ` strongly minimal for $(b : \mathbb{R}) + \mathbb{Z}_+^1$, and
$\varepsilon > 0$, there exists a rational-breakpoint piecewise affine function
$\varphi_{\mathrm{pwl}}$ whose lift is strongly minimal for $(b : \mathbb{R}) + \mathbb{Z}_+^1$
and satisfies $|\varphi(r) - \varphi_{\mathrm{pwl}}(r)| \le \varepsilon$ for all
$r \in \mathbb{R}$. -/
theorem exists_isPiecewiseAffine_isStronglyMinimalCGF_truncatedAffineLattice (b : ℚ)
    (hb : (b : ℝ) ≤ 0) {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hsm : IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst (b : ℝ))) (scalarLift φ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φPwl : ℝ → ℝ,
      Subadditive.IsPiecewiseAffineWith (Set.range (Rat.cast : ℚ → ℝ)) φPwl ∧
      Subadditive.IsPiecewiseAffine φPwl ∧
      IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst (b : ℝ))) (scalarLift φPwl) ∧
      ∀ r : ℝ, |φ r - φPwl r| ≤ ε := by
  have hb_vec : scalarConst (b : ℝ) ≤ 0 := scalarConst_le_zero_iff.mpr hb
  rcases (isStronglyMinimalCGF_truncatedAffineLattice_iff hb_vec
    (continuous_scalarLift_iff.mpr hcont)).mp hsm with ⟨h0, _, hsub, _⟩
  have huc : UniformContinuous φ := uniformContinuous_of_continuous_subadditive hcont
    (subadditive_scalarLift_iff.mp hsub) (by simpa [scalarLift_apply] using h0)
  obtain ⟨q, hq, ⟨N, hN⟩, happrox⟩ := exists_grid_denom_and_approx b hε huc
  exact ⟨subgroupLinearInterp q φ, isPiecewiseAffineWith_subgroupLinearInterp hq φ,
    isPiecewiseAffine_subgroupLinearInterp hq φ,
    isStronglyMinimalCGF_truncatedAffineLattice_subgroupLinearInterp hq hb hN hcont hsm,
    happrox⟩

end StrongMinimalityInterpolation

/-! ### 3. Periodic knot-set lifting for 1-periodic piecewise affine functions -/

section PeriodicKnotLifting

/-- Every $1$-periodic function $\varphi : \mathbb{R} \to \mathbb{R}$ satisfying
`IsPiecewiseAffineWith B φ` admits a finite base set $F_0 \subseteq [0, 1) \cap (\{0\} \cup B)$
containing $0$ whose $\mathbb{Z}$-translates $F_0 + \mathbb{Z}$ form a knot set of breakpoints for
$\varphi$. -/
theorem exists_periodic_base_isKnotSet_of_periodic_one {B : Set ℝ} {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) (hφ : Subadditive.IsPiecewiseAffineWith B φ) :
    ∃ F₀ : Set ℝ, F₀.Finite ∧ (0 : ℝ) ∈ F₀ ∧ F₀ ⊆ Set.Ico 0 1 ∧ F₀ ⊆ insert (0 : ℝ) B ∧
      Subadditive.IsKnotSet {x : ℝ | ∃ u ∈ F₀, ∃ k : ℤ, x = u + (k : ℝ)} ∧
      Subadditive.IsPiecewiseAffineWith {x : ℝ | ∃ u ∈ F₀, ∃ k : ℤ, x = u + (k : ℝ)} φ := by
  rcases hφ.exists_isKnotSet_subset with ⟨U₀, hU₀B, hU₀, hU₀φ⟩
  let F₁ : Set ℝ := (U₀ ∩ Set.Icc 0 1) ∪ ({0, 1} : Set ℝ)
  let F₀ : Set ℝ := F₁ \ {1}
  have hF₁_fin : F₁.Finite :=
    ((Subadditive.isKnotSet_iff.mp hU₀).1 (Set.Icc 0 1) (Metric.isBounded_Icc 0 1)).union
      ((Set.finite_singleton 1).insert 0)
  have hF₀_fin : F₀.Finite := hF₁_fin.sdiff
  have h0_mem : (0 : ℝ) ∈ F₀ := ⟨Or.inr (Or.inl rfl), by norm_num⟩
  have hF₀_Ico : F₀ ⊆ Set.Ico 0 1 := by
    rintro x ⟨⟨_, hx⟩ | rfl | hx1, hx_ne1⟩
    · exact ⟨hx.1, lt_of_le_of_ne hx.2 hx_ne1⟩
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact False.elim (hx_ne1 hx1)
  have hF₀_subB : F₀ ⊆ insert (0 : ℝ) B := by
    rintro x ⟨⟨hxU₀, _⟩ | rfl | hx1, hx_ne1⟩
    · exact mem_insert_of_mem 0 (hU₀B hxU₀)
    · exact mem_insert 0 B
    · exact False.elim (hx_ne1 hx1)
  have hshift_eq : {x : ℝ | ∃ u ∈ F₀, ∃ k : ℤ, x = u + (k : ℝ)} =
      {x : ℝ | ∃ u ∈ F₁, ∃ k : ℤ, x = u + (k : ℝ)} := by
    ext x
    refine ⟨fun ⟨u, hu, k, hx⟩ ↦ ⟨u, hu.1, k, hx⟩, fun ⟨u, hu, k, hx⟩ ↦ ?_⟩
    by_cases hu1 : u = 1
    · exact ⟨0, h0_mem, k + 1, by rw [hx, hu1]; push_cast; ring⟩
    · exact ⟨u, ⟨hu, hu1⟩, k, hx⟩
  have hknot : Subadditive.IsKnotSet {x : ℝ | ∃ u ∈ F₀, ∃ k : ℤ, x = u + (k : ℝ)} := by
    simpa only [mul_one] using Subadditive.isKnotSet_periodic_finite hF₀_fin ⟨0, h0_mem⟩ zero_lt_one
  have hpwa :
      Subadditive.IsPiecewiseAffineWith {x : ℝ | ∃ u ∈ F₀, ∃ k : ℤ, x = u + (k : ℝ)} φ := by
    rw [hshift_eq]
    simpa only [F₁, mul_one] using
      hU₀φ.of_periodic_eqOn_Icc zero_lt_one hper (Set.eqOn_refl φ (Set.Icc 0 1))
  exact ⟨F₀, hF₀_fin, h0_mem, hF₀_Ico, hF₀_subB, hknot, hpwa⟩

/-- Every $1$-periodic function $\varphi : \mathbb{R} \to \mathbb{R}$ with
`IsPiecewiseAffineWith B φ` admits a $1$-periodic knot set $U \subseteq \mathbb{R}$ containing $0$
and all integers $\mathbb{Z}$ such that `IsPiecewiseAffineWith U φ`. -/
theorem exists_periodic_isKnotSet_of_periodic_one {B : Set ℝ} {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) (hφ : Subadditive.IsPiecewiseAffineWith B φ) :
    ∃ U : Set ℝ,
      Subadditive.IsKnotSet U ∧
      (0 : ℝ) ∈ U ∧
      (∀ z : ℤ, (z : ℝ) ∈ U) ∧
      (∀ x : ℝ, ∀ k : ℤ, x + (k : ℝ) ∈ U ↔ x ∈ U) ∧
      Subadditive.IsPiecewiseAffineWith U φ := by
  obtain ⟨F₀, _, h0, _, _, hknot, hpwa⟩ := exists_periodic_base_isKnotSet_of_periodic_one hper hφ
  refine ⟨{x : ℝ | ∃ u ∈ F₀, ∃ k : ℤ, x = u + (k : ℝ)}, hknot, ⟨0, h0, 0, by simp⟩,
    fun z ↦ ⟨0, h0, z, by simp⟩, fun x k ↦ ?_, hpwa⟩
  refine ⟨fun ⟨u, hu, m, hm⟩ ↦ ⟨u, hu, m - k, ?_⟩, fun ⟨u, hu, m, hm⟩ ↦ ⟨u, hu, m + k, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith

/-- Rational breakpoint variant of `exists_periodic_isKnotSet_of_periodic_one`: if $B \subseteq
\mathbb{Q}$, the lifted $1$-periodic knot set $U$ also satisfies $U \subseteq \mathbb{Q}$. -/
theorem exists_periodic_rat_isKnotSet_of_periodic_one {B : Set ℝ} {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) (hφ : Subadditive.IsPiecewiseAffineWith B φ)
    (hB : B ⊆ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ U : Set ℝ,
      Subadditive.IsKnotSet U ∧
      (0 : ℝ) ∈ U ∧
      (∀ z : ℤ, (z : ℝ) ∈ U) ∧
      (∀ x : ℝ, ∀ k : ℤ, x + (k : ℝ) ∈ U ↔ x ∈ U) ∧
      U ⊆ Set.range (Rat.cast : ℚ → ℝ) ∧
      Subadditive.IsPiecewiseAffineWith U φ := by
  obtain ⟨F₀, _, h0, _, hF₀B, hknot, hpwa⟩ := exists_periodic_base_isKnotSet_of_periodic_one hper hφ
  refine ⟨{x : ℝ | ∃ u ∈ F₀, ∃ k : ℤ, x = u + (k : ℝ)}, hknot, ⟨0, h0, 0, by simp⟩,
    fun z ↦ ⟨0, h0, z, by simp⟩, fun x k ↦ ?_, ?_, hpwa⟩
  · refine ⟨fun ⟨u, hu, m, hm⟩ ↦ ⟨u, hu, m - k, ?_⟩, fun ⟨u, hu, m, hm⟩ ↦ ⟨u, hu, m + k, ?_⟩⟩
    · push_cast; linarith
    · push_cast; linarith
  · rintro _ ⟨u, hu, k, rfl⟩
    rcases mem_insert_iff.mp (hF₀B hu) with rfl | huB
    · exact ⟨(k : ℚ), by simp⟩
    · rcases hB huB with ⟨q, rfl⟩
      exact ⟨q + (k : ℚ), by push_cast; rfl⟩

end PeriodicKnotLifting

/-! ### 4. Examples on `gomoryTent` -/

section GomoryTentWitnesses

private lemma gomoryTent_two_mul_int_div_two (k : ℤ) :
    gomoryTent (((2 * k : ℤ) : ℝ) / (2 : ℕ)) = 0 := by
  rw [show (((2 * k : ℤ) : ℝ) / (2 : ℕ)) = (k : ℝ) by push_cast; ring]
  exact gomoryTent_intCast k

private lemma gomoryTent_two_mul_int_add_one_div_two (k : ℤ) :
    gomoryTent (((2 * k + 1 : ℤ) : ℝ) / (2 : ℕ)) = 1 := by
  have hper : gomoryTent (((2 * k + 1 : ℤ) : ℝ) / (2 : ℕ)) = gomoryTent (1 / 2) := by
    have heq : (((2 * k + 1 : ℤ) : ℝ) / (2 : ℕ)) = 1 / 2 + k • (1 : ℝ) := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [heq]
    exact gomoryTent_periodic_one.zsmul k (1 / 2)
  rw [hper, gomoryTent_apply, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Interpolating `gomoryTent` on $\frac{1}{2}\mathbb{Z}$ recovers `gomoryTent` identically. -/
theorem subgroupLinearInterp_two_gomoryTent :
    subgroupLinearInterp 2 gomoryTent = gomoryTent := by
  funext x
  have hstep : (0 : ℝ) < 1 / (2 : ℕ) := by norm_num
  let k : ℤ := ⌊x⌋
  have hfl : Int.fract x + (k : ℝ) = x := Int.fract_add_floor x
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases le_total (Int.fract x) (1 / 2) with hle | hge
  · have hx : x ∈ Icc (((2 * k : ℤ) : ℝ) * (1 / (2 : ℕ)))
        ((((2 * k : ℤ) : ℝ) + 1) * (1 / (2 : ℕ))) := by
      push_cast; constructor <;> linarith
    rw [subgroupLinearInterp_apply,
      Subadditive.gridAffineInterp_eq_on_Icc hstep (subgroupSample 2 gomoryTent) (2 * k) hx,
      subgroupSample_apply, subgroupSample_apply, gomoryTent_two_mul_int_div_two k,
      gomoryTent_two_mul_int_add_one_div_two k, gomoryTent_apply, min_eq_left (by linarith)]
    push_cast; linarith
  · have hx : x ∈ Icc (((2 * k + 1 : ℤ) : ℝ) * (1 / (2 : ℕ)))
        ((((2 * k + 1 : ℤ) : ℝ) + 1) * (1 / (2 : ℕ))) := by
      push_cast; constructor <;> linarith
    have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [subgroupLinearInterp_apply,
      Subadditive.gridAffineInterp_eq_on_Icc hstep (subgroupSample 2 gomoryTent) (2 * k + 1) hx,
      hidx, subgroupSample_apply, subgroupSample_apply, gomoryTent_two_mul_int_add_one_div_two k,
      gomoryTent_two_mul_int_div_two (k + 1), gomoryTent_apply, min_eq_right (by linarith)]
    push_cast; linarith

/-- `gomoryTent` is piecewise affine with rational breakpoints in
$\mathbb{Q} \subseteq \mathbb{R}$. -/
theorem isPiecewiseAffineWith_gomoryTent :
    Subadditive.IsPiecewiseAffineWith (Set.range (Rat.cast : ℚ → ℝ)) gomoryTent := by
  rw [← subgroupLinearInterp_two_gomoryTent]
  exact isPiecewiseAffineWith_subgroupLinearInterp (by norm_num) gomoryTent

/-- `gomoryTent` is piecewise affine on $\mathbb{R}$. -/
theorem isPiecewiseAffine_gomoryTent : Subadditive.IsPiecewiseAffine gomoryTent :=
  isPiecewiseAffineWith_gomoryTent.isPiecewiseAffine

/-- The $q = 2$ rational-grid interpolant of `gomoryTent` is strongly minimal on
$-1/2 + \mathbb{Z}^1$. -/
theorem isStronglyMinimalCGF_affineLattice_interp_gomoryTent :
    IsStronglyMinimalCGF (affineLattice (scalarConst (-1 / 2)))
      (scalarLift (subgroupLinearInterp 2 gomoryTent)) :=
  isStronglyMinimalCGF_affineLattice_subgroupLinearInterp (q := 2) (N := -1) (by norm_num)
    (by norm_num) continuous_gomoryTent isStronglyMinimalCGF_affineLattice_gomoryTent

/-- The $q = 2$ rational-grid interpolant of `gomoryTent` is strongly minimal on
$-1/2 + \mathbb{Z}_+^1$. -/
theorem isStronglyMinimalCGF_truncatedAffineLattice_interp_gomoryTent :
    IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst (-1 / 2)))
      (scalarLift (subgroupLinearInterp 2 gomoryTent)) :=
  isStronglyMinimalCGF_truncatedAffineLattice_subgroupLinearInterp (q := 2) (N := -1)
    (by norm_num) (by norm_num) (by norm_num) continuous_gomoryTent
    isStronglyMinimalCGF_truncatedAffineLattice_gomoryTent

/-- Coarsening `gomoryTent` to the unit integer grid $q = 1$ collapses it identically to $0$. -/
theorem subgroupLinearInterp_one_gomoryTent :
    subgroupLinearInterp 1 gomoryTent = 0 := by
  funext x
  rw [subgroupLinearInterp_apply, Subadditive.gridAffineInterp_def, subgroupSample_apply,
    subgroupSample_apply]
  have h1 : (⌊x / (1 / (1 : ℕ))⌋ : ℝ) / (1 : ℕ) = (⌊x / (1 / (1 : ℕ))⌋ : ℝ) := by norm_num
  have h2 : (((⌊x / (1 / (1 : ℕ))⌋ + 1 : ℤ) : ℝ) / (1 : ℕ)) =
      ((⌊x / (1 / (1 : ℕ))⌋ + 1 : ℤ) : ℝ) := by norm_num
  rw [h1, h2, gomoryTent_intCast, gomoryTent_intCast]
  simp

/-- Grid-alignment sharpness: when $b = -1/2 \notin \mathbb{Z}$, the $q = 1$ interpolant of
`gomoryTent` fails strong minimality on $-1/2 + \mathbb{Z}^1$. -/
theorem not_isStronglyMinimalCGF_affineLattice_interp_one_gomoryTent :
    ¬ IsStronglyMinimalCGF (affineLattice (scalarConst (-1 / 2)))
      (scalarLift (subgroupLinearInterp 1 gomoryTent)) := by
  intro hsm
  have h1 := hsm.isCutGeneratingFunction.one_le_of_mem
    (self_mem_affineLattice (scalarConst (-1 / 2)))
  rw [subgroupLinearInterp_one_gomoryTent, scalarLift_apply] at h1
  norm_num at h1

/-- `gomoryTent` admits a $1$-periodic rational knot set containing $\mathbb{Z}$. -/
theorem exists_periodic_rat_isKnotSet_gomoryTent :
    ∃ U : Set ℝ,
      Subadditive.IsKnotSet U ∧
      (0 : ℝ) ∈ U ∧
      (∀ z : ℤ, (z : ℝ) ∈ U) ∧
      (∀ x : ℝ, ∀ k : ℤ, x + (k : ℝ) ∈ U ↔ x ∈ U) ∧
      U ⊆ Set.range (Rat.cast : ℚ → ℝ) ∧
      Subadditive.IsPiecewiseAffineWith U gomoryTent :=
  exists_periodic_rat_isKnotSet_of_periodic_one gomoryTent_periodic_one
    isPiecewiseAffineWith_gomoryTent Subset.rfl

end GomoryTentWitnesses

end PaperLib.Optimization.CutGenerating
