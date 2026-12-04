module

public import PaperLib.NumberTheory.Automorphic.GlobalBessel.BesselSubgroup
public import PaperLib.NumberTheory.Automorphic.GlobalBessel.CompactQuotient
public import PaperLib.NumberTheory.Automorphic.GlobalBessel.LocalBessel

/-!
# Schur Orthogonality, Decomposable Period Factorization, and Unitary Plancherel Bridge

This module develops multi-place decomposable pure-tensor and matrix-coefficient automorphic forms,
Peter–Weyl / Schur matrix-coefficient orthogonality on compact unitary groups in arbitrary rank,
the Fubini–Schur compact orbit reduction of global Bessel period norms to local matrix-coefficient
integrals, corank-one $U(n) \hookrightarrow U(n + 1)$ and winding $U(1) \hookrightarrow U(2)$
evaluations, and the representation-theoretic bridge to `BesselSubgroup.IsBesselBilinearForm` and
multiplicity-one tensor proportionality, following W. Zhang, *Automorphic period and the central
value of Rankin–Selberg $L$-function*, J. Amer. Math. Soc. **27** (2014), 541–612 (§§1.3–1.4,
4.1–4.4), A. Ichino and T. Ikeda, Geom. Funct. Anal. **19** (2010), 1378–1425 (§2), and W. T. Gan,
B. H. Gross, and D. Prasad, Astérisque **346** (2012), §§17–21, 24–27.

## Main declarations

- `GlobalBessel.decomposableBesselPureTensor`, `GlobalBessel.decomposableBesselMatrixForm`:
  multi-place decomposable pure-tensor and matrix-coefficient automorphic forms, placewise scalar
  homogeneity, and Fubini–Euler factorizations of Petersson inner products and Bessel period
  quotients.
- `GlobalBessel.IsCentralBesselSchurOrthogonal`,
  `GlobalBessel.isCentralBesselSchurOrthogonal_trivAction`,
  `GlobalBessel.isCentralBesselSchurOrthogonal_windingAction`,
  `GlobalBessel.isCentralBesselSchurOrthogonal_conjWindingAction`,
  `GlobalBessel.isCentralBesselSchurOrthogonal_stdUnitary`:
  Schur matrix-coefficient orthogonality with formal-degree reciprocal `cSchur > 0` and
  unconditional character and standard $U(d)$ realizations in all ranks $d \ge 1$.
- `GlobalBessel.centralBesselOrbitAvgNormSq`,
  `GlobalBessel.centralBesselOrbitAvgNormSq_eq_mul_localBesselDiag`,
  `GlobalBessel.centralBesselOrbitAvgNormSq_div_petersson_eq_normalizedLocalBessel`:
  ambient $G$-orbit average of squared Bessel periods and Fubini–Schur reduction to
  `localBesselDiag` and `normalizedLocalBessel`.
- `GlobalBessel.decomposableBesselCorankOneEmb`,
  `GlobalBessel.centralBessel_localBesselDiag_corankOne_eq`,
  `GlobalBessel.centralBessel_normalizedQuotient_corankOne_eq`,
  `GlobalBessel.decomposableBesselMatrixForm_corankOne_pi_eq`,
  `GlobalBessel.centralBessel_normalizedQuotient_torusWinding_eq`:
  corank-one unitary embedding $U(n) \hookrightarrow U(n + 1)$, exact identity-coset and
  multi-place evaluations, and nontrivial winding $U(1) \hookrightarrow U(2)$ bridge.
- `GlobalBessel.centralBesselUnitaryRep`, `GlobalBessel.centralBesselLocalBilinearForm`,
  `GlobalBessel.isBesselBilinearForm_centralBesselLocalBilinearForm`,
  `GlobalBessel.centralBesselLocalBilinearForm_tensor_proportional`:
  linear representation bridge to `BesselSubgroup.IsBesselBilinearForm` and multiplicity-one tensor
  proportionality for local matrix-coefficient Bessel forms.
-/

@[expose] public section

open MeasureTheory Complex Finset
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix TensorProduct

namespace GlobalBessel

/-! ### 1. Decomposable Automorphic Matrix-Coefficient Forms & Multi-Place Period Factorization -/

section DecomposableForms

/-- Multi-place decomposable pure-tensor automorphic form `x ↦ ∏ v, φ v (x v)`. -/
noncomputable def decomposableBesselPureTensor {ι : Type*} [Fintype ι] {X : ι → Type*}
    (φ : ∀ v, X v → ℂ) (x : ∀ v, X v) : ℂ := ∏ v, φ v (x v)

/-- Pointwise evaluation of `GlobalBessel.decomposableBesselPureTensor`. -/
@[simp] theorem decomposableBesselPureTensor_apply {ι : Type*} [Fintype ι] {X : ι → Type*}
    (φ : ∀ v, X v → ℂ) (x : ∀ v, X v) :
    decomposableBesselPureTensor φ x = ∏ v, φ v (x v) := rfl

/-- Constant-`1` normalization of `decomposableBesselPureTensor`. -/
theorem decomposableBesselPureTensor_ones {ι : Type*} [Fintype ι] {X : ι → Type*}
    (x : ∀ v, X v) : decomposableBesselPureTensor (fun _ _ ↦ (1 : ℂ)) x = 1 := by
  simp [decomposableBesselPureTensor_apply]

/-- Placewise rescaling `(fun v ↦ c v • φ v)` scales `decomposableBesselPureTensor` by
`∏ v, c v`. -/
theorem decomposableBesselPureTensor_smul {ι : Type*} [Fintype ι] {X : ι → Type*}
    (c : ι → ℂ) (φ : ∀ v, X v → ℂ) :
    decomposableBesselPureTensor (fun v ↦ c v • φ v) =
      (∏ v, c v) • decomposableBesselPureTensor φ := by
  funext x
  simp only [decomposableBesselPureTensor_apply, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib]

/-- Multi-place Petersson inner-product factorization for `decomposableBesselPureTensor`. -/
theorem decomposableBesselPureTensor_petersson_eq_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (φ ψ : ∀ v, X v → ℂ) :
    automorphicPetersson (Measure.pi μ)
        (decomposableBesselPureTensor φ) (decomposableBesselPureTensor ψ) =
      ∏ v, automorphicPetersson (μ v) (φ v) (ψ v) :=
  automorphicPetersson_pi_eq_prod μ φ ψ

/-- Multi-place Petersson squared-norm factorization for `decomposableBesselPureTensor`. -/
theorem decomposableBesselPureTensor_peterssonNormSq_eq_prod {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] (φ : ∀ v, X v → ℂ) :
    automorphicPeterssonNormSq (Measure.pi μ) (decomposableBesselPureTensor φ) =
      ∏ v, automorphicPeterssonNormSq (μ v) (φ v) :=
  automorphicPeterssonNormSq_pi_eq_prod μ φ

/-- Multi-place factorization of `quotientBesselPeriod` on `decomposableBesselPureTensor`. -/
theorem decomposableBesselPureTensor_quotientPeriod_eq_prod {ι : Type*} [Fintype ι]
    {X_G X_H : ι → Type*} [∀ v, MeasurableSpace (X_H v)]
    (μ_H : ∀ v, Measure (X_H v)) [∀ v, SigmaFinite (μ_H v)]
    (ι_X : ∀ v, X_H v → X_G v) (φ_G : ∀ v, X_G v → ℂ) (φ_H : ∀ v, X_H v → ℂ) :
    quotientBesselPeriod (Measure.pi μ_H) (fun x v ↦ ι_X v (x v))
        (decomposableBesselPureTensor φ_G) (decomposableBesselPureTensor φ_H) =
      ∏ v, quotientBesselPeriod (μ_H v) (ι_X v) (φ_G v) (φ_H v) :=
  quotientBesselPeriod_pi_eq_prod μ_H ι_X φ_G φ_H

/-- Multi-place factorization of `normalizedBesselQuotient` on `decomposableBesselPureTensor`. -/
theorem decomposableBesselPureTensor_normalizedQuotient_eq_prod {ι : Type*} [Fintype ι]
    {X_G X_H : ι → Type*} [∀ v, MeasurableSpace (X_G v)] [∀ v, MeasurableSpace (X_H v)]
    (μ_G : ∀ v, Measure (X_G v)) [∀ v, SigmaFinite (μ_G v)]
    (μ_H : ∀ v, Measure (X_H v)) [∀ v, SigmaFinite (μ_H v)]
    (ι_X : ∀ v, X_H v → X_G v) (φ_G : ∀ v, X_G v → ℂ) (φ_H : ∀ v, X_H v → ℂ) :
    normalizedBesselQuotient (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_X v (x v))
        (decomposableBesselPureTensor φ_G) (decomposableBesselPureTensor φ_H) =
      ∏ v, normalizedBesselQuotient (μ_G v) (μ_H v) (ι_X v) (φ_G v) (φ_H v) :=
  normalizedBesselQuotient_pi_eq_prod μ_G μ_H ι_X φ_G φ_H

/-- Strict placewise scalar invariance of `normalizedBesselQuotient` on
`decomposableBesselPureTensor` under nonzero scalars `c_G v ≠ 0` and `c_H v ≠ 0`. -/
theorem decomposableBesselPureTensor_normalizedQuotient_smul {ι : Type*} [Fintype ι]
    {X_G X_H : ι → Type*} [∀ v, MeasurableSpace (X_G v)] [∀ v, MeasurableSpace (X_H v)]
    (μ_G : ∀ v, Measure (X_G v)) (μ_H : ∀ v, Measure (X_H v)) (ι_X : ∀ v, X_H v → X_G v)
    (c_G c_H : ι → ℂ) (hc_G : ∀ v, c_G v ≠ 0) (hc_H : ∀ v, c_H v ≠ 0)
    (φ_G : ∀ v, X_G v → ℂ) (φ_H : ∀ v, X_H v → ℂ) :
    normalizedBesselQuotient (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_X v (x v))
        (decomposableBesselPureTensor (fun v ↦ c_G v • φ_G v))
        (decomposableBesselPureTensor (fun v ↦ c_H v • φ_H v)) =
      normalizedBesselQuotient (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_X v (x v))
        (decomposableBesselPureTensor φ_G) (decomposableBesselPureTensor φ_H) := by
  rw [decomposableBesselPureTensor_smul, decomposableBesselPureTensor_smul]
  exact normalizedBesselQuotient_smul (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_X v (x v))
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hc_G v)
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hc_H v) _ _

/-- Multi-place decomposable matrix-coefficient automorphic form
`x ↦ ∏ v, unitaryMatrixCoeff (π v) (w v) (u v) (x v)`. -/
noncomputable def decomposableBesselMatrixForm {ι : Type*} [Fintype ι]
    {G E : ι → Type*} [∀ v, Monoid (G v)]
    [∀ v, NormedAddCommGroup (E v)] [∀ v, InnerProductSpace ℂ (E v)]
    (π : ∀ v, G v →* (E v →ₗᵢ[ℂ] E v)) (w u : ∀ v, E v) (x : ∀ v, G v) : ℂ :=
  decomposableBesselPureTensor (fun v ↦ unitaryMatrixCoeff (π v) (w v) (u v)) x

/-- Pointwise evaluation of `GlobalBessel.decomposableBesselMatrixForm`. -/
@[simp] theorem decomposableBesselMatrixForm_apply {ι : Type*} [Fintype ι]
    {G E : ι → Type*} [∀ v, Monoid (G v)]
    [∀ v, NormedAddCommGroup (E v)] [∀ v, InnerProductSpace ℂ (E v)]
    (π : ∀ v, G v →* (E v →ₗᵢ[ℂ] E v)) (w u : ∀ v, E v) (x : ∀ v, G v) :
    decomposableBesselMatrixForm π w u x = ∏ v, unitaryMatrixCoeff (π v) (w v) (u v) (x v) := rfl

/-- Evaluation of `decomposableBesselMatrixForm` at `1 : ∀ v, G v`. -/
theorem decomposableBesselMatrixForm_one {ι : Type*} [Fintype ι]
    {G E : ι → Type*} [∀ v, Monoid (G v)]
    [∀ v, NormedAddCommGroup (E v)] [∀ v, InnerProductSpace ℂ (E v)]
    (π : ∀ v, G v →* (E v →ₗᵢ[ℂ] E v)) (w u : ∀ v, E v) :
    decomposableBesselMatrixForm π w u 1 = ∏ v, ⟪u v, w v⟫_ℂ := by
  simp [decomposableBesselMatrixForm_apply]

/-- Placewise scaling `w v ↦ c v • w v` multiplies `decomposableBesselMatrixForm` by `∏ v, c v`. -/
theorem decomposableBesselMatrixForm_smul_left {ι : Type*} [Fintype ι]
    {G E : ι → Type*} [∀ v, Monoid (G v)]
    [∀ v, NormedAddCommGroup (E v)] [∀ v, InnerProductSpace ℂ (E v)]
    (π : ∀ v, G v →* (E v →ₗᵢ[ℂ] E v)) (c : ι → ℂ) (w u : ∀ v, E v) :
    decomposableBesselMatrixForm π (fun v ↦ c v • w v) u =
      (∏ v, c v) • decomposableBesselMatrixForm π w u := by
  funext x
  simp only [decomposableBesselMatrixForm_apply, Pi.smul_apply, smul_eq_mul,
    unitaryMatrixCoeff_smul_left, Finset.prod_mul_distrib]

/-- Right translation of `decomposableBesselMatrixForm` acts placewise on `w`. -/
theorem decomposableBesselMatrixForm_translate_right {ι : Type*} [Fintype ι]
    {G E : ι → Type*} [∀ v, Monoid (G v)]
    [∀ v, NormedAddCommGroup (E v)] [∀ v, InnerProductSpace ℂ (E v)]
    (π : ∀ v, G v →* (E v →ₗᵢ[ℂ] E v)) (g₀ : ∀ v, G v) (w u : ∀ v, E v) (x : ∀ v, G v) :
    decomposableBesselMatrixForm π (fun v ↦ π v (g₀ v) (w v)) u x =
      decomposableBesselMatrixForm π w u (fun v ↦ x v * g₀ v) := by
  simp only [decomposableBesselMatrixForm_apply, unitaryMatrixCoeff_translate_right]

/-- Multi-place `normalizedBesselQuotient` factorization for `decomposableBesselMatrixForm`. -/
theorem decomposableBesselMatrixForm_normalizedQuotient_eq_prod {ι : Type*} [Fintype ι]
    {G H E_G E_H : ι → Type*} [∀ v, Monoid (G v)] [∀ v, Monoid (H v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, MeasurableSpace (H v)]
    [∀ v, NormedAddCommGroup (E_G v)] [∀ v, InnerProductSpace ℂ (E_G v)]
    [∀ v, NormedAddCommGroup (E_H v)] [∀ v, InnerProductSpace ℂ (E_H v)]
    (μ_G : ∀ v, Measure (G v)) [∀ v, SigmaFinite (μ_G v)]
    (μ_H : ∀ v, Measure (H v)) [∀ v, SigmaFinite (μ_H v)] (ι_G : ∀ v, H v → G v)
    (πG : ∀ v, G v →* (E_G v →ₗᵢ[ℂ] E_G v)) (πH : ∀ v, H v →* (E_H v →ₗᵢ[ℂ] E_H v))
    (wG uG : ∀ v, E_G v) (wH uH : ∀ v, E_H v) :
    normalizedBesselQuotient (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_G v (x v))
        (decomposableBesselMatrixForm πG wG uG) (decomposableBesselMatrixForm πH wH uH) =
      ∏ v, normalizedBesselQuotient (μ_G v) (μ_H v) (ι_G v)
        (unitaryMatrixCoeff (πG v) (wG v) (uG v))
        (unitaryMatrixCoeff (πH v) (wH v) (uH v)) :=
  decomposableBesselPureTensor_normalizedQuotient_eq_prod μ_G μ_H ι_G _ _

/-- Placewise vector rescaling leaves `normalizedBesselQuotient` on `decomposableBesselMatrixForm`
strictly invariant. -/
theorem decomposableBesselMatrixForm_normalizedQuotient_smul {ι : Type*} [Fintype ι]
    {G H E_G E_H : ι → Type*} [∀ v, Monoid (G v)] [∀ v, Monoid (H v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, MeasurableSpace (H v)]
    [∀ v, NormedAddCommGroup (E_G v)] [∀ v, InnerProductSpace ℂ (E_G v)]
    [∀ v, NormedAddCommGroup (E_H v)] [∀ v, InnerProductSpace ℂ (E_H v)]
    (μ_G : ∀ v, Measure (G v)) (μ_H : ∀ v, Measure (H v)) (ι_G : ∀ v, H v → G v)
    (πG : ∀ v, G v →* (E_G v →ₗᵢ[ℂ] E_G v)) (πH : ∀ v, H v →* (E_H v →ₗᵢ[ℂ] E_H v))
    (cG cH : ι → ℂ) (hcG : ∀ v, cG v ≠ 0) (hcH : ∀ v, cH v ≠ 0)
    (wG uG : ∀ v, E_G v) (wH uH : ∀ v, E_H v) :
    normalizedBesselQuotient (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_G v (x v))
        (decomposableBesselMatrixForm πG (fun v ↦ cG v • wG v) uG)
        (decomposableBesselMatrixForm πH (fun v ↦ cH v • wH v) uH) =
      normalizedBesselQuotient (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_G v (x v))
        (decomposableBesselMatrixForm πG wG uG) (decomposableBesselMatrixForm πH wH uH) := by
  rw [decomposableBesselMatrixForm_smul_left, decomposableBesselMatrixForm_smul_left]
  exact normalizedBesselQuotient_smul (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_G v (x v))
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hcG v)
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hcH v) _ _

end DecomposableForms

/-! ### 2. Schur Matrix-Coefficient Orthogonality, Compact Orbit Bridge & Unitary Branching -/

section SchurAndUnitaryBridge

/-- Schur matrix-coefficient orthogonality relation at reference vector `u : E` with inverse
formal-degree constant `cSchur > 0`. -/
def IsCentralBesselSchurOrthogonal {G E : Type*} [Monoid G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : Measure G) (π : G →* (E →ₗᵢ[ℂ] E)) (u : E) (cSchur : ℝ) : Prop :=
  0 < cSchur ∧ ∀ x y : E,
    automorphicPetersson μ (unitaryMatrixCoeff π x u) (unitaryMatrixCoeff π y u) =
      (cSchur : ℂ) * ⟪x, y⟫_ℂ

/-- Definitional characterization of `GlobalBessel.IsCentralBesselSchurOrthogonal`. -/
theorem isCentralBesselSchurOrthogonal_iff {G E : Type*} [Monoid G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : Measure G) (π : G →* (E →ₗᵢ[ℂ] E)) (u : E) (cSchur : ℝ) :
    IsCentralBesselSchurOrthogonal μ π u cSchur ↔
      0 < cSchur ∧ ∀ x y : E,
        automorphicPetersson μ (unitaryMatrixCoeff π x u) (unitaryMatrixCoeff π y u) =
          (cSchur : ℂ) * ⟪x, y⟫_ℂ := Iff.rfl

/-- Petersson squared norm `‖unitaryMatrixCoeff π x u‖_μ² = cSchur * ‖x‖ ^ 2` from Schur. -/
theorem IsCentralBesselSchurOrthogonal.peterssonNormSq_eq {G E : Type*} [Monoid G]
    [MeasurableSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure G} {π : G →* (E →ₗᵢ[ℂ] E)} {u : E} {cSchur : ℝ}
    (hS : IsCentralBesselSchurOrthogonal μ π u cSchur) (x : E) :
    automorphicPeterssonNormSq μ (unitaryMatrixCoeff π x u) = cSchur * ‖x‖ ^ 2 := by
  rw [← automorphicPetersson_self_re, hS.2 x x, inner_self_eq_norm_sq_to_K]
  change ((cSchur : ℂ) * ((‖x‖ : ℂ) ^ 2)).re = cSchur * ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Unconditional Schur orthogonality for `localBesselTrivAction G ℂ` on probability `μ`. -/
theorem isCentralBesselSchurOrthogonal_trivAction (G : Type*) [Monoid G] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    IsCentralBesselSchurOrthogonal μ (localBesselTrivAction G ℂ) (1 : ℂ) 1 := by
  refine ⟨zero_lt_one, fun x y ↦ ?_⟩
  rw [automorphicPetersson_def]
  have hconst : (fun g : G ↦ star (unitaryMatrixCoeff (localBesselTrivAction G ℂ) x 1 g) *
      unitaryMatrixCoeff (localBesselTrivAction G ℂ) y 1 g) = fun _ ↦ ⟪x, y⟫_ℂ := by
    funext g
    simp only [unitaryMatrixCoeff_apply, localBesselTrivAction_apply, RCLike.inner_apply,
      map_one, mul_one, RCLike.star_def]
    ring
  rw [hconst, integral_const]
  simp

private lemma centralBessel_u1_star_mul_self (u : Matrix.unitaryGroup (Fin 1) ℂ) :
    star (u.1 0 0) * u.1 0 0 = 1 :=
  Unitary.mem_iff_star_mul_self.mp (torusBesselEntry_mem_unitary u)

/-- Unconditional Schur orthogonality for `localBesselWindingAction` on `U(1)`. -/
theorem isCentralBesselSchurOrthogonal_windingAction :
    IsCentralBesselSchurOrthogonal (Matrix.UnitaryGroup.haarProbMeasure 1)
      localBesselWindingAction (1 : ℂ) 1 := by
  refine ⟨zero_lt_one, fun x y ↦ ?_⟩
  rw [automorphicPetersson_def]
  have hconst : (fun u : Matrix.unitaryGroup (Fin 1) ℂ ↦
      star (unitaryMatrixCoeff localBesselWindingAction x 1 u) *
        unitaryMatrixCoeff localBesselWindingAction y 1 u) = fun _ ↦ ⟪x, y⟫_ℂ := by
    funext u
    rw [unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply, localBesselWindingAction_apply,
      localBesselWindingAction_apply]
    simp only [RCLike.inner_apply, map_one, mul_one, RCLike.star_def, map_mul]
    calc
      (starRingEnd ℂ) (u.1 0 0) * (starRingEnd ℂ) x * (u.1 0 0 * y) =
          (star (u.1 0 0) * u.1 0 0) * (y * (starRingEnd ℂ) x) := by
        rw [RCLike.star_def]
        ring
      _ = y * (starRingEnd ℂ) x := by rw [centralBessel_u1_star_mul_self u, one_mul]
  rw [hconst, integral_const]
  simp

/-- Unconditional Schur orthogonality for `localBesselConjWindingAction` on `U(1)`. -/
theorem isCentralBesselSchurOrthogonal_conjWindingAction :
    IsCentralBesselSchurOrthogonal (Matrix.UnitaryGroup.haarProbMeasure 1)
      localBesselConjWindingAction (1 : ℂ) 1 := by
  refine ⟨zero_lt_one, fun x y ↦ ?_⟩
  rw [automorphicPetersson_def]
  have hconst : (fun u : Matrix.unitaryGroup (Fin 1) ℂ ↦
      star (unitaryMatrixCoeff localBesselConjWindingAction x 1 u) *
        unitaryMatrixCoeff localBesselConjWindingAction y 1 u) = fun _ ↦ ⟪x, y⟫_ℂ := by
    funext u
    rw [unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply, localBesselConjWindingAction_apply,
      localBesselConjWindingAction_apply]
    simp only [RCLike.inner_apply, map_one, mul_one, RCLike.star_def, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc
      u.1 0 0 * (starRingEnd ℂ) x * ((starRingEnd ℂ) (u.1 0 0) * y) =
          (star (u.1 0 0) * u.1 0 0) * (y * (starRingEnd ℂ) x) := by
        rw [RCLike.star_def]
        ring
      _ = y * (starRingEnd ℂ) x := by rw [centralBessel_u1_star_mul_self u, one_mul]
  rw [hconst, integral_const]
  simp

private lemma centralBessel_stdUnitary_matrixCoeff_eq_sum {d : ℕ}
    (x : EuclideanSpace ℂ (Fin d)) (i : Fin d) (g : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryMatrixCoeff (localBesselStdUnitaryAction d) x (EuclideanSpace.single i (1 : ℂ)) g =
      ∑ j : Fin d, x j * (g : Matrix (Fin d) (Fin d) ℂ) i j := by
  have hx : x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [unitaryMatrixCoeff_apply]
  conv_lhs => rw [hx]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul,
    localBesselStdUnitaryAction_single_apply]

private lemma centralBessel_stdUnitary_apply {d : ℕ}
    (g : Matrix.unitaryGroup (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    localBesselStdUnitaryAction d g x i =
      ∑ j : Fin d, x j * (g : Matrix (Fin d) (Fin d) ℂ) i j := by
  have h := centralBessel_stdUnitary_matrixCoeff_eq_sum x i g
  rwa [unitaryMatrixCoeff_apply, EuclideanSpace.inner_single_left, map_one, one_mul] at h

private lemma centralBessel_integrable_finset_sum {α κ : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset κ) {f : κ → α → ℂ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun a ↦ ∑ k ∈ s, f k a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have hfun : (fun a ↦ ∑ k ∈ insert j t, f k a) = fun a ↦ f j a + ∑ k ∈ t, f k a :=
      funext fun _ ↦ Finset.sum_insert hjt
    rw [hfun]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma centralBessel_integral_finset_sum {α κ : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset κ) {f : κ → α → ℂ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ a, (∑ k ∈ s, f k a) ∂μ = ∑ k ∈ s, ∫ a, f k a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    rw [integral_add (hf j (Finset.mem_insert_self j t))
      (centralBessel_integrable_finset_sum μ t fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- **Unconditional Peter–Weyl / Schur Orthogonality on $U(d)$ in All Ranks $d \ge 1$**:
`localBesselStdUnitaryAction d` at `EuclideanSpace.single i 1` satisfies
`IsCentralBesselSchurOrthogonal` on `haarProbMeasure d` with `cSchur = (d : ℝ)⁻¹`. -/
theorem isCentralBesselSchurOrthogonal_stdUnitary {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    IsCentralBesselSchurOrthogonal (Matrix.UnitaryGroup.haarProbMeasure d)
      (localBesselStdUnitaryAction d) (EuclideanSpace.single i (1 : ℂ)) ((d : ℝ)⁻¹) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  refine ⟨inv_pos.mpr hd_pos, fun x y ↦ ?_⟩
  rw [automorphicPetersson_def]
  let term : Fin d × Fin d → Matrix.unitaryGroup (Fin d) ℂ → ℂ := fun p g ↦
    (star (x p.1) * y p.2) *
      (star ((g : Matrix (Fin d) (Fin d) ℂ) i p.1) * (g : Matrix (Fin d) (Fin d) ℂ) i p.2)
  have hterm_int : ∀ p : Fin d × Fin d,
      Integrable (term p) (Matrix.UnitaryGroup.haarProbMeasure d) := fun p ↦
    (continuous_const.mul ((continuous_star.comp (continuous_subtype_val.matrix_elem i p.1)).mul
      (continuous_subtype_val.matrix_elem i p.2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexp : (fun g : Matrix.unitaryGroup (Fin d) ℂ ↦
      star (unitaryMatrixCoeff (localBesselStdUnitaryAction d) x
          (EuclideanSpace.single i (1 : ℂ)) g) *
        unitaryMatrixCoeff (localBesselStdUnitaryAction d) y
          (EuclideanSpace.single i (1 : ℂ)) g) =
      fun g ↦ ∑ p : Fin d × Fin d, term p g := by
    funext g
    rw [centralBessel_stdUnitary_matrixCoeff_eq_sum, centralBessel_stdUnitary_matrixCoeff_eq_sum,
      star_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [term]
    rw [star_mul]
    ring
  rw [hexp, centralBessel_integral_finset_sum _ Finset.univ fun p _ ↦ hterm_int p,
    Fintype.sum_prod_type]
  have hrow : ∀ j : Fin d,
      (∑ k : Fin d, ∫ g, term (j, k) g ∂Matrix.UnitaryGroup.haarProbMeasure d) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) * (star (x j) * y j) := by
    intro j
    rw [Finset.sum_eq_single j]
    · dsimp only [term]
      rw [integral_const_mul]
      have hconj_sq : (fun g : Matrix.unitaryGroup (Fin d) ℂ ↦
          star ((g : Matrix (Fin d) (Fin d) ℂ) i j) * (g : Matrix (Fin d) (Fin d) ℂ) i j) =
          fun g : Matrix.unitaryGroup (Fin d) ℂ ↦
            ((‖(g : Matrix (Fin d) (Fin d) ℂ) i j‖ ^ 2 : ℝ) : ℂ) := by
        funext g
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hconj_sq, integral_complex_ofReal, Matrix.UnitaryGroup.integral_norm_sq_entry hd i j,
        mul_comm]
    · intro k _ hkj
      dsimp only [term]
      rw [integral_const_mul]
      have hne : (i, j) ≠ (i, k) := fun hEq ↦ hkj (Prod.mk.inj hEq).2.symm
      have horth : ∫ g : Matrix.unitaryGroup (Fin d) ℂ,
          star ((g : Matrix (Fin d) (Fin d) ℂ) i j) * (g : Matrix (Fin d) (Fin d) ℂ) i k
          ∂Matrix.UnitaryGroup.haarProbMeasure d = 0 := by
        simpa only [isCuspidalOrthogonal_iff, automorphicPetersson_def] using
          isCuspidalOrthogonal_haarProbMeasure_entry_of_ne (d := d) hne
      rw [horth, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp_rw [hrow, ← Finset.mul_sum]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- Closed non-abelian `U(2)` ground witness for `IsCentralBesselSchurOrthogonal` (`c = 2⁻¹`). -/
theorem isCentralBesselSchurOrthogonal_stdUnitary_two :
    IsCentralBesselSchurOrthogonal (Matrix.UnitaryGroup.haarProbMeasure 2)
      (localBesselStdUnitaryAction 2) (EuclideanSpace.single 0 (1 : ℂ)) ((2 : ℝ)⁻¹) := by
  simpa using isCentralBesselSchurOrthogonal_stdUnitary (d := 2) (by norm_num) 0

/-- Ambient `G`-orbit average `∫ g, ‖quotientBesselPeriod μH (fun h ↦ g * ι h) φG φH‖ ^ 2 ∂μG`
of the squared global Bessel period on a compact/finite-measure group pair `H → G`. -/
noncomputable def centralBesselOrbitAvgNormSq {G H : Type*} [Monoid G]
    [MeasurableSpace G] [MeasurableSpace H]
    (μG : Measure G) (μH : Measure H) (ι : H → G) (φG : G → ℂ) (φH : H → ℂ) : ℝ :=
  ∫ g, ‖quotientBesselPeriod μH (fun h ↦ g * ι h) φG φH‖ ^ 2 ∂μG

/-- Nonnegativity of `centralBesselOrbitAvgNormSq`. -/
theorem centralBesselOrbitAvgNormSq_nonneg {G H : Type*} [Monoid G]
    [MeasurableSpace G] [MeasurableSpace H]
    (μG : Measure G) (μH : Measure H) (ι : H → G) (φG : G → ℂ) (φH : H → ℂ) :
    0 ≤ centralBesselOrbitAvgNormSq μG μH ι φG φH :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Quadratic scaling of `centralBesselOrbitAvgNormSq` under `(c₁ • φG, c₂ • φH)`. -/
@[simp] theorem centralBesselOrbitAvgNormSq_smul {G H : Type*} [Monoid G]
    [MeasurableSpace G] [MeasurableSpace H]
    (μG : Measure G) (μH : Measure H) (ι : H → G) (c₁ c₂ : ℂ) (φG : G → ℂ) (φH : H → ℂ) :
    centralBesselOrbitAvgNormSq μG μH ι (c₁ • φG) (c₂ • φH) =
      (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) * centralBesselOrbitAvgNormSq μG μH ι φG φH := by
  rw [centralBesselOrbitAvgNormSq, centralBesselOrbitAvgNormSq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [quotientBesselPeriod_smul_left, quotientBesselPeriod_smul_right, norm_mul, norm_mul,
    mul_pow, mul_pow, mul_assoc]

private lemma centralBessel_integrable_of_cont_bound {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- **Fubini–Schur Compact Orbit Reduction (Ichino–Ikeda §2 / Zhang §4.4)**:
for second-countable topological groups `H, G` with finite Borel measures `μG` and left-invariant
`μH`, continuous `ι : H →* G`, strongly continuous `πG, πH`, and Schur-orthogonal `(uG, cG)` and
`(uH, cH)`, `centralBesselOrbitAvgNormSq` equals
`cG * cH * (localBesselDiag μH (restrictUnitaryAction ι πG) πH wG wH).re`. -/
theorem centralBesselOrbitAvgNormSq_eq_mul_localBesselDiag {G H E_G E_H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup E_G] [InnerProductSpace ℂ E_G]
    [NormedAddCommGroup E_H] [InnerProductSpace ℂ E_H]
    (μG : Measure G) [IsFiniteMeasure μG] (μH : Measure H) [IsFiniteMeasure μH]
    [μH.IsMulLeftInvariant] {ι : H →* G} (hι : Continuous ι)
    {πG : G →* (E_G →ₗᵢ[ℂ] E_G)} {πH : H →* (E_H →ₗᵢ[ℂ] E_H)}
    (hπG : IsContinuousUnitaryAction πG) (hπH : IsContinuousUnitaryAction πH)
    {uG : E_G} {cG : ℝ} (hSG : IsCentralBesselSchurOrthogonal μG πG uG cG)
    {uH : E_H} {cH : ℝ} (hSH : IsCentralBesselSchurOrthogonal μH πH uH cH)
    (wG : E_G) (wH : E_H) :
    centralBesselOrbitAvgNormSq μG μH ι
        (unitaryMatrixCoeff πG wG uG) (unitaryMatrixCoeff πH wH uH) =
      cG * cH * (localBesselDiag μH (restrictUnitaryAction ι πG) πH wG wH).re := by
  let φG : G → ℂ := unitaryMatrixCoeff πG wG uG
  let φH : H → ℂ := unitaryMatrixCoeff πH wH uH
  have hφG_c : Continuous φG := continuous_unitaryMatrixCoeff hπG wG uG
  have hφH_c : Continuous φH := continuous_unitaryMatrixCoeff hπH wH uH
  have hπG_res : IsContinuousUnitaryAction (restrictUnitaryAction ι πG) :=
    isContinuousUnitaryAction_restrict hι hπG
  let F : G → H × H → ℂ := fun g p ↦
    (star (φG (g * ι p.1)) * φG (g * ι p.2)) * (star (φH p.1) * φH p.2)
  have hF_int : Integrable (Function.uncurry F) (μG.prod (μH.prod μH)) :=
    centralBessel_integrable_of_cont_bound _
      (((continuous_star.comp (hφG_c.comp (continuous_fst.mul
          (hι.comp (continuous_fst.comp continuous_snd))))).mul
        (hφG_c.comp (continuous_fst.mul (hι.comp (continuous_snd.comp continuous_snd))))).mul
        ((continuous_star.comp (hφH_c.comp (continuous_fst.comp continuous_snd))).mul
          (hφH_c.comp (continuous_snd.comp continuous_snd))))
      ((‖wG‖ * ‖uG‖) * (‖wG‖ * ‖uG‖) * ((‖wH‖ * ‖uH‖) * (‖wH‖ * ‖uH‖))) fun q ↦ by
        dsimp only [Function.uncurry, F, φG, φH]
        rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
        exact mul_le_mul
          (mul_le_mul (norm_unitaryMatrixCoeff_le πG wG uG _)
            (norm_unitaryMatrixCoeff_le πG wG uG _) (norm_nonneg _) (by positivity))
          (mul_le_mul (norm_unitaryMatrixCoeff_le πH wH uH _)
            (norm_unitaryMatrixCoeff_le πH wH uH _) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
  have hPointG : ∀ g : G,
      ((‖quotientBesselPeriod μH (fun h ↦ g * ι h) φG φH‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : H × H, F g p ∂(μH.prod μH) := by
    intro g
    rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, quotientBesselPeriod_def,
      Complex.star_def, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]
    simp only [map_mul, ← Complex.star_def]
    ring
  have hInnerG : ∀ p : H × H,
      ∫ g : G, F g p ∂μG =
        (cG : ℂ) * unitaryMatrixCoeff (restrictUnitaryAction ι πG) wG wG (p.1⁻¹ * p.2) *
          (star (φH p.1) * φH p.2) := by
    intro p
    dsimp only [F]
    rw [integral_mul_const]
    congr 1
    have hshift : (fun g : G ↦ star (φG (g * ι p.1)) * φG (g * ι p.2)) =
        fun g ↦ star (unitaryMatrixCoeff πG (πG (ι p.1) wG) uG g) *
          unitaryMatrixCoeff πG (πG (ι p.2) wG) uG g := by
      funext g
      dsimp only [φG]
      rw [unitaryMatrixCoeff_translate_right, unitaryMatrixCoeff_translate_right]
    rw [hshift, ← automorphicPetersson_def, hSG.2 (πG (ι p.1) wG) (πG (ι p.2) wG)]
    congr 1
    rw [unitaryMatrixCoeff_restrict, unitaryMatrixCoeff_apply,
      ← (πG (ι p.1)).inner_map_map wG (πG (ι (p.1⁻¹ * p.2)) wG)]
    have hmul : (πG (ι p.1)) ((πG (ι (p.1⁻¹ * p.2))) wG) = (πG (ι p.2)) wG := by
      change (πG (ι p.1) * πG (ι (p.1⁻¹ * p.2))) wG = (πG (ι p.2)) wG
      rw [← map_mul, ← map_mul, mul_inv_cancel_left]
    rw [hmul]
  let J : H × H → ℂ := fun p ↦
    (cG : ℂ) * unitaryMatrixCoeff (restrictUnitaryAction ι πG) wG wG (p.1⁻¹ * p.2) *
      (star (φH p.1) * φH p.2)
  have hJ_int : Integrable J (μH.prod μH) :=
    centralBessel_integrable_of_cont_bound _
      ((continuous_const.mul ((continuous_unitaryMatrixCoeff hπG_res wG wG).comp
        ((continuous_inv.comp continuous_fst).mul continuous_snd))).mul
        ((continuous_star.comp (hφH_c.comp continuous_fst)).mul (hφH_c.comp continuous_snd)))
      (‖(cG : ℂ)‖ * (‖wG‖ * ‖wG‖) * ((‖wH‖ * ‖uH‖) * (‖wH‖ * ‖uH‖))) fun p ↦ by
        dsimp only [J, φH]
        rw [norm_mul, norm_mul, norm_mul, norm_star]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left
            (norm_unitaryMatrixCoeff_le _ wG wG _) (norm_nonneg _))
          (mul_le_mul (norm_unitaryMatrixCoeff_le πH wH uH _)
            (norm_unitaryMatrixCoeff_le πH wH uH _) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
  let K : H → H → ℂ := fun h₁ h ↦
    (cG : ℂ) * unitaryMatrixCoeff (restrictUnitaryAction ι πG) wG wG h *
      (star (φH h₁) * φH (h₁ * h))
  have hK_int : Integrable (Function.uncurry K) (μH.prod μH) :=
    centralBessel_integrable_of_cont_bound _
      ((continuous_const.mul ((continuous_unitaryMatrixCoeff hπG_res wG wG).comp
        continuous_snd)).mul
        ((continuous_star.comp (hφH_c.comp continuous_fst)).mul
          (hφH_c.comp (continuous_fst.mul continuous_snd))))
      (‖(cG : ℂ)‖ * (‖wG‖ * ‖wG‖) * ((‖wH‖ * ‖uH‖) * (‖wH‖ * ‖uH‖))) fun p ↦ by
        dsimp only [Function.uncurry, K, φH]
        rw [norm_mul, norm_mul, norm_mul, norm_star]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_unitaryMatrixCoeff_le _ wG wG _) (norm_nonneg _))
          (mul_le_mul (norm_unitaryMatrixCoeff_le πH wH uH _)
            (norm_unitaryMatrixCoeff_le πH wH uH _) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
  have hComplexEq : ((centralBesselOrbitAvgNormSq μG μH ι φG φH : ℝ) : ℂ) =
      (cG : ℂ) * (cH : ℂ) * localBesselDiag μH (restrictUnitaryAction ι πG) πH wG wH := by
    rw [centralBesselOrbitAvgNormSq, ← integral_complex_ofReal,
      integral_congr_ae (Filter.Eventually.of_forall hPointG),
      integral_integral_swap hF_int, integral_congr_ae (Filter.Eventually.of_forall hInnerG)]
    change ∫ p : H × H, J p ∂(μH.prod μH) = _
    rw [integral_prod J hJ_int]
    have hShiftH2 : ∀ h₁ : H, ∫ h₂ : H, J (h₁, h₂) ∂μH = ∫ h : H, K h₁ h ∂μH := fun h₁ ↦ by
      rw [← integral_mul_left_eq_self (fun h₂ ↦ J (h₁, h₂)) h₁]
      exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by simp [J, K])
    simp_rw [hShiftH2]
    rw [integral_integral_swap hK_int]
    have hEvalH1 : ∀ h : H, ∫ h₁ : H, K h₁ h ∂μH =
        (cG : ℂ) * (cH : ℂ) *
          localBesselIntegrand (restrictUnitaryAction ι πG) πH wG wG wH wH h := fun h ↦ by
      dsimp only [K]
      rw [integral_const_mul]
      have hφH_tr : (fun h₁ : H ↦ star (φH h₁) * φH (h₁ * h)) =
          fun h₁ ↦ star (unitaryMatrixCoeff πH wH uH h₁) *
            unitaryMatrixCoeff πH (πH h wH) uH h₁ := by
        funext h₁
        dsimp only [φH]
        rw [unitaryMatrixCoeff_translate_right]
      rw [hφH_tr, ← automorphicPetersson_def, hSH.2 wH (πH h wH),
        localBesselIntegrand_apply, ← unitaryMatrixCoeff_apply πH wH wH h]
      ring
    simp_rw [hEvalH1, integral_const_mul, ← localBesselIntegral_def, ← localBesselDiag_def]
  have hRe := congrArg Complex.re hComplexEq
  rw [Complex.ofReal_re, ← Complex.ofReal_mul, Complex.re_ofReal_mul] at hRe
  exact hRe

/-- **Normalized Compact Orbit Schur–Ichino–Ikeda Identity**:
dividing `centralBesselOrbitAvgNormSq` by the Petersson squared norms cancels `cG * cH` and yields
`localLFactor * normalizedLocalBessel μH localLFactor (restrictUnitaryAction ι πG) πH wG wH`. -/
theorem centralBesselOrbitAvgNormSq_div_petersson_eq_normalizedLocalBessel {G H E_G E_H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup E_G] [InnerProductSpace ℂ E_G]
    [NormedAddCommGroup E_H] [InnerProductSpace ℂ E_H]
    (μG : Measure G) [IsFiniteMeasure μG] (μH : Measure H) [IsFiniteMeasure μH]
    [μH.IsMulLeftInvariant] {ι : H →* G} (hι : Continuous ι)
    {πG : G →* (E_G →ₗᵢ[ℂ] E_G)} {πH : H →* (E_H →ₗᵢ[ℂ] E_H)}
    (hπG : IsContinuousUnitaryAction πG) (hπH : IsContinuousUnitaryAction πH)
    {uG : E_G} {cG : ℝ} (hSG : IsCentralBesselSchurOrthogonal μG πG uG cG)
    {uH : E_H} {cH : ℝ} (hSH : IsCentralBesselSchurOrthogonal μH πH uH cH)
    (localLFactor : ℝ) (hL : localLFactor ≠ 0) (wG : E_G) (wH : E_H) :
    centralBesselOrbitAvgNormSq μG μH ι
        (unitaryMatrixCoeff πG wG uG) (unitaryMatrixCoeff πH wH uH) /
      (automorphicPeterssonNormSq μG (unitaryMatrixCoeff πG wG uG) *
        automorphicPeterssonNormSq μH (unitaryMatrixCoeff πH wH uH)) =
      localLFactor *
        normalizedLocalBessel μH localLFactor (restrictUnitaryAction ι πG) πH wG wH := by
  rw [centralBesselOrbitAvgNormSq_eq_mul_localBesselDiag μG μH hι hπG hπH hSG hSH wG wH,
    hSG.peterssonNormSq_eq wG, hSH.peterssonNormSq_eq wH, normalizedLocalBessel_def]
  have hcGH : cG * cH ≠ 0 := mul_ne_zero hSG.1.ne' hSH.1.ne'
  have hden : (cG * ‖wG‖ ^ 2) * (cH * ‖wH‖ ^ 2) = (cG * cH) * (‖wG‖ ^ 2 * ‖wH‖ ^ 2) := by ring
  rw [hden, mul_div_mul_left _ _ hcGH, ← mul_div_assoc, mul_div_mul_left _ _ hL]

/-- Canonical corank-one unitary embedding `U(n) →* U(n + 1)` (`h ↦ diag(1, h)`). -/
def decomposableBesselCorankOneEmb (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  (Matrix.UnitaryGroup.prodBlockSucc ℂ n).comp
    (MonoidHom.inr (unitary ℂ) (Matrix.unitaryGroup (Fin n) ℂ))

/-- Restricting `localBesselStdUnitaryAction (n + 1)` along `decomposableBesselCorankOneEmb n`
equals `localBesselCorankOneAction n`. -/
@[simp] theorem restrictUnitaryAction_decomposableBesselCorankOneEmb (n : ℕ) :
    restrictUnitaryAction (decomposableBesselCorankOneEmb n)
      (localBesselStdUnitaryAction (n + 1)) = localBesselCorankOneAction n := rfl

/-- Entry `(0, 0)` of `decomposableBesselCorankOneEmb n h` equals `1`. -/
@[simp] theorem decomposableBesselCorankOneEmb_apply_zero_zero (n : ℕ)
    (h : Matrix.unitaryGroup (Fin n) ℂ) :
    (decomposableBesselCorankOneEmb n h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 0 = 1 := by
  simp [decomposableBesselCorankOneEmb]

/-- Entry `(0, Fin.succ j)` of `decomposableBesselCorankOneEmb n h` vanishes. -/
@[simp] theorem decomposableBesselCorankOneEmb_apply_zero_succ (n : ℕ)
    (h : Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) :
    (decomposableBesselCorankOneEmb n h :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 (Fin.succ j) = 0 := by
  simp [decomposableBesselCorankOneEmb]

/-- Continuity of `decomposableBesselCorankOneEmb n`. -/
theorem continuous_decomposableBesselCorankOneEmb (n : ℕ) :
    Continuous (decomposableBesselCorankOneEmb n) := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j ↦ ?_)
  refine Fin.cases ?_ ?_ i
  · exact Fin.cases (by simp [decomposableBesselCorankOneEmb, continuous_const])
      (fun _ ↦ by simp [decomposableBesselCorankOneEmb, continuous_const]) j
  · intro i'
    refine Fin.cases (by simp [decomposableBesselCorankOneEmb, continuous_const]) (fun j' ↦ ?_) j
    simp only [decomposableBesselCorankOneEmb, MonoidHom.coe_comp, Function.comp_apply,
      MonoidHom.inr_apply, Matrix.UnitaryGroup.prodBlockSucc_apply_succ_succ]
    exact continuous_subtype_val.matrix_elem i' j'

private lemma centralBessel_integral_unitary_entry_eq_zero {n : ℕ} (a b : Fin n) :
    ∫ h : Matrix.unitaryGroup (Fin n) ℂ, (h : Matrix (Fin n) (Fin n) ℂ) a b
      ∂Matrix.UnitaryGroup.haarProbMeasure n = 0 := by
  let z : Fin n → Circle := fun _ ↦ (-1 : Circle)
  have hinv := Matrix.UnitaryGroup.integral_mul_left_unitaryTorusHom z
    (fun h : Matrix.unitaryGroup (Fin n) ℂ ↦ (h : Matrix (Fin n) (Fin n) ℂ) a b)
  have hpt : ∀ h : Matrix.unitaryGroup (Fin n) ℂ,
      ((TauCeti.unitaryTorusHom (Fin n) z * h : Matrix.unitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) a b = -((h : Matrix (Fin n) (Fin n) ℂ) a b) := fun h ↦ by
    simp [z, TauCeti.coe_unitaryTorusHom, Matrix.diagonal_mul]
  simp_rw [hpt, integral_neg] at hinv
  exact CharZero.eq_neg_self_iff.mp hinv.symm

/-- Exact evaluation of `localBesselDiag` for `U(n) ↪ U(n + 1)` (`n : ℕ`) at arbitrary vectors
`w ∈ ℂ^{n+1}` and `z ∈ ℂ`: `localBesselDiag = ‖w 0‖ ^ 2 * ‖z‖ ^ 2`. -/
theorem centralBessel_localBesselDiag_corankOne_eq {n : ℕ}
    (w : EuclideanSpace ℂ (Fin (n + 1))) (z : ℂ) :
    localBesselDiag (Matrix.UnitaryGroup.haarProbMeasure n) (localBesselCorankOneAction n)
        (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ) w z =
      Complex.ofReal (‖w 0‖ ^ 2 * ‖z‖ ^ 2) := by
  rw [localBesselDiag_def, localBesselIntegral_def]
  let gTerm : Fin n × Fin n → Matrix.unitaryGroup (Fin n) ℂ → ℂ := fun p h ↦
    (star (w (Fin.succ p.1)) * w (Fin.succ p.2) * Complex.ofReal (‖z‖ ^ 2)) *
      (h : Matrix (Fin n) (Fin n) ℂ) p.1 p.2
  have hw_exp : ∀ h : Matrix.unitaryGroup (Fin n) ℂ,
      localBesselIntegrand (localBesselCorankOneAction n)
        (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ) w w z z h =
        Complex.ofReal (‖w 0‖ ^ 2 * ‖z‖ ^ 2) + ∑ p : Fin n × Fin n, gTerm p h := by
    intro h
    rw [localBesselIntegrand_apply, unitaryMatrixCoeff_apply, unitaryMatrixCoeff_apply,
      localBesselTrivAction_apply, inner_self_eq_norm_sq_to_K]
    change ⟪w, localBesselCorankOneAction n h w⟫_ℂ * ((‖z‖ : ℂ) ^ 2) =
      Complex.ofReal (‖w 0‖ ^ 2 * ‖z‖ ^ 2) + ∑ p : Fin n × Fin n, gTerm p h
    rw [← Complex.ofReal_pow,
      ← restrictUnitaryAction_decomposableBesselCorankOneEmb, restrictUnitaryAction_apply,
      PiLp.inner_apply, Fin.sum_univ_succ]
    have h0 : ⟪w 0, (localBesselStdUnitaryAction (n + 1)
        (decomposableBesselCorankOneEmb n h) w) 0⟫_ℂ = Complex.ofReal (‖w 0‖ ^ 2) := by
      rw [centralBessel_stdUnitary_apply, Fin.sum_univ_succ,
        decomposableBesselCorankOneEmb_apply_zero_zero, mul_one]
      have htail : ∑ x : Fin n, w x.succ *
          (decomposableBesselCorankOneEmb n h :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 x.succ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by
          rw [decomposableBesselCorankOneEmb_apply_zero_succ, mul_zero]
      rw [htail, add_zero, RCLike.inner_apply, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    have hsucc : ∀ a : Fin n,
        ⟪w a.succ, (localBesselStdUnitaryAction (n + 1)
          (decomposableBesselCorankOneEmb n h) w) a.succ⟫_ℂ =
          ∑ b : Fin n, (star (w a.succ) * w b.succ) *
            (h : Matrix (Fin n) (Fin n) ℂ) a b := by
      intro a
      rw [centralBessel_stdUnitary_apply, Fin.sum_univ_succ]
      have hhead0 : w 0 * (decomposableBesselCorankOneEmb n h :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a.succ 0 = 0 := by
        simp [decomposableBesselCorankOneEmb]
      rw [hhead0, zero_add, RCLike.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hent : (decomposableBesselCorankOneEmb n h :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a.succ b.succ =
          (h : Matrix (Fin n) (Fin n) ℂ) a b := by
        simp [decomposableBesselCorankOneEmb]
      rw [hent, RCLike.star_def]
      ring
    simp_rw [h0, hsucc]
    rw [Fintype.sum_prod_type, add_mul, ← Complex.ofReal_mul, Finset.sum_mul]
    refine congrArg (Complex.ofReal (‖w 0‖ ^ 2 * ‖z‖ ^ 2) + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [gTerm]
    ring
  simp_rw [hw_exp]
  have hg_int : ∀ p : Fin n × Fin n, Integrable (gTerm p) (Matrix.UnitaryGroup.haarProbMeasure n) :=
    fun p ↦ (continuous_const.mul
      (continuous_subtype_val.matrix_elem p.1 p.2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (integrable_const _) (centralBessel_integrable_finset_sum _ Finset.univ
    fun p _ ↦ hg_int p), centralBessel_integral_finset_sum _ Finset.univ fun p _ ↦ hg_int p]
  have hSumZero : ∑ p : Fin n × Fin n,
      ∫ h, gTerm p h ∂Matrix.UnitaryGroup.haarProbMeasure n = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      dsimp only [gTerm]
      rw [integral_const_mul, centralBessel_integral_unitary_entry_eq_zero p.1 p.2, mul_zero]
  rw [hSumZero, add_zero, integral_const]
  simp

/-- **Exact Identity-Coset Ichino–Ikeda Evaluation on $U(n) \hookrightarrow U(n + 1)$ (`n : ℕ`)**:
for every `w ∈ ℂ^{n+1}` and `z ∈ ℂ`, `normalizedBesselQuotient` equals
`(n + 1 : ℝ) * normalizedLocalBessel` at `localLFactor = 1`. -/
theorem centralBessel_normalizedQuotient_corankOne_eq {n : ℕ}
    (w : EuclideanSpace ℂ (Fin (n + 1))) (z : ℂ) :
    normalizedBesselQuotient
        (Matrix.UnitaryGroup.haarProbMeasure (n + 1)) (Matrix.UnitaryGroup.haarProbMeasure n)
        (decomposableBesselCorankOneEmb n)
        (unitaryMatrixCoeff (localBesselStdUnitaryAction (n + 1)) w
          (EuclideanSpace.single 0 (1 : ℂ)))
        (unitaryMatrixCoeff (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ) z 1) =
      (n + 1 : ℝ) *
        normalizedLocalBessel (Matrix.UnitaryGroup.haarProbMeasure n) 1
          (localBesselCorankOneAction n)
          (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ) w z := by
  have hSG := isCentralBesselSchurOrthogonal_stdUnitary (d := n + 1) (Nat.le_add_left 1 n) 0
  have hSH := isCentralBesselSchurOrthogonal_trivAction (Matrix.unitaryGroup (Fin n) ℂ)
    (Matrix.UnitaryGroup.haarProbMeasure n)
  have hPeriod : quotientBesselPeriod (Matrix.UnitaryGroup.haarProbMeasure n)
      (decomposableBesselCorankOneEmb n)
      (unitaryMatrixCoeff (localBesselStdUnitaryAction (n + 1)) w
        (EuclideanSpace.single 0 (1 : ℂ)))
      (unitaryMatrixCoeff (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ) z 1) =
      w 0 * z := by
    rw [quotientBesselPeriod_def]
    have hpt : ∀ h : Matrix.unitaryGroup (Fin n) ℂ,
        unitaryMatrixCoeff (localBesselStdUnitaryAction (n + 1)) w
            (EuclideanSpace.single 0 (1 : ℂ)) (decomposableBesselCorankOneEmb n h) *
          unitaryMatrixCoeff (localBesselTrivAction (Matrix.unitaryGroup (Fin n) ℂ) ℂ) z 1 h =
          w 0 * z := by
      intro h
      rw [centralBessel_stdUnitary_matrixCoeff_eq_sum, Fin.sum_univ_succ,
        decomposableBesselCorankOneEmb_apply_zero_zero, mul_one]
      have htail : ∑ j : Fin n, w j.succ *
          (decomposableBesselCorankOneEmb n h :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 j.succ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by
          rw [decomposableBesselCorankOneEmb_apply_zero_succ, mul_zero]
      rw [htail, add_zero, unitaryMatrixCoeff_apply, localBesselTrivAction_apply,
        RCLike.inner_apply, map_one, mul_one]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const]
    simp
  rw [normalizedBesselQuotient_def, hPeriod, hSG.peterssonNormSq_eq w, hSH.peterssonNormSq_eq z,
    normalizedLocalBessel_def, centralBessel_localBesselDiag_corankOne_eq w z,
    Complex.ofReal_re, one_mul, one_mul, norm_mul, mul_pow, Nat.cast_add, Nat.cast_one]
  calc
    (‖w 0‖ ^ 2 * ‖z‖ ^ 2) / (((n : ℝ) + 1)⁻¹ * ‖w‖ ^ 2 * ‖z‖ ^ 2) =
        (‖w 0‖ ^ 2 * ‖z‖ ^ 2) / (((n : ℝ) + 1)⁻¹ * (‖w‖ ^ 2 * ‖z‖ ^ 2)) := by rw [mul_assoc]
    _ = ((n : ℝ) + 1) * ((‖w 0‖ ^ 2 * ‖z‖ ^ 2) / (‖w‖ ^ 2 * ‖z‖ ^ 2)) := by
      rw [div_mul_eq_div_div_swap, div_inv_eq_mul, mul_comm]

/-- **Multi-Place Decomposable Corank-One Unitary Factorization**:
across any finite set of places `ι` with ranks `n v : ℕ`, `normalizedBesselQuotient` on
`decomposableBesselMatrixForm` equals `(∏ v, (n v + 1 : ℝ)) * ∏ v, normalizedLocalBessel`. -/
theorem decomposableBesselMatrixForm_corankOne_pi_eq {ι : Type*} [Fintype ι]
    (n : ι → ℕ)
    (w : ∀ v, EuclideanSpace ℂ (Fin (n v + 1))) (z : ι → ℂ) :
    normalizedBesselQuotient
        (Measure.pi fun v ↦ Matrix.UnitaryGroup.haarProbMeasure (n v + 1))
        (Measure.pi fun v ↦ Matrix.UnitaryGroup.haarProbMeasure (n v))
        (fun x v ↦ decomposableBesselCorankOneEmb (n v) (x v))
        (decomposableBesselMatrixForm (fun v ↦ localBesselStdUnitaryAction (n v + 1)) w
          (fun v ↦ EuclideanSpace.single (0 : Fin (n v + 1)) (1 : ℂ)))
        (decomposableBesselMatrixForm
          (fun v ↦ localBesselTrivAction (Matrix.unitaryGroup (Fin (n v)) ℂ) ℂ) z
          (fun _ ↦ (1 : ℂ))) =
      (∏ v, ((n v : ℝ) + 1)) *
        ∏ v, normalizedLocalBessel (Matrix.UnitaryGroup.haarProbMeasure (n v)) 1
          (localBesselCorankOneAction (n v))
          (localBesselTrivAction (Matrix.unitaryGroup (Fin (n v)) ℂ) ℂ) (w v) (z v) := by
  rw [decomposableBesselMatrixForm_normalizedQuotient_eq_prod]
  simp_rw [centralBessel_normalizedQuotient_corankOne_eq]
  rw [Finset.prod_mul_distrib]

/-- **Nontrivial Winding $U(1) \hookrightarrow U(2)$ Matrix-Coefficient Bridge**:
along `torusBesselRankOneEmb` paired with `localBesselConjWindingAction`, `normalizedBesselQuotient`
at `(EuclideanSpace.single 0 1, 1)` evaluates to `2` and equals `2 * normalizedLocalBessel`. -/
theorem centralBessel_normalizedQuotient_torusWinding_eq :
    unitaryMatrixCoeff (localBesselStdUnitaryAction 2)
        (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 0 (1 : ℂ)) =
        torusBesselModeG 1 ∧
      unitaryMatrixCoeff localBesselConjWindingAction (1 : ℂ) (1 : ℂ) = torusBesselModeH 1 ∧
      IsSphericalNormalized (Matrix.UnitaryGroup.haarProbMeasure 1) 1
        (restrictUnitaryAction torusBesselRankOneEmb (localBesselStdUnitaryAction 2))
        localBesselConjWindingAction (EuclideanSpace.single 0 (1 : ℂ)) (1 : ℂ) ∧
      normalizedBesselQuotient
        (Matrix.UnitaryGroup.haarProbMeasure 2) (Matrix.UnitaryGroup.haarProbMeasure 1)
        torusBesselRankOneEmb
        (unitaryMatrixCoeff (localBesselStdUnitaryAction 2)
          (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 0 (1 : ℂ)))
        (unitaryMatrixCoeff localBesselConjWindingAction (1 : ℂ) (1 : ℂ)) =
        2 * normalizedLocalBessel (Matrix.UnitaryGroup.haarProbMeasure 1) 1
          (restrictUnitaryAction torusBesselRankOneEmb (localBesselStdUnitaryAction 2))
          localBesselConjWindingAction (EuclideanSpace.single 0 (1 : ℂ)) (1 : ℂ) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have hG_eq : unitaryMatrixCoeff (localBesselStdUnitaryAction 2) e₀ e₀ = torusBesselModeG 1 := by
    funext g
    rw [unitaryMatrixCoeff_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
      localBesselStdUnitaryAction_single_apply, torusBesselModeG_apply, pow_one]
  have hH_eq : unitaryMatrixCoeff localBesselConjWindingAction (1 : ℂ) (1 : ℂ) =
      torusBesselModeH 1 := by
    funext h
    rw [unitaryMatrixCoeff_apply, localBesselConjWindingAction_apply, RCLike.inner_apply,
      map_one, mul_one, mul_one, torusBesselModeH_apply, pow_one]
  have he₀_ne : e₀ ≠ 0 := by
    intro hzero
    have hnorm : ‖e₀‖ = 0 := by rw [hzero, norm_zero]
    simp [e₀] at hnorm
  have hDiag : localBesselDiag (Matrix.UnitaryGroup.haarProbMeasure 1)
      (restrictUnitaryAction torusBesselRankOneEmb (localBesselStdUnitaryAction 2))
      localBesselConjWindingAction e₀ (1 : ℂ) = 1 := by
    rw [localBesselDiag_def, localBesselIntegral_def]
    have hpt : ∀ h : Matrix.unitaryGroup (Fin 1) ℂ,
        localBesselIntegrand
          (restrictUnitaryAction torusBesselRankOneEmb (localBesselStdUnitaryAction 2))
          localBesselConjWindingAction e₀ e₀ (1 : ℂ) (1 : ℂ) h = 1 := fun h ↦ by
      rw [localBesselIntegrand_restrict, hG_eq, hH_eq, torusBesselModeG_apply,
        torusBesselModeH_apply, pow_one, pow_one, torusBesselRankOneEmb_apply_zero_zero, mul_comm]
      exact centralBessel_u1_star_mul_self h
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const]
    simp
  have hSph : IsSphericalNormalized (Matrix.UnitaryGroup.haarProbMeasure 1) 1
      (restrictUnitaryAction torusBesselRankOneEmb (localBesselStdUnitaryAction 2))
      localBesselConjWindingAction e₀ (1 : ℂ) := by
    rw [isSphericalNormalized_iff]
    refine ⟨one_ne_zero, he₀_ne, one_ne_zero, ?_⟩
    rw [hDiag]
    simp [e₀]
  refine ⟨hG_eq, hH_eq, hSph, ?_⟩
  change normalizedBesselQuotient (Matrix.UnitaryGroup.haarProbMeasure 2)
      (Matrix.UnitaryGroup.haarProbMeasure 1) torusBesselRankOneEmb
      (unitaryMatrixCoeff (localBesselStdUnitaryAction 2) e₀ e₀)
      (unitaryMatrixCoeff localBesselConjWindingAction (1 : ℂ) (1 : ℂ)) =
    2 * normalizedLocalBessel (Matrix.UnitaryGroup.haarProbMeasure 1) 1
      (restrictUnitaryAction torusBesselRankOneEmb (localBesselStdUnitaryAction 2))
      localBesselConjWindingAction e₀ (1 : ℂ)
  rw [hG_eq, hH_eq, normalizedBesselQuotient_torusBesselMode_one,
    normalizedLocalBessel_eq_one_of_isSphericalNormalized hSph, mul_one]

/-- Linear representation `Representation ℂ G E` induced by `π : G →* (E →ₗᵢ[ℂ] E)`. -/
def centralBesselUnitaryRep {G E : Type*} [Monoid G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : G →* (E →ₗᵢ[ℂ] E)) : Representation ℂ G E where
  toFun g := (π g).toLinearMap
  map_one' := LinearMap.ext fun v ↦ by
    change π 1 v = v
    rw [map_one]
    rfl
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ by
    change π (g₁ * g₂) v = π g₁ (π g₂ v)
    rw [map_mul]
    rfl

/-- Pointwise evaluation of `GlobalBessel.centralBesselUnitaryRep`. -/
@[simp] theorem centralBesselUnitaryRep_apply {G E : Type*} [Monoid G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : G →* (E →ₗᵢ[ℂ] E)) (g : G) (v : E) :
    centralBesselUnitaryRep π g v = π g v := rfl

/-- Local matrix-coefficient Bessel bilinear form `(v_H, v_G) ↦ localBesselIntegral μH
(restrictUnitaryAction ι πG) πH v_G w_G v_H w_H` on a finite Borel space `(H, μH)`. -/
noncomputable def centralBesselLocalBilinearForm {G H E_G E_H : Type*}
    [Monoid G] [TopologicalSpace H] [Monoid H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [NormedAddCommGroup E_G] [InnerProductSpace ℂ E_G]
    [NormedAddCommGroup E_H] [InnerProductSpace ℂ E_H]
    (μH : Measure H) [IsFiniteMeasure μH] (ι : H →* G)
    {πG : G →* (E_G →ₗᵢ[ℂ] E_G)} {πH : H →* (E_H →ₗᵢ[ℂ] E_H)}
    (hπG_res : IsContinuousUnitaryAction (restrictUnitaryAction ι πG))
    (hπH : IsContinuousUnitaryAction πH) (w_G : E_G) (w_H : E_H) :
    E_H →ₗ[ℂ] E_G →ₗ[ℂ] ℂ where
  toFun v_H :=
    { toFun := fun v_G ↦ localBesselIntegral μH (restrictUnitaryAction ι πG) πH v_G w_G v_H w_H
      map_add' := fun v_G1 v_G2 ↦ localBesselIntegral_add_v1 μH
        (integrable_localBesselIntegrand μH hπG_res hπH v_G1 w_G v_H w_H)
        (integrable_localBesselIntegrand μH hπG_res hπH v_G2 w_G v_H w_H)
      map_smul' := fun _ _ ↦ by simp [localBesselIntegral_smul_v1] }
  map_add' v_H1 v_H2 := LinearMap.ext fun v_G ↦ localBesselIntegral_add_v2 μH
    (integrable_localBesselIntegrand μH hπG_res hπH v_G w_G v_H1 w_H)
    (integrable_localBesselIntegrand μH hπG_res hπH v_G w_G v_H2 w_H)
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [localBesselIntegral_smul_v2]

/-- Evaluation of `centralBesselLocalBilinearForm` at `(v_H, v_G)`. -/
@[simp] theorem centralBesselLocalBilinearForm_apply {G H E_G E_H : Type*}
    [Monoid G] [TopologicalSpace H] [Monoid H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [NormedAddCommGroup E_G] [InnerProductSpace ℂ E_G]
    [NormedAddCommGroup E_H] [InnerProductSpace ℂ E_H]
    (μH : Measure H) [IsFiniteMeasure μH] (ι : H →* G)
    {πG : G →* (E_G →ₗᵢ[ℂ] E_G)} {πH : H →* (E_H →ₗᵢ[ℂ] E_H)}
    (hπG_res : IsContinuousUnitaryAction (restrictUnitaryAction ι πG))
    (hπH : IsContinuousUnitaryAction πH) (w_G : E_G) (w_H : E_H) (v_H : E_H) (v_G : E_G) :
    centralBesselLocalBilinearForm μH ι hπG_res hπH w_G w_H v_H v_G =
      localBesselIntegral μH (restrictUnitaryAction ι πG) πH v_G w_G v_H w_H := rfl

/-- **Bridge to `BesselSubgroup.IsBesselBilinearForm`**: on any right-invariant finite Borel
measure `μH`, `centralBesselLocalBilinearForm` satisfies `IsBesselBilinearForm`. -/
theorem isBesselBilinearForm_centralBesselLocalBilinearForm {G H E_G E_H : Type*}
    [Monoid G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [MeasurableMul H] [NormedAddCommGroup E_G] [InnerProductSpace ℂ E_G]
    [NormedAddCommGroup E_H] [InnerProductSpace ℂ E_H]
    (μH : Measure H) [IsFiniteMeasure μH] [μH.IsMulRightInvariant] (ι : H →* G)
    {πG : G →* (E_G →ₗᵢ[ℂ] E_G)} {πH : H →* (E_H →ₗᵢ[ℂ] E_H)}
    (hπG_res : IsContinuousUnitaryAction (restrictUnitaryAction ι πG))
    (hπH : IsContinuousUnitaryAction πH) (w_G : E_G) (w_H : E_H) :
    IsBesselBilinearForm ι (centralBesselUnitaryRep πH) (centralBesselUnitaryRep πG)
      (1 : H →* ℂˣ) (centralBesselLocalBilinearForm μH ι hπG_res hπH w_G w_H) := by
  rw [← mem_besselBilinearSubmodule]
  intro h v_H v_G
  simp only [centralBesselLocalBilinearForm_apply, centralBesselUnitaryRep_apply,
    MonoidHom.one_apply, Units.val_one, one_mul]
  exact localBesselIntegral_translate_right μH (restrictUnitaryAction ι πG) πH h v_G w_G v_H w_H

/-- **Multiplicity-One Tensor Proportionality for Local Matrix-Coefficient Bessel Forms**:
bridges `centralBesselLocalBilinearForm` with `eq_eval_smul_of_rankOne_besselHom`. -/
theorem centralBesselLocalBilinearForm_tensor_proportional {Ga Ha Gb Hb E_Ga E_Ha E_Gb E_Hb : Type*}
    [Monoid Ga] [Group Ha] [TopologicalSpace Ha] [MeasurableSpace Ha] [OpensMeasurableSpace Ha]
    [Monoid Gb] [Group Hb] [TopologicalSpace Hb] [MeasurableSpace Hb] [OpensMeasurableSpace Hb]
    [NormedAddCommGroup E_Ga] [InnerProductSpace ℂ E_Ga]
    [NormedAddCommGroup E_Ha] [InnerProductSpace ℂ E_Ha]
    [NormedAddCommGroup E_Gb] [InnerProductSpace ℂ E_Gb]
    [NormedAddCommGroup E_Hb] [InnerProductSpace ℂ E_Hb]
    (μHa : Measure Ha) [IsFiniteMeasure μHa] (μHb : Measure Hb) [IsFiniteMeasure μHb]
    (ιa : Ha →* Ga) (ιb : Hb →* Gb)
    {πGa : Ga →* (E_Ga →ₗᵢ[ℂ] E_Ga)} {πHa : Ha →* (E_Ha →ₗᵢ[ℂ] E_Ha)}
    {πGb : Gb →* (E_Gb →ₗᵢ[ℂ] E_Gb)} {πHb : Hb →* (E_Hb →ₗᵢ[ℂ] E_Hb)}
    (hπGa : IsContinuousUnitaryAction (restrictUnitaryAction ιa πGa))
    (hπHa : IsContinuousUnitaryAction πHa)
    (hπGb : IsContinuousUnitaryAction (restrictUnitaryAction ιb πGb))
    (hπHb : IsContinuousUnitaryAction πHb)
    {w_Ga : E_Ga} {w_Ha : E_Ha} {w_Gb : E_Gb} {w_Hb : E_Hb}
    (huA : localBesselDiag μHa (restrictUnitaryAction ιa πGa) πHa w_Ga w_Ha = 1)
    (huB : localBesselDiag μHb (restrictUnitaryAction ιb πGb) πHb w_Gb w_Hb = 1)
    (hRankA : ∀ La : E_Ha →ₗ[ℂ] E_Ga →ₗ[ℂ] ℂ,
      IsBesselBilinearForm ιa (centralBesselUnitaryRep πHa) (centralBesselUnitaryRep πGa)
        (1 : Ha →* ℂˣ) La →
        ∃ ca : ℂ, La = ca • centralBesselLocalBilinearForm μHa ιa hπGa hπHa w_Ga w_Ha)
    (hRankB : ∀ Lb : E_Hb →ₗ[ℂ] E_Gb →ₗ[ℂ] ℂ,
      IsBesselBilinearForm ιb (centralBesselUnitaryRep πHb) (centralBesselUnitaryRep πGb)
        (1 : Hb →* ℂˣ) Lb →
        ∃ cb : ℂ, Lb = cb • centralBesselLocalBilinearForm μHb ιb hπGb hπHb w_Gb w_Hb)
    {B : (E_Ha ⊗[ℂ] E_Hb) →ₗ[ℂ] (E_Ga ⊗[ℂ] E_Gb) →ₗ[ℂ] ℂ}
    (hB : IsBesselBilinearForm (ιa.prodMap ιb)
      (Representation.tprod ((centralBesselUnitaryRep πHa).comp (MonoidHom.fst Ha Hb))
        ((centralBesselUnitaryRep πHb).comp (MonoidHom.snd Ha Hb)))
      (Representation.tprod ((centralBesselUnitaryRep πGa).comp (MonoidHom.fst Ga Gb))
        ((centralBesselUnitaryRep πGb).comp (MonoidHom.snd Ga Gb)))
      (((1 : Ha →* ℂˣ).comp (MonoidHom.fst Ha Hb)) *
        ((1 : Hb →* ℂˣ).comp (MonoidHom.snd Ha Hb))) B) :
    B = B (w_Ha ⊗ₜ[ℂ] w_Hb) (w_Ga ⊗ₜ[ℂ] w_Gb) •
      besselFunctionalTensorForm
        (centralBesselLocalBilinearForm μHa ιa hπGa hπHa w_Ga w_Ha)
        (centralBesselLocalBilinearForm μHb ιb hπGb hπHb w_Gb w_Hb) := by
  have huA' : centralBesselLocalBilinearForm μHa ιa hπGa hπHa w_Ga w_Ha w_Ha w_Ga = 1 := by
    rw [centralBesselLocalBilinearForm_apply, ← localBesselDiag_def, huA]
  have huB' : centralBesselLocalBilinearForm μHb ιb hπGb hπHb w_Gb w_Hb w_Hb w_Gb = 1 := by
    rw [centralBesselLocalBilinearForm_apply, ← localBesselDiag_def, huB]
  exact eq_eval_smul_of_rankOne_besselHom hRankA hRankB huA' huB' hB

end SchurAndUnitaryBridge

end GlobalBessel
