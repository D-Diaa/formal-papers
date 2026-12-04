module

public import PaperLib.NumberTheory.PadicFourier.Distribution
public import Mathlib.Analysis.Normed.Operator.Extend

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Plancherel $L^2$ Fourier Isometry and $L^1$ Uniform Continuity on $\mathbb{Q}_p^n$

This module extends the canonical $p$-adic Fourier transform from the Schwartz--Bruhat space
$\mathcal{D}(\mathbb{Q}_p^n)$ to the Hilbert space $L^2(\mathbb{Q}_p^n, \mu_p^n)$ and
establishes the fundamental $L^1$ and $L^1 \cap L^2$ Fourier-analytic properties on
$\mathbb{Q}_p^n = (\mathrm{Fin}\,n \to \mathbb{Q}_p)$ over
`PaperLib.NumberTheory.PadicFourier.Distribution`:

1. **Dense embedding of `BruhatTestFunction p n` into $L^2(\mathbb{Q}_p^n, \mu_p^n)$**:
   the linear embedding `bruhatToLp p n`, its dense range `denseRange_bruhatToLp`, inner-product
   and $L^2$-norm formulas, and Plancherel norm preservation for `bruhatFourierCLE p n`.
2. **Unitary $L^2$ Fourier--Plancherel equivalence**: the unitary linear isometric equivalence
   `padicFourierL2 p n : Lp ℂ 2 (padicAddHaar p n) ≃ₗᵢ[ℂ] Lp ℂ 2 (padicAddHaar p n)` and its
   inverse `padicInvFourierL2 p n`, intertwining `bruhatToLp`, preserving norms and inner
   products, and satisfying $L^2$ reflection-inversion symmetry.
3. **$L^1 \cap L^2$ agreement, Plancherel/Parseval, and uniqueness**: agreement of
   `padicFourierL2` and `padicInvFourierL2` with the integral transforms `padicFourier` and
   `padicInvFourier` on $L^1 \cap L^2$, the resulting `MemLp`, `eLpNorm`, norm-squared, and
   inner-product Plancherel/Parseval identities, and uniqueness of the $L^2$ isometry extending
   `bruhatFourierCLE p n`.
4. **$L^1 \to L^\infty$ bound and uniform continuity**: pointwise supremum bound
   $\|\mathcal{F}_p f(y)\| \le \|f\|_{L^1}$ and uniform continuity of $\mathcal{F}_p f$ and
   $\mathcal{F}_p^{-1} f$ for every $f \in L^1(\mathbb{Q}_p^n, \mu_p^n)$.
5. **Concrete $2$-adic non-vacuity witnesses**: `padicFourierL2_unitBall_two_witness` and
   `uniformContinuous_padicFourier_unitBall_two_witness`.

## Main declarations

* `PadicAnalysis.bruhatToLp`, `PadicAnalysis.denseRange_bruhatToLp`,
  `PadicAnalysis.norm_bruhatToLp_eq`, `PadicAnalysis.norm_bruhatToLp_bruhatFourierCLE`:
  dense Schwartz--Bruhat embedding into $L^2(\mathbb{Q}_p^n, \mu_p^n)$.
* `PadicAnalysis.padicFourierL2`, `PadicAnalysis.padicInvFourierL2`,
  `PadicAnalysis.padicFourierL2_bruhatToLp`, `PadicAnalysis.padicInvFourierL2_bruhatToLp`,
  `PadicAnalysis.norm_padicFourierL2`, `PadicAnalysis.inner_padicFourierL2`,
  `PadicAnalysis.padicFourierL2_padicFourierL2_eq_neg`,
  `PadicAnalysis.padicInvFourierL2_coeFn_neg`: unitary $L^2$ Fourier equivalence and symmetry.
* `PadicAnalysis.coeFn_padicFourierL2_toLp`, `PadicAnalysis.coeFn_padicInvFourierL2_toLp`,
  `PadicAnalysis.memLp_padicFourier_two`, `PadicAnalysis.eLpNorm_padicFourier_two_eq`,
  `PadicAnalysis.integral_norm_sq_padicFourier_eq`,
  `PadicAnalysis.integral_inner_padicFourier_eq`,
  `PadicAnalysis.existsUnique_linearIsometry_padicFourierL2`: $L^1 \cap L^2$ agreement,
  Plancherel/Parseval identities, and uniqueness.
* `PadicAnalysis.norm_padicFourier_le`, `PadicAnalysis.uniformContinuous_padicFourier`,
  `PadicAnalysis.uniformContinuous_padicInvFourier`: $L^1 \to L^\infty$ bound and uniform
  continuity.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PadicAnalysis

/-! ### Dense Embedding of `BruhatTestFunction` into $L^2(\mathbb{Q}_p^n, \mu_p^n)$ -/

section BruhatToLp

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Canonical $\mathbb{C}$-linear embedding of the Schwartz--Bruhat space
`BruhatTestFunction p n` into $L^2(\mathbb{Q}_p^n, \mu_p^n)$. -/
noncomputable def bruhatToLp : BruhatTestFunction p n →ₗ[ℂ] Lp ℂ 2 (padicAddHaar p n) where
  toFun φ := φ.memLp.toLp φ
  map_add' φ ψ := by
    refine Lp.ext ?_
    filter_upwards [(φ + ψ).memLp.coeFn_toLp,
      Lp.coeFn_add (φ.memLp.toLp φ) (ψ.memLp.toLp ψ),
      φ.memLp.coeFn_toLp, ψ.memLp.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, BruhatTestFunction.add_apply]
  map_smul' c φ := by
    refine Lp.ext ?_
    filter_upwards [(c • φ).memLp.coeFn_toLp,
      Lp.coeFn_smul c (φ.memLp.toLp φ), φ.memLp.coeFn_toLp] with x h1 h2 h3
    dsimp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h3, BruhatTestFunction.smul_apply]

/-- Definitional formula for `PadicAnalysis.bruhatToLp`. -/
theorem bruhatToLp_def :
    (bruhatToLp p n : BruhatTestFunction p n → Lp ℂ 2 (padicAddHaar p n)) =
      fun φ ↦ φ.memLp.toLp φ := by
  unfold bruhatToLp
  rfl

/-- Evaluation of `PadicAnalysis.bruhatToLp` as `MemLp.toLp`. -/
theorem bruhatToLp_apply (φ : BruhatTestFunction p n) :
    bruhatToLp p n φ = φ.memLp.toLp φ := by
  unfold bruhatToLp
  rfl

/-- Almost-everywhere representative of `bruhatToLp p n φ` is `φ`. -/
theorem coeFn_bruhatToLp (φ : BruhatTestFunction p n) :
    (⇑(bruhatToLp p n φ)) =ᵐ[padicAddHaar p n] φ := by
  rw [bruhatToLp_apply]
  exact φ.memLp.coeFn_toLp

/-- Injectivity of `PadicAnalysis.bruhatToLp`. -/
theorem bruhatToLp_injective : Function.Injective (bruhatToLp p n) := by
  intro φ ψ hEq
  have hae : (φ : (Fin n → ℚ_[p]) → ℂ) =ᵐ[padicAddHaar p n] ψ := by
    filter_upwards [coeFn_bruhatToLp p n φ, coeFn_bruhatToLp p n ψ] with x hφ hψ
    rw [← hφ, ← hψ, hEq]
  exact BruhatTestFunction.ext <| congr_fun <|
    (Continuous.ae_eq_iff_eq (padicAddHaar p n) φ.continuous ψ.continuous).mp hae

/-- Dense range of `PadicAnalysis.bruhatToLp` in $L^2(\mathbb{Q}_p^n, \mu_p^n)$. -/
theorem denseRange_bruhatToLp : DenseRange (bruhatToLp p n) := by
  refine (dense_localSchwartz_padicLp p n).mono ?_
  rintro g ⟨f, hf, rfl⟩
  exact ⟨BruhatTestFunction.ofLocalSchwartz f hf, by rw [bruhatToLp_apply]; rfl⟩

/-- Inner product of two embedded Schwartz--Bruhat functions in $L^2(\mathbb{Q}_p^n, \mu_p^n)$. -/
theorem inner_bruhatToLp (φ ψ : BruhatTestFunction p n) :
    ⟪bruhatToLp p n φ, bruhatToLp p n ψ⟫_ℂ =
      ∫ x, ψ x * star (φ x) ∂(padicAddHaar p n) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bruhatToLp p n φ, coeFn_bruhatToLp p n ψ] with x hφ hψ
  rw [hφ, hψ, RCLike.inner_apply, ← RCLike.star_def]

/-- Squared $L^2$-norm formula for `bruhatToLp p n φ`. -/
theorem norm_bruhatToLp_eq (φ : BruhatTestFunction p n) :
    ‖bruhatToLp p n φ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂(padicAddHaar p n) := by
  have hinner : ⟪bruhatToLp p n φ, bruhatToLp p n φ⟫_ℂ =
      ((∫ x, ‖φ x‖ ^ 2 ∂(padicAddHaar p n) : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bruhatToLp p n φ] with x hφ
    rw [hφ, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [inner_self_eq_norm_sq_to_K] at hinner
  exact Complex.ofReal_injective (by simpa using hinner)

/-- Plancherel norm preservation for `bruhatFourierCLE` under `bruhatToLp`. -/
theorem norm_bruhatToLp_bruhatFourierCLE (φ : BruhatTestFunction p n) :
    ‖bruhatToLp p n (bruhatFourierCLE p n φ)‖ = ‖bruhatToLp p n φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_bruhatToLp_eq, norm_bruhatToLp_eq]
  simp_rw [bruhatFourierCLE_apply]
  exact integral_norm_sq_padicFourier p n φ.mem_localSchwartz

end BruhatToLp

/-! ### Unitary $L^2$ Fourier--Plancherel Equivalence -/

section PadicFourierL2

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Unitary $L^2$ $p$-adic Fourier--Plancherel equivalence
$\mathcal{F}_p \colon L^2(\mathbb{Q}_p^n, \mu_p^n) \xrightarrow{\sim}
L^2(\mathbb{Q}_p^n, \mu_p^n)$. -/
noncomputable def padicFourierL2 :
    Lp ℂ 2 (padicAddHaar p n) ≃ₗᵢ[ℂ] Lp ℂ 2 (padicAddHaar p n) :=
  (bruhatFourierCLE p n).toLinearEquiv.extendOfIsometry
    (bruhatToLp p n) (bruhatToLp p n)
    (denseRange_bruhatToLp p n) (denseRange_bruhatToLp p n)
    (norm_bruhatToLp_bruhatFourierCLE p n)

/-- Definitional formula for `PadicAnalysis.padicFourierL2`. -/
theorem padicFourierL2_def :
    padicFourierL2 p n =
      (bruhatFourierCLE p n).toLinearEquiv.extendOfIsometry
        (bruhatToLp p n) (bruhatToLp p n)
        (denseRange_bruhatToLp p n) (denseRange_bruhatToLp p n)
        (norm_bruhatToLp_bruhatFourierCLE p n) := by
  unfold padicFourierL2
  rfl

/-- Unitary $L^2$ inverse $p$-adic Fourier--Plancherel equivalence
$\mathcal{F}_p^{-1} \colon L^2(\mathbb{Q}_p^n, \mu_p^n) \xrightarrow{\sim}
L^2(\mathbb{Q}_p^n, \mu_p^n)$. -/
noncomputable def padicInvFourierL2 :
    Lp ℂ 2 (padicAddHaar p n) ≃ₗᵢ[ℂ] Lp ℂ 2 (padicAddHaar p n) :=
  (padicFourierL2 p n).symm

/-- Definitional formula for `PadicAnalysis.padicInvFourierL2`. -/
theorem padicInvFourierL2_def :
    padicInvFourierL2 p n = (padicFourierL2 p n).symm := by
  unfold padicInvFourierL2
  rfl

/-- Symmetry of `padicInvFourierL2` and `padicFourierL2`. -/
theorem padicInvFourierL2_symm : (padicInvFourierL2 p n).symm = padicFourierL2 p n := by
  rw [padicInvFourierL2_def]
  rfl

/-- `padicFourierL2` agrees with `bruhatFourierCLE` on embedded Schwartz--Bruhat functions. -/
@[simp, grind =] theorem padicFourierL2_bruhatToLp (φ : BruhatTestFunction p n) :
    padicFourierL2 p n (bruhatToLp p n φ) = bruhatToLp p n (bruhatFourierCLE p n φ) := by
  rw [padicFourierL2_def]
  exact LinearEquiv.extendOfIsometry_eq (bruhatFourierCLE p n).toLinearEquiv
    (bruhatToLp p n) (bruhatToLp p n)
    (denseRange_bruhatToLp p n) (denseRange_bruhatToLp p n)
    (norm_bruhatToLp_bruhatFourierCLE p n) φ

/-- `padicInvFourierL2` agrees with `(bruhatFourierCLE p n).symm` on embedded Schwartz--Bruhat
functions. -/
@[simp, grind =] theorem padicInvFourierL2_bruhatToLp (φ : BruhatTestFunction p n) :
    padicInvFourierL2 p n (bruhatToLp p n φ) =
      bruhatToLp p n ((bruhatFourierCLE p n).symm φ) := by
  rw [padicInvFourierL2_def, padicFourierL2_def]
  exact LinearEquiv.extendOfIsometry_symm_eq (bruhatFourierCLE p n).toLinearEquiv
    (bruhatToLp p n) (bruhatToLp p n)
    (denseRange_bruhatToLp p n) (denseRange_bruhatToLp p n)
    (norm_bruhatToLp_bruhatFourierCLE p n) φ

/-- Left $L^2$ Fourier inversion $\mathcal{F}_p^{-1}(\mathcal{F}_p f) = f$. -/
@[simp, grind =] theorem padicInvFourierL2_padicFourierL2 (f : Lp ℂ 2 (padicAddHaar p n)) :
    padicInvFourierL2 p n (padicFourierL2 p n f) = f := by
  rw [padicInvFourierL2_def]
  exact (padicFourierL2 p n).symm_apply_apply f

/-- Right $L^2$ Fourier inversion $\mathcal{F}_p(\mathcal{F}_p^{-1} f) = f$. -/
@[simp, grind =] theorem padicFourierL2_padicInvFourierL2 (f : Lp ℂ 2 (padicAddHaar p n)) :
    padicFourierL2 p n (padicInvFourierL2 p n f) = f := by
  rw [padicInvFourierL2_def]
  exact (padicFourierL2 p n).apply_symm_apply f

/-- $L^2$ Plancherel norm preservation for `padicFourierL2`. -/
theorem norm_padicFourierL2 (f : Lp ℂ 2 (padicAddHaar p n)) :
    ‖padicFourierL2 p n f‖ = ‖f‖ :=
  (padicFourierL2 p n).norm_map f

/-- $L^2$ Parseval inner-product preservation for `padicFourierL2`. -/
theorem inner_padicFourierL2 (f g : Lp ℂ 2 (padicAddHaar p n)) :
    ⟪padicFourierL2 p n f, padicFourierL2 p n g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (padicFourierL2 p n).inner_map_map f g

/-- $L^2$ Plancherel norm preservation for `padicInvFourierL2`. -/
theorem norm_padicInvFourierL2 (f : Lp ℂ 2 (padicAddHaar p n)) :
    ‖padicInvFourierL2 p n f‖ = ‖f‖ :=
  (padicInvFourierL2 p n).norm_map f

/-- $L^2$ Parseval inner-product preservation for `padicInvFourierL2`. -/
theorem inner_padicInvFourierL2 (f g : Lp ℂ 2 (padicAddHaar p n)) :
    ⟪padicInvFourierL2 p n f, padicInvFourierL2 p n g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (padicInvFourierL2 p n).inner_map_map f g

/-- Negation $x \mapsto -x$ preserves the canonical $p$-adic Haar measure `padicAddHaar p n`. -/
theorem measurePreserving_neg_padicAddHaar :
    MeasurePreserving Neg.neg (padicAddHaar p n) (padicAddHaar p n) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs]
  have hpre : (Neg.neg ⁻¹' s : Set (Fin n → ℚ_[p])) = ((-1 : ℚ_[p]ˣ) : ℚ_[p]) • s := by
    ext x
    simp only [mem_preimage, mem_smul_set, Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩,
      fun ⟨y, hy, hyx⟩ ↦ show -x ∈ s by rw [← hyx, neg_neg]; exact hy⟩
  rw [hpre, padicAddHaar_smul_units]
  simp

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma bruhatNeg_mem_localSchwartz (φ : BruhatTestFunction p n) :
    (fun x : Fin n → ℚ_[p] ↦ φ (-x)) ∈ localSchwartz (Fin n → ℚ_[p]) :=
  localSchwartz_comp_homeomorph φ.mem_localSchwartz (Homeomorph.neg _)

private lemma compMeasurePreserving_neg_bruhatToLp (φ : BruhatTestFunction p n) :
    Lp.compMeasurePreserving Neg.neg (measurePreserving_neg_padicAddHaar p n)
        (bruhatToLp p n φ) =
      bruhatToLp p n
        (BruhatTestFunction.ofLocalSchwartz _ (bruhatNeg_mem_localSchwartz p n φ)) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (bruhatToLp p n φ)
      (measurePreserving_neg_padicAddHaar p n),
    coeFn_bruhatToLp p n
      (BruhatTestFunction.ofLocalSchwartz _ (bruhatNeg_mem_localSchwartz p n φ)),
    (measurePreserving_neg_padicAddHaar p n).quasiMeasurePreserving.ae_eq_comp
      (coeFn_bruhatToLp p n φ)] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h1 h3
  rw [h1, h2, h3]
  rfl

/-- Self-dual $L^2$ Fourier inversion symmetry $\mathcal{F}_p(\mathcal{F}_p f)(x) = f(-x)$. -/
theorem padicFourierL2_padicFourierL2_eq_neg (f : Lp ℂ 2 (padicAddHaar p n)) :
    padicFourierL2 p n (padicFourierL2 p n f) =
      Lp.compMeasurePreserving Neg.neg (measurePreserving_neg_padicAddHaar p n) f := by
  refine (denseRange_bruhatToLp p n).induction_on f ?_ fun φ ↦ ?_
  · exact isClosed_eq
      ((padicFourierL2 p n).continuous.comp (padicFourierL2 p n).continuous)
      (Lp.isometry_compMeasurePreserving (measurePreserving_neg_padicAddHaar p n)).continuous
  · rw [padicFourierL2_bruhatToLp, padicFourierL2_bruhatToLp,
      compMeasurePreserving_neg_bruhatToLp]
    congr 1
    ext x
    rw [bruhatFourierCLE_apply, coe_bruhatFourierCLE]
    exact padicFourier_padicFourier p n φ.mem_localSchwartz x

/-- $L^2$ relation between `padicInvFourierL2` and reflected `padicFourierL2`. -/
theorem padicInvFourierL2_eq_neg_padicFourierL2 (f : Lp ℂ 2 (padicAddHaar p n)) :
    padicInvFourierL2 p n f =
      Lp.compMeasurePreserving Neg.neg (measurePreserving_neg_padicAddHaar p n)
        (padicFourierL2 p n f) := by
  refine (denseRange_bruhatToLp p n).induction_on f ?_ fun φ ↦ ?_
  · refine isClosed_eq (padicInvFourierL2 p n).continuous ?_
    exact (Lp.isometry_compMeasurePreserving
      (measurePreserving_neg_padicAddHaar p n)).continuous.comp
      (padicFourierL2 p n).continuous
  · rw [padicInvFourierL2_bruhatToLp, padicFourierL2_bruhatToLp,
      compMeasurePreserving_neg_bruhatToLp]
    congr 1

/-- Almost-everywhere reflection formula for `padicInvFourierL2`. -/
theorem padicInvFourierL2_coeFn_neg (f : Lp ℂ 2 (padicAddHaar p n)) :
    (⇑(padicInvFourierL2 p n f)) =ᵐ[padicAddHaar p n] fun x ↦ (padicFourierL2 p n f) (-x) := by
  rw [padicInvFourierL2_eq_neg_padicFourierL2]
  exact Lp.coeFn_compMeasurePreserving (padicFourierL2 p n f)
    (measurePreserving_neg_padicAddHaar p n)

/-- Almost-everywhere reflection formula for `padicFourierL2 ∘ padicFourierL2`. -/
theorem coeFn_padicFourierL2_padicFourierL2 (f : Lp ℂ 2 (padicAddHaar p n)) :
    (⇑(padicFourierL2 p n (padicFourierL2 p n f))) =ᵐ[padicAddHaar p n] fun x ↦ f (-x) := by
  rw [padicFourierL2_padicFourierL2_eq_neg]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_neg_padicAddHaar p n)

end PadicFourierL2

/-! ### Uniform Continuity and $L^1 \to L^\infty$ Bound -/

section L1UniformContinuity

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma prime_real_gt_one : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma prime_real_pos : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

/-- $L^1 \to L^\infty$ bound: $\|\mathcal{F}_p f(y)\| \le \|f\|_{L^1(\mathbb{Q}_p^n)}$ for
every $f \in L^1(\mathbb{Q}_p^n, \mu_p^n)$ and $y \in \mathbb{Q}_p^n$. -/
theorem norm_padicFourier_le {f : (Fin n → ℚ_[p]) → ℂ}
    (_hf : Integrable f (padicAddHaar p n)) (y : Fin n → ℚ_[p]) :
    ‖padicFourier p n f y‖ ≤ ∫ x, ‖f x‖ ∂(padicAddHaar p n) := by
  rw [padicFourier_def]
  have hunit :=
    (isSmoothUnitaryAddChar_iff.mp (isSmoothUnitaryAddChar_padicCanonicalAddChar p)).2.1
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, hunit, mul_one]

/-- $L^1 \to L^\infty$ bound for the inverse transform `padicInvFourier`. -/
theorem norm_padicInvFourier_le {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (x : Fin n → ℚ_[p]) :
    ‖padicInvFourier p n f x‖ ≤ ∫ y, ‖f y‖ ∂(padicAddHaar p n) := by
  rw [padicInvFourier_def]
  exact norm_padicFourier_le p n hf (-x)

/-- Riemann--Lebesgue uniform continuity: for every $f \in L^1(\mathbb{Q}_p^n, \mu_p^n)$,
$\mathcal{F}_p f \colon \mathbb{Q}_p^n \to \mathbb{C}$ is uniformly continuous. -/
theorem uniformContinuous_padicFourier {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) : UniformContinuous (padicFourier p n f) := by
  have hψ := isSmoothUnitaryAddChar_padicCanonicalAddChar p
  have hψ_cont : Continuous (padicCanonicalAddChar p) := (isSmoothUnitaryAddChar_iff.mp hψ).1
  have hψ_unit : ∀ t : ℚ_[p], ‖padicCanonicalAddChar p t‖ = 1 :=
    (isSmoothUnitaryAddChar_iff.mp hψ).2.1
  have hint_shift (y : Fin n → ℚ_[p]) :
      Integrable (fun x ↦ f x * padicCanonicalAddChar p (padicDot x y)) (padicAddHaar p n) := by
    refine hf.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact hf.aestronglyMeasurable.mul
        ((hψ_cont.comp (by simp_rw [padicDot_def]; fun_prop)).aestronglyMeasurable)
    · rw [norm_mul, hψ_unit, mul_one]
  let tail : ℕ → (Fin n → ℚ_[p]) → ℝ := fun R x ↦
    (padicBall p n (R : ℤ))ᶜ.indicator (fun z ↦ 2 * ‖f z‖) x
  have htail_lim : Tendsto (fun R : ℕ ↦ ∫ x, tail R x ∂(padicAddHaar p n)) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, integral_zero] using tendsto_integral_of_dominated_convergence
      (F := tail) (f := 0) (fun x ↦ 2 * ‖f x‖)
      (fun R ↦ (hf.norm.const_mul 2).aestronglyMeasurable.indicator
        (measurableSet_padicBall p n R).compl)
      (hf.norm.const_mul 2)
      (fun R ↦ Eventually.of_forall fun x ↦ by
        dsimp only [tail]
        by_cases hx : x ∈ (padicBall p n (R : ℤ))ᶜ
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hx, norm_zero]
          positivity)
      (Eventually.of_forall fun x ↦ by
        obtain ⟨R₀, hR₀⟩ := pow_unbounded_of_one_lt ‖x‖ (prime_real_gt_one p)
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ ?_)
        have hx_ball : x ∈ padicBall p n (R : ℤ) := by
          rw [mem_padicBall_iff, zpow_natCast]
          exact hR₀.le.trans (pow_le_pow_right₀ (prime_real_gt_one p).le hR)
        dsimp only [tail]
        exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx_ball) _).symm)
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := (htail_lim.eventually (gt_mem_nhds hε)).exists
  refine ⟨(p : ℝ) ^ (-(R : ℤ)), zpow_pos (prime_real_pos p) _, fun {y y'} hyy' ↦ ?_⟩
  have hdiff : dist (padicFourier p n f y) (padicFourier p n f y') ≤
      ∫ x, tail R x ∂(padicAddHaar p n) := by
    rw [dist_eq_norm, padicFourier_def, padicFourier_def,
      ← integral_sub (hint_shift y) (hint_shift y')]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hf.norm.const_mul 2).indicator (measurableSet_padicBall p n R).compl)
      (Eventually.of_forall fun x ↦ ?_))
    dsimp only [tail]
    by_cases hx : x ∈ padicBall p n (R : ℤ)
    · have hdot : ‖padicDot x (y - y')‖ ≤ 1 := by
        refine (norm_padicDot_le x (y - y')).trans ?_
        have hx' : ‖x‖ ≤ (p : ℝ) ^ (R : ℤ) := (mem_padicBall_iff p n).mp hx
        have hy' : ‖y - y'‖ ≤ (p : ℝ) ^ (-(R : ℤ)) := (dist_eq_norm y y' ▸ hyy').le
        calc ‖x‖ * ‖y - y'‖
            ≤ (p : ℝ) ^ (R : ℤ) * (p : ℝ) ^ (-(R : ℤ)) :=
              mul_le_mul hx' hy' (norm_nonneg _) (zpow_nonneg (prime_real_pos p).le _)
          _ = 1 := by
              rw [← zpow_add₀ (prime_real_pos p).ne', add_neg_cancel, zpow_zero]
      have hchar : padicCanonicalAddChar p (padicDot x y) =
          padicCanonicalAddChar p (padicDot x y') := by
        have hdot_eq : padicDot x y = padicDot x y' + padicDot x (y - y') := by
          rw [← padicDot_add_right, add_sub_cancel]
        rw [hdot_eq, AddChar.map_add_eq_mul,
          padicCanonicalAddChar_apply_of_norm_le_one p hdot, mul_one]
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), hchar, sub_self, norm_zero]
    · rw [Set.indicator_of_mem hx, ← mul_sub, norm_mul]
      calc ‖f x‖ * ‖padicCanonicalAddChar p (padicDot x y) -
              padicCanonicalAddChar p (padicDot x y')‖
          ≤ ‖f x‖ * (‖padicCanonicalAddChar p (padicDot x y)‖ +
              ‖padicCanonicalAddChar p (padicDot x y')‖) := by
            gcongr; exact norm_sub_le _ _
        _ = 2 * ‖f x‖ := by rw [hψ_unit, hψ_unit]; ring
  exact hdiff.trans_lt hR

/-- Uniform continuity of `padicInvFourier p n f` for every
$f \in L^1(\mathbb{Q}_p^n, \mu_p^n)$. -/
theorem uniformContinuous_padicInvFourier {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) : UniformContinuous (padicInvFourier p n f) :=
  (uniformContinuous_padicFourier p n hf).comp uniformContinuous_neg

end L1UniformContinuity

/-! ### $L^1 \cap L^2$ Agreement, Plancherel/Parseval, and Uniqueness -/

section L1CapL2Agreement

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma star_bruhat_mem_localSchwartz (u : BruhatTestFunction p n) :
    (fun y : Fin n → ℚ_[p] ↦ star (u y)) ∈ localSchwartz (Fin n → ℚ_[p]) := by
  rw [mem_localSchwartz_iff]
  exact ⟨u.isLocallyConstant.comp star, u.hasCompactSupport.comp_left (by simp)⟩

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma star_mul_ballIndicator_mem_localSchwartz (v : BruhatTestFunction p n) (N : ℕ) :
    (fun y : Fin n → ℚ_[p] ↦ star (v y) * bruhatBallIndicator p n N y) ∈
      localSchwartz (Fin n → ℚ_[p]) := by
  rw [mem_localSchwartz_iff]
  exact ⟨(v.isLocallyConstant.comp star).mul (bruhatBallIndicator p n N).isLocallyConstant,
    (bruhatBallIndicator p n N).hasCompactSupport.mul_left⟩

private lemma integral_padicFourierL2_mul_bruhat {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n))
    (u : BruhatTestFunction p n) :
    ∫ y, padicFourierL2 p n (hf₂.toLp f) y * u y ∂(padicAddHaar p n) =
      ∫ y, padicFourier p n f y * u y ∂(padicAddHaar p n) := by
  let v : BruhatTestFunction p n :=
    BruhatTestFunction.ofLocalSchwartz _ (star_bruhat_mem_localSchwartz p n u)
  have hstar_v (y : Fin n → ℚ_[p]) : star (v y) = u y := by
    simp [v]
  have h1 : ⟪bruhatToLp p n v, padicFourierL2 p n (hf₂.toLp f)⟫_ℂ =
      ∫ y, padicFourierL2 p n (hf₂.toLp f) y * u y ∂(padicAddHaar p n) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bruhatToLp p n v] with y hy
    rw [hy, RCLike.inner_apply, ← RCLike.star_def, hstar_v]
  have h2 : ⟪bruhatToLp p n v, padicFourierL2 p n (hf₂.toLp f)⟫_ℂ =
      ∫ x, f x * padicFourier p n u x ∂(padicAddHaar p n) := by
    have hinv : bruhatToLp p n v =
        padicFourierL2 p n (bruhatToLp p n ((bruhatFourierCLE p n).symm v)) := by
      rw [padicFourierL2_bruhatToLp, ContinuousLinearEquiv.apply_symm_apply]
    rw [hinv, inner_padicFourierL2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bruhatToLp p n ((bruhatFourierCLE p n).symm v),
      hf₂.coeFn_toLp] with x h1x h2x
    rw [h1x, h2x, RCLike.inner_apply, ← RCLike.star_def, bruhatFourierCLE_symm_apply]
    congr 1
    have hconj := congrArg star (padicInvFourier_eq_integral p n v x)
    rw [RCLike.star_def, ← integral_conj, ← RCLike.star_def] at hconj
    rw [hconj, padicFourier_def]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [star_mul', star_star, hstar_v, padicDot_comm x ξ]
  have h3 := congrArg (· u) (bruhatDistribFourier_regular p n hf)
  rw [bruhatDistribFourier_apply, regularBruhatDistrib_apply,
    regularBruhatDistrib_apply] at h3
  exact h1.symm.trans (h2.trans h3)

/-- On $L^1(\mathbb{Q}_p^n) \cap L^2(\mathbb{Q}_p^n)$, `padicFourierL2` agrees almost everywhere
with the Fourier integral `padicFourier`. -/
theorem coeFn_padicFourierL2_toLp {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n)) :
    (⇑(padicFourierL2 p n (hf₂.toLp f))) =ᵐ[padicAddHaar p n] padicFourier p n f := by
  let g : Lp ℂ 2 (padicAddHaar p n) := padicFourierL2 p n (hf₂.toLp f)
  let d : (Fin n → ℚ_[p]) → ℂ := fun y ↦ g y - padicFourier p n f y
  have hd_bruhat (u : BruhatTestFunction p n) :
      ∫ y, d y * u y ∂(padicAddHaar p n) = 0 := by
    have h1_int : Integrable (fun y ↦ g y * u y) (padicAddHaar p n) := by
      let u' : BruhatTestFunction p n :=
        BruhatTestFunction.ofLocalSchwartz _ (star_bruhat_mem_localSchwartz p n u)
      have hsub := L2.integrable_inner (𝕜 := ℂ) (bruhatToLp p n u') g
      refine hsub.congr ?_
      filter_upwards [coeFn_bruhatToLp p n u'] with y hy
      rw [hy, RCLike.inner_apply, ← RCLike.star_def]
      dsimp only [u']
      rw [BruhatTestFunction.ofLocalSchwartz_apply, star_star]
    have h2_int : Integrable (fun y ↦ padicFourier p n f y * u y) (padicAddHaar p n) :=
      LocallyIntegrable.integrable_mul_bruhat p n (locallyIntegrable_padicFourier p n hf) u
    have hsub_eq : (fun y ↦ d y * u y) = fun y ↦ g y * u y - padicFourier p n f y * u y := by
      ext y; dsimp only [d]; ring
    rw [hsub_eq, integral_sub h1_int h2_int,
      integral_padicFourierL2_mul_bruhat p n hf hf₂ u, sub_self]
  have hd_ball (N : ℕ) :
      (fun y ↦ d y * bruhatBallIndicator p n N y) =ᵐ[padicAddHaar p n] 0 := by
    let χ : BruhatTestFunction p n := bruhatBallIndicator p n N
    have hχ_norm (y : Fin n → ℚ_[p]) : ‖χ y‖ ≤ 1 := by
      rw [show χ = bruhatBallIndicator p n N from rfl, bruhatBallIndicator_apply]
      by_cases hy : y ∈ padicBall p n (N : ℤ)
      · rw [Set.indicator_of_mem hy, norm_one]
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact zero_le_one
    have hm1 : MemLp (fun y ↦ g y * χ y) 2 (padicAddHaar p n) := by
      refine (Lp.memLp g).of_le_mul (c := 1)
        ((Lp.aestronglyMeasurable g).mul χ.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [one_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hχ_norm y)
    have hm2 : MemLp (fun y ↦ padicFourier p n f y * χ y) 2 (padicAddHaar p n) := by
      refine χ.memLp.of_le_mul (c := ∫ x, ‖f x‖ ∂(padicAddHaar p n))
        ((continuous_padicFourier p n hf).aestronglyMeasurable.mul
          χ.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_padicFourier_le p n hf y) (norm_nonneg _)
    have hm_diff : MemLp (fun y ↦ d y * χ y) 2 (padicAddHaar p n) := by
      convert hm1.sub hm2 using 1
      ext y
      dsimp only [d, Pi.sub_apply]
      ring
    let D : Lp ℂ 2 (padicAddHaar p n) := hm_diff.toLp (fun y ↦ d y * χ y)
    have hD_orth (v : BruhatTestFunction p n) : ⟪bruhatToLp p n v, D⟫_ℂ = 0 := by
      rw [L2.inner_def]
      let u : BruhatTestFunction p n := BruhatTestFunction.ofLocalSchwartz _
        (star_mul_ballIndicator_mem_localSchwartz p n v N)
      have hcongr : (fun y ↦ ⟪bruhatToLp p n v y, D y⟫_ℂ) =ᵐ[padicAddHaar p n]
          fun y ↦ d y * u y := by
        filter_upwards [coeFn_bruhatToLp p n v, hm_diff.coeFn_toLp] with y hv hD
        rw [hv, hD, RCLike.inner_apply, ← RCLike.star_def]
        dsimp only [u, χ]
        rw [BruhatTestFunction.ofLocalSchwartz_apply]
        ring
      rw [integral_congr_ae hcongr]
      exact hd_bruhat u
    have hD_all : ∀ w : Lp ℂ 2 (padicAddHaar p n), ⟪w, D⟫_ℂ = 0 := fun w ↦ by
      refine (denseRange_bruhatToLp p n).induction_on w ?_ hD_orth
      exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hD_zero : D = 0 := inner_self_eq_zero.mp (hD_all D)
    filter_upwards [hm_diff.coeFn_toLp, Lp.coeFn_zero ℂ 2 (padicAddHaar p n)] with y h1 h2
    have hD_coe : (⇑D) y = (⇑(0 : Lp ℂ 2 (padicAddHaar p n))) y := by rw [hD_zero]
    change (⇑D) y = d y * χ y at h1
    rw [← h1, hD_coe, h2]
  have hae_all : ∀ᵐ y ∂(padicAddHaar p n), ∀ N : ℕ, d y * bruhatBallIndicator p n N y = 0 :=
    ae_all_iff.mpr hd_ball
  filter_upwards [hae_all] with y hy
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖y‖ (prime_real_gt_one p)
  have hy_ball : y ∈ padicBall p n (N : ℤ) := by
    rw [mem_padicBall_iff, zpow_natCast]
    exact hN.le
  have hind : bruhatBallIndicator p n N y = 1 := by
    rw [bruhatBallIndicator_apply, Set.indicator_of_mem hy_ball]
  have hyN := hy N
  rw [hind, mul_one] at hyN
  exact sub_eq_zero.mp hyN

/-- On $L^1(\mathbb{Q}_p^n) \cap L^2(\mathbb{Q}_p^n)$, `padicInvFourierL2` agrees almost
everywhere with the inverse Fourier integral `padicInvFourier`. -/
theorem coeFn_padicInvFourierL2_toLp {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n)) :
    (⇑(padicInvFourierL2 p n (hf₂.toLp f))) =ᵐ[padicAddHaar p n] padicInvFourier p n f := by
  have hneg := (measurePreserving_neg_padicAddHaar p n).quasiMeasurePreserving.ae_eq_comp
    (coeFn_padicFourierL2_toLp p n hf hf₂)
  filter_upwards [padicInvFourierL2_coeFn_neg p n (hf₂.toLp f), hneg] with x h1 h2
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, padicInvFourier_def]

/-- The Fourier integral of $f \in L^1(\mathbb{Q}_p^n) \cap L^2(\mathbb{Q}_p^n)$ belongs to
$L^2(\mathbb{Q}_p^n, \mu_p^n)$. -/
theorem memLp_padicFourier_two {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n)) :
    MemLp (padicFourier p n f) 2 (padicAddHaar p n) :=
  (Lp.memLp (padicFourierL2 p n (hf₂.toLp f))).ae_eq (coeFn_padicFourierL2_toLp p n hf hf₂)

/-- Plancherel $L^2$-seminorm equality on $L^1(\mathbb{Q}_p^n) \cap L^2(\mathbb{Q}_p^n)$. -/
theorem eLpNorm_padicFourier_two_eq {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n)) :
    eLpNorm (padicFourier p n f) 2 (padicAddHaar p n) = eLpNorm f 2 (padicAddHaar p n) := by
  rw [← eLpNorm_congr_ae (coeFn_padicFourierL2_toLp p n hf hf₂),
    ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, norm_padicFourierL2]

/-- Plancherel squared-$L^2$-norm identity on $L^1(\mathbb{Q}_p^n) \cap L^2(\mathbb{Q}_p^n)$. -/
theorem integral_norm_sq_padicFourier_eq {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n)) :
    ∫ y, ‖padicFourier p n f y‖ ^ 2 ∂(padicAddHaar p n) =
      ∫ x, ‖f x‖ ^ 2 ∂(padicAddHaar p n) := by
  have hsq :
      ⟪padicFourierL2 p n (hf₂.toLp f), padicFourierL2 p n (hf₂.toLp f)⟫_ℂ =
        ⟪hf₂.toLp f, hf₂.toLp f⟫_ℂ :=
    inner_padicFourierL2 p n (hf₂.toLp f) (hf₂.toLp f)
  rw [L2.inner_def, L2.inner_def] at hsq
  have hL : ∫ y, ⟪padicFourierL2 p n (hf₂.toLp f) y,
        padicFourierL2 p n (hf₂.toLp f) y⟫_ℂ ∂(padicAddHaar p n) =
      ((∫ y, ‖padicFourier p n f y‖ ^ 2 ∂(padicAddHaar p n) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_padicFourierL2_toLp p n hf hf₂] with y hy
    rw [hy, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hR : ∫ x, ⟪hf₂.toLp f x, hf₂.toLp f x⟫_ℂ ∂(padicAddHaar p n) =
      ((∫ x, ‖f x‖ ^ 2 ∂(padicAddHaar p n) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hL, hR] at hsq
  exact Complex.ofReal_injective hsq

/-- Parseval inner-product identity on $L^1(\mathbb{Q}_p^n) \cap L^2(\mathbb{Q}_p^n)$. -/
theorem integral_inner_padicFourier_eq {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n))
    (hg : Integrable g (padicAddHaar p n)) (hg₂ : MemLp g 2 (padicAddHaar p n)) :
    ∫ y, ⟪padicFourier p n f y, padicFourier p n g y⟫_ℂ ∂(padicAddHaar p n) =
      ∫ x, ⟪f x, g x⟫_ℂ ∂(padicAddHaar p n) := by
  have h := inner_padicFourierL2 p n (hf₂.toLp f) (hg₂.toLp g)
  rw [L2.inner_def, L2.inner_def] at h
  have hL : ∫ y, ⟪padicFourierL2 p n (hf₂.toLp f) y,
        padicFourierL2 p n (hg₂.toLp g) y⟫_ℂ ∂(padicAddHaar p n) =
      ∫ y, ⟪padicFourier p n f y, padicFourier p n g y⟫_ℂ ∂(padicAddHaar p n) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_padicFourierL2_toLp p n hf hf₂,
      coeFn_padicFourierL2_toLp p n hg hg₂] with y hyf hyg
    rw [hyf, hyg]
  have hR : ∫ x, ⟪hf₂.toLp f x, hg₂.toLp g x⟫_ℂ ∂(padicAddHaar p n) =
      ∫ x, ⟪f x, g x⟫_ℂ ∂(padicAddHaar p n) := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hxf hxg
    rw [hxf, hxg]
  rw [hL, hR] at h
  exact h

/-- Parseval product-conjugate integral identity on
$L^1(\mathbb{Q}_p^n) \cap L^2(\mathbb{Q}_p^n)$. -/
theorem integral_padicFourier_mul_conj_memLp {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n))
    (hg : Integrable g (padicAddHaar p n)) (hg₂ : MemLp g 2 (padicAddHaar p n)) :
    ∫ y, padicFourier p n f y * star (padicFourier p n g y) ∂(padicAddHaar p n) =
      ∫ x, f x * star (g x) ∂(padicAddHaar p n) := by
  have h := integral_inner_padicFourier_eq p n hg hg₂ hf hf₂
  simpa only [RCLike.inner_apply, ← RCLike.star_def] using h

/-- The inverse Fourier integral of $f \in L^1(\mathbb{Q}_p^n) \cap L^2(\mathbb{Q}_p^n)$ belongs
to $L^2(\mathbb{Q}_p^n, \mu_p^n)$. -/
theorem memLp_padicInvFourier_two {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n)) :
    MemLp (padicInvFourier p n f) 2 (padicAddHaar p n) :=
  (Lp.memLp (padicInvFourierL2 p n (hf₂.toLp f))).ae_eq
    (coeFn_padicInvFourierL2_toLp p n hf hf₂)

/-- Plancherel $L^2$-seminorm equality for `padicInvFourier` on
$L^1(\mathbb{Q}_p^n) \cap L^2(\mathbb{Q}_p^n)$. -/
theorem eLpNorm_padicInvFourier_two_eq {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : Integrable f (padicAddHaar p n)) (hf₂ : MemLp f 2 (padicAddHaar p n)) :
    eLpNorm (padicInvFourier p n f) 2 (padicAddHaar p n) = eLpNorm f 2 (padicAddHaar p n) := by
  rw [← eLpNorm_congr_ae (coeFn_padicInvFourierL2_toLp p n hf hf₂),
    ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, norm_padicInvFourierL2]

/-- Uniqueness of the $L^2$ linear isometry extending `bruhatFourierCLE` along `bruhatToLp`. -/
theorem existsUnique_linearIsometry_padicFourierL2 :
    ∃! T : Lp ℂ 2 (padicAddHaar p n) →ₗᵢ[ℂ] Lp ℂ 2 (padicAddHaar p n),
      ∀ φ : BruhatTestFunction p n,
        T (bruhatToLp p n φ) = bruhatToLp p n (bruhatFourierCLE p n φ) := by
  refine ⟨(padicFourierL2 p n).toLinearIsometry, fun φ ↦ padicFourierL2_bruhatToLp p n φ, ?_⟩
  intro T hT
  refine LinearIsometry.ext fun f ↦ ?_
  refine (denseRange_bruhatToLp p n).induction_on f ?_ fun φ ↦ ?_
  · exact isClosed_eq T.continuous (padicFourierL2 p n).continuous
  · exact (hT φ).trans (padicFourierL2_bruhatToLp p n φ).symm

end L1CapL2Agreement

/-! ### Concrete $2$-adic Non-Vacuity Witnesses -/

section PadicTwoWitnesses

/-- **Concrete $2$-adic witness ($L^2$ Fourier--Plancherel unit ball):** on $\mathbb{Q}_2^n$, the
unit-ball indicator $\chi_0 = \mathbf{1}_{\mathbb{Z}_2^n}$ has $L^2$-norm $1$ and is a nonzero
fixed vector of both `padicFourierL2` and `padicInvFourierL2`. -/
theorem padicFourierL2_unitBall_two_witness (n : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    let χ : Lp ℂ 2 (padicAddHaar 2 n) := bruhatToLp 2 n (bruhatUnitBallIndicator 2 n)
    χ ≠ 0 ∧ ‖χ‖ = 1 ∧ padicFourierL2 2 n χ = χ ∧ padicInvFourierL2 2 n χ = χ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  let χ₀ : BruhatTestFunction 2 n := bruhatUnitBallIndicator 2 n
  have hFχ₀ : bruhatFourierCLE 2 n χ₀ = χ₀ := by
    ext y
    rw [bruhatFourierCLE_apply]
    exact congrFun (padicFourier_indicator_unitBall_two n) y
  have hnorm_sq : ‖bruhatToLp 2 n χ₀‖ ^ 2 = 1 := by
    rw [norm_bruhatToLp_eq]
    have hind : (fun x : Fin n → ℚ_[2] ↦ ‖χ₀ x‖ ^ 2) =
        (padicBall 2 n 0).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      dsimp only [χ₀]
      rw [bruhatUnitBallIndicator_def, bruhatBallIndicator_apply]
      by_cases hx : x ∈ padicBall 2 n 0 <;> simp [hx]
    rw [hind, integral_indicator_const _ (measurableSet_padicBall 2 n 0), smul_eq_mul, mul_one,
      padicAddHaar_real_padicBall]
    norm_num
  have hnorm : ‖bruhatToLp 2 n χ₀‖ = 1 := by nlinarith [norm_nonneg (bruhatToLp 2 n χ₀)]
  have hne : bruhatToLp 2 n χ₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hF : padicFourierL2 2 n (bruhatToLp 2 n χ₀) = bruhatToLp 2 n χ₀ := by
    rw [padicFourierL2_bruhatToLp, hFχ₀]
  refine ⟨hne, hnorm, hF, ?_⟩
  conv_lhs => rw [← hF]
  exact padicInvFourierL2_padicFourierL2 2 n (bruhatToLp 2 n χ₀)

/-- **Concrete $2$-adic witness ($L^1 \to L^\infty$ bound and uniform continuity):** on
$\mathbb{Q}_2^n$, the unit-ball indicator $\chi_0 = \mathbf{1}_{\mathbb{Z}_2^n}$ is integrable
with uniformly continuous Fourier transform bounded by $1$ and attaining $1$ at $0$. -/
theorem uniformContinuous_padicFourier_unitBall_two_witness (n : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    UniformContinuous (padicFourier 2 n (bruhatUnitBallIndicator 2 n)) ∧
      (∀ y : Fin n → ℚ_[2], ‖padicFourier 2 n (bruhatUnitBallIndicator 2 n) y‖ ≤ 1) ∧
      padicFourier 2 n (bruhatUnitBallIndicator 2 n) 0 = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  have hint := (bruhatUnitBallIndicator 2 n).integrable
  refine ⟨uniformContinuous_padicFourier 2 n hint, fun y ↦ ?_, ?_⟩
  · refine (norm_padicFourier_le 2 n hint y).trans_eq ?_
    have hind : (fun x : Fin n → ℚ_[2] ↦ ‖bruhatUnitBallIndicator 2 n x‖) =
        (padicBall 2 n 0).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      rw [bruhatUnitBallIndicator_def, bruhatBallIndicator_apply]
      by_cases hx : x ∈ padicBall 2 n 0 <;> simp [hx]
    rw [hind, integral_indicator_const _ (measurableSet_padicBall 2 n 0), smul_eq_mul, mul_one,
      padicAddHaar_real_padicBall]
    norm_num
  · rw [padicFourier_zero, integral_bruhatUnitBallIndicator]

end PadicTwoWitnesses

end PadicAnalysis
