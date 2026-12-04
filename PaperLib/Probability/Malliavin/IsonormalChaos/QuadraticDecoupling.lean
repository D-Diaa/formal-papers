module

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Orthonormal Isonormal Laws, Degree-Two Wick Products, and Quadratic Chaos Decoupling

This module develops joint Gaussian laws along orthonormal families of an isonormal Gaussian
process, real and complex degree-two Wick products, and the Banach-space order-two Gaussian chaos
decoupling inequality of de la Peña and Giné under standard Lean axioms:

1. **Orthonormal joint laws, block independence, and finite-subspace synthesis**: along any finite
   orthonormal family `e : ι → H`, `ω ↦ (i ↦ W (e i) ω)` has law `γ^ι` and mutually independent
   coordinates; pairwise orthogonal finite block families yield mutually independent Gaussian block
   vectors; and any finite family `f : κ → H` expands pointwise along `stdOrthonormalBasis` of
   `Submodule.span ℝ (Set.range f)` of rank at most `Fintype.card κ`.
2. **Degree-two Wick products**: real and complex bilinear Wick products `wickProd` and
   `wickProdComplex`, centering, bilinearity, four-term real-imaginary expansion, and standard
   product-Gaussian evaluation `stdGaussianWick`.
3. **Banach-valued quadratic Gaussian chaos decoupling**: for universe-polymorphic normed spaces
   `E` (without completeness or separability hypotheses) and `1 ≤ p`, `homogeneousGaussianChaos2`
   is bounded in `Lᵖ` moment by `2 ^ p` and in `eLpNorm` by `2` times `decoupledGaussianChaos2`,
   paired with an asymptotic uncentered sharpness theorem.

## Main declarations

* `ProbabilityTheory.IsIsonormalProcess.hasLaw_orthonormal`,
  `ProbabilityTheory.IsIsonormalProcess.iIndepFun_orthonormal`,
  `ProbabilityTheory.IsIsonormalProcess.hasLaw_sigma_orthonormal`,
  `ProbabilityTheory.IsIsonormalProcess.hasLaw_block_orthonormal`,
  `ProbabilityTheory.IsIsonormalProcess.iIndepFun_block_orthonormal`,
  `ProbabilityTheory.finrank_span_range_le_card`,
  `ProbabilityTheory.orthonormal_stdOrthonormalBasis_span_range`,
  `ProbabilityTheory.linearMap_apply_eq_sum_stdOrthonormalBasis_span_range`,
  `ProbabilityTheory.sum_inner_stdOrthonormalBasis_span_range_sq`,
  `ProbabilityTheory.IsIsonormalProcess.exists_fin_orthonormal_synthesis`.
* `ProbabilityTheory.wickProd`, `ProbabilityTheory.wickProdComplex`,
  `ProbabilityTheory.wickProdComplex_eq_real_imag`,
  `ProbabilityTheory.wickProdComplex_eq_real_imag_of_memLp_two`,
  `ProbabilityTheory.stdGaussianWick`, `ProbabilityTheory.wickProd_eval_pi_gaussianReal`.
* `ProbabilityTheory.homogeneousGaussianChaos2`, `ProbabilityTheory.decoupledGaussianChaos2`,
  `ProbabilityTheory.gaussianChaosRot`, `ProbabilityTheory.measurePreserving_gaussianChaosRot`,
  `ProbabilityTheory.integral_norm_rpow_homogeneousGaussianChaos2_le`,
  `ProbabilityTheory.eLpNorm_homogeneousGaussianChaos2_le`,
  `ProbabilityTheory.not_exists_uncentered_gaussianChaos2_moment_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Orthonormal Joint Gaussian Law, Block Independence, and Subspace Synthesis -/

section OrthonormalLaw

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma orthonormal_sigma_uncurry {S : Type*} {κ : S → Type*} {e : (s : S) → κ s → H}
    (ho : ∀ s, Orthonormal ℝ (e s))
    (horth : ∀ ⦃s₁ s₂ : S⦄, s₁ ≠ s₂ → ∀ (μ₁ : κ s₁) (μ₂ : κ s₂), ⟪e s₁ μ₁, e s₂ μ₂⟫ = 0) :
    Orthonormal ℝ (fun p : (s : S) × κ s ↦ e p.1 p.2) := by
  refine ⟨fun p ↦ (ho p.1).norm_eq_one p.2, fun ⟨s₁, μ₁⟩ ⟨s₂, μ₂⟩ hpq ↦ ?_⟩
  by_cases hs : s₁ = s₂
  · subst hs; exact (ho s₁).inner_eq_zero fun hμ ↦ hpq (congrArg (Sigma.mk s₁) hμ)
  · exact horth hs μ₁ μ₂

namespace IsIsonormalProcess

variable {Ω : Type*} [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

/-- Coordinatewise evaluation of an isonormal Gaussian process along any indexed family is product
measurable. -/
theorem measurable_pi {ι : Type*} (hW : IsIsonormalProcess W P) (f : ι → H) :
    Measurable (fun ω (i : ι) ↦ W (f i) ω) :=
  measurable_pi_iff.mpr fun i ↦ hW.measurable (f i)

/-- **Orthonormal joint Gaussian law**: along any finite orthonormal family `e : ι → H`, the
observable vector `ω ↦ (i ↦ W (e i) ω)` has product standard Gaussian law `γ^ι`. -/
theorem hasLaw_orthonormal {ι : Type*} [Fintype ι] (hW : IsIsonormalProcess W P) {e : ι → H}
    (he : Orthonormal ℝ e) :
    HasLaw (fun ω (i : ι) ↦ W (e i) ω) γ[ι] P := by
  have := hW.isProbabilityMeasure
  have hmeas : Measurable (fun ω (i : ι) ↦ W (e i) ω) := hW.measurable_pi e
  refine ⟨hmeas.aemeasurable, ?_⟩
  let Φ : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ W (e i) ω)
  have hΦ_meas : Measurable Φ := (WithLp.measurable_toLp 2 _).comp hmeas
  have hΦ_std : P.map Φ = stdGaussian (EuclideanSpace ℝ ι) := by
    apply Measure.ext_of_charFun; ext t
    rw [charFun_apply, integral_map hΦ_meas.aemeasurable (by fun_prop), charFun_stdGaussian]
    have hinner : ∀ ω : Ω, ⟪Φ ω, t⟫ = W (∑ i : ι, t i • e i) ω := fun ω ↦ by
      rw [map_sum, PiLp.inner_apply]
      simp only [Φ, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
    have hexp_eq : (fun ω : Ω ↦ Complex.exp (↑⟪Φ ω, t⟫ * Complex.I)) =
        fun ω : Ω ↦ Complex.exp (↑(W (∑ i : ι, t i • e i) ω) * Complex.I) :=
      funext fun ω ↦ by rw [hinner ω]
    have hcf : ∫ ω, Complex.exp (↑(W (∑ i : ι, t i • e i) ω) * Complex.I) ∂P =
        charFun (P.map (W (∑ i : ι, t i • e i))) 1 := by
      rw [charFun_apply_real, integral_map (hW.measurable _).aemeasurable (by fun_prop)]; simp
    have hnorm : ‖∑ i : ι, t i • e i‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, he.inner_sum t t Finset.univ, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [sq]
    rw [hexp_eq, hcf, (hW.hasLaw (∑ i : ι, t i • e i)).map_eq, charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
      Complex.ofReal_one, mul_one, one_pow, zero_sub]
    rw [← Complex.ofReal_pow, hnorm, Complex.ofReal_pow]; ring
  calc P.map (fun ω (i : ι) ↦ W (e i) ω)
      = (P.map Φ).map WithLp.ofLp := by
        rw [Measure.map_map (WithLp.measurable_ofLp 2 _) hΦ_meas]; rfl
    _ = (γ[ι].map (WithLp.toLp 2)).map WithLp.ofLp := by rw [hΦ_std, map_pi_eq_stdGaussian]
    _ = γ[ι] := by
        rw [Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
        exact Measure.map_id

/-- **Orthonormal independence**: observables of an isonormal Gaussian process along any finite
orthonormal family are mutually independent. -/
theorem iIndepFun_orthonormal {ι : Type*} [Finite ι] (hW : IsIsonormalProcess W P) {e : ι → H}
    (he : Orthonormal ℝ e) :
    iIndepFun (fun (i : ι) ω ↦ W (e i) ω) P := by
  cases nonempty_fintype ι
  have := hW.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hW.measurable (e i)).aemeasurable,
    (hW.hasLaw_orthonormal he).map_eq]
  apply congrArg Measure.pi; funext i
  have h1 : ‖e i‖₊ ^ 2 = (1 : ℝ≥0) := by simp [he.nnNorm_eq_one i]
  simpa [h1] using (hW.hasLaw (e i)).map_eq.symm

/-- Flattened `Sigma`-indexed joint standard Gaussian law across pairwise orthogonal finite
orthonormal families. -/
theorem hasLaw_sigma_orthonormal {S : Type*} [Fintype S] {κ : S → Type*} [∀ s, Fintype (κ s)]
    (hW : IsIsonormalProcess W P) {e : (s : S) → κ s → H} (ho : ∀ s, Orthonormal ℝ (e s))
    (horth : ∀ ⦃s₁ s₂ : S⦄, s₁ ≠ s₂ → ∀ (μ₁ : κ s₁) (μ₂ : κ s₂), ⟪e s₁ μ₁, e s₂ μ₂⟫ = 0) :
    HasLaw (fun ω (p : (s : S) × κ s) ↦ W (e p.1 p.2) ω) γ[(s : S) × κ s] P :=
  hW.hasLaw_orthonormal (orthonormal_sigma_uncurry ho horth)

/-- Joint product Gaussian law of block observables `ω ↦ (s ↦ μ ↦ W (e s μ) ω)` across pairwise
orthogonal finite orthonormal families. -/
theorem hasLaw_block_orthonormal {S : Type*} [Fintype S] {κ : S → Type*} [∀ s, Fintype (κ s)]
    (hW : IsIsonormalProcess W P) {e : (s : S) → κ s → H} (ho : ∀ s, Orthonormal ℝ (e s))
    (horth : ∀ ⦃s₁ s₂ : S⦄, s₁ ≠ s₂ → ∀ (μ₁ : κ s₁) (μ₂ : κ s₂), ⟪e s₁ μ₁, e s₂ μ₂⟫ = 0) :
    HasLaw (fun ω (s : S) (μ : κ s) ↦ W (e s μ) ω) (Measure.pi fun s : S ↦ γ[κ s]) P := by
  have hflat := hW.hasLaw_sigma_orthonormal ho horth
  have hcurry := TauCeti.measurePreserving_piCurry (X := fun (s : S) (_ : κ s) ↦ ℝ)
    (fun (s : S) (_ : κ s) ↦ (gaussianReal 0 1 : Measure ℝ))
  refine ⟨(measurable_pi_iff.mpr fun s ↦ hW.measurable_pi (e s)).aemeasurable, ?_⟩
  have hcomp : (fun ω (s : S) (μ : κ s) ↦ W (e s μ) ω) =
      (MeasurableEquiv.piCurry (fun (s : S) (_ : κ s) ↦ ℝ)) ∘
        fun ω (p : (s : S) × κ s) ↦ W (e p.1 p.2) ω := rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.piCurry _).measurable
    (hW.measurable_pi fun p : (s : S) × κ s ↦ e p.1 p.2), hflat.map_eq]
  exact hcurry.map_eq

/-- **Mutual block independence**: vector-valued observables `ω ↦ (μ ↦ W (e s μ) ω)` across
pairwise orthogonal finite orthonormal families are mutually independent under `P`. -/
theorem iIndepFun_block_orthonormal {S : Type*} [Finite S] {κ : S → Type*} [∀ s, Finite (κ s)]
    (hW : IsIsonormalProcess W P) {e : (s : S) → κ s → H} (ho : ∀ s, Orthonormal ℝ (e s))
    (horth : ∀ ⦃s₁ s₂ : S⦄, s₁ ≠ s₂ → ∀ (μ₁ : κ s₁) (μ₂ : κ s₂), ⟪e s₁ μ₁, e s₂ μ₂⟫ = 0) :
    iIndepFun (fun (s : S) ω (μ : κ s) ↦ W (e s μ) ω) P := by
  cases nonempty_fintype S
  have _ : ∀ s, Fintype (κ s) := fun s ↦ Fintype.ofFinite (κ s)
  have := hW.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map fun s ↦ (hW.measurable_pi (e s)).aemeasurable,
    (hW.hasLaw_block_orthonormal ho horth).map_eq]
  apply congrArg Measure.pi; funext s
  exact (hW.hasLaw_orthonormal (ho s)).map_eq.symm

end IsIsonormalProcess

/-- The dimension of `Submodule.span ℝ (Set.range f)` for a finite family `f : κ → H` is at most
`Fintype.card κ`. -/
theorem finrank_span_range_le_card {κ : Type*} [Fintype κ] (f : κ → H) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ Fintype.card κ := by
  classical
  exact (finrank_span_le_card (R := ℝ) (Set.range f)).trans
    ((Set.toFinset_range f ▸ Finset.card_image_le).trans (by simp))

/-- Coercing `stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f))` into `H` yields an
orthonormal family in `H`. -/
theorem orthonormal_stdOrthonormalBasis_span_range {κ : Type*} [Finite κ] (f : κ → H) :
    let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    Orthonormal ℝ (fun μ : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range f))) ↦
      (stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f)) μ : H)) := by
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  exact ((Submodule.span ℝ (Set.range f)).subtypeₗᵢ.orthonormal_comp_iff).mpr
    (stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f))).orthonormal

private lemma eq_sum_stdOrthonormalBasis_span_range {κ : Type*} [Finite κ] (f : κ → H) (k : κ) :
    let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    f k = ∑ μ : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range f))),
      ⟪(stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f)) μ : H), f k⟫ •
        (stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f)) μ : H) := by
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let V := Submodule.span ℝ (Set.range f)
  let b := stdOrthonormalBasis ℝ V
  let v : V := ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hsum := congrArg V.subtype (b.sum_repr' v).symm
  simpa only [map_sum, LinearMap.map_smul, Submodule.coe_subtype, Submodule.coe_inner] using hsum

/-- **Pointwise finite-subspace coordinate synthesis**: for any linear map `W : H →ₗ[ℝ] (Ω → ℝ)`
and finite family `f : κ → H`, every `W (f k) ω` expands pointwise along `stdOrthonormalBasis` of
`Submodule.span ℝ (Set.range f)`. -/
theorem linearMap_apply_eq_sum_stdOrthonormalBasis_span_range {Ω κ : Type*} [Finite κ]
    (W : H →ₗ[ℝ] (Ω → ℝ)) (f : κ → H) (k : κ) (ω : Ω) :
    let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    W (f k) ω =
      ∑ μ : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range f))),
        ⟪(stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f)) μ : H), f k⟫ *
          W (stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f)) μ : H) ω := by
  dsimp only
  conv_lhs => rw [eq_sum_stdOrthonormalBasis_span_range f k]
  rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

/-- Parseval norm identity along `stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f))` for every
member `f k` of a finite family `f : κ → H`. -/
theorem sum_inner_stdOrthonormalBasis_span_range_sq {κ : Type*} [Finite κ] (f : κ → H) (k : κ) :
    let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    ∑ μ : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range f))),
      ⟪(stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f)) μ : H), f k⟫ ^ 2 =
      ‖f k‖ ^ 2 := by
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let e := fun μ ↦ (stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f)) μ : H)
  have horth : Orthonormal ℝ e := orthonormal_stdOrthonormalBasis_span_range f
  have hv : f k = ∑ μ, ⟪e μ, f k⟫ • e μ := eq_sum_stdOrthonormalBasis_span_range f k
  calc ∑ μ, ⟪e μ, f k⟫ ^ 2
      = ⟪∑ μ, ⟪e μ, f k⟫ • e μ, ∑ μ, ⟪e μ, f k⟫ • e μ⟫ := by
        rw [horth.inner_sum (fun μ ↦ ⟪e μ, f k⟫) (fun μ ↦ ⟪e μ, f k⟫) Finset.univ]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_; simp [sq]
    _ = ‖f k‖ ^ 2 := by rw [← hv]; exact real_inner_self_eq_norm_sq (f k)

/-- Packaged finite-dimensional orthonormal Gaussian coordinate synthesis for any finite family
`f : κ → H` under an isonormal Gaussian process `W`. -/
theorem IsIsonormalProcess.exists_fin_orthonormal_synthesis {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P) (f : κ → H) :
    ∃ (r : ℕ) (_ : r ≤ Fintype.card κ) (e : Fin r → H),
      Orthonormal ℝ e ∧
      HasLaw (fun ω (μ : Fin r) ↦ W (e μ) ω) γ[Fin r] P ∧
      (∀ (k : κ) (ω : Ω), W (f k) ω = ∑ μ : Fin r, ⟪e μ, f k⟫ * W (e μ) ω) ∧
      (∀ k : κ, ∑ μ : Fin r, ⟪e μ, f k⟫ ^ 2 = ‖f k‖ ^ 2) := by
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let r := Module.finrank ℝ (Submodule.span ℝ (Set.range f))
  let e : Fin r → H := fun μ ↦ (stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range f)) μ : H)
  have he : Orthonormal ℝ e := orthonormal_stdOrthonormalBasis_span_range f
  exact ⟨r, finrank_span_range_le_card f, e, he, hW.hasLaw_orthonormal he,
    linearMap_apply_eq_sum_stdOrthonormalBasis_span_range W f,
    sum_inner_stdOrthonormalBasis_span_range_sq f⟩

end OrthonormalLaw

/-! ### 2. Degree-Two Real, Complex, and Standard Gaussian Wick Products -/

section WickProduct

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real centered product `wickProd P X Y ω = X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P`, which coincides
with the degree-two **Wick product** `:X Y:` when `X` and `Y` are centered observables. -/
def wickProd (P : Measure Ω) (X Y : Ω → ℝ) (ω : Ω) : ℝ :=
  X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P

lemma wickProd_def (P : Measure Ω) (X Y : Ω → ℝ) :
    wickProd P X Y = fun ω ↦ X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P := by rfl

@[simp, grind =]
lemma wickProd_apply (P : Measure Ω) (X Y : Ω → ℝ) (ω : Ω) :
    wickProd P X Y ω = X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P := by rfl

/-- Symmetry of the real degree-two Wick product. -/
theorem wickProd_comm (P : Measure Ω) (X Y : Ω → ℝ) :
    wickProd P X Y = wickProd P Y X := by ext ω; simp [wickProd, mul_comm]

/-- Measurability of `wickProd P X Y` from measurability of `X` and `Y`. -/
theorem Measurable.wickProd {P : Measure Ω} {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) : Measurable (ProbabilityTheory.wickProd P X Y) :=
  (hX.mul hY).sub measurable_const

/-- Integrability of `wickProd P X Y` on a finite measure space when `X * Y` is integrable. -/
theorem Integrable.wickProd {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hXY : Integrable (X * Y) P) : Integrable (ProbabilityTheory.wickProd P X Y) P :=
  hXY.sub (integrable_const _)

/-- **Centering of the real Wick product**: under a probability measure `P`, if `X * Y` is
`P`-integrable then `∫ ω, wickProd P X Y ω ∂P = 0`. -/
theorem integral_wickProd {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : Integrable (X * Y) P) : ∫ ω, wickProd P X Y ω ∂P = 0 := by
  change ∫ ω, ((X * Y) ω - ∫ ω', (X * Y) ω' ∂P) ∂P = 0
  rw [integral_sub hXY (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Left additivity of `wickProd`. -/
theorem wickProd_add_left {P : Measure Ω} {X₁ X₂ Y : Ω → ℝ} (h₁ : Integrable (X₁ * Y) P)
    (h₂ : Integrable (X₂ * Y) P) :
    wickProd P (X₁ + X₂) Y = wickProd P X₁ Y + wickProd P X₂ Y := by
  ext ω
  have hmul : (fun ω' ↦ (X₁ + X₂) ω' * Y ω') = fun ω' ↦ (X₁ * Y) ω' + (X₂ * Y) ω' := by
    ext ω'; simp [add_mul]
  rw [Pi.add_apply, wickProd_apply, wickProd_apply, wickProd_apply, hmul, integral_add h₁ h₂]
  simp only [Pi.add_apply, Pi.mul_apply]; ring

/-- Right additivity of `wickProd`. -/
theorem wickProd_add_right {P : Measure Ω} {X Y₁ Y₂ : Ω → ℝ} (h₁ : Integrable (X * Y₁) P)
    (h₂ : Integrable (X * Y₂) P) :
    wickProd P X (Y₁ + Y₂) = wickProd P X Y₁ + wickProd P X Y₂ := by
  rw [wickProd_comm P X (Y₁ + Y₂), wickProd_comm P X Y₁, wickProd_comm P X Y₂]
  exact wickProd_add_left (by simpa [mul_comm] using h₁) (by simpa [mul_comm] using h₂)

/-- Left subtraction linearity of `wickProd`. -/
theorem wickProd_sub_left {P : Measure Ω} {X₁ X₂ Y : Ω → ℝ} (h₁ : Integrable (X₁ * Y) P)
    (h₂ : Integrable (X₂ * Y) P) :
    wickProd P (X₁ - X₂) Y = wickProd P X₁ Y - wickProd P X₂ Y := by
  ext ω
  have hmul : (fun ω' ↦ (X₁ - X₂) ω' * Y ω') = fun ω' ↦ (X₁ * Y) ω' - (X₂ * Y) ω' := by
    ext ω'; simp [sub_mul]
  rw [Pi.sub_apply, wickProd_apply, wickProd_apply, wickProd_apply, hmul, integral_sub h₁ h₂]
  simp only [Pi.sub_apply, Pi.mul_apply]; ring

/-- Right subtraction linearity of `wickProd`. -/
theorem wickProd_sub_right {P : Measure Ω} {X Y₁ Y₂ : Ω → ℝ} (h₁ : Integrable (X * Y₁) P)
    (h₂ : Integrable (X * Y₂) P) :
    wickProd P X (Y₁ - Y₂) = wickProd P X Y₁ - wickProd P X Y₂ := by
  rw [wickProd_comm P X (Y₁ - Y₂), wickProd_comm P X Y₁, wickProd_comm P X Y₂]
  exact wickProd_sub_left (by simpa [mul_comm] using h₁) (by simpa [mul_comm] using h₂)

/-- Left scalar homogeneity of `wickProd`. -/
theorem wickProd_smul_left (P : Measure Ω) (c : ℝ) (X Y : Ω → ℝ) :
    wickProd P (c • X) Y = c • wickProd P X Y := by
  ext ω; simp only [wickProd_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring

/-- Right scalar homogeneity of `wickProd`. -/
theorem wickProd_smul_right (P : Measure Ω) (c : ℝ) (X Y : Ω → ℝ) :
    wickProd P X (c • Y) = c • wickProd P X Y := by
  rw [wickProd_comm P X (c • Y), wickProd_smul_left, wickProd_comm]

/-- For an isonormal Gaussian process `W`, `wickProd P (W h₁) (W h₂)` subtracts `⟪h₁, h₂⟫`. -/
theorem IsIsonormalProcess.wickProd_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P) (h₁ h₂ : H) (ω : Ω) :
    wickProd P (W h₁) (W h₂) ω = W h₁ ω * W h₂ ω - ⟪h₁, h₂⟫ := by
  rw [wickProd_apply, hW.integral_mul h₁ h₂]

/-- Complex bilinear centered product `wickProdComplex P X Y ω = X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P`,
which coincides with the degree-two **Wick product** `:X Y:` for centered observables `X, Y`. -/
def wickProdComplex (P : Measure Ω) (X Y : Ω → ℂ) (ω : Ω) : ℂ :=
  X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P

lemma wickProdComplex_def (P : Measure Ω) (X Y : Ω → ℂ) :
    wickProdComplex P X Y = fun ω ↦ X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P := by rfl

@[simp, grind =]
lemma wickProdComplex_apply (P : Measure Ω) (X Y : Ω → ℂ) (ω : Ω) :
    wickProdComplex P X Y ω = X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P := by rfl

/-- Symmetry of the complex bilinear degree-two Wick product. -/
theorem wickProdComplex_comm (P : Measure Ω) (X Y : Ω → ℂ) :
    wickProdComplex P X Y = wickProdComplex P Y X := by ext ω; simp [wickProdComplex, mul_comm]

/-- Measurability of `wickProdComplex P X Y` from measurability of `X` and `Y`. -/
theorem Measurable.wickProdComplex {P : Measure Ω} {X Y : Ω → ℂ} (hX : Measurable X)
    (hY : Measurable Y) : Measurable (ProbabilityTheory.wickProdComplex P X Y) :=
  (hX.mul hY).sub measurable_const

/-- Integrability of `wickProdComplex P X Y` on a finite measure space when `X * Y` is
integrable. -/
theorem Integrable.wickProdComplex {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℂ}
    (hXY : Integrable (X * Y) P) : Integrable (ProbabilityTheory.wickProdComplex P X Y) P :=
  hXY.sub (integrable_const _)

/-- **Centering of the complex Wick product**: under a probability measure `P`, if `X * Y` is
`P`-integrable then `∫ ω, wickProdComplex P X Y ω ∂P = 0`. -/
theorem integral_wickProdComplex {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ}
    (hXY : Integrable (X * Y) P) : ∫ ω, wickProdComplex P X Y ω ∂P = 0 := by
  change ∫ ω, ((X * Y) ω - ∫ ω', (X * Y) ω' ∂P) ∂P = 0
  rw [integral_sub hXY (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Left additivity of `wickProdComplex`. -/
theorem wickProdComplex_add_left {P : Measure Ω} {X₁ X₂ Y : Ω → ℂ} (h₁ : Integrable (X₁ * Y) P)
    (h₂ : Integrable (X₂ * Y) P) :
    wickProdComplex P (X₁ + X₂) Y = wickProdComplex P X₁ Y + wickProdComplex P X₂ Y := by
  ext ω
  have hmul : (fun ω' ↦ (X₁ + X₂) ω' * Y ω') = fun ω' ↦ (X₁ * Y) ω' + (X₂ * Y) ω' := by
    ext ω'; simp [add_mul]
  rw [Pi.add_apply, wickProdComplex_apply, wickProdComplex_apply, wickProdComplex_apply, hmul,
    integral_add h₁ h₂]
  simp only [Pi.add_apply, Pi.mul_apply]; ring

/-- Right additivity of `wickProdComplex`. -/
theorem wickProdComplex_add_right {P : Measure Ω} {X Y₁ Y₂ : Ω → ℂ} (h₁ : Integrable (X * Y₁) P)
    (h₂ : Integrable (X * Y₂) P) :
    wickProdComplex P X (Y₁ + Y₂) = wickProdComplex P X Y₁ + wickProdComplex P X Y₂ := by
  rw [wickProdComplex_comm P X (Y₁ + Y₂), wickProdComplex_comm P X Y₁, wickProdComplex_comm P X Y₂]
  exact wickProdComplex_add_left (by simpa [mul_comm] using h₁) (by simpa [mul_comm] using h₂)

/-- Left subtraction linearity of `wickProdComplex`. -/
theorem wickProdComplex_sub_left {P : Measure Ω} {X₁ X₂ Y : Ω → ℂ} (h₁ : Integrable (X₁ * Y) P)
    (h₂ : Integrable (X₂ * Y) P) :
    wickProdComplex P (X₁ - X₂) Y = wickProdComplex P X₁ Y - wickProdComplex P X₂ Y := by
  ext ω
  have hmul : (fun ω' ↦ (X₁ - X₂) ω' * Y ω') = fun ω' ↦ (X₁ * Y) ω' - (X₂ * Y) ω' := by
    ext ω'; simp [sub_mul]
  rw [Pi.sub_apply, wickProdComplex_apply, wickProdComplex_apply, wickProdComplex_apply, hmul,
    integral_sub h₁ h₂]
  simp only [Pi.sub_apply, Pi.mul_apply]; ring

/-- Right subtraction linearity of `wickProdComplex`. -/
theorem wickProdComplex_sub_right {P : Measure Ω} {X Y₁ Y₂ : Ω → ℂ} (h₁ : Integrable (X * Y₁) P)
    (h₂ : Integrable (X * Y₂) P) :
    wickProdComplex P X (Y₁ - Y₂) = wickProdComplex P X Y₁ - wickProdComplex P X Y₂ := by
  rw [wickProdComplex_comm P X (Y₁ - Y₂), wickProdComplex_comm P X Y₁, wickProdComplex_comm P X Y₂]
  exact wickProdComplex_sub_left (by simpa [mul_comm] using h₁) (by simpa [mul_comm] using h₂)

/-- Left complex scalar homogeneity of `wickProdComplex`. -/
theorem wickProdComplex_smul_left (P : Measure Ω) (c : ℂ) (X Y : Ω → ℂ) :
    wickProdComplex P (c • X) Y = c • wickProdComplex P X Y := by
  ext ω
  simp only [wickProdComplex_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring

/-- Right complex scalar homogeneity of `wickProdComplex`. -/
theorem wickProdComplex_smul_right (P : Measure Ω) (c : ℂ) (X Y : Ω → ℂ) :
    wickProdComplex P X (c • Y) = c • wickProdComplex P X Y := by
  rw [wickProdComplex_comm P X (c • Y), wickProdComplex_smul_left, wickProdComplex_comm]

/-- **Real-imaginary expansion of `wickProdComplex`**: when the four real component products are
`P`-integrable, `wickProdComplex P X Y` decomposes into four real `wickProd` terms. -/
theorem wickProdComplex_eq_real_imag {P : Measure Ω} {X Y : Ω → ℂ}
    (hrr : Integrable (fun ω ↦ (X ω).re * (Y ω).re) P)
    (hii : Integrable (fun ω ↦ (X ω).im * (Y ω).im) P)
    (hri : Integrable (fun ω ↦ (X ω).re * (Y ω).im) P)
    (hir : Integrable (fun ω ↦ (X ω).im * (Y ω).re) P) (ω : Ω) :
    wickProdComplex P X Y ω =
      ((wickProd P (fun ω' ↦ (X ω').re) (fun ω' ↦ (Y ω').re) ω -
          wickProd P (fun ω' ↦ (X ω').im) (fun ω' ↦ (Y ω').im) ω : ℝ) : ℂ) +
        ((wickProd P (fun ω' ↦ (X ω').re) (fun ω' ↦ (Y ω').im) ω +
            wickProd P (fun ω' ↦ (X ω').im) (fun ω' ↦ (Y ω').re) ω : ℝ) : ℂ) * Complex.I := by
  have hXY_eq : (fun ω' ↦ X ω' * Y ω') =
      fun ω' ↦ (((X ω').re * (Y ω').re - (X ω').im * (Y ω').im : ℝ) : ℂ) +
        (((X ω').re * (Y ω').im + (X ω').im * (Y ω').re : ℝ) : ℂ) * Complex.I := by
    ext ω'; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hre_int : Integrable (fun ω' ↦ (((X ω').re * (Y ω').re -
      (X ω').im * (Y ω').im : ℝ) : ℂ)) P := Complex.ofRealCLM.integrable_comp (hrr.sub hii)
  have him_int : Integrable (fun ω' ↦ (((X ω').re * (Y ω').im +
      (X ω').im * (Y ω').re : ℝ) : ℂ) * Complex.I) P :=
    (Complex.ofRealCLM.integrable_comp (hri.add hir)).mul_const Complex.I
  rw [wickProdComplex_apply, hXY_eq, integral_add hre_int him_int, integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, integral_sub hrr hii, integral_add hri hir]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, wickProd_apply] <;> ring

/-- Convenience `L²` form of `wickProdComplex_eq_real_imag`: if `X, Y ∈ L²(P)`, `wickProdComplex`
expands into four real `wickProd` terms. -/
theorem wickProdComplex_eq_real_imag_of_memLp_two {P : Measure Ω} {X Y : Ω → ℂ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (ω : Ω) :
    wickProdComplex P X Y ω =
      ((wickProd P (fun ω' ↦ (X ω').re) (fun ω' ↦ (Y ω').re) ω -
          wickProd P (fun ω' ↦ (X ω').im) (fun ω' ↦ (Y ω').im) ω : ℝ) : ℂ) +
        ((wickProd P (fun ω' ↦ (X ω').re) (fun ω' ↦ (Y ω').im) ω +
            wickProd P (fun ω' ↦ (X ω').im) (fun ω' ↦ (Y ω').re) ω : ℝ) : ℂ) * Complex.I :=
  wickProdComplex_eq_real_imag ((Complex.reCLM.comp_memLp' hX).integrable_mul
    (Complex.reCLM.comp_memLp' hY)) ((Complex.imCLM.comp_memLp' hX).integrable_mul
    (Complex.imCLM.comp_memLp' hY)) ((Complex.reCLM.comp_memLp' hX).integrable_mul
    (Complex.imCLM.comp_memLp' hY)) ((Complex.imCLM.comp_memLp' hX).integrable_mul
    (Complex.reCLM.comp_memLp' hY)) ω

/-- Coordinate degree-two **standard Gaussian Wick monomial**
`stdGaussianWick ι g a b = g a * g b - δ_{a, b}` on `ι → ℝ`. -/
def stdGaussianWick (ι : Type*) [DecidableEq ι] (g : ι → ℝ) (a b : ι) : ℝ :=
  g a * g b - if a = b then 1 else 0

lemma stdGaussianWick_def (ι : Type*) [DecidableEq ι] (g : ι → ℝ) (a b : ι) :
    stdGaussianWick ι g a b = g a * g b - if a = b then 1 else 0 := by rfl

@[simp, grind =]
lemma stdGaussianWick_apply (ι : Type*) [DecidableEq ι] (g : ι → ℝ) (a b : ι) :
    stdGaussianWick ι g a b = g a * g b - if a = b then 1 else 0 := by rfl

/-- Symmetry `stdGaussianWick ι g a b = stdGaussianWick ι g b a`. -/
theorem stdGaussianWick_comm (ι : Type*) [DecidableEq ι] (g : ι → ℝ) (a b : ι) :
    stdGaussianWick ι g a b = stdGaussianWick ι g b a := by
  simp [stdGaussianWick, mul_comm, eq_comm]

/-- Coordinate covariance `∫ g, g a * g b ∂γ^ι = δ_{a, b}` under `γ^ι`. -/
theorem integral_eval_mul_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    ∫ g : ι → ℝ, g a * g b ∂γ[ι] = if a = b then 1 else 0 := by
  have hcov := (isIsonormalProcess_pi_gaussianReal ι).integral_mul
    (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
  have heval : ∀ (c : ι) (g : ι → ℝ),
      piGaussianLinearObservable ι (EuclideanSpace.single c (1 : ℝ)) g = g c := fun c g ↦ by
    simp
  have horth := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ι)) a b
  simpa only [heval, horth] using hcov

/-- Under `γ^ι`, the degree-two Wick product of coordinate evaluations `g ↦ g a` and `g ↦ g b`
coincides with `stdGaussianWick ι g a b`. -/
theorem wickProd_eval_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
    (a b : ι) :
    wickProd γ[ι] (fun h : ι → ℝ ↦ h a) (fun h : ι → ℝ ↦ h b) g =
      stdGaussianWick ι g a b := by
  rw [wickProd_apply, integral_eval_mul_pi_gaussianReal, stdGaussianWick_apply]

end WickProduct

/-! ### 3. Banach-Valued Order-Two Gaussian Chaos Decoupling, Witness, and Sharpness -/

section QuadraticDecoupling

/-- Homogeneous order-two Banach-valued **Gaussian chaos**
`∑ a, ∑ b, (g a * g b - δ_{a, b}) • C a b` on `(ι → ℝ, γ^ι)`. -/
def homogeneousGaussianChaos2 {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) (g : ι → ℝ) : E :=
  ∑ a : ι, ∑ b : ι, stdGaussianWick ι g a b • C a b

lemma homogeneousGaussianChaos2_def {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) :
    homogeneousGaussianChaos2 C =
      fun g ↦ ∑ a : ι, ∑ b : ι, stdGaussianWick ι g a b • C a b := by rfl

@[simp, grind =]
lemma homogeneousGaussianChaos2_apply {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) (g : ι → ℝ) :
    homogeneousGaussianChaos2 C g = ∑ a : ι, ∑ b : ι, stdGaussianWick ι g a b • C a b := by rfl

/-- Decoupled bilinear Banach-valued **Gaussian chaos**
`∑ a, ∑ b, (gh.1 a * gh.2 b) • C a b` on `((ι → ℝ) × (ι → ℝ), γ^ι × γ^ι)`. -/
def decoupledGaussianChaos2 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) (gh : (ι → ℝ) × (ι → ℝ)) : E :=
  ∑ a : ι, ∑ b : ι, (gh.1 a * gh.2 b) • C a b

lemma decoupledGaussianChaos2_def {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) :
    decoupledGaussianChaos2 C = fun gh ↦ ∑ a : ι, ∑ b : ι, (gh.1 a * gh.2 b) • C a b := by rfl

@[simp, grind =]
lemma decoupledGaussianChaos2_apply {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) (gh : (ι → ℝ) × (ι → ℝ)) :
    decoupledGaussianChaos2 C gh = ∑ a : ι, ∑ b : ι, (gh.1 a * gh.2 b) • C a b := by rfl

/-- Planar `π / 4` Gaussian rotation `(g, h) ↦ ((g + h) / √2, (g - h) / √2)` on
`(ι → ℝ) × (ι → ℝ)`. -/
def gaussianChaosRot {ι : Type*} (gh : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun a ↦ (gh.1 a + gh.2 a) / Real.sqrt 2, fun a ↦ (gh.1 a - gh.2 a) / Real.sqrt 2)

lemma gaussianChaosRot_def {ι : Type*} (gh : (ι → ℝ) × (ι → ℝ)) :
    gaussianChaosRot gh =
      (fun a ↦ (gh.1 a + gh.2 a) / Real.sqrt 2, fun a ↦ (gh.1 a - gh.2 a) / Real.sqrt 2) := by rfl

@[simp, grind =]
lemma fst_gaussianChaosRot {ι : Type*} (gh : (ι → ℝ) × (ι → ℝ)) (a : ι) :
    (gaussianChaosRot gh).1 a = (gh.1 a + gh.2 a) / Real.sqrt 2 := by rfl

@[simp, grind =]
lemma snd_gaussianChaosRot {ι : Type*} (gh : (ι → ℝ) × (ι → ℝ)) (a : ι) :
    (gaussianChaosRot gh).2 a = (gh.1 a - gh.2 a) / Real.sqrt 2 := by rfl

/-- **Measure preservation of the `π / 4` Gaussian rotation**: `gaussianChaosRot` preserves
`γ^ι × γ^ι` on `(ι → ℝ) × (ι → ℝ)`. -/
theorem measurePreserving_gaussianChaosRot {ι : Type*} [Fintype ι] :
    MeasurePreserving (gaussianChaosRot (ι := ι)) (γ[ι].prod γ[ι]) (γ[ι].prod γ[ι]) := by
  have hpi : ∀ a : ι, Measurable fun g : ι → ℝ ↦ g a :=
    fun a ↦ @measurable_pi_apply ι (fun _ ↦ ℝ) _ a
  have hmeas : Measurable (gaussianChaosRot (ι := ι)) :=
    (measurable_pi_iff.mpr fun a ↦
      (((hpi a).comp measurable_fst).add ((hpi a).comp measurable_snd)).div_const _).prodMk
      (measurable_pi_iff.mpr fun a ↦
        (((hpi a).comp measurable_fst).sub ((hpi a).comp measurable_snd)).div_const _)
  refine ⟨hmeas, ?_⟩
  set γE := stdGaussian (EuclideanSpace ℝ ι)
  let Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ]
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    ContinuousLinearMap.prod
      ((Real.sqrt 2)⁻¹ • (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _))
      ((Real.sqrt 2)⁻¹ • (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _))
  have hΦ_std : (γE.prod γE).map Φ = γE.prod γE := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
    let L₁ : StrongDual ℝ (EuclideanSpace ℝ ι) := L.comp (.inl ℝ _ _)
    let L₂ : StrongDual ℝ (EuclideanSpace ℝ ι) := L.comp (.inr ℝ _ _)
    have hinl : (L.comp Φ).comp (.inl ℝ _ _) = (Real.sqrt 2)⁻¹ • (L₁ + L₂) := by
      ext x; have hx : Φ (x, 0) = (Real.sqrt 2)⁻¹ • ((x, 0) + (0, x)) := by ext <;> simp [Φ]
      change L (Φ (x, 0)) = (Real.sqrt 2)⁻¹ * (L (x, 0) + L (0, x))
      rw [hx, map_smul, map_add, smul_eq_mul]
    have hinr : (L.comp Φ).comp (.inr ℝ _ _) = (Real.sqrt 2)⁻¹ • (L₁ - L₂) := by
      ext x; have hx : Φ (0, x) = (Real.sqrt 2)⁻¹ • ((x, 0) - (0, x)) := by ext <;> simp [Φ]
      change L (Φ (0, x)) = (Real.sqrt 2)⁻¹ * (L (x, 0) - L (0, x))
      rw [hx, map_smul, map_sub, smul_eq_mul]
    rw [hinl, hinr, charFunDual_stdGaussian, charFunDual_stdGaussian,
      charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
    have hpara : ‖L₁ + L₂‖ ^ 2 + ‖L₁ - L₂‖ ^ 2 = 2 * ‖L₁‖ ^ 2 + 2 * ‖L₂‖ ^ 2 := by
      rw [← D.norm_map (L₁ + L₂), ← D.norm_map (L₁ - L₂), ← D.norm_map L₁, ← D.norm_map L₂,
        map_add, map_sub]
      have hp := parallelogram_law_with_norm ℝ (D L₁) (D L₂); simp only [sq] at hp ⊢; linarith
    have hns : ‖(Real.sqrt 2)⁻¹ • (L₁ + L₂)‖ ^ 2 + ‖(Real.sqrt 2)⁻¹ • (L₁ - L₂)‖ ^ 2 =
        ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
        inv_pow, Real.sq_sqrt zero_le_two]; linarith
    have hnsC : (((‖(Real.sqrt 2)⁻¹ • (L₁ + L₂)‖ : ℂ) ^ 2) +
        ((‖(Real.sqrt 2)⁻¹ • (L₁ - L₂)‖ : ℂ) ^ 2)) =
        ((‖L₁‖ : ℂ) ^ 2) + ((‖L₂‖ : ℂ) ^ 2) := by exact_mod_cast hns
    change -((‖(Real.sqrt 2)⁻¹ • (L₁ + L₂)‖ : ℂ) ^ 2) / 2 +
        -((‖(Real.sqrt 2)⁻¹ • (L₁ - L₂)‖ : ℂ) ^ 2) / 2 =
        -((‖L₁‖ : ℂ) ^ 2) / 2 + -((‖L₂‖ : ℂ) ^ 2) / 2
    linear_combination -hnsC / 2
  have htoLp : (γ[ι].prod γ[ι]).map (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) = γE.prod γE := by
    rw [← Measure.map_prod_map γ[ι] γ[ι] (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
  have hofLp : (γE.prod γE).map (Prod.map WithLp.ofLp WithLp.ofLp) = γ[ι].prod γ[ι] := by
    rw [← htoLp, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, Prod.map_map]
  have hfactor : (gaussianChaosRot (ι := ι)) =
      (Prod.map WithLp.ofLp WithLp.ofLp ∘ Φ) ∘ Prod.map (WithLp.toLp 2) (WithLp.toLp 2) := by
    ext gh a <;> simp [gaussianChaosRot, Φ] <;> ring
  rw [hfactor, ← Measure.map_map (by fun_prop) (by fun_prop), htoLp,
    ← Measure.map_map (by fun_prop) (by fun_prop), hΦ_std, hofLp]

/-- Strong measurability of `homogeneousGaussianChaos2 C` without separability assumptions on
`E`. -/
theorem stronglyMeasurable_homogeneousGaussianChaos2 {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) :
    StronglyMeasurable (homogeneousGaussianChaos2 C) := by
  rw [homogeneousGaussianChaos2_def]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦ ?_
  have hm : Measurable fun g : ι → ℝ ↦ stdGaussianWick ι g a b :=
    ((@measurable_pi_apply ι (fun _ ↦ ℝ) _ a).mul
      (@measurable_pi_apply ι (fun _ ↦ ℝ) _ b)).sub measurable_const
  exact hm.stronglyMeasurable.smul_const (C a b)

/-- Strong measurability of `decoupledGaussianChaos2 C` without separability assumptions on `E`. -/
theorem stronglyMeasurable_decoupledGaussianChaos2 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) :
    StronglyMeasurable (decoupledGaussianChaos2 C) := by
  rw [decoupledGaussianChaos2_def]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦ ?_
  have hm : Measurable fun gh : (ι → ℝ) × (ι → ℝ) ↦ gh.1 a * gh.2 b :=
    ((@measurable_pi_apply ι (fun _ ↦ ℝ) _ a).comp measurable_fst).mul
      ((@measurable_pi_apply ι (fun _ ↦ ℝ) _ b).comp measurable_snd)
  exact hm.stronglyMeasurable.smul_const (C a b)

private lemma memLp_finset_sum_vec {α κ E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset κ) {f : κ → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))).ae_eq
      (Eventually.of_forall fun x ↦ (Finset.sum_insert ha).symm)

private lemma memLp_smul_const_vec {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {p : ℝ≥0∞} {f : α → ℝ} (hf : MemLp f p μ) (v : E) :
    MemLp (fun x ↦ f x • v) p μ :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp_memLp' hf

private lemma memLp_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) {q : ℝ≥0∞}
    (hq : q ≠ ∞) : MemLp (fun g : ι → ℝ ↦ g a) q γ[ι] := by
  classical
  refine ((isIsonormalProcess_pi_gaussianReal ι).memLp
    (EuclideanSpace.single a (1 : ℝ)) hq).ae_eq (Eventually.of_forall fun g ↦ ?_)
  simp

private lemma memLp_mul_self_half {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {u v : α → ℝ} (hu : MemLp u (2 * p) μ) (hv : MemLp v (2 * p) μ) :
    MemLp (fun x ↦ u x * v x) p μ :=
  have _ : ENNReal.HolderTriple (2 * p) (2 * p) p :=
    ⟨by rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
            ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  hu.mul hv

/-- Every homogeneous order-two Gaussian chaos belongs to `Lᵖ(γ^ι; E)` for all `p ≠ ∞`. -/
theorem memLp_homogeneousGaussianChaos2 {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (homogeneousGaussianChaos2 C) p γ[ι] := by
  have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
  refine memLp_finset_sum_vec Finset.univ fun a _ ↦ memLp_finset_sum_vec Finset.univ fun b _ ↦ ?_
  exact memLp_smul_const_vec ((memLp_mul_self_half (memLp_eval_pi_gaussianReal a h2p)
    (memLp_eval_pi_gaussianReal b h2p)).sub (memLp_const _)) (C a b)

/-- Every decoupled order-two Gaussian chaos belongs to `Lᵖ(γ^ι × γ^ι; E)` for all `p ≠ ∞`. -/
theorem memLp_decoupledGaussianChaos2 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (decoupledGaussianChaos2 C) p (γ[ι].prod γ[ι]) := by
  have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
  refine memLp_finset_sum_vec Finset.univ fun a _ ↦ memLp_finset_sum_vec Finset.univ fun b _ ↦ ?_
  exact memLp_smul_const_vec (memLp_mul_self_half
    ((memLp_eval_pi_gaussianReal a h2p).comp_measurePreserving (measurePreserving_fst (μ := γ[ι])))
    ((memLp_eval_pi_gaussianReal b h2p).comp_measurePreserving
      (measurePreserving_snd (ν := γ[ι])))) (C a b)

private lemma homogeneousGaussianChaos2_symm_eq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) (g : ι → ℝ) :
    homogeneousGaussianChaos2 (fun a b ↦ (2⁻¹ : ℝ) • (C a b + C b a)) g =
      homogeneousGaussianChaos2 C g := by
  simp only [homogeneousGaussianChaos2_apply, smul_comm _ (2⁻¹ : ℝ), ← Finset.smul_sum,
    smul_add, Finset.sum_add_distrib]
  have hswap : (∑ a : ι, ∑ b : ι, stdGaussianWick ι g a b • C b a) =
      ∑ a : ι, ∑ b : ι, stdGaussianWick ι g a b • C a b :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by rw [stdGaussianWick_comm])
  rw [hswap, ← two_smul ℝ, smul_smul]; norm_num

private lemma decoupledGaussianChaos2_symm_eq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) (gh : (ι → ℝ) × (ι → ℝ)) :
    decoupledGaussianChaos2 (fun a b ↦ (2⁻¹ : ℝ) • (C a b + C b a)) gh =
      (2⁻¹ : ℝ) • (decoupledGaussianChaos2 C gh + decoupledGaussianChaos2 C gh.swap) := by
  simp only [decoupledGaussianChaos2_apply, smul_comm _ (2⁻¹ : ℝ), ← Finset.smul_sum,
    smul_add, Finset.sum_add_distrib, Prod.fst_swap, Prod.snd_swap]
  congr 2; exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ by rw [mul_comm])

private lemma sum_diff_smul_eq_two_smul_decoupled_rot {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : ι → ι → E} (hS : ∀ a b, S a b = S b a)
    (gh : (ι → ℝ) × (ι → ℝ)) :
    (∑ a : ι, ∑ b : ι, (gh.1 a * gh.1 b - gh.2 a * gh.2 b) • S a b) =
      (2 : ℝ) • decoupledGaussianChaos2 S (gaussianChaosRot gh) := by
  have h2 : ∀ x y : ℝ, (2 : ℝ) * ((x / Real.sqrt 2) * (y / Real.sqrt 2)) = x * y := fun x y ↦ by
    calc (2 : ℝ) * ((x / Real.sqrt 2) * (y / Real.sqrt 2))
        = (2 / (Real.sqrt 2 * Real.sqrt 2)) * (x * y) := by ring
      _ = x * y := by rw [Real.mul_self_sqrt zero_le_two, div_self two_ne_zero, one_mul]
  have hcross : (∑ a : ι, ∑ b : ι, (gh.2 a * gh.1 b - gh.1 a * gh.2 b) • S a b) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by rw [hS b a, mul_comm])
  have hsplit : (∑ a : ι, ∑ b : ι, ((gh.1 a + gh.2 a) * (gh.1 b - gh.2 b)) • S a b) =
      (∑ a : ι, ∑ b : ι, (gh.1 a * gh.1 b - gh.2 a * gh.2 b) • S a b) +
        ∑ a : ι, ∑ b : ι, (gh.2 a * gh.1 b - gh.1 a * gh.2 b) • S a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← add_smul]; congr 1; ring
  rw [decoupledGaussianChaos2_apply, Finset.smul_sum]
  have hrhs : (∑ a : ι, (2 : ℝ) • ∑ b : ι,
        ((gaussianChaosRot gh).1 a * (gaussianChaosRot gh).2 b) • S a b) =
      ∑ a : ι, ∑ b : ι, ((gh.1 a + gh.2 a) * (gh.1 b - gh.2 b)) • S a b :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_smul, fst_gaussianChaosRot, snd_gaussianChaosRot, h2]
  rw [hrhs, hsplit, hcross, add_zero]

private lemma integral_norm_rpow_chaos2_le_of_complete {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (C : ι → ι → W) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫ g, ‖homogeneousGaussianChaos2 C g‖ ^ p ∂γ[ι] ≤
      2 ^ p * ∫ gh, ‖decoupledGaussianChaos2 C gh‖ ^ p ∂(γ[ι].prod γ[ι]) := by
  have hp0 : 0 < p := by linarith
  let S : ι → ι → W := fun a b ↦ (2⁻¹ : ℝ) • (C a b + C b a)
  have hS_symm : ∀ a b, S a b = S b a := fun a b ↦ by dsimp [S]; rw [add_comm]
  let D : (ι → ℝ) × (ι → ℝ) → W := fun gh ↦
    ∑ a : ι, ∑ b : ι, (gh.1 a * gh.1 b - gh.2 a * gh.2 b) • S a b
  have hD_rot : ∀ gh, ‖D gh‖ ^ p = 2 ^ p * ‖decoupledGaussianChaos2 S (gaussianChaosRot gh)‖ ^ p :=
    fun gh ↦ by
      dsimp only [D]
      rw [sum_diff_smul_eq_two_smul_decoupled_rot hS_symm gh, norm_smul,
        Real.norm_of_nonneg zero_le_two, Real.mul_rpow zero_le_two (norm_nonneg _)]
  have hS_meas : StronglyMeasurable (fun gh ↦ ‖decoupledGaussianChaos2 S gh‖ ^ p) :=
    ((stronglyMeasurable_decoupledGaussianChaos2 S).norm.measurable.pow_const p).stronglyMeasurable
  have hC_int : Integrable (fun gh ↦ ‖decoupledGaussianChaos2 C gh‖ ^ p) (γ[ι].prod γ[ι]) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      (memLp_decoupledGaussianChaos2 C (p := ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow'
  have hS_int : Integrable (fun gh ↦ ‖decoupledGaussianChaos2 S gh‖ ^ p) (γ[ι].prod γ[ι]) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      (memLp_decoupledGaussianChaos2 S (p := ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow'
  have hD_int : Integrable (fun gh ↦ ‖D gh‖ ^ p) (γ[ι].prod γ[ι]) :=
    (((measurePreserving_gaussianChaosRot (ι := ι)).integrable_comp
      hS_meas.aestronglyMeasurable |>.mpr hS_int).const_mul (2 ^ p)).congr
      (Eventually.of_forall fun gh ↦ (hD_rot gh).symm)
  have hH_int : Integrable (fun g ↦ ‖homogeneousGaussianChaos2 C g‖ ^ p) γ[ι] := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      (memLp_homogeneousGaussianChaos2 C (p := ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow'
  have hmul_int : ∀ a b : ι, Integrable (fun h : ι → ℝ ↦ h a * h b) γ[ι] := fun a b ↦
    (memLp_eval_pi_gaussianReal a (q := 2) ENNReal.ofNat_ne_top).integrable_mul
      (memLp_eval_pi_gaussianReal b (q := 2) ENNReal.ofNat_ne_top)
  have hsec : ∀ g : ι → ℝ, ‖homogeneousGaussianChaos2 C g‖ ^ p ≤ ∫ h, ‖D (g, h)‖ ^ p ∂γ[ι] :=
    fun g ↦ by
      have hDg : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun h : ι → ℝ ↦ D (g, h)) q γ[ι] := fun q hq ↦ by
        have h2q : 2 * q ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hq
        refine memLp_finset_sum_vec Finset.univ fun a _ ↦
          memLp_finset_sum_vec Finset.univ fun b _ ↦ ?_
        exact memLp_smul_const_vec ((memLp_const (g a * g b)).sub
          (memLp_mul_self_half (memLp_eval_pi_gaussianReal a h2q)
            (memLp_eval_pi_gaussianReal b h2q))) (S a b)
      have hDg1 : Integrable (fun h : ι → ℝ ↦ ‖D (g, h)‖) γ[ι] :=
        (memLp_one_iff_integrable.mp (hDg 1 ENNReal.one_ne_top)).norm
      have hDgp : Integrable (fun h : ι → ℝ ↦ ‖D (g, h)‖ ^ p) γ[ι] := by
        simpa [ENNReal.toReal_ofReal hp0.le] using
          (hDg (ENNReal.ofReal p) ENNReal.ofReal_ne_top).integrable_norm_rpow'
      have hsm_int : ∀ a b : ι, Integrable (fun h : ι → ℝ ↦ (g a * g b - h a * h b) • S a b)
          γ[ι] := fun a b ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight (S a b)).integrable_comp
            ((integrable_const _).sub (hmul_int a b))
      have hmean : homogeneousGaussianChaos2 S g = ∫ h : ι → ℝ, D (g, h) ∂γ[ι] := by
        dsimp only [homogeneousGaussianChaos2, D]
        rw [integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ hsm_int a b]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun b _ ↦ hsm_int a b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_smul_const, integral_sub (integrable_const _) (hmul_int a b),
          integral_const, probReal_univ, one_smul, integral_eval_mul_pi_gaussianReal,
          stdGaussianWick_apply]
      rw [← homogeneousGaussianChaos2_symm_eq C g, hmean]
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) hp0.le).trans <|
        (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const hp0.le).continuousOn
          isClosed_Ici (Eventually.of_forall fun _ ↦ norm_nonneg _) hDg1 hDgp
  have hstep1 : ∫ g, ‖homogeneousGaussianChaos2 C g‖ ^ p ∂γ[ι] ≤
      2 ^ p * ∫ gh, ‖decoupledGaussianChaos2 S gh‖ ^ p ∂(γ[ι].prod γ[ι]) := by
    calc ∫ g, ‖homogeneousGaussianChaos2 C g‖ ^ p ∂γ[ι]
        ≤ ∫ g, (∫ h, ‖D (g, h)‖ ^ p ∂γ[ι]) ∂γ[ι] :=
          integral_mono hH_int hD_int.integral_prod_left hsec
      _ = ∫ gh, ‖D gh‖ ^ p ∂(γ[ι].prod γ[ι]) := (integral_prod _ hD_int).symm
      _ = 2 ^ p *
            ∫ gh, ‖decoupledGaussianChaos2 S (gaussianChaosRot gh)‖ ^ p ∂(γ[ι].prod γ[ι]) := by
          simp_rw [hD_rot, integral_const_mul]
      _ = 2 ^ p * ∫ gh, ‖decoupledGaussianChaos2 S gh‖ ^ p ∂(γ[ι].prod γ[ι]) := by
          congr 1; have hm := measurePreserving_gaussianChaosRot (ι := ι)
          rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hS_meas.aestronglyMeasurable,
            hm.map_eq]
  have hstep2 : ∫ gh, ‖decoupledGaussianChaos2 S gh‖ ^ p ∂(γ[ι].prod γ[ι]) ≤
      ∫ gh, ‖decoupledGaussianChaos2 C gh‖ ^ p ∂(γ[ι].prod γ[ι]) := by
    have hsw : Integrable (fun gh : (ι → ℝ) × (ι → ℝ) ↦
        ‖decoupledGaussianChaos2 C gh.swap‖ ^ p) (γ[ι].prod γ[ι]) :=
      (MeasurePreserving.mk measurable_swap Measure.prod_swap).integrable_comp
        hC_int.aestronglyMeasurable |>.mpr hC_int
    have hpt : ∀ gh : (ι → ℝ) × (ι → ℝ), ‖decoupledGaussianChaos2 S gh‖ ^ p ≤
        (2⁻¹ : ℝ) * ‖decoupledGaussianChaos2 C gh‖ ^ p +
          (2⁻¹ : ℝ) * ‖decoupledGaussianChaos2 C gh.swap‖ ^ p := fun gh ↦ by
      have htri : ‖decoupledGaussianChaos2 S gh‖ ≤
          (2⁻¹ : ℝ) * ‖decoupledGaussianChaos2 C gh‖ +
            (2⁻¹ : ℝ) * ‖decoupledGaussianChaos2 C gh.swap‖ := by
        rw [decoupledGaussianChaos2_symm_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [norm_add_le (decoupledGaussianChaos2 C gh) (decoupledGaussianChaos2 C gh.swap)]
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
        ((convexOn_rpow hp).2 (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (norm_nonneg _))
          (by positivity) (by positivity) (by norm_num))
    calc ∫ gh, ‖decoupledGaussianChaos2 S gh‖ ^ p ∂(γ[ι].prod γ[ι])
        ≤ ∫ gh, ((2⁻¹ : ℝ) * ‖decoupledGaussianChaos2 C gh‖ ^ p +
            (2⁻¹ : ℝ) * ‖decoupledGaussianChaos2 C gh.swap‖ ^ p) ∂(γ[ι].prod γ[ι]) :=
          integral_mono hS_int ((hC_int.const_mul _).add (hsw.const_mul _)) hpt
      _ = ∫ gh, ‖decoupledGaussianChaos2 C gh‖ ^ p ∂(γ[ι].prod γ[ι]) := by
          rw [integral_add (hC_int.const_mul _) (hsw.const_mul _), integral_const_mul,
            integral_const_mul,
            integral_prod_swap (fun gh : (ι → ℝ) × (ι → ℝ) ↦ ‖decoupledGaussianChaos2 C gh‖ ^ p)]
          ring
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))

/-- **de la Peña–Giné order-two Banach-valued Gaussian chaos moment decoupling**: for any normed
space `E` (without completeness or separability hypotheses), finite index type `ι`, array
`C : ι → ι → E`, and `1 ≤ p`,
`∫ g, ‖homogeneousGaussianChaos2 C g‖ ^ p ∂γ^ι ≤
  2 ^ p * ∫ gh, ‖decoupledGaussianChaos2 C gh‖ ^ p ∂(γ^ι × γ^ι)`. -/
theorem integral_norm_rpow_homogeneousGaussianChaos2_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) {p : ℝ} (hp : 1 ≤ p) :
    ∫ g, ‖homogeneousGaussianChaos2 C g‖ ^ p ∂γ[ι] ≤
      2 ^ p * ∫ gh, ‖decoupledGaussianChaos2 C gh‖ ^ p ∂(γ[ι].prod γ[ι]) := by
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range (Function.uncurry C))
  let _ : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range (Function.uncurry C))
  let CV : ι → ι → V := fun a b ↦ ⟨C a b, Submodule.subset_span ⟨(a, b), rfl⟩⟩
  have hH : ∀ g : ι → ℝ, ‖homogeneousGaussianChaos2 C g‖ = ‖homogeneousGaussianChaos2 CV g‖ :=
    fun g ↦ by
      have hcoe : V.subtype (homogeneousGaussianChaos2 CV g) = homogeneousGaussianChaos2 C g := by
        simp [homogeneousGaussianChaos2, CV]
      rw [← hcoe, Submodule.coe_subtype, Submodule.norm_coe]
  have hD : ∀ gh : (ι → ℝ) × (ι → ℝ),
      ‖decoupledGaussianChaos2 C gh‖ = ‖decoupledGaussianChaos2 CV gh‖ := fun gh ↦ by
    have hcoe : V.subtype (decoupledGaussianChaos2 CV gh) = decoupledGaussianChaos2 C gh := by
      simp [decoupledGaussianChaos2, CV]
    rw [← hcoe, Submodule.coe_subtype, Submodule.norm_coe]
  simp_rw [hH, hD]; exact integral_norm_rpow_chaos2_le_of_complete CV hp

/-- **`eLpNorm` form of de la Peña–Giné quadratic Gaussian chaos decoupling**: for `1 ≤ p`,
`eLpNorm (homogeneousGaussianChaos2 C) (ENNReal.ofReal p) γ^ι ≤
  2 * eLpNorm (decoupledGaussianChaos2 C) (ENNReal.ofReal p) (γ^ι × γ^ι)`. -/
theorem eLpNorm_homogeneousGaussianChaos2_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → ι → E) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (homogeneousGaussianChaos2 C) (ENNReal.ofReal p) γ[ι] ≤
      2 * eLpNorm (decoupledGaussianChaos2 C) (ENNReal.ofReal p) (γ[ι].prod γ[ι]) := by
  have hp0 : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rw [(memLp_homogeneousGaussianChaos2 C ENNReal.ofReal_ne_top).eLpNorm_eq_integral_rpow_norm
      hq0 ENNReal.ofReal_ne_top,
    (memLp_decoupledGaussianChaos2 C ENNReal.ofReal_ne_top).eLpNorm_eq_integral_rpow_norm
      hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  have hpow := Real.rpow_le_rpow
    (integral_nonneg fun g ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (integral_norm_rpow_homogeneousGaussianChaos2_le C hp) (inv_nonneg.mpr hp0.le)
  rw [Real.mul_rpow (by positivity)
    (integral_nonneg fun gh ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ← Real.rpow_mul zero_le_two, mul_inv_cancel₀ hp0.ne', Real.rpow_one] at hpow
  exact (ENNReal.ofReal_le_ofReal hpow).trans_eq
    (by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat])

/- Non-degenerate two-dimensional non-symmetric witness on `ι = Fin 2` with nonzero diagonal and
off-diagonal entries, strictly positive homogeneous and decoupled second moments, and the `p = 2`
decoupling bound. -/
private theorem exists_nontrivial_homogeneousGaussianChaos2_witness :
    ∃ C : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2),
      C 0 0 ≠ 0 ∧ C 0 1 ≠ 0 ∧ C 0 1 ≠ C 1 0 ∧
      0 < ∫ g, ‖homogeneousGaussianChaos2 C g‖ ^ (2 : ℝ) ∂γ[Fin 2] ∧
      0 < ∫ gh, ‖decoupledGaussianChaos2 C gh‖ ^ (2 : ℝ) ∂(γ[Fin 2].prod γ[Fin 2]) ∧
      ∫ g, ‖homogeneousGaussianChaos2 C g‖ ^ (2 : ℝ) ∂γ[Fin 2] ≤
        2 ^ (2 : ℝ) * ∫ gh, ‖decoupledGaussianChaos2 C gh‖ ^ (2 : ℝ) ∂(γ[Fin 2].prod γ[Fin 2]) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let C : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun a b ↦
    if a = 0 ∧ b = 0 then e₀ else if a = 0 ∧ b = 1 then e₁ else 0
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun (congrArg WithLp.ofLp h) 1
  refine ⟨C, by simpa [C] using he₀, by simpa [C] using he₁, by simpa [C] using he₁, ?_, ?_,
    integral_norm_rpow_homogeneousGaussianChaos2_le C (by norm_num)⟩
  · have hge : ∀ g : Fin 2 → ℝ,
        g 0 ^ 2 * g 1 ^ 2 ≤ ‖homogeneousGaussianChaos2 C g‖ ^ (2 : ℝ) := fun g ↦ by
      rw [Real.rpow_two, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h1 : (homogeneousGaussianChaos2 C g).ofLp 1 = g 0 * g 1 := by
        simp [homogeneousGaussianChaos2, Fin.sum_univ_two, C, e₀, e₁, stdGaussianWick]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h1]
      nlinarith [sq_nonneg ((homogeneousGaussianChaos2 C g).ofLp 0)]
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ))
      (show (0 : Fin 2) ≠ 1 by decide)
    have hprod : ∫ g : Fin 2 → ℝ, g 0 ^ 2 * g 1 ^ 2 ∂γ[Fin 2] = 1 := by
      have hmap := integral_map (μ := γ[Fin 2]) hmp.measurable.aemeasurable
        (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2) (by fun_prop)
      rw [hmp.map_eq, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2)] at hmap
      simpa [TauCeti.Probability.integral_sq_gaussianReal] using hmap.symm
    have hint01 : Integrable (fun g : Fin 2 → ℝ ↦ g 0 ^ 2 * g 1 ^ 2) γ[Fin 2] := by
      have h4 : (2 : ℝ≥0∞) * 2 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
      simpa [mul_pow] using (memLp_mul_self_half (p := 2)
        (memLp_eval_pi_gaussianReal (0 : Fin 2) h4)
        (memLp_eval_pi_gaussianReal (1 : Fin 2) h4)).integrable_sq
    have hintH : Integrable (fun g ↦ ‖homogeneousGaussianChaos2 C g‖ ^ (2 : ℝ)) γ[Fin 2] := by
      simpa using (memLp_homogeneousGaussianChaos2 C (p := 2)
        ENNReal.ofNat_ne_top).integrable_norm_rpow'
    linarith [integral_mono hint01 hintH hge]
  · have hge : ∀ gh : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        gh.1 0 ^ 2 * gh.2 0 ^ 2 ≤ ‖decoupledGaussianChaos2 C gh‖ ^ (2 : ℝ) := fun gh ↦ by
      rw [Real.rpow_two, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0 : (decoupledGaussianChaos2 C gh).ofLp 0 = gh.1 0 * gh.2 0 := by
        simp [decoupledGaussianChaos2, Fin.sum_univ_two, C, e₀, e₁]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h0]
      linarith [sq_nonneg ((decoupledGaussianChaos2 C gh).ofLp 1)]
    have hprod : ∫ gh : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        gh.1 0 ^ 2 * gh.2 0 ^ 2 ∂(γ[Fin 2].prod γ[Fin 2]) = 1 := by
      rw [integral_prod_mul (μ := γ[Fin 2]) (ν := γ[Fin 2])
        (fun g : Fin 2 → ℝ ↦ g 0 ^ 2) (fun h : Fin 2 → ℝ ↦ h 0 ^ 2)]
      have hsq : ∫ g : Fin 2 → ℝ, g 0 ^ 2 ∂γ[Fin 2] = 1 := by
        simpa [sq] using integral_eval_mul_pi_gaussianReal (0 : Fin 2) 0
      rw [hsq, one_mul]
    have hint00 : Integrable (fun gh : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        gh.1 0 ^ 2 * gh.2 0 ^ 2) (γ[Fin 2].prod γ[Fin 2]) :=
      (memLp_eval_pi_gaussianReal (0 : Fin 2) (q := 2)
        ENNReal.ofNat_ne_top).integrable_sq.mul_prod
        (memLp_eval_pi_gaussianReal (0 : Fin 2) (q := 2) ENNReal.ofNat_ne_top).integrable_sq
    have hintD : Integrable (fun gh ↦ ‖decoupledGaussianChaos2 C gh‖ ^ (2 : ℝ))
        (γ[Fin 2].prod γ[Fin 2]) := by
      simpa using (memLp_decoupledGaussianChaos2 C (p := 2)
        ENNReal.ofNat_ne_top).integrable_norm_rpow'
    linarith [integral_mono hint00 hintD hge]

/-- Lower bound `(n : ℝ) ^ 2 ≤ 𝔼[(∑_{a : Fin n} g_a ^ 2) ^ 2]` for the uncentered rank-one
diagonal quadratic Gaussian sum on `Fin n → ℝ`. -/
theorem integral_sq_uncenteredDiagGaussianChaos_ge (n : ℕ) :
    (n : ℝ) ^ 2 ≤
      ∫ g : Fin n → ℝ,
        ‖∑ a : Fin n, ∑ b : Fin n, (g a * g b) • (if a = b then (1 : ℝ) else 0)‖ ^ 2 ∂γ[Fin n] := by
  have hsimp : (fun g : Fin n → ℝ ↦
        ‖∑ a : Fin n, ∑ b : Fin n, (g a * g b) • (if a = b then (1 : ℝ) else 0)‖ ^ 2) =
      fun g : Fin n → ℝ ↦ (∑ a : Fin n, g a ^ 2) ^ 2 := by
    ext g; simp [Real.norm_eq_abs, sq]
  rw [hsimp]
  have hsq_int : ∀ a : Fin n, Integrable (fun g : Fin n → ℝ ↦ g a ^ 2) γ[Fin n] := fun a ↦
    (memLp_eval_pi_gaussianReal a (q := 2) ENNReal.ofNat_ne_top).integrable_sq
  have hsum_int1 : Integrable (fun g : Fin n → ℝ ↦ ∑ a : Fin n, g a ^ 2) γ[Fin n] :=
    integrable_finsetSum Finset.univ fun a _ ↦ hsq_int a
  have hsum_lp2 : MemLp (fun g : Fin n → ℝ ↦ ∑ a : Fin n, g a ^ 2) 2 γ[Fin n] := by
    have h4 : (2 : ℝ≥0∞) * 2 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
    refine memLp_finset_sum_vec Finset.univ fun a _ ↦ ?_
    simpa only [sq] using memLp_mul_self_half (p := 2)
      (memLp_eval_pi_gaussianReal a h4) (memLp_eval_pi_gaussianReal a h4)
  have hmean : ∫ g : Fin n → ℝ, (∑ a : Fin n, g a ^ 2) ∂γ[Fin n] = (n : ℝ) := by
    rw [integral_finsetSum Finset.univ fun a _ ↦ hsq_int a]
    have h1 : ∀ a : Fin n, ∫ g : Fin n → ℝ, g a ^ 2 ∂γ[Fin n] = 1 := fun a ↦ by
      simpa [sq] using integral_eval_mul_pi_gaussianReal a a
    simp [h1]
  have hjensen := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
    (Eventually.of_forall fun g ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg (g a))
    hsum_int1 hsum_lp2.integrable_sq
  rwa [hmean] at hjensen

/-- Exact second moment `𝔼[‖decoupledGaussianChaos2 δ gh‖ ^ 2] = n` for the rank-one identity
kernel `δ_{a, b}` on `Fin n`. -/
theorem integral_sq_decoupledDiagGaussianChaos_eq (n : ℕ) :
    ∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
      ‖decoupledGaussianChaos2 (fun a b : Fin n ↦ if a = b then (1 : ℝ) else 0) gh‖ ^ 2
        ∂(γ[Fin n].prod γ[Fin n]) = (n : ℝ) := by
  have hsimp : (fun gh : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ‖decoupledGaussianChaos2 (fun a b : Fin n ↦ if a = b then (1 : ℝ) else 0) gh‖ ^ 2) =
      fun gh : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ a : Fin n, ∑ b : Fin n, (gh.1 a * gh.1 b) * (gh.2 a * gh.2 b) := by
    ext gh
    have hd : decoupledGaussianChaos2 (fun a b : Fin n ↦ if a = b then (1 : ℝ) else 0) gh =
        ∑ a : Fin n, gh.1 a * gh.2 a := by simp [decoupledGaussianChaos2]
    rw [hd, Real.norm_eq_abs, sq_abs, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
  rw [hsimp]
  have hterm_int : ∀ a b : Fin n, Integrable (fun gh : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (gh.1 a * gh.1 b) * (gh.2 a * gh.2 b)) (γ[Fin n].prod γ[Fin n]) := fun a b ↦
    ((memLp_eval_pi_gaussianReal a (q := 2) ENNReal.ofNat_ne_top).integrable_mul
      (memLp_eval_pi_gaussianReal b (q := 2) ENNReal.ofNat_ne_top)).mul_prod
      ((memLp_eval_pi_gaussianReal a (q := 2) ENNReal.ofNat_ne_top).integrable_mul
        (memLp_eval_pi_gaussianReal b (q := 2) ENNReal.ofNat_ne_top))
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hterm_int a b]
  have hrow : ∀ a : Fin n, (∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
      (∑ b : Fin n, (gh.1 a * gh.1 b) * (gh.2 a * gh.2 b)) ∂(γ[Fin n].prod γ[Fin n])) = 1 :=
    fun a ↦ by
      rw [integral_finsetSum Finset.univ fun b _ ↦ hterm_int a b]
      have hterm : ∀ b : Fin n, (∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
          (gh.1 a * gh.1 b) * (gh.2 a * gh.2 b) ∂(γ[Fin n].prod γ[Fin n])) =
          if a = b then 1 else 0 := fun b ↦ by
        rw [integral_prod_mul (μ := γ[Fin n]) (ν := γ[Fin n])
          (fun g : Fin n → ℝ ↦ g a * g b) (fun h : Fin n → ℝ ↦ h a * h b),
          integral_eval_mul_pi_gaussianReal]
        split_ifs <;> norm_num
      simp [hterm]
  simp [hrow]

/-- **Sharpness (necessity of Wick centering)**: without subtracting the diagonal expectation, no
dimension-free constant `K` can bound the second moment of the uncentered quadratic Gaussian sum
`∑ a, ∑ b, (g a * g b) • C a b` by `K` times the second moment of `decoupledGaussianChaos2 C`
uniformly across `ι = Fin n`. -/
theorem not_exists_uncentered_gaussianChaos2_moment_bound :
    ¬ ∃ K : ℝ, ∀ n : ℕ,
      ∫ g : Fin n → ℝ,
        ‖∑ a : Fin n, ∑ b : Fin n, (g a * g b) • (if a = b then (1 : ℝ) else 0)‖ ^ 2 ∂γ[Fin n] ≤
        K * ∫ gh : (Fin n → ℝ) × (Fin n → ℝ),
          ‖decoupledGaussianChaos2 (fun a b : Fin n ↦ if a = b then (1 : ℝ) else 0) gh‖ ^ 2
            ∂(γ[Fin n].prod γ[Fin n]) := by
  rintro ⟨K, hK⟩
  let n : ℕ := Nat.floor (max K 0) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt : K < (n : ℝ) := by
    calc K ≤ max K 0 := le_max_left K 0
      _ < ↑(Nat.floor (max K 0)) + 1 := Nat.lt_floor_add_one (max K 0)
      _ = (n : ℝ) := by push_cast [n]; ring
  have hle := (integral_sq_uncenteredDiagGaussianChaos_ge n).trans (hK n)
  rw [integral_sq_decoupledDiagGaussianChaos_eq n] at hle
  nlinarith

end QuadraticDecoupling

end ProbabilityTheory
