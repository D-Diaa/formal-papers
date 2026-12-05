/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import TauCeti.Analysis.Fourier.Hardy.Hankel.Classical

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Classical Circle Hankel Operators on $H^2(\mathbb{T})$

Circle reflection $J$, the conjugate-linear tilde involution $\widetilde{\phi}$, classical circle
Hankel operators $H_\phi : H^2(\mathbb{T}) \to H^2(\mathbb{T})$, and Toeplitz–Hankel symbol
identities on `TauCeti.HardySpace` ($H^2(\mathbb{T})$ on `UnitAddCircle`),

## Main declarations

- `AddCircle.conjArgLp`, `AddCircle.conjArgLinearIsometryEquiv`: circle reflection $(Jf)(t) = f(-t)$
  on `Lp ℂ p (AddCircle.haarAddCircle (T := T))` and its isometric linear equivalence ($1 \le p$).
- `AddCircle.tildeLp`: conjugate-linear tilde involution $\widetilde{f}(t) = \overline{f(-t)}$ on
  `Lp ℂ p (AddCircle.haarAddCircle (T := T))`, preserving `TauCeti.hardyMultiplierAlgebra`.
- `AddCircle.circleHankel`: classical circle Hankel operator
  $H_\phi = U_{\mathrm{flip}} \circ (I - P) M_\phi|_{H^2}$ on `TauCeti.HardySpace`.
- `AddCircle.circleHankel_eq_classicalHankel`,
  `AddCircle.inner_hardyBasis_circleHankel_hardyBasis`, `AddCircle.norm_circleHankel_le`,
  `AddCircle.circleHankel_comp_hardyShift`, `AddCircle.hardyShift_adjoint_comp_circleHankel`,
  `AddCircle.circleHankel_eq_zero_iff`, `AddCircle.circleHankel_eq_iff`,
  `AddCircle.adjoint_circleHankel`,
  `AddCircle.toeplitz_mul_sub_toeplitz_comp_eq_adjoint_circleHankel`,
  `AddCircle.circleHankel_comp_toeplitz_of_mem_hardyMultiplierAlgebra`,
  `AddCircle.toeplitz_star_comp_circleHankel_of_mem_hardyMultiplierAlgebra`: matrix entries, norm
  bound, shift intertwining, kernel characterization, adjoint formula, and Toeplitz–Hankel
  identities.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace AddCircle

/-! ### Circle reflection and tilde involution on `Lp ℂ p haarAddCircle` -/

section ReflectionAndTilde

variable {T : ℝ} [Fact (0 < T)]

/-- Circle reflection $(Jf)(t) = f(-t)$ on `Lp ℂ p (AddCircle.haarAddCircle (T := T))`, induced by
the measure-preserving negation map $t \mapsto -t$ on `AddCircle T`. -/
def conjArgLp (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    Lp ℂ p (AddCircle.haarAddCircle (T := T)) :=
  Lp.compMeasurePreserving (fun t ↦ -t) (Measure.measurePreserving_neg AddCircle.haarAddCircle) f

/-- Explicit definition of `AddCircle.conjArgLp`. -/
theorem conjArgLp_def (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    conjArgLp p f = Lp.compMeasurePreserving (fun t ↦ -t)
      (Measure.measurePreserving_neg AddCircle.haarAddCircle) f :=
  (rfl)

/-- Almost-everywhere evaluation of `AddCircle.conjArgLp`. -/
theorem ae_conjArgLp (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    (conjArgLp p f : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] fun t ↦ f (-t) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg AddCircle.haarAddCircle)

/-- Circle reflection `AddCircle.conjArgLp` is involutive. -/
@[simp] theorem conjArgLp_conjArgLp (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    conjArgLp p (conjArgLp p f) = f := by
  rw [conjArgLp_def, conjArgLp_def, ← Lp.compMeasurePreserving_comp_apply]
  have hneg : (fun t : AddCircle T ↦ -t) ∘ (fun t ↦ -t) = id := funext neg_neg
  simp only [hneg, Lp.compMeasurePreserving_id_apply]

/-- Circle reflection `AddCircle.conjArgLp` preserves the `Lp` norm. -/
@[simp] theorem norm_conjArgLp (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    ‖conjArgLp p f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (Measure.measurePreserving_neg AddCircle.haarAddCircle)

private lemma negQMP : QuasiMeasurePreserving (fun t : AddCircle T ↦ -t)
    (AddCircle.haarAddCircle (T := T)) (AddCircle.haarAddCircle (T := T)) :=
  (Measure.measurePreserving_neg AddCircle.haarAddCircle).quasiMeasurePreserving

@[simp] theorem conjArgLp_zero (p : ℝ≥0∞) :
    conjArgLp p (0 : Lp ℂ p (AddCircle.haarAddCircle (T := T))) = 0 := by
  refine Lp.ext ?_
  filter_upwards [ae_conjArgLp p (0 : Lp ℂ p (AddCircle.haarAddCircle (T := T))),
    negQMP.ae_eq_comp (Lp.coeFn_zero ℂ p (AddCircle.haarAddCircle (T := T))),
    Lp.coeFn_zero ℂ p (AddCircle.haarAddCircle (T := T))] with t h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

theorem conjArgLp_add (p : ℝ≥0∞) (f g : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    conjArgLp p (f + g) = conjArgLp p f + conjArgLp p g := by
  refine Lp.ext ?_
  filter_upwards [ae_conjArgLp p (f + g), negQMP.ae_eq_comp (Lp.coeFn_add f g),
    Lp.coeFn_add (conjArgLp p f) (conjArgLp p g), ae_conjArgLp p f, ae_conjArgLp p g]
    with t h1 h2 h3 h4 h5
  rw [h1, h3, Pi.add_apply, h4, h5]; exact h2

theorem conjArgLp_smul (p : ℝ≥0∞) (c : ℂ) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    conjArgLp p (c • f) = c • conjArgLp p f := by
  refine Lp.ext ?_
  filter_upwards [ae_conjArgLp p (c • f), negQMP.ae_eq_comp (Lp.coeFn_smul c f),
    Lp.coeFn_smul c (conjArgLp p f), ae_conjArgLp p f] with t h1 h2 h3 h4
  exact h1.trans (h2.trans (by simp [h3, h4]))

@[simp] theorem conjArgLp_neg (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    conjArgLp p (-f) = -conjArgLp p f := by
  rw [← neg_one_smul ℂ f, conjArgLp_smul, neg_one_smul]

theorem conjArgLp_sub (p : ℝ≥0∞) (f g : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    conjArgLp p (f - g) = conjArgLp p f - conjArgLp p g := by
  rw [sub_eq_add_neg, conjArgLp_add, conjArgLp_neg, sub_eq_add_neg]

/-- Circle reflection commutes with pointwise complex conjugation `star` on `Lp`. -/
@[simp] theorem conjArgLp_star (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    conjArgLp p (star f) = star (conjArgLp p f) := by
  refine Lp.ext ?_
  filter_upwards [ae_conjArgLp p (star f), negQMP.ae_eq_comp (Lp.coeFn_star f),
    Lp.coeFn_star (conjArgLp p f), ae_conjArgLp p f] with t h1 h2 h3 h4
  exact h1.trans (h2.trans (by simp [h3, h4]))

/-- Circle reflection preserves the unit `1` of `Lp ℂ ∞`. -/
@[simp] theorem conjArgLp_one :
    conjArgLp ∞ (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := T))) = 1 := by
  refine Lp.ext ?_
  filter_upwards [ae_conjArgLp ∞ (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := T))),
    negQMP.ae_eq_comp (Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := T))),
    Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := T))] with t h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- Circle reflection is multiplicative on `Lp ℂ ∞`. -/
theorem conjArgLp_mul (f g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := T))) :
    conjArgLp ∞ (f * g) = conjArgLp ∞ f * conjArgLp ∞ g := by
  refine Lp.ext ?_
  filter_upwards [ae_conjArgLp ∞ (f * g), negQMP.ae_eq_comp (Lp.coeFn_mul f g),
    Lp.coeFn_mul (conjArgLp ∞ f) (conjArgLp ∞ g), ae_conjArgLp ∞ f, ae_conjArgLp ∞ g]
    with t h1 h2 h3 h4 h5
  rw [h1, h3, Pi.mul_apply, h4, h5]; exact h2

/-- Circle reflection negates the frequency of every Fourier monomial in `Lp`. -/
@[simp] theorem conjArgLp_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    conjArgLp p (fourierLp (T := T) p n) = fourierLp (T := T) p (-n) := by
  refine Lp.ext ?_
  filter_upwards [ae_conjArgLp p (fourierLp (T := T) p n),
    negQMP.ae_eq_comp (coeFn_fourierLp (T := T) p n), coeFn_fourierLp (T := T) p (-n)]
    with t h1 h2 h3
  rw [h1, h3]
  exact h2.trans (by simp only [Function.comp_apply, fourier_apply, smul_neg, neg_smul])

/-- Circle reflection reverses Fourier indices: $\widehat{Jf}(k) = \widehat{f}(-k)$. -/
@[simp] theorem fourierCoeff_conjArgLp (p : ℝ≥0∞)
    (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (conjArgLp p f) k = fourierCoeff f (-k) :=
  Lp.fourierCoeff_compMeasurePreserving_neg f k

/-- Circle reflection bundled as a `ℂ`-linear isometric equivalence on `Lp ℂ p haarAddCircle`
for $1 \le p$. -/
def conjArgLinearIsometryEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (AddCircle.haarAddCircle (T := T)) ≃ₗᵢ[ℂ]
      Lp ℂ p (AddCircle.haarAddCircle (T := T)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg AddCircle.haarAddCircle)
    (Measure.measurePreserving_neg AddCircle.haarAddCircle) (Eventually.of_forall neg_neg)

@[simp] theorem conjArgLinearIsometryEquiv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    conjArgLinearIsometryEquiv p f = conjArgLp p f :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℂ _ _ _ f

@[simp] theorem conjArgLinearIsometryEquiv_symm (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (conjArgLinearIsometryEquiv (T := T) p).symm = conjArgLinearIsometryEquiv p := by
  ext f : 1
  apply (conjArgLinearIsometryEquiv (T := T) p).injective
  simp

/-- The conjugate-linear tilde involution $\widetilde{f}(t) = \overline{f(-t)}$ on
`Lp ℂ p (AddCircle.haarAddCircle (T := T))`. -/
def tildeLp (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    Lp ℂ p (AddCircle.haarAddCircle (T := T)) :=
  star (conjArgLp p f)

/-- Explicit definition of `AddCircle.tildeLp`. -/
theorem tildeLp_def (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    tildeLp p f = star (conjArgLp p f) :=
  (rfl)

/-- Almost-everywhere evaluation of `AddCircle.tildeLp`. -/
theorem ae_tildeLp (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    (tildeLp p f : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] fun t ↦ star (f (-t)) := by
  filter_upwards [Lp.coeFn_star (conjArgLp p f), ae_conjArgLp p f] with t h1 h2
  rw [tildeLp_def, h1, Pi.star_apply, h2]

/-- The tilde involution `AddCircle.tildeLp` is involutive. -/
@[simp] theorem tildeLp_tildeLp (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    tildeLp p (tildeLp p f) = f := by
  rw [tildeLp_def, tildeLp_def, conjArgLp_star, star_star, conjArgLp_conjArgLp]

/-- The tilde involution `AddCircle.tildeLp` preserves the `Lp` norm. -/
@[simp] theorem norm_tildeLp (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    ‖tildeLp p f‖ = ‖f‖ := by
  rw [tildeLp_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star _), eLpNorm_star, ← Lp.norm_def,
    norm_conjArgLp]

@[simp] theorem tildeLp_zero (p : ℝ≥0∞) :
    tildeLp p (0 : Lp ℂ p (AddCircle.haarAddCircle (T := T))) = 0 := by
  rw [tildeLp_def, conjArgLp_zero, star_zero]

theorem tildeLp_add (p : ℝ≥0∞) (f g : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    tildeLp p (f + g) = tildeLp p f + tildeLp p g := by
  rw [tildeLp_def, conjArgLp_add, star_add, tildeLp_def, tildeLp_def]

theorem tildeLp_smul (p : ℝ≥0∞) (c : ℂ) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    tildeLp p (c • f) = star c • tildeLp p f := by
  rw [tildeLp_def, conjArgLp_smul, star_smul, tildeLp_def]

@[simp] theorem tildeLp_neg (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    tildeLp p (-f) = -tildeLp p f := by
  rw [← neg_one_smul ℂ f, tildeLp_smul, star_neg, star_one, neg_one_smul]

theorem tildeLp_sub (p : ℝ≥0∞) (f g : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    tildeLp p (f - g) = tildeLp p f - tildeLp p g := by
  rw [sub_eq_add_neg, tildeLp_add, tildeLp_neg, sub_eq_add_neg]

@[simp] theorem tildeLp_star (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    tildeLp p (star f) = conjArgLp p f := by rw [tildeLp_def, conjArgLp_star, star_star]

@[simp] theorem star_tildeLp (p : ℝ≥0∞) (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) :
    star (tildeLp p f) = conjArgLp p f := by rw [tildeLp_def, star_star]

/-- The tilde involution preserves the unit `1` of `Lp ℂ ∞`. -/
@[simp] theorem tildeLp_one :
    tildeLp ∞ (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := T))) = 1 := by
  rw [tildeLp_def, conjArgLp_one, star_one]

/-- The tilde involution is multiplicative on `Lp ℂ ∞`. -/
theorem tildeLp_mul (f g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := T))) :
    tildeLp ∞ (f * g) = tildeLp ∞ f * tildeLp ∞ g := by
  refine Lp.ext ?_
  filter_upwards [ae_tildeLp ∞ (f * g), negQMP.ae_eq_comp (Lp.coeFn_mul f g),
    Lp.coeFn_mul (tildeLp ∞ f) (tildeLp ∞ g), ae_tildeLp ∞ f, ae_tildeLp ∞ g]
    with t h1 h2 h3 h4 h5
  rw [h1, h3, Pi.mul_apply, h4, h5]
  simpa only [Function.comp_apply, Pi.mul_apply, star_mul, mul_comm] using congrArg star h2

/-- Every Fourier monomial is fixed by `AddCircle.tildeLp`. -/
@[simp] theorem tildeLp_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    tildeLp p (fourierLp (T := T) p n) = fourierLp (T := T) p n := by
  rw [tildeLp_def, conjArgLp_fourierLp, TauCeti.star_fourierLp, neg_neg]

/-- Fourier coefficients of `AddCircle.tildeLp` satisfy
$\widehat{\widetilde{f}}(k) = \overline{\widehat{f}(k)}$. -/
@[simp] theorem fourierCoeff_tildeLp (p : ℝ≥0∞)
    (f : Lp ℂ p (AddCircle.haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (tildeLp p f) k = star (fourierCoeff f k) := by
  rw [tildeLp_def, Lp.fourierCoeff_star, fourierCoeff_conjArgLp, neg_neg]

end ReflectionAndTilde

/-- The boundary analytic multiplier algebra $H^\infty(\mathbb{T})$ is invariant under
`AddCircle.tildeLp`. -/
theorem tildeLp_mem_hardyMultiplierAlgebra_iff
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    tildeLp ∞ φ ∈ TauCeti.hardyMultiplierAlgebra ↔ φ ∈ TauCeti.hardyMultiplierAlgebra := by
  simp only [TauCeti.mem_hardyMultiplierAlgebra_iff, fourierCoeff_tildeLp, star_eq_zero]

/-! ### Classical circle Hankel operators -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

section CircleHankel

/-- The classical circle Hankel operator $H_\phi : H^2(\mathbb{T}) \to H^2(\mathbb{T})$ for
$\phi \in L^\infty(\mathbb{T})$, defined by composing the orthogonal-complement Hankel compression
`TauCeti.hankel` with the unitary mode flip `TauCeti.hardyFlip`. -/
def circleHankel (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.hardyFlip.toLinearIsometry.toContinuousLinearMap ∘L TauCeti.hankel φ

/-- Explicit definition of `AddCircle.circleHankel`. -/
theorem circleHankel_def (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel φ =
      TauCeti.hardyFlip.toLinearIsometry.toContinuousLinearMap ∘L TauCeti.hankel φ :=
  (rfl)

/-- Pointwise operator evaluation of `AddCircle.circleHankel`. -/
theorem circleHankel_apply (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : TauCeti.HardySpace) :
    circleHankel φ f = TauCeti.hardyFlip (TauCeti.hankel φ f) :=
  (rfl)

/-- Comparison with `TauCeti.classicalHankel`: `circleHankel φ` is `classicalHankel` of the
circle-reflected symbol `conjArgLp ∞ φ`. -/
theorem circleHankel_eq_classicalHankel (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel φ = TauCeti.classicalHankel (conjArgLp ∞ φ) := by
  rw [circleHankel_def, TauCeti.hardyFlip_comp_hankel, conjArgLp_def]

/-- Inverse comparison expressing `TauCeti.classicalHankel` in terms of `AddCircle.circleHankel`. -/
theorem classicalHankel_eq_circleHankel (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    TauCeti.classicalHankel a = circleHankel (conjArgLp ∞ a) := by
  rw [circleHankel_eq_classicalHankel, conjArgLp_conjArgLp]

/-- Coordinates of `circleHankel φ f` in `TauCeti.hardyBasis` are the strictly negative Fourier
coefficients of $\phi f$. -/
@[simp] theorem hardyBasis_repr_circleHankel_apply
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : TauCeti.HardySpace) (i : ℕ) :
    TauCeti.hardyBasis.repr (circleHankel φ f) i =
      fourierCoeff (φ • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) (-(i : ℤ) - 1) := by
  rw [circleHankel_apply, TauCeti.hardyBasis_repr_hardyFlip, TauCeti.negativeHardyBasis_repr,
    TauCeti.coe_hankel_apply, ← fourierBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply,
    fourierBasis_repr, fourierBasis_repr,
    TauCeti.fourierCoeff_hardySubmodule_starProjection, ite_eq_right (by omega), sub_zero]

/-- Matrix entries of `AddCircle.circleHankel` in `TauCeti.hardyBasis`:
$\langle e_i, H_\phi e_j \rangle = \widehat{\phi}(-(i + j + 1))$. -/
theorem inner_hardyBasis_circleHankel_hardyBasis
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (i j : ℕ) :
    ⟪TauCeti.hardyBasis i, circleHankel φ (TauCeti.hardyBasis j)⟫_ℂ =
      fourierCoeff φ (-(i + j + 1 : ℤ)) := by
  rw [circleHankel_eq_classicalHankel, TauCeti.inner_hardyBasis_classicalHankel_hardyBasis,
    fourierCoeff_conjArgLp]

/-- Ambient $L^2(\mathbb{T})$ formula $(H_\phi f)(z) = P(\bar{z}\phi(\bar{z})f(\bar{z}))$ for
`AddCircle.circleHankel`. -/
theorem coe_circleHankel_apply (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : TauCeti.HardySpace) :
    (circleHankel φ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      TauCeti.hardySubmodule.starProjection
        (fourierLp (T := 1) ∞ (-1) •
          conjArgLp 2 (φ • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))) := by
  apply (fourierBasis (T := 1)).repr.injective; ext k
  rw [fourierBasis_repr, fourierBasis_repr,
    TauCeti.fourierCoeff_hardySubmodule_starProjection]
  split_ifs with hk
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [← TauCeti.hardyBasis_repr, hardyBasis_repr_circleHankel_apply,
      TauCeti.fourierCoeff_fourierLp_smul, fourierCoeff_conjArgLp]
    congr 1; omega
  · exact TauCeti.HardySpace.fourierCoeff_eq_zero _ (lt_of_not_ge hk)

@[simp] theorem circleHankel_zero :
    circleHankel (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 0 := by
  rw [circleHankel_def, map_zero, ContinuousLinearMap.comp_zero]

/-- Additivity of `AddCircle.circleHankel` in its symbol. -/
theorem circleHankel_add (φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel (φ + ψ) = circleHankel φ + circleHankel ψ := by
  rw [circleHankel_def, map_add, ContinuousLinearMap.comp_add, circleHankel_def, circleHankel_def]

/-- Complex scalar linearity of `AddCircle.circleHankel` in its symbol. -/
theorem circleHankel_smul (c : ℂ) (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel (c • φ) = c • circleHankel φ := by
  rw [circleHankel_def, map_smul, ContinuousLinearMap.comp_smul, circleHankel_def]

@[simp] theorem circleHankel_neg (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel (-φ) = -circleHankel φ := by
  ext f : 1
  rw [← neg_one_smul ℂ φ, circleHankel_smul, smul_apply, neg_apply, neg_one_smul]

theorem circleHankel_sub (φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel (φ - ψ) = circleHankel φ - circleHankel ψ := by
  ext f : 1
  rw [sub_eq_add_neg, circleHankel_add, circleHankel_neg, add_apply, neg_apply, sub_apply,
    sub_eq_add_neg]

/-- Operator norm bound $\|H_\phi\| \le \|\phi\|_\infty$ for `AddCircle.circleHankel`. -/
theorem norm_circleHankel_le (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖circleHankel φ‖ ≤ ‖φ‖ :=
  circleHankel_eq_classicalHankel φ ▸
    (TauCeti.norm_classicalHankel_le _).trans_eq (norm_conjArgLp ∞ φ)

/-- Right-composing `circleHankel φ` with `TauCeti.hardyShift` multiplies the symbol by $e_1$. -/
theorem circleHankel_comp_hardyShift_eq_circleHankel
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel φ ∘L TauCeti.hardyShift = circleHankel (fourierLp (T := 1) ∞ 1 * φ) := by
  apply TauCeti.hardyBasis.ext_inner_apply TauCeti.hardyBasis
  intro i j
  rw [ContinuousLinearMap.comp_apply, TauCeti.hardyShift_hardyBasis,
    inner_hardyBasis_circleHankel_hardyBasis, inner_hardyBasis_circleHankel_hardyBasis,
    ← Lp.smul_eq_mul, TauCeti.fourierCoeff_fourierLp_smul]
  congr 1

/-- Intertwining law $H_\phi S = S^\dagger H_\phi$ for `AddCircle.circleHankel`. -/
theorem circleHankel_comp_hardyShift (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel φ ∘L TauCeti.hardyShift =
      ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L circleHankel φ := by
  apply TauCeti.hardyBasis.ext_inner_apply TauCeti.hardyBasis
  intro i j
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, TauCeti.hardyShift_hardyBasis,
    TauCeti.hardyShift_hardyBasis, inner_hardyBasis_circleHankel_hardyBasis,
    inner_hardyBasis_circleHankel_hardyBasis]
  congr 1
  omega

/-- Symmetric form $S^\dagger H_\phi = H_\phi S$ of the Hankel shift-intertwining law. -/
theorem hardyShift_adjoint_comp_circleHankel (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L circleHankel φ =
      circleHankel φ ∘L TauCeti.hardyShift :=
  (circleHankel_comp_hardyShift φ).symm

/-- Kernel characterization: $H_\phi = 0$ if and only if $\phi \in H^\infty(\mathbb{T})$. -/
@[simp] theorem circleHankel_eq_zero_iff (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel φ = 0 ↔ φ ∈ TauCeti.hardyMultiplierAlgebra := by
  rw [TauCeti.mem_hardyMultiplierAlgebra_iff, ← TauCeti.hankel_eq_zero_iff]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun f ↦ ?_, fun h ↦ by
    rw [circleHankel_def, h, ContinuousLinearMap.comp_zero]⟩
  exact TauCeti.hardyFlip.injective (by simpa [circleHankel_apply] using DFunLike.congr_fun h f)

/-- Equality criterion for circle Hankel operators: $H_\phi = H_\psi$ if and only if
$\phi - \psi \in H^\infty(\mathbb{T})$. -/
theorem circleHankel_eq_iff (φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel φ = circleHankel ψ ↔ φ - ψ ∈ TauCeti.hardyMultiplierAlgebra := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← circleHankel_eq_zero_iff]
    ext f : 1
    simp [circleHankel_sub, h]
  · have h0 : circleHankel (φ - ψ) = 0 := (circleHankel_eq_zero_iff _).mpr h
    ext f : 1
    have hf := DFunLike.congr_fun h0 f
    simpa [circleHankel_sub, sub_eq_zero] using hf

/-- Adjoint formula $H_\phi^\dagger = H_{\widetilde{\phi}}$ for `AddCircle.circleHankel`. -/
@[simp] theorem adjoint_circleHankel (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (circleHankel φ) = circleHankel (tildeLp ∞ φ) := by
  rw [circleHankel_eq_classicalHankel, TauCeti.adjoint_classicalHankel, ← conjArgLp_def,
    circleHankel_eq_classicalHankel, tildeLp_def, conjArgLp_star]

/-- **Toeplitz–Hankel product defect.** For all $\phi, \psi \in L^\infty(\mathbb{T})$,
$T_{\phi\psi} - T_\phi T_\psi = H_{J\phi} H_\psi$. -/
theorem toeplitz_mul_sub_toeplitz_comp (φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    TauCeti.toeplitz (φ * ψ) - TauCeti.toeplitz φ ∘L TauCeti.toeplitz ψ =
      circleHankel (conjArgLp ∞ φ) ∘L circleHankel ψ := by
  have h := TauCeti.toeplitz_comp_sub_toeplitz_eq_neg_classicalHankel_comp_classicalHankel φ ψ
  rw [← conjArgLp_def, classicalHankel_eq_circleHankel φ, ← circleHankel_eq_classicalHankel] at h
  ext f : 1
  have hf := congrArg Neg.neg (DFunLike.congr_fun h f)
  simpa [sub_apply, neg_sub] using hf

/-- Adjoint form $T_{\phi\psi} - T_\phi T_\psi = H_{\bar{\phi}}^\dagger H_\psi$ of the
Toeplitz–Hankel product defect. -/
theorem toeplitz_mul_sub_toeplitz_comp_eq_adjoint_circleHankel
    (φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    TauCeti.toeplitz (φ * ψ) - TauCeti.toeplitz φ ∘L TauCeti.toeplitz ψ =
      ContinuousLinearMap.adjoint (circleHankel (star φ)) ∘L circleHankel ψ := by
  rw [adjoint_circleHankel, tildeLp_star, toeplitz_mul_sub_toeplitz_comp]

/-- Right composition of `AddCircle.circleHankel` with an analytic Toeplitz operator:
$H_\phi T_\psi = H_{\phi\psi}$ for $\psi \in H^\infty(\mathbb{T})$. -/
theorem circleHankel_comp_toeplitz_of_mem_hardyMultiplierAlgebra
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hψ : ψ ∈ TauCeti.hardyMultiplierAlgebra)
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circleHankel φ ∘L TauCeti.toeplitz ψ = circleHankel (φ * ψ) := by
  ext f : 1
  rw [ContinuousLinearMap.comp_apply, circleHankel_apply, circleHankel_apply]
  congr 1
  apply Subtype.ext
  have hmul : φ • (ψ • (f : L2T)) = (φ * ψ) • (f : L2T) := by
    simpa [Lp.multiplicationOperator_apply] using
      DFunLike.congr_fun (Lp.multiplicationOperator_comp_multiplicationOperator φ ψ) (f : L2T)
  rw [TauCeti.coe_hankel_apply, TauCeti.coe_hankel_apply,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hψ,
    Lp.multiplicationOperator_apply, hmul]

/-- Left composition of `AddCircle.circleHankel` with a coanalytic Toeplitz operator:
$T_{\bar{\psi}} H_\phi = H_{\widetilde{\psi}\phi}$ for $\psi \in H^\infty(\mathbb{T})$. -/
theorem toeplitz_star_comp_circleHankel_of_mem_hardyMultiplierAlgebra
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hψ : ψ ∈ TauCeti.hardyMultiplierAlgebra)
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    TauCeti.toeplitz (star ψ) ∘L circleHankel φ = circleHankel (tildeLp ∞ ψ * φ) := by
  have hadj := congrArg ContinuousLinearMap.adjoint
    (circleHankel_comp_toeplitz_of_mem_hardyMultiplierAlgebra hψ (tildeLp ∞ φ))
  rwa [ContinuousLinearMap.adjoint_comp, TauCeti.adjoint_toeplitz, adjoint_circleHankel,
    tildeLp_tildeLp, adjoint_circleHankel, tildeLp_mul, tildeLp_tildeLp, mul_comm] at hadj

end CircleHankel

end AddCircle
