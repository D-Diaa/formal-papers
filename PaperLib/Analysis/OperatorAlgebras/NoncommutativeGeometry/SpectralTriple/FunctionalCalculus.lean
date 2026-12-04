module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.Summability
public import PaperLib.Analysis.OperatorIdeal.WeakSchatten.WeylAsymptotics
public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Borel Functional Calculus and $p$-Summability of Spectral Triples

Bounded and unbounded Borel functional calculus on the Dirac operator $D$ of an unbounded spectral
triple $S = (\mathcal{A}, H, D)$, spectral-gap isolation and negative/complex powers of $|D|$ for
compact spectral triples, Birman–Schwinger and Bessel sandwiches, $(p,\infty)$-summability
equivalences in weak Schatten classes $\mathcal{L}_{p,\infty}(H)$, and infinite-dimensional
weakly $p$-summable diagonal power models on $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

* **Eigenvector spectral evaluation:** `LinearPMap.spectralPVM_integral_apply_of_eigenvector`,
  `LinearPMap.spectralPVM_proj_apply_of_eigenvector`.
* **Universal Dirac functional calculus:** `TauCeti.SpectralTriple.spectralPVM`,
  `TauCeti.SpectralTriple.kerProj`, `TauCeti.SpectralTriple.signOp`,
  `TauCeti.SpectralTriple.besselInvPow`, `TauCeti.SpectralTriple.heatSemigroup`,
  `TauCeti.SpectralTriple.diracModulus`, `TauCeti.SpectralTriple.diracSq`,
  `TauCeti.SpectralTriple.besselPotential`, `TauCeti.SpectralTriple.besselSandwich`.
* **Compact spectral triples and negative/complex powers:**
  `TauCeti.SpectralTriple.IsCompact.finiteDimensional_ker`,
  `TauCeti.SpectralTriple.spectralGap`, `TauCeti.SpectralTriple.spectralGap_pos`,
  `TauCeti.SpectralTriple.absDiracInvPow`, `TauCeti.SpectralTriple.absDiracComplexPow`,
  `TauCeti.SpectralTriple.diracPartialInv`, `TauCeti.SpectralTriple.birmanSchwingerSandwich`.
* **$p$-summability and diagonal models:** `TauCeti.SpectralTriple.IsPSummable`,
  `TauCeti.SpectralTriple.isPSummable_iff_resolventWeight_memWeakSchatten`,
  `TauCeti.SpectralTriple.isPSummable_iff_absDiracInvPow_memWeakSchatten`,
  `TauCeti.SpectralTriple.IsPSummable.isTwoInftySummable`,
  `NoncommutativeGeometry.diagonalPowerSpectralTriple`,
  `NoncommutativeGeometry.isPSummable_diagonalPowerSpectralTriple`,
  `NoncommutativeGeometry.memAbsWeylClass_absDiracInvPow_diagonalPowerSpectralTriple`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexStarModule lp

/-! ### Section 1: Eigenvector evaluation for spectral projection-valued measures -/

namespace LinearPMap

section EigenvectorEvaluation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `x ∈ A.domain` is an eigenvector of a self-adjoint partial linear map `A` with real
eigenvalue `c`, then integrating any bounded Borel symbol `f` against `A.spectralPVM hA` acts on
`x` as multiplication by `f c`. -/
theorem spectralPVM_integral_apply_of_eigenvector {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (f : BoundedBorelFunction ℝ) {x : A.domain} {c : ℝ} (hx : A x = (c : ℂ) • (x : H)) :
    (A.spectralPVM hA).integral f (x : H) = f c • (x : H) := by
  set P := A.spectralPVM hA
  have hI : (I : ℂ).im ≠ 0 := by simp
  have hIc : I - (c : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im (sub_eq_zero.mp h0); simp at this
  have hres : A.resolvent I (x : H) = (I - (c : ℂ))⁻¹ • (x : H) := by
    have hsol := A.resolvent_smul_sub_apply hA.I_mem_resolventSet x
    rw [hx, ← sub_smul, ContinuousLinearMap.map_smul] at hsol
    calc A.resolvent I (x : H)
        = (I - (c : ℂ))⁻¹ • ((I - (c : ℂ)) • A.resolvent I (x : H)) :=
          (inv_smul_smul₀ hIc _).symm
      _ = (I - (c : ℂ))⁻¹ • (x : H) := by rw [hsol]
  set g : BoundedBorelFunction ℝ :=
    resolventSymbol I hI - (I - (c : ℂ))⁻¹ • (1 : BoundedBorelFunction ℝ)
  have hg0 : P.integral g (x : H) = 0 := by
    rw [show P.integral g = P.integral (resolventSymbol I hI) - (I - (c : ℂ))⁻¹ • 1 by simp [g],
      _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
      spectralPVM_resolvent hA hI, hres, sub_self]
  have hae_g : ⇑g =ᵐ[P.diag (x : H)] 0 := (P.integral_apply_eq_zero_iff g (x : H)).mp hg0
  have hae_c : ∀ᵐ r ∂(P.diag (x : H)), r = c := by
    filter_upwards [hae_g] with r hr
    have h1 : (I - (r : ℂ))⁻¹ - (I - (c : ℂ))⁻¹ = 0 := by
      simpa [g, resolventSymbol_apply] using hr
    have h2 : I - (r : ℂ) = I - (c : ℂ) := inv_inj.mp (sub_eq_zero.mp h1)
    have h3 : (r : ℂ) = (c : ℂ) := by linear_combination -h2
    exact Complex.ofReal_injective h3
  set h : BoundedBorelFunction ℝ := f - f c • (1 : BoundedBorelFunction ℝ)
  have hh0 : P.integral h (x : H) = 0 := by
    refine (P.integral_apply_eq_zero_iff h (x : H)).mpr ?_
    filter_upwards [hae_c] with r hr
    simp [h, hr]
  rw [show P.integral h = P.integral f - f c • 1 by simp [h],
    _root_.sub_apply, _root_.smul_apply, one_apply_eq_self] at hh0
  exact sub_eq_zero.mp hh0

/-- On a real eigenvector `A x = c • x`, the spectral projection `P_A(B)` acts as the `{0, 1}`
indicator of `c ∈ B`. -/
theorem spectralPVM_proj_apply_of_eigenvector {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {B : Set ℝ} (hB : MeasurableSet B) {x : A.domain} {c : ℝ} [Decidable (c ∈ B)]
    (hx : A x = (c : ℂ) • (x : H)) :
    (A.spectralPVM hA).proj B hB (x : H) = if c ∈ B then (x : H) else 0 := by
  rw [← (A.spectralPVM hA).integral_indicator hB,
    spectralPVM_integral_apply_of_eigenvector hA _ hx]
  by_cases hc : c ∈ B <;> simp [hc]

end EigenvectorEvaluation

end LinearPMap

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma clm_eq_of_hilbertBasis {κ : Type*} (b : HilbertBasis κ ℂ H)
    {T₁ T₂ : H →L[ℂ] H} (h : ∀ k : κ, T₁ (b k) = T₂ (b k)) : T₁ = T₂ := by
  ext x
  have h1 := (b.hasSum_repr x).mapL T₁
  have h2 := (b.hasSum_repr x).mapL T₂
  have heq : (fun k : κ ↦ T₁ (b.repr x k • b k)) = fun k : κ ↦ T₂ (b.repr x k • b k) :=
    funext fun k ↦ by rw [map_smul, map_smul, h k]
  rw [heq] at h1
  exact h1.unique h2

private lemma pvm_integral_nonneg_of_ae (P : ProjValMeasure ℝ H)
    (f : BoundedBorelFunction ℝ)
    (hf : ∀ᶠ r in P.ae, ∃ c : ℝ, 0 ≤ c ∧ f r = (c : ℂ)) : 0 ≤ P.integral f := by
  have hsa : IsSelfAdjoint (P.integral f) := by
    change star (P.integral f) = P.integral f
    rw [← map_star]
    exact P.integral_congr_ae (hf.mono fun r ⟨c, _, hc⟩ ↦ by simp [hc])
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  have hsymm : ⟪(P.integral f) x, x⟫_ℂ = ⟪x, (P.integral f) x⟫_ℂ := hsa.isSymmetric x x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hsymm,
    ← P.integral_diag_eq_inner_integral f x, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (f.integrable (P.diag x))]
  exact integral_nonneg_of_ae
    ((P.ae_diag_of_ae x hf).mono fun r ⟨c, hc, hfc⟩ ↦ by simpa [hfc] using hc)

omit [CompleteSpace H] in
private lemma rank_smulRight_le_one (f : StrongDual ℂ H) (y : H) :
    (f.smulRight y).rank ≤ 1 := by
  refine (Submodule.rank_mono ?_).trans (by simpa using rank_span_le ({y} : Set H))
  rintro z ⟨x, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))

end Helpers

/-! ### Section 2: Universal Dirac functional calculus on spectral triples -/

namespace TauCeti.SpectralTriple

section UniversalCalculus

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real-line **spectral projection-valued measure** $P_D$ of `S.dirac`. -/
def spectralPVM (S : SpectralTriple A H) : ProjValMeasure ℝ H :=
  S.dirac.spectralPVM S.isSelfAdjoint_dirac

theorem spectralPVM_def (S : SpectralTriple A H) :
    S.spectralPVM = S.dirac.spectralPVM S.isSelfAdjoint_dirac := by
  rw [spectralPVM]

/-- The **kernel projection** $\Pi_0 := P_D(\{0\}) \in \mathcal{B}(H)$ of `S.dirac`. -/
def kerProj (S : SpectralTriple A H) : H →L[ℂ] H :=
  S.spectralPVM.proj {0} (measurableSet_singleton 0)

theorem kerProj_def (S : SpectralTriple A H) :
    S.kerProj = S.spectralPVM.proj {0} (measurableSet_singleton 0) := by
  rw [kerProj]

/-- Bounded Borel sign symbol $\mathrm{sgn}(\lambda)$ with $\mathrm{sgn}(0) = 0$. -/
def signSymbol : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if 0 < r then (1 : ℂ) else if r < 0 then (-1 : ℂ) else 0)
    (Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))
    ⟨1, zero_le_one, fun r ↦ by split_ifs <;> simp⟩

@[simp]
theorem signSymbol_apply (r : ℝ) :
    signSymbol r = if 0 < r then (1 : ℂ) else if r < 0 then (-1 : ℂ) else 0 := by
  rw [signSymbol, BoundedBorelFunction.ofFunction_apply]

/-- The **bounded sign operator** $F := \int_{\mathbb{R}} \mathrm{sgn}(\lambda)\,dP_D(\lambda)$
with $\mathrm{sgn}(0) = 0$. -/
def signOp (S : SpectralTriple A H) : H →L[ℂ] H :=
  S.spectralPVM.integral signSymbol

theorem signOp_def (S : SpectralTriple A H) :
    S.signOp = S.spectralPVM.integral signSymbol := by
  rw [signOp]

private def besselInvPowSymbol (s : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ (((1 + r ^ 2) ^ (-(max s 0) / 2) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.add (measurable_id.pow_const 2)).pow_const (-(max s 0) / 2)))
    ⟨1, zero_le_one, fun r ↦ by
      have h1 : (1 : ℝ) ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg r]
      have hexp : -(max s 0) / 2 ≤ 0 := by linarith [le_max_right s 0]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 hexp⟩

@[simp]
private lemma besselInvPowSymbol_apply (s r : ℝ) :
    besselInvPowSymbol s r = (((1 + r ^ 2) ^ (-(max s 0) / 2) : ℝ) : ℂ) := by
  rw [besselInvPowSymbol, BoundedBorelFunction.ofFunction_apply]

/-- The **Bessel inverse power** $(1 + D^2)^{-s/2} \in \mathcal{B}(H)$ for $s \ge 0$ (clamped at
$0$ for $s < 0$). -/
def besselInvPow (S : SpectralTriple A H) (s : ℝ) : H →L[ℂ] H :=
  S.spectralPVM.integral (besselInvPowSymbol s)

private def heatSymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ ((Real.exp (-(max t 0) * r ^ 2) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.pow_const 2))))
    ⟨1, zero_le_one, fun r ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right t 0)) (sq_nonneg r))⟩

@[simp]
private lemma heatSymbol_apply (t r : ℝ) :
    heatSymbol t r = ((Real.exp (-(max t 0) * r ^ 2) : ℝ) : ℂ) := by
  rw [heatSymbol, BoundedBorelFunction.ofFunction_apply]

/-- The **heat operator** $e^{-t D^2} \in \mathcal{B}(H)$ for $t \ge 0$ (clamped at $0$ for
$t < 0$). -/
def heatSemigroup (S : SpectralTriple A H) (t : ℝ) : H →L[ℂ] H :=
  S.spectralPVM.integral (heatSymbol t)

/-- The unbounded modulus operator $|D|$ defined via `LinearPMap.borelFunc`. -/
def diracModulus (S : SpectralTriple A H) : H →ₗ.[ℂ] H :=
  S.dirac.borelFunc S.isSelfAdjoint_dirac abs continuous_abs.measurable

theorem diracModulus_def (S : SpectralTriple A H) :
    S.diracModulus = S.dirac.borelFunc S.isSelfAdjoint_dirac abs continuous_abs.measurable := by
  rw [diracModulus]

/-- The unbounded Dirac square $D^2$ defined via `LinearPMap.borelFunc`. -/
def diracSq (S : SpectralTriple A H) : H →ₗ.[ℂ] H :=
  S.dirac.borelFunc S.isSelfAdjoint_dirac (fun r : ℝ ↦ r ^ 2) (continuous_pow 2).measurable

theorem diracSq_def (S : SpectralTriple A H) :
    S.diracSq =
      S.dirac.borelFunc S.isSelfAdjoint_dirac (fun r : ℝ ↦ r ^ 2) (continuous_pow 2).measurable :=
  by rw [diracSq]

/-- The unbounded Bessel potential $(1 + D^2)^{s/2}$ ($s \in \mathbb{R}$) defined via
`LinearPMap.borelFunc`. -/
def besselPotential (S : SpectralTriple A H) (s : ℝ) : H →ₗ.[ℂ] H :=
  S.dirac.borelFunc S.isSelfAdjoint_dirac (fun r : ℝ ↦ (1 + r ^ 2) ^ (s / 2))
    ((measurable_const.add (measurable_id.pow_const 2)).pow_const (s / 2))

theorem besselPotential_def (S : SpectralTriple A H) (s : ℝ) :
    S.besselPotential s =
      S.dirac.borelFunc S.isSelfAdjoint_dirac (fun r : ℝ ↦ (1 + r ^ 2) ^ (s / 2))
        ((measurable_const.add (measurable_id.pow_const 2)).pow_const (s / 2)) := by
  rw [besselPotential]

/-- The **Bessel sandwich** $(1 + D^2)^{-s/2} T (1 + D^2)^{-s/2} \in \mathcal{B}(H)$. -/
def besselSandwich (S : SpectralTriple A H) (s : ℝ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  S.besselInvPow s * T * S.besselInvPow s

theorem besselSandwich_def (S : SpectralTriple A H) (s : ℝ) (T : H →L[ℂ] H) :
    S.besselSandwich s T = S.besselInvPow s * T * S.besselInvPow s := by
  rw [besselSandwich]

@[simp, grind =]
theorem besselSandwich_apply (S : SpectralTriple A H) (s : ℝ) (T : H →L[ℂ] H) (x : H) :
    S.besselSandwich s T x = S.besselInvPow s (T (S.besselInvPow s x)) := by
  rw [besselSandwich_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

theorem isSelfAdjoint_diracModulus (S : SpectralTriple A H) : IsSelfAdjoint S.diracModulus := by
  rw [diracModulus_def]
  exact LinearPMap.isSelfAdjoint_borelFunc S.isSelfAdjoint_dirac continuous_abs.measurable

theorem isNonnegative_diracModulus (S : SpectralTriple A H) : S.diracModulus.IsNonnegative := by
  rw [diracModulus_def]
  exact LinearPMap.isNonnegative_borelFunc S.isSelfAdjoint_dirac continuous_abs.measurable
    (Eventually.of_forall abs_nonneg)

theorem isSelfAdjoint_diracSq (S : SpectralTriple A H) : IsSelfAdjoint S.diracSq := by
  rw [diracSq_def]
  exact LinearPMap.isSelfAdjoint_borelFunc S.isSelfAdjoint_dirac (continuous_pow 2).measurable

theorem isNonnegative_diracSq (S : SpectralTriple A H) : S.diracSq.IsNonnegative := by
  rw [diracSq_def]
  exact LinearPMap.isNonnegative_borelFunc S.isSelfAdjoint_dirac (continuous_pow 2).measurable
    (Eventually.of_forall sq_nonneg)

theorem isSelfAdjoint_besselPotential (S : SpectralTriple A H) (s : ℝ) :
    IsSelfAdjoint (S.besselPotential s) := by
  rw [besselPotential_def]
  exact LinearPMap.isSelfAdjoint_borelFunc S.isSelfAdjoint_dirac _

theorem isNonnegative_besselPotential (S : SpectralTriple A H) (s : ℝ) :
    (S.besselPotential s).IsNonnegative := by
  rw [besselPotential_def]
  exact LinearPMap.isNonnegative_borelFunc S.isSelfAdjoint_dirac _
    (Eventually.of_forall fun r ↦ Real.rpow_nonneg (by positivity) _)

/-- $\Pi_0 = P_D(\{0\})$ is an orthogonal (`star`) projection. -/
theorem isStarProjection_kerProj (S : SpectralTriple A H) : IsStarProjection S.kerProj := by
  rw [kerProj_def]
  exact S.spectralPVM.isStarProjection_proj {0} (measurableSet_singleton 0)

theorem kerProj_nonneg (S : SpectralTriple A H) : 0 ≤ S.kerProj :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (by rw [kerProj_def]; exact S.spectralPVM.isPositive_proj {0} (measurableSet_singleton 0))

/-- The sign operator $F$ is self-adjoint ($F^* = F$). -/
theorem isSelfAdjoint_signOp (S : SpectralTriple A H) : IsSelfAdjoint S.signOp := by
  rw [signOp_def]
  change star (S.spectralPVM.integral signSymbol) = S.spectralPVM.integral signSymbol
  rw [← map_star]
  congr 1; ext r; rw [BoundedBorelFunction.star_apply, signSymbol_apply]; split_ifs <;> simp

/-- Algebraic identity $F^2 = 1 - \Pi_0$. -/
@[simp]
theorem signOp_mul_signOp (S : SpectralTriple A H) :
    S.signOp * S.signOp = 1 - S.kerProj := by
  rw [signOp_def, kerProj_def, ← S.spectralPVM.integral_indicator (measurableSet_singleton 0),
    ← map_mul, ← map_one S.spectralPVM.integral, ← map_sub]
  congr 1; ext r
  rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
    BoundedBorelFunction.one_apply, BoundedBorelFunction.indicator_apply, signSymbol_apply]
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hlt.ne)]
    norm_num
  · simp
  · rw [ite_eq_left hgt, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hgt.ne')]
    norm_num

/-- Orthogonality $F \Pi_0 = 0$. -/
@[simp]
theorem signOp_mul_kerProj (S : SpectralTriple A H) : S.signOp * S.kerProj = 0 := by
  rw [signOp_def, kerProj_def, ← S.spectralPVM.integral_indicator (measurableSet_singleton 0),
    ← map_mul, ← map_zero S.spectralPVM.integral]
  congr 1; ext r
  by_cases hr : r = 0 <;> simp [hr]

/-- Orthogonality $\Pi_0 F = 0$. -/
@[simp]
theorem kerProj_mul_signOp (S : SpectralTriple A H) : S.kerProj * S.signOp = 0 := by
  rw [signOp_def, kerProj_def, ← S.spectralPVM.integral_indicator (measurableSet_singleton 0),
    ← map_mul, ← map_zero S.spectralPVM.integral]
  congr 1; ext r
  by_cases hr : r = 0 <;> simp [hr]

/-- Eigenvector evaluation for `S.besselInvPow s`. -/
theorem besselInvPow_apply_of_eigenvector (S : SpectralTriple A H) (s : ℝ)
    {x : S.dirac.domain} {c : ℝ} (hx : S.dirac x = (c : ℂ) • (x : H)) :
    S.besselInvPow s (x : H) = (((1 + c ^ 2) ^ (-(max s 0) / 2) : ℝ) : ℂ) • (x : H) := by
  rw [besselInvPow, spectralPVM_def,
    LinearPMap.spectralPVM_integral_apply_of_eigenvector S.isSelfAdjoint_dirac _ hx,
    besselInvPowSymbol_apply]

/-- Eigenvector evaluation for `S.heatSemigroup t`. -/
theorem heatSemigroup_apply_of_eigenvector (S : SpectralTriple A H) (t : ℝ)
    {x : S.dirac.domain} {c : ℝ} (hx : S.dirac x = (c : ℂ) • (x : H)) :
    S.heatSemigroup t (x : H) = ((Real.exp (-(max t 0) * c ^ 2) : ℝ) : ℂ) • (x : H) := by
  rw [heatSemigroup, spectralPVM_def,
    LinearPMap.spectralPVM_integral_apply_of_eigenvector S.isSelfAdjoint_dirac _ hx,
    heatSymbol_apply]

/-- Positivity $0 \le (1 + D^2)^{-s/2}$. -/
theorem besselInvPow_nonneg (S : SpectralTriple A H) (s : ℝ) : 0 ≤ S.besselInvPow s := by
  rw [besselInvPow]
  exact pvm_integral_nonneg_of_ae S.spectralPVM (besselInvPowSymbol s)
    (Eventually.of_forall fun r ↦ ⟨(1 + r ^ 2) ^ (-(max s 0) / 2),
      Real.rpow_nonneg (by positivity) _, by simp⟩)

theorem isSelfAdjoint_besselInvPow (S : SpectralTriple A H) (s : ℝ) :
    IsSelfAdjoint (S.besselInvPow s) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (S.besselInvPow_nonneg s)).isSelfAdjoint

theorem norm_besselInvPow_le_one (S : SpectralTriple A H) (s : ℝ) :
    ‖S.besselInvPow s‖ ≤ 1 := by
  rw [besselInvPow]
  refine S.spectralPVM.norm_integral_le zero_le_one fun r ↦ ?_
  rw [besselInvPowSymbol_apply, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg r])
    (by linarith [le_max_right s 0])

@[simp]
theorem besselInvPow_zero (S : SpectralTriple A H) : S.besselInvPow 0 = 1 := by
  rw [besselInvPow, ← map_one S.spectralPVM.integral]
  congr 1; ext r; simp

/-- Semigroup law $(1 + D^2)^{-(s_1 + s_2)/2} = (1 + D^2)^{-s_1/2} (1 + D^2)^{-s_2/2}$ for
$s_1, s_2 \ge 0$. -/
theorem besselInvPow_add (S : SpectralTriple A H) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    S.besselInvPow (s₁ + s₂) = S.besselInvPow s₁ * S.besselInvPow s₂ := by
  rw [besselInvPow, besselInvPow, besselInvPow, ← map_mul]
  congr 1; ext r
  simp only [BoundedBorelFunction.mul_apply, besselInvPowSymbol_apply,
    max_eq_left hs₁, max_eq_left hs₂, max_eq_left (add_nonneg hs₁ hs₂)]
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 1 + r ^ 2)]
  congr 2; ring

/-- Identification $(1 + D^2)^{-1} = W_D$ (`S.resolventWeight`). -/
theorem besselInvPow_two_eq_resolventWeight (S : SpectralTriple A H) :
    S.besselInvPow 2 = S.resolventWeight := by
  have hI : (I : ℂ).im ≠ 0 := by simp
  have hnI : (-I : ℂ).im ≠ 0 := by simp
  rw [besselInvPow, spectralPVM_def, S.resolventWeight_eq_resolvent_neg_I_mul,
    ← LinearPMap.spectralPVM_resolvent S.isSelfAdjoint_dirac hnI,
    ← LinearPMap.spectralPVM_resolvent S.isSelfAdjoint_dirac hI, ← map_mul]
  congr 1; ext r
  simp only [besselInvPowSymbol_apply, BoundedBorelFunction.mul_apply,
    LinearPMap.resolventSymbol_apply]
  have hexp : -(max (2 : ℝ) 0) / 2 = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, Complex.ofReal_inv, ← mul_inv]
  congr 1
  rw [show (-I - (r : ℂ)) * (I - (r : ℂ)) = -(I * I) + (r : ℂ) ^ 2 by ring, I_mul_I, neg_neg]
  push_cast; rfl

/-- Positivity $0 \le e^{-t D^2}$. -/
theorem heatSemigroup_nonneg (S : SpectralTriple A H) (t : ℝ) : 0 ≤ S.heatSemigroup t := by
  rw [heatSemigroup]
  exact pvm_integral_nonneg_of_ae S.spectralPVM (heatSymbol t)
    (Eventually.of_forall fun r ↦ ⟨Real.exp (-(max t 0) * r ^ 2), (Real.exp_pos _).le, by simp⟩)

theorem norm_heatSemigroup_le_one (S : SpectralTriple A H) (t : ℝ) :
    ‖S.heatSemigroup t‖ ≤ 1 := by
  rw [heatSemigroup]
  refine S.spectralPVM.norm_integral_le zero_le_one fun r ↦ ?_
  rw [heatSymbol_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right t 0)) (sq_nonneg r))

/-- Identity $e^{-0 \cdot D^2} = I$. -/
@[simp]
theorem heatSemigroup_zero (S : SpectralTriple A H) : S.heatSemigroup 0 = 1 := by
  rw [heatSemigroup, ← map_one S.spectralPVM.integral]
  congr 1; ext r; simp

/-- Semigroup law $e^{-(t_1 + t_2) D^2} = e^{-t_1 D^2} e^{-t_2 D^2}$ for $t_1, t_2 \ge 0$. -/
theorem heatSemigroup_add (S : SpectralTriple A H) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    S.heatSemigroup (t₁ + t₂) = S.heatSemigroup t₁ * S.heatSemigroup t₂ := by
  rw [heatSemigroup, heatSemigroup, heatSemigroup, ← map_mul]
  congr 1; ext r
  simp only [BoundedBorelFunction.mul_apply, heatSymbol_apply,
    max_eq_left ht₁, max_eq_left ht₂, max_eq_left (add_nonneg ht₁ ht₂)]
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

end UniversalCalculus

/-! ### Section 3: Compact spectral triples, spectral gap, and negative/complex powers -/

section CompactCalculus

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma resolventWeight_apply_of_eigenvector (S : SpectralTriple A H)
    {x : S.dirac.domain} {c : ℝ} (hx : S.dirac x = (c : ℂ) • (x : H)) :
    S.resolventWeight (x : H) = (((1 + c ^ 2)⁻¹ : ℝ) : ℂ) • (x : H) := by
  rw [← S.besselInvPow_two_eq_resolventWeight, S.besselInvPow_apply_of_eigenvector 2 hx]
  have hexp : -(max (2 : ℝ) 0) / 2 = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]

private lemma finite_abs_eigenvalue_le {S : SpectralTriple A H} (hS : S.IsCompact)
    {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k : κ, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (R : ℝ) (hR : 0 ≤ R) : ({k : κ | |lam k| ≤ R}).Finite := by
  classical
  by_contra hinf
  change Set.Infinite _ at hinf
  let e : ℕ ↪ {k : κ | |lam k| ≤ R} := hinf.natEmbedding
  let u : ℕ → H := fun n ↦ b (e n).1
  obtain ⟨K, hK_comp, hWK⟩ := hS.isCompactOperator_resolventWeight.image_closedBall_subset_compact 1
  have hu_mem (n : ℕ) : S.resolventWeight (u n) ∈ K :=
    hWK ⟨u n, by simp [u, b.orthonormal.1 (e n).1], rfl⟩
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hu_mem
  have hcauchy := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq
  have hε : 0 < (1 + R ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨N, hN⟩ := hcauchy (1 + R ^ 2)⁻¹ hε
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  set k₁ : κ := (e (φ N)).1
  set k₂ : κ := (e (φ (N + 1))).1
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by
    have h1 : e (φ N) = e (φ (N + 1)) := Subtype.ext h
    have h2 : φ N = φ (N + 1) := e.injective h1
    exact (Nat.ne_of_lt (hφ_mono (Nat.lt_succ_self N))) h2
  obtain ⟨hk₁, he₁⟩ := heig k₁
  obtain ⟨hk₂, he₂⟩ := heig k₂
  have hW₁ : S.resolventWeight (b k₁) = (((1 + (lam k₁) ^ 2)⁻¹ : ℝ) : ℂ) • b k₁ :=
    resolventWeight_apply_of_eigenvector S he₁
  have hW₂ : S.resolventWeight (b k₂) = (((1 + (lam k₂) ^ 2)⁻¹ : ℝ) : ℂ) • b k₂ :=
    resolventWeight_apply_of_eigenvector S he₂
  set c₁ : ℝ := (1 + (lam k₁) ^ 2)⁻¹
  set c₂ : ℝ := (1 + (lam k₂) ^ 2)⁻¹
  have hc₁_ge : (1 + R ^ 2)⁻¹ ≤ c₁ := by
    refine inv_anti₀ (by positivity) (add_le_add le_rfl ?_)
    have habs : |lam k₁| ≤ R := (e (φ N)).2
    nlinarith [abs_nonneg (lam k₁), sq_abs (lam k₁)]
  have horth : ⟪b k₁, b k₂⟫_ℂ = 0 := by
    simpa [hk_ne] using orthonormal_iff_ite.mp b.orthonormal k₁ k₂
  have hnorm_sq : ‖(c₁ : ℂ) • b k₁ - (c₂ : ℂ) • b k₂‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, b.orthonormal.1 k₁, b.orthonormal.1 k₂,
      mul_one, mul_one, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
      RCLike.re_to_complex, Complex.zero_re, mul_zero, sub_zero, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hge : (1 + R ^ 2)⁻¹ ≤ dist (S.resolventWeight (u (φ N)))
      (S.resolventWeight (u (φ (N + 1)))) := by
    change (1 + R ^ 2)⁻¹ ≤ dist (S.resolventWeight (b k₁)) (S.resolventWeight (b k₂))
    rw [dist_eq_norm, hW₁, hW₂]
    refine (sq_le_sq₀ hε.le (norm_nonneg _)).mp ?_
    rw [hnorm_sq]
    nlinarith [sq_nonneg c₂, hc₁_ge]
  exact not_lt_of_ge hge hlt

private lemma spectralPVM_proj_Icc_eq_sum {S : SpectralTriple A H} (hS : S.IsCompact)
    {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k : κ, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (R : ℝ) (hR : 0 ≤ R) :
    S.spectralPVM.proj (Icc (-R) R) measurableSet_Icc =
      ∑ k ∈ (finite_abs_eigenvalue_le hS b lam heig R hR).toFinset,
        (innerSL ℂ (b k)).smulRight (b k) := by
  classical
  set F := (finite_abs_eigenvalue_le hS b lam heig R hR).toFinset
  refine clm_eq_of_hilbertBasis b fun j ↦ ?_
  obtain ⟨hj, hej⟩ := heig j
  rw [spectralPVM_def, LinearPMap.spectralPVM_proj_apply_of_eigenvector S.isSelfAdjoint_dirac
    measurableSet_Icc hej, sum_apply]
  have hmem : lam j ∈ Icc (-R) R ↔ j ∈ F := by
    rw [Set.mem_Icc, ← abs_le, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hsum : (∑ k ∈ F, ((innerSL ℂ (b k)).smulRight (b k)) (b j)) =
      ∑ k ∈ F, if k = j then b j else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    have ho := orthonormal_iff_ite.mp b.orthonormal k j
    rw [ho]; split_ifs with hkj
    · subst hkj; simp
    · simp
  rw [hsum, Finset.sum_ite_eq' F j]
  by_cases hjF : j ∈ F
  · rw [ite_eq_left (hmem.mpr hjF), ite_eq_left hjF]
  · rw [ite_eq_right (fun h ↦ hjF (hmem.mp h)), ite_eq_right hjF]

private lemma memWeakSchattenZero_proj_Icc {S : SpectralTriple A H} (hS : S.IsCompact)
    {R p : ℝ} (hR : 0 ≤ R) (hp : 0 < p) :
    (S.spectralPVM.proj (Icc (-R) R) measurableSet_Icc).MemWeakSchattenZero p := by
  obtain ⟨κ, b, lam, heig⟩ :=
    S.isSelfAdjoint_dirac.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hS
  rw [spectralPVM_proj_Icc_eq_sum hS b lam heig R hR]
  exact ContinuousLinearMap.MemWeakSchattenZero.sum hp fun k _ ↦
    ContinuousLinearMap.memWeakSchattenZero_of_rank_le hp (rank_smulRight_le_one _ _)

/-- For a compact spectral triple `S`, `S.kerProj` lies in every separable weak Schatten ideal
$\mathcal{L}_{p,\infty}^0(H)$ ($p > 0$). -/
theorem IsCompact.memWeakSchattenZero_kerProj {S : SpectralTriple A H} (hS : S.IsCompact)
    {p : ℝ} (hp : 0 < p) : S.kerProj.MemWeakSchattenZero p := by
  have h0 : ({0} : Set ℝ) = Icc (-0) 0 := by
    ext r
    simp only [Set.mem_singleton_iff, neg_zero, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
  rw [kerProj_def, S.spectralPVM.proj_congr h0 (measurableSet_singleton 0) measurableSet_Icc]
  exact memWeakSchattenZero_proj_Icc hS le_rfl hp

/-- For a compact spectral triple `S`, $\ker D$ is finite-dimensional. -/
theorem IsCompact.finiteDimensional_ker {S : SpectralTriple A H} (hS : S.IsCompact) :
    FiniteDimensional ℂ S.dirac.ker := by
  classical
  obtain ⟨κ, b, lam, heig⟩ :=
    S.isSelfAdjoint_dirac.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hS
  have h0 : ({0} : Set ℝ) = Icc (-0) 0 := by
    ext r
    simp only [Set.mem_singleton_iff, neg_zero, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
  set F := (finite_abs_eigenvalue_le hS b lam heig 0 le_rfl).toFinset
  have hker_eq : S.kerProj = ∑ k ∈ F, (innerSL ℂ (b k)).smulRight (b k) := by
    rw [kerProj_def, S.spectralPVM.proj_congr h0 (measurableSet_singleton 0) measurableSet_Icc]
    exact spectralPVM_proj_Icc_eq_sum hS b lam heig 0 le_rfl
  have hsub : S.dirac.ker ≤ Submodule.span ℂ (F.image b : Set H) := by
    intro x hx
    obtain ⟨y, hy_eq, hDy⟩ := LinearPMap.mem_ker_iff.mp hx
    have hev : S.dirac y = (Complex.ofReal (0 : ℝ)) • (y : H) := by rw [hDy]; simp
    have hproj : S.kerProj (y : H) = (y : H) := by
      rw [kerProj_def, spectralPVM_def,
        LinearPMap.spectralPVM_proj_apply_of_eigenvector S.isSelfAdjoint_dirac
          (measurableSet_singleton 0) hev,
        ite_eq_left (Set.mem_singleton (0 : ℝ))]
    rw [hy_eq, ← hproj, hker_eq, sum_apply]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem b hk)))
  have : FiniteDimensional ℂ (Submodule.span ℂ (F.image b : Set H)) :=
    FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

/-- Positive `(0, 1]`-capped **spectral gap lower bound**
$\delta_D = \min(1, \inf \{|\lambda| : \lambda \in \sigma(D) \setminus \{0\}\}) \in (0, 1]$
separating $0$ from the nonzero eigenvalues of a compact spectral triple `S` (equal to `1` when
all nonzero eigenvalues satisfy $|\lambda| \ge 1$ or $\sigma(D) \subseteq \{0\}$). -/
def spectralGap (S : SpectralTriple A H) (hS : S.IsCompact) : ℝ := by
  classical
  let hex :=
    S.isSelfAdjoint_dirac.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hS
  let κ := hex.choose
  let b := hex.choose_spec.choose
  let lam := hex.choose_spec.choose_spec.choose
  let heig := hex.choose_spec.choose_spec.choose_spec
  let F₁ := ((finite_abs_eigenvalue_le hS b lam heig 1 zero_le_one).toFinset.filter
    fun k : κ ↦ lam k ≠ 0).image (fun k : κ ↦ |lam k|)
  exact (insert (1 : ℝ) F₁).min' (Finset.insert_nonempty _ _)

/-- For any compact spectral triple `S`, `0 < S.spectralGap hS`. -/
theorem spectralGap_pos (S : SpectralTriple A H) (hS : S.IsCompact) :
    0 < S.spectralGap hS := by
  classical
  rw [spectralGap]
  refine (Finset.lt_min'_iff _ _).mpr fun r hr ↦ ?_
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact zero_lt_one
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr'
    exact abs_pos.mpr (Finset.mem_filter.mp hk).2

/-- Upper normalization `S.spectralGap hS ≤ 1`. -/
theorem spectralGap_le_one (S : SpectralTriple A H) (hS : S.IsCompact) :
    S.spectralGap hS ≤ 1 := by
  classical
  rw [spectralGap]
  exact Finset.min'_le _ 1 (Finset.mem_insert_self _ _)

/-- On a compact spectral triple, `P_D` vanishes on the punctured open interval
`(-δ_D, δ_D) \ {0}`. -/
theorem spectralPVM_proj_punctured_spectralGap_eq_zero (S : SpectralTriple A H)
    (hS : S.IsCompact) :
    S.spectralPVM.proj (Ioo (-(S.spectralGap hS)) (S.spectralGap hS) \ {0})
      (measurableSet_Ioo.diff (measurableSet_singleton 0)) = 0 := by
  classical
  let hex :=
    S.isSelfAdjoint_dirac.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hS
  set κ := hex.choose
  set b := hex.choose_spec.choose
  set lam := hex.choose_spec.choose_spec.choose
  have heig := hex.choose_spec.choose_spec.choose_spec
  have hgap_ge (k : κ) : lam k = 0 ∨ S.spectralGap hS ≤ |lam k| := by
    by_cases hk0 : lam k = 0
    · exact Or.inl hk0
    · right
      by_cases hk1 : |lam k| ≤ 1
      · rw [spectralGap]
        refine Finset.min'_le _ |lam k| (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨?_, hk0⟩, rfl⟩
        exact (Set.Finite.mem_toFinset _).mpr hk1
      · exact (S.spectralGap_le_one hS).trans (le_of_not_ge hk1)
  refine clm_eq_of_hilbertBasis b fun k ↦ ?_
  obtain ⟨hk, hek⟩ := heig k
  rw [spectralPVM_def, LinearPMap.spectralPVM_proj_apply_of_eigenvector S.isSelfAdjoint_dirac
    (measurableSet_Ioo.diff (measurableSet_singleton 0)) hek, zero_apply]
  have hnot : lam k ∉ Ioo (-(S.spectralGap hS)) (S.spectralGap hS) \ {0} := by
    rcases hgap_ge k with hk0 | hge
    · rintro ⟨-, hne⟩; exact hne hk0
    · rintro ⟨hIoo, -⟩; exact not_lt_of_ge hge (abs_lt.mpr hIoo)
  rw [ite_eq_right hnot]

/-- Almost-everywhere spectral-gap dichotomy: `r = 0 ∨ S.spectralGap hS ≤ |r|` holds
`S.spectralPVM`-almost everywhere. -/
theorem spectralPVM_ae_eq_zero_or_spectralGap_le (S : SpectralTriple A H) (hS : S.IsCompact) :
    ∀ᶠ r in S.spectralPVM.ae, r = 0 ∨ S.spectralGap hS ≤ |r| := by
  have hmem := (S.spectralPVM.proj_eq_zero_iff_compl_mem_ae
    (Ioo (-(S.spectralGap hS)) (S.spectralGap hS) \ {0})
    (measurableSet_Ioo.diff (measurableSet_singleton 0))).mp
      (S.spectralPVM_proj_punctured_spectralGap_eq_zero hS)
  filter_upwards [hmem] with r hr
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · right
    by_contra hlt
    push Not at hlt
    exact hr ⟨abs_lt.mp hlt, hr0⟩

private def absInvPowSymbol (δ : ℝ) (hδ : 0 < δ) (q : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if δ ≤ |r| then ((|r| ^ (-(max q 0)) : ℝ) : ℂ) else 0)
    (Measurable.ite (measurableSet_Ici.preimage continuous_abs.measurable)
      (Complex.continuous_ofReal.measurable.comp
        (continuous_abs.measurable.pow_const (-(max q 0))))
      measurable_const)
    ⟨δ ^ (-(max q 0)), Real.rpow_nonneg hδ.le _, fun r ↦ by
      split_ifs with hr
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg r) _)]
        exact Real.rpow_le_rpow_of_nonpos hδ hr (neg_nonpos.mpr (le_max_right q 0))
      · rw [norm_zero]; exact Real.rpow_nonneg hδ.le _⟩

@[simp]
private lemma absInvPowSymbol_apply (δ : ℝ) (hδ : 0 < δ) (q r : ℝ) :
    absInvPowSymbol δ hδ q r = if δ ≤ |r| then ((|r| ^ (-(max q 0)) : ℝ) : ℂ) else 0 := by
  rw [absInvPowSymbol, BoundedBorelFunction.ofFunction_apply]

/-- Bounded **negative real power** $|D|^{-q} \in \mathcal{B}(H)$ ($q \ge 0$, vanishing on $\ker D$,
clamped at $0$ for $q < 0$) of a compact spectral triple `S`. -/
def absDiracInvPow (S : SpectralTriple A H) (hS : S.IsCompact) (q : ℝ) : H →L[ℂ] H :=
  S.spectralPVM.integral (absInvPowSymbol (S.spectralGap hS) (S.spectralGap_pos hS) q)

private def absComplexPowSymbol (δ : ℝ) (hδ : 0 < δ) (z : ℂ) : BoundedBorelFunction ℝ :=
  let w : ℂ := { re := min z.re 0, im := z.im }
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if δ ≤ |r| then Complex.ofReal |r| ^ w else 0)
    (Measurable.ite (measurableSet_Ici.preimage continuous_abs.measurable)
      ((Complex.continuous_ofReal.measurable.comp continuous_abs.measurable).pow_const w)
      measurable_const)
    ⟨δ ^ (min z.re 0), Real.rpow_nonneg hδ.le _, fun r ↦ by
      split_ifs with hr
      · have hr_pos : 0 < |r| := hδ.trans_le hr
        have hw_re : w.re = min z.re 0 := rfl
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos w, hw_re]
        exact Real.rpow_le_rpow_of_nonpos hδ hr (min_le_right _ _)
      · rw [norm_zero]; exact Real.rpow_nonneg hδ.le _⟩

@[simp]
private lemma absComplexPowSymbol_apply (δ : ℝ) (hδ : 0 < δ) (z : ℂ) (r : ℝ) :
    absComplexPowSymbol δ hδ z r =
      if δ ≤ |r| then Complex.ofReal |r| ^ ({ re := min z.re 0, im := z.im } : ℂ) else 0 := by
  rw [absComplexPowSymbol, BoundedBorelFunction.ofFunction_apply]

/-- Bounded **nonpositive complex power** $|D|^z \in \mathcal{B}(H)$ ($\mathrm{Re}\,z \le 0$,
vanishing on $\ker D$) of a compact spectral triple `S`. -/
def absDiracComplexPow (S : SpectralTriple A H) (hS : S.IsCompact) (z : ℂ) : H →L[ℂ] H :=
  S.spectralPVM.integral (absComplexPowSymbol (S.spectralGap hS) (S.spectralGap_pos hS) z)

private def partialInvSymbol (δ : ℝ) (hδ : 0 < δ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if δ ≤ |r| then ((r⁻¹ : ℝ) : ℂ) else 0)
    (Measurable.ite (measurableSet_Ici.preimage continuous_abs.measurable)
      (Complex.continuous_ofReal.measurable.comp measurable_inv)
      measurable_const)
    ⟨δ⁻¹, inv_nonneg.mpr hδ.le, fun r ↦ by
      split_ifs with hr
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_inv]
        exact inv_anti₀ hδ hr
      · rw [norm_zero]; exact inv_nonneg.mpr hδ.le⟩

@[simp]
private lemma partialInvSymbol_apply (δ : ℝ) (hδ : 0 < δ) (r : ℝ) :
    partialInvSymbol δ hδ r = if δ ≤ |r| then ((r⁻¹ : ℝ) : ℂ) else 0 := by
  rw [partialInvSymbol, BoundedBorelFunction.ofFunction_apply]

/-- Bounded **partial inverse** $D^{-1} \in \mathcal{B}(H)$ (vanishing on $\ker D$) of a compact
spectral triple `S`. -/
def diracPartialInv (S : SpectralTriple A H) (hS : S.IsCompact) : H →L[ℂ] H :=
  S.spectralPVM.integral (partialInvSymbol (S.spectralGap hS) (S.spectralGap_pos hS))

/-- The **Birman–Schwinger sandwich** $|D|^{-q/2} T |D|^{-q/2} \in \mathcal{B}(H)$ ($q \ge 0$). -/
def birmanSchwingerSandwich (S : SpectralTriple A H) (hS : S.IsCompact) (q : ℝ)
    (T : H →L[ℂ] H) : H →L[ℂ] H :=
  S.absDiracInvPow hS (q / 2) * T * S.absDiracInvPow hS (q / 2)

theorem birmanSchwingerSandwich_def (S : SpectralTriple A H) (hS : S.IsCompact) (q : ℝ)
    (T : H →L[ℂ] H) :
    S.birmanSchwingerSandwich hS q T =
      S.absDiracInvPow hS (q / 2) * T * S.absDiracInvPow hS (q / 2) := by
  rw [birmanSchwingerSandwich]

@[simp, grind =]
theorem birmanSchwingerSandwich_apply (S : SpectralTriple A H) (hS : S.IsCompact) (q : ℝ)
    (T : H →L[ℂ] H) (x : H) :
    S.birmanSchwingerSandwich hS q T x =
      S.absDiracInvPow hS (q / 2) (T (S.absDiracInvPow hS (q / 2) x)) := by
  rw [birmanSchwingerSandwich_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- Normalization $|D|^0 = I - \Pi_0$. -/
@[simp]
theorem absDiracInvPow_zero (S : SpectralTriple A H) (hS : S.IsCompact) :
    S.absDiracInvPow hS 0 = 1 - S.kerProj := by
  rw [absDiracInvPow, kerProj_def, ← S.spectralPVM.integral_indicator (measurableSet_singleton 0),
    ← map_one S.spectralPVM.integral, ← map_sub]
  refine S.spectralPVM.integral_congr_ae ?_
  filter_upwards [S.spectralPVM_ae_eq_zero_or_spectralGap_le hS] with r hr
  have hδ : 0 < S.spectralGap hS := S.spectralGap_pos hS
  rcases hr with rfl | hge
  · simp [not_le.mpr hδ]
  · have hr0 : r ≠ 0 := fun h ↦ by subst h; simp [not_le.mpr hδ] at hge
    simp [hge, hr0]

/-- Positivity $0 \le |D|^{-q}$ for all $q \in \mathbb{R}$. -/
theorem absDiracInvPow_nonneg (S : SpectralTriple A H) (hS : S.IsCompact) (q : ℝ) :
    0 ≤ S.absDiracInvPow hS q := by
  rw [absDiracInvPow]
  exact pvm_integral_nonneg_of_ae S.spectralPVM _ (Eventually.of_forall fun r ↦ by
    by_cases hr : S.spectralGap hS ≤ |r|
    · exact ⟨|r| ^ (-(max q 0)), Real.rpow_nonneg (abs_nonneg r) _, by simp [hr]⟩
    · exact ⟨0, le_rfl, by simp [hr]⟩)

theorem isSelfAdjoint_absDiracInvPow (S : SpectralTriple A H) (hS : S.IsCompact) (q : ℝ) :
    IsSelfAdjoint (S.absDiracInvPow hS q) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (S.absDiracInvPow_nonneg hS q)).isSelfAdjoint

/-- Semigroup law $|D|^{-(q_1 + q_2)} = |D|^{-q_1} |D|^{-q_2}$ for $q_1, q_2 \ge 0$. -/
theorem absDiracInvPow_add (S : SpectralTriple A H) (hS : S.IsCompact) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    S.absDiracInvPow hS (q₁ + q₂) = S.absDiracInvPow hS q₁ * S.absDiracInvPow hS q₂ := by
  rw [absDiracInvPow, absDiracInvPow, absDiracInvPow, ← map_mul]
  congr 1; ext r
  simp only [BoundedBorelFunction.mul_apply, absInvPowSymbol_apply,
    max_eq_left hq₁, max_eq_left hq₂, max_eq_left (add_nonneg hq₁ hq₂)]
  split_ifs with hr
  · have hr_pos : 0 < |r| := (S.spectralGap_pos hS).trans_le hr
    rw [← Complex.ofReal_mul, ← Real.rpow_add hr_pos, neg_add]
  · simp

/-- Complex semigroup law $|D|^{z_1 + z_2} = |D|^{z_1} |D|^{z_2}$ for
$\mathrm{Re}\,z_1, \mathrm{Re}\,z_2 \le 0$. -/
theorem absDiracComplexPow_add (S : SpectralTriple A H) (hS : S.IsCompact) {z₁ z₂ : ℂ}
    (hz₁ : z₁.re ≤ 0) (hz₂ : z₂.re ≤ 0) :
    S.absDiracComplexPow hS (z₁ + z₂) =
      S.absDiracComplexPow hS z₁ * S.absDiracComplexPow hS z₂ := by
  rw [absDiracComplexPow, absDiracComplexPow, absDiracComplexPow, ← map_mul]
  congr 1; ext r
  simp only [BoundedBorelFunction.mul_apply, absComplexPowSymbol_apply,
    Complex.add_re, Complex.add_im, min_eq_left hz₁, min_eq_left hz₂,
    min_eq_left (add_nonpos hz₁ hz₂)]
  split_ifs with hr
  · have hr_pos : 0 < |r| := (S.spectralGap_pos hS).trans_le hr
    have hz_eq1 : ({ re := z₁.re, im := z₁.im } : ℂ) = z₁ := Complex.eta z₁
    have hz_eq2 : ({ re := z₂.re, im := z₂.im } : ℂ) = z₂ := Complex.eta z₂
    have hz_eq12 : ({ re := z₁.re + z₂.re, im := z₁.im + z₂.im } : ℂ) = z₁ + z₂ :=
      Complex.eta (z₁ + z₂)
    rw [hz_eq1, hz_eq2, hz_eq12]
    exact Complex.cpow_add z₁ z₂ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  · simp

/-- Compatibility $|D|^{-q} = |D|^{(-q : \mathbb{C})}$ for $q \ge 0$. -/
theorem absDiracComplexPow_neg_ofReal (S : SpectralTriple A H) (hS : S.IsCompact) {q : ℝ}
    (hq : 0 ≤ q) :
    S.absDiracComplexPow hS (-(q : ℂ)) = S.absDiracInvPow hS q := by
  rw [absDiracComplexPow, absDiracInvPow]
  congr 1; ext r
  simp only [absComplexPowSymbol_apply, absInvPowSymbol_apply, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, min_eq_left (neg_nonpos.mpr hq),
    max_eq_left hq]
  split_ifs with hr
  · have hr_pos : 0 < |r| := (S.spectralGap_pos hS).trans_le hr
    have h1 : ({ re := -q, im := 0 } : ℂ) = Complex.ofReal (-q) := by
      apply Complex.ext <;> simp
    rw [h1]
    exact (Complex.ofReal_cpow hr_pos.le (-q)).symm
  · rfl

/-- Factorization $D^{-1} = F |D|^{-1}$. -/
theorem diracPartialInv_eq_signOp_mul (S : SpectralTriple A H) (hS : S.IsCompact) :
    S.diracPartialInv hS = S.signOp * S.absDiracInvPow hS 1 := by
  rw [diracPartialInv, signOp_def, absDiracInvPow, ← map_mul]
  congr 1; ext r
  by_cases hr : S.spectralGap hS ≤ |r|
  · have hr0 : r ≠ 0 := by
      rintro rfl; exact (S.spectralGap_pos hS).not_ge (by simpa using hr)
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · rw [partialInvSymbol_apply, BoundedBorelFunction.mul_apply, signSymbol_apply,
        absInvPowSymbol_apply, ite_eq_left hr, ite_eq_left hr, ite_eq_right (not_lt.mpr hlt.le),
        ite_eq_left hlt, max_eq_left zero_le_one, Real.rpow_neg_one, abs_of_neg hlt, inv_neg]
      push_cast; ring
    · exact (hr0 rfl).elim
    · rw [partialInvSymbol_apply, BoundedBorelFunction.mul_apply, signSymbol_apply,
        absInvPowSymbol_apply, ite_eq_left hr, ite_eq_left hr, ite_eq_left hgt,
        max_eq_left zero_le_one, Real.rpow_neg_one, abs_of_pos hgt, one_mul]
  · simp [partialInvSymbol_apply, absInvPowSymbol_apply, hr]

/-- Commuted factorization $D^{-1} = |D|^{-1} F$. -/
theorem diracPartialInv_eq_mul_signOp (S : SpectralTriple A H) (hS : S.IsCompact) :
    S.diracPartialInv hS = S.absDiracInvPow hS 1 * S.signOp := by
  rw [S.diracPartialInv_eq_signOp_mul hS, signOp_def, absDiracInvPow, ← map_mul, ← map_mul]
  congr 1; exact mul_comm _ _

/-- For every $q > 0$ on a compact spectral triple `S`, $|D|^{-q}$ is a compact operator. -/
theorem isCompactOperator_absDiracInvPow (S : SpectralTriple A H) (hS : S.IsCompact)
    {q : ℝ} (hq : 0 < q) : IsCompactOperator (S.absDiracInvPow hS q) := by
  let Rseq : ℕ → H →L[ℂ] H := fun n ↦
    S.absDiracInvPow hS q *
      S.spectralPVM.proj (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) measurableSet_Icc
  have hcomp (n : ℕ) : IsCompactOperator (Rseq n) := by
    have hP : (S.spectralPVM.proj (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
        measurableSet_Icc).MemWeakSchatten 1 :=
      (memWeakSchattenZero_proj_Icc hS (by positivity) zero_lt_one).memWeakSchatten
    have hprod : (Rseq n).MemWeakSchatten 1 := by
      simpa [Rseq, ContinuousLinearMap.mul_def] using
        hP.comp_comp (S.absDiracInvPow hS q) (ContinuousLinearMap.id ℂ H)
    refine ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue ?_
    have hlim0 : (Rseq n).MemWeakSchattenZero 2 :=
      hprod.memWeakSchattenZero_of_lt one_lt_two
    have ht0 := (ContinuousLinearMap.memWeakSchattenZero_iff_tendsto_zero two_pos (Rseq n)).mp
      hlim0
    have hsq : Tendsto (fun k : ℕ ↦ ((Rseq n).singularValue k : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ ((Rseq n).singularValue k).coe_nonneg) (fun k ↦ ?_) ht0
      have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / (2 : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) (by norm_num)
      nlinarith [((Rseq n).singularValue k).coe_nonneg]
    exact NNReal.tendsto_coe.mp hsq
  have hlim : Tendsto Rseq atTop (𝓝 (S.absDiracInvPow hS q)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdecay : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-q))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hq).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdecay
    have hdiff : Rseq n - S.absDiracInvPow hS q =
        S.spectralPVM.integral (absInvPowSymbol (S.spectralGap hS) (S.spectralGap_pos hS) q *
          (BoundedBorelFunction.indicator (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
            measurableSet_Icc 1 - 1)) := by
      dsimp only [Rseq]
      rw [absDiracInvPow, ← S.spectralPVM.integral_indicator measurableSet_Icc,
        map_mul, map_sub, map_one S.spectralPVM.integral, mul_sub, mul_one]
    rw [hdiff]
    refine S.spectralPVM.norm_integral_le (Real.rpow_nonneg (by positivity) _) fun r ↦ ?_
    simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
      BoundedBorelFunction.one_apply, absInvPowSymbol_apply, max_eq_left hq.le]
    by_cases hr_in : r ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
    · rw [BoundedBorelFunction.indicator_apply, Set.indicator_of_mem hr_in,
        BoundedBorelFunction.one_apply, sub_self, mul_zero, norm_zero]
      exact Real.rpow_nonneg (by positivity) _
    · have hr_gt : (n : ℝ) + 1 < |r| := lt_of_not_ge (fun hle ↦ hr_in (abs_le.mp hle))
      simp only [BoundedBorelFunction.indicator_apply, Set.indicator_of_notMem hr_in, zero_sub,
        mul_neg, mul_one, norm_neg]
      split_ifs with hδ
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg r) _)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hr_gt.le (neg_nonpos.mpr hq.le)
      · rw [norm_zero]; exact Real.rpow_nonneg (by positivity) _
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hcomp)

end CompactCalculus

/-! ### Section 4: $p$-summability equivalences -/

section PSummability

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A spectral triple `S` is **weakly $p$-summable** (also called $(p,\infty)$- or
$p^+$-summable, $p > 0$) if `S` is compact and $(1 + D^2)^{-1/2} \in \mathcal{L}_{p,\infty}(H)$.
Note: this uses the weak Schatten ideal $\mathcal{L}_{p,\infty}(H)$ rather than the strong
Schatten class $\mathcal{L}_p(H)$. -/
def IsPSummable (S : SpectralTriple A H) (p : ℝ) : Prop :=
  S.IsCompact ∧ (S.besselInvPow 1).MemWeakSchatten p

theorem isPSummable_def (S : SpectralTriple A H) (p : ℝ) :
    S.IsPSummable p = (S.IsCompact ∧ (S.besselInvPow 1).MemWeakSchatten p) := by
  rw [IsPSummable]

@[grind =]
theorem isPSummable_iff (S : SpectralTriple A H) (p : ℝ) :
    S.IsPSummable p ↔ S.IsCompact ∧ (S.besselInvPow 1).MemWeakSchatten p := by
  rw [IsPSummable]

theorem IsPSummable.isCompact {S : SpectralTriple A H} {p : ℝ} (h : S.IsPSummable p) :
    S.IsCompact := h.1

theorem IsPSummable.pos {S : SpectralTriple A H} {p : ℝ} (h : S.IsPSummable p) : 0 < p :=
  h.2.pos

theorem IsPSummable.memWeakSchatten_besselInvPow_one {S : SpectralTriple A H} {p : ℝ}
    (h : S.IsPSummable p) : (S.besselInvPow 1).MemWeakSchatten p := h.2

/-- **Equivalence (a) $\Leftrightarrow$ (b):** for a compact spectral triple `S` and $p > 0$,
`S.IsPSummable p` holds iff `S.resolventWeight.MemWeakSchatten (p / 2)`. -/
theorem isPSummable_iff_resolventWeight_memWeakSchatten (S : SpectralTriple A H)
    (hS : S.IsCompact) {p : ℝ} (hp : 0 < p) :
    S.IsPSummable p ↔ S.resolventWeight.MemWeakSchatten (p / 2) := by
  rw [isPSummable_iff, and_iff_right hS,
    ContinuousLinearMap.memWeakSchatten_iff_weakSchattenENorm_ne_top,
    ContinuousLinearMap.memWeakSchatten_iff_weakSchattenENorm_ne_top]
  have hsq : S.resolventWeight =
      ContinuousLinearMap.adjoint (S.besselInvPow 1) ∘L S.besselInvPow 1 := by
    rw [(S.isSelfAdjoint_besselInvPow 1).adjoint_eq, ← ContinuousLinearMap.mul_def,
      ← S.besselInvPow_add zero_le_one zero_le_one, show (1 : ℝ) + 1 = 2 by norm_num,
      S.besselInvPow_two_eq_resolventWeight]
  rw [hsq, ContinuousLinearMap.weakSchattenENorm_adjoint_comp_self hp, pow_two]
  exact ⟨fun h ↦ ENNReal.mul_ne_top h h, fun h hx ↦ h (by simp [hx])⟩

private def besselToAbsFactor (δ : ℝ) (hδ : 0 < δ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if δ ≤ |r| then (((1 + r ^ 2) ^ ((1 : ℝ) / 2) / |r| : ℝ) : ℂ) else 0)
    (Measurable.ite (measurableSet_Ici.preimage continuous_abs.measurable)
      (Complex.continuous_ofReal.measurable.comp
        (((measurable_const.add (measurable_id.pow_const 2)).pow_const ((1 : ℝ) / 2)).div
          continuous_abs.measurable))
      measurable_const)
    ⟨δ⁻¹ + 1, add_nonneg (inv_nonneg.mpr hδ.le) zero_le_one, fun r ↦ by
      split_ifs with hr
      · have hr_pos : 0 < |r| := hδ.trans_le hr
        have hnum_le : (1 + r ^ 2) ^ ((1 : ℝ) / 2) ≤ 1 + |r| := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg r, sq_abs r]⟩
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg
          (by positivity) _) (abs_nonneg r))]
        calc (1 + r ^ 2) ^ ((1 : ℝ) / 2) / |r|
            ≤ (1 + |r|) / |r| := div_le_div_of_nonneg_right hnum_le hr_pos.le
          _ = |r|⁻¹ + 1 := by field_simp [hr_pos.ne']
          _ ≤ δ⁻¹ + 1 := add_le_add (inv_anti₀ hδ hr) le_rfl
      · rw [norm_zero]; exact add_nonneg (inv_nonneg.mpr hδ.le) zero_le_one⟩

@[simp]
private lemma besselToAbsFactor_apply (δ : ℝ) (hδ : 0 < δ) (r : ℝ) :
    besselToAbsFactor δ hδ r =
      if δ ≤ |r| then (((1 + r ^ 2) ^ ((1 : ℝ) / 2) / |r| : ℝ) : ℂ) else 0 := by
  rw [besselToAbsFactor, BoundedBorelFunction.ofFunction_apply]

private def absToBesselFactor (δ : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if δ ≤ |r| then ((|r| * (1 + r ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) else 0)
    (Measurable.ite (measurableSet_Ici.preimage continuous_abs.measurable)
      (Complex.continuous_ofReal.measurable.comp
        (continuous_abs.measurable.mul
          ((measurable_const.add (measurable_id.pow_const 2)).pow_const (-(1 : ℝ) / 2))))
      measurable_const)
    ⟨1, zero_le_one, fun r ↦ by
      split_ifs with hr
      · have hle : |r| ≤ (1 + r ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs r])
        rw [Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (abs_nonneg r) (Real.rpow_nonneg (by positivity) _))]
        calc |r| * (1 + r ^ 2) ^ (-(1 : ℝ) / 2)
            ≤ (1 + r ^ 2) ^ ((1 : ℝ) / 2) * (1 + r ^ 2) ^ (-(1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) _)
          _ = 1 := by
              rw [← Real.rpow_add (by positivity : 0 < 1 + r ^ 2)]
              norm_num
      · rw [norm_zero]; exact zero_le_one⟩

@[simp]
private lemma absToBesselFactor_apply (δ : ℝ) (r : ℝ) :
    absToBesselFactor δ r =
      if δ ≤ |r| then ((|r| * (1 + r ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) else 0 := by
  rw [absToBesselFactor, BoundedBorelFunction.ofFunction_apply]

/-- **Equivalence (a) $\Leftrightarrow$ (c):** for a compact spectral triple `S` and $p > 0$,
`S.IsPSummable p` holds iff `(S.absDiracInvPow hS 1).MemWeakSchatten p`. -/
theorem isPSummable_iff_absDiracInvPow_memWeakSchatten (S : SpectralTriple A H)
    (hS : S.IsCompact) {p : ℝ} (hp : 0 < p) :
    S.IsPSummable p ↔ (S.absDiracInvPow hS 1).MemWeakSchatten p := by
  rw [isPSummable_iff, and_iff_right hS]
  set δ := S.spectralGap hS
  have hδ : 0 < δ := S.spectralGap_pos hS
  constructor
  · intro hb
    have hfac : S.absDiracInvPow hS 1 =
        S.besselInvPow 1 * S.spectralPVM.integral (besselToAbsFactor δ hδ) := by
      rw [absDiracInvPow, besselInvPow, ← map_mul]
      congr 1; ext r
      rw [absInvPowSymbol_apply, BoundedBorelFunction.mul_apply, besselInvPowSymbol_apply,
        besselToAbsFactor_apply, max_eq_left zero_le_one]
      split_ifs with hr
      · rw [← Complex.ofReal_mul]
        congr 1
        have hpos : 0 < 1 + r ^ 2 := by positivity
        rw [mul_div_assoc', ← Real.rpow_add hpos]
        norm_num [Real.rpow_neg_one, div_eq_mul_inv]
      · simp
    rw [hfac]
    simpa [ContinuousLinearMap.mul_def] using
      hb.comp_comp (ContinuousLinearMap.id ℂ H) (S.spectralPVM.integral (besselToAbsFactor δ hδ))
  · intro ha
    have hfac : S.besselInvPow 1 =
        S.absDiracInvPow hS 1 * S.spectralPVM.integral (absToBesselFactor δ) + S.kerProj := by
      rw [besselInvPow, absDiracInvPow, kerProj_def,
        ← S.spectralPVM.integral_indicator (measurableSet_singleton 0), ← map_mul, ← map_add]
      refine S.spectralPVM.integral_congr_ae ?_
      filter_upwards [S.spectralPVM_ae_eq_zero_or_spectralGap_le hS] with r hr
      rw [besselInvPowSymbol_apply, BoundedBorelFunction.add_apply,
        BoundedBorelFunction.mul_apply, absInvPowSymbol_apply, absToBesselFactor_apply,
        max_eq_left zero_le_one]
      rcases hr with rfl | hge
      · have hnδ : ¬ S.spectralGap hS ≤ |(0 : ℝ)| := by simpa using not_le.mpr hδ
        have hnδ' : ¬ δ ≤ |(0 : ℝ)| := hnδ
        rw [ite_eq_right hnδ, zero_mul, zero_add,
          BoundedBorelFunction.indicator_apply, Set.indicator_of_mem (Set.mem_singleton 0),
          BoundedBorelFunction.one_apply]
        norm_num
      · have hr0 : r ≠ 0 := fun h ↦ by subst h; exact hδ.not_ge (hge.trans_eq (by simp))
        have hr_pos : 0 < |r| := hδ.trans_le hge
        have hge' : δ ≤ |r| := hge
        rw [ite_eq_left hge, ite_eq_left hge', BoundedBorelFunction.indicator_apply,
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hr0), add_zero,
          Real.rpow_neg_one, ← Complex.ofReal_mul]
        congr 1
        rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
    rw [hfac]
    have h1 : (S.absDiracInvPow hS 1 * S.spectralPVM.integral (absToBesselFactor δ)).MemWeakSchatten
        p := by
      simpa [ContinuousLinearMap.mul_def] using
        ha.comp_comp (ContinuousLinearMap.id ℂ H) (S.spectralPVM.integral (absToBesselFactor δ))
    exact h1.add (hS.memWeakSchattenZero_kerProj hp).memWeakSchatten

/-- Every $2$-summable spectral triple is $(2, \infty)$-summable in the Macaev–Dixmier sense. -/
theorem IsPSummable.isTwoInftySummable {S : SpectralTriple A H} (h : S.IsPSummable 2) :
    S.IsTwoInftySummable := by
  have hW : S.resolventWeight.MemWeakSchatten 1 := by
    have h2 := (S.isPSummable_iff_resolventWeight_memWeakSchatten h.isCompact two_pos).mp h
    simpa using h2
  exact S.isTwoInftySummable_iff.mpr ⟨h.isCompact, hW.mem_logarithmic⟩

end PSummability

end TauCeti.SpectralTriple

/-! ### Section 5: Diagonal power spectral triples on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

namespace NoncommutativeGeometry

section DiagonalPowerModels

private def diagPowerSeq (p : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 / p)

private lemma tendsto_diagPowerSeq {p : ℝ} (hp : 0 < p) :
    Tendsto (diagPowerSeq p) atTop atTop :=
  (tendsto_rpow_atTop (one_div_pos.mpr hp)).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

/-- The **diagonal power spectral triple** on $\ell^2(\mathbb{N}, \mathbb{C})$ with representation
$z \mapsto z I$ and eigenvalues $d_n = (n + 1)^{1/p}$ ($p > 0$). -/
def diagonalPowerSpectralTriple (p : ℝ) (hp : 0 < p) : SpectralTriple ℂ ℓ^2(ℕ, ℂ) :=
  diagonalSpectralTriple (tendsto_diagPowerSeq hp)

theorem isCompact_diagonalPowerSpectralTriple (p : ℝ) (hp : 0 < p) :
    (diagonalPowerSpectralTriple p hp).IsCompact := by
  rw [diagonalPowerSpectralTriple]
  exact isCompact_diagonalSpectralTriple (tendsto_diagPowerSeq hp)

@[simp]
theorem diagonalPowerSpectralTriple_rep_one (p : ℝ) (hp : 0 < p) :
    (diagonalPowerSpectralTriple p hp).rep 1 = 1 := by
  rw [diagonalPowerSpectralTriple]
  exact diagonalSpectralTriple_rep_one (tendsto_diagPowerSeq hp)

private lemma spectralPVM_integral_even_apply_single_diagonal {d : ℕ → ℝ}
    (hd_top : Tendsto d atTop atTop) (f : BoundedBorelFunction ℝ) (n : ℕ)
    (heven : ∀ r : ℝ, |r| = |d n| → f r = f (d n)) :
    (diagonalSpectralTriple hd_top).spectralPVM.integral f (lp.single 2 n (1 : ℂ)) =
      f (d n) • lp.single 2 n (1 : ℂ) := by
  set S := diagonalSpectralTriple hd_top
  set e : ℓ^2(ℕ, ℂ) := lp.single 2 n (1 : ℂ)
  set c : ℝ := (1 + (d n) ^ 2)⁻¹
  have hW : S.resolventWeight e = (c : ℂ) • e := by
    refine lp.ext (funext fun m ↦ ?_)
    rw [resolventWeight_diagonalSpectralTriple_apply hd_top e m, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ← Complex.ofReal_inv]
    by_cases hmn : m = n
    · subst hmn; rfl
    · have he0 : e m = 0 := by simp [e, lp.single_apply, hmn]
      rw [he0, mul_zero, mul_zero]
  set g : BoundedBorelFunction ℝ :=
    SpectralTriple.besselInvPowSymbol 2 - (c : ℂ) • (1 : BoundedBorelFunction ℝ)
  have hg0 : S.spectralPVM.integral g e = 0 := by
    have h1 : S.spectralPVM.integral (SpectralTriple.besselInvPowSymbol 2) = S.resolventWeight :=
      S.besselInvPow_two_eq_resolventWeight
    rw [show S.spectralPVM.integral g =
        S.spectralPVM.integral (SpectralTriple.besselInvPowSymbol 2) - (c : ℂ) • 1 by
        dsimp only [g]; rw [map_sub, map_smul, map_one],
      _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, h1, hW, sub_self]
  have hae_g := (S.spectralPVM.integral_apply_eq_zero_iff g e).mp hg0
  have hae_abs : ∀ᵐ r ∂(S.spectralPVM.diag e), |r| = |d n| := by
    filter_upwards [hae_g] with r hr
    have hsub : (((1 + r ^ 2) ^ (-(max (2 : ℝ) 0) / 2) : ℝ) : ℂ) - (c : ℂ) = 0 := by
      dsimp only [g] at hr
      rw [Pi.zero_apply, BoundedBorelFunction.sub_apply, BoundedBorelFunction.smul_apply,
        BoundedBorelFunction.one_apply, mul_one,
        SpectralTriple.besselInvPowSymbol_apply] at hr
      exact hr
    have hexp : -(max (2 : ℝ) 0) / 2 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one] at hsub
    have hinv : (1 + r ^ 2)⁻¹ = (1 + (d n) ^ 2)⁻¹ :=
      Complex.ofReal_injective (sub_eq_zero.mp hsub)
    have hsq : r ^ 2 = (d n) ^ 2 := by
      have := inv_inj.mp hinv; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]
  set h : BoundedBorelFunction ℝ := f - f (d n) • (1 : BoundedBorelFunction ℝ)
  have hh0 : S.spectralPVM.integral h e = 0 := by
    refine (S.spectralPVM.integral_apply_eq_zero_iff h e).mpr ?_
    filter_upwards [hae_abs] with r hr
    simp [h, heven r hr]
  rw [show S.spectralPVM.integral h = S.spectralPVM.integral f - f (d n) • 1 by
      dsimp only [h]; rw [map_sub, map_smul, map_one],
    _root_.sub_apply, _root_.smul_apply, one_apply_eq_self] at hh0
  exact sub_eq_zero.mp hh0

private lemma clm_eq_of_single_l2 {T₁ T₂ : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)}
    (h : ∀ k : ℕ, T₁ (lp.single 2 k (1 : ℂ)) = T₂ (lp.single 2 k (1 : ℂ))) : T₁ = T₂ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := (lp.hasSum_single (ENNReal.ofNat_ne_top (n := 2)) x).mapL T₁
  have h2 := (lp.hasSum_single (ENNReal.ofNat_ne_top (n := 2)) x).mapL T₂
  have heq : (fun k : ℕ ↦ T₁ (lp.single 2 k (x k))) = fun k : ℕ ↦ T₂ (lp.single 2 k (x k)) :=
    funext fun k ↦ by
      have hs : (lp.single 2 k (x k) : ℓ^2(ℕ, ℂ)) =
          x k • (lp.single 2 k (1 : ℂ) : ℓ^2(ℕ, ℂ)) := by
        refine lp.ext (funext fun m ↦ ?_)
        by_cases hmk : m = k <;> simp [lp.single_apply, hmk]
      rw [hs, map_smul, map_smul, h k]
  rw [heq] at h1
  exact h1.unique h2

private def diagAbsInvEntry (p q : ℝ) (n : ℕ) : ℝ≥0 :=
  ⟨((n : ℝ) + 1) ^ (-(q / p)), Real.rpow_nonneg (by positivity) _⟩

private lemma diagAbsInvEntry_coe (p q : ℝ) (n : ℕ) :
    (diagAbsInvEntry p q n : ℝ) = ((n : ℝ) + 1) ^ (-(q / p)) := rfl

private lemma antitone_diagAbsInvEntry {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Antitone (diagAbsInvEntry p q) := fun m n hmn ↦ by
  change ((n : ℝ) + 1) ^ (-(q / p)) ≤ ((m : ℝ) + 1) ^ (-(q / p))
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hmn 1) (neg_nonpos.mpr (div_nonneg hq hp.le))

/-- Explicit diagonal operator identification for $|D|^{-q}$ ($q \ge 0$) on
`diagonalPowerSpectralTriple p hp`. -/
theorem absDiracInvPow_diagonalPowerSpectralTriple_apply (p : ℝ) (hp : 0 < p)
    (hS : (diagonalPowerSpectralTriple p hp).IsCompact) {q : ℝ} (hq : 0 ≤ q)
    (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    ((diagonalPowerSpectralTriple p hp).absDiracInvPow hS q x) n =
      ((((n : ℝ) + 1) ^ (-(q / p)) : ℝ) : ℂ) * x n := by
  have hclm : (diagonalPowerSpectralTriple p hp).absDiracInvPow hS q =
      lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (antitone_diagAbsInvEntry hp hq)) := by
    refine clm_eq_of_single_l2 fun k ↦ ?_
    have hd_ge1 : 1 ≤ diagPowerSeq p k :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (one_div_nonneg.mpr hp.le)
    have hδ_le : (diagonalPowerSpectralTriple p hp).spectralGap hS ≤ |diagPowerSeq p k| :=
      ((diagonalPowerSpectralTriple p hp).spectralGap_le_one hS).trans
        (hd_ge1.trans (le_abs_self _))
    have hev := spectralPVM_integral_even_apply_single_diagonal (tendsto_diagPowerSeq hp)
      (SpectralTriple.absInvPowSymbol ((diagonalPowerSpectralTriple p hp).spectralGap hS)
        ((diagonalPowerSpectralTriple p hp).spectralGap_pos hS) q) k
      (fun r hr ↦ by simp [SpectralTriple.absInvPowSymbol_apply, hr])
    have hlhs : (diagonalPowerSpectralTriple p hp).absDiracInvPow hS q (lp.single 2 k 1) =
        (SpectralTriple.absInvPowSymbol ((diagonalPowerSpectralTriple p hp).spectralGap hS)
          ((diagonalPowerSpectralTriple p hp).spectralGap_pos hS) q) (diagPowerSeq p k) •
            lp.single 2 k 1 := by
      rw [SpectralTriple.absDiracInvPow]
      exact hev
    rw [hlhs, SpectralTriple.absInvPowSymbol_apply, ite_eq_left hδ_le, max_eq_left hq,
      abs_of_pos (zero_lt_one.trans_le hd_ge1), lp.diagonalCLM_single, lp.ofAntitone_apply,
      mul_one]
    refine lp.ext (funext fun m ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hmk : m = k
    · subst hmk
      rw [lp.single_apply, lp.single_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      congr 1
      rw [diagAbsInvEntry_coe]
      dsimp only [diagPowerSeq]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      congr 1; ring
    · simp [lp.single_apply, hmk]
  rw [hclm, lp.diagonalCLM_apply, lp.ofAntitone_apply]
  rfl

private def diagBesselEntry (p s : ℝ) (n : ℕ) : ℝ≥0 :=
  ⟨(1 + ((n : ℝ) + 1) ^ (2 / p)) ^ (-(s / 2)), Real.rpow_nonneg (by positivity) _⟩

private lemma diagBesselEntry_coe (p s : ℝ) (n : ℕ) :
    (diagBesselEntry p s n : ℝ) = (1 + ((n : ℝ) + 1) ^ (2 / p)) ^ (-(s / 2)) := rfl

private lemma antitone_diagBesselEntry {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) :
    Antitone (diagBesselEntry p s) := fun m n hmn ↦ by
  change (1 + ((n : ℝ) + 1) ^ (2 / p)) ^ (-(s / 2)) ≤
    (1 + ((m : ℝ) + 1) ^ (2 / p)) ^ (-(s / 2))
  refine Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add le_rfl ?_)
    (neg_nonpos.mpr (div_nonneg hs zero_le_two))
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hmn 1) (div_nonneg zero_le_two hp.le)

/-- Explicit diagonal operator identification for $(1 + D^2)^{-s/2}$ ($s \ge 0$) on
`diagonalPowerSpectralTriple p hp`. -/
theorem besselInvPow_diagonalPowerSpectralTriple_apply (p : ℝ) (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s)
    (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    ((diagonalPowerSpectralTriple p hp).besselInvPow s x) n =
      (((1 + ((n : ℝ) + 1) ^ (2 / p)) ^ (-(s / 2)) : ℝ) : ℂ) * x n := by
  have hclm : (diagonalPowerSpectralTriple p hp).besselInvPow s =
      lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (antitone_diagBesselEntry hp hs)) := by
    refine clm_eq_of_single_l2 fun k ↦ ?_
    have hev := spectralPVM_integral_even_apply_single_diagonal (tendsto_diagPowerSeq hp)
      (SpectralTriple.besselInvPowSymbol s) k
      (fun r hr ↦ by
        simp only [SpectralTriple.besselInvPowSymbol_apply]
        have hsq : r ^ 2 = (diagPowerSeq p k) ^ 2 := by
          rw [← sq_abs r, ← sq_abs (diagPowerSeq p k), hr]
        rw [hsq])
    have hlhs : (diagonalPowerSpectralTriple p hp).besselInvPow s (lp.single 2 k 1) =
        (SpectralTriple.besselInvPowSymbol s) (diagPowerSeq p k) • lp.single 2 k 1 := by
      rw [SpectralTriple.besselInvPow, diagonalPowerSpectralTriple]
      exact hev
    rw [hlhs, SpectralTriple.besselInvPowSymbol_apply, max_eq_left hs, lp.diagonalCLM_single,
      lp.ofAntitone_apply, mul_one]
    refine lp.ext (funext fun m ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hmk : m = k
    · subst hmk
      rw [lp.single_apply, lp.single_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      congr 1
      rw [diagBesselEntry_coe]
      dsimp only [diagPowerSeq]
      have hsq : (((m : ℝ) + 1) ^ (1 / p)) ^ 2 = ((m : ℝ) + 1) ^ (2 / p) := by
        rw [← Real.rpow_natCast (((m : ℝ) + 1) ^ (1 / p)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
        congr 1; push_cast; ring
      rw [hsq, neg_div]
      simp
    · simp [lp.single_apply, hmk]
  rw [hclm, lp.diagonalCLM_apply, lp.ofAntitone_apply]
  rfl

private def diagHeatEntry (p t : ℝ) (n : ℕ) : ℝ≥0 :=
  ⟨Real.exp (-t * ((n : ℝ) + 1) ^ (2 / p)), (Real.exp_pos _).le⟩

private lemma diagHeatEntry_coe (p t : ℝ) (n : ℕ) :
    (diagHeatEntry p t n : ℝ) = Real.exp (-t * ((n : ℝ) + 1) ^ (2 / p)) := rfl

private lemma antitone_diagHeatEntry {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    Antitone (diagHeatEntry p t) := fun m n hmn ↦ by
  change Real.exp (-t * ((n : ℝ) + 1) ^ (2 / p)) ≤ Real.exp (-t * ((m : ℝ) + 1) ^ (2 / p))
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr ht))
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hmn 1) (div_nonneg zero_le_two hp.le)

/-- Explicit diagonal operator identification for $e^{-t D^2}$ ($t \ge 0$) on
`diagonalPowerSpectralTriple p hp`. -/
theorem heatSemigroup_diagonalPowerSpectralTriple_apply (p : ℝ) (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t)
    (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    ((diagonalPowerSpectralTriple p hp).heatSemigroup t x) n =
      ((Real.exp (-t * ((n : ℝ) + 1) ^ (2 / p)) : ℝ) : ℂ) * x n := by
  have hclm : (diagonalPowerSpectralTriple p hp).heatSemigroup t =
      lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (antitone_diagHeatEntry hp ht)) := by
    refine clm_eq_of_single_l2 fun k ↦ ?_
    have hev := spectralPVM_integral_even_apply_single_diagonal (tendsto_diagPowerSeq hp)
      (SpectralTriple.heatSymbol t) k
      (fun r hr ↦ by
        simp only [SpectralTriple.heatSymbol_apply]
        have hsq : r ^ 2 = (diagPowerSeq p k) ^ 2 := by
          rw [← sq_abs r, ← sq_abs (diagPowerSeq p k), hr]
        rw [hsq])
    have hlhs : (diagonalPowerSpectralTriple p hp).heatSemigroup t (lp.single 2 k 1) =
        (SpectralTriple.heatSymbol t) (diagPowerSeq p k) • lp.single 2 k 1 := by
      rw [SpectralTriple.heatSemigroup, diagonalPowerSpectralTriple]
      exact hev
    rw [hlhs, SpectralTriple.heatSymbol_apply, max_eq_left ht, lp.diagonalCLM_single,
      lp.ofAntitone_apply, mul_one]
    refine lp.ext (funext fun m ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hmk : m = k
    · subst hmk
      rw [lp.single_apply, lp.single_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      congr 1
      rw [diagHeatEntry_coe]
      dsimp only [diagPowerSeq]
      have hsq : (((m : ℝ) + 1) ^ (1 / p)) ^ 2 = ((m : ℝ) + 1) ^ (2 / p) := by
        rw [← Real.rpow_natCast (((m : ℝ) + 1) ^ (1 / p)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
        congr 1; push_cast; ring
      rw [hsq]
      simp
    · simp [lp.single_apply, hmk]
  rw [hclm, lp.diagonalCLM_apply, lp.ofAntitone_apply]
  rfl

/-- Explicit evaluation of $|D|^z$ ($\mathrm{Re}\,z \le 0$) on standard basis vectors of
`diagonalPowerSpectralTriple p hp`. -/
theorem absDiracComplexPow_diagonalPowerSpectralTriple_single (p : ℝ) (hp : 0 < p)
    (hS : (diagonalPowerSpectralTriple p hp).IsCompact) {z : ℂ} (hz : z.re ≤ 0) (n : ℕ) :
    (diagonalPowerSpectralTriple p hp).absDiracComplexPow hS z (lp.single 2 n (1 : ℂ)) =
      (Complex.ofReal (((n : ℝ) + 1) ^ (1 / p)) ^ z) • lp.single 2 n (1 : ℂ) := by
  have hd_ge1 : 1 ≤ diagPowerSeq p n :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (one_div_nonneg.mpr hp.le)
  have hδ_le : (diagonalPowerSpectralTriple p hp).spectralGap hS ≤ |diagPowerSeq p n| :=
    ((diagonalPowerSpectralTriple p hp).spectralGap_le_one hS).trans
      (hd_ge1.trans (le_abs_self _))
  have hev := spectralPVM_integral_even_apply_single_diagonal (tendsto_diagPowerSeq hp)
    (SpectralTriple.absComplexPowSymbol ((diagonalPowerSpectralTriple p hp).spectralGap hS)
      ((diagonalPowerSpectralTriple p hp).spectralGap_pos hS) z) n
    (fun r hr ↦ by simp [SpectralTriple.absComplexPowSymbol_apply, hr])
  have hlhs : (diagonalPowerSpectralTriple p hp).absDiracComplexPow hS z
      (lp.single 2 n (1 : ℂ)) =
      (SpectralTriple.absComplexPowSymbol ((diagonalPowerSpectralTriple p hp).spectralGap hS)
        ((diagonalPowerSpectralTriple p hp).spectralGap_pos hS) z) (diagPowerSeq p n) •
          lp.single 2 n (1 : ℂ) := by
    rw [SpectralTriple.absDiracComplexPow]
    exact hev
  rw [hlhs, SpectralTriple.absComplexPowSymbol_apply, ite_eq_left hδ_le, min_eq_left hz,
    show ({ re := z.re, im := z.im } : ℂ) = z from Complex.eta z,
    abs_of_pos (zero_lt_one.trans_le hd_ge1)]
  rfl

/-- For every $p > 0$ and $q > 0$, $|D|^{-q}$ on `diagonalPowerSpectralTriple p hp` belongs to the
absolute Weyl class $|\mathcal{W}|_{p/q, \infty}$ with asymptotic Weyl limit $1$. -/
theorem memAbsWeylClass_absDiracInvPow_diagonalPowerSpectralTriple (p : ℝ) (hp : 0 < p)
    (hS : (diagonalPowerSpectralTriple p hp).IsCompact) {q : ℝ} (hq : 0 < q) :
    ((diagonalPowerSpectralTriple p hp).absDiracInvPow hS q).MemAbsWeylClass (p / q) ∧
      ((diagonalPowerSpectralTriple p hp).absDiracInvPow hS q).weylAbsLimit (p / q) = 1 := by
  have hclm : (diagonalPowerSpectralTriple p hp).absDiracInvPow hS q =
      lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (antitone_diagAbsInvEntry hp hq.le)) := by
    refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun n ↦ ?_)
    rw [absDiracInvPow_diagonalPowerSpectralTriple_apply p hp hS hq.le x n,
      lp.diagonalCLM_apply, lp.ofAntitone_apply]
    rfl
  refine ContinuousLinearMap.memAbsWeylClass_of_tendsto_succ (div_pos hp hq) ?_
  refine tendsto_const_nhds.congr fun n ↦ ?_
  rw [hclm, lp.singularValue_diagonalCLM_ofAntitone, diagAbsInvEntry_coe]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
    one_div_div, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]

/-- For every $p > 0$, `diagonalPowerSpectralTriple p hp` is $p$-summable. -/
theorem isPSummable_diagonalPowerSpectralTriple (p : ℝ) (hp : 0 < p) :
    (diagonalPowerSpectralTriple p hp).IsPSummable p := by
  have hS := isCompact_diagonalPowerSpectralTriple p hp
  rw [(diagonalPowerSpectralTriple p hp).isPSummable_iff_absDiracInvPow_memWeakSchatten hS hp]
  have hw := (memAbsWeylClass_absDiracInvPow_diagonalPowerSpectralTriple p hp hS zero_lt_one).1
  rw [div_one] at hw
  exact hw.memWeakSchatten

end DiagonalPowerModels

end NoncommutativeGeometry
