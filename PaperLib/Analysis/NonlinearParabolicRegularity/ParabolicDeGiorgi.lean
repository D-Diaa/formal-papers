module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.SpecificLimits.FastGeometric

/-!
# Parabolic Sobolev Embeddings, Quasilinear Caccioppoli Estimates, and De Giorgi Boundedness

This module develops the variational local regularity toolkit for quasilinear divergence-form
parabolic equations `∂_t u - div A(t, x, u, ∇_x u) = 0` on open subsets `Ω ⊆ E` of a
finite-dimensional real inner product space `E` equipped with an additive Haar measure `mu`:
parabolic critical exponents, `(p, λ, Λ)`-quasilinear flux structure, DiBenedetto's multiplicative
parabolic Gagliardo--Nirenberg--Sobolev embedding on `W1p0 mu Omega p` and space-time slabs,
Young-absorbed space-time Caccioppoli estimates, and quantitative concentric-cylinder De Giorgi
`L²`-to-`L^∞` local supremum bounds. All results are proved under standard Lean axioms.

## Main declarations

* `PDE.parabolicCriticalExponent`: the parabolic critical exponent `p * (n + q) / n` for
  `n ≥ 1` (`0` at `n = 0`).
* `PDE.HasQuasilinearPStructureOn`: `(p, λ, Λ)`-quasilinear coercivity and `(p - 1)`-growth
  of a space-time flux `A : ℝ → E → ℝ → E → E` on `Q ⊆ ℝ × E`.
* `PDE.hasQuasilinearPStructureOn_of_uniformlyEllipticOn`: bridge from uniformly elliptic matrix
  coefficient fields `UniformlyEllipticOn Q a lam Lam` (with `Matrix.toEuclideanCLM`) to
  `PDE.HasQuasilinearPStructureOn` at `p = 2`.
* `PDE.lintegral_rpow_value_le_parabolicCriticalExponent`: single time-slice multiplicative
  Gagliardo--Nirenberg--Sobolev inequality on `W1p0 mu Omega p`.
* `PDE.lintegral_slab_rpow_value_le_mul_lintegral_gradient` and
  `PDE.lintegral_slab_rpow_value_le_mul_lintegral_gradient_of_aemeasurable`: space-time
  slab multiplicative Sobolev embedding on `I × Ω`.
* `PDE.lintegral_slab_rpow_value_le_rpow_add_lintegral_gradient`: unconditional space-time
  slab additive-energy power bound on `I × Ω`.
* `PDE.quasilinearCaccioppoliConst`: explicit Caccioppoli constant
  `(p - 1) ^ (p - 1) * (2 / λ) ^ (p - 1) * Λ ^ p`.
* `PDE.HasQuasilinearPStructureOn.flux_lower_bound`: pointwise Young-absorbed flux lower
  bound for general `(p, λ, Λ)`-quasilinear operators.
* `PDE.HasQuasilinearPStructureOn.spaceTime_caccioppoli_le`: integrated space-time
  Caccioppoli energy estimate on `(t₁, t₂) × Ω`.
* `PDE.truncationEnergySq`, `PDE.truncationEnergySq_eq_eLpNorm_toReal_sq`,
  `PDE.deGiorgiSupremumShift`, and `PDE.deGiorgiSupremumShift_parabolic_kappa`: `L²`
  upper-truncation energy, `MeasureTheory.eLpNorm` bridge at exponent `2`, and explicit De Giorgi
  supremum shift.
* `PDE.truncationEnergySq_eq_zero_and_ae_le_add_deGiorgiSupremumShift` and
  `PDE.ae_le_add_deGiorgiSupremumShift`: quantitative concentric-cylinder De Giorgi local
  `L^∞` supremum theorem.
* `PDE.truncationEnergySq_le_div_rpow_mul_setIntegral` and
  `PDE.ae_le_add_deGiorgiSupremumShift_of_parabolicCriticalExponent`: Chebyshev--power
  level-set bridge and parabolic critical-exponent specialization `qCrit = 2 * (n + 2) / n`.
* `PDE.pLaplaceFlux`, `PDE.exists_hasQuasilinearPStructureOn_and_exists_not`, and
  `PDE.exists_active_parabolic_deGiorgi_supremum_witness`: domain-authentic non-vacuity and
  separation witnesses.
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Module Set TopologicalSpace
open TauCeti (W1p W1p0)
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Parabolic critical exponent and quasilinear `p`-structure -/

/-- The parabolic critical exponent `p * (n + q) / n` in spatial dimension `n ≥ 1` (and `0` when
`n = 0`), governing the space-time integrability gain from `L^p(I; W^{1,p}_0(Ω))` and
`L^∞(I; L^q(Ω))`. -/
def parabolicCriticalExponent (n : ℕ) (p q : ℝ) : ℝ :=
  if n = 0 then 0 else p * ((n : ℝ) + q) / (n : ℝ)

/-- Definitional unfolding of `parabolicCriticalExponent n p q`. -/
theorem parabolicCriticalExponent_def (n : ℕ) (p q : ℝ) :
    parabolicCriticalExponent n p q = if n = 0 then 0 else p * ((n : ℝ) + q) / (n : ℝ) := by
  rfl

/-- In spatial dimension `n = 0`, `parabolicCriticalExponent 0 p q` evaluates to `0`. -/
@[simp, grind =]
theorem parabolicCriticalExponent_zero_left (p q : ℝ) :
    parabolicCriticalExponent 0 p q = 0 := by
  simp [parabolicCriticalExponent]

/-- In positive spatial dimension `n ≠ 0`, `parabolicCriticalExponent n p q = p * (n + q) / n`. -/
theorem parabolicCriticalExponent_of_ne_zero {n : ℕ} (hn : n ≠ 0) (p q : ℝ) :
    parabolicCriticalExponent n p q = p * ((n : ℝ) + q) / (n : ℝ) := by
  simp [parabolicCriticalExponent, hn]

/-- Decomposition `parabolicCriticalExponent n p q = p + p * q / n` for `n ≠ 0`. -/
theorem parabolicCriticalExponent_eq_add_mul_div {n : ℕ} (hn : n ≠ 0) (p q : ℝ) :
    parabolicCriticalExponent n p q = p + p * q / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [parabolicCriticalExponent_of_ne_zero hn]
  field_simp

/-- At slice integrability `q = 2` and spatial dimension `n ≠ 0`, the parabolic critical exponent is
`p * (n + 2) / n`. -/
theorem parabolicCriticalExponent_two_right {n : ℕ} (hn : n ≠ 0) (p : ℝ) :
    parabolicCriticalExponent n p 2 = p * ((n : ℝ) + 2) / (n : ℝ) :=
  parabolicCriticalExponent_of_ne_zero hn p 2

/-- At `p = 2` and `q = 2` in spatial dimension `n ≠ 0`, the parabolic critical exponent is the
classical Ladyzhenskaya--DiBenedetto exponent `2 * (n + 2) / n`. -/
theorem parabolicCriticalExponent_two_two {n : ℕ} (hn : n ≠ 0) :
    parabolicCriticalExponent n 2 2 = 2 * ((n : ℝ) + 2) / (n : ℝ) :=
  parabolicCriticalExponent_of_ne_zero hn 2 2

/-- For `0 < n`, `0 < p`, and `0 < q`, the parabolic critical exponent strictly exceeds `p`. -/
theorem lt_parabolicCriticalExponent {n : ℕ} {p q : ℝ} (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) :
    p < parabolicCriticalExponent n p q := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [parabolicCriticalExponent_eq_add_mul_div hn.ne']
  linarith [div_pos (mul_pos hp hq) hn_real]

/-- Positivity of `parabolicCriticalExponent n p q` for `0 < n`, `0 < p`, and `0 ≤ q`. -/
theorem parabolicCriticalExponent_pos {n : ℕ} {p q : ℝ} (hn : 0 < n) (hp : 0 < p) (hq : 0 ≤ q) :
    0 < parabolicCriticalExponent n p q := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [parabolicCriticalExponent_eq_add_mul_div hn.ne']
  linarith [div_nonneg (mul_nonneg hp.le hq) hn_real.le]

section QuasilinearStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonlinear flux field `A : ℝ → E → ℝ → E → E` satisfies `(p, lam, Lam)`-quasilinear structure
on a space-time set `Q ⊆ ℝ × E` if `1 < p`, `0 < lam ≤ Lam`, and for every `(t, x) ∈ Q`, `r ∈ ℝ`,
and `ξ ∈ E`, one has coercivity `lam * ‖ξ‖ ^ p ≤ ⟪A t x r ξ, ξ⟫_ℝ` and `(p - 1)`-growth
`‖A t x r ξ‖ ≤ Lam * ‖ξ‖ ^ (p - 1)`. -/
def HasQuasilinearPStructureOn (Q : Set (ℝ × E)) (A : ℝ → E → ℝ → E → E)
    (p lam Lam : ℝ) : Prop :=
  1 < p ∧ 0 < lam ∧ lam ≤ Lam ∧
    ∀ ⦃t : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Q → ∀ (r : ℝ) (ξ : E),
      lam * ‖ξ‖ ^ p ≤ ⟪A t x r ξ, ξ⟫_ℝ ∧ ‖A t x r ξ‖ ≤ Lam * ‖ξ‖ ^ (p - 1)

/-- Definitional unfolding of `HasQuasilinearPStructureOn Q A p lam Lam`. -/
theorem hasQuasilinearPStructureOn_def (Q : Set (ℝ × E)) (A : ℝ → E → ℝ → E → E)
    (p lam Lam : ℝ) :
    HasQuasilinearPStructureOn Q A p lam Lam =
      (1 < p ∧ 0 < lam ∧ lam ≤ Lam ∧
        ∀ ⦃t : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Q → ∀ (r : ℝ) (ξ : E),
          lam * ‖ξ‖ ^ p ≤ ⟪A t x r ξ, ξ⟫_ℝ ∧ ‖A t x r ξ‖ ≤ Lam * ‖ξ‖ ^ (p - 1)) := by
  rfl

/-- Characterization of `HasQuasilinearPStructureOn Q A p lam Lam` as the conjunction of
`1 < p`, `0 < lam ≤ Lam`, and pointwise coercivity and `(p - 1)`-growth bounds on `Q`. -/
@[grind =]
theorem hasQuasilinearPStructureOn_iff {Q : Set (ℝ × E)} {A : ℝ → E → ℝ → E → E}
    {p lam Lam : ℝ} :
    HasQuasilinearPStructureOn Q A p lam Lam ↔
      1 < p ∧ 0 < lam ∧ lam ≤ Lam ∧
        ∀ ⦃t : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Q → ∀ (r : ℝ) (ξ : E),
          lam * ‖ξ‖ ^ p ≤ ⟪A t x r ξ, ξ⟫_ℝ ∧ ‖A t x r ξ‖ ≤ Lam * ‖ξ‖ ^ (p - 1) := by
  rfl

namespace HasQuasilinearPStructureOn

variable {Q Q' : Set (ℝ × E)} {A : ℝ → E → ℝ → E → E} {p lam Lam : ℝ}

/-- The integrability exponent `p` of a `(p, lam, Lam)`-quasilinear flux satisfies `1 < p`. -/
theorem one_lt_exp (h : HasQuasilinearPStructureOn Q A p lam Lam) : 1 < p := h.1

/-- The coercivity constant `lam` of a `(p, lam, Lam)`-quasilinear flux is strictly positive. -/
theorem lower_pos (h : HasQuasilinearPStructureOn Q A p lam Lam) : 0 < lam := h.2.1

/-- The coercivity constant `lam` is at most the growth constant `Lam`. -/
theorem lower_le_upper (h : HasQuasilinearPStructureOn Q A p lam Lam) : lam ≤ Lam := h.2.2.1

/-- The growth constant `Lam` of a `(p, lam, Lam)`-quasilinear flux is strictly positive. -/
theorem upper_pos (h : HasQuasilinearPStructureOn Q A p lam Lam) : 0 < Lam :=
  h.lower_pos.trans_le h.lower_le_upper

/-- Pointwise `p`-coercivity `lam * ‖ξ‖ ^ p ≤ ⟪A t x r ξ, ξ⟫_ℝ` at `(t, x) ∈ Q`. -/
theorem coercive (h : HasQuasilinearPStructureOn Q A p lam Lam) {t : ℝ} {x : E}
    (htx : (t, x) ∈ Q) (r : ℝ) (ξ : E) :
    lam * ‖ξ‖ ^ p ≤ ⟪A t x r ξ, ξ⟫_ℝ :=
  (h.2.2.2 htx r ξ).1

/-- Pointwise `(p - 1)`-growth bound `‖A t x r ξ‖ ≤ Lam * ‖ξ‖ ^ (p - 1)` at `(t, x) ∈ Q`. -/
theorem norm_le (h : HasQuasilinearPStructureOn Q A p lam Lam) {t : ℝ} {x : E}
    (htx : (t, x) ∈ Q) (r : ℝ) (ξ : E) :
    ‖A t x r ξ‖ ≤ Lam * ‖ξ‖ ^ (p - 1) :=
  (h.2.2.2 htx r ξ).2

/-- A `(p, lam, Lam)`-quasilinear flux vanishes at zero gradient `ξ = 0` on `Q`. -/
theorem apply_zero (h : HasQuasilinearPStructureOn Q A p lam Lam) {t : ℝ} {x : E}
    (htx : (t, x) ∈ Q) (r : ℝ) :
    A t x r 0 = 0 := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr h.one_lt_exp.ne'
  have hle := h.norm_le htx r 0
  rw [norm_zero, Real.zero_rpow hp1, mul_zero] at hle
  exact norm_le_zero_iff.mp hle

/-- Restriction of `(p, lam, Lam)`-quasilinear structure to a space-time subset `Q' ⊆ Q`. -/
theorem mono_set (h : HasQuasilinearPStructureOn Q A p lam Lam) (hsub : Q' ⊆ Q) :
    HasQuasilinearPStructureOn Q' A p lam Lam :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ htx ↦ h.2.2.2 (hsub htx)⟩

/-- Relaxation of `(p, lam, Lam)`-quasilinear structure to weaker structure constants
`0 < lam' ≤ lam` and `Lam ≤ Lam'`. -/
theorem mono_constants (h : HasQuasilinearPStructureOn Q A p lam Lam) {lam' Lam' : ℝ}
    (hlam' : 0 < lam') (hle_lam : lam' ≤ lam) (hle_Lam : Lam ≤ Lam') :
    HasQuasilinearPStructureOn Q A p lam' Lam' := by
  refine ⟨h.1, hlam', hle_lam.trans (h.lower_le_upper.trans hle_Lam), fun t x htx r ξ ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hle_lam (by positivity)).trans (h.coercive htx r ξ)
  · exact (h.norm_le htx r ξ).trans (mul_le_mul_of_nonneg_right hle_Lam (by positivity))

end HasQuasilinearPStructureOn

end QuasilinearStructure

/-- Every uniformly elliptic matrix coefficient field `a` on `Q` induces a `(2, lam, Lam)`-
quasilinear flux `(t, x, r, ξ) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (a (t, x)) ξ` on `Q`. -/
theorem hasQuasilinearPStructureOn_of_uniformlyEllipticOn
    {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Set (ℝ × EuclideanSpace ℝ n)}
    {a : ℝ × EuclideanSpace ℝ n → Matrix n n ℝ} {lam Lam : ℝ}
    (ha : TauCeti.PDE.UniformlyEllipticOn Q a lam Lam) :
    HasQuasilinearPStructureOn Q
      (fun t x _ ξ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (a (t, x)) ξ) 2 lam Lam := by
  refine ⟨one_lt_two, ha.pos, ha.le, fun t x htx _ ξ ↦ ⟨?_, ?_⟩⟩
  · rw [Real.rpow_two, real_inner_comm, Matrix.inner_toEuclideanCLM,
      ← Matrix.toQuadraticForm'_apply]
    exact ha.lower_bound htx ξ
  · rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact (TauCeti.PDE.norm_toEuclideanCLM_apply_le (a (t, x)) ξ).trans
      (mul_le_mul_of_nonneg_right (ha.opNorm_matrixBilinearForm_le htx) (norm_nonneg ξ))

/-! ### Multiplicative parabolic Gagliardo--Nirenberg--Sobolev embedding -/

section ParabolicSobolev

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

private theorem lintegral_rpow_enorm_gradient_eq (hp_top : p ≠ ∞) (u : W1p mu Omega p) :
    ∫⁻ x in Omega, ‖W1p.gradient u x‖ₑ ^ p.toReal ∂mu = ‖W1p.gradient u‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [MeasureTheory.Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

end

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Single time-slice multiplicative parabolic Gagliardo--Nirenberg--Sobolev bound: if `1 ≤ p`,
`pstar ≠ ∞`, and `pstar⁻¹ + n⁻¹ = p⁻¹` (`n = finrank ℝ E`), then for every `0 < q` and every
`v ∈ W^{1,p}_0(Ω, mu)`, the `L^r` integral at `r = parabolicCriticalExponent n p.toReal q` is
controlled by `C_{n,p} ^ p * (∫_Ω ‖∇v‖ ^ p) * (∫_Ω |v| ^ q) ^ (p / n)`. -/
theorem lintegral_rpow_value_le_parabolicCriticalExponent
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {q : ℝ} (hq : 0 < q) (v : W1p0 mu Omega p) :
    ∫⁻ x in Omega, ‖W1p.value (v : W1p mu Omega p) x‖ₑ ^
        parabolicCriticalExponent (finrank ℝ E) p.toReal q ∂mu ≤
      (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal *
        (∫⁻ x in Omega, ‖W1p.gradient (v : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu) *
        (∫⁻ x in Omega, ‖W1p.value (v : W1p mu Omega p) x‖ₑ ^ q ∂mu) ^
          (p.toReal / (finrank ℝ E : ℝ)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hn_ne : finrank ℝ E ≠ 0 := TauCeti.ne_zero_of_inv_add_inv_eq_inv hp0 hexp
  have hn_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
  have hp_top : p ≠ ∞ := TauCeti.ne_top_of_inv_add_inv_eq_inv hexp
  have hpstar0 : pstar ≠ 0 := (zero_lt_one.trans_le (TauCeti.one_le_of_inv_add_eq_inv hexp)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpstar_pos : 0 < pstar.toReal := ENNReal.toReal_pos hpstar0 hpstar
  set θ₁ : ℝ := p.toReal / pstar.toReal
  set θ₂ : ℝ := p.toReal / (finrank ℝ E : ℝ)
  have hθ₁ : 0 ≤ θ₁ := div_nonneg hp_pos.le hpstar_pos.le
  have hθ₂ : 0 ≤ θ₂ := div_nonneg hp_pos.le hn_pos.le
  have hθ_sum : θ₁ + θ₂ = 1 := by
    simp only [θ₁, θ₂, div_eq_mul_inv, ← mul_add,
      TauCeti.toReal_inv_add_inv_eq_inv hp0 hexp, mul_inv_cancel₀ hp_pos.ne']
  set ν := mu.restrict Omega
  set u : E → ℝ := ⇑(W1p.value (v : W1p mu Omega p))
  have hu_meas : AEMeasurable (fun x ↦ ‖u x‖ₑ) ν :=
    (Lp.aestronglyMeasurable (W1p.value (v : W1p mu Omega p))).eNorm
  have hr_eq : parabolicCriticalExponent (finrank ℝ E) p.toReal q =
      pstar.toReal * θ₁ + q * θ₂ := by
    rw [parabolicCriticalExponent_of_ne_zero hn_ne]
    have hpstar_ne : pstar.toReal ≠ 0 := hpstar_pos.ne'
    have hn_ne_real : (finrank ℝ E : ℝ) ≠ 0 := hn_pos.ne'
    simp only [θ₁, θ₂]
    field_simp
  have hpt : ∀ x, ‖u x‖ₑ ^ parabolicCriticalExponent (finrank ℝ E) p.toReal q =
      (‖u x‖ₑ ^ pstar.toReal) ^ θ₁ * (‖u x‖ₑ ^ q) ^ θ₂ := fun x ↦ by
    rw [hr_eq, ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hpstar_pos.le hθ₁)
      (mul_nonneg hq.le hθ₂), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := ν)
    (hu_meas.pow_const pstar.toReal) (hu_meas.pow_const q) hθ₁ hθ₂ hθ_sum
  have heLp_pstar : (∫⁻ x, ‖u x‖ₑ ^ pstar.toReal ∂ν) ^ θ₁ = eLpNorm u pstar ν ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar0 hpstar (Lp.aestronglyMeasurable _),
      ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hsob := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient hpstar hexp
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 v.2)
  have hsob_pow : eLpNorm u pstar ν ^ p.toReal ≤
      (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal *
        (∫⁻ x in Omega, ‖W1p.gradient (v : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu) := by
    calc eLpNorm u pstar ν ^ p.toReal
        ≤ ((SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) *
            ‖W1p.gradient (v : W1p mu Omega p)‖ₑ) ^ p.toReal :=
          ENNReal.rpow_le_rpow hsob hp_pos.le
      _ = (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal *
            (∫⁻ x in Omega, ‖W1p.gradient (v : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, lintegral_rpow_enorm_gradient_eq hp_top]
  rw [lintegral_congr hpt]
  refine hholder.trans ?_
  rw [heLp_pstar]
  gcongr

private theorem mul_rpow_le_add_rpow_one_add (M G : ℝ≥0∞) {θ : ℝ} (hθ : 0 ≤ θ) :
    M ^ θ * G ≤ (M + G) ^ (1 + θ) := by
  calc M ^ θ * G
      ≤ (M + G) ^ θ * (M + G) ^ (1 : ℝ) := by
        rw [ENNReal.rpow_one]
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = (M + G) ^ (1 + θ) := by
        rw [← ENNReal.rpow_add_of_nonneg θ 1 hθ zero_le_one, add_comm θ 1]

private theorem slab_lintegral_eq_zero_of_const_eq_zero (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {q : ℝ} (hq : 0 < q)
    (I : Set ℝ) (v : ℝ → W1p0 mu Omega p)
    (hC : (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal = 0) :
    ∫⁻ t in I, (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^
      parabolicCriticalExponent (finrank ℝ E) p.toReal q ∂mu) = 0 := by
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t ↦ le_antisymm ?_ zero_le)
  simpa [hC] using lintegral_rpow_value_le_parabolicCriticalExponent hpstar hexp hq (v t)

/-- Space-time slab multiplicative parabolic Gagliardo--Nirenberg--Sobolev inequality for a finite
uniform slice `L^q` bound `Mq ≠ ∞` and an arbitrary family `v : ℝ → W^{1,p}_0(Ω, mu)`. -/
theorem lintegral_slab_rpow_value_le_mul_lintegral_gradient
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {q : ℝ} (hq : 0 < q) {I : Set ℝ} {v : ℝ → W1p0 mu Omega p} {Mq : ℝ≥0∞}
    (hMq_top : Mq ≠ ∞)
    (hMq : ∀ᵐ t ∂volume.restrict I,
      (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^ q ∂mu) ≤ Mq) :
    ∫⁻ t in I, (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^
        parabolicCriticalExponent (finrank ℝ E) p.toReal q ∂mu) ≤
      (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal *
        Mq ^ (p.toReal / (finrank ℝ E : ℝ)) *
        ∫⁻ t in I, (∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos hp0 (TauCeti.ne_top_of_inv_add_inv_eq_inv hexp)
  set θ : ℝ := p.toReal / (finrank ℝ E : ℝ)
  have hθ : 0 ≤ θ := div_nonneg hp_pos.le (Nat.cast_nonneg _)
  set C : ℝ≥0∞ := (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal
  have hCM_top : C * Mq ^ θ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hθ hMq_top)
  have hae : ∀ᵐ t ∂volume.restrict I,
      (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^
          parabolicCriticalExponent (finrank ℝ E) p.toReal q ∂mu) ≤
      (C * Mq ^ θ) *
        (∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu) := by
    filter_upwards [hMq] with t ht
    calc (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^
            parabolicCriticalExponent (finrank ℝ E) p.toReal q ∂mu)
        ≤ C * (∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu) *
            (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^ q ∂mu) ^ θ :=
          lintegral_rpow_value_le_parabolicCriticalExponent hpstar hexp hq (v t)
      _ ≤ C * (∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu) *
            Mq ^ θ := by gcongr
      _ = (C * Mq ^ θ) *
            (∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu) := by ring
  exact (lintegral_mono_ae hae).trans_eq (lintegral_const_mul' (C * Mq ^ θ) _ hCM_top)

/-- Space-time slab multiplicative parabolic Gagliardo--Nirenberg--Sobolev inequality valid for all
`Mq ∈ [0, ∞]` when the slice gradient energy is almost-everywhere measurable on `I`. -/
theorem lintegral_slab_rpow_value_le_mul_lintegral_gradient_of_aemeasurable
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {q : ℝ} (hq : 0 < q) {I : Set ℝ} {v : ℝ → W1p0 mu Omega p} {Mq : ℝ≥0∞}
    (hg : AEMeasurable
      (fun t ↦ ∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu)
      (volume.restrict I))
    (hMq : ∀ᵐ t ∂volume.restrict I,
      (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^ q ∂mu) ≤ Mq) :
    ∫⁻ t in I, (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^
        parabolicCriticalExponent (finrank ℝ E) p.toReal q ∂mu) ≤
      (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal *
        Mq ^ (p.toReal / (finrank ℝ E : ℝ)) *
        ∫⁻ t in I, (∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu) := by
  by_cases hMq_top : Mq = ∞
  · subst hMq_top
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    have hn_pos : (0 : ℝ) < (finrank ℝ E : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (TauCeti.ne_zero_of_inv_add_inv_eq_inv hp0 hexp))
    have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos hp0 (TauCeti.ne_top_of_inv_add_inv_eq_inv hexp)
    have hθ_pos : 0 < p.toReal / (finrank ℝ E : ℝ) := div_pos hp_pos hn_pos
    set C : ℝ≥0∞ := (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal
    set G : ℝ≥0∞ := ∫⁻ t in I,
      (∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu)
    by_cases hC : C = 0
    · simp [slab_lintegral_eq_zero_of_const_eq_zero hpstar hexp hq I v hC]
    · by_cases hG : G = 0
      · have hae0 : (fun t ↦ ∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^
            parabolicCriticalExponent (finrank ℝ E) p.toReal q ∂mu) =ᵐ[volume.restrict I] 0 := by
          filter_upwards [(lintegral_eq_zero_iff' hg).mp hG] with t ht0
          simpa [ht0] using lintegral_rpow_value_le_parabolicCriticalExponent hpstar hexp hq (v t)
        simp [lintegral_eq_zero_of_ae_eq_zero hae0]
      · rw [ENNReal.top_rpow_of_pos hθ_pos, ENNReal.mul_top hC, ENNReal.top_mul hG]
        exact le_top
  · exact lintegral_slab_rpow_value_le_mul_lintegral_gradient hpstar hexp hq hMq_top hMq

/-- Unconditional space-time slab parabolic Gagliardo--Nirenberg--Sobolev power bound: for any
time set `I ⊆ ℝ`, any family `v : ℝ → W^{1,p}_0(Ω, mu)`, and any `Mq ∈ [0, ∞]` bounding the slice
`L^q` integrals a.e. on `I`, the `L^r(I × Ω)` integral is bounded by
`C_{n,p} ^ p * (Mq + ∫_I ∫_Ω ‖∇v(t)‖ ^ p) ^ (1 + p / n)`. -/
theorem lintegral_slab_rpow_value_le_rpow_add_lintegral_gradient
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {q : ℝ} (hq : 0 < q) {I : Set ℝ} {v : ℝ → W1p0 mu Omega p} {Mq : ℝ≥0∞}
    (hMq : ∀ᵐ t ∂volume.restrict I,
      (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^ q ∂mu) ≤ Mq) :
    ∫⁻ t in I, (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^
        parabolicCriticalExponent (finrank ℝ E) p.toReal q ∂mu) ≤
      (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal *
        (Mq + ∫⁻ t in I,
          (∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu)) ^
          (1 + p.toReal / (finrank ℝ E : ℝ)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos hp0 (TauCeti.ne_top_of_inv_add_inv_eq_inv hexp)
  set θ : ℝ := p.toReal / (finrank ℝ E : ℝ)
  have hθ : 0 ≤ θ := div_nonneg hp_pos.le (Nat.cast_nonneg _)
  set C : ℝ≥0∞ := (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞) ^ p.toReal
  set G : ℝ≥0∞ := ∫⁻ t in I,
    (∫⁻ x in Omega, ‖W1p.gradient (v t : W1p mu Omega p) x‖ₑ ^ p.toReal ∂mu)
  by_cases hMq_top : Mq = ∞
  · subst hMq_top
    by_cases hC : C = 0
    · simp [slab_lintegral_eq_zero_of_const_eq_zero hpstar hexp hq I v hC]
    · have h1θ : 0 < 1 + θ := by linarith
      rw [top_add, ENNReal.top_rpow_of_pos h1θ, ENNReal.mul_top hC]
      exact le_top
  · calc ∫⁻ t in I, (∫⁻ x in Omega, ‖W1p.value (v t : W1p mu Omega p) x‖ₑ ^
            parabolicCriticalExponent (finrank ℝ E) p.toReal q ∂mu)
        ≤ C * Mq ^ θ * G :=
          lintegral_slab_rpow_value_le_mul_lintegral_gradient hpstar hexp hq hMq_top hMq
      _ = C * (Mq ^ θ * G) := by ring
      _ ≤ C * (Mq + G) ^ (1 + θ) := by
          gcongr
          exact mul_rpow_le_add_rpow_one_add Mq G hθ

end ParabolicSobolev

/-! ### Quasilinear Young absorption and space-time Caccioppoli estimate -/

/-- Explicit Young-absorption Caccioppoli constant
`(p - 1) ^ (p - 1) * (2 / lam) ^ (p - 1) * Lam ^ p` for `(p, lam, Lam)`-quasilinear operators. -/
def quasilinearCaccioppoliConst (p lam Lam : ℝ) : ℝ :=
  (p - 1) ^ (p - 1) * (2 / lam) ^ (p - 1) * Lam ^ p

/-- Definitional unfolding of `quasilinearCaccioppoliConst p lam Lam`. -/
theorem quasilinearCaccioppoliConst_def (p lam Lam : ℝ) :
    quasilinearCaccioppoliConst p lam Lam =
      (p - 1) ^ (p - 1) * (2 / lam) ^ (p - 1) * Lam ^ p := by
  rfl

/-- At `p = 2`, `quasilinearCaccioppoliConst 2 lam Lam` simplifies to `2 * Lam ^ 2 / lam`. -/
@[simp, grind =]
theorem quasilinearCaccioppoliConst_two (lam Lam : ℝ) :
    quasilinearCaccioppoliConst 2 lam Lam = 2 * Lam ^ 2 / lam := by
  rw [quasilinearCaccioppoliConst]
  norm_num
  ring

/-- Positivity of `quasilinearCaccioppoliConst p lam Lam` when `1 < p`, `0 < lam`, and `0 < Lam`. -/
theorem quasilinearCaccioppoliConst_pos {p lam Lam : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hLam : 0 < Lam) :
    0 < quasilinearCaccioppoliConst p lam Lam := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [quasilinearCaccioppoliConst]
  positivity

/-- Nonnegativity of `quasilinearCaccioppoliConst p lam Lam` when `1 < p`, `0 < lam`, and
`0 ≤ Lam`. -/
theorem quasilinearCaccioppoliConst_nonneg {p lam Lam : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) :
    0 ≤ quasilinearCaccioppoliConst p lam Lam := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 ≤ p := by linarith
  rw [quasilinearCaccioppoliConst]
  positivity

section Caccioppoli

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positivity of `quasilinearCaccioppoliConst` extracted directly from
`HasQuasilinearPStructureOn`. -/
theorem HasQuasilinearPStructureOn.quasilinearCaccioppoliConst_pos
    {Q : Set (ℝ × E)} {A : ℝ → E → ℝ → E → E} {p lam Lam : ℝ}
    (hA : HasQuasilinearPStructureOn Q A p lam Lam) :
    0 < quasilinearCaccioppoliConst p lam Lam :=
  PDE.quasilinearCaccioppoliConst_pos hA.one_lt_exp hA.lower_pos hA.upper_pos

/-- Pointwise Young-absorbed flux lower bound for `(p, lam, Lam)`-quasilinear operators:
`lam / 2 * ζ ^ p * ‖ξ‖ ^ p - C_{p,lam,Lam} * w ^ p * ‖η‖ ^ p ≤ ζ ^ p * ⟪A t x r ξ, ξ⟫_ℝ +
p * ζ ^ (p - 1) * w * ⟪A t x r ξ, η⟫_ℝ` for all `(t, x) ∈ Q`, `r ∈ ℝ`, `ξ, η ∈ E`, and
`ζ, w ≥ 0`. -/
theorem HasQuasilinearPStructureOn.flux_lower_bound
    {Q : Set (ℝ × E)} {A : ℝ → E → ℝ → E → E} {p lam Lam : ℝ}
    (hA : HasQuasilinearPStructureOn Q A p lam Lam)
    {t : ℝ} {x : E} (htx : (t, x) ∈ Q) (r : ℝ) (ξ η : E)
    {ζ w : ℝ} (hζ : 0 ≤ ζ) (hw : 0 ≤ w) :
    lam / 2 * ζ ^ p * ‖ξ‖ ^ p - quasilinearCaccioppoliConst p lam Lam * w ^ p * ‖η‖ ^ p ≤
      ζ ^ p * ⟪A t x r ξ, ξ⟫_ℝ + p * ζ ^ (p - 1) * w * ⟪A t x r ξ, η⟫_ℝ := by
  have hp : 1 < p := hA.one_lt_exp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlam : 0 < lam := hA.lower_pos
  have hLam : 0 < Lam := hA.upper_pos
  have hcoer : lam * ζ ^ p * ‖ξ‖ ^ p ≤ ζ ^ p * ⟪A t x r ξ, ξ⟫_ℝ := by
    have hc := mul_le_mul_of_nonneg_left (hA.coercive htx r ξ) (Real.rpow_nonneg hζ p)
    linarith
  have hcs : -(p * Lam * ζ ^ (p - 1) * ‖ξ‖ ^ (p - 1) * w * ‖η‖) ≤
      p * ζ ^ (p - 1) * w * ⟪A t x r ξ, η⟫_ℝ := by
    have hin : -(‖A t x r ξ‖ * ‖η‖) ≤ ⟪A t x r ξ, η⟫_ℝ :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have hgr : ‖A t x r ξ‖ * ‖η‖ ≤ Lam * ‖ξ‖ ^ (p - 1) * ‖η‖ :=
      mul_le_mul_of_nonneg_right (hA.norm_le htx r ξ) (norm_nonneg η)
    have hmul := mul_le_mul_of_nonneg_left ((neg_le_neg hgr).trans hin)
      (by positivity : 0 ≤ p * ζ ^ (p - 1) * w)
    linarith
  set α : ℝ := p * lam / (2 * (p - 1))
  have hα : 0 < α := by positivity
  set X : ℝ := α ^ ((p - 1) / p) * (ζ ^ (p - 1) * ‖ξ‖ ^ (p - 1))
  set Y : ℝ := p * Lam * α ^ (-(p - 1) / p) * (w * ‖η‖)
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hXY : X * Y = p * Lam * ζ ^ (p - 1) * ‖ξ‖ ^ (p - 1) * w * ‖η‖ := by
    have hα_canc : α ^ ((p - 1) / p) * α ^ (-(p - 1) / p) = 1 := by
      rw [← Real.rpow_add hα, show (p - 1) / p + -(p - 1) / p = 0 by ring, Real.rpow_zero]
    calc X * Y = p * Lam * (α ^ ((p - 1) / p) * α ^ (-(p - 1) / p)) *
            ζ ^ (p - 1) * ‖ξ‖ ^ (p - 1) * w * ‖η‖ := by ring
      _ = p * Lam * ζ ^ (p - 1) * ‖ξ‖ ^ (p - 1) * w * ‖η‖ := by rw [hα_canc]; ring
  set w₁ : ℝ := (p - 1) / p
  set w₂ : ℝ := 1 / p
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hw_sum : w₁ + w₂ = 1 := by simp only [w₁, w₂]; field_simp; ring
  set P₁ : ℝ := X ^ (p / (p - 1))
  set P₂ : ℝ := Y ^ p
  have hP₁0 : 0 ≤ P₁ := by positivity
  have hP₂0 : 0 ≤ P₂ := by positivity
  have hP₁_rpow : P₁ ^ w₁ = X := by
    simp only [P₁, w₁, ← Real.rpow_mul hX0]
    rw [show p / (p - 1) * ((p - 1) / p) = 1 by field_simp, Real.rpow_one]
  have hP₂_rpow : P₂ ^ w₂ = Y := by
    simp only [P₂, w₂, ← Real.rpow_mul hY0]
    rw [show p * (1 / p) = 1 by field_simp, Real.rpow_one]
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hP₁0 hP₂0 hw_sum
  rw [hP₁_rpow, hP₂_rpow, hXY] at hyoung
  have hP₁_eval : w₁ * P₁ = lam / 2 * ζ ^ p * ‖ξ‖ ^ p := by
    have hα_p : (α ^ ((p - 1) / p)) ^ (p / (p - 1)) = α := by
      rw [← Real.rpow_mul hα.le, show (p - 1) / p * (p / (p - 1)) = 1 by field_simp, Real.rpow_one]
    simp only [P₁, X, w₁]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), hα_p, ← Real.rpow_mul hζ,
      ← Real.rpow_mul (norm_nonneg ξ), show (p - 1) * (p / (p - 1)) = p by field_simp]
    simp only [α]
    field_simp
  have hP₂_eval : w₂ * P₂ = quasilinearCaccioppoliConst p lam Lam * w ^ p * ‖η‖ ^ p := by
    have hα_neg : (α ^ (-(p - 1) / p)) ^ p = (2 * (p - 1) / (p * lam)) ^ (p - 1) := by
      rw [← Real.rpow_mul hα.le, show -(p - 1) / p * p = -(p - 1) by field_simp,
        Real.rpow_neg hα.le, ← Real.inv_rpow hα.le]
      simp only [α, inv_div]
    have hfrac : (2 * (p - 1) / (p * lam)) ^ (p - 1) =
        (p - 1) ^ (p - 1) * (2 / lam) ^ (p - 1) / p ^ (p - 1) := by
      rw [show 2 * (p - 1) / (p * lam) = (p - 1) * (2 / lam) / p by ring,
        Real.div_rpow (by positivity) hp0.le, Real.mul_rpow hp1.le (by positivity)]
    have hp_canc : (1 / p) * p ^ p / p ^ (p - 1) = 1 := by
      have hp_split : p ^ p = p * p ^ (p - 1) := by
        calc p ^ p = p ^ (1 + (p - 1)) := by rw [add_sub_cancel]
          _ = p * p ^ (p - 1) := by rw [Real.rpow_add hp0, Real.rpow_one]
      have hp_pow_ne : p ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
      rw [hp_split]
      field_simp
    simp only [P₂, Y, w₂]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hp0.le hLam.le,
      Real.mul_rpow hw (norm_nonneg η), hα_neg, hfrac, quasilinearCaccioppoliConst]
    calc 1 / p * (p ^ p * Lam ^ p * ((p - 1) ^ (p - 1) * (2 / lam) ^ (p - 1) / p ^ (p - 1)) *
            (w ^ p * ‖η‖ ^ p))
        = ((1 / p) * p ^ p / p ^ (p - 1)) *
            ((p - 1) ^ (p - 1) * (2 / lam) ^ (p - 1) * Lam ^ p * w ^ p * ‖η‖ ^ p) := by ring
      _ = (p - 1) ^ (p - 1) * (2 / lam) ^ (p - 1) * Lam ^ p * w ^ p * ‖η‖ ^ p := by
          rw [hp_canc, one_mul]
  linarith

/-- Integrated space-time Caccioppoli energy estimate on `(t₁, t₂) × Ω`: combining the weak
subsolution energy balance on `[t₁, τ] × Ω` (`τ ∈ [t₁, t₂]`) with pointwise Young absorption yields
control of both the slice `L²` term at `τ` and the space-time gradient `L^p` term on `(t₁, τ) × Ω`
by the spatial cutoff gradient and time-derivative integrals over `(t₁, t₂) × Ω`. -/
theorem HasQuasilinearPStructureOn.spaceTime_caccioppoli_le
    [MeasurableSpace E] {mu : Measure E} {Omega : Set E} (hOmega : MeasurableSet Omega)
    {Q : Set (ℝ × E)} {A : ℝ → E → ℝ → E → E} {p lam Lam t₁ t₂ : ℝ}
    (hA : HasQuasilinearPStructureOn Q A p lam Lam) (hQ : Ioo t₁ t₂ ×ˢ Omega ⊆ Q)
    {u w ζ ζt : ℝ × E → ℝ} {ξ η : ℝ × E → E}
    (hζ : ∀ z ∈ Ioo t₁ t₂ ×ˢ Omega, 0 ≤ ζ z) (hw : ∀ z ∈ Ioo t₁ t₂ ×ˢ Omega, 0 ≤ w z)
    (hint_grad : IntegrableOn (fun z ↦ ζ z ^ p * ‖ξ z‖ ^ p)
      (Ioo t₁ t₂ ×ˢ Omega) (volume.prod mu))
    (hint_cut : IntegrableOn (fun z ↦ w z ^ p * ‖η z‖ ^ p)
      (Ioo t₁ t₂ ×ˢ Omega) (volume.prod mu))
    (hint_flux : IntegrableOn (fun z ↦ ζ z ^ p * ⟪A z.1 z.2 (u z) (ξ z), ξ z⟫_ℝ +
        p * ζ z ^ (p - 1) * w z * ⟪A z.1 z.2 (u z) (ξ z), η z⟫_ℝ)
      (Ioo t₁ t₂ ×ˢ Omega) (volume.prod mu))
    (hint_time : IntegrableOn (fun z ↦ ζ z ^ (p - 1) * |ζt z| * w z ^ 2)
      (Ioo t₁ t₂ ×ˢ Omega) (volume.prod mu))
    (hbal : ∀ τ ∈ Icc t₁ t₂,
      (1 / 2 : ℝ) * (∫ x in Omega, ζ (τ, x) ^ p * w (τ, x) ^ 2 ∂mu) +
        (∫ z in Ioo t₁ τ ×ˢ Omega, (ζ z ^ p * ⟪A z.1 z.2 (u z) (ξ z), ξ z⟫_ℝ +
          p * ζ z ^ (p - 1) * w z * ⟪A z.1 z.2 (u z) (ξ z), η z⟫_ℝ) ∂(volume.prod mu)) ≤
        p / 2 * ∫ z in Ioo t₁ τ ×ˢ Omega, ζ z ^ (p - 1) * |ζt z| * w z ^ 2 ∂(volume.prod mu))
    {τ : ℝ} (hτ : τ ∈ Icc t₁ t₂) :
    (1 / 2 : ℝ) * (∫ x in Omega, ζ (τ, x) ^ p * w (τ, x) ^ 2 ∂mu) +
      lam / 2 * (∫ z in Ioo t₁ τ ×ˢ Omega, ζ z ^ p * ‖ξ z‖ ^ p ∂(volume.prod mu)) ≤
      quasilinearCaccioppoliConst p lam Lam *
        (∫ z in Ioo t₁ t₂ ×ˢ Omega, w z ^ p * ‖η z‖ ^ p ∂(volume.prod mu)) +
      p / 2 *
        (∫ z in Ioo t₁ t₂ ×ˢ Omega, ζ z ^ (p - 1) * |ζt z| * w z ^ 2 ∂(volume.prod mu)) := by
  set Qτ : Set (ℝ × E) := Ioo t₁ τ ×ˢ Omega
  set Q₁₂ : Set (ℝ × E) := Ioo t₁ t₂ ×ˢ Omega
  have hsub : Qτ ⊆ Q₁₂ := prod_mono (Ioo_subset_Ioo_right hτ.2) Subset.rfl
  have hmeas_τ : MeasurableSet Qτ := measurableSet_Ioo.prod hOmega
  have hmeas₁₂ : MeasurableSet Q₁₂ := measurableSet_Ioo.prod hOmega
  set C : ℝ := quasilinearCaccioppoliConst p lam Lam
  have hgrad_τ : IntegrableOn (fun z ↦ lam / 2 * (ζ z ^ p * ‖ξ z‖ ^ p)) Qτ (volume.prod mu) :=
    (hint_grad.mono_set hsub).const_mul (lam / 2)
  have hcut_τ : IntegrableOn (fun z ↦ C * (w z ^ p * ‖η z‖ ^ p)) Qτ (volume.prod mu) :=
    (hint_cut.mono_set hsub).const_mul C
  have hsub_int : IntegrableOn
      (fun z ↦ lam / 2 * (ζ z ^ p * ‖ξ z‖ ^ p) - C * (w z ^ p * ‖η z‖ ^ p))
      Qτ (volume.prod mu) := hgrad_τ.sub hcut_τ
  have hint_lb := setIntegral_mono_on hsub_int (hint_flux.mono_set hsub) hmeas_τ fun z hz ↦ by
    have hz₁₂ : z ∈ Q₁₂ := hsub hz
    have hfl := hA.flux_lower_bound (hQ hz₁₂) (u z) (ξ z) (η z) (hζ z hz₁₂) (hw z hz₁₂)
    linarith
  rw [integral_sub hgrad_τ hcut_τ, integral_const_mul, integral_const_mul] at hint_lb
  have hcut_mono : (∫ z in Qτ, w z ^ p * ‖η z‖ ^ p ∂(volume.prod mu)) ≤
      ∫ z in Q₁₂, w z ^ p * ‖η z‖ ^ p ∂(volume.prod mu) := by
    refine setIntegral_mono_set hint_cut ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem hmeas₁₂] with z hz
    exact mul_nonneg (Real.rpow_nonneg (hw z hz) p) (Real.rpow_nonneg (norm_nonneg _) p)
  have htime_mono : (∫ z in Qτ, ζ z ^ (p - 1) * |ζt z| * w z ^ 2 ∂(volume.prod mu)) ≤
      ∫ z in Q₁₂, ζ z ^ (p - 1) * |ζt z| * w z ^ 2 ∂(volume.prod mu) := by
    refine setIntegral_mono_set hint_time ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem hmeas₁₂] with z hz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hζ z hz) _) (abs_nonneg _)) (sq_nonneg _)
  have hC_mul := mul_le_mul_of_nonneg_left hcut_mono hA.quasilinearCaccioppoliConst_pos.le
  have hp_mul :=
    mul_le_mul_of_nonneg_left htime_mono (half_pos (zero_lt_one.trans hA.one_lt_exp)).le
  linarith [hbal τ hτ]

end Caccioppoli

/-! ### Quantitative parabolic De Giorgi local `L^∞` supremum bound -/

section DeGiorgiSupremum

variable {Z : Type*} [MeasurableSpace Z]

/-- The `L²` upper-truncation energy `∫ z in s, max (u z - k) 0 ^ 2 ∂ν` of `u : Z → ℝ` above level
`k` on `s ⊆ Z`. -/
def truncationEnergySq (ν : Measure Z) (s : Set Z) (u : Z → ℝ) (k : ℝ) : ℝ :=
  ∫ z in s, max (u z - k) 0 ^ 2 ∂ν

/-- Definitional unfolding of `truncationEnergySq ν s u k`. -/
theorem truncationEnergySq_def (ν : Measure Z) (s : Set Z) (u : Z → ℝ) (k : ℝ) :
    truncationEnergySq ν s u k = ∫ z in s, max (u z - k) 0 ^ 2 ∂ν := by
  rfl

/-- The `L²` upper-truncation energy is always nonnegative. -/
theorem truncationEnergySq_nonneg (ν : Measure Z) (s : Set Z) (u : Z → ℝ) (k : ℝ) :
    0 ≤ truncationEnergySq ν s u k :=
  integral_nonneg fun _ ↦ sq_nonneg _

private theorem integrableOn_max_sub_sq_of_le_of_subset {ν : Measure Z} {s s' : Set Z}
    {u : Z → ℝ} {k₀ k : ℝ} (hsub : s' ⊆ s) (hk : k₀ ≤ k) (hu : Measurable u)
    (hint : IntegrableOn (fun z ↦ max (u z - k₀) 0 ^ 2) s ν) :
    IntegrableOn (fun z ↦ max (u z - k) 0 ^ 2) s' ν := by
  have hmeas : Measurable (fun z ↦ max (u z - k) 0 ^ 2) :=
    ((hu.sub measurable_const).max measurable_const).pow_const 2
  refine (hint.mono_set hsub).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_left hk (u z))) 2

/-- Set monotonicity of `truncationEnergySq`: enlarging `s₁ ⊆ s₂` increases the truncation energy
whenever `(u - k)_+ ∈ L²(s₂, ν)`. -/
theorem truncationEnergySq_mono_set {ν : Measure Z} {s₁ s₂ : Set Z} {u : Z → ℝ} {k : ℝ}
    (hsub : s₁ ⊆ s₂) (hint : IntegrableOn (fun z ↦ max (u z - k) 0 ^ 2) s₂ ν) :
    truncationEnergySq ν s₁ u k ≤ truncationEnergySq ν s₂ u k :=
  setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset

/-- Level antitonicity of `truncationEnergySq`: raising the truncation threshold `k₁ ≤ k₂`
decreases the truncation energy whenever `u` is measurable and `(u - k₁)_+ ∈ L²(s, ν)`. -/
theorem truncationEnergySq_anti_level {ν : Measure Z} {s : Set Z} {u : Z → ℝ} {k₁ k₂ : ℝ}
    (hk : k₁ ≤ k₂) (hu : Measurable u)
    (hint : IntegrableOn (fun z ↦ max (u z - k₁) 0 ^ 2) s ν) :
    truncationEnergySq ν s u k₂ ≤ truncationEnergySq ν s u k₁ := by
  refine integral_mono (integrableOn_max_sub_sq_of_le_of_subset Subset.rfl hk hu hint) hint
    fun z ↦ ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_left hk (u z))) 2

/-- Vanishing of `truncationEnergySq ν s u k` implies `u ≤ k` `ν`-almost everywhere on `s`. -/
theorem ae_le_of_truncationEnergySq_eq_zero {ν : Measure Z} {s : Set Z} {u : Z → ℝ} {k : ℝ}
    (hint : IntegrableOn (fun z ↦ max (u z - k) 0 ^ 2) s ν)
    (h0 : truncationEnergySq ν s u k = 0) :
    ∀ᵐ z ∂ν.restrict s, u z ≤ k := by
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0] with z hz
  have hle : u z - k ≤ 0 := (le_max_left (u z - k) 0).trans (sq_eq_zero_iff.mp hz).le
  linarith

/-- Bridge expressing the `L²` upper-truncation energy `truncationEnergySq` as the squared
realized `MeasureTheory.eLpNorm` at exponent `2`. -/
theorem truncationEnergySq_eq_eLpNorm_toReal_sq
    {ν : Measure Z} {s : Set Z} {u : Z → ℝ} {k : ℝ}
    (hu : AEStronglyMeasurable (fun z ↦ max (u z - k) 0) (ν.restrict s))
    (hint : IntegrableOn (fun z ↦ max (u z - k) 0 ^ 2) s ν) :
    truncationEnergySq ν s u k =
      (eLpNorm (fun z ↦ max (u z - k) 0) 2 (ν.restrict s)).toReal ^ 2 := by
  set f : Z → ℝ := fun z ↦ max (u z - k) 0
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦ le_max_right _ _
  have h2_ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have h2_real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have heLp : eLpNorm f 2 (ν.restrict s) =
      ENNReal.ofReal (truncationEnergySq ν s u k ^ (1 / 2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne h2_top hu, h2_real]
    have hcongr : (∫⁻ z in s, ‖f z‖ₑ ^ (2 : ℝ) ∂ν) =
        ∫⁻ z in s, ENNReal.ofReal (f z ^ 2) ∂ν := by
      refine lintegral_congr fun z ↦ ?_
      rw [Real.eNorm_of_nonneg (hf_nonneg z),
        ENNReal.ofReal_rpow_of_nonneg (hf_nonneg z) zero_le_two, Real.rpow_two]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← truncationEnergySq_def,
      ENNReal.ofReal_rpow_of_nonneg (truncationEnergySq_nonneg ν s u k) (by norm_num)]
  rw [heLp, ENNReal.toReal_ofReal (Real.rpow_nonneg (truncationEnergySq_nonneg ν s u k) _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (truncationEnergySq_nonneg ν s u k),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Explicit local supremum shift
`C₀ ^ (1 / (2 * (κ - 1))) * 2 ^ ((2 * κ - 1) * κ / (κ - 1) ^ 2) * (R - r) ^ (-κ / (κ - 1)) *
E₀ ^ (1 / 2)` produced by concentric-cylinder De Giorgi iteration with superlinear exponent
`κ > 1`. -/
def deGiorgiSupremumShift (C₀ κ r R E₀ : ℝ) : ℝ :=
  C₀ ^ (1 / (2 * (κ - 1))) * (2 : ℝ) ^ ((2 * κ - 1) * κ / (κ - 1) ^ 2) *
    (R - r) ^ (-κ / (κ - 1)) * E₀ ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `deGiorgiSupremumShift C₀ κ r R E₀`. -/
theorem deGiorgiSupremumShift_def (C₀ κ r R E₀ : ℝ) :
    deGiorgiSupremumShift C₀ κ r R E₀ =
      C₀ ^ (1 / (2 * (κ - 1))) * (2 : ℝ) ^ ((2 * κ - 1) * κ / (κ - 1) ^ 2) *
        (R - r) ^ (-κ / (κ - 1)) * E₀ ^ (1 / 2 : ℝ) := by
  rfl

/-- When the outer truncation energy vanishes (`E₀ = 0`), `deGiorgiSupremumShift C₀ κ r R 0 = 0`. -/
@[simp, grind =]
theorem deGiorgiSupremumShift_zero_right (C₀ κ r R : ℝ) :
    deGiorgiSupremumShift C₀ κ r R 0 = 0 := by
  rw [deGiorgiSupremumShift, Real.zero_rpow (by norm_num), mul_zero]

/-- Nonnegativity of `deGiorgiSupremumShift C₀ κ r R E₀` when `0 ≤ C₀`, `r < R`, and `0 ≤ E₀`. -/
theorem deGiorgiSupremumShift_nonneg {C₀ κ r R E₀ : ℝ} (hC₀ : 0 ≤ C₀) (hrR : r < R)
    (hE₀ : 0 ≤ E₀) :
    0 ≤ deGiorgiSupremumShift C₀ κ r R E₀ := by
  have hRr : 0 < R - r := sub_pos.mpr hrR
  rw [deGiorgiSupremumShift]
  positivity

/-- Strict positivity of `deGiorgiSupremumShift C₀ κ r R E₀` when `0 < C₀`, `r < R`, and
`0 < E₀`. -/
theorem deGiorgiSupremumShift_pos {C₀ κ r R E₀ : ℝ} (hC₀ : 0 < C₀) (hrR : r < R)
    (hE₀ : 0 < E₀) :
    0 < deGiorgiSupremumShift C₀ κ r R E₀ := by
  have hRr : 0 < R - r := sub_pos.mpr hrR
  rw [deGiorgiSupremumShift]
  positivity

/-- Closed-form evaluation of `deGiorgiSupremumShift` at the parabolic critical ratio
`κ = 1 + 2 / n` (`n ≠ 0`), exhibiting the radial scaling factor `(R - r) ^ (-(n + 2) / 2)`. -/
theorem deGiorgiSupremumShift_parabolic_kappa {n : ℕ} (hn : n ≠ 0) (C₀ r R E₀ : ℝ) :
    deGiorgiSupremumShift C₀ (1 + 2 / (n : ℝ)) r R E₀ =
      C₀ ^ ((n : ℝ) / 4) * (2 : ℝ) ^ (((n : ℝ) + 4) * ((n : ℝ) + 2) / 4) *
        (R - r) ^ (-(((n : ℝ) + 2) / 2)) * E₀ ^ (1 / 2 : ℝ) := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : 1 / (2 * (1 + 2 / (n : ℝ) - 1)) = (n : ℝ) / 4 := by field_simp; ring
  have h2 : (2 * (1 + 2 / (n : ℝ)) - 1) * (1 + 2 / (n : ℝ)) / (1 + 2 / (n : ℝ) - 1) ^ 2 =
      ((n : ℝ) + 4) * ((n : ℝ) + 2) / 4 := by field_simp; ring
  have h3 : -(1 + 2 / (n : ℝ)) / (1 + 2 / (n : ℝ) - 1) = -(((n : ℝ) + 2) / 2) := by
    field_simp; ring
  rw [deGiorgiSupremumShift, h1, h2, h3]

private theorem deGiorgi_dyadic_seq_tendsto_zero {Y : ℕ → ℝ} {C₀ κ r R E₀ : ℝ}
    (hrR : r < R) (hC₀ : 0 < C₀) (hκ : 1 < κ) (hE₀ : 0 < E₀)
    (hY0 : Y 0 = E₀) (hY_nonneg : ∀ j, 0 ≤ Y j)
    (hrec : ∀ j, Y (j + 1) ≤
      C₀ / (((R - r) / (2 : ℝ) ^ (j + 1)) ^ (2 * κ) *
        (deGiorgiSupremumShift C₀ κ r R E₀ / (2 : ℝ) ^ (j + 1)) ^ (2 * (κ - 1))) *
        Y j ^ κ) :
    Tendsto Y atTop (𝓝 0) := by
  have hRr : 0 < R - r := sub_pos.mpr hrR
  set d : ℝ := deGiorgiSupremumShift C₀ κ r R E₀
  have hd_pos : 0 < d := deGiorgiSupremumShift_pos hC₀ hrR hE₀
  set α : ℝ := κ - 1
  have hα : 0 < α := sub_pos.mpr hκ
  set β : ℝ := 2 * (2 * κ - 1)
  have hβ_pos : 0 < β := by simp only [β]; linarith
  set b : ℝ := (2 : ℝ) ^ β
  have hb_pos : 0 < b := by positivity
  set Cstar : ℝ := C₀ * b / ((R - r) ^ (2 * κ) * d ^ (2 * α))
  have hstep : ∀ j, Y (j + 1) ≤ Cstar * b ^ j * Y j ^ (1 + α) := fun j ↦ by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    have hden_pow : ((2 : ℝ) ^ (j + 1)) ^ (2 * κ) * ((2 : ℝ) ^ (j + 1)) ^ (2 * (κ - 1)) =
        b * b ^ j := by
      rw [← Real.rpow_add hpow_pos, show 2 * κ + 2 * (κ - 1) = β by simp only [β]; ring,
        ← Real.rpow_natCast 2 (j + 1), ← Real.rpow_mul two_pos.le, mul_comm _ β,
        Real.rpow_mul two_pos.le, Real.rpow_natCast, pow_succ']
    have hRr_ne : (R - r) ^ (2 * κ) ≠ 0 := (Real.rpow_pos_of_pos hRr _).ne'
    have hd_ne : d ^ (2 * (κ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
    have hpow_ne1 : ((2 : ℝ) ^ (j + 1)) ^ (2 * κ) ≠ 0 := (Real.rpow_pos_of_pos hpow_pos _).ne'
    have hpow_ne2 : ((2 : ℝ) ^ (j + 1)) ^ (2 * (κ - 1)) ≠ 0 :=
      (Real.rpow_pos_of_pos hpow_pos _).ne'
    rw [show 1 + α = κ by simp [α]]
    refine (hrec j).trans_eq ?_
    rw [Real.div_rpow hRr.le hpow_pos.le, Real.div_rpow hd_pos.le hpow_pos.le]
    simp only [Cstar, α]
    calc C₀ / ((R - r) ^ (2 * κ) / ((2 : ℝ) ^ (j + 1)) ^ (2 * κ) *
            (d ^ (2 * (κ - 1)) / ((2 : ℝ) ^ (j + 1)) ^ (2 * (κ - 1)))) * Y j ^ κ
        = C₀ * (((2 : ℝ) ^ (j + 1)) ^ (2 * κ) * ((2 : ℝ) ^ (j + 1)) ^ (2 * (κ - 1))) /
            ((R - r) ^ (2 * κ) * d ^ (2 * (κ - 1))) * Y j ^ κ := by field_simp
      _ = C₀ * b / ((R - r) ^ (2 * κ) * d ^ (2 * (κ - 1))) * b ^ j * Y j ^ κ := by
          rw [hden_pow]; ring
  set qRat : ℝ := (2 : ℝ) ^ (-β / α)
  have hq_lt_one : qRat < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (div_neg_of_neg_of_pos (neg_neg_of_pos hβ_pos) hα)
  have hbq : b * qRat ^ α ≤ 1 := by
    have : b * qRat ^ α = 1 := by
      simp only [b, qRat, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [div_mul_cancel₀ (-β) hα.ne', ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    exact this.le
  have hC_Y0 : Cstar * Y 0 ^ α ≤ qRat := by
    have hα_ne : α ≠ 0 := hα.ne'
    have hd_pow : d ^ (2 * α) = C₀ * (b * qRat⁻¹) * (R - r) ^ (-2 * κ) * E₀ ^ α := by
      simp only [d, deGiorgiSupremumShift]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hC₀.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul hRr.le, ← Real.rpow_mul hE₀.le]
      have he1 : 1 / (2 * (κ - 1)) * (2 * α) = 1 := by simp only [α]; field_simp
      have he2 : (2 * κ - 1) * κ / (κ - 1) ^ 2 * (2 * α) = β + β / α := by
        simp only [α, β]; field_simp; ring
      have he3 : -κ / (κ - 1) * (2 * α) = -2 * κ := by simp only [α]; field_simp
      have he4 : (1 / 2 : ℝ) * (2 * α) = α := by ring
      have hq_inv : qRat⁻¹ = (2 : ℝ) ^ (β / α) := by
        simp only [qRat, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_div, neg_neg]
      rw [he1, he2, he3, he4, Real.rpow_one, Real.rpow_add two_pos, hq_inv]
    have hden_eq : (R - r) ^ (2 * κ) * d ^ (2 * α) = C₀ * b * qRat⁻¹ * E₀ ^ α := by
      have hRr_canc : (R - r) ^ (2 * κ) * (R - r) ^ (-2 * κ) = 1 := by
        rw [← Real.rpow_add hRr, show 2 * κ + -2 * κ = 0 by ring, Real.rpow_zero]
      rw [hd_pow]
      calc (R - r) ^ (2 * κ) * (C₀ * (b * qRat⁻¹) * (R - r) ^ (-2 * κ) * E₀ ^ α)
          = C₀ * b * qRat⁻¹ * ((R - r) ^ (2 * κ) * (R - r) ^ (-2 * κ)) * E₀ ^ α := by ring
        _ = C₀ * b * qRat⁻¹ * E₀ ^ α := by rw [hRr_canc]; ring
    have hC_ne : C₀ ≠ 0 := hC₀.ne'
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hq_ne : qRat ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hE_ne : E₀ ^ α ≠ 0 := (Real.rpow_pos_of_pos hE₀ _).ne'
    have heq : Cstar * Y 0 ^ α = qRat := by
      rw [hY0]
      simp only [Cstar, hden_eq]
      field_simp
    exact heq.le
  exact TauCeti.tendsto_atTop_zero_of_le_mul_pow_mul_rpow_of_ratio_lt_one
    hY_nonneg hq_lt_one (by linarith) hbq hC_Y0 hstep

/-- Quantitative concentric-cylinder De Giorgi local `L^∞` supremum theorem: if `Q : ℝ → Set Z` is
monotone on `[r, R]` (`r < R`), `u : Z → ℝ` is measurable with `(u - k₀)_+ ∈ L²(Q R, ν)`, and the
truncation energies satisfy the superlinear concentric recurrence with constants `C₀ > 0` and
`κ > 1`, then at `d = deGiorgiSupremumShift C₀ κ r R (truncationEnergySq ν (Q R) u k₀)` the inner
truncation energy vanishes (`truncationEnergySq ν (Q r) u (k₀ + d) = 0`) and `u ≤ k₀ + d`
`ν`-almost everywhere on `Q r`. -/
theorem truncationEnergySq_eq_zero_and_ae_le_add_deGiorgiSupremumShift
    {ν : Measure Z} {r R : ℝ} (hrR : r < R) {Q : ℝ → Set Z}
    (hQ_mono : ∀ ⦃ρ' ρ : ℝ⦄, ρ' ∈ Icc r R → ρ ∈ Icc r R → ρ' ≤ ρ → Q ρ' ⊆ Q ρ)
    {u : Z → ℝ} (hu : Measurable u) {k₀ C₀ κ : ℝ}
    (hint : IntegrableOn (fun z ↦ max (u z - k₀) 0 ^ 2) (Q R) ν)
    (hC₀ : 0 < C₀) (hκ : 1 < κ)
    (hrec_E : ∀ ⦃ρ' ρ : ℝ⦄, r ≤ ρ' → ρ' < ρ → ρ ≤ R → ∀ ⦃k h : ℝ⦄, k₀ ≤ k → k < h →
      truncationEnergySq ν (Q ρ') u h ≤
        C₀ / ((ρ - ρ') ^ (2 * κ) * (h - k) ^ (2 * (κ - 1))) *
          truncationEnergySq ν (Q ρ) u k ^ κ) :
    let d := deGiorgiSupremumShift C₀ κ r R (truncationEnergySq ν (Q R) u k₀)
    truncationEnergySq ν (Q r) u (k₀ + d) = 0 ∧
      ∀ᵐ z ∂ν.restrict (Q r), u z ≤ k₀ + d := by
  set E₀ : ℝ := truncationEnergySq ν (Q R) u k₀
  set d : ℝ := deGiorgiSupremumShift C₀ κ r R E₀
  have hd_nonneg : 0 ≤ d :=
    deGiorgiSupremumShift_nonneg hC₀.le hrR (truncationEnergySq_nonneg ν (Q R) u k₀)
  have hr_mem : r ∈ Icc r R := ⟨le_rfl, hrR.le⟩
  have hR_mem : R ∈ Icc r R := ⟨hrR.le, le_rfl⟩
  have hint_rd : IntegrableOn (fun z ↦ max (u z - (k₀ + d)) 0 ^ 2) (Q r) ν :=
    integrableOn_max_sub_sq_of_le_of_subset (hQ_mono hr_mem hR_mem hrR.le)
      (le_add_of_nonneg_right hd_nonneg) hu hint
  suffices hzero : truncationEnergySq ν (Q r) u (k₀ + d) = 0 by
    exact ⟨hzero, ae_le_of_truncationEnergySq_eq_zero hint_rd hzero⟩
  rcases (truncationEnergySq_nonneg ν (Q R) u k₀).eq_or_lt with hE₀ | hE₀
  · have hd0 : d = 0 := by
      simp only [d, E₀, ← hE₀, deGiorgiSupremumShift_zero_right]
    have hle : truncationEnergySq ν (Q r) u (k₀ + d) ≤ 0 := by
      rw [hd0, add_zero, hE₀]
      exact truncationEnergySq_mono_set (hQ_mono hr_mem hR_mem hrR.le) hint
    exact le_antisymm hle (truncationEnergySq_nonneg ν (Q r) u (k₀ + d))
  · have hRr : 0 < R - r := sub_pos.mpr hrR
    have hd_pos : 0 < d := deGiorgiSupremumShift_pos hC₀ hrR hE₀
    set ρ : ℕ → ℝ := fun j ↦ r + (R - r) / (2 : ℝ) ^ j
    set klvl : ℕ → ℝ := fun j ↦ k₀ + d * (1 - 1 / (2 : ℝ) ^ j)
    set Y : ℕ → ℝ := fun j ↦ truncationEnergySq ν (Q (ρ j)) u (klvl j)
    have hρ0 : ρ 0 = R := by simp [ρ]
    have hρ_bounds : ∀ j, r ≤ ρ (j + 1) ∧ ρ (j + 1) < ρ j ∧ ρ j ≤ R := fun j ↦ by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      refine ⟨?_, ?_, ?_⟩
      · linarith [div_nonneg hRr.le h2j1_pos.le,
          show ρ (j + 1) = r + (R - r) / (2 : ℝ) ^ (j + 1) from rfl]
      · have hlt_div : (R - r) / (2 : ℝ) ^ (j + 1) < (R - r) / (2 : ℝ) ^ j := by
          rw [div_lt_div_iff₀ h2j1_pos h2j_pos, pow_succ' 2 j]
          nlinarith
        linarith [show ρ (j + 1) = r + (R - r) / (2 : ℝ) ^ (j + 1) from rfl,
          show ρ j = r + (R - r) / (2 : ℝ) ^ j from rfl]
      · linarith [div_le_self hRr.le h2j, show ρ j = r + (R - r) / (2 : ℝ) ^ j from rfl]
    have hk_bounds : ∀ j, k₀ ≤ klvl j ∧ klvl j < klvl (j + 1) ∧ klvl j ≤ k₀ + d := fun j ↦ by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
      have h1_le : 1 / (2 : ℝ) ^ j ≤ 1 := div_le_one_of_le₀ h2j h2j_pos.le
      have hdiv_lt : 1 / (2 : ℝ) ^ (j + 1) < 1 / (2 : ℝ) ^ j := by
        rw [div_lt_div_iff₀ h2j1_pos h2j_pos, pow_succ' 2 j]
        linarith
      refine ⟨?_, ?_, ?_⟩
      · linarith [mul_nonneg hd_pos.le (sub_nonneg.mpr h1_le),
          show klvl j = k₀ + d * (1 - 1 / (2 : ℝ) ^ j) from rfl]
      · have hmul := mul_lt_mul_of_pos_left (by linarith : 1 - 1 / (2 : ℝ) ^ j <
          1 - 1 / (2 : ℝ) ^ (j + 1)) hd_pos
        linarith [show klvl j = k₀ + d * (1 - 1 / (2 : ℝ) ^ j) from rfl,
          show klvl (j + 1) = k₀ + d * (1 - 1 / (2 : ℝ) ^ (j + 1)) from rfl]
      · have hpos_inv : 0 < 1 / (2 : ℝ) ^ j := div_pos zero_lt_one h2j_pos
        nlinarith [show klvl j = k₀ + d * (1 - 1 / (2 : ℝ) ^ j) from rfl]
    have hlim : Tendsto Y atTop (𝓝 0) :=
      deGiorgi_dyadic_seq_tendsto_zero hrR hC₀ hκ hE₀
        (by simp [Y, hρ0, klvl]) (fun _ ↦ truncationEnergySq_nonneg _ _ _ _) fun j ↦ by
          obtain ⟨hρ1, hρ2, hρ3⟩ := hρ_bounds j
          obtain ⟨hk1, hk2, -⟩ := hk_bounds j
          have hρ_gap : ρ j - ρ (j + 1) = (R - r) / (2 : ℝ) ^ (j + 1) := by
            simp only [ρ, pow_succ]; field_simp; ring
          have hk_gap : klvl (j + 1) - klvl j = d / (2 : ℝ) ^ (j + 1) := by
            simp only [klvl, pow_succ]; field_simp; ring
          simpa only [Y, hρ_gap, hk_gap] using hrec_E hρ1 hρ2 hρ3 hk1 hk2
    have hle_Y : ∀ j, truncationEnergySq ν (Q r) u (k₀ + d) ≤ Y j := fun j ↦ by
      have hρ_in : ρ j ∈ Icc r R := by
        rcases j with _ | j
        · simpa [hρ0] using hR_mem
        · exact ⟨(hρ_bounds j).1, (hρ_bounds j).2.1.le.trans (hρ_bounds j).2.2⟩
      have hint_j : IntegrableOn (fun z ↦ max (u z - klvl j) 0 ^ 2) (Q (ρ j)) ν :=
        integrableOn_max_sub_sq_of_le_of_subset (hQ_mono hρ_in hR_mem hρ_in.2)
          (hk_bounds j).1 hu hint
      have hint_jd : IntegrableOn (fun z ↦ max (u z - (k₀ + d)) 0 ^ 2) (Q (ρ j)) ν :=
        integrableOn_max_sub_sq_of_le_of_subset Subset.rfl (hk_bounds j).2.2 hu hint_j
      exact (truncationEnergySq_mono_set (hQ_mono hr_mem hρ_in hρ_in.1) hint_jd).trans
        (truncationEnergySq_anti_level (hk_bounds j).2.2 hu hint_j)
    exact le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle_Y)
      (truncationEnergySq_nonneg ν (Q r) u (k₀ + d))

/-- Almost-everywhere supremum projection of
`truncationEnergySq_eq_zero_and_ae_le_add_deGiorgiSupremumShift`. -/
theorem ae_le_add_deGiorgiSupremumShift
    {ν : Measure Z} {r R : ℝ} (hrR : r < R) {Q : ℝ → Set Z}
    (hQ_mono : ∀ ⦃ρ' ρ : ℝ⦄, ρ' ∈ Icc r R → ρ ∈ Icc r R → ρ' ≤ ρ → Q ρ' ⊆ Q ρ)
    {u : Z → ℝ} (hu : Measurable u) {k₀ C₀ κ : ℝ}
    (hint : IntegrableOn (fun z ↦ max (u z - k₀) 0 ^ 2) (Q R) ν)
    (hC₀ : 0 < C₀) (hκ : 1 < κ)
    (hrec_E : ∀ ⦃ρ' ρ : ℝ⦄, r ≤ ρ' → ρ' < ρ → ρ ≤ R → ∀ ⦃k h : ℝ⦄, k₀ ≤ k → k < h →
      truncationEnergySq ν (Q ρ') u h ≤
        C₀ / ((ρ - ρ') ^ (2 * κ) * (h - k) ^ (2 * (κ - 1))) *
          truncationEnergySq ν (Q ρ) u k ^ κ) :
    ∀ᵐ z ∂ν.restrict (Q r),
      u z ≤ k₀ + deGiorgiSupremumShift C₀ κ r R (truncationEnergySq ν (Q R) u k₀) :=
  (truncationEnergySq_eq_zero_and_ae_le_add_deGiorgiSupremumShift hrR hQ_mono hu hint hC₀ hκ
    hrec_E).2

/-- Level-set Chebyshev--power bridge: for `2 < qCrit` and `k < h`, if
`(u - k)_+ ∈ L^{qCrit}(A, ν)` and `u` is measurable, then `truncationEnergySq ν A u h` is bounded
by
`(1 / (h - k) ^ (qCrit - 2)) * ∫ z in A, max (u z - k) 0 ^ qCrit ∂ν`. -/
theorem truncationEnergySq_le_div_rpow_mul_setIntegral
    {ν : Measure Z} {A : Set Z} {u : Z → ℝ} (hu : Measurable u)
    {qCrit k h : ℝ} (hq : 2 < qCrit) (hkh : k < h)
    (hint : IntegrableOn (fun z ↦ max (u z - k) 0 ^ qCrit) A ν) :
    truncationEnergySq ν A u h ≤
      (1 / (h - k) ^ (qCrit - 2)) * ∫ z in A, max (u z - k) 0 ^ qCrit ∂ν := by
  have hgap : 0 < h - k := sub_pos.mpr hkh
  have hq2 : 0 < qCrit - 2 := sub_pos.mpr hq
  have hgap_pow : 0 < (h - k) ^ (qCrit - 2) := Real.rpow_pos_of_pos hgap _
  have hpt : ∀ z, max (u z - h) 0 ^ 2 ≤
      (1 / (h - k) ^ (qCrit - 2)) * max (u z - k) 0 ^ qCrit := fun z ↦ by
    rcases le_or_gt (u z) h with huz | huz
    · rw [max_eq_right (sub_nonpos.mpr huz), zero_pow two_ne_zero]
      have hmax0 : 0 ≤ max (u z - k) 0 ^ qCrit :=
        Real.rpow_nonneg (le_max_right (u z - k) 0) qCrit
      positivity
    · have huk_pos : 0 < u z - k := by linarith
      rw [max_eq_left (sub_pos.mpr huz).le, max_eq_left huk_pos.le, one_div, inv_mul_eq_div,
        le_div_iff₀' hgap_pow]
      have h1 : (h - k) ^ (qCrit - 2) ≤ (u z - k) ^ (qCrit - 2) :=
        Real.rpow_le_rpow hgap.le (by linarith) hq2.le
      have h2 : (u z - h) ^ 2 ≤ (u z - k) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc (h - k) ^ (qCrit - 2) * (u z - h) ^ 2
          ≤ (u z - k) ^ (qCrit - 2) * (u z - k) ^ (2 : ℝ) :=
            mul_le_mul h1 h2 (sq_nonneg _) (Real.rpow_nonneg huk_pos.le _)
        _ = (u z - k) ^ qCrit := by rw [← Real.rpow_add huk_pos, sub_add_cancel]
  have hmeas_h : Measurable (fun z ↦ max (u z - h) 0 ^ 2) :=
    ((hu.sub measurable_const).max measurable_const).pow_const 2
  have hint_h : IntegrableOn (fun z ↦ max (u z - h) 0 ^ 2) A ν := by
    refine (hint.const_mul (1 / (h - k) ^ (qCrit - 2))).mono' hmeas_h.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt z
  calc truncationEnergySq ν A u h
      ≤ ∫ z in A, (1 / (h - k) ^ (qCrit - 2)) * max (u z - k) 0 ^ qCrit ∂ν :=
        integral_mono hint_h (hint.const_mul _) hpt
    _ = (1 / (h - k) ^ (qCrit - 2)) * ∫ z in A, max (u z - k) 0 ^ qCrit ∂ν :=
        integral_const_mul _ _

/-- Parabolic critical-exponent specialization of the concentric De Giorgi supremum theorem: if
`1 ≤ n` and the combined parabolic Sobolev--Caccioppoli estimate bounds
`∫_{Q ρ'} (u - k)_+ ^ (2 * (n + 2) / n) ≤ C₀ / (ρ - ρ') ^ (2 * (1 + 2 / n)) * E(ρ, k) ^ (1 + 2 / n)`
for `r ≤ ρ' < ρ ≤ R` and `k ≥ k₀`, then `u ≤ k₀ + deGiorgiSupremumShift C₀ (1 + 2 / n) r R E(R, k₀)`
`ν`-almost everywhere on `Q r`. -/
theorem ae_le_add_deGiorgiSupremumShift_of_parabolicCriticalExponent
    {ν : Measure Z} {n : ℕ} (hn : 1 ≤ n) {r R : ℝ} (hrR : r < R) {Q : ℝ → Set Z}
    (hQ_mono : ∀ ⦃ρ' ρ : ℝ⦄, ρ' ∈ Icc r R → ρ ∈ Icc r R → ρ' ≤ ρ → Q ρ' ⊆ Q ρ)
    {u : Z → ℝ} (hu : Measurable u) {k₀ C₀ : ℝ}
    (hint : IntegrableOn (fun z ↦ max (u z - k₀) 0 ^ 2) (Q R) ν)
    (hint_crit : ∀ ⦃ρ' : ℝ⦄, r ≤ ρ' → ρ' < R → ∀ ⦃k : ℝ⦄, k₀ ≤ k →
      IntegrableOn (fun z ↦ max (u z - k) 0 ^ (2 * ((n : ℝ) + 2) / (n : ℝ))) (Q ρ') ν)
    (hC₀ : 0 < C₀)
    (hsob_cacc : ∀ ⦃ρ' ρ : ℝ⦄, r ≤ ρ' → ρ' < ρ → ρ ≤ R → ∀ ⦃k : ℝ⦄, k₀ ≤ k →
      (∫ z in Q ρ', max (u z - k) 0 ^ (2 * ((n : ℝ) + 2) / (n : ℝ)) ∂ν) ≤
        C₀ / (ρ - ρ') ^ (2 * (1 + 2 / (n : ℝ))) *
          truncationEnergySq ν (Q ρ) u k ^ (1 + 2 / (n : ℝ))) :
    let d := deGiorgiSupremumShift C₀ (1 + 2 / (n : ℝ)) r R (truncationEnergySq ν (Q R) u k₀)
    truncationEnergySq ν (Q r) u (k₀ + d) = 0 ∧
      ∀ᵐ z ∂ν.restrict (Q r), u z ≤ k₀ + d := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le zero_lt_one hn
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set κ : ℝ := 1 + 2 / (n : ℝ)
  have hκ : 1 < κ := by simp only [κ]; linarith [div_pos (two_pos : (0 : ℝ) < 2) hn_real]
  set qCrit : ℝ := 2 * ((n : ℝ) + 2) / (n : ℝ)
  have hqCrit : 2 < qCrit := by
    have hpar :=
      lt_parabolicCriticalExponent hn_pos (two_pos : (0 : ℝ) < 2) (two_pos : (0 : ℝ) < 2)
    rwa [parabolicCriticalExponent_two_two hn_pos.ne'] at hpar
  have hexp_match : qCrit - 2 = 2 * (κ - 1) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_real.ne'
    simp only [qCrit, κ]
    field_simp
  refine
    truncationEnergySq_eq_zero_and_ae_le_add_deGiorgiSupremumShift hrR hQ_mono hu hint hC₀ hκ ?_
  intro ρ' ρ hρ1 hρ2 hρ3 k h hk1 hk2
  have hcheb := truncationEnergySq_le_div_rpow_mul_setIntegral hu hqCrit hk2
    (hint_crit hρ1 (hρ2.trans_le hρ3) hk1)
  have hgap : 0 < h - k := sub_pos.mpr hk2
  calc truncationEnergySq ν (Q ρ') u h
      ≤ (1 / (h - k) ^ (qCrit - 2)) * ∫ z in Q ρ', max (u z - k) 0 ^ qCrit ∂ν := hcheb
    _ ≤ (1 / (h - k) ^ (qCrit - 2)) *
          (C₀ / (ρ - ρ') ^ (2 * κ) * truncationEnergySq ν (Q ρ) u k ^ κ) :=
        mul_le_mul_of_nonneg_left (hsob_cacc hρ1 hρ2 hρ3 hk1) (by positivity)
    _ = C₀ / ((ρ - ρ') ^ (2 * κ) * (h - k) ^ (2 * (κ - 1))) *
          truncationEnergySq ν (Q ρ) u k ^ κ := by
        rw [hexp_match]; ring

end DeGiorgiSupremum

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The model `p`-Laplace flux `ξ ↦ ‖ξ‖ ^ (p - 2) • ξ` on a real inner product space `E`. -/
def pLaplaceFlux (p : ℝ) : ℝ → E → ℝ → E → E :=
  fun _ _ _ ξ ↦ ‖ξ‖ ^ (p - 2) • ξ

/-- Definitional unfolding of `pLaplaceFlux p`. -/
theorem pLaplaceFlux_def (p : ℝ) :
    (pLaplaceFlux p : ℝ → E → ℝ → E → E) = fun _ _ _ ξ ↦ ‖ξ‖ ^ (p - 2) • ξ := by
  rfl

/-- Pointwise evaluation of the model `p`-Laplace flux:
`pLaplaceFlux p t x r ξ = ‖ξ‖ ^ (p - 2) • ξ`. -/
@[simp, grind =]
theorem pLaplaceFlux_apply (p t : ℝ) (x : E) (r : ℝ) (ξ : E) :
    pLaplaceFlux p t x r ξ = ‖ξ‖ ^ (p - 2) • ξ := by
  rfl

/-- Positive non-vacuity witness: for every `1 < p` and every `Q ⊆ ℝ × E`, the `p`-Laplace flux
`pLaplaceFlux p` satisfies `(p, 1, 1)`-quasilinear structure on `Q`. -/
theorem hasQuasilinearPStructureOn_pLaplaceFlux {p : ℝ} (hp : 1 < p) (Q : Set (ℝ × E)) :
    HasQuasilinearPStructureOn Q (pLaplaceFlux p) p 1 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  refine ⟨hp, zero_lt_one, le_rfl, fun _ _ _ _ ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Real.zero_rpow hp0, Real.zero_rpow hp1]
  · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    constructor
    · rw [pLaplaceFlux_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
        ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_add hnorm,
        show p - 2 + (2 : ℕ) = p by push_cast; ring, one_mul]
    · rw [pLaplaceFlux_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnorm.le _),
        ← Real.rpow_add_one hnorm.ne', show p - 2 + 1 = p - 1 by ring, one_mul]

/-- Negative separation witness: on any nontrivial real inner product space `E` and nonempty
`Q ⊆ ℝ × E`, the anti-coercive flux `-pLaplaceFlux p` fails `HasQuasilinearPStructureOn` for all
parameters `(p', lam, Lam)`. -/
theorem not_hasQuasilinearPStructureOn_neg_pLaplaceFlux [Nontrivial E] {Q : Set (ℝ × E)}
    (hQ : Q.Nonempty) (p p' lam Lam : ℝ) :
    ¬ HasQuasilinearPStructureOn Q (fun t x r ξ ↦ -pLaplaceFlux p t x r ξ) p' lam Lam := by
  intro h
  obtain ⟨⟨t₀, x₀⟩, htx₀⟩ := hQ
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : E)
  have hcoer := h.coercive htx₀ 0 ξ₀
  have hpos : 0 < lam * ‖ξ₀‖ ^ p' :=
    mul_pos h.lower_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ₀) _)
  have hneg : ⟪-pLaplaceFlux p t₀ x₀ 0 ξ₀, ξ₀⟫_ℝ ≤ 0 := by
    rw [pLaplaceFlux_apply, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : 0 ≤ ‖ξ₀‖ ^ (p - 2) * ‖ξ₀‖ ^ 2 := by positivity
    linarith
  linarith

/-- Combined positive and negative non-vacuity witness for `HasQuasilinearPStructureOn` on any
nontrivial real inner product space `E` and nonempty `Q ⊆ ℝ × E`. -/
theorem exists_hasQuasilinearPStructureOn_and_exists_not [Nontrivial E] {Q : Set (ℝ × E)}
    (hQ : Q.Nonempty) {p : ℝ} (hp : 1 < p) :
    (∃ A : ℝ → E → ℝ → E → E, HasQuasilinearPStructureOn Q A p 1 1) ∧
      (∃ A : ℝ → E → ℝ → E → E, ¬ HasQuasilinearPStructureOn Q A p 1 1) :=
  ⟨⟨pLaplaceFlux p, hasQuasilinearPStructureOn_pLaplaceFlux hp Q⟩,
    ⟨fun t x r ξ ↦ -pLaplaceFlux p t x r ξ,
      not_hasQuasilinearPStructureOn_neg_pLaplaceFlux hQ p p 1 1⟩⟩

/-- Active non-vacuous witness on `(ℝ, volume)` for the quantitative concentric De Giorgi supremum
theorem: on concentric intervals `Q ρ = [-ρ, ρ]` (`1 ≤ ρ ≤ 2`), the unit constant profile `u = 1`
has strictly positive outer truncation energy `E(2, 0) = 4 > 0` on a set of positive measure
`volume [-1, 1] = 2`, satisfies the full superlinear concentric recurrence with `C₀ = 1` and
`κ = 2`, and satisfies the resulting De Giorgi local supremum bound on `[-1, 1]`. -/
theorem exists_active_parabolic_deGiorgi_supremum_witness :
    ∃ (Q : ℝ → Set ℝ) (u : ℝ → ℝ),
      volume (Q 1) ≠ 0 ∧
      0 < truncationEnergySq volume (Q 2) u 0 ∧
      truncationEnergySq volume (Q 1) u
        (deGiorgiSupremumShift 1 2 1 2 (truncationEnergySq volume (Q 2) u 0)) = 0 ∧
      ∀ᵐ z ∂volume.restrict (Q 1),
        u z ≤ deGiorgiSupremumShift 1 2 1 2 (truncationEnergySq volume (Q 2) u 0) := by
  refine ⟨fun ρ ↦ Icc (-ρ) ρ, fun _ ↦ 1, ?_, ?_, ?_⟩
  · rw [Real.volume_Icc]; norm_num
  · rw [truncationEnergySq, setIntegral_const, Measure.real, Real.volume_Icc]; norm_num
  · have hrec : ∀ ⦃ρ' ρ : ℝ⦄, 1 ≤ ρ' → ρ' < ρ → ρ ≤ 2 → ∀ ⦃k h : ℝ⦄, 0 ≤ k → k < h →
        truncationEnergySq volume (Icc (-ρ') ρ') (fun _ ↦ 1) h ≤
          1 / ((ρ - ρ') ^ (2 * (2 : ℝ)) * (h - k) ^ (2 * ((2 : ℝ) - 1))) *
            truncationEnergySq volume (Icc (-ρ) ρ) (fun _ ↦ 1) k ^ (2 : ℝ) := by
      intro ρ' ρ hρ1 hρ2 hρ3 k h _ hk2
      have hE_eval : ∀ {s : ℝ} (hs : 0 ≤ s) (l : ℝ),
          truncationEnergySq volume (Icc (-s) s) (fun _ ↦ 1) l = 2 * s * max (1 - l) 0 ^ 2 := by
        intro s hs l
        rw [truncationEnergySq, setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      have hρ_pos : 0 < ρ := by linarith
      have hgap_ρ : 0 < ρ - ρ' := sub_pos.mpr hρ2
      have hgap_k : 0 < h - k := sub_pos.mpr hk2
      rw [hE_eval (by linarith) h, hE_eval hρ_pos.le k]
      rcases le_or_gt 1 h with hh1 | hh1
      · rw [max_eq_right (by linarith : 1 - h ≤ 0), zero_pow two_ne_zero, mul_zero]
        have hbase : 0 ≤ 2 * ρ * max (1 - k) 0 ^ 2 := by positivity
        positivity
      · rw [max_eq_left (by linarith : 0 ≤ 1 - h), max_eq_left (by linarith : 0 ≤ 1 - k),
          show (ρ - ρ') ^ (2 * (2 : ℝ)) = (ρ - ρ') ^ (4 : ℕ) by
            rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast],
          show (h - k) ^ (2 * ((2 : ℝ) - 1)) = (h - k) ^ (2 : ℕ) by
            rw [show (2 : ℝ) * (2 - 1) = (2 : ℕ) by norm_num, Real.rpow_natCast],
          Real.rpow_two, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        have hρ_diff_le : (ρ - ρ') ^ 4 ≤ 1 := pow_le_one₀ hgap_ρ.le (by linarith)
        have hhk_le : (h - k) ^ 2 ≤ (1 - k) ^ 2 := pow_le_pow_left₀ hgap_k.le (by linarith) 2
        have hh_le : (1 - h) ^ 2 ≤ (1 - k) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hρ_le : 2 * ρ' ≤ (2 * ρ) ^ 2 := by nlinarith
        calc 2 * ρ' * (1 - h) ^ 2 * ((ρ - ρ') ^ 4 * (h - k) ^ 2)
            = (2 * ρ') * (ρ - ρ') ^ 4 * (1 - h) ^ 2 * (h - k) ^ 2 := by ring
          _ ≤ (2 * ρ) ^ 2 * 1 * (1 - k) ^ 2 * (1 - k) ^ 2 := by gcongr
          _ = (2 * ρ * (1 - k) ^ 2) ^ 2 := by ring
    have hmain := truncationEnergySq_eq_zero_and_ae_le_add_deGiorgiSupremumShift
      (ν := volume) (r := 1) (R := 2) (by norm_num)
      (fun ρ' ρ _ _ hle ↦ Icc_subset_Icc (neg_le_neg hle) hle)
      measurable_const
      (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      zero_lt_one one_lt_two hrec
    simpa only [zero_add] using hmain

end Witnesses

end PDE
