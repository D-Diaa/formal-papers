module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import PaperLib.Analysis.Fourier.WienerAlgebra
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Bohr Compactification of $\mathbb{R}^d$ and the Almost Periodic Wiener Algebra

This module develops the harmonic analysis of the discrete Wiener–Bohr algebra
`DiscreteConvolution.AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))` ($\ell^1(\mathbb{R}^d, \mathbb{C})$
under discrete additive convolution), the Bohr compactification `BohrEuc d` of discrete
$\mathbb{R}^d$, Gelfand duality and Wiener's $1/f$ theorem on $\mathbb{R}^d$, the exponential
representation of perturbations near $1$, Parseval's inequality, Bochner almost periodicity, and the
second-difference non-infimum-zero criterion.

## Main declarations

* `DiscreteConvolution.apFourierEval`, `DiscreteConvolution.norm_apFourierEval_le`,
  `DiscreteConvolution.continuous_apFourierEval`,
  `DiscreteConvolution.uniformContinuous_apFourierEval`,
  `DiscreteConvolution.apFourierEvalStarAlgHom`: Fourier–Bohr evaluation
  $a \mapsto (t \mapsto \sum_y a(y) e^{i\langle t, y \rangle})$ as a continuous unital
  $\star$-algebra homomorphism into bounded uniformly continuous functions.
* `DiscreteConvolution.countable_support_ofConv`, `DiscreteConvolution.ofCountableSummable`:
  countable-support bridge between `AddLpOneAlgebra` and summable families on countable sets.
* `BohrEuc`, `BohrEuc.bohrEucEvalChar`, `BohrEuc.euclidToBohr`, `BohrEuc.denseRange_euclidToBohr`,
  `BohrEuc.bohrEval`, `BohrEuc.exists_bohrEuc_eq_algHom`: the Bohr compactification of discrete
  $\mathbb{R}^d$, Pontryagin duality, dense embedding of $\mathbb{R}^d$, and Gelfand character
  classification of $\ell^1(\mathbb{R}^d)$.
* `DiscreteConvolution.pos_iInf_norm_iff`,
  `DiscreteConvolution.isUnit_iff_pos_iInf_norm_apFourierEval`,
  `DiscreteConvolution.exists_inv_apFourierEval_of_pos_iInf`,
  `DiscreteConvolution.spectrum_eq_range_bohrEval`,
  `DiscreteConvolution.exists_exp_eq_of_norm_apFourierEval_sub_one_le`: Wiener–Bohr $1/f$
  invertibility (`inf |f(t)| > 0`), spectrum identification, and continuous-logarithm exponential
  representation with quantitative bound.
* `BohrEuc.integral_bohrEval_mul_conj_char`,
  `DiscreteConvolution.eq_zero_of_forall_apFourierEval_eq_zero`,
  `DiscreteConvolution.apFourierEval_injective`,
  `DiscreteConvolution.tsum_norm_sq_ofConv_le`: Haar orthogonality on `BohrEuc d`, Fourier
  uniqueness, and Parseval's $\ell^2$ bound.
* `Function.IsBohrAlmostPeriodic`, `DiscreteConvolution.isBohrAlmostPeriodic_apFourierEval`,
  `Function.exists_pos_le_norm_of_isBohrAlmostPeriodic_of_secondDiff_bdd`: Bochner almost
  periodicity of $\ell^1(\mathbb{R}^d)$ Fourier–Bohr transforms and the second-difference positive
  infimum criterion.
* `DiscreteConvolution.isUnit_two_add_single_eucOne`,
  `DiscreteConvolution.exists_inv_apFourierEval_two_add_single_eucOne`,
  `DiscreteConvolution.apFourierEval_one_sub_single_eucOne_zero`,
  `DiscreteConvolution.not_isUnit_one_sub_single_eucOne`: positive and negative witnesses in
  `AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1))`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Discrete $\ell^1(\mathbb{R}^d)$ Wiener–Bohr evaluation and countable-support bridge -/

namespace DiscreteConvolution

/-- For a function `f` on a nonempty type `α` taking values in a seminormed additive commutative
group, `0 < ⨅ t, ‖f t‖` holds if and only if `‖f t‖` is uniformly bounded below by a strictly
positive real constant `μ`. -/
theorem pos_iInf_norm_iff {α E : Type*} [Nonempty α] [SeminormedAddCommGroup E] (f : α → E) :
    (0 < ⨅ t : α, ‖f t‖) ↔ ∃ μ : ℝ, 0 < μ ∧ ∀ t : α, μ ≤ ‖f t‖ := by
  have hbdd : BddBelow (Set.range fun t : α ↦ ‖f t‖) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg (f t)⟩
  constructor
  · exact fun hpos ↦ ⟨⨅ t : α, ‖f t‖, hpos, fun t ↦ ciInf_le hbdd t⟩
  · rintro ⟨μ, hμ, hle⟩; exact hμ.trans_le (le_ciInf hle)

section ApFourierEval

variable {d : ℕ}

private lemma norm_exp_I_inner (t y : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ))‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal ⟪t, y⟫_ℝ

/-- The Wiener–Bohr Fourier evaluation of `a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))` at
`t : EuclideanSpace ℝ (Fin d)`:
`apFourierEval a t = ∑' y, a.ofConv y * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ))`. -/
def apFourierEval (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' y : EuclideanSpace ℝ (Fin d), a.ofConv y * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ))

/-- Definitional equation for `apFourierEval`. -/
theorem apFourierEval_def (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval a t =
      ∑' y : EuclideanSpace ℝ (Fin d), a.ofConv y * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)) :=
  rfl

/-- Every term family in `apFourierEval a t` is summable. -/
theorem summable_apFourierEval_term (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    Summable fun y : EuclideanSpace ℝ (Fin d) ↦
      a.ofConv y * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)) :=
  Summable.of_norm <| by
    simpa only [norm_mul, norm_exp_I_inner, mul_one] using a.summable_norm_ofConv

/-- Uniform sup-norm bound: `‖apFourierEval a t‖ ≤ ‖a‖`. -/
theorem norm_apFourierEval_le (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : ‖apFourierEval a t‖ ≤ ‖a‖ := by
  rw [apFourierEval_def, ← a.tsum_norm_ofConv]
  exact (norm_tsum_le_tsum_norm (summable_apFourierEval_term a t).norm).trans_eq <|
    tsum_congr fun _ ↦ by rw [norm_mul, norm_exp_I_inner, mul_one]

/-- Continuity of `apFourierEval a` on `EuclideanSpace ℝ (Fin d)`. -/
@[continuity, fun_prop]
theorem continuous_apFourierEval (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) :
    Continuous (apFourierEval a) :=
  continuous_tsum (fun _ ↦ by fun_prop) a.summable_norm_ofConv
    (fun _ _ ↦ by rw [norm_mul, norm_exp_I_inner, mul_one])

private lemma uniformContinuous_exp_I_inner (y : EuclideanSpace ℝ (Fin d)) :
    UniformContinuous fun t : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε / (‖y‖ + 1), div_pos hε (by positivity), fun {t₁ t₂} hdist ↦ ?_⟩
  have h1 : ‖Complex.exp (Complex.I * (⟪t₁, y⟫_ℝ : ℂ)) -
      Complex.exp (Complex.I * (⟪t₂, y⟫_ℝ : ℂ))‖ ≤ |⟪t₁, y⟫_ℝ - ⟪t₂, y⟫_ℝ| := by
    have hfactor : Complex.exp (Complex.I * (⟪t₁, y⟫_ℝ : ℂ)) -
        Complex.exp (Complex.I * (⟪t₂, y⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * (⟪t₂, y⟫_ℝ : ℂ)) *
          (Complex.exp (Complex.I * ((⟪t₁, y⟫_ℝ - ⟪t₂, y⟫_ℝ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, Complex.ofReal_sub]; ring_nf
    rw [hfactor, norm_mul, norm_exp_I_inner, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; ring
  have h2 : |⟪t₁, y⟫_ℝ - ⟪t₂, y⟫_ℝ| ≤ ‖t₁ - t₂‖ * ‖y‖ := by
    rw [← inner_sub_left]; exact abs_real_inner_le_norm (t₁ - t₂) y
  rw [dist_eq_norm] at hdist ⊢
  calc ‖Complex.exp (Complex.I * (⟪t₁, y⟫_ℝ : ℂ)) -
        Complex.exp (Complex.I * (⟪t₂, y⟫_ℝ : ℂ))‖ ≤ ‖t₁ - t₂‖ * ‖y‖ := h1.trans h2
    _ ≤ ‖t₁ - t₂‖ * (‖y‖ + 1) := by gcongr; linarith
    _ < (ε / (‖y‖ + 1)) * (‖y‖ + 1) := mul_lt_mul_of_pos_right hdist (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma uniformContinuous_finset_sum {ι α : Type*} [UniformSpace α]
    (F : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ F, UniformContinuous (f i)) :
    UniformContinuous fun x : α ↦ ∑ i ∈ F, f i x := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (uniformContinuous_const : UniformContinuous fun _ : α ↦ (0 : ℂ))
  | @insert i F hi ih =>
    have h1 := hf i (Finset.mem_insert_self i F)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

/-- Uniform continuity of `apFourierEval a` on `EuclideanSpace ℝ (Fin d)`. -/
theorem uniformContinuous_apFourierEval (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) :
    UniformContinuous (apFourierEval a) := by
  have hunif : TendstoUniformly
      (fun F : Finset (EuclideanSpace ℝ (Fin d)) ↦ fun t ↦
        ∑ y ∈ F, a.ofConv y * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)))
      (apFourierEval a) atTop :=
    tendstoUniformly_tsum a.summable_norm_ofConv
      (fun y t ↦ by rw [norm_mul, norm_exp_I_inner, mul_one])
  refine hunif.uniformContinuous (Eventually.of_forall fun F ↦ ?_).frequently
  refine uniformContinuous_finset_sum F _ fun y _ ↦ ?_
  have hmul : UniformContinuous fun z : ℂ ↦ a.ofConv y * z :=
    (LipschitzWith.of_dist_le_mul (α := ℂ) (β := ℂ) (K := ‖a.ofConv y‖₊) fun z₁ z₂ ↦ by
      rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, coe_nnNorm]).uniformContinuous
  exact hmul.comp (uniformContinuous_exp_I_inner y)

@[simp] theorem apFourierEval_zero (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval (0 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) t = 0 := by
  simp [apFourierEval_def]

@[simp] theorem apFourierEval_single (y : EuclideanSpace ℝ (Fin d)) (c : ℂ)
    (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval (AddLpOneAlgebra.single y c) t =
      c * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)) := by
  rw [apFourierEval_def, tsum_eq_single y
    (fun z hz ↦ by rw [AddLpOneAlgebra.ofConv_single_of_ne c hz, zero_mul]),
    AddLpOneAlgebra.ofConv_single_self]

@[simp] theorem apFourierEval_one (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval (1 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) t = 1 := by
  rw [AddLpOneAlgebra.one_def, apFourierEval_single]; simp

@[simp] theorem apFourierEval_add (a b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval (a + b) t = apFourierEval a t + apFourierEval b t := by
  simp only [apFourierEval_def, AddLpOneAlgebra.ofConv_add_apply, add_mul]
  exact (summable_apFourierEval_term a t).tsum_add (summable_apFourierEval_term b t)

@[simp] theorem apFourierEval_smul (c : ℂ) (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval (c • a) t = c * apFourierEval a t := by
  simp only [apFourierEval_def, AddLpOneAlgebra.ofConv_smul_apply, mul_assoc]
  exact (summable_apFourierEval_term a t).tsum_mul_left c

@[simp] theorem apFourierEval_mul (a b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval (a * b) t = apFourierEval a t * apFourierEval b t := by
  rw [apFourierEval_def, apFourierEval_def, apFourierEval_def]
  have ha : Summable fun y₁ : EuclideanSpace ℝ (Fin d) ↦
      ‖a.ofConv y₁ * Complex.exp (Complex.I * (⟪t, y₁⟫_ℝ : ℂ))‖ := by
    simpa only [norm_mul, norm_exp_I_inner, mul_one] using a.summable_norm_ofConv
  have hb : Summable fun y₂ : EuclideanSpace ℝ (Fin d) ↦
      ‖b.ofConv y₂ * Complex.exp (Complex.I * (⟪t, y₂⟫_ℝ : ℂ))‖ := by
    simpa only [norm_mul, norm_exp_I_inner, mul_one] using b.summable_norm_ofConv
  refine Eq.trans (tsum_congr fun y ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub ha hb).tsum_eq
  rw [AddLpOneAlgebra.ofConv_mul_apply]
  refine ((a.summable_ofConv_mul_sub b y).tsum_mul_right _).symm.trans (tsum_congr fun y₁ ↦ ?_)
  have hexp : Complex.exp (Complex.I * (⟪t, y₁⟫_ℝ : ℂ)) *
      Complex.exp (Complex.I * (⟪t, y - y₁⟫_ℝ : ℂ)) =
      Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← inner_add_right, add_sub_cancel]
  rw [← hexp]; ring

@[simp] theorem apFourierEval_star (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval (star a) t = star (apFourierEval a t) := by
  change (∑' y : EuclideanSpace ℝ (Fin d),
      star (a.ofConv (-y)) * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ))) =
    starRingEnd ℂ (∑' y : EuclideanSpace ℝ (Fin d),
      a.ofConv y * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)))
  refine Eq.symm <| (Complex.conj_tsum _).trans <|
    ((Equiv.neg (EuclideanSpace ℝ (Fin d))).tsum_eq _).symm.trans (tsum_congr fun y ↦ ?_)
  simp only [Equiv.neg_apply, map_mul, RCLike.star_def]; congr 1
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_right,
    Complex.ofReal_neg]
  congr 1; ring

/-- Evaluation of `apFourierEval · t` bundled as a unital $\star$-algebra homomorphism
`AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) →⋆ₐ[ℂ] ℂ`. -/
def apFourierEvalStarAlgHom (t : EuclideanSpace ℝ (Fin d)) :
    AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) →⋆ₐ[ℂ] ℂ where
  toFun a := apFourierEval a t
  map_one' := apFourierEval_one t
  map_mul' a b := apFourierEval_mul a b t
  map_zero' := apFourierEval_zero t
  map_add' a b := apFourierEval_add a b t
  commutes' c := by rw [AddLpOneAlgebra.algebraMap_eq_single, apFourierEval_single]; simp
  map_star' a := apFourierEval_star a t

@[simp, grind =] theorem apFourierEvalStarAlgHom_apply (t : EuclideanSpace ℝ (Fin d))
    (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) :
    apFourierEvalStarAlgHom t a = apFourierEval a t := rfl

end ApFourierEval

section CountableBridge

/-- Every element of `AddLpOneAlgebra G` has countable support. -/
theorem countable_support_ofConv {G : Type*} [AddGroup G] (a : AddLpOneAlgebra G) :
    (Function.support a.ofConv).Countable := by
  have hsupp : Function.support a.ofConv = Function.support fun g : G ↦ ‖a.ofConv g‖ := by
    ext g; simp [Function.mem_support]
  rw [hsupp]; exact a.summable_norm_ofConv.countable_support

variable {d : ℕ}

private lemma extend_subtype_map {α β γ : Type*} [Zero β] [Zero γ] {Y : Set α}
    (g : α → β → γ) (hg0 : ∀ a, g a 0 = 0) (q : Y → β) :
    (fun y : α ↦ g y (Function.extend (Subtype.val : Y → α) q 0 y)) =
      Function.extend (Subtype.val : Y → α) (fun y : Y ↦ g y.1 (q y)) 0 := by
  ext y
  by_cases hy : y ∈ Y
  · have h1 := Subtype.coe_injective.extend_apply q (0 : α → β) ⟨y, hy⟩
    have h2 := Subtype.coe_injective.extend_apply (fun y : Y ↦ g y.1 (q y)) (0 : α → γ) ⟨y, hy⟩
    rw [h1]; exact h2.symm
  · have hnr : y ∉ Set.range (Subtype.val : Y → α) := fun ⟨x, hx⟩ ↦ hy (hx ▸ x.2)
    rw [Function.extend_apply' _ _ _ hnr, Function.extend_apply' _ _ _ hnr, Pi.zero_apply,
      Pi.zero_apply, hg0]

/-- Construct an element of `AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))` from an $\ell^1$ family
`q : Y → ℂ` on a countable subset `Y ⊆ EuclideanSpace ℝ (Fin d)`, extended by `0` outside `Y`. -/
def ofCountableSummable {Y : Set (EuclideanSpace ℝ (Fin d))} (_ : Y.Countable)
    (q : Y → ℂ) (hq : Summable fun y : Y ↦ ‖q y‖) :
    AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) :=
  AddLpOneAlgebra.toConv
    ⟨Function.extend (Subtype.val : Y → EuclideanSpace ℝ (Fin d)) q 0, by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_one, Real.rpow_one]
      rw [extend_subtype_map (fun _ z ↦ ‖z‖) (fun _ ↦ norm_zero) q]
      exact (summable_extend_zero Subtype.coe_injective).2 hq⟩

@[simp] theorem ofConv_ofCountableSummable_mem {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Y.Countable) (q : Y → ℂ) (hq : Summable fun y : Y ↦ ‖q y‖)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Y) :
    (ofCountableSummable hY q hq).ofConv y = q ⟨y, hy⟩ :=
  Subtype.coe_injective.extend_apply q 0 ⟨y, hy⟩

@[simp] theorem ofConv_ofCountableSummable_notMem {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Y.Countable) (q : Y → ℂ) (hq : Summable fun y : Y ↦ ‖q y‖)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ Y) :
    (ofCountableSummable hY q hq).ofConv y = 0 :=
  Function.extend_apply' q (0 : EuclideanSpace ℝ (Fin d) → ℂ) y fun ⟨x, hx⟩ ↦ hy (hx ▸ x.2)

/-- Fourier evaluation of `ofCountableSummable hY q hq` reduces to a `tsum` over `Y`. -/
theorem apFourierEval_ofCountableSummable {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Y.Countable) (q : Y → ℂ) (hq : Summable fun y : Y ↦ ‖q y‖)
    (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval (ofCountableSummable hY q hq) t =
      ∑' y : Y, q y * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ)) := by
  rw [apFourierEval_def]
  have hof : (ofCountableSummable hY q hq).ofConv =
      Function.extend (Subtype.val : Y → EuclideanSpace ℝ (Fin d)) q 0 := rfl
  rw [hof, extend_subtype_map (fun y z ↦ z * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)))
    (fun _ ↦ zero_mul _) q, tsum_extend_zero Subtype.coe_injective]

/-- The $\ell^1$ norm of `ofCountableSummable hY q hq` equals `∑' y : Y, ‖q y‖`. -/
theorem norm_ofCountableSummable {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Y.Countable) (q : Y → ℂ) (hq : Summable fun y : Y ↦ ‖q y‖) :
    ‖ofCountableSummable hY q hq‖ = ∑' y : Y, ‖q y‖ := by
  rw [← AddLpOneAlgebra.tsum_norm_ofConv]
  have hof : (ofCountableSummable hY q hq).ofConv =
      Function.extend (Subtype.val : Y → EuclideanSpace ℝ (Fin d)) q 0 := rfl
  rw [hof, extend_subtype_map (fun _ z ↦ ‖z‖) (fun _ ↦ norm_zero) q,
    tsum_extend_zero Subtype.coe_injective]

end CountableBridge

end DiscreteConvolution

/-! ### 2. The Bohr compactification `BohrEuc d` of discrete $\mathbb{R}^d$ -/

/-- The Bohr compactification of discrete `EuclideanSpace ℝ (Fin d)`, realized as the closed
subgroup of `EuclideanSpace ℝ (Fin d) → Circle` consisting of all algebraic additive characters
endowed with the topology of pointwise convergence. -/
structure BohrEuc (d : ℕ) where
  /-- The underlying additive character `EuclideanSpace ℝ (Fin d) → Circle`. -/
  toFun : EuclideanSpace ℝ (Fin d) → Circle
  /-- An additive character maps `0` to `1`. -/
  map_zero' : toFun 0 = 1
  /-- An additive character converts addition to multiplication. -/
  map_add' : ∀ x y : EuclideanSpace ℝ (Fin d), toFun (x + y) = toFun x * toFun y

namespace BohrEuc

section GroupAndTopology

variable {d : ℕ}

/-- Coercion of a character in `BohrEuc d` to a circle-valued function. -/
instance : FunLike (BohrEuc d) (EuclideanSpace ℝ (Fin d)) Circle where
  coe := BohrEuc.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {χ ψ : BohrEuc d} (h : ∀ y : EuclideanSpace ℝ (Fin d), χ y = ψ y) : χ = ψ :=
  DFunLike.ext χ ψ h

@[simp] theorem coe_mk (f : EuclideanSpace ℝ (Fin d) → Circle) (h0 : f 0 = 1)
    (hadd : ∀ x y : EuclideanSpace ℝ (Fin d), f (x + y) = f x * f y)
    (y : EuclideanSpace ℝ (Fin d)) : (⟨f, h0, hadd⟩ : BohrEuc d) y = f y := rfl

@[simp] theorem map_zero (χ : BohrEuc d) : χ 0 = 1 := χ.map_zero'

@[simp] theorem map_add (χ : BohrEuc d) (x y : EuclideanSpace ℝ (Fin d)) :
    χ (x + y) = χ x * χ y := χ.map_add' x y

@[simp] theorem map_neg (χ : BohrEuc d) (y : EuclideanSpace ℝ (Fin d)) : χ (-y) = (χ y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← χ.map_add, neg_add_cancel, χ.map_zero]

@[simp] theorem map_sub (χ : BohrEuc d) (x y : EuclideanSpace ℝ (Fin d)) :
    χ (x - y) = χ x / χ y := by rw [sub_eq_add_neg, χ.map_add, χ.map_neg, div_eq_mul_inv]

/-- Pointwise commutative group structure on `BohrEuc d`. -/
instance : CommGroup (BohrEuc d) where
  one := ⟨fun _ ↦ 1, rfl, fun _ _ ↦ (mul_one 1).symm⟩
  mul χ ψ := ⟨fun y ↦ χ y * ψ y, by simp, fun x y ↦ by simp [mul_mul_mul_comm]⟩
  inv χ := ⟨fun y ↦ (χ y)⁻¹, by simp, fun x y ↦ by simp [mul_comm]⟩
  div χ ψ := ⟨fun y ↦ χ y / ψ y, by simp, fun x y ↦ by rw [map_add, map_add, div_mul_div_comm]⟩
  mul_assoc _ _ _ := BohrEuc.ext fun y ↦ mul_assoc _ _ _
  one_mul _ := BohrEuc.ext fun y ↦ one_mul _
  mul_one _ := BohrEuc.ext fun y ↦ mul_one _
  inv_mul_cancel χ := BohrEuc.ext fun y ↦ inv_mul_cancel (χ y)
  mul_comm _ _ := BohrEuc.ext fun y ↦ mul_comm _ _
  div_eq_mul_inv _ _ := BohrEuc.ext fun y ↦ div_eq_mul_inv _ _

@[simp] theorem one_apply (y : EuclideanSpace ℝ (Fin d)) : (1 : BohrEuc d) y = 1 := rfl

@[simp] theorem mul_apply (χ ψ : BohrEuc d) (y : EuclideanSpace ℝ (Fin d)) :
    (χ * ψ) y = χ y * ψ y := rfl

@[simp] theorem inv_apply (χ : BohrEuc d) (y : EuclideanSpace ℝ (Fin d)) : χ⁻¹ y = (χ y)⁻¹ := rfl

@[simp] theorem div_apply (χ ψ : BohrEuc d) (y : EuclideanSpace ℝ (Fin d)) :
    (χ / ψ) y = χ y / ψ y := rfl

/-- The pointwise-convergence topology on `BohrEuc d`, induced from
`EuclideanSpace ℝ (Fin d) → Circle`. -/
instance : TopologicalSpace (BohrEuc d) :=
  TopologicalSpace.induced
    (fun χ : BohrEuc d ↦ (χ : EuclideanSpace ℝ (Fin d) → Circle)) inferInstance

theorem isInducing_coeFun :
    IsInducing (fun χ : BohrEuc d ↦ (χ : EuclideanSpace ℝ (Fin d) → Circle)) := ⟨rfl⟩

@[continuity, fun_prop] theorem continuous_coeFun :
    Continuous (fun χ : BohrEuc d ↦ (χ : EuclideanSpace ℝ (Fin d) → Circle)) :=
  isInducing_coeFun.continuous

@[continuity, fun_prop] theorem continuous_eval (y : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun χ : BohrEuc d ↦ χ y) := (continuous_apply y).comp continuous_coeFun

/-- The image of `BohrEuc d` in `EuclideanSpace ℝ (Fin d) → Circle` is closed. -/
theorem isClosed_range_coeFun :
    IsClosed (Set.range (fun χ : BohrEuc d ↦ (χ : EuclideanSpace ℝ (Fin d) → Circle))) := by
  have hrange : Set.range (fun χ : BohrEuc d ↦ (χ : EuclideanSpace ℝ (Fin d) → Circle)) =
      {f : EuclideanSpace ℝ (Fin d) → Circle | f 0 = 1} ∩
        ⋂ (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)),
          {f : EuclideanSpace ℝ (Fin d) → Circle | f (x + y) = f x * f y} := by
    ext f; simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨χ, hχ⟩ ↦ hχ ▸ ⟨χ.map_zero, fun x y ↦ χ.map_add x y⟩,
      fun ⟨h0, hadd⟩ ↦ ⟨⟨f, h0, hadd⟩, rfl⟩⟩
  rw [hrange]
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).mul (continuous_apply y)))

/-- The coercion `BohrEuc d → (EuclideanSpace ℝ (Fin d) → Circle)` is a closed embedding. -/
theorem isClosedEmbedding_coeFun :
    IsClosedEmbedding (fun χ : BohrEuc d ↦ (χ : EuclideanSpace ℝ (Fin d) → Circle)) where
  toIsInducing := isInducing_coeFun
  injective := DFunLike.coe_injective
  isClosed_range := isClosed_range_coeFun

instance : T2Space (BohrEuc d) := isClosedEmbedding_coeFun.isEmbedding.t2Space

instance : CompactSpace (BohrEuc d) := isClosedEmbedding_coeFun.compactSpace

instance : IsTopologicalGroup (BohrEuc d) where
  continuous_mul := by
    rw [isInducing_coeFun.continuous_iff]
    exact continuous_pi fun y ↦
      ((continuous_eval y).comp continuous_fst).mul ((continuous_eval y).comp continuous_snd)
  continuous_inv := by
    rw [isInducing_coeFun.continuous_iff]
    exact continuous_pi fun y ↦ (continuous_eval y).inv

instance : MeasurableSpace (BohrEuc d) := borel (BohrEuc d)

instance : BorelSpace (BohrEuc d) := ⟨rfl⟩

end GroupAndTopology

section DualityAndEmbedding

variable {d : ℕ}

/-- The canonical evaluation character `χ ↦ χ y` on `BohrEuc d` for
`y : EuclideanSpace ℝ (Fin d)`. -/
def bohrEucEvalChar (y : EuclideanSpace ℝ (Fin d)) : PontryaginDual (BohrEuc d) where
  toFun χ := χ y
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_eval y

theorem bohrEucEvalChar_def (y : EuclideanSpace ℝ (Fin d)) :
    bohrEucEvalChar y =
      { toFun := fun χ ↦ χ y, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        continuous_toFun := continuous_eval y } := rfl

@[simp, grind =] theorem bohrEucEvalChar_apply (y : EuclideanSpace ℝ (Fin d)) (χ : BohrEuc d) :
    bohrEucEvalChar y χ = χ y := rfl

@[simp] theorem bohrEucEvalChar_zero : bohrEucEvalChar (0 : EuclideanSpace ℝ (Fin d)) = 1 :=
  PontryaginDual.ext fun χ ↦ χ.map_zero

theorem bohrEucEvalChar_add (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    bohrEucEvalChar (y₁ + y₂) = bohrEucEvalChar y₁ * bohrEucEvalChar y₂ :=
  PontryaginDual.ext fun χ ↦ χ.map_add y₁ y₂

theorem bohrEucEvalChar_neg (y : EuclideanSpace ℝ (Fin d)) :
    bohrEucEvalChar (-y) = (bohrEucEvalChar y)⁻¹ :=
  PontryaginDual.ext fun χ ↦ χ.map_neg y

/-- `bohrEucEvalChar` as a group homomorphism into `PontryaginDual (BohrEuc d)`. -/
def bohrEucEvalCharHom :
    Multiplicative (EuclideanSpace ℝ (Fin d)) →* PontryaginDual (BohrEuc d) where
  toFun y := bohrEucEvalChar y.toAdd
  map_one' := bohrEucEvalChar_zero
  map_mul' y₁ y₂ := bohrEucEvalChar_add y₁.toAdd y₂.toAdd

@[simp, grind =] theorem bohrEucEvalCharHom_apply (y : Multiplicative (EuclideanSpace ℝ (Fin d))) :
    bohrEucEvalCharHom y = bohrEucEvalChar y.toAdd := rfl

/-- The canonical continuous embedding `euclidToBohr : EuclideanSpace ℝ (Fin d) → BohrEuc d`,
sending `t` to `y ↦ Circle.exp ⟪t, y⟫_ℝ`. -/
def euclidToBohr (t : EuclideanSpace ℝ (Fin d)) : BohrEuc d where
  toFun y := Circle.exp ⟪t, y⟫_ℝ
  map_zero' := by simp
  map_add' y₁ y₂ := by rw [inner_add_right, Circle.exp_add]

theorem euclidToBohr_def (t : EuclideanSpace ℝ (Fin d)) :
    euclidToBohr t = ⟨fun y ↦ Circle.exp ⟪t, y⟫_ℝ, by simp,
      fun y₁ y₂ ↦ by rw [inner_add_right, Circle.exp_add]⟩ := rfl

@[simp, grind =] theorem euclidToBohr_apply (t y : EuclideanSpace ℝ (Fin d)) :
    euclidToBohr t y = Circle.exp ⟪t, y⟫_ℝ := rfl

@[simp] theorem euclidToBohr_zero : euclidToBohr (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  ext y; simp

theorem euclidToBohr_add (t₁ t₂ : EuclideanSpace ℝ (Fin d)) :
    euclidToBohr (t₁ + t₂) = euclidToBohr t₁ * euclidToBohr t₂ := by
  ext y; simp [inner_add_left, Circle.exp_add]

theorem euclidToBohr_neg (t : EuclideanSpace ℝ (Fin d)) :
    euclidToBohr (-t) = (euclidToBohr t)⁻¹ := by ext y; simp [inner_neg_left]

/-- `euclidToBohr` as a group homomorphism into `BohrEuc d`. -/
def euclidToBohrHom : Multiplicative (EuclideanSpace ℝ (Fin d)) →* BohrEuc d where
  toFun t := euclidToBohr t.toAdd
  map_one' := euclidToBohr_zero
  map_mul' t₁ t₂ := euclidToBohr_add t₁.toAdd t₂.toAdd

@[simp, grind =] theorem euclidToBohrHom_apply (t : Multiplicative (EuclideanSpace ℝ (Fin d))) :
    euclidToBohrHom t = euclidToBohr t.toAdd := rfl

@[continuity, fun_prop] theorem continuous_euclidToBohr :
    Continuous (euclidToBohr (d := d)) := by
  rw [isInducing_coeFun.continuous_iff]
  exact continuous_pi fun y ↦ Circle.exp.continuous.comp (continuous_id.inner continuous_const)

private lemma eq_zero_of_forall_circleExp_inner_eq_one {u : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ t : EuclideanSpace ℝ (Fin d), Circle.exp ⟪t, u⟫_ℝ = 1) : u = 0 := by
  by_contra hne
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hval := hu ((Real.pi / ‖u‖ ^ 2) • u)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm] at hval
  exact Circle.exp_pi_ne_one hval

/-- The embedding `euclidToBohr : EuclideanSpace ℝ (Fin d) → BohrEuc d` is injective. -/
theorem euclidToBohr_injective : Function.Injective (euclidToBohr (d := d)) := by
  intro t₁ t₂ h
  refine sub_eq_zero.mp <| eq_zero_of_forall_circleExp_inner_eq_one fun y ↦ ?_
  have hy : Circle.exp ⟪t₁, y⟫_ℝ = Circle.exp ⟪t₂, y⟫_ℝ := DFunLike.congr_fun h y
  rw [real_inner_comm, inner_sub_left, Circle.exp_sub, hy, div_self']

/-- The evaluation character map `bohrEucEvalChar : EuclideanSpace ℝ (Fin d) → PontryaginDual
(BohrEuc d)` is injective. -/
theorem bohrEucEvalChar_injective : Function.Injective (bohrEucEvalChar (d := d)) := by
  intro y₁ y₂ h
  refine sub_eq_zero.mp <| eq_zero_of_forall_circleExp_inner_eq_one fun t ↦ ?_
  have ht : Circle.exp ⟪t, y₁⟫_ℝ = Circle.exp ⟪t, y₂⟫_ℝ := DFunLike.congr_fun h (euclidToBohr t)
  rw [inner_sub_right, Circle.exp_sub, ht, div_self']

/-- Every continuous character of `BohrEuc d` is an evaluation character `bohrEucEvalChar y`. -/
theorem bohrEucEvalChar_surjective : Function.Surjective (bohrEucEvalChar (d := d)) := by
  have htop : (bohrEucEvalCharHom (d := d)).range = ⊤ := by
    refine PontryaginDual.subgroup_eq_top_of_separatesPoints _ fun χ₁ χ₂ hne ↦ ?_
    have hex : ∃ y : EuclideanSpace ℝ (Fin d), χ₁ y ≠ χ₂ y := by
      by_contra hall; push Not at hall; exact hne (BohrEuc.ext hall)
    obtain ⟨y, hy⟩ := hex
    exact ⟨bohrEucEvalChar y, ⟨Multiplicative.ofAdd y, rfl⟩, hy⟩
  intro γ
  obtain ⟨y, rfl⟩ := show γ ∈ (bohrEucEvalCharHom (d := d)).range from htop ▸ trivial
  exact ⟨y.toAdd, rfl⟩

/-- **Density of $\mathbb{R}^d$ inside `BohrEuc d`.** The image of `euclidToBohr` is dense in
`BohrEuc d`. -/
theorem denseRange_euclidToBohr : DenseRange (euclidToBohr (d := d)) := by
  let K : Subgroup (BohrEuc d) := (euclidToBohrHom (d := d)).range.topologicalClosure
  have : IsClosed (K : Set (BohrEuc d)) :=
    (euclidToBohrHom (d := d)).range.isClosed_topologicalClosure
  have hK_top : K = ⊤ := by
    by_contra hne
    have hex : ∃ χ : BohrEuc d, χ ∉ K := by
      by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun χ _ ↦ hall χ)
    obtain ⟨χ, hχ⟩ := hex
    have : T2Space (BohrEuc d ⧸ K) := inferInstance
    have hq_ne : (χ : BohrEuc d ⧸ K) ≠ 1 := fun h1 ↦ hχ ((QuotientGroup.eq_one_iff χ).mp h1)
    obtain ⟨ψ, hψ⟩ := PontryaginDual.exists_character_apply_ne hq_ne
    let γ : PontryaginDual (BohrEuc d) :=
      { toFun g := ψ (g : BohrEuc d ⧸ K), map_one' := by simp, map_mul' _ _ := by simp
        continuous_toFun := (map_continuous ψ).comp QuotientGroup.continuous_mk }
    obtain ⟨y, ht⟩ := bohrEucEvalChar_surjective γ
    have hvan : ∀ t : EuclideanSpace ℝ (Fin d), Circle.exp ⟪t, y⟫_ℝ = 1 := fun t ↦ by
      have htK : euclidToBohr t ∈ K :=
        Subgroup.le_topologicalClosure _ ⟨Multiplicative.ofAdd t, rfl⟩
      have hq1 : ((euclidToBohr t : BohrEuc d) : BohrEuc d ⧸ K) = 1 :=
        (QuotientGroup.eq_one_iff (euclidToBohr t)).mpr htK
      calc Circle.exp ⟪t, y⟫_ℝ = bohrEucEvalChar y (euclidToBohr t) := rfl
        _ = γ (euclidToBohr t) := by rw [ht]
        _ = ψ ((euclidToBohr t : BohrEuc d) : BohrEuc d ⧸ K) := rfl
        _ = 1 := by rw [hq1, map_one]
    have hγ1 : γ = 1 := by
      rw [← ht, eq_zero_of_forall_circleExp_inner_eq_one hvan, bohrEucEvalChar_zero]
    have hψχ : ψ (χ : BohrEuc d ⧸ K) = 1 := by change γ χ = 1; rw [hγ1, PontryaginDual.one_apply]
    exact hψ (by rw [hψχ, map_one])
  rw [DenseRange, dense_iff_closure_eq]
  have hrange : Set.range (euclidToBohr (d := d)) = ((euclidToBohrHom (d := d)).range : Set _) := by
    ext χ; simp only [Set.mem_range, SetLike.mem_coe, MonoidHom.mem_range, euclidToBohrHom_apply]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t.toAdd, ht⟩⟩
  rw [hrange]
  exact congrArg (fun S : Subgroup (BohrEuc d) ↦ (S : Set (BohrEuc d))) hK_top

end DualityAndEmbedding

section BohrEvaluation

open DiscreteConvolution

variable {d : ℕ}

/-- Extension of `apFourierEval a` to the Bohr compactification `BohrEuc d`, sending `χ` to
`∑' y, a.ofConv y * (χ y : ℂ)`. -/
def bohrEval (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) : C(BohrEuc d, ℂ) where
  toFun χ := ∑' y : EuclideanSpace ℝ (Fin d), a.ofConv y * (χ y : ℂ)
  continuous_toFun :=
    continuous_tsum (fun y ↦ continuous_const.mul (continuous_subtype_val.comp (continuous_eval y)))
      a.summable_norm_ofConv (fun y χ ↦ by rw [norm_mul, Circle.norm_coe, mul_one])

theorem bohrEval_def (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) (χ : BohrEuc d) :
    bohrEval a χ = ∑' y : EuclideanSpace ℝ (Fin d), a.ofConv y * (χ y : ℂ) := rfl

theorem bohrEval_apply (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (χ : BohrEuc d) :
    bohrEval a χ = ∑' y : EuclideanSpace ℝ (Fin d), a.ofConv y * (χ y : ℂ) := rfl

theorem summable_bohrEval_term (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) (χ : BohrEuc d) :
    Summable fun y : EuclideanSpace ℝ (Fin d) ↦ a.ofConv y * (χ y : ℂ) :=
  Summable.of_norm <| by
    simpa only [norm_mul, Circle.norm_coe, mul_one] using a.summable_norm_ofConv

theorem norm_bohrEval_le (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) : ‖bohrEval a‖ ≤ ‖a‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg a)]
  intro χ; rw [bohrEval_apply, ← a.tsum_norm_ofConv]
  exact (norm_tsum_le_tsum_norm (summable_bohrEval_term a χ).norm).trans_eq <|
    tsum_congr fun _ ↦ by rw [norm_mul, Circle.norm_coe, mul_one]

@[simp] theorem bohrEval_zero : bohrEval (0 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) = 0 := by
  ext χ; simp [bohrEval_apply]

@[simp] theorem bohrEval_single (y : EuclideanSpace ℝ (Fin d)) (c : ℂ) :
    bohrEval (AddLpOneAlgebra.single y c) =
      c • PontryaginDual.toContinuousMapℂ (bohrEucEvalChar y) := by
  ext χ
  rw [bohrEval_apply, ContinuousMap.smul_apply, smul_eq_mul, PontryaginDual.toContinuousMapℂ_apply,
    bohrEucEvalChar_apply, tsum_eq_single y
    (fun z hz ↦ by rw [AddLpOneAlgebra.ofConv_single_of_ne c hz, zero_mul]),
    AddLpOneAlgebra.ofConv_single_self]

@[simp] theorem bohrEval_one : bohrEval (1 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) = 1 := by
  ext χ; rw [AddLpOneAlgebra.one_def, bohrEval_single]; simp

@[simp] theorem bohrEval_add (a b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) :
    bohrEval (a + b) = bohrEval a + bohrEval b := by
  ext χ
  simp only [ContinuousMap.add_apply, bohrEval_apply, AddLpOneAlgebra.ofConv_add_apply, add_mul]
  exact (summable_bohrEval_term a χ).tsum_add (summable_bohrEval_term b χ)

@[simp] theorem bohrEval_smul (c : ℂ) (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) :
    bohrEval (c • a) = c • bohrEval a := by
  ext χ
  simp only [ContinuousMap.smul_apply, smul_eq_mul, bohrEval_apply,
    AddLpOneAlgebra.ofConv_smul_apply, mul_assoc]
  exact (summable_bohrEval_term a χ).tsum_mul_left c

@[simp] theorem bohrEval_mul (a b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) :
    bohrEval (a * b) = bohrEval a * bohrEval b := by
  ext χ; rw [ContinuousMap.mul_apply, bohrEval_apply, bohrEval_apply, bohrEval_apply]
  have ha : Summable fun y₁ : EuclideanSpace ℝ (Fin d) ↦ ‖a.ofConv y₁ * (χ y₁ : ℂ)‖ := by
    simpa only [norm_mul, Circle.norm_coe, mul_one] using a.summable_norm_ofConv
  have hb : Summable fun y₂ : EuclideanSpace ℝ (Fin d) ↦ ‖b.ofConv y₂ * (χ y₂ : ℂ)‖ := by
    simpa only [norm_mul, Circle.norm_coe, mul_one] using b.summable_norm_ofConv
  refine Eq.trans (tsum_congr fun y ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub ha hb).tsum_eq
  rw [AddLpOneAlgebra.ofConv_mul_apply]
  refine ((a.summable_ofConv_mul_sub b y).tsum_mul_right _).symm.trans (tsum_congr fun y₁ ↦ ?_)
  have hχ : (χ y₁ : ℂ) * (χ (y - y₁) : ℂ) = (χ y : ℂ) := by
    rw [← Circle.coe_mul, ← χ.map_add, add_sub_cancel]
  rw [← hχ]; ring

@[simp] theorem bohrEval_star (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) :
    bohrEval (star a) = star (bohrEval a) := by
  ext χ; rw [ContinuousMap.star_apply, bohrEval_apply, bohrEval_apply]
  change (∑' y : EuclideanSpace ℝ (Fin d), star (a.ofConv (-y)) * (χ y : ℂ)) =
    starRingEnd ℂ (∑' y : EuclideanSpace ℝ (Fin d), a.ofConv y * (χ y : ℂ))
  refine Eq.symm <| (Complex.conj_tsum _).trans <|
    ((Equiv.neg (EuclideanSpace ℝ (Fin d))).tsum_eq _).symm.trans (tsum_congr fun y ↦ ?_)
  simp only [Equiv.neg_apply, map_mul, RCLike.star_def]; congr 1
  rw [← Circle.coe_inv_eq_conj, ← χ.map_neg, neg_neg]

/-- `bohrEval` bundled as a unital $\star$-algebra homomorphism
`AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) →⋆ₐ[ℂ] C(BohrEuc d, ℂ)`. -/
def bohrEvalStarAlgHom :
    AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) →⋆ₐ[ℂ] C(BohrEuc d, ℂ) where
  toFun := bohrEval
  map_one' := bohrEval_one
  map_mul' := bohrEval_mul
  map_zero' := bohrEval_zero
  map_add' := bohrEval_add
  commutes' c := by rw [AddLpOneAlgebra.algebraMap_eq_single, bohrEval_single]; ext χ; simp
  map_star' := bohrEval_star

@[simp, grind =] theorem bohrEvalStarAlgHom_apply
    (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) : bohrEvalStarAlgHom a = bohrEval a := rfl

/-- Evaluating `bohrEval a` along `euclidToBohr t` recovers `apFourierEval a t`. -/
theorem bohrEval_euclidToBohr (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    bohrEval a (euclidToBohr t) = apFourierEval a t := by
  rw [bohrEval_apply, apFourierEval_def]
  refine tsum_congr fun y ↦ ?_
  rw [euclidToBohr_apply, Circle.coe_exp, mul_comm Complex.I]

/-- Every unital $\mathbb{C}$-algebra homomorphism
`φ : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) →ₐ[ℂ] ℂ` is given by `bohrEval · χ` for some
character `χ : BohrEuc d`. -/
theorem exists_bohrEuc_eq_algHom
    (φ : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) →ₐ[ℂ] ℂ) :
    ∃ χ : BohrEuc d, ∀ a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)), φ a = bohrEval a χ := by
  have hnorm (y : EuclideanSpace ℝ (Fin d)) : ‖φ (AddLpOneAlgebra.single y 1)‖ = 1 := by
    have h1 : ‖φ (AddLpOneAlgebra.single y 1)‖ ≤ 1 := by
      simpa using AddLpOneAlgebra.norm_algHom_le φ (AddLpOneAlgebra.single y 1)
    have h2 : ‖φ (AddLpOneAlgebra.single (-y) 1)‖ ≤ 1 := by
      simpa using AddLpOneAlgebra.norm_algHom_le φ (AddLpOneAlgebra.single (-y) 1)
    have hprod : ‖φ (AddLpOneAlgebra.single y 1)‖ * ‖φ (AddLpOneAlgebra.single (-y) 1)‖ = 1 := by
      rw [← norm_mul, ← map_mul, AddLpOneAlgebra.single_mul_single, add_neg_cancel, mul_one,
        ← AddLpOneAlgebra.one_def, map_one, norm_one]
    nlinarith [norm_nonneg (φ (AddLpOneAlgebra.single y 1)),
      norm_nonneg (φ (AddLpOneAlgebra.single (-y) 1))]
  let χ : BohrEuc d :=
    { toFun y := ⟨φ (AddLpOneAlgebra.single y 1), mem_sphere_zero_iff_norm.mpr (hnorm y)⟩
      map_zero' := Circle.ext <| by simp [← AddLpOneAlgebra.one_def]
      map_add' y₁ y₂ := Circle.ext <| by
        change φ (AddLpOneAlgebra.single (y₁ + y₂) 1) =
          φ (AddLpOneAlgebra.single y₁ 1) * φ (AddLpOneAlgebra.single y₂ 1)
        rw [← map_mul, AddLpOneAlgebra.single_mul_single, mul_one] }
  refine ⟨χ, fun a ↦ ?_⟩
  let φCLM : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ :=
    φ.toLinearMap.mkContinuous 1 fun b ↦ by simpa using AddLpOneAlgebra.norm_algHom_le φ b
  have hsum := (AddLpOneAlgebra.hasSum_single a).mapL φCLM
  have hterm (y : EuclideanSpace ℝ (Fin d)) :
      φCLM (AddLpOneAlgebra.single y (a.ofConv y)) = a.ofConv y * (χ y : ℂ) := by
    change φ (AddLpOneAlgebra.single y (a.ofConv y)) = a.ofConv y * φ (AddLpOneAlgebra.single y 1)
    rw [show AddLpOneAlgebra.single y (a.ofConv y) =
        a.ofConv y • AddLpOneAlgebra.single y 1 by
      rw [← AddLpOneAlgebra.single_smul, mul_one], AlgHom.map_smul_of_tower, smul_eq_mul]
  simp_rw [hterm] at hsum
  exact hsum.tsum_eq.symm

end BohrEvaluation

end BohrEuc

/-! ### 3. Wiener–Bohr $1/f$ theorem, continuous logarithm, and Parseval's inequality -/

namespace BohrEuc

open DiscreteConvolution

variable {d : ℕ}

/-- **Haar orthogonality on `BohrEuc d`.** Integrating `bohrEval a χ * star (χ y₀ : ℂ)` against
normalized Haar measure `TauCeti.haarProb (BohrEuc d)` recovers the `y₀`-th coefficient
`a.ofConv y₀`. -/
theorem integral_bohrEval_mul_conj_char (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ χ : BohrEuc d, bohrEval a χ * star (χ y₀ : ℂ) ∂(TauCeti.haarProb (BohrEuc d)) =
      a.ofConv y₀ := by
  let m := TauCeti.haarProb (BohrEuc d)
  let S : Set (EuclideanSpace ℝ (Fin d)) := Function.support a.ofConv
  have : Countable S := (countable_support_ofConv a).to_subtype
  let F : S → BohrEuc d → ℂ := fun y χ ↦ a.ofConv y.1 * (χ y.1 : ℂ) * star (χ y₀ : ℂ)
  have hF_meas : ∀ y : S, AEStronglyMeasurable (F y) m := fun y ↦
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_eval y.1))).mul
      (continuous_star.comp (continuous_subtype_val.comp
        (continuous_eval y₀)))).aestronglyMeasurable
  have hF_enorm : ∀ y : S, ∫⁻ χ : BohrEuc d, ‖F y χ‖ₑ ∂m = ‖a.ofConv y.1‖ₑ := fun y ↦ by
    have hconst : (fun χ : BohrEuc d ↦ ‖F y χ‖ₑ) = fun _ ↦ ‖a.ofConv y.1‖ₑ := by
      ext χ
      simp only [F, eNorm_eq_nnNorm, nnNorm_mul, nnNorm_star, Circle.nnNorm_coe, mul_one]
    rw [hconst, lintegral_const, measure_univ, mul_one]
  have hF_sum : ∑' y : S, ∫⁻ χ : BohrEuc d, ‖F y χ‖ₑ ∂m ≠ ∞ := by
    simp_rw [hF_enorm]
    have hle : ∑' y : S, ‖a.ofConv y.1‖ₑ ≤ ∑' y : EuclideanSpace ℝ (Fin d), ‖a.ofConv y‖ₑ :=
      tsum_comp_le_tsum_of_injective Subtype.coe_injective (fun y ↦ ‖a.ofConv y‖ₑ)
    rw [(lp.hasSum_enorm_one a.ofConv).tsum_eq] at hle
    exact ne_top_of_le_ne_top eNorm_ne_top hle
  have heq : (fun χ : BohrEuc d ↦ bohrEval a χ * star (χ y₀ : ℂ)) =
      fun χ : BohrEuc d ↦ ∑' y : S, F y χ := by
    ext χ
    rw [bohrEval_apply, ← (summable_bohrEval_term a χ).tsum_mul_right]
    refine (tsum_subtype_eq_of_support_subset
      (f := fun y ↦ a.ofConv y * (χ y : ℂ) * star (χ y₀ : ℂ)) (s := S) fun y hy ↦ ?_).symm
    exact fun h0 ↦ hy (by simp only [h0, zero_mul])
  rw [heq, integral_tsum hF_meas hF_sum]
  have hterm (y : S) : ∫ χ : BohrEuc d, F y χ ∂m = if y.1 = y₀ then a.ofConv y.1 else 0 := by
    have hF_eq : F y =
        fun χ : BohrEuc d ↦ a.ofConv y.1 * ((bohrEucEvalChar (y.1 - y₀) χ : Circle) : ℂ) := by
      ext χ
      change a.ofConv y.1 * (χ y.1 : ℂ) * star (χ y₀ : ℂ) = a.ofConv y.1 * (χ (y.1 - y₀) : ℂ)
      rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← χ.map_neg, mul_assoc, ← Circle.coe_mul,
        ← χ.map_add, sub_eq_add_neg]
    rw [hF_eq, integral_const_mul, PontryaginDual.integral_haarProb_eq_ite]
    split_ifs with h1 h2 h2
    · exact mul_one _
    · exfalso; apply h2; rw [← bohrEucEvalChar_zero] at h1
      exact sub_eq_zero.mp (bohrEucEvalChar_injective h1)
    · exfalso; apply h1; subst h2; simp
    · exact mul_zero _
  simp_rw [hterm]
  by_cases hy₀ : y₀ ∈ S
  · rw [tsum_eq_single (⟨y₀, hy₀⟩ : S)
      (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ (hy (Subtype.ext h)).elim),
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · have hzero : a.ofConv y₀ = 0 := Classical.not_not.mp hy₀
    rw [hzero]
    refine (tsum_congr fun y ↦ ?_).trans tsum_zero
    exact ite_eq_right_iff.mpr fun h ↦ (hy₀ (h ▸ y.2)).elim

end BohrEuc

namespace DiscreteConvolution

open BohrEuc

section WienerBohrInvertibility

variable {d : ℕ}

/-- An element `a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))` is a unit if and only if
`bohrEval a` vanishes nowhere on `BohrEuc d`. -/
theorem isUnit_iff_forall_bohrEval_ne_zero
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} :
    IsUnit a ↔ ∀ χ : BohrEuc d, bohrEval a χ ≠ 0 := by
  refine ⟨fun ha χ ↦ ?_, fun hne ↦ ?_⟩
  · let evalHom : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) →ₐ[ℂ] ℂ :=
      ((ContinuousMap.evalStarAlgHom ℂ ℂ χ).toAlgHom).comp bohrEvalStarAlgHom.toAlgHom
    exact (ha.map evalHom).ne_zero
  · by_contra ha
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero ha
    obtain ⟨χ, hχ⟩ := exists_bohrEuc_eq_algHom (WeakDual.CharacterSpace.equivAlgHom φ)
    exact hne χ (by rw [← hχ a]; exact hφ)

private lemma forall_bohrEval_norm_ge_of_forall_apFourierEval
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} {μ : ℝ}
    (hμ : ∀ t : EuclideanSpace ℝ (Fin d), μ ≤ ‖apFourierEval a t‖) :
    ∀ χ : BohrEuc d, μ ≤ ‖bohrEval a χ‖ := fun χ ↦
  denseRange_euclidToBohr.induction_on χ
    (isClosed_le continuous_const (bohrEval a).continuous.norm)
    fun t ↦ by rw [bohrEval_euclidToBohr]; exact hμ t

/-- **Wiener–Bohr $1/f$ theorem (uniform lower bound form).** -/
theorem isUnit_iff_exists_pos_le_norm_apFourierEval
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} :
    IsUnit a ↔ ∃ μ : ℝ, 0 < μ ∧ ∀ t : EuclideanSpace ℝ (Fin d), μ ≤ ‖apFourierEval a t‖ := by
  rw [isUnit_iff_forall_bohrEval_ne_zero]
  constructor
  · intro hne
    obtain ⟨χ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (bohrEval a).continuous.norm.continuousOn
    refine ⟨‖bohrEval a χ₀‖, norm_pos_iff.mpr (hne χ₀), fun t ↦ ?_⟩
    rw [← bohrEval_euclidToBohr a t]
    exact hmin (Set.mem_univ (euclidToBohr t))
  · rintro ⟨μ, hμ, hle⟩ χ
    exact norm_pos_iff.mp (hμ.trans_le (forall_bohrEval_norm_ge_of_forall_apFourierEval hle χ))

/-- **Wiener–Bohr $1/f$ theorem (infimum form).** -/
theorem isUnit_iff_pos_iInf_norm_apFourierEval
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} :
    IsUnit a ↔ 0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval a t‖ :=
  isUnit_iff_exists_pos_le_norm_apFourierEval.trans (pos_iInf_norm_iff (apFourierEval a)).symm

/-- If `‖apFourierEval a t‖` is uniformly bounded below by `μ > 0`, then `t ↦ (apFourierEval a t)⁻¹`
is itself `apFourierEval b` for some `b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))`. -/
theorem exists_inv_apFourierEval_of_pos_iInf
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))}
    (ha : ∃ μ : ℝ, 0 < μ ∧ ∀ t : EuclideanSpace ℝ (Fin d), μ ≤ ‖apFourierEval a t‖) :
    ∃ b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)),
      (∀ t : EuclideanSpace ℝ (Fin d), apFourierEval a t ≠ 0) ∧
        ∀ t : EuclideanSpace ℝ (Fin d), (apFourierEval a t)⁻¹ = apFourierEval b t := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_pos_le_norm_apFourierEval.mpr ha
  refine ⟨(u⁻¹ : _), ?_, fun t ↦ ?_⟩
  · obtain ⟨μ, hμ, hle⟩ := ha
    exact fun t ↦ norm_pos_iff.mp (hμ.trans_le (hle t))
  · have hmul : a * (u⁻¹ : _) = 1 := by rw [← hu, Units.mul_inv]
    have heval : apFourierEval a t * apFourierEval (u⁻¹ : _) t = 1 := by
      rw [← apFourierEval_mul, hmul, apFourierEval_one]
    exact inv_eq_of_mul_eq_one_right heval

/-- The complex spectrum of `a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))` equals
`Set.range (bohrEval a)`. -/
theorem spectrum_eq_range_bohrEval (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) :
    spectrum ℂ a = Set.range (bohrEval a) := by
  have hmap (z : ℂ) (χ : BohrEuc d) :
      bohrEval (algebraMap ℂ (AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) z - a) χ =
        z - bohrEval a χ := by
    rw [sub_eq_add_neg, bohrEval_add, AddLpOneAlgebra.algebraMap_eq_single, bohrEval_single,
      ← neg_one_smul ℂ, bohrEval_smul]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      PontryaginDual.toContinuousMapℂ_apply, bohrEucEvalChar_apply, BohrEuc.map_zero,
      Circle.coe_one, mul_one, neg_one_mul, ← sub_eq_add_neg]
  ext z
  rw [spectrum.mem_iff, isUnit_iff_forall_bohrEval_ne_zero]; push Not
  simp only [Set.mem_range, hmap z, sub_eq_zero]
  exact ⟨fun ⟨χ, hχ⟩ ↦ ⟨χ, hχ.symm⟩, fun ⟨χ, hχ⟩ ↦ ⟨χ, hχ.symm⟩⟩

/-- If `‖apFourierEval w t - 1‖ ≤ r < 1` for all `t`, then `0 ∉ TauCeti.filledHull (spectrum ℂ w)`.
-/
theorem notMem_filledHull_spectrum_of_norm_apFourierEval_sub_one_le
    {w : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : r < 1)
    (hw : ∀ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval w t - 1‖ ≤ r) :
    (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ w) := by
  have hbohr : ∀ χ : BohrEuc d, ‖bohrEval w χ - 1‖ ≤ r := fun χ ↦
    denseRange_euclidToBohr.induction_on χ
      (isClosed_le ((bohrEval w).continuous.sub continuous_const).norm continuous_const)
      fun t ↦ by rw [bohrEval_euclidToBohr]; exact hw t
  let ray : Set ℂ := Complex.ofReal '' Set.Iic 0
  have hray_conn : IsPreconnected ray :=
    isPreconnected_Iic.image _ Complex.continuous_ofReal.continuousOn
  have hray_sub : ray ⊆ (spectrum ℂ w)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hspec
    rw [spectrum_eq_range_bohrEval] at hspec
    obtain ⟨χ, hχ⟩ := hspec
    have hs0 : s ≤ 0 := hs
    have h1 : (1 : ℝ) ≤ ‖bohrEval w χ - 1‖ := by
      rw [hχ, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hs0.trans zero_le_one))]
      linarith
    linarith [hbohr χ]
  have hsub_comp : ray ⊆ connectedComponentIn (spectrum ℂ w)ᶜ 0 :=
    hray_conn.subset_connectedComponentIn ⟨0, le_rfl, Complex.ofReal_zero⟩ hray_sub
  intro hmem
  obtain ⟨C, hC⟩ :=
    (TauCeti.mem_filledHull_iff.mp hmem).subset hsub_comp |>.subset_closedBall (0 : ℂ)
  let s : ℝ := -(|C| + 1); have hs0 : s ≤ 0 := by linarith [abs_nonneg C]
  have hnorm := mem_closedBall_zero_iff.mp (hC ⟨s, hs0, rfl⟩)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hs0] at hnorm; linarith [le_abs_self C]

/-- **Continuous-logarithm representation.** If `w : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))`
satisfies `∃ r < 1, ∀ t, ‖apFourierEval w t - 1‖ ≤ r`, then there exists
`b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))` such that `NormedSpace.exp b = w` and
`apFourierEval b t = Complex.log (apFourierEval w t)` for all `t`. -/
theorem exists_exp_eq_of_norm_apFourierEval_sub_one_le
    {w : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))}
    (hw : ∃ r < 1, ∀ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval w t - 1‖ ≤ r) :
    ∃ b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)), NormedSpace.exp b = w ∧
      ∀ t : EuclideanSpace ℝ (Fin d), apFourierEval b t = Complex.log (apFourierEval w t) := by
  let : NormedAlgebra ℚ (AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) := .restrictScalars ℚ ℂ _
  obtain ⟨r, hr, hwr⟩ := hw
  have hhull : (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ w) :=
    notMem_filledHull_spectrum_of_norm_apFourierEval_sub_one_le hr hwr
  obtain ⟨b₀, hb₀⟩ := NormedSpace.mem_range_exp_of_notMem_filledHull_spectrum hhull
  have hw_ball : ∀ t : EuclideanSpace ℝ (Fin d), apFourierEval w t ∈ Metric.ball (1 : ℂ) 1 :=
    fun t ↦ mem_ball_iff_norm.mpr ((hwr t).trans_lt hr)
  have hw_slit : ∀ t : EuclideanSpace ℝ (Fin d), apFourierEval w t ∈ Complex.slitPlane :=
    fun t ↦ Complex.ball_one_subset_slitPlane (hw_ball t)
  have hw_ne : ∀ t : EuclideanSpace ℝ (Fin d), apFourierEval w t ≠ 0 :=
    fun t ↦ Complex.slitPlane_ne_zero (hw_slit t)
  have hexp_b₀ : ∀ t : EuclideanSpace ℝ (Fin d),
      Complex.exp (apFourierEval b₀ t) = apFourierEval w t := fun t ↦ by
    let φCLM : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ :=
      (apFourierEvalStarAlgHom t).toLinearMap.mkContinuous 1 fun a ↦ by
        simpa using norm_apFourierEval_le a t
    have hmap := NormedSpace.map_exp (apFourierEvalStarAlgHom t).toAlgHom φCLM.continuous b₀
    rw [hb₀] at hmap
    simpa [Complex.exp_eq_exp_ℂ] using hmap.symm
  let dF : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun t ↦ apFourierEval b₀ t - Complex.log (apFourierEval w t)
  have hdF_cont : Continuous dF := (continuous_apFourierEval b₀).sub <|
    continuous_iff_continuousAt.mpr fun t ↦
      (continuousAt_clog (hw_slit t)).comp (continuous_apFourierEval w).continuousAt
  have hdF_int : ∀ t : EuclideanSpace ℝ (Fin d),
      ∃ n : ℤ, dF t = (n : ℂ) * (2 * Real.pi * Complex.I) := fun t ↦ by
    have hexp : Complex.exp (apFourierEval b₀ t) =
        Complex.exp (Complex.log (apFourierEval w t)) := by
      rw [hexp_b₀ t, Complex.exp_log (hw_ne t)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    exact ⟨n, sub_eq_iff_eq_add'.mpr hn⟩
  obtain ⟨m, hm⟩ := hdF_int 0
  let S : Set (EuclideanSpace ℝ (Fin d)) := {t | dF t = dF 0}
  have hS_closed : IsClosed S := isClosed_eq hdF_cont continuous_const
  have hS_eq : S = {t | ‖dF t - dF 0‖ < 2 * Real.pi} := by
    ext t; simp only [S, Set.mem_ofPred_eq]
    refine ⟨fun ht ↦ by rw [ht, sub_self, norm_zero]; exact Real.two_pi_pos, fun hlt ↦ ?_⟩
    obtain ⟨n, hn⟩ := hdF_int t
    have hdiff : dF t - dF 0 = ((n - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hn, hm]; push_cast; ring
    have hnorm_diff : ‖dF t - dF 0‖ = |(n - m : ℤ)| * (2 * Real.pi) := by
      rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        ← Int.cast_abs]
    rw [hnorm_diff] at hlt
    have hlt_one : (|(n - m : ℤ)| : ℝ) < 1 :=
      (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp (by simpa [one_mul] using hlt)
    have hnm : n = m := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hlt_one))
    rw [hn, hm, hnm]
  have hS_open : IsOpen S := by
    rw [hS_eq]; exact isOpen_lt (hdF_cont.sub continuous_const).norm continuous_const
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, rfl⟩
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have hexp_c : NormedSpace.exp (-AddLpOneAlgebra.single (0 : EuclideanSpace ℝ (Fin d)) c) = 1 := by
    rw [← AddLpOneAlgebra.algebraMap_eq_single, ← _root_.map_neg,
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Complex.exp_neg,
      show c = (m : ℂ) * (2 * Real.pi * Complex.I) from rfl, Complex.exp_int_mul_two_pi_mul_I,
      inv_one, map_one]
  refine ⟨b₀ - AddLpOneAlgebra.single 0 c, ?_, fun t ↦ ?_⟩
  · have hcomm : Commute b₀ (-AddLpOneAlgebra.single (0 : EuclideanSpace ℝ (Fin d)) c) :=
      mul_comm _ _
    rw [sub_eq_add_neg, NormedSpace.exp_add_of_commute hcomm, hb₀, hexp_c, mul_one]
  · have ht_mem : dF t = dF 0 := by change t ∈ S; rw [hS_univ]; exact Set.mem_univ t
    rw [sub_eq_add_neg, apFourierEval_add, ← neg_one_smul ℂ, apFourierEval_smul,
      apFourierEval_single, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, neg_one_mul, ← sub_eq_add_neg]
    linear_combination ht_mem.trans hm

/-- Quantitative logarithm bound when `‖apFourierEval w t - 1‖ ≤ r ≤ 1 / 2`: any `b` with
`apFourierEval b t = Complex.log (apFourierEval w t)` satisfies `‖apFourierEval b t‖ ≤ (3 / 2) * r`.
-/
theorem norm_apFourierEval_le_of_eq_log_of_sub_one_le
    {w b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : r ≤ 1 / 2)
    (hw : ∀ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval w t - 1‖ ≤ r)
    (hb : ∀ t : EuclideanSpace ℝ (Fin d), apFourierEval b t = Complex.log (apFourierEval w t))
    (t : EuclideanSpace ℝ (Fin d)) : ‖apFourierEval b t‖ ≤ (3 / 2) * r := by
  have hlog := Complex.norm_log_one_add_half_le_self ((hw t).trans hr)
  rw [add_sub_cancel, ← hb t] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left (hw t) (by norm_num))

end WienerBohrInvertibility

section UniquenessAndParseval

variable {d : ℕ}

/-- **Fourier uniqueness on $\mathbb{R}^d$.** If `apFourierEval a t = 0` for all
`t : EuclideanSpace ℝ (Fin d)`, then `a = 0`. -/
theorem eq_zero_of_forall_apFourierEval_eq_zero
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))}
    (ha : ∀ t : EuclideanSpace ℝ (Fin d), apFourierEval a t = 0) : a = 0 := by
  have hbohr : ∀ χ : BohrEuc d, bohrEval a χ = 0 := fun χ ↦
    denseRange_euclidToBohr.induction_on χ (isClosed_eq (bohrEval a).continuous continuous_const)
      fun t ↦ by rw [bohrEval_euclidToBohr, ha t]
  ext y₀; rw [← integral_bohrEval_mul_conj_char a y₀]
  simp only [hbohr, zero_mul, integral_zero, AddLpOneAlgebra.ofConv_zero_apply]

/-- `apFourierEval` is injective on `AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))`. -/
theorem apFourierEval_injective : Function.Injective (apFourierEval (d := d)) := fun a b hab ↦ by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_apFourierEval_eq_zero fun t ↦ ?_
  rw [sub_eq_add_neg, apFourierEval_add, ← neg_one_smul ℂ, apFourierEval_smul, congrFun hab t]; ring

/-- **Parseval $\ell^2$ bound via Haar integration on `BohrEuc d`.** If `0 ≤ M` and
`‖apFourierEval a t‖ ≤ M` for all `t`, then `∑' y, ‖a.ofConv y‖ ^ 2 ≤ M ^ 2`. -/
theorem tsum_norm_sq_ofConv_le {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (_ : 0 ≤ M) (ha : ∀ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval a t‖ ≤ M) :
    ∑' y : EuclideanSpace ℝ (Fin d), ‖a.ofConv y‖ ^ 2 ≤ M ^ 2 := by
  let m := TauCeti.haarProb (BohrEuc d)
  have hbohr : ∀ χ : BohrEuc d, ‖bohrEval a χ‖ ≤ M := fun χ ↦
    denseRange_euclidToBohr.induction_on χ
      (isClosed_le (bohrEval a).continuous.norm continuous_const)
      fun t ↦ by rw [bohrEval_euclidToBohr]; exact ha t
  refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦ ?_
  let P : C(BohrEuc d, ℂ) :=
    ∑ y ∈ F, a.ofConv y • PontryaginDual.toContinuousMapℂ (bohrEucEvalChar y)
  have hP_apply (χ : BohrEuc d) : P χ = ∑ y ∈ F, a.ofConv y * (χ y : ℂ) := by
    simp only [P, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, PontryaginDual.toContinuousMapℂ_apply, bohrEucEvalChar_apply]
  let f : C(BohrEuc d, ℂ) := bohrEval a
  have hI1 : ∫ χ : BohrEuc d, f χ * star (P χ) ∂m = ∑ y ∈ F, ((‖a.ofConv y‖ ^ 2 : ℝ) : ℂ) := by
    have heq : (fun χ : BohrEuc d ↦ f χ * star (P χ)) =
        fun χ : BohrEuc d ↦ ∑ y ∈ F, star (a.ofConv y) * (f χ * star (χ y : ℂ)) := by
      ext χ; rw [hP_apply, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [star_mul']; ring
    rw [heq, integral_finsetSum _ fun y _ ↦ (ContinuousMap.integrable
      (star (a.ofConv y) • (f * star (PontryaginDual.toContinuousMapℂ (bohrEucEvalChar y))))
        m).congr (ae_of_all _ fun χ ↦ by simp only [ContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.star_apply,
          PontryaginDual.toContinuousMapℂ_apply, bohrEucEvalChar_apply])]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_const_mul, integral_bohrEval_mul_conj_char a y, mul_comm, RCLike.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  have hI2 : ∫ χ : BohrEuc d, P χ * star (f χ) ∂m = ∑ y ∈ F, ((‖a.ofConv y‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : (fun χ : BohrEuc d ↦ P χ * star (f χ)) =
        fun χ : BohrEuc d ↦ starRingEnd ℂ (f χ * star (P χ)) := by
      ext χ; simp only [RCLike.star_def, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]
    rw [hconj, integral_conj, hI1, map_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [Complex.conj_ofReal]
  have hI3 : ∫ χ : BohrEuc d, P χ * star (P χ) ∂m = ∑ y ∈ F, ((‖a.ofConv y‖ ^ 2 : ℝ) : ℂ) := by
    have heq : (fun χ : BohrEuc d ↦ P χ * star (P χ)) =
        fun χ : BohrEuc d ↦ ∑ y₁ ∈ F, ∑ y₂ ∈ F,
          (a.ofConv y₁ * star (a.ofConv y₂)) * ((bohrEucEvalChar (y₁ - y₂) χ : Circle) : ℂ) := by
      ext χ; rw [hP_apply, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      change a.ofConv y₁ * (χ y₁ : ℂ) * star (a.ofConv y₂ * (χ y₂ : ℂ)) =
        a.ofConv y₁ * star (a.ofConv y₂) * (χ (y₁ - y₂) : ℂ)
      rw [star_mul', RCLike.star_def, ← Circle.coe_inv_eq_conj, ← χ.map_neg, sub_eq_add_neg,
        χ.map_add, Circle.coe_mul, ← RCLike.star_def]; ring
    rw [heq, integral_finsetSum _ fun y₁ _ ↦ (ContinuousMap.integrable
      (∑ y₂ ∈ F, (a.ofConv y₁ * star (a.ofConv y₂)) •
        PontryaginDual.toContinuousMapℂ (bohrEucEvalChar (y₁ - y₂))) m).congr
      (ae_of_all _ fun χ ↦ by simp only [ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, PontryaginDual.toContinuousMapℂ_apply])]
    refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
    rw [integral_finsetSum _ fun y₂ _ ↦ (ContinuousMap.integrable
      ((a.ofConv y₁ * star (a.ofConv y₂)) •
        PontryaginDual.toContinuousMapℂ (bohrEucEvalChar (y₁ - y₂))) m).congr
      (ae_of_all _ fun χ ↦ by simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        PontryaginDual.toContinuousMapℂ_apply])]
    rw [Finset.sum_eq_single y₁ (fun y₂ _ hne ↦ ?_) (fun h ↦ (h hy₁).elim)]
    · rw [integral_const_mul, sub_self, bohrEucEvalChar_zero]
      simp only [PontryaginDual.one_apply, Circle.coe_one]
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, mul_one,
        RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    · rw [integral_const_mul, PontryaginDual.integral_haarProb_eq_ite]
      have hne_char : bohrEucEvalChar (y₁ - y₂) ≠ 1 := fun h1 ↦ hne <| by
        rw [← bohrEucEvalChar_zero] at h1
        exact (sub_eq_zero.mp (bohrEucEvalChar_injective h1)).symm
      classical rw [ite_eq_right_iff.mpr fun h ↦ (hne_char h).elim, mul_zero]
  have hnonneg : (0 : ℝ) ≤ ∫ χ : BohrEuc d, ‖f χ - P χ‖ ^ 2 ∂m :=
    integral_nonneg fun χ ↦ sq_nonneg _
  have hexpand : (∫ χ : BohrEuc d, ((‖f χ - P χ‖ ^ 2 : ℝ) : ℂ) ∂m) =
      (∫ χ : BohrEuc d, ((‖f χ‖ ^ 2 : ℝ) : ℂ) ∂m) - ∑ y ∈ F, ((‖a.ofConv y‖ ^ 2 : ℝ) : ℂ) := by
    have heq_sub : (fun χ : BohrEuc d ↦ ((‖f χ - P χ‖ ^ 2 : ℝ) : ℂ)) =
        fun χ : BohrEuc d ↦ (f χ * star (f χ) - f χ * star (P χ)) -
          (P χ * star (f χ) - P χ * star (P χ)) := by
      ext χ; rw [Complex.ofReal_pow, ← Complex.mul_conj' (f χ - P χ), ← RCLike.star_def,
        star_sub]; ring
    have hff : (fun χ : BohrEuc d ↦ f χ * star (f χ)) =
        fun χ : BohrEuc d ↦ ((‖f χ‖ ^ 2 : ℝ) : ℂ) := by
      ext χ; rw [RCLike.star_def, Complex.mul_conj' (f χ), Complex.ofReal_pow]
    have hs0 := integral_sub
      ((ContinuousMap.integrable (f * star f) m).sub (ContinuousMap.integrable (f * star P) m))
      ((ContinuousMap.integrable (P * star f) m).sub (ContinuousMap.integrable (P * star P) m))
    have hs1 := integral_sub (ContinuousMap.integrable (f * star f) m)
      (ContinuousMap.integrable (f * star P) m)
    have hs2 := integral_sub (ContinuousMap.integrable (P * star f) m)
      (ContinuousMap.integrable (P * star P) m)
    change (∫ χ, f χ * star (f χ) - f χ * star (P χ) - (P χ * star (f χ) - P χ * star (P χ)) ∂m) =
      (∫ χ, f χ * star (f χ) - f χ * star (P χ) ∂m) -
      (∫ χ, P χ * star (f χ) - P χ * star (P χ) ∂m) at hs0
    change (∫ χ, f χ * star (f χ) - f χ * star (P χ) ∂m) =
      (∫ χ, f χ * star (f χ) ∂m) - (∫ χ, f χ * star (P χ) ∂m) at hs1
    change (∫ χ, P χ * star (f χ) - P χ * star (P χ) ∂m) =
      (∫ χ, P χ * star (f χ) ∂m) - (∫ χ, P χ * star (P χ) ∂m) at hs2
    rw [heq_sub, hs0, hs1, hs2, hI1, hI2, hI3, hff]; ring
  have hre : ∫ χ : BohrEuc d, ‖f χ - P χ‖ ^ 2 ∂m =
      (∫ χ : BohrEuc d, ‖f χ‖ ^ 2 ∂m) - ∑ y ∈ F, ‖a.ofConv y‖ ^ 2 := by
    have hreal := congrArg Complex.re hexpand
    have h1 : (∫ χ : BohrEuc d, ((‖f χ - P χ‖ ^ 2 : ℝ) : ℂ) ∂m).re =
        ∫ χ : BohrEuc d, ‖f χ - P χ‖ ^ 2 ∂m := by rw [integral_complex_ofReal, Complex.ofReal_re]
    have h2 : (∫ χ : BohrEuc d, ((‖f χ‖ ^ 2 : ℝ) : ℂ) ∂m).re =
        ∫ χ : BohrEuc d, ‖f χ‖ ^ 2 ∂m := by rw [integral_complex_ofReal, Complex.ofReal_re]
    rw [h1, Complex.sub_re, h2] at hreal
    simpa only [Complex.re_sum, Complex.ofReal_re] using hreal
  have hle_int : ∑ y ∈ F, ‖a.ofConv y‖ ^ 2 ≤ ∫ χ : BohrEuc d, ‖f χ‖ ^ 2 ∂m := by linarith
  have hint_bound : ∫ χ : BohrEuc d, ‖f χ‖ ^ 2 ∂m ≤ M ^ 2 :=
    (integral_mono ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun χ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hbohr χ) 2).trans_eq (by simp [m])
  exact hle_int.trans hint_bound

end UniquenessAndParseval

end DiscreteConvolution

/-! ### 4. Bochner almost periodicity and the second-difference positive infimum lemma -/

namespace Function

section BohrAlmostPeriodic

variable {d : ℕ}

/-- A function `h : EuclideanSpace ℝ (Fin d) → ℂ` is **Bochner (Bohr) almost periodic** if it is
continuous and every sequence of translates `s ↦ h (s + t k)` admits a uniformly convergent
subsequence with a continuous limit. -/
def IsBohrAlmostPeriodic (h : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  Continuous h ∧
    ∀ t : ℕ → EuclideanSpace ℝ (Fin d), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
        Continuous g ∧ TendstoUniformly (fun k s ↦ h (s + t (φ k))) g atTop

theorem isBohrAlmostPeriodic_def (h : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsBohrAlmostPeriodic h = (Continuous h ∧ ∀ t : ℕ → EuclideanSpace ℝ (Fin d),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
        Continuous g ∧ TendstoUniformly (fun k s ↦ h (s + t (φ k))) g atTop) := rfl

@[simp, grind =] theorem isBohrAlmostPeriodic_iff (h : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsBohrAlmostPeriodic h ↔ (Continuous h ∧ ∀ t : ℕ → EuclideanSpace ℝ (Fin d),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
        Continuous g ∧ TendstoUniformly (fun k s ↦ h (s + t (φ k))) g atTop) := Iff.rfl

/-- Translation invariance of Bochner almost periodicity. -/
theorem IsBohrAlmostPeriodic.comp_add {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : IsBohrAlmostPeriodic h) (s₀ : EuclideanSpace ℝ (Fin d)) :
    IsBohrAlmostPeriodic (fun s ↦ h (s + s₀)) := by
  refine ⟨hh.1.comp (continuous_id.add continuous_const), fun t ↦ ?_⟩
  obtain ⟨φ, hφ, g, hg_cont, hg_unif⟩ := hh.2 t
  refine ⟨φ, hφ, fun s ↦ g (s + s₀), hg_cont.comp (continuous_id.add continuous_const), ?_⟩
  rw [Metric.tendstoUniformly_iff] at hg_unif ⊢
  intro ε hε
  filter_upwards [hg_unif ε hε] with k hk s
  simpa only [add_right_comm] using hk (s + s₀)

private lemma tendstoUniformly_sub_of_tendstoUniformly_add
    {f g : EuclideanSpace ℝ (Fin d) → ℂ} {a : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : TendstoUniformly (fun k s ↦ f (s + a k)) g atTop) :
    TendstoUniformly (fun k s ↦ g (s - a k)) f atTop := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with k hk s
  have h1 := hk (s - a k)
  rwa [sub_add_cancel, dist_comm] at h1

private lemma midpoint_convex_dyadic {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U : Set E} (hmid : ∀ x ∈ U, ∀ y ∈ U, (1 / 2 : ℝ) • (x + y) ∈ U)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (k : ℕ) :
    ((1 : ℝ) / 2 ^ k) • x + (1 - (1 : ℝ) / 2 ^ k) • y ∈ U := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hstep := hmid _ ih _ hy
    have heq : (1 / 2 : ℝ) • (((1 : ℝ) / 2 ^ k) • x + (1 - (1 : ℝ) / 2 ^ k) • y + y) =
        ((1 : ℝ) / 2 ^ (k + 1)) • x + (1 - (1 : ℝ) / 2 ^ (k + 1)) • y := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_assoc]
      congr 1
      · congr 1; ring
      · rw [← add_smul]; congr 1; ring
    rwa [heq] at hstep

/-- **Second-difference non-infimum-zero lemma (Balan–Krishtal).**
If `h : EuclideanSpace ℝ (Fin d) → ℂ` is Bochner almost periodic, `h 0 = 1`, `∀ t, h t ≠ 0`, and for
every `τ` the second-difference quotient `t ↦ h (t + τ) * h (t - τ) / h t ^ 2` is uniformly
bounded, then `‖h t‖` is uniformly bounded below by some `μ > 0`. -/
theorem exists_pos_le_norm_of_isBohrAlmostPeriodic_of_secondDiff_bdd
    {h : EuclideanSpace ℝ (Fin d) → ℂ} (hh : IsBohrAlmostPeriodic h)
    (h0 : h 0 = 1) (hne : ∀ t : EuclideanSpace ℝ (Fin d), h t ≠ 0)
    (hbdd : ∀ τ : EuclideanSpace ℝ (Fin d),
      ∃ C : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖h (t + τ) * h (t - τ) / h t ^ 2‖ ≤ C) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ t : EuclideanSpace ℝ (Fin d), μ ≤ ‖h t‖ := by
  by_contra hcon; push Not at hcon
  choose t ht using fun k : ℕ ↦ hcon (((k : ℝ) + 1)⁻¹) (by positivity)
  have ht_lim : Tendsto (fun k : ℕ ↦ h (t k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ norm_nonneg _) (fun k ↦ (ht k).le)
  obtain ⟨φ, hφ, g, hg_cont, hg_unif⟩ := hh.2 t
  have hg_rev := tendstoUniformly_sub_of_tendstoUniformly_add hg_unif
  have hg0 : g 0 = 0 := by
    have h1 : Tendsto (fun k : ℕ ↦ h (0 + t (φ k))) atTop (𝓝 (g 0)) := hg_unif.tendsto_at 0
    simp only [zero_add] at h1
    exact tendsto_nhds_unique h1 (ht_lim.comp hφ.tendsto_atTop)
  let U : Set (EuclideanSpace ℝ (Fin d)) := {s | g s ≠ 0}
  by_cases hU : U.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hU
    have hU_open : IsOpen U := isOpen_ne.preimage hg_cont
    have hU_mid : ∀ y₁ ∈ U, ∀ y₂ ∈ U, (1 / 2 : ℝ) • (y₁ + y₂) ∈ U := by
      intro y₁ hy₁ y₂ hy₂
      let s₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (y₁ + y₂)
      let τ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (y₁ - y₂)
      have hplus : s₀ + τ = y₁ := by dsimp only [s₀, τ]; rw [smul_add, smul_sub]; module
      have hminus : s₀ - τ = y₂ := by dsimp only [s₀, τ]; rw [smul_add, smul_sub]; module
      obtain ⟨C, hC⟩ := hbdd τ
      have hprod_le : ∀ k : ℕ,
          ‖h (y₁ + t (φ k)) * h (y₂ + t (φ k))‖ ≤ C * ‖h (s₀ + t (φ k))‖ ^ 2 := fun k ↦ by
        let u := s₀ + t (φ k)
        have h1 : u + τ = y₁ + t (φ k) := by dsimp only [u]; rw [← hplus]; abel
        have h2 : u - τ = y₂ + t (φ k) := by dsimp only [u]; rw [← hminus]; abel
        have hdiv := hC u; have hpos : 0 < ‖h u ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 (hne u))
        rw [norm_div, div_le_iff₀ hpos, norm_pow, h1, h2] at hdiv; exact hdiv
      have hle_lim : ‖g y₁ * g y₂‖ ≤ C * ‖g s₀‖ ^ 2 := le_of_tendsto_of_tendsto
        ((hg_unif.tendsto_at y₁).mul (hg_unif.tendsto_at y₂)).norm
        (tendsto_const_nhds.mul (((hg_unif.tendsto_at s₀).norm).pow 2))
        (Eventually.of_forall hprod_le)
      intro hs₀; rw [hs₀, norm_zero, zero_pow two_ne_zero, mul_zero] at hle_lim
      rcases mul_eq_zero.mp (norm_le_zero_iff.mp hle_lim) with h1 | h2
      · exact hy₁ h1
      · exact hy₂ h2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open u₀ hu₀
    have hg_ray_zero : ∀ s : EuclideanSpace ℝ (Fin d), ∀ᶠ k : ℕ in atTop,
        g (s - ((2 : ℝ) ^ k - 1) • u₀) = 0 := fun s ↦ by
      have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      filter_upwards [eventually_ge_atTop 1,
        hpow.eventually_gt_atTop (‖s‖ / δ + 1)] with k hk1 hkpow
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
        have : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ one_lt_two (Nat.pos_iff_ne_zero.mp hk1)
        linarith
      have hball_mem : u₀ - ((1 : ℝ) / ((2 : ℝ) ^ k - 1)) • s ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (one_div_nonneg.mpr hden_pos.le), one_div_mul_eq_div,
          div_lt_iff₀ hden_pos]
        exact ((div_lt_iff₀ hδ).mp (by linarith)).trans_eq (mul_comm _ _)
      by_contra hmem
      have hcomb := midpoint_convex_dyadic hU_mid hmem hball_mem k
      have hzero : ((1 : ℝ) / 2 ^ k) • (s - ((2 : ℝ) ^ k - 1) • u₀) +
          (1 - (1 : ℝ) / 2 ^ k) • (u₀ - ((1 : ℝ) / ((2 : ℝ) ^ k - 1)) • s) = 0 := by
        have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
        have hc1 : (1 - (1 : ℝ) / 2 ^ k) * (1 / ((2 : ℝ) ^ k - 1)) = (1 : ℝ) / 2 ^ k := by
          field_simp [h2k, hden_pos.ne']
        have hc2 : (1 : ℝ) / 2 ^ k * ((2 : ℝ) ^ k - 1) = 1 - (1 : ℝ) / 2 ^ k := by
          field_simp [h2k]
        rw [smul_sub, smul_sub, smul_smul, smul_smul, hc1, hc2]; abel
      rw [hzero] at hcomb; exact hcomb hg0
    rw [Metric.tendstoUniformly_iff] at hg_rev
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hg_rev (1 / 2) (by norm_num))
    let a : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ t (φ K) - ((2 : ℝ) ^ k - 1) • u₀
    obtain ⟨ψ, hψ, g', _, hg'_unif⟩ := hh.2 a
    have hg'_bound : ∀ s : EuclideanSpace ℝ (Fin d), ‖g' s‖ ≤ 1 / 2 := fun s ↦ by
      refine le_of_tendsto (hg'_unif.tendsto_at s).norm ?_
      filter_upwards [hψ.tendsto_atTop.eventually (hg_ray_zero s)] with m hm
      have hdist := hK K le_rfl (s + a (ψ m))
      have heq_arg : s + a (ψ m) - t (φ K) = s - ((2 : ℝ) ^ (ψ m) - 1) • u₀ := by
        dsimp only [a]; abel
      rw [heq_arg, hm, dist_zero_right] at hdist; exact hdist.le
    have hg'_rev := tendstoUniformly_sub_of_tendstoUniformly_add hg'_unif
    have hle0 : ‖h 0‖ ≤ 1 / 2 := le_of_tendsto (hg'_rev.tendsto_at 0).norm
      (Eventually.of_forall fun m ↦ hg'_bound (0 - a (ψ m)))
    rw [h0, norm_one] at hle0; norm_num at hle0
  · rw [Set.not_nonempty_iff_eq_empty] at hU
    have hg_zero : ∀ s : EuclideanSpace ℝ (Fin d), g s = 0 := fun s ↦ by
      by_contra hne_s; have hmem : s ∈ U := hne_s; rw [hU] at hmem; exact hmem
    have hlim0 : Tendsto (fun k : ℕ ↦ g (0 - t (φ k))) atTop (𝓝 (h 0)) := hg_rev.tendsto_at 0
    simp_rw [hg_zero] at hlim0
    exact zero_ne_one (h0 ▸ (tendsto_nhds_unique hlim0 tendsto_const_nhds).symm)

end BohrAlmostPeriodic

end Function

namespace DiscreteConvolution

section AlmostPeriodicEvaluation

variable {d : ℕ}

private lemma tendsto_finset_sum_zero {ι : Type*} (F : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ F, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ F, f i k) atTop (𝓝 0) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a F)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every `apFourierEval a` for `a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))` is Bochner almost
periodic. -/
theorem isBohrAlmostPeriodic_apFourierEval
    (a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))) :
    Function.IsBohrAlmostPeriodic (apFourierEval a) := by
  refine ⟨continuous_apFourierEval a, fun t ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) := Function.support a.ofConv
  have hS : S.Countable := countable_support_ofConv a
  have : Countable S := hS.to_subtype
  let z : ℕ → (S → Circle) := fun k y ↦ Circle.exp ⟪t k, y.1⟫_ℝ
  obtain ⟨η, -, φ, hφ, hlim⟩ := (isCompact_univ (X := S → Circle)).isSeqCompact
    (fun k ↦ Set.mem_univ (z k))
  have hlim_coord (y : S) : Tendsto (fun k : ℕ ↦ (z (φ k) y : ℂ)) atTop (𝓝 (η y : ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hlim) y)
  let q : S → ℂ := fun y ↦ a.ofConv y.1 * (η y : ℂ)
  have hS_norm : Summable fun y : S ↦ ‖a.ofConv y.1‖ :=
    a.summable_norm_ofConv.comp_injective Subtype.coe_injective
  have hq : Summable fun y : S ↦ ‖q y‖ := by
    have heq : (fun y : S ↦ ‖q y‖) = fun y : S ↦ ‖a.ofConv y.1‖ := by
      ext y; simp only [q, norm_mul, Circle.norm_coe, mul_one]
    rw [heq]; exact hS_norm
  let b := ofCountableSummable hS q hq
  refine ⟨φ, hφ, apFourierEval b, continuous_apFourierEval b, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h2_sum : Summable fun y : S ↦ 2 * ‖a.ofConv y.1‖ := hS_norm.mul_left 2
  obtain ⟨F, hF⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun y : S ↦ 2 * ‖a.ofConv y.1‖))).2
      (ε / 2) (half_pos hε))
  have hF_tail : ∑' y : {y : S // y ∉ F}, 2 * ‖a.ofConv y.1.1‖ < ε / 2 := hF F le_rfl
  have hfin_lim :
      Tendsto (fun k : ℕ ↦ ∑ y ∈ F, ‖a.ofConv y.1‖ * ‖(z (φ k) y : ℂ) - (η y : ℂ)‖)
        atTop (𝓝 0) :=
    tendsto_finset_sum_zero F _ fun y _ ↦ by
      simpa only [sub_self, norm_zero, mul_zero] using
        tendsto_const_nhds.mul ((hlim_coord y).sub_const (η y : ℂ)).norm
  filter_upwards [hfin_lim.eventually (gt_mem_nhds (half_pos hε))] with k hk s
  have heval_k : apFourierEval a (s + t (φ k)) =
      ∑' y : S, a.ofConv y.1 * (z (φ k) y : ℂ) * Complex.exp (Complex.I * (⟪s, y.1⟫_ℝ : ℂ)) := by
    rw [apFourierEval_def]
    refine (tsum_subtype_eq_of_support_subset (f := fun y ↦
      a.ofConv y * Complex.exp (Complex.I * (⟪s + t (φ k), y⟫_ℝ : ℂ))) (s := S)
      fun y hy h0 ↦ hy (by simp only [h0, zero_mul])).symm.trans (tsum_congr fun y ↦ ?_)
    rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    have hzy : (z (φ k) y : ℂ) = Complex.exp (Complex.I * (⟪t (φ k), y.1⟫_ℝ : ℂ)) := by
      simp only [z, Circle.coe_exp, mul_comm Complex.I]
    rw [hzy]; ring
  have heval_b : apFourierEval b s =
      ∑' y : S, a.ofConv y.1 * (η y : ℂ) * Complex.exp (Complex.I * (⟪s, y.1⟫_ℝ : ℂ)) := by
    rw [apFourierEval_ofCountableSummable]
  let w : S → ℂ := fun y ↦
    a.ofConv y.1 * ((z (φ k) y : ℂ) - (η y : ℂ)) * Complex.exp (Complex.I * (⟪s, y.1⟫_ℝ : ℂ))
  have hdiff : apFourierEval a (s + t (φ k)) - apFourierEval b s = ∑' y : S, w y := by
    let f1 : S → ℂ := fun y ↦
      a.ofConv y.1 * (z (φ k) y : ℂ) * Complex.exp (Complex.I * (⟪s, y.1⟫_ℝ : ℂ))
    let f2 : S → ℂ := fun y ↦
      a.ofConv y.1 * (η y : ℂ) * Complex.exp (Complex.I * (⟪s, y.1⟫_ℝ : ℂ))
    have hf1 : Summable f1 := Summable.of_norm <| by
      simpa only [f1, norm_mul, Circle.norm_coe, norm_exp_I_inner, mul_one] using hS_norm
    have hf2 : Summable f2 := Summable.of_norm <| by
      simpa only [f2, norm_mul, Circle.norm_coe, norm_exp_I_inner, mul_one] using hS_norm
    rw [heval_k, heval_b, ← hf1.tsum_sub hf2]
    exact tsum_congr fun y ↦ by dsimp only [f1, f2, w]; ring
  have hterm_norm (y : S) : ‖w y‖ ≤ 2 * ‖a.ofConv y.1‖ := by
    dsimp only [w]; rw [norm_mul, norm_mul, norm_exp_I_inner, mul_one]
    have h2 : ‖(z (φ k) y : ℂ) - (η y : ℂ)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by simp only [Circle.norm_coe]; norm_num)
    nlinarith [norm_nonneg (a.ofConv y.1)]
  have hnorm_sum : Summable fun y : S ↦ ‖w y‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm h2_sum
  have hsplit := hnorm_sum.of_norm.sum_add_tsum_subtype_compl F
  rw [dist_eq_norm, norm_sub_rev, hdiff, ← hsplit]
  have hF_norm : ‖∑ y ∈ F, w y‖ ≤ ∑ y ∈ F, ‖a.ofConv y.1‖ * ‖(z (φ k) y : ℂ) - (η y : ℂ)‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ by
      dsimp only [w]; rw [norm_mul, norm_mul, norm_exp_I_inner, mul_one])
  have htail_norm : ‖∑' y : {y : S // y ∉ F}, w y.1‖ ≤
      ∑' y : {y : S // y ∉ F}, 2 * ‖a.ofConv y.1.1‖ :=
    (norm_tsum_le_tsum_norm (hnorm_sum.subtype _)).trans
      ((hnorm_sum.subtype _).tsum_le_tsum (fun y ↦ hterm_norm y.1) (h2_sum.subtype _))
  calc ‖(∑ y ∈ F, w y) + ∑' y : {y : S // y ∉ F}, w y.1‖ ≤
        ‖∑ y ∈ F, w y‖ + ‖∑' y : {y : S // y ∉ F}, w y.1‖ := norm_add_le _ _
    _ ≤ (∑ y ∈ F, ‖a.ofConv y.1‖ * ‖(z (φ k) y : ℂ) - (η y : ℂ)‖) +
        ∑' y : {y : S // y ∉ F}, 2 * ‖a.ofConv y.1.1‖ := add_le_add hF_norm htail_norm
    _ < ε / 2 + ε / 2 := add_lt_add hk hF_tail
    _ = ε := add_halves ε

end AlmostPeriodicEvaluation

/-! ### 5. Explicit positive and negative witnesses on $\mathbb{R}^1$ -/

section Witnesses

/-- Positive witness: `2 + single (EuclideanSpace.single 0 1) 1` is a unit in
`AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1))`. -/
theorem isUnit_two_add_single_eucOne :
    IsUnit ((2 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1))) +
      AddLpOneAlgebra.single (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1) := by
  rw [isUnit_iff_exists_pos_le_norm_apFourierEval]
  refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
  have heval : apFourierEval ((2 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1))) +
      AddLpOneAlgebra.single (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1) t =
      2 + Complex.exp (Complex.I * (⟪t, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ : ℂ)) := by
    rw [apFourierEval_add,
      show (2 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1))) = 1 + 1 from one_add_one_eq_two.symm,
      apFourierEval_add, apFourierEval_one, apFourierEval_single, one_mul, one_add_one_eq_two]
  rw [heval]
  have h1 : ‖Complex.exp (Complex.I * (⟪t, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ : ℂ))‖ =
      1 := norm_exp_I_inner _ _
  have htri := norm_add_le
    (2 + Complex.exp (Complex.I * (⟪t, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ : ℂ)))
    (-Complex.exp (Complex.I * (⟪t, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ : ℂ)))
  simp only [add_neg_cancel_right, Complex.norm_ofNat, norm_neg, h1] at htri; linarith

/-- Positive witness: the reciprocal of `apFourierEval (2 + single (EuclideanSpace.single 0 1) 1)`
lies in the range of `apFourierEval`. -/
theorem exists_inv_apFourierEval_two_add_single_eucOne :
    ∃ b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1)), ∀ t : EuclideanSpace ℝ (Fin 1),
      (apFourierEval ((2 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1))) +
        AddLpOneAlgebra.single (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1) t)⁻¹ =
        apFourierEval b t :=
  let ⟨b, _, hb⟩ := exists_inv_apFourierEval_of_pos_iInf
    (isUnit_iff_exists_pos_le_norm_apFourierEval.mp isUnit_two_add_single_eucOne)
  ⟨b, hb⟩

/-- Evaluation at `0` of `1 - single (EuclideanSpace.single 0 1) 1` vanishes. -/
theorem apFourierEval_one_sub_single_eucOne_zero :
    apFourierEval ((1 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1))) -
      AddLpOneAlgebra.single (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1) 0 = 0 := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ, apFourierEval_add, apFourierEval_one, apFourierEval_smul,
    apFourierEval_single, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring

/-- Negative witness: `1 - single (EuclideanSpace.single 0 1) 1` is not a unit in
`AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1))` because its evaluation at `0` vanishes. -/
theorem not_isUnit_one_sub_single_eucOne :
    ¬ IsUnit ((1 : AddLpOneAlgebra (EuclideanSpace ℝ (Fin 1))) -
      AddLpOneAlgebra.single (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1) :=
  fun hu ↦ (hu.map (apFourierEvalStarAlgHom (0 : EuclideanSpace ℝ (Fin 1))).toAlgHom).ne_zero
    apFourierEval_one_sub_single_eucOne_zero

end Witnesses
end DiscreteConvolution
