module

public import PaperLib.Analysis.Fourier.NeuralOperator.Architecture
public import Mathlib.Analysis.Polynomial.Basic

import PaperLib.NumericalAnalysis.Approximation.Lagrange
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Architecture Sharpness: Translation Equivariance and Polynomial Activation Obstructions

This module establishes the structural sharpness obstructions for multi-layer Fourier neural
operators (`UnitAddTorus.FourierNeuralOperator`, `UnitAddTorus.SobolevFNO`) on periodic Sobolev
spaces under standard Lean axioms:
1. **Constant-bias translation equivariance & $1 / \sqrt{2}$ obstruction**: every FNO with
   spatially constant biases commutes with torus translations and maps $0$ to a spatially constant
   field, incurring error at least $1 / \sqrt{2}$ on `cosFirstModeConstOp`.
2. **Affine & constant activation obstructions**: at arbitrary depth, affine activations produce
   affine operators and incur uniform error at least $1 / 2$ on a compact segment.
3. **Polynomial activation degree obstruction**: for any polynomial $P$ of degree at most $r \ge 1$
   and any depth bound $L$, continuous-parameter FNOs cannot approximate
   $a \mapsto \hat{a}(0)^{r^L+1}$ beyond the best degree-$r^L$ uniform polynomial error on $[0, 1]$.

## Main declarations

* `UnitAddTorus.FourierLayer.IsSpatiallyHomogeneous`, `UnitAddTorus.FourierLayer.HasConstantBias`,
  `UnitAddTorus.FourierNeuralOperator.IsBiasFree`,
  `UnitAddTorus.FourierNeuralOperator.HasConstantBias`.
* `UnitAddTorus.FourierNeuralOperator.HasConstantBias.evalFn_translate_sub`,
  `UnitAddTorus.SobolevFNO.norm_sub_zero_ge_one_div_sqrt_two_of_hasConstantBias`,
  `UnitAddTorus.SobolevFNO.norm_sub_zero_ge_one_div_sqrt_two_of_isBiasFree`.
* `UnitAddTorus.SobolevFNO.not_universal_of_affine_activation`,
  `UnitAddTorus.SobolevFNO.not_universal_of_const_activation`,
  `UnitAddTorus.SobolevFNO.not_universal_of_polynomial_activation`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Convolution ENNReal InnerProductSpace NNReal Polynomial Real

namespace UnitAddTorus

/-! ### 4. Architecture Sharpness: Translation Equivariance and Polynomial Activations -/
section Sharpness
/-- A `FourierLayer` is **spatially homogeneous** (bias-free) if `L.bias = 0`. -/
def FourierLayer.IsSpatiallyHomogeneous {d m n : ℕ} (L : FourierLayer d m n) : Prop :=
  L.bias = 0

/-- Definitional unfolding of `FourierLayer.IsSpatiallyHomogeneous`. -/
theorem FourierLayer.isSpatiallyHomogeneous_def {d m n : ℕ} (L : FourierLayer d m n) :
    L.IsSpatiallyHomogeneous ↔ L.bias = 0 := by rfl

/-- Characterization of `FourierLayer.IsSpatiallyHomogeneous`. -/
@[simp, grind =]
theorem FourierLayer.isSpatiallyHomogeneous_iff {d m n : ℕ} (L : FourierLayer d m n) :
    L.IsSpatiallyHomogeneous ↔ L.bias = 0 := by rfl

/-- A `FourierLayer` has **spatially constant bias** if `L.bias` is a constant vector on
`UnitAddTorus (Fin d)`. -/
def FourierLayer.HasConstantBias {d m n : ℕ} (L : FourierLayer d m n) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n), ∀ x : UnitAddTorus (Fin d), L.bias x = c

/-- Definitional unfolding of `FourierLayer.HasConstantBias`. -/
theorem FourierLayer.hasConstantBias_def {d m n : ℕ} (L : FourierLayer d m n) : L.HasConstantBias ↔
    ∃ c : EuclideanSpace ℝ (Fin n), ∀ x, L.bias x = c := by rfl

/-- Every spatially homogeneous `FourierLayer` has constant bias (`0`). -/
theorem FourierLayer.IsSpatiallyHomogeneous.hasConstantBias {d m n : ℕ} {L : FourierLayer d m n}
    (hL : L.IsSpatiallyHomogeneous) : L.HasConstantBias :=
  ⟨0, fun x ↦ by rw [hL]; rfl⟩

/-- Every layer in a `FourierChain` has `bias = 0`. -/
def FourierChain.IsBiasFree {d : ℕ} : {m n : ℕ} → FourierChain d m n → Prop
  | _, _, .single L => L.IsSpatiallyHomogeneous
  | _, _, .cons head tail => head.IsSpatiallyHomogeneous ∧ tail.IsBiasFree

/-- Every layer in a `FourierChain` has spatially constant bias. -/
def FourierChain.HasConstantBias {d : ℕ} : {m n : ℕ} → FourierChain d m n → Prop
  | _, _, .single L => L.HasConstantBias
  | _, _, .cons head tail => head.HasConstantBias ∧ tail.HasConstantBias

/-- `IsBiasFree` implies `HasConstantBias` for `FourierChain`. -/
theorem FourierChain.IsBiasFree.hasConstantBias {d m n : ℕ} {c : FourierChain d m n} (hc :
    c.IsBiasFree) : c.HasConstantBias := by
  induction c with
  | single L => exact FourierLayer.IsSpatiallyHomogeneous.hasConstantBias hc
  | cons head tail ih =>
      exact ⟨FourierLayer.IsSpatiallyHomogeneous.hasConstantBias hc.1, ih hc.2⟩

/-- A `FourierNeuralOperator` is **bias-free** if `lift.bias = 0`, `proj.bias = 0`, and every
Fourier layer has `bias = 0`. -/
def FourierNeuralOperator.IsBiasFree {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u) : Prop
    :=
  N.lift.bias = 0 ∧ N.proj.bias = 0 ∧ N.chain.IsBiasFree

/-- Definitional unfolding of `FourierNeuralOperator.IsBiasFree`. -/
theorem FourierNeuralOperator.isBiasFree_def {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u)
    : N.IsBiasFree ↔ N.lift.bias = 0 ∧ N.proj.bias = 0 ∧ N.chain.IsBiasFree := by rfl

/-- A `FourierNeuralOperator` has **spatially constant biases** if every layer in `N.chain` has
spatially constant bias. -/
def FourierNeuralOperator.HasConstantBias {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u) :
    Prop :=
  N.chain.HasConstantBias

/-- Definitional unfolding of `FourierNeuralOperator.HasConstantBias`. -/
theorem FourierNeuralOperator.hasConstantBias_def {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a
    d_u) : N.HasConstantBias ↔ N.chain.HasConstantBias := by rfl

/-- Every bias-free `FourierNeuralOperator` has spatially constant biases. -/
theorem FourierNeuralOperator.IsBiasFree.hasConstantBias {d d_a d_u : ℕ} {N : FourierNeuralOperator
    d d_a d_u} (hN : N.IsBiasFree) : N.HasConstantBias :=
  FourierChain.IsBiasFree.hasConstantBias hN.2.2

/-- Translation equivariance of `matrixTorusConv` under `x ↦ x - h`. -/
theorem matrixTorusConv_translate_sub {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d)
    → ℝ)) (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) (h x : UnitAddTorus (Fin d)) :
    matrixTorusConv κ (fun y ↦ v (y - h)) x = matrixTorusConv κ v (x - h) := by
  ext i; simp only [matrixTorusConv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_sub_right_eq_self (fun y : UnitAddTorus (Fin d) ↦ κ i j (x - h - y) * (v y) j) h]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [show x - h - (y - h) = x - y by abel])

/-- Translation equivariance of `matrixTorusConv` under `x ↦ x + h`. -/
theorem matrixTorusConv_translate_add {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d)
    → ℝ)) (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) (h x : UnitAddTorus (Fin d)) :
    matrixTorusConv κ (fun y ↦ v (y + h)) x = matrixTorusConv κ v (x + h) := by
  simpa only [sub_neg_eq_add] using matrixTorusConv_translate_sub κ v (-h) x

private theorem layer_evalFn_translate_sub {d m n : ℕ} {L : FourierLayer d m n} (hL :
    L.HasConstantBias) (σ : ℝ → ℝ) (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) (h :
    UnitAddTorus (Fin d)) : L.evalFn σ (fun y ↦ v (y - h)) = fun x ↦ L.evalFn σ v (x - h) := by
  obtain ⟨c, hc⟩ := hL
  ext x i; simp only [FourierLayer.evalFn_apply, matrixTorusConv_translate_sub, hc x, hc (x - h)]

private theorem chain_evalFn_translate_sub {d m n : ℕ} {c : FourierChain d m n} (hc :
    c.HasConstantBias) (σ : ℝ → ℝ) (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) (h :
    UnitAddTorus (Fin d)) : c.evalFn σ (fun y ↦ v (y - h)) = fun x ↦ c.evalFn σ v (x - h) := by
  induction c with
  | single L => simpa only [FourierChain.evalFn_single] using layer_evalFn_translate_sub hc σ v h
  | cons head tail ih =>
      simp only [FourierChain.evalFn_cons]
      rw [layer_evalFn_translate_sub hc.1 σ v h, ih hc.2 (head.evalFn σ v)]

/-- **Exact translation equivariance**: every `FourierNeuralOperator` with spatially constant
biases commutes with spatial shifts $(\tau_h v)(x) = v(x - h)$. -/
theorem FourierNeuralOperator.HasConstantBias.evalFn_translate_sub {d d_a d_u : ℕ} {N :
    FourierNeuralOperator d d_a d_u} (hN : N.HasConstantBias) (σ : ℝ → ℝ) (v : UnitAddTorus (Fin d)
    → EuclideanSpace ℝ (Fin d_a)) (h : UnitAddTorus (Fin d)) : N.evalFn σ (fun y ↦ v (y - h)) = fun
    x ↦ N.evalFn σ v (x - h) := by
  ext x i
  have hlift : N.liftFn (fun y ↦ v (y - h)) = fun y ↦ N.liftFn v (y - h) := by
    ext y; simp only [FourierNeuralOperator.liftFn_apply]
  simp only [FourierNeuralOperator.evalFn_apply, hlift]
  rw [chain_evalFn_translate_sub hN σ (N.liftFn v) h]

/-- Exact translation equivariance of a constant-bias `FourierNeuralOperator` under `x ↦ x + h`. -/
theorem FourierNeuralOperator.HasConstantBias.evalFn_translate_add {d d_a d_u : ℕ} {N :
    FourierNeuralOperator d d_a d_u} (hN : N.HasConstantBias) (σ : ℝ → ℝ) (v : UnitAddTorus (Fin d)
    → EuclideanSpace ℝ (Fin d_a)) (h : UnitAddTorus (Fin d)) : N.evalFn σ (fun y ↦ v (y + h)) = fun
    x ↦ N.evalFn σ v (x + h) := by
  simpa only [sub_neg_eq_add] using hN.evalFn_translate_sub σ v (-h)

/-- Any `SobolevFNO` with spatially constant biases maps `0` to an almost-everywhere constant
vector field on `UnitAddTorus (Fin d)`. -/
theorem SobolevFNO.exists_ae_const_op_zero_of_hasConstantBias {σ : ℝ → ℝ} {d d_a d_u : ℕ} {s s' :
    ℝ} (F : SobolevFNO σ d d_a d_u s s') (hF : F.arch.HasConstantBias) : ∃ c : EuclideanSpace ℝ
    (Fin d_u), (F.op 0).val =ᵐ[volume] fun _ ↦ c := by
  let z₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a) := 0
  have hconst_fn : ∀ h : UnitAddTorus (Fin d),
      F.arch.evalFn σ z₀ (0 - h) = F.arch.evalFn σ z₀ 0 := fun h ↦ by
    have htr := congrFun (hF.evalFn_translate_sub σ z₀ h) 0
    have hz : (fun y : UnitAddTorus (Fin d) ↦ z₀ (y - h)) = z₀ := rfl
    rw [hz] at htr; exact htr.symm
  refine ⟨F.arch.evalFn σ z₀ 0,
    (F.ae_eq_evalFn 0).trans ((F.arch.evalFn_congr_ae σ (Lp.coeFn_zero _ 2 _)).trans ?_)⟩
  exact Eventually.of_forall fun x ↦ by simpa only [zero_sub, neg_neg] using hconst_fn (-x)

private theorem contDiff_cosFirstMode {d d_u : ℕ} (hd : 1 ≤ d) (hdu : 1 ≤ d_u) : ContDiff ℝ ∞ fun x
    : Fin d → ℝ ↦ (mFourier (-Pi.single (⟨0, hd⟩ : Fin d) (1 : ℤ)) (fun i ↦ (x i :
    UnitAddCircle))).re • EuclideanSpace.single (⟨0, hdu⟩ : Fin d_u) (1 : ℝ) := by
  have hre : ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦
      (mFourier (-Pi.single (⟨0, hd⟩ : Fin d) (1 : ℤ)) (fun i ↦ (x i : UnitAddCircle))).re) :=
    Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe _)
  exact hre.smul contDiff_const

/-- Constant continuous operator $G_*(a)(x) = \cos(2\pi x_0)\,e_0$ mapping every element of
`PeriodicEuclideanSobolev d s d_a` to the fundamental first-coordinate cosine mode in
`PeriodicEuclideanSobolev d s' d_u`. -/
def cosFirstModeConstOp (d d_a d_u : ℕ) (s s' : ℝ) (hd : 1 ≤ d) (hdu : 1 ≤ d_u) :
    PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u :=
  fun _ ↦ PeriodicVectorSobolev.ofSmooth s'
    (fun z ↦ (mFourier (-Pi.single (⟨0, hd⟩ : Fin d) (1 : ℤ)) z).re •
      EuclideanSpace.single (⟨0, hdu⟩ : Fin d_u) (1 : ℝ)) (contDiff_cosFirstMode hd hdu)

/-- `cosFirstModeConstOp` is globally continuous. -/
theorem continuous_cosFirstModeConstOp (d d_a d_u : ℕ) (s s' : ℝ) (hd : 1 ≤ d) (hdu : 1 ≤ d_u) :
    Continuous (cosFirstModeConstOp d d_a d_u s s' hd hdu) := continuous_const

/-- **Translation-equivariance $1 / \sqrt{2}$ obstruction**: for `1 ≤ d`, `1 ≤ d_u`, and `0 ≤ s'`,
every `F : SobolevFNO σ d d_a d_u s s'` with spatially constant biases incurs error
`‖cosFirstModeConstOp ... 0 - F.op 0‖ ≥ 1 / √2` at input `0`. -/
theorem SobolevFNO.norm_sub_zero_ge_one_div_sqrt_two_of_hasConstantBias {σ : ℝ → ℝ} {d d_a d_u : ℕ}
    {s s' : ℝ} (hd : 1 ≤ d) (hdu : 1 ≤ d_u) (hs' : 0 ≤ s') (F : SobolevFNO σ d d_a d_u s s') (hF :
    F.arch.HasConstantBias) : 1 / Real.sqrt 2 ≤ ‖cosFirstModeConstOp d d_a d_u s s' hd hdu 0 - F.op
    0‖ := by
  obtain ⟨c, hc⟩ := F.exists_ae_const_op_zero_of_hasConstantBias hF
  let i₀ : Fin d := ⟨0, hd⟩; let j₀ : Fin d_u := ⟨0, hdu⟩
  let e₀ : EuclideanSpace ℝ (Fin d_u) := EuclideanSpace.single j₀ (1 : ℝ)
  let k₀ : Fin d → ℤ := Pi.single i₀ 1
  have hk_ne_zero : k₀ ≠ 0 := fun h ↦ by have := congrFun h i₀; simp [k₀] at this
  have hk_ne_neg : k₀ ≠ -k₀ := fun h ↦ by have := congrFun h i₀; simp [k₀] at this
  have hk2_ne_zero : k₀ + k₀ ≠ 0 := fun h ↦ by have := congrFun h i₀; simp [k₀] at this
  let w₀ := cosFirstModeConstOp d d_a d_u s s' hd hdu 0
  have hcos_F : torusCosCoeff (F.op 0).val k₀ = 0 := by
    rw [torusCosCoeff_congr_ae hc k₀, torusCosCoeff_const]; simp [hk_ne_zero]
  have hcos_w₀ : torusCosCoeff w₀.val k₀ = (1 / 2 : ℝ) • e₀ := by
    dsimp only [w₀, cosFirstModeConstOp]; rw [PeriodicVectorSobolev.torusCosCoeff_ofSmooth]
    have hint_re : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k₀) z).re) volume :=
      (Complex.continuous_re.comp (mFourier (-k₀)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    let smulE₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d_u) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
    change torusCosCoeff (fun z ↦ smulE₀ ((mFourier (-k₀) z).re)) k₀ = _
    rw [torusCosCoeff_comp_clm smulE₀ hint_re k₀]
    have hdouble (z : UnitAddTorus (Fin d)) :
        2 * ((mFourier (-k₀) z).re * (mFourier (-k₀) z).re) = 1 + (mFourier (-(k₀ + k₀)) z).re := by
      have hre := congrArg Complex.re (by rw [neg_add, mFourier_add] :
        mFourier (-(k₀ + k₀)) z = mFourier (-k₀) z * mFourier (-k₀) z)
      have hnrm := Complex.normSq_apply (mFourier (-k₀) z)
      rw [Complex.normSq_eq_norm_sq, norm_mFourier_apply (-k₀) z] at hnrm
      simp only [Complex.mul_re] at hre; nlinarith
    have hint_d : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-(k₀ + k₀)) z).re) volume :=
      (Complex.continuous_re.comp
        (mFourier (-(k₀ + k₀))).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_eq : 2 * torusCosCoeff (fun z ↦ (mFourier (-k₀) z).re) k₀ =
        1 + torusCosCoeff (fun _ : UnitAddTorus (Fin d) ↦ (1 : ℝ)) (k₀ + k₀) := by
      rw [torusCosCoeff_def, torusCosCoeff_def]
      simp only [smul_eq_mul, mul_one, ← integral_const_mul]
      rw [integral_congr_ae (Eventually.of_forall hdouble), integral_add (integrable_const _)
        hint_d]; simp
    rw [torusCosCoeff_const, ite_eq_right_iff.mpr fun h ↦ absurd h hk2_ne_zero, add_zero] at hint_eq
    have hval : torusCosCoeff (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k₀) z).re) k₀ = 1 / 2 :=
      by linarith
    rw [hval]; rfl
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀, EuclideanSpace.single]
  have hdiff_cos_pos : ‖torusCosCoeff (w₀ - F.op 0).val k₀‖ ^ 2 = 1 / 4 := by
    rw [PeriodicVectorSobolev.val_sub, torusCosCoeff_lp_sub, hcos_w₀, hcos_F, sub_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, he₀_sq]; norm_num
  have hL2_sq : (1 / 2 : ℝ) ≤ ‖(w₀ - F.op 0).val‖ ^ 2 := by
    have hsub_le := sum_le_hasSum ({k₀, -k₀} : Finset (Fin d → ℤ)) (fun _ _ ↦ by positivity)
      (hasSum_norm_sq_torusCoeff (w₀ - F.op 0).val)
    rw [Finset.sum_pair hk_ne_neg, torusCosCoeff_neg, hdiff_cos_pos] at hsub_le
    linarith [sq_nonneg ‖torusSinCoeff (w₀ - F.op 0).val k₀‖,
      sq_nonneg ‖torusSinCoeff (w₀ - F.op 0).val (-k₀)‖]
  have hsq_H : (1 / Real.sqrt 2) ^ 2 ≤ ‖w₀ - F.op 0‖ ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hval := PeriodicVectorSobolev.norm_toL2_le hs' (w₀ - F.op 0)
    rw [PeriodicVectorSobolev.toL2_apply] at hval
    exact hL2_sq.trans (pow_le_pow_left₀ (norm_nonneg _) hval 2)
  nlinarith [norm_nonneg (w₀ - F.op 0), (by positivity : 0 ≤ 1 / Real.sqrt 2)]

/-- Bias-free specialization of `SobolevFNO.norm_sub_zero_ge_one_div_sqrt_two_of_hasConstantBias`.
-/
theorem SobolevFNO.norm_sub_zero_ge_one_div_sqrt_two_of_isBiasFree {σ : ℝ → ℝ} {d d_a d_u : ℕ} {s
    s' : ℝ} (hd : 1 ≤ d) (hdu : 1 ≤ d_u) (hs' : 0 ≤ s') (F : SobolevFNO σ d d_a d_u s s') (hF :
    F.arch.IsBiasFree) : 1 / Real.sqrt 2 ≤ ‖cosFirstModeConstOp d d_a d_u s s' hd hdu 0 - F.op 0‖
    := F.norm_sub_zero_ge_one_div_sqrt_two_of_hasConstantBias hd hdu hs' hF.hasConstantBias

private def mulVecCLM {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ]
    EuclideanSpace ℝ (Fin n) := (Matrix.toEuclideanLin W).toContinuousLinearMap

private theorem mulVecCLM_apply {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (mulVecCLM W z) i = (W.mulVec (WithLp.ofLp z)) i := rfl

private theorem memLp_affine_evalFn {d m n : ℕ} (α β : ℝ) (L : FourierLayer d m n) {v :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hv : MemLp v 2 (volume : Measure
    (UnitAddTorus (Fin d)))) : MemLp (L.evalFn (fun t ↦ α * t + β) v) 2 (volume : Measure
    (UnitAddTorus (Fin d))) := by
  have hpre := (((mulVecCLM L.weight).comp_memLp' hv).add
    (memLp_matrixTorusConv L.kernel_memLp hv)).add L.bias_memLp
  have hconst : MemLp (fun _ : UnitAddTorus (Fin d) ↦
      (WithLp.toLp 2 fun _ : Fin n ↦ β : EuclideanSpace ℝ (Fin n))) 2 volume := memLp_const _
  rw [show L.evalFn (fun t ↦ α * t + β) v = fun x ↦
      α • (mulVecCLM L.weight (v x) + matrixTorusConv L.kernel v x + L.bias x) +
        (WithLp.toLp 2 fun _ : Fin n ↦ β) by
    ext x i; simp [FourierLayer.evalFn_apply, mulVecCLM_apply]; ring]
  exact (hpre.const_smul α).add hconst

private theorem evalFn_affine_midpoint_layer {d m n : ℕ} (α β : ℝ) (L : FourierLayer d m n) {u w :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume : Measure
    (UnitAddTorus (Fin d)))) (hw : MemLp w 2 (volume : Measure (UnitAddTorus (Fin d)))) : L.evalFn
    (fun t ↦ α * t + β) ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) = (1 / 2 : ℝ) • L.evalFn (fun t ↦ α * t
    + β) u + (1 / 2 : ℝ) • L.evalFn (fun t ↦ α * t + β) w := by
  ext x i
  have hconv : (matrixTorusConv L.kernel ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) x) i =
      (1 / 2 : ℝ) * (matrixTorusConv L.kernel u x) i +
        (1 / 2 : ℝ) * (matrixTorusConv L.kernel w x) i := by
    rw [matrixTorusConv_add L.kernel_memLp (hu.const_smul _) (hw.const_smul _),
      matrixTorusConv_smul, matrixTorusConv_smul]
    simp [smul_eq_mul]
  have hmul : (L.weight.mulVec (WithLp.ofLp (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) x))) i =
      (1 / 2 : ℝ) * (L.weight.mulVec (WithLp.ofLp (u x))) i +
        (1 / 2 : ℝ) * (L.weight.mulVec (WithLp.ofLp (w x))) i := by
    change (L.weight.mulVec ((1 / 2 : ℝ) • WithLp.ofLp (u x) +
      (1 / 2 : ℝ) • WithLp.ofLp (w x))) i = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; simp [smul_eq_mul]
  dsimp only [Pi.add_apply, Pi.smul_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, FourierLayer.evalFn_apply, hconv, hmul]
  ring

private theorem chain_affine_midpoint {d m n : ℕ} (α β : ℝ) (c : FourierChain d m n) : (∀ {v},
    MemLp v 2 (volume : Measure (UnitAddTorus (Fin d))) → MemLp (c.evalFn (fun t ↦ α * t + β) v) 2
    (volume : Measure (UnitAddTorus (Fin d)))) ∧ (∀ {u w}, MemLp u 2 (volume : Measure
    (UnitAddTorus (Fin d))) → MemLp w 2 (volume : Measure (UnitAddTorus (Fin d))) → c.evalFn (fun t
    ↦ α * t + β) ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) = (1 / 2 : ℝ) • c.evalFn (fun t ↦ α * t + β) u
    + (1 / 2 : ℝ) • c.evalFn (fun t ↦ α * t + β) w) := by
  induction c with
  | single L =>
      refine ⟨fun hv ↦ ?_, fun hu hw ↦ ?_⟩
      · simpa only [FourierChain.evalFn_single] using memLp_affine_evalFn α β L hv
      · simpa only [FourierChain.evalFn_single] using evalFn_affine_midpoint_layer α β L hu hw
  | cons head tail ih =>
      refine ⟨fun hv ↦ ?_, fun hu hw ↦ ?_⟩
      · simpa only [FourierChain.evalFn_cons] using ih.1 (memLp_affine_evalFn α β head hv)
      · simp only [FourierChain.evalFn_cons, evalFn_affine_midpoint_layer α β head hu hw]
        exact ih.2 (memLp_affine_evalFn α β head hu) (memLp_affine_evalFn α β head hw)

private def zeroModeCoordCLM {d m : ℕ} (j : Fin m) : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume :
    Measure (UnitAddTorus (Fin d))) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ (torusCosCoeff v 0) j
       map_add' := fun u v ↦ by rw [torusCosCoeff_lp_add]; rfl
       map_smul' := fun c u ↦ by rw [torusCosCoeff_lp_smul]; rfl } :
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin d))) →ₗ[ℝ] ℝ)
    1 fun v ↦ by
      rw [one_mul, Real.norm_eq_abs]; change |(torusCosCoeff v 0) j| ≤ ‖v‖
      have h1 : |(torusCosCoeff v 0) j| ≤ ‖torusCosCoeff v 0‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusCosCoeff v 0) j
      have hle := sum_le_hasSum ({0} : Finset (Fin d → ℤ)) (fun _ _ ↦ by positivity)
        (hasSum_norm_sq_torusCoeff v)
      simp only [Finset.sum_singleton, torusSinCoeff_zero, norm_zero, sq, mul_zero,
        add_zero] at hle
      exact h1.trans (by nlinarith [norm_nonneg (torusCosCoeff v 0), norm_nonneg v])

private def zeroModeSobolevCLM {d m : ℕ} {s : ℝ} (hs : 0 ≤ s) (j : Fin m) :
    PeriodicEuclideanSobolev d s m →L[ℝ] ℝ :=
  (zeroModeCoordCLM j).comp (PeriodicVectorSobolev.toL2 hs)

private theorem abs_zeroModeSobolevCLM_le {d m : ℕ} {s : ℝ} (hs : 0 ≤ s) (j : Fin m)
    (a : PeriodicEuclideanSobolev d s m) : |zeroModeSobolevCLM hs j a| ≤ ‖a‖ := by
  have hclm : ‖zeroModeCoordCLM (d := d) j‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc |zeroModeSobolevCLM hs j a|
      ≤ ‖PeriodicVectorSobolev.toL2 hs a‖ := by
        simpa only [zeroModeSobolevCLM, ContinuousLinearMap.comp_apply, Real.norm_eq_abs, one_mul]
          using (zeroModeCoordCLM j).le_of_opNorm_le hclm (PeriodicVectorSobolev.toL2 hs a)
    _ ≤ ‖a‖ := PeriodicVectorSobolev.norm_toL2_le hs a

private def constUnitMode {d m : ℕ} (s : ℝ) (j : Fin m) : PeriodicEuclideanSobolev d s m :=
  PeriodicVectorSobolev.ofSmooth s
    (fun _ : UnitAddTorus (Fin d) ↦ EuclideanSpace.single j (1 : ℝ)) contDiff_const

private theorem torusCosCoeff_zero_smul_constUnitMode {d m : ℕ} (s : ℝ) (j : Fin m) (lam : ℝ) :
    (torusCosCoeff (lam • constUnitMode (d := d) s j).val 0) j = lam := by
  dsimp only [constUnitMode]
  rw [PeriodicVectorSobolev.val_smul, torusCosCoeff_lp_smul, PiLp.smul_apply, smul_eq_mul,
    PeriodicVectorSobolev.torusCosCoeff_ofSmooth, torusCosCoeff_zero]
  simp [EuclideanSpace.single]

private theorem zeroModeSobolevCLM_smul_constUnitMode {d m : ℕ} {s : ℝ} (hs : 0 ≤ s) (j : Fin m)
    (lam : ℝ) : zeroModeSobolevCLM hs j (lam • constUnitMode (d := d) s j) = lam := by
  simp only [zeroModeSobolevCLM, ContinuousLinearMap.comp_apply, PeriodicVectorSobolev.toL2_apply]
  exact torusCosCoeff_zero_smul_constUnitMode s j lam

/-- **Affine-activation obstruction**: for `1 ≤ d_a`, `1 ≤ d_u`, `0 ≤ s`, `0 ≤ s'`, and any affine
activation `σ(t) = α t + β` (at arbitrary depth!), there exist a compact set
`K ⊆ PeriodicEuclideanSobolev d s d_a` and a continuous nonlinear operator
`G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u` such that every
`F : SobolevFNO (fun t ↦ α * t + β) d d_a d_u s s'` incurs error `‖G a - F.op a‖ ≥ 1 / 2` at some
`a ∈ K`. -/
theorem SobolevFNO.not_universal_of_affine_activation {d d_a d_u : ℕ} {s s' : ℝ} (hda : 1 ≤ d_a)
    (hdu : 1 ≤ d_u) (hs : 0 ≤ s) (hs' : 0 ≤ s') (α β : ℝ) :
    ∃ (K : Set (PeriodicEuclideanSobolev d s d_a))
      (G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u),
      IsCompact K ∧ Continuous G ∧
      ∀ F : SobolevFNO (fun t ↦ α * t + β) d d_a d_u s s', ∃ a ∈ K, 1 / 2 ≤ ‖G a - F.op a‖ := by
  let j_a : Fin d_a := ⟨0, hda⟩; let j_u : Fin d_u := ⟨0, hdu⟩
  let e₀_a : EuclideanSpace ℝ (Fin d_a) := EuclideanSpace.single j_a (1 : ℝ)
  let e_a := constUnitMode (d := d) s j_a; let e_u := constUnitMode (d := d) s' j_u
  let K : Set (PeriodicEuclideanSobolev d s d_a) := (fun lam : ℝ ↦ lam • e_a) '' Set.Icc (-1) 1
  let G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u :=
    fun a ↦ (zeroModeSobolevCLM hs j_a a ^ 2) • e_u
  refine ⟨K, G, isCompact_Icc.image (continuous_id.smul continuous_const),
    ((zeroModeSobolevCLM hs j_a).continuous.pow 2).smul continuous_const, fun F ↦ ?_⟩
  have hmid_val : (F.op 0).val =
      (1 / 2 : ℝ) • (F.op e_a).val + (1 / 2 : ℝ) • (F.op (-e_a)).val := by
    let u₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a) := fun _ ↦ e₀_a
    let w₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a) := fun _ ↦ -e₀_a
    have hu_ae : (e_a.val : UnitAddTorus (Fin d) → _) =ᵐ[volume] u₀ :=
      PeriodicVectorSobolev.coeFn_ofSmooth s u₀ contDiff_const
    have hw_ae : ((-e_a).val : UnitAddTorus (Fin d) → _) =ᵐ[volume] w₀ :=
      (Lp.coeFn_neg e_a.val).trans (hu_ae.mono fun x hx ↦ by
        dsimp only [Pi.neg_apply, u₀, w₀] at hx ⊢; rw [hx])
    have h0_ae : ((0 : PeriodicEuclideanSobolev d s d_a).val : UnitAddTorus (Fin d) → _) =ᵐ[volume]
        (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • w₀ := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d_a)) 2 (volume : Measure (UnitAddTorus
        (Fin d)))] with x hx
      rw [PeriodicVectorSobolev.val_zero, hx]; ext i; simp [u₀, w₀]
    have hlift_mid : F.arch.liftFn ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • w₀) =
        (1 / 2 : ℝ) • F.arch.liftFn u₀ + (1 / 2 : ℝ) • F.arch.liftFn w₀ := by
      ext x i
      simp only [FourierNeuralOperator.liftFn_apply, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
        PiLp.smul_apply, WithLp.ofLp_toLp, NeuralNetwork.AffineLayer.eval_apply, smul_eq_mul]
      change (F.arch.lift.weight.mulVec ((1 / 2 : ℝ) • WithLp.ofLp (u₀ x) +
        (1 / 2 : ℝ) • WithLp.ofLp (w₀ x))) i + F.arch.lift.bias i = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmem_u : MemLp (F.arch.liftFn u₀) 2 (volume : Measure (UnitAddTorus (Fin d))) := by
      rw [show F.arch.liftFn u₀ = fun _ ↦ WithLp.toLp 2 (F.arch.lift.eval (WithLp.ofLp e₀_a)) by
        ext x; simp [FourierNeuralOperator.liftFn_apply, u₀]]
      exact memLp_const _
    have hmem_w : MemLp (F.arch.liftFn w₀) 2 (volume : Measure (UnitAddTorus (Fin d))) := by
      rw [show F.arch.liftFn w₀ = fun _ ↦ WithLp.toLp 2 (F.arch.lift.eval (WithLp.ofLp (-e₀_a))) by
        ext x; simp [FourierNeuralOperator.liftFn_apply, w₀]]
      exact memLp_const _
    have hchain_mid : F.arch.chain.evalFn (fun t ↦ α * t + β)
          (F.arch.liftFn ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • w₀)) =
        (1 / 2 : ℝ) • F.arch.chain.evalFn (fun t ↦ α * t + β) (F.arch.liftFn u₀) +
          (1 / 2 : ℝ) • F.arch.chain.evalFn (fun t ↦ α * t + β) (F.arch.liftFn w₀) := by
      rw [hlift_mid]
      exact (chain_affine_midpoint α β F.arch.chain).2 hmem_u hmem_w
    have heval_mid : F.arch.evalFn (fun t ↦ α * t + β) ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • w₀) =
        (1 / 2 : ℝ) • F.arch.evalFn (fun t ↦ α * t + β) u₀ +
          (1 / 2 : ℝ) • F.arch.evalFn (fun t ↦ α * t + β) w₀ := by
      ext x i; dsimp only [Pi.add_apply, Pi.smul_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, FourierNeuralOperator.evalFn_apply,
        hchain_mid]
      let z₁ := F.arch.chain.evalFn (fun t ↦ α * t + β) (F.arch.liftFn u₀) x
      let z₂ := F.arch.chain.evalFn (fun t ↦ α * t + β) (F.arch.liftFn w₀) x
      change (F.arch.proj.weight.mulVec ((1 / 2 : ℝ) • WithLp.ofLp z₁ +
        (1 / 2 : ℝ) • WithLp.ofLp z₂)) i + F.arch.proj.bias i = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [NeuralNetwork.AffineLayer.eval_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    apply Lp.ext_iff.2
    filter_upwards [F.ae_eq_evalFn 0, F.arch.evalFn_congr_ae _ h0_ae, F.ae_eq_evalFn e_a,
      F.arch.evalFn_congr_ae _ hu_ae, F.ae_eq_evalFn (-e_a), F.arch.evalFn_congr_ae _ hw_ae,
      Lp.coeFn_add ((1 / 2 : ℝ) • (F.op e_a).val) ((1 / 2 : ℝ) • (F.op (-e_a)).val), Lp.coeFn_smul
      (1 / 2 : ℝ) (F.op e_a).val, Lp.coeFn_smul (1 / 2 : ℝ) (F.op (-e_a)).val] with x h0 h0' hp hp'
      hm hm' hadd hs1 hs2
    dsimp only [Pi.add_apply, Pi.smul_apply] at hadd hs1 hs2 ⊢
    rw [h0, h0', heval_mid, hadd, hs1, hs2, hp, hp', hm, hm']; rfl
  have hF_rel : F.op e_a + F.op (-e_a) - (2 : ℝ) • F.op 0 = 0 := by
    apply PeriodicVectorSobolev.ext
    simp only [PeriodicVectorSobolev.val_sub, PeriodicVectorSobolev.val_add,
      PeriodicVectorSobolev.val_smul, PeriodicVectorSobolev.val_zero, hmid_val]
    rw [smul_add, smul_smul, smul_smul]; norm_num
  have hmean_ea : zeroModeSobolevCLM hs j_a e_a = 1 := by
    simpa [e_a] using zeroModeSobolevCLM_smul_constUnitMode (d := d) hs j_a 1
  have heu_norm : 1 ≤ ‖e_u‖ := by
    have h1 : zeroModeSobolevCLM hs' j_u e_u = 1 := by
      simpa [e_u] using zeroModeSobolevCLM_smul_constUnitMode (d := d) hs' j_u 1
    have h2 := abs_zeroModeSobolevCLM_le hs' j_u e_u
    rw [h1, abs_one] at h2
    exact h2
  have hid : (2 : ℝ) • e_u =
      (G e_a - F.op e_a) + (G (-e_a) - F.op (-e_a)) - (2 : ℝ) • (G 0 - F.op 0) := by
    have hG1 : G e_a = e_u := by simp [G, hmean_ea]
    have hG2 : G (-e_a) = e_u := by simp [G, map_neg, hmean_ea]
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG1, hG2, hG0, zero_sub, smul_neg, sub_neg_eq_add]
    calc (2 : ℝ) • e_u = (e_u + e_u) - (F.op e_a + F.op (-e_a) - (2 : ℝ) • F.op 0) := by
          rw [hF_rel, sub_zero, two_smul]
      _ = (e_u - F.op e_a) + (e_u - F.op (-e_a)) + (2 : ℝ) • F.op 0 := by abel
  have hcomb : (2 : ℝ) ≤ ‖G e_a - F.op e_a‖ + ‖G (-e_a) - F.op (-e_a)‖ + 2 * ‖G 0 - F.op 0‖ := by
    calc (2 : ℝ) ≤ ‖(2 : ℝ) • e_u‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
      _ = ‖(G e_a - F.op e_a) + (G (-e_a) - F.op (-e_a)) - (2 : ℝ) • (G 0 - F.op 0)‖ := by rw [hid]
      _ ≤ ‖(G e_a - F.op e_a) + (G (-e_a) - F.op (-e_a))‖ + ‖(2 : ℝ) • (G 0 - F.op 0)‖ :=
            norm_sub_le _ _
      _ ≤ ‖G e_a - F.op e_a‖ + ‖G (-e_a) - F.op (-e_a)‖ + 2 * ‖G 0 - F.op 0‖ := by
            rw [norm_smul, Real.norm_of_nonneg zero_le_two]
            exact add_le_add_left (norm_add_le _ _) _
  by_contra hlt; push Not at hlt
  linarith [hlt e_a ⟨1, ⟨by norm_num, by norm_num⟩, one_smul _ _⟩,
    hlt (-e_a) ⟨-1, ⟨by norm_num, by norm_num⟩, neg_one_smul _ _⟩,
    hlt 0 ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul _ _⟩]

/-- Constant-activation specialization of `SobolevFNO.not_universal_of_affine_activation`. -/
theorem SobolevFNO.not_universal_of_const_activation {d d_a d_u : ℕ} {s s' : ℝ} (hda : 1 ≤ d_a)
    (hdu : 1 ≤ d_u) (hs : 0 ≤ s) (hs' : 0 ≤ s') (c : ℝ) :
    ∃ (K : Set (PeriodicEuclideanSobolev d s d_a))
      (G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u),
      IsCompact K ∧ Continuous G ∧
      ∀ F : SobolevFNO (fun _ ↦ c) d d_a d_u s s', ∃ a ∈ K, 1 / 2 ≤ ‖G a - F.op a‖ := by
  rw [show (fun _ : ℝ ↦ c) = fun t : ℝ ↦ 0 * t + c from funext fun _ ↦ by ring]
  exact SobolevFNO.not_universal_of_affine_activation hda hdu hs hs' 0 c

/-- A `FourierLayer` has continuous parameters if all entries of `kernel` and `bias` are continuous
on `UnitAddTorus (Fin d)`. -/
def FourierLayer.HasContinuousParams {d m n : ℕ} (L : FourierLayer d m n) : Prop :=
  (∀ i j, Continuous (L.kernel i j)) ∧ Continuous L.bias

/-- Definitional unfolding of `FourierLayer.HasContinuousParams`. -/
theorem FourierLayer.hasContinuousParams_def {d m n : ℕ} (L : FourierLayer d m n) :
    L.HasContinuousParams ↔ (∀ i j, Continuous (L.kernel i j)) ∧ Continuous L.bias := by rfl

/-- Every layer in a `FourierChain` has continuous kernels and biases. -/
def FourierChain.HasContinuousParams {d : ℕ} : {m n : ℕ} → FourierChain d m n → Prop
  | _, _, .single L => L.HasContinuousParams
  | _, _, .cons head tail => head.HasContinuousParams ∧ tail.HasContinuousParams

/-- Every Fourier layer of a `FourierNeuralOperator` has continuous kernels and biases. -/
def FourierNeuralOperator.HasContinuousParams {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u)
    : Prop := N.chain.HasContinuousParams

/-- Definitional unfolding of `FourierNeuralOperator.HasContinuousParams`. -/
theorem FourierNeuralOperator.hasContinuousParams_def {d d_a d_u : ℕ} (N : FourierNeuralOperator d
    d_a d_u) : N.HasContinuousParams ↔ N.chain.HasContinuousParams := by rfl

private def IsContPolyMap {d m : ℕ} (D : ℕ) (v : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin
    m)) : Prop :=
  ∃ q : Fin m → UnitAddTorus (Fin d) → Polynomial ℝ,
    (∀ i x, (q i x).natDegree ≤ D) ∧ (∀ i p, Continuous fun x ↦ (q i x).coeff p) ∧
    ∀ (lam : ℝ) (x : UnitAddTorus (Fin d)) (i : Fin m), (v lam x) i = (q i x).eval lam

private theorem poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (p : ℕ) : (∑ i ∈ s,
    f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem continuous_finset_sum_fn {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι →
    X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_conv_of_continuous {d : ℕ} {κ g : UnitAddTorus (Fin d) → ℝ} (hκ :
    Continuous κ) (hg : Continuous g) : Continuous (fun x : UnitAddTorus (Fin d) ↦ ∫ y :
    UnitAddTorus (Fin d), κ (x - y) * g y) := by
  rw [show (fun x : UnitAddTorus (Fin d) ↦ ∫ y, κ (x - y) * g y) =
      (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] κ) by
    ext x; simp only [convolution_def, ContinuousLinearMap.mul_apply', mul_comm]]
  exact (HasCompactSupport.of_compactSpace κ).continuous_convolution_right
    (L := ContinuousLinearMap.mul ℝ ℝ)
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _)).locallyIntegrable hκ

private theorem continuous_coeff_pow {d : ℕ} {q : UnitAddTorus (Fin d) → Polynomial ℝ} (hq : ∀ p,
    Continuous fun x ↦ (q x).coeff p) (k : ℕ) : ∀ p, Continuous fun x ↦ ((q x) ^ k).coeff p := by
  induction k with
  | zero => intro p; simp only [pow_zero]; exact continuous_const
  | succ k ih =>
      intro p
      rw [show (fun x ↦ ((q x) ^ (k + 1)).coeff p) = fun x ↦ ∑ ab ∈ Finset.antidiagonal p,
          ((q x) ^ k).coeff ab.1 * (q x).coeff ab.2 by ext x; rw [pow_succ, Polynomial.coeff_mul]]
      exact continuous_finset_sum_fn _ fun ab _ ↦ (ih ab.1).mul (hq ab.2)

private theorem continuous_coeff_comp {d : ℕ} (P : Polynomial ℝ) {q : UnitAddTorus (Fin d) →
    Polynomial ℝ} (hq : ∀ p, Continuous fun x ↦ (q x).coeff p) (p : ℕ) : Continuous fun x ↦ (P.comp
    (q x)).coeff p := by
  have hdecomp (x : UnitAddTorus (Fin d)) : P.comp (q x) =
      ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff k) * (q x) ^ k := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp [Polynomial.sum_comp]
  rw [show (fun x ↦ (P.comp (q x)).coeff p) = fun x ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * ((q x) ^ k).coeff p by
    ext x; rw [hdecomp x, poly_coeff_finset_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Polynomial.coeff_C_mul _]
  exact continuous_finset_sum_fn _ fun k _ ↦ continuous_const.mul (continuous_coeff_pow hq k p)

private theorem isContPolyMap_layer {d m n : ℕ} {P : Polynomial ℝ} {r : ℕ} (hr : P.natDegree ≤ r)
    {L : FourierLayer d m n} (hL : L.HasContinuousParams) {D : ℕ} {v : ℝ → UnitAddTorus (Fin d) →
    EuclideanSpace ℝ (Fin m)} (hv : IsContPolyMap D v) : IsContPolyMap (r * D) (fun lam ↦ L.evalFn
    (fun t ↦ P.eval t) (v lam)) := by
  obtain ⟨q, hq_deg, hq_cont, hq_eval⟩ := hv
  let convPoly (i : Fin n) (j : Fin m) (x : UnitAddTorus (Fin d)) : Polynomial ℝ :=
    ∑ p ∈ Finset.range (D + 1),
      Polynomial.C (∫ y : UnitAddTorus (Fin d), L.kernel i j (x - y) * (q j y).coeff p) *
        Polynomial.X ^ p
  have hconv_deg (i : Fin n) (j : Fin m) (x : UnitAddTorus (Fin d)) :
      (convPoly i j x).natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ p).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
  have hconv_cont (i : Fin n) (j : Fin m) (p : ℕ) :
      Continuous fun x ↦ (convPoly i j x).coeff p := by
    rw [show (fun x ↦ (convPoly i j x).coeff p) = fun x ↦ ∑ b ∈ Finset.range (D + 1),
        if p = b then ∫ y, L.kernel i j (x - y) * (q j y).coeff b else 0 by
      ext x; rw [poly_coeff_finset_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp]
    refine continuous_finset_sum_fn _ fun b _ ↦ ?_
    split_ifs
    · exact continuous_conv_of_continuous (hL.1 i j) (hq_cont j b)
    · exact continuous_const
  have hconv_eval (i : Fin n) (j : Fin m) (lam : ℝ) (x : UnitAddTorus (Fin d)) :
      (convPoly i j x).eval lam = ∫ y, L.kernel i j (x - y) * (v lam y) j := by
    let κij := L.kernel i j
    simp only [convPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hq_eval]
    change ∑ p ∈ Finset.range (D + 1), (∫ y, κij (x - y) * (q j y).coeff p) * lam ^ p =
      ∫ y, κij (x - y) * (q j y).eval lam
    have hexp (y : UnitAddTorus (Fin d)) : κij (x - y) * (q j y).eval lam =
        ∑ p ∈ Finset.range (D + 1), (κij (x - y) * (q j y).coeff p) * lam ^ p := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg j y)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]
    have hcont_term (p : ℕ) : Continuous fun y : UnitAddTorus (Fin d) ↦
        (κij (x - y) * (q j y).coeff p) * lam ^ p :=
      (((hL.1 i j).comp (continuous_const.sub continuous_id)).fun_mul (hq_cont j p)).fun_mul
        continuous_const
    rw [integral_finsetSum _ fun p _ ↦ (hcont_term p).integrable_of_hasCompactSupport
      (.of_compactSpace _)]
    exact Finset.sum_congr rfl fun p _ ↦ (integral_mul_const _ _).symm
  let qPre (i : Fin n) (x : UnitAddTorus (Fin d)) : Polynomial ℝ :=
    (∑ j : Fin m, (Polynomial.C (L.weight i j) * q j x + convPoly i j x)) +
      Polynomial.C ((L.bias x) i)
  have hpre_deg (i : Fin n) (x : UnitAddTorus (Fin d)) : (qPre i x).natDegree ≤ D := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (Polynomial.natDegree_add_le _
      _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (hq_deg j x)) (hconv_deg i j x))
  have hpre_cont (i : Fin n) (p : ℕ) : Continuous fun x ↦ (qPre i x).coeff p := by
    rw [show (fun x ↦ (qPre i x).coeff p) = fun x ↦
        (∑ j : Fin m, (L.weight i j * (q j x).coeff p + (convPoly i j x).coeff p)) +
          if p = 0 then (L.bias x) i else 0 by
      ext x; rw [Polynomial.coeff_add, poly_coeff_finset_sum, Polynomial.coeff_C]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]]
    refine (continuous_finset_sum_fn _ fun j _ ↦
      (continuous_const.mul (hq_cont j p)).add (hconv_cont i j p)).add ?_
    split_ifs
    · exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp hL.2
    · exact continuous_const
  refine ⟨fun i x ↦ P.comp (qPre i x), fun i x ↦ ?_,
    fun i p ↦ continuous_coeff_comp P (hpre_cont i) p, fun lam x i ↦ ?_⟩
  · exact Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hr (hpre_deg i x))
  · simp only [FourierLayer.evalFn_apply, Polynomial.eval_comp, qPre, Polynomial.eval_add,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hconv_eval, hq_eval,
      matrixTorusConv_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private theorem isContPolyMap_chain {d m n : ℕ} {P : Polynomial ℝ} {r : ℕ} (hr : P.natDegree ≤ r)
    {c : FourierChain d m n} (hc : c.HasContinuousParams) : ∀ {D : ℕ} {v : ℝ → UnitAddTorus (Fin d)
    → EuclideanSpace ℝ (Fin m)}, IsContPolyMap D v → IsContPolyMap (r ^ c.length * D) (fun lam ↦
    c.evalFn (fun t ↦ P.eval t) (v lam)) := by
  induction c with
  | single L => intro D v hv; simpa only [FourierChain.length_single, pow_one,
      FourierChain.evalFn_single] using isContPolyMap_layer hr hc hv
  | cons head tail ih => intro D v hv; simpa only [FourierChain.length_cons, pow_succ, mul_assoc,
      FourierChain.evalFn_cons] using ih hc.2 (isContPolyMap_layer hr hc.1 hv)

/-- **Polynomial-activation degree obstruction**: for `1 ≤ d_a`, `1 ≤ d_u`, `0 ≤ s`, `0 ≤ s'`,
`1 ≤ r`, any polynomial `P : ℝ[X]` with `P.natDegree ≤ r`, and any depth bound `L : ℕ`, there exist
a compact set `K ⊆ PeriodicEuclideanSobolev d s d_a`, a continuous nonlinear operator
`G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u`, and `ε₀ > 0` such that
every `F : SobolevFNO (fun t ↦ P.eval t) d d_a d_u s s'` with `F.arch.length ≤ L` and continuous
kernels and biases incurs error `‖G a - F.op a‖ ≥ ε₀` at some `a ∈ K`. -/
theorem SobolevFNO.not_universal_of_polynomial_activation {d d_a d_u : ℕ} {s s' : ℝ} (hda : 1 ≤
    d_a) (hdu : 1 ≤ d_u) (hs : 0 ≤ s) (hs' : 0 ≤ s') {r : ℕ} (hr_pos : 1 ≤ r) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ r) (L : ℕ) :
    ∃ (K : Set (PeriodicEuclideanSobolev d s d_a))
      (G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u) (ε₀ : ℝ),
      0 < ε₀ ∧ IsCompact K ∧ Continuous G ∧
      ∀ F : SobolevFNO (fun t ↦ P.eval t) d d_a d_u s s', F.arch.length ≤ L →
        F.arch.HasContinuousParams → ∃ a ∈ K, ε₀ ≤ ‖G a - F.op a‖ := by
  let j_a : Fin d_a := ⟨0, hda⟩; let j_u : Fin d_u := ⟨0, hdu⟩
  let e₀_a : EuclideanSpace ℝ (Fin d_a) := EuclideanSpace.single j_a (1 : ℝ)
  let e_a := constUnitMode (d := d) s j_a; let e_u := constUnitMode (d := d) s' j_u
  let K : Set (PeriodicEuclideanSobolev d s d_a) := (fun lam : ℝ ↦ lam • e_a) '' Set.Icc 0 1
  let M : ℕ := r ^ L
  let G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u :=
    fun a ↦ (zeroModeSobolevCLM hs j_a a ^ (M + 1)) • e_u
  let fTarget : C(Set.Icc (0 : ℝ) 1, ℝ) := (Polynomial.X ^ (M + 1)).toContinuousMapOn (Set.Icc 0 1)
  let ε₀ : ℝ := Polynomial.bestUniformError 0 1 M fTarget
  have hε₀_pos : 0 < ε₀ := by
    refine lt_of_le_of_ne (Polynomial.bestUniformError_nonneg 0 1 M fTarget) fun h0 ↦ ?_
    obtain ⟨p, hp, hpf⟩ := Polynomial.bestUniformError_eq_zero_iff.mp h0.symm
    have hinf : Set.Infinite {x : ℝ | p.eval x = (Polynomial.X ^ (M + 1) : ℝ[X]).eval x} := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹)
        (fun m₁ m₂ hm ↦ by exact_mod_cast add_right_cancel (inv_inj.mp hm)) fun k ↦ ?_
      simpa [fTarget] using DFunLike.congr_fun hpf ⟨((k : ℝ) + 1)⁻¹,
        by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    have hdeg := Polynomial.mem_degreeLE.mp (Polynomial.eq_of_infinite_eval_eq p _ hinf ▸ hp)
    rw [Polynomial.degree_X_pow (R := ℝ) (M + 1)] at hdeg; norm_cast at hdeg; omega
  refine ⟨K, G, ε₀, hε₀_pos, isCompact_Icc.image (continuous_id.smul continuous_const),
    ((zeroModeSobolevCLM hs j_a).continuous.pow (M + 1)).smul continuous_const,
    fun F hlen hcont ↦ ?_⟩
  have hlift_poly : IsContPolyMap 1 (fun lam ↦ F.arch.liftFn (fun _ ↦ lam • e₀_a)) := by
    refine ⟨fun i _ ↦ Polynomial.C ((F.arch.lift.weight.mulVec (WithLp.ofLp e₀_a)) i) *
        Polynomial.X + Polynomial.C (F.arch.lift.bias i), fun i _ ↦ ?_, fun _ _ ↦ continuous_const,
      fun lam _ i ↦ ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
    · simp only [FourierNeuralOperator.liftFn_apply, WithLp.ofLp_toLp,
        NeuralNetwork.AffineLayer.eval_apply]
      change (F.arch.lift.weight.mulVec (lam • WithLp.ofLp e₀_a)) i + F.arch.lift.bias i = _
      rw [Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]; ring
  obtain ⟨qChain, hq_deg, hq_cont, hq_eval⟩ := isContPolyMap_chain hP hcont hlift_poly
  let D : ℕ := r ^ F.arch.length
  have hD_le : D ≤ M := Nat.pow_le_pow_right hr_pos hlen
  let qOut (x : UnitAddTorus (Fin d)) : Polynomial ℝ :=
    (∑ m : Fin F.arch.latentOut, Polynomial.C (F.arch.proj.weight j_u m) * qChain m x) +
      Polynomial.C (F.arch.proj.bias j_u)
  have hqOut_deg (x : UnitAddTorus (Fin d)) : (qOut x).natDegree ≤ M := by
    refine ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))).trans hD_le
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ ↦ (Polynomial.natDegree_C_mul_le _
      _).trans (by simpa only [D, FourierNeuralOperator.length_def, mul_one] using hq_deg m x)
  have hqOut_cont (p : ℕ) : Continuous fun x ↦ (qOut x).coeff p := by
    rw [show (fun x ↦ (qOut x).coeff p) = fun x ↦
        (∑ m : Fin F.arch.latentOut, F.arch.proj.weight j_u m * (qChain m x).coeff p) +
          (Polynomial.C (F.arch.proj.bias j_u)).coeff p by
      ext x; rw [Polynomial.coeff_add, poly_coeff_finset_sum]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ Polynomial.coeff_C_mul _]
    exact (continuous_finset_sum_fn _ fun m _ ↦ continuous_const.mul (hq_cont m p)).add
      continuous_const
  let Q : Polynomial ℝ := ∑ p ∈ Finset.range (M + 1),
    Polynomial.C (∫ x : UnitAddTorus (Fin d), (qOut x).coeff p) * Polynomial.X ^ p
  have hQ_mem : Q ∈ Polynomial.degreeLE ℝ M :=
    Polynomial.mem_degreeLE.mpr <| Polynomial.degree_le_of_natDegree_le <|
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ p).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
  have hQ_eval (lam : ℝ) : Q.eval lam = zeroModeSobolevCLM hs' j_u (F.op (lam • e_a)) := by
    simp only [zeroModeSobolevCLM, ContinuousLinearMap.comp_apply, PeriodicVectorSobolev.toL2_apply]
    change Q.eval lam = (torusCosCoeff (F.op (lam • e_a)).val 0) j_u
    have hea_ae : (e_a.val : UnitAddTorus (Fin d) → _) =ᵐ[volume] fun _ ↦ e₀_a :=
      PeriodicVectorSobolev.coeFn_ofSmooth s (fun _ : UnitAddTorus (Fin d) ↦ e₀_a) contDiff_const
    have ha_ae : ((lam • e_a).val : UnitAddTorus (Fin d) → _) =ᵐ[volume] fun _ ↦ lam • e₀_a :=
      (Lp.coeFn_smul lam e_a.val).trans
        (hea_ae.mono fun x hx ↦ by dsimp only [Pi.smul_apply] at hx ⊢; rw [hx])
    have hop_ae := (F.ae_eq_evalFn (lam • e_a)).trans (F.arch.evalFn_congr_ae _ ha_ae)
    have hpt (x : UnitAddTorus (Fin d)) :
        (F.arch.evalFn (fun t ↦ P.eval t) (fun _ ↦ lam • e₀_a) x) j_u = (qOut x).eval lam := by
      simp [FourierNeuralOperator.evalFn_apply, NeuralNetwork.AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct, qOut, Polynomial.eval_add, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, hq_eval]
    let pj_u : EuclideanSpace ℝ (Fin d_u) →L[ℝ] ℝ := EuclideanSpace.proj j_u
    have hproj_cos := (torusCosCoeff_comp_clm pj_u
      (((Lp.memLp (F.op (lam • e_a)).val).integrable one_le_two).congr hop_ae) 0).symm
    rw [torusCosCoeff_congr_ae hop_ae 0]
    change Q.eval lam = pj_u (torusCosCoeff _ 0)
    rw [hproj_cos, torusCosCoeff_zero, show (fun x ↦ pj_u (F.arch.evalFn (fun t ↦ P.eval t)
        (fun _ ↦ lam • e₀_a) x)) = fun x ↦ ∑ p ∈ Finset.range (M + 1), (qOut x).coeff p * lam ^ p
      from funext fun x ↦ (hpt x).trans (Polynomial.eval_eq_sum_range'
        (Nat.lt_succ_of_le (hqOut_deg x)) lam),
      integral_finsetSum _ fun p _ ↦ ((hqOut_cont p).fun_mul
        continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun p _ ↦ (integral_mul_const _ _).symm
  have herr_le := Polynomial.bestUniformError_le_of_mem_degreeLE fTarget hQ_mem
  obtain ⟨tMax, -, htMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (fTarget - Q.toContinuousMapOn (Set.Icc 0 1)).continuous.norm.continuousOn
  have hnorm_le : ‖fTarget - Q.toContinuousMapOn (Set.Icc 0 1)‖ ≤
      |(tMax : ℝ) ^ (M + 1) - Q.eval (tMax : ℝ)| :=
    (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun t ↦ by
      simpa [fTarget, Real.norm_eq_abs] using htMax (mem_univ t)
  refine ⟨(tMax : ℝ) • e_a, ⟨(tMax : ℝ), tMax.2, rfl⟩, ?_⟩
  have hG_t : zeroModeSobolevCLM hs' j_u (G ((tMax : ℝ) • e_a)) = (tMax : ℝ) ^ (M + 1) := by
    dsimp only [G]
    rw [zeroModeSobolevCLM_smul_constUnitMode hs' j_u,
      zeroModeSobolevCLM_smul_constUnitMode hs j_a]
  have hpoint : |(tMax : ℝ) ^ (M + 1) - Q.eval (tMax : ℝ)| ≤
      ‖G ((tMax : ℝ) • e_a) - F.op ((tMax : ℝ) • e_a)‖ := by
    rw [← hG_t, hQ_eval, ← map_sub]
    exact abs_zeroModeSobolevCLM_le hs' j_u _
  linarith [herr_le, hnorm_le]
end Sharpness
end UnitAddTorus
