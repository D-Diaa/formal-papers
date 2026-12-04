module

public import PaperLib.Analysis.Normed.PisierProjectionFdn.RademacherKConvexity
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

/-!
# Bonami-Beckner Hypercontractive Semigroup on the Discrete Cube

This module formalizes the Bonami-Beckner noise operator `T_ρ` and exponential semigroup
`T(t) = e^{-t L}` acting on Banach-space-valued functions on the discrete cube `ι → Bool`,
together with its Markov contraction properties on `L^p`, its infinitesimal generator (the
number operator `L`), its analytic continuation `T(z) = e^{-z L}` to the complex plane and
open sectors in the right half-plane, its `L^2` contraction on the closed right half-plane,
and the Cauchy extraction bound relating circle bounds on `T_w` to the Rademacher projection.
-/

@[expose] public section

namespace PaperLib.Analysis.Normed.PisierProjectionFdn.CubeSemigroup

open BooleanFunction
open PaperLib.Analysis.Normed.PisierProjectionFdn.RademacherKConvexity

section RealNoise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real Bonami-Beckner Markov kernel on the discrete cube `ι → Bool` with noise
parameter `ρ : ℝ`:
`K_ρ(x, y) = ∏ i : ι, (1 + ρ * w_{i}(x) * w_{i}(y)) / 2`. -/
noncomputable def cubeNoiseKernel (ρ : ℝ) (x y : ι → Bool) : ℝ :=
  ∏ i : ι, (1 + ρ * walshChar ({i} : Finset ι) x * walshChar ({i} : Finset ι) y) / 2

/-- The Banach-space-valued Bonami-Beckner noise operator `T_ρ` on `ι → Bool`, defined as
the Walsh-Fourier multiplier `(T_ρ f)(x) = ∑ S, ρ ^ |S| * w_S(x) • f̂(S)`. -/
noncomputable def cubeNoiseOpB (ρ : ℝ) (f : (ι → Bool) → E) (x : ι → Bool) : E :=
  ∑ S : Finset ι, (ρ ^ S.card * walshChar S x) • fourierCoeffB f S

/-- The level-`k` Walsh-Fourier (homogeneous chaos) projection on `E`-valued functions on
the discrete cube: `(P_k f)(x) = ∑_{|S| = k} w_S(x) • f̂(S)`. -/
noncomputable def cubeLevelProjB (k : ℕ) (f : (ι → Bool) → E) (x : ι → Bool) : E :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = k),
    walshChar S x • fourierCoeffB f S

omit [DecidableEq ι] in
private lemma cubeNoiseKernel_symm (ρ : ℝ) (x y : ι → Bool) :
    cubeNoiseKernel ρ x y = cubeNoiseKernel ρ y x := by
  unfold cubeNoiseKernel
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

omit [DecidableEq ι] in
/-- For `|ρ| ≤ 1`, the Bonami-Beckner noise kernel is pointwise nonnegative. -/
lemma cubeNoiseKernel_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ι → Bool) :
    0 ≤ cubeNoiseKernel ρ x y := by
  unfold cubeNoiseKernel
  refine Finset.prod_nonneg fun i _ ↦ ?_
  have h1 : |ρ * walshChar ({i} : Finset ι) x * walshChar ({i} : Finset ι) y| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_walshChar, abs_walshChar, mul_one, mul_one]
    exact hρ
  have h2 := (abs_le.mp h1).1
  linarith

/-- For every `ρ : ℝ` and `x`, the noise kernel sums to `1` over `y`. -/
lemma sum_cubeNoiseKernel_right (ρ : ℝ) (x : ι → Bool) :
    (∑ y : ι → Bool, cubeNoiseKernel ρ x y) = 1 := by
  simp only [cubeNoiseKernel, walshChar, Finset.prod_singleton]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    (1 + ρ * CommunicationComplexity.boolSign (x i) * CommunicationComplexity.boolSign b) / 2)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [CommunicationComplexity.boolSign]
  ring

/-- For every `ρ : ℝ` and `y`, the noise kernel sums to `1` over `x`. -/
lemma sum_cubeNoiseKernel_left (ρ : ℝ) (y : ι → Bool) :
    (∑ x : ι → Bool, cubeNoiseKernel ρ x y) = 1 := by
  simp_rw [cubeNoiseKernel_symm ρ _ y]
  exact sum_cubeNoiseKernel_right ρ y

/-- Kernel representation of the Banach-valued noise operator:
`(T_ρ f)(x) = ∑ y, K_ρ(x, y) • f(y)`. -/
lemma cubeNoiseOpB_eq_sum_kernel (ρ : ℝ) (f : (ι → Bool) → E) (x : ι → Bool) :
    cubeNoiseOpB ρ f x = ∑ y : ι → Bool, cubeNoiseKernel ρ x y • f y := by
  have hwalsh : ∀ (S : Finset ι) (z : ι → Bool),
      ∏ i ∈ S, walshChar ({i} : Finset ι) z = walshChar S z := fun S z ↦ by
    simp [walshChar]
  unfold cubeNoiseOpB fourierCoeffB cubeExpectB
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext; simp) fun y _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [cubeNoiseKernel, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_one_add, Finset.powerset_univ, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, hwalsh]
  ring

omit [DecidableEq ι] in
/-- Walsh-Fourier multiplier property: `(T_ρ f)̂(S) = ρ ^ |S| • f̂(S)`. -/
lemma fourierCoeffB_cubeNoiseOpB (ρ : ℝ) (f : (ι → Bool) → E) (S : Finset ι) :
    fourierCoeffB (cubeNoiseOpB ρ f) S = ρ ^ S.card • fourierCoeffB f S := by
  classical
  change cubeExpectB (fun x ↦ walshChar S x • cubeNoiseOpB ρ f x) = _
  unfold cubeExpectB cubeNoiseOpB
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_single S ?_ ?_).trans ?_
  · intro T _ hTS
    have h1 : ∀ x : ι → Bool,
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (walshChar S x * (ρ ^ T.card * walshChar T x)) =
          ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (walshChar S x * walshChar T x) * ρ ^ T.card :=
      fun x ↦ by ring
    simp_rw [h1, ← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum]
    have h := BooleanFunction.cubeInner_walshChar S T
    rw [BooleanFunction.cubeInner, BooleanFunction.cubeExpect_def, div_eq_inv_mul,
      ite_eq_right (Ne.symm hTS)] at h
    rw [h, zero_mul, zero_smul]
  · intro hS
    exact absurd (Finset.mem_univ S) hS
  · have h1 : ∀ x : ι → Bool,
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (walshChar S x * (ρ ^ S.card * walshChar S x)) =
          ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (walshChar S x * walshChar S x) * ρ ^ S.card :=
      fun x ↦ by ring
    simp_rw [h1, ← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum]
    have h := BooleanFunction.cubeInner_walshChar S S
    rw [BooleanFunction.cubeInner, BooleanFunction.cubeExpect_def, div_eq_inv_mul,
      ite_eq_left rfl] at h
    rw [h, one_mul]

omit [DecidableEq ι] in
/-- At `ρ = 1`, the noise operator is the identity: `T_1 f = f`. -/
lemma cubeNoiseOpB_one (f : (ι → Bool) → E) :
    cubeNoiseOpB 1 f = f := by
  classical
  funext x
  rw [cubeNoiseOpB_eq_sum_kernel]
  have hK : ∀ y : ι → Bool, cubeNoiseKernel 1 x y = if y = x then 1 else 0 := by
    intro y
    unfold cubeNoiseKernel
    by_cases h : y = x
    · subst h
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hsq : walshChar ({i} : Finset ι) y * walshChar ({i} : Finset ι) y = 1 := by
        simp only [walshChar, Finset.prod_singleton]
        cases y i <;> norm_num
      linarith
    · simp only [h, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hmul : walshChar ({i} : Finset ι) x * walshChar ({i} : Finset ι) y = -1 := by
        simp only [walshChar, Finset.prod_singleton]
        cases hxi : x i <;> cases hyi : y i <;> simp_all
      linarith
  simp [hK]

omit [DecidableEq ι] in
/-- Multiplicative semigroup law for the noise operator:
`T_{ρ₁} (T_{ρ₂} f) = T_{ρ₁ * ρ₂} f`. -/
lemma cubeNoiseOpB_comp (ρ₁ ρ₂ : ℝ) (f : (ι → Bool) → E) :
    cubeNoiseOpB ρ₁ (cubeNoiseOpB ρ₂ f) = cubeNoiseOpB (ρ₁ * ρ₂) f := by
  classical
  funext x
  simp only [cubeNoiseOpB, fourierCoeffB_cubeNoiseOpB]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smul_smul, mul_pow]
  congr 1
  ring

omit [DecidableEq ι] in
/-- The level-`1` Walsh-Fourier projection coincides with the Rademacher projection. -/
lemma cubeLevelProjB_one_eq_rademacherProjB (f : (ι → Bool) → E) :
    cubeLevelProjB 1 f = rademacherProjB f := by
  classical
  funext x
  unfold cubeLevelProjB rademacherProjB
  have hset : Finset.univ.filter (fun S : Finset ι ↦ S.card = 1) =
      Finset.univ.image (fun i : ι ↦ ({i} : Finset ι)) := by
    ext S
    simp [Finset.card_eq_one, eq_comm]
  rw [hset, Finset.sum_image]
  intro i _ j _ h
  exact Finset.singleton_injective h

omit [NormedSpace ℝ E] in
/-- Schur-test `L^p` bound for a nonnegative kernel with constant row and column sums `C`. -/
private lemma cubeLpNormB_le_of_pointwise_kernel_bound
    {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    {K : (ι → Bool) → (ι → Bool) → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K x y)
    (hK_right : ∀ x, (∑ y : ι → Bool, K x y) = C)
    (hK_left : ∀ y, (∑ x : ι → Bool, K x y) = C)
    {f g : (ι → Bool) → E}
    (hfg : ∀ x, ‖g x‖ ≤ ∑ y : ι → Bool, K x y * ‖f y‖) :
    cubeLpNormB p g ≤ C * cubeLpNormB p f := by
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := hp_pos.ne'
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hg : ∀ x, ‖g x‖ = 0 := fun x ↦ by
      have hK0 : ∀ y, K x y = 0 := fun y ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hK_nonneg x y)).mp
          (hK_right x) y (Finset.mem_univ y)
      have hle := hfg x
      simp [hK0] at hle
      simp [hle]
    simp [cubeLpNormB, cubeLpNorm, cubeExpect, hg, hp_ne]
  · have hpt : ∀ x, ‖g x‖ ^ p ≤ C ^ p * ∑ y, (K x y / C) * ‖f y‖ ^ p := by
      intro x
      have hdiv : ‖g x‖ / C ≤ ∑ y, (K x y / C) * ‖f y‖ := by
        rw [div_le_iff₀ hC_pos, Finset.sum_mul]
        refine (hfg x).trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
        field_simp [hC_pos.ne']
      have hconv : (∑ y : ι → Bool, (K x y / C) * ‖f y‖) ^ p ≤
          ∑ y : ι → Bool, (K x y / C) * ‖f y‖ ^ p := by
        simpa [smul_eq_mul] using
          (convexOn_rpow hp).map_sum_le
            (t := Finset.univ) (w := fun y ↦ K x y / C) (p := fun y ↦ ‖f y‖)
            (fun y _ ↦ div_nonneg (hK_nonneg x y) hC_pos.le)
            (by rw [← Finset.sum_div, hK_right x, div_self hC_pos.ne'])
            (fun y _ ↦ norm_nonneg (f y))
      have hle : (‖g x‖ / C) ^ p ≤ ∑ y, (K x y / C) * ‖f y‖ ^ p :=
        (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hC_pos.le) hdiv hp_pos.le).trans hconv
      rw [Real.div_rpow (norm_nonneg _) hC_pos.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hC_pos p)] at hle
      linarith
    have hsum : (∑ x : ι → Bool, ‖g x‖ ^ p) ≤ C ^ p * ∑ y : ι → Bool, ‖f y‖ ^ p := by
      calc ∑ x : ι → Bool, ‖g x‖ ^ p
          ≤ ∑ x : ι → Bool, C ^ p * ∑ y, (K x y / C) * ‖f y‖ ^ p :=
            Finset.sum_le_sum fun x _ ↦ hpt x
        _ = C ^ p * ∑ x, ∑ y, (K x y / C) * ‖f y‖ ^ p := by rw [← Finset.mul_sum]
        _ = C ^ p * ∑ y, ∑ x, (K x y / C) * ‖f y‖ ^ p := by rw [Finset.sum_comm]
        _ = C ^ p * ∑ y, (∑ x, K x y / C) * ‖f y‖ ^ p := by
            congr 1; exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul ..).symm
        _ = C ^ p * ∑ y, ‖f y‖ ^ p := by
            congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.sum_div, hK_left y, div_self hC_pos.ne', one_mul]
    have hexp : cubeExpect (fun x ↦ ‖g x‖ ^ p) ≤ C ^ p * cubeExpect (fun y ↦ ‖f y‖ ^ p) := by
      simp only [cubeExpect, div_eq_inv_mul]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      convert hsum
    have hnonneg_g : 0 ≤ cubeExpect (fun x ↦ ‖g x‖ ^ p) := by
      simp only [cubeExpect]
      positivity
    have hnonneg_f : 0 ≤ cubeExpect (fun y ↦ ‖f y‖ ^ p) := by
      simp only [cubeExpect]
      positivity
    simp only [cubeLpNormB, cubeLpNorm, abs_norm, one_div]
    calc (cubeExpect (fun x ↦ ‖g x‖ ^ p)) ^ p⁻¹
        ≤ (C ^ p * cubeExpect (fun y ↦ ‖f y‖ ^ p)) ^ p⁻¹ :=
          Real.rpow_le_rpow hnonneg_g hexp (inv_nonneg.mpr hp_pos.le)
      _ = (C ^ p) ^ p⁻¹ * (cubeExpect (fun y ↦ ‖f y‖ ^ p)) ^ p⁻¹ :=
          Real.mul_rpow (Real.rpow_nonneg hC_pos.le p) hnonneg_f
      _ = C * (cubeExpect (fun y ↦ ‖f y‖ ^ p)) ^ p⁻¹ := by
          rw [Real.rpow_rpow_inv hC_pos.le hp_ne]

omit [DecidableEq ι] in
/-- Markov contraction on `L^p(Ω; E)`: for `1 ≤ p` and `|ρ| ≤ 1`,
`‖T_ρ f‖_{L^p(E)} ≤ ‖f‖_{L^p(E)}`. -/
theorem cubeLpNormB_cubeNoiseOpB_le {p ρ : ℝ} (hp : 1 ≤ p) (hρ : |ρ| ≤ 1)
    (f : (ι → Bool) → E) :
    cubeLpNormB p (cubeNoiseOpB ρ f) ≤ cubeLpNormB p f := by
  classical
  simpa only [one_mul] using
    cubeLpNormB_le_of_pointwise_kernel_bound hp zero_le_one
      (cubeNoiseKernel_nonneg hρ)
      (sum_cubeNoiseKernel_right ρ)
      (sum_cubeNoiseKernel_left ρ)
      (fun x ↦ by
        rw [cubeNoiseOpB_eq_sum_kernel]
        exact (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun y _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (cubeNoiseKernel_nonneg hρ x y)])

end RealNoise

section RealSemigroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real Bonami-Beckner exponential semigroup `T(t) = e^{-t L} = T_{e^{-t}}` acting on
`E`-valued functions on the discrete cube. -/
noncomputable def cubeSemigroupB (t : ℝ) (f : (ι → Bool) → E) : (ι → Bool) → E :=
  cubeNoiseOpB (Real.exp (-t)) f

/-- The discrete cube number operator (infinitesimal generator of `T(t)`):
`(L f)(x) = ∑ S, |S| * w_S(x) • f̂(S)`. -/
noncomputable def cubeNumberOpB (f : (ι → Bool) → E) (x : ι → Bool) : E :=
  ∑ S : Finset ι, ((S.card : ℝ) * walshChar S x) • fourierCoeffB f S

omit [DecidableEq ι] in
/-- Identity at `t = 0`: `T(0) f = f`. -/
theorem cubeSemigroupB_zero (f : (ι → Bool) → E) :
    cubeSemigroupB 0 f = f := by
  simp [cubeSemigroupB, cubeNoiseOpB_one]

omit [DecidableEq ι] in
/-- Semigroup law: `T(s + t) f = T(s) (T(t) f)`. -/
theorem cubeSemigroupB_add (s t : ℝ) (f : (ι → Bool) → E) :
    cubeSemigroupB (s + t) f = cubeSemigroupB s (cubeSemigroupB t f) := by
  simp only [cubeSemigroupB, cubeNoiseOpB_comp, neg_add, Real.exp_add]

omit [DecidableEq ι] in
/-- Contraction semigroup on `L^p(Ω; E)` for `t ≥ 0` and `1 ≤ p`. -/
theorem cubeLpNormB_cubeSemigroupB_le {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t)
    (f : (ι → Bool) → E) :
    cubeLpNormB p (cubeSemigroupB t f) ≤ cubeLpNormB p f := by
  apply cubeLpNormB_cubeNoiseOpB_le hp
  rw [abs_of_pos (Real.exp_pos (-t))]
  exact Real.exp_le_one_iff.mpr (by linarith)

omit [DecidableEq ι] in
/-- Infinitesimal generator differential equation:
`d/dt (T(t) f)(x) = - (L (T(t) f))(x)`. -/
theorem hasDerivAt_cubeSemigroupB (t : ℝ) (f : (ι → Bool) → E) (x : ι → Bool) :
    HasDerivAt (fun s : ℝ ↦ cubeSemigroupB s f x)
      (-(cubeNumberOpB (cubeSemigroupB t f) x)) t := by
  classical
  have hfun : (fun s : ℝ ↦ cubeSemigroupB s f x) =
      fun s ↦ ∑ S : Finset ι, (Real.exp ((S.card : ℝ) * (-s)) * walshChar S x) •
        fourierCoeffB f S := by
    funext s
    simp only [cubeSemigroupB, cubeNoiseOpB, Real.exp_nat_mul]
  have hderiv : -(cubeNumberOpB (cubeSemigroupB t f) x) =
      ∑ S : Finset ι,
        ((Real.exp ((S.card : ℝ) * (-t)) * ((S.card : ℝ) * (-1))) * walshChar S x) •
          fourierCoeffB f S := by
    simp only [cubeNumberOpB, cubeSemigroupB, fourierCoeffB_cubeNoiseOpB, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Real.exp_nat_mul, smul_smul, ← neg_smul]
    congr 1
    ring
  rw [hfun, hderiv]
  refine HasDerivAt.fun_sum fun S _ ↦ ?_
  exact ((((hasDerivAt_id t).neg.const_mul (S.card : ℝ)).exp).mul_const
    (walshChar S x)).smul_const (fourierCoeffB f S)

end RealSemigroup

section ComplexSemigroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complex Bonami-Beckner kernel on `ι → Bool` for `w : ℂ`:
`K_w(x, y) = ∏ i : ι, (1 + w * w_{i}(x) * w_{i}(y)) / 2`. -/
private noncomputable def cubeNoiseKernelC (w : ℂ) (x y : ι → Bool) : ℂ :=
  ∏ i : ι, (1 + w * (walshChar ({i} : Finset ι) x : ℂ) *
    (walshChar ({i} : Finset ι) y : ℂ)) / 2

/-- The complex Bonami-Beckner noise operator `T_w` on a complex normed space `E`,
defined via the Walsh-Fourier multiplier `(T_w f)(x) = ∑ S, (w ^ |S| * w_S(x)) • f̂(S)`. -/
noncomputable def cubeNoiseOpC (w : ℂ) (f : (ι → Bool) → E) (x : ι → Bool) : E :=
  ∑ S : Finset ι, (w ^ S.card * (walshChar S x : ℂ)) • fourierCoeffB f S

/-- The analytic continuation `T(z) = e^{-z L}` of the Bonami-Beckner semigroup to `ℂ`. -/
noncomputable def cubeSemigroupC (z : ℂ) (f : (ι → Bool) → E) : (ι → Bool) → E :=
  cubeNoiseOpC (Complex.exp (-z)) f

/-- The complex number operator `(L f)(x) = ∑ S, (|S| * w_S(x)) • f̂(S)`. -/
noncomputable def cubeNumberOpC (f : (ι → Bool) → E) (x : ι → Bool) : E :=
  ∑ S : Finset ι, ((S.card : ℂ) * (walshChar S x : ℂ)) • fourierCoeffB f S

/-- The open sector of half-angle `θ` in the right half-plane:
`Σ_θ = {z ∈ ℂ | Re z > 0 ∧ |Im z| < tan θ * Re z}`. -/
def openSector (θ : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.re ∧ |z.im| < Real.tan θ * z.re}

omit [DecidableEq ι] in
private lemma fourierCoeffB_cubeNoiseOpC (w : ℂ) (f : (ι → Bool) → E) (S : Finset ι) :
    fourierCoeffB (cubeNoiseOpC w f) S = w ^ S.card • fourierCoeffB f S := by
  classical
  have h1 : ∀ x : ι → Bool, cubeNoiseOpC w f x =
      ∑ T : Finset ι, walshChar T x • (w ^ T.card • fourierCoeffB f T) := fun x ↦ by
    unfold cubeNoiseOpC
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [mul_comm, mul_smul, Complex.coe_smul]
  have hsum : ∀ (instF : Fintype (ι → Bool)),
      (@Finset.univ (ι → Bool) instF).sum (fun x ↦ walshChar S x • cubeNoiseOpC w f x) =
      ∑ T : Finset ι, (if S = T then (2 : ℝ) ^ Fintype.card ι else 0) •
        (w ^ T.card • fourierCoeffB f T) := fun instF ↦ by
    simp_rw [h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    convert sum_walshChar_mul_walshChar S T
  conv_lhs =>
    unfold fourierCoeffB cubeExpectB
    dsimp only
  rw [hsum]
  simp [smul_smul]

private lemma cubeNoiseOpC_eq_sum_kernel (w : ℂ) (f : (ι → Bool) → E) (x : ι → Bool) :
    cubeNoiseOpC w f x = ∑ y : ι → Bool, cubeNoiseKernelC w x y • f y := by
  unfold cubeNoiseOpC cubeNoiseKernelC
  have hcard : ∀ (z : ι → Bool) (S : Finset ι),
      ∏ i ∈ S, (walshChar ({i} : Finset ι) z : ℂ) = (walshChar S z : ℂ) := by
    intro z S
    rw [← Complex.ofReal_prod]
    congr 1
    simp [walshChar]
  simp only [fourierCoeffB, cubeExpectB]
  have hsmul : ∀ (r : ℝ) (v : E), r • v = (r : ℂ) • v := fun r v ↦ by
    rw [← algebraMap_smul ℂ r v]
    rfl
  simp only [hsmul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext; simp) fun y _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_eq_inv_mul]
  rw [Finset.prod_congr rfl (fun i _ ↦ add_comm (1 : ℂ) _), Finset.prod_add, Finset.powerset_univ]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  push_cast
  ring

private lemma sum_norm_cubeNoiseKernelC_right (w : ℂ) (x : ι → Bool) :
    (∑ y : ι → Bool, ‖cubeNoiseKernelC w x y‖) =
      ((‖(1 : ℂ) + w‖ + ‖(1 : ℂ) - w‖) / 2) ^ Fintype.card ι := by
  simp only [cubeNoiseKernelC, norm_prod, walshChar, Finset.prod_singleton]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    ‖(1 + w * (CommunicationComplexity.boolSign (x i) : ℂ) *
      (CommunicationComplexity.boolSign b : ℂ)) / 2‖),
    ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp [CommunicationComplexity.boolSign, sub_eq_add_neg] <;> ring

omit [DecidableEq ι] in
/-- `cubeSemigroupC` extends `cubeSemigroupB` along the real axis. -/
theorem cubeSemigroupC_ofReal (t : ℝ) (f : (ι → Bool) → E) :
    cubeSemigroupC (t : ℂ) f = cubeSemigroupB t f := by
  funext x
  simp only [cubeSemigroupC, cubeSemigroupB, cubeNoiseOpC, cubeNoiseOpB]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.coe_smul]

omit [DecidableEq ι] in
/-- Semigroup law for the complexified semigroup: `T(z + w) f = T(z) (T(w) f)`. -/
theorem cubeSemigroupC_add (z w : ℂ) (f : (ι → Bool) → E) :
    cubeSemigroupC (z + w) f = cubeSemigroupC z (cubeSemigroupC w f) := by
  classical
  funext x
  simp only [cubeSemigroupC, cubeNoiseOpC, fourierCoeffB_cubeNoiseOpC, smul_smul, neg_add,
    Complex.exp_add, mul_pow]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  ring

omit [DecidableEq ι] in
/-- Complex derivative of the semigroup: `d/dz (T(z) f)(x) = - (L (T(z) f))(x)`. -/
theorem hasDerivAt_cubeSemigroupC (z : ℂ) (f : (ι → Bool) → E) (x : ι → Bool) :
    HasDerivAt (fun w : ℂ ↦ cubeSemigroupC w f x)
      (-(cubeNumberOpC (cubeSemigroupC z f) x)) z := by
  classical
  have hterm : ∀ S : Finset ι,
      HasDerivAt
        (fun w : ℂ ↦ (Complex.exp (-w) ^ S.card * (walshChar S x : ℂ)) • fourierCoeffB f S)
        ((-((S.card : ℂ) * (walshChar S x : ℂ) * Complex.exp (-z) ^ S.card)) •
          fourierCoeffB f S) z := by
    intro S
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w) ^ S.card)
        (-((S.card : ℂ) * Complex.exp (-z) ^ S.card)) z := by
      have h := ((hasDerivAt_id z).neg.const_mul (S.card : ℂ)).cexp
      have h' : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w) ^ S.card)
          (Complex.exp ((S.card : ℂ) * -z) * ((S.card : ℂ) * -1)) z :=
        h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
          (Complex.exp_nat_mul (-w) S.card).symm)
      convert h' using 1
      rw [Complex.exp_nat_mul]
      ring
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w) ^ S.card * (walshChar S x : ℂ))
        (-((S.card : ℂ) * (walshChar S x : ℂ) * Complex.exp (-z) ^ S.card)) z := by
      convert h1.mul_const (walshChar S x : ℂ) using 1
      ring
    exact h2.smul_const (fourierCoeffB f S)
  have hsum : HasDerivAt (fun w : ℂ ↦ cubeSemigroupC w f x)
      (∑ S : Finset ι, (-((S.card : ℂ) * (walshChar S x : ℂ) * Complex.exp (-z) ^ S.card)) •
        fourierCoeffB f S) z := by
    refine (HasDerivAt.sum (u := Finset.univ) (fun S _ ↦ hterm S)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [cubeSemigroupC, cubeNoiseOpC, Finset.sum_apply]
  convert hsum using 1
  simp only [cubeNumberOpC, cubeSemigroupC, fourierCoeffB_cubeNoiseOpC, smul_smul,
    ← Finset.sum_neg_distrib, ← neg_smul]

omit [DecidableEq ι] in
/-- Analyticity of `z ↦ T(z) f x` on every open sector `Σ_θ` in the right half-plane. -/
theorem differentiableOn_cubeSemigroupC_openSector (θ : ℝ)
    (f : (ι → Bool) → E) (x : ι → Bool) :
    DifferentiableOn ℂ (fun z : ℂ ↦ cubeSemigroupC z f x) (openSector θ) := by
  intro z _
  exact (hasDerivAt_cubeSemigroupC z f x).differentiableAt.differentiableWithinAt

omit [DecidableEq ι] in
/-- General `L^p(Ω; E)` norm bound for the complex noise operator via the kernel `L^1` norm:
`‖T_w f‖_{L^p(E)} ≤ ((‖1 + w‖ + ‖1 - w‖) / 2) ^ |ι| * ‖f‖_{L^p(E)}`. -/
theorem cubeLpNormB_cubeNoiseOpC_le {p : ℝ} (hp : 1 ≤ p) (w : ℂ)
    (f : (ι → Bool) → E) :
    cubeLpNormB p (cubeNoiseOpC w f) ≤
      ((‖(1 : ℂ) + w‖ + ‖(1 : ℂ) - w‖) / 2) ^ Fintype.card ι * cubeLpNormB p f := by
  classical
  refine cubeLpNormB_le_of_pointwise_kernel_bound hp (by positivity)
    (K := fun x y ↦ ‖cubeNoiseKernelC w x y‖)
    (fun _ _ ↦ norm_nonneg _)
    (fun x ↦ sum_norm_cubeNoiseKernelC_right w x)
    (fun y ↦ ?_)
    (fun x ↦ ?_)
  · have hsymm : ∀ x, cubeNoiseKernelC w x y = cubeNoiseKernelC w y x := fun x ↦ by
      unfold cubeNoiseKernelC
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hsymm]
    exact sum_norm_cubeNoiseKernelC_right w y
  · rw [cubeNoiseOpC_eq_sum_kernel]
    calc ‖∑ y : ι → Bool, cubeNoiseKernelC w x y • f y‖
        ≤ ∑ y : ι → Bool, ‖cubeNoiseKernelC w x y • f y‖ := norm_sum_le _ _
      _ = ∑ y : ι → Bool, ‖cubeNoiseKernelC w x y‖ * ‖f y‖ := by
          simp_rw [norm_smul]

omit [DecidableEq ι] in
private lemma cubeLpNormB_two_sq_eq_sum_sq_complex (f : (ι → Bool) → ℂ) :
    cubeLpNormB 2 f ^ 2 = ∑ S : Finset ι, ‖fourierCoeffB f S‖ ^ 2 := by
  classical
  have hf : ∀ x, f x = ∑ S : Finset ι, (walshChar S x : ℂ) * fourierCoeffB f S := by
    intro x
    have h := congr_fun (cubeNoiseOpB_one f) x
    simpa [cubeNoiseOpB, Complex.real_smul] using h.symm
  have hnorm (x : ι → Bool) :
      ‖f x‖ ^ 2 = ∑ S : Finset ι,
        (fourierCoeffB f S * ((walshChar S x : ℂ) * starRingEnd ℂ (f x))).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (f x)),
      ← Complex.mul_conj]
    have h1 : f x * starRingEnd ℂ (f x) =
        ∑ S : Finset ι, fourierCoeffB f S * ((walshChar S x : ℂ) * starRingEnd ℂ (f x)) := by
      nth_rw 1 [hf x]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ by ring
    rw [h1, Complex.re_sum]
  have hL2 : cubeLpNormB 2 f ^ 2 = cubeExpect (fun x ↦ ‖f x‖ ^ 2) := by
    unfold cubeLpNormB cubeLpNorm
    simp only [abs_norm, Real.rpow_two]
    have hnn : 0 ≤ cubeExpect (fun x ↦ ‖f x‖ ^ 2) := by
      unfold cubeExpect
      positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num [Real.rpow_one]
  rw [hL2]
  simp_rw [hnorm]
  unfold cubeExpect
  simp only [div_eq_inv_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Complex.re_sum, ← Finset.mul_sum]
  have hsmul : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := fun r z ↦ by simp
  rw [hsmul, ← mul_assoc, mul_comm (_ : ℂ) (fourierCoeffB f S), mul_assoc]
  have hconj := fourierCoeffB_comp_clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) f S
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  congr 2

omit [DecidableEq ι] in
/-- Contraction of `T(z)` on `L^2(Ω; ℂ)` throughout the closed right half-plane
`{z ∈ ℂ | 0 ≤ Re z}`. -/
theorem cubeLpNormB_two_cubeSemigroupC_complex_le {z : ℂ} (hz : 0 ≤ z.re)
    (f : (ι → Bool) → ℂ) :
    cubeLpNormB 2 (cubeSemigroupC z f) ≤ cubeLpNormB 2 f := by
  classical
  have hsq : cubeLpNormB 2 (cubeSemigroupC z f) ^ 2 ≤ cubeLpNormB 2 f ^ 2 := by
    rw [cubeLpNormB_two_sq_eq_sum_sq_complex, cubeLpNormB_two_sq_eq_sum_sq_complex]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [cubeSemigroupC, fourierCoeffB_cubeNoiseOpC, smul_eq_mul, norm_mul, norm_pow,
      Complex.norm_exp, Complex.neg_re, mul_pow]
    have hexp : Real.exp (-z.re) ^ S.card ≤ 1 :=
      pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
    have hexp_nonneg : 0 ≤ Real.exp (-z.re) ^ S.card :=
      pow_nonneg (Real.exp_nonneg _) _
    have hexp2 : (Real.exp (-z.re) ^ S.card) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖fourierCoeffB f S‖]
  have hnonneg : 0 ≤ cubeLpNormB 2 f := cubeLpNormB_nonneg 2 f
  nlinarith

omit [DecidableEq ι] [NormedSpace ℂ E] in
private lemma cubeLpNormB_sum_le {α : Type*} {p : ℝ} (hp : 1 ≤ p)
    (s : Finset α) (g : α → (ι → Bool) → E) :
    cubeLpNormB p (fun x ↦ ∑ a ∈ s, g a x) ≤ ∑ a ∈ s, cubeLpNormB p (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p⁻¹ ≠ 0 := inv_ne_zero hp0
    simp [cubeLpNormB, cubeLpNorm, cubeExpect, one_div, Real.zero_rpow hp0, Real.zero_rpow hp1]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have hadd := Real.Lp_add_le Finset.univ (fun x ↦ ‖g a x‖)
      (fun x ↦ ‖∑ b ∈ s, g b x‖) hp
    have hmono :
        (∑ x : ι → Bool, ‖g a x + ∑ b ∈ s, g b x‖ ^ p) ^ p⁻¹ ≤
        (∑ x : ι → Bool, |‖g a x‖ + ‖∑ b ∈ s, g b x‖| ^ p) ^ p⁻¹ := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (by positivity)
      refine Finset.sum_le_sum fun x _ ↦ ?_
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
      rw [abs_of_nonneg (by positivity)]
      exact norm_add_le _ _
    have hcomb := le_trans hmono (by simpa [one_div] using hadd)
    simp only [cubeLpNormB, cubeLpNorm, cubeExpect, abs_norm, div_eq_inv_mul, mul_one] at hcomb ⊢
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
        Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
        Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    convert hcomb

omit [DecidableEq ι] in
private lemma rademacherProjB_eq_avg_cubeNoiseOpC
    {r : ℝ} (hr : r ≠ 0) (f : (ι → Bool) → E) (x : ι → Bool) :
    rademacherProjB f x =
      ∑ j : Fin (Fintype.card ι + 2),
        ((((Fintype.card ι + 2 : ℕ) : ℂ) * (r : ℂ))⁻¹ *
          Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / ((Fintype.card ι + 2 : ℕ) : ℂ)))) •
          cubeNoiseOpC
            ((r : ℂ) * Complex.exp
              (2 * Real.pi * Complex.I * (j : ℂ) / ((Fintype.card ι + 2 : ℕ) : ℂ))) f x := by
  classical
  set N : ℕ := Fintype.card ι + 2 with hN_def
  have hN_pos : 0 < N := by omega
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [← cubeLevelProjB_one_eq_rademacherProjB]
  unfold cubeLevelProjB cubeNoiseOpC
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S.card = 1
  · simp only [ite_eq_left hS]
    have hcoeff :
        (∑ j : Fin N,
          ((N : ℂ) * (r : ℂ))⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
            (((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) ^ S.card *
              (walshChar S x : ℂ))) = (walshChar S x : ℂ) := by
      rw [hS]
      have hterm : ∀ j : Fin N,
          ((N : ℂ) * (r : ℂ))⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
            (((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) ^ 1 *
              (walshChar S x : ℂ)) = (N : ℂ)⁻¹ * (walshChar S x : ℂ) := by
        intro j
        rw [pow_one]
        have hexp :
            Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        calc
          ((N : ℂ) * (r : ℂ))⁻¹ *
              Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
              ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) *
                (walshChar S x : ℂ))
            = (((N : ℂ) * (r : ℂ))⁻¹ * (r : ℂ)) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
                  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
                (walshChar S x : ℂ) := by ring
          _ = (N : ℂ)⁻¹ * 1 * (walshChar S x : ℂ) := by
                rw [hexp]; field_simp
          _ = (N : ℂ)⁻¹ * (walshChar S x : ℂ) := by ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hcoeff, Complex.coe_smul]
  · simp only [ite_eq_right hS]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((S.card : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hintC : (((S.card : ℤ) - 1 : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have hk' := congrArg (· * (N : ℂ)) hk
        simp only [div_mul_cancel₀ _ hN_ne] at hk'
        push_cast at hk' ⊢
        linear_combination hk'
      have hint : (S.card : ℤ) - 1 = k * (N : ℤ) := Int.cast_injective hintC
      have hScard : S.card ≤ Fintype.card ι := S.card_le_univ
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have hk1 : k ≤ -1 := by omega
        nlinarith
      · omega
      · have hk1 : 1 ≤ k := by omega
        nlinarith
    have hζ_pow : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(S.card : ℤ) - 1, ?_⟩
      field_simp [hN_ne]
    have hgeom : (∑ j : Fin N, ζ ^ (j : ℕ)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j)]
      have hgs := geom_sum_mul ζ N
      rw [hζ_pow, sub_self] at hgs
      exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hζ_ne)
    have hcoeff :
        (∑ j : Fin N,
          ((N : ℂ) * (r : ℂ))⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
            (((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) ^ S.card *
              (walshChar S x : ℂ))) = 0 := by
      have hterm : ∀ j : Fin N,
          ((N : ℂ) * (r : ℂ))⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
            (((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) ^ S.card *
              (walshChar S x : ℂ)) =
          ((N : ℂ) * (r : ℂ))⁻¹ * (r : ℂ) ^ S.card * (walshChar S x : ℂ) * ζ ^ (j : ℕ) := by
        intro j
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp :
            Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
              Complex.exp ((S.card : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) =
            ζ ^ (j : ℕ) := by
          rw [← Complex.exp_add, ← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        calc
          ((N : ℂ) * (r : ℂ))⁻¹ *
              Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
              ((r : ℂ) ^ S.card *
                Complex.exp ((S.card : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
                (walshChar S x : ℂ))
            = ((N : ℂ) * (r : ℂ))⁻¹ * (r : ℂ) ^ S.card * (walshChar S x : ℂ) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) *
                  Complex.exp ((S.card : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)))) := by
                ring
          _ = ((N : ℂ) * (r : ℂ))⁻¹ * (r : ℂ) ^ S.card * (walshChar S x : ℂ) * ζ ^ (j : ℕ) := by
                rw [hexp]
      simp_rw [hterm, ← Finset.mul_sum, hgeom, mul_zero]
    rw [hcoeff, zero_smul]

omit [DecidableEq ι] in
/-- Circle-to-Rademacher projection bound (Pisier's Cauchy extraction): if `T_w` is bounded
by `M` on the circle `|w| = r` (`r > 0`) in `L^p(Ω; E)`, then the Rademacher projection
satisfies `‖R_1 f‖_{L^p(E)} ≤ (M / r) * ‖f‖_{L^p(E)}`. -/
theorem cubeLpNormB_rademacherProjB_le_of_circle_bound {p r M : ℝ}
    (hp : 1 ≤ p) (hr : 0 < r)
    (f : (ι → Bool) → E)
    (hM : ∀ θ : ℝ,
      cubeLpNormB p (cubeNoiseOpC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) f) ≤
        M * cubeLpNormB p f) :
    cubeLpNormB p (rademacherProjB f) ≤ (M / r) * cubeLpNormB p f := by
  classical
  set N : ℕ := Fintype.card ι + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfun : rademacherProjB f = fun x ↦
      ∑ j : Fin N,
        (((N : ℂ) * (r : ℂ))⁻¹ *
          Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)))) •
          cubeNoiseOpC
            ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) f x := by
    funext x
    exact rademacherProjB_eq_avg_cubeNoiseOpC hr.ne' f x
  have hsmul : ∀ (c : ℂ) (g : (ι → Bool) → E),
      cubeLpNormB p (fun x ↦ c • g x) = ‖c‖ * cubeLpNormB p g := by
    intro c g
    have hp_pos : 0 < p := by linarith
    simp only [cubeLpNormB, cubeLpNorm, cubeExpect, norm_smul, abs_norm, abs_mul,
      abs_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), ← Finset.mul_sum, mul_div_assoc,
      one_div]
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p) (by positivity),
      Real.rpow_rpow_inv (norm_nonneg c) hp_pos.ne']
  rw [hfun]
  calc
    cubeLpNormB p (fun x ↦
        ∑ j : Fin N,
          (((N : ℂ) * (r : ℂ))⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)))) •
            cubeNoiseOpC
              ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) f x)
      ≤ ∑ j : Fin N,
          cubeLpNormB p (fun x ↦
            (((N : ℂ) * (r : ℂ))⁻¹ *
              Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)))) •
              cubeNoiseOpC
                ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) f x) :=
        cubeLpNormB_sum_le hp Finset.univ _
    _ ≤ ∑ _j : Fin N, ((N : ℝ) * r)⁻¹ * (M * cubeLpNormB p f) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hsmul]
        have hnorm :
            ‖((N : ℂ) * (r : ℂ))⁻¹ *
              Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)))‖ =
            ((N : ℝ) * r)⁻¹ := by
          have hexp :
              ‖Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)))‖ = 1 := by
            have harg : -(2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) =
                ((-(2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
              push_cast
              ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp, mul_one, norm_inv, norm_mul, Complex.norm_natCast,
            Complex.norm_real, Real.norm_of_nonneg hr.le]
        rw [hnorm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have harg : 2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ) =
            Complex.I * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [harg]
        exact hM (2 * Real.pi * (j : ℝ) / (N : ℝ))
    _ = (M / r) * cubeLpNormB p f := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne', hr.ne']

end ComplexSemigroup

end PaperLib.Analysis.Normed.PisierProjectionFdn.CubeSemigroup
