module

public import PaperLib.Analysis.BooleanFunction.ComplexSpectral
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Banach-Space-Valued Harmonic Analysis and the Eskenazis–Ivanisvili Conjectures on the Hypercube

Vector-valued uniform expectations, $L^p(\Omega_\iota; E)$ Bochner norms, Walsh–Fourier inversion,
bounded Fourier degree, hypercube Laplacian $\Delta_E$, heat/reverse-heat group $e^{-t\Delta_E}$
($L^p$ contractivity, Banach Taylor bounds), Rademacher $K$-convexity, heat analyticity, and the
open Eskenazis–Ivanisvili conjectures with Hilbert-space validity, sharpness, and equivalence.

## Main declarations
- `cubeExpectB`, `norm_cubeExpectB_le`, `integral_uniformCubeMeasure_eq_cubeExpectB`.
- `cubeLpNormB`, `cubeLpNormB_mono`, `cubeLpNormB_add_le`, `cubeLpNormB_sum_le`,
  `cubeLpNormB_real_eq`, `cubeLpNormB_complex_eq`.
- `fourierCoeffB`, `fourier_inversion_B`, `eq_of_fourierCoeffB_eq`, `HasFourierDegreeLEB`,
  `hasFourierDegreeLEB_real_iff`, `hasFourierDegreeLEB_complex_iff`, `parseval_innerProductSpace`.
- `partialDiffB`, `cubeLaplacianB`, `fourierCoeffB_cubeLaplacianB`, `cubeLaplacianB_real_eq`,
  `cubeLaplacianB_eq_sum_partialDiffB`, `fourierCoeffB_iterate_cubeLaplacianB`.
- `cubeHeatOpB`, `fourierCoeffB_cubeHeatOpB`, `cubeHeatOpB_add`, `cubeHeatOpB_neg_cancel`,
  `cubeLaplacianB_cubeHeatOpB`, `cubeHeatOpB_complex_eq`, `cubeHeatOpB_eq_sum_noiseKernel`,
  `norm_cubeHeatOpB_le`, `cubeLpNormB_cubeHeatOpB_le`, `cubeHeatOpB_neg_eq_tsum`,
  `cubeLpNormB_cubeHeatOpB_neg_le`.
- `rademacherProjB`, `HasRademacherKConvexity`, `IsRademacherKConvex`,
  `innerProductSpace_hasRademacherKConvexity`, `hasRademacherKConvexity_complex`,
  `not_hasRademacherKConvexity_of_lt_one`.
- `HasCubeHeatAnalyticBound`, `innerProductSpace_hasCubeHeatAnalyticBound_two`,
  `not_hasCubeHeatAnalyticBound_of_neg`, `not_hasCubeHeatAnalyticBound_of_lt_exp_neg_one`.
- `HasCubeBernsteinMarkovBound`, `HasCubeHeatLowerBound`, `EskenazisIvanisviliConjecture1For`,
  `EskenazisIvanisviliConjecture2For`, `EskenazisIvanisviliConjecture1`,
  `EskenazisIvanisviliConjecture2`, `innerProductSpace_hasCubeBernsteinMarkovBound_two`,
  `innerProductSpace_hasCubeHeatLowerBound_two`, `not_hasCubeBernsteinMarkovBound_of_lt_one`,
  `not_hasCubeHeatLowerBound_of_lt_one`, `hasCubeHeatLowerBound_of_hasCubeBernsteinMarkovBound`,
  `eskenazisIvanisviliConjecture2For_of_conjecture1For`,
  `eskenazisIvanisviliConjecture2_of_conjecture1`,
  `hasCubeBernsteinMarkovBound_of_hasCubeHeatLowerBound`,
  `eskenazisIvanisviliConjecture1For_iff_conjecture2For`.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction
open Filter
open scoped BigOperators Topology BooleanFunction RealInnerProductSpace
open CommunicationComplexity (boolSign_false boolSign_true)
local notation "Ω[" ι "]" => (ι → Bool)

private lemma card_boolCube_eq_pow {ι : Type*} [Fintype ι] :
    Fintype.card Ω[ι] = 2 ^ Fintype.card ι := by
  classical exact (@Fintype.card_congr Ω[ι] (Finset ι) instFintypeBoolCube _
    (boolSupportOrderIso ι).toEquiv).trans Fintype.card_finset

private lemma fintype_card_eq_of_cube_equiv_B {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : Ω[ι'] ≃ Ω[ι]) : Fintype.card ι' = Fintype.card ι :=
  Nat.pow_right_injective (a := 2) (by norm_num) (by
    change 2 ^ Fintype.card ι' = 2 ^ Fintype.card ι
    rw [← card_boolCube_eq_pow, ← card_boolCube_eq_pow]; exact Fintype.card_congr e)

private lemma sum_subsets_walshChar_mul_B {ι : Type*} [Fintype ι] (x y : Ω[ι]) :
    (∑ S : Finset ι, walshChar S x * walshChar S y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical simp_rw [walshChar_def, ← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]; split_ifs with hxy
  · subst hxy; simp only [CommunicationComplexity.boolSign_mul_self]; norm_num
  · obtain ⟨i, hi⟩ : ∃ i : ι, x i ≠ y i := by by_contra! hall; exact hxy (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hxi : x i <;> cases hyi : y i <;>
      first | exact absurd (hxi.trans hyi.symm) hi | norm_num [boolSign_false, boolSign_true]

private def cubeDomEquiv {ι ι' : Type*} (e : ι' ≃ ι) : Ω[ι] ≃ Ω[ι'] :=
  ⟨fun x ↦ x ∘ e, fun y ↦ y ∘ e.symm, fun x ↦ funext fun i ↦ by simp,
    fun y ↦ funext fun j ↦ by simp⟩

/-! ### Vector-Valued Uniform Expectation, $L^p$ Norms, and Walsh–Fourier Expansion -/

section VectorExpectation
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Vector-valued uniform expectation $\mathbb{E}_x[f(x)] := 2^{-|\iota|} \sum_x f(x)$. -/
def cubeExpectB (f : Ω[ι] → E) : E := ((2 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ x : Ω[ι], f x

lemma cubeExpectB_def (f : Ω[ι] → E) :
    cubeExpectB f = ((2 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ x : Ω[ι], f x := rfl

@[simp] lemma cubeExpectB_const (v : E) : cubeExpectB (fun _ : Ω[ι] ↦ v) = v := by
  rw [cubeExpectB_def, Finset.sum_const, Finset.card_univ, card_boolCube_eq_pow,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ (by positivity), one_smul]

@[simp, grind =] lemma cubeExpectB_zero : cubeExpectB (0 : Ω[ι] → E) = 0 := cubeExpectB_const 0

lemma cubeExpectB_add (f g : Ω[ι] → E) :
    cubeExpectB (fun x ↦ f x + g x) = cubeExpectB f + cubeExpectB g := by
  simp_rw [cubeExpectB_def, Finset.sum_add_distrib, smul_add]

lemma cubeExpectB_sub (f g : Ω[ι] → E) :
    cubeExpectB (fun x ↦ f x - g x) = cubeExpectB f - cubeExpectB g := by
  simp_rw [cubeExpectB_def, Finset.sum_sub_distrib, smul_sub]

@[simp] lemma cubeExpectB_neg (f : Ω[ι] → E) : cubeExpectB (fun x ↦ -f x) = -cubeExpectB f := by
  simp_rw [cubeExpectB_def, Finset.sum_neg_distrib, smul_neg]

lemma cubeExpectB_smul (c : ℝ) (f : Ω[ι] → E) :
    cubeExpectB (fun x ↦ c • f x) = c • cubeExpectB f := by
  rw [cubeExpectB_def, cubeExpectB_def, ← Finset.smul_sum, smul_comm]

lemma cubeExpectB_sum {α : Type*} (s : Finset α) (f : α → Ω[ι] → E) :
    cubeExpectB (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, cubeExpectB (f a) := by
  simp_rw [cubeExpectB_def, ← Finset.smul_sum]; rw [Finset.sum_comm]

lemma cubeExpectB_comp_equiv {ι' : Type*} [Fintype ι'] (e : Ω[ι'] ≃ Ω[ι]) (f : Ω[ι] → E) :
    cubeExpectB (fun x : Ω[ι'] ↦ f (e x)) = cubeExpectB f := by
  rw [cubeExpectB_def, cubeExpectB_def, fintype_card_eq_of_cube_equiv_B e, e.sum_comp f]

lemma cubeExpectB_flipCoord [DecidableEq ι] (i : ι) (f : Ω[ι] → E) :
    cubeExpectB (fun x ↦ f (flipCoord i x)) = cubeExpectB f :=
  cubeExpectB_comp_equiv (flipCoordEquiv i) f

/-- Triangle inequality $\|\mathbb{E}[f]\|_E \le \mathbb{E}[\|f\|_E]$. -/
theorem norm_cubeExpectB_le (f : Ω[ι] → E) : ‖cubeExpectB f‖ ≤ cubeExpect (fun x ↦ ‖f x‖) := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [cubeExpectB_def, cubeExpect_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN,
    inv_mul_eq_div]; exact div_le_div_of_nonneg_right (norm_sum_le _ _) hN.le

/-- Bochner integral against `BooleanFunction.uniformCubeMeasure` equals `cubeExpectB`. -/
theorem integral_uniformCubeMeasure_eq_cubeExpectB [CompleteSpace E] (f : Ω[ι] → E) :
    ∫ x : Ω[ι], f x ∂uniformCubeMeasure ι = cubeExpectB f := by
  rw [integral_uniformCubeMeasure_eq_sum, cubeExpectB_def, inv_pow]
end VectorExpectation

section VectorLpNormGroup
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
/-- Uniform Bochner $L^p(\Omega_\iota; E)$ functional $(\mathbb{E}_x[\|f(x)\|_E^p])^{1/p}$. -/
def cubeLpNormB (p : ℝ) (f : Ω[ι] → E) : ℝ := cubeLpNorm p (fun x ↦ ‖f x‖)

lemma cubeLpNormB_def (p : ℝ) (f : Ω[ι] → E) : cubeLpNormB p f = cubeLpNorm p (fun x ↦ ‖f x‖) := rfl

lemma cubeLpNormB_eq_rpow_cubeExpect (p : ℝ) (f : Ω[ι] → E) :
    cubeLpNormB p f = (cubeExpect (fun x ↦ ‖f x‖ ^ p)) ^ (1 / p) := by
  simp only [cubeLpNormB_def, cubeLpNorm_def, abs_norm]

lemma cubeLpNormB_nonneg (p : ℝ) (f : Ω[ι] → E) : 0 ≤ cubeLpNormB p f := cubeLpNorm_nonneg p _

@[simp] lemma cubeLpNormB_zero {p : ℝ} (hp : 0 < p) : cubeLpNormB p (0 : Ω[ι] → E) = 0 := by
  rw [cubeLpNormB_def, show (fun x : Ω[ι] ↦ ‖(0 : Ω[ι] → E) x‖) = 0 from funext fun _ ↦ norm_zero]
  exact cubeLpNorm_zero hp

@[simp] lemma cubeLpNormB_const {p : ℝ} (hp : 0 < p) (v : E) :
    cubeLpNormB p (fun _ : Ω[ι] ↦ v) = ‖v‖ := by
  simpa [cubeLpNormB_def] using cubeLpNorm_const hp ‖v‖ (ι := ι)

@[simp] lemma cubeLpNormB_neg (p : ℝ) (f : Ω[ι] → E) :
    cubeLpNormB p (fun x ↦ -f x) = cubeLpNormB p f := by simp [cubeLpNormB_def]

lemma cubeLpNormB_rpow {p : ℝ} (hp : 0 < p) (f : Ω[ι] → E) :
    cubeLpNormB p f ^ p = cubeExpect (fun x ↦ ‖f x‖ ^ p) := by
  rw [cubeLpNormB_def, cubeLpNorm_rpow hp]; simp only [abs_norm]

@[simp, grind =] lemma cubeLpNormB_one (f : Ω[ι] → E) :
    cubeLpNormB 1 f = cubeExpect (fun x ↦ ‖f x‖) := by simp [cubeLpNormB_def]

lemma cubeLpNormB_two_sq (f : Ω[ι] → E) :
    cubeLpNormB 2 f ^ 2 = cubeExpect (fun x ↦ ‖f x‖ ^ 2) := by
  rw [cubeLpNormB_def, cubeLpNorm_two_sq]

@[simp] lemma cubeLpNormB_eq_zero_iff {p : ℝ} (hp : 0 < p) {f : Ω[ι] → E} :
    cubeLpNormB p f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cubeLpNormB_zero hp⟩
  have hpow : cubeExpect (fun x ↦ ‖f x‖ ^ p) = 0 := by
    rw [← cubeLpNormB_rpow hp, h, Real.zero_rpow hp.ne']
  rw [cubeExpect_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) p)] at hpow
  ext x; exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (f x)) hp.ne').mp (hpow x))

lemma cubeLpNormB_comp_equiv {ι' : Type*} [Fintype ι'] (e : Ω[ι'] ≃ Ω[ι]) (p : ℝ) (f : Ω[ι] → E) :
    cubeLpNormB p (fun x : Ω[ι'] ↦ f (e x)) = cubeLpNormB p f := by
  rw [cubeLpNormB_eq_rpow_cubeExpect, cubeLpNormB_eq_rpow_cubeExpect, cubeExpect_def,
    cubeExpect_def, fintype_card_eq_of_cube_equiv_B e, e.sum_comp (fun y ↦ ‖f y‖ ^ p)]

private lemma cubeLpNormB_comp_equivFin {p : ℝ} (f : Ω[ι] → E) :
    cubeLpNormB p (fun y : Ω[Fin (Fintype.card ι)] ↦ f (y ∘ Fintype.equivFin ι)) =
      cubeLpNormB p f :=
  cubeLpNormB_comp_equiv (cubeDomEquiv (Fintype.equivFin ι)) p f

/-- Monotonicity of vector-valued $L^p$ norms on the uniform Boolean hypercube ($0 < p \le q$). -/
theorem cubeLpNormB_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : Ω[ι] → E) :
    cubeLpNormB p f ≤ cubeLpNormB q f := cubeLpNorm_mono hp hpq (fun x ↦ ‖f x‖)

private lemma cubeLpNormB_le_cubeLpNorm_of_norm_le {p : ℝ} (hp : 0 < p) {f : Ω[ι] → E}
    {g : Ω[ι] → ℝ} (hfg : ∀ x, ‖f x‖ ≤ g x) : cubeLpNormB p f ≤ cubeLpNorm p g := by
  rw [cubeLpNormB_eq_rpow_cubeExpect, cubeLpNorm_def]
  refine Real.rpow_le_rpow (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (cubeExpect_mono fun x ↦ ?_) (by positivity)
  rw [abs_of_nonneg ((norm_nonneg (f x)).trans (hfg x))]
  exact Real.rpow_le_rpow (norm_nonneg (f x)) (hfg x) hp.le

/-- Minkowski triangle inequality for `BooleanFunction.cubeLpNormB` when $1 \le p$. -/
theorem cubeLpNormB_add_le {p : ℝ} (hp : 1 ≤ p) (f g : Ω[ι] → E) :
    cubeLpNormB p (f + g) ≤ cubeLpNormB p f + cubeLpNormB p g :=
  (cubeLpNormB_le_cubeLpNorm_of_norm_le (zero_lt_one.trans_le hp) fun x ↦ norm_add_le (f x) (g x))
    |>.trans (cubeLpNorm_add_le hp (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖))

/-- Finite-sum Minkowski inequality for `BooleanFunction.cubeLpNormB` when $1 \le p$. -/
theorem cubeLpNormB_sum_le {α : Type*} {p : ℝ} (hp : 1 ≤ p) (s : Finset α) (f : α → Ω[ι] → E) :
    cubeLpNormB p (fun x ↦ ∑ a ∈ s, f a x) ≤ ∑ a ∈ s, cubeLpNormB p (f a) := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (cubeLpNormB_zero (zero_lt_one.trans_le hp)).le
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ b ∈ insert a s, f b x) = f a + fun x ↦ ∑ b ∈ s, f b x from
      funext fun x ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cubeLpNormB_add_le hp (f a) _).trans (add_le_add le_rfl ih)
end VectorLpNormGroup

section VectorFourier
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma cubeLpNormB_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (f : Ω[ι] → E) :
    cubeLpNormB p (fun x ↦ c • f x) = |c| * cubeLpNormB p f := by
  simp_rw [cubeLpNormB_def, norm_smul, Real.norm_eq_abs]
  simpa only [abs_abs] using cubeLpNorm_smul hp |c| (fun x ↦ ‖f x‖)

lemma cubeLpNormB_walshChar_smul {p : ℝ} (hp : 0 < p) (S : Finset ι) (v : E) :
    cubeLpNormB p (fun x ↦ walshChar S x • v) = ‖v‖ := by
  have hnorm : (fun x : Ω[ι] ↦ ‖walshChar S x • v‖) = fun _ ↦ ‖v‖ :=
    funext fun x ↦ by rw [norm_smul, Real.norm_eq_abs, abs_walshChar, one_mul]
  rw [cubeLpNormB_def, hnorm, cubeLpNorm_const hp, abs_norm]

/-- Vector-valued Walsh–Fourier coefficient $\widehat{f}(S) := \mathbb{E}_x[\chi_S(x) f(x)]$. -/
def fourierCoeffB (f : Ω[ι] → E) (S : Finset ι) : E := cubeExpectB (fun x ↦ walshChar S x • f x)

lemma fourierCoeffB_def (f : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB f S = cubeExpectB (fun x ↦ walshChar S x • f x) := rfl

@[simp, grind =] lemma fourierCoeffB_zero (S : Finset ι) :
    fourierCoeffB (0 : Ω[ι] → E) S = 0 := by simp [fourierCoeffB_def]

lemma fourierCoeffB_const (v : E) (S : Finset ι) :
    fourierCoeffB (fun _ : Ω[ι] ↦ v) S = if S.Nonempty then 0 else v := by
  rw [fourierCoeffB_def, cubeExpectB_def, ← Finset.sum_smul, smul_smul]
  have hS : ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : Ω[ι], walshChar S x = cubeExpect (walshChar S) :=
    by rw [cubeExpect_def, div_eq_inv_mul]
  rw [hS, cubeExpect_walshChar]; split_ifs <;> simp

lemma fourierCoeffB_add (f g : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (fun x ↦ f x + g x) S = fourierCoeffB f S + fourierCoeffB g S := by
  simp_rw [fourierCoeffB_def, smul_add, cubeExpectB_add]

lemma fourierCoeffB_sub (f g : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (fun x ↦ f x - g x) S = fourierCoeffB f S - fourierCoeffB g S := by
  simp_rw [fourierCoeffB_def, smul_sub, cubeExpectB_sub]

@[simp] lemma fourierCoeffB_neg (f : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (fun x ↦ -f x) S = -fourierCoeffB f S := by
  simp only [fourierCoeffB_def, smul_neg, cubeExpectB_neg]

lemma fourierCoeffB_smul (c : ℝ) (f : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (fun x ↦ c • f x) S = c • fourierCoeffB f S := by
  simp_rw [fourierCoeffB_def, smul_comm (walshChar S _) c _, cubeExpectB_smul]

lemma fourierCoeffB_sum {α : Type*} (s : Finset α) (f : α → Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (fun x ↦ ∑ a ∈ s, f a x) S = ∑ a ∈ s, fourierCoeffB (f a) S := by
  simp_rw [fourierCoeffB_def, Finset.smul_sum, cubeExpectB_sum]

@[simp, grind =] lemma fourierCoeffB_empty (f : Ω[ι] → E) :
    fourierCoeffB f ∅ = cubeExpectB f := by simp [fourierCoeffB_def]

lemma fourierCoeffB_walshChar_smul [DecidableEq ι] (S T : Finset ι) (v : E) :
    fourierCoeffB (fun x ↦ walshChar S x • v) T = if S = T then v else 0 := by
  rw [fourierCoeffB_def, cubeExpectB_def]; simp_rw [smul_smul, ← Finset.sum_smul]
  have hsum := cubeInner_walshChar T S
  rw [cubeInner_def, cubeExpect_def, div_eq_iff (by positivity)] at hsum
  rw [hsum, smul_smul]; by_cases hST : S = T
  · subst hST; simp
  · simp [hST, Ne.symm hST]

lemma fourierCoeffB_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (f : Ω[ι'] → E)
    (S : Finset ι) :
    fourierCoeffB (fun x : Ω[ι] ↦ f (x ∘ e)) S = fourierCoeffB f (S.map e.symm.toEmbedding) := by
  have hwalsh : ∀ x : Ω[ι], walshChar S x =
      walshChar (S.map e.symm.toEmbedding) (cubeDomEquiv e x) := fun x ↦ by
    rw [walshChar_def, walshChar_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [cubeDomEquiv]
  rw [fourierCoeffB_def, fourierCoeffB_def]; simp_rw [hwalsh]
  exact cubeExpectB_comp_equiv (cubeDomEquiv e)
    (fun y ↦ walshChar (S.map e.symm.toEmbedding) y • f y)

private lemma fourierCoeffB_comp_flipCoord [DecidableEq ι] (i : ι) (f : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (fun x ↦ f (flipCoord i x)) S =
      if i ∈ S then -fourierCoeffB f S else fourierCoeffB f S := by
  rw [fourierCoeffB_def, ← cubeExpectB_flipCoord i]
  simp only [flipCoord_flipCoord, walshChar_flipCoord]
  split_ifs; · simp_rw [neg_smul, cubeExpectB_neg, ← fourierCoeffB_def]
  · rfl

/-- **Vector-valued Walsh–Fourier inversion**:
$f(x) = \sum_{S \subseteq \iota} \chi_S(x) \cdot \widehat{f}(S)$. -/
theorem fourier_inversion_B (f : Ω[ι] → E) (x : Ω[ι]) :
    f x = ∑ S : Finset ι, walshChar S x • fourierCoeffB f S := by
  simp_rw [fourierCoeffB_def, cubeExpectB_def, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hterm : ∀ y : Ω[ι],
      (∑ S : Finset ι, (walshChar S x * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * walshChar S y)) • f y) =
        (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ S : Finset ι, walshChar S x * walshChar S y) • f y :=
    fun y ↦ by
      rw [← Finset.sum_smul, Finset.mul_sum]
      exact congr_arg (· • f y) (Finset.sum_congr rfl fun S _ ↦ by ring)
  simp_rw [hterm, sum_subsets_walshChar_mul_B]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [Ne.symm hyx])
    (fun hx ↦ absurd (Finset.mem_univ x) hx)]; simp

/-- Uniqueness of vector-valued functions with identical Walsh–Fourier coefficients. -/
theorem eq_of_fourierCoeffB_eq {f g : Ω[ι] → E}
    (h : ∀ S : Finset ι, fourierCoeffB f S = fourierCoeffB g S) : f = g := by
  ext x; rw [fourier_inversion_B f x, fourier_inversion_B g x]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [h S]

private lemma fourierCoeffB_sum_walshChar_smul (w : Finset ι → E) (S : Finset ι) :
    fourierCoeffB (fun x : Ω[ι] ↦ ∑ T : Finset ι, walshChar T x • w T) S = w S := by
  classical rw [fourierCoeffB_sum]; simp_rw [fourierCoeffB_walshChar_smul]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
    (fun hm ↦ absurd (Finset.mem_univ S) hm)]; simp

/-- Predicate asserting that $f : \Omega_\iota \to E$ has Walsh–Fourier degree at most $d$. -/
def HasFourierDegreeLEB (d : ℕ) (f : Ω[ι] → E) : Prop :=
  ∀ S : Finset ι, d < S.card → fourierCoeffB f S = 0

lemma hasFourierDegreeLEB_def (d : ℕ) (f : Ω[ι] → E) :
    HasFourierDegreeLEB d f = (∀ S : Finset ι, d < S.card → fourierCoeffB f S = 0) := rfl

@[simp, grind =] lemma hasFourierDegreeLEB_iff {d : ℕ} {f : Ω[ι] → E} :
    HasFourierDegreeLEB d f ↔ ∀ S : Finset ι, d < S.card → fourierCoeffB f S = 0 := Iff.rfl

lemma HasFourierDegreeLEB.mono {d₁ d₂ : ℕ} {f : Ω[ι] → E} (hf : HasFourierDegreeLEB d₁ f)
    (hd : d₁ ≤ d₂) : HasFourierDegreeLEB d₂ f := fun S hS ↦ hf S (hd.trans_lt hS)

lemma hasFourierDegreeLEB_zero (d : ℕ) : HasFourierDegreeLEB d (0 : Ω[ι] → E) :=
  fun S _ ↦ fourierCoeffB_zero S

lemma hasFourierDegreeLEB_const (d : ℕ) (v : E) : HasFourierDegreeLEB d (fun _ : Ω[ι] ↦ v) :=
  fun S hS ↦ by simp [fourierCoeffB_const, Finset.card_pos.mp ((Nat.zero_le d).trans_lt hS)]

lemma HasFourierDegreeLEB.add {d : ℕ} {f g : Ω[ι] → E} (hf : HasFourierDegreeLEB d f)
    (hg : HasFourierDegreeLEB d g) : HasFourierDegreeLEB d (fun x ↦ f x + g x) :=
  fun S hS ↦ by rw [fourierCoeffB_add, hf S hS, hg S hS, add_zero]

lemma HasFourierDegreeLEB.sub {d : ℕ} {f g : Ω[ι] → E} (hf : HasFourierDegreeLEB d f)
    (hg : HasFourierDegreeLEB d g) : HasFourierDegreeLEB d (fun x ↦ f x - g x) :=
  fun S hS ↦ by rw [fourierCoeffB_sub, hf S hS, hg S hS, sub_zero]

lemma HasFourierDegreeLEB.neg {d : ℕ} {f : Ω[ι] → E} (hf : HasFourierDegreeLEB d f) :
    HasFourierDegreeLEB d (fun x ↦ -f x) := fun S hS ↦ by rw [fourierCoeffB_neg, hf S hS, neg_zero]

lemma HasFourierDegreeLEB.smul {d : ℕ} (c : ℝ) {f : Ω[ι] → E} (hf : HasFourierDegreeLEB d f) :
    HasFourierDegreeLEB d (fun x ↦ c • f x) :=
  fun S hS ↦ by rw [fourierCoeffB_smul, hf S hS, smul_zero]

lemma hasFourierDegreeLEB_walshChar_smul {d : ℕ} {S : Finset ι} (hS : S.card ≤ d) (v : E) :
    HasFourierDegreeLEB d (fun x ↦ walshChar S x • v) := fun T hT ↦ by
  classical rw [fourierCoeffB_walshChar_smul]
  simp [show S ≠ T from fun h ↦ not_lt_of_ge hS (h ▸ hT)]

lemma HasFourierDegreeLEB.comp_equiv {ι' : Type*} [Fintype ι'] {d : ℕ} {f : Ω[ι] → E}
    (hf : HasFourierDegreeLEB d f) (e : ι ≃ ι') :
    HasFourierDegreeLEB d (fun x : Ω[ι'] ↦ f (x ∘ e)) := fun S hS ↦ by
  rw [fourierCoeffB_comp_equiv]; exact hf (S.map e.symm.toEmbedding) (by simpa using hS)
end VectorFourier

section VectorFourierBridges
variable {ι : Type*} [Fintype ι]
@[simp] lemma cubeExpectB_real_eq (f : Ω[ι] → ℝ) : cubeExpectB f = cubeExpect f := by
  rw [cubeExpectB_def, cubeExpect_def, smul_eq_mul, inv_mul_eq_div]

@[simp] lemma cubeExpectB_complex_eq (f : Ω[ι] → ℂ) : cubeExpectB f = cubeExpectC f := by
  rw [cubeExpectB_def, cubeExpectC_def, Complex.real_smul, div_eq_inv_mul]; push_cast; rfl

/-- Real specialization: `cubeLpNormB` on $E = \mathbb{R}$ equals `cubeLpNorm`. -/
@[simp] theorem cubeLpNormB_real_eq (p : ℝ) (f : Ω[ι] → ℝ) : cubeLpNormB p f = cubeLpNorm p f := by
  simp only [cubeLpNormB_def, cubeLpNorm_def, Real.norm_eq_abs, abs_abs]

/-- Complex specialization: `cubeLpNormB` on $E = \mathbb{C}$ equals `cubeLpNormC`. -/
@[simp] theorem cubeLpNormB_complex_eq (p : ℝ) (f : Ω[ι] → ℂ) :
    cubeLpNormB p f = cubeLpNormC p f := (cubeLpNormC_eq_cubeLpNorm_norm p f).symm

@[simp] lemma fourierCoeffB_real_eq (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeffB f S = fourierCoeff f S := by
  rw [fourierCoeffB_def, cubeExpectB_real_eq, fourierCoeff_def, cubeInner_def]
  simp only [smul_eq_mul, mul_comm]

@[simp] lemma fourierCoeffB_complex_eq (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffB f S = fourierCoeffC f S := by
  rw [fourierCoeffB_def, cubeExpectB_complex_eq, fourierCoeffC_def]
  congr 1; ext x; rw [Complex.real_smul, mul_comm]

/-- Real specialization: `HasFourierDegreeLEB` on $E = \mathbb{R}$ equals `HasFourierDegreeLE`. -/
theorem hasFourierDegreeLEB_real_iff {d : ℕ} {f : Ω[ι] → ℝ} :
    HasFourierDegreeLEB d f ↔ HasFourierDegreeLE d f := by simp

/-- Complex specialization: `HasFourierDegreeLEB` on $\mathbb{C}$ equals `HasFourierDegreeLEC`. -/
theorem hasFourierDegreeLEB_complex_iff {d : ℕ} {f : Ω[ι] → ℂ} :
    HasFourierDegreeLEB d f ↔ HasFourierDegreeLEC d f := by simp

private lemma plancherel_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f g : Ω[ι] → H) :
    cubeExpect (fun x ↦ ⟪f x, g x⟫) = ∑ S : Finset ι, ⟪fourierCoeffB f S, fourierCoeffB g S⟫ := by
  conv_lhs => arg 1; ext x; rw [fourier_inversion_B f x, sum_inner]
  rw [cubeExpect_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hinner : ∀ x : Ω[ι], ⟪walshChar S x • fourierCoeffB f S, g x⟫ =
      ⟪fourierCoeffB f S, walshChar S x • g x⟫ := fun x ↦ by
    rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [hinner, cubeExpect_def]
  rw [fourierCoeffB_def (f := g), cubeExpectB_def, real_inner_smul_right, inner_sum, inv_mul_eq_div]

/-- **Hilbert-space Parseval identity**:
$\|f\|_{L^2(\Omega_\iota; H)}^2 = \sum_{S \subseteq \iota} \|\widehat{f}(S)\|_H^2$. -/
theorem parseval_innerProductSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : Ω[ι] → H) : cubeLpNormB 2 f ^ 2 = ∑ S : Finset ι, ‖fourierCoeffB f S‖ ^ 2 := by
  rw [cubeLpNormB_two_sq]
  simpa only [real_inner_self_eq_norm_sq] using plancherel_innerProductSpace f f
end VectorFourierBridges

/-! ### Vector-Valued Hypercube Laplacian $\Delta_E$ and Heat Semigroup $e^{-t\Delta_E}$ -/

section PartialDiffB
variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Directional partial difference $\partial_i f(x) := \frac{1}{2}(f(x) - f(x^{\oplus i}))$. -/
def partialDiffB (i : ι) (f : Ω[ι] → E) (x : Ω[ι]) : E := by
  classical exact (2 : ℝ)⁻¹ • (f x - f (flipCoord i x))

lemma partialDiffB_def (i : ι) (f : Ω[ι] → E) (x : Ω[ι]) :
    partialDiffB i f x = by classical exact (2 : ℝ)⁻¹ • (f x - f (flipCoord i x)) := rfl

private lemma flipCoord_congr_dec {ι : Type*} [DecidableEq ι] (i : ι) (x : Ω[ι]) :
    (@flipCoord ι (Classical.decEq ι) i x) = flipCoord i x := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [flipCoord_def, *]

@[simp, grind =] lemma partialDiffB_apply [DecidableEq ι] (i : ι) (f : Ω[ι] → E) (x : Ω[ι]) :
    partialDiffB i f x = (2 : ℝ)⁻¹ • (f x - f (flipCoord i x)) := by
  rw [partialDiffB_def, flipCoord_congr_dec]
end PartialDiffB

section CubeLaplacianB
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma fourierCoeffB_partialDiffB [DecidableEq ι] (i : ι) (f : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (partialDiffB i f) S = if i ∈ S then fourierCoeffB f S else 0 := by
  change fourierCoeffB (fun x ↦ partialDiffB i f x) S = _; simp_rw [partialDiffB_apply]
  rw [fourierCoeffB_smul, fourierCoeffB_sub, fourierCoeffB_comp_flipCoord]
  split_ifs; · rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  · rw [sub_self, smul_zero]

/-- Vector-valued normalized hypercube Laplacian $\Delta_E$. -/
def cubeLaplacianB (f : Ω[ι] → E) (x : Ω[ι]) : E :=
  ∑ S : Finset ι, (S.card : ℝ) • walshChar S x • fourierCoeffB f S

lemma cubeLaplacianB_def (f : Ω[ι] → E) (x : Ω[ι]) :
    cubeLaplacianB f x = ∑ S : Finset ι, (S.card : ℝ) • walshChar S x • fourierCoeffB f S := rfl

/-- Spectral multiplier identity $\widehat{\Delta_E f}(S) = |S| \cdot \widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeffB_cubeLaplacianB (f : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (cubeLaplacianB f) S = (S.card : ℝ) • fourierCoeffB f S := by
  have h : cubeLaplacianB f =
      fun x ↦ ∑ T : Finset ι, walshChar T x • ((T.card : ℝ) • fourierCoeffB f T) :=
    funext fun x ↦ Finset.sum_congr rfl fun T _ ↦ smul_comm _ _ _
  rw [h, fourierCoeffB_sum_walshChar_smul]

@[simp, grind =] lemma cubeLaplacianB_zero : cubeLaplacianB (0 : Ω[ι] → E) = 0 := by
  ext x; simp [cubeLaplacianB_def]

@[simp] lemma cubeLaplacianB_const (v : E) : cubeLaplacianB (fun _ : Ω[ι] ↦ v) = 0 :=
  eq_of_fourierCoeffB_eq fun S ↦ by
    rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_zero, fourierCoeffB_const]
    split_ifs with hS; · simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero, zero_smul]

lemma cubeLaplacianB_add (f g : Ω[ι] → E) :
    cubeLaplacianB (f + g) = cubeLaplacianB f + cubeLaplacianB g :=
  eq_of_fourierCoeffB_eq fun S ↦ by
    change fourierCoeffB (cubeLaplacianB (fun x ↦ f x + g x)) S =
      fourierCoeffB (fun x ↦ cubeLaplacianB f x + cubeLaplacianB g x) S
    rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_add, fourierCoeffB_add,
      fourierCoeffB_cubeLaplacianB, fourierCoeffB_cubeLaplacianB, smul_add]

lemma cubeLaplacianB_sub (f g : Ω[ι] → E) :
    cubeLaplacianB (f - g) = cubeLaplacianB f - cubeLaplacianB g :=
  eq_of_fourierCoeffB_eq fun S ↦ by
    change fourierCoeffB (cubeLaplacianB (fun x ↦ f x - g x)) S =
      fourierCoeffB (fun x ↦ cubeLaplacianB f x - cubeLaplacianB g x) S
    rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_sub, fourierCoeffB_sub,
      fourierCoeffB_cubeLaplacianB, fourierCoeffB_cubeLaplacianB, smul_sub]

@[simp] lemma cubeLaplacianB_neg (f : Ω[ι] → E) : cubeLaplacianB (-f) = -cubeLaplacianB f :=
  eq_of_fourierCoeffB_eq fun S ↦ by
    change fourierCoeffB (cubeLaplacianB (fun x ↦ -f x)) S =
      fourierCoeffB (fun x ↦ -cubeLaplacianB f x) S
    rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_neg, fourierCoeffB_neg,
      fourierCoeffB_cubeLaplacianB, smul_neg]

lemma cubeLaplacianB_smul (c : ℝ) (f : Ω[ι] → E) :
    cubeLaplacianB (fun x ↦ c • f x) = fun x ↦ c • cubeLaplacianB f x :=
  eq_of_fourierCoeffB_eq fun S ↦ by
    rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_smul, fourierCoeffB_smul,
      fourierCoeffB_cubeLaplacianB, smul_comm]

lemma cubeLaplacianB_sum {α : Type*} (s : Finset α) (f : α → Ω[ι] → E) :
    cubeLaplacianB (fun x ↦ ∑ a ∈ s, f a x) = fun x ↦ ∑ a ∈ s, cubeLaplacianB (f a) x :=
  eq_of_fourierCoeffB_eq fun S ↦ by simp [fourierCoeffB_sum, Finset.smul_sum]

@[simp] lemma cubeLaplacianB_walshChar_smul (S : Finset ι) (v : E) :
    cubeLaplacianB (fun x ↦ walshChar S x • v) = fun x ↦ (S.card : ℝ) • walshChar S x • v := by
  classical
  refine eq_of_fourierCoeffB_eq fun T ↦ ?_
  rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_smul, fourierCoeffB_walshChar_smul]
  split_ifs with hST <;> [subst hST; skip] <;> simp [*]

/-- **Coordinate representation** $\Delta_E f(x) = \sum_{i \in \iota} \partial_i f(x)$. -/
theorem cubeLaplacianB_eq_sum_partialDiffB (f : Ω[ι] → E) (x : Ω[ι]) :
    cubeLaplacianB f x = ∑ i : ι, partialDiffB i f x := by
  classical
  refine congr_fun (eq_of_fourierCoeffB_eq (g := fun y ↦ ∑ i : ι, partialDiffB i f y) fun S ↦ ?_) x
  rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_sum]; simp_rw [fourierCoeffB_partialDiffB]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Nat.cast_smul_eq_nsmul]

lemma cubeLaplacianB_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (f : Ω[ι'] → E) (x : Ω[ι]) :
    cubeLaplacianB (fun y : Ω[ι] ↦ f (y ∘ e)) x = cubeLaplacianB f (x ∘ e) :=
  congr_fun (eq_of_fourierCoeffB_eq (g := fun y ↦ cubeLaplacianB f (y ∘ e)) fun S ↦ by
    rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_comp_equiv, fourierCoeffB_comp_equiv,
      fourierCoeffB_cubeLaplacianB, Finset.card_map]) x

/-- Spectral formula for iterates: $\widehat{\Delta_E^k f}(S) = |S|^k \cdot \widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeffB_iterate_cubeLaplacianB (k : ℕ) (f : Ω[ι] → E)
    (S : Finset ι) :
    fourierCoeffB (cubeLaplacianB^[k] f) S = ((S.card : ℝ) ^ k) • fourierCoeffB f S := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fourierCoeffB_cubeLaplacianB, ih, smul_smul, pow_succ']

lemma HasFourierDegreeLEB.cubeLaplacianB {d : ℕ} {f : Ω[ι] → E} (hf : HasFourierDegreeLEB d f) :
    HasFourierDegreeLEB d (BooleanFunction.cubeLaplacianB f) :=
  fun S hS ↦ by rw [fourierCoeffB_cubeLaplacianB, hf S hS, smul_zero]

lemma HasFourierDegreeLEB.iterate_cubeLaplacianB {d : ℕ} {f : Ω[ι] → E}
    (hf : HasFourierDegreeLEB d f) (k : ℕ) :
    HasFourierDegreeLEB d (BooleanFunction.cubeLaplacianB^[k] f) :=
  fun S hS ↦ by rw [fourierCoeffB_iterate_cubeLaplacianB, hf S hS, smul_zero]
end CubeLaplacianB

section CubeHeatOpB
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Vector-valued hypercube heat/reverse-heat operator $e^{-t\Delta_E}$ ($t \in \mathbb{R}$). -/
def cubeHeatOpB (t : ℝ) (f : Ω[ι] → E) (x : Ω[ι]) : E :=
  ∑ S : Finset ι, Real.exp (-t * (S.card : ℝ)) • walshChar S x • fourierCoeffB f S

lemma cubeHeatOpB_def (t : ℝ) (f : Ω[ι] → E) (x : Ω[ι]) : cubeHeatOpB t f x =
    ∑ S : Finset ι, Real.exp (-t * (S.card : ℝ)) • walshChar S x • fourierCoeffB f S := rfl

/-- Spectral multiplier formula $\widehat{e^{-t\Delta_E} f}(S) = e^{-t|S|} \cdot \widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeffB_cubeHeatOpB (t : ℝ) (f : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (cubeHeatOpB t f) S = Real.exp (-t * (S.card : ℝ)) • fourierCoeffB f S := by
  have h : cubeHeatOpB t f =
      fun x ↦ ∑ T : Finset ι, walshChar T x • (Real.exp (-t * (T.card : ℝ)) • fourierCoeffB f T) :=
    funext fun x ↦ Finset.sum_congr rfl fun T _ ↦ smul_comm _ _ _
  rw [h, fourierCoeffB_sum_walshChar_smul]

@[simp] lemma cubeHeatOpB_walshChar_smul (t : ℝ) (S : Finset ι) (v : E) :
    cubeHeatOpB t (fun x ↦ walshChar S x • v) =
      fun x ↦ Real.exp (-t * (S.card : ℝ)) • walshChar S x • v := by
  classical
  refine eq_of_fourierCoeffB_eq fun T ↦ ?_
  rw [fourierCoeffB_cubeHeatOpB, fourierCoeffB_smul, fourierCoeffB_walshChar_smul]
  split_ifs with hST <;> [subst hST; skip] <;> simp [*]

@[simp, grind =] lemma cubeHeatOpB_zero (f : Ω[ι] → E) : cubeHeatOpB 0 f = f :=
  eq_of_fourierCoeffB_eq fun S ↦ by simp

/-- **One-parameter group law** $e^{-(t + s)\Delta_E} f = e^{-t\Delta_E}(e^{-s\Delta_E} f)$. -/
theorem cubeHeatOpB_add (t s : ℝ) (f : Ω[ι] → E) :
    cubeHeatOpB (t + s) f = cubeHeatOpB t (cubeHeatOpB s f) :=
  eq_of_fourierCoeffB_eq fun S ↦ by
    rw [fourierCoeffB_cubeHeatOpB, fourierCoeffB_cubeHeatOpB, fourierCoeffB_cubeHeatOpB,
      smul_smul, ← Real.exp_add]; congr 2; ring

/-- Exact left inverse law $e^{t\Delta_E}(e^{-t\Delta_E} f) = f$ for all $t \in \mathbb{R}$. -/
@[simp, grind =] theorem cubeHeatOpB_neg_cancel (t : ℝ) (f : Ω[ι] → E) :
    cubeHeatOpB (-t) (cubeHeatOpB t f) = f := by
  rw [← cubeHeatOpB_add, neg_add_cancel, cubeHeatOpB_zero]

@[simp, grind =] lemma cubeHeatOpB_cancel_neg (t : ℝ) (f : Ω[ι] → E) :
    cubeHeatOpB t (cubeHeatOpB (-t) f) = f := by
  rw [← cubeHeatOpB_add, add_neg_cancel, cubeHeatOpB_zero]

/-- Commutation $\Delta_E(e^{-t\Delta_E} f) = e^{-t\Delta_E}(\Delta_E f)$. -/
theorem cubeLaplacianB_cubeHeatOpB (t : ℝ) (f : Ω[ι] → E) :
    cubeLaplacianB (cubeHeatOpB t f) = cubeHeatOpB t (cubeLaplacianB f) :=
  eq_of_fourierCoeffB_eq fun S ↦ by
    rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_cubeHeatOpB, fourierCoeffB_cubeHeatOpB,
      fourierCoeffB_cubeLaplacianB, smul_comm]

lemma cubeHeatOpB_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (t : ℝ) (f : Ω[ι'] → E)
    (x : Ω[ι]) : cubeHeatOpB t (fun y : Ω[ι] ↦ f (y ∘ e)) x = cubeHeatOpB t f (x ∘ e) :=
  congr_fun (eq_of_fourierCoeffB_eq (g := fun y ↦ cubeHeatOpB t f (y ∘ e)) fun S ↦ by
    rw [fourierCoeffB_cubeHeatOpB, fourierCoeffB_comp_equiv, fourierCoeffB_comp_equiv,
      fourierCoeffB_cubeHeatOpB, Finset.card_map]) x

lemma HasFourierDegreeLEB.cubeHeatOpB {d : ℕ} {f : Ω[ι] → E} (hf : HasFourierDegreeLEB d f)
    (t : ℝ) : HasFourierDegreeLEB d (BooleanFunction.cubeHeatOpB t f) :=
  fun S hS ↦ by rw [fourierCoeffB_cubeHeatOpB, hf S hS, smul_zero]

/-- **Product-kernel representation** $e^{-t\Delta_E} f(x) = \sum_y K_{e^{-t}}(x, y) f(y)$. -/
theorem cubeHeatOpB_eq_sum_noiseKernel (t : ℝ) (f : Ω[ι] → E) (x : Ω[ι]) :
    cubeHeatOpB t f x = ∑ y : Ω[ι], noiseKernel (Real.exp (-t)) x y • f y := by
  have hexp : ∀ y : Ω[ι], noiseKernel (Real.exp (-t)) x y • f y =
      ∑ S : Finset ι, (Real.exp (-t * (S.card : ℝ)) * walshChar S x *
        (((2 : ℝ) ^ Fintype.card ι)⁻¹ * walshChar S y)) • f y := fun y ↦ by
    rw [noiseKernel_eq_sum_walshChar, div_eq_mul_inv, Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun S _ ↦ by
      congr 1; rw [← Real.exp_nat_mul, mul_comm (S.card : ℝ) (-t)]; ring
  simp_rw [hexp]; rw [Finset.sum_comm, cubeHeatOpB_def]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp_rw [fourierCoeffB_def, cubeExpectB_def, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun y _ ↦ by congr 1; ring

/-- Pointwise norm domination $\|e^{-t\Delta_E} f(x)\|_E \le T_{e^{-t}}(\|f\|_E)(x)$ ($0 \le t$). -/
theorem norm_cubeHeatOpB_le {t : ℝ} (ht : 0 ≤ t) (f : Ω[ι] → E) (x : Ω[ι]) :
    ‖cubeHeatOpB t f x‖ ≤ noiseOp (Real.exp (-t)) (fun y ↦ ‖f y‖) x := by
  have hρ : |Real.exp (-t)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
  rw [cubeHeatOpB_eq_sum_noiseKernel, noiseOp_eq_sum_noiseKernel]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (noiseKernel_nonneg hρ x y)]

/-- **$L^p$ contractivity of the vector-valued heat semigroup** ($1 \le p$, $0 \le t$). -/
theorem cubeLpNormB_cubeHeatOpB_le {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (f : Ω[ι] → E) :
    cubeLpNormB p (cubeHeatOpB t f) ≤ cubeLpNormB p f := by
  have hρ : |Real.exp (-t)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
  exact (cubeLpNormB_le_cubeLpNorm_of_norm_le (zero_lt_one.trans_le hp)
    (norm_cubeHeatOpB_le ht f)).trans (cubeLpNorm_noiseOp_le hp hρ (fun y ↦ ‖f y‖))

private lemma tendsto_sum_finset_real {α : Type*} (s : Finset α) {u : α → ℕ → ℝ} {l : α → ℝ}
    (h : ∀ a ∈ s, Tendsto (u a) atTop (𝓝 (l a))) :
    Tendsto (fun N ↦ ∑ a ∈ s, u a N) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma hasSum_pow_div_factorial_smul_iterate_cubeLaplacianB (t : ℝ) (f : Ω[ι] → E)
    (x : Ω[ι]) : HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) • (cubeLaplacianB^[k] f x))
      (cubeHeatOpB (-t) f x) := by
  have hfun : (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) • (cubeLaplacianB^[k] f x)) =
      fun k ↦ ∑ S : Finset ι, ((t * (S.card : ℝ)) ^ k / (k.factorial : ℝ)) •
        (walshChar S x • fourierCoeffB f S) := funext fun k ↦ by
    rw [fourier_inversion_B (cubeLaplacianB^[k] f) x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [fourierCoeffB_iterate_cubeLaplacianB, smul_comm (walshChar S x), smul_smul, mul_pow]
    congr 1; ring
  rw [hfun, cubeHeatOpB_def]; refine hasSum_sum fun S _ ↦ ?_; rw [neg_neg, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (t * (S.card : ℝ))).smul_const
    (walshChar S x • fourierCoeffB f S)

/-- Summability of $\sum_{k=0}^\infty \frac{t^k}{k!}\,\Delta_E^k f(x)$ on any real normed space
$E$. -/
theorem summable_pow_div_factorial_smul_iterate_cubeLaplacianB (t : ℝ)
    (f : Ω[ι] → E) (x : Ω[ι]) :
    Summable (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) • (cubeLaplacianB^[k] f x)) :=
  (hasSum_pow_div_factorial_smul_iterate_cubeLaplacianB t f x).summable

/-- **Vector-valued Taylor series** $e^{t\Delta_E} f(x) = \sum_k \frac{t^k}{k!}\Delta_E^k f(x)$. -/
theorem cubeHeatOpB_neg_eq_tsum (t : ℝ) (f : Ω[ι] → E) (x : Ω[ι]) :
    cubeHeatOpB (-t) f x = ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) • (cubeLaplacianB^[k] f x) :=
  (hasSum_pow_div_factorial_smul_iterate_cubeLaplacianB t f x).tsum_eq.symm

/-- **Vector-valued $L^p$ Taylor series norm bound** ($1 \le p$, $0 \le t, M, B$). -/
theorem cubeLpNormB_cubeHeatOpB_neg_le {p t M B : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t)
    (hM : 0 ≤ M) (hB : 0 ≤ B) {f : Ω[ι] → E}
    (hiter : ∀ k : ℕ, cubeLpNormB p (cubeLaplacianB^[k] f) ≤ M ^ k * B) :
    cubeLpNormB p (cubeHeatOpB (-t) f) ≤ Real.exp (M * t) * B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let s : ℕ → Ω[ι] → E := fun N x ↦
    ∑ k ∈ Finset.range N, (t ^ k / (k.factorial : ℝ)) • (cubeLaplacianB^[k] f x)
  have hs_le : ∀ N : ℕ, cubeLpNormB p (s N) ≤ Real.exp (M * t) * B := fun N ↦ by
    refine (cubeLpNormB_sum_le hp (Finset.range N) _).trans
      ((Finset.sum_le_sum fun k _ ↦ ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (mul_nonneg hM ht) N) hB)))
    have htk : 0 ≤ t ^ k / (k.factorial : ℝ) := by positivity
    rw [cubeLpNormB_smul hp0, abs_of_nonneg htk]
    exact (mul_le_mul_of_nonneg_left (hiter k) htk).trans_eq (by rw [mul_pow]; ring)
  have hconv_exp : Tendsto (fun N : ℕ ↦ cubeExpect (fun x ↦ ‖s N x‖ ^ p))
      atTop (𝓝 (cubeExpect (fun x ↦ ‖cubeHeatOpB (-t) f x‖ ^ p))) := by
    simp_rw [cubeExpect_def]
    exact (tendsto_sum_finset_real Finset.univ fun x _ ↦
      (hasSum_pow_div_factorial_smul_iterate_cubeLaplacianB t f x).tendsto_sum_nat.norm
        |>.rpow_const (Or.inr hp0.le)).div_const _
  have hconv_norm : Tendsto (fun N : ℕ ↦ cubeLpNormB p (s N))
      atTop (𝓝 (cubeLpNormB p (cubeHeatOpB (-t) f))) := by
    simp_rw [cubeLpNormB_eq_rpow_cubeExpect]; exact hconv_exp.rpow_const (Or.inr (by positivity))
  exact le_of_tendsto_of_tendsto hconv_norm tendsto_const_nhds (Eventually.of_forall hs_le)
end CubeHeatOpB

section OperatorBridges
variable {ι : Type*} [Fintype ι]
/-- Real specialization: `cubeLaplacianB` on $E = \mathbb{R}$ equals `cubeLaplacian`. -/
@[simp] theorem cubeLaplacianB_real_eq (f : Ω[ι] → ℝ) : cubeLaplacianB f = cubeLaplacian f := by
  ext x; rw [cubeLaplacianB_def, cubeLaplacian_def]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeffB_real_eq, smul_eq_mul, smul_eq_mul]; ring

/-- Complex specialization: `cubeHeatOpB t` equals `complexNoiseOp (Real.exp (-t) : ℂ)`. -/
theorem cubeHeatOpB_complex_eq (t : ℝ) (f : Ω[ι] → ℂ) :
    cubeHeatOpB t f = complexNoiseOp (Real.exp (-t) : ℂ) f := by
  ext x; rw [cubeHeatOpB_def, complexNoiseOp_def]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeffB_complex_eq, Complex.real_smul, Complex.real_smul, ← Complex.ofReal_pow,
    ← Real.exp_nat_mul, show (S.card : ℝ) * -t = -t * (S.card : ℝ) by ring]; ring
end OperatorBridges

/-! ### Rademacher $K$-Convexity, Heat Analyticity, and the Eskenazis–Ivanisvili Conjectures -/

section RademacherKConvexity
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Level-$1$ Rademacher projection $\mathrm{Rad}_1 f$ onto singleton Walsh characters. -/
def rademacherProjB (f : Ω[ι] → E) (x : Ω[ι]) : E := ∑ i : ι, walshChar {i} x • fourierCoeffB f {i}

lemma rademacherProjB_def (f : Ω[ι] → E) (x : Ω[ι]) :
    rademacherProjB f x = ∑ i : ι, walshChar {i} x • fourierCoeffB f {i} := rfl

@[simp, grind =] lemma fourierCoeffB_rademacherProjB (f : Ω[ι] → E) (S : Finset ι) :
    fourierCoeffB (rademacherProjB f) S = if S.card = 1 then fourierCoeffB f S else 0 := by
  classical
  change fourierCoeffB (fun x ↦ ∑ i : ι, walshChar {i} x • fourierCoeffB f {i}) S = _
  rw [fourierCoeffB_sum]; simp_rw [fourierCoeffB_walshChar_smul]; split_ifs with hcard
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Finset.singleton_injective.ne hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h <;> [exact absurd (h ▸ Finset.card_singleton i) hcard; rfl]

lemma rademacherProjB_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (f : Ω[ι'] → E)
    (x : Ω[ι]) : rademacherProjB (fun y : Ω[ι] ↦ f (y ∘ e)) x = rademacherProjB f (x ∘ e) :=
  congr_fun (eq_of_fourierCoeffB_eq (g := fun y ↦ rademacherProjB f (y ∘ e)) fun S ↦ by
    rw [fourierCoeffB_rademacherProjB, fourierCoeffB_comp_equiv, fourierCoeffB_comp_equiv,
      fourierCoeffB_rademacherProjB, Finset.card_map]) x

private lemma rademacherProjB_fin_one_walshChar_smul (v : E) :
    rademacherProjB (fun x : Ω[Fin 1] ↦ walshChar {0} x • v) =
      fun x : Ω[Fin 1] ↦ walshChar {0} x • v :=
  eq_of_fourierCoeffB_eq fun S ↦ by
    rw [fourierCoeffB_rademacherProjB, fourierCoeffB_walshChar_smul]
    by_cases hS : ({0} : Finset (Fin 1)) = S <;> [subst hS; skip] <;> simp [*]
end RademacherKConvexity

section PredicateDefs
/-- Rademacher $K$-convexity constant predicate across all hypercubes $\Omega_{\mathrm{Fin}\,n}$. -/
def HasRademacherKConvexity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (n : ℕ) (f : Ω[Fin n] → E), cubeLpNormB 2 (rademacherProjB f) ≤ K * cubeLpNormB 2 f

/-- Pisier's Rademacher $K$-convexity property: $\exists K$, `HasRademacherKConvexity E K`. -/
def IsRademacherKConvex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ K : ℝ, HasRademacherKConvexity E K

/-- Uniform $L^p$ heat-semigroup analyticity bound $\|t\,\Delta_E e^{-t\Delta_E} f\|_p \le C\|f\|_p$
across all hypercube dimensions $n \in \mathbb{N}$ and times $t > 0$. -/
def HasCubeHeatAnalyticBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p C : ℝ) :
    Prop := 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ f : Ω[Fin n] → E,
      cubeLpNormB p (fun x ↦ t • cubeLaplacianB (cubeHeatOpB t f) x) ≤ C * cubeLpNormB p f

/-- Dimension-free $L^p$ Bernstein–Markov bound $\|\Delta_E f\|_p \le C\,d\,\|f\|_p$ for degree-$\le
d$ functions across all hypercubes $\Omega_{\mathrm{Fin}\,n}$. -/
def HasCubeBernsteinMarkovBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p C : ℝ) :
    Prop := 0 ≤ C ∧ ∀ (n d : ℕ) (f : Ω[Fin n] → E),
      HasFourierDegreeLEB d f → cubeLpNormB p (cubeLaplacianB f) ≤ C * (d : ℝ) * cubeLpNormB p f

/-- Dimension-free $L^p$ heat lower bound $c\,e^{-C t d}\|f\|_p \le \|e^{-t\Delta_E} f\|_p$
($0 < c$, $0 \le C, t$) for degree-$\le d$ functions across all $\Omega_{\mathrm{Fin}\,n}$. -/
def HasCubeHeatLowerBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p c C : ℝ) :
    Prop := 0 < c ∧ 0 ≤ C ∧ ∀ (n d : ℕ) (t : ℝ), 0 ≤ t → ∀ f : Ω[Fin n] → E,
      HasFourierDegreeLEB d f →
        c * Real.exp (-C * (t * (d : ℝ))) * cubeLpNormB p f ≤ cubeLpNormB p (cubeHeatOpB t f)

/-- Object-wise **Eskenazis–Ivanisvili Conjecture 1** for a normed space $E$. -/
def EskenazisIvanisviliConjecture1For (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Prop := ∀ p : ℝ, 1 < p → ∃ C : ℝ, HasCubeBernsteinMarkovBound E p C

/-- Object-wise **Eskenazis–Ivanisvili Conjecture 2** for a normed space $E$. -/
def EskenazisIvanisviliConjecture2For (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Prop := ∀ p : ℝ, 1 < p → ∃ c C : ℝ, HasCubeHeatLowerBound E p c C
end PredicateDefs

section ExplicitPredicateDefs
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma hasRademacherKConvexity_def (K : ℝ) : HasRademacherKConvexity E K =
    (0 ≤ K ∧ ∀ (n : ℕ) (f : Ω[Fin n] → E),
      cubeLpNormB 2 (rademacherProjB f) ≤ K * cubeLpNormB 2 f) := rfl

lemma isRademacherKConvex_def :
    IsRademacherKConvex E = ∃ K : ℝ, HasRademacherKConvexity E K := rfl

lemma hasCubeHeatAnalyticBound_def (p C : ℝ) : HasCubeHeatAnalyticBound E p C =
    (0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ f : Ω[Fin n] → E,
      cubeLpNormB p (fun x ↦ t • cubeLaplacianB (cubeHeatOpB t f) x) ≤ C * cubeLpNormB p f) := rfl

lemma hasCubeBernsteinMarkovBound_def (p C : ℝ) : HasCubeBernsteinMarkovBound E p C =
    (0 ≤ C ∧ ∀ (n d : ℕ) (f : Ω[Fin n] → E), HasFourierDegreeLEB d f →
      cubeLpNormB p (cubeLaplacianB f) ≤ C * (d : ℝ) * cubeLpNormB p f) := rfl

lemma hasCubeHeatLowerBound_def (p c C : ℝ) : HasCubeHeatLowerBound E p c C =
    (0 < c ∧ 0 ≤ C ∧ ∀ (n d : ℕ) (t : ℝ), 0 ≤ t → ∀ f : Ω[Fin n] → E, HasFourierDegreeLEB d f →
      c * Real.exp (-C * (t * (d : ℝ))) * cubeLpNormB p f ≤
        cubeLpNormB p (cubeHeatOpB t f)) := rfl

lemma eskenazisIvanisviliConjecture1For_def : EskenazisIvanisviliConjecture1For E =
    (∀ p : ℝ, 1 < p → ∃ C : ℝ, HasCubeBernsteinMarkovBound E p C) := rfl

lemma eskenazisIvanisviliConjecture2For_def : EskenazisIvanisviliConjecture2For E =
    (∀ p : ℝ, 1 < p → ∃ c C : ℝ, HasCubeHeatLowerBound E p c C) := rfl
end ExplicitPredicateDefs

section NormedSpacePredicates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
@[simp, grind =] lemma hasRademacherKConvexity_iff {K : ℝ} : HasRademacherKConvexity E K ↔
    0 ≤ K ∧ ∀ (n : ℕ) (f : Ω[Fin n] → E),
      cubeLpNormB 2 (rademacherProjB f) ≤ K * cubeLpNormB 2 f := Iff.rfl

@[simp, grind =] lemma isRademacherKConvex_iff :
    IsRademacherKConvex E ↔ ∃ K : ℝ, HasRademacherKConvexity E K := Iff.rfl

lemma HasRademacherKConvexity.mono {K₁ K₂ : ℝ} (hK : HasRademacherKConvexity E K₁) (hle : K₁ ≤ K₂) :
    HasRademacherKConvexity E K₂ :=
  ⟨hK.1.trans hle, fun n f ↦ (hK.2 n f).trans
    (mul_le_mul_of_nonneg_right hle (cubeLpNormB_nonneg 2 f))⟩

lemma HasRademacherKConvexity.cubeLpNormB_rademacherProjB_le {ι : Type*} [Fintype ι] {K : ℝ}
    (hK : HasRademacherKConvexity E K) (f : Ω[ι] → E) :
    cubeLpNormB 2 (rademacherProjB f) ≤ K * cubeLpNormB 2 f := by
  let e := Fintype.equivFin ι
  have hrad : (fun y ↦ rademacherProjB f (y ∘ e)) = rademacherProjB (fun y ↦ f (y ∘ e)) :=
    funext fun y ↦ (rademacherProjB_comp_equiv e f y).symm
  rw [← cubeLpNormB_comp_equivFin (rademacherProjB f), hrad, ← cubeLpNormB_comp_equivFin f]
  exact hK.2 _ _

/-- **Sharpness of $K = 1$**: no nontrivial real normed space satisfies $K < 1$. -/
theorem not_hasRademacherKConvexity_of_lt_one [Nontrivial E] {K : ℝ} (hK : K < 1) :
    ¬ HasRademacherKConvexity E K := by
  intro ⟨_, hbound⟩; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h := hbound 1 (fun x : Ω[Fin 1] ↦ walshChar {0} x • v)
  rw [rademacherProjB_fin_one_walshChar_smul, cubeLpNormB_walshChar_smul zero_lt_two] at h
  nlinarith [norm_pos_iff.mpr hv]

@[simp, grind =] lemma hasCubeHeatAnalyticBound_iff {p C : ℝ} : HasCubeHeatAnalyticBound E p C ↔
    0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ f : Ω[Fin n] → E,
      cubeLpNormB p (fun x ↦ t • cubeLaplacianB (cubeHeatOpB t f) x) ≤
        C * cubeLpNormB p f := Iff.rfl

lemma HasCubeHeatAnalyticBound.mono {p C₁ C₂ : ℝ} (h : HasCubeHeatAnalyticBound E p C₁)
    (hle : C₁ ≤ C₂) : HasCubeHeatAnalyticBound E p C₂ :=
  ⟨h.1.trans hle, fun n t ht f ↦ (h.2 n t ht f).trans
    (mul_le_mul_of_nonneg_right hle (cubeLpNormB_nonneg p f))⟩

lemma HasCubeHeatAnalyticBound.cubeLpNormB_smul_cubeLaplacianB_cubeHeatOpB_le {ι : Type*}
    [Fintype ι] {p C t : ℝ} (h : HasCubeHeatAnalyticBound E p C) (ht : 0 < t) (f : Ω[ι] → E) :
    cubeLpNormB p (fun x ↦ t • cubeLaplacianB (cubeHeatOpB t f) x) ≤ C * cubeLpNormB p f := by
  let e := Fintype.equivFin ι; let g : Ω[Fin (Fintype.card ι)] → E := fun y ↦ f (y ∘ e)
  have hL : (fun y ↦ (fun x ↦ t • cubeLaplacianB (cubeHeatOpB t f) x) (y ∘ e)) =
      fun y ↦ t • cubeLaplacianB (cubeHeatOpB t g) y := by
    ext y; dsimp only
    rw [← cubeLaplacianB_comp_equiv e (cubeHeatOpB t f) y,
      show (fun z ↦ cubeHeatOpB t f (z ∘ e)) = cubeHeatOpB t g from
        funext fun z ↦ (cubeHeatOpB_comp_equiv e t f z).symm]
  rw [← cubeLpNormB_comp_equivFin (fun x ↦ t • cubeLaplacianB (cubeHeatOpB t f) x), hL,
    ← cubeLpNormB_comp_equivFin f]; exact h.2 _ t ht g

/-- Negative constants never satisfy `BooleanFunction.HasCubeHeatAnalyticBound`. -/
theorem not_hasCubeHeatAnalyticBound_of_neg {p C : ℝ} (hC : C < 0) :
    ¬ HasCubeHeatAnalyticBound E p C := fun h ↦ not_lt_of_ge h.1 hC

/-- **Sharpness of $e^{-1}$**: on any nontrivial normed space ($0 < p$), no $C < e^{-1}$ works. -/
theorem not_hasCubeHeatAnalyticBound_of_lt_exp_neg_one [Nontrivial E] {p C : ℝ} (hp : 0 < p)
    (hC : C < Real.exp (-1)) : ¬ HasCubeHeatAnalyticBound E p C := by
  intro ⟨_, hbound⟩; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h := hbound 1 1 zero_lt_one (fun x : Ω[Fin 1] ↦ walshChar {0} x • v)
  have hlhs : (fun x : Ω[Fin 1] ↦ (1 : ℝ) • cubeLaplacianB (cubeHeatOpB 1
      (fun y ↦ walshChar {0} y • v)) x) = fun x ↦ Real.exp (-1) • (walshChar {0} x • v) := by
    ext x; rw [one_smul, cubeHeatOpB_walshChar_smul, cubeLaplacianB_smul,
      cubeLaplacianB_walshChar_smul, Finset.card_singleton]; simp
  rw [hlhs, cubeLpNormB_smul hp, abs_of_pos (Real.exp_pos _), cubeLpNormB_walshChar_smul hp] at h
  nlinarith [norm_pos_iff.mpr hv]

@[simp, grind =] lemma hasCubeBernsteinMarkovBound_iff {p C : ℝ} :
    HasCubeBernsteinMarkovBound E p C ↔ 0 ≤ C ∧ ∀ (n d : ℕ) (f : Ω[Fin n] → E),
      HasFourierDegreeLEB d f →
        cubeLpNormB p (cubeLaplacianB f) ≤ C * (d : ℝ) * cubeLpNormB p f := Iff.rfl

@[simp, grind =] lemma hasCubeHeatLowerBound_iff {p c C : ℝ} : HasCubeHeatLowerBound E p c C ↔
    0 < c ∧ 0 ≤ C ∧ ∀ (n d : ℕ) (t : ℝ), 0 ≤ t → ∀ f : Ω[Fin n] → E, HasFourierDegreeLEB d f →
      c * Real.exp (-C * (t * (d : ℝ))) * cubeLpNormB p f ≤
        cubeLpNormB p (cubeHeatOpB t f) := Iff.rfl

lemma HasCubeBernsteinMarkovBound.cubeLpNormB_cubeLaplacianB_le {ι : Type*} [Fintype ι] {p C : ℝ}
    (h : HasCubeBernsteinMarkovBound E p C) {d : ℕ} {f : Ω[ι] → E} (hf : HasFourierDegreeLEB d f) :
    cubeLpNormB p (cubeLaplacianB f) ≤ C * (d : ℝ) * cubeLpNormB p f := by
  let e := Fintype.equivFin ι
  have hL : (fun y ↦ cubeLaplacianB f (y ∘ e)) = cubeLaplacianB (fun y ↦ f (y ∘ e)) :=
    funext fun y ↦ (cubeLaplacianB_comp_equiv e f y).symm
  rw [← cubeLpNormB_comp_equivFin (cubeLaplacianB f), hL, ← cubeLpNormB_comp_equivFin f]
  exact h.2 _ d _ (hf.comp_equiv e)

lemma HasCubeHeatLowerBound.le_cubeLpNormB_cubeHeatOpB {ι : Type*} [Fintype ι] {p c C t : ℝ}
    (h : HasCubeHeatLowerBound E p c C) (ht : 0 ≤ t) {d : ℕ} {f : Ω[ι] → E}
    (hf : HasFourierDegreeLEB d f) :
    c * Real.exp (-C * (t * (d : ℝ))) * cubeLpNormB p f ≤ cubeLpNormB p (cubeHeatOpB t f) := by
  let e := Fintype.equivFin ι
  have hH : (fun y ↦ cubeHeatOpB t f (y ∘ e)) = cubeHeatOpB t (fun y ↦ f (y ∘ e)) :=
    funext fun y ↦ (cubeHeatOpB_comp_equiv e t f y).symm
  rw [← cubeLpNormB_comp_equivFin (cubeHeatOpB t f), hH, ← cubeLpNormB_comp_equivFin f]
  exact h.2.2 _ d t ht _ (hf.comp_equiv e)

@[simp, grind =] lemma eskenazisIvanisviliConjecture1For_iff : EskenazisIvanisviliConjecture1For E ↔
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, HasCubeBernsteinMarkovBound E p C := Iff.rfl

@[simp, grind =] lemma eskenazisIvanisviliConjecture2For_iff : EskenazisIvanisviliConjecture2For E ↔
    ∀ p : ℝ, 1 < p → ∃ c C : ℝ, HasCubeHeatLowerBound E p c C := Iff.rfl
end NormedSpacePredicates

section ConjecturesAndHilbert
universe u
/-- **Every real inner product space has Rademacher $K$-convexity with constant $K = 1$**. -/
theorem innerProductSpace_hasRademacherKConvexity (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : HasRademacherKConvexity H 1 := by
  refine ⟨zero_le_one, fun n f ↦ ?_⟩; rw [one_mul]
  have hsq : cubeLpNormB 2 (rademacherProjB f) ^ 2 ≤ cubeLpNormB 2 f ^ 2 := by
    rw [parseval_innerProductSpace, parseval_innerProductSpace]
    refine Finset.sum_le_sum fun S _ ↦ ?_; rw [fourierCoeffB_rademacherProjB]; split_ifs
    · exact le_rfl
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg _
  nlinarith [cubeLpNormB_nonneg 2 (rademacherProjB f), cubeLpNormB_nonneg 2 f]

lemma innerProductSpace_isRademacherKConvex (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsRademacherKConvex H :=
  ⟨1, innerProductSpace_hasRademacherKConvexity H⟩

/-- The complex plane $\mathbb{C}$ is Rademacher $K$-convex with constant $K = 1$. -/
theorem hasRademacherKConvexity_complex : HasRademacherKConvexity ℂ 1 :=
  innerProductSpace_hasRademacherKConvexity ℂ

lemma isRademacherKConvex_complex : IsRademacherKConvex ℂ := ⟨1, hasRademacherKConvexity_complex⟩

/-- **Unconditional Hilbert-space $L^2$ heat analyticity bound** with sharp constant $e^{-1}$. -/
theorem innerProductSpace_hasCubeHeatAnalyticBound_two (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : HasCubeHeatAnalyticBound H 2 (Real.exp (-1)) := by
  refine ⟨(Real.exp_pos _).le, fun n t ht f ↦ ?_⟩
  have hsq : cubeLpNormB 2 (fun x ↦ t • cubeLaplacianB (cubeHeatOpB t f) x) ^ 2 ≤
      (Real.exp (-1) * cubeLpNormB 2 f) ^ 2 := by
    rw [parseval_innerProductSpace, mul_pow, parseval_innerProductSpace, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [fourierCoeffB_smul, fourierCoeffB_cubeLaplacianB, fourierCoeffB_cubeHeatOpB, smul_smul,
      smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hle : t * (S.card : ℝ) * Real.exp (-t * (S.card : ℝ)) ≤ Real.exp (-1) := by
      simpa [neg_mul] using Real.mul_exp_neg_le_exp_neg_one (t * (S.card : ℝ))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2) (sq_nonneg _)
  nlinarith [cubeLpNormB_nonneg 2 (fun x ↦ t • cubeLaplacianB (cubeHeatOpB t f) x),
    mul_nonneg (Real.exp_pos (-1)).le (cubeLpNormB_nonneg 2 f)]

/-- **Global Eskenazis–Ivanisvili Conjecture 1** (open) over Rademacher $K$-convex Banach spaces. -/
def EskenazisIvanisviliConjecture1 : Prop := ∀ (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E], IsRademacherKConvex E → EskenazisIvanisviliConjecture1For E

lemma eskenazisIvanisviliConjecture1_def : EskenazisIvanisviliConjecture1.{u} = ∀ (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    IsRademacherKConvex E → EskenazisIvanisviliConjecture1For E := rfl

@[simp, grind =] lemma eskenazisIvanisviliConjecture1_iff : EskenazisIvanisviliConjecture1.{u} ↔
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      IsRademacherKConvex E → EskenazisIvanisviliConjecture1For E := Iff.rfl

/-- **Global Eskenazis–Ivanisvili Conjecture 2** (open) over Rademacher $K$-convex Banach spaces. -/
def EskenazisIvanisviliConjecture2 : Prop := ∀ (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E], IsRademacherKConvex E → EskenazisIvanisviliConjecture2For E

lemma eskenazisIvanisviliConjecture2_def : EskenazisIvanisviliConjecture2.{u} = ∀ (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    IsRademacherKConvex E → EskenazisIvanisviliConjecture2For E := rfl

@[simp, grind =] lemma eskenazisIvanisviliConjecture2_iff : EskenazisIvanisviliConjecture2.{u} ↔
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      IsRademacherKConvex E → EskenazisIvanisviliConjecture2For E := Iff.rfl

/-- **Unconditional Hilbert-space $L^2$ Bernstein–Markov inequality** with constant $C = 1$. -/
theorem innerProductSpace_hasCubeBernsteinMarkovBound_two (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : HasCubeBernsteinMarkovBound H 2 1 := by
  refine ⟨zero_le_one, fun n d f hf ↦ ?_⟩; rw [one_mul]
  have hsq : cubeLpNormB 2 (cubeLaplacianB f) ^ 2 ≤ ((d : ℝ) * cubeLpNormB 2 f) ^ 2 := by
    rw [parseval_innerProductSpace, mul_pow, parseval_innerProductSpace, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_; by_cases hS : S.card ≤ d
    · rw [fourierCoeffB_cubeLaplacianB, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hS) 2) (sq_nonneg _)
    · rw [fourierCoeffB_cubeLaplacianB, hf S (lt_of_not_ge hS), smul_zero, norm_zero,
        zero_pow two_ne_zero]; positivity
  nlinarith [cubeLpNormB_nonneg 2 (cubeLaplacianB f),
    mul_nonneg (Nat.cast_nonneg d) (cubeLpNormB_nonneg 2 f)]

/-- **Unconditional Hilbert-space $L^2$ heat lower bound** with sharp constants $c = 1, C = 1$. -/
theorem innerProductSpace_hasCubeHeatLowerBound_two (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : HasCubeHeatLowerBound H 2 1 1 := by
  refine ⟨zero_lt_one, zero_le_one, fun n d t ht f hf ↦ ?_⟩; rw [one_mul, neg_one_mul]
  have hsq : (Real.exp (-(t * (d : ℝ))) * cubeLpNormB 2 f) ^ 2 ≤
      cubeLpNormB 2 (cubeHeatOpB t f) ^ 2 := by
    rw [mul_pow, parseval_innerProductSpace, parseval_innerProductSpace, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_; by_cases hS : S.card ≤ d
    · rw [fourierCoeffB_cubeHeatOpB, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hexp : Real.exp (-(t * (d : ℝ))) ≤ Real.exp (-t * (S.card : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [show (S.card : ℝ) ≤ d from Nat.cast_le.mpr hS])
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) (sq_nonneg _)
    · rw [hf S (lt_of_not_ge hS)]; simp
  nlinarith [cubeLpNormB_nonneg 2 (cubeHeatOpB t f),
    mul_nonneg (Real.exp_pos (-(t * (d : ℝ)))).le (cubeLpNormB_nonneg 2 f)]

/-- **Sharpness of $C = 1$ in Conjecture 1** on any nontrivial normed space ($0 < p$). -/
theorem not_hasCubeBernsteinMarkovBound_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {p C : ℝ} (hp : 0 < p) (hC : C < 1) :
    ¬ HasCubeBernsteinMarkovBound E p C := by
  intro ⟨_, hbound⟩; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h := hbound 1 1 (fun x : Ω[Fin 1] ↦ walshChar {0} x • v)
    (hasFourierDegreeLEB_walshChar_smul (by simp) v)
  rw [cubeLaplacianB_walshChar_smul, Finset.card_singleton, Nat.cast_one, mul_one,
    show (fun x : Ω[Fin 1] ↦ (1 : ℝ) • walshChar {0} x • v) = fun x ↦ walshChar {0} x • v from
      funext fun _ ↦ one_smul _ _, cubeLpNormB_walshChar_smul hp] at h
  nlinarith [norm_pos_iff.mpr hv]

/-- **Sharpness of $C = 1$ in Conjecture 2** on any nontrivial normed space ($0 < p$). -/
theorem not_hasCubeHeatLowerBound_of_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {p c C : ℝ} (hp : 0 < p) (hC : C < 1) :
    ¬ HasCubeHeatLowerBound E p c C := by
  intro ⟨hc, _, hbound⟩; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let t : ℝ := (c⁻¹ + 1) / (1 - C); have ht_pos : 0 < t := div_pos (by positivity) (sub_pos.mpr hC)
  have h := hbound 1 1 t ht_pos.le (fun x : Ω[Fin 1] ↦ walshChar {0} x • v)
    (hasFourierDegreeLEB_walshChar_smul (by simp) v)
  rw [cubeHeatOpB_walshChar_smul, Finset.card_singleton, Nat.cast_one, mul_one, mul_one,
    cubeLpNormB_smul hp, abs_of_pos (Real.exp_pos _), cubeLpNormB_walshChar_smul hp] at h
  have hmul := mul_le_mul_of_nonneg_left
    (le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)) (Real.exp_pos t).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ← mul_assoc, mul_comm (Real.exp t) c,
    mul_assoc, ← Real.exp_add, show t + -C * t = (1 - C) * t by ring] at hmul
  have hexp_ge : 1 + (c⁻¹ + 1) ≤ Real.exp ((1 - C) * t) := by
    linarith [mul_div_cancel₀ (c⁻¹ + 1) (sub_pos.mpr hC).ne', Real.add_one_le_exp ((1 - C) * t)]
  have hc_le : c * (1 + (c⁻¹ + 1)) ≤ 1 := (mul_le_mul_of_nonneg_left hexp_ge hc.le).trans hmul
  nlinarith [mul_inv_cancel₀ hc.ne']

/-- **Unconditional implication `Conjecture 1 → Conjecture 2` with $c = 1$** ($1 \le p$). -/
theorem hasCubeHeatLowerBound_of_hasCubeBernsteinMarkovBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p C : ℝ} (hp : 1 ≤ p)
    (hBM : HasCubeBernsteinMarkovBound E p C) : HasCubeHeatLowerBound E p 1 C := by
  refine ⟨zero_lt_one, hBM.1, fun n d t ht f hf ↦ ?_⟩
  have hiter : ∀ (k : ℕ) (g : Ω[Fin n] → E), HasFourierDegreeLEB d g →
      cubeLpNormB p (cubeLaplacianB^[k] g) ≤ (C * (d : ℝ)) ^ k * cubeLpNormB p g := by
    intro k; induction k with
    | zero => intro g _; simp
    | succ k ih => intro g hg; rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
                   exact (hBM.2 n d _ (hg.iterate_cubeLaplacianB k)).trans
                     (mul_le_mul_of_nonneg_left (ih g hg) (mul_nonneg hBM.1 (Nat.cast_nonneg d)))
  let g : Ω[Fin n] → E := cubeHeatOpB t f
  have hrev := cubeLpNormB_cubeHeatOpB_neg_le hp ht (mul_nonneg hBM.1 (Nat.cast_nonneg d))
    (cubeLpNormB_nonneg p g) fun k ↦ hiter k g (hf.cubeHeatOpB t)
  rw [cubeHeatOpB_neg_cancel] at hrev
  have hmul := mul_le_mul_of_nonneg_left hrev (Real.exp_pos (-C * (t * (d : ℝ)))).le
  rw [← mul_assoc (Real.exp (-C * (t * (d : ℝ)))), ← Real.exp_add,
    show -C * (t * (d : ℝ)) + C * (d : ℝ) * t = 0 by ring, Real.exp_zero, one_mul] at hmul
  simpa only [one_mul] using hmul

/-- On any real normed space $E$, `Conjecture1For E → Conjecture2For E`. -/
theorem eskenazisIvanisviliConjecture2For_of_conjecture1For {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : EskenazisIvanisviliConjecture1For E) :
    EskenazisIvanisviliConjecture2For E := fun p hp ↦ let ⟨C, hC⟩ := h p hp
      ⟨1, C, hasCubeHeatLowerBound_of_hasCubeBernsteinMarkovBound hp.le hC⟩

/-- Global `EskenazisIvanisviliConjecture1` unconditionally implies `Conjecture2`. -/
theorem eskenazisIvanisviliConjecture2_of_conjecture1 :
    EskenazisIvanisviliConjecture1.{u} → EskenazisIvanisviliConjecture2.{u} :=
  fun h E _ _ _ hK ↦ eskenazisIvanisviliConjecture2For_of_conjecture1For (h E hK)

/-- **Conditional converse `Conjecture 2 → Conjecture 1` under heat analyticity** ($1 \le p$). -/
theorem hasCubeBernsteinMarkovBound_of_hasCubeHeatLowerBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p c C C' : ℝ} (hp : 1 ≤ p) (hHL : HasCubeHeatLowerBound E p c C)
    (hAn : HasCubeHeatAnalyticBound E p C') :
    HasCubeBernsteinMarkovBound E p (c⁻¹ * Real.exp C * C') := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc : 0 < c := hHL.1; have hC' : 0 ≤ C' := hAn.1
  refine ⟨by positivity, fun n d f hf ↦ ?_⟩; by_cases hd : d = 0
  · subst hd; have hLap : cubeLaplacianB f = 0 := eq_of_fourierCoeffB_eq fun S ↦ by
      rw [fourierCoeffB_cubeLaplacianB, fourierCoeffB_zero]; by_cases hS : S.card = 0
      · rw [hS, Nat.cast_zero, zero_smul]
      · rw [hf S (Nat.pos_of_ne_zero hS), smul_zero]
    rw [hLap, cubeLpNormB_zero hp0, Nat.cast_zero, mul_zero, zero_mul]
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let t : ℝ := (d : ℝ)⁻¹; have ht_pos : 0 < t := inv_pos.mpr hd_pos
    have hlow := hHL.2.2 n d t ht_pos.le (cubeLaplacianB f) hf.cubeLaplacianB
    rw [inv_mul_cancel₀ hd_pos.ne', mul_one, ← cubeLaplacianB_cubeHeatOpB] at hlow
    have hhigh := hAn.2 n t ht_pos f
    rw [cubeLpNormB_smul hp0, abs_of_pos ht_pos] at hhigh
    have hhigh' : cubeLpNormB p (cubeLaplacianB (cubeHeatOpB t f)) ≤
        C' * (d : ℝ) * cubeLpNormB p f := by
      have hm := mul_le_mul_of_nonneg_left hhigh hd_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul,
        show (d : ℝ) * (C' * cubeLpNormB p f) = C' * (d : ℝ) * cubeLpNormB p f by ring] at hm
    have hscale := mul_le_mul_of_nonneg_left (hlow.trans hhigh')
      (mul_nonneg (inv_pos.mpr hc).le (Real.exp_pos C).le)
    have hcancel : c⁻¹ * Real.exp C * (c * Real.exp (-C)) = 1 := by
      rw [show c⁻¹ * Real.exp C * (c * Real.exp (-C)) =
        (c⁻¹ * c) * (Real.exp C * Real.exp (-C)) by ring,
        inv_mul_cancel₀ hc.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [← mul_assoc, hcancel, one_mul] at hscale; exact hscale.trans_eq (by ring)

/-- Under $L^p$ heat-semigroup analyticity for all $p > 1$, the object-wise Eskenazis–Ivanisvili
Conjectures 1 and 2 are equivalent on any real normed space $E$. -/
theorem eskenazisIvanisviliConjecture1For_iff_conjecture2For {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hAn : ∀ p : ℝ, 1 < p → ∃ C' : ℝ, HasCubeHeatAnalyticBound E p C') :
    EskenazisIvanisviliConjecture1For E ↔ EskenazisIvanisviliConjecture2For E := by
  refine ⟨eskenazisIvanisviliConjecture2For_of_conjecture1For, fun h2 p hp ↦ ?_⟩
  obtain ⟨c, C, hHL⟩ := h2 p hp; obtain ⟨C', hC'⟩ := hAn p hp
  exact ⟨c⁻¹ * Real.exp C * C', hasCubeBernsteinMarkovBound_of_hasCubeHeatLowerBound hp.le hHL hC'⟩
end ConjecturesAndHilbert

end BooleanFunction
