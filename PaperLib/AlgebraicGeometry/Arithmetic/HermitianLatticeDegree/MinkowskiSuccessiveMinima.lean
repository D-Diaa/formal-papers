/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.AdelicSiegelLemma
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ArakelovLatticeDegree

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Fin.Tuple.Sort
import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Adelic Minkowski Successive Minima over Number Fields

For a number field $K$ of degree $d = [K : \mathbb{Q}]$ and discriminant $\Delta_K$, and an adelic
Hermitian lattice $\overline{E} = (V, \Lambda, \{\lVert \cdot \rVert_w\}_{w \mid \infty})$ of rank
$r = \dim_K V$, define $\lVert v \rVert_{\sup} := \max_{w \mid \infty} \lVert v \rVert_w$ and the
$i$-th adelic successive minimum ($0 \le i < r$):
\[
  \lambda_i(\overline{E}) := \inf \bigl\{ t \ge 0 \;\big|\; \exists\, v_0, \dots, v_i \in \Lambda
  \text{ } K\text{-linearly independent},\ \forall j,\ \lVert v_j \rVert_{\sup} \le t \bigr\}.
\]
We prove attainment, strict positivity, monotonicity, simultaneous basis realization, scaling
homogeneity, **adelic Minkowski's second theorem** in Bombieri–Vaaler and Gaudron forms, scaling
and equivalence invariance of the Minkowski defect, and closed `0`-binder ground and sharpness
realizations over $\mathbb{Q}$, $\mathbb{Q}(i)$, and $\mathbb{Q}(\zeta_3)$ (including the
hexagonal $A_2$ lattice with positive defect $\frac{1}{2}\log(4/3)$).

## References

* E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), 11--32.
* W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*,
  Math. Ann. **296** (1993), 625--635.
* J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J.
  **82** (1996), 21--70.
* É. Gaudron, *Géométrie des nombres adélique et lemmes de Siegel généralisés*,
  Manuscripta Math. **130** (2009), 159--182.
-/

noncomputable section

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped Pointwise RealInnerProductSpace nonZeroDivisors TensorProduct

namespace PaperLib.AlgebraicGeometry.Hermitian

section Constants

/-- Explicit Bombieri–Vaaler constant (unnormalized):
$c_{\mathrm{BV}}(K, r) := [K:\mathbb{Q}] r \log 2 + \frac{r}{2} \log \lvert \Delta_K \rvert
- \log P_{K, r}$. -/
@[expose] def bombieriVaalerConstant (K : Type*) [Field K] [NumberField K] (r : ℕ) : ℝ :=
  ((Module.finrank ℚ K * r : ℕ) : ℝ) * Real.log 2 +
    (r : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) -
    Real.log (polydiscVolumeFactor K r)

/-- Field-normalized Bombieri–Vaaler constant $[K:\mathbb{Q}]^{-1} c_{\mathrm{BV}}(K, r)$. -/
@[expose] def normBombieriVaalerConstant (K : Type*) [Field K] [NumberField K] (r : ℕ) : ℝ :=
  (1 / (Module.finrank ℚ K : ℝ)) * bombieriVaalerConstant K r

/-- Elementary Gaudron constant (unnormalized):
$c_{\mathrm{G}}(K, r) := \frac{[K:\mathbb{Q}] r}{2} \log r +
\frac{r}{2} \log \lvert \Delta_K \rvert$. -/
@[expose] def gaudronConstant (K : Type*) [Field K] [NumberField K] (r : ℕ) : ℝ :=
  ((Module.finrank ℚ K * r : ℕ) : ℝ) / 2 * Real.log (r : ℝ) +
    (r : ℝ) / 2 * Real.log |(NumberField.discr K : ℝ)|

/-- Definitional formula for `gaudronConstant`. -/
lemma gaudronConstant_def (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    gaudronConstant K r = ((Module.finrank ℚ K * r : ℕ) : ℝ) / 2 * Real.log (r : ℝ) +
      (r : ℝ) / 2 * Real.log |(NumberField.discr K : ℝ)| := by unfold gaudronConstant; rfl

/-- Elementary field-normalized Gaudron constant:
$c_{K,\mathrm{G}}(K, r) := \frac{r}{2} \log r +
\frac{r}{2 [K:\mathbb{Q}]} \log \lvert \Delta_K \rvert$. -/
@[expose] def normGaudronConstant (K : Type*) [Field K] [NumberField K] (r : ℕ) : ℝ :=
  (r : ℝ) / 2 * Real.log (r : ℝ) +
    (r : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) * Real.log |(NumberField.discr K : ℝ)|

/-- Scaling relation `normGaudronConstant K r = [K : ℚ]⁻¹ * gaudronConstant K r`. -/
lemma normGaudronConstant_eq_inv_mul (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    normGaudronConstant K r = (1 / (Module.finrank ℚ K : ℝ)) * gaudronConstant K r := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [normGaudronConstant, gaudronConstant, Nat.cast_mul]; field_simp [hd]

/-- At rank `0`, `bombieriVaalerConstant K 0 = 0`. -/
@[simp] lemma bombieriVaalerConstant_zero (K : Type*) [Field K] [NumberField K] :
    bombieriVaalerConstant K 0 = 0 := by simp [bombieriVaalerConstant]

/-- At rank `0`, `normBombieriVaalerConstant K 0 = 0`. -/
@[simp] lemma normBombieriVaalerConstant_zero (K : Type*) [Field K] [NumberField K] :
    normBombieriVaalerConstant K 0 = 0 := by simp [normBombieriVaalerConstant]

/-- Exponential identity for `bombieriVaalerConstant K r`. -/
lemma exp_bombieriVaalerConstant (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    Real.exp (bombieriVaalerConstant K r) =
      2 ^ (Module.finrank ℚ K * r) / polydiscVolumeFactor K r *
        |(NumberField.discr K : ℝ)| ^ ((r : ℝ) / 2) := by
  have hΔ : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  rw [bombieriVaalerConstant, Real.exp_sub, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log zero_lt_two, Real.exp_log (polydiscVolumeFactor_pos K r),
    show (r : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) =
      Real.log |(NumberField.discr K : ℝ)| * ((r : ℝ) / 2) by ring,
    ← Real.rpow_def_of_pos hΔ]; ring

private lemma factorial_le_pow_self : ∀ n : ℕ, n.factorial ≤ n ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ ((factorial_le_pow_self n).trans (Nat.pow_le_pow_left (by omega) _))

/-- Elementary polydisc volume ratio bound: for every number field `K` and `0 < r`,
$2^{[K:\mathbb{Q}] r} / P_{K, r} \le r^{[K:\mathbb{Q}] r / 2}$. -/
theorem two_pow_div_polydiscVolumeFactor_le (K : Type*) [Field K] [NumberField K]
    {r : ℕ} (hr : 0 < r) :
    2 ^ (Module.finrank ℚ K * r) / polydiscVolumeFactor K r ≤
      (r : ℝ) ^ (((Module.finrank ℚ K * r : ℕ) : ℝ) / 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hreal_ratio :
      2 ^ r / (Real.pi ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2 + 1)) ≤ Real.sqrt r ^ r := by
    have hvol : (2 / Real.sqrt r) ^ r ≤
        Real.pi ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2 + 1) := by
      simpa only [ConvexBody.volume_real_euclideanUnitBall] using
        ConvexBody.two_div_sqrt_pow_le_volume_real_euclideanUnitBall r
    rw [div_le_iff₀ (div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (Real.Gamma_pos_of_pos (by positivity)))]
    exact (show (2 : ℝ) ^ r = Real.sqrt r ^ r * (2 / Real.sqrt r) ^ r by
      rw [← mul_pow, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hr_pos).ne']) ▸
      mul_le_mul_of_nonneg_left hvol (pow_nonneg (Real.sqrt_nonneg _) r)
  have hcmplx_ratio : 2 ^ (2 * r) / ((2 * Real.pi) ^ r / (r.factorial : ℝ)) ≤ (r : ℝ) ^ r := by
    have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast factorial_le_pow_self r
    rw [div_le_iff₀ (div_pos (pow_pos (by positivity) r) (Nat.cast_pos.mpr (Nat.factorial_pos r))),
      mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r)),
      show (2 : ℝ) ^ (2 * r) = (2 * 2) ^ r by rw [pow_mul]; norm_num]
    exact (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) r) hfac
      (Nat.cast_nonneg _) (pow_nonneg (by positivity) r)).trans_eq (mul_comm _ _)
  have hcard := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  have hnum : (2 : ℝ) ^ (Module.finrank ℚ K * r) =
      (2 ^ r) ^ nrRealPlaces K * (2 ^ (2 * r)) ^ nrComplexPlaces K := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; rw [← hcard]; ring
  have hrhs : (Real.sqrt r ^ r) ^ nrRealPlaces K * ((r : ℝ) ^ r) ^ nrComplexPlaces K =
      (r : ℝ) ^ (((Module.finrank ℚ K * r : ℕ) : ℝ) / 2) := by
    rw [← pow_mul, ← pow_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
      ← Real.rpow_natCast (r : ℝ), ← Real.rpow_add hr_pos]
    congr 1
    have hcardR : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) =
        (Module.finrank ℚ K : ℝ) := by exact_mod_cast hcard
    push_cast; rw [← hcardR]; ring
  rw [hnum, polydiscVolumeFactor_def, div_eq_mul_inv, mul_inv,
    show (2 ^ r) ^ nrRealPlaces K * (2 ^ (2 * r)) ^ nrComplexPlaces K *
        (((Real.pi ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2 + 1)) ^ nrRealPlaces K)⁻¹ *
          (((2 * Real.pi) ^ r / (r.factorial : ℝ)) ^ nrComplexPlaces K)⁻¹) =
      (2 ^ r / (Real.pi ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2 + 1))) ^ nrRealPlaces K *
        (2 ^ (2 * r) / ((2 * Real.pi) ^ r / (r.factorial : ℝ))) ^ nrComplexPlaces K by
      simp_rw [div_eq_mul_inv, mul_pow, inv_pow]; ring]
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hreal_ratio _)
    (pow_le_pow_left₀ (by positivity) hcmplx_ratio _) (by positivity) (by positivity)).trans_eq hrhs

/-- Rank-1 specialization: $2^{[K:\mathbb{Q}]} / P_{K, 1} \le 1$ for every number field `K`. -/
theorem two_pow_div_polydiscVolumeFactor_one_le (K : Type*) [Field K] [NumberField K] :
    2 ^ Module.finrank ℚ K / polydiscVolumeFactor K 1 ≤ 1 := by
  simpa using two_pow_div_polydiscVolumeFactor_le K one_pos

/-- Elementary upper bound `bombieriVaalerConstant K r ≤ gaudronConstant K r` for `0 < r`. -/
theorem bombieriVaalerConstant_le_gaudron (K : Type*) [Field K] [NumberField K]
    {r : ℕ} (hr : 0 < r) : bombieriVaalerConstant K r ≤ gaudronConstant K r := by
  have hlog := Real.log_le_log (div_pos (pow_pos zero_lt_two _) (polydiscVolumeFactor_pos K r))
    (two_pow_div_polydiscVolumeFactor_le K hr)
  rw [Real.log_div (pow_pos zero_lt_two _).ne' (polydiscVolumeFactor_pos K r).ne',
    Real.log_pow, Real.log_rpow (Nat.cast_pos.mpr hr)] at hlog
  rw [bombieriVaalerConstant, gaudronConstant]; linarith

/-- Field-normalized bound `normBombieriVaalerConstant K r ≤ normGaudronConstant K r` (`0 < r`). -/
theorem normBombieriVaalerConstant_le_gaudron (K : Type*) [Field K] [NumberField K]
    {r : ℕ} (hr : 0 < r) : normBombieriVaalerConstant K r ≤ normGaudronConstant K r := by
  rw [normBombieriVaalerConstant, normGaudronConstant_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (bombieriVaalerConstant_le_gaudron K hr)
    (div_nonneg zero_le_one (Nat.cast_nonneg _))

end Constants

namespace HermitianLattice

section SupNormAndMinima

variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

/-- Archimedean sup-norm $\lVert v \rVert_{\sup} := \max_{w \mid \infty} \lVert v \rVert_w$. -/
@[expose] def supPlaceNorm (E : HermitianLattice K V) (v : V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ E.placeNorm w v

/-- Each archimedean place norm is at most `supPlaceNorm`. -/
lemma placeNorm_le_supPlaceNorm (E : HermitianLattice K V) (w : InfinitePlace K) (v : V) :
    E.placeNorm w v ≤ E.supPlaceNorm v :=
  Finset.le_sup' (fun u : InfinitePlace K ↦ E.placeNorm u v) (Finset.mem_univ w)

/-- Nonnegativity of `supPlaceNorm`. -/
lemma supPlaceNorm_nonneg (E : HermitianLattice K V) (v : V) : 0 ≤ E.supPlaceNorm v :=
  let ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  (E.placeNorm_nonneg w v).trans (E.placeNorm_le_supPlaceNorm w v)

/-- Upper-bound characterization of `supPlaceNorm`. -/
lemma supPlaceNorm_le_iff (E : HermitianLattice K V) (v : V) {t : ℝ} :
    E.supPlaceNorm v ≤ t ↔ ∀ w : InfinitePlace K, E.placeNorm w v ≤ t := by
  rw [supPlaceNorm, Finset.sup'_le_iff]
  exact ⟨fun h w ↦ h w (Finset.mem_univ w), fun h w _ ↦ h w⟩

/-- `supPlaceNorm v = 0 ↔ v = 0`. -/
@[simp] lemma supPlaceNorm_eq_zero_iff (E : HermitianLattice K V) (v : V) :
    E.supPlaceNorm v = 0 ↔ v = 0 :=
  ⟨fun h ↦ let ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      (E.placeNorm_eq_zero_iff w v).mp
        (le_antisymm ((E.placeNorm_le_supPlaceNorm w v).trans_eq h) (E.placeNorm_nonneg w v)),
   fun h ↦ le_antisymm
     ((E.supPlaceNorm_le_iff v).mpr fun _ ↦ by simp [h]) (E.supPlaceNorm_nonneg v)⟩

/-- Strict positivity of `supPlaceNorm v` for nonzero `v`. -/
lemma supPlaceNorm_pos_of_ne_zero (E : HermitianLattice K V) {v : V} (hv : v ≠ 0) :
    0 < E.supPlaceNorm v :=
  lt_of_le_of_ne (E.supPlaceNorm_nonneg v) (Ne.symm ((E.supPlaceNorm_eq_zero_iff v).ne.mpr hv))

/-- Scalar multiplication bound for `supPlaceNorm`. -/
lemma supPlaceNorm_smul_le (E : HermitianLattice K V) (a : K) (v : V) :
    E.supPlaceNorm (a • v) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w a) * E.supPlaceNorm v :=
  (E.supPlaceNorm_le_iff _).mpr fun w ↦ by
    have hle := Finset.le_sup' (fun u : InfinitePlace K ↦ u a) (Finset.mem_univ w)
    rw [E.placeNorm_smul]
    exact mul_le_mul hle (E.placeNorm_le_supPlaceNorm w v) (E.placeNorm_nonneg w v)
      ((apply_nonneg w a).trans hle)

/-- Uniform metric scaling multiplies `supPlaceNorm` by `c`. -/
@[simp] lemma supPlaceNorm_scaleMetric_const (E : HermitianLattice K V) {c : ℝ} (hc : 0 < c)
    (v : V) : (E.scaleMetric (fun _ ↦ c) (fun _ ↦ hc)).supPlaceNorm v = c * E.supPlaceNorm v :=
  le_antisymm (((E.scaleMetric _ _).supPlaceNorm_le_iff v).mpr fun w ↦ by
      rw [placeNorm_scaleMetric]
      exact mul_le_mul_of_nonneg_left (E.placeNorm_le_supPlaceNorm w v) hc.le)
    ((le_div_iff₀' hc).mp <| (E.supPlaceNorm_le_iff v).mpr fun w ↦ (le_div_iff₀' hc).mpr <| by
      simpa only [placeNorm_scaleMetric] using
        (E.scaleMetric (fun _ ↦ c) (fun _ ↦ hc)).placeNorm_le_supPlaceNorm w v)

/-- Pullback along a `K`-linear equivalence preserves `supPlaceNorm`. -/
@[simp] lemma supPlaceNorm_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) (x : W) :
    (E.comapEquiv e).supPlaceNorm x = E.supPlaceNorm (e x) := by
  simp only [supPlaceNorm, placeNorm_comapEquiv]

/-- Restriction to a `K`-subspace preserves `supPlaceNorm`. -/
@[simp] lemma supPlaceNorm_subspace (E : HermitianLattice K V) (U : Submodule K V) (u : U) :
    (E.subspace U).supPlaceNorm u = E.supPlaceNorm (u : V) := by
  simp only [supPlaceNorm, placeNorm_subspace]

/-- Passing to a quotient contracts `supPlaceNorm`. -/
lemma supPlaceNorm_quotient_le (E : HermitianLattice K V) (U : Submodule K V) (v : V) :
    (E.quotient U).supPlaceNorm (U.mkQ v) ≤ E.supPlaceNorm v :=
  ((E.quotient U).supPlaceNorm_le_iff _).mpr fun w ↦
    (E.placeNorm_quotient_le U w v).trans (E.placeNorm_le_supPlaceNorm w v)

/-- Weighted product of place norms is at most `(supPlaceNorm v) ^ [K : ℚ]`. -/
lemma prod_placeNorm_le_supPlaceNorm_pow (E : HermitianLattice K V) (v : V) :
    (∏ w : InfinitePlace K, E.placeNorm w v ^ w.mult) ≤ E.supPlaceNorm v ^ Module.finrank ℚ K :=
  (Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (E.placeNorm_nonneg w v) _) fun w _ ↦
    pow_le_pow_left₀ (E.placeNorm_nonneg w v) (E.placeNorm_le_supPlaceNorm w v) _).trans_eq <| by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

/-- `supPlaceNorm v` is bounded above by the ambient Euclidean norm `‖archEmbed v‖`. -/
lemma supPlaceNorm_le_norm_archEmbed (E : HermitianLattice K V) (v : V) :
    E.supPlaceNorm v ≤ ‖E.archEmbed v‖ :=
  (E.supPlaceNorm_le_iff v).mpr fun w ↦ by
    rw [← sq_le_sq₀ (E.placeNorm_nonneg w v) (norm_nonneg _), E.norm_archEmbed_sq,
      E.globalNormSq_def]
    have hmult : (1 : ℝ) ≤ (w.mult : ℝ) := by
      rcases w.isReal_or_isComplex with hr | hc
      · rw [InfinitePlace.mult_isReal ⟨w, hr⟩]; norm_num
      · rw [InfinitePlace.mult_isComplex ⟨w, hc⟩]; norm_num
    exact (le_mul_of_one_le_left (sq_nonneg _) hmult).trans
      (Finset.single_le_sum (f := fun u : InfinitePlace K ↦ (u.mult : ℝ) * E.placeNorm u v ^ 2)
        (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ w))

/-- The `i`-th adelic successive minimum $\lambda_i(\overline{E})$ ($0 \le i < \dim_K V$). -/
@[expose] def adelicSuccessiveMin (E : HermitianLattice K V) (i : Fin (Module.finrank K V)) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ v : Fin ((i : ℕ) + 1) → E.lattice,
    LinearIndependent K (fun j ↦ (v j : V)) ∧ ∀ j, E.supPlaceNorm (v j : V) ≤ t}

/-- Nonnegativity of `adelicSuccessiveMin`. -/
lemma adelicSuccessiveMin_nonneg (E : HermitianLattice K V) (i : Fin (Module.finrank K V)) :
    0 ≤ E.adelicSuccessiveMin i := Real.sInf_nonneg fun _ ht ↦ ht.1

/-- Direct upper bound on `adelicSuccessiveMin` from `i + 1` `K`-independent sections. -/
lemma adelicSuccessiveMin_le (E : HermitianLattice K V) (i : Fin (Module.finrank K V)) {t : ℝ}
    (ht : 0 ≤ t) {v : Fin ((i : ℕ) + 1) → E.lattice}
    (hv : LinearIndependent K (fun j ↦ (v j : V)))
    (hvn : ∀ j, E.supPlaceNorm (v j : V) ≤ t) : E.adelicSuccessiveMin i ≤ t :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨ht, v, hv, hvn⟩

/-- **Attainment of a Single Adelic Successive Minimum**: there exist `i + 1` `K`-linearly
independent lattice sections with sup-norms at most `E.adelicSuccessiveMin i`. -/
theorem exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin (E : HermitianLattice K V)
    (i : Fin (Module.finrank K V)) :
    ∃ v : Fin ((i : ℕ) + 1) → E.lattice,
      LinearIndependent K (fun j ↦ (v j : V)) ∧
      ∀ j, E.supPlaceNorm (v j : V) ≤ E.adelicSuccessiveMin i := by
  classical
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ v : Fin ((i : ℕ) + 1) → E.lattice,
    LinearIndependent K (fun j ↦ (v j : V)) ∧ ∀ j, E.supPlaceNorm (v j : V) ≤ t}
  obtain ⟨v₀, hv₀_li, -⟩ := E.exists_linearIndependent_smallSections_prod_supNorm_le
    (by rw [E.rank_def]; exact Nat.pos_of_ne_zero (Fin.pos i).ne')
  let w₀ : Fin ((i : ℕ) + 1) → E.lattice :=
    fun j ↦ v₀ (Fin.castLE (by rw [E.rank_def]; exact Nat.succ_le_of_lt i.isLt) j)
  let t₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ E.supPlaceNorm (w₀ j : V)
  let T : Finset ℝ :=
    ((E.finite_smallSections t₀).toFinset.image fun x : E.lattice ↦ E.supPlaceNorm (x : V)).filter
      fun t ↦ t ∈ S
  have hmemT : ∀ {w : Fin ((i : ℕ) + 1) → E.lattice}, LinearIndependent K (fun j ↦ (w j : V)) →
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ E.supPlaceNorm (w j : V)) ≤ t₀ →
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ E.supPlaceNorm (w j : V)) ∈ T := by
    intro w hw hle
    obtain ⟨j₁, -, hj₁⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ E.supPlaceNorm (w j : V))
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w j₁,
        (E.finite_smallSections t₀).mem_toFinset.mpr
          ((E.mem_smallSections t₀ _).mpr ((E.supPlaceNorm_le_iff _).mp (hj₁.symm.le.trans hle))),
        hj₁.symm⟩,
      (E.supPlaceNorm_nonneg _).trans_eq hj₁.symm, w, hw,
      fun j ↦ Finset.le_sup' (fun k ↦ E.supPlaceNorm (w k : V)) (Finset.mem_univ j)⟩
  have ht₀_T : t₀ ∈ T := hmemT (hv₀_li.comp _ (Fin.castLE_injective _)) le_rfl
  let tmin : ℝ := T.min' ⟨t₀, ht₀_T⟩
  have htmin_S : tmin ∈ S := (Finset.mem_filter.mp (T.min'_mem ⟨t₀, ht₀_T⟩)).2
  have heq : E.adelicSuccessiveMin i = tmin :=
    le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ htmin_S)
      (le_csInf ⟨t₀, (Finset.mem_filter.mp ht₀_T).2⟩ fun t ht ↦ by
        by_cases hcmp : t ≤ t₀
        · obtain ⟨_, w, hw_li, hwn⟩ := ht
          have hm_le : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ E.supPlaceNorm (w j : V)) ≤
              t := Finset.sup'_le _ _ fun j _ ↦ hwn j
          exact (T.min'_le _ (hmemT hw_li (hm_le.trans hcmp))).trans hm_le
        · exact (T.min'_le t₀ ht₀_T).trans (le_of_not_ge hcmp))
  rw [heq]; exact htmin_S.2

/-- Threshold characterization of `E.adelicSuccessiveMin i ≤ t` for `0 ≤ t`. -/
theorem adelicSuccessiveMin_le_iff (E : HermitianLattice K V) (i : Fin (Module.finrank K V))
    {t : ℝ} (ht : 0 ≤ t) :
    E.adelicSuccessiveMin i ≤ t ↔
      ∃ v : Fin ((i : ℕ) + 1) → E.lattice,
        LinearIndependent K (fun j ↦ (v j : V)) ∧ ∀ j, E.supPlaceNorm (v j : V) ≤ t :=
  ⟨fun h ↦ let ⟨v, hv, hvn⟩ := E.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin i
      ⟨v, hv, fun j ↦ (hvn j).trans h⟩,
   fun ⟨_, hv, hvn⟩ ↦ E.adelicSuccessiveMin_le i ht hv hvn⟩

/-- Threshold characterization of the first adelic successive minimum `λ₀(E) ≤ t` (`0 ≤ t`). -/
theorem adelicSuccessiveMin_zero_le_iff (E : HermitianLattice K V) (hrk : 0 < Module.finrank K V)
    {t : ℝ} (ht : 0 ≤ t) :
    E.adelicSuccessiveMin ⟨0, hrk⟩ ≤ t ↔ ∃ v ∈ E.lattice, v ≠ 0 ∧ E.supPlaceNorm v ≤ t := by
  rw [E.adelicSuccessiveMin_le_iff ⟨0, hrk⟩ ht]
  refine ⟨fun ⟨v, hv, hvn⟩ ↦ ⟨(v 0 : V), (v 0).2, hv.ne_zero 0, hvn 0⟩,
    fun ⟨v, hvL, hv0, hvn⟩ ↦ ⟨fun _ ↦ ⟨v, hvL⟩, Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_,
      fun _ ↦ hvn⟩⟩
  rw [Fin.sum_univ_one] at hg; rw [Fin.eq_zero j]; exact (smul_eq_zero.mp hg).resolve_right hv0

/-- Every nonzero lattice section bounds `λ₀(E)` from above. -/
lemma adelicSuccessiveMin_zero_le_supPlaceNorm (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) {v : V} (hv : v ∈ E.lattice) (hv0 : v ≠ 0) :
    E.adelicSuccessiveMin ⟨0, hrk⟩ ≤ E.supPlaceNorm v :=
  (E.adelicSuccessiveMin_zero_le_iff hrk (E.supPlaceNorm_nonneg v)).mpr ⟨v, hv, hv0, le_rfl⟩

/-- Every adelic successive minimum is strictly positive. -/
theorem adelicSuccessiveMin_pos (E : HermitianLattice K V) (i : Fin (Module.finrank K V)) :
    0 < E.adelicSuccessiveMin i :=
  let ⟨_, hv_li, hvn⟩ := E.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin i
  (E.supPlaceNorm_pos_of_ne_zero (hv_li.ne_zero 0)).trans_le (hvn 0)

/-- Index monotonicity: `i ≤ j → E.adelicSuccessiveMin i ≤ E.adelicSuccessiveMin j`. -/
theorem monotone_adelicSuccessiveMin (E : HermitianLattice K V) :
    Monotone E.adelicSuccessiveMin := fun i j hij ↦
  let ⟨_, hv_li, hvn⟩ := E.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin j
  E.adelicSuccessiveMin_le i (E.adelicSuccessiveMin_nonneg j)
    (hv_li.comp (Fin.castLE (Nat.succ_le_succ hij)) (Fin.castLE_injective _))
    (fun k ↦ hvn (Fin.castLE (Nat.succ_le_succ hij) k))

private lemma greedy_flag_succ (E : HermitianLattice K V) {m : ℕ} (hm : m + 1 ≤ Module.finrank K V)
    (v : Fin m → E.lattice) (hv_li : LinearIndependent K (fun j ↦ (v j : V)))
    (hv_eq : ∀ j : Fin m, E.supPlaceNorm (v j : V) =
      E.adelicSuccessiveMin ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩)
    (hv_min : ∀ j : Fin m, ∀ x ∈ E.lattice,
      x ∉ Submodule.span K (Set.range fun k : Fin j.1 ↦ (v ⟨k.1, lt_trans k.2 j.2⟩ : V)) →
        E.supPlaceNorm (v j : V) ≤ E.supPlaceNorm x) :
    ∃ vs : Fin (m + 1) → E.lattice,
      LinearIndependent K (fun j ↦ (vs j : V)) ∧
      (∀ j : Fin (m + 1), E.supPlaceNorm (vs j : V) =
        E.adelicSuccessiveMin ⟨j.1, lt_of_lt_of_le j.2 hm⟩) ∧
      (∀ j : Fin (m + 1), ∀ x ∈ E.lattice,
        x ∉ Submodule.span K (Set.range fun k : Fin j.1 ↦ (vs ⟨k.1, lt_trans k.2 j.2⟩ : V)) →
          E.supPlaceNorm (vs j : V) ≤ E.supPlaceNorm x) := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let U : Submodule K V := Submodule.span K (Set.range fun k : Fin m ↦ (v k : V))
  let lam : ℝ := E.adelicSuccessiveMin ⟨m, hm⟩
  obtain ⟨w, hw_li, hwn⟩ := E.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin ⟨m, hm⟩
  have ⟨j₀, hj₀_out⟩ : ∃ j : Fin (m + 1), (w j : V) ∉ U := by
    by_contra hall; push Not at hall
    have hcard := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hall))
    rw [finrank_span_eq_card hw_li, finrank_span_eq_card hv_li] at hcard
    simp only [Fintype.card_fin] at hcard; omega
  let F : Finset E.lattice :=
    ((E.finite_smallSections lam).toFinset).filter fun x : E.lattice ↦ (x : V) ∉ U
  have hj₀_F : w j₀ ∈ F := Finset.mem_filter.mpr ⟨(E.finite_smallSections lam).mem_toFinset.mpr
    ((E.mem_smallSections lam _).mpr ((E.supPlaceNorm_le_iff _).mp (hwn j₀))), hj₀_out⟩
  obtain ⟨x_min, hx_F, hx_le⟩ :=
    Finset.exists_min_image F (fun x : E.lattice ↦ E.supPlaceNorm (x : V)) ⟨w j₀, hj₀_F⟩
  have hx_out : (x_min : V) ∉ U := (Finset.mem_filter.mp hx_F).2
  have hx_le_lam : E.supPlaceNorm (x_min : V) ≤ lam :=
    (E.supPlaceNorm_le_iff _).mpr ((E.mem_smallSections lam x_min).mp
      ((E.finite_smallSections lam).mem_toFinset.mp (Finset.mem_filter.mp hx_F).1))
  have hx_min_all : ∀ x ∈ E.lattice, x ∉ U → E.supPlaceNorm (x_min : V) ≤ E.supPlaceNorm x :=
    fun x hxL hxU ↦ by
      by_cases hxl : E.supPlaceNorm x ≤ lam
      · exact hx_le ⟨x, hxL⟩ (Finset.mem_filter.mpr ⟨(E.finite_smallSections lam).mem_toFinset.mpr
          ((E.mem_smallSections lam ⟨x, hxL⟩).mpr ((E.supPlaceNorm_le_iff _).mp hxl)), hxU⟩)
      · exact hx_le_lam.trans (le_of_not_ge hxl)
  let vs : Fin (m + 1) → E.lattice := fun j ↦ if h : j.1 < m then v ⟨j.1, h⟩ else x_min
  have hvs_lt : ∀ (j : Fin (m + 1)) (h : j.1 < m), (vs j : V) = (v ⟨j.1, h⟩ : V) :=
    fun j h ↦ by simp [vs, h]
  have hvs_cast : ∀ k : Fin m, (vs k.castSucc : V) = (v k : V) := fun k ↦ by simp [vs, k.2]
  have hvs_last : (vs (Fin.last m) : V) = (x_min : V) := by simp [vs]
  have hvs_li : LinearIndependent K (fun j ↦ (vs j : V)) := by
    rw [Fintype.linearIndependent_iff] at hv_li ⊢; intro g hg
    rw [Fin.sum_univ_castSucc, hvs_last, Finset.sum_congr rfl fun k _ ↦ by rw [hvs_cast k]] at hg
    have hlast : g (Fin.last m) = 0 := by
      by_contra hne; apply hx_out
      rw [show (x_min : V) = (g (Fin.last m))⁻¹ • (-∑ k : Fin m, g k.castSucc • (v k : V)) by
        rw [← eq_neg_of_add_eq_zero_right hg, smul_smul, inv_mul_cancel₀ hne, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)))
    rw [hlast, zero_smul, add_zero] at hg
    intro j; by_cases hj : j.1 < m
    · exact hv_li (fun k ↦ g k.castSucc) hg ⟨j.1, hj⟩
    · rw [show j = Fin.last m from Fin.ext (by simp only [Fin.val_last]; omega), hlast]
  have hx_eq_lam : E.supPlaceNorm (x_min : V) = lam := le_antisymm hx_le_lam <|
    E.adelicSuccessiveMin_le ⟨m, hm⟩ (E.supPlaceNorm_nonneg _) (v := vs) hvs_li fun j ↦ by
      by_cases hj : j.1 < m
      · rw [hvs_lt j hj]
        exact hv_min ⟨j.1, hj⟩ (x_min : V) x_min.2 fun hmem ↦ hx_out
          ((Submodule.span_mono (Set.range_subset_iff.mpr fun t ↦
            Set.mem_range.mpr ⟨⟨t.1, lt_trans t.2 hj⟩,
              congrArg (fun a ↦ (v a : V)) (Fin.ext rfl)⟩)) hmem)
      · have hj' : j = Fin.last m :=
          Fin.ext (by have := j.2; simp only [Fin.val_last, Fin.val_mk] at this ⊢; omega)
        rw [hj', hvs_last]
  refine ⟨vs, hvs_li, fun j ↦ ?_, fun j x hxL hx_not ↦ ?_⟩
  · by_cases hj : j.1 < m
    · rw [hvs_lt j hj]; exact hv_eq ⟨j.1, hj⟩
    · have hj' : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hj'; rw [hvs_last]; exact hx_eq_lam
  · by_cases hj : j.1 < m
    · rw [hvs_lt j hj]
      refine hv_min ⟨j.1, hj⟩ x hxL fun hmem ↦ hx_not ?_
      have hset : (Set.range fun t : Fin j.1 ↦ (vs ⟨t.1, lt_trans t.2 j.2⟩ : V)) =
          Set.range fun t : Fin j.1 ↦ (v ⟨t.1, lt_trans t.2 hj⟩ : V) :=
        congrArg Set.range (funext fun t ↦ hvs_lt _ (lt_trans t.2 hj))
      simpa only [hset] using hmem
    · have hj' : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hj'; rw [hvs_last]
      refine hx_min_all x hxL fun hxU ↦ hx_not ?_
      have hset : (Set.range fun k : Fin (Fin.last m).1 ↦
          (vs ⟨k.1, lt_trans k.2 (Fin.last m).2⟩ : V)) = Set.range fun k : Fin m ↦ (v k : V) :=
        congrArg Set.range (funext fun k ↦ hvs_lt _ k.2)
      simpa only [U, hset] using hxU

private lemma exists_greedy_flag_step (E : HermitianLattice K V) :
    ∀ m : ℕ, (hm : m ≤ Module.finrank K V) →
      ∃ v : Fin m → E.lattice, LinearIndependent K (fun j ↦ (v j : V)) ∧
        (∀ j : Fin m, E.supPlaceNorm (v j : V) =
          E.adelicSuccessiveMin ⟨j.1, lt_of_lt_of_le j.2 hm⟩) ∧
        (∀ j : Fin m, ∀ x ∈ E.lattice,
          x ∉ Submodule.span K (Set.range fun k : Fin j.1 ↦ (v ⟨k.1, lt_trans k.2 j.2⟩ : V)) →
            E.supPlaceNorm (v j : V) ≤ E.supPlaceNorm x)
  | 0, _ => ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | m + 1, hm =>
    let ⟨v, hv_li, hv_eq, hv_min⟩ := exists_greedy_flag_step E m (Nat.le_of_succ_le hm)
    E.greedy_flag_succ hm v hv_li hv_eq hv_min

/-- **Simultaneous Exact Attainment of Adelic Successive Minima**: every adelic Hermitian lattice
`E` admits `dim_K V` `K`-linearly independent sections attaining `E.adelicSuccessiveMin i`. -/
theorem exists_linearIndependent_supPlaceNorm_eq_adelicSuccessiveMin (E : HermitianLattice K V) :
    ∃ v : Fin (Module.finrank K V) → E.lattice,
      LinearIndependent K (fun j ↦ (v j : V)) ∧
      ∀ i : Fin (Module.finrank K V), E.supPlaceNorm (v i : V) = E.adelicSuccessiveMin i :=
  let ⟨v, hv_li, hv_eq, _⟩ := E.exists_greedy_flag_step (Module.finrank K V) le_rfl
  ⟨v, hv_li, hv_eq⟩

end SupNormAndMinima

section StructuralInvariance

variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

/-- Equivalence invariance of `adelicSuccessiveMin` under `comapEquiv`. -/
theorem adelicSuccessiveMin_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V)
    {i : Fin (Module.finrank K V)} {j : Fin (Module.finrank K W)} (hij : (i : ℕ) = (j : ℕ)) :
    (E.comapEquiv e).adelicSuccessiveMin j = E.adelicSuccessiveMin i := by
  have hji : (j : ℕ) + 1 = (i : ℕ) + 1 := by omega
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_li, hvn⟩ := E.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin i
    let w : Fin ((j : ℕ) + 1) → (E.comapEquiv e).lattice := fun k ↦
      ⟨e.symm (v (Fin.cast hji k) : V), by
        rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
          LinearEquiv.coe_coe, e.apply_symm_apply]; exact (v _).2⟩
    refine (E.comapEquiv e).adelicSuccessiveMin_le j (E.adelicSuccessiveMin_nonneg i) (v := w)
      (((LinearMap.linearIndependent_iff e.symm.toLinearMap
        (LinearMap.ker_eq_bot.mpr e.symm.injective)).mpr hv_li).comp (Fin.cast hji)
          (Fin.cast_injective hji)) fun k ↦ ?_
    change (E.comapEquiv e).supPlaceNorm (e.symm (v (Fin.cast hji k) : V)) ≤ _
    rw [supPlaceNorm_comapEquiv, e.apply_symm_apply]; exact hvn _
  · obtain ⟨w, hw_li, hwn⟩ :=
      (E.comapEquiv e).exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin j
    let v : Fin ((i : ℕ) + 1) → E.lattice := fun k ↦
      ⟨e (w (Fin.cast hji.symm k) : W), by
        set x : W := (w (Fin.cast hji.symm k)).1
        have hm : x ∈ (E.comapEquiv e).lattice := (w (Fin.cast hji.symm k)).2
        rwa [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
          LinearEquiv.coe_coe] at hm⟩
    exact E.adelicSuccessiveMin_le i ((E.comapEquiv e).adelicSuccessiveMin_nonneg j) (v := v)
      (((LinearMap.linearIndependent_iff e.toLinearMap
        (LinearMap.ker_eq_bot.mpr e.injective)).mpr hw_li).comp (Fin.cast hji.symm)
          (Fin.cast_injective hji.symm)) fun k ↦
      by simpa only [v, supPlaceNorm_comapEquiv] using hwn (Fin.cast hji.symm k)

/-- Contravariant lattice monotonicity: enlarging `E.lattice` under the same metric weakly
decreases every successive minimum. -/
theorem adelicSuccessiveMin_le_of_lattice_le {E₁ E₂ : HermitianLattice K V}
    (hm : E₁.metric = E₂.metric) (hle : E₁.lattice ≤ E₂.lattice)
    (i : Fin (Module.finrank K V)) :
    E₂.adelicSuccessiveMin i ≤ E₁.adelicSuccessiveMin i :=
  let ⟨v, hv_li, hvn⟩ := E₁.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin i
  E₂.adelicSuccessiveMin_le i (E₁.adelicSuccessiveMin_nonneg i)
    (v := fun k ↦ ⟨(v k : V), hle (v k).2⟩) hv_li fun k ↦
      (E₂.supPlaceNorm_le_iff _).mpr fun w ↦ by
        rw [← placeNorm_eq_of_metric_eq hm w (v k : V)]
        exact (E₁.placeNorm_le_supPlaceNorm w (v k : V)).trans (hvn k)

/-- Exact scaling homogeneity under uniform positive metric dilation:
$\lambda_i(c \cdot \overline{E}) = c \, \lambda_i(\overline{E})$. -/
theorem adelicSuccessiveMin_scaleMetric_const (E : HermitianLattice K V) {c : ℝ} (hc : 0 < c)
    (i : Fin (Module.finrank K V)) :
    (E.scaleMetric (fun _ ↦ c) (fun _ ↦ hc)).adelicSuccessiveMin i =
      c * E.adelicSuccessiveMin i := by
  let E' := E.scaleMetric (fun _ ↦ c) (fun _ ↦ hc)
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_li, hvn⟩ := E.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin i
    exact E'.adelicSuccessiveMin_le i (mul_nonneg hc.le (E.adelicSuccessiveMin_nonneg i))
      (v := fun k ↦ ⟨(v k : V), by rw [scaleMetric_lattice]; exact (v k).2⟩) hv_li fun k ↦ by
        change E'.supPlaceNorm (v k : V) ≤ _
        rw [supPlaceNorm_scaleMetric_const]; exact mul_le_mul_of_nonneg_left (hvn k) hc.le
  · rw [← le_div_iff₀' hc]
    obtain ⟨v, hv_li, hvn⟩ := E'.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin i
    exact E.adelicSuccessiveMin_le i (div_nonneg (E'.adelicSuccessiveMin_nonneg i) hc.le)
      (v := fun k ↦ ⟨(v k : V), by
        set x : V := (v k).1; have hx : x ∈ E'.lattice := (v k).2
        rwa [scaleMetric_lattice] at hx⟩)
      hv_li fun k ↦ (le_div_iff₀' hc).mpr
        (by simpa only [E', supPlaceNorm_scaleMetric_const] using hvn k)

/-- Placewise metric monotonicity: if $r_1(w) \le r_2(w)$ at every infinite place $w$, then
every adelic successive minimum is weakly smaller for $r_1$ than for $r_2$. -/
theorem adelicSuccessiveMin_scaleMetric_mono (E : HermitianLattice K V)
    {r₁ r₂ : InfinitePlace K → ℝ} (hr₁ : ∀ w, 0 < r₁ w) (hr₂ : ∀ w, 0 < r₂ w)
    (hle : ∀ w, r₁ w ≤ r₂ w) (i : Fin (Module.finrank K V)) :
    (E.scaleMetric r₁ hr₁).adelicSuccessiveMin i ≤
      (E.scaleMetric r₂ hr₂).adelicSuccessiveMin i := by
  let E₁ := E.scaleMetric r₁ hr₁; let E₂ := E.scaleMetric r₂ hr₂
  obtain ⟨v, hv_li, hvn⟩ := E₂.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin i
  refine E₁.adelicSuccessiveMin_le i (E₂.adelicSuccessiveMin_nonneg i)
    (v := fun k ↦ ⟨(v k : V), by
      set x : V := (v k).1; have hx : x ∈ E₂.lattice := (v k).2
      rw [scaleMetric_lattice]; rwa [scaleMetric_lattice] at hx⟩)
    hv_li fun k ↦ (E₁.supPlaceNorm_le_iff _).mpr fun w ↦ ?_
  change E₁.placeNorm w (v k : V) ≤ E₂.adelicSuccessiveMin i
  rw [placeNorm_scaleMetric]
  exact ((mul_le_mul_of_nonneg_right (hle w) (E.placeNorm_nonneg w _)).trans_eq
    (placeNorm_scaleMetric E r₂ hr₂ w (v k : V)).symm).trans
    ((E₂.placeNorm_le_supPlaceNorm w _).trans (hvn k))

/-- Subspace comparison: ambient successive minima are bounded above by subspace minima. -/
theorem adelicSuccessiveMin_le_subspace (E : HermitianLattice K V) (U : Submodule K V)
    (i : Fin (Module.finrank K U)) :
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    E.adelicSuccessiveMin ⟨i.1, lt_of_lt_of_le i.isLt (Submodule.finrank_le U)⟩ ≤
      (E.subspace U).adelicSuccessiveMin i := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  obtain ⟨u, hu_li, hun⟩ :=
    (E.subspace U).exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin i
  exact E.adelicSuccessiveMin_le _ ((E.subspace U).adelicSuccessiveMin_nonneg i)
    (v := fun k ↦ ⟨(u k : U).1, (E.mem_subspace_lattice U (u k : U)).mp (u k).2⟩)
    ((LinearMap.linearIndependent_iff U.subtype
      (LinearMap.ker_eq_bot.mpr U.subtype_injective)).mpr hu_li)
    fun k ↦ by simpa only [supPlaceNorm_subspace] using hun k

/-- Scalar transport bound between lattices sharing the same archimedean metric: if `a ≠ 0` and
`a • E₁.lattice ⊆ E₂.lattice`, then `λ_i(E₂) ≤ (max_w w(a)) * λ_i(E₁)`. -/
theorem adelicSuccessiveMin_le_of_smul_mem {E₁ E₂ : HermitianLattice K V}
    (hm : E₁.metric = E₂.metric) {a : K} (ha : a ≠ 0)
    (hsmul : ∀ v ∈ E₁.lattice, a • v ∈ E₂.lattice) (i : Fin (Module.finrank K V)) :
    E₂.adelicSuccessiveMin i ≤
      (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w a) *
        E₁.adelicSuccessiveMin i := by
  obtain ⟨v, hv_li, hvn⟩ := E₁.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin i
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w a
  have hM_nn : 0 ≤ M := let ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    (apply_nonneg w a).trans (Finset.le_sup' (fun u : InfinitePlace K ↦ u a) (Finset.mem_univ w))
  have hsmul_li : LinearIndependent K (fun k : Fin ((i : ℕ) + 1) ↦ a • (v k : V)) := by
    rw [Fintype.linearIndependent_iff] at hv_li ⊢; intro g hg
    refine hv_li g (smul_right_injective V ha ?_)
    dsimp only; rw [smul_zero, Finset.smul_sum]; simpa only [smul_comm a] using hg
  refine E₂.adelicSuccessiveMin_le i (mul_nonneg hM_nn (E₁.adelicSuccessiveMin_nonneg i))
    (v := fun k ↦ ⟨a • (v k : V), hsmul (v k : V) (v k).2⟩) hsmul_li fun k ↦
      (E₂.supPlaceNorm_le_iff _).mpr fun w ↦ ?_
  rw [← placeNorm_eq_of_metric_eq hm w _]
  exact ((E₁.placeNorm_le_supPlaceNorm w _).trans (E₁.supPlaceNorm_smul_le a (v k : V))).trans
    (mul_le_mul_of_nonneg_left (hvn k) hM_nn)

end StructuralInvariance

section AdelicMinkowskiSecond

variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

/-- Field-normalized Arakelov degree $[K:\mathbb{Q}]^{-1} \widehat{\deg}(\overline{E})$. -/
@[expose] def normArakelovDeg (E : HermitianLattice K V) : ℝ :=
  (1 / (Module.finrank ℚ K : ℝ)) * E.arakelovDeg

/-- Sum of logarithms of the adelic successive minima $\sum_i \log \lambda_i(\overline{E})$. -/
@[expose] def logMinimaSum (E : HermitianLattice K V) : ℝ :=
  ∑ i : Fin (Module.finrank K V), Real.log (E.adelicSuccessiveMin i)

/-- Unnormalized Minkowski defect $[K:\mathbb{Q}] \sum_i \log \lambda_i + \widehat{\deg}$. -/
@[expose] def minkowskiDefect (E : HermitianLattice K V) : ℝ :=
  (Module.finrank ℚ K : ℝ) * E.logMinimaSum + E.arakelovDeg

/-- Field-normalized Minkowski defect $\sum_i \log \lambda_i + \widehat{\deg}_K$. -/
@[expose] def normMinkowskiDefect (E : HermitianLattice K V) : ℝ :=
  E.logMinimaSum + E.normArakelovDeg

/-- Exact scaling relation between `normMinkowskiDefect` and `minkowskiDefect`. -/
lemma normMinkowskiDefect_eq_inv_mul (E : HermitianLattice K V) :
    E.normMinkowskiDefect = (1 / (Module.finrank ℚ K : ℝ)) * E.minkowskiDefect := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [normMinkowskiDefect, minkowskiDefect, normArakelovDeg]; field_simp [hd]

/-- **Multiplicative Lower Bound (Adelic Hadamard Inequality)**:
$\exp(-\widehat{\deg}(\overline{E})) \le
\prod_{i=0}^{r-1} \lambda_i(\overline{E})^{[K:\mathbb{Q}]}$. -/
theorem exp_neg_arakelovDeg_le_prod_adelicSuccessiveMin_pow (E : HermitianLattice K V) :
    Real.exp (-E.arakelovDeg) ≤
      ∏ i : Fin (Module.finrank K V), E.adelicSuccessiveMin i ^ Module.finrank ℚ K := by
  rcases Nat.eq_zero_or_pos (Module.finrank K V) with h0 | hrk
  · have : IsEmpty (Fin (Module.finrank K V)) := by rw [h0]; infer_instance
    rw [Finset.prod_of_isEmpty, E.arakelovDeg_of_rank_zero (by rw [E.rank_def, h0]), neg_zero,
      Real.exp_zero]
  · have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have _ : Nonempty (Fin (Module.finrank K V)) := ⟨⟨0, hrk⟩⟩
    obtain ⟨v, hv_li, hv_eq⟩ := E.exists_linearIndependent_supPlaceNorm_eq_adelicSuccessiveMin
    let b : Module.Basis (Fin (Module.finrank K V)) K V :=
      basisOfLinearIndependentOfCardEqFinrank hv_li (Fintype.card_fin _)
    have hb : ∀ i, b i = (v i : V) := fun i ↦ by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hhad := covolume_le_prod_placeNorm_of_basis (Module.finrank K V) E b
      (fun i ↦ by rw [hb i]; exact (v i).2)
    have hΔ : (0 : ℝ) < Real.sqrt |(NumberField.discr K : ℝ)| ^ Module.finrank K V :=
      pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K))) _
    have hprod_le :
        (∏ i : Fin (Module.finrank K V), ∏ w : InfinitePlace K, E.placeNorm w (b i) ^ w.mult) ≤
          ∏ i : Fin (Module.finrank K V), E.adelicSuccessiveMin i ^ Module.finrank ℚ K :=
      Finset.prod_le_prod₀
        (fun i _ ↦ Finset.prod_nonneg fun w _ ↦ pow_nonneg (E.placeNorm_nonneg w _) _)
        fun i _ ↦ by rw [hb i, ← hv_eq i]; exact E.prod_placeNorm_le_supPlaceNorm_pow (v i : V)
    refine le_of_mul_le_mul_left ?_ hΔ
    exact (show Real.sqrt |(NumberField.discr K : ℝ)| ^ Module.finrank K V *
        Real.exp (-E.arakelovDeg) = E.covolume by
      rw [E.covolume_eq_exp_neg_arakelovDeg, E.rank_def, mul_comm]) ▸
      hhad.trans (mul_le_mul_of_nonneg_left hprod_le hΔ.le)

/-- **Multiplicative Upper Bound (Adelic Minkowski Second Theorem / Bombieri–Vaaler)**:
$\prod_{i=0}^{r-1} \lambda_i(\overline{E})^{[K:\mathbb{Q}]} \le
\frac{2^{[K:\mathbb{Q}] r}}{P_{K, r}} \exp(-\widehat{\deg}(\overline{E}))
\lvert \Delta_K \rvert^{r/2}$. -/
theorem prod_adelicSuccessiveMin_pow_le (E : HermitianLattice K V) :
    (∏ i : Fin (Module.finrank K V), E.adelicSuccessiveMin i ^ Module.finrank ℚ K) ≤
      2 ^ (Module.finrank ℚ K * E.rank) / polydiscVolumeFactor K E.rank *
        Real.exp (-E.arakelovDeg) * |(NumberField.discr K : ℝ)| ^ ((E.rank : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos (Module.finrank K V) with h0 | hrk
  · have : IsEmpty (Fin (Module.finrank K V)) := by rw [h0]; infer_instance
    have hr0 : E.rank = 0 := by rw [E.rank_def, h0]
    rw [Finset.prod_of_isEmpty, E.arakelovDeg_of_rank_zero hr0, hr0]; simp
  · obtain ⟨v0, hv0_li, hsup0⟩ := E.exists_linearIndependent_smallSections_prod_supNorm_le
      (by rw [E.rank_def]; exact hrk)
    let eR : Fin (Module.finrank K V) ≃ Fin E.rank := finCongr E.rank_def.symm
    let v : Fin (Module.finrank K V) → E.lattice := fun k ↦ v0 (eR k)
    have hv_li : LinearIndependent K (fun k ↦ (v k : V)) := hv0_li.comp eR eR.injective
    let f : Fin (Module.finrank K V) → ℝ := fun k ↦ E.supPlaceNorm (v k : V)
    let σ : Equiv.Perm (Fin (Module.finrank K V)) := Tuple.sort f
    have hle_each : ∀ i : Fin (Module.finrank K V), E.adelicSuccessiveMin i ≤ f (σ i) := fun i ↦
      E.adelicSuccessiveMin_le i (E.supPlaceNorm_nonneg _)
        ((hv_li.comp σ σ.injective).comp (Fin.castLE (Nat.succ_le_of_lt i.isLt))
          (Fin.castLE_injective _))
        fun j ↦ Tuple.monotone_sort f (show Fin.castLE _ j ≤ i from Nat.le_of_lt_succ j.isLt)
    have hcov : E.covolume =
        Real.exp (-E.arakelovDeg) * |(NumberField.discr K : ℝ)| ^ ((E.rank : ℝ) / 2) := by
      rw [E.covolume_eq_exp_neg_arakelovDeg, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (abs_nonneg _)]; congr 2; ring
    calc ∏ i : Fin (Module.finrank K V), E.adelicSuccessiveMin i ^ Module.finrank ℚ K
        ≤ ∏ i : Fin (Module.finrank K V), (f (σ i)) ^ Module.finrank ℚ K :=
          Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (E.adelicSuccessiveMin_nonneg i) _)
            fun i _ ↦ pow_le_pow_left₀ (E.adelicSuccessiveMin_nonneg i) (hle_each i) _
      _ = ∏ k : Fin E.rank, E.supPlaceNorm (v0 k : V) ^ Module.finrank ℚ K :=
          Fintype.prod_equiv (σ.trans eR) _ _ fun _ ↦ rfl
      _ ≤ 2 ^ (Module.finrank ℚ K * E.rank) / polydiscVolumeFactor K E.rank * E.covolume := hsup0
      _ = _ := by rw [hcov, mul_assoc]

/-- **Adelic Minkowski's Second Theorem (Unnormalized Bombieri–Vaaler Form)**:
$[K:\mathbb{Q}] \sum_{i=0}^{r-1} \log \lambda_i(\overline{E}) + \widehat{\deg}(\overline{E})
\in [0, c_{\mathrm{BV}}(K, r)]$. -/
theorem adelic_minkowski_second_theorem (E : HermitianLattice K V) :
    (Module.finrank ℚ K : ℝ) *
        (∑ i : Fin (Module.finrank K V), Real.log (E.adelicSuccessiveMin i)) +
      E.arakelovDeg ∈ Set.Icc 0 (bombieriVaalerConstant K E.rank) := by
  have hprod_pos : 0 < ∏ i : Fin (Module.finrank K V),
      E.adelicSuccessiveMin i ^ Module.finrank ℚ K :=
    Finset.prod_pos fun i _ ↦ pow_pos (E.adelicSuccessiveMin_pos i) _
  have hlog_prod :
      Real.log (∏ i : Fin (Module.finrank K V), E.adelicSuccessiveMin i ^ Module.finrank ℚ K) =
        (Module.finrank ℚ K : ℝ) *
          ∑ i : Fin (Module.finrank K V), Real.log (E.adelicSuccessiveMin i) := by
    rw [Real.log_prod fun i _ ↦ (pow_pos (E.adelicSuccessiveMin_pos i) _).ne']
    simp_rw [Real.log_pow]; rw [← Finset.mul_sum]
  constructor
  · have hlo := Real.log_le_log (Real.exp_pos _)
      E.exp_neg_arakelovDeg_le_prod_adelicSuccessiveMin_pow
    rw [Real.log_exp, hlog_prod] at hlo; linarith
  · have hhi := Real.log_le_log hprod_pos E.prod_adelicSuccessiveMin_pow_le
    rw [hlog_prod, show 2 ^ (Module.finrank ℚ K * E.rank) / polydiscVolumeFactor K E.rank *
        Real.exp (-E.arakelovDeg) * |(NumberField.discr K : ℝ)| ^ ((E.rank : ℝ) / 2) =
      Real.exp (bombieriVaalerConstant K E.rank - E.arakelovDeg) by
        rw [Real.exp_sub, exp_bombieriVaalerConstant, Real.exp_neg, div_eq_mul_inv]; ring,
      Real.log_exp] at hhi
    linarith

/-- **Adelic Minkowski's Second Theorem (Field-Normalized Bombieri–Vaaler Form)**:
$\sum_{i=0}^{r-1} \log \lambda_i(\overline{E}) + \widehat{\deg}_K(\overline{E})
\in [0, c_{K,\mathrm{BV}}(K, r)]$. -/
theorem adelic_minkowski_second_theorem_norm (E : HermitianLattice K V) :
    (∑ i : Fin (Module.finrank K V), Real.log (E.adelicSuccessiveMin i)) + E.normArakelovDeg ∈
      Set.Icc 0 (normBombieriVaalerConstant K E.rank) := by
  have hd : 0 ≤ (1 / (Module.finrank ℚ K : ℝ)) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  obtain ⟨hlo, hhi⟩ := E.adelic_minkowski_second_theorem
  change E.normMinkowskiDefect ∈ _
  rw [normMinkowskiDefect_eq_inv_mul, normBombieriVaalerConstant]
  exact ⟨mul_nonneg hd hlo, mul_le_mul_of_nonneg_left hhi hd⟩

/-- **Adelic Minkowski's Second Theorem (Field-Normalized Gaudron Form)**: for `0 < E.rank`,
$\sum_{i=0}^{r-1} \log \lambda_i(\overline{E}) + \widehat{\deg}_K(\overline{E}) \in
\bigl[0,\; \frac{r}{2}\log r + \frac{r}{2[K:\mathbb{Q}]}\log\lvert\Delta_K\rvert\bigr]$. -/
theorem adelic_minkowski_second_theorem_gaudron (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    (∑ i : Fin (Module.finrank K V), Real.log (E.adelicSuccessiveMin i)) + E.normArakelovDeg ∈
      Set.Icc 0 (normGaudronConstant K E.rank) :=
  let ⟨hlo, hhi⟩ := E.adelic_minkowski_second_theorem_norm
  ⟨hlo, hhi.trans (normBombieriVaalerConstant_le_gaudron K hrk)⟩

/-- **Adelic Minkowski's Second Theorem (Unnormalized Gaudron Form)**: for `0 < E.rank`,
$[K:\mathbb{Q}] \sum_{i=0}^{r-1} \log \lambda_i(\overline{E}) + \widehat{\deg}(\overline{E}) \in
\bigl[0,\; \frac{[K:\mathbb{Q}] r}{2}\log r + \frac{r}{2}\log\lvert\Delta_K\rvert\bigr]$. -/
theorem adelic_minkowski_second_theorem_gaudron_unnorm (E : HermitianLattice K V)
    (hrk : 0 < E.rank) :
    (Module.finrank ℚ K : ℝ) *
        (∑ i : Fin (Module.finrank K V), Real.log (E.adelicSuccessiveMin i)) +
      E.arakelovDeg ∈ Set.Icc 0 (gaudronConstant K E.rank) :=
  let ⟨hlo, hhi⟩ := E.adelic_minkowski_second_theorem
  ⟨hlo, hhi.trans (bombieriVaalerConstant_le_gaudron K hrk)⟩

/-- Scaling invariance of `minkowskiDefect` under uniform positive metric dilation. -/
theorem minkowskiDefect_scaleMetric_const (E : HermitianLattice K V) {c : ℝ} (hc : 0 < c) :
    (E.scaleMetric (fun _ ↦ c) (fun _ ↦ hc)).minkowskiDefect = E.minkowskiDefect := by
  rw [minkowskiDefect, minkowskiDefect, logMinimaSum, logMinimaSum, arakelovDeg_scaleMetric]
  have hsum : ∑ i : Fin (Module.finrank K V),
      Real.log ((E.scaleMetric (fun _ ↦ c) (fun _ ↦ hc)).adelicSuccessiveMin i) =
      (E.rank : ℝ) * Real.log c +
        ∑ i : Fin (Module.finrank K V), Real.log (E.adelicSuccessiveMin i) := by
    simp_rw [adelicSuccessiveMin_scaleMetric_const,
      fun i ↦ Real.log_mul hc.ne' (E.adelicSuccessiveMin_pos i).ne', Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, E.rank_def]
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log c =
      (Module.finrank ℚ K : ℝ) * Real.log c := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  rw [hsum, hmult]; ring

/-- Scaling invariance of `normMinkowskiDefect` under uniform positive metric dilation. -/
theorem normMinkowskiDefect_scaleMetric_const (E : HermitianLattice K V) {c : ℝ} (hc : 0 < c) :
    (E.scaleMetric (fun _ ↦ c) (fun _ ↦ hc)).normMinkowskiDefect = E.normMinkowskiDefect := by
  rw [normMinkowskiDefect_eq_inv_mul, normMinkowskiDefect_eq_inv_mul,
    minkowskiDefect_scaleMetric_const]

/-- Equivalence invariance of `minkowskiDefect` along `e : W ≃ₗ[K] V`. -/
theorem minkowskiDefect_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    (E.comapEquiv e).minkowskiDefect = E.minkowskiDefect := by
  rw [minkowskiDefect, minkowskiDefect, logMinimaSum, logMinimaSum, arakelovDeg_comapEquiv]
  congr 2
  exact Fintype.sum_equiv (finCongr e.finrank_eq) _ _ fun j ↦ by
    rw [E.adelicSuccessiveMin_comapEquiv e (i := finCongr e.finrank_eq j) (j := j) rfl]

/-- Equivalence invariance of `normMinkowskiDefect` along `e : W ≃ₗ[K] V`. -/
theorem normMinkowskiDefect_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    (E.comapEquiv e).normMinkowskiDefect = E.normMinkowskiDefect := by
  rw [normMinkowskiDefect_eq_inv_mul, normMinkowskiDefect_eq_inv_mul, minkowskiDefect_comapEquiv]

end AdelicMinkowskiSecond

end HermitianLattice

section ExactFamiliesAndHexagonal

/-- Product-formula lower bound: any nonzero algebraic integer in `(trivial K).lattice` has
archimedean sup-norm at least `1`. -/
theorem one_le_sup_place_of_mem_trivial {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ∈ (HermitianLattice.trivial K).lattice) (hx0 : x ≠ 0) :
    1 ≤ Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w x := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w x
  have hM_nn : 0 ≤ M := let ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    (apply_nonneg w x).trans (Finset.le_sup' (fun u : InfinitePlace K ↦ u x) (Finset.mem_univ w))
  have htriv := (HermitianLattice.trivial K).exp_neg_arakelovDeg_le_prod_placeNorm_of_rank_one
    (by rw [HermitianLattice.rank_def, Module.finrank_self]) hx hx0
  rw [HermitianLattice.arakelovDeg_trivial, neg_zero, Real.exp_zero] at htriv
  have hpow : (1 : ℝ) ≤ M ^ Module.finrank ℚ K := by
    calc (1 : ℝ) ≤ ∏ w : InfinitePlace K, (HermitianLattice.trivial K).placeNorm w x ^ w.mult :=
          htriv
      _ = ∏ w : InfinitePlace K, w x ^ w.mult := Finset.prod_congr rfl fun w _ ↦ by
          rw [HermitianLattice.trivial_def, HermitianLattice.placeNorm_ofArakelovDivisor,
            ArakelovDivisor.zero_archNormAt]
      _ ≤ ∏ w : InfinitePlace K, M ^ w.mult := Finset.prod_le_prod₀
          (fun w _ ↦ pow_nonneg (apply_nonneg w x) _) fun w _ ↦ pow_le_pow_left₀
            (apply_nonneg w x) (Finset.le_sup' (fun u : InfinitePlace K ↦ u x) (Finset.mem_univ w))
            _
      _ = M ^ Module.finrank ℚ K := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  by_contra hlt; push Not at hlt
  linarith [pow_lt_one₀ hM_nn hlt (Module.finrank_pos (R := ℚ) (M := K)).ne']

private lemma one_mem_trivial_lattice (K : Type*) [Field K] [NumberField K] :
    (1 : K) ∈ (HermitianLattice.trivial K).lattice := by
  rw [HermitianLattice.trivial_def, HermitianLattice.ofArakelovDivisor_lattice,
    ArakelovDivisor.fractionalIdeal_zero, Units.val_one, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.mem_one_iff]
  exact ⟨1, by simp⟩

/-- Every adelic successive minimum of `standardLattice K n` equals `1`. -/
@[simp] theorem adelicSuccessiveMin_standardLattice (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (i : Fin (Module.finrank K (Fin n → K))) :
    (HermitianLattice.standardLattice K n).adelicSuccessiveMin i = 1 := by
  let S := HermitianLattice.standardLattice K n
  have hi_lt : (i : ℕ) < n := i.isLt.trans_eq (Module.finrank_fin_fun K)
  refine le_antisymm ?_ ?_
  · let e : Fin ((i : ℕ) + 1) → S.lattice := fun k ↦
      ⟨Pi.single ⟨k.1, lt_of_lt_of_le k.2 hi_lt⟩ (1 : K),
        (HermitianLattice.mem_standardLattice_lattice K n _).mpr fun j ↦ by
          by_cases hj : j = ⟨k.1, lt_of_lt_of_le k.2 hi_lt⟩
          · subst hj; exact ⟨1, by simp⟩
          · exact ⟨0, by simp [Pi.single_eq_of_ne hj]⟩⟩
    have he_li : LinearIndependent K (fun k : Fin ((i : ℕ) + 1) ↦ (e k : Fin n → K)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg k
      have hk := congrFun hg ⟨k.1, lt_of_lt_of_le k.2 hi_lt⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by
            simp [e, Pi.single_eq_of_ne (show (⟨k.1, _⟩ : Fin n) ≠ ⟨j.1, _⟩ from
              fun h ↦ hj (Fin.ext (congrArg Fin.val h).symm))])
          (fun h ↦ absurd (Finset.mem_univ k) h)] at hk
      simpa [e] using hk
    refine S.adelicSuccessiveMin_le i zero_le_one he_li fun k ↦
      (S.supPlaceNorm_le_iff _).mpr fun w ↦ by
        have hsq : S.placeNorm w (e k : Fin n → K) ^ 2 = 1 := by
          rw [HermitianLattice.placeNorm_standardLattice_sq,
            Finset.sum_eq_single (⟨k.1, lt_of_lt_of_le k.2 hi_lt⟩ : Fin n)
              (fun j _ hj ↦ by simp [e, Pi.single_eq_of_ne hj])
              (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [e]
        nlinarith [S.placeNorm_nonneg w (e k : Fin n → K)]
  · have hpos : 0 < Module.finrank K (Fin n → K) := Nat.pos_of_ne_zero (Fin.pos i).ne'
    refine le_trans ?_ (S.monotone_adelicSuccessiveMin (show ⟨0, hpos⟩ ≤ i from Nat.zero_le _))
    obtain ⟨v, hvL, hv0, hvn⟩ :=
      (S.adelicSuccessiveMin_zero_le_iff hpos (S.adelicSuccessiveMin_nonneg ⟨0, hpos⟩)).mp le_rfl
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, v j ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
    obtain ⟨a, ha⟩ := (HermitianLattice.mem_standardLattice_lattice K n v).mp hvL j₀
    refine (one_le_sup_place_of_mem_trivial (by
        rw [HermitianLattice.trivial_def, HermitianLattice.ofArakelovDivisor_lattice,
          ArakelovDivisor.fractionalIdeal_zero, Units.val_one, FractionalIdeal.mem_coeToSubmodule,
          FractionalIdeal.mem_one_iff]; exact ⟨a, ha⟩) hj₀).trans
      ((Finset.sup'_le _ _ fun w _ ↦ ((sq_le_sq₀ (apply_nonneg w (v j₀))
        (S.placeNorm_nonneg w v)).mp <| by
          rw [HermitianLattice.placeNorm_standardLattice_sq]
          exact Finset.single_le_sum (f := fun j : Fin n ↦ w (v j) ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j₀)).trans (S.placeNorm_le_supPlaceNorm w v)).trans hvn)

/-- Nonnegativity of `bombieriVaalerConstant K r` for every number field `K` and rank `r`. -/
theorem bombieriVaalerConstant_nonneg (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    0 ≤ bombieriVaalerConstant K r := by
  obtain ⟨hlo, hhi⟩ := (HermitianLattice.standardLattice K r).adelic_minkowski_second_theorem
  rw [show (HermitianLattice.standardLattice K r).rank = r by
    rw [HermitianLattice.rank_def, Module.finrank_fin_fun]] at hhi
  exact hlo.trans hhi

/-- Exact adelic successive minimum of `ozBundle lambda` equals `Real.exp (-lambda)`. -/
@[simp] theorem adelicSuccessiveMin_ozBundle (lambda : ℝ) (i : Fin (Module.finrank ℚ ℚ)) :
    (ozBundle lambda).adelicSuccessiveMin i = Real.exp (-lambda) := by
  have hi0 : i = ⟨0, by rw [Module.finrank_self]; decide⟩ :=
    Fin.ext (by change (i : ℕ) = 0; have h : (i : ℕ) < 1 := i.isLt.trans_eq (Module.finrank_self ℚ)
                omega)
  subst hi0; refine le_antisymm ?_ ?_
  · rw [(ozBundle lambda).adelicSuccessiveMin_zero_le_iff _ (Real.exp_pos _).le]
    exact ⟨1, (mem_ozBundle_lattice lambda 1).mpr ⟨1, by norm_num⟩, one_ne_zero,
      ((ozBundle lambda).supPlaceNorm_le_iff 1).mpr fun w ↦ by rw [placeNorm_ozBundle]; norm_num⟩
  · obtain ⟨v, hvL, hv0, hvn⟩ := ((ozBundle lambda).adelicSuccessiveMin_zero_le_iff _
      ((ozBundle lambda).adelicSuccessiveMin_nonneg _)).mp le_rfl
    obtain ⟨a, ha⟩ := (mem_ozBundle_lattice lambda v).mp hvL
    have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
      exact_mod_cast Int.one_le_abs (fun h ↦ hv0 (by rw [← ha, h, Int.cast_zero]))
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
    have hle := ((ozBundle lambda).placeNorm_le_supPlaceNorm w v).trans hvn
    rw [placeNorm_ozBundle, ← ha, show ((|((a : ℚ))| : ℚ) : ℝ) = |(a : ℝ)| by push_cast; rfl] at hle
    nlinarith [Real.exp_pos (-lambda)]

private lemma diagRankTwo_placeNorm_sq (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (w : InfinitePlace K) (x y : K) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).placeNorm w (x, y) ^ 2 = (r₁ * w x) ^ 2 + (r₂ * w y) ^ 2 := by
  rw [diagRankTwo_def, HermitianLattice.placeNorm_orthSum_sq,
    HermitianLattice.placeNorm_scaleMetric, HermitianLattice.placeNorm_scaleMetric,
    HermitianLattice.trivial_def, HermitianLattice.placeNorm_ofArakelovDivisor,
    ArakelovDivisor.zero_archNormAt, HermitianLattice.placeNorm_ofArakelovDivisor,
    ArakelovDivisor.zero_archNormAt]

private lemma mem_diagRankTwo_lattice (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (p : K × K) :
    p ∈ (diagRankTwo K r₁ r₂ hr₁ hr₂).lattice ↔
      p.1 ∈ (HermitianLattice.trivial K).lattice ∧ p.2 ∈ (HermitianLattice.trivial K).lattice := by
  rw [diagRankTwo_def, HermitianLattice.orthSum_lattice, Submodule.mem_prod,
    HermitianLattice.scaleMetric_lattice, HermitianLattice.scaleMetric_lattice]

private lemma diagRankTwo_coord_le_sup {K : Type*} [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (p : K × K) :
    r₁ * (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w p.1) ≤
        (diagRankTwo K r₁ r₂ hr₁ hr₂).supPlaceNorm p ∧
      r₂ * (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w p.2) ≤
        (diagRankTwo K r₁ r₂ hr₁ hr₂).supPlaceNorm p := by
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  refine ⟨(le_div_iff₀' hr₁).mp (Finset.sup'_le _ _ fun w _ ↦ (le_div_iff₀' hr₁).mpr <|
      (show r₁ * w p.1 ≤ E.placeNorm w p by
        nlinarith [diagRankTwo_placeNorm_sq K hr₁ hr₂ w p.1 p.2, sq_nonneg (r₂ * w p.2),
          E.placeNorm_nonneg w p, mul_nonneg hr₁.le (apply_nonneg w p.1)]).trans
        (E.placeNorm_le_supPlaceNorm w p)),
    (le_div_iff₀' hr₂).mp (Finset.sup'_le _ _ fun w _ ↦ (le_div_iff₀' hr₂).mpr <|
      (show r₂ * w p.2 ≤ E.placeNorm w p by
        nlinarith [diagRankTwo_placeNorm_sq K hr₁ hr₂ w p.1 p.2, sq_nonneg (r₁ * w p.1),
          E.placeNorm_nonneg w p, mul_nonneg hr₂.le (apply_nonneg w p.2)]).trans
        (E.placeNorm_le_supPlaceNorm w p))⟩

/-- Exact first adelic successive minimum of `diagRankTwo K r₁ r₂ hr₁ hr₂` (`r₁ ≤ r₂`):
$\lambda_0 = r_1$. -/
theorem adelicSuccessiveMin_diagRankTwo_zero (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hle : r₁ ≤ r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).adelicSuccessiveMin
        ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = r₁ := by
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  have hrk : 0 < Module.finrank K (K × K) := by
    rw [Module.finrank_prod, Module.finrank_self]; decide
  refine le_antisymm ?_ ?_
  · rw [E.adelicSuccessiveMin_zero_le_iff hrk hr₁.le]
    refine ⟨(1, 0), (mem_diagRankTwo_lattice K hr₁ hr₂ (1, 0)).mpr
        ⟨one_mem_trivial_lattice K, Submodule.zero_mem _⟩, by simp,
      (E.supPlaceNorm_le_iff _).mpr fun w ↦ ?_⟩
    have hsq := diagRankTwo_placeNorm_sq K hr₁ hr₂ w 1 0
    simp only [map_one, mul_one, map_zero, mul_zero, zero_pow two_ne_zero, add_zero] at hsq
    nlinarith [E.placeNorm_nonneg w (1, 0)]
  · obtain ⟨p, hpL, hp0, hpn⟩ :=
      (E.adelicSuccessiveMin_zero_le_iff hrk (E.adelicSuccessiveMin_nonneg ⟨0, hrk⟩)).mp le_rfl
    obtain ⟨hp1, hp2⟩ := (mem_diagRankTwo_lattice K hr₁ hr₂ p).mp hpL
    by_cases hx : p.1 = 0
    · exact (hle.trans (le_mul_of_one_le_right hr₂.le
        (one_le_sup_place_of_mem_trivial hp2 fun h ↦ hp0 (Prod.ext hx h)))).trans
          ((diagRankTwo_coord_le_sup hr₁ hr₂ p).2.trans hpn)
    · exact (le_mul_of_one_le_right hr₁.le (one_le_sup_place_of_mem_trivial hp1 hx)).trans
        ((diagRankTwo_coord_le_sup hr₁ hr₂ p).1.trans hpn)

/-- Exact second adelic successive minimum of `diagRankTwo K r₁ r₂ hr₁ hr₂` (`r₁ ≤ r₂`):
$\lambda_1 = r_2$. -/
theorem adelicSuccessiveMin_diagRankTwo_one (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hle : r₁ ≤ r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).adelicSuccessiveMin
        ⟨1, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = r₂ := by
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  have hrk : 1 < Module.finrank K (K × K) := by
    rw [Module.finrank_prod, Module.finrank_self]; decide
  refine le_antisymm ?_ ?_
  · let b : Fin 2 → E.lattice :=
      ![⟨(1, 0), (mem_diagRankTwo_lattice K hr₁ hr₂ (1, 0)).mpr
            ⟨one_mem_trivial_lattice K, Submodule.zero_mem _⟩⟩,
        ⟨(0, 1), (mem_diagRankTwo_lattice K hr₁ hr₂ (0, 1)).mpr
            ⟨Submodule.zero_mem _, one_mem_trivial_lattice K⟩⟩]
    have hb_li : LinearIndependent K (fun j ↦ (b j : K × K)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      intro j; fin_cases j <;> [simpa [b] using congrArg Prod.fst hg;
        simpa [b] using congrArg Prod.snd hg]
    refine E.adelicSuccessiveMin_le ⟨1, hrk⟩ hr₂.le hb_li fun j ↦
      (E.supPlaceNorm_le_iff _).mpr fun w ↦ ?_
    fin_cases j
    · change E.placeNorm w (1, 0) ≤ r₂
      have hsq := diagRankTwo_placeNorm_sq K hr₁ hr₂ w 1 0
      simp only [map_one, mul_one, map_zero, mul_zero, zero_pow two_ne_zero, add_zero] at hsq
      nlinarith [E.placeNorm_nonneg w (1, 0)]
    · change E.placeNorm w (0, 1) ≤ r₂
      have hsq := diagRankTwo_placeNorm_sq K hr₁ hr₂ w 0 1
      simp only [map_one, mul_one, map_zero, mul_zero, zero_pow two_ne_zero, zero_add] at hsq
      nlinarith [E.placeNorm_nonneg w (0, 1)]
  · obtain ⟨v, hv_li, hvn⟩ :=
      E.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin ⟨1, hrk⟩
    have ⟨j₀, hj₀⟩ : ∃ j : Fin 2, (v j : K × K).2 ≠ 0 := by
      by_contra hall; push Not at hall
      have hle2 := Submodule.finrank_mono (show Submodule.span K (Set.range fun j : Fin 2 ↦
          (v j : K × K)) ≤ LinearMap.range (LinearMap.inl K K K) from
        Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦
          ⟨(v j : K × K).1, Prod.ext rfl (hall j).symm⟩))
      rw [finrank_span_eq_card hv_li, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
        Module.finrank_self] at hle2
      simp only [Fintype.card_fin] at hle2; omega
    have hp2 := ((mem_diagRankTwo_lattice K hr₁ hr₂ (v j₀ : K × K)).mp (v j₀).2).2
    exact (le_mul_of_one_le_right hr₂.le (one_le_sup_place_of_mem_trivial hp2 hj₀)).trans
      ((diagRankTwo_coord_le_sup hr₁ hr₂ (v j₀ : K × K)).2.trans (hvn j₀))

/-- Exact vanishing of `minkowskiDefect` on every `diagRankTwo K r₁ r₂ hr₁ hr₂` (`r₁ ≤ r₂`). -/
theorem minkowskiDefect_diagRankTwo (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hle : r₁ ≤ r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).minkowskiDefect = 0 := by
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  have hdim : Module.finrank K (K × K) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  let e2 : Fin 2 ≃ Fin (Module.finrank K (K × K)) := finCongr hdim.symm
  have hsum : E.logMinimaSum = Real.log r₁ + Real.log r₂ := by
    rw [HermitianLattice.logMinimaSum, ← Fintype.sum_equiv e2 _ _ fun _ ↦ rfl, Fin.sum_univ_two,
      show e2 0 = ⟨0, by rw [hdim]; decide⟩ from Fin.ext rfl,
      show e2 1 = ⟨1, by rw [hdim]; decide⟩ from Fin.ext rfl,
      adelicSuccessiveMin_diagRankTwo_zero K hr₁ hr₂ hle,
      adelicSuccessiveMin_diagRankTwo_one K hr₁ hr₂ hle]
  rw [HermitianLattice.minkowskiDefect, hsum, arakelovDeg_diagRankTwo]; ring

private lemma rat_nrPlaces : nrRealPlaces ℚ = 1 ∧ nrComplexPlaces ℚ = 0 := by
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank (K := ℚ)
  rw [Module.finrank_self] at hsum; omega

private lemma rat_not_isComplex (w : {w : InfinitePlace ℚ // w.IsComplex}) : False := by
  have hsum : ∑ u : InfinitePlace ℚ, u.mult = 1 := by
    rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
  have hw_le := Finset.single_le_sum (f := fun u : InfinitePlace ℚ ↦ u.mult)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w.1)
  have hm : w.1.mult = 2 := InfinitePlace.mult_isComplex w; omega

private def hexCoord (w : {w : InfinitePlace ℚ // w.IsReal})
    (x : PlaceFiber (w.1.embedding_of_isReal w.2) (ℚ × ℚ)) : ℝ × ℝ :=
  (placeFiberSelf (w.1.embedding_of_isReal w.2) (placeFiberProd _ x).1,
   placeFiberSelf (w.1.embedding_of_isReal w.2) (placeFiberProd _ x).2)

private lemma hexCoord_tmul (w : {w : InfinitePlace ℚ // w.IsReal}) (p : ℚ × ℚ) :
    hexCoord w ((1 : _) ⊗ₜ[ℚ] p) = ((p.1 : ℝ), (p.2 : ℝ)) := by
  rcases p with ⟨x, y⟩
  have hrat : ∀ q : ℚ, (w.1.embedding_of_isReal w.2) q = (q : ℝ) := fun q ↦ by
    simpa only [Rat.cast_id] using map_ratCast (w.1.embedding_of_isReal w.2) q
  simp only [hexCoord, placeFiberProd_tmul, placeFiberSelf_tmul, ScalarLift.val_one, one_mul, hrat]

/-- The hexagonal ($A_2$) rank-2 Hermitian lattice over $\mathbb{Q}$, with underlying lattice
$\mathbb{Z}^2 \subset \mathbb{Q}^2$ and Gram matrix $\begin{pmatrix} 1 & 1/2 \\ 1/2 & 1
\end{pmatrix}$ at the real place. -/
def hexagonalRatRankTwo : HermitianLattice ℚ (ℚ × ℚ) where
  lattice := ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).lattice
  isLattice := ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).isLattice
  metric :=
    { realCore := fun w ↦
        { inner := fun x y ↦
            let a := hexCoord w x; let b := hexCoord w y
            a.1 * b.1 + (1 / 2 : ℝ) * (a.1 * b.2 + a.2 * b.1) + a.2 * b.2
          conj_inner_symm := fun _ _ ↦ by dsimp only; simp only [conj_trivial]; ring
          re_inner_nonneg := fun x ↦ by
            dsimp only; simp only [RCLike.re_to_real]
            nlinarith [sq_nonneg ((hexCoord w x).1 + (1 / 2 : ℝ) * (hexCoord w x).2),
              sq_nonneg ((hexCoord w x).2)]
          add_left := fun _ _ _ ↦ by
            dsimp only [hexCoord]; simp only [map_add, Prod.fst_add, Prod.snd_add]; ring
          smul_left := fun _ _ _ ↦ by
            dsimp only [hexCoord]; simp only [map_smul, Prod.smul_fst, Prod.smul_snd]; simp; ring
          definite := fun x hx ↦ by
            dsimp only at hx
            have h2 : (hexCoord w x).2 = 0 := by
              nlinarith [sq_nonneg ((hexCoord w x).1 + (1 / 2 : ℝ) * (hexCoord w x).2),
                sq_nonneg ((hexCoord w x).2)]
            have h1 : (hexCoord w x).1 = 0 := by nlinarith [sq_nonneg ((hexCoord w x).1), h2]
            exact (placeFiberProd _).injective (Prod.ext
              ((placeFiberSelf _).injective (by simpa [hexCoord] using h1))
              ((placeFiberSelf _).injective (by simpa [hexCoord] using h2))) }
      complexCore := fun w ↦ False.elim (rat_not_isComplex w) }

/-- Rank of `hexagonalRatRankTwo` is `2`. -/
@[simp] theorem rank_hexagonalRatRankTwo : hexagonalRatRankTwo.rank = 2 := by
  rw [HermitianLattice.rank_def, Module.finrank_prod, Module.finrank_self]

/-- Underlying `ℤ`-lattice membership for `hexagonalRatRankTwo`. -/
theorem mem_hexagonalRatRankTwo_lattice (p : ℚ × ℚ) :
    p ∈ hexagonalRatRankTwo.lattice ↔ (∃ a : ℤ, (a : ℚ) = p.1) ∧ (∃ b : ℤ, (b : ℚ) = p.2) := by
  have htriv : ∀ q : ℚ, q ∈ (HermitianLattice.trivial ℚ).lattice ↔ ∃ a : ℤ, (a : ℚ) = q :=
    fun q ↦ by
      rw [HermitianLattice.trivial_def, HermitianLattice.ofArakelovDivisor_lattice,
        ArakelovDivisor.fractionalIdeal_zero, Units.val_one, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.mem_one_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ let ⟨a, ha⟩ :=
          (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp x.2; ⟨a, ha.trans hx⟩,
        fun ⟨a, ha⟩ ↦ ⟨(a : 𝓞 ℚ), (map_intCast _ a).trans ha⟩⟩
  change p ∈ ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).lattice ↔ _
  rw [HermitianLattice.orthSum_lattice, Submodule.mem_prod, htriv, htriv]

/-- Exact squared archimedean norm on `hexagonalRatRankTwo`: `‖(x, y)‖_w² = x² + xy + y²`. -/
theorem placeNorm_hexagonalRatRankTwo_sq (w : InfinitePlace ℚ) (p : ℚ × ℚ) :
    hexagonalRatRankTwo.placeNorm w p ^ 2 =
      (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
  have hw : w.IsReal := by
    by_contra h; exact rat_not_isComplex ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩
  rw [hexagonalRatRankTwo.placeNorm_of_isReal hw, norm_sq_eq_re_inner (𝕜 := ℝ),
    RCLike.re_to_real, ArchRealFiber.inner_of_eq]
  change let a := hexCoord ⟨w, hw⟩ ((1 : _) ⊗ₜ[ℚ] p)
    a.1 * a.1 + (1 / 2 : ℝ) * (a.1 * a.2 + a.2 * a.1) + a.2 * a.2 = _
  dsimp only; rw [hexCoord_tmul]; ring

/-- Exact ambient inner product on `hexagonalRatRankTwo`. -/
lemma inner_archEmbed_hexagonalRatRankTwo (p q : ℚ × ℚ) :
    inner ℝ (hexagonalRatRankTwo.archEmbed p) (hexagonalRatRankTwo.archEmbed q) =
      (p.1 : ℝ) * (q.1 : ℝ) + (1 / 2 : ℝ) * ((p.1 : ℝ) * (q.2 : ℝ) + (p.2 : ℝ) * (q.1 : ℝ)) +
        (p.2 : ℝ) * (q.2 : ℝ) := by
  classical
  have hall_real : ∀ w : InfinitePlace ℚ, w.IsReal := fun w ↦ by
    by_contra h; exact rat_not_isComplex ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩
  have hcard : Fintype.card (InfinitePlace ℚ) = 1 := by
    have hsum : ∑ u : InfinitePlace ℚ, u.mult = 1 := by
      rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
    rw [Finset.sum_congr rfl fun u _ ↦ InfinitePlace.mult_isReal ⟨u, hall_real u⟩,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum; exact hsum
  obtain ⟨w0, hw0⟩ := Fintype.card_eq_one_iff.mp hcard
  let w₀ : {w : InfinitePlace ℚ // w.IsReal} := ⟨w0, hall_real w0⟩
  rw [ambientArchSpace.inner_eq,
    Finset.sum_eq_zero (s := Finset.univ) (fun w _ ↦ False.elim (rat_not_isComplex w)), add_zero,
    Finset.sum_eq_single w₀ (fun w _ hne ↦ absurd (Subtype.ext (hw0 w.1)) hne)
      (fun h ↦ absurd (Finset.mem_univ w₀) h),
    HermitianLattice.archEmbed_realPart, HermitianLattice.archEmbed_realPart,
    ArchRealFiber.inner_of_eq]
  change let a := hexCoord w₀ ((1 : _) ⊗ₜ[ℚ] p); let b := hexCoord w₀ ((1 : _) ⊗ₜ[ℚ] q)
    a.1 * b.1 + (1 / 2 : ℝ) * (a.1 * b.2 + a.2 * b.1) + a.2 * b.2 = _
  dsimp only; rw [hexCoord_tmul, hexCoord_tmul]

/-- Exact covolume of `hexagonalRatRankTwo` equals `√3 / 2`. -/
@[simp] theorem covolume_hexagonalRatRankTwo : hexagonalRatRankTwo.covolume = Real.sqrt 3 / 2 := by
  let f : (Fin 2 → ℤ) →ₗ[ℤ] hexagonalRatRankTwo.lattice :=
    { toFun := fun z ↦ ⟨((z 0 : ℚ), (z 1 : ℚ)),
        (mem_hexagonalRatRankTwo_lattice _).mpr ⟨⟨z 0, rfl⟩, ⟨z 1, rfl⟩⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hbij : Function.Bijective f :=
    ⟨fun _ _ hab ↦ funext fun i ↦ by
        fin_cases i <;> [exact Int.cast_injective (α := ℚ) (congrArg (fun x : _ ↦ x.1.1) hab);
          exact Int.cast_injective (α := ℚ) (congrArg (fun x : _ ↦ x.1.2) hab)],
     fun v ↦ let ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_hexagonalRatRankTwo_lattice v.1).mp v.2
       ⟨![a, b], Subtype.ext (Prod.ext ha hb)⟩⟩
  let b : Module.Basis (Fin 2) ℤ hexagonalRatRankTwo.realLattice :=
    (Pi.basisFun ℤ (Fin 2)).map
      ((LinearEquiv.ofBijective f hbij).trans hexagonalRatRankTwo.archEmbedEquivRealLattice)
  have hsq : hexagonalRatRankTwo.covolume ^ 2 = 3 / 4 := by
    rw [HermitianLattice.covolume_def, HermitianLattice.ambientVolume_def,
      ZLattice.covolume_sq_eq_det_gram hexagonalRatRankTwo.realLattice b, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, b, f, Module.Basis.map_apply, Pi.basisFun_apply,
      LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
      HermitianLattice.archEmbedEquivRealLattice_apply, inner_archEmbed_hexagonalRatRankTwo]
    norm_num
  nlinarith [hsq, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), hexagonalRatRankTwo.covolume_pos,
    Real.sqrt_nonneg 3]

/-- Exact Arakelov degree of `hexagonalRatRankTwo`: $\frac{1}{2} \log(4/3) > 0$. -/
@[simp] theorem arakelovDeg_hexagonalRatRankTwo :
    hexagonalRatRankTwo.arakelovDeg = (1 / 2 : ℝ) * Real.log (4 / 3) := by
  rw [HermitianLattice.arakelovDeg_def, HermitianLattice.chiHat_def, covolume_hexagonalRatRankTwo,
    NumberField.discr_rat, Int.cast_one, abs_one, Real.log_one, mul_zero, mul_zero, add_zero,
    Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' two_ne_zero, Real.log_sqrt (by norm_num),
    Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num; ring

/-- Exact adelic successive minima of `hexagonalRatRankTwo`: both `λ₀` and `λ₁` equal `1`. -/
@[simp]
theorem adelicSuccessiveMin_hexagonalRatRankTwo (i : Fin (Module.finrank ℚ (ℚ × ℚ))) :
    hexagonalRatRankTwo.adelicSuccessiveMin i = 1 := by
  have hdim : Module.finrank ℚ (ℚ × ℚ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  refine le_antisymm ?_ ?_
  · refine (hexagonalRatRankTwo.monotone_adelicSuccessiveMin
      (show i ≤ ⟨1, by rw [hdim]; decide⟩ from Nat.le_of_lt_succ (i.isLt.trans_eq hdim))).trans ?_
    let b : Fin 2 → hexagonalRatRankTwo.lattice :=
      ![⟨(1, 0), (mem_hexagonalRatRankTwo_lattice (1, 0)).mpr ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩⟩,
        ⟨(0, 1), (mem_hexagonalRatRankTwo_lattice (0, 1)).mpr ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩⟩]
    have hb_li : LinearIndependent ℚ (fun j ↦ (b j : ℚ × ℚ)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      intro j; fin_cases j <;> [simpa [b] using congrArg Prod.fst hg;
        simpa [b] using congrArg Prod.snd hg]
    refine hexagonalRatRankTwo.adelicSuccessiveMin_le ⟨1, by rw [hdim]; decide⟩ zero_le_one hb_li
      fun j ↦ (hexagonalRatRankTwo.supPlaceNorm_le_iff _).mpr fun w ↦ ?_
    fin_cases j
    · change hexagonalRatRankTwo.placeNorm w (1, 0) ≤ 1
      have hsq := placeNorm_hexagonalRatRankTwo_sq w (1, 0); norm_num at hsq
      rcases hsq with h | h <;> linarith [hexagonalRatRankTwo.placeNorm_nonneg w (1, 0)]
    · change hexagonalRatRankTwo.placeNorm w (0, 1) ≤ 1
      have hsq := placeNorm_hexagonalRatRankTwo_sq w (0, 1); norm_num at hsq
      rcases hsq with h | h <;> linarith [hexagonalRatRankTwo.placeNorm_nonneg w (0, 1)]
  · have hpos : 0 < Module.finrank ℚ (ℚ × ℚ) := by rw [hdim]; decide
    refine le_trans ?_
      (hexagonalRatRankTwo.monotone_adelicSuccessiveMin (show ⟨0, hpos⟩ ≤ i from Nat.zero_le _))
    obtain ⟨p, hpL, hp0, hpn⟩ := (hexagonalRatRankTwo.adelicSuccessiveMin_zero_le_iff hpos
      (hexagonalRatRankTwo.adelicSuccessiveMin_nonneg ⟨0, hpos⟩)).mp le_rfl
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_hexagonalRatRankTwo_lattice p).mp hpL
    have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h
      exact hp0 (Prod.ext (by simp [← ha, h.1]) (by simp [← hb, h.2]))
    have hint : (1 : ℤ) ≤ a ^ 2 + a * b + b ^ 2 := by
      rcases hab_ne with ha0 | hb0
      · by_cases hb0 : b = 0
        · subst hb0; nlinarith [Int.one_le_abs ha0, sq_abs a]
        · nlinarith [Int.one_le_abs ha0, sq_abs a, Int.one_le_abs hb0, sq_abs b, sq_nonneg (a + b)]
      · by_cases ha0 : a = 0
        · subst ha0; nlinarith [Int.one_le_abs hb0, sq_abs b]
        · nlinarith [Int.one_le_abs ha0, sq_abs a, Int.one_le_abs hb0, sq_abs b, sq_nonneg (a + b)]
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
    have hsq := placeNorm_hexagonalRatRankTwo_sq w p
    rw [← ha, ← hb, Rat.cast_intCast, Rat.cast_intCast] at hsq
    have hge1 : (1 : ℝ) ≤ hexagonalRatRankTwo.placeNorm w p ^ 2 := by rw [hsq]; exact_mod_cast hint
    nlinarith [(hexagonalRatRankTwo.placeNorm_le_supPlaceNorm w p).trans hpn,
      hexagonalRatRankTwo.placeNorm_nonneg w p]

/-- Exact Minkowski defect of `hexagonalRatRankTwo` is `(1 / 2) * Real.log (4 / 3) > 0`. -/
theorem minkowskiDefect_hexagonalRatRankTwo :
    hexagonalRatRankTwo.minkowskiDefect = (1 / 2 : ℝ) * Real.log (4 / 3) := by
  rw [HermitianLattice.minkowskiDefect, HermitianLattice.logMinimaSum,
    arakelovDeg_hexagonalRatRankTwo]
  simp [adelicSuccessiveMin_hexagonalRatRankTwo]

end ExactFamiliesAndHexagonal

section GroundRealizationsAndSharpness

local instance instMinkowskiExtFour : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim _ _

local instance instMinkowskiExtThree : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 3 ℚ; exact Subsingleton.elim _ _

/-- Exact value `bombieriVaalerConstant ℚ 1 = 0` (simultaneous tightness in rank 1 over `ℚ`). -/
@[simp] theorem bombieriVaalerConstant_rat_one : bombieriVaalerConstant ℚ 1 = 0 := by
  have hP : polydiscVolumeFactor ℚ 1 = 2 := by
    rw [polydiscVolumeFactor_def, rat_nrPlaces.1, rat_nrPlaces.2, pow_zero, mul_one, pow_one,
      Nat.cast_one, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [bombieriVaalerConstant, Module.finrank_self, mul_one, Nat.cast_one, one_mul,
    NumberField.discr_rat, Int.cast_one, abs_one, Real.log_one, mul_zero, mul_zero, add_zero,
    hP, sub_self]

/-- **Diagonal Integer Lattice Ground Realization over $\mathbb{Q}$**:
exact minima `1/2, 2`, defect `0 ∈ [0, log(4/π)]`, and scaling invariance at `c = 3`. -/
theorem diagRatRankTwo_minkowski_sharpness :
    let E := diagRankTwo ℚ (1 / 2) 2 (by norm_num) (by norm_num)
    let E₃ := E.scaleMetric (fun _ ↦ 3) (fun _ ↦ by norm_num)
    E.adelicSuccessiveMin ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = 1 / 2 ∧
      E.adelicSuccessiveMin ⟨1, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = 2 ∧
      E.arakelovDeg = 0 ∧ E.minkowskiDefect = 0 ∧
      bombieriVaalerConstant ℚ 2 = Real.log (4 / Real.pi) ∧
      E.minkowskiDefect ∈ Set.Icc 0 (bombieriVaalerConstant ℚ 2) ∧
      E₃.minkowskiDefect = E.minkowskiDefect := by
  dsimp only; let E := diagRankTwo ℚ (1 / 2) 2 (by norm_num) (by norm_num)
  have hP2 : polydiscVolumeFactor ℚ 2 = Real.pi := by
    rw [polydiscVolumeFactor_def, rat_nrPlaces.1, rat_nrPlaces.2, pow_zero, mul_one, pow_one]
    norm_num
  have hmem := E.adelic_minkowski_second_theorem; rw [rank_diagRankTwo] at hmem
  exact ⟨adelicSuccessiveMin_diagRankTwo_zero ℚ _ _ (by norm_num),
    adelicSuccessiveMin_diagRankTwo_one ℚ _ _ (by norm_num),
    by rw [arakelovDeg_diagRankTwo, Module.finrank_self, Nat.cast_one, one_div, Real.log_inv]; ring,
    minkowskiDefect_diagRankTwo ℚ _ _ (by norm_num),
    by rw [bombieriVaalerConstant, Module.finrank_self, one_mul, NumberField.discr_rat,
      Int.cast_one, abs_one, Real.log_one, mul_zero, mul_zero, add_zero, hP2,
      Real.log_div (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow],
    hmem, E.minkowskiDefect_scaleMetric_const (by norm_num)⟩

/-- **Imaginary Quadratic Ground Realization over $\mathbb{Q}(i)$**:
exact minima `1/2, 2`, vanishing defect, and Gaudron bound `2 log 2`. -/
theorem gaussianUnstableRankTwo_adelicSuccessiveMinima :
    gaussianUnstableRankTwo.adelicSuccessiveMin
        ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = 1 / 2 ∧
      gaussianUnstableRankTwo.adelicSuccessiveMin
        ⟨1, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = 2 ∧
      gaussianUnstableRankTwo.minkowskiDefect = 0 ∧
      gaussianUnstableRankTwo.normMinkowskiDefect = 0 ∧
      gaussianUnstableRankTwo.normMinkowskiDefect ∈
        Set.Icc 0 (normGaudronConstant (CyclotomicField 4 ℚ) 2) ∧
      normGaudronConstant (CyclotomicField 4 ℚ) 2 = 2 * Real.log 2 := by
  have hdef : gaussianUnstableRankTwo.minkowskiDefect = 0 := by
    rw [gaussianUnstableRankTwo_def]; exact minkowskiDefect_diagRankTwo _ _ _ (by norm_num)
  have hfin : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]; decide
  have hmem := gaussianUnstableRankTwo.adelic_minkowski_second_theorem_gaudron
    (by rw [rank_gaussianUnstableRankTwo]; decide)
  rw [rank_gaussianUnstableRankTwo] at hmem
  refine ⟨?_, ?_, hdef, by rw [gaussianUnstableRankTwo.normMinkowskiDefect_eq_inv_mul, hdef,
      mul_zero], hmem, by rw [normGaudronConstant, hfin, abs_discr_cyclotomicField_four,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring⟩
  · rw [gaussianUnstableRankTwo_def]
    exact adelicSuccessiveMin_diagRankTwo_zero _ _ _ (by norm_num)
  · rw [gaussianUnstableRankTwo_def]
    exact adelicSuccessiveMin_diagRankTwo_one _ _ _ (by norm_num)

/-- **Eisenstein Ground Realization over $\mathbb{Q}(\zeta_3)$**:
exact minima `1/2, 2`, vanishing defect, and Gaudron bound `log 2 + (1/2) log 3`. -/
theorem eisensteinUnstableRankTwo_adelicSuccessiveMinima :
    eisensteinUnstableRankTwo.adelicSuccessiveMin
        ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = 1 / 2 ∧
      eisensteinUnstableRankTwo.adelicSuccessiveMin
        ⟨1, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = 2 ∧
      eisensteinUnstableRankTwo.minkowskiDefect = 0 ∧
      eisensteinUnstableRankTwo.normMinkowskiDefect = 0 ∧
      normGaudronConstant (CyclotomicField 3 ℚ) 2 = Real.log 2 + (1 / 2 : ℝ) * Real.log 3 := by
  have hdef : eisensteinUnstableRankTwo.minkowskiDefect = 0 := by
    rw [eisensteinUnstableRankTwo_def]; exact minkowskiDefect_diagRankTwo _ _ _ (by norm_num)
  have hfin : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 3 (CyclotomicField 3 ℚ)]; decide
  refine ⟨?_, ?_, hdef, by rw [eisensteinUnstableRankTwo.normMinkowskiDefect_eq_inv_mul, hdef,
      mul_zero],
    by rw [normGaudronConstant, hfin, abs_discr_cyclotomicField_three]; push_cast; ring⟩
  · rw [eisensteinUnstableRankTwo_def]
    exact adelicSuccessiveMin_diagRankTwo_zero _ _ _ (by norm_num)
  · rw [eisensteinUnstableRankTwo_def]
    exact adelicSuccessiveMin_diagRankTwo_one _ _ _ (by norm_num)

/-- **Rank-1 Endpoint Sharpness**: `ozBundle (Real.log 2)` attains both endpoints of
`[0, bombieriVaalerConstant ℚ 1] = [0, 0]`. -/
theorem ozBundle_minkowski_endpoint_sharpness :
    (ozBundle (Real.log 2)).adelicSuccessiveMin ⟨0, by rw [Module.finrank_self]; decide⟩ = 1 / 2 ∧
      (ozBundle (Real.log 2)).minkowskiDefect = 0 ∧
      (ozBundle (Real.log 2)).minkowskiDefect = bombieriVaalerConstant ℚ 1 := by
  have hmin : (ozBundle (Real.log 2)).adelicSuccessiveMin
      ⟨0, by rw [Module.finrank_self]; decide⟩ = 1 / 2 := by
    rw [adelicSuccessiveMin_ozBundle, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  have hdef : (ozBundle (Real.log 2)).minkowskiDefect = 0 := by
    rw [HermitianLattice.minkowskiDefect, HermitianLattice.logMinimaSum, arakelovDeg_ozBundle]
    let e1 : Fin 1 ≃ Fin (Module.finrank ℚ ℚ) := finCongr (Module.finrank_self ℚ).symm
    rw [← Fintype.sum_equiv e1 _ _ fun _ ↦ rfl, Fin.sum_univ_one,
      show e1 0 = ⟨0, by rw [Module.finrank_self]; decide⟩ from Fin.ext rfl,
      hmin, Module.finrank_self, Nat.cast_one, one_mul, one_div, Real.log_inv, neg_add_cancel]
  exact ⟨hmin, hdef, hdef.trans bombieriVaalerConstant_rat_one.symm⟩

/-- **Rank-2 Positive-Defect Sharpness ($A_2$ Lattice)**: `hexagonalRatRankTwo` attains exact
minima `1, 1`, covolume `√3 / 2`, and strictly positive defect `(1 / 2) * log (4 / 3) > 0`. -/
theorem hexagonalRatRankTwo_strict_pos_minkowskiDefect :
    hexagonalRatRankTwo.adelicSuccessiveMin
        ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = 1 ∧
      hexagonalRatRankTwo.adelicSuccessiveMin
        ⟨1, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ = 1 ∧
      hexagonalRatRankTwo.covolume = Real.sqrt 3 / 2 ∧
      hexagonalRatRankTwo.minkowskiDefect = (1 / 2 : ℝ) * Real.log (4 / 3) ∧
      0 < hexagonalRatRankTwo.minkowskiDefect ∧
      hexagonalRatRankTwo.minkowskiDefect ≤ bombieriVaalerConstant ℚ 2 := by
  have hmem := hexagonalRatRankTwo.adelic_minkowski_second_theorem
  rw [rank_hexagonalRatRankTwo] at hmem
  exact ⟨adelicSuccessiveMin_hexagonalRatRankTwo _, adelicSuccessiveMin_hexagonalRatRankTwo _,
    covolume_hexagonalRatRankTwo, minkowskiDefect_hexagonalRatRankTwo,
    minkowskiDefect_hexagonalRatRankTwo ▸ mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    hmem.2⟩

end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Hermitian
