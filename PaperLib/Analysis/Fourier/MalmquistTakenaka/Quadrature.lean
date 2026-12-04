module

public import PaperLib.Analysis.Fourier.MalmquistTakenaka.HilbertBasis
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Malmquist–Takenaka Spectral Subspaces, Projections, and Trapezoidal Quadrature

Finite-dimensional Malmquist–Takenaka spectral subspaces `V_N(ℝ) = span {φ_k : -N ≤ k < N}` of
dimension `2N` in `L²(ℝ)`, orthogonal projection `Π_N : L²(ℝ) →L[ℂ] L²(ℝ)` and pointwise rational
projection `malmquistTakenakaProjFun`, tangent change-of-variables representation of `mtCoeff`,
and exact `2N`-point composite trapezoidal quadrature recovery on `V_N(ℝ)`.

## Main declarations

* `MeasureTheory.malmquistTakenakaSubspace`, `MeasureTheory.malmquistTakenakaSubspace_def`,
  `MeasureTheory.mem_malmquistTakenakaSubspace_of_mem`,
  `MeasureTheory.instFiniteDimensionalMalmquistTakenakaSubspace`,
  `MeasureTheory.finrank_malmquistTakenakaSubspace`: the `2N`-dimensional spectral subspace
  `V_N(ℝ)` in `L²(ℝ)` under standard Lean axioms.
* `MeasureTheory.malmquistTakenakaProj`, `MeasureTheory.malmquistTakenakaProj_def`,
  `MeasureTheory.malmquistTakenakaProj_eq_sum`, `MeasureTheory.malmquistTakenakaProjFun`,
  `MeasureTheory.malmquistTakenakaProjFun_def`,
  `MeasureTheory.malmquistTakenakaProjFun_eq_sum_mtCoeff`,
  `MeasureTheory.malmquistTakenakaProjFun_ae_eq`: `L²(ℝ)` orthogonal projection `Π_N` and its
  continuous pointwise rational representative.
* `MeasureTheory.mtCoeff_eq_integral_tan`, `MeasureTheory.trapezoidal_mtCoeff_exact_on_span`,
  `MeasureTheory.exists_trapezoidal_extension_of_mem_subspace`,
  `MeasureTheory.trapezoidal_mtCoeff_witness_zero`: periodic tangent integral formula and exact
  `2N`-point composite trapezoidal rule on `V_N(ℝ)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

namespace MeasureTheory

section SpectralQuadrature

local instance instFactTwoPiPosMTQuad : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma one_sub_two_mul_I_ne_zero (x : ℝ) : (1 : ℂ) - 2 * Complex.I * (x : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.re h; simp at this

/-- The `2N`-dimensional spectral subspace `V_N = span {φ_k : -N ≤ k < N}` in `L²(ℝ)`. -/
def malmquistTakenakaSubspace (N : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  Submodule.span ℂ (malmquistTakenakaLp '' (Finset.Ico (-(N : ℤ)) (N : ℤ) : Set ℤ))

/-- Definitional unfolding of `MeasureTheory.malmquistTakenakaSubspace`. -/
theorem malmquistTakenakaSubspace_def (N : ℕ) : malmquistTakenakaSubspace N =
    Submodule.span ℂ (malmquistTakenakaLp '' (Finset.Ico (-(N : ℤ)) (N : ℤ) : Set ℤ)) := by rfl

/-- Each basis mode `malmquistTakenakaLp k` with `-N ≤ k < N` lies in `V_N`. -/
theorem mem_malmquistTakenakaSubspace_of_mem {N : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ)) :
    malmquistTakenakaLp k ∈ malmquistTakenakaSubspace N :=
  Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hk))

/-- Finite-dimensionality of `malmquistTakenakaSubspace N`. -/
instance instFiniteDimensionalMalmquistTakenakaSubspace (N : ℕ) :
    FiniteDimensional ℂ (malmquistTakenakaSubspace N) :=
  FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)

/-- The complex dimension of `malmquistTakenakaSubspace N` is `2 * N`. -/
@[simp] theorem finrank_malmquistTakenakaSubspace (N : ℕ) :
    Module.finrank ℂ (malmquistTakenakaSubspace N) = 2 * N := by
  let s : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
  have hlin : LinearIndependent ℂ (fun k : s ↦ malmquistTakenakaLp k.1) :=
    orthonormal_malmquistTakenakaLp.linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span ℂ (Set.range fun k : (s : Set ℤ) ↦ malmquistTakenakaLp k.1) =
      malmquistTakenakaSubspace N := by
    rw [malmquistTakenakaSubspace_def, Set.image_eq_range]
  have hlin' : LinearIndependent ℂ (fun k : (s : Set ℤ) ↦ malmquistTakenakaLp k.1) := hlin
  rw [← hspan, finrank_span_eq_card hlin']
  simp [s]; omega

/-- The orthogonal projection `Π_N : L²(ℝ) →L[ℂ] L²(ℝ)` onto `malmquistTakenakaSubspace N`. -/
def malmquistTakenakaProj (N : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (malmquistTakenakaSubspace N).starProjection

/-- Definitional unfolding of `MeasureTheory.malmquistTakenakaProj`. -/
theorem malmquistTakenakaProj_def (N : ℕ) :
    malmquistTakenakaProj N = (malmquistTakenakaSubspace N).starProjection := by rfl

/-- Expansion of `malmquistTakenakaProj N f` as a finite sum over `-N ≤ k < N`. -/
theorem malmquistTakenakaProj_eq_sum (N : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    malmquistTakenakaProj N f =
      ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), mtCoeff f k • malmquistTakenakaLp k := by
  classical
  rw [malmquistTakenakaProj_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _ (mem_malmquistTakenakaSubspace_of_mem hk)) fun w hw ↦ ?_
  rw [malmquistTakenakaSubspace_def] at hw
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
    rw [inner_add_right, hx, hy, add_zero]) (fun _ _ _ hx ↦ by
    rw [inner_smul_right, hx, mul_zero]) hw
  rintro - ⟨j, hj, rfl⟩; simp only [Finset.mem_coe] at hj; rw [inner_sub_left, sum_inner]
  simp [inner_smul_left, inner_malmquistTakenakaLp, hj, mtCoeff_def, inner_conj_symm]

/-- Pointwise spectral projection `(Π_N f)(x) = ∑_{-N ≤ k < N} (f, φ_k) φ_k(x)` of `f : ℝ → ℂ`. -/
def malmquistTakenakaProjFun (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
    (∫ y : ℝ, f y * starRingEnd ℂ (malmquistTakenaka k y)) * malmquistTakenaka k x

/-- Definitional unfolding of `MeasureTheory.malmquistTakenakaProjFun`. -/
theorem malmquistTakenakaProjFun_def (f : ℝ → ℂ) (N : ℕ) (x : ℝ) :
    malmquistTakenakaProjFun f N x = ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      (∫ y : ℝ, f y * starRingEnd ℂ (malmquistTakenaka k y)) * malmquistTakenaka k x := by rfl

/-- Evaluation of `malmquistTakenakaProjFun` on an `L²(ℝ)` element `f` via `mtCoeff`. -/
theorem malmquistTakenakaProjFun_eq_sum_mtCoeff (f : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ)
    (x : ℝ) : malmquistTakenakaProjFun (⇑f) N x =
      ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), mtCoeff f k * malmquistTakenaka k x := by
  simp_rw [malmquistTakenakaProjFun_def, mtCoeff_eq_integral]

/-- Almost-everywhere agreement between `malmquistTakenakaProjFun f N` and
`malmquistTakenakaProj N (hf.toLp f)` for `f ∈ L²(ℝ)`. -/
theorem malmquistTakenakaProjFun_ae_eq {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ))
    (N : ℕ) : malmquistTakenakaProjFun f N =ᵐ[volume] ⇑(malmquistTakenakaProj N (hf.toLp f)) := by
  have hsum_ae : (⇑(∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      mtCoeff (hf.toLp f) k • malmquistTakenakaLp k) : ℝ → ℂ) =ᵐ[volume] fun x ↦
      ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), mtCoeff (hf.toLp f) k * malmquistTakenaka k x := by
    classical
    induction (Finset.Ico (-(N : ℤ)) (N : ℤ)) using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x _; simp
    | insert k s hk ih =>
        rw [Finset.sum_insert hk]
        filter_upwards [Lp.coeFn_add (mtCoeff (hf.toLp f) k • malmquistTakenakaLp k)
            (∑ m ∈ s, mtCoeff (hf.toLp f) m • malmquistTakenakaLp m),
          Lp.coeFn_smul (mtCoeff (hf.toLp f) k) (malmquistTakenakaLp k),
          coeFn_malmquistTakenakaLp k, ih] with x hadd hsmul hphi hrest
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hphi, hrest,
          Finset.sum_insert hk]
  rw [malmquistTakenakaProj_eq_sum]; filter_upwards [hsum_ae] with x hx
  rw [hx, malmquistTakenakaProjFun_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mtCoeff_eq_integral]; congr 1
  exact integral_congr_ae (hf.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Tangent integral representation of `mtCoeff f k`:
`mtCoeff f k = ((-i)^k / (2 √(2π))) ∫_{-π}^{π} f((1/2) tan(θ/2)) (1 - i tan(θ/2)) e^{-i k θ} dθ`.
-/
theorem mtCoeff_eq_integral_tan (f : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    mtCoeff f k = ((-Complex.I) ^ k / (2 * Real.sqrt (2 * Real.pi))) *
      ∫ θ in (-Real.pi)..Real.pi, f (1 / 2 * Real.tan (θ / 2)) *
        (1 - Complex.I * (Real.tan (θ / 2) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
  have hmap := cayleyCircleL2Equiv.inner_map_map
    (Complex.I ^ k • fourierLp (T := 2 * Real.pi) 2 k) (cayleyCircleL2Equiv.symm f)
  rw [cayleyCircleL2Equiv_fourier, LinearIsometryEquiv.apply_symm_apply] at hmap
  rw [mtCoeff_def, hmap, inner_smul_left, map_zpow₀, Complex.conj_I,
    ← coe_fourierBasis (T := 2 * Real.pi), ← fourierBasis.repr_apply_apply, fourierBasis_repr,
    fourierCoeff_congr_ae (coeFn_cayleyCircleL2Equiv_symm f),
    fourierCoeff_eq_intervalIntegral _ k (-Real.pi), show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hint_eq : (∫ θ in (-Real.pi)..Real.pi,
      fourier (T := 2 * Real.pi) (-k) (θ : AddCircle (2 * Real.pi)) •
        (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun u ↦ (Real.sqrt (Real.pi / 2) : ℂ) *
          (1 - Complex.I * (Real.tan (u / 2) : ℂ)) * f (1 / 2 * Real.tan (u / 2)))
          (θ : AddCircle (2 * Real.pi))) = (Real.sqrt (Real.pi / 2) : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi, f (1 / 2 * Real.tan (θ / 2)) *
          (1 - Complex.I * (Real.tan (θ / 2) : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    rw [AddCircle.liftIoc_coe_apply (by
        simpa only [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] using hθ),
      fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = -Complex.I * (k : ℂ) * (θ : ℂ) by push_cast; field_simp,
      smul_eq_mul]; ring
  have hreal : (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / 2) =
      1 / (2 * Real.sqrt (2 * Real.pi)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, div_pow, one_pow, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg Real.pi_pos.le zero_le_two), Real.sq_sqrt Real.two_pi_pos.le]
    field_simp
  rw [hint_eq, Complex.real_smul, ← mul_assoc, ← mul_assoc]; congr 1
  rw [mul_assoc, ← Complex.ofReal_mul, hreal]; push_cast; ring

private lemma malmquistTakenaka_tan_half_eq {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) (m : ℤ) :
    malmquistTakenaka m (1 / 2 * Real.tan (θ / 2)) * (1 - Complex.I * (Real.tan (θ / 2) : ℂ)) =
      (Real.sqrt (2 / Real.pi) : ℂ) * Complex.I ^ m *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  set x : ℝ := 1 / 2 * Real.tan (θ / 2); have h2x : 2 * x = Real.tan (θ / 2) := by simp [x]
  have hθ_eq : 2 * Real.arctan (2 * x) = θ := by
    rw [h2x, Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]; ring
  have hratio : ((1 + 2 * Complex.I * (x : ℂ)) / (1 - 2 * Complex.I * (x : ℂ))) ^ m =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
    have h := Complex.one_add_mul_I_div_one_sub_mul_I_eq_exp (2 * x); rw [hθ_eq] at h
    rw [show (1 + 2 * Complex.I * (x : ℂ)) / (1 - 2 * Complex.I * (x : ℂ)) = Complex.exp
        (Complex.I * (θ : ℂ)) from by
      rw [show (1 + 2 * Complex.I * (x : ℂ)) / (1 - 2 * Complex.I * (x : ℂ)) =
        (1 + ((2 * x : ℝ) : ℂ) * Complex.I) / (1 - ((2 * x : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, h, mul_comm], ← Complex.exp_int_mul]; congr 1; ring
  have hne : (1 : ℂ) - 2 * Complex.I * (x : ℂ) ≠ 0 := one_sub_two_mul_I_ne_zero x
  rw [show (1 : ℂ) - Complex.I * (Real.tan (θ / 2) : ℂ) = 1 - 2 * Complex.I * (x : ℂ) by
    rw [← h2x]; push_cast; ring, malmquistTakenaka_def, zpow_add_one₀ hne, ← hratio, div_zpow]
  field_simp [hne]

private lemma discrete_root_orthogonality {N : ℕ} (hN : 1 ≤ N) {m k : ℤ}
    (hm : m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ)) (hk : k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ)) :
    (∑ j ∈ Finset.range (2 * N),
        Complex.exp (Complex.I * ((m : ℂ) - k) * (-Real.pi + Real.pi * (j : ℝ) / N))) =
      if m = k then (2 * N : ℂ) else 0 := by
  by_cases hmk : m = k
  · subst hmk; simp
  · simp only [hmk, ↓reduceIte]; let w : ℂ := Complex.exp (Complex.I * ((m : ℂ) - k) * Real.pi / N)
    simp_rw [show ∀ j : ℕ, Complex.exp (Complex.I * ((m : ℂ) - k) *
        (-Real.pi + Real.pi * (j : ℝ) / N)) =
        Complex.exp (-Complex.I * ((m : ℂ) - k) * Real.pi) * w ^ j from fun j ↦ by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring, ← Finset.mul_sum]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw1 : w ≠ 1 := by
      intro hweq; rw [Complex.exp_eq_one_iff] at hweq; rcases hweq with ⟨l, hl⟩
      have hdiv := congrArg (fun z : ℂ ↦ z * (N : ℂ) / (Complex.I * Real.pi)) hl
      rw [show (Complex.I * ((m : ℂ) - k) * Real.pi / N) * N / (Complex.I * Real.pi) =
          (m : ℂ) - k by field_simp, show ((l : ℂ) * (2 * Real.pi * Complex.I)) * N /
          (Complex.I * Real.pi) = 2 * (N : ℂ) * l by field_simp] at hdiv
      have hZ : m - k = 2 * (N : ℤ) * l := by exact_mod_cast hdiv
      rw [Finset.mem_Ico] at hm hk; have hl0 : l = 0 := by nlinarith
      subst hl0; omega
    have hw2N : w ^ (2 * N) = 1 := by
      rw [← Complex.exp_nat_mul, show ((2 * N : ℕ) : ℂ) * (Complex.I * ((m : ℂ) - k) *
        Real.pi / N) = ((m - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hw1, hw2N, sub_self, zero_div, mul_zero]

private lemma mem_subspace_trig_poly_eq {N : ℕ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ malmquistTakenakaSubspace N) {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_ae : g =ᵐ[volume] ⇑f) {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    g (1 / 2 * Real.tan (θ / 2)) * (1 - Complex.I * (Real.tan (θ / 2) : ℂ)) =
      (Real.sqrt (2 / Real.pi) : ℂ) * ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        mtCoeff f m * Complex.I ^ m * Complex.exp (Complex.I * (m : ℂ) * θ) := by
  let gRep : ℝ → ℂ :=
    fun x ↦ ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), mtCoeff f m * malmquistTakenaka m x
  have hgRep_cont : Continuous gRep :=
    continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_malmquistTakenaka m)
  have hgRep_ae : gRep =ᵐ[volume] g := by
    have hproj : malmquistTakenakaProj N f = f :=
      (malmquistTakenakaSubspace N).starProjection_eq_self_iff.mpr hf
    have hp := malmquistTakenakaProjFun_ae_eq (Lp.memLp f) N
    rw [Lp.toLp_coeFn f (Lp.memLp f), hproj] at hp; filter_upwards [hp, hg_ae] with x hpx hgx
    dsimp only [gRep]; rw [← malmquistTakenakaProjFun_eq_sum_mtCoeff f N x, hpx, hgx]
  rw [congrFun ((hg_cont.ae_eq_iff_eq volume hgRep_cont).mp hgRep_ae.symm) _]
  dsimp only [gRep]; rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_assoc, malmquistTakenaka_tan_half_eq hθ m]; ring

/-- Exact `2N`-point composite trapezoidal quadrature on `V_N(ℝ)`: for `N ≥ 1`, any
`f ∈ malmquistTakenakaSubspace N` represented by a continuous function `g`, and any continuous
extension `F` of `θ ↦ g((1/2) tan(θ/2)) (1 - i tan(θ/2))` at `θ = -π`, the `2N`-point trapezoidal
rule at nodes `θ_j = -π + π j / N` recovers `mtCoeff f k` identically for all `-N ≤ k < N`. -/
theorem trapezoidal_mtCoeff_exact_on_span {N : ℕ} (hN : 1 ≤ N)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ malmquistTakenakaSubspace N)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_ae : g =ᵐ[volume] ⇑f)
    {F : ℝ → ℂ} (hF_cont : ContinuousWithinAt F (Ioi (-Real.pi)) (-Real.pi))
    (hF_eq : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      F θ = g (1 / 2 * Real.tan (θ / 2)) * (1 - Complex.I * (Real.tan (θ / 2) : ℂ)))
    {k : ℤ} (hk : k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ)) :
    ((-Complex.I) ^ k / (2 * Real.sqrt (2 * Real.pi))) * ((Real.pi : ℂ) / N) *
      ∑ j ∈ Finset.range (2 * N), F (-Real.pi + Real.pi * (j : ℝ) / N) *
        Complex.exp (-Complex.I * (k : ℂ) * (-Real.pi + Real.pi * (j : ℝ) / N)) =
      mtCoeff f k := by
  let P : ℝ → ℂ := fun θ ↦ (Real.sqrt (2 / Real.pi) : ℂ) * ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
    mtCoeff f m * Complex.I ^ m * Complex.exp (Complex.I * (m : ℂ) * θ)
  have hP_eq : ∀ θ ∈ Ioo (-Real.pi) Real.pi, F θ = P θ :=
    fun θ hθ ↦ (hF_eq θ hθ).trans (mem_subspace_trig_poly_eq hf hg_cont hg_ae hθ)
  have hP_cont : Continuous P := continuous_const.mul (continuous_finsetSum _ fun m _ ↦
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
  have hF_neg_pi : F (-Real.pi) = P (-Real.pi) := tendsto_nhds_unique hF_cont
    (hP_cont.continuousWithinAt.tendsto.congr' (eventually_of_mem (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [Real.pi_pos]))))
      fun θ hθ ↦ (hP_eq θ hθ).symm))
  have hF_nodes : ∀ j ∈ Finset.range (2 * N),
      F (-Real.pi + Real.pi * (j : ℝ) / N) = P (-Real.pi + Real.pi * (j : ℝ) / N) := by
    intro j hj; rw [Finset.mem_range] at hj; rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using hF_neg_pi
    · apply hP_eq; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hj1 : (0 : ℝ) < j := Nat.cast_pos.mpr hj0
      have hj2 : (j : ℝ) < 2 * N := by exact_mod_cast hj
      refine ⟨by linarith [div_pos (mul_pos Real.pi_pos hj1) hN0], ?_⟩
      have : Real.pi * (j : ℝ) / N < 2 * Real.pi := by
        rw [div_lt_iff₀ hN0]; nlinarith [Real.pi_pos]
      linarith
  have hterm_j : ∀ j ∈ Finset.range (2 * N), F (-Real.pi + Real.pi * (j : ℝ) / N) *
        Complex.exp (-Complex.I * (k : ℂ) * (-Real.pi + Real.pi * (j : ℝ) / N)) =
      (Real.sqrt (2 / Real.pi) : ℂ) * ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        mtCoeff f m * Complex.I ^ m *
          Complex.exp (Complex.I * ((m : ℂ) - k) * (-Real.pi + Real.pi * (j : ℝ) / N)) := by
    intro j hj; rw [hF_nodes j hj]; dsimp only [P]; simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc (Real.sqrt (2 / Real.pi) : ℂ), mul_assoc (mtCoeff f m * Complex.I ^ m),
      ← Complex.exp_add]; congr 3; push_cast; ring
  have hsub : ∀ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), mtCoeff f m * Complex.I ^ m *
        ∑ j ∈ Finset.range (2 * N),
          Complex.exp (Complex.I * ((m : ℂ) - k) * (-Real.pi + Real.pi * (j : ℝ) / N)) =
      if m = k then mtCoeff f k * Complex.I ^ k * (2 * N : ℂ) else 0 := fun m hm ↦ by
    rw [discrete_root_orthogonality hN hm hk]
    split_ifs with hmk
    · subst hmk; rfl
    · simp
  have hconst : (Real.sqrt (2 / Real.pi) : ℂ) * (2 * (N : ℂ)) *
      ((1 / (2 * Real.sqrt (2 * Real.pi)) : ℂ) * ((Real.pi : ℂ) / N)) = 1 := by
    have hr : Real.sqrt (2 / Real.pi) * (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.pi = 1 / 2 := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, div_pow, one_pow, mul_pow,
        Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le), Real.sq_sqrt Real.two_pi_pos.le]
      field_simp
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc : (Real.sqrt (2 / Real.pi) : ℂ) * (1 / (2 * (Real.sqrt (2 * Real.pi) : ℂ))) *
        (Real.pi : ℂ) = 1 / 2 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_div] using congrArg Complex.ofReal hr
    rw [show (Real.sqrt (2 / Real.pi) : ℂ) * (2 * (N : ℂ)) *
        ((1 / (2 * Real.sqrt (2 * Real.pi)) : ℂ) * ((Real.pi : ℂ) / N)) =
      ((Real.sqrt (2 / Real.pi) : ℂ) * (1 / (2 * (Real.sqrt (2 * Real.pi) : ℂ))) *
        (Real.pi : ℂ)) * (2 * (N : ℂ) / N) by ring, hc, mul_div_cancel_right₀ _ hN0]; ring
  rw [Finset.sum_congr rfl hterm_j, ← Finset.mul_sum, Finset.sum_comm,
    show (∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ∑ j ∈ Finset.range (2 * N),
        mtCoeff f m * Complex.I ^ m *
          Complex.exp (Complex.I * ((m : ℂ) - k) * (-Real.pi + Real.pi * (j : ℝ) / N))) =
      mtCoeff f k * Complex.I ^ k * (2 * N : ℂ) from by
      simp_rw [← Finset.mul_sum]; rw [Finset.sum_congr rfl hsub]; simp [hk],
    show ((-Complex.I) ^ k / (2 * Real.sqrt (2 * Real.pi))) * ((Real.pi : ℂ) / N) *
        ((Real.sqrt (2 / Real.pi) : ℂ) * (mtCoeff f k * Complex.I ^ k * (2 * N : ℂ))) =
      mtCoeff f k * (((-Complex.I) ^ k : ℂ) * Complex.I ^ k) * ((Real.sqrt (2 / Real.pi) : ℂ) *
        (2 * (N : ℂ)) * ((1 / (2 * Real.sqrt (2 * Real.pi)) : ℂ) * ((Real.pi : ℂ) / N))) by ring,
    ← mul_zpow, neg_mul, Complex.I_mul_I, neg_neg, one_zpow, hconst, mul_one, mul_one]

/-- Every `f ∈ malmquistTakenakaSubspace N` admits a continuous representative `g` on `ℝ` and a
`2π`-periodic continuous extension `F` of `θ ↦ g((1/2) tan(θ/2)) (1 - i tan(θ/2))`. -/
theorem exists_trapezoidal_extension_of_mem_subspace (N : ℕ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ malmquistTakenakaSubspace N) :
    ∃ (g F : ℝ → ℂ), Continuous g ∧ g =ᵐ[volume] ⇑f ∧ Continuous F ∧
      Function.Periodic F (2 * Real.pi) ∧
      ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        F θ = g (1 / 2 * Real.tan (θ / 2)) * (1 - Complex.I * (Real.tan (θ / 2) : ℂ)) := by
  let g : ℝ → ℂ :=
    fun x ↦ ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), mtCoeff f m * malmquistTakenaka m x
  let F : ℝ → ℂ := fun θ ↦ (Real.sqrt (2 / Real.pi) : ℂ) * ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
    mtCoeff f m * Complex.I ^ m * Complex.exp (Complex.I * (m : ℂ) * θ)
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_malmquistTakenaka m)
  have hg_ae : g =ᵐ[volume] ⇑f := by
    have hproj : malmquistTakenakaProj N f = f :=
      (malmquistTakenakaSubspace N).starProjection_eq_self_iff.mpr hf
    have hp := malmquistTakenakaProjFun_ae_eq (Lp.memLp f) N
    rw [Lp.toLp_coeFn f (Lp.memLp f), hproj] at hp; filter_upwards [hp] with x hx
    dsimp only [g]; rw [← malmquistTakenakaProjFun_eq_sum_mtCoeff f N x, hx]
  refine ⟨g, F, hg_cont, hg_ae,
    continuous_const.mul (continuous_finsetSum _ fun m _ ↦ continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))), fun θ ↦ ?_,
    fun θ hθ ↦ (mem_subspace_trig_poly_eq hf hg_cont hg_ae hθ).symm⟩
  simp only [F]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
  rw [show Complex.I * (m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (m : ℂ) * (θ : ℂ) +
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Non-vacuity witness: exact `2`-point trapezoidal quadrature for `φ₀ ∈ V₁(ℝ)`. -/
theorem trapezoidal_mtCoeff_witness_zero :
    let f := malmquistTakenakaLp 0; let F : ℝ → ℂ := fun _ ↦ (Real.sqrt (2 / Real.pi) : ℂ)
    ((1 : ℂ) / (2 * Real.sqrt (2 * Real.pi))) * ((Real.pi : ℂ) / (1 : ℕ)) *
      ∑ j ∈ Finset.range (2 * 1), F (-Real.pi + Real.pi * (j : ℝ) / (1 : ℕ)) *
        Complex.exp (-Complex.I * (0 : ℤ) * (-Real.pi + Real.pi * (j : ℝ) / (1 : ℕ))) =
      mtCoeff f 0 := by
  intro f F
  have h := trapezoidal_mtCoeff_exact_on_span (N := 1) le_rfl
    (mem_malmquistTakenakaSubspace_of_mem (by decide : (0 : ℤ) ∈ Finset.Ico (-1) 1))
    (continuous_malmquistTakenaka 0) (coeFn_malmquistTakenakaLp 0).symm
    (F := F) continuousWithinAt_const (fun θ _ ↦ by
      simp only [F, malmquistTakenaka_zero]
      have hne : (1 : ℂ) - Complex.I * (Real.tan (θ / 2) : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0
        simp only [sub_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
          sub_zero, zero_re] at this; exact one_ne_zero this
      rw [show (1 : ℂ) - 2 * Complex.I * ((1 / 2 * Real.tan (θ / 2) : ℝ) : ℂ) =
        1 - Complex.I * (Real.tan (θ / 2) : ℂ) by push_cast; ring, div_mul_cancel₀ _ hne])
    (by decide : (0 : ℤ) ∈ Finset.Ico (-1) 1)
  simpa [f] using h

end SpectralQuadrature

end MeasureTheory
