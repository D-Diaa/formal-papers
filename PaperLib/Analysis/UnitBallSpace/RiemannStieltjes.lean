module

public import PaperLib.Analysis.UnitBallSpace.RadialDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Radial Dilations and the Riemann–Stieltjes Integral Operator on the Unit Ball

Foundational API for radial dilations and the holomorphic Riemann–Stieltjes operator
$$L_g f(z) = \int_0^1 R f(tz)\,g(tz)\,\frac{dt}{t}$$
on the open Euclidean unit ball $\mathbb{B}_n \subset \mathbb{C}^n$:
1. Radial dilation `Complex.radialDilate r f z = f (r • z)` for $r \in \mathbb{R}$, preservation of
   holomorphicity on $\mathbb{B}_n$ for $|r| \le 1$, commutation with iterated radial derivatives
   $R^m(f_r)(z) = (R^m f)(rz)$, and uniform convergence $R^m(f_r) \to R^m f$ on compact subsets of
   $\mathbb{B}_n$ as $r \to 1^-$.
2. Desingularized Riemann–Stieltjes integrand
   `Complex.riemannStieltjesIntegrand f g z t = (∑ j, z_j ∂_j f(tz)) g(tz)` (smooth across $t = 0$
   and satisfying $t \cdot \mathrm{integrand}(f, g, z, t) = R f(tz)\,g(tz)$) and operator
   `Complex.riemannStieltjesOp g f z = ∫ t in 0..1, riemannStieltjesIntegrand f g z t`.
3. Algebra of `Complex.riemannStieltjesOp`: equivalence with the singular integral
   $\int_0^1 R f(tz)\,g(tz)\,\frac{dt}{t}$, vanishing at $0$, $\mathbb{C}$-linearity in $f$,
   annihilation of constants, preservation of holomorphicity on $\mathbb{B}_n$, and the
   fundamental radial-derivative identities $R(L_g f) = (Rf)\,g$ and
   $R^2(L_g f) = (R^2 f)\,g + (Rf)(Rg)$.
4. Concrete non-vacuity witness on monomials in `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `Complex.radialDilate`, `Complex.radialDilate_def`, `Complex.radialDilate_apply`,
  `Complex.radialDilate_zero_fun`, `Complex.radialDilate_add`, `Complex.radialDilate_sub`,
  `Complex.radialDilate_const_smul`, `Complex.radialDilate_at_zero`,
  `Complex.differentiableOn_radialDilate`, `Complex.iterate_radialDeriv_radialDilate`,
  `Complex.tendsto_iterate_radialDeriv_radialDilate_uniformlyOn`: radial dilations on `unitBall n`,
  commutation with `radialDeriv^[m]`, and compact-set uniform convergence as `r → 1⁻`.
* `Complex.riemannStieltjesIntegrand`, `Complex.riemannStieltjesIntegrand_def`,
  `Complex.riemannStieltjesIntegrand_apply`, `Complex.mul_riemannStieltjesIntegrand`,
  `Complex.riemannStieltjesOp`, `Complex.riemannStieltjesOp_def`,
  `Complex.riemannStieltjesOp_apply`, `Complex.riemannStieltjesOp_eq_intervalIntegral_div`,
  `Complex.riemannStieltjesOp_at_zero`, `Complex.riemannStieltjesOp_add_right`,
  `Complex.riemannStieltjesOp_sub_right`, `Complex.riemannStieltjesOp_const_smul_right`,
  `Complex.riemannStieltjesOp_zero_right`, `Complex.riemannStieltjesOp_const_right`,
  `Complex.differentiableOn_riemannStieltjesOp`, `Complex.radialDeriv_riemannStieltjesOp`,
  `Complex.iterate_two_radialDeriv_riemannStieltjesOp`: Riemann–Stieltjes integral operator on
  `unitBall n`, holomorphicity, and first- and second-order radial derivative identities.
* `Complex.riemannStieltjesOp_fin2_monomial_witness`: concrete non-vacuity witness on monomials in
  `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

/-! ### Radial Dilations on the Unit Ball -/

section RadialDilate

variable {n : ℕ}

/-- The radial dilation `f_r(z) = f(r • z)` of a function `f : EuclideanSpace ℂ (Fin n) → ℂ`
by a real parameter `r : ℝ`. -/
noncomputable def radialDilate (r : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ := f (r • z)

/-- Definitional unfolding of `Complex.radialDilate` as a function. -/
theorem radialDilate_def (r : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    radialDilate r f = fun z ↦ f (r • z) := by funext z; rw [radialDilate]

/-- Evaluation formula for `Complex.radialDilate`. -/
@[simp, grind =]
theorem radialDilate_apply (r : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    radialDilate r f z = f (r • z) := by rw [radialDilate]

/-- Radial dilation of the zero function is `0`. -/
theorem radialDilate_zero_fun (r : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    radialDilate r (0 : EuclideanSpace ℂ (Fin n) → ℂ) z = 0 := by simp

/-- Radial dilation distributes over pointwise addition. -/
theorem radialDilate_add (r : ℝ) (f g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    radialDilate r (fun w ↦ f w + g w) z = radialDilate r f z + radialDilate r g z := by simp

/-- Radial dilation distributes over pointwise subtraction. -/
theorem radialDilate_sub (r : ℝ) (f g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    radialDilate r (fun w ↦ f w - g w) z = radialDilate r f z - radialDilate r g z := by simp

/-- Radial dilation commutes with complex scalar multiplication. -/
theorem radialDilate_const_smul (r : ℝ) (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    radialDilate r (fun w ↦ c • f w) z = c • radialDilate r f z := by simp

/-- Radial dilation fixes the value at the origin `0`. -/
theorem radialDilate_at_zero (r : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    radialDilate r f 0 = f 0 := by simp

private lemma real_smul_eq_ofReal_smul (r : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    r • z = (r : ℂ) • z :=
  (algebraMap_smul ℂ r z).symm

private lemma real_smul_mem_unitBall {r : ℝ} (hr : |r| ≤ 1)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    r • z ∈ unitBall n := by
  rw [mem_unitBall_iff] at hz ⊢
  rw [norm_smul, Real.norm_eq_abs]
  calc |r| * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg z)
    _ < 1 := by simpa using hz

private lemma differentiable_real_smul_complex (r : ℝ) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ r • z) := by
  have heq : (fun z : EuclideanSpace ℂ (Fin n) ↦ r • z) = fun z ↦ (r : ℂ) • z :=
    funext fun z ↦ real_smul_eq_ofReal_smul r z
  rw [heq]
  exact differentiable_id.const_smul (r : ℂ)

/-- Radial dilation by `r` with `|r| ≤ 1` preserves holomorphicity on `unitBall n`. -/
theorem differentiableOn_radialDilate {r : ℝ} (hr : |r| ≤ 1)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n)) :
    DifferentiableOn ℂ (radialDilate r f) (unitBall n) := by
  rw [radialDilate_def]
  exact hf.comp (differentiable_real_smul_complex r).differentiableOn
    fun _ hz ↦ real_smul_mem_unitBall hr hz

/-- Iterated radial derivatives commute with radial dilation on `unitBall n`:
`(radialDeriv^[m] (radialDilate r f)) z = (radialDeriv^[m] f) (r • z)`. -/
theorem iterate_radialDeriv_radialDilate {r : ℝ} (hr : |r| ≤ 1)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    (m : ℕ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[m] (radialDilate r f)) z = (radialDeriv^[m] f) (r • z) := by
  rw [← iteratedDeriv_comp_exp_smul_zero (isOpen_unitBall n)
      (differentiableOn_radialDilate hr hf) hz m,
    ← iteratedDeriv_comp_exp_smul_zero (isOpen_unitBall n)
      hf (real_smul_mem_unitBall hr hz) m]
  congr 1
  funext u
  rw [radialDilate_apply]
  congr 1
  rw [real_smul_eq_ofReal_smul r (Complex.exp u • z), real_smul_eq_ofReal_smul r z,
    smul_smul, smul_smul, mul_comm]

/-- For `f` holomorphic on `unitBall n` and `m : ℕ`, `radialDeriv^[m] (radialDilate r f)`
converges uniformly to `radialDeriv^[m] f` on every compact subset `K ⊆ unitBall n` as `r → 1`
within `Ioo (0 : ℝ) 1`. -/
theorem tendsto_iterate_radialDeriv_radialDilate_uniformlyOn
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    (m : ℕ) {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K)
    (hKU : K ⊆ unitBall n) :
    TendstoUniformlyOn (fun r : ℝ ↦ radialDeriv^[m] (radialDilate r f))
      (radialDeriv^[m] f) (𝓝[Ioo (0 : ℝ) 1] 1) K := by
  let F : ℝ → EuclideanSpace ℂ (Fin n) → ℂ := fun r z ↦ (radialDeriv^[m] f) (r • z)
  have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℂ (Fin n) ↦ p.1 • p.2)
      (Icc (0 : ℝ) 1 ×ˢ K) (unitBall n) := by
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    have hrabs : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
    exact real_smul_mem_unitBall hrabs (hKU hz)
  have hcont : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ K) :=
    (differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hf m).continuousOn.comp
      (continuous_fst.smul continuous_snd).continuousOn hmaps
  have hunif : UniformContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ K) :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hcont
  have htend : TendstoUniformlyOn F (F 1) (𝓝[Icc (0 : ℝ) 1] 1) K :=
    hunif.tendstoUniformlyOn (right_mem_Icc.mpr zero_le_one)
  have htend' : TendstoUniformlyOn F (radialDeriv^[m] f) (𝓝[Ioo (0 : ℝ) 1] 1) K := by
    have hF1 : F 1 = radialDeriv^[m] f := funext fun z ↦ by simp [F]
    rw [← hF1]
    exact fun u hu ↦ (htend u hu).filter_mono (nhdsWithin_mono 1 Ioo_subset_Icc_self)
  rw [Metric.tendstoUniformlyOn_iff] at htend' ⊢
  intro ε hε
  filter_upwards [htend' ε hε, self_mem_nhdsWithin] with r hr hroo z hzK
  have hrabs : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hroo.1], hroo.2.le⟩
  rw [iterate_radialDeriv_radialDilate hrabs hf m (hKU hzK)]
  exact hr z hzK

end RadialDilate

/-! ### The Riemann–Stieltjes Integral Operator -/

section RiemannStieltjes

variable {n : ℕ}

/-- The desingularized integrand `(∑ j, z j * ∂_j f (t • z)) * g (t • z)` of the
Riemann–Stieltjes operator `L_g f(z) = ∫_0^1 R f(t z) g(t z) dt / t`, which extends smoothly
across `t = 0`. -/
noncomputable def riemannStieltjesIntegrand (f g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (t : ℝ) : ℂ :=
  (∑ j : Fin n, z j * fderiv ℂ f (t • z) (EuclideanSpace.single j 1)) * g (t • z)

/-- Definitional unfolding of `Complex.riemannStieltjesIntegrand`. -/
theorem riemannStieltjesIntegrand_def (f g : EuclideanSpace ℂ (Fin n) → ℂ) :
    riemannStieltjesIntegrand f g = fun z t ↦
      (∑ j : Fin n, z j * fderiv ℂ f (t • z) (EuclideanSpace.single j 1)) * g (t • z) := by
  funext z t; rw [riemannStieltjesIntegrand]

/-- Evaluation formula for `Complex.riemannStieltjesIntegrand`. -/
@[simp, grind =]
theorem riemannStieltjesIntegrand_apply (f g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    riemannStieltjesIntegrand f g z t =
      (∑ j : Fin n, z j * fderiv ℂ f (t • z) (EuclideanSpace.single j 1)) * g (t • z) := by
  rw [riemannStieltjesIntegrand]

/-- Desingularization identity: multiplying `riemannStieltjesIntegrand f g z t` by `(t : ℂ)`
recovers `radialDeriv f (t • z) * g (t • z)` for all `t : ℝ`. -/
theorem mul_riemannStieltjesIntegrand (f g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    (t : ℂ) * riemannStieltjesIntegrand f g z t = radialDeriv f (t • z) * g (t • z) := by
  rw [riemannStieltjesIntegrand_apply, radialDeriv_eq_sum_partialDeriv, ← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : (t • z) j = (t : ℂ) * z j := by
    rw [PiLp.smul_apply, Complex.real_smul]
  rw [hcoord, mul_assoc]

/-- The holomorphic Riemann–Stieltjes integral operator
`L_g f(z) = ∫_0^1 R f(t z) g(t z) dt / t` on `EuclideanSpace ℂ (Fin n)`, defined via the
desingularized integrand `riemannStieltjesIntegrand`. -/
noncomputable def riemannStieltjesOp (g f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ t in (0 : ℝ)..1, riemannStieltjesIntegrand f g z t

/-- Definitional unfolding of `Complex.riemannStieltjesOp` as a function. -/
theorem riemannStieltjesOp_def (g f : EuclideanSpace ℂ (Fin n) → ℂ) :
    riemannStieltjesOp g f = fun z ↦ ∫ t in (0 : ℝ)..1, riemannStieltjesIntegrand f g z t := by
  funext z; rw [riemannStieltjesOp]

/-- Evaluation formula for `Complex.riemannStieltjesOp`. -/
@[simp, grind =]
theorem riemannStieltjesOp_apply (g f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    riemannStieltjesOp g f z = ∫ t in (0 : ℝ)..1, riemannStieltjesIntegrand f g z t := by
  rw [riemannStieltjesOp]

/-- Representation of `riemannStieltjesOp g f z` as the interval integral
`∫ t in (0 : ℝ)..1, radialDeriv f (t • z) * g (t • z) / (t : ℂ)`. -/
theorem riemannStieltjesOp_eq_intervalIntegral_div (g f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    riemannStieltjesOp g f z =
      ∫ t in (0 : ℝ)..1, radialDeriv f (t • z) * g (t • z) / (t : ℂ) := by
  rw [riemannStieltjesOp_apply]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
  rw [← mul_riemannStieltjesIntegrand, mul_div_cancel_left₀ _ ht0]

/-- `riemannStieltjesOp g f` vanishes at the origin `0`. -/
theorem riemannStieltjesOp_at_zero (g f : EuclideanSpace ℂ (Fin n) → ℂ) :
    riemannStieltjesOp g f 0 = 0 := by
  simp [riemannStieltjesOp_apply, riemannStieltjesIntegrand_apply]

private lemma continuousOn_sum {α E ι : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Set α} {u : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i u hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i u, f j x) = fun x ↦ f i x + ∑ j ∈ u, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i u)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_fderiv_of_differentiableOn
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n)) :
    ContinuousOn (fderiv ℂ f) (unitBall n) :=
  (hf.analyticOnNhd_of_finiteDimensional (isOpen_unitBall n)).fderiv.continuousOn

private lemma differentiableOn_fderiv_apply_of_differentiableOn
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    (v : EuclideanSpace ℂ (Fin n)) :
    DifferentiableOn ℂ (fun w ↦ fderiv ℂ f w v) (unitBall n) :=
  ((hf.analyticOnNhd_of_finiteDimensional (isOpen_unitBall n)).fderiv.differentiableOn).clm_apply
    (differentiableOn_const v)

private lemma continuousOn_riemannStieltjesIntegrand_Icc
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ContinuousOn (fun t : ℝ ↦ riemannStieltjesIntegrand f g z t) (Icc (0 : ℝ) 1) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t • z) (Icc (0 : ℝ) 1) (unitBall n) := fun t ht ↦
    real_smul_mem_unitBall (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hz
  have hsmul_cont : Continuous (fun t : ℝ ↦ t • z) := continuous_id.smul continuous_const
  refine ContinuousOn.mul ?_ (hg.continuousOn.comp hsmul_cont.continuousOn hmaps)
  refine continuousOn_sum fun j _ ↦ ContinuousOn.mul continuousOn_const ?_
  have hfd_cont : ContinuousOn (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) (unitBall n) :=
    (continuousOn_fderiv_of_differentiableOn hf).clm_apply continuousOn_const
  exact hfd_cont.comp hsmul_cont.continuousOn hmaps

private lemma intervalIntegrable_riemannStieltjesIntegrand
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    IntervalIntegrable (fun t : ℝ ↦ riemannStieltjesIntegrand f g z t) volume 0 1 :=
  (continuousOn_riemannStieltjesIntegrand_Icc hf hg hz).intervalIntegrable_of_Icc zero_le_one

/-- Additivity of `riemannStieltjesOp g` in the second argument on `unitBall n`. -/
theorem riemannStieltjesOp_add_right {f₁ f₂ g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (unitBall n)) (hf₂ : DifferentiableOn ℂ f₂ (unitBall n))
    (hg : DifferentiableOn ℂ g (unitBall n)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    riemannStieltjesOp g (fun w ↦ f₁ w + f₂ w) z =
      riemannStieltjesOp g f₁ z + riemannStieltjesOp g f₂ z := by
  simp only [riemannStieltjesOp_apply]
  rw [← intervalIntegral.integral_add
    (intervalIntegrable_riemannStieltjesIntegrand hf₁ hg hz)
    (intervalIntegrable_riemannStieltjesIntegrand hf₂ hg hz)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have htz : t • z ∈ unitBall n :=
    real_smul_mem_unitBall (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hz
  have hf₁' : DifferentiableAt ℂ f₁ (t • z) :=
    (hf₁ _ htz).differentiableAt ((isOpen_unitBall n).mem_nhds htz)
  have hf₂' : DifferentiableAt ℂ f₂ (t • z) :=
    (hf₂ _ htz).differentiableAt ((isOpen_unitBall n).mem_nhds htz)
  simp only [riemannStieltjesIntegrand_apply, fderiv_fun_add hf₁' hf₂',
    add_apply, mul_add, Finset.sum_add_distrib, add_mul]

/-- Subtractivity of `riemannStieltjesOp g` in the second argument on `unitBall n`. -/
theorem riemannStieltjesOp_sub_right {f₁ f₂ g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (unitBall n)) (hf₂ : DifferentiableOn ℂ f₂ (unitBall n))
    (hg : DifferentiableOn ℂ g (unitBall n)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    riemannStieltjesOp g (fun w ↦ f₁ w - f₂ w) z =
      riemannStieltjesOp g f₁ z - riemannStieltjesOp g f₂ z := by
  simp only [riemannStieltjesOp_apply]
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_riemannStieltjesIntegrand hf₁ hg hz)
    (intervalIntegrable_riemannStieltjesIntegrand hf₂ hg hz)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have htz : t • z ∈ unitBall n :=
    real_smul_mem_unitBall (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hz
  have hf₁' : DifferentiableAt ℂ f₁ (t • z) :=
    (hf₁ _ htz).differentiableAt ((isOpen_unitBall n).mem_nhds htz)
  have hf₂' : DifferentiableAt ℂ f₂ (t • z) :=
    (hf₂ _ htz).differentiableAt ((isOpen_unitBall n).mem_nhds htz)
  simp only [riemannStieltjesIntegrand_apply, fderiv_fun_sub hf₁' hf₂',
    sub_apply, mul_sub, Finset.sum_sub_distrib, sub_mul]

/-- Complex scalar multiplication commutes with `riemannStieltjesOp g` in the second argument. -/
theorem riemannStieltjesOp_const_smul_right (g : EuclideanSpace ℂ (Fin n) → ℂ) (c : ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    riemannStieltjesOp g (fun w ↦ c • f w) z = c • riemannStieltjesOp g f z := by
  simp only [riemannStieltjesOp_apply, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hfd : fderiv ℂ (fun w ↦ c * f w) (t • z) = c • fderiv ℂ f (t • z) := by
    change fderiv ℂ (c • f) (t • z) = c • fderiv ℂ f (t • z)
    rw [fderiv_const_smul_field c]; rfl
  simp only [riemannStieltjesIntegrand_apply, hfd, smul_apply, smul_eq_mul,
    ← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- `riemannStieltjesOp g` sends the zero function to `0`. -/
theorem riemannStieltjesOp_zero_right (g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    riemannStieltjesOp g (0 : EuclideanSpace ℂ (Fin n) → ℂ) z = 0 := by
  simp [riemannStieltjesOp_apply, riemannStieltjesIntegrand_apply]

/-- `riemannStieltjesOp g` annihilates constant functions in the second argument. -/
theorem riemannStieltjesOp_const_right (g : EuclideanSpace ℂ (Fin n) → ℂ) (c : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    riemannStieltjesOp g (fun _ ↦ c) z = 0 := by
  simp [riemannStieltjesOp_apply, riemannStieltjesIntegrand_apply]

private noncomputable def riemannStieltjesIntegrandFDeriv
    (f g : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
  (g ((t : ℂ) • z)) •
    (∑ j : Fin n,
      ((fderiv ℂ f ((t : ℂ) • z) (EuclideanSpace.single j 1)) •
          EuclideanSpace.proj (𝕜 := ℂ) j +
        (z j * (t : ℂ)) •
          fderiv ℂ (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) ((t : ℂ) • z))) +
  (∑ j : Fin n, z j * fderiv ℂ f ((t : ℂ) • z) (EuclideanSpace.single j 1)) •
    ((t : ℂ) • fderiv ℂ g ((t : ℂ) • z))

private lemma hasFDerivAt_riemannStieltjesIntegrand
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    {z : EuclideanSpace ℂ (Fin n)} {t : ℝ} (htz : (t : ℂ) • z ∈ unitBall n) :
    HasFDerivAt (fun y ↦ riemannStieltjesIntegrand f g y t)
      (riemannStieltjesIntegrandFDeriv f g z t) z := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (t : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))
  have hsum : HasFDerivAt
      (fun y ↦ ∑ j : Fin n, y j * fderiv ℂ f (L y) (EuclideanSpace.single j 1))
      (∑ j : Fin n,
        ((fderiv ℂ f ((t : ℂ) • z) (EuclideanSpace.single j 1)) •
            EuclideanSpace.proj (𝕜 := ℂ) j +
          (z j * (t : ℂ)) •
            fderiv ℂ (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) ((t : ℂ) • z))) z := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ y j)
        (EuclideanSpace.proj (𝕜 := ℂ) j) z :=
      (EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt
    have hfd_at : DifferentiableAt ℂ
        (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) (L z) :=
      (differentiableOn_fderiv_apply_of_differentiableOn hf
        (EuclideanSpace.single j 1) _ htz).differentiableAt ((isOpen_unitBall n).mem_nhds htz)
    have hterm2 : HasFDerivAt
        (fun y ↦ fderiv ℂ f (L y) (EuclideanSpace.single j 1))
        ((t : ℂ) •
          fderiv ℂ (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) ((t : ℂ) • z)) z :=
      (hfd_at.hasFDerivAt.comp z L.hasFDerivAt).congr_fderiv (by ext v; simp [L])
    exact (hcoord.fun_mul hterm2).congr_fderiv (by ext v; simp [L, mul_assoc, add_comm])
  have hg_at : DifferentiableAt ℂ g (L z) :=
    (hg _ htz).differentiableAt ((isOpen_unitBall n).mem_nhds htz)
  have hg_comp : HasFDerivAt (fun y ↦ g (L y))
      ((t : ℂ) • fderiv ℂ g ((t : ℂ) • z)) z :=
    (hg_at.hasFDerivAt.comp z L.hasFDerivAt).congr_fderiv (by ext v; simp [L])
  have heq : (fun y ↦ riemannStieltjesIntegrand f g y t) =
      fun y ↦ (∑ j : Fin n, y j * fderiv ℂ f (L y) (EuclideanSpace.single j 1)) *
        g (L y) :=
    funext fun y ↦ by simp only [riemannStieltjesIntegrand_apply, L, smul_apply,
      ContinuousLinearMap.id_apply, coe_smul]
  rw [heq]
  exact (hsum.fun_mul hg_comp).congr_fderiv (by
    ext v
    simp only [riemannStieltjesIntegrandFDeriv, L, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring)

private lemma continuousOn_riemannStieltjesIntegrandFDeriv
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU_sub : U ⊆ unitBall n) :
    ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
      riemannStieltjesIntegrandFDeriv f g p.1 p.2) (U ×ˢ Set.uIcc (0 : ℝ) 1) := by
  have hmaps : MapsTo (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ (p.2 : ℂ) • p.1)
      (U ×ˢ Set.uIcc (0 : ℝ) 1) (unitBall n) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa only [coe_smul] using
      real_smul_mem_unitBall (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) (hU_sub hz)
  have hsmul_cont : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ (p.2 : ℂ) • p.1) :=
    (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
  have h1 : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ g ((p.2 : ℂ) • p.1))
      (U ×ˢ Set.uIcc (0 : ℝ) 1) :=
    hg.continuousOn.comp hsmul_cont.continuousOn hmaps
  have h2 : ContinuousOn
      (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        ∑ j : Fin n,
          ((fderiv ℂ f ((p.2 : ℂ) • p.1) (EuclideanSpace.single j 1)) •
              EuclideanSpace.proj (𝕜 := ℂ) j +
            (p.1 j * (p.2 : ℂ)) •
              fderiv ℂ (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) ((p.2 : ℂ) • p.1)))
      (U ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine continuousOn_sum fun j _ ↦ ContinuousOn.add ?_ ?_
    · have hfd1 : ContinuousOn (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) (unitBall n) :=
        (continuousOn_fderiv_of_differentiableOn hf).clm_apply continuousOn_const
      exact (hfd1.comp hsmul_cont.continuousOn hmaps).smul continuousOn_const
    · have hcoord : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ p.1 j * (p.2 : ℂ)) :=
        ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp continuous_fst).mul
          (Complex.continuous_ofReal.comp continuous_snd)
      have hfd2 : ContinuousOn
          (fderiv ℂ (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1))) (unitBall n) :=
        continuousOn_fderiv_of_differentiableOn
          (differentiableOn_fderiv_apply_of_differentiableOn hf (EuclideanSpace.single j 1))
      exact hcoord.continuousOn.smul (hfd2.comp hsmul_cont.continuousOn hmaps)
  have h3 : ContinuousOn
      (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        ∑ j : Fin n, p.1 j * fderiv ℂ f ((p.2 : ℂ) • p.1) (EuclideanSpace.single j 1))
      (U ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine continuousOn_sum fun j _ ↦ ContinuousOn.mul ?_ ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp continuous_fst).continuousOn
    · have hfd1 : ContinuousOn (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) (unitBall n) :=
        (continuousOn_fderiv_of_differentiableOn hf).clm_apply continuousOn_const
      exact hfd1.comp hsmul_cont.continuousOn hmaps
  have h4 : ContinuousOn
      (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ (p.2 : ℂ) • fderiv ℂ g ((p.2 : ℂ) • p.1))
      (U ×ˢ Set.uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn.smul
      ((continuousOn_fderiv_of_differentiableOn hg).comp hsmul_cont.continuousOn hmaps)
  exact (h1.smul h2).add (h3.smul h4)

/-- The Riemann–Stieltjes operator `riemannStieltjesOp g f` is holomorphic on `unitBall n`
whenever `f` and `g` are holomorphic on `unitBall n`. -/
theorem differentiableOn_riemannStieltjesOp {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n)) :
    DifferentiableOn ℂ (riemannStieltjesOp g f) (unitBall n) := by
  intro z₀ hz₀
  have hmaps : MapsTo (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ (p.2 : ℂ) • p.1)
      (unitBall n ×ˢ Set.uIcc (0 : ℝ) 1) (unitBall n) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa only [coe_smul] using real_smul_mem_unitBall (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hz
  have hF₁ : ContinuousOn (Function.uncurry fun z t ↦ riemannStieltjesIntegrand f g z t)
      (unitBall n ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have heq : (Function.uncurry fun z t ↦ riemannStieltjesIntegrand f g z t) =
        fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
          (∑ j : Fin n,
            p.1 j * fderiv ℂ f ((p.2 : ℂ) • p.1) (EuclideanSpace.single j 1)) *
            g ((p.2 : ℂ) • p.1) := by
      ext ⟨z, t⟩; simp only [Function.uncurry_apply_pair, riemannStieltjesIntegrand_apply, coe_smul]
    rw [heq]
    have hsmul_cont : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ (p.2 : ℂ) • p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
    refine ContinuousOn.mul ?_ (hg.continuousOn.comp hsmul_cont.continuousOn hmaps)
    refine continuousOn_sum fun j _ ↦ ContinuousOn.mul ?_ ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp continuous_fst).continuousOn
    · have hfd1 : ContinuousOn (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) (unitBall n) :=
        (continuousOn_fderiv_of_differentiableOn hf).clm_apply continuousOn_const
      exact hfd1.comp hsmul_cont.continuousOn hmaps
  have hF₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      DifferentiableOn ℂ (fun y ↦ riemannStieltjesIntegrand f g y t) (unitBall n) :=
    fun t ht y hy ↦
      (hasFDerivAt_riemannStieltjesIntegrand hf hg
        (hmaps (Set.mk_mem_prod hy ht))).differentiableAt.differentiableWithinAt
  have hF₃ : ContinuousOn
      (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        fderiv ℂ (fun y ↦ riemannStieltjesIntegrand f g y p.2) p.1)
      (unitBall n ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine (continuousOn_riemannStieltjesIntegrandFDeriv hf hg Subset.rfl).congr ?_
    rintro ⟨z, t⟩ hzt
    exact (hasFDerivAt_riemannStieltjesIntegrand hf hg (hmaps hzt)).fderiv
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    ((isOpen_unitBall n).mem_nhds hz₀) hF₁ hF₂ hF₃
  exact hfderiv.differentiableAt.differentiableWithinAt

private lemma hasDerivAt_radialDeriv_mul_comp_real_smul
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    {z : EuclideanSpace ℂ (Fin n)} {t : ℝ} (htz : (t : ℂ) • z ∈ unitBall n) :
    HasDerivAt (fun s : ℝ ↦ radialDeriv f (s • z) * g (s • z))
      (riemannStieltjesIntegrandFDeriv f g z t z) t := by
  let L : ℝ →L[ℝ] EuclideanSpace ℂ (Fin n) := Complex.ofRealCLM.smulRight z
  have hL_apply : ∀ s : ℝ, L s = (s : ℂ) • z := fun _ ↦ rfl
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ j : Fin n, (s : ℂ) * z j * fderiv ℂ f (L s) (EuclideanSpace.single j 1))
      (∑ j : Fin n,
        (z j * fderiv ℂ f ((t : ℂ) • z) (EuclideanSpace.single j 1) +
        (z j * (t : ℂ)) *
          fderiv ℂ (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) ((t : ℂ) • z) z)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z j) ((1 : ℂ) * z j) t :=
      (Complex.ofRealCLM.hasDerivAt).mul_const (z j)
    rw [one_mul] at hc
    have hfd_at : DifferentiableAt ℂ
        (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) (L t) :=
      (differentiableOn_fderiv_apply_of_differentiableOn hf
        (EuclideanSpace.single j 1) _ htz).differentiableAt ((isOpen_unitBall n).mem_nhds htz)
    have hL_deriv : HasDerivAt L z t := L.hasDerivAt.congr_deriv (by simp [L])
    have hterm2 : HasDerivAt
        (fun s : ℝ ↦ fderiv ℂ f (L s) (EuclideanSpace.single j 1))
        (fderiv ℂ (fun w ↦ fderiv ℂ f w (EuclideanSpace.single j 1)) ((t : ℂ) • z) z) t :=
      (hfd_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hL_deriv
    exact (hc.mul hterm2).congr_deriv (by rw [hL_apply]; ring)
  have hg_at : DifferentiableAt ℂ g (L t) :=
    (hg _ htz).differentiableAt ((isOpen_unitBall n).mem_nhds htz)
  have hg_comp : HasDerivAt (fun s : ℝ ↦ g (L s))
      (fderiv ℂ g ((t : ℂ) • z) z) t :=
    (hg_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      (L.hasDerivAt.congr_deriv (by simp [L]))
  have heq : (fun s : ℝ ↦ radialDeriv f (s • z) * g (s • z)) =
      fun s : ℝ ↦
        (∑ j : Fin n, (s : ℂ) * z j * fderiv ℂ f (L s) (EuclideanSpace.single j 1)) *
          g (L s) := by
    funext s
    rw [radialDeriv_eq_sum_partialDeriv]
    congr 1
  rw [heq]
  exact (hsum.mul hg_comp).congr_deriv (by
    simp only [riemannStieltjesIntegrandFDeriv, L, add_apply, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, Finset.sum_add_distrib, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
      ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply]
    rw [add_mul, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma hasDerivAt_integral_riemannStieltjes_comp
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    {γ : ℂ → EuclideanSpace ℂ (Fin n)} (hγ_cont : Continuous γ)
    (hγ_deriv : ∀ u : ℂ, HasDerivAt γ (γ u) u)
    {U₀ : Set ℂ} (hU₀_open : IsOpen U₀) (h0 : (0 : ℂ) ∈ U₀)
    (hU₀_sub : ∀ u ∈ U₀, γ u ∈ unitBall n) :
    HasDerivAt (fun u : ℂ ↦ riemannStieltjesOp g f (γ u))
      (∫ t in (0 : ℝ)..1, riemannStieltjesIntegrandFDeriv f g (γ 0) t (γ 0)) 0 := by
  have hU₀_mem : U₀ ∈ 𝓝 (0 : ℂ) := hU₀_open.mem_nhds h0
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU₀_open 0 h0
  have hmaps : MapsTo (fun p : ℂ × ℝ ↦ (p.2 : ℂ) • γ p.1)
      (U₀ ×ˢ Set.uIcc (0 : ℝ) 1) (unitBall n) := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa only [coe_smul] using
      real_smul_mem_unitBall (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) (hU₀_sub u hu)
  let F : ℂ → ℝ → ℂ := fun u t ↦ riemannStieltjesIntegrand f g (γ u) t
  let F' : ℂ → ℝ → ℂ := fun u t ↦ riemannStieltjesIntegrandFDeriv f g (γ u) t (γ u)
  have hF'_cont : ContinuousOn (Function.uncurry F') (U₀ ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hpair : MapsTo (fun p : ℂ × ℝ ↦ (γ p.1, p.2))
        (U₀ ×ˢ Set.uIcc (0 : ℝ) 1) (unitBall n ×ˢ Set.uIcc (0 : ℝ) 1) :=
      fun p hp ↦ ⟨hU₀_sub p.1 hp.1, hp.2⟩
    exact ((continuousOn_riemannStieltjesIntegrandFDeriv hf hg Subset.rfl).comp
      ((hγ_cont.comp continuous_fst).prodMk continuous_snd).continuousOn hpair).clm_apply
      (hγ_cont.comp continuous_fst).continuousOn
  let s : Set ℂ := Metric.closedBall (0 : ℂ) (δ / 2)
  have hs_sub : s ⊆ U₀ :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball_sub
  have hs_mem : s ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds 0 (half_pos hδ_pos)
  obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall (0 : ℂ) (δ / 2)).prod isCompact_uIcc)
    |>.exists_bound_of_continuousOn
      (hF'_cont.mono (Set.prod_mono hs_sub Subset.rfl))
  have hF_meas : ∀ᶠ u in 𝓝 (0 : ℂ),
      AEStronglyMeasurable (F u) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    filter_upwards [hU₀_mem] with u hu
    rw [Set.uIoc_of_le zero_le_one]
    exact ((continuousOn_riemannStieltjesIntegrand_Icc hf hg (hU₀_sub u hu)).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F 0) volume 0 1 := by
    simpa [F] using intervalIntegrable_riemannStieltjesIntegrand hf hg (hU₀_sub 0 h0)
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    have hcont0 : ContinuousOn (F' 0) (Icc (0 : ℝ) 1) := by
      have hpair : MapsTo (fun t : ℝ ↦ ((0 : ℂ), t)) (Icc (0 : ℝ) 1)
          (U₀ ×ˢ Set.uIcc (0 : ℝ) 1) :=
        fun t ht ↦ ⟨h0, by rwa [Set.uIcc_of_le zero_le_one]⟩
      have hF'_eq : F' 0 = Function.uncurry F' ∘ fun t : ℝ ↦ ((0 : ℂ), t) := rfl
      rw [hF'_eq]
      exact hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn hpair
    rw [Set.uIoc_of_le zero_le_one]
    exact (hcont0.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound_ev : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ u ∈ s, ‖F' u t‖ ≤ M := by
    refine Filter.Eventually.of_forall fun t ht u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : (u, t) ∈ s ×ˢ Set.uIcc (0 : ℝ) 1 :=
      ⟨hu, by rw [Set.uIcc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self ht⟩
    simpa only [Function.uncurry_apply_pair] using hM (u, t) hmem
  have hdiff_ev : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ u ∈ s,
      HasDerivAt (fun w : ℂ ↦ F w t) (F' u t) u := by
    refine Filter.Eventually.of_forall fun t ht u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.Ioc_subset_Icc_self ht
    exact (hasFDerivAt_riemannStieltjesIntegrand hf hg
      (hmaps (Set.mk_mem_prod (hs_sub hu) ht'))).comp_hasDerivAt u (hγ_deriv u)
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F')
    hs_mem hF_meas hF_int hF'_meas hbound_ev intervalIntegrable_const hdiff_ev).2
  simpa only [F, F', riemannStieltjesOp_def] using hd

/-- **Fundamental first-order identity for the Riemann–Stieltjes operator.** For `f` and `g`
holomorphic on `unitBall n` and `z ∈ unitBall n`, `radialDeriv (riemannStieltjesOp g f) z =
radialDeriv f z * g z`. -/
theorem radialDeriv_riemannStieltjesOp {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    radialDeriv (riemannStieltjesOp g f) z = radialDeriv f z * g z := by
  have hslice := hasDerivAt_comp_exp_smul (isOpen_unitBall n)
    (differentiableOn_riemannStieltjesOp hf hg)
    (by simpa using hz : Complex.exp (0 : ℂ) • z ∈ unitBall n)
  rw [Complex.exp_zero, one_smul] at hslice
  let U₀ : Set ℂ := {u : ℂ | Complex.exp u • z ∈ unitBall n}
  have hU₀_open : IsOpen U₀ :=
    (isOpen_unitBall n).preimage (Complex.continuous_exp.smul continuous_const)
  have h0 : (0 : ℂ) ∈ U₀ := by simpa [U₀] using hz
  have hint_deriv' : HasDerivAt (fun u : ℂ ↦ riemannStieltjesOp g f (Complex.exp u • z))
      (∫ t in (0 : ℝ)..1, riemannStieltjesIntegrandFDeriv f g z t z) 0 := by
    have hd := hasDerivAt_integral_riemannStieltjes_comp (γ := fun u : ℂ ↦ Complex.exp u • z)
      hf hg (Complex.continuous_exp.smul continuous_const)
      (fun u : ℂ ↦ (Complex.hasDerivAt_exp u).smul_const z) hU₀_open h0 fun _ hu ↦ hu
    simpa only [Complex.exp_zero, one_smul] using hd
  have hftc : (∫ t in (0 : ℝ)..1, riemannStieltjesIntegrandFDeriv f g z t z) =
      radialDeriv f z * g z := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ radialDeriv f (s • z) * g (s • z))
          (riemannStieltjesIntegrandFDeriv f g z t z) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htz : (t : ℂ) • z ∈ unitBall n := by
        simpa only [coe_smul] using
          real_smul_mem_unitBall (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hz
      exact hasDerivAt_radialDeriv_mul_comp_real_smul hf hg htz
    have hint_g : IntervalIntegrable
        (fun t : ℝ ↦ riemannStieltjesIntegrandFDeriv f g z t z) volume 0 1 := by
      have hpair : MapsTo (fun t : ℝ ↦ (z, t)) (Icc (0 : ℝ) 1) (unitBall n ×ˢ Set.uIcc (0 : ℝ) 1) :=
        fun t ht ↦ ⟨hz, by rwa [Set.uIcc_of_le zero_le_one]⟩
      have hcont : ContinuousOn (fun t : ℝ ↦ riemannStieltjesIntegrandFDeriv f g z t z)
          (Icc (0 : ℝ) 1) :=
        ((continuousOn_riemannStieltjesIntegrandFDeriv hf hg Subset.rfl).comp
          (continuous_const.prodMk continuous_id).continuousOn hpair).clm_apply
          continuousOn_const
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_g).trans (by simp)
  exact (hslice.unique hint_deriv').trans hftc

/-- **Second-order radial derivative identity for the Riemann–Stieltjes operator.** For `f` and
`g` holomorphic on `unitBall n` and `z ∈ unitBall n`,
`(radialDeriv^[2] (riemannStieltjesOp g f)) z = (radialDeriv^[2] f) z * g z +
radialDeriv f z * radialDeriv g z`. -/
theorem iterate_two_radialDeriv_riemannStieltjesOp {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[2] (riemannStieltjesOp g f)) z =
      (radialDeriv^[2] f) z * g z + radialDeriv f z * radialDeriv g z := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [radialDeriv_congr (isOpen_unitBall n) (fun _ hw ↦ radialDeriv_riemannStieltjesOp hf hg hw) hz]
  exact radialDeriv_mul
    ((differentiableOn_radialDeriv (isOpen_unitBall n) hf z hz).differentiableAt
      ((isOpen_unitBall n).mem_nhds hz))
    ((hg z hz).differentiableAt ((isOpen_unitBall n).mem_nhds hz))

end RiemannStieltjes

/-! ### Non-Vacuity Witness on Monomials in `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Concrete non-vacuity witness on monomials in `EuclideanSpace ℂ (Fin 2)`: for
`f(z) = z 0 ^ 2 * z 1` and `g(z) = z 0 * z 1 ^ 2`, `riemannStieltjesOp g f z =
(1 / 2) * (z 0 ^ 3 * z 1 ^ 3)` on `unitBall 2`, with first and second radial derivatives
`3 * (z 0 ^ 3 * z 1 ^ 3)` and `18 * (z 0 ^ 3 * z 1 ^ 3)`, and nonzero evaluation at
`z₀ = (1 / 2) e₀ + (1 / 2) e₁ ∈ unitBall 2`. -/
theorem riemannStieltjesOp_fin2_monomial_witness :
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 0 ^ 2 * z 1
    let g : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 0 * z 1 ^ 2
    let z₀ : EuclideanSpace ℂ (Fin 2) :=
      (1 / 2 : ℂ) • EuclideanSpace.single 0 1 + (1 / 2 : ℂ) • EuclideanSpace.single 1 1
    z₀ ∈ unitBall 2 ∧
      (∀ z ∈ unitBall 2, riemannStieltjesOp g f z = (1 / 2 : ℂ) * (z 0 ^ 3 * z 1 ^ 3)) ∧
      (∀ z ∈ unitBall 2, radialDeriv (riemannStieltjesOp g f) z = 3 * (z 0 ^ 3 * z 1 ^ 3)) ∧
      (∀ z ∈ unitBall 2,
        (radialDeriv^[2] (riemannStieltjesOp g f)) z = 18 * (z 0 ^ 3 * z 1 ^ 3)) ∧
      riemannStieltjesOp g f z₀ = 1 / 128 ∧
      riemannStieltjesOp g f z₀ ≠ 0 := by
  intro f g z₀
  have hf_diff : Differentiable ℂ f :=
    (((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable.pow 2).fun_mul
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable)
  have hg_diff : Differentiable ℂ g :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable.fun_mul
      ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable.pow 2))
  have hf_rad : ∀ w : EuclideanSpace ℂ (Fin 2), radialDeriv f w = 3 * (w 0 ^ 2 * w 1) := by
    intro w
    have h := radialDeriv_monomial ![2, 1] w
    rw [show (fun x : EuclideanSpace ℂ (Fin 2) ↦ ∏ j : Fin 2, x j ^ (![2, 1] j)) =
        f from funext fun x ↦ by simp [f, Fin.prod_univ_two]] at h
    simpa [f, Fin.sum_univ_two, Fin.prod_univ_two] using h
  have hf_rad2 : ∀ w : EuclideanSpace ℂ (Fin 2),
      (radialDeriv^[2] f) w = 9 * (w 0 ^ 2 * w 1) := by
    intro w
    have h := iterate_radialDeriv_monomial ![2, 1] 2 w
    rw [show (fun x : EuclideanSpace ℂ (Fin 2) ↦ ∏ j : Fin 2, x j ^ (![2, 1] j)) =
        f from funext fun x ↦ by simp [f, Fin.prod_univ_two]] at h
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    rw [h]
    norm_num
  have hg_rad : ∀ w : EuclideanSpace ℂ (Fin 2), radialDeriv g w = 3 * (w 0 * w 1 ^ 2) := by
    intro w
    have h := radialDeriv_monomial ![1, 2] w
    rw [show (fun x : EuclideanSpace ℂ (Fin 2) ↦ ∏ j : Fin 2, x j ^ (![1, 2] j)) =
        g from funext fun x ↦ by simp [g, Fin.prod_univ_two]] at h
    simpa [g, Fin.sum_univ_two, Fin.prod_univ_two] using h
  have hz₀_mem : z₀ ∈ unitBall 2 := by
    rw [mem_unitBall_iff]
    have hsq : ‖z₀‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [z₀, Fin.sum_univ_two, EuclideanSpace.single]
      norm_num
    nlinarith [norm_nonneg z₀]
  have hop : ∀ z ∈ unitBall 2, riemannStieltjesOp g f z = (1 / 2 : ℂ) * (z 0 ^ 3 * z 1 ^ 3) := by
    intro z _
    rw [riemannStieltjesOp_eq_intervalIntegral_div]
    have hcongr : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        radialDeriv f (t • z) * g (t • z) / (t : ℂ) =
          (3 * (z 0 ^ 3 * z 1 ^ 3)) * (t : ℂ) ^ 5 := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
      have h0 : (t • z) 0 = (t : ℂ) * z 0 := by
        rw [PiLp.smul_apply, Complex.real_smul]
      have h1 : (t • z) 1 = (t : ℂ) * z 1 := by
        rw [PiLp.smul_apply, Complex.real_smul]
      rw [hf_rad]
      simp only [g, h0, h1]
      field_simp [ht0]
    have hpow : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ 5) = (1 / 6 : ℂ) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 6 / 6) ((t : ℂ) ^ 5) t := by
        intro t _
        exact ((Complex.ofRealCLM.hasDerivAt.pow 6).div_const (6 : ℂ)).congr_deriv (by
          simp)
      have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ 5) volume 0 1 :=
        ((Complex.continuous_ofReal.pow 5).continuousOn).intervalIntegrable_of_Icc zero_le_one
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).trans (by norm_num)
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr),
      intervalIntegral.integral_const_mul, hpow]
    ring
  have hrad1 : ∀ z ∈ unitBall 2,
      radialDeriv (riemannStieltjesOp g f) z = 3 * (z 0 ^ 3 * z 1 ^ 3) := by
    intro z hz
    rw [radialDeriv_riemannStieltjesOp hf_diff.differentiableOn hg_diff.differentiableOn hz,
      hf_rad]
    simp only [g]
    ring
  have hrad2 : ∀ z ∈ unitBall 2,
      (radialDeriv^[2] (riemannStieltjesOp g f)) z = 18 * (z 0 ^ 3 * z 1 ^ 3) := by
    intro z hz
    rw [iterate_two_radialDeriv_riemannStieltjesOp
      hf_diff.differentiableOn hg_diff.differentiableOn hz, hf_rad2, hf_rad, hg_rad]
    simp only [g]
    ring
  have hz₀_val : riemannStieltjesOp g f z₀ = 1 / 128 := by
    rw [hop z₀ hz₀_mem]
    simp [z₀, EuclideanSpace.single]
    norm_num
  exact ⟨hz₀_mem, hop, hrad1, hrad2, hz₀_val, by rw [hz₀_val]; norm_num⟩

end Witnesses

end Complex
