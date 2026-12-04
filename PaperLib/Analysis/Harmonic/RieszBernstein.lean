module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic
public import PaperLib.Analysis.Harmonic.RieszBernsteinCore1

/-!
# Fejér–Riesz Trigonometric Interpolation and Multivariate Riesz–Bernstein Inequality

This module formalizes the classical $2m$-node Fejér–Riesz interpolation formula for
trigonometric polynomials of degree at most $m$, the associated Fejér kernel identities,
Bernstein's derivative inequality, and multivariate $d$-variate extensions including
block-structured trigonometric polynomials over jointly $\mathbb{F}_2$-independent blocks.

## Main Definitions

* `fejerRieszNode`: The $2m$ Fejér–Riesz interpolation nodes $t_k = \frac{(2k+1)\pi}{2m}$.
* `fejerRieszWeight`: The positive Riesz weights $w_k = \frac{1}{4m^2 \sin^2(t_k/2)}$.
* `fejerKernel`: The order-$m$ Fejér kernel $K_m(\theta) = \sum_{|j|<m} (1 - |j|/m) e^{ij\theta}$.
* `trigPoly`, `trigPolyDeriv`, `realTrigPoly`: Degree-$m$ complex and real trigonometric
  polynomials and their derivatives.
* `mvTrigPoly`, `mvMixedDeriv`: Multivariate $d$-variate trigonometric polynomials and
  their mixed partial derivatives.
* `JointlyF2Independent`: Joint $\mathbb{F}_2$-linear independence of indicator vectors of
  $d$ coordinate blocks in $\mathrm{Fin}\, n$.
* `ambientTrigPoly`, `blockMixedDeriv`, `blockStructuredTrigPoly`: Ambient $n$-variate
  trigonometric polynomials, mixed block-directional derivatives, and block-structured
  trigonometric polynomials.

## Main Results

* `fejerKernel_closed_form`: $K_m(\theta) = \frac{1}{m}
\left(\frac{\sin(m\theta/2)}{\sin(\theta/2)}\right)^2$
  for $\sin(\theta/2) \ne 0$.
* `sum_fejerRieszWeight`: $\sum_{k=0}^{2m-1} w_k = 1$.
* `riesz_interpolation_zero`, `riesz_interpolation`: Exact Riesz interpolation formula for
  $P'(0)$ and $P'(\theta)$.
* `bernstein_ineq_zero`, `bernstein_ineq`, `bernstein_ineq_real_zero`: Bernstein's derivative
  inequality $\|P'(0)\| \le m \|P\|_\infty$ and $\|P'(\theta)\| \le m \|P\|_\infty$.
* `mv_riesz_interpolation`, `mv_riesz_bernstein_ineq`: Multivariate $d$-variate Riesz
  interpolation and Bernstein inequality for mixed partial derivatives.
* `block_riesz_interpolation`, `block_riesz_bernstein_ineq`,
  `block_structured_riesz_bernstein_of_jointlyF2Independent`: Multivariate Riesz–Bernstein
  inequalities over coordinate blocks and jointly $\mathbb{F}_2$-independent blocks.
-/

@[expose] public section

namespace PaperLib.Analysis.Harmonic.RieszBernstein

open scoped BigOperators

/-! ### Section 1: Fejér–Riesz Interpolation Nodes and Weights -/

/-- Existence of a dual $\mathbb{F}_2$-biorthogonal family for jointly $\mathbb{F}_2$-independent
blocks. -/
lemma JointlyF2Independent.exists_dual_zmod2 {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) :
    ∃ u : Fin d → Fin n → ZMod 2,
      ∀ r s : Fin d, (∑ j : Fin n, blockIndicatorZMod2 (B r) j * u s j) =
        if r = s then 1 else 0 := by
  let f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun x => ∑ r : Fin d, x r • blockIndicatorZMod2 (B r)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    ext r
    exact Fintype.linearIndependent_iff.mp hB x hx r
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hker
  refine ⟨fun s j => g (Pi.single j 1) s, fun r s => ?_⟩
  have hfr : f (Pi.single r 1) = blockIndicatorZMod2 (B r) := by
    simp [f, Pi.single_apply]
  have hdecomp : blockIndicatorZMod2 (B r) =
      ∑ j : Fin n, blockIndicatorZMod2 (B r) j • Pi.single j (1 : ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  have hgf : g (blockIndicatorZMod2 (B r)) = Pi.single r 1 := by
    rw [← hfr]
    exact LinearMap.congr_fun hg (Pi.single r 1)
  have hval := congr_fun hgf s
  rw [hdecomp, map_sum] at hval
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hval
  rw [hval]
  by_cases h : r = s
  · simp [h]
  · simp [h, Ne.symm h]

/-- Existence of a dual real biorthogonal family for jointly $\mathbb{F}_2$-independent
blocks. -/
lemma JointlyF2Independent.exists_dual_real {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) :
    ∃ u : Fin d → Fin n → ℝ,
      ∀ r s : Fin d, (∑ j : Fin n, blockIndicatorReal (B r) j * u s j) =
        if r = s then 1 else 0 := by
  have hli : LinearIndependent ℝ (fun r => blockIndicatorReal (B r)) := hB.linearIndependent_real
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x j => ∑ r : Fin d, x r * blockIndicatorReal (B r) j
      map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hsum : ∑ r : Fin d, x r • blockIndicatorReal (B r) = 0 := by
      ext j
      simpa [f] using congr_fun hx j
    have h0 := Fintype.linearIndependent_iff.mp hli x hsum
    ext r
    exact h0 r
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨fun s j => g (Pi.single j 1) s, fun r s => ?_⟩
  have hf : f (Pi.single r 1) = blockIndicatorReal (B r) := by
    ext j
    simp [f, Pi.single_apply]
  have hdecomp : blockIndicatorReal (B r) =
      ∑ j : Fin n, blockIndicatorReal (B r) j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have h1 : g (blockIndicatorReal (B r)) s =
      ∑ j : Fin n, blockIndicatorReal (B r) j * g (Pi.single j 1) s := by
    conv_lhs => rw [hdecomp]
    simp [map_sum, map_smul]
  have h2 : g (blockIndicatorReal (B r)) s = if r = s then 1 else 0 := by
    rw [← hf]
    have hgf := LinearMap.congr_fun hg (Pi.single r 1)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hgf
    rw [hgf, Pi.single_apply]
    by_cases h : r = s
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← h1, h2]

/-- An ambient $n$-variate trigonometric polynomial supported on a finite frequency set
$S \subseteq \mathbb{Z}^n$. -/
noncomputable def ambientTrigPoly {n : ℕ} (S : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ α ∈ S, c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ))

/-- The mixed block-directional derivative $D_{B_1} \cdots D_{B_d} P(x)$ along $d$ blocks
$B_1, \dots, B_d \subseteq \mathrm{Fin}\, n$. -/
noncomputable def blockMixedDeriv {d n : ℕ} (B : Fin d → Finset (Fin n))
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ α ∈ S,
    (∏ r : Fin d, Complex.I * ∑ j ∈ B r, (α j : ℂ)) * c α *
      Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ))

/-- Exact $d$-variate Riesz interpolation formula for the mixed block-directional derivative
$D_{B_1} \cdots D_{B_d} P(x)$ of an ambient $n$-variate trigonometric polynomial. -/
theorem block_riesz_interpolation {d n : ℕ} (B : Fin d → Finset (Fin n))
    {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r)
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (hS : ∀ α ∈ S, ∀ r : Fin d, |∑ j ∈ B r, α j| ≤ (deg r : ℤ)) (x : Fin n → ℝ) :
    blockMixedDeriv B S c x =
      (∏ r : Fin d, (deg r : ℂ)) *
        ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            ambientTrigPoly S c
              (fun j => x j + ∑ r : Fin d,
                  mvFejerRieszNode deg k r * blockIndicatorReal (B r) j) := by
  unfold blockMixedDeriv ambientTrigPoly
  symm
  trans ∑ α ∈ S, (∏ r : Fin d, (deg r : ℂ)) *
    ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
      ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
        (c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) *
          ((x j + ∑ r : Fin d, mvFejerRieszNode deg k r * blockIndicatorReal (B r) j : ℝ) : ℂ)))
  · rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  · refine Finset.sum_congr rfl fun α hα => ?_
    have hexp : ∀ k : (∀ r : Fin d, Fin (2 * deg r)),
        Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) *
          ((x j + ∑ r : Fin d, mvFejerRieszNode deg k r * blockIndicatorReal (B r) j : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ)) *
          Complex.exp (Complex.I * ∑ r : Fin d,
            ((∑ j ∈ B r, α j : ℤ) : ℂ) * (mvFejerRieszNode deg k r : ℂ)) := by
      intro k
      rw [← Complex.exp_add]
      congr 1
      rw [← mul_add]
      congr 1
      have h1 : ∑ j : Fin n, (α j : ℂ) *
          ((x j + ∑ r : Fin d, mvFejerRieszNode deg k r * blockIndicatorReal (B r) j : ℝ) : ℂ) =
          (∑ j : Fin n, (α j : ℂ) * (x j : ℂ)) +
          ∑ j : Fin n, ∑ r : Fin d,
            (α j : ℂ) * ((mvFejerRieszNode deg k r : ℂ) * (blockIndicatorReal (B r) j : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [mul_add, Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Int.cast_sum, Finset.sum_mul]
      calc ∑ j : Fin n,
            (α j : ℂ) * ((mvFejerRieszNode deg k r : ℂ) * (blockIndicatorReal (B r) j : ℂ))
          = ∑ j : Fin n, if j ∈ B r then (α j : ℂ) * (mvFejerRieszNode deg k r : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              unfold blockIndicatorReal
              split_ifs <;> simp
        _ = ∑ j ∈ B r, (α j : ℂ) * (mvFejerRieszNode deg k r : ℂ) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hmode := mv_riesz_mode_identity hdeg (α := fun r => ∑ j ∈ B r, α j) (hS α hα)
    calc (∏ r : Fin d, (deg r : ℂ)) *
          ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
            ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
              (c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) *
                ((x j + ∑ r : Fin d,
                    mvFejerRieszNode deg k r * blockIndicatorReal (B r) j : ℝ) : ℂ)))
        = ((∏ r : Fin d, (deg r : ℂ)) *
            ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
              ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ r : Fin d,
                  ((∑ j ∈ B r, α j : ℤ) : ℂ) * (mvFejerRieszNode deg k r : ℂ))) *
            (c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ))) := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hexp k]
          ring
      _ = (∏ r : Fin d, Complex.I * ((∑ j ∈ B r, α j : ℤ) : ℂ)) *
            (c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ))) := by
          rw [hmode]
      _ = (∏ r : Fin d, Complex.I * ∑ j ∈ B r, (α j : ℂ)) * c α *
            Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ)) := by
          simp_rw [Int.cast_sum]
          ring

/-- Multivariate $d$-variate Riesz–Bernstein inequality for mixed block-directional derivatives
along $d$ coordinate blocks $B_1, \dots, B_d \subseteq \mathrm{Fin}\, n$. -/
theorem block_riesz_bernstein_ineq {d n : ℕ} (B : Fin d → Finset (Fin n))
    {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r)
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (hS : ∀ α ∈ S, ∀ r : Fin d, |∑ j ∈ B r, α j| ≤ (deg r : ℤ))
    (x : Fin n → ℝ) {M : ℝ} (hM : ∀ y : Fin n → ℝ, ‖ambientTrigPoly S c y‖ ≤ M) :
    ‖blockMixedDeriv B S c x‖ ≤ (∏ r : Fin d, (deg r : ℝ)) * M := by
  rw [block_riesz_interpolation B hdeg S c hS x, norm_mul, norm_prod]
  simp only [Complex.norm_natCast]
  have hprod_nonneg : 0 ≤ ∏ r : Fin d, (deg r : ℝ) := by positivity
  calc
    (∏ r : Fin d, (deg r : ℝ)) *
        ‖∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            ambientTrigPoly S c
              (fun j => x j + ∑ r : Fin d, mvFejerRieszNode deg k r * blockIndicatorReal (B r) j)‖
      ≤ (∏ r : Fin d, (deg r : ℝ)) *
        ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ‖((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            ambientTrigPoly S c
              (fun j => x j + ∑ r : Fin d,
                  mvFejerRieszNode deg k r * blockIndicatorReal (B r) j)‖ := by
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hprod_nonneg
    _ ≤ (∏ r : Fin d, (deg r : ℝ)) *
        ∑ k : (∀ r : Fin d, Fin (2 * deg r)), mvFejerRieszWeight deg k * M := by
        apply mul_le_mul_of_nonneg_left _ hprod_nonneg
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hsign : |mvFejerRieszSign deg k| = 1 := by
          unfold mvFejerRieszSign
          rw [Finset.abs_prod]
          simp
        have hw : 0 < mvFejerRieszWeight deg k := mvFejerRieszWeight_pos hdeg k
        rw [hsign, one_mul, abs_of_pos hw]
        exact mul_le_mul_of_nonneg_left (hM _) hw.le
    _ = (∏ r : Fin d, (deg r : ℝ)) * M := by
        rw [← Finset.sum_mul, sum_mvFejerRieszWeight hdeg, one_mul]

/-- A block-structured $n$-variate trigonometric polynomial whose frequencies are integer
linear combinations of the block indicator vectors $\mathbf{1}_{B_1}, \dots, \mathbf{1}_{B_d}$:
$P(x) = \sum_{\beta \in \prod [-m_r,
    m_r]} c_\beta \exp\!\left(i \sum_{r=1}^d \beta_r \sum_{j \in B_r} x_j\right)$. -/
noncomputable def blockStructuredTrigPoly {d n : ℕ} (B : Fin d → Finset (Fin n))
    (deg : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ β ∈ multiIndexBox deg,
    c β * Complex.exp
      (Complex.I * ∑ r : Fin d, (β r : ℂ) * ∑ j ∈ B r, (x j : ℂ))

/-- Pulling back a block-structured trigonometric polynomial along a real dual basis
recovers the underlying $d$-variate trigonometric polynomial `mvTrigPoly deg c`. -/
lemma blockStructuredTrigPoly_comp_dual {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (deg : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ) (u : Fin d → Fin n → ℝ)
    (hu : ∀ r s : Fin d, (∑ j : Fin n, blockIndicatorReal (B r) j * u s j) =
      if r = s then 1 else 0)
    (θ : Fin d → ℝ) :
    blockStructuredTrigPoly B deg c (fun j => ∑ s : Fin d, θ s * u s j) =
      mvTrigPoly deg c θ := by
  have hsum : ∀ r : Fin d, ∑ j ∈ B r, ∑ s : Fin d, θ s * u s j = θ r := by
    intro r
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin d, ∑ j ∈ B r, θ s * u s j = θ s * (if r = s then 1 else 0) := by
      intro s
      rw [← Finset.mul_sum, ← hu r s]
      congr 1
      simp only [blockIndicatorReal, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
        Finset.univ_inter]
    simp [hinner]
  unfold blockStructuredTrigPoly mvTrigPoly
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 3
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [← Complex.ofReal_sum, hsum r]

/-- Multivariate $d$-variate Riesz–Bernstein inequality for block-structured trigonometric
polynomials over jointly $\mathbb{F}_2$-independent blocks:
the mixed partial derivative of the underlying $d$-variate polynomial at any point $\theta$
is bounded by $\left(\prod_{r=1}^d m_r\right) M$ whenever $\|P(y)\| \le M$ on $\mathbb{R}^n$. -/
theorem block_structured_riesz_bernstein_of_jointlyF2Independent {d n : ℕ}
    {B : Fin d → Finset (Fin n)} (hB : JointlyF2Independent B)
    {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r)
    (c : (Fin d → ℤ) → ℂ) (θ : Fin d → ℝ) {M : ℝ}
    (hM : ∀ y : Fin n → ℝ, ‖blockStructuredTrigPoly B deg c y‖ ≤ M) :
    ‖mvMixedDeriv deg c θ‖ ≤ (∏ r : Fin d, (deg r : ℝ)) * M := by
  obtain ⟨u, hu⟩ := hB.exists_dual_real
  refine mv_riesz_bernstein_ineq hdeg c θ (fun y => ?_)
  rw [← blockStructuredTrigPoly_comp_dual deg c u hu y]
  exact hM _

end PaperLib.Analysis.Harmonic.RieszBernstein
