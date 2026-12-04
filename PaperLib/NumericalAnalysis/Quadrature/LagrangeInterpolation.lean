module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lagrange Interpolation Remainders and Interpolatory Unit Quadrature Rules

Affine-invariant Lagrange basis identities, pointwise Lebesgue sums, Banach-valued nodal Lagrange
reconstruction, the Cauchy–Rolle interpolation remainder estimate in real normed spaces, and
interpolatory quadrature rules on `[0, 1]` (including closed Newton–Cotes rules on equidistant
Lobatto nodes and high-order quadrature error bounds for smooth Banach-valued integrands).

## Main declarations

* `Lagrange.eval_basis_affine`, `Lagrange.eval_derivative_basis_affine`: affine invariance of
  Lagrange basis polynomials and scaling of their derivatives under `τ ↦ t₀ + dt * τ` (`dt ≠ 0`).
* `Lagrange.lebesgueSum`: pointwise Lebesgue sum `∑ j, |ℓ_j(t)|`, with `lebesgueSum_nonneg`,
  `one_le_lebesgueSum`, and `continuous_lebesgueSum`.
* `Lagrange.nodalReconstruct`: Banach-valued Lagrange reconstruction `∑ j, ℓ_j(t) • v j`, with
  nodal interpolation, constant/polynomial reproduction, affine invariance, differentiation,
  smoothness, and Lebesgue-sum stability bound.
* `Lagrange.norm_sub_nodalReconstruct_le`, `Lagrange.norm_sub_nodalReconstruct_le_pow`:
  Cauchy–Rolle Lagrange interpolation remainder bounds for `C^{M+1}` Banach-valued functions.
* `Quadrature.UnitRule`: an `n`-point quadrature rule on `[0, 1]` with `eval`, `evalInterval`,
  `weightNorm`, and predicates `IsPositive`, `IsInUnitInterval`, `IsLobatto`, `IsExactOfDegree`
  (characterized on monomials by `Quadrature.UnitRule.isExactOfDegree_iff_pow`).
* `Quadrature.interpolatoryUnitRule`, `Quadrature.isExactOfDegree_interpolatoryUnitRule`,
  `Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree`: existence and uniqueness of degree-`M`
  exact weights for `M + 1` distinct nodes.
* `Quadrature.equidistantUnitNodes`, `Quadrature.closedNewtonCotesRule`: equidistant nodes on
  `[0, 1]` and closed Newton–Cotes quadrature rules.
* `Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff`: `O(dt^{d+2})` quadrature
  error bound for `C^{d+1}` Banach-valued functions.
-/

@[expose] public section

open scoped Polynomial

private theorem poly_eval_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

private theorem iteratedDerivWithin_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (φ : StrongDual ℝ E) {k : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s =
      φ (iteratedDerivWithin k f (Set.Icc a b) s) := by
  have h := φ.iteratedFDerivWithin_comp_left (hf s hs) (uniqueDiffOn_Icc hab) hs le_rfl
  change (iteratedFDerivWithin ℝ k (φ ∘ f) (Set.Icc a b) s) (fun _ ↦ 1) =
    φ ((iteratedFDerivWithin ℝ k f (Set.Icc a b) s) (fun _ ↦ 1))
  rw [h]; rfl

namespace Lagrange

/-! ### Affine invariance of Lagrange basis polynomials -/

section Affine

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

private theorem basis_affine_comp {s : Finset ι} {ξ : ι → F} {t₀ dt : F} (hdt : dt ≠ 0) (m : ι) :
    (Lagrange.basis s (fun k ↦ t₀ + dt * ξ k) m).comp
        (Polynomial.C t₀ + Polynomial.C dt * Polynomial.X) =
      Lagrange.basis s ξ m := by
  simp only [Lagrange.basis, Lagrange.basisDivisor]
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  have hsub : (t₀ + dt * ξ m) - (t₀ + dt * ξ j) = dt * (ξ m - ξ j) := by ring
  have hpoly : Polynomial.C t₀ + Polynomial.C dt * Polynomial.X - Polynomial.C (t₀ + dt * ξ j) =
      Polynomial.C dt * (Polynomial.X - Polynomial.C (ξ j)) := by
    simp only [map_add, map_mul, mul_sub]; ring
  rw [hsub, hpoly, mul_inv_rev, map_mul, ← mul_assoc, mul_assoc (Polynomial.C (ξ m - ξ j)⁻¹),
    ← map_mul, inv_mul_cancel₀ hdt, map_one, mul_one]

/-- Affine invariance of Lagrange basis polynomials under `τ ↦ t₀ + dt * τ` for `dt ≠ 0`. -/
theorem eval_basis_affine {s : Finset ι} {ξ : ι → F} {t₀ dt : F} (hdt : dt ≠ 0) (m : ι) (τ : F) :
    (Lagrange.basis s (fun k ↦ t₀ + dt * ξ k) m).eval (t₀ + dt * τ) =
      (Lagrange.basis s ξ m).eval τ := by
  have h := congrArg (Polynomial.eval τ) (basis_affine_comp (s := s) (ξ := ξ) (t₀ := t₀) hdt m)
  simpa [Polynomial.eval_comp] using h

/-- Affine scaling of derivatives of Lagrange basis polynomials under `τ ↦ t₀ + dt * τ`
for `dt ≠ 0`. -/
theorem eval_derivative_basis_affine {s : Finset ι} {ξ : ι → F} {t₀ dt : F} (hdt : dt ≠ 0)
    (m : ι) (τ : F) :
    (Lagrange.basis s (fun k ↦ t₀ + dt * ξ k) m).derivative.eval (t₀ + dt * τ) =
      dt⁻¹ * (Lagrange.basis s ξ m).derivative.eval τ := by
  have hcomp := congrArg Polynomial.derivative
    (basis_affine_comp (s := s) (ξ := ξ) (t₀ := t₀) hdt m)
  rw [Polynomial.derivative_comp] at hcomp
  have hev := congrArg (Polynomial.eval τ) hcomp
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.derivative_add,
    Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X,
    zero_add, zero_mul, mul_one, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X] at hev
  rw [← hev, ← mul_assoc, inv_mul_cancel₀ hdt, one_mul]

end Affine

/-! ### Pointwise Lebesgue sum -/

/-- The pointwise Lebesgue sum `∑ j, |(Lagrange.basis Finset.univ ξ j).eval t|` for `M + 1`
real nodes `ξ : Fin (M + 1) → ℝ`. -/
noncomputable def lebesgueSum {M : ℕ} (ξ : Fin (M + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t|

theorem lebesgueSum_def {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    lebesgueSum ξ = fun t ↦ ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| := rfl

@[simp, grind =]
theorem lebesgueSum_apply {M : ℕ} (ξ : Fin (M + 1) → ℝ) (t : ℝ) :
    lebesgueSum ξ t = ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| := rfl

/-- The pointwise Lebesgue sum is everywhere nonnegative. -/
theorem lebesgueSum_nonneg {M : ℕ} (ξ : Fin (M + 1) → ℝ) (t : ℝ) : 0 ≤ lebesgueSum ξ t :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For pairwise distinct real nodes `ξ`, the pointwise Lebesgue sum is at least `1` everywhere. -/
theorem one_le_lebesgueSum {M : ℕ} {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (t : ℝ) :
    1 ≤ lebesgueSum ξ t := by
  have hsum : ∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).eval t = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hξ.injOn Finset.univ_nonempty,
      Polynomial.eval_one]
  calc (1 : ℝ) = |∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).eval t| := by
        rw [hsum, abs_one]
    _ ≤ ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| :=
        Finset.abs_sum_le_sum_abs _ _

/-- The pointwise Lebesgue sum is continuous on `ℝ`. -/
theorem continuous_lebesgueSum {M : ℕ} (ξ : Fin (M + 1) → ℝ) : Continuous (lebesgueSum ξ) := by
  rw [lebesgueSum_def]
  have hcont : ∀ j : Fin (M + 1),
      Continuous fun t : ℝ ↦ |(Lagrange.basis Finset.univ ξ j).eval t| := fun j ↦
    (poly_eval_contDiff _ 0).continuous.abs
  fun_prop

/-! ### Vector-valued nodal Lagrange reconstruction -/

section NodalReconstruct

variable {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Vector-valued Lagrange nodal reconstruction `∑ j, (Lagrange.basis Finset.univ ξ j).eval t • v j`
from nodal values `v : Fin (M + 1) → E` at real nodes `ξ : Fin (M + 1) → ℝ`. -/
noncomputable def nodalReconstruct (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (t : ℝ) : E :=
  ∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).eval t • v j

theorem nodalReconstruct_def (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) :
    nodalReconstruct ξ v =
      fun t ↦ ∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).eval t • v j := rfl

@[simp, grind =]
theorem nodalReconstruct_apply (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (t : ℝ) :
    nodalReconstruct ξ v t =
      ∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).eval t • v j := rfl

/-- For injective nodes `ξ`, `Lagrange.nodalReconstruct` reproduces `v i` at each node `ξ i`. -/
theorem nodalReconstruct_node {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    (v : Fin (M + 1) → E) (i : Fin (M + 1)) :
    nodalReconstruct ξ v (ξ i) = v i := by
  rw [nodalReconstruct_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ i), one_smul]
  have hzero :
      ∑ j ∈ Finset.univ.erase i, (Lagrange.basis Finset.univ ξ j).eval (ξ i) • v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hj).1 (Finset.mem_univ i), zero_smul]
  rw [hzero, add_zero]

/-- For injective nodes `ξ`, `Lagrange.nodalReconstruct` reproduces constant vectors. -/
theorem nodalReconstruct_const {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (c : E) (t : ℝ) :
    nodalReconstruct ξ (fun _ ↦ c) t = c := by
  rw [nodalReconstruct_apply, ← Finset.sum_smul, ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis hξ.injOn Finset.univ_nonempty, Polynomial.eval_one, one_smul]

/-- Affine invariance of `Lagrange.nodalReconstruct` under `τ ↦ t₀ + dt * τ` for `dt ≠ 0`. -/
theorem nodalReconstruct_affine {ξ : Fin (M + 1) → ℝ} {t₀ dt : ℝ} (hdt : dt ≠ 0)
    (v : Fin (M + 1) → E) (τ : ℝ) :
    nodalReconstruct (fun k ↦ t₀ + dt * ξ k) v (t₀ + dt * τ) = nodalReconstruct ξ v τ :=
  Finset.sum_congr rfl fun j _ ↦ by rw [eval_basis_affine hdt j τ]

end NodalReconstruct

/-- Polynomial reproduction: for injective nodes `ξ : Fin (M + 1) → ℝ`, `Lagrange.nodalReconstruct`
reproduces `p.eval t` for every real polynomial `p` of degree at most `M`. -/
theorem nodalReconstruct_eval_poly {M : ℕ} {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    {p : ℝ[X]} (hp : p.natDegree ≤ M) (t : ℝ) :
    nodalReconstruct ξ (fun j ↦ p.eval (ξ j)) t = p.eval t := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (M + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hξ.injOn hdeg).symm
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hinterp
  simpa [nodalReconstruct_apply, smul_eq_mul, mul_comm] using hinterp

section NodalReconstructNormed

variable {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit derivative of `Lagrange.nodalReconstruct` in a real normed space. -/
theorem hasDerivAt_nodalReconstruct (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (t : ℝ) :
    HasDerivAt (nodalReconstruct ξ v)
      (∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).derivative.eval t • v j) t :=
  HasDerivAt.fun_sum fun j _ ↦ (Polynomial.hasDerivAt _ t).smul_const (v j)

/-- `Lagrange.nodalReconstruct` is `ContDiff ℝ n` for every smoothness order `n`. -/
theorem contDiff_nodalReconstruct (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (n : WithTop ℕ∞) :
    ContDiff ℝ n (nodalReconstruct ξ v) :=
  ContDiff.sum fun _ _ ↦ (poly_eval_contDiff _ n).smul contDiff_const

/-- Pointwise Lebesgue-sum stability bound for `Lagrange.nodalReconstruct`. -/
theorem norm_nodalReconstruct_le (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (t : ℝ) :
    ‖nodalReconstruct ξ v t‖ ≤ lebesgueSum ξ t * ‖v‖ := by
  calc ‖nodalReconstruct ξ v t‖
      ≤ ∑ j : Fin (M + 1), ‖(Lagrange.basis Finset.univ ξ j).eval t • v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v‖ := by
          gcongr with j; exact norm_le_pi_norm v j
    _ = lebesgueSum ξ t * ‖v‖ := by rw [← Finset.sum_mul, lebesgueSum_apply]

end NodalReconstructNormed

/-! ### Cauchy–Rolle Lagrange interpolation remainder in Banach spaces -/

private theorem exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros {a b : ℝ} (hab : a < b) :
    ∀ {k : ℕ} {g : ℝ → ℝ}, ContDiffOn ℝ k g (Set.Icc a b) →
      ∀ (x : Fin (k + 1) → ℝ), StrictMono x → (∀ i, x i ∈ Set.Icc a b) → (∀ i, g (x i) = 0) →
        ∃ c ∈ Set.Icc a b, iteratedDerivWithin k g (Set.Icc a b) c = 0
  | 0, _, _, x, _, hx_mem, hx_zero => ⟨x 0, hx_mem 0, by simp [hx_zero 0]⟩
  | k + 1, g, hg, x, hx_mono, hx_mem, hx_zero => by
      have hrolle : ∀ i : Fin (k + 1),
          ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv g y = 0 := fun i ↦
        exists_deriv_eq_zero (hx_mono Fin.castSucc_lt_succ)
          (hg.continuousOn.mono (Set.Icc_subset_Icc (hx_mem i.castSucc).1 (hx_mem i.succ).2))
          ((hx_zero i.castSucc).trans (hx_zero i.succ).symm)
      choose y hy_mem hy_deriv using hrolle
      have hy_mono : StrictMono y := fun i j hij ↦
        (hy_mem i).2.trans
          ((hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
      have hy_Ioo : ∀ i, y i ∈ Set.Ioo a b := fun i ↦
        ⟨lt_of_le_of_lt (hx_mem i.castSucc).1 (hy_mem i).1,
         lt_of_lt_of_le (hy_mem i).2 (hx_mem i.succ).2⟩
      have hy_zero : ∀ i, derivWithin g (Set.Icc a b) (y i) = 0 := fun i ↦ by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hy_Ioo i).1 (hy_Ioo i).2), hy_deriv i]
      obtain ⟨c, hc_mem, hc_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros hab
        (hg.derivWithin (uniqueDiffOn_Icc hab) (by norm_cast)) y hy_mono
        (fun i ↦ Set.Ioo_subset_Icc_self (hy_Ioo i)) hy_zero
      exact ⟨c, hc_mem, by rwa [iteratedDerivWithin_succ']⟩

private theorem iteratedDerivWithin_poly_eval {a b : ℝ} (hab : a < b) (k : ℕ) (p : ℝ[X])
    {c : ℝ} (hc : c ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun s ↦ p.eval s) (Set.Icc a b) c =
      (Polynomial.derivative^[k] p).eval c := by
  induction k generalizing p c with
  | zero => simp
  | succ k ih =>
      rw [iteratedDerivWithin_succ']
      have hcongr : Set.EqOn (derivWithin (fun s ↦ p.eval s) (Set.Icc a b))
          (fun s ↦ p.derivative.eval s) (Set.Icc a b) := fun s hs ↦
        ((Polynomial.hasDerivAt p s).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab s hs)
      rw [iteratedDerivWithin_congr hcongr hc, ih p.derivative hc, Function.iterate_succ_apply]

private theorem iterate_derivative_prod_X_sub_C_eval {M : ℕ} (ξ : Fin (M + 1) → ℝ) (c : ℝ) :
    (Polynomial.derivative^[M + 1]
        (∏ j : Fin (M + 1), (Polynomial.X - Polynomial.C (ξ j)))).eval c =
      ((M + 1).factorial : ℝ) := by
  set ω : ℝ[X] := ∏ j : Fin (M + 1), (Polynomial.X - Polynomial.C (ξ j))
  have hmonic : ω.Monic := Polynomial.monic_prod_X_sub_C ξ Finset.univ
  have hdeg : ω.natDegree = M + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (ξ j))]; simp
  have hconst : (Polynomial.derivative^[M + 1] ω).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative ω (M + 1)).trans (by omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hconst, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff, nsmul_eq_mul, mul_one]

private theorem abs_sub_nodalReconstruct_le_real {M : ℕ} {a b B : ℝ} (hab : a < b)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, |iteratedDerivWithin (M + 1) f (Set.Icc a b) s| ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t| ≤
      B / ((M + 1).factorial : ℝ) * ∏ j : Fin (M + 1), |t - ξ j| := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB a (Set.left_mem_Icc.mpr hab.le))
  by_cases hhit : ∃ j : Fin (M + 1), t = ξ j
  · obtain ⟨j, rfl⟩ := hhit; rw [nodalReconstruct_node hξ, sub_self, abs_zero]; positivity
  · push Not at hhit
    set p : ℝ[X] := Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j))
    set ω : ℝ[X] := ∏ j : Fin (M + 1), (Polynomial.X - Polynomial.C (ξ j))
    have hp_eval : ∀ s, p.eval s = nodalReconstruct ξ (fun j ↦ f (ξ j)) s := fun s ↦ by
      simp [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, nodalReconstruct_apply,
        smul_eq_mul, mul_comm]
    have hω_eval : ∀ s, ω.eval s = ∏ j : Fin (M + 1), (s - ξ j) := fun s ↦ by
      simp [ω, Polynomial.eval_prod]
    let g : ℝ → ℝ := fun s ↦ (f s - p.eval s) * ω.eval t - (f t - p.eval t) * ω.eval s
    let pts : Finset ℝ := insert t (Finset.univ.image ξ)
    have hcard : pts.card = M + 2 := by
      have ht_nm : t ∉ Finset.univ.image ξ := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun j hj ↦ hhit j hj.symm
      rw [Finset.card_insert_of_notMem ht_nm, Finset.card_image_of_injective _ hξ,
        Finset.card_univ, Fintype.card_fin]
    let x : Fin (M + 2) → ℝ := pts.orderEmbOfFin hcard
    have hx_pts : ∀ i, x i ∈ pts := fun i ↦ pts.orderEmbOfFin_mem hcard i
    have hx_mem : ∀ i, x i ∈ Set.Icc a b := fun i ↦ by
      rcases Finset.mem_insert.mp (hx_pts i) with hEq | hIm
      · exact hEq ▸ ht
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hIm; exact hj ▸ hξ_mem j
    have hx_zero : ∀ i, g (x i) = 0 := fun i ↦ by
      rcases Finset.mem_insert.mp (hx_pts i) with hEq | hIm
      · simp [g, hEq]
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hIm
        rw [← hj]
        have hpj : p.eval (ξ j) = f (ξ j) :=
          Lagrange.eval_interpolate_at_node _ hξ.injOn (Finset.mem_univ j)
        have hωj : ω.eval (ξ j) = 0 := by
          rw [hω_eval]; exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
        simp [g, hpj, hωj]
    have hg_smooth : ContDiffOn ℝ (M + 1) g (Set.Icc a b) :=
      ((hf.sub (poly_eval_contDiff p _).contDiffOn).mul contDiffOn_const).sub
        (contDiffOn_const.mul (poly_eval_contDiff ω _).contDiffOn)
    obtain ⟨c, hc_mem, hc_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros hab
      hg_smooth x (pts.orderEmbOfFin hcard).strictMono hx_mem hx_zero
    have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    have hp_cd : ContDiffWithinAt ℝ (M + 1) (fun s ↦ p.eval s) (Set.Icc a b) c :=
      (poly_eval_contDiff p _).contDiffWithinAt
    have hω_cd : ContDiffWithinAt ℝ (M + 1) (fun s ↦ ω.eval s) (Set.Icc a b) c :=
      (poly_eval_contDiff ω _).contDiffWithinAt
    have hsub_fp : iteratedDerivWithin (M + 1) (fun s ↦ f s - p.eval s) (Set.Icc a b) c =
        iteratedDerivWithin (M + 1) f (Set.Icc a b) c -
          iteratedDerivWithin (M + 1) (fun s ↦ p.eval s) (Set.Icc a b) c :=
      iteratedDerivWithin_sub hc_mem hu (hf c hc_mem) hp_cd
    have hp_deg : p.natDegree < M + 1 := by
      have hlt : p.degree < (Finset.univ : Finset (Fin (M + 1))).card :=
        Lagrange.degree_interpolate_lt _ hξ.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      rcases eq_or_ne p 0 with hp0 | hp0
      · simp [hp0]
      · rw [Polynomial.degree_eq_natDegree hp0] at hlt; exact WithBot.coe_lt_coe.mp hlt
    have h1 : iteratedDerivWithin (M + 1) g (Set.Icc a b) c =
        iteratedDerivWithin (M + 1) (fun s ↦ (f s - p.eval s) * ω.eval t) (Set.Icc a b) c -
        iteratedDerivWithin (M + 1) (fun s ↦ (f t - p.eval t) * ω.eval s) (Set.Icc a b) c :=
      iteratedDerivWithin_sub hc_mem hu (((hf c hc_mem).sub hp_cd).mul contDiffWithinAt_const)
        (contDiffWithinAt_const.mul hω_cd)
    rw [h1, iteratedDerivWithin_mul_const_field, iteratedDerivWithin_const_mul_field, hsub_fp,
      iteratedDerivWithin_poly_eval hab (M + 1) p hc_mem,
      iteratedDerivWithin_poly_eval hab (M + 1) ω hc_mem,
      Polynomial.iterate_derivative_eq_zero hp_deg, Polynomial.eval_zero, sub_zero,
      iterate_derivative_prod_X_sub_C_eval, sub_eq_zero] at hc_zero
    have hfac_pos : (0 : ℝ) < ((M + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hEq : f t - p.eval t =
        iteratedDerivWithin (M + 1) f (Set.Icc a b) c / ((M + 1).factorial : ℝ) * ω.eval t := by
      field_simp [hfac_pos.ne']; linarith
    rw [← hp_eval t, hEq, abs_mul, abs_div, abs_of_pos hfac_pos, hω_eval, Finset.abs_prod]
    gcongr
    exact hB c hc_mem

/-- **Cauchy–Rolle Lagrange interpolation remainder in a real normed space**: for `a < b`,
injective nodes `ξ : Fin (M + 1) → ℝ` in `[a, b]`, and a `C^{M+1}` function `f : ℝ → E` with
`‖f^{(M+1)}‖ ≤ B` on `[a, b]`, the error at `t ∈ [a, b]` is bounded by
`B / (M + 1)! * ∏ j, |t - ξ j|`. -/
theorem norm_sub_nodalReconstruct_le {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b B : ℝ} (hab : a < b) {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    {f : ℝ → E} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) s‖ ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ≤
      B / ((M + 1).factorial : ℝ) * ∏ j : Fin (M + 1), |t - ξ j| := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ :=
    exists_dual_vector'' ℝ (f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t)
  have hφ_recon : φ (nodalReconstruct ξ (fun j ↦ f (ξ j)) t) =
      nodalReconstruct ξ (fun j ↦ φ (f (ξ j))) t := by
    simp [nodalReconstruct_apply, map_sum, map_smul, smul_eq_mul]
  have hφ_B : ∀ s ∈ Set.Icc a b,
      |iteratedDerivWithin (M + 1) (fun u ↦ φ (f u)) (Set.Icc a b) s| ≤ B := fun s hs ↦ by
    rw [iteratedDerivWithin_clm_comp hab φ hf hs, ← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans
      ((mul_le_mul hφ_norm (hB s hs) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  calc ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖
      = |φ (f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t)| := by
          rw [hφ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]
    _ = |φ (f t) - nodalReconstruct ξ (fun j ↦ φ (f (ξ j))) t| := by rw [map_sub, hφ_recon]
    _ ≤ B / ((M + 1).factorial : ℝ) * ∏ j : Fin (M + 1), |t - ξ j| :=
          abs_sub_nodalReconstruct_le_real hab hξ hξ_mem (φ.contDiff.comp_contDiffOn hf) hφ_B ht

/-- Interval-width corollary of `Lagrange.norm_sub_nodalReconstruct_le`: bounding each factor
`|t - ξ j| ≤ b - a` yields `B / (M + 1)! * (b - a) ^ (M + 1)`. -/
theorem norm_sub_nodalReconstruct_le_pow {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b B : ℝ} (hab : a < b) {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    {f : ℝ → E} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) s‖ ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ≤
      B / ((M + 1).factorial : ℝ) * (b - a) ^ (M + 1) := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB a (Set.left_mem_Icc.mpr hab.le))
  calc ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖
      ≤ B / ((M + 1).factorial : ℝ) * ∏ j : Fin (M + 1), |t - ξ j| :=
        norm_sub_nodalReconstruct_le hab hξ hξ_mem hf hB ht
    _ ≤ B / ((M + 1).factorial : ℝ) * ∏ _j : Fin (M + 1), (b - a) := by
        gcongr with j _
        exact abs_sub_le_iff.mpr
          ⟨by linarith [ht.2, (hξ_mem j).1], by linarith [ht.1, (hξ_mem j).2]⟩
    _ = B / ((M + 1).factorial : ℝ) * (b - a) ^ (M + 1) := by simp

end Lagrange

namespace Quadrature

/-! ### Unit quadrature rules -/

/-- An `n`-point quadrature rule on the reference unit interval `[0, 1]`, given by its nodes
`nodes : Fin n → ℝ` and weights `weights : Fin n → ℝ`. -/
@[ext]
structure UnitRule (n : ℕ) where
  /-- The quadrature nodes on the reference interval. -/
  nodes : Fin n → ℝ
  /-- The quadrature weights associated with `nodes`. -/
  weights : Fin n → ℝ

namespace UnitRule

section EvalMonoid

variable {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Evaluation of a unit quadrature rule `Q` on `f : ℝ → E`:
`∑ j, Q.weights j • f (Q.nodes j)`. -/
def eval (Q : UnitRule n) (f : ℝ → E) : E :=
  ∑ j : Fin n, Q.weights j • f (Q.nodes j)

theorem eval_def (Q : UnitRule n) :
    Q.eval (E := E) = fun f ↦ ∑ j : Fin n, Q.weights j • f (Q.nodes j) := rfl

@[simp, grind =]
theorem eval_apply (Q : UnitRule n) (f : ℝ → E) :
    Q.eval f = ∑ j : Fin n, Q.weights j • f (Q.nodes j) := rfl

theorem eval_zero (Q : UnitRule n) : Q.eval (fun _ ↦ (0 : E)) = 0 := by simp [eval_apply]

theorem eval_add (Q : UnitRule n) (f g : ℝ → E) :
    Q.eval (fun t ↦ f t + g t) = Q.eval f + Q.eval g := by
  simp [eval_apply, smul_add, Finset.sum_add_distrib]

theorem eval_smul (Q : UnitRule n) (c : ℝ) (f : ℝ → E) :
    Q.eval (fun t ↦ c • f t) = c • Q.eval f := by
  simp only [eval_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem eval_const (Q : UnitRule n) (c : E) :
    Q.eval (fun _ ↦ c) = (∑ j : Fin n, Q.weights j) • c := by
  simp [eval_apply, Finset.sum_smul]

theorem eval_congr (Q : UnitRule n) {f g : ℝ → E}
    (h : ∀ j : Fin n, f (Q.nodes j) = g (Q.nodes j)) : Q.eval f = Q.eval g :=
  Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- Evaluation of `Q` mapped affinely onto `[t₀, t₀ + dt]`:
`dt • ∑ j, Q.weights j • f (t₀ + dt * Q.nodes j)`. -/
def evalInterval (Q : UnitRule n) (t₀ dt : ℝ) (f : ℝ → E) : E :=
  dt • ∑ j : Fin n, Q.weights j • f (t₀ + dt * Q.nodes j)

theorem evalInterval_def (Q : UnitRule n) (t₀ dt : ℝ) :
    Q.evalInterval (E := E) t₀ dt =
      fun f ↦ dt • ∑ j : Fin n, Q.weights j • f (t₀ + dt * Q.nodes j) := rfl

@[simp, grind =]
theorem evalInterval_apply (Q : UnitRule n) (t₀ dt : ℝ) (f : ℝ → E) :
    Q.evalInterval t₀ dt f = dt • ∑ j : Fin n, Q.weights j • f (t₀ + dt * Q.nodes j) := rfl

theorem evalInterval_eq_smul_eval (Q : UnitRule n) (t₀ dt : ℝ) (f : ℝ → E) :
    Q.evalInterval t₀ dt f = dt • Q.eval (fun τ ↦ f (t₀ + dt * τ)) := rfl

theorem evalInterval_zero (Q : UnitRule n) (t₀ dt : ℝ) :
    Q.evalInterval t₀ dt (fun _ ↦ (0 : E)) = 0 := by simp [evalInterval_apply]

theorem evalInterval_add (Q : UnitRule n) (t₀ dt : ℝ) (f g : ℝ → E) :
    Q.evalInterval t₀ dt (fun t ↦ f t + g t) =
      Q.evalInterval t₀ dt f + Q.evalInterval t₀ dt g := by
  rw [evalInterval_eq_smul_eval, eval_add, smul_add]; rfl

theorem evalInterval_smul (Q : UnitRule n) (t₀ dt c : ℝ) (f : ℝ → E) :
    Q.evalInterval t₀ dt (fun t ↦ c • f t) = c • Q.evalInterval t₀ dt f := by
  rw [evalInterval_eq_smul_eval, eval_smul, smul_comm]; rfl

theorem evalInterval_congr (Q : UnitRule n) (t₀ dt : ℝ) {f g : ℝ → E}
    (h : ∀ j : Fin n, f (t₀ + dt * Q.nodes j) = g (t₀ + dt * Q.nodes j)) :
    Q.evalInterval t₀ dt f = Q.evalInterval t₀ dt g :=
  congrArg (dt • ·) (Q.eval_congr (f := fun τ ↦ f (t₀ + dt * τ)) (g := fun τ ↦ g (t₀ + dt * τ)) h)

end EvalMonoid

section EvalGroup

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem eval_sub (Q : UnitRule n) (f g : ℝ → E) :
    Q.eval (fun t ↦ f t - g t) = Q.eval f - Q.eval g := by
  simp [eval_apply, smul_sub, Finset.sum_sub_distrib]

theorem evalInterval_sub (Q : UnitRule n) (t₀ dt : ℝ) (f g : ℝ → E) :
    Q.evalInterval t₀ dt (fun t ↦ f t - g t) =
      Q.evalInterval t₀ dt f - Q.evalInterval t₀ dt g := by
  rw [evalInterval_eq_smul_eval, eval_sub, smul_sub]; rfl

end EvalGroup

/-- The `ℓ¹` weight norm `∑ j, |Q.weights j|` of a unit quadrature rule `Q`. -/
def weightNorm {n : ℕ} (Q : UnitRule n) : ℝ := ∑ j : Fin n, |Q.weights j|

theorem weightNorm_def {n : ℕ} : (weightNorm (n := n)) = fun Q ↦ ∑ j : Fin n, |Q.weights j| := rfl

@[simp, grind =]
theorem weightNorm_apply {n : ℕ} (Q : UnitRule n) : Q.weightNorm = ∑ j : Fin n, |Q.weights j| := rfl

/-- The weight norm of any unit quadrature rule is nonnegative. -/
theorem weightNorm_nonneg {n : ℕ} (Q : UnitRule n) : 0 ≤ Q.weightNorm :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Stability bound for `Q.eval` in terms of `Q.weightNorm`. -/
theorem norm_eval_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : UnitRule n) {f : ℝ → E} {C : ℝ} (hf : ∀ j : Fin n, ‖f (Q.nodes j)‖ ≤ C) :
    ‖Q.eval f‖ ≤ Q.weightNorm * C := by
  calc ‖Q.eval f‖
      ≤ ∑ j : Fin n, ‖Q.weights j • f (Q.nodes j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |Q.weights j| * ‖f (Q.nodes j)‖ := by simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin n, |Q.weights j| * C := by gcongr with j; exact hf j
    _ = Q.weightNorm * C := by rw [← Finset.sum_mul, weightNorm_apply]

/-- Stability bound for `Q.evalInterval` in terms of `Q.weightNorm` when `0 ≤ dt`. -/
theorem norm_evalInterval_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : UnitRule n) {t₀ dt C : ℝ} (hdt : 0 ≤ dt) {f : ℝ → E}
    (hf : ∀ j : Fin n, ‖f (t₀ + dt * Q.nodes j)‖ ≤ C) :
    ‖Q.evalInterval t₀ dt f‖ ≤ dt * Q.weightNorm * C := by
  rw [evalInterval_eq_smul_eval, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Q.norm_eval_le hf) hdt

/-! ### Predicates and polynomial exactness -/

section Predicates

variable {n : ℕ} (Q : UnitRule n)

/-- A unit quadrature rule `Q` is positive if all of its weights are strictly positive. -/
def IsPositive : Prop := ∀ j : Fin n, 0 < Q.weights j

theorem isPositive_def : Q.IsPositive = (∀ j : Fin n, 0 < Q.weights j) := rfl

@[simp, grind =]
theorem isPositive_iff : Q.IsPositive ↔ ∀ j : Fin n, 0 < Q.weights j := Iff.rfl

/-- A unit quadrature rule `Q` lies in the unit interval if all its nodes belong to `[0, 1]`. -/
def IsInUnitInterval : Prop := ∀ j : Fin n, Q.nodes j ∈ Set.Icc (0 : ℝ) 1

theorem isInUnitInterval_def :
    Q.IsInUnitInterval = (∀ j : Fin n, Q.nodes j ∈ Set.Icc (0 : ℝ) 1) := rfl

@[simp, grind =]
theorem isInUnitInterval_iff :
    Q.IsInUnitInterval ↔ ∀ j : Fin n, Q.nodes j ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- A unit quadrature rule `Q` is exact of degree `d` if it integrates every real polynomial of
degree at most `d` exactly over `[0, 1]`. -/
def IsExactOfDegree (d : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ d → Q.eval (fun t ↦ p.eval t) = ∫ t in (0 : ℝ)..1, p.eval t

theorem isExactOfDegree_def (d : ℕ) :
    Q.IsExactOfDegree d =
      (∀ p : ℝ[X], p.natDegree ≤ d → Q.eval (fun t ↦ p.eval t) = ∫ t in (0 : ℝ)..1, p.eval t) :=
  rfl

@[simp, grind =]
theorem isExactOfDegree_iff (d : ℕ) :
    Q.IsExactOfDegree d ↔
      ∀ p : ℝ[X], p.natDegree ≤ d → Q.eval (fun t ↦ p.eval t) = ∫ t in (0 : ℝ)..1, p.eval t :=
  Iff.rfl

end Predicates

/-- An `(M + 1)`-point unit quadrature rule `Q` is of Lobatto type if its first node is `0` and
its last node is `1`. -/
def IsLobatto {M : ℕ} (Q : UnitRule (M + 1)) : Prop := Q.nodes 0 = 0 ∧ Q.nodes (Fin.last M) = 1

theorem isLobatto_def {M : ℕ} (Q : UnitRule (M + 1)) :
    Q.IsLobatto = (Q.nodes 0 = 0 ∧ Q.nodes (Fin.last M) = 1) := rfl

@[simp, grind =]
theorem isLobatto_iff {M : ℕ} (Q : UnitRule (M + 1)) :
    Q.IsLobatto ↔ Q.nodes 0 = 0 ∧ Q.nodes (Fin.last M) = 1 := Iff.rfl

/-- Monotonicity of polynomial exactness: degree-`d₂` exactness implies degree-`d₁` exactness
for `d₁ ≤ d₂`. -/
theorem IsExactOfDegree.mono {n d₁ d₂ : ℕ} {Q : UnitRule n}
    (hQ : Q.IsExactOfDegree d₂) (hd : d₁ ≤ d₂) : Q.IsExactOfDegree d₁ :=
  fun p hp ↦ hQ p (hp.trans hd)

/-- Every unit quadrature rule exact of any degree `d` has weights summing to `1`. -/
theorem IsExactOfDegree.sum_weights {n d : ℕ} {Q : UnitRule n} (hQ : Q.IsExactOfDegree d) :
    ∑ j : Fin n, Q.weights j = 1 := by
  simpa [eval_apply, smul_eq_mul] using hQ 1 (by simp)

/-- Exact integration of monomials `t ↦ t ^ k` (`k ≤ d`) by a degree-`d` exact rule. -/
theorem IsExactOfDegree.eval_pow {n d k : ℕ} {Q : UnitRule n}
    (hQ : Q.IsExactOfDegree d) (hk : k ≤ d) :
    Q.eval (fun t ↦ t ^ k) = ((k : ℝ) + 1)⁻¹ := by
  have hint : ∫ t in (0 : ℝ)..1, t ^ k = ((k : ℝ) + 1)⁻¹ := by rw [integral_pow]; simp [one_div]
  simpa [Polynomial.eval_pow, Polynomial.eval_X, hint] using
    hQ (Polynomial.X ^ k) (by simpa using hk)

/-- **Monomial characterization of quadrature exactness**: `Q` is exact of degree `d` if and only
if it integrates every monomial `t ^ k` (`k ≤ d`) to `(k + 1)⁻¹`. -/
theorem isExactOfDegree_iff_pow {n d : ℕ} {Q : UnitRule n} :
    Q.IsExactOfDegree d ↔ ∀ k ≤ d, Q.eval (fun t ↦ t ^ k) = ((k : ℝ) + 1)⁻¹ := by
  refine ⟨fun hQ k hk ↦ hQ.eval_pow hk, fun hpow p hp ↦ ?_⟩
  have hsum : ∀ t : ℝ, p.eval t =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k := fun t ↦ by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]; simp [Polynomial.eval_finsetSum]
  have hq_lhs : Q.eval (fun t ↦ p.eval t) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * Q.eval (fun t ↦ t ^ k) := by
    simp_rw [hsum, eval_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hq_rhs : ∫ t in (0 : ℝ)..1, p.eval t =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ t in (0 : ℝ)..1, t ^ k := by
    simp_rw [hsum]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ p.coeff k * t ^ k).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hq_lhs, hq_rhs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hint : ∫ t in (0 : ℝ)..1, t ^ k = ((k : ℝ) + 1)⁻¹ := by rw [integral_pow]; simp [one_div]
  rw [hpow k (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp), hint]

/-- Affine-interval polynomial exactness: if `Q` is exact of degree `d` on `[0, 1]`, then
`Q.evalInterval t₀ dt` integrates every polynomial `p` of degree at most `d` exactly over
`[t₀, t₀ + dt]`. -/
theorem IsExactOfDegree.evalInterval_poly {n d : ℕ} {Q : UnitRule n}
    (hQ : Q.IsExactOfDegree d) (t₀ dt : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    Q.evalInterval t₀ dt (fun t ↦ p.eval t) = ∫ t in t₀..(t₀ + dt), p.eval t := by
  by_cases hdt : dt = 0
  · subst hdt; simp [evalInterval_apply]
  · let q : ℝ[X] := p.comp (Polynomial.C t₀ + Polynomial.C dt * Polynomial.X)
    have haff_deg : (Polynomial.C t₀ + Polynomial.C dt * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by
        simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
        exact (Polynomial.natDegree_C_mul_le dt Polynomial.X).trans Polynomial.natDegree_X_le)
    have hq_deg : q.natDegree ≤ d :=
      (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans
        (by simpa using hp)
    have hq_eval : ∀ τ : ℝ, q.eval τ = p.eval (t₀ + dt * τ) := fun τ ↦ by
      simp [q, Polynomial.eval_comp]
    have hsub := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
      (f := fun t ↦ p.eval t) hdt t₀
    simp only [mul_zero, zero_add, mul_one] at hsub
    rw [evalInterval_eq_smul_eval, smul_eq_mul,
      show Q.eval (fun τ ↦ p.eval (t₀ + dt * τ)) = ∫ τ in (0 : ℝ)..1, p.eval (t₀ + dt * τ) by
        simpa only [hq_eval] using hQ q hq_deg,
      show (∫ τ in (0 : ℝ)..1, p.eval (t₀ + dt * τ)) = ∫ τ in (0 : ℝ)..1, p.eval (dt * τ + t₀) by
        simp_rw [add_comm t₀],
      hsub, add_comm dt t₀, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdt, one_mul]

end UnitRule

/-! ### Interpolatory unit quadrature rules and closed Newton–Cotes rules -/

/-- The `(M + 1)`-point interpolatory unit quadrature rule for nodes `ξ : Fin (M + 1) → ℝ`,
with weights `j ↦ ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ ξ j).eval t`. -/
noncomputable def interpolatoryUnitRule {M : ℕ} (ξ : Fin (M + 1) → ℝ) : UnitRule (M + 1) where
  nodes := ξ
  weights j := ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ ξ j).eval t

theorem interpolatoryUnitRule_def {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    interpolatoryUnitRule ξ =
      ⟨ξ, fun j ↦ ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ ξ j).eval t⟩ := rfl

@[simp, grind =]
theorem interpolatoryUnitRule_nodes {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    (interpolatoryUnitRule ξ).nodes = ξ := rfl

@[simp, grind =]
theorem interpolatoryUnitRule_weights {M : ℕ} (ξ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    (interpolatoryUnitRule ξ).weights j =
      ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ ξ j).eval t := rfl

/-- Every interpolatory unit quadrature rule on `M + 1` pairwise distinct nodes is exact of
degree `M`. -/
theorem isExactOfDegree_interpolatoryUnitRule {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) :
    (interpolatoryUnitRule ξ).IsExactOfDegree M := by
  intro p hp
  have hrecon : ∀ t : ℝ, p.eval t =
      ∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).eval t * p.eval (ξ j) := fun t ↦ by
    simpa [Lagrange.nodalReconstruct_apply, smul_eq_mul] using
      (Lagrange.nodalReconstruct_eval_poly hξ hp t).symm
  calc (interpolatoryUnitRule ξ).eval (fun t ↦ p.eval t)
      = ∑ j : Fin (M + 1),
          (∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ ξ j).eval t) * p.eval (ξ j) := by
          simp [UnitRule.eval_apply, smul_eq_mul]
    _ = ∑ j : Fin (M + 1),
          ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ ξ j).eval t * p.eval (ξ j) :=
          Finset.sum_congr rfl fun _ _ ↦ (intervalIntegral.integral_mul_const _ _).symm
    _ = ∫ t in (0 : ℝ)..1,
          ∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).eval t * p.eval (ξ j) :=
          (intervalIntegral.integral_finsetSum fun _ _ ↦
            ((poly_eval_contDiff _ 0).continuous.mul continuous_const).intervalIntegrable _ _).symm
    _ = ∫ t in (0 : ℝ)..1, p.eval t := by simp_rw [← hrecon]

/-- **Uniqueness of interpolatory weights**: an `(M + 1)`-point unit quadrature rule with
pairwise distinct nodes is exact of degree `M` only if it equals `interpolatoryUnitRule Q.nodes`. -/
theorem eq_interpolatoryUnitRule_of_isExactOfDegree {M : ℕ} {Q : UnitRule (M + 1)}
    (hξ : Function.Injective Q.nodes) (hQ : Q.IsExactOfDegree M) :
    Q = interpolatoryUnitRule Q.nodes := by
  ext j
  · rfl
  · rw [interpolatoryUnitRule_weights]
    let ℓ : ℝ[X] := Lagrange.basis Finset.univ Q.nodes j
    have hdeg : ℓ.natDegree ≤ M := by
      have hd := Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ j)
      simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd; exact hd.le
    have heval : Q.eval (fun t ↦ ℓ.eval t) = Q.weights j := by
      rw [UnitRule.eval_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), smul_eq_mul,
        Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ j), mul_one]
      have hzero : ∑ i ∈ Finset.univ.erase j, Q.weights i • ℓ.eval (Q.nodes i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hi).1.symm (Finset.mem_univ i),
            smul_zero]
      rw [hzero, add_zero]
    rw [← heval, hQ ℓ hdeg]

/-- Equidistant nodes on `[0, 1]`: `j ↦ j / M` for `M ≥ 1`, and `0` for `M = 0`. -/
noncomputable def equidistantUnitNodes (M : ℕ) : Fin (M + 1) → ℝ :=
  fun j ↦ if M = 0 then 0 else (j : ℝ) / M

theorem equidistantUnitNodes_def (M : ℕ) :
    equidistantUnitNodes M = fun j : Fin (M + 1) ↦ if M = 0 then 0 else (j : ℝ) / M := rfl

@[simp, grind =]
theorem equidistantUnitNodes_apply (M : ℕ) (j : Fin (M + 1)) :
    equidistantUnitNodes M j = if M = 0 then 0 else (j : ℝ) / M := rfl

/-- For `1 ≤ M`, the equidistant nodes on `[0, 1]` are strictly increasing. -/
theorem strictMono_equidistantUnitNodes {M : ℕ} (hM : 1 ≤ M) :
    StrictMono (equidistantUnitNodes M) := by
  intro i j hij
  have hM0 : M ≠ 0 := Nat.one_le_iff_ne_zero.mp hM
  simp only [equidistantUnitNodes_apply, hM0, ↓reduceIte]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij)
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM))

/-- For every `M : ℕ`, the equidistant unit nodes are pairwise distinct. -/
theorem injective_equidistantUnitNodes (M : ℕ) : Function.Injective (equidistantUnitNodes M) := by
  cases M with
  | zero => intro i j _; fin_cases i; fin_cases j; rfl
  | succ m => exact (strictMono_equidistantUnitNodes (Nat.succ_pos m)).injective

/-- Every equidistant unit node lies in `[0, 1]`. -/
theorem equidistantUnitNodes_mem_Icc (M : ℕ) (j : Fin (M + 1)) :
    equidistantUnitNodes M j ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hM : M = 0
  · simp [equidistantUnitNodes_apply, hM]
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    simp only [equidistantUnitNodes_apply, hM, ↓reduceIte, Set.mem_Icc]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hMpos.le, ?_⟩
    rw [div_le_one hMpos]; exact_mod_cast Nat.le_of_lt_succ j.isLt

/-- The initial equidistant unit node is always `0`. -/
theorem equidistantUnitNodes_zero (M : ℕ) : equidistantUnitNodes M 0 = 0 := by
  by_cases hM : M = 0 <;> simp [equidistantUnitNodes_apply, hM]

/-- For `1 ≤ M`, the final equidistant unit node is `1`. -/
theorem equidistantUnitNodes_last {M : ℕ} (hM : 1 ≤ M) :
    equidistantUnitNodes M (Fin.last M) = 1 := by
  have hM0 : M ≠ 0 := Nat.one_le_iff_ne_zero.mp hM
  simp [equidistantUnitNodes_apply, hM0, Nat.cast_ne_zero.mpr hM0]

/-- The `(M + 1)`-point closed Newton–Cotes unit quadrature rule on `equidistantUnitNodes M`. -/
noncomputable def closedNewtonCotesRule (M : ℕ) : UnitRule (M + 1) :=
  interpolatoryUnitRule (equidistantUnitNodes M)

theorem closedNewtonCotesRule_def (M : ℕ) :
    closedNewtonCotesRule M = interpolatoryUnitRule (equidistantUnitNodes M) := rfl

@[simp, grind =]
theorem closedNewtonCotesRule_nodes (M : ℕ) :
    (closedNewtonCotesRule M).nodes = equidistantUnitNodes M := rfl

@[simp, grind =]
theorem closedNewtonCotesRule_weights (M : ℕ) (j : Fin (M + 1)) :
    (closedNewtonCotesRule M).weights j =
      ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ (equidistantUnitNodes M) j).eval t := rfl

/-- Every closed Newton–Cotes rule has all its nodes in `[0, 1]`. -/
theorem isInUnitInterval_closedNewtonCotesRule (M : ℕ) :
    (closedNewtonCotesRule M).IsInUnitInterval := equidistantUnitNodes_mem_Icc M

/-- For `1 ≤ M`, the closed Newton–Cotes rule is of Lobatto type. -/
theorem isLobatto_closedNewtonCotesRule {M : ℕ} (hM : 1 ≤ M) :
    (closedNewtonCotesRule M).IsLobatto :=
  ⟨equidistantUnitNodes_zero M, equidistantUnitNodes_last hM⟩

/-- The `(M + 1)`-point closed Newton–Cotes rule is exact of degree `M`. -/
theorem isExactOfDegree_closedNewtonCotesRule (M : ℕ) :
    (closedNewtonCotesRule M).IsExactOfDegree M :=
  isExactOfDegree_interpolatoryUnitRule (injective_equidistantUnitNodes M)

/-! ### High-order quadrature error bound for smooth Banach-valued functions -/

private theorem norm_sub_taylorWithinEval_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b B : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (d + 1) f (Set.Icc a b) s‖ ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖f x - taylorWithinEval f d (Set.Icc a b) a x‖ ≤
      B / ((d + 1).factorial : ℝ) * (x - a) ^ (d + 1) := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB a (Set.left_mem_Icc.mpr hab.le))
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp [taylorWithinEval_self]
  · obtain ⟨φ, hφ_norm, hφ_eq⟩ :=
      exists_dual_vector'' ℝ (f x - taylorWithinEval f d (Set.Icc a b) a x)
    have hφ_cd : ContDiffOn ℝ (d + 1) (fun t ↦ φ (f t)) (Set.Icc a b) :=
      φ.contDiff.comp_contDiffOn hf
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    have hu_ax : Set.uIcc a x = Set.Icc a x := Set.uIcc_of_le hax.le
    have hderiv_sub : ∀ k ≤ d + 1, ∀ s ∈ Set.Icc a x,
        iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a x) s =
          iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s := fun k hk s hs ↦
      congrArg (fun m ↦ m (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hax) (uniqueDiffOn_Icc hab)
          (hφ_cd.of_le (by exact_mod_cast hk)) hs)
    have hφ_taylor : φ (taylorWithinEval f d (Set.Icc a b) a x) =
        taylorWithinEval (fun t ↦ φ (f t)) d (Set.uIcc a x) a x := by
      rw [taylor_within_apply, taylor_within_apply, map_sum, hu_ax]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ d)
      rw [map_smul, smul_eq_mul, smul_eq_mul,
        hderiv_sub k hkd a (Set.left_mem_Icc.mpr hax.le),
        iteratedDerivWithin_clm_comp hab φ (hf.of_le (by exact_mod_cast hkd))
          (Set.left_mem_Icc.mpr hab.le)]
    have hφ_cd_u : ContDiffOn ℝ (d + 1) (fun t ↦ φ (f t)) (Set.uIcc a x) := by
      rw [hu_ax]; exact hφ_cd.mono hsub
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange hax.ne hφ_cd_u.of_succ
      ((hφ_cd_u.differentiableOn_iteratedDerivWithin (mod_cast Nat.lt_succ_self d)
        (uniqueDiffOn_uIcc hax.ne)).mono Set.Ioo_subset_Icc_self)
    have hc_ax : c ∈ Set.Icc a x := by
      rw [Set.uIoo_of_le hax.le] at hc_mem; exact Set.Ioo_subset_Icc_self hc_mem
    have hc_bound : |iteratedDerivWithin (d + 1) (fun t ↦ φ (f t)) (Set.uIcc a x) c| ≤ B := by
      rw [hu_ax, hderiv_sub (d + 1) le_rfl c hc_ax,
        iteratedDerivWithin_clm_comp hab φ hf (hsub hc_ax), ← Real.norm_eq_abs]
      exact (φ.le_opNorm _).trans
        ((mul_le_mul hφ_norm (hB c (hsub hc_ax)) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]))
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc ‖f x - taylorWithinEval f d (Set.Icc a b) a x‖
        = |φ (f x - taylorWithinEval f d (Set.Icc a b) a x)| := by
            rw [hφ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]
      _ = |φ (f x) - taylorWithinEval (fun t ↦ φ (f t)) d (Set.uIcc a x) a x| := by
            rw [map_sub, hφ_taylor]
      _ = |iteratedDerivWithin (d + 1) (fun t ↦ φ (f t)) (Set.uIcc a x) c| /
            ((d + 1).factorial : ℝ) * (x - a) ^ (d + 1) := by
            rw [hc_eq, abs_div, abs_mul, abs_of_pos hfac_pos,
              abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hax.le) _), mul_div_right_comm]
      _ ≤ B / ((d + 1).factorial : ℝ) * (x - a) ^ (d + 1) := by gcongr

/-- **Smooth Banach-space quadrature error bound**: if `Q` has all nodes in `[0, 1]` and is exact
of degree `d`, then for `dt > 0` and `f : ℝ → E` of class `C^{d+1}` on `[t₀, t₀ + dt]` with
`‖f^{(d+1)}‖ ≤ B`, the quadrature error is at most
`(1 + Q.weightNorm) * B / (d + 1)! * dt ^ (d + 2)`. -/
theorem UnitRule.norm_integral_sub_evalInterval_le_of_contDiff {n d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Q : UnitRule n} (hQ_mem : Q.IsInUnitInterval) (hQ_deg : Q.IsExactOfDegree d)
    {t₀ dt B : ℝ} (hdt : 0 < dt) {f : ℝ → E}
    (hf : ContDiffOn ℝ (d + 1) f (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (d + 1) f (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖(∫ t in t₀..(t₀ + dt), f t) - Q.evalInterval t₀ dt f‖ ≤
      (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dt ^ (d + 2) := by
  have hab : t₀ < t₀ + dt := by linarith
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB t₀ (Set.left_mem_Icc.mpr hab.le))
  let P : ℝ → E := fun s ↦ taylorWithinEval f d (Set.Icc t₀ (t₀ + dt)) t₀ s
  have hP_eq : ∀ s, P s = ∑ k ∈ Finset.range (d + 1),
      ((k.factorial : ℝ)⁻¹ * (s - t₀) ^ k) •
        iteratedDerivWithin k f (Set.Icc t₀ (t₀ + dt)) t₀ := fun s ↦
    taylor_within_apply f d (Set.Icc t₀ (t₀ + dt)) t₀ s
  have hP_cont : Continuous P := by rw [show P = _ from funext hP_eq]; fun_prop
  have hP_exact : Q.evalInterval t₀ dt P = ∫ t in t₀..(t₀ + dt), P t := by
    have hlhs : Q.evalInterval t₀ dt P = ∑ k ∈ Finset.range (d + 1),
        Q.evalInterval t₀ dt (fun s ↦ ((k.factorial : ℝ)⁻¹ * (s - t₀) ^ k) •
          iteratedDerivWithin k f (Set.Icc t₀ (t₀ + dt)) t₀) := by
      simp only [UnitRule.evalInterval_apply, hP_eq, Finset.smul_sum]; rw [Finset.sum_comm]
    have hrhs : ∫ t in t₀..(t₀ + dt), P t = ∑ k ∈ Finset.range (d + 1),
        ∫ t in t₀..(t₀ + dt), ((k.factorial : ℝ)⁻¹ * (t - t₀) ^ k) •
          iteratedDerivWithin k f (Set.Icc t₀ (t₀ + dt)) t₀ := by
      simp_rw [hP_eq]
      exact intervalIntegral.integral_finsetSum fun k _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹ * (t - t₀) ^ k) •
          iteratedDerivWithin k f (Set.Icc t₀ (t₀ + dt)) t₀).intervalIntegrable _ _
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    let pk : ℝ[X] := Polynomial.C ((k.factorial : ℝ)⁻¹) * (Polynomial.X - Polynomial.C t₀) ^ k
    have hpk_deg : pk.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hpk_eval : ∀ s : ℝ, pk.eval s = (k.factorial : ℝ)⁻¹ * (s - t₀) ^ k := fun s ↦ by simp [pk]
    simp_rw [← hpk_eval]
    rw [intervalIntegral.integral_smul_const, ← hQ_deg.evalInterval_poly t₀ dt hpk_deg]
    simp only [UnitRule.evalInterval_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hsplit : (∫ t in t₀..(t₀ + dt), f t) - Q.evalInterval t₀ dt f =
      (∫ t in t₀..(t₀ + dt), (f t - P t)) - Q.evalInterval t₀ dt (fun t ↦ f t - P t) := by
    rw [intervalIntegral.integral_sub (hf.continuousOn.intervalIntegrable_of_Icc hab.le)
      (hP_cont.intervalIntegrable _ _), UnitRule.evalInterval_sub, hP_exact]
    abel
  set M : ℝ := B / ((d + 1).factorial : ℝ) * dt ^ (d + 1)
  have hrem : ∀ s ∈ Set.Icc t₀ (t₀ + dt), ‖f s - P s‖ ≤ M := fun s hs ↦
    (norm_sub_taylorWithinEval_le hab hf hB hs).trans (by
      change B / ((d + 1).factorial : ℝ) * (s - t₀) ^ (d + 1) ≤
        B / ((d + 1).factorial : ℝ) * dt ^ (d + 1)
      gcongr <;> linarith [hs.1, hs.2])
  have hint_bound : ‖∫ t in t₀..(t₀ + dt), (f t - P t)‖ ≤ M * dt := by
    simpa [abs_of_pos hdt] using intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀)
      (b := t₀ + dt) (C := M) (f := fun t ↦ f t - P t) fun s hs ↦ by
        rw [Set.uIoc_of_le hab.le] at hs; exact hrem s (Set.Ioc_subset_Icc_self hs)
  have hquad_bound : ‖Q.evalInterval t₀ dt (fun t ↦ f t - P t)‖ ≤ dt * Q.weightNorm * M :=
    Q.norm_evalInterval_le hdt.le fun j ↦
      hrem (t₀ + dt * Q.nodes j) ⟨by nlinarith [(hQ_mem j).1], by nlinarith [(hQ_mem j).2]⟩
  calc ‖(∫ t in t₀..(t₀ + dt), f t) - Q.evalInterval t₀ dt f‖
      = ‖(∫ t in t₀..(t₀ + dt), (f t - P t)) - Q.evalInterval t₀ dt (fun t ↦ f t - P t)‖ := by
          rw [hsplit]
    _ ≤ ‖∫ t in t₀..(t₀ + dt), (f t - P t)‖ + ‖Q.evalInterval t₀ dt (fun t ↦ f t - P t)‖ :=
          norm_sub_le _ _
    _ ≤ M * dt + dt * Q.weightNorm * M := add_le_add hint_bound hquad_bound
    _ = (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dt ^ (d + 2) := by simp only [M]; ring

/-! ### Non-vacuity and non-tautology witnesses on `Fin 2` -/

/-- Explicit evaluation of the `2`-point closed Newton–Cotes (trapezoidal) rule on `[0, 1]`:
nodes `![0, 1]` and weights `![1/2, 1/2]`. -/
theorem closedNewtonCotesRule_one :
    closedNewtonCotesRule 1 = ⟨![(0 : ℝ), 1], ![(1 / 2 : ℝ), 1 / 2]⟩ := by
  have hnodes : equidistantUnitNodes 1 = ![(0 : ℝ), 1] := by
    ext j; fin_cases j <;> simp [equidistantUnitNodes_apply]
  let T : UnitRule 2 := ⟨equidistantUnitNodes 1, ![(1 / 2 : ℝ), 1 / 2]⟩
  have hT_exact : T.IsExactOfDegree 1 := UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;>
      simp [T, hnodes, UnitRule.eval_apply, Fin.sum_univ_two] <;> norm_num
  have hEq : T = closedNewtonCotesRule 1 :=
    eq_interpolatoryUnitRule_of_isExactOfDegree (injective_equidistantUnitNodes 1) hT_exact
  exact hEq.symm.trans (UnitRule.ext hnodes rfl)

/-- Positive witness for `Quadrature.UnitRule.IsPositive` on `Fin 2`. -/
theorem isPositive_closedNewtonCotesRule_one : (closedNewtonCotesRule 1).IsPositive := by
  rw [closedNewtonCotesRule_one, UnitRule.isPositive_iff]; intro j; fin_cases j <;> norm_num

/-- Negative witness for `Quadrature.UnitRule.IsPositive` on `Fin 2`. -/
theorem not_isPositive_unitRule_fin_two :
    ¬ (⟨![(0 : ℝ), 1], ![(0 : ℝ), 1]⟩ : UnitRule 2).IsPositive := by
  rw [UnitRule.isPositive_iff]; push Not; exact ⟨0, by norm_num⟩

/-- Positive witness for `Quadrature.UnitRule.IsInUnitInterval` on `Fin 2`. -/
theorem isInUnitInterval_closedNewtonCotesRule_one : (closedNewtonCotesRule 1).IsInUnitInterval :=
  isInUnitInterval_closedNewtonCotesRule 1

/-- Negative witness for `Quadrature.UnitRule.IsInUnitInterval` on `Fin 2`. -/
theorem not_isInUnitInterval_unitRule_fin_two :
    ¬ (⟨![(0 : ℝ), 2], ![(1 / 2 : ℝ), 1 / 2]⟩ : UnitRule 2).IsInUnitInterval := by
  rw [UnitRule.isInUnitInterval_iff]; push Not; exact ⟨1, by norm_num⟩

/-- Positive witness for `Quadrature.UnitRule.IsLobatto` on `Fin 2`. -/
theorem isLobatto_closedNewtonCotesRule_one : (closedNewtonCotesRule 1).IsLobatto :=
  isLobatto_closedNewtonCotesRule le_rfl

/-- Negative witness for `Quadrature.UnitRule.IsLobatto` on `Fin 2`. -/
theorem not_isLobatto_unitRule_fin_two :
    ¬ (⟨![(0 : ℝ), 1 / 2], ![(1 / 2 : ℝ), 1 / 2]⟩ : UnitRule 2).IsLobatto := by
  rw [UnitRule.isLobatto_iff]; norm_num

/-- Positive witness for `Quadrature.UnitRule.IsExactOfDegree` on `Fin 2`. -/
theorem isExactOfDegree_closedNewtonCotesRule_one : (closedNewtonCotesRule 1).IsExactOfDegree 1 :=
  isExactOfDegree_closedNewtonCotesRule 1

/-- Negative witness for `Quadrature.UnitRule.IsExactOfDegree` on `Fin 2`: the trapezoidal rule
`closedNewtonCotesRule 1` is not exact of degree `2`. -/
theorem not_isExactOfDegree_two_closedNewtonCotesRule_one :
    ¬ (closedNewtonCotesRule 1).IsExactOfDegree 2 := by
  intro h
  have h2 := h.eval_pow (k := 2) le_rfl
  rw [closedNewtonCotesRule_one, UnitRule.eval_apply, Fin.sum_univ_two] at h2
  norm_num at h2

end Quadrature
