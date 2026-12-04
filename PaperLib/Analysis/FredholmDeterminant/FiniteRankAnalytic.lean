module

public import PaperLib.Analysis.FredholmDeterminant.FiniteRank
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Analytic Properties, Exponential Trace Series, and Polynomial Resolvent for Finite-Rank Operators

This module establishes the holomorphic, spectral, exponential-trace, and Cayley–Hamilton resolvent
properties of `ContinuousLinearMap.finiteRankDet` and `ContinuousLinearMap.finiteRankTrace` on a
complex normed space `B` (following Gohberg–Goldberg–Krupnik, *Traces and Determinants of Linear
Operators*, Birkhäuser 2000, Ch. I–II).

## Main declarations

- `ContinuousLinearMap.exists_poly_eq_finiteRankDet_smul`: polynomial representation of
  `z ↦ finiteRankDet (z • F)` with derivative at `0` equal to `finiteRankTrace F`.
- `ContinuousLinearMap.differentiable_finiteRankDet_smul`: entireness of
  `z ↦ finiteRankDet (z • F)` for bounded finite-rank `F`.
- `ContinuousLinearMap.hasDerivAt_finiteRankDet_smul_zero`: derivative formula
  `d/dz|_{z=0} finiteRankDet (z • F) = finiteRankTrace F`.
- `ContinuousLinearMap.norm_root_charpoly_le_of_pow_opNorm_le`: spectral-radius bound for roots of
  `(F|_M).charpoly` from power operator-norm growth `‖F ^ k‖ ≤ C * r ^ k`.
- `ContinuousLinearMap.finiteRankDet_smul_eq_exp_tsum_trace`: Plemelj–Smithies exponential
  trace-power series expansion on `‖z‖ * r < 1`.
- `ContinuousLinearMap.exists_poly_resolvent_of_hasFiniteRange`: explicit polynomial resolvent
  formula `(1 + z • F)⁻¹ = 1 + K(z)` via Cayley–Hamilton on `range F`.
-/

public section

open Filter Finset Polynomial Topology

private lemma det_one_add_eq_prod_one_add_charpoly_roots {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) :
    LinearMap.det (1 + T) = (T.charpoly.roots.map (1 + ·)).prod := by
  have h1 : (1 + T : V →ₗ[ℂ] V) = (-1 : ℂ) • (algebraMap ℂ (Module.End ℂ V) (-1) - T) := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  have hdet : LinearMap.det (1 + T) = (-1 : ℂ) ^ Module.finrank ℂ V * T.charpoly.eval (-1) := by
    rw [h1, LinearMap.det_smul, ← LinearMap.eval_charpoly]
  have hsplit : T.charpoly.Splits := IsAlgClosed.splits T.charpoly
  have hprod := hsplit.eq_prod_roots_of_monic T.charpoly_monic
  have hcard : T.charpoly.roots.card = Module.finrank ℂ V := by
    rw [← LinearMap.charpoly_natDegree T]
    exact hsplit.natDegree_eq_card_roots.symm
  rw [hdet]
  conv_lhs => rw [hprod]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, ← hcard, ← Multiset.prod_replicate,
    ← Multiset.map_const' T.charpoly.roots (-1 : ℂ), ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun μ _ ↦ ?_
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

namespace ContinuousLinearMap

/-! ### Analyticity, spectral-radius bound, exponential trace series, and polynomial resolvent -/

section AnalyticAndResolvent

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- For a bounded finite-rank operator `F`, `z ↦ finiteRankDet (z • F)` is given by evaluating a
polynomial `p : ℂ[X]` whose derivative at `0` equals `finiteRankTrace F` (constructed as
`det (1 + X • M)` for the matrix `M` of `F` on `range F`). -/
theorem exists_poly_eq_finiteRankDet_smul {F : B →L[ℂ] B}
    (hF : (F : B →ₗ[ℂ] B).HasFiniteRange) :
    ∃ p : ℂ[X], (∀ z : ℂ, finiteRankDet (z • F) = p.eval z) ∧
      p.derivative.eval 0 = finiteRankTrace F := by
  let R : Submodule ℂ B := LinearMap.range (F : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ R := Module.Finite.iff_fg.2 hF
  let b := Module.finBasis ℂ R
  let M : Matrix (Fin (Module.finrank ℂ R)) (Fin (Module.finrank ℂ R)) ℂ :=
    LinearMap.toMatrix b b ((F : B →ₗ[ℂ] B).restrict (p := R) fun x _ ↦ ⟨x, rfl⟩)
  let p : ℂ[X] := Matrix.det (1 + (X : ℂ[X]) • M.map C)
  refine ⟨p, fun z ↦ ?_, ?_⟩
  · have hzR : LinearMap.range ((z • F : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ R := by
      rintro _ ⟨x, rfl⟩; exact R.smul_mem z ⟨x, rfl⟩
    rw [finiteRankDet_eq_det_restrict hzR]
    have hres : ((1 + z • F : B →L[ℂ] B).toLinearMap.restrict (p := R) fun x hx ↦ by
        change x + z • F x ∈ R; exact R.add_mem hx (hzR ⟨x, rfl⟩)) =
        1 + z • ((F : B →ₗ[ℂ] B).restrict (p := R) fun x _ ↦ LinearMap.mem_range_self _ x) := by
      ext ⟨x, _⟩; rfl
    rw [hres, ← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_one, map_smul]
    change Matrix.det (1 + z • M) = p.eval z
    have heval : p.eval z =
        Matrix.det ((1 + (X : ℂ[X]) • M.map C).map (Polynomial.evalRingHom z)) := by
      change (Polynomial.evalRingHom z) (Matrix.det (1 + (X : ℂ[X]) • M.map C)) = _
      exact RingHom.map_det (Polynomial.evalRingHom z) _
    rw [heval]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    split_ifs <;> simp
  · rw [finiteRankTrace_eq_trace_restrict (M := R) le_rfl,
      LinearMap.trace_eq_matrix_trace ℂ b]
    exact Matrix.derivative_det_one_add_X_smul M

/-- For a bounded finite-rank operator `F : B →L[ℂ] B`, the function `z ↦ finiteRankDet (z • F)`
is entire (`Differentiable ℂ`). -/
theorem differentiable_finiteRankDet_smul {F : B →L[ℂ] B}
    (hF : (F : B →ₗ[ℂ] B).HasFiniteRange) :
    Differentiable ℂ (fun z : ℂ ↦ finiteRankDet (z • F)) := by
  obtain ⟨p, hp, _⟩ := exists_poly_eq_finiteRankDet_smul hF
  have hfun : (fun z : ℂ ↦ finiteRankDet (z • F)) = fun z ↦ p.eval z := funext hp
  rw [hfun]
  exact p.differentiable

/-- The derivative of `z ↦ finiteRankDet (z • F)` at `z = 0` equals `finiteRankTrace F`. -/
theorem hasDerivAt_finiteRankDet_smul_zero {F : B →L[ℂ] B}
    (hF : (F : B →ₗ[ℂ] B).HasFiniteRange) :
    HasDerivAt (fun z : ℂ ↦ finiteRankDet (z • F)) (finiteRankTrace F) 0 := by
  obtain ⟨p, hp, hderiv⟩ := exists_poly_eq_finiteRankDet_smul hF
  have hfun : (fun z : ℂ ↦ finiteRankDet (z • F)) = fun z ↦ p.eval z := funext hp
  rw [hfun, ← hderiv]
  exact p.hasDerivAt 0

/-- **Spectral-radius bound for eigenvalues of a finite-rank operator.** If `F` maps into a
finite-dimensional subspace `M` and `‖F ^ k‖ ≤ C * r ^ k` for all `k ≥ 1` (with `0 ≤ r`),
then every root `μ` of `(F|_M).charpoly` satisfies `‖μ‖ ≤ r`. -/
theorem norm_root_charpoly_le_of_pow_opNorm_le {F : B →L[ℂ] B} {M : Submodule ℂ B}
    [FiniteDimensional ℂ M] (hM : LinearMap.range (F : B →ₗ[ℂ] B) ≤ M)
    {r C : ℝ} (hr : 0 ≤ r)
    (hpow : ∀ k : ℕ, 1 ≤ k → ‖F ^ k‖ ≤ C * r ^ k) :
    ∀ μ ∈ ((F : B →ₗ[ℂ] B).restrict (p := M) fun x _ ↦ hM ⟨x, rfl⟩).charpoly.roots, ‖μ‖ ≤ r := by
  intro μ hμ
  let T : Module.End ℂ M := (F : B →ₗ[ℂ] B).restrict (p := M) fun x _ ↦ hM ⟨x, rfl⟩
  have hroot : T.charpoly.IsRoot μ := (Polynomial.mem_roots T.charpoly_monic.ne_zero).1 hμ
  have heig : Module.End.HasEigenvalue T μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).2 hroot
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).1 heig
  have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.1 hv_mem
  have hFv : F v.1 = μ • v.1 := congrArg Subtype.val hTv
  have hv_pos : 0 < ‖(v : B)‖ := norm_pos_iff.2 (by
    intro h0; exact hv_ne (Subtype.ext h0))
  have hFpow (k : ℕ) : (F ^ k) v.1 = μ ^ k • v.1 := by
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', mul_apply_eq_comp, ihk, map_smul, hFv, smul_smul, pow_succ]
  have hbound (k : ℕ) (hk : 1 ≤ k) : ‖μ‖ ^ k ≤ C * r ^ k := by
    have h1 : ‖μ‖ ^ k * ‖(v : B)‖ ≤ C * r ^ k * ‖(v : B)‖ := by
      calc ‖μ‖ ^ k * ‖(v : B)‖ = ‖μ ^ k • (v : B)‖ := by rw [norm_smul, norm_pow]
        _ = ‖(F ^ k) v.1‖ := by rw [hFpow k]
        _ ≤ ‖F ^ k‖ * ‖(v : B)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * r ^ k * ‖(v : B)‖ := mul_le_mul_of_nonneg_right (hpow k hk) hv_pos.le
    exact le_of_mul_le_mul_right h1 hv_pos
  by_contra hlt
  push Not at hlt
  have hμ_pos : 0 < ‖μ‖ := lt_of_le_of_lt hr hlt
  have hratio_lt : r / ‖μ‖ < 1 := (div_lt_one hμ_pos).2 hlt
  have hratio_nn : 0 ≤ r / ‖μ‖ := div_nonneg hr hμ_pos.le
  have htend : Tendsto (fun k : ℕ ↦ C * (r / ‖μ‖) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul C
  obtain ⟨k, hk1, hk_lt⟩ := ((eventually_ge_atTop 1).and
    (htend.eventually (gt_mem_nhds zero_lt_one))).exists
  have h1 : (1 : ℝ) ≤ C * (r / ‖μ‖) ^ k := by
    rw [div_pow, mul_div_assoc', one_le_div (pow_pos hμ_pos k)]
    exact hbound k hk1
  linarith

/-- **Exponential trace-power series for the finite-rank determinant.** Let `F : B →L[ℂ] B` have
finite-dimensional range, and suppose every root `μ` of `(F|_{range F}).charpoly` satisfies
`‖μ‖ ≤ r`. Then for every `z : ℂ` with `‖z‖ * r < 1`, the trace-power series is absolutely
summable and `finiteRankDet (z • F)` equals
`Complex.exp (∑' j : ℕ, ((-1) ^ j / (j + 1)) * z ^ (j + 1) * finiteRankTrace (F ^ (j + 1)))`. -/
theorem finiteRankDet_smul_eq_exp_tsum_trace {F : B →L[ℂ] B}
    (hF : (F : B →ₗ[ℂ] B).HasFiniteRange) {r : ℝ}
    (hroots : have : FiniteDimensional ℂ (LinearMap.range (F : B →ₗ[ℂ] B)) :=
        Module.Finite.iff_fg.2 hF
      ∀ μ ∈ ((F : B →ₗ[ℂ] B).restrict (p := LinearMap.range (F : B →ₗ[ℂ] B))
        fun x _ ↦ LinearMap.mem_range_self _ x).charpoly.roots, ‖μ‖ ≤ r)
    {z : ℂ} (hz : ‖z‖ * r < 1) :
    Summable (fun j : ℕ ↦
      ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * z ^ (j + 1) * finiteRankTrace (F ^ (j + 1))‖) ∧
    finiteRankDet (z • F) =
      Complex.exp (∑' j : ℕ,
        ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * z ^ (j + 1) * finiteRankTrace (F ^ (j + 1))) := by
  let R : Submodule ℂ B := LinearMap.range (F : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ R := Module.Finite.iff_fg.2 hF
  let T : R →ₗ[ℂ] R := (F : B →ₗ[ℂ] B).restrict (p := R) fun x _ ↦ ⟨x, rfl⟩
  let roots : Multiset ℂ := T.charpoly.roots
  have hμ_lt : ∀ μ ∈ roots, ‖z * μ‖ < 1 := fun μ hμ ↦ by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hroots μ hμ) (norm_nonneg z)).trans_lt hz
  have hterm_hasSum (μ : ℂ) (hμ : ‖z * μ‖ < 1) :
      HasSum (fun j : ℕ ↦ ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * (z * μ) ^ (j + 1))
        (Complex.log (1 + z * μ)) := by
    have h1 := (Complex.hasSum_taylorSeries_neg_log' (z := -(z * μ)) (by rwa [norm_neg])).neg
    have h2 : -(-Complex.log (1 - -(z * μ))) = Complex.log (1 + z * μ) := by
      rw [neg_neg, sub_neg_eq_add]
    rw [h2] at h1
    refine h1.congr_fun fun j ↦ ?_
    rw [neg_pow, mul_pow, pow_succ, mul_assoc]
    ring
  have hterm_abs (μ : ℂ) (hμ : ‖z * μ‖ < 1) :
      Summable (fun j : ℕ ↦ ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * (z * μ) ^ (j + 1)‖) := by
    refine ((summable_geometric_of_lt_one (norm_nonneg (z * μ)) hμ).mul_left
      ‖z * μ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, pow_succ']
    have hcast : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
      have : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      push_cast; rfl
    rw [hcast, one_div]
    have hle1 : ((j : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
    calc ((j : ℝ) + 1)⁻¹ * (‖z * μ‖ * ‖z * μ‖ ^ j)
        ≤ 1 * (‖z * μ‖ * ‖z * μ‖ ^ j) := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = ‖z * μ‖ * ‖z * μ‖ ^ j := one_mul _
  let L : List ℂ := roots.toList
  have hL_coe : (L : Multiset ℂ) = roots := Multiset.coe_toList roots
  have hL_mem (i : Fin L.length) : L.get i ∈ roots := by
    rw [← hL_coe, Multiset.mem_coe]
    exact List.get_mem L i
  have htr_pow (j : ℕ) :
      finiteRankTrace (F ^ (j + 1)) = ∑ i : Fin L.length, (L.get i) ^ (j + 1) := by
    rw [finiteRankTrace_pow_eq_sum_charpoly_roots_pow (M := R) le_rfl j]
    change (roots.map (· ^ (j + 1))).sum = _
    rw [← hL_coe, Multiset.map_coe, Multiset.sum_coe, ← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) (by intro n h1 h2; simp)
  have hterm_eq (j : ℕ) :
      ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * z ^ (j + 1) * finiteRankTrace (F ^ (j + 1)) =
        ∑ i : Fin L.length, ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * (z * L.get i) ^ (j + 1) := by
    rw [htr_pow j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, mul_assoc]
  have hs_abs : Summable (fun j : ℕ ↦
      ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * z ^ (j + 1) * finiteRankTrace (F ^ (j + 1))‖) := by
    refine (summable_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
      hterm_abs (L.get i) (hμ_lt _ (hL_mem i))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [hterm_eq j]
    exact norm_sum_le _ _
  have hsum_all : HasSum (fun j : ℕ ↦
      ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * z ^ (j + 1) * finiteRankTrace (F ^ (j + 1)))
      (∑ i : Fin L.length, Complex.log (1 + z * L.get i)) := by
    have h := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
      hterm_hasSum (L.get i) (hμ_lt _ (hL_mem i))
    exact h.congr_fun fun j ↦ hterm_eq j
  refine ⟨hs_abs, ?_⟩
  rw [hsum_all.tsum_eq, Complex.exp_sum]
  have hexp_each (i : Fin L.length) :
      Complex.exp (Complex.log (1 + z * L.get i)) = 1 + z * L.get i := by
    apply Complex.exp_log
    intro h0
    have hnorm := hμ_lt _ (hL_mem i)
    have heq : z * L.get i = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  simp_rw [hexp_each]
  have hzR : LinearMap.range ((z • F : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ R := by
    rintro _ ⟨x, rfl⟩; exact R.smul_mem z ⟨x, rfl⟩
  rw [finiteRankDet_eq_prod_one_add_charpoly_roots hzR]
  have hres_z : (((z • F : B →L[ℂ] B) : B →ₗ[ℂ] B).restrict (p := R) fun x _ ↦ hzR ⟨x, rfl⟩) =
      z • T := by
    ext ⟨x, _⟩; rfl
  rw [hres_z]
  have hprod_z : (((z • T).charpoly.roots).map (1 + ·)).prod =
      (roots.map (fun μ ↦ 1 + z * μ)).prod := by
    rw [← det_one_add_eq_prod_one_add_charpoly_roots (z • T)]
    by_cases hz0 : z = 0
    · subst hz0
      simp only [zero_smul, add_zero, map_one, zero_mul, Multiset.map_const',
        Multiset.prod_replicate, one_pow]
    · have h1 : (1 + z • T : R →ₗ[ℂ] R) =
          (-z) • (algebraMap ℂ (Module.End ℂ R) (-z⁻¹) - T) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, neg_mul_neg,
          mul_inv_cancel₀ hz0, one_smul, neg_smul, sub_neg_eq_add]
      rw [h1, LinearMap.det_smul, ← LinearMap.eval_charpoly]
      have hsplit : T.charpoly.Splits := IsAlgClosed.splits T.charpoly
      have hcp := hsplit.eq_prod_roots_of_monic T.charpoly_monic
      have hcard : roots.card = Module.finrank ℂ R := by
        rw [← LinearMap.charpoly_natDegree T]
        exact hsplit.natDegree_eq_card_roots.symm
      rw [hcp, Polynomial.eval_multiset_prod, Multiset.map_map, ← hcard,
        ← Multiset.prod_replicate, ← Multiset.map_const' roots (-z), ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun μ _ ↦ ?_
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hz0]
      ring
  rw [hprod_z, ← hL_coe, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  congr 1
  exact List.ext_get (by simp) (by intro n h1 h2; simp)

/-- **Explicit polynomial resolvent for finite-rank perturbations.** For every bounded finite-rank
operator `F : B →L[ℂ] B`, there exist `d : ℕ` and continuous functions `c : Fin d → ℂ → ℂ`
(in fact polynomials in `z`) such that for every `z : ℂ` with `finiteRankDet (z • F) ≠ 0`,
setting `K := -(z / finiteRankDet (z • F)) • ∑ j : Fin d, c j z • (F ^ (j.1 + 1))` gives
`(1 + z • F) * (1 + K) = 1` and `(1 + K) * (1 + z • F) = 1`. -/
theorem exists_poly_resolvent_of_hasFiniteRange {F : B →L[ℂ] B}
    (hF : (F : B →ₗ[ℂ] B).HasFiniteRange) :
    ∃ (d : ℕ) (c : Fin d → ℂ → ℂ), (∀ j, Continuous (c j)) ∧
      ∀ z : ℂ, finiteRankDet (z • F) ≠ 0 →
        let K : B →L[ℂ] B :=
          -(z / finiteRankDet (z • F)) • ∑ j : Fin d, c j z • (F ^ (j.1 + 1))
        (1 + z • F) * (1 + K) = 1 ∧ (1 + K) * (1 + z • F) = 1 := by
  let R : Submodule ℂ B := LinearMap.range (F : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ R := Module.Finite.iff_fg.2 hF
  let T : R →ₗ[ℂ] R := (F : B →ₗ[ℂ] B).restrict (p := R) fun x _ ↦ ⟨x, rfl⟩
  let d : ℕ := Module.finrank ℂ R
  let χ : ℂ[X] := T.charpoly
  have hχ_deg : χ.natDegree = d := LinearMap.charpoly_natDegree T
  have hχ_sum : χ = ∑ k ∈ Finset.range (d + 1), C (χ.coeff k) * X ^ k := by
    rw [← hχ_deg]
    exact χ.as_sum_range_C_mul_X_pow
  let c : Fin d → ℂ → ℂ := fun j z ↦
    ∑ k ∈ Finset.range (d + 1), if j.1 < k then χ.coeff k * (-z) ^ (d - k + j.1) else 0
  refine ⟨d, c, fun j ↦ ?_, fun z hq_ne ↦ ?_⟩
  · refine continuous_finsetSum _ fun k _ ↦ ?_
    split_ifs
    · exact continuous_const.mul (continuous_neg.pow _)
    · exact continuous_const
  · let q : ℂ := ∑ k ∈ Finset.range (d + 1), χ.coeff k * (-z) ^ (d - k)
    have hq_eq : finiteRankDet (z • F) = q := by
      have hzR : LinearMap.range ((z • F : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ R := by
        rintro _ ⟨x, rfl⟩; exact R.smul_mem z ⟨x, rfl⟩
      rw [finiteRankDet_eq_det_restrict hzR]
      have hres_z : ((1 + z • F : B →L[ℂ] B).toLinearMap.restrict (p := R) fun x hx ↦ by
          simpa using R.add_mem hx (hzR ⟨x, rfl⟩)) = 1 + z • T := by
        ext ⟨x, _⟩; rfl
      rw [hres_z]
      by_cases hz0 : z = 0
      · subst hz0
        simp only [zero_smul, add_zero, map_one, q, neg_zero]
        rw [Finset.sum_eq_single d]
        · rw [Nat.sub_self, pow_zero, mul_one, ← hχ_deg]
          exact T.charpoly_monic.leadingCoeff.symm
        · intro k hk hkd
          have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hkd
          have hpos : d - k ≠ 0 := by omega
          rw [zero_pow hpos, mul_zero]
        · intro hd; exact (hd (Finset.mem_range.2 (Nat.lt_succ_self d))).elim
      · have h1 : (1 + z • T : R →ₗ[ℂ] R) =
            (-z) • (algebraMap ℂ (Module.End ℂ R) (-z⁻¹) - T) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, neg_mul_neg,
            mul_inv_cancel₀ hz0, one_smul, neg_smul, sub_neg_eq_add]
        rw [h1, LinearMap.det_smul, ← LinearMap.eval_charpoly]
        change (-z) ^ d * χ.eval (-z⁻¹) = q
        rw [hχ_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          neg_inv, inv_pow]
        have hnz : (-z) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.2 hz0)
        rw [mul_left_comm, ← mul_assoc, ← div_eq_mul_inv,
          show (-z) ^ d = (-z) ^ (d - k) * (-z) ^ k by rw [← pow_add, Nat.sub_add_cancel hkd],
          ← mul_assoc, mul_div_cancel_right₀ _ hnz]
    let S : ℂ[X] := ∑ j : Fin d, C (c j z) * X ^ j.1
    have hpoly : C q - C ((-z) ^ d) * χ = (1 + C z * X) * S := by
      have hterm (k : ℕ) (hk : k ≤ d) :
          C (χ.coeff k * (-z) ^ (d - k)) - C ((-z) ^ d) * (C (χ.coeff k) * X ^ k) =
            (1 + C z * X) *
              ∑ j ∈ Finset.range k, C (χ.coeff k * (-z) ^ (d - k + j)) * X ^ j := by
        have hgeom : (1 + C z * X) * ∑ j ∈ Finset.range k, (-(C z * X)) ^ j =
            1 - (-(C z * X)) ^ k := by
          have hg := geom_sum_mul (-(C z * X)) k
          have h1 : (-(C z * X) - 1) = -(1 + C z * X) := by ring
          rw [h1, mul_neg] at hg
          have h2 : (∑ j ∈ Finset.range k, (-(C z * X)) ^ j) * (1 + C z * X) =
              1 - (-(C z * X)) ^ k := by
            have := congrArg Neg.neg hg
            simpa only [neg_neg, neg_sub] using this
          rwa [mul_comm]
        have hmul := congrArg (C (χ.coeff k * (-z) ^ (d - k)) * ·) hgeom
        have hlhs : C (χ.coeff k * (-z) ^ (d - k)) *
            ((1 + C z * X) * ∑ j ∈ Finset.range k, (-(C z * X)) ^ j) =
            (1 + C z * X) *
              ∑ j ∈ Finset.range k, C (χ.coeff k * (-z) ^ (d - k + j)) * X ^ j := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show -(C z * X) = C (-z) * X by simp, mul_pow, ← C_pow, pow_add,
            map_mul, map_mul, map_mul]
          ring
        have hrhs : C (χ.coeff k * (-z) ^ (d - k)) * (1 - (-(C z * X)) ^ k) =
            C (χ.coeff k * (-z) ^ (d - k)) - C ((-z) ^ d) * (C (χ.coeff k) * X ^ k) := by
          rw [mul_sub, mul_one, show -(C z * X) = C (-z) * X by simp, mul_pow, ← C_pow]
          have hpow : C ((-z) ^ (d - k)) * C ((-z) ^ k) = C ((-z) ^ d) := by
            rw [← map_mul, ← pow_add, Nat.sub_add_cancel hk]
          rw [map_mul, ← mul_assoc, mul_assoc (C (χ.coeff k)), hpow]
          ring
        exact (hrhs.symm.trans hmul.symm).trans hlhs
      have hsum_id : C q - C ((-z) ^ d) * χ =
          (1 + C z * X) * ∑ k ∈ Finset.range (d + 1),
            ∑ j ∈ Finset.range k, C (χ.coeff k * (-z) ^ (d - k + j)) * X ^ j := by
        rw [Finset.mul_sum]
        calc C q - C ((-z) ^ d) * χ
            = ∑ k ∈ Finset.range (d + 1),
                (C (χ.coeff k * (-z) ^ (d - k)) - C ((-z) ^ d) * (C (χ.coeff k) * X ^ k)) := by
              rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.mul_sum, ← hχ_sum]
          _ = ∑ k ∈ Finset.range (d + 1),
                (1 + C z * X) *
                  ∑ j ∈ Finset.range k, C (χ.coeff k * (-z) ^ (d - k + j)) * X ^ j := by
              refine Finset.sum_congr rfl fun k hk ↦
                hterm k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [hsum_id]
      congr 1
      have hswap : ∑ k ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range k, C (χ.coeff k * (-z) ^ (d - k + j)) * X ^ j =
          ∑ k ∈ Finset.range (d + 1),
            ∑ j : Fin d, if j.1 < k then C (χ.coeff k * (-z) ^ (d - k + j.1)) * X ^ j.1 else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_range.1 hj) hkd⟩)
          (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hj⟩)
          (fun _ _ _ _ h ↦ congrArg Fin.val h)
          (fun j hj ↦ ⟨j.1, Finset.mem_range.2 (Finset.mem_filter.1 hj).2, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    have hF_χ : F * Polynomial.aeval F χ = 0 := by
      have haeval_pow (k : ℕ) (x : B) :
          (F ^ k) (F x) = ((T ^ k) ⟨F x, ⟨x, rfl⟩⟩ : B) := by
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, ihk]; rfl
      have hcomm (p : ℂ[X]) (x : B) :
          (Polynomial.aeval F p) (F x) = ((Polynomial.aeval T p) ⟨F x, ⟨x, rfl⟩⟩ : B) := by
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ =>
          simp only [map_add, add_apply, LinearMap.add_apply, Submodule.coe_add, hp₁, hp₂]
        | monomial n a =>
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul, smul_apply, LinearMap.smul_apply, SetLike.val_smul, haeval_pow]
      have hCH : Polynomial.aeval T χ = 0 := T.aeval_self_charpoly
      ext x
      have hc : F * Polynomial.aeval F χ = Polynomial.aeval F χ * F := by
        have := congrArg (Polynomial.aeval F) (mul_comm (X : ℂ[X]) χ)
        simpa only [map_mul, Polynomial.aeval_X] using this
      have hmul_comm : (F * Polynomial.aeval F χ) x = (Polynomial.aeval F χ) (F x) := by
        rw [hc, mul_apply_eq_comp]
      rw [hmul_comm, hcomm χ x, hCH, LinearMap.zero_apply, Submodule.coe_zero, zero_apply]
    have hpolyX := congrArg (Polynomial.aeval F) (congrArg (X * ·) hpoly)
    simp only [map_mul, map_sub, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hpolyX
    have hS_val : F * Polynomial.aeval F S = ∑ j : Fin d, c j z • F ^ (j.1 + 1) := by
      simp only [S, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, pow_succ']
    have hq_F : q • F = (1 + z • F) * (∑ j : Fin d, c j z • F ^ (j.1 + 1)) := by
      have hL : F * (q • 1 - (-z) ^ d • Polynomial.aeval F χ) = q • F := by
        rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hF_χ, smul_zero, sub_zero]
      have hR : F * ((1 + z • F) * Polynomial.aeval F S) =
          (1 + z • F) * (F * Polynomial.aeval F S) := by
        have hcommF : F * (1 + z • F) = (1 + z • F) * F := by
          rw [mul_add, mul_one, add_mul, one_mul, mul_smul_comm, smul_mul_assoc]
        rw [← mul_assoc, hcommF, mul_assoc]
      rw [hL, hR, hS_val] at hpolyX
      exact hpolyX
    have hcomm_K : Commute (1 + z • F) (∑ j : Fin d, c j z • F ^ (j.1 + 1)) := by
      refine Commute.sum_right _ _ _ fun j _ ↦ ?_
      exact (Commute.one_left _).add_left ((Commute.pow_right (Commute.refl F) _).smul_left z)
        |>.smul_right (c j z)
    dsimp only
    rw [hq_eq] at hq_ne ⊢
    have hright : (1 + z • F) *
        (1 + -(z / q) • ∑ j : Fin d, c j z • F ^ (j.1 + 1)) = 1 := by
      rw [mul_add, mul_one, mul_smul_comm, ← hq_F, smul_smul, neg_mul,
        div_mul_cancel₀ z hq_ne, neg_smul, add_assoc, add_neg_cancel, add_zero]
    refine ⟨hright, ?_⟩
    have hcomm_full : Commute (1 + z • F)
        (1 + -(z / q) • ∑ j : Fin d, c j z • F ^ (j.1 + 1)) :=
      (Commute.one_right _).add_right (hcomm_K.smul_right _)
    rw [← hcomm_full.eq, hright]

end AnalyticAndResolvent

end ContinuousLinearMap

