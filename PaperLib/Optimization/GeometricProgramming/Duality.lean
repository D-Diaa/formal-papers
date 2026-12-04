module

public import PaperLib.Optimization.GeometricProgramming.Basic

/-!
# Geometric Programming Duality

Dual formulation, weak duality, and zero-duality-gap optimality characterization for standard-form
geometric programs over arbitrary finite index types `ι`:

1. **Posynomial group dual log-objective**: `Optimization.Posynomial.dualLogGroup`, avoiding any
   `0 / 0` or `0 ^ 0` singularities when weights vanish, together with its positive-weight
   quotient formula (`Posynomial.dualLogGroup_eq_sum_mul_log_div`), singleton simplification
   (`Posynomial.dualLogGroup_single`), Fenchel–Young / Gibbs dual bound
   (`Posynomial.dualLogGroup_add_dotProduct_le`), and softmax equality characterization
   (`Posynomial.dualLogGroup_add_dotProduct_eq_iff`).
2. **Standard-form GP dual feasibility and dual objective**: `GeometricProgram.IsDualFeasible`
   (posynomial weight nonnegativity, objective normalization `∑ k, ν₀ k = 1`, and exponent
   orthogonality), log-dual objective `GeometricProgram.dualLogObj`, dual objective
   `GeometricProgram.dualObj`, and dual optimality `GeometricProgram.IsDualOpt`.
3. **Weak duality and zero-duality-gap optimality**: `GeometricProgram.dualLogObj_le_log_eval`,
   weak duality `GeometricProgram.dualObj_le_eval`, exact zero-duality-gap optimality
   characterization (`GeometricProgram.dualLogObj_eq_log_eval_iff`,
   `GeometricProgram.dualObj_eq_eval_iff`), and primal/dual optimality certificates
   (`GeometricProgram.isPrimalOpt_of_dualObj_eq_eval`,
   `GeometricProgram.isDualOpt_of_dualObj_eq_eval`).
4. **Concrete `Fin 2` examples**: an explicit two-variable geometric program attaining strong
   duality at a primal-dual optimal pair and a strict weak-duality gap example at a non-optimal
   primal feasible point.

## Main declarations

- `Optimization.Posynomial.dualLogGroup`, `Optimization.Posynomial.dualLogGroup_def`,
  `Optimization.Posynomial.dualLogGroup_zero`,
  `Optimization.Posynomial.dualLogGroup_eq_zero_of_sum_eq_zero`,
  `Optimization.Posynomial.dualLogGroup_eq_sum_mul_log_div`,
  `Optimization.Posynomial.dualLogGroup_unique`, `Optimization.Posynomial.dualLogGroup_single`,
  `Optimization.Posynomial.dualLogGroup_add_dotProduct_le`,
  `Optimization.Posynomial.dualLogGroup_add_dotProduct_eq_iff`,
  `Optimization.Posynomial.dualLogGroup_add_dotProduct_coordLog_le`,
  `Optimization.Posynomial.dualLogGroup_add_dotProduct_coordLog_eq_iff`.
- `Optimization.GeometricProgram.IsDualFeasible`,
  `Optimization.GeometricProgram.isDualFeasible_def`,
  `Optimization.GeometricProgram.isDualFeasible_iff`,
  `Optimization.GeometricProgram.IsDualFeasible.nonneg_obj`,
  `Optimization.GeometricProgram.IsDualFeasible.sum_obj_eq_one`,
  `Optimization.GeometricProgram.IsDualFeasible.nonneg_ineq`,
  `Optimization.GeometricProgram.IsDualFeasible.orthogonality`,
  `Optimization.GeometricProgram.IsDualFeasible.isSimplexWeightOn_obj`,
  `Optimization.GeometricProgram.IsDualFeasible.nonempty_obj`,
  `Optimization.GeometricProgram.dualLogObj`, `Optimization.GeometricProgram.dualLogObj_def`,
  `Optimization.GeometricProgram.dualObj`, `Optimization.GeometricProgram.dualObj_def`,
  `Optimization.GeometricProgram.dualObj_pos`, `Optimization.GeometricProgram.log_dualObj`,
  `Optimization.GeometricProgram.IsDualOpt`, `Optimization.GeometricProgram.isDualOpt_def`,
  `Optimization.GeometricProgram.isDualOpt_iff`.
- `Optimization.GeometricProgram.dualLogObj_le_log_eval`,
  `Optimization.GeometricProgram.dualObj_le_eval`,
  `Optimization.GeometricProgram.dualLogObj_eq_log_eval_iff`,
  `Optimization.GeometricProgram.dualObj_eq_eval_iff`,
  `Optimization.GeometricProgram.isPrimalOpt_of_dualObj_eq_eval`,
  `Optimization.GeometricProgram.isDualOpt_of_dualObj_eq_eval`.
-/

open Set BigOperators

namespace Optimization

/-! ### 1. Posynomial Group Dual Log-Objective and Gibbs Bound -/

namespace Posynomial

section GroupDef

variable {ι κ : Type*} [Fintype κ]

/-- Group log-dual objective of a posynomial `p` at dual weights `w : κ → ℝ`:
`∑ k, w k * log c_k + (∑ k, w k) * log (∑ k, w k) - ∑ k, w k * log (w k)`.
Using `w * log w` directly avoids `0 / 0` or `0 ^ 0` boundary singularities when weights vanish. -/
@[expose] public noncomputable def dualLogGroup (p : Posynomial ι κ) (w : κ → ℝ) : ℝ :=
  (∑ k : κ, w k * Real.log (p.terms k).coeff) +
    (∑ k : κ, w k) * Real.log (∑ k : κ, w k) - ∑ k : κ, w k * Real.log (w k)

/-- Definitional unfolding of `Posynomial.dualLogGroup`. -/
public lemma dualLogGroup_def (p : Posynomial ι κ) (w : κ → ℝ) :
    p.dualLogGroup w =
      (∑ k : κ, w k * Real.log (p.terms k).coeff) +
        (∑ k : κ, w k) * Real.log (∑ k : κ, w k) - ∑ k : κ, w k * Real.log (w k) := rfl

/-- At zero weights `w = 0`, `Posynomial.dualLogGroup` vanishes. -/
@[simp, grind =]
public lemma dualLogGroup_zero (p : Posynomial ι κ) : p.dualLogGroup 0 = 0 := by
  simp [dualLogGroup_def]

/-- For nonnegative weights `w` with `∑ k, w k = 0`, `p.dualLogGroup w = 0`. -/
public theorem dualLogGroup_eq_zero_of_sum_eq_zero (p : Posynomial ι κ) {w : κ → ℝ}
    (hw : ∀ k : κ, 0 ≤ w k) (hsum : ∑ k : κ, w k = 0) : p.dualLogGroup w = 0 := by
  have hw0 : w = 0 := by
    ext k
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).mp hsum k (Finset.mem_univ k)
  rw [hw0, dualLogGroup_zero]

/-- When all weights are strictly positive (`∀ k, 0 < w k`), `p.dualLogGroup w` agrees with the
standard quotient expression `∑ k, w k * Real.log ((p.terms k).coeff * (∑ j, w j) / w k)`. -/
public theorem dualLogGroup_eq_sum_mul_log_div (p : Posynomial ι κ) {w : κ → ℝ}
    (hw : ∀ k : κ, 0 < w k) :
    p.dualLogGroup w =
      ∑ k : κ, w k * Real.log ((p.terms k).coeff * (∑ j : κ, w j) / w k) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [dualLogGroup_def]
  · have hW : 0 < ∑ j : κ, w j := Finset.sum_pos (fun k _ ↦ hw k) Finset.univ_nonempty
    have hterm (k : κ) :
        w k * Real.log ((p.terms k).coeff * (∑ j : κ, w j) / w k) =
          w k * Real.log (p.terms k).coeff + w k * Real.log (∑ j : κ, w j) -
            w k * Real.log (w k) := by
      have hcW : (p.terms k).coeff * (∑ j : κ, w j) ≠ 0 :=
        mul_ne_zero (p.terms k).coeff_pos.ne' hW.ne'
      rw [Real.log_div hcW (hw k).ne', Real.log_mul (p.terms k).coeff_pos.ne' hW.ne']
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl

end GroupDef

section GroupUnique

variable {ι : Type*}

/-- For a unique index type `[Unique κ]`, `p.dualLogGroup w` reduces to the single-term
coefficient logarithm `w default * Real.log (p.terms default).coeff`. -/
public theorem dualLogGroup_unique {κ : Type*} [Unique κ] (p : Posynomial ι κ) (w : κ → ℝ) :
    p.dualLogGroup w = w default * Real.log (p.terms default).coeff := by
  simp [dualLogGroup_def]

/-- For a single-term posynomial (`κ = Fin 1`), `p.dualLogGroup w` simplifies to
`w 0 * Real.log (p.terms 0).coeff`. -/
@[simp, grind =]
public theorem dualLogGroup_single (p : Posynomial ι (Fin 1)) (w : Fin 1 → ℝ) :
    p.dualLogGroup w = w 0 * Real.log (p.terms 0).coeff :=
  p.dualLogGroup_unique w

end GroupUnique

section GroupBound

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma sum_smul_exp_dotProduct (p : Posynomial ι κ) (w : κ → ℝ) (y : ι → ℝ) :
    (∑ k : κ, w k • (p.terms k).exp) ⬝ᵥ y = ∑ k : κ, w k * ((p.terms k).exp ⬝ᵥ y) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private lemma mul_gibbs_eq_dualLogGroup_add_dotProduct (p : Posynomial ι κ) {w : κ → ℝ}
    (hW : 0 < ∑ k : κ, w k) (y : ι → ℝ) :
    let W := ∑ k : κ, w k
    let q : κ → ℝ := fun k ↦ w k / W
    let f : κ → ℝ := fun k ↦ (p.terms k).exp ⬝ᵥ y + Real.log (p.terms k).coeff
    W * (∑ k : κ, q k * f k - ∑ k : κ, q k * Real.log (q k)) =
      p.dualLogGroup w + (∑ k : κ, w k • (p.terms k).exp) ⬝ᵥ y := by
  intro W q f
  have hWq (k : κ) : W * q k = w k := mul_div_cancel₀ (w k) hW.ne'
  have hlog (k : κ) : W * (q k * Real.log (q k)) = w k * Real.log (w k) - w k * Real.log W := by
    have hmul : W * (q k * Real.log (q k)) = w k * Real.log (w k / W) := by
      calc
        W * (q k * Real.log (q k)) = (W * q k) * Real.log (w k / W) := by ring
        _ = w k * Real.log (w k / W) := by rw [hWq k]
    rw [hmul]
    by_cases hwk : w k = 0
    · simp [hwk]
    · rw [Real.log_div hwk hW.ne']
      ring
  have hsum1 :
      W * ∑ k : κ, q k * f k =
        (∑ k : κ, w k * ((p.terms k).exp ⬝ᵥ y)) + ∑ k : κ, w k * Real.log (p.terms k).coeff := by
    rw [Finset.mul_sum]
    have hpt (k : κ) :
        W * (q k * f k) = w k * ((p.terms k).exp ⬝ᵥ y) + w k * Real.log (p.terms k).coeff := by
      calc
        W * (q k * f k) = (W * q k) * f k := by ring
        _ = w k * ((p.terms k).exp ⬝ᵥ y + Real.log (p.terms k).coeff) := by rw [hWq k]
        _ = _ := by ring
    simp_rw [hpt, Finset.sum_add_distrib]
  have hsum2 :
      W * ∑ k : κ, q k * Real.log (q k) = (∑ k : κ, w k * Real.log (w k)) - W * Real.log W := by
    rw [Finset.mul_sum]
    simp_rw [hlog, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  rw [mul_sub, hsum1, hsum2, sum_smul_exp_dotProduct, dualLogGroup_def]
  change (∑ k : κ, w k * ((p.terms k).exp ⬝ᵥ y)) + (∑ k : κ, w k * Real.log (p.terms k).coeff) -
      ((∑ k : κ, w k * Real.log (w k)) - W * Real.log W) =
    (∑ k : κ, w k * Real.log (p.terms k).coeff) + W * Real.log W -
      (∑ k : κ, w k * Real.log (w k)) + ∑ k : κ, w k * ((p.terms k).exp ⬝ᵥ y)
  ring

private lemma isSimplexWeightOn_div {w : κ → ℝ} (hw : ∀ k : κ, 0 ≤ w k) (hW : 0 < ∑ k : κ, w k) :
    (Finset.univ : Finset κ).IsSimplexWeightOn (fun k ↦ w k / ∑ j : κ, w j) := by
  refine ⟨fun k _ ↦ div_nonneg (hw k) hW.le, ?_⟩
  rw [← Finset.sum_div, div_self hW.ne']

/-- **Posynomial Fenchel–Young / Gibbs dual inequality**: for any nonnegative weights `w : κ → ℝ`
and log-space vector `y : ι → ℝ`,
`p.dualLogGroup w + (∑ k, w k • (p.terms k).exp) ⬝ᵥ y ≤ (∑ k, w k) * log (p.eval (coordExp y))`. -/
public theorem dualLogGroup_add_dotProduct_le (p : Posynomial ι κ) {w : κ → ℝ}
    (hw : ∀ k : κ, 0 ≤ w k) (y : ι → ℝ) :
    p.dualLogGroup w + (∑ k : κ, w k • (p.terms k).exp) ⬝ᵥ y ≤
      (∑ k : κ, w k) * Real.log (p.eval (coordExp y)) := by
  have hW_nonneg : 0 ≤ ∑ k : κ, w k := Finset.sum_nonneg fun k _ ↦ hw k
  rcases hW_nonneg.eq_or_lt with hW0 | hWpos
  · have hw0 : ∀ k : κ, w k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).mp hW0.symm k (Finset.mem_univ k)
    have hwp : w = 0 := funext hw0
    rw [hwp, dualLogGroup_zero, sum_smul_exp_dotProduct]
    simp
  · let q : κ → ℝ := fun k ↦ w k / ∑ j : κ, w j
    let f : κ → ℝ := fun k ↦ (p.terms k).exp ⬝ᵥ y + Real.log (p.terms k).coeff
    have hq : (Finset.univ : Finset κ).IsSimplexWeightOn q := isSimplexWeightOn_div hw hWpos
    have hgibbs := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hq f
    rw [← p.log_eval_coordExp y] at hgibbs
    rw [← mul_gibbs_eq_dualLogGroup_add_dotProduct p hWpos y]
    exact mul_le_mul_of_nonneg_left hgibbs hWpos.le

/-- **Posynomial dual equality characterization**: for nonnegative weights `w` with positive total
mass `0 < ∑ k, w k`, equality in `Posynomial.dualLogGroup_add_dotProduct_le` holds if and only if
the normalized weights `w k / ∑ j, w j` equal the posynomial softmax weights
`(p.terms k).eval (coordExp y) / p.eval (coordExp y)` for every `k : κ`. -/
theorem dualLogGroup_add_dotProduct_eq_iff (p : Posynomial ι κ) {w : κ → ℝ}
    (hw : ∀ k : κ, 0 ≤ w k) (hW : 0 < ∑ k : κ, w k) (y : ι → ℝ) :
    p.dualLogGroup w + (∑ k : κ, w k • (p.terms k).exp) ⬝ᵥ y =
        (∑ k : κ, w k) * Real.log (p.eval (coordExp y)) ↔
      ∀ k : κ, w k / (∑ j : κ, w j) = (p.terms k).eval (coordExp y) / p.eval (coordExp y) := by
  let q : κ → ℝ := fun k ↦ w k / ∑ j : κ, w j
  let f : κ → ℝ := fun k ↦ (p.terms k).exp ⬝ᵥ y + Real.log (p.terms k).coeff
  have hq : (Finset.univ : Finset κ).IsSimplexWeightOn q := isSimplexWeightOn_div hw hW
  rw [← mul_gibbs_eq_dualLogGroup_add_dotProduct p hW y, mul_right_inj' hW.ne',
    p.log_eval_coordExp y, Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hq f]
  refine forall_congr' fun k ↦ ?_
  have hsm : (Finset.univ : Finset κ).softmax f k =
      (p.terms k).eval (coordExp y) / p.eval (coordExp y) := by
    rw [Finset.softmax_apply, p.eval_def]
    dsimp only [f]
    simp_rw [← Monomial.eval_coordExp _ y]
  simp only [Finset.mem_univ, forall_true_left, hsm]
  rfl

/-- Primal-orthant version of `Posynomial.dualLogGroup_add_dotProduct_le` at `x ∈ positiveOrthant ι`
via `y = coordLog x`. -/
theorem dualLogGroup_add_dotProduct_coordLog_le (p : Posynomial ι κ) {w : κ → ℝ}
    (hw : ∀ k : κ, 0 ≤ w k) {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) :
    p.dualLogGroup w + (∑ k : κ, w k • (p.terms k).exp) ⬝ᵥ coordLog x ≤
      (∑ k : κ, w k) * Real.log (p.eval x) := by
  simpa only [coordExp_coordLog hx] using p.dualLogGroup_add_dotProduct_le hw (coordLog x)

/-- Primal-orthant version of `Posynomial.dualLogGroup_add_dotProduct_eq_iff` at
`x ∈ positiveOrthant ι` via `y = coordLog x`. -/
theorem dualLogGroup_add_dotProduct_coordLog_eq_iff (p : Posynomial ι κ) {w : κ → ℝ}
    (hw : ∀ k : κ, 0 ≤ w k) (hW : 0 < ∑ k : κ, w k) {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) :
    p.dualLogGroup w + (∑ k : κ, w k • (p.terms k).exp) ⬝ᵥ coordLog x =
        (∑ k : κ, w k) * Real.log (p.eval x) ↔
      ∀ k : κ, w k / (∑ j : κ, w j) = (p.terms k).eval x / p.eval x := by
  simpa only [coordExp_coordLog hx] using p.dualLogGroup_add_dotProduct_eq_iff hw hW (coordLog x)

end GroupBound

end Posynomial

/-! ### 2. Standard-Form GP Dual Feasibility, Objectives, and Optimality -/

namespace GeometricProgram

section DualDef

variable {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
variable [Fintype κ₀] [Fintype ιEq] [Fintype ιIneq] [∀ j, Fintype (κIneq j)]

/-- Dual feasibility of `(ν₀, μ, ν)` for a standard-form geometric program `G`:
1. `0 ≤ ν₀ k` for every objective term `k : κ₀`,
2. `∑ k, ν₀ k = 1` (probability simplex normalization on the objective terms),
3. `0 ≤ ν j k` for every inequality constraint term `j : ιIneq`, `k : κIneq j`,
4. Exponent orthogonality:
   `∑ k, ν₀ k * (G.obj.terms k).exp r + ∑ i, μ i * (G.eqCon i).exp r +
     ∑ j, ∑ k, ν j k * ((G.ineqCon j).terms k).exp r = 0` for every coordinate `r : ι`. -/
def IsDualFeasible (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) : Prop :=
  (∀ k : κ₀, 0 ≤ ν₀ k) ∧
    (∑ k : κ₀, ν₀ k = 1) ∧
    (∀ (j : ιIneq) (k : κIneq j), 0 ≤ ν j k) ∧
    (∀ r : ι,
      (∑ k : κ₀, ν₀ k * (G.obj.terms k).exp r) +
        (∑ i : ιEq, μ i * (G.eqCon i).exp r) +
        (∑ j : ιIneq, ∑ k : κIneq j, ν j k * ((G.ineqCon j).terms k).exp r) = 0)

/-- Definitional unfolding of `GeometricProgram.IsDualFeasible`. -/
lemma isDualFeasible_def (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) :
    G.IsDualFeasible ν₀ μ ν =
      ((∀ k : κ₀, 0 ≤ ν₀ k) ∧
        (∑ k : κ₀, ν₀ k = 1) ∧
        (∀ (j : ιIneq) (k : κIneq j), 0 ≤ ν j k) ∧
        (∀ r : ι,
          (∑ k : κ₀, ν₀ k * (G.obj.terms k).exp r) +
            (∑ i : ιEq, μ i * (G.eqCon i).exp r) +
            (∑ j : ιIneq, ∑ k : κIneq j, ν j k * ((G.ineqCon j).terms k).exp r) = 0)) := rfl

@[simp, grind =]
lemma isDualFeasible_iff (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) :
    G.IsDualFeasible ν₀ μ ν ↔
      (∀ k : κ₀, 0 ≤ ν₀ k) ∧
        (∑ k : κ₀, ν₀ k = 1) ∧
        (∀ (j : ιIneq) (k : κIneq j), 0 ≤ ν j k) ∧
        (∀ r : ι,
          (∑ k : κ₀, ν₀ k * (G.obj.terms k).exp r) +
            (∑ i : ιEq, μ i * (G.eqCon i).exp r) +
            (∑ j : ιIneq, ∑ k : κIneq j, ν j k * ((G.ineqCon j).terms k).exp r) = 0) := Iff.rfl

/-- Projection of objective dual weight nonnegativity from `IsDualFeasible`. -/
lemma IsDualFeasible.nonneg_obj {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq}
    {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (h : G.IsDualFeasible ν₀ μ ν) (k : κ₀) : 0 ≤ ν₀ k := h.1 k

/-- Projection of objective normalization `∑ k, ν₀ k = 1` from `IsDualFeasible`. -/
lemma IsDualFeasible.sum_obj_eq_one {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq}
    {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (h : G.IsDualFeasible ν₀ μ ν) : ∑ k : κ₀, ν₀ k = 1 := h.2.1

/-- Projection of inequality dual weight nonnegativity from `IsDualFeasible`. -/
lemma IsDualFeasible.nonneg_ineq {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq}
    {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (h : G.IsDualFeasible ν₀ μ ν) (j : ιIneq) (k : κIneq j) : 0 ≤ ν j k := h.2.2.1 j k

/-- Projection of exponent orthogonality from `IsDualFeasible`. -/
lemma IsDualFeasible.orthogonality {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq}
    {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (h : G.IsDualFeasible ν₀ μ ν) (r : ι) :
    (∑ k : κ₀, ν₀ k * (G.obj.terms k).exp r) +
      (∑ i : ιEq, μ i * (G.eqCon i).exp r) +
      (∑ j : ιIneq, ∑ k : κIneq j, ν j k * ((G.ineqCon j).terms k).exp r) = 0 := h.2.2.2 r

/-- Under `IsDualFeasible`, `ν₀` is a simplex probability weight on `Finset.univ`. -/
theorem IsDualFeasible.isSimplexWeightOn_obj {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq}
    {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (h : G.IsDualFeasible ν₀ μ ν) :
    (Finset.univ : Finset κ₀).IsSimplexWeightOn ν₀ :=
  ⟨fun k _ ↦ h.nonneg_obj k, h.sum_obj_eq_one⟩

/-- Dual feasibility forces the objective monomial index type `κ₀` to be nonempty. -/
theorem IsDualFeasible.nonempty_obj {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq}
    {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (h : G.IsDualFeasible ν₀ μ ν) : Nonempty κ₀ :=
  Finset.univ_nonempty_iff.mp h.isSimplexWeightOn_obj.nonempty

/-- Dual log-objective of a standard-form geometric program `G`:
`G.obj.dualLogGroup ν₀ + (∑ i, μ i * log (G.eqCon i).coeff) +`
`∑ j, (G.ineqCon j).dualLogGroup (ν j)`. -/
noncomputable def dualLogObj (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) : ℝ :=
  G.obj.dualLogGroup ν₀ +
    (∑ i : ιEq, μ i * Real.log (G.eqCon i).coeff) +
    ∑ j : ιIneq, (G.ineqCon j).dualLogGroup (ν j)

/-- Definitional unfolding of `GeometricProgram.dualLogObj`. -/
lemma dualLogObj_def (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) :
    G.dualLogObj ν₀ μ ν =
      G.obj.dualLogGroup ν₀ +
        (∑ i : ιEq, μ i * Real.log (G.eqCon i).coeff) +
        ∑ j : ιIneq, (G.ineqCon j).dualLogGroup (ν j) := rfl

/-- Exponential-form dual objective `G.dualObj ν₀ μ ν = Real.exp (G.dualLogObj ν₀ μ ν)` of a
standard-form geometric program `G`. -/
noncomputable def dualObj (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) : ℝ :=
  Real.exp (G.dualLogObj ν₀ μ ν)

/-- Definitional unfolding of `GeometricProgram.dualObj`. -/
lemma dualObj_def (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) :
    G.dualObj ν₀ μ ν = Real.exp (G.dualLogObj ν₀ μ ν) := rfl

/-- `GeometricProgram.dualObj` is strictly positive everywhere. -/
theorem dualObj_pos (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) :
    0 < G.dualObj ν₀ μ ν :=
  Real.exp_pos _

/-- Logarithm of `GeometricProgram.dualObj` recovers `GeometricProgram.dualLogObj`. -/
@[simp, grind =]
theorem log_dualObj (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) :
    Real.log (G.dualObj ν₀ μ ν) = G.dualLogObj ν₀ μ ν :=
  Real.log_exp _

/-- Dual global optimality of `(ν₀, μ, ν)` for a standard-form geometric program `G`. -/
def IsDualOpt (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) : Prop :=
  G.IsDualFeasible ν₀ μ ν ∧
    ∀ ν₀' μ' ν', G.IsDualFeasible ν₀' μ' ν' → G.dualObj ν₀' μ' ν' ≤ G.dualObj ν₀ μ ν

/-- Definitional unfolding of `GeometricProgram.IsDualOpt`. -/
lemma isDualOpt_def (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) :
    G.IsDualOpt ν₀ μ ν =
      (G.IsDualFeasible ν₀ μ ν ∧
        ∀ ν₀' μ' ν', G.IsDualFeasible ν₀' μ' ν' → G.dualObj ν₀' μ' ν' ≤ G.dualObj ν₀ μ ν) := rfl

@[simp, grind =]
lemma isDualOpt_iff (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    (ν₀ : κ₀ → ℝ) (μ : ιEq → ℝ) (ν : (j : ιIneq) → κIneq j → ℝ) :
    G.IsDualOpt ν₀ μ ν ↔
      G.IsDualFeasible ν₀ μ ν ∧
        ∀ ν₀' μ' ν', G.IsDualFeasible ν₀' μ' ν' → G.dualObj ν₀' μ' ν' ≤ G.dualObj ν₀ μ ν := Iff.rfl

end DualDef

/-! ### 3. Weak GP Duality and Zero-Duality-Gap Optimality Characterization -/

section DualityTheorems

variable {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
variable [Fintype ι] [Fintype κ₀] [Fintype ιEq] [Fintype ιIneq] [∀ j, Fintype (κIneq j)]

private lemma IsDualFeasible.sum_dotProduct_eq_zero {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq}
    {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (h : G.IsDualFeasible ν₀ μ ν) (y : ι → ℝ) :
    (∑ k : κ₀, ν₀ k • (G.obj.terms k).exp) ⬝ᵥ y +
      (∑ i : ιEq, μ i • (G.eqCon i).exp) ⬝ᵥ y +
      ∑ j : ιIneq, (∑ k : κIneq j, ν j k • ((G.ineqCon j).terms k).exp) ⬝ᵥ y = 0 := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hswap :
      ∑ j : ιIneq, ∑ r : ι, (∑ k : κIneq j, ν j k * ((G.ineqCon j).terms k).exp r) * y r =
        ∑ r : ι, (∑ j : ιIneq, ∑ k : κIneq j, ν j k * ((G.ineqCon j).terms k).exp r) * y r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  calc
    (∑ k : κ₀, ν₀ k * (G.obj.terms k).exp r) * y r +
        (∑ i : ιEq, μ i * (G.eqCon i).exp r) * y r +
        (∑ j : ιIneq, ∑ k : κIneq j, ν j k * ((G.ineqCon j).terms k).exp r) * y r
      = ((∑ k : κ₀, ν₀ k * (G.obj.terms k).exp r) +
          (∑ i : ιEq, μ i * (G.eqCon i).exp r) +
          (∑ j : ιIneq, ∑ k : κIneq j, ν j k * ((G.ineqCon j).terms k).exp r)) * y r := by ring
    _ = 0 := by rw [h.orthogonality r, zero_mul]

end DualityTheorems

private lemma eqCon_dotProduct_coordLog_eq_zero {ι κ₀ ιEq ιIneq : Type*}
    {κIneq : ιIneq → Type*} [Fintype ι] [Fintype ιEq] [∀ j, Fintype (κIneq j)]
    {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq} {x : ι → ℝ} (hx : G.IsFeasible x)
    (μ : ιEq → ℝ) :
    (∑ i : ιEq, μ i * Real.log (G.eqCon i).coeff) +
      (∑ i : ιEq, μ i • (G.eqCon i).exp) ⬝ᵥ coordLog x = 0 := by
  have hsingle (i : ιEq) : (G.eqCon i).exp ⬝ᵥ coordLog x + Real.log (G.eqCon i).coeff = 0 := by
    have hlog := congrArg Real.log (hx.2.1 i)
    rw [Real.log_one, ← coordExp_coordLog hx.1, Monomial.log_eval_coordExp] at hlog
    exact hlog
  have hdot :
      (∑ i : ιEq, μ i • (G.eqCon i).exp) ⬝ᵥ coordLog x =
        ∑ i : ιEq, μ i * ((G.eqCon i).exp ⬝ᵥ coordLog x) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hdot, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  calc
    μ i * Real.log (G.eqCon i).coeff + μ i * ((G.eqCon i).exp ⬝ᵥ coordLog x)
      = μ i * ((G.eqCon i).exp ⬝ᵥ coordLog x + Real.log (G.eqCon i).coeff) := by ring
    _ = 0 := by rw [hsingle i, mul_zero]

private lemma ineq_complementary_slackness_iff {ι κ₀ ιEq ιIneq : Type*}
    {κIneq : ιIneq → Type*} [Fintype ι] [∀ j, Fintype (κIneq j)]
    (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) {x : ι → ℝ} (hx : G.IsFeasible x)
    (ν : (j : ιIneq) → κIneq j → ℝ) (j : ιIneq) :
    (∑ k : κIneq j, ν j k) * Real.log ((G.ineqCon j).eval x) = 0 ↔
      ∑ k : κIneq j, ν j k = 0 ∨ (G.ineqCon j).eval x = 1 := by
  rcases isEmpty_or_nonempty (κIneq j) with hj | hj
  · simp
  · have hpos : 0 < (G.ineqCon j).eval x := (G.ineqCon j).eval_pos hx.1
    rw [mul_eq_zero]
    refine or_congr_right ?_
    exact ⟨fun h ↦ (Real.log_eq_zero.mp h).resolve_left hpos.ne' |>.resolve_right
      (by linarith), fun h ↦ by rw [h, Real.log_one]⟩

section DualityTheoremsCont

variable {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
variable [Fintype ι] [Fintype κ₀] [Fintype ιEq] [Fintype ιIneq] [∀ j, Fintype (κIneq j)]

private lemma dualLogObj_eq_add_sum_ineq {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq}
    {x : ι → ℝ} {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (hx : G.IsFeasible x) (hDual : G.IsDualFeasible ν₀ μ ν) :
    G.dualLogObj ν₀ μ ν =
      (G.obj.dualLogGroup ν₀ + (∑ k : κ₀, ν₀ k • (G.obj.terms k).exp) ⬝ᵥ coordLog x) +
        ∑ j : ιIneq,
          ((G.ineqCon j).dualLogGroup (ν j) +
            (∑ k : κIneq j, ν j k • ((G.ineqCon j).terms k).exp) ⬝ᵥ coordLog x) := by
  have heq0 := eqCon_dotProduct_coordLog_eq_zero hx μ
  have horth := hDual.sum_dotProduct_eq_zero (coordLog x)
  rw [dualLogObj_def, Finset.sum_add_distrib]
  linarith

private lemma ineq_sum_mul_log_nonpos {G : GeometricProgram ι κ₀ ιEq ιIneq κIneq}
    {x : ι → ℝ} {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (hx : G.IsFeasible x) (hDual : G.IsDualFeasible ν₀ μ ν) (j : ιIneq) :
    (∑ k : κIneq j, ν j k) * Real.log ((G.ineqCon j).eval x) ≤ 0 := by
  have hW : 0 ≤ ∑ k : κIneq j, ν j k := Finset.sum_nonneg fun k _ ↦ hDual.nonneg_ineq j k
  have hp_nonneg : 0 ≤ (G.ineqCon j).eval x :=
    Finset.sum_nonneg fun k _ ↦ (((G.ineqCon j).terms k).eval_pos hx.1).le
  have hlog_nonpos : Real.log ((G.ineqCon j).eval x) ≤ 0 :=
    Real.log_nonpos hp_nonneg (hx.2.2 j)
  exact mul_nonpos_of_nonneg_of_nonpos hW hlog_nonpos

/-- **Weak GP duality in log-space**: for every primal feasible `x` and dual feasible `(ν₀, μ, ν)`,
`G.dualLogObj ν₀ μ ν ≤ Real.log (G.obj.eval x)`. -/
theorem dualLogObj_le_log_eval (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    {x : ι → ℝ} {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (hx : G.IsFeasible x) (hDual : G.IsDualFeasible ν₀ μ ν) :
    G.dualLogObj ν₀ μ ν ≤ Real.log (G.obj.eval x) := by
  rw [dualLogObj_eq_add_sum_ineq hx hDual]
  have hobj :
      G.obj.dualLogGroup ν₀ + (∑ k : κ₀, ν₀ k • (G.obj.terms k).exp) ⬝ᵥ coordLog x ≤
        Real.log (G.obj.eval x) := by
    have h := G.obj.dualLogGroup_add_dotProduct_coordLog_le hDual.nonneg_obj hx.1
    rwa [hDual.sum_obj_eq_one, one_mul] at h
  have hineq :
      ∑ j : ιIneq,
        ((G.ineqCon j).dualLogGroup (ν j) +
          (∑ k : κIneq j, ν j k • ((G.ineqCon j).terms k).exp) ⬝ᵥ coordLog x) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    exact (Posynomial.dualLogGroup_add_dotProduct_coordLog_le (G.ineqCon j)
      (hDual.nonneg_ineq j) hx.1).trans (ineq_sum_mul_log_nonpos hx hDual j)
  linarith

/-- **Weak GP duality**: for every primal feasible `x` and dual feasible `(ν₀, μ, ν)`,
`G.dualObj ν₀ μ ν ≤ G.obj.eval x`. -/
theorem dualObj_le_eval (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    {x : ι → ℝ} {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (hx : G.IsFeasible x) (hDual : G.IsDualFeasible ν₀ μ ν) :
    G.dualObj ν₀ μ ν ≤ G.obj.eval x := by
  have : Nonempty κ₀ := hDual.nonempty_obj
  have hpos : 0 < G.obj.eval x := G.obj.eval_pos hx.1
  rw [dualObj_def, ← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (G.dualLogObj_le_log_eval hx hDual)

private lemma add_sum_eq_iff_of_le {α : Type*} [Fintype α] {A₀ B₀ : ℝ} {A B : α → ℝ}
    (h₀ : A₀ ≤ B₀) (hAB : ∀ j : α, A j ≤ B j) (hB : ∀ j : α, B j ≤ 0) :
    A₀ + ∑ j : α, A j = B₀ ↔ A₀ = B₀ ∧ (∀ j : α, B j = 0) ∧ (∀ j : α, A j = B j) := by
  constructor
  · intro heq
    have hgap0 : 0 ≤ B₀ - A₀ := sub_nonneg.mpr h₀
    have hgapAB : ∀ j : α, 0 ≤ B j - A j := fun j ↦ sub_nonneg.mpr (hAB j)
    have hgapB : ∀ j : α, 0 ≤ -B j := fun j ↦ neg_nonneg.mpr (hB j)
    have hsum1 : 0 ≤ ∑ j : α, (B j - A j) := Finset.sum_nonneg fun j _ ↦ hgapAB j
    have hsum2 : 0 ≤ ∑ j : α, (-B j) := Finset.sum_nonneg fun j _ ↦ hgapB j
    have htot : (B₀ - A₀) + (∑ j : α, (B j - A j)) + ∑ j : α, (-B j) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      linarith
    have hA₀ : A₀ = B₀ := by linarith
    have hsB : ∑ j : α, (-B j) = 0 := by linarith
    have hsAB : ∑ j : α, (B j - A j) = 0 := by linarith
    have hBj : ∀ j : α, B j = 0 := by
      intro j
      have hneg := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hgapB k).mp hsB j (Finset.mem_univ j)
      linarith
    have hAj : ∀ j : α, A j = B j := by
      intro j
      have hdiff :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hgapAB k).mp hsAB j (Finset.mem_univ j)
      linarith
    exact ⟨hA₀, hBj, hAj⟩
  · rintro ⟨hA₀, hBj, hAj⟩
    have hA0 : ∀ j : α, A j = 0 := fun j ↦ (hAj j).trans (hBj j)
    simp [hA₀, hA0]

/-- **Zero-duality-gap characterization in log-space**: under primal feasibility `G.IsFeasible x`
and dual feasibility `G.IsDualFeasible ν₀ μ ν`, `G.dualLogObj ν₀ μ ν = Real.log (G.obj.eval x)`
holds if and only if:
1. Objective weights match softmax weights: `ν₀ k = (G.obj.terms k).eval x / G.obj.eval x`,
2. Complementary slackness: `(∑ k, ν j k) * Real.log ((G.ineqCon j).eval x) = 0` for all `j`,
3. Active-inequality normalized weights match softmax weights: whenever `0 < ∑ k, ν j k`,
   `ν j k / (∑ l, ν j l) = ((G.ineqCon j).terms k).eval x / (G.ineqCon j).eval x`. -/
theorem dualLogObj_eq_log_eval_iff (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    {x : ι → ℝ} {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (hx : G.IsFeasible x) (hDual : G.IsDualFeasible ν₀ μ ν) :
    G.dualLogObj ν₀ μ ν = Real.log (G.obj.eval x) ↔
      (∀ k : κ₀, ν₀ k = (G.obj.terms k).eval x / G.obj.eval x) ∧
        (∀ j : ιIneq, (∑ k : κIneq j, ν j k) * Real.log ((G.ineqCon j).eval x) = 0) ∧
        (∀ j : ιIneq, 0 < ∑ k : κIneq j, ν j k →
          ∀ k : κIneq j,
            ν j k / (∑ l : κIneq j, ν j l) =
              ((G.ineqCon j).terms k).eval x / (G.ineqCon j).eval x) := by
  let A₀ : ℝ := G.obj.dualLogGroup ν₀ + (∑ k : κ₀, ν₀ k • (G.obj.terms k).exp) ⬝ᵥ coordLog x
  let B₀ : ℝ := Real.log (G.obj.eval x)
  let A : ιIneq → ℝ := fun j ↦
    (G.ineqCon j).dualLogGroup (ν j) +
      (∑ k : κIneq j, ν j k • ((G.ineqCon j).terms k).exp) ⬝ᵥ coordLog x
  let B : ιIneq → ℝ := fun j ↦ (∑ k : κIneq j, ν j k) * Real.log ((G.ineqCon j).eval x)
  have hA₀ : A₀ ≤ B₀ := by
    have h := G.obj.dualLogGroup_add_dotProduct_coordLog_le hDual.nonneg_obj hx.1
    rwa [hDual.sum_obj_eq_one, one_mul] at h
  have hAB : ∀ j : ιIneq, A j ≤ B j := fun j ↦
    (G.ineqCon j).dualLogGroup_add_dotProduct_coordLog_le (hDual.nonneg_ineq j) hx.1
  have hB : ∀ j : ιIneq, B j ≤ 0 := fun j ↦ ineq_sum_mul_log_nonpos hx hDual j
  rw [dualLogObj_eq_add_sum_ineq hx hDual]
  change A₀ + ∑ j : ιIneq, A j = B₀ ↔ _
  rw [add_sum_eq_iff_of_le hA₀ hAB hB]
  have hobj_iff : A₀ = B₀ ↔ ∀ k : κ₀, ν₀ k = (G.obj.terms k).eval x / G.obj.eval x := by
    have hW0 : 0 < ∑ k : κ₀, ν₀ k := by rw [hDual.sum_obj_eq_one]; exact zero_lt_one
    have heq :=
      G.obj.dualLogGroup_add_dotProduct_coordLog_eq_iff hDual.nonneg_obj hW0 hx.1
    simpa only [A₀, B₀, hDual.sum_obj_eq_one, one_mul, div_one] using heq
  have hineq_iff :
      (∀ j : ιIneq, A j = B j) ↔
        ∀ j : ιIneq, 0 < ∑ k : κIneq j, ν j k →
          ∀ k : κIneq j,
            ν j k / (∑ l : κIneq j, ν j l) =
              ((G.ineqCon j).terms k).eval x / (G.ineqCon j).eval x := by
    refine forall_congr' fun j ↦ ?_
    have hW_nonneg : 0 ≤ ∑ k : κIneq j, ν j k :=
      Finset.sum_nonneg fun k _ ↦ hDual.nonneg_ineq j k
    rcases hW_nonneg.eq_or_lt with hW0 | hWpos
    · have hν0 : ν j = 0 := by
        ext k
        exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hDual.nonneg_ineq j l).mp
          hW0.symm k (Finset.mem_univ k)
      have hAj : A j = 0 := by
        simp [A, hν0]
      have hBj : B j = 0 := by simp [B, ← hW0]
      simp [hAj, hBj, ← hW0]
    · constructor
      · intro hAj _
        exact ((G.ineqCon j).dualLogGroup_add_dotProduct_coordLog_eq_iff
          (hDual.nonneg_ineq j) hWpos hx.1).mp hAj
      · intro h
        exact ((G.ineqCon j).dualLogGroup_add_dotProduct_coordLog_eq_iff
          (hDual.nonneg_ineq j) hWpos hx.1).mpr (h hWpos)
  exact and_congr hobj_iff (and_congr Iff.rfl hineq_iff)

/-- **Zero-duality-gap optimality characterization**: under `G.IsFeasible x` and
`G.IsDualFeasible ν₀ μ ν`, `G.dualObj ν₀ μ ν = G.obj.eval x` holds if and only if:
1. `ν₀ k = (G.obj.terms k).eval x / G.obj.eval x` for every `k : κ₀`,
2. Complementary slackness: `∑ k, ν j k = 0 ∨ (G.ineqCon j).eval x = 1` for every `j : ιIneq`,
3. Active-inequality normalized weights match softmax weights: whenever `0 < ∑ k, ν j k`,
   `ν j k / (∑ l, ν j l) = ((G.ineqCon j).terms k).eval x / (G.ineqCon j).eval x`. -/
theorem dualObj_eq_eval_iff (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    {x : ι → ℝ} {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (hx : G.IsFeasible x) (hDual : G.IsDualFeasible ν₀ μ ν) :
    G.dualObj ν₀ μ ν = G.obj.eval x ↔
      (∀ k : κ₀, ν₀ k = (G.obj.terms k).eval x / G.obj.eval x) ∧
        (∀ j : ιIneq, ∑ k : κIneq j, ν j k = 0 ∨ (G.ineqCon j).eval x = 1) ∧
        (∀ j : ιIneq, 0 < ∑ k : κIneq j, ν j k →
          ∀ k : κIneq j,
            ν j k / (∑ l : κIneq j, ν j l) =
              ((G.ineqCon j).terms k).eval x / (G.ineqCon j).eval x) := by
  have : Nonempty κ₀ := hDual.nonempty_obj
  have hpos : 0 < G.obj.eval x := G.obj.eval_pos hx.1
  have hexp_iff : G.dualObj ν₀ μ ν = G.obj.eval x ↔
      G.dualLogObj ν₀ μ ν = Real.log (G.obj.eval x) := by
    rw [dualObj_def]
    constructor
    · intro h
      have h' := congrArg Real.log h
      rwa [Real.log_exp] at h'
    · intro h
      rw [h, Real.exp_log hpos]
  rw [hexp_iff, G.dualLogObj_eq_log_eval_iff hx hDual]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun j ↦ ?_) Iff.rfl)
  exact ineq_complementary_slackness_iff G hx ν j

/-- **Primal optimality certificate from zero duality gap**: if primal feasible `x` and dual
feasible `(ν₀, μ, ν)` satisfy `G.dualObj ν₀ μ ν = G.obj.eval x`, then `x` is primal global
optimal (`G.IsPrimalOpt x`). -/
theorem isPrimalOpt_of_dualObj_eq_eval (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    {x : ι → ℝ} {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (hx : G.IsFeasible x) (hDual : G.IsDualFeasible ν₀ μ ν)
    (hgap : G.dualObj ν₀ μ ν = G.obj.eval x) : G.IsPrimalOpt x :=
  ⟨hx, fun _ hx' ↦ hgap ▸ G.dualObj_le_eval hx' hDual⟩

/-- **Dual optimality certificate from zero duality gap**: if primal feasible `x` and dual feasible
`(ν₀, μ, ν)` satisfy `G.dualObj ν₀ μ ν = G.obj.eval x`, then `(ν₀, μ, ν)` is dual global
optimal (`G.IsDualOpt ν₀ μ ν`). -/
theorem isDualOpt_of_dualObj_eq_eval (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq)
    {x : ι → ℝ} {ν₀ : κ₀ → ℝ} {μ : ιEq → ℝ} {ν : (j : ιIneq) → κIneq j → ℝ}
    (hx : G.IsFeasible x) (hDual : G.IsDualFeasible ν₀ μ ν)
    (hgap : G.dualObj ν₀ μ ν = G.obj.eval x) : G.IsDualOpt ν₀ μ ν :=
  ⟨hDual, fun _ _ _ hDual' ↦ (G.dualObj_le_eval hx hDual').trans hgap.symm.le⟩

end DualityTheoremsCont

end GeometricProgram

/-! ### 4. Concrete `Fin 2` Duality Witnesses -/

section ConcreteWitnesses

private noncomputable def gpDualWitnessProgram :
    GeometricProgram (Fin 2) (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
  ⟨⟨![⟨3, by norm_num, ![1, 0]⟩, ⟨1, zero_lt_one, ![0, 1]⟩]⟩,
    fun _ ↦ ⟨1 / 2, by norm_num, ![1, -1]⟩,
    fun _ ↦ ⟨![⟨2, by norm_num, ![-2, 0]⟩, ⟨1 / 2, by norm_num, ![0, -1]⟩]⟩⟩

private lemma rpow_neg_two_of_pos {a : ℝ} (ha : 0 < a) : a ^ (-2 : ℝ) = a⁻¹ ^ 2 := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast,
    inv_pow]

private lemma gpDualWitness_dualFeasible :
    gpDualWitnessProgram.IsDualFeasible ![6 / 7, 1 / 7] ![-4 / 21] (fun _ ↦ ![1 / 3, 1 / 3]) := by
  refine ⟨fun k ↦ ?_, ?_, fun j k ↦ ?_, fun r ↦ ?_⟩
  · fin_cases k <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · fin_cases j
    fin_cases k <;> norm_num
  · fin_cases r <;>
      simp [gpDualWitnessProgram, Fin.sum_univ_two] <;>
      norm_num

private lemma gpDualWitness_primalFeasible_opt :
    gpDualWitnessProgram.IsFeasible ![2, 1] := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    simp [gpDualWitnessProgram, Monomial.eval_def, Fin.prod_univ_two]
  · fin_cases j
    simp [gpDualWitnessProgram, Posynomial.eval_def, Monomial.eval_def, Fin.sum_univ_two,
      Fin.prod_univ_two, rpow_neg_two_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num

private lemma gpDualWitness_eq_eval :
    gpDualWitnessProgram.dualObj ![6 / 7, 1 / 7] ![-4 / 21] (fun _ ↦ ![1 / 3, 1 / 3]) =
      gpDualWitnessProgram.obj.eval ![2, 1] := by
  refine (gpDualWitnessProgram.dualObj_eq_eval_iff
    gpDualWitness_primalFeasible_opt gpDualWitness_dualFeasible).mpr ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;>
      simp [gpDualWitnessProgram, Posynomial.eval_def, Monomial.eval_def, Fin.sum_univ_two,
        Fin.prod_univ_two] <;>
      norm_num
  · intro j
    fin_cases j
    right
    simp [gpDualWitnessProgram, Posynomial.eval_def, Monomial.eval_def, Fin.sum_univ_two,
      Fin.prod_univ_two, rpow_neg_two_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · intro j _ k
    fin_cases j
    fin_cases k <;>
      simp [gpDualWitnessProgram, Posynomial.eval_def, Monomial.eval_def, Fin.sum_univ_two,
        Fin.prod_univ_two, rpow_neg_two_of_pos (by norm_num : (0 : ℝ) < 2)] <;>
      norm_num

/-- Concrete `Fin 2` geometric-program witness attaining **strong duality** (zero duality gap) at
an explicit primal-dual optimal pair: minimize $3x_0 + x_1$ subject to
$\frac{1}{2} x_0 x_1^{-1} = 1$ and $2 x_0^{-2} + \frac{1}{2} x_1^{-1} \le 1$, attained at
$x = (2, 1)$ and dual multipliers $\nu_0 = (6/7, 1/7)$, $\mu = (-4/21)$, $\nu = (1/3, 1/3)$ with
optimal value $7$. -/
theorem exists_gp_strong_duality_witness_fin2 :
    ∃ (G : GeometricProgram (Fin 2) (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2))
      (x : Fin 2 → ℝ) (ν₀ : Fin 2 → ℝ) (μ : Fin 1 → ℝ) (ν : Fin 1 → Fin 2 → ℝ),
      G.IsFeasible x ∧ G.IsDualFeasible ν₀ μ ν ∧
      G.dualObj ν₀ μ ν = G.obj.eval x ∧ G.IsPrimalOpt x ∧ G.IsDualOpt ν₀ μ ν :=
  ⟨gpDualWitnessProgram, ![2, 1], ![6 / 7, 1 / 7], ![-4 / 21], fun _ ↦ ![1 / 3, 1 / 3],
    gpDualWitness_primalFeasible_opt, gpDualWitness_dualFeasible, gpDualWitness_eq_eval,
    gpDualWitnessProgram.isPrimalOpt_of_dualObj_eq_eval gpDualWitness_primalFeasible_opt
      gpDualWitness_dualFeasible gpDualWitness_eq_eval,
    gpDualWitnessProgram.isDualOpt_of_dualObj_eq_eval gpDualWitness_primalFeasible_opt
      gpDualWitness_dualFeasible gpDualWitness_eq_eval⟩

/-- Concrete `Fin 2` witness exhibiting a **strict weak-duality gap**
`G.dualObj ν₀ μ ν < G.obj.eval x` at a non-optimal primal feasible point $x = (4, 2)$ (where
$g = 7 < 14 = p_0(4, 2)$). -/
theorem exists_gp_strict_weak_duality_gap_fin2 :
    ∃ (G : GeometricProgram (Fin 2) (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2))
      (x : Fin 2 → ℝ) (ν₀ : Fin 2 → ℝ) (μ : Fin 1 → ℝ) (ν : Fin 1 → Fin 2 → ℝ),
      G.IsFeasible x ∧ G.IsDualFeasible ν₀ μ ν ∧ G.dualObj ν₀ μ ν < G.obj.eval x := by
  have hx_feas : gpDualWitnessProgram.IsFeasible ![4, 2] := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      simp [gpDualWitnessProgram, Monomial.eval_def, Fin.prod_univ_two, Real.rpow_neg_one]
      norm_num
    · fin_cases j
      simp [gpDualWitnessProgram, Posynomial.eval_def, Monomial.eval_def, Fin.sum_univ_two,
        Fin.prod_univ_two, rpow_neg_two_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_neg_one]
      norm_num
  have hval_opt : gpDualWitnessProgram.obj.eval ![2, 1] = 7 := by
    simp [gpDualWitnessProgram, Posynomial.eval_def, Monomial.eval_def, Fin.sum_univ_two,
      Fin.prod_univ_two]
    norm_num
  have hval_sub : gpDualWitnessProgram.obj.eval ![4, 2] = 14 := by
    simp [gpDualWitnessProgram, Posynomial.eval_def, Monomial.eval_def, Fin.sum_univ_two,
      Fin.prod_univ_two]
    norm_num
  refine ⟨gpDualWitnessProgram, ![4, 2], ![6 / 7, 1 / 7], ![-4 / 21], fun _ ↦ ![1 / 3, 1 / 3],
    hx_feas, gpDualWitness_dualFeasible, ?_⟩
  rw [gpDualWitness_eq_eval, hval_opt, hval_sub]
  norm_num

end ConcreteWitnesses

end Optimization
