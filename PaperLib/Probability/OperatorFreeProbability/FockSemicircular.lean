module

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import PaperLib.Probability.OperatorFreeProbability.Basic
public import PaperLib.Probability.OperatorFreeProbability.Semicircular
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Full Fock Space Realization of Operator-Valued Semicircular Elements

Full Fock space construction of operator-valued semicircular elements over the algebra
`H →L[ℂ] H` of bounded operators on a complex Hilbert space `H` for any generalized Kraus
covariance `η(b) = V^* b V` and self-adjoint mean `D : H →L[ℂ] H`.

On `FockSpace H = lp (fun _ : ℕ ↦ H) 2`, the algebra `H →L[ℂ] H` embeds diagonally via
`fockIncl H`, the vacuum projection onto the `0`-th summand induces the operator conditional
expectation `fockCondExp H`, and the weighted left creation operator `fockShift V` acts levelwise
by `(L_V x)_0 = 0` and `(L_V x)_{n+1} = V (x_n)`. Under this shift, `L_V + L_V^*` satisfies an
exact rank-one covariance relation with the unilateral shift `L_1`, yielding the noncrossing
pair-partition moment recursion `opValSemicircularMoment (fockCovariance V)` and the
Helton–Rashidi Far–Speicher Cauchy functional equation on `upperHalfSpace (H →L[ℂ] H)`. All
declarations in this module depend only on the standard Lean axioms.

## Main declarations

* `ProbabilityTheory.FockSpace`, `ProbabilityTheory.fockVacuumEmbed`,
  `ProbabilityTheory.fockVacuumEmbed_apply`, `ProbabilityTheory.fockIncl`,
  `ProbabilityTheory.fockIncl_apply`, `ProbabilityTheory.fockCondExp`,
  `ProbabilityTheory.fockCondExp_apply`,
  `ProbabilityTheory.instIsOperatorConditionalExpectationFock`.
* `ProbabilityTheory.fockShift`, `ProbabilityTheory.fockShift_apply_zero`,
  `ProbabilityTheory.fockShift_apply_succ`, `ProbabilityTheory.fockShift_single`.
* `ProbabilityTheory.fockSemicircular`, `ProbabilityTheory.fockSemicircular_def`,
  `ProbabilityTheory.isSelfAdjoint_fockSemicircular`, `ProbabilityTheory.fockCovariance`,
  `ProbabilityTheory.fockCovariance_apply`,
  `ProbabilityTheory.isOpValSemicircular_fockSemicircular`,
  `ProbabilityTheory.mul_opValCauchyTransform_fockSemicircular`,
  `ProbabilityTheory.opValMoment_fockSemicircular_fin_two_three`.
-/

public section

open scoped CStarAlgebra ComplexOrder InnerProduct InnerProductSpace NNReal ENNReal Matrix

namespace ProbabilityTheory

/-! ### Full Fock space, vacuum conditional expectation, and weighted shift -/

section FockBasic

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The full Fock Hilbert space `⨁_{n : ℕ} H` realized as `lp (fun _ : ℕ ↦ H) 2`. -/
abbrev FockSpace : Type _ := lp (fun _ : ℕ ↦ H) 2

/-- Isometric vacuum embedding `P₀ : H →L[ℂ] FockSpace H` onto the `0`-th Fock summand. -/
noncomputable def fockVacuumEmbed : H →L[ℂ] FockSpace H :=
  lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 (0 : ℕ)

/-- Applying `fockVacuumEmbed H` places a vector in the `0`-th summand of `FockSpace H`. -/
@[simp] theorem fockVacuumEmbed_apply (u : H) :
    fockVacuumEmbed H u = lp.single 2 0 u := by simp [fockVacuumEmbed]

variable {H}

private def fockShiftFun (V : H →L[ℂ] H) (x : FockSpace H) : ℕ → H
  | 0 => 0
  | n + 1 => V (x n)

private lemma memℓp_fockShiftFun (V : H →L[ℂ] H) (x : FockSpace H) :
    Memℓp (fockShiftFun V x) 2 ∧
      ∑' n : ℕ, ‖fockShiftFun V x n‖ ^ 2 ≤ (‖V‖ * ‖x‖) ^ 2 := by
  have hx_sum : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.2
  have hVx_le : ∀ n : ℕ, ‖V (x n)‖ ^ 2 ≤ ‖V‖ ^ 2 * ‖x n‖ ^ 2 := fun n ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm (x n)) 2
  have hVx_sum : Summable (fun n : ℕ ↦ ‖V (x n)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) hVx_le (hx_sum.mul_left (‖V‖ ^ 2))
  have hshift_sum : Summable (fun n : ℕ ↦ ‖fockShiftFun V x n‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hVx_sum
  refine ⟨(memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hshift_sum), ?_⟩
  have hsplit := hshift_sum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit
  have hsum_eq : ∑' n : ℕ, ‖fockShiftFun V x n‖ ^ 2 = ∑' n : ℕ, ‖V (x n)‖ ^ 2 := by
    simpa [fockShiftFun] using hsplit.symm
  have hnorm_sq : ∑' n : ℕ, ‖x n‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).symm
  calc
    ∑' n : ℕ, ‖fockShiftFun V x n‖ ^ 2 = ∑' n : ℕ, ‖V (x n)‖ ^ 2 := hsum_eq
    _ ≤ ∑' n : ℕ, ‖V‖ ^ 2 * ‖x n‖ ^ 2 := hVx_sum.tsum_le_tsum hVx_le (hx_sum.mul_left (‖V‖ ^ 2))
    _ = ‖V‖ ^ 2 * ∑' n : ℕ, ‖x n‖ ^ 2 := tsum_mul_left
    _ = (‖V‖ * ‖x‖) ^ 2 := by rw [hnorm_sq, mul_pow]

/-- Weighted left creation operator `L_V` on `FockSpace H`: `(L_V x)_0 = 0` and
`(L_V x)_{n+1} = V (x_n)`. -/
noncomputable def fockShift (V : H →L[ℂ] H) : FockSpace H →L[ℂ] FockSpace H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fockShiftFun V x, (memℓp_fockShiftFun V x).1⟩
      map_add' := fun x y ↦ by
        ext i; change fockShiftFun V (x + y) i = fockShiftFun V x i + fockShiftFun V y i
        rcases i with _ | n <;> simp [fockShiftFun]
      map_smul' := fun c x ↦ by
        ext i; change fockShiftFun V (c • x) i = c • fockShiftFun V x i
        rcases i with _ | n <;> simp [fockShiftFun] }
    ‖V‖
    (fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hnorm_sq :
          ‖(⟨fockShiftFun V x, (memℓp_fockShiftFun V x).1⟩ : FockSpace H)‖ ^ 2 =
            ∑' n : ℕ, ‖fockShiftFun V x n‖ ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            (⟨fockShiftFun V x, (memℓp_fockShiftFun V x).1⟩ : FockSpace H)
      have hsq : ‖(⟨fockShiftFun V x, (memℓp_fockShiftFun V x).1⟩ : FockSpace H)‖ ^ 2 ≤
          (‖V‖ * ‖x‖) ^ 2 := hnorm_sq.trans_le (memℓp_fockShiftFun V x).2
      by_contra! hlt
      exact not_lt_of_ge hsq
        (pow_lt_pow_left₀ hlt (mul_nonneg (norm_nonneg V) (norm_nonneg x)) two_ne_zero))

/-- The `0`-th coordinate of `fockShift V x` vanishes. -/
@[simp] theorem fockShift_apply_zero (V : H →L[ℂ] H) (x : FockSpace H) :
    fockShift V x 0 = 0 := by rfl

/-- The `(n + 1)`-st coordinate of `fockShift V x` equals `V (x n)`. -/
@[simp] theorem fockShift_apply_succ (V : H →L[ℂ] H) (x : FockSpace H) (n : ℕ) :
    fockShift V x (n + 1) = V (x n) := by rfl

/-- Action of `fockShift V` on a single summand vector `lp.single 2 n u`. -/
@[simp] theorem fockShift_single (V : H →L[ℂ] H) (n : ℕ) (u : H) :
    fockShift V (lp.single 2 n u) = lp.single 2 (n + 1) (V u) := by
  ext i; rcases i with _ | m
  · simp
  · by_cases hmn : m = n <;> simp [hmn]

end FockBasic

/-! ### Conditional expectation and semicircular realization on complete Hilbert spaces -/

section FockRealization

private lemma star_mul_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : E →L[ℂ] E) : star (A * B) = star B * star A := by
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_comp]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unital `⋆`-inclusion of `H →L[ℂ] H` into `FockSpace H →L[ℂ] FockSpace H` by ampliation. -/
noncomputable def fockIncl : (H →L[ℂ] H) →⋆ₐ[ℂ] (FockSpace H →L[ℂ] FockSpace H) where
  toFun := lp.ampliation ℕ 2
  map_one' := lp.ampliation_one
  map_mul' := lp.ampliation_mul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by ext x n; simp [Algebra.algebraMap_eq_smul_one]
  map_star' b := (lp.star_ampliation b).symm

/-- Coordinatewise action of `fockIncl H b` on `FockSpace H`. -/
@[simp] theorem fockIncl_apply (b : H →L[ℂ] H) (x : FockSpace H) (n : ℕ) :
    fockIncl H b x n = b (x n) := by simp [fockIncl]

private lemma fockIncl_single (b : H →L[ℂ] H) (n : ℕ) (u : H) :
    fockIncl H b (lp.single 2 n u) = lp.single 2 n (b u) := by
  ext i; by_cases hin : i = n <;> simp [hin]

private lemma fockVacuumEmbed_adjoint_apply (x : FockSpace H) :
    ContinuousLinearMap.adjoint (fockVacuumEmbed H) x = x 0 := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, fockVacuumEmbed_apply, lp.inner_single_left]

/-- Vacuum conditional expectation `E_0(T) = P₀† ∘L T ∘L P₀` from `B(FockSpace H)` to `B(H)`. -/
noncomputable def fockCondExp : (FockSpace H →L[ℂ] FockSpace H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun T := (fockVacuumEmbed H)† ∘L T ∘L fockVacuumEmbed H
  map_add' T S := by ext u; simp
  map_smul' c T := by ext u; simp

/-- Evaluating `fockCondExp H T` on `u : H` extracts the `0`-th coordinate of
`T (lp.single 2 0 u)`. -/
@[simp] theorem fockCondExp_apply (T : FockSpace H →L[ℂ] FockSpace H) (u : H) :
    fockCondExp H T u = (T (lp.single 2 0 u)) 0 := by
  simp [fockCondExp, fockVacuumEmbed_adjoint_apply]

/-- `fockCondExp H` is a unital C⋆-conditional expectation onto `fockIncl H`. -/
instance instIsOperatorConditionalExpectationFock :
    IsOperatorConditionalExpectation (fockIncl H) (fockCondExp H) where
  map_one := by ext u; simp
  map_mul_left b T := by ext u; simp
  map_mul_right T b := by
    ext u; change fockCondExp H (T * fockIncl H b) u = fockCondExp H T (b u)
    rw [fockCondExp_apply, mul_apply_eq_comp, fockIncl_single, fockCondExp_apply]
  map_star_mul_self_nonneg T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hcomp : fockCondExp H (star T * T) =
        (T ∘L fockVacuumEmbed H)† ∘L (T ∘L fockVacuumEmbed H) := by
      ext u; simp [fockCondExp, ContinuousLinearMap.star_eq_adjoint]
    rw [hcomp]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self (T ∘L fockVacuumEmbed H)

variable {H}

private lemma star_fockShift_apply (V : H →L[ℂ] H) (y : FockSpace H) (n : ℕ) :
    ((star (fockShift V)) y) n = (star V) (y (n + 1)) := by
  refine ext_inner_left ℂ fun u ↦ ?_
  have hlhs :
      ⟪u, ((star (fockShift V)) y) n⟫_ℂ = ⟪lp.single 2 n u, (star (fockShift V)) y⟫_ℂ := by
    rw [lp.inner_single_left]
  rw [hlhs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    fockShift_single, lp.inner_single_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

private lemma star_fockShift_single_zero (V : H →L[ℂ] H) (u : H) :
    (star (fockShift V)) (lp.single 2 0 u) = 0 := by
  ext n; simp [star_fockShift_apply]

private lemma star_fockCentered_eq (V : H →L[ℂ] H) :
    star (fockShift V + star (fockShift V)) = fockShift V + star (fockShift V) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, map_add, ContinuousLinearMap.adjoint_adjoint]
  exact add_comm _ _

/-- Fock-space operator-valued semicircular model `ι(D) + L_V + L_V^*` on `FockSpace H`. -/
noncomputable def fockSemicircular (D V : H →L[ℂ] H) : FockSpace H →L[ℂ] FockSpace H :=
  fockIncl H D + fockShift V + star (fockShift V)

/-- Unfolding identity for `ProbabilityTheory.fockSemicircular`. -/
theorem fockSemicircular_def (D V : H →L[ℂ] H) :
    fockSemicircular D V = fockIncl H D + fockShift V + star (fockShift V) := by rfl

/-- If `D` is self-adjoint, then `fockSemicircular D V` is self-adjoint. -/
theorem isSelfAdjoint_fockSemicircular {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (V : H →L[ℂ] H) :
    IsSelfAdjoint (fockSemicircular D V) := by
  have hD_incl : (fockIncl H D)† = fockIncl H D := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hD.star_eq]
  rw [ContinuousLinearMap.isSelfAdjoint_iff', fockSemicircular_def, map_add, map_add, hD_incl,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
  abel

/-- Generalized Kraus covariance map `b ↦ V^* b V` on `H →L[ℂ] H`. -/
noncomputable def fockCovariance (V : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun b := star V * b * V
  map_add' b₁ b₂ := by noncomm_ring
  map_smul' c b := by simp

/-- Evaluation of `ProbabilityTheory.fockCovariance` on `b : H →L[ℂ] H`. -/
@[simp] theorem fockCovariance_apply (V b : H →L[ℂ] H) :
    fockCovariance V b = star V * b * V := by rfl

private lemma fockIncl_fockShift_one (b : H →L[ℂ] H) (y : FockSpace H) :
    fockIncl H b (fockShift (1 : H →L[ℂ] H) y) = fockShift (1 : H →L[ℂ] H) (fockIncl H b y) := by
  ext i; rcases i with _ | n <;> simp

private lemma fockCenteredStep_fockShift_one (V : H →L[ℂ] H) (y : FockSpace H) :
    (fockShift V + star (fockShift V)) (fockShift (1 : H →L[ℂ] H) y) =
      fockShift (1 : H →L[ℂ] H) ((fockShift V + star (fockShift V)) y) +
        lp.single 2 0 ((star V) (y 0)) := by
  ext i; rcases i with _ | _ | n <;> simp [star_fockShift_apply]

private noncomputable def fockWord (V : H →L[ℂ] H) :
    (n : ℕ) → (Fin n → (H →L[ℂ] H)) → (FockSpace H →L[ℂ] FockSpace H)
  | 0, _ => fockShift V + star (fockShift V)
  | n + 1, b =>
      (fockShift V + star (fockShift V)) * fockIncl H (b 0) * fockWord V n (b ∘ Fin.succ)

private lemma fockWord_eq_prod (V : H →L[ℂ] H) :
    ∀ (n : ℕ) (b : Fin n → (H →L[ℂ] H)),
      fockWord V n b =
        (fockShift V + star (fockShift V)) *
          (List.ofFn fun i : Fin n ↦ fockIncl H (b i) * (fockShift V + star (fockShift V))).prod
  | 0, _ => by simp [fockWord]
  | n + 1, b => by
      rw [fockWord, List.ofFn_succ, List.prod_cons, ← mul_assoc, ← mul_assoc,
        fockWord_eq_prod V n (b ∘ Fin.succ), mul_assoc, mul_assoc]
      rfl

private lemma fockWord_congr (V : H →L[ℂ] H) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (c₁ : Fin m₁ → (H →L[ℂ] H)) (c₂ : Fin m₂ → (H →L[ℂ] H))
    (hc : ∀ (i : ℕ) (h₁ : i < m₁) (h₂ : i < m₂), c₁ ⟨i, h₁⟩ = c₂ ⟨i, h₂⟩) :
    fockWord V m₁ c₁ = fockWord V m₂ c₂ := by
  subst hm; congr 1; funext ⟨i, hi⟩; exact hc i hi hi

private noncomputable def fockPrefixVec (V : H →L[ℂ] H) {n : ℕ}
    (c : Fin n → (H →L[ℂ] H)) (y : FockSpace H) : Fin (n + 1) → H
  | ⟨0, _⟩ => y 0
  | ⟨r + 1, hj⟩ =>
    star (c ⟨r, by omega⟩) ((star (fockWord V r (fun i : Fin r ↦ c ⟨i.1, by omega⟩)) y) 0)

private lemma fockPrefixVec_zero (V : H →L[ℂ] H) {n : ℕ}
    (c : Fin n → (H →L[ℂ] H)) (y : FockSpace H) :
    fockPrefixVec V c y 0 = y 0 := rfl

private lemma fockPrefixVec_succ (V : H →L[ℂ] H) {n : ℕ}
    (c : Fin (n + 1) → (H →L[ℂ] H)) (y : FockSpace H) (j : Fin (n + 1)) :
    fockPrefixVec V c y j.succ =
      fockPrefixVec V (c ∘ Fin.succ)
        (fockIncl H (star (c 0)) ((fockShift V + star (fockShift V)) y)) j := by
  rcases j with ⟨_ | r, hj⟩
  · simp only [Fin.succ_mk, fockPrefixVec, fockWord, star_fockCentered_eq, fockIncl_apply]; rfl
  · simp only [Fin.succ_mk, fockPrefixVec, Function.comp_apply]
    have hstar_word :
        star (fockWord V (r + 1) (fun i : Fin (r + 1) ↦ c ⟨i.1, by omega⟩)) y =
          star (fockWord V r (fun i : Fin r ↦ c ⟨i.1 + 1, by omega⟩))
            (fockIncl H (star (c 0)) ((fockShift V + star (fockShift V)) y)) := by
      rw [fockWord, star_mul_clm, star_mul_clm, star_fockCentered_eq, ← map_star]; rfl
    rw [hstar_word]

private lemma fockInner_shift_word (V : H →L[ℂ] H) :
    ∀ (n : ℕ) (c : Fin n → (H →L[ℂ] H)) (y : FockSpace H) (u : H),
      ⟪fockShift (1 : H →L[ℂ] H) y, fockWord V n c (lp.single 2 0 u)⟫_ℂ =
        ∑ j : Fin (n + 1),
          if hjn : j.1 = n then ⟪(star V) (fockPrefixVec V c y j), u⟫_ℂ
          else
            ⟪lp.single 2 0 (star (c ⟨j.1, by omega⟩) ((star V) (fockPrefixVec V c y j))),
              fockWord V (n - 1 - j.1)
                (fun i : Fin (n - 1 - j.1) ↦ c ⟨j.1 + 1 + i.1, by omega⟩)
                (lp.single 2 0 u)⟫_ℂ
  | 0, c, y, u => by
      rw [fockWord, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, star_fockCentered_eq,
        fockCenteredStep_fockShift_one, Fin.sum_univ_one, lp.inner_single_right]
      simp [fockPrefixVec_zero]
  | n + 1, c, y, u => by
      set s₀ := fockShift V + star (fockShift V)
      set y' : FockSpace H := fockIncl H (star (c 0)) (s₀ y)
      set c' : Fin n → (H →L[ℂ] H) := c ∘ Fin.succ
      have hstep :
          ⟪fockShift (1 : H →L[ℂ] H) y, fockWord V (n + 1) c (lp.single 2 0 u)⟫_ℂ =
            ⟪lp.single 2 0 (star (c 0) ((star V) (y 0))),
              fockWord V n c' (lp.single 2 0 u)⟫_ℂ +
            ⟪fockShift (1 : H →L[ℂ] H) y', fockWord V n c' (lp.single 2 0 u)⟫_ℂ := by
        rw [fockWord, mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          star_fockCentered_eq, fockCenteredStep_fockShift_one,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, map_add, fockIncl_fockShift_one, fockIncl_single, inner_add_left, add_comm]
      rw [hstep, Fin.sum_univ_succ (n := n + 1), fockInner_shift_word V n c' y' u]
      congr 1
      · simp only [Fin.val_zero, Nat.zero_ne_add_one, ↓reduceDIte, fockPrefixVec_zero]
        have hw : fockWord V n c' =
            fockWord V (n + 1 - 1 - 0)
              (fun i : Fin (n + 1 - 1 - 0) ↦ c ⟨0 + 1 + i.1, by omega⟩) :=
          fockWord_congr V (by omega) _ _ fun i _ _ ↦ by
            simp only [c', Function.comp_apply, Fin.succ_mk, zero_add, add_comm 1 i]
        rw [hw]; rfl
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [fockPrefixVec_succ]
        by_cases hjn : j.1 = n
        · have hjs : j.succ.1 = n + 1 := by simp [hjn]
          simp only [hjn, hjs, ↓reduceDIte]; rfl
        · have hjs : j.succ.1 ≠ n + 1 := by simp [hjn]
          simp only [hjn, hjs, ↓reduceDIte]
          have hc_eq : c ⟨j.succ.1, by omega⟩ = c' ⟨j.1, by omega⟩ := rfl
          have hw :
              fockWord V (n + 1 - 1 - j.succ.1)
                (fun i : Fin (n + 1 - 1 - j.succ.1) ↦ c ⟨j.succ.1 + 1 + i.1, by omega⟩) =
              fockWord V (n - 1 - j.1)
                (fun i : Fin (n - 1 - j.1) ↦ c' ⟨j.1 + 1 + i.1, by omega⟩) :=
            fockWord_congr V (by simp only [Fin.val_succ]; omega) _ _ fun i _ _ ↦ by
              simp only [c', Function.comp_apply, Fin.succ_mk, Fin.val_succ]
              congr 1; simp only [Fin.mk.injEq]; omega
          rw [hc_eq, hw]

private noncomputable def fockInnerB (V : H →L[ℂ] H) {n : ℕ}
    (b : Fin (n + 1) → (H →L[ℂ] H)) : Fin (n + 1) → (H →L[ℂ] H)
  | ⟨0, _⟩ => b 0
  | ⟨r + 1, hj⟩ =>
    b 0 * opValSemicircularMoment (fockCovariance V) r
      (fun i : Fin r ↦ b ⟨i.1 + 1, by omega⟩) * b ⟨r + 1, hj⟩

private lemma opValSemicircularMoment_fock_succ (V : H →L[ℂ] H) (n : ℕ)
    (b : Fin (n + 1) → (H →L[ℂ] H)) :
    opValSemicircularMoment (fockCovariance V) (n + 1) b =
      ∑ j : Fin (n + 1),
        if hjn : j.1 = n then fockCovariance V (fockInnerB V b j)
        else fockCovariance V (fockInnerB V b j) * b ⟨j.1 + 1, by omega⟩ *
          opValSemicircularMoment (fockCovariance V) (n - 1 - j.1)
            (fun i : Fin (n - 1 - j.1) ↦ b ⟨j.1 + 2 + i.1, by omega⟩) := by
  rw [opValSemicircularMoment_succ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases j with ⟨_ | r, hj⟩ <;> rfl

private lemma star_fockCovariance_apply_apply (V X : H →L[ℂ] H) (v : H) :
    (star (fockCovariance V X)) v = (star V) ((star X) (V v)) := by
  rw [fockCovariance_apply, star_mul_clm, star_mul_clm, star_star, mul_apply_eq_comp,
    mul_apply_eq_comp]

private lemma fockInner_word_eq_moment (V : H →L[ℂ] H) :
    ∀ (n : ℕ) (b : Fin n → (H →L[ℂ] H)) (v u : H),
      ⟪lp.single 2 0 v, fockWord V n b (lp.single 2 0 u)⟫_ℂ =
        ⟪v, opValSemicircularMoment (fockCovariance V) n b u⟫_ℂ
  | 0, b, v, u => by simp [fockWord, star_fockShift_single_zero, lp.inner_single_left]
  | n + 1, b, v, u => by
      set s₀ := fockShift V + star (fockShift V)
      set y₀ : FockSpace H := lp.single 2 0 (star (b 0) (V v))
      have hs0 : fockIncl H (star (b 0)) (s₀ (lp.single 2 0 v)) =
          fockShift (1 : H →L[ℂ] H) y₀ := by
        simp [s₀, y₀, star_fockShift_single_zero, fockIncl_single]
      have hlhs :
          ⟪lp.single 2 0 v, fockWord V (n + 1) b (lp.single 2 0 u)⟫_ℂ =
            ⟪fockShift (1 : H →L[ℂ] H) y₀,
              fockWord V n (b ∘ Fin.succ) (lp.single 2 0 u)⟫_ℂ := by
        rw [fockWord, mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          star_fockCentered_eq, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hs0]
      rw [hlhs, fockInner_shift_word, opValSemicircularMoment_fock_succ, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hstar_coord : ∀ (r : ℕ) (_ : r < n + 1) (d : Fin r → (H →L[ℂ] H)) (x : H),
          ((star (fockWord V r d)) (lp.single 2 0 x)) 0 =
            (star (opValSemicircularMoment (fockCovariance V) r d)) x := by
        intro r _ d x
        refine ext_inner_left ℂ fun w ↦ ?_
        have h0 : ⟪w, ((star (fockWord V r d)) (lp.single 2 0 x)) 0⟫_ℂ =
            ⟪lp.single 2 0 w, (star (fockWord V r d)) (lp.single 2 0 x)⟫_ℂ := by
          rw [lp.inner_single_left]
        rw [h0, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← inner_conj_symm, fockInner_word_eq_moment V r d x w, inner_conj_symm,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      have hz_eq :
          (star V) (fockPrefixVec V (b ∘ Fin.succ) y₀ j) =
            (star (fockCovariance V (fockInnerB V b j))) v := by
        rw [star_fockCovariance_apply_apply]
        rcases j with ⟨_ | r, hj⟩
        · simp only [fockPrefixVec, fockInnerB, y₀, lp.single_apply_self]
        · simp only [fockPrefixVec, fockInnerB, y₀, Function.comp_apply, Fin.succ_mk]
          rw [hstar_coord r (by omega), star_mul_clm, star_mul_clm]
          simp only [mul_apply_eq_comp]
      rw [hz_eq]
      by_cases hjn : j.1 = n
      · simp only [hjn, ↓reduceDIte, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      · simp only [hjn, ↓reduceDIte]
        have htail_eq :
            fockWord V (n - 1 - j.1)
              (fun i : Fin (n - 1 - j.1) ↦ (b ∘ Fin.succ) ⟨j.1 + 1 + i.1, by omega⟩) =
            fockWord V (n - 1 - j.1)
              (fun i : Fin (n - 1 - j.1) ↦ b ⟨j.1 + 2 + i.1, by omega⟩) :=
          fockWord_congr V rfl _ _ fun i _ _ ↦ by
            simp only [Function.comp_apply, Fin.succ_mk]
            congr 1; simp only [Fin.mk.injEq]; omega
        rw [htail_eq, fockInner_word_eq_moment V (n - 1 - j.1)]
        simp only [Function.comp_apply, Fin.succ_mk, mul_apply_eq_comp,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
termination_by n => n

/-- **Full Fock space realization**: `fockSemicircular D V = ι(D) + L_V + L_V^*` is
operator-valued semicircular over `(fockIncl H, fockCondExp H)` with mean `D` and covariance
`b ↦ V^* b V`. -/
theorem isOpValSemicircular_fockSemicircular {D : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (V : H →L[ℂ] H) :
    IsOpValSemicircular (fockIncl H) (fockCondExp H) (fockSemicircular D V) D
      (fockCovariance V) where
  isSelfAdjoint := isSelfAdjoint_fockSemicircular hD V
  isSelfAdjoint_mean := hD
  centered_moment n b := by
    have hsub : fockSemicircular D V - fockIncl H D = fockShift V + star (fockShift V) := by
      rw [fockSemicircular_def]; abel
    rw [hsub, opValMoment_def]
    change fockCondExp H ((fockShift V + star (fockShift V)) *
        (List.ofFn fun i : Fin n ↦ fockIncl H (b i) * (fockShift V + star (fockShift V))).prod) =
      opValSemicircularMoment (fockCovariance V) n b
    rw [← fockWord_eq_prod]
    ext u; refine ext_inner_left ℂ fun v ↦ ?_
    have h0 : ⟪v, fockCondExp H (fockWord V n b) u⟫_ℂ =
        ⟪lp.single 2 0 v, fockWord V n b (lp.single 2 0 u)⟫_ℂ := by
      rw [fockCondExp_apply, lp.inner_single_left]
    rw [h0, fockInner_word_eq_moment]

/-- The operator-valued Cauchy transform of `fockSemicircular D V` solves the Helton–Rashidi
Far–Speicher equation `b * G b = 1 + (D + V^* G b V) * G b` on `upperHalfSpace (H →L[ℂ] H)`. -/
theorem mul_opValCauchyTransform_fockSemicircular {D : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (V : H →L[ℂ] H) {b : H →L[ℂ] H} (hb : b ∈ upperHalfSpace (H →L[ℂ] H)) :
    b * opValCauchyTransform (fockIncl H) (fockCondExp H) (fockSemicircular D V) b =
      1 + (D + star V *
          opValCauchyTransform (fockIncl H) (fockCondExp H) (fockSemicircular D V) b * V) *
        opValCauchyTransform (fockIncl H) (fockCondExp H) (fockSemicircular D V) b :=
  (isOpValSemicircular_fockSemicircular hD V).mul_opValCauchyTransform_eq
    ((continuous_const.mul continuous_id).mul continuous_const) hb

/-! ### Non-commuting `2 × 2` matrix witness at `n = 3` -/

private lemma matrix_fin_two_three_witness :
    let mV : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 2, 0]
    let m₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let m₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 1]
    let m₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 0]
    mV * m₀ ≠ m₀ * mV ∧
      m₀ * m₁ ≠ m₁ * m₀ ∧
      star mV * (m₀ * (star mV * m₁ * mV) * m₂) * mV ≠
        star mV * (m₀ * m₁ * m₂) * mV ∧
      (star mV * m₀ * mV) * m₁ * (star mV * m₂ * mV) +
          star mV * (m₀ * (star mV * m₁ * mV) * m₂) * mV =
        (!![0, 0; 0, 9] : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro mV m₀ m₁ m₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [mV, m₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro h
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [m₀, m₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro h
    have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
    simp only [mV, m₀, m₁, m₂, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two] at h11
    norm_num at h11
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [mV, m₀, m₁, m₂, Matrix.add_apply, Matrix.mul_apply, Matrix.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.sum_univ_two] <;>
      norm_num

/-- Non-commuting `2 × 2` witness on `EuclideanSpace ℂ (Fin 2)` at `n = 3`: for explicit
non-commuting operators `V` and `b 0, b 1, b 2`, the fourth centered moment of
`fockSemicircular 0 V` evaluates to `η (b 0) * b 1 * η (b 2) + η (b 0 * η (b 1) * b 2)`, and the
nested covariance summand strictly differs from the un-nested product `η (b 0 * b 1 * b 2)`. -/
theorem opValMoment_fockSemicircular_fin_two_three :
    let V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    let b : Fin 3 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      ![Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ),
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ),
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (!![1, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)]
    let η := fockCovariance V
    V * b 0 ≠ b 0 * V ∧
      b 0 * b 1 ≠ b 1 * b 0 ∧
      η (b 0 * η (b 1) * b 2) ≠ η (b 0 * b 1 * b 2) ∧
      opValMoment (fockIncl (EuclideanSpace ℂ (Fin 2))).toAlgHom
          (fockCondExp (EuclideanSpace ℂ (Fin 2))) (fockSemicircular 0 V) 3 b =
        η (b 0) * b 1 * η (b 2) + η (b 0 * η (b 1) * b 2) ∧
      opValMoment (fockIncl (EuclideanSpace ℂ (Fin 2))).toAlgHom
          (fockCondExp (EuclideanSpace ℂ (Fin 2))) (fockSemicircular 0 V) 3 b =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (!![0, 0; 0, 9] : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro V b η
  obtain ⟨hVbM, hb01M, hnestM, hevalM⟩ := matrix_fin_two_three_witness
  let φ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  have hV : V = φ (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hb0 : b 0 = φ (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hb1 : b 1 = φ (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hb2 : b 2 = φ (!![1, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hsa0 : IsSelfAdjoint (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mpr (map_zero ContinuousLinearMap.adjoint)
  have h0 : fockSemicircular (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) V =
      fockSemicircular 0 V - fockIncl (EuclideanSpace ℂ (Fin 2)) 0 := by simp
  have hmom : opValMoment (fockIncl (EuclideanSpace ℂ (Fin 2))).toAlgHom
      (fockCondExp (EuclideanSpace ℂ (Fin 2))) (fockSemicircular 0 V) 3 b =
      η (b 0) * b 1 * η (b 2) + η (b 0 * η (b 1) * b 2) := by
    rw [h0, (isOpValSemicircular_fockSemicircular hsa0 V).centered_moment,
      opValSemicircularMoment_three]
  have hVb : V * b 0 ≠ b 0 * V := by
    rw [hV, hb0, ← map_mul φ, ← map_mul φ]; exact fun h ↦ hVbM (EquivLike.injective φ h)
  have hb01 : b 0 * b 1 ≠ b 1 * b 0 := by
    rw [hb0, hb1, ← map_mul φ, ← map_mul φ]; exact fun h ↦ hb01M (EquivLike.injective φ h)
  have hnest : η (b 0 * η (b 1) * b 2) ≠ η (b 0 * b 1 * b 2) := by
    simp only [η, fockCovariance_apply, hV, hb0, hb1, hb2, ← map_star φ, ← map_mul φ]
    exact fun h ↦ hnestM (EquivLike.injective φ h)
  have heval : η (b 0) * b 1 * η (b 2) + η (b 0 * η (b 1) * b 2) =
      φ (!![0, 0; 0, 9] : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [η, fockCovariance_apply, hV, hb0, hb1, hb2, ← map_star φ, ← map_mul φ, ← map_add φ]
    exact congr_arg φ hevalM
  exact ⟨hVb, hb01, hnest, hmom, hmom.trans heval⟩

end FockRealization

end ProbabilityTheory
