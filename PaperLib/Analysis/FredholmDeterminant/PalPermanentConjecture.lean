module

public import PaperLib.Analysis.FredholmDeterminant.Basic
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

import PaperLib.Analysis.FredholmDeterminant.Perturbation
import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Soumik Pal's Permanent Conjecture and the McCullagh–Pal Fredholm Determinant

This module formalizes the analytic carriers, unconditional operator-theoretic foundations, and
canonical open-conjecture statement for Soumik Pal's sharp second-order permanent asymptotics of
sampled exponential kernel matrices on $[0, 1]^2$, building on Sumit Mukherjee's entropic large
deviation theory on permutation groups and Peter McCullagh's trace-class Fredholm determinant
approximation for doubly stochastic matrices. All declarations in this module are proved under
standard Lean axioms.

## Main declarations

- `Matrix.palSampleMatrix`, `Matrix.permanent_palSampleMatrix_pos`,
  `Matrix.permanent_palSampleMatrix_zero`: sampled exponential kernel matrices and permanents.
- `Matrix.IsPalAdmissibleCost`, `Matrix.isPalAdmissibleCost_zero`,
  `Matrix.isPalAdmissibleCost_sq_sub`, `Matrix.not_isPalAdmissibleCost_const_one`,
  `Matrix.not_isPalAdmissibleCost_sub`, `Matrix.not_isPalAdmissibleCost_add_mul_sq_sub`: Pal's
  $C^2$ symmetric diagonal-vanishing reflection-invariant cost class, witnesses, and benchmarks.
- `Matrix.IsUnitSquareSchrodingerPotentials`, `Matrix.unitSquareSchrodingerDensity`,
  `Matrix.palRateLambda`, `Matrix.IsUnitSquareSchrodingerPotentials.exists_shift_eq_on`,
  `Matrix.IsUnitSquareSchrodingerPotentials.add_eq_on`,
  `Matrix.IsUnitSquareSchrodingerPotentials.density_eq_on`,
  `Matrix.IsUnitSquareSchrodingerPotentials.palRateLambda_eq`: uniform-marginal Schrödinger bridge
  potentials on $[0, 1]^2$ and uniqueness up to constant shift.
- `Matrix.unitIccConstOne`, `Matrix.palAveragingCLM`, `Matrix.palKernelL2`,
  `Matrix.palIntegralCLM`, `Matrix.palFredholmDet`,
  `Matrix.nuclearENorm_palAveragingCLM_sub_adjoint_comp_lt_top`, `Matrix.ofReal_palFredholmDet`,
  `Matrix.IsUnitSquareSchrodingerPotentials.palFredholmDet_eq`, `Matrix.palFredholmDet_zero`:
  $L^2([0, 1], \mathbb{C})$ operators, trace-class/reality properties, and zero-cost evaluation.
- `Matrix.PalPermanentConjectureFor`, `Matrix.PalPermanentConjecture`,
  `Matrix.tendsto_palSampleMatrix_zero_asymptotics`, `Matrix.palPermanentConjectureFor_zero`,
  `Matrix.exists_not_palPermanentConjectureFor_of_drop_contDiffOn`,
  `Matrix.PalPermanentConjecture.tendsto_log_sub_mul_rate`,
  `Matrix.PalPermanentConjecture.tendsto_log_div_n`: Pal's conjecture, zero-cost verification,
  $C^2$ regularity sharpness counterexample, and conditional recovery of Mukherjee's rate limit.
-/

public section

open Filter Finset MeasureTheory Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace Matrix

/-! ### 1. Sampled Exponential Kernel Matrix -/

private lemma permanent_eq_sum_perm {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommSemiring R] (M : Matrix n n R) :
    M.permanent = ∑ σ : Equiv.Perm n, ∏ i : n, M (σ i) i := by rfl

/-- The $n \times n$ sampled exponential kernel matrix associated to `C : ℝ × ℝ → ℝ`, with `(i, j)`
entry $\exp(-C((i + 1)/n, (j + 1)/n))$ for `i, j : Fin n`. -/
noncomputable def palSampleMatrix (C : ℝ × ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    Real.exp (-C (((i : ℕ) + 1 : ℝ) / (n : ℝ), ((j : ℕ) + 1 : ℝ) / (n : ℝ)))

theorem palSampleMatrix_def (C : ℝ × ℝ → ℝ) (n : ℕ) :
    palSampleMatrix C n = Matrix.of fun i j : Fin n ↦
      Real.exp (-C (((i : ℕ) + 1 : ℝ) / (n : ℝ), ((j : ℕ) + 1 : ℝ) / (n : ℝ))) := by rfl

@[simp, grind =] theorem palSampleMatrix_apply (C : ℝ × ℝ → ℝ) (n : ℕ) (i j : Fin n) :
    palSampleMatrix C n i j =
      Real.exp (-C (((i : ℕ) + 1 : ℝ) / (n : ℝ), ((j : ℕ) + 1 : ℝ) / (n : ℝ))) := by rfl

/-- Every entry of `palSampleMatrix C n` is strictly positive. -/
theorem palSampleMatrix_entry_pos (C : ℝ × ℝ → ℝ) {n : ℕ} (i j : Fin n) :
    0 < palSampleMatrix C n i j := by rw [palSampleMatrix_apply]; exact Real.exp_pos _

/-- For every cost `C` and dimension `n`, `(palSampleMatrix C n).permanent` is strictly positive. -/
theorem permanent_palSampleMatrix_pos (C : ℝ × ℝ → ℝ) (n : ℕ) :
    0 < (palSampleMatrix C n).permanent := by
  rw [permanent_eq_sum_perm]
  exact Finset.sum_pos
    (fun σ _ ↦ Finset.prod_pos fun i _ ↦ palSampleMatrix_entry_pos C (σ i) i) Finset.univ_nonempty

/-- For the identically zero cost function, `palSampleMatrix 0 n` is the all-ones matrix. -/
theorem palSampleMatrix_zero (n : ℕ) : palSampleMatrix 0 n = Matrix.of fun _ _ ↦ 1 := by
  ext i j; simp

/-- The permanent of the zero-cost sampled matrix `palSampleMatrix 0 n` equals `n!`. -/
@[simp] theorem permanent_palSampleMatrix_zero (n : ℕ) :
    (palSampleMatrix 0 n).permanent = (n.factorial : ℝ) := by
  rw [permanent_eq_sum_perm]; simp [Fintype.card_perm, Fintype.card_fin]

/-! ### 2. Admissible Pal Cost Functions on $[0, 1]^2$ -/

/-- Admissibility predicate in Soumik Pal's permanent conjecture: `C : ℝ × ℝ → ℝ` is $C^2$ on
$[0, 1]^2$, symmetric in `(x, y)`, vanishes on the diagonal `C(x, x) = 0`, and is invariant under
joint reflection `(x, y) ↦ (1 - x, 1 - y)`. -/
def IsPalAdmissibleCost (C : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, C (x, y) = C (y, x)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, C (x, x) = 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, C (1 - x, 1 - y) = C (x, y))

theorem isPalAdmissibleCost_def (C : ℝ × ℝ → ℝ) :
    IsPalAdmissibleCost C = (ContDiffOn ℝ 2 C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, C (x, y) = C (y, x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, C (x, x) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, C (1 - x, 1 - y) = C (x, y))) := by rfl

@[simp, grind =] theorem isPalAdmissibleCost_iff (C : ℝ × ℝ → ℝ) :
    IsPalAdmissibleCost C ↔ ContDiffOn ℝ 2 C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, C (x, y) = C (y, x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, C (x, x) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, C (1 - x, 1 - y) = C (x, y)) := by rfl

/-- An admissible Pal cost function is $C^2$ on $[0, 1]^2$. -/
theorem IsPalAdmissibleCost.contDiffOn {C : ℝ × ℝ → ℝ} (hC : IsPalAdmissibleCost C) :
    ContDiffOn ℝ 2 C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  ((isPalAdmissibleCost_iff C).mp hC).1

/-- An admissible Pal cost function is continuous on $[0, 1]^2$. -/
theorem IsPalAdmissibleCost.continuousOn {C : ℝ × ℝ → ℝ} (hC : IsPalAdmissibleCost C) :
    ContinuousOn C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := hC.contDiffOn.continuousOn

/-- Symmetry of an admissible Pal cost function on $[0, 1]^2$. -/
theorem IsPalAdmissibleCost.symm {C : ℝ × ℝ → ℝ} (hC : IsPalAdmissibleCost C)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    C (x, y) = C (y, x) := ((isPalAdmissibleCost_iff C).mp hC).2.1 x hx y hy

/-- Diagonal vanishing of an admissible Pal cost function on $[0, 1]$. -/
theorem IsPalAdmissibleCost.diag_zero {C : ℝ × ℝ → ℝ} (hC : IsPalAdmissibleCost C)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : C (x, x) = 0 :=
  ((isPalAdmissibleCost_iff C).mp hC).2.2.1 x hx

/-- Joint reflection invariance of an admissible Pal cost function on $[0, 1]^2$. -/
theorem IsPalAdmissibleCost.reflect_symm {C : ℝ × ℝ → ℝ} (hC : IsPalAdmissibleCost C)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    C (1 - x, 1 - y) = C (x, y) := ((isPalAdmissibleCost_iff C).mp hC).2.2.2 x hx y hy

/-- The identically zero function is an admissible Pal cost on $[0, 1]^2$. -/
theorem isPalAdmissibleCost_zero : IsPalAdmissibleCost 0 :=
  (isPalAdmissibleCost_iff 0).mpr
    ⟨contDiffOn_const, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- The quadratic Mallows cost $(x, y) \mapsto (x - y)^2$ is Pal-admissible on $[0, 1]^2$. -/
theorem isPalAdmissibleCost_sq_sub : IsPalAdmissibleCost (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) := by
  rw [isPalAdmissibleCost_iff]
  exact ⟨((contDiff_fst.sub contDiff_snd).pow 2).contDiffOn,
    fun _ _ _ _ ↦ by ring, fun _ _ ↦ by ring, fun _ _ _ _ ↦ by ring⟩

/-- Negative benchmark: constant `1` fails diagonal vanishing at `(0, 0)`. -/
theorem not_isPalAdmissibleCost_const_one : ¬ IsPalAdmissibleCost (fun _ ↦ 1) := fun h ↦ by
  have h0 := h.diag_zero (x := 0) ⟨le_rfl, zero_le_one⟩; norm_num at h0

/-- Negative benchmark: `(x, y) ↦ x - y` fails symmetry on $[0, 1]^2$. -/
theorem not_isPalAdmissibleCost_sub : ¬ IsPalAdmissibleCost (fun p : ℝ × ℝ ↦ p.1 - p.2) :=
  fun h ↦ by
    have hsym := h.symm (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    norm_num at hsym

/-- Negative benchmark: `(x, y) ↦ (x + y)(x - y)^2` is smooth, symmetric, and zero on the
diagonal, yet fails joint reflection symmetry `(x, y) ↦ (1 - x, 1 - y)` on $[0, 1]^2$. -/
theorem not_isPalAdmissibleCost_add_mul_sq_sub :
    ¬ IsPalAdmissibleCost (fun p : ℝ × ℝ ↦ (p.1 + p.2) * (p.1 - p.2) ^ 2) := fun h ↦ by
  have href := h.reflect_symm (x := 0) (y := 1 / 2) ⟨le_rfl, zero_le_one⟩ (by norm_num)
  norm_num at href

/-! ### 3. Schrödinger Bridge Potentials, Entropic Density, and Mukherjee Rate -/

/-- Continuous Schrödinger bridge potentials `(α, β)` on $[0, 1]$ for `C : ℝ × ℝ → ℝ`: `α` and
`β` are continuous on $[0, 1]$ and give $\exp(-C(x, y) - \alpha(x) - \beta(y))$ uniform marginals
equal to `1` in both coordinates on $[0, 1]$. -/
def IsUnitSquareSchrodingerPotentials (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) : Prop :=
  ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧ ContinuousOn β (Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-C (x, y) - α x - β y) = 1) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-C (x, y) - α x - β y) = 1)

theorem isUnitSquareSchrodingerPotentials_def (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    IsUnitSquareSchrodingerPotentials C α β =
      (ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧ ContinuousOn β (Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-C (x, y) - α x - β y) = 1) ∧
        (∀ y ∈ Set.Icc (0 : ℝ) 1,
          ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-C (x, y) - α x - β y) = 1)) := by rfl

@[simp, grind =]
theorem isUnitSquareSchrodingerPotentials_iff (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    IsUnitSquareSchrodingerPotentials C α β ↔
      ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧ ContinuousOn β (Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-C (x, y) - α x - β y) = 1) ∧
        (∀ y ∈ Set.Icc (0 : ℝ) 1,
          ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-C (x, y) - α x - β y) = 1) := by rfl

/-- Entropic Schrödinger bridge coupling density
$\rho(x, y) = \exp(-C(x, y) - \alpha(x) - \beta(y))$. -/
noncomputable def unitSquareSchrodingerDensity
    (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-C p - α p.1 - β p.2)

theorem unitSquareSchrodingerDensity_def (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    unitSquareSchrodingerDensity C α β = fun p ↦ Real.exp (-C p - α p.1 - β p.2) := by rfl

@[simp, grind =]
theorem unitSquareSchrodingerDensity_apply (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) (p : ℝ × ℝ) :
    unitSquareSchrodingerDensity C α β p = Real.exp (-C p - α p.1 - β p.2) := by rfl

/-- Sumit Mukherjee's entropic rate functional
$\Lambda = \int_0^1 \int_0^1 (\alpha(x) + \beta(y))\,dy\,dx$. -/
noncomputable def palRateLambda (α β : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, (α x + β y)

theorem palRateLambda_def (α β : ℝ → ℝ) :
    palRateLambda α β = ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, (α x + β y) := by rfl

private lemma volume_Icc_zero_one_real : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
  simp [Measure.real, Real.volume_Icc]

private lemma integrableOn_Icc_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) : IntegrableOn f (Set.Icc (0 : ℝ) 1) :=
  (hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
    Set.Subset.rfl 1).integrable le_rfl

/-- For continuous `α, β` on $[0, 1]$, `palRateLambda α β` splits as
$\int_0^1 \alpha(x)\,dx + \int_0^1 \beta(y)\,dy$. -/
theorem palRateLambda_eq_add_integrals {α β : ℝ → ℝ}
    (hα : ContinuousOn α (Set.Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Set.Icc (0 : ℝ) 1)) :
    palRateLambda α β = (∫ x in Set.Icc (0 : ℝ) 1, α x) + (∫ y in Set.Icc (0 : ℝ) 1, β y) := by
  have hiα := integrableOn_Icc_of_continuousOn hα
  have hiβ := integrableOn_Icc_of_continuousOn hβ
  have hinner : ∀ x : ℝ, (∫ y in Set.Icc (0 : ℝ) 1, (α x + β y)) =
      α x + ∫ y in Set.Icc (0 : ℝ) 1, β y := fun x ↦ by
    rw [integral_add (integrableOn_const (hs := by simp [Real.volume_Icc])) hiβ,
      setIntegral_const, volume_Icc_zero_one_real, one_smul]
  simp_rw [palRateLambda_def, hinner]
  rw [integral_add hiα (integrableOn_const (hs := by simp [Real.volume_Icc])),
    setIntegral_const, volume_Icc_zero_one_real, one_smul]

/-- Gauge shift invariance: shifting `(α, β)` to `(α + c, β - c)` preserves
`IsUnitSquareSchrodingerPotentials`. -/
theorem IsUnitSquareSchrodingerPotentials.shift {C : ℝ × ℝ → ℝ} {α β : ℝ → ℝ}
    (h : IsUnitSquareSchrodingerPotentials C α β) (c : ℝ) :
    IsUnitSquareSchrodingerPotentials C (fun x ↦ α x + c) (fun y ↦ β y - c) := by
  rw [isUnitSquareSchrodingerPotentials_iff] at h ⊢
  refine ⟨h.1.add continuousOn_const, h.2.1.sub continuousOn_const, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · convert h.2.2.1 x hx using 3; congr 1; ring
  · convert h.2.2.2 y hy using 3; congr 1; ring

/-- Shifting `(α, β)` to `(α + c, β - c)` leaves `unitSquareSchrodingerDensity` unchanged. -/
@[simp]
theorem unitSquareSchrodingerDensity_shift (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) (c : ℝ) :
    unitSquareSchrodingerDensity C (fun x ↦ α x + c) (fun y ↦ β y - c) =
      unitSquareSchrodingerDensity C α β := by
  ext p; simp only [unitSquareSchrodingerDensity_apply]; congr 1; ring

/-- Shifting `(α, β)` to `(α + c, β - c)` leaves `palRateLambda` unchanged. -/
@[simp]
theorem palRateLambda_shift (α β : ℝ → ℝ) (c : ℝ) :
    palRateLambda (fun x ↦ α x + c) (fun y ↦ β y - c) = palRateLambda α β := by
  have h : ∀ x y : ℝ, (α x + c) + (β y - c) = α x + β y := fun _ _ ↦ by ring
  simp_rw [palRateLambda_def, h]

private lemma eq_zero_on_Icc_of_nonneg_of_integral_eq_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hg_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g y)
    (hg_int : ∫ y in Set.Icc (0 : ℝ) 1, g y = 0) : ∀ y ∈ Set.Icc (0 : ℝ) 1, g y = 0 := by
  intro y₀ hy₀
  by_contra hne
  have hpos : 0 < g y₀ := lt_of_le_of_ne (hg_nonneg y₀ hy₀) (Ne.symm hne)
  rcases Metric.mem_nhdsWithin_iff.mp
      ((hg_cont y₀ hy₀).eventually (Ici_mem_nhds (half_lt_self hpos))) with ⟨δ, hδ, hball⟩
  let a : ℝ := max 0 (y₀ - δ / 2)
  let b : ℝ := min 1 (y₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hy₀.2]⟩, ⟨by linarith [hy₀.1], by linarith⟩⟩
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 :=
    fun y hy ↦ ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
  have hlow : ∀ y ∈ Set.Icc a b, g y₀ / 2 ≤ g y := fun y hy ↦ hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_trans (le_max_right _ _) hy.1],
      by linarith [le_trans hy.2 (min_le_right _ _)]⟩, hsub hy⟩
  have hint_g := integrableOn_Icc_of_continuousOn hg_cont
  have hle1 := setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Icc]))
    (hint_g.mono_set hsub) measurableSet_Icc hlow
  have hle2 := setIntegral_mono_set hint_g
    ((ae_restrict_mem measurableSet_Icc).mono hg_nonneg) hsub.eventuallySubset
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (le_of_lt (sub_pos.mpr hab)), smul_eq_mul] at hle1
  linarith [mul_pos (sub_pos.mpr hab) (half_pos hpos)]

private lemma continuousOn_density {C : ℝ × ℝ → ℝ} {α β : ℝ → ℝ}
    (hC : ContinuousOn C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hα : ContinuousOn α (Set.Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (unitSquareSchrodingerDensity C α β)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [unitSquareSchrodingerDensity_def]
  exact Real.continuous_exp.comp_continuousOn
    ((hC.neg.sub (hα.comp continuousOn_fst fun _ hp ↦ hp.1)).sub
      (hβ.comp continuousOn_snd fun _ hp ↦ hp.2))

/-- **Uniqueness of Schrödinger bridge potentials up to additive shift.** For any continuous cost
`C` on $[0, 1]^2$, any two pairs `(α₁, β₁)` and `(α₂, β₂)` satisfying
`IsUnitSquareSchrodingerPotentials C` differ on $[0, 1]$ by a single real constant `c`:
`α₁ = α₂ + c` and `β₁ = β₂ - c` on $[0, 1]$. -/
theorem IsUnitSquareSchrodingerPotentials.exists_shift_eq_on {C : ℝ × ℝ → ℝ}
    {α₁ β₁ α₂ β₂ : ℝ → ℝ} (hC : ContinuousOn C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (h₁ : IsUnitSquareSchrodingerPotentials C α₁ β₁)
    (h₂ : IsUnitSquareSchrodingerPotentials C α₂ β₂) :
    ∃ c : ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, α₁ x = α₂ x + c) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, β₁ y = β₂ y - c) := by
  rw [isUnitSquareSchrodingerPotentials_iff] at h₁ h₂
  let u : ℝ → ℝ := fun x ↦ α₁ x - α₂ x
  let v : ℝ → ℝ := fun y ↦ β₁ y - β₂ y
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  rcases isCompact_Icc.exists_isMaxOn hne (h₁.1.sub h₂.1) with ⟨x₀, hx₀, hx₀_max⟩
  rcases isCompact_Icc.exists_isMinOn hne (h₁.2.1.sub h₂.2.1) with ⟨y₁, hy₁, hy₁_min⟩
  have hcont₁ := continuousOn_density hC h₁.1 h₁.2.1
  have hcont₂ := continuousOn_density hC h₂.1 h₂.2.1
  have hs_y₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun y ↦ Real.exp (-C (x, y) - α₁ x - β₁ y)) (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ hcont₁.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
  have hs_y₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun y ↦ Real.exp (-C (x, y) - α₂ x - β₂ y)) (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ hcont₂.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
  have hs_x₁ : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun x ↦ Real.exp (-C (x, y) - α₁ x - β₁ y)) (Set.Icc (0 : ℝ) 1) :=
    fun y hy ↦ hcont₁.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hy⟩
  have hs_x₂ : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun x ↦ Real.exp (-C (x, y) - α₂ x - β₂ y)) (Set.Icc (0 : ℝ) 1) :=
    fun y hy ↦ hcont₂.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hy⟩
  have hrow_le : u x₀ + v y₁ ≤ 0 := by
    have hle := setIntegral_mono_on (integrableOn_Icc_of_continuousOn (hs_y₁ x₀ hx₀))
      ((integrableOn_Icc_of_continuousOn (hs_y₂ x₀ hx₀)).const_mul (Real.exp (-u x₀ - v y₁)))
      measurableSet_Icc fun y hy ↦ by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hvy : v y₁ ≤ v y := hy₁_min hy; dsimp only [u, v] at hvy ⊢; linarith
    rw [h₁.2.2.1 x₀ hx₀, integral_const_mul, h₂.2.2.1 x₀ hx₀, mul_one, Real.one_le_exp_iff] at hle
    linarith
  have hcol_ge : 0 ≤ u x₀ + v y₁ := by
    have hle := setIntegral_mono_on
      ((integrableOn_Icc_of_continuousOn (hs_x₂ y₁ hy₁)).const_mul (Real.exp (-u x₀ - v y₁)))
      (integrableOn_Icc_of_continuousOn (hs_x₁ y₁ hy₁)) measurableSet_Icc fun x hx ↦ by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hux : u x ≤ u x₀ := hx₀_max hx; dsimp only [u, v] at hux ⊢; linarith
    rw [integral_const_mul, h₂.2.2.2 y₁ hy₁, mul_one, h₁.2.2.2 y₁ hy₁, Real.exp_le_one_iff] at hle
    linarith
  have hsum_zero : u x₀ + v y₁ = 0 := le_antisymm hrow_le hcol_ge
  have hg_zero := eq_zero_on_Icc_of_nonneg_of_integral_eq_zero ((hs_y₂ x₀ hx₀).sub (hs_y₁ x₀ hx₀))
    (fun y hy ↦ by
      simp only [Pi.sub_apply, sub_nonneg]; apply Real.exp_le_exp.mpr
      have hvy : v y₁ ≤ v y := hy₁_min hy; dsimp only [u, v] at hsum_zero hvy; linarith)
    (by
      simp only [Pi.sub_apply]
      rw [integral_sub (integrableOn_Icc_of_continuousOn (hs_y₂ x₀ hx₀))
        (integrableOn_Icc_of_continuousOn (hs_y₁ x₀ hx₀)), h₂.2.2.1 x₀ hx₀, h₁.2.2.1 x₀ hx₀,
        sub_self])
  have hv_const : ∀ y ∈ Set.Icc (0 : ℝ) 1, β₁ y = β₂ y - u x₀ := fun y hy ↦ by
    have hexp := Real.exp_injective (sub_eq_zero.mp (hg_zero y hy)); dsimp only [u]; linarith
  refine ⟨u x₀, fun x hx ↦ ?_, hv_const⟩
  have hrow₁ := h₁.2.2.1 x hx
  have hcongr : Set.EqOn (fun y ↦ Real.exp (-C (x, y) - α₁ x - β₁ y))
      (fun y ↦ Real.exp (-(u x - u x₀)) * Real.exp (-C (x, y) - α₂ x - β₂ y))
      (Set.Icc (0 : ℝ) 1) := fun y hy ↦ by
    dsimp only; rw [← Real.exp_add, hv_const y hy]; congr 1; dsimp only [u]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul, h₂.2.2.1 x hx,
    mul_one] at hrow₁
  have hexp := Real.exp_injective (hrow₁.trans Real.exp_zero.symm)
  dsimp only [u] at hexp ⊢; linarith

/-- For continuous `C` on $[0, 1]^2$, $\alpha(x) + \beta(y)$ on $[0, 1]^2$ is uniquely determined by
`IsUnitSquareSchrodingerPotentials C α β`. -/
theorem IsUnitSquareSchrodingerPotentials.add_eq_on {C : ℝ × ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℝ → ℝ}
    (hC : ContinuousOn C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (h₁ : IsUnitSquareSchrodingerPotentials C α₁ β₁)
    (h₂ : IsUnitSquareSchrodingerPotentials C α₂ β₂)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    α₁ x + β₁ y = α₂ x + β₂ y := by
  rcases h₁.exists_shift_eq_on hC h₂ with ⟨c, hα, hβ⟩; rw [hα x hx, hβ y hy]; ring

/-- For continuous `C` on $[0, 1]^2$, `unitSquareSchrodingerDensity C α β` on $[0, 1]^2$ is
independent of the choice of Schrödinger potentials `(α, β)`. -/
theorem IsUnitSquareSchrodingerPotentials.density_eq_on {C : ℝ × ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℝ → ℝ}
    (hC : ContinuousOn C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (h₁ : IsUnitSquareSchrodingerPotentials C α₁ β₁)
    (h₂ : IsUnitSquareSchrodingerPotentials C α₂ β₂)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    unitSquareSchrodingerDensity C α₁ β₁ p = unitSquareSchrodingerDensity C α₂ β₂ p := by
  have hsum := h₁.add_eq_on hC h₂ hp.1 hp.2
  simp only [unitSquareSchrodingerDensity_apply]; congr 1; linarith

/-- For continuous `C` on $[0, 1]^2$, `palRateLambda α β` is independent of the choice of
Schrödinger potentials `(α, β)`. -/
theorem IsUnitSquareSchrodingerPotentials.palRateLambda_eq {C : ℝ × ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℝ → ℝ}
    (hC : ContinuousOn C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (h₁ : IsUnitSquareSchrodingerPotentials C α₁ β₁)
    (h₂ : IsUnitSquareSchrodingerPotentials C α₂ β₂) :
    palRateLambda α₁ β₁ = palRateLambda α₂ β₂ := by
  simp only [palRateLambda_def]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦
    setIntegral_congr_fun measurableSet_Icc fun y hy ↦ h₁.add_eq_on hC h₂ hx hy

/-- At zero cost `C = 0`, `(0, 0)` satisfies `IsUnitSquareSchrodingerPotentials 0 0 0`. -/
theorem isUnitSquareSchrodingerPotentials_zero : IsUnitSquareSchrodingerPotentials 0 0 0 := by
  rw [isUnitSquareSchrodingerPotentials_iff]
  refine ⟨continuousOn_const, continuousOn_const, ?_, ?_⟩ <;> (intro _ _; simp)

/-- At zero potentials `(0, 0)`, `palRateLambda 0 0 = 0`. -/
@[simp]
theorem palRateLambda_zero : palRateLambda 0 0 = 0 := by simp [palRateLambda_def]

/-! ### 4. Averaging & Schrödinger Integral Operators and McCullagh–Pal Fredholm Determinant -/

private lemma unitIccMeasure_eq_restrict :
    unitIccMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

private lemma unitIccMeasure_real_univ : unitIccMeasure.real Set.univ = 1 := by
  rw [unitIccMeasure_eq_restrict]; simp [Measure.real, Real.volume_Icc]

private lemma unitIccMeasure_prod_eq_restrict :
    unitIccMeasure.prod unitIccMeasure =
      volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [unitIccMeasure_eq_restrict, Measure.prod_restrict, Measure.volume_eq_prod]

/-- The constant-`1` function in $L^2([0, 1], \mathbb{C})$. -/
noncomputable def unitIccConstOne : Lp ℂ 2 unitIccMeasure := Lp.const 2 unitIccMeasure (1 : ℂ)

theorem unitIccConstOne_def : unitIccConstOne = Lp.const 2 unitIccMeasure (1 : ℂ) := by rfl

/-- The constant-`1` vector in $L^2([0, 1], \mathbb{C})$ has $L^2$ norm `1`. -/
@[simp] theorem norm_unitIccConstOne : ‖unitIccConstOne‖ = 1 := by
  rw [unitIccConstOne_def, Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top,
    unitIccMeasure_real_univ]; norm_num

/-- Complex $L^2([0, 1])$ inner product against `unitIccConstOne` computes $\int_0^1 f(y)\,dy$. -/
theorem inner_unitIccConstOne_left (f : Lp ℂ 2 unitIccMeasure) :
    ⟪unitIccConstOne, f⟫_ℂ = ∫ y, f y ∂unitIccMeasure := by
  rw [L2.inner_def]
  exact integral_congr_ae ((Lp.coeFn_const 2 unitIccMeasure (1 : ℂ)).mono fun y hy ↦ by
    dsimp only; rw [unitIccConstOne_def, hy, Function.const_apply]; simp)

/-- Self inner product of `unitIccConstOne` in $L^2([0, 1], \mathbb{C})$ equals `1`. -/
theorem inner_unitIccConstOne_self : ⟪unitIccConstOne, unitIccConstOne⟫_ℂ = 1 := by simp

/-- Rank-one averaging operator $J = \mathbf{1} \otimes \mathbf{1}$ on $L^2([0, 1], \mathbb{C})$. -/
noncomputable def palAveragingCLM : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
  rankOne ℂ unitIccConstOne unitIccConstOne

theorem palAveragingCLM_def : palAveragingCLM = rankOne ℂ unitIccConstOne unitIccConstOne := by rfl

/-- Evaluation of `palAveragingCLM` as scalar multiplication of `unitIccConstOne` by the mean of
`f` on $[0, 1]$. -/
theorem palAveragingCLM_apply (f : Lp ℂ 2 unitIccMeasure) :
    palAveragingCLM f = (∫ y, f y ∂unitIccMeasure) • unitIccConstOne := by
  rw [palAveragingCLM_def, rankOne_apply, inner_unitIccConstOne_left]

/-- `palAveragingCLM` is self-adjoint on $L^2([0, 1], \mathbb{C})$. -/
theorem isSelfAdjoint_palAveragingCLM : IsSelfAdjoint palAveragingCLM := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, palAveragingCLM_def, adjoint_rankOne]

/-- `palAveragingCLM` is idempotent ($J^2 = J$). -/
@[simp]
theorem palAveragingCLM_comp_self : palAveragingCLM.comp palAveragingCLM = palAveragingCLM := by
  rw [palAveragingCLM_def, rankOne_comp_rankOne, inner_unitIccConstOne_self, one_smul]

/-- The nuclear (trace) norm of `palAveragingCLM` equals `1`. -/
@[simp] theorem nuclearENorm_palAveragingCLM : palAveragingCLM.nuclearENorm = 1 := by
  rw [palAveragingCLM_def, ContinuousLinearMap.nuclearENorm_rankOne,
    ← ofReal_norm, norm_unitIccConstOne]; simp

/-- Complex-valued $L^2([0, 1]^2)$ kernel associated to `unitSquareSchrodingerDensity C α β`,
equal to `0` outside the $L^2$-integrable regime. -/
noncomputable def palKernelL2 (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    Lp ℂ 2 (unitIccMeasure.prod unitIccMeasure) :=
  @dite _ (MemLp (fun p : ℝ × ℝ ↦ (unitSquareSchrodingerDensity C α β p : ℂ)) 2
      (unitIccMeasure.prod unitIccMeasure)) (Classical.propDecidable _)
    (fun h ↦ h.toLp (fun p : ℝ × ℝ ↦ (unitSquareSchrodingerDensity C α β p : ℂ))) (fun _ ↦ 0)

theorem palKernelL2_def (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    palKernelL2 C α β =
      @dite _ (MemLp (fun p : ℝ × ℝ ↦ (unitSquareSchrodingerDensity C α β p : ℂ)) 2
          (unitIccMeasure.prod unitIccMeasure)) (Classical.propDecidable _)
        (fun h ↦ h.toLp (fun p : ℝ × ℝ ↦ (unitSquareSchrodingerDensity C α β p : ℂ)))
        (fun _ ↦ 0) := by rfl

/-- For continuous `C` on $[0, 1]^2$ and continuous `α, β` on $[0, 1]$, the complexified
Schrödinger density belongs to $L^2([0, 1]^2, \mathbb{C})$. -/
theorem memLp_unitSquareSchrodingerDensity {C : ℝ × ℝ → ℝ} {α β : ℝ → ℝ}
    (hC : ContinuousOn C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hα : ContinuousOn α (Set.Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Set.Icc (0 : ℝ) 1)) :
    MemLp (fun p : ℝ × ℝ ↦ (unitSquareSchrodingerDensity C α β p : ℂ)) 2
      (unitIccMeasure.prod unitIccMeasure) := by
  rw [unitIccMeasure_prod_eq_restrict]
  exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_density hC hα hβ))
    |>.memLp_restrict_of_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      (measurableSet_Icc.prod measurableSet_Icc) Set.Subset.rfl 2

/-- Almost-everywhere evaluation of `palKernelL2 C α β` when square-integrable on $[0, 1]^2$. -/
theorem coeFn_palKernelL2_of_memLp {C : ℝ × ℝ → ℝ} {α β : ℝ → ℝ}
    (h : MemLp (fun p : ℝ × ℝ ↦ (unitSquareSchrodingerDensity C α β p : ℂ)) 2
      (unitIccMeasure.prod unitIccMeasure)) :
    palKernelL2 C α β =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun p : ℝ × ℝ ↦ (unitSquareSchrodingerDensity C α β p : ℂ) := by
  rw [palKernelL2_def]; split_ifs; exact h.coeFn_toLp

/-- At zero cost and zero potentials, `palKernelL2 0 0 0` is the constant-`1` kernel. -/
@[simp] theorem palKernelL2_zero :
    palKernelL2 0 0 0 = Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℂ) := by
  have hm := memLp_unitSquareSchrodingerDensity (C := 0) (α := 0) (β := 0)
    continuousOn_const continuousOn_const continuousOn_const
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_palKernelL2_of_memLp hm,
    Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℂ)] with p hp₁ hp₂
  rw [hp₁, hp₂]; simp

/-- Hilbert–Schmidt Schrödinger integral operator $(T f)(x) = \int_0^1 \rho(x, y) f(y)\,dy$ on
$L^2([0, 1], \mathbb{C})$. -/
noncomputable def palIntegralCLM (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
  hilbertSchmidtIntegralCLM (palKernelL2 C α β)

theorem palIntegralCLM_def (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    palIntegralCLM C α β = hilbertSchmidtIntegralCLM (palKernelL2 C α β) := by rfl

/-- `palIntegralCLM C α β` is a Hilbert–Schmidt operator on $L^2([0, 1], \mathbb{C})$. -/
theorem isHilbertSchmidt_palIntegralCLM (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    (palIntegralCLM C α β).IsHilbertSchmidt := by
  rw [palIntegralCLM_def]
  exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _

/-- The Hilbert-space adjoint of `palIntegralCLM C α β` is Hilbert–Schmidt on
$L^2([0, 1], \mathbb{C})$. -/
theorem isHilbertSchmidt_adjoint_palIntegralCLM (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    (ContinuousLinearMap.adjoint (palIntegralCLM C α β)).IsHilbertSchmidt := by
  rw [palIntegralCLM_def, adjoint_hilbertSchmidtIntegralCLM]
  exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _

/-- For every `C, α, β`, $J - T^* T$ has strictly finite nuclear (trace) norm on
$L^2([0, 1], \mathbb{C})$. -/
theorem nuclearENorm_palAveragingCLM_sub_adjoint_comp_lt_top (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    (palAveragingCLM -
      (ContinuousLinearMap.adjoint (palIntegralCLM C α β)).comp
        (palIntegralCLM C α β)).nuclearENorm < ∞ := by
  have hcomp := (isHilbertSchmidt_adjoint_palIntegralCLM C α β).nuclearENorm_comp_lt_top
    (isHilbertSchmidt_palIntegralCLM C α β)
  rw [sub_eq_add_neg]
  refine lt_of_le_of_lt (ContinuousLinearMap.nuclearENorm_add_le _ _) ?_
  rw [ContinuousLinearMap.nuclearENorm_neg, nuclearENorm_palAveragingCLM]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hcomp⟩

/-- The operator $J - T^* T$ on $L^2([0, 1], \mathbb{C})$ is self-adjoint. -/
theorem isSelfAdjoint_palAveragingCLM_sub_adjoint_comp (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    IsSelfAdjoint (palAveragingCLM -
      (ContinuousLinearMap.adjoint (palIntegralCLM C α β)).comp (palIntegralCLM C α β)) := by
  refine isSelfAdjoint_palAveragingCLM.sub ?_
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- McCullagh–Pal trace-class Fredholm determinant functional
$\mathcal{D}[C] = \mathrm{Re}\,\det_{\mathrm{F}}(I + J - T^* T)$ on $L^2([0, 1], \mathbb{C})$. -/
noncomputable def palFredholmDet (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) : ℝ :=
  ((palAveragingCLM -
    (ContinuousLinearMap.adjoint (palIntegralCLM C α β)).comp
      (palIntegralCLM C α β)).fredholmDet).re

theorem palFredholmDet_def (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    palFredholmDet C α β = ((palAveragingCLM -
      (ContinuousLinearMap.adjoint (palIntegralCLM C α β)).comp
        (palIntegralCLM C α β)).fredholmDet).re := by rfl

/-- Because $J - T^* T$ is self-adjoint, $\det_{\mathrm{F}}(I + J - T^* T)$ has zero imaginary part
and equals `(palFredholmDet C α β : ℂ)`. -/
theorem ofReal_palFredholmDet (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) :
    (palFredholmDet C α β : ℂ) = (palAveragingCLM -
      (ContinuousLinearMap.adjoint (palIntegralCLM C α β)).comp
        (palIntegralCLM C α β)).fredholmDet := by
  have him := ContinuousLinearMap.im_fredholmDet_of_isSelfAdjoint
    (isSelfAdjoint_palAveragingCLM_sub_adjoint_comp C α β)
  exact Complex.ext (by simp [palFredholmDet_def]) (by simp [him])

/-- Shifting `(α, β)` to `(α + c, β - c)` leaves `palFredholmDet` unchanged. -/
@[simp] theorem palFredholmDet_shift (C : ℝ × ℝ → ℝ) (α β : ℝ → ℝ) (c : ℝ) :
    palFredholmDet C (fun x ↦ α x + c) (fun y ↦ β y - c) = palFredholmDet C α β := by
  have hk : palKernelL2 C (fun x ↦ α x + c) (fun y ↦ β y - c) = palKernelL2 C α β := by
    rw [palKernelL2_def, palKernelL2_def]
    exact congrArg (fun ρ : ℝ × ℝ → ℝ ↦
      @dite _ (MemLp (fun p : ℝ × ℝ ↦ (ρ p : ℂ)) 2 (unitIccMeasure.prod unitIccMeasure))
        (Classical.propDecidable _)
        (fun h ↦ h.toLp (fun p : ℝ × ℝ ↦ (ρ p : ℂ))) (fun _ ↦ 0))
      (unitSquareSchrodingerDensity_shift C α β c)
  simp only [palFredholmDet_def, palIntegralCLM_def, hk]

/-- For any continuous cost `C` on $[0, 1]^2$, `palFredholmDet C α β` is independent of the choice
of Schrödinger bridge potentials `(α, β)`. -/
theorem IsUnitSquareSchrodingerPotentials.palFredholmDet_eq {C : ℝ × ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℝ → ℝ}
    (hC : ContinuousOn C (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (h₁ : IsUnitSquareSchrodingerPotentials C α₁ β₁)
    (h₂ : IsUnitSquareSchrodingerPotentials C α₂ β₂) :
    palFredholmDet C α₁ β₁ = palFredholmDet C α₂ β₂ := by
  suffices hk : palKernelL2 C α₁ β₁ = palKernelL2 C α₂ β₂ by
    simp only [palFredholmDet_def, palIntegralCLM_def, hk]
  have h₁' := (isUnitSquareSchrodingerPotentials_iff C α₁ β₁).mp h₁
  have h₂' := (isUnitSquareSchrodingerPotentials_iff C α₂ β₂).mp h₂
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_palKernelL2_of_memLp (memLp_unitSquareSchrodingerDensity hC h₁'.1 h₁'.2.1),
    coeFn_palKernelL2_of_memLp (memLp_unitSquareSchrodingerDensity hC h₂'.1 h₂'.2.1),
    unitIccMeasure_prod_eq_restrict ▸
      ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp₁ hp₂ hp_mem
  rw [hp₁, hp₂, h₁.density_eq_on hC h₂ hp_mem]

/-- At zero cost and zero potentials, `palIntegralCLM 0 0 0` equals `palAveragingCLM`. -/
@[simp] theorem palIntegralCLM_zero : palIntegralCLM 0 0 0 = palAveragingCLM := by
  ext f : 1
  rw [palIntegralCLM_def, palKernelL2_zero, hilbertSchmidtIntegralCLM_eq_iff, palAveragingCLM_apply]
  filter_upwards [Measure.ae_ae_of_ae_prod
      (Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℂ)),
    Lp.coeFn_smul (∫ y, f y ∂unitIccMeasure) unitIccConstOne,
    Lp.coeFn_const 2 unitIccMeasure (1 : ℂ)] with x hx₁ hx₂ hx₃
  rw [hx₂, Pi.smul_apply, unitIccConstOne_def, hx₃, Function.const_apply, smul_eq_mul, mul_one]
  exact integral_congr_ae (hx₁.mono fun y hy ↦ by
    dsimp only; rw [hy, Function.const_apply, one_mul])

/-- At zero cost and zero potentials, `palFredholmDet 0 0 0 = 1`. -/
@[simp] theorem palFredholmDet_zero : palFredholmDet 0 0 0 = 1 := by
  have hadj : ContinuousLinearMap.adjoint palAveragingCLM = palAveragingCLM := by
    rw [← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_palAveragingCLM.star_eq]
  rw [palFredholmDet_def, palIntegralCLM_zero, hadj, palAveragingCLM_comp_self, sub_self,
    ContinuousLinearMap.fredholmDet_zero, Complex.one_re]

/-! ### 5. Soumik Pal's Permanent Conjecture and Asymptotic Consequences -/

/-- Soumik Pal's permanent asymptotic formula specialized to an individual cost function `C`. -/
def PalPermanentConjectureFor (C : ℝ × ℝ → ℝ) : Prop :=
  ∀ (α β : ℝ → ℝ), IsUnitSquareSchrodingerPotentials C α β → 0 < palFredholmDet C α β ∧
    Filter.Tendsto (fun n : ℕ ↦ ((palSampleMatrix C n).permanent / (n.factorial : ℝ)) /
      (Real.exp ((n : ℝ) * palRateLambda α β) / √(palFredholmDet C α β))) Filter.atTop (nhds 1)

theorem palPermanentConjectureFor_def (C : ℝ × ℝ → ℝ) :
    PalPermanentConjectureFor C = (∀ (α β : ℝ → ℝ), IsUnitSquareSchrodingerPotentials C α β →
      0 < palFredholmDet C α β ∧ Filter.Tendsto (fun n : ℕ ↦
        ((palSampleMatrix C n).permanent / (n.factorial : ℝ)) /
          (Real.exp ((n : ℝ) * palRateLambda α β) / √(palFredholmDet C α β)))
        Filter.atTop (nhds 1)) := by rfl

@[simp, grind =] theorem palPermanentConjectureFor_iff (C : ℝ × ℝ → ℝ) :
    PalPermanentConjectureFor C ↔ ∀ (α β : ℝ → ℝ), IsUnitSquareSchrodingerPotentials C α β →
      0 < palFredholmDet C α β ∧ Filter.Tendsto (fun n : ℕ ↦
        ((palSampleMatrix C n).permanent / (n.factorial : ℝ)) /
          (Real.exp ((n : ℝ) * palRateLambda α β) / √(palFredholmDet C α β)))
        Filter.atTop (nhds 1) := by rfl

/-- **Soumik Pal's Permanent Conjecture (2024).** For every admissible $C^2$ symmetric
diagonal-vanishing reflection-invariant cost `C : ℝ × ℝ → ℝ` on $[0, 1]^2$ and every pair `(α, β)`
of continuous uniform-marginal Schrödinger bridge potentials on $[0, 1]$, `palFredholmDet C α β`
is strictly positive and $(\mathrm{perm}(A^{(n)}) / n!) / (\exp(n \Lambda[C]) /
\sqrt{\mathcal{D}[C]}) \to 1$ as $n \to \infty$. -/
def PalPermanentConjecture : Prop :=
  ∀ (C : ℝ × ℝ → ℝ), IsPalAdmissibleCost C → ∀ (α β : ℝ → ℝ),
    IsUnitSquareSchrodingerPotentials C α β → 0 < palFredholmDet C α β ∧
      Filter.Tendsto (fun n : ℕ ↦ ((palSampleMatrix C n).permanent / (n.factorial : ℝ)) /
        (Real.exp ((n : ℝ) * palRateLambda α β) / √(palFredholmDet C α β))) Filter.atTop (nhds 1)

theorem palPermanentConjecture_def :
    PalPermanentConjecture = (∀ (C : ℝ × ℝ → ℝ), IsPalAdmissibleCost C → ∀ (α β : ℝ → ℝ),
      IsUnitSquareSchrodingerPotentials C α β → 0 < palFredholmDet C α β ∧
        Filter.Tendsto (fun n : ℕ ↦ ((palSampleMatrix C n).permanent / (n.factorial : ℝ)) /
          (Real.exp ((n : ℝ) * palRateLambda α β) / √(palFredholmDet C α β)))
          Filter.atTop (nhds 1)) := by rfl

@[simp, grind =] theorem palPermanentConjecture_iff :
    PalPermanentConjecture ↔ ∀ (C : ℝ × ℝ → ℝ), IsPalAdmissibleCost C → ∀ (α β : ℝ → ℝ),
      IsUnitSquareSchrodingerPotentials C α β → 0 < palFredholmDet C α β ∧
        Filter.Tendsto (fun n : ℕ ↦ ((palSampleMatrix C n).permanent / (n.factorial : ℝ)) /
          (Real.exp ((n : ℝ) * palRateLambda α β) / √(palFredholmDet C α β)))
          Filter.atTop (nhds 1) := by rfl

theorem palPermanentConjecture_iff_forall_for :
    PalPermanentConjecture ↔
      ∀ C : ℝ × ℝ → ℝ, IsPalAdmissibleCost C → PalPermanentConjectureFor C := by rfl

/-- Unconditional verification at `C = 0, α = 0, β = 0`: `0 < palFredholmDet 0 0 0` and the
asymptotic ratio equals `1` for every `n : ℕ`. -/
theorem tendsto_palSampleMatrix_zero_asymptotics :
    0 < palFredholmDet 0 0 0 ∧ Filter.Tendsto (fun n : ℕ ↦
      ((palSampleMatrix 0 n).permanent / (n.factorial : ℝ)) /
        (Real.exp ((n : ℝ) * palRateLambda 0 0) / √(palFredholmDet 0 0 0)))
      Filter.atTop (nhds 1) := by
  refine ⟨by simp, tendsto_const_nhds.congr fun n ↦ ?_⟩
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [permanent_palSampleMatrix_zero, div_self hfac]; simp

/-- **Unconditional zero-cost case of Pal's conjecture.** `PalPermanentConjectureFor 0` holds
unconditionally for every Schrödinger bridge potential pair `(α, β)`. -/
theorem palPermanentConjectureFor_zero : PalPermanentConjectureFor 0 := by
  rw [palPermanentConjectureFor_iff]; intro α β hαβ
  have hrate : palRateLambda α β = palRateLambda 0 0 :=
    hαβ.palRateLambda_eq continuousOn_const isUnitSquareSchrodingerPotentials_zero
  have hdet : palFredholmDet 0 α β = palFredholmDet 0 0 0 :=
    hαβ.palFredholmDet_eq continuousOn_const isUnitSquareSchrodingerPotentials_zero
  rw [hrate, hdet]; exact tendsto_palSampleMatrix_zero_asymptotics

private noncomputable def offDiagRationalGridCost (p : ℝ × ℝ) : ℝ :=
  @ite ℝ ((∃ q₁ : ℚ, (q₁ : ℝ) = p.1) ∧ (∃ q₂ : ℚ, (q₂ : ℝ) = p.2) ∧ p.1 ≠ p.2)
    (Classical.propDecidable _) 1 0

private lemma offDiagRationalGridCost_eq_zero {p : ℝ × ℝ}
    (h : ¬ ((∃ q₁ : ℚ, (q₁ : ℝ) = p.1) ∧ (∃ q₂ : ℚ, (q₂ : ℝ) = p.2) ∧ p.1 ≠ p.2)) :
    offDiagRationalGridCost p = 0 := by dsimp only [offDiagRationalGridCost]; split_ifs; rfl

private lemma offDiagRationalGridCost_eq_one {p : ℝ × ℝ}
    (h : (∃ q₁ : ℚ, (q₁ : ℝ) = p.1) ∧ (∃ q₂ : ℚ, (q₂ : ℝ) = p.2) ∧ p.1 ≠ p.2) :
    offDiagRationalGridCost p = 1 := by dsimp only [offDiagRationalGridCost]; split_ifs; rfl

private lemma offDiagRationalGridCost_symm (x y : ℝ) :
    offDiagRationalGridCost (x, y) = offDiagRationalGridCost (y, x) := by
  dsimp only [offDiagRationalGridCost]; split_ifs with h1 h2 h2
  · rfl
  · exact (h2 ⟨h1.2.1, h1.1, h1.2.2.symm⟩).elim
  · exact (h1 ⟨h2.2.1, h2.1, h2.2.2.symm⟩).elim
  · rfl

private lemma ae_offDiagRationalGridCost_slice_right (x : ℝ) :
    (fun y : ℝ ↦ offDiagRationalGridCost (x, y)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
  have hnull_r : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ _).trans_eq ((Set.countable_range _).measure_zero volume))
  filter_upwards [compl_mem_ae_iff.mpr hnull_r] with y hy
  exact offDiagRationalGridCost_eq_zero fun h ↦ hy h.2.1

private lemma isUnitSquareSchrodingerPotentials_offDiagRationalGridCost :
    IsUnitSquareSchrodingerPotentials offDiagRationalGridCost 0 0 := by
  rw [isUnitSquareSchrodingerPotentials_iff]
  refine ⟨continuousOn_const, continuousOn_const, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
  · have hae : (fun y ↦ Real.exp (-offDiagRationalGridCost (x, y) - (0 : ℝ → ℝ) x -
        (0 : ℝ → ℝ) y)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) :=
      (ae_offDiagRationalGridCost_slice_right x).mono fun y hy ↦ by
        have hy0 : offDiagRationalGridCost (x, y) = 0 := hy; simp [hy0]
    rw [integral_congr_ae hae]; simp
  · have hae : (fun x ↦ Real.exp (-offDiagRationalGridCost (x, y) - (0 : ℝ → ℝ) x -
        (0 : ℝ → ℝ) y)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) :=
      (ae_offDiagRationalGridCost_slice_right y).mono fun x hx ↦ by
        have hx0 : offDiagRationalGridCost (x, y) = 0 := (offDiagRationalGridCost_symm x y).trans hx
        simp [hx0]
    rw [integral_congr_ae hae]; simp

/-- **Sharpness of the $C^2$ regularity hypothesis in `PalPermanentConjecture`.** There exists a
cost `C : ℝ × ℝ → ℝ` satisfying symmetry, diagonal vanishing, and joint reflection invariance on
$[0, 1]^2$, admitting continuous Schrödinger potentials `(0, 0)` with `palFredholmDet C 0 0 = 1`,
for which dropping `ContDiffOn ℝ 2` causes `PalPermanentConjectureFor C` to fail. -/
theorem exists_not_palPermanentConjectureFor_of_drop_contDiffOn :
    ∃ C : ℝ × ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, C (x, y) = C (y, x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, C (x, x) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, C (1 - x, 1 - y) = C (x, y)) ∧
      IsUnitSquareSchrodingerPotentials C 0 0 ∧ ¬ PalPermanentConjectureFor C := by
  refine ⟨offDiagRationalGridCost, fun x _ y _ ↦ offDiagRationalGridCost_symm x y,
    fun x _ ↦ offDiagRationalGridCost_eq_zero fun h ↦ h.2.2 rfl,
    fun x _ y _ ↦ ?_, isUnitSquareSchrodingerPotentials_offDiagRationalGridCost, fun hconj ↦ ?_⟩
  · dsimp only [offDiagRationalGridCost]
    have hrat : ∀ z : ℝ, (∃ q : ℚ, (q : ℝ) = 1 - z) ↔ ∃ q : ℚ, (q : ℝ) = z := fun z ↦
      ⟨fun ⟨q, hq⟩ ↦ ⟨1 - q, by push_cast; linarith⟩, fun ⟨q, hq⟩ ↦ ⟨1 - q, by push_cast; linarith⟩⟩
    have hne : (1 - x ≠ 1 - y) ↔ x ≠ y := sub_right_injective.ne_iff
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 ⟨(hrat x).mp h1.1, (hrat y).mp h1.2.1, hne.mp h1.2.2⟩).elim
    · exact (h1 ⟨(hrat x).mpr h2.1, (hrat y).mpr h2.2.1, hne.mpr h2.2.2⟩).elim
    · rfl
  · have h0 := (palPermanentConjectureFor_iff _).mp hconj 0 0
      isUnitSquareSchrodingerPotentials_offDiagRationalGridCost
    have hdet : palFredholmDet offDiagRationalGridCost 0 0 = 1 := by
      suffices hk : palKernelL2 offDiagRationalGridCost 0 0 = palKernelL2 0 0 0 by
        rw [palFredholmDet_def, palIntegralCLM_def, hk, ← palIntegralCLM_def,
          ← palFredholmDet_def, palFredholmDet_zero]
      have hnull_y : unitIccMeasure (Set.range ((↑) : ℚ → ℝ)) = 0 := by
        rw [unitIccMeasure_eq_restrict]
        exact nonpos_iff_eq_zero.mp
          ((Measure.restrict_apply_le _ _).trans_eq ((Set.countable_range _).measure_zero volume))
      have hnull2 : (unitIccMeasure.prod unitIccMeasure)
          (Set.univ ×ˢ Set.range ((↑) : ℚ → ℝ)) = 0 := by rw [Measure.prod_prod, hnull_y, mul_zero]
      have hae_prod : (fun p : ℝ × ℝ ↦
          (unitSquareSchrodingerDensity offDiagRationalGridCost 0 0 p : ℂ)) =ᵐ[
          unitIccMeasure.prod unitIccMeasure] fun _ ↦ (1 : ℂ) := by
        filter_upwards [compl_mem_ae_iff.mpr hnull2] with p hp
        simp [unitSquareSchrodingerDensity_apply,
          offDiagRationalGridCost_eq_zero fun hc ↦ hp ⟨trivial, hc.2.1⟩]
      have hm := (memLp_const (p := 2) (μ := unitIccMeasure.prod unitIccMeasure)
        (1 : ℂ)).ae_eq hae_prod.symm
      rw [palKernelL2_zero]; apply Lp.ext_iff.mpr
      exact (coeFn_palKernelL2_of_memLp hm).trans
        (hae_prod.trans (Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℂ)).symm)
    have htend := h0.2; rw [palRateLambda_zero, hdet] at htend
    simp only [mul_zero, Real.exp_zero, Real.sqrt_one, div_one] at htend
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (palSampleMatrix offDiagRationalGridCost n).permanent / (n.factorial : ℝ) ≤ 5 / 6 := by
      filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hprod_le_one : ∀ (s : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
          (∏ i ∈ s, palSampleMatrix offDiagRationalGridCost n (σ i) i) ≤ 1 := fun s σ ↦ by
        simp_rw [palSampleMatrix_apply, ← Real.exp_sum, Real.exp_le_one_iff]
        refine Finset.sum_nonpos fun i _ ↦ ?_; dsimp only [offDiagRationalGridCost]
        split_ifs <;> norm_num
      have hterm_le : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
          (∏ i : Fin n, palSampleMatrix offDiagRationalGridCost n (σ i) i) ≤ Real.exp (-1) := by
        intro σ hσ
        have hex : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
          by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
        rcases hex with ⟨i₀, hi₀⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀_val : palSampleMatrix offDiagRationalGridCost n (σ i₀) i₀ = Real.exp (-1) := by
          rw [palSampleMatrix_apply]
          have hq1 : ∃ q₁ : ℚ, (q₁ : ℝ) = (((σ i₀ : ℕ) + 1 : ℝ) / (n : ℝ)) :=
            ⟨((σ i₀ : ℕ) + 1 : ℚ) / (n : ℚ), by push_cast; rfl⟩
          have hq2 : ∃ q₂ : ℚ, (q₂ : ℝ) = (((i₀ : ℕ) + 1 : ℝ) / (n : ℝ)) :=
            ⟨((i₀ : ℕ) + 1 : ℚ) / (n : ℚ), by push_cast; rfl⟩
          have hne_ij : (((σ i₀ : ℕ) + 1 : ℝ) / (n : ℝ)) ≠ (((i₀ : ℕ) + 1 : ℝ) / (n : ℝ)) := by
            intro heq
            have h2 : ((σ i₀ : ℕ) : ℝ) = ((i₀ : ℕ) : ℝ) := by linarith [(div_left_inj₀ hn0).mp heq]
            exact hi₀ (Fin.ext (Nat.cast_injective h2))
          rw [offDiagRationalGridCost_eq_one ⟨hq1, hq2, hne_ij⟩]
        rw [hi₀_val]; exact mul_le_of_le_one_right (Real.exp_pos _).le (hprod_le_one _ σ)
      have hperm_le : (palSampleMatrix offDiagRationalGridCost n).permanent ≤
          1 + ((n.factorial : ℝ) - 1) * Real.exp (-1) := by
        rw [permanent_eq_sum_perm,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
        have hid := hprod_le_one Finset.univ 1
        have hsum := Finset.sum_le_sum (s := Finset.univ.erase (1 : Equiv.Perm (Fin n)))
          (g := fun _ ↦ Real.exp (-1)) fun σ hσ ↦ hterm_le σ (Finset.ne_of_mem_erase hσ)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (Nat.factorial_pos n), Nat.cast_one] at hsum; linarith
      have hfac_ge : (6 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hn
      have hexp_le : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]; gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n.factorial : ℝ))]
      linarith [mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ (n.factorial : ℝ) - 1 by linarith)]
    have hlim_le : (1 : ℝ) ≤ 5 / 6 := le_of_tendsto htend hev; norm_num at hlim_le

/-- **Second-order logarithmic asymptotic corollary.** Under `PalPermanentConjecture`, for any
admissible cost `C` and Schrödinger potentials `(α, β)`,
$\log(\mathrm{perm}(A^{(n)}) / n!) - n \Lambda[C] \to -\frac{1}{2} \log \mathcal{D}[C]$. -/
theorem PalPermanentConjecture.tendsto_log_sub_mul_rate
    (hPal : PalPermanentConjecture) {C : ℝ × ℝ → ℝ} (hC : IsPalAdmissibleCost C)
    {α β : ℝ → ℝ} (hαβ : IsUnitSquareSchrodingerPotentials C α β) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((palSampleMatrix C n).permanent / (n.factorial : ℝ)) -
        (n : ℝ) * palRateLambda α β)
      Filter.atTop (nhds (-(Real.log (palFredholmDet C α β) / 2))) := by
  rcases (palPermanentConjecture_iff.mp hPal) C hC α β hαβ with ⟨hD_pos, htend⟩
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp htend; rw [Real.log_one] at hlog
  have hshift := hlog.sub_const (Real.log (palFredholmDet C α β) / 2); rw [zero_sub] at hshift
  refine hshift.congr fun n ↦ ?_
  have hnum_pos : 0 < (palSampleMatrix C n).permanent / (n.factorial : ℝ) :=
    div_pos (permanent_palSampleMatrix_pos C n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hsqrt_pos : 0 < √(palFredholmDet C α β) := Real.sqrt_pos.mpr hD_pos
  have hden_pos : 0 < Real.exp ((n : ℝ) * palRateLambda α β) / √(palFredholmDet C α β) :=
    div_pos (Real.exp_pos _) hsqrt_pos
  change Real.log (((palSampleMatrix C n).permanent / (n.factorial : ℝ)) /
      (Real.exp ((n : ℝ) * palRateLambda α β) / √(palFredholmDet C α β))) -
      Real.log (palFredholmDet C α β) / 2 = _
  rw [Real.log_div hnum_pos.ne' hden_pos.ne',
    Real.log_div (Real.exp_pos _).ne' hsqrt_pos.ne', Real.log_exp, Real.log_sqrt hD_pos.le]; ring

/-- **Conditional recovery of Sumit Mukherjee's large-deviation rate limit.** Assuming
`PalPermanentConjecture`, $\frac{1}{n} \log(\mathrm{perm}(A^{(n)}) / n!) \to \Lambda[C]$. -/
theorem PalPermanentConjecture.tendsto_log_div_n
    (hPal : PalPermanentConjecture) {C : ℝ × ℝ → ℝ} (hC : IsPalAdmissibleCost C)
    {α β : ℝ → ℝ} (hαβ : IsUnitSquareSchrodingerPotentials C α β) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((palSampleMatrix C n).permanent / (n.factorial : ℝ)) / (n : ℝ))
      Filter.atTop (nhds (palRateLambda α β)) := by
  have hdiv := (hPal.tendsto_log_sub_mul_rate hC hαβ).div_atTop tendsto_natCast_atTop_atTop
  have hadd := hdiv.add (tendsto_const_nhds (x := palRateLambda α β)); rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]; ring

end Matrix
