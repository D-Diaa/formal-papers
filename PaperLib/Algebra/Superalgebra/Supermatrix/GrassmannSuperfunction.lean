module

public import PaperLib.Algebra.Superalgebra.Supermatrix.BerezinIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Schwartz Grassmann Superfunctions, Berezin-Lebesgue Integration, and Nilpotent Taylor Shifts

Schwartz-class Grassmann-valued superfunctions `SchwartzSuperfunction E K` on a real normed
space `E` taking values in `ComplexGrassmannAlgebra K`, Berezin-Lebesgue integration and
integration by parts, and multivariable nilpotent Grassmann Taylor shifts under standard Lean
axioms.

## Main declarations

- `PaperLib.Superalgebra.SchwartzSuperfunction`: Schwartz-class `ComplexGrassmannAlgebra K`-valued
  superfunctions with coordinate coefficients in `𝓢(E, ℂ)`, point evaluation `eval`, products,
  directional derivatives `lineDerivOp`, Grassmann contractions `contractLeft`, and parity
  predicates `IsEven` and `IsOdd`.
- `PaperLib.Superalgebra.berezinLebesgueIntegral`: combined Berezin-Lebesgue integral on
  `E × Λ_{2K}`, translation invariance, bosonic integration by parts, and Grassmann integration by
  parts.
- `PaperLib.Superalgebra.prod_soul_eq_zero_of_length_gt`,
  `PaperLib.Superalgebra.prod_fin_soul_eq_zero_of_gt`,
  `PaperLib.Superalgebra.schwartzTaylorShift`,
  `PaperLib.Superalgebra.berezinLebesgueIntegral_schwartzTaylorShift_eq`: multivariable nilpotent
  Grassmann Taylor expansion and invariance of the Berezin-Lebesgue integral under soul shifts.
-/

public section

open scoped ExteriorAlgebra LineDeriv SchwartzMap
open MeasureTheory Filter Topology
open Superalgebra

namespace PaperLib.Superalgebra

/-! ### 1. Schwartz Grassmann superfunctions and algebraic/differential operations -/

/-- A Schwartz-class Grassmann superfunction on `E` with values in `ComplexGrassmannAlgebra K`,
represented by its coordinate Schwartz functions `coeff S : 𝓢(E, ℂ)` in the canonical
exterior basis `(grassmannBasis K).ExteriorAlgebra`. -/
@[ext]
structure SchwartzSuperfunction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ) where
  /-- Coordinate Schwartz coefficient functions in the canonical Grassmann basis. -/
  coeff : Finset (Fin (2 * K)) → 𝓢(E, ℂ)

section SchwartzSuperfunctionAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}

namespace SchwartzSuperfunction

noncomputable instance : Zero (SchwartzSuperfunction E K) := ⟨⟨0⟩⟩

noncomputable instance : Inhabited (SchwartzSuperfunction E K) := ⟨0⟩

noncomputable instance : Add (SchwartzSuperfunction E K) :=
  ⟨fun F G ↦ ⟨fun S ↦ F.coeff S + G.coeff S⟩⟩

noncomputable instance : Neg (SchwartzSuperfunction E K) := ⟨fun F ↦ ⟨fun S ↦ -F.coeff S⟩⟩

noncomputable instance : Sub (SchwartzSuperfunction E K) :=
  ⟨fun F G ↦ ⟨fun S ↦ F.coeff S - G.coeff S⟩⟩

noncomputable instance : SMul ℕ (SchwartzSuperfunction E K) :=
  ⟨fun n F ↦ ⟨fun S ↦ n • F.coeff S⟩⟩

noncomputable instance : SMul ℤ (SchwartzSuperfunction E K) :=
  ⟨fun z F ↦ ⟨fun S ↦ z • F.coeff S⟩⟩

noncomputable instance : SMul ℂ (SchwartzSuperfunction E K) :=
  ⟨fun c F ↦ ⟨fun S ↦ c • F.coeff S⟩⟩

@[simp] theorem zero_coeff (S : Finset (Fin (2 * K))) :
    (0 : SchwartzSuperfunction E K).coeff S = 0 := rfl

@[simp] theorem add_coeff (F G : SchwartzSuperfunction E K) (S : Finset (Fin (2 * K))) :
    (F + G).coeff S = F.coeff S + G.coeff S := rfl

@[simp] theorem neg_coeff (F : SchwartzSuperfunction E K) (S : Finset (Fin (2 * K))) :
    (-F).coeff S = -F.coeff S := rfl

@[simp] theorem sub_coeff (F G : SchwartzSuperfunction E K) (S : Finset (Fin (2 * K))) :
    (F - G).coeff S = F.coeff S - G.coeff S := rfl

@[simp] theorem smul_coeff (c : ℂ) (F : SchwartzSuperfunction E K) (S : Finset (Fin (2 * K))) :
    (c • F).coeff S = c • F.coeff S := rfl

noncomputable instance : AddCommGroup (SchwartzSuperfunction E K) where
  add_assoc _ _ _ := by ext S : 2; exact add_assoc _ _ _
  zero_add _ := by ext S : 2; exact zero_add _
  add_zero _ := by ext S : 2; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext S : 2; exact zero_nsmul _
  nsmul_succ n _ := by ext S : 2; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext S : 2; exact sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext S : 2; exact zero_zsmul _
  zsmul_succ' n _ := by ext S : 2; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext S : 2; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext S : 2; exact neg_add_cancel _
  add_comm _ _ := by ext S : 2; exact add_comm _ _

noncomputable instance : Module ℂ (SchwartzSuperfunction E K) where
  one_smul _ := by ext S : 2; exact one_smul _ _
  mul_smul _ _ _ := by ext S : 2; exact mul_smul _ _ _
  smul_zero _ := by ext : 2; exact smul_zero _
  smul_add _ _ _ := by ext S : 2; exact smul_add _ _ _
  add_smul _ _ _ := by ext S : 2; exact add_smul _ _ _
  zero_smul _ := by ext S : 2; exact zero_smul _ _

@[simp]
theorem sum_coeff {ι : Type*} (s : Finset ι) (F : ι → SchwartzSuperfunction E K)
    (S : Finset (Fin (2 * K))) :
    (∑ i ∈ s, F i).coeff S = ∑ i ∈ s, (F i).coeff S := by
  classical induction s using Finset.induction_on <;> simp [*]

/-- Pointwise evaluation of a `SchwartzSuperfunction E K` at `x : E` in
`ComplexGrassmannAlgebra K`. -/
noncomputable def eval (F : SchwartzSuperfunction E K) (x : E) : ComplexGrassmannAlgebra K :=
  ∑ S : Finset (Fin (2 * K)), (F.coeff S x) • (grassmannBasis K).ExteriorAlgebra S

/-- Definitional unfolding of `SchwartzSuperfunction.eval`. -/
theorem eval_def (F : SchwartzSuperfunction E K) (x : E) :
    F.eval x = ∑ S : Finset (Fin (2 * K)),
      (F.coeff S x) • (grassmannBasis K).ExteriorAlgebra S := by rw [eval]

@[simp]
theorem repr_eval (F : SchwartzSuperfunction E K) (x : E) (S : Finset (Fin (2 * K))) :
    (grassmannBasis K).ExteriorAlgebra.repr (F.eval x) S = F.coeff S x := by
  classical
  rw [eval_def, ← Module.Basis.coord_apply, map_sum, Finset.sum_eq_single S]
  · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro T _ hTS; rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hTS.symm, smul_zero]
  · intro hS; exact absurd (Finset.mem_univ S) hS

/-- Pointwise evaluation `SchwartzSuperfunction.eval` is injective. -/
theorem eval_injective : Function.Injective (eval (E := E) (K := K)) := fun F G hFG ↦ by
  ext S x
  simpa using congrArg (fun ω ↦ (grassmannBasis K).ExteriorAlgebra.repr ω S) (congrFun hFG x)

/-- Extensionality by pointwise evaluation in `ComplexGrassmannAlgebra K`. -/
theorem ext_eval {F G : SchwartzSuperfunction E K} (h : ∀ x : E, F.eval x = G.eval x) :
    F = G := eval_injective (funext h)

@[simp] theorem eval_zero (x : E) : (0 : SchwartzSuperfunction E K).eval x = 0 := by simp [eval_def]

@[simp] theorem eval_add (F G : SchwartzSuperfunction E K) (x : E) :
    (F + G).eval x = F.eval x + G.eval x := by simp [eval_def, add_smul, Finset.sum_add_distrib]

@[simp] theorem eval_neg (F : SchwartzSuperfunction E K) (x : E) :
    (-F).eval x = -F.eval x := by simp [eval_def]

@[simp] theorem eval_sub (F G : SchwartzSuperfunction E K) (x : E) :
    (F - G).eval x = F.eval x - G.eval x := by simp [eval_def, sub_smul, Finset.sum_sub_distrib]

@[simp] theorem eval_smul (c : ℂ) (F : SchwartzSuperfunction E K) (x : E) :
    (c • F).eval x = c • F.eval x := by simp [eval_def, mul_smul, Finset.smul_sum]

@[simp]
theorem eval_sum {ι : Type*} (s : Finset ι) (F : ι → SchwartzSuperfunction E K) (x : E) :
    (∑ i ∈ s, F i).eval x = ∑ i ∈ s, (F i).eval x := by
  classical induction s using Finset.induction_on <;> simp [*]

private lemma sum_repr_mul_smul (ω : ComplexGrassmannAlgebra K) (c : ℂ) :
    (∑ S : Finset (Fin (2 * K)),
      ((grassmannBasis K).ExteriorAlgebra.repr ω S * c) •
        (grassmannBasis K).ExteriorAlgebra S) = c • ω := by
  simp_rw [mul_comm _ c, mul_smul, ← Finset.smul_sum, (grassmannBasis K).ExteriorAlgebra.sum_repr ω]

/-- Pure tensor superfunction `x ↦ f x • ω` formed from a scalar Schwartz function `f` and
a constant Grassmann element `ω`. -/
noncomputable def pure (f : 𝓢(E, ℂ)) (ω : ComplexGrassmannAlgebra K) :
    SchwartzSuperfunction E K where
  coeff S := ((grassmannBasis K).ExteriorAlgebra.repr ω S) • f

theorem pure_coeff (f : 𝓢(E, ℂ)) (ω : ComplexGrassmannAlgebra K) (S : Finset (Fin (2 * K))) :
    (pure f ω).coeff S = ((grassmannBasis K).ExteriorAlgebra.repr ω S) • f := by rw [pure]

@[simp]
theorem eval_pure (f : 𝓢(E, ℂ)) (ω : ComplexGrassmannAlgebra K) (x : E) :
    (pure f ω).eval x = f x • ω := by
  rw [eval_def]; simp_rw [pure_coeff, smul_apply, smul_eq_mul]; exact sum_repr_mul_smul ω (f x)

/-- Pointwise multiplication of a `SchwartzSuperfunction` by a scalar function `g : E → ℂ`
(yielding `0` when `g` does not have temperate growth). -/
noncomputable def smulTemperate (g : E → ℂ) (F : SchwartzSuperfunction E K) :
    SchwartzSuperfunction E K where
  coeff S := SchwartzMap.smulLeftCLM ℂ g (F.coeff S)

theorem smulTemperate_coeff (g : E → ℂ) (F : SchwartzSuperfunction E K)
    (S : Finset (Fin (2 * K))) :
    (F.smulTemperate g).coeff S = SchwartzMap.smulLeftCLM ℂ g (F.coeff S) := by rw [smulTemperate]

@[simp]
theorem eval_smulTemperate (g : E → ℂ) (hg : g.HasTemperateGrowth)
    (F : SchwartzSuperfunction E K) (x : E) :
    (F.smulTemperate g).eval x = g x • F.eval x := by
  rw [eval_def, eval_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smulTemperate_coeff, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, smul_smul]

/-- Right multiplication of a `SchwartzSuperfunction E K` by a constant Grassmann element
`ω : ComplexGrassmannAlgebra K`. -/
noncomputable def mulGrassmannRight (F : SchwartzSuperfunction E K)
    (ω : ComplexGrassmannAlgebra K) : SchwartzSuperfunction E K where
  coeff S := ∑ S₁ : Finset (Fin (2 * K)),
    ((grassmannBasis K).ExteriorAlgebra.repr
      ((grassmannBasis K).ExteriorAlgebra S₁ * ω) S) • F.coeff S₁

theorem mulGrassmannRight_coeff (F : SchwartzSuperfunction E K)
    (ω : ComplexGrassmannAlgebra K) (S : Finset (Fin (2 * K))) :
    (F.mulGrassmannRight ω).coeff S = ∑ S₁ : Finset (Fin (2 * K)),
      ((grassmannBasis K).ExteriorAlgebra.repr
        ((grassmannBasis K).ExteriorAlgebra S₁ * ω) S) • F.coeff S₁ := by
  rw [mulGrassmannRight]

@[simp]
theorem eval_mulGrassmannRight (F : SchwartzSuperfunction E K)
    (ω : ComplexGrassmannAlgebra K) (x : E) :
    (F.mulGrassmannRight ω).eval x = F.eval x * ω := by
  rw [eval_def, eval_def, Finset.sum_mul]
  simp_rw [mulGrassmannRight_coeff, sum_apply, smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S₁ _ ↦ by rw [smul_mul_assoc, sum_repr_mul_smul]

@[simp] theorem zero_mulGrassmannRight (ω : ComplexGrassmannAlgebra K) :
    (0 : SchwartzSuperfunction E K).mulGrassmannRight ω = 0 := ext_eval fun _ ↦ by simp

@[simp] theorem mulGrassmannRight_zero (F : SchwartzSuperfunction E K) :
    F.mulGrassmannRight 0 = 0 := ext_eval fun _ ↦ by simp

@[simp] theorem mulGrassmannRight_one (F : SchwartzSuperfunction E K) :
    F.mulGrassmannRight 1 = F := ext_eval fun _ ↦ by simp

theorem mulGrassmannRight_add (F G : SchwartzSuperfunction E K) (ω : ComplexGrassmannAlgebra K) :
    (F + G).mulGrassmannRight ω = F.mulGrassmannRight ω + G.mulGrassmannRight ω :=
  ext_eval fun _ ↦ by simp [_root_.add_mul]

theorem smul_mulGrassmannRight (c : ℂ) (F : SchwartzSuperfunction E K)
    (ω : ComplexGrassmannAlgebra K) :
    (c • F).mulGrassmannRight ω = c • F.mulGrassmannRight ω := ext_eval fun _ ↦ by simp

theorem mulGrassmannRight_mul (F : SchwartzSuperfunction E K) (ω₁ ω₂ : ComplexGrassmannAlgebra K) :
    (F.mulGrassmannRight ω₁).mulGrassmannRight ω₂ = F.mulGrassmannRight (ω₁ * ω₂) :=
  ext_eval fun _ ↦ by simp [_root_.mul_assoc]

theorem sum_mulGrassmannRight {ι : Type*} (s : Finset ι)
    (F : ι → SchwartzSuperfunction E K) (ω : ComplexGrassmannAlgebra K) :
    (∑ i ∈ s, F i).mulGrassmannRight ω = ∑ i ∈ s, (F i).mulGrassmannRight ω :=
  ext_eval fun _ ↦ by simp [Finset.sum_mul]

/-- Pointwise Grassmann product of two `SchwartzSuperfunction`s. -/
noncomputable def mul (F G : SchwartzSuperfunction E K) : SchwartzSuperfunction E K where
  coeff S := ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
    ((grassmannBasis K).ExteriorAlgebra.repr
      ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) S) •
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (F.coeff S₁) (G.coeff S₂)

theorem mul_coeff (F G : SchwartzSuperfunction E K) (S : Finset (Fin (2 * K))) :
    (F.mul G).coeff S = ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
      ((grassmannBasis K).ExteriorAlgebra.repr
        ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) S) •
        SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (F.coeff S₁) (G.coeff S₂) := by rw [mul]

@[simp]
theorem eval_mul (F G : SchwartzSuperfunction E K) (x : E) :
    (F.mul G).eval x = F.eval x * G.eval x := by
  rw [eval_def, eval_def, eval_def, Finset.sum_mul_sum]
  simp_rw [mul_coeff, sum_apply, smul_apply, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S₂ _ ↦ by rw [smul_mul_smul_comm, sum_repr_mul_smul]

theorem mul_assoc (F G H : SchwartzSuperfunction E K) :
    (F.mul G).mul H = F.mul (G.mul H) := ext_eval fun _ ↦ by simp [_root_.mul_assoc]

@[simp] theorem zero_mul (F : SchwartzSuperfunction E K) :
    (0 : SchwartzSuperfunction E K).mul F = 0 := ext_eval fun _ ↦ by simp

@[simp] theorem mul_zero (F : SchwartzSuperfunction E K) :
    F.mul 0 = 0 := ext_eval fun _ ↦ by simp

theorem add_mul (F₁ F₂ G : SchwartzSuperfunction E K) :
    (F₁ + F₂).mul G = F₁.mul G + F₂.mul G := ext_eval fun _ ↦ by simp [_root_.add_mul]

theorem mul_add (F G₁ G₂ : SchwartzSuperfunction E K) :
    F.mul (G₁ + G₂) = F.mul G₁ + F.mul G₂ := ext_eval fun _ ↦ by simp [_root_.mul_add]

theorem smul_mul_assoc (c : ℂ) (F G : SchwartzSuperfunction E K) :
    (c • F).mul G = c • (F.mul G) := ext_eval fun _ ↦ by simp

theorem mul_smul_comm (c : ℂ) (F G : SchwartzSuperfunction E K) :
    F.mul (c • G) = c • (F.mul G) := ext_eval fun _ ↦ by simp

theorem sum_mul {ι : Type*} (s : Finset ι) (F : ι → SchwartzSuperfunction E K)
    (G : SchwartzSuperfunction E K) :
    (∑ i ∈ s, F i).mul G = ∑ i ∈ s, (F i).mul G := ext_eval fun _ ↦ by simp [Finset.sum_mul]

theorem mul_sum {ι : Type*} (F : SchwartzSuperfunction E K) (s : Finset ι)
    (G : ι → SchwartzSuperfunction E K) :
    F.mul (∑ i ∈ s, G i) = ∑ i ∈ s, F.mul (G i) := ext_eval fun _ ↦ by simp [Finset.mul_sum]

theorem mul_mulGrassmannRight (F G : SchwartzSuperfunction E K) (ω : ComplexGrassmannAlgebra K) :
    F.mul (G.mulGrassmannRight ω) = (F.mul G).mulGrassmannRight ω :=
  ext_eval fun _ ↦ by simp [_root_.mul_assoc]

private lemma basis_mem_exteriorPower (K : ℕ) (S : Finset (Fin (2 * K))) :
    (grassmannBasis K).ExteriorAlgebra S ∈ ⋀[ℂ]^S.card (Fin K ⊕ Fin K → ℂ) := by
  let s : Set.powersetCard (Fin (2 * K)) S.card := Set.powersetCard.ofCard rfl
  have hs : (s : Finset (Fin (2 * K))) = S := rfl
  rw [← hs, ExteriorAlgebra.basis_eq_coe_basis]
  exact ((grassmannBasis K).exteriorPower S.card s).prop

/-- Pointwise Grassmann parity involution `CliffordAlgebra.involute (Q := 0)` on
`SchwartzSuperfunction E K`. -/
noncomputable def involute (F : SchwartzSuperfunction E K) : SchwartzSuperfunction E K where
  coeff S := ((-1 : ℂ) ^ S.card) • F.coeff S

theorem involute_coeff (F : SchwartzSuperfunction E K) (S : Finset (Fin (2 * K))) :
    F.involute.coeff S = ((-1 : ℂ) ^ S.card) • F.coeff S := by rw [involute]

@[simp]
theorem eval_involute (F : SchwartzSuperfunction E K) (x : E) :
    F.involute.eval x = CliffordAlgebra.involute (Q := 0) (F.eval x) := by
  rw [eval_def, eval_def, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [involute_coeff, smul_apply, map_smul,
    TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower (basis_mem_exteriorPower K S),
    smul_eq_mul, smul_smul, mul_comm]

/-- Directional derivative `∂_{v}` acting coordinatewise on `SchwartzSuperfunction E K`. -/
noncomputable def lineDerivOp (v : E) (F : SchwartzSuperfunction E K) :
    SchwartzSuperfunction E K where
  coeff S := ∂_{v} (F.coeff S)

@[simp] theorem lineDerivOp_coeff (v : E) (F : SchwartzSuperfunction E K)
    (S : Finset (Fin (2 * K))) :
    (F.lineDerivOp v).coeff S = ∂_{v} (F.coeff S) := by rw [lineDerivOp]

@[simp] theorem lineDerivOp_zero (v : E) :
    (0 : SchwartzSuperfunction E K).lineDerivOp v = 0 := by ext S : 2; simp

theorem lineDerivOp_add (v : E) (F G : SchwartzSuperfunction E K) :
    (F + G).lineDerivOp v = F.lineDerivOp v + G.lineDerivOp v := by
  ext S : 2; simp [LineDeriv.lineDerivOp_add]

theorem lineDerivOp_smul (v : E) (c : ℂ) (F : SchwartzSuperfunction E K) :
    (c • F).lineDerivOp v = c • F.lineDerivOp v := by
  ext S : 2; simp [LineDeriv.lineDerivOp_smul]

theorem lineDerivOp_sum {ι : Type*} (v : E) (s : Finset ι)
    (F : ι → SchwartzSuperfunction E K) :
    (∑ i ∈ s, F i).lineDerivOp v = ∑ i ∈ s, (F i).lineDerivOp v := by
  classical induction s using Finset.induction_on <;> simp [lineDerivOp_add, *]

private lemma schwartz_lineDerivOp_sum {ι : Type*} (v : E) (s : Finset ι) (g : ι → 𝓢(E, ℂ)) :
    ∂_{v} (∑ i ∈ s, g i) = ∑ i ∈ s, ∂_{v} (g i) := by
  classical induction s using Finset.induction_on <;> simp [LineDeriv.lineDerivOp_add, *]

theorem lineDerivOp_mulGrassmannRight (v : E) (F : SchwartzSuperfunction E K)
    (ω : ComplexGrassmannAlgebra K) :
    (F.mulGrassmannRight ω).lineDerivOp v = (F.lineDerivOp v).mulGrassmannRight ω := by
  ext S : 2
  simp only [lineDerivOp_coeff, mulGrassmannRight_coeff, schwartz_lineDerivOp_sum]
  exact Finset.sum_congr rfl fun S₁ _ ↦ LineDeriv.lineDerivOp_smul _ _ _

theorem lineDerivOp_comm (v w : E) (F : SchwartzSuperfunction E K) :
    (F.lineDerivOp w).lineDerivOp v = (F.lineDerivOp v).lineDerivOp w := by
  ext S x
  have hiter : ∀ u₁ u₂ : E, ∂_{u₁} (∂_{u₂} (F.coeff S)) x =
      iteratedFDeriv ℝ 2 (F.coeff S) x ![u₁, u₂] := fun u₁ u₂ ↦ by
    simpa [LineDeriv.iteratedLineDerivOp_succ_left] using
      (SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv (n := 2) (m := ![u₁, u₂])
        (f := F.coeff S) (x := x))
  have hsymm : IsSymmSndFDerivAt ℝ (F.coeff S) x :=
    ((F.coeff S).smooth 2).contDiffAt.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
  simp only [lineDerivOp_coeff]; rw [hiter v w, hiter w v, hsymm.iteratedFDeriv_cons]

private lemma lineDerivOp_pairing_mul (v : E) (f g : 𝓢(E, ℂ)) :
    ∂_{v} (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) =
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (∂_{v} f) g +
        SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f (∂_{v} g) := by
  ext x
  have hpair : (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g : E → ℂ) = ⇑f * ⇑g := by
    ext y; simp
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hpair, add_apply, SchwartzMap.pairing_apply_apply,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mul_apply',
    (f.differentiableAt.hasFDerivAt.mul g.differentiableAt.hasFDerivAt).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  ring

theorem lineDerivOp_mul (v : E) (F G : SchwartzSuperfunction E K) :
    (F.mul G).lineDerivOp v = (F.lineDerivOp v).mul G + F.mul (G.lineDerivOp v) := by
  ext S : 2
  simp only [lineDerivOp_coeff, mul_coeff, add_coeff, schwartz_lineDerivOp_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
  rw [LineDeriv.lineDerivOp_smul, lineDerivOp_pairing_mul, smul_add]

/-- Iterated directional derivative `∂^{v}` acting coordinatewise on `SchwartzSuperfunction E K`. -/
noncomputable def iteratedLineDerivOp {n : ℕ} (v : Fin n → E) (F : SchwartzSuperfunction E K) :
    SchwartzSuperfunction E K where
  coeff S := ∂^{v} (F.coeff S)

@[simp] theorem iteratedLineDerivOp_coeff {n : ℕ} (v : Fin n → E)
    (F : SchwartzSuperfunction E K) (S : Finset (Fin (2 * K))) :
    (F.iteratedLineDerivOp v).coeff S = ∂^{v} (F.coeff S) := by rw [iteratedLineDerivOp]

@[simp] theorem iteratedLineDerivOp_zero (v : Fin 0 → E) (F : SchwartzSuperfunction E K) :
    F.iteratedLineDerivOp v = F := by
  ext S x; rw [iteratedLineDerivOp_coeff, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
    iteratedFDeriv_zero_apply]

theorem iteratedLineDerivOp_succ_left {n : ℕ} (v : Fin (n + 1) → E)
    (F : SchwartzSuperfunction E K) :
    F.iteratedLineDerivOp v = (F.iteratedLineDerivOp (Fin.tail v)).lineDerivOp (v 0) := by
  ext S : 2; rw [iteratedLineDerivOp_coeff, lineDerivOp_coeff, iteratedLineDerivOp_coeff,
    LineDeriv.iteratedLineDerivOp_succ_left]

theorem iteratedLineDerivOp_add {n : ℕ} (v : Fin n → E) (F G : SchwartzSuperfunction E K) :
    (F + G).iteratedLineDerivOp v = F.iteratedLineDerivOp v + G.iteratedLineDerivOp v := by
  ext S : 2; simp [LineDeriv.iteratedLineDerivOp_add]

theorem iteratedLineDerivOp_sum {n : ℕ} {ι : Type*} (v : Fin n → E) (s : Finset ι)
    (F : ι → SchwartzSuperfunction E K) :
    (∑ i ∈ s, F i).iteratedLineDerivOp v = ∑ i ∈ s, (F i).iteratedLineDerivOp v := by
  classical
  induction s using Finset.induction_on with
  | empty => ext S : 2; simp
  | insert a s ha ih => simp [Finset.sum_insert ha, iteratedLineDerivOp_add, ih]

theorem iteratedLineDerivOp_mulGrassmannRight {n : ℕ} (v : Fin n → E)
    (F : SchwartzSuperfunction E K) (ω : ComplexGrassmannAlgebra K) :
    (F.mulGrassmannRight ω).iteratedLineDerivOp v =
      (F.iteratedLineDerivOp v).mulGrassmannRight ω := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left,
      ih (Fin.tail v), lineDerivOp_mulGrassmannRight]

/-- Pointwise left Grassmann contraction `CliffordAlgebra.contractLeft (Q := 0) φ` on
`SchwartzSuperfunction E K`. -/
noncomputable def contractLeft (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ))
    (F : SchwartzSuperfunction E K) : SchwartzSuperfunction E K where
  coeff S := ∑ S₁ : Finset (Fin (2 * K)),
    ((grassmannBasis K).ExteriorAlgebra.repr
      (CliffordAlgebra.contractLeft (Q := 0) φ ((grassmannBasis K).ExteriorAlgebra S₁)) S) •
      F.coeff S₁

theorem contractLeft_coeff (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ))
    (F : SchwartzSuperfunction E K) (S : Finset (Fin (2 * K))) :
    (F.contractLeft φ).coeff S = ∑ S₁ : Finset (Fin (2 * K)),
      ((grassmannBasis K).ExteriorAlgebra.repr
        (CliffordAlgebra.contractLeft (Q := 0) φ ((grassmannBasis K).ExteriorAlgebra S₁)) S) •
        F.coeff S₁ := by rw [contractLeft]

@[simp]
theorem eval_contractLeft (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ))
    (F : SchwartzSuperfunction E K) (x : E) :
    (F.contractLeft φ).eval x = CliffordAlgebra.contractLeft (Q := 0) φ (F.eval x) := by
  rw [eval_def, eval_def, map_sum]
  simp_rw [contractLeft_coeff, sum_apply, smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S₁ _ ↦ by rw [map_smul, sum_repr_mul_smul]

/-- Bosonic argument translation `x ↦ x - a` on `SchwartzSuperfunction E K`. -/
noncomputable def compSubConst (a : E) (F : SchwartzSuperfunction E K) :
    SchwartzSuperfunction E K where
  coeff S := SchwartzMap.compSubConstCLM ℂ a (F.coeff S)

@[simp] theorem compSubConst_coeff (a : E) (F : SchwartzSuperfunction E K)
    (S : Finset (Fin (2 * K))) :
    (F.compSubConst a).coeff S = SchwartzMap.compSubConstCLM ℂ a (F.coeff S) := by
  rw [compSubConst]

@[simp] theorem eval_compSubConst (a : E) (F : SchwartzSuperfunction E K) (x : E) :
    (F.compSubConst a).eval x = F.eval (x - a) := by simp [eval_def]

@[simp] theorem compSubConst_zero (F : SchwartzSuperfunction E K) :
    F.compSubConst 0 = F := by ext S : 2; simp

/-- A `SchwartzSuperfunction E K` is Grassmann-even if all odd-cardinality basis coefficients
vanish identically. -/
def IsEven (F : SchwartzSuperfunction E K) : Prop :=
  ∀ S : Finset (Fin (2 * K)), Odd S.card → F.coeff S = 0

/-- Characterization of `SchwartzSuperfunction.IsEven`. -/
theorem isEven_iff (F : SchwartzSuperfunction E K) :
    F.IsEven ↔ ∀ S : Finset (Fin (2 * K)), Odd S.card → F.coeff S = 0 := Iff.rfl

/-- A `SchwartzSuperfunction E K` is Grassmann-odd if all even-cardinality basis coefficients
vanish identically. -/
def IsOdd (F : SchwartzSuperfunction E K) : Prop :=
  ∀ S : Finset (Fin (2 * K)), Even S.card → F.coeff S = 0

/-- Characterization of `SchwartzSuperfunction.IsOdd`. -/
theorem isOdd_iff (F : SchwartzSuperfunction E K) :
    F.IsOdd ↔ ∀ S : Finset (Fin (2 * K)), Even S.card → F.coeff S = 0 := Iff.rfl

private lemma exteriorPower_le_grassmannGrading (K n : ℕ) :
    ⋀[ℂ]^n (Fin K ⊕ Fin K → ℂ) ≤ grassmannGrading K (n : ZMod 2) := by
  induction n with
  | zero =>
    rintro x hx; change x ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 0 at hx
    rw [pow_zero, Submodule.one_eq_range] at hx; obtain ⟨z, rfl⟩ := hx
    simpa using SetLike.algebraMap_mem_graded (grassmannGrading K) z
  | succ n ih =>
    change (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ (n + 1) ≤ _
    rw [pow_succ, Submodule.mul_le]; rintro a ha _ ⟨v, rfl⟩
    have hv : ExteriorAlgebra.ι ℂ v ∈ grassmannGrading K 1 := by
      rw [grassmannGrading_def]; exact CliffordAlgebra.ι_mem_evenOdd_one _ v
    simpa [Nat.cast_succ] using SetLike.mul_mem_graded (ih ha) hv

private lemma exteriorAlgebra_basis_mem_grading (K : ℕ) (S : Finset (Fin (2 * K))) :
    (grassmannBasis K).ExteriorAlgebra S ∈ grassmannGrading K (S.card : ZMod 2) :=
  exteriorPower_le_grassmannGrading K S.card (basis_mem_exteriorPower K S)

private lemma even_natCast_zmod_two {n : ℕ} (hn : Even n) : (n : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]; simp

private lemma odd_natCast_zmod_two {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]; simp

private lemma eval_mem_grading {F : SchwartzSuperfunction E K} {i : ZMod 2}
    (h : ∀ S : Finset (Fin (2 * K)), (S.card : ZMod 2) ≠ i → F.coeff S = 0) (x : E) :
    F.eval x ∈ grassmannGrading K i := by
  classical
  rw [eval_def]; refine Submodule.sum_mem _ fun S _ ↦ ?_
  by_cases hcard : (S.card : ZMod 2) = i
  · have hmem := exteriorAlgebra_basis_mem_grading K S
    rw [hcard] at hmem; exact Submodule.smul_mem _ _ hmem
  · simp [h S hcard]

/-- Pointwise evaluation of an even `SchwartzSuperfunction E K` lies in `grassmannGrading K 0`. -/
theorem eval_mem_zero_of_isEven {F : SchwartzSuperfunction E K} (hF : F.IsEven) (x : E) :
    F.eval x ∈ grassmannGrading K 0 :=
  eval_mem_grading (fun S hS ↦ hF S (Nat.not_even_iff_odd.mp fun hev ↦
    hS (even_natCast_zmod_two hev))) x

/-- Pointwise evaluation of an odd `SchwartzSuperfunction E K` lies in `grassmannGrading K 1`. -/
theorem eval_mem_one_of_isOdd {F : SchwartzSuperfunction E K} (hF : F.IsOdd) (x : E) :
    F.eval x ∈ grassmannGrading K 1 :=
  eval_mem_grading (fun S hS ↦ hF S (Nat.not_odd_iff_even.mp fun hodd ↦
    hS (by rw [odd_natCast_zmod_two hodd]))) x

private lemma coeff_eq_zero_of_eval_mem_grading (F : SchwartzSuperfunction E K) (i : ZMod 2)
    (heval : ∀ x : E, F.eval x ∈ grassmannGrading K i)
    {S : Finset (Fin (2 * K))} (hS : (S.card : ZMod 2) ≠ i) : F.coeff S = 0 := by
  classical
  ext x
  let ω₁ := ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * K)) ↦ (T.card : ZMod 2) = i),
    (F.coeff T x) • (grassmannBasis K).ExteriorAlgebra T
  let ω₂ := ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * K)) ↦ ¬ (T.card : ZMod 2) = i),
    (F.coeff T x) • (grassmannBasis K).ExteriorAlgebra T
  have h₁ : ω₁ ∈ grassmannGrading K i := Submodule.sum_mem _ fun T hT ↦ by
    have hmem := exteriorAlgebra_basis_mem_grading K T
    rw [(Finset.mem_filter.mp hT).2] at hmem; exact Submodule.smul_mem _ _ hmem
  have h₂ : ω₂ ∈ grassmannGrading K (i + 1) := Submodule.sum_mem _ fun T hT ↦ by
    have hmem := exteriorAlgebra_basis_mem_grading K T
    have hne := (Finset.mem_filter.mp hT).2
    have hcard : (T.card : ZMod 2) = i + 1 := by
      generalize (T.card : ZMod 2) = c at hne ⊢
      fin_cases i <;> fin_cases c <;> first | exact absurd rfl hne | rfl
    rw [hcard] at hmem; exact Submodule.smul_mem _ _ hmem
  have hsplit : F.eval x = ω₁ + ω₂ := by rw [eval_def, Finset.sum_filter_add_sum_filter_not]
  have hne_i : i ≠ i + 1 := by fin_cases i <;> intro h <;> cases h
  have hω₂0 : ω₂ = 0 := Submodule.disjoint_def.mp ((DirectSum.IsInternal.submodule_iSupIndep
    (DirectSum.Decomposition.isInternal (grassmannGrading K))).pairwiseDisjoint hne_i) _
    (by rw [eq_sub_of_add_eq' hsplit.symm]; exact sub_mem (heval x) h₁) h₂
  have hcoord : (grassmannBasis K).ExteriorAlgebra.repr ω₁ S = 0 := by
    rw [← Module.Basis.coord_apply, map_sum]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hTS : S ≠ T := fun h ↦ hS (h ▸ (Finset.mem_filter.mp hT).2)
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hTS, smul_zero]
  rw [← repr_eval F x S, hsplit, hω₂0, add_zero, hcoord, zero_apply]

/-- `F.IsEven` holds if and only if `F.eval x ∈ grassmannGrading K 0` for all `x : E`. -/
theorem isEven_iff_eval_mem_zero (F : SchwartzSuperfunction E K) :
    F.IsEven ↔ ∀ x : E, F.eval x ∈ grassmannGrading K 0 :=
  ⟨eval_mem_zero_of_isEven, fun heval _ hS ↦
    coeff_eq_zero_of_eval_mem_grading F 0 heval (by rw [odd_natCast_zmod_two hS]; decide)⟩

/-- `F.IsOdd` holds if and only if `F.eval x ∈ grassmannGrading K 1` for all `x : E`. -/
theorem isOdd_iff_eval_mem_one (F : SchwartzSuperfunction E K) :
    F.IsOdd ↔ ∀ x : E, F.eval x ∈ grassmannGrading K 1 :=
  ⟨eval_mem_one_of_isOdd, fun hodd _ hS ↦
    coeff_eq_zero_of_eval_mem_grading F 1 hodd (by rw [even_natCast_zmod_two hS]; decide)⟩

theorem isEven_zero : (0 : SchwartzSuperfunction E K).IsEven := fun _ _ ↦ rfl

theorem isEven_add {F G : SchwartzSuperfunction E K} (hF : F.IsEven) (hG : G.IsEven) :
    (F + G).IsEven := fun S hS ↦ by simp [hF S hS, hG S hS]

theorem isEven_smul (c : ℂ) {F : SchwartzSuperfunction E K} (hF : F.IsEven) :
    (c • F).IsEven := fun S hS ↦ by simp [hF S hS]

theorem isEven_mul {F G : SchwartzSuperfunction E K} (hF : F.IsEven) (hG : G.IsEven) :
    (F.mul G).IsEven := (isEven_iff_eval_mem_zero _).mpr fun x ↦ by
  rw [eval_mul]; simpa using SetLike.mul_mem_graded (eval_mem_zero_of_isEven hF x)
    (eval_mem_zero_of_isEven hG x)

theorem isEven_pure (f : 𝓢(E, ℂ)) {ω : ComplexGrassmannAlgebra K}
    (hω : ω ∈ grassmannGrading K 0) : (pure f ω).IsEven := (isEven_iff_eval_mem_zero _).mpr
  fun x ↦ by rw [eval_pure]; exact Submodule.smul_mem _ _ hω

theorem isEven_lineDerivOp (v : E) {F : SchwartzSuperfunction E K} (hF : F.IsEven) :
    (F.lineDerivOp v).IsEven := fun S hS ↦ by rw [lineDerivOp_coeff, hF S hS]; simp

end SchwartzSuperfunction

end SchwartzSuperfunctionAPI

/-! ### 2. Berezin-Lebesgue integral and integration by parts -/

section BerezinLebesgueIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}

/-- Pointwise Berezin integral of `F.eval x`, equal to `F.coeff Finset.univ x`. -/
theorem berezinIntegral_eval (F : SchwartzSuperfunction E K) (x : E) :
    berezinIntegral K (F.eval x) = F.coeff Finset.univ x := by
  classical
  rw [SchwartzSuperfunction.eval_def, map_sum, Finset.sum_eq_single Finset.univ]
  · rw [map_smul, berezinIntegral_apply, Module.Basis.topIntegral_basis_univ, smul_eq_mul, mul_one]
  · intro S _ hS; rw [map_smul, berezinIntegral_apply,
      (grassmannBasis K).topIntegral_basis_of_ne hS, smul_zero]
  · intro h; exact absurd (Finset.mem_univ Finset.univ) h

variable [MeasurableSpace E]

/-- Combined Berezin-Lebesgue integral `∫ x : E, berezinIntegral K (F.eval x) ∂μ` of a
`SchwartzSuperfunction E K` against a measure `μ` on `E`. -/
noncomputable def berezinLebesgueIntegral (μ : Measure E) (F : SchwartzSuperfunction E K) : ℂ :=
  ∫ x : E, berezinIntegral K (F.eval x) ∂μ

/-- Definitional unfolding of `berezinLebesgueIntegral`. -/
theorem berezinLebesgueIntegral_def (μ : Measure E) (F : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ F = ∫ x : E, berezinIntegral K (F.eval x) ∂μ := by
  rw [berezinLebesgueIntegral]

/-- The Berezin-Lebesgue integral reduces to the Lebesgue integral of the top exterior coordinate
`F.coeff Finset.univ`. -/
theorem berezinLebesgueIntegral_eq_topCoordIntegral (μ : Measure E)
    (F : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ F = ∫ x : E, F.coeff Finset.univ x ∂μ := by
  rw [berezinLebesgueIntegral_def]; simp_rw [berezinIntegral_eval]

@[simp] theorem berezinLebesgueIntegral_zero (μ : Measure E) :
    berezinLebesgueIntegral μ (0 : SchwartzSuperfunction E K) = 0 := by
  simp [berezinLebesgueIntegral_def]

theorem berezinLebesgueIntegral_neg (μ : Measure E) (F : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ (-F) = -berezinLebesgueIntegral μ F := by
  simp [berezinLebesgueIntegral_def, integral_neg]

theorem berezinLebesgueIntegral_smul (μ : Measure E) (c : ℂ) (F : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ (c • F) = c * berezinLebesgueIntegral μ F := by
  simp [berezinLebesgueIntegral_def, integral_const_mul]

theorem berezinLebesgueIntegral_pure (μ : Measure E) (f : 𝓢(E, ℂ))
    (ω : ComplexGrassmannAlgebra K) :
    berezinLebesgueIntegral μ (SchwartzSuperfunction.pure f ω) =
      (∫ x : E, f x ∂μ) * berezinIntegral K ω := by
  simp [berezinLebesgueIntegral_def, integral_mul_const]

section TemperateMeasure

variable [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.HasTemperateGrowth]

theorem integrable_berezinIntegral_eval (F : SchwartzSuperfunction E K) :
    Integrable (fun x : E ↦ berezinIntegral K (F.eval x)) μ := by
  simp_rw [berezinIntegral_eval]; exact (F.coeff Finset.univ).integrable

theorem berezinLebesgueIntegral_add (F G : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ (F + G) =
      berezinLebesgueIntegral μ F + berezinLebesgueIntegral μ G := by
  simp only [berezinLebesgueIntegral_def, SchwartzSuperfunction.eval_add, map_add]
  exact integral_add (integrable_berezinIntegral_eval μ F) (integrable_berezinIntegral_eval μ G)

theorem berezinLebesgueIntegral_sub (F G : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ (F - G) =
      berezinLebesgueIntegral μ F - berezinLebesgueIntegral μ G := by
  rw [sub_eq_add_neg, berezinLebesgueIntegral_add, berezinLebesgueIntegral_neg, ← sub_eq_add_neg]

theorem berezinLebesgueIntegral_sum {ι : Type*} (s : Finset ι)
    (F : ι → SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ (∑ i ∈ s, F i) = ∑ i ∈ s, berezinLebesgueIntegral μ (F i) := by
  classical induction s using Finset.induction_on <;> simp [berezinLebesgueIntegral_add, *]

end TemperateMeasure

section HaarIBP

variable [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- Translation invariance of the Berezin-Lebesgue integral under bosonic shifts. -/
theorem berezinLebesgueIntegral_compSubConst (a : E) (F : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ (F.compSubConst a) = berezinLebesgueIntegral μ F := by
  rw [berezinLebesgueIntegral_eq_topCoordIntegral, berezinLebesgueIntegral_eq_topCoordIntegral]
  simp_rw [SchwartzSuperfunction.compSubConst_coeff, SchwartzMap.compSubConstCLM_apply]
  exact integral_sub_right_eq_self (fun x : E ↦ F.coeff Finset.univ x) a

/-- Total bosonic directional derivatives vanish under the Berezin-Lebesgue integral. -/
theorem berezinLebesgueIntegral_lineDerivOp_eq_zero (v : E) (F : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ (F.lineDerivOp v) = 0 := by
  rw [berezinLebesgueIntegral_eq_topCoordIntegral, SchwartzSuperfunction.lineDerivOp_coeff]
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := μ) (v := v) (f := fun _ : E ↦ (1 : ℝ)) (g := (F.coeff Finset.univ : E → ℂ))
    (by simp)
    (by simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      (∂_{v} (F.coeff Finset.univ)).integrable)
    (by simpa using (F.coeff Finset.univ).integrable)
    (fun _ _ ↦ differentiableAt_const (1 : ℝ)) (fun _ _ ↦ (F.coeff Finset.univ).differentiableAt)
  simpa [fderiv_const, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hibp

/-- Bosonic integration by parts for the Berezin-Lebesgue integral. -/
theorem berezinLebesgueIntegral_mul_lineDerivOp_eq_neg (v : E)
    (F G : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ (F.mul (G.lineDerivOp v)) =
      -berezinLebesgueIntegral μ ((F.lineDerivOp v).mul G) := by
  have htot := berezinLebesgueIntegral_lineDerivOp_eq_zero μ v (F.mul G)
  rw [SchwartzSuperfunction.lineDerivOp_mul, berezinLebesgueIntegral_add] at htot
  exact eq_neg_of_add_eq_zero_right htot

end HaarIBP

section GrassmannIBP

/-- Total Grassmann derivatives vanish under the Berezin-Lebesgue integral. -/
theorem berezinLebesgueIntegral_contractLeft_eq_zero (μ : Measure E)
    (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)) (F : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ (F.contractLeft φ) = 0 := by
  simp [berezinLebesgueIntegral_def, berezinIntegral_contractLeft_eq_zero]

/-- Graded Grassmann integration by parts for the Berezin-Lebesgue integral. -/
theorem berezinLebesgueIntegral_contractLeft_mul_add (μ : Measure E)
    (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)) (F G : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ ((F.contractLeft φ).mul G) +
      berezinLebesgueIntegral μ (F.involute.mul (G.contractLeft φ)) = 0 := by
  rw [berezinLebesgueIntegral_def, berezinLebesgueIntegral_def]
  have hneg : (fun x : E ↦ berezinIntegral K (((F.contractLeft φ).mul G).eval x)) =
      fun x : E ↦ -berezinIntegral K ((F.involute.mul (G.contractLeft φ)).eval x) :=
    funext fun x ↦ eq_neg_of_add_eq_zero_left (by
      simp only [SchwartzSuperfunction.eval_mul, SchwartzSuperfunction.eval_contractLeft,
        SchwartzSuperfunction.eval_involute]
      exact berezinIntegral_contractLeft_mul_add K φ (F.eval x) (G.eval x))
  rw [hneg, integral_neg, neg_add_cancel]

/-- Grassmann integration by parts for an even first factor. -/
theorem berezinLebesgueIntegral_contractLeft_mul_of_even (μ : Measure E)
    (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)) {F : SchwartzSuperfunction E K}
    (hF : F.IsEven) (G : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ ((F.contractLeft φ).mul G) =
      -berezinLebesgueIntegral μ (F.mul (G.contractLeft φ)) := by
  rw [berezinLebesgueIntegral_def, berezinLebesgueIntegral_def, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [SchwartzSuperfunction.eval_mul, SchwartzSuperfunction.eval_contractLeft]
  exact berezinIntegral_contractLeft_mul_of_even φ
    (SchwartzSuperfunction.eval_mem_zero_of_isEven hF x) (G.eval x)

/-- Grassmann integration by parts for an odd first factor. -/
theorem berezinLebesgueIntegral_contractLeft_mul_of_odd (μ : Measure E)
    (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)) {F : SchwartzSuperfunction E K}
    (hF : F.IsOdd) (G : SchwartzSuperfunction E K) :
    berezinLebesgueIntegral μ ((F.contractLeft φ).mul G) =
      berezinLebesgueIntegral μ (F.mul (G.contractLeft φ)) := by
  rw [berezinLebesgueIntegral_def, berezinLebesgueIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [SchwartzSuperfunction.eval_mul, SchwartzSuperfunction.eval_contractLeft]
  exact berezinIntegral_contractLeft_mul_of_odd φ
    (SchwartzSuperfunction.eval_mem_one_of_isOdd hF x) (G.eval x)

end GrassmannIBP

end BerezinLebesgueIntegral

/-! ### 3. Multivariable nilpotent Grassmann Taylor shift -/

section NilpotentTaylorShift

private noncomputable def exteriorPowerGe (K m : ℕ) : Submodule ℂ (ComplexGrassmannAlgebra K) :=
  ⨆ (d : ℕ) (_ : m ≤ d), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)

private lemma exteriorPower_eq_bot_of_lt (K : ℕ) {d : ℕ} (hd : 2 * K < d) :
    ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have hrank : Module.finrank ℂ (Fin K ⊕ Fin K → ℂ) < d := by simp [two_mul] at hd ⊢; omega
  exact congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt d hrank ⟨x, hx⟩)

private lemma mul_mem_exteriorPowerGe {K m₁ m₂ : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ exteriorPowerGe K m₁) (hy : y ∈ exteriorPowerGe K m₂) :
    x * y ∈ exteriorPowerGe K (m₁ + m₂) := by
  have hle : exteriorPowerGe K m₁ * exteriorPowerGe K m₂ ≤ exteriorPowerGe K (m₁ + m₂) := by
    rw [exteriorPowerGe, exteriorPowerGe]; simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun d₁ hd₁ ↦ iSup₂_le fun d₂ hd₂ ↦ Submodule.mul_le.mpr fun a ha b hb ↦
      Submodule.mem_iSup_of_mem (d₁ + d₂)
        (Submodule.mem_iSup_of_mem (by omega) (SetLike.mul_mem_graded ha hb))
  exact hle (Submodule.mul_mem_mul hx hy)

private lemma grassmannBody_eq_zero_of_mem_exteriorPower_pos {K n : ℕ} (hn : 0 < n)
    {x : ComplexGrassmannAlgebra K} (hx : x ∈ ⋀[ℂ]^n (Fin K ⊕ Fin K → ℂ)) :
    grassmannBody K x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ (m + 1) at hx
  rw [pow_succ] at hx
  have hle : ((LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ m) *
      LinearMap.range (ExteriorAlgebra.ι ℂ) ≤ LinearMap.ker (grassmannBody K).toLinearMap := by
    rw [Submodule.mul_le]; rintro a _ _ ⟨v, rfl⟩
    change grassmannBody K (a * ExteriorAlgebra.ι ℂ v) = 0
    rw [map_mul, grassmannBody_def, exteriorAugmentation_ι, mul_zero]
  exact hle hx

private lemma eq_algebraMap_body_of_mem_exteriorPower_zero {K : ℕ}
    {x : ComplexGrassmannAlgebra K} (hx : x ∈ ⋀[ℂ]^0 (Fin K ⊕ Fin K → ℂ)) :
    x = algebraMap ℂ (ComplexGrassmannAlgebra K) (grassmannBody K x) := by
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 0 at hx
  rw [pow_zero, Submodule.one_eq_range] at hx; obtain ⟨z, rfl⟩ := hx; simp

private lemma mem_exteriorPowerGe_two_of_mem_zero_of_body_eq_zero {K : ℕ}
    {s : ComplexGrassmannAlgebra K} (hs : s ∈ grassmannGrading K 0)
    (hb : grassmannBody K s = 0) : s ∈ exteriorPowerGe K 2 := by
  classical
  let d := DirectSum.decompose (fun n : ℕ ↦ ⋀[ℂ]^n (Fin K ⊕ Fin K → ℂ)) s
  have hsum : s = ∑ n ∈ d.support, (d n : ComplexGrassmannAlgebra K) := by
    simpa [d] using (DirectSum.sum_support_decompose _ s).symm
  let sE := ∑ n ∈ d.support.filter (fun n ↦ Even n), (d n : ComplexGrassmannAlgebra K)
  let sO := ∑ n ∈ d.support.filter (fun n ↦ ¬ Even n), (d n : ComplexGrassmannAlgebra K)
  have heven : sE ∈ grassmannGrading K 0 := Submodule.sum_mem _ fun n hn ↦ by
    rw [← SchwartzSuperfunction.even_natCast_zmod_two (Finset.mem_filter.mp hn).2]
    exact SchwartzSuperfunction.exteriorPower_le_grassmannGrading K _ (d _).2
  have hodd : sO ∈ grassmannGrading K 1 := Submodule.sum_mem _ fun n hn ↦ by
    rw [← SchwartzSuperfunction.odd_natCast_zmod_two
      (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hn).2)]
    exact SchwartzSuperfunction.exteriorPower_le_grassmannGrading K _ (d _).2
  have hsplit : s = sE + sO := by rw [hsum, Finset.sum_filter_add_sum_filter_not]
  have hodd0 : sO = 0 := Submodule.disjoint_def.mp ((DirectSum.IsInternal.submodule_iSupIndep
    (DirectSum.Decomposition.isInternal (grassmannGrading K))).pairwiseDisjoint
    (by decide : (0 : ZMod 2) ≠ 1)) _
    (by rw [eq_sub_of_add_eq' hsplit.symm]; exact sub_mem hs heven) hodd
  have hd0 : (d 0 : ComplexGrassmannAlgebra K) = 0 := by
    have hbody : grassmannBody K s = grassmannBody K (d 0 : ComplexGrassmannAlgebra K) := by
      rw [hsum, map_sum]
      exact Finset.sum_eq_single 0 (fun n _ hn0 ↦ grassmannBody_eq_zero_of_mem_exteriorPower_pos
        (Nat.pos_of_ne_zero hn0) (d n).2) fun h0 ↦ by
          rw [show d 0 = 0 by simpa [DFinsupp.mem_support_toFun] using h0,
            Submodule.coe_zero, map_zero]
    rw [eq_algebraMap_body_of_mem_exteriorPower_zero (d 0).2, ← hbody, hb, map_zero]
  rw [show s = sE by rw [hsplit, hodd0, add_zero]]
  refine Submodule.sum_mem _ fun n hn ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; rw [hd0]; exact Submodule.zero_mem _
  · obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
    exact Submodule.mem_iSup_of_mem (k + k) (Submodule.mem_iSup_of_mem (by omega) (d _).2)

/-- Any list of more than `K` even elements of `ComplexGrassmannAlgebra K` with vanishing
scalar body has product `0`. -/
theorem prod_soul_eq_zero_of_length_gt {K : ℕ} (L : List (ComplexGrassmannAlgebra K))
    (heven : ∀ s ∈ L, s ∈ grassmannGrading K 0)
    (hbody : ∀ s ∈ L, grassmannBody K s = 0) (hlen : K < L.length) :
    L.prod = 0 := by
  have hmem : ∀ L' : List (ComplexGrassmannAlgebra K),
      (∀ s ∈ L', s ∈ grassmannGrading K 0) → (∀ s ∈ L', grassmannBody K s = 0) →
      L'.prod ∈ exteriorPowerGe K (2 * L'.length) := fun L' ↦ by
    induction L' with
    | nil =>
      intro _ _; rw [List.prod_nil, List.length_nil, mul_zero, exteriorPowerGe]
      exact Submodule.mem_iSup_of_mem 0
        (Submodule.mem_iSup_of_mem le_rfl (SetLike.one_mem_graded (fun d ↦ ⋀[ℂ]^d _)))
    | cons a L' ih =>
      intro hev hb; rw [List.prod_cons, List.length_cons, Nat.mul_succ, add_comm]
      exact mul_mem_exteriorPowerGe
        (mem_exteriorPowerGe_two_of_mem_zero_of_body_eq_zero
          (hev a List.mem_cons_self) (hb a List.mem_cons_self))
        (ih (fun s hs ↦ hev s (List.mem_cons_of_mem a hs))
          (fun s hs ↦ hb s (List.mem_cons_of_mem a hs)))
  have hbot : exteriorPowerGe K (2 * L.length) = ⊥ := by
    rw [exteriorPowerGe, eq_bot_iff]
    exact iSup₂_le fun d _ ↦ (exteriorPower_eq_bot_of_lt K (by omega)).le
  exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem L heven hbody)

/-- Any `Fin n`-indexed family of `n > K` even elements of `ComplexGrassmannAlgebra K` with
vanishing scalar body has list product `0`. -/
theorem prod_fin_soul_eq_zero_of_gt {K n : ℕ} (δ : Fin n → ComplexGrassmannAlgebra K)
    (heven : ∀ j : Fin n, δ j ∈ grassmannGrading K 0)
    (hbody : ∀ j : Fin n, grassmannBody K (δ j) = 0) (hn : K < n) :
    (List.ofFn δ).prod = 0 := by
  refine prod_soul_eq_zero_of_length_gt (List.ofFn δ) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (by simpa using hn)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs; exact heven j
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs; exact hbody j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}

/-- Multivariable nilpotent Grassmann Taylor shift of `F : SchwartzSuperfunction E K` along
bosonic directions `b : Fin M → E` and even Grassmann displacements
`δ : Fin M → ↥(grassmannGrading K 0)`. -/
noncomputable def schwartzTaylorShift {M : ℕ} (F : SchwartzSuperfunction E K)
    (b : Fin M → E) (δ : Fin M → ↥(grassmannGrading K 0)) : SchwartzSuperfunction E K :=
  ∑ n ∈ Finset.range (K + 1), (n.factorial : ℂ)⁻¹ •
    ∑ α : Fin n → Fin M,
      (F.iteratedLineDerivOp (fun j ↦ b (α j))).mulGrassmannRight
        (List.ofFn fun j : Fin n ↦ (δ (α j) : ComplexGrassmannAlgebra K)).prod

/-- Definitional unfolding of `schwartzTaylorShift`. -/
theorem schwartzTaylorShift_def {M : ℕ} (F : SchwartzSuperfunction E K)
    (b : Fin M → E) (δ : Fin M → ↥(grassmannGrading K 0)) :
    schwartzTaylorShift F b δ =
      ∑ n ∈ Finset.range (K + 1), (n.factorial : ℂ)⁻¹ •
        ∑ α : Fin n → Fin M,
          (F.iteratedLineDerivOp (fun j ↦ b (α j))).mulGrassmannRight
            (List.ofFn fun j : Fin n ↦ (δ (α j) : ComplexGrassmannAlgebra K)).prod := by
  rw [schwartzTaylorShift]

/-- Pointwise evaluation of `schwartzTaylorShift F b δ` at `x : E`. -/
theorem eval_schwartzTaylorShift {M : ℕ} (F : SchwartzSuperfunction E K)
    (b : Fin M → E) (δ : Fin M → ↥(grassmannGrading K 0)) (x : E) :
    (schwartzTaylorShift F b δ).eval x =
      ∑ n ∈ Finset.range (K + 1), (n.factorial : ℂ)⁻¹ •
        ∑ α : Fin n → Fin M,
          (∑ S : Finset (Fin (2 * K)),
            (iteratedFDeriv ℝ n (F.coeff S) x (fun j ↦ b (α j))) •
              (grassmannBasis K).ExteriorAlgebra S) *
            (List.ofFn fun j : Fin n ↦ (δ (α j) : ComplexGrassmannAlgebra K)).prod := by
  rw [schwartzTaylorShift_def, SchwartzSuperfunction.eval_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [SchwartzSuperfunction.eval_smul, SchwartzSuperfunction.eval_sum]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [SchwartzSuperfunction.eval_mulGrassmannRight, SchwartzSuperfunction.eval_def]; congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [SchwartzSuperfunction.iteratedLineDerivOp_coeff,
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

/-- Zero Grassmann displacement leaves `F` unchanged. -/
@[simp]
theorem schwartzTaylorShift_zero {M : ℕ} (F : SchwartzSuperfunction E K) (b : Fin M → E) :
    schwartzTaylorShift F b 0 = F := by
  rw [schwartzTaylorShift_def, Finset.sum_eq_single 0]
  · simp [Finset.univ_unique]
  · intro n _ hn0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    suffices hinner : ∑ α : Fin (m + 1) → Fin M,
        (F.iteratedLineDerivOp (fun j ↦ b (α j))).mulGrassmannRight
          (List.ofFn fun j : Fin (m + 1) ↦
            ((0 : Fin M → ↥(grassmannGrading K 0)) (α j) : ComplexGrassmannAlgebra K)).prod = 0 by
      rw [hinner, smul_zero]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hprod : (List.ofFn fun j : Fin (m + 1) ↦
        ((0 : Fin M → ↥(grassmannGrading K 0)) (α j) : ComplexGrassmannAlgebra K)).prod = 0 :=
      List.prod_eq_zero (List.mem_ofFn.mpr ⟨(0 : Fin (m + 1)), rfl⟩)
    rw [hprod, SchwartzSuperfunction.mulGrassmannRight_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h

/-- Invariance of the Berezin-Lebesgue integral under Grassmann Taylor shifts. -/
theorem berezinLebesgueIntegral_schwartzTaylorShift_eq [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {M : ℕ} (F : SchwartzSuperfunction E K) (b : Fin M → E)
    (δ : Fin M → ↥(grassmannGrading K 0)) :
    berezinLebesgueIntegral μ (schwartzTaylorShift F b δ) =
      berezinLebesgueIntegral μ F := by
  rw [schwartzTaylorShift_def, berezinLebesgueIntegral_sum, Finset.sum_eq_single 0]
  · simp [Finset.univ_unique]
  · intro n _ hn0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [berezinLebesgueIntegral_smul, berezinLebesgueIntegral_sum, Finset.sum_eq_zero, mul_zero]
    intro α _
    rw [SchwartzSuperfunction.iteratedLineDerivOp_succ_left,
      ← SchwartzSuperfunction.lineDerivOp_mulGrassmannRight,
      berezinLebesgueIntegral_lineDerivOp_eq_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h

end NilpotentTaylorShift

end PaperLib.Superalgebra
