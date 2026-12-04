module

public import PaperLib.Geometry.Manifold.OsculatorBundle.Functor
public import PaperLib.Geometry.Finsler.Cartan

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Nonlinear Connections, Adapted Frames, Lie Brackets, and Finsler Prolongation on `Osc2`

Local differential calculus and nonlinear connection geometry on the coordinate model
`Osc2Coord n = EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`
of the second-order osculator bundle `Osc2`, together with the canonical prolongation of a smooth
Finsler metric to a nonlinear connection on `Osc2`.

## Main declarations

- **Coordinate calculus**: `Osc2Coord`, `basisX`, `basisY1`, `basisY2`, `partialX`, `partialY1`,
  `partialY2`, `fderiv_eq_sum_partials`, linearity/Leibniz/coordinate rules, and all six Schwarz
  commutativity theorems (`partialX_partialX_comm` through `partialY1_partialY2_comm`).
- **Nonlinear connections & splitting**: `NonlinearConnection`, `NonlinearConnection.zero`,
  `primalN1`, `primalN2`, `dualM2_eq_primalN2_add`, `adaptedH`, `adaptedV1`, `adaptedV2`,
  `cobasisX`, `cobasisY1`, `cobasisY2`, all nine duality pairings, `twoTangentStruct_adaptedH`,
  `twoTangentStruct_adaptedV1`, `twoTangentStruct_adaptedV2`, `decomp_adapted`,
  `decomp_adapted_unique`, `horizDist`, `vertDist1`, `vertDist2`,
  `horizDist_map_twoTangentStruct`, `iSupIndep_splitting`, and `sup_splitting_eq_top`.
- **Adapted derivatives & Lie brackets**: `derivH`, `derivV1`, `derivV2`,
  `fderiv_eq_adapted_cobasis`, `NonlinearConnection.DifferentiableAt`, the seven Miron–Atanasiu
  non-holonomy coefficients (`nonholR01`, `nonholR02`, `nonholB11`, `nonholB12`, `nonholP12`,
  `nonholB22`, `nonholR12`), and all six commutator theorems (`derivH_comm`,
  `derivH_derivV1_comm`, `derivH_derivV2_comm`, `derivV1_derivV2_comm`, `derivV1_comm`,
  `derivV2_comm`).
- **Finsler prolongation**: `finslerChristoffel`, `sprayCoeff_eq_half_finslerChristoffel`,
  `semisprayOp`, `finslerNonlinearConnection`, `finslerNonlinearConnection_euclidean_eq_zero`,
  and `finslerNonlinearConnection_differentiableAt`.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix.Norms.Operator

namespace PaperLib.Manifold.Osc2

/-! ### 1. Local Coordinate Calculus on `Osc2Coord n` -/

section CoordCalculus
/-- Local coordinate model space `ℝⁿ × ℝⁿ × ℝⁿ` of the second-order osculator bundle `Osc2`,
encoding `(x, y⁽¹⁾, y⁽²⁾)`. -/
abbrev Osc2Coord (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- Standard base coordinate vector `∂ / ∂x^a` in `Osc2Coord n`. -/
noncomputable def basisX (a : Fin n) : Osc2Coord n := (EuclideanSpace.single a 1, 0, 0)
/-- Defining formula for `PaperLib.Manifold.Osc2.basisX`. -/
theorem basisX_def (a : Fin n) : basisX a = (EuclideanSpace.single a 1, 0, 0) := by rfl
@[simp, grind =] theorem basisX_fst (a : Fin n) : (basisX a).1 = EuclideanSpace.single a 1 := by rfl
@[simp, grind =] theorem basisX_snd_fst (a : Fin n) : (basisX a).2.1 = 0 := by rfl
@[simp, grind =] theorem basisX_snd_snd (a : Fin n) : (basisX a).2.2 = 0 := by rfl

/-- Standard first-velocity coordinate vector `∂ / ∂y⁽¹⁾^a` in `Osc2Coord n`. -/
noncomputable def basisY1 (a : Fin n) : Osc2Coord n := (0, EuclideanSpace.single a 1, 0)
/-- Defining formula for `PaperLib.Manifold.Osc2.basisY1`. -/
theorem basisY1_def (a : Fin n) : basisY1 a = (0, EuclideanSpace.single a 1, 0) := by rfl
@[simp, grind =] theorem basisY1_fst (a : Fin n) : (basisY1 a).1 = 0 := by rfl
@[simp, grind =] theorem basisY1_snd_fst (a : Fin n) :
    (basisY1 a).2.1 = EuclideanSpace.single a 1 := by rfl
@[simp, grind =] theorem basisY1_snd_snd (a : Fin n) : (basisY1 a).2.2 = 0 := by rfl

/-- Standard second-velocity coordinate vector `∂ / ∂y⁽²⁾^a` in `Osc2Coord n`. -/
noncomputable def basisY2 (a : Fin n) : Osc2Coord n := (0, 0, EuclideanSpace.single a 1)
/-- Defining formula for `PaperLib.Manifold.Osc2.basisY2`. -/
theorem basisY2_def (a : Fin n) : basisY2 a = (0, 0, EuclideanSpace.single a 1) := by rfl
@[simp, grind =] theorem basisY2_fst (a : Fin n) : (basisY2 a).1 = 0 := by rfl
@[simp, grind =] theorem basisY2_snd_fst (a : Fin n) : (basisY2 a).2.1 = 0 := by rfl
@[simp, grind =] theorem basisY2_snd_snd (a : Fin n) :
    (basisY2 a).2.2 = EuclideanSpace.single a 1 := by rfl

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ a : Fin n, v a • EuclideanSpace.single a (1 : ℝ) := by
  ext c; simp [EuclideanSpace.single, Pi.single_apply]
private lemma sum_smul_single_apply (f : Fin n → ℝ) (c : Fin n) :
    (∑ a : Fin n, f a • EuclideanSpace.single a (1 : ℝ)) c = f c := by
  simp [EuclideanSpace.single, Pi.single_apply]

/-- Standard coordinate basis expansion of any vector `V : Osc2Coord n`. -/
theorem osc2Coord_eq_sum_basis (V : Osc2Coord n) :
    V = ∑ a : Fin n, V.1 a • basisX a + ∑ a : Fin n, V.2.1 a • basisY1 a +
      ∑ a : Fin n, V.2.2 a • basisY2 a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum, ← euclideanSpace_eq_sum_single]
  · simp [Prod.snd_sum, Prod.fst_sum, ← euclideanSpace_eq_sum_single]
  · simp [Prod.snd_sum, ← euclideanSpace_eq_sum_single]

/-- Action of `twoTangentStruct` on `basisX a`. -/
theorem twoTangentStruct_basisX (a : Fin n) :
    twoTangentStruct (EuclideanSpace ℝ (Fin n)) (basisX a) = basisY1 a := by rfl
/-- Action of `twoTangentStruct` on `basisY1 a`. -/
theorem twoTangentStruct_basisY1 (a : Fin n) :
    twoTangentStruct (EuclideanSpace ℝ (Fin n)) (basisY1 a) = basisY2 a := by rfl
/-- Action of `twoTangentStruct` on `basisY2 a`. -/
theorem twoTangentStruct_basisY2 (a : Fin n) :
    twoTangentStruct (EuclideanSpace ℝ (Fin n)) (basisY2 a) = 0 := by rfl

/-- Base coordinate partial derivative `∂f / ∂x^a` at `q : Osc2Coord n`. -/
noncomputable def partialX (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) : ℝ :=
  fderiv ℝ f q (basisX a)
/-- Defining formula for `PaperLib.Manifold.Osc2.partialX`. -/
theorem partialX_def (f : Osc2Coord n → ℝ) (q : Osc2Coord n) :
    partialX f q = fun a ↦ fderiv ℝ f q (basisX a) := by rfl
@[simp, grind =] theorem partialX_apply (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    partialX f q a = fderiv ℝ f q (basisX a) := by rfl

/-- First-velocity coordinate partial derivative `∂f / ∂y⁽¹⁾^a` at `q : Osc2Coord n`. -/
noncomputable def partialY1 (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) : ℝ :=
  fderiv ℝ f q (basisY1 a)
/-- Defining formula for `PaperLib.Manifold.Osc2.partialY1`. -/
theorem partialY1_def (f : Osc2Coord n → ℝ) (q : Osc2Coord n) :
    partialY1 f q = fun a ↦ fderiv ℝ f q (basisY1 a) := by rfl
@[simp, grind =] theorem partialY1_apply (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    partialY1 f q a = fderiv ℝ f q (basisY1 a) := by rfl

/-- Second-velocity coordinate partial derivative `∂f / ∂y⁽²⁾^a` at `q : Osc2Coord n`. -/
noncomputable def partialY2 (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) : ℝ :=
  fderiv ℝ f q (basisY2 a)
/-- Defining formula for `PaperLib.Manifold.Osc2.partialY2`. -/
theorem partialY2_def (f : Osc2Coord n → ℝ) (q : Osc2Coord n) :
    partialY2 f q = fun a ↦ fderiv ℝ f q (basisY2 a) := by rfl
@[simp, grind =] theorem partialY2_apply (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    partialY2 f q a = fderiv ℝ f q (basisY2 a) := by rfl

/-- Expansion of `fderiv ℝ f q V` into coordinate partial derivatives. -/
theorem fderiv_eq_sum_partials (f : Osc2Coord n → ℝ) (q V : Osc2Coord n) :
    fderiv ℝ f q V = ∑ a : Fin n, partialX f q a * V.1 a +
      ∑ a : Fin n, partialY1 f q a * V.2.1 a + ∑ a : Fin n, partialY2 f q a * V.2.2 a := by
  conv_lhs => rw [osc2Coord_eq_sum_basis V]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, partialX_apply, partialY1_apply,
    partialY2_apply]
  congr 1 <;> [congr 1; skip] <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma fderiv_dir_const (c : ℝ) (q v : Osc2Coord n) :
    fderiv ℝ (fun _ : Osc2Coord n ↦ c) q v = 0 := by simp
private lemma fderiv_dir_add {f g : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (v : Osc2Coord n) :
    fderiv ℝ (fun p ↦ f p + g p) q v = fderiv ℝ f q v + fderiv ℝ g q v := by
  rw [fderiv_fun_add hf hg]; rfl
private lemma fderiv_dir_sub {f g : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (v : Osc2Coord n) :
    fderiv ℝ (fun p ↦ f p - g p) q v = fderiv ℝ f q v - fderiv ℝ g q v := by
  rw [fderiv_fun_sub hf hg]; rfl
private lemma fderiv_dir_const_mul {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (c : ℝ) (hf : DifferentiableAt ℝ f q) (v : Osc2Coord n) :
    fderiv ℝ (fun p ↦ c * f p) q v = c * fderiv ℝ f q v := by
  rw [fderiv_const_mul hf]; rfl
private lemma fderiv_dir_sum {ι : Type*} (s : Finset ι) {F : ι → Osc2Coord n → ℝ}
    {q : Osc2Coord n} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) q) (v : Osc2Coord n) :
    fderiv ℝ (fun p ↦ ∑ i ∈ s, F i p) q v = ∑ i ∈ s, fderiv ℝ (F i) q v := by
  rw [fderiv_fun_sum hF, sum_apply]
private lemma fderiv_dir_mul {f g : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (v : Osc2Coord n) :
    fderiv ℝ (fun p ↦ f p * g p) q v = fderiv ℝ f q v * g q + f q * fderiv ℝ g q v := by
  rw [fderiv_fun_mul hf hg]; simp only [add_apply, smul_apply, smul_eq_mul]; ring

section PartialRules
variable {f g : Osc2Coord n → ℝ} {q : Osc2Coord n}

/-- `partialX` vanishes on constant functions. -/
theorem partialX_const (c : ℝ) (q : Osc2Coord n) (a : Fin n) :
    partialX (fun _ ↦ c) q a = 0 := fderiv_dir_const c q _
/-- Additivity of `partialX`. -/
theorem partialX_add (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    partialX (fun p ↦ f p + g p) q a = partialX f q a + partialX g q a := fderiv_dir_add hf hg _
/-- Subtractivity of `partialX`. -/
theorem partialX_sub (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    partialX (fun p ↦ f p - g p) q a = partialX f q a - partialX g q a := fderiv_dir_sub hf hg _
/-- Scalar homogeneity of `partialX`. -/
theorem partialX_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f q) (a : Fin n) :
    partialX (fun p ↦ c * f p) q a = c * partialX f q a := fderiv_dir_const_mul c hf _
/-- Finite-sum linearity of `partialX`. -/
theorem partialX_sum {ι : Type*} (s : Finset ι) {F : ι → Osc2Coord n → ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) q) (a : Fin n) :
    partialX (fun p ↦ ∑ i ∈ s, F i p) q a = ∑ i ∈ s, partialX (F i) q a := fderiv_dir_sum s hF _
/-- Leibniz product rule for `partialX`. -/
theorem partialX_mul (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    partialX (fun p ↦ f p * g p) q a = partialX f q a * g q + f q * partialX g q a :=
  fderiv_dir_mul hf hg _
/-- `partialY1` vanishes on constant functions. -/
theorem partialY1_const (c : ℝ) (q : Osc2Coord n) (a : Fin n) :
    partialY1 (fun _ ↦ c) q a = 0 := fderiv_dir_const c q _
/-- Additivity of `partialY1`. -/
theorem partialY1_add (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    partialY1 (fun p ↦ f p + g p) q a = partialY1 f q a + partialY1 g q a := fderiv_dir_add hf hg _
/-- Subtractivity of `partialY1`. -/
theorem partialY1_sub (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    partialY1 (fun p ↦ f p - g p) q a = partialY1 f q a - partialY1 g q a := fderiv_dir_sub hf hg _
/-- Scalar homogeneity of `partialY1`. -/
theorem partialY1_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f q) (a : Fin n) :
    partialY1 (fun p ↦ c * f p) q a = c * partialY1 f q a := fderiv_dir_const_mul c hf _
/-- Finite-sum linearity of `partialY1`. -/
theorem partialY1_sum {ι : Type*} (s : Finset ι) {F : ι → Osc2Coord n → ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) q) (a : Fin n) :
    partialY1 (fun p ↦ ∑ i ∈ s, F i p) q a = ∑ i ∈ s, partialY1 (F i) q a := fderiv_dir_sum s hF _
/-- Leibniz product rule for `partialY1`. -/
theorem partialY1_mul (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    partialY1 (fun p ↦ f p * g p) q a = partialY1 f q a * g q + f q * partialY1 g q a :=
  fderiv_dir_mul hf hg _
/-- `partialY2` vanishes on constant functions. -/
theorem partialY2_const (c : ℝ) (q : Osc2Coord n) (a : Fin n) :
    partialY2 (fun _ ↦ c) q a = 0 := fderiv_dir_const c q _
/-- Additivity of `partialY2`. -/
theorem partialY2_add (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    partialY2 (fun p ↦ f p + g p) q a = partialY2 f q a + partialY2 g q a := fderiv_dir_add hf hg _
/-- Subtractivity of `partialY2`. -/
theorem partialY2_sub (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    partialY2 (fun p ↦ f p - g p) q a = partialY2 f q a - partialY2 g q a := fderiv_dir_sub hf hg _
/-- Scalar homogeneity of `partialY2`. -/
theorem partialY2_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f q) (a : Fin n) :
    partialY2 (fun p ↦ c * f p) q a = c * partialY2 f q a := fderiv_dir_const_mul c hf _
/-- Finite-sum linearity of `partialY2`. -/
theorem partialY2_sum {ι : Type*} (s : Finset ι) {F : ι → Osc2Coord n → ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) q) (a : Fin n) :
    partialY2 (fun p ↦ ∑ i ∈ s, F i p) q a = ∑ i ∈ s, partialY2 (F i) q a := fderiv_dir_sum s hF _
/-- Leibniz product rule for `partialY2`. -/
theorem partialY2_mul (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    partialY2 (fun p ↦ f p * g p) q a = partialY2 f q a * g q + f q * partialY2 g q a :=
  fderiv_dir_mul hf hg _
end PartialRules

private noncomputable def coordXCLM (c : Fin n) : Osc2Coord n →L[ℝ] ℝ :=
  (EuclideanSpace.proj c).comp (ContinuousLinearMap.fst ℝ _ _)
private noncomputable def coordY1CLM (c : Fin n) : Osc2Coord n →L[ℝ] ℝ :=
  (EuclideanSpace.proj c).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
private noncomputable def coordY2CLM (c : Fin n) : Osc2Coord n →L[ℝ] ℝ :=
  (EuclideanSpace.proj c).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
private lemma fderiv_coordX (c : Fin n) (q : Osc2Coord n) :
    fderiv ℝ (fun p : Osc2Coord n ↦ p.1 c) q = coordXCLM c := (coordXCLM c).hasFDerivAt.fderiv
private lemma fderiv_coordY1 (c : Fin n) (q : Osc2Coord n) :
    fderiv ℝ (fun p : Osc2Coord n ↦ p.2.1 c) q = coordY1CLM c := (coordY1CLM c).hasFDerivAt.fderiv
private lemma fderiv_coordY2 (c : Fin n) (q : Osc2Coord n) :
    fderiv ℝ (fun p : Osc2Coord n ↦ p.2.2 c) q = coordY2CLM c := (coordY2CLM c).hasFDerivAt.fderiv

/-- Coordinate evaluation `∂x^c / ∂x^a = δ^c_a`. -/
theorem partialX_coordX (q : Osc2Coord n) (a c : Fin n) :
    partialX (fun p ↦ p.1 c) q a = if a = c then 1 else 0 := by
  rw [partialX_apply, fderiv_coordX]; simp [coordXCLM, EuclideanSpace.single, eq_comm]
/-- Coordinate evaluation `∂y⁽¹⁾^c / ∂x^a = 0`. -/
theorem partialX_coordY1 (q : Osc2Coord n) (a c : Fin n) :
    partialX (fun p ↦ p.2.1 c) q a = 0 := by rw [partialX_apply, fderiv_coordY1]; simp [coordY1CLM]
/-- Coordinate evaluation `∂y⁽²⁾^c / ∂x^a = 0`. -/
theorem partialX_coordY2 (q : Osc2Coord n) (a c : Fin n) :
    partialX (fun p ↦ p.2.2 c) q a = 0 := by rw [partialX_apply, fderiv_coordY2]; simp [coordY2CLM]
/-- Coordinate evaluation `∂x^c / ∂y⁽¹⁾^a = 0`. -/
theorem partialY1_coordX (q : Osc2Coord n) (a c : Fin n) :
    partialY1 (fun p ↦ p.1 c) q a = 0 := by rw [partialY1_apply, fderiv_coordX]; simp [coordXCLM]
/-- Coordinate evaluation `∂y⁽¹⁾^c / ∂y⁽¹⁾^a = δ^c_a`. -/
theorem partialY1_coordY1 (q : Osc2Coord n) (a c : Fin n) :
    partialY1 (fun p ↦ p.2.1 c) q a = if a = c then 1 else 0 := by
  rw [partialY1_apply, fderiv_coordY1]; simp [coordY1CLM, EuclideanSpace.single, eq_comm]
/-- Coordinate evaluation `∂y⁽²⁾^c / ∂y⁽¹⁾^a = 0`. -/
theorem partialY1_coordY2 (q : Osc2Coord n) (a c : Fin n) :
    partialY1 (fun p ↦ p.2.2 c) q a = 0 := by
  rw [partialY1_apply, fderiv_coordY2]; simp [coordY2CLM]
/-- Coordinate evaluation `∂x^c / ∂y⁽²⁾^a = 0`. -/
theorem partialY2_coordX (q : Osc2Coord n) (a c : Fin n) :
    partialY2 (fun p ↦ p.1 c) q a = 0 := by rw [partialY2_apply, fderiv_coordX]; simp [coordXCLM]
/-- Coordinate evaluation `∂y⁽¹⁾^c / ∂y⁽²⁾^a = 0`. -/
theorem partialY2_coordY1 (q : Osc2Coord n) (a c : Fin n) :
    partialY2 (fun p ↦ p.2.1 c) q a = 0 := by
  rw [partialY2_apply, fderiv_coordY1]; simp [coordY1CLM]
/-- Coordinate evaluation `∂y⁽²⁾^c / ∂y⁽²⁾^a = δ^c_a`. -/
theorem partialY2_coordY2 (q : Osc2Coord n) (a c : Fin n) :
    partialY2 (fun p ↦ p.2.2 c) q a = if a = c then 1 else 0 := by
  rw [partialY2_apply, fderiv_coordY2]; simp [coordY2CLM, EuclideanSpace.single, eq_comm]

private lemma fderiv_dir_comm_const {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hf : ContDiffAt ℝ 2 f q) (u v : Osc2Coord n) :
    fderiv ℝ (fun p ↦ fderiv ℝ f p u) q v = fderiv ℝ (fun p ↦ fderiv ℝ f p v) q u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun p ↦ fderiv ℝ f p u) q v = fderiv ℝ (fderiv ℝ f) q v u :=
    DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp q hd.hasFDerivAt).fderiv v
  have h2 : fderiv ℝ (fun p ↦ fderiv ℝ f p v) q u = fderiv ℝ (fderiv ℝ f) q u v :=
    DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q hd.hasFDerivAt).fderiv u
  rw [h1, h2]; exact (hf.isSymmSndFDerivAt (by simp)).eq v u

section Schwarz
variable {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
/-- Schwarz symmetry: `∂/∂x^a (∂f/∂x^b) = ∂/∂x^b (∂f/∂x^a)` for `C^2` functions. -/
theorem partialX_partialX_comm (hf : ContDiffAt ℝ 2 f q) (a b : Fin n) :
    partialX (fun p ↦ partialX f p b) q a = partialX (fun p ↦ partialX f p a) q b :=
  fderiv_dir_comm_const hf (basisX b) (basisX a)
/-- Schwarz symmetry: `∂/∂y⁽¹⁾^a (∂f/∂y⁽¹⁾^b) = ∂/∂y⁽¹⁾^b (∂f/∂y⁽¹⁾^a)` for `C^2` functions. -/
theorem partialY1_partialY1_comm (hf : ContDiffAt ℝ 2 f q) (a b : Fin n) :
    partialY1 (fun p ↦ partialY1 f p b) q a = partialY1 (fun p ↦ partialY1 f p a) q b :=
  fderiv_dir_comm_const hf (basisY1 b) (basisY1 a)
/-- Schwarz symmetry: `∂/∂y⁽²⁾^a (∂f/∂y⁽²⁾^b) = ∂/∂y⁽²⁾^b (∂f/∂y⁽²⁾^a)` for `C^2` functions. -/
theorem partialY2_partialY2_comm (hf : ContDiffAt ℝ 2 f q) (a b : Fin n) :
    partialY2 (fun p ↦ partialY2 f p b) q a = partialY2 (fun p ↦ partialY2 f p a) q b :=
  fderiv_dir_comm_const hf (basisY2 b) (basisY2 a)
/-- Schwarz symmetry: `∂/∂x^a (∂f/∂y⁽¹⁾^b) = ∂/∂y⁽¹⁾^b (∂f/∂x^a)` for `C^2` functions. -/
theorem partialX_partialY1_comm (hf : ContDiffAt ℝ 2 f q) (a b : Fin n) :
    partialX (fun p ↦ partialY1 f p b) q a = partialY1 (fun p ↦ partialX f p a) q b :=
  fderiv_dir_comm_const hf (basisY1 b) (basisX a)
/-- Schwarz symmetry: `∂/∂x^a (∂f/∂y⁽²⁾^b) = ∂/∂y⁽²⁾^b (∂f/∂x^a)` for `C^2` functions. -/
theorem partialX_partialY2_comm (hf : ContDiffAt ℝ 2 f q) (a b : Fin n) :
    partialX (fun p ↦ partialY2 f p b) q a = partialY2 (fun p ↦ partialX f p a) q b :=
  fderiv_dir_comm_const hf (basisY2 b) (basisX a)
/-- Schwarz symmetry: `∂/∂y⁽¹⁾^a (∂f/∂y⁽²⁾^b) = ∂/∂y⁽²⁾^b (∂f/∂y⁽¹⁾^a)` for `C^2` functions. -/
theorem partialY1_partialY2_comm (hf : ContDiffAt ℝ 2 f q) (a b : Fin n) :
    partialY1 (fun p ↦ partialY2 f p b) q a = partialY2 (fun p ↦ partialY1 f p a) q b :=
  fderiv_dir_comm_const hf (basisY2 b) (basisY1 a)
end Schwarz

end CoordCalculus

/-! ### 2. Nonlinear Connection, Adapted Basis, Adapted Cobasis, and Direct-Sum Splitting -/

section ConnectionStructure

/-- Local coordinate data of a nonlinear connection on `Osc2`, parameterized by its dual
coefficients `dualM1 q a b` (`M_{(1)b}^a`) and `dualM2 q a b` (`M_{(2)b}^a`). -/
@[ext]
structure NonlinearConnection (n : ℕ) where
  /-- First dual coefficient `M_{(1)b}^a(q)`. -/
  dualM1 : Osc2Coord n → Fin n → Fin n → ℝ
  /-- Second dual coefficient `M_{(2)b}^a(q)`. -/
  dualM2 : Osc2Coord n → Fin n → Fin n → ℝ

variable {n : ℕ}

/-- The trivial (flat) nonlinear connection with identically zero dual coefficients. -/
def NonlinearConnection.zero (n : ℕ) : NonlinearConnection n where
  dualM1 _ _ _ := 0
  dualM2 _ _ _ := 0
/-- Defining formula for `NonlinearConnection.zero`. -/
theorem NonlinearConnection.zero_def (n : ℕ) :
    NonlinearConnection.zero n = ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ 0⟩ := by rfl
@[simp, grind =] theorem NonlinearConnection.zero_dualM1 (q : Osc2Coord n) (a b : Fin n) :
    (NonlinearConnection.zero n).dualM1 q a b = 0 := by rfl
@[simp, grind =] theorem NonlinearConnection.zero_dualM2 (q : Osc2Coord n) (a b : Fin n) :
    (NonlinearConnection.zero n).dualM2 q a b = 0 := by rfl

/-- Adapted second-vertical basis vector `∂ / ∂y⁽²⁾^a` in `Osc2Coord n`. -/
noncomputable def adaptedV2 (a : Fin n) : Osc2Coord n := basisY2 a
/-- Defining formula for `PaperLib.Manifold.Osc2.adaptedV2`. -/
theorem adaptedV2_def (a : Fin n) : adaptedV2 a = basisY2 a := by rfl
@[simp, grind =] theorem adaptedV2_fst (a : Fin n) : (adaptedV2 a).1 = 0 := by rfl
@[simp, grind =] theorem adaptedV2_snd_fst (a : Fin n) : (adaptedV2 a).2.1 = 0 := by rfl
@[simp, grind =] theorem adaptedV2_snd_snd (a : Fin n) :
    (adaptedV2 a).2.2 = EuclideanSpace.single a 1 := by rfl

/-- Base adapted cobasis 1-form `dx^a : Osc2Coord n →L[ℝ] ℝ`. -/
noncomputable def cobasisX (a : Fin n) : Osc2Coord n →L[ℝ] ℝ := coordXCLM a
/-- Defining formula for `PaperLib.Manifold.Osc2.cobasisX`. -/
theorem cobasisX_def (a : Fin n) :
    cobasisX a = (EuclideanSpace.proj a).comp (ContinuousLinearMap.fst ℝ _ _) := by rfl
@[simp, grind =] theorem cobasisX_apply (a : Fin n) (V : Osc2Coord n) :
    cobasisX a V = V.1 a := by rfl

/-- Duality pairing `⟨dx^a, ∂/∂y⁽²⁾^b⟩ = 0`. -/
theorem cobasisX_adaptedV2 (a b : Fin n) : cobasisX a (adaptedV2 b) = 0 := by simp
/-- The 2-tangent structure `J` annihilates `∂/∂y⁽²⁾^a`. -/
theorem twoTangentStruct_adaptedV2 (a : Fin n) :
    twoTangentStruct (EuclideanSpace ℝ (Fin n)) (adaptedV2 a) = 0 := twoTangentStruct_basisY2 a

/-- Second vertical distribution `V₂ = span {∂/∂y⁽²⁾^a}` in `Osc2Coord n`. -/
noncomputable def vertDist2 (n : ℕ) : Submodule ℝ (Osc2Coord n) :=
  Submodule.span ℝ (Set.range (adaptedV2 (n := n)))
/-- Defining formula for `PaperLib.Manifold.Osc2.vertDist2`. -/
theorem vertDist2_def (n : ℕ) :
    vertDist2 n = Submodule.span ℝ (Set.range (adaptedV2 (n := n))) := by rfl

namespace NonlinearConnection
variable (N : NonlinearConnection n) (q : Osc2Coord n)

/-- First primal coefficient `N_{(1)b}^a(q) = M_{(1)b}^a(q)`. -/
def primalN1 (a b : Fin n) : ℝ := N.dualM1 q a b
/-- Defining formula for `NonlinearConnection.primalN1`. -/
theorem primalN1_def (a : Fin n) : N.primalN1 q a = fun b ↦ N.dualM1 q a b := by rfl
@[simp, grind =] theorem primalN1_apply (a b : Fin n) : N.primalN1 q a b = N.dualM1 q a b := by rfl

/-- Second primal coefficient `N_{(2)b}^a(q) = M_{(2)b}^a(q) - ∑_c M_{(1)c}^a(q) M_{(1)b}^c(q)`. -/
def primalN2 (a b : Fin n) : ℝ :=
  N.dualM2 q a b - ∑ c : Fin n, N.dualM1 q a c * N.dualM1 q c b
/-- Defining formula for `NonlinearConnection.primalN2`. -/
theorem primalN2_def (a : Fin n) :
    N.primalN2 q a = fun b ↦ N.dualM2 q a b - ∑ c : Fin n, N.dualM1 q a c * N.dualM1 q c b := by
  rfl
@[simp, grind =] theorem primalN2_apply (a b : Fin n) :
    N.primalN2 q a b = N.dualM2 q a b - ∑ c : Fin n, N.dualM1 q a c * N.dualM1 q c b := by rfl

/-- Inversion relation expressing `dualM2` in terms of `primalN2` and `primalN1`. -/
theorem dualM2_eq_primalN2_add (a b : Fin n) :
    N.dualM2 q a b = N.primalN2 q a b + ∑ c : Fin n, N.primalN1 q a c * N.primalN1 q c b := by
  simp [primalN1_apply, primalN2_apply]

/-- Adapted horizontal basis vector `δ / δx^a` at `q`. -/
noncomputable def adaptedH (a : Fin n) : Osc2Coord n :=
  basisX a - ∑ b : Fin n, N.primalN1 q b a • basisY1 b - ∑ b : Fin n, N.primalN2 q b a • basisY2 b
/-- Defining formula for `NonlinearConnection.adaptedH`. -/
theorem adaptedH_def (a : Fin n) :
    N.adaptedH q a = basisX a - ∑ b : Fin n, N.primalN1 q b a • basisY1 b -
      ∑ b : Fin n, N.primalN2 q b a • basisY2 b := by rfl
@[simp, grind =] theorem adaptedH_fst (a : Fin n) :
    (N.adaptedH q a).1 = EuclideanSpace.single a 1 := by simp [adaptedH_def, Prod.fst_sum]
@[simp, grind =] theorem adaptedH_snd_fst (a : Fin n) :
    (N.adaptedH q a).2.1 = -∑ b : Fin n, N.primalN1 q b a • EuclideanSpace.single b (1 : ℝ) := by
  simp [adaptedH_def, Prod.snd_sum, Prod.fst_sum]
@[simp, grind =] theorem adaptedH_snd_snd (a : Fin n) :
    (N.adaptedH q a).2.2 = -∑ b : Fin n, N.primalN2 q b a • EuclideanSpace.single b (1 : ℝ) := by
  simp [adaptedH_def, Prod.snd_sum]

/-- Adapted first-vertical basis vector `δ / δy⁽¹⁾^a` at `q`. -/
noncomputable def adaptedV1 (a : Fin n) : Osc2Coord n :=
  basisY1 a - ∑ b : Fin n, N.primalN1 q b a • basisY2 b
/-- Defining formula for `NonlinearConnection.adaptedV1`. -/
theorem adaptedV1_def (a : Fin n) :
    N.adaptedV1 q a = basisY1 a - ∑ b : Fin n, N.primalN1 q b a • basisY2 b := by rfl
@[simp, grind =] theorem adaptedV1_fst (a : Fin n) : (N.adaptedV1 q a).1 = 0 := by
  simp [adaptedV1_def, Prod.fst_sum]
@[simp, grind =] theorem adaptedV1_snd_fst (a : Fin n) :
    (N.adaptedV1 q a).2.1 = EuclideanSpace.single a 1 := by
  simp [adaptedV1_def, Prod.snd_sum, Prod.fst_sum]
@[simp, grind =] theorem adaptedV1_snd_snd (a : Fin n) :
    (N.adaptedV1 q a).2.2 = -∑ b : Fin n, N.primalN1 q b a • EuclideanSpace.single b (1 : ℝ) := by
  simp [adaptedV1_def, Prod.snd_sum]

/-- First adapted vertical cobasis 1-form `δy⁽¹⁾^a : Osc2Coord n →L[ℝ] ℝ`. -/
noncomputable def cobasisY1 (a : Fin n) : Osc2Coord n →L[ℝ] ℝ :=
  coordY1CLM a + ∑ b : Fin n, N.dualM1 q a b • coordXCLM b
/-- Defining formula for `NonlinearConnection.cobasisY1`. -/
theorem cobasisY1_def (a : Fin n) :
    N.cobasisY1 q a = (EuclideanSpace.proj a).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
      ∑ b : Fin n, N.dualM1 q a b • cobasisX b := by rfl
@[simp, grind =] theorem cobasisY1_apply (a : Fin n) (V : Osc2Coord n) :
    N.cobasisY1 q a V = V.2.1 a + ∑ b : Fin n, N.dualM1 q a b * V.1 b := by
  simp [cobasisY1_def, smul_eq_mul]

/-- Second adapted vertical cobasis 1-form `δy⁽²⁾^a : Osc2Coord n →L[ℝ] ℝ`. -/
noncomputable def cobasisY2 (a : Fin n) : Osc2Coord n →L[ℝ] ℝ :=
  coordY2CLM a + ∑ b : Fin n, N.dualM1 q a b • coordY1CLM b +
    ∑ b : Fin n, N.dualM2 q a b • coordXCLM b
/-- Defining formula for `NonlinearConnection.cobasisY2`. -/
theorem cobasisY2_def (a : Fin n) :
    N.cobasisY2 q a = (EuclideanSpace.proj a).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
      ∑ b : Fin n, N.dualM1 q a b • ((EuclideanSpace.proj b).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
      ∑ b : Fin n, N.dualM2 q a b • cobasisX b := by rfl
@[simp, grind =] theorem cobasisY2_apply (a : Fin n) (V : Osc2Coord n) :
    N.cobasisY2 q a V =
      V.2.2 a + ∑ b : Fin n, N.dualM1 q a b * V.2.1 b + ∑ b : Fin n, N.dualM2 q a b * V.1 b := by
  simp [cobasisY2_def, smul_eq_mul]

/-- Duality pairing `⟨dx^a, δ/δx^b⟩ = δ^a_b`. -/
theorem cobasisX_adaptedH (a b : Fin n) :
    cobasisX a (N.adaptedH q b) = if a = b then 1 else 0 := by simp [EuclideanSpace.single]
/-- Duality pairing `⟨dx^a, δ/δy⁽¹⁾^b⟩ = 0`. -/
theorem cobasisX_adaptedV1 (a b : Fin n) : cobasisX a (N.adaptedV1 q b) = 0 := by simp
/-- Duality pairing `⟨δy⁽¹⁾^a, δ/δx^b⟩ = 0`. -/
theorem cobasisY1_adaptedH (a b : Fin n) : N.cobasisY1 q a (N.adaptedH q b) = 0 := by
  simp [sum_smul_single_apply, EuclideanSpace.single]
/-- Duality pairing `⟨δy⁽¹⁾^a, δ/δy⁽¹⁾^b⟩ = δ^a_b`. -/
theorem cobasisY1_adaptedV1 (a b : Fin n) :
    N.cobasisY1 q a (N.adaptedV1 q b) = if a = b then 1 else 0 := by simp [EuclideanSpace.single]
/-- Duality pairing `⟨δy⁽¹⁾^a, ∂/∂y⁽²⁾^b⟩ = 0`. -/
theorem cobasisY1_adaptedV2 (a b : Fin n) : N.cobasisY1 q a (adaptedV2 b) = 0 := by simp
/-- Duality pairing `⟨δy⁽²⁾^a, δ/δx^b⟩ = 0`. -/
theorem cobasisY2_adaptedH (a b : Fin n) : N.cobasisY2 q a (N.adaptedH q b) = 0 := by
  simp [sum_smul_single_apply, EuclideanSpace.single]; ring
/-- Duality pairing `⟨δy⁽²⁾^a, δ/δy⁽¹⁾^b⟩ = 0`. -/
theorem cobasisY2_adaptedV1 (a b : Fin n) : N.cobasisY2 q a (N.adaptedV1 q b) = 0 := by
  simp [sum_smul_single_apply, EuclideanSpace.single]
/-- Duality pairing `⟨δy⁽²⁾^a, ∂/∂y⁽²⁾^b⟩ = δ^a_b`. -/
theorem cobasisY2_adaptedV2 (a b : Fin n) :
    N.cobasisY2 q a (adaptedV2 b) = if a = b then 1 else 0 := by simp [EuclideanSpace.single]

/-- The 2-tangent structure `J` sends `δ/δx^a` to `δ/δy⁽¹⁾^a`. -/
theorem twoTangentStruct_adaptedH (a : Fin n) :
    twoTangentStruct (EuclideanSpace ℝ (Fin n)) (N.adaptedH q a) = N.adaptedV1 q a := by
  rw [adaptedH_def, adaptedV1_def]
  simp only [map_sub, map_sum, map_smul, twoTangentStruct_basisX, twoTangentStruct_basisY1,
    twoTangentStruct_basisY2, smul_zero, Finset.sum_const_zero, sub_zero]

/-- The 2-tangent structure `J` sends `δ/δy⁽¹⁾^a` to `∂/∂y⁽²⁾^a`. -/
theorem twoTangentStruct_adaptedV1 (a : Fin n) :
    twoTangentStruct (EuclideanSpace ℝ (Fin n)) (N.adaptedV1 q a) = adaptedV2 a := by
  rw [adaptedV1_def, adaptedV2_def]
  simp only [map_sub, map_sum, map_smul, twoTangentStruct_basisY1, twoTangentStruct_basisY2,
    smul_zero, Finset.sum_const_zero, sub_zero]

private lemma eq_of_cobasis_eq {V W : Osc2Coord n}
    (hX : ∀ a, cobasisX a V = cobasisX a W) (hY1 : ∀ a, N.cobasisY1 q a V = N.cobasisY1 q a W)
    (hY2 : ∀ a, N.cobasisY2 q a V = N.cobasisY2 q a W) : V = W := by
  have h1 : V.1 = W.1 := by ext a; exact hX a
  have h2 : V.2.1 = W.2.1 := by
    ext a; have h := hY1 a; simp only [cobasisY1_apply, h1] at h; linarith
  have h3 : V.2.2 = W.2.2 := by
    ext a; have h := hY2 a; simp only [cobasisY2_apply, h1, h2] at h; linarith
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Uniqueness of coordinates in the adapted basis `{δ/δx^a, δ/δy⁽¹⁾^a, ∂/∂y⁽²⁾^a}`. -/
theorem decomp_adapted_unique (V : Osc2Coord n) (α β γ : Fin n → ℝ)
    (hV : V = ∑ a : Fin n, α a • N.adaptedH q a + ∑ a : Fin n, β a • N.adaptedV1 q a +
      ∑ a : Fin n, γ a • adaptedV2 a) :
    (∀ a, α a = cobasisX a V) ∧ (∀ a, β a = N.cobasisY1 q a V) ∧
      (∀ a, γ a = N.cobasisY2 q a V) := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · have h := congrArg (cobasisX c) hV
    simp only [map_add, map_sum, map_smul, N.cobasisX_adaptedH, N.cobasisX_adaptedV1,
      cobasisX_adaptedV2, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero] at h
    exact h.symm
  · have h := congrArg (N.cobasisY1 q c) hV
    simp only [map_add, map_sum, map_smul, N.cobasisY1_adaptedH, N.cobasisY1_adaptedV1,
      N.cobasisY1_adaptedV2, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero] at h
    exact h.symm
  · have h := congrArg (N.cobasisY2 q c) hV
    simp only [map_add, map_sum, map_smul, N.cobasisY2_adaptedH, N.cobasisY2_adaptedV1,
      N.cobasisY2_adaptedV2, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add] at h
    exact h.symm

/-- Direct-sum expansion of any tangent vector `V : Osc2Coord n` in the adapted basis. -/
theorem decomp_adapted (V : Osc2Coord n) :
    V = ∑ a : Fin n, cobasisX a V • N.adaptedH q a +
      ∑ a : Fin n, N.cobasisY1 q a V • N.adaptedV1 q a +
      ∑ a : Fin n, N.cobasisY2 q a V • adaptedV2 a := by
  obtain ⟨hX, hY1, hY2⟩ := N.decomp_adapted_unique q _ (fun a ↦ cobasisX a V)
    (fun a ↦ N.cobasisY1 q a V) (fun a ↦ N.cobasisY2 q a V) rfl
  exact N.eq_of_cobasis_eq q hX hY1 hY2

/-- Horizontal distribution `N₀(q) = span {δ/δx^a}` at `q`. -/
noncomputable def horizDist : Submodule ℝ (Osc2Coord n) :=
  Submodule.span ℝ (Set.range (N.adaptedH q))
/-- Defining formula for `NonlinearConnection.horizDist`. -/
theorem horizDist_def : N.horizDist q = Submodule.span ℝ (Set.range (N.adaptedH q)) := by rfl

/-- First vertical distribution `N₁(q) = span {δ/δy⁽¹⁾^a}` at `q`. -/
noncomputable def vertDist1 : Submodule ℝ (Osc2Coord n) :=
  Submodule.span ℝ (Set.range (N.adaptedV1 q))
/-- Defining formula for `NonlinearConnection.vertDist1`. -/
theorem vertDist1_def : N.vertDist1 q = Submodule.span ℝ (Set.range (N.adaptedV1 q)) := by rfl

private lemma mem_span_range_iff_annihilated {v : Fin n → Osc2Coord n}
    {α β : Fin n → Osc2Coord n →L[ℝ] ℝ} (h1 : ∀ a b, α a (v b) = 0) (h2 : ∀ a b, β a (v b) = 0)
    (hrec : ∀ V : Osc2Coord n, (∀ a, α a V = 0 ∧ β a V = 0) →
      ∃ c : Fin n → ℝ, V = ∑ a : Fin n, c a • v a) (V : Osc2Coord n) :
    V ∈ Submodule.span ℝ (Set.range v) ↔ ∀ a, α a V = 0 ∧ β a V = 0 := by
  refine ⟨fun hV ↦ ?_, fun h ↦ ?_⟩
  · induction hV using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨b, rfl⟩; exact fun a ↦ ⟨h1 a b, h2 a b⟩
    | zero => exact fun a ↦ ⟨map_zero _, map_zero _⟩
    | add _ _ _ _ hx hy =>
      exact fun a ↦ ⟨by rw [map_add, (hx a).1, (hy a).1, add_zero],
        by rw [map_add, (hx a).2, (hy a).2, add_zero]⟩
    | smul _ _ _ hx =>
      exact fun a ↦ ⟨by rw [map_smul, (hx a).1, smul_zero],
        by rw [map_smul, (hx a).2, smul_zero]⟩
  · rcases hrec V h with ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Membership characterization of the horizontal distribution `N₀(q)`. -/
theorem mem_horizDist_iff (V : Osc2Coord n) :
    V ∈ N.horizDist q ↔ ∀ a, N.cobasisY1 q a V = 0 ∧ N.cobasisY2 q a V = 0 :=
  mem_span_range_iff_annihilated (N.cobasisY1_adaptedH q) (N.cobasisY2_adaptedH q)
    (fun W h ↦ ⟨fun a ↦ cobasisX a W, by
      conv_lhs => rw [N.decomp_adapted q W]
      simp [fun a ↦ (h a).1, fun a ↦ (h a).2]⟩) V

/-- Membership characterization of the first vertical distribution `N₁(q)`. -/
theorem mem_vertDist1_iff (V : Osc2Coord n) :
    V ∈ N.vertDist1 q ↔ ∀ a, cobasisX a V = 0 ∧ N.cobasisY2 q a V = 0 :=
  mem_span_range_iff_annihilated (N.cobasisX_adaptedV1 q) (N.cobasisY2_adaptedV1 q)
    (fun W h ↦ ⟨fun a ↦ N.cobasisY1 q a W, by
      conv_lhs => rw [N.decomp_adapted q W]
      simp [fun a ↦ (h a).1, fun a ↦ (h a).2]⟩) V

/-- Membership characterization of the second vertical distribution `V₂` via adapted cobasis. -/
theorem mem_vertDist2_iff (V : Osc2Coord n) :
    V ∈ vertDist2 n ↔ ∀ a, cobasisX a V = 0 ∧ N.cobasisY1 q a V = 0 :=
  mem_span_range_iff_annihilated cobasisX_adaptedV2 (N.cobasisY1_adaptedV2 q)
    (fun W h ↦ ⟨fun a ↦ N.cobasisY2 q a W, by
      conv_lhs => rw [N.decomp_adapted q W]
      simp [fun a ↦ (h a).1, fun a ↦ (h a).2]⟩) V

/-- The 2-tangent structure `J` maps the horizontal distribution `N₀(q)` onto `N₁(q)`. -/
theorem horizDist_map_twoTangentStruct :
    Submodule.map (twoTangentStruct (EuclideanSpace ℝ (Fin n))).toLinearMap (N.horizDist q) =
      N.vertDist1 q := by
  rw [horizDist_def, vertDist1_def, Submodule.map_span, ← Set.range_comp]
  congr 1; ext v; simp [Function.comp_apply, N.twoTangentStruct_adaptedH]

/-- The 2-tangent structure `J` maps the first vertical distribution `N₁(q)` onto `V₂`. -/
theorem vertDist1_map_twoTangentStruct :
    Submodule.map (twoTangentStruct (EuclideanSpace ℝ (Fin n))).toLinearMap (N.vertDist1 q) =
      vertDist2 n := by
  rw [vertDist1_def, vertDist2_def, Submodule.map_span, ← Set.range_comp]
  congr 1; ext v; simp [Function.comp_apply, N.twoTangentStruct_adaptedV1]

/-- Independence of the three-term splitting `N₀(q) ⊕ N₁(q) ⊕ V₂`. -/
theorem iSupIndep_splitting : iSupIndep ![N.horizDist q, N.vertDist1 q, vertDist2 n] := by
  intro i
  rw [Submodule.disjoint_def]
  intro V hVi hVsup
  have hzero : ∀ a, cobasisX a V = 0 ∧ N.cobasisY1 q a V = 0 ∧ N.cobasisY2 q a V = 0 := by
    fin_cases i
    · have h0 := (N.mem_horizDist_iff q V).mp hVi
      have hle : (⨆ (j : Fin 3) (_ : j ≠ 0),
          (![N.horizDist q, N.vertDist1 q, vertDist2 n] : Fin 3 → _) j) ≤
          N.vertDist1 q ⊔ vertDist2 n := iSup₂_le fun j hj ↦ by
        fin_cases j <;> [exact absurd rfl hj; exact le_sup_left; exact le_sup_right]
      rcases Submodule.mem_sup.mp (hle hVsup) with ⟨V₁, hV₁, V₂, hV₂, rfl⟩
      exact fun a ↦ ⟨by rw [map_add, ((N.mem_vertDist1_iff q V₁).mp hV₁ a).1,
        ((N.mem_vertDist2_iff q V₂).mp hV₂ a).1, add_zero], (h0 a).1, (h0 a).2⟩
    · have h1 := (N.mem_vertDist1_iff q V).mp hVi
      have hle : (⨆ (j : Fin 3) (_ : j ≠ 1),
          (![N.horizDist q, N.vertDist1 q, vertDist2 n] : Fin 3 → _) j) ≤
          N.horizDist q ⊔ vertDist2 n := iSup₂_le fun j hj ↦ by
        fin_cases j <;> [exact le_sup_left; exact absurd rfl hj; exact le_sup_right]
      rcases Submodule.mem_sup.mp (hle hVsup) with ⟨V₀, hV₀, V₂, hV₂, rfl⟩
      exact fun a ↦ ⟨(h1 a).1, by rw [map_add, ((N.mem_horizDist_iff q V₀).mp hV₀ a).1,
        ((N.mem_vertDist2_iff q V₂).mp hV₂ a).2, add_zero], (h1 a).2⟩
    · have h2 := (N.mem_vertDist2_iff q V).mp hVi
      have hle : (⨆ (j : Fin 3) (_ : j ≠ 2),
          (![N.horizDist q, N.vertDist1 q, vertDist2 n] : Fin 3 → _) j) ≤
          N.horizDist q ⊔ N.vertDist1 q := iSup₂_le fun j hj ↦ by
        fin_cases j <;> [exact le_sup_left; exact le_sup_right; exact absurd rfl hj]
      rcases Submodule.mem_sup.mp (hle hVsup) with ⟨V₀, hV₀, V₁, hV₁, rfl⟩
      exact fun a ↦ ⟨(h2 a).1, (h2 a).2, by rw [map_add, ((N.mem_horizDist_iff q V₀).mp hV₀ a).2,
        ((N.mem_vertDist1_iff q V₁).mp hV₁ a).2, add_zero]⟩
  exact N.eq_of_cobasis_eq q (fun a ↦ by simpa using (hzero a).1)
    (fun a ↦ by simpa using (hzero a).2.1) (fun a ↦ by simpa using (hzero a).2.2)

/-- Spanning property of the three-term splitting `N₀(q) ⊔ N₁(q) ⊔ V₂ = ⊤`. -/
theorem sup_splitting_eq_top : N.horizDist q ⊔ N.vertDist1 q ⊔ vertDist2 n = ⊤ := by
  rw [eq_top_iff]; intro V _; rw [N.decomp_adapted q V]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup ?_ ?_) ?_ <;>
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end NonlinearConnection
end ConnectionStructure

/-! ### 3. Adapted Derivatives, Non-Holonomy Coefficients, and All Six Lie Brackets -/

section AdaptedDerivatives
variable {n : ℕ}

/-- Second vertical adapted derivative `∂f / ∂y⁽²⁾^a` at `q`. -/
noncomputable def derivV2 (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) : ℝ :=
  fderiv ℝ f q (adaptedV2 a)
/-- Defining formula for `PaperLib.Manifold.Osc2.derivV2`. -/
theorem derivV2_def (f : Osc2Coord n → ℝ) (q : Osc2Coord n) :
    derivV2 f q = fun a ↦ fderiv ℝ f q (adaptedV2 a) := by rfl
@[simp, grind =] theorem derivV2_apply (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    derivV2 f q a = fderiv ℝ f q (adaptedV2 a) := by rfl
/-- Equality `derivV2 f q a = partialY2 f q a`. -/
theorem derivV2_eq_partialY2 (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    derivV2 f q a = partialY2 f q a := by rfl

section DerivV2Rules
variable {f g : Osc2Coord n → ℝ} {q : Osc2Coord n}
/-- `derivV2` vanishes on constant functions. -/
theorem derivV2_const (c : ℝ) (q : Osc2Coord n) (a : Fin n) :
    derivV2 (fun _ ↦ c) q a = 0 := fderiv_dir_const c q _
/-- Additivity of `derivV2`. -/
theorem derivV2_add (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    derivV2 (fun p ↦ f p + g p) q a = derivV2 f q a + derivV2 g q a := fderiv_dir_add hf hg _
/-- Subtractivity of `derivV2`. -/
theorem derivV2_sub (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    derivV2 (fun p ↦ f p - g p) q a = derivV2 f q a - derivV2 g q a := fderiv_dir_sub hf hg _
/-- Scalar homogeneity of `derivV2`. -/
theorem derivV2_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f q) (a : Fin n) :
    derivV2 (fun p ↦ c * f p) q a = c * derivV2 f q a := fderiv_dir_const_mul c hf _
/-- Finite-sum linearity of `derivV2`. -/
theorem derivV2_sum {ι : Type*} (s : Finset ι) {F : ι → Osc2Coord n → ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) q) (a : Fin n) :
    derivV2 (fun p ↦ ∑ i ∈ s, F i p) q a = ∑ i ∈ s, derivV2 (F i) q a := fderiv_dir_sum s hF _
/-- Leibniz product rule for `derivV2`. -/
theorem derivV2_mul (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (a : Fin n) :
    derivV2 (fun p ↦ f p * g p) q a = derivV2 f q a * g q + f q * derivV2 g q a :=
  fderiv_dir_mul hf hg _
/-- Coordinate evaluation `∂x^c / ∂y⁽²⁾^a = 0`. -/
theorem derivV2_coordX (q : Osc2Coord n) (a c : Fin n) :
    derivV2 (fun p ↦ p.1 c) q a = 0 := partialY2_coordX q a c
/-- Coordinate evaluation `∂y⁽¹⁾^c / ∂y⁽²⁾^a = 0`. -/
theorem derivV2_coordY1 (q : Osc2Coord n) (a c : Fin n) :
    derivV2 (fun p ↦ p.2.1 c) q a = 0 := partialY2_coordY1 q a c
/-- Coordinate evaluation `∂y⁽²⁾^c / ∂y⁽²⁾^a = δ^c_a`. -/
theorem derivV2_coordY2 (q : Osc2Coord n) (a c : Fin n) :
    derivV2 (fun p ↦ p.2.2 c) q a = if a = c then 1 else 0 := partialY2_coordY2 q a c
/-- Lie bracket `[∂/∂y⁽²⁾^b, ∂/∂y⁽²⁾^c] f = 0`. -/
theorem derivV2_comm (hf : ContDiffAt ℝ 2 f q) (b c : Fin n) :
    derivV2 (fun p ↦ derivV2 f p c) q b - derivV2 (fun p ↦ derivV2 f p b) q c = 0 :=
  sub_eq_zero.mpr (partialY2_partialY2_comm hf b c)
end DerivV2Rules

namespace NonlinearConnection
variable (N : NonlinearConnection n)

/-- Horizontal adapted derivative `δf / δx^a` at `q`. -/
noncomputable def derivH (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) : ℝ :=
  fderiv ℝ f q (N.adaptedH q a)
/-- Defining formula for `NonlinearConnection.derivH`. -/
theorem derivH_def (f : Osc2Coord n → ℝ) (q : Osc2Coord n) :
    N.derivH f q = fun a ↦ fderiv ℝ f q (N.adaptedH q a) := by rfl
@[simp, grind =] theorem derivH_apply (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    N.derivH f q a = fderiv ℝ f q (N.adaptedH q a) := by rfl

/-- First vertical adapted derivative `δf / δy⁽¹⁾^a` at `q`. -/
noncomputable def derivV1 (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) : ℝ :=
  fderiv ℝ f q (N.adaptedV1 q a)
/-- Defining formula for `NonlinearConnection.derivV1`. -/
theorem derivV1_def (f : Osc2Coord n → ℝ) (q : Osc2Coord n) :
    N.derivV1 f q = fun a ↦ fderiv ℝ f q (N.adaptedV1 q a) := by rfl
@[simp, grind =] theorem derivV1_apply (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    N.derivV1 f q a = fderiv ℝ f q (N.adaptedV1 q a) := by rfl

/-- Expansion of `N.derivH f q a` in coordinate partial derivatives. -/
theorem derivH_eq_partials (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    N.derivH f q a = partialX f q a - ∑ b : Fin n, N.primalN1 q b a * partialY1 f q b -
      ∑ b : Fin n, N.primalN2 q b a * partialY2 f q b := by
  rw [derivH_apply, adaptedH_def]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, partialX_apply, partialY1_apply,
    partialY2_apply]

/-- Expansion of `N.derivV1 f q a` in coordinate partial derivatives. -/
theorem derivV1_eq_partials (f : Osc2Coord n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    N.derivV1 f q a = partialY1 f q a - ∑ b : Fin n, N.primalN1 q b a * partialY2 f q b := by
  rw [derivV1_apply, adaptedV1_def]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, partialY1_apply, partialY2_apply]

/-- Exterior differential expansion in the adapted cobasis. -/
theorem fderiv_eq_adapted_cobasis (f : Osc2Coord n → ℝ) (q V : Osc2Coord n) :
    fderiv ℝ f q V = ∑ a : Fin n, N.derivH f q a * cobasisX a V +
      ∑ a : Fin n, N.derivV1 f q a * N.cobasisY1 q a V +
      ∑ a : Fin n, derivV2 f q a * N.cobasisY2 q a V := by
  conv_lhs => rw [N.decomp_adapted q V]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, derivH_apply, derivV1_apply, derivV2_apply]
  congr 1 <;> [congr 1; skip] <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

section AdaptedRules
variable {f g : Osc2Coord n → ℝ} {q : Osc2Coord n}
/-- `N.derivH` vanishes on constant functions. -/
theorem derivH_const (c : ℝ) (q : Osc2Coord n) (a : Fin n) :
    N.derivH (fun _ ↦ c) q a = 0 := fderiv_dir_const c q _
/-- Additivity of `N.derivH`. -/
theorem derivH_add (hf : _root_.DifferentiableAt ℝ f q) (hg : _root_.DifferentiableAt ℝ g q)
    (a : Fin n) : N.derivH (fun p ↦ f p + g p) q a = N.derivH f q a + N.derivH g q a :=
  fderiv_dir_add hf hg _
/-- Subtractivity of `N.derivH`. -/
theorem derivH_sub (hf : _root_.DifferentiableAt ℝ f q) (hg : _root_.DifferentiableAt ℝ g q)
    (a : Fin n) : N.derivH (fun p ↦ f p - g p) q a = N.derivH f q a - N.derivH g q a :=
  fderiv_dir_sub hf hg _
/-- Scalar homogeneity of `N.derivH`. -/
theorem derivH_const_mul (c : ℝ) (hf : _root_.DifferentiableAt ℝ f q) (a : Fin n) :
    N.derivH (fun p ↦ c * f p) q a = c * N.derivH f q a := fderiv_dir_const_mul c hf _
/-- Finite-sum linearity of `N.derivH`. -/
theorem derivH_sum {ι : Type*} (s : Finset ι) {F : ι → Osc2Coord n → ℝ}
    (hF : ∀ i ∈ s, _root_.DifferentiableAt ℝ (F i) q) (a : Fin n) :
    N.derivH (fun p ↦ ∑ i ∈ s, F i p) q a = ∑ i ∈ s, N.derivH (F i) q a := fderiv_dir_sum s hF _
/-- Leibniz product rule for `N.derivH`. -/
theorem derivH_mul (hf : _root_.DifferentiableAt ℝ f q) (hg : _root_.DifferentiableAt ℝ g q)
    (a : Fin n) : N.derivH (fun p ↦ f p * g p) q a = N.derivH f q a * g q + f q * N.derivH g q a :=
  fderiv_dir_mul hf hg _
/-- `N.derivV1` vanishes on constant functions. -/
theorem derivV1_const (c : ℝ) (q : Osc2Coord n) (a : Fin n) :
    N.derivV1 (fun _ ↦ c) q a = 0 := fderiv_dir_const c q _
/-- Additivity of `N.derivV1`. -/
theorem derivV1_add (hf : _root_.DifferentiableAt ℝ f q) (hg : _root_.DifferentiableAt ℝ g q)
    (a : Fin n) : N.derivV1 (fun p ↦ f p + g p) q a = N.derivV1 f q a + N.derivV1 g q a :=
  fderiv_dir_add hf hg _
/-- Subtractivity of `N.derivV1`. -/
theorem derivV1_sub (hf : _root_.DifferentiableAt ℝ f q) (hg : _root_.DifferentiableAt ℝ g q)
    (a : Fin n) : N.derivV1 (fun p ↦ f p - g p) q a = N.derivV1 f q a - N.derivV1 g q a :=
  fderiv_dir_sub hf hg _
/-- Scalar homogeneity of `N.derivV1`. -/
theorem derivV1_const_mul (c : ℝ) (hf : _root_.DifferentiableAt ℝ f q) (a : Fin n) :
    N.derivV1 (fun p ↦ c * f p) q a = c * N.derivV1 f q a := fderiv_dir_const_mul c hf _
/-- Finite-sum linearity of `N.derivV1`. -/
theorem derivV1_sum {ι : Type*} (s : Finset ι) {F : ι → Osc2Coord n → ℝ}
    (hF : ∀ i ∈ s, _root_.DifferentiableAt ℝ (F i) q) (a : Fin n) :
    N.derivV1 (fun p ↦ ∑ i ∈ s, F i p) q a = ∑ i ∈ s, N.derivV1 (F i) q a := fderiv_dir_sum s hF _
/-- Leibniz product rule for `N.derivV1`. -/
theorem derivV1_mul (hf : _root_.DifferentiableAt ℝ f q) (hg : _root_.DifferentiableAt ℝ g q)
    (a : Fin n) :
    N.derivV1 (fun p ↦ f p * g p) q a = N.derivV1 f q a * g q + f q * N.derivV1 g q a :=
  fderiv_dir_mul hf hg _
end AdaptedRules

/-- Coordinate evaluation `δx^c / δx^a = δ^c_a`. -/
theorem derivH_coordX (q : Osc2Coord n) (a c : Fin n) :
    N.derivH (fun p ↦ p.1 c) q a = if a = c then 1 else 0 := by
  rw [derivH_apply, fderiv_coordX]; simp [coordXCLM, EuclideanSpace.single, eq_comm]
/-- Coordinate evaluation `δy⁽¹⁾^c / δx^a = -N_{(1)a}^c(q)`. -/
theorem derivH_coordY1 (q : Osc2Coord n) (a c : Fin n) :
    N.derivH (fun p ↦ p.2.1 c) q a = -N.primalN1 q c a := by
  rw [derivH_apply, fderiv_coordY1]; simp [coordY1CLM, sum_smul_single_apply]
/-- Coordinate evaluation `δy⁽²⁾^c / δx^a = -N_{(2)a}^c(q)`. -/
theorem derivH_coordY2 (q : Osc2Coord n) (a c : Fin n) :
    N.derivH (fun p ↦ p.2.2 c) q a = -N.primalN2 q c a := by
  rw [derivH_apply, fderiv_coordY2]; simp [coordY2CLM, sum_smul_single_apply]
/-- Coordinate evaluation `δx^c / δy⁽¹⁾^a = 0`. -/
theorem derivV1_coordX (q : Osc2Coord n) (a c : Fin n) :
    N.derivV1 (fun p ↦ p.1 c) q a = 0 := by rw [derivV1_apply, fderiv_coordX]; simp [coordXCLM]
/-- Coordinate evaluation `δy⁽¹⁾^c / δy⁽¹⁾^a = δ^c_a`. -/
theorem derivV1_coordY1 (q : Osc2Coord n) (a c : Fin n) :
    N.derivV1 (fun p ↦ p.2.1 c) q a = if a = c then 1 else 0 := by
  rw [derivV1_apply, fderiv_coordY1]; simp [coordY1CLM, EuclideanSpace.single, eq_comm]
/-- Coordinate evaluation `δy⁽²⁾^c / δy⁽¹⁾^a = -N_{(1)a}^c(q)`. -/
theorem derivV1_coordY2 (q : Osc2Coord n) (a c : Fin n) :
    N.derivV1 (fun p ↦ p.2.2 c) q a = -N.primalN1 q c a := by
  rw [derivV1_apply, fderiv_coordY2]; simp [coordY2CLM, sum_smul_single_apply]

/-- Differentiability of a nonlinear connection at `q`: all dual coefficients are Fréchet
differentiable at `q`. -/
def DifferentiableAt (q : Osc2Coord n) : Prop :=
  ∀ a b, _root_.DifferentiableAt ℝ (fun p ↦ N.dualM1 p a b) q ∧
    _root_.DifferentiableAt ℝ (fun p ↦ N.dualM2 p a b) q
/-- Defining formula for `NonlinearConnection.DifferentiableAt`. -/
theorem differentiableAt_def (q : Osc2Coord n) :
    N.DifferentiableAt q = (∀ a b, _root_.DifferentiableAt ℝ (fun p ↦ N.dualM1 p a b) q ∧
      _root_.DifferentiableAt ℝ (fun p ↦ N.dualM2 p a b) q) := by rfl
/-- Characterization of `NonlinearConnection.DifferentiableAt`. -/
theorem differentiableAt_iff {N : NonlinearConnection n} {q : Osc2Coord n} :
    N.DifferentiableAt q ↔ ∀ a b, _root_.DifferentiableAt ℝ (fun p ↦ N.dualM1 p a b) q ∧
      _root_.DifferentiableAt ℝ (fun p ↦ N.dualM2 p a b) q := by rfl
/-- Differentiability of `primalN1` from `N.DifferentiableAt q`. -/
theorem differentiableAt_primalN1 {N : NonlinearConnection n} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (a b : Fin n) :
    _root_.DifferentiableAt ℝ (fun p ↦ N.primalN1 p a b) q := (hN a b).1
/-- Differentiability of `primalN2` from `N.DifferentiableAt q`. -/
theorem differentiableAt_primalN2 {N : NonlinearConnection n} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (a b : Fin n) :
    _root_.DifferentiableAt ℝ (fun p ↦ N.primalN2 p a b) q :=
  (hN a b).2.sub (_root_.DifferentiableAt.fun_sum fun c _ ↦ (hN a c).1.mul (hN c b).1)

section NonholDefs
variable (q : Osc2Coord n)

/-- Non-holonomy coefficient `R_{(01)bc}^a = δ_c N_{(1)b}^a - δ_b N_{(1)c}^a`. -/
noncomputable def nonholR01 (a b c : Fin n) : ℝ :=
  N.derivH (fun p ↦ N.primalN1 p a b) q c - N.derivH (fun p ↦ N.primalN1 p a c) q b
/-- Defining formula for `NonlinearConnection.nonholR01`. -/
theorem nonholR01_def (a b : Fin n) : N.nonholR01 q a b = fun c ↦
    N.derivH (fun p ↦ N.primalN1 p a b) q c - N.derivH (fun p ↦ N.primalN1 p a c) q b := by rfl
@[simp, grind =] theorem nonholR01_apply (a b c : Fin n) : N.nonholR01 q a b c =
    N.derivH (fun p ↦ N.primalN1 p a b) q c - N.derivH (fun p ↦ N.primalN1 p a c) q b := by rfl

/-- Non-holonomy coefficient
`R_{(02)bc}^a = δ_c N_{(2)b}^a - δ_b N_{(2)c}^a + ∑_s N_{(1)s}^a R_{(01)bc}^s`. -/
noncomputable def nonholR02 (a b c : Fin n) : ℝ :=
  N.derivH (fun p ↦ N.primalN2 p a b) q c - N.derivH (fun p ↦ N.primalN2 p a c) q b +
    ∑ s : Fin n, N.primalN1 q a s * N.nonholR01 q s b c
/-- Defining formula for `NonlinearConnection.nonholR02`. -/
theorem nonholR02_def (a b : Fin n) : N.nonholR02 q a b = fun c ↦
    N.derivH (fun p ↦ N.primalN2 p a b) q c - N.derivH (fun p ↦ N.primalN2 p a c) q b +
      ∑ s : Fin n, N.primalN1 q a s * N.nonholR01 q s b c := by rfl
@[simp, grind =] theorem nonholR02_apply (a b c : Fin n) : N.nonholR02 q a b c =
    N.derivH (fun p ↦ N.primalN2 p a b) q c - N.derivH (fun p ↦ N.primalN2 p a c) q b +
      ∑ s : Fin n, N.primalN1 q a s * N.nonholR01 q s b c := by rfl

/-- Non-holonomy coefficient `B_{(11)bc}^a = δ^{(1)}_c N_{(1)b}^a`. -/
noncomputable def nonholB11 (a b c : Fin n) : ℝ := N.derivV1 (fun p ↦ N.primalN1 p a b) q c
/-- Defining formula for `NonlinearConnection.nonholB11`. -/
theorem nonholB11_def (a b : Fin n) :
    N.nonholB11 q a b = fun c ↦ N.derivV1 (fun p ↦ N.primalN1 p a b) q c := by rfl
@[simp, grind =] theorem nonholB11_apply (a b c : Fin n) :
    N.nonholB11 q a b c = N.derivV1 (fun p ↦ N.primalN1 p a b) q c := by rfl

/-- Non-holonomy coefficient `B_{(12)bc}^a = ∂^{(2)}_c N_{(1)b}^a`. -/
noncomputable def nonholB12 (a b c : Fin n) : ℝ := derivV2 (fun p ↦ N.primalN1 p a b) q c
/-- Defining formula for `NonlinearConnection.nonholB12`. -/
theorem nonholB12_def (a b : Fin n) :
    N.nonholB12 q a b = fun c ↦ derivV2 (fun p ↦ N.primalN1 p a b) q c := by rfl
@[simp, grind =] theorem nonholB12_apply (a b c : Fin n) :
    N.nonholB12 q a b c = derivV2 (fun p ↦ N.primalN1 p a b) q c := by rfl

/-- Non-holonomy coefficient
`P_{(12)bc}^a = δ^{(1)}_c N_{(2)b}^a - δ_b N_{(1)c}^a + ∑_s N_{(1)s}^a B_{(11)bc}^s`. -/
noncomputable def nonholP12 (a b c : Fin n) : ℝ :=
  N.derivV1 (fun p ↦ N.primalN2 p a b) q c - N.derivH (fun p ↦ N.primalN1 p a c) q b +
    ∑ s : Fin n, N.primalN1 q a s * N.nonholB11 q s b c
/-- Defining formula for `NonlinearConnection.nonholP12`. -/
theorem nonholP12_def (a b : Fin n) : N.nonholP12 q a b = fun c ↦
    N.derivV1 (fun p ↦ N.primalN2 p a b) q c - N.derivH (fun p ↦ N.primalN1 p a c) q b +
      ∑ s : Fin n, N.primalN1 q a s * N.nonholB11 q s b c := by rfl
@[simp, grind =] theorem nonholP12_apply (a b c : Fin n) : N.nonholP12 q a b c =
    N.derivV1 (fun p ↦ N.primalN2 p a b) q c - N.derivH (fun p ↦ N.primalN1 p a c) q b +
      ∑ s : Fin n, N.primalN1 q a s * N.nonholB11 q s b c := by rfl

/-- Non-holonomy coefficient
`B_{(22)bc}^a = ∂^{(2)}_c N_{(2)b}^a + ∑_s N_{(1)s}^a B_{(12)bc}^s`. -/
noncomputable def nonholB22 (a b c : Fin n) : ℝ :=
  derivV2 (fun p ↦ N.primalN2 p a b) q c + ∑ s : Fin n, N.primalN1 q a s * N.nonholB12 q s b c
/-- Defining formula for `NonlinearConnection.nonholB22`. -/
theorem nonholB22_def (a b : Fin n) : N.nonholB22 q a b = fun c ↦
    derivV2 (fun p ↦ N.primalN2 p a b) q c +
      ∑ s : Fin n, N.primalN1 q a s * N.nonholB12 q s b c := by rfl
@[simp, grind =] theorem nonholB22_apply (a b c : Fin n) : N.nonholB22 q a b c =
    derivV2 (fun p ↦ N.primalN2 p a b) q c +
      ∑ s : Fin n, N.primalN1 q a s * N.nonholB12 q s b c := by rfl

/-- Non-holonomy coefficient `R_{(12)bc}^a = δ^{(1)}_c N_{(1)b}^a - δ^{(1)}_b N_{(1)c}^a`. -/
noncomputable def nonholR12 (a b c : Fin n) : ℝ :=
  N.derivV1 (fun p ↦ N.primalN1 p a b) q c - N.derivV1 (fun p ↦ N.primalN1 p a c) q b
/-- Defining formula for `NonlinearConnection.nonholR12`. -/
theorem nonholR12_def (a b : Fin n) : N.nonholR12 q a b = fun c ↦
    N.derivV1 (fun p ↦ N.primalN1 p a b) q c - N.derivV1 (fun p ↦ N.primalN1 p a c) q b := by rfl
@[simp, grind =] theorem nonholR12_apply (a b c : Fin n) : N.nonholR12 q a b c =
    N.derivV1 (fun p ↦ N.primalN1 p a b) q c - N.derivV1 (fun p ↦ N.primalN1 p a c) q b := by rfl
end NonholDefs

private lemma comm_fderiv_vectorField {X Y : Osc2Coord n → Osc2Coord n} {f : Osc2Coord n → ℝ}
    {q : Osc2Coord n} (hX : _root_.DifferentiableAt ℝ X q) (hY : _root_.DifferentiableAt ℝ Y q)
    (hf : ContDiffAt ℝ 2 f q) :
    fderiv ℝ (fun p ↦ fderiv ℝ f p (Y p)) q (X q) -
        fderiv ℝ (fun p ↦ fderiv ℝ f p (X p)) q (Y q) =
      fderiv ℝ f q (fderiv ℝ Y q (X q) - fderiv ℝ X q (Y q)) := by
  have hdf : _root_.DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hXY := DFunLike.congr_fun (hdf.hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv (X q)
  have hYX := DFunLike.congr_fun (hdf.hasFDerivAt.clm_apply hX.hasFDerivAt).fderiv (Y q)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at hXY hYX
  rw [hXY, hYX, map_sub, (hf.isSymmSndFDerivAt (by simp)).eq (X q) (Y q)]; ring

private lemma fderiv_sum_basisY1_basisY2 (f : Osc2Coord n → ℝ) (q : Osc2Coord n)
    (c1 c2 : Fin n → ℝ) :
    fderiv ℝ f q (∑ s : Fin n, c1 s • basisY1 s + ∑ s : Fin n, c2 s • basisY2 s) =
      ∑ d : Fin n, c1 d * N.derivV1 f q d +
        ∑ d : Fin n, (c2 d + ∑ s : Fin n, N.primalN1 q d s * c1 s) * derivV2 f q d := by
  rw [N.fderiv_eq_adapted_cobasis f q]
  have hX : ∀ d, cobasisX d
      (∑ s : Fin n, c1 s • basisY1 s + ∑ s : Fin n, c2 s • basisY2 s) = 0 :=
    fun d ↦ by simp [Prod.fst_sum]
  have hY1 : ∀ d, N.cobasisY1 q d
      (∑ s : Fin n, c1 s • basisY1 s + ∑ s : Fin n, c2 s • basisY2 s) = c1 d :=
    fun d ↦ by simp [Prod.fst_sum, Prod.snd_sum, sum_smul_single_apply]
  have hY2 : ∀ d, N.cobasisY2 q d
      (∑ s : Fin n, c1 s • basisY1 s + ∑ s : Fin n, c2 s • basisY2 s) =
      c2 d + ∑ s : Fin n, N.primalN1 q d s * c1 s :=
    fun d ↦ by simp [Prod.fst_sum, Prod.snd_sum, sum_smul_single_apply]
  simp only [hX, hY1, hY2, mul_zero, Finset.sum_const_zero, zero_add]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma hasFDerivAt_adaptedH {N : NonlinearConnection n} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (a : Fin n) :
    _root_.DifferentiableAt ℝ (fun p ↦ N.adaptedH p a) q ∧
      ∀ W : Osc2Coord n, fderiv ℝ (fun p ↦ N.adaptedH p a) q W =
        -∑ s : Fin n, fderiv ℝ (fun p ↦ N.primalN1 p s a) q W • basisY1 s -
          ∑ s : Fin n, fderiv ℝ (fun p ↦ N.primalN2 p s a) q W • basisY2 s := by
  have h1 := HasFDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) ↦
    (differentiableAt_primalN1 hN s a).hasFDerivAt.smul_const (basisY1 s)
  have h2 := HasFDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) ↦
    (differentiableAt_primalN2 hN s a).hasFDerivAt.smul_const (basisY2 s)
  have hH : HasFDerivAt (fun p ↦ N.adaptedH p a)
      ((0 - ∑ s : Fin n, (fderiv ℝ (fun p ↦ N.primalN1 p s a) q).smulRight (basisY1 s)) -
        ∑ s : Fin n, (fderiv ℝ (fun p ↦ N.primalN2 p s a) q).smulRight (basisY2 s)) q :=
    ((hasFDerivAt_const (basisX a) q).sub h1).sub h2
  exact ⟨hH.differentiableAt, fun W ↦ by rw [hH.fderiv]; simp⟩

private lemma hasFDerivAt_adaptedV1 {N : NonlinearConnection n} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (a : Fin n) :
    _root_.DifferentiableAt ℝ (fun p ↦ N.adaptedV1 p a) q ∧
      ∀ W : Osc2Coord n, fderiv ℝ (fun p ↦ N.adaptedV1 p a) q W =
        -∑ s : Fin n, fderiv ℝ (fun p ↦ N.primalN1 p s a) q W • basisY2 s := by
  have h1 := HasFDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) ↦
    (differentiableAt_primalN1 hN s a).hasFDerivAt.smul_const (basisY2 s)
  have hV : HasFDerivAt (fun p ↦ N.adaptedV1 p a)
      (0 - ∑ s : Fin n, (fderiv ℝ (fun p ↦ N.primalN1 p s a) q).smulRight (basisY2 s)) q :=
    (hasFDerivAt_const (basisY1 a) q).sub h1
  exact ⟨hV.differentiableAt, fun W ↦ by rw [hV.fderiv]; simp⟩

/-- Lie bracket `[δ/δx^b, δ/δx^c] f = ∑_d R_{(01)bc}^d δf/δy⁽¹⁾^d + ∑_d R_{(02)bc}^d ∂f/∂y⁽²⁾^d`. -/
theorem derivH_comm {N : NonlinearConnection n} {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (hf : ContDiffAt ℝ 2 f q) (b c : Fin n) :
    N.derivH (fun p ↦ N.derivH f p c) q b - N.derivH (fun p ↦ N.derivH f p b) q c =
      ∑ d : Fin n, N.nonholR01 q d b c * N.derivV1 f q d +
        ∑ d : Fin n, N.nonholR02 q d b c * derivV2 f q d := by
  obtain ⟨hHb, hHb_fd⟩ := hasFDerivAt_adaptedH hN b
  obtain ⟨hHc, hHc_fd⟩ := hasFDerivAt_adaptedH hN c
  have hcomm := comm_fderiv_vectorField hHb hHc hf
  have hvec : fderiv ℝ (fun p ↦ N.adaptedH p c) q (N.adaptedH q b) -
        fderiv ℝ (fun p ↦ N.adaptedH p b) q (N.adaptedH q c) =
      ∑ s : Fin n, N.nonholR01 q s b c • basisY1 s +
        ∑ s : Fin n, (N.derivH (fun p ↦ N.primalN2 p s b) q c -
          N.derivH (fun p ↦ N.primalN2 p s c) q b) • basisY2 s := by
    rw [hHb_fd, hHc_fd]; simp only [nonholR01_apply, derivH_apply, sub_smul, Finset.sum_sub_distrib]
    abel
  change N.derivH (fun p ↦ N.derivH f p c) q b - N.derivH (fun p ↦ N.derivH f p b) q c = _ at hcomm
  rw [hcomm, hvec, N.fderiv_sum_basisY1_basisY2 f q]; rfl

/-- Lie bracket
`[δ/δx^b, δ/δy⁽¹⁾^c] f = ∑_d B_{(11)bc}^d δf/δy⁽¹⁾^d + ∑_d P_{(12)bc}^d ∂f/∂y⁽²⁾^d`. -/
theorem derivH_derivV1_comm {N : NonlinearConnection n} {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (hf : ContDiffAt ℝ 2 f q) (b c : Fin n) :
    N.derivH (fun p ↦ N.derivV1 f p c) q b - N.derivV1 (fun p ↦ N.derivH f p b) q c =
      ∑ d : Fin n, N.nonholB11 q d b c * N.derivV1 f q d +
        ∑ d : Fin n, N.nonholP12 q d b c * derivV2 f q d := by
  obtain ⟨hHb, hHb_fd⟩ := hasFDerivAt_adaptedH hN b
  obtain ⟨hVc, hVc_fd⟩ := hasFDerivAt_adaptedV1 hN c
  have hcomm := comm_fderiv_vectorField hHb hVc hf
  have hvec : fderiv ℝ (fun p ↦ N.adaptedV1 p c) q (N.adaptedH q b) -
        fderiv ℝ (fun p ↦ N.adaptedH p b) q (N.adaptedV1 q c) =
      ∑ s : Fin n, N.nonholB11 q s b c • basisY1 s +
        ∑ s : Fin n, (N.derivV1 (fun p ↦ N.primalN2 p s b) q c -
          N.derivH (fun p ↦ N.primalN1 p s c) q b) • basisY2 s := by
    rw [hHb_fd, hVc_fd]
    simp only [nonholB11_apply, derivH_apply, derivV1_apply, sub_smul, Finset.sum_sub_distrib]; abel
  change N.derivH (fun p ↦ N.derivV1 f p c) q b - N.derivV1 (fun p ↦ N.derivH f p b) q c = _
    at hcomm
  rw [hcomm, hvec, N.fderiv_sum_basisY1_basisY2 f q]; rfl

/-- Lie bracket
`[δ/δx^b, ∂/∂y⁽²⁾^c] f = ∑_d B_{(12)bc}^d δf/δy⁽¹⁾^d + ∑_d B_{(22)bc}^d ∂f/∂y⁽²⁾^d`. -/
theorem derivH_derivV2_comm {N : NonlinearConnection n} {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (hf : ContDiffAt ℝ 2 f q) (b c : Fin n) :
    N.derivH (fun p ↦ derivV2 f p c) q b - derivV2 (fun p ↦ N.derivH f p b) q c =
      ∑ d : Fin n, N.nonholB12 q d b c * N.derivV1 f q d +
        ∑ d : Fin n, N.nonholB22 q d b c * derivV2 f q d := by
  obtain ⟨hHb, hHb_fd⟩ := hasFDerivAt_adaptedH hN b
  have hcomm := comm_fderiv_vectorField hHb (differentiableAt_const (adaptedV2 c)) hf
  have hvec : fderiv ℝ (fun _ : Osc2Coord n ↦ adaptedV2 c) q (N.adaptedH q b) -
        fderiv ℝ (fun p ↦ N.adaptedH p b) q (adaptedV2 c) =
      ∑ s : Fin n, N.nonholB12 q s b c • basisY1 s +
        ∑ s : Fin n, derivV2 (fun p ↦ N.primalN2 p s b) q c • basisY2 s := by
    rw [fderiv_const_apply, hHb_fd]
    simp only [zero_apply, nonholB12_apply, derivV2_apply]; abel
  change N.derivH (fun p ↦ derivV2 f p c) q b - derivV2 (fun p ↦ N.derivH f p b) q c = _ at hcomm
  rw [hcomm, hvec, N.fderiv_sum_basisY1_basisY2 f q]; rfl

/-- Lie bracket `[δ/δy⁽¹⁾^b, ∂/∂y⁽²⁾^c] f = ∑_d B_{(12)bc}^d ∂f/∂y⁽²⁾^d`. -/
theorem derivV1_derivV2_comm {N : NonlinearConnection n} {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (hf : ContDiffAt ℝ 2 f q) (b c : Fin n) :
    N.derivV1 (fun p ↦ derivV2 f p c) q b - derivV2 (fun p ↦ N.derivV1 f p b) q c =
      ∑ d : Fin n, N.nonholB12 q d b c * derivV2 f q d := by
  obtain ⟨hVb, hVb_fd⟩ := hasFDerivAt_adaptedV1 hN b
  have hcomm := comm_fderiv_vectorField hVb (differentiableAt_const (adaptedV2 c)) hf
  have hvec : fderiv ℝ (fun _ : Osc2Coord n ↦ adaptedV2 c) q (N.adaptedV1 q b) -
        fderiv ℝ (fun p ↦ N.adaptedV1 p b) q (adaptedV2 c) =
      ∑ s : Fin n, (0 : ℝ) • basisY1 s + ∑ s : Fin n, N.nonholB12 q s b c • basisY2 s := by
    rw [fderiv_const_apply, hVb_fd]; simp [nonholB12_apply, derivV2_apply]
  change N.derivV1 (fun p ↦ derivV2 f p c) q b - derivV2 (fun p ↦ N.derivV1 f p b) q c = _ at hcomm
  rw [hcomm, hvec, N.fderiv_sum_basisY1_basisY2 f q]; simp

/-- Lie bracket `[δ/δy⁽¹⁾^b, δ/δy⁽¹⁾^c] f = ∑_d R_{(12)bc}^d ∂f/∂y⁽²⁾^d`. -/
theorem derivV1_comm {N : NonlinearConnection n} {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (hf : ContDiffAt ℝ 2 f q) (b c : Fin n) :
    N.derivV1 (fun p ↦ N.derivV1 f p c) q b - N.derivV1 (fun p ↦ N.derivV1 f p b) q c =
      ∑ d : Fin n, N.nonholR12 q d b c * derivV2 f q d := by
  obtain ⟨hVb, hVb_fd⟩ := hasFDerivAt_adaptedV1 hN b
  obtain ⟨hVc, hVc_fd⟩ := hasFDerivAt_adaptedV1 hN c
  have hcomm := comm_fderiv_vectorField hVb hVc hf
  have hvec : fderiv ℝ (fun p ↦ N.adaptedV1 p c) q (N.adaptedV1 q b) -
        fderiv ℝ (fun p ↦ N.adaptedV1 p b) q (N.adaptedV1 q c) =
      ∑ s : Fin n, (0 : ℝ) • basisY1 s + ∑ s : Fin n, N.nonholR12 q s b c • basisY2 s := by
    rw [hVb_fd, hVc_fd]
    simp only [zero_smul, Finset.sum_const_zero, zero_add, nonholR12_apply, derivV1_apply,
      sub_smul, Finset.sum_sub_distrib]; abel
  change N.derivV1 (fun p ↦ N.derivV1 f p c) q b - N.derivV1 (fun p ↦ N.derivV1 f p b) q c = _
    at hcomm
  rw [hcomm, hvec, N.fderiv_sum_basisY1_basisY2 f q]; simp

end NonlinearConnection
end AdaptedDerivatives

/-! ### 4. Canonical Finsler Prolongation to `Osc2` -/

section FinslerProlongation
variable {n : ℕ}

/-- Formal Finsler Christoffel symbols of the second kind
`γ^a_{bc}(x, y) = (1 / 2) ∑_d g^{ad}(∂_{x^b} g_{dc} + ∂_{x^c} g_{bd} - ∂_{x^d} g_{bc})`. -/
noncomputable def finslerChristoffel
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (a b c : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin n, (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ a d *
    (FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y d c) x b +
      FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b d) x c -
      FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b c) x d)
/-- Defining formula for `PaperLib.Manifold.Osc2.finslerChristoffel`. -/
theorem finslerChristoffel_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    finslerChristoffel F x y a b = fun c ↦
      (1 / 2 : ℝ) * ∑ d : Fin n, (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ a d *
        (FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y d c) x b +
          FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b d) x c -
          FinslerGeometry.partialDeriv
            (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b c) x d) := by rfl
@[simp, grind =] theorem finslerChristoffel_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (a b c : Fin n) :
    finslerChristoffel F x y a b c =
      (1 / 2 : ℝ) * ∑ d : Fin n, (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ a d *
        (FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y d c) x b +
          FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b d) x c -
          FinslerGeometry.partialDeriv
            (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b c) x d) := by rfl

private lemma hasFDerivAt_pair_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun z ↦ g (z, y)) ((fderiv ℝ g (x, y)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) x :=
  hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma hasFDerivAt_pair_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w)) ((fderiv ℝ g (x, y)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma contDiffOn_pair_fderiv_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G} (hg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ (fun z ↦ g (z, p.2)) p.1) S := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : (E × E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inl ℝ E E)
  exact (T.contDiff.comp_contDiffOn (hg.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦
    (hasFDerivAt_pair_left ((hg.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv

private lemma contDiffOn_pair_fderiv_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G} (hg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ (fun w ↦ g (p.1, w)) p.2) S := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : (E × E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inr ℝ E E)
  exact (T.contDiff.comp_contDiffOn (hg.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦
    (hasFDerivAt_pair_right ((hg.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv

private lemma contDiffOn_matrix_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) : ContDiffOn ℝ ∞ A s := by
  let M : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact M.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hA i))

private lemma contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) (hdet : ∀ x ∈ s, (A x).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹) s := by
  have hdet_cd : ContDiffOn ℝ ∞ (fun x ↦ (A x).det) s :=
    (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn (contDiffOn_matrix_of hA)
  refine contDiffOn_matrix_of fun i j ↦ ?_
  have hentry : (fun x ↦ (A x)⁻¹ i j) =
      fun x ↦ (A x).det⁻¹ * ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  rw [hentry]
  refine (hdet_cd.inv hdet).mul ((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n)
    (r := ∞)).comp_contDiffOn (contDiffOn_matrix_of fun a b ↦ ?_))
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne ha] using hA a b

private lemma contDiffOn_uncurry_halfSq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      FinslerGeometry.halfSq (F p.1) p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) :=
  contDiffOn_const.mul (hF.1.pow 2)

private lemma contDiffOn_uncurry_sprayCoeff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      FinslerGeometry.sprayCoeff F p.1 p.2)
      (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n); let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  have hL := contDiffOn_uncurry_halfSq hF
  have hV : ContDiffOn ℝ ∞ (fun p : E × E ↦ FinslerGeometry.velDerivHalfSq F p.1 p.2) S :=
    contDiffOn_pair_fderiv_right hS hL
  have hg : ContDiffOn ℝ ∞ (fun p : E × E ↦ FinslerGeometry.fundamentalTensor (F p.1) p.2) S :=
    contDiffOn_pair_fderiv_right hS hV
  have hginv : ContDiffOn ℝ ∞ (fun p : E × E ↦ (FinslerGeometry.fundamentalMatrix (F p.1) p.2)⁻¹)
      S := contDiffOn_matrix_inv (fun i j ↦ by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1))
    exact ev.contDiff.comp_contDiffOn hg)
    (fun p hp ↦ ((hF.2 p.1 hp.1).fundamentalMatrix_posDef hp.2).det_pos.ne')
  have hrhs : ContDiffOn ℝ ∞ (fun p : E × E ↦ FinslerGeometry.sprayRHS F p.1 p.2) S :=
    ((contDiffOn_pair_fderiv_left hS hV).clm_apply contDiffOn_snd).sub
      (contDiffOn_pair_fderiv_left hS hL)
  have hsp : (fun p : E × E ↦ FinslerGeometry.sprayCoeff F p.1 p.2) = fun p ↦ (1 / 2 : ℝ) •
      ∑ i : Fin n, (∑ j : Fin n, (FinslerGeometry.fundamentalMatrix (F p.1) p.2)⁻¹ i j *
        FinslerGeometry.sprayRHS F p.1 p.2 (EuclideanSpace.single j 1)) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext p i; simp [FinslerGeometry.sprayCoeff_apply, sum_smul_single_apply, smul_eq_mul]
  rw [hsp]
  refine (contDiffOn_const (c := (1 / 2 : ℝ))).smul (ContDiffOn.sum fun i _ ↦ ?_)
  have hsum : ContDiffOn ℝ ∞ (fun p : E × E ↦
      ∑ j : Fin n, (FinslerGeometry.fundamentalMatrix (F p.1) p.2)⁻¹ i j *
        FinslerGeometry.sprayRHS F p.1 p.2 (EuclideanSpace.single j 1)) S := by
    refine ContDiffOn.sum fun j _ ↦ ?_
    let evM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      ((LinearMap.proj j).comp ((LinearMap.proj i).comp
        (Matrix.ofLinearEquiv ℝ).symm.toLinearMap)).toContinuousLinearMap
    let evR : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    exact (evM.contDiff.comp_contDiffOn hginv).mul (evR.contDiff.comp_contDiffOn hrhs)
  exact hsum.smul (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))

private lemma clm_apply_eq_sum_single (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    L y = ∑ b : Fin n, y b * L (EuclideanSpace.single b 1) := by
  conv_lhs => rw [euclideanSpace_eq_sum_single y]
  simp only [map_sum, map_smul, smul_eq_mul]
private lemma bilin_apply_self_eq_sum_single
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    B y y = ∑ b : Fin n, ∑ c : Fin n,
      B (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) * y b * y c := by
  rw [clm_apply_eq_sum_single (B y) y]
  have h1 : ∀ c : Fin n, B y (EuclideanSpace.single c 1) =
      ∑ b : Fin n, y b * B (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) := fun c ↦ by
    conv_lhs => rw [euclideanSpace_eq_sum_single y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Spray-Christoffel Identity**: for a smooth Finsler metric `F` on open `U` and `x ∈ U`,
`y ≠ 0`, the spray coefficients satisfy `G^a(x, y) = (1 / 2) ∑_{b,c} γ^a_{bc}(x, y) y^b y^c`. -/
theorem sprayCoeff_eq_half_finslerChristoffel
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) (a : Fin n) :
    FinslerGeometry.sprayCoeff F x y a =
      (1 / 2 : ℝ) * ∑ b : Fin n, ∑ c : Fin n, finslerChristoffel F x y a b c * y b * y c := by
  let E := EuclideanSpace ℝ (Fin n); let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton; have hmem : (x, y) ∈ S := ⟨hx, hy⟩
  have hV_cd : ContDiffOn ℝ ∞ (fun p : E × E ↦ FinslerGeometry.velDerivHalfSq F p.1 p.2) S :=
    contDiffOn_pair_fderiv_right hS (contDiffOn_uncurry_halfSq hF)
  have hg_cd : ContDiffOn ℝ ∞ (fun p : E × E ↦ FinslerGeometry.fundamentalTensor (F p.1) p.2) S :=
    contDiffOn_pair_fderiv_right hS hV_cd
  have hg_diff : ∀ i j : Fin n,
      DifferentiableAt ℝ (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y i j) x := fun i j ↦ by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1))
    exact (hasFDerivAt_pair_left ((ev.contDiff.comp_contDiffOn hg_cd).contDiffAt
      (hS.mem_nhds hmem) |>.differentiableAt (by simp))).differentiableAt
  have hsymm : ∀ i j k : Fin n,
      FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y i j) x k =
      FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y j i) x k := by
    intro i j k
    have hev : (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y i j) =ᶠ[𝓝 x]
        fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y j i := by
      filter_upwards [hU.mem_nhds hx] with z hz; exact (hF.2 z hz).fundamentalTensor_symm hy _ _
    simp only [FinslerGeometry.partialDeriv_apply, hev.fderiv_eq]
  have hRHS : ∀ d : Fin n, FinslerGeometry.sprayRHS F x y (EuclideanSpace.single d 1) =
      (1 / 2 : ℝ) * ∑ b : Fin n, ∑ c : Fin n,
        (FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y d c) x b +
          FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b d) x c -
          FinslerGeometry.partialDeriv
            (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b c) x d) * y b * y c := by
    intro d
    rw [FinslerGeometry.sprayRHS_apply]
    have hV_diff : DifferentiableAt ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq F z y) x :=
      (hasFDerivAt_pair_left
        ((hV_cd.contDiffAt (hS.mem_nhds hmem)).differentiableAt (by simp))).differentiableAt
    let evd : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single d 1)
    have h1_ev : fderiv ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq F z y) x y
          (EuclideanSpace.single d 1) =
        fderiv ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq F z y (EuclideanSpace.single d 1)) x y :=
      (DFunLike.congr_fun (evd.hasFDerivAt.comp x hV_diff.hasFDerivAt).fderiv y).symm
    have h1_eq : (fun z ↦ FinslerGeometry.velDerivHalfSq F z y (EuclideanSpace.single d 1)) =ᶠ[𝓝 x]
        fun z ↦ ∑ c : Fin n, FinslerGeometry.fundamentalMatrix (F z) y d c * y c := by
      filter_upwards [hU.mem_nhds hx] with z hz
      rw [FinslerGeometry.velDerivHalfSq_apply, ← (hF.2 z hz).fundamentalTensor_apply_self_right hy,
        clm_apply_eq_sum_single (FinslerGeometry.fundamentalTensor (F z) y
          (EuclideanSpace.single d 1)) y]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [FinslerGeometry.fundamentalMatrix_apply, mul_comm]
    have h1_val :
        fderiv ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq F z y) x y (EuclideanSpace.single d 1) =
          ∑ b : Fin n, ∑ c : Fin n,
            FinslerGeometry.partialDeriv
              (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y d c) x b * y b * y c := by
      rw [h1_ev, h1_eq.fderiv_eq, clm_apply_eq_sum_single _ y]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [fderiv_fun_sum fun c _ ↦ (hg_diff d c).mul_const (y c), sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [fderiv_mul_const (hg_diff d c), smul_apply, smul_eq_mul,
        FinslerGeometry.partialDeriv_apply]; ring
    have h2_eq : (fun z ↦ FinslerGeometry.halfSq (F z) y) =ᶠ[𝓝 x]
        fun z ↦ (1 / 2 : ℝ) * ∑ b : Fin n, ∑ c : Fin n,
          FinslerGeometry.fundamentalMatrix (F z) y b c * y b * y c := by
      filter_upwards [hU.mem_nhds hx] with z hz
      rw [FinslerGeometry.halfSq_apply, ← (hF.2 z hz).fundamentalTensor_apply_self_self hy,
        bilin_apply_self_eq_sum_single, one_div]; rfl
    have h2_val : FinslerGeometry.posDerivHalfSq F x y (EuclideanSpace.single d 1) =
        (1 / 2 : ℝ) * ∑ b : Fin n, ∑ c : Fin n,
          FinslerGeometry.partialDeriv
            (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b c) x d * y b * y c := by
      rw [FinslerGeometry.posDerivHalfSq_apply, h2_eq.fderiv_eq,
        fderiv_const_mul (DifferentiableAt.fun_sum fun b _ ↦
          DifferentiableAt.fun_sum fun c _ ↦ ((hg_diff b c).mul_const _).mul_const _),
        smul_apply, smul_eq_mul, fderiv_fun_sum fun b _ ↦
          DifferentiableAt.fun_sum fun c _ ↦ ((hg_diff b c).mul_const _).mul_const _, sum_apply]
      congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [fderiv_fun_sum fun c _ ↦ ((hg_diff b c).mul_const _).mul_const _, sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [fderiv_mul_const ((hg_diff b c).mul_const _), smul_apply, fderiv_mul_const (hg_diff b c),
        smul_apply, smul_eq_mul, smul_eq_mul, FinslerGeometry.partialDeriv_apply]; ring
    have hswap : ∑ b : Fin n, ∑ c : Fin n,
          FinslerGeometry.partialDeriv
            (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y d c) x b * y b * y c =
        ∑ b : Fin n, ∑ c : Fin n,
          FinslerGeometry.partialDeriv
            (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b d) x c * y b * y c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [hsymm d b c]; ring
    rw [h1_val, h2_val]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hswap]; ring
  rw [FinslerGeometry.sprayCoeff_apply]
  simp only [hRHS, finslerChristoffel_apply]
  congr 1
  let g := fun b c d ↦ (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ a d *
    (FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y d c) x b +
      FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b d) x c -
      FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b c) x d) *
    y b * y c
  have hL : ∑ d : Fin n, (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ a d *
        ((1 / 2 : ℝ) * ∑ b : Fin n, ∑ c : Fin n,
          (FinslerGeometry.partialDeriv
              (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y d c) x b +
            FinslerGeometry.partialDeriv
              (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b d) x c -
            FinslerGeometry.partialDeriv
              (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b c) x d) * y b * y c) =
      (1 / 2 : ℝ) * ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n, g b c d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← mul_assoc, mul_comm ((FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ a d), mul_assoc,
      Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by simp only [g]; ring
  have hR : ∑ b : Fin n, ∑ c : Fin n,
        ((1 / 2 : ℝ) * ∑ d : Fin n, (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ a d *
          (FinslerGeometry.partialDeriv
              (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y d c) x b +
            FinslerGeometry.partialDeriv
              (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b d) x c -
            FinslerGeometry.partialDeriv
              (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y b c) x d)) * y b * y c =
      (1 / 2 : ℝ) * ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, g b c d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ), Finset.sum_mul, Finset.sum_mul]
  rw [hL, hR]; congr 1
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

/-- Second-order semispray operator
`Γ(f)(q) = ∑_a y⁽¹⁾^a ∂f/∂x^a + 2 ∑_a y⁽²⁾^a ∂f/∂y⁽¹⁾^a`. -/
noncomputable def semisprayOp (f : Osc2Coord n → ℝ) (q : Osc2Coord n) : ℝ :=
  ∑ a : Fin n, q.2.1 a * partialX f q a + 2 * ∑ a : Fin n, q.2.2 a * partialY1 f q a
/-- Defining formula for `PaperLib.Manifold.Osc2.semisprayOp`. -/
theorem semisprayOp_def (f : Osc2Coord n → ℝ) : semisprayOp f = fun q ↦
    ∑ a : Fin n, q.2.1 a * partialX f q a + 2 * ∑ a : Fin n, q.2.2 a * partialY1 f q a := by rfl
@[simp, grind =] theorem semisprayOp_apply (f : Osc2Coord n → ℝ) (q : Osc2Coord n) :
    semisprayOp f q =
      ∑ a : Fin n, q.2.1 a * partialX f q a + 2 * ∑ a : Fin n, q.2.2 a * partialY1 f q a := by rfl

/-- Canonical prolongation of a Finsler metric `F` on `ℝⁿ` to a nonlinear connection on `Osc2`. -/
noncomputable def finslerNonlinearConnection
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : NonlinearConnection n where
  dualM1 q a b := FinslerGeometry.nonlinearConn F q.1 q.2.1 (EuclideanSpace.single b 1) a
  dualM2 q a b := (1 / 2 : ℝ) * (semisprayOp
      (fun p ↦ FinslerGeometry.nonlinearConn F p.1 p.2.1 (EuclideanSpace.single b 1) a) q +
    ∑ d : Fin n, FinslerGeometry.nonlinearConn F q.1 q.2.1 (EuclideanSpace.single d 1) a *
      FinslerGeometry.nonlinearConn F q.1 q.2.1 (EuclideanSpace.single b 1) d)
/-- Defining formula for `PaperLib.Manifold.Osc2.finslerNonlinearConnection`. -/
theorem finslerNonlinearConnection_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    finslerNonlinearConnection F =
      ⟨fun q a b ↦ FinslerGeometry.nonlinearConn F q.1 q.2.1 (EuclideanSpace.single b 1) a,
       fun q a b ↦ (1 / 2 : ℝ) * (semisprayOp
           (fun p ↦ FinslerGeometry.nonlinearConn F p.1 p.2.1 (EuclideanSpace.single b 1) a) q +
         ∑ d : Fin n, FinslerGeometry.nonlinearConn F q.1 q.2.1 (EuclideanSpace.single d 1) a *
           FinslerGeometry.nonlinearConn F q.1 q.2.1 (EuclideanSpace.single b 1) d)⟩ := by rfl
@[simp, grind =] theorem finslerNonlinearConnection_dualM1
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q : Osc2Coord n) (a b : Fin n) :
    (finslerNonlinearConnection F).dualM1 q a b =
      FinslerGeometry.nonlinearConn F q.1 q.2.1 (EuclideanSpace.single b 1) a := by rfl
@[simp, grind =] theorem finslerNonlinearConnection_dualM2
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q : Osc2Coord n) (a b : Fin n) :
    (finslerNonlinearConnection F).dualM2 q a b = (1 / 2 : ℝ) * (semisprayOp
        (fun p ↦ FinslerGeometry.nonlinearConn F p.1 p.2.1 (EuclideanSpace.single b 1) a) q +
      ∑ d : Fin n, FinslerGeometry.nonlinearConn F q.1 q.2.1 (EuclideanSpace.single d 1) a *
        FinslerGeometry.nonlinearConn F q.1 q.2.1 (EuclideanSpace.single b 1) d) := by rfl

/-- The canonical Finsler nonlinear connection of the flat Euclidean metric vanishes identically. -/
theorem finslerNonlinearConnection_euclidean_eq_zero (n : ℕ) :
    finslerNonlinearConnection (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) =
      NonlinearConnection.zero n := by
  ext q a b <;> simp [FinslerGeometry.nonlinearConn_euclidean]

/-- Differentiability of `finslerNonlinearConnection F` at `q` with `q.1 ∈ U` and `q.2.1 ≠ 0`
whenever `F` is a smooth Finsler metric on open `U`. -/
theorem finslerNonlinearConnection_differentiableAt
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U)
    {q : Osc2Coord n} (hq1 : q.1 ∈ U) (hq2 : q.2.1 ≠ 0) :
    (finslerNonlinearConnection F).DifferentiableAt q := by
  let E := EuclideanSpace ℝ (Fin n); let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  have hNC : ContDiffOn ℝ ∞ (fun p : E × E ↦ FinslerGeometry.nonlinearConn F p.1 p.2) S :=
    contDiffOn_pair_fderiv_right hS (contDiffOn_uncurry_sprayCoeff hU hF)
  let proj12 : Osc2Coord n →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E (E × E)).prod
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E)))
  have hmem : (q.1, q.2.1) ∈ S := ⟨hq1, Set.mem_compl_singleton_iff.mpr hq2⟩
  have hcoord : ∀ a b : Fin n, ContDiffAt ℝ ∞ (fun p : Osc2Coord n ↦
      FinslerGeometry.nonlinearConn F p.1 p.2.1 (EuclideanSpace.single b 1) a) q := fun a b ↦ by
    let ev : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (EuclideanSpace.proj a).comp (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single b 1))
    exact ev.contDiff.contDiffAt.comp q
      ((hNC.contDiffAt (hS.mem_nhds hmem)).comp q proj12.contDiff.contDiffAt)
  intro a b
  refine ⟨(hcoord a b).differentiableAt (by simp), ?_⟩
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun p : Osc2Coord n ↦
      FinslerGeometry.nonlinearConn F p.1 p.2.1 (EuclideanSpace.single b 1) a)) q :=
    ((hcoord a b).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hsemi : DifferentiableAt ℝ (semisprayOp fun p ↦
      FinslerGeometry.nonlinearConn F p.1 p.2.1 (EuclideanSpace.single b 1) a) q :=
    (DifferentiableAt.fun_sum fun c _ ↦ (coordY1CLM c).differentiableAt.mul
      ((ContinuousLinearMap.apply ℝ ℝ (basisX c)).differentiableAt.comp q hfd)).add
    ((DifferentiableAt.fun_sum fun c _ ↦ (coordY2CLM c).differentiableAt.mul
      ((ContinuousLinearMap.apply ℝ ℝ (basisY1 c)).differentiableAt.comp q hfd)).const_mul 2)
  have hquad : DifferentiableAt ℝ (fun p : Osc2Coord n ↦ ∑ d : Fin n,
      FinslerGeometry.nonlinearConn F p.1 p.2.1 (EuclideanSpace.single d 1) a *
        FinslerGeometry.nonlinearConn F p.1 p.2.1 (EuclideanSpace.single b 1) d) q :=
    DifferentiableAt.fun_sum fun d _ ↦
      ((hcoord a d).differentiableAt (by simp)).mul ((hcoord d b).differentiableAt (by simp))
  exact (hsemi.add hquad).const_mul (1 / 2 : ℝ)

/-! ### 5. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `Osc2Coord 1`, a differentiable nonlinear connection with
`M_{(1)0}^0(q) = y⁽¹⁾^0` and `M_{(2)0}^0 = 0` has `N_{(2)0}^0 = -1` and `B_{(11)00}^0 = 1` at
`(0, e₀, 0)`. -/
private theorem nonlinearConnection_nontrivial_witness :
    ∃ (N : NonlinearConnection 1) (q : Osc2Coord 1),
      N.DifferentiableAt q ∧ N.primalN2 q 0 0 = -1 ∧ N.nonholB11 q 0 0 0 = 1 := by
  let N : NonlinearConnection 1 := { dualM1 := fun p _ _ ↦ p.2.1 0, dualM2 := fun _ _ _ ↦ 0 }
  let q : Osc2Coord 1 := (0, EuclideanSpace.single 0 1, 0)
  refine ⟨N, q, fun _ _ ↦ ⟨(coordY1CLM 0).differentiableAt, differentiableAt_const 0⟩, ?_, ?_⟩
  · simp [N, q, EuclideanSpace.single]
  · simp only [NonlinearConnection.nonholB11_apply, NonlinearConnection.primalN1_apply,
      NonlinearConnection.derivV1_apply, N]
    rw [fderiv_coordY1]; simp [coordY1CLM, EuclideanSpace.single]

end FinslerProlongation

end PaperLib.Manifold.Osc2
