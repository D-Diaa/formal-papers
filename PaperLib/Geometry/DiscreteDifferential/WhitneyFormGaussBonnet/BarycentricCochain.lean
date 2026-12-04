module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Smooth Barycentric Coordinates, Iterated 1-Form Wedges, and 2-Complex Euler Double Counting

This module develops smooth affine and standard-simplex barycentric coordinate calculus, iterated
wedge products of continuous `1`-forms, and combinatorial surface Euler double counting on finite
2-dimensional abstract simplicial complexes:

- **Affine barycentric 0-forms and 1-forms** (`baryCoord`, `baryDiffOneForm`): smoothness, Fréchet
  differentiability, partition-of-unity sum `∑ λ_i = 1`, vanishing differential sum `∑ dλ_i = 0`,
  closedness `d(dλ_i) = 0`, and edge evaluation `dλ_i(b_j - b_l) = δ_{ij} - δ_{il}` over an
  arbitrary index type `ι`.
- **Canonical standard simplex barycentric forms** (`contDiff_coordBarycentric`,
  `differentiable_coordBarycentric`, `stdBaryDiffOneForm`): smoothness and differentials of
  `Affine.Simplex.coordBarycentric` on `EuclideanSpace ℝ (Fin m)`, closedness, coordinate-sum
  vanishing, and standard basis evaluation.
- **Iterated wedge product of 1-forms** (`wedgeOneForms`): recursive `k`-fold wedge via
  `ContinuousAlternatingMap.wedge`, explicit determinant / signed-permutation expansion,
  antisymmetry under index swaps, vanishing under repeated factors, standard Euclidean volume-form
  normalization, and exterior derivative of `f • ω` for constant `ω`.
- **Simplicial Euler characteristic and 2-manifold double counting** (`simplicialEulerChar`,
  `incidentTriangleCount`, `vertexTriangleCount`, `isBoundaryRidgeVertex`, `boundaryVertexDegree`):
  bridge `simplicialEulerChar_eq_eulerChar` to `AbstractSimplicialComplex.eulerChar`, edge-ridge
  characterizations via `K.IsBoundaryRidge 2` / `K.IsInteriorRidge 2`, edge–triangle handshaking
  `3F = ∑_e deg(e)`, boundary handshaking `2 E_bd = ∑_v deg_bd(v)`, the unconditional surface defect
  formula `2 V_int + V_bd - F = 2 χ(K) + (E_bd - V_bd)`, and its exact `deg_bd = 2` corollary.
- **Concrete positive and negative witnesses**: `⊤ : AbstractSimplicialComplex (Fin 3)` paired with
  `stdEuclideanSimplex 2`, and a pinched 2-triangle bowtie on `Fin 5` exhibiting `E_bd = 6 ≠ 5`.

All declarations use standard Lean axioms.

## Main declarations

- `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.baryCoord`,
  `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.baryDiffOneForm`,
  `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.stdBaryDiffOneForm`,
  `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.wedgeOneForms`.
- `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.extDeriv_smul_const_form`,
  `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.wedgeOneForms_alternating_swap`,
  `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.wedgeOneForms_apply_stdBasis`.
- `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.simplicialEulerChar`,
  `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.simplicialEulerChar_eq_eulerChar`,
  `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.isBoundaryRidgeVertex`,
  `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.three_mul_faceCount_eq_sum_incidentTriangleCount`,
  `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds.combinatorial_surface_euler_doubleCount`,
  and (in `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds`)
  `two_mul_boundaryEdgeCount_eq_sum_boundaryVertexDegree`.
-/

public section

namespace PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds

/-! ### 1. Smooth barycentric coordinates and alternating multi-wedge algebra -/

section BarycentricForms

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `i`-th barycentric coordinate function `λ_i` associated to an affine basis `b` on `E`. -/
noncomputable def baryCoord (b : AffineBasis ι ℝ E) (i : ι) (x : E) : ℝ :=
  b.coord i x

/-- Definitional equation for `baryCoord`. -/
theorem baryCoord_def (b : AffineBasis ι ℝ E) (i : ι) :
    baryCoord b i = fun x ↦ b.coord i x := by rfl

/-- Pointwise evaluation of `baryCoord`. -/
@[grind =]
theorem baryCoord_apply (b : AffineBasis ι ℝ E) (i : ι) (x : E) :
    baryCoord b i x = b.coord i x := by rfl

/-- Evaluating `baryCoord b i` at the matching vertex `b i` returns `1`. -/
@[simp]
theorem baryCoord_apply_eq (b : AffineBasis ι ℝ E) (i : ι) :
    baryCoord b i (b i) = 1 :=
  b.coord_apply_eq i

/-- Evaluating `baryCoord b i` at a distinct vertex `b j` (`i ≠ j`) returns `0`. -/
@[simp]
theorem baryCoord_apply_ne (b : AffineBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    baryCoord b i (b j) = 0 :=
  b.coord_apply_ne hij

/-- Vertex evaluation Kronecker delta formula `baryCoord b i (b j) = if i = j then 1 else 0`. -/
theorem baryCoord_apply_vertex [DecidableEq ι] (b : AffineBasis ι ℝ E) (i j : ι) :
    baryCoord b i (b j) = if i = j then 1 else 0 :=
  b.coord_apply i j

/-- Barycentric coordinates of any point `x : E` sum to `1`. -/
@[simp]
theorem sum_baryCoord_eq_one [Fintype ι] (b : AffineBasis ι ℝ E) (x : E) :
    ∑ i : ι, baryCoord b i x = 1 :=
  b.sum_coord_apply_eq_one x

private noncomputable def baryCoordCAM [Finite ι] (b : AffineBasis ι ℝ E) (i : ι) :
    E →ᴬ[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ E := Module.Finite.of_basis (b.basisOf i)
  { toAffineMap := b.coord i
    cont := by
      have heq : (b.coord i : E → ℝ) = fun x ↦ (b.coord i).linear x + b.coord i 0 := by
        ext x
        simpa [vadd_eq_add] using (b.coord i).map_vadd (0 : E) x
      change Continuous (b.coord i : E → ℝ)
      rw [heq]
      exact (b.coord i).linear.continuous_of_finiteDimensional.add continuous_const }

private theorem coe_baryCoordCAM [Finite ι] (b : AffineBasis ι ℝ E) (i : ι) :
    ⇑(baryCoordCAM b i) = baryCoord b i := by rfl

/-- Each barycentric coordinate function `baryCoord b i` is `C^n` smooth for every `n`. -/
@[fun_prop]
theorem contDiff_baryCoord [Finite ι] (b : AffineBasis ι ℝ E) (i : ι) {n : WithTop ℕ∞} :
    ContDiff ℝ n (baryCoord b i) := by
  rw [← coe_baryCoordCAM]
  exact (baryCoordCAM b i).contDiff

/-- Each barycentric coordinate function `baryCoord b i` is everywhere Fréchet differentiable. -/
@[fun_prop]
theorem differentiable_baryCoord [Finite ι] (b : AffineBasis ι ℝ E) (i : ι) :
    Differentiable ℝ (baryCoord b i) := by
  rw [← coe_baryCoordCAM]
  exact (baryCoordCAM b i).differentiable

/-- The Fréchet derivative of `baryCoord b i` at any `x` equals the linear part of `b.coord i`. -/
@[simp, grind =]
theorem fderiv_baryCoord_apply [Finite ι] (b : AffineBasis ι ℝ E) (i : ι) (x v : E) :
    fderiv ℝ (baryCoord b i) x v = (b.coord i).linear v := by
  rw [← coe_baryCoordCAM, (baryCoordCAM b i).fderiv]
  rfl

/-- Exterior derivative `dλ_i` of the `i`-th barycentric coordinate function as a `1`-form
on `E`. -/
noncomputable def baryDiffOneForm (b : AffineBasis ι ℝ E) (i : ι) :
    E → E [⋀^Fin 1]→L[ℝ] ℝ :=
  extDeriv (fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (baryCoord b i x))

/-- Definitional equation for `baryDiffOneForm`. -/
theorem baryDiffOneForm_def (b : AffineBasis ι ℝ E) (i : ι) :
    baryDiffOneForm b i =
      extDeriv (fun x ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (baryCoord b i x)) := by
  rfl

/-- Pointwise evaluation of `baryDiffOneForm b i x` on a `1`-tuple of tangent vectors `v`. -/
@[simp, grind =]
theorem baryDiffOneForm_apply [Finite ι] (b : AffineBasis ι ℝ E) (i : ι) (x : E)
    (v : Fin 1 → E) :
    baryDiffOneForm b i x v = (b.coord i).linear (v 0) := by
  rw [baryDiffOneForm_def, extDeriv_constOfIsEmpty]
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  exact fderiv_baryCoord_apply b i x (v 0)

/-- The `1`-forms `baryDiffOneForm b i` satisfy `∑ i, dλ_i = 0` at every point `x`. -/
@[simp]
theorem sum_baryDiffOneForm_eq_zero [Fintype ι] (b : AffineBasis ι ℝ E) (x : E) :
    ∑ i : ι, baryDiffOneForm b i x = 0 := by
  obtain ⟨i₀⟩ := b.nonempty
  ext v
  simp only [ContinuousAlternatingMap.sum_apply, baryDiffOneForm_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have hlin : ∀ i : ι,
      (b.coord i).linear (v 0) = b.coord i (v 0 + b i₀) - b.coord i (b i₀) := fun i ↦ by
    have hm := (b.coord i).map_vadd (b i₀) (v 0)
    rw [vadd_eq_add, vadd_eq_add] at hm
    linarith
  simp_rw [hlin, Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, sub_self]

/-- The `1`-form `baryDiffOneForm b i` is constant in `x`, hence `C^n` smooth for every `n`. -/
@[fun_prop]
theorem contDiff_baryDiffOneForm [Finite ι] (b : AffineBasis ι ℝ E) (i : ι)
    {n : WithTop ℕ∞} : ContDiff ℝ n (baryDiffOneForm b i) := by
  have hconst : baryDiffOneForm b i = fun _ ↦ baryDiffOneForm b i 0 := by
    ext x v
    simp only [baryDiffOneForm_apply]
  rw [hconst]
  exact contDiff_const

/-- Closedness of barycentric `1`-forms: `d(dλ_i) = 0` everywhere. -/
@[simp, grind =]
theorem extDeriv_baryDiffOneForm_eq_zero [Finite ι] (b : AffineBasis ι ℝ E) (i : ι) (x : E) :
    extDeriv (baryDiffOneForm b i) x = 0 := by
  have hconst : baryDiffOneForm b i = fun _ ↦ baryDiffOneForm b i 0 := by
    ext y v
    simp only [baryDiffOneForm_apply]
  rw [hconst, extDeriv, fderiv_const_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

/-- Edge evaluation identity `dλ_i(b_j - b_l) = δ_{ij} - δ_{il}`. -/
@[grind =]
theorem baryDiffOneForm_edge [Finite ι] [DecidableEq ι] (b : AffineBasis ι ℝ E)
    (i j l : ι) (x : E) :
    baryDiffOneForm b i x ![b j - b l] =
      (if i = j then (1 : ℝ) else 0) - (if i = l then 1 else 0) := by
  rw [baryDiffOneForm_apply, Matrix.cons_val_zero]
  have hm := (b.coord i).map_vadd (b l) (b j - b l)
  rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at hm
  have hlin : (b.coord i).linear (b j - b l) = b.coord i (b j) - b.coord i (b l) := by linarith
  rw [hlin, b.coord_apply, b.coord_apply]

end BarycentricForms

section StandardSimplexForms

/-- Each canonical barycentric coordinate `Affine.Simplex.coordBarycentric · i` on
`EuclideanSpace ℝ (Fin m)` is `C^n` smooth for every `n`. -/
@[fun_prop]
theorem contDiff_coordBarycentric (m : ℕ) (i : Fin (m + 1)) {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun x : EuclideanSpace ℝ (Fin m) ↦ Affine.Simplex.coordBarycentric x i) := by
  induction i using Fin.cases with
  | zero =>
    have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ Affine.Simplex.coordBarycentric x 0) =
        fun x ↦ (1 : ℝ) - ∑ j : Fin m, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j) x := by
      ext x
      simp
    rw [heq]
    exact contDiff_const.sub
      (ContDiff.sum fun j _ ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j).contDiff)
  | succ j =>
    have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ Affine.Simplex.coordBarycentric x j.succ) =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j) := by
      ext x
      simp
    rw [heq]
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j).contDiff

/-- Each canonical barycentric coordinate `Affine.Simplex.coordBarycentric · i` on
`EuclideanSpace ℝ (Fin m)` is everywhere Fréchet differentiable. -/
@[fun_prop]
theorem differentiable_coordBarycentric (m : ℕ) (i : Fin (m + 1)) :
    Differentiable ℝ
      (fun x : EuclideanSpace ℝ (Fin m) ↦ Affine.Simplex.coordBarycentric x i) :=
  (contDiff_coordBarycentric m i (n := 1)).differentiable one_ne_zero

/-- Exterior derivative `dλ_i` of the `i`-th canonical barycentric coordinate on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def stdBaryDiffOneForm (m : ℕ) (i : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m)) [⋀^Fin 1]→L[ℝ] ℝ :=
  extDeriv (fun x ↦
    ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin m)) (Fin 0)
      (Affine.Simplex.coordBarycentric x i))

/-- Definitional equation for `stdBaryDiffOneForm`. -/
theorem stdBaryDiffOneForm_def (m : ℕ) (i : Fin (m + 1)) :
    stdBaryDiffOneForm m i =
      extDeriv (fun x ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin m)) (Fin 0)
          (Affine.Simplex.coordBarycentric x i)) := by rfl

private theorem fderiv_coordBarycentric_apply (m : ℕ) (i : Fin (m + 1))
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦ Affine.Simplex.coordBarycentric y i) x v =
      Fin.cases (- ∑ j : Fin m, v j) (fun k ↦ v k) i := by
  induction i using Fin.cases with
  | zero =>
    let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      - ∑ j : Fin m, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j
    have hfun : (fun y : EuclideanSpace ℝ (Fin m) ↦ Affine.Simplex.coordBarycentric y 0) =
        fun y ↦ 1 + L y := by
      ext y
      simp [L, sub_eq_add_neg]
    have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦
        Affine.Simplex.coordBarycentric y 0) x = L := by
      rw [hfun]
      exact ((L.hasFDerivAt (x := x)).const_add 1).fderiv
    rw [hfderiv]
    simp [L]
  | succ k =>
    have hfun : (fun y : EuclideanSpace ℝ (Fin m) ↦ Affine.Simplex.coordBarycentric y k.succ) =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) k) := by
      ext y
      simp
    have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦
        Affine.Simplex.coordBarycentric y k.succ) x =
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) k := by
      rw [hfun]
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) k).hasFDerivAt.fderiv
    rw [hfderiv]
    simp

/-- Pointwise evaluation of `stdBaryDiffOneForm m i x` on a `1`-tuple of tangent vectors `v`. -/
@[grind =]
theorem stdBaryDiffOneForm_apply (m : ℕ) (i : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin m))
    (v : Fin 1 → EuclideanSpace ℝ (Fin m)) :
    stdBaryDiffOneForm m i x v = Fin.cases (- ∑ j : Fin m, v 0 j) (fun k ↦ v 0 k) i := by
  rw [stdBaryDiffOneForm_def, extDeriv_constOfIsEmpty]
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  exact fderiv_coordBarycentric_apply m i x (v 0)

/-- The canonical barycentric `1`-forms sum to `0` at every point `x`. -/
@[simp]
theorem sum_stdBaryDiffOneForm_eq_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin (m + 1), stdBaryDiffOneForm m i x = 0 := by
  ext v
  rw [ContinuousAlternatingMap.sum_apply, Fin.sum_univ_succ]
  simp only [stdBaryDiffOneForm_apply, Fin.cases_zero, Fin.cases_succ,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  ring

/-- Each canonical standard-simplex barycentric `1`-form is constant in `x`, hence `C^n` smooth. -/
@[fun_prop]
theorem contDiff_stdBaryDiffOneForm (m : ℕ) (i : Fin (m + 1)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (stdBaryDiffOneForm m i) := by
  have hconst : stdBaryDiffOneForm m i = fun _ ↦ stdBaryDiffOneForm m i 0 := by
    ext y v
    simp only [stdBaryDiffOneForm_apply]
  rw [hconst]
  exact contDiff_const

/-- Closedness of canonical standard-simplex barycentric `1`-forms: `d(dλ_i) = 0`. -/
@[simp, grind =]
theorem extDeriv_stdBaryDiffOneForm_eq_zero (m : ℕ) (i : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin m)) :
    extDeriv (stdBaryDiffOneForm m i) x = 0 := by
  have hconst : stdBaryDiffOneForm m i = fun _ ↦ stdBaryDiffOneForm m i 0 := by
    ext y v
    simp only [stdBaryDiffOneForm_apply]
  rw [hconst, extDeriv, fderiv_const_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

/-- Evaluation of `stdBaryDiffOneForm m i x` on the `j`-th standard basis vector `e_j`. -/
@[simp, grind =]
theorem stdBaryDiffOneForm_apply_single (m : ℕ) (i : Fin (m + 1)) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) :
    stdBaryDiffOneForm m i x ![EuclideanSpace.single j (1 : ℝ)] =
      Fin.cases (-1 : ℝ) (fun k ↦ if k = j then 1 else 0) i := by
  rw [stdBaryDiffOneForm_apply, Matrix.cons_val_zero]
  cases i using Fin.cases with
  | zero =>
    simp [PiLp.single_apply]
  | succ k =>
    simp [PiLp.single_apply, eq_comm]

end StandardSimplexForms

section WedgeOneForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated wedge product `α_0 ∧ α_1 ∧ ⋯ ∧ α_{k-1}` of `k` continuous `1`-forms on `E`, built
recursively via `ContinuousAlternatingMap.wedge`. -/
noncomputable def wedgeOneForms :
    ∀ {k : ℕ}, (Fin k → (E [⋀^Fin 1]→L[ℝ] ℝ)) → (E [⋀^Fin k]→L[ℝ] ℝ)
  | 0, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | _ + 1, α =>
    ContinuousAlternatingMap.wedge
      (wedgeOneForms (fun j ↦ α j.castSucc)) (α (Fin.last _))

/-- Zero-ary `wedgeOneForms` is the constant unit `0`-form. -/
@[simp, grind =]
theorem wedgeOneForms_zero (α : Fin 0 → (E [⋀^Fin 1]→L[ℝ] ℝ)) :
    wedgeOneForms α = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by rfl

/-- Inductive step for `wedgeOneForms`: wedging the prefix of length `k` with the last `1`-form. -/
@[simp, grind =]
theorem wedgeOneForms_succ {k : ℕ} (α : Fin (k + 1) → (E [⋀^Fin 1]→L[ℝ] ℝ)) :
    wedgeOneForms α =
      ContinuousAlternatingMap.wedge
        (wedgeOneForms (fun j : Fin k ↦ α j.castSucc)) (α (Fin.last k)) := by rfl

private theorem wedgeOneForms_apply_perm :
    ∀ {k : ℕ} (α : Fin k → (E [⋀^Fin 1]→L[ℝ] ℝ)) (v : Fin k → E),
      wedgeOneForms α v =
        ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, α i ![v (σ i)]
  | 0, α, v => by
    simp [wedgeOneForms_zero]
  | k + 1, α, v => by
    rw [wedgeOneForms_succ, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_apply]
    simp only [Nat.factorial_one, ContinuousLinearMap.mul_apply']
    have hih : ∀ (σ : Equiv.Perm (Fin (k + 1))),
        wedgeOneForms (fun j : Fin k ↦ α j.castSucc) (fun i ↦ v (σ (Fin.castAdd 1 i))) =
          ∑ τ : Equiv.Perm (Fin k),
            (Equiv.Perm.sign τ : ℝ) *
              ∏ i : Fin k, α i.castSucc ![v (σ ((τ i).castSucc))] := fun σ ↦ by
      rw [wedgeOneForms_apply_perm]
      rfl
    have hlast : ∀ (σ : Equiv.Perm (Fin (k + 1))),
        α (Fin.last k) (fun j : Fin 1 ↦ v (σ (Fin.natAdd k j))) =
          α (Fin.last k) ![v (σ (Fin.last k))] := fun σ ↦ by
      congr 1
      ext j
      fin_cases j
      rfl
    simp_rw [hih, hlast, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul,
      Nat.cast_one, mul_one, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
    have hconst : ∀ τ : Equiv.Perm (Fin k),
        (∑ σ : Equiv.Perm (Fin (k + 1)),
          (k.factorial : ℝ)⁻¹ * ((Equiv.Perm.sign σ : ℝ) *
            ((Equiv.Perm.sign τ : ℝ) *
              (∏ i : Fin k, α i.castSucc ![v (σ ((τ i).castSucc))]) *
              α (Fin.last k) ![v (σ (Fin.last k))]))) =
          (k.factorial : ℝ)⁻¹ * ∑ ρ : Equiv.Perm (Fin (k + 1)),
            (Equiv.Perm.sign ρ : ℝ) * ∏ i : Fin (k + 1), α i ![v (ρ i)] := fun τ ↦ by
      rw [← Finset.mul_sum]
      congr 1
      let τext : Equiv.Perm (Fin (k + 1)) := τ.viaFintypeEmbedding emb
      refine Fintype.sum_equiv (Equiv.mulRight τext) _ _ fun σ ↦ ?_
      have hsign : (Equiv.Perm.sign (σ * τext) : ℝ) =
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.viaFintypeEmbedding_sign]
        push_cast
        rfl
      have hprod : ∏ i : Fin (k + 1), α i ![v ((σ * τext) i)] =
          (∏ i : Fin k, α i.castSucc ![v (σ ((τ i).castSucc))]) *
            α (Fin.last k) ![v (σ (Fin.last k))] := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have happ : τext (i.castSucc) = (τ i).castSucc :=
            Equiv.Perm.viaFintypeEmbedding_apply_image τ emb i
          simp [Equiv.Perm.mul_apply, happ]
        · have hnot : Fin.last k ∉ Set.range emb := by
            rintro ⟨i, hi⟩
            exact Fin.castSucc_ne_last i hi
          have happ : τext (Fin.last k) = Fin.last k :=
            Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ emb hnot
          simp [Equiv.Perm.mul_apply, happ]
      simp only [Equiv.coe_mulRight]
      rw [hsign, hprod]
      ring
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hne : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Explicit determinant representation `wedgeOneForms α v = det (fun i j ↦ α i ![v j])`. -/
theorem wedgeOneForms_apply {k : ℕ} (α : Fin k → (E [⋀^Fin 1]→L[ℝ] ℝ)) (v : Fin k → E) :
    wedgeOneForms α v = Matrix.det (Matrix.of fun i j : Fin k ↦ α i ![v j]) := by
  rw [wedgeOneForms_apply_perm,
    ← Matrix.det_transpose (Matrix.of fun i j : Fin k ↦ α i ![v j]), Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [Matrix.transpose_apply, Matrix.of_apply]

/-- Permuting the `1`-form arguments scales `wedgeOneForms` by the permutation sign. -/
theorem wedgeOneForms_comp_perm {k : ℕ} (α : Fin k → (E [⋀^Fin 1]→L[ℝ] ℝ))
    (σ : Equiv.Perm (Fin k)) :
    wedgeOneForms (α ∘ σ) = (Equiv.Perm.sign σ : ℝ) • wedgeOneForms α := by
  ext v
  simp only [wedgeOneForms_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hsub : (Matrix.of fun i j : Fin k ↦ (α ∘ σ) i ![v j]) =
      (Matrix.of fun i j : Fin k ↦ α i ![v j]).submatrix σ id := rfl
  rw [hsub, Matrix.det_permute σ]

/-- Swapping two indices `i ≠ j` in `wedgeOneForms` negates the wedge product. -/
theorem wedgeOneForms_alternating_swap {k : ℕ} (α : Fin k → (E [⋀^Fin 1]→L[ℝ] ℝ))
    {i j : Fin k} (hij : i ≠ j) :
    wedgeOneForms (α ∘ Equiv.swap i j) = - wedgeOneForms α := by
  rw [wedgeOneForms_comp_perm, Equiv.Perm.sign_swap hij]
  simp

/-- If the family of `1`-forms `α` has a repeated entry (`¬ Function.Injective α`), then its
iterated wedge product vanishes. -/
theorem wedgeOneForms_eq_zero_of_not_injective {k : ℕ}
    (α : Fin k → (E [⋀^Fin 1]→L[ℝ] ℝ)) (h : ¬ Function.Injective α) :
    wedgeOneForms α = 0 := by
  obtain ⟨i, j, hij_eq, hij_ne⟩ : ∃ i j, α i = α j ∧ i ≠ j := by
    by_contra hnone
    push Not at hnone
    exact h fun a b hab ↦ hnone a b hab
  have hcomp : α ∘ Equiv.swap i j = α := by
    ext m v
    by_cases hmi : m = i
    · subst hmi; simp [hij_eq]
    · by_cases hmj : m = j
      · subst hmj; simp [hij_eq]
      · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]
  have hneg := wedgeOneForms_alternating_swap α hij_ne
  rw [hcomp] at hneg
  ext v
  have hv := congrFun (congrArg DFunLike.coe hneg) v
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply] at hv ⊢
  linarith

/-- On `EuclideanSpace ℝ (Fin k)`, the iterated wedge product of `dλ_1, ..., dλ_k` evaluates to
`1` on the standard orthonormal basis `(e_0, ..., e_{k-1})`. -/
@[simp]
theorem wedgeOneForms_apply_stdBasis (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    wedgeOneForms (fun j : Fin k ↦ stdBaryDiffOneForm k j.succ x)
      (fun j : Fin k ↦ EuclideanSpace.single j (1 : ℝ)) = 1 := by
  rw [wedgeOneForms_apply]
  have hmat : (Matrix.of fun i j : Fin k ↦ stdBaryDiffOneForm k i.succ x
      ![EuclideanSpace.single j (1 : ℝ)]) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    rw [Matrix.of_apply, stdBaryDiffOneForm_apply_single, Fin.cases_succ, Matrix.one_apply]
  rw [hmat, Matrix.det_one]

/-- Exterior derivative of a scalar-valued function `f` times a constant `k`-form `ω`:
`d(f • ω) = (df) ∧ ω`. -/
theorem extDeriv_smul_const_form {k : ℕ} {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (ω : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k + 1) → E) :
    extDeriv (fun y ↦ f y • ω) x v =
      ContinuousAlternatingMap.wedge
        (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) x) ω
        (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  have hfderiv : fderiv ℝ (fun y ↦ f y • ω) x = (fderiv ℝ f x).smulRight ω :=
    (hf.hasFDerivAt.smul_const ω).fderiv
  rw [extDeriv, hfderiv, ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_wedge,
    extDeriv_constOfIsEmpty]

end WedgeOneForms

/-! ### 2. Simplicial Euler characteristic and 2-manifold combinatorial double counting -/

section SimplicialEulerDoubleCounting

variable {ι : Type*}

/-- Truncated simplicial Euler characteristic `∑_{k = 0}^d (-1)^k f_k(K)` in dimension `d`. -/
noncomputable def simplicialEulerChar (K : AbstractSimplicialComplex ι) (d : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (K.faceCount k : ℤ)

/-- Definitional equation for `simplicialEulerChar`. -/
theorem simplicialEulerChar_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    simplicialEulerChar K d =
      ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (K.faceCount k : ℤ) := by rfl

/-- Expanded Euler characteristic `V - E + F` in dimension `2`. -/
theorem simplicialEulerChar_two (K : AbstractSimplicialComplex ι) :
    simplicialEulerChar K 2 =
      (K.faceCount 0 : ℤ) - (K.faceCount 1 : ℤ) + (K.faceCount 2 : ℤ) := by
  rw [simplicialEulerChar_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num
  ring

/-- On any finite complex `K` of dimension at most `d` (`∀ σ ∈ K, σ.card ≤ d + 1`),
`simplicialEulerChar K d` equals `K.eulerChar`. -/
theorem simplicialEulerChar_eq_eulerChar (K : AbstractSimplicialComplex ι) {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d + 1) :
    simplicialEulerChar K d = K.eulerChar := by
  rw [simplicialEulerChar_def, AbstractSimplicialComplex.eulerChar_eq_sum_faceCount hK hd]

/-- For any finite vertex type `ι`, `K.faceCount 0 = Fintype.card ι`. -/
@[simp, grind =]
theorem faceCount_zero_eq_card [Fintype ι] (K : AbstractSimplicialComplex ι) :
    K.faceCount 0 = Fintype.card ι := by
  have heq : {σ : Finset ι | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 0 + 1} =
      Set.range (fun v : ι ↦ ({v} : Finset ι)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨-, hc⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨K.singleton_mem v, Finset.card_singleton v⟩
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, heq,
    Set.ncard_range_of_injective Finset.singleton_injective, Nat.card_eq_fintype_card]

/-- Number of triangles (`2`-cells) of `K` containing a given `1`-cell `e`. -/
noncomputable def incidentTriangleCount (K : AbstractSimplicialComplex ι)
    (e : K.RealizationCell 1) : ℕ :=
  (K.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1).ncard

/-- Definitional equation for `incidentTriangleCount`. -/
theorem incidentTriangleCount_def (K : AbstractSimplicialComplex ι)
    (e : K.RealizationCell 1) :
    incidentTriangleCount K e =
      (K.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1).ncard := by rfl

/-- `incidentTriangleCount K e` equals
`(K.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1).ncard`. -/
theorem incidentTriangleCount_eq_ncard_incidentFacets (K : AbstractSimplicialComplex ι)
    (e : K.RealizationCell 1) :
    incidentTriangleCount K e =
      (K.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1).ncard := by
  rw [incidentTriangleCount_def]

private theorem incidentTriangleCount_eq_filter [Finite ι] (K : AbstractSimplicialComplex ι)
    (e : K.RealizationCell 1) [Fintype (K.RealizationCell 2)]
    [DecidablePred (fun t : K.RealizationCell 2 ↦ e.1.1 ⊆ t.1.1)] :
    incidentTriangleCount K e =
      (Finset.univ.filter fun t : K.RealizationCell 2 ↦ e.1.1 ⊆ t.1.1).card := by
  have hfin : K.faces.Finite := Set.toFinite _
  have hfin_inc :=
    K.toPreAbstractSimplicialComplex.finite_incidentFacets_of_finite_faces hfin 2 e.1.1
  rw [incidentTriangleCount_def, Set.ncard_eq_toFinset_card _ hfin_inc]
  refine Finset.card_bij (fun σ hσ ↦
      let h := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
        ((Set.Finite.mem_toFinset hfin_inc).mp hσ)
      ⟨⟨σ, h.1⟩, h.2.2⟩) ?_ ?_ ?_
  · intro σ hσ
    rw [Set.Finite.mem_toFinset, PreAbstractSimplicialComplex.mem_incidentFacets_iff] at hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.2.1⟩
  · intro σ₁ _ σ₂ _ h
    exact congrArg (fun t : K.RealizationCell 2 ↦ t.1.1) h
  · intro t ht
    rw [Finset.mem_filter] at ht
    refine ⟨t.1.1, (Set.Finite.mem_toFinset hfin_inc).mpr
      (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨t.1.2, ht.2, t.2⟩), rfl⟩

/-- A `1`-cell `e` is a boundary `2`-ridge iff `incidentTriangleCount K e = 1`. -/
theorem isBoundaryRidge_two_iff_incidentTriangleCount_eq_one [Finite ι]
    (K : AbstractSimplicialComplex ι) (e : K.RealizationCell 1) :
    K.IsBoundaryRidge 2 e.1.1 ↔ incidentTriangleCount K e = 1 := by
  have hfin : K.faces.Finite := Set.toFinite _
  rw [incidentTriangleCount_eq_ncard_incidentFacets,
    AbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isBoundaryRidge_iff_ncard_of_finite hfin]
  have hridge : K.toPreAbstractSimplicialComplex.IsRidge 2 e.1.1 :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨e.1.2, e.2⟩
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hridge, h⟩⟩

/-- A `1`-cell `e` is an interior `2`-ridge iff `incidentTriangleCount K e = 2`. -/
theorem isInteriorRidge_two_iff_incidentTriangleCount_eq_two [Finite ι]
    (K : AbstractSimplicialComplex ι) (e : K.RealizationCell 1) :
    K.IsInteriorRidge 2 e.1.1 ↔ incidentTriangleCount K e = 2 := by
  have hfin : K.faces.Finite := Set.toFinite _
  rw [incidentTriangleCount_eq_ncard_incidentFacets,
    AbstractSimplicialComplex.isInteriorRidge_iff,
    PreAbstractSimplicialComplex.isInteriorRidge_iff_ncard_of_finite hfin]
  have hridge : K.toPreAbstractSimplicialComplex.IsRidge 2 e.1.1 :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨e.1.2, e.2⟩
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hridge, h⟩⟩

/-- Number of triangles (`2`-cells) of `K` incident to a vertex `v`. -/
noncomputable def vertexTriangleCount (K : AbstractSimplicialComplex ι) (v : ι) : ℕ :=
  Set.ncard {t : K.RealizationCell 2 | v ∈ t.1.1}

/-- Definitional equation for `vertexTriangleCount`. -/
theorem vertexTriangleCount_def (K : AbstractSimplicialComplex ι) (v : ι) :
    vertexTriangleCount K v = Set.ncard {t : K.RealizationCell 2 | v ∈ t.1.1} := by rfl

private theorem vertexTriangleCount_eq_filter (K : AbstractSimplicialComplex ι)
    (v : ι) [Fintype (K.RealizationCell 2)]
    [DecidablePred (fun t : K.RealizationCell 2 ↦ v ∈ t.1.1)] :
    vertexTriangleCount K v =
      (Finset.univ.filter fun t : K.RealizationCell 2 ↦ v ∈ t.1.1).card := by
  rw [vertexTriangleCount_def, show {t : K.RealizationCell 2 | v ∈ t.1.1} =
      ↑(Finset.univ.filter fun t : K.RealizationCell 2 ↦ v ∈ t.1.1) from by
    ext t; simp, Set.ncard_coe_finset]

/-- A vertex `v` is a boundary ridge vertex if it lies in the `2`-pseudomanifold boundary
`(K.pseudomanifoldBoundary 2).vertices`. -/
def isBoundaryRidgeVertex (K : AbstractSimplicialComplex ι) (v : ι) : Prop :=
  v ∈ (K.pseudomanifoldBoundary 2).vertices

/-- Definitional characterization of `isBoundaryRidgeVertex`. -/
theorem isBoundaryRidgeVertex_def (K : AbstractSimplicialComplex ι) (v : ι) :
    isBoundaryRidgeVertex K v ↔ v ∈ (K.pseudomanifoldBoundary 2).vertices := Iff.rfl

/-- Characterization of `isBoundaryRidgeVertex K v`: `v` belongs to at least one boundary
`2`-ridge cell `e : K.RealizationCell 1`. -/
theorem isBoundaryRidgeVertex_iff_exists_isBoundaryRidge (K : AbstractSimplicialComplex ι)
    (v : ι) :
    isBoundaryRidgeVertex K v ↔
      ∃ e : K.RealizationCell 1, K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1 := by
  rw [isBoundaryRidgeVertex_def, AbstractSimplicialComplex.pseudomanifoldBoundary_def,
    PreAbstractSimplicialComplex.mem_vertices,
    PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨-, ρ, hρ, hvρ⟩
    have hρ' : K.IsBoundaryRidge 2 ρ := AbstractSimplicialComplex.isBoundaryRidge_iff.mpr hρ
    have hridge := PreAbstractSimplicialComplex.isRidge_iff.mp
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ).1
    exact ⟨⟨⟨ρ, hridge.1⟩, hridge.2⟩, hρ', Finset.singleton_subset_iff.mp hvρ⟩
  · rintro ⟨e, he, hve⟩
    exact ⟨Finset.singleton_nonempty v, e.1.1,
      AbstractSimplicialComplex.isBoundaryRidge_iff.mp he, Finset.singleton_subset_iff.mpr hve⟩

/-- Number of boundary `2`-ridge `1`-cells of `K` incident to vertex `v`. -/
noncomputable def boundaryVertexDegree (K : AbstractSimplicialComplex ι) (v : ι) : ℕ :=
  Set.ncard {e : K.RealizationCell 1 | K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1}

/-- Definitional equation for `boundaryVertexDegree`. -/
theorem boundaryVertexDegree_def (K : AbstractSimplicialComplex ι) (v : ι) :
    boundaryVertexDegree K v =
      Set.ncard {e : K.RealizationCell 1 | K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1} := by rfl

private theorem boundaryVertexDegree_eq_filter (K : AbstractSimplicialComplex ι)
    (v : ι) [Fintype (K.RealizationCell 1)]
    [DecidablePred (fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1)] :
    boundaryVertexDegree K v =
      (Finset.univ.filter fun e : K.RealizationCell 1 ↦
        K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1).card := by
  rw [boundaryVertexDegree_def, show {e : K.RealizationCell 1 |
      K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1} =
      ↑(Finset.univ.filter fun e : K.RealizationCell 1 ↦
        K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1) from by
    ext e; simp, Set.ncard_coe_finset]

/-- Number of boundary `2`-ridge `1`-cells of `K`. -/
noncomputable def boundaryEdgeCount (K : AbstractSimplicialComplex ι) : ℕ :=
  Set.ncard {e : K.RealizationCell 1 | K.IsBoundaryRidge 2 e.1.1}

/-- Definitional equation for `boundaryEdgeCount`. -/
theorem boundaryEdgeCount_def (K : AbstractSimplicialComplex ι) :
    boundaryEdgeCount K = Set.ncard {e : K.RealizationCell 1 | K.IsBoundaryRidge 2 e.1.1} := by
  rfl

private theorem boundaryEdgeCount_eq_filter (K : AbstractSimplicialComplex ι)
    [Fintype (K.RealizationCell 1)]
    [DecidablePred (fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1)] :
    boundaryEdgeCount K =
      (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1).card := by
  rw [boundaryEdgeCount_def, show {e : K.RealizationCell 1 | K.IsBoundaryRidge 2 e.1.1} =
      ↑(Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1) from by
    ext e; simp, Set.ncard_coe_finset]

/-- Number of interior `2`-ridge `1`-cells of `K`. -/
noncomputable def interiorEdgeCount (K : AbstractSimplicialComplex ι) : ℕ :=
  Set.ncard {e : K.RealizationCell 1 | K.IsInteriorRidge 2 e.1.1}

/-- Definitional equation for `interiorEdgeCount`. -/
theorem interiorEdgeCount_def (K : AbstractSimplicialComplex ι) :
    interiorEdgeCount K = Set.ncard {e : K.RealizationCell 1 | K.IsInteriorRidge 2 e.1.1} := by
  rfl

private theorem interiorEdgeCount_eq_filter (K : AbstractSimplicialComplex ι)
    [Fintype (K.RealizationCell 1)]
    [DecidablePred (fun e : K.RealizationCell 1 ↦ K.IsInteriorRidge 2 e.1.1)] :
    interiorEdgeCount K =
      (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsInteriorRidge 2 e.1.1).card := by
  rw [interiorEdgeCount_def, show {e : K.RealizationCell 1 | K.IsInteriorRidge 2 e.1.1} =
      ↑(Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsInteriorRidge 2 e.1.1) from by
    ext e; simp, Set.ncard_coe_finset]

/-- Number of boundary ridge vertices of `K`. -/
noncomputable def boundaryVertexCount (K : AbstractSimplicialComplex ι) : ℕ :=
  Set.ncard {v : ι | isBoundaryRidgeVertex K v}

/-- Definitional equation for `boundaryVertexCount`. -/
theorem boundaryVertexCount_def (K : AbstractSimplicialComplex ι) :
    boundaryVertexCount K = Set.ncard {v : ι | isBoundaryRidgeVertex K v} := by rfl

private theorem boundaryVertexCount_eq_filter [Fintype ι] (K : AbstractSimplicialComplex ι)
    [DecidablePred (fun v : ι ↦ isBoundaryRidgeVertex K v)] :
    boundaryVertexCount K =
      (Finset.univ.filter fun v : ι ↦ isBoundaryRidgeVertex K v).card := by
  rw [boundaryVertexCount_def, show {v : ι | isBoundaryRidgeVertex K v} =
      ↑(Finset.univ.filter fun v : ι ↦ isBoundaryRidgeVertex K v) from by
    ext v; simp, Set.ncard_coe_finset]

/-- Number of interior (non-boundary-ridge) vertices of `K`. -/
noncomputable def interiorVertexCount (K : AbstractSimplicialComplex ι) : ℕ :=
  Set.ncard {v : ι | ¬ isBoundaryRidgeVertex K v}

/-- Definitional equation for `interiorVertexCount`. -/
theorem interiorVertexCount_def (K : AbstractSimplicialComplex ι) :
    interiorVertexCount K = Set.ncard {v : ι | ¬ isBoundaryRidgeVertex K v} := by rfl

private theorem interiorVertexCount_eq_filter [Fintype ι] (K : AbstractSimplicialComplex ι)
    [DecidablePred (fun v : ι ↦ ¬ isBoundaryRidgeVertex K v)] :
    interiorVertexCount K =
      (Finset.univ.filter fun v : ι ↦ ¬ isBoundaryRidgeVertex K v).card := by
  rw [interiorVertexCount_def, show {v : ι | ¬ isBoundaryRidgeVertex K v} =
      ↑(Finset.univ.filter fun v : ι ↦ ¬ isBoundaryRidgeVertex K v) from by
    ext v; simp, Set.ncard_coe_finset]

private lemma card_realizationCell_eq_faceCount (K : AbstractSimplicialComplex ι)
    (k : ℕ) [Fintype (K.RealizationCell k)] :
    Fintype.card (K.RealizationCell k) = K.faceCount k := by
  rw [← Nat.card_eq_fintype_card, K.natCard_realizationCell_eq_faceCount]

section FiniteDoubleCounting

/-- Triangle–edge incidence double counting: `3 F = ∑ᶠ_e deg(e)`. -/
theorem three_mul_faceCount_eq_sum_incidentTriangleCount [Finite ι]
    (K : AbstractSimplicialComplex ι) :
    3 * K.faceCount 2 = ∑ᶠ e : K.RealizationCell 1, incidentTriangleCount K e := by
  classical
  have hfin : K.faces.Finite := Set.toFinite _
  have _ : Finite (K.RealizationCell 1) := K.finite_realizationCell_of_finite hfin
  have _ : Finite (K.RealizationCell 2) := K.finite_realizationCell_of_finite hfin
  let _ : Fintype (K.RealizationCell 1) := Fintype.ofFinite _
  let _ : Fintype (K.RealizationCell 2) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hdeg : ∀ t : K.RealizationCell 2,
      (Finset.univ.filter fun e : K.RealizationCell 1 ↦ e.1.1 ⊆ t.1.1).card = 3 := by
    intro t
    have hbij : (Finset.univ.filter fun e : K.RealizationCell 1 ↦ e.1.1 ⊆ t.1.1).card =
        (t.1.1.powersetCard 2).card := by
      refine Finset.card_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he
        exact Finset.mem_powersetCard.mpr ⟨he.2, e.2⟩
      · intro e₁ _ e₂ _ h
        exact AbstractSimplicialComplex.RealizationCell.ext h
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        have hmem : s ∈ K :=
          K.isRelLowerSet_faces.mem_of_le t.1.2 hs.1 (Finset.card_pos.mp (by omega))
        refine ⟨⟨⟨s, hmem⟩, hs.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard, t.2]
    decide
  calc 3 * K.faceCount 2
      = ∑ _t : K.RealizationCell 2, 3 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
          card_realizationCell_eq_faceCount]
    _ = ∑ t : K.RealizationCell 2,
          (Finset.univ.filter fun e : K.RealizationCell 1 ↦ e.1.1 ⊆ t.1.1).card :=
        Finset.sum_congr rfl fun t _ ↦ (hdeg t).symm
    _ = ∑ t : K.RealizationCell 2, ∑ e : K.RealizationCell 1,
          if e.1.1 ⊆ t.1.1 then 1 else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.card_filter]
    _ = ∑ e : K.RealizationCell 1, ∑ t : K.RealizationCell 2,
          if e.1.1 ⊆ t.1.1 then 1 else 0 := Finset.sum_comm
    _ = ∑ e : K.RealizationCell 1, incidentTriangleCount K e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [incidentTriangleCount_eq_filter, Finset.card_filter]

/-- Triangle–vertex incidence double counting: `3 F = ∑_v deg_T(v)`. -/
theorem three_mul_faceCount_eq_sum_vertexTriangleCount [Fintype ι]
    (K : AbstractSimplicialComplex ι) :
    3 * K.faceCount 2 = ∑ v : ι, vertexTriangleCount K v := by
  classical
  have _ : Finite (K.RealizationCell 2) := K.finite_realizationCell_of_finite (Set.toFinite _)
  let _ : Fintype (K.RealizationCell 2) := Fintype.ofFinite _
  have hdeg : ∀ t : K.RealizationCell 2,
      (Finset.univ.filter fun v : ι ↦ v ∈ t.1.1).card = 3 := fun t ↦ by
    have hfilt : (Finset.univ.filter fun v : ι ↦ v ∈ t.1.1) = t.1.1 := by
      ext v
      simp
    rw [hfilt, t.2]
  calc 3 * K.faceCount 2
      = ∑ _t : K.RealizationCell 2, 3 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
          card_realizationCell_eq_faceCount]
    _ = ∑ t : K.RealizationCell 2, (Finset.univ.filter fun v : ι ↦ v ∈ t.1.1).card :=
        Finset.sum_congr rfl fun t _ ↦ (hdeg t).symm
    _ = ∑ t : K.RealizationCell 2, ∑ v : ι, if v ∈ t.1.1 then 1 else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.card_filter]
    _ = ∑ v : ι, ∑ t : K.RealizationCell 2, if v ∈ t.1.1 then 1 else 0 := Finset.sum_comm
    _ = ∑ v : ι, vertexTriangleCount K v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [vertexTriangleCount_eq_filter, Finset.card_filter]

/-- Boundary edge–vertex handshaking identity: `2 E_bd = ∑_v deg_bd(v)`. -/
theorem two_mul_boundaryEdgeCount_eq_sum_boundaryVertexDegree [Fintype ι]
    (K : AbstractSimplicialComplex ι) :
    2 * boundaryEdgeCount K = ∑ v : ι, boundaryVertexDegree K v := by
  classical
  have _ : Finite (K.RealizationCell 1) := K.finite_realizationCell_of_finite (Set.toFinite _)
  let _ : Fintype (K.RealizationCell 1) := Fintype.ofFinite _
  have hsum_e : ∀ e : K.RealizationCell 1,
      (Finset.univ.filter fun v : ι ↦ v ∈ e.1.1).card = 2 := fun e ↦ by
    have hfilt : (Finset.univ.filter fun v : ι ↦ v ∈ e.1.1) = e.1.1 := by
      ext v
      simp
    rw [hfilt, e.2]
  calc 2 * boundaryEdgeCount K
      = ∑ _e ∈ Finset.univ.filter (fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1),
          2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, boundaryEdgeCount_eq_filter]
    _ = ∑ e ∈ Finset.univ.filter (fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1),
          ∑ v : ι, if v ∈ e.1.1 then 1 else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [← Finset.card_filter]
        exact (hsum_e e).symm
    _ = ∑ e : K.RealizationCell 1, ∑ v : ι,
          if K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1 then 1 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases he : K.IsBoundaryRidge 2 e.1.1
        · simp only [he, ite_true, true_and]
        · simp only [he, ite_false, false_and, Finset.sum_const_zero]
    _ = ∑ v : ι, ∑ e : K.RealizationCell 1,
          if K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1 then 1 else 0 := Finset.sum_comm
    _ = ∑ v : ι, boundaryVertexDegree K v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [boundaryVertexDegree_eq_filter, Finset.card_filter]

/-- Unconditional 2-manifold combinatorial surface Euler double-counting defect identity:
whenever every edge has `1` or `2` incident triangles,
`2 V_int + V_bd - F = 2 χ(K) + (E_bd - V_bd)`. -/
theorem combinatorial_surface_euler_doubleCount [Finite ι] (K : AbstractSimplicialComplex ι)
    (h12 : ∀ e : K.RealizationCell 1,
      incidentTriangleCount K e = 1 ∨ incidentTriangleCount K e = 2) :
    2 * (interiorVertexCount K : ℤ) + (boundaryVertexCount K : ℤ) - (K.faceCount 2 : ℤ) =
      2 * simplicialEulerChar K 2 +
        ((boundaryEdgeCount K : ℤ) - (boundaryVertexCount K : ℤ)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin : K.faces.Finite := Set.toFinite _
  have _ : Finite (K.RealizationCell 1) := K.finite_realizationCell_of_finite hfin
  let _ : Fintype (K.RealizationCell 1) := Fintype.ofFinite _
  have hV : interiorVertexCount K + boundaryVertexCount K = K.faceCount 0 := by
    rw [interiorVertexCount_eq_filter, boundaryVertexCount_eq_filter, faceCount_zero_eq_card,
      ← Finset.card_univ (α := ι)]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun v ↦ isBoundaryRidgeVertex K v)
    linarith
  have hE : boundaryEdgeCount K + interiorEdgeCount K = K.faceCount 1 := by
    rw [boundaryEdgeCount_eq_filter, interiorEdgeCount_eq_filter,
      ← card_realizationCell_eq_faceCount, ← Finset.card_univ (α := K.RealizationCell 1)]
    have hdisj : Disjoint
        (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1)
        (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsInteriorRidge 2 e.1.1) := by
      rw [Finset.disjoint_filter]
      intro e _ hb hi
      rw [isBoundaryRidge_two_iff_incidentTriangleCount_eq_one] at hb
      rw [isInteriorRidge_two_iff_incidentTriangleCount_eq_two] at hi
      omega
    have hunion :
        (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1) ∪
          (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsInteriorRidge 2 e.1.1) =
          Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isBoundaryRidge_two_iff_incidentTriangleCount_eq_one,
        isInteriorRidge_two_iff_incidentTriangleCount_eq_two]
      exact ⟨fun _ ↦ trivial, fun _ ↦ h12 e⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h3F : 3 * K.faceCount 2 = boundaryEdgeCount K + 2 * interiorEdgeCount K := by
    rw [three_mul_faceCount_eq_sum_incidentTriangleCount, finsum_eq_sum_of_fintype]
    have hdisj : Disjoint
        (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1)
        (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsInteriorRidge 2 e.1.1) := by
      rw [Finset.disjoint_filter]
      intro e _ hb hi
      rw [isBoundaryRidge_two_iff_incidentTriangleCount_eq_one] at hb
      rw [isInteriorRidge_two_iff_incidentTriangleCount_eq_two] at hi
      omega
    have hunion :
        (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1) ∪
          (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsInteriorRidge 2 e.1.1) =
          Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isBoundaryRidge_two_iff_incidentTriangleCount_eq_one,
        isInteriorRidge_two_iff_incidentTriangleCount_eq_two]
      exact ⟨fun _ ↦ trivial, fun _ ↦ h12 e⟩
    have hsplit : ∑ e : K.RealizationCell 1, incidentTriangleCount K e =
        (∑ e ∈ Finset.univ.filter (fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1),
          incidentTriangleCount K e) +
        (∑ e ∈ Finset.univ.filter (fun e : K.RealizationCell 1 ↦ K.IsInteriorRidge 2 e.1.1),
          incidentTriangleCount K e) := by
      rw [← Finset.sum_union hdisj, hunion]
    have hb : ∑ e ∈ Finset.univ.filter (fun e : K.RealizationCell 1 ↦
          K.IsBoundaryRidge 2 e.1.1), incidentTriangleCount K e = boundaryEdgeCount K := by
      rw [Finset.sum_congr rfl fun e he ↦
          (isBoundaryRidge_two_iff_incidentTriangleCount_eq_one K e).mp
            (Finset.mem_filter.mp he).2,
        Finset.sum_const, smul_eq_mul, mul_one, boundaryEdgeCount_eq_filter]
    have hi : ∑ e ∈ Finset.univ.filter (fun e : K.RealizationCell 1 ↦
          K.IsInteriorRidge 2 e.1.1), incidentTriangleCount K e = 2 * interiorEdgeCount K := by
      rw [Finset.sum_congr rfl fun e he ↦
          (isInteriorRidge_two_iff_incidentTriangleCount_eq_two K e).mp
            (Finset.mem_filter.mp he).2,
        Finset.sum_const, smul_eq_mul, mul_comm, interiorEdgeCount_eq_filter]
    rw [hsplit, hb, hi]
  rw [simplicialEulerChar_two]
  omega

/-- Exact combinatorial surface Euler identity `2 V_int + V_bd - F = 2 χ(K)` whenever every
edge has `1` or `2` incident triangles and every boundary vertex has boundary degree `2`. -/
theorem combinatorial_surface_euler_eq_two_mul_eulerChar [Finite ι]
    (K : AbstractSimplicialComplex ι)
    (h12 : ∀ e : K.RealizationCell 1,
      incidentTriangleCount K e = 1 ∨ incidentTriangleCount K e = 2)
    (hdeg : ∀ v : ι, isBoundaryRidgeVertex K v → boundaryVertexDegree K v = 2) :
    2 * (interiorVertexCount K : ℤ) + (boundaryVertexCount K : ℤ) - (K.faceCount 2 : ℤ) =
      2 * simplicialEulerChar K 2 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : Finite (K.RealizationCell 1) := K.finite_realizationCell_of_finite (Set.toFinite _)
  let _ : Fintype (K.RealizationCell 1) := Fintype.ofFinite _
  have hzero : ∀ v : ι, ¬ isBoundaryRidgeVertex K v → boundaryVertexDegree K v = 0 := fun v hv ↦ by
    rw [boundaryVertexDegree_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he
    exact hv ((isBoundaryRidgeVertex_iff_exists_isBoundaryRidge K v).mpr ⟨e, he⟩)
  have hsum : ∑ v : ι, boundaryVertexDegree K v = 2 * boundaryVertexCount K := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun v ↦ isBoundaryRidgeVertex K v) (f := fun v ↦ boundaryVertexDegree K v)
    have hbd : ∑ v ∈ Finset.univ.filter (fun v : ι ↦ isBoundaryRidgeVertex K v),
        boundaryVertexDegree K v = 2 * boundaryVertexCount K := by
      rw [Finset.sum_congr rfl fun v hv ↦ hdeg v (Finset.mem_filter.mp hv).2,
        Finset.sum_const, smul_eq_mul, mul_comm, boundaryVertexCount_eq_filter]
    have hint : ∑ v ∈ Finset.univ.filter (fun v : ι ↦ ¬ isBoundaryRidgeVertex K v),
        boundaryVertexDegree K v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ hzero v (Finset.mem_filter.mp hv).2
    linarith [hsplit, hbd, hint]
  have hEbd : boundaryEdgeCount K = boundaryVertexCount K := by
    have h2 := two_mul_boundaryEdgeCount_eq_sum_boundaryVertexDegree K
    omega
  have hmain := combinatorial_surface_euler_doubleCount K h12
  rw [hEbd, sub_self, add_zero] at hmain
  exact hmain

end FiniteDoubleCounting

end SimplicialEulerDoubleCounting

/-! ### 3. Concrete positive and negative sharpness witnesses -/

section ConcreteWitnesses

private theorem faceCount_eq_filter_card {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (k : ℕ) [DecidablePred (· ∈ K)] :
    K.faceCount k =
      (Finset.univ.filter fun s : Finset (Fin n) ↦ s ∈ K ∧ s.card = k + 1).card := by
  have heq : {σ : Finset (Fin n) | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = k + 1} =
      ↑(Finset.univ.filter fun s : Finset (Fin n) ↦ s ∈ K ∧ s.card = k + 1) := by
    ext s
    change (s ∈ K ∧ s.card = k + 1) ↔ _
    simp
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, heq,
    Set.ncard_coe_finset]

/-- Positive witness on `⊤ : AbstractSimplicialComplex (Fin 3)` (`V = 3, E = 3, F = 1, χ = 1,
E_bd = 3, V_bd = 3, V_int = 0`) paired with `Affine.Simplex.stdEuclideanSimplex 2`. -/
theorem positive_witness_top_fin_three_and_stdSimplex_two :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    K.faceCount 0 = 3 ∧
      K.faceCount 1 = 3 ∧
      K.faceCount 2 = 1 ∧
      simplicialEulerChar K 2 = 1 ∧
      boundaryEdgeCount K = 3 ∧
      boundaryVertexCount K = 3 ∧
      interiorVertexCount K = 0 ∧
      (∀ v : Fin 3, boundaryVertexDegree K v = 2) ∧
      2 * (interiorVertexCount K : ℤ) + (boundaryVertexCount K : ℤ) -
        (K.faceCount 2 : ℤ) = 2 * simplicialEulerChar K 2 ∧
      (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex = TauCeti.fullSimplex 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ∑ i : Fin 3, Affine.Simplex.coordBarycentric x i = 1) ∧
      (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)), extDeriv (stdBaryDiffOneForm 2 i) x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        wedgeOneForms (fun j : Fin 2 ↦ stdBaryDiffOneForm 2 j.succ x)
          (fun j : Fin 2 ↦ EuclideanSpace.single j (1 : ℝ)) = 1) := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  let _ : DecidablePred (· ∈ K) := fun s ↦
    decidable_of_iff s.Nonempty (TauCeti.AbstractSimplicialComplex.mem_top_iff).symm
  have hV : K.faceCount 0 = 3 := by simp [K]
  have hE : K.faceCount 1 = 3 := by
    rw [faceCount_eq_filter_card]
    decide
  have hF : K.faceCount 2 = 1 := by
    rw [faceCount_eq_filter_card]
    decide
  have hχ : simplicialEulerChar K 2 = 1 := by
    rw [simplicialEulerChar_two, hV, hE, hF]
    norm_num
  have hinc : ∀ e : K.RealizationCell 1, incidentTriangleCount K e = 1 := fun e ↦ by
    rw [incidentTriangleCount_eq_ncard_incidentFacets]
    have hinc_set : K.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1 =
        {Finset.univ} := by
      ext t
      rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, _, hc⟩ ↦ Finset.eq_univ_of_card t (by simpa using hc), ?_⟩
      rintro rfl
      exact ⟨(TauCeti.AbstractSimplicialComplex.mem_top_iff).mpr Finset.univ_nonempty,
        Finset.subset_univ _, by decide⟩
    rw [hinc_set, Set.ncard_singleton]
  have hbd_all : ∀ e : K.RealizationCell 1, K.IsBoundaryRidge 2 e.1.1 := fun e ↦
    (isBoundaryRidge_two_iff_incidentTriangleCount_eq_one K e).mpr (hinc e)
  have hEbd : boundaryEdgeCount K = 3 := by
    classical
    have _ : Finite (K.RealizationCell 1) := K.finite_realizationCell_of_finite (Set.toFinite _)
    let _ : Fintype (K.RealizationCell 1) := Fintype.ofFinite _
    rw [boundaryEdgeCount_eq_filter]
    have hfilt : (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1) =
        Finset.univ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hbd_all e
    rw [hfilt, Finset.card_univ, card_realizationCell_eq_faceCount, hE]
  have hbdv_all : ∀ v : Fin 3, isBoundaryRidgeVertex K v := fun v ↦ by
    let e : K.RealizationCell 1 :=
      ⟨⟨Finset.univ.erase (v + 1), by
        rw [TauCeti.AbstractSimplicialComplex.mem_top_iff]
        exact ⟨v, Finset.mem_erase.mpr ⟨by omega, Finset.mem_univ v⟩⟩⟩,
        by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide⟩
    exact (isBoundaryRidgeVertex_iff_exists_isBoundaryRidge K v).mpr
      ⟨e, hbd_all e, Finset.mem_erase.mpr ⟨by omega, Finset.mem_univ v⟩⟩
  have hVbd : boundaryVertexCount K = 3 := by
    classical
    rw [boundaryVertexCount_eq_filter]
    have hfilt : (Finset.univ.filter fun v : Fin 3 ↦ isBoundaryRidgeVertex K v) =
        Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hbdv_all v
    rw [hfilt]
    decide
  have hVint : interiorVertexCount K = 0 := by
    classical
    rw [interiorVertexCount_eq_filter]
    have hfilt : (Finset.univ.filter fun v : Fin 3 ↦ ¬ isBoundaryRidgeVertex K v) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      exact hbdv_all v
    rw [hfilt, Finset.card_empty]
  have hdeg : ∀ v : Fin 3, boundaryVertexDegree K v = 2 := fun v ↦ by
    classical
    have _ : Finite (K.RealizationCell 1) := K.finite_realizationCell_of_finite (Set.toFinite _)
    let _ : Fintype (K.RealizationCell 1) := Fintype.ofFinite _
    rw [boundaryVertexDegree_eq_filter]
    have hbij : (Finset.univ.filter fun e : K.RealizationCell 1 ↦
          K.IsBoundaryRidge 2 e.1.1 ∧ v ∈ e.1.1).card =
        (Finset.univ.filter fun e : Finset (Fin 3) ↦ e.card = 2 ∧ v ∈ e).card := by
      refine Finset.card_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, he.2.2⟩
      · intro e₁ _ e₂ _ h
        exact AbstractSimplicialComplex.RealizationCell.ext h
      · intro s hs
        rw [Finset.mem_filter] at hs
        have hmem : s ∈ K :=
          (TauCeti.AbstractSimplicialComplex.mem_top_iff).mpr ⟨v, hs.2.2⟩
        refine ⟨⟨⟨s, hmem⟩, hs.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd_all _, hs.2.2⟩,
          rfl⟩
    rw [hbij]
    fin_cases v <;> decide
  have heul : 2 * (interiorVertexCount K : ℤ) + (boundaryVertexCount K : ℤ) -
      (K.faceCount 2 : ℤ) = 2 * simplicialEulerChar K 2 := by
    rw [hVint, hVbd, hF, hχ]
    norm_num
  refine ⟨hV, hE, hF, hχ, hEbd, hVbd, hVint, hdeg, heul,
    Affine.Simplex.stdEuclideanSimplex_closedSimplex 2,
    fun x ↦ Affine.Simplex.sum_coordBarycentric x,
    fun i x ↦ extDeriv_stdBaryDiffOneForm_eq_zero 2 i x,
    fun x ↦ wedgeOneForms_apply_stdBasis 2 x⟩

private def bowtieComplex : AbstractSimplicialComplex (Fin 5) where
  faces := {s : Finset (Fin 5) | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 3, 4})}
  isRelLowerSet_faces := fun {_} ⟨hs, hor⟩ ↦
    ⟨hs, fun _ hτs hτ ↦ ⟨hτ, hor.elim (fun h ↦ Or.inl (hτs.trans h))
      (fun h ↦ Or.inr (hτs.trans h))⟩⟩
  singleton_mem v := by
    fin_cases v
    · exact ⟨Finset.singleton_nonempty _, Or.inl (by decide)⟩
    · exact ⟨Finset.singleton_nonempty _, Or.inl (by decide)⟩
    · exact ⟨Finset.singleton_nonempty _, Or.inl (by decide)⟩
    · exact ⟨Finset.singleton_nonempty _, Or.inr (by decide)⟩
    · exact ⟨Finset.singleton_nonempty _, Or.inr (by decide)⟩

private instance instDecidableMemBowtie (s : Finset (Fin 5)) : Decidable (s ∈ bowtieComplex) :=
  inferInstanceAs (Decidable (s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 3, 4})))

private theorem incidentTriangleCount_eq_filter_card {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) [DecidablePred (· ∈ K)]
    (e : K.RealizationCell 1) :
    incidentTriangleCount K e =
      (Finset.univ.filter fun t : Finset (Fin n) ↦
        t ∈ K ∧ t.card = 3 ∧ e.1.1 ⊆ t).card := by
  classical
  have _ : Finite (K.RealizationCell 2) := K.finite_realizationCell_of_finite (Set.toFinite _)
  let _ : Fintype (K.RealizationCell 2) := Fintype.ofFinite _
  rw [incidentTriangleCount_eq_filter]
  refine Finset.card_bij (fun t _ ↦ t.1.1) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.1.2, t.2, ht.2⟩
  · intro t₁ _ t₂ _ h
    exact AbstractSimplicialComplex.RealizationCell.ext h
  · intro t ht
    rw [Finset.mem_filter] at ht
    exact ⟨⟨⟨t, ht.2.1⟩, ht.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2.2⟩, rfl⟩

/-- Negative sharpness witness: the pinched 2-triangle bowtie on `Fin 5` (`{0,1,2}` and `{0,3,4}`
sharing vertex `0`) satisfies `incidentTriangleCount e = 1` for every edge, yet has
`boundaryVertexDegree 0 = 4 ≠ 2`, `E_bd = 6 ≠ 5 = V_bd`, and fails `2 V_int + V_bd - F = 2 χ`. -/
private theorem exists_pinched_bowtie_witness :
    ∃ (K : AbstractSimplicialComplex (Fin 5)) (v₀ : Fin 5),
      (∀ e : K.RealizationCell 1,
        incidentTriangleCount K e = 1 ∨ incidentTriangleCount K e = 2) ∧
      K.faceCount 0 = 5 ∧
      K.faceCount 1 = 6 ∧
      K.faceCount 2 = 2 ∧
      simplicialEulerChar K 2 = 1 ∧
      boundaryEdgeCount K = 6 ∧
      boundaryVertexCount K = 5 ∧
      interiorVertexCount K = 0 ∧
      boundaryVertexDegree K v₀ = 4 ∧
      boundaryEdgeCount K ≠ boundaryVertexCount K ∧
      2 * (interiorVertexCount K : ℤ) + (boundaryVertexCount K : ℤ) -
        (K.faceCount 2 : ℤ) ≠ 2 * simplicialEulerChar K 2 := by
  let K : AbstractSimplicialComplex (Fin 5) := bowtieComplex
  have hV : K.faceCount 0 = 5 := by simp [K]
  have hE : K.faceCount 1 = 6 := by
    rw [faceCount_eq_filter_card]
    decide
  have hF : K.faceCount 2 = 2 := by
    rw [faceCount_eq_filter_card]
    decide
  have hχ : simplicialEulerChar K 2 = 1 := by
    rw [simplicialEulerChar_two, hV, hE, hF]
    norm_num
  have hinc : ∀ e : K.RealizationCell 1, incidentTriangleCount K e = 1 := fun e ↦ by
    rw [incidentTriangleCount_eq_filter_card]
    have hsub : ∀ s : Finset (Fin 5),
        s ∈ K ∧ s.card = 2 →
          (Finset.univ.filter fun t : Finset (Fin 5) ↦ t ∈ K ∧ t.card = 3 ∧ s ⊆ t).card = 1 := by
      decide
    exact hsub e.1.1 ⟨e.1.2, e.2⟩
  have hbd_all : ∀ e : K.RealizationCell 1, K.IsBoundaryRidge 2 e.1.1 := fun e ↦
    (isBoundaryRidge_two_iff_incidentTriangleCount_eq_one K e).mpr (hinc e)
  have hEbd : boundaryEdgeCount K = 6 := by
    classical
    have _ : Finite (K.RealizationCell 1) := K.finite_realizationCell_of_finite (Set.toFinite _)
    let _ : Fintype (K.RealizationCell 1) := Fintype.ofFinite _
    rw [boundaryEdgeCount_eq_filter]
    have hfilt : (Finset.univ.filter fun e : K.RealizationCell 1 ↦ K.IsBoundaryRidge 2 e.1.1) =
        Finset.univ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hbd_all e
    rw [hfilt, Finset.card_univ, card_realizationCell_eq_faceCount, hE]
  have hbdv_all : ∀ v : Fin 5, isBoundaryRidgeVertex K v := fun v ↦ by
    have hv_ex : ∀ w : Fin 5, ∃ s : Finset (Fin 5), s ∈ K ∧ s.card = 2 ∧ w ∈ s := by decide
    obtain ⟨s, hsK, hscard, hws⟩ := hv_ex v
    exact (isBoundaryRidgeVertex_iff_exists_isBoundaryRidge K v).mpr
      ⟨⟨⟨s, hsK⟩, hscard⟩, hbd_all _, hws⟩
  have hVbd : boundaryVertexCount K = 5 := by
    classical
    rw [boundaryVertexCount_eq_filter]
    have hfilt : (Finset.univ.filter fun v : Fin 5 ↦ isBoundaryRidgeVertex K v) =
        Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hbdv_all v
    rw [hfilt]
    decide
  have hVint : interiorVertexCount K = 0 := by
    classical
    rw [interiorVertexCount_eq_filter]
    have hfilt : (Finset.univ.filter fun v : Fin 5 ↦ ¬ isBoundaryRidgeVertex K v) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      exact hbdv_all v
    rw [hfilt, Finset.card_empty]
  have hdeg0 : boundaryVertexDegree K 0 = 4 := by
    classical
    have _ : Finite (K.RealizationCell 1) := K.finite_realizationCell_of_finite (Set.toFinite _)
    let _ : Fintype (K.RealizationCell 1) := Fintype.ofFinite _
    rw [boundaryVertexDegree_eq_filter]
    have hbij : (Finset.univ.filter fun e : K.RealizationCell 1 ↦
          K.IsBoundaryRidge 2 e.1.1 ∧ (0 : Fin 5) ∈ e.1.1).card =
        (Finset.univ.filter fun e : Finset (Fin 5) ↦ e ∈ K ∧ e.card = 2 ∧
          (0 : Fin 5) ∈ e).card := by
      refine Finset.card_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.2, e.2, he.2.2⟩
      · intro e₁ _ e₂ _ h
        exact AbstractSimplicialComplex.RealizationCell.ext h
      · intro s hs
        rw [Finset.mem_filter] at hs
        refine ⟨⟨⟨s, hs.2.1⟩, hs.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd_all _,
          hs.2.2.2⟩, rfl⟩
    rw [hbij]
    decide
  refine ⟨K, 0, fun e ↦ Or.inl (hinc e), hV, hE, hF, hχ, hEbd, hVbd, hVint, hdeg0, ?_, ?_⟩
  · rw [hEbd, hVbd]
    decide
  · rw [hVint, hVbd, hF, hχ]
    norm_num

end ConcreteWitnesses

end PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds
