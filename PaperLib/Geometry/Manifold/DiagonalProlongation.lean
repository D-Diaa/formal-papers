module

public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.VectorField.Derivation
public import TauCeti.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Diagonal Prolongations on Finite Product Manifolds

Given a smooth manifold `M` modeled on `(E, H, I)` and a finite index type `ι`, the finite product
`ι → M` is a smooth manifold modeled on `ModelWithCorners.pi (fun _ : ι ↦ I)` with tangent spaces
`TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x = (ι → E)` (`TauCeti.instIsManifoldPi`). This
module develops the diagonal prolongation of smooth functions, vector fields, differential forms,
and symplectic/Hamiltonian structures from `M` to `ι → M` under standard Lean axioms:

1. **Diagonal sum of smooth functions (`ContMDiffMap.diagSum`)**: sends `f : C^∞⟮I, M; ℝ⟯` to
   `x ↦ ∑ i : ι, f (x i)` on `ι → M`, bundled as `ContMDiffMap.diagSumLinearMap`, scaling constants
   by `Fintype.card ι` and injective whenever `[Nonempty ι]`.
2. **Diagonal prolongations and slot lifts of vector fields (`Manifold.diagVectorField`,
   `Manifold.slotVectorField`)**: lifts `X : Π y : M, TangentSpace I y` to `x ↦ fun i ↦ X (x i)`
   and to the `j`-th coordinate fiber, proving `C^n`/differentiability preservation, the slot sum
   `∑ j, slotVectorField j X = diagVectorField ι X`, directional differentiation of `f.diagSum ι`,
   the Lie bracket homomorphism `[X^{(ι)}, Y^{(ι)}] = [X, Y]^{(ι)}`, and the prolongation linear
   independence theorem `Manifold.exists_fin_linearIndependent_diagVectorField`.
3. **Diagonal sum of differential and symplectic forms (`TauCeti.SmoothForm.diagSum`,
   `TauCeti.SmoothTwoForm.diagSum`)**: sums coordinate pullbacks `∑ i, prᵢ^* α`, commuting with
   `mextDerivₗ` and preserving closedness, nondegeneracy, symplecticity, Hamiltonian vector fields,
   and Poisson brackets.
4. **Sharpness witness (`Manifold.linearIndependent_polyPair_real_diagVectorField`)**: `t ∂_t` and
   `t² ∂_t` on `ℝ` are linearly independent globally, dependent at every `1`-point prolongation on
   `Fin 1 → ℝ`, and linearly independent at `![1, 2]` on `Fin 2 → ℝ`.

## Main declarations

- `ContMDiffMap.diagSum`, `ContMDiffMap.diagSumLinearMap`, `ContMDiffMap.diagSum_injective`.
- `Manifold.diagVectorField`, `Manifold.slotVectorField`, `Manifold.sum_slotVectorField`,
  `Manifold.contMDiff_diagVectorField`, `Manifold.contMDiff_slotVectorField`,
  `Manifold.mvfderiv_diagSum_diagVectorField`, `Manifold.mlieBracket_diagVectorField`,
  `Manifold.mlieBracket_slotVectorField_self`, `Manifold.mlieBracket_slotVectorField_of_ne`,
  `Manifold.exists_fin_linearIndependent_diagVectorField`,
  `Manifold.exists_tuple_linearIndependent_diagVectorField`,
  `Manifold.linearIndependent_polyPair_real_diagVectorField`.
- `TauCeti.SmoothForm.diagSum`, `TauCeti.SmoothForm.mextDerivₗ_diagSum`,
  `TauCeti.SmoothForm.IsClosed.diagSum`, `TauCeti.SmoothTwoForm.diagSum`,
  `TauCeti.SmoothTwoForm.eval₂_diagSum`, `TauCeti.SmoothTwoForm.IsNondegenerate.diagSum`,
  `TauCeti.SmoothTwoForm.IsSymplectic.diagSum`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.hamiltonianVectorField_diagSum`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracket_diagSum`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracketMap_diagSum`.
-/

public section

open Bundle Filter Function Manifold Set VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Diagonal prolongation of smooth real functions -/

namespace ContMDiffMap

section DiagSum
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Diagonal prolongation `(x_i)_{i ∈ ι} ↦ ∑ i, f (x_i)` of a smooth real function `f` on `M` to
the finite product manifold `ι → M`. -/
noncomputable def diagSum (ι : Type*) [Fintype ι] (f : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮ModelWithCorners.pi (fun _ : ι ↦ I), ι → M; ℝ⟯ :=
  ∑ i : ι, f.comp ⟨fun x : ι → M ↦ x i, _root_.contMDiff_apply⟩

/-- Expresses `ContMDiffMap.diagSum` as the sum of precompositions with coordinate projections. -/
theorem diagSum_def (ι : Type*) [Fintype ι] (f : C^∞⟮I, M; ℝ⟯) :
    f.diagSum ι = ∑ i : ι, f.comp ⟨fun x : ι → M ↦ x i, _root_.contMDiff_apply⟩ := by rfl

@[simp, grind =] theorem diagSum_apply (ι : Type*) [Fintype ι] (f : C^∞⟮I, M; ℝ⟯) (x : ι → M) :
    f.diagSum ι x = ∑ i : ι, f (x i) := by
  rw [diagSum_def, coe_sum, Finset.sum_apply]; rfl

/-- Underlying function of `ContMDiffMap.diagSum`. -/
theorem coe_diagSum (ι : Type*) [Fintype ι] (f : C^∞⟮I, M; ℝ⟯) :
    ⇑(f.diagSum ι) = fun x ↦ ∑ i : ι, f (x i) :=
  funext (diagSum_apply ι f)

/-- Along the diagonal `y ↦ fun _ ↦ y`, `f.diagSum ι` multiplies `f y` by `Fintype.card ι`. -/
theorem diagSum_const_arg (ι : Type*) [Fintype ι] (f : C^∞⟮I, M; ℝ⟯) (y : M) :
    f.diagSum ι (fun _ ↦ y) = (Fintype.card ι : ℝ) * f y := by
  rw [diagSum_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

@[simp, grind =] theorem diagSum_zero (ι : Type*) [Fintype ι] :
    (0 : C^∞⟮I, M; ℝ⟯).diagSum ι = 0 := by ext x; simp

@[simp, grind =] theorem diagSum_add (ι : Type*) [Fintype ι] (f g : C^∞⟮I, M; ℝ⟯) :
    (f + g).diagSum ι = f.diagSum ι + g.diagSum ι := by ext x; simp [Finset.sum_add_distrib]

@[simp, grind =] theorem diagSum_neg (ι : Type*) [Fintype ι] (f : C^∞⟮I, M; ℝ⟯) :
    (-f).diagSum ι = -f.diagSum ι := by ext x; simp

@[simp, grind =] theorem diagSum_sub (ι : Type*) [Fintype ι] (f g : C^∞⟮I, M; ℝ⟯) :
    (f - g).diagSum ι = f.diagSum ι - g.diagSum ι := by
  rw [sub_eq_add_neg, diagSum_add, diagSum_neg, sub_eq_add_neg]

@[simp, grind =] theorem diagSum_smul (ι : Type*) [Fintype ι] (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) :
    (c • f).diagSum ι = c • f.diagSum ι := by ext x; simp [Finset.mul_sum]

@[simp, grind =] theorem diagSum_sum {α : Type*} (ι : Type*) [Fintype ι] (s : Finset α)
    (F : α → C^∞⟮I, M; ℝ⟯) : (∑ a ∈ s, F a).diagSum ι = ∑ a ∈ s, (F a).diagSum ι := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, diagSum_add, ih, Finset.sum_insert ha]

/-- Diagonal prolongation scales constant smooth functions `algebraMap ℝ _ c` by
`Fintype.card ι`. -/
@[simp, grind =] theorem diagSum_algebraMap (ι : Type*) [Fintype ι] (c : ℝ) :
    (algebraMap ℝ C^∞⟮I, M; ℝ⟯ c).diagSum ι =
      algebraMap ℝ C^∞⟮ModelWithCorners.pi (fun _ : ι ↦ I), ι → M; ℝ⟯ (Fintype.card ι • c) := by
  ext x; rw [diagSum_apply, algebraMap_apply]; simp [algebraMap_apply]

/-- Diagonal prolongation bundled as an `ℝ`-linear map into smooth real functions on `ι → M`. -/
noncomputable def diagSumLinearMap (ι : Type*) [Fintype ι] :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮ModelWithCorners.pi (fun _ : ι ↦ I), ι → M; ℝ⟯ where
  toFun := diagSum ι
  map_add' := diagSum_add ι
  map_smul' := diagSum_smul ι

@[simp, grind =] theorem diagSumLinearMap_apply (ι : Type*) [Fintype ι] (f : C^∞⟮I, M; ℝ⟯) :
    diagSumLinearMap ι f = f.diagSum ι := by rfl

/-- When the index type `ι` is empty, every diagonal sum vanishes identically. -/
@[simp] theorem diagSum_eq_zero_of_isEmpty (ι : Type*) [Fintype ι] [IsEmpty ι] (f : C^∞⟮I, M; ℝ⟯) :
    f.diagSum ι = 0 := by ext x; simp

/-- Diagonal prolongation `ContMDiffMap.diagSum ι` is unconditionally injective whenever `ι` is
nonempty. -/
theorem diagSum_injective (ι : Type*) [Fintype ι] [Nonempty ι] :
    Function.Injective (diagSum (I := I) (M := M) ι) := by
  intro f g hfg
  ext y
  have hdiag := congrArg (fun h ↦ h (fun _ : ι ↦ y)) hfg
  rw [diagSum_const_arg, diagSum_const_arg] at hdiag
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hdiag

/-- The `ℝ`-linear diagonal prolongation `ContMDiffMap.diagSumLinearMap ι` is injective whenever
`ι` is nonempty. -/
theorem diagSumLinearMap_injective (ι : Type*) [Fintype ι] [Nonempty ι] :
    Function.Injective (diagSumLinearMap (I := I) (M := M) ι) :=
  diagSum_injective ι

end DiagSum

end ContMDiffMap

/-! ### Diagonal prolongations and coordinate-slot lifts of vector fields -/

namespace Manifold

section VectorFields
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Diagonal prolongation `X^{(ι)}` of a vector field `X` on `M` to `ι → M`, defined pointwise by
`x ↦ fun i ↦ X (x i)`. -/
def diagVectorField (ι : Type*) [Fintype ι] (X : Π y : M, TangentSpace I y)
    (x : ι → M) : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x :=
  fun i ↦ X (x i)

/-- Unfolded functional expression of `Manifold.diagVectorField`. -/
theorem diagVectorField_def (ι : Type*) [Fintype ι] (X : Π y : M, TangentSpace I y) :
    diagVectorField ι X = fun x i ↦ X (x i) := by rfl

@[simp, grind =] theorem diagVectorField_apply (ι : Type*) [Fintype ι]
    (X : Π y : M, TangentSpace I y) (x : ι → M) (i : ι) :
    diagVectorField ι X x i = X (x i) := by rfl

@[simp, grind =] theorem diagVectorField_zero (ι : Type*) [Fintype ι] :
    diagVectorField ι (0 : Π y : M, TangentSpace I y) = 0 := by rfl

@[simp, grind =] theorem diagVectorField_add (ι : Type*) [Fintype ι]
    (X Y : Π y : M, TangentSpace I y) :
    diagVectorField ι (X + Y) = diagVectorField ι X + diagVectorField ι Y := by rfl

@[simp, grind =] theorem diagVectorField_neg (ι : Type*) [Fintype ι]
    (X : Π y : M, TangentSpace I y) :
    diagVectorField ι (-X) = -diagVectorField ι X := by rfl

@[simp, grind =] theorem diagVectorField_sub (ι : Type*) [Fintype ι]
    (X Y : Π y : M, TangentSpace I y) :
    diagVectorField ι (X - Y) = diagVectorField ι X - diagVectorField ι Y := by rfl

@[simp, grind =] theorem diagVectorField_smul (ι : Type*) [Fintype ι] (c : 𝕜)
    (X : Π y : M, TangentSpace I y) :
    diagVectorField ι (c • X) = c • diagVectorField ι X := by rfl

/-- Coordinate-slot lift of a vector field `X` on `M` into the `j`-th factor of `ι → M`, vanishing
in every slot `i ≠ j` and equal to `X (x j)` in slot `j`. -/
def slotVectorField {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (X : Π y : M, TangentSpace I y) (x : ι → M) :
    TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x :=
  Pi.single (M := fun _ : ι ↦ E) j (X (x j) : E)

/-- Unfolded expression of `Manifold.slotVectorField`. -/
theorem slotVectorField_def {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (X : Π y : M, TangentSpace I y) (x : ι → M) :
    slotVectorField j X x = Pi.single (M := fun _ : ι ↦ E) j (X (x j) : E) := by rfl

@[grind =] theorem slotVectorField_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (X : Π y : M, TangentSpace I y) (x : ι → M) (i : ι) :
    slotVectorField j X x i = Pi.single (M := fun _ : ι ↦ E) j (X (x j) : E) i := by rfl

@[simp, grind =] theorem slotVectorField_apply_self {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (X : Π y : M, TangentSpace I y) (x : ι → M) :
    slotVectorField j X x j = X (x j) :=
  Pi.single_eq_same (M := fun _ : ι ↦ E) j (X (x j) : E)

@[simp, grind =] theorem slotVectorField_apply_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j i : ι} (X : Π y : M, TangentSpace I y) (x : ι → M) (h : i ≠ j) :
    slotVectorField j X x i = 0 :=
  Pi.single_eq_of_ne (M := fun _ : ι ↦ E) h (X (x j) : E)

@[simp, grind =] theorem slotVectorField_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    slotVectorField j (0 : Π y : M, TangentSpace I y) = 0 :=
  funext fun _ ↦ Pi.single_zero (M := fun _ : ι ↦ E) j

@[simp, grind =] theorem slotVectorField_add {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (X Y : Π y : M, TangentSpace I y) :
    slotVectorField j (X + Y) = slotVectorField j X + slotVectorField j Y :=
  funext fun x ↦ Pi.single_add (f := fun _ : ι ↦ E) j (X (x j) : E) (Y (x j) : E)

@[simp, grind =] theorem slotVectorField_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (X : Π y : M, TangentSpace I y) :
    slotVectorField j (-X) = -slotVectorField j X :=
  funext fun x ↦ Pi.single_neg (f := fun _ : ι ↦ E) j (X (x j) : E)

@[simp, grind =] theorem slotVectorField_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (X Y : Π y : M, TangentSpace I y) :
    slotVectorField j (X - Y) = slotVectorField j X - slotVectorField j Y :=
  funext fun x ↦ Pi.single_sub (f := fun _ : ι ↦ E) j (X (x j) : E) (Y (x j) : E)

@[simp, grind =] theorem slotVectorField_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (c : 𝕜) (X : Π y : M, TangentSpace I y) :
    slotVectorField j (c • X) = c • slotVectorField j X :=
  funext fun x ↦ Pi.single_smul (f := fun _ : ι ↦ E) j c (X (x j) : E)

/-- The diagonal prolongation `diagVectorField ι X` decomposes as the sum of the coordinate-slot
lifts `slotVectorField j X` over all `j : ι`. -/
theorem sum_slotVectorField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Π y : M, TangentSpace I y) :
    (∑ j : ι, slotVectorField j X) = diagVectorField ι X := by
  funext x
  rw [Finset.sum_apply]
  change (∑ j : ι, Pi.single (M := fun _ : ι ↦ E) j (X (x j) : E)) = fun i ↦ (X (x i) : E)
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · exact Pi.single_eq_same (M := fun _ : ι ↦ E) i (X (x i) : E)
  · intro j _ hji; exact Pi.single_eq_of_ne (M := fun _ : ι ↦ E) hji.symm (X (x j) : E)
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private def piVectorField {ι : Type*} [Fintype ι] (X : ι → Π y : M, TangentSpace I y)
    (x : ι → M) : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x :=
  fun i ↦ X i (x i)

private theorem slotVectorField_eq_piVectorField {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (X : Π y : M, TangentSpace I y) :
    slotVectorField j X = piVectorField (fun i ↦ if i = j then X else 0) := by
  funext x i
  rcases eq_or_ne i j with rfl | hij
  · simp only [slotVectorField_apply_self, piVectorField, ↓reduceIte]; rfl
  · simp only [slotVectorField_apply_of_ne X x hij, piVectorField, hij, ↓reduceIte]; rfl

end VectorFields

/-! ### Regularity, directional derivatives, and Lie brackets of diagonal prolongations -/

section RegularityAndBracket
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private theorem tangentCoordChange_pi_apply {ι : Type*} [Fintype ι] {p q z : ι → M}
    (hz : z ∈ (extChartAt (ModelWithCorners.pi fun _ : ι ↦ I) p).source ∩
      (extChartAt (ModelWithCorners.pi fun _ : ι ↦ I) q).source)
    (v : ι → E) (i : ι) :
    tangentCoordChange (ModelWithCorners.pi fun _ : ι ↦ I) p q z v i =
      tangentCoordChange I (p i) (q i) (z i) (v i) := by
  let J := ModelWithCorners.pi fun _ : ι ↦ I
  have hzi : ∀ j : ι, z j ∈ (extChartAt I (p j)).source ∩ (extChartAt I (q j)).source := by
    intro j; rcases hz with ⟨hzp, hzq⟩
    rw [extChartAt_pi] at hzp hzq
    exact ⟨hzp j (mem_univ j), hzq j (mem_univ j)⟩
  have hcomp : (extChartAt J q ∘ (extChartAt J p).symm) =
      Pi.map fun j ↦ extChartAt I (q j) ∘ (extChartAt I (p j)).symm := by
    funext w j
    simp only [J, Function.comp_apply, extChartAt_pi, PartialEquiv.pi_symm,
      PartialEquiv.pi_apply, Pi.map_apply]
  have hfderiv : HasFDerivWithinAt (extChartAt J q ∘ (extChartAt J p).symm)
      (ContinuousLinearMap.pi fun j ↦
        (tangentCoordChange I (p j) (q j) (z j)).comp (ContinuousLinearMap.proj j))
      (range J) (extChartAt J p z) := by
    rw [hcomp]
    refine hasFDerivWithinAt_pi.mpr fun j ↦ ?_
    have hj := hasFDerivWithinAt_tangentCoordChange (I := I)
      (x := p j) (y := q j) (z := z j) (hzi j)
    have hproj : HasFDerivWithinAt (fun w : ι → E ↦ w j) (ContinuousLinearMap.proj (R := 𝕜) j)
        (range J) (extChartAt J p z) :=
      (hasFDerivAt_apply (𝕜 := 𝕜) j (extChartAt J p z)).hasFDerivWithinAt
    have hmaps : MapsTo (fun w : ι → E ↦ w j) (range J) (range I) := by
      rintro w ⟨u, rfl⟩; exact ⟨u j, rfl⟩
    have hzj : extChartAt J p z j = extChartAt I (p j) (z j) := extChartAt_pi_apply p z j
    rw [← hzj] at hj
    exact hj.comp (extChartAt J p z) hproj hmaps
  have hud : UniqueDiffWithinAt 𝕜 (range J) (extChartAt J p z) :=
    J.uniqueDiffOn _ (extChartAt_target_subset_range p ((extChartAt J p).map_source hz.1))
  have htcc : tangentCoordChange J p q z =
      ContinuousLinearMap.pi fun j ↦
        (tangentCoordChange I (p j) (q j) (z j)).comp (ContinuousLinearMap.proj j) := by
    rw [tangentCoordChange_def]
    exact hfderiv.fderivWithin hud
  exact congrArg (fun L : (ι → E) →L[𝕜] (ι → E) ↦ L v i) htcc

private theorem trivializationAt_pi_snd_eventuallyEq {ι : Type*} [Fintype ι]
    (V : Π x : ι → M, TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x) (x₀ : ι → M) :
    (fun x ↦ (trivializationAt (ι → E)
        (TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I)) x₀ ⟨x, V x⟩).2)
      =ᶠ[𝓝 x₀]
      fun x i ↦ (trivializationAt E (TangentSpace I) (x₀ i) ⟨x i, V x i⟩).2 := by
  let J := ModelWithCorners.pi fun _ : ι ↦ I
  filter_upwards [extChartAt_source_mem_nhds (I := J) x₀] with x hx
  funext i
  have h1 := TangentBundle.trivializationAt_apply_tangentCoordChange (I := J) (x := x₀) (V x)
  have h2 := TangentBundle.trivializationAt_apply_tangentCoordChange (I := I) (x := x₀ i)
    (y := x i) (V x i)
  rw [congrFun h1 i, h2]
  exact tangentCoordChange_pi_apply ⟨mem_extChartAt_source (I := J) x, hx⟩ (V x : ι → E) i

private theorem contMDiffAt_piVectorField {ι : Type*} [Fintype ι] {n : ℕ∞ω}
    {X : ι → Π y : M, TangentSpace I y} {x₀ : ι → M}
    (hX : ∀ i : ι, ContMDiffAt I I.tangent n (T% (X i)) (x₀ i)) :
    ContMDiffAt (ModelWithCorners.pi fun _ : ι ↦ I) (ModelWithCorners.pi fun _ : ι ↦ I).tangent n
      (T% (piVectorField X)) x₀ := by
  rw [contMDiffAt_section_iff]
  refine (contMDiffAt_pi_module_iff.mpr fun i ↦ ?_).congr_of_eventuallyEq
    (trivializationAt_pi_snd_eventuallyEq (piVectorField X) x₀)
  change ContMDiffAt (ModelWithCorners.pi fun _ : ι ↦ I) 𝓘(𝕜, E) n
    ((fun y ↦ (trivializationAt E (TangentSpace I) (x₀ i) ⟨y, X i y⟩).2) ∘
      fun x : ι → M ↦ x i) x₀
  exact ((contMDiffAt_section_iff (x₀ i)).mp (hX i)).comp x₀
    (_root_.contMDiff_apply (Ii := fun _ : ι ↦ I) (i := i)).contMDiffAt

private theorem mdifferentiableAt_piVectorField {ι : Type*} [Fintype ι]
    {X : ι → Π y : M, TangentSpace I y} {x₀ : ι → M}
    (hX : ∀ i : ι, MDifferentiableAt I I.tangent (T% (X i)) (x₀ i)) :
    MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ I)
      (ModelWithCorners.pi fun _ : ι ↦ I).tangent (T% (piVectorField X)) x₀ := by
  rw [mdifferentiableAt_section]
  refine (mdifferentiableAt_pi_space.mpr fun i ↦ ?_).congr_of_eventuallyEq
    (trivializationAt_pi_snd_eventuallyEq (piVectorField X) x₀)
  change MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ I) 𝓘(𝕜, E)
    ((fun y ↦ (trivializationAt E (TangentSpace I) (x₀ i) ⟨y, X i y⟩).2) ∘
      fun x : ι → M ↦ x i) x₀
  exact ((mdifferentiableAt_section I (X i)).mp (hX i)).comp x₀
    (TauCeti.hasMFDerivAt_apply (I := fun _ : ι ↦ I) i x₀).mdifferentiableAt

/-- If `X` is `C^n` at each coordinate `x₀ i`, then `diagVectorField ι X` is `C^n` at `x₀`. -/
theorem contMDiffAt_diagVectorField {ι : Type*} [Fintype ι] {n : ℕ∞ω}
    {X : Π y : M, TangentSpace I y} {x₀ : ι → M}
    (hX : ∀ i : ι, ContMDiffAt I I.tangent n (T% X) (x₀ i)) :
    ContMDiffAt (ModelWithCorners.pi fun _ : ι ↦ I) (ModelWithCorners.pi fun _ : ι ↦ I).tangent n
      (T% (diagVectorField ι X)) x₀ :=
  contMDiffAt_piVectorField hX

/-- If `X` is a `C^n` vector field on `M`, then `diagVectorField ι X` is `C^n` on `ι → M`. -/
theorem contMDiff_diagVectorField {ι : Type*} [Fintype ι] {n : ℕ∞ω}
    {X : Π y : M, TangentSpace I y} (hX : ContMDiff I I.tangent n (T% X)) :
    ContMDiff (ModelWithCorners.pi fun _ : ι ↦ I) (ModelWithCorners.pi fun _ : ι ↦ I).tangent n
      (T% (diagVectorField ι X)) :=
  fun x₀ ↦ contMDiffAt_diagVectorField fun i ↦ hX (x₀ i)

/-- If `X` is differentiable at each coordinate `x₀ i`, then `diagVectorField ι X` is
differentiable at `x₀`. -/
theorem mdifferentiableAt_diagVectorField {ι : Type*} [Fintype ι]
    {X : Π y : M, TangentSpace I y} {x₀ : ι → M}
    (hX : ∀ i : ι, MDifferentiableAt I I.tangent (T% X) (x₀ i)) :
    MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ I)
      (ModelWithCorners.pi fun _ : ι ↦ I).tangent (T% (diagVectorField ι X)) x₀ :=
  mdifferentiableAt_piVectorField hX

/-- If `X` is a differentiable vector field on `M`, then `diagVectorField ι X` is differentiable
on `ι → M`. -/
theorem mdifferentiable_diagVectorField {ι : Type*} [Fintype ι]
    {X : Π y : M, TangentSpace I y} (hX : MDifferentiable I I.tangent (T% X)) :
    MDifferentiable (ModelWithCorners.pi fun _ : ι ↦ I)
      (ModelWithCorners.pi fun _ : ι ↦ I).tangent (T% (diagVectorField ι X)) :=
  fun x₀ ↦ mdifferentiableAt_diagVectorField fun i ↦ hX (x₀ i)

/-- If `X` is `C^n` at `x₀ j`, then `slotVectorField j X` is `C^n` at `x₀`. -/
theorem contMDiffAt_slotVectorField {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ∞ω} (j : ι)
    {X : Π y : M, TangentSpace I y} {x₀ : ι → M}
    (hX : ContMDiffAt I I.tangent n (T% X) (x₀ j)) :
    ContMDiffAt (ModelWithCorners.pi fun _ : ι ↦ I) (ModelWithCorners.pi fun _ : ι ↦ I).tangent n
      (T% (slotVectorField j X)) x₀ := by
  rw [slotVectorField_eq_piVectorField]
  refine contMDiffAt_piVectorField fun i ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]; exact hX
  · simp only [hij, ↓reduceIte]; exact (contMDiff_zeroSection 𝕜 (TangentSpace I)).contMDiffAt

/-- If `X` is a `C^n` vector field on `M`, then `slotVectorField j X` is `C^n` on `ι → M`. -/
theorem contMDiff_slotVectorField {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ∞ω} (j : ι)
    {X : Π y : M, TangentSpace I y} (hX : ContMDiff I I.tangent n (T% X)) :
    ContMDiff (ModelWithCorners.pi fun _ : ι ↦ I) (ModelWithCorners.pi fun _ : ι ↦ I).tangent n
      (T% (slotVectorField j X)) :=
  fun x₀ ↦ contMDiffAt_slotVectorField j (hX (x₀ j))

/-- If `X` is differentiable at `x₀ j`, then `slotVectorField j X` is differentiable at `x₀`. -/
theorem mdifferentiableAt_slotVectorField {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {X : Π y : M, TangentSpace I y} {x₀ : ι → M}
    (hX : MDifferentiableAt I I.tangent (T% X) (x₀ j)) :
    MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ I)
      (ModelWithCorners.pi fun _ : ι ↦ I).tangent (T% (slotVectorField j X)) x₀ := by
  rw [slotVectorField_eq_piVectorField]
  refine mdifferentiableAt_piVectorField fun i ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]; exact hX
  · simp only [hij, ↓reduceIte]
    exact (contMDiff_zeroSection 𝕜 (TangentSpace I)).mdifferentiableAt one_ne_zero

/-- If `X` is a differentiable vector field on `M`, then `slotVectorField j X` is differentiable
on `ι → M`. -/
theorem mdifferentiable_slotVectorField {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {X : Π y : M, TangentSpace I y} (hX : MDifferentiable I I.tangent (T% X)) :
    MDifferentiable (ModelWithCorners.pi fun _ : ι ↦ I)
      (ModelWithCorners.pi fun _ : ι ↦ I).tangent (T% (slotVectorField j X)) :=
  fun x₀ ↦ mdifferentiableAt_slotVectorField j (hX (x₀ j))

private theorem mlieBracket_piVectorField {ι : Type*} [Fintype ι]
    {X Y : ι → Π y : M, TangentSpace I y} {x : ι → M}
    (hX : ∀ i : ι, MDifferentiableAt I I.tangent (T% (X i)) (x i))
    (hY : ∀ i : ι, MDifferentiableAt I I.tangent (T% (Y i)) (x i)) :
    mlieBracket (ModelWithCorners.pi fun _ : ι ↦ I) (piVectorField X) (piVectorField Y) x =
      piVectorField (fun i ↦ mlieBracket I (X i) (Y i)) x := by
  let J := ModelWithCorners.pi fun _ : ι ↦ I
  let z₀ : ι → E := extChartAt J x x
  have hz₀_apply : ∀ i : ι, z₀ i = extChartAt I (x i) (x i) := fun i ↦ extChartAt_pi_apply x x i
  have hpull_eq : ∀ (W : ι → Π y : M, TangentSpace I y),
      mpullbackWithin 𝓘(𝕜, ι → E) J (extChartAt J x).symm (piVectorField W) (range J)
        =ᶠ[𝓝[range J] z₀]
      fun z i ↦ mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x i)).symm (W i) (range I) (z i) := by
    intro W
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := J) x] with z hz
    let y : ι → M := (extChartAt J x).symm z
    have hy_src : y ∈ (extChartAt J x).source := (extChartAt J x).map_target hz
    have hzes : extChartAt J x y = z := (extChartAt J x).right_inv hz
    funext i
    have hzi : z i ∈ (extChartAt I (x i)).target := by
      rw [extChartAt_pi] at hz; exact hz i (mem_univ i)
    have hy_i : y i = (extChartAt I (x i)).symm (z i) := by
      simp only [y, J, extChartAt_pi, PartialEquiv.pi_symm, PartialEquiv.pi_apply, Pi.map_apply]
    have hsrc_i : y i ∈ (extChartAt I (x i)).source := by
      rw [hy_i]; exact (extChartAt I (x i)).map_target hzi
    have hzes_i : extChartAt I (x i) (y i) = z i := by
      rw [hy_i]; exact (extChartAt I (x i)).right_inv hzi
    have hp1 := VectorField.mpullbackWithin_extChartAt_symm_apply (I := J) (piVectorField W) hy_src
    rw [hzes, TangentBundle.trivializationAt_apply_tangentCoordChange] at hp1
    have hp2 := VectorField.mpullbackWithin_extChartAt_symm_apply (I := I) (W i) hsrc_i
    rw [hzes_i, TangentBundle.trivializationAt_apply_tangentCoordChange] at hp2
    exact (congrFun hp1 i).trans ((tangentCoordChange_pi_apply
      ⟨mem_extChartAt_source (I := J) y, hy_src⟩ (piVectorField W y : ι → E) i).trans hp2.symm)
  have hchart_diff : ∀ (W : ι → Π y : M, TangentSpace I y),
      (∀ i : ι, MDifferentiableAt I I.tangent (T% (W i)) (x i)) →
      ∀ i : ι, DifferentiableWithinAt 𝕜
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x i)).symm (W i) (range I))
        (range I) (z₀ i) := by
    intro W hW i
    rw [hz₀_apply i]
    simpa using ((hW i).mdifferentiableWithinAt (s := univ))
      |>.differentiableWithinAt_mpullbackWithin_extChartAt_symm
  have hudJ : UniqueDiffWithinAt 𝕜 (range J) z₀ :=
    J.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hfderiv_pi : ∀ (W : ι → Π y : M, TangentSpace I y),
      (∀ i : ι, DifferentiableWithinAt 𝕜
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x i)).symm (W i) (range I)) (range I) (z₀ i)) →
      ∀ (v : ι → E) (i : ι),
        fderivWithin 𝕜
          (mpullbackWithin 𝓘(𝕜, ι → E) J (extChartAt J x).symm (piVectorField W) (range J))
          (range J) z₀ v i =
        fderivWithin 𝕜
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x i)).symm (W i) (range I))
          (range I) (z₀ i) (v i) := by
    intro W hW v i
    have hhas : HasFDerivWithinAt
        (fun z : ι → E ↦ fun j : ι ↦
          mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x j)).symm (W j) (range I) (z j))
        (ContinuousLinearMap.pi fun j ↦
          (fderivWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x j)).symm (W j) (range I))
            (range I) (z₀ j)).comp (ContinuousLinearMap.proj (R := 𝕜) j))
        (range J) z₀ := by
      refine hasFDerivWithinAt_pi.mpr fun j ↦ ?_
      have hmaps : MapsTo (fun z : ι → E ↦ z j) (range J) (range I) := by
        rintro z ⟨u, rfl⟩; exact ⟨u j, rfl⟩
      exact (hW j).hasFDerivWithinAt.comp z₀
        (hasFDerivAt_apply (𝕜 := 𝕜) j z₀).hasFDerivWithinAt hmaps
    have hcongr := hhas.congr_of_eventuallyEq (hpull_eq W)
      ((hpull_eq W).self_of_nhdsWithin
        (extChartAt_target_subset_range x (mem_extChartAt_target x)))
    exact congrArg (fun L : (ι → E) →L[𝕜] (ι → E) ↦ L v i) (hcongr.fderivWithin hudJ)
  rw [← mlieBracketWithin_univ,
    ← VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm
      (piVectorField X) (piVectorField Y) univ x]
  simp only [preimage_univ, univ_inter]
  funext i
  have hlbJ := congrFun (congrFun (VectorField.lieBracketWithin_eq (𝕜 := 𝕜) (E := ι → E)
    (V := mpullbackWithin 𝓘(𝕜, ι → E) J (extChartAt J x).symm (piVectorField X) (range J))
    (W := mpullbackWithin 𝓘(𝕜, ι → E) J (extChartAt J x).symm (piVectorField Y) (range J))
    (s := range J)) z₀) i
  have hVX : (mpullbackWithin 𝓘(𝕜, ι → E) J (extChartAt J x).symm
      (piVectorField X) (range J) z₀ : ι → E) i =
      mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x i)).symm (X i) (range I) (z₀ i) := by
    rw [VectorField.mpullbackWithin_extChartAt_symm_self (piVectorField X) x,
      hz₀_apply i, VectorField.mpullbackWithin_extChartAt_symm_self]; rfl
  have hVY : (mpullbackWithin 𝓘(𝕜, ι → E) J (extChartAt J x).symm
      (piVectorField Y) (range J) z₀ : ι → E) i =
      mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x i)).symm (Y i) (range I) (z₀ i) := by
    rw [VectorField.mpullbackWithin_extChartAt_symm_self (piVectorField Y) x,
      hz₀_apply i, VectorField.mpullbackWithin_extChartAt_symm_self]; rfl
  have h1 := (hfderiv_pi Y (hchart_diff Y hY)
      (mpullbackWithin 𝓘(𝕜, ι → E) J (extChartAt J x).symm (piVectorField X) (range J) z₀) i).trans
    (congrArg _ hVX)
  have h2 := (hfderiv_pi X (hchart_diff X hX)
      (mpullbackWithin 𝓘(𝕜, ι → E) J (extChartAt J x).symm (piVectorField Y) (range J) z₀) i).trans
    (congrArg _ hVY)
  have hbr := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm (X i) (Y i) univ (x i)
  simp only [preimage_univ, univ_inter, mlieBracketWithin_univ] at hbr
  have hlbI := congrFun (VectorField.lieBracketWithin_eq (𝕜 := 𝕜) (E := E)
    (V := mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x i)).symm (X i) (range I))
    (W := mpullbackWithin 𝓘(𝕜, E) I (extChartAt I (x i)).symm (Y i) (range I))
    (s := range I)) (z₀ i)
  rw [← hz₀_apply i] at hbr
  exact hlbJ.trans ((congrArg₂ (· - ·) h1 h2).trans (hlbI.symm.trans hbr))

/-- **Lie bracket homomorphism for diagonal prolongations**: on a `C¹` manifold, the manifold Lie
bracket of two diagonally prolonged vector fields at `x` equals the diagonal prolongation of their
manifold Lie bracket whenever `X` and `Y` are differentiable at every coordinate `x i`. -/
theorem mlieBracket_diagVectorField {ι : Type*} [Fintype ι]
    {X Y : Π y : M, TangentSpace I y} {x : ι → M}
    (hX : ∀ i : ι, MDifferentiableAt I I.tangent (T% X) (x i))
    (hY : ∀ i : ι, MDifferentiableAt I I.tangent (T% Y) (x i)) :
    mlieBracket (ModelWithCorners.pi fun _ : ι ↦ I) (diagVectorField ι X) (diagVectorField ι Y) x =
      diagVectorField ι (mlieBracket I X Y) x :=
  mlieBracket_piVectorField hX hY

/-- Global equality `[X^{(ι)}, Y^{(ι)}] = [X, Y]^{(ι)}` for differentiable vector fields on `M`. -/
theorem mlieBracket_diagVectorField_eq {ι : Type*} [Fintype ι]
    {X Y : Π y : M, TangentSpace I y}
    (hX : MDifferentiable I I.tangent (T% X)) (hY : MDifferentiable I I.tangent (T% Y)) :
    mlieBracket (ModelWithCorners.pi fun _ : ι ↦ I) (diagVectorField ι X) (diagVectorField ι Y) =
      diagVectorField ι (mlieBracket I X Y) :=
  funext fun x ↦ mlieBracket_diagVectorField (fun i ↦ hX (x i)) (fun i ↦ hY (x i))

/-- Coordinate-slot lifts in the same slot `j` preserve the manifold Lie bracket. -/
theorem mlieBracket_slotVectorField_self {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {X Y : Π y : M, TangentSpace I y} {x : ι → M}
    (hX : MDifferentiableAt I I.tangent (T% X) (x j))
    (hY : MDifferentiableAt I I.tangent (T% Y) (x j)) :
    mlieBracket (ModelWithCorners.pi fun _ : ι ↦ I)
        (slotVectorField j X) (slotVectorField j Y) x =
      slotVectorField j (mlieBracket I X Y) x := by
  have h0 : ∀ y : M, MDifferentiableAt I I.tangent (T% (0 : Π z : M, TangentSpace I z)) y :=
    fun y ↦ (contMDiff_zeroSection 𝕜 (TangentSpace I)).mdifferentiableAt one_ne_zero
  rw [slotVectorField_eq_piVectorField j X, slotVectorField_eq_piVectorField j Y,
    mlieBracket_piVectorField
      (fun i ↦ if hij : i = j then by subst hij; simpa using hX else by simpa [hij] using h0 _)
      (fun i ↦ if hij : i = j then by subst hij; simpa using hY else by simpa [hij] using h0 _),
    slotVectorField_eq_piVectorField]
  funext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [piVectorField, ↓reduceIte]; rfl
  · simp only [piVectorField, hij, ↓reduceIte, mlieBracket_zero_left]; rfl

/-- Coordinate-slot lifts in distinct slots `j ≠ l` commute under the manifold Lie bracket. -/
@[simp] theorem mlieBracket_slotVectorField_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {j l : ι}
    (hjl : j ≠ l) {X Y : Π y : M, TangentSpace I y} {x : ι → M}
    (hX : MDifferentiableAt I I.tangent (T% X) (x j))
    (hY : MDifferentiableAt I I.tangent (T% Y) (x l)) :
    mlieBracket (ModelWithCorners.pi fun _ : ι ↦ I)
        (slotVectorField j X) (slotVectorField l Y) x = 0 := by
  have h0 : ∀ y : M, MDifferentiableAt I I.tangent (T% (0 : Π z : M, TangentSpace I z)) y :=
    fun y ↦ (contMDiff_zeroSection 𝕜 (TangentSpace I)).mdifferentiableAt one_ne_zero
  rw [slotVectorField_eq_piVectorField j X, slotVectorField_eq_piVectorField l Y,
    mlieBracket_piVectorField
      (fun i ↦ if hij : i = j then by subst hij; simpa using hX else by simpa [hij] using h0 _)
      (fun i ↦ if hil : i = l then by subst hil; simpa using hY else by simpa [hil] using h0 _)]
  funext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [piVectorField, ↓reduceIte, hjl, mlieBracket_zero_right]; rfl
  · simp only [piVectorField, hij, ↓reduceIte, mlieBracket_zero_left]; rfl

end RegularityAndBracket

section DirectionalDeriv
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of `f.diagSum ι` at `x : ι → M` applied to any product tangent vector `v` is
the sum of the factor differentials `mvfderiv I f (x i) (v i)`. -/
@[grind =] theorem mvfderiv_diagSum_apply (ι : Type*) [Fintype ι] (f : C^∞⟮I, M; ℝ⟯)
    (x : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x) :
    mvfderiv (ModelWithCorners.pi fun _ : ι ↦ I) (f.diagSum ι) x v =
      ∑ i : ι, mvfderiv I f (x i) (v i) := by
  let J := ModelWithCorners.pi fun _ : ι ↦ I
  have hdiff : ∀ i ∈ (Finset.univ : Finset ι),
      MDifferentiableAt J 𝓘(ℝ, ℝ) (fun y : ι → M ↦ f (y i)) x := fun i _ ↦
    (f.contMDiff.mdifferentiableAt (by simp)).comp x
      (TauCeti.hasMFDerivAt_apply i x).mdifferentiableAt
  rw [ContMDiffMap.coe_diagSum, mvfderiv_fun_sum hdiff, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change mvfderiv J (⇑f ∘ fun y : ι → M ↦ y i) x v = mvfderiv I f (x i) (v i)
  rw [mvfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
    (TauCeti.hasMFDerivAt_apply i x).mdifferentiableAt, ContinuousLinearMap.comp_apply,
    TauCeti.mfderiv_apply]
  rfl

/-- Directional derivative of `f.diagSum ι` along `diagVectorField ι X`. -/
@[grind =] theorem mvfderiv_diagSum_diagVectorField (ι : Type*) [Fintype ι]
    (f : C^∞⟮I, M; ℝ⟯) (X : Π y : M, TangentSpace I y) (x : ι → M) :
    mvfderiv (ModelWithCorners.pi fun _ : ι ↦ I) (f.diagSum ι) x (diagVectorField ι X x) =
      ∑ i : ι, mvfderiv I f (x i) (X (x i)) :=
  mvfderiv_diagSum_apply ι f x (diagVectorField ι X x)

/-- Directional derivative of `f.diagSum ι` along a single slot lift `slotVectorField j X`. -/
@[grind =] theorem mvfderiv_diagSum_slotVectorField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (f : C^∞⟮I, M; ℝ⟯) (X : Π y : M, TangentSpace I y) (x : ι → M) :
    mvfderiv (ModelWithCorners.pi fun _ : ι ↦ I) (f.diagSum ι) x (slotVectorField j X x) =
      mvfderiv I f (x j) (X (x j)) := by
  rw [mvfderiv_diagSum_apply, Finset.sum_eq_single j]
  · exact congrArg (mvfderiv I f (x j)) (slotVectorField_apply_self j X x)
  · intro i _ hij
    exact (congrArg (mvfderiv I f (x i)) (slotVectorField_apply_of_ne X x hij)).trans (map_zero _)
  · intro hj; exact (hj (Finset.mem_univ j)).elim

end DirectionalDeriv

/-! ### Prolongation linear independence theorem -/

section ProlongationRank
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def vfCoord (V : Π y : M, TangentSpace I y) (y : M) : E := V y

/-- Coordinate projection `v ↦ v i` on a product tangent space as a `𝕜`-linear map. -/
private def tangentPiProj {ι : Type*} [Fintype ι] (x : ι → M) (i : ι) :
    TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x →ₗ[𝕜] E where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem tangentPiProj_diag {ι : Type*} [Fintype ι] (x : ι → M) (i : ι)
    (X : Π y : M, TangentSpace I y) :
    tangentPiProj (I := I) x i (diagVectorField ι X x) = vfCoord (I := I) X (x i) := rfl

private theorem tangentPiProj_ext {ι : Type*} [Fintype ι] {x : ι → M}
    {u v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x}
    (h : ∀ i : ι, tangentPiProj (I := I) x i u = tangentPiProj (I := I) x i v) : u = v :=
  funext h

/-- **Prolongation Linear Independence Theorem**: for every finite `𝕜`-linearly independent family
`Y : Fin r → (Π x : M, TangentSpace I x)` of vector fields on `M`, there exist `m ≤ r` and an
`m`-tuple of points `q : Fin m → M` at which the diagonally prolonged tangent vectors
`α ↦ diagVectorField (Fin m) (Y α) q` are `𝕜`-linearly independent in
`TangentSpace (ModelWithCorners.pi fun _ : Fin m ↦ I) q`. -/
theorem exists_fin_linearIndependent_diagVectorField {r : ℕ}
    {Y : Fin r → Π x : M, TangentSpace I x} (hY : LinearIndependent 𝕜 Y) :
    ∃ m ≤ r, ∃ q : Fin m → M,
      LinearIndependent 𝕜 (fun α : Fin r ↦ diagVectorField (Fin m) (Y α) q) := by
  induction r with
  | zero => exact ⟨0, le_rfl, Fin.elim0, linearIndependent_empty_type⟩
  | succ r ih =>
    obtain ⟨m, hm, q, hq⟩ := ih (hY.comp Fin.castSucc (Fin.castSucc_injective r))
    by_cases halready :
        LinearIndependent 𝕜 (fun α : Fin (r + 1) ↦ diagVectorField (Fin m) (Y α) q)
    · exact ⟨m, Nat.le_succ_of_le hm, q, halready⟩
    · have hmem : diagVectorField (Fin m) (Y (Fin.last r)) q ∈
          Submodule.span 𝕜 (Set.range fun α : Fin r ↦
            diagVectorField (Fin m) (Y α.castSucc) q) := by
        by_contra hnotmem
        apply halready
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_castSucc] at hg
        have hglast : g (Fin.last r) = 0 := by
          by_contra hne
          apply hnotmem
          have h1 := congrArg ((g (Fin.last r))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
          have hsolve : diagVectorField (Fin m) (Y (Fin.last r)) q =
              ∑ α : Fin r, (-(g (Fin.last r))⁻¹ * g α.castSucc) •
                diagVectorField (Fin m) (Y α.castSucc) q := by
            simpa [inv_smul_smul₀ hne, Finset.smul_sum, smul_smul, neg_mul] using h1
          rw [hsolve]
          exact Submodule.sum_mem _ fun α _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
        rw [hglast, zero_smul, add_zero] at hg
        exact Fin.lastCases hglast (Fintype.linearIndependent_iff.mp hq _ hg)
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hexists_z : ∃ z : M, Y (Fin.last r) z ≠ ∑ α : Fin r, c α • Y α.castSucc z := by
        by_contra hall
        push Not at hall
        let coeff : Fin (r + 1) → 𝕜 := Fin.lastCases (motive := fun _ ↦ 𝕜) (-1 : 𝕜) c
        have hrel : ∑ β : Fin (r + 1), coeff β • Y β = 0 := by
          funext z
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fin.sum_univ_castSucc,
            coeff, Fin.lastCases_castSucc, Fin.lastCases_last, neg_one_smul, hall z,
            add_neg_cancel]
        have hzero := Fintype.linearIndependent_iff.mp hY coeff hrel (Fin.last r)
        simp [coeff] at hzero
      obtain ⟨z, hz⟩ := hexists_z
      refine ⟨m + 1, Nat.succ_le_succ hm, Fin.snoc q z, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_castSucc] at ha
      have ha_q : ∑ α : Fin r, (a α.castSucc + a (Fin.last r) * c α) •
          diagVectorField (Fin m) (Y α.castSucc) q = 0 := by
        refine tangentPiProj_ext fun i ↦ ?_
        have hi := congrArg (tangentPiProj (I := I) (Fin.snoc q z) i.castSucc) ha
        have hci := (congrArg (tangentPiProj (I := I) q i) hc).symm
        simp only [map_add, map_sum, map_smul, map_zero, tangentPiProj_diag,
          Fin.snoc_castSucc] at hi
        simp only [map_sum, map_smul, tangentPiProj_diag] at hci
        simp only [map_sum, map_smul, map_zero, tangentPiProj_diag]
        rw [hci, Finset.smul_sum, ← Finset.sum_add_distrib] at hi
        simpa only [add_smul, mul_smul] using hi
      have ha_cast : ∀ α : Fin r, a α.castSucc = -(a (Fin.last r) * c α) := fun α ↦
        eq_neg_of_add_eq_zero_left (Fintype.linearIndependent_iff.mp hq _ ha_q α)
      have ha_z : a (Fin.last r) •
          (vfCoord (I := I) (Y (Fin.last r)) z -
            ∑ α : Fin r, c α • vfCoord (I := I) (Y α.castSucc) z) = 0 := by
        have hz_eq := congrArg (tangentPiProj (I := I) (Fin.snoc q z) (Fin.last m)) ha
        simp only [map_add, map_sum, map_smul, map_zero, tangentPiProj_diag,
          Fin.snoc_last] at hz_eq
        have hsum_eq : (∑ α : Fin r, a α.castSucc • vfCoord (I := I) (Y α.castSucc) z) =
            -(a (Fin.last r) • ∑ α : Fin r, c α • vfCoord (I := I) (Y α.castSucc) z) := by
          rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun α _ ↦ by rw [ha_cast α, neg_smul, mul_smul]
        rw [hsum_eq] at hz_eq
        rwa [smul_sub, sub_eq_neg_add]
      have hdiff_ne : vfCoord (I := I) (Y (Fin.last r)) z -
          ∑ α : Fin r, c α • vfCoord (I := I) (Y α.castSucc) z ≠ 0 :=
        fun hsub ↦ hz (sub_eq_zero.mp hsub)
      have halast : a (Fin.last r) = 0 := (smul_eq_zero.mp ha_z).resolve_right hdiff_ne
      refine Fin.lastCases halast fun α ↦ ?_
      rw [ha_cast α, halast, zero_mul, neg_zero]

/-- On a nonempty manifold `M`, any `𝕜`-linearly independent family of `r` vector fields becomes
pointwise `𝕜`-linearly independent on `Fin r → M` at some configuration `q : Fin r → M`. -/
theorem exists_tuple_linearIndependent_diagVectorField [Nonempty M] {r : ℕ}
    {Y : Fin r → Π x : M, TangentSpace I x} (hY : LinearIndependent 𝕜 Y) :
    ∃ q : Fin r → M,
      LinearIndependent 𝕜 (fun α : Fin r ↦ diagVectorField (Fin r) (Y α) q) := by
  obtain ⟨m, hm, q₀, hq₀⟩ := exists_fin_linearIndependent_diagVectorField hY
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let q : Fin r → M := fun i ↦ if h : i.val < m then q₀ ⟨i.val, h⟩ else x₀
  refine ⟨q, Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_⟩
  refine Fintype.linearIndependent_iff.mp hq₀ a (tangentPiProj_ext fun j ↦ ?_)
  have hjr : j.val < r := j.isLt.trans_le hm
  have hqj : q ⟨j.val, hjr⟩ = q₀ j := by simp only [q, j.isLt, ↓reduceDIte]
  have hval := congrArg (tangentPiProj (I := I) q ⟨j.val, hjr⟩) ha
  simp only [map_sum, map_smul, map_zero, tangentPiProj_diag, hqj] at hval
  simpa only [map_sum, map_smul, map_zero, tangentPiProj_diag] using hval

end ProlongationRank

end Manifold

/-! ### Diagonal prolongation of smooth differential forms and symplectic structures -/

namespace TauCeti.SmoothForm

section Forms
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Diagonal prolongation `∑ i : ι, prᵢ^* α` of a smooth `k`-form `α` on `M` to `ι → M`. -/
noncomputable def diagSum [IsManifold I 1 M] (ι : Type*) [Fintype ι]
    (α : SmoothForm I M F k) :
    SmoothForm (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M) F k :=
  ∑ i : ι, mpullback (fun x : ι → M ↦ x i) _root_.contMDiff_apply α

/-- Unfolded sum-of-pullbacks definition of `TauCeti.SmoothForm.diagSum`. -/
theorem diagSum_def [IsManifold I 1 M] (ι : Type*) [Fintype ι] (α : SmoothForm I M F k) :
    α.diagSum ι = ∑ i : ι, mpullback (fun x : ι → M ↦ x i) _root_.contMDiff_apply α := by rfl

@[simp, grind =] theorem diagSum_apply [IsManifold I 1 M] (ι : Type*) [Fintype ι]
    (α : SmoothForm I M F k) (x : ι → M)
    (v : Fin k → TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x) :
    (α.diagSum ι).1 x v = ∑ i : ι, α.1 (x i) (fun j ↦ v j i) := by
  rw [diagSum_def, Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mpullback_apply]
  congr 1
  funext j
  rw [TauCeti.mfderiv_apply]
  rfl

@[simp, grind =] theorem diagSum_zero [IsManifold I 1 M] (ι : Type*) [Fintype ι] :
    (0 : SmoothForm I M F k).diagSum ι = 0 := by simp [diagSum_def]

@[simp, grind =] theorem diagSum_add [IsManifold I 1 M] (ι : Type*) [Fintype ι]
    (α β : SmoothForm I M F k) : (α + β).diagSum ι = α.diagSum ι + β.diagSum ι := by
  simp [diagSum_def, Finset.sum_add_distrib]

@[simp, grind =] theorem diagSum_neg [IsManifold I 1 M] (ι : Type*) [Fintype ι]
    (α : SmoothForm I M F k) : (-α).diagSum ι = -α.diagSum ι := by simp [diagSum_def]

@[simp, grind =] theorem diagSum_sub [IsManifold I 1 M] (ι : Type*) [Fintype ι]
    (α β : SmoothForm I M F k) : (α - β).diagSum ι = α.diagSum ι - β.diagSum ι := by
  rw [sub_eq_add_neg, diagSum_add, diagSum_neg, sub_eq_add_neg]

@[simp, grind =] theorem diagSum_smul [IsManifold I 1 M] (ι : Type*) [Fintype ι] (c : ℝ)
    (α : SmoothForm I M F k) : (c • α).diagSum ι = c • α.diagSum ι := by
  simp [diagSum_def, Finset.smul_sum]

/-- On `0`-forms of smooth real functions, `SmoothForm.diagSum` agrees with
`ContMDiffMap.diagSum`. -/
@[simp, grind =] theorem diagSum_ofFunction [IsManifold I 1 M] (ι : Type*) [Fintype ι]
    (f : C^∞⟮I, M; ℝ⟯) : (ofFunction f).diagSum ι = ofFunction (f.diagSum ι) := by
  apply Subtype.ext; funext x; ext v
  rw [TauCeti.SmoothForm.coe_ofFunction (f.diagSum ι), RoughForm.ofFunction_apply,
    ContMDiffMap.diagSum_apply, diagSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.SmoothForm.coe_ofFunction f]
  exact RoughForm.ofFunction_apply ⇑f (x i) _

/-- Diagonal prolongation commutes with the bundled exterior derivative `mextDerivₗ`. -/
@[simp, grind =] theorem mextDerivₗ_diagSum [IsManifold I 2 M] (ι : Type*) [Fintype ι]
    (α : SmoothForm I M F k) :
    mextDerivₗ (ModelWithCorners.pi fun _ : ι ↦ I) k (α.diagSum ι) =
      (mextDerivₗ I k α).diagSum ι := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by norm_num)
  rw [diagSum_def, map_sum, diagSum_def]
  exact Finset.sum_congr rfl fun i _ ↦
    mextDerivₗ_mpullback (I := ModelWithCorners.pi fun _ : ι ↦ I) (I' := I)
      (fun x : ι → M ↦ x i) _root_.contMDiff_apply k α

/-- Diagonal prolongation preserves closedness of smooth differential forms. -/
theorem IsClosed.diagSum [IsManifold I 2 M] (ι : Type*) [Fintype ι] {α : SmoothForm I M F k}
    (hα : α.IsClosed) : (α.diagSum ι).IsClosed := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by norm_num)
  rw [isClosed_iff_mextDerivₗ_eq_zero] at hα ⊢
  rw [mextDerivₗ_diagSum, hα, diagSum_zero]

/-- Pullback of `α.diagSum ι` along the diagonal `y ↦ fun _ ↦ y` scales `α` by
`Fintype.card ι`. -/
theorem mpullback_diag_diagSum [IsManifold I 1 M] (ι : Type*) [Fintype ι]
    (α : SmoothForm I M F k) :
    mpullback (fun y : M ↦ fun _ : ι ↦ y) (contMDiff_pi_iff.mpr fun _ ↦ contMDiff_id)
        (α.diagSum ι) = (Fintype.card ι : ℝ) • α := by
  rw [diagSum_def, map_sum]
  have hterm : ∀ i : ι,
      mpullback (fun y : M ↦ fun _ : ι ↦ y) (contMDiff_pi_iff.mpr fun _ ↦ contMDiff_id)
        (mpullback (fun x : ι → M ↦ x i) _root_.contMDiff_apply α) = α := fun i ↦ by
    rw [mpullback_mpullback]
    exact LinearMap.congr_fun mpullback_id α
  simp [hterm, Nat.cast_smul_eq_nsmul ℝ]

/-- When `ι` is nonempty, `α.diagSum ι` is closed if and only if `α` is closed. -/
@[simp] theorem isClosed_diagSum_iff [IsManifold I 2 M] (ι : Type*) [Fintype ι] [Nonempty ι]
    (α : SmoothForm I M F k) : (α.diagSum ι).IsClosed ↔ α.IsClosed := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by norm_num)
  refine ⟨fun h ↦ ?_, fun h ↦ h.diagSum ι⟩
  have hpull := h.mpullback (fun y : M ↦ fun _ : ι ↦ y) (contMDiff_pi_iff.mpr fun _ ↦ contMDiff_id)
  rw [mpullback_diag_diagSum] at hpull
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [smul_inv_smul₀ hcard] using hpull.smul (Fintype.card ι : ℝ)⁻¹

end Forms

end TauCeti.SmoothForm

namespace TauCeti.SmoothTwoForm

section Symplectic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Diagonal prolongation `∑ i : ι, prᵢ^* σ` of a smooth two-form `σ` on `M` to `ι → M`. -/
noncomputable abbrev diagSum (ι : Type*) [Fintype ι] (σ : SmoothTwoForm I M) :
    SmoothTwoForm (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M) :=
  SmoothForm.diagSum ι σ

/-- Unfolded sum-of-pullbacks characterization of `TauCeti.SmoothTwoForm.diagSum`. -/
theorem diagSum_def (ι : Type*) [Fintype ι] (σ : SmoothTwoForm I M) :
    σ.diagSum ι =
      ∑ i : ι, SmoothForm.mpullback (fun x : ι → M ↦ x i) _root_.contMDiff_apply σ := by rfl

/-- Bilinear evaluation of `σ.diagSum ι` equals the sum of the factor evaluations. -/
@[grind =] theorem eval₂_diagSum (ι : Type*) [Fintype ι] (σ : SmoothTwoForm I M) (x : ι → M)
    (u v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x) :
    SmoothBundleForm.eval₂ (σ.diagSum ι) x u v =
      ∑ i : ι, SmoothBundleForm.eval₂ σ (x i) (u i) (v i) := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.diagSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvec : (fun j : Fin 2 ↦ ((![u, v] j : ι → E) i : TangentSpace I (x i))) =
      ![(u i : TangentSpace I (x i)), (v i : TangentSpace I (x i))] := by
    funext j; fin_cases j <;> rfl
  exact (congrArg (σ.1 (x i)) hvec).trans (SmoothBundleForm.eval₂_apply σ (x i) (u i) (v i)).symm

/-- Fiberwise nondegeneracy is preserved by diagonal prolongation to any finite product `ι → M`. -/
theorem IsNondegenerate.diagSum (ι : Type*) [Fintype ι] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) : (σ.diagSum ι).IsNondegenerate := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [isNondegenerate_iff_separatingLeft] at hσ ⊢
  intro x u hu
  funext i
  refine hσ (x i) (u i) fun w ↦ ?_
  let v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x :=
    Manifold.slotVectorField i (fun _ ↦ w) x
  have hw := hu v
  rw [eval₂_diagSum, Finset.sum_eq_single i] at hw
  · exact (congrArg (SmoothBundleForm.eval₂ σ (x i) (u i))
      (Manifold.slotVectorField_apply_self i (fun _ : M ↦ w) x)).symm.trans hw
  · intro j _ hji
    exact (congrArg (SmoothBundleForm.eval₂ σ (x j) (u j))
      (Manifold.slotVectorField_apply_of_ne (fun _ : M ↦ w) x hji)).trans
      (SmoothBundleForm.eval₂_zero_right σ (x j) (u j))
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- When `ι` is nonempty, `σ.diagSum ι` is fiberwise nondegenerate if and only if `σ` is. -/
@[simp] theorem isNondegenerate_diagSum_iff (ι : Type*) [Fintype ι] [Nonempty ι]
    (σ : SmoothTwoForm I M) : (σ.diagSum ι).IsNondegenerate ↔ σ.IsNondegenerate := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  refine ⟨fun h ↦ ?_, fun h ↦ h.diagSum ι⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [isNondegenerate_iff_separatingLeft] at h ⊢
  intro y v hv
  let u : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) (fun _ : ι ↦ y) :=
    Manifold.slotVectorField i₀ (fun _ ↦ v) (fun _ ↦ y)
  have hu : u = 0 := by
    refine h (fun _ ↦ y) u fun w ↦ ?_
    rw [eval₂_diagSum, Finset.sum_eq_single i₀]
    · exact (congrArg (fun z ↦ SmoothBundleForm.eval₂ σ y z (w i₀))
        (Manifold.slotVectorField_apply_self i₀ (fun _ : M ↦ v) (fun _ ↦ y))).trans (hv (w i₀))
    · intro j _ hji
      exact (congrArg (fun z ↦ SmoothBundleForm.eval₂ σ y z (w j))
        (Manifold.slotVectorField_apply_of_ne (fun _ : M ↦ v) (fun _ ↦ y) hji)).trans
        (SmoothBundleForm.eval₂_zero_left σ y (w j))
    · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
  exact (Manifold.slotVectorField_apply_self i₀ (fun _ : M ↦ v) (fun _ ↦ y)).symm.trans
    (congrFun hu i₀)

/-- Diagonal prolongation of a symplectic form on `M` is a symplectic form on `ι → M`. -/
theorem IsSymplectic.diagSum (ι : Type*) [Fintype ι] {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) : (σ.diagSum ι).IsSymplectic := by
  have : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  exact ⟨hσ.isClosed.diagSum ι, hσ.isNondegenerate.diagSum ι⟩

/-- If `X` is a Hamiltonian vector field of `f` for `σ`, then `Manifold.diagVectorField ι X` is a
Hamiltonian vector field of `f.diagSum ι` for `σ.diagSum ι`. -/
theorem IsHamiltonianVectorField.diagSum (ι : Type*) [Fintype ι] {σ : SmoothTwoForm I M}
    {f : C^∞⟮I, M; ℝ⟯} {X : Π y : M, TangentSpace I y} (hX : σ.IsHamiltonianVectorField f X) :
    (σ.diagSum ι).IsHamiltonianVectorField (f.diagSum ι) (Manifold.diagVectorField ι X) := by
  rw [isHamiltonianVectorField_iff] at hX ⊢
  intro x v
  rw [eval₂_diagSum, Manifold.mvfderiv_diagSum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hX (x i) (v i)

/-- **Hamiltonian vector field prolongation**: for a nondegenerate smooth two-form `σ` on a
finite-dimensional manifold `M` and `f : C^∞⟮I, M; ℝ⟯`, the Hamiltonian vector field of
`f.diagSum ι` for `σ.diagSum ι` is `Manifold.diagVectorField ι (σ.hamiltonianVectorField f)`. -/
theorem IsNondegenerate.hamiltonianVectorField_diagSum [FiniteDimensional ℝ E] (ι : Type*)
    [Fintype ι] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (f : C^∞⟮I, M; ℝ⟯) :
    (σ.diagSum ι).hamiltonianVectorField (f.diagSum ι) =
      Manifold.diagVectorField ι (σ.hamiltonianVectorField f) :=
  (((hσ.diagSum ι).isHamiltonianVectorField_iff_eq).mp
    ((hσ.isHamiltonianVectorField_hamiltonianVectorField f).diagSum ι)).symm

/-- Pointwise formula for the Poisson bracket of two diagonally prolonged smooth functions with
respect to `σ.diagSum ι`. -/
@[simp, grind =] theorem IsNondegenerate.poissonBracket_diagSum_apply [FiniteDimensional ℝ E]
    (ι : Type*) [Fintype ι] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (f g : C^∞⟮I, M; ℝ⟯)
    (x : ι → M) :
    (σ.diagSum ι).poissonBracket (f.diagSum ι) (g.diagSum ι) x =
      ∑ i : ι, σ.poissonBracket f g (x i) := by
  rw [poissonBracket_def, hσ.hamiltonianVectorField_diagSum ι f,
    hσ.hamiltonianVectorField_diagSum ι g, eval₂_diagSum]
  exact Finset.sum_congr rfl fun i _ ↦ (poissonBracket_def σ f g (x i)).symm

/-- The Poisson bracket of two smooth functions with respect to a nondegenerate two-form `σ`,
bundled as `C^∞⟮I, M; ℝ⟯`. -/
noncomputable def IsNondegenerate.poissonBracketMap [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (f g : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨σ.poissonBracket f g,
    hσ.contMDiff_poissonBracket le_rfl (f.contMDiff.of_le (by simp)) (g.contMDiff.of_le (by simp))⟩

@[simp, grind =] theorem IsNondegenerate.poissonBracketMap_apply [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    hσ.poissonBracketMap f g x = σ.poissonBracket f g x := by rfl

/-- **Poisson bracket prolongation (function form)**: `ContMDiffMap.diagSum ι` intertwines the
Poisson brackets of `σ` and `σ.diagSum ι` on smooth functions. -/
theorem IsNondegenerate.poissonBracket_diagSum [FiniteDimensional ℝ E] (ι : Type*) [Fintype ι]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (f g : C^∞⟮I, M; ℝ⟯) :
    (σ.diagSum ι).poissonBracket (f.diagSum ι) (g.diagSum ι) =
      ⇑((hσ.poissonBracketMap f g).diagSum ι) := by
  funext x
  rw [hσ.poissonBracket_diagSum_apply ι f g x, ContMDiffMap.diagSum_apply]
  rfl

/-- **Poisson bracket prolongation (bundled `C^∞` form)**: `ContMDiffMap.diagSum ι` is a Poisson
bracket homomorphism from `(C^∞(M), {·, ·}_σ)` to `(C^∞(ι → M), {·, ·}_{σ.diagSum ι})`. -/
@[simp, grind =] theorem IsNondegenerate.poissonBracketMap_diagSum [FiniteDimensional ℝ E]
    (ι : Type*) [Fintype ι] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (f g : C^∞⟮I, M; ℝ⟯) :
    (hσ.diagSum ι).poissonBracketMap (f.diagSum ι) (g.diagSum ι) =
      (hσ.poissonBracketMap f g).diagSum ι := by
  ext x
  rw [poissonBracketMap_apply, ContMDiffMap.diagSum_apply]
  exact (hσ.poissonBracket_diagSum_apply ι f g x).trans
    (Finset.sum_congr rfl fun i _ ↦ (hσ.poissonBracketMap_apply f g (x i)).symm)

end Symplectic

end TauCeti.SmoothTwoForm

/-! ### Sharpness and non-vacuity witness on `ℝ` -/

namespace Manifold

/-- **Sharpness of the `2`-point prolongation bound on `ℝ`**: the smooth polynomial vector fields
`t ↦ t` (`t ∂_t`) and `t ↦ t²` (`t² ∂_t`) on `ℝ` are:
1. linearly independent over `ℝ` in the global vector space of vector fields on `ℝ`;
2. linearly dependent at every `1`-point prolongation `q : Fin 1 → ℝ`;
3. pointwise linearly independent at the `2`-point prolongation `![1, 2] : Fin 2 → ℝ`, with Lie
   bracket `[t ∂_t, t² ∂_t] = t² ∂_t` preserved by `diagVectorField (Fin 2)`. -/
theorem linearIndependent_polyPair_real_diagVectorField :
    let Y : Fin 2 → Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := ![fun t ↦ t, fun t ↦ t ^ 2]
    LinearIndependent ℝ Y ∧
      (∀ q : Fin 1 → ℝ,
        ¬LinearIndependent ℝ (fun α : Fin 2 ↦ diagVectorField (Fin 1) (Y α) q)) ∧
      LinearIndependent ℝ
        (fun α : Fin 2 ↦ diagVectorField (Fin 2) (Y α) ![1, 2]) ∧
      mlieBracket (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ, ℝ))
        (diagVectorField (Fin 2) (Y 0)) (diagVectorField (Fin 2) (Y 1)) ![1, 2] =
        diagVectorField (Fin 2) (Y 1) ![1, 2] := by
  intro Y
  have hY0 : vfCoord (I := 𝓘(ℝ, ℝ)) (Y 0) = fun t : ℝ ↦ t := rfl
  have hY1 : vfCoord (I := 𝓘(ℝ, ℝ)) (Y 1) = fun t : ℝ ↦ t ^ 2 := rfl
  have h2 : LinearIndependent ℝ (fun α : Fin 2 ↦ diagVectorField (Fin 2) (Y α) ![1, 2]) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_two] at ha
    have h0 := congrArg (tangentPiProj (I := 𝓘(ℝ, ℝ)) ![1, 2] 0) ha
    have h1 := congrArg (tangentPiProj (I := 𝓘(ℝ, ℝ)) ![1, 2] 1) ha
    simp only [map_add, map_smul, map_zero, tangentPiProj_diag, hY0, hY1,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
    norm_num at h0 h1
    have ha0 : a 0 = 0 := by linarith
    have ha1 : a 1 = 0 := by linarith
    intro i; fin_cases i; exacts [ha0, ha1]
  refine ⟨?_, ?_, h2, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    refine Fintype.linearIndependent_iff.mp h2 a (tangentPiProj_ext fun j ↦ ?_)
    rw [Fin.sum_univ_two] at ha ⊢
    have hj : vfCoord (I := 𝓘(ℝ, ℝ)) (a 0 • Y 0 + a 1 • Y 1) (![1, 2] j) = 0 :=
      congrArg (fun V : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t ↦ vfCoord (I := 𝓘(ℝ, ℝ)) V (![1, 2] j)) ha
    have hj' : a 0 * vfCoord (I := 𝓘(ℝ, ℝ)) (Y 0) (![1, 2] j) +
        a 1 * vfCoord (I := 𝓘(ℝ, ℝ)) (Y 1) (![1, 2] j) = 0 := hj
    simpa only [map_add, map_smul, map_zero, tangentPiProj_diag, smul_eq_mul] using hj'
  · intro q hlin
    have hrel : ∑ α : Fin 2, (![q 0, -1] α : ℝ) • diagVectorField (Fin 1) (Y α) q = 0 := by
      refine tangentPiProj_ext fun i ↦ ?_
      fin_cases i
      rw [Fin.sum_univ_two]
      simp only [Fin.zero_eta, map_add, map_smul, map_zero, tangentPiProj_diag, hY0, hY1,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      ring
    have h1 := Fintype.linearIndependent_iff.mp hlin ![q 0, -1] hrel 1
    norm_num at h1
  · have hd0 : MDifferentiable 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent (T% (Y 0)) := fun t ↦ by
      rw [mdifferentiableAt_vectorSpace_iff_differentiableAt]; exact differentiableAt_id
    have hd1 : MDifferentiable 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent (T% (Y 1)) := fun t ↦ by
      rw [mdifferentiableAt_vectorSpace_iff_differentiableAt]
      change DifferentiableAt ℝ (fun s : ℝ ↦ s ^ 2) t
      simpa only [sq, id_eq] using
        (differentiableAt_id (𝕜 := ℝ) (x := t)).fun_mul (differentiableAt_id (𝕜 := ℝ) (x := t))
    rw [mlieBracket_diagVectorField (fun i ↦ hd0 _) (fun i ↦ hd1 _)]
    funext i
    have hbr : mlieBracket 𝓘(ℝ, ℝ) (Y 0) (Y 1) = Y 1 := by
      rw [VectorField.mlieBracket_eq_lieBracket]
      funext t
      have hsq : (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ id s * id s := funext sq
      have h1 := (HasFDerivAt.fun_mul (hasFDerivAt_id (𝕜 := ℝ) t)
        (hasFDerivAt_id (𝕜 := ℝ) t)).fderiv
      have h2 := (hasFDerivAt_id (𝕜 := ℝ) t).fderiv
      change fderiv ℝ (fun s : ℝ ↦ s ^ 2) t t - fderiv ℝ (id : ℝ → ℝ) t (t ^ 2) = t ^ 2
      rw [hsq, h1, h2]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, id_eq, smul_eq_mul]
      ring
    exact congrFun hbr (![1, 2] i)

end Manifold
