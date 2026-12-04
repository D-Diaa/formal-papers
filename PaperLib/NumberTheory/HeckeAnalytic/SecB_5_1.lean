module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_1.CircleQuotient
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_1.LinearFlow
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_1.ModOneReturn

import PaperLib.Dynamics.Torus.KroneckerContinuous

/-!
# Torus Linear Flows, Congruence Modulo One, and Ergodic Preparations

This module assembles the foundational torus, congruence modulo one, return-time set, and
linear-flow infrastructure supporting Kronecker--Weyl equidistribution and recurrence on finite
products of the unit circle `UnitAddCircle = ℝ / ℤ`:

1. **Circle and torus identification (`CircleQuotient`)**: canonical identification of
   `UnitAddCircle` and `UnitAddTorus ι = (ℝ / ℤ)^ι` with the multiplicative unit circle
   `Circle ⊂ ℂˣ` and product `ι → Circle` via `Real.fourierChar : t ↦ exp (2πit)`, whose kernel is
   the discrete subgroup `AddSubgroup.zmultiples (1 : ℝ)`.
2. **Integer lattice, congruence modulo one, and return-time sets (`ModOneReturn`)**: the discrete
   integer lattice `UnitAddTorus.intLattice ι`, congruence membership `UnitAddTorus.MemModOne x U`
   characterizing `x ∈ U + ℤ^ι`, return-time sets `UnitAddTorus.modOneReturnSet γ I U`, and
   classification of continuous real one-parameter subgroups `ℝ →ₜ+ (ι → ℝ)` as linear rays.
3. **Smooth linear torus curves and translation flows (`LinearFlow`)**: smooth one-parameter
   subgroups `UnitAddTorus.linearCurve τ`, `C^n`/`C^ω` regularity and manifold derivatives, sharp
   injectivity characterizations (with dimension-1 sharpness counterexample), Kronecker density,
   induced left-translation flows `UnitAddTorus.linearFlow τ`, minimality, freeness, Haar
   invariance, continuous-time Weyl equidistribution, and unique ergodicity.
4. **Cross-module bridges and concrete witnesses**: identification of `linearCurve τ` with the
   composition of `torusMk` and `linearRayHom τ`, circle-product evaluation of `linearCurve`,
   return-time set formulas for `linearRayHom` and `linearFlow`, nonempty return-time existence for
   open sets under `ℚ`-linear independence, and concrete 2D/1D witnesses (`![1, √2]`, `![√2]`,
   `![1, 2]`).

## Main declarations

* `UnitAddTorus.linearCurve_eq_torusMk_linearRayHom`:
  `linearCurve τ t = torusMk (linearRayHom τ t)`.
* `UnitAddTorus.linearCurveHom_eq_torusMk_comp_linearRayHom`: factorization of `linearCurveHom τ`
  through `torusMkAddMonoidHom` and `linearRayHom`.
* `UnitAddTorus.equivPiCircle_linearCurve`: evaluation of `linearCurve τ t` under the
  multiplicative circle-product isomorphism `UnitAddTorus.equivPiCircle ι`.
* `UnitAddTorus.multiplicativeEquivPiCircle_linearCurve`: evaluation of `linearCurve τ t` in
  `ι → Circle` via `Real.fourierChar (t * τ i)`.
* `UnitAddTorus.modOneReturnSet_linearRayHom_eq_preimage_linearCurve`: return-time set of a linear
  ray as an intersection with the preimage under `linearCurve τ`.
* `UnitAddTorus.modOneReturnSet_linearRayHom_eq_preimage_linearFlow`: return-time set of a linear
  ray expressed via `linearFlow τ · 0`.
* `UnitAddTorus.modOneReturnSet_continuousAddMonoidHom_eq`: return-time set of an arbitrary
  continuous one-parameter subgroup `γ : ℝ →ₜ+ (ι → ℝ)` expressed via `linearCurve (γ 1)`.
* `UnitAddTorus.nonempty_modOneReturnSet_univ_of_isOpen`: under `LinearIndependent ℚ τ` on finite
  `ι`, every nonempty open subset `U ⊆ ι → ℝ` has a nonempty return-time set along
  `linearRayHom τ`.
* `UnitAddTorus.exists_mem_modOneReturnSet_Ioi_of_isOpen`: under `LinearIndependent ℚ τ` on finite
  `ι`, every nonempty open `U ⊆ ι → ℝ` is hit modulo one by `linearRayHom τ` at arbitrarily large
  positive times `t > T`.
* `UnitAddTorus.injective_linearCurve_one_sqrt_two`,
  `UnitAddTorus.denseRange_linearCurve_one_sqrt_two`,
  `UnitAddTorus.isMinimalSet_univ_linearFlow_one_sqrt_two`,
  `UnitAddTorus.existsUnique_invariant_probMeasure_linearFlow_one_sqrt_two`: concrete 2D positive
  non-vacuity witnesses at velocity `![1, √2]`.
* `UnitAddTorus.not_denseRange_linearCurve_one_two`,
  `UnitAddTorus.not_existsUnique_invariant_probMeasure_linearFlow_one_two`,
  `UnitAddTorus.denseRange_linearCurve_sqrt_two_fin_one`,
  `UnitAddTorus.not_injective_linearCurve_sqrt_two_fin_one`: sharpness counterexamples at
  resonant 2D velocity `![1, 2]` and 1D velocity `![√2]`.

## Source correspondence

Foundational preparations for torus linear flows, modulo-one return-time sets, Kronecker density,
continuous-time Weyl equidistribution, and unique ergodicity on `UnitAddTorus ι`.
-/

@[expose] public section

open MeasureTheory Set

namespace UnitAddTorus

/-! ### Cross-module bridges between `linearRayHom`, `linearCurve`, `linearFlow`, and `Circle` -/

section Bridges

variable {ι : Type*}

/-- The linear torus curve `UnitAddTorus.linearCurve τ` is the composition of `UnitAddTorus.torusMk`
with the continuous real one-parameter subgroup `UnitAddTorus.linearRayHom τ`. -/
theorem linearCurve_eq_torusMk_linearRayHom (τ : ι → ℝ) (t : ℝ) :
    linearCurve τ t = torusMk (linearRayHom τ t) :=
  rfl

/-- As additive homomorphisms, `linearCurveHom τ` factors as `torusMkAddMonoidHom ι` composed with
`linearRayHom τ`. -/
theorem linearCurveHom_eq_torusMk_comp_linearRayHom (τ : ι → ℝ) :
    (linearCurveHom τ).toAddMonoidHom =
      (torusMkAddMonoidHom ι).comp (linearRayHom τ).toAddMonoidHom :=
  rfl

/-- Under `UnitAddTorus.equivPiCircle ι`, the linear torus curve `linearCurve τ t` evaluates at
coordinate `i` to `Additive.ofMul (Real.fourierChar (t * τ i))`. -/
theorem equivPiCircle_linearCurve (τ : ι → ℝ) (t : ℝ) (i : ι) :
    equivPiCircle ι (linearCurve τ t) i = Additive.ofMul (Real.fourierChar (t * τ i)) := by
  rw [linearCurve_def, equivPiCircle_apply_torusMk, Pi.smul_apply, smul_eq_mul]

/-- Under `UnitAddTorus.multiplicativeEquivPiCircle ι`, the linear torus curve `linearCurve τ t`
evaluates at coordinate `i` to `Real.fourierChar (t * τ i) = exp (2πi t τ_i)`. -/
theorem multiplicativeEquivPiCircle_linearCurve (τ : ι → ℝ) (t : ℝ) (i : ι) :
    multiplicativeEquivPiCircle ι (Multiplicative.ofAdd (linearCurve τ t)) i =
      Real.fourierChar (t * τ i) := by
  rw [linearCurve_def, multiplicativeEquivPiCircle_apply_ofAdd_torusMk, Pi.smul_apply, smul_eq_mul]

/-- The modulo-one return-time set of the linear ray `linearRayHom τ` over `I` into `U` equals
`I ∩ (linearCurve τ)⁻¹(torusMk '' U)`. -/
theorem modOneReturnSet_linearRayHom_eq_preimage_linearCurve (τ : ι → ℝ) (I : Set ℝ)
    (U : Set (ι → ℝ)) :
    modOneReturnSet (linearRayHom τ) I U = I ∩ linearCurve τ ⁻¹' (torusMk '' U) :=
  modOneReturnSet_eq_inter_preimage (linearRayHom τ) I U

/-- The modulo-one return-time set of `linearRayHom τ` expressed via the induced translation flow
`linearFlow τ` starting at `0`. -/
theorem modOneReturnSet_linearRayHom_eq_preimage_linearFlow (τ : ι → ℝ) (I : Set ℝ)
    (U : Set (ι → ℝ)) :
    modOneReturnSet (linearRayHom τ) I U =
      I ∩ (fun t : ℝ ↦ linearFlow τ t 0) ⁻¹' (torusMk '' U) := by
  ext t
  simp [modOneReturnSet_linearRayHom_eq_preimage_linearCurve]

/-- For any continuous real one-parameter subgroup `γ : ℝ →ₜ+ (ι → ℝ)`, its modulo-one return-time
set over `I` into `U` coincides with `I ∩ (linearCurve (γ 1))⁻¹(torusMk '' U)`. -/
theorem modOneReturnSet_continuousAddMonoidHom_eq (γ : ℝ →ₜ+ (ι → ℝ)) (I : Set ℝ)
    (U : Set (ι → ℝ)) :
    modOneReturnSet γ I U = I ∩ linearCurve (γ 1) ⁻¹' (torusMk '' U) := by
  have hγ : (γ : ℝ → ι → ℝ) = linearRayHom (γ 1) := by
    funext t
    exact continuousAddMonoidHom_real_pi_eq_smul γ t
  conv_lhs => rw [hγ]
  exact modOneReturnSet_linearRayHom_eq_preimage_linearCurve (γ 1) I U

/-- If `τ : ι → ℝ` is `ℚ`-linearly independent over a finite index type `ι` and `U ⊆ ι → ℝ` is
open and nonempty, then the return-time set `modOneReturnSet (linearRayHom τ) univ U` is
nonempty. -/
theorem nonempty_modOneReturnSet_univ_of_isOpen [Finite ι] {τ : ι → ℝ}
    (hτ : LinearIndependent ℚ τ) {U : Set (ι → ℝ)} (hU_open : IsOpen U)
    (hU_nonempty : U.Nonempty) :
    (modOneReturnSet (linearRayHom τ) Set.univ U).Nonempty := by
  have hdense : DenseRange (linearCurve τ) := denseRange_linearCurve_of_linearIndependent hτ
  have hopen : IsOpen (torusMk '' U) := isOpen_torusMk_image hU_open
  have hne : (torusMk '' U).Nonempty := hU_nonempty.image torusMk
  obtain ⟨t, ht⟩ := hdense.exists_mem_open hopen hne
  exact ⟨t, Set.mem_univ t, ht⟩

/-- If `τ : ι → ℝ` is `ℚ`-linearly independent over a finite index type `ι` and `U ⊆ ι → ℝ` is
open and nonempty, then for every threshold `T : ℝ` there exists `t > T` in the return-time set
`modOneReturnSet (linearRayHom τ) (Ioi T) U`. -/
theorem exists_mem_modOneReturnSet_Ioi_of_isOpen [Finite ι] {τ : ι → ℝ}
    (hτ : LinearIndependent ℚ τ) {U : Set (ι → ℝ)} (hU_open : IsOpen U)
    (hU_nonempty : U.Nonempty) (T : ℝ) :
    ∃ t : ℝ, t ∈ modOneReturnSet (linearRayHom τ) (Set.Ioi T) U := by
  have hdense : DenseRange (fun r : Set.Ioi (0 : ℝ) ↦ torusMk ((r : ℝ) • τ)) :=
    denseRange_pos_smul_torusMk hτ
  let V : Set (UnitAddTorus ι) := (fun x ↦ linearCurve τ T + x) ⁻¹' (torusMk '' U)
  have hV_open : IsOpen V :=
    (isOpen_torusMk_image hU_open).preimage (continuous_const.add continuous_id)
  obtain ⟨u, hu⟩ := hU_nonempty
  have hV_nonempty : V.Nonempty := by
    refine ⟨torusMk u - linearCurve τ T, ?_⟩
    change linearCurve τ T + (torusMk u - linearCurve τ T) ∈ torusMk '' U
    rw [add_sub_cancel]
    exact ⟨u, hu, rfl⟩
  obtain ⟨⟨r, hr_pos⟩, hrV⟩ := hdense.exists_mem_open hV_open hV_nonempty
  have hr_gt : 0 < r := hr_pos
  refine ⟨T + r, ?_, ?_⟩
  · change T < T + r
    linarith
  · rw [memModOne_iff]
    have hsum : torusMk (linearRayHom τ (T + r)) = linearCurve τ T + torusMk (r • τ) := by
      rw [← linearCurve_eq_torusMk_linearRayHom, linearCurve_add]
      rfl
    rw [hsum]
    exact hrV

end Bridges

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive 2D injectivity witness: the linear torus curve with velocity `![1, √2]` is injective
on `ℝ → UnitAddTorus (Fin 2)`. -/
theorem injective_linearCurve_one_sqrt_two :
    Function.Injective (linearCurve (![1, √2] : Fin 2 → ℝ)) :=
  injective_linearCurve_of_linearIndependent linearIndependent_vecCons_one_sqrt_two

/-- Positive 2D density witness: the linear torus curve with velocity `![1, √2]` has dense range in
`UnitAddTorus (Fin 2)`. -/
theorem denseRange_linearCurve_one_sqrt_two :
    DenseRange (linearCurve (![1, √2] : Fin 2 → ℝ)) :=
  denseRange_linearCurve_of_linearIndependent linearIndependent_vecCons_one_sqrt_two

/-- Positive 2D minimality witness: `Set.univ` is a minimal invariant set for the linear torus flow
with velocity `![1, √2]` on `UnitAddTorus (Fin 2)`. -/
theorem isMinimalSet_univ_linearFlow_one_sqrt_two :
    Flow.IsMinimalSet (linearFlow (![1, √2] : Fin 2 → ℝ)) Set.univ :=
  (isMinimalSet_univ_linearFlow_iff (![1, √2] : Fin 2 → ℝ)).mpr
    linearIndependent_vecCons_one_sqrt_two

/-- Positive 2D unique-ergodicity witness: normalized Haar measure is the unique invariant Borel
probability measure for the linear torus flow with velocity `![1, √2]`. -/
theorem existsUnique_invariant_probMeasure_linearFlow_one_sqrt_two :
    ∃! μ : Measure (UnitAddTorus (Fin 2)),
      IsProbabilityMeasure μ ∧
        ∀ t : ℝ, MeasurePreserving (linearFlow (![1, √2] : Fin 2 → ℝ) t) μ μ :=
  (existsUnique_invariant_probMeasure_linearFlow_iff (![1, √2] : Fin 2 → ℝ)).mpr
    linearIndependent_vecCons_one_sqrt_two

/-- Sharpness witness in 2D: the resonant velocity `![1, 2]` fails to produce a dense linear torus
curve on `UnitAddTorus (Fin 2)`. -/
theorem not_denseRange_linearCurve_one_two :
    ¬ DenseRange (linearCurve (![1, 2] : Fin 2 → ℝ)) := by
  rw [denseRange_linearCurve_iff]
  exact not_linearIndependent_vecCons_one_two

/-- Sharpness witness in 2D: the resonant linear torus flow with velocity `![1, 2]` is not uniquely
ergodic on `UnitAddTorus (Fin 2)`. -/
theorem not_existsUnique_invariant_probMeasure_linearFlow_one_two :
    ¬ ∃! μ : Measure (UnitAddTorus (Fin 2)),
      IsProbabilityMeasure μ ∧
        ∀ t : ℝ, MeasurePreserving (linearFlow (![1, 2] : Fin 2 → ℝ) t) μ μ := by
  rw [existsUnique_invariant_probMeasure_linearFlow_iff]
  exact not_linearIndependent_vecCons_one_two

/-- Dimension-1 density witness: `![√2] : Fin 1 → ℝ` is `ℚ`-linearly independent, so its linear
curve has dense range in `UnitAddTorus (Fin 1)`. -/
theorem denseRange_linearCurve_sqrt_two_fin_one :
    DenseRange (linearCurve (![√2] : Fin 1 → ℝ)) := by
  refine denseRange_linearCurve_of_linearIndependent ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_one] at hg
  have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  have hg0 : (g 0 : ℝ) = 0 :=
    (mul_eq_zero.mp (by simpa [Rat.smul_def] using hg)).resolve_right hsqrt
  rw [Fin.eq_zero i]
  exact_mod_cast hg0

/-- Dimension-1 sharpness witness: even though `![√2] : Fin 1 → ℝ` is `ℚ`-linearly independent and
has dense linear curve on `UnitAddTorus (Fin 1)`, its linear curve is not injective. -/
theorem not_injective_linearCurve_sqrt_two_fin_one :
    ¬ Function.Injective (linearCurve (![√2] : Fin 1 → ℝ)) :=
  not_injective_linearCurve_fin_one (![√2] : Fin 1 → ℝ)

end Witnesses

end UnitAddTorus
