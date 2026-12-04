module

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import TauCeti.Analysis.Normed.Algebra.HochschildCohomology.Complex

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Spatial Bounded Hochschild Cohomology and the Helemskii--Chernoff Theorem

For a normed algebra `A` acting spatially on the algebra `H →L[𝕜] H` of bounded linear operators on
an inner product space `H` over `𝕜` (`ℝ` or `ℂ`), and in particular for any normed subalgebra,
non-unital normed subalgebra, or $C^*$-subalgebra `s` of `H →L[𝕜] H` containing all rank-one
operators `InnerProductSpace.rankOne 𝕜 u v` (for instance whenever `compactTwoSidedIdeal 𝕜 H ⊆ s`),
fixing a unit vector `ξ₀ : H` produces an explicit family of bounded linear contracting homotopies
on the bounded Hochschild cochain complex `ContinuousLinearMap.hochschildBimoduleCochainComplex`.

This module constructs the canonical spatial bimodule actions and contracting homotopy operators,
proves the cochain homotopy identity `δ^n ∘ s_n + s_{n+1} ∘ δ^{n+1} = id`, deduces the
Helemskii--Chernoff vanishing theorem `HH^n(s, H →L[𝕜] H) = 0` for all `n ≥ 1` together with
innerness in `H →L[𝕜] H` of all bounded derivations `s →L[𝕜] H →L[𝕜] H`, characterizes the spatial
commutant of rank-one and compact operators as `Set.range (algebraMap 𝕜 (H →L[𝕜] H))`, and
establishes degree-`0` sharpness via a canonical `𝕜`-linear isomorphism
`HH^0(s, H →L[𝕜] H) ≃ₗ[𝕜] 𝕜` whenever `Nontrivial H`.

## Main declarations

- `ContinuousLinearMap.spatialLeftAction`, `ContinuousLinearMap.spatialRightAction`,
  `ContinuousLinearMap.subalgebraSubtypeCLM`, `ContinuousLinearMap.subalgebraLeftAction`,
  `ContinuousLinearMap.subalgebraRightAction`: canonical spatial left and right bounded bimodule
  actions on `E →L[𝕜] E` and their associativity laws.
- `ContinuousLinearMap.rankOne_mem_compactTwoSidedIdeal`,
  `ContinuousLinearMap.rankOne_mem_of_compactTwoSidedIdeal_subset`,
  `ContinuousLinearMap.subalgebraRankOneCLM`, `ContinuousLinearMap.spatialEvalCompCLM`,
  `ContinuousLinearMap.spatialHomotopyOfCLM`, `ContinuousLinearMap.spatialHomotopy`,
  `ContinuousLinearMap.hochschildBimoduleCoboundary_spatialHomotopyOfCLM_add`,
  `ContinuousLinearMap.hochschildBimoduleCoboundary_spatialHomotopy_add`: compactness of rank-one
  operators, spatial contracting homotopies, and `δ^n (s_n φ) + s_{n+1} (δ^{n+1} φ) = φ`.
- `ContinuousLinearMap.mem_hochschildBimoduleCoboundaries_succ_of_rankOne_mem`,
  `ContinuousLinearMap.subsingleton_hochschildCohomology_of_rankOne_mem`,
  `ContinuousLinearMap.mem_hochschildCoboundaries_succ_of_compactIdeal_subset`,
  `ContinuousLinearMap.subsingleton_hochschildCohomology_of_compactIdeal_subset`,
  `ContinuousLinearMap.exists_inner_of_derivation_of_rankOne_mem`,
  `ContinuousLinearMap.exists_inner_of_derivation_of_compactIdeal_subset`: Helemskii--Chernoff
  spatial cohomology vanishing in degrees `n ≥ 1` and innerness of bounded derivations.
- `ContinuousLinearMap.forall_rankOne_mul_eq_iff_mem_range_algebraMap`,
  `ContinuousLinearMap.forall_compactIdeal_mul_eq_iff_mem_range_algebraMap`,
  `ContinuousLinearMap.hochschildCohomologyZeroEquivOfRankOneMem`,
  `ContinuousLinearMap.hochschildCohomologyZeroEquiv`,
  `ContinuousLinearMap.nontrivial_hochschildCohomology_zero_of_compactIdeal_subset`,
  `ContinuousLinearMap.exists_spatial_cohomology_witnesses_lp_nat_two`: scalar commutant
  characterization, degree-`0` isomorphism with `𝕜`, degree-`0` sharpness, and `ℓ²(ℕ, ℂ)` witness.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### Canonical Spatial Bimodule Actions on `E →L[𝕜] E` -/

section SpatialActions

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Canonical spatial left multiplication action `(a, T) ↦ ι a * T` on `E →L[𝕜] E` induced by a
bounded linear map `ι : A →L[𝕜] E →L[𝕜] E`. -/
noncomputable def spatialLeftAction (ι : A →L[𝕜] E →L[𝕜] E) :
    A →L[𝕜] (E →L[𝕜] E) →L[𝕜] E →L[𝕜] E :=
  (ContinuousLinearMap.mul 𝕜 (E →L[𝕜] E)).comp ι

/-- Definitional unfolding of `ContinuousLinearMap.spatialLeftAction`. -/
theorem spatialLeftAction_def (ι : A →L[𝕜] E →L[𝕜] E) :
    spatialLeftAction ι = (ContinuousLinearMap.mul 𝕜 (E →L[𝕜] E)).comp ι := (rfl)

@[simp, grind =]
theorem spatialLeftAction_apply (ι : A →L[𝕜] E →L[𝕜] E) (a : A) (T : E →L[𝕜] E) :
    spatialLeftAction ι a T = ι a * T := (rfl)

/-- Canonical spatial right multiplication action `(a, T) ↦ T * ι a` on `E →L[𝕜] E` induced by a
bounded linear map `ι : A →L[𝕜] E →L[𝕜] E`. -/
noncomputable def spatialRightAction (ι : A →L[𝕜] E →L[𝕜] E) :
    A →L[𝕜] (E →L[𝕜] E) →L[𝕜] E →L[𝕜] E :=
  (ContinuousLinearMap.mul 𝕜 (E →L[𝕜] E)).flip.comp ι

/-- Definitional unfolding of `ContinuousLinearMap.spatialRightAction`. -/
theorem spatialRightAction_def (ι : A →L[𝕜] E →L[𝕜] E) :
    spatialRightAction ι = (ContinuousLinearMap.mul 𝕜 (E →L[𝕜] E)).flip.comp ι := (rfl)

@[simp, grind =]
theorem spatialRightAction_apply (ι : A →L[𝕜] E →L[𝕜] E) (a : A) (T : E →L[𝕜] E) :
    spatialRightAction ι a T = T * ι a := (rfl)

/-- Left-module associativity of `spatialLeftAction` for a multiplicative bounded map `ι`. -/
theorem spatialLeftAction_mul [Mul A] {ι : A →L[𝕜] E →L[𝕜] E}
    (hι : ∀ a b : A, ι (a * b) = ι a * ι b) (a b : A) (T : E →L[𝕜] E) :
    spatialLeftAction ι (a * b) T = spatialLeftAction ι a (spatialLeftAction ι b T) := by
  rw [spatialLeftAction_apply, spatialLeftAction_apply, spatialLeftAction_apply, hι, mul_assoc]

/-- Right-module anti-associativity of `spatialRightAction` for a multiplicative bounded map `ι`. -/
theorem spatialRightAction_mul [Mul A] {ι : A →L[𝕜] E →L[𝕜] E}
    (hι : ∀ a b : A, ι (a * b) = ι a * ι b) (a b : A) (T : E →L[𝕜] E) :
    spatialRightAction ι (a * b) T = spatialRightAction ι b (spatialRightAction ι a T) := by
  rw [spatialRightAction_apply, spatialRightAction_apply, spatialRightAction_apply, hι, mul_assoc]

/-- Bimodule compatibility between `spatialLeftAction` and `spatialRightAction`. -/
theorem spatialLeftAction_spatialRightAction (ι : A →L[𝕜] E →L[𝕜] E)
    (a b : A) (T : E →L[𝕜] E) :
    spatialLeftAction ι a (spatialRightAction ι b T) =
      spatialRightAction ι b (spatialLeftAction ι a T) := by
  rw [spatialLeftAction_apply, spatialRightAction_apply, spatialRightAction_apply,
    spatialLeftAction_apply, mul_assoc]

end SpatialActions

section SubalgebraActions

variable (𝕜 : Type*) {E S : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SetLike S (E →L[𝕜] E)] [NonUnitalSubringClass S (E →L[𝕜] E)]
  [SMulMemClass S 𝕜 (E →L[𝕜] E)]

/-- Canonical norm-one bounded `𝕜`-linear inclusion `s →L[𝕜] E →L[𝕜] E` of any possibly non-unital
`𝕜`-subalgebra `s` of `E →L[𝕜] E`. -/
noncomputable def subalgebraSubtypeCLM (s : S) : s →L[𝕜] E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun a ↦ (one_mul ‖(a : E →L[𝕜] E)‖).symm.le)

/-- Definitional unfolding of `ContinuousLinearMap.subalgebraSubtypeCLM`. -/
theorem subalgebraSubtypeCLM_def (s : S) :
    subalgebraSubtypeCLM 𝕜 s =
      LinearMap.mkContinuous
        { toFun := Subtype.val
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 (fun a ↦ (one_mul ‖(a : E →L[𝕜] E)‖).symm.le) := (rfl)

@[simp, grind =]
theorem subalgebraSubtypeCLM_apply (s : S) (a : s) :
    subalgebraSubtypeCLM 𝕜 s a = (a : E →L[𝕜] E) := (rfl)

/-- Multiplicativity of `subalgebraSubtypeCLM`. -/
theorem subalgebraSubtypeCLM_mul (s : S) (a b : s) :
    subalgebraSubtypeCLM 𝕜 s (a * b) =
      subalgebraSubtypeCLM 𝕜 s a * subalgebraSubtypeCLM 𝕜 s b := (rfl)

/-- Canonical spatial left action `(a, T) ↦ (a : E →L[𝕜] E) * T` of a possibly non-unital
`𝕜`-subalgebra `s` of `E →L[𝕜] E` on `E →L[𝕜] E`. -/
noncomputable def subalgebraLeftAction (s : S) :
    s →L[𝕜] (E →L[𝕜] E) →L[𝕜] E →L[𝕜] E :=
  spatialLeftAction (subalgebraSubtypeCLM 𝕜 s)

/-- Definitional unfolding of `ContinuousLinearMap.subalgebraLeftAction`. -/
theorem subalgebraLeftAction_def (s : S) :
    subalgebraLeftAction 𝕜 s = spatialLeftAction (subalgebraSubtypeCLM 𝕜 s) := (rfl)

@[simp, grind =]
theorem subalgebraLeftAction_apply (s : S) (a : s) (T : E →L[𝕜] E) :
    subalgebraLeftAction 𝕜 s a T = (a : E →L[𝕜] E) * T := (rfl)

/-- Canonical spatial right action `(a, T) ↦ T * (a : E →L[𝕜] E)` of a possibly non-unital
`𝕜`-subalgebra `s` of `E →L[𝕜] E` on `E →L[𝕜] E`. -/
noncomputable def subalgebraRightAction (s : S) :
    s →L[𝕜] (E →L[𝕜] E) →L[𝕜] E →L[𝕜] E :=
  spatialRightAction (subalgebraSubtypeCLM 𝕜 s)

/-- Definitional unfolding of `ContinuousLinearMap.subalgebraRightAction`. -/
theorem subalgebraRightAction_def (s : S) :
    subalgebraRightAction 𝕜 s = spatialRightAction (subalgebraSubtypeCLM 𝕜 s) := (rfl)

@[simp, grind =]
theorem subalgebraRightAction_apply (s : S) (a : s) (T : E →L[𝕜] E) :
    subalgebraRightAction 𝕜 s a T = T * (a : E →L[𝕜] E) := (rfl)

/-- Left-module associativity of `subalgebraLeftAction`. -/
theorem subalgebraLeftAction_mul (s : S) (a b : s) (T : E →L[𝕜] E) :
    subalgebraLeftAction 𝕜 s (a * b) T =
      subalgebraLeftAction 𝕜 s a (subalgebraLeftAction 𝕜 s b T) :=
  spatialLeftAction_mul (subalgebraSubtypeCLM_mul 𝕜 s) a b T

/-- Right-module anti-associativity of `subalgebraRightAction`. -/
theorem subalgebraRightAction_mul (s : S) (a b : s) (T : E →L[𝕜] E) :
    subalgebraRightAction 𝕜 s (a * b) T =
      subalgebraRightAction 𝕜 s b (subalgebraRightAction 𝕜 s a T) :=
  spatialRightAction_mul (subalgebraSubtypeCLM_mul 𝕜 s) a b T

/-- Bimodule compatibility between `subalgebraLeftAction` and `subalgebraRightAction`. -/
theorem subalgebraLeftAction_subalgebraRightAction (s : S) (a b : s) (T : E →L[𝕜] E) :
    subalgebraLeftAction 𝕜 s a (subalgebraRightAction 𝕜 s b T) =
      subalgebraRightAction 𝕜 s b (subalgebraLeftAction 𝕜 s a T) :=
  spatialLeftAction_spatialRightAction (subalgebraSubtypeCLM 𝕜 s) a b T

end SubalgebraActions

/-! ### Rank-One Compactness and Spatial Contracting Homotopies -/

section UnitNorm

private lemma exists_unit_norm (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] [Nontrivial H] : ∃ ξ₀ : H, ‖ξ₀‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨((‖v‖ : 𝕜)⁻¹) • v, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hv_norm]

end UnitNorm

section RankOneCompact

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every rank-one operator `InnerProductSpace.rankOne 𝕜 u v` on an inner product space over `ℝ` or
`ℂ` has finite range and therefore belongs to `compactTwoSidedIdeal 𝕜 H`. -/
theorem rankOne_mem_compactTwoSidedIdeal (u v : H) :
    InnerProductSpace.rankOne 𝕜 u v ∈ compactTwoSidedIdeal 𝕜 H := by
  rw [mem_compactTwoSidedIdeal_iff]
  have hfactor : ((InnerProductSpace.rankOne 𝕜 u v : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      (toSpanSingleton 𝕜 u).toLinearMap ∘ₗ (innerSL 𝕜 v).toLinearMap := rfl
  have hfin : ((InnerProductSpace.rankOne 𝕜 u v : H →L[𝕜] H) : H →ₗ[𝕜] H).HasFiniteRange := by
    rw [hfactor]
    exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  exact hfin.isCompactOperator

/-- Any subset or subalgebra `s` containing `compactTwoSidedIdeal 𝕜 H` contains all rank-one
operators `InnerProductSpace.rankOne 𝕜 u v`. -/
theorem rankOne_mem_of_compactTwoSidedIdeal_subset {S : Type*} [SetLike S (H →L[𝕜] H)]
    {s : S} (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s) (u v : H) :
    InnerProductSpace.rankOne 𝕜 u v ∈ s :=
  hs (rankOne_mem_compactTwoSidedIdeal u v)

end RankOneCompact

section SpatialHomotopyDef

variable {𝕜 A H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Bounded linear contraction map `(A →L[𝕜] H →L[𝕜] H) →L[𝕜] H →L[𝕜] H` sending `g` to
`u ↦ g (ρ u) ξ₀` for a bounded linear map `ρ : H →L[𝕜] A` and vector `ξ₀ : H`. -/
noncomputable def spatialEvalCompCLM (ρ : H →L[𝕜] A) (ξ₀ : H) :
    (A →L[𝕜] H →L[𝕜] H) →L[𝕜] H →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (ContinuousLinearMap.apply 𝕜 H ξ₀).comp (g.comp ρ)
      map_add' := fun g₁ g₂ ↦ by ext u; simp
      map_smul' := fun c g ↦ by ext u; simp }
    (‖ρ‖ * ‖ξ₀‖)
    (fun g ↦ opNorm_le_bound _ (by positivity) fun u ↦ by
      calc ‖g (ρ u) ξ₀‖
          ≤ ‖g (ρ u)‖ * ‖ξ₀‖ := (g (ρ u)).le_opNorm ξ₀
        _ ≤ (‖g‖ * ‖ρ u‖) * ‖ξ₀‖ := by gcongr; exact g.le_opNorm (ρ u)
        _ ≤ (‖g‖ * (‖ρ‖ * ‖u‖)) * ‖ξ₀‖ := by gcongr; exact ρ.le_opNorm u
        _ = ‖ρ‖ * ‖ξ₀‖ * ‖g‖ * ‖u‖ := by ring)

@[simp, grind =]
theorem spatialEvalCompCLM_apply (ρ : H →L[𝕜] A) (ξ₀ : H)
    (g : A →L[𝕜] H →L[𝕜] H) (u : H) :
    spatialEvalCompCLM ρ ξ₀ g u = g (ρ u) ξ₀ := (rfl)

/-- Operator-norm bound `‖spatialEvalCompCLM ρ ξ₀‖ ≤ ‖ρ‖ * ‖ξ₀‖`. -/
theorem norm_spatialEvalCompCLM_le (ρ : H →L[𝕜] A) (ξ₀ : H) :
    ‖spatialEvalCompCLM ρ ξ₀‖ ≤ ‖ρ‖ * ‖ξ₀‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Spatial contracting homotopy operator `s_n : C^{n+1}(A, H →L[𝕜] H) →L[𝕜] C^n(A, H →L[𝕜] H)`
associated with a bounded linear insertion `ρ : H →L[𝕜] A` and vector `ξ₀ : H`, sending `φ` to
`(a₁, …, aₙ) ↦ u ↦ (-1)^(n+1) • φ(a₁, …, aₙ, ρ u) ξ₀`. -/
noncomputable def spatialHomotopyOfCLM (ρ : H →L[𝕜] A) (ξ₀ : H) (n : ℕ) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ A) (H →L[𝕜] H) →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ A) (H →L[𝕜] H) :=
  (-1 : ℤ) ^ (n + 1) •
    ((compContinuousMultilinearMapL 𝕜 (fun _ : Fin n ↦ A) (A →L[𝕜] H →L[𝕜] H) (H →L[𝕜] H)
      (spatialEvalCompCLM ρ ξ₀)).comp
      (continuousMultilinearCurryRightEquiv 𝕜 (fun _ : Fin (n + 1) ↦ A)
        (H →L[𝕜] H)).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `ContinuousLinearMap.spatialHomotopyOfCLM`. -/
theorem spatialHomotopyOfCLM_def (ρ : H →L[𝕜] A) (ξ₀ : H) (n : ℕ) :
    spatialHomotopyOfCLM ρ ξ₀ n =
      (-1 : ℤ) ^ (n + 1) •
        ((compContinuousMultilinearMapL 𝕜 (fun _ : Fin n ↦ A) (A →L[𝕜] H →L[𝕜] H) (H →L[𝕜] H)
          (spatialEvalCompCLM ρ ξ₀)).comp
          (continuousMultilinearCurryRightEquiv 𝕜 (fun _ : Fin (n + 1) ↦ A)
            (H →L[𝕜] H)).toContinuousLinearEquiv.toContinuousLinearMap) := (rfl)

@[simp, grind =]
theorem spatialHomotopyOfCLM_apply (ρ : H →L[𝕜] A) (ξ₀ : H) (n : ℕ)
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ A) (H →L[𝕜] H))
    (a : Fin n → A) (u : H) :
    spatialHomotopyOfCLM ρ ξ₀ n φ a u = (-1 : ℤ) ^ (n + 1) • φ (Fin.snoc a (ρ u)) ξ₀ := by
  simp only [spatialHomotopyOfCLM, smul_apply, coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    compContinuousMultilinearMapL_apply, compContinuousMultilinearMap_coe,
    spatialEvalCompCLM_apply, continuousMultilinearCurryRightEquiv_apply]

/-- Operator-norm bound `‖spatialHomotopyOfCLM ρ ξ₀ n‖ ≤ ‖ρ‖ * ‖ξ₀‖`. -/
theorem norm_spatialHomotopyOfCLM_le (ρ : H →L[𝕜] A) (ξ₀ : H) (n : ℕ) :
    ‖spatialHomotopyOfCLM ρ ξ₀ n‖ ≤ ‖ρ‖ * ‖ξ₀‖ := by
  rw [spatialHomotopyOfCLM]
  refine (norm_zsmul_le ((-1 : ℤ) ^ (n + 1)) _).trans ?_
  rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  simp only [coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, compContinuousMultilinearMapL_apply]
  calc ‖(spatialEvalCompCLM ρ ξ₀).compContinuousMultilinearMap
          (continuousMultilinearCurryRightEquiv 𝕜 (fun _ : Fin (n + 1) ↦ A) (H →L[𝕜] H) φ)‖
      ≤ ‖spatialEvalCompCLM ρ ξ₀‖ *
          ‖continuousMultilinearCurryRightEquiv 𝕜 (fun _ : Fin (n + 1) ↦ A) (H →L[𝕜] H) φ‖ :=
        norm_compContinuousMultilinearMap_le _ _
    _ ≤ (‖ρ‖ * ‖ξ₀‖) * ‖φ‖ := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        exact norm_spatialEvalCompCLM_le ρ ξ₀

end SpatialHomotopyDef

private lemma zsmul_homotopy_cancel {G : Type*} [AddCommGroup G] {s : ℤ} (hs : s * s = 1)
    (v₁ v₂ w₃ v₄ : G) :
    ((s • v₁ + s • v₂) + s • (s • w₃)) + (-s) • ((v₁ + (v₂ + s • w₃)) + (-s) • v₄) = v₄ := by
  have hs' : s = 1 ∨ s = -1 := sq_eq_one_iff.mp (by rw [sq, hs])
  rcases hs' with rfl | rfl <;> abel

section SpatialHomotopy

variable {𝕜 A H : Type*} [RCLike 𝕜]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Cochain contracting homotopy identity `δ^n (s_n φ) + s_{n+1} (δ^{n+1} φ) = φ` for a bounded
injective multiplicative map `ι : A →L[𝕜] H →L[𝕜] H`, unit vector `ξ₀ : H`, and bounded lift
`ρ : H →L[𝕜] A` of `u ↦ InnerProductSpace.rankOne 𝕜 u ξ₀`. -/
theorem hochschildBimoduleCoboundary_spatialHomotopyOfCLM_add
    {ι : A →L[𝕜] H →L[𝕜] H} (hι : ∀ a b : A, ι (a * b) = ι a * ι b)
    (hι_inj : Function.Injective ι) {ξ₀ : H} (hξ₀ : ‖ξ₀‖ = 1)
    {ρ : H →L[𝕜] A} (hρ : ∀ u : H, ι (ρ u) = InnerProductSpace.rankOne 𝕜 u ξ₀) (n : ℕ)
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ A) (H →L[𝕜] H)) :
    hochschildBimoduleCoboundary (spatialLeftAction ι) (spatialRightAction ι) n
        (spatialHomotopyOfCLM ρ ξ₀ n φ) +
      spatialHomotopyOfCLM ρ ξ₀ (n + 1)
        (hochschildBimoduleCoboundary (spatialLeftAction ι) (spatialRightAction ι) (n + 1) φ) =
      φ := by
  have hmul_ρ (b : A) (w : H) : b * ρ w = ρ (ι b w) := hι_inj <| by
    rw [hι, hρ, hρ, mul_def, InnerProductSpace.comp_rankOne]
  have hρ_apply (w : H) : ι (ρ w) ξ₀ = w := by
    rw [hρ, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hξ₀, RCLike.ofReal_one,
      one_pow, one_smul]
  ext a u
  change hochschildBimoduleCoboundary (spatialLeftAction ι) (spatialRightAction ι) n
      (spatialHomotopyOfCLM ρ ξ₀ n φ) a u +
    spatialHomotopyOfCLM ρ ξ₀ (n + 1)
      (hochschildBimoduleCoboundary (spatialLeftAction ι) (spatialRightAction ι) (n + 1) φ) a u =
    φ a u
  rw [spatialHomotopyOfCLM_apply,
    hochschildBimoduleCoboundary_apply_eq_add_sum_add,
    hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  simp only [add_apply, sum_apply, smul_apply, spatialLeftAction_apply, spatialRightAction_apply,
    mul_def, comp_apply, spatialHomotopyOfCLM_apply, map_zsmul, Fin.snoc_apply_zero,
    Fin.tail_snoc, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.init_snoc, hρ_apply]
  have hsum :
      (∑ k : Fin n, (-1 : ℤ) ^ ((k.castSucc : ℕ) + 1) •
          φ (Fin.contractNth k.castSucc.castSucc (· * ·) (Fin.snoc a (ρ u))) ξ₀) =
        ∑ k : Fin n, (-1 : ℤ) ^ ((k : ℕ) + 1) •
          φ (Fin.snoc (Fin.contractNth k.castSucc (· * ·) a) (ρ u)) ξ₀ := by
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Fin.val_castSucc, Fin.contractNth_castSucc_castSucc_snoc]
  have hlast :
      (-1 : ℤ) ^ ((Fin.last n : ℕ) + 1) •
          φ (Fin.contractNth (Fin.last n).castSucc (· * ·) (Fin.snoc a (ρ u))) ξ₀ =
        (-1 : ℤ) ^ (n + 1) • φ (Fin.snoc (Fin.init a) (ρ (ι (a (Fin.last n)) u))) ξ₀ := by
    rw [Fin.val_last, Fin.contractNth_castSucc_last_snoc, hmul_ρ]
  rw [hsum, hlast]
  set s : ℤ := (-1 : ℤ) ^ (n + 1)
  have hs2 : (-1 : ℤ) ^ (n + 2) = -s := by
    rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]; dsimp only [s]; ring
  have hs_sq : s * s = 1 := by dsimp only [s]; rw [← mul_pow]; norm_num
  have hsum_pull :
      (∑ k : Fin n, (-1 : ℤ) ^ ((k : ℕ) + 1) •
          (s • φ (Fin.snoc (Fin.contractNth k.castSucc (· * ·) a) (ρ u)) ξ₀)) =
        s • ∑ k : Fin n, (-1 : ℤ) ^ ((k : ℕ) + 1) •
          φ (Fin.snoc (Fin.contractNth k.castSucc (· * ·) a) (ρ u)) ξ₀ := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  rw [hs2, hsum_pull]
  exact zsmul_homotopy_cancel hs_sq _ _ _ _

/-- For an injective bounded multiplicative map `ι : A →L[𝕜] H →L[𝕜] H` admitting bounded linear
lifts of `u ↦ InnerProductSpace.rankOne 𝕜 u ξ`, every positive-degree bounded Hochschild cocycle
is a coboundary. -/
theorem mem_hochschildBimoduleCoboundaries_succ_of_clm
    {ι : A →L[𝕜] H →L[𝕜] H} (hι : ∀ a b : A, ι (a * b) = ι a * ι b)
    (hι_inj : Function.Injective ι)
    (hr : ∀ ξ : H, ∃ ρ : H →L[𝕜] A, ∀ u : H, ι (ρ u) = InnerProductSpace.rankOne 𝕜 u ξ)
    (n : ℕ) {φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ A) (H →L[𝕜] H)}
    (hφ : φ ∈ hochschildBimoduleCocycles (spatialLeftAction ι) (spatialRightAction ι) (n + 1)) :
    φ ∈ hochschildBimoduleCoboundaries (spatialLeftAction ι) (spatialRightAction ι) (n + 1) := by
  rw [mem_hochschildBimoduleCocycles_iff] at hφ
  rw [mem_hochschildBimoduleCoboundaries_succ_iff]
  rcases subsingleton_or_nontrivial H with _ | _
  · refine ⟨0, ?_⟩
    ext a u
    exact Subsingleton.elim _ _
  · obtain ⟨ξ₀, hξ₀⟩ := exists_unit_norm 𝕜 (H := H)
    obtain ⟨ρ, hρ⟩ := hr ξ₀
    refine ⟨spatialHomotopyOfCLM ρ ξ₀ n φ, ?_⟩
    have hhom :=
      hochschildBimoduleCoboundary_spatialHomotopyOfCLM_add hι hι_inj hξ₀ hρ n φ
    rwa [hφ, map_zero, add_zero] at hhom

/-- Positive-degree spatial bounded Hochschild cohomology vanishes for any injective bounded
multiplicative map `ι : A →L[𝕜] H →L[𝕜] H` admitting bounded linear rank-one lifts. -/
theorem subsingleton_hochschildCohomology_succ_of_clm
    {ι : A →L[𝕜] H →L[𝕜] H} (hι : ∀ a b : A, ι (a * b) = ι a * ι b)
    (hι_inj : Function.Injective ι)
    (hr : ∀ ξ : H, ∃ ρ : H →L[𝕜] A, ∀ u : H, ι (ρ u) = InnerProductSpace.rankOne 𝕜 u ξ)
    (n : ℕ) :
    Subsingleton (hochschildBimoduleCohomology (spatialLeftAction ι) (spatialRightAction ι)
      (spatialLeftAction_mul hι) (spatialRightAction_mul hι)
      (spatialLeftAction_spatialRightAction ι) (n + 1)) := by
  let L := spatialLeftAction ι
  let R := spatialRightAction ι
  have hL := spatialLeftAction_mul hι
  have hR := spatialRightAction_mul hι
  have hLR := spatialLeftAction_spatialRightAction ι
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨Tx, rfl⟩ := hochschildBimoduleCohomology.mk_surjective L R hL hR hLR (n + 1) x
  obtain ⟨Ty, rfl⟩ := hochschildBimoduleCohomology.mk_surjective L R hL hR hLR (n + 1) y
  have hx0 : hochschildBimoduleCohomology.mk L R hL hR hLR (n + 1) Tx = 0 :=
    (hochschildBimoduleCohomology.mk_eq_zero_iff L R hL hR hLR (n + 1) Tx).mpr
      (mem_hochschildBimoduleCoboundaries_succ_of_clm hι hι_inj hr n Tx.2)
  have hy0 : hochschildBimoduleCohomology.mk L R hL hR hLR (n + 1) Ty = 0 :=
    (hochschildBimoduleCohomology.mk_eq_zero_iff L R hL hR hLR (n + 1) Ty).mpr
      (mem_hochschildBimoduleCoboundaries_succ_of_clm hι hι_inj hr n Ty.2)
  exact hx0.trans hy0.symm

/-- Every bounded spatial derivation `D : A →L[𝕜] H →L[𝕜] H` on an algebra with bounded rank-one
lifts is inner in `H →L[𝕜] H`. -/
theorem exists_inner_of_derivation_of_clm
    {ι : A →L[𝕜] H →L[𝕜] H} (hι : ∀ a b : A, ι (a * b) = ι a * ι b)
    (hι_inj : Function.Injective ι)
    (hr : ∀ ξ : H, ∃ ρ : H →L[𝕜] A, ∀ u : H, ι (ρ u) = InnerProductSpace.rankOne 𝕜 u ξ)
    (D : A →L[𝕜] H →L[𝕜] H) (hD : ∀ a b : A, D (a * b) = ι a * D b + D a * ι b) :
    ∃ m : H →L[𝕜] H, ∀ a : A, D a = ι a * m - m * ι a := by
  have hsub := subsingleton_hochschildCohomology_succ_of_clm hι hι_inj hr 0
  exact (hochschildBimoduleCohomology.subsingleton_one_iff
    (spatialLeftAction ι) (spatialRightAction ι) (spatialLeftAction_mul hι)
    (spatialRightAction_mul hι) (spatialLeftAction_spatialRightAction ι)).mp hsub D
    (fun a b ↦ by
      rw [spatialLeftAction_apply, spatialRightAction_apply]
      exact hD a b)

end SpatialHomotopy

/-! ### Subalgebra Spatial Homotopy and the Helemskii--Chernoff Theorem -/

section SubalgebraHelemskii

variable {𝕜 H S : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [SetLike S (H →L[𝕜] H)] [NonUnitalSubringClass S (H →L[𝕜] H)]
  [SMulMemClass S 𝕜 (H →L[𝕜] H)] {s : S}

/-- Bounded `𝕜`-linear rank-one insertion `u ↦ ⟨InnerProductSpace.rankOne 𝕜 u ξ₀, hr u ξ₀⟩` into a
subalgebra `s` containing all rank-one operators. -/
noncomputable def subalgebraRankOneCLM
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (ξ₀ : H) : H →L[𝕜] s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨InnerProductSpace.rankOne 𝕜 u ξ₀, hr u ξ₀⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext <| by simp [map_add]
      map_smul' := fun c u ↦ Subtype.ext <| by simp [map_smul] }
    ‖ξ₀‖
    (fun u ↦ by
      change ‖InnerProductSpace.rankOne 𝕜 u ξ₀‖ ≤ ‖ξ₀‖ * ‖u‖
      rw [InnerProductSpace.norm_rankOne, mul_comm])

/-- Definitional unfolding of `ContinuousLinearMap.subalgebraRankOneCLM`. -/
theorem subalgebraRankOneCLM_def
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (ξ₀ : H) :
    subalgebraRankOneCLM hr ξ₀ =
      LinearMap.mkContinuous
        { toFun := fun u ↦ ⟨InnerProductSpace.rankOne 𝕜 u ξ₀, hr u ξ₀⟩
          map_add' := fun u₁ u₂ ↦ Subtype.ext <| by simp [map_add]
          map_smul' := fun c u ↦ Subtype.ext <| by simp [map_smul] }
        ‖ξ₀‖
        (fun u ↦ by
          change ‖InnerProductSpace.rankOne 𝕜 u ξ₀‖ ≤ ‖ξ₀‖ * ‖u‖
          rw [InnerProductSpace.norm_rankOne, mul_comm]) := (rfl)

@[simp, grind =]
theorem coe_subalgebraRankOneCLM_apply
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (ξ₀ u : H) :
    (subalgebraRankOneCLM hr ξ₀ u : H →L[𝕜] H) = InnerProductSpace.rankOne 𝕜 u ξ₀ := (rfl)

/-- Operator-norm bound `‖subalgebraRankOneCLM hr ξ₀‖ ≤ ‖ξ₀‖`. -/
theorem norm_subalgebraRankOneCLM_le
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (ξ₀ : H) :
    ‖subalgebraRankOneCLM hr ξ₀‖ ≤ ‖ξ₀‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg ξ₀) _

/-- Left multiplication in `s` intertwines `subalgebraRankOneCLM` with operator evaluation. -/
@[simp]
theorem mul_subalgebraRankOneCLM_apply
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (ξ₀ : H) (a : s) (u : H) :
    a * subalgebraRankOneCLM hr ξ₀ u = subalgebraRankOneCLM hr ξ₀ ((a : H →L[𝕜] H) u) :=
  Subtype.ext <| InnerProductSpace.comp_rankOne u ξ₀ (a : H →L[𝕜] H)

/-- Spatial contracting homotopy operator `s_n : C^{n+1}(s, H →L[𝕜] H) →L[𝕜] C^n(s, H →L[𝕜] H)`
for a subalgebra `s` of `H →L[𝕜] H` containing all rank-one operators. -/
noncomputable def spatialHomotopy
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (ξ₀ : H) (n : ℕ) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ s) (H →L[𝕜] H) →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ s) (H →L[𝕜] H) :=
  spatialHomotopyOfCLM (subalgebraRankOneCLM hr ξ₀) ξ₀ n

/-- Definitional unfolding of `ContinuousLinearMap.spatialHomotopy`. -/
theorem spatialHomotopy_def
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (ξ₀ : H) (n : ℕ) :
    spatialHomotopy hr ξ₀ n = spatialHomotopyOfCLM (subalgebraRankOneCLM hr ξ₀) ξ₀ n := (rfl)

@[simp, grind =]
theorem spatialHomotopy_apply
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (ξ₀ : H) (n : ℕ)
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ s) (H →L[𝕜] H))
    (a : Fin n → s) (u : H) :
    spatialHomotopy hr ξ₀ n φ a u =
      (-1 : ℤ) ^ (n + 1) • φ (Fin.snoc a (subalgebraRankOneCLM hr ξ₀ u)) ξ₀ :=
  spatialHomotopyOfCLM_apply (subalgebraRankOneCLM hr ξ₀) ξ₀ n φ a u

/-- Operator-norm bound `‖spatialHomotopy hr ξ₀ n‖ ≤ ‖ξ₀‖ ^ 2`. -/
theorem norm_spatialHomotopy_le
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (ξ₀ : H) (n : ℕ) :
    ‖spatialHomotopy hr ξ₀ n‖ ≤ ‖ξ₀‖ ^ 2 := by
  calc ‖spatialHomotopy hr ξ₀ n‖
      ≤ ‖subalgebraRankOneCLM hr ξ₀‖ * ‖ξ₀‖ :=
        norm_spatialHomotopyOfCLM_le (subalgebraRankOneCLM hr ξ₀) ξ₀ n
    _ ≤ ‖ξ₀‖ * ‖ξ₀‖ := by gcongr; exact norm_subalgebraRankOneCLM_le hr ξ₀
    _ = ‖ξ₀‖ ^ 2 := (sq ‖ξ₀‖).symm

/-- Cochain contracting homotopy identity `δ^n (s_n φ) + s_{n+1} (δ^{n+1} φ) = φ` for a subalgebra
`s` containing all rank-one operators and any unit vector `ξ₀ : H`. -/
theorem hochschildBimoduleCoboundary_spatialHomotopy_add
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) {ξ₀ : H} (hξ₀ : ‖ξ₀‖ = 1) (n : ℕ)
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ s) (H →L[𝕜] H)) :
    hochschildBimoduleCoboundary (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s) n
        (spatialHomotopy hr ξ₀ n φ) +
      spatialHomotopy hr ξ₀ (n + 1)
        (hochschildBimoduleCoboundary (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s)
          (n + 1) φ) = φ := by
  exact hochschildBimoduleCoboundary_spatialHomotopyOfCLM_add (subalgebraSubtypeCLM_mul 𝕜 s)
    Subtype.val_injective hξ₀ (ρ := subalgebraRankOneCLM hr ξ₀)
    (fun u ↦ (subalgebraSubtypeCLM_apply 𝕜 s _).trans (coe_subalgebraRankOneCLM_apply hr ξ₀ u))
    n φ

/-- **Helemskii--Chernoff Theorem (cocycle-coboundary form)**: for any subalgebra `s` of
`H →L[𝕜] H` containing all rank-one operators, every bounded `(n + 1)`-cocycle with coefficients in
`H →L[𝕜] H` is a bounded `(n + 1)`-coboundary. -/
theorem mem_hochschildBimoduleCoboundaries_succ_of_rankOne_mem
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (n : ℕ)
    {φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ s) (H →L[𝕜] H)}
    (hφ : φ ∈ hochschildBimoduleCocycles (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (n + 1)) :
    φ ∈ hochschildBimoduleCoboundaries (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (n + 1) := by
  exact mem_hochschildBimoduleCoboundaries_succ_of_clm (subalgebraSubtypeCLM_mul 𝕜 s)
    Subtype.val_injective
    (fun ξ ↦ ⟨subalgebraRankOneCLM hr ξ, coe_subalgebraRankOneCLM_apply hr ξ⟩) n hφ

/-- Equality of bounded cocycles and bounded coboundaries in every positive degree `n + 1` when `s`
contains all rank-one operators. -/
theorem hochschildBimoduleCocycles_succ_eq_of_rankOne_mem
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (n : ℕ) :
    hochschildBimoduleCocycles (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s) (n + 1) =
      hochschildBimoduleCoboundaries (subalgebraLeftAction 𝕜 s)
        (subalgebraRightAction 𝕜 s) (n + 1) :=
  le_antisymm (fun _ hφ ↦ mem_hochschildBimoduleCoboundaries_succ_of_rankOne_mem hr n hφ)
    (hochschildBimoduleCoboundaries_le_cocycles (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) (n + 1))

/-- **Helemskii--Chernoff Theorem**: for any subalgebra `s` of `H →L[𝕜] H` containing all rank-one
operators, the spatial bounded Hochschild cohomology `HH^{n+1}(s, H →L[𝕜] H)` vanishes for all
`n : ℕ`. -/
theorem subsingleton_hochschildCohomology_succ_of_rankOne_mem
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (n : ℕ) :
    Subsingleton (hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) (n + 1)) := by
  exact subsingleton_hochschildCohomology_succ_of_clm (subalgebraSubtypeCLM_mul 𝕜 s)
    Subtype.val_injective
    (fun ξ ↦ ⟨subalgebraRankOneCLM hr ξ, coe_subalgebraRankOneCLM_apply hr ξ⟩) n

/-- **Helemskii--Chernoff Theorem (`n ≥ 1` form)**: for any subalgebra `s` of `H →L[𝕜] H`
containing all rank-one operators and every `n ≥ 1`, `HH^n(s, H →L[𝕜] H)` is subsingleton. -/
theorem subsingleton_hochschildCohomology_of_rankOne_mem
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact subsingleton_hochschildCohomology_succ_of_rankOne_mem hr m

/-- Whenever `s` contains `compactTwoSidedIdeal 𝕜 H`, every bounded `(n + 1)`-cocycle of `s` with
coefficients in `H →L[𝕜] H` is a bounded `(n + 1)`-coboundary. -/
theorem mem_hochschildCoboundaries_succ_of_compactIdeal_subset
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s) (n : ℕ)
    {φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ s) (H →L[𝕜] H)}
    (hφ : φ ∈ hochschildBimoduleCocycles (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (n + 1)) :
    φ ∈ hochschildBimoduleCoboundaries (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (n + 1) :=
  mem_hochschildBimoduleCoboundaries_succ_of_rankOne_mem
    (rankOne_mem_of_compactTwoSidedIdeal_subset hs) n hφ

/-- Whenever `s` contains `compactTwoSidedIdeal 𝕜 H`, bounded cocycles equal bounded coboundaries
in every positive degree `n + 1`. -/
theorem hochschildCocycles_succ_eq_of_compactIdeal_subset
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s) (n : ℕ) :
    hochschildBimoduleCocycles (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s) (n + 1) =
      hochschildBimoduleCoboundaries (subalgebraLeftAction 𝕜 s)
        (subalgebraRightAction 𝕜 s) (n + 1) :=
  hochschildBimoduleCocycles_succ_eq_of_rankOne_mem
    (rankOne_mem_of_compactTwoSidedIdeal_subset hs) n

/-- **Helemskii--Chernoff Theorem (compact-ideal containment form)**: whenever `s` contains
`compactTwoSidedIdeal 𝕜 H`, `HH^{n+1}(s, H →L[𝕜] H)` vanishes for all `n : ℕ`. -/
theorem subsingleton_hochschildCohomology_succ_of_compactIdeal_subset
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s) (n : ℕ) :
    Subsingleton (hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) (n + 1)) :=
  subsingleton_hochschildCohomology_succ_of_rankOne_mem
    (rankOne_mem_of_compactTwoSidedIdeal_subset hs) n

/-- **Helemskii--Chernoff Theorem (`n ≥ 1`, compact-ideal containment form)**: whenever `s`
contains `compactTwoSidedIdeal 𝕜 H`, `HH^n(s, H →L[𝕜] H)` vanishes for every `n ≥ 1`. -/
theorem subsingleton_hochschildCohomology_of_compactIdeal_subset
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s) {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) n) :=
  subsingleton_hochschildCohomology_of_rankOne_mem
    (rankOne_mem_of_compactTwoSidedIdeal_subset hs) hn

/-- **Chernoff--Helemskii Inner Derivation Corollary**: if `s` contains all rank-one operators,
every bounded derivation `D : s →L[𝕜] H →L[𝕜] H` is inner in `H →L[𝕜] H`. -/
theorem exists_inner_of_derivation_of_rankOne_mem
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s)
    (D : s →L[𝕜] H →L[𝕜] H)
    (hD : ∀ a b : s, D (a * b) = (a : H →L[𝕜] H) * D b + D a * (b : H →L[𝕜] H)) :
    ∃ m : H →L[𝕜] H, ∀ a : s, D a = (a : H →L[𝕜] H) * m - m * (a : H →L[𝕜] H) := by
  exact exists_inner_of_derivation_of_clm (subalgebraSubtypeCLM_mul 𝕜 s) Subtype.val_injective
    (fun ξ ↦ ⟨subalgebraRankOneCLM hr ξ, coe_subalgebraRankOneCLM_apply hr ξ⟩) D hD

/-- **Chernoff--Helemskii Inner Derivation Corollary (compact-ideal containment form)**: if `s`
contains `compactTwoSidedIdeal 𝕜 H`, every bounded derivation `D : s →L[𝕜] H →L[𝕜] H` is inner in
`H →L[𝕜] H`. -/
theorem exists_inner_of_derivation_of_compactIdeal_subset
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s)
    (D : s →L[𝕜] H →L[𝕜] H)
    (hD : ∀ a b : s, D (a * b) = (a : H →L[𝕜] H) * D b + D a * (b : H →L[𝕜] H)) :
    ∃ m : H →L[𝕜] H, ∀ a : s, D a = (a : H →L[𝕜] H) * m - m * (a : H →L[𝕜] H) :=
  exists_inner_of_derivation_of_rankOne_mem (rankOne_mem_of_compactTwoSidedIdeal_subset hs) D hD

end SubalgebraHelemskii

/-! ### Scalar Commutant Theorem and Degree-`0` Sharpness -/

section ScalarCommutant

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Scalar Commutant of Rank-One Operators**: a bounded operator `m : H →L[𝕜] H` commutes with
every rank-one operator `InnerProductSpace.rankOne 𝕜 u v` if and only if `m` is a scalar multiple
of the identity operator (`m ∈ Set.range (algebraMap 𝕜 (H →L[𝕜] H))`). -/
theorem forall_rankOne_mul_eq_iff_mem_range_algebraMap {m : H →L[𝕜] H} :
    (∀ u v : H,
      InnerProductSpace.rankOne 𝕜 u v * m = m * InnerProductSpace.rankOne 𝕜 u v) ↔
      m ∈ Set.range (algebraMap 𝕜 (H →L[𝕜] H)) := by
  refine ⟨fun hm ↦ ?_, ?_⟩
  · rcases subsingleton_or_nontrivial H with _ | _
    · exact ⟨0, Subsingleton.elim _ _⟩
    · obtain ⟨ξ₀, hξ₀⟩ := exists_unit_norm 𝕜 (H := H)
      have hinner : inner 𝕜 ξ₀ ξ₀ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hξ₀, RCLike.ofReal_one, one_pow]
      refine ⟨inner 𝕜 ξ₀ (m ξ₀), ?_⟩
      ext w
      have hw := DFunLike.congr_fun (hm w ξ₀) ξ₀
      simpa only [mul_def, comp_apply, InnerProductSpace.rankOne_apply, hinner, one_smul,
        algebraMap_apply] using hw
  · rintro ⟨c, rfl⟩ u v
    exact (Algebra.commutes c (InnerProductSpace.rankOne 𝕜 u v)).symm

/-- **Scalar Commutant of Compact Operators**: a bounded operator `m : H →L[𝕜] H` commutes with
every compact operator `k ∈ compactTwoSidedIdeal 𝕜 H` if and only if `m` lies in
`Set.range (algebraMap 𝕜 (H →L[𝕜] H))`. -/
theorem forall_compactIdeal_mul_eq_iff_mem_range_algebraMap {m : H →L[𝕜] H} :
    (∀ k ∈ compactTwoSidedIdeal 𝕜 H, k * m = m * k) ↔
      m ∈ Set.range (algebraMap 𝕜 (H →L[𝕜] H)) := by
  refine ⟨fun hm ↦ forall_rankOne_mul_eq_iff_mem_range_algebraMap.mp fun u v ↦
    hm _ (rankOne_mem_compactTwoSidedIdeal u v), ?_⟩
  rintro ⟨c, rfl⟩ k _
  exact (Algebra.commutes c k).symm

/-- For any set `s : Set (H →L[𝕜] H)` containing all rank-one operators, the commutant of `s` in
`H →L[𝕜] H` equals `Set.range (algebraMap 𝕜 (H →L[𝕜] H))`. -/
theorem forall_mem_mul_eq_iff_mem_range_algebraMap_of_rankOne_mem
    {s : Set (H →L[𝕜] H)} (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s)
    {m : H →L[𝕜] H} :
    (∀ a ∈ s, a * m = m * a) ↔ m ∈ Set.range (algebraMap 𝕜 (H →L[𝕜] H)) := by
  refine ⟨fun hm ↦ forall_rankOne_mul_eq_iff_mem_range_algebraMap.mp fun u v ↦
    hm _ (hr u v), ?_⟩
  rintro ⟨c, rfl⟩ a _
  exact (Algebra.commutes c a).symm

/-- For any set `s : Set (H →L[𝕜] H)` containing `compactTwoSidedIdeal 𝕜 H`, the commutant of `s`
in `H →L[𝕜] H` equals `Set.range (algebraMap 𝕜 (H →L[𝕜] H))`. -/
theorem forall_mem_mul_eq_iff_mem_range_algebraMap_of_compactIdeal
    {s : Set (H →L[𝕜] H)} (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s)
    {m : H →L[𝕜] H} :
    (∀ a ∈ s, a * m = m * a) ↔ m ∈ Set.range (algebraMap 𝕜 (H →L[𝕜] H)) :=
  forall_mem_mul_eq_iff_mem_range_algebraMap_of_rankOne_mem
    (fun u v ↦ hs (rankOne_mem_compactTwoSidedIdeal u v))

end ScalarCommutant

section DegreeZeroSharpness

variable {𝕜 H S : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [SetLike S (H →L[𝕜] H)] [NonUnitalSubringClass S (H →L[𝕜] H)]
  [SMulMemClass S 𝕜 (H →L[𝕜] H)] {s : S}

private lemma mem_ker_flip_subalgebraActions_iff
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) {m : H →L[𝕜] H} :
    m ∈ (subalgebraLeftAction 𝕜 s - subalgebraRightAction 𝕜 s).flip.ker ↔
      m ∈ Set.range (algebraMap 𝕜 (H →L[𝕜] H)) := by
  rw [← forall_mem_mul_eq_iff_mem_range_algebraMap_of_rankOne_mem (s := (s : Set (H →L[𝕜] H))) hr]
  simp only [LinearMap.mem_ker, coe_coe, flip_apply, sub_apply, subalgebraLeftAction_apply,
    subalgebraRightAction_apply, ContinuousLinearMap.ext_iff, zero_apply, sub_eq_zero,
    Subtype.forall, SetLike.mem_coe]

private noncomputable def kerFlipSubalgebraEquiv [Nontrivial H]
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) :
    (subalgebraLeftAction 𝕜 s - subalgebraRightAction 𝕜 s).flip.ker ≃ₗ[𝕜] 𝕜 := by
  let ξ₀ : H := (exists_unit_norm 𝕜 (H := H)).choose
  have hξ₀ : ‖ξ₀‖ = 1 := (exists_unit_norm 𝕜 (H := H)).choose_spec
  have hinner : inner 𝕜 ξ₀ ξ₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ₀, RCLike.ofReal_one, one_pow]
  refine
    { toFun := fun m ↦ inner 𝕜 ξ₀ (m.1 ξ₀)
      map_add' := fun m₁ m₂ ↦ by simp [inner_add_right]
      map_smul' := fun c m ↦ by simp [inner_smul_right]
      invFun := fun c ↦
        ⟨algebraMap 𝕜 (H →L[𝕜] H) c, (mem_ker_flip_subalgebraActions_iff hr).mpr ⟨c, rfl⟩⟩
      left_inv := fun m ↦ by
        obtain ⟨c, hc⟩ := (mem_ker_flip_subalgebraActions_iff hr).mp m.2
        apply Subtype.ext
        dsimp only
        rw [← hc, algebraMap_apply, inner_smul_right, hinner, mul_one]
      right_inv := fun c ↦ by
        dsimp only
        rw [algebraMap_apply, inner_smul_right, hinner, mul_one] }

/-- **Degree-`0` Spatial Cohomology Isomorphism**: when `Nontrivial H` and `s` contains all
rank-one operators, `HH^0(s, H →L[𝕜] H)` is canonically `𝕜`-linearly isomorphic to `𝕜`. -/
noncomputable def hochschildCohomologyZeroEquivOfRankOneMem [Nontrivial H]
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) :
    hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s)
      (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) 0 ≃ₗ[𝕜] 𝕜 :=
  (hochschildBimoduleCohomology.zeroEquiv (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s)
    (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
    (subalgebraLeftAction_subalgebraRightAction 𝕜 s)).trans (kerFlipSubalgebraEquiv hr)

@[simp]
theorem algebraMap_hochschildCohomologyZeroEquivOfRankOneMem [Nontrivial H]
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s)
    (z : hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s)
      (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) 0) :
    algebraMap 𝕜 (H →L[𝕜] H) (hochschildCohomologyZeroEquivOfRankOneMem hr z) =
      (hochschildBimoduleCohomology.zeroEquiv (subalgebraLeftAction 𝕜 s)
        (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
        (subalgebraLeftAction_subalgebraRightAction 𝕜 s) z : H →L[𝕜] H) := by
  set m := hochschildBimoduleCohomology.zeroEquiv (subalgebraLeftAction 𝕜 s)
    (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
    (subalgebraLeftAction_subalgebraRightAction 𝕜 s) z
  change (((kerFlipSubalgebraEquiv hr).symm (kerFlipSubalgebraEquiv hr m) :
    (subalgebraLeftAction 𝕜 s - subalgebraRightAction 𝕜 s).flip.ker) : H →L[𝕜] H) = m
  rw [LinearEquiv.symm_apply_apply]

/-- Every scalar multiple of the identity operator defines a spatial bounded `0`-cocycle. -/
theorem constOfIsEmpty_algebraMap_mem_cocycles (s : S) (c : 𝕜) :
    ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 ↦ s) (algebraMap 𝕜 (H →L[𝕜] H) c) ∈
      hochschildBimoduleCocycles (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s) 0 := by
  rw [mem_hochschildBimoduleCocycles_iff, hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff]
  exact fun a ↦ (Algebra.commutes c (a : H →L[𝕜] H)).symm

@[simp]
theorem hochschildCohomologyZeroEquivOfRankOneMem_symm_apply [Nontrivial H]
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) (c : 𝕜) :
    (hochschildCohomologyZeroEquivOfRankOneMem hr).symm c =
      hochschildBimoduleCohomology.mk (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s)
        (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
        (subalgebraLeftAction_subalgebraRightAction 𝕜 s) 0
        ⟨ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 ↦ s)
          (algebraMap 𝕜 (H →L[𝕜] H) c), constOfIsEmpty_algebraMap_mem_cocycles s c⟩ := by
  apply (hochschildCohomologyZeroEquivOfRankOneMem hr).injective
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hinj : Function.Injective (algebraMap 𝕜 (H →L[𝕜] H)) := fun c₁ c₂ hc ↦
    sub_eq_zero.mp <| (smul_eq_zero.mp (by
      rw [sub_smul, sub_eq_zero]
      simpa only [algebraMap_apply] using DFunLike.congr_fun hc v)).resolve_right hv
  apply hinj
  rw [algebraMap_hochschildCohomologyZeroEquivOfRankOneMem,
    hochschildBimoduleCohomology.zeroEquiv_mk]; rfl

/-- **Degree-`0` Spatial Cohomology Isomorphism (compact-ideal containment form)**: when
`Nontrivial H` and `compactTwoSidedIdeal 𝕜 H ⊆ s`, `HH^0(s, H →L[𝕜] H)` is canonically `𝕜`-linearly
isomorphic to `𝕜`. -/
noncomputable def hochschildCohomologyZeroEquiv [Nontrivial H]
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s) :
    hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s)
      (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) 0 ≃ₗ[𝕜] 𝕜 :=
  hochschildCohomologyZeroEquivOfRankOneMem (rankOne_mem_of_compactTwoSidedIdeal_subset hs)

/-- Definitional unfolding of `ContinuousLinearMap.hochschildCohomologyZeroEquiv`. -/
theorem hochschildCohomologyZeroEquiv_def [Nontrivial H]
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s) :
    hochschildCohomologyZeroEquiv hs =
      hochschildCohomologyZeroEquivOfRankOneMem (rankOne_mem_of_compactTwoSidedIdeal_subset hs) :=
  (rfl)

@[simp]
theorem algebraMap_hochschildCohomologyZeroEquiv [Nontrivial H]
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s)
    (z : hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s)
      (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) 0) :
    algebraMap 𝕜 (H →L[𝕜] H) (hochschildCohomologyZeroEquiv hs z) =
      (hochschildBimoduleCohomology.zeroEquiv (subalgebraLeftAction 𝕜 s)
        (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
        (subalgebraLeftAction_subalgebraRightAction 𝕜 s) z : H →L[𝕜] H) :=
  algebraMap_hochschildCohomologyZeroEquivOfRankOneMem
    (rankOne_mem_of_compactTwoSidedIdeal_subset hs) z

@[simp]
theorem hochschildCohomologyZeroEquiv_symm_apply [Nontrivial H]
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s) (c : 𝕜) :
    (hochschildCohomologyZeroEquiv hs).symm c =
      hochschildBimoduleCohomology.mk (subalgebraLeftAction 𝕜 s) (subalgebraRightAction 𝕜 s)
        (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
        (subalgebraLeftAction_subalgebraRightAction 𝕜 s) 0
        ⟨ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 ↦ s)
          (algebraMap 𝕜 (H →L[𝕜] H) c), constOfIsEmpty_algebraMap_mem_cocycles s c⟩ :=
  hochschildCohomologyZeroEquivOfRankOneMem_symm_apply
    (rankOne_mem_of_compactTwoSidedIdeal_subset hs) c

/-- **Degree-`0` Sharpness**: when `Nontrivial H` and `s` contains all rank-one operators,
`HH^0(s, H →L[𝕜] H)` is nontrivial, proving that `1 ≤ n` in Helemskii's vanishing theorem cannot be
relaxed to `n = 0`. -/
theorem nontrivial_hochschildCohomology_zero_of_rankOne_mem [Nontrivial H]
    (hr : ∀ u v : H, InnerProductSpace.rankOne 𝕜 u v ∈ s) :
    Nontrivial (hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) 0) :=
  (hochschildCohomologyZeroEquivOfRankOneMem hr).symm.injective.nontrivial

/-- **Degree-`0` Sharpness (compact-ideal containment form)**: when `Nontrivial H` and
`compactTwoSidedIdeal 𝕜 H ⊆ s`, `HH^0(s, H →L[𝕜] H)` is nontrivial. -/
theorem nontrivial_hochschildCohomology_zero_of_compactIdeal_subset [Nontrivial H]
    (hs : (compactTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) ⊆ s) :
    Nontrivial (hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) 0) :=
  (hochschildCohomologyZeroEquiv hs).symm.injective.nontrivial

/-- **Nontriviality Sharpness**: when `Subsingleton H`, `HH^n(s, H →L[𝕜] H)` is subsingleton in
every degree `n : ℕ` (including `n = 0`), showing `[Nontrivial H]` in
`hochschildCohomologyZeroEquiv` cannot be omitted. -/
theorem subsingleton_hochschildCohomology_of_subsingleton [Subsingleton H] (s : S) (n : ℕ) :
    Subsingleton (hochschildBimoduleCohomology (subalgebraLeftAction 𝕜 s)
      (subalgebraRightAction 𝕜 s) (subalgebraLeftAction_mul 𝕜 s) (subalgebraRightAction_mul 𝕜 s)
      (subalgebraLeftAction_subalgebraRightAction 𝕜 s) n) := by
  let L := subalgebraLeftAction 𝕜 s
  let R := subalgebraRightAction 𝕜 s
  have hL := subalgebraLeftAction_mul 𝕜 s
  have hR := subalgebraRightAction_mul 𝕜 s
  have hLR := subalgebraLeftAction_subalgebraRightAction 𝕜 s
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨Tx, rfl⟩ := hochschildBimoduleCohomology.mk_surjective L R hL hR hLR n x
  obtain ⟨Ty, rfl⟩ := hochschildBimoduleCohomology.mk_surjective L R hL hR hLR n y
  congr 1
  apply Subtype.ext
  ext a u
  exact Subsingleton.elim _ _

end DegreeZeroSharpness

/-! ### Concrete Infinite-Dimensional Witness on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section Witness

/-- Concrete infinite-dimensional Hilbert-space witness on `H = lp (fun _ : ℕ ↦ ℂ) 2`: the proper
non-unital $C^*$-subalgebra `S = (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra` is neither
`⊥` nor `⊤`, contains `compactTwoSidedIdeal ℂ H`, has vanishing spatial Hochschild cohomology in
every degree `n ≥ 1`, and has nontrivial degree-`0` spatial Hochschild cohomology. -/
theorem exists_spatial_cohomology_witnesses_lp_nat_two :
    ∃ s : NonUnitalStarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      s ≠ ⊥ ∧ s ≠ ⊤ ∧
      (compactTwoSidedIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :
        Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ⊆ s ∧
      (∀ n : ℕ, 1 ≤ n →
        Subsingleton (hochschildBimoduleCohomology (subalgebraLeftAction ℂ s)
          (subalgebraRightAction ℂ s) (subalgebraLeftAction_mul ℂ s)
          (subalgebraRightAction_mul ℂ s)
          (subalgebraLeftAction_subalgebraRightAction ℂ s) n)) ∧
      Nontrivial (hochschildBimoduleCohomology (subalgebraLeftAction ℂ s)
        (subalgebraRightAction ℂ s) (subalgebraLeftAction_mul ℂ s)
        (subalgebraRightAction_mul ℂ s)
        (subalgebraLeftAction_subalgebraRightAction ℂ s) 0) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  have e0_ne : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) : H) ≠ 0 := by
    intro h0
    have hnorm := lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := (2 : ℝ≥0∞)) (by norm_num) 0 (1 : ℂ)
    rw [h0, norm_zero, norm_one] at hnorm
    exact zero_ne_one hnorm
  have : Nontrivial H := ⟨⟨lp.single 2 0 1, 0, e0_ne⟩⟩
  let s : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) :=
    (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra
  have hs : (compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆ s := by
    rw [TwoSidedIdeal.coe_toNonUnitalStarSubalgebra]
  refine ⟨s, ?_, ?_, hs,
    fun n hn ↦ subsingleton_hochschildCohomology_of_compactIdeal_subset hs hn,
    nontrivial_hochschildCohomology_zero_of_compactIdeal_subset hs⟩
  · intro hbot
    have hmem : InnerProductSpace.rankOne ℂ (lp.single 2 0 (1 : ℂ) : H)
        (lp.single 2 0 (1 : ℂ) : H) ∈ s :=
      (compactTwoSidedIdeal ℂ H).mem_toNonUnitalStarSubalgebra.mpr
        (rankOne_mem_compactTwoSidedIdeal _ _)
    rw [hbot, NonUnitalStarAlgebra.mem_bot] at hmem
    exact InnerProductSpace.rankOne_ne_zero e0_ne e0_ne hmem
  · intro htop
    have hinf : ¬ FiniteDimensional ℂ H := nontrivial_calkinAlgebra_iff.mp inferInstance
    have h1 : (1 : H →L[ℂ] H) ∈ compactTwoSidedIdeal ℂ H := by
      rw [← (compactTwoSidedIdeal ℂ H).mem_toNonUnitalStarSubalgebra]
      change (1 : H →L[ℂ] H) ∈ s; rw [htop]; trivial
    exact hinf (one_mem_compactTwoSidedIdeal_iff.mp h1)

end Witness

end ContinuousLinearMap

end
