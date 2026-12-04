module

public import PaperLib.Analysis.Normed.ExoticShift
public import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis
public import PaperLib.Analysis.UnconditionalBasisRigidity.SymmetrizedSubspace
public import PaperLib.Analysis.UnconditionalBasisRigidity.Tightness
public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonDualMinimality
public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonOneTightness
public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonTightness

import PaperLib.Analysis.Normed.GowersSpace.Rigidity
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Gowers' Tight-by-Support Space, CJT Minimality of `T*`, and Ferenczi–Rosendal Tightness of `T`

This leaf module formalizes the unconditional proofs (under standard Lean axioms) of Gowers'
tight-by-support unconditional hyperplane theorem, Casazza–Johnson–Tzafriri's minimality theorem
for `TsirelsonDual 𝕜 ⊤`, and Ferenczi–Rosendal's tightness-with-constants theorem for
`TsirelsonSpace 𝕜`, together with their consequences and structural/base-case/sharpness witnesses:

1. **Gowers' tight-by-support unconditional hyperplane theorem and consequences (under standard
   Lean axioms)**:
   - `NormedSpace.gowers_exists_tightBySupport_hyperplane`: Gowers' (1994) infinite-dimensional
     Banach space `G` with a normalized unconditional Schauder basis `b` that is tight by support
     and not topologically linearly isomorphic to any proper closed subspace of itself.
   - `NormedSpace.gowersHyperplaneStatement_of_pillar` and
     `NormedSpace.gowers_exists_reflexive_tight_hyperplane` (resolving Banach's hyperplane problem
     among reflexive tight unconditional-basis Banach spaces via James's reflexivity criterion).
2. **Unconditional Tsirelson rigidity theorems (under standard Lean axioms)**:
   - `TsirelsonDual.cjt_isMinimal_top` and `TsirelsonDual.isMinimal_strongDual_tsirelsonSpace`:
     Casazza–Johnson–Tzafriri's (1984) minimality theorem for `TsirelsonDual 𝕜 ⊤` and
     `StrongDual 𝕜 (TsirelsonSpace 𝕜)`,
   - `TsirelsonSpace.fer_isTightWithConstants`, `TsirelsonSpace.isTight`,
     `TsirelsonSpace.not_isMinimal_submodule`, `TsirelsonSpace.not_isMinimal`, and
     `TsirelsonSpace.isEmpty_continuousLinearEquiv_strongDual`: Ferenczi–Rosendal's (2009)
     tightness with constants of `TsirelsonSpace 𝕜` and strict isomorphic separation of
     $\mathcal{T}$ from $\mathcal{T}^*$.
3. **Structural, base-case, and sharpness witnesses (under standard Lean axioms)**:
   - `NormedSpace.GowersHyperplaneStatement.exists_surjective_inclusionInDoubleDual`: deduction of
     reflexivity from hyperplane rigidity for any unconditional-basis Banach space,
   - `lp.exists_closed_ne_top_continuousLinearEquiv_two`: base-case contrast showing `ℓ^2(ℕ, 𝕜)` is
     isometrically isomorphic to a proper closed hyperplane of itself,
   - `lp.not_isTightWithConstants_two`: sharpness witness showing the canonical unconditional basis
     of `ℓ^2(ℕ, 𝕜)` fails tightness with constants.

## Main results

- `NormedSpace.gowers_exists_tightBySupport_hyperplane`: Gowers' (1994) tight-by-support
  unconditional hyperplane theorem.
- `TsirelsonDual.cjt_isMinimal_top`, `TsirelsonDual.isMinimal_strongDual_tsirelsonSpace`:
  Casazza–Johnson–Tzafriri minimality of `TsirelsonDual 𝕜 ⊤` and `StrongDual 𝕜 (TsirelsonSpace 𝕜)`.
- `TsirelsonSpace.fer_isTightWithConstants`, `TsirelsonSpace.isTight`,
  `TsirelsonSpace.not_isMinimal_submodule`, `TsirelsonSpace.not_isMinimal`,
  `TsirelsonSpace.isEmpty_continuousLinearEquiv_strongDual`: Ferenczi–Rosendal tightness with
  constants of `TsirelsonSpace 𝕜` and isomorphic separation from its dual.
- `NormedSpace.gowersHyperplaneStatement_of_pillar`,
  `NormedSpace.gowers_exists_reflexive_tight_hyperplane`,
  `NormedSpace.GowersHyperplaneStatement.exists_surjective_inclusionInDoubleDual`,
  `lp.exists_closed_ne_top_continuousLinearEquiv_two`, `lp.not_isTightWithConstants_two`:
  consequences and Hilbertian contrast witnesses.

## References

* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523–530, doi:10.1112/blms/26.6.523.
* P. G. Casazza, W. B. Johnson, and L. Tzafriri, *On Tsirelson's space*, Israel J. Math. **47**
  (1984), 81–98, doi:10.1007/BF02760508.
* P. G. Casazza and T. J. Shura, *Tsirelson's Space*, Lecture Notes in Math. **1363**, Springer,
  1989.
* V. Ferenczi and C. Rosendal, *Banach spaces without minimal subspaces*, J. Funct. Anal. **257**
  (2009), 149–193, doi:10.1016/j.jfa.2009.04.011.
-/

public section

noncomputable section

open Filter Function Set
open scoped lp

/-! ### Part 1: Gowers' Pillar and Proved Tsirelson Rigidity Theorems -/

section Pillars

/-- **Gowers' tight-by-support unconditional hyperplane space.** Over `𝕜 ∈ {ℝ, ℂ}`, there exists a
Banach space `G` in the universe of `𝕜` admitting a normalized `ℕ`-indexed unconditional Schauder
basis `b` such that `b` is tight by support and `G` is not topologically `𝕜`-linearly isomorphic to
any proper closed subspace `W ≠ ⊤` of itself.

Reference: W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc.
**26** (1994), 523–530, Theorem 1 and §4. -/
theorem NormedSpace.gowers_exists_tightBySupport_hyperplane.{u} (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace 𝕜 G) (_ : CompleteSpace G)
      (b : UnconditionalSchauderBasis ℕ 𝕜 G),
      b.IsNormalized ∧ b.IsTightBySupport ∧
        ∀ W : Submodule 𝕜 G, IsClosed (W : Set G) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] G) :=
  PaperLib.GowersTight.gowers_exists_tightBySupport_hyperplane_proved 𝕜

/-- **Casazza–Johnson–Tzafriri minimality of `T*`.** Over `𝕜 ∈ {ℝ, ℂ}`, the dual Tsirelson space
`TsirelsonDual 𝕜 ⊤` ($\mathcal{T}_*^{(\infty)}(\mathbb{K})$) is a minimal Banach space.

Reference: P. G. Casazza, W. B. Johnson, and L. Tzafriri, *On Tsirelson's space*, Israel J.
Math. **47** (1984), 81–98, Theorem 6; P. G. Casazza and T. J. Shura, *Tsirelson's Space*,
Lecture Notes in Math. **1363**, Springer, 1989, Theorem II.4 and Theorem VI.b.4. -/
theorem TsirelsonDual.cjt_isMinimal_top.{u} (𝕜 : Type u) [RCLike 𝕜] :
    NormedSpace.IsMinimal 𝕜 (TsirelsonDual 𝕜 ⊤) :=
  TsirelsonDual.isMinimal_top 𝕜

/-- **Ferenczi–Rosendal tightness with constants of `T`.** Over `𝕜 ∈ {ℝ, ℂ}`, the canonical
unconditional Schauder basis of `TsirelsonSpace 𝕜` ($\mathcal{T}$) is tight with constants.

Reference: V. Ferenczi and C. Rosendal, *Banach spaces without minimal subspaces*, J. Funct.
Anal. **257** (2009), 149–193, Proposition 4.2 and Example 4.3; P. G. Casazza and T. J. Shura,
*Tsirelson's Space*, Theorem I.14. -/
theorem TsirelsonSpace.fer_isTightWithConstants.{u} (𝕜 : Type u) [RCLike 𝕜] :
    (TsirelsonConvexified.unconditionalBasis 𝕜 1).IsTightWithConstants :=
  TsirelsonConvexified.isTightWithConstants_one 𝕜

end Pillars

/-! ### Part 2: Consequences -/

section Corollaries

namespace NormedSpace

/-- Gowers' tight-by-support hyperplane pillar implies
`PaperLib.Analysis.Normed.GowersHyperplaneStatement`. -/
theorem gowersHyperplaneStatement_of_pillar.{u} (𝕜 : Type u) [RCLike 𝕜] :
    PaperLib.Analysis.Normed.GowersHyperplaneStatement 𝕜 := by
  obtain ⟨G, hG_grp, hG_sp, hG_comp, b, _, _, hproper⟩ :=
    gowers_exists_tightBySupport_hyperplane 𝕜
  rw [PaperLib.Analysis.Normed.gowersHyperplaneStatement_def]
  exact ⟨G, hG_grp, hG_sp, hG_comp, b.not_moduleFinite, ⟨b⟩, hproper⟩

/-- Gowers' tight-by-support hyperplane pillar yields an infinite-dimensional reflexive Banach
space `G` over `𝕜` with a normalized, tight-by-support, tight unconditional Schauder basis `b`
that is not topologically linearly isomorphic to any proper closed subspace of `G`. -/
theorem gowers_exists_reflexive_tight_hyperplane.{u} (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace 𝕜 G) (_ : CompleteSpace G)
      (b : UnconditionalSchauderBasis ℕ 𝕜 G),
      ¬ FiniteDimensional 𝕜 G ∧
        Surjective (inclusionInDoubleDual 𝕜 G) ∧
        b.IsNormalized ∧ b.IsTightBySupport ∧ b.IsTight ∧
        ∀ W : Submodule 𝕜 G, IsClosed (W : Set G) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] G) := by
  obtain ⟨G, hG_grp, hG_sp, hG_comp, b, hnorm, hsupp, hproper⟩ :=
    gowers_exists_tightBySupport_hyperplane 𝕜
  exact ⟨G, hG_grp, hG_sp, hG_comp, b, b.not_moduleFinite,
    hsupp.isTight.surjective_inclusionInDoubleDual, hnorm, hsupp, hsupp.isTight, hproper⟩

end NormedSpace

namespace TsirelsonDual

/-- Over `𝕜 ∈ {ℝ, ℂ}`, the strong dual `StrongDual 𝕜 (TsirelsonSpace 𝕜)` is a minimal Banach
space. -/
theorem isMinimal_strongDual_tsirelsonSpace.{u} (𝕜 : Type u) [RCLike 𝕜] :
    NormedSpace.IsMinimal 𝕜 (StrongDual 𝕜 (TsirelsonSpace 𝕜)) :=
  (cjt_isMinimal_top 𝕜).of_continuousLinearEquiv (topEquivStrongDual 𝕜)

end TsirelsonDual

namespace TsirelsonSpace

/-- Over `𝕜 ∈ {ℝ, ℂ}`, the canonical unconditional Schauder basis of `TsirelsonSpace 𝕜` is
tight. -/
theorem isTight.{u} (𝕜 : Type u) [RCLike 𝕜] :
    (TsirelsonConvexified.unconditionalBasis 𝕜 1).IsTight :=
  (fer_isTightWithConstants 𝕜).isTight

/-- Over `𝕜 ∈ {ℝ, ℂ}`, no closed infinite-dimensional subspace of `TsirelsonSpace 𝕜` is minimal. -/
theorem not_isMinimal_submodule.{u} (𝕜 : Type u) [RCLike 𝕜]
    {M : Submodule 𝕜 (TsirelsonSpace 𝕜)} (hM_closed : IsClosed (M : Set (TsirelsonSpace 𝕜)))
    (hM_inf : ¬ Module.Finite 𝕜 M) : ¬ NormedSpace.IsMinimal 𝕜 M :=
  (isTight 𝕜).not_isMinimal_submodule hM_closed hM_inf

/-- Over `𝕜 ∈ {ℝ, ℂ}`, `TsirelsonSpace 𝕜` is not a minimal Banach space. -/
theorem not_isMinimal.{u} (𝕜 : Type u) [RCLike 𝕜] :
    ¬ NormedSpace.IsMinimal 𝕜 (TsirelsonSpace 𝕜) :=
  (isTight 𝕜).not_isMinimal

/-- Over `𝕜 ∈ {ℝ, ℂ}`, `TsirelsonSpace 𝕜` is not topologically `𝕜`-linearly isomorphic to its
strong dual `StrongDual 𝕜 (TsirelsonSpace 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_strongDual.{u} (𝕜 : Type u) [RCLike 𝕜] :
    IsEmpty (TsirelsonSpace 𝕜 ≃L[𝕜] StrongDual 𝕜 (TsirelsonSpace 𝕜)) :=
  ⟨fun e ↦ not_isMinimal 𝕜
    ((TsirelsonDual.isMinimal_strongDual_tsirelsonSpace 𝕜).of_continuousLinearEquiv e.symm)⟩

end TsirelsonSpace

end Corollaries

/-! ### Part 3: Unmarked Standard Lean axioms Structural, Base-Case, and Sharpness Witnesses -/

section StandardLeanAxiomsWitnesses

/-- **Hyperplane-rigidity reflexivity deduction. (under standard Lean axioms)** Under
`PaperLib.Analysis.Normed.GowersHyperplaneStatement 𝕜`, the witnessing infinite-dimensional
unconditional-basis Banach space `G` is unconditionally reflexive
(`Surjective (inclusionInDoubleDual 𝕜 G)`). -/
theorem NormedSpace.GowersHyperplaneStatement.exists_surjective_inclusionInDoubleDual.{u}
    {𝕜 : Type u} [RCLike 𝕜] (hG : PaperLib.Analysis.Normed.GowersHyperplaneStatement 𝕜) :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace 𝕜 G) (_ : CompleteSpace G),
      ¬ FiniteDimensional 𝕜 G ∧ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 G) ∧
        Nonempty (UnconditionalSchauderBasis ℕ 𝕜 G) ∧
        ∀ W : Submodule 𝕜 G, IsClosed (W : Set G) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] G) := by
  rw [PaperLib.Analysis.Normed.gowersHyperplaneStatement_def] at hG
  obtain ⟨G, hG_grp, hG_sp, hG_comp, hG_inf, ⟨b⟩, hproper⟩ := hG
  exact ⟨G, hG_grp, hG_sp, hG_comp, hG_inf,
    NormedSpace.surjective_inclusionInDoubleDual_of_unconditionalBasis_of_no_proper_equiv b hproper,
    ⟨b⟩, hproper⟩

/-- **Base-case (under standard Lean axioms) contrast for hyperplane rigidity.** Unlike Gowers'
  space, the Hilbert
space `ℓ^2(ℕ, 𝕜)` is topologically `𝕜`-linearly isomorphic to a proper closed hyperplane
`W ≠ ⊤` of itself via the unilateral right shift. -/
theorem lp.exists_closed_ne_top_continuousLinearEquiv_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ W : Submodule 𝕜 ℓ^2(ℕ, 𝕜),
      IsClosed (W : Set ℓ^2(ℕ, 𝕜)) ∧ W ≠ ⊤ ∧ Nonempty (W ≃L[𝕜] ℓ^2(ℕ, 𝕜)) := by
  have hR_inj : ({i : ℕ | 1 ≤ i} : Set ℕ).InjOn (fun i ↦ i - 1) :=
    fun a ha b hb (h : a - 1 = b - 1) ↦ by
      have ha' : 1 ≤ a := ha
      have hb' : 1 ≤ b := hb
      omega
  let Rlin : ℓ^2(ℕ, 𝕜) →ₗ[𝕜] ℓ^2(ℕ, 𝕜) :=
    { toFun := fun f ↦ ⟨({i : ℕ | 1 ≤ i} : Set ℕ).indicator (f ∘ fun i ↦ i - 1),
        (lp.memℓp f).indicator_comp hR_inj⟩
      map_add' := fun f g ↦ by
        ext i
        simp only [lp.coeFn_add, Pi.add_apply]
        by_cases hi : 1 ≤ i
        · simp [Set.indicator_of_mem, hi]
        · simp [Set.indicator_of_notMem, hi]
      map_smul' := fun c f ↦ by
        ext i
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        by_cases hi : 1 ≤ i
        · simp [Set.indicator_of_mem, hi]
        · simp [Set.indicator_of_notMem, hi] }
  let R : ℓ^2(ℕ, 𝕜) →L[𝕜] ℓ^2(ℕ, 𝕜) := Rlin.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    exact lp.norm_le_of_forall_eq_indicator_comp hR_inj fun _ ↦ rfl
  have hL_inj : (Set.univ : Set ℕ).InjOn (fun i : ℕ ↦ i + 1) := fun _ _ _ _ h ↦ Nat.succ.inj h
  let Llin : ℓ^2(ℕ, 𝕜) →ₗ[𝕜] ℓ^2(ℕ, 𝕜) :=
    { toFun := fun f ↦ ⟨(Set.univ : Set ℕ).indicator (f ∘ fun i ↦ i + 1),
        (lp.memℓp f).indicator_comp hL_inj⟩
      map_add' := fun f g ↦ by
        ext n
        simp only [Set.indicator_univ, Function.comp_apply, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c f ↦ by
        ext n
        simp only [RingHom.id_apply, Set.indicator_univ, Function.comp_apply, lp.coeFn_smul,
          Pi.smul_apply] }
  let L : ℓ^2(ℕ, 𝕜) →L[𝕜] ℓ^2(ℕ, 𝕜) := Llin.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    exact lp.norm_le_of_forall_eq_indicator_comp hL_inj fun _ ↦ rfl
  have hLR : LeftInverse L R := fun f ↦ by
    ext n
    simp [L, Llin, R, Rlin]
  let W : Submodule 𝕜 ℓ^2(ℕ, 𝕜) := LinearMap.range (R : ℓ^2(ℕ, 𝕜) →ₗ[𝕜] ℓ^2(ℕ, 𝕜))
  have hW_closed : IsClosed (W : Set ℓ^2(ℕ, 𝕜)) :=
    (R.closedComplemented_range_of_leftInverse L hLR).isClosed
  have hW_ne : W ≠ ⊤ := fun htop ↦ by
    have h0 : lp.single 2 0 (1 : 𝕜) ∈ W := htop ▸ Submodule.mem_top
    obtain ⟨f, hf⟩ := h0
    have hval := congrArg (fun g : ℓ^2(ℕ, 𝕜) ↦ g 0) hf
    simp [R, Rlin, lp.single_apply] at hval
  let e : ℓ^2(ℕ, 𝕜) ≃L[𝕜] W :=
    ContinuousLinearEquiv.equivOfInverse R.rangeRestrict (L.comp W.subtypeL) hLR
      fun ⟨_, x, rfl⟩ ↦ Subtype.ext (congrArg R (hLR x))
  exact ⟨W, hW_closed, hW_ne, ⟨e.symm⟩⟩

/-- **Sharpness witness (under standard Lean axioms) for tightness with constants.** Over `𝕜 ∈ {ℝ,
  ℂ}`, the
canonical unconditional basis of the minimal space `ℓ^2(ℕ, 𝕜)` is not tight with constants. -/
theorem lp.not_isTightWithConstants_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top
      ).IsTightWithConstants :=
  fun h ↦ lp.not_isTight_two h.isTight

end StandardLeanAxiomsWitnesses

end
