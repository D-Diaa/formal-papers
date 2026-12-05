module

public import PaperLib.GroupTheory.Amenable.BiInvariant
public import PaperLib.GroupTheory.BoundedCohomology.Brooks
public import PaperLib.GroupTheory.BoundedCohomology.Cochain
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Topology.Algebra.Group.UCB.Discrete

import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.GroupTheory.Amenable.Int

/-!
# Comparison Homomorphism, Second-Degree Defect Exact Sequence, and Amenable Vanishing

Inclusion of bounded inhomogeneous cochains into ordinary cochains induces the comparison
homomorphism `H_b^n(G; V) →ₗ[k] H^n(G, V)`. In degree `2` with trivial real coefficients, its
kernel is canonically `HQM(G) / Hom(G, ℝ)` with two-sided Gromov seminorm bounds. On discrete
amenable groups, invariant means yield a bounded contracting homotopy in all positive degrees.

## Main declarations

* `groupCohomology.comparisonMap`, `groupCohomology.comparisonMapZeroLinearEquiv`,
  `groupCohomology.hqmDefectMap`, `groupCohomology.hqmQuotientEquivKerComparison`,
  `groupCohomology.half_defect_le_gromovSeminorm_hqmDefectMap`,
  `groupCohomology.meanContractingHomotopy`, `groupCohomology.invMeanContractingHomotopy`,
  `groupCohomology.instSubsingletonBoundedCohomologySuccOfAmenable`,
  `Group.IsHomogeneousQuasimorphism.map_mul_of_amenable`,
  `Group.IsQuasimorphism.existsUnique_addMonoidHom_abs_sub_le_of_amenable`.
-/

@[expose] public section

open CategoryTheory Filter Finset Topology
open scoped lp ENNReal BoundedContinuousFunction Pointwise symmDiff

namespace groupCohomology

/-! ### 1. Cochain Inclusion and Comparison Homomorphism -/

section ComparisonMap
universe u
variable {k G V : Type u} [NormedCommRing k] [Group G]
  [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]

/-- Canonical `k`-linear inclusion `C_b^n(G; V) →ₗ[k] C^n(G, V)` forgetting the `ℓ^∞` bound. -/
noncomputable def boundedCochainInclusion (ρ : Representation k G V) (n : ℕ) :
    ℓ^∞(Fin n → G, V) →ₗ[k] (inhomogeneousCochains (Rep.of ρ)).X n :=
  { toFun := fun c g ↦ c g, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `boundedCochainInclusion`. -/
theorem boundedCochainInclusion_def (ρ : Representation k G V) (n : ℕ) (c : ℓ^∞(Fin n → G, V)) :
    boundedCochainInclusion ρ n c = (c : (Fin n → G) → V) := rfl

/-- Pointwise evaluation of `boundedCochainInclusion ρ n c` at `g`. -/
@[simp, grind =] theorem boundedCochainInclusion_apply (ρ : Representation k G V) (n : ℕ)
    (c : ℓ^∞(Fin n → G, V)) (g : Fin n → G) : boundedCochainInclusion ρ n c g = c g := rfl

/-- `boundedCochainInclusion` commutes with the bounded and ordinary inhomogeneous differentials. -/
theorem inhomogeneousCochains_d_boundedCochainInclusion (ρ : Representation k G V) [ρ.IsIsometric]
    (n : ℕ) (c : ℓ^∞(Fin n → G, V)) :
    (inhomogeneousCochains.d (Rep.of ρ) n).hom (boundedCochainInclusion ρ n c) =
      boundedCochainInclusion ρ (n + 1) (boundedD ρ n c) :=
  (coe_boundedD_eq_inhomogeneousCochains_d ρ n c).symm

/-- Every bounded `n`-cocycle maps into the kernel of `inhomogeneousCochains.d`. -/
theorem inhomogeneousCochains_d_boundedCocycles (ρ : Representation k G V) [ρ.IsIsometric]
    (n : ℕ) (z : boundedCocycles ρ n) :
    (inhomogeneousCochains.d (Rep.of ρ) n).hom (boundedCochainInclusion ρ n z.1) = 0 := by
  rw [inhomogeneousCochains_d_boundedCochainInclusion, mem_boundedCocycles_iff.mp z.2, map_zero]

/-- Canonical `k`-linear inclusion `Z_b^n(G; V) →ₗ[k] Z^n(G, V)` of bounded `n`-cocycles. -/
noncomputable def boundedCocyclesToCocycles (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    boundedCocycles ρ n →ₗ[k] cocycles (Rep.of ρ) n where
  toFun z := cocyclesMk (boundedCochainInclusion ρ n z.1)
    (inhomogeneousCochains_d_boundedCocycles ρ n z)
  map_add' z w := by
    apply (ModuleCat.mono_iff_injective (iCocycles (Rep.of ρ) n)).mp inferInstance
    rw [map_add, iCocycles_mk, iCocycles_mk, iCocycles_mk, Submodule.coe_add, map_add]
  map_smul' r z := by
    apply (ModuleCat.mono_iff_injective (iCocycles (Rep.of ρ) n)).mp inferInstance
    change iCocycles (Rep.of ρ) n (cocyclesMk _ _) = iCocycles (Rep.of ρ) n (r • cocyclesMk _ _)
    rw [map_smul, iCocycles_mk, iCocycles_mk, SetLike.val_smul, map_smul]

/-- Definitional unfolding of `boundedCocyclesToCocycles`. -/
theorem boundedCocyclesToCocycles_def (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ)
    (z : boundedCocycles ρ n) : boundedCocyclesToCocycles ρ n z =
      cocyclesMk (boundedCochainInclusion ρ n z.1)
        (inhomogeneousCochains_d_boundedCocycles ρ n z) := rfl

/-- Composing `boundedCocyclesToCocycles` with `iCocycles` recovers `boundedCochainInclusion`. -/
@[simp, grind =] theorem iCocycles_boundedCocyclesToCocycles (ρ : Representation k G V)
    [ρ.IsIsometric] (n : ℕ) (z : boundedCocycles ρ n) :
    (iCocycles (Rep.of ρ) n).hom (boundedCocyclesToCocycles ρ n z) =
      boundedCochainInclusion ρ n z.1 :=
  iCocycles_mk _ (inhomogeneousCochains_d_boundedCocycles ρ n z)

/-- Bounded coboundaries in `Z_b^n(G; V)` map to zero in ordinary cohomology `H^n(G, V)`. -/
theorem boundedCoboundariesInCocycles_le_ker_π (ρ : Representation k G V) [ρ.IsIsometric]
    (n : ℕ) : boundedCoboundariesInCocycles ρ n ≤
      LinearMap.ker ((π (Rep.of ρ) n).hom.comp (boundedCocyclesToCocycles ρ n)) := by
  intro z hz; rw [mem_boundedCoboundariesInCocycles_iff] at hz
  cases n with
  | zero =>
    rw [boundedCoboundaries_zero, Submodule.mem_bot] at hz
    have hz0 : z = 0 := Subtype.ext hz; rw [hz0]; exact Submodule.zero_mem _
  | succ m =>
    rcases hz with ⟨c, hc⟩; rw [LinearMap.mem_ker, LinearMap.comp_apply]
    have hmk : boundedCocyclesToCocycles ρ (m + 1) z =
        (toCocycles (Rep.of ρ) m (m + 1)).hom (boundedCochainInclusion ρ m c) := by
      apply (ModuleCat.mono_iff_injective (iCocycles (Rep.of ρ) (m + 1))).mp inferInstance
      rw [iCocycles_boundedCocyclesToCocycles, ← hc,
        ← inhomogeneousCochains_d_boundedCochainInclusion, ← inhomogeneousCochains.d_def]
      exact ((inhomogeneousCochains (Rep.of ρ)).toCycles_i m (m + 1)
        ▸ rfl : (iCocycles (Rep.of ρ) (m + 1)).hom
          ((toCocycles (Rep.of ρ) m (m + 1)).hom _) = _).symm
    rw [hmk]
    exact congr($((inhomogeneousCochains (Rep.of ρ)).toCycles_comp_homologyπ m (m + 1)).hom
      (boundedCochainInclusion ρ m c))

/-- The `k`-linear comparison homomorphism `comp^n : H_b^n(G; V) →ₗ[k] H^n(G, V)`. -/
noncomputable def comparisonMap (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    BoundedCohomology ρ n →ₗ[k] groupCohomology (Rep.of ρ) n :=
  Submodule.liftQ (boundedCoboundariesInCocycles ρ n)
    ((π (Rep.of ρ) n).hom.comp (boundedCocyclesToCocycles ρ n))
    (boundedCoboundariesInCocycles_le_ker_π ρ n)

/-- Definitional unfolding of `comparisonMap`. -/
theorem comparisonMap_def (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    comparisonMap ρ n = Submodule.liftQ (boundedCoboundariesInCocycles ρ n)
      ((π (Rep.of ρ) n).hom.comp (boundedCocyclesToCocycles ρ n))
      (boundedCoboundariesInCocycles_le_ker_π ρ n) := rfl

/-- Evaluation of `comparisonMap ρ n` on a bounded cocycle class `π_b^n(z)`. -/
@[simp, grind =] theorem comparisonMap_boundedCohomologyπ (ρ : Representation k G V)
    [ρ.IsIsometric] (n : ℕ) (z : boundedCocycles ρ n) :
    comparisonMap ρ n (boundedCohomologyπ ρ n z) =
      (π (Rep.of ρ) n).hom (boundedCocyclesToCocycles ρ n z) := rfl

/-- Compatibility of `comparisonMap ρ 0` with `H0Iso` and `boundedH0LinearEquiv`. -/
@[simp] theorem H0Iso_comparisonMap_zero (ρ : Representation k G V) [ρ.IsIsometric]
    (α : BoundedCohomology ρ 0) :
    (H0Iso (Rep.of ρ)).hom (comparisonMap ρ 0 α) = boundedH0LinearEquiv ρ α := by
  obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective ρ 0 α
  rw [comparisonMap_boundedCohomologyπ, π_comp_H0Iso_hom_apply]; ext
  refine (cocyclesIso₀_hom_comp_f_apply (Rep.of ρ) (boundedCocyclesToCocycles ρ 0 z)).trans ?_
  change (cochainsIso₀ (Rep.of ρ)).hom
    ((iCocycles (Rep.of ρ) 0).hom (boundedCocyclesToCocycles ρ 0 z)) = _
  rw [iCocycles_boundedCocyclesToCocycles]
  change (z.1 : (Fin 0 → G) → V) default = (z.1 : ℓ^∞(Fin 0 → G, V)) ![]
  rw [Subsingleton.elim (default : Fin 0 → G) ![]]

/-- In degree `0`, `comparisonMap ρ 0` upgrades to `H_b^0(G; V) ≃ₗ[k] H^0(G, V)`. -/
noncomputable def comparisonMapZeroLinearEquiv (ρ : Representation k G V) [ρ.IsIsometric] :
    BoundedCohomology ρ 0 ≃ₗ[k] groupCohomology (Rep.of ρ) 0 :=
  LinearEquiv.ofLinearMap (comparisonMap ρ 0)
    ((boundedH0LinearEquiv ρ).symm.toLinearMap.comp (H0Iso (Rep.of ρ)).hom.hom)
    (LinearMap.ext fun x ↦ by
      apply (ModuleCat.mono_iff_injective (H0Iso (Rep.of ρ)).hom).mp inferInstance
      change (H0Iso (Rep.of ρ)).hom
        (comparisonMap ρ 0 ((boundedH0LinearEquiv ρ).symm ((H0Iso (Rep.of ρ)).hom x))) =
        (H0Iso (Rep.of ρ)).hom x
      rw [H0Iso_comparisonMap_zero, LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun α ↦ by
      change (boundedH0LinearEquiv ρ).symm ((H0Iso (Rep.of ρ)).hom (comparisonMap ρ 0 α)) = α
      rw [H0Iso_comparisonMap_zero, LinearEquiv.symm_apply_apply])

/-- The underlying linear map of `comparisonMapZeroLinearEquiv ρ` is `comparisonMap ρ 0`. -/
@[simp] theorem coe_comparisonMapZeroLinearEquiv (ρ : Representation k G V) [ρ.IsIsometric] :
    (comparisonMapZeroLinearEquiv ρ : BoundedCohomology ρ 0 →ₗ[k] groupCohomology (Rep.of ρ) 0) =
      comparisonMap ρ 0 := rfl

/-- Pointwise evaluation of `comparisonMapZeroLinearEquiv ρ` agrees with `comparisonMap ρ 0`. -/
@[simp, grind =] theorem comparisonMapZeroLinearEquiv_apply (ρ : Representation k G V)
    [ρ.IsIsometric] (α : BoundedCohomology ρ 0) :
    comparisonMapZeroLinearEquiv ρ α = comparisonMap ρ 0 α := rfl

/-- Evaluation of the inverse of `comparisonMapZeroLinearEquiv ρ` via `H0Iso` and
`boundedH0LinearEquiv`. -/
@[simp, grind =] theorem comparisonMapZeroLinearEquiv_symm_apply (ρ : Representation k G V)
    [ρ.IsIsometric] (x : groupCohomology (Rep.of ρ) 0) :
    (comparisonMapZeroLinearEquiv ρ).symm x =
      (boundedH0LinearEquiv ρ).symm ((H0Iso (Rep.of ρ)).hom x) := rfl

/-- In degree `0`, `comparisonMap ρ 0 : H_b^0(G; V) → H^0(G, V)` is bijective. -/
theorem comparisonMap_zero_bijective (ρ : Representation k G V) [ρ.IsIsometric] :
    Function.Bijective (comparisonMap ρ 0) := (comparisonMapZeroLinearEquiv ρ).bijective

/-- Kernel characterization of `comparisonMap ρ 2` via ordinary `1`-cochain primitives. -/
theorem comparisonMap_two_boundedCohomologyπ_eq_zero_iff (ρ : Representation k G V)
    [ρ.IsIsometric] (z : boundedCocycles ρ 2) :
    comparisonMap ρ 2 (boundedCohomologyπ ρ 2 z) = 0 ↔
      ∃ f : G → V, ∀ x y : G, z.1 ![x, y] = ρ x (f y) - f (x * y) + f x := by
  rw [comparisonMap_boundedCohomologyπ]
  have hπ : (π (Rep.of ρ) 2).hom (boundedCocyclesToCocycles ρ 2 z) =
      (H2π (Rep.of ρ)).hom ((isoCocycles₂ (Rep.of ρ)).hom (boundedCocyclesToCocycles ρ 2 z)) := by
    change (π (Rep.of ρ) 2).hom _ = ((isoCocycles₂ (Rep.of ρ)).hom ≫ H2π (Rep.of ρ)).hom _
    rw [H2π, Iso.hom_inv_id_assoc]
  rw [hπ, H2π_eq_zero_iff]
  have hcomp := isoCocycles₂_hom_comp_i_apply (Rep.of ρ) (boundedCocyclesToCocycles ρ 2 z)
  rw [iCocycles_boundedCocyclesToCocycles] at hcomp
  rw [show ⇑((isoCocycles₂ (Rep.of ρ)).hom (boundedCocyclesToCocycles ρ 2 z)) =
      fun p : G × G ↦ z.1 ![p.1, p.2] from funext fun p ↦ (congr_fun hcomp p).trans
        (congr_arg z.1 (funext fun i ↦ by fin_cases i <;> rfl))]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun x y ↦ (congr_fun hf (x, y)).symm⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, funext fun p ↦ (hf p.1 p.2).symm⟩⟩
end ComparisonMap

section LowDegreeTrivialReal
variable (G : Type) [Group G]

/-- Specialization of `comparisonMapZeroLinearEquiv` to trivial real coefficients `ℝ`. -/
noncomputable abbrev comparisonMapZeroTrivialLinearEquiv :
    BoundedCohomology (Representation.trivial ℝ G ℝ) 0 ≃ₗ[ℝ]
      groupCohomology (Rep.of (Representation.trivial ℝ G ℝ)) 0 :=
  comparisonMapZeroLinearEquiv (Representation.trivial ℝ G ℝ)

/-- In degree `0` with trivial real coefficients, `comparisonMap` is bijective. -/
theorem comparisonMap_zero_trivial_bijective :
    Function.Bijective (comparisonMap (Representation.trivial ℝ G ℝ) 0) :=
  comparisonMap_zero_bijective (Representation.trivial ℝ G ℝ)

/-- In degree `1` with trivial real coefficients, `H_b^1(G; ℝ) = 0`, so `comp^1 = 0`. -/
@[simp] theorem comparisonMap_one_trivial : comparisonMap (Representation.trivial ℝ G ℝ) 1 = 0 :=
  LinearMap.ext fun α ↦ by rw [Subsingleton.elim α 0, map_zero, LinearMap.zero_apply]
end LowDegreeTrivialReal

/-! ### 2. Quasimorphism Coboundary Defect Map and Exact Sequence in Degree Two -/

section DefectSequence
variable {G : Type*} [Group G]

/-- Pointwise bound on `(d^1 f)(g_0, g_1)` by `Group.quasimorphismDefect f`. -/
theorem norm_quasimorphismCoboundaryFun_le {f : G → ℝ} (hf : Group.IsQuasimorphism f)
    (g : Fin 2 → G) : ‖f (g 1) - f (g 0 * g 1) + f (g 0)‖ ≤ Group.quasimorphismDefect f := by
  rw [Real.norm_eq_abs, show f (g 1) - f (g 0 * g 1) + f (g 0) =
    -(f (g 0 * g 1) - f (g 0) - f (g 1)) by ring, abs_neg]
  exact hf.abs_map_mul_sub_le (g 0) (g 1)

/-- Ordinary `1`-coboundary `(d^1 f)(g_0, g_1) = f(g_1) - f(g_0 g_1) + f(g_0)` in `C_b^2(G; ℝ)`. -/
noncomputable def quasimorphismCoboundary (f : Group.quasimorphismSubmodule G) :
    ℓ^∞(Fin 2 → G, ℝ) :=
  BoundedCochain.ofBound (fun g ↦ f.1 (g 1) - f.1 (g 0 * g 1) + f.1 (g 0))
    (Group.quasimorphismDefect f.1) (Group.quasimorphismDefect_nonneg f.1)
    (norm_quasimorphismCoboundaryFun_le f.2)

/-- Definitional unfolding of the underlying function of `quasimorphismCoboundary f`. -/
theorem quasimorphismCoboundary_def (f : Group.quasimorphismSubmodule G) :
    (quasimorphismCoboundary f : (Fin 2 → G) → ℝ) =
      fun g ↦ f.1 (g 1) - f.1 (g 0 * g 1) + f.1 (g 0) := rfl

/-- Pointwise evaluation of `quasimorphismCoboundary f` at `g`. -/
@[simp, grind =] theorem quasimorphismCoboundary_apply (f : Group.quasimorphismSubmodule G)
    (g : Fin 2 → G) : (quasimorphismCoboundary f : ℓ^∞(Fin 2 → G, ℝ)) g =
      f.1 (g 1) - f.1 (g 0 * g 1) + f.1 (g 0) := rfl

/-- The supremum norm of `quasimorphismCoboundary f` equals `Group.quasimorphismDefect f.1`. -/
@[simp] theorem norm_quasimorphismCoboundary_eq_defect (f : Group.quasimorphismSubmodule G) :
    ‖quasimorphismCoboundary f‖ = Group.quasimorphismDefect f.1 := by
  refine le_antisymm (BoundedCochain.norm_ofBound_le _ _ (Group.quasimorphismDefect_nonneg f.1)
    (norm_quasimorphismCoboundaryFun_le f.2))
    ((f.2.quasimorphismDefect_le_iff (norm_nonneg _)).mpr ⟨norm_nonneg _, fun x y ↦ ?_⟩)
  have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (quasimorphismCoboundary f) ![x, y]
  rw [quasimorphismCoboundary_apply, Real.norm_eq_abs] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
  rwa [show |f.1 (x * y) - f.1 x - f.1 y| = |f.1 y - f.1 (x * y) + f.1 x| by
    rw [← abs_neg]; congr 1; ring]

/-- Every `quasimorphismCoboundary f` is a bounded `2`-cocycle for the trivial real action. -/
theorem quasimorphismCoboundary_mem_boundedCocycles (f : Group.quasimorphismSubmodule G) :
    quasimorphismCoboundary f ∈ boundedCocycles (Representation.trivial ℝ G ℝ) 2 := by
  rw [mem_boundedCocycles_iff]; ext g
  rw [lp.coeFn_zero, Pi.zero_apply, boundedD_two_apply, Representation.isTrivial_apply]
  simp only [quasimorphismCoboundary_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_assoc]; ring

variable (G) in
/-- `ℝ`-linear map `QM(G) →ₗ[ℝ] Z_b^2(G; ℝ)` sending `f` to `quasimorphismCoboundary f`. -/
noncomputable def quasimorphismCocycle :
    Group.quasimorphismSubmodule G →ₗ[ℝ] boundedCocycles (Representation.trivial ℝ G ℝ) 2 where
  toFun f := ⟨quasimorphismCoboundary f, quasimorphismCoboundary_mem_boundedCocycles f⟩
  map_add' f₁ f₂ := Subtype.ext <| lp.ext <| funext fun g ↦ by
    change quasimorphismCoboundary (f₁ + f₂) g =
      quasimorphismCoboundary f₁ g + quasimorphismCoboundary f₂ g
    simp only [quasimorphismCoboundary_apply, Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c f := Subtype.ext <| lp.ext <| funext fun g ↦ by
    change quasimorphismCoboundary (c • f) g = c * quasimorphismCoboundary f g
    simp only [quasimorphismCoboundary_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Definitional unfolding of `quasimorphismCocycle`. -/
theorem quasimorphismCocycle_def (f : Group.quasimorphismSubmodule G) :
    quasimorphismCocycle G f =
      ⟨quasimorphismCoboundary f, quasimorphismCoboundary_mem_boundedCocycles f⟩ := rfl

/-- The underlying bounded `2`-cochain of `quasimorphismCocycle G f` is
`quasimorphismCoboundary f`. -/
@[simp, grind =] theorem coe_quasimorphismCocycle_apply (f : Group.quasimorphismSubmodule G) :
    (quasimorphismCocycle G f : ℓ^∞(Fin 2 → G, ℝ)) = quasimorphismCoboundary f := rfl

variable (G) in
/-- The `ℝ`-linear coboundary defect map `δ_qm : QM(G) →ₗ[ℝ] H_b^2(G; ℝ)` (`f ↦ π_b^2(d^1 f)`). -/
noncomputable def quasimorphismDefectMap :
    Group.quasimorphismSubmodule G →ₗ[ℝ] BoundedCohomology (Representation.trivial ℝ G ℝ) 2 :=
  (boundedCohomologyπ (Representation.trivial ℝ G ℝ) 2).comp (quasimorphismCocycle G)

/-- Definitional unfolding of `quasimorphismDefectMap`. -/
theorem quasimorphismDefectMap_def : quasimorphismDefectMap G =
    (boundedCohomologyπ (Representation.trivial ℝ G ℝ) 2).comp (quasimorphismCocycle G) := rfl

/-- Evaluation of `quasimorphismDefectMap G` on `f` via `boundedCohomologyπ` and
`quasimorphismCocycle`. -/
@[grind =] theorem quasimorphismDefectMap_apply (f : Group.quasimorphismSubmodule G) :
    quasimorphismDefectMap G f =
      boundedCohomologyπ (Representation.trivial ℝ G ℝ) 2 (quasimorphismCocycle G f) := rfl

variable (G) in
/-- Canonical `ℝ`-linear inclusion `HQM(G) →ₗ[ℝ] QM(G)`. -/
noncomputable def hqmToQM :
    Group.homogeneousQuasimorphismSubmodule G →ₗ[ℝ] Group.quasimorphismSubmodule G :=
  { toFun := fun φ ↦ ⟨φ.1, φ.2.1⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `hqmToQM`. -/
theorem hqmToQM_def (φ : Group.homogeneousQuasimorphismSubmodule G) :
    hqmToQM G φ = ⟨φ.1, φ.2.1⟩ := rfl

/-- Coercing `hqmToQM G φ` to `G → ℝ` recovers the underlying function `φ.1`. -/
@[simp, grind =] theorem coe_hqmToQM_apply (φ : Group.homogeneousQuasimorphismSubmodule G) :
    (hqmToQM G φ : G → ℝ) = φ.1 := rfl

variable (G) in
/-- The `ℝ`-linear homogeneous coboundary defect map `δ_hqm : HQM(G) →ₗ[ℝ] H_b^2(G; ℝ)`. -/
noncomputable def hqmDefectMap : Group.homogeneousQuasimorphismSubmodule G →ₗ[ℝ]
    BoundedCohomology (Representation.trivial ℝ G ℝ) 2 :=
  (quasimorphismDefectMap G).comp (hqmToQM G)

/-- Definitional unfolding of `hqmDefectMap`. -/
theorem hqmDefectMap_def : hqmDefectMap G = (quasimorphismDefectMap G).comp (hqmToQM G) := rfl

/-- Evaluation of `hqmDefectMap G` on `φ` via `quasimorphismDefectMap` and `hqmToQM`. -/
@[grind =] theorem hqmDefectMap_apply (φ : Group.homogeneousQuasimorphismSubmodule G) :
    hqmDefectMap G φ = quasimorphismDefectMap G (hqmToQM G φ) := rfl

/-- `quasimorphismDefectMap G` factors through homogenization: `δ_qm(f) = δ_hqm(f̄)`. -/
theorem hqmDefectMap_homogenizeLinearMap (f : Group.quasimorphismSubmodule G) :
    hqmDefectMap G (Group.homogenizeLinearMap G f) = quasimorphismDefectMap G f := by
  rw [hqmDefectMap_apply, quasimorphismDefectMap_apply, quasimorphismDefectMap_apply,
    boundedCohomologyπ_eq_iff, coe_quasimorphismCocycle_apply, coe_quasimorphismCocycle_apply,
    mem_boundedCoboundaries_succ_iff]
  refine ⟨BoundedCochain.ofBound (fun g ↦ Group.homogenizeQuasimorphism f.1 (g 0) - f.1 (g 0))
    (Group.quasimorphismDefect f.1) (Group.quasimorphismDefect_nonneg f.1)
    (fun g ↦ (Real.norm_eq_abs _).trans_le (f.2.abs_homogenizeQuasimorphism_sub_le (g 0))), ?_⟩
  ext g; rw [boundedD_one_apply, Representation.isTrivial_apply, lp.coeFn_sub, Pi.sub_apply,
    quasimorphismCoboundary_apply, quasimorphismCoboundary_apply]
  simp only [BoundedCochain.ofBound_apply, Matrix.cons_val_zero, coe_hqmToQM_apply,
    Group.coe_homogenizeLinearMap_apply]; ring

variable (G) in
/-- Canonical `ℝ`-linear inclusion `Hom(G, ℝ) = (Additive G →+ ℝ) →ₗ[ℝ] HQM(G)`. -/
def addHomToHQM : (Additive G →+ ℝ) →ₗ[ℝ] Group.homogeneousQuasimorphismSubmodule G :=
  { toFun := fun ψ ↦
      ⟨fun g ↦ ψ (Additive.ofMul g), (Group.isHomogeneousQuasimorphism_of_addMonoidHom ψ).1⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of the underlying function of `addHomToHQM G ψ`. -/
theorem addHomToHQM_def (ψ : Additive G →+ ℝ) :
    (addHomToHQM G ψ : G → ℝ) = fun g ↦ ψ (Additive.ofMul g) := rfl

/-- Pointwise evaluation of `addHomToHQM G ψ` at `g`. -/
@[simp, grind =] theorem coe_addHomToHQM_apply (ψ : Additive G →+ ℝ) (g : G) :
    (addHomToHQM G ψ : G → ℝ) g = ψ (Additive.ofMul g) := rfl

/-- Injectivity of `addHomToHQM G : (Additive G →+ ℝ) → HQM(G)`. -/
theorem addHomToHQM_injective : Function.Injective (addHomToHQM G) := fun _ _ h ↦
  AddMonoidHom.ext fun x ↦ congr_fun (congr_arg Subtype.val h) (Additive.toMul x)

/-- Every additive homomorphism `ψ : Additive G →+ ℝ` maps to `0` under `hqmDefectMap G`. -/
@[simp] theorem hqmDefectMap_addHomToHQM (ψ : Additive G →+ ℝ) :
    hqmDefectMap G (addHomToHQM G ψ) = 0 := by
  rw [hqmDefectMap_apply, quasimorphismDefectMap_apply, boundedCohomologyπ_eq_zero_iff,
    coe_quasimorphismCocycle_apply, mem_boundedCoboundaries_succ_iff]
  exact ⟨0, by rw [map_zero]; ext g; simp [coe_addHomToHQM_apply, ofMul_mul]⟩

/-- Exactness at `HQM(G)`: `range(addHomToHQM G) = ker(hqmDefectMap G)`. -/
theorem range_addHomToHQM_eq_ker_hqmDefectMap :
    LinearMap.range (addHomToHQM G) = LinearMap.ker (hqmDefectMap G) := by
  ext φ; rw [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨by rintro ⟨ψ, rfl⟩; exact hqmDefectMap_addHomToHQM ψ, fun hker ↦ ?_⟩
  rw [hqmDefectMap_apply, quasimorphismDefectMap_apply, boundedCohomologyπ_eq_zero_iff,
    coe_quasimorphismCocycle_apply, mem_boundedCoboundaries_succ_iff] at hker
  rcases hker with ⟨b, hb⟩
  let ψ : Additive G →+ ℝ := Group.addMonoidHomOfMapMul (fun g ↦ φ.1 g - b ![g]) fun x y ↦ by
    have hxy := (boundedD_one_apply (Representation.trivial ℝ G ℝ) b ![x, y]).symm.trans
      ((congr_arg (fun c : ℓ^∞(Fin 2 → G, ℝ) ↦ c ![x, y]) hb).trans
        (quasimorphismCoboundary_apply (hqmToQM G φ) ![x, y]))
    rw [Representation.isTrivial_apply] at hxy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      coe_hqmToQM_apply] at hxy; linarith
  refine ⟨ψ, Subtype.ext (φ.2.homogenizeQuasimorphism_eq.symm.trans
    ((φ.2.1.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism
      (Group.isHomogeneousQuasimorphism_of_addMonoidHom ψ).1).mp ⟨‖b‖, fun g ↦ ?_⟩).symm).symm⟩
  rw [show (fun x ↦ ψ (Additive.ofMul x)) g - φ.1 g = -b ![g] by
    change (φ.1 g - b ![g]) - φ.1 g = -b ![g]; ring, abs_neg, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero b ![g]

/-- `Function.Exact` form of exactness at `HQM(G)`. -/
theorem exact_addHomToHQM_hqmDefectMap : Function.Exact (addHomToHQM G) (hqmDefectMap G) :=
  LinearMap.exact_iff.mpr range_addHomToHQM_eq_ker_hqmDefectMap.symm

/-- Upper Gromov seminorm bound `‖δ_hqm(φ)‖_∞ ≤ def(φ)` for all `φ ∈ HQM(G)`. -/
theorem gromovSeminorm_hqmDefectMap_le (φ : Group.homogeneousQuasimorphismSubmodule G) :
    gromovSeminorm (hqmDefectMap G φ) ≤ Group.quasimorphismDefect φ.1 :=
  (gromovSeminorm_le_norm (quasimorphismCocycle G (hqmToQM G φ))).trans_eq
    (norm_quasimorphismCoboundary_eq_defect (hqmToQM G φ))

/-- Lower Gromov seminorm bound `(1 / 2) * def(φ) ≤ ‖δ_hqm(φ)‖_∞` for `φ ∈ HQM(G)`. -/
theorem half_defect_le_gromovSeminorm_hqmDefectMap
    (φ : Group.homogeneousQuasimorphismSubmodule G) :
    (1 / 2 : ℝ) * Group.quasimorphismDefect φ.1 ≤ gromovSeminorm (hqmDefectMap G φ) := by
  rw [hqmDefectMap_apply, quasimorphismDefectMap_apply, le_gromovSeminorm_iff]; intro w hw
  rw [boundedCohomologyπ_eq_iff, coe_quasimorphismCocycle_apply,
    mem_boundedCoboundaries_succ_iff] at hw
  rcases hw with ⟨b, hb⟩; let f : G → ℝ := fun g ↦ φ.1 g + b ![g]
  have hf_with : Group.IsQuasimorphismWith ‖w.1‖ f := ⟨norm_nonneg w.1, fun x y ↦ by
    have hxy := (boundedD_one_apply (Representation.trivial ℝ G ℝ) b ![x, y]).symm.trans
      (congr_arg (fun c : ℓ^∞(Fin 2 → G, ℝ) ↦ c ![x, y]) hb)
    rw [Representation.isTrivial_apply, lp.coeFn_sub, Pi.sub_apply,
      quasimorphismCoboundary_apply] at hxy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      coe_hqmToQM_apply] at hxy
    rw [show f (x * y) - f x - f y = -w.1 ![x, y] by dsimp only [f]; linarith,
      abs_neg, ← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero w.1 ![x, y]⟩
  have hf_qm : Group.IsQuasimorphism f := hf_with.isQuasimorphism
  have hf_def : Group.quasimorphismDefect f ≤ ‖w.1‖ :=
    (hf_qm.quasimorphismDefect_le_iff (norm_nonneg w.1)).mpr hf_with
  have hhom_eq : φ.1 = Group.homogenizeQuasimorphism f :=
    (hf_qm.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism φ.2).mp ⟨‖b‖, fun g ↦ by
      rw [show φ.1 g - f g = -b ![g] by dsimp only [f]; ring, abs_neg, ← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero b ![g]⟩
  linarith [show Group.quasimorphismDefect φ.1 ≤ 2 * Group.quasimorphismDefect f by
    rw [hhom_eq]; exact Group.quasimorphismDefect_homogenizeQuasimorphism_le f]

/-- On `range(hqmDefectMap G) ⊆ H_b^2(G; ℝ)`, `gromovSeminorm α = 0 ↔ α = 0`. -/
theorem gromovSeminorm_eq_zero_iff_of_mem_range_hqmDefectMap
    {α : BoundedCohomology (Representation.trivial ℝ G ℝ) 2}
    (hα : α ∈ LinearMap.range (hqmDefectMap G)) : gromovSeminorm α = 0 ↔ α = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ gromovSeminorm_zero⟩; rcases hα with ⟨φ, rfl⟩
  have hlow := half_defect_le_gromovSeminorm_hqmDefectMap φ; rw [h0] at hlow
  have hdef0 : Group.quasimorphismDefect φ.1 = 0 :=
    le_antisymm (by linarith) (Group.quasimorphismDefect_nonneg φ.1)
  have hmem : φ ∈ LinearMap.range (addHomToHQM G) :=
    ⟨Group.addMonoidHomOfMapMul φ.1 (φ.2.1.quasimorphismDefect_eq_zero_iff.mp hdef0),
      Subtype.ext rfl⟩
  rwa [range_addHomToHQM_eq_ker_hqmDefectMap] at hmem
end DefectSequence

section ExactAtH2
variable (G : Type) [Group G]

/-- The degree-`2` comparison map vanishes on the image of `quasimorphismDefectMap G`. -/
@[simp] theorem comparisonMap_quasimorphismDefectMap (f : Group.quasimorphismSubmodule G) :
    comparisonMap (Representation.trivial ℝ G ℝ) 2 (quasimorphismDefectMap G f) = 0 := by
  rw [quasimorphismDefectMap_apply, comparisonMap_two_boundedCohomologyπ_eq_zero_iff]
  exact ⟨f.1, fun x y ↦ by
    rw [Representation.isTrivial_apply]; exact quasimorphismCoboundary_apply f ![x, y]⟩

/-- The degree-`2` comparison map vanishes on the image of `hqmDefectMap G`. -/
@[simp] theorem comparisonMap_hqmDefectMap (φ : Group.homogeneousQuasimorphismSubmodule G) :
    comparisonMap (Representation.trivial ℝ G ℝ) 2 (hqmDefectMap G φ) = 0 :=
  comparisonMap_quasimorphismDefectMap G (hqmToQM G φ)

/-- Exactness at `H_b^2(G; ℝ)`: `range(hqmDefectMap G) = ker(comp^2)`. -/
theorem range_hqmDefectMap_eq_ker_comparisonMap :
    LinearMap.range (hqmDefectMap G) =
      LinearMap.ker (comparisonMap (Representation.trivial ℝ G ℝ) 2) := by
  ext α; rw [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨by rintro ⟨φ, rfl⟩; exact comparisonMap_hqmDefectMap G φ, fun hker ↦ ?_⟩
  obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective (Representation.trivial ℝ G ℝ) 2 α
  rw [comparisonMap_two_boundedCohomologyπ_eq_zero_iff] at hker; rcases hker with ⟨f, hf⟩
  have hf_with : Group.IsQuasimorphismWith ‖z.1‖ f := ⟨norm_nonneg z.1, fun x y ↦ by
    have hxy := hf x y; rw [Representation.isTrivial_apply] at hxy
    rw [show f (x * y) - f x - f y = -z.1 ![x, y] by linarith, abs_neg, ← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z.1 ![x, y]⟩
  let fQM : Group.quasimorphismSubmodule G := ⟨f, hf_with.isQuasimorphism⟩
  have hz_eq : z = quasimorphismCocycle G fQM := by
    ext g; rw [show g = ![g 0, g 1] by ext i; fin_cases i <;> rfl,
      hf (g 0) (g 1), Representation.isTrivial_apply]
    exact (quasimorphismCoboundary_apply fQM ![g 0, g 1]).symm
  exact ⟨Group.homogenizeLinearMap G fQM, by
    rw [hqmDefectMap_homogenizeLinearMap, quasimorphismDefectMap_apply, hz_eq]⟩

/-- `Function.Exact` form of exactness at `H_b^2(G; ℝ)`. -/
theorem exact_hqmDefectMap_comparisonMap :
    Function.Exact (hqmDefectMap G) (comparisonMap (Representation.trivial ℝ G ℝ) 2) :=
  LinearMap.exact_iff.mpr (range_hqmDefectMap_eq_ker_comparisonMap G).symm

/-- Canonical `ℝ`-linear isomorphism `HQM(G) / Hom(G, ℝ) ≃ₗ[ℝ] ker(comp^2)`. -/
noncomputable def hqmQuotientEquivKerComparison :
    (Group.homogeneousQuasimorphismSubmodule G ⧸ LinearMap.range (addHomToHQM G)) ≃ₗ[ℝ]
      LinearMap.ker (comparisonMap (Representation.trivial ℝ G ℝ) 2) :=
  (Submodule.quotEquivOfEq _ _ range_addHomToHQM_eq_ker_hqmDefectMap).trans
    ((hqmDefectMap G).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (range_hqmDefectMap_eq_ker_comparisonMap G)))

/-- Definitional unfolding of `hqmQuotientEquivKerComparison`. -/
theorem hqmQuotientEquivKerComparison_def : hqmQuotientEquivKerComparison G =
    (Submodule.quotEquivOfEq _ _ range_addHomToHQM_eq_ker_hqmDefectMap).trans
      ((hqmDefectMap G).quotKerEquivRange.trans
        (LinearEquiv.ofEq _ _ (range_hqmDefectMap_eq_ker_comparisonMap G))) := rfl

/-- Evaluation of `hqmQuotientEquivKerComparison G` on a coset `Submodule.Quotient.mk φ` recovers
`hqmDefectMap G φ`. -/
@[simp, grind =] theorem coe_hqmQuotientEquivKerComparison_mk
    (φ : Group.homogeneousQuasimorphismSubmodule G) :
    (hqmQuotientEquivKerComparison G (Submodule.Quotient.mk φ) :
      BoundedCohomology (Representation.trivial ℝ G ℝ) 2) = hqmDefectMap G φ := rfl

/-- On `ker(comparisonMap (Representation.trivial ℝ G ℝ) 2)`, `gromovSeminorm α = 0 ↔ α = 0`. -/
theorem gromovSeminorm_eq_zero_iff_of_mem_ker_comparisonMap
    {α : BoundedCohomology (Representation.trivial ℝ G ℝ) 2}
    (hα : α ∈ LinearMap.ker (comparisonMap (Representation.trivial ℝ G ℝ) 2)) :
    gromovSeminorm α = 0 ↔ α = 0 := by
  rw [← range_hqmDefectMap_eq_ker_comparisonMap G] at hα
  exact gromovSeminorm_eq_zero_iff_of_mem_range_hqmDefectMap hα
end ExactAtH2

section FreeGroupNontrivial
variable {α : Type*}

/-- Homogenized two-letter Brooks quasimorphism `H̄_{a b}` bundled in `HQM(FreeGroup α)`. -/
noncomputable def brooksPairHQM (a b : α) :
    Group.homogeneousQuasimorphismSubmodule (FreeGroup α) :=
  Group.homogenizeLinearMap (FreeGroup α)
    ⟨FreeGroup.brooksPair a b, FreeGroup.isQuasimorphism_brooksPair a b⟩

/-- Definitional unfolding of `brooksPairHQM`. -/
theorem brooksPairHQM_def (a b : α) : brooksPairHQM a b = Group.homogenizeLinearMap (FreeGroup α)
    ⟨FreeGroup.brooksPair a b, FreeGroup.isQuasimorphism_brooksPair a b⟩ := rfl

/-- The underlying function of `brooksPairHQM a b` is
`Group.homogenizeQuasimorphism (FreeGroup.brooksPair a b)`. -/
@[simp, grind =] theorem coe_brooksPairHQM_apply (a b : α) :
    (brooksPairHQM a b : FreeGroup α → ℝ) =
      Group.homogenizeQuasimorphism (FreeGroup.brooksPair a b) := rfl

/-- For `a ≠ b` in `α`, `1 ≤ def(H̄_{a b})`. -/
theorem one_le_quasimorphismDefect_brooksPairHQM {a b : α} (hab : a ≠ b) :
    1 ≤ Group.quasimorphismDefect (brooksPairHQM a b).1 := by
  have hlow := (brooksPairHQM a b).2.1.abs_map_mul_sub_le (FreeGroup.of a) (FreeGroup.of b)
  rw [coe_brooksPairHQM_apply, FreeGroup.homogenize_brooksPair_mul hab,
    FreeGroup.homogenize_brooksPair_of_left hab, FreeGroup.homogenize_brooksPair_of_right hab]
    at hlow
  norm_num at hlow; exact hlow

/-- For `a ≠ b`, `1 / 2 ≤ gromovSeminorm (hqmDefectMap (FreeGroup α) (brooksPairHQM a b))`. -/
theorem half_le_gromovSeminorm_hqmDefectMap_brooksPair {a b : α} (hab : a ≠ b) :
    (1 / 2 : ℝ) ≤ gromovSeminorm (hqmDefectMap (FreeGroup α) (brooksPairHQM a b)) := by
  linarith [one_le_quasimorphismDefect_brooksPairHQM hab,
    half_defect_le_gromovSeminorm_hqmDefectMap (brooksPairHQM a b)]

/-- For `a ≠ b`, `δ_hqm(H̄_{a b}) ≠ 0` in `H_b^2(FreeGroup α; ℝ)`. -/
theorem hqmDefectMap_brooksPair_ne_zero {a b : α} (hab : a ≠ b) :
    hqmDefectMap (FreeGroup α) (brooksPairHQM a b) ≠ 0 := fun h0 ↦ by
  have hle := half_le_gromovSeminorm_hqmDefectMap_brooksPair hab
  rw [h0, gromovSeminorm_zero] at hle; norm_num at hle

/-- Whenever `α` is nontrivial, `H_b^2(FreeGroup α; ℝ)` is nontrivial. -/
theorem nontrivial_boundedCohomology_two_freeGroup [Nontrivial α] :
    Nontrivial (BoundedCohomology (Representation.trivial ℝ (FreeGroup α) ℝ) 2) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  ⟨hqmDefectMap (FreeGroup α) (brooksPairHQM a b), 0, hqmDefectMap_brooksPair_ne_zero hab⟩

/-- Nontriviality instance on `H_b^2(FreeGroup α; ℝ)` for `[Nontrivial α]`. -/
instance instNontrivialBoundedCohomologyTwoFreeGroup [Nontrivial α] :
    Nontrivial (BoundedCohomology (Representation.trivial ℝ (FreeGroup α) ℝ) 2) :=
  nontrivial_boundedCohomology_two_freeGroup

/-- For `β : Type` and `a ≠ b`, `δ_hqm(H̄_{a b})` lies in `ker(comp^2)` and is nonzero. -/
theorem hqmDefectMap_brooksPair_mem_ker_comparisonMap {β : Type} {a b : β} (hab : a ≠ b) :
    hqmDefectMap (FreeGroup β) (brooksPairHQM a b) ∈
      LinearMap.ker (comparisonMap (Representation.trivial ℝ (FreeGroup β) ℝ) 2) ∧
    hqmDefectMap (FreeGroup β) (brooksPairHQM a b) ≠ 0 :=
  ⟨comparisonMap_hqmDefectMap (FreeGroup β) (brooksPairHQM a b),
    hqmDefectMap_brooksPair_ne_zero hab⟩
end FreeGroupNontrivial

/-! ### 3. Johnson–Trauber–Gromov Vanishing on Discrete Amenable Groups -/

section DiscreteSliceHelpers
variable {G : Type*} [TopologicalSpace G] [DiscreteTopology G]

/-- Last-coordinate slice `c ↦ (g ↦ c (Fin.snoc y g))` as a linear map into `G →ᵇ ℝ`. -/
noncomputable def sliceToBCF {n : ℕ} (y : Fin n → G) :
    ℓ^∞(Fin (n + 1) → G, ℝ) →ₗ[ℝ] (G →ᵇ ℝ) where
  toFun c := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun g : G ↦ c (Fin.snoc y g)) ‖c‖
    (fun g ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero c (Fin.snoc y g))
  map_add' _ _ := by ext g; simp
  map_smul' _ _ := by ext g; simp

/-- Pointwise evaluation of `sliceToBCF y c` at `g` returns `c (Fin.snoc y g)`. -/
@[simp, grind =] theorem sliceToBCF_apply {n : ℕ} (y : Fin n → G)
    (c : ℓ^∞(Fin (n + 1) → G, ℝ)) (g : G) : sliceToBCF y c g = c (Fin.snoc y g) := by
  simp [sliceToBCF]
end DiscreteSliceHelpers

section ContractingHomotopy
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Last-coordinate slice `c ↦ (g ↦ c (Fin.snoc y g))` valued in `TauCeti.UCB G`. -/
noncomputable def sliceToUCB {n : ℕ} (y : Fin n → G) :
    ℓ^∞(Fin (n + 1) → G, ℝ) →ₗ[ℝ] TauCeti.UCB G :=
  (TauCeti.UCB.discreteAlgEquiv G).symm.toLinearMap.comp (sliceToBCF y)

/-- Definitional unfolding of `sliceToUCB`. -/
theorem sliceToUCB_def {n : ℕ} (y : Fin n → G) (c : ℓ^∞(Fin (n + 1) → G, ℝ)) :
    sliceToUCB y c = (TauCeti.UCB.discreteAlgEquiv G).symm (sliceToBCF y c) := rfl

/-- Pointwise evaluation of `sliceToUCB y c` at `g` returns `c (Fin.snoc y g)`. -/
@[simp, grind =] theorem sliceToUCB_apply {n : ℕ} (y : Fin n → G)
    (c : ℓ^∞(Fin (n + 1) → G, ℝ)) (g : G) :
    (sliceToUCB y c : G →ᵇ ℝ) g = c (Fin.snoc y g) := by
  rw [← TauCeti.UCB.discreteAlgEquiv_apply, sliceToUCB]; simp

/-- Pointwise bound `‖m (sliceToUCB y c)‖ ≤ ‖c‖` for any `m : TauCeti.Mean G`. -/
theorem norm_mean_sliceToUCB_le (m : TauCeti.Mean G) {n : ℕ} (y : Fin n → G)
    (c : ℓ^∞(Fin (n + 1) → G, ℝ)) : ‖m (sliceToUCB y c)‖ ≤ ‖c‖ := by
  rw [Real.norm_eq_abs]; refine (m.abs_apply_le_norm _).trans ?_
  rw [← (TauCeti.UCB.discreteLinearIsometryEquiv G).norm_map (sliceToUCB y c),
    TauCeti.UCB.discreteLinearIsometryEquiv_apply, ← TauCeti.UCB.discreteAlgEquiv_apply,
    sliceToUCB, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg c)).mpr fun g ↦ by
    rw [sliceToBCF_apply]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero c (Fin.snoc y g)

/-- Bounded contracting homotopy operator `h_n : C_b^{n+1}(G; ℝ) →ₗ[ℝ] C_b^n(G; ℝ)` induced by
`m : TauCeti.Mean G`, averaging over the last coordinate `(h_n c)(y) = m(g ↦ c(y, g))`. -/
noncomputable def meanContractingHomotopy (m : TauCeti.Mean G) (n : ℕ) :
    ℓ^∞(Fin (n + 1) → G, ℝ) →ₗ[ℝ] ℓ^∞(Fin n → G, ℝ) where
  toFun c := BoundedCochain.ofBound (fun y ↦ m (sliceToUCB y c)) ‖c‖ (norm_nonneg c)
    (fun y ↦ norm_mean_sliceToUCB_le m y c)
  map_add' _ _ := by
    ext y; simp only [BoundedCochain.ofBound_apply, lp.coeFn_add, Pi.add_apply, map_add]
  map_smul' _ _ := by
    ext y; simp only [BoundedCochain.ofBound_apply, lp.coeFn_smul, Pi.smul_apply, map_smul,
      RingHom.id_apply]

/-- Definitional unfolding of the underlying function of `meanContractingHomotopy m n c`. -/
theorem meanContractingHomotopy_def (m : TauCeti.Mean G) (n : ℕ) (c : ℓ^∞(Fin (n + 1) → G, ℝ)) :
    (meanContractingHomotopy m n c : (Fin n → G) → ℝ) = fun y ↦ m (sliceToUCB y c) := rfl

/-- Pointwise evaluation of `meanContractingHomotopy m n c` at `y`. -/
@[simp, grind =] theorem meanContractingHomotopy_apply (m : TauCeti.Mean G) (n : ℕ)
    (c : ℓ^∞(Fin (n + 1) → G, ℝ)) (y : Fin n → G) :
    meanContractingHomotopy m n c y = m (sliceToUCB y c) := rfl

/-- Supremum-norm bound `‖h_n c‖_∞ ≤ ‖c‖_∞` for `meanContractingHomotopy m n`. -/
theorem norm_meanContractingHomotopy_le (m : TauCeti.Mean G) (n : ℕ)
    (c : ℓ^∞(Fin (n + 1) → G, ℝ)) : ‖meanContractingHomotopy m n c‖ ≤ ‖c‖ :=
  BoundedCochain.norm_ofBound_le _ _ (norm_nonneg c) (fun y ↦ norm_mean_sliceToUCB_le m y c)

/-- In degree `0` with trivial real action, `h_0(d_b^0 v) = 0`. -/
@[simp] theorem meanContractingHomotopy_boundedD_zero (m : TauCeti.Mean G)
    (v : ℓ^∞(Fin 0 → G, ℝ)) :
    meanContractingHomotopy m 0 (boundedD (Representation.trivial ℝ G ℝ) 0 v) = 0 := by
  rw [show boundedD (Representation.trivial ℝ G ℝ) 0 v = 0 by
    ext g; rw [boundedD_zero_apply, Representation.isTrivial_apply, sub_self, lp.coeFn_zero,
      Pi.zero_apply], map_zero]

/-- Contracting homotopy identity `h_{n+1}(d_b^{n+1} c) - d_b^n(h_n c) = (-1)^n • c` for any
left-invariant mean `m` on discrete `G` (absorbing `g ↦ c(y_0, ..., y_{n-1}, y_n * g)`). -/
theorem meanContractingHomotopy_boundedD_sub {m : TauCeti.Mean G} (hm : m.IsLeftInvariant)
    (n : ℕ) (c : ℓ^∞(Fin (n + 1) → G, ℝ)) :
    meanContractingHomotopy m (n + 1) (boundedD (Representation.trivial ℝ G ℝ) (n + 1) c) -
      boundedD (Representation.trivial ℝ G ℝ) n (meanContractingHomotopy m n c) =
      (-1 : ℝ) ^ n • c := by
  ext y; rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    meanContractingHomotopy_apply, boundedD_apply, Representation.isTrivial_apply]
  have hslice_eq : sliceToUCB y (boundedD (Representation.trivial ℝ G ℝ) (n + 1) c) =
      sliceToUCB (fun i ↦ y i.succ) c +
        (∑ j : Fin n, (-1 : ℝ) ^ ((j : ℕ) + 1) •
          sliceToUCB (Fin.contractNth j.castSucc (· * ·) y) c) +
        (-1 : ℝ) ^ (n + 1) •
          TauCeti.UCB.leftTranslation (y (Fin.last n))⁻¹ (sliceToUCB (Fin.init y) c) +
        algebraMap ℝ (TauCeti.UCB G) ((-1 : ℝ) ^ (n + 2) * c y) := by
    apply TauCeti.UCB.ext; intro g
    rw [← TauCeti.Mean.eval_apply g, ← TauCeti.Mean.eval_apply g,
      map_add, map_add, map_add, map_sum, map_smul, TauCeti.Mean.map_algebraMap]
    simp only [TauCeti.Mean.eval_apply, map_smul, smul_eq_mul, sliceToUCB_apply,
      TauCeti.UCB.leftTranslation_apply, inv_inv, boundedD_apply, Representation.isTrivial_apply]
    rw [Fin.sum_univ_castSucc (n := n + 1), Fin.sum_univ_castSucc (n := n)]
    have htail : c (fun i : Fin (n + 1) ↦ (Fin.snoc y g : Fin (n + 2) → G) i.succ) =
        c (Fin.snoc (fun i ↦ y i.succ) g) := congr_arg c (Fin.tail_snoc y g)
    have hsum_eq : (∑ j : Fin n, (-1 : ℝ) ^ ((j.castSucc.castSucc : ℕ) + 1) *
        c (Fin.contractNth j.castSucc.castSucc (· * ·) (Fin.snoc y g))) =
        ∑ j : Fin n, (-1 : ℝ) ^ ((j : ℕ) + 1) *
          c (Fin.snoc (Fin.contractNth j.castSucc (· * ·) y) g) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.contractNth_castSucc_castSucc_snoc]; simp [Fin.val_castSucc]
    have hlast1 : c (Fin.contractNth (Fin.last n).castSucc (· * ·) (Fin.snoc y g)) =
        c (Fin.snoc (Fin.init y) (y (Fin.last n) * g)) :=
      congr_arg c (Fin.contractNth_castSucc_last_snoc _ y g)
    have hlast2 : c (Fin.contractNth (Fin.last (n + 1)) (· * ·) (Fin.snoc y g)) = c y := by
      rw [Fin.contractNth_last, Fin.init_snoc]
    rw [htail, hsum_eq, hlast1, hlast2]; simp only [Fin.val_castSucc, Fin.val_last]; ring
  rw [hslice_eq, map_add, map_add, map_add, map_sum, map_smul, hm.apply_leftTranslation,
    m.map_algebraMap, Fin.sum_univ_castSucc (n := n)]
  simp only [map_smul, meanContractingHomotopy_apply, Fin.contractNth_last, Fin.val_castSucc,
    Fin.val_last, smul_eq_mul]
  rw [show (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n by rw [pow_add]; norm_num]; ring

/-- Contracting homotopy identity for any bi-invariant mean `m` on discrete `G`. -/
theorem meanContractingHomotopy_boundedD_sub_of_isBiInvariant {m : TauCeti.Mean G}
    (hm : m.IsBiInvariant) (n : ℕ) (c : ℓ^∞(Fin (n + 1) → G, ℝ)) :
    meanContractingHomotopy m (n + 1) (boundedD (Representation.trivial ℝ G ℝ) (n + 1) c) -
      boundedD (Representation.trivial ℝ G ℝ) n (meanContractingHomotopy m n c) =
      (-1 : ℝ) ^ n • c :=
  meanContractingHomotopy_boundedD_sub hm.isLeftInvariant n c

/-- Inverted-mean contracting homotopy operator averaging `g ↦ c (Fin.snoc y g⁻¹)` against `m`. -/
noncomputable def invMeanContractingHomotopy (m : TauCeti.Mean G) (n : ℕ) :
    ℓ^∞(Fin (n + 1) → G, ℝ) →ₗ[ℝ] ℓ^∞(Fin n → G, ℝ) :=
  meanContractingHomotopy (m.invOfEq TauCeti.ucb_eq_rightUcb_of_discreteTopology) n

/-- Definitional unfolding of `invMeanContractingHomotopy`. -/
theorem invMeanContractingHomotopy_def (m : TauCeti.Mean G) (n : ℕ) :
    invMeanContractingHomotopy m n =
      meanContractingHomotopy (m.invOfEq TauCeti.ucb_eq_rightUcb_of_discreteTopology) n := rfl

/-- Pointwise evaluation of `invMeanContractingHomotopy m n c` at `y`. -/
@[simp, grind =] theorem invMeanContractingHomotopy_apply (m : TauCeti.Mean G) (n : ℕ)
    (c : ℓ^∞(Fin (n + 1) → G, ℝ)) (y : Fin n → G) :
    invMeanContractingHomotopy m n c y =
      m (TauCeti.UCB.invAlgEquivOfEq TauCeti.ucb_eq_rightUcb_of_discreteTopology
        (sliceToUCB y c)) := by
  rw [invMeanContractingHomotopy_def, meanContractingHomotopy_apply, TauCeti.Mean.invOfEq_apply]

/-- Supremum-norm contractivity `‖invMeanContractingHomotopy m n c‖_∞ ≤ ‖c‖_∞`. -/
theorem norm_invMeanContractingHomotopy_le (m : TauCeti.Mean G) (n : ℕ)
    (c : ℓ^∞(Fin (n + 1) → G, ℝ)) : ‖invMeanContractingHomotopy m n c‖ ≤ ‖c‖ :=
  norm_meanContractingHomotopy_le _ n c

/-- In degree `0` with trivial real action, `invMeanContractingHomotopy m 0 (d_b^0 v) = 0`. -/
@[simp] theorem invMeanContractingHomotopy_boundedD_zero (m : TauCeti.Mean G)
    (v : ℓ^∞(Fin 0 → G, ℝ)) :
    invMeanContractingHomotopy m 0 (boundedD (Representation.trivial ℝ G ℝ) 0 v) = 0 :=
  meanContractingHomotopy_boundedD_zero _ v

/-- Contracting homotopy identity for every right-invariant mean `m` via inversion. -/
theorem invMeanContractingHomotopy_boundedD_sub {m : TauCeti.Mean G} (hm : m.IsRightInvariant)
    (n : ℕ) (c : ℓ^∞(Fin (n + 1) → G, ℝ)) :
    invMeanContractingHomotopy m (n + 1) (boundedD (Representation.trivial ℝ G ℝ) (n + 1) c) -
      boundedD (Representation.trivial ℝ G ℝ) n (invMeanContractingHomotopy m n c) =
      (-1 : ℝ) ^ n • c :=
  meanContractingHomotopy_boundedD_sub
    (hm.isLeftInvariant_invOfEq TauCeti.ucb_eq_rightUcb_of_discreteTopology) n c

/-- Explicit primitive formula `d_b^n ((-1)^{n+1} • h_n z) = z` for any bounded `(n + 1)`-cocycle
`z` and left-invariant mean `m` on discrete `G`. -/
theorem boundedD_neg_one_pow_smul_meanContractingHomotopy {m : TauCeti.Mean G}
    (hm : m.IsLeftInvariant) (n : ℕ) {z : ℓ^∞(Fin (n + 1) → G, ℝ)}
    (hz : z ∈ boundedCocycles (Representation.trivial ℝ G ℝ) (n + 1)) :
    boundedD (Representation.trivial ℝ G ℝ) n
      ((-1 : ℝ) ^ (n + 1) • meanContractingHomotopy m n z) = z := by
  have hsub := meanContractingHomotopy_boundedD_sub hm n z
  rw [mem_boundedCocycles_iff.mp hz, map_zero, zero_sub] at hsub
  have hneg := congr_arg (fun w ↦ (-1 : ℝ) ^ (n + 1) • w) hsub
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨n, by ring⟩
  rw [smul_neg, smul_smul, hsign, neg_one_smul] at hneg
  rw [map_smul]; exact neg_inj.mp hneg

/-- Norm bound `‖(-1)^{n+1} • h_n z‖_∞ ≤ ‖z‖_∞` for the contracting-homotopy primitive. -/
theorem norm_neg_one_pow_smul_meanContractingHomotopy_le (m : TauCeti.Mean G) (n : ℕ)
    (z : ℓ^∞(Fin (n + 1) → G, ℝ)) :
    ‖(-1 : ℝ) ^ (n + 1) • meanContractingHomotopy m n z‖ ≤ ‖z‖ := by
  rw [norm_smul, show ‖(-1 : ℝ) ^ (n + 1)‖ = 1 by simp, one_mul]
  exact norm_meanContractingHomotopy_le m n z
end ContractingHomotopy

section RightInvariantCounterexample
private def intUnitsToMulAut : ℤˣ →* MulAut (Multiplicative ℤ) where
  toFun u :=
    { toFun x := x ^ (u : ℤ), invFun x := x ^ (u : ℤ)
      left_inv x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      right_inv x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      map_mul' x y := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp [mul_comm] }
  map_one' := by ext x; simp
  map_mul' u v := by
    ext x; rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp

private abbrev InfDihedral := Multiplicative ℤ ⋊[intUnitsToMulAut] ℤˣ

private lemma exists_nonnegRay_leftInvariant_mean (tZ : TopologicalSpace (Multiplicative ℤ))
    (hdZ : @DiscreteTopology (Multiplicative ℤ) tZ) :
    let _ := tZ; let _ := hdZ
    ∃ B : TauCeti.Mean (Multiplicative ℤ), B.IsLeftInvariant ∧
      ∀ f : TauCeti.UCB (Multiplicative ℤ),
        (∀ k : ℤ, 0 ≤ k → (f : Multiplicative ℤ →ᵇ ℝ) (Multiplicative.ofAdd k) = 1) → B f = 1 := by
  let _ := tZ; let _ := hdZ
  let F : ℕ → Finset (Multiplicative ℤ) := fun N ↦ (Icc (0 : ℤ) N).image Multiplicative.ofAdd
  have hne : ∀ N, (F N).Nonempty := fun N ↦ (nonempty_Icc.mpr (Int.natCast_nonneg N)).image _
  have hlim_card : ∀ g : Multiplicative ℤ,
      Tendsto (fun N ↦ (#((g • F N) ∆ F N) : ℝ) / #(F N)) atTop (𝓝 0) := fun g ↦ by
    have htr : ∀ N : ℕ, g • F N =
        ((Icc (0 : ℤ) N).image (g.toAdd + ·)).image Multiplicative.ofAdd := fun N ↦ by
      simp only [F, smul_finset_def, image_image, smul_eq_mul]
      exact congrArg (fun φ ↦ (Icc 0 (N : ℤ)).image φ)
        (funext fun x ↦ by simp only [Function.comp_apply, ofAdd_add, ofAdd_toAdd])
    simpa only [htr, F, ← image_symmDiff _ _ Multiplicative.ofAdd.injective,
      card_image_of_injective _ Multiplicative.ofAdd.injective] using
      Int.tendsto_card_image_add_left_Icc_symmDiff_div_card g.toAdd
  obtain ⟨B, hcl, hB_inv⟩ := TauCeti.Mean.exists_mapClusterPt_isLeftInvariant (l := atTop)
    (ms := fun N ↦ TauCeti.Mean.average (F N) (hne N)) fun g f ↦
      squeeze_zero_norm (fun N ↦ by
        simpa only [Real.norm_eq_abs, mul_div_assoc] using
          TauCeti.Mean.abs_average_leftTranslation_sub_le (hne N) g f)
        (by simpa using (hlim_card g⁻¹).const_mul ‖f‖)
  refine ⟨B, hB_inv, fun f hf1 ↦ ?_⟩
  have hconst : ∀ N : ℕ, TauCeti.Mean.average (F N) (hne N) f = 1 := fun N ↦ by
    rw [TauCeti.Mean.average_apply_eq_sum_div_card]
    have hpt : ∀ x ∈ F N, (f : Multiplicative ℤ →ᵇ ℝ) x = 1 := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨k, hk, rfl⟩; exact hf1 k (mem_Icc.mp hk).1
    rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, mul_one,
      div_self (Nat.cast_ne_zero.mpr (hne N).card_pos.ne')]
  have htend : Tendsto (fun N : ℕ ↦ TauCeti.Mean.average (F N) (hne N) f) atTop (𝓝 1) := by
    simpa only [hconst] using tendsto_const_nhds
  exact eq_of_nhds_neBot (ClusterPt.mono
    (MapClusterPt.continuousAt_comp (continuous_eval_const f).continuousAt hcl) htend).neBot

private lemma dihedral_rightMul_eq (g : InfDihedral) (x : Multiplicative ℤ) :
    (g.right = 1 → (⟨x, 1⟩ * g : InfDihedral) = ⟨g.left * x, 1⟩ ∧
      (⟨x, -1⟩ * g : InfDihedral) = ⟨g.left⁻¹ * x, -1⟩) ∧
    (g.right = -1 → (⟨x, 1⟩ * g : InfDihedral) = ⟨g.left * x, -1⟩ ∧
      (⟨x, -1⟩ * g : InfDihedral) = ⟨g.left⁻¹ * x, 1⟩) := by
  have hl1 : (⟨x, 1⟩ * g : InfDihedral).left = g.left * x := by
    rw [SemidirectProduct.mul_left, map_one, MulAut.one_apply, mul_comm]
  have hl2 : (⟨x, -1⟩ * g : InfDihedral).left = g.left⁻¹ * x := by
    rw [SemidirectProduct.mul_left]
    change x * g.left ^ ((-1 : ℤˣ) : ℤ) = g.left⁻¹ * x; simp [mul_comm]
  refine ⟨fun hs ↦ ⟨?_, ?_⟩, fun hs ↦ ⟨?_, ?_⟩⟩ <;> apply SemidirectProduct.ext <;>
    first | exact hl1 | exact hl2 | (rw [SemidirectProduct.mul_right, hs]; rfl)

/-- Counterexample on discrete amenable `Multiplicative ℤ ⋊ ℤˣ`: there exists a right-invariant
mean `m` (`m.IsRightInvariant`) on a discrete amenable group `G` and a bounded `1`-cochain `c` for
which uninverted `meanContractingHomotopy m` fails the contracting homotopy equation at `n = 0`. -/
theorem exists_rightInvariant_not_meanContractingHomotopy_boundedD_sub :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : DiscreteTopology G)
      (_ : TauCeti.Amenable G) (m : TauCeti.Mean G) (c : ℓ^∞(Fin 1 → G, ℝ)),
      m.IsRightInvariant ∧
      meanContractingHomotopy m 1 (boundedD (Representation.trivial ℝ G ℝ) 1 c) -
        boundedD (Representation.trivial ℝ G ℝ) 0 (meanContractingHomotopy m 0 c) ≠
        (-1 : ℝ) ^ 0 • c := by
  let tZ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have hdZ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  let tD : TopologicalSpace InfDihedral := ⊥; have hdD : DiscreteTopology InfDihedral := ⟨rfl⟩
  obtain ⟨B, hB_inv, hB1⟩ := exists_nonnegRay_leftInvariant_mean tZ hdZ
  let r : ℤˣ → Multiplicative ℤ → InfDihedral := fun u x ↦ ⟨x, u⟩
  let pbMean : ℤˣ → TauCeti.Mean InfDihedral := fun u ↦ TauCeti.Mean.mk₀
    (B.toPositiveLinearMap.toLinearMap ∘ₗ
      (TauCeti.UCB.compRightAlgHomOfDiscrete (r u)).toLinearMap)
    (fun f hf ↦ by
      have hpos : 0 ≤ TauCeti.UCB.compRightAlgHomOfDiscrete (r u) f := by
        simpa only [map_zero] using TauCeti.UCB.monotone_compRightAlgHomOfDiscrete (r u) hf
      exact map_nonneg B hpos) (by simp)
  let m : TauCeti.Mean InfDihedral := (pbMean 1).midpoint (pbMean (-1))
  have hpull : ∀ (u v : ℤˣ) (a : Multiplicative ℤ) (g : InfDihedral)
      (f : TauCeti.UCB InfDihedral), (∀ x, r u x * g = r v (a⁻¹ * x)) →
      TauCeti.UCB.compRightAlgHomOfDiscrete (r u) (TauCeti.UCB.rightTranslation g f) =
        TauCeti.UCB.leftTranslation a (TauCeti.UCB.compRightAlgHomOfDiscrete (r v) f) :=
    fun u v a g f hmul ↦ TauCeti.UCB.ext fun x ↦ by
      rw [TauCeti.UCB.compRightAlgHomOfDiscrete_apply, TauCeti.UCB.rightTranslation_apply,
        TauCeti.UCB.leftTranslation_apply, TauCeti.UCB.compRightAlgHomOfDiscrete_apply, hmul x]
  have hm_right : m.IsRightInvariant := TauCeti.Mean.isRightInvariant_iff.mpr fun g f ↦ by
    simp only [m, pbMean, TauCeti.Mean.midpoint_apply, TauCeti.Mean.mk₀_apply,
      LinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap, TauCeti.Mean.coe_toPositiveLinearMap,
      AlgHom.toLinearMap_apply]
    rcases Int.units_eq_one_or g.right with hs | hs
    · rw [hpull 1 1 g.left⁻¹ g f (fun x ↦ by simpa [r] using ((dihedral_rightMul_eq g x).1 hs).1),
        hpull (-1) (-1) g.left g f (fun x ↦ ((dihedral_rightMul_eq g x).1 hs).2),
        hB_inv.apply_leftTranslation, hB_inv.apply_leftTranslation]
    · rw [hpull 1 (-1) g.left⁻¹ g f
          (fun x ↦ by simpa [r] using ((dihedral_rightMul_eq g x).2 hs).1),
        hpull (-1) 1 g.left g f (fun x ↦ ((dihedral_rightMul_eq g x).2 hs).2),
        hB_inv.apply_leftTranslation, hB_inv.apply_leftTranslation, add_comm]
  let c : ℓ^∞(Fin 1 → InfDihedral, ℝ) :=
    BoundedCochain.ofBound (fun z ↦ if 0 ≤ (z 0).left.toAdd then (1 : ℝ) else 0) 1 zero_le_one
      (fun _ ↦ by split_ifs <;> norm_num)
  let y₀ : InfDihedral := ⟨Multiplicative.ofAdd (-1 : ℤ), -1⟩
  refine ⟨InfDihedral, inferInstance, tD, hdD,
    TauCeti.amenable_iff_exists_isRightInvariant.mpr ⟨m, hm_right⟩, m, c, hm_right, fun heq ↦ ?_⟩
  have hpt := congr_arg (fun w : ℓ^∞(Fin 1 → InfDihedral, ℝ) ↦ w ![y₀]) heq
  rw [lp.coeFn_sub, Pi.sub_apply, boundedD_zero_apply, Representation.isTrivial_apply, sub_self,
    sub_zero, pow_zero, one_smul, meanContractingHomotopy_apply] at hpt
  have cy0 : c ![y₀] = 0 := by simp [c, y₀]
  rw [cy0] at hpt
  let dc := sliceToUCB ![y₀] (boundedD (Representation.trivial ℝ InfDihedral ℝ) 1 c)
  have eval_ray : ∀ (u : ℤˣ) (k : ℤ), 0 ≤ k →
      (TauCeti.UCB.compRightAlgHomOfDiscrete (r u) dc :
        Multiplicative ℤ →ᵇ ℝ) (Multiplicative.ofAdd k) = 1 := fun u k hk ↦ by
    rw [TauCeti.UCB.compRightAlgHomOfDiscrete_apply, sliceToUCB_apply, boundedD_one_apply,
      Representation.isTrivial_apply,
      show Fin.snoc (α := fun _ ↦ InfDihedral) ![y₀] (r u (Multiplicative.ofAdd k)) 0 = y₀ by simp,
      show Fin.snoc (α := fun _ ↦ InfDihedral) ![y₀] (r u (Multiplicative.ofAdd k)) 1 =
        r u (Multiplicative.ofAdd k) by simp, cy0, add_zero]
    have hl2 : (y₀ * r u (Multiplicative.ofAdd k)).left.toAdd = -1 + -k := by
      change ((⟨Multiplicative.ofAdd (-1), -1⟩ : InfDihedral) *
        ⟨Multiplicative.ofAdd k, u⟩).left.toAdd = -1 + -k
      rw [SemidirectProduct.mul_left]
      change (Multiplicative.ofAdd (-1 : ℤ) *
        (Multiplicative.ofAdd k) ^ ((-1 : ℤˣ) : ℤ)).toAdd = -1 + -k; simp
    change (if 0 ≤ k then (1 : ℝ) else 0) -
      (if 0 ≤ (y₀ * r u (Multiplicative.ofAdd k)).left.toAdd then (1 : ℝ) else 0) = 1
    rw [hl2]; split_ifs with hneg <;> [omega; ring]
  have hm_dc : m dc = 1 := by
    simp only [m, pbMean, TauCeti.Mean.midpoint_apply, TauCeti.Mean.mk₀_apply,
      LinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap, TauCeti.Mean.coe_toPositiveLinearMap,
      AlgHom.toLinearMap_apply, hB1 _ (eval_ray 1), hB1 _ (eval_ray (-1))]
    norm_num
  exact one_ne_zero (hm_dc.symm.trans hpt)
end RightInvariantCounterexample

section AmenableVanishing
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]

/-- Quantitative Johnson–Trauber–Gromov primitive in degree `n + 1`: for any bounded `(n + 1)`-
cocycle `z` on discrete amenable `G`, there exists `b` with `d_b^n b = z` and `‖b‖_∞ ≤ ‖z‖_∞`. -/
theorem exists_boundedD_succ_eq_and_norm_le_of_amenable (n : ℕ) {z : ℓ^∞(Fin (n + 1) → G, ℝ)}
    (hz : z ∈ boundedCocycles (Representation.trivial ℝ G ℝ) (n + 1)) :
    ∃ b : ℓ^∞(Fin n → G, ℝ),
      boundedD (Representation.trivial ℝ G ℝ) n b = z ∧ ‖b‖ ≤ ‖z‖ :=
  let ⟨m, hm⟩ := TauCeti.Amenable.exists_isLeftInvariant (G := G)
  ⟨(-1 : ℝ) ^ (n + 1) • meanContractingHomotopy m n z,
    boundedD_neg_one_pow_smul_meanContractingHomotopy hm n hz,
    norm_neg_one_pow_smul_meanContractingHomotopy_le m n z⟩

/-- Quantitative Johnson–Trauber–Gromov primitive for `1 ≤ n`: every bounded `n`-cocycle `z` on
discrete amenable `G` is the coboundary of a bounded `(n - 1)`-cochain `b` with `‖b‖_∞ ≤ ‖z‖_∞`. -/
theorem exists_boundedD_eq_and_norm_le_of_amenable {n : ℕ} (hn : 1 ≤ n)
    {z : ℓ^∞(Fin n → G, ℝ)} (hz : z ∈ boundedCocycles (Representation.trivial ℝ G ℝ) n) :
    ∃ b : ℓ^∞(Fin (n - 1) → G, ℝ),
      (∀ g : Fin n → G,
        boundedD (Representation.trivial ℝ G ℝ) (n - 1) b (g ∘ Fin.cast (by omega)) = z g) ∧
      ‖b‖ ≤ ‖z‖ := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨b, hb, hnorm⟩ := exists_boundedD_succ_eq_and_norm_le_of_amenable m hz
    refine ⟨b, fun g ↦ ?_, hnorm⟩
    change boundedD (Representation.trivial ℝ G ℝ) m b (g ∘ Fin.cast rfl) = z g; rw [hb]; rfl

/-- On a discrete amenable group, `B_b^{n+1}(G; ℝ) = Z_b^{n+1}(G; ℝ)` for all `n : ℕ`. -/
theorem boundedCoboundaries_succ_eq_boundedCocycles_of_amenable (n : ℕ) :
    boundedCoboundaries (Representation.trivial ℝ G ℝ) (n + 1) =
      boundedCocycles (Representation.trivial ℝ G ℝ) (n + 1) :=
  le_antisymm (boundedCoboundaries_le_boundedCocycles _ (n + 1)) fun _ hz ↦
    let ⟨b, hb, _⟩ := exists_boundedD_succ_eq_and_norm_le_of_amenable n hz; ⟨b, hb⟩

/-- On a discrete amenable group, `B_b^n(G; ℝ) = Z_b^n(G; ℝ)` for every `n ≥ 1`. -/
theorem boundedCoboundaries_eq_boundedCocycles_of_amenable {n : ℕ} (hn : 1 ≤ n) :
    boundedCoboundaries (Representation.trivial ℝ G ℝ) n =
      boundedCocycles (Representation.trivial ℝ G ℝ) n := by
  cases n with
  | zero => omega
  | succ m => exact boundedCoboundaries_succ_eq_boundedCocycles_of_amenable m

/-- Johnson–Trauber–Gromov vanishing: `H_b^{n+1}(G; ℝ)` is a subsingleton for amenable `G`. -/
instance instSubsingletonBoundedCohomologySuccOfAmenable (n : ℕ) :
    Subsingleton (BoundedCohomology (Representation.trivial ℝ G ℝ) (n + 1)) := by
  refine ⟨fun α β ↦ ?_⟩
  have hzero : ∀ γ : BoundedCohomology (Representation.trivial ℝ G ℝ) (n + 1), γ = 0 := fun γ ↦ by
    obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective _ (n + 1) γ
    rw [boundedCohomologyπ_eq_zero_iff, boundedCoboundaries_succ_eq_boundedCocycles_of_amenable]
    exact z.2
  exact (hzero α).trans (hzero β).symm

/-- Every class in `H_b^n(G; ℝ)` (`1 ≤ n`) on a discrete amenable group `G` vanishes. -/
theorem boundedCohomology_eq_zero_of_amenable {n : ℕ} (hn : 1 ≤ n)
    (α : BoundedCohomology (Representation.trivial ℝ G ℝ) n) : α = 0 := by
  cases n with | zero => omega | succ _ => exact Subsingleton.elim α 0

/-- On a discrete amenable group `G`, `addHomToHQM G : Hom(G, ℝ) → HQM(G)` is surjective. -/
theorem addHomToHQM_surjective_of_amenable : Function.Surjective (addHomToHQM G) := fun φ ↦ by
  rw [← LinearMap.mem_range, range_addHomToHQM_eq_ker_hqmDefectMap, LinearMap.mem_ker]
  exact Subsingleton.elim _ _
end AmenableVanishing
end groupCohomology

namespace Group

private lemma addMonoidHom_eq_of_bounded_dist {G : Type*} [Group G] {f : G → ℝ}
    (hf : IsQuasimorphism f)
    (hmul : ∀ x y : G, homogenizeQuasimorphism f (x * y) =
      homogenizeQuasimorphism f x + homogenizeQuasimorphism f y)
    {ψ : Additive G →+ ℝ} {C : ℝ} (hC : ∀ g : G, |ψ (Additive.ofMul g) - f g| ≤ C) :
    ψ = addMonoidHomOfMapMul (homogenizeQuasimorphism f) hmul := by
  have heq := (hf.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism
    (isHomogeneousQuasimorphism_of_addMonoidHom ψ).1).mp ⟨C, hC⟩
  ext x; exact congr_fun heq (Additive.toMul x)

section AmenableQuasimorphism
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]

/-- Every homogeneous quasimorphism on a discrete amenable group is an additive homomorphism. -/
theorem IsHomogeneousQuasimorphism.map_mul_of_amenable {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) (x y : G) : φ (x * y) = φ x + φ y := by
  obtain ⟨ψ, hψ⟩ := groupCohomology.addHomToHQM_surjective_of_amenable ⟨φ, hφ⟩
  have hφ_eq : φ = fun g ↦ ψ (Additive.ofMul g) := (congr_arg Subtype.val hψ).symm
  rw [hφ_eq]; simp [ofMul_mul]

/-- Every homogeneous quasimorphism on a discrete amenable group has defect `0`. -/
theorem IsHomogeneousQuasimorphism.quasimorphismDefect_eq_zero_of_amenable {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) : quasimorphismDefect φ = 0 :=
  hφ.1.quasimorphismDefect_eq_zero_iff.mpr hφ.map_mul_of_amenable

/-- For any quasimorphism `f` on discrete amenable `G`, `homogenizeQuasimorphism f` is additive. -/
theorem IsQuasimorphism.map_mul_homogenizeQuasimorphism_of_amenable {f : G → ℝ}
    (hf : IsQuasimorphism f) (x y : G) :
    homogenizeQuasimorphism f (x * y) =
      homogenizeQuasimorphism f x + homogenizeQuasimorphism f y :=
  hf.isHomogeneousQuasimorphism_homogenizeQuasimorphism.map_mul_of_amenable x y

/-- Every quasimorphism `f` on discrete amenable `G` lies within supremum distance
`quasimorphismDefect f` of a unique additive homomorphism `Additive G →+ ℝ` (namely
`homogenizeQuasimorphism f`). -/
theorem IsQuasimorphism.existsUnique_addMonoidHom_abs_sub_le_of_amenable {f : G → ℝ}
    (hf : IsQuasimorphism f) :
    (∀ g : G, |homogenizeQuasimorphism f g - f g| ≤ quasimorphismDefect f) ∧
    ∃! ψ : Additive G →+ ℝ,
      ∀ g : G, |ψ (Additive.ofMul g) - f g| ≤ quasimorphismDefect f :=
  have hψ₀ := hf.abs_homogenizeQuasimorphism_sub_le
  ⟨hψ₀, addMonoidHomOfMapMul (homogenizeQuasimorphism f)
      hf.map_mul_homogenizeQuasimorphism_of_amenable, hψ₀,
    fun _ h ↦
      addMonoidHom_eq_of_bounded_dist hf hf.map_mul_homogenizeQuasimorphism_of_amenable h⟩

/-- On discrete amenable `G`, `homogenizeQuasimorphism f` is the unique additive homomorphism
`Additive G →+ ℝ` at bounded supremum distance from `f`. -/
theorem IsQuasimorphism.existsUnique_addMonoidHom_bounded_dist_of_amenable {f : G → ℝ}
    (hf : IsQuasimorphism f) :
    ∃! ψ : Additive G →+ ℝ, ∃ C : ℝ, ∀ g : G, |ψ (Additive.ofMul g) - f g| ≤ C :=
  ⟨addMonoidHomOfMapMul (homogenizeQuasimorphism f) hf.map_mul_homogenizeQuasimorphism_of_amenable,
    ⟨quasimorphismDefect f, hf.abs_homogenizeQuasimorphism_sub_le⟩,
    fun _ ⟨_, hC⟩ ↦
      addMonoidHom_eq_of_bounded_dist hf hf.map_mul_homogenizeQuasimorphism_of_amenable hC⟩
end AmenableQuasimorphism
end Group
