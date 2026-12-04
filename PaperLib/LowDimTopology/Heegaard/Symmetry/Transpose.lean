/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Heegaard.Symmetry.Swap
public import PaperLib.KnotTheory.FloerHomology.HeegaardAlexander

/-!
# Transpose Duality of the Combinatorial Hat Differential and Homology

This module establishes transpose duality for the combinatorial hat differential under curve-swap
duality `H.swap` (`PaperLib.LowDimTopology.Heegaard.Symmetry.Swap`):

1. **Generator chain pairing**: equips `H.Generator →₀ ZMod 2` with the canonical symmetric
   nondegenerate `ZMod 2`-bilinear pairing `PaperLib.HeegaardRegionSystem.chainPairing` and the
   resulting dual isomorphism `PaperLib.HeegaardRegionSystem.chainDualEquiv`.
2. **Transpose duality and homology duality**: reversing domain endpoints under `H.swap`
   transposes `hatDomains` and `hatCoefficient`. With respect to `chainPairing`,
   `H.swap.hatDifferential` is the adjoint / `Module.Dual.transpose` of `H.hatDifferential`,
   yielding square-zero invariance (`hatDifferential_swap_comp_self_eq_zero_iff`), boundary rank
   equality (`finrank_hatBoundaries_swap`), the canonical choice-free dual homology isomorphism
   `swapHatHomologyDualLinearEquiv : H.swap.hatHomology χ ≃ₗ[ZMod 2]
   Module.Dual (ZMod 2) (H.hatHomology χ)`, and hat homology dimension equality
   `finrank_hatHomology_swap`.
3. **Worked example on the trefoil diagram**: on the singly pointed trefoil diagram
   `trefoil (fun _ : Unit ↦ 1)` with square-zero region Euler assignment `![-1, 1, 1]`,
   `hatCoefficient` is asymmetric while `finrank_hatHomology_swap` holds with `finrank = 1`.

## Main definitions

* `PaperLib.HeegaardRegionSystem.chainPairing`,
  `PaperLib.HeegaardRegionSystem.chainDualEquiv`: canonical symmetric nondegenerate
  `ZMod 2`-bilinear generator chain pairing and induced dual space isomorphism.
* `PaperLib.HeegaardRegionSystem.swapHatHomologyDualLinearEquiv`,
  `PaperLib.HeegaardRegionSystem.swapHatHomologyLinearEquiv`: canonical pairing-induced dual
  homology isomorphism and `ZMod 2`-linear homology equivalence under curve-swap duality.

## Main results

* `PaperLib.HeegaardRegionSystem.chainPairing_comm`,
  `PaperLib.HeegaardRegionSystem.chainPairing_nondegenerate`: symmetry and nondegeneracy of the
  canonical generator chain pairing.
* `PaperLib.HeegaardRegionSystem.hatDomains_swap`,
  `PaperLib.HeegaardRegionSystem.hatCoefficient_swap`,
  `PaperLib.HeegaardRegionSystem.hatCoefficient_swap_symm`: reversal of counted hat domains and
  matrix transposition of hat coefficients under `H.swap`.
* `PaperLib.HeegaardRegionSystem.chainPairing_swapChainLinearEquiv_hatDifferential_swap`,
  `PaperLib.HeegaardRegionSystem.hatDifferential_swap_eq_transpose`,
  `PaperLib.HeegaardRegionSystem.transpose_hatDifferential_eq`,
  `PaperLib.HeegaardRegionSystem.hatDifferential_swap_comp_self_eq_zero_iff`,
  `PaperLib.HeegaardRegionSystem.finrank_hatBoundaries_swap`: adjointness of
  `H.swap.hatDifferential` with `H.hatDifferential`, square-zero invariance, and boundary rank
  equality.
* `PaperLib.HeegaardRegionSystem.finrank_hatHomology_swap`: Poincaré / curve-swap dimension
  equality for combinatorial hat Heegaard Floer homology.
* `PaperLib.HeegaardRegionSystem.hatCoefficient_trefoil_unit_torus_asymmetric`,
  `PaperLib.HeegaardRegionSystem.hatCoefficient_swap_trefoil_unit_torus_two_zero`,
  `PaperLib.HeegaardRegionSystem.finrank_hatHomology_swap_trefoil_unit_torus`,
  `PaperLib.HeegaardRegionSystem.nontrivial_hatHomology_swap_trefoil_unit_torus`: asymmetry of
  `hatCoefficient` and nontriviality of the swapped hat homology on the singly pointed trefoil
  diagram `trefoil (fun _ : Unit ↦ 1)`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifolds invariants: Properties and
  applications*, Ann. of Math. **159** (2004), no. 3, 1159–1245,
  doi:10.4007/annals.2004.159.1159, §2.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), no. 2, 1213–1236, doi:10.4007/annals.2010.171.1213.
* P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, Providence, RI, 2015,
  doi:10.1090/surv/208.

## Tags

Heegaard diagram, Heegaard Floer homology, curve-swap duality, transpose differential
-/

public section

namespace PaperLib

namespace HeegaardRegionSystem

/-! ### Generator chain pairing and transpose duality of `hatDifferential` -/

section ChainPairing

open TauCeti.HeegaardRegionSystem

variable {n : ℕ} {Point Region Basepoint : Type*}
  (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)

/-- Canonical symmetric nondegenerate `ZMod 2`-bilinear pairing on the generator chain module
`H.Generator →₀ ZMod 2` for which the generator basis is orthonormal. -/
noncomputable def chainPairing :
    (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂' (ZMod 2) (ZMod 2) (fun c d ↦ ∑ x : H.Generator, c x * d x)
    (fun _ _ _ ↦ by simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finsupp.smul_apply, smul_eq_mul]; ring)

/-- Defining formula for `PaperLib.HeegaardRegionSystem.chainPairing`. -/
theorem chainPairing_apply (c d : H.Generator →₀ ZMod 2) :
    chainPairing H c d = ∑ x : H.Generator, c x * d x := by rfl

/-- Symmetry of the canonical generator chain pairing. -/
theorem chainPairing_comm (c d : H.Generator →₀ ZMod 2) :
    chainPairing H c d = chainPairing H d c := by simp only [chainPairing_apply, mul_comm]

/-- Pairing a basis singleton `Finsupp.single x a` on the left extracts `a * d x`. -/
@[simp]
theorem chainPairing_single_left (x : H.Generator) (a : ZMod 2) (d : H.Generator →₀ ZMod 2) :
    chainPairing H (Finsupp.single x a) d = a * d x := by
  classical
  rw [chainPairing_apply, Fintype.sum_eq_single x]
  · simp only [Finsupp.single_eq_same]
  · intro y hy; rw [Finsupp.single_eq_of_ne hy, zero_mul]

/-- Pairing a basis singleton `Finsupp.single y b` on the right extracts `c y * b`. -/
@[simp]
theorem chainPairing_single_right (c : H.Generator →₀ ZMod 2) (y : H.Generator) (b : ZMod 2) :
    chainPairing H c (Finsupp.single y b) = c y * b := by
  rw [chainPairing_comm, chainPairing_single_left, mul_comm]

/-- Nondegeneracy of the canonical generator chain pairing. -/
theorem chainPairing_nondegenerate : (chainPairing H).Nondegenerate :=
  ⟨fun _ hc ↦ Finsupp.ext fun x ↦ by simpa using hc (Finsupp.single x 1),
    fun _ hd ↦ Finsupp.ext fun y ↦ by simpa using hd (Finsupp.single y 1)⟩

/-- Explicit `ZMod 2`-linear isomorphism between the generator chain module and its dual space
induced by `chainPairing`. -/
noncomputable def chainDualEquiv :
    (H.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (H.Generator →₀ ZMod 2) :=
  LinearEquiv.ofLinearMap (chainPairing H)
    ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) H.Generator).symm.toLinearMap ∘ₗ
      (Finsupp.llift (ZMod 2) (ZMod 2) (ZMod 2) H.Generator).symm.toLinearMap)
    (LinearMap.ext fun φ ↦ by
      ext x
      change chainPairing H (Finsupp.equivFunOnFinite.symm fun y ↦ φ (Finsupp.single y 1))
          (Finsupp.single x 1) = φ (Finsupp.single x 1)
      rw [chainPairing_single_right, mul_one]; rfl)
    (LinearMap.ext fun c ↦ by
      ext x
      change chainPairing H c (Finsupp.single x 1) = c x
      rw [chainPairing_single_right, mul_one])

/-- Forward evaluation of `chainDualEquiv` agrees with `chainPairing`. -/
@[simp]
theorem chainDualEquiv_apply (c d : H.Generator →₀ ZMod 2) :
    chainDualEquiv H c d = chainPairing H c d := by rfl

/-- Coordinate evaluation of `chainDualEquiv.symm φ` at a generator `x`. -/
@[simp]
theorem chainDualEquiv_symm_apply_apply
    (φ : Module.Dual (ZMod 2) (H.Generator →₀ ZMod 2)) (x : H.Generator) :
    (chainDualEquiv H).symm φ x = φ (Finsupp.single x 1) := by rfl

end ChainPairing

section TransposeDuality

open TauCeti.HeegaardRegionSystem

variable {n : ℕ} {Point Region Basepoint : Type*}
  [Fintype Point] [DecidableEq Region] [Fintype Region]
  (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)

/-- **Reversal of counted hat domains under curve-swap duality**: the Maslov-index-one nonnegative
domains avoiding all basepoints from `x` to `y` in `H.swap` are identically those from
`H.swapGeneratorEquiv y` to `H.swapGeneratorEquiv x` in `H`. -/
@[simp]
theorem hatDomains_swap (χ : Region → ℤ) (x y : H.swap.Generator) :
    H.swap.hatDomains χ x y =
      H.hatDomains χ (H.swapGeneratorEquiv y) (H.swapGeneratorEquiv x) := by
  ext D; rw [mem_hatDomains_iff, mem_hatDomains_iff, isDomainBetween_swap_iff, swap_basepoint,
    maslovIndex_swap]

/-- **Matrix transposition of hat coefficients**: the hat coefficient from `x` to `y` in `H.swap`
equals the hat coefficient from `H.swapGeneratorEquiv y` to `H.swapGeneratorEquiv x` in `H`. -/
@[simp]
theorem hatCoefficient_swap (χ : Region → ℤ) (x y : H.swap.Generator) :
    H.swap.hatCoefficient χ x y =
      H.hatCoefficient χ (H.swapGeneratorEquiv y) (H.swapGeneratorEquiv x) := by
  rw [hatCoefficient_def, hatCoefficient_def, hatDomains_swap]

/-- Matrix transposition of `hatCoefficient` on generators of `H` pulled back via
`H.swapGeneratorEquiv.symm`. -/
theorem hatCoefficient_swap_symm (χ : Region → ℤ) (x y : H.Generator) :
    H.swap.hatCoefficient χ (H.swapGeneratorEquiv.symm x) (H.swapGeneratorEquiv.symm y) =
      H.hatCoefficient χ y x := by
  rw [hatCoefficient_swap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Adjointness of the swapped hat differential**: with respect to `chainPairing`, the hat
differential of `H.swap` (transported along `swapChainLinearEquiv`) is the transpose adjoint of
`H.hatDifferential χ`. -/
theorem chainPairing_swapChainLinearEquiv_hatDifferential_swap
    (χ : Region → ℤ) (c : H.swap.Generator →₀ ZMod 2) (d : H.Generator →₀ ZMod 2) :
    chainPairing H (H.swapChainLinearEquiv (H.swap.hatDifferential χ c)) d =
      chainPairing H (H.swapChainLinearEquiv c) (H.hatDifferential χ d) := by
  have hbilin :
      (chainPairing H).compr₂ LinearMap.id ∘ₗ
          (H.swapChainLinearEquiv.toLinearMap ∘ₗ H.swap.hatDifferential χ) =
        ((chainPairing H).compl₂ (H.hatDifferential χ)) ∘ₗ
          H.swapChainLinearEquiv.toLinearMap := by
    ext x y
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Finsupp.lsingle_apply, LinearMap.compr₂_apply, LinearMap.id_apply,
      LinearMap.compl₂_apply, swapChainLinearEquiv_single, chainPairing_single_left,
      chainPairing_single_right, one_mul, mul_one, hatDifferential_single_apply,
      swapChainLinearEquiv_apply_apply, hatCoefficient_swap, Equiv.apply_symm_apply]
  exact DFunLike.congr_fun (LinearMap.congr_fun hbilin c) d

/-- **Transpose identification of `H.swap.hatDifferential χ`**: conjugating
`Module.Dual.transpose (H.hatDifferential χ)` by `chainDualEquiv` and `swapChainLinearEquiv`
recovers `H.swap.hatDifferential χ`. -/
theorem hatDifferential_swap_eq_transpose (χ : Region → ℤ) :
    H.swap.hatDifferential χ =
      H.swapChainLinearEquiv.symm.toLinearMap ∘ₗ (chainDualEquiv H).symm.toLinearMap ∘ₗ
        Module.Dual.transpose (H.hatDifferential χ) ∘ₗ
        (chainDualEquiv H).toLinearMap ∘ₗ H.swapChainLinearEquiv.toLinearMap := by
  refine LinearMap.ext fun c ↦
    H.swapChainLinearEquiv.injective <| (chainDualEquiv H).injective ?_
  ext d
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, chainDualEquiv_apply, Module.Dual.transpose_apply,
    chainPairing_swapChainLinearEquiv_hatDifferential_swap]

/-- Equivalently, `Module.Dual.transpose (H.hatDifferential χ)` equals `H.swap.hatDifferential χ`
conjugated by `chainDualEquiv ∘ₗ swapChainLinearEquiv`. -/
theorem transpose_hatDifferential_eq (χ : Region → ℤ) :
    Module.Dual.transpose (H.hatDifferential χ) =
      (H.swapChainLinearEquiv.trans (chainDualEquiv H)).toLinearMap ∘ₗ
        H.swap.hatDifferential χ ∘ₗ
        (H.swapChainLinearEquiv.trans (chainDualEquiv H)).symm.toLinearMap := by
  let e := H.swapChainLinearEquiv.trans (chainDualEquiv H)
  change Module.Dual.transpose (H.hatDifferential χ) =
    e.toLinearMap ∘ₗ H.swap.hatDifferential χ ∘ₗ e.symm.toLinearMap
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨c, rfl⟩ := e.surjective φ
  ext d
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, e.symm_apply_apply]
  change (e c) (H.hatDifferential χ (Finsupp.single d 1)) =
    (e (H.swap.hatDifferential χ c)) (Finsupp.single d 1)
  simp only [e, LinearEquiv.trans_apply, chainDualEquiv_apply,
    chainPairing_swapChainLinearEquiv_hatDifferential_swap]

/-- The hat differential of `H.swap` squares to zero if and only if the hat differential of `H`
squares to zero. -/
@[simp]
theorem hatDifferential_swap_comp_self_eq_zero_iff (χ : Region → ℤ) :
    H.swap.hatDifferential χ ∘ₗ H.swap.hatDifferential χ = 0 ↔
      H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 := by
  have key : ∀ K : TauCeti.HeegaardRegionSystem n Point Region Basepoint,
      K.hatDifferential χ ∘ₗ K.hatDifferential χ = 0 →
        K.swap.hatDifferential χ ∘ₗ K.swap.hatDifferential χ = 0 := fun K hd ↦ by
    rw [hatDifferential_swap_eq_transpose K χ]
    refine LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.zero_apply]
    rw [K.swapChainLinearEquiv.apply_symm_apply, (chainDualEquiv K).apply_symm_apply]
    have htr : ((Module.Dual.transpose (K.hatDifferential χ)).comp
        (Module.Dual.transpose (K.hatDifferential χ)))
          (chainDualEquiv K (K.swapChainLinearEquiv c)) = 0 := by
      rw [← Module.Dual.transpose_comp, hd, map_zero, LinearMap.zero_apply]
    change K.swapChainLinearEquiv.symm ((chainDualEquiv K).symm
      (((Module.Dual.transpose (K.hatDifferential χ)).comp
        (Module.Dual.transpose (K.hatDifferential χ)))
          (chainDualEquiv K (K.swapChainLinearEquiv c)))) = 0
    rw [htr, map_zero, map_zero]
  refine ⟨fun h ↦ ?_, key H⟩
  have h2 := key H.swap h
  rwa [swap_swap] at h2

/-- Equality of hat-boundary dimensions under curve-swap duality (`rank(∂^T) = rank(∂)`). -/
@[simp]
theorem finrank_hatBoundaries_swap (χ : Region → ℤ) :
    Module.finrank (ZMod 2) (H.swap.hatBoundaries χ) =
      Module.finrank (ZMod 2) (H.hatBoundaries χ) := by
  let e := H.swapChainLinearEquiv.trans (chainDualEquiv H)
  have hrange : LinearMap.range ((H.hatDifferential χ).dualMap) =
      (H.swap.hatBoundaries χ).map e.toLinearMap := by
    rw [LinearMap.dualMap_def, transpose_hatDifferential_eq H χ]
    ext ψ
    simp only [LinearMap.mem_range, Submodule.mem_map, hatBoundaries_def,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨H.swap.hatDifferential χ (e.symm φ), ⟨e.symm φ, rfl⟩, hφ⟩,
      fun ⟨_, ⟨c, rfl⟩, hψ⟩ ↦ ⟨e c,
        (congrArg (fun x ↦ e (H.swap.hatDifferential χ x)) (e.symm_apply_apply c)).trans hψ⟩⟩
  have hdual := LinearMap.finrank_range_dualMap_eq_finrank_range (H.hatDifferential χ)
  rwa [hrange, LinearEquiv.finrank_map_eq e (H.swap.hatBoundaries χ), ← hatBoundaries_def] at hdual

/-- Local finiteness instance on combinatorial hat homology over `ZMod 2`, used in transpose
duality. -/
local instance instModuleFiniteHatHomologyLocal {m : ℕ}
    (K : TauCeti.HeegaardRegionSystem m Point Region Basepoint) (χ : Region → ℤ) :
    Module.Finite (ZMod 2) (K.hatHomology χ) :=
  Module.Finite.of_surjective (K.hatHomologyMk χ) (Submodule.Quotient.mk_surjective _)

/-- **Canonical pairing-induced dual homology isomorphism under curve-swap duality**: whenever
`H.hatDifferential χ` squares to zero, the generator pairing `chainPairing ∘ swapChainLinearEquiv`
descends to a canonical choice-free `ZMod 2`-linear isomorphism between `H.swap.hatHomology χ` and
the dual space `Module.Dual (ZMod 2) (H.hatHomology χ)`. -/
noncomputable def swapHatHomologyDualLinearEquiv {χ : Region → ℤ}
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    H.swap.hatHomology χ ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (H.hatHomology χ) :=
  LinearEquiv.ofBijective
    ((H.swap.hatBoundariesInCycles χ).liftQ
      (LinearMap.flip <| (H.hatBoundariesInCycles χ).liftQ
        (((((chainPairing H).comp H.swapChainLinearEquiv.toLinearMap).comp
          (H.swap.hatCycles χ).subtype).flip).comp (H.hatCycles χ).subtype)
        fun z hz ↦ by
          obtain ⟨b, hb⟩ := mem_hatBoundariesInCycles_iff.mp hz
          refine LinearMap.mem_ker.mpr (LinearMap.ext fun u ↦ ?_)
          change chainPairing H (H.swapChainLinearEquiv u.1) z.1 = 0
          rw [← hb, ← chainPairing_swapChainLinearEquiv_hatDifferential_swap H χ u.1 b,
            mem_hatCycles_iff.mp u.2, map_zero, map_zero, LinearMap.zero_apply])
      fun u hu ↦ by
        obtain ⟨w, hw⟩ := mem_hatBoundariesInCycles_iff.mp hu
        refine LinearMap.mem_ker.mpr (LinearMap.ext fun q ↦ ?_)
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change chainPairing H (H.swapChainLinearEquiv u.1) z.1 = 0
        rw [← hw, chainPairing_swapChainLinearEquiv_hatDifferential_swap H χ w z.1,
          mem_hatCycles_iff.mp z.2, map_zero])
    (by
      let Θ := H.swapChainLinearEquiv.trans (chainDualEquiv H)
      refine ⟨?_, fun ψ ↦ ?_⟩
      -- Step 1: Injectivity via the dual annihilator of `ker (H.hatDifferential χ)`.
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hker : Θ u.1 ∈ (LinearMap.ker (H.hatDifferential χ)).dualAnnihilator := by
          rw [Submodule.mem_dualAnnihilator]
          intro z hz
          have hz' : z ∈ H.hatCycles χ := by rwa [hatCycles_def]
          exact DFunLike.congr_fun hq (H.hatHomologyMk χ ⟨z, hz'⟩)
        rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.dualMap_def,
          transpose_hatDifferential_eq H χ] at hker
        obtain ⟨φ, hφ⟩ := hker
        refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
        rw [mem_hatBoundariesInCycles_iff, mem_hatBoundaries_iff]
        exact ⟨Θ.symm φ, Θ.injective hφ⟩
      -- Step 2: Surjectivity by extending `ψ ∘ hatHomologyMk` to the full chain space via
      -- `dualLift`.
      · let F : Module.Dual (ZMod 2) (H.Generator →₀ ZMod 2) :=
          Subspace.dualLift (H.hatCycles χ) (ψ.comp (H.hatHomologyMk χ))
        have hu_cyc : Θ.symm F ∈ H.swap.hatCycles χ := by
          rw [mem_hatCycles_iff]
          refine H.swapChainLinearEquiv.injective <| (chainDualEquiv H).injective <|
            LinearMap.ext fun v ↦ ?_
          simp only [map_zero, LinearMap.zero_apply, chainDualEquiv_apply,
            chainPairing_swapChainLinearEquiv_hatDifferential_swap H]
          change (Θ (Θ.symm F)) (H.hatDifferential χ v) = 0
          rw [Θ.apply_symm_apply]
          have hdv_cyc : H.hatDifferential χ v ∈ H.hatCycles χ :=
            mem_hatCycles_iff.mpr (LinearMap.congr_fun hd v)
          have hdv_bdy : (⟨H.hatDifferential χ v, hdv_cyc⟩ : H.hatCycles χ) ∈
              H.hatBoundariesInCycles χ :=
            mem_hatBoundariesInCycles_iff.mpr (mem_hatBoundaries_iff.mpr ⟨v, rfl⟩)
          exact (Subspace.dualLift_of_mem hdv_cyc).trans <| by
            change ψ (Submodule.Quotient.mk ⟨H.hatDifferential χ v, hdv_cyc⟩) = 0
            rw [(Submodule.Quotient.mk_eq_zero _).mpr hdv_bdy, map_zero]
        refine ⟨H.swap.hatHomologyMk χ ⟨Θ.symm F, hu_cyc⟩, LinearMap.ext fun q ↦ ?_⟩
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change (Θ (Θ.symm F)) z.1 = ψ (H.hatHomologyMk χ z)
        rw [Θ.apply_symm_apply]
        exact (Subspace.dualLift_of_subtype (W := H.hatCycles χ) z).trans rfl)

/-- Action of `swapHatHomologyDualLinearEquiv` on homology classes of cycles `u` and `z`. -/
@[simp]
theorem swapHatHomologyDualLinearEquiv_apply_mk_apply_mk {χ : Region → ℤ}
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (u : H.swap.hatCycles χ) (z : H.hatCycles χ) :
    swapHatHomologyDualLinearEquiv H hd (H.swap.hatHomologyMk χ u) (H.hatHomologyMk χ z) =
      chainPairing H (H.swapChainLinearEquiv u.1) z.1 := by rfl

/-- **Poincaré / curve-swap dimension equality for combinatorial hat Heegaard Floer homology**:
whenever `H.hatDifferential χ` squares to zero, `H.swap.hatHomology χ` and `H.hatHomology χ` have
equal `ZMod 2`-dimension. -/
theorem finrank_hatHomology_swap {χ : Region → ℤ}
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    Module.finrank (ZMod 2) (H.swap.hatHomology χ) =
      Module.finrank (ZMod 2) (H.hatHomology χ) :=
  (swapHatHomologyDualLinearEquiv H hd).finrank_eq.trans Subspace.dual_finrank_eq

/-- Linear isomorphism between `H.swap.hatHomology χ` and `H.hatHomology χ` whenever
`H.hatDifferential χ` squares to zero. -/
noncomputable def swapHatHomologyLinearEquiv {χ : Region → ℤ}
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    H.swap.hatHomology χ ≃ₗ[ZMod 2] H.hatHomology χ :=
  LinearEquiv.ofFinrankEq _ _ (finrank_hatHomology_swap H hd)

end TransposeDuality

/-! ### Worked example: curve-swap duality on the singly pointed `trefoil` diagram -/

section TrefoilSwapExample

open TauCeti.HeegaardRegionSystem

/-- On the singly pointed trefoil diagram `trefoil (fun _ : Unit ↦ 1)` with `χ = ![-1, 1, 1]`,
the hat coefficient from `x₀` to `x₂` is `1` whereas the reverse hat coefficient from `x₂` to `x₀`
is `0`, so `hatCoefficient` is asymmetric and `hatDifferential` differs from its transpose. -/
theorem hatCoefficient_trefoil_unit_torus_asymmetric :
    (trefoil (fun _ : Unit ↦ 1)).hatCoefficient ![-1, 1, 1]
        (trefoilGenerator _ 0) (trefoilGenerator _ 2) = 1 ∧
      (trefoil (fun _ : Unit ↦ 1)).hatCoefficient ![-1, 1, 1]
        (trefoilGenerator _ 2) (trefoilGenerator _ 0) = 0 := by
  constructor
  · refine (hatCoefficient_eq_one_iff_of_periodicDomains_eq_bot periodicDomains_trefoil).mpr
      ⟨Pi.single 2 1, mem_hatDomains_iff.mpr ⟨isDomainBetween_trefoil_single_two,
        fun _ ↦ by rw [trefoil_basepoint]; decide, Pi.single_nonneg.mpr zero_le_one, ?_⟩⟩
    norm_num +decide [maslovIndex_apply, eulerMeasure_apply, generatorPointMeasure_apply,
      pointMeasure_apply, Pi.single_apply, Fin.sum_univ_three]
  · refine hatCoefficient_eq_zero_of_hatDomains_eq_empty
      (Set.eq_empty_of_forall_notMem fun D hD ↦ ?_)
    obtain ⟨hDom, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
    have hz1 : D 1 = 0 := by simpa only [trefoil_basepoint] using hz ()
    obtain ⟨hd0, hd1⟩ := (isDomainBetween_trefoil_iff 2 0 D).mp hDom
    have h2 : 0 ≤ D 2 := hD0 2
    have hEq : D 0 = 0 := by simpa [hz1] using hd1
    omega

/-- In the curve-swapped singly pointed trefoil diagram `(trefoil (fun _ : Unit ↦ 1)).swap` with
`χ = ![-1, 1, 1]`, the non-vanishing hat differential direction reverses (`x₂ ↦ x₀` instead of
`x₀ ↦ x₂`). -/
theorem hatCoefficient_swap_trefoil_unit_torus_two_zero :
    (trefoil (fun _ : Unit ↦ 1)).swap.hatCoefficient ![-1, 1, 1]
        ((trefoil (fun _ : Unit ↦ 1)).swapGeneratorEquiv.symm (trefoilGenerator _ 2))
        ((trefoil (fun _ : Unit ↦ 1)).swapGeneratorEquiv.symm (trefoilGenerator _ 0)) = 1 ∧
      (trefoil (fun _ : Unit ↦ 1)).swap.hatCoefficient ![-1, 1, 1]
        ((trefoil (fun _ : Unit ↦ 1)).swapGeneratorEquiv.symm (trefoilGenerator _ 0))
        ((trefoil (fun _ : Unit ↦ 1)).swapGeneratorEquiv.symm (trefoilGenerator _ 2)) = 0 := by
  rw [hatCoefficient_swap_symm, hatCoefficient_swap_symm]
  exact hatCoefficient_trefoil_unit_torus_asymmetric

/-- On the curve-swapped singly pointed trefoil diagram `(trefoil (fun _ : Unit ↦ 1)).swap` with
`χ = ![-1, 1, 1]`, the hat Heegaard Floer homology has `ZMod 2`-dimension `1`. -/
theorem finrank_hatHomology_swap_trefoil_unit_torus :
    Module.finrank (ZMod 2)
      ((trefoil (fun _ : Unit ↦ 1)).swap.hatHomology ![-1, 1, 1]) = 1 := by
  rw [finrank_hatHomology_swap _ hatDifferential_trefoil_unit_torus_comp_self,
    finrank_hatHomology_trefoil_unit_torus]

/-- The hat Heegaard Floer homology of the curve-swapped singly pointed trefoil diagram at
`χ = ![-1, 1, 1]` is nontrivial. -/
theorem nontrivial_hatHomology_swap_trefoil_unit_torus :
    Nontrivial ((trefoil (fun _ : Unit ↦ 1)).swap.hatHomology ![-1, 1, 1]) :=
  Module.nontrivial_of_finrank_eq_succ finrank_hatHomology_swap_trefoil_unit_torus

end TrefoilSwapExample

end HeegaardRegionSystem

end PaperLib

end
