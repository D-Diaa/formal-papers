module

public import PaperLib.NumericalAnalysis.FiniteElement.CutCellDG.CartesianMesh
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Connected.Basic

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.LocallyConstant.Preconnected

/-!
# Piecewise Sobolev, DG Polynomial Spaces, and Polynomial–Sobolev Intersection

Develops scalar and vector-valued Sobolev, global polynomial, and discontinuous Galerkin (DG)
polynomial submodules on open domains `Ω : Opens (EuclideanSpace ℝ (Fin d))` over structured
Cartesian grids `G : CartesianGrid d`, together with cell polynomial extraction maps and the
polynomial–Sobolev–DG intersection identity `H^{r+1}(Ω) ∩ DG_r(G, Ω) = P_r(Ω)` on preconnected
domains. All theorems are proved under standard Lean axioms.

## Main definitions

* **Scalar submodules and embeddings**: `PaperLib.NumericalAnalysis.CutCellDG.sobolevSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyLpSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyFunToLp`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyFunToLpLM`,
  `PaperLib.NumericalAnalysis.CutCellDG.dgSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.cellPoly`,
  `PaperLib.NumericalAnalysis.CutCellDG.cellPolyLM`.
* **Vector-valued submodules**: `PaperLib.NumericalAnalysis.CutCellDG.sobolevVecSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyVecLpSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.dgVecSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.vecCellPolyLM`.

## Main results

* **Sobolev and polynomial submodules**:
  `PaperLib.NumericalAnalysis.CutCellDG.sobolevSubmodule_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.mem_sobolevSubmodule_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.sobolevSubmodule_antitone`,
  `PaperLib.NumericalAnalysis.CutCellDG.value_injective`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyLpSubmodule_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.mem_polyLpSubmodule_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyLpSubmodule_mono`,
  `PaperLib.NumericalAnalysis.CutCellDG.memLp_of_mem_polyFunSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyFunToLp_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyFunToLp_ae`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyFunToLp_mem_polyLpSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyFunToLp_add`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyFunToLp_smul`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyFunToLpLM_apply`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyFunToLp_injective`,
  `PaperLib.NumericalAnalysis.CutCellDG.range_polyFunToLpLM`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyLpSubmodule_le_sobolevSubmodule`.
* **DG space and cell extraction**: `PaperLib.NumericalAnalysis.CutCellDG.dgSubmodule_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.mem_dgSubmodule_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.dgSubmodule_mono`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyLpSubmodule_le_dgSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.cellPoly_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.cellPoly_ae_eq`,
  `PaperLib.NumericalAnalysis.CutCellDG.cellPoly_eq_of_ae_eq`,
  `PaperLib.NumericalAnalysis.CutCellDG.cellPolyLM_apply`,
  `PaperLib.NumericalAnalysis.CutCellDG.cellPoly_polyFunToLp`.
* **Vector-valued spaces**: `PaperLib.NumericalAnalysis.CutCellDG.sobolevVecSubmodule_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.mem_sobolevVecSubmodule_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.sobolevVecSubmodule_antitone`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyVecLpSubmodule_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.mem_polyVecLpSubmodule_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyVecLpSubmodule_mono`,
  `PaperLib.NumericalAnalysis.CutCellDG.dgVecSubmodule_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.mem_dgVecSubmodule_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.dgVecSubmodule_mono`,
  `PaperLib.NumericalAnalysis.CutCellDG.vecCellPolyLM_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.vecCellPolyLM_apply`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyVecLpSubmodule_le_dgVecSubmodule`,
  `PaperLib.NumericalAnalysis.CutCellDG.polyVecLpSubmodule_le_sobolevVecSubmodule`.
* **Intersection of spaces**:
  `PaperLib.NumericalAnalysis.CutCellDG.sobolevSubmodule_inf_dgSubmodule_eq`,
  `PaperLib.NumericalAnalysis.CutCellDG.sobolevVecSubmodule_inf_dgVecSubmodule_eq`.

## References

* S. C. Brenner and L. R. Scott (2002), *The Mathematical Theory of Finite Element Methods*,
  Texts in Applied Mathematics **15**, Springer, doi:10.1007/978-1-4757-3658-8.
* V. Maz'ya (2011), *Sobolev Spaces*, Springer, doi:10.1007/978-3-642-15564-2.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace Topology

namespace PaperLib.NumericalAnalysis.CutCellDG

section Submodules

variable {d : ℕ}

/-! ### Sobolev, Polynomial, and DG Submodules -/

/-- Submodule of `L²(Ω)` consisting of `L²` values of functions in `W^{k,2}(Ω)`. -/
@[expose]
def sobolevSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  LinearMap.range (TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k).toLinearMap

/-- Definitional unfolding of `sobolevSubmodule`. -/
theorem sobolevSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    sobolevSubmodule Ω k =
      LinearMap.range (TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k).toLinearMap :=
  rfl

@[grind =]
theorem mem_sobolevSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    u ∈ sobolevSubmodule Ω k ↔
      ∃ w : TauCeti.Wkp volume Ω 2 k, TauCeti.Wkp.value k w = u := by
  rw [sobolevSubmodule_def, LinearMap.mem_range]
  simp [TauCeti.Wkp.valueL_apply]

/-- Antitonicity of `sobolevSubmodule Ω` in the Sobolev regularity order `k`. -/
theorem sobolevSubmodule_antitone {Ω : Opens (EuclideanSpace ℝ (Fin d))} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : sobolevSubmodule Ω k₂ ≤ sobolevSubmodule Ω k₁ := by
  intro u hu
  obtain ⟨w, rfl⟩ := mem_sobolevSubmodule_iff.mp hu
  exact mem_sobolevSubmodule_iff.mpr
    ⟨FiniteElement.lowerOrderN Ω hk w, FiniteElement.value_lowerOrderN Ω hk w⟩

/-- The `L²(Ω)` value map `TauCeti.Wkp.value k` on `W^{k,2}(Ω)` is injective. -/
theorem value_injective (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Function.Injective
      (TauCeti.Wkp.value (mu := volume) (Omega := Ω) (p := 2) k) :=
  fun _ _ h ↦ TauCeti.Wkp.ext k h

/-- Submodule of `L²(Ω)` consisting of functions agreeing almost everywhere on `Ω` with a global
polynomial in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r`. -/
@[expose]
def polyLpSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  carrier := {u | ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r,
    (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] p}
  zero_mem' := ⟨0, Submodule.zero_mem _, Lp.coeFn_zero _ _ _⟩
  add_mem' := fun {u₁ u₂} ⟨p₁, hp₁, hu₁⟩ ⟨p₂, hp₂, hu₂⟩ ↦ by
    refine ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, ?_⟩
    filter_upwards [Lp.coeFn_add u₁ u₂, hu₁, hu₂] with x hadd h1 h2
    simp only [hadd, Pi.add_apply, h1, h2]
  smul_mem' := fun c {u} ⟨p, hp, hu⟩ ↦ by
    refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    filter_upwards [Lp.coeFn_smul c u, hu] with x hsmul h1
    simp only [hsmul, Pi.smul_apply, h1]

/-- Definitional unfolding of `polyLpSubmodule`. -/
theorem polyLpSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    (polyLpSubmodule Ω r :
        Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) =
      {(u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) |
        ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r,
          (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] p} :=
  rfl

@[grind =]
theorem mem_polyLpSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {r : ℕ}
    {u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    u ∈ polyLpSubmodule Ω r ↔
      ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r,
        (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] p :=
  Iff.rfl

/-- Monotonicity of `polyLpSubmodule Ω` in the polynomial degree `r`. -/
theorem polyLpSubmodule_mono {Ω : Opens (EuclideanSpace ℝ (Fin d))} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    polyLpSubmodule Ω r₁ ≤ polyLpSubmodule Ω r₂ := by
  intro u hu
  obtain ⟨p, hp, hu_ae⟩ := mem_polyLpSubmodule_iff.mp hu
  exact mem_polyLpSubmodule_iff.mpr ⟨p, Module.polyFunSubmodule_mono hr hp, hu_ae⟩

/-- Every global polynomial belongs to `L²(Ω)` on any bounded open domain `Ω`. -/
theorem memLp_of_mem_polyFunSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) :
    MemLp p 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hcont : Continuous p :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  exact hcont.continuousOn.memLp_restrict_of_subset_isCompact hΩb.isCompact_closure
    Ω.isOpen.measurableSet subset_closure 2

/-- Canonical `L²(Ω)` element associated to a global polynomial `p ∈ Module.polyFunSubmodule _ r`
on a bounded open domain `Ω`. -/
@[expose]
def polyFunToLp (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ}
    (p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_of_mem_polyFunSubmodule Ω hΩb p.2).toLp p.1

/-- Definitional unfolding of `polyFunToLp`. -/
theorem polyFunToLp_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ}
    (p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) :
    polyFunToLp Ω hΩb p = (memLp_of_mem_polyFunSubmodule Ω hΩb p.2).toLp p.1 :=
  rfl

/-- Almost-everywhere evaluation identity for `polyFunToLp`. -/
theorem polyFunToLp_ae (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ}
    (p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) :
    (polyFunToLp Ω hΩb p : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] p.1 :=
  (memLp_of_mem_polyFunSubmodule Ω hΩb p.2).coeFn_toLp

/-- Every `polyFunToLp Ω hΩb p` belongs to `polyLpSubmodule Ω r`. -/
theorem polyFunToLp_mem_polyLpSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ}
    (p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) :
    polyFunToLp Ω hΩb p ∈ polyLpSubmodule Ω r :=
  mem_polyLpSubmodule_iff.mpr ⟨p.1, p.2, polyFunToLp_ae Ω hΩb p⟩

@[simp, grind =]
theorem polyFunToLp_add (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ}
    (p₁ p₂ : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) :
    polyFunToLp Ω hΩb (p₁ + p₂) = polyFunToLp Ω hΩb p₁ + polyFunToLp Ω hΩb p₂ := by
  apply Lp.ext
  filter_upwards [polyFunToLp_ae Ω hΩb (p₁ + p₂), polyFunToLp_ae Ω hΩb p₁,
    polyFunToLp_ae Ω hΩb p₂,
    Lp.coeFn_add (polyFunToLp Ω hΩb p₁) (polyFunToLp Ω hΩb p₂)] with x h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2]
  rfl

@[simp, grind =]
theorem polyFunToLp_smul (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ} (c : ℝ)
    (p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) :
    polyFunToLp Ω hΩb (c • p) = c • polyFunToLp Ω hΩb p := by
  apply Lp.ext
  filter_upwards [polyFunToLp_ae Ω hΩb (c • p), polyFunToLp_ae Ω hΩb p,
    Lp.coeFn_smul c (polyFunToLp Ω hΩb p)] with x hcp hp hsmul
  rw [hcp, hsmul, Pi.smul_apply, hp]
  rfl

/-- Linear map embedding `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r` into `L²(Ω)`
on a bounded open domain `Ω`. -/
@[expose]
def polyFunToLpLM (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun := polyFunToLp Ω hΩb
  map_add' := polyFunToLp_add Ω hΩb
  map_smul' := polyFunToLp_smul Ω hΩb

@[simp, grind =]
theorem polyFunToLpLM_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ)
    (p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) :
    polyFunToLpLM Ω hΩb r p = polyFunToLp Ω hΩb p :=
  rfl

/-- On a nonempty bounded open domain `Ω`, `polyFunToLp Ω hΩb` is injective. -/
theorem polyFunToLp_injective (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (r : ℕ) :
    Function.Injective (polyFunToLp Ω hΩb (r := r)) := by
  intro p₁ p₂ h
  have hae : (p₁.1 - p₂.1) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    have hLp : (polyFunToLp Ω hΩb p₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (polyFunToLp Ω hΩb p₂ : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [h]
    filter_upwards [polyFunToLp_ae Ω hΩb p₁, polyFunToLp_ae Ω hΩb p₂, hLp] with x hx1 hx2 h12
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact hx1.symm.trans (h12.trans hx2)
  have hcont : Continuous (p₁.1 - p₂.1) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (p₁ - p₂).2).1.continuous
  have hon : Set.EqOn (p₁.1 - p₂.1) 0 (Ω : Set _) :=
    Measure.eqOn_open_of_ae_eq hae Ω.isOpen hcont.continuousOn continuousOn_const
  have hzero : p₁.1 - p₂.1 = 0 := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
    (by simpa [Ω.isOpen.interior_eq] using hΩne) (p₁ - p₂).2 hon
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- Range of `polyFunToLpLM Ω hΩb r` equals `polyLpSubmodule Ω r`. -/
theorem range_polyFunToLpLM (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ) :
    LinearMap.range (polyFunToLpLM Ω hΩb r) = polyLpSubmodule Ω r := by
  ext u
  rw [LinearMap.mem_range, mem_polyLpSubmodule_iff]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2, polyFunToLp_ae Ω hΩb p⟩
  · rintro ⟨p, hp, hu⟩
    refine ⟨⟨p, hp⟩, Lp.ext ?_⟩
    exact (polyFunToLp_ae Ω hΩb ⟨p, hp⟩).trans hu.symm

/-- On a bounded open domain `Ω`, every global polynomial in `polyLpSubmodule Ω r` belongs to
`sobolevSubmodule Ω k` for every Sobolev order `k`. -/
theorem polyLpSubmodule_le_sobolevSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r k : ℕ) :
    polyLpSubmodule Ω r ≤ sobolevSubmodule Ω k := by
  intro u hu
  obtain ⟨p, hp, hu_ae⟩ := mem_polyLpSubmodule_iff.mp hu
  have hcd : ContDiff ℝ ⊤ p :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hp).contDiff
  obtain ⟨w, hw⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) k isOpen_univ (hcd.of_le le_top).contDiffOn
    hΩb.isCompact_closure subset_closure (subset_univ _)
  exact mem_sobolevSubmodule_iff.mpr ⟨w, Lp.ext (hw.trans hu_ae.symm)⟩

/-- Discontinuous Galerkin polynomial submodule `DG_r(G, Ω) ≤ L²(Ω)` consisting of functions
whose restriction to each active cut cell `G.cutCell Ω idx` agrees almost everywhere with a
polynomial of total degree at most `r`. -/
@[expose]
def dgSubmodule (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  carrier := {u | ∀ idx ∈ G.activeCells Ω,
    ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r,
      (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (G.cutCell Ω idx : Set _)] p}
  zero_mem' := fun idx _ ↦ ⟨0, Submodule.zero_mem _,
    ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) (Lp.coeFn_zero _ _ _)⟩
  add_mem' := fun {u₁ u₂} hu₁ hu₂ idx hidx ↦ by
    obtain ⟨p₁, hp₁, hae₁⟩ := hu₁ idx hidx
    obtain ⟨p₂, hp₂, hae₂⟩ := hu₂ idx hidx
    refine ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, ?_⟩
    have hadd := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) (Lp.coeFn_add u₁ u₂)
    filter_upwards [hadd, hae₁, hae₂] with x h0 h1 h2
    simp only [h0, Pi.add_apply, h1, h2]
  smul_mem' := fun c {u} hu idx hidx ↦ by
    obtain ⟨p, hp, hae⟩ := hu idx hidx
    refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    have hsmul := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) (Lp.coeFn_smul c u)
    filter_upwards [hsmul, hae] with x h0 h1
    simp only [h0, Pi.smul_apply, h1]

/-- Definitional unfolding of `dgSubmodule`. -/
theorem dgSubmodule_def (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    (dgSubmodule G Ω r :
        Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) =
      {(u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) |
        ∀ idx ∈ G.activeCells Ω,
          ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r,
            (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (G.cutCell Ω idx : Set _)] p} :=
  rfl

@[grind =]
theorem mem_dgSubmodule_iff {G : CartesianGrid d} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {r : ℕ}
    {u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    u ∈ dgSubmodule G Ω r ↔
      ∀ idx ∈ G.activeCells Ω,
        ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r,
          (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (G.cutCell Ω idx : Set _)] p :=
  Iff.rfl

/-- Monotonicity of `dgSubmodule G Ω` in the polynomial degree `r`. -/
theorem dgSubmodule_mono (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : dgSubmodule G Ω r₁ ≤ dgSubmodule G Ω r₂ := by
  intro u hu idx hidx
  obtain ⟨p, hp, hae⟩ := mem_dgSubmodule_iff.mp hu idx hidx
  exact ⟨p, Module.polyFunSubmodule_mono hr hp, hae⟩

/-- Global polynomial functions on `Ω` belong to the DG polynomial space `dgSubmodule G Ω r`. -/
theorem polyLpSubmodule_le_dgSubmodule (G : CartesianGrid d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    polyLpSubmodule Ω r ≤ dgSubmodule G Ω r := by
  intro u hu idx _
  obtain ⟨p, hp, hae⟩ := mem_polyLpSubmodule_iff.mp hu
  exact ⟨p, hp, ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) hae⟩

/-- Extract the unique degree-`≤ r` polynomial representing `u ∈ dgSubmodule G Ω r` on the active
cut cell `G.cutCell Ω idx`. -/
@[expose]
def cellPoly (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (idx : G.Index) (hidx : idx ∈ G.activeCells Ω) (u : dgSubmodule G Ω r) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r :=
  ⟨(u.2 idx hidx).choose, (u.2 idx hidx).choose_spec.1⟩

/-- Definitional unfolding of `cellPoly`. -/
theorem cellPoly_def (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (idx : G.Index) (hidx : idx ∈ G.activeCells Ω) (u : dgSubmodule G Ω r) :
    cellPoly G Ω r idx hidx u = ⟨(u.2 idx hidx).choose, (u.2 idx hidx).choose_spec.1⟩ :=
  rfl

/-- On an active cut cell `G.cutCell Ω idx`, `u ∈ dgSubmodule G Ω r` agrees almost everywhere with
`cellPoly G Ω r idx hidx u`. -/
theorem cellPoly_ae_eq (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (idx : G.Index) (hidx : idx ∈ G.activeCells Ω) (u : dgSubmodule G Ω r) :
    (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (G.cutCell Ω idx : Set _)]
      (cellPoly G Ω r idx hidx u).1 :=
  (u.2 idx hidx).choose_spec.2

/-- Uniqueness of the polynomial representative on an active cut cell `G.cutCell Ω idx`: any
polynomial agreeing almost everywhere with `u` on `G.cutCell Ω idx` equals `cellPoly`. -/
theorem cellPoly_eq_of_ae_eq (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (idx : G.Index) (hidx : idx ∈ G.activeCells Ω) (u : dgSubmodule G Ω r)
    {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r}
    (hp : (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (G.cutCell Ω idx : Set _)] p.1) :
    cellPoly G Ω r idx hidx u = p := by
  let q := cellPoly G Ω r idx hidx u
  have hae : (q.1 - p.1) =ᵐ[volume.restrict (G.cutCell Ω idx : Set _)] 0 := by
    filter_upwards [cellPoly_ae_eq G Ω r idx hidx u, hp] with x hq hp'
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact hq.symm.trans hp'
  have hcont : Continuous (q.1 - p.1) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (q - p).2).1.continuous
  have hon : Set.EqOn (q.1 - p.1) 0 (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) :=
    Measure.eqOn_open_of_ae_eq hae (G.cutCell Ω idx).isOpen hcont.continuousOn continuousOn_const
  have hne : (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    G.mem_activeCells_iff.mp hidx
  have hint : (interior (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
    simpa [(G.cutCell Ω idx).isOpen.interior_eq] using hne
  have hzero : q.1 - p.1 = 0 :=
    FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint (q - p).2 hon
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- Linear map extracting the local polynomial representative on an active cut cell
`G.cutCell Ω idx`. -/
@[expose]
def cellPolyLM (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (idx : G.Index) (hidx : idx ∈ G.activeCells Ω) :
    dgSubmodule G Ω r →ₗ[ℝ] Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r where
  toFun := cellPoly G Ω r idx hidx
  map_add' u₁ u₂ := by
    refine cellPoly_eq_of_ae_eq G Ω r idx hidx (u₁ + u₂) ?_
    have hadd := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) (Lp.coeFn_add u₁.1 u₂.1)
    filter_upwards [hadd, cellPoly_ae_eq G Ω r idx hidx u₁,
      cellPoly_ae_eq G Ω r idx hidx u₂] with x h0 h1 h2
    change ((u₁.1 + u₂.1 : Lp ℝ 2 (volume.restrict (Ω : Set _))) :
      EuclideanSpace ℝ (Fin d) → ℝ) x = (cellPoly G Ω r idx hidx u₁).1 x +
        (cellPoly G Ω r idx hidx u₂).1 x
    rw [h0, Pi.add_apply, h1, h2]
  map_smul' c u := by
    refine cellPoly_eq_of_ae_eq G Ω r idx hidx (c • u) ?_
    have hsmul := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) (Lp.coeFn_smul c u.1)
    filter_upwards [hsmul, cellPoly_ae_eq G Ω r idx hidx u] with x h0 h1
    change ((c • u.1 : Lp ℝ 2 (volume.restrict (Ω : Set _))) :
      EuclideanSpace ℝ (Fin d) → ℝ) x = c * (cellPoly G Ω r idx hidx u).1 x
    rw [h0, Pi.smul_apply, h1]
    rfl

@[simp, grind =]
theorem cellPolyLM_apply (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (idx : G.Index) (hidx : idx ∈ G.activeCells Ω) (u : dgSubmodule G Ω r) :
    cellPolyLM G Ω r idx hidx u = cellPoly G Ω r idx hidx u :=
  rfl

/-- Applying `cellPoly` to an embedded global polynomial recovers that polynomial. -/
@[simp, grind =]
theorem cellPoly_polyFunToLp (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ}
    (idx : G.Index) (hidx : idx ∈ G.activeCells Ω)
    (p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) :
    cellPoly G Ω r idx hidx
        ⟨polyFunToLp Ω hΩb p,
          polyLpSubmodule_le_dgSubmodule G Ω r (polyFunToLp_mem_polyLpSubmodule Ω hΩb p)⟩ =
      p :=
  cellPoly_eq_of_ae_eq G Ω r idx hidx _
    (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) (polyFunToLp_ae Ω hΩb p))

/-! ### Vector-Valued Sobolev, Polynomial, and DG Submodules -/

/-- Vector-valued Sobolev submodule `[sobolevSubmodule Ω k]^m` inside `Fin m → L²(Ω)`. -/
@[expose]
def sobolevVecSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k m : ℕ) :
    Submodule ℝ (Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  Submodule.pi Set.univ fun _ ↦ sobolevSubmodule Ω k

/-- Definitional unfolding of `sobolevVecSubmodule`. -/
theorem sobolevVecSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k m : ℕ) :
    sobolevVecSubmodule Ω k m = Submodule.pi Set.univ fun _ ↦ sobolevSubmodule Ω k :=
  rfl

@[grind =]
theorem mem_sobolevVecSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {k m : ℕ}
    {u : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    u ∈ sobolevVecSubmodule Ω k m ↔ ∀ i : Fin m, u i ∈ sobolevSubmodule Ω k := by
  simp [sobolevVecSubmodule_def, Submodule.mem_pi]

/-- Antitonicity of `sobolevVecSubmodule Ω · m` in the Sobolev regularity order `k`. -/
theorem sobolevVecSubmodule_antitone {Ω : Opens (EuclideanSpace ℝ (Fin d))} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (m : ℕ) : sobolevVecSubmodule Ω k₂ m ≤ sobolevVecSubmodule Ω k₁ m :=
  Submodule.pi_mono fun _ _ ↦ sobolevSubmodule_antitone hk

/-- Vector-valued global polynomial submodule `[polyLpSubmodule Ω r]^m` inside `Fin m → L²(Ω)`. -/
@[expose]
def polyVecLpSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r m : ℕ) :
    Submodule ℝ (Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  Submodule.pi Set.univ fun _ ↦ polyLpSubmodule Ω r

/-- Definitional unfolding of `polyVecLpSubmodule`. -/
theorem polyVecLpSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r m : ℕ) :
    polyVecLpSubmodule Ω r m = Submodule.pi Set.univ fun _ ↦ polyLpSubmodule Ω r :=
  rfl

@[grind =]
theorem mem_polyVecLpSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {r m : ℕ}
    {u : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    u ∈ polyVecLpSubmodule Ω r m ↔ ∀ i : Fin m, u i ∈ polyLpSubmodule Ω r := by
  simp [polyVecLpSubmodule_def, Submodule.mem_pi]

/-- Monotonicity of `polyVecLpSubmodule Ω · m` in the polynomial degree `r`. -/
theorem polyVecLpSubmodule_mono {Ω : Opens (EuclideanSpace ℝ (Fin d))} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (m : ℕ) : polyVecLpSubmodule Ω r₁ m ≤ polyVecLpSubmodule Ω r₂ m :=
  Submodule.pi_mono fun _ _ ↦ polyLpSubmodule_mono hr

/-- Vector-valued DG polynomial submodule `[dgSubmodule G Ω r]^m` inside `Fin m → L²(Ω)`. -/
@[expose]
def dgVecSubmodule (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r m : ℕ) :
    Submodule ℝ (Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  Submodule.pi Set.univ fun _ ↦ dgSubmodule G Ω r

/-- Definitional unfolding of `dgVecSubmodule`. -/
theorem dgVecSubmodule_def (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (r m : ℕ) :
    dgVecSubmodule G Ω r m = Submodule.pi Set.univ fun _ ↦ dgSubmodule G Ω r :=
  rfl

@[grind =]
theorem mem_dgVecSubmodule_iff {G : CartesianGrid d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {r m : ℕ}
    {u : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    u ∈ dgVecSubmodule G Ω r m ↔ ∀ i : Fin m, u i ∈ dgSubmodule G Ω r := by
  simp [dgVecSubmodule_def, Submodule.mem_pi]

/-- Monotonicity of `dgVecSubmodule G Ω · m` in the polynomial degree `r`. -/
theorem dgVecSubmodule_mono (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (m : ℕ) :
    dgVecSubmodule G Ω r₁ m ≤ dgVecSubmodule G Ω r₂ m :=
  Submodule.pi_mono fun _ _ ↦ dgSubmodule_mono G Ω hr

/-- Linear map extracting the vector of local polynomial representatives on an active cut cell
`G.cutCell Ω idx`. -/
@[expose]
def vecCellPolyLM (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r m : ℕ)
    (idx : G.Index) (hidx : idx ∈ G.activeCells Ω) :
    dgVecSubmodule G Ω r m →ₗ[ℝ]
      (Fin m → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r) where
  toFun u i := cellPoly G Ω r idx hidx ⟨u.1 i, u.2 i (Set.mem_univ i)⟩
  map_add' u₁ u₂ := by
    funext i
    have hsum :
        (⟨(u₁ + u₂).1 i, (u₁ + u₂).2 i (Set.mem_univ i)⟩ : dgSubmodule G Ω r) =
          ⟨u₁.1 i, u₁.2 i (Set.mem_univ i)⟩ + ⟨u₂.1 i, u₂.2 i (Set.mem_univ i)⟩ := rfl
    rw [hsum]
    exact map_add (cellPolyLM G Ω r idx hidx) _ _
  map_smul' c u := by
    funext i
    have hsmul :
        (⟨(c • u).1 i, (c • u).2 i (Set.mem_univ i)⟩ : dgSubmodule G Ω r) =
          c • ⟨u.1 i, u.2 i (Set.mem_univ i)⟩ := rfl
    rw [hsmul]
    exact map_smul (cellPolyLM G Ω r idx hidx) c _

/-- Definitional unfolding of `vecCellPolyLM`. -/
theorem vecCellPolyLM_def (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r m : ℕ)
    (idx : G.Index) (hidx : idx ∈ G.activeCells Ω) (u : dgVecSubmodule G Ω r m) :
    vecCellPolyLM G Ω r m idx hidx u =
      fun i ↦ cellPoly G Ω r idx hidx ⟨u.1 i, u.2 i (Set.mem_univ i)⟩ :=
  rfl

@[simp, grind =]
theorem vecCellPolyLM_apply (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (r m : ℕ) (idx : G.Index) (hidx : idx ∈ G.activeCells Ω) (u : dgVecSubmodule G Ω r m)
    (i : Fin m) :
    vecCellPolyLM G Ω r m idx hidx u i =
      cellPoly G Ω r idx hidx ⟨u.1 i, u.2 i (Set.mem_univ i)⟩ :=
  rfl

/-- Vector-valued global polynomials belong to the vector-valued DG polynomial space. -/
theorem polyVecLpSubmodule_le_dgVecSubmodule (G : CartesianGrid d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r m : ℕ) :
    polyVecLpSubmodule Ω r m ≤ dgVecSubmodule G Ω r m :=
  Submodule.pi_mono fun _ _ ↦ polyLpSubmodule_le_dgSubmodule G Ω r

/-- On a bounded open domain `Ω`, vector-valued global polynomials belong to `sobolevVecSubmodule`
at every Sobolev order `k`. -/
theorem polyVecLpSubmodule_le_sobolevVecSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r k m : ℕ) :
    polyVecLpSubmodule Ω r m ≤ sobolevVecSubmodule Ω k m :=
  Submodule.pi_mono fun _ _ ↦ polyLpSubmodule_le_sobolevSubmodule Ω hΩb r k

end Submodules

section Intersection

open Filter

variable {d : ℕ}

private lemma coeff_pderiv_eq_zero_of_totalDegree_le {n k : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : q.totalDegree ≤ k) (i : Fin n) {s : Fin n →₀ ℕ} (hs : k ≤ s.degree) :
    (MvPolynomial.pderiv i q).coeff s = 0 := by
  rw [MvPolynomial.coeff_pderiv]
  have hdeg : k < (s + Finsupp.single i 1).degree := by
    rw [map_add, Finsupp.degree_single]
    omega
  have hnotmem : s + Finsupp.single i 1 ∉ q.support := fun hmem ↦ by
    have hle : (s + Finsupp.single i 1).degree ≤ k :=
      (Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem).trans hq
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnotmem, zero_mul]

private lemma pderiv_mem_restrictTotalDegree_pred {n k : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ k) (i : Fin n) :
    MvPolynomial.pderiv i q ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ (k - 1) := by
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  by_contra hgt
  have hne : (MvPolynomial.pderiv i q).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hqdeg : q.totalDegree ≤ k := (MvPolynomial.mem_restrictTotalDegree (Fin n) k q).mp hq
  have hs_ge : k ≤ s.degree := by
    have : ¬ s.sum (fun _ e ↦ e) ≤ k - 1 := hgt
    change k ≤ s.sum (fun _ e ↦ e)
    omega
  exact hne (coeff_pderiv_eq_zero_of_totalDegree_le hqdeg i hs_ge)

private lemma fderiv_apply_mem_polyFunSubmodule {n k : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin n)) (k + 1))
    (v : EuclideanSpace ℝ (Fin n)) :
    (fun x ↦ fderiv ℝ p x v) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin n)) k := by
  obtain ⟨q, hq, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  have hp_eq : p = fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x.ofLp q :=
    funext hpq
  let qv : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.pderiv i q
  have hqv_mem : qv ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ k := by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hpd := pderiv_mem_restrictTotalDegree_pred hq i
    rw [Nat.add_sub_cancel] at hpd
    simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using
      Submodule.smul_mem (MvPolynomial.restrictTotalDegree (Fin n) ℝ k) (v i) hpd
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨qv, hqv_mem, fun x ↦ ?_⟩
  rw [hp_eq, MvPolynomial.fderiv_eval_euclidean_apply]
  simp only [qv, map_sum, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma iteratedFDeriv_succ_eq_zero_of_mem_polyFunSubmodule {n : ℕ} :
    ∀ (r : ℕ) {p : EuclideanSpace ℝ (Fin n) → ℝ},
      p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin n)) r →
      ∀ x : EuclideanSpace ℝ (Fin n), iteratedFDeriv ℝ (r + 1) p x = 0
  | 0, p, hp, x => by
    obtain ⟨q, hq, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
    have hp_eq : p = fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp q :=
      funext hpq
    ext m
    rw [iteratedFDeriv_one_apply, hp_eq, MvPolynomial.fderiv_eval_euclidean_apply, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpd0 : MvPolynomial.pderiv i q = 0 := by
      have hqdeg : q.totalDegree ≤ 0 := (MvPolynomial.mem_restrictTotalDegree (Fin n) 0 q).mp hq
      ext s
      simp [coeff_pderiv_eq_zero_of_totalDegree_le hqdeg i (Nat.zero_le _)]
    simp [hpd0]
  | r + 1, p, hp, x => by
    ext m
    rw [iteratedFDeriv_succ_apply_right, zero_apply]
    have hcd : ContDiff ℝ ⊤ p :=
      (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hp).contDiff
    have hcd_fd : ContDiff ℝ ⊤ (fderiv ℝ p) := hcd.fderiv_right (m := ⊤) (by simp)
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (m (Fin.last (r + 1)))
    have hcomp := ev.iteratedFDeriv_comp_left (n := ⊤) (hcd_fd.contDiffAt (x := x)) (i := r + 1)
      (by simp)
    have hev : (iteratedFDeriv ℝ (r + 1) (fderiv ℝ p) x (Fin.init m))
        (m (Fin.last (r + 1))) =
        iteratedFDeriv ℝ (r + 1) (fun y ↦ fderiv ℝ p y (m (Fin.last (r + 1)))) x (Fin.init m) := by
      have h1 := congrArg (fun M : ContinuousMultilinearMap ℝ _ ℝ ↦ M (Fin.init m)) hcomp
      exact h1.symm
    change (iteratedFDeriv ℝ (r + 1) (fderiv ℝ p) x (Fin.init m)) (m (Fin.last (r + 1))) = 0
    rw [hev, iteratedFDeriv_succ_eq_zero_of_mem_polyFunSubmodule r
      (fderiv_apply_mem_polyFunSubmodule hp (m (Fin.last (r + 1)))) x]
    rfl

private lemma monomial_mul_mem_restrictTotalDegree {n : ℕ} :
    ∀ (k : ℕ) (σ : Fin k → Fin n) (x₀ : EuclideanSpace ℝ (Fin n)),
      (∏ s : Fin k, (MvPolynomial.X (σ s) - MvPolynomial.C (x₀ (σ s)))) ∈
        MvPolynomial.restrictTotalDegree (Fin n) ℝ k
  | 0, _, _ => by
    simp [MvPolynomial.mem_restrictTotalDegree]
  | k + 1, σ, x₀ => by
    rw [Fin.prod_univ_succ]
    have hlin : (MvPolynomial.X (σ 0) - MvPolynomial.C (x₀ (σ 0)) : MvPolynomial (Fin n) ℝ) ∈
        MvPolynomial.restrictTotalDegree (Fin n) ℝ 1 := by
      refine Submodule.sub_mem _ ?_ (MvPolynomial.mem_restrictTotalDegree (Fin n) 1 _ |>.mpr
        (by simp))
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact (MvPolynomial.totalDegree_X _).le
    have htail := monomial_mul_mem_restrictTotalDegree k (fun s ↦ σ s.succ) x₀
    rw [MvPolynomial.mem_restrictTotalDegree] at hlin htail ⊢
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private lemma multilinear_sub_mem_polyFunSubmodule {n : ℕ}
    (k : ℕ)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ M (fun _ : Fin k ↦ y - x₀)) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin n)) k := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hexp : ∀ y : EuclideanSpace ℝ (Fin n),
      (fun _ : Fin k ↦ y - x₀) = fun _ : Fin k ↦ ∑ j : Fin n, (y j - x₀ j) • b j := by
    intro y
    ext1 _
    have hrep := (b.sum_repr' (y - x₀)).symm
    simpa [b, EuclideanSpace.basisFun_apply, PiLp.inner_apply, PiLp.sub_apply] using hrep
  have hform : ∀ y : EuclideanSpace ℝ (Fin n),
      M (fun _ : Fin k ↦ y - x₀) =
        ∑ σ : Fin k → Fin n,
          M (fun s ↦ b (σ s)) * ∏ s : Fin k, (y (σ s) - x₀ (σ s)) := by
    intro y
    rw [hexp y, ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [M.map_smul_univ, smul_eq_mul, mul_comm]
  let Q : MvPolynomial (Fin n) ℝ :=
    ∑ σ : Fin k → Fin n,
      MvPolynomial.C (M (fun s ↦ b (σ s))) *
        ∏ s : Fin k, (MvPolynomial.X (σ s) - MvPolynomial.C (x₀ (σ s)))
  have hQ : Q ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ k := by
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using
      Submodule.smul_mem (MvPolynomial.restrictTotalDegree (Fin n) ℝ k) _
        (monomial_mul_mem_restrictTotalDegree k σ x₀)
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨Q, hQ, fun y ↦ ?_⟩
  rw [hform y]
  simp only [Q, map_sum, map_mul, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma iteratedDeriv_comp_add_smul_of_isOpen {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g Ω)
    (x₀ v : EuclideanSpace ℝ (Fin n)) :
    ∀ (k : ℕ) {t : ℝ}, x₀ + t • v ∈ Ω →
      iteratedDeriv k (fun s : ℝ ↦ g (x₀ + s • v)) t =
        iteratedFDeriv ℝ k g (x₀ + t • v) (fun _ ↦ v)
  | 0, t, _ => by simp [iteratedDeriv_zero]
  | k + 1, t, ht => by
    let S : Set ℝ := {s : ℝ | x₀ + s • v ∈ Ω}
    have hS_open : IsOpen S :=
      hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hev : iteratedDeriv k (fun s : ℝ ↦ g (x₀ + s • v)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ iteratedFDeriv ℝ k g (x₀ + s • v) (fun _ ↦ v) := by
      filter_upwards [hS_open.mem_nhds ht] with s hs
      exact iteratedDeriv_comp_add_smul_of_isOpen hΩ hg x₀ v k hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hcd_k : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k g) (x₀ + t • v) :=
      (hg.contDiffAt (hΩ.mem_nhds ht)).iteratedFDeriv_right (m := 1) (by simp)
    have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) (x₀ + t • v) :=
      hcd_k.differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
    let applyV : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ]
        ℝ := ContinuousMultilinearMap.apply ℝ _ ℝ (fun _ ↦ v)
    have happly := applyV.hasFDerivAt.comp (x₀ + t • v) hdiff_k.hasFDerivAt
    have hcomp_d := happly.comp_hasDerivAt t hline
    change deriv ((applyV ∘ iteratedFDeriv ℝ k g) ∘ fun s : ℝ ↦ x₀ + s • v) t = _
    rw [hcomp_d.deriv]
    change applyV (fderiv ℝ (iteratedFDeriv ℝ k g) (x₀ + t • v) v) = _
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private lemma exists_forall_wkp_of_iteratedGradient_eq_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    (w : TauCeti.Wkp volume Ω 2 (r + 1))
    (hgrad0 : TauCeti.Wkp.iteratedGradient r w = 0) :
    ∀ m : ℕ, ∃ wm : TauCeti.Wkp volume Ω 2 m,
      TauCeti.Wkp.value m wm = TauCeti.Wkp.value (r + 1) w := by
  have hup : ∀ j : ℕ, ∃ wj : TauCeti.Wkp volume Ω 2 (r + j + 1),
      TauCeti.Wkp.value (r + j + 1) wj = TauCeti.Wkp.value (r + 1) w ∧
      TauCeti.Wkp.iteratedGradient (r + j) wj = 0 := by
    intro j
    induction j with
    | zero => exact ⟨w, rfl, hgrad0⟩
    | succ j ih =>
      obtain ⟨wj, hvj, hgj⟩ := ih
      have h0 : ((0 : Lp (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin n)) (r + j + 1)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
            EuclideanSpace ℝ (Fin n) →
              TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin n)) (r + j + 1)) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 :=
        Lp.coeFn_zero _ _ _
      have h0_prev : ((0 : Lp (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin n)) (r + j)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
            EuclideanSpace ℝ (Fin n) →
              TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin n)) (r + j)) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 :=
        Lp.coeFn_zero _ _ _
      have hweak : TauCeti.HasWeakFDerivOn volume Ω (TauCeti.Wkp.iteratedGradient (r + j) wj)
          (0 : Lp (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin n)) (r + j + 1)) 2
            (volume.restrict (Ω : Set _))) :=
        (TauCeti.hasWeakFDerivOn_zero.congr_ae (by rw [hgj]; exact h0_prev.symm)).congr_ae_deriv
          h0.symm
      exact ⟨TauCeti.Wkp.mk (r + j) wj 0 hweak,
        (TauCeti.Wkp.value_mk (r + j) wj 0 hweak).trans hvj,
        TauCeti.Wkp.iteratedGradient_mk (r + j) wj 0 hweak⟩
  intro m
  by_cases hm : m ≤ r + 1
  · exact ⟨FiniteElement.lowerOrderN Ω hm w, FiniteElement.value_lowerOrderN Ω hm w⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hm)
    have hm_eq : r + j + 1 = m := by omega
    obtain ⟨wj, hvj, -⟩ := hup j
    subst hm_eq
    exact ⟨wj, hvj⟩

/-- **Intersection of regular Sobolev and broken DG polynomial spaces**: on an open preconnected
bounded domain `Ω ⊆ G.domain`, for every `r : ℕ`,
`sobolevSubmodule Ω (r + 1) ⊓ dgSubmodule G Ω r = polyLpSubmodule Ω r`. -/
theorem sobolevSubmodule_inf_dgSubmodule_eq (G : CartesianGrid d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    (hΩconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ) :
    sobolevSubmodule Ω (r + 1) ⊓ dgSubmodule G Ω r = polyLpSubmodule Ω r := by
  have hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    G.isBounded_domain.subset hΩsub
  refine le_antisymm ?_
    (le_inf (polyLpSubmodule_le_sobolevSubmodule Ω hΩb r (r + 1))
      (polyLpSubmodule_le_dgSubmodule G Ω r))
  intro u hu
  rw [Submodule.mem_inf, mem_sobolevSubmodule_iff, mem_dgSubmodule_iff] at hu
  obtain ⟨⟨w, rfl⟩, hudg⟩ := hu
  have hgrad_cell : ∀ idx ∈ G.activeCells Ω,
      (TauCeti.Wkp.iteratedGradient r w :
        EuclideanSpace ℝ (Fin d) → TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) r) =ᵐ[
        volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    intro idx hidx
    let p := cellPoly G Ω r idx hidx ⟨TauCeti.Wkp.value (r + 1) w, hudg⟩
    have hcd : ContDiff ℝ ⊤ p.1 :=
      (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule p.2).contDiff
    let w_idx := TauCeti.Wkp.restrictL (G.cutCell_le_domain Ω idx) (r + 1) w
    have hv_idx : (TauCeti.Wkp.value (r + 1) w_idx : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))] p.1 :=
      (TauCeti.Wkp.value_restrictL_ae (G.cutCell_le_domain Ω idx) (r + 1) w).trans
        (cellPoly_ae_eq G Ω r idx hidx ⟨TauCeti.Wkp.value (r + 1) w, hudg⟩)
    have hchain := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn r w_idx
      ((hcd.of_le le_top).contDiffOn) hv_idx
    have hres := TauCeti.Wkp.iteratedGradient_restrictL_ae (G.cutCell_le_domain Ω idx) r w
    filter_upwards [hres, hchain] with x hx_res hx_ch
    have hnorm0 : ‖TauCeti.iteratedGradientChain p.1 r x‖ = 0 := by
      rw [TauCeti.norm_iteratedGradientChain,
        iteratedFDeriv_succ_eq_zero_of_mem_polyFunSubmodule r p.2 x, norm_zero]
    rw [← hx_res, hx_ch, norm_eq_zero.mp hnorm0, Pi.zero_apply]
  have hgrad0 : TauCeti.Wkp.iteratedGradient r w = 0 := by
    apply Lp.ext
    have hae_union : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        x ∈ ⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) := by
      have hnull := G.volume_diff_biUnion_cutCell_eq_zero Ω hΩsub
      have hnull' : volume {x : EuclideanSpace ℝ (Fin d) |
          ¬ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
            x ∈ ⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))))} =
          0 := by
        convert hnull using 2
        ext x
        simp
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      exact ae_iff.mpr hnull'
    have hae_each : ∀ idx ∈ G.activeCells Ω,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          x ∈ (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) →
            TauCeti.Wkp.iteratedGradient r w x = 0 := fun idx hidx ↦ by
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      have h1 := (ae_restrict_iff' (G.cutCell Ω idx).isOpen.measurableSet).mp
        (hgrad_cell idx hidx)
      filter_upwards [h1] with x hx _ hxcell
      exact hx hxcell
    have h0_ae : ((0 : Lp (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) r) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) →
            TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) r) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
      Lp.coeFn_zero _ _ _
    filter_upwards [hae_union, (Filter.eventually_all_finset (G.activeCells Ω)).mpr hae_each,
      h0_ae] with x hx_u hx_each hx0
    rw [mem_iUnion₂] at hx_u
    obtain ⟨idx, hidx, hxcell⟩ := hx_u
    exact (hx_each idx hidx hxcell).trans hx0.symm
  obtain ⟨g, hg_cd, hug⟩ := TauCeti.exists_contDiffOn_ae_eq_of_forall_wkp
    (u := (TauCeti.Wkp.value (r + 1) w : EuclideanSpace ℝ (Fin d) → ℝ))
    fun m ↦ by
      obtain ⟨wm, hwm⟩ := exists_forall_wkp_of_iteratedGradient_eq_zero w hgrad0 m
      exact ⟨wm, by rw [hwm]⟩
  have hg_fderiv0 : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      iteratedFDeriv ℝ (r + 1) g x = 0 := by
    have hae_g0 : (fun x ↦ ‖iteratedFDeriv ℝ (r + 1) g x‖) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      have hchain := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn r w
        (hg_cd.of_le (by simp)) hug
      have h0_ae : ((0 : Lp (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) r) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
            EuclideanSpace ℝ (Fin d) →
              TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) r) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
        Lp.coeFn_zero _ _ _
      filter_upwards [hchain, h0_ae] with x hx_ch hx0
      have hzero : TauCeti.Wkp.iteratedGradient r w x = 0 := by rw [hgrad0]; exact hx0
      have hc0 : TauCeti.iteratedGradientChain g r x = 0 := hx_ch.symm.trans hzero
      have hn : ‖iteratedFDeriv ℝ (r + 1) g x‖ = 0 := by
        rw [← TauCeti.norm_iteratedGradientChain, hc0, norm_zero]
      exact hn
    have hcont_norm : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ (r + 1) g x‖)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hg_cd Ω.isOpen (by simp)).norm
    have hon := Measure.eqOn_open_of_ae_eq hae_g0 Ω.isOpen hcont_norm continuousOn_const
    intro x hx
    exact norm_eq_zero.mp (hon hx)
  let T : EuclideanSpace ℝ (Fin d) → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r :=
    fun x₀ ↦
      ∑ k : Fin (r + 1),
        (⟨fun y ↦ ((Nat.factorial k.1 : ℕ) : ℝ)⁻¹ *
            iteratedFDeriv ℝ k.1 g x₀ (fun _ ↦ y - x₀),
          Module.polyFunSubmodule_mono (Nat.le_of_lt_succ k.2)
            (Submodule.smul_mem _ ((Nat.factorial k.1 : ℕ) : ℝ)⁻¹
              (multilinear_sub_mem_polyFunSubmodule k.1 (iteratedFDeriv ℝ k.1 g x₀) x₀))⟩ :
          Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r)
  have hT_ball : ∀ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ ρ > 0, Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        ∀ y ∈ Metric.ball x₀ ρ, g y = (T x₀).1 y := by
    intro x₀ hx₀
    obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
    refine ⟨ρ, hρ, hρΩ, fun y hy ↦ ?_⟩
    let φ : ℝ → ℝ := fun t ↦ g (x₀ + t • (y - x₀))
    have hline_in : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        x₀ + t • (y - x₀) ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      refine hρΩ ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      have hdist : ‖y - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hdist
    have hφ_cd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ (r + 1) φ t := fun t ht ↦ by
      have hg_at : ContDiffAt ℝ (r + 1) g (x₀ + t • (y - x₀)) :=
        (hg_cd.contDiffAt (Ω.isOpen.mem_nhds (hline_in t ht))).of_le (by simp)
      exact hg_at.comp t (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    have hφ_der : ∀ t ∈ Set.uIoo (0 : ℝ) 1, |iteratedDeriv (r + 1) φ t| ≤ 0 := fun t ht ↦ by
      have ht_in : t ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoo_subset_uIcc_self ht
      rw [iteratedDeriv_comp_add_smul_of_isOpen Ω.isOpen hg_cd x₀ (y - x₀) (r + 1)
        (hline_in t ht_in), hg_fderiv0 _ (hline_in t ht_in)]
      simp
    have hrem := TauCeti.abs_sub_taylorWithinEval_le hφ_cd hφ_der
    simp only [zero_mul, zero_div, abs_nonpos_iff, sub_eq_zero] at hrem
    have hφ1 : φ 1 = g y := by simp [φ]
    have htay : taylorWithinEval φ r Set.univ 0 1 = (T x₀).1 y := by
      rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
      have hTval : (T x₀).1 y = ∑ k : Fin (r + 1),
          ((Nat.factorial k.1 : ℕ) : ℝ)⁻¹ * iteratedFDeriv ℝ k.1 g x₀ (fun _ ↦ y - x₀) := by
        simp [T]
      rw [hTval]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sub_zero, one_pow, mul_one, smul_eq_mul, iteratedDerivWithin_univ,
        iteratedDeriv_comp_add_smul_of_isOpen Ω.isOpen hg_cd x₀ (y - x₀) k.1
          (hline_in 0 (Set.left_mem_uIcc))]
      simp
    exact hφ1.symm.trans (hrem.trans htay)
  have hT_loc : ∀ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ᶠ x₁ in nhdsWithin x₀ (Ω : Set (EuclideanSpace ℝ (Fin d))), T x₁ = T x₀ := by
    intro x₀ hx₀
    obtain ⟨ρ₀, hρ₀, hρ₀Ω, hT₀⟩ := hT_ball x₀ hx₀
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hρ₀)] with x₁ hx₁
    obtain ⟨ρ₁, hρ₁, _, hT₁⟩ := hT_ball x₁ (hρ₀Ω hx₁)
    let U := Metric.ball x₁ ρ₁ ∩ Metric.ball x₀ ρ₀
    have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hU_ne : U.Nonempty := ⟨x₁, Metric.mem_ball_self hρ₁, hx₁⟩
    have hU_int : (interior U).Nonempty := by simpa [hU_open.interior_eq] using hU_ne
    have hon : ∀ z ∈ U, (T x₁).1 z - (T x₀).1 z = 0 := fun z hz ↦ by
      rw [← hT₁ z hz.1, ← hT₀ z hz.2, sub_self]
    have hzero : (T x₁).1 - (T x₀).1 = 0 :=
      FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hU_int (T x₁ - T x₀).2 hon
    exact Subtype.ext (sub_eq_zero.mp hzero)
  rcases (Ω : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hΩempty | ⟨x₀, hx₀⟩
  · refine mem_polyLpSubmodule_iff.mpr ⟨0, Submodule.zero_mem _, ?_⟩
    simp [hΩempty, EventuallyEq]
  · refine mem_polyLpSubmodule_iff.mpr ⟨(T x₀).1, (T x₀).2, ?_⟩
    have hg_eq : Set.EqOn g (T x₀).1 (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx
      obtain ⟨ρ, hρ, -, hTx⟩ := hT_ball x hx
      have hconst := hΩconn.apply_eq_of_eventually_eq hT_loc hx hx₀
      rw [hTx x (Metric.mem_ball_self hρ), hconst]
    refine hug.trans ?_
    rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    exact Eventually.of_forall hg_eq

/-- **Vector-valued intersection of regular Sobolev and broken DG polynomial spaces**: on an open
preconnected bounded domain `Ω ⊆ G.domain`, for every `r, m : ℕ`,
`sobolevVecSubmodule Ω (r + 1) m ⊓ dgVecSubmodule G Ω r m = polyVecLpSubmodule Ω r m`. -/
theorem sobolevVecSubmodule_inf_dgVecSubmodule_eq (G : CartesianGrid d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    (hΩconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r m : ℕ) :
    sobolevVecSubmodule Ω (r + 1) m ⊓ dgVecSubmodule G Ω r m = polyVecLpSubmodule Ω r m := by
  ext u
  simp only [Submodule.mem_inf, mem_sobolevVecSubmodule_iff, mem_dgVecSubmodule_iff,
    mem_polyVecLpSubmodule_iff, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  have h := SetLike.ext_iff.mp (sobolevSubmodule_inf_dgSubmodule_eq G Ω hΩsub hΩconn r) (u i)
  simpa only [Submodule.mem_inf] using h

end Intersection

section Witnesses

open Filter

private lemma cutTriangleΩ_cell_active_aux :
    let G := uniformUnitSquare2x2
    let i00 : G.Index := G.index2DEquiv (⟨0, G.sizes_pos 0⟩, ⟨0, G.sizes_pos 1⟩)
    let i10 : G.Index := G.index2DEquiv (⟨1, by change 1 < 2; omega⟩, ⟨0, G.sizes_pos 1⟩)
    i00 ∈ G.activeCells cutTriangleΩ ∧
      (G.cutCell cutTriangleΩ i00 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      i10 ∈ G.activeCells cutTriangleΩ ∧
      (G.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      (∀ x ∈ G.cutCell cutTriangleΩ i00, x 0 < 1 / 2) ∧
      (∀ x ∈ G.cutCell cutTriangleΩ i10, 1 / 2 < x 0) := by
  intro G i00 i10
  have h00 : i00 ∈ G.activeCells cutTriangleΩ := by
    rw [CartesianGrid.mem_activeCells_iff]
    refine ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], ?_⟩
    rw [SetLike.mem_coe, CartesianGrid.mem_cutCell_iff, CartesianGrid.mem_cell_iff,
      mem_cutTriangleΩ_iff]
    refine ⟨fun k ↦ ?_, by norm_num⟩
    fin_cases k
    · change 0 + ((0 : ℕ) : ℝ) / 2 * (1 - 0) < (1 / 4 : ℝ) ∧
          (1 / 4 : ℝ) < 0 + ((1 : ℕ) : ℝ) / 2 * (1 - 0)
      norm_num
    · change 0 + ((0 : ℕ) : ℝ) / 2 * (1 - 0) < (1 / 4 : ℝ) ∧
          (1 / 4 : ℝ) < 0 + ((1 : ℕ) : ℝ) / 2 * (1 - 0)
      norm_num
  have h10 : i10 ∈ G.activeCells cutTriangleΩ := by
    rw [CartesianGrid.mem_activeCells_iff]
    refine ⟨WithLp.toLp 2 ![3 / 4, 1 / 8], ?_⟩
    rw [SetLike.mem_coe, CartesianGrid.mem_cutCell_iff, CartesianGrid.mem_cell_iff,
      mem_cutTriangleΩ_iff]
    refine ⟨fun k ↦ ?_, by norm_num⟩
    fin_cases k
    · change 0 + ((1 : ℕ) : ℝ) / 2 * (1 - 0) < (3 / 4 : ℝ) ∧
          (3 / 4 : ℝ) < 0 + ((2 : ℕ) : ℝ) / 2 * (1 - 0)
      norm_num
    · change 0 + ((0 : ℕ) : ℝ) / 2 * (1 - 0) < (1 / 8 : ℝ) ∧
          (1 / 8 : ℝ) < 0 + ((1 : ℕ) : ℝ) / 2 * (1 - 0)
      norm_num
  refine ⟨h00, G.mem_activeCells_iff.mp h00, h10, G.mem_activeCells_iff.mp h10, ?_, ?_⟩
  · intro x hx
    rw [CartesianGrid.mem_cutCell_iff, CartesianGrid.mem_cell_iff] at hx
    have hx0 := (hx.1 0).2
    have heq : G.coords 0 (i00 0).succ = 1 / 2 := by
      change 0 + ((1 : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) = 1 / 2
      norm_num
    linarith
  · intro x hx
    rw [CartesianGrid.mem_cutCell_iff, CartesianGrid.mem_cell_iff] at hx
    have hx0 := (hx.1 0).1
    have heq : G.coords 0 (i10 0).castSucc = 1 / 2 := by
      change 0 + ((1 : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) = 1 / 2
      norm_num
    linarith

private lemma uniformUnitSquare2x2_index_zero_eq (idx : uniformUnitSquare2x2.Index) :
    (idx 0).val = 0 ∨ (idx 0).val = 1 := by
  have hlt : (idx 0).val < 2 := by
    change (idx 0).val < uniformUnitSquare2x2.sizes 0
    exact (idx 0).isLt
  omega

/-- Positive/negative witness on `uniformUnitSquare2x2` and `cutTriangleΩ`:
the piecewise-constant step function equal to `1` for `x 0 < 1 / 2` and `0` for `1 / 2 ≤ x 0`
belongs to `dgSubmodule uniformUnitSquare2x2 cutTriangleΩ 0`, does not belong to
`polyLpSubmodule cutTriangleΩ 0`, and consequently does not belong to
`sobolevSubmodule cutTriangleΩ 1`. -/
private theorem cutTriangleΩ_dg_strict_superset_poly_witness :
    let G := uniformUnitSquare2x2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x 0 < 1 / 2 then 1 else 0
    ∃ u : Lp ℝ 2 (volume.restrict (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2)))),
      (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (cutTriangleΩ : Set _)] f ∧
      u ∈ dgSubmodule G cutTriangleΩ 0 ∧
      u ∉ polyLpSubmodule cutTriangleΩ 0 ∧
      u ∉ sobolevSubmodule cutTriangleΩ 1 := by
  intro G f
  have hf_meas : AEStronglyMeasurable f
      (volume.restrict (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 < 1 / 2} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
        continuous_const).measurableSet
    have hind : f = {x : EuclideanSpace ℝ (Fin 2) | x 0 < 1 / 2}.indicator (fun _ ↦ 1) := by
      ext x
      simp [f, Set.indicator]
    rw [hind]
    exact aestronglyMeasurable_const.indicator hset
  have hbdd : Bornology.IsBounded (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2))) :=
    G.isBounded_domain.subset cutTriangleΩ_subset_domain
  have hfin : IsFiniteMeasure (volume.restrict (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) hbdd.isCompact_closure.measure_lt_top⟩
  have hf_memLp : MemLp f 2 (volume.restrict (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MemLp.of_bound hf_meas 1 (Eventually.of_forall fun x ↦ by
      dsimp only [f]
      split_ifs <;> norm_num)
  let u := hf_memLp.toLp f
  have hu_ae : (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (cutTriangleΩ : Set _)] f :=
    hf_memLp.coeFn_toLp
  have hu_dg : u ∈ dgSubmodule G cutTriangleΩ 0 := by
    rw [mem_dgSubmodule_iff]
    intro idx _
    rcases uniformUnitSquare2x2_index_zero_eq idx with h0 | h1
    · refine ⟨fun _ ↦ 1, Module.mem_polyFunSubmodule_euclidean_iff.mpr
        ⟨MvPolynomial.C 1, MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mpr (by simp),
          fun _ ↦ by simp⟩, ?_⟩
      have hae_cut := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ idx)) hu_ae
      filter_upwards [hae_cut, ae_restrict_mem (G.cutCell cutTriangleΩ idx).isOpen.measurableSet]
        with x hx hmem
      have hx0 : x 0 < 1 / 2 := by
        simp only [SetLike.mem_coe] at hmem
        rw [CartesianGrid.mem_cutCell_iff, CartesianGrid.mem_cell_iff] at hmem
        have hlt := (hmem.1 0).2
        have heq : G.coords 0 (idx 0).succ = 1 / 2 := by
          change 0 + (((idx 0).succ : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) = 1 / 2
          rw [Fin.val_succ, h0]
          norm_num
        linarith
      exact hx.trans (by dsimp only [f]; split_ifs <;> [rfl; contradiction])
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      have hae_cut := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ idx)) hu_ae
      filter_upwards [hae_cut, ae_restrict_mem (G.cutCell cutTriangleΩ idx).isOpen.measurableSet]
        with x hx hmem
      have hx0 : ¬ x 0 < 1 / 2 := by
        simp only [SetLike.mem_coe] at hmem
        rw [CartesianGrid.mem_cutCell_iff, CartesianGrid.mem_cell_iff] at hmem
        have hgt := (hmem.1 0).1
        have heq : G.coords 0 (idx 0).castSucc = 1 / 2 := by
          change 0 + (((idx 0).castSucc : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) = 1 / 2
          rw [Fin.val_castSucc, h1]
          norm_num
        linarith
      exact hx.trans (by dsimp only [f]; split_ifs <;> [contradiction; rfl])
  have hu_npoly : u ∉ polyLpSubmodule cutTriangleΩ 0 := by
    rw [mem_polyLpSubmodule_iff]
    rintro ⟨p, hp, hup⟩
    obtain ⟨_, h00_ne, _, h10_ne, h00_lt, h10_gt⟩ := cutTriangleΩ_cell_active_aux
    let i00 := G.index2DEquiv (⟨0, G.sizes_pos 0⟩, ⟨0, G.sizes_pos 1⟩)
    let i10 := G.index2DEquiv (⟨1, by change 1 < 2; omega⟩, ⟨0, G.sizes_pos 1⟩)
    have hcont_p : Continuous p :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
    have hp1 : Set.EqOn p (fun _ ↦ 1) (G.cutCell cutTriangleΩ i00 : Set _) := by
      have hae1 : p =ᵐ[volume.restrict (G.cutCell cutTriangleΩ i00 : Set _)] fun _ ↦ (1 : ℝ) := by
        have hsub1 := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ i00)) hup
        have hsub2 := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ i00)) hu_ae
        filter_upwards [hsub1, hsub2,
          ae_restrict_mem (G.cutCell cutTriangleΩ i00).isOpen.measurableSet] with x hx1 hx2 hxmem
        have h00 := h00_lt x hxmem
        exact (hx1.symm.trans hx2).trans (by dsimp only [f]; split_ifs <;> [rfl; contradiction])
      exact Measure.eqOn_open_of_ae_eq hae1 (G.cutCell cutTriangleΩ i00).isOpen
        hcont_p.continuousOn continuousOn_const
    have hp0 : Set.EqOn p 0 (G.cutCell cutTriangleΩ i10 : Set _) := by
      have hae0 : p =ᵐ[volume.restrict (G.cutCell cutTriangleΩ i10 : Set _)] 0 := by
        have hsub1 := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ i10)) hup
        have hsub2 := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ i10)) hu_ae
        filter_upwards [hsub1, hsub2,
          ae_restrict_mem (G.cutCell cutTriangleΩ i10).isOpen.measurableSet] with x hx1 hx2 hxmem
        have h10 : ¬ x 0 < 1 / 2 := not_lt.mpr (h10_gt x hxmem).le
        exact (hx1.symm.trans hx2).trans (by dsimp only [f]; split_ifs <;> [contradiction; rfl])
      exact Measure.eqOn_open_of_ae_eq hae0 (G.cutCell cutTriangleΩ i10).isOpen
        hcont_p.continuousOn continuousOn_const
    have hint10 :
        (interior (G.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
      simpa [(G.cutCell cutTriangleΩ i10).isOpen.interior_eq] using h10_ne
    have hp_zero : p = 0 := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint10 hp hp0
    obtain ⟨x₀, hx₀⟩ := h00_ne
    have h01 : (0 : ℝ) = 1 := by
      have h1 := hp1 hx₀
      rw [hp_zero] at h1
      exact h1
    exact zero_ne_one h01
  have hu_nsob : u ∉ sobolevSubmodule cutTriangleΩ 1 := by
    intro husob
    have hinf : u ∈ sobolevSubmodule cutTriangleΩ 1 ⊓ dgSubmodule G cutTriangleΩ 0 :=
      ⟨husob, hu_dg⟩
    rw [sobolevSubmodule_inf_dgSubmodule_eq G cutTriangleΩ cutTriangleΩ_subset_domain
      convex_cutTriangleΩ.isPreconnected 0] at hinf
    exact hu_npoly hinf
  exact ⟨u, hu_ae, hu_dg, hu_npoly, hu_nsob⟩

/-- Sharpness witness for `sobolevSubmodule_inf_dgSubmodule_eq`:
the continuous piecewise-linear hat function `max 0 (1 / 2 - x 0)` lies in
`dgSubmodule uniformUnitSquare2x2 cutTriangleΩ 1`, lies outside `polyLpSubmodule cutTriangleΩ 1`,
and consequently cannot lie in `sobolevSubmodule cutTriangleΩ 2` (despite being continuous). -/
private theorem cutTriangleΩ_intersection_degree_sharpness_witness :
    let G := uniformUnitSquare2x2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max 0 (1 / 2 - x 0)
    ∃ u : Lp ℝ 2 (volume.restrict (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2)))),
      (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (cutTriangleΩ : Set _)] f ∧
      u ∈ dgSubmodule G cutTriangleΩ 1 ∧
      u ∉ polyLpSubmodule cutTriangleΩ 1 ∧
      u ∉ sobolevSubmodule cutTriangleΩ 2 := by
  intro G f
  have hbdd : Bornology.IsBounded (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2))) :=
    G.isBounded_domain.subset cutTriangleΩ_subset_domain
  have hcont_f : Continuous f :=
    continuous_const.max
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous)
  have hf_memLp : MemLp f 2 (volume.restrict (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hcont_f.continuousOn.memLp_restrict_of_subset_isCompact hbdd.isCompact_closure
      cutTriangleΩ.isOpen.measurableSet subset_closure 2
  let u := hf_memLp.toLp f
  have hu_ae : (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (cutTriangleΩ : Set _)] f :=
    hf_memLp.coeFn_toLp
  have hu_dg : u ∈ dgSubmodule G cutTriangleΩ 1 := by
    rw [mem_dgSubmodule_iff]
    intro idx _
    rcases uniformUnitSquare2x2_index_zero_eq idx with h0 | h1
    · refine ⟨fun x ↦ 1 / 2 - x 0, Module.mem_polyFunSubmodule_euclidean_iff.mpr
        ⟨MvPolynomial.C (1 / 2) - MvPolynomial.X 0, ?_, fun x ↦ by simp⟩, ?_⟩
      · refine Submodule.sub_mem _
          (MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mpr (by simp))
          (MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mpr (MvPolynomial.totalDegree_X _).le)
      · have hae_cut := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ idx)) hu_ae
        filter_upwards [hae_cut, ae_restrict_mem (G.cutCell cutTriangleΩ idx).isOpen.measurableSet]
          with x hx hmem
        have hx0 : x 0 < 1 / 2 := by
          simp only [SetLike.mem_coe] at hmem
          rw [CartesianGrid.mem_cutCell_iff, CartesianGrid.mem_cell_iff] at hmem
          have hlt := (hmem.1 0).2
          have heq : G.coords 0 (idx 0).succ = 1 / 2 := by
            change 0 + (((idx 0).succ : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) = 1 / 2
            rw [Fin.val_succ, h0]
            norm_num
          linarith
        exact hx.trans (max_eq_right (by linarith))
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      have hae_cut := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ idx)) hu_ae
      filter_upwards [hae_cut, ae_restrict_mem (G.cutCell cutTriangleΩ idx).isOpen.measurableSet]
        with x hx hmem
      have hx0 : 1 / 2 < x 0 := by
        simp only [SetLike.mem_coe] at hmem
        rw [CartesianGrid.mem_cutCell_iff, CartesianGrid.mem_cell_iff] at hmem
        have hgt := (hmem.1 0).1
        have heq : G.coords 0 (idx 0).castSucc = 1 / 2 := by
          change 0 + (((idx 0).castSucc : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) = 1 / 2
          rw [Fin.val_castSucc, h1]
          norm_num
        linarith
      exact hx.trans (max_eq_left (by linarith))
  have hu_npoly : u ∉ polyLpSubmodule cutTriangleΩ 1 := by
    rw [mem_polyLpSubmodule_iff]
    rintro ⟨p, hp, hup⟩
    obtain ⟨_, _, _, h10_ne, h00_lt, h10_gt⟩ := cutTriangleΩ_cell_active_aux
    let i00 := G.index2DEquiv (⟨0, G.sizes_pos 0⟩, ⟨0, G.sizes_pos 1⟩)
    let i10 := G.index2DEquiv (⟨1, by change 1 < 2; omega⟩, ⟨0, G.sizes_pos 1⟩)
    have hcont_p : Continuous p :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
    have hp00 : Set.EqOn p (fun x ↦ 1 / 2 - x 0) (G.cutCell cutTriangleΩ i00 : Set _) := by
      have hae00 : p =ᵐ[volume.restrict (G.cutCell cutTriangleΩ i00 : Set _)]
          fun x ↦ 1 / 2 - x 0 := by
        have hsub1 := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ i00)) hup
        have hsub2 := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ i00)) hu_ae
        filter_upwards [hsub1, hsub2,
          ae_restrict_mem (G.cutCell cutTriangleΩ i00).isOpen.measurableSet] with x hx1 hx2 hxmem
        exact (hx1.symm.trans hx2).trans (max_eq_right (by linarith [h00_lt x hxmem]))
      exact Measure.eqOn_open_of_ae_eq hae00 (G.cutCell cutTriangleΩ i00).isOpen
        hcont_p.continuousOn
        (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).continuousOn
    have hp10 : Set.EqOn p 0 (G.cutCell cutTriangleΩ i10 : Set _) := by
      have hae10 : p =ᵐ[volume.restrict (G.cutCell cutTriangleΩ i10 : Set _)] 0 := by
        have hsub1 := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ i10)) hup
        have hsub2 := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain cutTriangleΩ i10)) hu_ae
        filter_upwards [hsub1, hsub2,
          ae_restrict_mem (G.cutCell cutTriangleΩ i10).isOpen.measurableSet] with x hx1 hx2 hxmem
        exact (hx1.symm.trans hx2).trans (max_eq_left (by linarith [h10_gt x hxmem]))
      exact Measure.eqOn_open_of_ae_eq hae10 (G.cutCell cutTriangleΩ i10).isOpen
        hcont_p.continuousOn continuousOn_const
    have hint10 :
        (interior (G.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
      simpa [(G.cutCell cutTriangleΩ i10).isOpen.interior_eq] using h10_ne
    have hp_zero : p = 0 := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint10 hp hp10
    have hx₀ : WithLp.toLp 2 ![1 / 4, 1 / 4] ∈ G.cutCell cutTriangleΩ i00 := by
      rw [CartesianGrid.mem_cutCell_iff, CartesianGrid.mem_cell_iff, mem_cutTriangleΩ_iff]
      refine ⟨fun k ↦ ?_, by norm_num⟩
      fin_cases k
      · change 0 + ((0 : ℕ) : ℝ) / 2 * (1 - 0) < (1 / 4 : ℝ) ∧
            (1 / 4 : ℝ) < 0 + ((1 : ℕ) : ℝ) / 2 * (1 - 0)
        norm_num
      · change 0 + ((0 : ℕ) : ℝ) / 2 * (1 - 0) < (1 / 4 : ℝ) ∧
            (1 / 4 : ℝ) < 0 + ((1 : ℕ) : ℝ) / 2 * (1 - 0)
        norm_num
    have h0eq := hp00 hx₀
    rw [hp_zero] at h0eq
    norm_num at h0eq
  have hu_nsob : u ∉ sobolevSubmodule cutTriangleΩ 2 := by
    intro husob
    have hinf : u ∈ sobolevSubmodule cutTriangleΩ 2 ⊓ dgSubmodule G cutTriangleΩ 1 :=
      ⟨husob, hu_dg⟩
    rw [sobolevSubmodule_inf_dgSubmodule_eq G cutTriangleΩ cutTriangleΩ_subset_domain
      convex_cutTriangleΩ.isPreconnected 1] at hinf
    exact hu_npoly hinf
  exact ⟨u, hu_ae, hu_dg, hu_npoly, hu_nsob⟩

end Witnesses

end PaperLib.NumericalAnalysis.CutCellDG

end
