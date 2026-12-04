module

public import PaperLib.AlgebraicGeometry.Toric.CoxRing
public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Basic
public import PaperLib.Geometry.Toric.SimplicialCone
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Twisted Sectors, Star Combinatorics, Quotient Volumes, and Interior Cones of Simplicial Fans

For a finite simplicial fan `Φ` in an integral lattice `i : N →+ V`, this module establishes the
combinatorial and geometric foundations underlying Borisov–Chen–Smith / Borisov–Horja orbifold
cohomology and combinatorial K-theory:

- **Twisted sectors (`Fan.BoxSector`) and duality**: lattice points `γ : N` in the half-open box
  `∑_{ρ ∈ σ(1)} γ_ρ v_ρ` (`0 ≤ γ_ρ < 1`), their unique minimal containing cone `BoxSector.minCone`,
  unique rational barycentric coordinates `BoxSector.coord`, involutive duality `BoxSector.dual`,
  the trivial sector `BoxSector.trivial`, and the bijection with `N_σ / N_{σ, ray}` yielding
  `|Box(σ)| = coneMultiplicity(σ)` and finiteness of `Box(Φ)`.
- **Star combinatorics and quotient cone volumes**: `Fan.starCones`, `Fan.starRays`,
  `Fan.starLinkRays`, and the quotient-fan lattice volume
  `Fan.quotientConeVol Φ τ σ = [N : N_τ + N_{σ, ray}]`, together with the multiplicity factorization
  `quotientConeVol Φ τ σ * coneBoxCard Φ τ = coneMultiplicity σ` and the codimension-one
  wall-crossing index formula.
- **Interior cones and wall balancing**: `Fan.IsInteriorCone`
  (`intrinsicInterior ℝ σ ⊆ interior |Φ|`), upward closure under cone inclusion, full-dimensional
  and complete-fan criteria, and the exact two-sided wall-balancing theorem for codimension-one
  interior cones.

## Main declarations

- `TauCeti.Toric.Fan.MemConeBox`, `TauCeti.Toric.Fan.BoxSector`,
  `TauCeti.Toric.Fan.BoxSector.trivial`, `TauCeti.Toric.Fan.BoxSector.minCone`,
  `TauCeti.Toric.Fan.BoxSector.coord`, `TauCeti.Toric.Fan.BoxSector.dual`,
  `TauCeti.Toric.Fan.BoxSector.dual_dual`, `TauCeti.Toric.Fan.BoxSector.minCone_dual`,
  `TauCeti.Toric.Fan.BoxSector.coord_dual`, `TauCeti.Toric.Fan.coneBoxCard`,
  `TauCeti.Toric.Fan.coneBoxCard_eq_coneMultiplicity`, `TauCeti.Toric.Fan.finite_boxSector`.
- `TauCeti.Toric.Fan.starCones`, `TauCeti.Toric.Fan.starRays`, `TauCeti.Toric.Fan.starLinkRays`,
  `TauCeti.Toric.Fan.quotientConeVol`, `TauCeti.Toric.Fan.quotientConeVol_pos`,
  `TauCeti.Toric.Fan.quotientConeVol_mul_coneBoxCard`,
  `TauCeti.Toric.Fan.quotientConeVol_eq_relIndex_mul_natAbs`.
- `TauCeti.Toric.Fan.IsInteriorCone`, `TauCeti.Toric.Fan.IsInteriorCone.mono`,
  `TauCeti.Toric.Fan.IsComplete.isInteriorCone`,
  `TauCeti.Toric.Fan.isInteriorCone_of_card_eq_finrank`,
  `TauCeti.Toric.Fan.exists_two_maximal_of_isInteriorCone_codim_one`.
-/

@[expose] public section

namespace TauCeti.Toric.Fan

section SimplicialHelpers

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The real images of the primitive ray generators of a simplicial cone of `Φ` are linearly
independent over `ℝ`. -/
theorem linearIndependent_rayGenerator_of_isSimplicial (Φ : Fan i) {σ : Φ.cones}
    (hσ : σ.1.IsSimplicial) :
    LinearIndependent ℝ (fun ρ : Φ.coneRayFinset σ ↦ i (Φ.rayGenerator ρ.1)) := by
  have hli := linearIndependent_primitiveGenerator_of_isSimplicial Φ.lattice
    (Φ.isToricCone σ.2) hσ
  let e : Φ.coneRayFinset σ ≃ ToricRay σ.1 :=
    (Equiv.subtypeEquivRight fun ρ ↦ Φ.mem_coneRayFinset σ ρ).trans (Φ.rayEquiv σ)
  have hcomp : (fun ρ : Φ.coneRayFinset σ ↦ i (Φ.rayGenerator ρ.1)) =
      (fun r : ToricRay σ.1 ↦ i (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) r)) ∘ e := by
    funext ρ
    simp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
      rayEquiv_apply, Φ.primitiveGenerator_toToricRay σ ρ.1 ((Φ.mem_coneRayFinset σ ρ.1).1 ρ.2)]
  rw [hcomp]
  exact hli.comp e e.injective

/-- The number of rays in a simplicial cone `σ` of `Φ` equals `finrank ℝ (span ℝ σ)`. -/
theorem card_coneRayFinset_eq_finrank_span (Φ : Fan i) {σ : Φ.cones} (hσ : σ.1.IsSimplicial) :
    (Φ.coneRayFinset σ).card = Module.finrank ℝ (Submodule.span ℝ (σ.1 : Set V)) := by
  have hsim : IsSimplicialCone i σ.1 := ⟨Φ.isToricCone σ.2, hσ⟩
  rw [hsim.finrank_span]
  let e : Φ.coneRayFinset σ ≃ ToricRay σ.1 :=
    (Equiv.subtypeEquivRight fun ρ ↦ Φ.mem_coneRayFinset σ ρ).trans (Φ.rayEquiv σ)
  rw [← Nat.card_congr e]
  exact ((Nat.card_eq_fintype_card (α := Φ.coneRayFinset σ)).trans (Fintype.card_coe _)).symm

/-- The number of rays of any simplicial cone of `Φ` is at most `Module.finrank ℝ V`. -/
theorem card_coneRayFinset_le_finrank (Φ : Fan i) {σ : Φ.cones} (hσ : σ.1.IsSimplicial) :
    (Φ.coneRayFinset σ).card ≤ Module.finrank ℝ V := by
  have _ := Φ.lattice.finiteDimensional
  rw [Φ.card_coneRayFinset_eq_finrank_span hσ]
  exact Submodule.finrank_le (Submodule.span ℝ (σ.1 : Set V))

/-- A finite sum of elements of a pointed cone `C` lies in a face `F` of `C` only if every summand
lies in `F`. -/
theorem mem_face_of_sum_mem_face {α : Type*} {C F : PointedCone ℝ V} (hF : F.IsFaceOf C)
    {s : Finset α} {f : α → V} (hf : ∀ a ∈ s, f a ∈ C) (hsum : ∑ a ∈ s, f a ∈ F) :
    ∀ a ∈ s, f a ∈ F := by
  classical
  induction s using Finset.induction with
  | empty => intro a ha; exact absurd ha (Finset.notMem_empty a)
  | insert b t hb ih =>
    rw [Finset.sum_insert hb] at hsum
    have hfb : f b ∈ C := hf b (Finset.mem_insert_self b t)
    have hft : ∑ a ∈ t, f a ∈ C := Submodule.sum_mem C fun a ha ↦
      hf a (Finset.mem_insert_of_mem ha)
    have hfbF : f b ∈ F := hF.2 hfb hft zero_lt_one (by simpa using hsum)
    have hftF : ∑ a ∈ t, f a ∈ F := hF.2 hft hfb zero_lt_one (by simpa [add_comm] using hsum)
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | hat
    · exact hfbF
    · exact ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)) hftF a hat

/-- Every vector in a cone `σ` of `Φ` is a nonnegative real linear combination of the primitive
ray generators of `σ`. -/
theorem exists_nonneg_sum_rayGenerator_of_mem (Φ : Fan i) {σ : Φ.cones} {x : V} (hx : x ∈ σ.1) :
    ∃ c : Φ.Ray → ℝ, (∀ ρ, 0 ≤ c ρ) ∧
      x = ∑ ρ ∈ Φ.coneRayFinset σ, c ρ • i (Φ.rayGenerator ρ) := by
  classical
  have hx' : x ∈ PointedCone.hull ℝ ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ σ}) := by
    rwa [Φ.hull_rayGenerator_eq_cone σ]
  obtain ⟨f, hf_supp, hf_nonneg, hfx⟩ := PointedCone.mem_hull_image_iff_linearCombination.1 hx'
  refine ⟨fun ρ ↦ f ρ, hf_nonneg, ?_⟩
  rw [← hfx, Finsupp.linearCombination_apply]
  have hsub : f.support ⊆ Φ.coneRayFinset σ := fun ρ hρ ↦
    (Φ.mem_coneRayFinset σ ρ).2 (hf_supp hρ)
  exact Finsupp.sum_of_support_subset f hsub (fun ρ r ↦ r • i (Φ.rayGenerator ρ))
    (fun _ _ ↦ zero_smul ℝ _)

/-- Uniqueness of coordinates of a vector expressed as a linear combination of the primitive ray
generators of a simplicial cone. -/
theorem eq_of_sum_rayGenerator_eq (Φ : Fan i) {σ : Φ.cones} (hσ : σ.1.IsSimplicial)
    {c₁ c₂ : Φ.Ray → ℝ}
    (h : ∑ ρ ∈ Φ.coneRayFinset σ, c₁ ρ • i (Φ.rayGenerator ρ) =
      ∑ ρ ∈ Φ.coneRayFinset σ, c₂ ρ • i (Φ.rayGenerator ρ)) :
    ∀ ρ ∈ Φ.coneRayFinset σ, c₁ ρ = c₂ ρ := by
  have hli := Φ.linearIndependent_rayGenerator_of_isSimplicial hσ
  have hzero : ∑ ρ : Φ.coneRayFinset σ, (c₁ ρ.1 - c₂ ρ.1) • i (Φ.rayGenerator ρ.1) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_coe_sort (Φ.coneRayFinset σ) (fun ρ ↦ c₁ ρ • i (Φ.rayGenerator ρ)),
      Finset.sum_coe_sort (Φ.coneRayFinset σ) (fun ρ ↦ c₂ ρ • i (Φ.rayGenerator ρ))]
    exact sub_eq_zero.2 h
  have h0 := Fintype.linearIndependent_iff.1 hli (fun ρ : Φ.coneRayFinset σ ↦ c₁ ρ.1 - c₂ ρ.1)
    hzero
  intro ρ hρ
  exact sub_eq_zero.1 (h0 ⟨ρ, hρ⟩)

/-- The ray sublattice of a cone `σ : Φ.cones` equals the `AddSubgroup.closure` of
`Φ.rayGenerator '' Φ.coneRayFinset σ`. -/
theorem raySublattice_eq_closure_coneRayFinset (Φ : Fan i) (σ : Φ.cones) :
    TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2) =
      AddSubgroup.closure (Φ.rayGenerator '' (Φ.coneRayFinset σ : Set Φ.Ray)) := by
  rw [TauCeti.Toric.raySublattice_def]
  congr 1
  ext n
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, mem_coneRayFinset]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨Ray.ofToricRay Φ σ r, Ray.toCone_ofToricRay_le Φ σ r, Φ.rayGenerator_ofToricRay σ r⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ.toToricRay Φ σ hρ, Φ.primitiveGenerator_toToricRay σ ρ hρ⟩

/-- Every element of `raySublattice` of a simplicial cone `σ` is an integer linear combination of
`Φ.rayGenerator ρ` for `ρ ∈ Φ.coneRayFinset σ`. -/
theorem mem_raySublattice_iff_exists_int_sum (Φ : Fan i) {σ : Φ.cones} (hσ : σ.1.IsSimplicial)
    {n : N} :
    n ∈ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2) ↔
      ∃ k : Φ.Ray → ℤ, n = ∑ ρ ∈ Φ.coneRayFinset σ, k ρ • Φ.rayGenerator ρ := by
  classical
  constructor
  · intro hn
    have hsim : IsSimplicialCone i σ.1 := ⟨Φ.isToricCone σ.2, hσ⟩
    let b := hsim.rayBasis Φ.lattice
    have _ := ToricRay.finite_of_fg (Φ.isToricCone σ.2).fg
    let _ := Fintype.ofFinite (ToricRay σ.1)
    let f : Φ.Ray → ℤ := fun ρ ↦
      if hρ : ρ.toCone ≤ σ then b.repr ⟨n, hn⟩ (ρ.toToricRay Φ σ hρ) else 0
    refine ⟨f, ?_⟩
    have hrepr : n = ∑ r : ToricRay σ.1,
        b.repr ⟨n, hn⟩ r • primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) r := by
      have h1 := congrArg (AddSubgroup.subtype _) (b.sum_repr ⟨n, hn⟩).symm
      rw [map_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [AddSubgroup.coe_subtype, AddSubgroup.coe_zsmul, IsSimplicialCone.coe_rayBasis_apply]
    rw [hrepr]
    let e : Φ.coneRayFinset σ ≃ ToricRay σ.1 :=
      (Equiv.subtypeEquivRight fun ρ ↦ Φ.mem_coneRayFinset σ ρ).trans (Φ.rayEquiv σ)
    rw [← e.sum_comp, ← Finset.sum_coe_sort (Φ.coneRayFinset σ)]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hρle : ρ.1.toCone ≤ σ := (Φ.mem_coneRayFinset σ ρ.1).1 ρ.2
    simp only [f, dite_eq_left hρle, e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
      rayEquiv_apply, Φ.primitiveGenerator_toToricRay σ ρ.1 hρle]
  · rintro ⟨k, rfl⟩
    rw [Φ.raySublattice_eq_closure_coneRayFinset σ]
    refine AddSubgroup.sum_mem _ fun ρ hρ ↦
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem _ hρ)) (k ρ)

end SimplicialHelpers

/-! ### 1. Twisted Sectors (`BoxSector`) and Duality -/

section BoxSectors

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A lattice vector `γ : N` belongs to the half-open box `Box(σ)` of a cone `σ : Φ.cones` when
`i γ = ∑_{ρ ∈ σ(1)} c_ρ i(v_ρ)` for rational coefficients `0 ≤ c_ρ < 1` supported on `σ(1)`. -/
def MemConeBox (Φ : Fan i) (σ : Φ.cones) (γ : N) : Prop :=
  ∃ c : Φ.Ray → ℚ, (∀ ρ, ρ ∉ Φ.coneRayFinset σ → c ρ = 0) ∧
    (∀ ρ, 0 ≤ c ρ ∧ c ρ < 1) ∧
    i γ = ∑ ρ ∈ Φ.coneRayFinset σ, (c ρ : ℝ) • i (Φ.rayGenerator ρ)

/-- Definitional unfolding of `Φ.MemConeBox σ γ`. -/
theorem memConeBox_iff (Φ : Fan i) (σ : Φ.cones) (γ : N) :
    Φ.MemConeBox σ γ ↔
      ∃ c : Φ.Ray → ℚ, (∀ ρ, ρ ∉ Φ.coneRayFinset σ → c ρ = 0) ∧
        (∀ ρ, 0 ≤ c ρ ∧ c ρ < 1) ∧
        i γ = ∑ ρ ∈ Φ.coneRayFinset σ, (c ρ : ℝ) • i (Φ.rayGenerator ρ) := Iff.rfl

/-- `0 : N` belongs to `Box(σ)` for every cone `σ : Φ.cones`. -/
theorem zero_memConeBox (Φ : Fan i) (σ : Φ.cones) : Φ.MemConeBox σ 0 :=
  ⟨0, fun _ _ ↦ rfl, fun _ ↦ ⟨le_rfl, zero_lt_one⟩, by simp⟩

/-- If `γ ∈ Box(σ)` then `i γ ∈ σ`. -/
theorem mem_cone_of_memConeBox {Φ : Fan i} {σ : Φ.cones} {γ : N} (h : Φ.MemConeBox σ γ) :
    i γ ∈ σ.1 := by
  obtain ⟨c, _, hc01, hsum⟩ := h
  rw [hsum]
  exact Submodule.sum_mem σ.1 fun ρ hρ ↦
    σ.1.smul_mem (Rat.cast_nonneg.2 (hc01 ρ).1)
      (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset σ ρ).1 hρ))

/-- On a simplicial cone `σ`, `MemConeBox σ γ` is equivalent to having real coefficients in
`[0, 1)`. -/
theorem memConeBox_iff_real {Φ : Fan i} {σ : Φ.cones} (hσ : σ.1.IsSimplicial) (γ : N) :
    Φ.MemConeBox σ γ ↔
      ∃ r : Φ.Ray → ℝ, (∀ ρ, ρ ∉ Φ.coneRayFinset σ → r ρ = 0) ∧
        (∀ ρ, 0 ≤ r ρ ∧ r ρ < 1) ∧
        i γ = ∑ ρ ∈ Φ.coneRayFinset σ, r ρ • i (Φ.rayGenerator ρ) := by
  constructor
  · rintro ⟨c, hsupp, hc, hsum⟩
    exact ⟨fun ρ ↦ (c ρ : ℝ), fun ρ hρ ↦ by simp [hsupp ρ hρ],
      fun ρ ↦ ⟨Rat.cast_nonneg.2 (hc ρ).1, by simpa using (Rat.cast_lt (K := ℝ)).2 (hc ρ).2⟩, hsum⟩
  · rintro ⟨r, _, hr, hsum⟩
    have hsim : IsSimplicialCone i σ.1 := ⟨Φ.isToricCone σ.2, hσ⟩
    have hγN : γ ∈ coneSublattice i σ.1 := by
      rw [mem_coneSublattice, hsum]
      exact Submodule.sum_mem _ fun ρ hρ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset σ ρ).1 hρ)))
    set m : ℕ := coneMultiplicity Φ.lattice (Φ.isToricCone σ.2)
    have hm_pos : 0 < m := hsim.coneMultiplicity_pos Φ.lattice
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    have hmγ := hsim.coneMultiplicity_nsmul_mem_raySublattice Φ.lattice γ hγN
    obtain ⟨k, hk⟩ := (Φ.mem_raySublattice_iff_exists_int_sum hσ).1 hmγ
    have him : ∑ ρ ∈ Φ.coneRayFinset σ, ((m : ℝ) * r ρ) • i (Φ.rayGenerator ρ) =
        ∑ ρ ∈ Φ.coneRayFinset σ, (k ρ : ℝ) • i (Φ.rayGenerator ρ) := by
      have h1 : i (m • γ) = (m : ℝ) • i γ := by rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hsum, Finset.smul_sum] at h1
      have h2 : i (m • γ) = ∑ ρ ∈ Φ.coneRayFinset σ, (k ρ : ℝ) • i (Φ.rayGenerator ρ) := by
        rw [hk, map_sum]
        exact Finset.sum_congr rfl fun ρ _ ↦ by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      simpa [mul_smul] using h1.symm.trans h2
    have hcoeff := Φ.eq_of_sum_rayGenerator_eq hσ him
    classical
    let c : Φ.Ray → ℚ := fun ρ ↦ if ρ ∈ Φ.coneRayFinset σ then (k ρ : ℚ) / (m : ℚ) else 0
    have hc_eq : ∀ ρ ∈ Φ.coneRayFinset σ, (c ρ : ℝ) = r ρ := fun ρ hρ ↦ by
      simp only [c, hρ, ↓reduceIte, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      rw [div_eq_iff hm_ne, mul_comm]; exact (hcoeff ρ hρ).symm
    refine ⟨c, fun ρ hρ ↦ by simp only [c, hρ, ↓reduceIte], fun ρ ↦ ?_, ?_⟩
    · by_cases hρ : ρ ∈ Φ.coneRayFinset σ
      · have hcr := hc_eq ρ hρ
        have hlt1 : (c ρ : ℝ) < ((1 : ℚ) : ℝ) := by simpa [hcr] using (hr ρ).2
        exact ⟨Rat.cast_nonneg.1 (hcr.symm ▸ (hr ρ).1), Rat.cast_lt.1 hlt1⟩
      · simp only [c, hρ, ↓reduceIte]; exact ⟨le_rfl, zero_lt_one⟩
    · rw [hsum]; exact Finset.sum_congr rfl fun ρ hρ ↦ by rw [hc_eq ρ hρ]

/-- A twisted sector `γ` is a lattice point in `Box(σ)` for some cone `σ` of `Φ`. -/
structure BoxSector (Φ : Fan i) where
  /-- The underlying lattice vector `γ ∈ N`. -/
  val : N
  /-- Witness that `val` belongs to `Box(σ)` for some cone `σ` of `Φ`. -/
  mem_box : ∃ σ : Φ.cones, Φ.MemConeBox σ val

namespace BoxSector

variable {Φ : Fan i}

/-- Two twisted sectors are equal iff their underlying lattice vectors coincide. -/
@[ext]
theorem ext {γ₁ γ₂ : Φ.BoxSector} (h : γ₁.val = γ₂.val) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; cases h; rfl

/-- The untwisted (trivial) sector `0 ∈ Box(Φ)` on any nonempty fan. -/
def trivial (Φ : Fan i) [Nonempty Φ.cones] : Φ.BoxSector where
  val := 0
  mem_box := let ⟨σ⟩ := ‹Nonempty Φ.cones›; ⟨σ, Φ.zero_memConeBox σ⟩

/-- The underlying lattice vector of the trivial sector is `0`. -/
@[simp, grind =]
theorem val_trivial (Φ : Fan i) [Nonempty Φ.cones] : (trivial Φ).val = 0 := (rfl)

theorem exists_minCone_and_coord (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) :
    ∃ (τ : Φ.cones) (c : Φ.Ray → ℚ),
      IsLeast {υ : Φ.cones | i γ.val ∈ υ.1} τ ∧
      (∀ ρ, ρ ∉ Φ.coneRayFinset τ → c ρ = 0) ∧
      (∀ ρ, ρ ∈ Φ.coneRayFinset τ → 0 < c ρ ∧ c ρ < 1) ∧
      i γ.val = ∑ ρ ∈ Φ.coneRayFinset τ, (c ρ : ℝ) • i (Φ.rayGenerator ρ) := by
  classical
  obtain ⟨σ, c, hsupp, hc01, hsum⟩ := γ.mem_box
  obtain ⟨τ, hτσ, hτS⟩ := exists_cone_coneRayFinset_eq_of_subset (hsim σ.1 σ.2)
    (Finset.filter_subset (fun ρ ↦ c ρ ≠ 0) (Φ.coneRayFinset σ))
  have hsumτ : i γ.val = ∑ ρ ∈ Φ.coneRayFinset τ, (c ρ : ℝ) • i (Φ.rayGenerator ρ) := by
    rw [hsum, hτS]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot ↦ by
      have hc0 : c ρ = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.2 ⟨hρ, hne⟩)
      simp [hc0]).symm
  have hmemτ : i γ.val ∈ τ.1 := by
    rw [hsumτ]
    exact Submodule.sum_mem τ.1 fun ρ hρ ↦
      τ.1.smul_mem (Rat.cast_nonneg.2 (hc01 ρ).1)
        (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset τ ρ).1 hρ))
  have hc_pos : ∀ ρ ∈ Φ.coneRayFinset τ, 0 < c ρ ∧ c ρ < 1 := fun ρ hρ ↦ by
    rw [hτS, Finset.mem_filter] at hρ
    exact ⟨lt_of_le_of_ne (hc01 ρ).1 (Ne.symm hρ.2), (hc01 ρ).2⟩
  have hleast : IsLeast {υ : Φ.cones | i γ.val ∈ υ.1} τ := by
    refine ⟨hmemτ, fun υ hυ ↦ (Φ.le_iff_forall_ray_le).2 fun ρ hρτ ↦ ?_⟩
    have hρS : ρ ∈ Φ.coneRayFinset τ := (Φ.mem_coneRayFinset τ ρ).2 hρτ
    have hface : (τ ⊓ υ).1.IsFaceOf τ.1 := Φ.inf_isFaceOf_left τ.2 υ.2
    have hterm := mem_face_of_sum_mem_face hface (s := Φ.coneRayFinset τ)
      (f := fun ν ↦ (c ν : ℝ) • i (Φ.rayGenerator ν))
      (fun ν hν ↦ τ.1.smul_mem (Rat.cast_nonneg.2 (hc01 ν).1)
        (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset τ ν).1 hν)))
      (by rw [← hsumτ]; exact ⟨hmemτ, hυ⟩) ρ hρS
    have hpos : (0 : ℝ) < (c ρ : ℝ) := Rat.cast_pos.2 (hc_pos ρ hρS).1
    have hgen_mem : i (Φ.rayGenerator ρ) ∈ υ.1 := by
      have h1 := (τ ⊓ υ).1.smul_mem (inv_pos.2 hpos).le hterm
      rw [inv_smul_smul₀ hpos.ne'] at h1
      exact h1.2
    apply Subtype.coe_le_coe.1
    rw [Φ.toCone_eq_hull_rayGenerator ρ]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hgen_mem)
  refine ⟨τ, fun ρ ↦ if ρ ∈ Φ.coneRayFinset τ then c ρ else 0, hleast,
    fun ρ hρ ↦ by simp [hρ], fun ρ hρ ↦ by simpa [hρ] using hc_pos ρ hρ, ?_⟩
  rw [hsumτ]; exact Finset.sum_congr rfl fun ρ hρ ↦ by simp [hρ]

/-- The unique minimal cone `σ(γ) : Φ.cones` containing a twisted sector `γ : Φ.BoxSector`. -/
noncomputable def minCone (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) : Φ.cones :=
  Classical.choose (exists_minCone_and_coord hsim γ)

/-- `γ.minCone hsim` is the least cone of `Φ` containing `i γ.val`. -/
theorem isLeast_minCone (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    IsLeast {υ : Φ.cones | i γ.val ∈ υ.1} (γ.minCone hsim) :=
  (Classical.choose_spec (Classical.choose_spec (exists_minCone_and_coord hsim γ))).1

/-- `i γ.val` belongs to `γ.minCone hsim`. -/
theorem mem_minCone (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    i γ.val ∈ (γ.minCone hsim).1 :=
  (γ.isLeast_minCone hsim).1

/-- `γ.minCone hsim` is contained in every cone of `Φ` containing `i γ.val`. -/
theorem minCone_le (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {υ : Φ.cones} (hυ : i γ.val ∈ υ.1) : γ.minCone hsim ≤ υ :=
  (γ.isLeast_minCone hsim).2 hυ

/-- The unique rational box coordinates `γ_ρ ∈ [0, 1)` of a twisted sector `γ` on a simplicial
fan, supported precisely on `Φ.coneRayFinset (γ.minCone hsim)`. -/
noncomputable def coord (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) : Φ.Ray → ℚ :=
  Classical.choose (Classical.choose_spec (exists_minCone_and_coord hsim γ))

/-- `γ.coord hsim ρ = 0` for every ray `ρ` outside `γ.minCone hsim`. -/
theorem coord_eq_zero_of_notMem (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {ρ : Φ.Ray} (hρ : ρ ∉ Φ.coneRayFinset (γ.minCone hsim)) : γ.coord hsim ρ = 0 :=
  (Classical.choose_spec (Classical.choose_spec (exists_minCone_and_coord hsim γ))).2.1 ρ hρ

/-- `0 < γ.coord hsim ρ < 1` for every ray `ρ` in `γ.minCone hsim`. -/
theorem coord_mem_Ioo_of_mem (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {ρ : Φ.Ray} (hρ : ρ ∈ Φ.coneRayFinset (γ.minCone hsim)) :
    0 < γ.coord hsim ρ ∧ γ.coord hsim ρ < 1 :=
  (Classical.choose_spec (Classical.choose_spec (exists_minCone_and_coord hsim γ))).2.2.1 ρ hρ

/-- Every coordinate `γ.coord hsim ρ` lies in `[0, 1)`. -/
theorem coord_nonneg_and_lt_one (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (ρ : Φ.Ray) : 0 ≤ γ.coord hsim ρ ∧ γ.coord hsim ρ < 1 := by
  by_cases hρ : ρ ∈ Φ.coneRayFinset (γ.minCone hsim)
  · have h := γ.coord_mem_Ioo_of_mem hsim hρ; exact ⟨h.1.le, h.2⟩
  · rw [γ.coord_eq_zero_of_notMem hsim hρ]; exact ⟨le_rfl, zero_lt_one⟩

/-- `γ.coord hsim ρ ≠ 0` iff `ρ ∈ Φ.coneRayFinset (γ.minCone hsim)`. -/
@[simp, grind =]
theorem coord_ne_zero_iff (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (ρ : Φ.Ray) :
    γ.coord hsim ρ ≠ 0 ↔ ρ ∈ Φ.coneRayFinset (γ.minCone hsim) := by
  refine ⟨fun hne ↦ ?_, fun hρ ↦ (γ.coord_mem_Ioo_of_mem hsim hρ).1.ne'⟩
  by_contra hnot; exact hne (γ.coord_eq_zero_of_notMem hsim hnot)

/-- Barycentric expansion `i γ.val = ∑_{ρ ∈ σ(γ)(1)} γ_ρ i(v_ρ)`. -/
theorem map_val_eq_sum_coord (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    i γ.val =
      ∑ ρ ∈ Φ.coneRayFinset (γ.minCone hsim), (γ.coord hsim ρ : ℝ) • i (Φ.rayGenerator ρ) :=
  (Classical.choose_spec (Classical.choose_spec (exists_minCone_and_coord hsim γ))).2.2.2

/-- Every twisted sector belongs to `Box(γ.minCone hsim)`. -/
theorem memConeBox_minCone (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    Φ.MemConeBox (γ.minCone hsim) γ.val :=
  ⟨γ.coord hsim, fun _ hρ ↦ γ.coord_eq_zero_of_notMem hsim hρ,
    γ.coord_nonneg_and_lt_one hsim, γ.map_val_eq_sum_coord hsim⟩

/-- Uniqueness of coordinates of a twisted sector inside any containing cone `σ`. -/
theorem eq_coord_of_sum (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {σ : Φ.cones} {c : Φ.Ray → ℚ}
    (hsupp : ∀ ρ, ρ ∉ Φ.coneRayFinset σ → c ρ = 0)
    (hnonneg : ∀ ρ, 0 ≤ c ρ)
    (hsum : i γ.val = ∑ ρ ∈ Φ.coneRayFinset σ, (c ρ : ℝ) • i (Φ.rayGenerator ρ)) :
    c = γ.coord hsim := by
  have hmemσ : i γ.val ∈ σ.1 := by
    rw [hsum]
    exact Submodule.sum_mem σ.1 fun ρ hρ ↦
      σ.1.smul_mem (Rat.cast_nonneg.2 (hnonneg ρ))
        (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset σ ρ).1 hρ))
  have hsub : Φ.coneRayFinset (γ.minCone hsim) ⊆ Φ.coneRayFinset σ :=
    (Φ.coneRayFinset_subset_iff).2 (γ.minCone_le hsim hmemσ)
  have hsum' : ∑ ρ ∈ Φ.coneRayFinset σ, (c ρ : ℝ) • i (Φ.rayGenerator ρ) =
      ∑ ρ ∈ Φ.coneRayFinset σ, (γ.coord hsim ρ : ℝ) • i (Φ.rayGenerator ρ) := by
    rw [← hsum, γ.map_val_eq_sum_coord hsim]
    exact Finset.sum_subset hsub fun ρ _ hρnot ↦ by
      simp [γ.coord_eq_zero_of_notMem hsim hρnot]
  have heq := Φ.eq_of_sum_rayGenerator_eq (hsim σ.1 σ.2) hsum'
  funext ρ
  by_cases hρ : ρ ∈ Φ.coneRayFinset σ
  · exact Rat.cast_injective (α := ℝ) (heq ρ hρ)
  · rw [hsupp ρ hρ, γ.coord_eq_zero_of_notMem hsim (fun h ↦ hρ (hsub h))]

/-- Characterization of `γ.minCone hsim` by a strictly positive expansion on a cone `σ`. -/
theorem minCone_eq_of_pos_sum (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {σ : Φ.cones} {c : Φ.Ray → ℚ}
    (hsupp : ∀ ρ, ρ ∉ Φ.coneRayFinset σ → c ρ = 0)
    (hpos : ∀ ρ ∈ Φ.coneRayFinset σ, 0 < c ρ)
    (hsum : i γ.val = ∑ ρ ∈ Φ.coneRayFinset σ, (c ρ : ℝ) • i (Φ.rayGenerator ρ)) :
    γ.minCone hsim = σ := by
  have hc : c = γ.coord hsim := γ.eq_coord_of_sum hsim hsupp
    (fun ρ ↦ by
      by_cases hρ : ρ ∈ Φ.coneRayFinset σ
      · exact (hpos ρ hρ).le
      · rw [hsupp ρ hρ])
    hsum
  apply Φ.coneRayFinset_injective
  ext ρ
  rw [← γ.coord_ne_zero_iff hsim ρ, ← hc]
  refine ⟨fun hne ↦ by by_contra hnot; exact hne (hsupp ρ hnot),
    fun hρ ↦ (hpos ρ hρ).ne'⟩

/-- The dual twisted sector `γ^∨ = ∑_{ρ ∈ σ(γ)} (1 - γ_ρ) v_ρ = (∑_{ρ ∈ σ(γ)} v_ρ) - γ`. -/
noncomputable def dual (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) : Φ.BoxSector where
  val := (∑ ρ ∈ Φ.coneRayFinset (γ.minCone hsim), Φ.rayGenerator ρ) - γ.val
  mem_box := by
    classical
    refine ⟨γ.minCone hsim,
      fun ρ ↦ if ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then 1 - γ.coord hsim ρ else 0,
      fun ρ hρ ↦ by simp [hρ], fun ρ ↦ ?_, ?_⟩
    · by_cases hρ : ρ ∈ Φ.coneRayFinset (γ.minCone hsim)
      · have h := γ.coord_mem_Ioo_of_mem hsim hρ
        simp only [hρ, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
      · simp [hρ]
    · rw [map_sub, map_sum, γ.map_val_eq_sum_coord hsim, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      simp only [hρ, ↓reduceIte, Rat.cast_sub, Rat.cast_one, sub_smul, one_smul]

/-- Formula for the lattice vector of `γ.dual hsim`. -/
theorem val_dual (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    (γ.dual hsim).val = (∑ ρ ∈ Φ.coneRayFinset (γ.minCone hsim), Φ.rayGenerator ρ) - γ.val :=
  (rfl)

/-- `γ + γ^∨ = ∑_{ρ ∈ σ(γ)} v_ρ` in `N`. -/
theorem val_add_val_dual (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    γ.val + (γ.dual hsim).val = ∑ ρ ∈ Φ.coneRayFinset (γ.minCone hsim), Φ.rayGenerator ρ := by
  rw [val_dual, add_sub_cancel]

/-- The dual sector has the same minimal cone: `σ(γ^∨) = σ(γ)`. -/
@[simp]
theorem minCone_dual (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    (γ.dual hsim).minCone hsim = γ.minCone hsim := by
  classical
  refine (γ.dual hsim).minCone_eq_of_pos_sum hsim
    (c := fun ρ ↦ if ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then 1 - γ.coord hsim ρ else 0)
    (fun ρ hρ ↦ by simp [hρ])
    (fun ρ hρ ↦ by simp only [hρ, ↓reduceIte]; linarith [(γ.coord_mem_Ioo_of_mem hsim hρ).2]) ?_
  rw [val_dual, map_sub, map_sum, γ.map_val_eq_sum_coord hsim, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  simp only [hρ, ↓reduceIte, Rat.cast_sub, Rat.cast_one, sub_smul, one_smul]

/-- Coordinates of the dual sector: `(γ^∨)_ρ = 1 - γ_ρ` when `γ_ρ ≠ 0`, and `0` otherwise. -/
theorem coord_dual (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (ρ : Φ.Ray) :
    (γ.dual hsim).coord hsim ρ = if γ.coord hsim ρ = 0 then 0 else 1 - γ.coord hsim ρ := by
  classical
  have hc : (fun ν ↦ if ν ∈ Φ.coneRayFinset (γ.minCone hsim) then 1 - γ.coord hsim ν else 0) =
      (γ.dual hsim).coord hsim :=
    (γ.dual hsim).eq_coord_of_sum hsim (σ := γ.minCone hsim)
      (fun ν hν ↦ by simp [hν])
      (fun ν ↦ by
        by_cases hν : ν ∈ Φ.coneRayFinset (γ.minCone hsim)
        · simp only [hν, ↓reduceIte]; linarith [(γ.coord_mem_Ioo_of_mem hsim hν).2]
        · simp [hν])
      (by
        rw [val_dual, map_sub, map_sum, γ.map_val_eq_sum_coord hsim, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        simp only [hν, ↓reduceIte, Rat.cast_sub, Rat.cast_one, sub_smul, one_smul])
  rw [congrFun hc.symm ρ]
  by_cases h0 : γ.coord hsim ρ = 0
  · have hnot : ρ ∉ Φ.coneRayFinset (γ.minCone hsim) := by
      rwa [← γ.coord_ne_zero_iff hsim, not_not]
    simp [h0, hnot]
  · have hmem : ρ ∈ Φ.coneRayFinset (γ.minCone hsim) := (γ.coord_ne_zero_iff hsim ρ).1 h0
    simp [h0, hmem]

/-- Duality on twisted sectors is an involution: `(γ^∨)^∨ = γ`. -/
@[simp]
theorem dual_dual (γ : Φ.BoxSector) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    (γ.dual hsim).dual hsim = γ := by
  ext; rw [val_dual, minCone_dual, val_dual, sub_sub_cancel]

/-- Duality on `Φ.BoxSector` is involutive. -/
theorem dual_involutive (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    Function.Involutive (fun γ : Φ.BoxSector ↦ γ.dual hsim) :=
  fun γ ↦ γ.dual_dual hsim

/-- The minimal cone of the trivial sector `0` is `⊥`. -/
@[simp]
theorem minCone_trivial (Φ : Fan i) [Nonempty Φ.cones] (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    ((trivial Φ).minCone hsim).1 = ⊥ := by
  obtain ⟨σ₀⟩ := ‹Nonempty Φ.cones›
  have hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem σ₀.2
  have hle : (trivial Φ).minCone hsim ≤ ⟨⊥, hbot⟩ :=
    (trivial Φ).minCone_le hsim (by simp)
  exact le_bot_iff.1 hle

/-- Every coordinate of the trivial sector is `0`. -/
@[simp]
theorem coord_trivial (Φ : Fan i) [Nonempty Φ.cones] (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (ρ : Φ.Ray) : (trivial Φ).coord hsim ρ = 0 := by
  apply (trivial Φ).coord_eq_zero_of_notMem hsim
  rw [mem_coneRayFinset]
  intro hle
  have h1 : ρ.toCone.1 ≤ ⊥ := by simpa [minCone_trivial] using Subtype.coe_le_coe.2 hle
  exact Ray.toCone_ne_bot Φ ρ (le_bot_iff.1 h1)

/-- The trivial sector is self-dual: `0^∨ = 0`. -/
@[simp]
theorem dual_trivial (Φ : Fan i) [Nonempty Φ.cones] (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    (trivial Φ).dual hsim = trivial Φ := by
  ext
  rw [val_dual, val_trivial, sub_zero]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  rw [mem_coneRayFinset] at hρ
  have h1 : ρ.toCone.1 ≤ ⊥ := by simpa [minCone_trivial] using Subtype.coe_le_coe.2 hρ
  exact (Ray.toCone_ne_bot Φ ρ (le_bot_iff.1 h1)).elim

end BoxSector

/-- The cardinality `|Box(σ)|` of the twisted-sector box of a cone `σ : Φ.cones`. -/
noncomputable def coneBoxCard (Φ : Fan i) (σ : Φ.cones) : ℕ :=
  Nat.card {γ : N // Φ.MemConeBox σ γ}

/-- Definitional unfolding of `Φ.coneBoxCard σ`. -/
theorem coneBoxCard_def (Φ : Fan i) (σ : Φ.cones) :
    Φ.coneBoxCard σ = Nat.card {γ : N // Φ.MemConeBox σ γ} := (rfl)

/-- For a simplicial cone `σ`, the cone box `Box(σ)` is in canonical bijection with the finite
quotient group `N_σ ⧸ N_{σ, ray}`. -/
noncomputable def memConeBoxEquivQuotient (Φ : Fan i) {σ : Φ.cones} (hσ : σ.1.IsSimplicial) :
    {γ : N // Φ.MemConeBox σ γ} ≃
      (coneSublattice i σ.1 ⧸
        (TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2)).addSubgroupOf
          (coneSublattice i σ.1)) := by
  classical
  let Rsub :=
    (TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2)).addSubgroupOf
      (coneSublattice i σ.1)
  have hmemN : ∀ γ : {γ : N // Φ.MemConeBox σ γ}, γ.1 ∈ coneSublattice i σ.1 := fun γ ↦
    mem_coneSublattice.2 (Submodule.subset_span (mem_cone_of_memConeBox γ.2))
  let toQuot : {γ : N // Φ.MemConeBox σ γ} → coneSublattice i σ.1 ⧸ Rsub :=
    fun γ ↦ QuotientAddGroup.mk ⟨γ.1, hmemN γ⟩
  refine Equiv.ofBijective toQuot ⟨?_, ?_⟩
  · intro γ₁ γ₂ heq
    have hdiff : γ₁.1 - γ₂.1 ∈ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2) := by
      have h1 := (QuotientAddGroup.eq).1 heq
      change (-γ₁.1 + γ₂.1) ∈ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2) at h1
      simpa [sub_eq_add_neg, add_comm] using neg_mem h1
    obtain ⟨k, hk⟩ := (Φ.mem_raySublattice_iff_exists_int_sum hσ).1 hdiff
    obtain ⟨c₁, hsupp₁, hc₁, hsum₁⟩ := γ₁.2
    obtain ⟨c₂, hsupp₂, hc₂, hsum₂⟩ := γ₂.2
    have hsum_eq : ∑ ρ ∈ Φ.coneRayFinset σ, ((c₁ ρ - c₂ ρ : ℚ) : ℝ) • i (Φ.rayGenerator ρ) =
        ∑ ρ ∈ Φ.coneRayFinset σ, (k ρ : ℝ) • i (Φ.rayGenerator ρ) := by
      have hL : i (γ₁.1 - γ₂.1) =
          ∑ ρ ∈ Φ.coneRayFinset σ, ((c₁ ρ - c₂ ρ : ℚ) : ℝ) • i (Φ.rayGenerator ρ) := by
        rw [map_sub, hsum₁, hsum₂, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ρ _ ↦ by push_cast; rw [sub_smul]
      have hR : i (γ₁.1 - γ₂.1) =
          ∑ ρ ∈ Φ.coneRayFinset σ, (k ρ : ℝ) • i (Φ.rayGenerator ρ) := by
        rw [hk, map_sum]
        exact Finset.sum_congr rfl fun ρ _ ↦ by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      exact hL.symm.trans hR
    have hcoeff := Φ.eq_of_sum_rayGenerator_eq hσ hsum_eq
    have hk0 : ∀ ρ ∈ Φ.coneRayFinset σ, k ρ = 0 := fun ρ hρ ↦ by
      have hq : c₁ ρ - c₂ ρ = (k ρ : ℚ) := Rat.cast_injective (α := ℝ) (by simpa using hcoeff ρ hρ)
      have hlt : -(1 : ℚ) < (k ρ : ℚ) := by linarith [(hc₁ ρ).1, (hc₂ ρ).2, hq]
      have hgt : (k ρ : ℚ) < 1 := by linarith [(hc₁ ρ).2, (hc₂ ρ).1, hq]
      have h1 : (-1 : ℤ) < k ρ := by exact_mod_cast hlt
      have h2 : k ρ < (1 : ℤ) := by exact_mod_cast hgt
      omega
    have hsub0 : γ₁.1 - γ₂.1 = 0 := by
      rw [hk]; exact Finset.sum_eq_zero fun ρ hρ ↦ by simp [hk0 ρ hρ]
    exact Subtype.ext (sub_eq_zero.1 hsub0)
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      have hsim : IsSimplicialCone i σ.1 := ⟨Φ.isToricCone σ.2, hσ⟩
      set m : ℕ := coneMultiplicity Φ.lattice (Φ.isToricCone σ.2)
      have hm_pos : 0 < m := hsim.coneMultiplicity_pos Φ.lattice
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
      have hmx := hsim.coneMultiplicity_nsmul_mem_raySublattice Φ.lattice x.1 x.2
      obtain ⟨k, hk⟩ := (Φ.mem_raySublattice_iff_exists_int_sum hσ).1 hmx
      let q_coord : Φ.Ray → ℚ := fun ρ ↦
        if ρ ∈ Φ.coneRayFinset σ then (k ρ : ℚ) / (m : ℚ) else 0
      let γ : N := x.1 - ∑ ρ ∈ Φ.coneRayFinset σ, ⌊q_coord ρ⌋ • Φ.rayGenerator ρ
      have hγ_box : Φ.MemConeBox σ γ := by
        refine ⟨fun ρ ↦ if ρ ∈ Φ.coneRayFinset σ then Int.fract (q_coord ρ) else 0,
          fun ρ hρ ↦ by simp [hρ], fun ρ ↦ ?_, ?_⟩
        · by_cases hρ : ρ ∈ Φ.coneRayFinset σ
          · simp only [hρ, ↓reduceIte]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          · simp [hρ]
        · have hix : i x.1 = ∑ ρ ∈ Φ.coneRayFinset σ, (q_coord ρ : ℝ) • i (Φ.rayGenerator ρ) := by
            apply smul_right_injective V hm_ne
            change (m : ℝ) • i x.1 = (m : ℝ) • ∑ ρ ∈ Φ.coneRayFinset σ,
              (q_coord ρ : ℝ) • i (Φ.rayGenerator ρ)
            rw [Nat.cast_smul_eq_nsmul ℝ, ← map_nsmul, hk, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
            rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
            congr 1
            simp only [q_coord, hρ, ↓reduceIte, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
            exact (mul_div_cancel₀ _ hm_ne).symm
          rw [map_sub, hix, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
          simp only [hρ, ↓reduceIte, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.fract,
            Rat.cast_sub, Rat.cast_intCast, sub_smul]
      refine ⟨⟨γ, hγ_box⟩, (QuotientAddGroup.eq).2 ?_⟩
      change (-γ + x.1) ∈ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2)
      have heq : -γ + x.1 = ∑ ρ ∈ Φ.coneRayFinset σ, ⌊q_coord ρ⌋ • Φ.rayGenerator ρ := by
        dsimp [γ]; abel
      rw [heq]
      exact (Φ.mem_raySublattice_iff_exists_int_sum hσ).2 ⟨fun ρ ↦ ⌊q_coord ρ⌋, rfl⟩

/-- For a simplicial cone `σ`, `|Box(σ)|` equals `coneMultiplicity(σ) = [N_σ : N_{σ, ray}]`. -/
theorem coneBoxCard_eq_coneMultiplicity (Φ : Fan i) {σ : Φ.cones} (hσ : σ.1.IsSimplicial) :
    Φ.coneBoxCard σ = coneMultiplicity Φ.lattice (Φ.isToricCone σ.2) := by
  rw [coneBoxCard_def, Nat.card_congr (Φ.memConeBoxEquivQuotient hσ), coneMultiplicity_def]
  rfl

/-- For a simplicial cone `σ`, `|Box(σ)| > 0`. -/
theorem coneBoxCard_pos (Φ : Fan i) {σ : Φ.cones} (hσ : σ.1.IsSimplicial) :
    0 < Φ.coneBoxCard σ := by
  rw [Φ.coneBoxCard_eq_coneMultiplicity hσ]
  exact (⟨Φ.isToricCone σ.2, hσ⟩ : IsSimplicialCone i σ.1).coneMultiplicity_pos Φ.lattice

/-- For a simplicial cone `σ`, `{γ : N // Φ.MemConeBox σ γ}` is finite. -/
theorem finite_memConeBox (Φ : Fan i) {σ : Φ.cones} (hσ : σ.1.IsSimplicial) :
    Finite {γ : N // Φ.MemConeBox σ γ} :=
  Nat.finite_of_card_ne_zero (Φ.coneBoxCard_pos hσ).ne'

/-- On a simplicial fan `Φ`, the set of twisted sectors `Φ.BoxSector` is finite. -/
theorem finite_boxSector (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    Finite Φ.BoxSector := by
  have hfin_sigma : ∀ σ : Φ.cones, Finite {γ : N // Φ.MemConeBox σ γ} :=
    fun σ ↦ Φ.finite_memConeBox (hsim σ.1 σ.2)
  have _ : Finite (Σ σ : Φ.cones, {γ : N // Φ.MemConeBox σ γ}) := inferInstance
  refine Finite.of_injective
    (fun γ : Φ.BoxSector ↦ (⟨γ.minCone hsim, ⟨γ.val, γ.memConeBox_minCone hsim⟩⟩ :
      Σ σ : Φ.cones, {γ : N // Φ.MemConeBox σ γ})) ?_
  intro γ₁ γ₂ h
  exact BoxSector.ext (congrArg (fun p ↦ p.2.1) h)

end BoxSectors

/-! ### 2. Star Combinatorics and Quotient Cone Volumes -/

section StarAndVolume

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The star `Star(τ)` of a cone `τ : Φ.cones`: the finset of cones `σ : Φ.cones` with `τ ≤ σ`. -/
noncomputable def starCones (Φ : Fan i) (τ : Φ.cones) : Finset Φ.cones :=
  let _ := Fintype.ofFinite Φ.cones
  have _ := Classical.decPred (fun σ : Φ.cones ↦ τ ≤ σ)
  Finset.univ.filter (fun σ : Φ.cones ↦ τ ≤ σ)

/-- Definitional unfolding of `Φ.starCones τ`. -/
theorem starCones_def (Φ : Fan i) (τ : Φ.cones) :
    Φ.starCones τ =
      @Finset.filter Φ.cones (fun σ ↦ τ ≤ σ) (Classical.decPred _)
        (@Finset.univ Φ.cones (Fintype.ofFinite Φ.cones)) := (rfl)

/-- Membership in `Φ.starCones τ` holds iff `τ ≤ σ`. -/
@[simp, grind =]
theorem mem_starCones (Φ : Fan i) (τ σ : Φ.cones) : σ ∈ Φ.starCones τ ↔ τ ≤ σ := by
  simp [starCones_def]

/-- The finset of rays belonging to at least one cone in `Star(τ)`. -/
noncomputable def starRays (Φ : Fan i) (τ : Φ.cones) : Finset Φ.Ray :=
  let _ := Fintype.ofFinite Φ.Ray
  have _ := Classical.decPred (fun ρ : Φ.Ray ↦ ∃ σ ∈ Φ.starCones τ, ρ ∈ Φ.coneRayFinset σ)
  Finset.univ.filter (fun ρ : Φ.Ray ↦ ∃ σ ∈ Φ.starCones τ, ρ ∈ Φ.coneRayFinset σ)

/-- Definitional unfolding of `Φ.starRays τ`. -/
theorem starRays_def (Φ : Fan i) (τ : Φ.cones) :
    Φ.starRays τ =
      @Finset.filter Φ.Ray (fun ρ ↦ ∃ σ ∈ Φ.starCones τ, ρ ∈ Φ.coneRayFinset σ)
        (Classical.decPred _) (@Finset.univ Φ.Ray (Fintype.ofFinite Φ.Ray)) := (rfl)

/-- Membership in `Φ.starRays τ` holds iff some cone `σ ≥ τ` contains `ρ`. -/
@[simp, grind =]
theorem mem_starRays (Φ : Fan i) (τ : Φ.cones) (ρ : Φ.Ray) :
    ρ ∈ Φ.starRays τ ↔ ∃ σ : Φ.cones, τ ≤ σ ∧ ρ.toCone ≤ σ := by
  simp [starRays_def]

/-- Every ray of `τ` belongs to `Φ.starRays τ`. -/
theorem coneRayFinset_subset_starRays (Φ : Fan i) (τ : Φ.cones) :
    Φ.coneRayFinset τ ⊆ Φ.starRays τ := fun ρ hρ ↦
  (Φ.mem_starRays τ ρ).2 ⟨τ, le_rfl, (Φ.mem_coneRayFinset τ ρ).1 hρ⟩

/-- The finset `Star(τ)(1) \ τ(1)` of link rays of `τ`. -/
noncomputable def starLinkRays (Φ : Fan i) (τ : Φ.cones) : Finset Φ.Ray :=
  have _ := Classical.decEq Φ.Ray
  Φ.starRays τ \ Φ.coneRayFinset τ

/-- Membership in `Φ.starLinkRays τ`. -/
@[simp, grind =]
theorem mem_starLinkRays (Φ : Fan i) (τ : Φ.cones) (ρ : Φ.Ray) :
    ρ ∈ Φ.starLinkRays τ ↔ ρ ∈ Φ.starRays τ ∧ ρ ∉ Φ.coneRayFinset τ := by
  classical simp [starLinkRays]

/-- The quotient-fan lattice volume `Vol_{σ / τ} = [N : N_τ + N_{σ, ray}]` of a cone `σ ≥ τ`
relative to a cone `τ`. -/
noncomputable def quotientConeVol (Φ : Fan i) (τ σ : Φ.cones) : ℕ :=
  (coneSublattice i τ.1 ⊔ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2)).index

/-- Definitional unfolding of `Φ.quotientConeVol τ σ`. -/
theorem quotientConeVol_def (Φ : Fan i) (τ σ : Φ.cones) :
    Φ.quotientConeVol τ σ =
      (coneSublattice i τ.1 ⊔ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2)).index :=
  (rfl)

private noncomputable def addSubgroupQuotientEquiv {G : Type*} [AddCommGroup G]
    {A B C : AddSubgroup G} (hinf : A ⊓ B = C) :
    ↥(A ⊔ B) ⧸ B.addSubgroupOf (A ⊔ B) ≃+ ↥A ⧸ C.addSubgroupOf A := by
  let inc : A →+ ↥(A ⊔ B) := AddSubgroup.inclusion le_sup_left
  let φ : A →+ ↥(A ⊔ B) ⧸ B.addSubgroupOf (A ⊔ B) :=
    (QuotientAddGroup.mk' (B.addSubgroupOf (A ⊔ B))).comp inc
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    rw [AddSubgroup.mem_sup] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨⟨a, ha⟩, QuotientAddGroup.eq.2 ?_⟩
    simpa [inc, AddSubgroup.mem_addSubgroupOf, neg_add_eq_sub, sub_add_cancel_left] using hb
  have hker : φ.ker = C.addSubgroupOf A := by
    ext ⟨a, ha⟩
    simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.comp_apply, inc,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.coe_inclusion, ← hinf, AddSubgroup.mem_inf, ha, true_and]
  exact (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)

/-- For a full-dimensional simplicial cone `σ ≥ τ`,
`Vol_{σ / τ} * |Box(τ)| = coneMultiplicity(σ)`. -/
theorem quotientConeVol_mul_coneBoxCard (Φ : Fan i) {τ σ : Φ.cones}
    (hsim : ∀ υ ∈ Φ.cones, υ.IsSimplicial) (hτσ : τ ≤ σ)
    (hfull : (Φ.coneRayFinset σ).card = Module.finrank ℝ V) :
    Φ.quotientConeVol τ σ * Φ.coneBoxCard τ = coneMultiplicity Φ.lattice (Φ.isToricCone σ.2) := by
  have hσ_sim : σ.1.IsSimplicial := hsim σ.1 σ.2
  have hτ_sim : τ.1.IsSimplicial := hsim τ.1 τ.2
  let Nτ := coneSublattice i τ.1
  let Rσ := TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.2)
  let Rτ := TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone τ.2)
  have hspanσ : Submodule.span ℝ (σ.1 : Set V) = ⊤ := by
    have _ := Φ.lattice.finiteDimensional
    apply Submodule.eq_top_of_finrank_eq
    rw [← Φ.card_coneRayFinset_eq_finrank_span hσ_sim, hfull]
  have hNσ_top : coneSublattice i σ.1 = ⊤ := by ext n; simp [mem_coneSublattice, hspanσ]
  have hRτ_le_Rσ : Rτ ≤ Rσ := by
    dsimp [Rτ, Rσ]
    rw [Φ.raySublattice_eq_closure_coneRayFinset τ, Φ.raySublattice_eq_closure_coneRayFinset σ]
    exact AddSubgroup.closure_mono (Set.image_mono (Finset.coe_subset.2
      ((Φ.coneRayFinset_subset_iff).2 hτσ)))
  have hinf : Nτ ⊓ Rσ = Rτ := by
    refine le_antisymm (fun n ⟨hnτ, hnRσ⟩ ↦ ?_)
      (le_inf (raySublattice_le_coneSublattice Φ.lattice (Φ.isToricCone τ.2)) hRτ_le_Rσ)
    obtain ⟨k, rfl⟩ := (Φ.mem_raySublattice_iff_exists_int_sum hσ_sim).1 hnRσ
    have hτ_span : i (∑ ρ ∈ Φ.coneRayFinset σ, k ρ • Φ.rayGenerator ρ) ∈
        Submodule.span ℝ (τ.1 : Set V) := mem_coneSublattice.1 hnτ
    have hτ_basis : Submodule.span ℝ (τ.1 : Set V) =
        Submodule.span ℝ ((fun ρ : Φ.coneRayFinset τ ↦ i (Φ.rayGenerator ρ.1)) '' Set.univ) := by
      rw [← Φ.hull_rayGenerator_eq_cone τ]
      refine le_antisymm (Submodule.span_le.2 fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
      · refine Submodule.span_mono ?_ (PointedCone.hull_le_span ℝ _ hx)
        rintro _ ⟨ρ, hρ, rfl⟩; exact ⟨⟨ρ, (Φ.mem_coneRayFinset τ ρ).2 hρ⟩, Set.mem_univ _, rfl⟩
      · rintro _ ⟨ρ, -, rfl⟩
        exact Submodule.subset_span (PointedCone.subset_hull ⟨ρ.1,
          (Φ.mem_coneRayFinset τ ρ.1).1 ρ.2, rfl⟩)
    rw [hτ_basis, Set.image_univ] at hτ_span
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hτ_span
    classical
    let c : Φ.Ray → ℝ := fun ρ ↦ if hρ : ρ ∈ Φ.coneRayFinset τ then f ⟨ρ, hρ⟩ else 0
    have hsub : Φ.coneRayFinset τ ⊆ Φ.coneRayFinset σ := (Φ.coneRayFinset_subset_iff).2 hτσ
    have h1 : i (∑ ρ ∈ Φ.coneRayFinset σ, k ρ • Φ.rayGenerator ρ) =
        ∑ ρ ∈ Φ.coneRayFinset σ, (k ρ : ℝ) • i (Φ.rayGenerator ρ) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun ρ _ ↦ by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    have hfin : (f.sum fun ρ a ↦ a • i (Φ.rayGenerator ρ.1)) =
        ∑ ρ ∈ Φ.coneRayFinset σ, c ρ • i (Φ.rayGenerator ρ) := by
      have h_coe : (f.sum fun ρ a ↦ a • i (Φ.rayGenerator ρ.1)) =
          ∑ ρ : Φ.coneRayFinset τ, c ρ.1 • i (Φ.rayGenerator ρ.1) := by
        rw [Finsupp.sum]
        refine (Finset.sum_subset (Finset.subset_univ f.support) fun ρ _ hρ ↦ ?_).trans
          (Finset.sum_congr rfl fun ρ _ ↦ by simp only [c, ρ.2, ↓reduceDIte])
        rw [Finsupp.notMem_support_iff.1 hρ, zero_smul]
      rw [h_coe, Finset.sum_coe_sort (Φ.coneRayFinset τ) (fun ρ ↦ c ρ • i (Φ.rayGenerator ρ))]
      exact Finset.sum_subset hsub fun ρ _ hρ ↦ by simp only [c, hρ, ↓reduceDIte, zero_smul]
    have hsum_eq : ∑ ρ ∈ Φ.coneRayFinset σ, (k ρ : ℝ) • i (Φ.rayGenerator ρ) =
        ∑ ρ ∈ Φ.coneRayFinset σ, c ρ • i (Φ.rayGenerator ρ) := by rw [← h1, ← hf, hfin]
    have hcoeff := Φ.eq_of_sum_rayGenerator_eq hσ_sim hsum_eq
    have hk0 : ∀ ρ ∈ Φ.coneRayFinset σ, ρ ∉ Φ.coneRayFinset τ → k ρ = 0 := fun ρ hρσ hρτ ↦ by
      have hc0 : c ρ = 0 := by simp only [c, hρτ, ↓reduceDIte]
      have hkR : (k ρ : ℝ) = 0 := by rw [hcoeff ρ hρσ, hc0]
      exact Int.cast_eq_zero.1 hkR
    rw [Φ.mem_raySublattice_iff_exists_int_sum hτ_sim]
    exact ⟨k, (Finset.sum_subset hsub fun ρ hρσ hρτ ↦ by simp [hk0 ρ hρσ hρτ]).symm⟩
  have hrel : Rσ.relIndex (Nτ ⊔ Rσ) = Rτ.relIndex Nτ := by
    change Nat.card (↥(Nτ ⊔ Rσ) ⧸ Rσ.addSubgroupOf (Nτ ⊔ Rσ)) =
      Nat.card (↥Nτ ⧸ Rτ.addSubgroupOf Nτ)
    exact Nat.card_congr (addSubgroupQuotientEquiv (G := N) hinf).toEquiv
  rw [quotientConeVol_def, Φ.coneBoxCard_eq_coneMultiplicity hτ_sim, coneMultiplicity_def,
    coneMultiplicity_def, hNσ_top, AddSubgroup.relIndex_top_right]
  change (Nτ ⊔ Rσ).index * Rτ.relIndex Nτ = Rσ.index
  have hmul := AddSubgroup.relIndex_mul_index (H := Rσ) (K := Nτ ⊔ Rσ) le_sup_right
  rw [← hrel, mul_comm]
  exact hmul

/-- For a full-dimensional simplicial cone `σ ≥ τ`, `Φ.quotientConeVol τ σ > 0`. -/
theorem quotientConeVol_pos (Φ : Fan i) {τ σ : Φ.cones}
    (hsim : ∀ υ ∈ Φ.cones, υ.IsSimplicial) (hτσ : τ ≤ σ)
    (hfull : (Φ.coneRayFinset σ).card = Module.finrank ℝ V) :
    0 < Φ.quotientConeVol τ σ := by
  have hprod := Φ.quotientConeVol_mul_coneBoxCard hsim hτσ hfull
  have hpos : 0 < coneMultiplicity Φ.lattice (Φ.isToricCone σ.2) :=
    (⟨Φ.isToricCone σ.2, hsim σ.1 σ.2⟩ : IsSimplicialCone i σ.1).coneMultiplicity_pos Φ.lattice
  rw [← hprod] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- Wall-crossing index formula: if `τ ≤ η ≤ ω`, `μ₀ : N →+ ℤ` is surjective with kernel `N_η`,
and `ω(1) = insert ρ η(1)` with `μ₀ (v_ρ) ≠ 0`, then
`Vol_{ω / τ} = [N_η : N_τ + N_{η, ray}] * |μ₀(v_ρ)|`. -/
theorem quotientConeVol_eq_relIndex_mul_natAbs (Φ : Fan i) {τ η ω : Φ.cones}
    {ρ : Φ.Ray} {μ₀ : N →+ ℤ}
    (hτη : τ ≤ η) (hω_rays : Φ.coneRayFinset ω = insert ρ (Φ.coneRayFinset η))
    (hsurj : Function.Surjective μ₀) (hker : μ₀.ker = coneSublattice i η.1)
    (hμρ : μ₀ (Φ.rayGenerator ρ) ≠ 0) :
    Φ.quotientConeVol τ ω =
      (coneSublattice i τ.1 ⊔ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone η.2)).relIndex
        (coneSublattice i η.1) * (μ₀ (Φ.rayGenerator ρ)).natAbs := by
  let L : AddSubgroup N :=
    coneSublattice i τ.1 ⊔ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone η.2)
  let K : AddSubgroup N :=
    coneSublattice i τ.1 ⊔ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone ω.2)
  have hL_le_Nη : L ≤ coneSublattice i η.1 := by
    refine sup_le ?_ (raySublattice_le_coneSublattice Φ.lattice (Φ.isToricCone η.2))
    intro n hn; exact mem_coneSublattice.2 (Submodule.span_mono hτη (mem_coneSublattice.1 hn))
  have hK_eq : K = L ⊔ AddSubgroup.zmultiples (Φ.rayGenerator ρ) := by
    have hcl : AddSubgroup.closure {Φ.rayGenerator ρ} = AddSubgroup.zmultiples (Φ.rayGenerator ρ) :=
      by ext x; simp [AddSubgroup.mem_closure_singleton, AddSubgroup.mem_zmultiples_iff]
    have hRω : TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone ω.2) =
        TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone η.2) ⊔
          AddSubgroup.zmultiples (Φ.rayGenerator ρ) := by
      rw [Φ.raySublattice_eq_closure_coneRayFinset ω, Φ.raySublattice_eq_closure_coneRayFinset η,
        hω_rays, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq,
        AddSubgroup.closure_union, hcl, sup_comm]
    dsimp [K, L]; rw [hRω, sup_assoc]
  have hK_inf : coneSublattice i η.1 ⊓ K = L := by
    refine le_antisymm ?_ (le_inf hL_le_Nη (hK_eq ▸ le_sup_left))
    intro x ⟨hxη, hxK⟩
    have hxK' : x ∈ L ⊔ AddSubgroup.zmultiples (Φ.rayGenerator ρ) := hK_eq ▸ hxK
    rw [AddSubgroup.mem_sup] at hxK'
    obtain ⟨l, hl, _, ⟨a, rfl⟩, rfl⟩ := hxK'
    have h0 : μ₀ (l + a • Φ.rayGenerator ρ) = 0 := by rwa [← AddMonoidHom.mem_ker, hker]
    have hl0 : μ₀ l = 0 := by rw [← AddMonoidHom.mem_ker, hker]; exact hL_le_Nη hl
    rw [map_add, hl0, zero_add, map_zsmul, zsmul_eq_mul, mul_eq_zero] at h0
    rcases h0 with rfl | hbad
    · simpa using hl
    · exact (hμρ hbad).elim
  have hmapK : AddSubgroup.map μ₀ K = AddSubgroup.zmultiples (μ₀ (Φ.rayGenerator ρ)) := by
    rw [hK_eq, AddSubgroup.map_sup]
    have hmapL : AddSubgroup.map μ₀ L = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨l, hl, rfl⟩
      rw [AddSubgroup.mem_bot, ← AddMonoidHom.mem_ker, hker]; exact hL_le_Nη hl
    rw [hmapL, bot_sup_eq, AddMonoidHom.map_zmultiples]
  have hrel1 : K.relIndex (K ⊔ coneSublattice i η.1) = L.relIndex (coneSublattice i η.1) := by
    change Nat.card (↥(K ⊔ coneSublattice i η.1) ⧸ K.addSubgroupOf (K ⊔ coneSublattice i η.1)) =
      Nat.card (↥(coneSublattice i η.1) ⧸ L.addSubgroupOf (coneSublattice i η.1))
    rw [sup_comm]
    exact Nat.card_congr (addSubgroupQuotientEquiv (G := N) hK_inf).toEquiv
  have hidx2 : (K ⊔ coneSublattice i η.1).index = (μ₀ (Φ.rayGenerator ρ)).natAbs := by
    have hcomap : (AddSubgroup.zmultiples (μ₀ (Φ.rayGenerator ρ))).comap μ₀ =
        K ⊔ coneSublattice i η.1 := by
      rw [← hmapK, AddSubgroup.comap_map_eq, hker, sup_comm]
    rw [← hcomap, AddSubgroup.index_comap_of_surjective _ hsurj]
    exact Int.index_zmultiples (μ₀ (Φ.rayGenerator ρ))
  rw [quotientConeVol_def]
  change K.index = L.relIndex (coneSublattice i η.1) * (μ₀ (Φ.rayGenerator ρ)).natAbs
  rw [← AddSubgroup.relIndex_mul_index (H := K) (K := K ⊔ coneSublattice i η.1) le_sup_left,
    hidx2, hrel1]

end StarAndVolume

/-! ### 3. Interior Cones and Codimension-One Wall Balancing -/

section InteriorCones

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A cone `σ : Φ.cones` is an *interior cone* of `Φ` if its intrinsic (relative) interior lies
inside the topological interior of `Φ.support`. -/
def IsInteriorCone [TopologicalSpace V] (Φ : Fan i) (σ : Φ.cones) : Prop :=
  intrinsicInterior ℝ (σ.1 : Set V) ⊆ interior Φ.support

/-- Definitional unfolding of `Φ.IsInteriorCone σ`. -/
theorem isInteriorCone_def [TopologicalSpace V] (Φ : Fan i) (σ : Φ.cones) :
    Φ.IsInteriorCone σ ↔ intrinsicInterior ℝ (σ.1 : Set V) ⊆ interior Φ.support := Iff.rfl

/-- Every cone of a complete fan is an interior cone. -/
theorem IsComplete.isInteriorCone [TopologicalSpace V] {Φ : Fan i} (hcomp : Φ.IsComplete)
    (σ : Φ.cones) : Φ.IsInteriorCone σ := by
  have hsupp : Φ.support = Set.univ := Set.eq_univ_iff_forall.2 fun x ↦
    let ⟨τ, hτ, hx⟩ := (Φ.isComplete_iff).1 hcomp x; Φ.subset_support hτ hx
  rw [isInteriorCone_def, hsupp, interior_univ]
  exact Set.subset_univ _

private theorem isClosed_cone_of_fg [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (σ : Φ.cones) : IsClosed (σ.1 : Set V) := by
  have _ := Φ.lattice.finiteDimensional
  obtain ⟨S, hS_eq⟩ := Submodule.FG.cone_dualFG (Φ.isToricCone σ.2).fg
  have heq : (σ.1 : Set V) = ⋂ f ∈ (S : Set (Module.Dual ℝ V)), {x : V | 0 ≤ f x} := by
    rw [← hS_eq]; ext x
    simp only [SetLike.mem_coe, PointedCone.mem_dual, LinearMap.id_coe, id_eq, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun f _ ↦
    isClosed_le continuous_const f.continuous_of_finiteDimensional

private theorem vectorSpan_cone_eq_span (σ : PointedCone ℝ V) :
    vectorSpan ℝ (σ : Set V) = Submodule.span ℝ (σ : Set V) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (zero_mem σ)]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩; simpa using Submodule.subset_span hx
  · intro x hx; exact Submodule.subset_span ⟨x, hx, by simp⟩

private theorem affineSpan_cone_eq_span (σ : PointedCone ℝ V) :
    (affineSpan ℝ (σ : Set V) : Set V) = (Submodule.span ℝ (σ : Set V) : Set V) := by
  have h : affineSpan ℝ (σ : Set V) = ↑(Submodule.span ℝ (σ : Set V)) :=
    affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ (zero_mem σ))
  rw [h]; rfl

private theorem nonempty_intrinsicInterior_cone [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (σ : PointedCone ℝ V) :
    (intrinsicInterior ℝ (σ : Set V)).Nonempty := by
  have _ := Φ.lattice.finiteDimensional
  let d := Module.finrank ℝ V
  let e : (Fin d → ℝ) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  have him : e '' (e ⁻¹' (σ : Set V)) = (σ : Set V) := e.image_preimage _
  have hconv : Convex ℝ (e ⁻¹' (σ : Set V)) := σ.convex.linear_preimage e.toLinearMap
  have hne : (e ⁻¹' (σ : Set V)).Nonempty := ⟨0, by simp [zero_mem]⟩
  have hne_int := (intrinsicInterior_nonempty hconv).2 hne
  obtain ⟨z, hz⟩ := hne_int
  refine ⟨e z, ?_⟩
  rw [← him]
  change (e.toContinuousAffineEquiv z) ∈
    intrinsicInterior ℝ (e.toContinuousAffineEquiv '' (e ⁻¹' (σ : Set V)))
  rw [e.toContinuousAffineEquiv.intrinsicInterior_image]
  exact ⟨z, hz, rfl⟩

/-- If `x ∈ intrinsicInterior ℝ σ` and `x ∈ τ` for cones `σ, τ` of `Φ`, then `σ ≤ τ`. -/
theorem le_of_mem_intrinsicInterior_of_mem [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] (Φ : Fan i) {σ τ : Φ.cones} {x : V}
    (hx_int : x ∈ intrinsicInterior ℝ (σ.1 : Set V)) (hxτ : x ∈ τ.1) : σ ≤ τ := by
  have hface : (σ ⊓ τ).1.IsFaceOf σ.1 := Φ.inf_isFaceOf_left σ.2 τ.2
  rw [mem_intrinsicInterior] at hx_int
  obtain ⟨y, hy_int, rfl⟩ := hx_int
  rw [Φ.le_iff_forall_ray_le]
  intro ρ hρσ
  have hv_mem : i (Φ.rayGenerator ρ) ∈ (σ.1 : Set V) := Φ.rayGenerator_mem_of_le hρσ
  have hv_span : i (Φ.rayGenerator ρ) ∈ Submodule.span ℝ (σ.1 : Set V) :=
    Submodule.subset_span hv_mem
  have hy_span : (y : V) ∈ Submodule.span ℝ (σ.1 : Set V) := by
    change (y : V) ∈ (Submodule.span ℝ (σ.1 : Set V) : Set V)
    rw [← affineSpan_cone_eq_span]; exact y.2
  let f : ℝ → affineSpan ℝ (σ.1 : Set V) := fun t ↦
    ⟨(y : V) + (-t) • i (Φ.rayGenerator ρ), by
      change (y : V) + (-t) • i (Φ.rayGenerator ρ) ∈ (affineSpan ℝ (σ.1 : Set V) : Set V)
      rw [affineSpan_cone_eq_span]
      exact Submodule.add_mem _ hy_span (Submodule.smul_mem _ _ hv_span)⟩
  have hf_cont : Continuous f := by
    rw [continuous_induced_rng]
    exact continuous_const.add (continuous_neg.smul continuous_const)
  have h0 : f 0 ∈ interior ((↑) ⁻¹' (σ.1 : Set V) : Set (affineSpan ℝ (σ.1 : Set V))) := by
    have hf0 : f 0 = y := Subtype.ext (by simp [f])
    rwa [hf0]
  have hmem_nhds : ∀ᶠ t : ℝ in nhds 0,
      f t ∈ ((↑) ⁻¹' (σ.1 : Set V) : Set (affineSpan ℝ (σ.1 : Set V))) :=
    (hf_cont.continuousAt).eventually_mem (isOpen_interior.mem_nhds h0) |>.mono
      fun _ ht ↦ interior_subset ht
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hmem_nhds
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hfε : ((f ε : affineSpan ℝ (σ.1 : Set V)) : V) ∈ σ.1 := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
  have hcomb : ε • i (Φ.rayGenerator ρ) + ((f ε : affineSpan ℝ (σ.1 : Set V)) : V) = (y : V) := by
    change ε • i (Φ.rayGenerator ρ) + ((y : V) + (-ε) • i (Φ.rayGenerator ρ)) = (y : V)
    rw [neg_smul]; abel
  have hv_inf : ε • i (Φ.rayGenerator ρ) ∈ (σ ⊓ τ).1 := by
    refine hface.2 (σ.1.smul_mem hε_pos.le hv_mem) hfε zero_lt_one ?_
    rw [one_smul, hcomb]
    exact ⟨(interior_subset hy_int : y ∈ (↑) ⁻¹' (σ.1 : Set V)), hxτ⟩
  have hv_τ : i (Φ.rayGenerator ρ) ∈ τ.1 := by
    have h1 := (σ ⊓ τ).1.smul_mem (inv_pos.2 hε_pos).le hv_inf
    rw [inv_smul_smul₀ hε_pos.ne'] at h1; exact h1.2
  apply Subtype.coe_le_coe.1
  rw [Φ.toCone_eq_hull_rayGenerator ρ]
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hv_τ)

private theorem exists_nbhd_sub_mem_of_mem_intrinsicInterior [TopologicalSpace V]
    [IsTopologicalAddGroup V] {σ : PointedCone ℝ V} {x : V}
    (hx : x ∈ intrinsicInterior ℝ (σ : Set V)) :
    ∃ U ∈ nhds (0 : V), ∀ w ∈ U, w ∈ Submodule.span ℝ (σ : Set V) → x + w ∈ σ := by
  rw [mem_intrinsicInterior] at hx
  obtain ⟨y, hy_int, rfl⟩ := hx
  let W : Submodule ℝ V := Submodule.span ℝ (σ : Set V)
  have hspan : ∀ z : V, z ∈ W → z ∈ affineSpan ℝ (σ : Set V) := fun z hz ↦ by
    change z ∈ (affineSpan ℝ (σ : Set V) : Set V)
    rw [affineSpan_cone_eq_span]; exact hz
  have hyW : (y : V) ∈ W := by
    change (y : V) ∈ (W : Set V)
    rw [← affineSpan_cone_eq_span]; exact y.2
  let f : W → affineSpan ℝ (σ : Set V) := fun w ↦ ⟨(y : V) + w.1, hspan _ (W.add_mem hyW w.2)⟩
  have hf_cont : Continuous f := by
    rw [continuous_induced_rng]; exact continuous_const.add continuous_subtype_val
  have hf0 : f 0 = y := Subtype.ext (add_zero (y : V))
  have hmem : ∀ᶠ w : W in nhds 0,
      f w ∈ ((↑) ⁻¹' (σ : Set V) : Set (affineSpan ℝ (σ : Set V))) :=
    (hf_cont.continuousAt.eventually_mem (hf0.symm ▸ isOpen_interior.mem_nhds hy_int)).mono
      fun _ hw ↦ (interior_subset hw : f _ ∈ (↑) ⁻¹' (σ : Set V))
  rw [nhds_induced, Filter.eventually_iff, Filter.mem_comap] at hmem
  obtain ⟨U, hU_nhds, hUW⟩ := hmem
  exact ⟨U, hU_nhds, fun w hwU hwW ↦ hUW (by simpa using hwU : (⟨w, hwW⟩ : W) ∈ Subtype.val ⁻¹' U)⟩

/-- For a full-dimensional cone `σ` (`|σ(1)| = dim V`), `σ` is an interior cone of `Φ`. -/
theorem isInteriorCone_of_card_eq_finrank [TopologicalSpace V] [IsTopologicalAddGroup V]
    (Φ : Fan i) {σ : Φ.cones} (hσ : σ.1.IsSimplicial)
    (hfull : (Φ.coneRayFinset σ).card = Module.finrank ℝ V) : Φ.IsInteriorCone σ := by
  have _ := Φ.lattice.finiteDimensional
  have hspan : Submodule.span ℝ (σ.1 : Set V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Φ.card_coneRayFinset_eq_finrank_span hσ, hfull]
  rw [isInteriorCone_def]
  intro x hx
  obtain ⟨U, hU_nhds, hU⟩ := exists_nbhd_sub_mem_of_mem_intrinsicInterior hx
  refine mem_interior_iff_mem_nhds.2 ?_
  have hsub_ev : ∀ᶠ z in nhds x, z - x ∈ U :=
    (continuous_id.sub continuous_const).continuousAt.eventually_mem (by simpa using hU_nhds)
  exact hsub_ev.mono fun z hz ↦ Φ.subset_support σ.2 (by
    have hz_eq : z = x + (z - x) := by abel
    rw [hz_eq]; exact hU (z - x) hz (by rw [hspan]; trivial))

/-- If `σ` is an interior cone of `Φ` and `σ ≤ τ`, then `τ` is also an interior cone of `Φ`. -/
theorem IsInteriorCone.mono [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] {Φ : Fan i} {σ τ : Φ.cones} (hστ : σ ≤ τ) (hσ : Φ.IsInteriorCone σ) :
    Φ.IsInteriorCone τ := by
  have _ := Φ.lattice.finiteDimensional
  rw [isInteriorCone_def] at hσ ⊢
  intro y hy
  have hyτ : y ∈ τ.1 := intrinsicInterior_subset hy
  obtain ⟨x₀, hx₀⟩ := nonempty_intrinsicInterior_cone Φ σ.1
  have hx₀_int : x₀ ∈ interior Φ.support := hσ hx₀
  have hx₀_τ : x₀ ∈ τ.1 := hστ (intrinsicInterior_subset hx₀)
  have hcont_δ : Continuous (fun δ : ℝ ↦ (1 - δ) • x₀ + δ • y) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hev_δ : ∀ᶠ δ : ℝ in nhds 0, (1 - δ) • x₀ + δ • y ∈ interior Φ.support :=
    hcont_δ.continuousAt.eventually_mem (by simpa using isOpen_interior.mem_nhds hx₀_int)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 hev_δ
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let xδ : V := (1 - δ) • x₀ + δ • y
  have hxδ_int : xδ ∈ interior Φ.support := hr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
  have hxδ_τ_int : xδ ∈ intrinsicInterior ℝ (τ.1 : Set V) := by
    have hseg : xδ ∈ openSegment ℝ y x₀ := ⟨δ, 1 - δ, hδ_pos, sub_pos.2 hδ_lt1,
      add_sub_cancel _ _, by dsimp [xδ]; rw [add_comm]⟩
    exact τ.1.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy
      (subset_intrinsicClosure hx₀_τ) hseg
  have hunion_closed : IsClosed (⋃ υ ∈ {υ : Φ.cones | ¬ τ ≤ υ}, (υ.1 : Set V)) :=
    (Set.toFinite {υ : Φ.cones | ¬ τ ≤ υ}).isClosed_biUnion fun υ _ ↦ isClosed_cone_of_fg Φ υ
  have hxδ_not_bad : xδ ∉ (⋃ υ ∈ {υ : Φ.cones | ¬ τ ≤ υ}, (υ.1 : Set V)) := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop, not_exists, not_and]
    exact fun υ hnot hxδυ ↦ hnot (Φ.le_of_mem_intrinsicInterior_of_mem hxδ_τ_int hxδυ)
  let B : Set V := interior Φ.support ∩ (⋃ υ ∈ {υ : Φ.cones | ¬ τ ≤ υ}, (υ.1 : Set V))ᶜ
  have hB_open : IsOpen B := isOpen_interior.inter hunion_closed.isOpen_compl
  have hB_sub : ∀ z ∈ B, ∃ υ : Φ.cones, τ ≤ υ ∧ z ∈ υ.1 := fun z ⟨hz_int, hz_not_bad⟩ ↦ by
    obtain ⟨υ, hυ, hzυ⟩ := Φ.mem_support.1 (interior_subset hz_int)
    refine ⟨⟨υ, hυ⟩, ?_, hzυ⟩
    by_contra hnot; exact hz_not_bad (Set.mem_biUnion hnot hzυ)
  obtain ⟨U, hU_nhds, hU⟩ := exists_nbhd_sub_mem_of_mem_intrinsicInterior hy
  have hspan_diff : y - x₀ ∈ Submodule.span ℝ (τ.1 : Set V) :=
    Submodule.sub_mem _ (Submodule.subset_span hyτ) (Submodule.subset_span hx₀_τ)
  have hcontAt_α : ContinuousAt (fun α : ℝ ↦ (α * (1 - δ) / (1 - α)) • (y - x₀)) 0 :=
    ((continuousAt_id.mul continuousAt_const).div (continuousAt_const.sub continuousAt_id)
      (by norm_num)).smul continuousAt_const
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1
    (hcontAt_α.eventually_mem (by simpa using hU_nhds))
  let α : ℝ := min (r₁ / 2) (1 / 2)
  have hα_pos : 0 < α := lt_min (half_pos hr₁_pos) (by norm_num)
  have hα_lt1 : α < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let y' : V := y + (α * (1 - δ) / (1 - α)) • (y - x₀)
  have hy'_τ : y' ∈ τ.1 := hU _ (hr₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)))
    (Submodule.smul_mem _ _ hspan_diff)
  have hy_combo : (1 - α) • y' + α • xδ = y := by
    dsimp [y', xδ]
    rw [smul_add, smul_smul, mul_div_cancel₀ _ (sub_ne_zero.2 hα_lt1.ne'), smul_add, smul_smul,
      smul_smul, smul_sub]
    module
  refine mem_interior_iff_mem_nhds.2 ?_
  let f : V → V := fun w ↦ α⁻¹ • (w - (1 - α) • y')
  have hfy : f y = xδ := by
    dsimp [f]; rw [← hy_combo, add_sub_cancel_left, inv_smul_smul₀ hα_pos.ne']
  have hev_w : ∀ᶠ w in nhds y, f w ∈ B :=
    (continuous_const.smul (continuous_id.sub continuous_const)).continuousAt.eventually_mem
      (by simpa [f, hfy] using hB_open.mem_nhds ⟨hxδ_int, hxδ_not_bad⟩)
  refine hev_w.mono fun w hw ↦ ?_
  obtain ⟨υ, hτυ, hfwυ⟩ := hB_sub (f w) hw
  have hw_eq : w = (1 - α) • y' + α • f w := by dsimp [f]; rw [smul_inv_smul₀ hα_pos.ne']; abel
  rw [hw_eq]
  exact Φ.subset_support υ.2 (υ.1.add_mem (υ.1.smul_mem (sub_nonneg.2 hα_lt1.le) (hτυ hy'_τ))
    (υ.1.smul_mem hα_pos.le hfwυ))

/-- For a codimension-one interior cone `η` (`|η(1)| + 1 = dim V`), there exist a primitive
annihilator `μ₀ : N →+ ℤ` with `μ₀.ker = coneSublattice i η.1` and two maximal cones `ωp, ωm`
in `Star(η)` taking opposite signs on the new rays `ρp, ρm`. -/
theorem exists_two_maximal_of_isInteriorCone_codim_one [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i)
    (hsim : ∀ υ ∈ Φ.cones, υ.IsSimplicial) {η : Φ.cones} (hη_int : Φ.IsInteriorCone η)
    (hη_codim : (Φ.coneRayFinset η).card + 1 = Module.finrank ℝ V) :
    ∃ (μ₀ : N →+ ℤ) (ωp ωm : Φ.cones) (ρp ρm : Φ.Ray),
      Function.Surjective μ₀ ∧ μ₀.ker = coneSublattice i η.1 ∧
      η ≤ ωp ∧ η ≤ ωm ∧
      Φ.coneRayFinset ωp = insert ρp (Φ.coneRayFinset η) ∧
      Φ.coneRayFinset ωm = insert ρm (Φ.coneRayFinset η) ∧
      0 < μ₀ (Φ.rayGenerator ρp) ∧ μ₀ (Φ.rayGenerator ρm) < 0 := by
  have _ := Φ.lattice.finiteDimensional
  have _ : Module.Finite ℤ N := Φ.lattice.finite
  have _ : Module.Free ℤ N := Φ.lattice.free
  let Q := N ⧸ coneSublattice i η.1
  have _ : Module.Free ℤ Q := inferInstance
  have _ : Module.Finite ℤ Q := Module.Finite.of_surjective
    (QuotientAddGroup.mk' _).toIntLinearMap (QuotientAddGroup.mk'_surjective _)
  have hrank_Nη : Module.finrank ℤ (coneSublattice i η.1) = (Φ.coneRayFinset η).card := by
    have hsim_η : IsSimplicialCone i η.1 := ⟨Φ.isToricCone η.2, hsim η.1 η.2⟩
    rw [hsim_η.finrank_coneSublattice Φ.lattice]
    let e : Φ.coneRayFinset η ≃ ToricRay η.1 :=
      (Equiv.subtypeEquivRight fun ρ ↦ Φ.mem_coneRayFinset η ρ).trans (Φ.rayEquiv η)
    rw [← Nat.card_congr e]
    exact (Nat.card_eq_fintype_card (α := Φ.coneRayFinset η)).trans (Fintype.card_coe _)
  have hrank_N : Module.finrank ℤ N = Module.finrank ℝ V := Φ.lattice.finrank_eq
  have hrank_Q : Module.finrank ℤ Q = 1 := by
    let bQ := Module.Free.chooseBasis ℤ Q
    let q : N →ₗ[ℤ] Q := (QuotientAddGroup.mk' (coneSublattice i η.1)).toIntLinearMap
    let sec : Q →ₗ[ℤ] N := bQ.constr ℤ fun j ↦
      Classical.choose (QuotientAddGroup.mk'_surjective _ (bQ j))
    have hq_sec : ∀ x : Q, q (sec x) = x := by
      have hcomp : q.comp sec = LinearMap.id := bQ.ext fun j ↦ by
        simp only [LinearMap.comp_apply, sec, Module.Basis.constr_basis, LinearMap.id_apply]
        exact Classical.choose_spec (QuotientAddGroup.mk'_surjective _ (bQ j))
      exact LinearMap.congr_fun hcomp
    let L : Submodule ℤ N := (coneSublattice i η.1).toIntSubmodule
    let φ : N →ₗ[ℤ] Q × ↥L :=
      { toFun := fun n ↦ (q n, ⟨n - sec (q n), by
          change n - sec (q n) ∈ coneSublattice i η.1
          rw [← QuotientAddGroup.eq_zero_iff]
          change q (n - sec (q n)) = 0
          rw [map_sub, hq_sec, sub_self]⟩)
        map_add' := fun n₁ n₂ ↦ by
          ext <;> simp [map_add, sub_add_sub_comm]
        map_smul' := fun a n ↦ by
          ext <;> simp [map_smul, smul_sub] }
    let ψ : Q × ↥L →ₗ[ℤ] N :=
      { toFun := fun p ↦ sec p.1 + p.2.1
        map_add' := fun p₁ p₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
          abel
        map_smul' := fun a p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, smul_add,
            RingHom.id_apply] }
    have he : N ≃ₗ[ℤ] Q × ↥L := LinearEquiv.ofLinearMap φ ψ
      (LinearMap.ext fun p ↦ Prod.ext
        (by
          change q (sec p.1 + p.2.1) = p.1
          rw [map_add, hq_sec,
            show q p.2.1 = 0 from (QuotientAddGroup.eq_zero_iff p.2.1).2 p.2.2, add_zero])
        (Subtype.ext (by
          change sec p.1 + p.2.1 - sec (q (sec p.1 + p.2.1)) = p.2.1
          rw [map_add, hq_sec,
            show q p.2.1 = 0 from (QuotientAddGroup.eq_zero_iff p.2.1).2 p.2.2,
            add_zero, add_sub_cancel_left])))
      (LinearMap.ext fun n ↦ by change sec (q n) + (n - sec (q n)) = n; abel)
    have hsum_rank : Module.finrank ℤ N = Module.finrank ℤ Q + Module.finrank ℤ L := by
      rw [he.finrank_eq, Module.finrank_prod]
    have hL_eq : Module.finrank ℤ L = Module.finrank ℤ (coneSublattice i η.1) := rfl
    omega
  let bQ : Module.Basis (Fin 1) ℤ Q := (Module.Free.chooseBasis ℤ Q).reindex
    (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ Q), hrank_Q]))
  let qHom : Q →+ ℤ := (bQ.coord 0).toAddMonoidHom
  let μ₀ : N →+ ℤ := qHom.comp (QuotientAddGroup.mk' (coneSublattice i η.1))
  have hqHom_surj : Function.Surjective qHom := fun z ↦ ⟨z • bQ 0, by simp [qHom]⟩
  have hμ₀_surj : Function.Surjective μ₀ := hqHom_surj.comp (QuotientAddGroup.mk'_surjective _)
  have hμ₀_ker : μ₀.ker = coneSublattice i η.1 := by
    ext n; rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
    refine ⟨fun h ↦ (QuotientAddGroup.eq_zero_iff n).1 (bQ.repr.injective (Finsupp.ext fun j ↦ ?_)),
      fun hn ↦ ?_⟩
    · rw [Fin.fin_one_eq_zero j]
      have h0 : (bQ.repr (QuotientAddGroup.mk' (coneSublattice i η.1) n)) 0 = 0 := h
      have hr : (bQ.repr (0 : Q)) 0 = 0 := by simp
      rw [hr]
      exact h0
    · change qHom (QuotientAddGroup.mk' (coneSublattice i η.1) n) = 0
      rw [show QuotientAddGroup.mk' (coneSublattice i η.1) n = 0 from
        (QuotientAddGroup.eq_zero_iff n).2 hn, map_zero]
  obtain ⟨x₀, hx₀⟩ := nonempty_intrinsicInterior_cone Φ η.1
  have hx₀_int : x₀ ∈ interior Φ.support := hη_int hx₀
  obtain ⟨v₀, hv₀⟩ := hμ₀_surj 1
  have find_side : ∀ (s : ℤ), s = 1 ∨ s = -1 →
      ∃ (ω : Φ.cones) (ρ : Φ.Ray),
        η ≤ ω ∧ Φ.coneRayFinset ω = insert ρ (Φ.coneRayFinset η) ∧
        0 < s * μ₀ (Φ.rayGenerator ρ) := by
    intro s hs
    have hcont : Continuous (fun ε : ℝ ↦ x₀ + ε • (s • i v₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev : ∀ᶠ ε : ℝ in nhds 0, x₀ + ε • (s • i v₀) ∈ interior Φ.support :=
      hcont.continuousAt.eventually_mem (by simpa using isOpen_interior.mem_nhds hx₀_int)
    have hunion_closed : IsClosed (⋃ υ ∈ {υ : Φ.cones | ¬ η ≤ υ}, (υ.1 : Set V)) :=
      (Set.toFinite {υ : Φ.cones | ¬ η ≤ υ}).isClosed_biUnion fun υ _ ↦ isClosed_cone_of_fg Φ υ
    have hx₀_not_bad : x₀ ∉ (⋃ υ ∈ {υ : Φ.cones | ¬ η ≤ υ}, (υ.1 : Set V)) := by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop, not_exists,
        not_and]
      exact fun υ hnot hx₀υ ↦ hnot (Φ.le_of_mem_intrinsicInterior_of_mem hx₀ hx₀υ)
    have hev2 : ∀ᶠ ε : ℝ in nhds 0,
        x₀ + ε • (s • i v₀) ∉ (⋃ υ ∈ {υ : Φ.cones | ¬ η ≤ υ}, (υ.1 : Set V)) := by
      have hopen : (⋃ υ ∈ {υ : Φ.cones | ¬ η ≤ υ}, (υ.1 : Set V))ᶜ ∈
          nhds (x₀ + (0 : ℝ) • (s • i v₀)) := by
        simpa [zero_smul, add_zero] using hunion_closed.isOpen_compl.mem_nhds hx₀_not_bad
      exact hcont.continuousAt.eventually_mem hopen
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hev.and hev2)
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    have hz := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
    obtain ⟨υ, hυ, hzυ⟩ := Φ.mem_support.1 (interior_subset hz.1)
    have hηυ : η ≤ ⟨υ, hυ⟩ := by by_contra hnot; exact hz.2 (Set.mem_biUnion hnot hzυ)
    let ω : Φ.cones := ⟨υ, hυ⟩
    have hμ₀_real : ∀ n : N, (Φ.lattice.realCharacter μ₀) (i n) = (μ₀ n : ℝ) :=
      fun n ↦ Φ.lattice.realCharacter_apply μ₀ n
    have hη_ker : ∀ y ∈ Submodule.span ℝ (η.1 : Set V), Φ.lattice.realCharacter μ₀ y = 0 := by
      intro y hy
      have hsub : Submodule.span ℝ (η.1 : Set V) ≤
          LinearMap.ker (Φ.lattice.realCharacter μ₀) := by
        refine Submodule.span_le.2 fun z hz ↦ ?_
        rw [← Φ.hull_rayGenerator_eq_cone η] at hz
        have hker_gen : Submodule.span ℝ ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ η}) ≤
            LinearMap.ker (Φ.lattice.realCharacter μ₀) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨ρ, hρ, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, Function.comp_apply, hμ₀_real, Int.cast_eq_zero,
            ← AddMonoidHom.mem_ker, hμ₀_ker, mem_coneSublattice]
          exact Submodule.subset_span (Φ.rayGenerator_mem_of_le hρ)
        exact hker_gen (PointedCone.hull_le_span ℝ _ hz)
      exact hsub hy
    have hz_val : Φ.lattice.realCharacter μ₀ (x₀ + ε • (s • i v₀)) = ε * (s : ℝ) := by
      rw [map_add, hη_ker x₀ (Submodule.subset_span (intrinsicInterior_subset hx₀)), zero_add,
        map_smul, map_zsmul, hμ₀_real v₀, hv₀, Int.cast_one, zsmul_eq_mul, mul_one, smul_eq_mul]
    have hpos_z : 0 < (s : ℝ) * Φ.lattice.realCharacter μ₀ (x₀ + ε • (s • i v₀)) := by
      rw [hz_val]
      have hs2 : (s : ℝ) * (s : ℝ) = 1 := by rcases hs with rfl | rfl <;> norm_num
      nlinarith
    obtain ⟨c, hc_nonneg, hc_sum⟩ := Φ.exists_nonneg_sum_rayGenerator_of_mem (σ := ω) hzυ
    have hsum_val : Φ.lattice.realCharacter μ₀ (x₀ + ε • (s • i v₀)) =
        ∑ ν ∈ Φ.coneRayFinset ω, c ν * (μ₀ (Φ.rayGenerator ν) : ℝ) := by
      rw [hc_sum, map_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, hμ₀_real, smul_eq_mul]
    have hexists_ray : ∃ ρ ∈ Φ.coneRayFinset ω, 0 < (s : ℝ) * (μ₀ (Φ.rayGenerator ρ) : ℝ) := by
      by_contra hnone; push Not at hnone
      have hle0 : (s : ℝ) * Φ.lattice.realCharacter μ₀ (x₀ + ε • (s • i v₀)) ≤ 0 := by
        rw [hsum_val, Finset.mul_sum]
        refine Finset.sum_nonpos fun ν hν ↦ ?_
        rw [show (s : ℝ) * (c ν * (μ₀ (Φ.rayGenerator ν) : ℝ)) =
          c ν * ((s : ℝ) * (μ₀ (Φ.rayGenerator ν) : ℝ)) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg ν) (hnone ν hν)
      linarith
    obtain ⟨ρ, hρω, hρ_pos⟩ := hexists_ray
    have hρ_not_η : ρ ∉ Φ.coneRayFinset η := fun hρη ↦ by
      have h0 : μ₀ (Φ.rayGenerator ρ) = 0 := by
        rw [← AddMonoidHom.mem_ker, hμ₀_ker, mem_coneSublattice]
        exact Submodule.subset_span (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset η ρ).1 hρη))
      simp [h0] at hρ_pos
    have hη_sub : Φ.coneRayFinset η ⊆ Φ.coneRayFinset ω :=
      (Φ.coneRayFinset_subset_iff).2 hηυ
    have hcard_le : (Φ.coneRayFinset ω).card ≤ Module.finrank ℝ V :=
      Φ.card_coneRayFinset_le_finrank (hsim ω.1 ω.2)
    have hcard_ins : (insert ρ (Φ.coneRayFinset η)).card ≤ (Φ.coneRayFinset ω).card :=
      Finset.card_le_card (Finset.insert_subset hρω hη_sub)
    have hcard_ins' : Module.finrank ℝ V ≤ (Φ.coneRayFinset ω).card := by
      rwa [Finset.card_insert_of_notMem hρ_not_η, hη_codim] at hcard_ins
    have hcard_eq : (Φ.coneRayFinset ω).card ≤ (insert ρ (Φ.coneRayFinset η)).card := by
      rw [Finset.card_insert_of_notMem hρ_not_η, hη_codim]
      exact hcard_le
    have hω_eq : insert ρ (Φ.coneRayFinset η) = Φ.coneRayFinset ω :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hρω hη_sub) hcard_eq
    exact ⟨ω, ρ, hηυ, hω_eq.symm, by exact_mod_cast hρ_pos⟩
  obtain ⟨ωp, ρp, hηp, hraysp, hposp⟩ := find_side 1 (Or.inl rfl)
  obtain ⟨ωm, ρm, hηm, hraysm, hposm⟩ := find_side (-1) (Or.inr rfl)
  refine ⟨μ₀, ωp, ωm, ρp, ρm, hμ₀_surj, hμ₀_ker, hηp, hηm, hraysp, hraysm, ?_, ?_⟩
  · simpa using hposp
  · linarith

end InteriorCones

end TauCeti.Toric.Fan
