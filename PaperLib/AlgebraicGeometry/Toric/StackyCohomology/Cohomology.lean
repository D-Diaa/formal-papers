module

public import PaperLib.AlgebraicGeometry.Toric.StackyCohomology.Box
public import PaperLib.AlgebraicTopology.CharacteristicClass.ProjectiveTruncation
public import PaperLib.Analysis.SpecialFunctions.GammaProduct
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Basic
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Orbifold Cohomology, Compactly Supported Cohomology, Involution, and Characteristic Classes

For a finite simplicial fan `Φ` in an integral lattice `i : N →+ V`, this module formalizes the
twisted-sector orbifold cohomology spaces `H_γ` and `H_γ^c` of Borisov–Chen–Smith and
Borisov–Horja, their direct sums `OrbifoldCohomology` and `CompactOrbifoldCohomology`, the
orbifold involution `*`, and the formal power-series characteristic classes `orbifoldGammaClass`
(`\hat{Γ}_γ`) and `orbifoldToddClass` (`\mathrm{Td}(γ)`), together with the Gamma–Todd reflection
identity. (Compact-support integration `∫_γ`, `orbifoldEulerPairing`, and concrete witnesses live
in `PaperLib.AlgebraicGeometry.Toric.StackyCohomology.Integral`.)

## Main declarations

- `TauCeti.Toric.Fan.sectorCohomologyIdeal`, `TauCeti.Toric.Fan.SectorCohomology`,
  `TauCeti.Toric.Fan.sectorLinkDivisor`, `TauCeti.Toric.Fan.liftSectorCohomology`:
  twisted-sector cohomology ring `H_γ` and link classes.
- `TauCeti.Toric.Fan.orbifoldDivisorClass`, `TauCeti.Toric.Fan.orbifoldDivisorLinearRel`,
  `TauCeti.Toric.Fan.orbifoldDivisorClass_unique`,
  `TauCeti.Toric.Fan.prod_orbifoldDivisorClass_eq_zero_of_not_star`,
  `TauCeti.Toric.Fan.isNilpotent_orbifoldDivisorClass`:
  unique solution of `D_ρ` on `σ(γ)`, Stanley–Reisner vanishing, and nilpotency.
- `TauCeti.Toric.Fan.SectorInteriorCone`, `TauCeti.Toric.Fan.CompactSectorCohomology`,
  `TauCeti.Toric.Fan.compactSectorGen`: compactly supported twisted-sector module `H_γ^c`.
- `TauCeti.Toric.Fan.OrbifoldCohomology`, `TauCeti.Toric.Fan.CompactOrbifoldCohomology`,
  `TauCeti.Toric.Fan.sectorInvolution`, `TauCeti.Toric.Fan.orbifoldInvolution`:
  global orbifold spaces and involution `*`.
- `TauCeti.Toric.Fan.orbifoldGammaClass`, `TauCeti.Toric.Fan.orbifoldToddClass`,
  `TauCeti.Toric.Fan.orbifoldGammaClass_star_mul`:
  characteristic classes and Gamma–Todd reflection.
-/

@[expose] public section

namespace TauCeti.Toric.Fan

section SectorCohomologyRing

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Link rays `Star(σ(γ))(1) \ σ(γ)(1)` of a twisted sector `γ : Φ.BoxSector`. -/
noncomputable abbrev sectorLinkRays (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : Type _ :=
  Φ.starLinkRays (γ.minCone hsim)

/-- Polynomial ring `ℂ[D_ρ : ρ ∈ Star(σ(γ))(1) \ σ(γ)(1)]`. -/
noncomputable abbrev SectorPoly (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : Type _ :=
  MvPolynomial (Φ.sectorLinkRays hsim γ) ℂ

/-- The Stanley–Reisner plus linear-relation ideal defining `H_γ`. -/
noncomputable def sectorCohomologyIdeal (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : Ideal (Φ.SectorPoly hsim γ) :=
  let τ := γ.minCone hsim
  let sr := Ideal.span
    {f : Φ.SectorPoly hsim γ | ∃ J : Finset (Φ.sectorLinkRays hsim γ),
      (¬ ∃ σ ∈ Φ.starCones τ, ∀ ρ ∈ J, ρ.1 ∈ Φ.coneRayFinset σ) ∧
      f = ∏ ρ ∈ J, MvPolynomial.X ρ}
  let lin := Ideal.span
    {f : Φ.SectorPoly hsim γ | ∃ μ : N →+ ℤ,
      (∀ ν ∈ Φ.coneRayFinset τ, μ (Φ.rayGenerator ν) = 0) ∧
      f = ∑ ρ : Φ.sectorLinkRays hsim γ, (μ (Φ.rayGenerator ρ.1) : ℂ) • MvPolynomial.X ρ}
  sr ⊔ lin

/-- The twisted-sector orbifold cohomology `ℂ`-algebra `H_γ`. -/
noncomputable abbrev SectorCohomology (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : Type _ :=
  Φ.SectorPoly hsim γ ⧸ Φ.sectorCohomologyIdeal hsim γ

/-- Quotient homomorphism `ℂ[D_ρ : ρ ∈ Star(σ(γ)) \ σ(γ)] →ₐ[ℂ] H_γ`. -/
noncomputable def toSectorCohomology (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : Φ.SectorPoly hsim γ →ₐ[ℂ] Φ.SectorCohomology hsim γ :=
  Ideal.Quotient.mkₐ ℂ (Φ.sectorCohomologyIdeal hsim γ)

/-- Link ray divisor class `D_ρ ∈ H_γ` for `ρ ∈ Star(σ(γ)) \ σ(γ)`. -/
noncomputable def sectorLinkDivisor (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (ρ : Φ.sectorLinkRays hsim γ) : Φ.SectorCohomology hsim γ :=
  Φ.toSectorCohomology hsim γ (MvPolynomial.X ρ)

private theorem toSectorCohomology_eq_zero_of_mem (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) {f : Φ.SectorPoly hsim γ}
    (hf : f ∈ Φ.sectorCohomologyIdeal hsim γ) :
    Φ.toSectorCohomology hsim γ f = 0 := by
  change Ideal.Quotient.mk (Φ.sectorCohomologyIdeal hsim γ) f = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2 hf

/-- The product of `sectorLinkDivisor` over any non-star subset `J` vanishes in `H_γ`. -/
theorem prod_sectorLinkDivisor_eq_zero_of_not_star (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {J : Finset (Φ.sectorLinkRays hsim γ)}
    (hJ : ¬ ∃ σ ∈ Φ.starCones (γ.minCone hsim), ∀ ρ ∈ J, ρ.1 ∈ Φ.coneRayFinset σ) :
    ∏ ρ ∈ J, Φ.sectorLinkDivisor hsim γ ρ = 0 := by
  have hmem : (∏ ρ ∈ J, MvPolynomial.X ρ : Φ.SectorPoly hsim γ) ∈
      Φ.sectorCohomologyIdeal hsim γ :=
    Ideal.mem_sup_left (Ideal.subset_span ⟨J, hJ, rfl⟩)
  simpa [sectorLinkDivisor, map_prod] using Φ.toSectorCohomology_eq_zero_of_mem hsim γ hmem

/-- Linear relation in `H_γ` for any character `μ` vanishing on `σ(γ)`. -/
theorem sum_sectorLinkDivisor_eq_zero (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) {μ : N →+ ℤ}
    (hμ : ∀ ν ∈ Φ.coneRayFinset (γ.minCone hsim), μ (Φ.rayGenerator ν) = 0) :
    ∑ ρ : Φ.sectorLinkRays hsim γ,
      (μ (Φ.rayGenerator ρ.1) : ℂ) • Φ.sectorLinkDivisor hsim γ ρ = 0 := by
  have hmem : (∑ ρ : Φ.sectorLinkRays hsim γ,
      (μ (Φ.rayGenerator ρ.1) : ℂ) • MvPolynomial.X ρ : Φ.SectorPoly hsim γ) ∈
      Φ.sectorCohomologyIdeal hsim γ :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨μ, hμ, rfl⟩)
  simpa [sectorLinkDivisor, map_sum, map_smul] using
    Φ.toSectorCohomology_eq_zero_of_mem hsim γ hmem

/-- Lift a `ℂ`-algebra map from `SectorPoly` vanishing on Stanley–Reisner and linear relations
to `SectorCohomology`. -/
noncomputable def liftSectorCohomology (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : Φ.sectorLinkRays hsim γ → A)
    (hsr : ∀ J : Finset (Φ.sectorLinkRays hsim γ),
      (¬ ∃ σ ∈ Φ.starCones (γ.minCone hsim), ∀ ρ ∈ J, ρ.1 ∈ Φ.coneRayFinset σ) →
      ∏ ρ ∈ J, f ρ = 0)
    (hlin : ∀ μ : N →+ ℤ,
      (∀ ν ∈ Φ.coneRayFinset (γ.minCone hsim), μ (Φ.rayGenerator ν) = 0) →
      ∑ ρ : Φ.sectorLinkRays hsim γ, (μ (Φ.rayGenerator ρ.1) : ℂ) • f ρ = 0) :
    Φ.SectorCohomology hsim γ →ₐ[ℂ] A :=
  Ideal.Quotient.liftₐ (Φ.sectorCohomologyIdeal hsim γ) (MvPolynomial.aeval f) <| by
    intro p hp
    have hle : Φ.sectorCohomologyIdeal hsim γ ≤ RingHom.ker (MvPolynomial.aeval f).toRingHom := by
      refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
      · rintro _ ⟨J, hJ, rfl⟩; simpa [RingHom.mem_ker, map_prod] using hsr J hJ
      · rintro _ ⟨μ, hμ, rfl⟩; simpa [RingHom.mem_ker, map_sum, map_smul] using hlin μ hμ
    exact RingHom.mem_ker.1 (hle hp)

/-- Action of `liftSectorCohomology` on `sectorLinkDivisor`. -/
@[simp]
theorem liftSectorCohomology_sectorLinkDivisor (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) {A : Type*} [CommRing A]
    [Algebra ℂ A] (f : Φ.sectorLinkRays hsim γ → A) (hsr) (hlin)
    (ρ : Φ.sectorLinkRays hsim γ) :
    Φ.liftSectorCohomology hsim γ f hsr hlin (Φ.sectorLinkDivisor hsim γ ρ) = f ρ := by
  change (MvPolynomial.aeval f) (MvPolynomial.X ρ) = f ρ
  exact MvPolynomial.aeval_X f ρ

end SectorCohomologyRing

section OrbifoldDivisors

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- On a simplicial cone `τ`, for every ray `ν ∈ τ(1)` there exist an integer `k > 0` and a
character `μ : N →+ ℤ` such that `μ (v_ν) = k` and `μ (v_ρ) = 0` for all other `ρ ∈ τ(1)`. -/
theorem exists_dualCharacter_of_mem_coneRayFinset (Φ : Fan i) {τ : Φ.cones}
    (hτ : τ.1.IsSimplicial) {ν : Φ.Ray} (hν : ν ∈ Φ.coneRayFinset τ) :
    ∃ (k : ℕ) (μ : N →+ ℤ), 0 < k ∧
      μ (Φ.rayGenerator ν) = (k : ℤ) ∧
      ∀ ρ ∈ Φ.coneRayFinset τ, ρ ≠ ν → μ (Φ.rayGenerator ρ) = 0 := by
  classical
  let _ := Φ.lattice.free
  let _ := Φ.lattice.finite
  let v : ToricRay τ.1 → N := primitiveGenerator Φ.lattice (Φ.isToricCone τ.2)
  have hliℤ : LinearIndependent ℤ v :=
    (linearIndependent_comp_iff_of_liftBaseChange_injective
      Φ.lattice.isBaseChange.liftBaseChange_injective).1
      (linearIndependent_primitiveGenerator_of_isSimplicial Φ.lattice (Φ.isToricCone τ.2) hτ)
  let L : Submodule ℤ N := Submodule.span ℤ (Set.range v)
  let bV : Module.Basis (ToricRay τ.1) ℤ L := Module.Basis.span hliℤ
  let rν : ToricRay τ.1 := ν.toToricRay Φ τ ((Φ.mem_coneRayFinset τ ν).1 hν)
  let f₀ : L →ₗ[ℤ] ℤ := bV.constr ℤ (fun r ↦ if r = rν then (1 : ℤ) else 0)
  let ⟨s, bN, bL, emb, a, snf⟩ := L.smithNormalForm (Module.Free.chooseBasis ℤ N)
  let k : ℕ := ∏ t : Fin s, (a t).natAbs
  have ha_ne : ∀ t : Fin s, a t ≠ 0 := fun t h0 ↦
    Module.Basis.ne_zero bL t (Subtype.coe_injective (by simp [snf t, h0]))
  have hk_pos : 0 < k := Finset.prod_pos fun t _ ↦ Int.natAbs_pos.2 (ha_ne t)
  have hdvd : ∀ t : Fin s, a t ∣ (k : ℤ) := fun t ↦
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)))
  let gVal : _ → ℤ := fun j ↦
    if hj : ∃ t : Fin s, emb t = j then ((k : ℤ) / a hj.choose) * f₀ (bL hj.choose) else 0
  let mLin : N →ₗ[ℤ] ℤ := bN.constr ℤ gVal
  have hmL : ∀ x : L, mLin (x : N) = (k : ℤ) * f₀ x := fun x ↦ by
    have hrepr : x = ∑ t : Fin s, bL.repr x t • bL t := (bL.sum_repr x).symm
    conv_lhs => rw [hrepr]
    conv_rhs => rw [hrepr]
    rw [Submodule.coe_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, map_zsmul, map_zsmul, snf t, map_zsmul]
    have hex : ∃ t' : Fin s, emb t' = emb t := ⟨t, rfl⟩
    have hg : mLin (bN (emb t)) = ((k : ℤ) / a t) * f₀ (bL t) := by
      change (bN.constr ℤ gVal) (bN (emb t)) = _
      rw [Module.Basis.constr_basis]
      change (if hj : ∃ t' : Fin s, emb t' = emb t then
        ((k : ℤ) / a hj.choose) * f₀ (bL hj.choose) else 0) = _
      simp only [hex, ↓reduceDIte, show hex.choose = t from emb.injective hex.choose_spec]
    rw [hg, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    have hmul : a t * ((k : ℤ) / a t) = (k : ℤ) := Int.mul_ediv_cancel' (hdvd t)
    calc
      bL.repr x t * (a t * ((k : ℤ) / a t * f₀ (bL t))) =
          bL.repr x t * ((a t * ((k : ℤ) / a t)) * f₀ (bL t)) := by ring
      _ = bL.repr x t * ((k : ℤ) * f₀ (bL t)) := by rw [hmul]
      _ = (k : ℤ) * (bL.repr x t * f₀ (bL t)) := by ring
  refine ⟨k, mLin.toAddMonoidHom, hk_pos, ?_, fun ρ hρ hne ↦ ?_⟩
  · have hvν : Φ.rayGenerator ν = v rν := (Φ.primitiveGenerator_toToricRay τ ν _).symm
    have hbV : (⟨v rν, Submodule.subset_span ⟨rν, rfl⟩⟩ : L) = bV rν :=
      Subtype.ext (Module.Basis.coe_span_apply hliℤ rν).symm
    change mLin (Φ.rayGenerator ν) = (k : ℤ)
    rw [hvν, hmL ⟨v rν, Submodule.subset_span ⟨rν, rfl⟩⟩, hbV]
    simp [f₀]
  · let rρ : ToricRay τ.1 := ρ.toToricRay Φ τ ((Φ.mem_coneRayFinset τ ρ).1 hρ)
    have hr_ne : rρ ≠ rν := fun heq ↦ hne <| by
      have h1 : ρ.toToricRay Φ τ ((Φ.mem_coneRayFinset τ ρ).1 hρ) =
          ν.toToricRay Φ τ ((Φ.mem_coneRayFinset τ ν).1 hν) := heq
      have h2 := congrArg ToricRay.toPointedCone h1
      rw [Ray.toPointedCone_toToricRay, Ray.toPointedCone_toToricRay] at h2
      exact Subtype.ext (Subtype.ext h2)
    have hvρ : Φ.rayGenerator ρ = v rρ := (Φ.primitiveGenerator_toToricRay τ ρ _).symm
    have hbV : (⟨v rρ, Submodule.subset_span ⟨rρ, rfl⟩⟩ : L) = bV rρ :=
      Subtype.ext (Module.Basis.coe_span_apply hliℤ rρ).symm
    change mLin (Φ.rayGenerator ρ) = 0
    rw [hvρ, hmL ⟨v rρ, Submodule.subset_span ⟨rρ, rfl⟩⟩, hbV]
    simp [f₀, hr_ne]

/-- Full orbifold divisor class `D_ρ ∈ H_γ` defined for every ray `ρ : Φ.Ray`:
`sectorLinkDivisor` on `Star(σ(γ)) \ σ(γ)`, `0` outside `Star(σ(γ))`, and the unique linear-relation
solution on `σ(γ)`. -/
noncomputable def orbifoldDivisorClass (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (ρ : Φ.Ray) : Φ.SectorCohomology hsim γ :=
  if hmem : ρ ∈ Φ.starLinkRays (γ.minCone hsim) then
    Φ.sectorLinkDivisor hsim γ ⟨ρ, hmem⟩
  else if hcone : ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then
    (let τ := γ.minCone hsim;
     let h := Φ.exists_dualCharacter_of_mem_coneRayFinset (hsim τ.1 τ.2) hcone;
     -(h.choose : ℂ)⁻¹ • ∑ ν : Φ.sectorLinkRays hsim γ,
       (h.choose_spec.choose (Φ.rayGenerator ν.1) : ℂ) • Φ.sectorLinkDivisor hsim γ ν)
  else
    0

/-- On `Star(σ(γ))(1) \ σ(γ)(1)`, `orbifoldDivisorClass` coincides with `sectorLinkDivisor`. -/
@[simp]
theorem orbifoldDivisorClass_of_mem_starLinkRays (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) (ρ : Φ.sectorLinkRays hsim γ) :
    Φ.orbifoldDivisorClass hsim γ ρ.1 = Φ.sectorLinkDivisor hsim γ ρ := by
  simp [orbifoldDivisorClass]

/-- Outside `Star(σ(γ))(1)`, `orbifoldDivisorClass` vanishes. -/
@[simp]
theorem orbifoldDivisorClass_of_notMem_starRays (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) {ρ : Φ.Ray}
    (hρ : ρ ∉ Φ.starRays (γ.minCone hsim)) :
    Φ.orbifoldDivisorClass hsim γ ρ = 0 := by
  have hlink : ρ ∉ Φ.starLinkRays (γ.minCone hsim) := fun h ↦
    hρ ((Φ.mem_starLinkRays _ _).1 h).1
  have hcone : ρ ∉ Φ.coneRayFinset (γ.minCone hsim) := fun h ↦
    hρ (Φ.coneRayFinset_subset_starRays _ h)
  simp [orbifoldDivisorClass, hlink, hcone]

/-- **Linear relations in `H_γ`**: for every character `μ : N →+ ℤ`,
`∑_{ρ : Φ.Ray} μ(v_ρ) • D_ρ = 0` in `H_γ`. -/
theorem orbifoldDivisorLinearRel (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (μ : N →+ ℤ) :
    let _ := Fintype.ofFinite Φ.Ray
    ∑ ρ : Φ.Ray, (μ (Φ.rayGenerator ρ) : ℂ) • Φ.orbifoldDivisorClass hsim γ ρ = 0 := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  let τ := γ.minCone hsim
  let ex : ∀ ν ∈ Φ.coneRayFinset τ, _ := fun ν hν ↦
    Φ.exists_dualCharacter_of_mem_coneRayFinset (hsim τ.1 τ.2) hν
  let kν : ∀ ν ∈ Φ.coneRayFinset τ, ℕ := fun ν hν ↦ (ex ν hν).choose
  let μν : ∀ ν ∈ Φ.coneRayFinset τ, N →+ ℤ := fun ν hν ↦ (ex ν hν).choose_spec.choose
  let K : ℕ := ∏ ν : Φ.coneRayFinset τ, kν ν.1 ν.2
  have hK_pos : 0 < K := Finset.prod_pos fun ν _ ↦ (ex ν.1 ν.2).choose_spec.choose_spec.1
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK_pos.ne'
  let q : ∀ ν : Φ.coneRayFinset τ, ℕ := fun ν ↦ ∏ υ ∈ Finset.univ.erase ν, kν υ.1 υ.2
  have hqk : ∀ ν : Φ.coneRayFinset τ, q ν * kν ν.1 ν.2 = K := fun ν ↦
    Finset.prod_erase_mul Finset.univ (fun υ : Φ.coneRayFinset τ ↦ kν υ.1 υ.2) (Finset.mem_univ ν)
  let μ' : N →+ ℤ := (K : ℤ) • μ -
    ∑ ν : Φ.coneRayFinset τ, (μ (Φ.rayGenerator ν.1) * (q ν : ℤ)) • μν ν.1 ν.2
  have hμ'_apply : ∀ n : N, μ' n = (K : ℤ) * μ n -
      ∑ ν : Φ.coneRayFinset τ, μ (Φ.rayGenerator ν.1) * (q ν : ℤ) * (μν ν.1 ν.2) n := fun n ↦ by
    simp only [μ', AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, zsmul_eq_mul]
    congr 1
    rw [show (∑ ν : Φ.coneRayFinset τ, (μ (Φ.rayGenerator ν.1) * (q ν : ℤ)) • μν ν.1 ν.2) n =
      (AddMonoidHom.eval n)
        (∑ ν : Φ.coneRayFinset τ, (μ (Φ.rayGenerator ν.1) * (q ν : ℤ)) • μν ν.1 ν.2) from rfl,
      map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp
  have hμ'_vanish : ∀ ρ ∈ Φ.coneRayFinset τ, μ' (Φ.rayGenerator ρ) = 0 := by
    intro ρ hρ
    rw [hμ'_apply]
    rw [Finset.sum_eq_single ⟨ρ, hρ⟩]
    · have hval := (ex ρ hρ).choose_spec.choose_spec.2.1
      change (K : ℤ) * μ (Φ.rayGenerator ρ) -
        μ (Φ.rayGenerator ρ) * (q ⟨ρ, hρ⟩ : ℤ) * (μν ρ hρ) (Φ.rayGenerator ρ) = 0
      rw [show (μν ρ hρ) (Φ.rayGenerator ρ) = (kν ρ hρ : ℤ) from hval]
      have hqk' : (q ⟨ρ, hρ⟩ : ℤ) * (kν ρ hρ : ℤ) = (K : ℤ) := by exact_mod_cast hqk ⟨ρ, hρ⟩
      calc (K : ℤ) * μ (Φ.rayGenerator ρ) -
            μ (Φ.rayGenerator ρ) * (q ⟨ρ, hρ⟩ : ℤ) * (kν ρ hρ : ℤ)
          = (K : ℤ) * μ (Φ.rayGenerator ρ) -
              μ (Φ.rayGenerator ρ) * ((q ⟨ρ, hρ⟩ : ℤ) * (kν ρ hρ : ℤ)) := by ring
        _ = 0 := by rw [hqk']; ring
    · intro υ _ hne
      have hne' : ρ ≠ υ.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      have h0 := (ex υ.1 υ.2).choose_spec.choose_spec.2.2 ρ hρ hne'
      change μ (Φ.rayGenerator υ.1) * (q υ : ℤ) * (μν υ.1 υ.2) (Φ.rayGenerator ρ) = 0
      rw [show (μν υ.1 υ.2) (Φ.rayGenerator ρ) = 0 from h0, mul_zero]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have hlink_rel := Φ.sum_sectorLinkDivisor_eq_zero hsim γ hμ'_vanish
  have hpart : (∑ ρ : Φ.Ray, (μ (Φ.rayGenerator ρ) : ℂ) • Φ.orbifoldDivisorClass hsim γ ρ) =
      (∑ ρ ∈ Φ.starLinkRays τ, (μ (Φ.rayGenerator ρ) : ℂ) • Φ.orbifoldDivisorClass hsim γ ρ) +
      (∑ ρ ∈ Φ.coneRayFinset τ, (μ (Φ.rayGenerator ρ) : ℂ) • Φ.orbifoldDivisorClass hsim γ ρ) := by
    have hdisj : Disjoint (Φ.starLinkRays τ) (Φ.coneRayFinset τ) :=
      Finset.disjoint_left.2 fun ρ h1 h2 ↦ ((Φ.mem_starLinkRays τ ρ).1 h1).2 h2
    have hunion : Φ.starLinkRays τ ∪ Φ.coneRayFinset τ = Φ.starRays τ := by
      ext ρ; simp only [Finset.mem_union, mem_starLinkRays]
      exact ⟨fun h ↦ h.elim And.left (fun hr ↦ Φ.coneRayFinset_subset_starRays τ hr),
        fun h ↦ by by_cases hc : ρ ∈ Φ.coneRayFinset τ <;> [exact Or.inr hc; exact Or.inl ⟨h, hc⟩]⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Φ.starRays τ)) fun ρ _ hρ ↦ by
      rw [Φ.orbifoldDivisorClass_of_notMem_starRays hsim γ hρ, smul_zero],
      ← hunion, Finset.sum_union hdisj]
  apply smul_right_injective (Φ.SectorCohomology hsim γ) hK_ne
  dsimp only
  rw [smul_zero, hpart, smul_add]
  have h1 : (K : ℂ) • ∑ ρ ∈ Φ.starLinkRays τ,
      (μ (Φ.rayGenerator ρ) : ℂ) • Φ.orbifoldDivisorClass hsim γ ρ =
      ∑ ρ : Φ.sectorLinkRays hsim γ,
        ((K : ℂ) * (μ (Φ.rayGenerator ρ.1) : ℂ)) • Φ.sectorLinkDivisor hsim γ ρ := by
    rw [Finset.smul_sum, ← Finset.sum_coe_sort (Φ.starLinkRays τ)]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim γ ρ, smul_smul]
  have h2 : (K : ℂ) • ∑ ρ ∈ Φ.coneRayFinset τ,
      (μ (Φ.rayGenerator ρ) : ℂ) • Φ.orbifoldDivisorClass hsim γ ρ =
      -∑ ρ : Φ.sectorLinkRays hsim γ,
        (∑ ν : Φ.coneRayFinset τ, (μ (Φ.rayGenerator ν.1) : ℂ) * (q ν : ℂ) *
          ((μν ν.1 ν.2) (Φ.rayGenerator ρ.1) : ℂ)) • Φ.sectorLinkDivisor hsim γ ρ := by
    rw [Finset.smul_sum, ← Finset.sum_coe_sort (Φ.coneRayFinset τ)]
    have hterm : ∀ ν : Φ.coneRayFinset τ,
        (K : ℂ) • ((μ (Φ.rayGenerator ν.1) : ℂ) • Φ.orbifoldDivisorClass hsim γ ν.1) =
          -(∑ ρ : Φ.sectorLinkRays hsim γ, ((μ (Φ.rayGenerator ν.1) : ℂ) * (q ν : ℂ) *
            ((μν ν.1 ν.2) (Φ.rayGenerator ρ.1) : ℂ)) • Φ.sectorLinkDivisor hsim γ ρ) := by
      intro ν
      have hnot_link : ν.1 ∉ Φ.starLinkRays τ := fun h ↦ ((Φ.mem_starLinkRays τ ν.1).1 h).2 ν.2
      have hcone_val : Φ.orbifoldDivisorClass hsim γ ν.1 =
          -((kν ν.1 ν.2 : ℂ)⁻¹ • ∑ ρ : Φ.sectorLinkRays hsim γ,
            ((μν ν.1 ν.2) (Φ.rayGenerator ρ.1) : ℂ) • Φ.sectorLinkDivisor hsim γ ρ) := by
        simp [orbifoldDivisorClass, kν, μν, neg_smul]
      rw [hcone_val, smul_neg, smul_neg, neg_inj, smul_smul, smul_smul, Finset.smul_sum]
      have hk_ne : (kν ν.1 ν.2 : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (ex ν.1 ν.2).choose_spec.choose_spec.1.ne'
      have hK_div : (K : ℂ) * (kν ν.1 ν.2 : ℂ)⁻¹ = (q ν : ℂ) := by
        have hqkC : (q ν : ℂ) * (kν ν.1 ν.2 : ℂ) = (K : ℂ) := by exact_mod_cast hqk ν
        rw [← hqkC, mul_assoc, mul_inv_cancel₀ hk_ne, mul_one]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [smul_smul]
      congr 1
      calc (K : ℂ) * (μ (Φ.rayGenerator ν.1) : ℂ) * (kν ν.1 ν.2 : ℂ)⁻¹ *
              ((μν ν.1 ν.2) (Φ.rayGenerator ρ.1) : ℂ)
          = (μ (Φ.rayGenerator ν.1) : ℂ) * ((K : ℂ) * (kν ν.1 ν.2 : ℂ)⁻¹) *
              ((μν ν.1 ν.2) (Φ.rayGenerator ρ.1) : ℂ) := by ring
        _ = (μ (Φ.rayGenerator ν.1) : ℂ) * (q ν : ℂ) *
              ((μν ν.1 ν.2) (Φ.rayGenerator ρ.1) : ℂ) := by rw [hK_div]
    simp_rw [hterm, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← Finset.sum_smul]
  rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  convert hlink_rel using 2 with ρ _
  rw [← sub_smul, hμ'_apply]
  congr 1
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]

/-- **Uniqueness of `orbifoldDivisorClass`**: any assignment `D : Φ.Ray → A` into a `ℂ`-module
matching `orbifoldDivisorClass` outside `σ(γ)` and satisfying all character linear relations is
uniquely determined on `σ(γ)` as well. -/
theorem orbifoldDivisorClass_unique (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) {A : Type*} [AddCommGroup A] [Module ℂ A] (D₁ D₂ : Φ.Ray → A)
    (hlink : ∀ ρ ∈ Φ.starLinkRays (γ.minCone hsim), D₁ ρ = D₂ ρ)
    (hout : ∀ ρ, ρ ∉ Φ.starRays (γ.minCone hsim) → D₁ ρ = D₂ ρ)
    (hlin₁ : ∀ μ : N →+ ℤ,
      let _ := Fintype.ofFinite Φ.Ray
      ∑ ρ : Φ.Ray, (μ (Φ.rayGenerator ρ) : ℂ) • D₁ ρ = 0)
    (hlin₂ : ∀ μ : N →+ ℤ,
      let _ := Fintype.ofFinite Φ.Ray
      ∑ ρ : Φ.Ray, (μ (Φ.rayGenerator ρ) : ℂ) • D₂ ρ = 0) : D₁ = D₂ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  let τ := γ.minCone hsim
  funext ρ
  by_cases hmem : ρ ∈ Φ.starLinkRays τ
  · exact hlink ρ hmem
  · by_cases hcone : ρ ∈ Φ.coneRayFinset τ
    · obtain ⟨k, μ, hk_pos, hμρ, hμ0⟩ :=
        Φ.exists_dualCharacter_of_mem_coneRayFinset (hsim τ.1 τ.2) hcone
      have hdiff : ∑ ν : Φ.Ray, (μ (Φ.rayGenerator ν) : ℂ) • (D₁ ν - D₂ ν) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hlin₁ μ, hlin₂ μ, sub_self]
      have hsingle : (k : ℂ) • (D₁ ρ - D₂ ρ) = 0 := by
        rw [← hdiff, Finset.sum_eq_single ρ]
        · simp [hμρ]
        · intro ν _ hne
          by_cases hνc : ν ∈ Φ.coneRayFinset τ
          · simp [hμ0 ν hνc hne]
          · by_cases hνs : ν ∈ Φ.starRays τ
            · have hνl : ν ∈ Φ.starLinkRays τ := (Φ.mem_starLinkRays τ ν).2 ⟨hνs, hνc⟩
              simp [hlink ν hνl]
            · simp [hout ν hνs]
        · intro habs; exact (habs (Finset.mem_univ ρ)).elim
      exact sub_eq_zero.1 ((smul_eq_zero.1 hsingle).resolve_left (Nat.cast_ne_zero.2 hk_pos.ne'))
    · exact hout ρ fun hs ↦ hmem ((Φ.mem_starLinkRays τ ρ).2 ⟨hs, hcone⟩)

/-- **Full Stanley–Reisner vanishing**: for any finset `J : Finset Φ.Ray` not contained in any cone
of `Star(σ(γ))` (in particular, not contained in any cone of `Φ`), `∏ ρ ∈ J, D_ρ = 0` in `H_γ`. -/
theorem prod_orbifoldDivisorClass_eq_zero_of_not_star (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) {J : Finset Φ.Ray}
    (hJ : ¬ ∃ σ ∈ Φ.starCones (γ.minCone hsim), ∀ ρ ∈ J, ρ ∈ Φ.coneRayFinset σ) :
    ∏ ρ ∈ J, Φ.orbifoldDivisorClass hsim γ ρ = 0 := by
  classical
  let τ := γ.minCone hsim
  by_cases hall : ∀ ρ ∈ J, ρ ∈ Φ.starRays τ
  · let Jlink : Finset (Φ.sectorLinkRays hsim γ) :=
      Finset.univ.filter fun ρ : Φ.sectorLinkRays hsim γ ↦ ρ.1 ∈ J
    have hJlink_not : ¬ ∃ σ ∈ Φ.starCones τ, ∀ ρ ∈ Jlink, ρ.1 ∈ Φ.coneRayFinset σ := by
      rintro ⟨σ, hσ, hsub⟩
      refine hJ ⟨σ, hσ, fun ρ hρJ ↦ ?_⟩
      by_cases hρτ : ρ ∈ Φ.coneRayFinset τ
      · exact (Φ.coneRayFinset_subset_iff).2 ((Φ.mem_starCones τ σ).1 hσ) hρτ
      · have hρl : ρ ∈ Φ.starLinkRays τ := (Φ.mem_starLinkRays τ ρ).2 ⟨hall ρ hρJ, hρτ⟩
        exact hsub ⟨ρ, hρl⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hρJ⟩)
    have hprod_link : ∏ ρ ∈ Jlink, Φ.sectorLinkDivisor hsim γ ρ = 0 :=
      Φ.prod_sectorLinkDivisor_eq_zero_of_not_star hsim γ hJlink_not
    let Jval : Finset Φ.Ray := Jlink.map ⟨Subtype.val, Subtype.val_injective⟩
    have hJval_sub : Jval ⊆ J := fun ρ hρ ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hρ
      exact (Finset.mem_filter.1 hr).2
    rw [← Finset.prod_sdiff hJval_sub]
    have hval_eq : ∏ ρ ∈ Jval, Φ.orbifoldDivisorClass hsim γ ρ = 0 := by
      rw [Finset.prod_map]
      simpa [orbifoldDivisorClass_of_mem_starLinkRays] using hprod_link
    rw [hval_eq, mul_zero]
  · push Not at hall
    obtain ⟨ρ, hρJ, hρnot⟩ := hall
    exact Finset.prod_eq_zero hρJ (Φ.orbifoldDivisorClass_of_notMem_starRays hsim γ hρnot)

/-- **Top-degree monomial vanishing**: every monomial in link divisors of total degree strictly
exceeding `dim V - |σ(γ)(1)|` vanishes in `H_γ`. -/
theorem prod_sectorLinkDivisor_pow_eq_zero_of_degree_gt (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    (m : Φ.sectorLinkRays hsim γ →₀ ℕ)
    (hdeg : Module.finrank ℝ V - (Φ.coneRayFinset (γ.minCone hsim)).card <
      m.sum fun _ e ↦ e) :
    ∏ ρ ∈ m.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ m ρ = 0 := by
  classical
  let τ := γ.minCone hsim
  let d := Module.finrank ℝ V
  suffices h : ∀ n : ℕ, ∀ m : Φ.sectorLinkRays hsim γ →₀ ℕ,
      d + 1 ≤ m.support.card + n →
      d - (Φ.coneRayFinset τ).card < m.sum (fun _ e ↦ e) →
      ∏ ρ ∈ m.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ m ρ = 0 by
    exact h (d + 1) m (Nat.le_add_left _ _) hdeg
  intro n
  induction n with
  | zero =>
    intro m hcard _
    have hnot : ¬ ∃ σ ∈ Φ.starCones τ, ∀ ρ ∈ m.support, ρ.1 ∈ Φ.coneRayFinset σ := by
      rintro ⟨σ, _, hsub⟩
      have hle1 : m.support.card ≤ (Φ.coneRayFinset σ).card := by
        simpa [Finset.card_map] using Finset.card_le_card (show
          m.support.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Φ.coneRayFinset σ from by
          intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hx; exact hsub r hr)
      have hle2 : (Φ.coneRayFinset σ).card ≤ d := Φ.card_coneRayFinset_le_finrank (hsim σ.1 σ.2)
      omega
    have hfac : ∏ ρ ∈ m.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ m ρ =
        (∏ ρ ∈ m.support, Φ.sectorLinkDivisor hsim γ ρ) *
          ∏ ρ ∈ m.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ (m ρ - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ hρ ↦ ?_
      have hpos : 1 ≤ m ρ := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hρ)
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hfac, Φ.prod_sectorLinkDivisor_eq_zero_of_not_star hsim γ hnot, zero_mul]
  | succ n ih =>
    intro m hcard hsum
    by_cases hcone : ∃ σ ∈ Φ.starCones τ, ∀ ρ ∈ m.support, ρ.1 ∈ Φ.coneRayFinset σ
    · obtain ⟨σ, hσ, hsub⟩ := hcone
      let S : Finset Φ.Ray := Φ.coneRayFinset τ ∪ m.support.map ⟨Subtype.val, Subtype.val_injective⟩
      have hS_sub : S ⊆ Φ.coneRayFinset σ := Finset.union_subset
        ((Φ.coneRayFinset_subset_iff).2 ((Φ.mem_starCones τ σ).1 hσ))
        (fun x hx ↦ by obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hx; exact hsub r hr)
      obtain ⟨σ₀, _, hσ₀_rays⟩ := exists_cone_coneRayFinset_eq_of_subset (hsim σ.1 σ.2) hS_sub
      have hdisj : Disjoint (Φ.coneRayFinset τ)
          (m.support.map ⟨Subtype.val, Subtype.val_injective⟩) :=
        Finset.disjoint_right.2 fun x hx ↦ by
          obtain ⟨r, _, rfl⟩ := Finset.mem_map.1 hx
          exact ((Φ.mem_starLinkRays τ r.1).1 r.2).2
      have hS_card : (Φ.coneRayFinset τ).card + m.support.card ≤ d := by
        have h1 : S.card = (Φ.coneRayFinset τ).card + m.support.card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
        rw [← h1, ← hσ₀_rays]
        exact Φ.card_coneRayFinset_le_finrank (hsim σ₀.1 σ₀.2)
      have hlt_sum : ∑ _ ∈ m.support, 1 < ∑ ρ ∈ m.support, m ρ := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        change m.support.card < m.sum fun _ e ↦ e
        omega
      obtain ⟨ρ₀, hρ₀, hgt1⟩ := Finset.exists_lt_of_sum_lt hlt_sum
      have hρ₀_mem : ρ₀.1 ∈ Φ.coneRayFinset σ₀ := by
        rw [hσ₀_rays]; exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨ρ₀, hρ₀, rfl⟩)
      obtain ⟨k, μ, hk_pos, hμρ₀, hμ0⟩ :=
        Φ.exists_dualCharacter_of_mem_coneRayFinset (hsim σ₀.1 σ₀.2) hρ₀_mem
      have hμ_τ : ∀ ν ∈ Φ.coneRayFinset τ, μ (Φ.rayGenerator ν) = 0 := fun ν hν ↦ by
        refine hμ0 ν (by rw [hσ₀_rays]; exact Finset.mem_union_left _ hν) ?_
        intro heq; exact ((Φ.mem_starLinkRays τ ρ₀.1).1 ρ₀.2).2 (heq ▸ hν)
      have hlin := Φ.sum_sectorLinkDivisor_eq_zero hsim γ hμ_τ
      let m' : Φ.sectorLinkRays hsim γ →₀ ℕ := m - Finsupp.single ρ₀ 1
      have hm'_ρ₀ : m' ρ₀ = m ρ₀ - 1 := by simp [m']
      have hm'_ne : ∀ ρ, ρ ≠ ρ₀ → m' ρ = m ρ := fun ρ hne ↦ by simp [m', hne]
      have hm'_supp : m'.support = m.support := by
        ext ρ
        simp only [Finsupp.mem_support_iff]
        by_cases hρ : ρ = ρ₀
        · subst hρ; rw [hm'_ρ₀]; omega
        · rw [hm'_ne ρ hρ]
      let base : Φ.SectorCohomology hsim γ :=
        ∏ ρ ∈ m.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ m' ρ
      have hmul_ρ₀ : Φ.sectorLinkDivisor hsim γ ρ₀ * base =
          ∏ ρ ∈ m.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ m ρ := by
        dsimp [base]
        rw [← Finset.mul_prod_erase _ _ hρ₀, ← Finset.mul_prod_erase _ _ hρ₀, ← mul_assoc,
          ← pow_succ', hm'_ρ₀, Nat.sub_add_cancel (by omega)]
        congr 1
        refine Finset.prod_congr rfl fun ρ hρ ↦ ?_
        rw [hm'_ne ρ (Finset.ne_of_mem_erase hρ)]
      have hzero_mul : (∑ ρ : Φ.sectorLinkRays hsim γ,
          (μ (Φ.rayGenerator ρ.1) : ℂ) • Φ.sectorLinkDivisor hsim γ ρ) * base = 0 := by
        rw [hlin, zero_mul]
      rw [Finset.sum_mul] at hzero_mul
      have hk_mul : (k : ℂ) • (∏ ρ ∈ m.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ m ρ) = 0 := by
        rw [← hzero_mul, Finset.sum_eq_single ρ₀]
        · rw [hμρ₀, Int.cast_natCast, smul_mul_assoc, hmul_ρ₀]
        · intro ν _ hne
          by_cases hνm : ν ∈ m.support
          · have hν_mem : ν.1 ∈ Φ.coneRayFinset σ₀ := by
              rw [hσ₀_rays]; exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨ν, hνm, rfl⟩)
            have hne' : ν.1 ≠ ρ₀.1 := fun heq ↦ hne (Subtype.ext heq)
            rw [hμ0 ν.1 hν_mem hne', Int.cast_zero, zero_smul, zero_mul]
          · rw [smul_mul_assoc]
            let m₂ : Φ.sectorLinkRays hsim γ →₀ ℕ := m' + Finsupp.single ν 1
            have hm₂_supp : m₂.support = insert ν m.support := by
              ext ρ; simp only [Finsupp.mem_support_iff, Finset.mem_insert, m₂, Finsupp.add_apply,
                Finsupp.single_apply]
              by_cases hρν : ρ = ν
              · subst hρν; simp
              · simp only [Ne.symm hρν, ↓reduceIte, add_zero, hρν, false_or]
                exact (Finsupp.mem_support_iff.symm.trans (by rw [hm'_supp])).trans
                  Finsupp.mem_support_iff
            have hm₂_card : d + 1 ≤ m₂.support.card + n := by
              rw [hm₂_supp, Finset.card_insert_of_notMem hνm]; omega
            have hm₂_sum : d - (Φ.coneRayFinset τ).card < m₂.sum (fun _ e ↦ e) := by
              have hmsum_eq : m₂.sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) := by
                rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                  Finsupp.sum_single_index rfl]
                have hadd : m' + Finsupp.single ρ₀ 1 = m := by
                  ext ρ; simp only [Finsupp.add_apply, Finsupp.single_apply]
                  by_cases hρ : ρ = ρ₀
                  · subst hρ; rw [hm'_ρ₀]; simp; omega
                  · simp [hm'_ne ρ hρ, Ne.symm hρ]
                conv_rhs => rw [← hadd]
                rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                  Finsupp.sum_single_index rfl]
              rw [hmsum_eq]; exact hsum
            have hprod₂ : Φ.sectorLinkDivisor hsim γ ν * base =
                ∏ ρ ∈ m₂.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ m₂ ρ := by
              rw [hm₂_supp, Finset.prod_insert hνm]
              have hν_zero : m' ν = 0 := Finsupp.notMem_support_iff.1 (by rwa [hm'_supp])
              have hpow_ν : m₂ ν = 1 := by simp [m₂, hν_zero]
              rw [hpow_ν, pow_one]
              congr 1
              refine Finset.prod_congr rfl fun ρ hρ ↦ ?_
              have hρne : ν ≠ ρ := fun heq ↦ hνm (heq ▸ hρ)
              simp [m₂, hρne]
            rw [hprod₂, ih m₂ hm₂_card hm₂_sum, smul_zero]
        · intro habs; exact (habs (Finset.mem_univ ρ₀)).elim
      exact (smul_eq_zero.1 hk_mul).resolve_left (Nat.cast_ne_zero.2 hk_pos.ne')
    · have hfac : ∏ ρ ∈ m.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ m ρ =
          (∏ ρ ∈ m.support, Φ.sectorLinkDivisor hsim γ ρ) *
            ∏ ρ ∈ m.support, (Φ.sectorLinkDivisor hsim γ ρ) ^ (m ρ - 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ρ hρ ↦ ?_
        have hpos : 1 ≤ m ρ := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hρ)
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [hfac, Φ.prod_sectorLinkDivisor_eq_zero_of_not_star hsim γ hcone, zero_mul]

/-- Every link divisor class `D_ρ` (`ρ ∈ Star(σ(γ)) \ σ(γ)`) is nilpotent in `H_γ`. -/
theorem isNilpotent_sectorLinkDivisor (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (ρ : Φ.sectorLinkRays hsim γ) :
    IsNilpotent (Φ.sectorLinkDivisor hsim γ ρ) := by
  let k : ℕ := Module.finrank ℝ V - (Φ.coneRayFinset (γ.minCone hsim)).card + 1
  refine ⟨k, ?_⟩
  have h := Φ.prod_sectorLinkDivisor_pow_eq_zero_of_degree_gt hsim γ (Finsupp.single ρ k) (by
    rw [Finsupp.sum_single_index rfl]; omega)
  have hk_ne : k ≠ 0 := by omega
  simpa [Finsupp.support_single, hk_ne] using h

/-- Every orbifold divisor class `D_ρ` (`ρ : Φ.Ray`) is nilpotent in `H_γ`. -/
theorem isNilpotent_orbifoldDivisorClass (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (ρ : Φ.Ray) :
    IsNilpotent (Φ.orbifoldDivisorClass hsim γ ρ) := by
  classical
  rw [orbifoldDivisorClass]
  split_ifs with hmem hcone
  · exact Φ.isNilpotent_sectorLinkDivisor hsim γ ⟨ρ, hmem⟩
  · have hsum_nil : IsNilpotent (∑ ν : Φ.sectorLinkRays hsim γ,
        (((Φ.exists_dualCharacter_of_mem_coneRayFinset
          (hsim (γ.minCone hsim).1 (γ.minCone hsim).2) hcone).choose_spec.choose
          (Φ.rayGenerator ν.1) : ℂ) • Φ.sectorLinkDivisor hsim γ ν)) := by
      refine isNilpotent_sum fun ν _ ↦ ?_
      exact (Φ.isNilpotent_sectorLinkDivisor hsim γ ν).smul _
    exact hsum_nil.smul _
  · exact IsNilpotent.zero

end OrbifoldDivisors

section PowerSeriesAndCompactCohomology

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Every element in the augmentation ideal (generated by `sectorLinkDivisor`) has vanishing
powers above `dim V - |σ(γ)(1)|`, giving a canonical `ℂ`-algebra evaluation of formal power
series at any nilpotent element `x` of `H_γ`. -/
noncomputable def evalPowerSeriesOrbifold (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (x : Φ.SectorCohomology hsim γ) (hx : IsNilpotent x) :
    PowerSeries ℂ →ₐ[ℂ] Φ.SectorCohomology hsim γ := by
  classical
  let Ndeg := Nat.find hx
  have hN : x ^ Ndeg = 0 := Nat.find_spec hx
  have hpow : ∀ k : ℕ, Ndeg ≤ k → x ^ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hN, zero_mul]
  refine
    { toFun := fun φ ↦ (φ.trunc Ndeg).aeval x
      map_one' := by
        cases hN0 : Ndeg with
        | zero =>
          have h1 : (1 : Φ.SectorCohomology hsim γ) = 0 := by simpa [hN0] using hN
          simp [h1]
        | succ n => simp
      map_mul' := fun φ ψ ↦ by
        have hmul_trunc :
            ((φ.trunc Ndeg : PowerSeries ℂ) * (ψ.trunc Ndeg : PowerSeries ℂ)).trunc Ndeg =
              (φ * ψ).trunc Ndeg := PowerSeries.trunc_trunc_mul_trunc φ ψ
        have heval_trunc : ∀ p : Polynomial ℂ,
            (PowerSeries.trunc Ndeg (p : PowerSeries ℂ)).aeval x = p.aeval x := fun p ↦ by
          simp only [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range,
            Polynomial.coeff_coe]
          have heval_p : p.eval₂ (algebraMap ℂ (Φ.SectorCohomology hsim γ)) x =
              ∑ m ∈ Finset.range (max (p.natDegree + 1) Ndeg),
                algebraMap ℂ (Φ.SectorCohomology hsim γ) (p.coeff m) * x ^ m :=
            Polynomial.eval₂_eq_sum_range' (R := ℂ) (S := Φ.SectorCohomology hsim γ)
              (f := algebraMap ℂ (Φ.SectorCohomology hsim γ)) (p := p)
              (n := max (p.natDegree + 1) Ndeg) (by omega) x
          rw [heval_p]
          refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m _ hm ↦ ?_
          simp only [Finset.mem_range, not_lt] at hm
          rw [hpow m hm, mul_zero]
        have heval_prod :
            (PowerSeries.trunc Ndeg
              (((φ.trunc Ndeg : PowerSeries ℂ) * (ψ.trunc Ndeg : PowerSeries ℂ)))).aeval x =
              ((φ.trunc Ndeg) * (ψ.trunc Ndeg)).aeval x := by
          simpa [Polynomial.coe_mul] using heval_trunc ((φ.trunc Ndeg) * (ψ.trunc Ndeg))
        rw [← hmul_trunc, heval_prod, map_mul]
      map_zero' := by simp
      map_add' := fun φ ψ ↦ by simp [map_add]
      commutes' := fun c ↦ by
        cases hN0 : Ndeg with
        | zero =>
          have h1 : (1 : Φ.SectorCohomology hsim γ) = 0 := by simpa [hN0] using hN
          have hc0 : algebraMap ℂ (Φ.SectorCohomology hsim γ) c = 0 := by
            rw [← mul_one (algebraMap ℂ _ c), h1, mul_zero]
          simp [hc0]
        | succ n => simp }

/-- `evalPowerSeriesOrbifold` agrees with polynomial truncation at any `n` with `x ^ n = 0`. -/
theorem evalPowerSeriesOrbifold_eq_trunc (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (x : Φ.SectorCohomology hsim γ) (hx : IsNilpotent x)
    (φ : PowerSeries ℂ) {n : ℕ} (hn : x ^ n = 0) :
    Φ.evalPowerSeriesOrbifold hsim γ x hx φ = (φ.trunc n).aeval x := by
  classical
  change (φ.trunc (Nat.find hx)).aeval x = (φ.trunc n).aeval x
  have hNn : Nat.find hx ≤ n := Nat.find_min' hx hn
  have hpow : ∀ k : ℕ, Nat.find hx ≤ k → x ^ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, Nat.find_spec hx, zero_mul]
  simp only [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono hNn) fun k _ hk ↦ ?_
  simp only [Finset.mem_range, not_lt] at hk
  rw [hpow k hk, mul_zero]

/-- `evalPowerSeriesOrbifold` sends `PowerSeries.X` to `x`. -/
@[simp]
theorem evalPowerSeriesOrbifold_X (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (x : Φ.SectorCohomology hsim γ) (hx : IsNilpotent x) :
    Φ.evalPowerSeriesOrbifold hsim γ x hx PowerSeries.X = x := by
  classical
  have h2 : x ^ (Nat.find hx + 2) = 0 := by
    rw [pow_add, Nat.find_spec hx, zero_mul]
  rw [Φ.evalPowerSeriesOrbifold_eq_trunc hsim γ x hx _ h2, PowerSeries.trunc_X, Polynomial.aeval_X]

/-- `evalPowerSeriesOrbifold` sends `PowerSeries.C c` to `algebraMap ℂ H_γ c`. -/
@[simp]
theorem evalPowerSeriesOrbifold_C (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (x : Φ.SectorCohomology hsim γ) (hx : IsNilpotent x) (c : ℂ) :
    Φ.evalPowerSeriesOrbifold hsim γ x hx (PowerSeries.C c) = algebraMap ℂ _ c :=
  AlgHom.commutes _ c

/-- Interior cones in `Star(σ(γ))` indexing the generators `F_I` of `H_γ^c`. -/
abbrev SectorInteriorCone [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) : Type _ :=
  {σ : Φ.cones // γ.minCone hsim ≤ σ ∧ Φ.IsInteriorCone σ}

/-- Free `H_γ`-module generated by `SectorInteriorCone`s `I ∈ Star(σ(γ))` with `I° ⊆ |Φ|°`. -/
noncomputable abbrev CompactSectorFreeMod [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) : Type _ :=
  Φ.SectorInteriorCone hsim γ →₀ Φ.SectorCohomology hsim γ

/-- Relation submodule in `CompactSectorFreeMod` generated by `D_ρ F_I - F_{I ∪ {ρ}}` (when
`I ∪ {ρ} ∈ Star(σ(γ))`) and `D_ρ F_I` (when `I ∪ {ρ} ∉ Star(σ(γ))`) for `ρ ∉ I(1)`. -/
noncomputable def compactSectorRelSubmodule [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) :
    Submodule (Φ.SectorCohomology hsim γ) (Φ.CompactSectorFreeMod hsim γ) :=
  Submodule.span (Φ.SectorCohomology hsim γ)
    {x : Φ.CompactSectorFreeMod hsim γ |
      ∃ (I : Φ.SectorInteriorCone hsim γ) (ρ : Φ.Ray),
        ρ ∉ Φ.coneRayFinset I.1 ∧
        ((∃ J : Φ.SectorInteriorCone hsim γ,
            Φ.coneRayFinset J.1 = insert ρ (Φ.coneRayFinset I.1) ∧
            x = Finsupp.single I (Φ.orbifoldDivisorClass hsim γ ρ) - Finsupp.single J 1) ∨
         ((¬ ∃ J : Φ.cones, J ∈ Φ.starCones (γ.minCone hsim) ∧
            Φ.coneRayFinset J = insert ρ (Φ.coneRayFinset I.1)) ∧
            x = Finsupp.single I (Φ.orbifoldDivisorClass hsim γ ρ)))}

/-- Compactly supported twisted-sector cohomology `H_γ^c` as an `H_γ`-module (and `ℂ`-vector space
via the canonical quotient module and scalar tower instances). -/
noncomputable abbrev CompactSectorCohomology [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) : Type _ :=
  Φ.CompactSectorFreeMod hsim γ ⧸ Φ.compactSectorRelSubmodule hsim γ

/-- Canonical generator `F_I ∈ H_γ^c` attached to an interior cone `I ∈ Star(σ(γ))`. -/
noncomputable def compactSectorGen [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    (I : Φ.SectorInteriorCone hsim γ) : Φ.CompactSectorCohomology hsim γ :=
  Submodule.Quotient.mk (Finsupp.single I 1)

/-- Action of `D_ρ` on `F_I` when `insert ρ I(1) = J(1)` for an interior cone `J ∈ Star(σ(γ))`. -/
theorem orbifoldDivisorClass_smul_compactSectorGen_eq [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {I J : Φ.SectorInteriorCone hsim γ} {ρ : Φ.Ray} (hρ : ρ ∉ Φ.coneRayFinset I.1)
    (hJ : Φ.coneRayFinset J.1 = insert ρ (Φ.coneRayFinset I.1)) :
    Φ.orbifoldDivisorClass hsim γ ρ • Φ.compactSectorGen hsim γ I =
      Φ.compactSectorGen hsim γ J := by
  apply sub_eq_zero.1
  change Submodule.Quotient.mk (Φ.orbifoldDivisorClass hsim γ ρ • Finsupp.single I 1 -
    Finsupp.single J 1) = (0 : Φ.CompactSectorCohomology hsim γ)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨I, ρ, hρ, Or.inl ⟨J, hJ, rfl⟩⟩

/-- Action of `D_ρ` on `F_I` vanishes when `insert ρ I(1)` is not a cone of `Star(σ(γ))`. -/
theorem orbifoldDivisorClass_smul_compactSectorGen_eq_zero [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {I : Φ.SectorInteriorCone hsim γ} {ρ : Φ.Ray} (hρ : ρ ∉ Φ.coneRayFinset I.1)
    (hnot : ¬ ∃ J : Φ.cones, J ∈ Φ.starCones (γ.minCone hsim) ∧
      Φ.coneRayFinset J = insert ρ (Φ.coneRayFinset I.1)) :
    Φ.orbifoldDivisorClass hsim γ ρ • Φ.compactSectorGen hsim γ I = 0 := by
  change Submodule.Quotient.mk (Φ.orbifoldDivisorClass hsim γ ρ • Finsupp.single I 1) =
    (0 : Φ.CompactSectorCohomology hsim γ)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨I, ρ, hρ, Or.inr ⟨hnot, rfl⟩⟩

/-- Lift an `H_γ`-linear map out of `H_γ^c` given values `f I` satisfying the `F_I` relations. -/
noncomputable def liftCompactSectorCohomology [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {M : Type*} [AddCommGroup M] [Module (Φ.SectorCohomology hsim γ) M]
    (f : Φ.SectorInteriorCone hsim γ → M)
    (hins : ∀ (I J : Φ.SectorInteriorCone hsim γ) (ρ : Φ.Ray),
      ρ ∉ Φ.coneRayFinset I.1 → Φ.coneRayFinset J.1 = insert ρ (Φ.coneRayFinset I.1) →
      Φ.orbifoldDivisorClass hsim γ ρ • f I = f J)
    (hzero : ∀ (I : Φ.SectorInteriorCone hsim γ) (ρ : Φ.Ray),
      ρ ∉ Φ.coneRayFinset I.1 →
      (¬ ∃ J : Φ.cones, J ∈ Φ.starCones (γ.minCone hsim) ∧
        Φ.coneRayFinset J = insert ρ (Φ.coneRayFinset I.1)) →
      Φ.orbifoldDivisorClass hsim γ ρ • f I = 0) :
    Φ.CompactSectorCohomology hsim γ →ₗ[Φ.SectorCohomology hsim γ] M :=
  (Φ.compactSectorRelSubmodule hsim γ).liftQ
    (Finsupp.linearCombination (Φ.SectorCohomology hsim γ) f) <| by
    rw [compactSectorRelSubmodule, Submodule.span_le]
    rintro _ ⟨I, ρ, hρ, ⟨J, hJ, rfl⟩ | ⟨hnot, rfl⟩⟩
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub,
        Finsupp.linearCombination_single, one_smul, sub_eq_zero]
      exact hins I J ρ hρ hJ
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single]
      exact hzero I ρ hρ hnot

/-- Action of `liftCompactSectorCohomology` on `compactSectorGen`. -/
@[simp]
theorem liftCompactSectorCohomology_compactSectorGen [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {M : Type*} [AddCommGroup M] [Module (Φ.SectorCohomology hsim γ) M]
    (f : Φ.SectorInteriorCone hsim γ → M) (hins) (hzero)
    (I : Φ.SectorInteriorCone hsim γ) :
    Φ.liftCompactSectorCohomology hsim γ f hins hzero (Φ.compactSectorGen hsim γ I) = f I := by
  change (Φ.compactSectorRelSubmodule hsim γ).liftQ _ _ (Submodule.Quotient.mk _) = f I
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- Orbifold cohomology `H_orb^*(ℙ_Φ) = ⨁_{γ ∈ Box(Φ)} H_γ`. -/
noncomputable abbrev OrbifoldCohomology (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    Type _ :=
  DirectSum Φ.BoxSector fun γ ↦ Φ.SectorCohomology hsim γ

/-- Compactly supported orbifold cohomology `H_{orb,c}^*(ℙ_Φ) = ⨁_{γ ∈ Box(Φ)} H_γ^c`. -/
noncomputable abbrev CompactOrbifoldCohomology [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) : Type _ :=
  DirectSum Φ.BoxSector fun γ ↦ Φ.CompactSectorCohomology hsim γ

/-- Componentwise involution `H_γ →ₐ[ℂ] H_{γ^∨}` mapping `D_ρ ↦ -D_ρ`. -/
noncomputable def sectorInvolution (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) :
    Φ.SectorCohomology hsim γ →ₐ[ℂ] Φ.SectorCohomology hsim (γ.dual hsim) :=
  Φ.liftSectorCohomology hsim γ
    (fun ρ ↦ -Φ.sectorLinkDivisor hsim (γ.dual hsim)
      ⟨ρ.1, by rw [γ.minCone_dual hsim]; exact ρ.2⟩)
    (fun J hJ ↦ by
      let emb : Φ.sectorLinkRays hsim γ ↪ Φ.sectorLinkRays hsim (γ.dual hsim) :=
        ⟨fun ρ ↦ ⟨ρ.1, by rw [γ.minCone_dual hsim]; exact ρ.2⟩,
          fun a b h ↦ Subtype.ext (congrArg (Subtype.val (p := fun ρ ↦
            ρ ∈ Φ.starLinkRays ((γ.dual hsim).minCone hsim))) h)⟩
      have hJ' : ¬ ∃ σ ∈ Φ.starCones ((γ.dual hsim).minCone hsim),
          ∀ ρ ∈ J.map emb, ρ.1 ∈ Φ.coneRayFinset σ := by
        rintro ⟨σ, hσ, hsub⟩
        have hσ' : σ ∈ Φ.starCones (γ.minCone hsim) := by rwa [← γ.minCone_dual hsim]
        exact hJ ⟨σ, hσ', fun ρ hρ ↦ hsub (emb ρ) (Finset.mem_map.2 ⟨ρ, hρ, rfl⟩)⟩
      have hprod : ∏ ρ ∈ J.map emb, (-Φ.sectorLinkDivisor hsim (γ.dual hsim) ρ) =
          (-1) ^ (J.map emb).card * ∏ ρ ∈ J.map emb, Φ.sectorLinkDivisor hsim (γ.dual hsim) ρ :=
        Finset.prod_neg (s := J.map emb) (f := fun ρ ↦ Φ.sectorLinkDivisor hsim (γ.dual hsim) ρ)
      have h0 := Φ.prod_sectorLinkDivisor_eq_zero_of_not_star hsim (γ.dual hsim) hJ'
      rw [h0, mul_zero, Finset.prod_map] at hprod
      exact hprod)
    (fun μ hμ ↦ by
      have hμ' : ∀ ν ∈ Φ.coneRayFinset ((γ.dual hsim).minCone hsim),
          μ (Φ.rayGenerator ν) = 0 := by
        rw [γ.minCone_dual hsim]; exact hμ
      have hrel := Φ.sum_sectorLinkDivisor_eq_zero hsim (γ.dual hsim) hμ'
      let he : Φ.sectorLinkRays hsim γ ≃ Φ.sectorLinkRays hsim (γ.dual hsim) :=
        Equiv.subtypeEquivRight (fun ρ ↦ by rw [γ.minCone_dual hsim])
      have hsum : ∑ ρ : Φ.sectorLinkRays hsim γ,
          (μ (Φ.rayGenerator ρ.1) : ℂ) • (-Φ.sectorLinkDivisor hsim (γ.dual hsim) (he ρ)) =
          -∑ ρ' : Φ.sectorLinkRays hsim (γ.dual hsim),
            (μ (Φ.rayGenerator ρ'.1) : ℂ) • Φ.sectorLinkDivisor hsim (γ.dual hsim) ρ' := by
        simp_rw [smul_neg, Finset.sum_neg_distrib]
        congr 1
        exact he.sum_comp (fun ρ' ↦
          (μ (Φ.rayGenerator ρ'.1) : ℂ) • Φ.sectorLinkDivisor hsim (γ.dual hsim) ρ')
      change ∑ ρ : Φ.sectorLinkRays hsim γ, (μ (Φ.rayGenerator ρ.1) : ℂ) •
          (-Φ.sectorLinkDivisor hsim (γ.dual hsim) (he ρ)) = 0
      rw [hsum, hrel, neg_zero])

/-- `sectorInvolution` sends `sectorLinkDivisor` to `-sectorLinkDivisor` on `γ^∨`. -/
@[simp]
theorem sectorInvolution_sectorLinkDivisor (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (ρ : Φ.sectorLinkRays hsim γ) :
    Φ.sectorInvolution hsim γ (Φ.sectorLinkDivisor hsim γ ρ) =
      -Φ.sectorLinkDivisor hsim (γ.dual hsim)
        ⟨ρ.1, by rw [γ.minCone_dual hsim]; exact ρ.2⟩ :=
  Φ.liftSectorCohomology_sectorLinkDivisor hsim γ _ _ _ ρ

/-- `sectorInvolution` sends `orbifoldDivisorClass γ ρ` to `-orbifoldDivisorClass γ^∨ ρ`. -/
@[simp]
theorem sectorInvolution_orbifoldDivisorClass (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (ρ : Φ.Ray) :
    Φ.sectorInvolution hsim γ (Φ.orbifoldDivisorClass hsim γ ρ) =
      -Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ := by
  by_cases hmem : ρ ∈ Φ.starLinkRays (γ.minCone hsim)
  · have hmem' : ρ ∈ Φ.starLinkRays ((γ.dual hsim).minCone hsim) := by
      rw [γ.minCone_dual hsim]; exact hmem
    rw [Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim γ ⟨ρ, hmem⟩,
      Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim (γ.dual hsim) ⟨ρ, hmem'⟩]
    exact Φ.sectorInvolution_sectorLinkDivisor hsim γ ⟨ρ, hmem⟩
  · by_cases hcone : ρ ∈ Φ.coneRayFinset (γ.minCone hsim)
    · let τ := γ.minCone hsim
      let h := Φ.exists_dualCharacter_of_mem_coneRayFinset (hsim τ.1 τ.2) hcone
      have hrel_dual := Φ.orbifoldDivisorLinearRel hsim (γ.dual hsim) h.choose_spec.choose
      have hcone' : ρ ∈ Φ.coneRayFinset ((γ.dual hsim).minCone hsim) := by
        rw [γ.minCone_dual hsim]; exact hcone
      have hk_ne : (h.choose : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.choose_spec.choose_spec.1.ne'
      have heq_γ : Φ.orbifoldDivisorClass hsim γ ρ = (-(h.choose : ℂ)⁻¹) •
          ∑ ν : Φ.sectorLinkRays hsim γ,
            (h.choose_spec.choose (Φ.rayGenerator ν.1) : ℂ) • Φ.sectorLinkDivisor hsim γ ν := by
        change (if h1 : ρ ∈ Φ.starLinkRays τ then Φ.sectorLinkDivisor hsim γ ⟨ρ, h1⟩
          else if h2 : ρ ∈ Φ.coneRayFinset τ then
            -(h.choose : ℂ)⁻¹ • ∑ ν : Φ.sectorLinkRays hsim γ,
              (h.choose_spec.choose (Φ.rayGenerator ν.1) : ℂ) • Φ.sectorLinkDivisor hsim γ ν
          else 0) = _
        rw [dite_eq_right hmem, dite_eq_left hcone]
      have h_dual_rel : (h.choose : ℂ) • Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ +
          ∑ ν : Φ.sectorLinkRays hsim γ, (h.choose_spec.choose (Φ.rayGenerator ν.1) : ℂ) •
            Φ.sectorLinkDivisor hsim (γ.dual hsim)
              ⟨ν.1, by rw [γ.minCone_dual hsim]; exact ν.2⟩ = 0 := by
        classical
        let _ := Fintype.ofFinite Φ.Ray
        have hsum_split : ∑ ν : Φ.Ray,
            (h.choose_spec.choose (Φ.rayGenerator ν) : ℂ) •
              Φ.orbifoldDivisorClass hsim (γ.dual hsim) ν =
            (h.choose : ℂ) • Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ +
            ∑ ν : Φ.sectorLinkRays hsim γ, (h.choose_spec.choose (Φ.rayGenerator ν.1) : ℂ) •
              Φ.sectorLinkDivisor hsim (γ.dual hsim)
                ⟨ν.1, by rw [γ.minCone_dual hsim]; exact ν.2⟩ := by
          have hsub_star : ∑ ν : Φ.Ray,
              (h.choose_spec.choose (Φ.rayGenerator ν) : ℂ) •
                Φ.orbifoldDivisorClass hsim (γ.dual hsim) ν =
              ∑ ν ∈ Φ.starRays ((γ.dual hsim).minCone hsim),
                (h.choose_spec.choose (Φ.rayGenerator ν) : ℂ) •
                  Φ.orbifoldDivisorClass hsim (γ.dual hsim) ν :=
            (Finset.sum_subset (Finset.subset_univ _) fun ν _ hν ↦ by
              rw [Φ.orbifoldDivisorClass_of_notMem_starRays hsim _ hν, smul_zero]).symm
          have hdisj : Disjoint (Φ.starLinkRays ((γ.dual hsim).minCone hsim))
              (Φ.coneRayFinset ((γ.dual hsim).minCone hsim)) :=
            Finset.disjoint_left.2 fun ν h1 h2 ↦ ((Φ.mem_starLinkRays _ ν).1 h1).2 h2
          have hunion : Φ.starLinkRays ((γ.dual hsim).minCone hsim) ∪
              Φ.coneRayFinset ((γ.dual hsim).minCone hsim) =
              Φ.starRays ((γ.dual hsim).minCone hsim) := by
            ext ν; simp only [Finset.mem_union, mem_starLinkRays]
            exact ⟨fun h1 ↦ h1.elim And.left (fun hr ↦ Φ.coneRayFinset_subset_starRays _ hr),
              fun h1 ↦ by
                by_cases hc : ν ∈ Φ.coneRayFinset ((γ.dual hsim).minCone hsim)
                · exact Or.inr hc
                · exact Or.inl ⟨h1, hc⟩⟩
          rw [hsub_star, ← hunion, Finset.sum_union hdisj, add_comm]
          congr 1
          · rw [Finset.sum_eq_single ρ]
            · rw [h.choose_spec.choose_spec.2.1]; simp
            · intro ν hν hne
              have hν0 : ν ∈ Φ.coneRayFinset τ := by
                change ν ∈ Φ.coneRayFinset (γ.minCone hsim)
                rw [← γ.minCone_dual hsim]; exact hν
              rw [h.choose_spec.choose_spec.2.2 ν hν0 hne, Int.cast_zero, zero_smul]
            · intro habs; exact (habs hcone').elim
          · let he : Φ.sectorLinkRays hsim γ ≃ Φ.sectorLinkRays hsim (γ.dual hsim) :=
              Equiv.subtypeEquivRight (fun ν ↦ by rw [γ.minCone_dual hsim])
            rw [← Finset.sum_coe_sort (Φ.starLinkRays ((γ.dual hsim).minCone hsim)),
              ← he.sum_comp]
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim (γ.dual hsim)]
            rfl
        rwa [← hsum_split]
      have h_dual_eq : Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ = (-(h.choose : ℂ)⁻¹) •
          ∑ ν : Φ.sectorLinkRays hsim γ, (h.choose_spec.choose (Φ.rayGenerator ν.1) : ℂ) •
            Φ.sectorLinkDivisor hsim (γ.dual hsim)
              ⟨ν.1, by rw [γ.minCone_dual hsim]; exact ν.2⟩ := by
        apply smul_right_injective (Φ.SectorCohomology hsim (γ.dual hsim)) hk_ne
        dsimp only
        rw [smul_smul, mul_neg, mul_inv_cancel₀ hk_ne, neg_one_smul]
        exact eq_neg_of_add_eq_zero_left h_dual_rel
      rw [heq_γ, map_smul, map_sum, h_dual_eq, ← smul_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [map_smul, Φ.sectorInvolution_sectorLinkDivisor, smul_neg]
    · have hnot : ρ ∉ Φ.starRays (γ.minCone hsim) := fun hs ↦ by
        by_cases hc : ρ ∈ Φ.coneRayFinset (γ.minCone hsim)
        · exact hcone hc
        · exact hmem ((Φ.mem_starLinkRays _ _).2 ⟨hs, hc⟩)
      have hnot' : ρ ∉ Φ.starRays ((γ.dual hsim).minCone hsim) := by
        rw [γ.minCone_dual hsim]; exact hnot
      rw [Φ.orbifoldDivisorClass_of_notMem_starRays hsim γ hnot, map_zero,
        Φ.orbifoldDivisorClass_of_notMem_starRays hsim (γ.dual hsim) hnot', neg_zero]

/-- Orbifold involution `*` on `OrbifoldCohomology` mapping the `γ`-summand to the `γ^∨`-summand. -/
noncomputable def orbifoldInvolution (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    Φ.OrbifoldCohomology hsim →ₗ[ℂ] Φ.OrbifoldCohomology hsim := by
  classical
  exact DirectSum.toModule ℂ Φ.BoxSector _ fun γ ↦
    (DirectSum.lof ℂ Φ.BoxSector _ (γ.dual hsim)).comp (Φ.sectorInvolution hsim γ).toLinearMap

end PowerSeriesAndCompactCohomology

section CharacteristicClassesAndPairing

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Rescaled complex Gamma series `Γ(a + X / (2πi))` as a formal power series in `PowerSeries ℂ`. -/
noncomputable def gammaShiftSeries (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹) (Complex.gammaPowerSeries a)

/-- Definitional unfolding of `gammaShiftSeries`. -/
theorem gammaShiftSeries_def (a : ℂ) :
    gammaShiftSeries a =
      PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹) (Complex.gammaPowerSeries a) := (rfl)

/-- The twisted-sector Gamma class `\hat{Γ}_γ ∈ H_γ` (`Definition 2.6` of `[BHanDuality]`). -/
noncomputable def orbifoldGammaClass (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : Φ.SectorCohomology hsim γ :=
  let _ := Fintype.ofFinite Φ.Ray
  ∏ ρ : Φ.Ray,
    if ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then
      Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
        (gammaShiftSeries ((γ.coord hsim ρ : ℚ) : ℂ))
    else if ρ ∈ Φ.starLinkRays (γ.minCone hsim) then
      Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
        (gammaShiftSeries 1)
    else 1

/-- Definitional unfolding of `orbifoldGammaClass`. -/
theorem orbifoldGammaClass_def (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) :
    Φ.orbifoldGammaClass hsim γ =
      let _ := Fintype.ofFinite Φ.Ray
      ∏ ρ : Φ.Ray,
        if ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then
          Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
            (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
            (gammaShiftSeries ((γ.coord hsim ρ : ℚ) : ℂ))
        else if ρ ∈ Φ.starLinkRays (γ.minCone hsim) then
          Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
            (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
            (gammaShiftSeries 1)
        else 1 := (rfl)

/-- Formal Todd series for an untwisted ray `X / (1 - e^{-X}) = bernoulli'PowerSeries ℂ`. -/
noncomputable def untwistedToddSeries : PowerSeries ℂ :=
  bernoulli'PowerSeries ℂ

/-- Definitional unfolding of `untwistedToddSeries`. -/
theorem untwistedToddSeries_def : untwistedToddSeries = bernoulli'PowerSeries ℂ := (rfl)

/-- Formal twisted Todd factor `(1 - e^{-2πi c} e^{-X})⁻¹` for `c ∈ (0, 1)`. -/
noncomputable def twistedToddSeries {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : PowerSeries ℂ :=
  ((Complex.isUnit_one_sub_exp_twist (γ := 1 - c)
    (sub_pos.mpr hc1) (sub_lt_self 1 hc0)).unit⁻¹ : (PowerSeries ℂ)ˣ)

/-- Definitional unfolding of `twistedToddSeries`. -/
theorem twistedToddSeries_def {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    twistedToddSeries hc0 hc1 =
      ((Complex.isUnit_one_sub_exp_twist (γ := 1 - c)
        (sub_pos.mpr hc1) (sub_lt_self 1 hc0)).unit⁻¹ : (PowerSeries ℂ)ˣ) := (rfl)

private theorem one_sub_exp_twist_mul_twistedToddSeries {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (1 - PowerSeries.C (Complex.exp (2 * ↑Real.pi * Complex.I * ((1 - c : ℝ) : ℂ))) *
      PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) *
      twistedToddSeries hc0 hc1 = 1 := by
  let hu := Complex.isUnit_one_sub_exp_twist (γ := 1 - c) (sub_pos.mpr hc1) (sub_lt_self 1 hc0)
  have h1 : 1 - PowerSeries.C (Complex.exp (2 * ↑Real.pi * Complex.I * ((1 - c : ℝ) : ℂ))) *
      PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) = (hu.unit : PowerSeries ℂ) :=
    hu.unit_spec.symm
  have h2 : twistedToddSeries hc0 hc1 = ((hu.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := rfl
  rw [h2]
  conv_lhs => lhs; rw [h1]
  exact Units.mul_inv hu.unit

/-- Twisted-sector Todd class `\mathrm{Td}(γ) ∈ H_γ` (`Proposition 2.12` / `[BHW]` Lemma 4.20). -/
noncomputable def orbifoldToddClass (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : Φ.SectorCohomology hsim γ :=
  let _ := Fintype.ofFinite Φ.Ray
  ∏ ρ : Φ.Ray,
    if hcone : ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then
      have hc0 : (0 : ℝ) < (γ.coord hsim ρ : ℝ) :=
        Rat.cast_pos.2 (γ.coord_mem_Ioo_of_mem hsim hcone).1
      have hc1 : (γ.coord hsim ρ : ℝ) < 1 :=
        (Rat.cast_lt.2 (γ.coord_mem_Ioo_of_mem hsim hcone).2).trans_eq Rat.cast_one
      Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
        (twistedToddSeries hc0 hc1)
    else if ρ ∈ Φ.starLinkRays (γ.minCone hsim) then
      Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
        untwistedToddSeries
    else 1

/-- Definitional unfolding of `orbifoldToddClass`. -/
theorem orbifoldToddClass_def (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) :
    Φ.orbifoldToddClass hsim γ =
      let _ := Fintype.ofFinite Φ.Ray
      ∏ ρ : Φ.Ray,
        if hcone : ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then
          have hc0 : (0 : ℝ) < (γ.coord hsim ρ : ℝ) :=
            Rat.cast_pos.2 (γ.coord_mem_Ioo_of_mem hsim hcone).1
          have hc1 : (γ.coord hsim ρ : ℝ) < 1 :=
            (Rat.cast_lt.2 (γ.coord_mem_Ioo_of_mem hsim hcone).2).trans_eq Rat.cast_one
          Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
            (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
            (twistedToddSeries hc0 hc1)
        else if ρ ∈ Φ.starLinkRays (γ.minCone hsim) then
          Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
            (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
            untwistedToddSeries
        else 1 := (rfl)

private theorem evalPowerSeriesOrbifold_sectorInvolution (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) (ρ : Φ.Ray) (φ : PowerSeries ℂ) :
    Φ.sectorInvolution hsim γ
      (Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ) φ) =
      Φ.evalPowerSeriesOrbifold hsim (γ.dual hsim) (Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim (γ.dual hsim) ρ)
        (PowerSeries.rescale (-1 : ℂ) φ) := by
  classical
  let x := Φ.orbifoldDivisorClass hsim γ ρ
  let hx := Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ
  let y := Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ
  let hy := Φ.isNilpotent_orbifoldDivisorClass hsim (γ.dual hsim) ρ
  let n := max (Nat.find hx) (Nat.find hy) + 1
  have hxn : x ^ n = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left _ _) (Nat.le_succ _))
    have hn : n = Nat.find hx + m := hm
    rw [hn, pow_add, Nat.find_spec hx, zero_mul]
  have hyn : y ^ n = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_right _ _) (Nat.le_succ _))
    have hn : n = Nat.find hy + m := hm
    rw [hn, pow_add, Nat.find_spec hy, zero_mul]
  rw [Φ.evalPowerSeriesOrbifold_eq_trunc hsim γ x hx φ hxn,
    Φ.evalPowerSeriesOrbifold_eq_trunc hsim (γ.dual hsim) y hy _ hyn]
  simp only [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, map_sum, map_mul,
    AlgHom.commutes, map_pow, PowerSeries.coeff_rescale]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Φ.sectorInvolution_orbifoldDivisorClass]
  have hny : (-Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ) ^ k =
      (-1 : Φ.SectorCohomology hsim (γ.dual hsim)) ^ k * y ^ k := neg_pow y k
  have hneg1 : algebraMap ℂ (Φ.SectorCohomology hsim (γ.dual hsim)) (-1 : ℂ) = -1 := by simp
  rw [hny, ← hneg1, ← map_pow, ← mul_assoc, ← map_mul, mul_comm (PowerSeries.coeff k φ), map_mul]

/-- **Gamma–Todd reflection on orbifold cohomology**:
`(\hat{Γ}_γ)^* * \hat{Γ}_{γ^∨}` equals `Td(γ^∨)` multiplied by the explicit sector exponential
unit `∏_{ρ ∈ σ(γ)} (2πi exp(-πi γ^∨_ρ)) * exp(-(1/2) ∑_{ρ ∈ Star(σ(γ))} D_ρ)` in `H_{γ^∨}`. -/
theorem orbifoldGammaClass_star_mul (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) :
    let _ := Fintype.ofFinite Φ.Ray
    Φ.sectorInvolution hsim γ (Φ.orbifoldGammaClass hsim γ) *
      Φ.orbifoldGammaClass hsim (γ.dual hsim) =
      Φ.orbifoldToddClass hsim (γ.dual hsim) *
        ∏ ρ : Φ.Ray,
          if ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then
            algebraMap ℂ (Φ.SectorCohomology hsim (γ.dual hsim))
              (2 * ↑Real.pi * Complex.I *
                Complex.exp (-(↑Real.pi * Complex.I * (((γ.dual hsim).coord hsim ρ : ℚ) : ℂ)))) *
              Φ.evalPowerSeriesOrbifold hsim (γ.dual hsim)
                (Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ)
                (Φ.isNilpotent_orbifoldDivisorClass hsim (γ.dual hsim) ρ)
                (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ))
          else if ρ ∈ Φ.starLinkRays (γ.minCone hsim) then
            Φ.evalPowerSeriesOrbifold hsim (γ.dual hsim)
              (Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ)
              (Φ.isNilpotent_orbifoldDivisorClass hsim (γ.dual hsim) ρ)
              (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ))
          else 1 := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  simp only [orbifoldGammaClass, orbifoldToddClass, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ρ _ ↦ ?_
  by_cases hcone : ρ ∈ Φ.coneRayFinset (γ.minCone hsim)
  · have hcone' : ρ ∈ Φ.coneRayFinset ((γ.dual hsim).minCone hsim) := by
      rw [γ.minCone_dual hsim]; exact hcone
    simp only [hcone, hcone', ↓reduceIte, ↓reduceDIte]
    rw [evalPowerSeriesOrbifold_sectorInvolution]
    set ev := Φ.evalPowerSeriesOrbifold hsim (γ.dual hsim)
      (Φ.orbifoldDivisorClass hsim (γ.dual hsim) ρ)
      (Φ.isNilpotent_orbifoldDivisorClass hsim (γ.dual hsim) ρ)
    set g := (γ.dual hsim).coord hsim ρ
    set c₀ := γ.coord hsim ρ
    have hc₀0 : (0 : ℝ) < (c₀ : ℝ) :=
      Rat.cast_pos.2 (γ.coord_mem_Ioo_of_mem hsim hcone).1
    have hc₀1 : (c₀ : ℝ) < 1 :=
      (Rat.cast_lt.2 (γ.coord_mem_Ioo_of_mem hsim hcone).2).trans_eq Rat.cast_one
    have hg0 : (0 : ℝ) < (g : ℝ) :=
      Rat.cast_pos.2 ((γ.dual hsim).coord_mem_Ioo_of_mem hsim hcone').1
    have hg1 : (g : ℝ) < 1 :=
      (Rat.cast_lt.2 ((γ.dual hsim).coord_mem_Ioo_of_mem hsim hcone').2).trans_eq Rat.cast_one
    have hcoord_eq : (g : ℝ) = 1 - (c₀ : ℝ) := by
      have hc₀_ne : γ.coord hsim ρ ≠ 0 := (γ.coord_mem_Ioo_of_mem hsim hcone).1.ne'
      have hdd : (γ.dual hsim).coord hsim ρ = 1 - γ.coord hsim ρ := by
        simpa [hc₀_ne] using γ.coord_dual hsim ρ
      exact_mod_cast hdd
    have hrefl := Complex.gammaPowerSeries_reflection hc₀0 hc₀1
    have hrescale : PowerSeries.rescale (-1 : ℂ) (gammaShiftSeries ((c₀ : ℚ) : ℂ)) =
        PowerSeries.rescale (-((2 * ↑Real.pi * Complex.I)⁻¹))
          (Complex.gammaPowerSeries ((c₀ : ℝ) : ℂ)) := by
      rw [gammaShiftSeries, PowerSeries.rescale_rescale,
        show (2 * ↑Real.pi * Complex.I)⁻¹ * (-1 : ℂ) = -((2 * ↑Real.pi * Complex.I)⁻¹) by ring,
        show ((c₀ : ℚ) : ℂ) = ((c₀ : ℝ) : ℂ) by simp]
    have hinv_twist :
        (1 - PowerSeries.C (Complex.exp (2 * ↑Real.pi * Complex.I * ((c₀ : ℝ) : ℂ))) *
          PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) *
          twistedToddSeries hg0 hg1 = 1 := by
      have hc₀_eq : ((c₀ : ℝ) : ℂ) = (((1 - (g : ℝ) : ℝ) : ℂ)) := by
        exact_mod_cast (by linarith : (c₀ : ℝ) = 1 - (g : ℝ))
      rw [hc₀_eq]
      exact one_sub_exp_twist_mul_twistedToddSeries hg0 hg1
    have hpow_eq :
        PowerSeries.rescale (-((2 * ↑Real.pi * Complex.I)⁻¹))
            (Complex.gammaPowerSeries ((c₀ : ℝ) : ℂ)) *
          PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹)
            (Complex.gammaPowerSeries ((1 - (c₀ : ℝ) : ℝ) : ℂ)) =
          twistedToddSeries hg0 hg1 *
            (PowerSeries.C (-2 * ↑Real.pi * Complex.I *
                Complex.exp (↑Real.pi * Complex.I * ((c₀ : ℝ) : ℂ))) *
              PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ)) := by
      calc PowerSeries.rescale (-((2 * ↑Real.pi * Complex.I)⁻¹))
              (Complex.gammaPowerSeries ((c₀ : ℝ) : ℂ)) *
            PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹)
              (Complex.gammaPowerSeries ((1 - (c₀ : ℝ) : ℝ) : ℂ))
          = (PowerSeries.rescale (-((2 * ↑Real.pi * Complex.I)⁻¹))
                (Complex.gammaPowerSeries ((c₀ : ℝ) : ℂ)) *
              PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹)
                (Complex.gammaPowerSeries ((1 - (c₀ : ℝ) : ℝ) : ℂ))) * 1 := (mul_one _).symm
        _ = (PowerSeries.rescale (-((2 * ↑Real.pi * Complex.I)⁻¹))
                (Complex.gammaPowerSeries ((c₀ : ℝ) : ℂ)) *
              PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹)
                (Complex.gammaPowerSeries ((1 - (c₀ : ℝ) : ℝ) : ℂ))) *
              ((1 - PowerSeries.C (Complex.exp (2 * ↑Real.pi * Complex.I * ((c₀ : ℝ) : ℂ))) *
                  PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) *
                twistedToddSeries hg0 hg1) := by rw [hinv_twist]
        _ = (PowerSeries.rescale (-((2 * ↑Real.pi * Complex.I)⁻¹))
                (Complex.gammaPowerSeries ((c₀ : ℝ) : ℂ)) *
              PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹)
                (Complex.gammaPowerSeries ((1 - (c₀ : ℝ) : ℝ) : ℂ)) *
              (1 - PowerSeries.C (Complex.exp (2 * ↑Real.pi * Complex.I * ((c₀ : ℝ) : ℂ))) *
                PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))) *
              twistedToddSeries hg0 hg1 := (mul_assoc _ _ _).symm
        _ = (PowerSeries.C (-2 * ↑Real.pi * Complex.I *
                Complex.exp (↑Real.pi * Complex.I * ((c₀ : ℝ) : ℂ))) *
              PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ)) *
              twistedToddSeries hg0 hg1 := by rw [hrefl]
        _ = twistedToddSeries hg0 hg1 *
              (PowerSeries.C (-2 * ↑Real.pi * Complex.I *
                Complex.exp (↑Real.pi * Complex.I * ((c₀ : ℝ) : ℂ))) *
              PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ)) := mul_comm _ _
    have hexp_dual :
        -2 * ↑Real.pi * Complex.I *
          Complex.exp (↑Real.pi * Complex.I * ((c₀ : ℝ) : ℂ)) =
          2 * ↑Real.pi * Complex.I *
            Complex.exp (-(↑Real.pi * Complex.I * (((g : ℚ) : ℂ)))) := by
      have hc_arg : ((c₀ : ℝ) : ℂ) = 1 - ((g : ℚ) : ℂ) := by
        have : (c₀ : ℝ) = 1 - (g : ℝ) := by linarith
        exact_mod_cast this
      rw [hc_arg, mul_sub, mul_one, Complex.exp_sub, Complex.exp_pi_mul_I]
      have hdiv : (-1 : ℂ) / Complex.exp (↑Real.pi * Complex.I * (((g : ℚ) : ℂ))) =
          -Complex.exp (-(↑Real.pi * Complex.I * (((g : ℚ) : ℂ)))) := by
        rw [Complex.exp_neg]; ring
      rw [hdiv]; ring
    have hgamma_arg : gammaShiftSeries ((g : ℚ) : ℂ) =
        PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹)
          (Complex.gammaPowerSeries ((1 - (c₀ : ℝ) : ℝ) : ℂ)) := by
      rw [gammaShiftSeries]; congr 2; exact_mod_cast hcoord_eq
    have hC_eq : ev (PowerSeries.C (-2 * ↑Real.pi * Complex.I *
        Complex.exp (↑Real.pi * Complex.I * ((c₀ : ℝ) : ℂ)))) =
        algebraMap ℂ (Φ.SectorCohomology hsim (γ.dual hsim))
          (2 * ↑Real.pi * Complex.I *
            Complex.exp (-(↑Real.pi * Complex.I * (((g : ℚ) : ℂ))))) := by
      change ev (algebraMap ℂ (PowerSeries ℂ) _) = _
      rw [AlgHom.commutes, hexp_dual]
    rw [hrescale, hgamma_arg, ← map_mul, hpow_eq, map_mul, map_mul, hC_eq]
  · by_cases hlink : ρ ∈ Φ.starLinkRays (γ.minCone hsim)
    · have hcone' : ρ ∉ Φ.coneRayFinset ((γ.dual hsim).minCone hsim) := by
        rw [γ.minCone_dual hsim]; exact hcone
      have hlink' : ρ ∈ Φ.starLinkRays ((γ.dual hsim).minCone hsim) := by
        rw [γ.minCone_dual hsim]; exact hlink
      simp only [hcone, hcone', hlink, hlink', ↓reduceIte, ↓reduceDIte]
      rw [evalPowerSeriesOrbifold_sectorInvolution]
      have hrescale : PowerSeries.rescale (-1 : ℂ) (gammaShiftSeries 1) =
          PowerSeries.rescale (-((2 * ↑Real.pi * Complex.I)⁻¹)) (Complex.gammaPowerSeries 1) := by
        rw [gammaShiftSeries, PowerSeries.rescale_rescale, mul_neg_one]
      rw [hrescale, gammaShiftSeries, untwistedToddSeries, ← map_mul,
        Complex.gammaPowerSeries_one_mul_eq_todd, map_mul, mul_comm]
    · have hcone' : ρ ∉ Φ.coneRayFinset ((γ.dual hsim).minCone hsim) := by
        rw [γ.minCone_dual hsim]; exact hcone
      have hlink' : ρ ∉ Φ.starLinkRays ((γ.dual hsim).minCone hsim) := by
        rw [γ.minCone_dual hsim]; exact hlink
      simp only [hcone, hcone', hlink, hlink', ↓reduceIte, ↓reduceDIte, map_one, mul_one]

end CharacteristicClassesAndPairing

end TauCeti.Toric.Fan
