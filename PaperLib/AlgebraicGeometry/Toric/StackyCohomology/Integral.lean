module

public import PaperLib.AlgebraicGeometry.Toric.StackyCohomology.BrionLocalization
public import PaperLib.AlgebraicGeometry.Toric.StackyCohomology.Characteristic

import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Compact-Support Orbifold Integration and Cohomological Euler Pairing

For a finite simplicial fan `Φ` in an integral lattice `i : N →+ V`, this module constructs the
compact-support twisted-sector integration functional `∫_γ : H_γ^c →ₗ[ℂ] ℂ` via equivariant Brion
localization (`BrionLocalization`), proves its characterizing top-degree volume formula,
uniqueness, and involution compatibility, and defines the cohomological Euler characteristic pairing
`orbifoldEulerPairing : OrbifoldCohomology →ₗ[ℂ] CompactOrbifoldCohomology →ₗ[ℂ] ℂ`.

## Main declarations

- `TauCeti.Toric.Fan.orbifoldIntegral`: the `ℂ`-linear functional `∫_γ : H_γ^c →ₗ[ℂ] ℂ`.
- `TauCeti.Toric.Fan.orbifoldIntegral_compactSectorGen`: `∫_γ F_I = Vol_{I/σ(γ)}⁻¹` in top
  degree `|I(1)| = finrank ℝ V` and `0` in lower degree.
- `TauCeti.Toric.Fan.orbifoldIntegral_eval_eq_zero_of_degree_lt`: vanishing of `∫_γ (p • F_I)`
  for homogeneous polynomials `p` of degree `< dim V - |I(1)|`.
- `TauCeti.Toric.Fan.orbifoldIntegral_unique`: uniqueness of `∫_γ` from its values on `F_I`.
- `TauCeti.Toric.Fan.orbifoldIntegral_sectorInvolution`:
  `∫_{γ^∨} a^* • F_I = (-1)^(dim V - |I(1)|) ∫_γ a • F_I`.
- `TauCeti.Toric.Fan.orbifoldEulerPairing`, `TauCeti.Toric.Fan.orbifoldEulerPairing_apply`,
  `TauCeti.Toric.Fan.orbifoldEulerPairing_one`: the orbifold Euler pairing `χ(a, b)` and its
  specialization at `a = 1`.
-/

public section

namespace TauCeti.Toric.Fan

section CompactSupportIntegration

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem dualConeCoord_ne_zero_of_mem (Φ : Fan i) {ω : Φ.cones}
    (hω : ω.1.IsSimplicial) (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V)
    {ρ : Φ.Ray} (hρ : ρ ∈ Φ.coneRayFinset ω) :
    Φ.dualConeCoord hω hfull ρ ≠ 0 := by
  intro h0
  have h1 := LinearMap.congr_fun h0 (i (Φ.rayGenerator ρ))
  simp [Φ.dualConeCoord_apply_rayGenerator hω hfull hρ] at h1

private noncomputable def genericBrionVector (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) : V :=
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  let ι := Σ ω : Φ.cones,
    {p : PLift ((Φ.coneRayFinset ω).card = Module.finrank ℝ V) × Φ.Ray //
      p.2 ∈ Φ.coneRayFinset ω}
  have _ : Finite ι := by
    have _ : ∀ ω : Φ.cones, Finite
        {p : PLift ((Φ.coneRayFinset ω).card = Module.finrank ℝ V) × Φ.Ray //
          p.2 ∈ Φ.coneRayFinset ω} := fun ω ↦
      @Finite.of_injective _ (Φ.coneRayFinset ω) inferInstance
        (fun x ↦ ⟨x.1.2, x.2⟩) (fun x y h ↦ by
          rcases x with ⟨⟨⟨h1⟩, r1⟩, hr1⟩
          rcases y with ⟨⟨⟨h2⟩, r2⟩, hr2⟩
          obtain rfl : r1 = r2 := congrArg Subtype.val h
          rfl)
    exact inferInstance
  (exists_forall_ne_zero_of_ne_zero (V := V)
    (fun (p : ι) ↦ Φ.dualConeCoord (hsim p.1.1 p.1.2) p.2.1.1.down p.2.1.2)
    (fun (p : ι) ↦
      Φ.dualConeCoord_ne_zero_of_mem (hsim p.1.1 p.1.2) p.2.1.1.down p.2.2)).choose

private theorem genericBrionVector_spec (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    ∀ (ω : Φ.cones) (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) (ρ : Φ.Ray),
      ρ ∈ Φ.coneRayFinset ω →
      Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ (Φ.genericBrionVector hsim) ≠ 0 := by
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  let ι := Σ ω : Φ.cones,
    {p : PLift ((Φ.coneRayFinset ω).card = Module.finrank ℝ V) × Φ.Ray //
      p.2 ∈ Φ.coneRayFinset ω}
  have _ : Finite ι := by
    have _ : ∀ ω : Φ.cones, Finite
        {p : PLift ((Φ.coneRayFinset ω).card = Module.finrank ℝ V) × Φ.Ray //
          p.2 ∈ Φ.coneRayFinset ω} := fun ω ↦
      @Finite.of_injective _ (Φ.coneRayFinset ω) inferInstance
        (fun x ↦ ⟨x.1.2, x.2⟩) (fun x y h ↦ by
          rcases x with ⟨⟨⟨h1⟩, r1⟩, hr1⟩
          rcases y with ⟨⟨⟨h2⟩, r2⟩, hr2⟩
          obtain rfl : r1 = r2 := congrArg Subtype.val h
          rfl)
    exact inferInstance
  have hspec := (exists_forall_ne_zero_of_ne_zero (V := V)
    (fun (p : ι) ↦ Φ.dualConeCoord (hsim p.1.1 p.1.2) p.2.1.1.down p.2.1.2)
    (fun (p : ι) ↦
      Φ.dualConeCoord_ne_zero_of_mem (hsim p.1.1 p.1.2) p.2.1.1.down p.2.2)).choose_spec
  intro ω hfull ρ hρ
  exact hspec ⟨ω, ⟨⟨⟨hfull⟩, ρ⟩, hρ⟩⟩

private noncomputable def brionSectorPolyEval [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    (I : Φ.SectorInteriorCone hsim γ) (P : Φ.SectorPoly hsim γ) : ℂ :=
  Φ.brionHomEval hsim γ I.1 (Φ.genericBrionVector hsim)
    (P.homogeneousComponent (Module.finrank ℝ V - (Φ.coneRayFinset I.1).card))

private theorem brionHomEval_add (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.cones) (ξ : V) (P Q : Φ.SectorPoly hsim γ) :
    Φ.brionHomEval hsim γ I ξ (P + Q) =
      Φ.brionHomEval hsim γ I ξ P + Φ.brionHomEval hsim γ I ξ Q := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  simp only [Φ.brionHomEval_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs with hfull
  · simp only [map_add]; ring
  · simp

private theorem brionHomEval_smul (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.cones) (ξ : V) (c : ℂ) (P : Φ.SectorPoly hsim γ) :
    Φ.brionHomEval hsim γ I ξ (c • P) = c * Φ.brionHomEval hsim γ I ξ P := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  simp only [Φ.brionHomEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs with hfull
  · simp only [map_smul, smul_eq_mul]; ring
  · simp

private theorem brionSectorPolyEval_add [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    (I : Φ.SectorInteriorCone hsim γ) (P Q : Φ.SectorPoly hsim γ) :
    brionSectorPolyEval Φ hsim γ I (P + Q) =
      brionSectorPolyEval Φ hsim γ I P + brionSectorPolyEval Φ hsim γ I Q := by
  simp only [brionSectorPolyEval, map_add, brionHomEval_add]

private theorem brionSectorPolyEval_smul [TopologicalSpace V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    (I : Φ.SectorInteriorCone hsim γ) (c : ℂ) (P : Φ.SectorPoly hsim γ) :
    brionSectorPolyEval Φ hsim γ I (c • P) = c * brionSectorPolyEval Φ hsim γ I P := by
  simp only [brionSectorPolyEval, map_smul, brionHomEval_smul]

private theorem homogeneousComponent_mul_of_isHomogeneous {σ : Type*} (k r : ℕ)
    (hk : k ≤ r) {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous k) (Q : MvPolynomial σ ℂ) :
    (P * Q).homogeneousComponent r = P * Q.homogeneousComponent (r - k) := by
  let j₀ := r - k
  have hQ : Q = ∑ j ∈ Finset.range (max (Q.totalDegree + 1) (j₀ + 1)),
      Q.homogeneousComponent j := by
    have h1 := (MvPolynomial.sum_homogeneousComponent Q).symm
    refine h1.trans (Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj ↦ ?_)
    simp only [Finset.mem_range, not_lt] at hj
    exact MvPolynomial.homogeneousComponent_eq_zero j Q hj
  conv_lhs => rw [hQ, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single j₀]
  · have hm_hom : (P * Q.homogeneousComponent j₀).IsHomogeneous r := by
      rw [← Nat.add_sub_of_le hk]
      exact hP.mul (MvPolynomial.homogeneousComponent_isHomogeneous j₀ Q)
    exact MvPolynomial.homogeneousComponent_eq_self hm_hom
  · intro j _ hj_ne
    have hj_hom : (P * Q.homogeneousComponent j).IsHomogeneous (k + j) :=
      hP.mul (MvPolynomial.homogeneousComponent_isHomogeneous j Q)
    rw [MvPolynomial.homogeneousComponent_of_mem hj_hom]
    have hne : r ≠ k + j := by omega
    simp [hne]
  · intro habs; exfalso; exact habs (Finset.mem_range.2 (by omega))

private theorem homogeneousComponent_mul_of_gt {σ : Type*} {k r : ℕ} (hk : r < k)
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous k) (Q : MvPolynomial σ ℂ) :
    (P * Q).homogeneousComponent r = 0 := by
  have hQ : Q = ∑ j ∈ Finset.range (Q.totalDegree + 1), Q.homogeneousComponent j :=
    (MvPolynomial.sum_homogeneousComponent Q).symm
  rw [hQ, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj_hom : (P * Q.homogeneousComponent j).IsHomogeneous (k + j) :=
    hP.mul (MvPolynomial.homogeneousComponent_isHomogeneous j Q)
  rw [MvPolynomial.homogeneousComponent_of_mem hj_hom]
  have hne : r ≠ k + j := by omega
  simp [hne]

private theorem brionSectorPolyEval_eq_zero_of_mem_ideal [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    (I : Φ.SectorInteriorCone hsim γ) {P : Φ.SectorPoly hsim γ}
    (hP : P ∈ Φ.sectorCohomologyIdeal hsim γ) :
    brionSectorPolyEval Φ hsim γ I P = 0 := by
  classical
  let ξ := Φ.genericBrionVector hsim
  let rI := Module.finrank ℝ V - (Φ.coneRayFinset I.1).card
  let linFun : Φ.SectorPoly hsim γ →ₗ[ℂ] ℂ :=
    { toFun := brionSectorPolyEval Φ hsim γ I
      map_add' := brionSectorPolyEval_add Φ hsim γ I
      map_smul' := fun c Q ↦ by
        change brionSectorPolyEval Φ hsim γ I (c • Q) = c • brionSectorPolyEval Φ hsim γ I Q
        rw [brionSectorPolyEval_smul, smul_eq_mul] }
  have hsr_mul : ∀ (J : Finset (Φ.sectorLinkRays hsim γ))
      (_hJ : ¬ ∃ σ ∈ Φ.starCones (γ.minCone hsim), ∀ ρ ∈ J, ρ.1 ∈ Φ.coneRayFinset σ)
      (Q : Φ.SectorPoly hsim γ),
      linFun (Q * ∏ ρ ∈ J, MvPolynomial.X ρ) = 0 := by
    intro J hJ Q
    change brionSectorPolyEval Φ hsim γ I (Q * ∏ ρ ∈ J, MvPolynomial.X ρ) = 0
    have hprod_hom :
        (∏ ρ ∈ J, (MvPolynomial.X ρ : Φ.SectorPoly hsim γ)).IsHomogeneous J.card := by
      simpa using MvPolynomial.IsHomogeneous.prod J
        (fun ρ ↦ (MvPolynomial.X ρ : Φ.SectorPoly hsim γ)) (fun _ ↦ 1)
        (fun _ _ ↦ MvPolynomial.isHomogeneous_X ℂ _)
    rw [mul_comm Q]
    by_cases hJle : J.card ≤ rI
    · rw [brionSectorPolyEval, homogeneousComponent_mul_of_isHomogeneous J.card rI hJle hprod_hom,
        Φ.brionHomEval_def]
      dsimp only
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have hωm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hω |>.2
      rw [dite_eq_left hωm.2]
      have hω_star : ω ∈ Φ.starCones (γ.minCone hsim) :=
        (Φ.mem_starCones _ _).2 (le_trans I.2.1 hωm.1)
      have hex_not : ∃ ρ ∈ J, ρ.1 ∉ Φ.coneRayFinset ω := by
        by_contra hall; push Not at hall
        exact hJ ⟨ω, hω_star, hall⟩
      obtain ⟨ρ₀, hρ₀J, hρ₀_not⟩ := hex_not
      have hcoord0 : Φ.dualConeCoord (hsim ω.1 ω.2) hωm.2 ρ₀.1 ξ = 0 := by
        rw [Φ.dualConeCoord_def, dite_eq_right hρ₀_not]; rfl
      have hprod0 : (MvPolynomial.aeval fun ρ : Φ.sectorLinkRays hsim γ ↦
          (Φ.dualConeCoord (hsim ω.1 ω.2) hωm.2 ρ.1 ξ : ℂ))
          (∏ ρ ∈ J, (MvPolynomial.X ρ : Φ.SectorPoly hsim γ)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero hρ₀J (by simp [hcoord0])
      rw [map_mul, hprod0, zero_mul, zero_div, mul_zero]
    · rw [brionSectorPolyEval, homogeneousComponent_mul_of_gt (lt_of_not_ge hJle) hprod_hom,
        Φ.brionHomEval_def]
      dsimp only
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have hωm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hω |>.2
      rw [dite_eq_left hωm.2, map_zero, zero_div, mul_zero]
  have hlin_mul : ∀ (μ : N →+ ℤ)
      (hμ : ∀ ν ∈ Φ.coneRayFinset (γ.minCone hsim), μ (Φ.rayGenerator ν) = 0)
      (Q : Φ.SectorPoly hsim γ),
      linFun (Q * ∑ ρ : Φ.sectorLinkRays hsim γ,
        (μ (Φ.rayGenerator ρ.1) : ℂ) • MvPolynomial.X ρ) = 0 := by
    intro μ hμ Q
    change brionSectorPolyEval Φ hsim γ I
      (Q * ∑ ρ : Φ.sectorLinkRays hsim γ, (μ (Φ.rayGenerator ρ.1) : ℂ) • MvPolynomial.X ρ) = 0
    let L : Φ.SectorPoly hsim γ := ∑ ρ : Φ.sectorLinkRays hsim γ,
      (μ (Φ.rayGenerator ρ.1) : ℂ) • MvPolynomial.X ρ
    have hL_hom : L.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun ρ _ ↦ by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isHomogeneous_X ℂ ρ).C_mul _
    by_cases h1le : 1 ≤ rI
    · rw [mul_comm Q L, brionSectorPolyEval,
        homogeneousComponent_mul_of_isHomogeneous 1 rI h1le hL_hom]
      have hL_eval : ∀ (ω : Φ.cones) (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V),
          I.1 ≤ ω →
          (MvPolynomial.aeval fun ρ : Φ.sectorLinkRays hsim γ ↦
            (Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) L =
          (Φ.lattice.realCharacter μ ξ : ℂ) := by
        intro ω hfull hIω
        let _ := Fintype.ofFinite Φ.Ray
        have hsum_char := Φ.sum_character_mul_dualConeCoord (hsim ω.1 ω.2) hfull μ ξ
        dsimp only at hsum_char
        have hsub_star : ∑ ρ : Φ.Ray, (μ (Φ.rayGenerator ρ) : ℝ) *
              Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ ξ =
            ∑ ρ ∈ Φ.starLinkRays (γ.minCone hsim), (μ (Φ.rayGenerator ρ) : ℝ) *
              Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ ξ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦ ?_
          by_cases hcone : ρ ∈ Φ.coneRayFinset (γ.minCone hsim)
          · simp [hμ ρ hcone]
          · have hnot_ω : ρ ∉ Φ.coneRayFinset ω := fun hρω ↦ hρ <| by
              rw [Φ.mem_starLinkRays]
              exact ⟨(Φ.mem_starRays _ _).2 ⟨ω, le_trans I.2.1 hIω,
                (Φ.mem_coneRayFinset _ _).1 hρω⟩, hcone⟩
            simp [Φ.dualConeCoord_of_notMem _ _ hnot_ω]
        have hL_real : ((MvPolynomial.aeval fun ρ : Φ.sectorLinkRays hsim γ ↦
            (Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) L) =
            ((∑ ρ : Φ.sectorLinkRays hsim γ, (μ (Φ.rayGenerator ρ.1) : ℝ) *
              Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ.1 ξ : ℝ) : ℂ) := by
          simp only [L, map_sum, map_smul, MvPolynomial.aeval_X, smul_eq_mul,
            Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
        have hsum_coe : (∑ ρ : Φ.sectorLinkRays hsim γ, (μ (Φ.rayGenerator ρ.1) : ℝ) *
              Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ.1 ξ) =
            ∑ ρ ∈ Φ.starLinkRays (γ.minCone hsim), (μ (Φ.rayGenerator ρ) : ℝ) *
              Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ ξ :=
          Finset.sum_coe_sort (Φ.starLinkRays (γ.minCone hsim))
            (fun ρ ↦ (μ (Φ.rayGenerator ρ) : ℝ) * Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ ξ)
        rw [hL_real, hsum_coe, ← hsub_star, hsum_char]
      have hfactor : Φ.brionHomEval hsim γ I.1 ξ (L * Q.homogeneousComponent (rI - 1)) =
          (Φ.lattice.realCharacter μ ξ : ℂ) *
            Φ.brionHomEval hsim γ I.1 ξ (Q.homogeneousComponent (rI - 1)) := by
        rw [Φ.brionHomEval_def, Φ.brionHomEval_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hωm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hω |>.2
        dsimp only
        rw [dite_eq_left hωm.2, dite_eq_left hωm.2, map_mul, hL_eval ω hωm.2 hωm.1]
        ring
      have hhom0 : Φ.brionHomEval hsim γ I.1 ξ (Q.homogeneousComponent (rI - 1)) = 0 :=
        Φ.brionHomEval_eq_zero_of_isHomogeneous hsim γ I.2.1 I.2.2
          (MvPolynomial.homogeneousComponent_isHomogeneous (rI - 1) Q)
          (by omega) (genericBrionVector_spec Φ hsim)
      rw [hfactor, hhom0, mul_zero]
    · rw [mul_comm Q L, brionSectorPolyEval,
        homogeneousComponent_mul_of_gt (lt_of_not_ge h1le) hL_hom, Φ.brionHomEval_def]
      dsimp only
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have hωm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hω |>.2
      rw [dite_eq_left hωm.2, map_zero, zero_div, mul_zero]
  let kerIdeal : Ideal (Φ.SectorPoly hsim γ) :=
    { carrier := {f : Φ.SectorPoly hsim γ | ∀ Q : Φ.SectorPoly hsim γ, linFun (Q * f) = 0}
      zero_mem' := fun Q ↦ by simp
      add_mem' := fun {f g} hf hg Q ↦ by rw [mul_add, map_add, hf Q, hg Q, add_zero]
      smul_mem' := fun c {f} hf Q ↦ by
        change linFun (Q * (c * f)) = 0
        rw [← mul_assoc]
        exact hf (Q * c) }
  have hle : Φ.sectorCohomologyIdeal hsim γ ≤ kerIdeal := by
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨J, hJ, rfl⟩ Q; exact hsr_mul J hJ Q
    · rintro _ ⟨μ, hμ, rfl⟩ Q; exact hlin_mul μ hμ Q
  simpa [linFun] using hle hP 1

private noncomputable def brionSectorEval [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.SectorInteriorCone hsim γ) :
    Φ.SectorCohomology hsim γ →ₗ[ℂ] ℂ :=
  ((Φ.sectorCohomologyIdeal hsim γ).restrictScalars ℂ).liftQ
    { toFun := brionSectorPolyEval Φ hsim γ I
      map_add' := brionSectorPolyEval_add Φ hsim γ I
      map_smul' := fun c P ↦ by
        change brionSectorPolyEval Φ hsim γ I (c • P) = c • brionSectorPolyEval Φ hsim γ I P
        rw [brionSectorPolyEval_smul, smul_eq_mul] }
    (fun _ hp ↦ LinearMap.mem_ker.2 (brionSectorPolyEval_eq_zero_of_mem_ideal Φ hsim γ I hp))

@[simp]
private theorem brionSectorEval_toSectorCohomology [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    (I : Φ.SectorInteriorCone hsim γ) (P : Φ.SectorPoly hsim γ) :
    brionSectorEval Φ hsim γ I (Φ.toSectorCohomology hsim γ P) =
      brionSectorPolyEval Φ hsim γ I P := rfl

private theorem brionSectorEval_one_full [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.SectorInteriorCone hsim γ)
    (hfull : (Φ.coneRayFinset I.1).card = Module.finrank ℝ V) :
    brionSectorEval Φ hsim γ I 1 = (Φ.quotientConeVol (γ.minCone hsim) I.1 : ℂ)⁻¹ := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  change brionSectorPolyEval Φ hsim γ I 1 = _
  have hsub : Module.finrank ℝ V - (Φ.coneRayFinset I.1).card = 0 := by omega
  rw [brionSectorPolyEval, hsub,
    MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one _ _)]
  change Φ.brionHomEval hsim γ I.1 (Φ.genericBrionVector hsim) 1 = _
  rw [Φ.brionHomEval_def]
  dsimp only
  let pI : Φ.cones → Prop := fun ω ↦ I.1 ≤ ω ∧ (Φ.coneRayFinset ω).card = Module.finrank ℝ V
  let S_I : Finset Φ.cones := @Finset.filter Φ.cones pI (Classical.decPred pI) Finset.univ
  have hmemI : I.1 ∈ S_I :=
    (@Finset.mem_filter _ _ (Classical.decPred pI) _ _).2 ⟨Finset.mem_univ _, le_rfl, hfull⟩
  change ∑ ω ∈ S_I, _ = _
  rw [Finset.sum_eq_single I.1]
  · rw [dite_eq_left hfull, map_one, Finset.sdiff_self, Finset.prod_empty, div_one, mul_one]
  · intro ω hω hne
    have hωm := (@Finset.mem_filter _ _ (Classical.decPred pI) _ _).1 hω |>.2
    have hray_eq : Φ.coneRayFinset I.1 = Φ.coneRayFinset ω :=
      Finset.eq_of_subset_of_card_le ((Φ.coneRayFinset_subset_iff).2 hωm.1)
        (by rw [hfull, hωm.2])
    exact (hne (Φ.coneRayFinset_injective hray_eq).symm).elim
  · intro habs; exact (habs hmemI).elim

private theorem brionSectorEval_one_lt [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.SectorInteriorCone hsim γ)
    (hlt : (Φ.coneRayFinset I.1).card < Module.finrank ℝ V) :
    brionSectorEval Φ hsim γ I 1 = 0 := by
  change brionSectorPolyEval Φ hsim γ I 1 = 0
  rw [brionSectorPolyEval]
  have hhom : (1 : Φ.SectorPoly hsim γ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_one _ _
  have hcomp : (1 : Φ.SectorPoly hsim γ).homogeneousComponent
      (Module.finrank ℝ V - (Φ.coneRayFinset I.1).card) = 0 := by
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    have hne : Module.finrank ℝ V - (Φ.coneRayFinset I.1).card ≠ 0 := by omega
    simp [hne]
  rw [hcomp]
  exact Φ.brionHomEval_eq_zero_of_isHomogeneous hsim γ I.2.1 I.2.2
    (MvPolynomial.isHomogeneous_zero _ _ _) (Nat.sub_pos_of_lt hlt)
    (genericBrionVector_spec Φ hsim)

private theorem brionSectorEval_mul_orbifoldDivisorClass_eq [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {I J : Φ.SectorInteriorCone hsim γ} {ρ : Φ.Ray} (hρ : ρ ∉ Φ.coneRayFinset I.1)
    (hJ : Φ.coneRayFinset J.1 = insert ρ (Φ.coneRayFinset I.1))
    (a : Φ.SectorCohomology hsim γ) :
    brionSectorEval Φ hsim γ I (Φ.orbifoldDivisorClass hsim γ ρ * a) =
      brionSectorEval Φ hsim γ J a := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  have hI_le_J : I.1 ≤ J.1 :=
    (Φ.coneRayFinset_subset_iff).1 (by rw [hJ]; exact Finset.subset_insert _ _)
  have hρ_star : ρ ∈ Φ.starLinkRays (γ.minCone hsim) := by
    refine (Φ.mem_starLinkRays _ _).2 ⟨(Φ.mem_starRays _ _).2 ⟨J.1, J.2.1, ?_⟩, ?_⟩
    · exact (Φ.mem_coneRayFinset J.1 ρ).1 (by rw [hJ]; exact Finset.mem_insert_self _ _)
    · intro hτ; exact hρ ((Φ.coneRayFinset_subset_iff).2 I.2.1 hτ)
  let ρ' : Φ.sectorLinkRays hsim γ := ⟨ρ, hρ_star⟩
  rw [Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim γ ρ']
  refine Quotient.inductionOn' a fun P ↦ ?_
  change brionSectorEval Φ hsim γ I
      (Φ.toSectorCohomology hsim γ (MvPolynomial.X ρ' * P)) =
    brionSectorEval Φ hsim γ J (Φ.toSectorCohomology hsim γ P)
  rw [brionSectorEval_toSectorCohomology, brionSectorEval_toSectorCohomology,
    brionSectorPolyEval, brionSectorPolyEval]
  let d := Module.finrank ℝ V
  have hJ_card : (Φ.coneRayFinset J.1).card = (Φ.coneRayFinset I.1).card + 1 := by
    rw [hJ, Finset.card_insert_of_notMem hρ]
  have hJ_le_d : (Φ.coneRayFinset J.1).card ≤ d :=
    Φ.card_coneRayFinset_le_finrank (hsim J.1.1 J.1.2)
  have h1_le_rI : 1 ≤ d - (Φ.coneRayFinset I.1).card := by omega
  have hrJ_eq : d - (Φ.coneRayFinset J.1).card = (d - (Φ.coneRayFinset I.1).card) - 1 := by omega
  rw [homogeneousComponent_mul_of_isHomogeneous 1 (d - (Φ.coneRayFinset I.1).card)
    h1_le_rI (MvPolynomial.isHomogeneous_X ℂ ρ'), ← hrJ_eq,
    Φ.brionHomEval_def, Φ.brionHomEval_def]
  dsimp only
  let ξ := Φ.genericBrionVector hsim
  let pI : Φ.cones → Prop := fun ω ↦ I.1 ≤ ω ∧ (Φ.coneRayFinset ω).card = d
  let pJ : Φ.cones → Prop := fun ω ↦ J.1 ≤ ω ∧ (Φ.coneRayFinset ω).card = d
  let S_I : Finset Φ.cones := @Finset.filter Φ.cones pI (Classical.decPred pI) Finset.univ
  let S_J : Finset Φ.cones := @Finset.filter Φ.cones pJ (Classical.decPred pJ) Finset.univ
  have hsub : S_J ⊆ S_I := fun ω hω ↦ by
    have hωm := (@Finset.mem_filter _ _ (Classical.decPred pJ) _ _).1 hω |>.2
    exact (@Finset.mem_filter _ _ (Classical.decPred pI) _ _).2
      ⟨Finset.mem_univ _, le_trans hI_le_J hωm.1, hωm.2⟩
  symm
  change ∑ ω ∈ S_J, _ = ∑ ω ∈ S_I, _
  rw [← Finset.sum_subset (s₁ := S_J) (s₂ := S_I) hsub]
  · refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hωm := (@Finset.mem_filter _ _ (Classical.decPred pJ) _ _).1 hω |>.2
    rw [dite_eq_left hωm.2, dite_eq_left hωm.2, map_mul, MvPolynomial.aeval_X]
    have hρ_ω : ρ ∈ Φ.coneRayFinset ω :=
      (Φ.coneRayFinset_subset_iff).2 hωm.1 (by rw [hJ]; exact Finset.mem_insert_self _ _)
    have hcoord_ne : (Φ.dualConeCoord (hsim ω.1 ω.2) hωm.2 ρ ξ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (genericBrionVector_spec Φ hsim ω hωm.2 ρ hρ_ω)
    have h_sdiff : Φ.coneRayFinset ω \ Φ.coneRayFinset I.1 =
        insert ρ (Φ.coneRayFinset ω \ Φ.coneRayFinset J.1) := by
      ext ν; simp only [Finset.mem_sdiff, Finset.mem_insert, hJ]
      constructor
      · rintro ⟨hνω, hνI⟩
        by_cases hνρ : ν = ρ
        · exact Or.inl hνρ
        · exact Or.inr ⟨hνω, fun h ↦ h.elim hνρ hνI⟩
      · rintro (rfl | ⟨hνω, hνJ⟩)
        · exact ⟨hρ_ω, hρ⟩
        · exact ⟨hνω, fun hI ↦ hνJ (Or.inr hI)⟩
    have hρ_not_diff : ρ ∉ Φ.coneRayFinset ω \ Φ.coneRayFinset J.1 := fun h ↦
      (Finset.mem_sdiff.1 h).2 (by rw [hJ]; exact Finset.mem_insert_self _ _)
    rw [h_sdiff, Finset.prod_insert hρ_not_diff]
    have hρ'_eq : (ρ' : Φ.Ray) = ρ := rfl
    rw [hρ'_eq]
    dsimp only [d, ξ] at hcoord_ne ⊢
    exact (congrArg ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹ * ·)
      (mul_div_mul_left _ _ hcoord_ne)).symm
  · intro ω hω hωnot
    have hωm := (@Finset.mem_filter _ _ (Classical.decPred pI) _ _).1 hω |>.2
    rw [dite_eq_left hωm.2]
    have hρ_not_ω : ρ ∉ Φ.coneRayFinset ω := fun hρω ↦ hωnot <| by
      refine (@Finset.mem_filter _ _ (Classical.decPred pJ) _ _).2
        ⟨Finset.mem_univ _, ?_, hωm.2⟩
      rw [← Φ.coneRayFinset_subset_iff, hJ]
      exact Finset.insert_subset hρω ((Φ.coneRayFinset_subset_iff).2 hωm.1)
    have hcoord0 : Φ.dualConeCoord (hsim ω.1 ω.2) hωm.2 ρ ξ = 0 := by
      rw [Φ.dualConeCoord_def, dite_eq_right hρ_not_ω]; rfl
    rw [map_mul, MvPolynomial.aeval_X, show (ρ' : Φ.Ray) = ρ from rfl, hcoord0,
      Complex.ofReal_zero, zero_mul, zero_div, mul_zero]

private theorem brionSectorEval_mul_orbifoldDivisorClass_eq_zero [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {I : Φ.SectorInteriorCone hsim γ} {ρ : Φ.Ray} (hρ : ρ ∉ Φ.coneRayFinset I.1)
    (hnot : ¬ ∃ J : Φ.cones, J ∈ Φ.starCones (γ.minCone hsim) ∧
      Φ.coneRayFinset J = insert ρ (Φ.coneRayFinset I.1))
    (a : Φ.SectorCohomology hsim γ) :
    brionSectorEval Φ hsim γ I (Φ.orbifoldDivisorClass hsim γ ρ * a) = 0 := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  by_cases hstar : ρ ∈ Φ.starLinkRays (γ.minCone hsim)
  · let ρ' : Φ.sectorLinkRays hsim γ := ⟨ρ, hstar⟩
    rw [Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim γ ρ']
    refine Quotient.inductionOn' a fun P ↦ ?_
    change brionSectorEval Φ hsim γ I
        (Φ.toSectorCohomology hsim γ (MvPolynomial.X ρ' * P)) = 0
    rw [brionSectorEval_toSectorCohomology, brionSectorPolyEval]
    let d := Module.finrank ℝ V
    by_cases hfull_I : (Φ.coneRayFinset I.1).card = d
    · have hsub0 : d - (Φ.coneRayFinset I.1).card = 0 := by omega
      rw [hsub0, homogeneousComponent_mul_of_gt (by omega : 0 < 1)
        (MvPolynomial.isHomogeneous_X ℂ ρ'), Φ.brionHomEval_def]
      dsimp only
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have hωm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hω |>.2
      rw [dite_eq_left hωm.2, map_zero, zero_div, mul_zero]
    · have hlt_I : (Φ.coneRayFinset I.1).card < d :=
        lt_of_le_of_ne (Φ.card_coneRayFinset_le_finrank (hsim I.1.1 I.1.2)) hfull_I
      rw [homogeneousComponent_mul_of_isHomogeneous 1 (d - (Φ.coneRayFinset I.1).card)
        (by omega) (MvPolynomial.isHomogeneous_X ℂ ρ'), Φ.brionHomEval_def]
      dsimp only
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have hωm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hω |>.2
      rw [dite_eq_left hωm.2]
      have hρ_not_ω : ρ ∉ Φ.coneRayFinset ω := fun hρω ↦ by
        have hsub : insert ρ (Φ.coneRayFinset I.1) ⊆ Φ.coneRayFinset ω :=
          Finset.insert_subset hρω ((Φ.coneRayFinset_subset_iff).2 hωm.1)
        obtain ⟨J, hJω, hJrays⟩ := exists_cone_coneRayFinset_eq_of_subset (hsim ω.1 ω.2) hsub
        refine hnot ⟨J, (Φ.mem_starCones _ _).2 ?_, hJrays⟩
        rw [← Φ.coneRayFinset_subset_iff, hJrays]
        exact ((Φ.coneRayFinset_subset_iff).2 I.2.1).trans (Finset.subset_insert _ _)
      have hcoord0 : Φ.dualConeCoord (hsim ω.1 ω.2) hωm.2 ρ (Φ.genericBrionVector hsim) = 0 := by
        rw [Φ.dualConeCoord_def, dite_eq_right hρ_not_ω]; rfl
      rw [map_mul, MvPolynomial.aeval_X, show (ρ' : Φ.Ray) = ρ from rfl, hcoord0,
        Complex.ofReal_zero, zero_mul, zero_div, mul_zero]
  · have hnot_star : ρ ∉ Φ.starRays (γ.minCone hsim) := fun hs ↦ by
      by_cases hc : ρ ∈ Φ.coneRayFinset (γ.minCone hsim)
      · exact hρ ((Φ.coneRayFinset_subset_iff).2 I.2.1 hc)
      · exact hstar ((Φ.mem_starLinkRays _ _).2 ⟨hs, hc⟩)
    rw [Φ.orbifoldDivisorClass_of_notMem_starRays hsim γ hnot_star, zero_mul, map_zero]

private noncomputable def evalFreeBrion [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : Φ.CompactSectorFreeMod hsim γ →ₗ[ℂ] ℂ :=
  Finsupp.lsum (R := ℂ) (S := ℂ) (M := Φ.SectorCohomology hsim γ) (N := ℂ)
    fun I ↦ brionSectorEval Φ hsim γ I

private theorem compactSectorRelSubmodule_le_ker_evalFreeBrion [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) :
    (Φ.compactSectorRelSubmodule hsim γ).toAddSubgroup ≤
      AddMonoidHom.ker (Φ.evalFreeBrion hsim γ).toAddMonoidHom := by
  intro x hx
  change Φ.evalFreeBrion hsim γ x = 0
  have hker_all : ∀ a : Φ.SectorCohomology hsim γ,
      Φ.evalFreeBrion hsim γ (a • x) = 0 := by
    change x ∈ Φ.compactSectorRelSubmodule hsim γ at hx
    refine Submodule.span_induction (p := fun y _ ↦ ∀ a : Φ.SectorCohomology hsim γ,
      Φ.evalFreeBrion hsim γ (a • y) = 0) ?_ (fun _ ↦ by simp)
      (fun y z _ _ hy hz a ↦ by rw [smul_add, map_add, hy a, hz a, add_zero])
      (fun b y _ hy a ↦ by rw [smul_smul]; exact hy (a * b)) hx
    rintro _ ⟨I, ρ, hρ, ⟨J, hJ, rfl⟩ | ⟨hnot, rfl⟩⟩ a
    · simp only [evalFreeBrion, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub,
        Finsupp.lsum_single, sub_eq_zero]
      rw [mul_comm a]
      exact brionSectorEval_mul_orbifoldDivisorClass_eq Φ hsim γ hρ hJ a
    · simp only [evalFreeBrion, Finsupp.smul_single, smul_eq_mul, Finsupp.lsum_single]
      rw [mul_comm a]
      exact brionSectorEval_mul_orbifoldDivisorClass_eq_zero Φ hsim γ hρ hnot a
  simpa using hker_all 1

/-- **Compact-support orbifold integral** `∫_γ : H_γ^c →ₗ[ℂ] ℂ` constructed by lifting the
equivariant Brion localization functional on `CompactSectorFreeMod` across
`compactSectorRelSubmodule`. -/
noncomputable def orbifoldIntegral [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : Φ.CompactSectorCohomology hsim γ →ₗ[ℂ] ℂ where
  toFun := QuotientAddGroup.lift (Φ.compactSectorRelSubmodule hsim γ).toAddSubgroup
    (Φ.evalFreeBrion hsim γ).toAddMonoidHom
    (compactSectorRelSubmodule_le_ker_evalFreeBrion Φ hsim γ)
  map_add' x y := map_add _ x y
  map_smul' c x := by
    refine Submodule.Quotient.induction_on _ x fun f ↦ ?_
    change (Φ.evalFreeBrion hsim γ) (c • f) = c * (Φ.evalFreeBrion hsim γ) f
    rw [map_smul, smul_eq_mul]

private theorem orbifoldIntegral_mk_single [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.SectorInteriorCone hsim γ) (a : Φ.SectorCohomology hsim γ) :
    Φ.orbifoldIntegral hsim γ (Submodule.Quotient.mk (Finsupp.single I a)) =
      brionSectorEval Φ hsim γ I a := by
  change (Φ.evalFreeBrion hsim γ) (Finsupp.single I a) = _
  simp [evalFreeBrion]

/-- Value of `orbifoldIntegral` on the canonical generator `F_I`: `(Vol_{I/σ(γ)})⁻¹` when `I` is
full-dimensional (`|I(1)| = dim V`) and `0` when `|I(1)| < dim V`. -/
@[simp]
theorem orbifoldIntegral_compactSectorGen [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.SectorInteriorCone hsim γ) :
    Φ.orbifoldIntegral hsim γ (Φ.compactSectorGen hsim γ I) =
      if (Φ.coneRayFinset I.1).card = Module.finrank ℝ V then
        (Φ.quotientConeVol (γ.minCone hsim) I.1 : ℂ)⁻¹
      else 0 := by
  have heq : Φ.orbifoldIntegral hsim γ (Φ.compactSectorGen hsim γ I) =
      brionSectorEval Φ hsim γ I 1 :=
    orbifoldIntegral_mk_single Φ hsim γ I 1
  rw [heq]
  split_ifs with hfull
  · exact brionSectorEval_one_full Φ hsim γ I hfull
  · exact brionSectorEval_one_lt Φ hsim γ I
      (lt_of_le_of_ne (Φ.card_coneRayFinset_le_finrank (hsim I.1.1 I.1.2)) hfull)

/-- Vanishing of `∫_γ (p • F_I)` whenever `p` is a homogeneous polynomial of degree strictly less
than `dim V - |I(1)|`. -/
theorem orbifoldIntegral_eval_eq_zero_of_degree_lt [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.SectorInteriorCone hsim γ) {P : Φ.SectorPoly hsim γ} {k : ℕ}
    (hP : P.IsHomogeneous k) (hk : k < Module.finrank ℝ V - (Φ.coneRayFinset I.1).card) :
    Φ.orbifoldIntegral hsim γ (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I) =
      0 := by
  have hsingle : Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I =
      Submodule.Quotient.mk (Finsupp.single I (Φ.toSectorCohomology hsim γ P)) := by
    change Φ.toSectorCohomology hsim γ P • Submodule.Quotient.mk (Finsupp.single I 1) = _
    rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, orbifoldIntegral_mk_single, brionSectorEval_toSectorCohomology, brionSectorPolyEval]
  have hcomp : P.homogeneousComponent (Module.finrank ℝ V - (Φ.coneRayFinset I.1).card) = 0 := by
    rw [MvPolynomial.homogeneousComponent_of_mem hP]
    simp [hk.ne']
  rw [hcomp]
  exact Φ.brionHomEval_eq_zero_of_isHomogeneous hsim γ I.2.1 I.2.2
    (MvPolynomial.isHomogeneous_zero _ _ _) hk (genericBrionVector_spec Φ hsim)

private theorem orbifoldIntegral_unique_step [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.SectorInteriorCone hsim γ) (ρ : Φ.Ray) :
    ∃ (s : Finset (Φ.SectorInteriorCone hsim γ)) (c : Φ.SectorInteriorCone hsim γ → ℂ),
      (∀ J ∈ s, (Φ.coneRayFinset J.1).card = (Φ.coneRayFinset I.1).card + 1) ∧
      Φ.orbifoldDivisorClass hsim γ ρ • Φ.compactSectorGen hsim γ I =
        ∑ J ∈ s, c J • Φ.compactSectorGen hsim γ J := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  by_cases hρI : ρ ∈ Φ.coneRayFinset I.1
  · obtain ⟨k₀, μ, hk_pos, hμρ, hμ0⟩ :=
      Φ.exists_dualCharacter_of_mem_coneRayFinset (hsim I.1.1 I.1.2) hρI
    have hnot_I' : ∀ ν : Φ.Ray, ν ∉ Φ.coneRayFinset I.1 →
        ∃ (s : Finset (Φ.SectorInteriorCone hsim γ)) (c : Φ.SectorInteriorCone hsim γ → ℂ),
          (∀ J ∈ s, (Φ.coneRayFinset J.1).card = (Φ.coneRayFinset I.1).card + 1) ∧
          Φ.orbifoldDivisorClass hsim γ ν • Φ.compactSectorGen hsim γ I =
            ∑ J ∈ s, c J • Φ.compactSectorGen hsim γ J := by
      intro ν hνI
      by_cases hex : ∃ J : Φ.cones, J ∈ Φ.starCones (γ.minCone hsim) ∧
          Φ.coneRayFinset J = insert ν (Φ.coneRayFinset I.1)
      · obtain ⟨J, hJstar, hJrays⟩ := hex
        have hIJ : I.1 ≤ J := (Φ.coneRayFinset_subset_iff).1
          (by rw [hJrays]; exact Finset.subset_insert _ _)
        let J' : Φ.SectorInteriorCone hsim γ :=
          ⟨J, (Φ.mem_starCones _ _).1 hJstar, I.2.2.mono hIJ⟩
        refine ⟨{J'}, fun _ ↦ 1, fun K hK ↦ ?_, ?_⟩
        · rw [Finset.mem_singleton.1 hK]; change (Φ.coneRayFinset J).card = _
          rw [hJrays, Finset.card_insert_of_notMem hνI]
        · simp [Φ.orbifoldDivisorClass_smul_compactSectorGen_eq hsim γ hνI hJrays (J := J'),
            one_smul]
      · refine ⟨∅, fun _ ↦ 0, fun _ hK ↦ (Finset.notMem_empty _ hK).elim, ?_⟩
        simp [Φ.orbifoldDivisorClass_smul_compactSectorGen_eq_zero hsim γ hνI hex]
    let out : Finset Φ.Ray := Finset.univ.filter fun ν ↦ ν ∉ Φ.coneRayFinset I.1
    let sOf : Φ.Ray → Finset (Φ.SectorInteriorCone hsim γ) := fun ν ↦
      if hν : ν ∉ Φ.coneRayFinset I.1 then (hnot_I' ν hν).choose else ∅
    let cOf : Φ.Ray → Φ.SectorInteriorCone hsim γ → ℂ := fun ν J ↦
      if hν : ν ∉ Φ.coneRayFinset I.1 then (hnot_I' ν hν).choose_spec.choose J else 0
    have hs_card : ∀ ν ∈ out, ∀ J ∈ sOf ν,
        (Φ.coneRayFinset J.1).card = (Φ.coneRayFinset I.1).card + 1 := fun ν hν J hJ ↦ by
      have hνI : ν ∉ Φ.coneRayFinset I.1 := (Finset.mem_filter.1 hν).2
      dsimp only [sOf] at hJ; rw [dite_eq_left hνI] at hJ
      exact (hnot_I' ν hνI).choose_spec.choose_spec.1 J hJ
    have hrel := congrArg (· • Φ.compactSectorGen hsim γ I) (Φ.orbifoldDivisorLinearRel hsim γ μ)
    have hzero_smul : (0 : Φ.SectorCohomology hsim γ) • Φ.compactSectorGen hsim γ I = 0 :=
      zero_smul (Φ.SectorCohomology hsim γ) (Φ.compactSectorGen hsim γ I)
    rw [hzero_smul, Finset.sum_smul] at hrel
    have hk_ne : (k₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk_pos.ne'
    have hsmul_c : ∀ (c : ℂ) (x : Φ.SectorCohomology hsim γ)
        (y : Φ.CompactSectorCohomology hsim γ), (c • x) • y = c • (x • y) := fun c x y ↦ by
      rw [← algebraMap_smul (Φ.SectorCohomology hsim γ) c x, smul_assoc, algebraMap_smul]
    have hk_eq : (k₀ : ℂ) • (Φ.orbifoldDivisorClass hsim γ ρ • Φ.compactSectorGen hsim γ I) =
        -∑ ν ∈ out, (μ (Φ.rayGenerator ν) : ℂ) •
          (Φ.orbifoldDivisorClass hsim γ ν • Φ.compactSectorGen hsim γ I) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hrel]
      have hsplit : ∑ ν : Φ.Ray, ((μ (Φ.rayGenerator ν) : ℂ) •
            Φ.orbifoldDivisorClass hsim γ ν) • Φ.compactSectorGen hsim γ I =
          (k₀ : ℂ) • (Φ.orbifoldDivisorClass hsim γ ρ • Φ.compactSectorGen hsim γ I) +
            ∑ ν ∈ out, (μ (Φ.rayGenerator ν) : ℂ) •
              (Φ.orbifoldDivisorClass hsim γ ν • Φ.compactSectorGen hsim γ I) := by
        have hdisj : Disjoint ({ρ} : Finset Φ.Ray) out :=
          Finset.disjoint_singleton_left.2 (fun h ↦ (Finset.mem_filter.1 h).2 hρI)
        rw [← Finset.sum_subset (Finset.subset_univ (insert ρ out)) fun ν _ hν ↦ ?_]
        · rw [Finset.insert_eq, Finset.sum_union hdisj, Finset.sum_singleton, hμρ,
            Int.cast_natCast, hsmul_c]
          congr 1
          refine Finset.sum_congr rfl fun ν _ ↦ hsmul_c _ _ _
        · have hνI : ν ∈ Φ.coneRayFinset I.1 := by
            by_contra hnot
            exact hν (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩))
          have hνne : ν ≠ ρ := fun heq ↦ hν (heq ▸ Finset.mem_insert_self _ _)
          rw [hμ0 ν hνI hνne, Int.cast_zero, zero_smul, hzero_smul]
      rw [hsplit, add_comm]
    refine ⟨out.biUnion sOf, fun J ↦ -((k₀ : ℂ)⁻¹) * ∑ ν ∈ out,
        (μ (Φ.rayGenerator ν) : ℂ) * (if J ∈ sOf ν then cOf ν J else 0), fun J hJ ↦ ?_, ?_⟩
    · obtain ⟨ν, hν, hJν⟩ := Finset.mem_biUnion.1 hJ
      exact hs_card ν hν J hJν
    · have hsum_out : ∑ ν ∈ out, (μ (Φ.rayGenerator ν) : ℂ) •
            (Φ.orbifoldDivisorClass hsim γ ν • Φ.compactSectorGen hsim γ I) =
          ∑ J ∈ out.biUnion sOf, (∑ ν ∈ out, (μ (Φ.rayGenerator ν) : ℂ) *
            (if J ∈ sOf ν then cOf ν J else 0)) • Φ.compactSectorGen hsim γ J := by
        have h1 : ∀ ν ∈ out, (μ (Φ.rayGenerator ν) : ℂ) •
              (Φ.orbifoldDivisorClass hsim γ ν • Φ.compactSectorGen hsim γ I) =
            ∑ J ∈ out.biUnion sOf, ((μ (Φ.rayGenerator ν) : ℂ) *
              (if J ∈ sOf ν then cOf ν J else 0)) • Φ.compactSectorGen hsim γ J := by
          intro ν hν
          have hνI : ν ∉ Φ.coneRayFinset I.1 := (Finset.mem_filter.1 hν).2
          have hs_eq_ν : sOf ν = (hnot_I' ν hνI).choose := by
            dsimp only [sOf]; rw [dite_eq_left hνI]
          have hc_eq_ν : cOf ν = (hnot_I' ν hνI).choose_spec.choose := by
            ext J; dsimp only [cOf]; rw [dite_eq_left hνI]
          have heq_ν : Φ.orbifoldDivisorClass hsim γ ν • Φ.compactSectorGen hsim γ I =
              ∑ J ∈ sOf ν, cOf ν J • Φ.compactSectorGen hsim γ J := by
            rw [hs_eq_ν, hc_eq_ν]
            exact (hnot_I' ν hνI).choose_spec.choose_spec.2
          rw [heq_ν, Finset.smul_sum (s := sOf ν)]
          have hsub_ν : sOf ν ⊆ out.biUnion sOf := Finset.subset_biUnion_of_mem sOf hν
          rw [← Finset.sum_subset hsub_ν fun J _ hJnot ↦ by
            simp only [hJnot, ↓reduceIte, mul_zero]
            exact zero_smul ℂ _]
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          simp [hJ, smul_smul]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [Finset.sum_smul]
      rw [hsum_out] at hk_eq
      calc Φ.orbifoldDivisorClass hsim γ ρ • Φ.compactSectorGen hsim γ I
          = ((k₀ : ℂ)⁻¹ * (k₀ : ℂ)) •
              (Φ.orbifoldDivisorClass hsim γ ρ • Φ.compactSectorGen hsim γ I) := by
            rw [inv_mul_cancel₀ hk_ne, one_smul]
        _ = (k₀ : ℂ)⁻¹ • ((k₀ : ℂ) •
              (Φ.orbifoldDivisorClass hsim γ ρ • Φ.compactSectorGen hsim γ I)) :=
            mul_smul _ _ _
        _ = (k₀ : ℂ)⁻¹ • (-∑ J ∈ out.biUnion sOf, (∑ ν ∈ out, (μ (Φ.rayGenerator ν) : ℂ) *
              (if J ∈ sOf ν then cOf ν J else 0)) • Φ.compactSectorGen hsim γ J) := by
            rw [hk_eq]
        _ = ∑ J ∈ out.biUnion sOf, (-((k₀ : ℂ)⁻¹) * ∑ ν ∈ out, (μ (Φ.rayGenerator ν) : ℂ) *
              (if J ∈ sOf ν then cOf ν J else 0)) • Φ.compactSectorGen hsim γ J := by
            rw [smul_neg (k₀ : ℂ)⁻¹, Finset.smul_sum (s := out.biUnion sOf),
              ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [smul_smul, neg_mul, neg_smul]
  · by_cases hex : ∃ J : Φ.cones, J ∈ Φ.starCones (γ.minCone hsim) ∧
        Φ.coneRayFinset J = insert ρ (Φ.coneRayFinset I.1)
    · obtain ⟨J, hJstar, hJrays⟩ := hex
      have hIJ : I.1 ≤ J := (Φ.coneRayFinset_subset_iff).1
        (by rw [hJrays]; exact Finset.subset_insert _ _)
      let J' : Φ.SectorInteriorCone hsim γ := ⟨J, (Φ.mem_starCones _ _).1 hJstar, I.2.2.mono hIJ⟩
      refine ⟨{J'}, fun _ ↦ 1, fun K hK ↦ ?_, ?_⟩
      · rw [Finset.mem_singleton.1 hK]; change (Φ.coneRayFinset J).card = _
        rw [hJrays, Finset.card_insert_of_notMem hρI]
      · simp [Φ.orbifoldDivisorClass_smul_compactSectorGen_eq hsim γ hρI hJrays (J := J'),
          one_smul]
    · refine ⟨∅, fun _ ↦ 0, fun _ hK ↦ (Finset.notMem_empty _ hK).elim, ?_⟩
      simp [Φ.orbifoldDivisorClass_smul_compactSectorGen_eq_zero hsim γ hρI hex]

private theorem sectorPoly_monomial_split {σ : Type*} {Q : MvPolynomial σ ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (hk : 0 < k) {m : σ →₀ ℕ} (hm : m ∈ Q.support) :
    ∃ (m' : σ →₀ ℕ) (ρ : σ),
      MvPolynomial.monomial m (Q.coeff m) =
        MvPolynomial.monomial m' (Q.coeff m) * MvPolynomial.X ρ := by
  have hm_deg : m.sum (fun _ e ↦ e) = k := by
    simpa [Finsupp.weight_apply] using hQ (MvPolynomial.mem_support_iff.1 hm)
  have hpos : 0 < m.sum (fun _ e ↦ e) := by omega
  obtain ⟨ρ, hρ⟩ := (Finsupp.support_nonempty_iff (f := m)).2 fun h0 ↦ by
    have hsum0 : m.sum (fun _ e ↦ e) = 0 := by rw [h0]; exact Finsupp.sum_zero_index
    exact lt_irrefl 0 (hsum0 ▸ hpos)
  have hsplit_m : m = (m - Finsupp.single ρ 1) + Finsupp.single ρ 1 := by
    ext ν; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hν : ν = ρ
    · rw [hν, Finsupp.single_eq_same]
      have hm_pos : 0 < m ρ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hρ)
      exact (Nat.sub_add_cancel hm_pos).symm
    · rw [Finsupp.single_eq_of_ne hν, Nat.sub_zero, add_zero]
  refine ⟨m - Finsupp.single ρ 1, ρ, ?_⟩
  conv_rhs => rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit_m]

private theorem orbifoldIntegral_unique_zero_deg [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (L : Φ.CompactSectorCohomology hsim γ →ₗ[ℂ] ℂ)
    (hfull : ∀ ω : Φ.SectorInteriorCone hsim γ,
      (Φ.coneRayFinset ω.1).card = Module.finrank ℝ V →
      L (Φ.compactSectorGen hsim γ ω) = (Φ.quotientConeVol (γ.minCone hsim) ω.1 : ℂ)⁻¹)
    (I : Φ.SectorInteriorCone hsim γ) (hfull_I : (Φ.coneRayFinset I.1).card = Module.finrank ℝ V)
    (Q : Φ.SectorPoly hsim γ) (hQ : Q.IsHomogeneous 0) :
    L (Φ.toSectorCohomology hsim γ Q • Φ.compactSectorGen hsim γ I) =
      Φ.orbifoldIntegral hsim γ
        (Φ.toSectorCohomology hsim γ Q • Φ.compactSectorGen hsim γ I) := by
  have hQ0 : Q = MvPolynomial.C (Q.coeff 0) := by
    rw [← MvPolynomial.homogeneousComponent_zero, MvPolynomial.homogeneousComponent_eq_self hQ]
  rw [hQ0, MvPolynomial.C_eq_algebraMap, (Φ.toSectorCohomology hsim γ).commutes,
    algebraMap_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hfull I hfull_I, orbifoldIntegral_compactSectorGen, ite_eq_left hfull_I]

private theorem orbifoldIntegral_unique_full_pos [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.SectorInteriorCone hsim γ)
    (hfull_I : (Φ.coneRayFinset I.1).card = Module.finrank ℝ V)
    {k : ℕ} (Q : Φ.SectorPoly hsim γ) (hQ : Q.IsHomogeneous (k + 1)) :
    Φ.toSectorCohomology hsim γ Q • Φ.compactSectorGen hsim γ I = 0 := by
  have hQsum : Q = ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m) := Q.as_sum
  rw [hQsum, map_sum, Finset.sum_smul]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨m', ρ, hm_mul⟩ := sectorPoly_monomial_split hQ (Nat.succ_pos k) hm
  rw [hm_mul, map_mul, mul_smul]
  have hdiv : Φ.toSectorCohomology hsim γ (MvPolynomial.X ρ) =
      Φ.orbifoldDivisorClass hsim γ ρ.1 := by
    rw [Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim γ ρ]; rfl
  obtain ⟨s, c, hs_card, hs_eq⟩ := orbifoldIntegral_unique_step Φ hsim γ I ρ.1
  have hs_empty : s = ∅ := Finset.eq_empty_of_forall_notMem fun J hJ ↦ by
    have hcard_J := hs_card J hJ
    have hle_J := Φ.card_coneRayFinset_le_finrank (hsim J.1.1 J.1.2)
    omega
  rw [hdiv, hs_eq, hs_empty, Finset.sum_empty, smul_zero]

private theorem orbifoldIntegral_unique_succ_hom [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (L : Φ.CompactSectorCohomology hsim γ →ₗ[ℂ] ℂ)
    (hfull : ∀ ω : Φ.SectorInteriorCone hsim γ,
      (Φ.coneRayFinset ω.1).card = Module.finrank ℝ V →
      L (Φ.compactSectorGen hsim γ ω) = (Φ.quotientConeVol (γ.minCone hsim) ω.1 : ℂ)⁻¹)
    (hlow : ∀ (I : Φ.SectorInteriorCone hsim γ) (P : Φ.SectorPoly hsim γ) (k : ℕ),
      P.IsHomogeneous k → k < Module.finrank ℝ V - (Φ.coneRayFinset I.1).card →
      L (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I) = 0)
    (n : ℕ) (ih : ∀ (J : Φ.SectorInteriorCone hsim γ),
      Module.finrank ℝ V - (Φ.coneRayFinset J.1).card ≤ n → ∀ P : Φ.SectorPoly hsim γ,
      L (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ J) =
        Φ.orbifoldIntegral hsim γ
          (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ J))
    (I : Φ.SectorInteriorCone hsim γ)
    (hle : Module.finrank ℝ V - (Φ.coneRayFinset I.1).card ≤ n + 1)
    (k : ℕ) (Q : Φ.SectorPoly hsim γ) (hQ : Q.IsHomogeneous k) :
    L (Φ.toSectorCohomology hsim γ Q • Φ.compactSectorGen hsim γ I) =
      Φ.orbifoldIntegral hsim γ
        (Φ.toSectorCohomology hsim γ Q • Φ.compactSectorGen hsim γ I) := by
  let d := Module.finrank ℝ V
  by_cases hk : k < d - (Φ.coneRayFinset I.1).card
  · rw [hlow I Q k hQ hk, Φ.orbifoldIntegral_eval_eq_zero_of_degree_lt hsim γ I hQ hk]
  · by_cases hk0 : k = 0
    · subst hk0
      have hfull_I : (Φ.coneRayFinset I.1).card = d := by
        have hcard_le := Φ.card_coneRayFinset_le_finrank (hsim I.1.1 I.1.2)
        omega
      exact orbifoldIntegral_unique_zero_deg Φ hsim γ L hfull I hfull_I Q hQ
    · have hQ1 : Φ.toSectorCohomology hsim γ Q • Φ.compactSectorGen hsim γ I =
          ∑ m ∈ Q.support,
            Φ.toSectorCohomology hsim γ (MvPolynomial.monomial m (Q.coeff m)) •
              Φ.compactSectorGen hsim γ I := by
        conv_lhs => rw [Q.as_sum]
        rw [map_sum (Φ.toSectorCohomology hsim γ), Finset.sum_smul]
      rw [hQ1, map_sum L, map_sum (Φ.orbifoldIntegral hsim γ)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨m', ρ, hm_mul⟩ := sectorPoly_monomial_split hQ (Nat.pos_of_ne_zero hk0) hm
      rw [hm_mul, map_mul, mul_smul]
      have hdiv : Φ.toSectorCohomology hsim γ (MvPolynomial.X ρ) =
          Φ.orbifoldDivisorClass hsim γ ρ.1 := by
        rw [Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim γ ρ]; rfl
      obtain ⟨s, c, hs_card, hs_eq⟩ := orbifoldIntegral_unique_step Φ hsim γ I ρ.1
      rw [hdiv, hs_eq, Finset.smul_sum, map_sum L, map_sum (Φ.orbifoldIntegral hsim γ)]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJ_le : d - (Φ.coneRayFinset J.1).card ≤ n := by
        have hcard_J := hs_card J hJ
        omega
      have hsmul_comm :
          Φ.toSectorCohomology hsim γ (MvPolynomial.monomial m' (Q.coeff m)) •
            (c J • Φ.compactSectorGen hsim γ J) =
          Φ.toSectorCohomology hsim γ (c J • MvPolynomial.monomial m' (Q.coeff m)) •
            Φ.compactSectorGen hsim γ J := by
        rw [smul_comm, ← smul_assoc, map_smul]
      rw [hsmul_comm]
      exact ih J hJ_le (c J • MvPolynomial.monomial m' (Q.coeff m))

private theorem orbifoldIntegral_unique_poly [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (L : Φ.CompactSectorCohomology hsim γ →ₗ[ℂ] ℂ)
    (hfull : ∀ ω : Φ.SectorInteriorCone hsim γ,
      (Φ.coneRayFinset ω.1).card = Module.finrank ℝ V →
      L (Φ.compactSectorGen hsim γ ω) = (Φ.quotientConeVol (γ.minCone hsim) ω.1 : ℂ)⁻¹)
    (hlow : ∀ (I : Φ.SectorInteriorCone hsim γ) (P : Φ.SectorPoly hsim γ) (k : ℕ),
      P.IsHomogeneous k → k < Module.finrank ℝ V - (Φ.coneRayFinset I.1).card →
      L (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I) = 0) :
    ∀ (n : ℕ) (I : Φ.SectorInteriorCone hsim γ),
      Module.finrank ℝ V - (Φ.coneRayFinset I.1).card ≤ n → ∀ P : Φ.SectorPoly hsim γ,
      L (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I) =
        Φ.orbifoldIntegral hsim γ
          (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I) := by
  have hdecomp : ∀ (I : Φ.SectorInteriorCone hsim γ) (P : Φ.SectorPoly hsim γ),
      (∀ k : ℕ,
        L (Φ.toSectorCohomology hsim γ (P.homogeneousComponent k) •
            Φ.compactSectorGen hsim γ I) =
          Φ.orbifoldIntegral hsim γ
            (Φ.toSectorCohomology hsim γ (P.homogeneousComponent k) •
              Φ.compactSectorGen hsim γ I)) →
      L (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I) =
        Φ.orbifoldIntegral hsim γ
          (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I) := fun I P hk ↦ by
    have h1 : Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I =
        ∑ k ∈ Finset.range (P.totalDegree + 1),
          Φ.toSectorCohomology hsim γ (P.homogeneousComponent k) •
            Φ.compactSectorGen hsim γ I := by
      conv_lhs => rw [(MvPolynomial.sum_homogeneousComponent P).symm]
      rw [map_sum (Φ.toSectorCohomology hsim γ), Finset.sum_smul]
    rw [h1, map_sum L, map_sum (Φ.orbifoldIntegral hsim γ)]
    exact Finset.sum_congr rfl fun k _ ↦ hk k
  intro n
  induction n with
  | zero =>
    intro I hle P
    have hfull_I : (Φ.coneRayFinset I.1).card = Module.finrank ℝ V := by
      have hcard_le := Φ.card_coneRayFinset_le_finrank (hsim I.1.1 I.1.2)
      omega
    refine hdecomp I P fun k ↦ ?_
    have hQ := MvPolynomial.homogeneousComponent_isHomogeneous k P
    cases k with
    | zero =>
      exact orbifoldIntegral_unique_zero_deg Φ hsim γ L hfull I hfull_I
        (P.homogeneousComponent 0) hQ
    | succ k' =>
      have h0 : Φ.toSectorCohomology hsim γ (P.homogeneousComponent (k' + 1)) •
          Φ.compactSectorGen hsim γ I = 0 :=
        orbifoldIntegral_unique_full_pos Φ hsim γ I hfull_I (P.homogeneousComponent (k' + 1)) hQ
      rw [h0, map_zero, map_zero]
  | succ n ih =>
    intro I hle P
    exact hdecomp I P fun k ↦
      orbifoldIntegral_unique_succ_hom Φ hsim γ L hfull hlow n ih I hle k
        (P.homogeneousComponent k) (MvPolynomial.homogeneousComponent_isHomogeneous k P)

/-- **Uniqueness of `orbifoldIntegral`**: any `ℂ`-linear functional on `H_γ^c` agreeing with
`orbifoldIntegral` on the generators `a • F_I` (in fact, any `ℂ`-linear functional vanishing on
lower-degree generators and taking `(Vol_{ω/σ(γ)})⁻¹` on top-degree `F_ω`) is equal to
`orbifoldIntegral` on `H_γ^c`. -/
theorem orbifoldIntegral_unique [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (L : Φ.CompactSectorCohomology hsim γ →ₗ[ℂ] ℂ)
    (hfull : ∀ ω : Φ.SectorInteriorCone hsim γ,
      (Φ.coneRayFinset ω.1).card = Module.finrank ℝ V →
      L (Φ.compactSectorGen hsim γ ω) = (Φ.quotientConeVol (γ.minCone hsim) ω.1 : ℂ)⁻¹)
    (hlow : ∀ (I : Φ.SectorInteriorCone hsim γ) (P : Φ.SectorPoly hsim γ) (k : ℕ),
      P.IsHomogeneous k → k < Module.finrank ℝ V - (Φ.coneRayFinset I.1).card →
      L (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I) = 0) :
    L = Φ.orbifoldIntegral hsim γ := by
  have hon_gen : ∀ (I : Φ.SectorInteriorCone hsim γ) (a : Φ.SectorCohomology hsim γ),
      L (a • Φ.compactSectorGen hsim γ I) =
        Φ.orbifoldIntegral hsim γ (a • Φ.compactSectorGen hsim γ I) := fun I a ↦ by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact orbifoldIntegral_unique_poly Φ hsim γ L hfull hlow
      (Module.finrank ℝ V - (Φ.coneRayFinset I.1).card) I le_rfl P
  have hon_free : ∀ f : Φ.CompactSectorFreeMod hsim γ,
      L (Submodule.Quotient.mk f) = Φ.orbifoldIntegral hsim γ (Submodule.Quotient.mk f) := by
    classical
    intro f
    refine Finsupp.induction f (by simp) fun I a g _ _ ih ↦ ?_
    have hq_single : (Submodule.Quotient.mk (Finsupp.single I a) :
          Φ.CompactSectorCohomology hsim γ) = a • Φ.compactSectorGen hsim γ I := by
      have h1 : (Finsupp.single I a : Φ.CompactSectorFreeMod hsim γ) =
          a • Finsupp.single I (1 : Φ.SectorCohomology hsim γ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1]
      exact Submodule.Quotient.mk_smul (Φ.compactSectorRelSubmodule hsim γ) a _
    rw [Submodule.Quotient.mk_add, hq_single, map_add, map_add, hon_gen I a, ih]
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact hon_free f

/-- **Involution compatibility of `orbifoldIntegral`**:
`∫_{γ^∨} a^* • F_I = (-1)^(dim V - |I(1)|) ∫_γ a • F_I`. -/
theorem orbifoldIntegral_sectorInvolution [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.SectorInteriorCone hsim γ) (a : Φ.SectorCohomology hsim γ) :
    let I' : Φ.SectorInteriorCone hsim (γ.dual hsim) :=
      ⟨I.1, by rw [γ.minCone_dual hsim]; exact I.2.1, I.2.2⟩
    Φ.orbifoldIntegral hsim (γ.dual hsim)
        (Φ.sectorInvolution hsim γ a • Φ.compactSectorGen hsim (γ.dual hsim) I') =
      (-1 : ℂ) ^ (Module.finrank ℝ V - (Φ.coneRayFinset I.1).card) *
        Φ.orbifoldIntegral hsim γ (a • Φ.compactSectorGen hsim γ I) := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  intro I'
  refine Quotient.inductionOn' a fun P ↦ ?_
  let he : Φ.sectorLinkRays hsim γ ≃ Φ.sectorLinkRays hsim (γ.dual hsim) :=
    Equiv.subtypeEquivRight (fun ρ ↦ by rw [γ.minCone_dual hsim])
  let P' : Φ.SectorPoly hsim (γ.dual hsim) :=
    MvPolynomial.rename he
      (MvPolynomial.aeval (fun ρ ↦ (-MvPolynomial.X ρ : Φ.SectorPoly hsim γ)) P)
  have hinv_P : Φ.sectorInvolution hsim γ (Φ.toSectorCohomology hsim γ P) =
      Φ.toSectorCohomology hsim (γ.dual hsim) P' := by
    let ψ : Φ.SectorPoly hsim γ →ₐ[ℂ] Φ.SectorCohomology hsim (γ.dual hsim) :=
      (Φ.toSectorCohomology hsim (γ.dual hsim)).comp
        ((MvPolynomial.rename (R := ℂ) he).comp
          (MvPolynomial.aeval (fun ρ ↦ (-MvPolynomial.X ρ : Φ.SectorPoly hsim γ))))
    have hcomp : (Φ.sectorInvolution hsim γ).comp (Φ.toSectorCohomology hsim γ) = ψ := by
      ext ρ
      simp only [AlgHom.comp_apply, ψ, MvPolynomial.aeval_X, map_neg, MvPolynomial.rename_X]
      have hdiv1 : Φ.toSectorCohomology hsim γ (MvPolynomial.X ρ) =
          Φ.orbifoldDivisorClass hsim γ ρ.1 := by
        rw [Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim γ ρ]; rfl
      have hdiv2 : Φ.toSectorCohomology hsim (γ.dual hsim) (MvPolynomial.X (he ρ)) =
          Φ.orbifoldDivisorClass hsim (γ.dual hsim) (he ρ).1 := by
        rw [Φ.orbifoldDivisorClass_of_mem_starLinkRays hsim (γ.dual hsim) (he ρ)]; rfl
      change Φ.sectorInvolution hsim γ (Φ.toSectorCohomology hsim γ (MvPolynomial.X ρ)) = _
      rw [hdiv1, Φ.sectorInvolution_orbifoldDivisorClass, hdiv2]; rfl
    exact congrFun (congrArg DFunLike.coe hcomp) P
  change Φ.orbifoldIntegral hsim (γ.dual hsim)
      (Φ.sectorInvolution hsim γ (Φ.toSectorCohomology hsim γ P) •
        Φ.compactSectorGen hsim (γ.dual hsim) I') =
    (-1 : ℂ) ^ (Module.finrank ℝ V - (Φ.coneRayFinset I.1).card) *
      Φ.orbifoldIntegral hsim γ (Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I)
  rw [hinv_P]
  have hsingle1 : Φ.toSectorCohomology hsim (γ.dual hsim) P' •
      Φ.compactSectorGen hsim (γ.dual hsim) I' =
      Submodule.Quotient.mk (Finsupp.single I' (Φ.toSectorCohomology hsim (γ.dual hsim) P')) := by
    change _ • Submodule.Quotient.mk (Finsupp.single I' 1) = _
    rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hsingle2 : Φ.toSectorCohomology hsim γ P • Φ.compactSectorGen hsim γ I =
      Submodule.Quotient.mk (Finsupp.single I (Φ.toSectorCohomology hsim γ P)) := by
    change _ • Submodule.Quotient.mk (Finsupp.single I 1) = _
    rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle1, hsingle2, orbifoldIntegral_mk_single, orbifoldIntegral_mk_single,
    brionSectorEval_toSectorCohomology, brionSectorEval_toSectorCohomology]
  let rI := Module.finrank ℝ V - (Φ.coneRayFinset I.1).card
  have hP'_hom : P'.homogeneousComponent rI =
      (-1 : ℂ) ^ rI • MvPolynomial.rename he (P.homogeneousComponent rI) := by
    have hneg_P : MvPolynomial.aeval (fun ρ ↦ (-MvPolynomial.X ρ : Φ.SectorPoly hsim γ)) P =
        ∑ k ∈ Finset.range (P.totalDegree + 1), (-1 : ℂ) ^ k • P.homogeneousComponent k := by
      conv_lhs => rw [(MvPolynomial.sum_homogeneousComponent P).symm, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := MvPolynomial.homogeneousComponent_isHomogeneous k P
      have h_eq : P.homogeneousComponent k =
          ∑ m ∈ (P.homogeneousComponent k).support,
            MvPolynomial.monomial m ((P.homogeneousComponent k).coeff m) :=
        (P.homogeneousComponent k).as_sum
      conv_lhs => rw [h_eq, map_sum]
      conv_rhs => rw [h_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_deg : m.sum (fun _ e ↦ e) = k := by
        simpa [Finsupp.weight_apply] using hk (MvPolynomial.mem_support_iff.1 hm)
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.C_eq_algebraMap,
        Finsupp.prod, map_prod]
      have hneg_x : ∀ (ρ : Φ.sectorLinkRays hsim γ) (e : ℕ),
          (-MvPolynomial.X ρ : Φ.SectorPoly hsim γ) ^ e =
            (-1 : ℂ) ^ e • (MvPolynomial.X ρ : Φ.SectorPoly hsim γ) ^ e := fun ρ e ↦ by
        rw [← neg_one_smul ℂ (MvPolynomial.X ρ : Φ.SectorPoly hsim γ), smul_pow]
      simp only [map_pow, MvPolynomial.aeval_X, hneg_x, Algebra.smul_def,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [← hm_deg, Finsupp.sum]
      simp only [← map_pow]
      ring
    have hP'_sum : P' =
        ∑ k ∈ Finset.range (P.totalDegree + 1),
          (-1 : ℂ) ^ k • MvPolynomial.rename he (P.homogeneousComponent k) := by
      dsimp only [P']
      rw [hneg_P, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    have hcomp_hom : ∀ k : ℕ, ((-1 : ℂ) ^ k •
        MvPolynomial.rename he (P.homogeneousComponent k)).IsHomogeneous k := fun k ↦ by
      rw [MvPolynomial.smul_eq_C_mul]
      refine MvPolynomial.IsHomogeneous.C_mul ?_ _
      rw [MvPolynomial.rename_eq_aeval]
      simpa using MvPolynomial.IsHomogeneous.aeval
        (MvPolynomial.homogeneousComponent_isHomogeneous k P)
        (MvPolynomial.X ∘ he) (fun ρ ↦ MvPolynomial.isHomogeneous_X ℂ (he ρ))
    by_cases hr_lt : rI < P.totalDegree + 1
    · rw [hP'_sum, map_sum, Finset.sum_eq_single rI]
      · exact MvPolynomial.homogeneousComponent_eq_self (hcomp_hom rI)
      · intro k _ hne
        rw [MvPolynomial.homogeneousComponent_of_mem (hcomp_hom k)]
        simp [hne.symm]
      · intro habs; exact (habs (Finset.mem_range.2 hr_lt)).elim
    · have hzero : P.homogeneousComponent rI = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero rI P (by omega)
      rw [hzero, map_zero, smul_zero, hP'_sum, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [MvPolynomial.homogeneousComponent_of_mem (hcomp_hom k)]
      have hne : rI ≠ k := by rw [Finset.mem_range] at hk; omega
      simp [hne]
  dsimp only [brionSectorPolyEval]
  have hrI' : Module.finrank ℝ V - (Φ.coneRayFinset I'.1).card = rI := rfl
  rw [hrI', hP'_hom, brionHomEval_smul, Φ.brionHomEval_def, Φ.brionHomEval_def]
  dsimp only
  congr 1
  refine Finset.sum_congr (by ext ω; simp [I']) fun ω _ ↦ ?_
  split_ifs with hfull
  · have hvol : Φ.quotientConeVol ((γ.dual hsim).minCone hsim) ω =
        Φ.quotientConeVol (γ.minCone hsim) ω := by
      rw [γ.minCone_dual hsim]
    have haeval : MvPolynomial.aeval (fun ρ : Φ.sectorLinkRays hsim (γ.dual hsim) ↦
          (Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ.1 (Φ.genericBrionVector hsim) : ℂ))
          (MvPolynomial.rename he (P.homogeneousComponent rI)) =
        MvPolynomial.aeval (fun ρ : Φ.sectorLinkRays hsim γ ↦
          (Φ.dualConeCoord (hsim ω.1 ω.2) hfull ρ.1 (Φ.genericBrionVector hsim) : ℂ))
          (P.homogeneousComponent rI) := by
      rw [MvPolynomial.aeval_rename]
      rfl
    rw [hvol, haeval]
  · rfl

end CompactSupportIntegration

section EulerPairing

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- **Cohomological Euler characteristic pairing** `χ : H_orb^*(Φ) × H_{orb,c}^*(Φ) → ℂ`:
`χ(a, b) = ∑_{γ ∈ Box(Φ)} |Box(σ(γ))|⁻¹ ∫_{γ^∨} Td(γ^∨) • (a_γ)^* • b_{γ^∨}`. -/
noncomputable def orbifoldEulerPairing [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    Φ.OrbifoldCohomology hsim →ₗ[ℂ] Φ.CompactOrbifoldCohomology hsim →ₗ[ℂ] ℂ where
  toFun a :=
    { toFun := fun b ↦
        have _ := Φ.finite_boxSector hsim
        let _ := Fintype.ofFinite Φ.BoxSector
        ∑ γ : Φ.BoxSector, (Φ.coneBoxCard (γ.minCone hsim) : ℂ)⁻¹ *
          Φ.orbifoldIntegral hsim (γ.dual hsim)
            ((Φ.orbifoldToddClass hsim (γ.dual hsim) * Φ.sectorInvolution hsim γ (a γ)) •
              b (γ.dual hsim))
      map_add' := fun b₁ b₂ ↦ by
        simp only [DirectSum.add_apply, smul_add, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c b ↦ by
        simp only [DirectSum.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        have hsm : (Φ.orbifoldToddClass hsim (γ.dual hsim) * Φ.sectorInvolution hsim γ (a γ)) •
              (c • b (γ.dual hsim)) =
            c • ((Φ.orbifoldToddClass hsim (γ.dual hsim) * Φ.sectorInvolution hsim γ (a γ)) •
              b (γ.dual hsim)) :=
          smul_comm _ c _
        rw [hsm, map_smul, smul_eq_mul]
        ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.add_apply, map_add, mul_add, add_smul,
      Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c a := LinearMap.ext fun b ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.smul_apply, map_smul, RingHom.id_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hsm : (Φ.orbifoldToddClass hsim (γ.dual hsim) *
          (c • Φ.sectorInvolution hsim γ (a γ))) • b (γ.dual hsim) =
        c • ((Φ.orbifoldToddClass hsim (γ.dual hsim) *
          Φ.sectorInvolution hsim γ (a γ)) • b (γ.dual hsim)) := by
      rw [mul_smul_comm, smul_assoc]
    rw [hsm, map_smul, smul_eq_mul]
    ring

/-- Definitional expansion of `orbifoldEulerPairing`. -/
theorem orbifoldEulerPairing_apply [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    [instF : Fintype Φ.BoxSector] (a : Φ.OrbifoldCohomology hsim)
    (b : Φ.CompactOrbifoldCohomology hsim) :
    Φ.orbifoldEulerPairing hsim a b =
      ∑ γ : Φ.BoxSector, (Φ.coneBoxCard (γ.minCone hsim) : ℂ)⁻¹ *
        Φ.orbifoldIntegral hsim (γ.dual hsim)
          ((Φ.orbifoldToddClass hsim (γ.dual hsim) * Φ.sectorInvolution hsim γ (a γ)) •
            b (γ.dual hsim)) := by
  change (have _ := Φ.finite_boxSector hsim
    let _ := Fintype.ofFinite Φ.BoxSector
    ∑ γ : Φ.BoxSector, (Φ.coneBoxCard (γ.minCone hsim) : ℂ)⁻¹ *
      Φ.orbifoldIntegral hsim (γ.dual hsim)
        ((Φ.orbifoldToddClass hsim (γ.dual hsim) * Φ.sectorInvolution hsim γ (a γ)) •
          b (γ.dual hsim))) = _
  dsimp only
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  rw [Subsingleton.elim (Fintype.ofFinite Φ.BoxSector) instF]

/-- **Euler pairing at the unit element** `1 = ∑_{γ ∈ Box(Φ)} ι_γ(1)`:
`χ(1, b) = ∑_{γ ∈ Box(Φ)} |Box(σ(γ))|⁻¹ ∫_γ Td(γ) • b_γ`. -/
theorem orbifoldEulerPairing_one [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    [Fintype Φ.BoxSector] [DecidableEq Φ.BoxSector] (b : Φ.CompactOrbifoldCohomology hsim) :
    Φ.orbifoldEulerPairing hsim
        (∑ γ : Φ.BoxSector,
          DirectSum.of (fun δ : Φ.BoxSector ↦ Φ.SectorCohomology hsim δ) γ 1) b =
      ∑ γ : Φ.BoxSector, (Φ.coneBoxCard (γ.minCone hsim) : ℂ)⁻¹ *
        Φ.orbifoldIntegral hsim γ (Φ.orbifoldToddClass hsim γ • b γ) := by
  have happly : ∀ γ : Φ.BoxSector,
      (∑ δ : Φ.BoxSector,
        DirectSum.of (fun η : Φ.BoxSector ↦ Φ.SectorCohomology hsim η) δ 1) γ = 1 := fun γ ↦ by
    rw [DirectSum.sum_apply, Finset.sum_eq_single γ]
    · exact DirectSum.of_eq_same _ _
    · intro δ _ hne; exact DirectSum.of_eq_of_ne _ _ _ hne.symm
    · intro habs; exact (habs (Finset.mem_univ γ)).elim
  rw [Φ.orbifoldEulerPairing_apply hsim]
  simp_rw [happly, map_one, mul_one]
  refine (Fintype.sum_equiv (Function.Involutive.toPerm (fun γ : Φ.BoxSector ↦ γ.dual hsim)
    (BoxSector.dual_involutive hsim)) _ _ (fun γ ↦ ?_)).symm
  change (Φ.coneBoxCard (γ.minCone hsim) : ℂ)⁻¹ *
      Φ.orbifoldIntegral hsim γ (Φ.orbifoldToddClass hsim γ • b γ) =
    (Φ.coneBoxCard ((γ.dual hsim).minCone hsim) : ℂ)⁻¹ *
      Φ.orbifoldIntegral hsim ((γ.dual hsim).dual hsim)
        (Φ.orbifoldToddClass hsim ((γ.dual hsim).dual hsim) • b ((γ.dual hsim).dual hsim))
  rw [γ.minCone_dual hsim, γ.dual_dual hsim]

end EulerPairing

end TauCeti.Toric.Fan
