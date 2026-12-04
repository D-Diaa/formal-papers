module

public import PaperLib.AlgebraicGeometry.Toric.StackyCohomology.Cohomology
public import PaperLib.AlgebraicGeometry.Toric.InvariantDivisor

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Equivariant Brion Localization for Simplicial Toric Fans

For a finite simplicial fan `Φ` in an integral lattice `i : N →+ V`, this module develops the
equivariant Brion localization machinery on the polynomial ring `SectorPoly hsim γ` of a twisted
sector `γ : Φ.BoxSector`:

- **Dual cone coordinates (`dualConeCoord`)**: the `ℝ`-linear dual basis functionals `α_{ω, ρ}`
  of a full-dimensional simplicial cone `ω`, together with their hyperplane continuity across
  codimension-one interior walls and wall-slope formula.
- **Polynomial avoidance and wall uniqueness**: `exists_forall_ne_zero_of_ne_zero` and
  `codimOne_two_maximal_unique`.
- **Equivariant Brion evaluation (`brionHomEval`)**: the rational localization sum
  `∑_{ω ≥ I, |ω(1)| = d} Vol_{ω/σ(γ)}⁻¹ * P(α_ω(ξ)) / ∏_{ρ ∈ ω \ I} α_{ω, ρ}(ξ)` and the
  polynomial cancellation theorem `brionHomEval_eq_zero_of_isHomogeneous` showing that
  homogeneous polynomials of degree `< dim V - |I(1)|` evaluate to zero identically in generic `ξ`.

## Main declarations

- `TauCeti.Toric.Fan.dualConeCoord`, `TauCeti.Toric.Fan.dualConeCoord_def`:
  dual coordinate functionals of a full-dimensional simplicial cone.
- `TauCeti.Toric.Fan.exists_forall_ne_zero_of_ne_zero`:
  simultaneous nonvanishing of finitely many nonzero real linear functionals.
- `TauCeti.Toric.Fan.brionHomEval`, `TauCeti.Toric.Fan.brionHomEval_def`,
  `TauCeti.Toric.Fan.brionHomEval_eq_zero_of_isHomogeneous`:
  equivariant Brion localization sum and vanishing below top degree.
-/

@[expose] public section

namespace TauCeti.Toric.Fan

section BrionLocalization

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- For a full-dimensional simplicial cone `ω`, the real primitive ray generators form an
`ℝ`-basis of `V`. -/
noncomputable def fullConeRayBasis (Φ : Fan i) {ω : Φ.cones} (hω : ω.1.IsSimplicial)
    (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) :
    Module.Basis (Φ.coneRayFinset ω) ℝ V := by
  have _ := Φ.lattice.finiteDimensional
  have hli := Φ.linearIndependent_rayGenerator_of_isSimplicial hω
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range
      (fun ρ : Φ.coneRayFinset ω ↦ i (Φ.rayGenerator ρ.1)))) = Module.finrank ℝ V := by
    rw [finrank_span_eq_card hli, Fintype.card_coe, hfull]
  exact Module.Basis.mk hli (le_of_eq (Submodule.eq_top_of_finrank_eq hcard).symm)

/-- Evaluating `fullConeRayBasis` on `ρ ∈ ω(1)` recovers its primitive ray generator `i(v_ρ)`. -/
@[simp, grind =]
theorem fullConeRayBasis_apply (Φ : Fan i) {ω : Φ.cones} (hω : ω.1.IsSimplicial)
    (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) (ρ : Φ.coneRayFinset ω) :
    fullConeRayBasis Φ hω hfull ρ = i (Φ.rayGenerator ρ.1) := by
  simp [fullConeRayBasis]

/-- Dual coordinate functional `α_{ω, ρ} : V →ₗ[ℝ] ℝ` for `ρ ∈ Φ.Ray` relative to a
full-dimensional simplicial cone `ω` (`0` for `ρ ∉ ω(1)`). -/
noncomputable def dualConeCoord (Φ : Fan i) {ω : Φ.cones} (hω : ω.1.IsSimplicial)
    (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) (ρ : Φ.Ray) : V →ₗ[ℝ] ℝ :=
  if hρ : ρ ∈ Φ.coneRayFinset ω then
    (fullConeRayBasis Φ hω hfull).coord ⟨ρ, hρ⟩
  else 0

/-- Definitional unfolding of `dualConeCoord`. -/
theorem dualConeCoord_def (Φ : Fan i) {ω : Φ.cones} (hω : ω.1.IsSimplicial)
    (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) (ρ : Φ.Ray) :
    dualConeCoord Φ hω hfull ρ =
      if hρ : ρ ∈ Φ.coneRayFinset ω then
        (fullConeRayBasis Φ hω hfull).coord ⟨ρ, hρ⟩
      else 0 := (rfl)

/-- Outside `ω(1)`, the dual coordinate functional `dualConeCoord` vanishes. -/
@[simp, grind =]
theorem dualConeCoord_of_notMem (Φ : Fan i) {ω : Φ.cones} (hω : ω.1.IsSimplicial)
    (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) {ρ : Φ.Ray}
    (hρ : ρ ∉ Φ.coneRayFinset ω) :
    dualConeCoord Φ hω hfull ρ = 0 := by
  simp [dualConeCoord, hρ]

/-- Kronecker delta property of `dualConeCoord` on primitive ray generators of `ω`. -/
@[simp, grind =]
theorem dualConeCoord_apply_rayGenerator (Φ : Fan i) {ω : Φ.cones} (hω : ω.1.IsSimplicial)
    (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) {ρ ν : Φ.Ray}
    (hν : ν ∈ Φ.coneRayFinset ω) :
    dualConeCoord Φ hω hfull ρ (i (Φ.rayGenerator ν)) = if ρ = ν then 1 else 0 := by
  by_cases hρ : ρ ∈ Φ.coneRayFinset ω
  · rw [dualConeCoord_def, dite_eq_left hρ, ← fullConeRayBasis_apply Φ hω hfull ⟨ν, hν⟩,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : ρ = ν
    · subst h; simp
    · have hne : (⟨ν, hν⟩ : Φ.coneRayFinset ω) ≠ ⟨ρ, hρ⟩ := fun heq ↦
        h (congrArg Subtype.val heq).symm
      simp [h, hne]
  · have hne : ρ ≠ ν := fun h ↦ hρ (h ▸ hν)
    simp [dualConeCoord_of_notMem Φ hω hfull hρ, hne]

private theorem sum_dualConeCoord_smul (Φ : Fan i) {ω : Φ.cones} (hω : ω.1.IsSimplicial)
    (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) (x : V) :
    ∑ ρ ∈ Φ.coneRayFinset ω, (dualConeCoord Φ hω hfull ρ x) • i (Φ.rayGenerator ρ) = x := by
  classical
  let b := fullConeRayBasis Φ hω hfull
  have hsum := b.sum_repr x
  conv_rhs => rw [← hsum]
  rw [← Finset.sum_coe_sort (Φ.coneRayFinset ω)]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp only [dualConeCoord, ρ.2, ↓reduceDIte, Module.Basis.coord_apply]
  rw [fullConeRayBasis_apply]

/-- For any character `μ : N →+ ℤ`, `∑ ρ, μ(v_ρ) * α_{ω, ρ}(x) = μ_ℝ(x)`. -/
theorem sum_character_mul_dualConeCoord (Φ : Fan i) {ω : Φ.cones} (hω : ω.1.IsSimplicial)
    (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) (μ : N →+ ℤ) (x : V) :
    let _ := Fintype.ofFinite Φ.Ray
    ∑ ρ : Φ.Ray, (μ (Φ.rayGenerator ρ) : ℝ) * dualConeCoord Φ hω hfull ρ x =
      Φ.lattice.realCharacter μ x := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  have hsub : ∑ ρ : Φ.Ray, (μ (Φ.rayGenerator ρ) : ℝ) * dualConeCoord Φ hω hfull ρ x =
      ∑ ρ ∈ Φ.coneRayFinset ω, (μ (Φ.rayGenerator ρ) : ℝ) * dualConeCoord Φ hω hfull ρ x :=
    (Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦ by
      simp [dualConeCoord, hρ]).symm
  change ∑ ρ : Φ.Ray, (μ (Φ.rayGenerator ρ) : ℝ) * dualConeCoord Φ hω hfull ρ x = _
  rw [hsub]
  calc ∑ ρ ∈ Φ.coneRayFinset ω, (μ (Φ.rayGenerator ρ) : ℝ) * dualConeCoord Φ hω hfull ρ x
      = ∑ ρ ∈ Φ.coneRayFinset ω,
          dualConeCoord Φ hω hfull ρ x * Φ.lattice.realCharacter μ (i (Φ.rayGenerator ρ)) := by
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Φ.lattice.realCharacter_apply, mul_comm]
    _ = Φ.lattice.realCharacter μ
          (∑ ρ ∈ Φ.coneRayFinset ω, (dualConeCoord Φ hω hfull ρ x) • i (Φ.rayGenerator ρ)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul, smul_eq_mul]
    _ = Φ.lattice.realCharacter μ x := by rw [sum_dualConeCoord_smul Φ hω hfull x]

private theorem exists_codimOne_of_fullCone_sdiff {Φ : Fan i} (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {I ω : Φ.cones} (hIω : I ≤ ω) {ρ : Φ.Ray} (hρI : ρ ∉ Φ.coneRayFinset I) :
    ∃ η : Φ.cones, I ≤ η ∧ η ≤ ω ∧ Φ.coneRayFinset η = (Φ.coneRayFinset ω).erase ρ := by
  classical
  obtain ⟨η, hηω, hη_rays⟩ := exists_cone_coneRayFinset_eq_of_subset (hsim ω.1 ω.2)
    (Finset.erase_subset ρ (Φ.coneRayFinset ω))
  refine ⟨η, ?_, hηω, hη_rays⟩
  rw [← Φ.coneRayFinset_subset_iff, hη_rays]
  intro ν hν
  exact Finset.mem_erase.2 ⟨fun heq ↦ hρI (heq ▸ hν), (Φ.coneRayFinset_subset_iff).2 hIω hν⟩

private theorem dualConeCoord_eq_on_hyperplane (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) {η ω₁ ω₂ : Φ.cones}
    {ρ₁ ρ₂ : Φ.Ray} {μ₀ : N →+ ℤ}
    (hω₁ : ω₁.1.IsSimplicial) (hω₂ : ω₂.1.IsSimplicial)
    (hfull₁ : (Φ.coneRayFinset ω₁).card = Module.finrank ℝ V)
    (hfull₂ : (Φ.coneRayFinset ω₂).card = Module.finrank ℝ V)
    (hr₁ : Φ.coneRayFinset ω₁ = insert ρ₁ (Φ.coneRayFinset η))
    (hr₂ : Φ.coneRayFinset ω₂ = insert ρ₂ (Φ.coneRayFinset η))
    (hρ₁_not : ρ₁ ∉ Φ.coneRayFinset η) (hρ₂_not : ρ₂ ∉ Φ.coneRayFinset η)
    (hsurj : Function.Surjective μ₀) (hker : μ₀.ker = coneSublattice i η.1)
    {x : V} (hx : Φ.lattice.realCharacter μ₀ x = 0) :
    ∀ ν : Φ.Ray, dualConeCoord Φ hω₁ hfull₁ ν x = dualConeCoord Φ hω₂ hfull₂ ν x := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  have hμ₀_real : ∀ n : N, (Φ.lattice.realCharacter μ₀) (i n) = (μ₀ n : ℝ) :=
    fun n ↦ Φ.lattice.realCharacter_apply μ₀ n
  have hη_zero : ∀ ν ∈ Φ.coneRayFinset η, μ₀ (Φ.rayGenerator ν) = 0 := fun ν hν ↦ by
    rw [← AddMonoidHom.mem_ker, hker, mem_coneSublattice]
    exact Submodule.subset_span (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset η ν).1 hν))
  have hvanish : ∀ {ω : Φ.cones} (hω : ω.1.IsSimplicial)
      (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) {ρ : Φ.Ray},
      Φ.coneRayFinset ω = insert ρ (Φ.coneRayFinset η) → ρ ∉ Φ.coneRayFinset η →
      dualConeCoord Φ hω hfull ρ x = 0 ∧
        ∀ ν, ν ∉ Φ.coneRayFinset η → dualConeCoord Φ hω hfull ν x = 0 := by
    intro ω hω hfull ρ hr _
    have hμ_ne : μ₀ (Φ.rayGenerator ρ) ≠ 0 := by
      intro h0; let b := fullConeRayBasis Φ hω hfull
      have hf0 : Φ.lattice.realCharacter μ₀ = 0 := b.ext fun ν ↦ by
        rw [fullConeRayBasis_apply, LinearMap.zero_apply, hμ₀_real]
        rcases Finset.mem_insert.1 (hr ▸ ν.2 : ν.1 ∈ insert ρ (Φ.coneRayFinset η)) with heq | hν
        · rw [heq, h0, Int.cast_zero]
        · rw [hη_zero ν.1 hν, Int.cast_zero]
      obtain ⟨n₀, hn₀⟩ := hsurj 1
      have hbad := congrFun (congrArg DFunLike.coe hf0) (i n₀)
      simp [hμ₀_real, hn₀] at hbad
    have hsum_char := sum_character_mul_dualConeCoord Φ hω hfull μ₀ x
    dsimp only at hsum_char; rw [hx] at hsum_char
    have hsingle : (μ₀ (Φ.rayGenerator ρ) : ℝ) * dualConeCoord Φ hω hfull ρ x = 0 := by
      rw [← hsum_char, Finset.sum_eq_single ρ]
      · intro ν _ hne
        by_cases hν : ν ∈ Φ.coneRayFinset η
        · simp [hη_zero ν hν]
        · have hnot : ν ∉ Φ.coneRayFinset ω := by
            rw [hr, Finset.mem_insert]; exact not_or.2 ⟨hne, hν⟩
          simp [dualConeCoord, hnot]
      · intro habs; exact (habs (Finset.mem_univ ρ)).elim
    have hc0 : dualConeCoord Φ hω hfull ρ x = 0 :=
      (mul_eq_zero.1 hsingle).resolve_left (Int.cast_ne_zero.2 hμ_ne)
    refine ⟨hc0, fun ν hν ↦ ?_⟩
    by_cases hνρ : ν = ρ
    · exact hνρ ▸ hc0
    · have hnot : ν ∉ Φ.coneRayFinset ω := by rw [hr, Finset.mem_insert]; exact not_or.2 ⟨hνρ, hν⟩
      simp [dualConeCoord, hnot]
  obtain ⟨_, hzero₁⟩ := hvanish hω₁ hfull₁ hr₁ hρ₁_not
  obtain ⟨_, hzero₂⟩ := hvanish hω₂ hfull₂ hr₂ hρ₂_not
  have hrepr : ∀ {ω : Φ.cones} (hω : ω.1.IsSimplicial)
      (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V) {ρ : Φ.Ray},
      Φ.coneRayFinset ω = insert ρ (Φ.coneRayFinset η) → ρ ∉ Φ.coneRayFinset η →
      x = ∑ ν ∈ Φ.coneRayFinset η, (dualConeCoord Φ hω hfull ν x) • i (Φ.rayGenerator ν) := by
    intro ω hω hfull ρ hr hρ_not
    have hsum := sum_dualConeCoord_smul Φ hω hfull x
    conv_lhs => rw [← hsum]
    rw [hr, Finset.sum_insert hρ_not, (hvanish hω hfull hr hρ_not).1, zero_smul, zero_add]
  have heq_sum : ∑ ν ∈ Φ.coneRayFinset η,
        (dualConeCoord Φ hω₁ hfull₁ ν x) • i (Φ.rayGenerator ν) =
      ∑ ν ∈ Φ.coneRayFinset η,
        (dualConeCoord Φ hω₂ hfull₂ ν x) • i (Φ.rayGenerator ν) :=
    (hrepr hω₁ hfull₁ hr₁ hρ₁_not).symm.trans (hrepr hω₂ hfull₂ hr₂ hρ₂_not)
  have hcoeff := Φ.eq_of_sum_rayGenerator_eq (hsim η.1 η.2) heq_sum
  intro ν
  by_cases hν : ν ∈ Φ.coneRayFinset η
  · exact hcoeff ν hν
  · rw [hzero₁ ν hν, hzero₂ ν hν]

private theorem dualConeCoord_pos_eq_realCharacter_div (Φ : Fan i) {η ω : Φ.cones}
    {ρ : Φ.Ray} {μ₀ : N →+ ℤ}
    (hω : ω.1.IsSimplicial) (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V)
    (hr : Φ.coneRayFinset ω = insert ρ (Φ.coneRayFinset η))
    (hker : μ₀.ker = coneSublattice i η.1) (hμ_ne : μ₀ (Φ.rayGenerator ρ) ≠ 0) (x : V) :
    dualConeCoord Φ hω hfull ρ x =
      Φ.lattice.realCharacter μ₀ x / (μ₀ (Φ.rayGenerator ρ) : ℝ) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  have hη_zero : ∀ ν ∈ Φ.coneRayFinset η, μ₀ (Φ.rayGenerator ν) = 0 := fun ν hν ↦ by
    rw [← AddMonoidHom.mem_ker, hker, mem_coneSublattice]
    exact Submodule.subset_span (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset η ν).1 hν))
  have hsum := sum_character_mul_dualConeCoord Φ hω hfull μ₀ x
  dsimp only at hsum
  have hsingle : ∑ ν : Φ.Ray, (μ₀ (Φ.rayGenerator ν) : ℝ) * dualConeCoord Φ hω hfull ν x =
      (μ₀ (Φ.rayGenerator ρ) : ℝ) * dualConeCoord Φ hω hfull ρ x := by
    rw [Finset.sum_eq_single ρ]
    · intro ν _ hne
      by_cases hν : ν ∈ Φ.coneRayFinset η
      · simp [hη_zero ν hν]
      · have hnot : ν ∉ Φ.coneRayFinset ω := by rw [hr, Finset.mem_insert]; exact not_or.2 ⟨hne, hν⟩
        simp [dualConeCoord, hnot]
    · intro habs; exact (habs (Finset.mem_univ ρ)).elim
  rw [hsingle] at hsum
  exact eq_div_of_mul_eq (Int.cast_ne_zero.2 hμ_ne) (by rw [mul_comm, hsum])

private theorem eq_of_le_codimOne_same_sign {Φ : Fan i} (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {η ω₁ ω₂ : Φ.cones} {ρ₁ ρ₂ : Φ.Ray} {μ₀ : N →+ ℤ}
    (hη₁ : η ≤ ω₁) (hη₂ : η ≤ ω₂)
    (hfull₁ : (Φ.coneRayFinset ω₁).card = Module.finrank ℝ V)
    (hr₁ : Φ.coneRayFinset ω₁ = insert ρ₁ (Φ.coneRayFinset η))
    (hr₂ : Φ.coneRayFinset ω₂ = insert ρ₂ (Φ.coneRayFinset η))
    (hρ₁_not : ρ₁ ∉ Φ.coneRayFinset η)
    (hker : μ₀.ker = coneSublattice i η.1)
    (hsign : 0 < μ₀ (Φ.rayGenerator ρ₁) * μ₀ (Φ.rayGenerator ρ₂)) :
    ω₁ = ω₂ := by
  classical
  have hμ₀_real : ∀ n : N, (Φ.lattice.realCharacter μ₀) (i n) = (μ₀ n : ℝ) :=
    fun n ↦ Φ.lattice.realCharacter_apply μ₀ n
  have hμ₁_ne : μ₀ (Φ.rayGenerator ρ₁) ≠ 0 := fun h0 ↦ by simp [h0] at hsign
  have hμ₂_ne : μ₀ (Φ.rayGenerator ρ₂) ≠ 0 := fun h0 ↦ by simp [h0] at hsign
  have hμ₂_neR : (μ₀ (Φ.rayGenerator ρ₂) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hμ₂_ne
  let r : ℝ := (μ₀ (Φ.rayGenerator ρ₁) : ℝ) / (μ₀ (Φ.rayGenerator ρ₂) : ℝ)
  have hr_pos : 0 < r := by
    have hR : (0 : ℝ) < (μ₀ (Φ.rayGenerator ρ₁) : ℝ) * (μ₀ (Φ.rayGenerator ρ₂) : ℝ) := by
      exact_mod_cast hsign
    rcases lt_or_gt_of_ne hμ₂_neR with h2 | h2
    · exact div_pos_of_neg_of_neg (by nlinarith) h2
    · exact div_pos (by nlinarith) h2
  let y : V := i (Φ.rayGenerator ρ₁) - r • i (Φ.rayGenerator ρ₂)
  have hy_ker : Φ.lattice.realCharacter μ₀ y = 0 := by
    simp only [y, map_sub, map_smul, hμ₀_real, smul_eq_mul, r]
    rw [div_mul_cancel₀ _ hμ₂_neR, sub_self]
  let ω₁_sim := hsim ω₁.1 ω₁.2
  have hy_in_ray_span : ∃ c : Φ.Ray → ℝ,
      y = ∑ ν ∈ Φ.coneRayFinset η, c ν • i (Φ.rayGenerator ν) := by
    have hy_sum := sum_dualConeCoord_smul Φ ω₁_sim hfull₁ y
    have hc_ρ₁ : dualConeCoord Φ ω₁_sim hfull₁ ρ₁ y = 0 := by
      rw [dualConeCoord_pos_eq_realCharacter_div Φ ω₁_sim hfull₁ hr₁ hker hμ₁_ne y,
        hy_ker, zero_div]
    refine ⟨fun ν ↦ dualConeCoord Φ ω₁_sim hfull₁ ν y, ?_⟩
    conv_lhs => rw [← hy_sum, hr₁, Finset.sum_insert hρ₁_not, hc_ρ₁, zero_smul, zero_add]
  obtain ⟨c, hc⟩ := hy_in_ray_span
  let M : ℝ := 1 + ∑ ν ∈ Φ.coneRayFinset η, |c ν|
  have hM_pos : ∀ ν ∈ Φ.coneRayFinset η, 0 < M := fun _ _ ↦ by
    have : 0 ≤ ∑ ν' ∈ Φ.coneRayFinset η, |c ν'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [M]; linarith
  have hM_add_pos : ∀ ν ∈ Φ.coneRayFinset η, 0 ≤ M + c ν := fun ν hν ↦ by
    have hle : -c ν ≤ |c ν| := neg_le_abs _
    have hsum_le : |c ν| ≤ ∑ ν' ∈ Φ.coneRayFinset η, |c ν'| :=
      Finset.single_le_sum (f := fun ν' ↦ |c ν'|) (fun _ _ ↦ abs_nonneg _) hν
    dsimp [M]; linarith
  let z : V := i (Φ.rayGenerator ρ₁) + ∑ ν ∈ Φ.coneRayFinset η, M • i (Φ.rayGenerator ν)
  have hz_mem₁ : z ∈ ω₁.1 := by
    have h1 : i (Φ.rayGenerator ρ₁) ∈ ω₁.1 :=
      Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset ω₁ ρ₁).1 (by rw [hr₁]; simp))
    have h2 : ∑ ν ∈ Φ.coneRayFinset η, M • i (Φ.rayGenerator ν) ∈ ω₁.1 :=
      Submodule.sum_mem ω₁.1 fun ν hν ↦ ω₁.1.smul_mem (hM_pos ν hν).le
        (Φ.rayGenerator_mem_of_le (le_trans ((Φ.mem_coneRayFinset η ν).1 hν) hη₁))
    exact ω₁.1.add_mem h1 h2
  have hz_eq₂ : z = r • i (Φ.rayGenerator ρ₂) +
      ∑ ν ∈ Φ.coneRayFinset η, (M + c ν) • i (Φ.rayGenerator ν) := by
    have hy_eq : i (Φ.rayGenerator ρ₁) = r • i (Φ.rayGenerator ρ₂) + y := by dsimp [y]; abel
    have hsum_add : ∑ ν ∈ Φ.coneRayFinset η, M • i (Φ.rayGenerator ν) +
        ∑ ν ∈ Φ.coneRayFinset η, c ν • i (Φ.rayGenerator ν) =
        ∑ ν ∈ Φ.coneRayFinset η, (M + c ν) • i (Φ.rayGenerator ν) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ (add_smul M (c ν) _).symm
    calc z = (r • i (Φ.rayGenerator ρ₂) + y) +
            ∑ ν ∈ Φ.coneRayFinset η, M • i (Φ.rayGenerator ν) := by rw [← hy_eq]
      _ = r • i (Φ.rayGenerator ρ₂) +
            (∑ ν ∈ Φ.coneRayFinset η, M • i (Φ.rayGenerator ν) +
             ∑ ν ∈ Φ.coneRayFinset η, c ν • i (Φ.rayGenerator ν)) := by rw [hc]; abel
      _ = r • i (Φ.rayGenerator ρ₂) +
            ∑ ν ∈ Φ.coneRayFinset η, (M + c ν) • i (Φ.rayGenerator ν) := by rw [hsum_add]
  have hz_mem₂ : z ∈ ω₂.1 := by
    rw [hz_eq₂]
    have h1 : r • i (Φ.rayGenerator ρ₂) ∈ ω₂.1 := ω₂.1.smul_mem hr_pos.le
      (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset ω₂ ρ₂).1 (by rw [hr₂]; simp)))
    have h2 : ∑ ν ∈ Φ.coneRayFinset η, (M + c ν) • i (Φ.rayGenerator ν) ∈ ω₂.1 :=
      Submodule.sum_mem ω₂.1 fun ν hν ↦ ω₂.1.smul_mem (hM_add_pos ν hν)
        (Φ.rayGenerator_mem_of_le (le_trans ((Φ.mem_coneRayFinset η ν).1 hν) hη₂))
    exact ω₂.1.add_mem h1 h2
  have hface₁ : (ω₁ ⊓ ω₂).1.IsFaceOf ω₁.1 := Φ.inf_isFaceOf_left ω₁.2 ω₂.2
  have hface₂ : (ω₁ ⊓ ω₂).1.IsFaceOf ω₂.1 := by rw [inf_comm]; exact Φ.inf_isFaceOf_left ω₂.2 ω₁.2
  have hρ₁_inf : i (Φ.rayGenerator ρ₁) ∈ (ω₁ ⊓ ω₂).1 := by
    refine hface₁.2 (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset ω₁ ρ₁).1
      (by rw [hr₁]; simp))) (Submodule.sum_mem ω₁.1 fun ν hν ↦ ω₁.1.smul_mem (hM_pos ν hν).le
        (Φ.rayGenerator_mem_of_le (le_trans ((Φ.mem_coneRayFinset η ν).1 hν) hη₁)))
      zero_lt_one ?_
    rw [one_smul]; exact ⟨hz_mem₁, hz_mem₂⟩
  have hρ₂_inf : r • i (Φ.rayGenerator ρ₂) ∈ (ω₁ ⊓ ω₂).1 := by
    refine hface₂.2 (ω₂.1.smul_mem hr_pos.le (Φ.rayGenerator_mem_of_le
      ((Φ.mem_coneRayFinset ω₂ ρ₂).1 (by rw [hr₂]; simp))))
      (Submodule.sum_mem ω₂.1 fun ν hν ↦ ω₂.1.smul_mem (hM_add_pos ν hν)
        (Φ.rayGenerator_mem_of_le (le_trans ((Φ.mem_coneRayFinset η ν).1 hν) hη₂)))
      zero_lt_one ?_
    rw [one_smul, ← hz_eq₂]; exact ⟨hz_mem₁, hz_mem₂⟩
  have hρ₁_ω₂ : ρ₁.toCone ≤ ω₂ := by
    rw [← Subtype.coe_le_coe, Φ.toCone_eq_hull_rayGenerator ρ₁]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hρ₁_inf.2)
  have hρ₂_ω₁ : ρ₂.toCone ≤ ω₁ := by
    rw [← Subtype.coe_le_coe, Φ.toCone_eq_hull_rayGenerator ρ₂]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (by
      have h1 := ω₁.1.smul_mem (inv_pos.2 hr_pos).le hρ₂_inf.1
      rwa [inv_smul_smul₀ hr_pos.ne'] at h1))
  exact le_antisymm
    ((Φ.le_iff_forall_ray_le).2 fun ν hν ↦ by
      have hνm := (Φ.mem_coneRayFinset ω₁ ν).2 hν; rw [hr₁, Finset.mem_insert] at hνm
      rcases hνm with rfl | hνη
      · exact hρ₁_ω₂
      · exact le_trans ((Φ.mem_coneRayFinset η ν).1 hνη) hη₂)
    ((Φ.le_iff_forall_ray_le).2 fun ν hν ↦ by
      have hνm := (Φ.mem_coneRayFinset ω₂ ν).2 hν; rw [hr₂, Finset.mem_insert] at hνm
      rcases hνm with rfl | hνη
      · exact hρ₂_ω₁
      · exact le_trans ((Φ.mem_coneRayFinset η ν).1 hνη) hη₁)

/-- For a codimension-one interior cone `η` (`|η(1)| + 1 = dim V`),
`exists_two_maximal_of_isInteriorCone_codim_one` yields a unique pair `{ωp, ωm}` of maximal cones
containing `η`. -/
private theorem codimOne_two_maximal_unique [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {η : Φ.cones} (hη_int : Φ.IsInteriorCone η)
    (hη_codim : (Φ.coneRayFinset η).card + 1 = Module.finrank ℝ V) :
    ∃ (μ₀ : N →+ ℤ) (ωp ωm : Φ.cones) (ρp ρm : Φ.Ray),
      Function.Surjective μ₀ ∧ μ₀.ker = coneSublattice i η.1 ∧
      η ≤ ωp ∧ η ≤ ωm ∧
      Φ.coneRayFinset ωp = insert ρp (Φ.coneRayFinset η) ∧
      Φ.coneRayFinset ωm = insert ρm (Φ.coneRayFinset η) ∧
      0 < μ₀ (Φ.rayGenerator ρp) ∧ μ₀ (Φ.rayGenerator ρm) < 0 ∧
      ωp ≠ ωm ∧
      (∀ ω : Φ.cones, η ≤ ω → (Φ.coneRayFinset ω).card = Module.finrank ℝ V →
        ω = ωp ∨ ω = ωm) := by
  classical
  obtain ⟨μ₀, ωp, ωm, ρp, ρm, hsurj, hker, hηp, hηm, hrp, hrm, hpos, hneg⟩ :=
    Φ.exists_two_maximal_of_isInteriorCone_codim_one hsim hη_int hη_codim
  have hη_zero : ∀ ν ∈ Φ.coneRayFinset η, μ₀ (Φ.rayGenerator ν) = 0 := fun ν hν ↦ by
    rw [← AddMonoidHom.mem_ker, hker, mem_coneSublattice]
    exact Submodule.subset_span (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset η ν).1 hν))
  have hρp_not : ρp ∉ Φ.coneRayFinset η := fun h ↦ by simp [hη_zero ρp h] at hpos
  have hρm_not : ρm ∉ Φ.coneRayFinset η := fun h ↦ by simp [hη_zero ρm h] at hneg
  have hne_pm : ωp ≠ ωm := fun heq ↦ by
    have hρp_mem : ρp ∈ Φ.coneRayFinset ωm := by rw [← heq, hrp]; exact Finset.mem_insert_self _ _
    rw [hrm, Finset.mem_insert] at hρp_mem
    rcases hρp_mem with rfl | hη_mem
    · linarith
    · simp [hη_zero ρp hη_mem] at hpos
  refine ⟨μ₀, ωp, ωm, ρp, ρm, hsurj, hker, hηp, hηm, hrp, hrm, hpos, hneg, hne_pm, ?_⟩
  intro ω hηω hfullω
  have hsub : Φ.coneRayFinset η ⊆ Φ.coneRayFinset ω := (Φ.coneRayFinset_subset_iff).2 hηω
  have hdiff_card : (Φ.coneRayFinset ω \ Φ.coneRayFinset η).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hfullω, ← hη_codim]; omega
  obtain ⟨ρ, hρ_eq⟩ := Finset.card_eq_one.1 hdiff_card
  have hρ_not : ρ ∉ Φ.coneRayFinset η := by
    have hmem : ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset η := by rw [hρ_eq]; simp
    exact (Finset.mem_sdiff.1 hmem).2
  have hω_ins : Φ.coneRayFinset ω = insert ρ (Φ.coneRayFinset η) := by
    rw [← Finset.sdiff_union_of_subset hsub, hρ_eq, Finset.singleton_union]
  have hμρ_ne : μ₀ (Φ.rayGenerator ρ) ≠ 0 := by
    intro h0; let b := fullConeRayBasis Φ (hsim ω.1 ω.2) hfullω
    have hμ₀_real : ∀ n : N, (Φ.lattice.realCharacter μ₀) (i n) = (μ₀ n : ℝ) :=
      fun n ↦ Φ.lattice.realCharacter_apply μ₀ n
    have hf0 : Φ.lattice.realCharacter μ₀ = 0 := b.ext fun ν ↦ by
      rw [fullConeRayBasis_apply, LinearMap.zero_apply, hμ₀_real]
      rcases Finset.mem_insert.1 (hω_ins ▸ ν.2 : ν.1 ∈ insert ρ (Φ.coneRayFinset η)) with heq | hν
      · rw [heq, h0, Int.cast_zero]
      · rw [hη_zero ν.1 hν, Int.cast_zero]
    obtain ⟨n₀, hn₀⟩ := hsurj 1
    have hbad := congrFun (congrArg DFunLike.coe hf0) (i n₀)
    simp [hμ₀_real, hn₀] at hbad
  rcases lt_or_gt_of_ne hμρ_ne with hρ_neg | hρ_pos
  · right
    exact eq_of_le_codimOne_same_sign hsim hηω hηm hfullω hω_ins hrm hρ_not hker
      (mul_pos_of_neg_of_neg hρ_neg hneg)
  · left
    exact eq_of_le_codimOne_same_sign hsim hηω hηp hfullω hω_ins hrp hρ_not hker
      (mul_pos hρ_pos hpos)

/-- Avoiding any finite family of nonzero real linear functionals on `V`. -/
theorem exists_forall_ne_zero_of_ne_zero {ι : Type*} [Finite ι]
    (f : ι → (V →ₗ[ℝ] ℝ)) (hf : ∀ a, f a ≠ 0) : ∃ x : V, ∀ a, f a x ≠ 0 := by
  classical
  cases nonempty_fintype ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let v : Fin (Fintype.card ι) → V := fun k ↦ Classical.choose (DFunLike.ne_iff.1 (hf (e.symm k)))
  have hv : ∀ k : Fin (Fintype.card ι), f (e.symm k) (v k) ≠ 0 := fun k ↦
    Classical.choose_spec (DFunLike.ne_iff.1 (hf (e.symm k)))
  let poly : ι → Polynomial ℝ := fun a ↦
    ∑ k : Fin (Fintype.card ι), Polynomial.C (f a (v k)) * Polynomial.X ^ (k : ℕ)
  have hpoly_ne : ∀ a : ι, poly a ≠ 0 := fun a h0 ↦ by
    have hcoeff : (poly a).coeff (e a : ℕ) = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc : (poly a).coeff (e a : ℕ) = f a (v (e a)) := by
      simp only [poly]
      change (Polynomial.lcoeff ℝ (e a : ℕ))
          (∑ k : Fin (Fintype.card ι), Polynomial.C (f a (v k)) * Polynomial.X ^ (k : ℕ)) = _
      rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (e a)]
      · simp
      · intro k _ hne; have hne' : (k : ℕ) ≠ (e a : ℕ) := Fin.val_ne_of_ne hne
        rw [ite_eq_right fun h ↦ absurd h hne'.symm]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    rw [hc] at hcoeff
    exact (by simpa using hv (e a) : f a (v (e a)) ≠ 0) hcoeff
  let P : Polynomial ℝ := ∏ a : ι, poly a
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ ↦ hpoly_ne a
  obtain ⟨t, ht⟩ : ∃ t : ℝ, P.eval t ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : Set.univ ⊆ (P.roots.toFinset : Set ℝ) := fun r _ ↦ by
      simp [Polynomial.mem_roots hP_ne, hall r]
    exact (Set.infinite_univ (α := ℝ)).mono hsub (Finset.finite_toSet _)
  refine ⟨∑ k : Fin (Fintype.card ι), (t ^ (k : ℕ)) • v k, fun a hfa0 ↦ ?_⟩
  have hval : (poly a).eval t = 0 := by
    change (Polynomial.evalRingHom t) (poly a) = 0
    simp only [poly, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    simpa [map_sum, map_smul, smul_eq_mul, mul_comm] using hfa0
  have hP0 : P.eval t = 0 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ a) hval
  exact ht hP0

/-- Equivariant Brion evaluation functional on `SectorPoly hsim γ` at a cone `I` and parameter
`ξ : V`. -/
noncomputable def brionHomEval (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.cones) (ξ : V) (P : Φ.SectorPoly hsim γ) : ℂ :=
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  have _ := Classical.decPred
    (fun ω : Φ.cones ↦ I ≤ ω ∧ (Φ.coneRayFinset ω).card = Module.finrank ℝ V)
  ∑ ω ∈ Finset.univ.filter
      (fun ω : Φ.cones ↦ I ≤ ω ∧ (Φ.coneRayFinset ω).card = Module.finrank ℝ V),
    if hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V then
      let evω : Φ.SectorPoly hsim γ →ₐ[ℂ] ℂ := MvPolynomial.aeval fun ρ ↦
        (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)
      let den : ℂ := ∏ ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I,
        (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ : ℂ)
      ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹) * (evω P / den)
    else 0

/-- Definitional unfolding of `brionHomEval`. -/
theorem brionHomEval_def (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (I : Φ.cones) (ξ : V) (P : Φ.SectorPoly hsim γ) :
    brionHomEval Φ hsim γ I ξ P =
      let _ := Fintype.ofFinite Φ.cones
      let _ := Fintype.ofFinite Φ.Ray
      have _ := Classical.decPred
        (fun ω : Φ.cones ↦ I ≤ ω ∧ (Φ.coneRayFinset ω).card = Module.finrank ℝ V)
      ∑ ω ∈ Finset.univ.filter
          (fun ω : Φ.cones ↦ I ≤ ω ∧ (Φ.coneRayFinset ω).card = Module.finrank ℝ V),
        if hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V then
          let evω : Φ.SectorPoly hsim γ →ₐ[ℂ] ℂ := MvPolynomial.aeval fun ρ ↦
            (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)
          let den : ℂ := ∏ ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I,
            (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ : ℂ)
          ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹) * (evω P / den)
        else 0 := (rfl)

/-- Equivariant Brion localization vanishes identically on homogeneous polynomials of degree
strictly less than `dim V - |I(1)|` whenever `I` is an interior cone containing `σ(γ)`. -/
theorem brionHomEval_eq_zero_of_isHomogeneous [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {I : Φ.cones} (hτI : γ.minCone hsim ≤ I) (hI_int : Φ.IsInteriorCone I)
    {P : Φ.SectorPoly hsim γ} {k : ℕ} (hP : P.IsHomogeneous k)
    (hk : k < Module.finrank ℝ V - (Φ.coneRayFinset I).card)
    {ξ : V} (hξ : ∀ (ω : Φ.cones) (hfull : (Φ.coneRayFinset ω).card = Module.finrank ℝ V)
      (ρ : Φ.Ray), ρ ∈ Φ.coneRayFinset ω → dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ ≠ 0) :
    brionHomEval Φ hsim γ I ξ P = 0 := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let _ := Fintype.ofFinite Φ.Ray
  let d := Module.finrank ℝ V
  let rI := d - (Φ.coneRayFinset I).card
  have hI_full : (Φ.coneRayFinset I).card ≠ d := fun h ↦ by
    have : rI = 0 := Nat.sub_eq_zero_of_le h.symm.le
    omega
  let W : Finset Φ.cones := Finset.univ.filter fun η : Φ.cones ↦
    I ≤ η ∧ (Φ.coneRayFinset η).card + 1 = d
  let wallData : ∀ η ∈ W, _ := fun η hη ↦
    let hη_mem := Finset.mem_filter.1 hη
    codimOne_two_maximal_unique Φ hsim (hI_int.mono hη_mem.2.1) hη_mem.2.2
  let μWall : Φ.cones → (N →+ ℤ) := fun η ↦
    if hη : η ∈ W then (wallData η hη).choose else 0
  let lWall : Φ.cones → (V →ₗ[ℝ] ℝ) := fun η ↦ Φ.lattice.realCharacter (μWall η)
  have hlWall_ne : ∀ η ∈ W, lWall η ≠ 0 := fun η hη h0 ↦ by
    obtain ⟨_, _, _, _, hsurj, _⟩ := (wallData η hη).choose_spec
    obtain ⟨n₀, hn₀⟩ := hsurj 1
    have hbad := congrFun (congrArg DFunLike.coe h0) (i n₀)
    have hreal : Φ.lattice.realCharacter (μWall η) (i n₀) = (μWall η n₀ : ℝ) :=
      Φ.lattice.realCharacter_apply _ _
    simp only [lWall, μWall, dite_eq_left hη] at hbad hreal
    rw [hbad, LinearMap.zero_apply] at hreal
    have hn1 : ((wallData η hη).choose n₀ : ℝ) = 1 := by exact_mod_cast hn₀
    linarith
  have hlWall_ξ : ∀ η ∈ W, lWall η ξ ≠ 0 := fun η hη h0 ↦ by
    obtain ⟨ωp, _, ρp, _, _, hker, _, _, hrp, _, hpos, _⟩ := (wallData η hη).choose_spec
    let μ₀ := (wallData η hη).choose
    have hρp_not : ρp ∉ Φ.coneRayFinset η := fun h ↦ by
      have h0' : μ₀ (Φ.rayGenerator ρp) = 0 := by
        rw [← AddMonoidHom.mem_ker, hker, mem_coneSublattice]
        exact Submodule.subset_span (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset η ρp).1 h))
      linarith
    have hfullp : (Φ.coneRayFinset ωp).card = d := by
      rw [hrp, Finset.card_insert_of_notMem hρp_not]; exact (Finset.mem_filter.1 hη).2.2
    have hcoord_eq := dualConeCoord_pos_eq_realCharacter_div Φ (hsim ωp.1 ωp.2) hfullp hrp hker
      hpos.ne' ξ
    have hne0 := hξ ωp hfullp ρp (by rw [hrp]; exact Finset.mem_insert_self _ _)
    have hl_eq : lWall η ξ = Φ.lattice.realCharacter μ₀ ξ := by
      dsimp only [lWall, μWall]; rw [dite_eq_left hη]
    rw [← hl_eq, h0, zero_div] at hcoord_eq
    exact hne0 hcoord_eq
  let pairs : Finset (Φ.cones × Φ.cones) :=
    (W.product W).filter fun p ↦ lWall p.1 ξ • lWall p.2 - lWall p.2 ξ • lWall p.1 ≠ 0
  let conds : Finset (V →ₗ[ℝ] ℝ) := (W.image lWall) ∪
    (pairs.image fun p ↦ lWall p.1 ξ • lWall p.2 - lWall p.2 ξ • lWall p.1)
  have hconds : ∀ f : conds, f.1 ≠ 0 := by
    rintro ⟨f, hf⟩; rcases Finset.mem_union.1 hf with hf1 | hf2
    · obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hf1; exact hlWall_ne η hη
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf2; exact (Finset.mem_filter.1 hp).2
  obtain ⟨v, hv⟩ := exists_forall_ne_zero_of_ne_zero (V := V) (fun f : conds ↦ f.1) hconds
  have hv_wall : ∀ η ∈ W, lWall η v ≠ 0 := fun η hη ↦
    hv ⟨lWall η, Finset.mem_union_left _ (Finset.mem_image.2 ⟨η, hη, rfl⟩)⟩
  have hv_pair : ∀ η₁ ∈ W, ∀ η₂ ∈ W,
      lWall η₁ ξ • lWall η₂ - lWall η₂ ξ • lWall η₁ ≠ 0 →
      (lWall η₁ ξ * lWall η₂ v - lWall η₂ ξ * lWall η₁ v) ≠ 0 := fun η₁ h₁ η₂ h₂ hne ↦ by
    have hmem : (lWall η₁ ξ • lWall η₂ - lWall η₂ ξ • lWall η₁) ∈ conds :=
      Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(η₁, η₂), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h₁, h₂⟩, hne⟩, rfl⟩)
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using hv ⟨_, hmem⟩
  let root : Φ.cones → ℝ := fun η ↦ -(lWall η ξ / lWall η v)
  let Rroots : Finset ℝ := W.image root
  let D : Polynomial ℂ := ∏ t ∈ Rroots, (Polynomial.X - Polynomial.C (t : ℂ))
  -- For any maximal cone `ω ≥ I` and ray `ρ ∈ ω \ I`, `η(ω, ρ)` is the unique codimension-1 face
  -- in `W`, and `dualConeCoord ω ρ (ξ + X v) = c * (X - root η)`.
  let wallOf : ∀ (ω : Φ.cones) (_ : I ≤ ω) (_ : (Φ.coneRayFinset ω).card = d)
      (ρ : Φ.Ray) (_ : ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I), Φ.cones :=
    fun ω hIω _ ρ hρ ↦
      (exists_codimOne_of_fullCone_sdiff hsim hIω (Finset.mem_sdiff.1 hρ).2).choose
  have wallOf_mem : ∀ ω hIω hfull ρ hρ, wallOf ω hIω hfull ρ hρ ∈ W := fun ω hIω hfull ρ hρ ↦ by
    obtain ⟨hIη, hηω, hη_rays⟩ :=
      (exists_codimOne_of_fullCone_sdiff hsim hIω (Finset.mem_sdiff.1 hρ).2).choose_spec
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hIη, ?_⟩
    have hρω : ρ ∈ Φ.coneRayFinset ω := (Finset.mem_sdiff.1 hρ).1
    rw [hη_rays, Finset.card_erase_of_mem hρω, hfull]
    have hpos_d : 0 < d := hfull ▸ Finset.card_pos.2 ⟨ρ, hρω⟩
    omega
  have hwall_char_ne : ∀ (ω : Φ.cones) (hIω : I ≤ ω) (hfull : (Φ.coneRayFinset ω).card = d)
      (ρ : Φ.Ray) (hρ : ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I),
      let η := wallOf ω hIω hfull ρ hρ
      μWall η (Φ.rayGenerator ρ) ≠ 0 := by
    intro ω hIω hfull ρ hρ η h0
    have hηW : η ∈ W := wallOf_mem ω hIω hfull ρ hρ
    have hspec := (exists_codimOne_of_fullCone_sdiff hsim hIω (Finset.mem_sdiff.1 hρ).2).choose_spec
    obtain ⟨_, _, _, _, _, hker_eq, _⟩ := (wallData η hηW).choose_spec
    have hμ_eq : μWall η = (wallData η hηW).choose := by
      dsimp only [μWall]; rw [dite_eq_left hηW]
    let b := fullConeRayBasis Φ (hsim ω.1 ω.2) hfull
    refine hlWall_ne η hηW (b.ext fun ν ↦ ?_)
    rw [LinearMap.zero_apply, fullConeRayBasis_apply, show lWall η (i (Φ.rayGenerator ν.1)) =
      (μWall η (Φ.rayGenerator ν.1) : ℝ) from Φ.lattice.realCharacter_apply _ _]
    by_cases hν : ν.1 = ρ
    · rw [hν, h0, Int.cast_zero]
    · have hνη : ν.1 ∈ Φ.coneRayFinset η := by
        rw [hspec.2.2]; exact Finset.mem_erase.2 ⟨hν, ν.2⟩
      have h0ν : μWall η (Φ.rayGenerator ν.1) = 0 := by
        rw [hμ_eq, ← AddMonoidHom.mem_ker, hker_eq, mem_coneSublattice]
        exact Submodule.subset_span (Φ.rayGenerator_mem_of_le
          ((Φ.mem_coneRayFinset η ν.1).1 hνη))
      rw [h0ν, Int.cast_zero]
  have wallOf_injective : ∀ ω hIω hfull,
      Set.InjOn (fun ρ : {ρ // ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I} ↦
        root (wallOf ω hIω hfull ρ.1 ρ.2)) Set.univ := by
    rintro ω hIω hfull ⟨ρ₁, hρ₁⟩ _ ⟨ρ₂, hρ₂⟩ _ heq
    by_contra hne
    have hρne : ρ₁ ≠ ρ₂ := fun h ↦ hne (Subtype.ext h)
    let η₁ := wallOf ω hIω hfull ρ₁ hρ₁
    let η₂ := wallOf ω hIω hfull ρ₂ hρ₂
    have hη₁W : η₁ ∈ W := wallOf_mem ω hIω hfull ρ₁ hρ₁
    have hη₂W : η₂ ∈ W := wallOf_mem ω hIω hfull ρ₂ hρ₂
    have hprop : lWall η₁ ξ • lWall η₂ - lWall η₂ ξ • lWall η₁ ≠ 0 := by
      intro h0
      have hspec₁ :=
        (exists_codimOne_of_fullCone_sdiff hsim hIω (Finset.mem_sdiff.1 hρ₁).2).choose_spec
      have hρ₂_in_η₁ : ρ₂ ∈ Φ.coneRayFinset η₁ := by
        rw [hspec₁.2.2]; exact Finset.mem_erase.2 ⟨hρne.symm, (Finset.mem_sdiff.1 hρ₂).1⟩
      obtain ⟨_, _, _, _, _, hker₁_eq, _⟩ := (wallData η₁ hη₁W).choose_spec
      have hμ₁_eq : μWall η₁ = (wallData η₁ hη₁W).choose := by
        dsimp only [μWall]; rw [dite_eq_left hη₁W]
      have hker₁ : μWall η₁ (Φ.rayGenerator ρ₂) = 0 := by
        rw [hμ₁_eq, ← AddMonoidHom.mem_ker, hker₁_eq, mem_coneSublattice]
        exact Submodule.subset_span (Φ.rayGenerator_mem_of_le
          ((Φ.mem_coneRayFinset η₁ ρ₂).1 hρ₂_in_η₁))
      have hne₂ : μWall η₂ (Φ.rayGenerator ρ₂) ≠ 0 := hwall_char_ne ω hIω hfull ρ₂ hρ₂
      have heval := congrFun (congrArg DFunLike.coe h0) (i (Φ.rayGenerator ρ₂))
      have hr₁_eq : lWall η₁ (i (Φ.rayGenerator ρ₂)) = 0 := by
        simpa [lWall, Φ.lattice.realCharacter_apply] using hker₁
      have hr₂_eq : lWall η₂ (i (Φ.rayGenerator ρ₂)) = (μWall η₂ (Φ.rayGenerator ρ₂) : ℝ) :=
        Φ.lattice.realCharacter_apply _ _
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
        hr₁_eq, hr₂_eq, mul_zero, sub_zero, mul_eq_zero] at heval
      rcases heval with hbad | hbad
      · exact hlWall_ξ η₁ hη₁W hbad
      · exact hne₂ (Int.cast_eq_zero.1 hbad)
    have hv_neq := hv_pair η₁ hη₁W η₂ hη₂W hprop
    have hdiv_eq : -(lWall η₁ ξ / lWall η₁ v) = -(lWall η₂ ξ / lWall η₂ v) := heq
    have h2 := hv_wall η₁ hη₁W
    have h3 := hv_wall η₂ hη₂W
    have hcross : lWall η₁ ξ * lWall η₂ v - lWall η₂ ξ * lWall η₁ v = 0 := by
      have : lWall η₁ ξ / lWall η₁ v = lWall η₂ ξ / lWall η₂ v := by linarith
      field_simp [h2, h3] at this; linarith
    exact hv_neq hcross
  let maxCones : Finset Φ.cones := Finset.univ.filter
    (fun ω : Φ.cones ↦ I ≤ ω ∧ (Φ.coneRayFinset ω).card = d)
  let polyCoord : ∀ (ω : Φ.cones), (Φ.coneRayFinset ω).card = d →
      Φ.Ray → Polynomial ℂ := fun ω hfull ρ ↦
    Polynomial.C (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ : ℂ) +
      Polynomial.C (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ v : ℂ) * Polynomial.X
  let polyFactor : ∀ (ω : Φ.cones) (hIω : I ≤ ω) (hfull : (Φ.coneRayFinset ω).card = d),
      Polynomial ℂ := fun ω hIω hfull ↦
    let S : Finset ℝ := (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach.image
      fun ρ ↦ root (wallOf ω hIω hfull ρ.1 ρ.2)
    ∏ t ∈ Rroots \ S, (Polynomial.X - Polynomial.C (t : ℂ))
  let slope : ∀ (ω : Φ.cones) (hIω : I ≤ ω) (hfull : (Φ.coneRayFinset ω).card = d)
      (ρ : Φ.Ray), ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I → ℂ :=
    fun ω hIω hfull ρ _ ↦
      ((dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ v : ℂ))
  have hpolyCoord_fac : ∀ ω hIω hfull ρ (hρ : ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I),
      polyCoord ω hfull ρ = Polynomial.C (slope ω hIω hfull ρ hρ) *
        (Polynomial.X - Polynomial.C (root (wallOf ω hIω hfull ρ hρ) : ℂ)) := by
    intro ω hIω hfull ρ hρ
    let η := wallOf ω hIω hfull ρ hρ
    have hηW : η ∈ W := wallOf_mem ω hIω hfull ρ hρ
    have hspec := (exists_codimOne_of_fullCone_sdiff hsim hIω (Finset.mem_sdiff.1 hρ).2).choose_spec
    have hω_ins : Φ.coneRayFinset ω = insert ρ (Φ.coneRayFinset η) := by
      rw [hspec.2.2, Finset.insert_erase (Finset.mem_sdiff.1 hρ).1]
    obtain ⟨_, _, _, _, _, hker_eq, _⟩ := (wallData η hηW).choose_spec
    have hμ_eq : μWall η = (wallData η hηW).choose := by
      dsimp only [μWall]; rw [dite_eq_left hηW]
    have hμρ_ne : μWall η (Φ.rayGenerator ρ) ≠ 0 := hwall_char_ne ω hIω hfull ρ hρ
    have hcoord_ξ := dualConeCoord_pos_eq_realCharacter_div Φ (hsim ω.1 ω.2) hfull hω_ins
      (hμ_eq ▸ hker_eq) hμρ_ne ξ
    have hcoord_v := dualConeCoord_pos_eq_realCharacter_div Φ (hsim ω.1 ω.2) hfull hω_ins
      (hμ_eq ▸ hker_eq) hμρ_ne v
    have hμ_neR : (μWall η (Φ.rayGenerator ρ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hμρ_ne
    have hslope_ne : dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ v ≠ 0 := by
      rw [hcoord_v]; exact div_ne_zero (hv_wall η hηW) hμ_neR
    have hratio : dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ /
        dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ v = -root η := by
      rw [hcoord_ξ, hcoord_v, div_div_div_cancel_right₀ hμ_neR]; simp [root, lWall]
    apply AddMonoidAlgebra.ext; ext n
    rcases n with _ | _ | n
    · have h1 : (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ v : ℂ) * (-(root η : ℂ)) =
          (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ : ℂ) := by
        have h1R : dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ v * (-root η) =
            dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ := by
          rw [← hratio, mul_div_cancel₀ _ hslope_ne]
        exact_mod_cast h1R
      simp only [polyCoord, slope, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero, add_zero,
        Polynomial.coeff_sub, zero_sub, mul_neg]
      exact (by simpa [mul_neg] using h1.symm)
    · simp [polyCoord, slope]
    · simp [polyCoord, slope, Polynomial.coeff_X_of_ne_one (by omega : n + 2 ≠ 1)]
  let S_of : ∀ (ω : Φ.cones) (hIω : I ≤ ω) (hfull : (Φ.coneRayFinset ω).card = d),
      Finset ℝ := fun ω hIω hfull ↦
    (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach.image fun ρ ↦
      root (wallOf ω hIω hfull ρ.1 ρ.2)
  let evPoly : ∀ (ω : Φ.cones) (hfull : (Φ.coneRayFinset ω).card = d),
      Φ.SectorPoly hsim γ →ₐ[ℂ] Polynomial ℂ := fun ω hfull ↦
    MvPolynomial.aeval fun ρ ↦ polyCoord ω hfull ρ.1
  let termPoly : Φ.cones → Polynomial ℂ := fun ω ↦
    if h : I ≤ ω ∧ (Φ.coneRayFinset ω).card = d then
      let cω : ℂ := ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹) *
        (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
          (slope ω h.1 h.2 ρ.1 ρ.2)⁻¹)
      Polynomial.C cω * (evPoly ω h.2 P) * polyFactor ω h.1 h.2
    else 0
  let F : Polynomial ℂ := ∑ ω ∈ maxCones, termPoly ω
  have hS_sub : ∀ ω hIω hfull, S_of ω hIω hfull ⊆ Rroots := fun ω hIω hfull t ht ↦ by
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_image.2 ⟨wallOf ω hIω hfull ρ.1 ρ.2, wallOf_mem ω hIω hfull ρ.1 ρ.2, rfl⟩
  have hS_card : ∀ ω hIω hfull, (S_of ω hIω hfull).card = rI := fun ω hIω hfull ↦ by
    dsimp [S_of]
    rw [Finset.card_image_of_injOn (fun x _ y _ hxy ↦
          wallOf_injective ω hIω hfull (Set.mem_univ _) (Set.mem_univ _) hxy),
      Finset.card_attach, Finset.card_sdiff_of_subset ((Φ.coneRayFinset_subset_iff).2 hIω), hfull]
  have hslope_ne : ∀ ω hIω hfull ρ (hρ : ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I),
      slope ω hIω hfull ρ hρ ≠ 0 := by
    intro ω hIω hfull ρ hρ
    let η := wallOf ω hIω hfull ρ hρ
    have hηW : η ∈ W := wallOf_mem ω hIω hfull ρ hρ
    have hspec := (exists_codimOne_of_fullCone_sdiff hsim hIω (Finset.mem_sdiff.1 hρ).2).choose_spec
    have hω_ins : Φ.coneRayFinset ω = insert ρ (Φ.coneRayFinset η) := by
      rw [hspec.2.2, Finset.insert_erase (Finset.mem_sdiff.1 hρ).1]
    obtain ⟨_, _, _, _, _, hker_eq, _⟩ := (wallData η hηW).choose_spec
    have hμ_eq : μWall η = (wallData η hηW).choose := by
      dsimp only [μWall]; rw [dite_eq_left hηW]
    have hμρ_ne : μWall η (Φ.rayGenerator ρ) ≠ 0 := hwall_char_ne ω hIω hfull ρ hρ
    have hcoord_v := dualConeCoord_pos_eq_realCharacter_div Φ (hsim ω.1 ω.2) hfull hω_ins
      (hμ_eq ▸ hker_eq) hμρ_ne v
    have hneR : dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ v ≠ 0 := by
      rw [hcoord_v]; exact div_ne_zero (hv_wall η hηW) (Int.cast_ne_zero.2 hμρ_ne)
    exact Complex.ofReal_ne_zero.2 hneR
  -- Step 1: `F.eval 0 = D.eval 0 * brionHomEval Φ hsim γ I ξ P` and `D.eval 0 ≠ 0`.
  have hD0_ne : D.eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun t ht ↦ ?_
    obtain ⟨η, hηW, rfl⟩ := Finset.mem_image.1 ht
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
    rw [Complex.ofReal_ne_zero]
    simp only [root, neg_ne_zero]
    exact div_ne_zero (hlWall_ξ η hηW) (hv_wall η hηW)
  have hF0 : F.eval 0 = D.eval 0 * brionHomEval Φ hsim γ I ξ P := by
    rw [brionHomEval]
    dsimp only
    rw [Finset.mul_sum]
    have hF_sum : (∑ ω ∈ maxCones, termPoly ω).eval 0 =
        ∑ ω ∈ maxCones, (termPoly ω).eval 0 := by
      change (Polynomial.evalRingHom 0) (∑ ω ∈ maxCones, termPoly ω) = _
      rw [map_sum]; rfl
    rw [show F = ∑ ω ∈ maxCones, termPoly ω from rfl, hF_sum]
    have hfilt : maxCones = @Finset.filter Φ.cones
        (fun ω ↦ I ≤ ω ∧ (Φ.coneRayFinset ω).card = d)
        (Classical.decPred _) Finset.univ := by
      refine Finset.ext fun ω ↦ ?_
      simp only [maxCones, d, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hωm := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hω |>.2
    have hIω : I ≤ ω := hωm.1
    have hfull : (Φ.coneRayFinset ω).card = d := hωm.2
    have hterm_val : termPoly ω =
        Polynomial.C (((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹) *
          (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
            (slope ω hIω hfull ρ.1 ρ.2)⁻¹)) * (evPoly ω hfull P) * polyFactor ω hIω hfull := by
      dsimp only [termPoly]; rw [dite_eq_left hωm]
    have hbrion_val : (if hfull' : (Φ.coneRayFinset ω).card = Module.finrank ℝ V then
          ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹) *
            ((MvPolynomial.aeval fun ρ : Φ.sectorLinkRays hsim γ ↦
              (dualConeCoord Φ (hsim ω.1 ω.2) hfull' ρ.1 ξ : ℂ)) P /
              ∏ ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I,
                (dualConeCoord Φ (hsim ω.1 ω.2) hfull' ρ ξ : ℂ))
        else 0) =
        ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹) *
          ((MvPolynomial.aeval fun ρ : Φ.sectorLinkRays hsim γ ↦
            (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) P /
            ∏ ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I,
              (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ : ℂ)) :=
      dite_eq_left hfull
    rw [hterm_val, hbrion_val, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    have hev0 : (evPoly ω hfull P).eval 0 =
        MvPolynomial.aeval (fun ρ : Φ.sectorLinkRays hsim γ ↦
          (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) P := by
      let ev0 : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval 0
      change ev0 (evPoly ω hfull P) = _
      rw [← AlgHom.comp_apply]
      congr 1; ext ρ; simp [ev0, evPoly, polyCoord]
    have hfac_prod : (polyFactor ω hIω hfull).eval 0 *
        ∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
          (0 - (root (wallOf ω hIω hfull ρ.1 ρ.2) : ℂ)) = D.eval 0 := by
      have hS_prod : (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
            (0 - (root (wallOf ω hIω hfull ρ.1 ρ.2) : ℂ))) =
          ∏ t ∈ S_of ω hIω hfull, (0 - (t : ℂ)) :=
        (Finset.prod_image (f := fun t : ℝ ↦ (0 : ℂ) - (t : ℂ))
          (s := (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach)
          (g := fun ρ ↦ root (wallOf ω hIω hfull ρ.1 ρ.2))
          (fun x _ y _ hxy ↦
            wallOf_injective ω hIω hfull (Set.mem_univ _) (Set.mem_univ _) hxy)).symm
      have hpf_eval : (polyFactor ω hIω hfull).eval 0 =
          ∏ t ∈ Rroots \ S_of ω hIω hfull, (0 - (t : ℂ)) := by
        dsimp only [polyFactor, S_of]
        rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun t _ ↦ by simp
      have hD_eval : D.eval 0 = ∏ t ∈ Rroots, (0 - (t : ℂ)) := by
        dsimp only [D]; rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun t _ ↦ by simp
      rw [hS_prod, hpf_eval, Finset.prod_sdiff (hS_sub ω hIω hfull), ← hD_eval]
    have hden_eq : (∏ ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I,
          (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ : ℂ)) =
        (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach, slope ω hIω hfull ρ.1 ρ.2) *
          (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
            (0 - (root (wallOf ω hIω hfull ρ.1 ρ.2) : ℂ))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_attach (Φ.coneRayFinset ω \ Φ.coneRayFinset I)
        (fun ρ ↦ (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ : ℂ))]
      refine Finset.prod_congr rfl fun ρ _ ↦ ?_
      simpa [polyCoord] using congrArg (Polynomial.eval 0) (hpolyCoord_fac ω hIω hfull ρ.1 ρ.2)
    have hden_ne : (∏ ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I,
        (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ ξ : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun ρ hρ ↦ Complex.ofReal_ne_zero.2
        (hξ ω hfull ρ (Finset.mem_sdiff.1 hρ).1)
    have hS_term_ne : (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
        (0 - (root (wallOf ω hIω hfull ρ.1 ρ.2) : ℂ))) ≠ 0 := fun h0 ↦ by
      rw [hden_eq, h0, mul_zero] at hden_ne; exact hden_ne rfl
    have hslopes_ne : (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
        slope ω hIω hfull ρ.1 ρ.2) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun ρ _ ↦ hslope_ne ω hIω hfull ρ.1 ρ.2
    rw [hev0, div_eq_mul_inv, hden_eq, mul_inv_rev, ← hfac_prod]
    let pS := ∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
      (0 - (root (wallOf ω hIω hfull ρ.1 ρ.2) : ℂ))
    let pSl := ∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
      slope ω hIω hfull ρ.1 ρ.2
    have hpSl_inv : (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
        (slope ω hIω hfull ρ.1 ρ.2)⁻¹) = pSl⁻¹ := by
      dsimp only [pSl]; rw [Finset.prod_inv_distrib]
    rw [hpSl_inv]
    change ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹ * pSl⁻¹) *
        MvPolynomial.aeval (fun ρ : Φ.sectorLinkRays hsim γ ↦
          (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) P *
        (polyFactor ω hIω hfull).eval 0 =
      ((polyFactor ω hIω hfull).eval 0 * pS) *
        ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹ *
          (MvPolynomial.aeval (fun ρ : Φ.sectorLinkRays hsim γ ↦
            (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) P * (pS⁻¹ * pSl⁻¹)))
    calc ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹ * pSl⁻¹) *
            MvPolynomial.aeval (fun ρ : Φ.sectorLinkRays hsim γ ↦
              (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) P *
            (polyFactor ω hIω hfull).eval 0
        = (polyFactor ω hIω hfull).eval 0 *
            (((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹ *
              (MvPolynomial.aeval (fun ρ : Φ.sectorLinkRays hsim γ ↦
                (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) P * pSl⁻¹)) * 1) := by ring
      _ = (polyFactor ω hIω hfull).eval 0 *
            (((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹ *
              (MvPolynomial.aeval (fun ρ : Φ.sectorLinkRays hsim γ ↦
                (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) P * pSl⁻¹)) *
              (pS * pS⁻¹)) := by rw [mul_inv_cancel₀ hS_term_ne]
      _ = ((polyFactor ω hIω hfull).eval 0 * pS) *
            ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹ *
              (MvPolynomial.aeval (fun ρ : Φ.sectorLinkRays hsim γ ↦
                (dualConeCoord Φ (hsim ω.1 ω.2) hfull ρ.1 ξ : ℂ)) P *
                (pS⁻¹ * pSl⁻¹))) := by ring
  -- Step 2: `F.natDegree < Rroots.card` whenever `maxCones.Nonempty`.
  have hF_deg : maxCones.Nonempty → F.natDegree < Rroots.card := fun hne ↦ by
    obtain ⟨ω₀, hω₀⟩ := hne
    have hω₀m : I ≤ ω₀ ∧ (Φ.coneRayFinset ω₀).card = d := by
      simpa only [maxCones, Finset.mem_filter, Finset.mem_univ, true_and] using hω₀
    have hcard_ge : rI ≤ Rroots.card := by
      rw [← hS_card ω₀ hω₀m.1 hω₀m.2]
      exact Finset.card_le_card (hS_sub ω₀ hω₀m.1 hω₀m.2)
    have hterm_deg : ∀ ω ∈ maxCones, (termPoly ω).natDegree ≤ k + (Rroots.card - rI) := by
      intro ω hω
      have hωm : I ≤ ω ∧ (Φ.coneRayFinset ω).card = d := by
        simpa only [maxCones, Finset.mem_filter, Finset.mem_univ, true_and] using hω
      have hdeg_ev : (evPoly ω hωm.2 P).natDegree ≤ k := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        have hPsum : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := P.as_sum
        rw [hPsum, map_sum]
        change (Polynomial.lcoeff ℂ N)
          (∑ m ∈ P.support, (evPoly ω hωm.2) (MvPolynomial.monomial m (P.coeff m))) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm_deg : m.sum (fun _ e ↦ e) = k := by
          have hm' := hP (MvPolynomial.mem_support_iff.1 hm)
          simpa [Finsupp.weight_apply] using hm'
        have hmon_c : (evPoly ω hωm.2) (MvPolynomial.monomial m (P.coeff m)) =
            Polynomial.C (P.coeff m) *
              (evPoly ω hωm.2) (Finsupp.prod m fun a e ↦ MvPolynomial.X a ^ e) := by
          rw [MvPolynomial.monomial_eq, map_mul]
          congr 1
          exact (evPoly ω hωm.2).commutes (P.coeff m)
        rw [hmon_c, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        have hprod_deg :
            (evPoly ω hωm.2 (Finsupp.prod m fun a e ↦ MvPolynomial.X a ^ e)).natDegree ≤ k := by
          rw [Finsupp.prod, map_prod]
          refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
          rw [← hm_deg, Finsupp.sum]
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [map_pow]
          refine le_trans (Polynomial.natDegree_pow_le) ?_
          have hdeg_lin : (polyCoord ω hωm.2 a.1).natDegree ≤ 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro n hn
            have hn0 : n ≠ 0 := by omega
            have hn1 : n ≠ 1 := by omega
            dsimp only [polyCoord]
            rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right hn0, zero_add,
              Polynomial.coeff_C_mul_X, ite_eq_right hn1]
          simpa [evPoly] using Nat.mul_le_mul_left (m a) hdeg_lin
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hprod_deg hN), mul_zero]
      have hdeg_fac : (polyFactor ω hωm.1 hωm.2).natDegree ≤ Rroots.card - rI := by
        dsimp [polyFactor]
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        have hsum_one :
            ∑ t ∈ Rroots \ S_of ω hωm.1 hωm.2, (Polynomial.X - Polynomial.C (t : ℂ)).natDegree =
            (Rroots \ S_of ω hωm.1 hωm.2).card := by
          trans ∑ _t ∈ Rroots \ S_of ω hωm.1 hωm.2, 1
          · exact Finset.sum_congr rfl fun t _ ↦ Polynomial.natDegree_X_sub_C (t : ℂ)
          · simp
        change ∑ t ∈ Rroots \ S_of ω hωm.1 hωm.2,
            (Polynomial.X - Polynomial.C (t : ℂ)).natDegree ≤ _
        rw [hsum_one, Finset.card_sdiff_of_subset (hS_sub ω hωm.1 hωm.2), hS_card ω hωm.1 hωm.2]
      have hterm_val : termPoly ω =
          Polynomial.C (((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹) *
            (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
              (slope ω hωm.1 hωm.2 ρ.1 ρ.2)⁻¹)) *
            (evPoly ω hωm.2 P) * polyFactor ω hωm.1 hωm.2 := by
        dsimp only [termPoly]; rw [dite_eq_left hωm]
      rw [hterm_val]
      refine le_trans Polynomial.natDegree_mul_le (add_le_add ?_ hdeg_fac)
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact hdeg_ev
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le maxCones termPoly hterm_deg) ?_
    omega
  -- Step 3: `F.eval (t : ℂ) = 0` for every `t ∈ Rroots` by pairwise wall cancellation.
  have hF_root : ∀ t ∈ Rroots, F.eval (t : ℂ) = 0 := by
    classical
    intro t ht
    let W_t : Finset Φ.cones := W.filter fun η ↦ root η = t
    let maxCones_t : Finset Φ.cones := maxCones.filter fun ω ↦
      ∃ h : I ≤ ω ∧ (Φ.coneRayFinset ω).card = d, t ∈ S_of ω h.1 h.2
    have hzero_other : ∀ ω ∈ maxCones \ maxCones_t, (termPoly ω).eval (t : ℂ) = 0 := by
      intro ω hω
      rw [Finset.mem_sdiff] at hω
      have hωm : I ≤ ω ∧ (Φ.coneRayFinset ω).card = d := by
        simpa only [maxCones, Finset.mem_filter, Finset.mem_univ, true_and] using hω.1
      have ht_not : t ∉ S_of ω hωm.1 hωm.2 := fun ht_in ↦
        hω.2 (Finset.mem_filter.2 ⟨hω.1, hωm, ht_in⟩)
      have ht_mem : t ∈ Rroots \ S_of ω hωm.1 hωm.2 := Finset.mem_sdiff.2 ⟨ht, ht_not⟩
      have hterm_val : termPoly ω =
          Polynomial.C (((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹) *
            (∏ ρ ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
              (slope ω hωm.1 hωm.2 ρ.1 ρ.2)⁻¹)) *
            (evPoly ω hωm.2 P) * polyFactor ω hωm.1 hωm.2 := by
        dsimp only [termPoly]; rw [dite_eq_left hωm]
      rw [hterm_val, Polynomial.eval_mul]
      dsimp only [polyFactor]
      rw [Polynomial.eval_prod, Finset.prod_eq_zero ht_mem (by simp), mul_zero]
    have hF_split : F.eval (t : ℂ) = ∑ ω ∈ maxCones_t, (termPoly ω).eval (t : ℂ) := by
      rw [show F.eval (t : ℂ) = (Polynomial.evalRingHom (t : ℂ)) F from rfl,
        show F = ∑ ω ∈ maxCones, termPoly ω from rfl, map_sum]
      simp only [Polynomial.coe_evalRingHom]
      rw [← Finset.sum_sdiff (Finset.filter_subset
            (fun ω ↦ ∃ h : I ≤ ω ∧ (Φ.coneRayFinset ω).card = d, t ∈ S_of ω h.1 h.2) maxCones),
        Finset.sum_eq_zero hzero_other, zero_add]
    rw [hF_split]
    let pairOf : Φ.cones → Finset Φ.cones := fun η ↦
      if hη : η ∈ W then
        let wd := wallData η hη
        {wd.choose_spec.choose, wd.choose_spec.choose_spec.choose}
      else ∅
    have hpair_mem : ∀ η ∈ W_t, ∀ ω ∈ pairOf η, ω ∈ maxCones_t := by
      intro η hη ω hω
      have hηW : η ∈ W := (Finset.mem_filter.1 hη).1
      have hη_root : root η = t := (Finset.mem_filter.1 hη).2
      have hηm : I ≤ η ∧ (Φ.coneRayFinset η).card + 1 = d := by
        simpa only [W, Finset.mem_filter, Finset.mem_univ, true_and] using hηW
      dsimp only [pairOf] at hω; rw [dite_eq_left hηW] at hω
      let μ₀ := (wallData η hηW).choose
      let ωp := (wallData η hηW).choose_spec.choose
      let ωm := (wallData η hηW).choose_spec.choose_spec.choose
      obtain ⟨ρp, ρm, hsurj, hker, hηp, hηm', hrp, hrm, hpos, hneg, hne, huniq⟩ :=
        (wallData η hηW).choose_spec.choose_spec.choose_spec
      have hη_zero : ∀ ν ∈ Φ.coneRayFinset η, μ₀ (Φ.rayGenerator ν) = 0 := fun ν hν ↦ by
        rw [← AddMonoidHom.mem_ker, hker, mem_coneSublattice]
        exact Submodule.subset_span (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset η ν).1 hν))
      have hρp_not : ρp ∉ Φ.coneRayFinset η := fun h ↦ by
        have h0 := hη_zero ρp h; rw [h0] at hpos; exact lt_irrefl _ hpos
      have hρm_not : ρm ∉ Φ.coneRayFinset η := fun h ↦ by
        have h0 := hη_zero ρm h; rw [h0] at hneg; exact lt_irrefl _ hneg
      have hω_cases : ω = ωp ∨ ω = ωm := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hω
      have hIω : I ≤ ω := hω_cases.elim (fun h ↦ h ▸ le_trans hηm.1 hηp)
        (fun h ↦ h ▸ le_trans hηm.1 hηm')
      have hfull : (Φ.coneRayFinset ω).card = d := by
        rcases hω_cases with rfl | rfl
        · rw [hrp, Finset.card_insert_of_notMem hρp_not, hηm.2]
        · rw [hrm, Finset.card_insert_of_notMem hρm_not, hηm.2]
      refine Finset.mem_filter.2 ⟨?_, ⟨hIω, hfull⟩, ?_⟩
      · simpa only [maxCones, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨hIω, hfull⟩
      rcases hω_cases with rfl | rfl
      · have hρp_sdiff : ρp ∈ Φ.coneRayFinset ωp \ Φ.coneRayFinset I :=
          Finset.mem_sdiff.2 ⟨by rw [hrp]; exact Finset.mem_insert_self _ _,
            fun hI ↦ hρp_not ((Φ.coneRayFinset_subset_iff).2 hηm.1 hI)⟩
        have hwall_eq : wallOf ωp hIω hfull ρp hρp_sdiff = η := by
          have hspec := (exists_codimOne_of_fullCone_sdiff hsim hIω
            (Finset.mem_sdiff.1 hρp_sdiff).2).choose_spec
          apply Φ.coneRayFinset_injective; rw [hspec.2.2, hrp, Finset.erase_insert hρp_not]
        exact Finset.mem_image.2 ⟨⟨ρp, hρp_sdiff⟩, Finset.mem_attach _ _, hwall_eq ▸ hη_root⟩
      · have hρm_sdiff : ρm ∈ Φ.coneRayFinset ωm \ Φ.coneRayFinset I :=
          Finset.mem_sdiff.2 ⟨by rw [hrm]; exact Finset.mem_insert_self _ _,
            fun hI ↦ hρm_not ((Φ.coneRayFinset_subset_iff).2 hηm.1 hI)⟩
        have hwall_eq : wallOf ωm hIω hfull ρm hρm_sdiff = η := by
          have hspec := (exists_codimOne_of_fullCone_sdiff hsim hIω
            (Finset.mem_sdiff.1 hρm_sdiff).2).choose_spec
          apply Φ.coneRayFinset_injective; rw [hspec.2.2, hrm, Finset.erase_insert hρm_not]
        exact Finset.mem_image.2 ⟨⟨ρm, hρm_sdiff⟩, Finset.mem_attach _ _, hwall_eq ▸ hη_root⟩
    have hbi_eq : W_t.biUnion pairOf = maxCones_t := by
      refine le_antisymm ?_ ?_
      · intro ω hω
        obtain ⟨η, hη, hωp⟩ := Finset.mem_biUnion.1 hω
        exact hpair_mem η hη ω hωp
      · intro ω hω
        obtain ⟨hω_max, hωm, ht_S⟩ := Finset.mem_filter.1 hω
        obtain ⟨⟨ρ, hρ⟩, _, hρ_root⟩ := Finset.mem_image.1 ht_S
        let η := wallOf ω hωm.1 hωm.2 ρ hρ
        have hηW : η ∈ W := wallOf_mem ω hωm.1 hωm.2 ρ hρ
        have hη_Wt : η ∈ W_t := Finset.mem_filter.2 ⟨hηW, hρ_root⟩
        have hspec := (exists_codimOne_of_fullCone_sdiff hsim hωm.1
          (Finset.mem_sdiff.1 hρ).2).choose_spec
        let ωp := (wallData η hηW).choose_spec.choose
        let ωm := (wallData η hηW).choose_spec.choose_spec.choose
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, huniq⟩ :=
          (wallData η hηW).choose_spec.choose_spec.choose_spec
        have huniq' : ω = ωp ∨ ω = ωm := huniq ω hspec.2.1 hωm.2
        refine Finset.mem_biUnion.2 ⟨η, hη_Wt, ?_⟩
        dsimp only [pairOf]; rw [dite_eq_left hηW]
        rcases huniq' with h | h
        · rw [h]; exact Finset.mem_insert_self _ _
        · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hdisj : Set.PairwiseDisjoint (W_t : Set Φ.cones) pairOf := by
      intro η₁ hη₁ η₂ hη₂ hne
      change Disjoint (pairOf η₁) (pairOf η₂)
      rw [Finset.disjoint_left]
      intro ω hω₁ hω₂
      have hη₁W : η₁ ∈ W := (Finset.mem_filter.1 hη₁).1
      have hη₂W : η₂ ∈ W := (Finset.mem_filter.1 hη₂).1
      have hη₁_root : root η₁ = t := (Finset.mem_filter.1 hη₁).2
      have hη₂_root : root η₂ = t := (Finset.mem_filter.1 hη₂).2
      have hω_max := (Finset.mem_filter.1 (hpair_mem η₁ hη₁ ω hω₁)).1
      have hωm : I ≤ ω ∧ (Φ.coneRayFinset ω).card = d := by
        simpa only [maxCones, Finset.mem_filter, Finset.mem_univ, true_and] using hω_max
      have hη_mem_pair : ∀ {η} (hη : η ∈ W), ω ∈ pairOf η →
          ∃ (ρ : Φ.Ray) (hρ : ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I),
            wallOf ω hωm.1 hωm.2 ρ hρ = η := by
        intro η hη hωp
        dsimp only [pairOf] at hωp; rw [dite_eq_left hη] at hωp
        let μ₀ := (wallData η hη).choose
        let ωp := (wallData η hη).choose_spec.choose
        let ωm := (wallData η hη).choose_spec.choose_spec.choose
        obtain ⟨ρp, ρm, hsurj, hker, hηp, hηm', hrp, hrm, hpos, hneg, _, _⟩ :=
          (wallData η hη).choose_spec.choose_spec.choose_spec
        have hη_zero : ∀ ν ∈ Φ.coneRayFinset η, μ₀ (Φ.rayGenerator ν) = 0 := fun ν hν ↦ by
          rw [← AddMonoidHom.mem_ker, hker, mem_coneSublattice]
          exact Submodule.subset_span (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset η ν).1 hν))
        have hρp_not : ρp ∉ Φ.coneRayFinset η := fun h ↦ by
          have h0 := hη_zero ρp h; rw [h0] at hpos; exact lt_irrefl _ hpos
        have hρm_not : ρm ∉ Φ.coneRayFinset η := fun h ↦ by
          have h0 := hη_zero ρm h; rw [h0] at hneg; exact lt_irrefl _ hneg
        have hη_I : I ≤ η := by
          have hηm : I ≤ η ∧ (Φ.coneRayFinset η).card + 1 = d := by
            simpa only [W, Finset.mem_filter, Finset.mem_univ, true_and] using hη
          exact hηm.1
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hωp :
            ω = ωp ∨ ω = ωm) with rfl | rfl
        · have hρp_sdiff : ρp ∈ Φ.coneRayFinset ωp \ Φ.coneRayFinset I :=
            Finset.mem_sdiff.2 ⟨by rw [hrp]; exact Finset.mem_insert_self _ _,
              fun hI ↦ hρp_not ((Φ.coneRayFinset_subset_iff).2 hη_I hI)⟩
          refine ⟨ρp, hρp_sdiff, Φ.coneRayFinset_injective ?_⟩
          have hspec := (exists_codimOne_of_fullCone_sdiff hsim hωm.1
            (Finset.mem_sdiff.1 hρp_sdiff).2).choose_spec
          rw [hspec.2.2, hrp, Finset.erase_insert hρp_not]
        · have hρm_sdiff : ρm ∈ Φ.coneRayFinset ωm \ Φ.coneRayFinset I :=
            Finset.mem_sdiff.2 ⟨by rw [hrm]; exact Finset.mem_insert_self _ _,
              fun hI ↦ hρm_not ((Φ.coneRayFinset_subset_iff).2 hη_I hI)⟩
          refine ⟨ρm, hρm_sdiff, Φ.coneRayFinset_injective ?_⟩
          have hspec := (exists_codimOne_of_fullCone_sdiff hsim hωm.1
            (Finset.mem_sdiff.1 hρm_sdiff).2).choose_spec
          rw [hspec.2.2, hrm, Finset.erase_insert hρm_not]
      obtain ⟨ρ₁, hρ₁, hwall₁⟩ := hη_mem_pair hη₁W hω₁
      obtain ⟨ρ₂, hρ₂, hwall₂⟩ := hη_mem_pair hη₂W hω₂
      have heq_root : root (wallOf ω hωm.1 hωm.2 ρ₁ hρ₁) =
          root (wallOf ω hωm.1 hωm.2 ρ₂ hρ₂) := by
        rw [hwall₁, hwall₂, hη₁_root, hη₂_root]
      have hρ_eq : (⟨ρ₁, hρ₁⟩ : {ρ // ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I}) = ⟨ρ₂, hρ₂⟩ :=
        wallOf_injective ω hωm.1 hωm.2 (Set.mem_univ _) (Set.mem_univ _) heq_root
      cases hρ_eq
      exact hne (hwall₁.symm.trans hwall₂)
    rw [← hbi_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_eq_zero fun η hη ↦ ?_
    have hηW : η ∈ W := (Finset.mem_filter.1 hη).1
    have hη_root : root η = t := (Finset.mem_filter.1 hη).2
    have hηm : I ≤ η ∧ (Φ.coneRayFinset η).card + 1 = d := by
      simpa only [W, Finset.mem_filter, Finset.mem_univ, true_and] using hηW
    let μ₀ := (wallData η hηW).choose
    let ωp := (wallData η hηW).choose_spec.choose
    let ωm := (wallData η hηW).choose_spec.choose_spec.choose
    obtain ⟨ρp, ρm, hsurj, hker, hηp, hηm', hrp, hrm, hpos, hneg, hne_pm, _⟩ :=
      (wallData η hηW).choose_spec.choose_spec.choose_spec
    have hpair_eq : pairOf η = {ωp, ωm} := by dsimp [pairOf]; rw [dite_eq_left hηW]
    rw [hpair_eq, Finset.sum_pair hne_pm]
    have hη_zero : ∀ ν ∈ Φ.coneRayFinset η, μ₀ (Φ.rayGenerator ν) = 0 := fun ν hν ↦ by
      rw [← AddMonoidHom.mem_ker, hker, mem_coneSublattice]
      exact Submodule.subset_span (Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset η ν).1 hν))
    have hρp_not : ρp ∉ Φ.coneRayFinset η := fun h ↦ by
      have h0 := hη_zero ρp h; rw [h0] at hpos; exact lt_irrefl _ hpos
    have hρm_not : ρm ∉ Φ.coneRayFinset η := fun h ↦ by
      have h0 := hη_zero ρm h; rw [h0] at hneg; exact lt_irrefl _ hneg
    have hIp : I ≤ ωp := le_trans hηm.1 hηp
    have hIm : I ≤ ωm := le_trans hηm.1 hηm'
    have hfullp : (Φ.coneRayFinset ωp).card = d := by
      rw [hrp, Finset.card_insert_of_notMem hρp_not, hηm.2]
    have hfullm : (Φ.coneRayFinset ωm).card = d := by
      rw [hrm, Finset.card_insert_of_notMem hρm_not, hηm.2]
    let x_t : V := ξ + t • v
    have hx_t_ker : Φ.lattice.realCharacter μ₀ x_t = 0 := by
      let μ₁ := μWall η
      have hμ₁_eq : μ₁ = μ₀ := by dsimp only [μ₁, μWall]; rw [dite_eq_left hηW]
      change Φ.lattice.realCharacter μ₀ (ξ + t • v) = 0
      rw [← hμ₁_eq]
      have hl_t : lWall η (ξ + t • v) = 0 := by
        rw [map_add, map_smul, smul_eq_mul, ← hη_root]
        dsimp [root]
        rw [neg_mul, div_mul_cancel₀ _ (hv_wall η hηW), add_neg_cancel]
      exact hl_t
    have hcoord_xt : ∀ ν : Φ.Ray,
        dualConeCoord Φ (hsim ωp.1 ωp.2) hfullp ν x_t =
          dualConeCoord Φ (hsim ωm.1 ωm.2) hfullm ν x_t :=
      dualConeCoord_eq_on_hyperplane Φ hsim (hsim ωp.1 ωp.2) (hsim ωm.1 ωm.2) hfullp hfullm
        hrp hrm hρp_not hρm_not hsurj hker hx_t_ker
    have hev_xt : (evPoly ωp hfullp P).eval (t : ℂ) = (evPoly ωm hfullm P).eval (t : ℂ) := by
      let evt : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval (t : ℂ)
      change evt (evPoly ωp hfullp P) = evt (evPoly ωm hfullm P)
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
      congr 1; ext ν
      have hc : (dualConeCoord Φ (hsim ωp.1 ωp.2) hfullp ν.1 ξ : ℂ) +
            (dualConeCoord Φ (hsim ωp.1 ωp.2) hfullp ν.1 v : ℂ) * (t : ℂ) =
          (dualConeCoord Φ (hsim ωm.1 ωm.2) hfullm ν.1 ξ : ℂ) +
            (dualConeCoord Φ (hsim ωm.1 ωm.2) hfullm ν.1 v : ℂ) * (t : ℂ) := by
        have h1 : (dualConeCoord Φ (hsim ωp.1 ωp.2) hfullp ν.1 x_t : ℂ) =
            (dualConeCoord Φ (hsim ωm.1 ωm.2) hfullm ν.1 x_t : ℂ) := by rw [hcoord_xt ν.1]
        simpa [x_t, map_add, map_smul, smul_eq_mul, mul_comm] using h1
      simpa [evt, evPoly, polyCoord] using hc
    let η_sdiff : Finset Φ.Ray := Φ.coneRayFinset η \ Φ.coneRayFinset I
    have hν_xt_ne : ∀ {ω : Φ.cones} (hIω : I ≤ ω) (hfull : (Φ.coneRayFinset ω).card = d)
        {ρ₀ ν : Φ.Ray} (hω_ins : Φ.coneRayFinset ω = insert ρ₀ (Φ.coneRayFinset η))
        (hρ₀_not : ρ₀ ∉ Φ.coneRayFinset η) (hν : ν ∈ η_sdiff),
        dualConeCoord Φ (hsim ω.1 ω.2) hfull ν x_t ≠ 0 := by
      intro ω hIω hfull ρ₀ ν hω_ins hρ₀_not hν
      have hν_sdiff : ν ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I :=
        Finset.mem_sdiff.2
          ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 hν).1,
           (Finset.mem_sdiff.1 hν).2⟩
      have hν_ne_ρ₀ : ν ≠ ρ₀ := fun heq ↦ hρ₀_not (heq ▸ (Finset.mem_sdiff.1 hν).1)
      have hρ₀_sdiff : ρ₀ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I :=
        Finset.mem_sdiff.2 ⟨by rw [hω_ins]; exact Finset.mem_insert_self _ _,
          fun hI ↦ hρ₀_not ((Φ.coneRayFinset_subset_iff).2 hηm.1 hI)⟩
      have hwall_ρ₀ : wallOf ω hIω hfull ρ₀ hρ₀_sdiff = η := by
        have hspec := (exists_codimOne_of_fullCone_sdiff hsim hIω
          (Finset.mem_sdiff.1 hρ₀_sdiff).2).choose_spec
        apply Φ.coneRayFinset_injective; rw [hspec.2.2, hω_ins, Finset.erase_insert hρ₀_not]
      have hroot_ne : root (wallOf ω hIω hfull ν hν_sdiff) ≠ t := by
        intro heq
        have heq' : root (wallOf ω hIω hfull ν hν_sdiff) =
            root (wallOf ω hIω hfull ρ₀ hρ₀_sdiff) := by
          calc root (wallOf ω hIω hfull ν hν_sdiff) = t := heq
            _ = root η := hη_root.symm
            _ = root (wallOf ω hIω hfull ρ₀ hρ₀_sdiff) := congrArg root hwall_ρ₀.symm
        have hρ_eq :
            (⟨ν, hν_sdiff⟩ : {ρ // ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I}) =
              ⟨ρ₀, hρ₀_sdiff⟩ :=
          wallOf_injective ω hIω hfull (Set.mem_univ _) (Set.mem_univ _) heq'
        exact hν_ne_ρ₀ (congrArg Subtype.val hρ_eq)
      have hfac_t := congrArg (Polynomial.eval (t : ℂ)) (hpolyCoord_fac ω hIω hfull ν hν_sdiff)
      have hpoly_val : (polyCoord ω hfull ν).eval (t : ℂ) =
          (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν x_t : ℂ) := by
        have h1 : (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν ξ : ℂ) +
              (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν v : ℂ) * (t : ℂ) =
            (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν x_t : ℂ) := by
          dsimp only [x_t]
          rw [map_add, map_smul, smul_eq_mul, mul_comm]
          push_cast; rfl
        simpa [polyCoord] using h1
      rw [hpoly_val] at hfac_t
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X] at hfac_t
      have hneC : (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν x_t : ℂ) ≠ 0 := by
        rw [hfac_t]
        exact mul_ne_zero (hslope_ne ω hIω hfull ν hν_sdiff)
          (sub_ne_zero.2 (Complex.ofReal_injective.ne hroot_ne.symm))
      exact Complex.ofReal_ne_zero.1 hneC
    have hterm_mul_prod : ∀ {ω : Φ.cones} (hIω : I ≤ ω) (hfull : (Φ.coneRayFinset ω).card = d)
        {ρ₀ : Φ.Ray} (hω_ins : Φ.coneRayFinset ω = insert ρ₀ (Φ.coneRayFinset η))
        (hρ₀_not : ρ₀ ∉ Φ.coneRayFinset η),
        let hρ₀_sdiff : ρ₀ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I :=
          Finset.mem_sdiff.2 ⟨by rw [hω_ins]; exact Finset.mem_insert_self _ _,
            fun hI ↦ hρ₀_not ((Φ.coneRayFinset_subset_iff).2 hηm.1 hI)⟩
        (termPoly ω).eval (t : ℂ) *
            (∏ ν ∈ η_sdiff, (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν x_t : ℂ)) =
          ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ) * slope ω hIω hfull ρ₀ hρ₀_sdiff)⁻¹ *
            (evPoly ω hfull P).eval (t : ℂ) *
            ∏ s ∈ Rroots.erase t, ((t : ℂ) - (s : ℂ)) := by
      intro ω hIω hfull ρ₀ hω_ins hρ₀_not hρ₀_sdiff
      have hω_sdiff : Φ.coneRayFinset ω \ Φ.coneRayFinset I = insert ρ₀ η_sdiff := by
        ext ν; simp only [η_sdiff, Finset.mem_sdiff, Finset.mem_insert, hω_ins]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩),
          fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, fun hI ↦
            hρ₀_not (h1 ▸ (Φ.coneRayFinset_subset_iff).2 hηm.1 hI)⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
      have hρ₀_not_sdiff : ρ₀ ∉ η_sdiff := fun h ↦ hρ₀_not (Finset.mem_sdiff.1 h).1
      have hwall_ρ₀ : wallOf ω hIω hfull ρ₀ hρ₀_sdiff = η := by
        have hspec := (exists_codimOne_of_fullCone_sdiff hsim hIω
          (Finset.mem_sdiff.1 hρ₀_sdiff).2).choose_spec
        apply Φ.coneRayFinset_injective; rw [hspec.2.2, hω_ins, Finset.erase_insert hρ₀_not]
      have ht_in_S : t ∈ S_of ω hIω hfull :=
        Finset.mem_image.2 ⟨⟨ρ₀, hρ₀_sdiff⟩, Finset.mem_attach _ _, hwall_ρ₀ ▸ hη_root⟩
      have hS_erase_eq : (S_of ω hIω hfull).erase t =
          η_sdiff.attach.image fun ν ↦
            root (wallOf ω hIω hfull ν.1 (Finset.mem_sdiff.2
              ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 ν.2).1,
               (Finset.mem_sdiff.1 ν.2).2⟩)) := by
        ext s
        simp only [Finset.mem_erase, S_of, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨hsne, ⟨⟨ν, hν⟩, rfl⟩⟩
          have hν_ne : ν ≠ ρ₀ := fun heq ↦ hsne (by subst heq; rw [hwall_ρ₀, hη_root])
          obtain ⟨hνω, hνI⟩ := Finset.mem_sdiff.1 hν
          rw [hω_ins, Finset.mem_insert] at hνω
          exact ⟨⟨ν, Finset.mem_sdiff.2 ⟨hνω.resolve_left hν_ne, hνI⟩⟩, rfl⟩
        · rintro ⟨⟨ν, hνη⟩, rfl⟩
          have hν_sdiff : ν ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I :=
            Finset.mem_sdiff.2
              ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 hνη).1,
               (Finset.mem_sdiff.1 hνη).2⟩
          have hν_ne : ν ≠ ρ₀ := fun heq ↦ hρ₀_not (heq ▸ (Finset.mem_sdiff.1 hνη).1)
          have hne_t : root (wallOf ω hIω hfull ν hν_sdiff) ≠ t := by
            intro heq
            have heq' : root (wallOf ω hIω hfull ν hν_sdiff) =
                root (wallOf ω hIω hfull ρ₀ hρ₀_sdiff) := by rw [heq, ← hη_root, hwall_ρ₀]
            have hρ_eq :
                (⟨ν, hν_sdiff⟩ : {ρ // ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I}) =
                  ⟨ρ₀, hρ₀_sdiff⟩ :=
              wallOf_injective ω hIω hfull (Set.mem_univ _) (Set.mem_univ _) heq'
            exact hν_ne (congrArg Subtype.val hρ_eq)
          exact ⟨hne_t, ⟨ν, hν_sdiff⟩, rfl⟩
      have hR_sdiff : Rroots \ S_of ω hIω hfull =
          (Rroots.erase t) \ ((S_of ω hIω hfull).erase t) := by
        ext s
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        by_cases hst : s = t
        · subst hst; simp [ht_in_S]
        · simp [hst]
      have hpoly_fac_mul : (polyFactor ω hIω hfull).eval (t : ℂ) *
          ∏ s ∈ (S_of ω hIω hfull).erase t, ((t : ℂ) - (s : ℂ)) =
          ∏ s ∈ Rroots.erase t, ((t : ℂ) - (s : ℂ)) := by
        have hpf : (polyFactor ω hIω hfull).eval (t : ℂ) =
            ∏ s ∈ Rroots \ S_of ω hIω hfull, ((t : ℂ) - (s : ℂ)) := by
          dsimp only [polyFactor, S_of]; rw [Polynomial.eval_prod]
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [hpf, hR_sdiff]
        exact Finset.prod_sdiff (Finset.erase_subset_erase t (hS_sub ω hIω hfull))
      have hη_inj : Set.InjOn (fun ν : η_sdiff ↦
          root (wallOf ω hIω hfull ν.1 (Finset.mem_sdiff.2
            ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 ν.2).1,
             (Finset.mem_sdiff.1 ν.2).2⟩))) Set.univ := by
        rintro ⟨ν₁, hν₁⟩ _ ⟨ν₂, hν₂⟩ _ heq
        have hν₁' : ν₁ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I := Finset.mem_sdiff.2
          ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 hν₁).1,
           (Finset.mem_sdiff.1 hν₁).2⟩
        have hν₂' : ν₂ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I := Finset.mem_sdiff.2
          ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 hν₂).1,
           (Finset.mem_sdiff.1 hν₂).2⟩
        have hρ_eq :
            (⟨ν₁, hν₁'⟩ : {ρ // ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I}) = ⟨ν₂, hν₂'⟩ :=
          wallOf_injective ω hIω hfull (Set.mem_univ _) (Set.mem_univ _) heq
        exact Subtype.ext (congrArg (fun x : {ρ // ρ ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I} ↦
          x.1) hρ_eq)
      have hslope_prod_split :
          (∏ ν ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
            (slope ω hIω hfull ν.1 ν.2)⁻¹) =
          (slope ω hIω hfull ρ₀ hρ₀_sdiff)⁻¹ *
            (∏ ν ∈ η_sdiff.attach, (slope ω hIω hfull ν.1 (Finset.mem_sdiff.2
              ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 ν.2).1,
               (Finset.mem_sdiff.1 ν.2).2⟩))⁻¹) := by
        have hslope_prod_sdiff :
            (∏ ν ∈ (Φ.coneRayFinset ω \ Φ.coneRayFinset I).attach,
              (slope ω hIω hfull ν.1 ν.2)⁻¹) =
            ∏ ν ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I,
              (↑((Φ.dualConeCoord (hsim ω.1 ω.2) hfull ν) v) : ℂ)⁻¹ := by
          rw [← Finset.prod_attach (Φ.coneRayFinset ω \ Φ.coneRayFinset I)
            (fun ν ↦ (↑((Φ.dualConeCoord (hsim ω.1 ω.2) hfull ν) v) : ℂ)⁻¹)]
        have hslope_prod_eta :
            (∏ ν ∈ η_sdiff.attach, (slope ω hIω hfull ν.1 (Finset.mem_sdiff.2
              ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 ν.2).1,
               (Finset.mem_sdiff.1 ν.2).2⟩))⁻¹) =
            ∏ ν ∈ η_sdiff,
              (↑((Φ.dualConeCoord (hsim ω.1 ω.2) hfull ν) v) : ℂ)⁻¹ := by
          rw [← Finset.prod_attach η_sdiff
            (fun ν ↦ (↑((Φ.dualConeCoord (hsim ω.1 ω.2) hfull ν) v) : ℂ)⁻¹)]
        rw [hslope_prod_sdiff, hslope_prod_eta, hω_sdiff, Finset.prod_insert hρ₀_not_sdiff]
      have hxt_prod : (∏ ν ∈ η_sdiff, (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν x_t : ℂ)) =
          (∏ ν ∈ η_sdiff.attach, slope ω hIω hfull ν.1 (Finset.mem_sdiff.2
            ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 ν.2).1,
             (Finset.mem_sdiff.1 ν.2).2⟩)) *
          (∏ s ∈ (S_of ω hIω hfull).erase t, ((t : ℂ) - (s : ℂ))) := by
        rw [hS_erase_eq,
          Finset.prod_image (fun x _ y _ hxy ↦ hη_inj (Set.mem_univ _) (Set.mem_univ _) hxy),
          ← Finset.prod_mul_distrib, ← Finset.prod_attach η_sdiff (fun ν ↦
            (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν x_t : ℂ))]
        refine Finset.prod_congr rfl fun ν _ ↦ ?_
        have hν_sd : ν.1 ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I := Finset.mem_sdiff.2
          ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 ν.2).1,
           (Finset.mem_sdiff.1 ν.2).2⟩
        have hfac_t := congrArg (Polynomial.eval (t : ℂ))
          (hpolyCoord_fac ω hIω hfull ν.1 hν_sd)
        have hpoly_val : (polyCoord ω hfull ν.1).eval (t : ℂ) =
            (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν.1 x_t : ℂ) := by
          have h1 : (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν.1 ξ : ℂ) +
                (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν.1 v : ℂ) * (t : ℂ) =
              (dualConeCoord Φ (hsim ω.1 ω.2) hfull ν.1 x_t : ℂ) := by
            dsimp only [x_t]; rw [map_add, map_smul, smul_eq_mul, mul_comm]; push_cast; rfl
          simpa [polyCoord] using h1
        rw [hpoly_val] at hfac_t
        rw [hfac_t, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
      have hν_sd : ∀ ν : η_sdiff, ν.1 ∈ Φ.coneRayFinset ω \ Φ.coneRayFinset I := fun ν ↦
        Finset.mem_sdiff.2
          ⟨by rw [hω_ins]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 ν.2).1,
           (Finset.mem_sdiff.1 ν.2).2⟩
      let pSlope : ℂ := ∏ ν ∈ η_sdiff.attach, slope ω hIω hfull ν.1 (hν_sd ν)
      have hslopes_η_ne : pSlope ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun ν _ ↦ hslope_ne ω hIω hfull ν.1 (hν_sd ν)
      have hpSlope_inv :
          (∏ ν ∈ η_sdiff.attach, (slope ω hIω hfull ν.1 (hν_sd ν))⁻¹) = pSlope⁻¹ := by
        dsimp only [pSlope]; rw [Finset.prod_inv_distrib]
      simp only [termPoly, dite_eq_left (⟨hIω, hfull⟩ : I ≤ ω ∧ (Φ.coneRayFinset ω).card = d),
        Polynomial.eval_mul, Polynomial.eval_C]
      rw [hslope_prod_split, hxt_prod, hpSlope_inv]
      calc (((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ)⁻¹ *
              ((slope ω hIω hfull ρ₀ hρ₀_sdiff)⁻¹ * pSlope⁻¹)) *
              (evPoly ω hfull P).eval (t : ℂ) * (polyFactor ω hIω hfull).eval (t : ℂ)) *
            (pSlope * ∏ s ∈ (S_of ω hIω hfull).erase t, ((t : ℂ) - (s : ℂ)))
          = ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ) * slope ω hIω hfull ρ₀ hρ₀_sdiff)⁻¹ *
              (evPoly ω hfull P).eval (t : ℂ) *
              ((polyFactor ω hIω hfull).eval (t : ℂ) *
                ∏ s ∈ (S_of ω hIω hfull).erase t, ((t : ℂ) - (s : ℂ))) *
              (pSlope⁻¹ * pSlope) := by rw [mul_inv]; ring
        _ = ((Φ.quotientConeVol (γ.minCone hsim) ω : ℂ) * slope ω hIω hfull ρ₀ hρ₀_sdiff)⁻¹ *
              (evPoly ω hfull P).eval (t : ℂ) * ∏ s ∈ Rroots.erase t, ((t : ℂ) - (s : ℂ)) := by
            rw [hpoly_fac_mul, inv_mul_cancel₀ hslopes_η_ne, mul_one]
    have hρp_sdiff : ρp ∈ Φ.coneRayFinset ωp \ Φ.coneRayFinset I :=
      Finset.mem_sdiff.2 ⟨by rw [hrp]; exact Finset.mem_insert_self _ _,
        fun hI ↦ hρp_not ((Φ.coneRayFinset_subset_iff).2 hηm.1 hI)⟩
    have hρm_sdiff : ρm ∈ Φ.coneRayFinset ωm \ Φ.coneRayFinset I :=
      Finset.mem_sdiff.2 ⟨by rw [hrm]; exact Finset.mem_insert_self _ _,
        fun hI ↦ hρm_not ((Φ.coneRayFinset_subset_iff).2 hηm.1 hI)⟩
    have hvol_slope_opp :
        (Φ.quotientConeVol (γ.minCone hsim) ωp : ℂ) * slope ωp hIp hfullp ρp hρp_sdiff +
        (Φ.quotientConeVol (γ.minCone hsim) ωm : ℂ) * slope ωm hIm hfullm ρm hρm_sdiff = 0 := by
      have hvp := Φ.quotientConeVol_eq_relIndex_mul_natAbs
        (le_trans hτI hηm.1) hrp hsurj hker hpos.ne'
      have hvm := Φ.quotientConeVol_eq_relIndex_mul_natAbs
        (le_trans hτI hηm.1) hrm hsurj hker hneg.ne
      have hcp := dualConeCoord_pos_eq_realCharacter_div Φ (hsim ωp.1 ωp.2) hfullp hrp hker
        hpos.ne' v
      have hcm := dualConeCoord_pos_eq_realCharacter_div Φ (hsim ωm.1 ωm.2) hfullm hrm hker
        hneg.ne v
      have hp_eq : (Φ.quotientConeVol (γ.minCone hsim) ωp : ℝ) *
          dualConeCoord Φ (hsim ωp.1 ωp.2) hfullp ρp v =
          ((coneSublattice i (γ.minCone hsim).1 ⊔
              TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone η.2)).relIndex
            (coneSublattice i η.1) : ℝ) * Φ.lattice.realCharacter μ₀ v := by
        rw [hvp, Nat.cast_mul, hcp]
        have habs : ((μ₀ (Φ.rayGenerator ρp)).natAbs : ℝ) = (μ₀ (Φ.rayGenerator ρp) : ℝ) :=
          congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hpos.le)
        rw [habs, mul_assoc, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hpos.ne')]
      have hm_eq : (Φ.quotientConeVol (γ.minCone hsim) ωm : ℝ) *
          dualConeCoord Φ (hsim ωm.1 ωm.2) hfullm ρm v =
          -(((coneSublattice i (γ.minCone hsim).1 ⊔
              TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone η.2)).relIndex
            (coneSublattice i η.1) : ℝ) * Φ.lattice.realCharacter μ₀ v) := by
        rw [hvm, Nat.cast_mul, hcm]
        have habs : ((μ₀ (Φ.rayGenerator ρm)).natAbs : ℝ) = -(μ₀ (Φ.rayGenerator ρm) : ℝ) := by
          have h1 := congrArg (Int.cast : ℤ → ℝ) (Int.ofNat_natAbs_of_nonpos hneg.le)
          rwa [Int.cast_neg] at h1
        rw [habs, mul_neg, neg_mul, mul_assoc, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hneg.ne)]
      have hR : (Φ.quotientConeVol (γ.minCone hsim) ωp : ℝ) *
          dualConeCoord Φ (hsim ωp.1 ωp.2) hfullp ρp v +
          (Φ.quotientConeVol (γ.minCone hsim) ωm : ℝ) *
            dualConeCoord Φ (hsim ωm.1 ωm.2) hfullm ρm v = 0 := by
        rw [hp_eq, hm_eq, add_neg_cancel]
      dsimp only [slope]
      exact_mod_cast hR
    have hprod_xt_ne :
        (∏ ν ∈ η_sdiff, (dualConeCoord Φ (hsim ωp.1 ωp.2) hfullp ν x_t : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun ν hν ↦
        Complex.ofReal_ne_zero.2 (hν_xt_ne hIp hfullp hrp hρp_not hν)
    have hsum_mul :
        ((termPoly ωp).eval (t : ℂ) + (termPoly ωm).eval (t : ℂ)) *
          (∏ ν ∈ η_sdiff, (dualConeCoord Φ (hsim ωp.1 ωp.2) hfullp ν x_t : ℂ)) = 0 := by
      rw [add_mul]
      have h2_prod : (∏ ν ∈ η_sdiff, (dualConeCoord Φ (hsim ωp.1 ωp.2) hfullp ν x_t : ℂ)) =
          ∏ ν ∈ η_sdiff, (dualConeCoord Φ (hsim ωm.1 ωm.2) hfullm ν x_t : ℂ) :=
        Finset.prod_congr rfl fun ν _ ↦ by rw [hcoord_xt ν]
      rw [hterm_mul_prod hIp hfullp hrp hρp_not]
      conv_lhs => rhs; rw [h2_prod, hterm_mul_prod hIm hfullm hrm hρm_not, ← hev_xt]
      have hinv_add :
          ((Φ.quotientConeVol (γ.minCone hsim) ωp : ℂ) * slope ωp hIp hfullp ρp hρp_sdiff)⁻¹ +
          ((Φ.quotientConeVol (γ.minCone hsim) ωm : ℂ) *
            slope ωm hIm hfullm ρm hρm_sdiff)⁻¹ = 0 := by
        have hneg : (Φ.quotientConeVol (γ.minCone hsim) ωm : ℂ) *
            slope ωm hIm hfullm ρm hρm_sdiff =
            -((Φ.quotientConeVol (γ.minCone hsim) ωp : ℂ) *
              slope ωp hIp hfullp ρp hρp_sdiff) :=
          eq_neg_of_add_eq_zero_right hvol_slope_opp
        rw [hneg, inv_neg, add_neg_cancel]
      calc (((Φ.quotientConeVol (γ.minCone hsim) ωp : ℂ) *
              slope ωp hIp hfullp ρp hρp_sdiff)⁻¹ *
            (evPoly ωp hfullp P).eval (t : ℂ) * ∏ s ∈ Rroots.erase t, ((t : ℂ) - (s : ℂ))) +
            (((Φ.quotientConeVol (γ.minCone hsim) ωm : ℂ) *
              slope ωm hIm hfullm ρm hρm_sdiff)⁻¹ *
            (evPoly ωp hfullp P).eval (t : ℂ) * ∏ s ∈ Rroots.erase t, ((t : ℂ) - (s : ℂ)))
          = (((Φ.quotientConeVol (γ.minCone hsim) ωp : ℂ) *
                slope ωp hIp hfullp ρp hρp_sdiff)⁻¹ +
              ((Φ.quotientConeVol (γ.minCone hsim) ωm : ℂ) *
                slope ωm hIm hfullm ρm hρm_sdiff)⁻¹) *
            ((evPoly ωp hfullp P).eval (t : ℂ) * ∏ s ∈ Rroots.erase t, ((t : ℂ) - (s : ℂ))) := by
            ring
        _ = 0 := by rw [hinv_add, zero_mul]
    exact (mul_eq_zero.1 hsum_mul).resolve_right hprod_xt_ne
  -- Step 4: Conclude `F = 0`, hence `brionHomEval = 0`.
  suffices hfinal : F = 0 by
    have hmul0 : D.eval 0 * brionHomEval Φ hsim γ I ξ P = 0 := by rw [← hF0, hfinal]; simp
    exact (mul_eq_zero.1 hmul0).resolve_left hD0_ne
  by_contra hFn0
  have hne : maxCones.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h_empty ↦
    hFn0 (by dsimp only [F]; rw [h_empty, Finset.sum_empty])
  have hD_dvd_F : D ∣ F := Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C Complex.ofReal_injective hab)
    (fun t ht ↦ Polynomial.dvd_iff_isRoot.2 (hF_root t ht))
  have hle := Polynomial.natDegree_le_of_dvd hD_dvd_F hFn0
  have hD_deg : D.natDegree = Rroots.card := by
    dsimp only [D]; rw [Polynomial.natDegree_prod _ _ fun t _ ↦ Polynomial.X_sub_C_ne_zero _]; simp
  have hlt := hF_deg hne; omega

end BrionLocalization

end TauCeti.Toric.Fan
