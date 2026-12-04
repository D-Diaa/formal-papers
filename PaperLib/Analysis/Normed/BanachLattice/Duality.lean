module

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-!
# Riesz–Kantorovich Dual Supremum, Kakutani AM–AL Duality, and `ℓ^p` Separations

This module constructs the Riesz–Kantorovich supremum on positive linear functionals and continuous
strong dual functionals over normed Riesz spaces, proves Kakutani's `AM`–`AL` dual norm identities
(`StrongDual.norm_add_eq_add_of_hasAMNorm` and
`StrongDual.norm_rieszKantorovichSup_eq_max_of_hasALNorm`), builds the canonical additive unit-norm
functional `NormedSpace.alNormFunctional` on abstract `L`-spaces, and establishes two-dimensional
`ℓ^∞`, `ℓ^1`, and `ℓ^2` separations among `HasAMNorm` and `HasALNorm`.

## Main declarations

- `PositiveLinearMap.rieszKantorovichSupSet`, `PositiveLinearMap.rieszKantorovichSupSet_def`,
  `PositiveLinearMap.mem_rieszKantorovichSupSet_iff`,
  `PositiveLinearMap.rieszKantorovichSupSet_nonempty`,
  `PositiveLinearMap.rieszKantorovichSupCone`, `PositiveLinearMap.rieszKantorovichSupCone_def`,
  `PositiveLinearMap.instPartialOrderReal`, `PositiveLinearMap.le_real_def`,
  `PositiveLinearMap.le_real_iff`, `PositiveLinearMap.bddAbove_rieszKantorovichSupSet`,
  `PositiveLinearMap.rieszKantorovichSupCone_zero`,
  `PositiveLinearMap.rieszKantorovichSupCone_nonneg`,
  `PositiveLinearMap.rieszKantorovichSupCone_add`,
  `PositiveLinearMap.rieszKantorovichSupCone_smul_nonneg`,
  `PositiveLinearMap.rieszKantorovichSup`, `PositiveLinearMap.rieszKantorovichSup_apply`,
  `PositiveLinearMap.rieszKantorovichSup_apply_of_nonneg`,
  `PositiveLinearMap.le_rieszKantorovichSup_left`,
  `PositiveLinearMap.le_rieszKantorovichSup_right`,
  `PositiveLinearMap.rieszKantorovichSup_le_iff`,
  `PositiveLinearMap.instSemilatticeSupReal`: Riesz–Kantorovich supremum and join-semilattice
  structure on `E →ₚ[ℝ] ℝ`.
- `StrongDual.rieszKantorovichSup`, `StrongDual.rieszKantorovichSup_apply`,
  `StrongDual.rieszKantorovichSup_nonneg`, `StrongDual.norm_rieszKantorovichSup_le_add_norm`,
  `StrongDual.max_norm_le_norm_rieszKantorovichSup`, `StrongDual.norm_add_eq_add_of_hasAMNorm`,
  `StrongDual.norm_rieszKantorovichSup_eq_max_of_hasALNorm`: continuous Riesz–Kantorovich supremum
  and Kakutani `AM`–`AL` dual norm identities.
- `NormedSpace.alNormFunctional`, `NormedSpace.alNormFunctional_apply`,
  `NormedSpace.alNormFunctional_apply_of_nonneg`, `NormedSpace.alNormFunctional_nonneg_of_nonneg`,
  `NormedSpace.norm_alNormFunctional_le_one`, `NormedSpace.abs_alNormFunctional_apply_le_norm`,
  `NormedSpace.norm_alNormFunctional`: canonical additive norm functional on `AL`-spaces.
- `not_hasALNorm_pi_fin_two`, `not_hasAMNorm_piLp_one_fin_two`,
  `not_hasAMNorm_euclideanSpace_fin_two`, `not_hasALNorm_euclideanSpace_fin_two`: concrete
  two-dimensional separations on `Fin 2 → ℝ`, `PiLp 1`, and `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Set
open scoped Pointwise

/-! ### Internal Cone-to-Linear Extension Helper -/

section RieszHelpers

private def extendConeRealLinear {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] (σ : E → ℝ)
    (hadd : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → σ (u + v) = σ u + σ v)
    (hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃u : E⦄, 0 ≤ u → σ (c • u) = c * σ u) : E →ₗ[ℝ] ℝ where
  toFun x := σ x⁺ - σ x⁻
  map_add' x y := by
    have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
      sub_eq_sub_iff_add_eq_add.mp <| by
        rw [posPart_sub_negPart]
        conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
        abel
    have hσ := congrArg σ h
    rw [hadd (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
      hadd (negPart_nonneg x) (negPart_nonneg y),
      hadd (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
      hadd (posPart_nonneg x) (posPart_nonneg y)] at hσ
    linarith
  map_smul' c x := by
    have hpos {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁺ = a • z⁺ := by
      rcases ha.eq_or_lt with rfl | hapos
      · simp
      · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
          ((OrderIso.smulRight (β := E) hapos).map_sup z 0).symm
    have hneg {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁻ = a • z⁻ := by
      rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · rw [hpos hc, hneg hc, hsmul hc (posPart_nonneg x), hsmul hc (negPart_nonneg x), mul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
        hsmul hnc (negPart_nonneg x), hsmul hnc (posPart_nonneg x)]
      ring

end RieszHelpers

/-! ### Riesz–Kantorovich Supremum on Positive Linear Functionals -/

namespace PositiveLinearMap

section RieszKantorovich

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- The Riesz–Kantorovich decomposition set `{f y + g (u - y) | 0 ≤ y ≤ u}` at `u : E`. -/
@[expose]
def rieszKantorovichSupSet (f g : E →ₚ[ℝ] ℝ) (u : E) : Set ℝ :=
  {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = f y + g (u - y)}

/-- Definitional equation for `rieszKantorovichSupSet`. -/
theorem rieszKantorovichSupSet_def (f g : E →ₚ[ℝ] ℝ) (u : E) :
    rieszKantorovichSupSet f g u =
      {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = f y + g (u - y)} := rfl

/-- Membership characterization for `rieszKantorovichSupSet f g u`. -/
@[grind =]
theorem mem_rieszKantorovichSupSet_iff {f g : E →ₚ[ℝ] ℝ} {u : E} {r : ℝ} :
    r ∈ rieszKantorovichSupSet f g u ↔
      ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = f y + g (u - y) := Iff.rfl

/-- For `0 ≤ u`, `rieszKantorovichSupSet f g u` is nonempty (witnessed at `y = 0`). -/
theorem rieszKantorovichSupSet_nonempty (f g : E →ₚ[ℝ] ℝ) {u : E} (hu : 0 ≤ u) :
    (rieszKantorovichSupSet f g u).Nonempty :=
  ⟨g u, 0, le_rfl, hu, by simp⟩

/-- Cone-level Riesz–Kantorovich supremum `sSup (rieszKantorovichSupSet f g u)`. -/
noncomputable def rieszKantorovichSupCone (f g : E →ₚ[ℝ] ℝ) (u : E) : ℝ :=
  sSup (rieszKantorovichSupSet f g u)

/-- Definitional equation for `rieszKantorovichSupCone`. -/
theorem rieszKantorovichSupCone_def (f g : E →ₚ[ℝ] ℝ) (u : E) :
    rieszKantorovichSupCone f g u = sSup (rieszKantorovichSupSet f g u) := by rfl

variable [IsOrderedAddMonoid E]

/-- Cone-order partial order on `E →ₚ[ℝ] ℝ` given by
`f ≤ g ↔ ∀ ⦃x : E⦄, 0 ≤ x → f x ≤ g x`. -/
instance instPartialOrderReal : PartialOrder (E →ₚ[ℝ] ℝ) where
  le f g := ∀ ⦃x : E⦄, 0 ≤ x → f x ≤ g x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ hfg hgh _ hx := (hfg hx).trans (hgh hx)
  le_antisymm f g hfg hgf := ext fun x ↦ by
    have hp : f x⁺ = g x⁺ := le_antisymm (hfg (posPart_nonneg x)) (hgf (posPart_nonneg x))
    have hn : f x⁻ = g x⁻ := le_antisymm (hfg (negPart_nonneg x)) (hgf (negPart_nonneg x))
    rw [← posPart_sub_negPart x, map_sub, map_sub, hp, hn]

/-- Defining equality for the cone order on `E →ₚ[ℝ] ℝ`. -/
theorem le_real_def (f g : E →ₚ[ℝ] ℝ) :
    (f ≤ g) = ∀ ⦃x : E⦄, 0 ≤ x → f x ≤ g x := rfl

/-- Pointwise cone-order characterization of `f ≤ g` in `E →ₚ[ℝ] ℝ`. -/
@[grind =]
theorem le_real_iff {f g : E →ₚ[ℝ] ℝ} :
    f ≤ g ↔ ∀ ⦃x : E⦄, 0 ≤ x → f x ≤ g x := Iff.rfl

/-- `rieszKantorovichSupSet f g u` is bounded above by `f u + g u`. -/
theorem bddAbove_rieszKantorovichSupSet (f g : E →ₚ[ℝ] ℝ) (u : E) :
    BddAbove (rieszKantorovichSupSet f g u) := by
  refine ⟨f u + g u, ?_⟩
  rintro _ ⟨y, hy0, hyu, rfl⟩
  exact add_le_add (OrderHomClass.mono f hyu) (OrderHomClass.mono g (sub_le_self u hy0))

/-- At `0`, the cone-level Riesz–Kantorovich supremum vanishes. -/
@[simp, grind =]
theorem rieszKantorovichSupCone_zero (f g : E →ₚ[ℝ] ℝ) :
    rieszKantorovichSupCone f g 0 = 0 := by
  rw [rieszKantorovichSupCone_def]
  refine le_antisymm (csSup_le (rieszKantorovichSupSet_nonempty f g le_rfl) ?_)
    (le_csSup (bddAbove_rieszKantorovichSupSet f g 0) ⟨0, le_rfl, le_rfl, by simp⟩)
  rintro r ⟨y, hy0, hyu, rfl⟩
  obtain rfl : y = 0 := le_antisymm hyu hy0
  simp

/-- Nonnegativity of `rieszKantorovichSupCone f g u` for `0 ≤ u`. -/
theorem rieszKantorovichSupCone_nonneg (f g : E →ₚ[ℝ] ℝ) {u : E} (hu : 0 ≤ u) :
    0 ≤ rieszKantorovichSupCone f g u := by
  rw [rieszKantorovichSupCone_def]
  exact le_csSup_of_le (bddAbove_rieszKantorovichSupSet f g u)
    (b := g u) ⟨0, le_rfl, hu, by simp⟩ (g.map_nonneg hu)

/-- Additivity of `rieszKantorovichSupCone f g` on nonnegative vectors `0 ≤ u₁, u₂` via Riesz
decomposition. -/
theorem rieszKantorovichSupCone_add (f g : E →ₚ[ℝ] ℝ) {u₁ u₂ : E}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    rieszKantorovichSupCone f g (u₁ + u₂) =
      rieszKantorovichSupCone f g u₁ + rieszKantorovichSupCone f g u₂ := by
  rw [rieszKantorovichSupCone_def, rieszKantorovichSupCone_def, rieszKantorovichSupCone_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (rieszKantorovichSupSet_nonempty f g (add_nonneg hu₁ hu₂)) ?_
    rintro r ⟨z, hz0, hzu, rfl⟩
    let y₁ := z ⊓ u₁
    let y₂ := z - y₁
    have hy₂u : y₂ ≤ u₂ := by
      dsimp [y₂, y₁]
      rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg]
      exact sup_le hu₂ (sub_le_iff_le_add'.mpr hzu)
    have hz_eq : z = y₁ + y₂ := (add_sub_cancel y₁ z).symm
    have hsub_eq : u₁ + u₂ - (y₁ + y₂) = (u₁ - y₁) + (u₂ - y₂) := by abel
    rw [hz_eq, hsub_eq, map_add, map_add]
    have h1 := le_csSup (bddAbove_rieszKantorovichSupSet f g u₁)
      ⟨y₁, le_inf hz0 hu₁, inf_le_right, rfl⟩
    have h2 := le_csSup (bddAbove_rieszKantorovichSupSet f g u₂)
      ⟨y₂, sub_nonneg.mpr inf_le_left, hy₂u, rfl⟩
    linarith
  · rw [← csSup_add (rieszKantorovichSupSet_nonempty f g hu₁)
      (bddAbove_rieszKantorovichSupSet f g u₁) (rieszKantorovichSupSet_nonempty f g hu₂)
      (bddAbove_rieszKantorovichSupSet f g u₂)]
    refine csSup_le ((rieszKantorovichSupSet_nonempty f g hu₁).add
      (rieszKantorovichSupSet_nonempty f g hu₂)) ?_
    rintro _ ⟨_, ⟨y₁, hy₁0, hy₁u, rfl⟩, _, ⟨y₂, hy₂0, hy₂u, rfl⟩, rfl⟩
    refine le_csSup (bddAbove_rieszKantorovichSupSet f g (u₁ + u₂))
      ⟨y₁ + y₂, add_nonneg hy₁0 hy₂0, add_le_add hy₁u hy₂u, ?_⟩
    rw [map_add, show u₁ + u₂ - (y₁ + y₂) = (u₁ - y₁) + (u₂ - y₂) by abel, map_add]
    ring

variable [PosSMulMono ℝ E]

/-- Nonnegative scalar homogeneity of `rieszKantorovichSupCone f g` on `0 ≤ u`. -/
theorem rieszKantorovichSupCone_smul_nonneg (f g : E →ₚ[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    {u : E} (hu : 0 ≤ u) :
    rieszKantorovichSupCone f g (c • u) = c * rieszKantorovichSupCone f g u := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [rieszKantorovichSupCone_def, rieszKantorovichSupCone_def]
    refine le_antisymm (csSup_le (rieszKantorovichSupSet_nonempty f g (smul_nonneg hc_pos.le hu))
      fun _ ⟨y, hy0, hycu, hr⟩ ↦ ?_) ?_
    · subst hr
      have hzu : c⁻¹ • y ≤ u := by
        simpa [hc_pos.ne'] using smul_le_smul_of_nonneg_left hycu (inv_nonneg.mpr hc_pos.le)
      have hle := le_csSup (bddAbove_rieszKantorovichSupSet f g u)
        ⟨c⁻¹ • y, smul_nonneg (inv_nonneg.mpr hc_pos.le) hy0, hzu, rfl⟩
      have hy_eq : c • (c⁻¹ • y) = y := smul_inv_smul₀ hc_pos.ne' y
      have hval : f y + g (c • u - y) = c * (f (c⁻¹ • y) + g (u - c⁻¹ • y)) := by
        have hsub : c • u - y = c • (u - c⁻¹ • y) := by rw [smul_sub, hy_eq]
        rw [hsub, map_smul, smul_eq_mul, ← hy_eq, map_smul, smul_eq_mul,
          smul_inv_smul₀ hc_pos.ne', ← mul_add]
      exact hval ▸ mul_le_mul_of_nonneg_left hle hc_pos.le
    · change c • sSup (rieszKantorovichSupSet f g u) ≤
        sSup (rieszKantorovichSupSet f g (c • u))
      rw [← Real.sSup_smul_of_nonneg hc_pos.le]
      refine csSup_le ((rieszKantorovichSupSet_nonempty f g hu).smul_set) ?_
      rintro _ ⟨r, ⟨z, hz0, hzu, rfl⟩, rfl⟩
      refine le_csSup (bddAbove_rieszKantorovichSupSet f g (c • u))
        ⟨c • z, smul_nonneg hc_pos.le hz0, smul_le_smul_of_nonneg_left hzu hc_pos.le, ?_⟩
      change c * (f z + g (u - z)) = f (c • z) + g (c • u - c • z)
      rw [← smul_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add]

/-- The *Riesz–Kantorovich supremum* of two positive linear functionals on a real Riesz space `E`,
extending `rieszKantorovichSupCone f g` via `x⁺` minus `x⁻`. -/
noncomputable def rieszKantorovichSup (f g : E →ₚ[ℝ] ℝ) : E →ₚ[ℝ] ℝ :=
  mk₀ (extendConeRealLinear (rieszKantorovichSupCone f g)
    (fun _ _ hu hv ↦ rieszKantorovichSupCone_add f g hu hv)
    (fun _ hc _ hu ↦ rieszKantorovichSupCone_smul_nonneg f g hc hu))
    fun u hu ↦ by
      change 0 ≤ rieszKantorovichSupCone f g u⁺ - rieszKantorovichSupCone f g u⁻
      rw [posPart_eq_self.mpr hu, negPart_eq_zero.mpr hu, rieszKantorovichSupCone_zero, sub_zero]
      exact rieszKantorovichSupCone_nonneg f g hu

/-- Evaluation of `rieszKantorovichSup f g` via positive and negative parts `x⁺` and `x⁻`. -/
@[simp, grind =]
theorem rieszKantorovichSup_apply (f g : E →ₚ[ℝ] ℝ) (x : E) :
    rieszKantorovichSup f g x =
      rieszKantorovichSupCone f g x⁺ - rieszKantorovichSupCone f g x⁻ := by rfl

/-- On `0 ≤ u`, `rieszKantorovichSup f g u` coincides with `sSup (rieszKantorovichSupSet f g u)`. -/
theorem rieszKantorovichSup_apply_of_nonneg (f g : E →ₚ[ℝ] ℝ) {u : E} (hu : 0 ≤ u) :
    rieszKantorovichSup f g u = sSup (rieszKantorovichSupSet f g u) := by
  rw [rieszKantorovichSup_apply, posPart_eq_self.mpr hu, negPart_eq_zero.mpr hu,
    rieszKantorovichSupCone_zero, sub_zero, rieszKantorovichSupCone_def]

/-- `f ≤ rieszKantorovichSup f g` in the cone order on `E →ₚ[ℝ] ℝ`. -/
theorem le_rieszKantorovichSup_left (f g : E →ₚ[ℝ] ℝ) :
    f ≤ rieszKantorovichSup f g := fun u hu ↦ by
  rw [rieszKantorovichSup_apply_of_nonneg f g hu]
  exact le_csSup (bddAbove_rieszKantorovichSupSet f g u) ⟨u, hu, le_rfl, by simp⟩

/-- `g ≤ rieszKantorovichSup f g` in the cone order on `E →ₚ[ℝ] ℝ`. -/
theorem le_rieszKantorovichSup_right (f g : E →ₚ[ℝ] ℝ) : g ≤ rieszKantorovichSup f g :=
  fun u hu ↦ by
    rw [rieszKantorovichSup_apply_of_nonneg f g hu]
    exact le_csSup (bddAbove_rieszKantorovichSupSet f g u) ⟨0, le_rfl, hu, by simp⟩

/-- Least-upper-bound universal property of `rieszKantorovichSup` in the cone order. -/
@[simp, grind =]
theorem rieszKantorovichSup_le_iff {f g h : E →ₚ[ℝ] ℝ} :
    rieszKantorovichSup f g ≤ h ↔ f ≤ h ∧ g ≤ h := by
  refine ⟨fun hh ↦ ⟨(le_rieszKantorovichSup_left f g).trans hh,
    (le_rieszKantorovichSup_right f g).trans hh⟩, fun ⟨hfh, hgh⟩ u hu ↦ ?_⟩
  rw [rieszKantorovichSup_apply_of_nonneg f g hu]
  refine csSup_le (rieszKantorovichSupSet_nonempty f g hu) fun _ ⟨y, hy0, hyu, hr⟩ ↦ ?_
  calc _ = f y + g (u - y) := hr
    _ ≤ h y + h (u - y) := add_le_add (hfh hy0) (hgh (sub_nonneg.mpr hyu))
    _ = h u := by rw [← map_add, add_sub_cancel]

/-- Join-semilattice structure on `E →ₚ[ℝ] ℝ` given by the Riesz–Kantorovich supremum. -/
noncomputable instance instSemilatticeSupReal : SemilatticeSup (E →ₚ[ℝ] ℝ) where
  sup := rieszKantorovichSup
  le_sup_left := le_rieszKantorovichSup_left
  le_sup_right := le_rieszKantorovichSup_right
  sup_le _ _ _ hfh hgh := rieszKantorovichSup_le_iff.mpr ⟨hfh, hgh⟩

end RieszKantorovich

end PositiveLinearMap

/-! ### Kakutani AM–AL Duality and Canonical Norm Functional -/

namespace StrongDual

section RieszKantorovichDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E]

private lemma opNorm_eq_sSup_apply_nonneg_closedBall (f : StrongDual ℝ E)
    (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) :
    ‖f‖ = sSup {r : ℝ | ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r = f x} := by
  rw [ContinuousLinearMap.opNorm_eq_sSup_nonneg_closedBall f hf]
  congr 1; ext r
  exact ⟨fun ⟨x, hx0, hx1, hr⟩ ↦ ⟨x, hx0, hx1, by
      rwa [Real.norm_eq_abs, abs_of_nonneg (hf hx0)] at hr⟩,
    fun ⟨x, hx0, hx1, hr⟩ ↦ ⟨x, hx0, hx1, by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf hx0), hr]⟩⟩

private lemma norm_rieszKantorovichSup_bound (f g : StrongDual ℝ E)
    (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x)
    (hg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ g x) (x : E) :
    ‖(PositiveLinearMap.rieszKantorovichSup
        (PositiveLinearMap.mk₀ f.toLinearMap fun _ hx ↦ hf hx)
        (PositiveLinearMap.mk₀ g.toLinearMap fun _ hx ↦ hg hx)).toLinearMap x‖ ≤
      (‖f‖ + ‖g‖) * ‖x‖ := by
  let fₚ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ f.toLinearMap fun _ hx ↦ hf hx
  let gₚ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ g.toLinearMap fun _ hx ↦ hg hx
  let hₚ : E →ₚ[ℝ] ℝ := PositiveLinearMap.rieszKantorovichSup fₚ gₚ
  change ‖hₚ x‖ ≤ (‖f‖ + ‖g‖) * ‖x‖
  rw [Real.norm_eq_abs]
  have hp := PositiveLinearMap.rieszKantorovichSupCone_nonneg fₚ gₚ (posPart_nonneg x)
  have hn := PositiveLinearMap.rieszKantorovichSupCone_nonneg fₚ gₚ (negPart_nonneg x)
  have habs : |hₚ x| ≤ hₚ |x| := by
    rw [PositiveLinearMap.rieszKantorovichSup_apply]
    have h1 := (abs_sub (PositiveLinearMap.rieszKantorovichSupCone fₚ gₚ x⁺)
      (PositiveLinearMap.rieszKantorovichSupCone fₚ gₚ x⁻)).trans_eq
      (by rw [abs_of_nonneg hp, abs_of_nonneg hn])
    rw [← PositiveLinearMap.rieszKantorovichSupCone_add fₚ gₚ
        (posPart_nonneg x) (negPart_nonneg x), posPart_add_negPart] at h1
    rwa [PositiveLinearMap.rieszKantorovichSup_apply_of_nonneg fₚ gₚ (abs_nonneg x),
      ← PositiveLinearMap.rieszKantorovichSupCone_def]
  refine habs.trans ?_
  rw [PositiveLinearMap.rieszKantorovichSup_apply_of_nonneg fₚ gₚ (abs_nonneg x)]
  refine csSup_le (PositiveLinearMap.rieszKantorovichSupSet_nonempty fₚ gₚ (abs_nonneg x)) ?_
  rintro r ⟨y, hy0, hyx, rfl⟩
  have hynorm := (norm_le_norm_of_nonneg_of_le hy0 hyx).trans_eq (norm_abs_eq_norm x)
  have hsubnorm := (norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr hyx)
    (sub_le_self |x| hy0)).trans_eq (norm_abs_eq_norm x)
  have hfy : fₚ y ≤ ‖f‖ * ‖x‖ := (Real.le_norm_self (f y)).trans
    ((f.le_opNorm y).trans (mul_le_mul_of_nonneg_left hynorm (norm_nonneg f)))
  have hgy : gₚ (|x| - y) ≤ ‖g‖ * ‖x‖ := (Real.le_norm_self (g (|x| - y))).trans
    ((g.le_opNorm (|x| - y)).trans (mul_le_mul_of_nonneg_left hsubnorm (norm_nonneg g)))
  linarith

/-- Continuous Riesz–Kantorovich supremum in `StrongDual ℝ E` for two continuous positive linear
functionals `f, g : StrongDual ℝ E`. -/
noncomputable def rieszKantorovichSup (f g : StrongDual ℝ E)
    (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x)
    (hg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ g x) : StrongDual ℝ E :=
  (PositiveLinearMap.rieszKantorovichSup
    (PositiveLinearMap.mk₀ f.toLinearMap fun _ hx ↦ hf hx)
    (PositiveLinearMap.mk₀ g.toLinearMap fun _ hx ↦ hg hx)).toLinearMap.mkContinuous
    (‖f‖ + ‖g‖) (norm_rieszKantorovichSup_bound f g hf hg)

/-- Evaluation of `StrongDual.rieszKantorovichSup` agrees with
`PositiveLinearMap.rieszKantorovichSup`. -/
@[simp, grind =]
theorem rieszKantorovichSup_apply (f g : StrongDual ℝ E)
    (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x)
    (hg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ g x) (x : E) :
    rieszKantorovichSup f g hf hg x =
      PositiveLinearMap.rieszKantorovichSup
        (PositiveLinearMap.mk₀ f.toLinearMap fun _ hx ↦ hf hx)
        (PositiveLinearMap.mk₀ g.toLinearMap fun _ hx ↦ hg hx) x := by rfl

/-- `rieszKantorovichSup f g hf hg` maps nonnegative vectors to nonnegative reals. -/
theorem rieszKantorovichSup_nonneg (f g : StrongDual ℝ E)
    (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) (hg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ g x)
    {x : E} (hx : 0 ≤ x) :
    0 ≤ rieszKantorovichSup f g hf hg x := by
  rw [rieszKantorovichSup_apply]
  exact (PositiveLinearMap.rieszKantorovichSup
    (PositiveLinearMap.mk₀ f.toLinearMap fun _ hu ↦ hf hu)
    (PositiveLinearMap.mk₀ g.toLinearMap fun _ hu ↦ hg hu)).map_nonneg hx

/-- Triangle upper bound `‖rieszKantorovichSup f g hf hg‖ ≤ ‖f‖ + ‖g‖`. -/
theorem norm_rieszKantorovichSup_le_add_norm (f g : StrongDual ℝ E)
    (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) (hg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ g x) :
    ‖rieszKantorovichSup f g hf hg‖ ≤ ‖f‖ + ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (add_nonneg (norm_nonneg f) (norm_nonneg g))
    (norm_rieszKantorovichSup_bound f g hf hg)

/-- Monotonicity lower bound `max ‖f‖ ‖g‖ ≤ ‖rieszKantorovichSup f g hf hg‖`. -/
theorem max_norm_le_norm_rieszKantorovichSup (f g : StrongDual ℝ E)
    (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) (hg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ g x) :
    max ‖f‖ ‖g‖ ≤ ‖rieszKantorovichSup f g hf hg‖ := by
  let fₚ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ f.toLinearMap fun _ hx ↦ hf hx
  let gₚ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ g.toLinearMap fun _ hx ↦ hg hx
  let h := rieszKantorovichSup f g hf hg
  refine max_le ?_ ?_
  · rw [opNorm_eq_sSup_apply_nonneg_closedBall f hf]
    refine csSup_le ⟨0, 0, le_rfl, by simp, by simp⟩ fun _ ⟨x, hx0, hx1, hr⟩ ↦ ?_
    have hfx : f x ≤ h x := by
      rw [show h x = PositiveLinearMap.rieszKantorovichSup fₚ gₚ x from
        rieszKantorovichSup_apply f g hf hg x]
      exact PositiveLinearMap.le_rieszKantorovichSup_left fₚ gₚ hx0
    exact hr ▸ hfx.trans ((Real.le_norm_self (h x)).trans
      ((h.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg h) hx1)))
  · rw [opNorm_eq_sSup_apply_nonneg_closedBall g hg]
    refine csSup_le ⟨0, 0, le_rfl, by simp, by simp⟩ fun _ ⟨x, hx0, hx1, hr⟩ ↦ ?_
    have hgx : g x ≤ h x := by
      rw [show h x = PositiveLinearMap.rieszKantorovichSup fₚ gₚ x from
        rieszKantorovichSup_apply f g hf hg x]
      exact PositiveLinearMap.le_rieszKantorovichSup_right fₚ gₚ hx0
    exact hr ▸ hgx.trans ((Real.le_norm_self (h x)).trans
      ((h.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg h) hx1)))

/-- **Kakutani dual `AL`-additivity of `AM`-spaces**: if `E` has an `AM`-norm, then
`‖f + g‖ = ‖f‖ + ‖g‖` for all continuous positive linear functionals `f, g : StrongDual ℝ E`.
-/
theorem norm_add_eq_add_of_hasAMNorm [HasAMNorm E] (f g : StrongDual ℝ E)
    (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) (hg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ g x) :
    ‖f + g‖ = ‖f‖ + ‖g‖ := by
  refine le_antisymm (norm_add_le f g) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨_, ⟨x, hx0, hx1, rfl⟩, hfx⟩ := exists_lt_of_lt_csSup
    (s := {r : ℝ | ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r = f x})
    ⟨(0 : ℝ), (0 : E), le_rfl, by simp, by simp⟩
    (show ‖f‖ - ε / 2 < sSup {r : ℝ | ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r = f x} by
      rw [← opNorm_eq_sSup_apply_nonneg_closedBall f hf]; linarith [half_pos hε])
  obtain ⟨_, ⟨y, hy0, hy1, rfl⟩, hgy⟩ := exists_lt_of_lt_csSup
    (s := {r : ℝ | ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r = g x})
    ⟨(0 : ℝ), (0 : E), le_rfl, by simp, by simp⟩
    (show ‖g‖ - ε / 2 < sSup {r : ℝ | ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r = g x} by
      rw [← opNorm_eq_sSup_apply_nonneg_closedBall g hg]; linarith [half_pos hε])
  let z : E := x ⊔ y
  have hz1 : ‖z‖ ≤ 1 := by
    dsimp [z]; rw [HasAMNorm.norm_sup_eq_max hx0 hy0]; exact max_le hx1 hy1
  have hmonof : Monotone f := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hf hab
  have hmonog : Monotone g := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hg hab
  have hfgz : f z + g z ≤ ‖f + g‖ := (Real.le_norm_self ((f + g) z)).trans
    (((f + g).le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) hz1))
  linarith [hmonof (le_sup_left : x ≤ z), hmonog (le_sup_right : y ≤ z)]

/-- **Kakutani dual `AM`-maximization of `AL`-spaces**: if `E` has an `AL`-norm, then
`‖rieszKantorovichSup f g hf hg‖ = max ‖f‖ ‖g‖` for all continuous positive `f, g`. -/
theorem norm_rieszKantorovichSup_eq_max_of_hasALNorm [HasALNorm E] (f g : StrongDual ℝ E)
    (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) (hg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ g x) :
    ‖rieszKantorovichSup f g hf hg‖ = max ‖f‖ ‖g‖ := by
  refine le_antisymm ?_ (max_norm_le_norm_rieszKantorovichSup f g hf hg)
  rw [opNorm_eq_sSup_apply_nonneg_closedBall (rieszKantorovichSup f g hf hg)
    fun _ hx ↦ rieszKantorovichSup_nonneg f g hf hg hx]
  refine csSup_le ⟨0, 0, le_rfl, by simp, by simp⟩ fun _ ⟨u, hu0, hu1, hr⟩ ↦ hr ▸ ?_
  let fₚ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ f.toLinearMap fun _ hx ↦ hf hx
  let gₚ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ g.toLinearMap fun _ hx ↦ hg hx
  rw [rieszKantorovichSup_apply,
    PositiveLinearMap.rieszKantorovichSup_apply_of_nonneg fₚ gₚ hu0]
  refine csSup_le (PositiveLinearMap.rieszKantorovichSupSet_nonempty fₚ gₚ hu0) ?_
  rintro s ⟨y, hy0, hyu, rfl⟩
  have hadd_norm : ‖y‖ + ‖u - y‖ = ‖u‖ := by
    rw [← HasALNorm.norm_add_eq_add hy0 (sub_nonneg.mpr hyu), add_sub_cancel]
  have hfy : fₚ y ≤ max ‖f‖ ‖g‖ * ‖y‖ := (Real.le_norm_self (f y)).trans
    ((f.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (le_max_left ‖f‖ ‖g‖) (norm_nonneg y)))
  have hgy : gₚ (u - y) ≤ max ‖f‖ ‖g‖ * ‖u - y‖ :=
    (Real.le_norm_self (g (u - y))).trans ((g.le_opNorm (u - y)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ‖f‖ ‖g‖) (norm_nonneg (u - y))))
  calc fₚ y + gₚ (u - y) ≤ max ‖f‖ ‖g‖ * (‖y‖ + ‖u - y‖) := by linarith
    _ = max ‖f‖ ‖g‖ * ‖u‖ := by rw [hadd_norm]
    _ ≤ max ‖f‖ ‖g‖ := mul_le_of_le_one_right (le_max_of_le_left (norm_nonneg f)) hu1

end RieszKantorovichDual

end StrongDual

namespace NormedSpace

section ALNormFunctional

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [HasALNorm E] [NormedSpace ℝ E] [PosSMulMono ℝ E]

/-- Canonical additive norm functional `x ↦ ‖x⁺‖ - ‖x⁻‖` on an `AL`-space `E`. -/
noncomputable def alNormFunctional : StrongDual ℝ E :=
  LinearMap.mkContinuous
    (extendConeRealLinear (fun x : E ↦ ‖x‖) (fun _ _ hx hy ↦ HasALNorm.norm_add_eq_add hx hy)
      fun c hc x _ ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc])
    1 fun x ↦ by
      simpa [extendConeRealLinear, Real.norm_eq_abs, posPart_sub_negPart] using
        abs_norm_sub_norm_le x⁺ x⁻

/-- Evaluation formula `alNormFunctional x = ‖x⁺‖ - ‖x⁻‖` on an `AL`-space. -/
@[simp, grind =]
theorem alNormFunctional_apply (x : E) :
    alNormFunctional x = ‖x⁺‖ - ‖x⁻‖ := by
  simp [alNormFunctional, extendConeRealLinear]

/-- On the nonnegative cone `0 ≤ x`, `alNormFunctional` evaluates to `‖x‖`. -/
theorem alNormFunctional_apply_of_nonneg {x : E} (hx : 0 ≤ x) : alNormFunctional x = ‖x‖ := by
  rw [alNormFunctional_apply, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx, norm_zero, sub_zero]

/-- `alNormFunctional` is nonnegative on the nonnegative cone. -/
theorem alNormFunctional_nonneg_of_nonneg {x : E} (hx : 0 ≤ x) : 0 ≤ alNormFunctional x :=
  alNormFunctional_apply_of_nonneg hx ▸ norm_nonneg x

/-- Operator norm upper bound `‖alNormFunctional‖ ≤ 1`. -/
theorem norm_alNormFunctional_le_one : ‖(alNormFunctional : StrongDual ℝ E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun x ↦ by
    simpa [extendConeRealLinear, Real.norm_eq_abs, posPart_sub_negPart] using
      abs_norm_sub_norm_le x⁺ x⁻

/-- Pointwise contraction bound `|alNormFunctional x| ≤ ‖x‖`. -/
theorem abs_alNormFunctional_apply_le_norm (x : E) : |alNormFunctional x| ≤ ‖x‖ := by
  calc |alNormFunctional x| = ‖alNormFunctional x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(alNormFunctional : StrongDual ℝ E)‖ * ‖x‖ :=
      (alNormFunctional : StrongDual ℝ E).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right norm_alNormFunctional_le_one (norm_nonneg x)
    _ = ‖x‖ := one_mul ‖x‖

/-- When `E` is nontrivial, the canonical `AL` norm functional has operator norm `1`. -/
@[simp, grind =]
theorem norm_alNormFunctional [Nontrivial E] : ‖(alNormFunctional : StrongDual ℝ E)‖ = 1 := by
  refine le_antisymm norm_alNormFunctional_le_one ?_
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hv : ∃ v : E, 0 ≤ v ∧ v ≠ 0 := by
    by_cases hp : e⁺ = 0
    · exact ⟨e⁻, negPart_nonneg e, fun hn ↦ he <| by rw [← posPart_sub_negPart e, hp, hn, sub_zero]⟩
    · exact ⟨e⁺, posPart_nonneg e, hp⟩
  obtain ⟨v, hv0, hvne⟩ := hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  let u : E := ‖v‖⁻¹ • v
  have hunorm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  calc (1 : ℝ) = alNormFunctional u := by
        rw [alNormFunctional_apply_of_nonneg (smul_nonneg (inv_nonneg.mpr hvpos.le) hv0), hunorm]
    _ ≤ ‖alNormFunctional u‖ := Real.le_norm_self _
    _ ≤ ‖(alNormFunctional : StrongDual ℝ E)‖ * ‖u‖ :=
      (alNormFunctional : StrongDual ℝ E).le_opNorm u
    _ = ‖(alNormFunctional : StrongDual ℝ E)‖ := by rw [hunorm, mul_one]

end ALNormFunctional

end NormedSpace

/-! ### Concrete Three-Space Separations on `ℓ^∞_2(ℝ)`, `ℓ^1_2(ℝ)`, and `ℓ^2_2(ℝ)` -/

/-- `ℓ^∞_2(ℝ) = (Fin 2 → ℝ)` does not have an abstract `L`-norm (`HasALNorm`). -/
theorem not_hasALNorm_pi_fin_two : ¬ HasALNorm (Fin 2 → ℝ) := by
  intro h
  have h1 := @HasALNorm.norm_add_eq_add (Fin 2 → ℝ) _ _ h ![1, 0] ![0, 1]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
  have hn0 : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 := by rw [Pi.norm_def]; simp [Fin.univ_succ]
  have hn1 : ‖(![0, 1] : Fin 2 → ℝ)‖ = 1 := by rw [Pi.norm_def]; simp [Fin.univ_succ]
  have hnsum : ‖(![1, 0] + ![0, 1] : Fin 2 → ℝ)‖ = 1 := by
    rw [Pi.norm_def]; simp [Fin.univ_succ]
  linarith

/-- `ℓ^1_2(ℝ) = PiLp 1 (fun _ : Fin 2 ↦ ℝ)` does not have an abstract `M`-norm. -/
theorem not_hasAMNorm_piLp_one_fin_two : ¬ HasAMNorm (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  intro h
  let e0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
  let e1 : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![0, 1]
  have h1 := @HasAMNorm.norm_sup_eq_max _ _ _ h e0 e1
    (fun i ↦ by fin_cases i <;> simp [e0]) (fun i ↦ by fin_cases i <;> simp [e1])
  have hn0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  have hn1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  have hnsup : ‖e0 ⊔ e1‖ = 2 := by
    have hsup : e0 ⊔ e1 = WithLp.toLp 1 ![1, 1] := by
      ext i; change (e0.ofLp ⊔ e1.ofLp) i = (![1, 1] : Fin 2 → ℝ) i
      fin_cases i <;> simp [e0, e1]
    rw [hsup]; norm_num [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  rw [hn0, hn1, hnsup, max_self] at h1
  norm_num at h1

/-- `ℓ^2_2(ℝ) = EuclideanSpace ℝ (Fin 2)` does not have an abstract `M`-norm (`HasAMNorm`). -/
theorem not_hasAMNorm_euclideanSpace_fin_two : ¬ HasAMNorm (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h1 := @HasAMNorm.norm_sup_eq_max _ _ _ h e0 e1
    (fun i ↦ by fin_cases i <;> simp [e0]) (fun i ↦ by fin_cases i <;> simp [e1])
  have hn0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hn1 : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hnsup : ‖e0 ⊔ e1‖ ^ 2 = 2 := by
    have hsup : e0 ⊔ e1 = WithLp.toLp 2 ![1, 1] := by
      ext i; change (e0.ofLp ⊔ e1.ofLp) i = (![1, 1] : Fin 2 → ℝ) i
      fin_cases i <;> simp [e0, e1]
    rw [hsup, EuclideanSpace.real_norm_sq_eq]; norm_num [Fin.sum_univ_two]
  rw [hn0, hn1, max_self] at h1
  rw [h1] at hnsup; norm_num at hnsup

/-- `ℓ^2_2(ℝ) = EuclideanSpace ℝ (Fin 2)` does not have an abstract `L`-norm (`HasALNorm`). -/
theorem not_hasALNorm_euclideanSpace_fin_two : ¬ HasALNorm (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h1 := @HasALNorm.norm_add_eq_add _ _ _ h e0 e1
    (fun i ↦ by fin_cases i <;> simp [e0]) (fun i ↦ by fin_cases i <;> simp [e1])
  have hn0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hn1 : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hnsum : ‖e0 + e1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; norm_num [e0, e1, Fin.sum_univ_two]
  rw [hn0, hn1] at h1
  rw [h1] at hnsum; norm_num at hnsum

end
