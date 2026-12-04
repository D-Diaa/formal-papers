module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Group.Measure
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Bessel–Poincaré Series, Relative Orbital Integrals, and Sauvageot Spectral Isolation

This module develops the geometric and spectral theory of Bessel–Poincaré series and relative
orbital integrals `J_γ(f)` for a group `G` equipped with stabilizer or unipotent subgroups
`H₁, H₂ : Subgroup G` and unitary characters `ψ₁ : H₁ →* Circle`, `ψ₂ : H₂ →* Circle`, together
with its bridge to `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity`
(Jacquet–Rallis 2011; Baruch–Mao 2007; Zhang 2014; Sauvageot 1997). All results are proved
unconditionally under standard Lean axioms.

1. **Character compatibility and Bruhat cell dichotomy (`IsRelevantCell`, `IsRegularCell`)**:
   invariance of character compatibility along double cosets `H₁ γ H₂` and group inversion,
   identical vanishing of `(H₁, ψ₁; H₂, ψ₂)`-bi-equivariant orbital kernels on incompatible cells,
   regularity `H₁ ⊓ γ H₂ γ⁻¹ = ⊥` (`cellStabilizer`), automatic character compatibility of regular
   cells, and injectivity of `(h₁, h₂) ↦ h₁⁻¹ γ h₂` iff `IsRegularCell H₁ H₂ γ`.
2. **Haar and finite relative orbital integrals (`haarRelativeOrbitalIntegral`,
   `relativeOrbitalIntegral`)**: left-Haar character-incompatibility vanishing for arbitrary test
   functions, counting-measure specialization, linearity, `(H₁, ψ₁; H₂, ψ₂)`-bi-equivariance in
   `γ`, Hermitian involution symmetry `J_{γ⁻¹}(f^*) = star (J_γ f)` under
   `groupInvolution f g = star (f g⁻¹)`, and closed-form evaluation on regular Bruhat cells.
3. **Bessel–Poincaré series and Fubini double-coset unfolding (`haarBesselPoincareSeries`,
   `besselPoincareSeries`)**: left `(H₁, ψ₁)`-equivariance, measure-theoretic and finite Fubini
   unfolding of `P_{ψ₁}` paired against `ψ₂` into `J_γ(f)`, elimination of irrelevant Bruhat cells,
   and full finite-group Bruhat double-coset decomposition over `DoubleCoset.Quotient` weighted by
   `(Fintype.card (cellStabilizer H₁ H₂ c.out))⁻¹`.
4. **Bessel–Plancherel spectral expansion and Sauvageot–Bessel spectral isolation**: unitary
   Hilbert-space representation operators (`repGroupAlgebraOp`), Bessel isotypic projectors
   (`besselIsotypicProj`), Parseval positivity `∑_γ J_γ(f^* ⋆ f) ⟨v, π(γ) v⟩ = ‖π(f) P_ψ v‖² ≥ 0`,
   the Radon–Nikodym Bessel spectral measure `besselSpectralMeasure μ B = |B(θ)|² dμ(θ)`,
   quantitative single-level window bounds, and the combined Sauvageot–Bessel spectral isolation
   theorem on continuity sets (`sauvageot_bessel_spectral_isolation`).
5. **Concrete `GL₂` unipotent realizations and incompatibility sharpness**: upper-triangular
   unipotent subgroup `unipotentUpperSubgroup R ≤ GL₂(R)` (`R ≃ unipotentUpperSubgroup R`) and long
   Weyl element `weylLongGL2 R` satisfying `IsRegularCell` over every commutative ring `R`,
   nontrivial generic character `genericCharGL2F2` on non-abelian `GL₂(𝔽₂)`, explicit evaluation on
   Weyl and identity cells, and sharpness counterexamples showing identical vanishing of `J_1`
   whenever `ψ₁ ≠ ψ₂`.

## Main definitions

* `SauvageotPlancherel.IsRelevantCell`, `SauvageotPlancherel.IsBesselBiEquivariant`,
  `SauvageotPlancherel.cellStabilizer`, `SauvageotPlancherel.IsRegularCell`,
  `SauvageotPlancherel.doubleCosetMap`.
* `SauvageotPlancherel.groupInvolution`, `SauvageotPlancherel.haarRelativeOrbitalIntegral`,
  `SauvageotPlancherel.relativeOrbitalIntegral`.
* `SauvageotPlancherel.haarBesselPoincareSeries`, `SauvageotPlancherel.besselPoincareSeries`.
* `SauvageotPlancherel.UnitaryGroupRep`, `SauvageotPlancherel.repGroupAlgebraOp`,
  `SauvageotPlancherel.besselIsotypicProj`, `SauvageotPlancherel.groupConvStar`,
  `SauvageotPlancherel.besselPeriodWeight`, `SauvageotPlancherel.besselSpectralMeasure`.
* `SauvageotPlancherel.unipotentUpperMat`, `SauvageotPlancherel.unipotentUpperHom`,
  `SauvageotPlancherel.unipotentUpperSubgroup`, `SauvageotPlancherel.unipotentUpperEquiv`,
  `SauvageotPlancherel.weylLongGL2`, `SauvageotPlancherel.zmod2CircleHom`,
  `SauvageotPlancherel.genericCharGL2F2`.

## Main results

* `SauvageotPlancherel.besselBiEquivariant_eq_zero_of_incompatible`,
  `SauvageotPlancherel.haarRelativeOrbitalIntegral_eq_zero_of_incompatible`,
  `SauvageotPlancherel.relativeOrbitalIntegral_eq_zero_of_incompatible`: character compatibility
  vanishing on irrelevant double cosets `H₁ γ H₂`.
* `SauvageotPlancherel.relativeOrbitalIntegral_inv_groupInvolution`,
  `SauvageotPlancherel.relativeOrbitalIntegral_regular_single`: Hermitian adjointness symmetry
  `J_{γ⁻¹}(f^*) = star (J_γ f)` and closed regular-cell evaluation.
* `SauvageotPlancherel.haarBesselPoincareSeries_pair_eq_orbital`,
  `SauvageotPlancherel.sum_besselPoincareSeries_eq_doubleCoset_sum`: Fubini and Bruhat double-coset
  unfolding of Bessel–Poincaré series into relative orbital integrals.
* `SauvageotPlancherel.sum_relativeOrbitalIntegral_convStar_eq_norm_sq`,
  `SauvageotPlancherel.sauvageot_bessel_spectral_isolation`: Bessel–Parseval positivity and
  combined Sauvageot–Bessel continuity-set spectral isolation.
* `SauvageotPlancherel.isRegularCell_weylLongGL2`,
  `SauvageotPlancherel.exists_gl2_f2_bessel_orbital_dichotomy`,
  `SauvageotPlancherel.not_exists_gl2_f2_identity_orbital_of_incompatible_chars`: concrete `GL₂`
  unipotent realizations and identity-cell incompatibility sharpness.

## References

* H. Jacquet and S. Rallis, *On the Gross–Prasad conjecture for unitary groups*, Clay Mathematics
  Proceedings 13, American Mathematical Society (2011), 205–264, Sections 2–3,
  ISBN 978-0-8218-5204-0.
* E. M. Baruch and Z. Mao, *Bessel identities in the Waldspurger correspondence over the real
  numbers*, Israel Journal of Mathematics 145 (2007), 1–81, Sections 2–4,
  doi:10.1007/BF02785745.
* W. Zhang, *Fourier transform and the global Gan–Gross–Prasad conjecture for unitary groups*,
  Annals of Mathematics (2) 180 (2014), no. 3, 971–1049, Section 2,
  doi:10.4007/annals.2014.180.3.4.
* F. Sauvageot, *Principe de densité pour les groupes réductifs*, Compositio Mathematica 108
  (1997), no. 2, 151–184, Section 7, doi:10.1023/A:1000216412619.

## Tags

relative trace formula, Bessel-Poincare series, relative orbital integral, Kuznetsov formula,
Bruhat double coset, Bessel period, Sauvageot Plancherel density
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Character Compatibility, Bruhat Relevance Dichotomy, and Regular Orbital Cells -/

section CharacterCompatibilityAndRegularity

private lemma circle_star_coe (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj]

private lemma circle_coe_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [circle_star_coe, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

variable {G : Type*} [Group G]

/-- An element `γ ∈ G` (or its double coset `H₁ γ H₂`) is **character-compatible** (*relevant*) for
unitary characters `ψ₁ : H₁ →* Circle` and `ψ₂ : H₂ →* Circle` if `ψ₁ h₁ = ψ₂ h₂` whenever
`h₁ * γ = γ * h₂` in `G`. -/
def IsRelevantCell {H₁ H₂ : Subgroup G} (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) : Prop :=
  ∀ (h₁ : H₁) (h₂ : H₂), (h₁ : G) * γ = γ * (h₂ : G) → ψ₁ h₁ = ψ₂ h₂

/-- Explicit quantifier characterization of `IsRelevantCell ψ₁ ψ₂ γ`. -/
theorem isRelevantCell_iff {H₁ H₂ : Subgroup G} {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle}
    {γ : G} :
    IsRelevantCell ψ₁ ψ₂ γ ↔
      ∀ (h₁ : H₁) (h₂ : H₂), (h₁ : G) * γ = γ * (h₂ : G) → ψ₁ h₁ = ψ₂ h₂ :=
  Iff.rfl

/-- Negation of `IsRelevantCell`: an orbital cell is irrelevant iff there exist `h₁ ∈ H₁` and
`h₂ ∈ H₂` intertwining `γ` (`h₁ * γ = γ * h₂`) on which `ψ₁ h₁ ≠ ψ₂ h₂`. -/
theorem not_isRelevantCell_iff {H₁ H₂ : Subgroup G} {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle}
    {γ : G} :
    ¬ IsRelevantCell ψ₁ ψ₂ γ ↔
      ∃ (h₁ : H₁) (h₂ : H₂), (h₁ : G) * γ = γ * (h₂ : G) ∧ ψ₁ h₁ ≠ ψ₂ h₂ := by
  unfold IsRelevantCell
  push Not
  rfl

/-- Character compatibility depends only on the double coset `[γ] ∈ H₁ \ G / H₂`. -/
theorem isRelevantCell_doubleCoset_iff {H₁ H₂ : Subgroup G} {ψ₁ : H₁ →* Circle}
    {ψ₂ : H₂ →* Circle} {γ₁ γ₂ : G}
    (heq : DoubleCoset.mk H₁ H₂ γ₁ = DoubleCoset.mk H₁ H₂ γ₂) :
    IsRelevantCell ψ₁ ψ₂ γ₁ ↔ IsRelevantCell ψ₁ ψ₂ γ₂ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.eq.mp heq
  let aH : H₁ := ⟨a, ha⟩
  let bH : H₂ := ⟨b, hb⟩
  constructor
  · intro hrel h₁ h₂ hcomm
    have hconj : ((aH⁻¹ * h₁ * aH : H₁) : G) * γ₁ = γ₁ * ((bH * h₂ * bH⁻¹ : H₂) : G) := by
      change a⁻¹ * (h₁ : G) * a * γ₁ = γ₁ * (b * (h₂ : G) * b⁻¹)
      calc
        a⁻¹ * (h₁ : G) * a * γ₁ = a⁻¹ * ((h₁ : G) * (a * γ₁ * b)) * b⁻¹ := by group
        _ = a⁻¹ * ((a * γ₁ * b) * (h₂ : G)) * b⁻¹ := by rw [hcomm]
        _ = γ₁ * (b * (h₂ : G) * b⁻¹) := by group
    have hψ := hrel (aH⁻¹ * h₁ * aH) (bH * h₂ * bH⁻¹) hconj
    have h₁_simp : ψ₁ (aH⁻¹ * h₁ * aH) = ψ₁ h₁ := by
      rw [map_mul, map_mul, map_inv, mul_comm (ψ₁ aH)⁻¹ (ψ₁ h₁), mul_assoc,
        inv_mul_cancel, mul_one]
    have h₂_simp : ψ₂ (bH * h₂ * bH⁻¹) = ψ₂ h₂ := by
      rw [map_mul, map_mul, map_inv, mul_comm (ψ₂ bH) (ψ₂ h₂), mul_assoc,
        mul_inv_cancel, mul_one]
    rwa [h₁_simp, h₂_simp] at hψ
  · intro hrel h₁ h₂ hcomm
    have hconj : ((aH * h₁ * aH⁻¹ : H₁) : G) * (a * γ₁ * b) =
        (a * γ₁ * b) * ((bH⁻¹ * h₂ * bH : H₂) : G) := by
      change a * (h₁ : G) * a⁻¹ * (a * γ₁ * b) = (a * γ₁ * b) * (b⁻¹ * (h₂ : G) * b)
      calc
        a * (h₁ : G) * a⁻¹ * (a * γ₁ * b) = a * ((h₁ : G) * γ₁) * b := by group
        _ = a * (γ₁ * (h₂ : G)) * b := by rw [hcomm]
        _ = (a * γ₁ * b) * (b⁻¹ * (h₂ : G) * b) := by group
    have hψ := hrel (aH * h₁ * aH⁻¹) (bH⁻¹ * h₂ * bH) hconj
    have h₁_simp : ψ₁ (aH * h₁ * aH⁻¹) = ψ₁ h₁ := by
      rw [map_mul, map_mul, map_inv, mul_comm (ψ₁ aH) (ψ₁ h₁), mul_assoc,
        mul_inv_cancel, mul_one]
    have h₂_simp : ψ₂ (bH⁻¹ * h₂ * bH) = ψ₂ h₂ := by
      rw [map_mul, map_mul, map_inv, mul_comm (ψ₂ bH)⁻¹ (ψ₂ h₂), mul_assoc,
        inv_mul_cancel, mul_one]
    rwa [h₁_simp, h₂_simp] at hψ

/-- Inversion symmetry of character compatibility: `γ⁻¹` is `(ψ₂, ψ₁)`-relevant iff `γ` is
`(ψ₁, ψ₂)`-relevant. -/
theorem isRelevantCell_inv_iff {H₁ H₂ : Subgroup G} {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle}
    {γ : G} :
    IsRelevantCell ψ₂ ψ₁ γ⁻¹ ↔ IsRelevantCell ψ₁ ψ₂ γ := by
  constructor
  · intro hrel h₁ h₂ hcomm
    refine (hrel h₂ h₁ ?_).symm
    calc
      (h₂ : G) * γ⁻¹ = γ⁻¹ * (γ * (h₂ : G)) * γ⁻¹ := by group
      _ = γ⁻¹ * ((h₁ : G) * γ) * γ⁻¹ := by rw [← hcomm]
      _ = γ⁻¹ * (h₁ : G) := by group
  · intro hrel h₂ h₁ hcomm
    refine (hrel h₁ h₂ ?_).symm
    calc
      (h₁ : G) * γ = γ * (γ⁻¹ * (h₁ : G)) * γ := by group
      _ = γ * ((h₂ : G) * γ⁻¹) * γ := by rw [← hcomm]
      _ = γ * (h₂ : G) := by group

/-- On the identity cell `γ = 1` with `H₁ = H₂ = H`, `(ψ₁, ψ₂)`-relevance holds iff `ψ₁ = ψ₂`. -/
theorem isRelevantCell_one_iff {H : Subgroup G} (ψ₁ ψ₂ : H →* Circle) :
    IsRelevantCell ψ₁ ψ₂ (1 : G) ↔ ψ₁ = ψ₂ := by
  constructor
  · intro hrel
    exact DFunLike.ext _ _ fun h ↦ hrel h h (by rw [mul_one, one_mul])
  · rintro rfl h₁ h₂ hcomm
    rw [mul_one, one_mul] at hcomm
    have heq : h₁ = h₂ := Subtype.ext hcomm
    rw [heq]

/-- Left `(H₁, ψ₁)` and right `(H₂, ψ₂)` bi-equivariance of a complex Bessel kernel `K : G → ℂ`:
`K (h₁ * g * h₂) = ψ₁(h₁) K(g) ψ₂(h₂)`. -/
def IsBesselBiEquivariant {H₁ H₂ : Subgroup G} (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle)
    (K : G → ℂ) : Prop :=
  ∀ (h₁ : H₁) (g : G) (h₂ : H₂),
    K ((h₁ : G) * g * (h₂ : G)) = (ψ₁ h₁ : ℂ) * K g * (ψ₂ h₂ : ℂ)

/-- **Character Compatibility Criterion for Bi-Equivariant Kernels**: every `(H₁, ψ₁; H₂, ψ₂)`-bi-
equivariant orbital kernel `K : G → ℂ` vanishes at `γ` whenever `∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂` with
`h₁ * γ = γ * h₂` and `ψ₁ h₁ ≠ ψ₂ h₂`. -/
theorem besselBiEquivariant_eq_zero_of_incompatible {H₁ H₂ : Subgroup G}
    {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle} {K : G → ℂ}
    (hK : IsBesselBiEquivariant ψ₁ ψ₂ K) {γ : G}
    (hincompat : ∃ (h₁ : H₁) (h₂ : H₂), (h₁ : G) * γ = γ * (h₂ : G) ∧ ψ₁ h₁ ≠ ψ₂ h₂) :
    K γ = 0 := by
  obtain ⟨h₁, h₂, hcomm, hne⟩ := hincompat
  have harg : (h₁ : G) * γ * ((h₂⁻¹ : H₂) : G) = γ := by
    change (h₁ : G) * γ * (h₂ : G)⁻¹ = γ
    rw [hcomm, mul_inv_cancel_right]
  have hco : (ψ₂ h₂⁻¹ : ℂ) = (((ψ₂ h₂)⁻¹ : Circle) : ℂ) := by rw [map_inv]
  have heq : K γ = ((ψ₁ h₁ * (ψ₂ h₂)⁻¹ : Circle) : ℂ) * K γ := by
    calc
      K γ = K ((h₁ : G) * γ * ((h₂⁻¹ : H₂) : G)) := by rw [harg]
      _ = (ψ₁ h₁ : ℂ) * K γ * (ψ₂ h₂⁻¹ : ℂ) := hK h₁ γ h₂⁻¹
      _ = ((ψ₁ h₁ : ℂ) * (((ψ₂ h₂)⁻¹ : Circle) : ℂ)) * K γ := by rw [hco]; ring
      _ = ((ψ₁ h₁ * (ψ₂ h₂)⁻¹ : Circle) : ℂ) * K γ := by rw [Circle.coe_mul]
  have hdiff : (((ψ₁ h₁ * (ψ₂ h₂)⁻¹ : Circle) : ℂ) - 1) * K γ = 0 := by
    rw [sub_mul, one_mul, ← heq, sub_self]
  refine (mul_eq_zero.mp hdiff).resolve_left fun hzero ↦ hne ?_
  have hcircle : ψ₁ h₁ * (ψ₂ h₂)⁻¹ = 1 :=
    Circle.ext (by simpa only [Circle.coe_one] using sub_eq_zero.mp hzero)
  exact mul_inv_eq_one.mp hcircle

/-- The double-coset intersection stabilizer `H₁ ⊓ (γ H₂ γ⁻¹) ≤ G` governing the fiber of
`(h₁, h₂) ↦ h₁⁻¹ * γ * h₂` over `H₁ γ H₂`. -/
def cellStabilizer (H₁ H₂ : Subgroup G) (γ : G) : Subgroup G :=
  H₁ ⊓ H₂.map (MulAut.conj γ).toMonoidHom

/-- An element `γ ∈ G` (or its double coset `H₁ γ H₂`) is **regular** if the stabilizer subgroup
`H₁ ⊓ (γ H₂ γ⁻¹)` is trivial (`⊥`). -/
def IsRegularCell (H₁ H₂ : Subgroup G) (γ : G) : Prop :=
  cellStabilizer H₁ H₂ γ = ⊥

/-- Characterization of `IsRegularCell H₁ H₂ γ` by triviality of intertwining pairs
`(h₁ : G) * γ = γ * (h₂ : G) → h₁ = 1 ∧ h₂ = 1`. -/
theorem isRegularCell_iff {H₁ H₂ : Subgroup G} {γ : G} :
    IsRegularCell H₁ H₂ γ ↔
      ∀ (h₁ : H₁) (h₂ : H₂), (h₁ : G) * γ = γ * (h₂ : G) → h₁ = 1 ∧ h₂ = 1 := by
  rw [IsRegularCell, cellStabilizer, eq_bot_iff]
  constructor
  · intro hbot h₁ h₂ hcomm
    have hmem : (h₁ : G) ∈ H₁ ⊓ H₂.map (MulAut.conj γ).toMonoidHom := by
      refine ⟨h₁.2, h₂, h₂.2, ?_⟩
      change γ * (h₂ : G) * γ⁻¹ = (h₁ : G)
      rw [← hcomm, mul_inv_cancel_right]
    have hh₁_one : (h₁ : G) = 1 := Subgroup.mem_bot.mp (hbot hmem)
    have hh₂_one : (h₂ : G) = 1 := by
      have hγ : γ * (h₂ : G) = γ * 1 := by rw [← hcomm, hh₁_one, one_mul, mul_one]
      exact mul_left_cancel hγ
    exact ⟨Subtype.ext hh₁_one, Subtype.ext hh₂_one⟩
  · intro htriv x hx
    rcases hx with ⟨hx₁, y, hy₂, hconj⟩
    change γ * y * γ⁻¹ = x at hconj
    have hcomm : x * γ = γ * y := by rw [← hconj, inv_mul_cancel_right]
    have h1 := (htriv ⟨x, hx₁⟩ ⟨y, hy₂⟩ hcomm).1
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)

/-- Every regular Bruhat/orbital cell (`H₁ ⊓ γ H₂ γ⁻¹ = ⊥`) is automatically character-compatible
(`IsRelevantCell`) for all unitary characters `ψ₁, ψ₂`. -/
theorem IsRegularCell.isRelevantCell {H₁ H₂ : Subgroup G} {γ : G}
    (hreg : IsRegularCell H₁ H₂ γ) (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) :
    IsRelevantCell ψ₁ ψ₂ γ := by
  intro h₁ h₂ hcomm
  obtain ⟨rfl, rfl⟩ := isRegularCell_iff.mp hreg h₁ h₂ hcomm
  rw [map_one, map_one]

/-- Orbital parameterization map `(h₁, h₂) ↦ h₁⁻¹ * γ * h₂` from `H₁ × H₂` onto the double coset
`H₁ γ H₂`. -/
def doubleCosetMap (H₁ H₂ : Subgroup G) (γ : G) (p : H₁ × H₂) : G :=
  (p.1 : G)⁻¹ * γ * (p.2 : G)

/-- `doubleCosetMap H₁ H₂ γ` is injective iff `γ` is a regular cell (`H₁ ⊓ γ H₂ γ⁻¹ = ⊥`). -/
theorem injective_doubleCosetMap_iff {H₁ H₂ : Subgroup G} {γ : G} :
    Function.Injective (doubleCosetMap H₁ H₂ γ) ↔ IsRegularCell H₁ H₂ γ := by
  rw [isRegularCell_iff]
  constructor
  · intro hinj h₁ h₂ hcomm
    have heq : doubleCosetMap H₁ H₂ γ (h₁⁻¹, h₂⁻¹) = doubleCosetMap H₁ H₂ γ (1, 1) := by
      simp only [doubleCosetMap, Subgroup.coe_inv, inv_inv, Subgroup.coe_one, inv_one, one_mul,
        mul_one]
      rw [hcomm, mul_inv_cancel_right]
    have hpair := Prod.mk.inj (hinj heq)
    exact ⟨inv_eq_one.mp hpair.1, inv_eq_one.mp hpair.2⟩
  · rintro hreg ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
    dsimp only [doubleCosetMap] at heq
    have hcomm : ((b₁ * a₁⁻¹ : H₁) : G) * γ = γ * ((b₂ * a₂⁻¹ : H₂) : G) := by
      change (b₁ : G) * (a₁ : G)⁻¹ * γ = γ * ((b₂ : G) * (a₂ : G)⁻¹)
      calc
        (b₁ : G) * (a₁ : G)⁻¹ * γ
          = (b₁ : G) * ((a₁ : G)⁻¹ * γ * (a₂ : G)) * (a₂ : G)⁻¹ := by group
        _ = (b₁ : G) * ((b₁ : G)⁻¹ * γ * (b₂ : G)) * (a₂ : G)⁻¹ := by rw [heq]
        _ = γ * ((b₂ : G) * (a₂ : G)⁻¹) := by group
    obtain ⟨h₁_eq, h₂_eq⟩ := hreg (b₁ * a₁⁻¹) (b₂ * a₂⁻¹) hcomm
    exact Prod.ext (mul_inv_eq_one.mp h₁_eq).symm (mul_inv_eq_one.mp h₂_eq).symm

end CharacterCompatibilityAndRegularity

/-! ### 2. Haar and Finite Relative Orbital Integrals -/

section RelativeOrbitalIntegrals

variable {G : Type*} [Group G]

/-- The Hermitian convolution involution `f^*(g) = star (f g⁻¹)` on complex-valued group test
functions `f : G → ℂ`. -/
def groupInvolution (f : G → ℂ) (g : G) : ℂ :=
  star (f g⁻¹)

/-- Involutive property `(f^*)^* = f` of `groupInvolution`. -/
@[simp]
theorem groupInvolution_involution (f : G → ℂ) :
    groupInvolution (groupInvolution f) = f := by
  ext g
  simp only [groupInvolution, inv_inv, star_star]

/-- **Measure-Theoretic Relative Orbital Integral** `J_γ(f)` integrated against left-invariant
measures `μ₁` on `H₁` and `μ₂` on `H₂`:
`∫ h₁, ∫ h₂, f(h₁⁻¹ γ h₂) ψ₁(h₁) bar(ψ₂(h₂)) dμ₂ dμ₁`. -/
noncomputable def haarRelativeOrbitalIntegral {H₁ H₂ : Subgroup G}
    [MeasurableSpace H₁] [MeasurableSpace H₂] (μ₁ : Measure H₁) (μ₂ : Measure H₂)
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (f : G → ℂ) : ℂ :=
  ∫ h₁ : H₁, ∫ h₂ : H₂,
    f ((h₁ : G)⁻¹ * γ * (h₂ : G)) * (ψ₁ h₁ : ℂ) * star (ψ₂ h₂ : ℂ) ∂μ₂ ∂μ₁

/-- **Measure-Theoretic Character Compatibility Vanishing**: for any left-invariant measures `μ₁`
on `H₁` and `μ₂` on `H₂`, `haarRelativeOrbitalIntegral μ₁ μ₂ ψ₁ ψ₂ γ f = 0` for every `f : G → ℂ`
whenever `∃ u₁ ∈ H₁, ∃ u₂ ∈ H₂` with `u₁ * γ = γ * u₂` and `ψ₁ u₁ ≠ ψ₂ u₂`. -/
theorem haarRelativeOrbitalIntegral_eq_zero_of_incompatible {H₁ H₂ : Subgroup G}
    [MeasurableSpace H₁] [MeasurableSpace H₂] [MeasurableMul H₁] [MeasurableMul H₂]
    (μ₁ : Measure H₁) (μ₂ : Measure H₂) [μ₁.IsMulLeftInvariant] [μ₂.IsMulLeftInvariant]
    {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle} {γ : G}
    (hincompat : ∃ (u₁ : H₁) (u₂ : H₂), (u₁ : G) * γ = γ * (u₂ : G) ∧ ψ₁ u₁ ≠ ψ₂ u₂)
    (f : G → ℂ) :
    haarRelativeOrbitalIntegral μ₁ μ₂ ψ₁ ψ₂ γ f = 0 := by
  obtain ⟨u₁, u₂, hcomm, hne⟩ := hincompat
  let F : H₁ → H₂ → ℂ := fun h₁ h₂ ↦
    f ((h₁ : G)⁻¹ * γ * (h₂ : G)) * (ψ₁ h₁ : ℂ) * star (ψ₂ h₂ : ℂ)
  have hshift₁ : haarRelativeOrbitalIntegral μ₁ μ₂ ψ₁ ψ₂ γ f =
      ∫ h₁ : H₁, ∫ h₂ : H₂, F (u₁⁻¹ * h₁) (u₂⁻¹ * h₂) ∂μ₂ ∂μ₁ := by
    calc
      haarRelativeOrbitalIntegral μ₁ μ₂ ψ₁ ψ₂ γ f
        = ∫ h₁ : H₁, ∫ h₂ : H₂, F (u₁⁻¹ * h₁) h₂ ∂μ₂ ∂μ₁ :=
          (integral_mul_left_eq_self (fun h₁ : H₁ ↦ ∫ h₂ : H₂, F h₁ h₂ ∂μ₂) u₁⁻¹).symm
      _ = ∫ h₁ : H₁, ∫ h₂ : H₂, F (u₁⁻¹ * h₁) (u₂⁻¹ * h₂) ∂μ₂ ∂μ₁ := by
          congr 1; ext h₁
          exact (integral_mul_left_eq_self (fun h₂ : H₂ ↦ F (u₁⁻¹ * h₁) h₂) u₂⁻¹).symm
  have hpt : ∀ (h₁ : H₁) (h₂ : H₂), F (u₁⁻¹ * h₁) (u₂⁻¹ * h₂) =
      (((ψ₁ u₁)⁻¹ * ψ₂ u₂ : Circle) : ℂ) * F h₁ h₂ := by
    intro h₁ h₂
    have harg : (((u₁⁻¹ * h₁ : H₁) : G)⁻¹ * γ * ((u₂⁻¹ * h₂ : H₂) : G)) =
        (h₁ : G)⁻¹ * γ * (h₂ : G) := by
      change ((u₁ : G)⁻¹ * (h₁ : G))⁻¹ * γ * ((u₂ : G)⁻¹ * (h₂ : G)) = (h₁ : G)⁻¹ * γ * (h₂ : G)
      calc
        ((u₁ : G)⁻¹ * (h₁ : G))⁻¹ * γ * ((u₂ : G)⁻¹ * (h₂ : G))
          = (h₁ : G)⁻¹ * ((u₁ : G) * γ) * (u₂ : G)⁻¹ * (h₂ : G) := by group
        _ = (h₁ : G)⁻¹ * (γ * (u₂ : G)) * (u₂ : G)⁻¹ * (h₂ : G) := by rw [hcomm]
        _ = (h₁ : G)⁻¹ * γ * (h₂ : G) := by group
    simp only [F, harg, map_mul, map_inv, Circle.coe_mul, star_mul',
      ← circle_star_coe (ψ₂ u₂), star_star]
    ring
  have hpull : (∫ h₁ : H₁, ∫ h₂ : H₂, F (u₁⁻¹ * h₁) (u₂⁻¹ * h₂) ∂μ₂ ∂μ₁) =
      (((ψ₁ u₁)⁻¹ * ψ₂ u₂ : Circle) : ℂ) * haarRelativeOrbitalIntegral μ₁ μ₂ ψ₁ ψ₂ γ f := by
    have hinner : (fun h₁ : H₁ ↦ ∫ h₂ : H₂, F (u₁⁻¹ * h₁) (u₂⁻¹ * h₂) ∂μ₂) =
        fun h₁ : H₁ ↦ (((ψ₁ u₁)⁻¹ * ψ₂ u₂ : Circle) : ℂ) * ∫ h₂ : H₂, F h₁ h₂ ∂μ₂ := by
      ext h₁
      simp_rw [hpt h₁, integral_const_mul]
    rw [hinner, integral_const_mul]
    rfl
  have hsub : ((((ψ₁ u₁)⁻¹ * ψ₂ u₂ : Circle) : ℂ) - 1) *
      haarRelativeOrbitalIntegral μ₁ μ₂ ψ₁ ψ₂ γ f = 0 := by
    rw [sub_mul, one_mul, ← hpull, ← hshift₁, sub_self]
  refine (mul_eq_zero.mp hsub).resolve_left fun hzero ↦ hne ?_
  have hc : (ψ₁ u₁)⁻¹ * ψ₂ u₂ = 1 :=
    Circle.ext (by simpa only [Circle.coe_one] using sub_eq_zero.mp hzero)
  exact inv_mul_eq_one.mp hc

/-- **Finite-Subgroup Relative Orbital Integral** `J_γ(f)` for finite stabilizer/unipotent
subgroups `[Fintype H₁] [Fintype H₂]`:
`J_γ(f) = ∑_{h₁ ∈ H₁} ∑_{h₂ ∈ H₂} f(h₁⁻¹ γ h₂) ψ₁(h₁) bar(ψ₂(h₂))`. -/
def relativeOrbitalIntegral {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (f : G → ℂ) : ℂ :=
  ∑ h₁ : H₁, ∑ h₂ : H₂,
    f ((h₁ : G)⁻¹ * γ * (h₂ : G)) * (ψ₁ h₁ : ℂ) * star (ψ₂ h₂ : ℂ)

/-- Counting-measure bridge: `haarRelativeOrbitalIntegral` with `Measure.count` on finite subgroups
equals `relativeOrbitalIntegral`. -/
theorem haarRelativeOrbitalIntegral_count {H₁ H₂ : Subgroup G}
    [MeasurableSpace H₁] [MeasurableSingletonClass H₁] [Fintype H₁]
    [MeasurableSpace H₂] [MeasurableSingletonClass H₂] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (f : G → ℂ) :
    haarRelativeOrbitalIntegral Measure.count Measure.count ψ₁ ψ₂ γ f =
      relativeOrbitalIntegral ψ₁ ψ₂ γ f := by
  simp only [haarRelativeOrbitalIntegral, relativeOrbitalIntegral, integral_count]

/-- `relativeOrbitalIntegral` vanishes at the zero test function `0 : G → ℂ`. -/
@[simp]
theorem relativeOrbitalIntegral_zero {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) :
    relativeOrbitalIntegral ψ₁ ψ₂ γ 0 = 0 := by
  simp only [relativeOrbitalIntegral, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Additivity of `relativeOrbitalIntegral` in the test function `f`. -/
theorem relativeOrbitalIntegral_add {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (f₁ f₂ : G → ℂ) :
    relativeOrbitalIntegral ψ₁ ψ₂ γ (f₁ + f₂) =
      relativeOrbitalIntegral ψ₁ ψ₂ γ f₁ + relativeOrbitalIntegral ψ₁ ψ₂ γ f₂ := by
  simp only [relativeOrbitalIntegral, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
  ring

/-- Complex scalar linearity of `relativeOrbitalIntegral` in the test function `f`. -/
theorem relativeOrbitalIntegral_smul {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (c : ℂ) (f : G → ℂ) :
    relativeOrbitalIntegral ψ₁ ψ₂ γ (c • f) = c * relativeOrbitalIntegral ψ₁ ψ₂ γ f := by
  simp only [relativeOrbitalIntegral, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
  ring

/-- Double-coset transformation law: `J_{u₁ γ u₂}(f) = ψ₁(u₁) J_γ(f) ψ₂(u₂)` for `u₁ ∈ H₁`,
`u₂ ∈ H₂`. -/
theorem relativeOrbitalIntegral_mul_left_right {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (u₁ : H₁) (γ : G) (u₂ : H₂) (f : G → ℂ) :
    relativeOrbitalIntegral ψ₁ ψ₂ ((u₁ : G) * γ * (u₂ : G)) f =
      (ψ₁ u₁ : ℂ) * relativeOrbitalIntegral ψ₁ ψ₂ γ f * (ψ₂ u₂ : ℂ) := by
  simp only [relativeOrbitalIntegral, Finset.mul_sum, Finset.sum_mul]
  rw [← Equiv.sum_comp (Equiv.mulLeft u₁)]
  refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft u₂⁻¹)]
  refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
  dsimp only [Equiv.coe_mulLeft]
  have harg : (((u₁ * h₁ : H₁) : G)⁻¹ * ((u₁ : G) * γ * (u₂ : G)) * ((u₂⁻¹ * h₂ : H₂) : G)) =
      (h₁ : G)⁻¹ * γ * (h₂ : G) := by
    change ((u₁ : G) * (h₁ : G))⁻¹ * ((u₁ : G) * γ * (u₂ : G)) * ((u₂ : G)⁻¹ * (h₂ : G)) =
      (h₁ : G)⁻¹ * γ * (h₂ : G)
    group
  rw [harg]
  simp only [map_mul, map_inv, Circle.coe_mul, star_mul', ← circle_star_coe (ψ₂ u₂), star_star]
  ring

/-- As a function of `γ ∈ G`, `γ ↦ relativeOrbitalIntegral ψ₁ ψ₂ γ f` is `(H₁, ψ₁; H₂, ψ₂)`-bi-
equivariant. -/
theorem isBesselBiEquivariant_relativeOrbitalIntegral {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (f : G → ℂ) :
    IsBesselBiEquivariant ψ₁ ψ₂ (fun γ ↦ relativeOrbitalIntegral ψ₁ ψ₂ γ f) :=
  fun u₁ γ u₂ ↦ relativeOrbitalIntegral_mul_left_right ψ₁ ψ₂ u₁ γ u₂ f

/-- **Character Compatibility Dichotomy (Finite Orbital Form)**: whenever `γ` fails
`IsRelevantCell ψ₁ ψ₂ γ` (`∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, h₁ * γ = γ * h₂ ∧ ψ₁ h₁ ≠ ψ₂ h₂`),
`relativeOrbitalIntegral ψ₁ ψ₂ γ f = 0` for every `f : G → ℂ`. -/
theorem relativeOrbitalIntegral_eq_zero_of_incompatible {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle} {γ : G}
    (hincompat : ∃ (h₁ : H₁) (h₂ : H₂), (h₁ : G) * γ = γ * (h₂ : G) ∧ ψ₁ h₁ ≠ ψ₂ h₂)
    (f : G → ℂ) :
    relativeOrbitalIntegral ψ₁ ψ₂ γ f = 0 :=
  besselBiEquivariant_eq_zero_of_incompatible
    (isBesselBiEquivariant_relativeOrbitalIntegral ψ₁ ψ₂ f) hincompat

/-- **Hermitian Adjointness / Involution Symmetry**: under `f^*(g) = star (f g⁻¹)`,
`J^{H₂, ψ₂; H₁, ψ₁}_{γ⁻¹}(f^*) = star (J^{H₁, ψ₁; H₂, ψ₂}_γ(f))`. -/
theorem relativeOrbitalIntegral_inv_groupInvolution {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (f : G → ℂ) :
    relativeOrbitalIntegral ψ₂ ψ₁ γ⁻¹ (groupInvolution f) =
      star (relativeOrbitalIntegral ψ₁ ψ₂ γ f) := by
  simp only [relativeOrbitalIntegral, groupInvolution, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
  have hinv : ((h₂ : G)⁻¹ * γ⁻¹ * (h₁ : G))⁻¹ = (h₁ : G)⁻¹ * γ * (h₂ : G) := by group
  rw [hinv]
  ring

/-- Symmetric unitary Bessel specialization (`H₁ = H₂ = H`, `ψ₁ = ψ₂ = ψ`):
`J_{γ⁻¹}(f^*) = star (J_γ(f))`. -/
theorem relativeOrbitalIntegral_inv_groupInvolution_self {H : Subgroup G} [Fintype H]
    (ψ : H →* Circle) (γ : G) (f : G → ℂ) :
    relativeOrbitalIntegral ψ ψ γ⁻¹ (groupInvolution f) =
      star (relativeOrbitalIntegral ψ ψ γ f) :=
  relativeOrbitalIntegral_inv_groupInvolution ψ ψ γ f

/-- **Explicit Orbital Evaluation on Regular Cells**: if `IsRegularCell H₁ H₂ γ`
(`H₁ ⊓ γ H₂ γ⁻¹ = ⊥`), then at any point-mass test function `Pi.single (u₁⁻¹ * γ * u₂) c` on the
orbit `H₁ γ H₂`, `J_γ` evaluates in closed form to `c * ψ₁(u₁) * bar(ψ₂(u₂))`. -/
theorem relativeOrbitalIntegral_regular_single {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] [DecidableEq G] (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle)
    {γ : G} (hreg : IsRegularCell H₁ H₂ γ) (u₁ : H₁) (u₂ : H₂) (c : ℂ) :
    relativeOrbitalIntegral ψ₁ ψ₂ γ (Pi.single ((u₁ : G)⁻¹ * γ * (u₂ : G)) c) =
      c * (ψ₁ u₁ : ℂ) * star (ψ₂ u₂ : ℂ) := by
  have hinj : Function.Injective (doubleCosetMap H₁ H₂ γ) :=
    injective_doubleCosetMap_iff.mpr hreg
  let f₀ : G → ℂ := Pi.single (doubleCosetMap H₁ H₂ γ (u₁, u₂)) c
  have hprod : relativeOrbitalIntegral ψ₁ ψ₂ γ f₀ =
      ∑ p : H₁ × H₂,
        f₀ (doubleCosetMap H₁ H₂ γ p) * (ψ₁ p.1 : ℂ) * star (ψ₂ p.2 : ℂ) := by
    dsimp only [relativeOrbitalIntegral, doubleCosetMap]
    exact (Fintype.sum_prod_type fun p : H₁ × H₂ ↦
      f₀ ((p.1 : G)⁻¹ * γ * (p.2 : G)) * (ψ₁ p.1 : ℂ) * star (ψ₂ p.2 : ℂ)).symm
  change relativeOrbitalIntegral ψ₁ ψ₂ γ f₀ = _
  rw [hprod, Finset.sum_eq_single (u₁, u₂)]
  · simp only [f₀, Pi.single_eq_same]
  · intro p _ hp_ne
    have hval_ne : doubleCosetMap H₁ H₂ γ p ≠ doubleCosetMap H₁ H₂ γ (u₁, u₂) :=
      fun heq ↦ hp_ne (hinj heq)
    simp only [f₀, Pi.single_eq_of_ne hval_ne, zero_mul]
  · intro habs
    exact False.elim (habs (Finset.mem_univ (u₁, u₂)))

/-- At the basepoint `Pi.single γ 1` of a regular cell `γ`, `J_γ(Pi.single γ 1) = 1`. -/
theorem relativeOrbitalIntegral_regular_single_self {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] [DecidableEq G] (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle)
    {γ : G} (hreg : IsRegularCell H₁ H₂ γ) :
    relativeOrbitalIntegral ψ₁ ψ₂ γ (Pi.single γ 1) = 1 := by
  have h := relativeOrbitalIntegral_regular_single ψ₁ ψ₂ hreg 1 1 1
  simpa only [Subgroup.coe_one, inv_one, one_mul, mul_one, map_one, Circle.coe_one, star_one]
    using h

end RelativeOrbitalIntegrals

/-! ### 3. Bessel–Poincaré Series and Fubini Double-Coset Unfolding -/

section BesselPoincareUnfolding

variable {G : Type*} [Group G]

/-- **Measure-Theoretic Bessel–Poincaré Kernel** `P_{ψ₁}(f)(g) = ∫_{H₁} f(h₁⁻¹ g) ψ₁(h₁) dμ₁`. -/
noncomputable def haarBesselPoincareSeries {H₁ : Subgroup G} [MeasurableSpace H₁]
    (μ₁ : Measure H₁) (ψ₁ : H₁ →* Circle) (f : G → ℂ) (g : G) : ℂ :=
  ∫ h₁ : H₁, f ((h₁ : G)⁻¹ * g) * (ψ₁ h₁ : ℂ) ∂μ₁

/-- Left `(H₁, ψ₁)`-equivariance `P_{ψ₁}(u₁ * g) = ψ₁(u₁) P_{ψ₁}(g)` for a left-invariant measure
`μ₁` on `H₁`. -/
theorem haarBesselPoincareSeries_mul_left {H₁ : Subgroup G} [MeasurableSpace H₁]
    [MeasurableMul H₁] (μ₁ : Measure H₁) [μ₁.IsMulLeftInvariant]
    (ψ₁ : H₁ →* Circle) (f : G → ℂ) (u₁ : H₁) (g : G) :
    haarBesselPoincareSeries μ₁ ψ₁ f ((u₁ : G) * g) =
      (ψ₁ u₁ : ℂ) * haarBesselPoincareSeries μ₁ ψ₁ f g := by
  unfold haarBesselPoincareSeries
  rw [← integral_mul_left_eq_self (fun h₁ : H₁ ↦
    f ((h₁ : G)⁻¹ * ((u₁ : G) * g)) * (ψ₁ h₁ : ℂ)) u₁]
  have hfun : (fun h₁ : H₁ ↦ f (((u₁ * h₁ : H₁) : G)⁻¹ * ((u₁ : G) * g)) * (ψ₁ (u₁ * h₁) : ℂ)) =
      fun h₁ : H₁ ↦ (ψ₁ u₁ : ℂ) * (f ((h₁ : G)⁻¹ * g) * (ψ₁ h₁ : ℂ)) := by
    ext h₁
    have harg : ((u₁ * h₁ : H₁) : G)⁻¹ * ((u₁ : G) * g) = (h₁ : G)⁻¹ * g := by
      change ((u₁ : G) * (h₁ : G))⁻¹ * ((u₁ : G) * g) = (h₁ : G)⁻¹ * g
      group
    rw [harg, map_mul, Circle.coe_mul]
    ring
  rw [hfun, integral_const_mul]

/-- **Measure-Theoretic Fubini Unfolding**: for `σ`-finite measures `μ₁, μ₂` on `H₁, H₂`, pairing
the right-`γ`-translated Bessel–Poincaré kernel `h₂ ↦ P_{ψ₁}(f)(γ h₂)` against `bar(ψ₂(h₂))`
unfolds to `haarRelativeOrbitalIntegral μ₁ μ₂ ψ₁ ψ₂ γ f`. -/
theorem haarBesselPoincareSeries_pair_eq_orbital {H₁ H₂ : Subgroup G}
    [MeasurableSpace H₁] [MeasurableSpace H₂] (μ₁ : Measure H₁) (μ₂ : Measure H₂)
    [SFinite μ₁] [SFinite μ₂] (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (f : G → ℂ)
    (hint : Integrable (fun p : H₁ × H₂ ↦
      f ((p.1 : G)⁻¹ * γ * (p.2 : G)) * (ψ₁ p.1 : ℂ) * star (ψ₂ p.2 : ℂ)) (μ₁.prod μ₂)) :
    (∫ h₂ : H₂, haarBesselPoincareSeries μ₁ ψ₁ f (γ * (h₂ : G)) * star (ψ₂ h₂ : ℂ) ∂μ₂) =
      haarRelativeOrbitalIntegral μ₁ μ₂ ψ₁ ψ₂ γ f := by
  have hpull : (fun h₂ : H₂ ↦
        haarBesselPoincareSeries μ₁ ψ₁ f (γ * (h₂ : G)) * star (ψ₂ h₂ : ℂ)) =
      fun h₂ : H₂ ↦ ∫ h₁ : H₁,
        f ((h₁ : G)⁻¹ * γ * (h₂ : G)) * (ψ₁ h₁ : ℂ) * star (ψ₂ h₂ : ℂ) ∂μ₁ := by
    ext h₂
    unfold haarBesselPoincareSeries
    rw [← integral_mul_const]
    congr 1; ext h₁
    rw [mul_assoc (h₁ : G)⁻¹ γ (h₂ : G)]
  rw [hpull]
  exact (integral_integral_swap hint).symm

/-- **Finite-Subgroup Bessel–Poincaré Kernel** `P_{ψ₁}(f)(g) = ∑_{h₁ ∈ H₁} f(h₁⁻¹ g) ψ₁(h₁)`. -/
def besselPoincareSeries {H₁ : Subgroup G} [Fintype H₁]
    (ψ₁ : H₁ →* Circle) (f : G → ℂ) (g : G) : ℂ :=
  ∑ h₁ : H₁, f ((h₁ : G)⁻¹ * g) * (ψ₁ h₁ : ℂ)

/-- Left `(H₁, ψ₁)`-equivariance `P_{ψ₁}(u₁ * g) = ψ₁(u₁) P_{ψ₁}(g)` of `besselPoincareSeries`. -/
theorem besselPoincareSeries_mul_left {H₁ : Subgroup G} [Fintype H₁]
    (ψ₁ : H₁ →* Circle) (f : G → ℂ) (u₁ : H₁) (g : G) :
    besselPoincareSeries ψ₁ f ((u₁ : G) * g) = (ψ₁ u₁ : ℂ) * besselPoincareSeries ψ₁ f g := by
  simp only [besselPoincareSeries, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft u₁)]
  refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
  dsimp only [Equiv.coe_mulLeft]
  have harg : ((u₁ * h₁ : H₁) : G)⁻¹ * ((u₁ : G) * g) = (h₁ : G)⁻¹ * g := by
    change ((u₁ : G) * (h₁ : G))⁻¹ * ((u₁ : G) * g) = (h₁ : G)⁻¹ * g
    group
  rw [harg, map_mul, Circle.coe_mul]
  ring

/-- **Finite Fubini Unfolding**: pairing `h₂ ↦ P_{ψ₁}(f)(γ h₂)` against `bar(ψ₂(h₂))` over `H₂`
equals the relative orbital integral `J_γ(f)`. -/
theorem besselPoincareSeries_pair_eq_orbital {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (f : G → ℂ) :
    (∑ h₂ : H₂, besselPoincareSeries ψ₁ f (γ * (h₂ : G)) * star (ψ₂ h₂ : ℂ)) =
      relativeOrbitalIntegral ψ₁ ψ₂ γ f := by
  simp only [besselPoincareSeries, relativeOrbitalIntegral, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
  rw [mul_assoc (h₁ : G)⁻¹ γ (h₂ : G)]

/-- Summing the paired Bessel–Poincaré kernel across any finite set `S : Finset G` of orbital
representatives unfolds into the sum of relative orbital integrals `∑_{γ ∈ S} J_γ(f)`. -/
theorem sum_besselPoincareSeries_pair_eq_sum_orbital {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle)
    (S : Finset G) (f : G → ℂ) :
    (∑ γ ∈ S, ∑ h₂ : H₂, besselPoincareSeries ψ₁ f (γ * (h₂ : G)) * star (ψ₂ h₂ : ℂ)) =
      ∑ γ ∈ S, relativeOrbitalIntegral ψ₁ ψ₂ γ f :=
  Finset.sum_congr rfl fun γ _ ↦ besselPoincareSeries_pair_eq_orbital ψ₁ ψ₂ γ f

/-- **Bruhat Relevant-Cell Reduction**: in any finite sum of paired Bessel–Poincaré terms over `S`,
all character-incompatible cells vanish, leaving only `{γ ∈ S | IsRelevantCell ψ₁ ψ₂ γ}`. -/
theorem sum_besselPoincareSeries_pair_eq_sum_relevant {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle)
    (S : Finset G) [DecidablePred (IsRelevantCell ψ₁ ψ₂)] (f : G → ℂ) :
    (∑ γ ∈ S, ∑ h₂ : H₂, besselPoincareSeries ψ₁ f (γ * (h₂ : G)) * star (ψ₂ h₂ : ℂ)) =
      ∑ γ ∈ S.filter (IsRelevantCell ψ₁ ψ₂), relativeOrbitalIntegral ψ₁ ψ₂ γ f := by
  rw [sum_besselPoincareSeries_pair_eq_sum_orbital, ← Finset.sum_filter_add_sum_filter_not
    S (IsRelevantCell ψ₁ ψ₂)]
  have hvanish : ∑ γ ∈ S.filter (fun γ ↦ ¬ IsRelevantCell ψ₁ ψ₂ γ),
      relativeOrbitalIntegral ψ₁ ψ₂ γ f = 0 := by
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hnot : ¬ IsRelevantCell ψ₁ ψ₂ γ := (Finset.mem_filter.mp hγ).2
    exact relativeOrbitalIntegral_eq_zero_of_incompatible (not_isRelevantCell_iff.mp hnot) f
  rw [hvanish, add_zero]

/-- Pairing `besselPoincareSeries ψ₁ f` against any `(H₁, ψ₁; H₂, ψ₂)`-bi-equivariant function `W`
over a finite group `G` unfolds the `H₁`-sum to `|H₁| * ∑_{g ∈ G} f(g) bar(W(g))`. -/
theorem sum_besselPoincareSeries_mul_besselBiEquivariant [Fintype G] {H₁ H₂ : Subgroup G}
    [Fintype H₁] {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle} {W : G → ℂ}
    (hW : IsBesselBiEquivariant ψ₁ ψ₂ W) (f : G → ℂ) :
    (∑ g : G, besselPoincareSeries ψ₁ f g * star (W g)) =
      (Fintype.card H₁ : ℂ) * ∑ g : G, f g * star (W g) := by
  simp only [besselPoincareSeries, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ h₁ : H₁,
      (∑ g : G, f ((h₁ : G)⁻¹ * g) * (ψ₁ h₁ : ℂ) * star (W g)) =
        ∑ x : G, f x * star (W x) := by
    intro h₁
    rw [← Equiv.sum_comp (Equiv.mulLeft (h₁ : G))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [Equiv.coe_mulLeft]
    have hW₁ : W ((h₁ : G) * x) = (ψ₁ h₁ : ℂ) * W x := by
      simpa only [Subgroup.coe_one, mul_one, map_one, Circle.coe_one] using hW h₁ x 1
    rw [inv_mul_cancel_left, hW₁, star_mul]
    calc
      f x * (ψ₁ h₁ : ℂ) * (star (W x) * star (ψ₁ h₁ : ℂ))
        = ((ψ₁ h₁ : ℂ) * star (ψ₁ h₁ : ℂ)) * (f x * star (W x)) := by ring
      _ = f x * star (W x) := by rw [circle_coe_mul_star, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact fiber-cardinality helper: for any `g` in the double coset of `γ`, the fiber of
`doubleCosetMap H₁ H₂ γ` over `g` has cardinality `Fintype.card (cellStabilizer H₁ H₂ γ)`. -/
private theorem card_fiber_doubleCosetMap {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    [DecidableEq G] (γ : G) [Fintype (cellStabilizer H₁ H₂ γ)] {g : G}
    (hg : DoubleCoset.mk H₁ H₂ g = DoubleCoset.mk H₁ H₂ γ) :
    (Finset.univ.filter (fun p : H₁ × H₂ ↦ doubleCosetMap H₁ H₂ γ p = g)).card =
      Fintype.card (cellStabilizer H₁ H₂ γ) := by
  obtain ⟨a, ha, b, hb, hgab⟩ := DoubleCoset.eq.mp hg.symm
  let u₁ : H₁ := ⟨a⁻¹, H₁.inv_mem ha⟩
  let u₂ : H₂ := ⟨b, hb⟩
  have hu : doubleCosetMap H₁ H₂ γ (u₁, u₂) = g := by
    simp only [doubleCosetMap, u₁, u₂, inv_inv, hgab]
  have hs₂_mem : ∀ s : cellStabilizer H₁ H₂ γ, γ⁻¹ * (s : G) * γ ∈ H₂ := by
    intro s
    rcases s.2.2 with ⟨k, hk, hconj⟩
    change γ * k * γ⁻¹ = (s : G) at hconj
    have heq : γ⁻¹ * (s : G) * γ = k := by rw [← hconj]; group
    rwa [heq]
  have hto_mem : ∀ p : {p : H₁ × H₂ // doubleCosetMap H₁ H₂ γ p = g},
      (p.1.1 : G) * (u₁ : G)⁻¹ ∈ cellStabilizer H₁ H₂ γ := by
    intro p
    refine ⟨H₁.mul_mem p.1.1.2 (H₁.inv_mem u₁.2), p.1.2 * u₂⁻¹, (p.1.2 * u₂⁻¹).2, ?_⟩
    have hp : (p.1.1 : G)⁻¹ * γ * (p.1.2 : G) = (u₁ : G)⁻¹ * γ * (u₂ : G) :=
      p.2.trans hu.symm
    change γ * ((p.1.2 : G) * (u₂ : G)⁻¹) * γ⁻¹ = (p.1.1 : G) * (u₁ : G)⁻¹
    calc
      γ * ((p.1.2 : G) * (u₂ : G)⁻¹) * γ⁻¹
        = (p.1.1 : G) * ((p.1.1 : G)⁻¹ * γ * (p.1.2 : G)) * (u₂ : G)⁻¹ * γ⁻¹ := by group
      _ = (p.1.1 : G) * ((u₁ : G)⁻¹ * γ * (u₂ : G)) * (u₂ : G)⁻¹ * γ⁻¹ := by rw [hp]
      _ = (p.1.1 : G) * (u₁ : G)⁻¹ := by group
  have hinv_mem : ∀ s : cellStabilizer H₁ H₂ γ,
      doubleCosetMap H₁ H₂ γ
        ((⟨(s : G), s.2.1⟩ : H₁) * u₁, (⟨γ⁻¹ * (s : G) * γ, hs₂_mem s⟩ : H₂) * u₂) = g := by
    intro s
    change ((s : G) * (u₁ : G))⁻¹ * γ * ((γ⁻¹ * (s : G) * γ) * (u₂ : G)) = g
    calc
      ((s : G) * (u₁ : G))⁻¹ * γ * ((γ⁻¹ * (s : G) * γ) * (u₂ : G))
        = (u₁ : G)⁻¹ * γ * (u₂ : G) := by group
      _ = g := hu
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun p ↦ ⟨(p.1.1 : G) * (u₁ : G)⁻¹, hto_mem p⟩
      invFun := fun s ↦ ⟨((⟨(s : G), s.2.1⟩ : H₁) * u₁,
        (⟨γ⁻¹ * (s : G) * γ, hs₂_mem s⟩ : H₂) * u₂), hinv_mem s⟩
      left_inv := fun p ↦ by
        rcases p with ⟨⟨h₁, h₂⟩, hp⟩
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          change ((h₁ : G) * (u₁ : G)⁻¹) * (u₁ : G) = (h₁ : G)
          group
        · apply Subtype.ext
          have hp' : (h₁ : G)⁻¹ * γ * (h₂ : G) = (u₁ : G)⁻¹ * γ * (u₂ : G) := hp.trans hu.symm
          change (γ⁻¹ * ((h₁ : G) * (u₁ : G)⁻¹) * γ) * (u₂ : G) = (h₂ : G)
          calc
            (γ⁻¹ * ((h₁ : G) * (u₁ : G)⁻¹) * γ) * (u₂ : G)
              = γ⁻¹ * (h₁ : G) * ((u₁ : G)⁻¹ * γ * (u₂ : G)) := by group
            _ = γ⁻¹ * (h₁ : G) * ((h₁ : G)⁻¹ * γ * (h₂ : G)) := by rw [← hp']
            _ = (h₂ : G) := by group
      right_inv := fun s ↦ by
        apply Subtype.ext
        change ((s : G) * (u₁ : G)) * (u₁ : G)⁻¹ = (s : G)
        group }

/-- **Bruhat Double-Coset Weyl Integration Formula**: on a finite group `G`, pairing any test
function `f : G → ℂ` against an `(H₁, ψ₁; H₂, ψ₂)`-bi-equivariant Bessel function `W : G → ℂ`
decomposes over `c ∈ H₁ \ G / H₂` as
`∑_{c} |H₁ ⊓ c.out H₂ c.out⁻¹|⁻¹ * bar(W(c.out)) * J_{c.out}(f)`. -/
theorem sum_group_mul_besselBiEquivariant_eq_doubleCoset_sum [Fintype G]
    {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle} {W : G → ℂ}
    (hW : IsBesselBiEquivariant ψ₁ ψ₂ W)
    [Fintype (DoubleCoset.Quotient (H₁ : Set G) H₂)]
    [∀ c : DoubleCoset.Quotient (H₁ : Set G) H₂, Fintype (cellStabilizer H₁ H₂ c.out)]
    (f : G → ℂ) :
    (∑ g : G, f g * star (W g)) =
      ∑ c : DoubleCoset.Quotient (H₁ : Set G) H₂,
        (Fintype.card (cellStabilizer H₁ H₂ c.out) : ℂ)⁻¹ *
          star (W c.out) * relativeOrbitalIntegral ψ₁ ψ₂ c.out f := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun g : G ↦ DoubleCoset.mk H₁ H₂ g)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  set γ : G := c.out
  have hout : DoubleCoset.mk H₁ H₂ γ = c := DoubleCoset.out_eq' c
  have hmaps : ∀ p ∈ (Finset.univ : Finset (H₁ × H₂)),
      doubleCosetMap H₁ H₂ γ p ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c) := by
    intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, doubleCosetMap]
    have h₁_inv : (p.1 : G)⁻¹ = ((p.1⁻¹ : H₁) : G) := rfl
    rw [h₁_inv, DoubleCoset.mk_mul_mem, DoubleCoset.mk_mem_mul, hout]
  have horb : star (W γ) * relativeOrbitalIntegral ψ₁ ψ₂ γ f =
      ∑ p : H₁ × H₂, f (doubleCosetMap H₁ H₂ γ p) * star (W (doubleCosetMap H₁ H₂ γ p)) := by
    dsimp only [relativeOrbitalIntegral, doubleCosetMap]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine (Fintype.sum_prod_type fun p : H₁ × H₂ ↦
      star (W γ) * (f ((p.1 : G)⁻¹ * γ * (p.2 : G)) * (ψ₁ p.1 : ℂ) * star (ψ₂ p.2 : ℂ))).symm.trans
      (Finset.sum_congr rfl fun p _ ↦ ?_)
    have hWp : W ((p.1 : G)⁻¹ * γ * (p.2 : G)) =
        (ψ₁ p.1⁻¹ : ℂ) * W γ * (ψ₂ p.2 : ℂ) := hW p.1⁻¹ γ p.2
    rw [hWp]
    simp only [map_inv, star_mul', ← circle_star_coe (ψ₁ p.1), star_star]
    ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at horb
  have hfib_sum : (∑ g ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c),
        ∑ p ∈ Finset.univ.filter (fun p : H₁ × H₂ ↦ doubleCosetMap H₁ H₂ γ p = g),
          f (doubleCosetMap H₁ H₂ γ p) * star (W (doubleCosetMap H₁ H₂ γ p))) =
      (Fintype.card (cellStabilizer H₁ H₂ γ) : ℂ) *
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c),
          f g * star (W g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hgc : DoubleCoset.mk H₁ H₂ g = DoubleCoset.mk H₁ H₂ γ :=
      (Finset.mem_filter.mp hg).2.trans hout.symm
    have hcongr : (∑ p ∈ Finset.univ.filter (fun p : H₁ × H₂ ↦ doubleCosetMap H₁ H₂ γ p = g),
          f (doubleCosetMap H₁ H₂ γ p) * star (W (doubleCosetMap H₁ H₂ γ p))) =
        ∑ _p ∈ Finset.univ.filter (fun p : H₁ × H₂ ↦ doubleCosetMap H₁ H₂ γ p = g),
          f g * star (W g) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, card_fiber_doubleCosetMap γ hgc, nsmul_eq_mul]
  rw [hfib_sum] at horb
  have hcard_ne : (Fintype.card (cellStabilizer H₁ H₂ γ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    (∑ g ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c), f g * star (W g))
      = (Fintype.card (cellStabilizer H₁ H₂ γ) : ℂ)⁻¹ *
          ((Fintype.card (cellStabilizer H₁ H₂ γ) : ℂ) *
            ∑ g ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c),
              f g * star (W g)) := by
          rw [inv_mul_cancel_left₀ hcard_ne]
    _ = (Fintype.card (cellStabilizer H₁ H₂ γ) : ℂ)⁻¹ *
          star (W γ) * relativeOrbitalIntegral ψ₁ ψ₂ γ f := by
          rw [← horb, mul_assoc]

/-- **Full Bessel–Poincaré Double-Coset Unfolding**: pairing `besselPoincareSeries ψ₁ f` against an
`(H₁, ψ₁; H₂, ψ₂)`-bi-equivariant Bessel function `W : G → ℂ` unfolds into `|H₁|` times the
double-coset sum of relative orbital integrals `J_{c.out}(f)`. -/
theorem sum_besselPoincareSeries_eq_doubleCoset_sum [Fintype G]
    {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle} {W : G → ℂ}
    (hW : IsBesselBiEquivariant ψ₁ ψ₂ W)
    [Fintype (DoubleCoset.Quotient (H₁ : Set G) H₂)]
    [∀ c : DoubleCoset.Quotient (H₁ : Set G) H₂, Fintype (cellStabilizer H₁ H₂ c.out)]
    (f : G → ℂ) :
    (∑ g : G, besselPoincareSeries ψ₁ f g * star (W g)) =
      (Fintype.card H₁ : ℂ) *
        ∑ c : DoubleCoset.Quotient (H₁ : Set G) H₂,
          (Fintype.card (cellStabilizer H₁ H₂ c.out) : ℂ)⁻¹ *
            star (W c.out) * relativeOrbitalIntegral ψ₁ ψ₂ c.out f := by
  rw [sum_besselPoincareSeries_mul_besselBiEquivariant hW,
    sum_group_mul_besselBiEquivariant_eq_doubleCoset_sum hW]

end BesselPoincareUnfolding

/-! ### 4. Bessel–Plancherel Spectral Expansion and Sauvageot–Bessel Spectral Isolation -/

section BesselPlancherelAndSauvageotIsolation

/-- Unitary representation of a group `G` by linear isometries on a complex Hilbert space `V`. -/
abbrev UnitaryGroupRep (G V : Type*) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Type _ :=
  G →* (V ≃ₗᵢ[ℂ] V)

/-- Group-algebra convolution operator `π(f) v = ∑_{g ∈ G} f(g) • π(g) v` on a unitary
representation `V`. -/
def repGroupAlgebraOp {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : UnitaryGroupRep G V) (f : G → ℂ) : V →ₗ[ℂ] V where
  toFun v := ∑ g : G, f g • π g v
  map_add' v₁ v₂ := by simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp only [map_smul, RingHom.id_apply, Finset.smul_sum, smul_comm c]

/-- Bessel `(H, ψ)`-isotypic projection operator `P_{H, ψ} v = ∑_{h ∈ H} ψ(h) • π(h) v`. -/
def besselIsotypicProj {G V : Type*} [Group G] {H : Subgroup G} [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : UnitaryGroupRep G V) (ψ : H →* Circle) : V →ₗ[ℂ] V where
  toFun v := ∑ h : H, (ψ h : ℂ) • π (h : G) v
  map_add' v₁ v₂ := by simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp only [map_smul, RingHom.id_apply, Finset.smul_sum, smul_comm c]

/-- Positive-definite self-convolution `(f^* ⋆ f)(g) = ∑_{x ∈ G} bar(f(x)) f(x g)` on a finite
group `G`. -/
def groupConvStar {G : Type*} [Group G] [Fintype G] (f : G → ℂ) (g : G) : ℂ :=
  ∑ x : G, star (f x) * f (x * g)

private lemma unitary_inner_left_inv {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : UnitaryGroupRep G V) (g : G) (v₁ v₂ : V) :
    inner ℂ (π g v₁) v₂ = inner ℂ v₁ (π g⁻¹ v₂) := by
  have hcancel : π g (π g⁻¹ v₂) = v₂ := by
    change (π g * π g⁻¹) v₂ = v₂
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  conv_lhs => rw [← hcancel]
  exact (π g).inner_map_map v₁ (π g⁻¹ v₂)

/-- **Spectral–Geometric Bessel Matrix-Coefficient Identity**: for any unitary representation `π`
of a finite group `G`, weighting `relativeOrbitalIntegral ψ₁ ψ₂ γ f` against the matrix coefficient
`⟨v₁, π(γ) v₂⟩` equals `⟨besselIsotypicProj π ψ₁ v₁, π(f) (besselIsotypicProj π ψ₂ v₂)⟩`. -/
theorem sum_relativeOrbitalIntegral_inner_eq_besselProj {G V : Type*} [Group G] [Fintype G]
    {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : UnitaryGroupRep G V) (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle)
    (f : G → ℂ) (v₁ v₂ : V) :
    (∑ γ : G, relativeOrbitalIntegral ψ₁ ψ₂ γ f * inner ℂ v₁ (π γ v₂)) =
      inner ℂ (besselIsotypicProj π ψ₁ v₁)
        (repGroupAlgebraOp π f (besselIsotypicProj π ψ₂ v₂)) := by
  have hlhs : (∑ γ : G, relativeOrbitalIntegral ψ₁ ψ₂ γ f * inner ℂ v₁ (π γ v₂)) =
      ∑ h₁ : H₁, ∑ h₂ : H₂, ∑ g : G,
        f g * star (ψ₁ h₁ : ℂ) * (ψ₂ h₂ : ℂ) *
          inner ℂ (π (h₁ : G) v₁) (π g (π (h₂ : G) v₂)) := by
    unfold relativeOrbitalIntegral
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Fintype.sum_bijective (fun h₁ : H₁ ↦ h₁⁻¹) inv_bijective _ _ fun h₁ ↦ ?_
    rw [Finset.sum_comm]
    refine Fintype.sum_bijective (fun h₂ : H₂ ↦ h₂⁻¹) inv_bijective _ _ fun h₂ ↦ ?_
    have hbij : Function.Bijective (fun γ : G ↦ (h₁ : G)⁻¹ * γ * (h₂ : G)) :=
      (Group.mulRight_bijective (h₂ : G)).comp (Group.mulLeft_bijective (h₁ : G)⁻¹)
    refine Fintype.sum_bijective (fun γ : G ↦ (h₁ : G)⁻¹ * γ * (h₂ : G)) hbij _ _ fun γ ↦ ?_
    have hmat : inner ℂ v₁ (π γ v₂) =
        inner ℂ (π ((h₁⁻¹ : H₁) : G) v₁)
          (π ((h₁ : G)⁻¹ * γ * (h₂ : G)) (π ((h₂⁻¹ : H₂) : G) v₂)) := by
      rw [unitary_inner_left_inv π ((h₁⁻¹ : H₁) : G)]
      congr 1
      simp only [Subgroup.coe_inv, inv_inv]
      change π γ v₂ = (π (h₁ : G) * (π ((h₁ : G)⁻¹ * γ * (h₂ : G)) * π (h₂ : G)⁻¹)) v₂
      rw [← map_mul, ← map_mul]
      congr 1
      group
    rw [hmat]
    simp only [map_inv, ← circle_star_coe, star_star]
  have hrhs : inner ℂ (besselIsotypicProj π ψ₁ v₁)
        (repGroupAlgebraOp π f (besselIsotypicProj π ψ₂ v₂)) =
      ∑ h₁ : H₁, ∑ h₂ : H₂, ∑ g : G,
        f g * star (ψ₁ h₁ : ℂ) * (ψ₂ h₂ : ℂ) *
          inner ℂ (π (h₁ : G) v₁) (π g (π (h₂ : G) v₂)) := by
    rw [besselIsotypicProj, repGroupAlgebraOp]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [inner_smul_left, ← Complex.star_def, inner_sum, Finset.mul_sum]
    simp_rw [inner_smul_right, besselIsotypicProj, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, inner_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    have hsmul : π g ((ψ₂ h₂ : ℂ) • π (h₂ : G) v₂) = (ψ₂ h₂ : ℂ) • π g (π (h₂ : G) v₂) :=
      map_smul (π g) (ψ₂ h₂ : ℂ) (π (h₂ : G) v₂)
    rw [hsmul, inner_smul_right]
    ring
  rw [hlhs, hrhs]

/-- **Bessel–Parseval Spectral Positivity Identity**: for `H₁ = H₂ = H`, `ψ₁ = ψ₂ = ψ`, and any
unitary representation `π` and vector `v ∈ V`, the matrix-coefficient orbital sum of `f^* ⋆ f`
equals the nonnegative squared norm `‖π(f) (besselIsotypicProj π ψ v)‖²`. -/
theorem sum_relativeOrbitalIntegral_convStar_eq_norm_sq {G V : Type*} [Group G] [Fintype G]
    {H : Subgroup G} [Fintype H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : UnitaryGroupRep G V) (ψ : H →* Circle) (f : G → ℂ) (v : V) :
    (∑ γ : G, relativeOrbitalIntegral ψ ψ γ (groupConvStar f) * inner ℂ v (π γ v)) =
      ((‖repGroupAlgebraOp π f (besselIsotypicProj π ψ v)‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_relativeOrbitalIntegral_inner_eq_besselProj]
  set w : V := besselIsotypicProj π ψ v
  have hconv : inner ℂ w (repGroupAlgebraOp π (groupConvStar f) w) =
      inner ℂ (repGroupAlgebraOp π f w) (repGroupAlgebraOp π f w) := by
    unfold repGroupAlgebraOp groupConvStar
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.sum_smul]
    rw [inner_sum]
    simp_rw [inner_sum, inner_smul_right, sum_inner, inner_smul_left, ← Complex.star_def,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine (Fintype.sum_bijective (fun y : G ↦ x⁻¹ * y) (Group.mulLeft_bijective x⁻¹)
      _ _ fun _ ↦ rfl).symm.trans ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_inv_cancel_left]
    have hact : π (x⁻¹ * y) w = π x⁻¹ (π y w) := by
      change (π (x⁻¹ * y)) w = (π x⁻¹ * π y) w
      rw [map_mul]
    rw [hact, ← unitary_inner_left_inv π x]
    ring
  rw [hconv, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Nonnegative spectral Bessel period weight `|B(θ)|² ∈ ℝ≥0` attached to a spectral Bessel
amplitude `B : Θ → ℂ`. -/
noncomputable def besselPeriodWeight {Θ : Type*} (B : Θ → ℂ) (θ : Θ) : ℝ≥0 :=
  ‖B θ‖₊ ^ 2

/-- **Bessel–Plancherel Spectral Measure** `|B(θ)|² dμ(θ)` defined as the `Measure.withDensity`
modification of a spectral Plancherel measure `μ : Measure Θ` by `besselPeriodWeight B`. -/
noncomputable def besselSpectralMeasure {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (B : Θ → ℂ) : Measure Θ :=
  μ.withDensity (fun θ ↦ (besselPeriodWeight B θ : ℝ≥0∞))

/-- Integrating a real spectral multiplier `g : Θ → ℝ` against `besselSpectralMeasure μ B` produces
`∫ θ, g θ * ‖B θ‖ ^ 2 ∂μ`. -/
theorem integral_besselSpectralMeasure {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {B : Θ → ℂ} (hB : Measurable (besselPeriodWeight B)) (g : Θ → ℝ) :
    (∫ θ, g θ ∂besselSpectralMeasure μ B) = ∫ θ, g θ * ‖B θ‖ ^ 2 ∂μ := by
  unfold besselSpectralMeasure
  rw [integral_withDensity_eq_integral_smul hB]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  simp only [besselPeriodWeight, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm]
  ring

/-- On any measurable spectral window `Ω ⊆ Θ`, `(besselSpectralMeasure μ B).real Ω` equals the
integrated squared Bessel period mass `∫_{Ω} ‖B(θ)‖² dμ(θ)`. -/
theorem measureReal_besselSpectralMeasure {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {B : Θ → ℂ} (hB : Measurable (besselPeriodWeight B)) {Ω : Set Θ} (hΩ : MeasurableSet Ω) :
    (besselSpectralMeasure μ B).real Ω = ∫ θ in Ω, ‖B θ‖ ^ 2 ∂μ := by
  rw [← integral_indicator_one hΩ, integral_besselSpectralMeasure μ hB, ← integral_indicator hΩ]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  by_cases hθ : θ ∈ Ω
  · simp only [Set.indicator_of_mem hθ, Pi.one_apply, one_mul]
  · simp only [Set.indicator_of_notMem hθ, zero_mul]

/-- **Single-Level Sauvageot–Bessel Spectral Window Bounds**: if a geometric relative trace
functional `I_geom : 𝒜 → ℝ` satisfies the Bessel–Plancherel identity
`I_geom f = ∫ transform f * ‖B‖² dμ_spec`, then for every measurable spectral window `Ω ⊆ Θ` and
every admissible sandwich `s` of `Ω.indicator 1`, `∫_{Ω} ‖B‖² dμ_spec` is bracketed between
`I_geom s.lower` and `I_geom s.upper`. -/
theorem bessel_spectral_window_bounds_of_sandwich {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl μ_spec : Measure Θ}
    {B : Θ → ℂ} (hB : Measurable (besselPeriodWeight B))
    {I_geom : 𝒜 → ℝ}
    (hrtf : ∀ f : 𝒜, I_geom f = ∫ θ, transform f θ * ‖B θ‖ ^ 2 ∂μ_spec)
    {Ω : Set Θ} (hΩ : MeasurableSet Ω)
    (s : AdmissibleSandwich transform μ_Pl (Ω.indicator 1))
    (hlow_int : Integrable (fun θ ↦ transform s.lower θ * ‖B θ‖ ^ 2) μ_spec)
    (hupp_int : Integrable (fun θ ↦ transform s.upper θ * ‖B θ‖ ^ 2) μ_spec) :
    I_geom s.lower ≤ (∫ θ in Ω, ‖B θ‖ ^ 2 ∂μ_spec) ∧
      (∫ θ in Ω, ‖B θ‖ ^ 2 ∂μ_spec) ≤ I_geom s.upper := by
  have hlow_wd : Integrable (transform s.lower) (besselSpectralMeasure μ_spec B) := by
    unfold besselSpectralMeasure
    rw [integrable_withDensity_iff_integrable_smul hB]
    refine hlow_int.congr (Eventually.of_forall fun θ ↦ ?_)
    simp only [besselPeriodWeight, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm]
    ring
  have hupp_wd : Integrable (transform s.upper) (besselSpectralMeasure μ_spec B) := by
    unfold besselSpectralMeasure
    rw [integrable_withDensity_iff_integrable_smul hB]
    refine hupp_int.congr (Eventually.of_forall fun θ ↦ ?_)
    simp only [besselPeriodWeight, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm]
    ring
  have hbds := measureReal_bounds_of_admissibleSandwich hΩ s hlow_wd hupp_wd
  rw [integral_besselSpectralMeasure μ_spec hB (transform s.lower),
    integral_besselSpectralMeasure μ_spec hB (transform s.upper),
    measureReal_besselSpectralMeasure μ_spec hB hΩ, ← hrtf s.lower, ← hrtf s.upper] at hbds
  exact hbds

/-- **Combined Sauvageot–Bessel Spectral Isolation Corollary (Weighted Form)**: if a sequence of
geometric relative trace functionals `I_geom n` expands spectrally as
`∫ transform f * ‖B n‖² d(μ_spec n)` and converges on admissible transforms to `∫ transform f dμ_Pl`
for an `L¹(μ_Pl)`-sandwich-dense transform, then for every relatively compact measurable
`μ_Pl`-continuity set `Ω` and every continuous weight `w : Θ → ℝ`,
`∫_Ω w(θ) ‖B_n(θ)‖² d(μ_spec n) → ∫_Ω w(θ) dμ_Pl`. -/
theorem sauvageot_bessel_spectral_isolation_weighted {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ_Pl)
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, Measurable (besselPeriodWeight (B n)))
    {I_geom : ℕ → 𝒜 → ℝ}
    (hrtf : ∀ (n : ℕ) (f : 𝒜), I_geom n f = ∫ θ, transform f θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun θ ↦ transform f θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      Tendsto (fun n ↦ I_geom n f) atTop (𝓝 (∫ θ, transform f θ ∂μ_Pl)))
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ_Pl Ω) {w : Θ → ℝ} (hw : Continuous w) :
    Tendsto (fun n ↦ ∫ θ in Ω, w θ * ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop
      (𝓝 (∫ θ in Ω, w θ ∂μ_Pl)) := by
  let ν : ℕ → Measure Θ := fun n ↦ besselSpectralMeasure (μ_spec n) (B n)
  have hν_lim := sauvageot_tendsto_setIntegral_of_isContinuitySet hdense hΩ_meas hΩ_compact
    hΩ_cont hw (ν := ν)
    (fun f hf ↦ by
      filter_upwards [hint f hf] with n hn
      change Integrable (transform f) (besselSpectralMeasure (μ_spec n) (B n))
      unfold besselSpectralMeasure
      rw [integrable_withDensity_iff_integrable_smul (hB n)]
      refine hn.congr (Eventually.of_forall fun θ ↦ ?_)
      simp only [besselPeriodWeight, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm]
      ring)
    (fun f hf ↦ by
      have hfun : (fun n ↦ ∫ θ, transform f θ ∂(ν n)) = fun n ↦ I_geom n f := by
        ext n
        rw [integral_besselSpectralMeasure (μ_spec n) (hB n), hrtf n f]
      rw [hfun]
      exact hlim f hf)
  have hset_eq : (fun n ↦ ∫ θ in Ω, w θ ∂(ν n)) =
      fun n ↦ ∫ θ in Ω, w θ * ‖B n θ‖ ^ 2 ∂(μ_spec n) := by
    ext n
    simp only [ν, besselSpectralMeasure]
    rw [setIntegral_withDensity_eq_setIntegral_smul (hB n) w hΩ_meas]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    simp only [besselPeriodWeight, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm]
    ring
  rwa [hset_eq] at hν_lim

/-- **Combined Sauvageot–Bessel Spectral Isolation Corollary (Window Mass Form)**: under the
hypotheses of `sauvageot_bessel_spectral_isolation_weighted`, for every relatively compact
measurable `μ_Pl`-continuity set `Ω`, `∫_Ω ‖B_n(θ)‖² d(μ_spec n) → μ_Pl.real Ω`. -/
theorem sauvageot_bessel_spectral_isolation {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ_Pl)
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, Measurable (besselPeriodWeight (B n)))
    {I_geom : ℕ → 𝒜 → ℝ}
    (hrtf : ∀ (n : ℕ) (f : 𝒜), I_geom n f = ∫ θ, transform f θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun θ ↦ transform f θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      Tendsto (fun n ↦ I_geom n f) atTop (𝓝 (∫ θ, transform f θ ∂μ_Pl)))
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ_Pl Ω) :
    Tendsto (fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop (𝓝 (μ_Pl.real Ω)) := by
  have h := sauvageot_bessel_spectral_isolation_weighted hdense hB hrtf hint hlim
    hΩ_meas hΩ_compact hΩ_cont (w := (1 : Θ → ℝ)) continuous_const
  have hfun : (fun n ↦ ∫ θ in Ω, (1 : Θ → ℝ) θ * ‖B n θ‖ ^ 2 ∂(μ_spec n)) =
      fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n) := by
    ext n
    simp only [Pi.one_apply, one_mul]
  have hlim_rhs : (∫ θ in Ω, (1 : Θ → ℝ) θ ∂μ_Pl) = μ_Pl.real Ω := by
    rw [← integral_indicator hΩ_meas, integral_indicator_one hΩ_meas]
  rwa [hfun, hlim_rhs] at h

/-- **Unconditional `C_c(Θ, ℝ)` Sauvageot–Bessel Spectral Isolation**: if geometric relative trace
functionals `I_geom n φ = ∫ φ * ‖B n‖² d(μ_spec n)` on `C_c(Θ, ℝ)` converge to `∫ φ dμ_Pl`, then
`∫_Ω ‖B_n(θ)‖² d(μ_spec n) → μ_Pl.real Ω` on every relatively compact measurable set `Ω` satisfying
`μ_Pl (frontier Ω) = 0`. -/
theorem sauvageot_bessel_spectral_isolation_compactlySupported {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {μ_Pl : Measure Θ} [IsFiniteMeasureOnCompacts μ_Pl]
    [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, Measurable (besselPeriodWeight (B n)))
    {I_geom : ℕ → CompactlySupportedContinuousMap Θ ℝ → ℝ}
    (hrtf : ∀ (n : ℕ) (φ : CompactlySupportedContinuousMap Θ ℝ),
      I_geom n φ = ∫ θ, φ θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
      ∀ᶠ n in atTop, Integrable (fun θ ↦ φ θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
      Tendsto (fun n ↦ I_geom n φ) atTop (𝓝 (∫ θ, φ θ ∂μ_Pl)))
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_frontier : μ_Pl (frontier Ω) = 0) :
    Tendsto (fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop (𝓝 (μ_Pl.real Ω)) :=
  sauvageot_bessel_spectral_isolation (isSandwichDense_compactlySupported μ_Pl) hB hrtf
    (fun φ _ ↦ hint φ) (fun φ _ ↦ hlim φ) hΩ_meas hΩ_compact
    (isContinuitySet_iff.mpr hΩ_frontier)

end BesselPlancherelAndSauvageotIsolation

/-! ### 5. Concrete `GL₂` Unipotent Realizations and Incompatibility Sharpness -/

section ConcreteGL2RealizationsAndSharpness

/-- Upper-triangular `2 × 2` unipotent matrix `[[1, x], [0, 1]]` over a commutative ring `R`. -/
def unipotentUpperMat {R : Type*} [CommRing R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then x else 0

private lemma unipotentUpperMat_zero (R : Type*) [CommRing R] :
    unipotentUpperMat (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentUpperMat]

private lemma unipotentUpperMat_mul {R : Type*} [CommRing R] (x y : R) :
    unipotentUpperMat x * unipotentUpperMat y = unipotentUpperMat (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotentUpperMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Canonical monoid homomorphism `Multiplicative R →* GL₂(R)` embedding `x` as
`[[1, x], [0, 1]]`. -/
def unipotentUpperHom (R : Type*) [CommRing R] :
    Multiplicative R →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun x :=
    { val := unipotentUpperMat (Multiplicative.toAdd x)
      inv := unipotentUpperMat (-Multiplicative.toAdd x)
      val_inv := by
        rw [unipotentUpperMat_mul, add_neg_cancel, unipotentUpperMat_zero]
      inv_val := by
        rw [unipotentUpperMat_mul, neg_add_cancel, unipotentUpperMat_zero] }
  map_one' := by
    ext i j
    simp only [toAdd_one, unipotentUpperMat_zero, Units.val_one]
  map_mul' x y := by
    ext i j
    simp only [Units.val_mul, toAdd_mul, unipotentUpperMat_mul]

/-- The upper-triangular unipotent subgroup `N(R) ≤ GL₂(R)` over a commutative ring `R`. -/
def unipotentUpperSubgroup (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) :=
  (unipotentUpperHom R).range

/-- Canonical bijection `R ≃ unipotentUpperSubgroup R` given by `x ↦ [[1, x], [0, 1]]` and reading
off the `(0, 1)`-superdiagonal entry. -/
def unipotentUpperEquiv (R : Type*) [CommRing R] : R ≃ unipotentUpperSubgroup R where
  toFun x := ⟨unipotentUpperHom R (Multiplicative.ofAdd x), ⟨Multiplicative.ofAdd x, rfl⟩⟩
  invFun h := h.1.val 0 1
  left_inv x := by simp [unipotentUpperHom, unipotentUpperMat]
  right_inv := by
    rintro ⟨_, ⟨y, rfl⟩⟩
    apply Subtype.ext
    apply Units.ext
    simp [unipotentUpperHom, unipotentUpperMat]

instance instFintypeUnipotentUpperSubgroup (R : Type*) [CommRing R] [Fintype R] :
    Fintype (unipotentUpperSubgroup R) :=
  Fintype.ofEquiv R (unipotentUpperEquiv R)

/-- The long Weyl element `w = [[0, 1], [1, 0]] ∈ GL₂(R)` over a commutative ring `R`. -/
def weylLongGL2 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j ↦ if i = j then 0 else 1
  inv := Matrix.of fun i j ↦ if i = j then 0 else 1
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Bruhat Regularity of the Long Weyl Cell in `GL₂(R)`**: for every commutative ring `R`,
`N(R) ⊓ w N(R) w⁻¹ = ⊥`
(`IsRegularCell (unipotentUpperSubgroup R) (unipotentUpperSubgroup R) w`). -/
theorem isRegularCell_weylLongGL2 (R : Type*) [CommRing R] :
    IsRegularCell (unipotentUpperSubgroup R) (unipotentUpperSubgroup R) (weylLongGL2 R) := by
  rw [isRegularCell_iff]
  rintro ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩ hcomm
  have hmat : unipotentUpperMat (Multiplicative.toAdd x) * (weylLongGL2 R).val =
      (weylLongGL2 R).val * unipotentUpperMat (Multiplicative.toAdd y) :=
    congrArg Units.val hcomm
  have hx0 : Multiplicative.toAdd x = 0 := by
    have h00 := congrFun (congrFun hmat 0) 0
    simpa [unipotentUpperMat, weylLongGL2, Matrix.mul_apply, Fin.sum_univ_two] using h00
  have hy0 : Multiplicative.toAdd y = 0 := by
    have h11 := congrFun (congrFun hmat 1) 1
    simpa [unipotentUpperMat, weylLongGL2, Matrix.mul_apply, Fin.sum_univ_two] using h11.symm
  have hx1 : x = 1 := Multiplicative.toAdd.injective (hx0.trans toAdd_one.symm)
  have hy1 : y = 1 := Multiplicative.toAdd.injective (hy0.trans toAdd_one.symm)
  subst hx1 hy1
  exact ⟨Subtype.ext (map_one _), Subtype.ext (map_one _)⟩

/-- Nontrivial order-2 unitary character `Multiplicative (ZMod 2) →* Circle` sending `0 ↦ 1` and
`1 ↦ -1`. -/
noncomputable def zmod2CircleHom : Multiplicative (ZMod 2) →* Circle where
  toFun x := (-1 : Circle) ^ (Multiplicative.toAdd x).val
  map_one' := by simp only [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' x y := by
    have hsq : (-1 : Circle) ^ 2 = 1 := by rw [sq, neg_mul_neg, one_mul]
    have hmod : ∀ n : ℕ, (-1 : Circle) ^ (n % 2) = (-1 : Circle) ^ n := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n 2]
      rw [pow_add, pow_mul, hsq, one_pow, one_mul]
    rw [toAdd_mul, ZMod.val_add, hmod, pow_add]

/-- Nontrivial generic unitary character `ψ : N(𝔽₂) →* Circle` on the upper-triangular unipotent
subgroup of `GL₂(𝔽₂)`, reading off the `(0, 1)`-superdiagonal entry. -/
noncomputable def genericCharGL2F2 : unipotentUpperSubgroup (ZMod 2) →* Circle where
  toFun h := zmod2CircleHom (Multiplicative.ofAdd (h.1.val 0 1))
  map_one' := by
    have h01 : ((1 : unipotentUpperSubgroup (ZMod 2)).1.val 0 1) = 0 := rfl
    rw [h01, ofAdd_zero, map_one]
  map_mul' h₁ h₂ := by
    rcases h₁ with ⟨_, ⟨x, rfl⟩⟩
    rcases h₂ with ⟨_, ⟨y, rfl⟩⟩
    have hmul01 : ((unipotentUpperHom (ZMod 2) x * unipotentUpperHom (ZMod 2) y).val 0 1) =
        Multiplicative.toAdd x + Multiplicative.toAdd y := by
      rw [← map_mul]
      simp [unipotentUpperHom, unipotentUpperMat]
    have hx01 : (unipotentUpperHom (ZMod 2) x).val 0 1 = Multiplicative.toAdd x := by
      simp [unipotentUpperHom, unipotentUpperMat]
    have hy01 : (unipotentUpperHom (ZMod 2) y).val 0 1 = Multiplicative.toAdd y := by
      simp [unipotentUpperHom, unipotentUpperMat]
    change zmod2CircleHom (Multiplicative.ofAdd
      ((unipotentUpperHom (ZMod 2) x * unipotentUpperHom (ZMod 2) y).val 0 1)) = _
    rw [hmul01, hx01, hy01, ofAdd_add, map_mul]

/-- **Concrete Non-Vacuity Realization on `GL₂(𝔽₂)`**: `GL₂(𝔽₂)` is non-abelian,
`genericCharGL2F2` is a nontrivial unitary character on `N(𝔽₂)`, the long Weyl cell `w` is regular
with `J_w(δ_w) = 1`, and the identity cell is relevant for `(ψ, ψ)` with `J_1(δ_1) = 2`. -/
theorem exists_gl2_f2_bessel_orbital_dichotomy :
    let G := Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)
    let N := unipotentUpperSubgroup (ZMod 2)
    let ψ := genericCharGL2F2
    let w := weylLongGL2 (ZMod 2)
    (∃ g₁ g₂ : G, g₁ * g₂ ≠ g₂ * g₁) ∧
      ψ ≠ 1 ∧
      IsRegularCell N N w ∧
      relativeOrbitalIntegral ψ ψ w (Pi.single w (1 : ℂ)) = 1 ∧
      IsRelevantCell ψ ψ (1 : G) ∧
      relativeOrbitalIntegral ψ ψ (1 : G) (Pi.single (1 : G) (1 : ℂ)) = 2 := by
  dsimp only
  let G := Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)
  let u₁ : unipotentUpperSubgroup (ZMod 2) := unipotentUpperEquiv (ZMod 2) 1
  have hu₁_char : genericCharGL2F2 u₁ = -1 := by
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    simp [genericCharGL2F2, u₁, unipotentUpperEquiv, unipotentUpperHom, unipotentUpperMat,
      zmod2CircleHom, hval1]
  have hchar_ne_one : genericCharGL2F2 ≠ 1 := by
    intro heq
    have hval : genericCharGL2F2 u₁ = 1 := by rw [heq]; rfl
    rw [hu₁_char] at hval
    have hcoe : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val hval
    norm_num at hcoe
  have hnoncomm : (u₁ : G) * weylLongGL2 (ZMod 2) ≠ weylLongGL2 (ZMod 2) * (u₁ : G) := by
    intro heq
    have h00 : ((u₁ : G) * weylLongGL2 (ZMod 2)).val 0 0 =
        (weylLongGL2 (ZMod 2) * (u₁ : G)).val 0 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 0) (congrArg Units.val heq)
    have hleft : ((u₁ : G) * weylLongGL2 (ZMod 2)).val 0 0 = 1 := by
      simp [u₁, unipotentUpperEquiv, unipotentUpperHom, unipotentUpperMat, weylLongGL2,
        Matrix.mul_apply]
    have hright : (weylLongGL2 (ZMod 2) * (u₁ : G)).val 0 0 = 0 := by
      simp [u₁, unipotentUpperEquiv, unipotentUpperHom, unipotentUpperMat, weylLongGL2,
        Matrix.mul_apply]
    rw [hleft, hright] at h00
    exact one_ne_zero h00
  have hreg_w : IsRegularCell (unipotentUpperSubgroup (ZMod 2))
      (unipotentUpperSubgroup (ZMod 2)) (weylLongGL2 (ZMod 2)) :=
    isRegularCell_weylLongGL2 (ZMod 2)
  refine ⟨⟨(u₁ : G), weylLongGL2 (ZMod 2), hnoncomm⟩, hchar_ne_one, hreg_w,
    relativeOrbitalIntegral_regular_single_self genericCharGL2F2 genericCharGL2F2 hreg_w,
    (isRelevantCell_one_iff genericCharGL2F2 genericCharGL2F2).mpr rfl, ?_⟩
  -- Evaluate `J_1(Pi.single 1 1)` via `unipotentUpperEquiv (ZMod 2) : ZMod 2 ≃ N(𝔽₂)`.
  let δ₁ : G → ℂ := Pi.single (1 : G) (1 : ℂ)
  change relativeOrbitalIntegral genericCharGL2F2 genericCharGL2F2 (1 : G) δ₁ = 2
  dsimp only [relativeOrbitalIntegral]
  rw [← Equiv.sum_comp (unipotentUpperEquiv (ZMod 2))]
  have hinner : ∀ a : ZMod 2,
      (∑ h₂ : unipotentUpperSubgroup (ZMod 2),
        δ₁ ((unipotentUpperEquiv (ZMod 2) a : G)⁻¹ * (1 : G) * (h₂ : G)) *
          (genericCharGL2F2 (unipotentUpperEquiv (ZMod 2) a) : ℂ) *
            star (genericCharGL2F2 h₂ : ℂ)) = 1 := by
    intro a
    rw [← Equiv.sum_comp (unipotentUpperEquiv (ZMod 2))]
    have hprod_eq : ∀ b : ZMod 2,
        ((unipotentUpperEquiv (ZMod 2) a : G)⁻¹ * (1 : G) *
            (unipotentUpperEquiv (ZMod 2) b : G) = 1) ↔ a = b := by
      intro b
      rw [mul_one, inv_mul_eq_one]
      constructor
      · intro heq
        exact (unipotentUpperEquiv (ZMod 2)).injective (Subtype.ext heq)
      · rintro rfl
        rfl
    rw [Finset.sum_eq_single a]
    · have hsame : (unipotentUpperEquiv (ZMod 2) a : G)⁻¹ * (1 : G) *
          (unipotentUpperEquiv (ZMod 2) a : G) = 1 := (hprod_eq a).mpr rfl
      rw [hsame]
      simp only [δ₁, Pi.single_eq_same, one_mul, circle_coe_mul_star]
    · intro b _ hba
      have hne_g : (unipotentUpperEquiv (ZMod 2) a : G)⁻¹ * (1 : G) *
          (unipotentUpperEquiv (ZMod 2) b : G) ≠ 1 :=
        fun heq ↦ hba ((hprod_eq b).mp heq).symm
      simp only [δ₁, Pi.single_eq_of_ne hne_g, zero_mul]
    · intro habs
      exact False.elim (habs (Finset.mem_univ a))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ]
  norm_num

/-- **General Identity-Cell Incompatibility Sharpness**: for any group `G`, finite subgroup
`H ≤ G`, and distinct unitary characters `ψ₁ ≠ ψ₂ : H →* Circle`, the identity cell `1 ∈ G` is
irrelevant and `relativeOrbitalIntegral ψ₁ ψ₂ 1 f = 0` for every test function `f : G → ℂ`. -/
theorem not_exists_nonzero_orbital_identity_of_ne_char {G : Type*} [Group G]
    {H : Subgroup G} [Fintype H] {ψ₁ ψ₂ : H →* Circle} (hne : ψ₁ ≠ ψ₂) :
    ¬ IsRelevantCell ψ₁ ψ₂ (1 : G) ∧
      ¬ ∃ f : G → ℂ, relativeOrbitalIntegral ψ₁ ψ₂ (1 : G) f ≠ 0 := by
  have hnot_rel : ¬ IsRelevantCell ψ₁ ψ₂ (1 : G) := by
    rwa [isRelevantCell_one_iff]
  refine ⟨hnot_rel, ?_⟩
  rintro ⟨f, hf⟩
  exact hf (relativeOrbitalIntegral_eq_zero_of_incompatible
    (not_isRelevantCell_iff.mp hnot_rel) f)

/-- **Concrete `GL₂(𝔽₂)` Incompatibility Sharpness**: for the mismatched character pair
`(genericCharGL2F2, 1)` on `N(𝔽₂) ≤ GL₂(𝔽₂)`, the identity orbital integral vanishes identically
(`¬ ∃ f, J_1(f) ≠ 0`), while the regular Weyl orbital integral stays nonzero (`J_w(δ_w) = 1`). -/
theorem not_exists_gl2_f2_identity_orbital_of_incompatible_chars :
    let G := Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)
    let N := unipotentUpperSubgroup (ZMod 2)
    let w := weylLongGL2 (ZMod 2)
    genericCharGL2F2 ≠ 1 ∧
      (¬ ∃ f : G → ℂ, relativeOrbitalIntegral genericCharGL2F2 (1 : N →* Circle) (1 : G) f ≠ 0) ∧
      relativeOrbitalIntegral genericCharGL2F2 (1 : N →* Circle) w (Pi.single w (1 : ℂ)) = 1 := by
  dsimp only
  have hmain := exists_gl2_f2_bessel_orbital_dichotomy
  have hne : genericCharGL2F2 ≠ 1 := hmain.2.1
  refine ⟨hne, (not_exists_nonzero_orbital_identity_of_ne_char hne).2,
    relativeOrbitalIntegral_regular_single_self genericCharGL2F2 1
      (isRegularCell_weylLongGL2 (ZMod 2))⟩

end ConcreteGL2RealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
