module

public import PaperLib.AlgebraicGeometry.Arakelov.Divisor.Degree
public import PaperLib.AlgebraicGeometry.Arakelov.GreenKernel

/-!
# Arakelov Surface Intersection Pairings, Hodge Index Theorem, and Adjunction Inequality

Let $K$ be a number field with group of base Arakelov divisors $\mathrm{Div}_{\mathrm{Ar}}(K)$ and
Arakelov degree $\widehat{\deg} : \mathrm{Div}_{\mathrm{Ar}}(K) \to \mathbb{R}$. On an arithmetic
surface $\pi : \mathcal{X} \to \mathrm{Spec}(\mathcal{O}_K)$ of generic genus $g$, the real Arakelov
divisor group carries a symmetric $\mathbb{R}$-bilinear intersection pairing
$\langle \cdot, \cdot \rangle_{\mathrm{Ar}}$, a generic-degree linear functional
$\deg : E \to \mathbb{R}$, and an additive pullback $\pi^* : \mathrm{Div}_{\mathrm{Ar}}(K) \to E$
of base Arakelov divisors satisfying base-fiber isotropy, the base projection formula
$\langle D, \pi^* B \rangle_{\mathrm{Ar}} = \widehat{\deg}(B)\,\deg(D)$, and negative
semidefiniteness on the generic-degree-zero hyperplane $\ker(\deg)$.

This module develops the axiomatic theory of Arakelov surface intersection pairings over $K$
(`NumberField.IsArakelovSurfacePairing`), base twist self-intersection expansion and existence of
strictly positive twists via surjectivity of $\widehat{\deg}$, the algebraic index inequality, the
Faltings–Hriljac arithmetic Hodge index theorem (reversed Cauchy–Schwarz inequality and orthogonal
negativity), the canonical self-intersection and arithmetic adjunction inequalities, and the
canonical Néron–Tate–Hriljac product realization on
$\mathbb{R} \times \mathbb{R} \times J \times \prod_{v \in S} \mathbb{R}^{C_v}$ built from any real
inner product space $J$ and any finite family of connected special-fiber intersection matrices
(`Matrix.IsConnectedFiberMatrix` and `TauCeti.NumericalType`).

## Main declarations

- `NumberField.IsArakelovSurfacePairing`, `NumberField.isArakelovSurfacePairing_iff`: `Prop` mixin
  for symmetric bilinear pairings on an $\mathbb{R}$-module $E$ equipped with generic degree
  `deg : E →ₗ[ℝ] ℝ` and base pullback `basePullback : ArakelovDivisor K →+ E`.
- `NumberField.pairing_add_basePullback_self`,
  `NumberField.exists_pairing_add_basePullback_self_pos`,
  `NumberField.deg_ne_zero_of_pairing_self_pos`: base twist self-intersection expansion, positive
  base twists when $\deg(L) \ne 0$, and nonvanishing generic degree when $\langle H, H \rangle > 0$.
- `NumberField.deg_sq_mul_pairing_self_add_le`: algebraic index inequality
  $\deg(H)^2 \langle D, D \rangle + \deg(D)^2 \langle H, H \rangle \le
  2\,\deg(H)\,\deg(D)\,\langle D, H \rangle$.
- `NumberField.pairing_self_nonpos_of_pairing_eq_zero`,
  `NumberField.deg_eq_zero_of_pairing_eq_zero_of_pairing_self_eq_zero`,
  `NumberField.pairing_self_mul_pairing_self_le_sq`: Faltings–Hriljac arithmetic Hodge index
  theorem (orthogonal negativity, degree-zero kernel rigidity, and reversed Cauchy–Schwarz).
- `NumberField.pairing_canonical_self_le_mul_pairing_right`,
  `NumberField.pairing_canonical_self_le_neg_mul_pairing_self`,
  `NumberField.mul_pairing_section_canonical_eq_neg_mul_self`,
  `NumberField.div_le_pairing_section_canonical`,
  `NumberField.pairing_section_self_le_neg_div`: canonical self-intersection and arithmetic
  adjunction bounds for $\deg(\omega) = 2g - 2$ and $\deg(P) = 1$.
- `NumberField.neronTateHriljacDeg`, `NumberField.neronTateHriljacPullback`,
  `NumberField.neronTateHriljacPairing`, `NumberField.isArakelovSurfacePairing_neronTateHriljac`,
  `NumberField.neronTateHriljacPairing_deg_zero_self_eq_zero_iff`,
  `NumberField.neronTateHriljacPairing_self_eq_zero_iff_of_deg_eq_zero`,
  `NumberField.isArakelovSurfacePairing_neronTateHriljac_numericalType`,
  `NumberField.neronTateHriljacHyperbolicPlus`, `NumberField.neronTateHriljacHyperbolicMinus`,
  `NumberField.exists_isArakelovSurfacePairing`,
  `NumberField.exists_not_isArakelovSurfacePairing`: canonical Néron–Tate–Hriljac surface pairing,
  its degree-zero isotropic locus, specialization to `TauCeti.NumericalType`, hyperbolic basis of
  signature $(1, 1)$, and non-vacuity / non-tautology witnesses.
-/

@[expose] public section

open Matrix

namespace NumberField

/-! ### Part 1: Fiber-Equipped Arakelov Surface Intersection Pairings -/

section PairingClass

/-- A symmetric real bilinear form `pairing` on an `ℝ`-module `E`, equipped with a generic-degree
linear functional `deg : E →ₗ[ℝ] ℝ` and an additive pullback `basePullback : ArakelovDivisor K →+ E`
of base Arakelov divisors over a number field `K`, forms an Arakelov surface intersection pairing if
pulled-back base divisors have generic degree zero and mutual intersection zero, satisfy the base
projection formula `pairing D (basePullback B) = B.degree * deg D`, and every generic-degree-zero
element `Z : E` satisfies `pairing Z Z ≤ 0`. -/
class IsArakelovSurfacePairing {K : Type*} [Field K] [NumberField K]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (pairing : outParam (LinearMap.BilinForm ℝ E))
    (deg : outParam (E →ₗ[ℝ] ℝ))
    (basePullback : ArakelovDivisor K →+ E) : Prop where
  /-- Symmetry of the Arakelov surface intersection pairing. -/
  isSymm : pairing.IsSymm
  /-- Base fiber generic-degree vanishing: `deg (π^* B) = 0`. -/
  deg_basePullback : ∀ B : ArakelovDivisor K, deg (basePullback B) = 0
  /-- Mutual isotropy of base fibers: `⟨π^* B₁, π^* B₂⟩ = 0`. -/
  pairing_basePullback_basePullback :
    ∀ B₁ B₂ : ArakelovDivisor K, pairing (basePullback B₁) (basePullback B₂) = 0
  /-- Base projection formula: `⟨D, π^* B⟩ = deg_Ar(B) * deg(D)`. -/
  pairing_basePullback :
    ∀ (D : E) (B : ArakelovDivisor K), pairing D (basePullback B) = B.degree * deg D
  /-- Negative semidefiniteness on generic-degree-zero divisors. -/
  pairing_self_nonpos_of_deg_eq_zero :
    ∀ Z : E, deg Z = 0 → pairing Z Z ≤ 0

/-- Explicit conjunction characterization of `NumberField.IsArakelovSurfacePairing`. -/
@[grind =]
theorem isArakelovSurfacePairing_iff {K : Type*} [Field K] [NumberField K]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (pairing : LinearMap.BilinForm ℝ E) (deg : E →ₗ[ℝ] ℝ)
    (basePullback : ArakelovDivisor K →+ E) :
    IsArakelovSurfacePairing pairing deg basePullback ↔
      pairing.IsSymm ∧
        (∀ B : ArakelovDivisor K, deg (basePullback B) = 0) ∧
        (∀ B₁ B₂ : ArakelovDivisor K, pairing (basePullback B₁) (basePullback B₂) = 0) ∧
        (∀ (D : E) (B : ArakelovDivisor K), pairing D (basePullback B) = B.degree * deg D) ∧
        ∀ Z : E, deg Z = 0 → pairing Z Z ≤ 0 :=
  ⟨fun h ↦ ⟨h.isSymm, h.deg_basePullback, h.pairing_basePullback_basePullback,
      h.pairing_basePullback, h.pairing_self_nonpos_of_deg_eq_zero⟩,
    fun ⟨hs, hd, hbb, hdb, hnp⟩ ↦ ⟨hs, hd, hbb, hdb, hnp⟩⟩

end PairingClass

/-! ### Part 2: Faltings–Hriljac Arithmetic Hodge Index Theorem and Adjunction Bounds -/

section HodgeIndex

variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {pairing : LinearMap.BilinForm ℝ E} {deg : E →ₗ[ℝ] ℝ}
  {basePullback : ArakelovDivisor K →+ E}
  [hP : IsArakelovSurfacePairing pairing deg basePullback]

include deg basePullback hP in
/-- Symmetry `pairing D₁ D₂ = pairing D₂ D₁` of an Arakelov surface intersection pairing. -/
theorem IsArakelovSurfacePairing.pairing_comm (D₁ D₂ : E) :
    pairing D₁ D₂ = pairing D₂ D₁ :=
  hP.isSymm.eq D₁ D₂

include pairing hP in
/-- Pulled-back base Arakelov divisors have generic degree zero: `deg (basePullback B) = 0`. -/
@[simp, grind =]
theorem IsArakelovSurfacePairing.deg_basePullback_apply (B : ArakelovDivisor K) :
    deg (basePullback B) = 0 :=
  hP.deg_basePullback B

include deg hP in
/-- Mutual intersection vanishing `pairing (basePullback B₁) (basePullback B₂) = 0` of pulled-back
base Arakelov divisors. -/
@[grind =]
theorem IsArakelovSurfacePairing.pairing_basePullback_self (B₁ B₂ : ArakelovDivisor K) :
    pairing (basePullback B₁) (basePullback B₂) = 0 :=
  hP.pairing_basePullback_basePullback B₁ B₂

include deg hP in
/-- Right base projection formula: `pairing D (basePullback B) = B.degree * deg D`. -/
@[simp, grind =]
theorem IsArakelovSurfacePairing.pairing_basePullback_right (D : E) (B : ArakelovDivisor K) :
    pairing D (basePullback B) = B.degree * deg D :=
  hP.pairing_basePullback D B

include deg hP in
/-- Left base projection formula: `pairing (basePullback B) D = B.degree * deg D`. -/
@[simp, grind =]
theorem IsArakelovSurfacePairing.pairing_basePullback_left (B : ArakelovDivisor K) (D : E) :
    pairing (basePullback B) D = B.degree * deg D := by
  rw [IsArakelovSurfacePairing.pairing_comm (deg := deg) (basePullback := basePullback),
    IsArakelovSurfacePairing.pairing_basePullback_right]

include hP in
/-- Base twist self-intersection expansion: twisting `D : E` by the pullback of a base Arakelov
divisor `B` shifts `pairing D D` by `2 * B.degree * deg D`. -/
theorem pairing_add_basePullback_self (D : E) (B : ArakelovDivisor K) :
    pairing (D + basePullback B) (D + basePullback B) =
      pairing D D + 2 * B.degree * deg D := by
  simp only [map_add, LinearMap.add_apply,
    IsArakelovSurfacePairing.pairing_basePullback_right (deg := deg),
    IsArakelovSurfacePairing.pairing_basePullback_left (deg := deg),
    IsArakelovSurfacePairing.deg_basePullback_apply (pairing := pairing), mul_zero, add_zero]
  ring

include hP in
/-- Existence of a positive self-intersection twist: every `L : E` with `deg L ≠ 0` admits a base
Arakelov divisor `B : ArakelovDivisor K` such that
`0 < pairing (L + basePullback B) (L + basePullback B)`. -/
theorem exists_pairing_add_basePullback_self_pos {L : E} (hL : deg L ≠ 0) :
    ∃ B : ArakelovDivisor K, 0 < pairing (L + basePullback B) (L + basePullback B) := by
  obtain ⟨B, hB⟩ := ArakelovDivisor.degree_surjective (K := K) ((1 - pairing L L) / (2 * deg L))
  refine ⟨B, ?_⟩
  rw [pairing_add_basePullback_self (deg := deg), hB]
  have h2 : 2 * deg L ≠ 0 := mul_ne_zero two_ne_zero hL
  have hmul : 2 * ((1 - pairing L L) / (2 * deg L)) * deg L = 1 - pairing L L := by
    calc
      2 * ((1 - pairing L L) / (2 * deg L)) * deg L =
          ((1 - pairing L L) / (2 * deg L)) * (2 * deg L) := by ring
      _ = 1 - pairing L L := div_mul_cancel₀ _ h2
  linarith

include basePullback hP in
/-- Any element `H : E` with strictly positive self-intersection `0 < pairing H H` necessarily has
nonzero generic degree `deg H ≠ 0`. -/
theorem deg_ne_zero_of_pairing_self_pos {H : E} (hH : 0 < pairing H H) :
    deg H ≠ 0 :=
  fun h0 ↦ (hP.pairing_self_nonpos_of_deg_eq_zero H h0).not_gt hH

include basePullback hP in
/-- Algebraic index inequality on an Arakelov surface: for all `D, H : E`,
`deg H ^ 2 * pairing D D + deg D ^ 2 * pairing H H ≤ 2 * deg H * deg D * pairing D H`. -/
theorem deg_sq_mul_pairing_self_add_le (D H : E) :
    deg H ^ 2 * pairing D D + deg D ^ 2 * pairing H H ≤
      2 * deg H * deg D * pairing D H := by
  have hZdeg : deg (deg H • D - deg D • H) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have hZ := hP.pairing_self_nonpos_of_deg_eq_zero _ hZdeg
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hZ
  rw [IsArakelovSurfacePairing.pairing_comm (deg := deg) (basePullback := basePullback) H D] at hZ
  linarith

include basePullback hP in
/-- Orthogonal negativity in the Faltings–Hriljac arithmetic Hodge index theorem: if
`0 < pairing H H` and `pairing D H = 0`, then `pairing D D ≤ 0`. -/
theorem pairing_self_nonpos_of_pairing_eq_zero {H D : E} (hH : 0 < pairing H H)
    (hDH : pairing D H = 0) :
    pairing D D ≤ 0 := by
  have hdegH : deg H ≠ 0 :=
    deg_ne_zero_of_pairing_self_pos (deg := deg) (basePullback := basePullback) hH
  have hsq : 0 < deg H ^ 2 := sq_pos_of_ne_zero hdegH
  have hind := deg_sq_mul_pairing_self_add_le (deg := deg) (basePullback := basePullback) D H
  have hHH_nn : 0 ≤ deg D ^ 2 * pairing H H := mul_nonneg (sq_nonneg _) hH.le
  rw [hDH, mul_zero] at hind
  exact nonpos_of_mul_nonpos_right (by linarith) hsq

include basePullback hP in
/-- Orthogonal isotropic degree vanishing in the Faltings–Hriljac arithmetic Hodge index theorem:
if `0 < pairing H H`, `pairing D H = 0`, and `pairing D D = 0`, then `deg D = 0`. -/
theorem deg_eq_zero_of_pairing_eq_zero_of_pairing_self_eq_zero {H D : E} (hH : 0 < pairing H H)
    (hDH : pairing D H = 0) (hDD : pairing D D = 0) :
    deg D = 0 := by
  have hind := deg_sq_mul_pairing_self_add_le (deg := deg) (basePullback := basePullback) D H
  rw [hDH, hDD, mul_zero, zero_add, mul_zero] at hind
  have hsq : deg D ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hind hH
  exact sq_eq_zero_iff.mp (hsq.antisymm (sq_nonneg _))

include basePullback hP in
/-- Faltings–Hriljac arithmetic Hodge index theorem (reversed Cauchy–Schwarz inequality): if
`0 < pairing H H`, then `pairing D D * pairing H H ≤ pairing D H ^ 2` for every `D : E`. -/
theorem pairing_self_mul_pairing_self_le_sq {H : E} (hH : 0 < pairing H H) (D : E) :
    pairing D D * pairing H H ≤ pairing D H ^ 2 := by
  set c : ℝ := pairing D H / pairing H H
  have horth : pairing (D - c • H) H = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hH.ne').symm
  have hnp := pairing_self_nonpos_of_pairing_eq_zero
    (deg := deg) (basePullback := basePullback) hH horth
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hnp
  rw [IsArakelovSurfacePairing.pairing_comm (deg := deg) (basePullback := basePullback) H D] at hnp
  have hmul : (pairing D D - c * pairing D H - c * (pairing D H - c * pairing H H)) *
      pairing H H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnp hH.le
  have hcalc : (pairing D D - c * pairing D H - c * (pairing D H - c * pairing H H)) *
      pairing H H = pairing D D * pairing H H - pairing D H ^ 2 := by
    have hcH : c * pairing H H = pairing D H := div_mul_cancel₀ _ hH.ne'
    calc
      (pairing D D - c * pairing D H - c * (pairing D H - c * pairing H H)) * pairing H H =
          pairing D D * pairing H H - (c * pairing H H) * pairing D H -
            (c * pairing H H) * (pairing D H - c * pairing H H) := by ring
      _ = pairing D D * pairing H H - pairing D H * pairing D H -
            pairing D H * (pairing D H - pairing D H) := by rw [hcH]
      _ = pairing D D * pairing H H - pairing D H ^ 2 := by ring
  linarith

include basePullback hP in
/-- Canonical self-intersection and adjunction inequality: for any real genus parameter `g`,
canonical class `ω : E` with `deg ω = 2 * g - 2`, and section class `P : E` with `deg P = 1`
satisfying the adjunction relation `pairing P P + pairing P ω = 0`, one has
`pairing ω ω ≤ 2 * g * (2 * g - 2) * pairing P ω`. -/
theorem pairing_canonical_self_le_mul_pairing_right {g : ℝ} {ω P : E}
    (hω : deg ω = 2 * g - 2) (hP_deg : deg P = 1) (hadj : pairing P P + pairing P ω = 0) :
    pairing ω ω ≤ 2 * g * (2 * g - 2) * pairing P ω := by
  have hind := deg_sq_mul_pairing_self_add_le (deg := deg) (basePullback := basePullback) P ω
  rw [hω, hP_deg] at hind
  have hPω : pairing P P = -pairing P ω := eq_neg_of_add_eq_zero_left hadj
  rw [hPω] at hind
  linarith [show (2 * g - 2) ^ 2 * -pairing P ω + 1 ^ 2 * pairing ω ω -
      2 * (2 * g - 2) * 1 * pairing P ω =
      pairing ω ω - 2 * g * (2 * g - 2) * pairing P ω by ring]

end HodgeIndex

section AdjunctionAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Under the arithmetic adjunction relation `pairing P P + pairing P ω = 0`, the scaled
section-canonical intersection `2 * g * (2 * g - 2) * pairing P ω` equals
`-(2 * g * (2 * g - 2)) * pairing P P`. -/
theorem mul_pairing_section_canonical_eq_neg_mul_self (pairing : LinearMap.BilinForm ℝ E)
    (g : ℝ) {ω P : E} (hadj : pairing P P + pairing P ω = 0) :
    2 * g * (2 * g - 2) * pairing P ω = -(2 * g * (2 * g - 2)) * pairing P P := by
  rw [eq_neg_of_add_eq_zero_right hadj]
  ring

end AdjunctionAlgebraic

section AdjunctionCorollaries

variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {pairing : LinearMap.BilinForm ℝ E} {deg : E →ₗ[ℝ] ℝ}
  {basePullback : ArakelovDivisor K →+ E}
  [hP : IsArakelovSurfacePairing pairing deg basePullback]

include basePullback hP in
/-- Canonical self-intersection bounded by negative section self-intersection: when
`deg ω = 2 * g - 2`, `deg P = 1`, and `pairing P P + pairing P ω = 0`, one has
`pairing ω ω ≤ -(2 * g * (2 * g - 2)) * pairing P P`. -/
theorem pairing_canonical_self_le_neg_mul_pairing_self {g : ℝ} {ω P : E}
    (hω : deg ω = 2 * g - 2) (hP_deg : deg P = 1) (hadj : pairing P P + pairing P ω = 0) :
    pairing ω ω ≤ -(2 * g * (2 * g - 2)) * pairing P P := by
  rw [← mul_pairing_section_canonical_eq_neg_mul_self pairing g hadj]
  exact pairing_canonical_self_le_mul_pairing_right
    (deg := deg) (basePullback := basePullback) hω hP_deg hadj

include basePullback hP in
/-- At the boundary `g ≤ 1` with `1 ≤ g` (i.e. `g = 1`) and `0 ≤ pairing ω ω`, any canonical class
with `deg ω = 2 * g - 2` and section class `deg P = 1` satisfying adjunction has
`pairing ω ω = 0`. -/
theorem pairing_canonical_eq_zero_of_le_one {g : ℝ} (hg_ge : 1 ≤ g) (hg_le : g ≤ 1) {ω P : E}
    (hω : deg ω = 2 * g - 2) (hP_deg : deg P = 1) (hadj : pairing P P + pairing P ω = 0)
    (hω_nonneg : 0 ≤ pairing ω ω) :
    pairing ω ω = 0 := by
  have hg1 : g = 1 := le_antisymm hg_le hg_ge
  have hle := pairing_canonical_self_le_mul_pairing_right
    (deg := deg) (basePullback := basePullback) hω hP_deg hadj
  rw [hg1] at hle
  linarith

include basePullback hP in
/-- Normalized lower bound on `pairing P ω` for genus `g > 1`: when `deg ω = 2 * g - 2`,
`deg P = 1`, and `pairing P P + pairing P ω = 0`, one has
`pairing ω ω / (2 * g * (2 * g - 2)) ≤ pairing P ω`. -/
theorem div_le_pairing_section_canonical {g : ℝ} (hg : 1 < g) {ω P : E}
    (hω : deg ω = 2 * g - 2) (hP_deg : deg P = 1) (hadj : pairing P P + pairing P ω = 0) :
    pairing ω ω / (2 * g * (2 * g - 2)) ≤ pairing P ω := by
  have hpos : 0 < 2 * g * (2 * g - 2) := mul_pos (by linarith) (by linarith)
  rw [div_le_iff₀ hpos]
  linarith [pairing_canonical_self_le_mul_pairing_right
    (deg := deg) (basePullback := basePullback) hω hP_deg hadj]

include basePullback hP in
/-- Nonnegativity of the canonical-section pairing `0 ≤ pairing P ω` when `g > 1` and
`0 ≤ pairing ω ω`. -/
theorem pairing_section_canonical_nonneg {g : ℝ} (hg : 1 < g) {ω P : E}
    (hω : deg ω = 2 * g - 2) (hP_deg : deg P = 1) (hadj : pairing P P + pairing P ω = 0)
    (hω_nonneg : 0 ≤ pairing ω ω) :
    0 ≤ pairing P ω := by
  have hpos : 0 < 2 * g * (2 * g - 2) := mul_pos (by linarith) (by linarith)
  exact (div_nonneg hω_nonneg hpos.le).trans
    (div_le_pairing_section_canonical (deg := deg) (basePullback := basePullback) hg hω hP_deg hadj)

include basePullback hP in
/-- Normalized upper bound on section self-intersection `pairing P P` for genus `g > 1`: when
`deg ω = 2 * g - 2`, `deg P = 1`, and `pairing P P + pairing P ω = 0`, one has
`pairing P P ≤ -(pairing ω ω / (2 * g * (2 * g - 2)))`. -/
theorem pairing_section_self_le_neg_div {g : ℝ} (hg : 1 < g) {ω P : E}
    (hω : deg ω = 2 * g - 2) (hP_deg : deg P = 1) (hadj : pairing P P + pairing P ω = 0) :
    pairing P P ≤ -(pairing ω ω / (2 * g * (2 * g - 2))) := by
  have hle := div_le_pairing_section_canonical
    (deg := deg) (basePullback := basePullback) hg hω hP_deg hadj
  linarith

include basePullback hP in
/-- Nonpositivity of section self-intersection `pairing P P ≤ 0` when `g > 1` and
`0 ≤ pairing ω ω`. -/
theorem pairing_section_self_nonpos {g : ℝ} (hg : 1 < g) {ω P : E}
    (hω : deg ω = 2 * g - 2) (hP_deg : deg P = 1) (hadj : pairing P P + pairing P ω = 0)
    (hω_nonneg : 0 ≤ pairing ω ω) :
    pairing P P ≤ 0 := by
  have hnn := pairing_section_canonical_nonneg
    (deg := deg) (basePullback := basePullback) hg hω hP_deg hadj hω_nonneg
  linarith

end AdjunctionCorollaries

/-! ### Part 3: Canonical Néron–Tate–Hriljac Surface Pairing and Witnesses -/

section NeronTateHriljacDeg

variable {J : Type*} [AddCommMonoid J] [Module ℝ J] {S : Type*} {C : S → Type*}

/-- Generic-degree linear functional `(r, b, x, φ) ↦ r` on the Néron–Tate–Hriljac surface divisor
space `ℝ × ℝ × J × (∀ v : S, C v → ℝ)`. -/
def neronTateHriljacDeg : (ℝ × ℝ × J × (∀ v : S, C v → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (ℝ × J × (∀ v : S, C v → ℝ))

/-- Definitional equality identifying `neronTateHriljacDeg` with the first coordinate projection
`LinearMap.fst`. -/
theorem neronTateHriljacDeg_def :
    neronTateHriljacDeg (J := J) (C := C) =
      LinearMap.fst ℝ ℝ (ℝ × J × (∀ v : S, C v → ℝ)) := rfl

/-- Evaluation of `neronTateHriljacDeg` on a tuple returns its first coordinate `Z.1`. -/
@[simp, grind =]
theorem neronTateHriljacDeg_apply (Z : ℝ × ℝ × J × (∀ v : S, C v → ℝ)) :
    neronTateHriljacDeg Z = Z.1 := rfl

end NeronTateHriljacDeg

section NeronTateHriljacPullback

variable {J : Type*} [AddCommMonoid J] {S : Type*} {C : S → Type*}

/-- Additive base-pullback homomorphism `B ↦ (0, B.degree, 0, 0)` from `ArakelovDivisor K` into
the Néron–Tate–Hriljac surface divisor space `ℝ × ℝ × J × (∀ v : S, C v → ℝ)`. -/
noncomputable def neronTateHriljacPullback (K : Type*) [Field K] [NumberField K] :
    ArakelovDivisor K →+ (ℝ × ℝ × J × (∀ v : S, C v → ℝ)) where
  toFun B := (0, B.degree, 0, 0)
  map_zero' := by simp
  map_add' B₁ B₂ := by ext <;> simp

/-- Evaluation of `neronTateHriljacPullback` on a base Arakelov divisor `B`. -/
@[simp, grind =]
theorem neronTateHriljacPullback_apply {K : Type*} [Field K] [NumberField K]
    (B : ArakelovDivisor K) :
    neronTateHriljacPullback K (J := J) (C := C) B = (0, B.degree, 0, 0) := rfl

/-- Positive-norm hyperbolic basis element `e_+ := (1, 1/2, 0, 0)` in the Néron–Tate–Hriljac
surface divisor space. -/
noncomputable def neronTateHriljacHyperbolicPlus : ℝ × ℝ × J × (∀ v : S, C v → ℝ) :=
  (1, 1 / 2, 0, 0)

/-- Definitional tuple formula for `neronTateHriljacHyperbolicPlus`. -/
theorem neronTateHriljacHyperbolicPlus_def :
    neronTateHriljacHyperbolicPlus (J := J) (C := C) = (1, 1 / 2, 0, 0) := rfl

/-- Negative-norm hyperbolic basis element `e_- := (1, -1/2, 0, 0)` in the Néron–Tate–Hriljac
surface divisor space. -/
noncomputable def neronTateHriljacHyperbolicMinus : ℝ × ℝ × J × (∀ v : S, C v → ℝ) :=
  (1, -(1 / 2), 0, 0)

/-- Definitional tuple formula for `neronTateHriljacHyperbolicMinus`. -/
theorem neronTateHriljacHyperbolicMinus_def :
    neronTateHriljacHyperbolicMinus (J := J) (C := C) = (1, -(1 / 2), 0, 0) := rfl

end NeronTateHriljacPullback

section NeronTateHriljacHyperbolicDeg

variable {J : Type*} [AddCommMonoid J] {S : Type*} {C : S → Type*}

/-- The generic-degree coordinate of `neronTateHriljacHyperbolicPlus` is `1`. -/
@[simp, grind =]
theorem neronTateHriljacHyperbolicPlus_fst :
    (neronTateHriljacHyperbolicPlus (J := J) (C := C)).1 = 1 := rfl

/-- The generic-degree coordinate of `neronTateHriljacHyperbolicMinus` is `1`. -/
@[simp, grind =]
theorem neronTateHriljacHyperbolicMinus_fst :
    (neronTateHriljacHyperbolicMinus (J := J) (C := C)).1 = 1 := rfl

end NeronTateHriljacHyperbolicDeg

section NeronTateHriljacPairing

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
variable {S : Type*} [Fintype S] {C : S → Type*} [∀ v, Fintype (C v)]

/-- Canonical Néron–Tate–Hriljac Arakelov surface intersection bilinear form on
`ℝ × ℝ × J × (∀ v : S, C v → ℝ)`, sending `((r₁, b₁, x₁, φ₁), (r₂, b₂, x₂, φ₂))` to
`r₁ * b₂ + r₂ * b₁ - 2 * [K : ℚ] * ⟪x₁, x₂⟫_ℝ + ∑ v, w v * (φ₁ v ⬝ᵥ (A v *ᵥ φ₂ v))`. -/
noncomputable def neronTateHriljacPairing (K : Type*) [Field K] [NumberField K]
    (A : ∀ v : S, Matrix (C v) (C v) ℝ) (w : S → ℝ) :
    LinearMap.BilinForm ℝ (ℝ × ℝ × J × (∀ v : S, C v → ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun Z₁ Z₂ ↦
      Z₁.1 * Z₂.2.1 + Z₂.1 * Z₁.2.1 -
        2 * (Module.finrank ℚ K : ℝ) * inner ℝ Z₁.2.2.1 Z₂.2.2.1 +
        ∑ v : S, w v * (Z₁.2.2.2 v ⬝ᵥ (A v *ᵥ Z₂.2.2.2 v)))
    (fun Z₁ Z₁' Z₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left,
        add_dotProduct, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c Z₁ Z₂ ↦ by
      have hsum : (∑ v : S, w v * ((c • Z₁.2.2.2 v) ⬝ᵥ (A v *ᵥ Z₂.2.2.2 v))) =
          c * ∑ v : S, w v * (Z₁.2.2.2 v ⬝ᵥ (A v *ᵥ Z₂.2.2.2 v)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_dotProduct, smul_eq_mul]; ring
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        inner_smul_left, starRingEnd_apply, star_trivial, hsum]
      ring)
    (fun Z₁ Z₂ Z₂' ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right,
        mulVec_add, dotProduct_add, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c Z₁ Z₂ ↦ by
      have hsum : (∑ v : S, w v * (Z₁.2.2.2 v ⬝ᵥ (A v *ᵥ (c • Z₂.2.2.2 v)))) =
          c * ∑ v : S, w v * (Z₁.2.2.2 v ⬝ᵥ (A v *ᵥ Z₂.2.2.2 v)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        inner_smul_right, hsum]
      ring)

/-- Definitional evaluation formula for `neronTateHriljacPairing` on arbitrary tuples. -/
theorem neronTateHriljacPairing_def {K : Type*} [Field K] [NumberField K]
    (A : ∀ v : S, Matrix (C v) (C v) ℝ) (w : S → ℝ)
    (Z₁ Z₂ : ℝ × ℝ × J × (∀ v : S, C v → ℝ)) :
    neronTateHriljacPairing K A w Z₁ Z₂ =
      Z₁.1 * Z₂.2.1 + Z₂.1 * Z₁.2.1 -
        2 * (Module.finrank ℚ K : ℝ) * inner ℝ Z₁.2.2.1 Z₂.2.2.1 +
        ∑ v : S, w v * (Z₁.2.2.2 v ⬝ᵥ (A v *ᵥ Z₂.2.2.2 v)) := rfl

/-- Evaluation of `neronTateHriljacPairing` on explicit 4-tuples `(r, b, x, φ)`. -/
theorem neronTateHriljacPairing_mk {K : Type*} [Field K] [NumberField K]
    (A : ∀ v : S, Matrix (C v) (C v) ℝ) (w : S → ℝ)
    (r₁ b₁ : ℝ) (x₁ : J) (φ₁ : ∀ v : S, C v → ℝ)
    (r₂ b₂ : ℝ) (x₂ : J) (φ₂ : ∀ v : S, C v → ℝ) :
    neronTateHriljacPairing K A w (r₁, b₁, x₁, φ₁) (r₂, b₂, x₂, φ₂) =
      r₁ * b₂ + r₂ * b₁ - 2 * (Module.finrank ℚ K : ℝ) * inner ℝ x₁ x₂ +
        ∑ v : S, w v * (φ₁ v ⬝ᵥ (A v *ᵥ φ₂ v)) := rfl

/-- When each `(m v, A v)` is a connected special-fiber intersection matrix and each residue weight
`w v` is strictly positive, `neronTateHriljacPairing K A w` equipped with `neronTateHriljacDeg` and
`neronTateHriljacPullback K` forms an Arakelov surface intersection pairing over `K`. -/
theorem isArakelovSurfacePairing_neronTateHriljac (K : Type*) [Field K] [NumberField K]
    (m : ∀ v : S, C v → ℝ) (A : ∀ v : S, Matrix (C v) (C v) ℝ)
    [∀ v, IsConnectedFiberMatrix (m v) (A v)] {w : S → ℝ} (hw : ∀ v, 0 < w v) :
    IsArakelovSurfacePairing (neronTateHriljacPairing K (J := J) A w)
      neronTateHriljacDeg (neronTateHriljacPullback K) where
  isSymm := ⟨fun Z₁ Z₂ ↦ by
    simp only [neronTateHriljacPairing_def, real_inner_comm]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun v _ ↦ ?_)
    have hsymm : (A v).IsSymm := (inferInstance : IsConnectedFiberMatrix (m v) (A v)).isSymm
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]⟩
  deg_basePullback _ := rfl
  pairing_basePullback_basePullback B₁ B₂ := by simp [neronTateHriljacPairing_def]
  pairing_basePullback D B := by simp [neronTateHriljacPairing_def, mul_comm]
  pairing_self_nonpos_of_deg_eq_zero Z hZ := by
    have hZ1 : Z.1 = 0 := hZ
    rw [neronTateHriljacPairing_def, hZ1]
    have hinner : 0 ≤ 2 * (Module.finrank ℚ K : ℝ) * inner ℝ Z.2.2.1 Z.2.2.1 :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) real_inner_self_nonneg
    have hsum : ∑ v : S, w v * (Z.2.2.2 v ⬝ᵥ (A v *ᵥ Z.2.2.2 v)) ≤ 0 :=
      Finset.sum_nonpos fun v _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw v).le
        (IsConnectedFiberMatrix.dotProduct_mulVec_nonpos (m := m v) (A := A v) (Z.2.2.2 v))
    linarith

/-- Exact degree-zero isotropic locus of the Néron–Tate–Hriljac pairing: for any tuple
`(0, b, x, φ)` of generic degree zero, self-intersection vanishes if and only if the Néron–Tate
component `x` vanishes and every vertical component `φ v` is a scalar multiple of the special-fiber
multiplicity vector `m v`. -/
theorem neronTateHriljacPairing_deg_zero_self_eq_zero_iff
    (K : Type*) [Field K] [NumberField K]
    (m : ∀ v : S, C v → ℝ) (A : ∀ v : S, Matrix (C v) (C v) ℝ)
    [∀ v, IsConnectedFiberMatrix (m v) (A v)] {w : S → ℝ} (hw : ∀ v, 0 < w v)
    (b : ℝ) (x : J) (φ : ∀ v : S, C v → ℝ) :
    neronTateHriljacPairing K A w (0, b, x, φ) (0, b, x, φ) = 0 ↔
      x = 0 ∧ ∀ v : S, ∃ lam : ℝ, φ v = lam • m v := by
  rw [neronTateHriljacPairing_def]
  have hfin : (0 : ℝ) < (Module.finrank ℚ K : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  constructor
  · intro h0
    have hinner_nn : 0 ≤ 2 * (Module.finrank ℚ K : ℝ) * inner ℝ x x :=
      mul_nonneg (mul_nonneg (by norm_num) hfin.le) real_inner_self_nonneg
    have hterm_np : ∀ v ∈ (Finset.univ : Finset S),
        w v * (φ v ⬝ᵥ (A v *ᵥ φ v)) ≤ 0 := fun v _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hw v).le
        (IsConnectedFiberMatrix.dotProduct_mulVec_nonpos (m := m v) (A := A v) (φ v))
    have hsum_np : ∑ v : S, w v * (φ v ⬝ᵥ (A v *ᵥ φ v)) ≤ 0 :=
      Finset.sum_nonpos hterm_np
    have hinner_zero : 2 * (Module.finrank ℚ K : ℝ) * inner ℝ x x = 0 := by
      simp only [zero_mul, add_zero, zero_sub] at h0
      linarith
    have hx : x = 0 := by
      have hxx : inner ℝ x x = 0 :=
        (mul_eq_zero.mp hinner_zero).resolve_left (mul_pos (by norm_num) hfin).ne'
      exact inner_self_eq_zero.mp hxx
    have hsum_zero : ∑ v : S, w v * (φ v ⬝ᵥ (A v *ᵥ φ v)) = 0 := by
      simp only [zero_mul, add_zero, zero_sub] at h0
      linarith
    have hneg_nn : ∀ v ∈ (Finset.univ : Finset S),
        0 ≤ -(w v * (φ v ⬝ᵥ (A v *ᵥ φ v))) := fun v hv ↦ neg_nonneg.mpr (hterm_np v hv)
    have hneg_sum : ∑ v : S, -(w v * (φ v ⬝ᵥ (A v *ᵥ φ v))) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hneg_nn).mp hneg_sum
    refine ⟨hx, fun v ↦ ?_⟩
    have hv0 : w v * (φ v ⬝ᵥ (A v *ᵥ φ v)) = 0 :=
      neg_eq_zero.mp (hall v (Finset.mem_univ v))
    have hdot0 : φ v ⬝ᵥ (A v *ᵥ φ v) = 0 :=
      (mul_eq_zero.mp hv0).resolve_left (hw v).ne'
    exact (IsConnectedFiberMatrix.dotProduct_mulVec_eq_zero_iff
      (m := m v) (A := A v) (φ v)).mp hdot0
  · rintro ⟨rfl, hφ⟩
    have hsum0 : ∑ v : S, w v * (φ v ⬝ᵥ (A v *ᵥ φ v)) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hdot0 : φ v ⬝ᵥ (A v *ᵥ φ v) = 0 :=
        (IsConnectedFiberMatrix.dotProduct_mulVec_eq_zero_iff
          (m := m v) (A := A v) (φ v)).mpr (hφ v)
      rw [hdot0, mul_zero]
    simp [hsum0]

/-- General element form of the degree-zero isotropic locus: for any `Z` with
`neronTateHriljacDeg Z = 0`, self-intersection under `neronTateHriljacPairing K A w` vanishes if and
only if `Z.2.2.1 = 0` and every `Z.2.2.2 v` is a scalar multiple of `m v`. -/
theorem neronTateHriljacPairing_self_eq_zero_iff_of_deg_eq_zero
    (K : Type*) [Field K] [NumberField K]
    (m : ∀ v : S, C v → ℝ) (A : ∀ v : S, Matrix (C v) (C v) ℝ)
    [∀ v, IsConnectedFiberMatrix (m v) (A v)] {w : S → ℝ} (hw : ∀ v, 0 < w v)
    {Z : ℝ × ℝ × J × (∀ v : S, C v → ℝ)} (hZ : neronTateHriljacDeg Z = 0) :
    neronTateHriljacPairing K A w Z Z = 0 ↔
      Z.2.2.1 = 0 ∧ ∀ v : S, ∃ lam : ℝ, Z.2.2.2 v = lam • m v := by
  rcases Z with ⟨r, b, x, φ⟩
  have hr : r = 0 := hZ
  subst hr
  exact neronTateHriljacPairing_deg_zero_self_eq_zero_iff K m A hw b x φ

/-- The positive hyperbolic basis vector `e_+ = (1, 1/2, 0, 0)` has self-intersection `1`. -/
@[simp, grind =]
theorem neronTateHriljacPairing_hyperbolicPlus_self (K : Type*) [Field K] [NumberField K]
    (A : ∀ v : S, Matrix (C v) (C v) ℝ) (w : S → ℝ) :
    neronTateHriljacPairing K (J := J) A w
        neronTateHriljacHyperbolicPlus neronTateHriljacHyperbolicPlus = 1 := by
  simp [neronTateHriljacPairing_def, neronTateHriljacHyperbolicPlus_def]
  norm_num

/-- The negative hyperbolic basis vector `e_- = (1, -1/2, 0, 0)` has self-intersection `-1`. -/
@[simp, grind =]
theorem neronTateHriljacPairing_hyperbolicMinus_self (K : Type*) [Field K] [NumberField K]
    (A : ∀ v : S, Matrix (C v) (C v) ℝ) (w : S → ℝ) :
    neronTateHriljacPairing K (J := J) A w
        neronTateHriljacHyperbolicMinus neronTateHriljacHyperbolicMinus = -1 := by
  simp [neronTateHriljacPairing_def, neronTateHriljacHyperbolicMinus_def]
  norm_num

/-- Orthogonality `⟨e_+, e_-⟩ = 0` of the hyperbolic basis vectors `e_+` and `e_-`, exhibiting a
hyperbolic plane of signature `(1, 1)` inside `ℝ × ℝ × J × (∀ v : S, C v → ℝ)`. -/
@[simp, grind =]
theorem neronTateHriljacPairing_hyperbolicPlus_hyperbolicMinus
    (K : Type*) [Field K] [NumberField K]
    (A : ∀ v : S, Matrix (C v) (C v) ℝ) (w : S → ℝ) :
    neronTateHriljacPairing K (J := J) A w
        neronTateHriljacHyperbolicPlus neronTateHriljacHyperbolicMinus = 0 := by
  simp [neronTateHriljacPairing_def, neronTateHriljacHyperbolicPlus_def,
    neronTateHriljacHyperbolicMinus_def]

end NeronTateHriljacPairing

section NumericalTypeSpecialization

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
variable {S : Type*} [Fintype S]

/-- Specialization of `isArakelovSurfacePairing_neronTateHriljac` to any finite family
`T : S → TauCeti.NumericalType` of special-fiber numerical types weighted by `w v > 0`. -/
theorem isArakelovSurfacePairing_neronTateHriljac_numericalType
    (K : Type*) [Field K] [NumberField K]
    (T : S → TauCeti.NumericalType) {w : S → ℝ} (hw : ∀ v, 0 < w v) :
    IsArakelovSurfacePairing
      (neronTateHriljacPairing K (J := J) (C := fun v ↦ (T v).Component)
        (fun v ↦ (T v).intersection.map Int.cast) w)
      neronTateHriljacDeg (neronTateHriljacPullback K) :=
  isArakelovSurfacePairing_neronTateHriljac K
    (fun v i ↦ ((T v).multiplicity i : ℝ)) (fun v ↦ (T v).intersection.map Int.cast) hw

/-- Exact degree-zero isotropic locus for the Néron–Tate–Hriljac surface pairing attached to a
finite family `T : S → TauCeti.NumericalType` of special-fiber numerical types. -/
theorem neronTateHriljacPairing_numericalType_deg_zero_self_eq_zero_iff
    (K : Type*) [Field K] [NumberField K]
    (T : S → TauCeti.NumericalType) {w : S → ℝ} (hw : ∀ v, 0 < w v)
    (b : ℝ) (x : J) (φ : ∀ v : S, (T v).Component → ℝ) :
    neronTateHriljacPairing K (C := fun v ↦ (T v).Component)
        (fun v ↦ (T v).intersection.map Int.cast) w (0, b, x, φ) (0, b, x, φ) = 0 ↔
      x = 0 ∧ ∀ v : S, ∃ lam : ℝ, φ v = lam • fun i ↦ ((T v).multiplicity i : ℝ) :=
  neronTateHriljacPairing_deg_zero_self_eq_zero_iff K
    (fun v i ↦ ((T v).multiplicity i : ℝ)) (fun v ↦ (T v).intersection.map Int.cast) hw b x φ

end NumericalTypeSpecialization

section Witnesses

/-- Non-vacuity witness for `IsArakelovSurfacePairing` over `ℚ` on the nontrivial Néron–Tate–Hriljac
carrier `ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ)` with `I₂` special fibers over `Bool`. -/
theorem exists_isArakelovSurfacePairing :
    ∃ (pairing : LinearMap.BilinForm ℝ (ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ)))
      (deg : (ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ)) →ₗ[ℝ] ℝ)
      (basePullback : ArakelovDivisor ℚ →+ (ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ))),
      IsArakelovSurfacePairing pairing deg basePullback := by
  have hconn : ∀ _ : Bool, IsConnectedFiberMatrix (![1, 1] : Fin 2 → ℝ)
      (Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]) := fun _ ↦ isConnectedFiberMatrix_twoComponent
  exact ⟨neronTateHriljacPairing ℚ (J := ℝ)
      (fun _ : Bool ↦ Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]) (fun _ ↦ 1),
    neronTateHriljacDeg, neronTateHriljacPullback ℚ,
    @isArakelovSurfacePairing_neronTateHriljac ℝ _ _ Bool _ (fun _ ↦ Fin 2) _ ℚ _ _
      (fun _ ↦ (![1, 1] : Fin 2 → ℝ))
      (fun _ ↦ Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]) hconn (fun _ ↦ 1) (fun _ ↦ one_pos)⟩

/-- Non-tautology witness for `IsArakelovSurfacePairing` over `ℚ` on the nontrivial carrier
`ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ)`: flipping the sign of the Néron–Tate inner-product term from
`-2 * [ℚ : ℚ] * ⟪x₁, x₂⟫` to `+2 * ⟪x₁, x₂⟫` preserves symmetry, base isotropy, and the base
projection formula while violating negative semidefiniteness on generic-degree-zero divisors. -/
theorem exists_not_isArakelovSurfacePairing :
    ∃ (pairing : LinearMap.BilinForm ℝ (ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ)))
      (deg : (ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ)) →ₗ[ℝ] ℝ)
      (basePullback : ArakelovDivisor ℚ →+ (ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ))),
      pairing.IsSymm ∧
        (∀ B : ArakelovDivisor ℚ, deg (basePullback B) = 0) ∧
        (∀ B₁ B₂ : ArakelovDivisor ℚ, pairing (basePullback B₁) (basePullback B₂) = 0) ∧
        (∀ (D : ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ)) (B : ArakelovDivisor ℚ),
          pairing D (basePullback B) = B.degree * deg D) ∧
        ¬ IsArakelovSurfacePairing pairing deg basePullback := by
  let badPairing : LinearMap.BilinForm ℝ (ℝ × ℝ × ℝ × (Bool → Fin 2 → ℝ)) :=
    LinearMap.mk₂ ℝ
      (fun Z₁ Z₂ ↦ Z₁.1 * Z₂.2.1 + Z₂.1 * Z₁.2.1 + 2 * (Z₁.2.2.1 * Z₂.2.2.1))
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  refine ⟨badPairing, neronTateHriljacDeg, neronTateHriljacPullback ℚ, ?_,
    fun _ ↦ rfl, ?_, ?_, ?_⟩
  · refine ⟨fun Z₁ Z₂ ↦ ?_⟩
    change Z₁.1 * Z₂.2.1 + Z₂.1 * Z₁.2.1 + 2 * (Z₁.2.2.1 * Z₂.2.2.1) =
      Z₂.1 * Z₁.2.1 + Z₁.1 * Z₂.2.1 + 2 * (Z₂.2.2.1 * Z₁.2.2.1)
    ring
  · intro B₁ B₂
    change 0 * B₂.degree + 0 * B₁.degree + 2 * ((0 : ℝ) * 0) = 0
    ring
  · intro D B
    change D.1 * B.degree + 0 * D.2.1 + 2 * (D.2.2.1 * 0) = B.degree * D.1
    ring
  · intro h
    have hnp := h.pairing_self_nonpos_of_deg_eq_zero (0, 0, 1, 0) rfl
    change (0 : ℝ) * 0 + 0 * 0 + 2 * (1 * 1) ≤ 0 at hnp
    norm_num at hnp

end Witnesses

end NumberField
