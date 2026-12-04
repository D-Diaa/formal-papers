module

public import PaperLib.AlgebraicGeometry.Arakelov.SurfaceIntersection
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Arithmetic Surface Zariski Decomposition, Surface Volume, and Negativity Lemma

On an arithmetic surface $\pi : \mathcal{X} \to \mathrm{Spec}(\mathcal{O}_K)$ equipped with an
Arakelov surface intersection pairing $\langle \cdot, \cdot \rangle_{\mathrm{Ar}}$, Moriwaki's
arithmetic Zariski decomposition splits an effective $\mathbb{R}$-metrized divisor $\overline{L}$
into a maximal arithmetically nef minorant $\overline{P}$ and an effective negative part
$\overline{N} = \overline{L} - \overline{P}$ satisfying
$\langle \overline{P}, \overline{N} \rangle_{\mathrm{Ar}} = 0$. Its self-intersection computes
the arithmetic surface volume
$\widehat{\mathrm{vol}}(\overline{L}) = \langle \overline{P}, \overline{P} \rangle_{\mathrm{Ar}}$.

This module develops:
1. The cone framework `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone` pairing a salient
   effective pointed cone and an arithmetically nef pointed cone with a real bilinear form,
   together with the effective partial order `EffLe` and monotonicity of nef self-intersections.
2. Moriwaki arithmetic Zariski decompositions (`IsArithZariskiDecomp` and finite-support
   `IsComponentZariskiDecomp`), component orthogonality, uniqueness, scaling and nef stability,
   the orthogonal self-intersection identity, and Hodge index negativity via
   `NumberField.IsArakelovSurfacePairing`.
3. The arithmetic surface volume `arakelovSurfaceVol` as the supremum of self-intersections of
   nef minorants, proving $\widehat{\mathrm{vol}}(\overline{L}) = \langle \overline{P},
   \overline{P} \rangle_{\mathrm{Ar}}$, degree-$2$ positive homogeneity, and monotonicity.
4. The Zariski–Fujita negativity lemma for strictly negative-definite off-diagonally nonnegative
   matrices (`zariskiFujita_negativity`), existence, uniqueness, and minimality of the Zariski
   complementarity decomposition (`existsUnique_zariskiComplementarity`), and the resulting finite
   negative-definite surface Zariski decomposition (`exists_finiteNegDef_zariskiDecomp`).
5. A canonical concrete witness modelling the blown-up arithmetic surface
   $\widetilde{\mathbb{P}^1_{\mathbb{Z}}}$ on $\mathbb{R}^3$ (`blowupArithSurfaceCone`), proving
   `NumberField.IsArakelovSurfacePairing`, an explicit closed-form Zariski decomposition for every
   effective class, a non-degenerate positive witness, and negative sharpness witnesses.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone`,
  `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone.EffLe`,
  `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone.nef_monotone_self`: salient effective and
  nef cone system, effective order API, and nef self-intersection monotonicity.
- `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone.IsArithZariskiDecomp`,
  `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone.IsComponentZariskiDecomp`,
  `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone.IsArithZariskiDecomp.unique`,
  `ArithSurfaceCone.IsArithZariskiDecomp.pairing_self_eq_add`,
  `ArithSurfaceCone.IsArithZariskiDecomp.pairing_neg_self_nonpos`:
  Moriwaki arithmetic Zariski decomposition, component orthogonality, uniqueness, and Hodge index
  negativity.
- `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone.arakelovSurfaceVol`,
  `ArithSurfaceCone.arakelovSurfaceVol_eq_pairing_self_of_decomp`,
  `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone.arakelovSurfaceVol_smul`,
  `PaperLib.AlgebraicGeometry.Arakelov.ArithSurfaceCone.arakelovSurfaceVol_mono`: arithmetic surface
  volume and the volume–self-intersection identity.
- `PaperLib.AlgebraicGeometry.Arakelov.zariskiFujita_negativity`,
  `PaperLib.AlgebraicGeometry.Arakelov.existsUnique_zariskiComplementarity`,
  `PaperLib.AlgebraicGeometry.Arakelov.zariskiComplementarity_minimal`,
  `PaperLib.AlgebraicGeometry.Arakelov.exists_finiteNegDef_zariskiDecomp`: Zariski–Fujita negativity
  lemma and finite negative-definite Zariski complementarity decomposition.
- `PaperLib.AlgebraicGeometry.Arakelov.blowupPairing`,
  `PaperLib.AlgebraicGeometry.Arakelov.blowupArithSurfaceCone`,
  `PaperLib.AlgebraicGeometry.Arakelov.isArakelovSurfacePairing_blowup`,
  `PaperLib.AlgebraicGeometry.Arakelov.blowup_isArithZariskiDecomp`,
  `PaperLib.AlgebraicGeometry.Arakelov.blowup_nonNef_not_trivial_decomp`,
  `PaperLib.AlgebraicGeometry.Arakelov.topCone_not_salient`: canonical blown-up arithmetic surface
  model.
-/

public section

open Matrix

namespace PaperLib.AlgebraicGeometry.Arakelov

/-! ### Part 1: Arithmetic Surface Cone System and Effective Partial Order -/

section ConeSystem

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An arithmetic surface cone system for a real bilinear intersection pairing `pairing` on `E`,
consisting of a salient pointed cone `effCone` of effective `ℝ`-metrized divisors and a pointed
cone `nefCone` of arithmetically nef divisors satisfying nonnegativity of nef–effective pairings
and nef self-intersections. -/
structure ArithSurfaceCone (pairing : LinearMap.BilinForm ℝ E) where
  /-- Pointed cone of effective `ℝ`-metrized divisors. -/
  effCone : PointedCone ℝ E
  /-- Salience (pointedness) of the effective cone:
  `x ∈ effCone` and `-x ∈ effCone` imply `x = 0`. -/
  eff_antisymm : ∀ x ∈ effCone, -x ∈ effCone → x = 0
  /-- Pointed cone of arithmetically nef `ℝ`-metrized divisors. -/
  nefCone : PointedCone ℝ E
  /-- Pairing of a nef divisor with an effective divisor is nonnegative. -/
  pairing_nef_eff_nonneg : ∀ {P N : E}, P ∈ nefCone → N ∈ effCone → 0 ≤ pairing P N
  /-- Self-intersection of a nef divisor is nonnegative. -/
  pairing_nef_self_nonneg : ∀ {P : E}, P ∈ nefCone → 0 ≤ pairing P P

variable {pairing : LinearMap.BilinForm ℝ E}

/-- Effective partial order induced by the effective cone: `S.EffLe Q L` means
`L - Q ∈ S.effCone`. -/
def ArithSurfaceCone.EffLe (S : ArithSurfaceCone pairing) (Q L : E) : Prop :=
  L - Q ∈ S.effCone

/-- Characterization of the effective partial order via membership in `S.effCone`. -/
@[simp]
theorem ArithSurfaceCone.effLe_iff (S : ArithSurfaceCone pairing) (Q L : E) :
    S.EffLe Q L ↔ L - Q ∈ S.effCone :=
  Iff.rfl

/-- Reflexivity of the effective partial order. -/
theorem ArithSurfaceCone.effLe_refl (S : ArithSurfaceCone pairing) (L : E) :
    S.EffLe L L := by
  rw [effLe_iff, sub_self]
  exact S.effCone.zero_mem

/-- Transitivity of the effective partial order. -/
theorem ArithSurfaceCone.effLe_trans {S : ArithSurfaceCone pairing} {Q₁ Q₂ Q₃ : E}
    (h₁₂ : S.EffLe Q₁ Q₂) (h₂₃ : S.EffLe Q₂ Q₃) :
    S.EffLe Q₁ Q₃ := by
  rw [effLe_iff] at h₁₂ h₂₃ ⊢
  have hsub : Q₃ - Q₁ = (Q₃ - Q₂) + (Q₂ - Q₁) := by abel
  rw [hsub]
  exact S.effCone.add_mem h₂₃ h₁₂

/-- Antisymmetry of the effective partial order, following from salience of `S.effCone`. -/
theorem ArithSurfaceCone.effLe_antisymm {S : ArithSurfaceCone pairing} {Q L : E}
    (hQL : S.EffLe Q L) (hLQ : S.EffLe L Q) :
    Q = L := by
  rw [effLe_iff] at hQL hLQ
  have hneg : -(L - Q) ∈ S.effCone := by
    have : -(L - Q) = Q - L := by abel
    rwa [this]
  exact (sub_eq_zero.mp (S.eff_antisymm (L - Q) hQL hneg)).symm

/-- `0 ≤_eff L` holds if and only if `L ∈ S.effCone`. -/
theorem ArithSurfaceCone.zero_effLe_iff (S : ArithSurfaceCone pairing) (L : E) :
    S.EffLe 0 L ↔ L ∈ S.effCone := by
  simp [effLe_iff]

/-- If `L = P + N` with `N` effective, then `P ≤_eff L`. -/
theorem ArithSurfaceCone.effLe_of_add_eq {S : ArithSurfaceCone pairing} {L P N : E}
    (hadd : L = P + N) (hN : N ∈ S.effCone) :
    S.EffLe P L := by
  rw [effLe_iff, hadd, add_sub_cancel_left]
  exact hN

/-- Compatibility of the effective partial order with right translation. -/
theorem ArithSurfaceCone.effLe_add_right {S : ArithSurfaceCone pairing} {Q L : E}
    (h : S.EffLe Q L) (D : E) :
    S.EffLe (Q + D) (L + D) := by
  rw [effLe_iff] at h ⊢
  rwa [add_sub_add_right_eq_sub]

/-- Compatibility of the effective partial order with left translation. -/
theorem ArithSurfaceCone.effLe_add_left {S : ArithSurfaceCone pairing} {Q L : E}
    (h : S.EffLe Q L) (D : E) :
    S.EffLe (D + Q) (D + L) := by
  rw [effLe_iff] at h ⊢
  rwa [add_sub_add_left_eq_sub]

/-- Compatibility of the effective partial order with addition. -/
theorem ArithSurfaceCone.effLe_add {S : ArithSurfaceCone pairing} {Q₁ L₁ Q₂ L₂ : E}
    (h₁ : S.EffLe Q₁ L₁) (h₂ : S.EffLe Q₂ L₂) :
    S.EffLe (Q₁ + Q₂) (L₁ + L₂) := by
  rw [effLe_iff] at h₁ h₂ ⊢
  have hsub : L₁ + L₂ - (Q₁ + Q₂) = (L₁ - Q₁) + (L₂ - Q₂) := by abel
  rw [hsub]
  exact S.effCone.add_mem h₁ h₂

/-- Compatibility of the effective partial order with nonnegative scalar multiplication. -/
theorem ArithSurfaceCone.effLe_smul {S : ArithSurfaceCone pairing} {Q L : E} {c : ℝ}
    (hc : 0 ≤ c) (h : S.EffLe Q L) :
    S.EffLe (c • Q) (c • L) := by
  rw [effLe_iff] at h ⊢
  rw [← smul_sub]
  exact S.effCone.smul_mem hc h

/-- Monotonicity of self-intersection on the nef cone under the effective order:
if `Q, P ∈ S.nefCone` and `Q ≤_eff P`, then `pairing Q Q ≤ pairing P P`. -/
theorem ArithSurfaceCone.nef_monotone_self {S : ArithSurfaceCone pairing}
    (hSymm : pairing.IsSymm) {Q P : E}
    (hQ : Q ∈ S.nefCone) (hP : P ∈ S.nefCone) (hQP : S.EffLe Q P) :
    pairing Q Q ≤ pairing P P := by
  have hPQ : pairing P Q = pairing Q P := hSymm.eq P Q
  have h1 : 0 ≤ pairing P (P - Q) := S.pairing_nef_eff_nonneg hP hQP
  have h2 : 0 ≤ pairing Q (P - Q) := S.pairing_nef_eff_nonneg hQ hQP
  simp only [map_sub] at h1 h2
  linarith

/-- Monotonicity of self-intersection on the nef cone for an Arakelov surface pairing. -/
theorem ArithSurfaceCone.nef_monotone_self_of_arakelov
    {K : Type*} [Field K] [NumberField K]
    {deg : E →ₗ[ℝ] ℝ} {basePullback : NumberField.ArakelovDivisor K →+ E}
    (hAr : NumberField.IsArakelovSurfacePairing pairing deg basePullback)
    {S : ArithSurfaceCone pairing} {Q P : E}
    (hQ : Q ∈ S.nefCone) (hP : P ∈ S.nefCone) (hQP : S.EffLe Q P) :
    pairing Q Q ≤ pairing P P :=
  S.nef_monotone_self hAr.isSymm hQ hP hQP

end ConeSystem

/-! ### Part 2: Moriwaki Arithmetic Zariski Decomposition -/

section ZariskiDecomp

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {pairing : LinearMap.BilinForm ℝ E}

/-- A Moriwaki arithmetic Zariski decomposition `L = P + N` relative to an arithmetic surface
cone system `S`: `P` is nef, `N` is effective, `pairing P N = 0`, and `P` is the maximum nef
minorant of `L` in the effective partial order. -/
structure ArithSurfaceCone.IsArithZariskiDecomp (S : ArithSurfaceCone pairing)
    (L P N : E) : Prop where
  /-- Additive decomposition `L = P + N`. -/
  add_eq : L = P + N
  /-- The positive part `P` is arithmetically nef. -/
  nef_pos : P ∈ S.nefCone
  /-- The negative part `N` is effective. -/
  eff_neg : N ∈ S.effCone
  /-- Orthogonality of the positive and negative parts: `pairing P N = 0`. -/
  orth : pairing P N = 0
  /-- Maximality of `P` among all nef minorants of `L`. -/
  maximal : ∀ Q ∈ S.nefCone, S.EffLe Q L → S.EffLe Q P

/-- Conjunction characterization of `ArithSurfaceCone.IsArithZariskiDecomp`. -/
theorem ArithSurfaceCone.isArithZariskiDecomp_iff (S : ArithSurfaceCone pairing) (L P N : E) :
    S.IsArithZariskiDecomp L P N ↔
      L = P + N ∧ P ∈ S.nefCone ∧ N ∈ S.effCone ∧ pairing P N = 0 ∧
        ∀ Q ∈ S.nefCone, S.EffLe Q L → S.EffLe Q P :=
  ⟨fun h ↦ ⟨h.add_eq, h.nef_pos, h.eff_neg, h.orth, h.maximal⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- In a Moriwaki arithmetic Zariski decomposition `L = P + N`, the positive part satisfies
`P ≤_eff L`. -/
theorem ArithSurfaceCone.IsArithZariskiDecomp.effLe_pos {S : ArithSurfaceCone pairing}
    {L P N : E} (hD : S.IsArithZariskiDecomp L P N) :
    S.EffLe P L :=
  S.effLe_of_add_eq hD.add_eq hD.eff_neg

/-- A Moriwaki arithmetic Zariski decomposition equipped with an explicit finite positive linear
combination representing the negative part `N = ∑ i ∈ s, c i • comp i`. -/
structure ArithSurfaceCone.IsComponentZariskiDecomp {ι : Type*}
    (S : ArithSurfaceCone pairing) (L P N : E)
    (s : Finset ι) (c : ι → ℝ) (comp : ι → E) : Prop extends
    S.IsArithZariskiDecomp L P N where
  /-- Explicit finite decomposition of the negative part. -/
  neg_eq_sum : N = ∑ i ∈ s, c i • comp i
  /-- Strictly positive coefficients on the support `s`. -/
  coeff_pos : ∀ i ∈ s, 0 < c i
  /-- Each component lies in the effective cone. -/
  comp_eff : ∀ i ∈ s, comp i ∈ S.effCone

/-- Component orthogonality: if a nef divisor `P` is orthogonal to a strictly positive finite
combination `N = ∑ i ∈ s, c i • comp i` of effective divisors, then `P` is orthogonal to every
component `comp i` for `i ∈ s`. -/
theorem ArithSurfaceCone.pairing_eq_zero_of_sum_smul {ι : Type*}
    {S : ArithSurfaceCone pairing} {P N : E} {s : Finset ι} {c : ι → ℝ} {comp : ι → E}
    (hP : P ∈ S.nefCone) (hN : N = ∑ i ∈ s, c i • comp i)
    (hc : ∀ i ∈ s, 0 < c i) (hcomp : ∀ i ∈ s, comp i ∈ S.effCone)
    (horth : pairing P N = 0) :
    ∀ i ∈ s, pairing P (comp i) = 0 := by
  have hsum : ∑ i ∈ s, c i * pairing P (comp i) = 0 := by
    rw [hN, map_sum] at horth
    simpa only [map_smul, smul_eq_mul] using horth
  have hnn : ∀ i ∈ s, 0 ≤ c i * pairing P (comp i) := fun i hi ↦
    mul_nonneg (hc i hi).le (S.pairing_nef_eff_nonneg hP (hcomp i hi))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  intro i hi
  exact (mul_eq_zero.mp (hall i hi)).resolve_left (hc i hi).ne'

/-- Component orthogonality for a finite-component arithmetic Zariski decomposition. -/
theorem ArithSurfaceCone.IsComponentZariskiDecomp.pairing_comp_eq_zero {ι : Type*}
    {S : ArithSurfaceCone pairing} {L P N : E} {s : Finset ι} {c : ι → ℝ} {comp : ι → E}
    (hD : S.IsComponentZariskiDecomp L P N s c comp) :
    ∀ i ∈ s, pairing P (comp i) = 0 :=
  S.pairing_eq_zero_of_sum_smul hD.nef_pos hD.neg_eq_sum hD.coeff_pos hD.comp_eff hD.orth

/-- Uniqueness of the Moriwaki arithmetic Zariski decomposition. -/
theorem ArithSurfaceCone.IsArithZariskiDecomp.unique {S : ArithSurfaceCone pairing}
    {L P₁ N₁ P₂ N₂ : E}
    (h₁ : S.IsArithZariskiDecomp L P₁ N₁) (h₂ : S.IsArithZariskiDecomp L P₂ N₂) :
    P₁ = P₂ ∧ N₁ = N₂ := by
  have hP : P₁ = P₂ :=
    S.effLe_antisymm (h₂.maximal P₁ h₁.nef_pos h₁.effLe_pos)
      (h₁.maximal P₂ h₂.nef_pos h₂.effLe_pos)
  have hN : N₁ = N₂ := add_left_cancel (by rw [← h₁.add_eq, h₂.add_eq, hP])
  exact ⟨hP, hN⟩

/-- Orthogonal self-intersection identity for an arithmetic Zariski decomposition:
`pairing L L = pairing P P + pairing N N`. -/
theorem ArithSurfaceCone.IsArithZariskiDecomp.pairing_self_eq_add
    {S : ArithSurfaceCone pairing} (hSymm : pairing.IsSymm)
    {L P N : E} (hD : S.IsArithZariskiDecomp L P N) :
    pairing L L = pairing P P + pairing N N := by
  rw [hD.add_eq]
  simp only [map_add, LinearMap.add_apply]
  have hNP : pairing N P = 0 := by rw [hSymm.eq N P, hD.orth]
  rw [hD.orth, hNP]
  ring

/-- Hodge index negativity of the negative part: if `0 < pairing P P` on an Arakelov surface,
then `pairing N N ≤ 0`. -/
theorem ArithSurfaceCone.IsArithZariskiDecomp.pairing_neg_self_nonpos
    {K : Type*} [Field K] [NumberField K]
    {deg : E →ₗ[ℝ] ℝ} {basePullback : NumberField.ArakelovDivisor K →+ E}
    (hAr : NumberField.IsArakelovSurfacePairing pairing deg basePullback)
    {S : ArithSurfaceCone pairing} {L P N : E}
    (hD : S.IsArithZariskiDecomp L P N) (hP_pos : 0 < pairing P P) :
    pairing N N ≤ 0 := by
  have := hAr
  have hNP : pairing N P = 0 := by rw [hAr.isSymm.eq N P, hD.orth]
  exact NumberField.pairing_self_nonpos_of_pairing_eq_zero
    (deg := deg) (basePullback := basePullback) hP_pos hNP

/-- Hodge index upper bound on self-intersection: if `0 < pairing P P` on an Arakelov surface,
then `pairing L L ≤ pairing P P`. -/
theorem ArithSurfaceCone.IsArithZariskiDecomp.pairing_self_le_pos_self
    {K : Type*} [Field K] [NumberField K]
    {deg : E →ₗ[ℝ] ℝ} {basePullback : NumberField.ArakelovDivisor K →+ E}
    (hAr : NumberField.IsArakelovSurfacePairing pairing deg basePullback)
    {S : ArithSurfaceCone pairing} {L P N : E}
    (hD : S.IsArithZariskiDecomp L P N) (hP_pos : 0 < pairing P P) :
    pairing L L ≤ pairing P P := by
  have heq := hD.pairing_self_eq_add hAr.isSymm
  have hneg := hD.pairing_neg_self_nonpos hAr hP_pos
  linarith

/-- Strict self-intersection drop when the negative part has strictly negative self-intersection. -/
theorem ArithSurfaceCone.IsArithZariskiDecomp.pairing_self_lt_pos_self
    {S : ArithSurfaceCone pairing} (hSymm : pairing.IsSymm)
    {L P N : E} (hD : S.IsArithZariskiDecomp L P N) (hN_neg : pairing N N < 0) :
    pairing L L < pairing P P := by
  linarith [hD.pairing_self_eq_add hSymm]

/-- Strict inequality `pairing L L + pairing N N < pairing P P` when `pairing N N < 0`. -/
theorem ArithSurfaceCone.IsArithZariskiDecomp.pairing_self_add_neg_lt_pos_self
    {S : ArithSurfaceCone pairing} (hSymm : pairing.IsSymm)
    {L P N : E} (hD : S.IsArithZariskiDecomp L P N) (hN_neg : pairing N N < 0) :
    pairing L L + pairing N N < pairing P P := by
  linarith [hD.pairing_self_eq_add hSymm]

/-- Rearranged self-intersection identity `pairing P P = pairing L L - pairing N N`. -/
theorem ArithSurfaceCone.IsArithZariskiDecomp.pairing_pos_self_eq_sub
    {S : ArithSurfaceCone pairing} (hSymm : pairing.IsSymm)
    {L P N : E} (hD : S.IsArithZariskiDecomp L P N) :
    pairing P P = pairing L L - pairing N N := by
  linarith [hD.pairing_self_eq_add hSymm]

/-- Any nef divisor `L ∈ S.nefCone` admits the trivial Zariski decomposition `L = L + 0`. -/
theorem ArithSurfaceCone.isArithZariskiDecomp_of_nef {S : ArithSurfaceCone pairing}
    {L : E} (hL : L ∈ S.nefCone) :
    S.IsArithZariskiDecomp L L 0 where
  add_eq := (add_zero L).symm
  nef_pos := hL
  eff_neg := S.effCone.zero_mem
  orth := map_zero (pairing L)
  maximal := fun _ _ hQL ↦ hQL

/-- Positive scaling stability of Moriwaki arithmetic Zariski decompositions. -/
theorem ArithSurfaceCone.IsArithZariskiDecomp.smul {S : ArithSurfaceCone pairing}
    {L P N : E} (hD : S.IsArithZariskiDecomp L P N) {c : ℝ} (hc : 0 ≤ c) :
    S.IsArithZariskiDecomp (c • L) (c • P) (c • N) where
  add_eq := by rw [hD.add_eq, smul_add]
  nef_pos := S.nefCone.smul_mem hc hD.nef_pos
  eff_neg := S.effCone.smul_mem hc hD.eff_neg
  orth := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hD.orth, mul_zero]
  maximal := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · intro Q _ hQL
      simpa only [zero_smul] using hQL
    · intro Q hQ hQL
      have hcinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc
      have hQL' : S.EffLe (c⁻¹ • Q) L := by
        have hsm := S.effLe_smul hcinv hQL
        rwa [inv_smul_smul₀ hc_pos.ne'] at hsm
      have hQP := S.effLe_smul hc (hD.maximal (c⁻¹ • Q) (S.nefCone.smul_mem hcinv hQ) hQL')
      rwa [smul_inv_smul₀ hc_pos.ne'] at hQP

end ZariskiDecomp

/-! ### Part 3: Arithmetic Surface Volume -/

section SurfaceVolume

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {pairing : LinearMap.BilinForm ℝ E}

/-- The arithmetic surface volume of a divisor `L` relative to `S`, defined as the supremum of
self-intersections `pairing Q Q` over all nef minorants `Q ∈ S.nefCone` with `Q ≤_eff L`. -/
noncomputable def ArithSurfaceCone.arakelovSurfaceVol
    (S : ArithSurfaceCone pairing) (L : E) : ℝ :=
  sSup { r : ℝ | ∃ Q ∈ S.nefCone, S.EffLe Q L ∧ r = pairing Q Q }

/-- Definitional equation for `ArithSurfaceCone.arakelovSurfaceVol`. -/
theorem ArithSurfaceCone.arakelovSurfaceVol_def (S : ArithSurfaceCone pairing) (L : E) :
    S.arakelovSurfaceVol L =
      sSup { r : ℝ | ∃ Q ∈ S.nefCone, S.EffLe Q L ∧ r = pairing Q Q } := by
  rfl

/-- The arithmetic surface volume is always nonnegative. -/
theorem ArithSurfaceCone.arakelovSurfaceVol_nonneg (S : ArithSurfaceCone pairing) (L : E) :
    0 ≤ S.arakelovSurfaceVol L := by
  rw [arakelovSurfaceVol_def]
  apply Real.sSup_nonneg
  rintro r ⟨Q, hQ, -, rfl⟩
  exact S.pairing_nef_self_nonneg hQ

private theorem bddAbove_nefSelfSet_of_decomp {S : ArithSurfaceCone pairing}
    (hSymm : pairing.IsSymm) {L P N : E} (hD : S.IsArithZariskiDecomp L P N) :
    BddAbove { r : ℝ | ∃ Q ∈ S.nefCone, S.EffLe Q L ∧ r = pairing Q Q } := by
  refine ⟨pairing P P, ?_⟩
  rintro r ⟨Q, hQ, hQL, rfl⟩
  exact S.nef_monotone_self hSymm hQ hD.nef_pos (hD.maximal Q hQ hQL)

/-- Volume–self-intersection identity: if `L = P + N` is a Moriwaki arithmetic Zariski
decomposition, then `S.arakelovSurfaceVol L = pairing P P`. -/
theorem ArithSurfaceCone.arakelovSurfaceVol_eq_pairing_self_of_decomp
    {S : ArithSurfaceCone pairing} (hSymm : pairing.IsSymm)
    {L P N : E} (hD : S.IsArithZariskiDecomp L P N) :
    S.arakelovSurfaceVol L = pairing P P := by
  rw [arakelovSurfaceVol_def]
  have hmem : pairing P P ∈ { r : ℝ | ∃ Q ∈ S.nefCone, S.EffLe Q L ∧ r = pairing Q Q } :=
    ⟨P, hD.nef_pos, hD.effLe_pos, rfl⟩
  apply le_antisymm
  · refine csSup_le ⟨pairing P P, hmem⟩ ?_
    rintro r ⟨Q, hQ, hQL, rfl⟩
    exact S.nef_monotone_self hSymm hQ hD.nef_pos (hD.maximal Q hQ hQL)
  · exact le_csSup (bddAbove_nefSelfSet_of_decomp hSymm hD) hmem

/-- For any nef divisor `L ∈ S.nefCone`, the arithmetic surface volume equals `pairing L L`. -/
theorem ArithSurfaceCone.arakelovSurfaceVol_eq_pairing_self_of_nef
    {S : ArithSurfaceCone pairing} (hSymm : pairing.IsSymm)
    {L : E} (hL : L ∈ S.nefCone) :
    S.arakelovSurfaceVol L = pairing L L :=
  S.arakelovSurfaceVol_eq_pairing_self_of_decomp hSymm (S.isArithZariskiDecomp_of_nef hL)

/-- Degree-2 positive homogeneity of the arithmetic surface volume on decomposable divisors. -/
theorem ArithSurfaceCone.arakelovSurfaceVol_smul
    {S : ArithSurfaceCone pairing} (hSymm : pairing.IsSymm)
    {L P N : E} (hD : S.IsArithZariskiDecomp L P N) {c : ℝ} (hc : 0 ≤ c) :
    S.arakelovSurfaceVol (c • L) = c ^ 2 * S.arakelovSurfaceVol L := by
  rw [S.arakelovSurfaceVol_eq_pairing_self_of_decomp hSymm (hD.smul hc),
    S.arakelovSurfaceVol_eq_pairing_self_of_decomp hSymm hD]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Monotonicity of the arithmetic surface volume under `EffLe` when the larger divisor has
bounded nef minorant self-intersections. -/
theorem ArithSurfaceCone.arakelovSurfaceVol_mono_of_bddAbove
    {S : ArithSurfaceCone pairing} {L₁ L₂ : E} (h : S.EffLe L₁ L₂)
    (hbdd : BddAbove { r : ℝ | ∃ Q ∈ S.nefCone, S.EffLe Q L₂ ∧ r = pairing Q Q }) :
    S.arakelovSurfaceVol L₁ ≤ S.arakelovSurfaceVol L₂ := by
  set A₁ := { r : ℝ | ∃ Q ∈ S.nefCone, S.EffLe Q L₁ ∧ r = pairing Q Q }
  set A₂ := { r : ℝ | ∃ Q ∈ S.nefCone, S.EffLe Q L₂ ∧ r = pairing Q Q }
  by_cases hne : A₁.Nonempty
  · have hsub : A₁ ⊆ A₂ := by
      rintro r ⟨Q, hQ, hQL₁, rfl⟩
      exact ⟨Q, hQ, S.effLe_trans hQL₁ h, rfl⟩
    rw [arakelovSurfaceVol_def, arakelovSurfaceVol_def]
    exact csSup_le_csSup hbdd hne hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [arakelovSurfaceVol_def]
    change sSup A₁ ≤ S.arakelovSurfaceVol L₂
    rw [hne, Real.sSup_empty]
    exact S.arakelovSurfaceVol_nonneg L₂

/-- Monotonicity of the arithmetic surface volume under `EffLe` when the larger divisor admits an
arithmetic Zariski decomposition. -/
theorem ArithSurfaceCone.arakelovSurfaceVol_mono
    {S : ArithSurfaceCone pairing} (hSymm : pairing.IsSymm)
    {L₁ L₂ P₂ N₂ : E} (h : S.EffLe L₁ L₂) (hD₂ : S.IsArithZariskiDecomp L₂ P₂ N₂) :
    S.arakelovSurfaceVol L₁ ≤ S.arakelovSurfaceVol L₂ :=
  S.arakelovSurfaceVol_mono_of_bddAbove h (bddAbove_nefSelfSet_of_decomp hSymm hD₂)

end SurfaceVolume

/-! ### Part 4: Zariski–Fujita Negativity Lemma and Complementarity Decomposition -/

section ZariskiNegativity

private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private theorem dotProduct_mulVec_comm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hSymm : M.IsSymm) (x y : Fin m → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  calc
    x ⬝ᵥ (M *ᵥ y) = (x ᵥ* M) ⬝ᵥ y := Matrix.dotProduct_mulVec x M y
    _ = (Mᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
    _ = (M *ᵥ x) ⬝ᵥ y := by rw [hSymm.eq]
    _ = y ⬝ᵥ (M *ᵥ x) := dotProduct_comm _ _

private theorem quad_expand {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hSymm : M.IsSymm) (d x v : Fin m → ℝ) (t : ℝ) :
    (-(1 / 2 : ℝ) * ((x + t • v) ⬝ᵥ (M *ᵥ (x + t • v))) + d ⬝ᵥ (x + t • v)) -
      (-(1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x)) + d ⬝ᵥ x) =
      t * (v ⬝ᵥ (d - M *ᵥ x)) - (t ^ 2 / 2) * (v ⬝ᵥ (M *ᵥ v)) := by
  have hxv : x ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ x) := dotProduct_mulVec_comm hSymm x v
  have hdv : d ⬝ᵥ v = v ⬝ᵥ d := dotProduct_comm d v
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_sub, smul_eq_mul, hxv, hdv]
  ring

private theorem posPart_negPart_split {m : ℕ} (b : Fin m → ℝ) :
    let bPos : Fin m → ℝ := fun i ↦ max (b i) 0
    let bNeg : Fin m → ℝ := fun i ↦ max (-b i) 0
    (∀ i, 0 ≤ bPos i) ∧ (∀ i, 0 ≤ bNeg i) ∧ b = bPos - bNeg ∧
      (∀ i, bPos i * bNeg i = 0) := by
  refine ⟨fun i ↦ le_max_right _ _, fun i ↦ le_max_right _ _, ?_, ?_⟩
  · ext i
    simp only [Pi.sub_apply]
    rcases le_total (b i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · intro i
    dsimp only
    rcases le_total (b i) 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]

private theorem offDiag_pos_neg_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hOffNonneg : ∀ i j : Fin m, i ≠ j → 0 ≤ M i j)
    {u v : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hdisj : ∀ i, u i * v i = 0) :
    0 ≤ u ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have : u i * (M i i * v i) = (u i * v i) * M i i := by ring
    rw [this, hdisj i, zero_mul]
  · exact mul_nonneg (hu i) (mul_nonneg (hOffNonneg i j hij) (hv j))

/-- **Zariski–Fujita Negativity Lemma**: if `M` is a strictly negative-definite real `m × m`
matrix with nonnegative off-diagonal entries, and `b : Fin m → ℝ` satisfies `(M *ᵥ b) i ≥ 0`
for all `i`, then `b i ≤ 0` for all `i`. -/
theorem zariskiFujita_negativity {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hNegDef : ∀ x : Fin m → ℝ, x ≠ 0 → x ⬝ᵥ (M *ᵥ x) < 0)
    (hOffNonneg : ∀ i j : Fin m, i ≠ j → 0 ≤ M i j)
    {b : Fin m → ℝ} (hb : ∀ i, 0 ≤ (M *ᵥ b) i) :
    ∀ i, b i ≤ 0 := by
  let bPos : Fin m → ℝ := fun i ↦ max (b i) 0
  let bNeg : Fin m → ℝ := fun i ↦ max (-b i) 0
  obtain ⟨hPos, hNeg, hsplit, hdisj⟩ := posPart_negPart_split b
  have hdot_nn : 0 ≤ bPos ⬝ᵥ (M *ᵥ b) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hPos i) (hb i)
  have hexpand : bPos ⬝ᵥ (M *ᵥ b) = bPos ⬝ᵥ (M *ᵥ bPos) - bPos ⬝ᵥ (M *ᵥ bNeg) := by
    conv_lhs => rw [hsplit]
    rw [Matrix.mulVec_sub, dotProduct_sub]
  have hcross : 0 ≤ bPos ⬝ᵥ (M *ᵥ bNeg) := offDiag_pos_neg_nonneg hOffNonneg hPos hNeg hdisj
  have hself_nn : 0 ≤ bPos ⬝ᵥ (M *ᵥ bPos) := by linarith
  have hbPos_zero : bPos = 0 := by
    by_contra hne
    exact (hNegDef bPos hne).not_ge hself_nn
  intro i
  exact le_of_max_le_left (congr_fun hbPos_zero i).le

private theorem continuous_quadForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun x : Fin m → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by
  have heq : (fun x : Fin m → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) =
      fun x ↦ ∑ i : Fin m, x i * ∑ j : Fin m, M i j * x j := by
    ext x; simp [dotProduct, Matrix.mulVec]
  rw [heq]
  refine continuous_finset_sum_real _ fun i _ ↦ (continuous_apply i).mul ?_
  exact continuous_finset_sum_real _ fun j _ ↦ continuous_const.mul (continuous_apply j)

private theorem continuous_quad {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) :
    Continuous (fun x : Fin m → ℝ ↦ -(1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x)) + d ⬝ᵥ x) := by
  have hdot : Continuous (fun x : Fin m → ℝ ↦ d ⬝ᵥ x) := by
    have heq : (fun x : Fin m → ℝ ↦ d ⬝ᵥ x) = fun x ↦ ∑ i : Fin m, d i * x i := rfl
    rw [heq]
    exact continuous_finset_sum_real _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  exact (continuous_const.mul (continuous_quadForm M)).add hdot

private theorem exists_coercivity_const {m : ℕ} (hm : m ≠ 0) {M : Matrix (Fin m) (Fin m) ℝ}
    (hNegDef : ∀ x : Fin m → ℝ, x ≠ 0 → x ⬝ᵥ (M *ᵥ x) < 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : Fin m → ℝ, μ * ‖x‖ ^ 2 ≤ -(x ⬝ᵥ (M *ᵥ x)) := by
  let S : Set (Fin m → ℝ) := Metric.sphere (0 : Fin m → ℝ) 1
  have hS_ne : S.Nonempty := ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hm⟩ (1 : ℝ), by
    simp [S, Pi.norm_single]⟩
  obtain ⟨u₀, hu₀S, hu₀min⟩ :=
    (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hS_ne
      (continuous_quadForm M).neg.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hu₀S
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  refine ⟨-(u₀ ⬝ᵥ (M *ᵥ u₀)), neg_pos.mpr (hNegDef u₀ hu₀_ne), fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Fin m → ℝ := ‖x‖⁻¹ • x
    have huS : u ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hnx_pos, inv_mul_cancel₀ hnx_pos.ne']
    have hmin : -(u₀ ⬝ᵥ (M *ᵥ u₀)) ≤ -(u ⬝ᵥ (M *ᵥ u)) := hu₀min huS
    have hscale : -(u ⬝ᵥ (M *ᵥ u)) = (‖x‖⁻¹) ^ 2 * (-(x ⬝ᵥ (M *ᵥ x))) := by
      simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [hscale] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
    have hcancel : (‖x‖⁻¹) ^ 2 * -(x ⬝ᵥ (M *ᵥ x)) * ‖x‖ ^ 2 = -(x ⬝ᵥ (M *ᵥ x)) := by
      field_simp [hnx_pos.ne']
    linarith

private theorem abs_dotProduct_le_sum_mul_norm {m : ℕ} (d x : Fin m → ℝ) :
    |d ⬝ᵥ x| ≤ (∑ i : Fin m, |d i|) * ‖x‖ := by
  calc
    |d ⬝ᵥ x| = |∑ i : Fin m, d i * x i| := rfl
    _ ≤ ∑ i : Fin m, |d i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |d i| * |x i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : Fin m, |d i| * ‖x‖ := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
    _ = (∑ i : Fin m, |d i|) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private theorem exists_orthant_minimizer {m : ℕ} (hm : m ≠ 0) {M : Matrix (Fin m) (Fin m) ℝ}
    (hNegDef : ∀ x : Fin m → ℝ, x ≠ 0 → x ⬝ᵥ (M *ᵥ x) < 0) (d : Fin m → ℝ) :
    ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧
      ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) →
        -(1 / 2 : ℝ) * (c ⬝ᵥ (M *ᵥ c)) + d ⬝ᵥ c ≤
          -(1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x)) + d ⬝ᵥ x := by
  let q : (Fin m → ℝ) → ℝ := fun x ↦ -(1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x)) + d ⬝ᵥ x
  let K : Set (Fin m → ℝ) := { x | ∀ i, 0 ≤ x i }
  obtain ⟨μ, hμ, hcoerc⟩ := exists_coercivity_const hm hNegDef
  let C : ℝ := ∑ i : Fin m, |d i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let R : ℝ := 2 * C / μ + 1
  have hR : 0 ≤ R := by positivity
  have hK_closed : IsClosed K := by
    have : K = ⋂ i : Fin m, { x : Fin m → ℝ | 0 ≤ x i } := by ext x; simp [K]
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  let B : Set (Fin m → ℝ) := Metric.closedBall (0 : Fin m → ℝ) R ∩ K
  have h0B : (0 : Fin m → ℝ) ∈ B := ⟨by simp [Metric.mem_closedBall, hR], fun _ ↦ le_refl 0⟩
  obtain ⟨c, hcB, hcmin⟩ :=
    ((isCompact_closedBall (0 : Fin m → ℝ) R).inter_right hK_closed).exists_isMinOn
      ⟨0, h0B⟩ (continuous_quad M d).continuousOn
  refine ⟨c, hcB.2, fun x hxK ↦ ?_⟩
  change q c ≤ q x
  by_cases hxR : ‖x‖ ≤ R
  · exact hcmin ⟨by simpa [Metric.mem_closedBall] using hxR, hxK⟩
  · push Not at hxR
    have hc0 : q c ≤ q 0 := hcmin h0B
    have hq0 : q 0 = 0 := by simp [q]
    have hdx : -C * ‖x‖ ≤ d ⬝ᵥ x := by linarith [(abs_le.mp (abs_dotProduct_le_sum_mul_norm d x)).1]
    have hq_lower : (μ / 2) * ‖x‖ ^ 2 - C * ‖x‖ ≤ q x := by
      have h1 := hcoerc x; simp only [q]; linarith
    have hnx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hxR
    have hlin : C < (μ / 2) * ‖x‖ := by
      have h2 := mul_lt_mul_of_pos_left (show 2 * C / μ < ‖x‖ by linarith) (half_pos hμ)
      have h3 : μ / 2 * (2 * C / μ) = C := by field_simp [hμ.ne']
      linarith
    have hqx_pos : 0 < q x := by
      have hprod : 0 < ‖x‖ * ((μ / 2) * ‖x‖ - C) := mul_pos hnx_pos (sub_pos.mpr hlin)
      have hsq : ‖x‖ * ((μ / 2) * ‖x‖ - C) = (μ / 2) * ‖x‖ ^ 2 - C * ‖x‖ := by ring
      linarith
    linarith

private theorem zariskiComplementarity_unique {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hNegDef : ∀ x : Fin m → ℝ, x ≠ 0 → x ⬝ᵥ (M *ᵥ x) < 0) (d c₁ c₂ : Fin m → ℝ)
    (h₁ : (∀ i, 0 ≤ c₁ i) ∧ (∀ i, 0 ≤ d i - (M *ᵥ c₁) i) ∧
      (∀ i, c₁ i * (d i - (M *ᵥ c₁) i) = 0))
    (h₂ : (∀ i, 0 ≤ c₂ i) ∧ (∀ i, 0 ≤ d i - (M *ᵥ c₂) i) ∧
      (∀ i, c₂ i * (d i - (M *ᵥ c₂) i) = 0)) :
    c₁ = c₂ := by
  obtain ⟨hc₁, hr₁, ho₁⟩ := h₁
  obtain ⟨hc₂, hr₂, ho₂⟩ := h₂
  let r₁ : Fin m → ℝ := d - M *ᵥ c₁
  let r₂ : Fin m → ℝ := d - M *ᵥ c₂
  have hdiff : M *ᵥ (c₁ - c₂) = r₂ - r₁ := by
    rw [Matrix.mulVec_sub]; ext i; simp only [Pi.sub_apply, r₁, r₂]; ring
  have hdot_expand : (c₁ - c₂) ⬝ᵥ (M *ᵥ (c₁ - c₂)) =
      c₁ ⬝ᵥ r₂ - c₁ ⬝ᵥ r₁ - c₂ ⬝ᵥ r₂ + c₂ ⬝ᵥ r₁ := by
    simp only [hdiff, sub_dotProduct, dotProduct_sub]; ring
  have h11 : c₁ ⬝ᵥ r₁ = 0 := Finset.sum_eq_zero fun i _ ↦ ho₁ i
  have h22 : c₂ ⬝ᵥ r₂ = 0 := Finset.sum_eq_zero fun i _ ↦ ho₂ i
  have h12 : 0 ≤ c₁ ⬝ᵥ r₂ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc₁ i) (hr₂ i)
  have h21 : 0 ≤ c₂ ⬝ᵥ r₁ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc₂ i) (hr₁ i)
  have hnn : 0 ≤ (c₁ - c₂) ⬝ᵥ (M *ᵥ (c₁ - c₂)) := by linarith
  by_contra hne
  exact (hNegDef (c₁ - c₂) (sub_ne_zero.mpr hne)).not_ge hnn

/-- **Existence and Uniqueness of the Zariski Complementarity Decomposition**: for any symmetric
strictly negative-definite matrix `M : Matrix (Fin m) (Fin m) ℝ` and any vector `d : Fin m → ℝ`,
there exists a unique `c : Fin m → ℝ` such that `0 ≤ c i`, `0 ≤ d i - (M *ᵥ c) i`, and
`c i * (d i - (M *ᵥ c) i) = 0` for all `i`. -/
theorem existsUnique_zariskiComplementarity {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hSymm : M.IsSymm)
    (hNegDef : ∀ x : Fin m → ℝ, x ≠ 0 → x ⬝ᵥ (M *ᵥ x) < 0)
    (d : Fin m → ℝ) :
    ∃! c : Fin m → ℝ,
      (∀ i, 0 ≤ c i) ∧
      (∀ i, 0 ≤ d i - (M *ᵥ c) i) ∧
      (∀ i, c i * (d i - (M *ᵥ c) i) = 0) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      fun c _ ↦ by ext i; exact Fin.elim0 i⟩
  · obtain ⟨c, hc_nn, hc_min⟩ := exists_orthant_minimizer hm hNegDef d
    have hres_nn : ∀ i, 0 ≤ d i - (M *ᵥ c) i := by
      intro i
      by_contra hlt
      push Not at hlt
      let e : Fin m → ℝ := Pi.single i (1 : ℝ)
      have he_ne : e ≠ 0 := fun h ↦ by have := congr_fun h i; simp [e] at this
      set α : ℝ := -(e ⬝ᵥ (M *ᵥ e))
      have hα : 0 < α := neg_pos.mpr (hNegDef e he_ne)
      set β : ℝ := -(d i - (M *ᵥ c) i)
      have hβ : 0 < β := neg_pos.mpr hlt
      set t : ℝ := β / α
      have ht : 0 < t := div_pos hβ hα
      have hx_nn : ∀ j, 0 ≤ (c + t • e) j := by
        intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same, mul_one]; linarith [hc_nn j]
        · simp only [Pi.single_eq_of_ne hji, mul_zero, add_zero]; exact hc_nn j
      have hle := hc_min (c + t • e) hx_nn
      have hexp := quad_expand hSymm d c e t
      have hev : e ⬝ᵥ (d - M *ᵥ c) = d i - (M *ᵥ c) i := by simp [e, dotProduct, Pi.single_apply]
      rw [hev] at hexp
      have hcalc : t * (d i - (M *ᵥ c) i) - t ^ 2 / 2 * (e ⬝ᵥ (M *ᵥ e)) = -(β ^ 2 / (2 * α)) := by
        rw [show d i - (M *ᵥ c) i = -β by simp [β], show e ⬝ᵥ (M *ᵥ e) = -α by simp [α]]
        dsimp only [t]; field_simp [hα.ne']; ring
      have hneg : -(β ^ 2 / (2 * α)) < 0 :=
        neg_lt_zero.mpr (div_pos (sq_pos_of_pos hβ) (by linarith))
      linarith
    have hcomp : ∀ i, c i * (d i - (M *ᵥ c) i) = 0 := by
      intro i
      rcases eq_or_lt_of_le (hc_nn i) with hci0 | hci_pos
      · rw [← hci0, zero_mul]
      · suffices h0 : d i - (M *ᵥ c) i = 0 by rw [h0, mul_zero]
        by_contra hne
        set β : ℝ := d i - (M *ᵥ c) i
        have hβ : 0 < β := lt_of_le_of_ne (hres_nn i) (Ne.symm hne)
        let e : Fin m → ℝ := Pi.single i (1 : ℝ)
        have he_ne : e ≠ 0 := fun h ↦ by have := congr_fun h i; simp [e] at this
        set α : ℝ := -(e ⬝ᵥ (M *ᵥ e))
        have hα : 0 < α := neg_pos.mpr (hNegDef e he_ne)
        set t : ℝ := min (c i) (β / α)
        have ht_pos : 0 < t := lt_min hci_pos (div_pos hβ hα)
        have hx_nn : ∀ j, 0 ≤ (c + t • (-e)) j := by
          intro j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, e]
          by_cases hji : j = i
          · subst hji; simp only [Pi.single_eq_same, mul_neg, mul_one]
            linarith [min_le_left (c j) (β / α)]
          · simp only [Pi.single_eq_of_ne hji, neg_zero, mul_zero, add_zero]; exact hc_nn j
        have hle := hc_min (c + t • (-e)) hx_nn
        have hexp := quad_expand hSymm d c (-e) t
        have hev : (-e) ⬝ᵥ (d - M *ᵥ c) = -β := by simp [e, β, dotProduct, Pi.single_apply]
        have hee : (-e) ⬝ᵥ (M *ᵥ (-e)) = -α := by
          simp only [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, α]
        rw [hev, hee] at hexp
        have hta : t * α ≤ β := (le_div_iff₀ hα).mp (min_le_right (c i) (β / α))
        have hquad_neg : t * (-β) - t ^ 2 / 2 * (-α) < 0 := by
          rw [show t * (-β) - t ^ 2 / 2 * (-α) = t * (t * α / 2 - β) by ring]
          exact mul_neg_of_pos_of_neg ht_pos (by linarith)
        linarith
    exact ⟨c, ⟨hc_nn, hres_nn, hcomp⟩,
      fun y hy ↦ zariskiComplementarity_unique hNegDef d y c hy ⟨hc_nn, hres_nn, hcomp⟩⟩

/-- Orthogonality consequences of the Zariski complementarity conditions:
`c ⬝ᵥ (d - M *ᵥ c) = 0` and strict positivity `0 < c i` forces `d i - (M *ᵥ c) i = 0`. -/
theorem zariskiComplementarity_dotProduct_eq_zero {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {d c : Fin m → ℝ}
    (hcomp : ∀ i, c i * (d i - (M *ᵥ c) i) = 0) :
    c ⬝ᵥ (d - M *ᵥ c) = 0 ∧ ∀ i, 0 < c i → d i - (M *ᵥ c) i = 0 := by
  refine ⟨Finset.sum_eq_zero fun i _ ↦ ?_, fun i hci ↦ ?_⟩
  · simpa only [Pi.sub_apply] using hcomp i
  · exact (mul_eq_zero.mp (hcomp i)).resolve_left hci.ne'

/-- Minimality of the Zariski complementarity solution: when `M` is off-diagonally nonnegative,
the complementarity vector `c` is entrywise minimal among all nonnegative vectors `x` satisfying
`0 ≤ d i - (M *ᵥ x) i` for all `i`. -/
theorem zariskiComplementarity_minimal {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hNegDef : ∀ x : Fin m → ℝ, x ≠ 0 → x ⬝ᵥ (M *ᵥ x) < 0)
    (hOffNonneg : ∀ i j : Fin m, i ≠ j → 0 ≤ M i j)
    {d c x : Fin m → ℝ}
    (hcomp : ∀ i, c i * (d i - (M *ᵥ c) i) = 0)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_nef : ∀ i, 0 ≤ d i - (M *ᵥ x) i) :
    ∀ i, c i ≤ x i := by
  let b : Fin m → ℝ := c - x
  let bPos : Fin m → ℝ := fun i ↦ max (b i) 0
  let bNeg : Fin m → ℝ := fun i ↦ max (-b i) 0
  obtain ⟨hPos, hNeg, hsplit, hdisj⟩ := posPart_negPart_split b
  have hdot_nn : 0 ≤ bPos ⬝ᵥ (M *ᵥ b) := by
    unfold dotProduct
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hbi : 0 < b i
    · have hci_pos : 0 < c i := by have : b i = c i - x i := rfl; linarith [hx_nn i]
      have hci_eq : (M *ᵥ c) i = d i := by
        linarith [(mul_eq_zero.mp (hcomp i)).resolve_left hci_pos.ne']
      have hMb : 0 ≤ (M *ᵥ b) i := by
        have : (M *ᵥ b) i = (M *ᵥ c) i - (M *ᵥ x) i := by simp [b, Matrix.mulVec_sub]
        linarith [hx_nef i]
      exact mul_nonneg (hPos i) hMb
    · push Not at hbi
      rw [show bPos i = 0 from max_eq_right hbi, zero_mul]
  have hexpand : bPos ⬝ᵥ (M *ᵥ b) = bPos ⬝ᵥ (M *ᵥ bPos) - bPos ⬝ᵥ (M *ᵥ bNeg) := by
    conv_lhs => rw [hsplit]
    rw [Matrix.mulVec_sub, dotProduct_sub]
  have hcross : 0 ≤ bPos ⬝ᵥ (M *ᵥ bNeg) := offDiag_pos_neg_nonneg hOffNonneg hPos hNeg hdisj
  have hself_nn : 0 ≤ bPos ⬝ᵥ (M *ᵥ bPos) := by linarith
  have hbPos_zero : bPos = 0 := by
    by_contra hne
    exact (hNegDef bPos hne).not_ge hself_nn
  intro i
  have h0 : max (c i - x i) 0 = 0 := congr_fun hbPos_zero i
  linarith [le_of_max_le_left h0.le]

/-- **Finite Negative-Definite Surface Zariski Decomposition**: given curves `comp : Fin m → E`
whose intersection matrix `M i j = pairing (comp i) (comp j)` is strictly negative definite and
off-diagonally nonnegative, every divisor `L : E` admits a coefficient vector `c ≥ 0` such that
`N = ∑ i, c i • comp i` and `P = L - N` satisfy nefness against every `comp i`, component
orthogonality, `pairing P N = 0`, `pairing L L = pairing P P + pairing N N`, strict negativity
`pairing N N < 0` whenever `N ≠ 0`, and entrywise minimality of `c`. -/
theorem exists_finiteNegDef_zariskiDecomp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {pairing : LinearMap.BilinForm ℝ E} (hSymm : pairing.IsSymm)
    {m : ℕ} (comp : Fin m → E)
    (hNegDef : ∀ x : Fin m → ℝ, x ≠ 0 →
      x ⬝ᵥ ((Matrix.of fun i j ↦ pairing (comp i) (comp j)) *ᵥ x) < 0)
    (hOffNonneg : ∀ i j : Fin m, i ≠ j → 0 ≤ pairing (comp i) (comp j))
    (L : E) :
    ∃ c : Fin m → ℝ,
      let N := ∑ i, c i • comp i
      let P := L - N
      L = P + N ∧
      (∀ i, 0 ≤ c i) ∧
      (∀ i, 0 ≤ pairing P (comp i)) ∧
      (∀ i, 0 < c i → pairing P (comp i) = 0) ∧
      pairing P N = 0 ∧
      pairing L L = pairing P P + pairing N N ∧
      (N ≠ 0 → pairing N N < 0) ∧
      ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) →
        (∀ i, 0 ≤ pairing (L - ∑ j, x j • comp j) (comp i)) →
        ∀ i, c i ≤ x i := by
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ pairing (comp i) (comp j)
  have hMsymm : M.IsSymm := by ext i j; exact hSymm.eq (comp j) (comp i)
  let d : Fin m → ℝ := fun i ↦ pairing L (comp i)
  obtain ⟨c, ⟨hc_nn, hres_nn, hcomp⟩, -⟩ := existsUnique_zariskiComplementarity hMsymm hNegDef d
  refine ⟨c, ?_⟩
  dsimp only
  set N : E := ∑ i, c i • comp i
  set P : E := L - N
  have hpair_sum : ∀ (v : Fin m → ℝ) (i : Fin m),
      pairing (∑ j, v j • comp j) (comp i) = (M *ᵥ v) i := by
    intro v i
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hSymm.eq (comp j) (comp i), mul_comm]
  have hP_comp : ∀ i, pairing P (comp i) = d i - (M *ᵥ c) i := fun i ↦ by
    simp only [P, N, map_sub, LinearMap.sub_apply, d, hpair_sum c i]
  have hadd : L = P + N := by simp [P]
  have hdot := zariskiComplementarity_dotProduct_eq_zero hcomp
  have hPN : pairing P N = 0 := by
    simp only [N, map_sum, map_smul, smul_eq_mul]
    simpa only [hP_comp, dotProduct, Pi.sub_apply] using hdot.1
  have hself : pairing L L = pairing P P + pairing N N := by
    rw [hadd]
    simp only [map_add, LinearMap.add_apply]
    have hNP : pairing N P = 0 := by rw [hSymm.eq N P, hPN]
    rw [hPN, hNP]; ring
  have hN_neg : N ≠ 0 → pairing N N < 0 := by
    intro hNne
    have hcne : c ≠ 0 := by
      intro hc0
      apply hNne
      have hc0' : ∀ i, c i = 0 := fun i ↦ congr_fun hc0 i
      simp [N, hc0']
    have hNN : pairing N N = c ⬝ᵥ (M *ᵥ c) := by
      simp only [N, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        dotProduct, Matrix.mulVec, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hSymm.eq (comp j) (comp i), mul_comm]
    rw [hNN]
    exact hNegDef c hcne
  refine ⟨hadd, hc_nn, fun i ↦ by rw [hP_comp i]; exact hres_nn i,
    fun i hci ↦ by rw [hP_comp i]; exact hdot.2 i hci, hPN, hself, hN_neg, ?_⟩
  intro x hx_nn hx_nef
  have hx_res : ∀ i, 0 ≤ d i - (M *ᵥ x) i := fun i ↦ by
    have hi := hx_nef i
    simp only [map_sub, LinearMap.sub_apply, hpair_sum x i] at hi
    exact hi
  exact zariskiComplementarity_minimal hNegDef hOffNonneg hcomp hx_nn hx_res

end ZariskiNegativity

/-! ### Part 5: Canonical Witness — Blown-Up Arithmetic Surface `ℙ¹_ℤ` Blown Up at One Point -/

section BlowupWitness

/-- Real bilinear intersection pairing on `ℝ × ℝ × ℝ` modelling the Néron–Severi / Arakelov
space of the blowup of `ℙ¹_ℤ` at a closed point, with basis `(H, F, E)` satisfying
`H² = 0`, `F² = 0`, `H · F = 1`, `E² = -1`, `H · E = F · E = 0`:
`blowupPairing (r₁, h₁, v₁) (r₂, h₂, v₂) = r₁ * h₂ + r₂ * h₁ - v₁ * v₂`. -/
def blowupPairing : LinearMap.BilinForm ℝ (ℝ × ℝ × ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ x.1 * y.2.1 + y.1 * x.2.1 - x.2.2 * y.2.2)
    (by rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ⟨a₃, b₃, c₃⟩; simp [Prod.mk_add_mk]; ring)
    (by rintro a ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩; simp [Prod.smul_mk]; ring)
    (by rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ⟨a₃, b₃, c₃⟩; simp [Prod.mk_add_mk]; ring)
    (by rintro a ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩; simp [Prod.smul_mk]; ring)

/-- Evaluation formula for `blowupPairing`. -/
@[simp]
theorem blowupPairing_apply (x y : ℝ × ℝ × ℝ) :
    blowupPairing x y = x.1 * y.2.1 + y.1 * x.2.1 - x.2.2 * y.2.2 := by
  rfl

/-- Symmetry of `blowupPairing`. -/
theorem blowupPairing_isSymm : blowupPairing.IsSymm :=
  ⟨fun x y ↦ by simp only [blowupPairing_apply]; ring⟩

/-- Generic degree functional `(r, h, v) ↦ r` on the blown-up arithmetic surface model. -/
def blowupDeg : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `blowupDeg`. -/
@[simp]
theorem blowupDeg_apply (x : ℝ × ℝ × ℝ) : blowupDeg x = x.1 := by
  rfl

/-- Pullback `B ↦ (0, deg_Ar(B), 0)` of base Arakelov divisors over `ℚ` to the blown-up model. -/
noncomputable def blowupBasePullback : NumberField.ArakelovDivisor ℚ →+ (ℝ × ℝ × ℝ) where
  toFun B := (0, B.degree, 0)
  map_zero' := by simp
  map_add' B₁ B₂ := by ext <;> simp

/-- Evaluation formula for `blowupBasePullback`. -/
@[simp]
theorem blowupBasePullback_apply (B : NumberField.ArakelovDivisor ℚ) :
    blowupBasePullback B = (0, B.degree, 0) := by
  rfl

/-- The blown-up model `(blowupPairing, blowupDeg, blowupBasePullback)` satisfies
`NumberField.IsArakelovSurfacePairing` over `ℚ`. -/
theorem isArakelovSurfacePairing_blowup :
    NumberField.IsArakelovSurfacePairing blowupPairing blowupDeg blowupBasePullback where
  isSymm := blowupPairing_isSymm
  deg_basePullback _ := rfl
  pairing_basePullback_basePullback _ _ := by simp
  pairing_basePullback D B := by
    simp only [blowupPairing_apply, blowupBasePullback_apply, blowupDeg_apply]; ring
  pairing_self_nonpos_of_deg_eq_zero Z hZ := by
    simp only [blowupDeg_apply] at hZ
    simp only [blowupPairing_apply, hZ, zero_mul, add_zero, zero_sub]
    exact neg_nonpos.mpr (mul_self_nonneg Z.2.2)

/-- Effective pointed cone `{(r, h, v) | 0 ≤ r ∧ 0 ≤ h ∧ 0 ≤ r + h + v}` of the blown-up
arithmetic surface model, generated by `(1, 0, -1)`, `(0, 1, -1)`, and `(0, 0, 1)`. -/
def blowupEffCone : PointedCone ℝ (ℝ × ℝ × ℝ) :=
  PointedCone.ofConeComb
    { x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.1 + x.2.1 + x.2.2 }
    ⟨0, by simp⟩
    (by
      rintro ⟨r₁, h₁, v₁⟩ ⟨hr₁, hh₁, hs₁⟩ ⟨r₂, h₂, v₂⟩ ⟨hr₂, hh₂, hs₂⟩ a ha b hb
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
      exact ⟨by nlinarith, by nlinarith, by
        have : a * r₁ + b * r₂ + (a * h₁ + b * h₂) + (a * v₁ + b * v₂) =
            a * (r₁ + h₁ + v₁) + b * (r₂ + h₂ + v₂) := by ring
        rw [this]; nlinarith⟩)

/-- Membership characterization for `blowupEffCone`. -/
@[simp]
theorem mem_blowupEffCone (x : ℝ × ℝ × ℝ) :
    x ∈ blowupEffCone ↔ 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.1 + x.2.1 + x.2.2 := by
  rfl

/-- Arithmetically nef pointed cone
`{(r, h, v) | 0 ≤ r ∧ 0 ≤ h ∧ v ≤ 0 ∧ 0 ≤ r + v ∧ 0 ≤ h + v}` of the blown-up model. -/
def blowupNefCone : PointedCone ℝ (ℝ × ℝ × ℝ) :=
  PointedCone.ofConeComb
    { x : ℝ × ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ x.2.2 ≤ 0 ∧ 0 ≤ x.1 + x.2.2 ∧ 0 ≤ x.2.1 + x.2.2 }
    ⟨0, by simp⟩
    (by
      rintro ⟨r₁, h₁, v₁⟩ ⟨hr₁, hh₁, hv₁, hrv₁, hhv₁⟩
        ⟨r₂, h₂, v₂⟩ ⟨hr₂, hh₂, hv₂, hrv₂, hhv₂⟩ a ha b hb
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)

/-- Membership characterization for `blowupNefCone`. -/
@[simp]
theorem mem_blowupNefCone (x : ℝ × ℝ × ℝ) :
    x ∈ blowupNefCone ↔
      0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ x.2.2 ≤ 0 ∧ 0 ≤ x.1 + x.2.2 ∧ 0 ≤ x.2.1 + x.2.2 := by
  rfl

/-- Canonical arithmetic surface cone system on the blown-up arithmetic surface model. -/
def blowupArithSurfaceCone : ArithSurfaceCone blowupPairing where
  effCone := blowupEffCone
  eff_antisymm := by
    rintro ⟨r, h, v⟩ hpos hneg
    rw [mem_blowupEffCone] at hpos hneg
    simp only [Prod.neg_mk] at hneg
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
      linarith [hpos.1, hpos.2.1, hpos.2.2, hneg.1, hneg.2.1, hneg.2.2]
  nefCone := blowupNefCone
  pairing_nef_eff_nonneg := by
    rintro ⟨r₁, h₁, v₁⟩ ⟨r₂, h₂, v₂⟩ hP hN
    rw [mem_blowupNefCone] at hP
    rw [mem_blowupEffCone] at hN
    simp only [blowupPairing_apply]
    have hid : r₁ * h₂ + r₂ * h₁ - v₁ * v₂ =
        (r₁ + v₁) * h₂ + (h₁ + v₁) * r₂ + (-v₁) * (r₂ + h₂ + v₂) := by ring
    rw [hid]
    nlinarith [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2, hN.1, hN.2.1, hN.2.2]
  pairing_nef_self_nonneg := by
    rintro ⟨r, h, v⟩ hP
    rw [mem_blowupNefCone] at hP
    simp only [blowupPairing_apply]
    have hid : r * h + r * h - v * v =
        2 * (r + v) * (h + v) + 2 * (-v) * (r + v) + 2 * (-v) * (h + v) + v * v := by ring
    rw [hid]
    nlinarith [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2]

/-- The effective cone of `blowupArithSurfaceCone` is `blowupEffCone`. -/
@[simp]
theorem blowupArithSurfaceCone_effCone :
    blowupArithSurfaceCone.effCone = blowupEffCone := by
  rfl

/-- The nef cone of `blowupArithSurfaceCone` is `blowupNefCone`. -/
@[simp]
theorem blowupArithSurfaceCone_nefCone :
    blowupArithSurfaceCone.nefCone = blowupNefCone := by
  rfl

/-- Explicit closed-form positive (nef) Zariski part for every effective divisor on the blown-up
arithmetic surface model. -/
def blowupZariskiPos (L : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (min L.1 (L.1 + L.2.1 + L.2.2),
    min L.2.1 (L.1 + L.2.1 + L.2.2),
    L.1 + L.2.1 + min L.2.2 0 - min L.1 (L.1 + L.2.1 + L.2.2) -
      min L.2.1 (L.1 + L.2.1 + L.2.2))

/-- Evaluation formula for `blowupZariskiPos`. -/
@[simp]
theorem blowupZariskiPos_apply (r h v : ℝ) :
    blowupZariskiPos (r, h, v) =
      (min r (r + h + v), min h (r + h + v),
        r + h + min v 0 - min r (r + h + v) - min h (r + h + v)) := by
  rfl

/-- Explicit closed-form negative (effective) Zariski part for every effective divisor on the
blown-up arithmetic surface model. -/
def blowupZariskiNeg (L : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  L - blowupZariskiPos L

/-- Evaluation formula for `blowupZariskiNeg`. -/
@[simp]
theorem blowupZariskiNeg_apply (L : ℝ × ℝ × ℝ) :
    blowupZariskiNeg L = L - blowupZariskiPos L := by
  rfl

private theorem blowup_effLe_mk_iff (r' h' v' r h v : ℝ) :
    blowupArithSurfaceCone.EffLe (r', h', v') (r, h, v) ↔
      0 ≤ r - r' ∧ 0 ≤ h - h' ∧ 0 ≤ (r - r') + (h - h') + (v - v') := by
  simp only [ArithSurfaceCone.effLe_iff, blowupArithSurfaceCone_effCone, mem_blowupEffCone,
    Prod.mk_sub_mk]

/-- Every effective class `L ∈ blowupArithSurfaceCone.effCone` admits the explicit Moriwaki
arithmetic Zariski decomposition `L = blowupZariskiPos L + blowupZariskiNeg L`. -/
theorem blowup_isArithZariskiDecomp {L : ℝ × ℝ × ℝ}
    (hL : L ∈ blowupArithSurfaceCone.effCone) :
    blowupArithSurfaceCone.IsArithZariskiDecomp L
      (blowupZariskiPos L) (blowupZariskiNeg L) := by
  rcases L with ⟨r, h, v⟩
  rw [blowupArithSurfaceCone_effCone, mem_blowupEffCone] at hL
  obtain ⟨hr, hh, hs⟩ := hL
  dsimp only at hr hh hs
  rcases le_total 0 v with hv_nn | hv_np
  · have hpos : blowupZariskiPos (r, h, v) = (r, h, 0) := by
      simp only [blowupZariskiPos_apply, min_eq_left (by linarith : r ≤ r + h + v),
        min_eq_left (by linarith : h ≤ r + h + v), min_eq_right hv_nn, Prod.mk.injEq]
      exact ⟨trivial, trivial, by ring⟩
    have hneg : blowupZariskiNeg (r, h, v) = (0, 0, v) := by
      rw [blowupZariskiNeg_apply, hpos]; simp only [Prod.mk_sub_mk]; ext <;> dsimp only <;> ring
    rw [hpos, hneg]
    refine ⟨by simp only [Prod.mk_add_mk]; ext <;> dsimp only <;> ring,
      ⟨hr, hh, le_refl 0, by linarith, by linarith⟩,
      ⟨le_refl 0, le_refl 0, by linarith⟩,
      by simp only [blowupPairing_apply]; ring, ?_⟩
    rintro ⟨r', h', v'⟩ hQ hQL
    rw [blowupArithSurfaceCone_nefCone, mem_blowupNefCone] at hQ
    rw [blowup_effLe_mk_iff] at hQL ⊢
    exact ⟨hQL.1, hQL.2.1, by linarith [hQ.2.2.1, hQL.1, hQL.2.1]⟩
  · rcases le_total 0 (h + v) with hhv_nn | hhv_np <;>
      rcases le_total 0 (r + v) with hrv_nn | hrv_np
    · have hpos : blowupZariskiPos (r, h, v) = (r, h, v) := by
        simp only [blowupZariskiPos_apply, min_eq_left (by linarith : r ≤ r + h + v),
          min_eq_left (by linarith : h ≤ r + h + v), min_eq_left hv_np, Prod.mk.injEq]
        exact ⟨trivial, trivial, by ring⟩
      rw [blowupZariskiNeg_apply, hpos, sub_self]
      exact blowupArithSurfaceCone.isArithZariskiDecomp_of_nef ⟨hr, hh, hv_np, hrv_nn, hhv_nn⟩
    · have hpos : blowupZariskiPos (r, h, v) = (r, r + h + v, -r) := by
        simp only [blowupZariskiPos_apply, min_eq_left (by linarith : r ≤ r + h + v),
          min_eq_right (by linarith : r + h + v ≤ h), min_eq_left hv_np, Prod.mk.injEq]
        exact ⟨trivial, trivial, by ring⟩
      have hneg : blowupZariskiNeg (r, h, v) = (0, -(r + v), r + v) := by
        rw [blowupZariskiNeg_apply, hpos]; simp only [Prod.mk_sub_mk]; ext <;> dsimp only <;> ring
      rw [hpos, hneg]
      refine ⟨by simp only [Prod.mk_add_mk]; ext <;> dsimp only <;> ring,
        ⟨hr, hs, by linarith, by linarith, by linarith⟩,
        ⟨le_refl 0, by linarith, by linarith⟩,
        by simp only [blowupPairing_apply]; ring, ?_⟩
      rintro ⟨r', h', v'⟩ hQ hQL
      rw [blowupArithSurfaceCone_nefCone, mem_blowupNefCone] at hQ
      rw [blowup_effLe_mk_iff] at hQL ⊢
      exact ⟨hQL.1, by linarith [hQL.2.2, hQ.2.2.2.1], by linarith [hQL.2.2]⟩
    · have hpos : blowupZariskiPos (r, h, v) = (r + h + v, h, -h) := by
        simp only [blowupZariskiPos_apply, min_eq_right (by linarith : r + h + v ≤ r),
          min_eq_left (by linarith : h ≤ r + h + v), min_eq_left hv_np, Prod.mk.injEq]
        exact ⟨trivial, trivial, by ring⟩
      have hneg : blowupZariskiNeg (r, h, v) = (-(h + v), 0, h + v) := by
        rw [blowupZariskiNeg_apply, hpos]; simp only [Prod.mk_sub_mk]; ext <;> dsimp only <;> ring
      rw [hpos, hneg]
      refine ⟨by simp only [Prod.mk_add_mk]; ext <;> dsimp only <;> ring,
        ⟨hs, hh, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, le_refl 0, by linarith⟩,
        by simp only [blowupPairing_apply]; ring, ?_⟩
      rintro ⟨r', h', v'⟩ hQ hQL
      rw [blowupArithSurfaceCone_nefCone, mem_blowupNefCone] at hQ
      rw [blowup_effLe_mk_iff] at hQL ⊢
      exact ⟨by linarith [hQL.2.2, hQ.2.2.2.2], hQL.2.1, by linarith [hQL.2.2]⟩
    · have hpos : blowupZariskiPos (r, h, v) = (r + h + v, r + h + v, -(r + h + v)) := by
        simp only [blowupZariskiPos_apply, min_eq_right (by linarith : r + h + v ≤ r),
          min_eq_right (by linarith : r + h + v ≤ h), min_eq_left hv_np, Prod.mk.injEq]
        exact ⟨trivial, trivial, by ring⟩
      have hneg : blowupZariskiNeg (r, h, v) = (-(h + v), -(r + v), r + h + 2 * v) := by
        rw [blowupZariskiNeg_apply, hpos]; simp only [Prod.mk_sub_mk]; ext <;> dsimp only <;> ring
      rw [hpos, hneg]
      refine ⟨by simp only [Prod.mk_add_mk]; ext <;> dsimp only <;> ring,
        ⟨hs, hs, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩,
        by simp only [blowupPairing_apply]; ring, ?_⟩
      rintro ⟨r', h', v'⟩ hQ hQL
      rw [blowupArithSurfaceCone_nefCone, mem_blowupNefCone] at hQ
      rw [blowup_effLe_mk_iff] at hQL ⊢
      exact ⟨by linarith [hQL.2.2, hQ.2.2.2.2], by linarith [hQL.2.2, hQ.2.2.2.1],
        by linarith [hQL.2.2]⟩

/-- Non-degenerate positive witness on the blown-up arithmetic surface model:
for `L = (2, 2, 1)`, the Zariski decomposition has `P = (2, 2, 0)` and `N = (0, 0, 1) ≠ 0`,
with `⟨P, N⟩ = 0`, `⟨P, P⟩ = 8`, `⟨N, N⟩ = -1 < 0`, and
`⟨L, L⟩ = 7 < 8 = arakelovSurfaceVol L`. -/
private theorem blowup_positive_witness :
    let L : ℝ × ℝ × ℝ := (2, 2, 1)
    L ∈ blowupArithSurfaceCone.effCone ∧
    blowupZariskiPos L = (2, 2, 0) ∧
    blowupZariskiNeg L = (0, 0, 1) ∧
    blowupZariskiNeg L ≠ 0 ∧
    blowupArithSurfaceCone.IsArithZariskiDecomp L (2, 2, 0) (0, 0, 1) ∧
    blowupPairing (2, 2, 0) (0, 0, 1) = 0 ∧
    blowupPairing (2, 2, 0) (2, 2, 0) = 8 ∧
    blowupPairing (0, 0, 1) (0, 0, 1) = -1 ∧
    blowupPairing L L = 7 ∧
    blowupArithSurfaceCone.arakelovSurfaceVol L = 8 ∧
    blowupPairing L L < blowupArithSurfaceCone.arakelovSurfaceVol L := by
  dsimp only
  have hLeff : ((2 : ℝ), (2 : ℝ), (1 : ℝ)) ∈ blowupArithSurfaceCone.effCone := by
    simp only [blowupArithSurfaceCone_effCone, mem_blowupEffCone]; norm_num
  have hpos : blowupZariskiPos (2, 2, 1) = (2, 2, 0) := by
    simp only [blowupZariskiPos_apply]; ext <;> dsimp only <;> norm_num
  have hneg : blowupZariskiNeg (2, 2, 1) = (0, 0, 1) := by
    rw [blowupZariskiNeg_apply, hpos]; simp only [Prod.mk_sub_mk]; ext <;> dsimp only <;> norm_num
  have hD : blowupArithSurfaceCone.IsArithZariskiDecomp (2, 2, 1) (2, 2, 0) (0, 0, 1) := by
    simpa only [hpos, hneg] using blowup_isArithZariskiDecomp hLeff
  have hvol : blowupArithSurfaceCone.arakelovSurfaceVol (2, 2, 1) = 8 := by
    rw [blowupArithSurfaceCone.arakelovSurfaceVol_eq_pairing_self_of_decomp
      blowupPairing_isSymm hD]
    simp only [blowupPairing_apply]; norm_num
  refine ⟨hLeff, hpos, hneg, ?_, hD, ?_, ?_, ?_, ?_, hvol, ?_⟩
  · rw [hneg]; intro h0; have := congr_arg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) h0; norm_num at this
  · simp only [blowupPairing_apply]; norm_num
  · simp only [blowupPairing_apply]; norm_num
  · simp only [blowupPairing_apply]; norm_num
  · simp only [blowupPairing_apply]; norm_num
  · rw [hvol]; simp only [blowupPairing_apply]; norm_num

/-- Negative sharpness witness: the effective non-nef class `L = (2, 2, 1)` does not belong to
`blowupArithSurfaceCone.nefCone` and fails to have the trivial Zariski decomposition `L = L + 0`. -/
theorem blowup_nonNef_not_trivial_decomp :
    ((2 : ℝ), (2 : ℝ), (1 : ℝ)) ∉ blowupArithSurfaceCone.nefCone ∧
    ¬ blowupArithSurfaceCone.IsArithZariskiDecomp (2, 2, 1) (2, 2, 1) 0 := by
  have hnotnef : ((2 : ℝ), (2 : ℝ), (1 : ℝ)) ∉ blowupArithSurfaceCone.nefCone := by
    simp only [blowupArithSurfaceCone_nefCone, mem_blowupNefCone]; norm_num
  exact ⟨hnotnef, fun hD ↦ hnotnef hD.nef_pos⟩

/-- Negative sharpness witness for cone salience: the full-space cone `⊤` on `ℝ × ℝ × ℝ` fails
the salience condition `eff_antisymm`. -/
theorem topCone_not_salient :
    ¬ ∀ x ∈ (⊤ : PointedCone ℝ (ℝ × ℝ × ℝ)),
        -x ∈ (⊤ : PointedCone ℝ (ℝ × ℝ × ℝ)) → x = 0 := by
  intro h
  have h0 : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 := h (1, 0, 0) trivial trivial
  have := congr_arg Prod.fst h0
  norm_num at this

end BlowupWitness

end PaperLib.AlgebraicGeometry.Arakelov
