/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenAnalyticBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenConstantTerm
public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Genus-2 Klingen Eisenstein Series and Godement--Klingen Convergence

Builds the analytic genus-2 Klingen Eisenstein series $E_k(Z; f)$ on the Siegel upper half-space
$\mathbb{H}_2$ over $P_{2,1}(\mathbb{Z}) \backslash \mathrm{Sp}_4(\mathbb{Z})$, proves exact
left-$P_{2,1}(\mathbb{Z})$-invariance of the Klingen summand, establishes Klingen's exact
symplectic ratio identity and Petersson majorant bound, proves uniform coercivity on unbounded
Siegel vertical strips $\mathcal{V}_2(\varepsilon)$, establishes 4D lattice-point zeta
convergence for $k > 4$, proves absolute and uniform convergence on every vertical strip together
with full $\mathrm{Sp}_4(\mathbb{Z})$ weight-$k$ modularity for every even weight $k > 4$,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `IsSL2WeightInvariant`, `HasPeterssonBound`: weight-$k$ $\mathrm{SL}_2(\mathbb{Z})$-invariance
  and Petersson norm boundedness on $\mathbb{H}$.
* `klingenSummand`, `klingenCosetSummand`, `klingenEisensteinSeries`: Klingen Eisenstein summand
  and infinite series $E_k(Z; f)$ over `KlingenCoset`.
* `klingenScaledQuadForm`, `siegelVerticalStrip`, `stripCoercivityConst`,
  `klingenStripMajorant`: scaled quadratic form $\det(Y) Q_Z(c, d)$, unbounded vertical strip
  $\mathcal{V}_2(\varepsilon)$, and uniform Godement--Klingen majorant.

## Main results

* `isSL2WeightInvariant_of_cuspForm`, `exists_peterssonBound_of_cuspForm`: bridge from Mathlib's
  `CuspForm 𝒮ℒ k`.
* `klingenSummand_left_invariant`: strict left-$P_{2,1}(\mathbb{Z})$-invariance of the summand.
* `klingenScaledQuadForm_eq_im_ratio`, `norm_klingenSummand_le_majorant`,
  `klingenScaledQuadForm_ge_on_strip`, `exists_mem_siegelVerticalStrip`: exact Klingen majorant
  identity and uniform vertical-strip coercivity.
* `summable_int4_norm_rpow_neg`, `summable_klingenStripMajorant`,
  `norm_klingenCosetSummand_le_stripMajorant`, `tendstoUniformlyOn_klingenEisensteinSeries`,
  `summable_klingenCosetSummand`, `klingenEisensteinSeries_modular`: 4D lattice convergence,
  uniform strip convergence, and full $\mathrm{Sp}_4(\mathbb{Z})$ modularity.

## References

* H. Klingen, *Über Eisensteinsche Reihen zur Siegelschen Modulgruppe*, Math. Ann. **168** (1967),
  157--170.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Mathematics **1968**, Springer, Berlin, 2009.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics **93**, American Mathematical Society, Providence, RI, 1997.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften
  **254**, Springer, Berlin, 1983.
-/

public section

noncomputable section

open Complex Filter Matrix UpperHalfPlane
open Matrix.SpecialLinearGroup (mapGL)
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenAnalyticBase
open scoped BigOperators ComplexConjugate MatrixGroups ModularForm Topology

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenAnalyticSeries

/-! ### 1. Klingen Summand Invariance, Exact Majorant Identity, and Vertical Strips -/

section KlingenMajorantAndStrip

/-- Weight-$k$ $\mathrm{SL}_2(\mathbb{Z})$-transformation law for a function $f : \mathbb{H} \to
\mathbb{C}$: $f(g \cdot z) = (c z + d)^k f(z)$. -/
@[expose]
def IsSL2WeightInvariant (k : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ (g : SL(2, ℤ)) (z : ℍ), f (g • z) = (UpperHalfPlane.denom (mapGL ℝ g) z) ^ k * f z

/-- Bounded Petersson norm predicate $\sup_{z \in \mathbb{H}} (\mathrm{Im} z)^{k/2} |f(z)|
\le M$. -/
@[expose]
def HasPeterssonBound (k : ℕ) (f : ℍ → ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ z : ℍ, (z.im : ℝ) ^ ((k : ℝ) / 2) * ‖f z‖ ≤ M

/-- Every level-1 elliptic cusp form $f \in S_k(\mathrm{SL}_2(\mathbb{Z}))$ satisfies
`IsSL2WeightInvariant k f`. -/
theorem isSL2WeightInvariant_of_cuspForm {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) :
    IsSL2WeightInvariant k f := by
  intro g z
  have hslash : ((f : ℍ → ℂ) ∣[(k : ℤ)] g) z = f z := by
    have hg : (mapGL ℝ g) ∈ 𝒮ℒ := ⟨g, rfl⟩
    have h := SlashInvariantFormClass.slash_action_eq f (mapGL ℝ g) hg
    exact congrFun h z
  rw [ModularForm.SL_slash_apply] at hslash
  have hgl :
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g) =
        mapGL ℝ g := by
    ext i j
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
  rw [hgl] at hslash
  have hden : UpperHalfPlane.denom (mapGL ℝ g) z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (mapGL ℝ g) z
  have hpow : UpperHalfPlane.denom (mapGL ℝ g) z ^ (-(k : ℤ)) *
      UpperHalfPlane.denom (mapGL ℝ g) z ^ k = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hden)]
  calc
    f (g • z) = (f (g • z) * UpperHalfPlane.denom (mapGL ℝ g) z ^ (-(k : ℤ))) *
        UpperHalfPlane.denom (mapGL ℝ g) z ^ k := by rw [mul_assoc, hpow, mul_one]
    _ = f z * UpperHalfPlane.denom (mapGL ℝ g) z ^ k := by rw [hslash]
    _ = UpperHalfPlane.denom (mapGL ℝ g) z ^ k * f z := mul_comm _ _

/-- Every level-1 elliptic cusp form $f \in S_k(\mathrm{SL}_2(\mathbb{Z}))$ admits a finite
Petersson bound `HasPeterssonBound k f M`. -/
theorem exists_peterssonBound_of_cuspForm {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) :
    ∃ M : ℝ, HasPeterssonBound k f M := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound f
  refine ⟨max C 0, le_max_right C 0, fun z ↦ ?_⟩
  have hpos : 0 < (z.im : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos z.im_pos _
  have hz := hC z
  have hle : ‖f z‖ ≤ max C 0 / (z.im : ℝ) ^ ((k : ℝ) / 2) := by
    refine hz.trans ?_
    exact div_le_div_of_nonneg_right (le_max_left C 0) hpos.le
  rw [mul_comm]
  exact (le_div_iff₀ hpos).mp hle

/-- Raw Klingen Eisenstein summand $\det(C_\gamma Z + D_\gamma)^{-k} f((\gamma \cdot Z)_{11})$. -/
@[expose]
def klingenSummand (k : ℕ) (f : ℍ → ℂ) (γ : Sp4 ℤ) (Z : SiegelUpperHalf2) : ℂ :=
  (automorphyDet (sp4IntToReal γ) Z) ^ (-(k : ℤ)) * f (firstEntry (sp4Act (sp4IntToReal γ) Z))

/-- Semantic expansion of `klingenSummand`. -/
theorem klingenSummand_eq (k : ℕ) (f : ℍ → ℂ) (γ : Sp4 ℤ) (Z : SiegelUpperHalf2) :
    klingenSummand k f γ Z =
      (automorphyDet (sp4IntToReal γ) Z) ^ (-(k : ℤ)) *
        f (firstEntry (sp4Act (sp4IntToReal γ) Z)) :=
  rfl

/-- Exact left-$P_{2,1}(\mathbb{Z})$-invariance of `klingenSummand` for even weight $k$ and
weight-$k$ $\mathrm{SL}_2(\mathbb{Z})$-invariant $f$. -/
theorem klingenSummand_left_invariant {k : ℕ} (hk : Even k) {f : ℍ → ℂ}
    (hf : IsSL2WeightInvariant k f) (p : klingenParabolic ℤ) (γ : Sp4 ℤ) (Z : SiegelUpperHalf2) :
    klingenSummand k f (p.1 * γ) Z = klingenSummand k f γ Z := by
  unfold klingenSummand
  rw [map_mul, automorphyDet_mul, sp4Act_mul]
  let pR : klingenParabolic ℝ := ⟨sp4IntToReal p.1, sp4Map_mem_klingenParabolic _ p.2⟩
  obtain ⟨hdet, hfirst, _⟩ := klingenParabolic_det_and_firstEntry pR (sp4Act (sp4IntToReal γ) Z)
  let guZ := klingenLeviProj ℤ p
  have hgu_sl : (klingenLeviProj ℝ pR).1 =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) guZ.1 := by
    ext i j
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    have hL := congrFun (congrFun (klingenLeviProj_fst_matrix ℝ pR) i) j
    have hR := congrFun (congrFun (klingenLeviProj_fst_matrix ℤ p) i) j
    change (klingenLeviProj ℝ pR).1.1 i j = ((klingenLeviProj ℤ p).1.1 i j : ℝ)
    rw [hL, hR]
    fin_cases i <;> fin_cases j <;>
      simp [pR, sp4IntToReal_eq, sp4A_sp4Map, sp4B_sp4Map, sp4C_sp4Map, sp4D_sp4Map]
  have hgu_u : ((klingenLeviProj ℝ pR).2 : ℝ) = ((guZ.2 : ℤ) : ℝ) := by
    rw [klingenLeviProj_snd_coe, klingenLeviProj_snd_coe]
    simp [pR, sp4IntToReal_eq, sp4D_sp4Map]
  have hmapGL : mapGL ℝ (klingenLeviProj ℝ pR).1 = mapGL ℝ guZ.1 := by
    rw [hgu_sl]
    ext i j
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
  have hact : (klingenLeviProj ℝ pR).1 • firstEntry (sp4Act (sp4IntToReal γ) Z) =
      guZ.1 • firstEntry (sp4Act (sp4IntToReal γ) Z) := by
    change UpperHalfPlane.smulAux (mapGL ℝ (klingenLeviProj ℝ pR).1) _ =
      UpperHalfPlane.smulAux (mapGL ℝ guZ.1) _
    rw [hmapGL]
  have hu_pow : (((guZ.2 : ℤ) : ℂ)) ^ (-(k : ℤ)) = 1 := by
    rcases Int.isUnit_iff.mp guZ.2.isUnit with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]; simp only [Int.cast_neg, Int.cast_one, _root_.zpow_neg, zpow_natCast]
      rw [hk.neg_one_pow, inv_one]
  set z' : ℍ := firstEntry (sp4Act (sp4IntToReal γ) Z)
  have hden_ne : UpperHalfPlane.denom (mapGL ℝ guZ.1) z' ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (mapGL ℝ guZ.1) z'
  rw [hdet, hfirst, hact, hmapGL, hgu_u, Complex.ofReal_intCast, mul_zpow, mul_zpow,
    hf guZ.1 z', hu_pow, one_mul]
  have hcancel :
      UpperHalfPlane.denom (mapGL ℝ guZ.1) z' ^ (-(k : ℤ)) *
        UpperHalfPlane.denom (mapGL ℝ guZ.1) z' ^ k = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hden_ne)]
  calc
    UpperHalfPlane.denom (mapGL ℝ guZ.1) z' ^ (-(k : ℤ)) *
        automorphyDet (sp4IntToReal γ) Z ^ (-(k : ℤ)) *
        (UpperHalfPlane.denom (mapGL ℝ guZ.1) z' ^ k * f z')
        = (UpperHalfPlane.denom (mapGL ℝ guZ.1) z' ^ (-(k : ℤ)) *
          UpperHalfPlane.denom (mapGL ℝ guZ.1) z' ^ k) *
          (automorphyDet (sp4IntToReal γ) Z ^ (-(k : ℤ)) * f z') := by ring
    _ = automorphyDet (sp4IntToReal γ) Z ^ (-(k : ℤ)) * f z' := by rw [hcancel, one_mul]

/-- Well-defined Klingen Eisenstein summand on the right-coset space
$P_{2,1}(\mathbb{Z}) \backslash \mathrm{Sp}_4(\mathbb{Z})$. -/
@[expose]
def klingenCosetSummand (k : ℕ) (f : ℍ → ℂ) (hk : Even k) (hf : IsSL2WeightInvariant k f) :
    KlingenCoset → SiegelUpperHalf2 → ℂ :=
  Quotient.lift (fun γ Z ↦ klingenSummand k f γ Z) fun γ₁ γ₂ h ↦ funext fun Z ↦ by
    have hγ₂ : γ₂ = (γ₂ * γ₁⁻¹) * γ₁ := by simp [mul_assoc]
    conv_rhs => rw [hγ₂]
    exact (klingenSummand_left_invariant hk hf ⟨γ₂ * γ₁⁻¹, h⟩ γ₁ Z).symm

/-- Evaluation of `klingenCosetSummand` on a coset representative. -/
@[simp]
theorem klingenCosetSummand_mk (k : ℕ) (f : ℍ → ℂ) (hk : Even k) (hf : IsSL2WeightInvariant k f)
    (γ : Sp4 ℤ) (Z : SiegelUpperHalf2) :
    klingenCosetSummand k f hk hf (Quotient.mk klingenCosetSetoid γ) Z =
      klingenSummand k f γ Z :=
  rfl

/-- Analytic genus-2 Klingen Eisenstein series
$E_k(Z; f) = \sum_{\gamma \in P_{2,1}(\mathbb{Z}) \backslash \mathrm{Sp}_4(\mathbb{Z})}
\det(C_\gamma Z + D_\gamma)^{-k} f((\gamma \cdot Z)_{11})$. -/
@[expose]
def klingenEisensteinSeries (k : ℕ) (f : ℍ → ℂ) (hk : Even k) (hf : IsSL2WeightInvariant k f)
    (Z : SiegelUpperHalf2) : ℂ :=
  ∑' c : KlingenCoset, klingenCosetSummand k f hk hf c Z

/-- Semantic `tsum` expansion of `klingenEisensteinSeries`. -/
theorem klingenEisensteinSeries_eq (k : ℕ) (f : ℍ → ℂ) (hk : Even k)
    (hf : IsSL2WeightInvariant k f) (Z : SiegelUpperHalf2) :
    klingenEisensteinSeries k f hk hf Z =
      ∑' c : KlingenCoset, klingenCosetSummand k f hk hf c Z :=
  rfl

/-- Scaled positive-definite Klingen quadratic form on $\mathbb{R}^4$:
$\det(Y) \cdot Q_Z(c, d) = (c X + d) \mathrm{adj}(Y) (c X + d)^\mathsf{T} +
\det(Y) \cdot (c Y c^\mathsf{T})$, with $Z = X + i Y \in \mathbb{H}_2$. -/
@[expose]
def klingenScaledQuadForm (Z : SiegelUpperHalf2) (v : Fin 4 → ℝ) : ℝ :=
  let c : Fin 2 → ℝ := ![v 0, v 1]
  let d : Fin 2 → ℝ := ![v 2, v 3]
  let X := matRe Z.1
  let Y := matIm Z.1
  let u : Fin 2 → ℝ := X.vecMul c + d
  u ⬝ᵥ Y.adjugate.mulVec u + Y.det * (c ⬝ᵥ Y.mulVec c)

/-- Semantic expansion of `klingenScaledQuadForm`. -/
theorem klingenScaledQuadForm_eq (Z : SiegelUpperHalf2) (v : Fin 4 → ℝ) :
    klingenScaledQuadForm Z v =
      ((matRe Z.1).vecMul ![v 0, v 1] + ![v 2, v 3]) ⬝ᵥ
          (matIm Z.1).adjugate.mulVec ((matRe Z.1).vecMul ![v 0, v 1] + ![v 2, v 3]) +
        (matIm Z.1).det * (![v 0, v 1] ⬝ᵥ (matIm Z.1).mulVec ![v 0, v 1]) :=
  rfl

/-- Sign invariance `klingenScaledQuadForm Z (-v) = klingenScaledQuadForm Z v`. -/
theorem klingenScaledQuadForm_neg (Z : SiegelUpperHalf2) (v : Fin 4 → ℝ) :
    klingenScaledQuadForm Z (-v) = klingenScaledQuadForm Z v := by
  unfold klingenScaledQuadForm
  have hc : ![-v 0, -v 1] = -(![v 0, v 1] : Fin 2 → ℝ) := by ext i; fin_cases i <;> rfl
  have hd : ![-v 2, -v 3] = -(![v 2, v 3] : Fin 2 → ℝ) := by ext i; fin_cases i <;> rfl
  simp only [Pi.neg_apply, hc, hd, Matrix.neg_vecMul, ← neg_add, Matrix.mulVec_neg,
    dotProduct_neg, neg_dotProduct, neg_neg]

private lemma map_ofRealHom_det' (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (X.map Complex.ofRealHom).det = (X.det : ℂ) := by
  simpa [Complex.ofRealHom_eq_coe] using (Complex.ofRealHom.map_det X).symm

private lemma map_ofRealHom_adjugate' (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (X.map Complex.ofRealHom).adjugate = X.adjugate.map Complex.ofRealHom :=
  (Complex.ofRealHom.map_adjugate X).symm

/-- **Exact Symplectic Ratio Identity** (Klingen 1967, Lemma 1):
for every $\gamma \in \mathrm{Sp}_4(\mathbb{R})$ and $Z \in \mathbb{H}_2$,
$$\det(\mathrm{Im} Z) \cdot \frac{\mathrm{Im}((\gamma \cdot Z)_{11})}
{\det(\mathrm{Im}(\gamma \cdot Z))} = \mathrm{klingenScaledQuadForm}\ Z\
(\mathrm{sp4BottomRow}\ \gamma).$$ -/
theorem klingenScaledQuadForm_eq_im_ratio (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    (matIm Z.1).det * ((firstEntry (sp4Act γ Z)).im / (matIm (sp4Act γ Z).1).det) =
      klingenScaledQuadForm Z (sp4BottomRow γ) := by
  set Y := matIm Z.1
  set X := matRe Z.1
  set W := matIm (sp4Act γ Z).1
  set M := automorphyFactor γ Z
  have hY_det : 0 < Y.det := det_matIm_pos Z
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (automorphyDet_ne_zero γ Z)
  have hMH_unit : IsUnit Mᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hM_unit.map (starRingEnd ℂ)
  have hY_unit : IsUnit (Y.map Complex.ofRealHom).det := by
    rw [map_ofRealHom_det']
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hY_det))
  have hinv_eq : (W.map Complex.ofRealHom)⁻¹ = M * (Y.map Complex.ofRealHom)⁻¹ * Mᴴ := by
    have hid := sp4Act_im_eq γ Z
    have hmul : (W.map Complex.ofRealHom) * (M * (Y.map Complex.ofRealHom)⁻¹ * Mᴴ) = 1 := by
      calc
        (W.map Complex.ofRealHom) * (M * (Y.map Complex.ofRealHom)⁻¹ * Mᴴ)
            = (Mᴴ)⁻¹ * (Mᴴ * (W.map Complex.ofRealHom) * M) *
                (Y.map Complex.ofRealHom)⁻¹ * Mᴴ := by
              simp only [← Matrix.mul_assoc]
              rw [Matrix.nonsing_inv_mul _ hMH_unit, Matrix.one_mul]
        _ = (Mᴴ)⁻¹ * ((Y.map Complex.ofRealHom) * (Y.map Complex.ofRealHom)⁻¹) * Mᴴ := by
              rw [hid]; noncomm_ring
        _ = 1 := by
              rw [Matrix.mul_nonsing_inv _ hY_unit, Matrix.mul_one,
                Matrix.nonsing_inv_mul _ hMH_unit]
    exact Matrix.inv_eq_right_inv hmul
  have hadj_eq : (Y.det : ℂ) • (W.map Complex.ofRealHom)⁻¹ =
      M * (Y.adjugate.map Complex.ofRealHom) * Mᴴ := by
    have hYadj : (Y.det : ℂ) • (Y.map Complex.ofRealHom)⁻¹ =
        Y.adjugate.map Complex.ofRealHom := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', map_ofRealHom_det', map_ofRealHom_adjugate',
        smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hY_det)), one_smul]
    rw [hinv_eq, ← smul_mul_assoc, ← mul_smul_comm, hYadj]
  have h11 := congrFun (congrFun hadj_eq 1) 1
  have hlhs : ((Y.det : ℂ) • (W.map Complex.ofRealHom)⁻¹) 1 1 =
      ((Y.det * ((firstEntry (sp4Act γ Z)).im / W.det) : ℝ) : ℂ) := by
    rw [Matrix.smul_apply, Matrix.inv_def, Ring.inverse_eq_inv', map_ofRealHom_det',
      map_ofRealHom_adjugate', Matrix.smul_apply, Matrix.map_apply, Matrix.adjugate_fin_two]
    simp only [smul_eq_mul, Complex.ofRealHom_eq_coe, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, W, matIm_apply]
    have him00 : (firstEntry (sp4Act γ Z)).im = ((sp4Act γ Z).1 0 0).im := by
      rw [← UpperHalfPlane.coe_im, firstEntry_coe]
    rw [him00]
    push_cast; ring
  have hYsym : Y 1 0 = Y 0 1 := by
    simpa only [Y, matIm_apply, Matrix.transpose_apply] using
      congrArg Complex.im (congrFun (congrFun Z.2.1 0) 1)
  have hXsym : X 1 0 = X 0 1 := by
    simpa only [X, matRe_apply, Matrix.transpose_apply] using
      congrArg Complex.re (congrFun (congrFun Z.2.1 0) 1)
  have hrow1 : ∀ j : Fin 2, M 1 j =
      ((X.vecMul ![sp4C γ 1 0, sp4C γ 1 1] + ![sp4D γ 1 0, sp4D γ 1 1]) j : ℂ) +
        Complex.I * ((Y.vecMul ![sp4C γ 1 0, sp4C γ 1 1]) j : ℂ) := by
    intro j
    fin_cases j <;>
      (apply Complex.ext <;>
        simp [M, automorphyFactor_eq, X, Y, matRe_apply, matIm_apply, Matrix.mul_apply,
          Matrix.vecMul, dotProduct, Fin.sum_univ_two, Complex.ofRealHom_eq_coe])
  have hrhs_re : (M * (Y.adjugate.map Complex.ofRealHom) * Mᴴ) 1 1 =
      (klingenScaledQuadForm Z (sp4BottomRow γ) : ℂ) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hrow1]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      klingenScaledQuadForm, sp4BottomRow_eq, dotProduct, Matrix.mulVec, Matrix.vecMul,
      Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, X, Y, hYsym, hXsym]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hlhs, hrhs_re] at h11
  exact Complex.ofReal_injective h11

/-- **Exact Klingen Majorant Bound**: for any $f : \mathbb{H} \to \mathbb{C}$ with Petersson bound
$M$, every $\gamma \in \mathrm{Sp}_4(\mathbb{Z})$, and every $Z \in \mathbb{H}_2$:
1. $|\det(C_\gamma Z + D_\gamma)|^{-k} |f((\gamma \cdot Z)_{11})| \le
   M (\det \mathrm{Im} Z)^{-k/2} (\det \mathrm{Im}(\gamma \cdot Z) /
   \mathrm{Im}((\gamma \cdot Z)_{11}))^{k/2}$,
2. $|\det(C_\gamma Z + D_\gamma)|^{-k} |f((\gamma \cdot Z)_{11})| \le
   M \cdot (\mathrm{klingenScaledQuadForm}\ Z\ (\mathrm{sp4BottomRow}\ \gamma))^{-k/2}$. -/
theorem norm_klingenSummand_le_majorant {k : ℕ} {f : ℍ → ℂ} {M : ℝ}
    (hM : HasPeterssonBound k f M) (γ : Sp4 ℤ) (Z : SiegelUpperHalf2) :
    ‖klingenSummand k f γ Z‖ ≤
        M * (matIm Z.1).det ^ (-(k : ℝ) / 2) *
          ((matIm (sp4Act (sp4IntToReal γ) Z).1).det /
            (firstEntry (sp4Act (sp4IntToReal γ) Z)).im) ^ ((k : ℝ) / 2) ∧
      ‖klingenSummand k f γ Z‖ ≤
        M * (klingenScaledQuadForm Z (fun i ↦ (sp4BottomRow (R := ℤ) γ i : ℝ))) ^
          (-(k : ℝ) / 2) := by
  set γR : Sp4 ℝ := sp4IntToReal γ
  set Z' : SiegelUpperHalf2 := sp4Act γR Z
  set y' : ℝ := (firstEntry Z').im
  have hy'_pos : 0 < y' := (firstEntry Z').im_pos
  have hY_pos : 0 < (matIm Z.1).det := det_matIm_pos Z
  have hW_pos : 0 < (matIm Z'.1).det := det_matIm_pos Z'
  have hdet_pos : 0 < ‖automorphyDet γR Z‖ := norm_pos_iff.mpr (automorphyDet_ne_zero γR Z)
  have hf_bd : ‖f (firstEntry Z')‖ ≤ M * y' ^ (-(k : ℝ) / 2) := by
    have h1 := hM.2 (firstEntry Z')
    have hpow_pos : 0 < y' ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hy'_pos _
    rw [neg_div, Real.rpow_neg hy'_pos.le, ← div_eq_mul_inv, le_div_iff₀ hpow_pos, mul_comm]
    exact h1
  have hdet_rpow : ‖automorphyDet γR Z ^ (-(k : ℤ))‖ =
      (matIm Z.1).det ^ (-(k : ℝ) / 2) * (matIm Z'.1).det ^ ((k : ℝ) / 2) := by
    have hnorm_sq : ‖automorphyDet γR Z‖ ^ 2 = (matIm Z.1).det / (matIm Z'.1).det := by
      have h := det_im_sp4Act γR Z
      rw [eq_div_iff (ne_of_gt (sq_pos_of_pos hdet_pos))] at h
      rw [eq_div_iff (ne_of_gt hW_pos), mul_comm]; exact h
    have h1 : ‖automorphyDet γR Z ^ (-(k : ℤ))‖ = (‖automorphyDet γR Z‖ ^ 2) ^ (-(k : ℝ) / 2) := by
      rw [norm_zpow, _root_.zpow_neg, zpow_natCast, ← Real.rpow_natCast ‖automorphyDet γR Z‖ 2,
        ← Real.rpow_mul hdet_pos.le,
        show ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by push_cast; ring,
        Real.rpow_neg hdet_pos.le, Real.rpow_natCast]
    rw [h1, hnorm_sq, Real.div_rpow hY_pos.le hW_pos.le, neg_div,
      Real.rpow_neg hW_pos.le, div_inv_eq_mul, ← neg_div]
  have hfirst : ‖klingenSummand k f γ Z‖ ≤
      M * (matIm Z.1).det ^ (-(k : ℝ) / 2) *
        ((matIm Z'.1).det / y') ^ ((k : ℝ) / 2) := by
    unfold klingenSummand
    rw [norm_mul, hdet_rpow]
    calc
      (matIm Z.1).det ^ (-(k : ℝ) / 2) * (matIm Z'.1).det ^ ((k : ℝ) / 2) * ‖f (firstEntry Z')‖
          ≤ (matIm Z.1).det ^ (-(k : ℝ) / 2) * (matIm Z'.1).det ^ ((k : ℝ) / 2) *
              (M * y' ^ (-(k : ℝ) / 2)) := by
            gcongr
      _ = M * (matIm Z.1).det ^ (-(k : ℝ) / 2) *
            ((matIm Z'.1).det ^ ((k : ℝ) / 2) / y' ^ ((k : ℝ) / 2)) := by
            rw [neg_div, Real.rpow_neg hy'_pos.le]; ring
      _ = M * (matIm Z.1).det ^ (-(k : ℝ) / 2) * ((matIm Z'.1).det / y') ^ ((k : ℝ) / 2) := by
            rw [Real.div_rpow hW_pos.le hy'_pos.le]
  have hrow : sp4BottomRow γR = fun i ↦ (sp4BottomRow (R := ℤ) γ i : ℝ) := by
    ext i; fin_cases i <;> simp [γR, sp4BottomRow_eq, sp4IntToReal_eq, sp4C_sp4Map, sp4D_sp4Map]
  have hQ_eq : (matIm Z.1).det * (y' / (matIm Z'.1).det) =
      klingenScaledQuadForm Z (fun i ↦ (sp4BottomRow (R := ℤ) γ i : ℝ)) := by
    rw [← hrow]; exact klingenScaledQuadForm_eq_im_ratio γR Z
  have hdiv_nn : 0 ≤ y' / (matIm Z'.1).det := div_nonneg hy'_pos.le hW_pos.le
  have hQ_rpow : (matIm Z.1).det ^ (-(k : ℝ) / 2) * ((matIm Z'.1).det / y') ^ ((k : ℝ) / 2) =
      (klingenScaledQuadForm Z (fun i ↦ (sp4BottomRow (R := ℤ) γ i : ℝ))) ^ (-(k : ℝ) / 2) := by
    rw [← hQ_eq, Real.mul_rpow hY_pos.le hdiv_nn, neg_div,
      Real.rpow_neg hdiv_nn, ← Real.inv_rpow hdiv_nn, inv_div, ← neg_div]
  refine ⟨hfirst, ?_⟩
  rw [mul_assoc, hQ_rpow] at hfirst
  exact hfirst

/-- Unbounded genus-2 Siegel vertical strip
$\mathcal{V}_2(\varepsilon) = \{Z = X + i Y \in \mathbb{H}_2 \mid Y \ge \varepsilon I_2,\;
\|X\|_\infty \le \varepsilon^{-1}\}$. -/
@[expose]
def siegelVerticalStrip (ε : ℝ) : Set SiegelUpperHalf2 :=
  { Z | (∀ v : Fin 2 → ℝ, ε * (v 0 ^ 2 + v 1 ^ 2) ≤ v ⬝ᵥ (matIm Z.1).mulVec v) ∧
        (∀ i j : Fin 2, |matRe Z.1 i j| ≤ ε⁻¹) }

/-- Explicit positive coercivity constant on the vertical strip $\mathcal{V}_2(\varepsilon)$. -/
@[expose]
def stripCoercivityConst (ε : ℝ) : ℝ :=
  min (min 1 (ε ^ 4 / 8) * ε / 2) (ε ^ 3 / 2)

/-- Strict positivity of `stripCoercivityConst ε` for `0 < ε`. -/
theorem stripCoercivityConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < stripCoercivityConst ε := by
  unfold stripCoercivityConst
  have h1 : 0 < min 1 (ε ^ 4 / 8) := lt_min one_pos (by positivity)
  exact lt_min (div_pos (mul_pos h1 hε) two_pos) (by positivity)

/-- **Uniform Vertical-Strip Coercivity**: for every $\varepsilon > 0$, every
$Z \in \mathcal{V}_2(\varepsilon)$, and every $v \in \mathbb{R}^4$,
$$c(\varepsilon) (v_0^2 + v_1^2 + v_2^2 + v_3^2) \le \mathrm{klingenScaledQuadForm}\ Z\ v.$$ -/
theorem klingenScaledQuadForm_ge_on_strip {ε : ℝ} (hε : 0 < ε) {Z : SiegelUpperHalf2}
    (hZ : Z ∈ siegelVerticalStrip ε) (v : Fin 4 → ℝ) :
    stripCoercivityConst ε * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤
      klingenScaledQuadForm Z v := by
  set X := matRe Z.1
  set Y := matIm Z.1
  set c : Fin 2 → ℝ := ![v 0, v 1]
  set d : Fin 2 → ℝ := ![v 2, v 3]
  set u : Fin 2 → ℝ := X.vecMul c + d
  have hYsym : Y 1 0 = Y 0 1 := by
    simpa only [Y, matIm_apply, Matrix.transpose_apply] using
      congrArg Complex.im (congrFun (congrFun Z.2.1 0) 1)
  have hadj_ge : ε * (u 0 ^ 2 + u 1 ^ 2) ≤ u ⬝ᵥ Y.adjugate.mulVec u := by
    have hrot := hZ.1 ![-u 1, u 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrot
    have hlhs : (-u 1) ^ 2 + u 0 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by ring
    have hrhs : (![-u 1, u 0] : Fin 2 → ℝ) ⬝ᵥ Y.mulVec ![-u 1, u 0] =
        u ⬝ᵥ Y.adjugate.mulVec u := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.adjugate_fin_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hYsym]
      ring
    linarith [hlhs, hrhs]
  have hYdet_ge : ε ^ 2 ≤ Y.det := by
    have hy0 : ε ≤ Y 0 0 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hZ.1 ![1, 0]
    have hy1 : ε ≤ Y 1 1 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hZ.1 ![0, 1]
    have hdisc : Y 0 1 ^ 2 ≤ (Y 0 0 - ε) * (Y 1 1 - ε) := by
      by_cases h0 : Y 0 0 - ε = 0
      · have h0eq : Y 0 0 = ε := by linarith
        have hlin : ∀ t : ℝ, 0 ≤ 2 * t * Y 0 1 + (Y 1 1 - ε) := fun t ↦ by
          have h0_raw : ε * ((![t, 1] : Fin 2 → ℝ) 0 ^ 2 + (![t, 1] : Fin 2 → ℝ) 1 ^ 2) ≤
              (![t, 1] : Fin 2 → ℝ) ⬝ᵥ Y.mulVec ![t, 1] := hZ.1 ![t, 1]
          have h : ε * (t ^ 2 + 1) ≤ t * (ε * t + Y 0 1) + (Y 0 1 * t + Y 1 1) := by
            simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hYsym, h0eq] using h0_raw
          linarith
        have hy01 : Y 0 1 = 0 := by
          by_contra hne
          have hbad := hlin (-(Y 1 1 - ε + 1) / (2 * Y 0 1))
          have hcalc : 2 * (-(Y 1 1 - ε + 1) / (2 * Y 0 1)) * Y 0 1 + (Y 1 1 - ε) = -1 := by
            field_simp [hne]; ring
          linarith
        rw [hy01, h0]; norm_num
      · have hpos : 0 < Y 0 0 - ε := lt_of_le_of_ne (by linarith) (Ne.symm h0)
        have h0_raw : ε * ((![-Y 0 1, Y 0 0 - ε] : Fin 2 → ℝ) 0 ^ 2 +
              (![-Y 0 1, Y 0 0 - ε] : Fin 2 → ℝ) 1 ^ 2) ≤
            (![-Y 0 1, Y 0 0 - ε] : Fin 2 → ℝ) ⬝ᵥ Y.mulVec ![-Y 0 1, Y 0 0 - ε] :=
          hZ.1 ![-Y 0 1, Y 0 0 - ε]
        have h : ε * ((-Y 0 1) ^ 2 + (Y 0 0 - ε) ^ 2) ≤
            (-Y 0 1 * (Y 0 0 * -Y 0 1 + Y 0 1 * (Y 0 0 - ε)) +
              (Y 0 0 - ε) * (Y 0 1 * -Y 0 1 + Y 1 1 * (Y 0 0 - ε))) := by
          simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hYsym] using h0_raw
        have hfac : (Y 0 0 - ε) * ((Y 0 0 - ε) * (Y 1 1 - ε) - Y 0 1 ^ 2) =
            (-Y 0 1 * (Y 0 0 * -Y 0 1 + Y 0 1 * (Y 0 0 - ε)) +
              (Y 0 0 - ε) * (Y 0 1 * -Y 0 1 + Y 1 1 * (Y 0 0 - ε))) -
              ε * ((-Y 0 1) ^ 2 + (Y 0 0 - ε) ^ 2) := by ring
        nlinarith [hfac]
    rw [Matrix.det_fin_two, hYsym]
    nlinarith
  have hcY_ge : ε * (v 0 ^ 2 + v 1 ^ 2) ≤ c ⬝ᵥ Y.mulVec c := by
    simpa [c] using hZ.1 c
  have hQ_ge : ε * (u 0 ^ 2 + u 1 ^ 2) + ε ^ 3 * (v 0 ^ 2 + v 1 ^ 2) ≤
      klingenScaledQuadForm Z v := by
    unfold klingenScaledQuadForm
    have hYdet_nn : 0 ≤ Y.det := (sq_nonneg ε).trans hYdet_ge
    have hmul : ε ^ 3 * (v 0 ^ 2 + v 1 ^ 2) ≤ Y.det * (c ⬝ᵥ Y.mulVec c) := by
      have h1 : ε ^ 2 * (ε * (v 0 ^ 2 + v 1 ^ 2)) ≤ Y.det * (c ⬝ᵥ Y.mulVec c) :=
        mul_le_mul hYdet_ge hcY_ge (by positivity) hYdet_nn
      linarith
    linarith
  have hXc_bd : (X.vecMul c 0) ^ 2 + (X.vecMul c 1) ^ 2 ≤
      4 * ε⁻¹ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
    have habs_inv : |ε⁻¹| = ε⁻¹ := abs_of_pos (inv_pos.mpr hε)
    have h00 : X 0 0 ^ 2 ≤ ε⁻¹ ^ 2 := sq_le_sq.mpr (by rw [habs_inv]; exact hZ.2 0 0)
    have h10 : X 1 0 ^ 2 ≤ ε⁻¹ ^ 2 := sq_le_sq.mpr (by rw [habs_inv]; exact hZ.2 1 0)
    have h01 : X 0 1 ^ 2 ≤ ε⁻¹ ^ 2 := sq_le_sq.mpr (by rw [habs_inv]; exact hZ.2 0 1)
    have h11 : X 1 1 ^ 2 ≤ ε⁻¹ ^ 2 := sq_le_sq.mpr (by rw [habs_inv]; exact hZ.2 1 1)
    have he0 : (X.vecMul c 0) ^ 2 ≤ 2 * (v 0 ^ 2 * X 0 0 ^ 2 + v 1 ^ 2 * X 1 0 ^ 2) := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0 * X 0 0 - v 1 * X 1 0)]
    have he1 : (X.vecMul c 1) ^ 2 ≤ 2 * (v 0 ^ 2 * X 0 1 ^ 2 + v 1 ^ 2 * X 1 1 ^ 2) := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0 * X 0 1 - v 1 * X 1 1)]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hu_ge : (v 2 ^ 2 + v 3 ^ 2) / 2 - (X.vecMul c 0 ^ 2 + X.vecMul c 1 ^ 2) ≤
      u 0 ^ 2 + u 1 ^ 2 := by
    have h0 : v 2 ^ 2 / 2 - X.vecMul c 0 ^ 2 ≤ (X.vecMul c 0 + v 2) ^ 2 := by
      nlinarith [sq_nonneg (2 * X.vecMul c 0 + v 2)]
    have h1 : v 3 ^ 2 / 2 - X.vecMul c 1 ^ 2 ≤ (X.vecMul c 1 + v 3) ^ 2 := by
      nlinarith [sq_nonneg (2 * X.vecMul c 1 + v 3)]
    have hu0 : u 0 = X.vecMul c 0 + v 2 := rfl
    have hu1 : u 1 = X.vecMul c 1 + v 3 := rfl
    rw [hu0, hu1]
    linarith
  set δ : ℝ := min 1 (ε ^ 4 / 8)
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leε : δ ≤ ε ^ 4 / 8 := min_le_right _ _
  have hstep1 : δ * ε * (u 0 ^ 2 + u 1 ^ 2) ≤ ε * (u 0 ^ 2 + u 1 ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hε.le hδ_le1) (by positivity)
  have hcoeff_c : ε ^ 3 / 2 ≤ ε ^ 3 - δ * ε * (4 * ε⁻¹ ^ 2) := by
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hprod : δ * ε * (4 * ε⁻¹ ^ 2) ≤ ε ^ 3 / 2 := by
      calc
        δ * ε * (4 * ε⁻¹ ^ 2) ≤ (ε ^ 4 / 8) * ε * (4 * ε⁻¹ ^ 2) := by gcongr
        _ = ε ^ 3 / 2 := by field_simp [hεne]; ring
    linarith
  have hfinal : (δ * ε / 2) * (v 2 ^ 2 + v 3 ^ 2) + (ε ^ 3 / 2) * (v 0 ^ 2 + v 1 ^ 2) ≤
      klingenScaledQuadForm Z v := by
    have h1 : δ * ε * ((v 2 ^ 2 + v 3 ^ 2) / 2 - 4 * ε⁻¹ ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) ≤
        δ * ε * (u 0 ^ 2 + u 1 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hδ_pos.le hε.le)
    have h2 : (ε ^ 3 / 2) * (v 0 ^ 2 + v 1 ^ 2) ≤
        (ε ^ 3 - δ * ε * (4 * ε⁻¹ ^ 2)) * (v 0 ^ 2 + v 1 ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff_c (by positivity)
    have hexp :
        δ * ε * ((v 2 ^ 2 + v 3 ^ 2) / 2 - 4 * ε⁻¹ ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) +
          ε ^ 3 * (v 0 ^ 2 + v 1 ^ 2) =
        (δ * ε / 2) * (v 2 ^ 2 + v 3 ^ 2) +
          (ε ^ 3 - δ * ε * (4 * ε⁻¹ ^ 2)) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    linarith [hexp]
  have hmin1 : stripCoercivityConst ε ≤ δ * ε / 2 := min_le_left _ _
  have hmin2 : stripCoercivityConst ε ≤ ε ^ 3 / 2 := min_le_right _ _
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

/-- Every point $Z \in \mathbb{H}_2$ belongs to some Siegel vertical strip
$\mathcal{V}_2(\varepsilon)$ with $\varepsilon > 0$. -/
theorem exists_mem_siegelVerticalStrip (Z : SiegelUpperHalf2) :
    ∃ ε : ℝ, 0 < ε ∧ Z ∈ siegelVerticalStrip ε := by
  set Y := matIm Z.1
  set X := matRe Z.1
  have hYsym : Y 1 0 = Y 0 1 := by
    simpa only [Y, matIm_apply, Matrix.transpose_apply] using
      congrArg Complex.im (congrFun (congrFun Z.2.1 0) 1)
  have hY00 : 0 < Y 0 0 := by
    have h := (firstEntry Z).im_pos
    rwa [← UpperHalfPlane.coe_im, firstEntry_coe] at h
  have hYdet : 0 < Y.det := det_matIm_pos Z
  have hY11 : 0 < Y 1 1 := by
    rw [Matrix.det_fin_two, hYsym] at hYdet
    nlinarith [sq_nonneg (Y 0 1)]
  set lam0 : ℝ := Y.det / (Y 0 0 + Y 1 1)
  have hlam0_pos : 0 < lam0 := div_pos hYdet (by linarith)
  set M_X : ℝ := max (max |X 0 0| |X 0 1|) (max |X 1 0| |X 1 1|) + 1
  have hMX_pos : 0 < M_X := by positivity
  set ε : ℝ := min lam0 M_X⁻¹
  have hε_pos : 0 < ε := lt_min hlam0_pos (inv_pos.mpr hMX_pos)
  refine ⟨ε, hε_pos, fun v ↦ ?_, fun i j ↦ ?_⟩
  · have hε_le : ε ≤ lam0 := min_le_left _ _
    have hlam_le_tr : lam0 ≤ Y 0 0 ∧ lam0 ≤ Y 1 1 := by
      rw [Matrix.det_fin_two, hYsym] at hYdet
      constructor
      · rw [div_le_iff₀ (by linarith), Matrix.det_fin_two, hYsym]
        nlinarith [sq_nonneg (Y 0 1)]
      · rw [div_le_iff₀ (by linarith), Matrix.det_fin_two, hYsym]
        nlinarith [sq_nonneg (Y 0 1)]
    have hdisc : Y 0 1 ^ 2 ≤ (Y 0 0 - lam0) * (Y 1 1 - lam0) := by
      have htr : Y 0 0 + Y 1 1 ≠ 0 := ne_of_gt (by linarith)
      have hdet_eq : lam0 * (Y 0 0 + Y 1 1) = Y 0 0 * Y 1 1 - Y 0 1 ^ 2 := by
        dsimp only [lam0]; rw [div_mul_cancel₀ _ htr, Matrix.det_fin_two, hYsym]; ring
      nlinarith [sq_nonneg lam0]
    have hquad_lam : lam0 * (v 0 ^ 2 + v 1 ^ 2) ≤ v ⬝ᵥ Y.mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hYsym]
      have ha : 0 ≤ Y 0 0 - lam0 := by linarith [hlam_le_tr.1]
      by_cases ha0 : Y 0 0 - lam0 = 0
      · have hy01 : Y 0 1 = 0 := by nlinarith [sq_nonneg (Y 0 1)]
        rw [hy01]; nlinarith [hlam_le_tr.2, sq_nonneg (v 0), sq_nonneg (v 1)]
      · have hapos : 0 < Y 0 0 - lam0 := lt_of_le_of_ne ha (Ne.symm ha0)
        have hfac : (Y 0 0 - lam0) *
            ((v 0 * (Y 0 0 * v 0 + Y 0 1 * v 1) + v 1 * (Y 0 1 * v 0 + Y 1 1 * v 1)) -
              lam0 * (v 0 ^ 2 + v 1 ^ 2)) =
            ((Y 0 0 - lam0) * v 0 + Y 0 1 * v 1) ^ 2 +
              ((Y 0 0 - lam0) * (Y 1 1 - lam0) - Y 0 1 ^ 2) * v 1 ^ 2 := by ring
        have hnn : 0 ≤ ((Y 0 0 - lam0) * v 0 + Y 0 1 * v 1) ^ 2 +
            ((Y 0 0 - lam0) * (Y 1 1 - lam0) - Y 0 1 ^ 2) * v 1 ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
        nlinarith [hfac, hnn]
    exact (mul_le_mul_of_nonneg_right hε_le (by positivity)).trans hquad_lam
  · have hε_le : ε ≤ M_X⁻¹ := min_le_right _ _
    have hMX_le : M_X ≤ ε⁻¹ := by
      rw [← inv_inv M_X]; exact inv_anti₀ hε_pos hε_le
    have hij : |X i j| ≤ M_X := by
      have hm1 : max |X 0 0| |X 0 1| ≤ M_X := by
        dsimp only [M_X]; linarith [le_max_left (max |X 0 0| |X 0 1|) (max |X 1 0| |X 1 1|)]
      have hm2 : max |X 1 0| |X 1 1| ≤ M_X := by
        dsimp only [M_X]; linarith [le_max_right (max |X 0 0| |X 0 1|) (max |X 1 0| |X 1 1|)]
      fin_cases i <;> fin_cases j
      · exact (le_max_left |X 0 0| |X 0 1|).trans hm1
      · exact (le_max_right |X 0 0| |X 0 1|).trans hm1
      · exact (le_max_left |X 1 0| |X 1 1|).trans hm2
      · exact (le_max_right |X 1 0| |X 1 1|).trans hm2
    exact hij.trans hMX_le

end KlingenMajorantAndStrip

/-! ### 2. 4D Lattice Zeta Convergence (`k > 4`), Uniform Strip Convergence, and Modularity -/

section GodementConvergenceAndModularity

private lemma int4_norm_eq_max (v : Fin 4 → ℤ) :
    ‖v‖ = max (max ((v 0).natAbs : ℝ) ((v 1).natAbs : ℝ))
      (max ((v 2).natAbs : ℝ) ((v 3).natAbs : ℝ)) := by
  have hnorm_i : ∀ i : Fin 4, ‖v i‖ = ((v i).natAbs : ℝ) := fun i ↦ by
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [hnorm_i i]
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · rw [← hnorm_i 0]; exact norm_le_pi_norm v 0
    · rw [← hnorm_i 1]; exact norm_le_pi_norm v 1
    · rw [← hnorm_i 2]; exact norm_le_pi_norm v 2
    · rw [← hnorm_i 3]; exact norm_le_pi_norm v 3

private lemma int4_norm_le_euclid (v : Fin 4 → ℤ) :
    ‖v‖ ^ 2 ≤ (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 + (v 2 : ℝ) ^ 2 + (v 3 : ℝ) ^ 2 := by
  have hle : ∀ i : Fin 4, ((v i).natAbs : ℝ) ^ 2 ≤ (v i : ℝ) ^ 2 := fun i ↦ by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  rw [int4_norm_eq_max]
  rcases max_choice (max ((v 0).natAbs : ℝ) ((v 1).natAbs : ℝ))
      (max ((v 2).natAbs : ℝ) ((v 3).natAbs : ℝ)) with hL | hR
  · rw [hL]
    rcases max_choice ((v 0).natAbs : ℝ) ((v 1).natAbs : ℝ) with h0 | h1
    · rw [h0]; nlinarith [hle 0, sq_nonneg (v 1 : ℝ), sq_nonneg (v 2 : ℝ), sq_nonneg (v 3 : ℝ)]
    · rw [h1]; nlinarith [hle 1, sq_nonneg (v 0 : ℝ), sq_nonneg (v 2 : ℝ), sq_nonneg (v 3 : ℝ)]
  · rw [hR]
    rcases max_choice ((v 2).natAbs : ℝ) ((v 3).natAbs : ℝ) with h2 | h3
    · rw [h2]; nlinarith [hle 2, sq_nonneg (v 0 : ℝ), sq_nonneg (v 1 : ℝ), sq_nonneg (v 3 : ℝ)]
    · rw [h3]; nlinarith [hle 3, sq_nonneg (v 0 : ℝ), sq_nonneg (v 1 : ℝ), sq_nonneg (v 2 : ℝ)]

private def int4MaxNat (v : Fin 4 → ℤ) : ℕ :=
  max (max (v 0).natAbs (v 1).natAbs) (max (v 2).natAbs (v 3).natAbs)

private lemma int4_norm_eq_maxNat (v : Fin 4 → ℤ) : ‖v‖ = (int4MaxNat v : ℝ) := by
  rw [int4_norm_eq_max, int4MaxNat]
  push_cast [Nat.cast_max]
  rfl

private def int4ShellFinset (n : ℕ) : Finset (Fin 4 → ℤ) :=
  let I : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (Fintype.piFinset fun _ : Fin 4 ↦ I).filter fun v ↦ int4MaxNat v = n

private lemma mem_int4ShellFinset_iff {n : ℕ} {v : Fin 4 → ℤ} :
    v ∈ int4ShellFinset n ↔ int4MaxNat v = n := by
  unfold int4ShellFinset
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  rw [Finset.mem_Icc]
  have hle : (v i).natAbs ≤ n := by
    rw [← h, int4MaxNat]
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have habs : |v i| ≤ (n : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hle
  exact abs_le.mp habs

private lemma card_int4ShellFinset_le (n : ℕ) :
    (int4ShellFinset n).card ≤ 8 * (2 * n + 1) ^ 3 := by
  let I : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hI_card : I.card = 2 * n + 1 := by
    dsimp only [I]; rw [Int.card_Icc]; omega
  let face (j : Fin 4) (s : Bool) : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun i : Fin 4 ↦ if i = j then {if s then (n : ℤ) else -(n : ℤ)} else I
  have hsub : int4ShellFinset n ⊆
      Finset.biUnion Finset.univ (fun p : Fin 4 × Bool ↦ face p.1 p.2) := by
    intro v hv
    rw [mem_int4ShellFinset_iff] at hv
    have hex : ∃ j : Fin 4, (v j).natAbs = n := by
      dsimp only [int4MaxNat] at hv
      rcases max_choice (max (v 0).natAbs (v 1).natAbs)
          (max (v 2).natAbs (v 3).natAbs) with hL | hR
      · rw [hL] at hv
        rcases max_choice (v 0).natAbs (v 1).natAbs with h0 | h1
        · exact ⟨0, by linarith⟩
        · exact ⟨1, by linarith⟩
      · rw [hR] at hv
        rcases max_choice (v 2).natAbs (v 3).natAbs with h2 | h3
        · exact ⟨2, by linarith⟩
        · exact ⟨3, by linarith⟩
    obtain ⟨j, hj⟩ := hex
    have hsign : v j = (n : ℤ) ∨ v j = -(n : ℤ) := Int.natAbs_eq_iff.mp hj
    have hvI : ∀ i : Fin 4, v i ∈ I := fun i ↦ by
      have := (Finset.mem_filter.mp ((mem_int4ShellFinset_iff).mpr hv)).1
      exact Fintype.mem_piFinset.mp this i
    rw [Finset.mem_biUnion]
    rcases hsign with hpos | hneg
    · refine ⟨(j, true), Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simp [hpos]
      · simp [hij, hvI i]
    · refine ⟨(j, false), Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simp [hneg]
      · simp [hij, hvI i]
  have hface_card : ∀ (j : Fin 4) (s : Bool), (face j s).card = (2 * n + 1) ^ 3 := by
    intro j s
    dsimp only [face]
    rw [Fintype.card_piFinset]
    have hprod : (∏ i : Fin 4, (if i = j then ({if s then (n : ℤ) else -(n : ℤ)} : Finset ℤ)
        else I).card) = ∏ i : Fin 4, if i = j then 1 else 2 * n + 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [hI_card]
    rw [hprod]
    fin_cases j <;> (simp [Fin.prod_univ_four]; ring)
  calc
    (int4ShellFinset n).card
        ≤ (Finset.biUnion Finset.univ (fun p : Fin 4 × Bool ↦ face p.1 p.2)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p : Fin 4 × Bool, (face p.1 p.2).card := Finset.card_biUnion_le
    _ = ∑ _ : Fin 4 × Bool, (2 * n + 1) ^ 3 :=
          Finset.sum_congr rfl fun p _ ↦ hface_card p.1 p.2
    _ = 8 * (2 * n + 1) ^ 3 := by simp

/-- **4D Lattice-Point Zeta Summability**: for every real exponent $s > 4$, the lattice sum
$\sum_{v \in \mathbb{Z}^4 \setminus \{0\}} \|v\|_\infty^{-s}$ converges absolutely. -/
theorem summable_int4_norm_rpow_neg {s : ℝ} (hs : 4 < s) :
    Summable fun v : Fin 4 → ℤ ↦ if v = 0 then (0 : ℝ) else ‖v‖ ^ (-s) := by
  have hnn : ∀ v : Fin 4 → ℤ, 0 ≤ (if v = 0 then (0 : ℝ) else ‖v‖ ^ (-s)) := fun v ↦ by
    split_ifs <;> positivity
  have hpart : ∀ v : Fin 4 → ℤ, ∃! n : ℕ, v ∈ (int4ShellFinset n : Set (Fin 4 → ℤ)) := fun v ↦
    ⟨int4MaxNat v, mem_int4ShellFinset_iff.mpr rfl, fun m hm ↦ (mem_int4ShellFinset_iff.mp hm).symm⟩
  rw [summable_partition (f := fun v : Fin 4 → ℤ ↦ if v = 0 then (0 : ℝ) else ‖v‖ ^ (-s))
    hnn hpart]
  refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
  have hdom : Summable fun n : ℕ ↦ (216 : ℝ) * (n : ℝ) ^ (3 - s) :=
    (Real.summable_nat_rpow.mpr (by linarith : 3 - s < -1)).mul_left 216
  refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun x ↦ hnn x.1) (fun n ↦ ?_) hdom
  rw [tsum_fintype]
  rcases eq_or_ne n 0 with rfl | hn0
  · have hzero : ∀ x : (int4ShellFinset 0 : Set (Fin 4 → ℤ)), x.1 = 0 := fun x ↦ by
      have hm := mem_int4ShellFinset_iff.mp x.2
      have hnorm : ‖x.1‖ = 0 := by rw [int4_norm_eq_maxNat, hm, Nat.cast_zero]
      exact norm_eq_zero.mp hnorm
    have hsum0 : (∑ x : (int4ShellFinset 0 : Set (Fin 4 → ℤ)),
        if x.1 = 0 then (0 : ℝ) else ‖x.1‖ ^ (-s)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hzero x]
    rw [hsum0]; positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hterm : ∀ x : (int4ShellFinset n : Set (Fin 4 → ℤ)),
        (if x.1 = 0 then (0 : ℝ) else ‖x.1‖ ^ (-s)) ≤ (n : ℝ) ^ (-s) := fun x ↦ by
      split_ifs
      · positivity
      · rw [int4_norm_eq_maxNat, mem_int4ShellFinset_iff.mp x.2]
    have hcard : Fintype.card (int4ShellFinset n : Set (Fin 4 → ℤ)) ≤ 8 * (2 * n + 1) ^ 3 := by
      simpa [Fintype.card_coe] using card_int4ShellFinset_le n
    have h2n1 : (2 * (n : ℝ) + 1) ≤ 3 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      linarith
    calc
      (∑ x : (int4ShellFinset n : Set (Fin 4 → ℤ)),
          if x.1 = 0 then (0 : ℝ) else ‖x.1‖ ^ (-s))
          ≤ ∑ _ : (int4ShellFinset n : Set (Fin 4 → ℤ)), (n : ℝ) ^ (-s) :=
            Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (Fintype.card (int4ShellFinset n : Set (Fin 4 → ℤ)) : ℝ) * (n : ℝ) ^ (-s) := by
            simp
      _ ≤ ((8 * (2 * n + 1) ^ 3 : ℕ) : ℝ) * (n : ℝ) ^ (-s) := by gcongr
      _ ≤ (8 * (3 * (n : ℝ)) ^ 3) * (n : ℝ) ^ (-s) := by push_cast; gcongr
      _ = 216 * ((n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-s)) := by rw [Real.rpow_ofNat]; ring
      _ = 216 * (n : ℝ) ^ (3 - s) := by rw [← Real.rpow_add hnpos, sub_eq_add_neg]

/-- Uniform vertical-strip majorant on $P_{2,1}(\mathbb{Z}) \backslash \mathrm{Sp}_4(\mathbb{Z})$:
$g(c) = M \cdot c(\varepsilon)^{-k/2} \cdot \|\mathrm{bottomRow}(c)\|_\infty^{-k}$. -/
@[expose]
def klingenStripMajorant (k : ℕ) (M ε : ℝ) (c : KlingenCoset) : ℝ :=
  M * (stripCoercivityConst ε) ^ (-(k : ℝ) / 2) * ‖klingenCosetBottomRow c‖ ^ (-(k : ℝ))

/-- Summability of `klingenStripMajorant k M ε` over $P_{2,1}(\mathbb{Z}) \backslash
\mathrm{Sp}_4(\mathbb{Z})$ whenever $k \ge 5$ ($k > 4$). -/
theorem summable_klingenStripMajorant {k : ℕ} (hk5 : 5 ≤ k) (M ε : ℝ) :
    Summable (klingenStripMajorant k M ε) := by
  have hk4 : (4 : ℝ) < (k : ℝ) := by exact_mod_cast (show 4 < k by omega)
  have hlat := summable_int4_norm_rpow_neg hk4
  have hcomp : Summable fun c : KlingenCoset ↦ ‖klingenCosetBottomRow c‖ ^ (-(k : ℝ)) := by
    have hsub := hlat.comp_injective klingenCosetBottomRow_injective
    refine hsub.congr fun c ↦ ?_
    simp [klingenCosetBottomRow_ne_zero c]
  exact hcomp.mul_left (M * (stripCoercivityConst ε) ^ (-(k : ℝ) / 2))

/-- Uniform domination of `klingenCosetSummand` by `klingenStripMajorant` across the entire
unbounded Siegel vertical strip $\mathcal{V}_2(\varepsilon)$. -/
theorem norm_klingenCosetSummand_le_stripMajorant {k : ℕ} (hk : Even k) {f : ℍ → ℂ}
    (hf : IsSL2WeightInvariant k f) {M : ℝ} (hM : HasPeterssonBound k f M)
    {ε : ℝ} (hε : 0 < ε) (c : KlingenCoset) {Z : SiegelUpperHalf2}
    (hZ : Z ∈ siegelVerticalStrip ε) :
    ‖klingenCosetSummand k f hk hf c Z‖ ≤ klingenStripMajorant k M ε c := by
  induction c using Quotient.inductionOn with
  | h γ =>
    rw [klingenCosetSummand_mk]
    have hbd := (norm_klingenSummand_le_majorant hM γ Z).2
    have hcoerc := klingenScaledQuadForm_ge_on_strip hε hZ
      (fun i ↦ (sp4BottomRow (R := ℤ) γ i : ℝ))
    have hnorm_eq : ‖klingenCosetBottomRow (Quotient.mk klingenCosetSetoid γ)‖ =
        ‖sp4BottomRow γ‖ := by
      rcases klingenCosetBottomRow_eq_self_or_neg γ with h | h <;> simp [h]
    have hnorm_pos : 0 < ‖sp4BottomRow γ‖ := norm_pos_iff.mpr (sp4BottomRow_ne_zero γ)
    have hstrip_pos : 0 < stripCoercivityConst ε := stripCoercivityConst_pos hε
    have heucl := int4_norm_le_euclid (sp4BottomRow γ)
    have hQ_low : stripCoercivityConst ε * ‖sp4BottomRow γ‖ ^ 2 ≤
        klingenScaledQuadForm Z (fun i ↦ (sp4BottomRow (R := ℤ) γ i : ℝ)) :=
      (mul_le_mul_of_nonneg_left heucl hstrip_pos.le).trans hcoerc
    have hpow_le :
        (klingenScaledQuadForm Z (fun i ↦ (sp4BottomRow (R := ℤ) γ i : ℝ))) ^ (-(k : ℝ) / 2) ≤
        (stripCoercivityConst ε * ‖sp4BottomRow γ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hQ_low
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hrhs : (stripCoercivityConst ε * ‖sp4BottomRow γ‖ ^ 2) ^ (-(k : ℝ) / 2) =
        (stripCoercivityConst ε) ^ (-(k : ℝ) / 2) *
          ‖klingenCosetBottomRow (Quotient.mk klingenCosetSetoid γ)‖ ^ (-(k : ℝ)) := by
      rw [hnorm_eq, Real.mul_rpow hstrip_pos.le (sq_nonneg _),
        ← Real.rpow_natCast ‖sp4BottomRow γ‖ 2, ← Real.rpow_mul hnorm_pos.le]
      congr 2; ring
    unfold klingenStripMajorant
    calc
      ‖klingenSummand k f γ Z‖
          ≤ M * (klingenScaledQuadForm Z (fun i ↦ (sp4BottomRow (R := ℤ) γ i : ℝ))) ^
              (-(k : ℝ) / 2) := hbd
      _ ≤ M * (stripCoercivityConst ε * ‖sp4BottomRow γ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpow_le hM.1
      _ = M * (stripCoercivityConst ε) ^ (-(k : ℝ) / 2) *
            ‖klingenCosetBottomRow (Quotient.mk klingenCosetSetoid γ)‖ ^ (-(k : ℝ)) := by
            rw [hrhs, mul_assoc]

/-- **Godement--Klingen Uniform Convergence on Siegel Vertical Strips**: for every even $k \ge 5$
($k > 4$), every Petersson-bounded weight-$k$ $\mathrm{SL}_2(\mathbb{Z})$-invariant function $f$,
and every $\varepsilon > 0$, the partial sums of $E_k(Z; f)$ converge uniformly on
$\mathcal{V}_2(\varepsilon)$. -/
theorem tendstoUniformlyOn_klingenEisensteinSeries {k : ℕ} (hk5 : 5 ≤ k) (hk : Even k)
    {f : ℍ → ℂ} (hf : IsSL2WeightInvariant k f) {M : ℝ} (hM : HasPeterssonBound k f M)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn
      (fun (s : Finset KlingenCoset) (Z : SiegelUpperHalf2) ↦
        ∑ c ∈ s, klingenCosetSummand k f hk hf c Z)
      (klingenEisensteinSeries k f hk hf) Filter.atTop (siegelVerticalStrip ε) :=
  tendstoUniformlyOn_tsum (summable_klingenStripMajorant hk5 M ε)
    fun c _ hZ ↦ norm_klingenCosetSummand_le_stripMajorant hk hf hM hε c hZ

/-- **Pointwise Absolute Convergence** of the Klingen Eisenstein series at every
$Z \in \mathbb{H}_2$ for even $k \ge 5$ ($k > 4$). -/
theorem summable_klingenCosetSummand {k : ℕ} (hk5 : 5 ≤ k) (hk : Even k)
    {f : ℍ → ℂ} (hf : IsSL2WeightInvariant k f) {M : ℝ} (hM : HasPeterssonBound k f M)
    (Z : SiegelUpperHalf2) :
    Summable (fun c : KlingenCoset ↦ ‖klingenCosetSummand k f hk hf c Z‖) ∧
      Summable (fun c : KlingenCoset ↦ klingenCosetSummand k f hk hf c Z) := by
  obtain ⟨ε, hε, hZ⟩ := exists_mem_siegelVerticalStrip Z
  have hnorm : Summable (fun c : KlingenCoset ↦ ‖klingenCosetSummand k f hk hf c Z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun c ↦ norm_klingenCosetSummand_le_stripMajorant hk hf hM hε c hZ)
      (summable_klingenStripMajorant hk5 M ε)
  exact ⟨hnorm, hnorm.of_norm⟩

/-- **Full $\mathrm{Sp}_4(\mathbb{Z})$ Weight-$k$ Modularity of $E_k(Z; f)$**:
for every even $k$, every weight-$k$ $\mathrm{SL}_2(\mathbb{Z})$-invariant function $f$, every
$\sigma \in \mathrm{Sp}_4(\mathbb{Z})$, and every $Z \in \mathbb{H}_2$,
$$E_k(\sigma \cdot Z; f) = \det(C_\sigma Z + D_\sigma)^k \cdot E_k(Z; f).$$ -/
theorem klingenEisensteinSeries_modular {k : ℕ} (hk : Even k)
    {f : ℍ → ℂ} (hf : IsSL2WeightInvariant k f) (σ : Sp4 ℤ) (Z : SiegelUpperHalf2) :
    klingenEisensteinSeries k f hk hf (sp4Act (sp4IntToReal σ) Z) =
      (automorphyDet (sp4IntToReal σ) Z) ^ k * klingenEisensteinSeries k f hk hf Z := by
  have hdet_ne : automorphyDet (sp4IntToReal σ) Z ≠ 0 :=
    automorphyDet_ne_zero (sp4IntToReal σ) Z
  have hterm : ∀ c : KlingenCoset,
      klingenCosetSummand k f hk hf c (sp4Act (sp4IntToReal σ) Z) =
        (automorphyDet (sp4IntToReal σ) Z) ^ k *
          klingenCosetSummand k f hk hf (klingenCosetMulRight σ c) Z := by
    intro c
    induction c using Quotient.inductionOn with
    | h γ =>
      change klingenSummand k f γ (sp4Act (sp4IntToReal σ) Z) =
        (automorphyDet (sp4IntToReal σ) Z) ^ k * klingenSummand k f (γ * σ) Z
      unfold klingenSummand
      rw [map_mul, automorphyDet_mul, sp4Act_mul, mul_zpow]
      have hcancel : (automorphyDet (sp4IntToReal σ) Z) ^ k *
          (automorphyDet (sp4IntToReal σ) Z) ^ (-(k : ℤ)) = 1 := by
        rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k hdet_ne)]
      calc
        automorphyDet (sp4IntToReal γ) (sp4Act (sp4IntToReal σ) Z) ^ (-(k : ℤ)) *
            f (firstEntry (sp4Act (sp4IntToReal γ) (sp4Act (sp4IntToReal σ) Z)))
            = ((automorphyDet (sp4IntToReal σ) Z) ^ k *
                (automorphyDet (sp4IntToReal σ) Z) ^ (-(k : ℤ))) *
              (automorphyDet (sp4IntToReal γ) (sp4Act (sp4IntToReal σ) Z) ^ (-(k : ℤ)) *
                f (firstEntry (sp4Act (sp4IntToReal γ) (sp4Act (sp4IntToReal σ) Z)))) := by
              rw [hcancel, one_mul]
        _ = (automorphyDet (sp4IntToReal σ) Z) ^ k *
              (automorphyDet (sp4IntToReal γ) (sp4Act (sp4IntToReal σ) Z) ^ (-(k : ℤ)) *
                automorphyDet (sp4IntToReal σ) Z ^ (-(k : ℤ)) *
                f (firstEntry (sp4Act (sp4IntToReal γ) (sp4Act (sp4IntToReal σ) Z)))) := by ring
  unfold klingenEisensteinSeries
  simp_rw [hterm]
  rw [tsum_mul_left,
    Equiv.tsum_eq (klingenCosetMulRight σ) (fun c ↦ klingenCosetSummand k f hk hf c Z)]

end GodementConvergenceAndModularity

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenAnalyticSeries
