/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Definite Minimal Vectors, Well-Rounded Lattices, and the Ash–Voronoï Spine

Textbook foundations for Georgy Voronoï's theory of well-rounded quadratic forms (Voronoï 1908),
Avner Ash's contractible well-rounded deformation retract $W_N(F)$ of the symmetric space of
$\mathrm{SL}_N$ and $\mathrm{GL}_N$ over a number field (Ash 1977, *Duke Math. J.* **44**, Thm. 1,
Borel–Serre 1973, Cor. 11.4.3, Soulé 1979, *Invent. Math.* **55**, §1), Hermite–Minkowski
discriminant bounds on $\mathrm{GL}_N(\mathcal{O}_F)$-orbits of Voronoï cells, and Hermann
Minkowski's finite-subgroup and congruence torsion-freeness theorems (Minkowski 1887).

## Main definitions

* `intVecCast`, `sesqGramEval`, `hermitianNormEval`, `gramCongruence`, `AttainsLatticeMinimum`,
  `minimalVectorSet`, `glIntActVec`: Gram evaluation, congruence action, and minimal vectors.
* `minimalRationalSpan`, `IsWellRoundedGram`, `ConeDeformationRetract`,
  `IsStrongDeformationRetract`, `diagonalTorusRetract`, `symmConeIsotropicRetract`:
  well-roundedness and full positive-definite cone / split-torus retractions.
* `NumberFieldSignature`, `ratFieldSignature`, `imagQuadSignature`, `realQuadSignature`,
  `fieldDegree`, `archPlaceCount`, `dirichletUnitRank`, `slSymmetricSpaceDim`,
  `posDefHomothetyDim`, `ashVoronoiSpineDim`, `glVoronoiSpineDim`: spine dimension invariants.
* `GaussReducedBinary`, `VoronoiDiscriminantCap`, `voronoiCellExpBound`, `gramHeightBoxCard`,
  `minkowskiPrimeExp`, `minkowskiSubgroupCap`, `glModReductionHom`: Hermite–Minkowski cell bounds
  and Minkowski's constant $M(N)$.
* `squareGramZ2`, `hexagonalGramA2`, `rootGramA3`, `anisotropicGram14`, `squareMinVecFinset`,
  `hexagonalMinVecFinset`, `rootMinVecFinsetA3`, `squareAutFinset`, `hexagonalAutFinset`: concrete
  lattice models and integral automorphism groups.

## Main results

* `hermitianNormEval_gramCongruence`, `attainsLatticeMinimum_unique`,
  `minimalVectorSetCongruenceEquiv`, `isWellRoundedGram_congruence`: congruence invariance.
* `minimalRationalSpan_eq_top_iff_finrank`, `diagonalTorusRetract_strong_and_pos`,
  `symmConeIsotropicRetract_posDef_and_wellRounded`: rank-$N$ characterization and cone retraction.
* `ashVoronoiSpineDim_rat`, `ashVoronoiSpineDim_imagQuad`, `ashVoronoiSpineDim_sl2_sl3_sl4`,
  `glVoronoiSpineDim_eq_ash_add_unitRank`: spine and virtual cohomological dimension formulas.
* `gauss_hermite_rank_two_bound`, `gramHeightBox_le_voronoiCellExpBound`,
  `minkowskiSubgroupCap_values`, `minkowski_mod_three_ker_torsionFree`: cell-orbit cap and
  Minkowski torsion-freeness.
* `square_lattice_wellRounded_ground`, `hexagonal_a2_wellRounded_ground`,
  `root_a3_wellRounded_ground`, `anisotropic_diag14_not_wellRounded_sharpness`: ground lattices and
  sharpness counterexample.

## References

* A. Ash, *Non-square-integrable cohomology of arithmetic groups*, Duke Math. J. **44** (1977),
  405–419, Theorem 1.
* G. Voronoï, *Nouvelles applications des paramètres continus à la théorie des formes quadratiques*,
  J. Reine Angew. Math. **133** (1908), 97–178.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251–295, §1.
* A. Borel and J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. **48** (1973),
  436–491, Corollary 11.4.3.
* H. Minkowski, *Über den arithmetischen Begriff der Äquivalenz*, J. Reine Angew. Math. **100**
  (1887), 449–458.
-/

public section

universe u

open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.VoronoiReductionNerve.WellRoundedRetract

/-! ### 1. Hermitian & Quadratic Lattice Gram Forms and Arithmetic Minima -/

/-- Canonical coordinate cast $\mathbb{Z}^N \to R^N$ embedding integral lattice vectors. -/
@[expose] def intVecCast (R : Type u) [Ring R] {N : ℕ} (v : Fin N → ℤ) : Fin N → R :=
  fun i ↦ (v i : R)

theorem intVecCast_zero (R : Type u) [Ring R] {N : ℕ} : intVecCast R (0 : Fin N → ℤ) = 0 :=
  funext fun i ↦ by simp [intVecCast]

theorem intVecCast_neg (R : Type u) [Ring R] {N : ℕ} (v : Fin N → ℤ) :
    intVecCast R (-v) = -intVecCast R v :=
  funext fun i ↦ by simp [intVecCast]

theorem intVecCast_add (R : Type u) [Ring R] {N : ℕ} (u v : Fin N → ℤ) :
    intVecCast R (u + v) = intVecCast R u + intVecCast R v :=
  funext fun i ↦ by simp [intVecCast]

theorem intVecCast_injective (R : Type u) [Ring R] [CharZero R] {N : ℕ} :
    Function.Injective (intVecCast R (N := N)) :=
  fun _ _ huv ↦ funext fun i ↦ Int.cast_injective (congrFun huv i)

/-- Sesquilinear Hermitian Gram pairing $h_H(u, v) = u^* H v$ over a `StarRing` $R$. -/
def sesqGramEval {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) R) (u v : Fin N → R) : R :=
  dotProduct (star u) (H.mulVec v)

/-- Quadratic / Hermitian norm evaluation $h_H(v, v) = v^* H v$ of $v \in R^N$. -/
@[expose] def hermitianNormEval {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) R) (v : Fin N → R) : R :=
  sesqGramEval H v v

/-- Hermitian congruence transformation $\gamma^* H \gamma$ of a Gram matrix $H$. -/
def gramCongruence {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (γ H : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  γ.conjTranspose * H * γ

theorem sesqGramEval_zero_right {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) R) (u : Fin N → R) : sesqGramEval H u 0 = 0 := by
  simp [sesqGramEval]

theorem hermitianNormEval_zero {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) R) : hermitianNormEval H 0 = 0 := by
  simp [hermitianNormEval, sesqGramEval]

theorem hermitianNormEval_neg {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) R) (v : Fin N → R) :
    hermitianNormEval H (-v) = hermitianNormEval H v := by
  simp [hermitianNormEval, sesqGramEval, Matrix.mulVec_neg]

theorem hermitianNormEval_smul_of_trivialStar {R : Type u} [CommRing R] [StarRing R]
    [TrivialStar R] {N : ℕ} (H : Matrix (Fin N) (Fin N) R) (c : R) (v : Fin N → R) :
    hermitianNormEval H (c • v) = c ^ 2 * hermitianNormEval H v := by
  simp only [hermitianNormEval, sesqGramEval, star_trivial, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem hermitianNormEval_pos_scale {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (c : R) (H : Matrix (Fin N) (Fin N) R) (v : Fin N → R) :
    hermitianNormEval (c • H) v = c * hermitianNormEval H v := by
  simp [hermitianNormEval, sesqGramEval, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Congruence Transformation Identity**: $(\gamma^* H \gamma)(v, v) = H(\gamma v, \gamma v)$. -/
theorem hermitianNormEval_gramCongruence {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (γ H : Matrix (Fin N) (Fin N) R) (v : Fin N → R) :
    hermitianNormEval (gramCongruence γ H) v = hermitianNormEval H (γ.mulVec v) := by
  dsimp only [hermitianNormEval, sesqGramEval, gramCongruence]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

theorem gramCongruence_one {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) R) : gramCongruence 1 H = H := by
  simp [gramCongruence]

theorem gramCongruence_mul {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (γ₁ γ₂ H : Matrix (Fin N) (Fin N) R) :
    gramCongruence (γ₁ * γ₂) H = gramCongruence γ₂ (gramCongruence γ₁ H) := by
  dsimp only [gramCongruence]
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `Matrix.PosDef` implies strict positivity $0 < h_H(v, v)$ on $\mathbb{Z}^N \setminus \{0\}$. -/
theorem posDef_norm_pos_on_lattice {R : Type u} [CommRing R] [PartialOrder R] [StarRing R]
    [CharZero R] {N : ℕ} {H : Matrix (Fin N) (Fin N) R} (hPD : H.PosDef)
    {v : Fin N → ℤ} (hv : v ≠ 0) : 0 < hermitianNormEval H (intVecCast R v) :=
  hPD.dotProduct_mulVec_pos fun h0 ↦
    hv (intVecCast_injective R (h0.trans (intVecCast_zero R).symm))

/-- **Global Arithmetic Lattice Minimum Predicate** $m(H) = \min_{v \ne 0} h_H(v, v) > 0$. -/
@[expose] def AttainsLatticeMinimum {R : Type u} [CommRing R] [LinearOrder R] [StarRing R]
    {N : ℕ} (H : Matrix (Fin N) (Fin N) R) (m : R) : Prop :=
  0 < m ∧ (∀ v : Fin N → ℤ, v ≠ 0 → m ≤ hermitianNormEval H (intVecCast R v)) ∧
    ∃ v : Fin N → ℤ, v ≠ 0 ∧ hermitianNormEval H (intVecCast R v) = m

/-- Uniqueness of the global lattice minimum $m(H)$. -/
theorem attainsLatticeMinimum_unique {R : Type u} [CommRing R] [LinearOrder R] [StarRing R]
    {N : ℕ} {H : Matrix (Fin N) (Fin N) R} {m₁ m₂ : R}
    (h₁ : AttainsLatticeMinimum H m₁) (h₂ : AttainsLatticeMinimum H m₂) : m₁ = m₂ := by
  obtain ⟨_, hle₁, ⟨v₁, hv₁, heq₁⟩⟩ := h₁
  obtain ⟨_, hle₂, ⟨v₂, hv₂, heq₂⟩⟩ := h₂
  exact le_antisymm (heq₂ ▸ hle₁ v₂ hv₂) (heq₁ ▸ hle₂ v₁ hv₁)

/-- Locus $\mathrm{Min}(H, m) = \{v \in \mathbb{Z}^N \setminus \{0\} \mid h_H(v, v) = m\}$. -/
@[expose] def minimalVectorSet {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) R) (m : R) : Set (Fin N → ℤ) :=
  {v | v ≠ 0 ∧ hermitianNormEval H (intVecCast R v) = m}

theorem neg_mem_minimalVectorSet {R : Type u} [CommRing R] [StarRing R] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) R) (m : R) (v : Fin N → ℤ) :
    -v ∈ minimalVectorSet H m ↔ v ∈ minimalVectorSet H m := by
  simp [minimalVectorSet, intVecCast_neg, hermitianNormEval_neg]

/-- Homothety invariance of minimal vectors for $c > 0$. -/
theorem minimalVectorSet_pos_scale {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [StarRing R] {N : ℕ} {c : R} (hc : 0 < c) (H : Matrix (Fin N) (Fin N) R) (m : R) :
    minimalVectorSet (c • H) (c * m) = minimalVectorSet H m := by
  ext v
  change (v ≠ 0 ∧ hermitianNormEval (c • H) (intVecCast R v) = c * m) ↔
    (v ≠ 0 ∧ hermitianNormEval H (intVecCast R v) = m)
  rw [hermitianNormEval_pos_scale]
  exact and_congr_right fun _ ↦ mul_right_inj' hc.ne'

/-- Left action of $\gamma \in \mathrm{GL}_N(\mathbb{Z})$ on $v \in \mathbb{Z}^N$. -/
def glIntActVec {N : ℕ} (γ : Matrix.GeneralLinearGroup (Fin N) ℤ) (v : Fin N → ℤ) : Fin N → ℤ :=
  γ.val.mulVec v

private theorem intVecCast_mulVec (R : Type u) [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℤ) (v : Fin N → ℤ) :
    intVecCast R (M.mulVec v) = (M.map (Int.castRingHom R)).mulVec (intVecCast R v) :=
  funext fun i ↦ by simp [intVecCast, Matrix.mulVec, dotProduct]

private theorem glIntActVec_inv_cancel {N : ℕ} (γ : Matrix.GeneralLinearGroup (Fin N) ℤ)
    (v : Fin N → ℤ) : glIntActVec γ⁻¹ (glIntActVec γ v) = v := by
  dsimp only [glIntActVec]
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

private theorem glIntActVec_cancel_inv {N : ℕ} (γ : Matrix.GeneralLinearGroup (Fin N) ℤ)
    (v : Fin N → ℤ) : glIntActVec γ (glIntActVec γ⁻¹ v) = v := by
  dsimp only [glIntActVec]
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- $\mathrm{GL}_N(\mathbb{Z})$ congruence preserves `AttainsLatticeMinimum` with minimum $m$. -/
theorem attainsLatticeMinimum_congruence {R : Type u} [CommRing R] [LinearOrder R] [StarRing R]
    {N : ℕ} (γ : Matrix.GeneralLinearGroup (Fin N) ℤ)
    {H : Matrix (Fin N) (Fin N) R} {m : R} (hmin : AttainsLatticeMinimum H m) :
    AttainsLatticeMinimum (gramCongruence (γ.val.map (Int.castRingHom R)) H) m := by
  have hconj : ∀ w : Fin N → ℤ,
      hermitianNormEval (gramCongruence (γ.val.map (Int.castRingHom R)) H) (intVecCast R w) =
        hermitianNormEval H (intVecCast R (glIntActVec γ w)) := fun w ↦ by
    rw [hermitianNormEval_gramCongruence, ← intVecCast_mulVec]
    rfl
  refine ⟨hmin.1, fun w hw ↦ ?_, ?_⟩
  · rw [hconj w]
    refine hmin.2.1 (glIntActVec γ w) fun h0 ↦ hw ?_
    rw [← glIntActVec_inv_cancel γ w, h0]
    simp [glIntActVec]
  · obtain ⟨v, hv, heq⟩ := hmin.2.2
    refine ⟨glIntActVec γ⁻¹ v, fun h0 ↦ hv ?_, ?_⟩
    · rw [← glIntActVec_cancel_inv γ v, h0]
      simp [glIntActVec]
    · rw [hconj, glIntActVec_cancel_inv]
      exact heq

/-- Explicit bijection $\mathrm{Min}(\gamma^* H \gamma, m) \simeq \mathrm{Min}(H, m)$ for
$\gamma \in \mathrm{GL}_N(\mathbb{Z})$. -/
def minimalVectorSetCongruenceEquiv {R : Type u} [CommRing R] [StarRing R]
    {N : ℕ} (γ : Matrix.GeneralLinearGroup (Fin N) ℤ) (H : Matrix (Fin N) (Fin N) R) (m : R) :
    minimalVectorSet (gramCongruence (γ.val.map (Int.castRingHom R)) H) m ≃
      minimalVectorSet H m where
  toFun w := ⟨glIntActVec γ w.1, by
    refine ⟨fun h0 ↦ w.2.1 ?_, ?_⟩
    · rw [← glIntActVec_inv_cancel γ w.1, h0]
      simp [glIntActVec]
    · have hw := w.2.2
      rwa [hermitianNormEval_gramCongruence, ← intVecCast_mulVec] at hw⟩
  invFun v := ⟨glIntActVec γ⁻¹ v.1, by
    refine ⟨fun h0 ↦ v.2.1 ?_, ?_⟩
    · rw [← glIntActVec_cancel_inv γ v.1, h0]
      simp [glIntActVec]
    · rw [hermitianNormEval_gramCongruence, ← intVecCast_mulVec]
      change hermitianNormEval H (intVecCast R (glIntActVec γ (glIntActVec γ⁻¹ v.1))) = m
      rw [glIntActVec_cancel_inv]
      exact v.2.2⟩
  left_inv w := Subtype.ext (glIntActVec_inv_cancel γ w.1)
  right_inv v := Subtype.ext (glIntActVec_cancel_inv γ v.1)

/-! ### 2. Well-Rounded Lattices, Rational Span Rank, and Split-Torus Deformation Retraction -/

/-- $\mathbb{Q}$-linear subspace $\mathrm{Span}_{\mathbb{Q}}(S) \le \mathbb{Q}^N$. -/
def minimalRationalSpan (N : ℕ) (S : Set (Fin N → ℤ)) : Submodule ℚ (Fin N → ℚ) :=
  Submodule.span ℚ (intVecCast ℚ '' S)

/-- **Well-Rounded Gram Matrix Predicate** (Ash 1977, §2, Soulé 1979, §1). -/
@[expose] def IsWellRoundedGram {R : Type u} [CommRing R] [LinearOrder R] [StarRing R]
    (N : ℕ) (H : Matrix (Fin N) (Fin N) R) (m : R) : Prop :=
  AttainsLatticeMinimum H m ∧ minimalRationalSpan N (minimalVectorSet H m) = ⊤

/-- Dimension characterization: $\mathrm{Span}_{\mathbb{Q}}(S) = \mathbb{Q}^N \iff
\dim_{\mathbb{Q}} \mathrm{Span}_{\mathbb{Q}}(S) = N$. -/
theorem minimalRationalSpan_eq_top_iff_finrank (N : ℕ) (S : Set (Fin N → ℤ)) :
    minimalRationalSpan N S = ⊤ ↔ Module.finrank ℚ (minimalRationalSpan N S) = N := by
  have htop : Module.finrank ℚ (Fin N → ℚ) = N := Module.finrank_fin_fun ℚ
  refine ⟨fun h ↦ ?_, fun hdim ↦ Submodule.eq_top_of_finrank_eq (hdim.trans htop.symm)⟩
  rw [h, finrank_top, htop]

/-- Standard-basis criterion for well-roundedness when every $e_i \in \mathrm{Min}(H, m)$. -/
theorem isWellRoundedGram_of_stdBasis {R : Type u} [CommRing R] [LinearOrder R] [StarRing R]
    {N : ℕ} {H : Matrix (Fin N) (Fin N) R} {m : R} (hmin : AttainsLatticeMinimum H m)
    (hbasis : ∀ i : Fin N, Pi.single i (1 : ℤ) ∈ minimalVectorSet H m) :
    IsWellRoundedGram N H m := by
  refine ⟨hmin, eq_top_iff.mpr fun w _ ↦ ?_⟩
  have hw : w = ∑ i : Fin N, w i • intVecCast ℚ (Pi.single i (1 : ℤ)) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, intVecCast, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · exact fun habs ↦ absurd (Finset.mem_univ j) habs
  rw [hw]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (w i) (Submodule.subset_span ⟨Pi.single i 1, hbasis i, rfl⟩)

/-- Homothety invariance of well-roundedness for $c > 0$. -/
theorem isWellRoundedGram_pos_scale {R : Type u} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] {N : ℕ} {c : R} (hc : 0 < c)
    {H : Matrix (Fin N) (Fin N) R} {m : R} (hwr : IsWellRoundedGram N H m) :
    IsWellRoundedGram N (c • H) (c * m) := by
  refine ⟨⟨mul_pos hc hwr.1.1, fun v hv ↦ ?_, ?_⟩, ?_⟩
  · rw [hermitianNormEval_pos_scale]
    exact mul_le_mul_of_nonneg_left (hwr.1.2.1 v hv) hc.le
  · obtain ⟨v, hv, heq⟩ := hwr.1.2.2
    exact ⟨v, hv, by rw [hermitianNormEval_pos_scale, heq]⟩
  · rw [minimalVectorSet_pos_scale hc, hwr.2]

/-- $\mathrm{GL}_N(\mathbb{Z})$-invariance of well-roundedness. -/
theorem isWellRoundedGram_congruence {R : Type u} [CommRing R] [LinearOrder R] [StarRing R]
    {N : ℕ} (γ : Matrix.GeneralLinearGroup (Fin N) ℤ)
    {H : Matrix (Fin N) (Fin N) R} {m : R} (hwr : IsWellRoundedGram N H m) :
    IsWellRoundedGram N (gramCongruence (γ.val.map (Int.castRingHom R)) H) m := by
  refine ⟨attainsLatticeMinimum_congruence γ hwr.1, eq_top_iff.mpr fun u _ ↦ ?_⟩
  let γQ : Matrix (Fin N) (Fin N) ℚ := γ.val.map (Int.castRingHom ℚ)
  let γQinv : Matrix (Fin N) (Fin N) ℚ := (↑γ⁻¹ : Matrix (Fin N) (Fin N) ℤ).map (Int.castRingHom ℚ)
  have hmem_top : γQ.mulVec u ∈ minimalRationalSpan N (minimalVectorSet H m) := by
    rw [hwr.2]
    trivial
  have hlin_sub : minimalRationalSpan N (minimalVectorSet H m) ≤
      (minimalRationalSpan N
        (minimalVectorSet (gramCongruence (γ.val.map (Int.castRingHom R)) H) m)).comap
        (Matrix.mulVecLin γQinv) := by
    rw [minimalRationalSpan, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, ← intVecCast_mulVec]
    exact Submodule.subset_span
      ⟨glIntActVec γ⁻¹ v, ((minimalVectorSetCongruenceEquiv γ H m).symm ⟨v, hv⟩).2, rfl⟩
  have hu_in := hlin_sub hmem_top
  rw [Submodule.mem_comap, Matrix.mulVecLin_apply] at hu_in
  have hmul_id : γQinv * γQ = 1 := by
    dsimp only [γQ, γQinv]
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  rwa [Matrix.mulVec_mulVec, hmul_id, Matrix.one_mulVec] at hu_in

/-- Cone deformation retraction morphisms between an ambient cone $X$ and spine $W$. -/
@[ext]
structure ConeDeformationRetract (X : Type u) (W : Type*) where
  /-- Inclusion $W \to X$ of the retract spine into the ambient cone. -/
  incl : W → X
  /-- Retraction $X \to W$ from the ambient cone onto the spine. -/
  retract : X → W
  /-- Homotopy $H : \mathbb{R} \times X \to X$ contracting $X$ onto `incl '' W`. -/
  homotopy : ℝ → X → X

/-- Strong deformation retraction predicate on $t \in [0, 1]$. -/
@[expose] def IsStrongDeformationRetract {X : Type u} {W : Type*}
    (D : ConeDeformationRetract X W) : Prop :=
  (∀ w : W, D.retract (D.incl w) = w) ∧ (∀ x : X, D.homotopy 0 x = x) ∧
    (∀ x : X, D.homotopy 1 x = D.incl (D.retract x)) ∧
    ∀ (t : ℝ) (w : W), D.homotopy t (D.incl w) = D.incl w

/-- **Split-Torus Apartment Deformation Retraction** onto the isotropic well-rounded ray. -/
noncomputable def diagonalTorusRetract (N : ℕ) : ConeDeformationRetract (Fin N → ℝ) ℝ where
  incl c _ := c
  retract d := (∑ j : Fin N, d j) / (N : ℝ)
  homotopy t d i := (1 - t) * d i + t * ((∑ j : Fin N, d j) / (N : ℝ))

/-- For $N \ge 1$, `diagonalTorusRetract N` is a positivity-preserving strong deformation retract.
-/
theorem diagonalTorusRetract_strong_and_pos {N : ℕ} (hN : 1 ≤ N) :
    IsStrongDeformationRetract (diagonalTorusRetract N) ∧
      ∀ (d : Fin N → ℝ), (∀ i : Fin N, 0 < d i) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin N, 0 < (diagonalTorusRetract N).homotopy t d i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨⟨fun w ↦ ?_, fun x ↦ funext fun i ↦ by simp [diagonalTorusRetract],
    fun x ↦ funext fun i ↦ by simp [diagonalTorusRetract], fun t w ↦ ?_⟩, fun d hd t ht i ↦ ?_⟩
  · dsimp only [diagonalTorusRetract]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ w hNpos.ne']
  · ext i
    dsimp only [diagonalTorusRetract]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ w hNpos.ne']
    ring
  · dsimp only [diagonalTorusRetract]
    have havg : 0 < (∑ j : Fin N, d j) / (N : ℝ) :=
      div_pos (Finset.sum_pos (fun j _ ↦ hd j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) hNpos
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [havg]
    · have h1t : 0 < (1 - t) * d i := mul_pos (by linarith) (hd i)
      have ht0 : 0 ≤ t * ((∑ j : Fin N, d j) / (N : ℝ)) := mul_nonneg ht.1 havg.le
      linarith

/-- **Full Symmetric-Matrix Cone Deformation Retraction** onto the isotropic well-rounded ray
`{c • I_N | c > 0} ⊆ M_N(ℝ)` (Ash 1977, §2), contracting `H` along
`H(t) = (1 - t) H + t (tr(H) / N) I_N`. -/
noncomputable def symmConeIsotropicRetract (N : ℕ) :
    ConeDeformationRetract (Matrix (Fin N) (Fin N) ℝ) ℝ where
  incl c := c • (1 : Matrix (Fin N) (Fin N) ℝ)
  retract H := H.trace / (N : ℝ)
  homotopy t H := (1 - t) • H + (t * (H.trace / (N : ℝ))) • (1 : Matrix (Fin N) (Fin N) ℝ)

private theorem isWellRoundedGram_one_real {N : ℕ} (hN : 1 ≤ N) :
    IsWellRoundedGram N (1 : Matrix (Fin N) (Fin N) ℝ) 1 := by
  have heval : ∀ v : Fin N → ℤ,
      hermitianNormEval (1 : Matrix (Fin N) (Fin N) ℝ) (intVecCast ℝ v) =
        ∑ j : Fin N, (v j : ℝ) * (v j : ℝ) := fun v ↦ by
    simp [hermitianNormEval, sesqGramEval, intVecCast, dotProduct]
  have hbasis : ∀ i : Fin N,
      Pi.single i (1 : ℤ) ∈ minimalVectorSet (1 : Matrix (Fin N) (Fin N) ℝ) 1 := fun i ↦ by
    refine ⟨fun h0 ↦ by simpa using congrFun h0 i, ?_⟩
    rw [heval, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · exact fun habs ↦ absurd (Finset.mem_univ i) habs
  refine isWellRoundedGram_of_stdBasis ⟨zero_lt_one, fun v hv ↦ ?_,
    ⟨Pi.single ⟨0, by omega⟩ 1, (hbasis ⟨0, by omega⟩).1, (hbasis ⟨0, by omega⟩).2⟩⟩ hbasis
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  have hi₀_sq : (1 : ℝ) ≤ (v i₀ : ℝ) * (v i₀ : ℝ) := by
    have h1 : (1 : ℤ) ≤ v i₀ * v i₀ := by
      rcases (by omega : v i₀ ≤ -1 ∨ 1 ≤ v i₀) with hneg | hpos <;> nlinarith
    exact_mod_cast h1
  rw [heval]
  exact hi₀_sq.trans (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j : ℝ))
    (Finset.mem_univ i₀))

/-- **Full Positive-Definite Cone Retraction Theorem**: for $N \ge 1$,
`symmConeIsotropicRetract N` is a strong deformation retraction on $M_N(\mathbb{R})$ preserving
`Matrix.PosDef` for all $t \in [0, 1]$ and landing at $t = 1$ in `IsWellRoundedGram`. -/
theorem symmConeIsotropicRetract_posDef_and_wellRounded {N : ℕ} (hN : 1 ≤ N) :
    IsStrongDeformationRetract (symmConeIsotropicRetract N) ∧
      ∀ (H : Matrix (Fin N) (Fin N) ℝ), H.PosDef →
        0 < H.trace / (N : ℝ) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ((symmConeIsotropicRetract N).homotopy t H).PosDef) ∧
        IsWellRoundedGram N ((symmConeIsotropicRetract N).homotopy 1 H) (H.trace / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have htr1 : (1 : Matrix (Fin N) (Fin N) ℝ).trace = (N : ℝ) := by simp [Matrix.trace_one]
  refine ⟨⟨fun w ↦ ?_, fun H ↦ ?_, fun H ↦ ?_, fun t w ↦ ?_⟩, fun H hPD ↦ ?_⟩
  · dsimp only [symmConeIsotropicRetract]
    rw [Matrix.trace_smul, htr1, smul_eq_mul, mul_div_cancel_right₀ w hNpos.ne']
  · simp [symmConeIsotropicRetract]
  · simp [symmConeIsotropicRetract]
  · dsimp only [symmConeIsotropicRetract]
    rw [Matrix.trace_smul, htr1, smul_eq_mul, mul_div_cancel_right₀ w hNpos.ne',
      smul_smul, ← add_smul]
    congr 1; ring
  · have havg : 0 < H.trace / (N : ℝ) := div_pos hPD.trace_pos hNpos
    refine ⟨havg, fun t ht ↦ ?_, ?_⟩
    · dsimp only [symmConeIsotropicRetract]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [hPD]
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simpa using Matrix.PosDef.one.smul havg
        · exact (hPD.smul (by linarith)).add (Matrix.PosDef.one.smul (mul_pos ht0 havg))
    · have h1 : (symmConeIsotropicRetract N).homotopy 1 H =
          (H.trace / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        simp [symmConeIsotropicRetract]
      rw [h1]
      simpa using isWellRoundedGram_pos_scale havg (isWellRoundedGram_one_real hN)

/-! ### 3. Ash–Voronoï Spine Dimension and Virtual Cohomological Dimension of `SL_N` and `GL_N` -/

/-- Archimedean place signature $(r_1, r_2)$ of a number field $F$. -/
@[ext]
structure NumberFieldSignature where
  /-- Number $r_1$ of real embeddings of $F$. -/
  r1 : ℕ
  /-- Number $r_2$ of conjugate pairs of complex embeddings of $F$. -/
  r2 : ℕ

/-- Signature $(1, 0)$ of $\mathbb{Q}$. -/
def ratFieldSignature : NumberFieldSignature := ⟨1, 0⟩
/-- Signature $(0, 1)$ of an imaginary quadratic field $\mathbb{Q}(\sqrt{-D})$. -/
def imagQuadSignature : NumberFieldSignature := ⟨0, 1⟩
/-- Signature $(2, 0)$ of a real quadratic field $\mathbb{Q}(\sqrt{D})$. -/
def realQuadSignature : NumberFieldSignature := ⟨2, 0⟩
/-- Degree $[F : \mathbb{Q}] = r_1 + 2 r_2$ of a number field with signature $(r_1, r_2)$. -/
def fieldDegree (sig : NumberFieldSignature) : ℕ := sig.r1 + 2 * sig.r2
/-- Total number $r_1 + r_2$ of archimedean places of $F$. -/
def archPlaceCount (sig : NumberFieldSignature) : ℕ := sig.r1 + sig.r2
/-- Dirichlet unit rank $r_1 + r_2 - 1 = \mathrm{rk}_{\mathbb{Z}}(\mathcal{O}_F^\times)$. -/
def dirichletUnitRank (sig : NumberFieldSignature) : ℕ := sig.r1 + sig.r2 - 1

/-- Symmetric-space dimension $\dim X_N(F) = r_1 (\frac{N(N+1)}{2} - 1) + r_2 (N^2 - 1)$. -/
def slSymmetricSpaceDim (sig : NumberFieldSignature) (N : ℕ) : ℕ :=
  sig.r1 * (N * (N + 1) / 2 - 1) + sig.r2 * (N ^ 2 - 1)

/-- Positive-definite cone homothety quotient dimension $r_1 \frac{N(N+1)}{2} + r_2 N^2 - 1$. -/
def posDefHomothetyDim (sig : NumberFieldSignature) (N : ℕ) : ℕ :=
  sig.r1 * (N * (N + 1) / 2) + sig.r2 * (N ^ 2) - 1

/-- **Ash–Voronoï Spine & $\mathrm{SL}_N(\mathcal{O}_F)$ Virtual Cohomological Dimension**. -/
def ashVoronoiSpineDim (sig : NumberFieldSignature) (N : ℕ) : ℕ :=
  slSymmetricSpaceDim sig N - (N - 1)

/-- **Full $\mathrm{GL}_N(\mathcal{O}_F)$ Well-Rounded Spine & Virtual Cohomological Dimension**. -/
def glVoronoiSpineDim (sig : NumberFieldSignature) (N : ℕ) : ℕ :=
  posDefHomothetyDim sig N - (N - 1)

private theorem tri_num_ge_N {N : ℕ} (hN : 1 ≤ N) :
    N * (N + 1) / 2 - 1 + 1 = N * (N + 1) / 2 ∧ N ≤ N * (N + 1) / 2 := by
  have heven : 2 ∣ N * (N + 1) := by
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  obtain ⟨m, hm⟩ := heven
  have hm_eq : N * (N + 1) / 2 = m := by omega
  have h2N : 2 * N ≤ 2 * m := by
    rw [← hm]
    nlinarith
  omega

/-- Over $\mathbb{Q}$, $\mathrm{vcd}(\mathrm{SL}_N(\mathbb{Z})) = \frac{N(N-1)}{2}$ for $N \ge 1$.
-/
theorem ashVoronoiSpineDim_rat {N : ℕ} (hN : 1 ≤ N) :
    ashVoronoiSpineDim ratFieldSignature N = N * (N - 1) / 2 := by
  dsimp only [ashVoronoiSpineDim, slSymmetricSpaceDim, ratFieldSignature]
  simp only [one_mul, zero_mul, add_zero]
  have h1 : (N - 1) * N + 2 * N = N * (N + 1) := by
    cases N with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  have heven : 2 ∣ (N - 1) * N := by
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k - 1) * k, by ring⟩
    · simp only [Nat.add_sub_cancel]
      exact ⟨k * (2 * k + 1), by ring⟩
  obtain ⟨q, hq⟩ := heven
  have hdiv2 : N * (N - 1) / 2 = q := by
    rw [Nat.mul_comm N (N - 1)]
    omega
  omega

/-- Over any imaginary quadratic field, $\mathrm{vcd}(\mathrm{SL}_N(\mathcal{O}_F)) = N(N - 1)$. -/
theorem ashVoronoiSpineDim_imagQuad {N : ℕ} (hN : 1 ≤ N) :
    ashVoronoiSpineDim imagQuadSignature N = N * (N - 1) := by
  dsimp only [ashVoronoiSpineDim, slSymmetricSpaceDim, imagQuadSignature]
  simp only [zero_mul, zero_add, one_mul]
  cases N with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hsq : (k + 1) ^ 2 = (k + 1) * k + k + 1 := by ring
    omega

/-- Low-rank Ash–Voronoï spine dimensions for $\mathrm{SL}_2$, $\mathrm{SL}_3$, $\mathrm{SL}_4$. -/
theorem ashVoronoiSpineDim_sl2_sl3_sl4 :
    (slSymmetricSpaceDim ratFieldSignature 2 = 2 ∧
      ashVoronoiSpineDim ratFieldSignature 2 = 1) ∧
    (slSymmetricSpaceDim ratFieldSignature 3 = 5 ∧
      ashVoronoiSpineDim ratFieldSignature 3 = 3) ∧
    (ashVoronoiSpineDim ratFieldSignature 4 = 6 ∧
      ashVoronoiSpineDim imagQuadSignature 2 = 2 ∧
      ashVoronoiSpineDim realQuadSignature 2 = 3) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- **Exact Relation Between $\mathrm{GL}_N(\mathcal{O}_F)$ and $\mathrm{SL}_N(\mathcal{O}_F)$
Voronoï Spine Dimensions** ($r_1 + r_2 \ge 1$, $N \ge 2$). -/
theorem glVoronoiSpineDim_eq_ash_add_unitRank {sig : NumberFieldSignature}
    (hsig : 1 ≤ archPlaceCount sig) {N : ℕ} (hN : 2 ≤ N) :
    posDefHomothetyDim sig N = slSymmetricSpaceDim sig N + dirichletUnitRank sig ∧
      glVoronoiSpineDim sig N = ashVoronoiSpineDim sig N + dirichletUnitRank sig ∧
      ashVoronoiSpineDim sig N < slSymmetricSpaceDim sig N := by
  dsimp only [archPlaceCount] at hsig
  have htri := tri_num_ge_N (by omega : 1 ≤ N)
  have hsq : N ≤ N ^ 2 := by nlinarith
  have hsym_ge : N - 1 ≤ slSymmetricSpaceDim sig N := by
    dsimp only [slSymmetricSpaceDim]
    rcases (by omega : 1 ≤ sig.r1 ∨ 1 ≤ sig.r2) with hr1 | hr2
    · exact le_trans (by omega : N - 1 ≤ N * (N + 1) / 2 - 1)
        (le_trans (Nat.le_mul_of_pos_left _ hr1) (Nat.le_add_right _ _))
    · exact le_trans (by omega : N - 1 ≤ N ^ 2 - 1)
        (le_trans (Nat.le_mul_of_pos_left _ hr2) (Nat.le_add_left _ _))
  have hcone : posDefHomothetyDim sig N = slSymmetricSpaceDim sig N + dirichletUnitRank sig := by
    dsimp only [posDefHomothetyDim, slSymmetricSpaceDim, dirichletUnitRank]
    have hA : sig.r1 * (N * (N + 1) / 2) = sig.r1 * (N * (N + 1) / 2 - 1) + sig.r1 := by
      have ht : N * (N + 1) / 2 = (N * (N + 1) / 2 - 1) + 1 := by omega
      conv_lhs => rw [ht]
      ring
    have hB : sig.r2 * (N ^ 2) = sig.r2 * (N ^ 2 - 1) + sig.r2 := by
      have hs : N ^ 2 = (N ^ 2 - 1) + 1 := by omega
      conv_lhs => rw [hs]
      ring
    omega
  refine ⟨hcone, ?_, ?_⟩
  · dsimp only [glVoronoiSpineDim, ashVoronoiSpineDim]
    omega
  · dsimp only [ashVoronoiSpineDim]
    omega

/-! ### 4. Hermite–Minkowski Cell Volume Cap and Minkowski's Finite Subgroup Theorem -/

/-- Lagrange–Gauss reduction conditions $0 < a \le c$ and $|2b| \le a$. -/
@[expose] def GaussReducedBinary (a b c : ℝ) : Prop := 0 < a ∧ a ≤ c ∧ |2 * b| ≤ a

/-- **Lagrange–Gauss–Hermite Rank-$2$ Bound**: $3 a^2 \le 4 (a c - b^2)$ for Gauss-reduced forms. -/
theorem gauss_hermite_rank_two_bound {a b c : ℝ} (hred : GaussReducedBinary a b c) :
    3 * a ^ 2 ≤ 4 * (a * c - b ^ 2) := by
  obtain ⟨_, hac, hb⟩ := hred
  have h1 := abs_le.mp hb
  nlinarith

/-- Exponent parameters $(C, B)$ for Hermite–Minkowski Voronoï cell-orbit bounds. -/
@[ext]
structure VoronoiDiscriminantCap where
  /-- Constant prefactor $C$ in the exponent $C (d N)^B \log(2 |D_F|)$. -/
  constFactor : ℝ
  /-- Degree-rank polynomial exponent $B$ on $(d N)^B$. -/
  degRankExp : ℕ

/-- **Hermite–Minkowski Single-Exponential Voronoï Cell Orbit Bound**. -/
noncomputable def voronoiCellExpBound (P : VoronoiDiscriminantCap) (d N discAbs : ℕ) : ℝ :=
  Real.exp (P.constFactor * ((d * N : ℝ) ^ P.degRankExp) * Real.log (2 * (discAbs : ℝ)))

/-- Explicit formula lemma for `voronoiCellExpBound`. -/
theorem voronoiCellExpBound_eq (P : VoronoiDiscriminantCap) (d N discAbs : ℕ) :
    voronoiCellExpBound P d N discAbs =
      Real.exp (P.constFactor * ((d * N : ℝ) ^ P.degRankExp) * Real.log (2 * (discAbs : ℝ))) := by
  dsimp only [voronoiCellExpBound]

/-- Cardinality $(2H + 1)^{d N^2}$ of the bounded-height integral Gram matrix box. -/
def gramHeightBoxCard (d N H : ℕ) : ℕ := (2 * H + 1) ^ (d * N ^ 2)

/-- Lower bound $1 \le \mathrm{voronoiCellExpBound}$ whenever $C \ge 0$ and $|D_F| \ge 1$. -/
theorem one_le_voronoiCellExpBound {P : VoronoiDiscriminantCap} (hC : 0 ≤ P.constFactor)
    (d N : ℕ) {discAbs : ℕ} (hdisc : 1 ≤ discAbs) :
    1 ≤ voronoiCellExpBound P d N discAbs := by
  rw [voronoiCellExpBound_eq, ← Real.exp_zero, Real.exp_le_exp]
  have hd1 : (1 : ℝ) ≤ (discAbs : ℝ) := Nat.one_le_cast.mpr hdisc
  have hlog : 0 ≤ Real.log (2 * (discAbs : ℝ)) := Real.log_nonneg (by linarith)
  positivity

/-- Monotonicity of `voronoiCellExpBound` in $|D_F| \ge 1$. -/
theorem voronoiCellExpBound_mono_disc {P : VoronoiDiscriminantCap} (hC : 0 ≤ P.constFactor)
    (d N : ℕ) {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) :
    voronoiCellExpBound P d N D₁ ≤ voronoiCellExpBound P d N D₂ := by
  rw [voronoiCellExpBound_eq, voronoiCellExpBound_eq, Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd1 : (1 : ℝ) ≤ (D₁ : ℝ) := Nat.one_le_cast.mpr hD₁
  have hd12 : (D₁ : ℝ) ≤ (D₂ : ℝ) := Nat.cast_le.mpr hD
  exact Real.log_le_log (by linarith) (by linarith)

/-- **Hermite–Minkowski Bounded-Height Voronoï Orbit Cap Theorem**. -/
theorem gramHeightBox_le_voronoiCellExpBound {d N discAbs H K : ℕ}
    (hd : 1 ≤ d) (_hN : 1 ≤ N) (hdisc : 1 ≤ discAbs) (hH : H ≤ (2 * discAbs) ^ K) :
    (gramHeightBoxCard d N H : ℝ) ≤ voronoiCellExpBound ⟨(K + 2 : ℕ), 2⟩ d N discAbs := by
  have h2H1 : 2 * H + 1 ≤ (2 * discAbs) ^ (K + 2) := by
    have hsq : 4 ≤ (2 * discAbs) ^ 2 := by nlinarith
    have hposK : 1 ≤ (2 * discAbs) ^ K := Nat.one_le_pow K (2 * discAbs) (by omega)
    calc 2 * H + 1 ≤ 3 * (2 * discAbs) ^ K := by omega
      _ ≤ (2 * discAbs) ^ 2 * (2 * discAbs) ^ K := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * discAbs) ^ (K + 2) := by rw [← pow_add, Nat.add_comm]
  have hexp_le : (K + 2) * (d * N ^ 2) ≤ (K + 2) * (d * N) ^ 2 := by
    apply Nat.mul_le_mul_left
    have hd2 : d ≤ d ^ 2 := by nlinarith
    calc d * N ^ 2 ≤ d ^ 2 * N ^ 2 := Nat.mul_le_mul_right _ hd2
      _ = (d * N) ^ 2 := by ring
  have hnat_le : gramHeightBoxCard d N H ≤ (2 * discAbs) ^ ((K + 2) * (d * N) ^ 2) :=
    calc (2 * H + 1) ^ (d * N ^ 2)
        ≤ ((2 * discAbs) ^ (K + 2)) ^ (d * N ^ 2) := Nat.pow_le_pow_left h2H1 _
      _ = (2 * discAbs) ^ ((K + 2) * (d * N ^ 2)) := (pow_mul _ _ _).symm
      _ ≤ (2 * discAbs) ^ ((K + 2) * (d * N) ^ 2) := Nat.pow_le_pow_right (by omega) hexp_le
  have hreal_le : (gramHeightBoxCard d N H : ℝ) ≤
      (2 * (discAbs : ℝ)) ^ ((K + 2) * (d * N) ^ 2) := by
    have hcast : (((2 * discAbs) ^ ((K + 2) * (d * N) ^ 2) : ℕ) : ℝ) =
        (2 * (discAbs : ℝ)) ^ ((K + 2) * (d * N) ^ 2) := by
      push_cast
      ring
    exact hcast ▸ Nat.cast_le.mpr hnat_le
  have hd1 : (1 : ℝ) ≤ (discAbs : ℝ) := Nat.one_le_cast.mpr hdisc
  have hrhs_eq : (2 * (discAbs : ℝ)) ^ ((K + 2) * (d * N) ^ 2) =
      voronoiCellExpBound ⟨(K + 2 : ℕ), 2⟩ d N discAbs := by
    rw [voronoiCellExpBound_eq, ← Real.exp_log (pow_pos (by linarith) _), Real.log_pow]
    congr 1
    push_cast
    ring
  exact hrhs_eq ▸ hreal_le

/-- **Minkowski Prime Exponent** $e_p(N) = \sum_{k=0}^N \lfloor N / ((p - 1) p^k) \rfloor$. -/
def minkowskiPrimeExp (N p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (N + 1), N / ((p - 1) * p ^ k)

/-- **Minkowski's Finite Subgroup Constant** $M(N) = \prod_{p \le N+1\text{ prime}} p^{e_p(N)}$. -/
def minkowskiSubgroupCap (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (N + 2)).filter Nat.Prime, p ^ minkowskiPrimeExp N p

/-- Exact low-rank values of Minkowski's constant: $M(1) = 2$, $M(2) = 24$, and $M(3) = 48$. -/
theorem minkowskiSubgroupCap_values :
    minkowskiSubgroupCap 1 = 2 ∧ minkowskiSubgroupCap 2 = 24 ∧ minkowskiSubgroupCap 3 = 48 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [minkowskiSubgroupCap, Finset.prod_filter, Finset.prod_range_succ,
      minkowskiPrimeExp, Finset.sum_range_succ]
  · norm_num [minkowskiSubgroupCap, Finset.prod_filter, Finset.prod_range_succ,
      minkowskiPrimeExp, Finset.sum_range_succ]
  · norm_num [minkowskiSubgroupCap, Finset.prod_filter, Finset.prod_range_succ,
      minkowskiPrimeExp, Finset.sum_range_succ]

/-- Principal mod-$m$ congruence homomorphism $\mathrm{GL}_N(\mathbb{Z}) \to*
\mathrm{GL}_N(\mathbb{Z}/m\mathbb{Z})$. -/
def glModReductionHom (N m : ℕ) :
    Matrix.GeneralLinearGroup (Fin N) ℤ →* Matrix.GeneralLinearGroup (Fin N) (ZMod m) :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m))

private theorem int_eq_zero_of_pow_dvd {z : ℤ} {q : ℕ} (hq : 2 ≤ q)
    (hdvd : ∀ k : ℕ, (q ^ k : ℤ) ∣ z) : z = 0 := by
  by_contra hz
  obtain ⟨c, hc⟩ := hdvd (z.natAbs + 1)
  have habs : q ^ (z.natAbs + 1) ∣ z.natAbs := ⟨c.natAbs, by
    have h1 := congrArg Int.natAbs hc
    rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) habs
  have hlt : z.natAbs < q ^ (z.natAbs + 1) :=
    calc z.natAbs < z.natAbs + 1 := Nat.lt_succ_self _
      _ ≤ 2 ^ (z.natAbs + 1) := le_of_lt (Nat.lt_pow_self (by omega : 1 < 2))
      _ ≤ q ^ (z.natAbs + 1) := Nat.pow_le_pow_left hq _
  omega

private theorem dvd_entry_pow {N : ℕ} {d : ℤ} {A : Matrix (Fin N) (Fin N) ℤ}
    (hd : ∀ i j : Fin N, d ∣ A i j) {m : ℕ} (hm : 1 ≤ m) :
    ∀ i j : Fin N, d ∣ (A ^ m) i j := by
  cases m with
  | zero => omega
  | succ k =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.dvd_sum fun r _ ↦ dvd_mul_of_dvd_left (hd i r) ((A ^ k) r j)

private theorem mul_natCast_eq_zsmul {R : Type*} [Ring R] (M : R) (c : ℕ) :
    M * (c : R) = (c : ℤ) • M := by
  induction c with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, mul_add, mul_one, ih, Nat.cast_succ, add_smul, one_smul]

private theorem mat_mod_three_prime_order_eq_one {N : ℕ} {G A : Matrix (Fin N) (Fin N) ℤ}
    (hG : G = 1 + (3 : ℤ) • A) {p : ℕ} (hp : Nat.Prime p) (hpow : G ^ p = 1) : A = 0 := by
  by_cases hp3 : p = 3
  · subst hp3
    have hcube : (1 + (3 : ℤ) • A) ^ 3 = 1 + (9 : ℤ) • A + (27 : ℤ) • (A * A + A * A * A) := by
      rw [pow_succ, pow_succ, pow_one]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hG, hcube] at hpow
    have hrel : ∀ i j : Fin N, A i j = -(3 : ℤ) * (A * A + A * A * A) i j := fun i j ↦ by
      have hij := congrFun (congrFun hpow i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
      rw [Matrix.add_apply]
      linarith
    have hdvd_all : ∀ k : ℕ, ∀ i j : Fin N, ((3 ^ k : ℕ) : ℤ) ∣ A i j := by
      intro k
      induction k with
      | zero => exact fun _ _ ↦ one_dvd _
      | succ k ih =>
        intro i j
        rw [hrel i j, Matrix.add_apply]
        have h1 : ((3 ^ k : ℕ) : ℤ) ∣ (A * A) i j := by
          rw [Matrix.mul_apply]
          exact Finset.dvd_sum fun r _ ↦ dvd_mul_of_dvd_left (ih i r) (A r j)
        have h2 : ((3 ^ k : ℕ) : ℤ) ∣ (A * A * A) i j := by
          rw [Matrix.mul_apply]
          exact Finset.dvd_sum fun r _ ↦ dvd_mul_of_dvd_right (ih r j) ((A * A) i r)
        obtain ⟨u, hu⟩ := dvd_add h1 h2
        refine ⟨-u, ?_⟩
        rw [hu, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        ring
    ext i j
    exact int_eq_zero_of_pow_dvd (by omega : 2 ≤ 3) fun k ↦ by simpa using hdvd_all k i j
  · have hcop3p : IsCoprime (3 : ℤ) (p : ℤ) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp3 ((Nat.Prime.dvd_iff_eq hp Nat.prime_three.ne_one).mp hdvd)).isCoprime
    have hexp : (1 + (3 : ℤ) • A) ^ p =
        ∑ m ∈ Finset.range (p + 1), (p.choose m : ℤ) • (((3 : ℤ) • A) ^ m) := by
      rw [add_comm, (Commute.one_right ((3 : ℤ) • A)).add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, mul_one, mul_natCast_eq_zsmul]
    have hp_ge2 : 2 ≤ p := hp.two_le
    obtain ⟨q, hq⟩ : ∃ q, p + 1 = 2 + q := ⟨p - 1, by omega⟩
    rw [hG, hexp, hq, Finset.sum_range_add _ 2 q] at hpow
    have hlow : ∑ m ∈ Finset.range 2, (p.choose m : ℤ) • (((3 : ℤ) • A) ^ m) =
        1 + (3 * (p : ℤ)) • A := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_smul,
        Nat.choose_one_right, pow_one, smul_smul]
      congr 2
      ring
    rw [hlow, add_assoc] at hpow
    have htail : (3 * (p : ℤ)) • A +
        ∑ x ∈ Finset.range q, (p.choose (2 + x) : ℤ) • (((3 : ℤ) • A) ^ (2 + x)) = 0 := by
      have hcan := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ ↦ -1 + M) hpow
      simpa [add_assoc] using hcan
    have hdvd_all : ∀ k : ℕ, ∀ i j : Fin N, ((3 ^ k : ℕ) : ℤ) ∣ A i j := by
      intro k
      induction k with
      | zero => exact fun _ _ ↦ one_dvd _
      | succ k ih =>
        intro i j
        have hsum_dvd : ((3 ^ (k + 2) : ℕ) : ℤ) ∣
            (∑ x ∈ Finset.range q,
              (p.choose (2 + x) : ℤ) • (((3 : ℤ) • A) ^ (2 + x))) i j := by
          rw [Matrix.sum_apply]
          refine Finset.dvd_sum fun x _ ↦ ?_
          rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
          apply dvd_mul_of_dvd_right
          have hpow3 : ((3 ^ 2 : ℕ) : ℤ) ∣ (3 : ℤ) ^ (2 + x) := ⟨(3 : ℤ) ^ x, by
            push_cast
            ring⟩
          have hpowA := dvd_entry_pow (fun r s ↦ ih r s) (by omega : 1 ≤ 2 + x) i j
          simpa [pow_add, mul_comm] using mul_dvd_mul hpow3 hpowA
        have hij0 := congrFun (congrFun htail i) j
        simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at hij0
        obtain ⟨w, hw⟩ := hsum_dvd
        have h3w : ((3 ^ (k + 2) : ℕ) : ℤ) * w = 3 * (((3 ^ (k + 1) : ℕ) : ℤ) * w) := by
          push_cast
          ring
        have hcop_pow : IsCoprime (((3 ^ (k + 1) : ℕ) : ℤ)) (p : ℤ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact hcop3p.pow_left
        exact hcop_pow.dvd_of_dvd_mul_left ⟨-w, by linarith⟩
    ext i j
    exact int_eq_zero_of_pow_dvd (by omega : 2 ≤ 3) fun k ↦ by simpa using hdvd_all k i j

/-- **Minkowski's Congruence Torsion-Freeness Theorem** (Minkowski 1887). -/
theorem minkowski_mod_three_ker_torsionFree :
    (∀ {N k : ℕ} {g : Matrix.GeneralLinearGroup (Fin N) ℤ},
        1 ≤ k → glModReductionHom N 3 g = 1 → g ^ k = 1 → g = 1) ∧
      ∀ {N : ℕ}, 1 ≤ N →
        ∃ g : Matrix.GeneralLinearGroup (Fin N) ℤ,
          g ≠ 1 ∧ g ^ 2 = 1 ∧ glModReductionHom N 2 g = 1 := by
  refine ⟨fun {N k g} hk hmod3 hgpow ↦ ?_, fun {N} hN ↦ ?_⟩
  · by_contra hg1
    have hord_pos : 0 < orderOf g :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, by omega, hgpow⟩).orderOf_pos
    have hord_gt1 : 1 < orderOf g := by
      by_contra hle1
      exact hg1 (orderOf_eq_one_iff.mp (by omega))
    let p := (orderOf g).minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ orderOf g := Nat.minFac_dvd (orderOf g)
    let h := g ^ (orderOf g / p)
    have hh_pow : h ^ p = 1 := by
      dsimp only [h]
      rw [← pow_mul, Nat.div_mul_cancel hp_dvd, pow_orderOf_eq_one]
    have hh_ne1 : h ≠ 1 := fun hh1 ↦ by
      have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hord_pos hp_dvd) hp.pos)
        (orderOf_dvd_of_pow_eq_one hh1)
      have hlt := Nat.div_lt_self hord_pos hp.one_lt
      omega
    have hh_mod3 : glModReductionHom N 3 h = 1 := by
      dsimp only [h]
      rw [map_pow, hmod3, one_pow]
    let Hmat : Matrix (Fin N) (Fin N) ℤ := h.val
    let Imat : Matrix (Fin N) (Fin N) ℤ := 1
    have hA_ex : ∃ A : Matrix (Fin N) (Fin N) ℤ, Hmat = 1 + (3 : ℤ) • A := by
      refine ⟨Matrix.of fun i j ↦ (Hmat i j - Imat i j) / 3, ?_⟩
      ext i j
      change Hmat i j = Imat i j + 3 * ((Hmat i j - Imat i j) / 3)
      have hm_mat : (glModReductionHom N 3 h).val = 1 := by rw [hh_mod3, Units.val_one]
      have hij_mod : (Hmat i j : ZMod 3) = (Imat i j : ZMod 3) := by
        have hm := congrFun (congrFun hm_mat i) j
        change (Int.castRingHom (ZMod 3)) (Hmat i j) =
          (1 : Matrix (Fin N) (Fin N) (ZMod 3)) i j at hm
        by_cases hij : i = j
        · subst hij
          simpa [Imat] using hm
        · simpa [Imat, hij] using hm
      have hz : ((Hmat i j - Imat i j : ℤ) : ZMod 3) = 0 := by rw [Int.cast_sub, hij_mod, sub_self]
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (Hmat i j - Imat i j) 3).mp hz
      change Hmat i j - Imat i j = 3 * c at hc
      rw [hc, Int.mul_ediv_cancel_left c (by omega : (3 : ℤ) ≠ 0)]
      linarith
    obtain ⟨A, hA⟩ := hA_ex
    have hh_val_pow : Hmat ^ p = 1 := by
      dsimp only [Hmat]
      rw [← Units.val_pow_eq_pow_val, hh_pow, Units.val_one]
    have hA0 := mat_mod_three_prime_order_eq_one hA hp hh_val_pow
    apply hh_ne1
    apply Units.ext
    change Hmat = 1
    rw [hA, hA0, smul_zero, add_zero]
  · let negId : Matrix.GeneralLinearGroup (Fin N) ℤ :=
      Matrix.GeneralLinearGroup.scalar (Fin N) (-1 : ℤˣ)
    refine ⟨negId, fun h1 ↦ ?_, ?_, ?_⟩
    · have hm_mat : negId.val = 1 := by rw [h1, Units.val_one]
      have h00 := congrFun (congrFun hm_mat ⟨0, by omega⟩) ⟨0, by omega⟩
      simp [negId] at h00
    · rw [sq]
      apply Units.ext
      ext i j
      change (negId.val * negId.val) i j = (1 : Matrix (Fin N) (Fin N) ℤ) i j
      simp [negId]
    · apply Units.ext
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [glModReductionHom, negId]
      · simp [glModReductionHom, negId, hij]

/-- Every finite subgroup $H \le \mathrm{GL}_N(\mathbb{Z})$ injects into
$\mathrm{GL}_N(\mathbb{Z}/3\mathbb{Z})$. -/
theorem finiteSubgroup_injective_mod_three {N : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℤ)) [Finite H] :
    Function.Injective (fun x : H ↦ glModReductionHom N 3 x.1) := by
  intro x y hxy
  dsimp only at hxy
  apply Subtype.ext
  have hquot_mod : glModReductionHom N 3 (x.1 * y.1⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hfin : IsOfFinOrder (⟨x.1 * y.1⁻¹, H.mul_mem x.2 (H.inv_mem y.2)⟩ : H) :=
    isOfFinOrder_of_finite _
  obtain ⟨k, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  exact mul_inv_eq_one.mp
    (minkowski_mod_three_ker_torsionFree.1 hk_pos hquot_mod (congrArg Subtype.val hk_pow))

/-! ### 5. Closed Ground Models (`ℤ^2`, Hexagonal `A_2`, `A_3`/`D_3`) and `diag(1, 4)` Sharpness -/

/-- Standard Euclidean square Gram matrix $I_2$ on $\mathbb{Z}^2$. -/
def squareGramZ2 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, 1]]
/-- Hexagonal root-lattice Gram matrix $A_2$ of determinant $3$. -/
def hexagonalGramA2 : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 2]]
/-- Face-centered cubic root-lattice Gram matrix $A_3$ on $\mathbb{Z}^3$ of determinant $4$. -/
def rootGramA3 : Matrix (Fin 3) (Fin 3) ℤ := ![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]]
/-- Anisotropic diagonal Gram matrix $\mathrm{diag}(1, 4)$ on $\mathbb{Z}^2$. -/
def anisotropicGram14 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, 4]]
/-- The $4$ minimal vectors $\{\pm(1,0), \pm(0,1)\}$ of $\mathbb{Z}^2$. -/
def squareMinVecFinset : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
/-- The $6$ minimal vectors $\{\pm(1,0), \pm(0,1), \pm(1,-1)\}$ of $A_2$. -/
def hexagonalMinVecFinset : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]}
/-- The $12$ minimal vectors of the $A_3 \cong D_3$ root lattice. -/
def rootMinVecFinsetA3 : Finset (Fin 3 → ℤ) :=
  {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
   ![1, -1, 0], ![-1, 1, 0], ![1, 0, -1], ![-1, 0, 1], ![0, 1, -1], ![0, -1, 1]}

private def mkGL2Int (a b c d ia ib ic id_ : ℤ)
    (h1 : Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![ia, ib], ![ic, id_]] = 1)
    (h2 : Matrix.of ![![ia, ib], ![ic, id_]] * Matrix.of ![![a, b], ![c, d]] = 1) :
    Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨![![a, b], ![c, d]], ![![ia, ib], ![ic, id_]], h1, h2⟩

private theorem mat2_eq_of_entries {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i
  · interval_cases j
    · exact h00
    · exact h01
  · interval_cases j
    · exact h10
    · exact h11

private theorem mat2_mul_eq_one {a b c d ia ib ic id_ : ℤ}
    (h00 : a * ia + b * ic = 1) (h01 : a * ib + b * id_ = 0)
    (h10 : c * ia + d * ic = 0) (h11 : c * ib + d * id_ = 1) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![ia, ib], ![ic, id_]] = 1 :=
  mat2_eq_of_entries
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11)

/-- Quarter-turn generator $S \in \mathrm{GL}_2(\mathbb{Z})$ of order $4$. -/
def rotFourGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  mkGL2Int 0 (-1) 1 0 0 1 (-1) 0
    (mat2_mul_eq_one (by ring) (by ring) (by ring) (by ring))
    (mat2_mul_eq_one (by ring) (by ring) (by ring) (by ring))

/-- Coordinate-swap reflection $T \in \mathrm{GL}_2(\mathbb{Z})$ of order $2$. -/
def swapReflGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  mkGL2Int 0 1 1 0 0 1 1 0
    (mat2_mul_eq_one (by ring) (by ring) (by ring) (by ring))
    (mat2_mul_eq_one (by ring) (by ring) (by ring) (by ring))

/-- Order-$6$ hexagonal rotation $U \in \mathrm{GL}_2(\mathbb{Z})$ preserving $A_2$. -/
def rotSixGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  mkGL2Int 0 (-1) 1 1 1 1 (-1) 0
    (mat2_mul_eq_one (by ring) (by ring) (by ring) (by ring))
    (mat2_mul_eq_one (by ring) (by ring) (by ring) (by ring))

/-- Explicit $8$-element dihedral automorphism group $\mathrm{Aut}(\mathbb{Z}^2) = D_4$. -/
def squareAutFinset : Finset (Matrix.GeneralLinearGroup (Fin 2) ℤ) :=
  (Finset.range 4).image (fun k ↦ rotFourGL2 ^ k) ∪
    (Finset.range 4).image (fun k ↦ swapReflGL2 * rotFourGL2 ^ k)

/-- Explicit $12$-element dihedral automorphism group $\mathrm{Aut}(A_2) = D_6$. -/
def hexagonalAutFinset : Finset (Matrix.GeneralLinearGroup (Fin 2) ℤ) :=
  (Finset.range 6).image (fun k ↦ rotSixGL2 ^ k) ∪
    (Finset.range 6).image (fun k ↦ swapReflGL2 * rotSixGL2 ^ k)

private theorem norm_squareGramZ2 (v : Fin 2 → ℤ) :
    hermitianNormEval squareGramZ2 (intVecCast ℤ v) = v 0 ^ 2 + v 1 ^ 2 := by
  simp only [hermitianNormEval, sesqGramEval, intVecCast, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Pi.star_apply, star_trivial, Int.cast_id]
  change v 0 * (1 * v 0 + 0 * v 1) + v 1 * (0 * v 0 + 1 * v 1) = v 0 ^ 2 + v 1 ^ 2
  ring

private theorem norm_hexagonalGramA2 (v : Fin 2 → ℤ) :
    hermitianNormEval hexagonalGramA2 (intVecCast ℤ v) =
      v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 := by
  simp only [hermitianNormEval, sesqGramEval, intVecCast, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Pi.star_apply, star_trivial, Int.cast_id]
  change v 0 * (2 * v 0 + 1 * v 1) + v 1 * (1 * v 0 + 2 * v 1) =
    v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2
  ring

private theorem norm_rootGramA3 (v : Fin 3 → ℤ) :
    hermitianNormEval rootGramA3 (intVecCast ℤ v) =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + (v 0 + v 1 + v 2) ^ 2 := by
  simp only [hermitianNormEval, sesqGramEval, intVecCast, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Pi.star_apply, star_trivial, Int.cast_id]
  change v 0 * (2 * v 0 + 1 * v 1 + 1 * v 2) + v 1 * (1 * v 0 + 2 * v 1 + 1 * v 2) +
    v 2 * (1 * v 0 + 1 * v 1 + 2 * v 2) = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + (v 0 + v 1 + v 2) ^ 2
  ring

private theorem norm_anisotropicGram14 (v : Fin 2 → ℤ) :
    hermitianNormEval anisotropicGram14 (intVecCast ℤ v) = v 0 ^ 2 + 4 * v 1 ^ 2 := by
  simp only [hermitianNormEval, sesqGramEval, intVecCast, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Pi.star_apply, star_trivial, Int.cast_id]
  change v 0 * (1 * v 0 + 0 * v 1) + v 1 * (0 * v 0 + 4 * v 1) = v 0 ^ 2 + 4 * v 1 ^ 2
  ring

private theorem eq_zero_of_sq_le_zero {x : ℤ} (hx : x ^ 2 ≤ 0) : x = 0 :=
  sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x))

private theorem fin2_eq_pair {v : Fin 2 → ℤ} {a b : ℤ} (h0 : v 0 = a) (h1 : v 1 = b) :
    v = ![a, b] := by
  ext ⟨i, hi⟩
  interval_cases i
  · exact h0
  · exact h1

private theorem fin2_eq_zero {v : Fin 2 → ℤ} (h0 : v 0 = 0) (h1 : v 1 = 0) : v = 0 := by
  ext ⟨i, hi⟩
  interval_cases i
  · exact h0
  · exact h1

private theorem fin3_eq_triple {v : Fin 3 → ℤ} {a b c : ℤ}
    (h0 : v 0 = a) (h1 : v 1 = b) (h2 : v 2 = c) : v = ![a, b, c] := by
  ext ⟨i, hi⟩
  interval_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem fin3_eq_zero {v : Fin 3 → ℤ} (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) :
    v = 0 := by
  ext ⟨i, hi⟩
  interval_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem vec_ne_zero_of_coord {N : ℕ} {v : Fin N → ℤ} (i : Fin N) (hi : v i ≠ 0) :
    v ≠ 0 := fun h ↦ hi (congrFun h i)

private theorem int_trichotomy_of_sq_le_two {x : ℤ} (hx : x ^ 2 ≤ 2) :
    x = -1 ∨ x = 0 ∨ x = 1 := by
  have h1 : -1 ≤ x := by nlinarith
  have h2 : x ≤ 1 := by nlinarith
  omega

private def gl2ColCode (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) : ℤ :=
  3 * g.val 0 0 + g.val 1 0

private theorem gramCongruence_pow_fix {N : ℕ} {g H : Matrix (Fin N) (Fin N) ℤ}
    (hg : gramCongruence g H = H) (k : ℕ) : gramCongruence (g ^ k) H = H := by
  induction k with
  | zero => exact gramCongruence_one H
  | succ k ih => rw [pow_succ, gramCongruence_mul, ih, hg]

private theorem dihedral_coset_disjoint {g : Matrix.GeneralLinearGroup (Fin 2) ℤ}
    (hg_det : g.val.det = 1) (n : ℕ) :
    Disjoint ((Finset.range n).image (fun k ↦ g ^ k))
      ((Finset.range n).image (fun k ↦ swapReflGL2 * g ^ k)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
  have hsw : swapReflGL2.val.det = -1 := (Matrix.det_fin_two _).trans rfl
  have hdet1 : (g ^ a).val.det = 1 := by
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow, hg_det, one_pow]
  have hdet2 : (swapReflGL2 * g ^ b).val.det = -1 := by
    rw [Units.val_mul, Matrix.det_mul, Units.val_pow_eq_pow_val, Matrix.det_pow,
      hsw, hg_det, one_pow, mul_one]
  rw [hb] at hdet2
  omega

private theorem card_eq_of_list_codes {α : Type*}
    (S : Finset α) (L : List α) (f : α → ℤ)
    (hLS : ∀ x ∈ L, x ∈ S) (hSL : ∀ x ∈ S, x ∈ L)
    (hnodup : (L.map f).Nodup) : S.card = L.length := by
  classical
  have hsub_img : (L.map f).toFinset ⊆ S.image f := fun z hz ↦ by
    obtain ⟨x, hxL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact Finset.mem_image.mpr ⟨x, hLS x hxL, rfl⟩
  have hge : L.length ≤ S.card := by
    have hc : (L.map f).toFinset.card = L.length :=
      (List.toFinset_card_of_nodup hnodup).trans (List.length_map f)
    exact hc ▸ le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
  have hle : S.card ≤ L.length :=
    le_trans (Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (hSL x hx))
      (List.toFinset_card_le L)
  exact le_antisymm hle hge

private theorem dihedral_union_card {g : Matrix.GeneralLinearGroup (Fin 2) ℤ} {n : ℕ}
    (hg_det : g.val.det = 1) (hR : ((Finset.range n).image (fun k ↦ g ^ k)).card = n) :
    ((Finset.range n).image (fun k ↦ g ^ k) ∪
      (Finset.range n).image (fun k ↦ swapReflGL2 * g ^ k)).card = n + n := by
  have heq : (Finset.range n).image (fun k ↦ swapReflGL2 * g ^ k) =
      ((Finset.range n).image (fun k ↦ g ^ k)).image (fun x ↦ swapReflGL2 * x) := by
    rw [Finset.image_image]
    rfl
  rw [Finset.card_union_of_disjoint (dihedral_coset_disjoint hg_det n), hR, heq,
    Finset.card_image_of_injective _ (mul_right_injective swapReflGL2), hR]

/-- **Closed Ground Verification for the Square Lattice $\mathbb{Z}^2$**. -/
theorem square_lattice_wellRounded_ground :
    IsWellRoundedGram 2 squareGramZ2 1 ∧
      ((squareMinVecFinset : Set (Fin 2 → ℤ)) = minimalVectorSet squareGramZ2 1 ∧
        squareMinVecFinset.card = 4) ∧
      (squareAutFinset.card = 8 ∧ squareAutFinset.card ∣ minkowskiSubgroupCap 2 ∧
        ∀ γ ∈ squareAutFinset, gramCongruence γ.val squareGramZ2 = squareGramZ2) := by
  have hmin : AttainsLatticeMinimum squareGramZ2 1 := by
    refine ⟨by omega, fun v hv ↦ ?_, ⟨![1, 0], vec_ne_zero_of_coord 0 (by norm_num), ?_⟩⟩
    · rw [norm_squareGramZ2]
      by_contra hlt
      exact hv (fin2_eq_zero (eq_zero_of_sq_le_zero (by linarith [sq_nonneg (v 1)]))
        (eq_zero_of_sq_le_zero (by linarith [sq_nonneg (v 0)])))
    · rw [norm_squareGramZ2]
      norm_num
  have hwr : IsWellRoundedGram 2 squareGramZ2 1 := by
    refine isWellRoundedGram_of_stdBasis hmin fun ⟨i, hi⟩ ↦ ?_
    interval_cases i
    · exact ⟨vec_ne_zero_of_coord 0 (by simp), by simp [norm_squareGramZ2]⟩
    · exact ⟨vec_ne_zero_of_coord 1 (by simp), by simp [norm_squareGramZ2]⟩
  have hset : (squareMinVecFinset : Set (Fin 2 → ℤ)) = minimalVectorSet squareGramZ2 1 := by
    ext v
    change v ∈ (squareMinVecFinset : Set (Fin 2 → ℤ)) ↔
      (v ≠ 0 ∧ hermitianNormEval squareGramZ2 (intVecCast ℤ v) = 1)
    rw [Finset.mem_coe, norm_squareGramZ2]
    refine ⟨fun hv ↦ ?_, fun ⟨_, hnorm⟩ ↦ ?_⟩
    · simp only [squareMinVecFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 1 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 1 (by norm_num), by norm_num⟩
    · by_cases hx0 : v 0 = 0
      · have hy_sq : v 1 ^ 2 = 1 := by
          rw [hx0] at hnorm
          linarith
        rcases sq_eq_one_iff.mp hy_sq with hy1 | hym1
        · exact (fin2_eq_pair hx0 hy1).symm ▸ by simp [squareMinVecFinset]
        · exact (fin2_eq_pair hx0 hym1).symm ▸ by simp [squareMinVecFinset]
      · have hxpos : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hx0
        have hy0 : v 1 = 0 := eq_zero_of_sq_le_zero (by omega)
        have hx_sq : v 0 ^ 2 = 1 := by
          rw [hy0] at hnorm
          linarith
        rcases sq_eq_one_iff.mp hx_sq with hx1 | hxm1
        · exact (fin2_eq_pair hx1 hy0).symm ▸ by simp [squareMinVecFinset]
        · exact (fin2_eq_pair hxm1 hy0).symm ▸ by simp [squareMinVecFinset]
  have hcard4 : squareMinVecFinset.card = 4 :=
    card_eq_of_list_codes squareMinVecFinset [![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
      (fun u ↦ 3 * u 0 + u 1) (by simp [squareMinVecFinset]) (by simp [squareMinVecFinset])
      (by simp)
  have hR4_card : ((Finset.range 4).image (fun k ↦ rotFourGL2 ^ k)).card = 4 :=
    card_eq_of_list_codes _ [rotFourGL2 ^ 0, rotFourGL2 ^ 1, rotFourGL2 ^ 2, rotFourGL2 ^ 3]
      gl2ColCode
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_image, Finset.mem_range]
          rintro _ (rfl | rfl | rfl | rfl)
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩)
      (by intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at hk
          interval_cases k <;> simp)
      (by have hm : ([rotFourGL2 ^ 0, rotFourGL2 ^ 1, rotFourGL2 ^ 2,
            rotFourGL2 ^ 3].map gl2ColCode) = [3, 1, -3, -1] := rfl
          rw [hm]
          simp)
  have hcard8 : squareAutFinset.card = 8 :=
    dihedral_union_card ((Matrix.det_fin_two _).trans rfl) hR4_card
  have hdvd24 : squareAutFinset.card ∣ minkowskiSubgroupCap 2 := by
    rw [hcard8, minkowskiSubgroupCap_values.2.1]
    exact ⟨3, rfl⟩
  have hpres : ∀ γ ∈ squareAutFinset, gramCongruence γ.val squareGramZ2 = squareGramZ2 := by
    intro γ hγ
    simp only [squareAutFinset, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hγ
    have hrot : gramCongruence rotFourGL2.val squareGramZ2 = squareGramZ2 :=
      mat2_eq_of_entries rfl rfl rfl rfl
    have hsw : gramCongruence swapReflGL2.val squareGramZ2 = squareGramZ2 :=
      mat2_eq_of_entries rfl rfl rfl rfl
    rcases hγ with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · rw [Units.val_pow_eq_pow_val]
      exact gramCongruence_pow_fix hrot k
    · rw [Units.val_mul, Units.val_pow_eq_pow_val, gramCongruence_mul, hsw]
      exact gramCongruence_pow_fix hrot k
  exact ⟨hwr, ⟨hset, hcard4⟩, ⟨hcard8, hdvd24, hpres⟩⟩

private theorem hex_coords_mem {a b : ℤ} (hnorm : a ^ 2 + b ^ 2 + (a + b) ^ 2 = 2) :
    ![a, b] ∈ hexagonalMinVecFinset := by
  rcases int_trichotomy_of_sq_le_two (by nlinarith [sq_nonneg b, sq_nonneg (a + b)] : a ^ 2 ≤ 2)
    with rfl | rfl | rfl
  · rcases int_trichotomy_of_sq_le_two
      (by nlinarith [sq_nonneg (-1 + b)] : b ^ 2 ≤ 2) with rfl | rfl | rfl
    · omega
    · simp [hexagonalMinVecFinset]
    · simp [hexagonalMinVecFinset]
  · rcases sq_eq_one_iff.mp (by linarith : b ^ 2 = 1) with rfl | rfl
    · simp [hexagonalMinVecFinset]
    · simp [hexagonalMinVecFinset]
  · rcases int_trichotomy_of_sq_le_two
      (by nlinarith [sq_nonneg (1 + b)] : b ^ 2 ≤ 2) with rfl | rfl | rfl
    · simp [hexagonalMinVecFinset]
    · simp [hexagonalMinVecFinset]
    · omega

/-- **Closed Ground Verification for the Hexagonal Root Lattice $A_2$**. -/
theorem hexagonal_a2_wellRounded_ground :
    (IsWellRoundedGram 2 hexagonalGramA2 2 ∧ hexagonalGramA2.det = 3) ∧
      ((hexagonalMinVecFinset : Set (Fin 2 → ℤ)) = minimalVectorSet hexagonalGramA2 2 ∧
        hexagonalMinVecFinset.card = 6) ∧
      (hexagonalAutFinset.card = 12 ∧
        hexagonalAutFinset.card ∣ minkowskiSubgroupCap 2 ∧
        ∀ γ ∈ hexagonalAutFinset, gramCongruence γ.val hexagonalGramA2 = hexagonalGramA2) := by
  have hmin : AttainsLatticeMinimum hexagonalGramA2 2 := by
    refine ⟨by omega, fun v hv ↦ ?_, ⟨![1, 0], vec_ne_zero_of_coord 0 (by norm_num), ?_⟩⟩
    · rw [norm_hexagonalGramA2]
      by_contra hlt
      have hev : v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 =
          2 * (v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2) := by ring
      have hnn : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 := by positivity
      have hz0 : v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 = 0 := by omega
      exact hv (fin2_eq_zero
        (eq_zero_of_sq_le_zero (by linarith [sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]))
        (eq_zero_of_sq_le_zero (by linarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)])))
    · rw [norm_hexagonalGramA2]
      norm_num
  have hwr : IsWellRoundedGram 2 hexagonalGramA2 2 := by
    refine isWellRoundedGram_of_stdBasis hmin fun ⟨i, hi⟩ ↦ ?_
    interval_cases i
    · exact ⟨vec_ne_zero_of_coord 0 (by simp), by simp [norm_hexagonalGramA2]⟩
    · exact ⟨vec_ne_zero_of_coord 1 (by simp), by simp [norm_hexagonalGramA2]⟩
  have hset : (hexagonalMinVecFinset : Set (Fin 2 → ℤ)) = minimalVectorSet hexagonalGramA2 2 := by
    ext v
    change v ∈ (hexagonalMinVecFinset : Set (Fin 2 → ℤ)) ↔
      (v ≠ 0 ∧ hermitianNormEval hexagonalGramA2 (intVecCast ℤ v) = 2)
    rw [Finset.mem_coe, norm_hexagonalGramA2]
    refine ⟨fun hv ↦ ?_, fun ⟨_, hnorm⟩ ↦ ?_⟩
    · simp only [hexagonalMinVecFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 1 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 1 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
    · rw [fin2_eq_pair (a := v 0) (b := v 1) rfl rfl]
      exact hex_coords_mem hnorm
  have hcard6 : hexagonalMinVecFinset.card = 6 :=
    card_eq_of_list_codes hexagonalMinVecFinset
      [![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]] (fun u ↦ 3 * u 0 + u 1)
      (by simp [hexagonalMinVecFinset]) (by simp [hexagonalMinVecFinset]) (by simp)
  have hR6_card : ((Finset.range 6).image (fun k ↦ rotSixGL2 ^ k)).card = 6 :=
    card_eq_of_list_codes _
      [rotSixGL2 ^ 0, rotSixGL2 ^ 1, rotSixGL2 ^ 2, rotSixGL2 ^ 3, rotSixGL2 ^ 4, rotSixGL2 ^ 5]
      gl2ColCode
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_image, Finset.mem_range]
          rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨4, by omega, rfl⟩
          · exact ⟨5, by omega, rfl⟩)
      (by intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at hk
          interval_cases k <;> simp)
      (by have hm : ([rotSixGL2 ^ 0, rotSixGL2 ^ 1, rotSixGL2 ^ 2, rotSixGL2 ^ 3,
            rotSixGL2 ^ 4, rotSixGL2 ^ 5].map gl2ColCode) = [3, 1, -2, -3, -1, 2] := rfl
          rw [hm]
          simp)
  have hcard12 : hexagonalAutFinset.card = 12 :=
    dihedral_union_card ((Matrix.det_fin_two _).trans rfl) hR6_card
  have hdvd24 : hexagonalAutFinset.card ∣ minkowskiSubgroupCap 2 := by
    rw [hcard12, minkowskiSubgroupCap_values.2.1]
    exact ⟨2, rfl⟩
  have hpres6 : ∀ γ ∈ hexagonalAutFinset,
      gramCongruence γ.val hexagonalGramA2 = hexagonalGramA2 := by
    intro γ hγ
    simp only [hexagonalAutFinset, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hγ
    have hrot : gramCongruence rotSixGL2.val hexagonalGramA2 = hexagonalGramA2 :=
      mat2_eq_of_entries rfl rfl rfl rfl
    have hsw : gramCongruence swapReflGL2.val hexagonalGramA2 = hexagonalGramA2 :=
      mat2_eq_of_entries rfl rfl rfl rfl
    rcases hγ with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · rw [Units.val_pow_eq_pow_val]
      exact gramCongruence_pow_fix hrot k
    · rw [Units.val_mul, Units.val_pow_eq_pow_val, gramCongruence_mul, hsw]
      exact gramCongruence_pow_fix hrot k
  exact ⟨⟨hwr, (Matrix.det_fin_two _).trans rfl⟩, ⟨hset, hcard6⟩, ⟨hcard12, hdvd24, hpres6⟩⟩

private theorem a3_unit_slice {b c : ℤ} (h : b ^ 2 + c ^ 2 + (1 + b + c) ^ 2 = 1) :
    (b = 0 ∧ c = 0) ∨ (b = -1 ∧ c = 0) ∨ (b = 0 ∧ c = -1) := by
  by_cases hb0 : b = 0
  · subst hb0
    by_cases hc0 : c = 0
    · exact Or.inl ⟨rfl, hc0⟩
    · have hcpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
      have h1c : 1 + c = 0 := eq_zero_of_sq_le_zero (by linarith)
      exact Or.inr (Or.inr ⟨rfl, by omega⟩)
  · have hbpos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
    have hc0 : c = 0 := eq_zero_of_sq_le_zero (by linarith [sq_nonneg (1 + b + c)])
    subst hc0
    have h1b : 1 + b = 0 := eq_zero_of_sq_le_zero (by linarith)
    exact Or.inr (Or.inl ⟨by omega, rfl⟩)

/-- **Closed Ground Verification for the Rank-$3$ Root Lattice $A_3 \cong D_3$**. -/
theorem root_a3_wellRounded_ground :
    IsWellRoundedGram 3 rootGramA3 2 ∧ rootGramA3.det = 4 ∧
      ((rootMinVecFinsetA3 : Set (Fin 3 → ℤ)) = minimalVectorSet rootGramA3 2 ∧
        rootMinVecFinsetA3.card = 12) := by
  have hmin : AttainsLatticeMinimum rootGramA3 2 := by
    refine ⟨by omega, fun v hv ↦ ?_, ⟨![1, 0, 0], vec_ne_zero_of_coord 0 (by norm_num), ?_⟩⟩
    · rw [norm_rootGramA3]
      by_contra hlt
      have hev : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + (v 0 + v 1 + v 2) ^ 2 =
          2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 0 * v 1 + v 0 * v 2 + v 1 * v 2) := by ring
      have hs0 := sq_nonneg (v 0)
      have hs1 := sq_nonneg (v 1)
      have hs2 := sq_nonneg (v 2)
      have hss := sq_nonneg (v 0 + v 1 + v 2)
      have hz0 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + (v 0 + v 1 + v 2) ^ 2 = 0 := by omega
      exact hv (fin3_eq_zero (eq_zero_of_sq_le_zero (by linarith))
        (eq_zero_of_sq_le_zero (by linarith)) (eq_zero_of_sq_le_zero (by linarith)))
    · rw [norm_rootGramA3]
      norm_num
  have hwr : IsWellRoundedGram 3 rootGramA3 2 := by
    refine isWellRoundedGram_of_stdBasis hmin fun ⟨i, hi⟩ ↦ ?_
    interval_cases i
    · exact ⟨vec_ne_zero_of_coord 0 (by simp), by simp [norm_rootGramA3]⟩
    · exact ⟨vec_ne_zero_of_coord 1 (by simp), by simp [norm_rootGramA3]⟩
    · exact ⟨vec_ne_zero_of_coord 2 (by simp), by simp [norm_rootGramA3]⟩
  have hset : (rootMinVecFinsetA3 : Set (Fin 3 → ℤ)) = minimalVectorSet rootGramA3 2 := by
    ext v
    change v ∈ (rootMinVecFinsetA3 : Set (Fin 3 → ℤ)) ↔
      (v ≠ 0 ∧ hermitianNormEval rootGramA3 (intVecCast ℤ v) = 2)
    rw [Finset.mem_coe, norm_rootGramA3]
    refine ⟨fun hv ↦ ?_, fun ⟨_, hnorm⟩ ↦ ?_⟩
    · simp only [rootMinVecFinsetA3, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 1 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 1 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 2 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 2 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 1 (by norm_num), by norm_num⟩
      · exact ⟨vec_ne_zero_of_coord 1 (by norm_num), by norm_num⟩
    · have hx2 : v 0 ^ 2 ≤ 2 := by
        nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 0 + v 1 + v 2)]
      rcases int_trichotomy_of_sq_le_two hx2 with hx | hx | hx
      · have hslice : (-v 1) ^ 2 + (-v 2) ^ 2 + (1 + (-v 1) + (-v 2)) ^ 2 = 1 := by
          rw [hx] at hnorm
          linarith
        rcases a3_unit_slice hslice with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩
        · exact (fin3_eq_triple hx (by omega : v 1 = 0) (by omega : v 2 = 0)).symm ▸
            by simp [rootMinVecFinsetA3]
        · exact (fin3_eq_triple hx (by omega : v 1 = 1) (by omega : v 2 = 0)).symm ▸
            by simp [rootMinVecFinsetA3]
        · exact (fin3_eq_triple hx (by omega : v 1 = 0) (by omega : v 2 = 1)).symm ▸
            by simp [rootMinVecFinsetA3]
      · have hhex : ![v 1, v 2] ∈ hexagonalMinVecFinset := hex_coords_mem (by
          rw [hx] at hnorm
          linarith)
        simp only [hexagonalMinVecFinset, Finset.mem_insert, Finset.mem_singleton] at hhex
        rcases hhex with hbc | hbc | hbc | hbc | hbc | hbc <;>
          exact (fin3_eq_triple hx (congrFun hbc 0) (congrFun hbc 1)).symm ▸
            by simp [rootMinVecFinsetA3]
      · have hslice : v 1 ^ 2 + v 2 ^ 2 + (1 + v 1 + v 2) ^ 2 = 1 := by
          rw [hx] at hnorm
          linarith
        rcases a3_unit_slice hslice with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ <;>
          exact (fin3_eq_triple hx hb hc).symm ▸ by simp [rootMinVecFinsetA3]
  have hcard12 : rootMinVecFinsetA3.card = 12 :=
    card_eq_of_list_codes rootMinVecFinsetA3
      [![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
       ![1, -1, 0], ![-1, 1, 0], ![1, 0, -1], ![-1, 0, 1], ![0, 1, -1], ![0, -1, 1]]
      (fun u ↦ 9 * u 0 + 3 * u 1 + u 2) (by simp [rootMinVecFinsetA3])
      (by simp [rootMinVecFinsetA3]) (by simp)
  exact ⟨hwr, (Matrix.det_fin_three _).trans rfl, ⟨hset, hcard12⟩⟩

/-- **Sharpness Counterexample ($\mathrm{diag}(1, 4)$ Non-Well-Rounded Positive-Definite Form)**. -/
theorem anisotropic_diag14_not_wellRounded_sharpness :
    AttainsLatticeMinimum anisotropicGram14 1 ∧
      minimalVectorSet anisotropicGram14 1 = {![1, 0], ![-1, 0]} ∧
      (Module.finrank ℚ (minimalRationalSpan 2 (minimalVectorSet anisotropicGram14 1)) = 1 ∧
        ![0, (1 : ℚ)] ∉ minimalRationalSpan 2 (minimalVectorSet anisotropicGram14 1) ∧
        ¬ IsWellRoundedGram 2 anisotropicGram14 1) := by
  have hmin : AttainsLatticeMinimum anisotropicGram14 1 := by
    refine ⟨by omega, fun v hv ↦ ?_, ⟨![1, 0], vec_ne_zero_of_coord 0 (by norm_num), ?_⟩⟩
    · rw [norm_anisotropicGram14]
      by_contra hlt
      exact hv (fin2_eq_zero (eq_zero_of_sq_le_zero (by linarith [sq_nonneg (v 1)]))
        (eq_zero_of_sq_le_zero (by linarith [sq_nonneg (v 0)])))
    · rw [norm_anisotropicGram14]
      norm_num
  have hset : minimalVectorSet anisotropicGram14 1 = {![1, 0], ![-1, 0]} := by
    ext v
    change (v ≠ 0 ∧ hermitianNormEval anisotropicGram14 (intVecCast ℤ v) = 1) ↔
      (v = ![1, 0] ∨ v = ![-1, 0])
    rw [norm_anisotropicGram14]
    refine ⟨fun ⟨_, hnorm⟩ ↦ ?_, ?_⟩
    · have hv1 : v 1 = 0 := eq_zero_of_sq_le_zero (by linarith [sq_nonneg (v 0)])
      rw [hv1] at hnorm
      rcases sq_eq_one_iff.mp (by linarith : v 0 ^ 2 = 1) with hx1 | hxm1
      · exact Or.inl (fin2_eq_pair hx1 hv1)
      · exact Or.inr (fin2_eq_pair hxm1 hv1)
    · rintro (rfl | rfl) <;> exact ⟨vec_ne_zero_of_coord 0 (by norm_num), by norm_num⟩
  let e0Q : Fin 2 → ℚ := ![1, 0]
  have hcast_pos : intVecCast ℚ (![1, 0] : Fin 2 → ℤ) = e0Q := by
    ext ⟨i, hi⟩
    interval_cases i <;> simp [intVecCast, e0Q]
  have hspan_eq : minimalRationalSpan 2 (minimalVectorSet anisotropicGram14 1) =
      Submodule.span ℚ {e0Q} := by
    rw [hset]
    dsimp only [minimalRationalSpan]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl | rfl, rfl⟩
      · rw [hcast_pos]
        exact Submodule.subset_span (Set.mem_singleton e0Q)
      · have hneg : intVecCast ℚ (![-1, 0] : Fin 2 → ℤ) = -e0Q := by
          ext ⟨i, hi⟩
          interval_cases i <;> simp [intVecCast, e0Q]
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton e0Q))
    · rw [Submodule.span_le, Set.singleton_subset_iff, ← hcast_pos]
      exact Submodule.subset_span ⟨![1, 0], Or.inl rfl, rfl⟩
  have he0_ne : e0Q ≠ 0 := fun h0 ↦ by
    have hv := congrFun h0 0
    norm_num [e0Q] at hv
  have hnot_mem : ![0, (1 : ℚ)] ∉ minimalRationalSpan 2 (minimalVectorSet anisotropicGram14 1) := by
    rw [hspan_eq, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h1 := congrFun hc 1
    simp [e0Q] at h1
  exact ⟨hmin, hset, ⟨hspan_eq ▸ finrank_span_singleton he0_ne,
    hnot_mem, fun ⟨_, htop⟩ ↦ hnot_mem (htop ▸ Submodule.mem_top)⟩⟩

/-- Closed ground verification of `fieldDegree` and Hermite–Minkowski box bound for $N = 2$. -/
theorem signature_and_hermite_box_ground :
    (fieldDegree ratFieldSignature = 1 ∧ fieldDegree imagQuadSignature = 2 ∧
      fieldDegree realQuadSignature = 2) ∧
    GaussReducedBinary 2 1 2 ∧
    (gramHeightBoxCard 1 2 2 : ℝ) ≤ voronoiCellExpBound ⟨(1 + 2 : ℕ), 2⟩ 1 2 1 := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  exact gramHeightBox_le_voronoiCellExpBound (by omega) (by omega) (by omega) (by norm_num)

end PaperLib.NumberTheory.Iwasawa.VoronoiReductionNerve.WellRoundedRetract
