/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.HarderNarasimhan
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.AdelicNormedLattice
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.CyclotomicLattices
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ExactCovolumeScaling
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.HermitianDuality
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.HermitianTensorExterior
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.LatticeEulerDegree
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SlopeFiltration
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SmallSectionBounds
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.DeterminantDegreeFormula
import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.KernelSiegelBounds

/-!
# Arakelov Lattice Degree Synthesis: Riemann–Roch, Slope Stability, Determinants, and Siegel Bounds

This module synthesizes the adelic Hermitian lattice degree theory across determinant degrees,
Harder–Narasimhan slope filtrations, Bombieri–Vaaler kernel Siegel bounds, and explicit
cyclotomic and $\mathrm{Spec}\,\mathbb{Z}$ lattice realizations, all unconditionally under standard
Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Two-sided $h^0_{\mathrm{GS}}$ sandwich and semistable specialization**:
   `HermitianLattice.arakelovDeg_le_h0Hat_add`, `HermitianLattice.h0Hat_sandwich`,
   `HermitianLattice.smallSectionCount_le_of_isSemistable`,
   `HermitianLattice.h0Hat_le_of_isSemistable`, and
   `HermitianLattice.globalNormSq_ge_of_isSemistable`.
2. **Rank-one, determinant, tensor, and dual slope synthesis**:
   `HermitianLattice.hnFiltration_length_of_rank_one`, `HermitianLattice.muMax_of_rank_one`,
   `HermitianLattice.muMin_of_rank_one`, `HermitianLattice.isStable_detBundle`,
   `HermitianLattice.isSemistable_detBundle`, `HermitianLattice.hnFiltration_length_detBundle`,
   `HermitianLattice.muHat_detBundle`, `HermitianLattice.muMax_detBundle`,
   `HermitianLattice.muMin_detBundle`, `HermitianLattice.arakelovDeg_detBundle_tensorProd`, and
   `HermitianLattice.arakelovDeg_detBundle_dual`.
3. **$\mathcal{O}_{\mathbb{Z}}(\lambda)$ synthesis**:
   `isStable_ozBundle`, `isSemistable_ozBundle`, `hnFiltration_length_ozBundle`, `muMax_ozBundle`,
   `muMin_ozBundle`, `arakelovDeg_ozBundle_detBundle`, and `ozBundle_arithmetic_riemannRoch`.
4. **Diagonal rank-2 lattices and cyclotomic Harder–Narasimhan witnesses**:
   `diagRankTwo` over an arbitrary number field `K` with its exact 2-step Harder–Narasimhan
   filtration when $r_1 < r_2$, specialized to `gaussianUnstableRankTwo` over $\mathbb{Q}(i)$ and
   `eisensteinUnstableRankTwo` over $\mathbb{Q}(\zeta_3)$.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.diagRankTwo`,
  `PaperLib.AlgebraicGeometry.Hermitian.diagRankTwoHNFiltration`,
  `PaperLib.AlgebraicGeometry.Hermitian.gaussianUnstableRankTwo`,
  `PaperLib.AlgebraicGeometry.Hermitian.eisensteinUnstableRankTwo`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_le_h0Hat_add`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.h0Hat_sandwich`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.smallSectionCount_le_of_isSemistable`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.h0Hat_le_of_isSemistable`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.globalNormSq_ge_of_isSemistable`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.hnFiltration_length_of_rank_one`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.muMax_of_rank_one`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.muMin_of_rank_one`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.isStable_detBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.isSemistable_detBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.hnFiltration_length_detBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.muHat_detBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.muMax_detBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.muMin_detBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_detBundle_tensorProd`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_detBundle_dual`.
- `PaperLib.AlgebraicGeometry.Hermitian.isStable_ozBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.isSemistable_ozBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.hnFiltration_length_ozBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.muMax_ozBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.muMin_ozBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.arakelovDeg_ozBundle_detBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.ozBundle_arithmetic_riemannRoch`.
- `PaperLib.AlgebraicGeometry.Hermitian.hnFiltration_diagRankTwo_of_lt`,
  `PaperLib.AlgebraicGeometry.Hermitian.not_isSemistable_diagRankTwo_of_lt`,
  `exists_linearIndependent_smallSections_gaussianStandardRankTwo`,
  `exists_linearIndependent_ker_gaussianMatrix_le` (in `PaperLib.AlgebraicGeometry.Hermitian`).

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), 11--32.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

noncomputable section

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped Pointwise nonZeroDivisors TensorProduct

namespace PaperLib.AlgebraicGeometry.Hermitian

namespace HermitianLattice

section RiemannRochAndSemistableBounds

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Arithmetic degree lower bound on Gillet–Soulé cohomology $h^0_{\mathrm{GS}}(\overline{E})$
combining van der Corput's radius-1 lower bound (`arakelovDeg_le_logSmallSectionCount_one_add`)
and the theta comparison (`logSmallSectionCount_one_sub_le_h0Hat`). -/
theorem arakelovDeg_le_h0Hat_add (E : HermitianLattice K V) :
    E.arakelovDeg ≤ E.h0Hat + Real.pi * (Module.finrank ℚ K : ℝ) +
      (E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) +
      ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) * Real.log 2 -
      Real.log (polydiscVolumeFactor K E.rank) := by
  linarith [E.arakelovDeg_le_logSmallSectionCount_one_add, E.logSmallSectionCount_one_sub_le_h0Hat]

/-- Two-sided arithmetic Riemann–Roch and slope-filtration sandwich for
$h^0_{\mathrm{GS}}(\overline{E})$, combining `arakelovDeg_le_h0Hat_add` and `h0Hat_le_of_muMax`. -/
theorem h0Hat_sandwich (E : HermitianLattice K V) :
    E.arakelovDeg - Real.pi * (Module.finrank ℚ K : ℝ) -
        (E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) -
        ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) * Real.log 2 +
        Real.log (polydiscVolumeFactor K E.rank) ≤ E.h0Hat ∧
      E.h0Hat ≤ (E.rank : ℝ) * max E.muMax 0 +
        Real.log (1 + (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^
            (Module.finrank ℚ K * E.rank) /
          (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
            Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1))) :=
  ⟨by linarith [E.arakelovDeg_le_h0Hat_add], E.h0Hat_le_of_muMax⟩

/-- Semistable specialization of `smallSectionCount_le_of_muMax`: when `E.IsSemistable`, the
maximal slope `E.muMax` reduces to the ambient slope `E.muHat`. -/
theorem smallSectionCount_le_of_isSemistable (E : HermitianLattice K V) (hss : E.IsSemistable)
    {R : ℝ} (hR : 0 ≤ R) :
    (E.smallSectionCount R : ℝ) ≤
      polydiscVolumeFactor K E.rank /
        (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1)) *
        (1 + 2 * R * Real.exp (E.muHat / (Module.finrank ℚ K : ℝ)) /
          Real.sqrt (Module.finrank ℚ K)) ^ (Module.finrank ℚ K * E.rank) := by
  have hmu := (E.isSemistable_iff_muMax_eq_muHat (E.isSemistable_iff.mp hss).1).mp hss
  have hbd := E.smallSectionCount_le_of_muMax hR
  rwa [hmu] at hbd

/-- Semistable specialization of `h0Hat_le_of_muMax`: when `E.IsSemistable`,
$h^0_{\mathrm{GS}}(\overline{E})$ is bounded above in terms of `E.muHat`. -/
theorem h0Hat_le_of_isSemistable (E : HermitianLattice K V) (hss : E.IsSemistable) :
    E.h0Hat ≤ (E.rank : ℝ) * max E.muHat 0 +
      Real.log (1 + (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^
          (Module.finrank ℚ K * E.rank) /
        (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1))) := by
  have hmu := (E.isSemistable_iff_muMax_eq_muHat (E.isSemistable_iff.mp hss).1).mp hss
  have hbd := E.h0Hat_le_of_muMax
  rwa [hmu] at hbd

/-- Semistable specialization of `globalNormSq_ge_of_muMax`: nonzero lattice vectors of a
semistable lattice satisfy a lower bound controlled by `E.muHat`. -/
theorem globalNormSq_ge_of_isSemistable (E : HermitianLattice K V) (hss : E.IsSemistable)
    {v : V} (hv : v ∈ E.lattice) (hv0 : v ≠ 0) :
    (Module.finrank ℚ K : ℝ) * Real.exp (-2 * E.muHat / (Module.finrank ℚ K : ℝ)) ≤
      E.globalNormSq v := by
  have hmu := (E.isSemistable_iff_muMax_eq_muHat (E.isSemistable_iff.mp hss).1).mp hss
  have hbd := E.globalNormSq_ge_of_muMax hv hv0
  rwa [hmu] at hbd

end RiemannRochAndSemistableBounds

section RankOneAndDeterminantSynthesis

variable {K V V₁ V₂ : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
variable [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]

/-- Every rank-1 adelic Hermitian lattice has Harder–Narasimhan filtration of length `1`. -/
theorem hnFiltration_length_of_rank_one (E : HermitianLattice K V) (h1 : E.rank = 1) :
    E.hnFiltration.length = 1 :=
  (E.isSemistable_iff_hnFiltration_length_eq_one (by omega)).mp (E.isSemistable_of_rank_one h1)

/-- Every rank-1 adelic Hermitian lattice has maximal slope equal to its Arakelov degree. -/
theorem muMax_of_rank_one (E : HermitianLattice K V) (h1 : E.rank = 1) :
    E.muMax = E.arakelovDeg := by
  have hss : E.IsSemistable := E.isSemistable_of_rank_one h1
  rw [(E.isSemistable_iff_muMax_eq_muHat (by omega)).mp hss, muHat_def, h1, Nat.cast_one,
    div_one]

/-- Every rank-1 adelic Hermitian lattice has minimal slope equal to its Arakelov degree. -/
theorem muMin_of_rank_one (E : HermitianLattice K V) (h1 : E.rank = 1) :
    E.muMin = E.arakelovDeg := by
  have hrk : 0 < E.rank := by omega
  have hlen : E.hnFiltration.length = 1 := E.hnFiltration_length_of_rank_one h1
  have hidx : (⟨E.hnFiltration.length - 1,
      Nat.sub_lt (E.hnFiltration_length_pos hrk) zero_lt_one⟩ : Fin E.hnFiltration.length) =
      ⟨0, E.hnFiltration_length_pos hrk⟩ :=
    Fin.ext (by simp [hlen])
  rw [E.muMin_def hrk, hidx, ← E.muMax_eq_slope_zero hrk, E.muMax_of_rank_one h1]

/-- The determinant line bundle `E.detBundle` is slope-stable in every rank. -/
theorem isStable_detBundle (E : HermitianLattice K V) : E.detBundle.IsStable :=
  isStable_of_rank_one E.detBundle (rank_detBundle E)

/-- The determinant line bundle `E.detBundle` is slope-semistable in every rank. -/
theorem isSemistable_detBundle (E : HermitianLattice K V) : E.detBundle.IsSemistable :=
  (isStable_detBundle E).isSemistable

/-- The Harder–Narasimhan filtration of `E.detBundle` has length `1`. -/
@[simp]
theorem hnFiltration_length_detBundle (E : HermitianLattice K V) :
    E.detBundle.hnFiltration.length = 1 :=
  hnFiltration_length_of_rank_one E.detBundle (rank_detBundle E)

/-- The slope $\widehat{\mu}(\det \overline{E})$ equals $\widehat{\deg}(\overline{E})$. -/
@[simp]
theorem muHat_detBundle (E : HermitianLattice K V) :
    E.detBundle.muHat = E.arakelovDeg := by
  rw [muHat_def, arakelovDeg_detBundle, rank_detBundle, Nat.cast_one, div_one]

/-- The maximal slope $\widehat{\mu}_{\max}(\det \overline{E})$ equals
$\widehat{\deg}(\overline{E})$. -/
@[simp]
theorem muMax_detBundle (E : HermitianLattice K V) :
    E.detBundle.muMax = E.arakelovDeg := by
  rw [muMax_of_rank_one E.detBundle (rank_detBundle E), arakelovDeg_detBundle]

/-- The minimal slope $\widehat{\mu}_{\min}(\det \overline{E})$ equals
$\widehat{\deg}(\overline{E})$. -/
@[simp]
theorem muMin_detBundle (E : HermitianLattice K V) :
    E.detBundle.muMin = E.arakelovDeg := by
  rw [muMin_of_rank_one E.detBundle (rank_detBundle E), arakelovDeg_detBundle]

/-- Determinant degree formula for a tensor product:
$\widehat{\deg}(\det(\overline{E}_1 \otimes \overline{E}_2)) =
\mathrm{rk}(\overline{E}_2)\,\widehat{\deg}(\overline{E}_1) +
\mathrm{rk}(\overline{E}_1)\,\widehat{\deg}(\overline{E}_2)$. -/
theorem arakelovDeg_detBundle_tensorProd (E₁ : HermitianLattice K V₁)
    (E₂ : HermitianLattice K V₂) :
    (E₁.tensorProd E₂).detBundle.arakelovDeg =
      (E₂.rank : ℝ) * E₁.arakelovDeg + (E₁.rank : ℝ) * E₂.arakelovDeg := by
  rw [arakelovDeg_detBundle, arakelovDeg_tensorProd]

/-- Determinant degree negation under duality:
$\widehat{\deg}(\det(\overline{E}^\vee)) = -\widehat{\deg}(\overline{E})$. -/
theorem arakelovDeg_detBundle_dual (E : HermitianLattice K V) :
    E.dual.detBundle.arakelovDeg = -E.arakelovDeg := by
  rw [arakelovDeg_detBundle, arakelovDeg_dual]

end RankOneAndDeterminantSynthesis

end HermitianLattice

section OzBundleSynthesis

/-- Every rank-1 line bundle $\mathcal{O}_{\mathbb{Z}}(\lambda)$ is slope-stable. -/
theorem isStable_ozBundle (lambda : ℝ) : (ozBundle lambda).IsStable :=
  HermitianLattice.isStable_of_rank_one _ (rank_ozBundle lambda)

/-- Every rank-1 line bundle $\mathcal{O}_{\mathbb{Z}}(\lambda)$ is slope-semistable. -/
theorem isSemistable_ozBundle (lambda : ℝ) : (ozBundle lambda).IsSemistable :=
  (isStable_ozBundle lambda).isSemistable

/-- The Harder–Narasimhan filtration of $\mathcal{O}_{\mathbb{Z}}(\lambda)$ has length `1`. -/
@[simp]
theorem hnFiltration_length_ozBundle (lambda : ℝ) : (ozBundle lambda).hnFiltration.length = 1 :=
  HermitianLattice.hnFiltration_length_of_rank_one _ (rank_ozBundle lambda)

/-- Maximal slope of $\mathcal{O}_{\mathbb{Z}}(\lambda)$:
$\widehat{\mu}_{\max}(\mathcal{O}_{\mathbb{Z}}(\lambda)) = \lambda$. -/
@[simp]
theorem muMax_ozBundle (lambda : ℝ) : (ozBundle lambda).muMax = lambda := by
  rw [HermitianLattice.muMax_of_rank_one _ (rank_ozBundle lambda), arakelovDeg_ozBundle]

/-- Minimal slope of $\mathcal{O}_{\mathbb{Z}}(\lambda)$:
$\widehat{\mu}_{\min}(\mathcal{O}_{\mathbb{Z}}(\lambda)) = \lambda$. -/
@[simp]
theorem muMin_ozBundle (lambda : ℝ) : (ozBundle lambda).muMin = lambda := by
  rw [HermitianLattice.muMin_of_rank_one _ (rank_ozBundle lambda), arakelovDeg_ozBundle]

/-- Determinant degree of $\mathcal{O}_{\mathbb{Z}}(\lambda)$:
$\widehat{\deg}(\det \mathcal{O}_{\mathbb{Z}}(\lambda)) = \lambda$. -/
theorem arakelovDeg_ozBundle_detBundle (lambda : ℝ) :
    (ozBundle lambda).detBundle.arakelovDeg = lambda := by
  rw [HermitianLattice.arakelovDeg_detBundle, arakelovDeg_ozBundle]

/-- Combined arithmetic Riemann–Roch, small-section count, stability, filtration length, and
determinant-degree identity for $\mathcal{O}_{\mathbb{Z}}(\lambda)$. -/
theorem ozBundle_arithmetic_riemannRoch (lambda : ℝ) :
    (ozBundle lambda).h0Hat - (ozBundle lambda).h1Hat = lambda ∧
    (ozBundle lambda).smallSectionCount 1 = 2 * Nat.floor (Real.exp lambda) + 1 ∧
    (ozBundle lambda).IsStable ∧
    (ozBundle lambda).hnFiltration.length = 1 ∧
    (ozBundle lambda).detBundle.arakelovDeg = lambda := by
  have hrr : (ozBundle lambda).h0Hat - (ozBundle lambda).h1Hat = lambda := by
    rw [HermitianLattice.h0Hat_sub_h1Hat, arakelovDeg_ozBundle, NumberField.discr_rat]
    simp
  exact ⟨hrr, smallSectionCount_ozBundle_one lambda, isStable_ozBundle lambda,
    hnFiltration_length_ozBundle lambda, arakelovDeg_ozBundle_detBundle lambda⟩

end OzBundleSynthesis

section DiagonalRankTwoAndCyclotomicWitnesses

private lemma innerProductCore_ext {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩
  rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  have hfn : f₁ = f₂ := funext fun x ↦ funext (h x)
  subst hfn
  rfl

private lemma placeFiberEquiv_comp_eq_map {K 𝕜 A B C : Type*} [Field K] [NumberField K]
    [RCLike 𝕜] (φ : K →+* 𝕜) [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] (e : A ≃ₗ[K] B) (f : B →ₗ[K] C) (g : A →ₗ[K] C)
    (h : f.comp e.toLinearMap = g) (x : PlaceFiber φ A) :
    placeFiberMap φ f (placeFiberEquiv φ e x) = placeFiberMap φ g x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberMap_tmul]
    congr 1
    exact LinearMap.congr_fun h v
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private lemma placeFiberProd_inl {K V₁ V₂ : Type*} [Field K] [NumberField K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] {𝕜 : Type*} [RCLike 𝕜]
    (φ : K →+* 𝕜) (z : PlaceFiber φ V₁) :
    placeFiberProd φ (placeFiberMap φ (LinearMap.inl K V₁ V₂) z) = (z, 0) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v₁ => rw [placeFiberMap_tmul, LinearMap.inl_apply, placeFiberProd_tmul,
      TensorProduct.tmul_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, Prod.mk_add_mk, add_zero]

private lemma orthSum_subspace_inl_eq {K V₁ V₂ : Type*} [Field K] [NumberField K]
    [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    let U := LinearMap.range (LinearMap.inl K V₁ V₂)
    let e : V₁ ≃ₗ[K] U :=
      { toFun := fun v₁ ↦ ⟨(v₁, 0), v₁, rfl⟩
        invFun := fun u ↦ u.1.1
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero _).symm)
        map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm)
        left_inv := fun _ ↦ rfl
        right_inv := by rintro ⟨_, ⟨v₁, rfl⟩⟩; rfl }
    ((E₁.orthSum E₂).subspace U).comapEquiv e = E₁ := by
  intro U e
  have hinl : U.subtype.comp e.toLinearMap = LinearMap.inl K V₁ V₂ := by ext1 _; rfl
  ext1
  · ext v₁
    rw [HermitianLattice.comapEquiv_lattice, Submodule.mem_comap,
      HermitianLattice.mem_subspace_lattice]
    simp [HermitianLattice.orthSum_lattice, e]
  · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
    · rw [HermitianLattice.comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner,
        HermitianLattice.subspace_metric, HermitianMetric.subspace_realCore_inner,
        HermitianLattice.orthSum_metric, HermitianMetric.orthSum_realCore_inner,
        placeFiberEquiv_comp_eq_map _ e U.subtype (LinearMap.inl K V₁ V₂) hinl x,
        placeFiberEquiv_comp_eq_map _ e U.subtype (LinearMap.inl K V₁ V₂) hinl y,
        placeFiberProd_inl, placeFiberProd_inl]
      have h0 : (E₂.metric.realCore w).inner 0 0 = 0 := by
        simpa using (E₂.metric.realCore w).smul_left 0 0 0
      rw [h0, add_zero]
    · rw [HermitianLattice.comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner,
        HermitianLattice.subspace_metric, HermitianMetric.subspace_complexCore_inner,
        HermitianLattice.orthSum_metric, HermitianMetric.orthSum_complexCore_inner,
        placeFiberEquiv_comp_eq_map _ e U.subtype (LinearMap.inl K V₁ V₂) hinl x,
        placeFiberEquiv_comp_eq_map _ e U.subtype (LinearMap.inl K V₁ V₂) hinl y,
        placeFiberProd_inl, placeFiberProd_inl]
      have h0 : (E₂.metric.complexCore w).inner 0 0 = 0 := by
        simpa using (E₂.metric.complexCore w).smul_left 0 0 0
      rw [h0, add_zero]

private lemma prod_const_rpow_mult (K : Type*) [Field K] [NumberField K] (r : ℝ) :
    (∏ w : InfinitePlace K, r ^ (w.mult * 1)) = r ^ Module.finrank ℚ K := by
  simp_rw [mul_one]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

private lemma sum_mult_log_const_general (K : Type*) [Field K] [NumberField K] (r : ℝ) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log r) =
      (Module.finrank ℚ K : ℝ) * Real.log r := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

private lemma arakelovDeg_trivial_scaleMetric (K : Type*) [Field K] [NumberField K] (r : ℝ)
    (hr : 0 < r) :
    ((HermitianLattice.trivial K).scaleMetric (fun _ ↦ r) (fun _ ↦ hr)).arakelovDeg =
      -(Module.finrank ℚ K : ℝ) * Real.log r := by
  rw [HermitianLattice.arakelovDeg_scaleMetric, HermitianLattice.arakelovDeg_trivial,
    show (HermitianLattice.trivial K).rank = 1 by
      rw [HermitianLattice.rank_def, Module.finrank_self],
    Nat.cast_one, one_mul, zero_sub, sum_mult_log_const_general]
  ring

/-- Diagonal rank-2 adelic Hermitian lattice $\overline{\mathcal{O}}_K(r_1) \oplus
\overline{\mathcal{O}}_K(r_2)$ on `K × K` over an arbitrary number field `K`. -/
noncomputable def diagRankTwo (K : Type*) [Field K] [NumberField K] (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) : HermitianLattice K (K × K) :=
  ((HermitianLattice.trivial K).scaleMetric (fun _ ↦ r₁) (fun _ ↦ hr₁)).orthSum
    ((HermitianLattice.trivial K).scaleMetric (fun _ ↦ r₂) (fun _ ↦ hr₂))

/-- Definitional unfolding of `diagRankTwo`. -/
lemma diagRankTwo_def (K : Type*) [Field K] [NumberField K] (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    diagRankTwo K r₁ r₂ hr₁ hr₂ =
      ((HermitianLattice.trivial K).scaleMetric (fun _ ↦ r₁) (fun _ ↦ hr₁)).orthSum
        ((HermitianLattice.trivial K).scaleMetric (fun _ ↦ r₂) (fun _ ↦ hr₂)) := by
  unfold diagRankTwo; rfl

/-- Rank of `diagRankTwo K r₁ r₂ hr₁ hr₂`. -/
@[simp]
theorem rank_diagRankTwo (K : Type*) [Field K] [NumberField K] (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).rank = 2 := by
  rw [HermitianLattice.rank_def, Module.finrank_prod, Module.finrank_self]

/-- Exact covolume of `diagRankTwo K r₁ r₂ hr₁ hr₂`:
$r_1^{[K:\mathbb{Q}]} r_2^{[K:\mathbb{Q}]} \lvert \Delta_K \rvert$. -/
@[simp]
theorem covolume_diagRankTwo (K : Type*) [Field K] [NumberField K] (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).covolume =
      r₁ ^ Module.finrank ℚ K * r₂ ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| := by
  have htriv_rk : (HermitianLattice.trivial K).rank = 1 := by
    rw [HermitianLattice.rank_def, Module.finrank_self]
  rw [diagRankTwo_def, HermitianLattice.covolume_orthSum,
    HermitianLattice.covolume_scaleMetric, HermitianLattice.covolume_scaleMetric,
    HermitianLattice.covolume_trivial, htriv_rk, prod_const_rpow_mult, prod_const_rpow_mult]
  calc (r₁ ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)|) *
        (r₂ ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)|)
      = r₁ ^ Module.finrank ℚ K * r₂ ^ Module.finrank ℚ K *
          (Real.sqrt |(NumberField.discr K : ℝ)| * Real.sqrt |(NumberField.discr K : ℝ)|) := by
          ring
    _ = r₁ ^ Module.finrank ℚ K * r₂ ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]

/-- Exact Gillet–Soulé arithmetic degree of `diagRankTwo K r₁ r₂ hr₁ hr₂`:
$-[K:\mathbb{Q}] (\log r_1 + \log r_2)$. -/
@[simp]
theorem arakelovDeg_diagRankTwo (K : Type*) [Field K] [NumberField K] (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).arakelovDeg =
      -(Module.finrank ℚ K : ℝ) * (Real.log r₁ + Real.log r₂) := by
  rw [diagRankTwo_def, HermitianLattice.arakelovDeg_orthSum,
    arakelovDeg_trivial_scaleMetric, arakelovDeg_trivial_scaleMetric]
  ring

/-- Exact arithmetic slope of `diagRankTwo K r₁ r₂ hr₁ hr₂`. -/
@[simp]
theorem muHat_diagRankTwo (K : Type*) [Field K] [NumberField K] (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).muHat =
      -(Module.finrank ℚ K : ℝ) * (Real.log r₁ + Real.log r₂) / 2 := by
  rw [HermitianLattice.muHat_def, arakelovDeg_diagRankTwo, rank_diagRankTwo, Nat.cast_two]

private lemma diagRankTwo_subspaceDegree_inl (K : Type*) [Field K] [NumberField K]
    (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).subspaceDegree (LinearMap.range (LinearMap.inl K K K)) =
      -(Module.finrank ℚ K : ℝ) * Real.log r₁ := by
  let E₁ := (HermitianLattice.trivial K).scaleMetric (fun _ ↦ r₁) (fun _ ↦ hr₁)
  let E₂ := (HermitianLattice.trivial K).scaleMetric (fun _ ↦ r₂) (fun _ ↦ hr₂)
  have hsub := congrArg HermitianLattice.arakelovDeg (orthSum_subspace_inl_eq E₁ E₂)
  rw [HermitianLattice.arakelovDeg_comapEquiv] at hsub
  rw [HermitianLattice.subspaceDegree_def, diagRankTwo_def, hsub,
    arakelovDeg_trivial_scaleMetric]

/-- Explicit 2-step Harder–Narasimhan filtration `⊥ < range inl < ⊤` of
`diagRankTwo K r₁ r₂ hr₁ hr₂` whenever `r₁ < r₂`. -/
noncomputable def diagRankTwoHNFiltration (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ < r₂) :
    Submodule.HarderNarasimhanFiltration (diagRankTwo K r₁ r₂ hr₁ hr₂).subspaceDegree :=
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  let U₁ : Submodule K (K × K) := LinearMap.range (LinearMap.inl K K K)
  have hU₁_rk : Module.finrank K U₁ = 1 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  have hU₁_ne : U₁ ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have hU₁_lt : U₁ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hrk : Module.finrank K U₁ = Module.finrank K (⊤ : Submodule K (K × K)) := by rw [htop]
    rw [hU₁_rk, finrank_top, Module.finrank_prod, Module.finrank_self] at hrk
    omega
  have hU₁_deg : E.subspaceDegree U₁ = -(Module.finrank ℚ K : ℝ) * Real.log r₁ :=
    diagRankTwo_subspaceDegree_inl K r₁ r₂ hr₁ hr₂
  have hE_rk : E.rank = 2 := rank_diagRankTwo K r₁ r₂ hr₁ hr₂
  have hE_deg : E.arakelovDeg = -(Module.finrank ℚ K : ℝ) * (Real.log r₁ + Real.log r₂) :=
    arakelovDeg_diagRankTwo K r₁ r₂ hr₁ hr₂
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hlog_lt : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr
  { length := 2
    step := ![⊥, U₁, ⊤]
    step_zero := rfl
    step_last := rfl
    strictMono := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
      · exact bot_lt_iff_ne_bot.mpr hU₁_ne
      · exact bot_lt_iff_ne_bot.mpr (by
          rw [ne_eq, eq_bot_iff]
          intro hle
          have hrk : Module.finrank K (⊤ : Submodule K (K × K)) ≤ Module.finrank K (⊥ :
              Submodule K (K × K)) := Submodule.finrank_mono hle
          rw [finrank_top, finrank_bot, Module.finrank_prod, Module.finrank_self] at hrk
          omega)
      · exact hU₁_lt
    semistable_quotient := fun i ↦ by
      fin_cases i
      · refine Submodule.isSlopeSemistable_of_finrank_eq_one ?_
        change Module.finrank K (U₁.map (⊥ : Submodule K (K × K)).mkQ) = 1
        have hinj : Function.Injective ((⊥ : Submodule K (K × K)).mkQ) :=
          LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ _)
        rw [(Submodule.equivMapOfInjective _ hinj U₁).symm.finrank_eq, hU₁_rk]
      · refine Submodule.isSlopeSemistable_of_finrank_eq_one ?_
        change Module.finrank K ((⊤ : Submodule K (K × K)).map U₁.mkQ) = 1
        rw [Submodule.map_top, Submodule.range_mkQ, finrank_top]
        have hadd := Submodule.finrank_quotient_add_finrank U₁
        simp only [Module.finrank_prod, Module.finrank_self, hU₁_rk] at hadd
        omega
    strictAnti_slope := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
      change Submodule.quotientArakelovSlope E.subspaceDegree U₁ ⊤ <
        Submodule.quotientArakelovSlope E.subspaceDegree ⊥ U₁
      rw [Submodule.quotientArakelovSlope_bot_left, E.arakelovSlope_subspaceDegree U₁,
        HermitianLattice.muHat_def, HermitianLattice.rank_def, hU₁_rk, Nat.cast_one, div_one,
        ← E.subspaceDegree_def, hU₁_deg, Submodule.quotientArakelovSlope_def,
        E.subspaceDegree_top, hE_deg, hU₁_deg, finrank_top, ← E.rank_def, hE_rk, hU₁_rk]
      norm_num
      nlinarith }

/-- Length of `diagRankTwoHNFiltration` is `2`. -/
@[simp]
theorem diagRankTwoHNFiltration_length (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ < r₂) :
    (diagRankTwoHNFiltration K hr₁ hr₂ hr).length = 2 := by
  unfold diagRankTwoHNFiltration; rfl

/-- Identification of `(diagRankTwo K r₁ r₂ hr₁ hr₂).hnFiltration` with `diagRankTwoHNFiltration`
via `hnFiltration_unique`. -/
theorem hnFiltration_diagRankTwo_of_lt (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).hnFiltration = diagRankTwoHNFiltration K hr₁ hr₂ hr :=
  (HermitianLattice.hnFiltration_unique _ (diagRankTwoHNFiltration K hr₁ hr₂ hr)).symm

/-- Harder–Narasimhan length of `diagRankTwo K r₁ r₂ hr₁ hr₂` when `r₁ < r₂`. -/
theorem hnFiltration_length_diagRankTwo_of_lt (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).hnFiltration.length = 2 := by
  rw [hnFiltration_diagRankTwo_of_lt K hr₁ hr₂ hr, diagRankTwoHNFiltration_length]

/-- First nontrivial Harder–Narasimhan step of `diagRankTwo K r₁ r₂ hr₁ hr₂` when `r₁ < r₂` is
`LinearMap.range (LinearMap.inl K K K)`. -/
theorem hnFiltration_step_one_diagRankTwo_of_lt (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).hnFiltration.step
        ⟨1, Nat.succ_lt_succ ((diagRankTwo K r₁ r₂ hr₁ hr₂).hnFiltration_length_pos
          (by rw [rank_diagRankTwo]; decide))⟩ =
      LinearMap.range (LinearMap.inl K K K) := by
  have hF_eq := hnFiltration_diagRankTwo_of_lt K hr₁ hr₂ hr
  exact (show ∀ T : Submodule.HarderNarasimhanFiltration
      (diagRankTwo K r₁ r₂ hr₁ hr₂).subspaceDegree,
      T = diagRankTwoHNFiltration K hr₁ hr₂ hr →
      ∀ hT : 1 < T.length + 1, T.step ⟨1, hT⟩ = LinearMap.range (LinearMap.inl K K K) by
        rintro _ rfl _; rfl) _ hF_eq _

/-- Instability of `diagRankTwo K r₁ r₂ hr₁ hr₂` when `r₁ < r₂`. -/
theorem not_isSemistable_diagRankTwo_of_lt (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ < r₂) :
    ¬ (diagRankTwo K r₁ r₂ hr₁ hr₂).IsSemistable := by
  rw [(diagRankTwo K r₁ r₂ hr₁ hr₂).isSemistable_iff_hnFiltration_length_eq_one
      (by rw [rank_diagRankTwo]; decide),
    hnFiltration_length_diagRankTwo_of_lt K hr₁ hr₂ hr]
  decide

/-- Maximal slope of `diagRankTwo K r₁ r₂ hr₁ hr₂` when `r₁ < r₂`:
$\widehat{\mu}_{\max} = -[K:\mathbb{Q}] \log r_1$. -/
theorem muMax_diagRankTwo_of_lt (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).muMax = -(Module.finrank ℚ K : ℝ) * Real.log r₁ := by
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  let U₁ : Submodule K (K × K) := LinearMap.range (LinearMap.inl K K K)
  have hrk : 0 < E.rank := by rw [rank_diagRankTwo]; decide
  have hlen_pos : 0 < E.hnFiltration.length := E.hnFiltration_length_pos hrk
  have hF_eq : E.hnFiltration = diagRankTwoHNFiltration K hr₁ hr₂ hr :=
    hnFiltration_diagRankTwo_of_lt K hr₁ hr₂ hr
  have h0 : E.hnFiltration.step (⟨0, hlen_pos⟩ : Fin E.hnFiltration.length).castSucc = ⊥ :=
    E.hnFiltration.step_zero
  have h1 : E.hnFiltration.step (⟨0, hlen_pos⟩ : Fin E.hnFiltration.length).succ = U₁ :=
    (show ∀ T : Submodule.HarderNarasimhanFiltration E.subspaceDegree,
        T = diagRankTwoHNFiltration K hr₁ hr₂ hr →
        ∀ hT : 0 < T.length, T.step (⟨0, hT⟩ : Fin T.length).succ = U₁ by
          rintro _ rfl _; rfl) E.hnFiltration hF_eq hlen_pos
  have hU₁_rk : Module.finrank K U₁ = 1 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  rw [E.muMax_eq_slope_zero hrk, Submodule.HarderNarasimhanFiltration.slope_def, h0, h1,
    Submodule.quotientArakelovSlope_bot_left, E.arakelovSlope_subspaceDegree U₁,
    HermitianLattice.muHat_def, HermitianLattice.rank_def, hU₁_rk, Nat.cast_one, div_one,
    ← E.subspaceDegree_def]
  exact diagRankTwo_subspaceDegree_inl K r₁ r₂ hr₁ hr₂

/-- Minimal slope of `diagRankTwo K r₁ r₂ hr₁ hr₂` when `r₁ < r₂`:
$\widehat{\mu}_{\min} = -[K:\mathbb{Q}] \log r_2$. -/
theorem muMin_diagRankTwo_of_lt (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ < r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).muMin = -(Module.finrank ℚ K : ℝ) * Real.log r₂ := by
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  let U₁ : Submodule K (K × K) := LinearMap.range (LinearMap.inl K K K)
  have hrk : 0 < E.rank := by rw [rank_diagRankTwo]; decide
  have hlen_pos : 0 < E.hnFiltration.length := E.hnFiltration_length_pos hrk
  have hF_eq : E.hnFiltration = diagRankTwoHNFiltration K hr₁ hr₂ hr :=
    hnFiltration_diagRankTwo_of_lt K hr₁ hr₂ hr
  have h0 : E.hnFiltration.step (⟨E.hnFiltration.length - 1,
      Nat.sub_lt hlen_pos zero_lt_one⟩ : Fin E.hnFiltration.length).castSucc = U₁ :=
    (show ∀ T : Submodule.HarderNarasimhanFiltration E.subspaceDegree,
        T = diagRankTwoHNFiltration K hr₁ hr₂ hr →
        ∀ hT : 0 < T.length, T.step (⟨T.length - 1, Nat.sub_lt hT zero_lt_one⟩ :
          Fin T.length).castSucc = U₁ by rintro _ rfl _; rfl) E.hnFiltration hF_eq hlen_pos
  have h1 : E.hnFiltration.step (⟨E.hnFiltration.length - 1,
      Nat.sub_lt hlen_pos zero_lt_one⟩ : Fin E.hnFiltration.length).succ = ⊤ :=
    (show ∀ T : Submodule.HarderNarasimhanFiltration E.subspaceDegree,
        T = diagRankTwoHNFiltration K hr₁ hr₂ hr →
        ∀ hT : 0 < T.length, T.step (⟨T.length - 1, Nat.sub_lt hT zero_lt_one⟩ :
          Fin T.length).succ = ⊤ by rintro _ rfl _; rfl) E.hnFiltration hF_eq hlen_pos
  have hU₁_rk : Module.finrank K U₁ = 1 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  rw [E.muMin_def hrk, Submodule.HarderNarasimhanFiltration.slope_def, h0, h1,
    Submodule.quotientArakelovSlope_def, E.subspaceDegree_top, arakelovDeg_diagRankTwo,
    diagRankTwo_subspaceDegree_inl, finrank_top, ← E.rank_def, rank_diagRankTwo, hU₁_rk]
  norm_num
  ring

local instance instArakelovLatticeDegreeExtFour :
    IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 4 ℚ
  exact Subsingleton.elim _ _

local instance instArakelovLatticeDegreeExtThree :
    IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 3 ℚ
  exact Subsingleton.elim _ _

private lemma cyclotomicFour_finrank : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
  decide

private lemma cyclotomicThree_finrank : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank 3 (CyclotomicField 3 ℚ)]
  decide

private lemma cyclotomicFour_not_isReal (w : InfinitePlace (CyclotomicField 4 ℚ)) :
    ¬ w.IsReal := by
  intro hw
  let φ := w.embedding_of_isReal hw
  have hi_sq :
      (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd : CyclotomicField 4 ℚ) ^ 2 = -1 := by
    have h0 := congrArg (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ))
      gaussianIntEquivCyclotomicFour_sqrtd_sq
    rw [map_pow, map_neg, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h0
    exact h0
  have hsq :
      φ (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd : CyclotomicField 4 ℚ) ^ 2 =
        -1 := by
    rw [← map_pow, hi_sq, map_neg, map_one]
  nlinarith [sq_nonneg
    (φ (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd : CyclotomicField 4 ℚ))]

/-- Explicit unstable rank-2 Gaussian adelic Hermitian lattice over $\mathbb{Q}(i)$ with
scaling factors $r_1 = 1/2$ and $r_2 = 2$. -/
noncomputable def gaussianUnstableRankTwo :
    HermitianLattice (CyclotomicField 4 ℚ) (CyclotomicField 4 ℚ × CyclotomicField 4 ℚ) :=
  diagRankTwo (CyclotomicField 4 ℚ) (1 / 2) 2 (by norm_num) (by norm_num)

/-- Definitional unfolding of `gaussianUnstableRankTwo`. -/
lemma gaussianUnstableRankTwo_def :
    gaussianUnstableRankTwo =
      diagRankTwo (CyclotomicField 4 ℚ) (1 / 2) 2 (by norm_num) (by norm_num) := by
  unfold gaussianUnstableRankTwo; rfl

/-- Rank of `gaussianUnstableRankTwo` equals `2`. -/
@[simp]
theorem rank_gaussianUnstableRankTwo : gaussianUnstableRankTwo.rank = 2 := by
  rw [gaussianUnstableRankTwo_def, rank_diagRankTwo]

/-- Covolume of `gaussianUnstableRankTwo` equals `4`. -/
@[simp]
theorem covolume_gaussianUnstableRankTwo : gaussianUnstableRankTwo.covolume = 4 := by
  rw [gaussianUnstableRankTwo_def, covolume_diagRankTwo, cyclotomicFour_finrank,
    abs_discr_cyclotomicField_four]
  norm_num

/-- Arakelov degree of `gaussianUnstableRankTwo` equals `0`. -/
@[simp]
theorem arakelovDeg_gaussianUnstableRankTwo : gaussianUnstableRankTwo.arakelovDeg = 0 := by
  rw [gaussianUnstableRankTwo_def, arakelovDeg_diagRankTwo, cyclotomicFour_finrank,
    one_div, Real.log_inv]
  ring

/-- Arakelov slope of `gaussianUnstableRankTwo` equals `0`. -/
@[simp]
theorem muHat_gaussianUnstableRankTwo : gaussianUnstableRankTwo.muHat = 0 := by
  rw [HermitianLattice.muHat_def, arakelovDeg_gaussianUnstableRankTwo, zero_div]

/-- Maximal slope of `gaussianUnstableRankTwo` equals `2 * Real.log 2`. -/
@[simp]
theorem muMax_gaussianUnstableRankTwo : gaussianUnstableRankTwo.muMax = 2 * Real.log 2 := by
  rw [gaussianUnstableRankTwo_def, muMax_diagRankTwo_of_lt _ _ _ (by norm_num),
    cyclotomicFour_finrank, one_div, Real.log_inv]
  ring

/-- Minimal slope of `gaussianUnstableRankTwo` equals `-(2 * Real.log 2)`. -/
@[simp]
theorem muMin_gaussianUnstableRankTwo : gaussianUnstableRankTwo.muMin = -(2 * Real.log 2) := by
  rw [gaussianUnstableRankTwo_def, muMin_diagRankTwo_of_lt _ _ _ (by norm_num),
    cyclotomicFour_finrank]
  norm_num

/-- Harder–Narasimhan filtration length of `gaussianUnstableRankTwo` equals `2`. -/
@[simp]
theorem hnFiltration_length_gaussianUnstableRankTwo :
    gaussianUnstableRankTwo.hnFiltration.length = 2 := by
  rw [gaussianUnstableRankTwo_def, hnFiltration_length_diagRankTwo_of_lt _ _ _ (by norm_num)]

/-- `gaussianUnstableRankTwo` is not slope-semistable. -/
theorem not_isSemistable_gaussianUnstableRankTwo :
    ¬ gaussianUnstableRankTwo.IsSemistable := by
  rw [gaussianUnstableRankTwo_def]
  exact not_isSemistable_diagRankTwo_of_lt _ _ _ (by norm_num)

/-- Determinant bundle degree of `gaussianUnstableRankTwo` equals `0`. -/
theorem arakelovDeg_detBundle_gaussianUnstableRankTwo :
    gaussianUnstableRankTwo.detBundle.arakelovDeg = 0 := by
  rw [HermitianLattice.arakelovDeg_detBundle, arakelovDeg_gaussianUnstableRankTwo]

/-- Dual bundle degree of `gaussianUnstableRankTwo` equals `0`. -/
theorem arakelovDeg_dual_gaussianUnstableRankTwo :
    gaussianUnstableRankTwo.dual.arakelovDeg = 0 := by
  rw [HermitianLattice.arakelovDeg_dual, arakelovDeg_gaussianUnstableRankTwo, neg_zero]

/-- Explicit unstable rank-2 Eisenstein adelic Hermitian lattice over $\mathbb{Q}(\zeta_3)$ with
scaling factors $r_1 = 1/2$ and $r_2 = 2$. -/
noncomputable def eisensteinUnstableRankTwo :
    HermitianLattice (CyclotomicField 3 ℚ) (CyclotomicField 3 ℚ × CyclotomicField 3 ℚ) :=
  diagRankTwo (CyclotomicField 3 ℚ) (1 / 2) 2 (by norm_num) (by norm_num)

/-- Definitional unfolding of `eisensteinUnstableRankTwo`. -/
lemma eisensteinUnstableRankTwo_def :
    eisensteinUnstableRankTwo =
      diagRankTwo (CyclotomicField 3 ℚ) (1 / 2) 2 (by norm_num) (by norm_num) := by
  unfold eisensteinUnstableRankTwo; rfl

/-- Rank of `eisensteinUnstableRankTwo` equals `2`. -/
@[simp]
theorem rank_eisensteinUnstableRankTwo : eisensteinUnstableRankTwo.rank = 2 := by
  rw [eisensteinUnstableRankTwo_def, rank_diagRankTwo]

/-- Covolume of `eisensteinUnstableRankTwo` equals `3`. -/
@[simp]
theorem covolume_eisensteinUnstableRankTwo : eisensteinUnstableRankTwo.covolume = 3 := by
  rw [eisensteinUnstableRankTwo_def, covolume_diagRankTwo, cyclotomicThree_finrank,
    abs_discr_cyclotomicField_three]
  norm_num

/-- Arakelov degree of `eisensteinUnstableRankTwo` equals `0`. -/
@[simp]
theorem arakelovDeg_eisensteinUnstableRankTwo : eisensteinUnstableRankTwo.arakelovDeg = 0 := by
  rw [eisensteinUnstableRankTwo_def, arakelovDeg_diagRankTwo, cyclotomicThree_finrank,
    one_div, Real.log_inv]
  ring

/-- Arakelov slope of `eisensteinUnstableRankTwo` equals `0`. -/
@[simp]
theorem muHat_eisensteinUnstableRankTwo : eisensteinUnstableRankTwo.muHat = 0 := by
  rw [HermitianLattice.muHat_def, arakelovDeg_eisensteinUnstableRankTwo, zero_div]

/-- Maximal slope of `eisensteinUnstableRankTwo` equals `2 * Real.log 2`. -/
@[simp]
theorem muMax_eisensteinUnstableRankTwo : eisensteinUnstableRankTwo.muMax = 2 * Real.log 2 := by
  rw [eisensteinUnstableRankTwo_def, muMax_diagRankTwo_of_lt _ _ _ (by norm_num),
    cyclotomicThree_finrank, one_div, Real.log_inv]
  ring

/-- Minimal slope of `eisensteinUnstableRankTwo` equals `-(2 * Real.log 2)`. -/
@[simp]
theorem muMin_eisensteinUnstableRankTwo :
    eisensteinUnstableRankTwo.muMin = -(2 * Real.log 2) := by
  rw [eisensteinUnstableRankTwo_def, muMin_diagRankTwo_of_lt _ _ _ (by norm_num),
    cyclotomicThree_finrank]
  norm_num

/-- Harder–Narasimhan filtration length of `eisensteinUnstableRankTwo` equals `2`. -/
@[simp]
theorem hnFiltration_length_eisensteinUnstableRankTwo :
    eisensteinUnstableRankTwo.hnFiltration.length = 2 := by
  rw [eisensteinUnstableRankTwo_def, hnFiltration_length_diagRankTwo_of_lt _ _ _ (by norm_num)]

/-- `eisensteinUnstableRankTwo` is not slope-semistable. -/
theorem not_isSemistable_eisensteinUnstableRankTwo :
    ¬ eisensteinUnstableRankTwo.IsSemistable := by
  rw [eisensteinUnstableRankTwo_def]
  exact not_isSemistable_diagRankTwo_of_lt _ _ _ (by norm_num)

/-- Determinant bundle degree of `eisensteinUnstableRankTwo` equals `0`. -/
theorem arakelovDeg_detBundle_eisensteinUnstableRankTwo :
    eisensteinUnstableRankTwo.detBundle.arakelovDeg = 0 := by
  rw [HermitianLattice.arakelovDeg_detBundle, arakelovDeg_eisensteinUnstableRankTwo]

/-- Dual bundle degree of `eisensteinUnstableRankTwo` equals `0`. -/
theorem arakelovDeg_dual_eisensteinUnstableRankTwo :
    eisensteinUnstableRankTwo.dual.arakelovDeg = 0 := by
  rw [HermitianLattice.arakelovDeg_dual, arakelovDeg_eisensteinUnstableRankTwo, neg_zero]

end DiagonalRankTwoAndCyclotomicWitnesses

section MasterSynthesisWitness

private lemma polydiscVolumeFactor_one_of_totally_complex (K : Type*) [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hnot : ∀ w : InfinitePlace K, ¬ w.IsReal) :
    polydiscVolumeFactor K 1 = 2 * Real.pi := by
  have hrp : nrRealPlaces K = 0 := by
    classical
    have : IsEmpty {w : InfinitePlace K // w.IsReal} := ⟨fun w ↦ hnot w.1 w.2⟩
    exact Fintype.card_eq_zero
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  rw [hfin, hrp, zero_add] at hsum
  have hcp : nrComplexPlaces K = 1 := by omega
  rw [polydiscVolumeFactor_def, hrp, hcp, pow_zero, one_mul, pow_one, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one]

private lemma polydiscVolumeFactor_two_of_totally_complex (K : Type*) [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hnot : ∀ w : InfinitePlace K, ¬ w.IsReal) :
    polydiscVolumeFactor K 2 = 2 * Real.pi ^ 2 := by
  have hrp : nrRealPlaces K = 0 := by
    classical
    have : IsEmpty {w : InfinitePlace K // w.IsReal} := ⟨fun w ↦ hnot w.1 w.2⟩
    exact Fintype.card_eq_zero
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  rw [hfin, hrp, zero_add] at hsum
  have hcp : nrComplexPlaces K = 1 := by omega
  rw [polydiscVolumeFactor_def, hrp, hcp, pow_zero, one_mul, pow_one]
  norm_num
  ring

/-- Bombieri–Vaaler linearly independent small-section basis for `gaussianStandardRankTwo`. -/
theorem exists_linearIndependent_smallSections_gaussianStandardRankTwo :
    ∃ v : Fin 2 → gaussianStandardRankTwo.lattice,
      LinearIndependent (CyclotomicField 4 ℚ) (fun k ↦ (v k : Fin 2 → CyclotomicField 4 ℚ)) ∧
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
            gaussianStandardRankTwo.placeNorm w (v k : Fin 2 → CyclotomicField 4 ℚ))) ^ 2 ≤
        32 / Real.pi ^ 2 := by
  have hrk : gaussianStandardRankTwo.rank = 2 := rank_gaussianStandardRankTwo
  obtain ⟨v, hv_li, hbd⟩ :=
    gaussianStandardRankTwo.exists_linearIndependent_smallSections_prod_supNorm_le
      (by rw [hrk]; omega)
  let e : Fin 2 ≃ Fin gaussianStandardRankTwo.rank := finCongr hrk.symm
  refine ⟨fun k ↦ v (e k), hv_li.comp e e.injective, ?_⟩
  have hprod :
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
            gaussianStandardRankTwo.placeNorm w (v (e k) : Fin 2 → CyclotomicField 4 ℚ))) ^ 2 =
      ∏ k : Fin gaussianStandardRankTwo.rank,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
            gaussianStandardRankTwo.placeNorm w (v k : Fin 2 → CyclotomicField 4 ℚ))) ^
          Module.finrank ℚ (CyclotomicField 4 ℚ) := by
    rw [cyclotomicFour_finrank]
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [hprod]
  refine hbd.trans_eq ?_
  rw [hrk, cyclotomicFour_finrank, covolume_gaussianStandardRankTwo,
    polydiscVolumeFactor_two_of_totally_complex _ cyclotomicFour_finrank
      cyclotomicFour_not_isReal]
  ring

/-- Surjective integral matrix kernel Siegel solution for `A = ![![1, i]]` over
$\mathcal{O}_{\mathbb{Q}(i)}$. -/
theorem exists_linearIndependent_ker_gaussianMatrix_le :
    let A : Matrix (Fin 1) (Fin 2) (𝓞 (CyclotomicField 4 ℚ)) :=
      ![![1, GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd]]
    ∃ u : Fin 1 → (Fin 2 → CyclotomicField 4 ℚ),
      Function.Surjective (A.map (algebraMap (𝓞 (CyclotomicField 4 ℚ))
        (CyclotomicField 4 ℚ))).mulVecLin ∧
      LinearIndependent (CyclotomicField 4 ℚ) u ∧
      (∀ j, ∃ a : 𝓞 (CyclotomicField 4 ℚ),
        algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ) a = u 0 j) ∧
      (A.map (algebraMap (𝓞 (CyclotomicField 4 ℚ))
        (CyclotomicField 4 ℚ))).mulVec (u 0) = 0 ∧
      (Finset.univ.sup' Finset.univ_nonempty
        (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
          Real.sqrt (∑ j : Fin 2, w (u 0 j) ^ 2))) ^ 2 ≤ 8 / Real.pi := by
  intro A
  have hsurj : Function.Surjective
      (A.map (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ))).mulVecLin := by
    intro y
    refine ⟨![y 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [A, Matrix.mulVec, dotProduct, Matrix.map]
  obtain ⟨u, hu_li, hu_int, hu_ker, hu_bd⟩ :=
    HermitianLattice.exists_linearIndependent_ker_matrix_le_of_surjective A
      (by decide : 1 < 2) hsurj
  refine ⟨u, hsurj, hu_li, hu_int 0, hu_ker 0, ?_⟩
  have hnorm_i : ∀ w : InfinitePlace (CyclotomicField 4 ℚ),
      w (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ)
        (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd)) ^ 2 = 1 := fun w ↦ by
    have hi4 : (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ)
        (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd)) ^ 4 = 1 := by
      rw [← map_pow,
        show (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd) ^ 4 =
          ((GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd) ^ 2) ^ 2 by ring,
        gaussianIntEquivCyclotomicFour_sqrtd_sq]
      norm_num
    have hw4 : w (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ)
        (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd)) ^ 4 = 1 := by
      rw [← map_pow, hi4, map_one]
    have hw_sq : (w (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ)
        (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd)) ^ 2) ^ 2 = 1 := by
      linear_combination hw4
    exact (pow_eq_one_iff_of_nonneg (sq_nonneg _) two_ne_zero).mp hw_sq
  have hrow_prod :
      (∏ w : InfinitePlace (CyclotomicField 4 ℚ),
        Real.sqrt (∑ j : Fin 2, w (algebraMap (𝓞 (CyclotomicField 4 ℚ))
          (CyclotomicField 4 ℚ) (A 0 j)) ^ 2) ^ w.mult) = 2 := by
    have hterm : ∀ w : InfinitePlace (CyclotomicField 4 ℚ),
        Real.sqrt (∑ j : Fin 2, w (algebraMap (𝓞 (CyclotomicField 4 ℚ))
          (CyclotomicField 4 ℚ) (A 0 j)) ^ 2) = Real.sqrt 2 := fun w ↦ by
      rw [Fin.sum_univ_two]
      simp [A, hnorm_i w]
      norm_num
    simp_rw [hterm]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, cyclotomicFour_finrank,
      Real.sq_sqrt zero_le_two]
  rw [Fin.prod_univ_one, cyclotomicFour_finrank] at hu_bd
  refine hu_bd.trans_eq ?_
  rw [show (2 - 1 : ℕ) = 1 from rfl, mul_one, pow_one,
    polydiscVolumeFactor_one_of_totally_complex _ cyclotomicFour_finrank cyclotomicFour_not_isReal,
    abs_discr_cyclotomicField_four, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Fin.prod_univ_one, hrow_prod]
  ring

/-- **Master non-degeneracy synthesis witness**: unconditionally connects all four pillars
(`DeterminantDegreeFormula`, `SlopeFiltration`, `KernelSiegelBounds`, and `CyclotomicLattices`)
across `ozBundle (Real.log 2)`, `gaussianUnstableRankTwo`, `eisensteinUnstableRankTwo`,
`gaussianStandardRankTwo` (tensor/determinant degree and Siegel basis), and the surjective integral
matrix kernel Siegel solution over $\mathcal{O}_{\mathbb{Q}(i)}$. -/
private theorem exists_nondegenerate_arakelov_lattice_degree_witness :
    ((ozBundle (Real.log 2)).rank = 1 ∧
      (ozBundle (Real.log 2)).h0Hat - (ozBundle (Real.log 2)).h1Hat = Real.log 2 ∧
      (ozBundle (Real.log 2)).smallSectionCount 1 = 5 ∧
      (ozBundle (Real.log 2)).IsStable ∧
      (ozBundle (Real.log 2)).hnFiltration.length = 1 ∧
      (ozBundle (Real.log 2)).detBundle.arakelovDeg = Real.log 2 ∧
      (ozBundle (Real.log 2)).h0Hat ≤ Real.log 2 + Real.log (1 + 3 * Real.sqrt 2 /
        (Real.pi ^ ((1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2 + 1)))) ∧
    (gaussianUnstableRankTwo.rank = 2 ∧
      gaussianUnstableRankTwo.covolume = 4 ∧
      gaussianUnstableRankTwo.arakelovDeg = 0 ∧
      gaussianUnstableRankTwo.muHat = 0 ∧
      gaussianUnstableRankTwo.muMax = 2 * Real.log 2 ∧
      gaussianUnstableRankTwo.muMin = -(2 * Real.log 2) ∧
      gaussianUnstableRankTwo.hnFiltration.length = 2 ∧
      ¬ gaussianUnstableRankTwo.IsSemistable ∧
      gaussianUnstableRankTwo.detBundle.arakelovDeg = 0 ∧
      gaussianUnstableRankTwo.dual.arakelovDeg = 0) ∧
    (eisensteinUnstableRankTwo.rank = 2 ∧
      eisensteinUnstableRankTwo.covolume = 3 ∧
      eisensteinUnstableRankTwo.arakelovDeg = 0 ∧
      eisensteinUnstableRankTwo.muHat = 0 ∧
      eisensteinUnstableRankTwo.muMax = 2 * Real.log 2 ∧
      eisensteinUnstableRankTwo.muMin = -(2 * Real.log 2) ∧
      eisensteinUnstableRankTwo.hnFiltration.length = 2 ∧
      ¬ eisensteinUnstableRankTwo.IsSemistable ∧
      eisensteinUnstableRankTwo.detBundle.arakelovDeg = 0 ∧
      eisensteinUnstableRankTwo.dual.arakelovDeg = 0) ∧
    (let E₂ := gaussianRescaledRankTwo (1 / 2) (by norm_num);
      (gaussianStandardRankTwo.tensorProd E₂).rank = 4 ∧
      (gaussianStandardRankTwo.tensorProd E₂).detBundle.arakelovDeg = 8 * Real.log 2 ∧
      (gaussianStandardRankTwo.tensorProd E₂).muHat = 2 * Real.log 2 ∧
      ∃ v : Fin 2 → gaussianStandardRankTwo.lattice,
        LinearIndependent (CyclotomicField 4 ℚ) (fun k ↦ (v k : Fin 2 → CyclotomicField 4 ℚ)) ∧
        ∏ k : Fin 2,
          (Finset.univ.sup' Finset.univ_nonempty
            (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
              gaussianStandardRankTwo.placeNorm w (v k : Fin 2 → CyclotomicField 4 ℚ))) ^ 2 ≤
          32 / Real.pi ^ 2) ∧
    (let A : Matrix (Fin 1) (Fin 2) (𝓞 (CyclotomicField 4 ℚ)) :=
        ![![1, GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd]];
      ∃ u : Fin 1 → (Fin 2 → CyclotomicField 4 ℚ),
        Function.Surjective (A.map (algebraMap (𝓞 (CyclotomicField 4 ℚ))
          (CyclotomicField 4 ℚ))).mulVecLin ∧
        LinearIndependent (CyclotomicField 4 ℚ) u ∧
        (∀ j, ∃ a : 𝓞 (CyclotomicField 4 ℚ),
          algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ) a = u 0 j) ∧
        (A.map (algebraMap (𝓞 (CyclotomicField 4 ℚ))
          (CyclotomicField 4 ℚ))).mulVec (u 0) = 0 ∧
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
            Real.sqrt (∑ j : Fin 2, w (u 0 j) ^ 2))) ^ 2 ≤ 8 / Real.pi) := by
  obtain ⟨hrr, hcnt, hst, hlen, hdet⟩ := ozBundle_arithmetic_riemannRoch (Real.log 2)
  have hcnt5 : (ozBundle (Real.log 2)).smallSectionCount 1 = 5 := by
    rw [hcnt, Real.exp_log zero_lt_two]; norm_num
  have hh0 := (ozBundle (Real.log 2)).h0Hat_le_of_isSemistable (isSemistable_ozBundle (Real.log 2))
  simp only [rank_ozBundle, muHat_ozBundle, Module.finrank_self, Nat.cast_one, Real.sqrt_one,
    div_one, one_mul, mul_one, pow_one, max_eq_left (Real.log_pos one_lt_two).le] at hh0
  let E₂ := gaussianRescaledRankTwo (1 / 2) (by norm_num)
  have hE₂_deg : E₂.arakelovDeg = 4 * Real.log 2 := by
    dsimp only [E₂]
    rw [arakelovDeg_gaussianRescaledRankTwo, one_div, Real.log_inv]
    ring
  have hE₂_mu : E₂.muHat = 2 * Real.log 2 := by
    dsimp only [E₂]
    rw [muHat_gaussianRescaledRankTwo, one_div, Real.log_inv]
    ring
  have hten_rk : (gaussianStandardRankTwo.tensorProd E₂).rank = 4 := by
    rw [HermitianLattice.rank_tensorProd, rank_gaussianStandardRankTwo,
      rank_gaussianRescaledRankTwo]
  have hten_det : (gaussianStandardRankTwo.tensorProd E₂).detBundle.arakelovDeg =
    8 * Real.log 2 := by
    rw [HermitianLattice.arakelovDeg_detBundle_tensorProd, rank_gaussianStandardRankTwo,
      rank_gaussianRescaledRankTwo, arakelovDeg_gaussianStandardRankTwo, hE₂_deg]
    norm_num
    ring
  have hten_mu : (gaussianStandardRankTwo.tensorProd E₂).muHat = 2 * Real.log 2 := by
    rw [HermitianLattice.muHat_tensorProd gaussianStandardRankTwo E₂
        (by rw [rank_gaussianStandardRankTwo]; decide)
        (by rw [rank_gaussianRescaledRankTwo]; decide),
      HermitianLattice.muHat_def, arakelovDeg_gaussianStandardRankTwo, zero_div, zero_add,
      hE₂_mu]
  exact ⟨⟨rank_ozBundle _, hrr, hcnt5, hst, hlen, hdet, hh0⟩,
    ⟨rank_gaussianUnstableRankTwo, covolume_gaussianUnstableRankTwo,
      arakelovDeg_gaussianUnstableRankTwo, muHat_gaussianUnstableRankTwo,
      muMax_gaussianUnstableRankTwo, muMin_gaussianUnstableRankTwo,
      hnFiltration_length_gaussianUnstableRankTwo, not_isSemistable_gaussianUnstableRankTwo,
      arakelovDeg_detBundle_gaussianUnstableRankTwo, arakelovDeg_dual_gaussianUnstableRankTwo⟩,
    ⟨rank_eisensteinUnstableRankTwo, covolume_eisensteinUnstableRankTwo,
      arakelovDeg_eisensteinUnstableRankTwo, muHat_eisensteinUnstableRankTwo,
      muMax_eisensteinUnstableRankTwo, muMin_eisensteinUnstableRankTwo,
      hnFiltration_length_eisensteinUnstableRankTwo, not_isSemistable_eisensteinUnstableRankTwo,
      arakelovDeg_detBundle_eisensteinUnstableRankTwo, arakelovDeg_dual_eisensteinUnstableRankTwo⟩,
    ⟨hten_rk, hten_det, hten_mu, exists_linearIndependent_smallSections_gaussianStandardRankTwo⟩,
    exists_linearIndependent_ker_gaussianMatrix_le⟩

end MasterSynthesisWitness

end PaperLib.AlgebraicGeometry.Hermitian
