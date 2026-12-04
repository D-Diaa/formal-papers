/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbQuasisymmetry
public import PaperLib.Analysis.Quasiconformal.AnnulusModulus
public import PaperLib.Analysis.Quasiconformal.BeltramiVariational
public import PaperLib.Analysis.Quasiconformal.QuasiconformalMap
public import PaperLib.Analysis.Quasiconformal.SphericalRing
public import PaperLib.Analysis.Quasiconformal.ZygmundGraph

import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersCont
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiExists
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiRigidityProof
import PaperLib.Analysis.Quasiconformal.AnnulusRigidity
import PaperLib.Analysis.Quasiconformal.ZygmundQuasicircle

/-!
# Ahlfors–Bers–Morrey Measurable Riemann Theory, Continuous Dependence, and Rigidity

This module packages planar and $n$-dimensional quasiconformal analysis under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): the measurable Riemann mapping theorem on the Riemann
sphere with $\mathrm{PSL}_2(\mathbb{C})$ Möbius rigidity and Weyl holomorphicity, Ahlfors–Bers
$L^\infty$ continuous parameter dependence and circle quasisymmetry, least-squares quasiconformal
variational characterizations, Zygmund graph quasicircles and asymptotic conformality,
Grötzsch–Teichmüller / Schottky annulus rigidity, and hypothesis-sharpness counterexamples.

## Main results

- `PaperLib.Complex.beltrami_unique_mobius`, `PaperLib.Complex.beltrami_exists_and_unique`,
  `PaperLib.Complex.beltrami_measurable_riemann_full`,
  `PaperLib.Complex.beltrami_holomorphic_on_zero_locus`,
  `PaperLib.Complex.beltrami_planar_unique_and_affine`,
  `PaperLib.Complex.beltrami_three_point_normalization`: global measurable Riemann mapping theorem,
  $\mathrm{PSL}_2(\mathbb{C})$ Möbius rigidity, Weyl regularity, and planar/three-point
  normalizations.
- `PaperLib.Complex.beltrami_continuous_dependence`,
  `PaperLib.Complex.beltrami_ahlforsBers_continuity_summary`: Ahlfors–Bers $L^\infty$ Lipschitz
  parameter dependence and global circle quasisymmetry.
- `PaperLib.Complex.lsqcFreeEnergy_beltrami_iff`,
  `PaperLib.Complex.lsqcFreeEnergy_beltrami_of_isGlobalBeltramiCoeff`,
  `PaperLib.Complex.lsqcFreeEnergy_eq_zero_of_isNormalizedSphericalBeltramiSolution`: variational
  least-squares quasiconformal characterizations of the Beltrami equation.
- `PaperLib.Complex.zygmund_isQuasicircleUnbounded`,
  `PaperLib.Complex.littleZygmund_graph_asymptoticallyConformal`: quasicircle, quasisymmetry, and
  asymptotic conformality theorems for Zygmund graphs.
- `PaperLib.MeasureTheory.annulus_quasiconformal_distortion`,
  `PaperLib.MeasureTheory.annulusModulus_quasiconformal_distortion_plane`: higher-dimensional
  Grötzsch–Teichmüller annulus dilatation bounds, Schottky rigidity, and planar modulus distortion.
- `PaperLib.Complex.beltrami_affine_and_quasiconformal_sharpness`: positive witnesses and
  sharpness counterexamples across the quasiconformal and Beltrami hierarchy.

## References

* K. Astala, T. Iwaniec, and G. Martin, *Elliptic Partial Differential Equations and Quasiconformal
  Mappings in the Plane* (2009), Princeton Mathematical Series 48, Ch. 2, Ch. 3, Ch. 5, and Ch. 13,
  ISBN 978-0-691-13777-3.
* L. V. Ahlfors and L. Bers, *Riemann's mapping theorem for variable metrics*, Ann. of Math. (2)
  **72** (1960), no. 2, 385–404.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften **126**, Springer-Verlag, Berlin, 1973.
* J. Väisälä, *Lectures on $n$-Dimensional Quasiconformal Mappings*, Lecture Notes in Mathematics
  **229**, Springer-Verlag, Berlin, 1971, Ch. 2, §§13–16.

## Tags

quasiconformal, beltrami, measurable riemann, ahlfors-bers, zygmund, annulus modulus, schottky
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Measurable Riemann Mapping Theorem, Möbius Rigidity, and Weyl Regularity -/

section MeasurableRiemannAndRigidity

private noncomputable def mobiusGL {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]]) (by
    rw [Matrix.det_fin_two]; exact hdet)

private lemma mobiusMap_eq_gl_smul [DecidableEq ℂ] {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (p : OnePoint ℂ) : mobiusMap a b c d p = mobiusGL hdet • p := by
  induction p using OnePoint.rec with
  | infty =>
    rw [mobiusMap_infty, OnePoint.smul_infty_eq_ite]
    simp [mobiusGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe z =>
    rw [mobiusMap_coe, OnePoint.smul_some_eq_ite]
    simp [mobiusGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private lemma mobiusGL_eq_id_of_fix [DecidableEq ℂ] {g : GL (Fin 2) ℂ}
    (h0 : g • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : g • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ))
    (hinf : g • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty) (p : OnePoint ℂ) :
    g • p = p := by
  have hmem := TauCeti.mem_center_of_smul_zero_one_infty_eq_self h0 h1 hinf
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hmem
  obtain ⟨u, rfl⟩ := hmem
  exact TauCeti.scalar_smul_onePoint_eq_self u p

private lemma preimage_ne_infty_eq_univ {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hΦ : Φ OnePoint.infty = OnePoint.infty) :
    {z : ℂ | Φ z ≠ OnePoint.infty} = Set.univ :=
  Set.eq_univ_of_forall fun z h ↦ OnePoint.coe_ne_infty z (Φ.injective (h.trans hΦ.symm))

/-- **Möbius rigidity and `(0, 1, ∞)`-normalized uniqueness** for spherical `k`-Beltrami
solutions: any general spherical `k₂`-Beltrami solution `Ψ` for `μ` is a nondegenerate Möbius
post-composition of a normalized spherical `k₁`-Beltrami solution `Φ` for `μ`; in particular,
if `Ψ` also fixes `0`, `1`, and `∞`, then `Ψ = Φ`. -/
theorem beltrami_unique_mobius {k₁ k₂ : ℝ} {μ : ℂ → ℂ} {Φ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hΦ : IsNormalizedSphericalBeltramiSolution k₁ μ Φ)
    (hΨ : IsSphericalBeltramiSolution k₂ μ Ψ) :
    (∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      ∀ p : OnePoint ℂ, Ψ p = mobiusMap a b c d (Φ p)) ∧
    (Ψ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) →
      Ψ ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) →
      Ψ OnePoint.infty = OnePoint.infty → Ψ = Φ) := by
  classical
  have hmob := ahlforsBersMorrey_measurableRiemann_mobius_rigidity_aux hΦ hΨ
  refine ⟨hmob, fun h0 h1 hinf ↦ ?_⟩
  obtain ⟨a, b, c, d, hdet, hΨ_eq⟩ := hmob
  let g : GL (Fin 2) ℂ := mobiusGL hdet
  have hg_eq : ∀ p : OnePoint ℂ, Ψ p = g • Φ p := fun p ↦
    (hΨ_eq p).trans (mobiusMap_eq_gl_smul hdet (Φ p))
  have hm0 : g • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    have h := (hg_eq ((0 : ℂ) : OnePoint ℂ)).symm.trans h0
    rwa [hΦ.map_zero] at h
  have hm1 : g • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    have h := (hg_eq ((1 : ℂ) : OnePoint ℂ)).symm.trans h1
    rwa [hΦ.map_one] at h
  have hminf : g • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    have h := (hg_eq OnePoint.infty).symm.trans hinf
    rwa [hΦ.map_infty] at h
  ext p
  exact (hg_eq p).trans (mobiusGL_eq_id_of_fix hm0 hm1 hminf (Φ p))

/-- **Existence and normalized uniqueness in the Measurable Riemann Mapping Theorem**: every
global `k`-Beltrami coefficient `μ : ℂ → ℂ` (`0 ≤ k < 1`) admits a unique `(0, 1, ∞)`-normalized
spherical `k`-Beltrami solution `Φ : OnePoint ℂ ≃ₜ OnePoint ℂ`. -/
theorem beltrami_exists_and_unique {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ) :
    ∃! Φ : OnePoint ℂ ≃ₜ OnePoint ℂ, IsNormalizedSphericalBeltramiSolution k μ Φ := by
  obtain ⟨Φ, hΦ, _⟩ := ahlforsBersMorrey_measurableRiemann_exists_proof hμ
  exact ⟨Φ, hΦ, fun Ψ hΨ ↦
    (beltrami_unique_mobius hΦ hΨ.isSphericalBeltramiSolution).2
      hΨ.map_zero hΨ.map_one hΨ.map_infty⟩

/-- **Full Measurable Riemann Mapping Theorem**: for every global `k`-Beltrami coefficient `μ`,
there exists a unique normalized spherical `k`-Beltrami solution `Φ`, `planarRestriction Φ` is
holomorphic on every open set where `μ = 0` a.e., and the general spherical `k`-Beltrami
solutions for `μ` are precisely the Möbius post-compositions of `Φ`. -/
theorem beltrami_measurable_riemann_full {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ) :
    ∃ Φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      IsNormalizedSphericalBeltramiSolution k μ Φ ∧
      (∀ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ,
        IsNormalizedSphericalBeltramiSolution k μ Ψ → Ψ = Φ) ∧
      (∀ U : Set ℂ, IsOpen U → (∀ᵐ z : ℂ ∂volume.restrict U, μ z = 0) →
        DifferentiableOn ℂ (planarRestriction Φ) U) ∧
      (∀ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ,
        IsSphericalBeltramiSolution k μ Ψ ↔
          ∃ (a b c d : ℂ) (hdet : a * d - b * c ≠ 0),
            Ψ = Φ.trans (mobiusHomeomorph hdet)) := by
  obtain ⟨Φ, hΦ, hweyl⟩ := ahlforsBersMorrey_measurableRiemann_exists_proof hμ
  refine ⟨Φ, hΦ, fun Ψ hΨ ↦
      (beltrami_unique_mobius hΦ hΨ.isSphericalBeltramiSolution).2
        hΨ.map_zero hΨ.map_one hΨ.map_infty,
    hweyl, fun Ψ ↦ ⟨fun hΨ ↦ ?_, ?_⟩⟩
  · obtain ⟨a, b, c, d, hdet, hmob⟩ :=
      ahlforsBersMorrey_measurableRiemann_mobius_rigidity_aux hΦ hΨ
    exact ⟨a, b, c, d, hdet, by ext p; exact hmob p⟩
  · rintro ⟨a, b, c, d, hdet, rfl⟩
    exact hΦ.isSphericalBeltramiSolution.trans_mobiusHomeomorph_of_map_infty hΦ.map_infty hdet

/-- **Weyl holomorphicity on the zero locus of `μ`**: for any normalized spherical `k`-Beltrami
solution `Φ` for `μ` and any open set `U ⊆ ℂ` where `μ = 0` almost everywhere,
`planarRestriction Φ` is holomorphic, `1`-quasiregular, and satisfies
`planarWirtingerDerivBar (planarRestriction Φ) = 0` everywhere on `U`. -/
theorem beltrami_holomorphic_on_zero_locus {k : ℝ} {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) {U : Set ℂ} (hU : IsOpen U)
    (hzero : ∀ᵐ z : ℂ ∂volume.restrict U, μ z = 0) :
    DifferentiableOn ℂ (planarRestriction Φ) U ∧
      IsKQuasiregularOn 1 (planarRestriction Φ) U ∧
      ∀ z ∈ U, planarWirtingerDerivBar (planarRestriction Φ) z = 0 := by
  let f : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hΦ_dom := preimage_ne_infty_eq_univ hΦ.map_infty
  obtain ⟨_, hqc_dom, hbelt_dom⟩ := hΦ.isSphericalBeltramiSolution
  have hf_qc := hqc_dom; rw [hΦ_dom] at hf_qc
  have hf_belt : ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar (planarRestriction Φ) z =
      μ z * planarWirtingerDeriv (planarRestriction Φ) z := by
    have h1 := hbelt_dom; rwa [hΦ_dom, Measure.restrict_univ] at h1
  have hbar_U : ∀ᵐ z : ℂ ∂volume.restrict U,
      planarWirtingerDerivBar (planarRestriction Φ) z = 0 := by
    filter_upwards [ae_restrict_of_ae hf_belt, hzero] with z hzb hz0; rw [hzb, hz0, zero_mul]
  have hf_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (planarRestriction Φ) z := by
    simpa only [Measure.restrict_univ] using hf_qc.ae_differentiableAt
  have hholo : DifferentiableOn ℂ (planarRestriction Φ) U :=
    differentiableOn_of_isACLOn_ae_wirtingerBar_zero hU f.continuous hf_qc.isACLOn
      hf_qc.locallyIntegrableOn hf_diff hbar_U
  exact ⟨hholo, isKQuasiregularOn_one_of_differentiableOn hholo hU, fun z hz ↦
    planarWirtingerDerivBar_of_differentiableAt (hholo.differentiableAt (hU.mem_nhds hz))⟩

/-- **Planar Measurable Riemann existence, uniqueness, affine rigidity, and constant-dilatation
recovery**: for every global `k`-Beltrami coefficient `μ`, there exists a unique
`(0, 1)`-normalized planar `k`-Beltrami homeomorphism `w : ℂ ≃ₜ ℂ` for `μ`, every planar
`k'`-Beltrami homeomorphism `w'` for `μ` is an affine post-composition `w' z = A * w z + B`
(`A ≠ 0`), and when `μ = c` a.e. (`‖c‖ ≤ k`) the solution equals `affineBeltramiHomeomorph c`. -/
theorem beltrami_planar_unique_and_affine {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ) :
    (∃! w : ℂ ≃ₜ ℂ, IsNormalizedPlanarBeltramiSolution k μ w) ∧
    (∀ {w w' : ℂ ≃ₜ ℂ} {k' : ℝ}, IsNormalizedPlanarBeltramiSolution k μ w →
      IsPlanarBeltramiSolution k' μ w' →
      ∃ A B : ℂ, A ≠ 0 ∧ ∀ z : ℂ, w' z = A * w z + B) ∧
    (∀ {c : ℂ}, (∀ᵐ z : ℂ ∂volume, μ z = c) → ∀ (hc : ‖c‖ ≤ k) {w : ℂ ≃ₜ ℂ},
      IsNormalizedPlanarBeltramiSolution k μ w →
      w = affineBeltramiHomeomorph c (hc.trans_lt hμ.isBeltramiCoeff.lt_one)) := by
  -- Step 1: deduce planar existence and uniqueness from the spherical solution fixing `∞`.
  obtain ⟨Φ, hΦ, huniq⟩ := beltrami_exists_and_unique hμ
  let w₀ : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hw₀ : IsNormalizedPlanarBeltramiSolution k μ w₀ :=
    isNormalizedPlanarBeltramiSolution_iff.mpr (by simpa [w₀] using hΦ)
  have hplanar_uniq : ∃! w : ℂ ≃ₜ ℂ, IsNormalizedPlanarBeltramiSolution k μ w := by
    refine ⟨w₀, hw₀, fun w hw ↦ ?_⟩
    have hsph : onePointHomeomorph w = onePointHomeomorph w₀ :=
      (huniq _ hw).trans (huniq _ hw₀).symm
    ext z; exact OnePoint.coe_injective (by simpa using DFunLike.congr_fun hsph (z : OnePoint ℂ))
  refine ⟨hplanar_uniq, ?_, ?_⟩
  -- Step 2: Möbius rigidity fixing `∞` forces affine post-composition on `ℂ`.
  · intro w w' k' hw hw'
    obtain ⟨a, b, c, d, hdet, hmob⟩ :=
      ahlforsBersMorrey_measurableRiemann_mobius_rigidity_aux hw hw'
    have hc : c = 0 := by
      by_contra hc_ne
      have hinf := hmob OnePoint.infty
      simp only [onePointHomeomorph_apply_infty, mobiusMap_infty, ite_eq_right hc_ne] at hinf
      exact OnePoint.coe_ne_infty _ hinf.symm
    have hd_ne : d ≠ 0 := fun hd ↦ hdet (by simp [hc, hd])
    have ha_ne : a ≠ 0 := fun ha ↦ hdet (by simp [ha, hc])
    refine ⟨a / d, b / d, div_ne_zero ha_ne hd_ne, fun z ↦ ?_⟩
    have hz := hmob (z : OnePoint ℂ)
    simp only [onePointHomeomorph_apply_coe, mobiusMap_coe, hc, zero_mul, zero_add,
      ite_eq_right hd_ne] at hz
    rw [OnePoint.coe_injective hz]
    field_simp [hd_ne]
  -- Step 3: constant-dilatation recovery via `affineBeltramiHomeomorph`.
  · intro c hae hc w hw
    have h1 := isNormalizedPlanarBeltramiSolution_affineBeltramiHomeomorph hμ.isBeltramiCoeff hc
    exact hplanar_uniq.unique hw
      (isNormalizedPlanarBeltramiSolution_iff.mpr
        ⟨h1.1.congr_ae (hae.mono fun _ h ↦ h.symm), h1.2⟩)

/-- **Three-point normalization of spherical Beltrami solutions**: for every global `k`-Beltrami
coefficient `μ` and any three pairwise distinct target points `q₁, q₂, q₃ : OnePoint ℂ`, there
exists a unique general spherical `k`-Beltrami solution `Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ` for `μ`
mapping `0 ↦ q₁`, `1 ↦ q₂`, and `∞ ↦ q₃`. -/
theorem beltrami_three_point_normalization {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    {q₁ q₂ q₃ : OnePoint ℂ} (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    ∃! Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      IsSphericalBeltramiSolution k μ Ψ ∧
      Ψ ((0 : ℂ) : OnePoint ℂ) = q₁ ∧
      Ψ ((1 : ℂ) : OnePoint ℂ) = q₂ ∧
      Ψ OnePoint.infty = q₃ := by
  classical
  obtain ⟨Φ, hΦ, _⟩ := ahlforsBersMorrey_measurableRiemann_exists_proof hμ
  obtain ⟨a, b, c, d, hdet, hq₁, hq₂, hq₃⟩ := exists_mobius_zero_one_infty_eq h12 h13 h23
  let M : OnePoint ℂ ≃ₜ OnePoint ℂ := mobiusHomeomorph hdet
  refine ⟨Φ.trans M,
    ⟨hΦ.isSphericalBeltramiSolution.trans_mobiusHomeomorph_of_map_infty hΦ.map_infty hdet,
      by simpa [M, hΦ.map_zero] using hq₁, by simpa [M, hΦ.map_one] using hq₂,
      by simpa [M, hΦ.map_infty] using hq₃⟩,
    fun Ψ hΨ ↦ ?_⟩
  obtain ⟨hΨ_sol, hΨ0, hΨ1, hΨinf⟩ := hΨ
  obtain ⟨a', b', c', d', hdet', hmob'⟩ :=
    ahlforsBersMorrey_measurableRiemann_mobius_rigidity_aux hΦ hΨ_sol
  let g : GL (Fin 2) ℂ := mobiusGL hdet
  let g' : GL (Fin 2) ℂ := mobiusGL hdet'
  have hM_smul : ∀ p : OnePoint ℂ, M p = g • p := fun p ↦ mobiusMap_eq_gl_smul hdet p
  have hΨ_smul : ∀ p : OnePoint ℂ, Ψ p = g' • Φ p := fun p ↦
    (hmob' p).trans (mobiusMap_eq_gl_smul hdet' (Φ p))
  have hg_fix : ∀ p : OnePoint ℂ, (g⁻¹ * g') • p = p := mobiusGL_eq_id_of_fix
    (by
      calc (g⁻¹ * g') • ((0 : ℂ) : OnePoint ℂ)
          = g⁻¹ • (g' • Φ ((0 : ℂ) : OnePoint ℂ)) := by rw [mul_smul, hΦ.map_zero]
        _ = g⁻¹ • (g • ((0 : ℂ) : OnePoint ℂ)) := by
            rw [← hΨ_smul, hΨ0, ← hq₁, mobiusMap_eq_gl_smul hdet]
        _ = ((0 : ℂ) : OnePoint ℂ) := inv_smul_smul g _)
    (by
      calc (g⁻¹ * g') • ((1 : ℂ) : OnePoint ℂ)
          = g⁻¹ • (g' • Φ ((1 : ℂ) : OnePoint ℂ)) := by rw [mul_smul, hΦ.map_one]
        _ = g⁻¹ • (g • ((1 : ℂ) : OnePoint ℂ)) := by
            rw [← hΨ_smul, hΨ1, ← hq₂, mobiusMap_eq_gl_smul hdet]
        _ = ((1 : ℂ) : OnePoint ℂ) := inv_smul_smul g _)
    (by
      calc (g⁻¹ * g') • (OnePoint.infty : OnePoint ℂ)
          = g⁻¹ • (g' • Φ OnePoint.infty) := by rw [mul_smul, hΦ.map_infty]
        _ = g⁻¹ • (g • (OnePoint.infty : OnePoint ℂ)) := by
            rw [← hΨ_smul, hΨinf, ← hq₃, mobiusMap_eq_gl_smul hdet]
        _ = (OnePoint.infty : OnePoint ℂ) := inv_smul_smul g _)
  ext p
  change Ψ p = M (Φ p)
  rw [hΨ_smul p, hM_smul (Φ p)]
  simpa [mul_smul] using congrArg (g • ·) (hg_fix (Φ p))

end MeasurableRiemannAndRigidity

/-! ### 2. Ahlfors–Bers Continuous Dependence and Circle Distortion -/

section ContinuityAndQuasisymmetry

/-- **Ahlfors–Bers $L^\infty$ continuous parameter dependence** for normalized spherical
`k`-Beltrami solutions (`0 ≤ k < 1`): compact planar Lipschitz dependence in `eLpNorm`, global
spherical chordal Lipschitz dependence, and pointwise a.e. `L^\infty` specialization. -/
theorem beltrami_continuous_dependence {k : ℝ} (hk : IsBeltramiCoeff k) :
    (∀ K : Set ℂ, IsCompact K →
      ∃ C_K > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
        0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
        IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
        IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
        eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
        ∀ z ∈ K, ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖ ≤ C_K * δ) ∧
    (∃ C_sph > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
      ∀ p : OnePoint ℂ, sphericalChordalDist (Φ₁ p) (Φ₂ p) ≤ C_sph * δ) ∧
    (∀ K : Set ℂ, IsCompact K →
      ∃ C_K > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
        0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
        IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
        IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
        (∀ᵐ z : ℂ ∂volume, ‖μ₁ z - μ₂ z‖ ≤ δ) →
        ∀ z ∈ K, ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖ ≤ C_K * δ) := by
  obtain ⟨hcomp, hsph⟩ := AhlforsBers.ahlforsBers_beltrami_continuity_proof hk
  refine ⟨hcomp, hsph, fun K hK ↦ ?_⟩
  obtain ⟨C_K, hCK_pos, hCK⟩ := hcomp K hK
  exact ⟨C_K, hCK_pos, fun μ₁ μ₂ Φ₁ Φ₂ δ hδ hμ₁ hμ₂ hΦ₁ hΦ₂ hae z hz ↦
    hCK μ₁ μ₂ Φ₁ Φ₂ δ hδ hμ₁ hμ₂ hΦ₁ hΦ₂ (by
      rw [eLpNorm_exponent_top (hμ₁.aestronglyMeasurable.sub hμ₂.aestronglyMeasurable)]
      exact eLpNormEssSup_le_of_ae_bound hae) z hz⟩

/-- **Ahlfors–Bers continuity and quasisymmetric circle distortion summary**: combines compact
planar $L^\infty$ continuity, global spherical chordal $L^\infty$ continuity, and the uniform
quasisymmetric circle distortion inequality `circleMax ≤ exp (quasisymConst * K(k)) * circleMin`
for every normalized spherical `k`-Beltrami solution. -/
theorem beltrami_ahlforsBers_continuity_summary {k : ℝ} (hk : IsBeltramiCoeff k) :
    (∀ K : Set ℂ, IsCompact K →
      ∃ C_K > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
        0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
        IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
        IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
        eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
        ∀ z ∈ K, ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖ ≤ C_K * δ) ∧
    (∃ C_sph > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
      ∀ p : OnePoint ℂ, sphericalChordalDist (Φ₁ p) (Φ₂ p) ≤ C_sph * δ) ∧
    (∀ {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ},
      IsNormalizedSphericalBeltramiSolution k μ Φ →
      ∀ z₀ : ℂ, ∀ {r₀ : ℝ}, 0 < r₀ →
        circleMax (planarRestriction Φ) z₀ r₀ ≤
          Real.exp (quasisymConst * maximalDilatation k) *
            circleMin (planarRestriction Φ) z₀ r₀) := by
  obtain ⟨hcomp, hsph⟩ := AhlforsBers.ahlforsBers_beltrami_continuity_proof hk
  refine ⟨hcomp, hsph, fun {μ Φ} hΦ z₀ {r₀} hr₀ ↦ ?_⟩
  let f : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hΦ_dom := preimage_ne_infty_eq_univ hΦ.map_infty
  have hfun : (f : ℂ → ℂ) = planarRestriction Φ :=
    funext (planarHomeomorphOfFixInfty_apply Φ hΦ.map_infty)
  have hf_qc : IsQuasiconformalHomeomorphOn (maximalDilatation k) f Set.univ Set.univ := by
    have h1 := hΦ.isSphericalBeltramiSolution.2.1
    rwa [hΦ_dom, ← hfun, Set.image_univ_of_surjective f.surjective] at h1
  simpa [hfun] using circleMax_le_exp_mul_circleMin hf_qc z₀ hr₀

end ContinuityAndQuasisymmetry

/-! ### 3. Variational LSQC Characterization and Zygmund Quasicircles -/

section VariationalAndZygmund

/-- **Variational LSQC characterization of the Beltrami PDE**: under `‖μ z‖ < 1` a.e. on `Ω`
and `IntegrableOn (lsqcFreeDensity μ f) Ω volume`, `lsqcFreeEnergy Ω μ f ≥ 0`, equals the
weighted $L^2$ Beltrami residual integral, and vanishes iff `f` satisfies
`planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z` almost everywhere on `Ω`. -/
theorem lsqcFreeEnergy_beltrami_iff {Ω : Set ℂ} {μ f : ℂ → ℂ}
    (hint : IntegrableOn (lsqcFreeDensity μ f) Ω volume)
    (hμ : ∀ᵐ z : ℂ ∂volume.restrict Ω, ‖μ z‖ < 1) :
    0 ≤ lsqcFreeEnergy Ω μ f ∧
      lsqcFreeEnergy Ω μ f =
        ∫ z in Ω, (2 / (1 - ‖μ z‖ ^ 2)) *
          ‖planarWirtingerDerivBar f z - μ z * planarWirtingerDeriv f z‖ ^ 2 ∧
      (lsqcFreeEnergy Ω μ f = 0 ↔
        ∀ᵐ z : ℂ ∂volume.restrict Ω,
          planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z) :=
  ⟨lsqcFreeEnergy_nonneg hμ,
    lsqcFreeEnergy_eq_integral_residual (hμ.mono fun _ hz ↦ hz.ne),
    lsqcFreeEnergy_eq_zero_iff hint hμ⟩

/-- Specialization of `PaperLib.Complex.lsqcFreeEnergy_beltrami_iff` to a global `k`-Beltrami
coefficient `μ`. -/
theorem lsqcFreeEnergy_beltrami_of_isGlobalBeltramiCoeff {k : ℝ} {μ f : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) {Ω : Set ℂ}
    (hint : IntegrableOn (lsqcFreeDensity μ f) Ω volume) :
    lsqcFreeEnergy Ω μ f = 0 ↔
      ∀ᵐ z : ℂ ∂volume.restrict Ω,
        planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z :=
  lsqcFreeEnergy_eq_zero_iff hint
    (ae_restrict_of_ae (hμ.ae_norm_le.mono fun _ hz ↦ hz.trans_lt hμ.isBeltramiCoeff.lt_one))

/-- Every normalized spherical `k`-Beltrami solution `Φ` for a global `k`-Beltrami
coefficient `μ` achieves zero LSQC free energy `lsqcFreeEnergy Ω μ (planarRestriction Φ) = 0`
on every set `Ω ⊆ ℂ`. -/
theorem lsqcFreeEnergy_eq_zero_of_isNormalizedSphericalBeltramiSolution {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) (Ω : Set ℂ) :
    lsqcFreeEnergy Ω μ (planarRestriction Φ) = 0 := by
  have hΦ_dom := preimage_ne_infty_eq_univ hΦ.map_infty
  have hbelt : ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar (planarRestriction Φ) z =
      μ z * planarWirtingerDeriv (planarRestriction Φ) z := by
    have h1 := hΦ.isSphericalBeltramiSolution.2.2
    rwa [hΦ_dom, Measure.restrict_univ] at h1
  have hzero : lsqcFreeDensity μ (planarRestriction Φ) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [ae_restrict_of_ae hμ.ae_norm_le, ae_restrict_of_ae hbelt] with z hz hb
    exact (lsqcFreeDensity_eq_zero_iff (hz.trans_lt hμ.isBeltramiCoeff.lt_one)).mpr hb
  rw [lsqcFreeEnergy_def]; exact integral_eq_zero_of_ae hzero

/-- **Zygmund graph quasicircle and quasisymmetry theorem**: for every Zygmund function
`f : ℝ → ℝ`, its planar graph is an unbounded quasicircle (both as a parameterized range and in
set-builder form) and its graph embedding `graphEmbedding f` is globally quasisymmetric. -/
theorem zygmund_isQuasicircleUnbounded {f : ℝ → ℝ} (hf : Real.IsZygmund f) :
    IsQuasicircleUnbounded (Set.range fun x : ℝ ↦ (x : ℂ) + (f x : ℂ) * I) ∧
      IsQuasicircleUnbounded {z : ℂ | z.im = f z.re} ∧
      Metric.IsQuasisymmetric (graphEmbedding f) :=
  ⟨isQuasicircleUnbounded_graph_of_isZygmund hf,
    isQuasicircleUnbounded_graphSet_of_isZygmund hf,
    isQuasisymmetric_graphEmbedding_of_isZygmund hf⟩

/-- **Little Zygmund graph asymptotic conformality theorem**: for every little Zygmund function
`f : ℝ → ℝ`, its graph is an unbounded quasicircle and `graphEmbedding f` is globally
quasisymmetric, asymptotically symmetric, and an asymptotically conformal parameterization. -/
theorem littleZygmund_graph_asymptoticallyConformal {f : ℝ → ℝ} (hf : Real.IsLittleZygmund f) :
    IsQuasicircleUnbounded (Set.range fun x : ℝ ↦ (x : ℂ) + (f x : ℂ) * I) ∧
      Metric.IsQuasisymmetric (graphEmbedding f) ∧
      Metric.IsAsymptoticallySymmetric (graphEmbedding f) ∧
      IsAsymptoticallyConformalParam (graphEmbedding f) :=
  let hf_zyg : Real.IsZygmund f := (Real.isLittleZygmund_iff.mp hf).1
  ⟨isQuasicircleUnbounded_graph_of_isZygmund hf_zyg,
    isQuasisymmetric_graphEmbedding_of_isZygmund hf_zyg,
    isAsymptoticallySymmetric_graphEmbedding_of_isLittleZygmund hf,
    isAsymptoticallyConformalParam_graphEmbedding_of_isLittleZygmund hf⟩

end VariationalAndZygmund

end PaperLib.Complex

/-! ### 4. Higher-Dimensional Annulus Distortion and Schottky Rigidity -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open _root_.Complex (annulusModulus annulusModulus_openAnnulusZero openAnnulusZero)

/-- **Grötzsch–Teichmüller annulus dilatation bounds and Schottky conformal rigidity** in
dimension `n ≥ 2`: any `K`-quasiconformal map between `R(r₁, r₂, x₀)` and `R(s₁, s₂, y₀)` obeys
`K⁻¹ ≤ (log (s₂ / s₁) / log (r₂ / r₁)) ^ (n - 1) ≤ K`, and a `1`-quasiconformal map exists
iff `r₂ / r₁ = s₂ / s₁`. -/
theorem annulus_quasiconformal_distortion {n : ℕ} (hn : 2 ≤ n)
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    (∀ {K : ℝ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      IsQuasiconformalMapOn K f (Metric.sphericalRing r₁ r₂ x₀)
          (Metric.sphericalRing s₁ s₂ y₀) →
        K⁻¹ ≤ (Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1) ∧
          (Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1) ≤ K) ∧
    ((∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), IsQuasiconformalMapOn 1 f
        (Metric.sphericalRing r₁ r₂ x₀) (Metric.sphericalRing s₁ s₂ y₀)) ↔
      r₂ / r₁ = s₂ / s₁) :=
  ⟨fun hf ↦ annulus_dilatation_bounds_of_isQuasiconformalMapOn hn hr₁ hr hs₁ hs hf,
    exists_isQuasiconformalMapOn_one_sphericalRing_iff hn hr₁ hr hs₁ hs⟩

/-- **Planar conformal annulus modulus distortion**: for `n = 2`, the logarithmic aspect ratio
equals the ratio of planar conformal `2`-moduli `Complex.annulusModulus`, yielding two-sided
modulus distortion `K⁻¹ * m(A_{r₁, r₂}) ≤ m(A_{s₁, s₂}) ≤ K * m(A_{r₁, r₂})` for every
`K`-quasiconformal homeomorphism between two-dimensional spherical rings. -/
theorem annulusModulus_quasiconformal_distortion_plane
    {x₀ y₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ s₁ s₂ K : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hf : IsQuasiconformalMapOn K f (Metric.sphericalRing r₁ r₂ x₀)
      (Metric.sphericalRing s₁ s₂ y₀)) :
    annulusModulus (openAnnulusZero s₁ s₂) / annulusModulus (openAnnulusZero r₁ r₂) =
      Real.log (s₂ / s₁) / Real.log (r₂ / r₁) ∧
    K⁻¹ * annulusModulus (openAnnulusZero r₁ r₂) ≤ annulusModulus (openAnnulusZero s₁ s₂) ∧
    annulusModulus (openAnnulusZero s₁ s₂) ≤ K * annulusModulus (openAnnulusZero r₁ r₂) := by
  have hratio : annulusModulus (openAnnulusZero s₁ s₂) /
      annulusModulus (openAnnulusZero r₁ r₂) =
      Real.log (s₂ / s₁) / Real.log (r₂ / r₁) := by
    rw [annulusModulus_openAnnulusZero hs₁ hs, annulusModulus_openAnnulusZero hr₁ hr]
    exact mul_div_mul_left _ _ (by positivity)
  have hm_pos : 0 < annulusModulus (openAnnulusZero r₁ r₂) := by
    rw [annulusModulus_openAnnulusZero hr₁ hr]
    exact mul_pos (by positivity) (Real.log_pos ((one_lt_div hr₁).mpr hr))
  obtain ⟨hlow, hupp⟩ :=
    annulus_dilatation_bounds_of_isQuasiconformalMapOn le_rfl hr₁ hr hs₁ hs hf
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← hratio] at hlow hupp
  exact ⟨hratio, (le_div_iff₀ hm_pos).mp hlow, (div_le_iff₀ hm_pos).mp hupp⟩

end PaperLib.MeasureTheory

/-! ### 5. Positive Witnesses and Sharpness Counterexamples -/

namespace PaperLib.Complex

open _root_.Complex

/-- **Positive witnesses and hypothesis-sharpness counterexamples** across the quasiconformal
and Beltrami hierarchy: planar stretch dilatation sharpness, affine Beltrami solution and zero
LSQC energy, conjugation failure, breakdown at `k = 1`, and the non-little-Zygmund `abs`
quasicircle. -/
theorem beltrami_affine_and_quasiconformal_sharpness {K K' : ℝ} (hK : 1 ≤ K) (hK' : K' < K)
    {k : ℝ} (hk : IsBeltramiCoeff k) {c : ℂ} (hc : ‖c‖ ≤ k)
    (μ : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) (Ω : Set ℂ) (z : ℂ) :
    IsQuasiconformalMapOn K
        (ContinuousLinearEquiv.planarStretchEquiv K (zero_lt_one.trans_le hK)) Set.univ Set.univ ∧
      ¬ IsQuasiconformalMapOn K'
          (ContinuousLinearEquiv.planarStretchEquiv K (zero_lt_one.trans_le hK))
          Set.univ Set.univ ∧
      IsNormalizedPlanarBeltramiSolution k (fun _ : ℂ ↦ c)
        (affineBeltramiHomeomorph c (hc.trans_lt hk.lt_one)) ∧
      lsqcFreeEnergy Ω (fun _ : ℂ ↦ c) (affineBeltramiMap c) = 0 ∧
      ¬ IsPlanarBeltramiSolution k μ conjCLE.toHomeomorph ∧
      lsqcFreeDensity (fun _ ↦ 0) (starRingEnd ℂ) z ≠ 0 ∧
      ¬ IsGlobalBeltramiCoeff 1 μ ∧ ¬ IsPlanarBeltramiSolution 1 μ w ∧
      IsQuasicircleUnbounded (Set.range fun x : ℝ ↦ (x : ℂ) + ((|x| : ℝ) : ℂ) * I) ∧
      ¬ Real.IsLittleZygmund (abs : ℝ → ℝ) :=
  ⟨isQuasiconformalMapOn_planarStretchEquiv hK,
    not_isQuasiconformalMapOn_planarStretchEquiv_of_lt hK hK',
    isNormalizedPlanarBeltramiSolution_affineBeltramiHomeomorph hk hc,
    lsqcFreeEnergy_affineBeltramiMap Ω (hc.trans_lt hk.lt_one).ne,
    not_isPlanarBeltramiSolution_conj k μ, lsqcFreeDensity_zero_conj_ne_zero z,
    not_isGlobalBeltramiCoeff_one μ, not_isPlanarBeltramiSolution_one μ w,
    isQuasicircleUnbounded_graph_abs, Real.not_isLittleZygmund_abs⟩

end PaperLib.Complex
