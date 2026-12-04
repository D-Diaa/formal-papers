/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.HeisenbergLatticeClassification
public import PaperLib.AlgebraicGeometry.HodgeStructure.HeisenbergCoveringModel
public import PaperLib.AlgebraicGeometry.HodgeStructure.HeisenbergLineBundle
public import PaperLib.AlgebraicGeometry.HodgeStructure.MorganNilpotent

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import PaperLib.AlgebraicGeometry.HodgeStructure.HeisenbergAutomorphicSection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Topology
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.Analysis.SpecialFunctions.Elliptic.Topology
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Homeomorphism Between the Covering Model and the Punctured Line Bundle

For every integer `d ≥ 1`, this module establishes an explicit homeomorphism
`HeisenbergBundleModel d ≃ₜ PuncturedLineBundle.Char ℂ squareCoeff d` between the orbit space
`H_d \ ℝ⁴` constructed in `HeisenbergCoveringModel` and the character model of the complex
analytification `(PuncturedLineBundle.scheme ℂ squareCoeff d).Analytification ℂ` constructed in
`HeisenbergLineBundle`. The forward map combines the Weierstrass uniformization
`ℂ / (ℤ i + ℤ) ≃ₜ+ E(ℂ)` with the continuous automorphic section of
`HeisenbergAutomorphicSection`, and continuity of the inverse is proved via local lifts on the two
affine charts of the elliptic curve. Combining this homeomorphism with
`heisenbergBundleModelFundamentalGroupMulEquiv` yields
`PaperLib.HodgeTheory.IsQuasiProjectiveFundamentalGroup (HeisenbergLattice d)`.

## Main declarations

* `PaperLib.HeisenbergRealization.heisenbergBundleModelHomeomorphBundleChar`: explicit
  homeomorphism `HeisenbergBundleModel d ≃ₜ PuncturedLineBundle.Char ℂ squareCoeff d`.
* `PaperLib.HeisenbergRealization.isQuasiProjectiveFundamentalGroup_heisenbergLattice`: for every
  `d ≥ 1`, `HeisenbergLattice d` is a quasi-projective fundamental group.

* Companion LaTeX exposition (`\label{subsec:ag-hodge-heisenberg-bundle-topology}`):
  - `\label{thm:ag-hodge-heisenberg-bundle-topology}`:
    `PaperLib.HeisenbergRealization.heisenbergBundleModelHomeomorphBundleChar`,
    `PaperLib.HeisenbergRealization.isQuasiProjectiveFundamentalGroup_heisenbergLattice`.

## References

* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, Publ. Math. IHÉS **48**
  (1978), 137–204, §10, DOI: `10.1007/BF02684316`.
* R. M. Hain and S. Zucker, *Unipotent variations of mixed Hodge structure*, Invent. Math. **88**
  (1987), no. 1, 83–124, §7, DOI: `10.1007/BF01405093`.
* R. Aguilar Aguilar and F. Campana, *Nilpotent fundamental groups of quasi-projective manifolds*,
  Pure Appl. Math. Q. **21** (2025), no. 3, 911–929, §2, DOI: `10.4310/PAMQ.250113231922`.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106,
  Springer, New York, 2009, §VI.5, DOI: `10.1007/978-0-387-09494-6`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3, Proposition 1.40,
  DOI: `10.1017/CBO9780511626272`.
-/

public section

open Filter Topology WeierstrassCurve PaperLib.AlgebraicGeometry.HodgeStructure
open scoped PeriodPair Topology

namespace PaperLib.HeisenbergRealization

private abbrev BundleChar (d : ℕ) : Type := PuncturedLineBundle.Char ℂ squareCoeff d
private noncomputable abbrev bundleGen (d : ℕ) := PuncturedLineBundle.gen ℂ squareCoeff d
private noncomputable abbrev gen1 (d : ℕ) := PuncturedLineBundle.gen1 ℂ squareCoeff d
private noncomputable abbrev gen2 (d : ℕ) := PuncturedLineBundle.gen2 ℂ squareCoeff d
private noncomputable abbrev gen3 (d : ℕ) := PuncturedLineBundle.gen3 ℂ squareCoeff d
private noncomputable abbrev gen5 (d : ℕ) := PuncturedLineBundle.gen5 ℂ squareCoeff d
private noncomputable abbrev gen6 (d : ℕ) := PuncturedLineBundle.gen6 ℂ squareCoeff d
private noncomputable abbrev gen7 (d : ℕ) := PuncturedLineBundle.gen7 ℂ squareCoeff d
private noncomputable abbrev gen8 (d : ℕ) := PuncturedLineBundle.gen8 ℂ squareCoeff d
private noncomputable abbrev mkBundleChar0 (d : ℕ) := PuncturedLineBundle.mkChar0 ℂ squareCoeff d
private noncomputable abbrev mkBundleChar1 (d : ℕ) (hd : 0 < d) :=
  PuncturedLineBundle.mkChar1 ℂ squareCoeff d hd
private noncomputable abbrev bundleChar_ext := @PuncturedLineBundle.char_ext ℂ _ squareCoeff
private noncomputable abbrev continuous_bundleChar_eval :=
  PuncturedLineBundle.continuous_char_eval squareCoeff
private noncomputable abbrev mkBundleChar0_eq_mkBundleChar1 :=
  PuncturedLineBundle.mkChar0_eq_mkChar1 squareCoeff
private noncomputable abbrev bundleChar_eq_mkBundleChar0 :=
  PuncturedLineBundle.char_eq_mkChar0 squareCoeff
private noncomputable abbrev bundleChar_eq_mkBundleChar1 :=
  PuncturedLineBundle.char_eq_mkChar1 squareCoeff

/-! ### 3. Square lattice uniformization and forward continuous map `ℝ⁴ → BundleChar d` -/

section ForwardMap

private noncomputable def zCoord (u v : ℝ) : ℂ :=
  ((u - 1 / 2 : ℝ) : ℂ) + ((v - 1 / 2 : ℝ) : ℂ) * Complex.I

private lemma zCoord_re (u v : ℝ) : (zCoord u v).re = u - 1 / 2 := by
  simp [zCoord]

private lemma zCoord_im (u v : ℝ) : (zCoord u v).im = v - 1 / 2 := by
  simp [zCoord]

private lemma continuous_zCoord : Continuous (fun p : ℝ × ℝ ↦ zCoord p.1 p.2) :=
  (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).add
    ((Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)).mul continuous_const)

private lemma mem_squareLattice_iff (z : ℂ) :
    z ∈ squarePeriodPair.lattice ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * Complex.I := by
  rw [PeriodPair.mem_lattice, squarePeriodPair_ω₁, squarePeriodPair_ω₂]
  constructor
  · rintro ⟨n, m, h⟩
    exact ⟨m, n, by linear_combination h.symm⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by ring⟩

private lemma zCoord_mem_lattice_iff (u v : ℝ) :
    zCoord u v ∈ squarePeriodPair.lattice ↔ ∃ m n : ℤ, u = m + 1 / 2 ∧ v = n + 1 / 2 := by
  rw [mem_squareLattice_iff]
  constructor
  · rintro ⟨m, n, h⟩
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [zCoord_re, zCoord_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add] at hre him
    exact ⟨m, n, by linarith, by linarith⟩
  · rintro ⟨m, n, rfl, rfl⟩
    refine ⟨m, n, ?_⟩
    simp only [zCoord]
    push_cast
    ring

private lemma zCoord_mem_lattice_floor {u v : ℝ} (hz : zCoord u v ∈ squarePeriodPair.lattice) :
    u = (⌊u⌋ : ℝ) + 1 / 2 ∧ v = (⌊v⌋ : ℝ) + 1 / 2 := by
  obtain ⟨m, n, hu, hv⟩ := (zCoord_mem_lattice_iff u v).mp hz
  have hm : ⌊u⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hn : ⌊v⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨by rw [hm]; exact hu, by rw [hn]; exact hv⟩

private lemma psiSec_ne_zero (d : ℕ) {u v : ℝ} (hz : zCoord u v ∉ squarePeriodPair.lattice) :
    psiSec d u v ≠ 0 := by
  rw [psiSec_eq_formula]
  refine mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero d (by norm_num)) (Complex.exp_ne_zero _))
      (pow_ne_zero d ?_))
  intro h0
  apply hz
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add] at hre him
  exact (zCoord_mem_lattice_iff u v).mpr ⟨⌊u⌋, ⌊v⌋, by linarith, by linarith⟩

private lemma equation_squareWeierstrass {z : ℂ} (hz : z ∉ squarePeriodPair.lattice) :
    (℘'[squarePeriodPair] z / 2) ^ 2 =
      ℘[squarePeriodPair] z ^ 3 - squareCoeff * ℘[squarePeriodPair] z := by
  have heq := squarePeriodPair.equation_weierstrassP hz
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  have ha1 : squarePeriodPair.weierstrassCurve.toAffine.a₁ = 0 :=
    squarePeriodPair.weierstrassCurve_a₁
  have ha2 : squarePeriodPair.weierstrassCurve.toAffine.a₂ = 0 :=
    squarePeriodPair.weierstrassCurve_a₂
  have ha3 : squarePeriodPair.weierstrassCurve.toAffine.a₃ = 0 :=
    squarePeriodPair.weierstrassCurve_a₃
  have ha4 : squarePeriodPair.weierstrassCurve.toAffine.a₄ = -squareCoeff := by
    rw [squareCoeff_eq]; exact squarePeriodPair.weierstrassCurve_a₄
  have ha6 : squarePeriodPair.weierstrassCurve.toAffine.a₆ = 0 := by
    rw [show squarePeriodPair.weierstrassCurve.toAffine.a₆ = -(squarePeriodPair.g₃ / 4) from
      squarePeriodPair.weierstrassCurve_a₆, squarePeriodPair_g₃_eq_zero]
    norm_num
  simp only [ha1, ha2, ha3, ha4, ha6, zero_mul, add_zero, neg_mul] at heq
  linear_combination heq

private lemma chart1_equation_weierstrass {z : ℂ}
    (h : ℘'[squarePeriodPair] z ≠ 0 ∨ z ∈ squarePeriodPair.lattice) :
    (2 * (℘[squarePeriodPair] z / ℘'[squarePeriodPair] z)) ^ 3 =
      2 * (℘'[squarePeriodPair] z)⁻¹ +
        squareCoeff * (2 * (℘[squarePeriodPair] z / ℘'[squarePeriodPair] z)) *
          (2 * (℘'[squarePeriodPair] z)⁻¹) ^ 2 := by
  rcases h with hne | hmem
  · have hz : z ∉ squarePeriodPair.lattice := fun hm ↦
      hne (squarePeriodPair.derivWeierstrassP_coe ⟨z, hm⟩)
    have heq := equation_squareWeierstrass hz
    field_simp [hne]
    linear_combination -4 * heq
  · simp [squarePeriodPair.weierstrassP_coe ⟨z, hmem⟩,
      squarePeriodPair.derivWeierstrassP_coe ⟨z, hmem⟩]

private noncomputable def cofactor (l₀ z : ℂ) : ℂ :=
  -2 * (((z - l₀) ^ 2 * (℘[squarePeriodPair - l₀] z - 1 / l₀ ^ 2) + 1) /
    ((z - l₀) ^ 3 * ℘'[squarePeriodPair - l₀] z - 2))

private lemma cofactor_self (l₀ : ℂ) : cofactor l₀ l₀ = 1 := by
  simp [cofactor]

private lemma analyticAt_cofactor (l₀ : ℂ) : AnalyticAt ℂ (cofactor l₀) l₀ := by
  have hden : AnalyticAt ℂ (fun z ↦ (z - l₀) ^ 3 * ℘'[squarePeriodPair - l₀] z - 2) l₀ := by
    fun_prop
  have hden0 : (l₀ - l₀) ^ 3 * ℘'[squarePeriodPair - l₀] l₀ - 2 ≠ 0 := by simp
  have hnum : AnalyticAt ℂ
      (fun z ↦ (z - l₀) ^ 2 * (℘[squarePeriodPair - l₀] z - 1 / l₀ ^ 2) + 1) l₀ := by
    fun_prop
  exact analyticAt_const.mul (hnum.div hden hden0)

private lemma two_mul_weierstrassP_div_deriv {l₀ : ℂ} (hl₀ : l₀ ∈ squarePeriodPair.lattice)
    (z : ℂ) :
    2 * (℘[squarePeriodPair] z / ℘'[squarePeriodPair] z) = -(z - l₀) * cofactor l₀ z := by
  rw [squarePeriodPair.weierstrassP_div_derivWeierstrassP_eq hl₀ z, cofactor]
  ring

private noncomputable def forwardCoverMap (d : ℕ) (hd : 0 < d) (p : BundleCover d) :
    BundleChar d :=
  @dite _ (zCoord p.u p.v ∈ squarePeriodPair.lattice) (Classical.propDecidable _)
    (fun _ ↦
      mkBundleChar1 d hd 0 0
        (Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (⌊p.v⌋ : ℂ) * (p.u : ℂ)) *
          Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ)))
        (by simp)
        (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)))
    (fun hz ↦
      mkBundleChar0 d
        (℘[squarePeriodPair] (zCoord p.u p.v))
        (℘'[squarePeriodPair] (zCoord p.u p.v) / 2)
        (psiSec d p.u p.v * Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ)))
        (equation_squareWeierstrass hz)
        (mul_ne_zero (psiSec_ne_zero d hz) (Complex.exp_ne_zero _)))

private lemma mkBundleChar0_bundleGen (d : ℕ) (x y α : ℂ)
    (hxy : y ^ 2 = x ^ 3 - squareCoeff * x) (hα : α ≠ 0) (i : Fin 8) :
    (mkBundleChar0 d x y α hxy hα).1 (bundleGen d i) =
      match i with
      | 0 => α | 1 => α ^ 2 * x | 2 => α ^ 3 * y | 3 => α ^ 2 * x ^ d
      | 4 => α ^ 3 * y ^ d | 5 => α ^ 4 * (x ^ 2 - squareCoeff) ^ d
      | 6 => α ^ 3 * (y ^ (d - 1) * x) | 7 => α ^ 3 * y ^ (d - 1) := by
  fin_cases i <;> simp [bundleGen]

private lemma mkBundleChar1_bundleGen (d : ℕ) (hd : 0 < d) (u w β : ℂ)
    (huw : u ^ 3 = w + squareCoeff * u * w ^ 2) (hβ : β ≠ 0) (i : Fin 8) :
    (mkBundleChar1 d hd u w β huw hβ).1 (bundleGen d i) =
      let s := 1 + squareCoeff * u * w
      match i with
      | 0 => β * u ^ d | 1 => β ^ 2 * (u ^ (2 * d - 2) * s)
      | 2 => β ^ 3 * (u ^ (3 * d - 3) * s) | 3 => β ^ 2 * s ^ d
      | 4 => β ^ 3 * s ^ d | 5 => β ^ 4 * s ^ d
      | 6 => β ^ 3 * (u * s ^ d) | 7 => β ^ 3 * (w * s ^ d) := by
  fin_cases i <;> simp [bundleGen]

private lemma forwardCoverMap_smul (d : ℕ) (hd : 0 < d) (g : HeisenbergLattice d)
    (p : BundleCover d) :
    forwardCoverMap d hd (g • p) = forwardCoverMap d hd p := by
  have hzdiff : zCoord (g • p).u (g • p).v =
      zCoord p.u p.v + ((g.x : ℂ) + (g.y : ℂ) * Complex.I) := by
    simp only [zCoord, smul_bundleCover_u, smul_bundleCover_v]
    push_cast; ring
  have hl_mem : ((g.x : ℂ) + (g.y : ℂ) * Complex.I) ∈ squarePeriodPair.lattice :=
    (mem_squareLattice_iff _).mpr ⟨g.x, g.y, rfl⟩
  have hziff : zCoord (g • p).u (g • p).v ∈ squarePeriodPair.lattice ↔
      zCoord p.u p.v ∈ squarePeriodPair.lattice := by
    rw [hzdiff]
    exact squarePeriodPair.lattice.add_mem_iff_left hl_mem
  have hexp_t : Complex.exp (((g • p).s : ℂ) + 2 * Real.pi * Complex.I * ((g • p).t : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (g.y : ℂ) * (p.u : ℂ)) *
        Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ)) := by
    simp only [smul_bundleCover_s, smul_bundleCover_t]
    rw [← Complex.exp_add]
    have harg : (p.s : ℂ) + 2 * Real.pi * Complex.I *
          ((p.t + (g.z : ℝ) + (d : ℝ) * (g.y : ℝ) * p.u : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I * (d : ℂ) * (g.y : ℂ) * (p.u : ℂ) +
          ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ))) +
          2 * Real.pi * Complex.I * (g.z : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, cexp_two_pi_I_int, mul_one]
  by_cases hz : zCoord p.u p.v ∈ squarePeriodPair.lattice
  · have hzg : zCoord (g • p).u (g • p).v ∈ squarePeriodPair.lattice := hziff.mpr hz
    simp only [forwardCoverMap, hz, hzg, ↓reduceDIte]
    have hβ : Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) *
          (⌊(g • p).v⌋ : ℂ) * ((g • p).u : ℂ)) *
          Complex.exp (((g • p).s : ℂ) + 2 * Real.pi * Complex.I * ((g • p).t : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (⌊p.v⌋ : ℂ) * (p.u : ℂ)) *
          Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ)) := by
      rw [hexp_t, ← mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [smul_bundleCover_u, smul_bundleCover_v, Int.floor_add_intCast]
      have harg : -2 * Real.pi * Complex.I * (d : ℂ) * ((⌊p.v⌋ + g.y : ℤ) : ℂ) *
            ((p.u + (g.x : ℝ) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (d : ℂ) * (g.y : ℂ) * (p.u : ℂ) =
        -2 * Real.pi * Complex.I * (d : ℂ) * (⌊p.v⌋ : ℂ) * (p.u : ℂ) +
          2 * Real.pi * Complex.I * ((-(d * (⌊p.v⌋ + g.y) * g.x) : ℤ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, cexp_two_pi_I_int, mul_one]
    congr 1
  · have hzg : zCoord (g • p).u (g • p).v ∉ squarePeriodPair.lattice := fun h ↦ hz (hziff.mp h)
    simp only [forwardCoverMap, hz, hzg, ↓reduceDIte]
    have hP : ℘[squarePeriodPair] (zCoord (g • p).u (g • p).v) =
        ℘[squarePeriodPair] (zCoord p.u p.v) := by
      rw [hzdiff]
      exact squarePeriodPair.weierstrassP_add_coe (zCoord p.u p.v) ⟨_, hl_mem⟩
    have hP' : ℘'[squarePeriodPair] (zCoord (g • p).u (g • p).v) / 2 =
        ℘'[squarePeriodPair] (zCoord p.u p.v) / 2 := by
      rw [hzdiff, squarePeriodPair.derivWeierstrassP_add_coe (zCoord p.u p.v) ⟨_, hl_mem⟩]
    have hα : psiSec d (g • p).u (g • p).v *
          Complex.exp (((g • p).s : ℂ) + 2 * Real.pi * Complex.I * ((g • p).t : ℂ)) =
        psiSec d p.u p.v * Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ)) := by
      rw [smul_bundleCover_u, smul_bundleCover_v, psiSec_add_int, hexp_t]
      calc Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (g.y : ℂ) * (p.u : ℂ)) *
            psiSec d p.u p.v *
            (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (g.y : ℂ) * (p.u : ℂ)) *
              Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ)))
          = (Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (g.y : ℂ) * (p.u : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (g.y : ℂ) * (p.u : ℂ))) *
            (psiSec d p.u p.v * Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ))) := by
              ring
        _ = psiSec d p.u p.v * Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ)) := by
              have hzero : -2 * Real.pi * Complex.I * (d : ℂ) * (g.y : ℂ) * (p.u : ℂ) +
                  2 * Real.pi * Complex.I * (d : ℂ) * (g.y : ℂ) * (p.u : ℂ) = 0 := by ring
              rw [← Complex.exp_add, hzero, Complex.exp_zero, one_mul]
    apply bundleChar_ext; intro i
    rw [mkBundleChar0_bundleGen, mkBundleChar0_bundleGen, hP, hP', hα]

private lemma isInducing_bundleChar_eval (d : ℕ) :
    Topology.IsInducing (fun (φ : BundleChar d) (i : Fin 8) ↦ φ.1 (bundleGen d i)) := by
  let eval : BundleChar d → Fin 8 → ℂ := fun φ i ↦ φ.1 (bundleGen d i)
  refine ⟨le_antisymm ?_ ?_⟩
  · exact continuous_iff_le_induced.mp
      (continuous_pi_iff.mpr fun i ↦ continuous_bundleChar_eval d (bundleGen d i))
  · rw [← continuous_id_iff_le]
    exact (@PuncturedLineBundle.continuous_to_char_iff ℂ _ _ _ squareCoeff d (BundleChar d)
      (TopologicalSpace.induced eval inferInstance) id).mpr
      fun i ↦ @Continuous.comp (BundleChar d) (Fin 8 → ℂ) ℂ
        (TopologicalSpace.induced eval inferInstance) inferInstance inferInstance _ _
        (continuous_apply i) continuous_induced_dom

private lemma continuousAt_iff_continuousAt_eval {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f : X → BundleChar d} {x₀ : X} :
    ContinuousAt f x₀ ↔ ∀ i : Fin 8, ContinuousAt (fun x ↦ (f x).1 (bundleGen d i)) x₀ := by
  rw [(isInducing_bundleChar_eval d).continuousAt_iff, continuousAt_pi]
  rfl

private lemma continuous_forwardCoverMap (d : ℕ) (hd : 0 < d) :
    Continuous (forwardCoverMap d hd) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hz₀ : zCoord p₀.u p₀.v ∈ squarePeriodPair.lattice
  · set m₀ := ⌊p₀.u⌋
    set n₀ := ⌊p₀.v⌋
    obtain ⟨hu₀, hv₀⟩ := zCoord_mem_lattice_floor hz₀
    let l₀ : ℂ := zCoord p₀.u p₀.v
    have hl₀ : l₀ ∈ squarePeriodPair.lattice := hz₀
    have hl₀_eq : l₀ = (m₀ : ℂ) + (n₀ : ℂ) * Complex.I := by
      dsimp only [l₀, zCoord]
      rw [hu₀, hv₀]
      push_cast
      ring
    let zMap : BundleCover d → ℂ := fun p ↦ zCoord p.u p.v
    have hzCont : Continuous zMap :=
      continuous_zCoord.comp ((continuous_bundleCover_u d).prodMk (continuous_bundleCover_v d))
    let βLocal : BundleCover d → ℂ := fun p ↦
      Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (n₀ : ℂ) * (p.u : ℂ)) *
        Complex.exp (Complex.I * (d : ℂ) *
          (phaseTerm (p.u - m₀ - 1 / 2) (p.v - n₀ - 1 / 2) : ℂ)) *
        (cofactor l₀ (zMap p) ^ d)⁻¹ *
        Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ))
    have hcof0 : cofactor l₀ (zMap p₀) = 1 := cofactor_self l₀
    have hcofCont : ContinuousAt (fun p ↦ cofactor l₀ (zMap p)) p₀ := by
      change ContinuousAt (cofactor l₀ ∘ zMap) p₀
      exact (analyticAt_cofactor (zMap p₀)).continuousAt.comp hzCont.continuousAt
    have hβCont : ContinuousAt βLocal p₀ := by
      have hph : Continuous (fun p : BundleCover d ↦
          phaseTerm (p.u - m₀ - 1 / 2) (p.v - n₀ - 1 / 2)) :=
        continuous_phaseTerm.comp
          ((((continuous_bundleCover_u d).sub continuous_const).sub continuous_const).prodMk
            (((continuous_bundleCover_v d).sub continuous_const).sub continuous_const))
      have h1 : ContinuousAt (fun p : BundleCover d ↦
          Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (n₀ : ℂ) * (p.u : ℂ))) p₀ :=
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_bundleCover_u d)))).continuousAt
      have h2 : ContinuousAt (fun p : BundleCover d ↦
          Complex.exp (Complex.I * (d : ℂ) *
            (phaseTerm (p.u - m₀ - 1 / 2) (p.v - n₀ - 1 / 2) : ℂ))) p₀ :=
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hph))).continuousAt
      have h3 : ContinuousAt (fun p : BundleCover d ↦ (cofactor l₀ (zMap p) ^ d)⁻¹) p₀ :=
        (hcofCont.pow d).inv₀ (by dsimp only [Pi.pow_apply]; rw [hcof0, one_pow]; exact one_ne_zero)
      have h4 : ContinuousAt (fun p : BundleCover d ↦
          Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ))) p₀ :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_bundleCover_s d)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_bundleCover_t d))))).continuousAt
      exact ((h1.mul h2).mul h3).mul h4
    have huCont : ContinuousAt (fun p : BundleCover d ↦
        2 * (℘[squarePeriodPair] (zMap p) / ℘'[squarePeriodPair] (zMap p))) p₀ := by
      refine continuousAt_const.mul ?_
      change ContinuousAt ((fun z ↦ ℘[squarePeriodPair] z / ℘'[squarePeriodPair] z) ∘ zMap) p₀
      exact ContinuousAt.comp (f := zMap)
        (squarePeriodPair.analyticAt_weierstrassP_div_derivWeierstrassP (.inr hz₀)).continuousAt
        hzCont.continuousAt
    have hwCont : ContinuousAt (fun p : BundleCover d ↦
        2 * (℘'[squarePeriodPair] (zMap p))⁻¹) p₀ := by
      refine continuousAt_const.mul ?_
      change ContinuousAt ((fun z ↦ (℘'[squarePeriodPair] z)⁻¹) ∘ zMap) p₀
      exact ContinuousAt.comp (f := zMap)
        (squarePeriodPair.analyticAt_inv_derivWeierstrassP (.inr hz₀)).continuousAt
        hzCont.continuousAt
    have hev_u : ∀ᶠ p in 𝓝 p₀, p.u ∈ Set.Ioo (m₀ : ℝ) (m₀ + 1) :=
      (isOpen_Ioo.preimage (continuous_bundleCover_u d)).mem_nhds ⟨by linarith, by linarith⟩
    have hev_v : ∀ᶠ p in 𝓝 p₀, p.v ∈ Set.Ioo (n₀ : ℝ) (n₀ + 1) :=
      (isOpen_Ioo.preimage (continuous_bundleCover_v d)).mem_nhds ⟨by linarith, by linarith⟩
    have hev_cof : ∀ᶠ p in 𝓝 p₀, cofactor l₀ (zMap p) ≠ 0 :=
      hcofCont.eventually_ne (by rw [hcof0]; exact one_ne_zero)
    have hev_deriv : ∀ᶠ p in 𝓝 p₀, zMap p ≠ l₀ → ℘'[squarePeriodPair] (zMap p) ≠ 0 :=
      hzCont.continuousAt.eventually
        (eventually_nhdsWithin_iff.mp (squarePeriodPair.eventually_derivWeierstrassP_ne_zero hl₀))
    have hev_eq : ∀ᶠ p in 𝓝 p₀, ∀ i : Fin 8,
        (forwardCoverMap d hd p).1 (bundleGen d i) =
          let u := 2 * (℘[squarePeriodPair] (zMap p) / ℘'[squarePeriodPair] (zMap p))
          let w := 2 * (℘'[squarePeriodPair] (zMap p))⁻¹
          let β := βLocal p
          let s := 1 + squareCoeff * u * w
          match i with
          | 0 => β * u ^ d
          | 1 => β ^ 2 * (u ^ (2 * d - 2) * s)
          | 2 => β ^ 3 * (u ^ (3 * d - 3) * s)
          | 3 => β ^ 2 * s ^ d
          | 4 => β ^ 3 * s ^ d
          | 5 => β ^ 4 * s ^ d
          | 6 => β ^ 3 * (u * s ^ d)
          | 7 => β ^ 3 * (w * s ^ d) := by
      filter_upwards [hev_u, hev_v, hev_cof, hev_deriv] with p hpu hpv hpcof hpderiv
      have hfu : ⌊p.u⌋ = m₀ := Int.floor_eq_iff.mpr ⟨hpu.1.le, hpu.2⟩
      have hfv : ⌊p.v⌋ = n₀ := Int.floor_eq_iff.mpr ⟨hpv.1.le, hpv.2⟩
      have hβ_ne : βLocal p ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
          (inv_ne_zero (pow_ne_zero d hpcof))) (Complex.exp_ne_zero _)
      by_cases hzp : zMap p ∈ squarePeriodPair.lattice
      · obtain ⟨huEq, hvEq⟩ := zCoord_mem_lattice_floor hzp
        rw [hfu] at huEq; rw [hfv] at hvEq
        have hzl : zMap p = l₀ := by
          simp only [zMap, zCoord, huEq, hvEq, hl₀_eq]; push_cast; ring
        have hβ0 : βLocal p =
            Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (⌊p.v⌋ : ℂ) * (p.u : ℂ)) *
              Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ)) := by
          simp only [βLocal, hfv, hzl, cofactor_self, one_pow, inv_one, mul_one,
            show p.u - (m₀ : ℝ) - 1 / 2 = 0 by linarith,
            show p.v - (n₀ : ℝ) - 1 / 2 = 0 by linarith,
            phaseTerm_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        have hu0 : 2 * (℘[squarePeriodPair] (zMap p) / ℘'[squarePeriodPair] (zMap p)) = 0 := by
          simp [squarePeriodPair.weierstrassP_coe ⟨_, hzp⟩]
        have hw0 : 2 * (℘'[squarePeriodPair] (zMap p))⁻¹ = 0 := by
          simp [squarePeriodPair.derivWeierstrassP_coe ⟨_, hzp⟩]
        have hzp' : zCoord p.u p.v ∈ squarePeriodPair.lattice := hzp
        intro i
        simp only [forwardCoverMap, hzp', ↓reduceDIte, hu0, hw0, ← hβ0]
        rw [mkBundleChar1_bundleGen]
      · have hne_l₀ : zMap p ≠ l₀ := fun h ↦ hzp (h ▸ hl₀)
        have hP'_ne : ℘'[squarePeriodPair] (zMap p) ≠ 0 := hpderiv hne_l₀
        have hw_ne : 2 * (℘'[squarePeriodPair] (zMap p))⁻¹ ≠ 0 :=
          mul_ne_zero two_ne_zero (inv_ne_zero hP'_ne)
        have hx_eq : ℘[squarePeriodPair] (zMap p) =
            (2 * (℘[squarePeriodPair] (zMap p) / ℘'[squarePeriodPair] (zMap p))) /
              (2 * (℘'[squarePeriodPair] (zMap p))⁻¹) := by
          field_simp [hP'_ne]
        have hy_eq : ℘'[squarePeriodPair] (zMap p) / 2 =
            1 / (2 * (℘'[squarePeriodPair] (zMap p))⁻¹) := by
          field_simp [hP'_ne]
        have hz_sub : zMap p - l₀ =
            ((p.u - m₀ - 1 / 2 : ℝ) : ℂ) + ((p.v - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I := by
          simp only [zMap, zCoord, hl₀_eq]; push_cast; ring
        have hαβ : psiSec d p.u p.v *
              Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ)) =
            βLocal p * (2 * (℘[squarePeriodPair] (zMap p) /
              ℘'[squarePeriodPair] (zMap p))) ^ d := by
          rw [two_mul_weierstrassP_div_deriv hl₀ (zMap p), hz_sub]
          have hpow : (-(((p.u - m₀ - 1 / 2 : ℝ) : ℂ) + ((p.v - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I) *
              cofactor l₀ (zMap p)) ^ d =
              (-1 : ℂ) ^ d * (((p.u - m₀ - 1 / 2 : ℝ) : ℂ) +
                ((p.v - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I) ^ d * cofactor l₀ (zMap p) ^ d := by
            rw [mul_pow, show -(((p.u - m₀ - 1 / 2 : ℝ) : ℂ) +
              ((p.v - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I) =
              (-1 : ℂ) * (((p.u - m₀ - 1 / 2 : ℝ) : ℂ) +
                ((p.v - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I) by ring, mul_pow]
          rw [hpow, psiSec_eq_formula]
          dsimp only [βLocal]
          rw [hfu, hfv]
          have hcf : cofactor l₀ (zMap p) ^ d ≠ 0 := pow_ne_zero d hpcof
          field_simp [hcf]
        have hchar_eq : forwardCoverMap d hd p =
            mkBundleChar1 d hd
              (2 * (℘[squarePeriodPair] (zMap p) / ℘'[squarePeriodPair] (zMap p)))
              (2 * (℘'[squarePeriodPair] (zMap p))⁻¹)
              (βLocal p)
              (chart1_equation_weierstrass (.inl hP'_ne)) hβ_ne := by
          have hzp' : zCoord p.u p.v ∉ squarePeriodPair.lattice := hzp
          simp only [forwardCoverMap, hzp', ↓reduceDIte]
          exact mkBundleChar0_eq_mkBundleChar1 d hd (equation_squareWeierstrass hzp)
            (mul_ne_zero (psiSec_ne_zero d hzp) (Complex.exp_ne_zero _))
            (chart1_equation_weierstrass (.inl hP'_ne)) hβ_ne hw_ne hx_eq hy_eq hαβ
        intro i
        rw [hchar_eq, mkBundleChar1_bundleGen]
    rw [continuousAt_iff_continuousAt_eval]
    intro i
    have hsCont : ContinuousAt (fun p : BundleCover d ↦
        1 + squareCoeff * (2 * (℘[squarePeriodPair] (zMap p) / ℘'[squarePeriodPair] (zMap p))) *
          (2 * (℘'[squarePeriodPair] (zMap p))⁻¹)) p₀ :=
      continuousAt_const.add ((continuousAt_const.mul huCont).mul hwCont)
    have htarget : ContinuousAt (fun p : BundleCover d ↦
        let u := 2 * (℘[squarePeriodPair] (zMap p) / ℘'[squarePeriodPair] (zMap p))
        let w := 2 * (℘'[squarePeriodPair] (zMap p))⁻¹
        let β := βLocal p
        let s := 1 + squareCoeff * u * w
        match i with
        | 0 => β * u ^ d
        | 1 => β ^ 2 * (u ^ (2 * d - 2) * s)
        | 2 => β ^ 3 * (u ^ (3 * d - 3) * s)
        | 3 => β ^ 2 * s ^ d
        | 4 => β ^ 3 * s ^ d
        | 5 => β ^ 4 * s ^ d
        | 6 => β ^ 3 * (u * s ^ d)
        | 7 => β ^ 3 * (w * s ^ d)) p₀ := by
      fin_cases i <;> dsimp only
      · exact hβCont.mul (huCont.pow d)
      · exact (hβCont.pow 2).mul ((huCont.pow (2 * d - 2)).mul hsCont)
      · exact (hβCont.pow 3).mul ((huCont.pow (3 * d - 3)).mul hsCont)
      · exact (hβCont.pow 2).mul (hsCont.pow d)
      · exact (hβCont.pow 3).mul (hsCont.pow d)
      · exact (hβCont.pow 4).mul (hsCont.pow d)
      · exact (hβCont.pow 3).mul (huCont.mul (hsCont.pow d))
      · exact (hβCont.pow 3).mul (hwCont.mul (hsCont.pow d))
    exact htarget.congr (hev_eq.mono fun p hp ↦ (hp i).symm)
  · let zMap : BundleCover d → ℂ := fun p ↦ zCoord p.u p.v
    have hzCont : Continuous zMap :=
      continuous_zCoord.comp ((continuous_bundleCover_u d).prodMk (continuous_bundleCover_v d))
    have hPCont : ContinuousAt (fun p : BundleCover d ↦ ℘[squarePeriodPair] (zMap p)) p₀ :=
      (squarePeriodPair.analyticOnNhd_weierstrassP (zMap p₀) hz₀).continuousAt.comp
        hzCont.continuousAt
    have hP'Cont : ContinuousAt (fun p : BundleCover d ↦ ℘'[squarePeriodPair] (zMap p) / 2) p₀ :=
      ((squarePeriodPair.analyticOnNhd_derivWeierstrassP (zMap p₀) hz₀).continuousAt.comp
        hzCont.continuousAt).div_const 2
    have hαCont : ContinuousAt (fun p : BundleCover d ↦
        psiSec d p.u p.v * Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ))) p₀ :=
      ((continuous_psiSec d).comp
        ((continuous_bundleCover_u d).prodMk (continuous_bundleCover_v d))).continuousAt.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_bundleCover_s d)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_bundleCover_t d))))).continuousAt
    have hev : ∀ᶠ p in 𝓝 p₀, zMap p ∉ squarePeriodPair.lattice :=
      hzCont.continuousAt.eventually
        (squarePeriodPair.isClosed_lattice.isOpen_compl.mem_nhds hz₀)
    rw [continuousAt_iff_continuousAt_eval]
    intro i
    have htarget : ContinuousAt (fun p : BundleCover d ↦
        let x := ℘[squarePeriodPair] (zMap p)
        let y := ℘'[squarePeriodPair] (zMap p) / 2
        let α := psiSec d p.u p.v * Complex.exp ((p.s : ℂ) + 2 * Real.pi * Complex.I * (p.t : ℂ))
        match i with
        | 0 => α
        | 1 => α ^ 2 * x
        | 2 => α ^ 3 * y
        | 3 => α ^ 2 * x ^ d
        | 4 => α ^ 3 * y ^ d
        | 5 => α ^ 4 * (x ^ 2 - squareCoeff) ^ d
        | 6 => α ^ 3 * (y ^ (d - 1) * x)
        | 7 => α ^ 3 * y ^ (d - 1)) p₀ := by
      fin_cases i <;> dsimp only
      · exact hαCont
      · exact (hαCont.pow 2).mul hPCont
      · exact (hαCont.pow 3).mul hP'Cont
      · exact (hαCont.pow 2).mul (hPCont.pow d)
      · exact (hαCont.pow 3).mul (hP'Cont.pow d)
      · exact (hαCont.pow 4).mul (((hPCont.pow 2).sub continuousAt_const).pow d)
      · exact (hαCont.pow 3).mul ((hP'Cont.pow (d - 1)).mul hPCont)
      · exact (hαCont.pow 3).mul (hP'Cont.pow (d - 1))
    refine htarget.congr (hev.mono fun p hp ↦ ?_)
    have hp' : zCoord p.u p.v ∉ squarePeriodPair.lattice := hp
    simp only [forwardCoverMap, hp', ↓reduceDIte]
    rw [mkBundleChar0_bundleGen]

private noncomputable def forwardModelMap (d : ℕ) (hd : 0 < d) :
    HeisenbergBundleModel d → BundleChar d :=
  Quotient.lift (forwardCoverMap d hd) fun p q h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp h
    exact forwardCoverMap_smul d hd g q

private lemma forwardModelMap_mk (d : ℕ) (hd : 0 < d) (p : BundleCover d) :
    forwardModelMap d hd (modelMk p) = forwardCoverMap d hd p := rfl

private lemma continuous_forwardModelMap (d : ℕ) (hd : 0 < d) :
    Continuous (forwardModelMap d hd) :=
  continuous_quot_lift _ (continuous_forwardCoverMap d hd)

end ForwardMap

/-! ### 4. Base projection, bijectivity, continuous inverse, and main theorems -/

section HomeomorphismAndFundamentalGroup

private lemma nonsingular_squareWeierstrass {x y : ℂ}
    (hxy : y ^ 2 = x ^ 3 - squareCoeff * x) :
    squarePeriodPair.weierstrassCurve.toAffine.Nonsingular x y := by
  have ha1 := squarePeriodPair.weierstrassCurve_a₁
  have ha2 := squarePeriodPair.weierstrassCurve_a₂
  have ha3 := squarePeriodPair.weierstrassCurve_a₃
  have ha4 : squarePeriodPair.weierstrassCurve.toAffine.a₄ = -squareCoeff := by
    rw [squareCoeff_eq]; exact squarePeriodPair.weierstrassCurve_a₄
  have ha6 : squarePeriodPair.weierstrassCurve.toAffine.a₆ = 0 := by
    rw [show squarePeriodPair.weierstrassCurve.toAffine.a₆ = -(squarePeriodPair.g₃ / 4) from
      squarePeriodPair.weierstrassCurve_a₆, squarePeriodPair_g₃_eq_zero]
    norm_num
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  simp only [ha1, ha2, ha3, ha4, ha6, zero_mul, add_zero, neg_mul]
  refine ⟨by linear_combination hxy, ?_⟩
  by_contra h
  push Not at h
  rcases h with ⟨hX, hY⟩
  have hy0 : y = 0 := by linear_combination (1 / 2 : ℂ) * hY
  have hx3 : x ^ 3 = squareCoeff * x := by rw [hy0] at hxy; linear_combination -hxy
  have h3x2 : 3 * x ^ 2 = squareCoeff := by linear_combination -hX
  have h2a : 2 * squareCoeff * x = 0 := by linear_combination -3 * hx3 + x * h3x2
  have hx0 : x = 0 := (mul_eq_zero.mp h2a).resolve_left
    fun h2 ↦ squareCoeff_ne_zero (by linear_combination (1 / 2 : ℂ) * h2)
  rw [hx0] at h3x2
  exact squareCoeff_ne_zero (by linear_combination -h3x2)

private lemma toProjective_injective {P Q : squarePeriodPair.weierstrassCurve.toAffine.Point}
    (h : P.toProjective = Q.toProjective) : P = Q :=
  (Projective.Point.toAffineAddEquiv
    squarePeriodPair.weierstrassCurve.toProjective).symm.injective h

private lemma toProjective_zero :
    (0 : squarePeriodPair.weierstrassCurve.toAffine.Point).toProjective = 0 :=
  map_zero (Projective.Point.toAffineAddEquiv squarePeriodPair.weierstrassCurve.toProjective).symm

private noncomputable def baseProj (d : ℕ) (φ : BundleChar d) :
    squarePeriodPair.weierstrassCurve.toProjective.Point :=
  if h1 : φ.1 (gen1 d) ≠ 0 then
    let α := φ.1 (gen1 d)
    (WeierstrassCurve.Affine.Point.some (φ.1 (gen2 d) / α ^ 2) (φ.1 (gen3 d) / α ^ 3)
      (nonsingular_squareWeierstrass (bundleChar_eq_mkBundleChar0 d φ h1).choose)).toProjective
  else 0

private lemma baseProj_of_ne_zero (d : ℕ) (φ : BundleChar d) (h1 : φ.1 (gen1 d) ≠ 0) :
    baseProj d φ = (WeierstrassCurve.Affine.Point.some (φ.1 (gen2 d) / φ.1 (gen1 d) ^ 2)
      (φ.1 (gen3 d) / φ.1 (gen1 d) ^ 3)
      (nonsingular_squareWeierstrass
        (bundleChar_eq_mkBundleChar0 d φ h1).choose)).toProjective := by
  unfold baseProj; split_ifs; rfl

private lemma baseProj_of_eq_zero (d : ℕ) (φ : BundleChar d) (h1 : φ.1 (gen1 d) = 0) :
    baseProj d φ = 0 := by
  unfold baseProj; split_ifs with h
  · exact absurd h1 h
  · rfl

private lemma baseProj_mkBundleChar0 (d : ℕ) {x y α : ℂ}
    (hxy : y ^ 2 = x ^ 3 - squareCoeff * x) (hα : α ≠ 0) :
    baseProj d (mkBundleChar0 d x y α hxy hα) =
      (Affine.Point.some x y (nonsingular_squareWeierstrass hxy)).toProjective := by
  have h1 : (mkBundleChar0 d x y α hxy hα).1 (gen1 d) ≠ 0 := by
    simpa [PuncturedLineBundle.mkChar0_gen1] using hα
  have hx : (mkBundleChar0 d x y α hxy hα).1 (gen2 d) /
      (mkBundleChar0 d x y α hxy hα).1 (gen1 d) ^ 2 = x := by
    simp only [PuncturedLineBundle.mkChar0_gen1, PuncturedLineBundle.mkChar0_gen2]; field_simp [hα]
  have hy : (mkBundleChar0 d x y α hxy hα).1 (gen3 d) /
      (mkBundleChar0 d x y α hxy hα).1 (gen1 d) ^ 3 = y := by
    simp only [PuncturedLineBundle.mkChar0_gen1, PuncturedLineBundle.mkChar0_gen3]; field_simp [hα]
  rw [baseProj_of_ne_zero d _ h1]; congr 1; simp only [hx, hy]

private lemma baseProj_mkBundleChar1_zero (d : ℕ) (hd : 0 < d) {β : ℂ} (hβ : β ≠ 0) :
    baseProj d (mkBundleChar1 d hd 0 0 β (by simp) hβ) = 0 :=
  baseProj_of_eq_zero d _ (by simp [PuncturedLineBundle.mkChar1_gen1, zero_pow hd.ne'])

private lemma baseProj_forwardCoverMap (d : ℕ) (hd : 0 < d) (p : BundleCover d) :
    baseProj d (forwardCoverMap d hd p) =
      (squarePeriodPair.weierstrassPoint (zCoord p.u p.v)).toProjective := by
  by_cases hz : zCoord p.u p.v ∈ squarePeriodPair.lattice
  · simp only [forwardCoverMap, hz, ↓reduceDIte]
    rw [baseProj_mkBundleChar1_zero, squarePeriodPair.weierstrassPoint_of_mem hz]; rfl
  · simp only [forwardCoverMap, hz, ↓reduceDIte]
    rw [baseProj_mkBundleChar0, squarePeriodPair.weierstrassPoint_of_notMem hz]

private lemma continuous_baseProj (d : ℕ) (hd : 0 < d) : Continuous (baseProj d) := by
  rw [continuous_iff_continuousAt]
  intro φ₀
  by_cases h1 : φ₀.1 (gen1 d) ≠ 0
  · let P : BundleChar d → Fin 3 → ℂ := fun φ ↦
      ![φ.1 (gen2 d) / φ.1 (gen1 d) ^ 2, φ.1 (gen3 d) / φ.1 (gen1 d) ^ 3, 1]
    have hP : ContinuousAt P φ₀ := by
      rw [continuousAt_pi]; intro i; fin_cases i
      · exact (continuous_bundleChar_eval d (gen2 d)).continuousAt.div
          ((continuous_bundleChar_eval d (gen1 d)).continuousAt.pow 2) (pow_ne_zero 2 h1)
      · exact (continuous_bundleChar_eval d (gen3 d)).continuousAt.div
          ((continuous_bundleChar_eval d (gen1 d)).continuousAt.pow 3) (pow_ne_zero 3 h1)
      · exact continuousAt_const
    refine Projective.Point.continuousAt_of_eventually_eq_mk hP ?_
    have hev := (continuous_bundleChar_eval d (gen1 d)).continuousAt.eventually_ne h1
    filter_upwards [hev] with φ hφ1
    have hxy := (bundleChar_eq_mkBundleChar0 d φ hφ1).choose
    have hns : squarePeriodPair.weierstrassCurve.toProjective.Nonsingular (P φ) :=
      (Projective.nonsingular_some _ _).mpr (nonsingular_squareWeierstrass hxy)
    refine ⟨hns, ?_⟩
    apply (Projective.Point.toAffineAddEquiv
      squarePeriodPair.weierstrassCurve.toProjective).injective
    rw [Projective.Point.toAffineAddEquiv_apply, Projective.Point.toAffineLift_eq,
      Projective.Point.toAffine_some hns, baseProj_of_ne_zero d φ hφ1]
    exact ((Projective.Point.toAffineAddEquiv
      squarePeriodPair.weierstrassCurve.toProjective).apply_symm_apply _).symm
  · push Not at h1
    have h5 : φ₀.1 (gen5 d) ≠ 0 := φ₀.2.resolve_left (not_not.mpr h1)
    let P : BundleChar d → Fin 3 → ℂ := fun φ ↦
      ![φ.1 (gen7 d) / φ.1 (gen5 d), 1, φ.1 (gen8 d) / φ.1 (gen5 d)]
    have hP : ContinuousAt P φ₀ := by
      rw [continuousAt_pi]; intro i; fin_cases i
      · exact (continuous_bundleChar_eval d (gen7 d)).continuousAt.div
          (continuous_bundleChar_eval d (gen5 d)).continuousAt h5
      · exact continuousAt_const
      · exact (continuous_bundleChar_eval d (gen8 d)).continuousAt.div
          (continuous_bundleChar_eval d (gen5 d)).continuousAt h5
    refine Projective.Point.continuousAt_of_eventually_eq_mk hP ?_
    have hev := (continuous_bundleChar_eval d (gen5 d)).continuousAt.eventually_ne h5
    filter_upwards [hev] with φ hφ5
    obtain ⟨huw, hβ, hφEq⟩ := bundleChar_eq_mkBundleChar1 d hd φ hφ5
    set u := φ.1 (gen7 d) / φ.1 (gen5 d)
    set w := φ.1 (gen8 d) / φ.1 (gen5 d)
    set β := φ.1 (gen6 d) / φ.1 (gen5 d)
    by_cases hφ1 : φ.1 (gen1 d) = 0
    · have hu0 : u = 0 := by
        have hg1 : φ.1 (gen1 d) = β * u ^ d := by
          rw [hφEq]; exact PuncturedLineBundle.mkChar1_gen1 squareCoeff d hd u w β huw hβ
        rw [hφ1] at hg1
        exact pow_eq_zero_iff hd.ne' |>.mp ((mul_eq_zero.mp hg1.symm).resolve_left hβ)
      have hw0 : w = 0 := by
        rw [hu0, zero_pow three_ne_zero] at huw
        simpa using huw.symm
      have hP0 : P φ = ![0, 1, 0] := by
        ext i; fin_cases i <;> simp [P, u, w, hu0, hw0]
      have hns : squarePeriodPair.weierstrassCurve.toProjective.Nonsingular (P φ) := by
        rw [hP0]; exact Projective.nonsingular_zero
      refine ⟨hns, ?_⟩
      apply (Projective.Point.toAffineAddEquiv
        squarePeriodPair.weierstrassCurve.toProjective).injective
      rw [Projective.Point.toAffineAddEquiv_apply, Projective.Point.toAffineLift_eq, hP0,
        Projective.Point.toAffine_zero, baseProj_of_eq_zero d φ hφ1,
        Projective.Point.toAffineAddEquiv_apply, Projective.Point.toAffineLift_zero]
    · have hw_ne : w ≠ 0 := by
        intro hw0
        have huw0 : u ^ 3 = 0 := by rw [hw0] at huw; simpa using huw
        have hu0 : u = 0 := pow_eq_zero_iff three_ne_zero |>.mp huw0
        have hg1 : φ.1 (gen1 d) = β * u ^ d := by
          rw [hφEq]; exact PuncturedLineBundle.mkChar1_gen1 squareCoeff d hd u w β huw hβ
        rw [hu0, zero_pow hd.ne', mul_zero] at hg1
        exact hφ1 hg1
      have hxy : (1 / w) ^ 2 = (u / w) ^ 3 - squareCoeff * (u / w) := by
        field_simp [hw_ne]
        linear_combination -huw
      have hα_ne : β * u ^ d ≠ 0 := by
        have hg1 : φ.1 (gen1 d) = β * u ^ d := by
          rw [hφEq]; exact PuncturedLineBundle.mkChar1_gen1 squareCoeff d hd u w β huw hβ
        exact hg1 ▸ hφ1
      have hchar0 : φ = mkBundleChar0 d (u / w) (1 / w) (β * u ^ d) hxy hα_ne := by
        rw [hφEq]
        exact (mkBundleChar0_eq_mkBundleChar1 d hd hxy hα_ne huw hβ hw_ne rfl rfl rfl).symm
      have h8ne : φ.1 (gen8 d) ≠ 0 := fun h8 ↦ hw_ne (by simp [w, h8])
      have hPsmul : P φ = w • ![u / w, 1 / w, 1] := by
        ext i; fin_cases i <;>
          simp only [P, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, u, w] <;>
          field_simp [h8ne, hφ5]
      have hns0 : squarePeriodPair.weierstrassCurve.toProjective.Nonsingular ![u / w, 1 / w, 1] :=
        (Projective.nonsingular_some _ _).mpr (nonsingular_squareWeierstrass hxy)
      have hns : squarePeriodPair.weierstrassCurve.toProjective.Nonsingular (P φ) := by
        rw [hPsmul]; exact (Projective.nonsingular_smul _ hw_ne.isUnit).mpr hns0
      refine ⟨hns, ?_⟩
      apply (Projective.Point.toAffineAddEquiv
        squarePeriodPair.weierstrassCurve.toProjective).injective
      rw [Projective.Point.toAffineAddEquiv_apply, Projective.Point.toAffineLift_eq, hPsmul,
        Projective.Point.toAffine_smul _ hw_ne.isUnit, Projective.Point.toAffine_some hns0,
        hchar0, baseProj_mkBundleChar0]
      exact (Projective.Point.toAffineAddEquiv
        squarePeriodPair.weierstrassCurve.toProjective).apply_symm_apply _ |>.symm

private lemma exists_s_t_exp_eq {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∃ s t : ℝ, Complex.exp ((s : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) = ζ := by
  refine ⟨Real.log ‖ζ‖, Complex.arg ζ / (2 * Real.pi), ?_⟩
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hζ)]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [show 2 * Real.pi * Complex.I * ((Complex.arg ζ / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg ζ : ℂ) * Complex.I by push_cast; field_simp [h2pi]]
  exact Complex.norm_mul_exp_arg_mul_I ζ

private lemma bijective_forwardModelMap (d : ℕ) (hd : 0 < d) :
    Function.Bijective (forwardModelMap d hd) := by
  constructor
  · intro x₁ x₂ hEq
    induction x₁ using Quotient.inductionOn with
    | _ p₁ =>
      induction x₂ using Quotient.inductionOn with
      | _ p₂ =>
        change forwardCoverMap d hd p₁ = forwardCoverMap d hd p₂ at hEq
        have hbase := congrArg (baseProj d) hEq
        rw [baseProj_forwardCoverMap, baseProj_forwardCoverMap] at hbase
        have haff :=
          (Projective.Point.toAffineAddEquiv
            squarePeriodPair.weierstrassCurve.toProjective).symm.injective hbase
        have hdiff : zCoord p₁.u p₁.v - zCoord p₂.u p₂.v ∈ squarePeriodPair.lattice :=
          squarePeriodPair.weierstrassPoint_eq_weierstrassPoint_iff.mp haff
        obtain ⟨m, n, hmn⟩ := (mem_squareLattice_iff _).mp hdiff
        have hre := congrArg Complex.re hmn
        have him := congrArg Complex.im hmn
        simp only [Complex.sub_re, Complex.sub_im, zCoord_re, zCoord_im, Complex.add_re,
          Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
        let p₂' : BundleCover d := (⟨m, n, 0⟩ : HeisenbergLattice d) • p₂
        have hu' : p₂'.u = p₁.u := by simp only [p₂', smul_bundleCover_u]; linarith
        have hv' : p₂'.v = p₁.v := by simp only [p₂', smul_bundleCover_v]; linarith
        have hEq' : forwardCoverMap d hd p₁ = forwardCoverMap d hd p₂' := by
          rw [hEq, forwardCoverMap_smul]
        have hexp_eq : Complex.exp ((p₁.s : ℂ) + 2 * Real.pi * Complex.I * (p₁.t : ℂ)) =
            Complex.exp ((p₂'.s : ℂ) + 2 * Real.pi * Complex.I * (p₂'.t : ℂ)) := by
          by_cases hz : zCoord p₁.u p₁.v ∈ squarePeriodPair.lattice
          · have hz' : zCoord p₂'.u p₂'.v ∈ squarePeriodPair.lattice := by rwa [hu', hv']
            have h5 := congrArg (fun φ : BundleChar d ↦ φ.1 (gen5 d)) hEq'
            have h6 := congrArg (fun φ : BundleChar d ↦ φ.1 (gen6 d)) hEq'
            simp only [forwardCoverMap, hz, hz', ↓reduceDIte, PuncturedLineBundle.mkChar1_gen5,
              PuncturedLineBundle.mkChar1_gen6, mul_zero, add_zero, one_pow, mul_one] at h5 h6
            set β₁ := Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) *
                (⌊p₁.v⌋ : ℂ) * (p₁.u : ℂ)) *
              Complex.exp ((p₁.s : ℂ) + 2 * Real.pi * Complex.I * (p₁.t : ℂ))
            set β₂ := Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) *
                (⌊p₂'.v⌋ : ℂ) * (p₂'.u : ℂ)) *
              Complex.exp ((p₂'.s : ℂ) + 2 * Real.pi * Complex.I * (p₂'.t : ℂ))
            have hβ₁_ne : β₁ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
            have hβ_eq : β₁ = β₂ := by
              have hmul : β₁ ^ 3 * β₁ = β₁ ^ 3 * β₂ := by
                calc β₁ ^ 3 * β₁ = β₁ ^ 4 := by ring
                  _ = β₂ ^ 4 := h6
                  _ = β₂ ^ 3 * β₂ := by ring
                  _ = β₁ ^ 3 * β₂ := by rw [h5]
              exact mul_left_cancel₀ (pow_ne_zero 3 hβ₁_ne) hmul
            simp only [β₁, β₂, hu', hv'] at hβ_eq
            exact mul_left_cancel₀ (Complex.exp_ne_zero _) hβ_eq
          · have h1 := congrArg (fun φ : BundleChar d ↦ φ.1 (gen1 d)) hEq'
            simp only [forwardCoverMap, hz, hu', hv', ↓reduceDIte,
              PuncturedLineBundle.mkChar0_gen1] at h1
            exact mul_left_cancel₀ (psiSec_ne_zero d hz) h1
        have hs_eq : p₁.s = p₂'.s :=
          Real.exp_injective (by simpa [Complex.norm_exp] using congrArg (fun z : ℂ ↦ ‖z‖) hexp_eq)
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
        have ht_eq : p₁.t = p₂'.t + k := by
          have him' : 2 * Real.pi * p₁.t = 2 * Real.pi * p₂'.t + k * (2 * Real.pi) := by
            simpa using congrArg Complex.im hk
          exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
        have hsmul : (⟨0, 0, k⟩ : HeisenbergLattice d) • p₂' = p₁ := by
          ext
          · simp [smul_bundleCover_u, hu']
          · simp [smul_bundleCover_v, hv']
          · simp [smul_bundleCover_t, ht_eq]
          · simp [smul_bundleCover_s, hs_eq]
        change modelMk p₁ = modelMk p₂
        rw [← hsmul, modelMk_smul, modelMk_smul]
  · intro φ
    by_cases h1 : φ.1 (gen1 d) ≠ 0
    · obtain ⟨hxy, hφEq⟩ := bundleChar_eq_mkBundleChar0 d φ h1
      set α := φ.1 (gen1 d)
      set x := φ.1 (gen2 d) / α ^ 2
      set y := φ.1 (gen3 d) / α ^ 3
      obtain ⟨z₀, hz₀⟩ := squarePeriodPair.weierstrassPoint_surjective
        (WeierstrassCurve.Affine.Point.some x y (nonsingular_squareWeierstrass hxy))
      have hz₀_not : z₀ ∉ squarePeriodPair.lattice := by
        intro hm
        rw [squarePeriodPair.weierstrassPoint_of_mem hm] at hz₀
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hz₀.symm
      rw [squarePeriodPair.weierstrassPoint_of_notMem hz₀_not] at hz₀
      have hx_eq : ℘[squarePeriodPair] z₀ = x := by injection hz₀
      have hy_eq : ℘'[squarePeriodPair] z₀ / 2 = y := by injection hz₀
      let u := z₀.re + 1 / 2
      let v := z₀.im + 1 / 2
      have hzuv : zCoord u v = z₀ := by apply Complex.ext <;> simp [zCoord_re, zCoord_im, u, v]
      have hzuv_not : zCoord u v ∉ squarePeriodPair.lattice := hzuv ▸ hz₀_not
      have hψ_ne : psiSec d u v ≠ 0 := psiSec_ne_zero d hzuv_not
      obtain ⟨s, t, hst⟩ := exists_s_t_exp_eq (div_ne_zero h1 hψ_ne)
      refine ⟨modelMk ⟨u, v, t, s⟩, ?_⟩
      rw [forwardModelMap_mk]
      simp only [forwardCoverMap, hzuv_not, ↓reduceDIte]
      rw [hφEq]
      apply bundleChar_ext
      intro i
      have hα_eq : psiSec d u v *
          Complex.exp ((s : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) = α := by
        rw [hst, mul_div_cancel₀ _ hψ_ne]
      have hx_uv : ℘[squarePeriodPair] (zCoord u v) = x := by rw [hzuv]; exact hx_eq
      have hy_uv : ℘'[squarePeriodPair] (zCoord u v) / 2 = y := by rw [hzuv]; exact hy_eq
      rw [mkBundleChar0_bundleGen, mkBundleChar0_bundleGen, hx_uv, hy_uv, hα_eq]
    · push Not at h1
      have h5 : φ.1 (gen5 d) ≠ 0 := φ.2.resolve_left (not_not.mpr h1)
      obtain ⟨huw, hβ, hφEq⟩ := bundleChar_eq_mkBundleChar1 d hd φ h5
      set u := φ.1 (gen7 d) / φ.1 (gen5 d)
      set w := φ.1 (gen8 d) / φ.1 (gen5 d)
      set β := φ.1 (gen6 d) / φ.1 (gen5 d)
      have hu0 : u = 0 := by
        have hg1 : φ.1 (gen1 d) = β * u ^ d := by
          rw [hφEq]; exact PuncturedLineBundle.mkChar1_gen1 squareCoeff d hd u w β huw hβ
        rw [h1] at hg1
        exact pow_eq_zero_iff hd.ne' |>.mp ((mul_eq_zero.mp hg1.symm).resolve_left hβ)
      have hw0 : w = 0 := by
        rw [hu0, zero_pow three_ne_zero] at huw
        simpa using huw.symm
      obtain ⟨s, t, hst⟩ := exists_s_t_exp_eq hβ
      have hz0 : zCoord (1 / 2) (1 / 2) ∈ squarePeriodPair.lattice :=
        (zCoord_mem_lattice_iff _ _).mpr ⟨0, 0, by norm_num, by norm_num⟩
      refine ⟨modelMk ⟨1 / 2, 1 / 2, t, s⟩, ?_⟩
      rw [forwardModelMap_mk]
      simp only [forwardCoverMap, hz0, ↓reduceDIte]
      have hfl : (⌊(1 / 2 : ℝ)⌋ : ℤ) = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      have hβ_eq : Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) *
            (⌊(1 / 2 : ℝ)⌋ : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) = β := by
        rw [hfl, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, hst]
      dsimp only [u, w, β] at hu0 hw0 hβ_eq
      conv_rhs => rw [hφEq]
      apply bundleChar_ext
      intro i
      rw [mkBundleChar1_bundleGen, mkBundleChar1_bundleGen, hu0, hw0, hβ_eq]

private noncomputable def unitCircleOfNeZero {ζ : ℂ} (hζ : ζ ≠ 0) : Circle :=
  ⟨ζ / (‖ζ‖ : ℂ), by
    change _ ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg ζ), div_self (norm_ne_zero_iff.mpr hζ)]⟩

private noncomputable def unitPhaseOfNeZero {ζ : ℂ} (hζ : ζ ≠ 0) : AddCircle (1 : ℝ) :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (unitCircleOfNeZero hζ)

private lemma exp_log_norm_mul_addCircle_eq {ζ : ℂ} (hζ : ζ ≠ 0) {t : ℝ}
    (ht : (t : AddCircle (1 : ℝ)) = unitPhaseOfNeZero hζ) :
    Complex.exp ((Real.log ‖ζ‖ : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) = ζ := by
  have hcirc := congrArg (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) ht
  rw [unitPhaseOfNeZero, (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).apply_symm_apply,
    AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one] at hcirc
  have hval := congrArg (fun c : Circle ↦ (c : ℂ)) hcirc
  simp only [Circle.coe_exp, unitCircleOfNeZero] at hval
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hζ)]
  have harg : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, hval]
  have hnorm_ne : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hζ)
  exact mul_div_cancel₀ ζ hnorm_ne

private lemma exists_local_zLift (d : ℕ) (hd : 0 < d) (φ₀ : BundleChar d) :
    ∃ (W₀ : Set (BundleChar d)) (_ : IsOpen W₀) (_ : φ₀ ∈ W₀)
      (z₀ : ℂ) (zLift : BundleChar d → ℂ),
      ContinuousOn zLift W₀ ∧
      zLift φ₀ = z₀ ∧
      (∀ φ ∈ W₀, dist (zLift φ) z₀ < 1 / 4) ∧
      (∀ φ ∈ W₀, (squarePeriodPair.weierstrassPoint (zLift φ)).toProjective = baseProj d φ) := by
  let torusMap : BundleChar d → ℂ ⧸ squarePeriodPair.lattice.toAddSubgroup :=
    squarePeriodPair.weierstrassPointContinuousAddEquiv.symm ∘ baseProj d
  have htorusCont : Continuous torusMap :=
    squarePeriodPair.weierstrassPointContinuousAddEquiv.symm.continuous.comp
      (continuous_baseProj d hd)
  obtain ⟨z₀, hz₀⟩ := QuotientAddGroup.mk_surjective (torusMap φ₀)
  let B : Set ℂ := Metric.ball z₀ (1 / 4)
  let qMap : B → ℂ ⧸ squarePeriodPair.lattice.toAddSubgroup := fun w ↦ (w.1 : ℂ ⧸ _)
  have hqCont : Continuous qMap := QuotientAddGroup.continuous_mk.comp continuous_subtype_val
  have hqInj : Function.Injective qMap := by
    intro w₁ w₂ hEq
    have hmem : w₁.1 - w₂.1 ∈ squarePeriodPair.lattice := by
      have hsub := QuotientAddGroup.eq.mp hEq
      have hneg : -(w₁.1 - w₂.1) ∈ squarePeriodPair.lattice.toAddSubgroup := by
        simpa [sub_eq_add_neg, add_comm] using hsub
      exact squarePeriodPair.lattice.neg_mem_iff.mp hneg
    obtain ⟨m, n, hmn⟩ := (mem_squareLattice_iff _).mp hmem
    have hdist : ‖w₁.1 - w₂.1‖ < 1 / 2 := by
      rw [← dist_eq_norm]
      have h1 : dist w₁.1 z₀ < 1 / 4 := w₁.2
      have h2 : dist z₀ w₂.1 < 1 / 4 := by rw [dist_comm]; exact w₂.2
      linarith [dist_triangle w₁.1 z₀ w₂.1]
    have hm_abs : |(m : ℝ)| < 1 / 2 := by
      have hre : (w₁.1 - w₂.1).re = m := by
        rw [hmn]; simp
      calc |(m : ℝ)| = |(w₁.1 - w₂.1).re| := by rw [hre]
        _ ≤ ‖w₁.1 - w₂.1‖ := Complex.abs_re_le_norm _
        _ < 1 / 2 := hdist
    have hn_abs : |(n : ℝ)| < 1 / 2 := by
      have him : (w₁.1 - w₂.1).im = n := by
        rw [hmn]; simp
      calc |(n : ℝ)| = |(w₁.1 - w₂.1).im| := by rw [him]
        _ ≤ ‖w₁.1 - w₂.1‖ := Complex.abs_im_le_norm _
        _ < 1 / 2 := hdist
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    have hdiff0 : w₁.1 - w₂.1 = 0 := by rw [hmn, hm0, hn0]; simp
    exact Subtype.ext (sub_eq_zero.mp hdiff0)
  have hqOpen : IsOpenMap qMap :=
    QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap.comp
      Metric.isOpen_ball.isOpenMap_subtype_val
  have hqEmb : Topology.IsOpenEmbedding qMap :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hqCont hqInj hqOpen
  let eB : B ≃ₜ Set.range qMap := hqEmb.isEmbedding.toHomeomorph
  let W₀ : Set (BundleChar d) := torusMap ⁻¹' Set.range qMap
  have hW₀_open : IsOpen W₀ := hqEmb.isOpen_range.preimage htorusCont
  have hW₀_mem : φ₀ ∈ W₀ := ⟨⟨z₀, Metric.mem_ball_self (by norm_num)⟩, hz₀⟩
  let zLift : BundleChar d → ℂ := fun φ ↦
    @dite _ (φ ∈ W₀) (Classical.propDecidable _) (fun h ↦ (eB.symm ⟨torusMap φ, h⟩).1) (fun _ ↦ z₀)
  refine ⟨W₀, hW₀_open, hW₀_mem, z₀, zLift, ?_, ?_, ?_, ?_⟩
  · have hsubCont : Continuous (fun φ : W₀ ↦ ((eB.symm ⟨torusMap φ.1, φ.2⟩ : B) : ℂ)) :=
      continuous_subtype_val.comp (eB.symm.continuous.comp
        (Continuous.subtype_mk (htorusCont.comp continuous_subtype_val) _))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hsubCont.congr fun φ ↦ ?_
    simp [zLift, φ.2]
  · simp only [zLift, hW₀_mem, ↓reduceDIte]
    have hEq : eB ⟨z₀, Metric.mem_ball_self (by norm_num)⟩ = ⟨torusMap φ₀, hW₀_mem⟩ :=
      Subtype.ext (by simpa [eB, qMap] using hz₀)
    have hsym := congrArg (fun w : B ↦ w.1) (eB.symm_apply_eq.mpr hEq.symm)
    exact hsym
  · intro φ hφ
    simp only [zLift, hφ, ↓reduceDIte]
    exact (eB.symm ⟨torusMap φ, hφ⟩).2
  · intro φ hφ
    simp only [zLift, hφ, ↓reduceDIte]
    have hEq := congrArg Subtype.val (eB.apply_symm_apply ⟨torusMap φ, hφ⟩)
    change (squarePeriodPair.weierstrassPoint (eB.symm ⟨torusMap φ, hφ⟩).1).toProjective =
      baseProj d φ
    rw [← squarePeriodPair.weierstrassPointContinuousAddEquiv_mk]
    change squarePeriodPair.weierstrassPointContinuousAddEquiv
      (qMap (eB.symm ⟨torusMap φ, hφ⟩)) = baseProj d φ
    rw [show qMap (eB.symm ⟨torusMap φ, hφ⟩) = torusMap φ from hEq]
    exact squarePeriodPair.weierstrassPointContinuousAddEquiv.apply_symm_apply (baseProj d φ)

private lemma continuous_symm_forwardModelMap (d : ℕ) (hd : 0 < d) :
    Continuous
      (Equiv.ofBijective (forwardModelMap d hd) (bijective_forwardModelMap d hd)).symm := by
  let e : HeisenbergBundleModel d ≃ BundleChar d :=
    Equiv.ofBijective (forwardModelMap d hd) (bijective_forwardModelMap d hd)
  rw [continuous_iff_continuousAt]
  intro φ₀
  obtain ⟨W₀, hW₀_open, hW₀_mem, z₀, zLift, hzCont, hzLift0, hzDist, hzBase⟩ :=
    exists_local_zLift d hd φ₀
  let uLift : BundleChar d → ℝ := fun φ ↦ (zLift φ).re + 1 / 2
  let vLift : BundleChar d → ℝ := fun φ ↦ (zLift φ).im + 1 / 2
  have huCont : ContinuousOn uLift W₀ :=
    (Complex.continuous_re.comp_continuousOn hzCont).add continuousOn_const
  have hvCont : ContinuousOn vLift W₀ :=
    (Complex.continuous_im.comp_continuousOn hzCont).add continuousOn_const
  have hzCoord_lift : ∀ φ, zCoord (uLift φ) (vLift φ) = zLift φ := fun φ ↦ by
    apply Complex.ext
    · simp [zCoord_re, uLift]
    · simp [zCoord_im, vLift]
  by_cases h1 : φ₀.1 (gen1 d) ≠ 0
  · let W : Set (BundleChar d) := W₀ ∩ {φ | φ.1 (gen1 d) ≠ 0}
    have hW_open : IsOpen W :=
      hW₀_open.inter (isOpen_ne.preimage (continuous_bundleChar_eval d (gen1 d)))
    have hW_mem : φ₀ ∈ W := ⟨hW₀_mem, h1⟩
    have hnotLat : ∀ φ ∈ W, zCoord (uLift φ) (vLift φ) ∉ squarePeriodPair.lattice := by
      intro φ hφ hmem
      have hbp := hzBase φ hφ.1
      rw [← hzCoord_lift φ, squarePeriodPair.weierstrassPoint_of_mem hmem,
        baseProj_of_ne_zero d φ hφ.2] at hbp
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ (toProjective_injective hbp).symm
    let ζMap : BundleChar d → ℂ := fun φ ↦ φ.1 (gen1 d) / psiSec d (uLift φ) (vLift φ)
    have hζ_ne : ∀ φ ∈ W, ζMap φ ≠ 0 := fun φ hφ ↦
      div_ne_zero hφ.2 (psiSec_ne_zero d (hnotLat φ hφ))
    have hζCont : ContinuousOn ζMap W := by
      refine ((continuous_bundleChar_eval d (gen1 d)).continuousOn).div
        ((continuous_psiSec d).comp_continuousOn ((huCont.mono Set.inter_subset_left).prodMk
          (hvCont.mono Set.inter_subset_left)))
        (fun φ hφ ↦ psiSec_ne_zero d (hnotLat φ hφ))
    let localInv : BundleChar d → HeisenbergBundleModel d := fun φ ↦
      @dite _ (φ ∈ W) (Classical.propDecidable _) (fun h ↦
        mkModZ d ((uLift φ, vLift φ), unitPhaseOfNeZero (hζ_ne φ h), Real.log ‖ζMap φ‖))
        (fun _ ↦ e.symm φ₀)
    have hlocalCont : ContinuousOn localInv W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsubζ : Continuous (fun φ : W ↦ ζMap φ.1) :=
        continuousOn_iff_continuous_domRestrict.mp hζCont
      have hsubU : Continuous (fun φ : W ↦ uLift φ.1) :=
        continuousOn_iff_continuous_domRestrict.mp (huCont.mono Set.inter_subset_left)
      have hsubV : Continuous (fun φ : W ↦ vLift φ.1) :=
        continuousOn_iff_continuous_domRestrict.mp (hvCont.mono Set.inter_subset_left)
      have hsubNorm : Continuous (fun φ : W ↦ ‖ζMap φ.1‖) := continuous_norm.comp hsubζ
      have hsubCirc : Continuous (fun φ : W ↦ unitCircleOfNeZero (hζ_ne φ.1 φ.2)) :=
        Continuous.subtype_mk
          (hsubζ.div (Complex.continuous_ofReal.comp hsubNorm) fun φ ↦ by
            dsimp only [Function.comp_apply]
            exact_mod_cast (norm_ne_zero_iff.mpr (hζ_ne φ.1 φ.2))) _
      have hsubS : Continuous (fun φ : W ↦ Real.log ‖ζMap φ.1‖) :=
        Real.continuousOn_log.comp_continuous hsubNorm
          fun φ ↦ norm_ne_zero_iff.mpr (hζ_ne φ.1 φ.2)
      have hmain : Continuous (fun φ : W ↦
          mkModZ d ((uLift φ.1, vLift φ.1), unitPhaseOfNeZero (hζ_ne φ.1 φ.2),
            Real.log ‖ζMap φ.1‖)) :=
        (continuous_mkModZ d).comp
          ((hsubU.prodMk hsubV).prodMk
            (((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.comp
              hsubCirc).prodMk hsubS))
      exact hmain.congr fun φ ↦ by simp [localInv, φ.2]
    have hagree : ∀ φ ∈ W, localInv φ = e.symm φ := by
      intro φ hφ
      apply e.injective
      rw [Equiv.apply_symm_apply]
      change forwardModelMap d hd (localInv φ) = φ
      simp only [localInv, hφ, ↓reduceDIte]
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (unitPhaseOfNeZero (hζ_ne φ hφ))
      rw [← ht, mkModZ_mk, forwardModelMap_mk]
      have hexp := exp_log_norm_mul_addCircle_eq (hζ_ne φ hφ) ht
      have hα_eq : psiSec d (uLift φ) (vLift φ) *
          Complex.exp ((Real.log ‖ζMap φ‖ : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) =
          φ.1 (gen1 d) := by
        rw [hexp, mul_div_cancel₀ _ (psiSec_ne_zero d (hnotLat φ hφ))]
      obtain ⟨hxy, hφEq⟩ := bundleChar_eq_mkBundleChar0 d φ hφ.2
      have hbp := hzBase φ hφ.1
      rw [← hzCoord_lift φ, squarePeriodPair.weierstrassPoint_of_notMem (hnotLat φ hφ),
        baseProj_of_ne_zero d φ hφ.2] at hbp
      have haff := toProjective_injective hbp
      have hx_eq : ℘[squarePeriodPair] (zCoord (uLift φ) (vLift φ)) =
          φ.1 (gen2 d) / φ.1 (gen1 d) ^ 2 := by injection haff
      have hy_eq : ℘'[squarePeriodPair] (zCoord (uLift φ) (vLift φ)) / 2 =
          φ.1 (gen3 d) / φ.1 (gen1 d) ^ 3 := by injection haff
      simp only [forwardCoverMap, hnotLat φ hφ, ↓reduceDIte]
      conv_rhs => rw [hφEq]
      apply bundleChar_ext
      intro i
      rw [mkBundleChar0_bundleGen, mkBundleChar0_bundleGen, hx_eq, hy_eq, hα_eq]
    exact (hlocalCont.continuousAt (hW_open.mem_nhds hW_mem)).congr
      (Filter.eventually_of_mem (hW_open.mem_nhds hW_mem) hagree)
  · push Not at h1
    have h5 : φ₀.1 (gen5 d) ≠ 0 := φ₀.2.resolve_left (not_not.mpr h1)
    have hz₀_lat : z₀ ∈ squarePeriodPair.lattice := by
      have hbp := hzBase φ₀ hW₀_mem
      rw [hzLift0, baseProj_of_eq_zero d φ₀ h1] at hbp
      exact squarePeriodPair.weierstrassPoint_eq_zero_iff.mp
        (toProjective_injective (hbp.trans toProjective_zero.symm))
    obtain ⟨m₀, n₀, hz₀_eq⟩ := (mem_squareLattice_iff z₀).mp hz₀_lat
    have hu₀ : uLift φ₀ = (m₀ : ℝ) + 1 / 2 := by
      simp only [uLift, hzLift0, hz₀_eq, Complex.add_re, Complex.intCast_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.intCast_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hv₀ : vLift φ₀ = (n₀ : ℝ) + 1 / 2 := by
      simp only [vLift, hzLift0, hz₀_eq, Complex.add_im, Complex.intCast_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, mul_zero, mul_one, add_zero, zero_add]
    have hzCont0 : ContinuousAt zLift φ₀ := hzCont.continuousAt (hW₀_open.mem_nhds hW₀_mem)
    have hcofCont0 : ContinuousAt (fun φ : BundleChar d ↦ cofactor z₀ (zLift φ)) φ₀ := by
      change ContinuousAt (cofactor z₀ ∘ zLift) φ₀
      exact ContinuousAt.comp (f := zLift)
        (by rw [hzLift0]; exact (analyticAt_cofactor z₀).continuousAt) hzCont0
    have hcof_nhd : ∀ᶠ φ in 𝓝 φ₀, cofactor z₀ (zLift φ) ≠ 0 :=
      hcofCont0.eventually_ne (by rw [hzLift0, cofactor_self]; exact one_ne_zero)
    have hderiv_nhd : ∀ᶠ φ in 𝓝 φ₀, zLift φ ≠ z₀ → ℘'[squarePeriodPair] (zLift φ) ≠ 0 :=
      hzCont0.eventually (by
        rw [hzLift0]
        exact eventually_nhdsWithin_iff.mp
          (squarePeriodPair.eventually_derivWeierstrassP_ne_zero hz₀_lat))
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem hcof_nhd hderiv_nhd)
    let W : Set (BundleChar d) := W₀ ∩ V ∩ {φ | φ.1 (gen5 d) ≠ 0}
    have hW_open : IsOpen W :=
      (hW₀_open.inter hV_open).inter (isOpen_ne.preimage (continuous_bundleChar_eval d (gen5 d)))
    have hW_mem : φ₀ ∈ W := ⟨⟨hW₀_mem, hV_mem⟩, h5⟩
    have hW_sub_W₀ : W ⊆ W₀ := fun φ hφ ↦ hφ.1.1
    have hW_cof : ∀ φ ∈ W, cofactor z₀ (zLift φ) ≠ 0 := fun φ hφ ↦ (hV_sub hφ.1.2).1
    have hW_deriv : ∀ φ ∈ W, zLift φ ≠ z₀ → ℘'[squarePeriodPair] (zLift φ) ≠ 0 :=
      fun φ hφ ↦ (hV_sub hφ.1.2).2
    have hW_floor : ∀ φ ∈ W, ⌊uLift φ⌋ = m₀ ∧ ⌊vLift φ⌋ = n₀ := by
      intro φ hφ
      have hdist := hzDist φ hφ.1.1
      rw [dist_eq_norm] at hdist
      have hre : |(zLift φ).re - (m₀ : ℝ)| < 1 / 4 := by
        have h1 : (zLift φ - z₀).re = (zLift φ).re - (m₀ : ℝ) := by
          rw [hz₀_eq]; simp
        calc |(zLift φ).re - (m₀ : ℝ)| = |(zLift φ - z₀).re| := by rw [h1]
          _ ≤ ‖zLift φ - z₀‖ := Complex.abs_re_le_norm _
          _ < 1 / 4 := hdist
      have him : |(zLift φ).im - (n₀ : ℝ)| < 1 / 4 := by
        have h1 : (zLift φ - z₀).im = (zLift φ).im - (n₀ : ℝ) := by
          rw [hz₀_eq]; simp
        calc |(zLift φ).im - (n₀ : ℝ)| = |(zLift φ - z₀).im| := by rw [h1]
          _ ≤ ‖zLift φ - z₀‖ := Complex.abs_im_le_norm _
          _ < 1 / 4 := hdist
      have hre' := abs_lt.mp hre
      have him' := abs_lt.mp him
      exact ⟨Int.floor_eq_iff.mpr ⟨by dsimp [uLift]; linarith, by dsimp [uLift]; linarith⟩,
        Int.floor_eq_iff.mpr ⟨by dsimp [vLift]; linarith, by dsimp [vLift]; linarith⟩⟩
    let ψ1 : BundleChar d → ℂ := fun φ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (n₀ : ℂ) * (uLift φ : ℂ)) *
        Complex.exp (Complex.I * (d : ℂ) *
          (phaseTerm (uLift φ - m₀ - 1 / 2) (vLift φ - n₀ - 1 / 2) : ℂ)) *
        (cofactor z₀ (zLift φ) ^ d)⁻¹
    have hψ1_ne : ∀ φ ∈ W, ψ1 φ ≠ 0 := fun φ hφ ↦
      mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        (inv_ne_zero (pow_ne_zero d (hW_cof φ hφ)))
    let βMap : BundleChar d → ℂ := fun φ ↦ φ.1 (gen6 d) / φ.1 (gen5 d)
    have hβ_ne : ∀ φ ∈ W, βMap φ ≠ 0 := fun φ hφ ↦
      (bundleChar_eq_mkBundleChar1 d hd φ hφ.2).choose_spec.choose
    let ζMap : BundleChar d → ℂ := fun φ ↦ βMap φ / ψ1 φ
    have hζ_ne : ∀ φ ∈ W, ζMap φ ≠ 0 := fun φ hφ ↦ div_ne_zero (hβ_ne φ hφ) (hψ1_ne φ hφ)
    have hψ1Cont : ContinuousAt ψ1 φ₀ := by
      have hu0 : ContinuousAt uLift φ₀ := huCont.continuousAt (hW₀_open.mem_nhds hW₀_mem)
      have hv0 : ContinuousAt vLift φ₀ := hvCont.continuousAt (hW₀_open.mem_nhds hW₀_mem)
      have hph : ContinuousAt (fun φ : BundleChar d ↦
          phaseTerm (uLift φ - m₀ - 1 / 2) (vLift φ - n₀ - 1 / 2)) φ₀ :=
        continuous_phaseTerm.continuousAt.comp
          (((hu0.sub continuousAt_const).sub continuousAt_const).prodMk
            ((hv0.sub continuousAt_const).sub continuousAt_const))
      have h1c : ContinuousAt (fun φ : BundleChar d ↦
          Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (n₀ : ℂ) * (uLift φ : ℂ))) φ₀ :=
        Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hu0))
      have h2c : ContinuousAt (fun φ : BundleChar d ↦
          Complex.exp (Complex.I * (d : ℂ) *
            (phaseTerm (uLift φ - m₀ - 1 / 2) (vLift φ - n₀ - 1 / 2) : ℂ))) φ₀ :=
        Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hph))
      have h3c : ContinuousAt (fun φ : BundleChar d ↦ (cofactor z₀ (zLift φ) ^ d)⁻¹) φ₀ :=
        (hcofCont0.pow d).inv₀ (by
          change cofactor z₀ (zLift φ₀) ^ d ≠ 0
          rw [hzLift0, cofactor_self, one_pow]; exact one_ne_zero)
      exact (h1c.mul h2c).mul h3c
    have hβCont : ContinuousAt βMap φ₀ :=
      (continuous_bundleChar_eval d (gen6 d)).continuousAt.div
        (continuous_bundleChar_eval d (gen5 d)).continuousAt h5
    have hζCont : ContinuousAt ζMap φ₀ := hβCont.div hψ1Cont (hψ1_ne φ₀ hW_mem)
    let localInv : BundleChar d → HeisenbergBundleModel d := fun φ ↦
      @dite _ (φ ∈ W) (Classical.propDecidable _) (fun h ↦
        mkModZ d ((uLift φ, vLift φ), unitPhaseOfNeZero (hζ_ne φ h), Real.log ‖ζMap φ‖))
        (fun _ ↦ e.symm φ₀)
    have hlocalCont : ContinuousAt localInv φ₀ := by
      have hu0 : ContinuousAt uLift φ₀ := huCont.continuousAt (hW₀_open.mem_nhds hW₀_mem)
      have hv0 : ContinuousAt vLift φ₀ := hvCont.continuousAt (hW₀_open.mem_nhds hW₀_mem)
      have hnorm0 : ContinuousAt (fun φ : BundleChar d ↦ ‖ζMap φ‖) φ₀ :=
        continuous_norm.continuousAt.comp hζCont
      have hζ0_ne : ζMap φ₀ ≠ 0 := hζ_ne φ₀ hW_mem
      have hdiv0 : ContinuousAt (fun φ : BundleChar d ↦ ζMap φ / (‖ζMap φ‖ : ℂ)) φ₀ :=
        hζCont.div (Complex.continuous_ofReal.continuousAt.comp hnorm0)
          (by exact_mod_cast (norm_ne_zero_iff.mpr hζ0_ne))
      let circMap : BundleChar d → Circle := fun φ ↦
        @dite _ (φ ∈ W) (Classical.propDecidable _) (fun h ↦ unitCircleOfNeZero (hζ_ne φ h))
          (fun _ ↦ 1)
      have hcirc0 : ContinuousAt circMap φ₀ := by
        have hind : Topology.IsInducing (fun c : Circle ↦ (c : ℂ)) :=
          Topology.IsInducing.subtypeVal
        refine hind.continuousAt_iff.mpr <| hdiv0.congr ?_
        filter_upwards [hW_open.mem_nhds hW_mem] with φ hφ
        simp only [Function.comp_apply, circMap, hφ, ↓reduceDIte, unitCircleOfNeZero]
      have ht0 : ContinuousAt (fun φ : BundleChar d ↦
          (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (circMap φ)) φ₀ :=
        (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.continuousAt.comp
          hcirc0
      have hlog0 : ContinuousAt (fun φ : BundleChar d ↦ Real.log ‖ζMap φ‖) φ₀ :=
        ContinuousAt.comp (f := fun φ : BundleChar d ↦ ‖ζMap φ‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hζ0_ne)) hnorm0
      have hcomp : ContinuousAt (fun φ : BundleChar d ↦
          mkModZ d ((uLift φ, vLift φ),
            (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (circMap φ),
            Real.log ‖ζMap φ‖)) φ₀ :=
        (continuous_mkModZ d).continuousAt.comp ((hu0.prodMk hv0).prodMk (ht0.prodMk hlog0))
      refine hcomp.congr ?_
      filter_upwards [hW_open.mem_nhds hW_mem] with φ hφ
      simp [localInv, circMap, unitPhaseOfNeZero, hφ]
    have hagree : ∀ φ ∈ W, localInv φ = e.symm φ := by
      intro φ hφ
      apply e.injective
      rw [e.apply_symm_apply]
      change forwardModelMap d hd (localInv φ) = φ
      simp only [localInv, hφ, ↓reduceDIte]
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (unitPhaseOfNeZero (hζ_ne φ hφ))
      rw [← ht, mkModZ_mk, forwardModelMap_mk]
      have hexp := exp_log_norm_mul_addCircle_eq (hζ_ne φ hφ) ht
      have ⟨hfu, hfv⟩ := hW_floor φ hφ
      obtain ⟨huw, hβne, hφEq⟩ := bundleChar_eq_mkBundleChar1 d hd φ hφ.2
      by_cases hzl : zLift φ = z₀
      · have hzlat : zCoord (uLift φ) (vLift φ) ∈ squarePeriodPair.lattice := by
          rw [hzCoord_lift, hzl]; exact hz₀_lat
        have hbp := hzBase φ hφ.1.1
        rw [hzl, squarePeriodPair.weierstrassPoint_of_mem hz₀_lat] at hbp
        have h1z : φ.1 (gen1 d) = 0 := by
          by_contra h1ne
          rw [baseProj_of_ne_zero d φ h1ne] at hbp
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ (toProjective_injective hbp).symm
        have hu_zero : φ.1 (gen7 d) / φ.1 (gen5 d) = 0 := by
          have h1v : φ.1 (gen1 d) = βMap φ * (φ.1 (gen7 d) / φ.1 (gen5 d)) ^ d := by
            conv_lhs => rw [hφEq]
            exact PuncturedLineBundle.mkChar1_gen1 squareCoeff d hd _ _ _ huw hβne
          rw [h1z] at h1v
          exact (pow_eq_zero_iff hd.ne').mp ((mul_eq_zero.mp h1v.symm).resolve_left hβne)
        have hw_zero : φ.1 (gen8 d) / φ.1 (gen5 d) = 0 := by
          rw [hu_zero, zero_pow three_ne_zero] at huw; simpa using huw.symm
        have hu_eq : uLift φ = (m₀ : ℝ) + 1 / 2 := by
          simp only [uLift, hzl, hz₀_eq, Complex.add_re, Complex.intCast_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, Complex.intCast_im, mul_zero, zero_mul, sub_zero, add_zero]
        have hv_eq : vLift φ = (n₀ : ℝ) + 1 / 2 := by
          simp only [vLift, hzl, hz₀_eq, Complex.add_im, Complex.intCast_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.intCast_re, mul_zero, mul_one, add_zero, zero_add]
        have hψ1_val : ψ1 φ =
            Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (n₀ : ℂ) * (uLift φ : ℂ)) := by
          simp only [ψ1, hzl, hu_eq, hv_eq, cofactor_self, one_pow, inv_one, mul_one]
          have h0 : ((m₀ : ℝ) + 1 / 2) - (m₀ : ℝ) - 1 / 2 = 0 := by ring
          have h0' : ((n₀ : ℝ) + 1 / 2) - (n₀ : ℝ) - 1 / 2 = 0 := by ring
          rw [h0, h0', phaseTerm_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        have hβ_eq : Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) *
              (⌊vLift φ⌋ : ℂ) * (uLift φ : ℂ)) *
            Complex.exp ((Real.log ‖ζMap φ‖ : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) =
            βMap φ := by
          rw [hfv, ← hψ1_val, hexp]
          exact mul_div_cancel₀ _ (hψ1_ne φ hφ)
        simp only [forwardCoverMap, hzlat, ↓reduceDIte]
        conv_rhs => rw [hφEq]
        apply bundleChar_ext
        intro i
        rw [mkBundleChar1_bundleGen, mkBundleChar1_bundleGen, hu_zero, hw_zero, hβ_eq]
      · have hzNot : zCoord (uLift φ) (vLift φ) ∉ squarePeriodPair.lattice := by
          rw [hzCoord_lift]
          intro hmem
          obtain ⟨a, b, hab⟩ := (mem_squareLattice_iff (zLift φ - z₀)).mp
            (squarePeriodPair.lattice.sub_mem hmem hz₀_lat)
          have hne0 : a ≠ 0 ∨ b ≠ 0 := by
            by_contra h0
            push Not at h0
            apply hzl
            have : zLift φ - z₀ = 0 := by rw [hab, h0.1, h0.2]; simp
            exact sub_eq_zero.mp this
          have hdist := hzDist φ hφ.1.1
          rw [dist_eq_norm, hab] at hdist
          rcases hne0 with ha | hb
          · have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
            have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = (a : ℝ) := by simp
            have hle : |(a : ℝ)| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
              rw [← hre]; exact Complex.abs_re_le_norm _
            linarith
          · have h1 : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb
            have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = (b : ℝ) := by simp
            have hle : |(b : ℝ)| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
              rw [← him]; exact Complex.abs_im_le_norm _
            linarith
        have hP'_ne : ℘'[squarePeriodPair] (zLift φ) ≠ 0 := hW_deriv φ hφ hzl
        have hbp := hzBase φ hφ.1.1
        have hzNot' : zLift φ ∉ squarePeriodPair.lattice := by rwa [← hzCoord_lift]
        rw [squarePeriodPair.weierstrassPoint_of_notMem hzNot'] at hbp
        have h1ne : φ.1 (gen1 d) ≠ 0 := by
          intro h1z
          rw [baseProj_of_eq_zero d φ h1z] at hbp
          exact WeierstrassCurve.Affine.Point.some_ne_zero _
            (toProjective_injective (hbp.trans toProjective_zero.symm))
        rw [baseProj_of_ne_zero d φ h1ne] at hbp
        have haff := toProjective_injective hbp
        have hx_bp : ℘[squarePeriodPair] (zLift φ) = φ.1 (gen2 d) / φ.1 (gen1 d) ^ 2 := by
          injection haff
        have hy_bp : ℘'[squarePeriodPair] (zLift φ) / 2 = φ.1 (gen3 d) / φ.1 (gen1 d) ^ 3 := by
          injection haff
        set u := φ.1 (gen7 d) / φ.1 (gen5 d)
        set w := φ.1 (gen8 d) / φ.1 (gen5 d)
        have h1v : φ.1 (gen1 d) = βMap φ * u ^ d := by
          conv_lhs => rw [hφEq]
          exact PuncturedLineBundle.mkChar1_gen1 squareCoeff d hd _ _ _ huw hβne
        have hu_ne : u ≠ 0 := fun hu0 ↦ h1ne (by rw [h1v, hu0, zero_pow hd.ne', mul_zero])
        have hs_ne : 1 + squareCoeff * u * w ≠ 0 := by
          intro hs0
          apply hφ.2
          have h5v : φ.1 (gen5 d) = βMap φ ^ 3 * (1 + squareCoeff * u * w) ^ d := by
            conv_lhs => rw [hφEq]
            exact PuncturedLineBundle.mkChar1_gen5 squareCoeff d hd _ _ _ huw hβne
          rw [h5v, hs0, zero_pow hd.ne', mul_zero]
        have hws : w * (1 + squareCoeff * u * w) = u ^ 3 := by linear_combination -huw
        have hw_ne : w ≠ 0 := fun hw0 ↦ by
          rw [hw0, zero_mul] at hws; exact pow_ne_zero 3 hu_ne hws.symm
        have hs_eq : 1 + squareCoeff * u * w = u ^ 3 / w := by
          rw [eq_div_iff hw_ne, mul_comm]; exact hws
        have hx_uw : φ.1 (gen2 d) / φ.1 (gen1 d) ^ 2 = u / w := by
          have h2v : φ.1 (gen2 d) =
              βMap φ ^ 2 * (u ^ (2 * d - 2) * (1 + squareCoeff * u * w)) := by
            conv_lhs => rw [hφEq]
            exact PuncturedLineBundle.mkChar1_gen2 squareCoeff d hd _ _ _ huw hβne
          rw [h1v, h2v, hs_eq]
          have hpow : u ^ (2 * d - 2) * u ^ 3 = u ^ (2 * d) * u := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          have h2 : (βMap φ * u ^ d) ^ 2 = βMap φ ^ 2 * u ^ (2 * d) := by
            rw [mul_pow, ← pow_mul, mul_comm d 2]
          rw [h2, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hβne) (pow_ne_zero _ hu_ne)) hw_ne]
          calc βMap φ ^ 2 * (u ^ (2 * d - 2) * (u ^ 3 / w)) * w
              = βMap φ ^ 2 * (u ^ (2 * d - 2) * u ^ 3) := by
                rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hw_ne]
            _ = βMap φ ^ 2 * (u ^ (2 * d) * u) := by rw [hpow]
            _ = u * (βMap φ ^ 2 * u ^ (2 * d)) := by ring
        have hy_uw : φ.1 (gen3 d) / φ.1 (gen1 d) ^ 3 = 1 / w := by
          have h3v : φ.1 (gen3 d) =
              βMap φ ^ 3 * (u ^ (3 * d - 3) * (1 + squareCoeff * u * w)) := by
            conv_lhs => rw [hφEq]
            exact PuncturedLineBundle.mkChar1_gen3 squareCoeff d hd _ _ _ huw hβne
          rw [h1v, h3v, hs_eq]
          have hpow : u ^ (3 * d - 3) * u ^ 3 = u ^ (3 * d) := by
            rw [← pow_add]; congr 1; omega
          have h3 : (βMap φ * u ^ d) ^ 3 = βMap φ ^ 3 * u ^ (3 * d) := by
            rw [mul_pow, ← pow_mul, mul_comm d 3]
          rw [h3, div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hβne) (pow_ne_zero _ hu_ne)) hw_ne]
          calc βMap φ ^ 3 * (u ^ (3 * d - 3) * (u ^ 3 / w)) * w
              = βMap φ ^ 3 * (u ^ (3 * d - 3) * u ^ 3) := by
                rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hw_ne]
            _ = βMap φ ^ 3 * u ^ (3 * d) := by rw [hpow]
            _ = 1 * (βMap φ ^ 3 * u ^ (3 * d)) := (one_mul _).symm
        have hw_eq : w = 2 * (℘'[squarePeriodPair] (zLift φ))⁻¹ := by
          rw [hy_uw] at hy_bp
          have hmul : w * ℘'[squarePeriodPair] (zLift φ) = 2 := by
            have := (div_eq_div_iff (two_ne_zero) hw_ne).mp hy_bp
            linear_combination this
          rw [← hmul]; field_simp [hP'_ne]
        have hu_eq : u = 2 * (℘[squarePeriodPair] (zLift φ) / ℘'[squarePeriodPair] (zLift φ)) := by
          rw [hx_uw, hw_eq] at hx_bp
          have hmul : u = ℘[squarePeriodPair] (zLift φ) *
              (2 * (℘'[squarePeriodPair] (zLift φ))⁻¹) := by
            rw [hx_bp, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (inv_ne_zero hP'_ne))]
          rw [hmul, div_eq_mul_inv]; ring
        have hz_sub : zLift φ - z₀ =
            ((uLift φ - m₀ - 1 / 2 : ℝ) : ℂ) + ((vLift φ - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I := by
          rw [← hzCoord_lift, zCoord, hz₀_eq]; push_cast; ring
        have hαβ : psiSec d (uLift φ) (vLift φ) *
              Complex.exp ((Real.log ‖ζMap φ‖ : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) =
            βMap φ * u ^ d := by
          rw [hexp, hu_eq, two_mul_weierstrassP_div_deriv hz₀_lat (zLift φ), hz_sub]
          have hpow : (-(((uLift φ - m₀ - 1 / 2 : ℝ) : ℂ) +
                ((vLift φ - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I) *
              cofactor z₀ (zLift φ)) ^ d =
              (-1 : ℂ) ^ d * (((uLift φ - m₀ - 1 / 2 : ℝ) : ℂ) +
                ((vLift φ - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I) ^ d *
                cofactor z₀ (zLift φ) ^ d := by
            rw [mul_pow, show -(((uLift φ - m₀ - 1 / 2 : ℝ) : ℂ) +
              ((vLift φ - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I) =
              (-1 : ℂ) * (((uLift φ - m₀ - 1 / 2 : ℝ) : ℂ) +
                ((vLift φ - n₀ - 1 / 2 : ℝ) : ℂ) * Complex.I) by ring, mul_pow]
          rw [hpow, psiSec_eq_formula, hfu, hfv]
          have hcf : cofactor z₀ (zLift φ) ^ d ≠ 0 := pow_ne_zero d (hW_cof φ hφ)
          dsimp only [ζMap, ψ1]
          have h1e : Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) *
              (n₀ : ℂ) * (uLift φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
          have h2e : Complex.exp (Complex.I * (d : ℂ) *
              (phaseTerm (uLift φ - m₀ - 1 / 2) (vLift φ - n₀ - 1 / 2) : ℂ)) ≠ 0 :=
            Complex.exp_ne_zero _
          field_simp [hcf, h1e, h2e]
        have hx_from_uw : ℘[squarePeriodPair] (zCoord (uLift φ) (vLift φ)) = u / w := by
          rw [hzCoord_lift, hx_bp, hx_uw]
        have hy_from_uw : ℘'[squarePeriodPair] (zCoord (uLift φ) (vLift φ)) / 2 = 1 / w := by
          rw [hzCoord_lift, hy_bp, hy_uw]
        simp only [forwardCoverMap, hzNot, ↓reduceDIte]
        conv_rhs => rw [hφEq]
        exact mkBundleChar0_eq_mkBundleChar1 d hd (equation_squareWeierstrass hzNot)
          (mul_ne_zero (psiSec_ne_zero d hzNot) (Complex.exp_ne_zero _))
          huw hβne hw_ne hx_from_uw hy_from_uw hαβ
    exact hlocalCont.congr (Filter.eventually_of_mem (hW_open.mem_nhds hW_mem) hagree)

/-- **Homeomorphism onto the character model**: for every `d ≥ 1`, `HeisenbergBundleModel d` is
homeomorphic to `PuncturedLineBundle.Char ℂ squareCoeff d`. -/
noncomputable def heisenbergBundleModelHomeomorphBundleChar (d : ℕ) (hd : 0 < d) :
    HeisenbergBundleModel d ≃ₜ PuncturedLineBundle.Char ℂ squareCoeff d where
  toEquiv := Equiv.ofBijective (forwardModelMap d hd) (bijective_forwardModelMap d hd)
  continuous_toFun := continuous_forwardModelMap d hd
  continuous_invFun := continuous_symm_forwardModelMap d hd

/-- **Quasi-projective realization of every level-`d` Heisenberg lattice**: for every integer
`d ≥ 1`, `HeisenbergLattice d` is isomorphic to the topological fundamental group of the smooth
quasi-projective complex algebraic variety `PuncturedLineBundle.scheme ℂ squareCoeff d`. -/
theorem isQuasiProjectiveFundamentalGroup_heisenbergLattice (d : ℕ) (hd : 0 < d) :
    PaperLib.HodgeTheory.IsQuasiProjectiveFundamentalGroup (HeisenbergLattice d) := by
  let X := PuncturedLineBundle.scheme ℂ squareCoeff d
  have hSm : X.IsSmoothVarietyOver ℂ :=
    PuncturedLineBundle.isSmoothVarietyOver ℂ two_ne_zero (by norm_num) squareCoeff_ne_zero d hd
  have hQP : X.IsQuasiProjectiveVarietyOver ℂ := inferInstance
  let he : X.Analytification ℂ ≃ₜ HeisenbergBundleModel d :=
    (PuncturedLineBundle.analytificationHomeomorph ℂ squareCoeff d).trans
      (heisenbergBundleModelHomeomorphBundleChar d hd).symm
  let x₀ : X.Analytification ℂ := he.symm (modelMk ⟨0, 0, 0, 0⟩)
  exact ⟨X, inferInstance, hSm, hQP, x₀,
    ⟨(FundamentalGroup.homeomorphMulEquiv he x₀).trans
      (heisenbergBundleModelFundamentalGroupMulEquiv d (he x₀))⟩⟩

end HomeomorphismAndFundamentalGroup

end PaperLib.HeisenbergRealization
