module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Torus.Automorphism

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Spectral Transitivity of Conservative Torus Endomorphisms

This module formalizes Andersson's spectral criterion for topological transitivity of conservative
covering endomorphisms of the two-dimensional torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$
(Andersson 2016, *Nonlinearity* 29, 1047–1055) under standard Lean axioms:

1. **Unit-circle eigenvalue avoidance (`Matrix.HasNoUnitCircleEigenvalues`)**:
   a $2 \times 2$ integer matrix $E$ has no complex characteristic roots of modulus $1$. When
   $|\det E| \ge 2$, non-real conjugate roots automatically have modulus $\sqrt{|\det E|} > 1$, so
   `Matrix.HasNoUnitCircleEigenvalues` is equivalent to neither $1$ nor $-1$ being a real
   characteristic root (`Matrix.hasNoUnitCircleEigenvalues_iff_not_isRoot_one_neg_one`), and for all
   $n \ge 1$ it is invariant under replacing $E$ by $E^n$
   (`Matrix.hasNoUnitCircleEigenvalues_pow_iff`).
2. **Planar rectangle path-crossing (`Dynamics.exists_eq_of_planar_rect_crossing`)**:
   an elementary proof (under standard Lean axioms) via a discrete four-half-plane $\arctan$ cocycle
   on $[0, 1]^2$ that
   any continuous horizontal path crossing $[-X, X] \times [-Y, Y]$ from left to right intersects
   any continuous vertical path crossing $[-X, X] \times [-Y, Y]$ from bottom to top.
3. **Andersson's conservative endomorphism transitivity theorem
   (`UnitAddTorus.isTopologicallyTransitive_of_hasNoUnitCircleEigenvalues`,
   `UnitAddTorus.isTopologicallyTransitive_iterate_of_hasNoUnitCircleEigenvalues`)**:
   if $g : \mathbb{T}^2 \to \mathbb{T}^2$ preserves Haar `volume` and admits a planar homeomorphism
   lift $F : \mathbb{R}^2 \simeq_{\mathrm{top}} \mathbb{R}^2$ with integer linear part $E$
   satisfying $|\det E| \ge 2$ and `E.HasNoUnitCircleEigenvalues`, then $g$ and all of its positive
   iterates $g^{[n]}$ ($n \ge 1$) are topologically transitive.
4. **Sharpness and non-vacuity witnesses**:
   - `Matrix.witness_catMapMat_hasNoUnitCircleEigenvalues`: Arnold's cat matrix satisfies
     `HasNoUnitCircleEigenvalues`.
   - `Matrix.witness_diagOneTwo_not_hasNoUnitCircleEigenvalues` and
     `UnitAddTorus.witness_diagOneTwo_conservative_not_isTopologicallyTransitive`:
     $E = \mathrm{diag}(1, 2)$ has $|\det E| = 2 \ge 2$, preserves Haar `volume`, and admits a
     homeomorphism lift, yet fails `HasNoUnitCircleEigenvalues` and fails
     `Dynamics.IsTopologicallyTransitive`.
   - `UnitAddTorus.witness_not_measurePreserving_not_isTopologicallyTransitive`:
     $E = \mathrm{diag}(2, 2)$ satisfies $|\det E| = 4 \ge 2$ and `HasNoUnitCircleEigenvalues`, yet
     the dissipative perturbation $F(x_0, x_1) = (2 x_0,\, 2 x_1 - \frac{1}{4}\sin(2\pi x_1))$
     descends to a torus map with a proper closed forward-invariant strip, refuting topological
     transitivity without Haar preservation.
   - `UnitAddTorus.witness_twoId_conservative_isTopologicallyTransitive`:
     $E = \mathrm{diag}(2, 2)$ induces a conservative degree-$4$ torus endomorphism satisfying all
     hypotheses and total topological transitivity.

## Main declarations

- `Matrix.HasNoUnitCircleEigenvalues`, `Matrix.hasNoUnitCircleEigenvalues_def`,
  `Matrix.hasNoUnitCircleEigenvalues_iff`,
  `Matrix.hasNoUnitCircleEigenvalues_iff_not_isRoot_one_neg_one`,
  `Matrix.hasNoUnitCircleEigenvalues_pow_iff`.
- `Dynamics.exists_eq_of_planar_rect_crossing`.
- `UnitAddTorus.isTopologicallyTransitive_of_hasNoUnitCircleEigenvalues`,
  `UnitAddTorus.isTopologicallyTransitive_iterate_of_hasNoUnitCircleEigenvalues`.
- `Matrix.witness_catMapMat_hasNoUnitCircleEigenvalues`,
  `Matrix.witness_diagOneTwo_not_hasNoUnitCircleEigenvalues`,
  `UnitAddTorus.witness_diagOneTwo_conservative_not_isTopologicallyTransitive`,
  `UnitAddTorus.witness_not_measurePreserving_not_isTopologicallyTransitive`,
  `UnitAddTorus.witness_twoId_conservative_isTopologicallyTransitive`.
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Metric Set Topology

/-! ### 1. Spectral predicate and characterizations -/

namespace Matrix

/-- A `2 × 2` integer matrix `E` has no eigenvalues on the complex unit circle. -/
def HasNoUnitCircleEigenvalues (E : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ μ : ℂ, (E.map (Int.cast : ℤ → ℂ)).charpoly.IsRoot μ → ‖μ‖ ≠ 1

/-- Definitional unfolding of `Matrix.HasNoUnitCircleEigenvalues`. -/
lemma hasNoUnitCircleEigenvalues_def (E : Matrix (Fin 2) (Fin 2) ℤ) :
    HasNoUnitCircleEigenvalues E =
      (∀ μ : ℂ, (E.map (Int.cast : ℤ → ℂ)).charpoly.IsRoot μ → ‖μ‖ ≠ 1) := rfl

@[simp, grind =] lemma hasNoUnitCircleEigenvalues_iff {E : Matrix (Fin 2) (Fin 2) ℤ} :
    HasNoUnitCircleEigenvalues E ↔
      ∀ μ : ℂ, (E.map (Int.cast : ℤ → ℂ)).charpoly.IsRoot μ → ‖μ‖ ≠ 1 := Iff.rfl

private lemma isRoot_charpoly_fin_two_iff {K : Type*} [Field K] (E : Matrix (Fin 2) (Fin 2) ℤ)
    (r : K) :
    (E.map (Int.cast : ℤ → K)).charpoly.IsRoot r ↔
      r ^ 2 - (E.trace : K) * r + (E.det : K) = 0 := by
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- For any `2 × 2` integer matrix `E` with `2 ≤ E.det.natAbs`, `E` has no complex characteristic
roots on the unit circle if and only if neither `1` nor `-1` is a real root of the characteristic
polynomial of `E`. -/
theorem hasNoUnitCircleEigenvalues_iff_not_isRoot_one_neg_one {E : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : 2 ≤ E.det.natAbs) :
    E.HasNoUnitCircleEigenvalues ↔
      ¬ (E.map (Int.cast : ℤ → ℝ)).charpoly.IsRoot 1 ∧
        ¬ (E.map (Int.cast : ℤ → ℝ)).charpoly.IsRoot (-1) := by
  rw [hasNoUnitCircleEigenvalues_iff]
  refine ⟨fun h ↦ ⟨fun h1 ↦ h 1 ?_ (by simp), fun hm1 ↦ h (-1) ?_ (by simp)⟩,
    fun ⟨h1, hm1⟩ μ hμ hnorm ↦ ?_⟩
  · rw [isRoot_charpoly_fin_two_iff] at h1 ⊢; exact_mod_cast h1
  · rw [isRoot_charpoly_fin_two_iff] at hm1 ⊢; exact_mod_cast hm1
  · rw [isRoot_charpoly_fin_two_iff] at hμ
    by_cases him : μ.im = 0
    · have hμ_re : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him])
      have habs : |μ.re| = 1 := by
        rw [hμ_re, Complex.norm_real, Real.norm_eq_abs] at hnorm; exact hnorm
      have hreal : μ.re ^ 2 - (E.trace : ℝ) * μ.re + (E.det : ℝ) = 0 := by
        rw [hμ_re] at hμ; simpa [sq] using congrArg Complex.re hμ
      have hroot := (isRoot_charpoly_fin_two_iff E μ.re).mpr hreal
      rcases eq_or_eq_neg_of_abs_eq habs with hr | hr
      · exact h1 (hr ▸ hroot)
      · exact hm1 (hr ▸ hroot)
    · let μb := starRingEnd ℂ μ
      have hne : μ - μb ≠ 0 := fun hsub ↦ him <| by
        have him_eq := congrArg Complex.im (sub_eq_zero.mp hsub)
        simp only [μb, Complex.conj_im] at him_eq; linarith
      have hμb : μb ^ 2 - (E.trace : ℂ) * μb + (E.det : ℂ) = 0 := by
        simpa [μb] using congrArg (starRingEnd ℂ) hμ
      have hprod : (μ - μb) * (μ + μb - (E.trace : ℂ)) = 0 := by linear_combination hμ - hμb
      have htr : μ + μb = (E.trace : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
      have hdet_eq : (E.det : ℂ) = μ * μb := by linear_combination hμ - μ * htr
      have hdet_norm : ‖(E.det : ℂ)‖ = 1 := by
        rw [hdet_eq, norm_mul, RCLike.norm_conj, hnorm, mul_one]
      have h1_abs : E.det.natAbs = 1 := by
        have hcast : ((E.det.natAbs : ℕ) : ℝ) = 1 := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          simpa [Complex.norm_intCast] using hdet_norm
        exact_mod_cast hcast
      omega

/-- For every `n ≥ 1`, `Matrix.HasNoUnitCircleEigenvalues` is invariant under replacing `E` by
`E ^ n`. -/
theorem hasNoUnitCircleEigenvalues_pow_iff (E : Matrix (Fin 2) (Fin 2) ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (E ^ n).HasNoUnitCircleEigenvalues ↔ E.HasNoUnitCircleEigenvalues := by
  simp only [hasNoUnitCircleEigenvalues_iff]
  have hmap : (E ^ n).map (Int.cast : ℤ → ℂ) = (E.map (Int.cast : ℤ → ℂ)) ^ n :=
    map_pow (RingHom.mapMatrix (Int.castRingHom ℂ)) E n
  rw [hmap]
  have hpow_spec := spectrum.map_pow_of_pos (𝕜 := ℂ) (E.map (Int.cast : ℤ → ℂ)) (by omega : 0 < n)
  have hnorm_pow (z : ℂ) : ‖z ^ n‖ = 1 ↔ ‖z‖ = 1 := by
    rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)]
  refine ⟨fun h z hz hz1 ↦ h (z ^ n) ?_ ((hnorm_pow z).mpr hz1), fun h w hw hw1 ↦ ?_⟩
  · rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, hpow_spec]
    exact ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz, rfl⟩
  · rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, hpow_spec] at hw
    rcases hw with ⟨z, hz, rfl⟩
    exact h z (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz) ((hnorm_pow z).mp hw1)

end Matrix

/-! ### 2. Planar rectangle path-crossing theorem -/

namespace Dynamics

section PlanarCrossing

private noncomputable def angleN (z : Fin 2 → ℝ) : ℝ := Real.pi / 2 - Real.arctan (z 0 / z 1)

private noncomputable def angleE (z : Fin 2 → ℝ) : ℝ := Real.arctan (z 1 / z 0)

private noncomputable def angleS (z : Fin 2 → ℝ) : ℝ := -Real.pi / 2 - Real.arctan (z 0 / z 1)

private noncomputable def angleW (z : Fin 2 → ℝ) : ℝ := Real.pi + Real.arctan (z 1 / z 0)

private lemma angleN_eq_angleE {z : Fin 2 → ℝ} (hx : 0 < z 0) (hy : 0 < z 1) :
    angleN z = angleE z := by
  have hinv := Real.arctan_inv_of_pos (div_pos hx hy)
  rw [inv_div] at hinv; dsimp only [angleN, angleE]; linarith

private lemma angleE_eq_angleS {z : Fin 2 → ℝ} (hx : 0 < z 0) (hy : z 1 < 0) :
    angleE z = angleS z := by
  have hinv := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hx hy)
  rw [inv_div] at hinv; dsimp only [angleE, angleS]; linarith

private lemma angleN_eq_angleW {z : Fin 2 → ℝ} (hx : z 0 < 0) (hy : 0 < z 1) :
    angleN z = angleW z := by
  have hinv := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hx hy)
  rw [inv_div] at hinv; dsimp only [angleN, angleW]; linarith

private lemma angleS_eq_angleW_sub_two_pi {z : Fin 2 → ℝ} (hx : z 0 < 0) (hy : z 1 < 0) :
    angleS z = angleW z - 2 * Real.pi := by
  have hinv := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hx hy)
  rw [inv_div] at hinv; dsimp only [angleS, angleW]; linarith

private noncomputable def stepAngle (u v : Fin 2 → ℝ) : ℝ :=
  if 0 < u 1 ∧ 0 < v 1 then angleN v - angleN u
  else if 0 < u 0 ∧ 0 < v 0 then angleE v - angleE u
  else if u 1 < 0 ∧ v 1 < 0 then angleS v - angleS u
  else angleW v - angleW u

private lemma stepAngle_symm (u v : Fin 2 → ℝ) : stepAngle v u = -stepAngle u v := by
  dsimp only [stepAngle]; simp only [and_comm]; split_ifs <;> ring

private lemma stepAngle_of_pos_snd {u v : Fin 2 → ℝ} (hu : 0 < u 1) (hv : 0 < v 1) :
    stepAngle u v = angleN v - angleN u := by
  dsimp only [stepAngle]; split_ifs with h
  · rfl
  all_goals exact absurd ⟨hu, hv⟩ h

private lemma stepAngle_of_pos_fst {u v : Fin 2 → ℝ} (hu : 0 < u 0) (hv : 0 < v 0) :
    stepAngle u v = angleE v - angleE u := by
  dsimp only [stepAngle]; split_ifs with hN hE
  · rw [angleN_eq_angleE hu hN.1, angleN_eq_angleE hv hN.2]
  · rfl
  · exact absurd ⟨hu, hv⟩ hE
  · exact absurd ⟨hu, hv⟩ hE

private lemma stepAngle_of_neg_snd {u v : Fin 2 → ℝ} (hu : u 1 < 0) (hv : v 1 < 0) :
    stepAngle u v = angleS v - angleS u := by
  dsimp only [stepAngle]; split_ifs with hN hE hS
  · exact absurd hN.1 (not_lt_of_gt hu)
  · rw [angleE_eq_angleS hE.1 hu, angleE_eq_angleS hE.2 hv]
  · rfl
  · exact absurd ⟨hu, hv⟩ hS

private lemma stepAngle_of_neg_fst {u v : Fin 2 → ℝ} (hu : u 0 < 0) (hv : v 0 < 0) :
    stepAngle u v = angleW v - angleW u := by
  dsimp only [stepAngle]; split_ifs with hN hE hS
  · rw [angleN_eq_angleW hu hN.1, angleN_eq_angleW hv hN.2]
  · exact absurd hE.1 (not_lt_of_gt hu)
  · rw [angleS_eq_angleW_sub_two_pi hu hS.1, angleS_eq_angleW_sub_two_pi hv hS.2]; ring
  · rfl

private lemma cell_stepAngle_eq_zero {u00 u10 u11 u01 : Fin 2 → ℝ} {δ : ℝ}
    (hδ : δ ≤ max |u00 0| |u00 1|) (h10 : ∀ c, |u10 c - u00 c| < δ)
    (h11 : ∀ c, |u11 c - u00 c| < δ) (h01 : ∀ c, |u01 c - u00 c| < δ) :
    stepAngle u00 u10 + stepAngle u10 u11 + stepAngle u11 u01 + stepAngle u01 u00 = 0 := by
  have hδpos : 0 < δ := lt_of_le_of_lt (abs_nonneg _) (h10 0)
  rcases le_max_iff.mp hδ with h0 | h1
  · rcases le_abs.mp h0 with hp | hn
    · have hp00 : 0 < u00 0 := by linarith
      have hp10 : 0 < u10 0 := by linarith [(abs_lt.mp (h10 0)).1]
      have hp11 : 0 < u11 0 := by linarith [(abs_lt.mp (h11 0)).1]
      have hp01 : 0 < u01 0 := by linarith [(abs_lt.mp (h01 0)).1]
      rw [stepAngle_of_pos_fst hp00 hp10, stepAngle_of_pos_fst hp10 hp11,
        stepAngle_of_pos_fst hp11 hp01, stepAngle_of_pos_fst hp01 hp00]; ring
    · have hn00 : u00 0 < 0 := by linarith
      have hn10 : u10 0 < 0 := by linarith [(abs_lt.mp (h10 0)).2]
      have hn11 : u11 0 < 0 := by linarith [(abs_lt.mp (h11 0)).2]
      have hn01 : u01 0 < 0 := by linarith [(abs_lt.mp (h01 0)).2]
      rw [stepAngle_of_neg_fst hn00 hn10, stepAngle_of_neg_fst hn10 hn11,
        stepAngle_of_neg_fst hn11 hn01, stepAngle_of_neg_fst hn01 hn00]; ring
  · rcases le_abs.mp h1 with hp | hn
    · have hp00 : 0 < u00 1 := by linarith
      have hp10 : 0 < u10 1 := by linarith [(abs_lt.mp (h10 1)).1]
      have hp11 : 0 < u11 1 := by linarith [(abs_lt.mp (h11 1)).1]
      have hp01 : 0 < u01 1 := by linarith [(abs_lt.mp (h01 1)).1]
      rw [stepAngle_of_pos_snd hp00 hp10, stepAngle_of_pos_snd hp10 hp11,
        stepAngle_of_pos_snd hp11 hp01, stepAngle_of_pos_snd hp01 hp00]; ring
    · have hn00 : u00 1 < 0 := by linarith
      have hn10 : u10 1 < 0 := by linarith [(abs_lt.mp (h10 1)).2]
      have hn11 : u11 1 < 0 := by linarith [(abs_lt.mp (h11 1)).2]
      have hn01 : u01 1 < 0 := by linarith [(abs_lt.mp (h01 1)).2]
      rw [stepAngle_of_neg_snd hn00 hn10, stepAngle_of_neg_snd hn10 hn11,
        stepAngle_of_neg_snd hn11 hn01, stepAngle_of_neg_snd hn01 hn00]; ring

private noncomputable def gridUnitPt (N k : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((k : ℝ) / (N : ℝ))

private lemma gridUnitPt_zero (N : ℕ) : gridUnitPt N 0 = 0 := by ext; simp [gridUnitPt]

private lemma gridUnitPt_self {N : ℕ} (hN : 1 ≤ N) : gridUnitPt N N = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext; simp [gridUnitPt, div_self hN0]

private lemma coe_gridUnitPt {N k : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) :
    (gridUnitPt N k : ℝ) = (k : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmem : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, (div_le_one hNpos).mpr (Nat.cast_le.mpr hk)⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

private lemma dist_gridUnitPt_succ_le {N k : ℕ} (hk : k < N) (hN : 1 ≤ N) :
    dist (gridUnitPt N k) (gridUnitPt N (k + 1)) ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Subtype.dist_eq, Real.dist_eq, coe_gridUnitPt hk.le hN, coe_gridUnitPt (by omega) hN]
  have heq : (k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
    push_cast; ring
  rw [heq, abs_neg, abs_of_pos (div_pos zero_lt_one hNpos)]

/-- **Planar rectangle path-crossing theorem**: if `α, β : unitInterval → (Fin 2 → ℝ)` are
continuous paths crossing the rectangle `[-X, X] × [-Y, Y]` horizontally and vertically,
respectively, then `α` and `β` intersect. -/
theorem exists_eq_of_planar_rect_crossing {α β : unitInterval → Fin 2 → ℝ}
    (hα : Continuous α) (hβ : Continuous β) {X Y : ℝ}
    (hα0 : α 0 0 < -X) (hα1 : X < α 1 0) (hαY : ∀ t, |α t 1| ≤ Y)
    (hβ0 : β 0 1 < -Y) (hβ1 : Y < β 1 1) (hβX : ∀ s, |β s 0| ≤ X) :
    ∃ t s : unitInterval, α t = β s := by
  by_contra hno
  push Not at hno
  let φ : unitInterval × unitInterval → Fin 2 → ℝ := fun p ↦ α p.1 - β p.2
  have hφ : Continuous φ := (hα.comp continuous_fst).sub (hβ.comp continuous_snd)
  let normInf : unitInterval × unitInterval → ℝ := fun p ↦ max |φ p 0| |φ p 1|
  have hnorm_cont : Continuous normInf :=
    (((continuous_apply 0).comp hφ).abs).max (((continuous_apply 1).comp hφ).abs)
  have hnorm_pos : ∀ p, 0 < normInf p := fun p ↦ by
    by_contra hle
    push Not at hle
    apply hno p.1 p.2
    ext i; fin_cases i
    · exact sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_left _ _).trans hle))
    · exact sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right _ _).trans hle))
  obtain ⟨pMin, _, hpMin⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty hnorm_cont.continuousOn
  let δ : ℝ := normInf pMin
  have hδ_pos : 0 < δ := hnorm_pos pMin
  have hδ_le : ∀ p, δ ≤ normInf p := fun p ↦ hpMin (mem_univ p)
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hφ) δ hδ_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  let N : ℕ := M + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 M
  have hN_eps : 1 / (N : ℝ) < ε := by
    have hMN : 1 / ε < (N : ℝ) := hM.trans (by exact_mod_cast Nat.lt_succ_self M)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr
      ((div_lt_iff₀ hε_pos).mp hMN |>.trans_eq (mul_comm _ _))
  let G : ℕ → ℕ → Fin 2 → ℝ := fun i j ↦ φ (gridUnitPt N i, gridUnitPt N j)
  have hcell_zero : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      stepAngle (G i j) (G (i + 1) j) + stepAngle (G (i + 1) j) (G (i + 1) (j + 1)) +
        stepAngle (G (i + 1) (j + 1)) (G i (j + 1)) + stepAngle (G i (j + 1)) (G i j) = 0 := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    have hclose : ∀ a b : ℕ, (a = i ∨ a = i + 1) → (b = j ∨ b = j + 1) →
        ∀ c : Fin 2, |G a b c - G i j c| < δ := by
      intro a b ha hb c
      have hda : dist (gridUnitPt N i) (gridUnitPt N a) < ε := by
        rcases ha with rfl | rfl
        · simpa using hε_pos
        · exact (dist_gridUnitPt_succ_le hi hN1).trans_lt hN_eps
      have hdb : dist (gridUnitPt N j) (gridUnitPt N b) < ε := by
        rcases hb with rfl | rfl
        · simpa using hε_pos
        · exact (dist_gridUnitPt_succ_le hj hN1).trans_lt hN_eps
      have hdp : dist (gridUnitPt N i, gridUnitPt N j) (gridUnitPt N a, gridUnitPt N b) < ε := by
        rw [Prod.dist_eq]; exact max_lt hda hdb
      calc |G a b c - G i j c| = dist (G i j c) (G a b c) := by rw [Real.dist_eq, abs_sub_comm]
        _ ≤ dist (G i j) (G a b) := dist_le_pi_dist (G i j) (G a b) c
        _ < δ := hε hdp
    exact cell_stepAngle_eq_zero (hδ_le _)
      (hclose (i + 1) j (.inr rfl) (.inl rfl))
      (hclose (i + 1) (j + 1) (.inr rfl) (.inr rfl))
      (hclose i (j + 1) (.inl rfl) (.inr rfl))
  have hsum0 : (0 : ℝ) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (stepAngle (G i j) (G (i + 1) j) + stepAngle (G (i + 1) j) (G (i + 1) (j + 1)) +
          stepAngle (G (i + 1) (j + 1)) (G i (j + 1)) + stepAngle (G i (j + 1)) (G i j)) :=
    (Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ hcell_zero i hi j hj).symm
  have hhoriz :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (stepAngle (G i j) (G (i + 1) j) + stepAngle (G (i + 1) (j + 1)) (G i (j + 1)))) =
        (∑ i ∈ Finset.range N, stepAngle (G i 0) (G (i + 1) 0)) -
          ∑ i ∈ Finset.range N, stepAngle (G i N) (G (i + 1) N) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr : ∀ j ∈ Finset.range N,
        stepAngle (G i j) (G (i + 1) j) + stepAngle (G (i + 1) (j + 1)) (G i (j + 1)) =
          stepAngle (G i j) (G (i + 1) j) - stepAngle (G i (j + 1)) (G (i + 1) (j + 1)) := by
      intro j _; rw [stepAngle_symm (G i (j + 1)) (G (i + 1) (j + 1))]; ring
    rw [Finset.sum_congr rfl hcongr]
    exact Finset.sum_range_sub' (fun j ↦ stepAngle (G i j) (G (i + 1) j)) N
  have hvert :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (stepAngle (G (i + 1) j) (G (i + 1) (j + 1)) + stepAngle (G i (j + 1)) (G i j))) =
        (∑ j ∈ Finset.range N, stepAngle (G N j) (G N (j + 1))) -
          ∑ j ∈ Finset.range N, stepAngle (G 0 j) (G 0 (j + 1)) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : ∀ i ∈ Finset.range N,
        stepAngle (G (i + 1) j) (G (i + 1) (j + 1)) + stepAngle (G i (j + 1)) (G i j) =
          stepAngle (G (i + 1) j) (G (i + 1) (j + 1)) - stepAngle (G i j) (G i (j + 1)) := by
      intro i _; rw [stepAngle_symm (G i j) (G i (j + 1))]; ring
    rw [Finset.sum_congr rfl hcongr]
    exact Finset.sum_range_sub (fun i ↦ stepAngle (G i j) (G i (j + 1))) N
  have hsplit :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (stepAngle (G i j) (G (i + 1) j) + stepAngle (G (i + 1) j) (G (i + 1) (j + 1)) +
            stepAngle (G (i + 1) (j + 1)) (G i (j + 1)) + stepAngle (G i (j + 1)) (G i j))) =
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (stepAngle (G i j) (G (i + 1) j) + stepAngle (G (i + 1) (j + 1)) (G i (j + 1)))) +
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (stepAngle (G (i + 1) j) (G (i + 1) (j + 1)) + stepAngle (G i (j + 1)) (G i j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbot_pos : ∀ t : unitInterval, 0 < φ (t, 0) 1 := fun t ↦ by
    dsimp only [φ, Pi.sub_apply]; linarith [(abs_le.mp (hαY t)).1, hβ0]
  have htop_neg : ∀ t : unitInterval, φ (t, 1) 1 < 0 := fun t ↦ by
    dsimp only [φ, Pi.sub_apply]; linarith [(abs_le.mp (hαY t)).2, hβ1]
  have hright_pos : ∀ s : unitInterval, 0 < φ (1, s) 0 := fun s ↦ by
    dsimp only [φ, Pi.sub_apply]; linarith [hα1, (abs_le.mp (hβX s)).2]
  have hleft_neg : ∀ s : unitInterval, φ (0, s) 0 < 0 := fun s ↦ by
    dsimp only [φ, Pi.sub_apply]; linarith [hα0, (abs_le.mp (hβX s)).1]
  have hbot : (∑ i ∈ Finset.range N, stepAngle (G i 0) (G (i + 1) 0)) =
      angleN (φ (1, 0)) - angleN (φ (0, 0)) := by
    have h1 : ∀ i ∈ Finset.range N,
        stepAngle (G i 0) (G (i + 1) 0) = angleN (G (i + 1) 0) - angleN (G i 0) := by
      intro i _; dsimp only [G]; rw [gridUnitPt_zero]
      exact stepAngle_of_pos_snd (hbot_pos _) (hbot_pos _)
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub (fun i ↦ angleN (G i 0)) N]
    simp [G, gridUnitPt_zero, gridUnitPt_self hN1]
  have htop : (∑ i ∈ Finset.range N, stepAngle (G i N) (G (i + 1) N)) =
      angleS (φ (1, 1)) - angleS (φ (0, 1)) := by
    have h1 : ∀ i ∈ Finset.range N,
        stepAngle (G i N) (G (i + 1) N) = angleS (G (i + 1) N) - angleS (G i N) := by
      intro i _; dsimp only [G]; rw [gridUnitPt_self hN1]
      exact stepAngle_of_neg_snd (htop_neg _) (htop_neg _)
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub (fun i ↦ angleS (G i N)) N]
    simp [G, gridUnitPt_zero, gridUnitPt_self hN1]
  have hright : (∑ j ∈ Finset.range N, stepAngle (G N j) (G N (j + 1))) =
      angleE (φ (1, 1)) - angleE (φ (1, 0)) := by
    have h1 : ∀ j ∈ Finset.range N,
        stepAngle (G N j) (G N (j + 1)) = angleE (G N (j + 1)) - angleE (G N j) := by
      intro j _; dsimp only [G]; rw [gridUnitPt_self hN1]
      exact stepAngle_of_pos_fst (hright_pos _) (hright_pos _)
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub (fun j ↦ angleE (G N j)) N]
    simp [G, gridUnitPt_zero, gridUnitPt_self hN1]
  have hleft : (∑ j ∈ Finset.range N, stepAngle (G 0 j) (G 0 (j + 1))) =
      angleW (φ (0, 1)) - angleW (φ (0, 0)) := by
    have h1 : ∀ j ∈ Finset.range N,
        stepAngle (G 0 j) (G 0 (j + 1)) = angleW (G 0 (j + 1)) - angleW (G 0 j) := by
      intro j _; dsimp only [G]; rw [gridUnitPt_zero]
      exact stepAngle_of_neg_fst (hleft_neg _) (hleft_neg _)
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub (fun j ↦ angleW (G 0 j)) N]
    simp [G, gridUnitPt_zero, gridUnitPt_self hN1]
  rw [hsplit, hhoriz, hvert, hbot, htop, hright, hleft] at hsum0
  have hc10 := angleN_eq_angleE (hright_pos 0) (hbot_pos 1)
  have hc11 := angleE_eq_angleS (hright_pos 1) (htop_neg 1)
  have hc00 := angleN_eq_angleW (hleft_neg 0) (hbot_pos 0)
  have hc01 := angleS_eq_angleW_sub_two_pi (hleft_neg 1) (htop_neg 0)
  linarith [Real.pi_pos]

end PlanarCrossing

end Dynamics

/-! ### 3. Andersson's conservative torus endomorphism transitivity theorem -/

namespace UnitAddTorus

section AnderssonTheorem

private instance : LocallyConnectedSpace (UnitAddTorus (Fin 2)) :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.isCoinducing.locallyConnectedSpace

private abbrev torusProj2 : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun x i ↦ (x i : UnitAddCircle)

private abbrev intVec2 (v : Fin 2 → ℤ) : Fin 2 → ℝ := fun i ↦ (v i : ℝ)

private lemma intVec2_zero : intVec2 0 = 0 := by ext i; simp [intVec2]

private lemma intVec2_add (u v : Fin 2 → ℤ) : intVec2 (u + v) = intVec2 u + intVec2 v := by
  ext i; simp [intVec2]

private lemma intVec2_neg (u : Fin 2 → ℤ) : intVec2 (-u) = -intVec2 u := by ext i; simp [intVec2]

private lemma intVec2_sub (u v : Fin 2 → ℤ) : intVec2 (u - v) = intVec2 u - intVec2 v := by
  ext i; simp [intVec2]

private lemma intVec2_zsmul (k : ℤ) (u : Fin 2 → ℤ) : intVec2 (k • u) = k • intVec2 u := by
  ext i; dsimp only [intVec2, Pi.smul_apply]; simp [zsmul_eq_mul]

private lemma map_mulVec_intVec2 (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    M.map (Int.cast : ℤ → ℝ) *ᵥ intVec2 v = intVec2 (M *ᵥ v) := by
  ext i; simp [intVec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma torusProj2_add_intVec2 (x : Fin 2 → ℝ) (v : Fin 2 → ℤ) :
    torusProj2 (x + intVec2 v) = torusProj2 x :=
  (TauCeti.UnitAddTorus.coe_eq_coe_iff.mpr ⟨v, rfl⟩).symm

private def homeomorphPow {X : Type*} [TopologicalSpace X] (F : X ≃ₜ X) : ℕ → (X ≃ₜ X)
  | 0 => Homeomorph.refl X
  | n + 1 => (homeomorphPow F n).trans F

private lemma iterate_lift_props {E : Matrix (Fin 2) (Fin 2) ℤ}
    {g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)} {F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ)}
    (hlift : ∀ x, torusProj2 (F x) = g (torusProj2 x))
    (hequiv : ∀ x v, F (x + intVec2 v) = F x + E.map (Int.cast : ℤ → ℝ) *ᵥ intVec2 v) (n : ℕ) :
    (∀ x, torusProj2 (homeomorphPow F n x) = g^[n] (torusProj2 x)) ∧
      (∀ x v, homeomorphPow F n (x + intVec2 v) =
        homeomorphPow F n x + (E ^ n).map (Int.cast : ℤ → ℝ) *ᵥ intVec2 v) := by
  induction n with
  | zero => exact ⟨fun _ ↦ rfl, fun x v ↦ by simp [homeomorphPow]⟩
  | succ k ih =>
    obtain ⟨ih_lift, ih_eq⟩ := ih
    refine ⟨fun x ↦ ?_, fun x v ↦ ?_⟩
    · simp only [homeomorphPow, Homeomorph.trans_apply, hlift, ih_lift,
        Function.iterate_succ_apply']
    · simp only [homeomorphPow, Homeomorph.trans_apply]
      rw [ih_eq, map_mulVec_intVec2, hequiv, map_mulVec_intVec2, map_mulVec_intVec2,
        Matrix.mulVec_mulVec, ← pow_succ']

private lemma continuous_and_open_of_lift {g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    {F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ)} (hlift : ∀ x, torusProj2 (F x) = g (torusProj2 x)) :
    Continuous g ∧ IsOpenMap g := by
  have hq := TauCeti.UnitAddTorus.isOpenQuotientMap_coe (d := Fin 2)
  have hcomp : g ∘ torusProj2 = torusProj2 ∘ F := funext fun x ↦ (hlift x).symm
  refine ⟨?_, fun U hU ↦ ?_⟩
  · rw [hq.isQuotientMap.continuous_iff, hcomp]; exact hq.continuous.comp F.continuous
  · have himg : g '' U = torusProj2 '' (F '' (torusProj2 ⁻¹' U)) := by
      rw [← Set.image_comp, ← hcomp, Set.image_comp,
        (TauCeti.UnitAddTorus.surjective_coe (d := Fin 2)).image_preimage]
    rw [himg]; exact hq.isOpenMap _ (F.isOpenMap _ (hU.preimage hq.continuous))

private lemma isOpenMap_iterate {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : IsOpenMap f) (n : ℕ) : IsOpenMap (f^[n]) := by
  induction n with
  | zero => simpa using IsOpenMap.id
  | succ m ih => rw [Function.iterate_succ']; exact hf.comp ih

private lemma preimage_iterate_eq {X : Type*} {f : X → X} {S : Set X}
    (hfS : f ⁻¹' S = S) (n : ℕ) : (f^[n]) ⁻¹' S = S := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ', Set.preimage_comp, hfS, ih]

private lemma isProbabilityMeasure_volume_torus2 :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance

private lemma isOpenPosMeasure_volume_torus2 :
    Measure.IsOpenPosMeasure (volume : Measure (UnitAddTorus (Fin 2))) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance

private lemma exists_disjoint_invariant_open_of_not_transitive
    {g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hg_cont : Continuous g) (hg_open : IsOpenMap g)
    (hmp : MeasurePreserving g volume volume) (hnot : ¬ Dynamics.IsTopologicallyTransitive g) :
    ∃ V W : Set (UnitAddTorus (Fin 2)),
      IsOpen V ∧ V.Nonempty ∧ IsOpen W ∧ W.Nonempty ∧ Disjoint V W ∧
      g ⁻¹' V = V ∧ g ⁻¹' W = W := by
  have := isProbabilityMeasure_volume_torus2
  have := isOpenPosMeasure_volume_torus2
  rw [Dynamics.isTopologicallyTransitive_iff] at hnot
  push Not at hnot
  obtain ⟨U₀, W₀, hU₀_open, hU₀_ne, hW₀_open, hW₀_ne, hdisj₀⟩ := hnot
  have hdisj : ∀ n : ℕ, Disjoint (g^[n] '' U₀) W₀ := fun n ↦
    Set.disjoint_iff_inter_eq_empty.mpr (hdisj₀ n)
  let U : Set (UnitAddTorus (Fin 2)) := ⋃ k : ℕ, g^[k + 1] '' U₀
  have hU_open : IsOpen U := isOpen_iUnion fun k ↦ isOpenMap_iterate hg_open (k + 1) U₀ hU₀_open
  have hU_ne : U.Nonempty := let ⟨x, hx⟩ := hU₀_ne; ⟨g x, Set.mem_iUnion.mpr ⟨0, x, hx, rfl⟩⟩
  have hgU : g '' U ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨k + 1, x, hx, Function.iterate_succ_apply' g (k + 1) x⟩
  have hdisj_clUW₀ : Disjoint (closure U) W₀ :=
    (Set.disjoint_iUnion_left.mpr fun k ↦ hdisj (k + 1)).closure_left hW₀_open
  let V : Set (UnitAddTorus (Fin 2)) := interior (closure U)
  let W : Set (UnitAddTorus (Fin 2)) := (closure V)ᶜ
  have hUV : U ⊆ V := interior_maximal subset_closure hU_open
  have hV_open : IsOpen V := isOpen_interior
  have hclV : closure V = closure U :=
    subset_antisymm (closure_minimal interior_subset isClosed_closure) (closure_mono hUV)
  have hint_clV : interior (closure V) = V := by rw [hclV]
  have hW₀W : W₀ ⊆ W := by change W₀ ⊆ (closure V)ᶜ; rw [hclV]; exact hdisj_clUW₀.subset_compl_left
  have hgV_sub : V ⊆ g ⁻¹' V := by
    rw [← Set.image_subset_iff]
    have hg_clU : g '' closure U ⊆ closure U :=
      (image_closure_subset_closure_image hg_cont).trans (closure_mono hgU)
    exact interior_maximal ((Set.image_mono interior_subset).trans hg_clU) (hg_open V hV_open)
  have hdiff_null : volume (g ⁻¹' V \ V) = 0 := by
    rw [measure_sdiff hgV_sub hV_open.measurableSet.nullMeasurableSet (measure_ne_top _ _),
      hmp.measure_preimage hV_open.measurableSet.nullMeasurableSet, tsub_self]
  have hopen_diff_empty : g ⁻¹' V \ closure V = ∅ := by
    have hO_open : IsOpen (g ⁻¹' V \ closure V) :=
      (hV_open.preimage hg_cont).sdiff isClosed_closure
    have hO_null : volume (g ⁻¹' V \ closure V) = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff_right subset_closure) hdiff_null
    by_contra hne
    exact hO_open.measure_ne_zero volume (Set.nonempty_iff_ne_empty.mpr hne) hO_null
  have hpre_sub : g ⁻¹' V ⊆ interior (closure V) :=
    interior_maximal (Set.sdiff_eq_empty.mp hopen_diff_empty) (hV_open.preimage hg_cont)
  rw [hint_clV] at hpre_sub
  have hgV_eq : g ⁻¹' V = V := subset_antisymm hpre_sub hgV_sub
  have hgW_eq : g ⁻¹' W = W := by
    change g ⁻¹' (closure V)ᶜ = (closure V)ᶜ
    rw [Set.preimage_compl, hg_open.preimage_closure_eq_closure_preimage hg_cont V, hgV_eq]
  exact ⟨V, W, hV_open, hU_ne.mono hUV, isClosed_closure.isOpen_compl, hW₀_ne.mono hW₀W,
    disjoint_compl_right.mono_left subset_closure, hgV_eq, hgW_eq⟩

private lemma closure_connectedComponentIn_inter_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {S : Set X} (hS : IsOpen S) (x : X) :
    closure (connectedComponentIn S x) ∩ S ⊆ connectedComponentIn S x := by
  rintro y ⟨hy_cl, hyS⟩
  obtain ⟨z, hz_y, hz_x⟩ := mem_closure_iff.mp hy_cl (connectedComponentIn S y)
    hS.connectedComponentIn (mem_connectedComponentIn hyS)
  rw [connectedComponentIn_eq hz_x, ← connectedComponentIn_eq hz_y]
  exact mem_connectedComponentIn hyS

private lemma image_connectedComponentIn_eq_of_preimage_eq
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) {S : Set (UnitAddTorus (Fin 2))}
    (hS_open : IsOpen S) (hfS : f ⁻¹' S = S) {x : UnitAddTorus (Fin 2)} (hx : x ∈ S) :
    f '' connectedComponentIn S x = connectedComponentIn S (f x) := by
  let C := connectedComponentIn S x
  let K := connectedComponentIn S (f x)
  have hfxS : f x ∈ S := by change x ∈ f ⁻¹' S; rwa [hfS]
  have hsub : f '' C ⊆ K := by
    have h1 : f '' C ⊆ connectedComponentIn (f '' S) (f x) :=
      hf_cont.continuousOn.image_connectedComponentIn_subset hx
    have h2 : f '' S ⊆ S := calc
      f '' S = f '' (f ⁻¹' S) := by rw [hfS]
      _ ⊆ S := Set.image_preimage_subset f S
    exact h1.trans (connectedComponentIn_mono (f x) h2)
  refine subset_antisymm hsub ?_
  have hf_closed : IsClosedMap f := hf_cont.isClosedMap
  have hcl_img : closure (f '' C) ∩ S ⊆ f '' C := by
    rintro w ⟨hw_cl, hwS⟩
    obtain ⟨u, hu_cl, rfl⟩ :=
      closure_minimal (Set.image_mono subset_closure) (hf_closed _ isClosed_closure) hw_cl
    have huS : u ∈ S := by rw [← hfS]; exact hwS
    exact ⟨u, closure_connectedComponentIn_inter_subset hS_open x ⟨hu_cl, huS⟩, rfl⟩
  have hC_open : IsOpen (f '' C) := hf_open C hS_open.connectedComponentIn
  have hcov : K ⊆ f '' C ∪ (closure (f '' C))ᶜ := fun w hw ↦ by
    by_cases hw_cl : w ∈ closure (f '' C)
    · exact Or.inl (hcl_img ⟨hw_cl, connectedComponentIn_subset S (f x) hw⟩)
    · exact Or.inr hw_cl
  by_contra hnot
  obtain ⟨w, hwK, hw_not⟩ := Set.not_subset.mp hnot
  have hne1 : (K ∩ f '' C).Nonempty :=
    ⟨f x, mem_connectedComponentIn hfxS, ⟨x, mem_connectedComponentIn hx, rfl⟩⟩
  have hne2 : (K ∩ (closure (f '' C))ᶜ).Nonempty := ⟨w, hwK, (hcov hwK).resolve_left hw_not⟩
  obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_connectedComponentIn (f '' C) ((closure (f '' C))ᶜ)
    hC_open isClosed_closure.isOpen_compl hcov hne1 hne2
  exact hz2 (subset_closure hz1)

private lemma exists_periodic_connected_open_subset
    {g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hg_cont : Continuous g) (hg_open : IsOpenMap g) (hmp : MeasurePreserving g volume volume)
    {S : Set (UnitAddTorus (Fin 2))} (hS_open : IsOpen S) (hS_ne : S.Nonempty)
    (hgS : g ⁻¹' S = S) :
    ∃ (C : Set (UnitAddTorus (Fin 2))) (k : ℕ),
      1 ≤ k ∧ C ⊆ S ∧ IsOpen C ∧ IsConnected C ∧ (g^[k]) ⁻¹' C = C := by
  have := isProbabilityMeasure_volume_torus2
  have := isOpenPosMeasure_volume_torus2
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let C := connectedComponentIn S x₀
  have hC_sub : C ⊆ S := connectedComponentIn_subset S x₀
  have hC_open : IsOpen C := hS_open.connectedComponentIn
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx₀
  have hC_pos : volume C ≠ 0 := hC_open.measure_ne_zero volume hC_conn.nonempty
  obtain ⟨y, hyC, k, hk0, hky⟩ :=
    hmp.conservative.exists_mem_iterate_mem' hC_open.measurableSet hC_pos
  have hk1 : 1 ≤ k := Nat.pos_iff_ne_zero.mpr hk0
  have hgk_cont : Continuous (g^[k]) := hg_cont.iterate k
  have hgk_open : IsOpenMap (g^[k]) := isOpenMap_iterate hg_open k
  have hgkS : (g^[k]) ⁻¹' S = S := preimage_iterate_eq hgS k
  have hC_eq_y : C = connectedComponentIn S y := connectedComponentIn_eq hyC
  have hgk_img : g^[k] '' C = C := by
    rw [hC_eq_y,
      image_connectedComponentIn_eq_of_preimage_eq hgk_cont hgk_open hS_open hgkS (hC_sub hyC),
      ← hC_eq_y, ← connectedComponentIn_eq hky]
  have hC_sub_pre : C ⊆ (g^[k]) ⁻¹' C := Set.image_subset_iff.mp hgk_img.le
  have hpre_sub_S : (g^[k]) ⁻¹' C ⊆ S := by rw [← hgkS]; exact Set.preimage_mono hC_sub
  have hdiff_eq : (g^[k]) ⁻¹' C \ C = (g^[k]) ⁻¹' C ∩ (closure C)ᶜ := by
    ext z
    refine ⟨fun ⟨hz1, hz2⟩ ↦ ⟨hz1, fun hcl ↦ hz2 <|
      closure_connectedComponentIn_inter_subset hS_open x₀ ⟨hcl, hpre_sub_S hz1⟩⟩,
      fun ⟨hz1, hz2⟩ ↦ ⟨hz1, fun hzC ↦ hz2 (subset_closure hzC)⟩⟩
  have hdiff_open : IsOpen ((g^[k]) ⁻¹' C \ C) := by
    rw [hdiff_eq]; exact (hC_open.preimage hgk_cont).inter isClosed_closure.isOpen_compl
  have hdiff_null : volume ((g^[k]) ⁻¹' C \ C) = 0 := by
    rw [measure_sdiff hC_sub_pre hC_open.measurableSet.nullMeasurableSet (measure_ne_top _ _),
      (hmp.iterate k).measure_preimage hC_open.measurableSet.nullMeasurableSet, tsub_self]
  have hdiff_empty : (g^[k]) ⁻¹' C \ C = ∅ := by
    by_contra hne
    exact hdiff_open.measure_ne_zero volume (Set.nonempty_iff_ne_empty.mpr hne) hdiff_null
  exact ⟨C, k, hk1, hC_sub, hC_open, hC_conn,
    subset_antisymm (Set.sdiff_eq_empty.mp hdiff_empty) hC_sub_pre⟩

private def intShiftHomeo (m : Fin 2 → ℤ) : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
  Homeomorph.addRight (intVec2 m)

@[simp] private lemma intShiftHomeo_apply (m : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    intShiftHomeo m x = x + intVec2 m := rfl

private lemma homeomorph_image_connectedComponentIn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (H : X ≃ₜ Y) {U : Set X} {V : Set Y} (hUV : H '' U = V)
    {x : X} (hx : x ∈ U) :
    H '' connectedComponentIn U x = connectedComponentIn V (H x) := by
  have h1 : H '' connectedComponentIn U x ⊆ connectedComponentIn V (H x) := by
    rw [← hUV]; exact H.continuous.continuousOn.image_connectedComponentIn_subset hx
  have hUV_symm : H.symm '' V = U := by rw [← hUV, ← Set.image_comp]; simp
  have hHx : H x ∈ V := hUV ▸ ⟨x, hx, rfl⟩
  have h2 : H.symm '' connectedComponentIn V (H x) ⊆ connectedComponentIn U x := by
    simpa [← hUV_symm] using H.symm.continuous.continuousOn.image_connectedComponentIn_subset hHx
  exact subset_antisymm h1 fun y hy ↦ ⟨H.symm y, h2 ⟨y, hy, rfl⟩, H.apply_symm_apply y⟩

private lemma exists_stabilizer_subgroup_of_invariant_component
    {A : Matrix (Fin 2) (Fin 2) ℤ} {g' : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    {G : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ)}
    (hlift : ∀ x, torusProj2 (G x) = g' (torusProj2 x))
    (hequiv : ∀ x v, G (x + intVec2 v) = G x + A.map (Int.cast : ℤ → ℝ) *ᵥ intVec2 v)
    {C : Set (UnitAddTorus (Fin 2))} (hC_open : IsOpen C) (hC_conn : IsConnected C)
    (hgC : g' ⁻¹' C = C) :
    ∃ (C₀ : Set (Fin 2 → ℝ)) (x₀ : Fin 2 → ℝ) (Λ : AddSubgroup (Fin 2 → ℤ)),
      C₀ ⊆ torusProj2 ⁻¹' C ∧ x₀ ∈ C₀ ∧ IsPathConnected C₀ ∧
      (∀ m ∈ Λ, intShiftHomeo m '' C₀ = C₀) ∧
      (∀ m : Fin 2 → ℤ, A *ᵥ m ∈ Λ ↔ m ∈ Λ) ∧
      (∀ k : Fin 2 → ℤ, ∃ m : Fin 2 → ℤ, k - A *ᵥ m ∈ Λ) := by
  have hq := TauCeti.UnitAddTorus.isOpenQuotientMap_coe (d := Fin 2)
  have hsurj := TauCeti.UnitAddTorus.surjective_coe (d := Fin 2)
  let preC : Set (Fin 2 → ℝ) := torusProj2 ⁻¹' C
  have hpreC_open : IsOpen preC := hC_open.preimage hq.continuous
  obtain ⟨z₀, hz₀⟩ := hC_conn.nonempty
  obtain ⟨x₀, rfl⟩ := hsurj z₀
  have hx₀U : x₀ ∈ preC := hz₀
  let C₀ : Set (Fin 2 → ℝ) := connectedComponentIn preC x₀
  have hC₀_sub : C₀ ⊆ preC := connectedComponentIn_subset preC x₀
  have hC₀_open : IsOpen C₀ := hpreC_open.connectedComponentIn
  have hC₀_path : IsPathConnected C₀ :=
    hC₀_open.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx₀U)
  have hx₀C₀ : x₀ ∈ C₀ := mem_connectedComponentIn hx₀U
  have hT_U : ∀ m : Fin 2 → ℤ, intShiftHomeo m '' preC = preC := fun m ↦ by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y - intVec2 m, ?_, by simp⟩⟩
    · rintro ⟨x, hx, rfl⟩
      change torusProj2 (x + intVec2 m) ∈ C
      rw [torusProj2_add_intVec2]; exact hx
    · change torusProj2 (y - intVec2 m) ∈ C
      have hy' : torusProj2 (y + intVec2 (-m)) ∈ C := by
        rw [torusProj2_add_intVec2]; exact hy
      rwa [intVec2_neg, ← sub_eq_add_neg] at hy'
  have hT_comp : ∀ m : Fin 2 → ℤ,
      intShiftHomeo m '' C₀ = connectedComponentIn preC (x₀ + intVec2 m) :=
    fun m ↦ homeomorph_image_connectedComponentIn (intShiftHomeo m) (hT_U m) hx₀U
  have hT_add : ∀ m₁ m₂ : Fin 2 → ℤ, (S : Set (Fin 2 → ℝ)) →
      intShiftHomeo (m₁ + m₂) '' S = intShiftHomeo m₁ '' (intShiftHomeo m₂ '' S) := by
    intro m₁ m₂ S; rw [← Set.image_comp]; congr 1; ext x i; simp [intVec2_add]; ring
  let S₁ : Set (Fin 2 → ℝ) := ⋃ m : Fin 2 → ℤ, intShiftHomeo m '' C₀
  have hS₁_sub : S₁ ⊆ preC := Set.iUnion_subset fun m ↦ by
    rw [hT_comp m]; exact connectedComponentIn_subset preC _
  have hS₁_open : IsOpen S₁ := isOpen_iUnion fun m ↦ (intShiftHomeo m).isOpenMap C₀ hC₀_open
  have hS₂_open : IsOpen (preC \ S₁) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyU, hy_not⟩
    refine Filter.mem_of_superset (hpreC_open.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hyU)) fun w hw ↦
        ⟨connectedComponentIn_subset preC y hw, fun hwS₁ ↦ ?_⟩
    obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp hwS₁
    rw [hT_comp m] at hwm
    have heq : connectedComponentIn preC y = intShiftHomeo m '' C₀ := by
      rw [hT_comp m, connectedComponentIn_eq hw, ← connectedComponentIn_eq hwm]
    exact hy_not (Set.mem_iUnion.mpr ⟨m, heq ▸ mem_connectedComponentIn hyU⟩)
  have hS₁_sat : torusProj2 ⁻¹' (torusProj2 '' S₁) = S₁ := by
    refine subset_antisymm ?_ (Set.subset_preimage_image _ _)
    rintro y ⟨w, hw, hwy⟩
    obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp hw
    obtain ⟨n, rfl⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp hwy
    refine Set.mem_iUnion.mpr ⟨n + m, ?_⟩
    rw [hT_add n m C₀]; exact ⟨w, hwm, rfl⟩
  have hpreC_eq : preC = S₁ := by
    refine subset_antisymm ?_ hS₁_sub
    by_contra hnot
    obtain ⟨y, hyU, hy_not⟩ := Set.not_subset.mp hnot
    have hcov : C ⊆ torusProj2 '' S₁ ∪ torusProj2 '' (preC \ S₁) := fun z hz ↦ by
      obtain ⟨u, rfl⟩ := hsurj z
      by_cases hu : u ∈ S₁
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨u, ⟨hz, hu⟩, rfl⟩
    have hne1 : (C ∩ torusProj2 '' S₁).Nonempty := ⟨torusProj2 x₀, hz₀,
      ⟨x₀, Set.mem_iUnion.mpr ⟨0, x₀, hx₀C₀, by simp [intVec2_zero]⟩, rfl⟩⟩
    have hne2 : (C ∩ torusProj2 '' (preC \ S₁)).Nonempty :=
      ⟨torusProj2 y, hyU, ⟨y, ⟨hyU, hy_not⟩, rfl⟩⟩
    obtain ⟨z, _, hz1, ⟨w, ⟨_, hw_not⟩, rfl⟩⟩ :=
      hC_conn.isPreconnected (torusProj2 '' S₁) (torusProj2 '' (preC \ S₁))
        (hq.isOpenMap _ hS₁_open) (hq.isOpenMap _ hS₂_open) hcov hne1 hne2
    exact hw_not (hS₁_sat ▸ hz1)
  have hG_pre : G ⁻¹' preC = preC := by
    ext x; simp only [preC, Set.mem_preimage, hlift]
    change x ∈ torusProj2 ⁻¹' (g' ⁻¹' C) ↔ x ∈ torusProj2 ⁻¹' C; rw [hgC]
  have hG_U : G '' preC = preC := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨G.symm y, ?_, G.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩; change x ∈ G ⁻¹' preC; rwa [hG_pre]
    · rw [← hG_pre, Set.mem_preimage, G.apply_symm_apply]; exact hy
  have hGx₀ : G x₀ ∈ S₁ := hpreC_eq ▸ (hG_U ▸ ⟨x₀, hx₀U, rfl⟩)
  obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hGx₀
  have hG_C₀ : G '' C₀ = intShiftHomeo m₀ '' C₀ := by
    rw [homeomorph_image_connectedComponentIn G hG_U hx₀U, hT_comp m₀]
    rw [hT_comp m₀] at hm₀
    exact (connectedComponentIn_eq hm₀).symm
  let G₁ : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) := G.trans (intShiftHomeo (-m₀))
  have hG₁_comp : (intShiftHomeo (-m₀) ∘ G) = G₁ := funext fun _ ↦ rfl
  have hG₁_img (S : Set (Fin 2 → ℝ)) : G₁ '' S = intShiftHomeo (-m₀) '' (G '' S) := by
    rw [← Set.image_comp, hG₁_comp]
  have hG₁_C₀ : G₁ '' C₀ = C₀ := by
    rw [hG₁_img, hG_C₀, ← hT_add (-m₀) m₀ C₀, neg_add_cancel]
    ext x; simp [intVec2_zero]
  have hG₁_U : G₁ '' preC = preC := by
    rw [hG₁_img, hG_U, hT_U (-m₀)]
  have hG₁_equiv : ∀ x v, G₁ (x + intVec2 v) = G₁ x + intVec2 (A *ᵥ v) := fun x v ↦ by
    simp only [G₁, Homeomorph.trans_apply, intShiftHomeo_apply, hequiv, map_mulVec_intVec2]
    abel
  have hG₁_shift : ∀ m : Fin 2 → ℤ,
      G₁ '' (intShiftHomeo m '' C₀) = intShiftHomeo (A *ᵥ m) '' C₀ := fun m ↦ by
    have hcomm : (G₁ ∘ intShiftHomeo m) = (intShiftHomeo (A *ᵥ m) ∘ G₁) := by
      ext x i; simp [hG₁_equiv]
    rw [← Set.image_comp, hcomm, Set.image_comp, hG₁_C₀]
  let Λ : AddSubgroup (Fin 2 → ℤ) :=
    { carrier := {m : Fin 2 → ℤ | intShiftHomeo m '' C₀ = C₀}
      zero_mem' := by change intShiftHomeo 0 '' C₀ = C₀; ext x; simp [intVec2_zero]
      add_mem' := fun {a b} ha hb ↦ by
        change intShiftHomeo (a + b) '' C₀ = C₀; rw [hT_add, hb, ha]
      neg_mem' := fun {a} ha ↦ by
        change intShiftHomeo (-a) '' C₀ = C₀
        have ha' : intShiftHomeo a '' C₀ = C₀ := ha
        calc intShiftHomeo (-a) '' C₀
            = intShiftHomeo (-a) '' (intShiftHomeo a '' C₀) := by rw [ha']
          _ = intShiftHomeo (-a + a) '' C₀ := (hT_add (-a) a C₀).symm
          _ = intShiftHomeo 0 '' C₀ := by rw [neg_add_cancel]
          _ = C₀ := by ext x; simp [intVec2_zero] }
  have hmem_iff_inter : ∀ m : Fin 2 → ℤ, m ∈ Λ ↔ (intShiftHomeo m '' C₀ ∩ C₀).Nonempty := by
    intro m
    refine ⟨fun hm ↦ by change intShiftHomeo m '' C₀ = C₀ at hm; rw [hm]; exact ⟨x₀, hx₀C₀, hx₀C₀⟩,
      fun ⟨z, hz1, hz2⟩ ↦ ?_⟩
    change intShiftHomeo m '' C₀ = C₀
    rw [hT_comp m] at hz1 ⊢
    exact (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
  have hH1 : ∀ m : Fin 2 → ℤ, A *ᵥ m ∈ Λ ↔ m ∈ Λ := fun m ↦ by
    change intShiftHomeo (A *ᵥ m) '' C₀ = C₀ ↔ intShiftHomeo m '' C₀ = C₀
    rw [← hG₁_shift m]
    exact ⟨fun h ↦ G₁.injective.image_injective (h.trans hG₁_C₀.symm),
      fun h ↦ by rw [h, hG₁_C₀]⟩
  have hH2 : ∀ k : Fin 2 → ℤ, ∃ m : Fin 2 → ℤ, k - A *ᵥ m ∈ Λ := fun k ↦ by
    have hxkU : x₀ + intVec2 k ∈ preC := by rw [← hT_U k]; exact ⟨x₀, hx₀U, rfl⟩
    have hmemG₁ : x₀ + intVec2 k ∈ G₁ '' preC := by rwa [hG₁_U]
    obtain ⟨u, _, hu_eq⟩ := hmemG₁
    have huU : G₁.symm (x₀ + intVec2 k) ∈ preC := by rwa [← hu_eq, G₁.symm_apply_apply]
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hpreC_eq ▸ huU)
    refine ⟨m, (hmem_iff_inter (k - A *ᵥ m)).mpr ?_⟩
    have h1 : x₀ + intVec2 k ∈ intShiftHomeo (A *ᵥ m) '' C₀ := by
      rw [← hG₁_shift m]; exact ⟨G₁.symm (x₀ + intVec2 k), hm, G₁.apply_symm_apply _⟩
    obtain ⟨w, hwC₀, hw_eq⟩ := h1
    refine ⟨w, ⟨x₀, hx₀C₀, ?_⟩, hwC₀⟩
    have hw_eq' : w + intVec2 (A *ᵥ m) = x₀ + intVec2 k := hw_eq
    simp only [intShiftHomeo_apply, intVec2_sub]
    ext i
    have hi := congrFun hw_eq' i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  exact ⟨C₀, x₀, Λ, hC₀_sub, hx₀C₀, hC₀_path, fun m hm ↦ hm, hH1, hH2⟩

private def vecDet2 (u w : Fin 2 → ℤ) : ℤ := u 0 * w 1 - u 1 * w 0

private lemma vecDet2_mulVec (M : Matrix (Fin 2) (Fin 2) ℤ) (u w : Fin 2 → ℤ) :
    vecDet2 (M *ᵥ u) (M *ᵥ w) = M.det * vecDet2 u w := by
  simp only [vecDet2, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma exists_axis_multiples_mem_subgroup {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : 2 ≤ A.det.natAbs) (hspec : A.HasNoUnitCircleEigenvalues)
    (Λ : AddSubgroup (Fin 2 → ℤ))
    (hH1 : ∀ m : Fin 2 → ℤ, A *ᵥ m ∈ Λ ↔ m ∈ Λ)
    (hH2 : ∀ k : Fin 2 → ℤ, ∃ m : Fin 2 → ℤ, k - A *ᵥ m ∈ Λ) :
    ∃ N : ℕ, 1 ≤ N ∧ ![(N : ℤ), 0] ∈ Λ ∧ ![0, (N : ℤ)] ∈ Λ := by
  obtain ⟨hnot1, hnotm1⟩ :=
    (Matrix.hasNoUnitCircleEigenvalues_iff_not_isRoot_one_neg_one hdet).mp hspec
  have hex_rank2 : ∃ u ∈ Λ, ∃ w ∈ Λ, vecDet2 u w ≠ 0 := by
    by_contra hrank1
    push Not at hrank1
    by_cases hzero : ∀ u ∈ Λ, u = 0
    · obtain ⟨m₀, hm₀⟩ := hH2 ![1, 0]
      obtain ⟨m₁, hm₁⟩ := hH2 ![0, 1]
      have eq0 : A *ᵥ m₀ = ![1, 0] := (sub_eq_zero.mp (hzero _ hm₀)).symm
      have eq1 : A *ᵥ m₁ = ![0, 1] := (sub_eq_zero.mp (hzero _ hm₁)).symm
      have hdet1 : A.det * vecDet2 m₀ m₁ = 1 := by
        calc A.det * vecDet2 m₀ m₁ = vecDet2 (A *ᵥ m₀) (A *ᵥ m₁) := (vecDet2_mulVec A m₀ m₁).symm
          _ = vecDet2 ![1, 0] ![0, 1] := by rw [eq0, eq1]
          _ = 1 := by decide
      have habs1 : A.det.natAbs ∣ 1 :=
        ⟨(vecDet2 m₀ m₁).natAbs, by rw [← Int.natAbs_mul, hdet1]; rfl⟩
      have := Nat.le_of_dvd zero_lt_one habs1
      omega
    · push Not at hzero
      obtain ⟨v₀, hv₀Λ, hv₀_ne⟩ := hzero
      let g : ℕ := Int.gcd (v₀ 0) (v₀ 1)
      have hg0 : g ≠ 0 := fun hg ↦ hv₀_ne <| by
        obtain ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.mp hg
        ext i; fin_cases i <;> assumption
      have hg_int : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
      let p : Fin 2 → ℤ := fun i ↦ v₀ i / (g : ℤ)
      have hp_mul : ∀ i, (g : ℤ) * p i = v₀ i := fun i ↦ by
        fin_cases i
        · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left (v₀ 0) (v₀ 1))
        · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right (v₀ 0) (v₀ 1))
      let a : ℤ := Int.gcdA (v₀ 0) (v₀ 1)
      let b : ℤ := Int.gcdB (v₀ 0) (v₀ 1)
      have hbez : p 0 * a + p 1 * b = 1 := by
        apply mul_left_cancel₀ hg_int
        have hgcd := Int.gcd_eq_gcd_ab (v₀ 0) (v₀ 1)
        have h0 := hp_mul 0; have h1 := hp_mul 1
        dsimp only [g, a, b] at hgcd h0 h1 ⊢
        linear_combination -hgcd + a * h0 + b * h1
      let q : Fin 2 → ℤ := ![-b, a]
      have hpq : vecDet2 p q = 1 := by
        dsimp only [vecDet2, q]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      have hdecomp : ∀ x : Fin 2 → ℤ, x = vecDet2 x q • p + vecDet2 p x • q := fun x ↦ by
        ext i; fin_cases i
        · dsimp only [vecDet2, q, Pi.add_apply, Pi.smul_apply]
          simp only [zsmul_eq_mul, Int.cast_id, Matrix.cons_val_zero, Matrix.cons_val_one,
            Fin.zero_eta]
          linear_combination -x 0 * hbez
        · dsimp only [vecDet2, q, Pi.add_apply, Pi.smul_apply]
          simp only [zsmul_eq_mul, Int.cast_id, Matrix.cons_val_zero, Matrix.cons_val_one,
            Fin.mk_one]
          linear_combination -x 1 * hbez
      have hφ_zero : ∀ u ∈ Λ, vecDet2 p u = 0 := fun u hu ↦ by
        apply mul_left_cancel₀ hg_int
        have hv₀u : vecDet2 v₀ u = 0 := hrank1 v₀ hv₀Λ u hu
        have h0 := hp_mul 0; have h1 := hp_mul 1
        dsimp only [vecDet2] at hv₀u ⊢
        linear_combination hv₀u + u 1 * h0 - u 0 * h1
      have hAp_zero : vecDet2 p (A *ᵥ p) = 0 := by
        have hAv₀ : A *ᵥ v₀ ∈ Λ := (hH1 v₀).mpr hv₀Λ
        have hAv₀_eq : A *ᵥ v₀ = (g : ℤ) • (A *ᵥ p) := by
          rw [← Matrix.mulVec_smul]; congr 1; ext i; exact (hp_mul i).symm
        have hzero_g : vecDet2 p ((g : ℤ) • (A *ᵥ p)) = 0 := hAv₀_eq ▸ hφ_zero _ hAv₀
        apply mul_left_cancel₀ hg_int
        dsimp only [vecDet2, Pi.smul_apply] at hzero_g ⊢
        simp only [zsmul_eq_mul, Int.cast_id] at hzero_g
        linear_combination hzero_g
      let d : ℤ := vecDet2 p (A *ᵥ q)
      have hφ_mul : ∀ x : Fin 2 → ℤ, vecDet2 p (A *ᵥ x) = d * vecDet2 p x := fun x ↦ by
        conv_lhs => rw [hdecomp x]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        dsimp only [vecDet2, d, Pi.add_apply, Pi.smul_apply] at hAp_zero ⊢
        simp only [zsmul_eq_mul, Int.cast_id]
        linear_combination (x 0 * q 1 - x 1 * q 0) * hAp_zero
      obtain ⟨m, hm⟩ := hH2 q
      have hdm : d * vecDet2 p m = 1 := by
        have hsub : vecDet2 p (q - A *ᵥ m) = 0 := hφ_zero _ hm
        have hexp : vecDet2 p (q - A *ᵥ m) = vecDet2 p q - vecDet2 p (A *ᵥ m) := by
          dsimp only [vecDet2, Pi.sub_apply]; ring
        rw [hexp, hpq, hφ_mul m] at hsub; linarith
      have hBe₀ : p 0 * (-A 1 0) - p 1 * (d - A 0 0) = 0 := by
        have hm0 := hφ_mul ![1, 0]
        simp only [vecDet2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hm0
        linarith
      have hBe₁ : p 0 * (d - A 1 1) - p 1 * (-A 0 1) = 0 := by
        have hm1 := hφ_mul ![0, 1]
        simp only [vecDet2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hm1
        linarith
      have hchar : d ^ 2 - (A 0 0 + A 1 1) * d + (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
        linear_combination -((d - A 0 0) * (d - A 1 1) - (-A 1 0) * (-A 0 1)) * hbez +
          (a * (d - A 0 0) + b * (-A 1 0)) * hBe₁ - (a * (-A 0 1) + b * (d - A 1 1)) * hBe₀
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdm with ⟨hd, _⟩ | ⟨hd, _⟩
      · apply hnot1
        rw [hd] at hchar
        rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
        simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        exact_mod_cast hchar
      · apply hnotm1
        rw [hd] at hchar
        rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
        simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        exact_mod_cast hchar
  obtain ⟨u, huΛ, w, hwΛ, hΔ⟩ := hex_rank2
  let Δ : ℤ := vecDet2 u w
  have he₀Δ : ![Δ, 0] ∈ Λ := by
    have hlin : w 1 • u - u 1 • w ∈ Λ := Λ.sub_mem (Λ.zsmul_mem huΛ (w 1)) (Λ.zsmul_mem hwΛ (u 1))
    convert hlin using 1
    ext i; fin_cases i <;>
      (dsimp only [Pi.sub_apply, Pi.smul_apply]; simp [Δ, vecDet2]; ring)
  have he₁Δ : ![0, Δ] ∈ Λ := by
    have hlin : u 0 • w - w 0 • u ∈ Λ := Λ.sub_mem (Λ.zsmul_mem hwΛ (u 0)) (Λ.zsmul_mem huΛ (w 0))
    convert hlin using 1
    ext i; fin_cases i <;>
      (dsimp only [Pi.sub_apply, Pi.smul_apply]; simp [Δ, vecDet2]; ring)
  refine ⟨Δ.natAbs, by omega, ?_, ?_⟩
  · rcases Int.natAbs_eq Δ with hEq | hEq
    · rwa [hEq] at he₀Δ
    · convert Λ.neg_mem he₀Δ using 1; ext i; (fin_cases i <;> simp); omega
  · rcases Int.natAbs_eq Δ with hEq | hEq
    · rwa [hEq] at he₁Δ
    · convert Λ.neg_mem he₁Δ using 1; ext i; (fin_cases i <;> simp); omega

private lemma exists_bounded_perp_path_in_component {C₀ : Set (Fin 2 → ℝ)} {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ ∈ C₀) (hC₀_path : IsPathConnected C₀)
    {v : Fin 2 → ℤ} (hv_shift : ∀ m : ℤ, intShiftHomeo (m • v) '' C₀ = C₀)
    {c_perp : Fin 2} (hv_perp : v c_perp = 0) :
    ∃ M : ℝ, ∀ K : ℕ, ∃ α : unitInterval → Fin 2 → ℝ,
      Continuous α ∧ (∀ t, α t ∈ C₀) ∧ (∀ t, |α t c_perp| ≤ M) ∧
      α 0 = x₀ + (-(K : ℤ)) • intVec2 v ∧ α 1 = x₀ + (K : ℤ) • intVec2 v := by
  have hx₁ : x₀ + intVec2 v ∈ C₀ := by rw [← hv_shift 1, one_smul]; exact ⟨x₀, hx₀, rfl⟩
  obtain ⟨γ, hγC₀⟩ := hC₀_path.joinedIn x₀ hx₀ (x₀ + intVec2 v) hx₁
  obtain ⟨tMax, _, htMax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (((continuous_apply c_perp).comp γ.continuous).abs).continuousOn
  let M : ℝ := |γ tMax c_perp| + 1
  have hγ_le : ∀ t : unitInterval, |γ t c_perp| ≤ M := fun t ↦
    (isMaxOn_iff.mp htMax t (mem_univ t)).trans (by dsimp only [Function.comp_apply, M]; linarith)
  have hshift_mem : ∀ (m : ℤ) (z : Fin 2 → ℝ), z ∈ C₀ → z + m • intVec2 v ∈ C₀ := by
    intro m z hz; rw [← hv_shift m]
    exact ⟨z, hz, by simp only [intShiftHomeo_apply, intVec2_zsmul]⟩
  have hshift_perp : ∀ (m : ℤ) (z : Fin 2 → ℝ), (z + m • intVec2 v) c_perp = z c_perp := by
    intro m z; dsimp only [intVec2, Pi.add_apply, Pi.smul_apply]; simp [hv_perp]
  let seg (m : ℤ) : Path (x₀ + m • intVec2 v) (x₀ + (m + 1) • intVec2 v) :=
    (γ.map (continuous_add_const (m • intVec2 v))).cast rfl (by rw [add_zsmul, one_zsmul]; abel)
  have hseg_C₀ : ∀ (m : ℤ) (t : unitInterval), seg m t ∈ C₀ := fun m t ↦
    hshift_mem m (γ t) (hγC₀ t)
  have hseg_le : ∀ (m : ℤ) (t : unitInterval), |seg m t c_perp| ≤ M := fun m t ↦ by
    change |(γ t + m • intVec2 v) c_perp| ≤ M; rw [hshift_perp]; exact hγ_le t
  have hchain : ∀ (a : ℤ) (n : ℕ),
      ∃ p : Path (x₀ + a • intVec2 v) (x₀ + (a + (n : ℤ)) • intVec2 v),
        (∀ t, p t ∈ C₀) ∧ (∀ t, |p t c_perp| ≤ M) := by
    intro a n
    induction n with
    | zero =>
      refine ⟨(Path.refl (x₀ + a • intVec2 v)).cast rfl (by simp),
        fun _ ↦ hshift_mem a x₀ hx₀, fun _ ↦ ?_⟩
      change |(x₀ + a • intVec2 v) c_perp| ≤ M; rw [hshift_perp]; simpa using hγ_le 0
    | succ k ih =>
      obtain ⟨p, hpC₀, hp_le⟩ := ih
      let q : Path (x₀ + a • intVec2 v) (x₀ + (a + ((k + 1 : ℕ) : ℤ)) • intVec2 v) :=
        (p.trans (seg (a + k))).cast rfl (by push_cast; rw [add_assoc])
      refine ⟨q, fun t ↦ ?_, fun t ↦ ?_⟩
      · have hrange : q t ∈ Set.range (p.trans (seg (a + k))) := ⟨t, rfl⟩
        rw [Path.trans_range] at hrange
        rcases hrange with ⟨s, hsq⟩ | ⟨s, hsq⟩
        · rw [← hsq]; exact hpC₀ s
        · rw [← hsq]; exact hseg_C₀ _ s
      · have hrange : q t ∈ Set.range (p.trans (seg (a + k))) := ⟨t, rfl⟩
        rw [Path.trans_range] at hrange
        rcases hrange with ⟨s, hsq⟩ | ⟨s, hsq⟩
        · rw [← hsq]; exact hp_le s
        · rw [← hsq]; exact hseg_le _ s
  refine ⟨M, fun K ↦ ?_⟩
  obtain ⟨p, hpC₀, hp_le⟩ := hchain (-(K : ℤ)) (2 * K)
  have hend : -(K : ℤ) + ((2 * K : ℕ) : ℤ) = (K : ℤ) := by push_cast; omega
  exact ⟨p, p.continuous, hpC₀, hp_le, p.source, p.target.trans (by rw [hend])⟩

/-- **Andersson's conservative torus endomorphism transitivity theorem**
(Andersson 2016, *Nonlinearity* 29, 1047–1055): if `E : Matrix (Fin 2) (Fin 2) ℤ` satisfies
`2 ≤ E.det.natAbs` and `E.HasNoUnitCircleEigenvalues`, and `g : UnitAddTorus (Fin 2) →
UnitAddTorus (Fin 2)` preserves Haar `volume` and admits a planar homeomorphism lift
`F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ)` equivariant with respect to `E`, then `g` is topologically
transitive. -/
theorem isTopologicallyTransitive_of_hasNoUnitCircleEigenvalues
    {E : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 2 ≤ E.det.natAbs)
    (hspec : E.HasNoUnitCircleEigenvalues)
    {g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hmp : MeasurePreserving g volume volume)
    {F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ)}
    (hlift : ∀ x : Fin 2 → ℝ,
      (fun i ↦ ((F x i : ℝ) : UnitAddCircle)) = g (fun i ↦ ((x i : ℝ) : UnitAddCircle)))
    (hequiv : ∀ (x : Fin 2 → ℝ) (v : Fin 2 → ℤ),
      F (x + fun i ↦ (v i : ℝ)) =
        F x + E.map (Int.cast : ℤ → ℝ) *ᵥ (fun i ↦ (v i : ℝ))) :
    Dynamics.IsTopologicallyTransitive g := by
  by_contra hnot
  obtain ⟨hg_cont, hg_open⟩ := continuous_and_open_of_lift hlift
  obtain ⟨V, W, hV_open, hV_ne, hW_open, hW_ne, hdisj_VW, hgV, hgW⟩ :=
    exists_disjoint_invariant_open_of_not_transitive hg_cont hg_open hmp hnot
  obtain ⟨C, k₁, hk₁, hCV, hC_open, hC_conn, hgk₁C⟩ :=
    exists_periodic_connected_open_subset hg_cont hg_open hmp hV_open hV_ne hgV
  obtain ⟨D, k₂, hk₂, hDW, hD_open, hD_conn, hgk₂D⟩ :=
    exists_periodic_connected_open_subset hg_cont hg_open hmp hW_open hW_ne hgW
  let k : ℕ := k₁ * k₂
  have hk_pos : 1 ≤ k := Nat.mul_pos hk₁ hk₂
  have hgkC : (g^[k]) ⁻¹' C = C := by
    simpa [k, Function.iterate_mul] using preimage_iterate_eq hgk₁C k₂
  have hgkD : (g^[k]) ⁻¹' D = D := by
    simpa [k, mul_comm k₁ k₂, Function.iterate_mul] using preimage_iterate_eq hgk₂D k₁
  let A : Matrix (Fin 2) (Fin 2) ℤ := E ^ k
  obtain ⟨hG_lift, hG_equiv⟩ := iterate_lift_props hlift hequiv k
  have hAdet : 2 ≤ A.det.natAbs := by
    dsimp only [A]; rw [Matrix.det_pow, Int.natAbs_pow]
    exact le_trans (by simpa using hdet) (Nat.pow_le_pow_right (by omega) hk_pos)
  have hAspec : A.HasNoUnitCircleEigenvalues :=
    (Matrix.hasNoUnitCircleEigenvalues_pow_iff E hk_pos).mpr hspec
  obtain ⟨C₀, x₀, ΛC, hC₀_sub, hx₀, hC₀_path, hΛC_shift, hΛC_H1, hΛC_H2⟩ :=
    exists_stabilizer_subgroup_of_invariant_component hG_lift hG_equiv hC_open hC_conn hgkC
  obtain ⟨D₀, y₀, ΛD, hD₀_sub, hy₀, hD₀_path, hΛD_shift, hΛD_H1, hΛD_H2⟩ :=
    exists_stabilizer_subgroup_of_invariant_component hG_lift hG_equiv hD_open hD_conn hgkD
  obtain ⟨NC, hNC1, hNC_e0, _⟩ := exists_axis_multiples_mem_subgroup hAdet hAspec ΛC hΛC_H1 hΛC_H2
  obtain ⟨ND, hND1, _, hND_e1⟩ := exists_axis_multiples_mem_subgroup hAdet hAspec ΛD hΛD_H1 hΛD_H2
  let N : ℕ := NC * ND
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.mul_pos hNC1 hND1)
  let vC : Fin 2 → ℤ := ![(N : ℤ), 0]
  let vD : Fin 2 → ℤ := ![0, (N : ℤ)]
  have hvC_mem : vC ∈ ΛC := by
    convert ΛC.zsmul_mem hNC_e0 (ND : ℤ) using 1
    ext i; fin_cases i <;> (dsimp only [Pi.smul_apply]; simp [vC, N, mul_comm])
  have hvD_mem : vD ∈ ΛD := by
    convert ΛD.zsmul_mem hND_e1 (NC : ℤ) using 1
    ext i; fin_cases i <;> (dsimp only [Pi.smul_apply]; simp [vD, N])
  obtain ⟨Y, hpathC⟩ := exists_bounded_perp_path_in_component hx₀ hC₀_path
    (fun m ↦ hΛC_shift _ (ΛC.zsmul_mem hvC_mem m)) (c_perp := 1) rfl
  obtain ⟨X, hpathD⟩ := exists_bounded_perp_path_in_component hy₀ hD₀_path
    (fun m ↦ hΛD_shift _ (ΛD.zsmul_mem hvD_mem m)) (c_perp := 0) rfl
  obtain ⟨K, hK⟩ := exists_nat_gt ((|x₀ 0| + X + 1) / (N : ℝ))
  obtain ⟨L, hL⟩ := exists_nat_gt ((|y₀ 1| + Y + 1) / (N : ℝ))
  have hKN : |x₀ 0| + X + 1 < (K : ℝ) * (N : ℝ) := (div_lt_iff₀ hN_pos).mp hK
  have hLN : |y₀ 1| + Y + 1 < (L : ℝ) * (N : ℝ) := (div_lt_iff₀ hN_pos).mp hL
  obtain ⟨α, hα_cont, hα_C₀, hα_Y, hα0, hα1⟩ := hpathC K
  obtain ⟨β, hβ_cont, hβ_D₀, hβ_X, hβ0, hβ1⟩ := hpathD L
  have hα0_lt : α 0 0 < -X := by
    rw [hα0]; dsimp only [intVec2, vC, Pi.add_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Matrix.cons_val_zero, Int.cast_neg, Int.cast_natCast, neg_mul]
    linarith [le_abs_self (x₀ 0)]
  have hα1_gt : X < α 1 0 := by
    rw [hα1]; dsimp only [intVec2, vC, Pi.add_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Matrix.cons_val_zero, Int.cast_natCast]
    linarith [neg_abs_le (x₀ 0)]
  have hβ0_lt : β 0 1 < -Y := by
    rw [hβ0]; dsimp only [intVec2, vD, Pi.add_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      Int.cast_neg, Int.cast_natCast, neg_mul]
    linarith [le_abs_self (y₀ 1)]
  have hβ1_gt : Y < β 1 1 := by
    rw [hβ1]; dsimp only [intVec2, vD, Pi.add_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast]
    linarith [neg_abs_le (y₀ 1)]
  obtain ⟨t, s, hts⟩ := Dynamics.exists_eq_of_planar_rect_crossing hα_cont hβ_cont
    hα0_lt hα1_gt hα_Y hβ0_lt hβ1_gt hβ_X
  exact Set.disjoint_left.mp hdisj_VW (hCV (hC₀_sub (hα_C₀ t))) (hts ▸ hDW (hD₀_sub (hβ_D₀ s)))

/-- **Total topological transitivity of conservative torus endomorphisms**: under the hypotheses of
`UnitAddTorus.isTopologicallyTransitive_of_hasNoUnitCircleEigenvalues`, every positive iterate
`g^[n]` (`1 ≤ n`) is topologically transitive. -/
theorem isTopologicallyTransitive_iterate_of_hasNoUnitCircleEigenvalues
    {E : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 2 ≤ E.det.natAbs)
    (hspec : E.HasNoUnitCircleEigenvalues)
    {g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hmp : MeasurePreserving g volume volume)
    {F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ)}
    (hlift : ∀ x : Fin 2 → ℝ,
      (fun i ↦ ((F x i : ℝ) : UnitAddCircle)) = g (fun i ↦ ((x i : ℝ) : UnitAddCircle)))
    (hequiv : ∀ (x : Fin 2 → ℝ) (v : Fin 2 → ℤ),
      F (x + fun i ↦ (v i : ℝ)) =
        F x + E.map (Int.cast : ℤ → ℝ) *ᵥ (fun i ↦ (v i : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.IsTopologicallyTransitive (g^[n]) := by
  have hdet_pow : 2 ≤ (E ^ n).det.natAbs := by
    rw [Matrix.det_pow, Int.natAbs_pow]
    exact le_trans (by simpa using hdet) (Nat.pow_le_pow_right (by omega) hn)
  have hspec_pow := (Matrix.hasNoUnitCircleEigenvalues_pow_iff E hn).mpr hspec
  obtain ⟨hlift_n, hequiv_n⟩ := iterate_lift_props hlift hequiv n
  exact isTopologicallyTransitive_of_hasNoUnitCircleEigenvalues hdet_pow hspec_pow
    (hmp.iterate n) hlift_n hequiv_n

end AnderssonTheorem

end UnitAddTorus

/-! ### 4. Sharpness and non-vacuity witnesses -/

namespace Matrix

/-- **Positive spectral witness for `Matrix.HasNoUnitCircleEigenvalues`**: Arnold's cat matrix
`TauCeti.catMap` (`Matrix.of ![![2, 1], ![1, 1]]`) has no eigenvalues on the complex unit
circle. -/
theorem witness_catMapMat_hasNoUnitCircleEigenvalues :
    HasNoUnitCircleEigenvalues TauCeti.catMap := by
  intro μ hroot hnorm
  rw [Matrix.charpoly_fin_two] at hroot
  have htr : (TauCeti.catMap.map (Int.cast : ℤ → ℂ)).trace = 3 := by
    rw [Matrix.trace_fin_two, TauCeti.catMap_def]; norm_num
  have hdet : (TauCeti.catMap.map (Int.cast : ℤ → ℂ)).det = 1 := by
    rw [Matrix.det_fin_two, TauCeti.catMap_def]; norm_num
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, htr, hdet] at hroot
  have hμ0 : μ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hsum : μ + μ⁻¹ = (3 : ℂ) := by
    have heq : μ ^ 2 + 1 = 3 * μ := by linear_combination hroot
    calc μ + μ⁻¹ = (μ ^ 2 + 1) * μ⁻¹ := by field_simp [hμ0]
      _ = (3 * μ) * μ⁻¹ := by rw [heq]
      _ = 3 := by field_simp [hμ0]
  have hnorm_inv : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hnorm, inv_one]
  have htri : (3 : ℝ) ≤ 2 := calc
    (3 : ℝ) = ‖(3 : ℂ)‖ := by norm_num
    _ = ‖μ + μ⁻¹‖ := by rw [hsum]
    _ ≤ ‖μ‖ + ‖μ⁻¹‖ := norm_add_le _ _
    _ = 2 := by rw [hnorm, hnorm_inv]; norm_num
  norm_num at htri

/-- **Unit-circle eigenvalue obstruction witness**: `diag(1, 2)` fails
`Matrix.HasNoUnitCircleEigenvalues` and its induced linear toral endomorphism fails
`Dynamics.IsTopologicallyTransitive` (whereas Arnold's cat map `catMap` satisfies both). -/
theorem witness_diagOneTwo_not_hasNoUnitCircleEigenvalues :
    let E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 2]]
    ¬ HasNoUnitCircleEigenvalues E ∧
      ¬ Dynamics.IsTopologicallyTransitive (UnitAddTorus.matrixEndomorphism E) := by
  intro E
  have hspec : ¬ HasNoUnitCircleEigenvalues E := fun h ↦
    h 1 (by rw [Matrix.charpoly_fin_two]; simp [E, Matrix.trace_fin_two, Matrix.det_fin_two])
      (by simp)
  have hfix (x : UnitAddTorus (Fin 2)) : UnitAddTorus.matrixEndomorphism E x 0 = x 0 := by
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
    rw [UnitAddTorus.matrixEndomorphism_coe]
    simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfix_iter (n : ℕ) (x : UnitAddTorus (Fin 2)) :
      ((UnitAddTorus.matrixEndomorphism E)^[n] x) 0 = x 0 := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hfix, ih]
  refine ⟨hspec, fun htrans ↦ ?_⟩
  let U : Set (UnitAddTorus (Fin 2)) :=
    (fun x : UnitAddTorus (Fin 2) ↦ x 0) ⁻¹' Metric.ball (0 : UnitAddCircle) (1 / 8)
  let V : Set (UnitAddTorus (Fin 2)) :=
    (fun x : UnitAddTorus (Fin 2) ↦ x 0) ⁻¹' Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8)
  obtain ⟨n, _, ⟨x, hxU, rfl⟩, hxV⟩ := htrans U V
    (Metric.isOpen_ball.preimage (continuous_apply 0)) ⟨0, Metric.mem_ball_self (by norm_num)⟩
    (Metric.isOpen_ball.preimage (continuous_apply 0))
    ⟨fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle), Metric.mem_ball_self (by norm_num)⟩
  have hx0 : x 0 ∈ Metric.ball (0 : UnitAddCircle) (1 / 8) := hxU
  have hx1 : x 0 ∈ Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8) := by
    rw [← hfix_iter n x]; exact hxV
  have hdist_lt : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) < 1 / 4 :=
    calc dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle)
        ≤ dist (0 : UnitAddCircle) (x 0) + dist (x 0) ((1 / 2 : ℝ) : UnitAddCircle) :=
          dist_triangle _ _ _
      _ < 1 / 8 + 1 / 8 := add_lt_add (by simpa [dist_comm] using hx0) hx1
      _ = 1 / 4 := by norm_num
  have hdist_eq : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    rw [dist_zero_left, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num)]
    norm_num
  linarith

end Matrix

namespace UnitAddTorus

/-- **Spectral hypothesis sharpness witness for Andersson's theorem**: `E = Matrix.of ![![1, 0],
![0, 2]]` satisfies `2 ≤ E.det.natAbs`, `matrixEndomorphism E` preserves Haar `volume`, and
`(x₀, x₁) ↦ (x₀, 2 x₁)` is an `E`-equivariant planar homeomorphism lift, yet `E` fails
`Matrix.HasNoUnitCircleEigenvalues` and `matrixEndomorphism E` fails
`Dynamics.IsTopologicallyTransitive`. -/
theorem witness_diagOneTwo_conservative_not_isTopologicallyTransitive :
    let E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 2]]
    2 ≤ E.det.natAbs ∧
      MeasurePreserving (matrixEndomorphism E) volume volume ∧
      (∃ F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ),
        (∀ x : Fin 2 → ℝ,
          (fun i ↦ ((F x i : ℝ) : UnitAddCircle)) =
            matrixEndomorphism E (fun i ↦ ((x i : ℝ) : UnitAddCircle))) ∧
        (∀ (x : Fin 2 → ℝ) (v : Fin 2 → ℤ),
          F (x + fun i ↦ (v i : ℝ)) =
            F x + E.map (Int.cast : ℤ → ℝ) *ᵥ (fun i ↦ (v i : ℝ)))) ∧
      ¬ E.HasNoUnitCircleEigenvalues ∧
      ¬ Dynamics.IsTopologicallyTransitive (matrixEndomorphism E) := by
  intro E
  have hdet_ne : E.det ≠ 0 := by decide
  have hdet2 : 2 ≤ E.det.natAbs := by decide
  let F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
    Homeomorph.piCongrRight fun i ↦
      if i = 0 then Homeomorph.refl ℝ else Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero
  refine ⟨hdet2, measurePreserving_matrixEndomorphism hdet_ne, ⟨F, fun x ↦ ?_, fun x v ↦ ?_⟩,
    Matrix.witness_diagOneTwo_not_hasNoUnitCircleEigenvalues⟩
  · rw [matrixEndomorphism_coe]
    ext i; fin_cases i <;> simp [F, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [F, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- **Haar-preservation sharpness witness for Andersson's theorem**: for `E = Matrix.of ![![2, 0],
![0, 2]]`, `2 ≤ E.det.natAbs` and `E.HasNoUnitCircleEigenvalues` both hold, yet the dissipative
planar homeomorphism lift `F(x₀, x₁) = (2 x₀, 2 x₁ - (1 / 4) sin(2π x₁))` descends to a continuous
torus endomorphism `g` that fails `MeasurePreserving g volume volume` and fails
`Dynamics.IsTopologicallyTransitive g`. -/
theorem witness_not_measurePreserving_not_isTopologicallyTransitive :
    let E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 2]]
    2 ≤ E.det.natAbs ∧ E.HasNoUnitCircleEigenvalues ∧
      ∃ (g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) (F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ)),
        Continuous g ∧
        (∀ x : Fin 2 → ℝ,
          (fun i ↦ ((F x i : ℝ) : UnitAddCircle)) = g (fun i ↦ ((x i : ℝ) : UnitAddCircle))) ∧
        (∀ (x : Fin 2 → ℝ) (v : Fin 2 → ℤ),
          F (x + fun i ↦ (v i : ℝ)) =
            F x + E.map (Int.cast : ℤ → ℝ) *ᵥ (fun i ↦ (v i : ℝ))) ∧
        ¬ MeasurePreserving g volume volume ∧
        ¬ Dynamics.IsTopologicallyTransitive g := by
  intro E
  have hdet2 : 2 ≤ E.det.natAbs := by decide
  have hspec : E.HasNoUnitCircleEigenvalues := by
    rw [Matrix.hasNoUnitCircleEigenvalues_iff_not_isRoot_one_neg_one hdet2]
    constructor <;>
      (rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two];
       simp [E, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)
  let φ : ℝ → ℝ := fun t ↦ 2 * t - (1 / 4 : ℝ) * Real.sin (2 * Real.pi * t)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (2 - (1 / 4 : ℝ) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact h1.sub ((h2.sin).const_mul (1 / 4 : ℝ))
  have hφ_strict : StrictMono φ := by
    refine strictMono_of_deriv_pos (f := φ) fun t ↦ ?_
    rw [(hφ_deriv t).deriv]
    nlinarith [Real.cos_le_one (2 * Real.pi * t), Real.pi_lt_four, Real.pi_pos]
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hab : y / 2 - 1 ≤ y / 2 + 1 := by linarith
    have ha : φ (y / 2 - 1) ≤ y := by
      dsimp only [φ]; linarith [Real.neg_one_le_sin (2 * Real.pi * (y / 2 - 1))]
    have hb : y ≤ φ (y / 2 + 1) := by
      dsimp only [φ]; linarith [Real.sin_le_one (2 * Real.pi * (y / 2 + 1))]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hφ_cont.continuousOn ⟨ha, hb⟩
    exact ⟨t, ht⟩
  let φHomeo : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective φ hφ_strict hφ_surj).toHomeomorph
  let F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
    Homeomorph.piCongrRight fun i ↦
      if i = 0 then Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero else φHomeo
  have hF0 : ∀ x : Fin 2 → ℝ, F x 0 = 2 * x 0 := fun _ ↦ rfl
  have hF1 : ∀ x : Fin 2 → ℝ, F x 1 = φ (x 1) := fun _ ↦ rfl
  have hφ_shift : ∀ (t : ℝ) (m : ℤ), φ (t + m) = φ t + 2 * (m : ℝ) := fun t m ↦ by
    dsimp only [φ]
    have harg : 2 * Real.pi * (t + (m : ℝ)) = 2 * Real.pi * t + (m : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_int_mul_two_pi]; ring
  have hequiv : ∀ (x : Fin 2 → ℝ) (v : Fin 2 → ℤ),
      F (x + fun i ↦ (v i : ℝ)) =
        F x + E.map (Int.cast : ℤ → ℝ) *ᵥ (fun i ↦ (v i : ℝ)) := fun x v ↦ by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, hF0, Pi.add_apply, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_ofNat, Int.cast_zero]; ring
    · simp only [Fin.mk_one, hF1, Pi.add_apply, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_ofNat, Int.cast_zero, hφ_shift]; ring
  have hper : ∀ m : Fin 2 → ℤ,
      Function.Periodic (fun x : Fin 2 → ℝ ↦ torusProj2 (F x)) (fun i ↦ (m i : ℝ)) := fun m x ↦ by
    change torusProj2 (F (x + intVec2 m)) = torusProj2 (F x)
    rw [hequiv, map_mulVec_intVec2, torusProj2_add_intVec2]
  obtain ⟨g, hg_cont, hg_lift_symm⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    (TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous.comp F.continuous) hper
  have hlift : ∀ x : Fin 2 → ℝ, torusProj2 (F x) = g (torusProj2 x) := fun x ↦ (hg_lift_symm x).symm
  have hnot_trans : ¬ Dynamics.IsTopologicallyTransitive g := by
    intro htrans
    let K : Set UnitAddCircle := (fun r : ℝ ↦ (r : UnitAddCircle)) '' Icc (0 : ℝ) (1 / 4)
    let S : Set (UnitAddTorus (Fin 2)) := (fun z : UnitAddTorus (Fin 2) ↦ z 1) ⁻¹' K
    have hK_closed : IsClosed K :=
      (isCompact_Icc.image QuotientAddGroup.isOpenQuotientMap_mk.continuous).isClosed
    have hS_closed : IsClosed S :=
      hK_closed.preimage (continuous_apply 1 : Continuous fun z : UnitAddTorus (Fin 2) ↦ z 1)
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ_quarter : φ (1 / 4) = 1 / 4 := by
      dsimp only [φ]
      have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two]; norm_num
    have hφ_maps : ∀ t ∈ Icc (0 : ℝ) (1 / 4), φ t ∈ Icc (0 : ℝ) (1 / 4) := fun t ⟨ht0, ht1⟩ ↦
      ⟨hφ0 ▸ hφ_strict.monotone ht0, hφ_quarter ▸ hφ_strict.monotone ht1⟩
    have hg_maps : ∀ z ∈ S, g z ∈ S := by
      rintro z ⟨t, ht, hz1⟩
      obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      have hz_eq : torusProj2 ![u 0, t] = torusProj2 u := by
        ext i; fin_cases i
        · rfl
        · exact hz1
      change g (torusProj2 u) ∈ S
      rw [← hz_eq, ← hlift]
      exact ⟨φ t, hφ_maps t ht, rfl⟩
    have hg_iter_maps : ∀ (n : ℕ) (z : UnitAddTorus (Fin 2)), z ∈ S → g^[n] z ∈ S :=
      fun n z hz ↦ by
        induction n with
        | zero => exact hz
        | succ k ih => rw [Function.iterate_succ_apply']; exact hg_maps _ ih
    let U : Set (UnitAddTorus (Fin 2)) :=
      torusProj2 '' {x : Fin 2 → ℝ | x 1 ∈ Ioo (0 : ℝ) (1 / 4)}
    have hU_open : IsOpen U := TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isOpenMap _
      (isOpen_Ioo.preimage (continuous_apply 1))
    have hU_ne : U.Nonempty := ⟨torusProj2 ![0, 1 / 8], ![0, 1 / 8], by norm_num, rfl⟩
    have hUS : U ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x 1, Ioo_subset_Icc_self hx, rfl⟩
    let W : Set (UnitAddTorus (Fin 2)) := Sᶜ
    have hhalf_not_K : ((1 / 2 : ℝ) : UnitAddCircle) ∉ K := by
      rintro ⟨t, ⟨ht0, ht1⟩, hteq⟩
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hteq)
      simp only [zsmul_eq_mul, mul_one] at hm
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
      have hm_lt : (m : ℝ) < 0 := by linarith
      have h1 : -1 < m := by exact_mod_cast hm_gt
      have h2 : m < 0 := by exact_mod_cast hm_lt
      omega
    have hW_ne : W.Nonempty := ⟨fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle), hhalf_not_K⟩
    obtain ⟨n, _, ⟨z, hzU, rfl⟩, hzW⟩ := htrans U W hU_open hU_ne hS_closed.isOpen_compl hW_ne
    exact hzW (hg_iter_maps n z (hUS hzU))
  exact ⟨hdet2, hspec, g, F, hg_cont, hlift, hequiv,
    fun hmp ↦ hnot_trans (isTopologicallyTransitive_of_hasNoUnitCircleEigenvalues hdet2 hspec hmp
      hlift hequiv),
    hnot_trans⟩

/-- **Non-vacuity witness for Andersson's theorem**: the non-invertible degree-`4` linear
endomorphism `matrixEndomorphism (Matrix.of ![![2, 0], ![0, 2]])` on `UnitAddTorus (Fin 2)`
satisfies all hypotheses of `isTopologicallyTransitive_of_hasNoUnitCircleEigenvalues` and
`isTopologicallyTransitive_iterate_of_hasNoUnitCircleEigenvalues`, so every positive iterate is
topologically transitive. -/
theorem witness_twoId_conservative_isTopologicallyTransitive :
    let E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 2]]
    2 ≤ E.det.natAbs ∧ E.HasNoUnitCircleEigenvalues ∧
      MeasurePreserving (matrixEndomorphism E) volume volume ∧
      Dynamics.IsTopologicallyTransitive (matrixEndomorphism E) ∧
      ∀ n : ℕ, 1 ≤ n → Dynamics.IsTopologicallyTransitive ((matrixEndomorphism E)^[n]) := by
  intro E
  have hdet2 : 2 ≤ E.det.natAbs := by decide
  have hdet_ne : E.det ≠ 0 := by decide
  have hspec : E.HasNoUnitCircleEigenvalues := by
    rw [Matrix.hasNoUnitCircleEigenvalues_iff_not_isRoot_one_neg_one hdet2]
    constructor <;>
      (rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two];
       simp [E, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)
  have hmp : MeasurePreserving (matrixEndomorphism E) volume volume :=
    measurePreserving_matrixEndomorphism hdet_ne
  let F : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
    Homeomorph.piCongrRight fun _ ↦ Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero
  have hlift : ∀ x : Fin 2 → ℝ,
      (fun i ↦ ((F x i : ℝ) : UnitAddCircle)) =
        matrixEndomorphism E (fun i ↦ ((x i : ℝ) : UnitAddCircle)) := fun x ↦ by
    rw [matrixEndomorphism_coe]
    ext i; fin_cases i <;> simp [F, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hequiv : ∀ (x : Fin 2 → ℝ) (v : Fin 2 → ℤ),
      F (x + fun i ↦ (v i : ℝ)) =
        F x + E.map (Int.cast : ℤ → ℝ) *ᵥ (fun i ↦ (v i : ℝ)) := fun x v ↦ by
    ext i; fin_cases i <;> simp [F, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  exact ⟨hdet2, hspec, hmp,
    isTopologicallyTransitive_of_hasNoUnitCircleEigenvalues hdet2 hspec hmp hlift hequiv,
    fun _ hn ↦ isTopologicallyTransitive_iterate_of_hasNoUnitCircleEigenvalues hdet2 hspec hmp
      hlift hequiv hn⟩

end UnitAddTorus
