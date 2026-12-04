module

public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poincaré–Birkhoff Fixed-Point and Winding-Orbit Theorems for Twist Maps

This module establishes the Poincaré–Birkhoff fixed-point and winding-`p` orbit theorems for exact
area-preserving monotone twist maps of the cylinder cover `ℝ × ℝ`, proved under standard Lean
axioms:

- The zero-twist graph `PaperLib.Dynamics.zeroTwistGraph`, its `C¹` smoothness, `2π`-periodicity,
  unique characterization, and confinement to `(a, b)` under opposing boundary twist.
- Exact gradient representation of the periodic potential along the zero-twist graph and vanishing
  of the net vertical flux integral over one period `[0, 2π]`.
- Invariance of exact monotone twist maps under constant shifts in the output angle
  (`PaperLib.Dynamics.IsExactMonotoneTwistMap.sub_fst_const`), and existence of at least two
  geometrically distinct fixed points modulo `2π ℤ`
  (`PaperLib.Dynamics.exists_two_fixedPoints_of_isExactMonotoneTwistMap`) and winding-`p` orbits
  (`PaperLib.Dynamics.exists_two_winding_orbits_of_isExactMonotoneTwistMap`) in `ℝ × (a, b)`.

## Main definitions

- `PaperLib.Dynamics.zeroTwistGraph`: the zero-twist graph `η (x) = twistFiberInv F x x`.

## Main results

- `PaperLib.Dynamics.zeroTwistGraph_apply`: pointwise identity
  `zeroTwistGraph F x = twistFiberInv F x x`.
- `PaperLib.Dynamics.IsExactMonotoneTwistMap.fst_zeroTwistGraph`,
  `PaperLib.Dynamics.IsExactMonotoneTwistMap.fst_eq_self_iff_zeroTwistGraph`,
  `PaperLib.Dynamics.IsExactMonotoneTwistMap.contDiff_zeroTwistGraph`,
  `PaperLib.Dynamics.IsExactMonotoneTwistMap.periodic_zeroTwistGraph`,
  `PaperLib.Dynamics.IsExactMonotoneTwistMap.zeroTwistGraph_mem_Ioo`: characterization, `C¹`
  regularity, `2π`-periodicity, and strip confinement of `zeroTwistGraph`.
- `PaperLib.Dynamics.IsExactMonotoneTwistMap.hasDerivAt_potential_zeroTwistGraph`,
  `PaperLib.Dynamics.IsExactMonotoneTwistMap.integral_snd_sub_zeroTwistGraph_eq_zero`: gradient law
  along the zero-twist graph and zero net vertical flux over `[0, 2π]`.
- `PaperLib.Dynamics.IsExactMonotoneTwistMap.sub_fst_const`: exact monotone twist invariance under
  constant angular output shifts.
- `PaperLib.Dynamics.exists_two_fixedPoints_of_isExactMonotoneTwistMap`,
  `PaperLib.Dynamics.exists_two_winding_orbits_of_isExactMonotoneTwistMap`: Poincaré–Birkhoff
  fixed-point and winding-`p` orbit theorems.

## References

- H. Poincaré, *Sur un théorème de géométrie*, Rend. Circ. Mat. Palermo **33** (1912), 375–407.
- G. D. Birkhoff, *Proof of Poincaré's geometric theorem*, Trans. Amer. Math. Soc. **14** (1913),
  14–22.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications **54**, Cambridge University Press, 1995,
  Section 9.3.

## Tags

Poincaré–Birkhoff theorem, twist map, generating function, periodic orbit, fixed point
-/

public section

namespace PaperLib.Dynamics

open Filter Set
open _root_.Dynamics

/-! ### Zero-twist graph and exact gradient law -/

/-- The **zero-twist graph** `η (x) = twistFiberInv F x x`, whose vertical fiber image has zero
angular displacement `(F (x, η x)).1 = x`. -/
noncomputable def zeroTwistGraph (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ) : ℝ :=
  twistFiberInv F x x

/-- Pointwise evaluation of `PaperLib.Dynamics.zeroTwistGraph`. -/
lemma zeroTwistGraph_apply (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ) :
    zeroTwistGraph F x = twistFiberInv F x x := by
  rfl

section ExactMonotoneTwist

variable {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}

/-- Exact zero angular displacement `(F (x, zeroTwistGraph F x)).1 = x`. -/
theorem IsExactMonotoneTwistMap.fst_zeroTwistGraph
    (h : IsExactMonotoneTwistMap F S β₀) (x : ℝ) :
    (F (x, zeroTwistGraph F x)).1 = x :=
  h.fst_twistFiberInv x x

/-- Unique characterization `(F (x, η)).1 = x ↔ η = zeroTwistGraph F x`. -/
theorem IsExactMonotoneTwistMap.fst_eq_self_iff_zeroTwistGraph
    (h : IsExactMonotoneTwistMap F S β₀) {x η : ℝ} :
    (F (x, η)).1 = x ↔ η = zeroTwistGraph F x :=
  h.fst_eq_iff_eq_twistFiberInv

/-- `C¹` smoothness of `zeroTwistGraph F`. -/
theorem IsExactMonotoneTwistMap.contDiff_zeroTwistGraph
    (h : IsExactMonotoneTwistMap F S β₀) :
    ContDiff ℝ 1 (zeroTwistGraph F) :=
  h.contDiff_uncurry_twistFiberInv.comp (contDiff_id.prodMk contDiff_id)

/-- `2π`-periodicity of `zeroTwistGraph F`. -/
theorem IsExactMonotoneTwistMap.periodic_zeroTwistGraph
    (h : IsExactMonotoneTwistMap F S β₀) :
    Function.Periodic (zeroTwistGraph F) (2 * Real.pi) := fun x ↦
  h.twistFiberInv_add_two_pi x x

/-- Under opposing boundary twist `(F (x, a)).1 < x < (F (x, b)).1`, `zeroTwistGraph F x` lies in
`Set.Ioo a b`. -/
theorem IsExactMonotoneTwistMap.zeroTwistGraph_mem_Ioo {a b : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀)
    (hbd : ∀ x : ℝ, (F (x, a)).1 < x ∧ x < (F (x, b)).1) (x : ℝ) :
    zeroTwistGraph F x ∈ Set.Ioo a b := by
  have hfst := IsExactMonotoneTwistMap.fst_zeroTwistGraph h x
  have ha : (F (x, a)).1 < (F (x, zeroTwistGraph F x)).1 := (hbd x).1.trans_eq hfst.symm
  have hb : (F (x, zeroTwistGraph F x)).1 < (F (x, b)).1 := hfst.trans_lt (hbd x).2
  exact ⟨(h.strictMono_fst x).lt_iff_lt.mp ha, (h.strictMono_fst x).lt_iff_lt.mp hb⟩

/-- **Exact gradient representation along the zero-twist graph.** The periodic potential
`x ↦ S (x, zeroTwistGraph F x)` has derivative `(F (x, zeroTwistGraph F x)).2 - zeroTwistGraph F x`
at every `x : ℝ`. -/
theorem IsExactMonotoneTwistMap.hasDerivAt_potential_zeroTwistGraph
    (h : IsExactMonotoneTwistMap F S β₀) (x : ℝ) :
    HasDerivAt (fun x' ↦ S (x', zeroTwistGraph F x'))
      ((F (x, zeroTwistGraph F x)).2 - zeroTwistGraph F x) x := by
  have hη_diff : DifferentiableAt ℝ (zeroTwistGraph F) x :=
    ((IsExactMonotoneTwistMap.contDiff_zeroTwistGraph h).differentiable one_ne_zero) x
  set η' : ℝ := deriv (zeroTwistGraph F) x
  have hcurve : HasDerivAt (fun x' : ℝ ↦ (x', zeroTwistGraph F x')) (1, η') x :=
    (hasDerivAt_id x).prodMk hη_diff.hasDerivAt
  have hS_diff : DifferentiableAt ℝ S (x, zeroTwistGraph F x) :=
    (h.contDiff_potential.differentiable one_ne_zero) (x, zeroTwistGraph F x)
  have hS_comp : HasDerivAt (fun x' ↦ S (x', zeroTwistGraph F x'))
      (fderiv ℝ S (x, zeroTwistGraph F x) (1, η')) x :=
    hS_diff.hasFDerivAt.comp_hasDerivAt x hcurve
  have hX_diff : DifferentiableAt ℝ (Prod.fst ∘ F) (x, zeroTwistGraph F x) :=
    ((contDiff_fst.comp h.contDiff_map).differentiable one_ne_zero) (x, zeroTwistGraph F x)
  have hX_comp := hX_diff.hasFDerivAt.comp_hasDerivAt x hcurve
  have hX_id : HasDerivAt ((Prod.fst ∘ F) ∘ fun x' : ℝ ↦ (x', zeroTwistGraph F x')) 1 x :=
    (hasDerivAt_id x).congr_of_eventuallyEq
      (Eventually.of_forall fun x' ↦ IsExactMonotoneTwistMap.fst_zeroTwistGraph h x')
  have hX_one : fderiv ℝ (Prod.fst ∘ F) (x, zeroTwistGraph F x) (1, η') = 1 :=
    hX_comp.unique hX_id
  refine hS_comp.congr_deriv ?_
  rw [h.fderiv_potential_apply (x, zeroTwistGraph F x) (1, η'), hX_one]
  ring

/-- **Zero net vertical displacement over one period.** Along `zeroTwistGraph F`,
`∫₀^{2π} ((F (x, zeroTwistGraph F x)).2 - zeroTwistGraph F x) dx = 0`. -/
theorem IsExactMonotoneTwistMap.integral_snd_sub_zeroTwistGraph_eq_zero
    (h : IsExactMonotoneTwistMap F S β₀) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ((F (x, zeroTwistGraph F x)).2 - zeroTwistGraph F x) = 0 := by
  set ψ : ℝ → ℝ := fun x ↦ (F (x, zeroTwistGraph F x)).2 - zeroTwistGraph F x
  have hη_cont : Continuous (zeroTwistGraph F) :=
    (IsExactMonotoneTwistMap.contDiff_zeroTwistGraph h).continuous
  have hψ_cont : Continuous ψ :=
    ((contDiff_snd.comp h.contDiff_map).continuous.comp
      (continuous_id.prodMk hη_cont)).sub hη_cont
  have hint : ∫ x in (0 : ℝ)..(2 * Real.pi), ψ x =
      S (2 * Real.pi, zeroTwistGraph F (2 * Real.pi)) - S (0, zeroTwistGraph F 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ IsExactMonotoneTwistMap.hasDerivAt_potential_zeroTwistGraph h x)
      (hψ_cont.intervalIntegrable 0 (2 * Real.pi))
  have hper : S (2 * Real.pi, zeroTwistGraph F (2 * Real.pi)) = S (0, zeroTwistGraph F 0) := by
    have h2pi : (2 * Real.pi : ℝ) = 0 + 2 * Real.pi := (zero_add _).symm
    rw [h2pi, IsExactMonotoneTwistMap.periodic_zeroTwistGraph h 0,
      h.potential_add_two_pi 0 (zeroTwistGraph F 0)]
  rw [hint, hper, sub_self]

/-! ### Poincaré–Birkhoff fixed-point and winding-`p` orbit theorems -/

/-- Shifting the angular output of an exact monotone twist map `F` by a real constant `c` yields
an exact monotone twist map with the same potential `S` and twist constant `β₀`. -/
theorem IsExactMonotoneTwistMap.sub_fst_const
    (h : IsExactMonotoneTwistMap F S β₀) (c : ℝ) :
    IsExactMonotoneTwistMap (fun z ↦ ((F z).1 - c, (F z).2)) S β₀ := by
  refine ⟨h.pos, ?_, h.contDiff_potential, ?_, ?_, ?_⟩
  · exact ((contDiff_fst.comp h.contDiff_map).sub contDiff_const).prodMk
      (contDiff_snd.comp h.contDiff_map)
  · intro x y
    refine ⟨?_, h.snd_add_two_pi x y, h.potential_add_two_pi x y⟩
    dsimp only
    rw [h.fst_add_two_pi x y]
    ring
  · intro z dz
    have hX_diff : DifferentiableAt ℝ (Prod.fst ∘ F) z :=
      ((contDiff_fst.comp h.contDiff_map).differentiable one_ne_zero) z
    have hfd : fderiv ℝ (Prod.fst ∘ fun w ↦ ((F w).1 - c, (F w).2)) z =
        fderiv ℝ (Prod.fst ∘ F) z :=
      (hX_diff.hasFDerivAt.sub_const c).fderiv
    rw [hfd]
    exact h.fderiv_potential_apply z dz
  · intro x y
    have hd : deriv (fun y' ↦ (F (x, y')).1 - c) y = deriv (fun y' ↦ (F (x, y')).1) y :=
      deriv_sub_const (𝕜 := ℝ) (f := fun y' ↦ (F (x, y')).1) c
    rw [hd]
    exact h.twist_le x y

/-- **Poincaré–Birkhoff Fixed-Point Theorem.** Let `F` be an exact monotone twist map on `ℝ × ℝ`
such that `(F (x, a)).1 < x < (F (x, b)).1` for all `x : ℝ`. Then `F` possesses at least two
fixed points `z₁, z₂` with vertical coordinates in `(a, b)` that are geometrically distinct on
`ℝ / 2π ℤ` (`∀ m : ℤ, z₁.1 - z₂.1 ≠ 2 * Real.pi * m`). -/
theorem exists_two_fixedPoints_of_isExactMonotoneTwistMap {a b : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀)
    (hbd : ∀ x : ℝ, (F (x, a)).1 < x ∧ x < (F (x, b)).1) :
    ∃ z₁ z₂ : ℝ × ℝ,
      z₁.2 ∈ Set.Ioo a b ∧ z₂.2 ∈ Set.Ioo a b ∧
        F z₁ = z₁ ∧ F z₂ = z₂ ∧
        ∀ m : ℤ, z₁.1 - z₂.1 ≠ 2 * Real.pi * m := by
  set W : ℝ → ℝ := fun x ↦ S (x, zeroTwistGraph F x)
  set ψ : ℝ → ℝ := fun x ↦ (F (x, zeroTwistGraph F x)).2 - zeroTwistGraph F x
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hη_per := IsExactMonotoneTwistMap.periodic_zeroTwistGraph h
  have hη_cont : Continuous (zeroTwistGraph F) :=
    (IsExactMonotoneTwistMap.contDiff_zeroTwistGraph h).continuous
  have hW_per : Function.Periodic W (2 * Real.pi) := fun x ↦ by
    simp only [W, hη_per x, h.potential_add_two_pi]
  have hW_cont : Continuous W :=
    h.contDiff_potential.continuous.comp (continuous_id.prodMk hη_cont)
  -- Step 1: Extend extrema of the `2π`-periodic function `W` on `[0, 2π]` to all of `ℝ`.
  have hIcc_ne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, h2pi.le⟩
  obtain ⟨x_max, -, hmax_Icc⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hW_cont.continuousOn
  obtain ⟨x_min, -, hmin_Icc⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hW_cont.continuousOn
  have hglob : ∀ x : ℝ, W x_min ≤ W x ∧ W x ≤ W x_max := fun x ↦ by
    obtain ⟨r, hr, hWr⟩ := hW_per.exists_mem_Ico₀ h2pi x
    have hr_Icc : r ∈ Icc 0 (2 * Real.pi) := Ico_subset_Icc_self hr
    rw [hWr]
    exact ⟨hmin_Icc hr_Icc, hmax_Icc hr_Icc⟩
  -- Step 2: Critical points of `W` vanish `ψ` and therefore yield fixed points of `F`.
  have hloc_max : IsLocalMax W x_max := Eventually.of_forall fun x ↦ (hglob x).2
  have hloc_min : IsLocalMin W x_min := Eventually.of_forall fun x ↦ (hglob x).1
  have hψ_max : ψ x_max = 0 :=
    hloc_max.hasDerivAt_eq_zero
      (IsExactMonotoneTwistMap.hasDerivAt_potential_zeroTwistGraph h x_max)
  have hψ_min : ψ x_min = 0 :=
    hloc_min.hasDerivAt_eq_zero
      (IsExactMonotoneTwistMap.hasDerivAt_potential_zeroTwistGraph h x_min)
  have hfp_of_zero : ∀ x : ℝ, ψ x = 0 → F (x, zeroTwistGraph F x) = (x, zeroTwistGraph F x) := by
    intro x h0
    refine Prod.ext (IsExactMonotoneTwistMap.fst_zeroTwistGraph h x) ?_
    dsimp only [ψ] at h0
    linarith
  -- Step 3: Split into constant `W` (`0` and `π`) versus non-constant `W` (`x_max` and `x_min`).
  by_cases hconst : W x_max = W x_min
  · have hW_eq : ∀ x : ℝ, W x = W x_min := fun x ↦
      le_antisymm ((hglob x).2.trans_eq hconst) (hglob x).1
    have hψ_zero : ∀ x : ℝ, ψ x = 0 := fun x ↦
      (IsExactMonotoneTwistMap.hasDerivAt_potential_zeroTwistGraph h x).unique
        ((hasDerivAt_const x (W x_min)).congr_of_eventuallyEq (Eventually.of_forall hW_eq))
    refine ⟨(0, zeroTwistGraph F 0), (Real.pi, zeroTwistGraph F Real.pi),
      IsExactMonotoneTwistMap.zeroTwistGraph_mem_Ioo h hbd 0,
      IsExactMonotoneTwistMap.zeroTwistGraph_mem_Ioo h hbd Real.pi,
      hfp_of_zero 0 (hψ_zero 0), hfp_of_zero Real.pi (hψ_zero Real.pi), ?_⟩
    intro m hm
    dsimp only at hm
    have h2m : (2 : ℝ) * m = -1 := by
      apply mul_right_cancel₀ Real.pi_pos.ne'
      linarith
    have h2m_int : (2 * m : ℤ) = -1 := by exact_mod_cast h2m
    omega
  · refine ⟨(x_max, zeroTwistGraph F x_max), (x_min, zeroTwistGraph F x_min),
      IsExactMonotoneTwistMap.zeroTwistGraph_mem_Ioo h hbd x_max,
      IsExactMonotoneTwistMap.zeroTwistGraph_mem_Ioo h hbd x_min,
      hfp_of_zero x_max hψ_max, hfp_of_zero x_min hψ_min, ?_⟩
    intro m hm
    dsimp only at hm
    have hx_eq : x_max = x_min + m • (2 * Real.pi) := by
      rw [zsmul_eq_mul]
      linarith
    have hW_same : W x_max = W x_min := by
      rw [hx_eq, hW_per.zsmul m x_min]
    exact hconst hW_same

/-- **Poincaré–Birkhoff Winding-`p` Orbit Theorem.** For any integer `p : ℤ`, if an exact monotone
twist map `F` satisfies `(F (x, a)).1 < x + 2π p < (F (x, b)).1` for all `x : ℝ`, then `F` admits
at least two geometrically distinct winding-`p` fixed points `z₁, z₂` in `ℝ × (a, b)`. -/
theorem exists_two_winding_orbits_of_isExactMonotoneTwistMap {a b : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (p : ℤ)
    (hbd : ∀ x : ℝ,
      (F (x, a)).1 < x + 2 * Real.pi * p ∧ x + 2 * Real.pi * p < (F (x, b)).1) :
    ∃ z₁ z₂ : ℝ × ℝ,
      z₁.2 ∈ Set.Ioo a b ∧ z₂.2 ∈ Set.Ioo a b ∧
        (F z₁).1 = z₁.1 + 2 * Real.pi * p ∧ (F z₁).2 = z₁.2 ∧
        (F z₂).1 = z₂.1 + 2 * Real.pi * p ∧ (F z₂).2 = z₂.2 ∧
        ∀ m : ℤ, z₁.1 - z₂.1 ≠ 2 * Real.pi * m := by
  set c : ℝ := 2 * Real.pi * p
  set Fp : ℝ × ℝ → ℝ × ℝ := fun z ↦ ((F z).1 - c, (F z).2)
  have hFp_twist : IsExactMonotoneTwistMap Fp S β₀ :=
    IsExactMonotoneTwistMap.sub_fst_const h c
  have hFp_bd : ∀ x : ℝ, (Fp (x, a)).1 < x ∧ x < (Fp (x, b)).1 := fun x ↦
    ⟨by dsimp [Fp, c]; linarith [(hbd x).1], by dsimp [Fp, c]; linarith [(hbd x).2]⟩
  obtain ⟨z₁, z₂, hz₁, hz₂, hfp₁, hfp₂, hdist⟩ :=
    exists_two_fixedPoints_of_isExactMonotoneTwistMap hFp_twist hFp_bd
  have h₁ := Prod.ext_iff.mp hfp₁
  have h₂ := Prod.ext_iff.mp hfp₂
  refine ⟨z₁, z₂, hz₁, hz₂, ?_, h₁.2, ?_, h₂.2, hdist⟩
  · dsimp only [Fp, c] at h₁
    linarith [h₁.1]
  · dsimp only [Fp, c] at h₂
    linarith [h₂.1]

end ExactMonotoneTwist

section Examples

open _root_.Dynamics

-- Non-vacuity witness on the Chirikov–Taylor standard map (`k = 1`, `a = -2`, `b = 2`).
example (p : ℤ) :
    ∃ z₁ z₂ : ℝ × ℝ,
      z₁.2 ∈ Set.Ioo (2 * Real.pi * p - 2) (2 * Real.pi * p + 2) ∧
      z₂.2 ∈ Set.Ioo (2 * Real.pi * p - 2) (2 * Real.pi * p + 2) ∧
      (chirikovStandardMap 1 z₁).1 = z₁.1 + 2 * Real.pi * p ∧
      (chirikovStandardMap 1 z₁).2 = z₁.2 ∧
      (chirikovStandardMap 1 z₂).1 = z₂.1 + 2 * Real.pi * p ∧
      (chirikovStandardMap 1 z₂).2 = z₂.2 ∧
      ∀ m : ℤ, z₁.1 - z₂.1 ≠ 2 * Real.pi * m := by
  refine exists_two_winding_orbits_of_isExactMonotoneTwistMap
    (isExactMonotoneTwistMap_chirikovStandardMap 1) p fun x ↦ ?_
  simp only [chirikovStandardMap_fst, one_mul]
  exact ⟨by linarith [Real.sin_le_one x], by linarith [Real.neg_one_le_sin x]⟩

-- Sharpness check: opposing boundary twist cannot be omitted (`chirikovStandardMap 1` on `(2, 4)`).
example :
    ¬ ∃ z : ℝ × ℝ, z.2 ∈ Set.Ioo (2 : ℝ) 4 ∧ chirikovStandardMap 1 z = z := by
  rintro ⟨z, hz, hfix⟩
  have hfst := congrArg Prod.fst hfix
  simp only [chirikovStandardMap_fst, one_mul] at hfst
  linarith [hz.1, Real.neg_one_le_sin z.1]

end Examples

end PaperLib.Dynamics

end
