/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The $Z^\kappa$ and $Z^\omega$ Weight Classes for Double-Phase Analysis

This module develops the nonnegative weight classes $Z^\omega(\Omega)$ and $Z^\kappa(\Omega)$
on pseudometric and real normed spaces: one-sided comparability, subadditive and concave modulus
characterizations, $\Delta_2$ inverse-modulus sufficiency, Hölder and Lipschitz-root
characterizations, power scaling, exponent monotonicity on bounded sets or for bounded weights,
Glaeser-type regularity for $C^{1,\alpha}$ weights with strictly positive boundary values, and
sharpness counterexamples.

## Main declarations

* `DoublePhase.IsComparableOn`: one-sided comparability $f \le g \le c f$ ($c > 0$) on a set, with
  reflexivity, transitivity, subset monotonicity, nonnegativity propagation, power preservation,
  and nontrivial witnesses (`DoublePhase.exists_isComparableOn`,
  `DoublePhase.exists_not_isComparableOn`).
* `DoublePhase.IsZModulusOn`, `DoublePhase.subadditive_of_concaveOn_Ici`,
  `DoublePhase.isZModulusOn_iff_exists_isComparableOn_modulus`,
  `DoublePhase.isZModulusOn_iff_exists_isComparableOn_of_concaveOn`,
  `DoublePhase.isZModulusOn_of_delta2_lipschitzOnWith`: general modulus class $Z^\omega(\Omega)$,
  equivalence with comparability to a weight of modulus $\omega$ for monotone subadditive/concave
  $\omega$, and $\Delta_2$ inverse-modulus sufficiency.
* `DoublePhase.IsZClassOn`, `DoublePhase.IsZClassOn.of_holderOnWith`,
  `DoublePhase.IsZClassOn.exists_bound_of_isBounded`,
  `DoublePhase.IsZClassOn.bddAbove_of_isBounded`, `DoublePhase.isZClassOn_norm_rpow`,
  `DoublePhase.exists_isZClassOn`, `DoublePhase.exists_not_isZClassOn`: power-modulus class
  $Z^\kappa(\Omega)$ and basic API.
* `DoublePhase.isZClassOn_iff_exists_isComparableOn_holder_real`,
  `DoublePhase.isZClassOn_iff_exists_isComparableOn_holderOnWith`, `DoublePhase.IsZClassOn.rpow`,
  `DoublePhase.isZClassOn_rpow_iff`,
  `DoublePhase.isZClassOn_iff_exists_isComparableOn_lipschitzOnWith`,
  `DoublePhase.IsZClassOn.mono_exponent_of_bddAbove`,
  `DoublePhase.IsZClassOn.mono_exponent_of_isBounded`, `DoublePhase.isZClassOn_norm_sq_two`,
  `DoublePhase.not_isZClassOn_norm_sq_one`: Hölder, power-scaling, Lipschitz-root, and sharp
  exponent-monotonicity properties.
* `DoublePhase.isZClassOn_of_contDiffOn_holderFDeriv`,
  `DoublePhase.exists_contDiff_isZClassOn_two_not_gt`,
  `DoublePhase.not_isZClassOn_exp_add_div_halfPlane`: Glaeser-type
  $C^{1,\alpha} \subset Z^{1+\alpha}$ regularity, smooth
  $Z^2 \setminus \bigcup_{\varepsilon > 0} Z^{2+\varepsilon}$ sharpness, and the unbounded
  half-plane counterexample.
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace DoublePhase

private lemma exists_unit_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ v : E, ‖v‖ = 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  exact ⟨‖u‖⁻¹ • u, by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne']⟩

/-! ### Comparability of real-valued functions -/

section Comparability

variable {α : Type*} {s t : Set α} {f g h f' g' : α → ℝ}

/-- Two real-valued functions `f` and `g` are comparable on `s` if there exists `c > 0` such that
`f x ≤ g x ≤ c * f x` for all `x ∈ s`. -/
def IsComparableOn (s : Set α) (f g : α → ℝ) : Prop :=
  ∃ c > 0, ∀ x ∈ s, f x ≤ g x ∧ g x ≤ c * f x

theorem isComparableOn_def :
    IsComparableOn s f g ↔ ∃ c > 0, ∀ x ∈ s, f x ≤ g x ∧ g x ≤ c * f x :=
  Iff.rfl

@[simp, grind =]
theorem isComparableOn_iff :
    IsComparableOn s f g ↔ ∃ c > 0, ∀ x ∈ s, f x ≤ g x ∧ g x ≤ c * f x :=
  Iff.rfl

/-- Every real-valued function is comparable to itself on any set. -/
theorem isComparableOn_refl (s : Set α) (f : α → ℝ) : IsComparableOn s f f :=
  ⟨1, one_pos, fun _ _ ↦ ⟨le_rfl, by simp⟩⟩

/-- Comparability on a set is transitive. -/
theorem IsComparableOn.trans (hfg : IsComparableOn s f g) (hgh : IsComparableOn s g h) :
    IsComparableOn s f h := by
  rcases hfg with ⟨c₁, hc₁, h₁⟩
  rcases hgh with ⟨c₂, hc₂, h₂⟩
  refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, fun x hx ↦ ?_⟩
  exact ⟨(h₁ x hx).1.trans (h₂ x hx).1, (h₂ x hx).2.trans (by nlinarith [(h₁ x hx).2])⟩

/-- Comparability is preserved under passing to subsets. -/
theorem IsComparableOn.mono (hfg : IsComparableOn s f g) (hts : t ⊆ s) :
    IsComparableOn t f g := by
  rcases hfg with ⟨c, hc, h⟩
  exact ⟨c, hc, fun x hx ↦ h x (hts hx)⟩

/-- If `f` is comparable to `g` on `s` and `f ≥ 0` on `s`, then `g ≥ 0` on `s`. -/
theorem IsComparableOn.nonneg_right (hfg : IsComparableOn s f g) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∀ x ∈ s, 0 ≤ g x := by
  rcases hfg with ⟨_, _, h⟩
  exact fun x hx ↦ (hf x hx).trans (h x hx).1

/-- If `f` is comparable to `g` on `s` and `g ≥ 0` on `s`, then `f ≥ 0` on `s`. -/
theorem IsComparableOn.nonneg_left (hfg : IsComparableOn s f g) (hg : ∀ x ∈ s, 0 ≤ g x) :
    ∀ x ∈ s, 0 ≤ f x := by
  rcases hfg with ⟨c, hc, h⟩
  exact fun x hx ↦ by nlinarith [hg x hx, (h x hx).2]

/-- Comparability on `s` depends only on values on `s`. -/
theorem IsComparableOn.congr (hfg : IsComparableOn s f g) (hf : EqOn f f' s) (hg : EqOn g g' s) :
    IsComparableOn s f' g' := by
  rcases hfg with ⟨c, hc, h⟩
  exact ⟨c, hc, fun x hx ↦ by rw [← hf hx, ← hg hx]; exact h x hx⟩

/-- Positive powers preserve comparability of nonnegative functions. -/
theorem IsComparableOn.rpow {β : ℝ} (hβ : 0 < β) (hf : ∀ x ∈ s, 0 ≤ f x)
    (hfg : IsComparableOn s f g) :
    IsComparableOn s (fun x ↦ f x ^ β) (fun x ↦ g x ^ β) := by
  rcases hfg with ⟨c, hc, h⟩
  refine ⟨c ^ β, Real.rpow_pos_of_pos hc β, fun x hx ↦ ?_⟩
  refine ⟨Real.rpow_le_rpow (hf x hx) (h x hx).1 hβ.le, ?_⟩
  rw [← Real.mul_rpow hc.le (hf x hx)]
  exact Real.rpow_le_rpow ((hf x hx).trans (h x hx).1) (h x hx).2 hβ.le

/-- Positive non-vacuity witness for `IsComparableOn` on `ℝ`. -/
theorem exists_isComparableOn :
    ∃ f g : ℝ → ℝ, f ≠ g ∧ IsComparableOn (Set.univ : Set ℝ) f g :=
  ⟨fun _ ↦ 1, fun _ ↦ 2, fun h ↦ by simpa using congrFun h 0,
    2, by norm_num, fun _ _ ↦ by norm_num⟩

/-- Negative non-tautology witness for `IsComparableOn` on any nontrivial type. -/
theorem exists_not_isComparableOn (α : Type*) [Nontrivial α] :
    ∃ f g : α → ℝ, ¬ IsComparableOn (Set.univ : Set α) f g := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun ⟨_, _, hc⟩ ↦ ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  linarith [(hc x (mem_univ x)).2]

end Comparability

/-! ### General modulus class `IsZModulusOn` -/

section ZModulus

variable {X : Type*} [PseudoMetricSpace X] {Ω Ω' : Set X} {ω ω₁ ω₂ : ℝ → ℝ} {a b : X → ℝ}

/-- A weight `a : X → ℝ` belongs to the modulus class `Z^ω(Ω)` if `a ≥ 0` on `Ω` and there exists
`C > 0` such that `a x ≤ C * (a y + ω (dist x y))` for all `x, y ∈ Ω`. -/
def IsZModulusOn (Ω : Set X) (ω : ℝ → ℝ) (a : X → ℝ) : Prop :=
  (∀ x ∈ Ω, 0 ≤ a x) ∧ ∃ C > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, a x ≤ C * (a y + ω (dist x y))

@[simp, grind =]
theorem isZModulusOn_iff :
    IsZModulusOn Ω ω a ↔
      (∀ x ∈ Ω, 0 ≤ a x) ∧ ∃ C > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, a x ≤ C * (a y + ω (dist x y)) :=
  Iff.rfl

/-- Every function in `Z^ω(Ω)` is nonnegative on `Ω`. -/
theorem IsZModulusOn.nonneg (ha : IsZModulusOn Ω ω a) : ∀ x ∈ Ω, 0 ≤ a x :=
  ha.1

/-- Membership in `Z^ω` is preserved under passing to subsets. -/
theorem IsZModulusOn.mono_set (ha : IsZModulusOn Ω ω a) (hsub : Ω' ⊆ Ω) :
    IsZModulusOn Ω' ω a := by
  rcases ha with ⟨hnn, C, hC, h⟩
  exact ⟨fun x hx ↦ hnn x (hsub hx), C, hC, fun x hx y hy ↦ h x (hsub hx) y (hsub hy)⟩

/-- Pointwise larger moduli on pairwise distances yield larger `Z^ω` classes. -/
theorem IsZModulusOn.mono_modulus (ha : IsZModulusOn Ω ω₁ a)
    (hω : ∀ x ∈ Ω, ∀ y ∈ Ω, ω₁ (dist x y) ≤ ω₂ (dist x y)) :
    IsZModulusOn Ω ω₂ a := by
  rcases ha with ⟨hnn, C, hC, h⟩
  exact ⟨hnn, C, hC, fun x hx y hy ↦ (h x hx y hy).trans (by gcongr; exact hω x hx y hy)⟩

/-- Membership in `Z^ω(Ω)` transfers from `b` to any comparable function `a` (`b ≤ a ≤ c * b`). -/
theorem IsZModulusOn.of_isComparableOn (hcomp : IsComparableOn Ω b a) (hb : IsZModulusOn Ω ω b) :
    IsZModulusOn Ω ω a := by
  rcases hcomp with ⟨c, hc, hba⟩
  rcases hb with ⟨hnn, C, hC, h⟩
  refine ⟨fun x hx ↦ (hnn x hx).trans (hba x hx).1, c * C, mul_pos hc hC, fun x hx y hy ↦ ?_⟩
  calc
    a x ≤ c * b x := (hba x hx).2
    _ ≤ c * (C * (b y + ω (dist x y))) := mul_le_mul_of_nonneg_left (h x hx y hy) hc.le
    _ = c * C * (b y + ω (dist x y)) := by ring
    _ ≤ c * C * (a y + ω (dist x y)) := by
      gcongr; exact (hba y hy).1

/-- Membership in `Z^ω(Ω)` depends only on values on `Ω`. -/
theorem IsZModulusOn.congr_on (ha : IsZModulusOn Ω ω a) (heq : EqOn a b Ω) :
    IsZModulusOn Ω ω b := by
  rcases ha with ⟨hnn, C, hC, h⟩
  exact ⟨fun x hx ↦ heq hx ▸ hnn x hx, C, hC, fun x hx y hy ↦ heq hx ▸ heq hy ▸ h x hx y hy⟩

/-- Congruence of `IsZModulusOn` under pointwise equality on `Ω`. -/
theorem isZModulusOn_congr_on (heq : EqOn a b Ω) :
    IsZModulusOn Ω ω a ↔ IsZModulusOn Ω ω b :=
  ⟨fun h ↦ h.congr_on heq, fun h ↦ h.congr_on heq.symm⟩

/-- A nonnegative function with modulus of continuity `ω` belongs to `Z^ω(Ω)`. -/
theorem IsZModulusOn.of_modulus_bound (ha : ∀ x ∈ Ω, 0 ≤ a x) (hω_nn : ∀ t ≥ 0, 0 ≤ ω t)
    {L : ℝ} (hmod : ∀ x ∈ Ω, ∀ y ∈ Ω, |a x - a y| ≤ L * ω (dist x y)) :
    IsZModulusOn Ω ω a := by
  refine ⟨ha, max 1 L, lt_of_lt_of_le one_pos (le_max_left 1 L), fun x hx y hy ↦ ?_⟩
  have h1 : a x - a y ≤ L * ω (dist x y) := (le_abs_self _).trans (hmod x hx y hy)
  nlinarith [ha y hy, hω_nn _ (dist_nonneg (x := x) (y := y)), le_max_left 1 L, le_max_right 1 L]

/-- Any concave function on `[0, ∞)` with `ω 0 ≥ 0` is subadditive on `[0, ∞)`. -/
theorem subadditive_of_concaveOn_Ici (hω : ConcaveOn ℝ (Set.Ici 0) ω) (h0 : 0 ≤ ω 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ω (s + t) ≤ ω s + ω t := by
  rcases eq_or_lt_of_le (add_nonneg hs ht) with hst | hst
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    rw [hs0, ht0, add_zero]
    linarith
  · set u : ℝ := s / (s + t)
    set v : ℝ := t / (s + t)
    have hu : 0 ≤ u := div_nonneg hs hst.le
    have hv : 0 ≤ v := div_nonneg ht hst.le
    have huv : u + v = 1 := by dsimp only [u, v]; rw [← add_div, div_self hst.ne']
    have h1 : v * ω 0 + u * ω (s + t) ≤ ω s := by
      simpa [smul_eq_mul, u, div_mul_cancel₀ _ hst.ne'] using
        hω.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hst.le hv hu (by linarith)
    have h2 : u * ω 0 + v * ω (s + t) ≤ ω t := by
      simpa [smul_eq_mul, v, div_mul_cancel₀ _ hst.ne'] using
        hω.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hst.le hu hv huv
    have hsum : (u + v) * ω 0 + (u + v) * ω (s + t) ≤ ω s + ω t := by linarith
    rw [huv, one_mul, one_mul] at hsum
    linarith

/-- Characterization of `Z^ω(Ω)` for monotone subadditive moduli with `ω 0 = 0`:
a nonnegative weight belongs to `Z^ω(Ω)` if and only if it is comparable to a nonnegative weight
having modulus of continuity `ω` on `Ω`. -/
theorem isZModulusOn_iff_exists_isComparableOn_modulus
    (hω0 : ω 0 = 0) (hω_mono : MonotoneOn ω (Set.Ici 0))
    (hω_subadd : ∀ s ≥ 0, ∀ t ≥ 0, ω (s + t) ≤ ω s + ω t)
    (ha : ∀ x ∈ Ω, 0 ≤ a x) :
    IsZModulusOn Ω ω a ↔
      ∃ b : X → ℝ, (∀ x ∈ Ω, 0 ≤ b x) ∧ IsComparableOn Ω b a ∧
        ∃ L > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, |b x - b y| ≤ L * ω (dist x y) := by
  have hω_nn : ∀ t ≥ 0, 0 ≤ ω t := fun t ht ↦ hω0 ▸ hω_mono le_rfl ht ht
  constructor
  · intro hZ
    rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
    · exact ⟨a, fun _ hx ↦ hx.elim, isComparableOn_refl ∅ a, 1, one_pos, fun _ hx ↦ hx.elim⟩
    · rcases hZ with ⟨_, C, hC, hbound⟩
      let S : X → Set ℝ := fun x ↦ (fun y ↦ a y + ω (dist x y)) '' Ω
      let b : X → ℝ := fun x ↦ sInf (S x)
      have hS_ne : ∀ x, (S x).Nonempty := fun x ↦ hΩ_ne.image _
      have hS_bdd : ∀ x, BddBelow (S x) := fun x ↦
        ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact add_nonneg (ha y hy) (hω_nn _ dist_nonneg)⟩
      have hb_nn : ∀ x ∈ Ω, 0 ≤ b x := fun x _ ↦
        le_csInf (hS_ne x) fun _ ⟨y, hy, hr⟩ ↦
          hr ▸ add_nonneg (ha y hy) (hω_nn _ dist_nonneg)
      have hb_le : ∀ x ∈ Ω, b x ≤ a x := fun x hx ↦
        csInf_le (hS_bdd x) ⟨x, hx, by simp [hω0]⟩
      have ha_le : ∀ x ∈ Ω, a x ≤ C * b x := fun x hx ↦ by
        have hle : C⁻¹ * a x ≤ b x := le_csInf (hS_ne x) fun _ ⟨y, hy, hr⟩ ↦
          hr ▸ (inv_mul_le_iff₀ hC).mpr (hbound x hx y hy)
        calc a x = C * (C⁻¹ * a x) := by field_simp [hC.ne']
          _ ≤ C * b x := mul_le_mul_of_nonneg_left hle hC.le
      have hb_diff : ∀ x ∈ Ω, ∀ z ∈ Ω, b x - b z ≤ ω (dist x z) := fun x _ z _ ↦ by
        have hle : b x - ω (dist x z) ≤ b z := le_csInf (hS_ne z) fun _ ⟨y, hy, hr⟩ ↦ by
          have hbx : b x ≤ a y + ω (dist x y) := csInf_le (hS_bdd x) ⟨y, hy, rfl⟩
          have hω_le : ω (dist x y) ≤ ω (dist x z) + ω (dist z y) :=
            (hω_mono dist_nonneg (add_nonneg dist_nonneg dist_nonneg) (dist_triangle x z y)).trans
              (hω_subadd _ dist_nonneg _ dist_nonneg)
          linarith
        linarith
      refine ⟨b, hb_nn, ⟨C, hC, fun x hx ↦ ⟨hb_le x hx, ha_le x hx⟩⟩, 1, one_pos,
        fun x hx z hz ↦ ?_⟩
      rw [one_mul, abs_sub_le_iff]
      exact ⟨hb_diff x hx z hz, by simpa [dist_comm] using hb_diff z hz x hx⟩
  · rintro ⟨b, hb_nn, hcomp, _, _, hmod⟩
    exact (IsZModulusOn.of_modulus_bound hb_nn hω_nn hmod).of_isComparableOn hcomp

/-- Characterization of `Z^ω(Ω)` for monotone concave moduli with `ω 0 = 0`. -/
theorem isZModulusOn_iff_exists_isComparableOn_of_concaveOn
    (hω0 : ω 0 = 0) (hω_mono : MonotoneOn ω (Set.Ici 0)) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (ha : ∀ x ∈ Ω, 0 ≤ a x) :
    IsZModulusOn Ω ω a ↔
      ∃ b : X → ℝ, (∀ x ∈ Ω, 0 ≤ b x) ∧ IsComparableOn Ω b a ∧
        ∃ L > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, |b x - b y| ≤ L * ω (dist x y) :=
  isZModulusOn_iff_exists_isComparableOn_modulus hω0 hω_mono
    (fun _ hs _ ht ↦ subadditive_of_concaveOn_Ici hω_conc (by rw [hω0]) hs ht) ha

private lemma monotoneOn_delta2_mul_le {ω : ℝ → ℝ}
    (hω_mono : MonotoneOn ω (Set.Ici 0)) {c : ℝ} (hc : 0 < c)
    (hω_d2 : ∀ t ≥ 0, ω (2 * t) ≤ c * ω t) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K > 0, ∀ t ≥ 0, ω (M * t) ≤ K * ω t := by
  have hpow : ∀ n : ℕ, ∀ t ≥ 0, ω ((2 : ℝ) ^ n * t) ≤ c ^ n * ω t := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      calc
        ω ((2 : ℝ) ^ (n + 1) * t) = ω (2 * ((2 : ℝ) ^ n * t)) := by ring_nf
        _ ≤ c * ω ((2 : ℝ) ^ n * t) := hω_d2 _ (by positivity)
        _ ≤ c * (c ^ n * ω t) := mul_le_mul_of_nonneg_left (ih t ht) hc.le
        _ = c ^ (n + 1) * ω t := by ring
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hMle : M ≤ (2 : ℝ) ^ n :=
    hn.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  exact ⟨c ^ n, pow_pos hc n, fun t ht ↦
    (hω_mono (mul_nonneg hM ht) (show (0 : ℝ) ≤ (2 : ℝ) ^ n * t by positivity)
      (mul_le_mul_of_nonneg_right hMle ht)).trans (hpow n t ht)⟩

/-- Sufficient condition for `Z^ω(Ω)` under the `Δ₂` condition: if `a = ω ∘ g` on `Ω` where `g ≥ 0`
is comparable to a Lipschitz function `b` on `Ω`, then `a ∈ Z^ω(Ω)`. -/
theorem isZModulusOn_of_delta2_lipschitzOnWith
    (hω0 : ω 0 = 0) (hω_mono : MonotoneOn ω (Set.Ici 0))
    (hω_d2 : ∃ c > 0, ∀ t ≥ 0, ω (2 * t) ≤ c * ω t)
    {g : X → ℝ} {L : NNReal}
    (hLip : LipschitzOnWith L b Ω) (hg : ∀ x ∈ Ω, 0 ≤ g x)
    (hcomp : IsComparableOn Ω b g) (ha : ∀ x ∈ Ω, a x = ω (g x)) :
    IsZModulusOn Ω ω a := by
  have hω_nn : ∀ t ≥ 0, 0 ≤ ω t := fun t ht ↦ hω0 ▸ hω_mono le_rfl ht ht
  rcases hω_d2 with ⟨c, hc, hd2⟩
  rcases hcomp with ⟨c₁, hc₁, hbg⟩
  let M : ℝ := 2 * (c₁ * max 1 (L : ℝ))
  have hM : 0 ≤ M := by positivity
  obtain ⟨K, hK, hKbound⟩ := monotoneOn_delta2_mul_le hω_mono hc hd2 hM
  refine ⟨fun x hx ↦ ha x hx ▸ hω_nn _ (hg x hx), K, hK, fun x hx y hy ↦ ?_⟩
  have hdist : b x - b y ≤ (L : ℝ) * dist x y := by
    have h1 := hLip.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h1
    exact (le_abs_self _).trans h1
  have hgx : g x ≤ M * max (g y) (dist x y) := by
    have hbx : b x ≤ g y + (L : ℝ) * dist x y := by linarith [(hbg y hy).1]
    have hsum : g y + (L : ℝ) * dist x y ≤ max 1 (L : ℝ) * (2 * max (g y) (dist x y)) := by
      have h1 : g y + (L : ℝ) * dist x y ≤ max 1 (L : ℝ) * (g y + dist x y) := by
        nlinarith [hg y hy, dist_nonneg (x := x) (y := y), le_max_left 1 (L : ℝ),
          le_max_right 1 (L : ℝ)]
      have h2 : g y + dist x y ≤ 2 * max (g y) (dist x y) := by
        linarith [le_max_left (g y) (dist x y), le_max_right (g y) (dist x y)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc
      g x ≤ c₁ * b x := (hbg x hx).2
      _ ≤ c₁ * (max 1 (L : ℝ) * (2 * max (g y) (dist x y))) :=
        mul_le_mul_of_nonneg_left (hbx.trans hsum) hc₁.le
      _ = M * max (g y) (dist x y) := by dsimp only [M]; ring
  have hmax_nn : 0 ≤ max (g y) (dist x y) := le_max_of_le_left (hg y hy)
  have hω_max : ω (max (g y) (dist x y)) ≤ ω (g y) + ω (dist x y) := by
    rcases le_total (g y) (dist x y) with hle | hle
    · rw [max_eq_right hle]; linarith [hω_nn (g y) (hg y hy)]
    · rw [max_eq_left hle]; linarith [hω_nn (dist x y) dist_nonneg]
  rw [ha x hx, ha y hy]
  calc
    ω (g x) ≤ ω (M * max (g y) (dist x y)) := hω_mono (hg x hx) (mul_nonneg hM hmax_nn) hgx
    _ ≤ K * ω (max (g y) (dist x y)) := hKbound _ hmax_nn
    _ ≤ K * (ω (g y) + ω (dist x y)) := mul_le_mul_of_nonneg_left hω_max hK.le

end ZModulus

/-! ### The power-modulus class `IsZClassOn` and Remark 1.2 -/

section ZClass

variable {X : Type*} [PseudoMetricSpace X] {Ω Ω' : Set X} {κ κ₁ κ₂ β : ℝ} {a b : X → ℝ}

/-- A weight `a : X → ℝ` belongs to the class `Z^κ(Ω)` if `a ≥ 0` on `Ω` and there exists `C > 0`
such that `a x ≤ C * (a y + dist x y ^ κ)` for all `x, y ∈ Ω`. -/
def IsZClassOn (Ω : Set X) (κ : ℝ) (a : X → ℝ) : Prop :=
  IsZModulusOn Ω (fun t ↦ t ^ κ) a

theorem isZClassOn_def : IsZClassOn Ω κ a ↔ IsZModulusOn Ω (fun t ↦ t ^ κ) a :=
  Iff.rfl

@[simp, grind =]
theorem isZClassOn_iff :
    IsZClassOn Ω κ a ↔
      (∀ x ∈ Ω, 0 ≤ a x) ∧ ∃ C > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, a x ≤ C * (a y + dist x y ^ κ) :=
  isZModulusOn_iff

/-- Every function in `Z^κ(Ω)` is nonnegative on `Ω`. -/
theorem IsZClassOn.nonneg (ha : IsZClassOn Ω κ a) : ∀ x ∈ Ω, 0 ≤ a x :=
  IsZModulusOn.nonneg ha

/-- Membership in `Z^κ` is preserved under passing to subsets. -/
theorem IsZClassOn.mono_set (ha : IsZClassOn Ω κ a) (hsub : Ω' ⊆ Ω) : IsZClassOn Ω' κ a :=
  IsZModulusOn.mono_set ha hsub

/-- Membership in `Z^κ(Ω)` transfers from `b` to any comparable function `a`. -/
theorem IsZClassOn.of_isComparableOn (hcomp : IsComparableOn Ω b a) (hb : IsZClassOn Ω κ b) :
    IsZClassOn Ω κ a :=
  IsZModulusOn.of_isComparableOn hcomp hb

/-- Membership in `Z^κ(Ω)` depends only on values on `Ω`. -/
theorem IsZClassOn.congr_on (ha : IsZClassOn Ω κ a) (heq : EqOn a b Ω) : IsZClassOn Ω κ b :=
  IsZModulusOn.congr_on ha heq

/-- Any nonnegative `κ`-Hölder continuous function on `Ω` belongs to `Z^κ(Ω)`. -/
theorem IsZClassOn.of_holderOnWith {L : NNReal} (hκ : 0 ≤ κ)
    (ha : ∀ x ∈ Ω, 0 ≤ a x) (h : HolderOnWith L κ.toNNReal a Ω) :
    IsZClassOn Ω κ a := by
  refine IsZModulusOn.of_modulus_bound (L := (L : ℝ)) ha (fun t ht ↦ Real.rpow_nonneg ht κ)
    fun x hx y hy ↦ ?_
  have hdist := h.dist_le hx hy
  rwa [Real.dist_eq, Real.coe_toNNReal κ hκ] at hdist

/-- Every function in `Z^κ(Ω)` (with `0 ≤ κ`) is uniformly bounded above on any bounded set `Ω`. -/
theorem IsZClassOn.exists_bound_of_isBounded (hκ : 0 ≤ κ) (hΩ : Bornology.IsBounded Ω)
    (ha : IsZClassOn Ω κ a) :
    ∃ M ≥ 0, ∀ x ∈ Ω, a x ≤ M := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, le_rfl, fun _ hx ↦ hx.elim⟩
  · rcases ha with ⟨hnn, C, hC, h⟩
    rcases Metric.isBounded_iff.mp hΩ with ⟨D, hD⟩
    let D₀ : ℝ := max D 0
    refine ⟨C * (a y₀ + D₀ ^ κ),
      mul_nonneg hC.le (add_nonneg (hnn y₀ hy₀) (Real.rpow_nonneg (le_max_right D 0) κ)),
      fun x hx ↦ (h x hx y₀ hy₀).trans ?_⟩
    dsimp only
    gcongr
    exact (hD hx hy₀).trans (le_max_left D 0)

/-- Every function in `Z^κ(Ω)` (with `0 ≤ κ`) has a bounded-above image on any bounded set `Ω`. -/
theorem IsZClassOn.bddAbove_of_isBounded (hκ : 0 ≤ κ) (hΩ : Bornology.IsBounded Ω)
    (ha : IsZClassOn Ω κ a) :
    BddAbove (a '' Ω) := by
  obtain ⟨M, _, hM⟩ := ha.exists_bound_of_isBounded hκ hΩ
  exact ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩

/-- On any seminormed additive group, `x ↦ ‖x - x₀‖ ^ κ` belongs to `Z^κ(Ω)` for every `κ > 0`. -/
theorem isZClassOn_norm_rpow {E : Type*} [SeminormedAddCommGroup E] {Ω : Set E}
    (x₀ : E) (hκ : 0 < κ) :
    IsZClassOn Ω κ (fun x ↦ ‖x - x₀‖ ^ κ) := by
  refine ⟨fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) κ, (2 : ℝ) ^ κ, by positivity,
    fun x _ y _ ↦ ?_⟩
  have htri : ‖x - x₀‖ ≤ 2 * max ‖y - x₀‖ ‖x - y‖ := by
    have h1 : ‖x - x₀‖ ≤ ‖x - y‖ + ‖y - x₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - x₀)
    linarith [le_max_left ‖y - x₀‖ ‖x - y‖, le_max_right ‖y - x₀‖ ‖x - y‖]
  have hmax_rpow : max ‖y - x₀‖ ‖x - y‖ ^ κ ≤ ‖y - x₀‖ ^ κ + ‖x - y‖ ^ κ := by
    rcases le_total ‖y - x₀‖ ‖x - y‖ with hle | hle
    · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (norm_nonneg (y - x₀)) κ]
    · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (norm_nonneg (x - y)) κ]
  calc
    ‖x - x₀‖ ^ κ ≤ (2 * max ‖y - x₀‖ ‖x - y‖) ^ κ :=
      Real.rpow_le_rpow (norm_nonneg _) htri hκ.le
    _ = (2 : ℝ) ^ κ * max ‖y - x₀‖ ‖x - y‖ ^ κ :=
      Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))
    _ ≤ (2 : ℝ) ^ κ * (‖y - x₀‖ ^ κ + dist x y ^ κ) := by
      rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left hmax_rpow (by positivity)

/-- Positive non-vacuity witness for `IsZClassOn` on `ℝ`. -/
theorem exists_isZClassOn (hκ : 0 < κ) :
    ∃ a : ℝ → ℝ, (∃ x y, a x ≠ a y) ∧ IsZClassOn (Set.univ : Set ℝ) κ a :=
  ⟨fun x ↦ ‖x‖ ^ κ,
    ⟨0, 1, by simp [Real.zero_rpow hκ.ne']⟩,
    by simpa using isZClassOn_norm_rpow (Ω := (Set.univ : Set ℝ)) (0 : ℝ) hκ⟩

/-- Negative non-tautology witness for `IsZClassOn` on any nontrivial real normed space. -/
theorem exists_not_isZClassOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (hκ : 0 < κ) :
    ∃ a : E → ℝ, (∀ x, 0 ≤ a x) ∧ ¬ IsZClassOn (Set.univ : Set E) κ a := by
  refine ⟨fun x ↦ ‖x‖ ^ (κ + 1), fun x ↦ Real.rpow_nonneg (norm_nonneg x) _, fun ⟨_, C, hC, h⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_unit_vec (E := E)
  let t : ℝ := C + 1
  have ht : 0 < t := by linarith
  have hspec := h (t • v) (mem_univ _) 0 (mem_univ _)
  have hnorm : ‖t • v‖ = t := by simp [norm_smul, abs_of_pos ht, hv]
  simp only [hnorm, norm_zero, Real.zero_rpow (by linarith : κ + 1 ≠ 0), dist_zero_right,
    zero_add] at hspec
  rw [Real.rpow_add ht, Real.rpow_one] at hspec
  nlinarith [Real.rpow_pos_of_pos ht κ]

/-- Real-valued Hölder characterization of `Z^κ(Ω)` for `κ ∈ (0, 1]`. -/
theorem isZClassOn_iff_exists_isComparableOn_holder_real (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    IsZClassOn Ω κ a ↔
      ∃ b : X → ℝ, (∀ x ∈ Ω, 0 ≤ b x) ∧ IsComparableOn Ω b a ∧
        ∃ L > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, |b x - b y| ≤ L * dist x y ^ κ := by
  have hω0 : (0 : ℝ) ^ κ = 0 := Real.zero_rpow hκ0.ne'
  have hω_mono : MonotoneOn (fun t : ℝ ↦ t ^ κ) (Set.Ici 0) :=
    fun _ hs _ _ hst ↦ Real.rpow_le_rpow hs hst hκ0.le
  have hω_conc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ κ) := Real.concaveOn_rpow hκ0.le hκ1
  exact ⟨fun ha ↦ (isZModulusOn_iff_exists_isComparableOn_of_concaveOn hω0 hω_mono hω_conc
      ha.nonneg).mp ha,
    fun ⟨b, hb_nn, hcomp, L, hL, hmod⟩ ↦
      (isZModulusOn_iff_exists_isComparableOn_of_concaveOn hω0 hω_mono hω_conc
        (hcomp.nonneg_right hb_nn)).mpr ⟨b, hb_nn, hcomp, L, hL, hmod⟩⟩

/-- Hölder characterization of `Z^κ(Ω)` for `κ ∈ (0, 1]` using Mathlib's `HolderOnWith`. -/
theorem isZClassOn_iff_exists_isComparableOn_holderOnWith (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    IsZClassOn Ω κ a ↔
      ∃ b : X → ℝ, (∀ x ∈ Ω, 0 ≤ b x) ∧ IsComparableOn Ω b a ∧
        ∃ L : NNReal, HolderOnWith L κ.toNNReal b Ω := by
  rw [isZClassOn_iff_exists_isComparableOn_holder_real hκ0 hκ1]
  constructor
  · rintro ⟨b, hb_nn, hcomp, L, hL, hmod⟩
    let L' : ℝ≥0 := ⟨L, hL.le⟩
    refine ⟨b, hb_nn, hcomp, L', fun x hx y hy ↦ ?_⟩
    rw [edist_dist, edist_dist, Real.coe_toNNReal κ hκ0.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hκ0.le,
      show (L' : ℝ≥0∞) = ENNReal.ofReal L from (ENNReal.ofReal_eq_coe_nnreal hL.le).symm,
      ← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.dist_eq]; exact hmod x hx y hy)
  · rintro ⟨b, hb_nn, hcomp, L, hH⟩
    refine ⟨b, hb_nn, hcomp, (L : ℝ) + 1, by positivity, fun x hx y hy ↦ ?_⟩
    have h1 := hH.dist_le hx hy
    rw [Real.dist_eq, Real.coe_toNNReal κ hκ0.le] at h1
    nlinarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) κ]

/-- Raising a `Z^κ(Ω)` weight to a positive power `β` yields a `Z^(β * κ)(Ω)` weight. -/
theorem IsZClassOn.rpow (hβ : 0 < β) (ha : IsZClassOn Ω κ a) :
    IsZClassOn Ω (β * κ) (fun x ↦ a x ^ β) := by
  rcases ha with ⟨hnn, C, hC, h⟩
  refine ⟨fun x hx ↦ Real.rpow_nonneg (hnn x hx) β, (2 * C) ^ β, by positivity,
    fun x hx y hy ↦ ?_⟩
  have h1 : a x ≤ 2 * C * max (a y) (dist x y ^ κ) := by
    nlinarith [h x hx y hy, le_max_left (a y) (dist x y ^ κ), le_max_right (a y) (dist x y ^ κ)]
  have hmax_rpow : max (a y) (dist x y ^ κ) ^ β ≤ a y ^ β + dist x y ^ (β * κ) := by
    rcases le_total (a y) (dist x y ^ κ) with hle | hle
    · rw [max_eq_right hle, ← Real.rpow_mul dist_nonneg, mul_comm κ β]
      linarith [Real.rpow_nonneg (hnn y hy) β]
    · rw [max_eq_left hle]
      linarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (β * κ)]
  calc
    a x ^ β ≤ (2 * C * max (a y) (dist x y ^ κ)) ^ β := Real.rpow_le_rpow (hnn x hx) h1 hβ.le
    _ = (2 * C) ^ β * max (a y) (dist x y ^ κ) ^ β :=
      Real.mul_rpow (by positivity) (le_max_of_le_left (hnn y hy))
    _ ≤ (2 * C) ^ β * (a y ^ β + dist x y ^ (β * κ)) :=
      mul_le_mul_of_nonneg_left hmax_rpow (by positivity)

/-- Power scaling equivalence: for `β > 0` and nonnegative `a`, `a ∈ Z^κ(Ω)` if and only if
`a ^ β ∈ Z^(β * κ)(Ω)`. -/
theorem isZClassOn_rpow_iff (hβ : 0 < β) (ha : ∀ x ∈ Ω, 0 ≤ a x) :
    IsZClassOn Ω κ a ↔ IsZClassOn Ω (β * κ) (fun x ↦ a x ^ β) := by
  refine ⟨IsZClassOn.rpow hβ, fun hpow ↦ ?_⟩
  have hinv := hpow.rpow (inv_pos.mpr hβ)
  rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at hinv
  refine hinv.congr_on fun x hx ↦ ?_
  dsimp only
  rw [← Real.rpow_mul (ha x hx), mul_inv_cancel₀ hβ.ne', Real.rpow_one]

/-- Lipschitz root characterization: for `κ > 0`, `a ∈ Z^κ(Ω)` if and only if `a` is comparable to a
nonnegative weight `b` whose `κ`-th root `b ^ κ⁻¹` is Lipschitz on `Ω`. -/
theorem isZClassOn_iff_exists_isComparableOn_lipschitzOnWith (hκ : 0 < κ) :
    IsZClassOn Ω κ a ↔
      ∃ b : X → ℝ, (∀ x ∈ Ω, 0 ≤ b x) ∧ IsComparableOn Ω b a ∧
        ∃ L : NNReal, LipschitzOnWith L (fun x ↦ b x ^ κ⁻¹) Ω := by
  constructor
  · intro ha
    have ha1 : IsZClassOn Ω 1 (fun x ↦ a x ^ κ⁻¹) := by
      have h := ha.rpow (inv_pos.mpr hκ)
      rwa [inv_mul_cancel₀ hκ.ne'] at h
    obtain ⟨g, hg_nn, hcomp, L, hH⟩ :=
      (isZClassOn_iff_exists_isComparableOn_holderOnWith one_pos le_rfl).mp ha1
    have hLip_g : LipschitzOnWith L g Ω := by simpa using hH
    let b : X → ℝ := fun x ↦ g x ^ κ
    refine ⟨b, fun x hx ↦ Real.rpow_nonneg (hg_nn x hx) κ, ?_, L, fun x hx y hy ↦ ?_⟩
    · refine (hcomp.rpow hκ hg_nn).congr (fun _ _ ↦ rfl) fun x hx ↦ ?_
      dsimp only
      rw [← Real.rpow_mul (ha.nonneg x hx), inv_mul_cancel₀ hκ.ne', Real.rpow_one]
    · dsimp only [b]
      rw [← Real.rpow_mul (hg_nn x hx), mul_inv_cancel₀ hκ.ne', Real.rpow_one,
        ← Real.rpow_mul (hg_nn y hy), mul_inv_cancel₀ hκ.ne', Real.rpow_one]
      exact hLip_g hx hy
  · rintro ⟨b, hb_nn, hcomp, L, hLip⟩
    have hb1 : IsZClassOn Ω 1 (fun x ↦ b x ^ κ⁻¹) :=
      IsZClassOn.of_holderOnWith zero_le_one (fun x hx ↦ Real.rpow_nonneg (hb_nn x hx) _)
        (by simpa using hLip)
    have hbκ : IsZClassOn Ω κ b := by
      have h := hb1.rpow hκ
      rw [mul_one] at h
      refine h.congr_on fun x hx ↦ ?_
      dsimp only
      rw [← Real.rpow_mul (hb_nn x hx), inv_mul_cancel₀ hκ.ne', Real.rpow_one]
    exact hbκ.of_isComparableOn hcomp

/-- Exponent monotonicity for bounded weights: if `0 < κ₁ ≤ κ₂` and `a` is bounded above on `Ω`,
then `Z^{κ₂}(Ω) ⊆ Z^{κ₁}(Ω)`. -/
theorem IsZClassOn.mono_exponent_of_bddAbove (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    (hbdd : BddAbove (a '' Ω)) (ha : IsZClassOn Ω κ₂ a) :
    IsZClassOn Ω κ₁ a := by
  rcases ha with ⟨hnn, C, hC, h⟩
  rcases hbdd with ⟨M, hM⟩
  let M₀ : ℝ := max M 0
  refine ⟨hnn, max C M₀, lt_of_lt_of_le hC (le_max_left C M₀), fun x hx y hy ↦ ?_⟩
  by_cases hd : dist x y ≤ 1
  · have hpow : dist x y ^ κ₂ ≤ dist x y ^ κ₁ :=
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd hκ₁.le hκ
    have hsum : 0 ≤ a y + dist x y ^ κ₁ := add_nonneg (hnn y hy) (Real.rpow_nonneg dist_nonneg κ₁)
    calc
      a x ≤ C * (a y + dist x y ^ κ₂) := h x hx y hy
      _ ≤ C * (a y + dist x y ^ κ₁) := by gcongr
      _ ≤ max C M₀ * (a y + dist x y ^ κ₁) :=
        mul_le_mul_of_nonneg_right (le_max_left C M₀) hsum
  · push Not at hd
    have h1 : (1 : ℝ) ≤ dist x y ^ κ₁ := Real.one_le_rpow hd.le hκ₁.le
    have hax : a x ≤ M₀ := (hM ⟨x, hx, rfl⟩).trans (le_max_left M 0)
    have h2 : 1 ≤ a y + dist x y ^ κ₁ := by linarith [hnn y hy]
    calc
      a x ≤ M₀ * 1 := by linarith
      _ ≤ M₀ * (a y + dist x y ^ κ₁) := mul_le_mul_of_nonneg_left h2 (le_max_right M 0)
      _ ≤ max C M₀ * (a y + dist x y ^ κ₁) :=
        mul_le_mul_of_nonneg_right (le_max_right C M₀) (by linarith)

/-- Exponent monotonicity on bounded sets: if `0 < κ₁ ≤ κ₂` and `Ω` is bounded, then
`Z^{κ₂}(Ω) ⊆ Z^{κ₁}(Ω)`. -/
theorem IsZClassOn.mono_exponent_of_isBounded (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    (hΩ : Bornology.IsBounded Ω) (ha : IsZClassOn Ω κ₂ a) :
    IsZClassOn Ω κ₁ a :=
  ha.mono_exponent_of_bddAbove hκ₁ hκ (ha.bddAbove_of_isBounded (hκ₁.le.trans hκ) hΩ)

/-- On any seminormed additive group, `x ↦ ‖x‖ ^ 2` belongs to `Z^2(univ)`. -/
theorem isZClassOn_norm_sq_two {E : Type*} [SeminormedAddCommGroup E] :
    IsZClassOn (Set.univ : Set E) 2 (fun x ↦ ‖x‖ ^ 2) := by
  simpa [Real.rpow_two] using
    isZClassOn_norm_rpow (Ω := (Set.univ : Set E)) (0 : E) (by norm_num : (0 : ℝ) < 2)

/-- Counterexample showing exponent monotonicity fails for unbounded weights on unbounded sets:
on any nontrivial real normed space, `x ↦ ‖x‖ ^ 2` belongs to `Z^2(univ)` but not to `Z^1(univ)`. -/
theorem not_isZClassOn_norm_sq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ¬ IsZClassOn (Set.univ : Set E) 1 (fun x ↦ ‖x‖ ^ 2) := by
  rintro ⟨_, C, hC, h⟩
  obtain ⟨v, hv⟩ := exists_unit_vec (E := E)
  let t : ℝ := C + 1
  have ht : 0 < t := by linarith
  have hspec := h (t • v) (mem_univ _) 0 (mem_univ _)
  have hnorm : ‖t • v‖ = t := by simp [norm_smul, abs_of_pos ht, hv]
  simp only [hnorm, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    dist_zero_right, Real.rpow_one, zero_add] at hspec
  nlinarith

end ZClass

/-! ### Glaeser-type regularity (Proposition 1.3) and sharpness counterexamples -/

section Glaeser

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma directional_taylor_upper_bound
    {Ω : Set E} {x₀ : E} {R α L₀ : ℝ} {a : E → ℝ}
    (hball : Metric.ball x₀ R ⊆ Ω) (hα0 : 0 < α) (hL₀ : 0 < L₀)
    (ha_nonneg : ∀ x ∈ Ω, 0 ≤ a x) (ha_diff : ∀ x ∈ Ω, DifferentiableAt ℝ a x)
    (ha_fderiv : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L₀ * ‖x - y‖ ^ α)
    {z v : E} {h : ℝ} (hz : z ∈ Metric.ball x₀ R) (hv : ‖v‖ = 1)
    (hzh : z + h • v ∈ Metric.ball x₀ R) :
    0 ≤ a z + h * fderiv ℝ a z v + L₀ * |h| ^ (1 + α) := by
  have hseg : ∀ t ∈ uIcc (0 : ℝ) h, z + t • v ∈ Metric.ball x₀ R := by
    intro t ht
    rcases eq_or_ne h 0 with rfl | hh
    · simpa [show t = 0 by simpa using ht] using hz
    · have ht' : t / h ∈ Icc (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · rw [uIcc_of_ge hneg.le] at ht
          exact ⟨div_nonneg_of_nonpos ht.2 hneg.le, (div_le_one_of_neg hneg).mpr ht.1⟩
        · rw [uIcc_of_le hpos.le] at ht
          exact ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩
      have hconv := (convex_ball x₀ R) hz hzh (sub_nonneg.mpr ht'.2) ht'.1 (by ring)
      have heq : (1 - t / h) • z + (t / h) • (z + h • v) = z + t • v := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ hh, ← add_assoc, ← add_smul]; simp
      rwa [heq] at hconv
  let g : ℝ → ℝ := fun t ↦ a (z + t • v)
  have hg_deriv : ∀ t ∈ uIcc (0 : ℝ) h, HasDerivAt g (fderiv ℝ a (z + t • v) v) t := fun t ht ↦
    (ha_diff _ (hball (hseg t ht))).hasFDerivAt.comp_hasDerivAt t
      (by simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add z)
  have hg_mvt : ∃ ς ∈ uIcc (0 : ℝ) h, a (z + h • v) - a z = h * fderiv ℝ a (z + ς • v) v := by
    rcases lt_trichotomy h 0 with hneg | rfl | hpos
    · obtain ⟨ς, hς, hslope⟩ := exists_hasDerivAt_eq_slope g _ hneg
        (fun t ht ↦ (hg_deriv t (by rwa [uIcc_of_ge hneg.le])).continuousAt.continuousWithinAt)
        (fun t ht ↦ hg_deriv t (by rw [uIcc_of_ge hneg.le]; exact Ioo_subset_Icc_self ht))
      refine ⟨ς, by rw [uIcc_of_ge hneg.le]; exact Ioo_subset_Icc_self hς, ?_⟩
      dsimp only [g] at hslope
      simp only [zero_smul, add_zero, zero_sub] at hslope
      have hmul := congrArg (fun r ↦ (-h) * r) hslope
      field_simp [hneg.ne] at hmul
      linarith
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨ς, hς, hslope⟩ := exists_hasDerivAt_eq_slope g _ hpos
        (fun t ht ↦ (hg_deriv t (by rwa [uIcc_of_le hpos.le])).continuousAt.continuousWithinAt)
        (fun t ht ↦ hg_deriv t (by rw [uIcc_of_le hpos.le]; exact Ioo_subset_Icc_self ht))
      refine ⟨ς, by rw [uIcc_of_le hpos.le]; exact Ioo_subset_Icc_self hς, ?_⟩
      dsimp only [g] at hslope
      simp only [zero_smul, add_zero, sub_zero] at hslope
      have hmul := congrArg (fun r ↦ h * r) hslope
      field_simp [hpos.ne'] at hmul
      linarith
  obtain ⟨ς, hς_mem, hmvt⟩ := hg_mvt
  have hς_abs : |ς| ≤ |h| := by
    rcases le_total h 0 with hle | hle
    · rw [uIcc_of_ge hle] at hς_mem
      rw [abs_of_nonpos hle, abs_of_nonpos hς_mem.2]; linarith [hς_mem.1]
    · rw [uIcc_of_le hle] at hς_mem
      rw [abs_of_nonneg hle, abs_of_nonneg hς_mem.1]; exact hς_mem.2
  have hdiff_est : |fderiv ℝ a (z + ς • v) v - fderiv ℝ a z v| ≤ L₀ * |h| ^ α := by
    calc
      |fderiv ℝ a (z + ς • v) v - fderiv ℝ a z v|
          = ‖(fderiv ℝ a (z + ς • v) - fderiv ℝ a z) v‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ a (z + ς • v) - fderiv ℝ a z‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ L₀ * ‖(z + ς • v) - z‖ ^ α * 1 := by
            rw [hv]; exact mul_le_mul_of_nonneg_right
              (ha_fderiv _ (hball (hseg ς hς_mem)) _ (hball hz)) zero_le_one
      _ = L₀ * |ς| ^ α := by simp [add_sub_cancel_left, norm_smul, hv]
      _ ≤ L₀ * |h| ^ α := by gcongr
  have herr : h * (fderiv ℝ a (z + ς • v) v - fderiv ℝ a z v) ≤ L₀ * |h| ^ (1 + α) := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp [Real.zero_rpow (by linarith : (1 : ℝ) + α ≠ 0)]
    · have hhpos : 0 < |h| := abs_pos.mpr hh
      calc
        h * (fderiv ℝ a (z + ς • v) v - fderiv ℝ a z v)
            ≤ |h| * |fderiv ℝ a (z + ς • v) v - fderiv ℝ a z v| :=
              (le_abs_self _).trans (by rw [abs_mul])
        _ ≤ |h| * (L₀ * |h| ^ α) := mul_le_mul_of_nonneg_left hdiff_est hhpos.le
        _ = L₀ * |h| ^ (1 + α) := by rw [Real.rpow_add hhpos, Real.rpow_one]; ring
  linarith [ha_nonneg _ (hball hzh)]

private lemma glaeser_gradient_bound
    {Ω : Set E} {x₀ : E} {R α L₀ : ℝ} {a : E → ℝ}
    (hball : Metric.ball x₀ R ⊆ Ω) (hR : 0 < R) (hα0 : 0 < α) (hL₀ : 0 < L₀)
    (ha_nonneg : ∀ x ∈ Ω, 0 ≤ a x) (ha_diff : ∀ x ∈ Ω, DifferentiableAt ℝ a x)
    (ha_fderiv : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L₀ * ‖x - y‖ ^ α)
    (hfderiv0 : fderiv ℝ a x₀ = 0) :
    ∃ r > 0, r ≤ R ∧ ∃ C_a > 0, ∀ z ∈ Metric.ball x₀ r, ∀ w : E,
      |fderiv ℝ a z w| ≤ C_a * a z ^ (α / (1 + α)) * ‖w‖ := by
  let c : ℝ := (2 * L₀) ^ (-α⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let denom : ℝ := 1 + c * L₀ ^ α⁻¹
  have hdenom : 1 ≤ denom := by linarith [show 0 ≤ c * L₀ ^ α⁻¹ by positivity]
  have hdenom_pos : 0 < denom := by linarith
  let r : ℝ := R / denom
  let C_a : ℝ := (2 / c) ^ (α / (1 + α))
  refine ⟨r, div_pos hR hdenom_pos, div_le_self hR.le hdenom, C_a,
    Real.rpow_pos_of_pos (by positivity) _, fun z hz w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let v : E := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hw_pos.ne']
    suffices hunit : |fderiv ℝ a z v| ≤ C_a * a z ^ (α / (1 + α)) by
      have hvw : w = ‖w‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hw_pos.ne']
      conv_lhs => rw [hvw, map_smul, smul_eq_mul, abs_mul, abs_of_pos hw_pos]
      nlinarith
    set D : ℝ := fderiv ℝ a z v
    have hz_R : z ∈ Metric.ball x₀ R := Metric.ball_subset_ball (div_le_self hR.le hdenom) hz
    rcases eq_or_ne D 0 with hD | hD
    · rw [hD, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (ha_nonneg _ (hball hz_R)) _)
    · have hDpos : 0 < |D| := abs_pos.mpr hD
      let s : ℝ := |D| ^ α⁻¹
      have hs_pos : 0 < s := Real.rpow_pos_of_pos hDpos _
      let hz_step : ℝ := if 0 ≤ D then -(c * s) else c * s
      have h_abs : |hz_step| = c * s := by
        dsimp only [hz_step]; split_ifs <;> simp [abs_of_pos (mul_pos hc hs_pos)]
      have h_mul : hz_step * D = -(c * s * |D|) := by
        dsimp only [hz_step]
        split_ifs with hsign
        · rw [abs_of_nonneg hsign]; ring
        · rw [abs_of_neg (lt_of_not_ge hsign)]; ring
      have hD_le : |D| ≤ L₀ * ‖z - x₀‖ ^ α := by
        calc
          |D| = ‖(fderiv ℝ a z - fderiv ℝ a x₀) v‖ := by simp [D, hfderiv0, Real.norm_eq_abs]
          _ ≤ ‖fderiv ℝ a z - fderiv ℝ a x₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
          _ ≤ L₀ * ‖z - x₀‖ ^ α := by
                rw [hv, mul_one]
                exact ha_fderiv _ (hball hz_R) _ (hball (Metric.mem_ball_self hR))
      have hs_le : s ≤ L₀ ^ α⁻¹ * ‖z - x₀‖ := by
        calc
          s ≤ (L₀ * ‖z - x₀‖ ^ α) ^ α⁻¹ :=
                Real.rpow_le_rpow (abs_nonneg D) hD_le (inv_nonneg.mpr hα0.le)
          _ = L₀ ^ α⁻¹ * ‖z - x₀‖ := by
                rw [Real.mul_rpow hL₀.le (Real.rpow_nonneg (norm_nonneg _) α),
                  ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hα0.ne', Real.rpow_one]
      have hzh_mem : z + hz_step • v ∈ Metric.ball x₀ R := by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        calc
          ‖(z + hz_step • v) - x₀‖ = ‖(z - x₀) + hz_step • v‖ := by congr 1; abel
          _ ≤ ‖z - x₀‖ + ‖hz_step • v‖ := norm_add_le _ _
          _ = ‖z - x₀‖ + c * s := by simp [norm_smul, hv, h_abs]
          _ ≤ ‖z - x₀‖ + c * (L₀ ^ α⁻¹ * ‖z - x₀‖) := by gcongr
          _ = denom * ‖z - x₀‖ := by dsimp only [denom]; ring
          _ < denom * r := mul_lt_mul_of_pos_left hz hdenom_pos
          _ = R := mul_div_cancel₀ R hdenom_pos.ne'
      have htaylor := directional_taylor_upper_bound hball hα0 hL₀ ha_nonneg ha_diff ha_fderiv
        hz_R hv hzh_mem
      have hc_pow : L₀ * c ^ (1 + α) = c / 2 := by
        have h1 : c ^ α = (2 * L₀)⁻¹ := by
          dsimp only [c]
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * L₀),
            neg_mul, inv_mul_cancel₀ hα0.ne', Real.rpow_neg_one]
        rw [Real.rpow_add hc, Real.rpow_one, h1]; field_simp [hL₀.ne']
      have hs_pow : s ^ (1 + α) = |D| ^ (1 + α⁻¹) := by
        dsimp only [s]; rw [← Real.rpow_mul hDpos.le]; congr 1; field_simp [hα0.ne']; ring
      have hs_mul : s * |D| = |D| ^ (1 + α⁻¹) := by
        symm; rw [Real.rpow_add hDpos, Real.rpow_one, mul_comm]
      have hterm : L₀ * |hz_step| ^ (1 + α) = (c / 2) * |D| ^ (1 + α⁻¹) := by
        rw [h_abs, Real.mul_rpow hc.le hs_pos.le, ← mul_assoc, hc_pow, hs_pow]
      have hpow_le : |D| ^ (1 + α⁻¹) ≤ (2 / c) * a z := by
        have hmul2 : hz_step * D = -(c * |D| ^ (1 + α⁻¹)) := by rw [h_mul, mul_assoc, hs_mul]
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      have hexp_inv : (1 + α⁻¹) * (α / (1 + α)) = 1 := by
        field_simp [hα0.ne', (by linarith : (1 : ℝ) + α ≠ 0)]; ring
      calc
        |D| = (|D| ^ (1 + α⁻¹)) ^ (α / (1 + α)) := by
              rw [← Real.rpow_mul hDpos.le, hexp_inv, Real.rpow_one]
        _ ≤ ((2 / c) * a z) ^ (α / (1 + α)) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hDpos.le _) hpow_le (by positivity)
        _ = C_a * a z ^ (α / (1 + α)) :=
              Real.mul_rpow (by positivity) (ha_nonneg _ (hball hz_R))

private lemma lipschitz_rpow_of_glaeser_bound
    {x₀ : E} {r α C_a : ℝ} {a : E → ℝ}
    (hα0 : 0 < α) (hCa : 0 < C_a)
    (ha_nonneg : ∀ z ∈ Metric.ball x₀ r, 0 ≤ a z)
    (ha_diff : ∀ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ a z)
    (hgrad : ∀ z ∈ Metric.ball x₀ r, ∀ w : E, |fderiv ℝ a z w| ≤ C_a * a z ^ (α / (1 + α)) * ‖w‖) :
    ∃ L : NNReal, LipschitzOnWith L (fun x ↦ a x ^ (1 + α)⁻¹) (Metric.ball x₀ r) := by
  let p : ℝ := (1 + α)⁻¹
  have hp : 0 < p := inv_pos.mpr (by linarith)
  let K : ℝ := p * C_a
  have hK : 0 ≤ K := by positivity
  have honesided : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      a x ^ p - a y ^ p ≤ K * dist x y := by
    intro x hx y hy
    rcases eq_or_lt_of_le (ha_nonneg x hx) with hax0 | hax_pos
    · rw [← hax0, Real.zero_rpow hp.ne']
      linarith [Real.rpow_nonneg (ha_nonneg y hy) p, mul_nonneg hK (dist_nonneg (x := x) (y := y))]
    · let γ : ℝ → E := fun t ↦ y + t • (x - y)
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ r := fun t ht ↦ by
        have hconv := (convex_ball x₀ r) hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
        have heq : (1 - t) • y + t • x = γ t := by
          dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
        rwa [heq] at hconv
      let f : ℝ → ℝ := fun t ↦ a (γ t)
      have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (fderiv ℝ a (γ t) (x - y)) t := fun t ht ↦
        (ha_diff _ (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t
          (by simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (x - y)).const_add y)
      have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := fun t ht ↦
        (hf_deriv t ht).continuousAt.continuousWithinAt
      let Z : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | f t = 0}
      have hexists_t0 : ∃ t₀ ∈ Icc (0 : ℝ) 1, t₀ < 1 ∧ f t₀ ≤ a y ∧ ∀ t ∈ Ioo t₀ 1, 0 < f t := by
        by_cases hZ : Z.Nonempty
        · let t₀ : ℝ := sSup Z
          have hZ_bdd : BddAbove Z := ⟨1, fun _ ht ↦ ht.1.2⟩
          have ht₀_mem : t₀ ∈ Z :=
            (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
              hZ hZ_bdd
          have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ by
            have : a x = 0 := by simpa [f, γ, h1] using ht₀_mem.2
            linarith
          refine ⟨t₀, ht₀_mem.1, ht₀_lt, ht₀_mem.2.symm ▸ ha_nonneg y hy, fun t ht ↦ ?_⟩
          have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩
          have hft_ne : f t ≠ 0 := fun h0 ↦ by linarith [le_csSup hZ_bdd ⟨ht_Icc, h0⟩, ht.1]
          exact lt_of_le_of_ne (ha_nonneg _ (hγ_mem t ht_Icc)) hft_ne.symm
        · rw [Set.not_nonempty_iff_eq_empty] at hZ
          refine ⟨0, left_mem_Icc.mpr zero_le_one, zero_lt_one, by simp [f, γ], fun t ht ↦ ?_⟩
          have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
          have hft_ne : f t ≠ 0 := fun h0 ↦ by
            have hmem : t ∈ Z := ⟨ht_Icc, h0⟩
            rw [hZ] at hmem; exact hmem
          exact lt_of_le_of_ne (ha_nonneg _ (hγ_mem t ht_Icc)) hft_ne.symm
      obtain ⟨t₀, ht₀_Icc, ht₀_lt, hft₀_le, hf_pos⟩ := hexists_t0
      let φ : ℝ → ℝ := fun t ↦ f t ^ p
      have hφ_cont : ContinuousOn φ (Icc t₀ 1) :=
        (hf_cont.mono (Icc_subset_Icc_left ht₀_Icc.1)).rpow_const fun _ _ ↦ Or.inr hp.le
      have hφ_deriv : ∀ t ∈ Ioo t₀ 1,
          HasDerivAt φ (p * f t ^ (p - 1) * fderiv ℝ a (γ t) (x - y)) t := fun t ht ↦
        (Real.hasDerivAt_rpow_const (Or.inl (hf_pos t ht).ne')).comp t
          (hf_deriv t ⟨ht₀_Icc.1.trans ht.1.le, ht.2.le⟩)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ ht₀_lt hφ_cont hφ_deriv
      have hξ_Icc : ξ ∈ Icc (0 : ℝ) 1 := ⟨ht₀_Icc.1.trans hξ.1.le, hξ.2.le⟩
      have hξ_pos : 0 < f ξ := hf_pos ξ hξ
      have hpow_cancel : f ξ ^ (p - 1) * f ξ ^ (α / (1 + α)) = 1 := by
        rw [← Real.rpow_add hξ_pos]
        have hexp : p - 1 + α / (1 + α) = 0 := by
          dsimp only [p]; field_simp [(by linarith : (1 : ℝ) + α ≠ 0)]; ring
        rw [hexp, Real.rpow_zero]
      have hslope_le : (φ 1 - φ t₀) / (1 - t₀) ≤ K * ‖x - y‖ := by
        rw [← hslope]
        have hgrad_ξ : fderiv ℝ a (γ ξ) (x - y) ≤ C_a * f ξ ^ (α / (1 + α)) * ‖x - y‖ :=
          (le_abs_self _).trans (hgrad (γ ξ) (hγ_mem ξ hξ_Icc) (x - y))
        calc
          p * f ξ ^ (p - 1) * fderiv ℝ a (γ ξ) (x - y)
              ≤ p * f ξ ^ (p - 1) * (C_a * f ξ ^ (α / (1 + α)) * ‖x - y‖) :=
                mul_le_mul_of_nonneg_left hgrad_ξ (mul_nonneg hp.le (Real.rpow_nonneg hξ_pos.le _))
          _ = K * (f ξ ^ (p - 1) * f ξ ^ (α / (1 + α))) * ‖x - y‖ := by dsimp only [K]; ring
          _ = K * ‖x - y‖ := by rw [hpow_cancel, mul_one]
      have hφ_diff : φ 1 - φ t₀ ≤ K * ‖x - y‖ := by
        have h1 : φ 1 - φ t₀ ≤ (1 - t₀) * (K * ‖x - y‖) := by
          rwa [div_le_iff₀ (sub_pos.mpr ht₀_lt), mul_comm] at hslope_le
        have h2 : (1 - t₀) * (K * ‖x - y‖) ≤ 1 * (K * ‖x - y‖) :=
          mul_le_mul_of_nonneg_right (by linarith [ht₀_Icc.1]) (mul_nonneg hK (norm_nonneg _))
        linarith
      have hφt₀ : φ t₀ ≤ a y ^ p :=
        Real.rpow_le_rpow (ha_nonneg _ (hγ_mem t₀ ht₀_Icc)) hft₀_le hp.le
      have hφ1 : φ 1 = a x ^ p := by simp [φ, f, γ]
      rw [dist_eq_norm]; linarith
  let L' : ℝ≥0 := ⟨K, hK⟩
  refine ⟨L', fun x hx y hy ↦ ?_⟩
  rw [edist_dist, edist_dist,
    show (L' : ℝ≥0∞) = ENNReal.ofReal K from (ENNReal.ofReal_eq_coe_nnreal hK).symm,
    ← ENNReal.ofReal_mul hK]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨honesided x hx y hy, by simpa [dist_comm] using honesided y hy x hx⟩

/-- Glaeser-type regularity (Proposition 1.3(i)): on a proper real normed space (in particular, any
finite-dimensional real normed space), if `Ω` is bounded and open, `α > 0`, and
`0 ≤ a ∈ C^{1,α}(closure Ω)` with `a > 0` on `frontier Ω`, then `a ∈ Z^{1+α}(Ω)`. -/
theorem isZClassOn_of_contDiffOn_holderFDeriv [ProperSpace E]
    {Ω : Set E} {α : ℝ} {a : E → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hα0 : 0 < α)
    (ha_nonneg : ∀ x ∈ closure Ω, 0 ≤ a x)
    (ha_cont : ContinuousOn a (closure Ω))
    (ha_diff : ∀ x ∈ Ω, DifferentiableAt ℝ a x)
    (ha_fderiv : ∃ L ≥ 0, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * ‖x - y‖ ^ α)
    (ha_front : ∀ x ∈ frontier Ω, 0 < a x) :
    IsZClassOn Ω (1 + α) a := by
  rcases ha_fderiv with ⟨L, _, hL_bound⟩
  let L₀ : ℝ := max L 1
  have hL₀ : 0 < L₀ := lt_of_lt_of_le one_pos (le_max_right L 1)
  have hL₀_bound : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L₀ * ‖x - y‖ ^ α :=
    fun x hx y hy ↦ (hL_bound x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 1) (Real.rpow_nonneg (norm_nonneg _) α))
  refine ⟨fun x hx ↦ ha_nonneg x (subset_closure hx), ?_⟩
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ p : E × E, p.1 ∈ Ω ∧ p.2 ∈ Ω ∧
      ((k : ℝ) + 1) * (a p.2 + dist p.1 p.2 ^ (1 + α)) < a p.1 := fun k ↦ by
    obtain ⟨x, hx, y, hy, hlt⟩ := hnot ((k : ℝ) + 1) (by positivity)
    exact ⟨(x, y), hx, hy, hlt⟩
  choose p hp1 hp2 hp_lt using hseq
  have hcomp_cl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  obtain ⟨q, hq_mem, σ, hσ_mono, hσ_tendsto⟩ :=
    (hcomp_cl.prod hcomp_cl).tendsto_subseq
      (fun k ↦ ⟨subset_closure (hp1 k), subset_closure (hp2 k)⟩)
  have hx_tendsto : Tendsto (fun k ↦ (p (σ k)).1) atTop (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp hσ_tendsto
  have hy_tendsto : Tendsto (fun k ↦ (p (σ k)).2) atTop (𝓝 q.2) :=
    (continuous_snd.tendsto q).comp hσ_tendsto
  have hax_tendsto : Tendsto (fun k ↦ a (p (σ k)).1) atTop (𝓝 (a q.1)) :=
    (ha_cont q.1 hq_mem.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tendsto
        (Eventually.of_forall fun k ↦ subset_closure (hp1 (σ k))))
  have hay_tendsto : Tendsto (fun k ↦ a (p (σ k)).2) atTop (𝓝 (a q.2)) :=
    (ha_cont q.2 hq_mem.2).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tendsto
        (Eventually.of_forall fun k ↦ subset_closure (hp2 (σ k))))
  have hσ_atTop : Tendsto (fun k : ℕ ↦ (σ k : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
  have hdiv_tendsto : Tendsto (fun k ↦ a (p (σ k)).1 / ((σ k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hax_tendsto.mul (tendsto_inv_atTop_zero.comp hσ_atTop)
  have hle_lim : a q.2 + dist q.1 q.2 ^ (1 + α) ≤ 0 :=
    le_of_tendsto_of_tendsto
      (hay_tendsto.add ((hx_tendsto.dist hy_tendsto).rpow_const (Or.inr (by linarith))))
      hdiv_tendsto
      (Eventually.of_forall fun k ↦ (le_div_iff₀' (by positivity)).mpr (hp_lt (σ k)).le)
  have hq2_zero : a q.2 = 0 := by
    linarith [ha_nonneg q.2 hq_mem.2,
      Real.rpow_nonneg (dist_nonneg (x := q.1) (y := q.2)) (1 + α)]
  have hdist_zero : dist q.1 q.2 ^ (1 + α) = 0 := by
    linarith [ha_nonneg q.2 hq_mem.2,
      Real.rpow_nonneg (dist_nonneg (x := q.1) (y := q.2)) (1 + α)]
  have hq_eq : q.1 = q.2 := by
    rw [← dist_eq_zero]
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) (1 + α)).ne' hdist_zero
  let x₀ : E := q.2
  have hx₀_mem : x₀ ∈ Ω := by
    by_contra hnotmem
    have hfront : x₀ ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]
      exact ⟨hq_mem.2, hnotmem⟩
    exact (ha_front x₀ hfront).ne' hq2_zero
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀_mem
  have hlocmin : IsLocalMin a x₀ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hR) fun z hz ↦
      hq2_zero.symm ▸ ha_nonneg z (subset_closure (hball hz))
  have hfderiv0 : fderiv ℝ a x₀ = 0 := hlocmin.fderiv_eq_zero
  obtain ⟨r, hr, hrR, C_a, hCa, hgrad⟩ :=
    glaeser_gradient_bound hball hR hα0 hL₀ (fun x hx ↦ ha_nonneg x (subset_closure hx))
      ha_diff hL₀_bound hfderiv0
  obtain ⟨L_lip, hLip⟩ :=
    lipschitz_rpow_of_glaeser_bound hα0 hCa
      (fun z hz ↦ ha_nonneg z (subset_closure (hball (Metric.ball_subset_ball hrR hz))))
      (fun z hz ↦ ha_diff z (hball (Metric.ball_subset_ball hrR hz))) hgrad
  have hZ_ball : IsZClassOn (Metric.ball x₀ r) (1 + α) a :=
    (isZClassOn_iff_exists_isComparableOn_lipschitzOnWith (by linarith)).mpr
      ⟨a, fun z hz ↦ ha_nonneg z (subset_closure (hball (Metric.ball_subset_ball hrR hz))),
        isComparableOn_refl _ _, L_lip, hLip⟩
  rcases hZ_ball with ⟨_, C, _, hC_bound⟩
  have hx_tendsto' : Tendsto (fun k ↦ (p (σ k)).1) atTop (𝓝 x₀) := by rwa [hq_eq] at hx_tendsto
  have hx_ev : ∀ᶠ k in atTop, (p (σ k)).1 ∈ Metric.ball x₀ r :=
    hx_tendsto'.eventually (Metric.ball_mem_nhds x₀ hr)
  have hy_ev : ∀ᶠ k in atTop, (p (σ k)).2 ∈ Metric.ball x₀ r :=
    hy_tendsto.eventually (Metric.ball_mem_nhds x₀ hr)
  obtain ⟨k, ⟨hkx, hky⟩, hkC⟩ :=
    ((hx_ev.and hy_ev).and (hσ_atTop.eventually (eventually_ge_atTop C))).exists
  have hsum_nn : 0 ≤ a (p (σ k)).2 + dist (p (σ k)).1 (p (σ k)).2 ^ (1 + α) :=
    add_nonneg (ha_nonneg _ (subset_closure (hp2 (σ k)))) (Real.rpow_nonneg dist_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right hkC hsum_nn
  linarith [hC_bound _ hkx _ hky, hp_lt (σ k)]

open scoped ContDiff in
/-- Sharpness of Glaeser-type regularity (Proposition 1.3(ii)): on any nontrivial real inner
product space and any nonempty open set `Ω`, there exists a smooth nonnegative weight `a` strictly
positive on `frontier Ω` such that `a ∈ Z^2(Ω)` yet `a ∉ Z^{2+ε}(Ω)` for every `ε > 0`. -/
theorem exists_contDiff_isZClassOn_two_not_gt
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F]
    {Ω : Set F} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ a : F → ℝ, (∀ x, 0 ≤ a x) ∧ ContDiff ℝ ∞ a ∧ (∀ x ∈ frontier Ω, 0 < a x) ∧
      IsZClassOn Ω 2 a ∧ ∀ ε > 0, ¬ IsZClassOn Ω (2 + ε) a := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  let a : F → ℝ := fun x ↦ ‖x - x₀‖ ^ 2
  refine ⟨a, fun _ ↦ sq_nonneg _, (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const),
    fun x hx ↦ ?_,
    by simpa [a, Real.rpow_two] using isZClassOn_norm_rpow (Ω := Ω) x₀ (by norm_num : (0 : ℝ) < 2),
    fun ε hε ⟨_, C, hC, hbound⟩ ↦ ?_⟩
  · have hnotmem : x ∉ Ω := by rw [frontier, hΩ_open.interior_eq] at hx; exact hx.2
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hnotmem (h ▸ hx₀)))
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
    obtain ⟨v, hv⟩ := exists_unit_vec (E := F)
    let t : ℝ := min (r / 2) ((2 * C)⁻¹ ^ ε⁻¹)
    have ht_pos : 0 < t := lt_min (half_pos hr) (Real.rpow_pos_of_pos (by positivity) _)
    have hnorm : ‖(x₀ + t • v) - x₀‖ = t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv, mul_one]
    have hxt_mem : x₀ + t • v ∈ Ω := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, hnorm]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hspec := hbound (x₀ + t • v) hxt_mem x₀ hx₀
    dsimp only at hspec
    have ha_xt : a (x₀ + t • v) = t ^ 2 := by dsimp only [a]; rw [hnorm]
    have ha_x0 : a x₀ = 0 := by simp [a]
    rw [ha_xt, ha_x0, dist_eq_norm, hnorm, zero_add, Real.rpow_add ht_pos, Real.rpow_two] at hspec
    have ht_pow : t ^ ε ≤ (2 * C)⁻¹ :=
      (Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hε.le).trans_eq <| by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε.ne', Real.rpow_one]
    have hC_lt : C * t ^ ε < 1 :=
      (mul_le_mul_of_nonneg_left ht_pow hC.le).trans_lt <| by field_simp [hC.ne']; norm_num
    nlinarith [sq_pos_of_pos ht_pos]

private lemma abs_exp_neg_sq_deriv_sub_le (x y : ℝ) :
    |(-2 * x * Real.exp (-(x ^ 2))) - (-2 * y * Real.exp (-(y ^ 2)))| ≤ 4 * |x - y| := by
  let f : ℝ → ℝ := fun t ↦ -2 * t * Real.exp (-(t ^ 2))
  let f' : ℝ → ℝ := fun t ↦ (4 * t ^ 2 - 2) * Real.exp (-(t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-2 * t) t := by
      convert (hasDerivAt_pow 2 t).neg using 1; ring
    convert h1.mul hsq.exp using 1; dsimp only [f']; ring
  have hf'_bound : ∀ t : ℝ, |f' t| ≤ 4 := fun t ↦ by
    have habs : |4 * t ^ 2 - 2| ≤ 4 * (t ^ 2 + 1) :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
    dsimp only [f']
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (t ^ 2)]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
    have hmul : f y - f x = f' c * (y - x) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm, hmul, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hf'_bound c) (abs_nonneg _)
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
    have hmul : f x - f y = f' c * (x - y) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    rw [hmul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf'_bound c) (abs_nonneg _)

private lemma abs_inv_one_add_sq_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |1 / (1 + x) ^ 2 - 1 / (1 + y) ^ 2| ≤ 2 * |x - y| := by
  have hxpos : 0 < 1 + x := by linarith
  have hypos : 0 < 1 + y := by linarith
  have h1 : 1 / (1 + x) ^ 2 - 1 / (1 + y) ^ 2 =
      ((1 + y) + (1 + x)) / ((1 + x) ^ 2 * (1 + y) ^ 2) * (y - x) := by
    field_simp [hxpos.ne', hypos.ne']; ring
  rw [h1, abs_mul, abs_sub_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [show 1 + x ≤ (1 + x) ^ 2 by nlinarith, show 1 + y ≤ (1 + y) ^ 2 by nlinarith,
    show 1 ≤ (1 + x) ^ 2 by nlinarith, show 1 ≤ (1 + y) ^ 2 by nlinarith]

/-- Unbounded-domain counterexample to Proposition 1.3(i): on the open upper half-plane
`Ω = {p : ℝ × ℝ | 0 < p.2}`, the weight `a p = Real.exp (-(p.1 ^ 2)) + p.2 / (1 + p.2)` satisfies
every hypothesis of Proposition 1.3(i) except boundedness of `Ω` for all `α ∈ (0, 1]`, yet
`a ∉ Z^{1+α}(Ω)` for every `α ∈ (0, 1]`. -/
theorem not_isZClassOn_exp_add_div_halfPlane {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2}
    let a : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(p.1 ^ 2)) + p.2 / (1 + p.2)
    IsOpen Ω ∧
    (∀ p ∈ closure Ω, 0 ≤ a p) ∧
    ContinuousOn a (closure Ω) ∧
    (∀ p ∈ Ω, DifferentiableAt ℝ a p) ∧
    (∃ L ≥ 0, ∀ p ∈ Ω, ∀ q ∈ Ω, ‖fderiv ℝ a p - fderiv ℝ a q‖ ≤ L * ‖p - q‖ ^ α) ∧
    (∀ p ∈ frontier Ω, 0 < a p) ∧
    ¬ IsZClassOn Ω (1 + α) a := by
  intro Ω a
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_snd
  have hcl_sub : closure Ω ⊆ {p : ℝ × ℝ | 0 ≤ p.2} :=
    closure_minimal (fun p (hp : 0 < p.2) ↦ hp.le) (isClosed_le continuous_const continuous_snd)
  have hnn_cl : ∀ p ∈ closure Ω, 0 ≤ a p := fun p hp ↦
    add_nonneg (Real.exp_pos _).le
      (div_nonneg (hcl_sub hp) (by linarith [show (0 : ℝ) ≤ p.2 from hcl_sub hp]))
  have hfront : ∀ p ∈ frontier Ω, 0 < a p := fun p hp ↦
    add_pos_of_pos_of_nonneg (Real.exp_pos _)
      (div_nonneg (hcl_sub hp.1) (by linarith [show (0 : ℝ) ≤ p.2 from hcl_sub hp.1]))
  have hcont : ContinuousOn a (closure Ω) :=
    (Real.continuous_exp.comp ((continuous_fst.pow 2).neg)).continuousOn.add
      (continuous_snd.continuousOn.div (continuous_const.add continuous_snd).continuousOn
        fun p hp ↦ by linarith [show (0 : ℝ) ≤ p.2 from hcl_sub hp])
  let g₁' : ℝ → ℝ := fun x ↦ -2 * x * Real.exp (-(x ^ 2))
  let g₂' : ℝ → ℝ := fun y ↦ 1 / (1 + y) ^ 2
  have hfderiv_at : ∀ p ∈ Ω,
      HasFDerivAt a
        (g₁' p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂' p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp (-(q.1 ^ 2)))
        (g₁' p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have hsq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-2 * p.1) p.1 := by
        convert (hasDerivAt_pow 2 p.1).neg using 1; ring
      have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2))) (g₁' p.1) p.1 := by
        convert hsq.exp using 1; dsimp only [g₁']; ring
      exact hd.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 / (1 + q.2))
        (g₂' p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hp2 : 0 < 1 + p.2 := by linarith [show (0 : ℝ) < p.2 from hp]
      have hden : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 p.2 := by
        simpa only [id_eq] using (hasDerivAt_id p.2).const_add (1 : ℝ)
      have hd : HasDerivAt (fun y : ℝ ↦ y / (1 + y)) (g₂' p.2) p.2 := by
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 p.2 := hasDerivAt_id p.2
        have hdiv := hid.div hden hp2.ne'
        have heq : (1 * (1 + p.2) - p.2 * 1) / (1 + p.2) ^ 2 = g₂' p.2 := by
          dsimp only [g₂']; field_simp [hp2.ne']; ring
        rwa [heq] at hdiv
      exact hd.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact h1.add h2
  have hholder : ∃ L ≥ 0, ∀ p ∈ Ω, ∀ q ∈ Ω, ‖fderiv ℝ a p - fderiv ℝ a q‖ ≤ L * ‖p - q‖ ^ α := by
    refine ⟨6, by norm_num, fun p hp q hq ↦ ?_⟩
    rw [(hfderiv_at p hp).fderiv, (hfderiv_at q hq).fderiv]
    have hg1_bdd : ∀ x : ℝ, |g₁' x| ≤ 2 := fun x ↦ by
      dsimp only [g₁']
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x, Real.add_one_le_exp (x ^ 2)]
    have hg2_bdd : ∀ y : ℝ, 0 < y → |g₂' y| ≤ 1 := fun y hy ↦ by
      dsimp only [g₂']; rw [abs_of_pos (by positivity), div_le_one (by positivity)]; nlinarith
    have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_fst_le v
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_snd_le v
    have hnorm_sub : ‖(g₁' p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          g₂' p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) -
        (g₁' q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          g₂' q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤
        |g₁' p.1 - g₁' q.1| + |g₂' p.2 - g₂' q.2| := by
      have heq : (g₁' p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
            g₂' p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) -
          (g₁' q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
            g₂' q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (g₁' p.1 - g₁' q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (g₂' p.2 - g₂' q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by rw [sub_smul, sub_smul]; abel
      rw [heq]
      calc
        ‖(g₁' p.1 - g₁' q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (g₂' p.2 - g₂' q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
            ≤ |g₁' p.1 - g₁' q.1| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
              |g₂' p.2 - g₂' q.2| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
                simpa [norm_smul, Real.norm_eq_abs] using
                  norm_add_le ((g₁' p.1 - g₁' q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)
                    ((g₂' p.2 - g₂' q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        _ ≤ |g₁' p.1 - g₁' q.1| + |g₂' p.2 - g₂' q.2| := by
              nlinarith [hfst, hsnd, abs_nonneg (g₁' p.1 - g₁' q.1), abs_nonneg (g₂' p.2 - g₂' q.2)]
    by_cases hd : ‖p - q‖ ≤ 1
    · have h1 : |p.1 - q.1| ≤ ‖p - q‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (p - q)
      have h2 : |p.2 - q.2| ≤ ‖p - q‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (p - q)
      have hlip : |g₁' p.1 - g₁' q.1| + |g₂' p.2 - g₂' q.2| ≤ 6 * ‖p - q‖ := by
        linarith [abs_exp_neg_sq_deriv_sub_le p.1 q.1, abs_inv_one_add_sq_sub_le hp hq]
      have hpow : ‖p - q‖ ≤ ‖p - q‖ ^ α := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (p - q)) hd hα0.le hα1
      exact hnorm_sub.trans (hlip.trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))
    · push Not at hd
      have hbdd : |g₁' p.1 - g₁' q.1| + |g₂' p.2 - g₂' q.2| ≤ 6 := by
        linarith [abs_sub (g₁' p.1) (g₁' q.1), abs_sub (g₂' p.2) (g₂' q.2),
          hg1_bdd p.1, hg1_bdd q.1, hg2_bdd p.2 hp, hg2_bdd q.2 hq]
      exact hnorm_sub.trans (hbdd.trans (by linarith [Real.one_le_rpow hd.le hα0.le]))
  have hnotZ : ¬ IsZClassOn Ω (1 + α) a := by
    rintro ⟨_, C, hC, hbound⟩
    let δ : ℝ := min 1 ((8 * C)⁻¹ ^ α⁻¹)
    have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hδ_pow : C * δ ^ α ≤ 1 / 8 := by
      have h1 : δ ^ α ≤ (8 * C)⁻¹ :=
        (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hα0.le).trans_eq <| by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
      calc C * δ ^ α ≤ C * (8 * C)⁻¹ := mul_le_mul_of_nonneg_left h1 hC.le
        _ = 1 / 8 := by field_simp [hC.ne']
    let ε : ℝ := min (δ / 2) (δ / (16 * C))
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by positivity)
    have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hCε : C * ε ≤ δ / 16 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
    let x : ℝ := max 1 (16 * C / δ)
    have hCexp : C * Real.exp (-(x ^ 2)) ≤ δ / 16 := by
      have hx2 : 16 * C / δ ≤ x ^ 2 := by
        nlinarith [le_max_left 1 (16 * C / δ), le_max_right 1 (16 * C / δ)]
      have hexp : 16 * C / δ < Real.exp (x ^ 2) :=
        lt_of_le_of_lt hx2 (by linarith [Real.add_one_le_exp (x ^ 2)])
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h1 : 16 * C / δ * (δ / 16) = C := by field_simp [hδ_pos.ne']
      nlinarith
    have hspec := hbound (x, δ) hδ_pos (x, ε) hε_pos
    have hdist_eq : dist (x, δ) (x, ε) = δ - ε := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos (sub_pos.mpr hε_lt_δ),
        max_eq_right (sub_nonneg.mpr hε_lt_δ.le)]
    have hap_ge : δ / 2 ≤ a (x, δ) := by
      have h1 : δ / 2 ≤ δ / (1 + δ) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith [min_le_left 1 ((8 * C)⁻¹ ^ α⁻¹)]
      dsimp only [a]; linarith [Real.exp_pos (-(x ^ 2))]
    have haq_le : C * a (x, ε) ≤ δ / 8 := by
      dsimp only [a]
      have hdiv : ε / (1 + ε) ≤ ε := div_le_self hε_pos.le (by linarith)
      linarith [mul_le_mul_of_nonneg_left hdiv hC.le]
    have hdist_le : C * dist (x, δ) (x, ε) ^ (1 + α) ≤ δ / 8 := by
      rw [hdist_eq]
      calc
        C * (δ - ε) ^ (1 + α) ≤ C * δ ^ (1 + α) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sub_nonneg.mpr hε_lt_δ.le) (by linarith) (by linarith)) hC.le
        _ = (C * δ ^ α) * δ := by rw [Real.rpow_add hδ_pos, Real.rpow_one]; ring
        _ ≤ (1 / 8) * δ := mul_le_mul_of_nonneg_right hδ_pow hδ_pos.le
        _ = δ / 8 := by ring
    linarith
  exact ⟨hΩ_open, hnn_cl, hcont, fun p hp ↦ (hfderiv_at p hp).differentiableAt,
    hholder, hfront, hnotZ⟩

end Glaeser

end DoublePhase
