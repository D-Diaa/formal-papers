module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.HolderNorm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Extended Supremum, Hölder, $C^{1,1}$, and $C^{2,\alpha}$ Regularity Norms on Sets

Under standard Lean axioms, this module develops reusable extended-real (`ℝ≥0∞`) and guarded
real-valued (`ℝ`) regularity norms and seminorms on subsets of metric and normed spaces over `ℝ`,
built on Mathlib's `eHolderNorm` and `HolderOnWith` infrastructure:

1. **Extended supremum and Hölder seminorms**: `eSupNormOn` and `eHolderSeminormOn` with
   monotonicity, congruence, subadditivity, scalar homogeneity, finite characterization, and
   Lipschitz / real-valued bounds.
2. **Extended and guarded $C^{1,1}$ and $C^{2,\alpha}$ spaces**: `eC11NormOn`, `eC2AlphaNormOn`,
   `MemC11On`, `MemC2AlphaOn`, `c11NormOn`, and `c2AlphaNormOn` with component projections,
   scaling, additivity, and guarded conversion to real inequalities.
3. **Mean value Hessian-Lipschitz equivalence**: identification of `‖D² u‖_∞` and `[Du]_{0,1}` on
   open convex domains and compactness regularity criteria for `C²` and `C³` maps.
4. **Dyadic oscillation decay**: quantitative transfer from geometric dyadic oscillation decay to
   Hölder continuity and `eHolderSeminormOn` bounds.

## Main definitions

* `PaperLib.PDE.eSupNormOn`, `PaperLib.PDE.eHolderSeminormOn`: extended supremum norm and
  set-restricted `r`-Hölder seminorm via `eHolderNorm r (s.domRestrict f)`.
* `PaperLib.PDE.eC11NormOn`, `PaperLib.PDE.eC2AlphaNormOn`, `PaperLib.PDE.MemC11On`,
  `PaperLib.PDE.MemC2AlphaOn`, `PaperLib.PDE.c11NormOn`, `PaperLib.PDE.c2AlphaNormOn`: extended
  and guarded real-valued $C^{1,1}$ and $C^{2,\alpha}$ norms and finiteness predicates.
* `PaperLib.PDE.dyadicDecayExponent`: quantitative Hölder exponent `-log (1 - θ) / log 2`.

## Main results

* `PaperLib.PDE.eHolderSeminormOn_le_iff_holderOnWith`,
  `PaperLib.PDE.eHolderSeminormOn_one_le_iff_lipschitzOnWith`: exact `HolderOnWith` and
  `LipschitzOnWith` characterizations.
* `PaperLib.PDE.memC2AlphaOn_and_c2AlphaNormOn_le_of_eC2AlphaNormOn_le`: guarded conversion from
  extended $C^{2,\alpha}$-to-$C^{1,1}$ bounds to real-valued estimates.
* `PaperLib.PDE.eSupNormOn_fderiv_eq_eHolderSeminormOn_one`,
  `PaperLib.PDE.eSupNormOn_fderiv_fderiv_eq_eHolderSeminormOn`: mean-value equivalence between
  `‖D² u‖_∞` and `[Du]_{0,1}` on open convex sets.
* `PaperLib.PDE.dist_le_of_dyadic_oscillation_decay`,
  `PaperLib.PDE.eHolderSeminormOn_le_of_dyadic_oscillation_decay`: dyadic oscillation decay implies
  quantitative Hölder regularity and seminorm bounds.

## References

* L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloquium Publications
  **43**, American Mathematical Society, 1995, Chapter 1 and Section 4.3.
* L. C. Evans, *Partial Differential Equations*, 2nd edition, Graduate Studies in Mathematics
  **19**, American Mathematical Society, 2010, Chapter 5.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001, Chapters 4 and 6.

## Tags

Holder norm, C11 regularity, C2 alpha regularity, supremum norm, dyadic oscillation decay
-/

public section

noncomputable section

namespace PaperLib.PDE

open Set Filter
open scoped NNReal ENNReal Topology

/-! ### Extended supremum norm on a set -/

section SupNorm

variable {E F : Type*}

/-- Extended supremum norm `⨆ x ∈ s, ‖f x‖ₑ` of `f : E → F` on `s : Set E`. -/
def eSupNormOn [ENorm F] (f : E → F) (s : Set E) : ℝ≥0∞ := ⨆ x ∈ s, ‖f x‖ₑ

/-- Unfolding formula for `eSupNormOn`. -/
theorem eSupNormOn_def [ENorm F] (f : E → F) (s : Set E) :
    eSupNormOn f s = ⨆ x ∈ s, ‖f x‖ₑ := by rw [eSupNormOn]

section ENorm

variable [ENorm F]

/-- The extended supremum norm on the empty set is `0`. -/
@[simp, grind =]
theorem eSupNormOn_empty (f : E → F) : eSupNormOn f ∅ = 0 := by simp [eSupNormOn_def]

/-- The extended supremum norm on a singleton `{x}` equals `‖f x‖ₑ`. -/
@[simp]
theorem eSupNormOn_singleton (f : E → F) (x : E) : eSupNormOn f {x} = ‖f x‖ₑ := by
  simp [eSupNormOn_def]

/-- Pointwise extended norm bound by `eSupNormOn`. -/
theorem enorm_le_eSupNormOn {f : E → F} {s : Set E} {x : E} (hx : x ∈ s) :
    ‖f x‖ₑ ≤ eSupNormOn f s :=
  le_iSup₂_of_le x hx le_rfl

/-- Characterization of upper bounds on `eSupNormOn f s`. -/
theorem eSupNormOn_le_iff {f : E → F} {s : Set E} {C : ℝ≥0∞} :
    eSupNormOn f s ≤ C ↔ ∀ x ∈ s, ‖f x‖ₑ ≤ C := by
  simp [eSupNormOn_def]

/-- Monotonicity of `eSupNormOn` under set inclusion. -/
@[gcongr]
theorem eSupNormOn_mono {f : E → F} {s t : Set E} (hst : s ⊆ t) :
    eSupNormOn f s ≤ eSupNormOn f t :=
  eSupNormOn_le_iff.mpr fun _ hx ↦ enorm_le_eSupNormOn (hst hx)

/-- Congruence of `eSupNormOn` for functions agreeing on `s`. -/
theorem eSupNormOn_congr {f g : E → F} {s : Set E} (h : EqOn f g s) :
    eSupNormOn f s = eSupNormOn g s :=
  le_antisymm (eSupNormOn_le_iff.mpr fun _ hx ↦ (h hx).symm ▸ enorm_le_eSupNormOn hx)
    (eSupNormOn_le_iff.mpr fun _ hx ↦ (h hx) ▸ enorm_le_eSupNormOn hx)

/-- Extended supremum norm of a union equals the maximum of the extended supremum norms. -/
theorem eSupNormOn_union (f : E → F) (s t : Set E) :
    eSupNormOn f (s ∪ t) = max (eSupNormOn f s) (eSupNormOn f t) :=
  le_antisymm
    (eSupNormOn_le_iff.mpr fun _ hx ↦
      hx.elim (fun hxs ↦ (enorm_le_eSupNormOn hxs).trans (le_max_left _ _))
        (fun hxt ↦ (enorm_le_eSupNormOn hxt).trans (le_max_right _ _)))
    (max_le (eSupNormOn_mono subset_union_left) (eSupNormOn_mono subset_union_right))

/-- Upper bound on the extended supremum norm of a constant map. -/
theorem eSupNormOn_const_le (c : F) (s : Set E) : eSupNormOn (fun _ ↦ c) s ≤ ‖c‖ₑ :=
  eSupNormOn_le_iff.mpr fun _ _ ↦ le_rfl

/-- On a nonempty set, the extended supremum norm of a constant map equals `‖c‖ₑ`. -/
theorem eSupNormOn_const {s : Set E} (hs : s.Nonempty) (c : F) :
    eSupNormOn (fun _ ↦ c) s = ‖c‖ₑ :=
  le_antisymm (eSupNormOn_const_le c s) (let ⟨_, hx⟩ := hs; enorm_le_eSupNormOn (f := fun _ ↦ c) hx)

end ENorm

section Seminormed

variable [SeminormedAddCommGroup F]

/-- The zero map has zero extended supremum norm. -/
@[simp, grind =]
theorem eSupNormOn_zero (s : Set E) : eSupNormOn (0 : E → F) s = 0 :=
  nonpos_iff_eq_zero.mp (eSupNormOn_le_iff.mpr fun _ _ ↦ by simp)

/-- Negation preserves the extended supremum norm. -/
@[simp, grind =]
theorem eSupNormOn_neg (f : E → F) (s : Set E) : eSupNormOn (-f) s = eSupNormOn f s := by
  simp [eSupNormOn_def]

/-- Subadditivity of `eSupNormOn`. -/
theorem eSupNormOn_add_le (f g : E → F) (s : Set E) :
    eSupNormOn (f + g) s ≤ eSupNormOn f s + eSupNormOn g s :=
  eSupNormOn_le_iff.mpr fun x hx ↦
    (eNorm_add_le (f x) (g x)).trans (add_le_add (enorm_le_eSupNormOn hx) (enorm_le_eSupNormOn hx))

/-- Triangle inequality for the extended supremum norm of a difference. -/
theorem eSupNormOn_sub_le (f g : E → F) (s : Set E) :
    eSupNormOn (f - g) s ≤ eSupNormOn f s + eSupNormOn g s := by
  simpa [sub_eq_add_neg] using eSupNormOn_add_le f (-g) s

/-- Scalar homogeneity of `eSupNormOn`. -/
theorem eSupNormOn_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (c : 𝕜) (f : E → F) (s : Set E) : eSupNormOn (c • f) s = ‖c‖ₑ * eSupNormOn f s := by
  simp only [eSupNormOn_def, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]

/-- Real norm upper bound transfers to `eSupNormOn`. -/
theorem eSupNormOn_le_of_norm_le {f : E → F} {s : Set E} {C : ℝ}
    (h : ∀ x ∈ s, ‖f x‖ ≤ C) : eSupNormOn f s ≤ ENNReal.ofReal C :=
  eSupNormOn_le_iff.mpr fun x hx ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h x hx)

/-- Pointwise real norm bound under finiteness of `eSupNormOn f s`. -/
theorem norm_le_toReal_eSupNormOn {f : E → F} {s : Set E} (hf : eSupNormOn f s < ⊤)
    {x : E} (hx : x ∈ s) : ‖f x‖ ≤ (eSupNormOn f s).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hf.ne, ofReal_norm]; exact enorm_le_eSupNormOn hx

/-- Finiteness of `eSupNormOn f s` is equivalent to `BddAbove ((fun x ↦ ‖f x‖) '' s)`. -/
theorem eSupNormOn_lt_top_iff_bddAbove {f : E → F} {s : Set E} :
    eSupNormOn f s < ⊤ ↔ BddAbove ((fun x ↦ ‖f x‖) '' s) := by
  refine ⟨fun hf ↦ ⟨(eSupNormOn f s).toReal, ?_⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact norm_le_toReal_eSupNormOn hf hx
  · exact lt_of_le_of_lt (eSupNormOn_le_of_norm_le fun x hx ↦ hC ⟨x, hx, rfl⟩)
      ENNReal.ofReal_lt_top

/-- A continuous map on a compact set has finite extended supremum norm. -/
theorem eSupNormOn_lt_top_of_isCompact [TopologicalSpace E] {f : E → F} {s : Set E}
    (hs : IsCompact s) (hf : ContinuousOn f s) : eSupNormOn f s < ⊤ :=
  eSupNormOn_lt_top_iff_bddAbove.mpr (hs.image_of_continuousOn hf.norm).bddAbove

end Seminormed

/-- In a `NormedAddCommGroup`, `eSupNormOn f s = 0` iff `f` vanishes on `s`. -/
theorem eSupNormOn_eq_zero_iff [NormedAddCommGroup F] {f : E → F} {s : Set E} :
    eSupNormOn f s = 0 ↔ ∀ x ∈ s, f x = 0 := by
  rw [← nonpos_iff_eq_zero, eSupNormOn_le_iff]; simp [eNorm_eq_zero]

end SupNorm

/-! ### Extended Hölder seminorm on a set -/

section HolderSeminorm

variable {E F : Type*}

/-- Extended `r`-Hölder seminorm of `f : E → F` on `s : Set E`, defined via Mathlib's
`eHolderNorm r (s.domRestrict f)`. -/
def eHolderSeminormOn [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (r : ℝ≥0) (f : E → F) (s : Set E) : ℝ≥0∞ :=
  eHolderNorm r (s.domRestrict f)

/-- Unfolding formula for `eHolderSeminormOn`. -/
theorem eHolderSeminormOn_def [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (r : ℝ≥0) (f : E → F) (s : Set E) :
    eHolderSeminormOn r f s = eHolderNorm r (s.domRestrict f) := by rw [eHolderSeminormOn]

section PseudoEMetric

variable [PseudoEMetricSpace E] [PseudoEMetricSpace F]

/-- The extended Hölder seminorm on the empty set is `0`. -/
@[simp, grind =]
theorem eHolderSeminormOn_empty (r : ℝ≥0) (f : E → F) : eHolderSeminormOn r f ∅ = 0 :=
  eHolderNorm_of_isEmpty

/-- A constant function has zero extended Hölder seminorm. -/
@[simp]
theorem eHolderSeminormOn_const (r : ℝ≥0) (c : F) (s : Set E) :
    eHolderSeminormOn r (fun _ ↦ c) s = 0 :=
  eHolderNorm_const s r c

/-- The zero function has zero extended Hölder seminorm. -/
@[simp, grind =]
theorem eHolderSeminormOn_zero [Zero F] (r : ℝ≥0) (s : Set E) :
    eHolderSeminormOn r (0 : E → F) s = 0 :=
  eHolderSeminormOn_const r 0 s

/-- On a subsingleton set, every map has zero extended Hölder seminorm. -/
theorem eHolderSeminormOn_subsingleton {r : ℝ≥0} {f : E → F} {s : Set E} (hs : s.Subsingleton) :
    eHolderSeminormOn r f s = 0 :=
  le_zero_iff.mp <| by
    have h0 : HolderOnWith 0 r f s := fun x hx y hy ↦ by simp [hs hx hy]
    exact (HolderWith.restrict_iff.mpr h0).eHolderNorm_le.trans (by simp)

/-- A `HolderOnWith C r f s` witness yields `eHolderSeminormOn r f s ≤ C`. -/
theorem eHolderSeminormOn_le_of_holderOnWith {C r : ℝ≥0} {f : E → F} {s : Set E}
    (hf : HolderOnWith C r f s) : eHolderSeminormOn r f s ≤ C :=
  (HolderWith.restrict_iff.mpr hf).eHolderNorm_le

/-- Monotonicity of `eHolderSeminormOn` under set inclusion. -/
@[gcongr]
theorem eHolderSeminormOn_mono {r : ℝ≥0} {f : E → F} {s t : Set E} (hst : s ⊆ t) :
    eHolderSeminormOn r f s ≤ eHolderSeminormOn r f t := by
  simp only [eHolderSeminormOn_def, eHolderNorm]
  exact le_iInf₂ fun C hC ↦ iInf₂_le C (HolderWith.restrict_iff.mpr
    ((HolderWith.restrict_iff.mp hC).mono hst))

/-- Congruence of `eHolderSeminormOn` for functions agreeing on `s`. -/
theorem eHolderSeminormOn_congr {r : ℝ≥0} {f g : E → F} {s : Set E} (h : EqOn f g s) :
    eHolderSeminormOn r f s = eHolderSeminormOn r g s := by
  simp only [eHolderSeminormOn_def]; congr 1; ext ⟨_, hx⟩; exact h hx

/-- Finiteness of `eHolderSeminormOn r f s` is equivalent to existence of a Hölder constant. -/
theorem eHolderSeminormOn_lt_top_iff {r : ℝ≥0} {f : E → F} {s : Set E} :
    eHolderSeminormOn r f s < ⊤ ↔ ∃ C : ℝ≥0, HolderOnWith C r f s := by
  simp [eHolderSeminormOn_def, MemHolder, HolderWith.restrict_iff]

end PseudoEMetric

section PseudoMetricDomain

variable [PseudoMetricSpace E] [PseudoEMetricSpace F]

/-- Upper bound `eHolderSeminormOn r f s ≤ C` implies `HolderOnWith C r f s`. -/
theorem holderOnWith_of_eHolderSeminormOn_le {C r : ℝ≥0} {f : E → F} {s : Set E}
    (h : eHolderSeminormOn r f s ≤ C) : HolderOnWith C r f s := by
  intro x hx y hy
  obtain ⟨C₀, hC₀⟩ := eHolderSeminormOn_lt_top_iff.mp (lt_of_le_of_lt h ENNReal.coe_lt_top)
  by_cases hpow : edist x y ^ (r : ℝ) = 0
  · simpa [hpow] using hC₀ x hx y hy
  · have hne : edist x y ^ (r : ℝ) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg r.coe_nonneg (edist_ne_top x y)).ne
    rw [← ENNReal.div_le_iff hpow hne]
    refine le_trans ?_ h
    simp only [eHolderSeminormOn_def, eHolderNorm]
    exact le_iInf₂ fun _ hC' ↦ (ENNReal.div_le_iff hpow hne).mpr
      ((HolderWith.restrict_iff.mp hC') x hx y hy)

/-- Exact characterization `eHolderSeminormOn r f s ≤ C ↔ HolderOnWith C r f s`. -/
theorem eHolderSeminormOn_le_iff_holderOnWith {C r : ℝ≥0} {f : E → F} {s : Set E} :
    eHolderSeminormOn r f s ≤ C ↔ HolderOnWith C r f s :=
  ⟨holderOnWith_of_eHolderSeminormOn_le, eHolderSeminormOn_le_of_holderOnWith⟩

/-- A map with finite extended Hölder seminorm attains its infimal Hölder constant. -/
theorem holderOnWith_toNNReal_of_lt_top {r : ℝ≥0} {f : E → F} {s : Set E}
    (hf : eHolderSeminormOn r f s < ⊤) :
    HolderOnWith (eHolderSeminormOn r f s).toNNReal r f s :=
  holderOnWith_of_eHolderSeminormOn_le (by rw [ENNReal.coe_toNNReal hf.ne])

/-- Characterization `eHolderSeminormOn 1 f s ≤ C ↔ LipschitzOnWith C f s`. -/
theorem eHolderSeminormOn_one_le_iff_lipschitzOnWith {C : ℝ≥0} {f : E → F} {s : Set E} :
    eHolderSeminormOn 1 f s ≤ C ↔ LipschitzOnWith C f s := by
  rw [eHolderSeminormOn_le_iff_holderOnWith, holderOnWith_one]

end PseudoMetricDomain

section PseudoMetricBoth

variable [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Real distance bound `dist (f x) (f y) ≤ C * dist x y ^ r` yields
`eHolderSeminormOn r f s ≤ ENNReal.ofReal C`. -/
theorem eHolderSeminormOn_le_of_le_mul_rpow {r : ℝ≥0} {f : E → F} {s : Set E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    eHolderSeminormOn r f s ≤ ENNReal.ofReal C := by
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  have hof : ENNReal.ofReal C = (Cnn : ℝ≥0∞) := by rw [ENNReal.ofReal_eq_coe_nnreal hC]; rfl
  rw [hof]
  refine eHolderSeminormOn_le_of_holderOnWith fun x hx y hy ↦ ?_
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (f x) (f y))
      ≤ ENNReal.ofReal (C * dist x y ^ (r : ℝ)) := ENNReal.ofReal_le_ofReal (h x hx y hy)
    _ = (Cnn : ℝ≥0∞) * (ENNReal.ofReal (dist x y)) ^ (r : ℝ) := by
        rw [ENNReal.ofReal_mul hC, hof, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]

/-- Pointwise real Hölder inequality guarded by finiteness of `eHolderSeminormOn r f s`. -/
theorem dist_le_toReal_eHolderSeminormOn {r : ℝ≥0} {f : E → F} {s : Set E}
    (hf : eHolderSeminormOn r f s < ⊤) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ (eHolderSeminormOn r f s).toReal * dist x y ^ (r : ℝ) := by
  simpa [ENNReal.coe_toNNReal_eq_toReal] using (holderOnWith_toNNReal_of_lt_top hf).dist_le hx hy

end PseudoMetricBoth

section SeminormedTarget

variable [PseudoMetricSpace E] [SeminormedAddCommGroup F]

/-- Negation preserves the extended Hölder seminorm. -/
@[simp, grind =]
theorem eHolderSeminormOn_neg (r : ℝ≥0) (f : E → F) (s : Set E) :
    eHolderSeminormOn r (-f) s = eHolderSeminormOn r f s := by
  have hiff : ∀ C : ℝ≥0, HolderOnWith C r (-f) s ↔ HolderOnWith C r f s := fun C ↦ by
    simp [HolderOnWith, edist_neg_neg]
  simp only [eHolderSeminormOn_def, eHolderNorm, HolderWith.restrict_iff, hiff]

/-- Adding a constant leaves the extended Hölder seminorm unchanged. -/
@[simp]
theorem eHolderSeminormOn_add_const (r : ℝ≥0) (f : E → F) (c : F) (s : Set E) :
    eHolderSeminormOn r (fun x ↦ f x + c) s = eHolderSeminormOn r f s := by
  have hiff : ∀ C : ℝ≥0, HolderOnWith C r (fun x ↦ f x + c) s ↔ HolderOnWith C r f s :=
    fun C ↦ by simp [HolderOnWith, edist_add_right]
  simp only [eHolderSeminormOn_def, eHolderNorm, HolderWith.restrict_iff, hiff]

/-- Subadditivity of `eHolderSeminormOn`. -/
theorem eHolderSeminormOn_add_le (r : ℝ≥0) (f g : E → F) (s : Set E) :
    eHolderSeminormOn r (f + g) s ≤ eHolderSeminormOn r f s + eHolderSeminormOn r g s := by
  by_cases hf : eHolderSeminormOn r f s < ⊤
  · by_cases hg : eHolderSeminormOn r g s < ⊤
    · have h1 := HolderWith.restrict_iff.mpr (holderOnWith_toNNReal_of_lt_top hf)
      have h2 := HolderWith.restrict_iff.mpr (holderOnWith_toNNReal_of_lt_top hg)
      refine (eHolderSeminormOn_le_of_holderOnWith
        (HolderWith.restrict_iff.mp (h1.add h2))).trans ?_
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hf.ne, ENNReal.coe_toNNReal hg.ne]
    · simp [not_lt_top_iff.mp hg]
  · simp [not_lt_top_iff.mp hf]

/-- Triangle inequality for the extended Hölder seminorm of a difference. -/
theorem eHolderSeminormOn_sub_le (r : ℝ≥0) (f g : E → F) (s : Set E) :
    eHolderSeminormOn r (f - g) s ≤ eHolderSeminormOn r f s + eHolderSeminormOn r g s := by
  simpa [sub_eq_add_neg] using eHolderSeminormOn_add_le r f (-g) s

/-- Homogeneity of `eHolderSeminormOn` under scalar multiplication. -/
theorem eHolderSeminormOn_const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (r : ℝ≥0) (c : 𝕜) (f : E → F) (s : Set E) :
    eHolderSeminormOn r (c • f) s = ‖c‖ₑ * eHolderSeminormOn r f s := by
  by_cases hc : c = 0
  · simp [hc]
  have hcn : ‖c‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hc
  have hce : ‖c‖ₑ ≠ 0 := by simpa [eNorm_eq_nnNorm] using hcn
  refine le_antisymm ?_ ?_
  · by_cases hf : eHolderSeminormOn r f s < ⊤
    · have h1 := HolderWith.restrict_iff.mpr (holderOnWith_toNNReal_of_lt_top hf)
      refine (eHolderSeminormOn_le_of_holderOnWith (HolderWith.restrict_iff.mp (h1.smul c))).trans
        ?_
      rw [ENNReal.coe_mul, mul_comm, ENNReal.coe_toNNReal hf.ne, eNorm_eq_nnNorm]
    · rw [not_lt_top_iff.mp hf, ENNReal.mul_top hce]; exact le_top
  · by_cases hcf : eHolderSeminormOn r (c • f) s < ⊤
    · have h1 := HolderWith.restrict_iff.mpr (holderOnWith_toNNReal_of_lt_top hcf)
      have h2 : HolderWith ((eHolderSeminormOn r (c • f) s).toNNReal * ‖c‖₊⁻¹) r
          (s.domRestrict f) := by
        rw [← HolderWith.smul_iff c hcn, inv_mul_cancel_right₀ hcn]; exact h1
      have hle := eHolderSeminormOn_le_of_holderOnWith (HolderWith.restrict_iff.mp h2)
      calc ‖c‖ₑ * eHolderSeminormOn r f s
          ≤ (‖c‖₊ : ℝ≥0∞) * ↑((eHolderSeminormOn r (c • f) s).toNNReal * ‖c‖₊⁻¹) := by
            rw [eNorm_eq_nnNorm]; exact mul_le_mul_right hle _
        _ = eHolderSeminormOn r (c • f) s := by
            rw [← ENNReal.coe_mul, mul_left_comm, mul_inv_cancel₀ hcn, mul_one,
              ENNReal.coe_toNNReal hcf.ne]
    · rw [not_lt_top_iff.mp hcf]; exact le_top

end SeminormedTarget

end HolderSeminorm

/-! ### `C^{1,1}` and `C^{2,α}` extended and guarded finite norms -/

section C11AndC2Alpha

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma fderiv_neg_fun (u : E → F) : fderiv ℝ (-u) = -fderiv ℝ u := by
  ext x; simp [fderiv_neg]

private lemma fderiv_const_smul_real (c : ℝ) (u : E → F) :
    fderiv ℝ (c • u) = c • fderiv ℝ u := by
  ext x v
  by_cases hc : c = 0
  · simp [hc]
  · have : Invertible c := invertibleOfNonzero hc
    simpa [smul_apply] using congrArg (fun L ↦ L v)
      (fderiv_const_smul_of_invertible (𝕜 := ℝ) (f := u) (x := x) c)

/-- Extended `C^{1,1}` norm `‖u‖_∞ + ‖Du‖_∞ + [Du]_{0,1}` of `u : E → F` on `s : Set E`. -/
def eC11NormOn (u : E → F) (s : Set E) : ℝ≥0∞ :=
  eSupNormOn u s + eSupNormOn (fderiv ℝ u) s + eHolderSeminormOn 1 (fderiv ℝ u) s

/-- Unfolding formula for `eC11NormOn`. -/
theorem eC11NormOn_def (u : E → F) (s : Set E) :
    eC11NormOn u s =
      eSupNormOn u s + eSupNormOn (fderiv ℝ u) s + eHolderSeminormOn 1 (fderiv ℝ u) s := by
  rw [eC11NormOn]

/-- Extended `C^{2,α}` norm `‖u‖_∞ + ‖Du‖_∞ + ‖D² u‖_∞ + [D² u]_{0,α}` of `u : E → F` on `s`. -/
def eC2AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) : ℝ≥0∞ :=
  eSupNormOn u s + eSupNormOn (fderiv ℝ u) s +
    eSupNormOn (fderiv ℝ (fderiv ℝ u)) s + eHolderSeminormOn α (fderiv ℝ (fderiv ℝ u)) s

/-- Unfolding formula for `eC2AlphaNormOn`. -/
theorem eC2AlphaNormOn_def (α : ℝ≥0) (u : E → F) (s : Set E) :
    eC2AlphaNormOn α u s =
      eSupNormOn u s + eSupNormOn (fderiv ℝ u) s +
        eSupNormOn (fderiv ℝ (fderiv ℝ u)) s +
        eHolderSeminormOn α (fderiv ℝ (fderiv ℝ u)) s := by
  rw [eC2AlphaNormOn]

/-- The extended `C^{1,1}` norm on the empty set is `0`. -/
@[simp, grind =]
theorem eC11NormOn_empty (u : E → F) : eC11NormOn u ∅ = 0 := by simp [eC11NormOn_def]

/-- The extended `C^{2,α}` norm on the empty set is `0`. -/
@[simp, grind =]
theorem eC2AlphaNormOn_empty (α : ℝ≥0) (u : E → F) : eC2AlphaNormOn α u ∅ = 0 := by
  simp [eC2AlphaNormOn_def]

/-- The zero map has zero extended `C^{1,1}` norm. -/
@[simp, grind =]
theorem eC11NormOn_zero (s : Set E) : eC11NormOn (0 : E → F) s = 0 := by simp [eC11NormOn_def]

/-- The zero map has zero extended `C^{2,α}` norm. -/
@[simp, grind =]
theorem eC2AlphaNormOn_zero (α : ℝ≥0) (s : Set E) : eC2AlphaNormOn α (0 : E → F) s = 0 := by
  have h1 : fderiv ℝ (0 : E → F) = 0 := by simp
  have h2 : fderiv ℝ (0 : E → E →L[ℝ] F) = 0 := by simp
  rw [eC2AlphaNormOn_def, h1, h2, eSupNormOn_zero, eSupNormOn_zero,
    eSupNormOn_zero (F := E →L[ℝ] E →L[ℝ] F), eHolderSeminormOn_zero, add_zero, add_zero,
    add_zero]

/-- Monotonicity of `eC11NormOn` under set inclusion. -/
@[gcongr]
theorem eC11NormOn_mono {u : E → F} {s t : Set E} (hst : s ⊆ t) :
    eC11NormOn u s ≤ eC11NormOn u t :=
  add_le_add (add_le_add (eSupNormOn_mono hst) (eSupNormOn_mono hst)) (eHolderSeminormOn_mono hst)

/-- Monotonicity of `eC2AlphaNormOn` under set inclusion. -/
@[gcongr]
theorem eC2AlphaNormOn_mono {α : ℝ≥0} {u : E → F} {s t : Set E} (hst : s ⊆ t) :
    eC2AlphaNormOn α u s ≤ eC2AlphaNormOn α u t :=
  add_le_add
    (add_le_add (add_le_add (eSupNormOn_mono hst) (eSupNormOn_mono hst)) (eSupNormOn_mono hst))
    (eHolderSeminormOn_mono hst)

/-- Negation preserves `eC11NormOn`. -/
@[simp, grind =]
theorem eC11NormOn_neg (u : E → F) (s : Set E) : eC11NormOn (-u) s = eC11NormOn u s := by
  simp [eC11NormOn_def, fderiv_neg_fun]

/-- Negation preserves `eC2AlphaNormOn`. -/
@[simp, grind =]
theorem eC2AlphaNormOn_neg (α : ℝ≥0) (u : E → F) (s : Set E) :
    eC2AlphaNormOn α (-u) s = eC2AlphaNormOn α u s := by
  rw [eC2AlphaNormOn_def, eC2AlphaNormOn_def, fderiv_neg_fun, fderiv_neg_fun,
    eSupNormOn_neg u s, eSupNormOn_neg (fderiv ℝ u) s,
    eSupNormOn_neg (fderiv ℝ (fderiv ℝ u)) s, eHolderSeminormOn_neg α (fderiv ℝ (fderiv ℝ u)) s]

/-- Scalar homogeneity of `eC11NormOn` for real scalars. -/
theorem eC11NormOn_smul (c : ℝ) (u : E → F) (s : Set E) :
    eC11NormOn (c • u) s = ‖c‖ₑ * eC11NormOn u s := by
  rw [eC11NormOn_def, eC11NormOn_def, fderiv_const_smul_real c u,
    eSupNormOn_const_smul c u s, eSupNormOn_const_smul c (fderiv ℝ u) s,
    eHolderSeminormOn_const_smul 1 c (fderiv ℝ u) s, mul_add, mul_add]

/-- Scalar homogeneity of `eC2AlphaNormOn` for real scalars. -/
theorem eC2AlphaNormOn_smul (α : ℝ≥0) (c : ℝ) (u : E → F) (s : Set E) :
    eC2AlphaNormOn α (c • u) s = ‖c‖ₑ * eC2AlphaNormOn α u s := by
  let _ : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  rw [eC2AlphaNormOn_def, eC2AlphaNormOn_def, fderiv_const_smul_real c u,
    fderiv_const_smul_real c (fderiv ℝ u),
    eSupNormOn_const_smul c u s, eSupNormOn_const_smul c (fderiv ℝ u) s,
    eSupNormOn_const_smul (F := E →L[ℝ] E →L[ℝ] F) c (fderiv ℝ (fderiv ℝ u)) s,
    eHolderSeminormOn_const_smul α c (fderiv ℝ (fderiv ℝ u)) s,
    mul_add, mul_add, mul_add]

/-- Subadditivity of `eC11NormOn` for maps differentiable at every point of `s`. -/
theorem eC11NormOn_add_le {u v : E → F} {s : Set E}
    (hu : ∀ x ∈ s, DifferentiableAt ℝ u x) (hv : ∀ x ∈ s, DifferentiableAt ℝ v x) :
    eC11NormOn (u + v) s ≤ eC11NormOn u s + eC11NormOn v s := by
  have hfd : EqOn (fderiv ℝ (u + v)) (fderiv ℝ u + fderiv ℝ v) s := fun x hx ↦ by
    simpa [Pi.add_apply] using fderiv_add (hu x hx) (hv x hx)
  simp only [eC11NormOn_def]
  rw [eSupNormOn_congr hfd, eHolderSeminormOn_congr hfd]
  have hle := add_le_add
    (add_le_add (eSupNormOn_add_le u v s) (eSupNormOn_add_le (fderiv ℝ u) (fderiv ℝ v) s))
    (eHolderSeminormOn_add_le 1 (fderiv ℝ u) (fderiv ℝ v) s)
  exact hle.trans_eq (by ac_rfl)

/-- Triangle inequality for `eC11NormOn (u - v) s` for maps differentiable on `s`. -/
theorem eC11NormOn_sub_le {u v : E → F} {s : Set E}
    (hu : ∀ x ∈ s, DifferentiableAt ℝ u x) (hv : ∀ x ∈ s, DifferentiableAt ℝ v x) :
    eC11NormOn (u - v) s ≤ eC11NormOn u s + eC11NormOn v s := by
  rw [sub_eq_add_neg]
  exact (eC11NormOn_add_le hu fun x hx ↦ (hv x hx).neg).trans_eq (by simp)

/-- Subadditivity of `eC2AlphaNormOn` on an open set `s` for twice differentiable maps. -/
theorem eC2AlphaNormOn_add_le {α : ℝ≥0} {u v : E → F} {s : Set E} (hs : IsOpen s)
    (hu : DifferentiableOn ℝ u s) (hv : DifferentiableOn ℝ v s)
    (hdu : DifferentiableOn ℝ (fderiv ℝ u) s) (hdv : DifferentiableOn ℝ (fderiv ℝ v) s) :
    eC2AlphaNormOn α (u + v) s ≤ eC2AlphaNormOn α u s + eC2AlphaNormOn α v s := by
  have hfd : EqOn (fderiv ℝ (u + v)) (fderiv ℝ u + fderiv ℝ v) s := fun x hx ↦ by
    simpa [Pi.add_apply] using
      fderiv_add ((hu x hx).differentiableAt (hs.mem_nhds hx))
        ((hv x hx).differentiableAt (hs.mem_nhds hx))
  have hfd2 : EqOn (fderiv ℝ (fderiv ℝ (u + v)))
      (fderiv ℝ (fderiv ℝ u) + fderiv ℝ (fderiv ℝ v)) s := fun x hx ↦ by
    have hev : fderiv ℝ (u + v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v :=
      eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, hfd⟩
    rw [hev.fderiv_eq]
    exact fderiv_add ((hdu x hx).differentiableAt (hs.mem_nhds hx))
      ((hdv x hx).differentiableAt (hs.mem_nhds hx))
  simp only [eC2AlphaNormOn_def]
  rw [eSupNormOn_congr hfd, eSupNormOn_congr hfd2, eHolderSeminormOn_congr hfd2]
  have hle := add_le_add
    (add_le_add
      (add_le_add (eSupNormOn_add_le u v s) (eSupNormOn_add_le (fderiv ℝ u) (fderiv ℝ v) s))
      (eSupNormOn_add_le (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ v)) s))
    (eHolderSeminormOn_add_le α (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ v)) s)
  exact hle.trans_eq (by ring)

/-- Triangle inequality for `eC2AlphaNormOn α (u - v) s` on an open set `s`. -/
theorem eC2AlphaNormOn_sub_le {α : ℝ≥0} {u v : E → F} {s : Set E} (hs : IsOpen s)
    (hu : DifferentiableOn ℝ u s) (hv : DifferentiableOn ℝ v s)
    (hdu : DifferentiableOn ℝ (fderiv ℝ u) s) (hdv : DifferentiableOn ℝ (fderiv ℝ v) s) :
    eC2AlphaNormOn α (u - v) s ≤ eC2AlphaNormOn α u s + eC2AlphaNormOn α v s := by
  have hfdv : EqOn (fderiv ℝ (-v)) (-fderiv ℝ v) s := fun x _ ↦ fderiv_neg
  have hdn : DifferentiableOn ℝ (fderiv ℝ (-v)) s := hdv.neg.congr fun x hx ↦ (hfdv hx)
  rw [sub_eq_add_neg]
  exact (eC2AlphaNormOn_add_le hs hu hv.neg hdu hdn).trans_eq (by simp)

/-- Component bound: `eSupNormOn u s ≤ eC11NormOn u s`. -/
theorem eSupNormOn_le_eC11NormOn (u : E → F) (s : Set E) :
    eSupNormOn u s ≤ eC11NormOn u s := le_trans le_self_add le_self_add

/-- Component bound: `eSupNormOn (fderiv ℝ u) s ≤ eC11NormOn u s`. -/
theorem eSupNormOn_fderiv_le_eC11NormOn (u : E → F) (s : Set E) :
    eSupNormOn (fderiv ℝ u) s ≤ eC11NormOn u s := le_trans le_add_self le_self_add

/-- Component bound: `eHolderSeminormOn 1 (fderiv ℝ u) s ≤ eC11NormOn u s`. -/
theorem eHolderSeminormOn_fderiv_le_eC11NormOn (u : E → F) (s : Set E) :
    eHolderSeminormOn 1 (fderiv ℝ u) s ≤ eC11NormOn u s := le_add_self

/-- Component bound: `eSupNormOn u s ≤ eC2AlphaNormOn α u s`. -/
theorem eSupNormOn_le_eC2AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) :
    eSupNormOn u s ≤ eC2AlphaNormOn α u s := le_trans (le_trans le_self_add le_self_add) le_self_add

/-- Component bound: `eSupNormOn (fderiv ℝ u) s ≤ eC2AlphaNormOn α u s`. -/
theorem eSupNormOn_fderiv_le_eC2AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) :
    eSupNormOn (fderiv ℝ u) s ≤ eC2AlphaNormOn α u s :=
  le_trans (le_trans le_add_self le_self_add) le_self_add

/-- Component bound: `eSupNormOn (fderiv ℝ (fderiv ℝ u)) s ≤ eC2AlphaNormOn α u s`. -/
theorem eSupNormOn_fderiv_fderiv_le_eC2AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) :
    eSupNormOn (fderiv ℝ (fderiv ℝ u)) s ≤ eC2AlphaNormOn α u s := le_trans le_add_self le_self_add

/-- Component bound: `eHolderSeminormOn α (fderiv ℝ (fderiv ℝ u)) s ≤ eC2AlphaNormOn α u s`. -/
theorem eHolderSeminormOn_fderiv_fderiv_le_eC2AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) :
    eHolderSeminormOn α (fderiv ℝ (fderiv ℝ u)) s ≤ eC2AlphaNormOn α u s := le_add_self

/-- Regularity predicate expressing that `u : E → F` is differentiable at every point of `s` with
finite extended `C^{1,1}` norm on `s`. -/
@[expose] def MemC11On (u : E → F) (s : Set E) : Prop :=
  (∀ x ∈ s, DifferentiableAt ℝ u x) ∧ eC11NormOn u s < ⊤

/-- Unfolding characterization of `MemC11On`. -/
theorem memC11On_def (u : E → F) (s : Set E) :
    MemC11On u s ↔ (∀ x ∈ s, DifferentiableAt ℝ u x) ∧ eC11NormOn u s < ⊤ := Iff.rfl

/-- Componentwise finiteness and differentiability characterization of `MemC11On`. -/
theorem memC11On_iff (u : E → F) (s : Set E) :
    MemC11On u s ↔ (∀ x ∈ s, DifferentiableAt ℝ u x) ∧
      eSupNormOn u s < ⊤ ∧ eSupNormOn (fderiv ℝ u) s < ⊤ ∧
      eHolderSeminormOn 1 (fderiv ℝ u) s < ⊤ := by
  simp [memC11On_def, eC11NormOn_def, ENNReal.add_lt_top, and_assoc]

/-- Under `MemC11On u s`, `u` is differentiable at every point of `s`. -/
theorem MemC11On.differentiableAt {u : E → F} {s : Set E} (hu : MemC11On u s)
    {x : E} (hx : x ∈ s) : DifferentiableAt ℝ u x := hu.1 x hx

/-- The extended `C^{1,1}` norm of a `MemC11On` map is finite. -/
theorem MemC11On.lt_top {u : E → F} {s : Set E} (hu : MemC11On u s) : eC11NormOn u s < ⊤ := hu.2

/-- The extended `C^{1,1}` norm of a `MemC11On` map is not `⊤`. -/
theorem MemC11On.ne_top {u : E → F} {s : Set E} (hu : MemC11On u s) : eC11NormOn u s ≠ ⊤ :=
  hu.2.ne

/-- Under `MemC11On u s`, `eSupNormOn u s` is finite. -/
theorem MemC11On.eSupNormOn_lt_top {u : E → F} {s : Set E} (hu : MemC11On u s) :
    eSupNormOn u s < ⊤ :=
  (memC11On_iff u s).mp hu |>.2.1

/-- Under `MemC11On u s`, `eSupNormOn (fderiv ℝ u) s` is finite. -/
theorem MemC11On.eSupNormOn_fderiv_lt_top {u : E → F} {s : Set E} (hu : MemC11On u s) :
    eSupNormOn (fderiv ℝ u) s < ⊤ :=
  (memC11On_iff u s).mp hu |>.2.2.1

/-- Under `MemC11On u s`, `eHolderSeminormOn 1 (fderiv ℝ u) s` is finite. -/
theorem MemC11On.eHolderSeminormOn_fderiv_lt_top {u : E → F} {s : Set E} (hu : MemC11On u s) :
    eHolderSeminormOn 1 (fderiv ℝ u) s < ⊤ :=
  (memC11On_iff u s).mp hu |>.2.2.2

/-- Every map satisfies `MemC11On` on the empty set. -/
@[simp]
theorem memC11On_empty (u : E → F) : MemC11On u ∅ := by simp [memC11On_def]

/-- The zero map satisfies `MemC11On` on every set. -/
@[simp]
theorem memC11On_zero (s : Set E) : MemC11On (0 : E → F) s :=
  ⟨fun _ _ ↦ differentiableAt_const 0, by simp⟩

/-- `MemC11On` is invariant under negation. -/
@[simp]
theorem memC11On_neg_iff (u : E → F) (s : Set E) : MemC11On (-u) s ↔ MemC11On u s := by
  simp only [memC11On_def, eC11NormOn_neg]
  exact and_congr
    ⟨fun h x hx ↦ by simpa using (h x hx).neg, fun h x hx ↦ (h x hx).neg⟩ Iff.rfl

/-- Monotonicity of `MemC11On` under set inclusion. -/
theorem memC11On_mono {u : E → F} {s t : Set E} (hst : s ⊆ t) (hu : MemC11On u t) :
    MemC11On u s :=
  ⟨fun x hx ↦ hu.1 x (hst hx), lt_of_le_of_lt (eC11NormOn_mono hst) hu.2⟩

/-- Closure of `MemC11On` under real scalar multiplication. -/
theorem memC11On_smul (c : ℝ) {u : E → F} {s : Set E} (hu : MemC11On u s) :
    MemC11On (c • u) s := by
  refine ⟨fun x hx ↦ (hu.1 x hx).const_smul c, ?_⟩
  rw [eC11NormOn_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hu.2

/-- Closure of `MemC11On` under addition. -/
theorem memC11On_add {u v : E → F} {s : Set E} (hu : MemC11On u s) (hv : MemC11On v s) :
    MemC11On (u + v) s :=
  ⟨fun x hx ↦ (hu.1 x hx).add (hv.1 x hx),
    lt_of_le_of_lt (eC11NormOn_add_le hu.1 hv.1) (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)⟩

/-- Closure of `MemC11On` under subtraction. -/
theorem memC11On_sub {u v : E → F} {s : Set E} (hu : MemC11On u s) (hv : MemC11On v s) :
    MemC11On (u - v) s :=
  ⟨fun x hx ↦ (hu.1 x hx).sub (hv.1 x hx),
    lt_of_le_of_lt (eC11NormOn_sub_le hu.1 hv.1) (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)⟩

/-- Regularity predicate expressing that `u : E → F` and `fderiv ℝ u` are differentiable at
every point of `s` with finite extended `C^{2,α}` norm on `s`. -/
@[expose] def MemC2AlphaOn (α : ℝ≥0) (u : E → F) (s : Set E) : Prop :=
  (∀ x ∈ s, DifferentiableAt ℝ u x) ∧ (∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
    eC2AlphaNormOn α u s < ⊤

/-- Unfolding characterization of `MemC2AlphaOn`. -/
theorem memC2AlphaOn_def (α : ℝ≥0) (u : E → F) (s : Set E) :
    MemC2AlphaOn α u s ↔ (∀ x ∈ s, DifferentiableAt ℝ u x) ∧
      (∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ u) x) ∧ eC2AlphaNormOn α u s < ⊤ := Iff.rfl

/-- Componentwise finiteness and differentiability characterization of `MemC2AlphaOn`. -/
theorem memC2AlphaOn_iff (α : ℝ≥0) (u : E → F) (s : Set E) :
    MemC2AlphaOn α u s ↔ (∀ x ∈ s, DifferentiableAt ℝ u x) ∧
      (∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
      eSupNormOn u s < ⊤ ∧ eSupNormOn (fderiv ℝ u) s < ⊤ ∧
      eSupNormOn (fderiv ℝ (fderiv ℝ u)) s < ⊤ ∧
      eHolderSeminormOn α (fderiv ℝ (fderiv ℝ u)) s < ⊤ := by
  simp [memC2AlphaOn_def, eC2AlphaNormOn_def, ENNReal.add_lt_top, and_assoc]

/-- Under `MemC2AlphaOn α u s`, `u` is differentiable at every point of `s`. -/
theorem MemC2AlphaOn.differentiableAt {α : ℝ≥0} {u : E → F} {s : Set E}
    (hu : MemC2AlphaOn α u s) {x : E} (hx : x ∈ s) : DifferentiableAt ℝ u x := hu.1 x hx

/-- Under `MemC2AlphaOn α u s`, `fderiv ℝ u` is differentiable at every point of `s`. -/
theorem MemC2AlphaOn.differentiableAt_fderiv {α : ℝ≥0} {u : E → F} {s : Set E}
    (hu : MemC2AlphaOn α u s) {x : E} (hx : x ∈ s) : DifferentiableAt ℝ (fderiv ℝ u) x :=
  hu.2.1 x hx

/-- The extended `C^{2,α}` norm of a `MemC2AlphaOn` map is finite. -/
theorem MemC2AlphaOn.lt_top {α : ℝ≥0} {u : E → F} {s : Set E} (hu : MemC2AlphaOn α u s) :
    eC2AlphaNormOn α u s < ⊤ := hu.2.2

/-- The extended `C^{2,α}` norm of a `MemC2AlphaOn` map is not `⊤`. -/
theorem MemC2AlphaOn.ne_top {α : ℝ≥0} {u : E → F} {s : Set E} (hu : MemC2AlphaOn α u s) :
    eC2AlphaNormOn α u s ≠ ⊤ := hu.2.2.ne

/-- Under `MemC2AlphaOn α u s`, `eSupNormOn u s` is finite. -/
theorem MemC2AlphaOn.eSupNormOn_lt_top {α : ℝ≥0} {u : E → F} {s : Set E}
    (hu : MemC2AlphaOn α u s) : eSupNormOn u s < ⊤ :=
  (memC2AlphaOn_iff α u s).mp hu |>.2.2.1

/-- Under `MemC2AlphaOn α u s`, `eSupNormOn (fderiv ℝ u) s` is finite. -/
theorem MemC2AlphaOn.eSupNormOn_fderiv_lt_top {α : ℝ≥0} {u : E → F} {s : Set E}
    (hu : MemC2AlphaOn α u s) : eSupNormOn (fderiv ℝ u) s < ⊤ :=
  (memC2AlphaOn_iff α u s).mp hu |>.2.2.2.1

/-- Under `MemC2AlphaOn α u s`, `eSupNormOn (fderiv ℝ (fderiv ℝ u)) s` is finite. -/
theorem MemC2AlphaOn.eSupNormOn_fderiv_fderiv_lt_top {α : ℝ≥0} {u : E → F} {s : Set E}
    (hu : MemC2AlphaOn α u s) : eSupNormOn (fderiv ℝ (fderiv ℝ u)) s < ⊤ :=
  (memC2AlphaOn_iff α u s).mp hu |>.2.2.2.2.1

/-- Under `MemC2AlphaOn α u s`, `eHolderSeminormOn α (fderiv ℝ (fderiv ℝ u)) s` is finite. -/
theorem MemC2AlphaOn.eHolderSeminormOn_fderiv_fderiv_lt_top {α : ℝ≥0} {u : E → F} {s : Set E}
    (hu : MemC2AlphaOn α u s) : eHolderSeminormOn α (fderiv ℝ (fderiv ℝ u)) s < ⊤ :=
  (memC2AlphaOn_iff α u s).mp hu |>.2.2.2.2.2

/-- Every map satisfies `MemC2AlphaOn` on the empty set. -/
@[simp]
theorem memC2AlphaOn_empty (α : ℝ≥0) (u : E → F) : MemC2AlphaOn α u ∅ := by simp [memC2AlphaOn_def]

/-- The zero map satisfies `MemC2AlphaOn` on every set. -/
@[simp]
theorem memC2AlphaOn_zero (α : ℝ≥0) (s : Set E) : MemC2AlphaOn α (0 : E → F) s :=
  ⟨fun _ _ ↦ differentiableAt_const 0, fun _ _ ↦ by
    have : fderiv ℝ (0 : E → F) = 0 := by simp
    rw [this]; exact differentiableAt_const 0, by simp⟩

/-- `MemC2AlphaOn` is invariant under negation. -/
@[simp]
theorem memC2AlphaOn_neg_iff (α : ℝ≥0) (u : E → F) (s : Set E) :
    MemC2AlphaOn α (-u) s ↔ MemC2AlphaOn α u s := by
  simp only [memC2AlphaOn_def, eC2AlphaNormOn_neg, fderiv_neg_fun]
  refine and_congr
    ⟨fun h x hx ↦ by simpa using (h x hx).neg, fun h x hx ↦ (h x hx).neg⟩
    (and_congr
      ⟨fun h x hx ↦ by simpa using (h x hx).neg, fun h x hx ↦ (h x hx).neg⟩ Iff.rfl)

/-- Monotonicity of `MemC2AlphaOn` under set inclusion. -/
theorem memC2AlphaOn_mono {α : ℝ≥0} {u : E → F} {s t : Set E} (hst : s ⊆ t)
    (hu : MemC2AlphaOn α u t) : MemC2AlphaOn α u s :=
  ⟨fun x hx ↦ hu.1 x (hst hx), fun x hx ↦ hu.2.1 x (hst hx),
    lt_of_le_of_lt (eC2AlphaNormOn_mono hst) hu.2.2⟩

/-- Closure of `MemC2AlphaOn` under real scalar multiplication. -/
theorem memC2AlphaOn_smul {α : ℝ≥0} (c : ℝ) {u : E → F} {s : Set E} (hu : MemC2AlphaOn α u s) :
    MemC2AlphaOn α (c • u) s := by
  refine ⟨fun x hx ↦ (hu.1 x hx).const_smul c, ?_, ?_⟩
  · rw [fderiv_const_smul_real c u]
    exact fun x hx ↦ (hu.2.1 x hx).const_smul c
  · rw [eC2AlphaNormOn_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hu.2.2

/-- Closure of `MemC2AlphaOn` under addition on an open set `s`. -/
theorem memC2AlphaOn_add {α : ℝ≥0} {u v : E → F} {s : Set E} (hs : IsOpen s)
    (hu : MemC2AlphaOn α u s) (hv : MemC2AlphaOn α v s) : MemC2AlphaOn α (u + v) s :=
  have hu_d : DifferentiableOn ℝ u s := fun x hx ↦ (hu.1 x hx).differentiableWithinAt
  have hv_d : DifferentiableOn ℝ v s := fun x hx ↦ (hv.1 x hx).differentiableWithinAt
  have hdu : DifferentiableOn ℝ (fderiv ℝ u) s := fun x hx ↦ (hu.2.1 x hx).differentiableWithinAt
  have hdv : DifferentiableOn ℝ (fderiv ℝ v) s := fun x hx ↦ (hv.2.1 x hx).differentiableWithinAt
  ⟨fun x hx ↦ (hu.1 x hx).add (hv.1 x hx),
    fun x hx ↦ by
      have hcongr : fderiv ℝ (u + v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v := by
        filter_upwards [hs.mem_nhds hx] with y hy
        exact fderiv_add (hu.1 y hy) (hv.1 y hy)
      exact ((hu.2.1 x hx).add (hv.2.1 x hx)).congr_of_eventuallyEq hcongr,
    lt_of_le_of_lt (eC2AlphaNormOn_add_le hs hu_d hv_d hdu hdv)
      (ENNReal.add_lt_top.mpr ⟨hu.2.2, hv.2.2⟩)⟩

/-- Closure of `MemC2AlphaOn` under subtraction on an open set `s`. -/
theorem memC2AlphaOn_sub {α : ℝ≥0} {u v : E → F} {s : Set E} (hs : IsOpen s)
    (hu : MemC2AlphaOn α u s) (hv : MemC2AlphaOn α v s) : MemC2AlphaOn α (u - v) s :=
  have hu_d : DifferentiableOn ℝ u s := fun x hx ↦ (hu.1 x hx).differentiableWithinAt
  have hv_d : DifferentiableOn ℝ v s := fun x hx ↦ (hv.1 x hx).differentiableWithinAt
  have hdu : DifferentiableOn ℝ (fderiv ℝ u) s := fun x hx ↦ (hu.2.1 x hx).differentiableWithinAt
  have hdv : DifferentiableOn ℝ (fderiv ℝ v) s := fun x hx ↦ (hv.2.1 x hx).differentiableWithinAt
  ⟨fun x hx ↦ (hu.1 x hx).sub (hv.1 x hx),
    fun x hx ↦ by
      have hcongr : fderiv ℝ (u - v) =ᶠ[𝓝 x] fderiv ℝ u - fderiv ℝ v := by
        filter_upwards [hs.mem_nhds hx] with y hy
        exact fderiv_sub (hu.1 y hy) (hv.1 y hy)
      exact ((hu.2.1 x hx).sub (hv.2.1 x hx)).congr_of_eventuallyEq hcongr,
    lt_of_le_of_lt (eC2AlphaNormOn_sub_le hs hu_d hv_d hdu hdv)
      (ENNReal.add_lt_top.mpr ⟨hu.2.2, hv.2.2⟩)⟩

/-- Guarded real-valued `C^{1,1}` norm on `s` (pair with `MemC11On u s` to guard `toReal`). -/
def c11NormOn (u : E → F) (s : Set E) : ℝ := (eC11NormOn u s).toReal

/-- Unfolding formula for `c11NormOn`. -/
theorem c11NormOn_def (u : E → F) (s : Set E) :
    c11NormOn u s = (eC11NormOn u s).toReal := by rw [c11NormOn]

/-- The guarded real `C^{1,1}` norm on the empty set is `0`. -/
@[simp]
theorem c11NormOn_empty (u : E → F) : c11NormOn u ∅ = 0 := by simp [c11NormOn_def]

/-- The zero map has zero guarded real `C^{1,1}` norm. -/
@[simp]
theorem c11NormOn_zero (s : Set E) : c11NormOn (0 : E → F) s = 0 := by simp [c11NormOn_def]

/-- Negation preserves `c11NormOn`. -/
@[simp]
theorem c11NormOn_neg (u : E → F) (s : Set E) : c11NormOn (-u) s = c11NormOn u s := by
  simp [c11NormOn_def]

/-- Nonnegativity of `c11NormOn`. -/
theorem c11NormOn_nonneg (u : E → F) (s : Set E) : 0 ≤ c11NormOn u s := ENNReal.toReal_nonneg

/-- Coercing `c11NormOn u s` back to `ℝ≥0∞` recovers `eC11NormOn u s` under `MemC11On u s`. -/
theorem ofReal_c11NormOn_eq {u : E → F} {s : Set E} (hu : MemC11On u s) :
    ENNReal.ofReal (c11NormOn u s) = eC11NormOn u s := ENNReal.ofReal_toReal hu.ne_top

/-- Monotonicity of `c11NormOn` under set inclusion, guarded by finiteness on the larger set. -/
theorem c11NormOn_mono {u : E → F} {s t : Set E} (hst : s ⊆ t) (hu : MemC11On u t) :
    c11NormOn u s ≤ c11NormOn u t :=
  ENNReal.toReal_mono hu.ne_top (eC11NormOn_mono hst)

/-- Scalar homogeneity of `c11NormOn`. -/
theorem c11NormOn_smul (c : ℝ) (u : E → F) (s : Set E) :
    c11NormOn (c • u) s = |c| * c11NormOn u s := by
  rw [c11NormOn_def, eC11NormOn_smul, ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg c), Real.norm_eq_abs, c11NormOn_def]

/-- Subadditivity of `c11NormOn` for `MemC11On` maps on `s`. -/
theorem c11NormOn_add_le {u v : E → F} {s : Set E}
    (hu : MemC11On u s) (hv : MemC11On v s) :
    c11NormOn (u + v) s ≤ c11NormOn u s + c11NormOn v s := by
  rw [c11NormOn_def, c11NormOn_def, c11NormOn_def, ← ENNReal.toReal_add hu.ne_top hv.ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.ne_top, hv.ne_top⟩)
    (eC11NormOn_add_le hu.1 hv.1)

/-- Guarded real-valued `C^{2,α}` norm on `s` (pair with `MemC2AlphaOn α u s`). -/
def c2AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) : ℝ := (eC2AlphaNormOn α u s).toReal

/-- Unfolding formula for `c2AlphaNormOn`. -/
theorem c2AlphaNormOn_def (α : ℝ≥0) (u : E → F) (s : Set E) :
    c2AlphaNormOn α u s = (eC2AlphaNormOn α u s).toReal := by rw [c2AlphaNormOn]

/-- The guarded real `C^{2,α}` norm on the empty set is `0`. -/
@[simp]
theorem c2AlphaNormOn_empty (α : ℝ≥0) (u : E → F) : c2AlphaNormOn α u ∅ = 0 := by
  simp [c2AlphaNormOn_def]

/-- The zero map has zero guarded real `C^{2,α}` norm. -/
@[simp]
theorem c2AlphaNormOn_zero (α : ℝ≥0) (s : Set E) : c2AlphaNormOn α (0 : E → F) s = 0 := by
  simp [c2AlphaNormOn_def]

/-- Negation preserves `c2AlphaNormOn`. -/
@[simp]
theorem c2AlphaNormOn_neg (α : ℝ≥0) (u : E → F) (s : Set E) :
    c2AlphaNormOn α (-u) s = c2AlphaNormOn α u s := by
  simp [c2AlphaNormOn_def]

/-- Nonnegativity of `c2AlphaNormOn`. -/
theorem c2AlphaNormOn_nonneg (α : ℝ≥0) (u : E → F) (s : Set E) : 0 ≤ c2AlphaNormOn α u s :=
  ENNReal.toReal_nonneg

/-- Coercing `c2AlphaNormOn α u s` back to `ℝ≥0∞` recovers `eC2AlphaNormOn α u s`. -/
theorem ofReal_c2AlphaNormOn_eq {α : ℝ≥0} {u : E → F} {s : Set E} (hu : MemC2AlphaOn α u s) :
    ENNReal.ofReal (c2AlphaNormOn α u s) = eC2AlphaNormOn α u s := ENNReal.ofReal_toReal hu.ne_top

/-- Monotonicity of `c2AlphaNormOn` under set inclusion, guarded by finiteness on `t`. -/
theorem c2AlphaNormOn_mono {α : ℝ≥0} {u : E → F} {s t : Set E} (hst : s ⊆ t)
    (hu : MemC2AlphaOn α u t) : c2AlphaNormOn α u s ≤ c2AlphaNormOn α u t :=
  ENNReal.toReal_mono hu.ne_top (eC2AlphaNormOn_mono hst)

/-- Scalar homogeneity of `c2AlphaNormOn`. -/
theorem c2AlphaNormOn_smul (α : ℝ≥0) (c : ℝ) (u : E → F) (s : Set E) :
    c2AlphaNormOn α (c • u) s = |c| * c2AlphaNormOn α u s := by
  rw [c2AlphaNormOn_def, eC2AlphaNormOn_smul, ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg c), Real.norm_eq_abs, c2AlphaNormOn_def]

/-- Subadditivity of `c2AlphaNormOn` for `MemC2AlphaOn` maps on an open set `s`. -/
theorem c2AlphaNormOn_add_le {α : ℝ≥0} {u v : E → F} {s : Set E} (hs : IsOpen s)
    (hu : MemC2AlphaOn α u s) (hv : MemC2AlphaOn α v s) :
    c2AlphaNormOn α (u + v) s ≤ c2AlphaNormOn α u s + c2AlphaNormOn α v s := by
  rw [c2AlphaNormOn_def, c2AlphaNormOn_def, c2AlphaNormOn_def,
    ← ENNReal.toReal_add hu.ne_top hv.ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.ne_top, hv.ne_top⟩)
    (eC2AlphaNormOn_add_le hs (fun x hx ↦ (hu.1 x hx).differentiableWithinAt)
      (fun x hx ↦ (hv.1 x hx).differentiableWithinAt)
      (fun x hx ↦ (hu.2.1 x hx).differentiableWithinAt)
      (fun x hx ↦ (hv.2.1 x hx).differentiableWithinAt))

/-- Guarded conversion from an extended `C^{2,α}`-to-`C^{1,1}` bound to `MemC2AlphaOn` and a
real norm inequality, requiring twice differentiability on `s`. -/
theorem memC2AlphaOn_and_c2AlphaNormOn_le_of_eC2AlphaNormOn_le
    {α : ℝ≥0} {u : E → F} {s t : Set E} {C : ℝ} (hC : 0 ≤ C)
    (hu_diff : ∀ x ∈ s, DifferentiableAt ℝ u x)
    (hdu_diff : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ u) x)
    (hle : eC2AlphaNormOn α u s ≤ ENNReal.ofReal C * eC11NormOn u t) (hu : MemC11On u t) :
    MemC2AlphaOn α u s ∧ c2AlphaNormOn α u s ≤ C * c11NormOn u t := by
  have hmul : ENNReal.ofReal C * eC11NormOn u t < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2
  refine ⟨⟨hu_diff, hdu_diff, lt_of_le_of_lt hle hmul⟩, ?_⟩
  rw [c2AlphaNormOn_def, c11NormOn_def]
  calc (eC2AlphaNormOn α u s).toReal
      ≤ (ENNReal.ofReal C * eC11NormOn u t).toReal := ENNReal.toReal_mono hmul.ne hle
    _ = C * (eC11NormOn u t).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

end C11AndC2Alpha

/-! ### Mean value equivalence between `‖D² u‖_∞` and `[Du]_{0,1}` -/

section MeanValueEquivalence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On any neighborhood `s` of `x`, `‖fderiv ℝ g x‖ₑ ≤ eHolderSeminormOn 1 g s`. -/
theorem enorm_fderiv_le_eHolderSeminormOn {g : E → F} {s : Set E} {x : E} (hs : s ∈ 𝓝 x) :
    ‖fderiv ℝ g x‖ₑ ≤ eHolderSeminormOn 1 g s := by
  by_cases hfin : eHolderSeminormOn 1 g s < ⊤
  · have hlip : LipschitzOnWith (eHolderSeminormOn 1 g s).toNNReal g s :=
      holderOnWith_one.mp (holderOnWith_toNNReal_of_lt_top hfin)
    rw [← ofReal_norm, ← ENNReal.coe_toNNReal hfin.ne]
    exact (ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitzOn ℝ hs hlip)).trans
      (by rw [ENNReal.ofReal_coe_nnreal])
  · rw [not_lt_top_iff.mp hfin]; exact le_top

/-- On an open set `s`, `eSupNormOn (fderiv ℝ g) s ≤ eHolderSeminormOn 1 g s`. -/
theorem eSupNormOn_fderiv_le_eHolderSeminormOn {g : E → F} {s : Set E} (hs : IsOpen s) :
    eSupNormOn (fderiv ℝ g) s ≤ eHolderSeminormOn 1 g s :=
  eSupNormOn_le_iff.mpr fun _ hx ↦ enorm_fderiv_le_eHolderSeminormOn (hs.mem_nhds hx)

/-- On a convex set `s`, if `g` is differentiable at every point of `s`, then
`eHolderSeminormOn 1 g s ≤ eSupNormOn (fderiv ℝ g) s`. -/
theorem eHolderSeminormOn_one_le_eSupNormOn_fderiv {g : E → F} {s : Set E}
    (hs : Convex ℝ s) (hg : ∀ x ∈ s, DifferentiableAt ℝ g x) :
    eHolderSeminormOn 1 g s ≤ eSupNormOn (fderiv ℝ g) s := by
  by_cases hfin : eSupNormOn (fderiv ℝ g) s < ⊤
  · have hlip : LipschitzOnWith (eSupNormOn (fderiv ℝ g) s).toNNReal g s :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le hg (fun _ hx ↦ by
        rw [← ENNReal.coe_le_coe, ← eNorm_eq_nnNorm, ENNReal.coe_toNNReal hfin.ne]
        exact enorm_le_eSupNormOn (f := fderiv ℝ g) hx) hs
    rw [← ENNReal.coe_toNNReal hfin.ne]
    exact eHolderSeminormOn_one_le_iff_lipschitzOnWith.mpr hlip
  · rw [not_lt_top_iff.mp hfin]; exact le_top

/-- On an open convex set `s`, `‖Dg‖_∞ = [g]_{0,1}` whenever `g` is differentiable on `s`. -/
theorem eSupNormOn_fderiv_eq_eHolderSeminormOn_one {g : E → F} {s : Set E}
    (hopen : IsOpen s) (hconv : Convex ℝ s) (hg : DifferentiableOn ℝ g s) :
    eSupNormOn (fderiv ℝ g) s = eHolderSeminormOn 1 g s :=
  le_antisymm (eSupNormOn_fderiv_le_eHolderSeminormOn hopen)
    (eHolderSeminormOn_one_le_eSupNormOn_fderiv hconv fun _ hx ↦
      (hg _ hx).differentiableAt (hopen.mem_nhds hx))

/-- On an open set `s` containing `x`, `‖D² u(x)‖ₑ ≤ eHolderSeminormOn 1 (Du) s`. -/
theorem enorm_fderiv_fderiv_le_eHolderSeminormOn {u : E → F} {s : Set E} {x : E}
    (hs : IsOpen s) (hx : x ∈ s) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ₑ ≤ eHolderSeminormOn 1 (fderiv ℝ u) s :=
  enorm_fderiv_le_eHolderSeminormOn (hs.mem_nhds hx)

/-- On an open set `s`, `eSupNormOn (D² u) s ≤ eHolderSeminormOn 1 (Du) s`. -/
theorem eSupNormOn_fderiv_fderiv_le_eHolderSeminormOn {u : E → F} {s : Set E} (hs : IsOpen s) :
    eSupNormOn (fderiv ℝ (fderiv ℝ u)) s ≤ eHolderSeminormOn 1 (fderiv ℝ u) s :=
  eSupNormOn_fderiv_le_eHolderSeminormOn hs

/-- On an open set `s`, `eSupNormOn (D² u) s ≤ eC11NormOn u s`. -/
theorem eSupNormOn_fderiv_fderiv_le_eC11NormOn {u : E → F} {s : Set E} (hs : IsOpen s) :
    eSupNormOn (fderiv ℝ (fderiv ℝ u)) s ≤ eC11NormOn u s :=
  (eSupNormOn_fderiv_fderiv_le_eHolderSeminormOn hs).trans
    (eHolderSeminormOn_fderiv_le_eC11NormOn u s)

/-- On a convex set `s`, if `Du` is differentiable at every point of `s`, then
`eHolderSeminormOn 1 (Du) s ≤ eSupNormOn (D² u) s`. -/
theorem eHolderSeminormOn_le_eSupNormOn_fderiv_fderiv {u : E → F} {s : Set E}
    (hs : Convex ℝ s) (hu : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ u) x) :
    eHolderSeminormOn 1 (fderiv ℝ u) s ≤ eSupNormOn (fderiv ℝ (fderiv ℝ u)) s :=
  eHolderSeminormOn_one_le_eSupNormOn_fderiv hs hu

/-- On an open convex set `s`, `‖D² u‖_∞ = [Du]_{0,1}` whenever `Du` is differentiable on `s`. -/
theorem eSupNormOn_fderiv_fderiv_eq_eHolderSeminormOn {u : E → F} {s : Set E}
    (hopen : IsOpen s) (hconv : Convex ℝ s) (hu : DifferentiableOn ℝ (fderiv ℝ u) s) :
    eSupNormOn (fderiv ℝ (fderiv ℝ u)) s = eHolderSeminormOn 1 (fderiv ℝ u) s :=
  eSupNormOn_fderiv_eq_eHolderSeminormOn_one hopen hconv hu

/-- On an open convex set `s`, `‖D² u‖_∞ = [Du]_{0,1}` whenever `u` is `C²` on `s`. -/
theorem eSupNormOn_fderiv_fderiv_eq_eHolderSeminormOn_of_contDiffOn {u : E → F} {s : Set E}
    (hopen : IsOpen s) (hconv : Convex ℝ s) (hu : ContDiffOn ℝ 2 u s) :
    eSupNormOn (fderiv ℝ (fderiv ℝ u)) s = eHolderSeminormOn 1 (fderiv ℝ u) s :=
  eSupNormOn_fderiv_fderiv_eq_eHolderSeminormOn hopen hconv
    ((hu.fderiv_of_isOpen hopen (by norm_num)).differentiableOn one_ne_zero)

/-- Pointwise real-valued Hessian bound by `c11NormOn u s` on an open set under `MemC11On`. -/
theorem norm_fderiv_fderiv_le_c11NormOn {u : E → F} {s : Set E}
    (hu : MemC11On u s) (hs : IsOpen s) {x : E} (hx : x ∈ s) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ c11NormOn u s := by
  rw [c11NormOn_def, ← ENNReal.ofReal_le_iff_le_toReal hu.ne_top,
    ofReal_norm (fderiv ℝ (fderiv ℝ u) x)]
  exact (enorm_fderiv_fderiv_le_eHolderSeminormOn hs hx).trans
    (eHolderSeminormOn_fderiv_le_eC11NormOn u s)

/-- A `C²` map on an open neighborhood `t` of a compact convex set `s` satisfies `MemC11On u s`. -/
theorem memC11On_of_contDiffOn_isCompact {u : E → F} {s t : Set E}
    (hs : IsCompact s) (hconv : Convex ℝ s) (ht : IsOpen t) (hst : s ⊆ t)
    (hu : ContDiffOn ℝ 2 u t) : MemC11On u s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) t := hu.fderiv_of_isOpen ht (by norm_num)
  have hu_diff : ∀ x ∈ s, DifferentiableAt ℝ u x := fun x hx ↦
    ((hu.differentiableOn (by norm_num)) x (hst hx)).differentiableAt (ht.mem_nhds (hst hx))
  have hdu_diff : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx ↦
    ((h1.differentiableOn one_ne_zero) x (hst hx)).differentiableAt (ht.mem_nhds (hst hx))
  rw [memC11On_iff]
  refine ⟨hu_diff, eSupNormOn_lt_top_of_isCompact hs (hu.continuousOn.mono hst),
    eSupNormOn_lt_top_of_isCompact hs (h1.continuousOn.mono hst),
    lt_of_le_of_lt (eHolderSeminormOn_le_eSupNormOn_fderiv_fderiv hconv hdu_diff)
      (eSupNormOn_lt_top_of_isCompact hs ((h1.continuousOn_fderiv_of_isOpen ht (by norm_num)).mono
        hst))⟩

/-- A globally `C²` map satisfies `MemC11On u s` on every compact convex set `s`. -/
theorem memC11On_of_contDiff_isCompact {u : E → F} {s : Set E}
    (hs : IsCompact s) (hconv : Convex ℝ s) (hu : ContDiff ℝ 2 u) : MemC11On u s :=
  memC11On_of_contDiffOn_isCompact hs hconv isOpen_univ (subset_univ s) hu.contDiffOn

/-- A `C³` map on an open neighborhood `t` of a compact convex set `s` satisfies
`MemC2AlphaOn 1 u s`. -/
theorem memC2AlphaOn_one_of_contDiffOn_isCompact {u : E → F} {s t : Set E}
    (hs : IsCompact s) (hconv : Convex ℝ s) (ht : IsOpen t) (hst : s ⊆ t)
    (hu : ContDiffOn ℝ 3 u t) : MemC2AlphaOn 1 u s := by
  have h1 : ContDiffOn ℝ 2 (fderiv ℝ u) t := hu.fderiv_of_isOpen ht (by norm_num)
  have h2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) t := h1.fderiv_of_isOpen ht (by norm_num)
  have hu_diff : ∀ x ∈ s, DifferentiableAt ℝ u x := fun x hx ↦
    ((hu.differentiableOn (by norm_num)) x (hst hx)).differentiableAt (ht.mem_nhds (hst hx))
  have hdu_diff : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx ↦
    ((h1.differentiableOn (by norm_num)) x (hst hx)).differentiableAt (ht.mem_nhds (hst hx))
  have hd2_diff : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x := fun x hx ↦
    ((h2.differentiableOn one_ne_zero) x (hst hx)).differentiableAt (ht.mem_nhds (hst hx))
  rw [memC2AlphaOn_iff]
  refine ⟨hu_diff, hdu_diff, eSupNormOn_lt_top_of_isCompact hs (hu.continuousOn.mono hst),
    eSupNormOn_lt_top_of_isCompact hs (h1.continuousOn.mono hst),
    eSupNormOn_lt_top_of_isCompact hs (h2.continuousOn.mono hst),
    lt_of_le_of_lt (eHolderSeminormOn_one_le_eSupNormOn_fderiv hconv hd2_diff)
      (eSupNormOn_lt_top_of_isCompact hs ((h2.continuousOn_fderiv_of_isOpen ht (by norm_num)).mono
        hst))⟩

end MeanValueEquivalence

/-! ### Dyadic oscillation decay to Hölder regularity -/

section DyadicHolder

/-- Hölder exponent `-log (1 - θ) / log 2` for a dyadic decay factor `1 - θ` (`0 < θ < 1`). -/
def dyadicDecayExponent (θ : ℝ) : ℝ := -Real.log (1 - θ) / Real.log 2

/-- Unfolding formula for `dyadicDecayExponent`. -/
theorem dyadicDecayExponent_def (θ : ℝ) :
    dyadicDecayExponent θ = -Real.log (1 - θ) / Real.log 2 := by rw [dyadicDecayExponent]

/-- Positivity of `dyadicDecayExponent θ` for `0 < θ < 1`. -/
theorem dyadicDecayExponent_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    0 < dyadicDecayExponent θ :=
  div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) (Real.log_pos (by norm_num))

/-- Exact power identity `1 - θ = 2 ^ (-dyadicDecayExponent θ)` for `θ < 1`. -/
theorem one_sub_eq_two_rpow_neg_dyadicDecayExponent {θ : ℝ} (hθ₁ : θ < 1) :
    1 - θ = (2 : ℝ) ^ (-dyadicDecayExponent θ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), dyadicDecayExponent_def]
  have hexp : Real.log 2 * -(-Real.log (1 - θ) / Real.log 2) = Real.log (1 - θ) := by
    field_simp [hlog2]
  rw [hexp, Real.exp_log (by linarith)]

/-- Exact power identity `1 - θ = (1 / 2) ^ dyadicDecayExponent θ` for `θ < 1`. -/
theorem one_sub_eq_half_rpow_dyadicDecayExponent {θ : ℝ} (hθ₁ : θ < 1) :
    1 - θ = (1 / 2 : ℝ) ^ dyadicDecayExponent θ := by
  rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num),
    ← one_sub_eq_two_rpow_neg_dyadicDecayExponent hθ₁]

/-- Geometric dyadic oscillation decay implies quantitative Hölder continuity for every exponent
`0 ≤ α ≤ dyadicDecayExponent θ` on any pseudometric space. -/
theorem dist_le_of_dyadic_oscillation_decay
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} {s : Set E} {r θ M α : ℝ}
    (hr : 0 < r) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hM : 0 ≤ M)
    (hα₀ : 0 ≤ α) (hα : α ≤ dyadicDecayExponent θ)
    (hglobal : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ M)
    (hdyadic : ∀ y ∈ s, ∀ k : ℕ, ∀ x ∈ s, x ∈ Metric.ball y (r * (1 / 2 : ℝ) ^ k) →
      dist (f x) (f y) ≤ M * (1 - θ) ^ k)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ M * (2 / r) ^ α * dist x y ^ α := by
  set d := dist x y with hd_def
  by_cases hd0 : d = 0
  · have htend : Tendsto (fun k : ℕ ↦ M * (1 - θ) ^ k) atTop (𝓝 (M * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_mul M
    have hle0 : dist (f x) (f y) ≤ 0 := by
      simpa using ge_of_tendsto' htend fun k ↦
        hdyadic y hy k x hx (by rw [Metric.mem_ball, ← hd_def, hd0]; positivity)
    rw [le_antisymm hle0 dist_nonneg]; positivity
  · have hd_pos : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    by_cases hdr : r ≤ d
    · have h1 : 1 ≤ (2 / r) * d := by rw [div_mul_eq_mul_div, one_le_div hr]; linarith
      have hrpow : (1 : ℝ) ≤ (2 / r) ^ α * d ^ α := by
        rw [← Real.mul_rpow (by positivity) hd_pos.le]; exact Real.one_le_rpow h1 hα₀
      calc dist (f x) (f y) ≤ M := hglobal x hx y hy
        _ ≤ M * ((2 / r) ^ α * d ^ α) := le_mul_of_one_le_right hM hrpow
        _ = M * (2 / r) ^ α * d ^ α := (mul_assoc _ _ _).symm
    · push Not at hdr
      have hex : ∃ m : ℕ, r * (1 / 2 : ℝ) ^ m ≤ d := by
        have ht : Tendsto (fun m : ℕ ↦ r * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
          have ht0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa using ht0.const_mul r
        obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hd_pos)).exists; exact ⟨m, hm.le⟩
      classical
      let m := Nat.find hex
      have hm_spec : r * (1 / 2 : ℝ) ^ m ≤ d := Nat.find_spec hex
      have hm_pos : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero, mul_one] at hm_spec; linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos
      have hlt : d < r * (1 / 2 : ℝ) ^ k := by
        have hnot : ¬ r * (1 / 2 : ℝ) ^ k ≤ d := Nat.find_min hex (by omega)
        linarith
      have hk_le : (1 / 2 : ℝ) ^ k ≤ (2 / r) * d := by
        rw [hk] at hm_spec
        have h2 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by ring
        rw [h2] at hm_spec
        have h3 : (1 / 2 : ℝ) ^ k ≤ 2 * d / r := (le_div_iff₀ hr).mpr (by linarith)
        linarith [show 2 * d / r = (2 / r) * d by ring]
      have hpow_le : (1 - θ) ^ k ≤ (2 / r) ^ α * d ^ α := by
        have hpow_eq : (1 - θ) ^ k = ((1 / 2 : ℝ) ^ k) ^ dyadicDecayExponent θ := by
          rw [one_sub_eq_half_rpow_dyadicDecayExponent hθ₁,
            ← Real.rpow_natCast ((1 / 2 : ℝ) ^ dyadicDecayExponent θ) k,
            ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
        rw [hpow_eq]
        exact (Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num)) hα).trans
          ((Real.rpow_le_rpow (by positivity) hk_le hα₀).trans_eq
            (Real.mul_rpow (by positivity) hd_pos.le))
      calc dist (f x) (f y) ≤ M * (1 - θ) ^ k :=
            hdyadic y hy k x hx (Metric.mem_ball.mpr hlt)
        _ ≤ M * ((2 / r) ^ α * d ^ α) := mul_le_mul_of_nonneg_left hpow_le hM
        _ = M * (2 / r) ^ α * d ^ α := (mul_assoc _ _ _).symm

/-- Dyadic oscillation decay directly bounds `eHolderSeminormOn α f s`. -/
theorem eHolderSeminormOn_le_of_dyadic_oscillation_decay
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} {s : Set E} {r θ M : ℝ} {α : ℝ≥0}
    (hr : 0 < r) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hM : 0 ≤ M)
    (hα : (α : ℝ) ≤ dyadicDecayExponent θ)
    (hglobal : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ M)
    (hdyadic : ∀ y ∈ s, ∀ k : ℕ, ∀ x ∈ s, x ∈ Metric.ball y (r * (1 / 2 : ℝ) ^ k) →
      dist (f x) (f y) ≤ M * (1 - θ) ^ k) :
    eHolderSeminormOn α f s ≤ ENNReal.ofReal (M * (2 / r) ^ (α : ℝ)) :=
  eHolderSeminormOn_le_of_le_mul_rpow (by positivity) fun _ hx _ hy ↦
    dist_le_of_dyadic_oscillation_decay hr hθ₀ hθ₁ hM α.coe_nonneg hα hglobal hdyadic hx hy

end DyadicHolder

/-! ### Private non-vacuity and sharpness checks -/

section

private lemma fderiv_half_sq (x : ℝ) :
    fderiv ℝ (fun y : ℝ ↦ y ^ 2 / 2) x = x • ContinuousLinearMap.id ℝ ℝ := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h1.div_const 2
  ext; simp [hd.hasFDerivAt.fderiv]

private lemma fderiv_fderiv_half_sq (x : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : ℝ ↦ y ^ 2 / 2)) x =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) := by
  have hfun : fderiv ℝ (fun y : ℝ ↦ y ^ 2 / 2) = fun y : ℝ ↦ y • ContinuousLinearMap.id ℝ ℝ :=
    funext fderiv_half_sq
  have hlin : (fun y : ℝ ↦ y • ContinuousLinearMap.id ℝ ℝ) =
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) := by ext y; simp
  rw [hfun, hlin, ContinuousLinearMap.fderiv]

private lemma eSupNormOn_inv_ball_eq_top :
    eSupNormOn (fun x : ℝ ↦ x⁻¹) (Metric.ball (0 : ℝ) 1) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
  set x : ℝ := ((c : ℝ) + 2)⁻¹
  have hx_mem : x ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith [c.coe_nonneg])
  have hle : (c : ℝ≥0∞) ≤ ‖x⁻¹‖ₑ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_inv, Real.norm_of_nonneg (by linarith [c.coe_nonneg])]; linarith
  exact hle.trans (enorm_le_eSupNormOn (f := fun y : ℝ ↦ y⁻¹) hx_mem)

example :
    MemC11On (fun x : ℝ ↦ x ^ 2 / 2) (Metric.ball (0 : ℝ) 1) ∧
      0 < c11NormOn (fun x : ℝ ↦ x ^ 2 / 2) (Metric.ball (0 : ℝ) 1) := by
  have h11 : MemC11On (fun x : ℝ ↦ x ^ 2 / 2) (Metric.ball (0 : ℝ) 1) :=
    memC11On_mono Metric.ball_subset_closedBall
      (memC11On_of_contDiff_isCompact (isCompact_closedBall 0 1) (convex_closedBall 0 1)
        (((contDiff_id : ContDiff ℝ 2 (id : ℝ → ℝ)).pow 2).div_const 2))
  have hhalf : (1 / 2 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq]; norm_num
  have hlow : (0 : ℝ≥0∞) < eC11NormOn (fun x : ℝ ↦ x ^ 2 / 2) (Metric.ball (0 : ℝ) 1) :=
    lt_of_lt_of_le (by simp only [eNorm_pos, ne_eq]; norm_num)
      ((enorm_le_eSupNormOn hhalf).trans (eSupNormOn_le_eC11NormOn _ _))
  exact ⟨h11, ENNReal.toReal_pos hlow.ne' h11.ne_top⟩

example (α : ℝ≥0) :
    MemC2AlphaOn α (fun x : ℝ ↦ x ^ 2 / 2) (Metric.ball (0 : ℝ) 1) ∧
      0 < c2AlphaNormOn α (fun x : ℝ ↦ x ^ 2 / 2) (Metric.ball (0 : ℝ) 1) := by
  have h11 : MemC11On (fun x : ℝ ↦ x ^ 2 / 2) (Metric.ball (0 : ℝ) 1) :=
    memC11On_mono Metric.ball_subset_closedBall
      (memC11On_of_contDiff_isCompact (isCompact_closedBall 0 1) (convex_closedBall 0 1)
        (((contDiff_id : ContDiff ℝ 2 (id : ℝ → ℝ)).pow 2).div_const 2))
  have hconst : fderiv ℝ (fderiv ℝ (fun y : ℝ ↦ y ^ 2 / 2)) =
      fun _ ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) := funext fderiv_fderiv_half_sq
  have h2a : MemC2AlphaOn α (fun x : ℝ ↦ x ^ 2 / 2) (Metric.ball (0 : ℝ) 1) := by
    rw [memC2AlphaOn_iff]
    exact ⟨fun x hx ↦ h11.differentiableAt hx,
      fun x _ ↦ by
        rw [funext fderiv_half_sq]
        exact (differentiableAt_id.smul_const _),
      h11.eSupNormOn_lt_top, h11.eSupNormOn_fderiv_lt_top,
      by rw [hconst]; exact lt_of_le_of_lt (eSupNormOn_const_le _ _) eNorm_lt_top,
      by rw [hconst, eHolderSeminormOn_const]; exact ENNReal.zero_lt_top⟩
  have hhalf : (1 / 2 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq]; norm_num
  have hlow : (0 : ℝ≥0∞) < eC2AlphaNormOn α (fun x : ℝ ↦ x ^ 2 / 2) (Metric.ball (0 : ℝ) 1) :=
    lt_of_lt_of_le (by simp only [eNorm_pos, ne_eq]; norm_num)
      ((enorm_le_eSupNormOn hhalf).trans (eSupNormOn_le_eC2AlphaNormOn α _ _))
  exact ⟨h2a, ENNReal.toReal_pos hlow.ne' h2a.ne_top⟩

example (α : ℝ≥0) :
    ¬ MemC11On (fun x : ℝ ↦ x ^ 2) Set.univ ∧
      ¬ MemC11On (fun x : ℝ ↦ x⁻¹) (Metric.ball (0 : ℝ) 1) ∧
      ¬ MemC2AlphaOn α (fun x : ℝ ↦ x⁻¹) (Metric.ball (0 : ℝ) 1) := by
  have hsq : eSupNormOn (fun x : ℝ ↦ x ^ 2) Set.univ = ⊤ :=
    ENNReal.eq_top_of_forall_nnreal_le fun c ↦ by
      have hle : (c : ℝ≥0∞) ≤ ‖((c : ℝ) + 1) ^ 2‖ₑ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [c.coe_nonneg]
      exact hle.trans (enorm_le_eSupNormOn (f := fun x : ℝ ↦ x ^ 2) (Set.mem_univ _))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := lt_of_le_of_lt (eSupNormOn_le_eC11NormOn _ _) h.lt_top
    simp [hsq] at this
  · have := lt_of_le_of_lt (eSupNormOn_le_eC11NormOn _ _) h.lt_top
    simp [eSupNormOn_inv_ball_eq_top] at this
  · have := lt_of_le_of_lt (eSupNormOn_le_eC2AlphaNormOn α _ _) h.lt_top
    simp [eSupNormOn_inv_ball_eq_top] at this

end

end PaperLib.PDE
