/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
public import TauCeti.Analysis.Calculus.DifferentialForm.Plane

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Normed-Space Cartan Calculus for Differential Forms

Extends `TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv` with algebraic rules, locality,
scalar-function Leibniz laws, smoothness propagation, and the fundamental commutator identities
of Cartan calculus on arbitrary normed spaces (with no finite-dimensionality hypothesis):

1. **Algebraic operations & locality**: zero, negation, subtraction, and scalar rules for
   `TauCeti.lieDerivFormWithin` and `TauCeti.lieDerivForm`, closed-form simplification
   `L_V ω = d(ι_V ω)`, and `Filter.EventuallyEq` congruence.
2. **Function-scalar Leibniz rules**: `L_V (c • ω) = c • L_V ω + (dc V) • ω` in every degree,
   and `L_{c • V} ω = c • L_V ω + dc ∧ (ι_V ω)` in positive degrees (and `c • L_V ω` in degree
   `0`).
3. **Regularity**: `C^p` forms and `C^q` vector fields have `C^r` Lie derivative whenever
   `r + 1 ≤ p` and `r + 1 ≤ q`.
4. **Cartan calculus identities**:
   - Derivation law `[L_V, ι_W] = ι_{[V, W]}` (`ExteriorCalculus.lieDerivFormWithin_curryLeft`,
     `ExteriorCalculus.lieDerivForm_curryLeft`).
   - Commutativity with `d`, `[d, L_V] = 0` (`ExteriorCalculus.extDerivWithin_lieDerivFormWithin`,
     `ExteriorCalculus.extDeriv_lieDerivForm`).
   - Lie-derivative commutator `[L_V, L_W] = L_{[V, W]}`
     (`ExteriorCalculus.lieDerivFormWithin_lieDerivFormWithin_sub`,
     `ExteriorCalculus.lieDerivForm_lieDerivForm_sub`).

## Main declarations

* `ExteriorCalculus.lieDerivFormWithin_smul_left`, `ExteriorCalculus.lieDerivForm_smul_left`,
  `ExteriorCalculus.lieDerivFormWithin_sub`, `ExteriorCalculus.lieDerivForm_sub`.
* `ExteriorCalculus.lieDerivFormWithin_congr_of_eventuallyEq`,
  `ExteriorCalculus.lieDerivForm_congr_of_eventuallyEq`.
* `ExteriorCalculus.lieDerivFormWithin_fun_smul`, `ExteriorCalculus.lieDerivForm_fun_smul`,
  `ExteriorCalculus.lieDerivFormWithin_smul_vectorField`,
  `ExteriorCalculus.lieDerivForm_smul_vectorField`.
* `ExteriorCalculus.contDiffWithinAt_lieDerivFormWithin`,
  `ExteriorCalculus.contDiffAt_lieDerivForm`, `ExteriorCalculus.contDiff_lieDerivForm`.
* `ExteriorCalculus.lieDerivFormWithin_curryLeft`, `ExteriorCalculus.lieDerivForm_curryLeft`,
  `ExteriorCalculus.extDerivWithin_lieDerivFormWithin`, `ExteriorCalculus.extDeriv_lieDerivForm`,
  `ExteriorCalculus.lieDerivFormWithin_lieDerivFormWithin_sub`,
  `ExteriorCalculus.lieDerivForm_lieDerivForm_sub`.
* `ExteriorCalculus.cartan_plane_commutator_witness`,
  `ExteriorCalculus.cartan_plane_extDeriv_witness`: nontrivial witnesses on `ℝ × ℝ`.
-/

@[expose] public section

noncomputable section

open ContinuousAlternatingMap Filter Set VectorField
open scoped Topology

namespace ExteriorCalculus

open TauCeti

section Algebraic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {V W : E → E} {s : Set E} {x : E}

/-- The Lie derivative within a set along the zero vector field vanishes. -/
@[scoped simp]
theorem lieDerivFormWithin_zero_left (ω : E → E [⋀^Fin k]→L[𝕜] F) (s : Set E) (x : E) :
    lieDerivFormWithin (0 : E → E) ω s x = 0 := by
  simp [lieDerivFormWithin_def]

/-- The Lie derivative along the zero vector field vanishes. -/
@[scoped simp]
theorem lieDerivForm_zero_left (ω : E → E [⋀^Fin k]→L[𝕜] F) :
    lieDerivForm (0 : E → E) ω = 0 := by
  ext x v
  simp [lieDerivForm_apply]

/-- Negating the vector field negates the Lie derivative within a set at a point of unique
differentiability. -/
theorem lieDerivFormWithin_neg_left (ω : E → E [⋀^Fin k]→L[𝕜] F)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    lieDerivFormWithin (-V) ω s x = -lieDerivFormWithin V ω s x := by
  simp only [lieDerivFormWithin_def, Pi.neg_apply, fderivWithin_neg hs, map_neg]
  abel

/-- Negating the vector field negates the Lie derivative. -/
@[scoped simp]
theorem lieDerivForm_neg_left (V : E → E) (ω : E → E [⋀^Fin k]→L[𝕜] F) :
    lieDerivForm (-V) ω = -lieDerivForm V ω := by
  ext x : 1
  simpa only [lieDerivFormWithin_univ, Pi.neg_apply] using
    lieDerivFormWithin_neg_left ω uniqueDiffWithinAt_univ

/-- The Lie derivative within a set is subtractive in differentiable vector fields at a point of
unique differentiability. -/
theorem lieDerivFormWithin_sub_left (ω : E → E [⋀^Fin k]→L[𝕜] F)
    (hs : UniqueDiffWithinAt 𝕜 s x) (hV : DifferentiableWithinAt 𝕜 V s x)
    (hW : DifferentiableWithinAt 𝕜 W s x) :
    lieDerivFormWithin (V - W) ω s x =
      lieDerivFormWithin V ω s x - lieDerivFormWithin W ω s x := by
  rw [sub_eq_add_neg, lieDerivFormWithin_add_left ω hs hV hW.neg,
    lieDerivFormWithin_neg_left ω hs, sub_eq_add_neg]

/-- The Lie derivative is subtractive in differentiable vector fields. -/
theorem lieDerivForm_sub_left (ω : E → E [⋀^Fin k]→L[𝕜] F)
    (hV : DifferentiableAt 𝕜 V x) (hW : DifferentiableAt 𝕜 W x) :
    lieDerivForm (V - W) ω x = lieDerivForm V ω x - lieDerivForm W ω x := by
  simpa only [lieDerivFormWithin_univ] using
    lieDerivFormWithin_sub_left ω uniqueDiffWithinAt_univ hV.differentiableWithinAt
      hW.differentiableWithinAt

/-- Scaling the vector field by a constant commutes with the Lie derivative within a set at a point
of unique differentiability. -/
@[scoped simp]
theorem lieDerivFormWithin_smul_left (c : 𝕜) (V : E → E) (ω : E → E [⋀^Fin k]→L[𝕜] F)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    lieDerivFormWithin (c • V) ω s x = c • lieDerivFormWithin V ω s x := by
  simp only [lieDerivFormWithin_def, Pi.smul_apply, map_smul, fderivWithin_const_smul_field c hs,
    smul_add]

/-- Scaling the vector field by a constant commutes with the Lie derivative. -/
@[scoped simp]
theorem lieDerivForm_smul_left (c : 𝕜) (V : E → E) (ω : E → E [⋀^Fin k]→L[𝕜] F) :
    lieDerivForm (c • V) ω = c • lieDerivForm V ω := by
  ext x : 1
  simpa only [lieDerivFormWithin_univ, Pi.smul_apply] using
    lieDerivFormWithin_smul_left c V ω uniqueDiffWithinAt_univ

/-- Negating the differential form negates its Lie derivative within a set at a point of unique
differentiability. -/
theorem lieDerivFormWithin_neg (ω : E → E [⋀^Fin k]→L[𝕜] F)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    lieDerivFormWithin V (-ω) s x = -lieDerivFormWithin V ω s x := by
  simpa only [neg_one_smul] using lieDerivFormWithin_smul (-1 : 𝕜) ω hs

/-- Negating the differential form negates its Lie derivative. -/
@[scoped simp]
theorem lieDerivForm_neg (V : E → E) (ω : E → E [⋀^Fin k]→L[𝕜] F) :
    lieDerivForm V (-ω) = -lieDerivForm V ω := by
  ext x : 1
  simpa only [lieDerivFormWithin_univ, Pi.neg_apply] using
    lieDerivFormWithin_neg (V := V) ω uniqueDiffWithinAt_univ

/-- The Lie derivative within a set is subtractive in differentiable forms at a point of unique
differentiability. -/
theorem lieDerivFormWithin_sub {ω η : E → E [⋀^Fin k]→L[𝕜] F}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hω : DifferentiableWithinAt 𝕜 ω s x)
    (hη : DifferentiableWithinAt 𝕜 η s x) :
    lieDerivFormWithin V (ω - η) s x =
      lieDerivFormWithin V ω s x - lieDerivFormWithin V η s x := by
  rw [sub_eq_add_neg, lieDerivFormWithin_add hs hω hη.neg, lieDerivFormWithin_neg η hs,
    sub_eq_add_neg]

/-- The Lie derivative is subtractive in differentiable forms. -/
theorem lieDerivForm_sub {ω η : E → E [⋀^Fin k]→L[𝕜] F}
    (hω : DifferentiableAt 𝕜 ω x) (hη : DifferentiableAt 𝕜 η x) :
    lieDerivForm V (ω - η) x = lieDerivForm V ω x - lieDerivForm V η x := by
  simpa only [lieDerivFormWithin_univ] using
    lieDerivFormWithin_sub (V := V) uniqueDiffWithinAt_univ hω.differentiableWithinAt
      hη.differentiableWithinAt

/-- On a positive-degree form whose exterior derivative within `s` vanishes at `x`, Cartan's
formula reduces to `L_V ω = d(ι_V ω)`. -/
theorem lieDerivFormWithin_eq_extDerivWithin_curryLeft_of_extDerivWithin_eq_zero
    {ω : E → E [⋀^Fin (k + 1)]→L[𝕜] F} (hω : DifferentiableWithinAt 𝕜 ω s x)
    (hV : DifferentiableWithinAt 𝕜 V s x) (hs : UniqueDiffWithinAt 𝕜 s x)
    (hdω : extDerivWithin ω s x = 0) :
    lieDerivFormWithin V ω s x = extDerivWithin (fun y ↦ (ω y).curryLeft (V y)) s x := by
  rw [lieDerivFormWithin_eq_curryLeft_extDerivWithin_add hω hV hs, hdω, curryLeft_zero,
    _root_.zero_apply, zero_add]

/-- On a positive-degree form whose exterior derivative vanishes at `x`, Cartan's formula reduces
to `L_V ω = d(ι_V ω)`. -/
theorem lieDerivForm_eq_extDeriv_curryLeft_of_extDeriv_eq_zero
    {ω : E → E [⋀^Fin (k + 1)]→L[𝕜] F} (hω : DifferentiableAt 𝕜 ω x)
    (hV : DifferentiableAt 𝕜 V x) (hdω : extDeriv ω x = 0) :
    lieDerivForm V ω x = extDeriv (fun y ↦ (ω y).curryLeft (V y)) x := by
  rw [lieDerivForm_eq_curryLeft_extDeriv_add hω hV, hdω, curryLeft_zero,
    _root_.zero_apply, zero_add]

end Algebraic

section LocalityAndLeibniz

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {V V' : E → E} {ω ω' : E → E [⋀^Fin k]→L[𝕜] F} {s : Set E} {x : E}

/-- Locality of `lieDerivFormWithin`: if `V, V'` and `ω, ω'` agree near `x` within `s` and at `x`,
then their Lie derivatives within `s` coincide at `x`. -/
theorem lieDerivFormWithin_congr_of_eventuallyEq (hV : V =ᶠ[𝓝[s] x] V') (hVx : V x = V' x)
    (hω : ω =ᶠ[𝓝[s] x] ω') (hωx : ω x = ω' x) :
    lieDerivFormWithin V ω s x = lieDerivFormWithin V' ω' s x := by
  simp only [lieDerivFormWithin_def, hV.fderivWithin_eq hVx, hω.fderivWithin_eq hωx, hVx, hωx]

/-- Locality of `lieDerivForm`: if `V, V'` and `ω, ω'` agree on a neighborhood of `x`, then their
Lie derivatives agree at `x`. -/
theorem lieDerivForm_congr_of_eventuallyEq (hV : V =ᶠ[𝓝 x] V') (hω : ω =ᶠ[𝓝 x] ω') :
    lieDerivForm V ω x = lieDerivForm V' ω' x := by
  have hVx : V x = V' x := hV.eq_of_nhds
  have hωx : ω x = ω' x := hω.eq_of_nhds
  simp only [← lieDerivFormWithin_univ, ← nhdsWithin_univ] at hV hω ⊢
  exact lieDerivFormWithin_congr_of_eventuallyEq hV hVx hω hωx

/-- Function-scalar Leibniz rule within a set: `L_V (c • ω) = c • L_V ω + (dc V) • ω`. -/
theorem lieDerivFormWithin_fun_smul {c : E → 𝕜} (hs : UniqueDiffWithinAt 𝕜 s x)
    (hc : DifferentiableWithinAt 𝕜 c s x) (hω : DifferentiableWithinAt 𝕜 ω s x) :
    lieDerivFormWithin V (c • ω) s x =
      c x • lieDerivFormWithin V ω s x + fderivWithin 𝕜 c s x (V x) • ω x := by
  ext v
  simp only [lieDerivFormWithin_apply, fderivWithin_smul hs hc hω, Pi.smul_apply',
    _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_add,
    Finset.smul_sum]
  abel

/-- Function-scalar Leibniz rule: `L_V (c • ω) = c • L_V ω + (dc V) • ω`. -/
theorem lieDerivForm_fun_smul {c : E → 𝕜} (hc : DifferentiableAt 𝕜 c x)
    (hω : DifferentiableAt 𝕜 ω x) :
    lieDerivForm V (c • ω) x = c x • lieDerivForm V ω x + fderiv 𝕜 c x (V x) • ω x := by
  simpa only [lieDerivFormWithin_univ, fderivWithin_univ] using
    lieDerivFormWithin_fun_smul uniqueDiffWithinAt_univ hc.differentiableWithinAt
      hω.differentiableWithinAt

/-- Multiplication of the vector field by a scalar function on a `0`-form satisfies
`L_{c • V} ω = c • L_V ω`. -/
theorem lieDerivFormWithin_smul_vectorField_zero {c : E → 𝕜}
    (ω : E → E [⋀^Fin 0]→L[𝕜] F) :
    lieDerivFormWithin (c • V) ω s x = c x • lieDerivFormWithin V ω s x := by
  simp only [lieDerivFormWithin_eq_curryLeft_extDerivWithin, Pi.smul_apply', map_smul]

/-- Global `0`-form rule `L_{c • V} ω = c • L_V ω`. -/
theorem lieDerivForm_smul_vectorField_zero {c : E → 𝕜} (ω : E → E [⋀^Fin 0]→L[𝕜] F) :
    lieDerivForm (c • V) ω x = c x • lieDerivForm V ω x := by
  simpa only [lieDerivFormWithin_univ] using
    lieDerivFormWithin_smul_vectorField_zero (c := c) (V := V) ω (s := univ) (x := x)

/-- Multiplication of the vector field by a scalar function on a `(k + 1)`-form within a set
satisfies `L_{c • V} ω = c • L_V ω + dc ∧ (ι_V ω)`. -/
theorem lieDerivFormWithin_smul_vectorField {c : E → 𝕜}
    (ω : E → E [⋀^Fin (k + 1)]→L[𝕜] F) (hs : UniqueDiffWithinAt 𝕜 s x)
    (hc : DifferentiableWithinAt 𝕜 c s x) (hV : DifferentiableWithinAt 𝕜 V s x) :
    lieDerivFormWithin (c • V) ω s x =
      c x • lieDerivFormWithin V ω s x +
        alternatizeUncurryFin ((fderivWithin 𝕜 c s x).smulRight ((ω x).curryLeft (V x))) := by
  ext v
  simp only [lieDerivFormWithin_apply, Pi.smul_apply', fderivWithin_smul hs hc hV,
    _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, map_smul,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_add,
    Finset.smul_sum]
  simp_rw [(ω x).map_update_add, (ω x).map_update_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [← add_assoc]
  congr 1
  rw [alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hupd : Function.update v i (V x) = i.insertNth (V x) (i.removeNth v) := by
    funext j
    cases j using i.succAboveCases <;> simp [Fin.removeNth]
  rw [hupd, (ω x).map_insertNth i (V x) (i.removeNth v)]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    curryLeft_apply_apply]
  rw [smul_comm]

/-- Multiplication of the vector field by a scalar function on a `(k + 1)`-form satisfies
`L_{c • V} ω = c • L_V ω + dc ∧ (ι_V ω)`. -/
theorem lieDerivForm_smul_vectorField {c : E → 𝕜}
    (ω : E → E [⋀^Fin (k + 1)]→L[𝕜] F) (hc : DifferentiableAt 𝕜 c x)
    (hV : DifferentiableAt 𝕜 V x) :
    lieDerivForm (c • V) ω x =
      c x • lieDerivForm V ω x +
        alternatizeUncurryFin ((fderiv 𝕜 c x).smulRight ((ω x).curryLeft (V x))) := by
  simpa only [lieDerivFormWithin_univ, fderivWithin_univ] using
    lieDerivFormWithin_smul_vectorField (V := V) ω uniqueDiffWithinAt_univ
      hc.differentiableWithinAt hV.differentiableWithinAt

end LocalityAndLeibniz

section Regularity

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {r p q : WithTop ℕ∞} {V : E → E} {ω : E → E [⋀^Fin k]→L[𝕜] F} {s : Set E} {x : E}

/-- If `ω` is `C^p` and `V` is `C^q` within a unique-differentiability set `s` at `x ∈ s`, then
`lieDerivFormWithin V ω s` is `C^r` within `s` at `x` whenever `r + 1 ≤ p` and `r + 1 ≤ q`. -/
theorem contDiffWithinAt_lieDerivFormWithin (hω : ContDiffWithinAt 𝕜 p ω s x)
    (hV : ContDiffWithinAt 𝕜 q V s x) (hs : UniqueDiffOn 𝕜 s)
    (hrp : r + 1 ≤ p) (hrq : r + 1 ≤ q) (hx : x ∈ s) :
    ContDiffWithinAt 𝕜 r (lieDerivFormWithin V ω s) s x := by
  have hrp' : r ≤ p := le_self_add.trans hrp
  have hrq' : r ≤ q := le_self_add.trans hrq
  have hdω : ContDiffWithinAt 𝕜 r (fun y ↦ fderivWithin 𝕜 ω s y (V y)) s x :=
    (hω.fderivWithin_right hs hrp hx).clm_apply (hV.of_le hrq')
  cases k with
  | zero =>
    have hfun : lieDerivFormWithin V ω s = fun y ↦ (extDerivWithin ω s y).curryLeft (V y) :=
      funext (lieDerivFormWithin_eq_curryLeft_extDerivWithin V ω s)
    rw [hfun]
    let L := (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := 0)).toContinuousLinearMap
    exact (L.contDiff.comp_contDiffWithinAt
      (contDiffWithinAt_extDerivWithin hω hs hrp hx)).clm_apply (hV.of_le hrq')
  | succ m =>
    let L := (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := m)).toContinuousLinearMap
    have hcur : ContDiffWithinAt 𝕜 r (fun y ↦ (ω y).curryLeft ∘L fderivWithin 𝕜 V s y) s x :=
      (L.contDiff.comp_contDiffWithinAt (hω.of_le hrp')).clm_comp
        (hV.fderivWithin_right hs hrq hx)
    have halt : ContDiffWithinAt 𝕜 r
        (fun y ↦ alternatizeUncurryFin ((ω y).curryLeft ∘L fderivWithin 𝕜 V s y)) s x := by
      simpa +unfoldPartialApp only [Function.comp_def, alternatizeUncurryFinCLM_apply] using
        (alternatizeUncurryFinCLM (n := m) 𝕜 E F).contDiff.comp_contDiffWithinAt hcur
    have hfun : lieDerivFormWithin V ω s = fun y ↦ fderivWithin 𝕜 ω s y (V y) +
        alternatizeUncurryFin ((ω y).curryLeft ∘L fderivWithin 𝕜 V s y) := by
      funext y
      rw [lieDerivFormWithin_def, fderivCompContinuousLinearMap_eq_alternatizeUncurryFin]
      rfl
    rw [hfun]
    exact hdω.add halt

/-- On a unique-differentiability set `s`, `lieDerivFormWithin V ω s` is `C^r` on `s` whenever
`ω` is `C^p` and `V` is `C^q` on `s` with `r + 1 ≤ p` and `r + 1 ≤ q`. -/
theorem contDiffOn_lieDerivFormWithin (hω : ContDiffOn 𝕜 p ω s) (hV : ContDiffOn 𝕜 q V s)
    (hs : UniqueDiffOn 𝕜 s) (hrp : r + 1 ≤ p) (hrq : r + 1 ≤ q) :
    ContDiffOn 𝕜 r (lieDerivFormWithin V ω s) s :=
  fun _ hx ↦ contDiffWithinAt_lieDerivFormWithin (hω _ hx) (hV _ hx) hs hrp hrq hx

/-- At a point, `lieDerivForm V ω` is `C^r` whenever `ω` is `C^p` and `V` is `C^q` at the point
with `r + 1 ≤ p` and `r + 1 ≤ q`. -/
theorem contDiffAt_lieDerivForm (hω : ContDiffAt 𝕜 p ω x) (hV : ContDiffAt 𝕜 q V x)
    (hrp : r + 1 ≤ p) (hrq : r + 1 ≤ q) :
    ContDiffAt 𝕜 r (lieDerivForm V ω) x := by
  rw [← contDiffWithinAt_univ] at hω hV ⊢
  simpa only [lieDerivFormWithin_univ] using
    contDiffWithinAt_lieDerivFormWithin hω hV uniqueDiffOn_univ hrp hrq (mem_univ x)

/-- On an open set, `lieDerivForm V ω` is `C^r` whenever `ω` is `C^p` and `V` is `C^q` on that
set with `r + 1 ≤ p` and `r + 1 ≤ q`. -/
theorem contDiffOn_lieDerivForm (hω : ContDiffOn 𝕜 p ω s) (hV : ContDiffOn 𝕜 q V s)
    (hs : IsOpen s) (hrp : r + 1 ≤ p) (hrq : r + 1 ≤ q) :
    ContDiffOn 𝕜 r (lieDerivForm V ω) s :=
  fun _ hx ↦ (contDiffAt_lieDerivForm (hω.contDiffAt (hs.mem_nhds hx))
    (hV.contDiffAt (hs.mem_nhds hx)) hrp hrq).contDiffWithinAt

/-- Globally, `lieDerivForm V ω` is `C^r` whenever `ω` is `C^p` and `V` is `C^q` with
`r + 1 ≤ p` and `r + 1 ≤ q`. -/
theorem contDiff_lieDerivForm (hω : ContDiff 𝕜 p ω) (hV : ContDiff 𝕜 q V)
    (hrp : r + 1 ≤ p) (hrq : r + 1 ≤ q) :
    ContDiff 𝕜 r (lieDerivForm V ω) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_lieDerivForm hω.contDiffAt hV.contDiffAt hrp hrq

end Regularity

section Commutators

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {r : WithTop ℕ∞} {V W : E → E} {s : Set E} {x : E}

/-- **Derivation law for Lie derivative and interior product within a set**:
`L_V (ι_W ω) = ι_{[V, W]} ω + ι_W (L_V ω)` at every point of unique differentiability where `ω`
and `W` are differentiable within `s`. No finite-dimensionality is assumed. -/
theorem lieDerivFormWithin_curryLeft {ω : E → E [⋀^Fin (k + 1)]→L[𝕜] F}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hω : DifferentiableWithinAt 𝕜 ω s x)
    (hW : DifferentiableWithinAt 𝕜 W s x) :
    lieDerivFormWithin V (fun y ↦ (ω y).curryLeft (W y)) s x =
      (ω x).curryLeft (lieBracketWithin 𝕜 V W s x) +
        (lieDerivFormWithin V ω s x).curryLeft (W x) := by
  let L := (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := k)).toContinuousLinearMap
  have hd : fderivWithin 𝕜 (fun y ↦ (ω y).curryLeft (W y)) s x =
      (ω x).curryLeft ∘L fderivWithin 𝕜 W s x + L.flip (W x) ∘L fderivWithin 𝕜 ω s x := by
    have hL : HasFDerivWithinAt (fun y ↦ L (ω y)) (L ∘L fderivWithin 𝕜 ω s x) s x :=
      L.hasFDerivAt.comp_hasFDerivWithinAt x hω.hasFDerivWithinAt
    refine ((hL.clm_apply hW.hasFDerivWithinAt).fderivWithin hs).trans ?_
    ext h : 1
    simp [L]
  ext v
  rw [ContinuousAlternatingMap.add_apply, lieDerivFormWithin_apply, hd, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousAlternatingMap.add_apply,
    lieBracketWithin, map_sub, ContinuousAlternatingMap.sub_apply]
  simp only [curryLeft_apply_apply]
  rw [lieDerivFormWithin_apply, Fin.sum_univ_succ]
  have hL_apply : (L (fderivWithin 𝕜 ω s x (V x)) (W x)) v =
      fderivWithin 𝕜 ω s x (V x) (Matrix.vecCons (W x) v) := rfl
  have hsum : ∑ i : Fin k, (ω x) (Matrix.vecCons (W x)
      (Function.update v i (fderivWithin 𝕜 V s x (v i)))) =
      ∑ i : Fin k, ω x (Function.update (Matrix.vecCons (W x) v) i.succ
        (fderivWithin 𝕜 V s x (Matrix.vecCons (W x) v i.succ))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ext j
    cases j using Fin.cases with
    | zero =>
      simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
    | succ l =>
      rcases eq_or_ne l i with rfl | hli
      · simp
      · simp [Function.update_of_ne hli, Function.update_of_ne ((Fin.succ_injective _).ne hli)]
  have h0 : ω x (Function.update (Matrix.vecCons (W x) v) 0
      (fderivWithin 𝕜 V s x (Matrix.vecCons (W x) v 0))) =
      ω x (Matrix.vecCons (fderivWithin 𝕜 V s x (W x)) v) := by
    congr 1
    ext j
    cases j using Fin.cases <;> simp
  rw [hL_apply, hsum, h0]
  change (ω x) (Matrix.vecCons (fderivWithin 𝕜 W s x (V x)) v) +
      fderivWithin 𝕜 ω s x (V x) (Matrix.vecCons (W x) v) + _ =
    ((ω x) (Matrix.vecCons (fderivWithin 𝕜 W s x (V x)) v) -
      (ω x) (Matrix.vecCons (fderivWithin 𝕜 V s x (W x)) v)) +
    (fderivWithin 𝕜 ω s x (V x) (Matrix.vecCons (W x) v) +
      ((ω x) (Matrix.vecCons (fderivWithin 𝕜 V s x (W x)) v) + _))
  abel

/-- **Derivation law for Lie derivative and interior product**:
`L_V (ι_W ω) = ι_{[V, W]} ω + ι_W (L_V ω)`. No finite-dimensionality is assumed. -/
theorem lieDerivForm_curryLeft {ω : E → E [⋀^Fin (k + 1)]→L[𝕜] F}
    (hω : DifferentiableAt 𝕜 ω x) (hW : DifferentiableAt 𝕜 W x) :
    lieDerivForm V (fun y ↦ (ω y).curryLeft (W y)) x =
      (ω x).curryLeft (lieBracket 𝕜 V W x) + (lieDerivForm V ω x).curryLeft (W x) := by
  simpa only [lieDerivFormWithin_univ, lieBracketWithin_univ] using
    lieDerivFormWithin_curryLeft (V := V) uniqueDiffWithinAt_univ hω.differentiableWithinAt
      hW.differentiableWithinAt

private lemma eventually_contDiffWithinAt_of_minSmoothness
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : E → G}
    (hf : ContDiffWithinAt 𝕜 r f s x) (hr : minSmoothness 𝕜 2 ≤ r) (hxs : x ∈ s) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ ∀ y ∈ s ∩ u, DifferentiableWithinAt 𝕜 f s y := by
  obtain ⟨m, hm, hmr, m_ne⟩ := exist_minSmoothness_le_ne_infty hr
  rcases (hf.of_le hmr).contDiffOn' le_rfl (by simp [m_ne]) with ⟨u, hu_open, hxu, hfu⟩
  rw [insert_eq_of_mem hxs] at hfu
  refine ⟨u, hu_open, hxu, fun y hy ↦ ?_⟩
  have hdy : DifferentiableWithinAt 𝕜 f (s ∩ u) y :=
    (hfu y hy).differentiableWithinAt (two_pos.trans_le (le_minSmoothness.trans hm)).ne'
  refine hdy.mono_of_mem_nhdsWithin ?_
  filter_upwards [nhdsWithin_le_nhds (hu_open.mem_nhds hy.2), self_mem_nhdsWithin] with z hzu hzs
  exact ⟨hzs, hzu⟩

private lemma contDiffWithinAt_curryLeft_apply
    {ω : E → E [⋀^Fin (k + 1)]→L[𝕜] F} {U : E → E} {p : WithTop ℕ∞}
    (hω : ContDiffWithinAt 𝕜 p ω s x) (hU : ContDiffWithinAt 𝕜 p U s x) :
    ContDiffWithinAt 𝕜 p (fun y ↦ (ω y).curryLeft (U y)) s x :=
  ((curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := k)).toContinuousLinearMap.contDiff
    |>.comp_contDiffWithinAt hω).clm_apply hU

/-- **Commutativity of `d` and `L_V` within a set**: `d (L_V ω) = L_V (dω)` at `x ∈ s ∩
closure (interior s)` whenever `ω` and `V` are `ContDiffWithinAt` of order `r ≥ minSmoothness 𝕜 2`
within the unique-differentiability set `s`. No finite-dimensionality is assumed. -/
theorem extDerivWithin_lieDerivFormWithin {ω : E → E [⋀^Fin k]→L[𝕜] F}
    (hω : ContDiffWithinAt 𝕜 r ω s x) (hV : ContDiffWithinAt 𝕜 r V s x)
    (hr : minSmoothness 𝕜 2 ≤ r) (hs : UniqueDiffOn 𝕜 s)
    (hx : x ∈ closure (interior s)) (hxs : x ∈ s) :
    extDerivWithin (lieDerivFormWithin V ω s) s x =
      lieDerivFormWithin V (extDerivWithin ω s) s x := by
  have hr2 : (2 : WithTop ℕ∞) ≤ r := le_minSmoothness.trans hr
  have hr11 : (1 : WithTop ℕ∞) + 1 ≤ r := by simpa only [one_add_one_eq_two] using hr2
  have h1 : ContDiffWithinAt 𝕜 1 (extDerivWithin ω s) s x :=
    contDiffWithinAt_extDerivWithin hω hs hr11 hxs
  have hd_diff : DifferentiableWithinAt 𝕜 (extDerivWithin ω s) s x :=
    h1.differentiableWithinAt one_ne_zero
  have hV_diff : DifferentiableWithinAt 𝕜 V s x :=
    hV.differentiableWithinAt (two_pos.trans_le hr2).ne'
  have hd2 : extDerivWithin (extDerivWithin ω s) s x = 0 :=
    extDerivWithin_extDerivWithin_apply hω hr hs hx hxs
  cases k with
  | zero =>
    have hfun : lieDerivFormWithin V ω s = fun y ↦ (extDerivWithin ω s y).curryLeft (V y) :=
      funext (lieDerivFormWithin_eq_curryLeft_extDerivWithin V ω s)
    rw [hfun, lieDerivFormWithin_eq_curryLeft_extDerivWithin_add hd_diff hV_diff (hs x hxs),
      hd2, curryLeft_zero, _root_.zero_apply]
    exact (zero_add _).symm
  | succ m =>
    obtain ⟨uω, huω_open, hxuω, hωu⟩ := eventually_contDiffWithinAt_of_minSmoothness hω hr hxs
    obtain ⟨uV, huV_open, hxuV, hVu⟩ := eventually_contDiffWithinAt_of_minSmoothness hV hr hxs
    have hev : lieDerivFormWithin V ω s =ᶠ[𝓝[s] x]
        fun y ↦ (extDerivWithin ω s y).curryLeft (V y) +
          extDerivWithin (fun z ↦ (ω z).curryLeft (V z)) s y := by
      filter_upwards [nhdsWithin_le_nhds ((huω_open.inter huV_open).mem_nhds ⟨hxuω, hxuV⟩),
        self_mem_nhdsWithin] with y ⟨hyω, hyV⟩ hys
      exact lieDerivFormWithin_eq_curryLeft_extDerivWithin_add
        (hωu y ⟨hys, hyω⟩) (hVu y ⟨hys, hyV⟩) (hs y hys)
    have hterm1 : DifferentiableWithinAt 𝕜 (fun y ↦ (extDerivWithin ω s y).curryLeft (V y)) s x :=
      (contDiffWithinAt_curryLeft_apply h1
        (hV.of_le (le_trans (by simp) hr2))).differentiableWithinAt one_ne_zero
    have hcur_sm : ContDiffWithinAt 𝕜 r (fun z ↦ (ω z).curryLeft (V z)) s x :=
      contDiffWithinAt_curryLeft_apply hω hV
    have hterm2 : DifferentiableWithinAt 𝕜
        (extDerivWithin (fun z ↦ (ω z).curryLeft (V z)) s) s x :=
      (contDiffWithinAt_extDerivWithin hcur_sm hs hr11 hxs).differentiableWithinAt one_ne_zero
    have hd2_cur : extDerivWithin (extDerivWithin (fun z ↦ (ω z).curryLeft (V z)) s) s x = 0 :=
      extDerivWithin_extDerivWithin_apply hcur_sm hr hs hx hxs
    rw [hev.extDerivWithin_eq_of_mem hxs, extDerivWithin_fun_add (hs x hxs) hterm1 hterm2,
      hd2_cur, add_zero,
      lieDerivFormWithin_eq_curryLeft_extDerivWithin_add hd_diff hV_diff (hs x hxs),
      hd2, curryLeft_zero, _root_.zero_apply]
    exact (zero_add _).symm

/-- **Commutativity of `d` and `L_V`**: `d (L_V ω) = L_V (dω)` wherever `ω` and `V` are
`ContDiffAt` of order `r ≥ minSmoothness 𝕜 2`. No finite-dimensionality is assumed. -/
theorem extDeriv_lieDerivForm {ω : E → E [⋀^Fin k]→L[𝕜] F}
    (hω : ContDiffAt 𝕜 r ω x) (hV : ContDiffAt 𝕜 r V x) (hr : minSmoothness 𝕜 2 ≤ r) :
    extDeriv (lieDerivForm V ω) x = lieDerivForm V (extDeriv ω) x := by
  simp only [← extDerivWithin_univ, ← lieDerivFormWithin_univ, ← contDiffWithinAt_univ] at *
  exact extDerivWithin_lieDerivFormWithin hω hV hr uniqueDiffOn_univ (by simp) (mem_univ x)

private lemma lieDerivFormWithin_eq_cartan_eventually
    {m : ℕ} {ω : E → E [⋀^Fin (m + 1)]→L[𝕜] F} {U : E → E}
    (hω : ContDiffWithinAt 𝕜 r ω s x) (hU : ContDiffWithinAt 𝕜 r U s x)
    (hr : minSmoothness 𝕜 2 ≤ r) (hs : UniqueDiffOn 𝕜 s) (hxs : x ∈ s) :
    lieDerivFormWithin U ω s =ᶠ[𝓝[s] x]
      fun y ↦ (extDerivWithin ω s y).curryLeft (U y) +
        extDerivWithin (fun z ↦ (ω z).curryLeft (U z)) s y := by
  obtain ⟨uω, huω_open, hxuω, hωu⟩ := eventually_contDiffWithinAt_of_minSmoothness hω hr hxs
  obtain ⟨uU, huU_open, hxuU, hUu⟩ := eventually_contDiffWithinAt_of_minSmoothness hU hr hxs
  filter_upwards [nhdsWithin_le_nhds ((huω_open.inter huU_open).mem_nhds ⟨hxuω, hxuU⟩),
    self_mem_nhdsWithin] with y ⟨hyω, hyU⟩ hys
  exact lieDerivFormWithin_eq_curryLeft_extDerivWithin_add
    (hωu y ⟨hys, hyω⟩) (hUu y ⟨hys, hyU⟩) (hs y hys)

/-- **Lie-derivative commutator within a set**: `[L_V, L_W] ω = L_{[V, W]} ω` at `x ∈ s ∩
closure (interior s)` whenever `ω, V, W` are `ContDiffWithinAt` of order `r ≥ minSmoothness 𝕜 2`
within the unique-differentiability set `s`. No finite-dimensionality is assumed. -/
theorem lieDerivFormWithin_lieDerivFormWithin_sub {ω : E → E [⋀^Fin k]→L[𝕜] F}
    (hω : ContDiffWithinAt 𝕜 r ω s x) (hV : ContDiffWithinAt 𝕜 r V s x)
    (hW : ContDiffWithinAt 𝕜 r W s x) (hr : minSmoothness 𝕜 2 ≤ r)
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ closure (interior s)) (hxs : x ∈ s) :
    lieDerivFormWithin V (lieDerivFormWithin W ω s) s x -
        lieDerivFormWithin W (lieDerivFormWithin V ω s) s x =
      lieDerivFormWithin (lieBracketWithin 𝕜 V W s) ω s x := by
  have hr2 : (2 : WithTop ℕ∞) ≤ r := le_minSmoothness.trans hr
  have hr11 : (1 : WithTop ℕ∞) + 1 ≤ r := by simpa only [one_add_one_eq_two] using hr2
  have hdω_1 : ContDiffWithinAt 𝕜 1 (extDerivWithin ω s) s x :=
    contDiffWithinAt_extDerivWithin hω hs hr11 hxs
  have hdω_diff : DifferentiableWithinAt 𝕜 (extDerivWithin ω s) s x :=
    hdω_1.differentiableWithinAt one_ne_zero
  have hW_diff : DifferentiableWithinAt 𝕜 W s x :=
    hW.differentiableWithinAt (two_pos.trans_le hr2).ne'
  cases k with
  | zero =>
    have hLW : lieDerivFormWithin W ω s = fun y ↦ (extDerivWithin ω s y).curryLeft (W y) :=
      funext (lieDerivFormWithin_eq_curryLeft_extDerivWithin W ω s)
    rw [hLW, lieDerivFormWithin_curryLeft (hs x hxs) hdω_diff hW_diff,
      ← extDerivWithin_lieDerivFormWithin hω hV hr hs hx hxs,
      ← lieDerivFormWithin_eq_curryLeft_extDerivWithin W (lieDerivFormWithin V ω s) s x,
      ← lieDerivFormWithin_eq_curryLeft_extDerivWithin (lieBracketWithin 𝕜 V W s) ω s x,
      add_sub_cancel_right]
  | succ m =>
    have hω_diff : DifferentiableWithinAt 𝕜 ω s x :=
      hω.differentiableWithinAt (two_pos.trans_le hr2).ne'
    have hbr_diff : DifferentiableWithinAt 𝕜 (lieBracketWithin 𝕜 V W s) s x :=
      (hV.lieBracketWithin_vectorField hW hs hr11 hxs).differentiableWithinAt one_ne_zero
    have hLV_1 : ContDiffWithinAt 𝕜 1 (lieDerivFormWithin V ω s) s x :=
      contDiffWithinAt_lieDerivFormWithin hω hV hs hr11 hr11 hxs
    have hLV_diff : DifferentiableWithinAt 𝕜 (lieDerivFormWithin V ω s) s x :=
      hLV_1.differentiableWithinAt one_ne_zero
    have hLW_eq := lieDerivFormWithin_eq_cartan_eventually hω hW hr hs hxs
    have hterm1 : DifferentiableWithinAt 𝕜
        (fun y ↦ (extDerivWithin ω s y).curryLeft (W y)) s x :=
      (contDiffWithinAt_curryLeft_apply hdω_1
        (hW.of_le (le_trans (by simp) hr2))).differentiableWithinAt one_ne_zero
    let η : E → E [⋀^Fin m]→L[𝕜] F := fun z ↦ (ω z).curryLeft (W z)
    have hη_sm : ContDiffWithinAt 𝕜 r η s x := contDiffWithinAt_curryLeft_apply hω hW
    have hterm2 : DifferentiableWithinAt 𝕜 (extDerivWithin η s) s x :=
      (contDiffWithinAt_extDerivWithin hη_sm hs hr11 hxs).differentiableWithinAt one_ne_zero
    have h1 : lieDerivFormWithin V (lieDerivFormWithin W ω s) s x =
        lieDerivFormWithin V (fun y ↦ (extDerivWithin ω s y).curryLeft (W y)) s x +
          lieDerivFormWithin V (extDerivWithin η s) s x := by
      rw [lieDerivFormWithin_congr_of_eventuallyEq .rfl rfl hLW_eq
          (hLW_eq.self_of_nhdsWithin hxs)]
      exact lieDerivFormWithin_add (hs x hxs) hterm1 hterm2
    have h2 : lieDerivFormWithin V (fun y ↦ (extDerivWithin ω s y).curryLeft (W y)) s x =
        (extDerivWithin ω s x).curryLeft (lieBracketWithin 𝕜 V W s x) +
          (extDerivWithin (lieDerivFormWithin V ω s) s x).curryLeft (W x) := by
      rw [lieDerivFormWithin_curryLeft (hs x hxs) hdω_diff hW_diff,
        extDerivWithin_lieDerivFormWithin hω hV hr hs hx hxs]
    have hLη_eq : lieDerivFormWithin V η s =ᶠ[𝓝[s] x]
        fun z ↦ (ω z).curryLeft (lieBracketWithin 𝕜 V W s z) +
          (lieDerivFormWithin V ω s z).curryLeft (W z) := by
      obtain ⟨uω, huω_open, hxuω, hωu⟩ := eventually_contDiffWithinAt_of_minSmoothness hω hr hxs
      obtain ⟨uW, huW_open, hxuW, hWu⟩ := eventually_contDiffWithinAt_of_minSmoothness hW hr hxs
      filter_upwards [nhdsWithin_le_nhds ((huω_open.inter huW_open).mem_nhds ⟨hxuω, hxuW⟩),
        self_mem_nhdsWithin] with z ⟨hyω, hyW⟩ hzs
      exact lieDerivFormWithin_curryLeft (hs z hzs) (hωu z ⟨hzs, hyω⟩) (hWu z ⟨hzs, hyW⟩)
    have hη_t1 : DifferentiableWithinAt 𝕜
        (fun z ↦ (ω z).curryLeft (lieBracketWithin 𝕜 V W s z)) s x :=
      (contDiffWithinAt_curryLeft_apply (hω.of_le (le_trans (by simp) hr2))
        (hV.lieBracketWithin_vectorField hW hs hr11 hxs)).differentiableWithinAt one_ne_zero
    have hη_t2 : DifferentiableWithinAt 𝕜
        (fun z ↦ (lieDerivFormWithin V ω s z).curryLeft (W z)) s x :=
      (contDiffWithinAt_curryLeft_apply hLV_1
        (hW.of_le (le_trans (by simp) hr2))).differentiableWithinAt one_ne_zero
    have h3 : lieDerivFormWithin V (extDerivWithin η s) s x =
        extDerivWithin (fun z ↦ (ω z).curryLeft (lieBracketWithin 𝕜 V W s z)) s x +
          extDerivWithin (fun z ↦ (lieDerivFormWithin V ω s z).curryLeft (W z)) s x := by
      rw [← extDerivWithin_lieDerivFormWithin hη_sm hV hr hs hx hxs,
        hLη_eq.extDerivWithin_eq_of_mem hxs, extDerivWithin_fun_add (hs x hxs) hη_t1 hη_t2]
    rw [h1, h2, h3, lieDerivFormWithin_eq_curryLeft_extDerivWithin_add hω_diff hbr_diff (hs x hxs),
      lieDerivFormWithin_eq_curryLeft_extDerivWithin_add hLV_diff hW_diff (hs x hxs)]
    abel

/-- **Lie-derivative commutator**: `[L_V, L_W] ω = L_{[V, W]} ω` wherever `ω, V, W` are
`ContDiffAt` of order `r ≥ minSmoothness 𝕜 2`. No finite-dimensionality is assumed. -/
theorem lieDerivForm_lieDerivForm_sub {ω : E → E [⋀^Fin k]→L[𝕜] F}
    (hω : ContDiffAt 𝕜 r ω x) (hV : ContDiffAt 𝕜 r V x) (hW : ContDiffAt 𝕜 r W x)
    (hr : minSmoothness 𝕜 2 ≤ r) :
    lieDerivForm V (lieDerivForm W ω) x - lieDerivForm W (lieDerivForm V ω) x =
      lieDerivForm (lieBracket 𝕜 V W) ω x := by
  simp only [← lieDerivFormWithin_univ, ← lieBracketWithin_univ, ← contDiffWithinAt_univ] at *
  exact lieDerivFormWithin_lieDerivFormWithin_sub hω hV hW hr uniqueDiffOn_univ (by simp)
    (mem_univ x)

end Commutators

section PlaneWitness

private lemma hasFDerivAt_plane_x_dy (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 • Prod.realPlaneDy q)
      (ContinuousLinearMap.fst ℝ ℝ ℝ |>.smulRight (Prod.realPlaneDy (0, 0))) p := by
  have h : (fun q : ℝ × ℝ ↦ q.1 • Prod.realPlaneDy q) =
      fun q ↦ q.1 • Prod.realPlaneDy (0, 0) := by
    funext q
    rw [Prod.realPlaneDy_eq_const]
  rw [h]
  exact (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).smul_const
    (Prod.realPlaneDy (0, 0))

/-- Concrete nontrivial witness of `[L_V, L_W] ω = L_{[V, W]} ω ≠ 0` on `ℝ × ℝ`, taking
`V = x ∂_x`, `W = ∂_x`, and `ω = x dy`. -/
theorem cartan_plane_commutator_witness :
    let V : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, 0)
    let W : ℝ × ℝ → ℝ × ℝ := fun _ ↦ (1, 0)
    let ω : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun p ↦ p.1 • Prod.realPlaneDy p
    (∀ x, lieDerivForm V (lieDerivForm W ω) x - lieDerivForm W (lieDerivForm V ω) x =
        lieDerivForm (lieBracket ℝ V W) ω x) ∧
      lieDerivForm (lieBracket ℝ V W) ω (0, 0) ![((0 : ℝ), 1)] = -1 := by
  intro V W ω
  have hV : ContDiff ℝ ⊤ V := contDiff_fst.prodMk contDiff_const
  have hW : ContDiff ℝ ⊤ W := contDiff_const
  have hω : ContDiff ℝ ⊤ ω := contDiff_fst.smul Prod.contDiff_realPlaneDy
  have hL : ∀ p, lieDerivForm (lieBracket ℝ V W) ω p = -Prod.realPlaneDy p := by
    intro p
    have hbr : lieBracket ℝ V W = fun _ ↦ (-1, 0) := by
      funext q
      have hfVq : HasFDerivAt V
          (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ) 0) q :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℝ) q)
      have hfWq : HasFDerivAt W (0 : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) q := hasFDerivAt_const (1, 0) q
      simp only [lieBracket, hfVq.fderiv, hfWq.fderiv, W]
      ext <;> simp
    rw [hbr]
    ext v
    rw [lieDerivForm_apply]
    have hfdC : HasFDerivAt (fun _ : ℝ × ℝ ↦ ((-1 : ℝ), (0 : ℝ)))
        (0 : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) p :=
      hasFDerivAt_const (𝕜 := ℝ) ((-1 : ℝ), (0 : ℝ)) p
    simp [(hasFDerivAt_plane_x_dy p).fderiv, hfdC.fderiv, ω]
  refine ⟨fun x ↦ lieDerivForm_lieDerivForm_sub hω.contDiffAt hV.contDiffAt hW.contDiffAt
    (by simp), ?_⟩
  simp [hL]

/-- Concrete nontrivial witness of `d(L_V ω) = L_V (dω) ≠ 0` on `ℝ × ℝ`, taking `V = x ∂_x` and
`ω = x dy`. -/
theorem cartan_plane_extDeriv_witness :
    let V : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, 0)
    let ω : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun p ↦ p.1 • Prod.realPlaneDy p
    (∀ x, extDeriv (lieDerivForm V ω) x = lieDerivForm V (extDeriv ω) x) ∧
      extDeriv (lieDerivForm V ω) (0, 0) ![(1, 0), (0, 1)] = 1 := by
  intro V ω
  have hV : ContDiff ℝ ⊤ V := contDiff_fst.prodMk contDiff_const
  have hω : ContDiff ℝ ⊤ ω := contDiff_fst.smul Prod.contDiff_realPlaneDy
  have hLV : lieDerivForm V ω = ω := by
    funext p
    ext v
    have hfdV : HasFDerivAt V
        (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ) 0) p :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℝ) p)
    simp [lieDerivForm_apply, (hasFDerivAt_plane_x_dy p).fderiv, hfdV.fderiv, ω, V]
  refine ⟨fun x ↦ extDeriv_lieDerivForm hω.contDiffAt hV.contDiffAt (by simp), ?_⟩
  rw [hLV, extDeriv_apply_pair_of_differentiableAt (hω.differentiable (by simp)).differentiableAt]
  have h1 : fderiv ℝ (fun y : ℝ × ℝ ↦ ω y fun _ ↦ (0, 1)) (0, 0) =
      ContinuousLinearMap.fst ℝ ℝ ℝ := by
    have he1 : (fun y : ℝ × ℝ ↦ ω y fun _ ↦ (0, 1)) = Prod.fst := by
      funext y
      simp [ω]
    rw [he1]
    exact hasFDerivAt_fst.fderiv
  have h2 : fderiv ℝ (fun y : ℝ × ℝ ↦ ω y fun _ ↦ (1, 0)) (0, 0) = 0 := by
    have he2 : (fun y : ℝ × ℝ ↦ ω y fun _ ↦ (1, 0)) = fun _ ↦ (0 : ℝ) := by
      funext y
      simp [ω]
    rw [he2]
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0, 0)).fderiv
  rw [h1, h2]
  simp

end PlaneWitness

end ExteriorCalculus

end
