/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.HilbertMetric
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Sequences
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The Birkhoff–Hopf Contraction Theorem on Closed Salient Cones

This module develops the extended-real (`ℝ≥0∞`) projective metric `PointedCone.ehilbertDist`,
the projective diameter `PointedCone.eprojDiam`, the extended hyperbolic tangent
`PointedCone.tanhExt` with $\tanh(\infty) = 1$, and the projective contraction ratio
`PointedCone.coneContractionRatio` for general (possibly nonlinear) maps between pointed cones, and
proves the full **Birkhoff–Hopf Theorem** (Eveson–Nussbaum 1995) in arbitrary real topological
vector spaces: for any cone-preserving linear map $L : E \to F$ between closed salient pointed
cones $C \subseteq E$ and $C' \subseteq F$,
$$\kappa_{C, C'}(L) = \tanh\!\left(\frac{\Delta_{C, C'}(L)}{4}\right).$$

## Main declarations

* `PointedCone.ehilbertDist`, `PointedCone.eprojDiam`, `PointedCone.tanhExt`,
  `PointedCone.coneContractionRatio`: extended-real Hilbert metric, projective diameter,
  `tanh` with `tanhExt ⊤ = 1`, and projective contraction ratio.
* `PointedCone.eprojDiam_eq_nonneg`: closed-cone equivalence between `eprojDiam` over same-part
  pairs and over all nonzero image pairs $L u \ne 0, L v \ne 0$.
* `PointedCone.coneContractionRatio_comp_le`, `PointedCone.coneContractionRatio_le_one`:
  submultiplicativity along `SamePart`-preserving compositions and non-expansiveness for linear
  maps.
* `PointedCone.birkhoffHopf_eq_tanhExt`: exact Birkhoff–Hopf equality
  `coneContractionRatio C C' L = tanhExt (eprojDiam C C' L / 4)` for closed salient cones.
* Rank-one, strictly positive `2 × 2` (`κ = 1 / 3`), and identity (`Δ = ⊤, κ = 1`) witnesses on
  `Fin 2 → ℝ`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace PointedCone

section ExtendedHilbert

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Extended-real Hilbert projective distance on a pointed cone $C$: equals
`ENNReal.ofReal (C.hilbertDist x y)` when `PaperLib.PointedCone.SamePart C x y`, and `⊤`
otherwise. -/
noncomputable def ehilbertDist (C : PointedCone ℝ E) (x y : E) : ℝ≥0∞ :=
  let _ := Classical.propDecidable (PaperLib.PointedCone.SamePart C x y)
  if PaperLib.PointedCone.SamePart C x y then ENNReal.ofReal (C.hilbertDist x y) else ⊤

theorem ehilbertDist_def (C : PointedCone ℝ E) (x y : E) :
    C.ehilbertDist x y =
      (let _ := Classical.propDecidable (PaperLib.PointedCone.SamePart C x y)
      if PaperLib.PointedCone.SamePart C x y then ENNReal.ofReal (C.hilbertDist x y) else ⊤) := by
  unfold ehilbertDist
  rfl

@[simp]
theorem ehilbertDist_of_samePart {C : PointedCone ℝ E} {x y : E}
    (h : PaperLib.PointedCone.SamePart C x y) :
    C.ehilbertDist x y = ENNReal.ofReal (C.hilbertDist x y) := by
  rw [ehilbertDist_def]
  exact ite_eq_left h

@[simp]
theorem ehilbertDist_of_not_samePart {C : PointedCone ℝ E} {x y : E}
    (h : ¬ PaperLib.PointedCone.SamePart C x y) :
    C.ehilbertDist x y = ⊤ := by
  rw [ehilbertDist_def]
  exact ite_eq_right h

theorem ehilbertDist_self_of_mem {C : PointedCone ℝ E} {x : E} (hx : x ∈ C) :
    C.ehilbertDist x x = 0 := by
  rw [ehilbertDist_of_samePart (PaperLib.PointedCone.SamePart.refl hx),
    hilbertDist_self, ENNReal.ofReal_zero]

theorem ehilbertDist_zero_zero (C : PointedCone ℝ E) : C.ehilbertDist 0 0 = 0 :=
  C.ehilbertDist_self_of_mem C.zero_mem

theorem ehilbertDist_ne_top_iff {C : PointedCone ℝ E} {x y : E} :
    C.ehilbertDist x y ≠ ⊤ ↔ PaperLib.PointedCone.SamePart C x y := by
  by_cases h : PaperLib.PointedCone.SamePart C x y <;> simp [h]

theorem ehilbertDist_comm {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient) (x y : E) :
    C.ehilbertDist x y = C.ehilbertDist y x := by
  by_cases h : PaperLib.PointedCone.SamePart C x y
  · rw [ehilbertDist_of_samePart h, ehilbertDist_of_samePart h.symm, hilbertDist_comm hC h]
  · have h' : ¬ PaperLib.PointedCone.SamePart C y x := fun hsym ↦ h hsym.symm
    rw [ehilbertDist_of_not_samePart h, ehilbertDist_of_not_samePart h']

theorem ehilbertDist_smul {C : PointedCone ℝ E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : E) :
    C.ehilbertDist (a • x) (b • y) = C.ehilbertDist x y := by
  have heq : PaperLib.PointedCone.SamePart C (a • x) (b • y) ↔
      PaperLib.PointedCone.SamePart C x y := by
    refine ⟨fun h ↦ ?_, fun h ↦ (h.smul_left ha).smul_right hb⟩
    have h' := (h.smul_left (inv_pos.mpr ha)).smul_right (inv_pos.mpr hb)
    simpa [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb.ne'] using h'
  by_cases h : PaperLib.PointedCone.SamePart C x y
  · rw [ehilbertDist_of_samePart (heq.mpr h), ehilbertDist_of_samePart h,
      hilbertDist_smul C ha hb]
  · rw [ehilbertDist_of_not_samePart (mt heq.mp h), ehilbertDist_of_not_samePart h]

theorem ehilbertDist_triangle {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    (x y z : E) : C.ehilbertDist x z ≤ C.ehilbertDist x y + C.ehilbertDist y z := by
  by_cases hxy : PaperLib.PointedCone.SamePart C x y
  · by_cases hyz : PaperLib.PointedCone.SamePart C y z
    · rw [ehilbertDist_of_samePart hxy, ehilbertDist_of_samePart hyz,
        ehilbertDist_of_samePart (hxy.trans hyz), ← ENNReal.ofReal_add
          (hilbertDist_nonneg hC hxy) (hilbertDist_nonneg hC hyz)]
      exact ENNReal.ofReal_le_ofReal (hilbertDist_triangle hC hxy hyz)
    · simp [ehilbertDist_of_not_samePart hyz]
  · simp [ehilbertDist_of_not_samePart hxy]

/-- Extended-real projective diameter
$\Delta_{C, C'}(f) = \sup_{x, y \in C,\; x \sim_C y} d_{C'}(f x, f y)$. -/
noncomputable def eprojDiam (C : PointedCone ℝ E) (C' : PointedCone ℝ F) (f : E → F) : ℝ≥0∞ :=
  ⨆ (x ∈ C) (y ∈ C) (_ : PaperLib.PointedCone.SamePart C x y), C'.ehilbertDist (f x) (f y)

theorem eprojDiam_def (C : PointedCone ℝ E) (C' : PointedCone ℝ F) (f : E → F) :
    eprojDiam C C' f =
      ⨆ (x ∈ C) (y ∈ C) (_ : PaperLib.PointedCone.SamePart C x y),
        C'.ehilbertDist (f x) (f y) := by
  unfold eprojDiam
  rfl

theorem eprojDiam_le {C : PointedCone ℝ E} {C' : PointedCone ℝ F} {f : E → F} {Δ : ℝ≥0∞}
    (h : ∀ x y, PaperLib.PointedCone.SamePart C x y → C'.ehilbertDist (f x) (f y) ≤ Δ) :
    eprojDiam C C' f ≤ Δ := by
  unfold eprojDiam
  exact iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ iSup_le fun hxy ↦ h x y hxy

theorem ehilbertDist_le_eprojDiam {C : PointedCone ℝ E} {C' : PointedCone ℝ F} {f : E → F}
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) :
    C'.ehilbertDist (f x) (f y) ≤ eprojDiam C C' f := by
  unfold eprojDiam
  exact le_iSup_of_le x <| le_iSup_of_le hxy.left_mem <| le_iSup_of_le y <|
    le_iSup_of_le hxy.right_mem <| le_iSup_of_le hxy le_rfl

/-- Extended-real hyperbolic tangent on `ℝ≥0∞`, setting `tanhExt ⊤ = 1`. -/
noncomputable def tanhExt (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ⊤ then 1 else ENNReal.ofReal (Real.tanh t.toReal)

theorem tanhExt_def (t : ℝ≥0∞) :
    tanhExt t = if t = ⊤ then 1 else ENNReal.ofReal (Real.tanh t.toReal) := by
  unfold tanhExt
  rfl

@[simp]
theorem tanhExt_top : tanhExt ⊤ = 1 := by
  rw [tanhExt_def]
  exact ite_eq_left rfl

@[simp]
theorem tanhExt_ofReal {r : ℝ} (hr : 0 ≤ r) :
    tanhExt (ENNReal.ofReal r) = ENNReal.ofReal (Real.tanh r) := by
  rw [tanhExt_def, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

@[simp]
theorem tanhExt_zero : tanhExt 0 = 0 := by
  simpa using tanhExt_ofReal le_rfl

theorem tanhExt_le_one (t : ℝ≥0∞) : tanhExt t ≤ 1 := by
  by_cases ht : t = ⊤
  · subst ht; simp
  · rw [tanhExt_def, ite_eq_right ht]
    exact ENNReal.ofReal_le_one.mpr (Real.tanh_lt_one _).le

theorem tanhExt_monotone : Monotone tanhExt := by
  intro a b hab
  by_cases hb : b = ⊤
  · subst hb; exact tanhExt_top ▸ tanhExt_le_one a
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    rw [tanhExt_def, ite_eq_right ha, tanhExt_def, ite_eq_right hb]
    exact ENNReal.ofReal_le_ofReal
      (Real.tanh_strictMono.monotone (ENNReal.toReal_mono hb hab))

theorem tanhExt_eq_one_iff {t : ℝ≥0∞} : tanhExt t = 1 ↔ t = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra ht
  rw [tanhExt_def, ite_eq_right ht, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (Real.tanh_nonneg ENNReal.toReal_nonneg) zero_le_one] at h
  exact (Real.tanh_lt_one t.toReal).ne h

/-- Extended-real projective contraction ratio of a map $f : E \to F$ between pointed cones:
$\kappa_{C, C'}(f) = \inf \{ \kappa \in [0, \infty] \mid \forall x \sim_C y,\;
d_{C'}(f x, f y) \le \kappa \, d_C(x, y) \}$. -/
noncomputable def coneContractionRatio (C : PointedCone ℝ E) (C' : PointedCone ℝ F)
    (f : E → F) : ℝ≥0∞ :=
  sInf {κ : ℝ≥0∞ | ∀ x y, PaperLib.PointedCone.SamePart C x y →
    C'.ehilbertDist (f x) (f y) ≤ κ * C.ehilbertDist x y}

theorem coneContractionRatio_def (C : PointedCone ℝ E) (C' : PointedCone ℝ F) (f : E → F) :
    coneContractionRatio C C' f =
      sInf {κ : ℝ≥0∞ |
        ∀ x y, PaperLib.PointedCone.SamePart C x y →
          C'.ehilbertDist (f x) (f y) ≤ κ * C.ehilbertDist x y} := by
  unfold coneContractionRatio
  rfl

theorem coneContractionRatio_le {C : PointedCone ℝ E} {C' : PointedCone ℝ F} {f : E → F}
    {κ : ℝ≥0∞}
    (h : ∀ x y, PaperLib.PointedCone.SamePart C x y →
      C'.ehilbertDist (f x) (f y) ≤ κ * C.ehilbertDist x y) :
    coneContractionRatio C C' f ≤ κ := by
  rw [coneContractionRatio_def]
  exact sInf_le h

theorem le_coneContractionRatio {C : PointedCone ℝ E} {C' : PointedCone ℝ F} {f : E → F}
    {c : ℝ≥0∞}
    (h : ∀ κ : ℝ≥0∞,
      (∀ x y, PaperLib.PointedCone.SamePart C x y →
        C'.ehilbertDist (f x) (f y) ≤ κ * C.ehilbertDist x y) → c ≤ κ) :
    c ≤ coneContractionRatio C C' f := by
  rw [coneContractionRatio_def]
  exact le_sInf h

theorem ehilbertDist_le_coneContractionRatio_mul_of_pos {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    {f : E → F} {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y)
    (hd : 0 < C.ehilbertDist x y) :
    C'.ehilbertDist (f x) (f y) ≤ coneContractionRatio C C' f * C.ehilbertDist x y := by
  rw [coneContractionRatio_def]
  have hd0 : C.ehilbertDist x y ≠ 0 := hd.ne'
  have hdtop : C.ehilbertDist x y ≠ ⊤ := ehilbertDist_ne_top_iff.mpr hxy
  rw [← ENNReal.div_le_iff hd0 hdtop]
  exact le_sInf fun κ hκ ↦ (ENNReal.div_le_iff hd0 hdtop).mpr (hκ x y hxy)

theorem ehilbertDist_le_coneContractionRatio_mul {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    {f : E → F}
    (hray : ∀ ⦃a b : E⦄, PaperLib.PointedCone.SamePart C a b → C.ehilbertDist a b = 0 →
      C'.ehilbertDist (f a) (f b) = 0)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) :
    C'.ehilbertDist (f x) (f y) ≤ coneContractionRatio C C' f * C.ehilbertDist x y := by
  rcases eq_or_ne (C.ehilbertDist x y) 0 with hd0 | hd0
  · rw [hd0, mul_zero, hray hxy hd0]
  · exact ehilbertDist_le_coneContractionRatio_mul_of_pos hxy (pos_iff_ne_zero.mpr hd0)

theorem coneContractionRatio_eq_sInf_pos (C : PointedCone ℝ E) (C' : PointedCone ℝ F)
    (f : E → F) :
    coneContractionRatio C C' f =
      sInf {κ : ℝ≥0∞ | 0 < κ ∧
        ∀ x y, PaperLib.PointedCone.SamePart C x y →
          C'.ehilbertDist (f x) (f y) ≤ κ * C.ehilbertDist x y} := by
  refine le_antisymm (le_sInf fun κ hκ ↦ coneContractionRatio_le hκ.2)
    (le_coneContractionRatio fun κ hκ ↦ ?_)
  rcases eq_or_ne κ 0 with rfl | hκ0
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    refine sInf_le ⟨ENNReal.coe_pos.mpr hε, fun x y hxy ↦ ?_⟩
    exact (hκ x y hxy).trans (by simp)
  · exact sInf_le ⟨pos_iff_ne_zero.mpr hκ0, hκ⟩

theorem coneContractionRatio_comp_le {G : Type*} [AddCommGroup G] [Module ℝ G]
    {C₁ : PointedCone ℝ E} {C₂ : PointedCone ℝ F} {C₃ : PointedCone ℝ G}
    {f : F → G} {g : E → F}
    (hg : ∀ ⦃x y : E⦄, PaperLib.PointedCone.SamePart C₁ x y →
      PaperLib.PointedCone.SamePart C₂ (g x) (g y))
    (hf_ray : ∀ ⦃a b : F⦄, PaperLib.PointedCone.SamePart C₂ a b → C₂.ehilbertDist a b = 0 →
      C₃.ehilbertDist (f a) (f b) = 0)
    (hg_ray : ∀ ⦃a b : E⦄, PaperLib.PointedCone.SamePart C₁ a b → C₁.ehilbertDist a b = 0 →
      C₂.ehilbertDist (g a) (g b) = 0) :
    coneContractionRatio C₁ C₃ (f ∘ g) ≤
      coneContractionRatio C₂ C₃ f * coneContractionRatio C₁ C₂ g := by
  refine coneContractionRatio_le fun x y hxy ↦ ?_
  calc C₃.ehilbertDist (f (g x)) (f (g y))
      ≤ coneContractionRatio C₂ C₃ f * C₂.ehilbertDist (g x) (g y) :=
          ehilbertDist_le_coneContractionRatio_mul hf_ray (hg hxy)
    _ ≤ coneContractionRatio C₂ C₃ f * (coneContractionRatio C₁ C₂ g * C₁.ehilbertDist x y) :=
          mul_le_mul_right (ehilbertDist_le_coneContractionRatio_mul hg_ray hxy) _
    _ = (coneContractionRatio C₂ C₃ f * coneContractionRatio C₁ C₂ g) * C₁.ehilbertDist x y :=
          (mul_assoc _ _ _).symm

theorem coneContractionRatio_le_one {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hC' : (C' : ConvexCone ℝ F).Salient)
    {L : E →ₗ[ℝ] F} (hL : C.map L ≤ C') :
    coneContractionRatio C C' L ≤ 1 := by
  refine coneContractionRatio_le fun x y hxy ↦ ?_
  have hLxy : PaperLib.PointedCone.SamePart C' (L x) (L y) := hxy.map hL
  rw [one_mul, ehilbertDist_of_samePart hLxy, ehilbertDist_of_samePart hxy]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 := (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero hC).mp hxy
    subst hy0; simp
  by_cases hLy0 : L y = 0
  · have hLx0 := (PaperLib.PointedCone.samePart_zero_right_iff_eq_zero hC').mp (hLy0 ▸ hLxy)
    rw [hLx0, hLy0, C'.hilbertDist_self]; exact hilbertDist_nonneg hC hxy
  have hm := coneLowerGauge_pos hC hxy hx0
  have hM := coneUpperGauge_pos hC hxy hx0
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨α, β, hα, hαβ, hxα, hxβ, hba⟩ := exists_brackets_div_lt_mul_exp hC hxy hx0 hδ
  obtain ⟨hxα', hxβ'⟩ := PaperLib.PointedCone.sub_smul_and_smul_sub_mem_of_map_le hL hxα hxβ
  have hd :=
    (coneLowerGauge_le_coneUpperGauge_of_brackets hC' hLxy.right_mem hLy0 hα hxα' hxβ').2.2.2
  have hlog : Real.log (β / α) ≤ C.hilbertDist x y + δ := by
    have hle := Real.log_le_log (div_pos (hα.trans_le hαβ) hα) hba.le
    rwa [Real.log_mul (div_pos hM hm).ne' (Real.exp_pos δ).ne', Real.log_exp,
      ← hilbertDist_def] at hle
  exact hd.trans hlog

end ExtendedHilbert

section BirkhoffHopfHelpers

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private lemma samePart_perturb_pair {C : PointedCone ℝ E} {u v : E}
    (hu : u ∈ C) (hv : v ∈ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    PaperLib.PointedCone.SamePart C (u + ε • v) (ε • u + v) := by
  have huε : u + ε • v ∈ C := C.add_mem hu (C.smul_mem hε0.le hv)
  have hvε : ε • u + v ∈ C := C.add_mem (C.smul_mem hε0.le hu) hv
  have hpos : 0 < ε⁻¹ - ε := sub_pos.mpr (lt_trans hε1 (one_lt_inv₀ hε0 |>.mpr hε1))
  have hi_pos : 0 < ε⁻¹ := inv_pos.mpr hε0
  refine (PaperLib.PointedCone.samePart_iff C _ _).mpr
    ⟨huε, hvε, ε⁻¹, ε⁻¹, hi_pos, hi_pos, ?_, ?_⟩
  · have hmem : (ε⁻¹ - ε) • u ∈ C := C.smul_mem hpos.le hu
    convert hmem using 1; simp only [smul_add, smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]
    module
  · have hmem : (ε⁻¹ - ε) • v ∈ C := C.smul_mem hpos.le hv
    convert hmem using 1; simp only [smul_add, smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]
    module

private lemma add_smul_ne_zero_of_mem_salient {C : PointedCone ℝ E}
    (hC : (C : ConvexCone ℝ E).Salient) {a b : E} (ha : a ∈ C) (ha0 : a ≠ 0) (hb : b ∈ C)
    {t : ℝ} (ht : 0 ≤ t) : a + t • b ≠ 0 := by
  intro h0
  have hneg : -a ∈ C := by
    have : -a = t • b := (eq_neg_of_add_eq_zero_right h0).symm
    rw [this]; exact C.smul_mem ht hb
  exact hC a ha ha0 hneg

private lemma pair_ray_hilbert_le {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {a b : E} (ha : a ∈ C) (ha0 : a ≠ 0) (hb : b ∈ C) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    PaperLib.PointedCone.SamePart C (a + t • b) (a + s • b) ∧
      C.hilbertDist (a + t • b) (a + s • b) ≤ Real.log (t / s) := by
  have ht : 0 < t := hs.trans_le hst
  have hat : a + t • b ∈ C := C.add_mem ha (C.smul_mem ht.le hb)
  have has : a + s • b ∈ C := C.add_mem ha (C.smul_mem hs.le hb)
  have has0 : a + s • b ≠ 0 := add_smul_ne_zero_of_mem_salient hC ha ha0 hb hs.le
  have hlo : (a + t • b) - (1 : ℝ) • (a + s • b) ∈ C := by
    have heq : (a + t • b) - (1 : ℝ) • (a + s • b) = (t - s) • b := by module
    rw [heq]; exact C.smul_mem (sub_nonneg.mpr hst) hb
  have hhi : (t / s) • (a + s • b) - (a + t • b) ∈ C := by
    have heq : (t / s) • (a + s • b) - (a + t • b) = (t / s - 1) • a := by
      simp only [smul_add, smul_smul, div_mul_cancel₀ _ hs.ne']; module
    rw [heq]; exact C.smul_mem (sub_nonneg.mpr ((one_le_div hs).mpr hst)) ha
  have hsame : PaperLib.PointedCone.SamePart C (a + t • b) (a + s • b) :=
    (PaperLib.PointedCone.samePart_iff C _ _).mpr
      ⟨hat, has, t / s, 1, div_pos ht hs, zero_lt_one, by simpa using hlo, hhi⟩
  have hd := (coneLowerGauge_le_coneUpperGauge_of_brackets hC has has0 zero_lt_one hlo hhi).2.2.2
  rw [div_one] at hd
  exact ⟨hsame, hd⟩

end BirkhoffHopfHelpers

section BirkhoffHopfEquality

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSub E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSub F] [ContinuousSMul ℝ F]

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSub E] [ContinuousSMul ℝ E] in
private lemma closed_cone_pair_limit {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC' : (C' : ConvexCone ℝ F).Salient) (hC'_closed : IsClosed (C' : Set F))
    {L : E →ₗ[ℝ] F} (hL : C.map L ≤ C')
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) (hLu0 : L u ≠ 0) (hLv0 : L v ≠ 0)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      C'.ehilbertDist (L (u + ε • v)) (L (ε • u + v)) ≤ ENNReal.ofReal Δ) :
    PaperLib.PointedCone.SamePart C' (L u) (L v) ∧ C'.hilbertDist (L u) (L v) ≤ Δ := by
  have hLu : L u ∈ C' := hL (mem_map.mpr ⟨u, hu, rfl⟩)
  have hLv : L v ∈ C' := hL (mem_map.mpr ⟨v, hv, rfl⟩)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hε0 (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε1 (k : ℕ) : ε k < 1 := by
    dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp [ε]; ring_nf
  let x : ℕ → F := fun k ↦ L u + ε k • L v
  let y : ℕ → F := fun k ↦ ε k • L u + L v
  have hx_eq (k : ℕ) : x k = L (u + ε k • v) := by simp [x, map_add, map_smul]
  have hy_eq (k : ℕ) : y k = L (ε k • u + v) := by simp [y, map_add, map_smul]
  have hsame (k : ℕ) : PaperLib.PointedCone.SamePart C' (x k) (y k) :=
    hx_eq k ▸ hy_eq k ▸ (samePart_perturb_pair hu hv (hε0 k) (hε1 k)).map hL
  have hx0 (k : ℕ) : x k ≠ 0 := add_smul_ne_zero_of_mem_salient hC' hLu hLu0 hLv (hε0 k).le
  have hy0 (k : ℕ) : y k ≠ 0 := by
    dsimp only [y]; rw [add_comm]
    exact add_smul_ne_zero_of_mem_salient hC' hLv hLv0 hLu (hε0 k).le
  have hd_le (k : ℕ) : C'.hilbertDist (x k) (y k) ≤ Δ := by
    have hb := hbound (ε k) (hε0 k) (hε1 k)
    rw [← hx_eq k, ← hy_eq k, ehilbertDist_of_samePart (hsame k)] at hb
    exact (ENNReal.ofReal_le_ofReal_iff hΔ).mp hb
  let m : ℕ → ℝ := fun k ↦ C'.coneLowerGauge (x k) (y k)
  let M : ℕ → ℝ := fun k ↦ C'.coneUpperGauge (x k) (y k)
  have hm_pos (k : ℕ) : 0 < m k := coneLowerGauge_pos hC' (hsame k) (hx0 k)
  have hM_pos (k : ℕ) : 0 < M k := coneUpperGauge_pos hC' (hsame k) (hx0 k)
  have hm_mem (k : ℕ) : x k - m k • y k ∈ C' :=
    sub_coneLowerGauge_smul_mem hC' hC'_closed (hsame k) (hx0 k)
  have hM_mem (k : ℕ) : M k • y k - x k ∈ C' :=
    coneUpperGauge_smul_sub_mem hC'_closed (hsame k).dominates_symm
  have hratio (k : ℕ) : M k ≤ Real.exp Δ * m k := by
    have hlog : Real.log (M k / m k) ≤ Δ := by simpa [hilbertDist_def] using hd_le k
    exact (div_le_iff₀ (hm_pos k)).mp
      ((Real.log_le_iff_le_exp (div_pos (hM_pos k) (hm_pos k))).mp hlog)
  have hm_bdd : ∃ b > 0, ∀ k, m k ≤ b := by
    by_contra! hnot
    have hstep : ∀ n : ℕ, ∃ k ≥ n, (n : ℝ) + 1 < m k := fun n ↦ by
      by_contra! hle
      let B : ℝ := max ((n : ℝ) + 1) ((Finset.range (n + 1)).sup' (by simp) m)
      have hB : 0 < B := lt_max_of_lt_left (by positivity)
      obtain ⟨k, hk⟩ := hnot B hB
      rcases le_or_gt k n with hkn | hkn
      · have hk1 : m k ≤ (Finset.range (n + 1)).sup' (by simp) m :=
          Finset.le_sup' m (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
        exact hk.not_ge (hk1.trans (le_max_right _ _))
      · exact hk.not_ge ((hle k hkn.le).trans (le_max_left _ _))
    choose φ hφn hφm using hstep
    have hφ_lim : Tendsto φ atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ hn.trans (hφn n)⟩
    have hm_inv : Tendsto (fun n ↦ (m (φ n))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop.mpr fun B ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt B
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hnB : B ≤ (n : ℝ) + 1 := by
        exact_mod_cast le_trans hN.le (by exact_mod_cast (by omega : N ≤ n + 1))
      exact hnB.trans (hφm n).le
    have hz_mem (n : ℕ) : (m (φ n))⁻¹ • x (φ n) - y (φ n) ∈ C' := by
      have hm_inv_pos := inv_pos.mpr (hm_pos (φ n))
      have hmem := C'.smul_mem hm_inv_pos.le (hm_mem (φ n))
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ (hm_pos (φ n)).ne', one_smul] at hmem
    have hz_lim : Tendsto (fun n ↦ (m (φ n))⁻¹ • x (φ n) - y (φ n)) atTop (𝓝 (- L v)) := by
      have heq (n : ℕ) : (m (φ n))⁻¹ • x (φ n) - y (φ n) =
          ((m (φ n))⁻¹ • L u + ((m (φ n))⁻¹ * ε (φ n)) • L v) - (ε (φ n) • L u + L v) := by
        simp [x, y, smul_add, smul_smul]
      simp_rw [heq]
      have hεφ := hε_lim.comp hφ_lim
      have ht := ((hm_inv.smul (tendsto_const_nhds (x := L u))).add
        ((hm_inv.mul hεφ).smul (tendsto_const_nhds (x := L v)))).sub
        ((hεφ.smul (tendsto_const_nhds (x := L u))).add (tendsto_const_nhds (x := L v)))
      simpa using ht
    have hneg : - L v ∈ C' := hC'_closed.mem_of_tendsto hz_lim (Eventually.of_forall hz_mem)
    exact hC' (L v) hLv hLv0 hneg
  have hM_bdd : ∃ a > 0, ∀ k, a ≤ M k := by
    by_contra! hnot
    have hstep : ∀ n : ℕ, ∃ k ≥ n, M k < 1 / ((n : ℝ) + 1) := fun n ↦ by
      by_contra! hge
      let a₀ := min (1 / ((n : ℝ) + 1)) ((Finset.range (n + 1)).inf' (by simp) M)
      have ha₀ : 0 < a₀ :=
        lt_min (by positivity) ((Finset.lt_inf'_iff (H := by simp)).mpr fun j _ ↦ hM_pos j)
      obtain ⟨k, hk⟩ := hnot a₀ ha₀
      rcases le_or_gt k n with hkn | hkn
      · have hle : a₀ ≤ M k := (min_le_right _ _).trans
          (Finset.inf'_le M (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
        exact hk.not_ge hle
      · exact hk.not_ge ((min_le_left _ _).trans (hge k hkn.le))
    choose ψ hψn hψM using hstep
    have hψ_lim : Tendsto ψ atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ hn.trans (hψn n)⟩
    have hM_lim : Tendsto (fun n ↦ M (ψ n)) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (hM_pos (ψ n)).le) (fun n ↦ (hψM n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hz_lim : Tendsto (fun n ↦ M (ψ n) • y (ψ n) - x (ψ n)) atTop (𝓝 (- L u)) := by
      have heq (n : ℕ) : M (ψ n) • y (ψ n) - x (ψ n) =
          ((M (ψ n) * ε (ψ n)) • L u + M (ψ n) • L v) - (L u + ε (ψ n) • L v) := by
        simp [x, y, smul_add, smul_smul]
      simp_rw [heq]
      have hεψ := hε_lim.comp hψ_lim
      have ht := (((hM_lim.mul hεψ).smul (tendsto_const_nhds (x := L u))).add
        (hM_lim.smul (tendsto_const_nhds (x := L v)))).sub
        ((tendsto_const_nhds (x := L u)).add (hεψ.smul (tendsto_const_nhds (x := L v))))
      simpa using ht
    have hneg : - L u ∈ C' :=
      hC'_closed.mem_of_tendsto hz_lim (Eventually.of_forall fun n ↦ hM_mem (ψ n))
    exact hC' (L u) hLu hLu0 hneg
  obtain ⟨b, hb, hm_le⟩ := hm_bdd
  obtain ⟨a, ha, ha_le⟩ := hM_bdd
  have hcomp : IsCompact (Set.Icc (a / Real.exp Δ) b ×ˢ Set.Icc a (Real.exp Δ * b)) :=
    isCompact_Icc.prod isCompact_Icc
  have hmem_pair (k : ℕ) :
      (m k, M k) ∈ Set.Icc (a / Real.exp Δ) b ×ˢ Set.Icc a (Real.exp Δ * b) := by
    refine ⟨⟨?_, hm_le k⟩, ⟨ha_le k, (hratio k).trans (mul_le_mul_of_nonneg_left (hm_le k)
      (Real.exp_pos Δ).le)⟩⟩
    exact (div_le_iff₀' (Real.exp_pos Δ)).mpr ((ha_le k).trans (hratio k))
  obtain ⟨⟨α, β⟩, ⟨hα_mem, hβ_mem⟩, σ, hσ_mono, hσ_lim⟩ := hcomp.tendsto_subseq hmem_pair
  have hσ_top : Tendsto σ atTop atTop := hσ_mono.tendsto_atTop
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos ha (Real.exp_pos Δ)) hα_mem.1
  have hβ_pos : 0 < β := lt_of_lt_of_le ha hβ_mem.1
  have hmσ : Tendsto (fun j ↦ m (σ j)) atTop (𝓝 α) := continuous_fst.tendsto _ |>.comp hσ_lim
  have hMσ : Tendsto (fun j ↦ M (σ j)) atTop (𝓝 β) := continuous_snd.tendsto _ |>.comp hσ_lim
  have hεσ : Tendsto (fun j ↦ ε (σ j)) atTop (𝓝 0) := hε_lim.comp hσ_top
  have hlo_lim : Tendsto (fun j ↦ x (σ j) - m (σ j) • y (σ j)) atTop (𝓝 (L u - α • L v)) := by
    have heq (j : ℕ) : x (σ j) - m (σ j) • y (σ j) =
        (L u + ε (σ j) • L v) - (m (σ j) • (ε (σ j) • L u + L v)) := rfl
    simp_rw [heq]
    have ht := ((tendsto_const_nhds (x := L u)).add (hεσ.smul (tendsto_const_nhds (x := L v)))).sub
      (hmσ.smul ((hεσ.smul (tendsto_const_nhds (x := L u))).add (tendsto_const_nhds (x := L v))))
    simpa using ht
  have hhi_lim : Tendsto (fun j ↦ M (σ j) • y (σ j) - x (σ j)) atTop (𝓝 (β • L v - L u)) := by
    have heq (j : ℕ) : M (σ j) • y (σ j) - x (σ j) =
        (M (σ j) • (ε (σ j) • L u + L v)) - (L u + ε (σ j) • L v) := rfl
    simp_rw [heq]
    have ht := (hMσ.smul ((hεσ.smul (tendsto_const_nhds (x := L u))).add
      (tendsto_const_nhds (x := L v)))).sub
      ((tendsto_const_nhds (x := L u)).add (hεσ.smul (tendsto_const_nhds (x := L v))))
    simpa using ht
  have hlo_mem : L u - α • L v ∈ C' :=
    hC'_closed.mem_of_tendsto hlo_lim (Eventually.of_forall fun j ↦ hm_mem (σ j))
  have hhi_mem : β • L v - L u ∈ C' :=
    hC'_closed.mem_of_tendsto hhi_lim (Eventually.of_forall fun j ↦ hM_mem (σ j))
  have hsame_uv : PaperLib.PointedCone.SamePart C' (L u) (L v) := by
    refine (PaperLib.PointedCone.samePart_iff C' _ _).mpr
      ⟨hLu, hLv, β, α⁻¹, hβ_pos, inv_pos.mpr hα_pos, ?_, hhi_mem⟩
    have hmem := C'.smul_mem (inv_pos.mpr hα_pos).le hlo_mem
    rwa [smul_sub, inv_smul_smul₀ hα_pos.ne'] at hmem
  refine ⟨hsame_uv, ?_⟩
  have hβ_le : β ≤ Real.exp Δ * α :=
    le_of_tendsto_of_tendsto' hMσ (tendsto_const_nhds.mul hmσ) fun j ↦ hratio (σ j)
  have hd_uv :=
    (coneLowerGauge_le_coneUpperGauge_of_brackets hC' hLv hLv0 hα_pos hlo_mem hhi_mem).2.2.2
  exact hd_uv.trans
    ((Real.log_le_iff_le_exp (div_pos hβ_pos hα_pos)).mpr ((div_le_iff₀ hα_pos).mpr hβ_le))

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSub E] [ContinuousSMul ℝ E] in
theorem eprojDiam_eq_nonneg {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC' : (C' : ConvexCone ℝ F).Salient) (hC'_closed : IsClosed (C' : Set F))
    {L : E →ₗ[ℝ] F} (hL : C.map L ≤ C') :
    eprojDiam C C' L =
      ⨆ (u ∈ C) (v ∈ C) (_ : L u ≠ 0 ∧ L v ≠ 0), C'.ehilbertDist (L u) (L v) := by
  refine le_antisymm (eprojDiam_le fun x y hxy ↦ ?_) ?_
  · have hLxy := hxy.map hL
    by_cases hLx0 : L x = 0
    · have hLy0 := (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero hC').mp (hLx0 ▸ hLxy)
      rw [hLx0, hLy0, C'.ehilbertDist_zero_zero]; exact zero_le
    · have hLy0 := SamePart.right_ne_zero hC' hLxy hLx0
      exact le_iSup_of_le x <| le_iSup_of_le hxy.left_mem <| le_iSup_of_le y <|
        le_iSup_of_le hxy.right_mem <| le_iSup_of_le ⟨hLx0, hLy0⟩ le_rfl
  · refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun ⟨hLu0, hLv0⟩ ↦ ?_
    by_cases htop : eprojDiam C C' L = ⊤
    · simp [htop]
    · set Δ := (eprojDiam C C' L).toReal
      have hΔ : 0 ≤ Δ := ENNReal.toReal_nonneg
      have heq : ENNReal.ofReal Δ = eprojDiam C C' L := ENNReal.ofReal_toReal htop
      have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
          C'.ehilbertDist (L (u + ε • v)) (L (ε • u + v)) ≤ ENNReal.ofReal Δ := fun ε hε0 hε1 ↦
        heq ▸ ehilbertDist_le_eprojDiam (samePart_perturb_pair hu hv hε0 hε1)
      obtain ⟨hsame, hd⟩ := closed_cone_pair_limit hC' hC'_closed hL hu hv hLu0 hLv0 hΔ hbound
      rw [ehilbertDist_of_samePart hsame, ← heq]
      exact ENNReal.ofReal_le_ofReal hd

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSub E] [ContinuousSMul ℝ E]
  [ContinuousAdd F] in
private lemma not_dominates_kappa_contr {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient)
    (hC' : (C' : ConvexCone ℝ F).Salient) (hC'_closed : IsClosed (C' : Set F))
    {L : E →ₗ[ℝ] F} (hL : C.map L ≤ C')
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (hLa0 : L a ≠ 0) (hLb0 : L b ≠ 0)
    (hnd : ¬ PaperLib.PointedCone.Dominates C' (L b) (L a))
    {κ : ℝ≥0∞} (hκ1 : κ < 1)
    (hκ : ∀ x y, PaperLib.PointedCone.SamePart C x y →
      C'.ehilbertDist (L x) (L y) ≤ κ * C.ehilbertDist x y) :
    False := by
  have ha0 : a ≠ 0 := fun h ↦ hLa0 (by simp [h])
  have hLa : L a ∈ C' := hL (mem_map.mpr ⟨a, ha, rfl⟩)
  have hLb : L b ∈ C' := hL (mem_map.mpr ⟨b, hb, rfl⟩)
  set a' := L a
  set b' := L b
  set c := κ.toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc1 : c < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hκ1)
  have hκ_eq : κ = ENNReal.ofReal c := (ENNReal.ofReal_toReal hκ1.ne_top).symm
  have hdist_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
      PaperLib.PointedCone.SamePart C' (a' + t • b') (a' + s • b') ∧
        C'.hilbertDist (a' + t • b') (a' + s • b') ≤ c * Real.log (t / s) := by
    obtain ⟨hsame, hdC⟩ := pair_ray_hilbert_le hC ha ha0 hb hs hst
    have hLxy : PaperLib.PointedCone.SamePart C' (a' + t • b') (a' + s • b') := by
      simpa [a', b', map_add, map_smul] using hsame.map hL
    have hlip := hκ (a + t • b) (a + s • b) hsame
    have hadd_eq (r : ℝ) : L (a + r • b) = a' + r • b' := by simp [a', b', map_add, map_smul]
    rw [hadd_eq t, hadd_eq s, ehilbertDist_of_samePart hLxy, ehilbertDist_of_samePart hsame,
      hκ_eq, ← ENNReal.ofReal_mul hc0] at hlip
    have hd_nonneg : 0 ≤ c * C.hilbertDist (a + t • b) (a + s • b) :=
      mul_nonneg hc0 (hilbertDist_nonneg hC hsame)
    exact ⟨hLxy, ((ENNReal.ofReal_le_ofReal_iff hd_nonneg).mp hlip).trans
      (mul_le_mul_of_nonneg_left hdC hc0)⟩
  have hm_le_one {s t : ℝ} (hs : 0 < s) (hst : s < t) :
      C'.coneLowerGauge (a' + t • b') (a' + s • b') ≤ 1 := by
    refine csSup_le ⟨0, le_rfl, by simpa using C'.add_mem hLa (C'.smul_mem (hs.trans hst).le hLb)⟩
      ?_
    rintro α ⟨_, hmem⟩
    by_contra! h1
    have hα1 : 0 < α - 1 := sub_pos.mpr h1
    have hrew : (a' + t • b') - α • (a' + s • b') = (t - α * s) • b' - (α - 1) • a' := by module
    rw [hrew] at hmem
    rcases lt_or_ge (t - α * s) 0 with hneg | hpos
    · have hcoeff : 0 ≤ (α * s - t) / (α - 1) := div_nonneg (by linarith) hα1.le
      have hsum : a' + ((α * s - t) / (α - 1)) • b' ∈ C' :=
        C'.add_mem hLa (C'.smul_mem hcoeff hLb)
      have hneg_mem : -(a' + ((α * s - t) / (α - 1)) • b') ∈ C' := by
        have hs_mem := C'.smul_mem (inv_pos.mpr hα1).le hmem
        convert hs_mem using 1
        simp only [smul_sub, smul_smul, inv_mul_cancel₀ hα1.ne', one_smul, inv_mul_eq_div]
        module
      exact hC' _ hsum (add_smul_ne_zero_of_mem_salient hC' hLa hLa0 hLb hcoeff) hneg_mem
    · refine hnd ⟨(t - α * s) / (α - 1), div_nonneg hpos hα1.le, ?_⟩
      have hs_mem := C'.smul_mem (inv_pos.mpr hα1).le hmem
      rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hα1.ne', one_smul,
        inv_mul_eq_div] at hs_mem
  have hlog_le_upper {s t : ℝ} (hs : 0 < s) (hst : s < t) {R : ℝ} (hR : 0 < R)
      (hM : R ≤ C'.coneUpperGauge (a' + t • b') (a' + s • b')) :
      Real.log R ≤ c * Real.log (t / s) := by
    obtain ⟨hsame, hle⟩ := hdist_le hs hst.le
    have hat0 : a' + t • b' ≠ 0 :=
      add_smul_ne_zero_of_mem_salient hC' hLa hLa0 hLb (hs.trans hst).le
    have hm_pos := coneLowerGauge_pos hC' hsame hat0
    have hd_ge : Real.log R ≤ C'.hilbertDist (a' + t • b') (a' + s • b') := by
      rw [hilbertDist_def]
      exact Real.log_le_log hR
        ((div_one R).symm.trans_le
          (div_le_div₀ (hR.trans_le hM).le hM hm_pos (hm_le_one hs hst)))
    exact hd_ge.trans hle
  by_cases hdom : PaperLib.PointedCone.Dominates C' a' b'
  · have hbdd : BddAbove {α : ℝ | 0 ≤ α ∧ a' - α • b' ∈ C'} := by
      by_contra hnot
      rw [not_bddAbove_iff] at hnot
      have hstep : ∀ n : ℕ, ∃ α : ℝ, (n : ℝ) + 1 ≤ α ∧ a' - α • b' ∈ C' := fun n ↦ by
        obtain ⟨α, hα, hlt⟩ := hnot ((n : ℝ) + 1)
        exact ⟨α, hlt.le, hα.2⟩
      choose α hαn hαmem using hstep
      have hα_pos (n : ℕ) : 0 < α n := lt_of_lt_of_le (by positivity) (hαn n)
      have hα_inv : Tendsto (fun n ↦ (α n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop.mpr fun B ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt B
          exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
            le_trans hN.le (le_trans (by exact_mod_cast (by omega : N ≤ n + 1)) (hαn n))⟩)
      have hz_mem (n : ℕ) : (α n)⁻¹ • a' - b' ∈ C' := by
        have hmem := C'.smul_mem (inv_pos.mpr (hα_pos n)).le (hαmem n)
        rwa [smul_sub, smul_smul, inv_mul_cancel₀ (hα_pos n).ne', one_smul] at hmem
      have hz_lim : Tendsto (fun n ↦ (α n)⁻¹ • a' - b') atTop (𝓝 (- b')) := by
        have ht := (hα_inv.smul (tendsto_const_nhds (x := a'))).sub (tendsto_const_nhds (x := b'))
        simpa using ht
      exact hC' b' hLb hLb0 (hC'_closed.mem_of_tendsto hz_lim (Eventually.of_forall hz_mem))
    let m' := C'.coneLowerGauge a' b'
    have hm'_nn : 0 ≤ m' := C'.coneLowerGauge_nonneg a' b'
    have hM_ge {s t : ℝ} (hs : 0 < s) (hst : s < t) :
        (t + m') / (s + m') ≤ C'.coneUpperGauge (a' + t • b') (a' + s • b') := by
      have ht : 0 < t := hs.trans hst
      refine le_csInf ⟨t / s, (div_pos ht hs).le, ?_⟩ fun β ⟨hβ0, hmem⟩ ↦ ?_
      · have heq : (t / s) • (a' + s • b') - (a' + t • b') = (t / s - 1) • a' := by
          simp only [smul_add, smul_smul, div_mul_cancel₀ _ hs.ne']; module
        rw [heq]; exact C'.smul_mem (sub_nonneg.mpr ((one_le_div hs).mpr hst.le)) hLa
      by_contra! hβ_lt
      have hβ_ts : β < t / s :=
        hβ_lt.trans_le ((div_le_div_iff₀ (by positivity) hs).mpr (by nlinarith))
      have hts_pos : 0 < t - β * s := sub_pos.mpr ((lt_div_iff₀ hs).mp hβ_ts)
      rcases le_or_gt β 1 with hβ1 | hβ1
      · have hsum : b' + ((1 - β) / (t - β * s)) • a' ∈ C' :=
          C'.add_mem hLb (C'.smul_mem (div_nonneg (sub_nonneg.mpr hβ1) hts_pos.le) hLa)
        have hneg_mem : -(b' + ((1 - β) / (t - β * s)) • a') ∈ C' := by
          have hs_mem := C'.smul_mem (inv_pos.mpr hts_pos).le hmem
          have hvec : -(b' + ((1 - β) / (t - β * s)) • a') =
              (t - β * s)⁻¹ • (β • (a' + s • b') - (a' + t • b')) := by
            rw [eq_inv_smul_iff₀ hts_pos.ne', smul_neg, smul_add, smul_smul,
              mul_div_cancel₀ _ hts_pos.ne', sub_smul, sub_smul, one_smul,
              smul_add, smul_smul]
            module
          rwa [hvec]
        exact hC' _ hsum
          (add_smul_ne_zero_of_mem_salient hC' hLb hLb0 hLa
            (div_nonneg (sub_nonneg.mpr hβ1) hts_pos.le)) hneg_mem
      · have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ1
        have hm'_lt : m' < (t - β * s) / (β - 1) := by
          rw [lt_div_iff₀ hβ1_pos]
          have hlt' : β * (s + m') < t + m' := (lt_div_iff₀ (by positivity)).mp hβ_lt
          linarith
        have hmem_a : a' - ((t - β * s) / (β - 1)) • b' ∈ C' := by
          have hs_mem := C'.smul_mem (inv_pos.mpr hβ1_pos).le hmem
          have hvec : a' - ((t - β * s) / (β - 1)) • b' =
              (β - 1)⁻¹ • (β • (a' + s • b') - (a' + t • b')) := by
            rw [eq_inv_smul_iff₀ hβ1_pos.ne', smul_sub, smul_smul,
              mul_div_cancel₀ _ hβ1_pos.ne', sub_smul, sub_smul, one_smul,
              smul_add, smul_smul]
            module
          rwa [hvec]
        have hle_m' : (t - β * s) / (β - 1) ≤ m' :=
          le_csSup hbdd ⟨div_nonneg hts_pos.le hβ1_pos.le, hmem_a⟩
        exact hm'_lt.not_ge hle_m'
    let k : ℝ := (Real.log 2 + 1) / (1 - c) + m' + 1
    have hk_pos : 0 < k := by positivity
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have hlog2_le : Real.log 2 < (1 - c) * k := by
      have h1 : (Real.log 2 + 1) / (1 - c) < k := by dsimp [k]; linarith
      calc Real.log 2 < Real.log 2 + 1 := lt_add_one _
        _ = (1 - c) * ((Real.log 2 + 1) / (1 - c)) := by rw [mul_div_cancel₀ _ h1c.ne']
        _ < (1 - c) * k := mul_lt_mul_of_pos_left h1 h1c
    let s : ℝ := Real.exp k
    let t : ℝ := Real.exp (2 * k)
    have hs_pos : 0 < s := Real.exp_pos k
    have hm'_le_s : m' ≤ s := by
      have hk1 := Real.add_one_le_exp k
      dsimp [s]; linarith [show (Real.log 2 + 1) / (1 - c) ≥ 0 by positivity]
    have hst : s < t := Real.exp_lt_exp.mpr (by linarith)
    have hR_ge : s / 2 ≤ (t + m') / (s + m') := by
      have ht_eq : t = s * s := by simp [s, t, ← Real.exp_add, two_mul]
      rw [ht_eq, div_le_div_iff₀ zero_lt_two (by positivity)]
      nlinarith
    have hR_pos : 0 < s / 2 := by positivity
    have hlog := hlog_le_upper hs_pos hst hR_pos (hR_ge.trans (hM_ge hs_pos hst))
    have hts_eq : t / s = s := by simp [s, t, ← Real.exp_sub, two_mul]
    rw [hts_eq, Real.log_div hs_pos.ne' two_ne_zero, Real.log_exp] at hlog
    linarith
  · have hM_ge : 2 ≤ C'.coneUpperGauge (a' + (2 : ℝ) • b') (a' + (1 : ℝ) • b') := by
      refine le_csInf ⟨2, by norm_num, ?_⟩ fun β ⟨_, hmem⟩ ↦ ?_
      · have heq : (2 : ℝ) • (a' + (1 : ℝ) • b') - (a' + (2 : ℝ) • b') = a' := by module
        rw [heq]; exact hLa
      by_contra! hβ2
      have hrew : β • (a' + (1 : ℝ) • b') - (a' + (2 : ℝ) • b') =
          (β - 1) • a' - (2 - β) • b' := by module
      rw [hrew] at hmem
      have h2β : 0 < 2 - β := sub_pos.mpr hβ2
      rcases le_or_gt β 1 with hβ1 | hβ1
      · have hcoeff : 0 ≤ (1 - β) / (2 - β) := div_nonneg (sub_nonneg.mpr hβ1) h2β.le
        have hsum : b' + ((1 - β) / (2 - β)) • a' ∈ C' :=
          C'.add_mem hLb (C'.smul_mem hcoeff hLa)
        have hneg_mem : -(b' + ((1 - β) / (2 - β)) • a') ∈ C' := by
          have hs_mem := C'.smul_mem (inv_pos.mpr h2β).le hmem
          convert hs_mem using 1
          simp only [smul_sub, smul_smul, inv_mul_cancel₀ h2β.ne', one_smul, inv_mul_eq_div]
          module
        exact hC' _ hsum (add_smul_ne_zero_of_mem_salient hC' hLb hLb0 hLa hcoeff) hneg_mem
      · refine hdom ⟨(β - 1) / (2 - β), div_nonneg (sub_nonneg.mpr hβ1.le) h2β.le, ?_⟩
        have hs_mem := C'.smul_mem (inv_pos.mpr h2β).le hmem
        rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h2β.ne', one_smul,
          inv_mul_eq_div] at hs_mem
    have hlog := hlog_le_upper zero_lt_one one_lt_two zero_lt_two hM_ge
    rw [div_one] at hlog
    exact hc1.not_ge ((le_mul_iff_one_le_left (Real.log_pos one_lt_two)).mp hlog)

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSub E] [ContinuousSMul ℝ E]
  [TopologicalSpace F] [ContinuousAdd F] [ContinuousSub F] [ContinuousSMul ℝ F] in
private lemma hilbertDist_pair_le_pair {C' : PointedCone ℝ F} (hC' : (C' : ConvexCone ℝ F).Salient)
    {a' b' : F} (ha' : a' ∈ C') (hb' : b' ∈ C') (ha'0 : a' ≠ 0)
    {m M m' M' : ℝ} (hm : 0 < m) (hmM : m < M) (hm' : 0 < m') (hmM' : m' ≤ M')
    (ha'm : a' - m' • b' ∈ C') (ha'M : M' • b' - a' ∈ C') :
    C'.hilbertDist (M • a' + m • b') (a' + b') ≤ Real.log (M' / m') := by
  have hM : 0 < M := hm.trans hmM
  have hM' : 0 < M' := hm'.trans_le hmM'
  have hMm : 0 < M - m := sub_pos.mpr hmM
  have hsum_mem : a' + b' ∈ C' := C'.add_mem ha' hb'
  have hsum_ne : a' + b' ≠ 0 := add_smul_ne_zero_of_mem_salient hC' ha' ha'0 hb' zero_le_one
    |> fun h ↦ by simpa using h
  let α : ℝ := (M * m' + m) / (m' + 1)
  let β : ℝ := (M * M' + m) / (M' + 1)
  have hα : 0 < α := by positivity
  have hlo : (M • a' + m • b') - α • (a' + b') ∈ C' := by
    have heq : (M • a' + m • b') - α • (a' + b') = ((M - m) / (m' + 1)) • (a' - m' • b') := by
      dsimp [α]
      have h1 : m' + 1 ≠ 0 := by positivity
      rw [smul_sub, smul_smul]
      have hc1 : M - (M * m' + m) / (m' + 1) = (M - m) / (m' + 1) := by field_simp; ring
      have hc2 : m - (M * m' + m) / (m' + 1) = -(((M - m) / (m' + 1)) * m') := by
        field_simp; ring
      calc (M • a' + m • b') - ((M * m' + m) / (m' + 1)) • (a' + b')
          = (M - (M * m' + m) / (m' + 1)) • a' + (m - (M * m' + m) / (m' + 1)) • b' := by
              module
        _ = ((M - m) / (m' + 1)) • a' - (((M - m) / (m' + 1)) * m') • b' := by
              rw [hc1, hc2, neg_smul, ← sub_eq_add_neg]
    rw [heq]; exact C'.smul_mem (div_nonneg hMm.le (by positivity)) ha'm
  have hhi : β • (a' + b') - (M • a' + m • b') ∈ C' := by
    have heq : β • (a' + b') - (M • a' + m • b') = ((M - m) / (M' + 1)) • (M' • b' - a') := by
      dsimp [β]
      have h1 : M' + 1 ≠ 0 := by positivity
      rw [smul_sub, smul_smul]
      have hc1 : (M * M' + m) / (M' + 1) - M = -((M - m) / (M' + 1)) := by field_simp; ring
      have hc2 : (M * M' + m) / (M' + 1) - m = ((M - m) / (M' + 1)) * M' := by field_simp; ring
      calc ((M * M' + m) / (M' + 1)) • (a' + b') - (M • a' + m • b')
          = ((M * M' + m) / (M' + 1) - M) • a' + ((M * M' + m) / (M' + 1) - m) • b' := by
              module
        _ = (((M - m) / (M' + 1)) * M') • b' - ((M - m) / (M' + 1)) • a' := by
              rw [hc1, hc2, neg_smul, add_comm, ← sub_eq_add_neg]
    rw [heq]; exact C'.smul_mem (div_nonneg hMm.le (by positivity)) ha'M
  have hd_le := (coneLowerGauge_le_coneUpperGauge_of_brackets hC' hsum_mem hsum_ne hα hlo hhi).2.2.2
  refine hd_le.trans ?_
  have hcross : β / α ≤ M' / m' := by
    rw [div_le_div_iff₀ hα hm']
    dsimp [α, β]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : M' * (M * m' + m) * (M' + 1) - (M * M' + m) * m' * (m' + 1) =
        (M * M' * m' + m * (m' + M' + 1)) * (M' - m') := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ M * M' * m' + m * (m' + M' + 1))
      (sub_nonneg.mpr hmM')]
  exact Real.log_le_log (div_pos (by positivity) hα) hcross

omit [ContinuousAdd E] [ContinuousAdd F] in
private lemma samePart_kappa_tanh_le {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hC_closed : IsClosed (C : Set E))
    (hC' : (C' : ConvexCone ℝ F).Salient) (hC'_closed : IsClosed (C' : Set F))
    {L : E →ₗ[ℝ] F} (hL : C.map L ≤ C')
    {κ : ℝ≥0∞} (hκ1 : κ < 1)
    (hκ : ∀ x y, PaperLib.PointedCone.SamePart C x y →
      C'.ehilbertDist (L x) (L y) ≤ κ * C.ehilbertDist x y)
    {u v : E} (huv : PaperLib.PointedCone.SamePart C u v)
    (hd_pos : 0 < C'.hilbertDist (L u) (L v)) :
    PaperLib.PointedCone.SamePart C' (L u) (L v) ∧
      Real.tanh (C'.hilbertDist (L u) (L v) / 4) ≤ κ.toReal := by
  have hLuv : PaperLib.PointedCone.SamePart C' (L u) (L v) := huv.map hL
  refine ⟨hLuv, ?_⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    have hv0 := (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero hC).mp huv
    subst hv0
    simp at hd_pos
  have hv0 : v ≠ 0 := SamePart.right_ne_zero hC huv hu0
  have hLu0 : L u ≠ 0 := by
    rintro h
    have hLv0 := (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero hC').mp (h ▸ hLuv)
    rw [h, hLv0, C'.hilbertDist_self] at hd_pos
    exact lt_irrefl 0 hd_pos
  have hLv0 : L v ≠ 0 := SamePart.right_ne_zero hC' hLuv hLu0
  set m := C.coneLowerGauge u v
  set M := C.coneUpperGauge u v
  have hm_pos : 0 < m := coneLowerGauge_pos hC huv hu0
  have hmM_le : m ≤ M := coneLowerGauge_le_coneUpperGauge hC huv hu0
  have ha_mem : u - m • v ∈ C := sub_coneLowerGauge_smul_mem hC hC_closed huv hu0
  have hb_mem : M • v - u ∈ C := coneUpperGauge_smul_sub_mem hC_closed huv.dominates_symm
  have hmM : m < M := by
    refine lt_of_le_of_ne hmM_le fun heq ↦ ?_
    have hsub1 : u - m • v ∈ C := ha_mem
    have hsub2 : m • v - u ∈ C := heq ▸ hb_mem
    have hu_eq : u = m • v := sub_eq_zero.mp (by
      by_contra hne
      exact hC _ hsub1 hne (by simpa [neg_sub] using hsub2))
    rw [hu_eq, map_smul, C'.hilbertDist_smul_left hm_pos, C'.hilbertDist_self] at hd_pos
    exact lt_irrefl 0 hd_pos
  set a := u - m • v
  set b := M • v - u
  have hLa0 : L a ≠ 0 := by
    intro h
    have hLu_eq : L u = m • L v := sub_eq_zero.mp (by simpa [a, map_sub, map_smul] using h)
    rw [hLu_eq, C'.hilbertDist_smul_left hm_pos, C'.hilbertDist_self] at hd_pos
    exact lt_irrefl 0 hd_pos
  have hLb0 : L b ≠ 0 := by
    intro h
    have hLu_eq : L u = M • L v := (sub_eq_zero.mp (by simpa [b, map_sub, map_smul] using h)).symm
    rw [hLu_eq, C'.hilbertDist_smul_left (hm_pos.trans hmM), C'.hilbertDist_self] at hd_pos
    exact lt_irrefl 0 hd_pos
  have hLa_mem : L a ∈ C' := hL (mem_map.mpr ⟨a, ha_mem, rfl⟩)
  have hLb_mem : L b ∈ C' := hL (mem_map.mpr ⟨b, hb_mem, rfl⟩)
  have hsame_ab : PaperLib.PointedCone.SamePart C' (L a) (L b) := by
    by_contra hns
    rw [PaperLib.PointedCone.samePart_iff] at hns
    push Not at hns
    have hnd : ¬ PaperLib.PointedCone.Dominates C' (L b) (L a) ∨
        ¬ PaperLib.PointedCone.Dominates C' (L a) (L b) := by
      by_contra! hall
      obtain ⟨r₁, hr₁, h₁⟩ := hall.1
      obtain ⟨r₂, hr₂, h₂⟩ := hall.2
      have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ fun h0 ↦ by
        have hneg : -(L a) ∈ C' := by simpa [← h0] using h₁
        exact hC' (L a) hLa_mem hLa0 hneg
      have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂ fun h0 ↦ by
        have hneg : -(L b) ∈ C' := by simpa [← h0] using h₂
        exact hC' (L b) hLb_mem hLb0 hneg
      exact hns hLa_mem hLb_mem r₁ r₂ hr₁_pos hr₂_pos h₂ h₁
    rcases hnd with hnd1 | hnd2
    · exact not_dominates_kappa_contr hC hC' hC'_closed hL ha_mem hb_mem hLa0 hLb0 hnd1 hκ1 hκ
    · exact not_dominates_kappa_contr hC hC' hC'_closed hL hb_mem ha_mem hLb0 hLa0 hnd2 hκ1 hκ
  set a' := L a
  set b' := L b
  set m' := C'.coneLowerGauge a' b'
  set M' := C'.coneUpperGauge a' b'
  have hm'_pos : 0 < m' := coneLowerGauge_pos hC' hsame_ab hLa0
  have hmM' : m' ≤ M' := coneLowerGauge_le_coneUpperGauge hC' hsame_ab hLa0
  have hM'_pos : 0 < M' := hm'_pos.trans_le hmM'
  have hm'_mem : a' - m' • b' ∈ C' := sub_coneLowerGauge_smul_mem hC' hC'_closed hsame_ab hLa0
  have hM'_mem : M' • b' - a' ∈ C' := coneUpperGauge_smul_sub_mem hC'_closed hsame_ab.dominates_symm
  have hMm : 0 < M - m := sub_pos.mpr hmM
  have hLu_eq : (M - m) • L u = M • a' + m • b' := by
    simp only [a', b', a, b, map_sub, map_smul]; module
  have hLv_eq : (M - m) • L v = a' + b' := by
    simp only [a', b', a, b, map_sub, map_smul]; module
  have hd_uv_le_ab : C'.hilbertDist (L u) (L v) ≤ C'.hilbertDist a' b' := by
    rw [← C'.hilbertDist_smul hMm hMm (L u) (L v), hLu_eq, hLv_eq, C'.hilbertDist_def a' b']
    exact hilbertDist_pair_le_pair hC' hLa_mem hLb_mem hLa0 hm_pos hmM hm'_pos hmM'
      hm'_mem hM'_mem
  set θ : ℝ := C'.hilbertDist a' b' / 4
  have hθ_pos : 0 < θ := div_pos (hd_pos.trans_le hd_uv_le_ab) (by norm_num)
  have hab_eq : C'.hilbertDist a' b' = 4 * θ := by ring
  set c : ℝ := κ.toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hκ_eq : κ = ENNReal.ofReal c := (ENNReal.ofReal_toReal hκ1.ne_top).symm
  have ha0 : a ≠ 0 := fun h ↦ hLa0 (by dsimp [a']; rw [h, map_zero])
  have hm_ray_le {s t : ℝ} (hs : 0 < s) (hst : s < t) :
      C'.coneLowerGauge (a' + t • b') (a' + s • b') ≤ (t + M') / (s + M') := by
    have hmem0 : (a' + t • b') - (0 : ℝ) • (a' + s • b') ∈ C' := by
      simpa using C'.add_mem hLa_mem (C'.smul_mem (hs.trans hst).le hLb_mem)
    refine csSup_le ⟨0, le_rfl, hmem0⟩ ?_
    rintro α ⟨_, hmem⟩
    rcases le_or_gt α 1 with hα1 | hα1
    · exact hα1.trans ((one_le_div (by positivity)).mpr (by linarith))
    · have hα1_pos : 0 < α - 1 := sub_pos.mpr hα1
      rcases le_or_gt t (α * s) with hts | hts
      · exfalso
        have hsum : (α - 1) • a' + (α * s - t) • b' ∈ C' :=
          C'.add_mem (C'.smul_mem hα1_pos.le hLa_mem)
            (C'.smul_mem (sub_nonneg.mpr hts) hLb_mem)
        have hneg_mem : -((α - 1) • a' + (α * s - t) • b') ∈ C' := by
          convert hmem using 1; module
        have hne : (α - 1) • a' + (α * s - t) • b' ≠ 0 := by
          have := add_smul_ne_zero_of_mem_salient hC' hLa_mem hLa0 hLb_mem
            (div_nonneg (sub_nonneg.mpr hts) hα1_pos.le)
          have hsmul : (α - 1) • a' + (α * s - t) • b' =
              (α - 1) • (a' + ((α * s - t) / (α - 1)) • b') := by
            rw [smul_add, smul_smul, mul_div_cancel₀ _ hα1_pos.ne']
          rw [hsmul]
          exact smul_ne_zero hα1_pos.ne' this
        exact hC' _ hsum hne hneg_mem
      · have hts_pos : 0 < t - α * s := sub_pos.mpr hts
        have hM'_le : M' ≤ (t - α * s) / (α - 1) := by
          refine coneUpperGauge_le (div_nonneg hts_pos.le hα1_pos.le) ?_
          have hs_mem := C'.smul_mem (inv_pos.mpr hα1_pos).le hmem
          have hvec : ((t - α * s) / (α - 1)) • b' - a' =
              (α - 1)⁻¹ • (a' + t • b' - α • (a' + s • b')) := by
            rw [eq_inv_smul_iff₀ hα1_pos.ne', smul_sub, smul_smul,
              mul_div_cancel₀ _ hα1_pos.ne', sub_smul, sub_smul, one_smul,
              smul_add, smul_smul]
            module
          rwa [hvec]
        rw [le_div_iff₀ hα1_pos] at hM'_le
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hM_ray_ge {s t : ℝ} (hs : 0 < s) (hst : s < t) :
      (t + m') / (s + m') ≤ C'.coneUpperGauge (a' + t • b') (a' + s • b') := by
    have ht : 0 < t := hs.trans hst
    refine le_csInf ⟨t / s, (div_pos ht hs).le, ?_⟩ fun β ⟨_, hmem⟩ ↦ ?_
    · have heq : (t / s) • (a' + s • b') - (a' + t • b') = (t / s - 1) • a' := by
        simp only [smul_add, smul_smul, div_mul_cancel₀ _ hs.ne']; module
      rw [heq]; exact C'.smul_mem (sub_nonneg.mpr ((one_le_div hs).mpr hst.le)) hLa_mem
    by_contra! hβ_lt
    have hβ_ts : β < t / s :=
      hβ_lt.trans_le ((div_le_div_iff₀ (by positivity) hs).mpr (by nlinarith))
    have hts_pos : 0 < t - β * s := sub_pos.mpr ((lt_div_iff₀ hs).mp hβ_ts)
    rcases le_or_gt β 1 with hβ1 | hβ1
    · have hsum : b' + ((1 - β) / (t - β * s)) • a' ∈ C' :=
        C'.add_mem hLb_mem (C'.smul_mem (div_nonneg (sub_nonneg.mpr hβ1) hts_pos.le) hLa_mem)
      have hneg_mem : -(b' + ((1 - β) / (t - β * s)) • a') ∈ C' := by
        have hs_mem := C'.smul_mem (inv_pos.mpr hts_pos).le hmem
        have hvec : -(b' + ((1 - β) / (t - β * s)) • a') =
            (t - β * s)⁻¹ • (β • (a' + s • b') - (a' + t • b')) := by
          rw [eq_inv_smul_iff₀ hts_pos.ne', smul_neg, smul_add, smul_smul,
            mul_div_cancel₀ _ hts_pos.ne', sub_smul, sub_smul, one_smul,
            smul_add, smul_smul]
          module
        rwa [hvec]
      exact hC' _ hsum
        (add_smul_ne_zero_of_mem_salient hC' hLb_mem hLb0 hLa_mem
          (div_nonneg (sub_nonneg.mpr hβ1) hts_pos.le)) hneg_mem
    · have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ1
      have hm'_lt : m' < (t - β * s) / (β - 1) := by
        rw [lt_div_iff₀ hβ1_pos]
        have hlt' : β * (s + m') < t + m' := (lt_div_iff₀ (by positivity)).mp hβ_lt
        linarith
      have hmem_a : a' - ((t - β * s) / (β - 1)) • b' ∈ C' := by
        have hs_mem := C'.smul_mem (inv_pos.mpr hβ1_pos).le hmem
        have hvec : a' - ((t - β * s) / (β - 1)) • b' =
            (β - 1)⁻¹ • (β • (a' + s • b') - (a' + t • b')) := by
          rw [eq_inv_smul_iff₀ hβ1_pos.ne', smul_sub, smul_smul,
            mul_div_cancel₀ _ hβ1_pos.ne', sub_smul, sub_smul, one_smul,
            smul_add, smul_smul]
          module
        rwa [hvec]
      have hle_m' : (t - β * s) / (β - 1) ≤ m' :=
        (coneLowerGauge_le_coneUpperGauge_of_brackets hC' hLb_mem hLb0
          (div_pos hts_pos hβ1_pos) hmem_a hM'_mem).1
      exact hm'_lt.not_ge hle_m'
  set r : ℝ := Real.sqrt (m' * M')
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hm'_pos hM'_pos)
  have h2θ : Real.exp (2 * θ) = Real.sqrt (M' / m') := by
    have h4θ : Real.exp (4 * θ) = M' / m' := by
      rw [← hab_eq, C'.hilbertDist_def, Real.exp_log (div_pos hM'_pos hm'_pos)]
    have hsq : Real.exp (2 * θ) ^ 2 = M' / m' := by
      rw [sq, ← Real.exp_add, show 2 * θ + 2 * θ = 4 * θ by ring, h4θ]
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hm'_eq_r : m' = r * Real.exp (-(2 * θ)) := by
    rw [Real.exp_neg, h2θ,
      eq_mul_inv_iff_mul_eq₀ (Real.sqrt_pos.mpr (div_pos hM'_pos hm'_pos)).ne']
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt (div_pos hM'_pos hm'_pos).le,
      Real.sq_sqrt (mul_pos hm'_pos hM'_pos).le]
    field_simp [hm'_pos.ne']
  have hM'_eq_r : M' = r * Real.exp (2 * θ) := by
    rw [h2θ]
    refine (sq_eq_sq₀ hM'_pos.le (by positivity)).mp ?_
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt (mul_pos hm'_pos hM'_pos).le,
      Real.sq_sqrt (div_pos hM'_pos hm'_pos).le]
    field_simp [hm'_pos.ne']
  have hdiff_bound {δ : ℝ} (hδ : 0 < δ) :
      (Real.log (Real.cosh (θ + δ / 2)) - Real.log (Real.cosh (θ - δ / 2))) / δ ≤ c := by
    let s : ℝ := r * Real.exp (-δ)
    let t : ℝ := r * Real.exp δ
    have hs_pos : 0 < s := by positivity
    have hst : s < t := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hr_pos
    obtain ⟨hsame_C, hdC⟩ := pair_ray_hilbert_le hC ha_mem ha0 hb_mem hs_pos hst.le
    have hLxy : PaperLib.PointedCone.SamePart C' (a' + t • b') (a' + s • b') := by
      simpa [a', b', map_add, map_smul] using hsame_C.map hL
    have hlip := hκ (a + t • b) (a + s • b) hsame_C
    have hadd_eq (x : ℝ) : L (a + x • b) = a' + x • b' := by simp [a', b', map_add, map_smul]
    rw [hadd_eq t, hadd_eq s, ehilbertDist_of_samePart hLxy, ehilbertDist_of_samePart hsame_C,
      hκ_eq, ← ENNReal.ofReal_mul hc0] at hlip
    have hd_nonneg : 0 ≤ c * C.hilbertDist (a + t • b) (a + s • b) :=
      mul_nonneg hc0 (hilbertDist_nonneg hC hsame_C)
    have hupper : C'.hilbertDist (a' + t • b') (a' + s • b') ≤ c * (2 * δ) := by
      have hts : Real.log (t / s) = 2 * δ := by
        simp [s, t, mul_div_mul_left _ _ hr_pos.ne', ← Real.exp_sub]
        ring
      exact ((ENNReal.ofReal_le_ofReal_iff hd_nonneg).mp hlip).trans
        (mul_le_mul_of_nonneg_left (hts ▸ hdC) hc0)
    have hat0 : a' + t • b' ≠ 0 :=
      add_smul_ne_zero_of_mem_salient hC' hLa_mem hLa0 hLb_mem (hs_pos.trans hst).le
    have hm_ray_pos : 0 < C'.coneLowerGauge (a' + t • b') (a' + s • b') :=
      coneLowerGauge_pos hC' hLxy hat0
    have hM_ray_pos : 0 < C'.coneUpperGauge (a' + t • b') (a' + s • b') :=
      coneUpperGauge_pos hC' hLxy hat0
    have hcosh_id (x y : ℝ) :
        (Real.exp x + Real.exp (-y)) * (Real.exp (-x) + Real.exp y) =
          4 * Real.cosh ((y + x) / 2) ^ 2 := by
      have he1 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he2 : Real.exp (-y) * Real.exp y = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have he3 : Real.exp x * Real.exp y = Real.exp (y + x) := by
        rw [← Real.exp_add, add_comm]
      have he4 : Real.exp (-y) * Real.exp (-x) = Real.exp (-(y + x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he5 : Real.exp ((y + x) / 2) * Real.exp (-((y + x) / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hsq1 : Real.exp ((y + x) / 2) ^ 2 = Real.exp (y + x) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have hsq2 : Real.exp (-((y + x) / 2)) ^ 2 = Real.exp (-(y + x)) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [Real.cosh_eq, div_pow, add_sq, hsq1, hsq2]
      calc (Real.exp x + Real.exp (-y)) * (Real.exp (-x) + Real.exp y)
          = Real.exp x * Real.exp (-x) + Real.exp x * Real.exp y +
              Real.exp (-y) * Real.exp (-x) + Real.exp (-y) * Real.exp y := by ring
        _ = 1 + Real.exp (y + x) + Real.exp (-(y + x)) + 1 := by rw [he1, he2, he3, he4]
        _ = 4 * ((Real.exp (y + x) + 2 * Real.exp ((y + x) / 2) *
              Real.exp (-((y + x) / 2)) + Real.exp (-(y + x))) / 2 ^ 2) := by
            rw [mul_assoc, he5]; ring
    have hfrac_eq : ((t + m') / (s + m')) / ((t + M') / (s + M')) =
        (Real.cosh (θ + δ / 2) / Real.cosh (θ - δ / 2)) ^ 2 := by
      have hnum : (t + m') * (s + M') = r ^ 2 * (4 * Real.cosh (θ + δ / 2) ^ 2) := by
        have hid := hcosh_id δ (2 * θ)
        rw [show (2 * θ + δ) / 2 = θ + δ / 2 by ring] at hid
        dsimp [s, t]
        rw [hm'_eq_r, hM'_eq_r, ← hid]
        ring
      have hden : (s + m') * (t + M') = r ^ 2 * (4 * Real.cosh (θ - δ / 2) ^ 2) := by
        have hid := hcosh_id (-δ) (2 * θ)
        rw [show (2 * θ + -δ) / 2 = θ - δ / 2 by ring, neg_neg] at hid
        dsimp [s, t]
        rw [hm'_eq_r, hM'_eq_r, ← hid]
        ring
      have hdiv : ((t + m') / (s + m')) / ((t + M') / (s + M')) =
          ((t + m') * (s + M')) / ((s + m') * (t + M')) := by
        field_simp
      rw [hdiv, hnum, hden, mul_div_mul_left _ _ (by positivity),
        mul_div_mul_left _ _ (by norm_num), div_pow]
    have hlog_cosh : 2 * (Real.log (Real.cosh (θ + δ / 2)) - Real.log (Real.cosh (θ - δ / 2))) ≤
        C'.hilbertDist (a' + t • b') (a' + s • b') := by
      have hle_ratio : ((t + m') / (s + m')) / ((t + M') / (s + M')) ≤
          C'.coneUpperGauge (a' + t • b') (a' + s • b') /
            C'.coneLowerGauge (a' + t • b') (a' + s • b') :=
        div_le_div₀ (by positivity) (hM_ray_ge hs_pos hst) hm_ray_pos (hm_ray_le hs_pos hst)
      have hlog_mono := Real.log_le_log (by positivity) hle_ratio
      rw [← C'.hilbertDist_def] at hlog_mono
      rw [hfrac_eq, Real.log_pow, Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
        at hlog_mono
      simpa [Nat.cast_ofNat] using hlog_mono
    have h2 : 2 * (Real.log (Real.cosh (θ + δ / 2)) - Real.log (Real.cosh (θ - δ / 2))) ≤
        2 * (c * δ) := by linarith
    exact (div_le_iff₀ hδ).mpr (by linarith)
  have hderiv : HasDerivAt (fun x ↦ Real.log (Real.cosh x)) (Real.tanh θ) θ :=
    Real.hasDerivAt_log_cosh θ
  have htend_base : Tendsto (fun h : ℝ ↦ (Real.log (Real.cosh (θ + h)) -
      Real.log (Real.cosh θ)) / h) (𝓝[≠] 0) (𝓝 (Real.tanh θ)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have htend1 : Tendsto (fun δ : ℝ ↦ (Real.log (Real.cosh (θ + δ / 2)) -
      Real.log (Real.cosh θ)) / δ) (𝓝[>] 0) (𝓝 (Real.tanh θ / 2)) := by
    have hhalf : Tendsto (fun δ : ℝ ↦ δ / 2) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.div_const 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.trans_eq
          (by simp))
        (eventually_nhdsWithin_iff.mpr
          (Eventually.of_forall fun δ (hδ : 0 < δ) ↦ (half_pos hδ).ne'))
    have hcomp := (htend_base.comp hhalf).div_const 2
    refine hcomp.congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ (hδ : 0 < δ) ↦ ?_))
    dsimp only [Function.comp_def]
    ring
  have htend2 : Tendsto (fun δ : ℝ ↦ (Real.log (Real.cosh θ) -
      Real.log (Real.cosh (θ - δ / 2))) / δ) (𝓝[>] 0) (𝓝 (Real.tanh θ / 2)) := by
    have hnhalf : Tendsto (fun δ : ℝ ↦ -(δ / 2)) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.div_const 2).neg).tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.trans_eq
          (by simp))
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ (hδ : 0 < δ) ↦
          neg_ne_zero.mpr (half_pos hδ).ne'))
    have hcomp := (htend_base.comp hnhalf).div_const 2
    refine hcomp.congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ (hδ : 0 < δ) ↦ ?_))
    dsimp only [Function.comp_def]
    rw [← sub_eq_add_neg]
    ring
  have htend_sum : Tendsto (fun δ : ℝ ↦
      (Real.log (Real.cosh (θ + δ / 2)) - Real.log (Real.cosh (θ - δ / 2))) / δ)
      (𝓝[>] 0) (𝓝 (Real.tanh θ)) := by
    have hadd := htend1.add htend2
    rw [add_halves] at hadd
    refine hadd.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ _ ↦ ?_))
    ring
  have hle_c : Real.tanh θ ≤ c :=
    le_of_tendsto htend_sum (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ ↦
      hdiff_bound hδ))
  have hmono := Real.tanh_strictMono.monotone
    (div_le_div_of_nonneg_right hd_uv_le_ab (by norm_num : (0 : ℝ) ≤ 4))
  exact hmono.trans hle_c

omit [ContinuousAdd E] in
/-- **Birkhoff–Hopf Contraction Theorem** (Eveson–Nussbaum 1995): for any cone-preserving linear
map $L : E \to F$ between closed salient pointed cones $C \subseteq E$ and $C' \subseteq F$ in
real topological vector spaces,
$$\kappa_{C, C'}(L) = \tanh\!\left(\frac{\Delta_{C, C'}(L)}{4}\right)$$
with $\tanh(\infty) = 1$. -/
theorem birkhoffHopf_eq_tanhExt {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hC_closed : IsClosed (C : Set E))
    (hC' : (C' : ConvexCone ℝ F).Salient) (hC'_closed : IsClosed (C' : Set F))
    {L : E →ₗ[ℝ] F} (hL : C.map L ≤ C') :
    coneContractionRatio C C' L = tanhExt (eprojDiam C C' L / 4) := by
  refine le_antisymm ?_ ?_
  · by_cases htop : eprojDiam C C' L = ⊤
    · rw [htop, ENNReal.top_div_of_ne_top (by norm_num), tanhExt_top]
      exact coneContractionRatio_le_one hC hC' hL
    · set Δ : ℝ := (eprojDiam C C' L).toReal
      have hΔ : 0 ≤ Δ := ENNReal.toReal_nonneg
      have hΔ_eq : eprojDiam C C' L = ENNReal.ofReal Δ := (ENNReal.ofReal_toReal htop).symm
      have hdiam_bound : ∀ u ∈ C, L u ≠ 0 → ∀ v ∈ C, L v ≠ 0 →
          PaperLib.PointedCone.SamePart C' (L u) (L v) ∧ C'.hilbertDist (L u) (L v) ≤ Δ := by
        intro u hu hLu v hv hLv
        have hnonneg := eprojDiam_eq_nonneg hC' hC'_closed hL
        have hbound : C'.ehilbertDist (L u) (L v) ≤ eprojDiam C C' L := by
          rw [hnonneg]
          exact le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le v <|
            le_iSup_of_le hv <| le_iSup_of_le ⟨hLu, hLv⟩ le_rfl
        have hne_top : C'.ehilbertDist (L u) (L v) ≠ ⊤ :=
          ne_top_of_le_ne_top htop hbound
        have hsame := ehilbertDist_ne_top_iff.mp hne_top
        rw [ehilbertDist_of_samePart hsame, hΔ_eq, ENNReal.ofReal_le_ofReal_iff hΔ] at hbound
        exact ⟨hsame, hbound⟩
      have htanh_eq : tanhExt (eprojDiam C C' L / 4) = ENNReal.ofReal (Real.tanh (Δ / 4)) := by
        rw [hΔ_eq, ← ENNReal.ofReal_ofNat (n := 4),
          ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
          tanhExt_ofReal (by positivity)]
      rw [htanh_eq]
      refine coneContractionRatio_le fun x y hxy ↦ ?_
      have hLxy := hxy.map hL
      rw [ehilbertDist_of_samePart hLxy, ehilbertDist_of_samePart hxy,
        ← ENNReal.ofReal_mul (Real.tanh_nonneg (by positivity))]
      exact ENNReal.ofReal_le_ofReal (hilbertDist_map_le_tanh hC hC' hΔ hdiam_bound hxy)
  · refine le_coneContractionRatio fun κ hκ ↦ ?_
    rcases le_or_gt 1 κ with hκ1 | hκ1
    · exact (tanhExt_le_one _).trans hκ1
    · set c : ℝ := κ.toReal
      have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
      have hc1 : c < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hκ1)
      have hκ_eq : κ = ENNReal.ofReal c := (ENNReal.ofReal_toReal hκ1.ne_top).symm
      set R : ℝ := 2 * Real.log ((1 + c) / (1 - c))
      have h1c : 0 < 1 - c := sub_pos.mpr hc1
      have hratio_ge : 1 ≤ (1 + c) / (1 - c) := (one_le_div h1c).mpr (by linarith)
      have hR0 : 0 ≤ R := mul_nonneg (by norm_num) (Real.log_nonneg hratio_ge)
      have hR_tanh : Real.tanh (R / 4) = c := by
        have hhalf : Real.exp (R / 2) = (1 + c) / (1 - c) := by
          rw [show R / 2 = Real.log ((1 + c) / (1 - c)) by dsimp [R]; ring,
            Real.exp_log (div_pos (by linarith) h1c)]
        rw [Real.tanh_eq, Real.exp_neg]
        have hsq : Real.exp (R / 4) * Real.exp (R / 4) = Real.exp (R / 2) := by
          rw [← Real.exp_add]; ring_nf
        have hexp : 0 < Real.exp (R / 4) := Real.exp_pos _
        calc (Real.exp (R / 4) - (Real.exp (R / 4))⁻¹) /
              (Real.exp (R / 4) + (Real.exp (R / 4))⁻¹)
            = (Real.exp (R / 4) * Real.exp (R / 4) - 1) /
                (Real.exp (R / 4) * Real.exp (R / 4) + 1) := by field_simp
          _ = ((1 + c) / (1 - c) - 1) / ((1 + c) / (1 - c) + 1) := by rw [hsq, hhalf]
          _ = c := by field_simp [h1c.ne']; ring
      have hdiam_le : eprojDiam C C' L ≤ ENNReal.ofReal R := by
        refine eprojDiam_le fun u v huv ↦ ?_
        have hLuv : PaperLib.PointedCone.SamePart C' (L u) (L v) := huv.map hL
        rw [ehilbertDist_of_samePart hLuv]
        apply ENNReal.ofReal_le_ofReal
        by_cases hd0 : C'.hilbertDist (L u) (L v) ≤ 0
        · exact hd0.trans hR0
        · push Not at hd0
          have htanh := (samePart_kappa_tanh_le hC hC_closed hC' hC'_closed hL hκ1 hκ huv hd0).2
          change Real.tanh (C'.hilbertDist (L u) (L v) / 4) ≤ c at htanh
          rw [← hR_tanh] at htanh
          have hdiv := Real.tanh_strictMono.le_iff_le.mp htanh
          linarith
      have hmono := tanhExt_monotone
        (ENNReal.div_le_div_right hdiam_le (4 : ℝ≥0∞))
      have hR_div : ENNReal.ofReal R / 4 = ENNReal.ofReal (R / 4) := by
        rw [← ENNReal.ofReal_ofNat (n := 4),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      rwa [hR_div, tanhExt_ofReal (by positivity), hR_tanh, ← hκ_eq] at hmono

end BirkhoffHopfEquality

section Witnesses

private lemma salient_positive_finTwo :
    (PointedCone.positive ℝ (Fin 2 → ℝ) : ConvexCone ℝ (Fin 2 → ℝ)).Salient := by
  intro x hx hx0 hnx
  apply hx0
  ext i
  exact le_antisymm (neg_nonneg.mp (hnx i)) (hx i)

private lemma isClosed_positive_finTwo :
    IsClosed (PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) := by
  have hset : (PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) =
      ⋂ i : Fin 2, {x | 0 ≤ x i} := by
    ext x; simp [Pi.le_def]
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- Rank-one contraction witness on the positive quadrant $\mathbb{R}_{\ge 0}^2$:
`eprojDiam = 0` and `coneContractionRatio = 0`. -/
theorem rankOneConeMap_contraction_witness :
    let C := PointedCone.positive ℝ (Fin 2 → ℝ)
    let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x _ ↦ x 0 + x 1
        map_add' := fun x y ↦ by ext _; simp; ring
        map_smul' := fun c x ↦ by ext _; simp; ring }
    eprojDiam C C L = 0 ∧ coneContractionRatio C C L = 0 := by
  dsimp only
  set C := PointedCone.positive ℝ (Fin 2 → ℝ)
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x _ ↦ x 0 + x 1
      map_add' := fun x y ↦ by ext _; simp; ring
      map_smul' := fun c x ↦ by ext _; simp; ring }
  have hmap : C.map L ≤ C := by
    rintro y ⟨x, hx, rfl⟩ i
    exact add_nonneg (hx 0) (hx 1)
  have hdiam : eprojDiam C C L = 0 := by
    refine le_antisymm (eprojDiam_le fun x y hxy ↦ ?_) bot_le
    have hLx : L x = (x 0 + x 1) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext; simp [L]
    have hLy : L y = (y 0 + y 1) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext; simp [L]
    have hsame_xy : PaperLib.PointedCone.SamePart C (L x) (L y) := hxy.map hmap
    by_cases hx0 : x 0 + x 1 = 0
    · have hLx0 : L x = 0 := by ext i; simp [L, hx0]
      have hLy0 :=
        (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero salient_positive_finTwo).mp
          (hLx0 ▸ hsame_xy)
      rw [hLx0, hLy0, C.ehilbertDist_zero_zero]
    · have hx_pos : 0 < x 0 + x 1 :=
        lt_of_le_of_ne (add_nonneg (hxy.left_mem 0) (hxy.left_mem 1)) (Ne.symm hx0)
      have hLy0 : L y ≠ 0 := SamePart.right_ne_zero salient_positive_finTwo hsame_xy
        (fun h ↦ hx0 (congrFun h 0))
      have hy_pos : 0 < y 0 + y 1 :=
        lt_of_le_of_ne (add_nonneg (hxy.right_mem 0) (hxy.right_mem 1))
          (fun h ↦ hLy0 (by ext i; simp [L, h]))
      rw [hLx, hLy, C.ehilbertDist_smul hx_pos hy_pos,
        C.ehilbertDist_self_of_mem (fun _ ↦ zero_le_one)]
  refine ⟨hdiam, ?_⟩
  rw [birkhoffHopf_eq_tanhExt salient_positive_finTwo isClosed_positive_finTwo
    salient_positive_finTwo isClosed_positive_finTwo hmap, hdiam, ENNReal.zero_div, tanhExt_zero]

/-- Exact Birkhoff–Hopf witness on $\mathbb{R}_{\ge 0}^2$ for
$L(x_0, x_1) = (2 x_0 + x_1, x_0 + 2 x_1)$:
`eprojDiam = ENNReal.ofReal (2 * Real.log 2)` and
`coneContractionRatio = ENNReal.ofReal (1 / 3)`. -/
theorem symTwoConeMap_birkhoffHopf_witness :
    let C := PointedCone.positive ℝ (Fin 2 → ℝ)
    let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x ↦ ![2 * x 0 + x 1, x 0 + 2 * x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
    eprojDiam C C L = ENNReal.ofReal (2 * Real.log 2) ∧
      coneContractionRatio C C L = ENNReal.ofReal (1 / 3) := by
  dsimp only
  set C := PointedCone.positive ℝ (Fin 2 → ℝ)
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![2 * x 0 + x 1, x 0 + 2 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hmap : C.map L ≤ C := by
    rintro y ⟨x, hx, rfl⟩ i
    fin_cases i <;> dsimp [L]
    · exact add_nonneg (mul_nonneg zero_le_two (hx 0)) (hx 1)
    · exact add_nonneg (hx 0) (mul_nonneg zero_le_two (hx 1))
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero, two_mul]
  have hsum_pos {w : Fin 2 → ℝ} (hw : w ∈ C) (hLw : L w ≠ 0) : 0 < w 0 + w 1 := by
    by_contra! hle
    have hw0 : 0 ≤ w 0 := hw 0
    have hw1 : 0 ≤ w 1 := hw 1
    exact hLw (by ext i; fin_cases i <;> simp [L, le_antisymm (by linarith) hw0,
      le_antisymm (by linarith) hw1])
  have hL_pos {w : Fin 2 → ℝ} (hw : w ∈ C) (hLw : L w ≠ 0) : ∀ i : Fin 2, 0 < L w i := by
    intro i
    have hw0 : 0 ≤ w 0 := hw 0
    have hw1 : 0 ≤ w 1 := hw 1
    have hws := hsum_pos hw hLw
    fin_cases i <;> dsimp [L] <;> linarith
  have hdiam_le : eprojDiam C C L ≤ ENNReal.ofReal (2 * Real.log 2) := by
    rw [eprojDiam_eq_nonneg salient_positive_finTwo isClosed_positive_finTwo hmap]
    refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun ⟨hLu0, hLv0⟩ ↦ ?_
    have hv_sum := hsum_pos hv hLv0
    have hu_sum := hsum_pos hu hLu0
    have hL_same : PaperLib.PointedCone.SamePart C (L u) (L v) := by
      let a := max (L u 0 / L v 0) (L u 1 / L v 1)
      let b := max (L v 0 / L u 0) (L v 1 / L u 1)
      refine (PaperLib.PointedCone.samePart_iff C _ _).mpr ⟨fun i ↦ (hL_pos hu hLu0 i).le,
        fun i ↦ (hL_pos hv hLv0 i).le, a, b,
        lt_max_of_lt_left (div_pos (hL_pos hu hLu0 0) (hL_pos hv hLv0 0)),
        lt_max_of_lt_left (div_pos (hL_pos hv hLv0 0) (hL_pos hu hLu0 0)),
        fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · exact sub_nonneg.mpr ((div_le_iff₀ (hL_pos hu hLu0 0)).mp (le_max_left _ _))
        · exact sub_nonneg.mpr ((div_le_iff₀ (hL_pos hu hLu0 1)).mp (le_max_right _ _))
      · fin_cases i
        · exact sub_nonneg.mpr ((div_le_iff₀ (hL_pos hv hLv0 0)).mp (le_max_left _ _))
        · exact sub_nonneg.mpr ((div_le_iff₀ (hL_pos hv hLv0 1)).mp (le_max_right _ _))
    rw [C.ehilbertDist_of_samePart hL_same]
    apply ENNReal.ofReal_le_ofReal
    let α : ℝ := ((u 0 + u 1) / (v 0 + v 1)) / 2
    let β : ℝ := 2 * ((u 0 + u 1) / (v 0 + v 1))
    have hα : 0 < α := by positivity
    have h00 := mul_nonneg (hu 0) (hv 0); have h01 := mul_nonneg (hu 0) (hv 1)
    have h10 := mul_nonneg (hu 1) (hv 0); have h11 := mul_nonneg (hu 1) (hv 1)
    have hlo : L u - α • L v ∈ C := fun i ↦ by
      fin_cases i <;> dsimp [L, α] <;> rw [sub_nonneg, div_div, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)] <;> nlinarith
    have hhi : β • L v - L u ∈ C := fun i ↦ by
      fin_cases i <;> dsimp [L, β] <;> rw [sub_nonneg, mul_div_assoc', div_mul_eq_mul_div,
        le_div_iff₀ hv_sum] <;> nlinarith
    have hhd := (coneLowerGauge_le_coneUpperGauge_of_brackets salient_positive_finTwo
      hL_same.right_mem hLv0 hα hlo hhi).2.2.2
    have hba : β / α = 4 := by dsimp [α, β]; field_simp [hu_sum.ne', hv_sum.ne']; ring
    rwa [hba, hlog4] at hhd
  have hdiam_ge : ENNReal.ofReal (2 * Real.log 2) ≤ eprojDiam C C L := by
    let e0 : Fin 2 → ℝ := ![1, 0]
    let e1 : Fin 2 → ℝ := ![0, 1]
    have he0 : e0 ∈ C := fun i ↦ by fin_cases i <;> simp [e0]
    have he1 : e1 ∈ C := fun i ↦ by fin_cases i <;> simp [e1]
    have hLe0 : L e0 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [L, e0] at h0
    have hLe1 : L e1 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [L, e1] at h0
    rw [eprojDiam_eq_nonneg salient_positive_finTwo isClosed_positive_finTwo hmap]
    refine le_trans ?_ (le_iSup_of_le e0 <| le_iSup_of_le he0 <| le_iSup_of_le e1 <|
      le_iSup_of_le he1 <| le_iSup_of_le ⟨hLe0, hLe1⟩ le_rfl)
    have hsame : PaperLib.PointedCone.SamePart C (L e0) (L e1) := by
      refine (PaperLib.PointedCone.samePart_iff C _ _).mpr
        ⟨fun i ↦ by fin_cases i <;> simp [L, e0],
        fun i ↦ by fin_cases i <;> simp [L, e1], 2, 2, zero_lt_two, zero_lt_two,
        fun i ↦ by fin_cases i <;> simp [L, e0, e1]; norm_num,
        fun i ↦ by fin_cases i <;> simp [L, e0, e1]; norm_num⟩
    rw [C.ehilbertDist_of_samePart hsame]
    apply ENNReal.ofReal_le_ofReal
    have hm_le : C.coneLowerGauge (L e0) (L e1) ≤ 1 / 2 := by
      refine csSup_le ⟨0, le_rfl, fun i ↦ by fin_cases i <;> simp [L, e0]⟩ ?_
      rintro α ⟨_, hmem⟩
      have h1 := hmem 1; simp [L, e0, e1] at h1; linarith
    have hM_ge : (2 : ℝ) ≤ C.coneUpperGauge (L e0) (L e1) := by
      refine le_csInf
        ⟨2, zero_le_two, fun i ↦ by fin_cases i <;> simp [L, e0, e1]; norm_num⟩ ?_
      rintro β ⟨_, hmem⟩
      have h0 := hmem 0; simp [L, e0, e1] at h0; linarith
    have hm_pos : 0 < C.coneLowerGauge (L e0) (L e1) :=
      coneLowerGauge_pos salient_positive_finTwo hsame hLe0
    rw [C.hilbertDist_def, ← hlog4]
    exact Real.log_le_log (by norm_num)
      ((by norm_num : (4 : ℝ) = 2 / (1 / 2)).symm ▸
        div_le_div₀ (zero_le_two.trans hM_ge) hM_ge hm_pos hm_le)
  have hdiam_eq := le_antisymm hdiam_le hdiam_ge
  refine ⟨hdiam_eq, ?_⟩
  rw [birkhoffHopf_eq_tanhExt salient_positive_finTwo isClosed_positive_finTwo
    salient_positive_finTwo isClosed_positive_finTwo hmap, hdiam_eq,
    ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
    tanhExt_ofReal (by positivity)]
  congr 1
  have harg : 2 * Real.log 2 / 4 = Real.log 2 / 2 := by ring
  rw [harg, Real.tanh_eq, Real.exp_neg]
  have hsq : Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) = 2 := by
    rw [← Real.exp_add, add_halves, Real.exp_log zero_lt_two]
  have hexp : Real.exp (Real.log 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  calc (Real.exp (Real.log 2 / 2) - (Real.exp (Real.log 2 / 2))⁻¹) /
        (Real.exp (Real.log 2 / 2) + (Real.exp (Real.log 2 / 2))⁻¹)
      = (Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) - 1) /
          (Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) + 1) := by field_simp
    _ = (2 - 1) / (2 + 1) := by rw [hsq]
    _ = 1 / 3 := by norm_num

/-- Infinite-diameter witness on $\mathbb{R}_{\ge 0}^2$: the identity map has `eprojDiam = ⊤`
and `coneContractionRatio = 1`. -/
theorem idConeMap_birkhoffHopf_witness :
    let C := PointedCone.positive ℝ (Fin 2 → ℝ)
    let idL : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.id
    eprojDiam C C idL = ⊤ ∧ coneContractionRatio C C idL = 1 := by
  dsimp only
  set C := PointedCone.positive ℝ (Fin 2 → ℝ)
  set idL : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.id
  have hmap : C.map idL ≤ C := fun _ ⟨_, hx, h⟩ ↦ h ▸ hx
  have hdiam : eprojDiam C C idL = ⊤ := by
    rw [eq_top_iff]
    refine ENNReal.le_of_forall_pos_le_add fun ε _ _ ↦ ?_
    by_contra! hlt
    have hne_top : eprojDiam C C idL ≠ ⊤ := fun htop ↦ by simp [htop] at hlt
    set Δ := (eprojDiam C C idL).toReal
    have hΔ0 : 0 ≤ Δ := ENNReal.toReal_nonneg
    let u : Fin 2 → ℝ := ![Real.exp (Δ + 1), 1]
    let v : Fin 2 → ℝ := ![1, 1]
    have hexp1 : 1 ≤ Real.exp (Δ + 1) := Real.one_le_exp (by linarith)
    have hu : u ∈ C := fun i ↦ by
      fin_cases i
      · change 0 ≤ Real.exp (Δ + 1); exact (Real.exp_pos _).le
      · change 0 ≤ (1 : ℝ); exact zero_le_one
    have hv : v ∈ C := fun i ↦ by fin_cases i <;> simp [v]
    have hsame : PaperLib.PointedCone.SamePart C u v :=
      (PaperLib.PointedCone.samePart_iff C _ _).mpr
        ⟨hu, hv, Real.exp (Δ + 1), 1, Real.exp_pos _, zero_lt_one,
        fun i ↦ by
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply, Pi.sub_apply, one_smul, u, v,
              Matrix.cons_val_zero, sub_nonneg]
            exact hexp1
          · simp [u, v],
        fun i ↦ by
          fin_cases i
          · simp [u, v]
          · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, u, v, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
              sub_nonneg]
            exact hexp1⟩
    have hbound := ehilbertDist_le_eprojDiam (C := C) (C' := C) (f := idL) hsame
    rw [LinearMap.id_apply, LinearMap.id_apply, C.ehilbertDist_of_samePart hsame,
      ← ENNReal.ofReal_toReal hne_top] at hbound
    have hm_le : C.coneLowerGauge u v ≤ 1 := by
      refine csSup_le ⟨0, le_rfl, by simpa using hu⟩ ?_
      rintro α ⟨_, hmem⟩; have h1 := hmem 1; simp [u, v] at h1; linarith
    have hM_ge : Real.exp (Δ + 1) ≤ C.coneUpperGauge u v := by
      refine le_csInf ⟨Real.exp (Δ + 1), (Real.exp_pos _).le,
        fun i ↦ by
          fin_cases i
          · simp [u, v]
          · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, u, v, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
              sub_nonneg]
            exact hexp1⟩ ?_
      rintro β ⟨_, hmem⟩; have h0 := hmem 0; simp [u, v] at h0; linarith
    have hm_pos : 0 < C.coneLowerGauge u v :=
      coneLowerGauge_pos salient_positive_finTwo hsame
        (fun h ↦ by have h1 := congrFun h 1; simp [u] at h1)
    have hhd_ge : Δ + 1 ≤ C.hilbertDist u v := by
      rw [C.hilbertDist_def, ← Real.log_exp (Δ + 1)]
      exact Real.log_le_log (Real.exp_pos _)
        ((div_one (Real.exp (Δ + 1))).symm.trans_le
          (div_le_div₀ ((Real.exp_pos _).le.trans hM_ge) hM_ge hm_pos hm_le))
    have hreal := (ENNReal.ofReal_le_ofReal_iff hΔ0).mp hbound
    linarith
  refine ⟨hdiam, ?_⟩
  rw [birkhoffHopf_eq_tanhExt salient_positive_finTwo isClosed_positive_finTwo
    salient_positive_finTwo isClosed_positive_finTwo hmap, hdiam,
    ENNReal.top_div_of_ne_top (by norm_num), tanhExt_top]

end Witnesses
end PointedCone
