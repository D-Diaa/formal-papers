/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PlanarPolynomial.GlobalEquivalence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Dynamics.Flow.ParallelPullbackOrbits
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Circle.Degree

/-!
# Parallel Pullback Global Injectivity

We prove the Braun--Llibre global injectivity theorem for planar $C^1$ local diffeomorphisms
$F : \mathbb{R}^2 \to \mathbb{R}^2$ whose pullback $F^* X$ of a parallel $C^1$ planar vector
field $X$ is globally topologically equivalent to $X$ on $\mathbb{R}^2$:

1. **Strip case**: if $X$ is topologically equivalent to the strip field $(0, 1)$ on
   $\mathbb{R}^2$, then conjugating $F$ by the rectifying homeomorphisms maps vertical lines
   monotonically into vertical lines; openness of the induced horizontal coordinate map forces
   injectivity.
2. **Radial case**: if $X$ has a singular point $p$ surrounded radially by orbits on
   $\mathbb{R}^2 \setminus \{p\}$, punctured-plane end-extension conjugates $F$ to a map fixing
   $0$ that maps open rays injectively into open rays; local injectivity near $0$ and the
   intermediate value theorem rule out collisions between distinct rays.
3. **Annular case**: if $X$ has a singular point $p$ surrounded annularly by periodic orbits on
   $\mathbb{R}^2 \setminus \{p\}$, compact-orbit completeness conjugates $F$ to a map sending
   concentric circles onto concentric circles with an injective radius function; homotopy
   invariance of the circle degree and local injectivity force degree $\pm 1$, hence injectivity
   on every circle.

## Main results

* `PaperLib.Dynamics.injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_strip`:
  global injectivity in the strip parallel case.
* `PaperLib.Dynamics.injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_radial`:
  global injectivity in the radial surrounding parallel case.
* `PaperLib.Dynamics.injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_annular`:
  global injectivity in the annular surrounding parallel case.
* `PaperLib.Dynamics.injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_parallel`:
  combined Braun--Llibre parallel pullback global injectivity theorem.

## References

* F. Braun and J. Llibre, *Parallel vector fields and global injectivity in two dimensions*,
  Pacific J. Math. **333** (2024), 1--15, Theorem 5 and Remark 6.
-/

public section

open Filter Set Topology
open scoped ContDiff Real unitInterval

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### 1. One-dimensional openness, local injectivity, and singular-point helpers -/

private lemma injOn_of_continuous_open_interval {g : ℝ → ℝ} {S : Set ℝ}
    (hSc : Convex ℝ S) (hg : ContinuousOn g S)
    (hopen : ∀ U ⊆ S, IsOpen U → IsOpen (g '' U)) : Set.InjOn g S := by
  intro a₁ ha₁ a₂ ha₂ hga
  by_contra hne
  wlog hlt : a₁ < a₂ generalizing a₁ a₂
  · exact this ha₂ ha₁ hga.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hIcc_sub : Icc a₁ a₂ ⊆ S := fun x hx ↦ hSc.ordConnected.out ha₁ ha₂ hx
  have hIoo_sub : Ioo a₁ a₂ ⊆ S := Ioo_subset_Icc_self.trans hIcc_sub
  have hgIcc : ContinuousOn g (Icc a₁ a₂) := hg.mono hIcc_sub
  obtain ⟨xm, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, le_rfl, hlt.le⟩ hgIcc
  obtain ⟨xn, hxn_mem, hxn_min⟩ := isCompact_Icc.exists_isMinOn ⟨a₁, le_rfl, hlt.le⟩ hgIcc
  have hopen_img : IsOpen (g '' Ioo a₁ a₂) := hopen (Ioo a₁ a₂) hIoo_sub isOpen_Ioo
  by_cases hgt : g a₁ < g xm
  · have hxm_oo : xm ∈ Ioo a₁ a₂ :=
      ⟨lt_of_le_of_ne hxm_mem.1 (fun h ↦ hgt.ne (h ▸ rfl)),
       lt_of_le_of_ne hxm_mem.2 (fun h ↦ hgt.ne (h ▸ hga))⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_img (g xm) ⟨xm, hxm_oo, rfl⟩
    obtain ⟨y, hy, hgy⟩ : g xm + ε / 2 ∈ g '' Ioo a₁ a₂ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
    have hle : g y ≤ g xm := hxm_max (Ioo_subset_Icc_self hy)
    linarith
  · by_cases hlt' : g xn < g a₁
    · have hxn_oo : xn ∈ Ioo a₁ a₂ :=
        ⟨lt_of_le_of_ne hxn_mem.1 (fun h ↦ hlt'.ne (h ▸ rfl)),
         lt_of_le_of_ne hxn_mem.2 (fun h ↦ hlt'.ne (h ▸ hga.symm))⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_img (g xn) ⟨xn, hxn_oo, rfl⟩
      obtain ⟨y, hy, hgy⟩ : g xn - ε / 2 ∈ g '' Ioo a₁ a₂ := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
        linarith)
      have hge : g xn ≤ g y := hxn_min (Ioo_subset_Icc_self hy)
      linarith
    · have hconst : ∀ y ∈ Ioo a₁ a₂, g y = g a₁ := fun y hy ↦ by
        have h1 : g y ≤ g xm := hxm_max (Ioo_subset_Icc_self hy)
        have h2 : g xn ≤ g y := hxn_min (Ioo_subset_Icc_self hy)
        linarith
      have hmid : (a₁ + a₂) / 2 ∈ Ioo a₁ a₂ := ⟨by linarith, by linarith⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_img (g a₁)
        ⟨(a₁ + a₂) / 2, hmid, hconst _ hmid⟩
      obtain ⟨y, hy, hgy⟩ : g a₁ + ε / 2 ∈ g '' Ioo a₁ a₂ := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        linarith)
      linarith [hconst y hy]

private lemma injective_of_continuous_locallyInj_unitInterval {θ : I → ℝ}
    (hθ : Continuous θ)
    (hloc : ∀ t : I, ∃ δ > 0, ∀ s₁ s₂ : I,
      dist s₁ t < δ → dist s₂ t < δ → θ s₁ = θ s₂ → s₁ = s₂) :
    Function.Injective θ := by
  have hno_interior_max : ∀ {ψ : I → ℝ}, Continuous ψ →
      (∀ t : I, ∃ δ > 0, ∀ s₁ s₂ : I, dist s₁ t < δ → dist s₂ t < δ → ψ s₁ = ψ s₂ → s₁ = s₂) →
      ∀ {t₁ t₂ x : I}, t₁ < x → x < t₂ → ψ t₁ ≤ ψ x → ψ t₂ ≤ ψ x →
        (∀ s ∈ Icc t₁ t₂, ψ s ≤ ψ x) → False := by
    intro ψ hψ hψloc t₁ t₂ x h1 h2 _ _ hmax
    obtain ⟨δ, hδ, hinj⟩ := hψloc x
    set η := min (min ((x : ℝ) - (t₁ : ℝ)) ((t₂ : ℝ) - (x : ℝ))) (δ / 2)
    have hη : 0 < η := lt_min (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)) (half_pos hδ)
    have hη_le1 : η ≤ (x : ℝ) - (t₁ : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
    have hη_le2 : η ≤ (t₂ : ℝ) - (x : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
    have hη_ltδ : η < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    let a : I := ⟨(x : ℝ) - η, by linarith [t₁.2.1], by linarith [x.2.2]⟩
    let b : I := ⟨(x : ℝ) + η, by linarith [x.2.1], by linarith [t₂.2.2]⟩
    have hax : a < x := Subtype.mk_lt_mk.mpr (by linarith)
    have hxb : x < b := Subtype.mk_lt_mk.mpr (by linarith)
    have hda : dist a x < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simpa [a, abs_of_pos hη] using hη_ltδ
    have hdb : dist b x < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simpa [b, abs_of_pos hη] using hη_ltδ
    have hψa_lt : ψ a < ψ x :=
      lt_of_le_of_ne (hmax a ⟨by change (t₁ : ℝ) ≤ _; linarith, hax.le.trans h2.le⟩)
        (fun h ↦ hax.ne (hinj a x hda (by simpa using hδ) h))
    have hψb_lt : ψ b < ψ x :=
      lt_of_le_of_ne (hmax b ⟨h1.le.trans hxb.le, by change _ ≤ (t₂ : ℝ); linarith⟩)
        (fun h ↦ hxb.ne' (hinj b x hdb (by simpa using hδ) h))
    let c := (max (ψ a) (ψ b) + ψ x) / 2
    have hca : ψ a < c := by
      dsimp only [c]; linarith [le_max_left (ψ a) (ψ b), max_lt hψa_lt hψb_lt]
    have hcb : ψ b < c := by
      dsimp only [c]; linarith [le_max_right (ψ a) (ψ b), max_lt hψa_lt hψb_lt]
    have hcx : c < ψ x := by dsimp only [c]; linarith [max_lt hψa_lt hψb_lt]
    obtain ⟨u, ⟨hau, hux⟩, hψu⟩ := intermediate_value_Icc hax.le hψ.continuousOn ⟨hca.le, hcx.le⟩
    obtain ⟨v, ⟨hxv, hvb⟩, hψv⟩ := intermediate_value_Icc' hxb.le hψ.continuousOn ⟨hcb.le, hcx.le⟩
    have hux_lt : u < x := lt_of_le_of_ne hux (fun h ↦ hcx.ne (h ▸ hψu.symm))
    have hxv_lt : x < v := lt_of_le_of_ne hxv (fun h ↦ hcx.ne (h ▸ hψv.symm))
    have hdu : dist u x < δ := by
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (show (u : ℝ) ≤ (x : ℝ) from hux)), neg_sub]
      have ha_le : (x : ℝ) - η ≤ (u : ℝ) := hau
      linarith
    have hdv : dist v x < δ := by
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ (v : ℝ) from hxv))]
      have hb_ge : (v : ℝ) ≤ (x : ℝ) + η := hvb
      linarith
    exact (hux_lt.trans hxv_lt).ne (hinj u v hdu hdv (hψu.trans hψv.symm))
  intro t₁ t₂ hθeq
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this hθeq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  obtain ⟨xm, hxm_mem, hxm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (s := Icc t₁ t₂) ⟨t₁, le_rfl, hlt.le⟩ hθ.continuousOn
  obtain ⟨xn, hxn_mem, hxn_min⟩ :=
    isCompact_Icc.exists_isMinOn (s := Icc t₁ t₂) ⟨t₁, le_rfl, hlt.le⟩ hθ.continuousOn
  by_cases hgt : θ t₁ < θ xm
  · exact hno_interior_max hθ hloc
      (lt_of_le_of_ne hxm_mem.1 (fun h ↦ hgt.ne (h ▸ rfl)))
      (lt_of_le_of_ne hxm_mem.2 (fun h ↦ hgt.ne (h ▸ hθeq)))
      hgt.le (hθeq ▸ hgt.le) hxm_max
  · by_cases hlt' : θ xn < θ t₁
    · exact hno_interior_max hθ.neg
        (fun t ↦ let ⟨δ, hδ, h⟩ := hloc t; ⟨δ, hδ, fun s₁ s₂ h1 h2 heq ↦
          h s₁ s₂ h1 h2 (neg_inj.mp heq)⟩)
        (lt_of_le_of_ne hxn_mem.1 (fun h ↦ hlt'.ne (h ▸ rfl)))
        (lt_of_le_of_ne hxn_mem.2 (fun h ↦ hlt'.ne (h ▸ hθeq.symm)))
        (neg_le_neg hlt'.le) (neg_le_neg (hθeq ▸ hlt'.le))
        (fun s hs ↦ neg_le_neg (hxn_min hs))
    · obtain ⟨δ, hδ, hinj⟩ := hloc t₁
      set η := min ((t₂ : ℝ) - (t₁ : ℝ)) (δ / 2)
      have hη : 0 < η := lt_min (sub_pos.mpr hlt) (half_pos hδ)
      have hη_ltδ : η < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
      let s : I := ⟨(t₁ : ℝ) + η, by linarith [t₁.2.1],
        by linarith [t₂.2.2, min_le_left ((t₂ : ℝ) - (t₁ : ℝ)) (δ / 2)]⟩
      have hs_mem : s ∈ Icc t₁ t₂ :=
        ⟨Subtype.mk_le_mk.mpr (by linarith),
         Subtype.mk_le_mk.mpr (by linarith [min_le_left ((t₂ : ℝ) - (t₁ : ℝ)) (δ / 2)])⟩
      have hθs : θ s = θ t₁ := by
        have h1 : θ s ≤ θ xm := hxm_max hs_mem
        have h2 : θ xn ≤ θ s := hxn_min hs_mem
        linarith
      have hds : dist s t₁ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        simpa [s, abs_of_pos hη] using hη_ltδ
      exact (Subtype.mk_lt_mk.mpr (by linarith : (t₁ : ℝ) < (s : ℝ))).ne'
        (hinj s t₁ hds (by simpa using hδ) hθs)

private lemma strictMono_or_strictAnti_of_locallyInj_unitInterval {θ : I → ℝ}
    (hθ : Continuous θ)
    (hloc : ∀ t : I, ∃ δ > 0, ∀ s₁ s₂ : I,
      dist s₁ t < δ → dist s₂ t < δ → θ s₁ = θ s₂ → s₁ = s₂) :
    StrictMono θ ∨ StrictAnti θ := by
  have hinj : Function.Injective θ := injective_of_continuous_locallyInj_unitInterval hθ hloc
  have hmono_of_lt : ∀ {ψ : I → ℝ}, Continuous ψ → Function.Injective ψ →
      ψ 0 < ψ 1 → StrictMono ψ := by
    intro ψ hψ hψinj h01 a b hab
    by_contra hle
    have hba : ψ b < ψ a := lt_of_le_of_ne (not_lt.mp hle) (fun h ↦ hab.ne' (hψinj h))
    by_cases h0b : ψ 0 ≤ ψ b
    · obtain ⟨c, hc, hψc⟩ :=
        intermediate_value_Icc (show (0 : I) ≤ a from a.2.1) hψ.continuousOn ⟨h0b, hba.le⟩
      exact (lt_of_le_of_lt hc.2 hab).ne (hψinj hψc)
    · have hb0 : ψ b < ψ 0 := not_le.mp h0b
      obtain ⟨c, hc, hψc⟩ :=
        intermediate_value_Icc (show b ≤ (1 : I) from b.2.2) hψ.continuousOn ⟨hb0.le, h01.le⟩
      exact (lt_of_lt_of_le (lt_of_le_of_lt (show (0 : I) ≤ a from a.2.1) hab) hc.1).ne'
        (hψinj hψc)
  rcases lt_or_gt_of_ne (fun h ↦ (zero_ne_one (α := I)) (hinj h)) with hlt | hgt
  · exact Or.inl (hmono_of_lt hθ hinj hlt)
  · exact Or.inr fun a b hab ↦
      neg_lt_neg_iff.mp (hmono_of_lt hθ.neg (fun x y h ↦ hinj (neg_inj.mp h)) (neg_lt_neg hgt) hab)

private lemma eq_singular_iff_of_compl_equiv_no_zero {F X M : ℝ × ℝ → ℝ × ℝ}
    (hinv : ∀ z, (fderiv ℝ F z).IsInvertible) {p q₀ : ℝ × ℝ}
    (hXp : X p = 0) (hYq₀ : planarPullbackVF F X q₀ = 0)
    (hM : ∀ w : ({(0, 0)}ᶜ : Set (ℝ × ℝ)), M w.1 ≠ 0)
    (hXeq : IsPlanarTopologicallyEquivalent X (Set.univ \ {p}) M {(0, 0)}ᶜ)
    (hYeq : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) (Set.univ \ {q₀}) M {(0, 0)}ᶜ)
    (z : ℝ × ℝ) : F z = p ↔ z = q₀ := by
  have hX_only : ∀ w, X w = 0 ↔ w = p := fun w ↦
    ⟨fun hXw ↦ by
      by_contra hne
      obtain ⟨e⟩ := hXeq.exists_singular_equiv
      have hmem : w ∈ (Set.univ \ {p} : Set (ℝ × ℝ)) := ⟨trivial, hne⟩
      exact hM (e ⟨⟨w, hmem⟩, hXw⟩).1 (e ⟨⟨w, hmem⟩, hXw⟩).2,
     fun h ↦ h ▸ hXp⟩
  have hY_only : ∀ w, planarPullbackVF F X w = 0 ↔ w = q₀ := fun w ↦
    ⟨fun hYw ↦ by
      by_contra hne
      obtain ⟨e⟩ := hYeq.exists_singular_equiv
      have hmem : w ∈ (Set.univ \ {q₀} : Set (ℝ × ℝ)) := ⟨trivial, hne⟩
      exact hM (e ⟨⟨w, hmem⟩, hYw⟩).1 (e ⟨⟨w, hmem⟩, hYw⟩).2,
     fun h ↦ h ▸ hYq₀⟩
  rw [← hX_only, ← planarPullbackVF_eq_zero_iff (hinv z), hY_only]

private noncomputable def applyInv (inv : Bool) :
    ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ≃ₜ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) :=
  if inv then planeInversion else Homeomorph.refl _

private lemma applyInv_apply (inv : Bool) (w : ({(0, 0)}ᶜ : Set (ℝ × ℝ))) :
    (applyInv inv w).1 = if inv then (planeInversion w).1 else w.1 := by
  cases inv <;> rfl

private lemma applyInv_involutive (inv : Bool) (w : ({(0, 0)}ᶜ : Set (ℝ × ℝ))) :
    applyInv inv (applyInv inv w) = w := by
  cases inv
  · rfl
  · exact planeInversion.symm_apply_apply w

private lemma eucNorm_applyInv (inv : Bool) (w : ({(0, 0)}ᶜ : Set (ℝ × ℝ))) :
    eucNorm (applyInv inv w).1 = if inv then (eucNorm w.1)⁻¹ else eucNorm w.1 := by
  cases inv
  · rfl
  · exact eucNorm_planeInversion w

private lemma applyInv_smul_unit (inv : Bool) {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ}
    (hu : eucNorm u = 1) (hru : (r • u : ℝ × ℝ) ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ))) :
    (applyInv inv ⟨r • u, hru⟩).1 = (if inv then r⁻¹ else r) • u := by
  cases inv
  · rfl
  · simp only [applyInv_apply, ↓reduceIte, planeInversion_apply]
    have hsq : (r • u).1 ^ 2 + (r • u).2 ^ 2 = r ^ 2 := by
      rw [← eucNorm_sq, eucNorm_smul hr.le, hu, mul_one]
    rw [hsq, smul_smul]
    congr 1
    field_simp [hr.ne']

/-! ### 2. Strip case -/

/-- **Braun--Llibre global injectivity theorem (strip case)**: if $F : \mathbb{R}^2 \to
\mathbb{R}^2$ is a $C^1$ local diffeomorphism, $X$ is a $C^1$ planar vector field topologically
equivalent to the strip field $(0, 1)$ on $\mathbb{R}^2$, and $F^* X$ is topologically equivalent
to $X$ on $\mathbb{R}^2$, then $F$ is globally injective. -/
theorem injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_strip
    {F X : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hinv : ∀ z, (fderiv ℝ F z).IsInvertible) (hX : ContDiff ℝ 1 X)
    (hs : IsPlanarStrip X Set.univ)
    (heq : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ) :
    Function.Injective F := by
  have heq_Y : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ stripField
      Set.univ := heq.trans hs
  rcases hs with ⟨e_X, hfwd_X, -⟩
  rcases heq_Y with ⟨e_Y, -, hbwd_Y⟩
  let H_X : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    (Homeomorph.Set.univ (ℝ × ℝ)).symm.trans (e_X.trans (Homeomorph.Set.univ (ℝ × ℝ)))
  let H_Y : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    (Homeomorph.Set.univ (ℝ × ℝ)).symm.trans (e_Y.trans (Homeomorph.Set.univ (ℝ × ℝ)))
  let G : ℝ × ℝ → ℝ × ℝ := H_X ∘ F ∘ H_Y.symm
  have hG_cont : Continuous G :=
    H_X.continuous.comp (hF.continuous.comp H_Y.symm.continuous)
  have hG_open : IsOpenMap G :=
    H_X.isOpenMap.comp ((isOpenMap_of_contDiff_isInvertible hF hinv).comp H_Y.symm.isOpenMap)
  have hline : ∀ a : ℝ, (∀ s : ℝ, (G (a, s)).1 = (G (a, 0)).1) ∧
      StrictMono (fun s : ℝ ↦ (G (a, s)).2) := fun a ↦ by
    obtain ⟨γ, Dom, smap, hγ, hσ_mono, hσ_bij, hσ_conj⟩ :=
      hbwd_Y (fun t ↦ (a, t)) Set.univ (isMaximal_stripField_line a)
    have hFγ : IsPlanarIntegralCurveOn X Set.univ (F ∘ γ) Dom :=
      pushforward_integralCurve hF hinv hγ.1 (fun _ _ ↦ trivial)
    obtain ⟨δ, J, hδ, hIJ, hδ_eq⟩ :=
      exists_maximalIntegralCurve_extension hX hFγ (hσ_bij.mapsTo (Set.mem_univ 0))
    obtain ⟨η, K, τ, hη, hτ_mono, -, hτ_conj⟩ := hfwd_X δ J hδ
    obtain ⟨-, b, c, hη_eq⟩ := maximalIntegralCurve_stripField_eq hη
    have hGs : ∀ s : ℝ, G (a, s) = (b, τ (smap s) + c) := fun s ↦ by
      have hσs : smap s ∈ Dom := hσ_bij.mapsTo (Set.mem_univ s)
      have h1 : H_Y.symm (a, s) = γ (smap s) := hσ_conj s trivial
      have h2 : H_X (δ (smap s)) = η (τ (smap s)) := hτ_conj (smap s) (hIJ hσs)
      calc G (a, s) = H_X (F (γ (smap s))) := by simp only [G, Function.comp_apply, h1]
        _ = H_X (δ (smap s)) := congrArg H_X (hδ_eq (smap s) hσs).symm
        _ = η (τ (smap s)) := h2
        _ = (b, τ (smap s) + c) := hη_eq _
    refine ⟨fun s ↦ by simp [hGs], fun s₁ s₂ hlt ↦ ?_⟩
    simp only [hGs]
    have hτlt := hτ_mono (hIJ (hσ_bij.mapsTo (Set.mem_univ s₁)))
      (hIJ (hσ_bij.mapsTo (Set.mem_univ s₂))) (hσ_mono trivial trivial hlt)
    linarith
  let g : ℝ → ℝ := fun a ↦ (G (a, 0)).1
  have hg_cont : Continuous g :=
    continuous_fst.comp (hG_cont.comp (continuous_id.prodMk continuous_const))
  have hg_inj : Function.Injective g := by
    rw [← Set.injOn_univ]
    refine injOn_of_continuous_open_interval convex_univ hg_cont.continuousOn fun U _ hUo ↦ ?_
    have himg : g '' U = Prod.fst '' (G '' (U ×ˢ Set.univ)) := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨G (a, 0), ⟨(a, 0), ⟨ha, trivial⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨a, s⟩, ⟨ha, -⟩, rfl⟩, rfl⟩
        exact ⟨a, ha, (hline a).1 s |>.symm⟩
    rw [himg]
    exact isOpenMap_fst _ (hG_open _ (hUo.prod isOpen_univ))
  have hG_inj : Function.Injective G := fun ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ hEq ↦ by
    have ha : a₁ = a₂ := hg_inj (by
      have h1 := congrArg Prod.fst hEq
      rwa [(hline a₁).1 s₁, (hline a₂).1 s₂] at h1)
    subst ha
    exact Prod.ext rfl ((hline a₁).2.injective (congrArg Prod.snd hEq))
  intro z₁ z₂ hFz
  have hEq : G (H_Y z₁) = G (H_Y z₂) := by simp [G, hFz]
  exact H_Y.injective (hG_inj hEq)

/-! ### 3. Radial case -/

/-- **Braun--Llibre global injectivity theorem (radial case)**: if $F : \mathbb{R}^2 \to
\mathbb{R}^2$ is a $C^1$ local diffeomorphism, $X$ is a $C^1$ planar vector field with a singular
point $p$ surrounded radially by orbits on $\mathbb{R}^2 \setminus \{p\}$, and $F^* X$ is
topologically equivalent to $X$ on $\mathbb{R}^2$, then $F$ is globally injective. -/
theorem injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_radial
    {F X : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hinv : ∀ z, (fderiv ℝ F z).IsInvertible) (hX : ContDiff ℝ 1 X)
    {p : ℝ × ℝ} (hXp : X p = 0) (hr : IsPlanarRadialSurrounding X Set.univ p)
    (heq : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ) :
    Function.Injective F := by
  obtain ⟨q₀, hYq₀, heq_compl⟩ := restrict_equiv_compl_singular hF hinv hX hXp heq
  have heq_Y : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) (Set.univ \ {q₀})
      radialField {(0, 0)}ᶜ := heq_compl.trans hr
  have hF_eq_p : ∀ z, F z = p ↔ z = q₀ :=
    eq_singular_iff_of_compl_equiv_no_zero hinv hXp hYq₀
      (fun w hw ↦ w.2 (Set.mem_singleton_iff.mpr ((radialField_eq_zero_iff w.1).mp hw))) hr heq_Y
  have hcompl_p : (Set.univ \ {p} : Set (ℝ × ℝ)) = {p}ᶜ := by ext z; simp
  have hcompl_q : (Set.univ \ {q₀} : Set (ℝ × ℝ)) = {q₀}ᶜ := by ext z; simp
  rcases hr with ⟨e_X0, hfwd_X, -⟩
  rcases heq_Y with ⟨e_Y0, -, hbwd_Y⟩
  let e_X : ({p}ᶜ : Set (ℝ × ℝ)) ≃ₜ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) :=
    (Homeomorph.setCongr hcompl_p.symm).trans e_X0
  let e_Y : ({q₀}ᶜ : Set (ℝ × ℝ)) ≃ₜ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) :=
    (Homeomorph.setCongr hcompl_q.symm).trans e_Y0
  obtain ⟨H_X, invX, hHX_p, hHX_eq⟩ := puncturedPlane_homeomorph_extend e_X
  obtain ⟨H_Y, invY, hHY_q, hHY_eq⟩ := puncturedPlane_homeomorph_extend e_Y
  let G : ℝ × ℝ → ℝ × ℝ := H_X ∘ F ∘ H_Y.symm
  have hG_cont : Continuous G :=
    H_X.continuous.comp (hF.continuous.comp H_Y.symm.continuous)
  have hG_zero : G 0 = 0 := by
    have hHY0 : H_Y.symm 0 = q₀ := H_Y.symm_apply_eq.mpr hHY_q.symm
    simp [G, hHY0, (hF_eq_p q₀).mpr rfl, hHX_p]
  have hG_eq_zero : ∀ w, G w = 0 ↔ w = 0 := fun w ↦ by
    constructor
    · intro h0
      have hFp : F (H_Y.symm w) = p := H_X.injective (h0.trans hHX_p.symm)
      have hq : H_Y.symm w = q₀ := (hF_eq_p _).mp hFp
      exact H_Y.symm.injective (hq.trans (H_Y.symm_apply_eq.mpr hHY_q.symm).symm)
    · rintro rfl; exact hG_zero
  have hray : ∀ u : ℝ × ℝ, eucNorm u = 1 → ∃ v : ℝ × ℝ, eucNorm v = 1 ∧
      (∀ r : ℝ, 0 < r → G (r • u) = eucNorm (G (r • u)) • v) ∧
      Set.InjOn (fun r : ℝ ↦ eucNorm (G (r • u))) (Ioi 0) := fun u hu ↦ by
    have hu0 : u ≠ 0 := eucNorm_pos_iff.mp (hu ▸ zero_lt_one)
    obtain ⟨γ, Dom, smap, hγ, hσ_mono, hσ_bij, hσ_conj⟩ :=
      hbwd_Y (fun t ↦ Real.exp t • u) Set.univ (isMaximal_radialField_ray hu0)
    have hFγ : IsPlanarIntegralCurveOn X (Set.univ \ {p}) (F ∘ γ) Dom :=
      pushforward_integralCurve hF hinv hγ.1 fun t ht ↦
        ⟨trivial, fun hFp ↦ (hγ.1.2.2 t ht).1.2 ((hF_eq_p (γ t)).mp hFp)⟩
    obtain ⟨δ, J, hδ, hIJ, hδ_eq⟩ :=
      exists_maximalIntegralCurve_extension hX hFγ (hσ_bij.mapsTo (Set.mem_univ 0))
    obtain ⟨η, K, τ, hη, hτ_mono, -, hτ_conj⟩ := hfwd_X δ J hδ
    obtain ⟨-, v₀, hv₀_ne, hη_eq⟩ := maximalIntegralCurve_radialField_eq hη
    have hv₀_pos : 0 < eucNorm v₀ := eucNorm_pos_iff.mpr hv₀_ne
    let v : ℝ × ℝ := (eucNorm v₀)⁻¹ • v₀
    have hv : eucNorm v = 1 := by
      rw [eucNorm_smul (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
    let ρ : ℝ → ℝ := fun r ↦
      let s := if invY then -Real.log r else Real.log r
      let c := Real.exp (τ (smap s)) * eucNorm v₀
      if invX then c⁻¹ else c
    have hρ_pos : ∀ r : ℝ, 0 < r → 0 < ρ r := fun r _ ↦ by
      dsimp only [ρ]
      cases invX <;> simp only [↓reduceIte, Bool.false_eq_true] <;> positivity
    have hG_ray : ∀ r : ℝ, 0 < r → G (r • u) = ρ r • v := fun r hr_pos ↦ by
      set s := if invY then -Real.log r else Real.log r
      have hexp_ne : Real.exp s • u ≠ 0 := smul_ne_zero (Real.exp_pos s).ne' hu0
      have hσs : smap s ∈ Dom := hσ_bij.mapsTo (Set.mem_univ s)
      have hγ_ne : γ (smap s) ≠ q₀ := (hγ.1.2.2 (smap s) hσs).1.2
      have hHY_img : H_Y (γ (smap s)) = r • u := by
        rw [hHY_eq (γ (smap s)) hγ_ne, ← applyInv_apply]
        have heY_val : e_Y ⟨γ (smap s), hγ_ne⟩ = ⟨Real.exp s • u, hexp_ne⟩ := by
          apply Subtype.ext
          have h1 : (e_Y.symm ⟨Real.exp s • u, hexp_ne⟩ : ℝ × ℝ) = γ (smap s) := hσ_conj s trivial
          have h2 : e_Y.symm ⟨Real.exp s • u, hexp_ne⟩ = ⟨γ (smap s), hγ_ne⟩ := Subtype.ext h1
          simpa using congrArg (fun x ↦ (e_Y x : ℝ × ℝ)) h2.symm
        rw [heY_val, applyInv_smul_unit invY (Real.exp_pos s) hu hexp_ne]
        cases invY <;> simp [s, Real.exp_neg, Real.exp_log hr_pos]
      have hHY_symm : H_Y.symm (r • u) = γ (smap s) := H_Y.symm_apply_eq.mpr hHY_img.symm
      have hF_ne : F (γ (smap s)) ≠ p := fun h0 ↦ hγ_ne ((hF_eq_p _).mp h0)
      have heX_val : (e_X ⟨F (γ (smap s)), hF_ne⟩ : ℝ × ℝ) =
          (Real.exp (τ (smap s)) * eucNorm v₀) • v := by
        have h1 : (e_X ⟨F (γ (smap s)), hF_ne⟩ : ℝ × ℝ) = η (τ (smap s)) := by
          have hδs : δ (smap s) = F (γ (smap s)) := hδ_eq (smap s) hσs
          have hc := hτ_conj (smap s) (hIJ hσs)
          have hsub : (Homeomorph.setCongr hcompl_p.symm) ⟨F (γ (smap s)), hF_ne⟩ =
              ⟨δ (smap s), (hδ.1.2.2 (smap s) (hIJ hσs)).1⟩ := Subtype.ext hδs.symm
          change (e_X0 ((Homeomorph.setCongr hcompl_p.symm) ⟨F (γ (smap s)), hF_ne⟩) : ℝ × ℝ) = _
          rw [hsub]
          exact hc
        rw [h1, hη_eq]
        dsimp only [v]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv₀_pos.ne', mul_one]
      have hce_pos : 0 < Real.exp (τ (smap s)) * eucNorm v₀ := mul_pos (Real.exp_pos _) hv₀_pos
      have hce_ne : (Real.exp (τ (smap s)) * eucNorm v₀) • v ≠ 0 :=
        smul_ne_zero hce_pos.ne' (eucNorm_pos_iff.mp (hv ▸ zero_lt_one))
      have heX_eq :
          e_X ⟨F (γ (smap s)), hF_ne⟩ = ⟨(Real.exp (τ (smap s)) * eucNorm v₀) • v, hce_ne⟩ :=
        Subtype.ext heX_val
      change H_X (F (H_Y.symm (r • u))) = ρ r • v
      rw [hHY_symm, hHX_eq _ hF_ne, ← applyInv_apply, heX_eq]
      exact applyInv_smul_unit invX hce_pos hv hce_ne
    have hnorm_eq : ∀ r : ℝ, 0 < r → eucNorm (G (r • u)) = ρ r := fun r hr_pos ↦ by
      rw [hG_ray r hr_pos, eucNorm_smul (hρ_pos r hr_pos).le, hv, mul_one]
    refine ⟨v, hv, fun r hr_pos ↦ by rw [hnorm_eq r hr_pos, hG_ray r hr_pos], ?_⟩
    intro r₁ hr₁ r₂ hr₂ hEq
    have hr₁' : 0 < r₁ := hr₁
    have hr₂' : 0 < r₂ := hr₂
    dsimp only at hEq
    rw [hnorm_eq r₁ hr₁', hnorm_eq r₂ hr₂'] at hEq
    have hEq' : τ (smap (if invY then -Real.log r₁ else Real.log r₁)) =
        τ (smap (if invY then -Real.log r₂ else Real.log r₂)) := by
      dsimp only [ρ] at hEq
      have hmul :
          Real.exp (τ (smap (if invY then -Real.log r₁ else Real.log r₁))) * eucNorm v₀ =
          Real.exp (τ (smap (if invY then -Real.log r₂ else Real.log r₂))) * eucNorm v₀ := by
        cases invX
        · simpa using hEq
        · exact inv_injective (by simpa using hEq)
      exact Real.exp_injective (mul_right_cancel₀ hv₀_pos.ne' hmul)
    have hσ_eq : smap (if invY then -Real.log r₁ else Real.log r₁) =
        smap (if invY then -Real.log r₂ else Real.log r₂) :=
      hτ_mono.injOn (hIJ (hσ_bij.mapsTo trivial)) (hIJ (hσ_bij.mapsTo trivial)) hEq'
    have hs_eq := hσ_mono.injOn trivial trivial hσ_eq
    have hlog_eq : Real.log r₁ = Real.log r₂ := by
      cases invY
      · simpa using hs_eq
      · exact neg_injective (by simpa using hs_eq)
    exact (Real.log_injOn_pos hr₁' hr₂') hlog_eq
  obtain ⟨U₀, hU₀_open, hq₀_U₀, hU₀_inj⟩ := locallyInjective_of_contDiff_isInvertible hF hinv q₀
  have hG_loc_zero : ∃ ε > 0, Set.InjOn G (Metric.ball (0 : ℝ × ℝ) ε) := by
    have hpre_open : IsOpen (H_Y.symm ⁻¹' U₀) := hU₀_open.preimage H_Y.symm.continuous
    have h0_mem : (0 : ℝ × ℝ) ∈ H_Y.symm ⁻¹' U₀ := by
      simpa [H_Y.symm_apply_eq.mpr hHY_q.symm] using hq₀_U₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
    refine ⟨ε, hε, fun w₁ hw₁ w₂ hw₂ hEq ↦ H_Y.symm.injective
      (hU₀_inj (hball hw₁) (hball hw₂) (H_X.injective hEq))⟩
  obtain ⟨ε, hε, hG_ball_inj⟩ := hG_loc_zero
  have hG_inj : Function.Injective G := fun w₁ w₂ hEq ↦ by
    by_cases hw₁ : w₁ = 0
    · subst hw₁; exact ((hG_eq_zero w₂).mp (hEq.symm.trans hG_zero)).symm
    · have hw₂ : w₂ ≠ 0 := fun h0 ↦ hw₁ ((hG_eq_zero w₁).mp (hEq.trans (h0 ▸ hG_zero)))
      set r₁ := eucNorm w₁
      set r₂ := eucNorm w₂
      have hr₁ : 0 < r₁ := eucNorm_pos_iff.mpr hw₁
      have hr₂ : 0 < r₂ := eucNorm_pos_iff.mpr hw₂
      set u₁ := r₁⁻¹ • w₁
      set u₂ := r₂⁻¹ • w₂
      have hu₁ : eucNorm u₁ = 1 := by
        rw [eucNorm_smul (inv_nonneg.mpr hr₁.le), inv_mul_cancel₀ hr₁.ne']
      have hu₂ : eucNorm u₂ = 1 := by
        rw [eucNorm_smul (inv_nonneg.mpr hr₂.le), inv_mul_cancel₀ hr₂.ne']
      have hw₁_eq : w₁ = r₁ • u₁ := by simp [u₁, smul_smul, mul_inv_cancel₀ hr₁.ne']
      have hw₂_eq : w₂ = r₂ • u₂ := by simp [u₂, smul_smul, mul_inv_cancel₀ hr₂.ne']
      obtain ⟨v₁, -, hray₁, hinj₁⟩ := hray u₁ hu₁
      obtain ⟨v₂, -, hray₂, -⟩ := hray u₂ hu₂
      have hv_eq : v₁ = v₂ := by
        have h1 : G w₁ = eucNorm (G w₁) • v₁ := by
          have := hray₁ r₁ hr₁; rwa [← hw₁_eq] at this
        have h2 : G w₂ = eucNorm (G w₂) • v₂ := by
          have := hray₂ r₂ hr₂; rwa [← hw₂_eq] at this
        have hpos : 0 < eucNorm (G w₁) := eucNorm_pos_iff.mpr fun h0 ↦ hw₁ ((hG_eq_zero w₁).mp h0)
        have hsm : eucNorm (G w₁) • v₁ = eucNorm (G w₁) • v₂ :=
          calc eucNorm (G w₁) • v₁ = G w₁ := h1.symm
            _ = G w₂ := hEq
            _ = eucNorm (G w₂) • v₂ := h2
            _ = eucNorm (G w₁) • v₂ := by rw [hEq]
        exact smul_right_injective (ℝ × ℝ) hpos.ne' hsm
      have hu_eq : u₁ = u₂ := by
        let f₁ : ℝ → ℝ := fun r ↦ eucNorm (G (r • u₁))
        let f₂ : ℝ → ℝ := fun r ↦ eucNorm (G (r • u₂))
        have hf₁_cont : Continuous f₁ :=
          continuous_eucNorm.comp (hG_cont.comp (continuous_id.smul continuous_const))
        have hf₂_cont : Continuous f₂ :=
          continuous_eucNorm.comp (hG_cont.comp (continuous_id.smul continuous_const))
        set r₀ := ε / 2
        have hr₀ : 0 < r₀ := half_pos hε
        have hf₁_0 : f₁ 0 = 0 := by simp [f₁, hG_zero]
        have hf₂_0 : f₂ 0 = 0 := by simp [f₂, hG_zero]
        have hf₁_pos : 0 < f₁ r₀ := eucNorm_pos_iff.mpr fun h0 ↦
          (smul_ne_zero hr₀.ne' (eucNorm_pos_iff.mp (hu₁ ▸ zero_lt_one))) ((hG_eq_zero _).mp h0)
        have hf₂_pos : 0 < f₂ r₀ := eucNorm_pos_iff.mpr fun h0 ↦
          (smul_ne_zero hr₀.ne' (eucNorm_pos_iff.mp (hu₂ ▸ zero_lt_one))) ((hG_eq_zero _).mp h0)
        set c := min (f₁ r₀) (f₂ r₀) / 2
        have hc_pos : 0 < c := half_pos (lt_min hf₁_pos hf₂_pos)
        have hc_le1 : c ≤ f₁ r₀ :=
          (half_lt_self (lt_min hf₁_pos hf₂_pos)).le.trans (min_le_left _ _)
        have hc_le2 : c ≤ f₂ r₀ :=
          (half_lt_self (lt_min hf₁_pos hf₂_pos)).le.trans (min_le_right _ _)
        obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc hr₀.le hf₁_cont.continuousOn
          ⟨by rw [hf₁_0]; exact hc_pos.le, hc_le1⟩
        obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := intermediate_value_Icc hr₀.le hf₂_cont.continuousOn
          ⟨by rw [hf₂_0]; exact hc_pos.le, hc_le2⟩
        have hs₁_pos : 0 < s₁ :=
          lt_of_le_of_ne hs₁_mem.1 (fun h ↦ hc_pos.ne (by rw [← hs₁_eq, ← h, hf₁_0]))
        have hs₂_pos : 0 < s₂ :=
          lt_of_le_of_ne hs₂_mem.1 (fun h ↦ hc_pos.ne (by rw [← hs₂_eq, ← h, hf₂_0]))
        have hball₁ : s₁ • u₁ ∈ Metric.ball (0 : ℝ × ℝ) ε := by
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖s₁ • u₁‖ ≤ eucNorm (s₁ • u₁) := norm_le_eucNorm _
            _ = s₁ := by rw [eucNorm_smul hs₁_pos.le, hu₁, mul_one]
            _ ≤ r₀ := hs₁_mem.2
            _ < ε := half_lt_self hε
        have hball₂ : s₂ • u₂ ∈ Metric.ball (0 : ℝ × ℝ) ε := by
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖s₂ • u₂‖ ≤ eucNorm (s₂ • u₂) := norm_le_eucNorm _
            _ = s₂ := by rw [eucNorm_smul hs₂_pos.le, hu₂, mul_one]
            _ ≤ r₀ := hs₂_mem.2
            _ < ε := half_lt_self hε
        have hGs_eq : G (s₁ • u₁) = G (s₂ • u₂) := by
          rw [hray₁ s₁ hs₁_pos, hray₂ s₂ hs₂_pos, hv_eq]
          change f₁ s₁ • v₂ = f₂ s₂ • v₂
          rw [hs₁_eq, hs₂_eq]
        have hsu_eq : s₁ • u₁ = s₂ • u₂ := hG_ball_inj hball₁ hball₂ hGs_eq
        have hs_eq : s₁ = s₂ := by
          have := congrArg eucNorm hsu_eq
          rwa [eucNorm_smul hs₁_pos.le, hu₁, mul_one, eucNorm_smul hs₂_pos.le, hu₂, mul_one] at this
        rw [hs_eq] at hsu_eq
        exact smul_right_injective (ℝ × ℝ) hs₂_pos.ne' hsu_eq
      have hr_eq : r₁ = r₂ := hinj₁ hr₁ hr₂ (by
        have : G (r₁ • u₁) = G (r₂ • u₁) := by rw [← hw₁_eq, hEq, hw₂_eq, hu_eq]
        exact congrArg eucNorm this)
      rw [hw₁_eq, hw₂_eq, hr_eq, hu_eq]
  intro z₁ z₂ hFz
  exact H_Y.injective (hG_inj (by simp [G, hFz]))

/-! ### 4. Annular case -/

private def toComplex (w : ℝ × ℝ) : ℂ := (w.1 : ℂ) + (w.2 : ℂ) * Complex.I

private lemma continuous_toComplex : Continuous toComplex := by
  unfold toComplex; fun_prop

private lemma norm_toComplex (w : ℝ × ℝ) : ‖toComplex w‖ = eucNorm w := by
  rw [toComplex, Complex.norm_eq_sqrt_sq_add_sq, eucNorm_eq_sqrt]
  simp

private lemma toComplex_injective : Function.Injective toComplex := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [toComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at hre him
  exact Prod.ext hre him

private lemma toComplex_eq_zero_iff {w : ℝ × ℝ} : toComplex w = 0 ↔ w = 0 := by
  rw [← norm_eq_zero, norm_toComplex, eucNorm_eq_zero_iff]

private lemma isOpen_eucNorm_image {V : Set (ℝ × ℝ)} (hVo : IsOpen V) (hV0 : (0 : ℝ × ℝ) ∉ V) :
    IsOpen (eucNorm '' V) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨w, hwV, rfl⟩
  have hw0 : w ≠ 0 := fun h ↦ hV0 (h ▸ hwV)
  have hr : 0 < eucNorm w := eucNorm_pos_iff.mpr hw0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo w hwV
  refine ⟨min (eucNorm w) δ, lt_min hr hδ, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have ht_pos : 0 < t := by
    have h1 := (abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))).1
    linarith
  let w' : ℝ × ℝ := (t / eucNorm w) • w
  have hw'_mem : w' ∈ V := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w' - w = ((t - eucNorm w) / eucNorm w) • w := by
      ext <;> simp only [w', Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [hr.ne']
    calc ‖w' - w‖ ≤ eucNorm (w' - w) := norm_le_eucNorm _
      _ = |(t - eucNorm w) / eucNorm w| * eucNorm w := by
          rw [hsub]
          have hsm : ∀ c : ℝ, eucNorm (c • w) = |c| * eucNorm w := fun c ↦ by
            rw [eucNorm_eq_sqrt, eucNorm_eq_sqrt]
            have : (c * w.1) ^ 2 + (c * w.2) ^ 2 = c ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, this,
              Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
          exact hsm _
      _ = |t - eucNorm w| := by
          rw [abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne']
      _ < δ := lt_of_lt_of_le ht (min_le_right _ _))
  exact ⟨w', hw'_mem, by
    rw [eucNorm_smul (div_nonneg ht_pos.le hr.le), div_mul_cancel₀ _ hr.ne']⟩

private lemma circle_param_eq_iff {α β : ℝ} (hαβ : |α - β| < 2 * Real.pi)
    (hcos : Real.cos α = Real.cos β) (hsin : Real.sin α = Real.sin β) : α = β := by
  have hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hreal : α - β = (n : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at him
    linarith
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hreal, abs_mul, abs_of_pos Real.two_pi_pos] at hαβ
    nlinarith [Real.two_pi_pos]
  rw [hn0, Int.cast_zero, zero_mul] at hreal
  linarith

private lemma circle_exp_ne_of_abs_sub_lt {a b : ℝ} (hne : a ≠ b)
    (hlt : |a - b| < 2 * Real.pi) : Circle.exp a ≠ Circle.exp b := fun h ↦ by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) :=
    congrArg Subtype.val h
  rw [Complex.exp_mul_I, Complex.exp_mul_I] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add] at hre him
  exact hne (circle_param_eq_iff hlt hre him)

/-- **Braun--Llibre global injectivity theorem (annular case)**: if $F : \mathbb{R}^2 \to
\mathbb{R}^2$ is a $C^1$ local diffeomorphism, $X$ is a $C^1$ planar vector field with a singular
point $p$ surrounded annularly by periodic orbits on $\mathbb{R}^2 \setminus \{p\}$, and $F^* X$
is topologically equivalent to $X$ on $\mathbb{R}^2$, then $F$ is globally injective. -/
theorem injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_annular
    {F X : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hinv : ∀ z, (fderiv ℝ F z).IsInvertible) (hX : ContDiff ℝ 1 X)
    {p : ℝ × ℝ} (hXp : X p = 0) (ha : IsPlanarAnnularSurrounding X Set.univ p)
    (heq : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ) :
    Function.Injective F := by
  obtain ⟨q₀, hYq₀, heq_compl⟩ := restrict_equiv_compl_singular hF hinv hX hXp heq
  have heq_Y : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) (Set.univ \ {q₀})
      annularField {(0, 0)}ᶜ := heq_compl.trans ha
  have hF_eq_p : ∀ z, F z = p ↔ z = q₀ :=
    eq_singular_iff_of_compl_equiv_no_zero hinv hXp hYq₀
      (fun w hw ↦ w.2 (Set.mem_singleton_iff.mpr ((annularField_eq_zero_iff w.1).mp hw))) ha heq_Y
  have hcompl_p : (Set.univ \ {p} : Set (ℝ × ℝ)) = {p}ᶜ := by ext z; simp
  have hcompl_q : (Set.univ \ {q₀} : Set (ℝ × ℝ)) = {q₀}ᶜ := by ext z; simp
  rcases ha with ⟨e_X0, hfwd_X, -⟩
  rcases heq_Y with ⟨e_Y0, -, hbwd_Y⟩
  let e_X : ({p}ᶜ : Set (ℝ × ℝ)) ≃ₜ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) :=
    (Homeomorph.setCongr hcompl_p.symm).trans e_X0
  let e_Y : ({q₀}ᶜ : Set (ℝ × ℝ)) ≃ₜ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) :=
    (Homeomorph.setCongr hcompl_q.symm).trans e_Y0
  obtain ⟨H_X, invX, hHX_p, hHX_eq⟩ := puncturedPlane_homeomorph_extend e_X
  obtain ⟨H_Y, invY, hHY_q, hHY_eq⟩ := puncturedPlane_homeomorph_extend e_Y
  let G : ℝ × ℝ → ℝ × ℝ := H_X ∘ F ∘ H_Y.symm
  have hG_cont : Continuous G :=
    H_X.continuous.comp (hF.continuous.comp H_Y.symm.continuous)
  have hG_open : IsOpenMap G :=
    H_X.isOpenMap.comp ((isOpenMap_of_contDiff_isInvertible hF hinv).comp H_Y.symm.isOpenMap)
  have hG_zero : G 0 = 0 := by
    have hHY0 : H_Y.symm 0 = q₀ := H_Y.symm_apply_eq.mpr hHY_q.symm
    simp [G, hHY0, (hF_eq_p q₀).mpr rfl, hHX_p]
  have hG_eq_zero : ∀ w, G w = 0 ↔ w = 0 := fun w ↦ by
    constructor
    · intro h0
      have hFp : F (H_Y.symm w) = p := H_X.injective (h0.trans hHX_p.symm)
      have hq : H_Y.symm w = q₀ := (hF_eq_p _).mp hFp
      exact H_Y.symm.injective (hq.trans (H_Y.symm_apply_eq.mpr hHY_q.symm).symm)
    · rintro rfl; exact hG_zero
  have hG_loc_inj : ∀ w₀ : ℝ × ℝ, ∃ δ > 0, Set.InjOn G (Metric.ball w₀ δ) := fun w₀ ↦ by
    obtain ⟨U, hUo, hzU, hUinj⟩ := locallyInjective_of_contDiff_isInvertible hF hinv (H_Y.symm w₀)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hUo.preimage H_Y.symm.continuous) w₀ hzU
    exact ⟨δ, hδ, fun w₁ hw₁ w₂ hw₂ hEq ↦ H_Y.symm.injective
      (hUinj (hball hw₁) (hball hw₂) (H_X.injective hEq))⟩
  let φ : ℝ → ℝ := fun r ↦ eucNorm (G (r, 0))
  have hG_circle : ∀ w : ℝ × ℝ, eucNorm (G w) = φ (eucNorm w) := fun w ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      change eucNorm (G 0) = eucNorm (G (eucNorm 0, 0))
      rw [eucNorm_eq_zero_iff.mpr rfl, ← Prod.zero_eq_mk, hG_zero]
    · set r := eucNorm w
      have hr : 0 < r := eucNorm_pos_iff.mpr hw0
      set r' := if invY then r⁻¹ else r
      have hr' : 0 < r' := by cases invY <;> positivity
      obtain ⟨γ, Dom, smap, hγ, -, hσ_bij, hσ_conj⟩ :=
        hbwd_Y (fun t ↦ (r' * Real.cos t, r' * Real.sin t)) Set.univ
          (isMaximal_annularField_circle hr')
      have hC_comp : IsCompact {u : ℝ × ℝ | eucNorm u = r} :=
        Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_eucNorm continuous_const)
          (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨r, fun u hu ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (norm_le_eucNorm u).trans (le_of_eq hu)⟩)
      have hγ_img : γ '' Dom = H_Y.symm '' {u : ℝ × ℝ | eucNorm u = r} := by
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨s, -, rfl⟩ := hσ_bij.surjOn ht
          have hγ_ne : γ (smap s) ≠ q₀ := (hγ.1.2.2 (smap s) ht).1.2
          have hs_ne : (r' * Real.cos s, r' * Real.sin s) ≠ (0, 0) :=
            ((isMaximal_annularField_circle hr').1.2.2 s trivial).1
          have heY_val :
              e_Y ⟨γ (smap s), hγ_ne⟩ = ⟨(r' * Real.cos s, r' * Real.sin s), hs_ne⟩ := by
            have h1 : (e_Y.symm ⟨(r' * Real.cos s, r' * Real.sin s), hs_ne⟩ : ℝ × ℝ) =
                γ (smap s) := hσ_conj s trivial
            have h2 : e_Y.symm ⟨(r' * Real.cos s, r' * Real.sin s), hs_ne⟩ =
                ⟨γ (smap s), hγ_ne⟩ := Subtype.ext h1
            exact Subtype.ext (by simpa using congrArg (fun x ↦ (e_Y x : ℝ × ℝ)) h2.symm)
          refine ⟨H_Y (γ (smap s)), ?_, H_Y.symm_apply_apply _⟩
          rw [Set.mem_ofPred_eq, hHY_eq _ hγ_ne, ← applyInv_apply, heY_val, eucNorm_applyInv]
          have hnorm_s : eucNorm (r' * Real.cos s, r' * Real.sin s) = r' := by
            have : (r' * Real.cos s, r' * Real.sin s) ∈ {u : ℝ × ℝ | eucNorm u = r'} :=
              image_annularField_circle hr' ▸ ⟨s, trivial, rfl⟩
            exact this
          rw [hnorm_s]
          cases invY <;> simp [r']
        · rintro ⟨u, hu, rfl⟩
          have hu' : eucNorm u = r := hu
          have hu_ne : u ≠ 0 := eucNorm_pos_iff.mp (hu' ▸ hr)
          have hinv_norm : eucNorm (applyInv invY ⟨u, hu_ne⟩).1 = r' := by
            rw [eucNorm_applyInv]
            cases invY <;> simp only [↓reduceIte, Bool.false_eq_true, r', hu']
          obtain ⟨s, -, hs⟩ : (applyInv invY ⟨u, hu_ne⟩).1 ∈
              (fun t ↦ (r' * Real.cos t, r' * Real.sin t)) '' Set.univ := by
            rw [image_annularField_circle hr']; exact hinv_norm
          have hγ_ne : γ (smap s) ≠ q₀ := (hγ.1.2.2 (smap s) (hσ_bij.mapsTo trivial)).1.2
          have hs_ne : (r' * Real.cos s, r' * Real.sin s) ≠ (0, 0) :=
            ((isMaximal_annularField_circle hr').1.2.2 s trivial).1
          have heY_val :
              e_Y ⟨γ (smap s), hγ_ne⟩ = ⟨(r' * Real.cos s, r' * Real.sin s), hs_ne⟩ := by
            have h1 : (e_Y.symm ⟨(r' * Real.cos s, r' * Real.sin s), hs_ne⟩ : ℝ × ℝ) =
                γ (smap s) := hσ_conj s trivial
            have h2 : e_Y.symm ⟨(r' * Real.cos s, r' * Real.sin s), hs_ne⟩ =
                ⟨γ (smap s), hγ_ne⟩ := Subtype.ext h1
            exact Subtype.ext (by simpa using congrArg (fun x ↦ (e_Y x : ℝ × ℝ)) h2.symm)
          have hHY_eq_u : H_Y (γ (smap s)) = u := by
            rw [hHY_eq _ hγ_ne, ← applyInv_apply, heY_val]
            have hsub : (⟨(r' * Real.cos s, r' * Real.sin s), hs_ne⟩ :
                ({(0, 0)}ᶜ : Set (ℝ × ℝ))) = applyInv invY ⟨u, hu_ne⟩ := Subtype.ext hs
            rw [hsub, applyInv_involutive]
          exact ⟨smap s, hσ_bij.mapsTo trivial,
            H_Y.injective (by rw [H_Y.apply_symm_apply, hHY_eq_u])⟩
      have hI_univ : Dom = Set.univ := domain_eq_univ_of_compact_maximal_pullback hF hinv hX
        (maximal_on_compl_to_univ_pullback hF hinv hX hYq₀ hγ)
        (hγ_img ▸ hC_comp.image H_Y.symm.continuous)
      have hFγ_max : IsPlanarMaximalIntegralCurve X (Set.univ \ {p}) (F ∘ γ) Set.univ :=
        isPlanarMaximalIntegralCurve_univ fun t ↦ by
          have ht : t ∈ Dom := hI_univ ▸ Set.mem_univ t
          have hne : F (γ t) ≠ p := fun h0 ↦ (hγ.1.2.2 t ht).1.2 ((hF_eq_p _).mp h0)
          exact ⟨⟨trivial, hne⟩, (pushforward_integralCurve hF hinv hγ.1 (V := Set.univ)
            (fun _ _ ↦ trivial)).2.2 t ht |>.2⟩
      obtain ⟨η, K, τ, hη, -, hτ_bij, hτ_conj⟩ := hfwd_X (F ∘ γ) Set.univ hFγ_max
      obtain ⟨ρ', hρ', hη_circle⟩ := orbit_annularField_eq_circle ⟨η, K, hη, rfl⟩
      have hconst_circle : ∀ u : ℝ × ℝ, eucNorm u = r →
          eucNorm (G u) = if invX then ρ'⁻¹ else ρ' := fun u hu ↦ by
        obtain ⟨t, -, ht⟩ : H_Y.symm u ∈ γ '' Dom := hγ_img ▸ ⟨u, hu, rfl⟩
        have hF_ne : F (H_Y.symm u) ≠ p := fun h0 ↦
          (eucNorm_pos_iff.mp (hu ▸ hr)) ((hG_eq_zero u).mp (by simp [G, h0, hHX_p]))
        have h1 : (e_X ⟨F (H_Y.symm u), hF_ne⟩ : ℝ × ℝ) = η (τ t) := by
          have hc := hτ_conj t trivial
          have hsub : (Homeomorph.setCongr hcompl_p.symm) ⟨F (H_Y.symm u), hF_ne⟩ =
              ⟨(F ∘ γ) t, (hFγ_max.1.2.2 t trivial).1⟩ := Subtype.ext (congrArg F ht.symm)
          change (e_X0 ((Homeomorph.setCongr hcompl_p.symm) ⟨F (H_Y.symm u), hF_ne⟩) : ℝ × ℝ) = _
          rw [hsub]
          exact hc
        have hnorm_η : eucNorm (η (τ t)) = ρ' := by
          have hmem : η (τ t) ∈ {v : ℝ × ℝ | eucNorm v = ρ'} :=
            hη_circle ▸ ⟨τ t, hτ_bij.mapsTo trivial, rfl⟩
          exact hmem
        change eucNorm (H_X (F (H_Y.symm u))) = _
        rw [hHX_eq _ hF_ne, ← applyInv_apply, eucNorm_applyInv, h1, hnorm_η]
      have hr0_norm : eucNorm (r, 0) = r := by
        rw [eucNorm_eq_sqrt, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]
      rw [hconst_circle w rfl, show φ r =
        eucNorm (G (r, 0)) from rfl, hconst_circle (r, 0) hr0_norm]
  have hφ_pos : ∀ r > 0, 0 < φ r := fun r hr ↦ eucNorm_pos_iff.mpr fun h0 ↦
    hr.ne' (congrArg Prod.fst ((hG_eq_zero (r, 0)).mp h0))
  have hφ_cont : Continuous φ :=
    continuous_eucNorm.comp (hG_cont.comp (continuous_id.prodMk continuous_const))
  have hφ_inj : Set.InjOn φ (Ioi 0) :=
    injOn_of_continuous_open_interval (convex_Ioi 0) hφ_cont.continuousOn fun U hUsub hUo ↦ by
      let W : Set (ℝ × ℝ) := eucNorm ⁻¹' U
      have hWo : IsOpen W := hUo.preimage continuous_eucNorm
      have hGW0 : (0 : ℝ × ℝ) ∉ G '' W := by
        rintro ⟨w, hw, h0⟩
        have hw0 : w = 0 := (hG_eq_zero w).mp h0
        have : (0 : ℝ) ∈ U := by simpa [W, hw0, eucNorm_eq_zero_iff.mpr rfl] using hw
        exact (lt_irrefl 0) (hUsub this)
      have himg : φ '' U = eucNorm '' (G '' W) := by
        ext y; constructor
        · rintro ⟨r, hrU, rfl⟩
          have hr : 0 < r := hUsub hrU
          have hmem : (r, 0) ∈ W := by
            change eucNorm (r, 0) ∈ U
            rwa [eucNorm_eq_sqrt, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]
          exact ⟨G (r, 0), ⟨(r, 0), hmem, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hwW, rfl⟩, rfl⟩
          exact ⟨eucNorm w, hwW, (hG_circle w).symm⟩
      rw [himg]
      exact isOpen_eucNorm_image (hG_open W hWo) hGW0
  -- Circle degree argument on each circle C_r (r > 0)
  let cparam : ℝ → I → ℝ × ℝ :=
    fun r t ↦ (r * Real.cos (2 * Real.pi * t), r * Real.sin (2 * Real.pi * t))
  have hcparam_cont : Continuous (fun p : ℝ × I ↦ cparam p.1 p.2) := by
    unfold cparam; fun_prop
  have hcparam_norm : ∀ {r : ℝ} (hr : 0 < r) (t : I), eucNorm (cparam r t) = r := fun {r} hr t ↦ by
    dsimp only [cparam]
    rw [eucNorm_eq_sqrt]
    have : (r * Real.cos (2 * Real.pi * t)) ^ 2 + (r * Real.sin (2 * Real.pi * t)) ^ 2 = r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t)]
    rw [this, Real.sqrt_sq hr.le]
  have hcparam_01 : ∀ r : ℝ, cparam r 0 = cparam r 1 := fun r ↦ by
    simp [cparam, Real.cos_two_pi, Real.sin_two_pi]
  let zG : ℝ → I → ℂ := fun r t ↦ toComplex (G (cparam r t))
  have hzG_ne : ∀ {r : ℝ} (hr : 0 < r) (t : I), zG r t ≠ 0 := fun {r} hr t h0 ↦ by
    have h1 := (hG_eq_zero _).mp (toComplex_eq_zero_iff.mp h0)
    have h2 := hcparam_norm hr t
    rw [h1, eucNorm_eq_zero_iff.mpr rfl] at h2
    exact hr.ne h2
  have hnorm_zG : ∀ {r : ℝ} (hr : 0 < r) (t : I), ‖zG r t‖ = φ r := fun {r} hr t ↦ by
    dsimp only [zG]
    rw [norm_toComplex, hG_circle, hcparam_norm hr t]
  let base : ∀ (r : ℝ), 0 < r → Circle := fun r hr ↦
    ⟨zG r 0 / (‖zG r 0‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [hzG_ne hr 0])⟩
  let mkLoop : ∀ (r : ℝ) (hr : 0 < r), Path (base r hr) (base r hr) := fun r hr ↦
    { toFun := fun t ↦
        ⟨zG r t / (‖zG r t‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [hzG_ne hr t])⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hzc : Continuous (zG r) := continuous_toComplex.comp
          (hG_cont.comp (hcparam_cont.comp (continuous_const.prodMk continuous_id)))
        exact hzc.div (Complex.continuous_ofReal.comp hzc.norm) fun t ↦
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hzG_ne hr t))
      source' := rfl
      target' := Subtype.ext (by simp [base, zG, hcparam_01]) }
  have hloop_eq_iff : ∀ {r : ℝ} (hr : 0 < r) (t₁ t₂ : I),
      mkLoop r hr t₁ = mkLoop r hr t₂ ↔ G (cparam r t₁) = G (cparam r t₂) := fun {r} hr t₁ t₂ ↦ by
    constructor
    · intro h
      have h1 : zG r t₁ / (‖zG r t₁‖ : ℂ) = zG r t₂ / (‖zG r t₂‖ : ℂ) := congrArg Subtype.val h
      rw [hnorm_zG hr t₁, hnorm_zG hr t₂] at h1
      have hφ_ne : (φ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ_pos r hr).ne'
      exact toComplex_injective ((div_left_inj₀ hφ_ne).mp h1)
    · intro h
      apply Subtype.ext
      change zG r t₁ / (‖zG r t₁‖ : ℂ) = zG r t₂ / (‖zG r t₂‖ : ℂ)
      simp only [zG, h]
  have hlift_mono : ∀ {r : ℝ} (hr : 0 < r) (θ : C(I, ℝ)),
      (∀ t : I, Circle.exp (θ t) = mkLoop r hr t) → StrictMono θ ∨ StrictAnti θ :=
    fun {r} hr θ hθ ↦ by
      refine strictMono_or_strictAnti_of_locallyInj_unitInterval θ.continuous fun t ↦ ?_
      obtain ⟨δ₁, hδ₁, hGinj⟩ := hG_loc_inj (cparam r t)
      have hpc : Continuous (cparam r) := hcparam_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨δ₂, hδ₂, hball⟩ := Metric.continuousAt_iff.mp hpc.continuousAt δ₁ hδ₁
      refine ⟨min δ₂ (1 / 4), lt_min hδ₂ (by norm_num), fun s₁ s₂ hs₁ hs₂ hθeq ↦ ?_⟩
      have hloop : mkLoop r hr s₁ = mkLoop r hr s₂ := by rw [← hθ s₁, ← hθ s₂, hθeq]
      have hGeq : G (cparam r s₁) = G (cparam r s₂) := (hloop_eq_iff hr s₁ s₂).mp hloop
      have hc_eq : cparam r s₁ = cparam r s₂ := hGinj
        (hball (lt_of_lt_of_le hs₁ (min_le_left _ _)))
        (hball (lt_of_lt_of_le hs₂ (min_le_left _ _))) hGeq
      have hcos : Real.cos (2 * Real.pi * s₁) = Real.cos (2 * Real.pi * s₂) :=
        mul_left_cancel₀ hr.ne' (congrArg Prod.fst hc_eq)
      have hsin : Real.sin (2 * Real.pi * s₁) = Real.sin (2 * Real.pi * s₂) :=
        mul_left_cancel₀ hr.ne' (congrArg Prod.snd hc_eq)
      have hdist_s : |(s₁ : ℝ) - (s₂ : ℝ)| < 1 / 2 := by
        have h1 : |(s₁ : ℝ) - (t : ℝ)| < 1 / 4 := by
          simpa [Subtype.dist_eq, Real.dist_eq] using lt_of_lt_of_le hs₁ (min_le_right _ _)
        have h2 : |(s₂ : ℝ) - (t : ℝ)| < 1 / 4 := by
          simpa [Subtype.dist_eq, Real.dist_eq] using lt_of_lt_of_le hs₂ (min_le_right _ _)
        calc |(s₁ : ℝ) - (s₂ : ℝ)| = |((s₁ : ℝ) - (t : ℝ)) - ((s₂ : ℝ) - (t : ℝ))| := by ring_nf
          _ ≤ |(s₁ : ℝ) - (t : ℝ)| + |(s₂ : ℝ) - (t : ℝ)| := abs_sub _ _
          _ < 1 / 4 + 1 / 4 := add_lt_add h1 h2
          _ = 1 / 2 := by norm_num
      have hαβ : |2 * Real.pi * s₁ - 2 * Real.pi * s₂| < 2 * Real.pi := by
        rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.two_pi_pos]
      have hmul_eq := circle_param_eq_iff hαβ hcos hsin
      exact Subtype.ext (mul_left_cancel₀ Real.two_pi_pos.ne' hmul_eq)
  obtain ⟨ε₀, hε₀, hG_ball0⟩ := hG_loc_inj 0
  set r₀ := ε₀ / 2
  have hr₀ : 0 < r₀ := half_pos hε₀
  have hdeg_r₀ : Circle.degree (mkLoop r₀ hr₀) = 1 ∨ Circle.degree (mkLoop r₀ hr₀) = -1 := by
    obtain ⟨θ, hθ⟩ := Circle.exists_lift (mkLoop r₀ hr₀)
    have hθ_sub := Circle.sub_eq_degree_mul (mkLoop r₀ hr₀) θ.continuous hθ
    set d := Circle.degree (mkLoop r₀ hr₀)
    have hloop_inj : ∀ t₁ t₂ : I, (t₁ : ℝ) < 1 → (t₂ : ℝ) < 1 →
        mkLoop r₀ hr₀ t₁ = mkLoop r₀ hr₀ t₂ → t₁ = t₂ := fun t₁ t₂ ht₁ ht₂ hEq ↦ by
      have hGeq : G (cparam r₀ t₁) = G (cparam r₀ t₂) := (hloop_eq_iff hr₀ t₁ t₂).mp hEq
      have hmem : ∀ t : I, cparam r₀ t ∈ Metric.ball (0 : ℝ × ℝ) ε₀ := fun t ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖cparam r₀ t‖ ≤ eucNorm (cparam r₀ t) := norm_le_eucNorm _
          _ = r₀ := hcparam_norm hr₀ t
          _ < ε₀ := half_lt_self hε₀
      have hceq : cparam r₀ t₁ = cparam r₀ t₂ := hG_ball0 (hmem t₁) (hmem t₂) hGeq
      have hcos : Real.cos (2 * Real.pi * t₁) = Real.cos (2 * Real.pi * t₂) :=
        mul_left_cancel₀ hr₀.ne' (congrArg Prod.fst hceq)
      have hsin : Real.sin (2 * Real.pi * t₁) = Real.sin (2 * Real.pi * t₂) :=
        mul_left_cancel₀ hr₀.ne' (congrArg Prod.snd hceq)
      have hαβ : |2 * Real.pi * t₁ - 2 * Real.pi * t₂| < 2 * Real.pi := by
        rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
        have : |(t₁ : ℝ) - (t₂ : ℝ)| < 1 := abs_lt.mpr ⟨by linarith [t₁.2.1], by linarith [t₂.2.1]⟩
        nlinarith [Real.two_pi_pos]
      exact Subtype.ext (mul_left_cancel₀ Real.two_pi_pos.ne' (circle_param_eq_iff hαβ hcos hsin))
    have hθ_mono := hlift_mono hr₀ θ hθ
    have hd_ne : d ≠ 0 := by
      intro hd0
      rw [hd0, Int.cast_zero, zero_mul, sub_eq_zero] at hθ_sub
      rcases hθ_mono with hm | ha
      · exact (hm (zero_lt_one (α := I))).ne' hθ_sub
      · exact (ha (zero_lt_one (α := I))).ne hθ_sub
    have hd_le : |d| ≤ 1 := by
      by_contra hgt
      have hge2 : (2 : ℤ) ≤ |d| := by omega
      rcases le_or_gt 0 d with hd_pos | hd_neg
      · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (abs_of_nonneg hd_pos ▸ hge2 : (2 : ℤ) ≤ d)
        have hlt1 : θ 0 < θ 0 + 2 * Real.pi := by linarith [Real.two_pi_pos]
        have hlt2 : θ 0 + 2 * Real.pi < θ 1 := by nlinarith [Real.two_pi_pos]
        obtain ⟨t, -, hθt⟩ :=
          intermediate_value_Icc (zero_le_one (α := I)) θ.continuous.continuousOn ⟨hlt1.le, hlt2.le⟩
        have ht_lt : (t : ℝ) < 1 := by
          by_contra hge
          have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp hge))
          linarith [ht1 ▸ hθt]
        have ht_ne : t ≠ 0 := fun h0 ↦ hlt1.ne (by rw [h0] at hθt; exact hθt)
        have hloop_eq : mkLoop r₀ hr₀ t = mkLoop r₀ hr₀ 0 := by
          rw [← hθ t, ← hθ 0, hθt, Circle.exp_add, Circle.exp_two_pi, mul_one]
        exact ht_ne (hloop_inj t 0 ht_lt zero_lt_one hloop_eq)
      · have hd2 : (d : ℝ) ≤ -2 := by
          have : (2 : ℤ) ≤ -d := abs_of_neg hd_neg ▸ hge2
          have : d ≤ -2 := by omega
          exact_mod_cast this
        have hlt1 : θ 1 < θ 0 - 2 * Real.pi := by nlinarith [Real.two_pi_pos]
        have hlt2 : θ 0 - 2 * Real.pi < θ 0 := by linarith [Real.two_pi_pos]
        obtain ⟨t, -, hθt⟩ :=
          intermediate_value_Icc' (zero_le_one (α :=
            I)) θ.continuous.continuousOn ⟨hlt1.le, hlt2.le⟩
        have ht_lt : (t : ℝ) < 1 := by
          by_contra hge
          have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp hge))
          linarith [ht1 ▸ hθt]
        have ht_ne : t ≠ 0 := fun h0 ↦ hlt2.ne' (h0 ▸ hθt)
        have hloop_eq : mkLoop r₀ hr₀ t = mkLoop r₀ hr₀ 0 := by
          rw [← hθ t, ← hθ 0, hθt, Circle.exp_sub, Circle.exp_two_pi, div_one]
        exact ht_ne (hloop_inj t 0 ht_lt zero_lt_one hloop_eq)
    have hbd := abs_le.mp hd_le
    omega
  have hdeg_all : ∀ {r : ℝ} (hr : 0 < r), Circle.degree (mkLoop r hr) =
    Circle.degree (mkLoop r₀ hr₀) :=
    fun {r} hr ↦ by
      let H : C(I × I, ℂ) :=
        ⟨fun st ↦ zG ((1 - (st.1 : ℝ)) * r₀ + (st.1 : ℝ) * r) st.2, by
          have hrad : Continuous (fun st : I × I ↦ (1 - (st.1 : ℝ)) * r₀ + (st.1 : ℝ) * r) := by
            fun_prop
          exact continuous_toComplex.comp
            (hG_cont.comp (hcparam_cont.comp (hrad.prodMk continuous_snd)))⟩
      have hH_ne : ∀ st : I × I, H st ≠ 0 := fun ⟨s, t⟩ ↦
        hzG_ne (by
          have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
          by_cases h0 : (s : ℝ) = 0
          · simp [h0, hr₀]
          · exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 hr₀.le)
              (mul_pos (lt_of_le_of_ne hs0 (Ne.symm h0)) hr)) t
      exact (Circle.degree_eq_of_homotopy_div_norm (mkLoop r₀ hr₀) (mkLoop r hr) H hH_ne
        (fun t ↦ by simp [mkLoop, H]; rfl)
        (fun t ↦ by simp [mkLoop, H]; rfl)
        (fun s ↦ by simp [H, zG, hcparam_01])).symm
  have hG_inj_circle : ∀ {r : ℝ} (hr : 0 < r), Set.InjOn G {w : ℝ × ℝ | eucNorm w = r} :=
    fun {r} hr w₁ hw₁ w₂ hw₂ hGeq ↦ by
      have hparam : ∀ w : ℝ × ℝ, eucNorm w = r → ∃ t : I, (t : ℝ) < 1 ∧ cparam r t = w :=
        fun w hw ↦ by
          obtain ⟨α, -, hα⟩ : w ∈ (fun t ↦ (r * Real.cos t, r * Real.sin t)) '' Set.univ := by
            rw [image_annularField_circle hr]; exact hw
          let k : ℤ := ⌊α / (2 * Real.pi)⌋
          let u : ℝ := α / (2 * Real.pi) - (k : ℝ)
          have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le _)
          have hu1 : u < 1 := by linarith [Int.lt_floor_add_one (α / (2 * Real.pi))]
          refine ⟨⟨u, hu0, hu1.le⟩, hu1, ?_⟩
          have hangle : 2 * Real.pi * u = α - (k : ℝ) * (2 * Real.pi) := by
            dsimp only [u]; field_simp [Real.two_pi_pos.ne']
          have hcos : Real.cos (2 * Real.pi * u) = Real.cos α := by
            rw [hangle, Real.cos_sub_int_mul_two_pi]
          have hsin : Real.sin (2 * Real.pi * u) = Real.sin α := by
            rw [hangle, Real.sin_sub_int_mul_two_pi]
          simpa [cparam, hcos, hsin] using hα
      obtain ⟨t₁, ht₁, rfl⟩ := hparam w₁ hw₁
      obtain ⟨t₂, ht₂, rfl⟩ := hparam w₂ hw₂
      obtain ⟨θ, hθ⟩ := Circle.exists_lift (mkLoop r hr)
      have hθ_sub : θ 1 - θ 0 = Circle.degree (mkLoop r hr) * (2 * Real.pi) :=
        Circle.sub_eq_degree_mul (mkLoop r hr) θ.continuous hθ
      rw [hdeg_all hr] at hθ_sub
      have hθ_mono := hlift_mono hr θ hθ
      have hloop_eq : mkLoop r hr t₁ = mkLoop r hr t₂ := (hloop_eq_iff hr t₁ t₂).mpr hGeq
      have hexp_eq : Circle.exp (θ t₁) = Circle.exp (θ t₂) := by
        rw [hθ t₁, hθ t₂, hloop_eq]
      have ht_eq : t₁ = t₂ := by
        clear hw₁ hw₂
        by_contra hne
        wlog hlt : t₁ < t₂ generalizing t₁ t₂
        · exact this t₂ ht₂ t₁ ht₁ hGeq.symm hloop_eq.symm hexp_eq.symm (Ne.symm hne)
            (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
        have ht₂_lt1 : t₂ < 1 := ht₂
        have ht₁_ge0 : (0 : I) ≤ t₁ := t₁.2.1
        rcases hθ_mono with hm | ha
        · have h1 : θ 0 ≤ θ t₁ := hm.monotone ht₁_ge0
          have h2 : θ t₁ < θ t₂ := hm hlt
          have h3 : θ t₂ < θ 1 := hm ht₂_lt1
          have hlen : θ 1 - θ 0 = 2 * Real.pi := by
            rcases hdeg_r₀ with h | h
            · simpa [h] using hθ_sub
            · exfalso; rw [h] at hθ_sub; push_cast at hθ_sub; nlinarith [Real.two_pi_pos]
          exact circle_exp_ne_of_abs_sub_lt h2.ne
            (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h2)]; linarith) hexp_eq
        · have h1 : θ t₁ ≤ θ 0 := ha.antitone ht₁_ge0
          have h2 : θ t₂ < θ t₁ := ha hlt
          have h3 : θ 1 < θ t₂ := ha ht₂_lt1
          have hlen : θ 0 - θ 1 = 2 * Real.pi := by
            rcases hdeg_r₀ with h | h
            · exfalso; rw [h] at hθ_sub; push_cast at hθ_sub; nlinarith [Real.two_pi_pos]
            · rw [h] at hθ_sub; push_cast at hθ_sub; linarith
          exact circle_exp_ne_of_abs_sub_lt h2.ne'
            (by rw [abs_of_pos (sub_pos.mpr h2)]; linarith) hexp_eq
      rw [ht_eq]
  have hG_inj : Function.Injective G := fun w₁ w₂ hEq ↦ by
    by_cases hw₁ : w₁ = 0
    · subst hw₁; exact ((hG_eq_zero w₂).mp (hEq.symm.trans hG_zero)).symm
    · have hw₂ : w₂ ≠ 0 := fun h0 ↦ hw₁ ((hG_eq_zero w₁).mp (hEq.trans (h0 ▸ hG_zero)))
      have hr₁ : 0 < eucNorm w₁ := eucNorm_pos_iff.mpr hw₁
      have hr₂ : 0 < eucNorm w₂ := eucNorm_pos_iff.mpr hw₂
      have hr_eq : eucNorm w₁ = eucNorm w₂ := hφ_inj hr₁ hr₂ (by
        rw [← hG_circle w₁, ← hG_circle w₂, hEq])
      exact hG_inj_circle hr₁ rfl hr_eq.symm hEq
  intro z₁ z₂ hFz
  exact H_Y.injective (hG_inj (by simp [G, hFz]))

/-! ### 5. Combined Braun--Llibre parallel pullback global injectivity theorem -/

/-- **Braun--Llibre parallel pullback global injectivity theorem**: if $F : \mathbb{R}^2 \to
\mathbb{R}^2$ is a $C^1$ local diffeomorphism, $X$ is a $C^1$ planar vector field that is
globally strip parallel or has a singular point surrounded annularly or radially by orbits, and
$F^* X$ is topologically equivalent to $X$ on $\mathbb{R}^2$, then $F$ is globally injective. -/
theorem injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_parallel
    {F X : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hinv : ∀ z, (fderiv ℝ F z).IsInvertible) (hX : ContDiff ℝ 1 X)
    (hpar : (∃ p, X p = 0 ∧ IsPlanarAnnularSurrounding X Set.univ p) ∨
      (∃ p, X p = 0 ∧ IsPlanarRadialSurrounding X Set.univ p) ∨
      IsPlanarStrip X Set.univ)
    (heq : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ) :
    Function.Injective F := by
  rcases hpar with ⟨p, hXp, ha⟩ | ⟨p, hXp, hr⟩ | hs
  · exact injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_annular
      hF hinv hX hXp ha heq
  · exact injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_radial
      hF hinv hX hXp hr heq
  · exact injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_strip
      hF hinv hX hs heq

end PaperLib.Dynamics
