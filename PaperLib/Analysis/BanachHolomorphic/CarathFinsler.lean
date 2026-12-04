module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.HahnBanach
import PaperLib.Analysis.BanachHolomorphic.Analyticity

/-!
# The Carathéodory--Reiffen Infinitesimal Finsler Metric

This module develops the Carathéodory--Reiffen infinitesimal Finsler seminorm
`Complex.carathFinsler` on open subsets $D$ of a complex normed space $E$:
\[
  \alpha_D(x, v) = \sup \bigl\{ \|Dg(x) v\| \;\big|\; g \colon D \to \mathbb{B}_{\mathbb{C}}(0, 1)
  \text{ complex differentiable on } D \bigr\}.
\]

## Main declarations

- `Complex.carathFinsler`, `Complex.carathFinsler_def`, `Complex.carathFinsler_nonneg`,
  `Complex.carathFinsler_zero`, `Complex.carathFinsler_bddAbove`.
- `Complex.carathFinsler_le_of_ball_subset`, `Complex.carathFinsler_le_of_isOpen`,
  `Complex.le_carathFinsler_of_isBounded`: upper and lower Euclidean equivalence bounds.
- `Complex.carathFinsler_smul`, `Complex.carathFinsler_neg`, `Complex.carathFinsler_add_le`,
  `Complex.abs_carathFinsler_sub_le_right`: seminorm axioms in the tangent vector.
- `Complex.abs_carathFinsler_sub_le_of_ball`, `Complex.continuousOn_carathFinsler`:
  local Lipschitz continuity in the base point and joint continuity on $D \times E$.
- `Complex.carathFinsler_comp_le`: Schwarz--Pick non-expansiveness under holomorphic maps.
- `Complex.carathFinsler_fderiv_le_of_ball_subset`: Earle--Hamilton infinitesimal contraction
  when $B_E(f(x), \delta) \subseteq D$ for all $x \in D$.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Pointwise

section CarathFinsler

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace Complex

/-- The **Carathéodory--Reiffen Finsler seminorm** at `x` in direction `v` on `D : Set E`:
`sSup { ‖fderiv ℂ g x v‖ | g ∈ Hol(D, 𝔹(0, 1)) }`. -/
def carathFinsler (D : Set E) (x v : E) : ℝ :=
  sSup {r : ℝ | ∃ g : E → ℂ, DifferentiableOn ℂ g D ∧
    Set.MapsTo g D (Metric.ball (0 : ℂ) 1) ∧ r = ‖fderiv ℂ g x v‖}

/-- Definitional formula for `Complex.carathFinsler`. -/
theorem carathFinsler_def (D : Set E) (x v : E) :
    carathFinsler D x v =
      sSup {r : ℝ | ∃ g : E → ℂ, DifferentiableOn ℂ g D ∧
        Set.MapsTo g D (Metric.ball (0 : ℂ) 1) ∧ r = ‖fderiv ℂ g x v‖} :=
  rfl

private lemma carathSet_nonempty (D : Set E) (x v : E) :
    ({r : ℝ | ∃ g : E → ℂ, DifferentiableOn ℂ g D ∧
      Set.MapsTo g D (Metric.ball (0 : ℂ) 1) ∧ r = ‖fderiv ℂ g x v‖}).Nonempty :=
  ⟨0, fun _ ↦ 0, differentiableOn_const _, fun _ _ ↦ Metric.mem_ball_self zero_lt_one, by simp⟩

private lemma norm_fderiv_le_of_mapsTo_ball_subset {D : Set E} {x : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ D) {g : E → ℂ} (hg_diff : DifferentiableOn ℂ g D)
    (hg_maps : Set.MapsTo g D (Metric.ball (0 : ℂ) 1)) (v : E) :
    ‖fderiv ℂ g x v‖ ≤ r⁻¹ * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let v₀ : E := (‖v‖ : ℂ)⁻¹ • v
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  have hvv₀ : (‖v‖ : ℂ) • v₀ = v := by
    have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  let h : ℂ → ℂ := fun z ↦ g (x + z • v₀)
  have hmaps_slice : MapsTo (fun z : ℂ ↦ x + z • v₀) (Metric.ball (0 : ℂ) r) D := fun z hz ↦ by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv₀_norm, mul_one]
    exact mem_ball_zero_iff.mp hz
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) r) :=
    hg_diff.comp (differentiable_const x |>.add (differentiable_id.smul_const v₀)).differentiableOn
      hmaps_slice
  have hderiv_eq : deriv h 0 = fderiv ℂ g x v₀ := by
    have hgx : DifferentiableAt ℂ g x :=
      hg_diff.differentiableAt (Filter.mem_of_superset (Metric.ball_mem_nhds x hr) hball)
    have hline : HasDerivAt (fun z : ℂ ↦ x + z • v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₀).const_add x
    have h0 : x = x + (0 : ℂ) • v₀ := by simp
    exact (hgx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0).deriv
  have hle_R : ∀ R : ℝ, 0 < R → R < r → ‖deriv h 0‖ ≤ 1 / R := fun R hR hRr ↦ by
    have hcl_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) r :=
      Metric.closedBall_subset_ball hRr
    have hd_cl : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) R) :=
      (hh_diff.mono hcl_sub).diffContOnCl_ball Subset.rfl
    have hsp : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖h z‖ ≤ 1 := fun z hz ↦
      (mem_ball_zero_iff.mp
        (hg_maps (hmaps_slice (hcl_sub (Metric.sphere_subset_closedBall hz))))).le
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd_cl hsp
  have hderiv_le : ‖deriv h 0‖ ≤ r⁻¹ := by
    have htend : Tendsto (fun R : ℝ ↦ 1 / R) (𝓝[<] r) (𝓝 (1 / r)) :=
      (tendsto_const_nhds.div tendsto_id hr.ne').mono_left nhdsWithin_le_nhds
    refine (ge_of_tendsto htend ?_).trans_eq (one_div r)
    filter_upwards [Ioo_mem_nhdsLT hr] with R hR
    exact hle_R R hR.1 hR.2
  have hscale : fderiv ℂ g x v = (‖v‖ : ℂ) • fderiv ℂ g x v₀ := by
    calc fderiv ℂ g x v = fderiv ℂ g x ((‖v‖ : ℂ) • v₀) := congrArg _ hvv₀.symm
      _ = (‖v‖ : ℂ) • fderiv ℂ g x v₀ := map_smul _ _ _
  rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, ← hderiv_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right hderiv_le hv_pos.le

/-- Boundedness of the defining set of `carathFinsler D x v` when `D` is open and `x ∈ D`. -/
theorem carathFinsler_bddAbove {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D) (v : E) :
    BddAbove {r : ℝ | ∃ g : E → ℂ, DifferentiableOn ℂ g D ∧
      Set.MapsTo g D (Metric.ball (0 : ℂ) 1) ∧ r = ‖fderiv ℂ g x v‖} := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD x hx
  refine ⟨r⁻¹ * ‖v‖, ?_⟩
  rintro _ ⟨g, hg_diff, hg_maps, rfl⟩
  exact norm_fderiv_le_of_mapsTo_ball_subset hr hball hg_diff hg_maps v

/-- The Carathéodory--Reiffen Finsler seminorm is always nonnegative. -/
theorem carathFinsler_nonneg (D : Set E) (x v : E) : 0 ≤ carathFinsler D x v := by
  rw [carathFinsler_def]
  exact Real.sSup_nonneg (by rintro _ ⟨g, _, _, rfl⟩; exact norm_nonneg _)

/-- The Carathéodory--Reiffen Finsler seminorm vanishes in the zero direction. -/
@[simp, grind =]
theorem carathFinsler_zero (D : Set E) (x : E) : carathFinsler D x 0 = 0 := by
  apply le_antisymm _ (carathFinsler_nonneg D x 0)
  refine csSup_le (carathSet_nonempty D x 0) ?_
  rintro _ ⟨g, _, _, rfl⟩
  simp

/-- Upper bound on the Carathéodory--Reiffen Finsler seminorm when `Metric.ball x r ⊆ D`. -/
theorem carathFinsler_le_of_ball_subset {D : Set E} {x : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ D) (v : E) :
    carathFinsler D x v ≤ r⁻¹ * ‖v‖ := by
  refine csSup_le (carathSet_nonempty D x v) ?_
  rintro _ ⟨g, hg_diff, hg_maps, rfl⟩
  exact norm_fderiv_le_of_mapsTo_ball_subset hr hball hg_diff hg_maps v

/-- Upper bound on the Carathéodory--Reiffen Finsler seminorm from openness of `D`. -/
theorem carathFinsler_le_of_isOpen {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D) (v : E) :
    ∃ r > 0, Metric.ball x r ⊆ D ∧ carathFinsler D x v ≤ r⁻¹ * ‖v‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD x hx
  exact ⟨r, hr, hball, carathFinsler_le_of_ball_subset hr hball v⟩

/-- Lower bound on the Carathéodory--Reiffen Finsler seminorm on a bounded open set `D`:
`(Metric.diam D + 1)⁻¹ * ‖v‖ ≤ carathFinsler D x v`. -/
theorem le_carathFinsler_of_isBounded {D : Set E} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {x : E} (hx : x ∈ D) (v : E) :
    (Metric.diam D + 1)⁻¹ * ‖v‖ ≤ carathFinsler D x v := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hdiam_nn : 0 ≤ Metric.diam D := Metric.diam_nonneg
  have hden_pos : 0 < Metric.diam D + 1 := by linarith
  obtain ⟨φ, hφ_norm, hφv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  let c : ℂ := ((Metric.diam D + 1 : ℝ)⁻¹ : ℂ)
  let g : E → ℂ := fun y ↦ c * φ (y - x)
  have hg_diff : DifferentiableOn ℂ g D :=
    ((differentiable_const c).mul
      (φ.differentiable.comp (differentiable_id.sub_const x))).differentiableOn
  have hc_norm : ‖c‖ = (Metric.diam D + 1)⁻¹ := by
    dsimp [c]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hg_maps : Set.MapsTo g D (Metric.ball (0 : ℂ) 1) := fun y hy ↦ by
    rw [mem_ball_zero_iff]
    have hdist : ‖y - x‖ ≤ Metric.diam D := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hDbdd hy hx
    calc ‖g y‖ = ‖c‖ * ‖φ (y - x)‖ := norm_mul _ _
      _ ≤ (Metric.diam D + 1)⁻¹ * (‖φ‖ * ‖y - x‖) := by
          rw [hc_norm]
          exact mul_le_mul_of_nonneg_left (φ.le_opNorm _) (inv_nonneg.mpr hden_pos.le)
      _ ≤ (Metric.diam D + 1)⁻¹ * Metric.diam D := by
          rw [hφ_norm, one_mul]
          exact mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hden_pos.le)
      _ < 1 := by
          rw [inv_mul_lt_one₀ hden_pos]
          linarith
  have hg_deriv : fderiv ℂ g x v = c * (‖v‖ : ℂ) := by
    have hg_fderiv : HasFDerivAt g (c • φ) x := by
      have hsub : HasFDerivAt (fun y : E ↦ y - x) (ContinuousLinearMap.id ℂ E) x :=
        (hasFDerivAt_id x).sub_const x
      have hφ_at : HasFDerivAt (fun y : E ↦ φ (y - x)) φ x := by
        simpa [Function.comp_def] using φ.hasFDerivAt.comp x hsub
      exact hφ_at.const_smul c
    have hEq := hg_fderiv.fderiv
    have Happ := DFunLike.congr_fun hEq v
    simpa [smul_eq_mul, hφv] using Happ
  have hmem : ‖fderiv ℂ g x v‖ ∈ {r : ℝ | ∃ g : E → ℂ, DifferentiableOn ℂ g D ∧
      Set.MapsTo g D (Metric.ball (0 : ℂ) 1) ∧ r = ‖fderiv ℂ g x v‖} :=
    ⟨g, hg_diff, hg_maps, rfl⟩
  have hle := le_csSup (carathFinsler_bddAbove hD hx v) hmem
  have hval : ‖fderiv ℂ g x v‖ = (Metric.diam D + 1)⁻¹ * ‖v‖ := by
    rw [hg_deriv, norm_mul, hc_norm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
  exact hval ▸ hle

/-- Complex homogeneity of the Carathéodory--Reiffen Finsler seminorm:
`carathFinsler D x (c • v) = ‖c‖ * carathFinsler D x v`. -/
theorem carathFinsler_smul (D : Set E) (x : E) (c : ℂ) (v : E) :
    carathFinsler D x (c • v) = ‖c‖ * carathFinsler D x v := by
  by_cases hc : c = 0
  · subst hc
    simp
  let S : Set ℝ := {r : ℝ | ∃ g : E → ℂ, DifferentiableOn ℂ g D ∧
    Set.MapsTo g D (Metric.ball (0 : ℂ) 1) ∧ r = ‖fderiv ℂ g x v‖}
  have h_eq : {r : ℝ | ∃ g : E → ℂ, DifferentiableOn ℂ g D ∧
      Set.MapsTo g D (Metric.ball (0 : ℂ) 1) ∧ r = ‖fderiv ℂ g x (c • v)‖} = ‖c‖ • S := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, S]
    constructor
    · rintro ⟨g, hg_diff, hg_maps, rfl⟩
      refine ⟨‖fderiv ℂ g x v‖, ⟨g, hg_diff, hg_maps, rfl⟩, ?_⟩
      rw [map_smul, smul_eq_mul, norm_mul]
    · rintro ⟨s, ⟨g, hg_diff, hg_maps, rfl⟩, rfl⟩
      refine ⟨g, hg_diff, hg_maps, ?_⟩
      rw [map_smul, smul_eq_mul, norm_mul]
  rw [carathFinsler_def, h_eq, carathFinsler_def]
  exact Real.sSup_smul_of_nonneg (norm_nonneg c) S

/-- Symmetry under negation: `carathFinsler D x (-v) = carathFinsler D x v`. -/
@[simp]
theorem carathFinsler_neg (D : Set E) (x v : E) :
    carathFinsler D x (-v) = carathFinsler D x v := by
  simpa using carathFinsler_smul D x (-1) v

/-- Subadditivity of the Carathéodory--Reiffen Finsler seminorm in the tangent vector `v` on an
open domain `D` at `x ∈ D`. -/
theorem carathFinsler_add_le {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D) (u v : E) :
    carathFinsler D x (u + v) ≤ carathFinsler D x u + carathFinsler D x v := by
  refine csSup_le (carathSet_nonempty D x (u + v)) ?_
  rintro _ ⟨g, hg_diff, hg_maps, rfl⟩
  have hu := le_csSup (carathFinsler_bddAbove hD hx u) ⟨g, hg_diff, hg_maps, rfl⟩
  have hv := le_csSup (carathFinsler_bddAbove hD hx v) ⟨g, hg_diff, hg_maps, rfl⟩
  calc ‖fderiv ℂ g x (u + v)‖ = ‖fderiv ℂ g x u + fderiv ℂ g x v‖ := by rw [map_add]
    _ ≤ ‖fderiv ℂ g x u‖ + ‖fderiv ℂ g x v‖ := norm_add_le _ _
    _ ≤ carathFinsler D x u + carathFinsler D x v := add_le_add hu hv

/-- Triangle inequality for the Carathéodory--Reiffen Finsler seminorm in the tangent vector `v`. -/
theorem abs_carathFinsler_sub_le_right {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D)
    (u v : E) :
    |carathFinsler D x u - carathFinsler D x v| ≤ carathFinsler D x (u - v) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := carathFinsler_add_le hD hx (u - v) v
    simpa [sub_add_cancel] using sub_le_iff_le_add.mpr h
  · have h := carathFinsler_add_le hD hx (v - u) u
    rw [← carathFinsler_neg D x (u - v), neg_sub]
    simpa [sub_add_cancel] using sub_le_iff_le_add.mpr h

/-- **Lipschitz continuity in the base point**: if `Metric.ball x₀ R ⊆ D` with `0 < R` and
`x, y ∈ Metric.ball x₀ (R / 2)`, then
`|carathFinsler D x v - carathFinsler D y v| ≤ (16 / R ^ 2) * ‖v‖ * ‖x - y‖`. -/
theorem abs_carathFinsler_sub_le_of_ball {D : Set E} (hD : IsOpen D) {x₀ : E} {R : ℝ}
    (hR : 0 < R) (hball : Metric.ball x₀ R ⊆ D) {x y : E}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (hy : y ∈ Metric.ball x₀ (R / 2)) (v : E) :
    |carathFinsler D x v - carathFinsler D y v| ≤ (16 / R ^ 2) * ‖v‖ * ‖x - y‖ := by
  have hxD : x ∈ D := hball (Metric.ball_subset_ball (by linarith) hx)
  have hyD : y ∈ D := hball (Metric.ball_subset_ball (by linarith) hy)
  suffices h_one : ∀ {g : E → ℂ}, DifferentiableOn ℂ g D →
      Set.MapsTo g D (Metric.ball (0 : ℂ) 1) →
      ‖fderiv ℂ g x v - fderiv ℂ g y v‖ ≤ (16 / R ^ 2) * ‖v‖ * ‖x - y‖ by
    rw [abs_sub_le_iff]
    constructor
    · refine sub_le_iff_le_add.mpr (csSup_le (carathSet_nonempty D x v) ?_)
      rintro _ ⟨g, hg_diff, hg_maps, rfl⟩
      have h1 := h_one hg_diff hg_maps
      have h2 := le_csSup (carathFinsler_bddAbove hD hyD v) ⟨g, hg_diff, hg_maps, rfl⟩
      calc ‖fderiv ℂ g x v‖ ≤ ‖fderiv ℂ g y v‖ + ‖fderiv ℂ g x v - fderiv ℂ g y v‖ :=
            norm_le_insert' _ _
        _ ≤ carathFinsler D y v + (16 / R ^ 2) * ‖v‖ * ‖x - y‖ := add_le_add h2 h1
        _ = (16 / R ^ 2) * ‖v‖ * ‖x - y‖ + carathFinsler D y v := add_comm _ _
    · refine sub_le_iff_le_add.mpr (csSup_le (carathSet_nonempty D y v) ?_)
      rintro _ ⟨g, hg_diff, hg_maps, rfl⟩
      have h1 := h_one hg_diff hg_maps
      have h2 := le_csSup (carathFinsler_bddAbove hD hxD v) ⟨g, hg_diff, hg_maps, rfl⟩
      rw [norm_sub_rev] at h1
      calc ‖fderiv ℂ g y v‖ ≤ ‖fderiv ℂ g x v‖ + ‖fderiv ℂ g y v - fderiv ℂ g x v‖ :=
            norm_le_insert' _ _
        _ ≤ carathFinsler D x v + (16 / R ^ 2) * ‖v‖ * ‖x - y‖ := add_le_add h2 h1
        _ = (16 / R ^ 2) * ‖v‖ * ‖x - y‖ + carathFinsler D x v := add_comm _ _
  intro g hg_diff hg_maps
  by_cases hxy : x = y
  · subst hxy
    simp
  have hg_cd : ContDiffOn ℂ 2 g D :=
    (hg_diff.contDiffOn_of_completeSpace hD).of_le le_top
  have hfg_diff : DifferentiableOn ℂ (fderiv ℂ g) D :=
    (hg_cd.fderiv_of_isOpen hD (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero
  let u : E := x - y
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • u ∈ Metric.ball x₀ (R / 2) := fun t ht ↦ by
    have heq : y + t • u = (1 - t) • y + t • x := by
      dsimp [u]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    have hm := (convex_ball x₀ (R / 2)) hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa [sub_smul, one_smul] using hm
  let γ : ℝ → ℂ := fun t ↦ fderiv ℂ g (y + (t : ℂ) • u) v
  have h_deriv_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ (16 / R ^ 2) * ‖v‖ * ‖u‖ := fun t ht ↦ by
    let w : E := y + t • u
    have hw_ball : w ∈ Metric.ball x₀ (R / 2) := hseg t ht
    have hw_eq : y + (t : ℂ) • u = w := by simp [w]
    have hw_sub : Metric.ball w (R / 2) ⊆ D := fun z hz ↦ by
      apply hball
      rw [Metric.mem_ball] at hz hw_ball ⊢
      linarith [dist_triangle z w x₀]
    let ev : (E →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ v
    have hF_diff : DifferentiableOn ℂ (fun z : E ↦ fderiv ℂ g z v) D :=
      ev.differentiable.comp_differentiableOn hfg_diff
    have hFw : DifferentiableAt ℂ (fun z : E ↦ fderiv ℂ g z v) w :=
      hF_diff.differentiableAt (hD.mem_nhds (hw_sub (Metric.mem_ball_self (half_pos hR))))
    have hline : HasDerivAt (fun s : ℝ ↦ y + (s : ℂ) • u) u t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.smul_const u).const_add y
    have hFw_r : DifferentiableAt ℝ (fun z : E ↦ fderiv ℂ g z v) w :=
      hFw.restrictScalars ℝ
    have hcomp_at : HasDerivAt γ (fderiv ℝ (fun z : E ↦ fderiv ℂ g z v) w u) t :=
      hFw_r.hasFDerivAt.comp_hasDerivAt_of_eq t hline hw_eq.symm
    have hF_c : fderiv ℝ (fun z : E ↦ fderiv ℂ g z v) w u =
        fderiv ℂ (fun z : E ↦ fderiv ℂ g z v) w u := by
      rw [(hFw.hasFDerivAt.restrictScalars ℝ).fderiv]
      rfl
    refine ⟨hcomp_at.differentiableAt, ?_⟩
    rw [hcomp_at.deriv, hF_c]
    by_cases hu0 : u = 0
    · simp [hu0]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u₀ : E := (‖u‖ : ℂ)⁻¹ • u
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
        inv_mul_cancel₀ hu_pos.ne']
    have huu₀ : (‖u‖ : ℂ) • u₀ = u := by
      have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    let ψ : ℂ → ℂ := fun z ↦ fderiv ℂ g (w + z • u₀) v
    have hψ_maps : MapsTo (fun z : ℂ ↦ w + z • u₀) (Metric.ball (0 : ℂ) (R / 4))
        (Metric.ball w (R / 2)) := fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu₀_norm, mul_one]
      linarith
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) (R / 4)) := by
      have hline_c : DifferentiableOn ℂ (fun z : ℂ ↦ w + z • u₀) (Metric.ball (0 : ℂ) (R / 4)) :=
        (differentiable_const w |>.add (differentiable_id.smul_const u₀)).differentiableOn
      exact hF_diff.comp hline_c fun z hz ↦ hw_sub (hψ_maps hz)
    have hψ_bound : ∀ z ∈ Metric.ball (0 : ℂ) (R / 4), ‖ψ z‖ ≤ (4 / R) * ‖v‖ := fun z hz ↦ by
      have hzm : w + z • u₀ ∈ Metric.ball w (R / 4) := by
        rw [mem_ball_zero_iff] at hz
        simpa [Metric.mem_ball, dist_eq_norm, norm_smul, hu₀_norm] using hz
      have hz_sub : Metric.ball (w + z • u₀) (R / 4) ⊆ D := fun q hq ↦ by
        apply hw_sub
        rw [Metric.mem_ball] at hq hzm ⊢
        linarith [dist_triangle q (w + z • u₀) w]
      have h_est := norm_fderiv_le_of_mapsTo_ball_subset (by positivity : 0 < R / 4)
        hz_sub hg_diff hg_maps v
      refine h_est.trans_eq ?_
      field_simp [hR.ne']
    have hψ_deriv0 : deriv ψ 0 = fderiv ℂ (fun z : E ↦ fderiv ℂ g z v) w u₀ := by
      have hline_c : HasDerivAt (fun z : ℂ ↦ w + z • u₀) u₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u₀).const_add w
      have h0 : w = w + (0 : ℂ) • u₀ := by simp
      exact (hFw.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline_c h0).deriv
    have hle_R' : ∀ R' : ℝ, 0 < R' → R' < R / 4 → ‖deriv ψ 0‖ ≤ ((4 / R) * ‖v‖) / R' :=
      fun R' hR' hR'_lt ↦ by
        have hcl_sub : Metric.closedBall (0 : ℂ) R' ⊆ Metric.ball (0 : ℂ) (R / 4) :=
          Metric.closedBall_subset_ball hR'_lt
        have hd_cl : DiffContOnCl ℂ ψ (Metric.ball (0 : ℂ) R') :=
          (hψ_diff.mono hcl_sub).diffContOnCl_ball Subset.rfl
        have hsp : ∀ z ∈ Metric.sphere (0 : ℂ) R', ‖ψ z‖ ≤ (4 / R) * ‖v‖ := fun z hz ↦
          hψ_bound z (hcl_sub (Metric.sphere_subset_closedBall hz))
        exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR' hd_cl hsp
    have hderiv_le : ‖deriv ψ 0‖ ≤ (16 / R ^ 2) * ‖v‖ := by
      have hR4_pos : 0 < R / 4 := by positivity
      have htend : Tendsto (fun R' : ℝ ↦ ((4 / R) * ‖v‖) / R') (𝓝[<] (R / 4))
          (𝓝 (((4 / R) * ‖v‖) / (R / 4))) :=
        (tendsto_const_nhds.div tendsto_id hR4_pos.ne').mono_left nhdsWithin_le_nhds
      refine (ge_of_tendsto htend ?_).trans_eq ?_
      · filter_upwards [Ioo_mem_nhdsLT hR4_pos] with R' hR'
        exact hle_R' R' hR'.1 hR'.2
      · field_simp [hR.ne']
        ring
    have hscale : fderiv ℂ (fun z : E ↦ fderiv ℂ g z v) w u =
        (‖u‖ : ℂ) • fderiv ℂ (fun z : E ↦ fderiv ℂ g z v) w u₀ := by
      calc fderiv ℂ (fun z : E ↦ fderiv ℂ g z v) w u
          = fderiv ℂ (fun z : E ↦ fderiv ℂ g z v) w ((‖u‖ : ℂ) • u₀) := congrArg _ huu₀.symm
        _ = (‖u‖ : ℂ) • fderiv ℂ (fun z : E ↦ fderiv ℂ g z v) w u₀ := map_smul _ _ _
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, ← hψ_deriv0, mul_comm]
    have hmul := mul_le_mul_of_nonneg_right hderiv_le hu_pos.le
    simpa [mul_assoc] using hmul
  have hmvi := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (h_deriv_bound t ht).1) (fun t ht ↦ (h_deriv_bound t ht).2)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ1 : γ 1 = fderiv ℂ g x v := by simp [γ, u]
  have hγ0 : γ 0 = fderiv ℂ g y v := by simp [γ]
  rw [hγ1, hγ0, Real.norm_of_nonneg (sub_nonneg.mpr zero_le_one), sub_zero, mul_one] at hmvi
  exact hmvi

/-- **Joint continuity of `carathFinsler`** on `D × E` whenever `D` is open. -/
theorem continuousOn_carathFinsler {D : Set E} (hD : IsOpen D) :
    ContinuousOn (fun p : E × E ↦ carathFinsler D p.1 p.2) (D ×ˢ Set.univ) := by
  rintro ⟨x₀, v₀⟩ ⟨hx₀, _⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C₁ : ℝ := 2 / R
  let C₂ : ℝ := (16 / R ^ 2) * ‖v₀‖
  let δ : ℝ := min (R / 2) (ε / (2 * (C₁ + C₂ + 1)))
  have hδ : 0 < δ := lt_min (half_pos hR) (by positivity)
  refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
  rcases p with ⟨x, v⟩
  have hdist_x : dist x x₀ < δ := (le_max_left _ _).trans_lt hp
  have hdist_v : dist v v₀ < δ := (le_max_right _ _).trans_lt hp
  have hx_half : x ∈ Metric.ball x₀ (R / 2) := hdist_x.trans_le (min_le_left _ _)
  have hx₀_half : x₀ ∈ Metric.ball x₀ (R / 2) := Metric.mem_ball_self (half_pos hR)
  have hxD : x ∈ D := hball (Metric.ball_subset_ball (by linarith) hx_half)
  have hx_ball : Metric.ball x (R / 2) ⊆ D := fun z hz ↦ by
    apply hball
    rw [Metric.mem_ball] at hz hx_half ⊢
    linarith [dist_triangle z x x₀]
  have htri₁ : |carathFinsler D x v - carathFinsler D x v₀| ≤ C₁ * ‖v - v₀‖ := by
    have h1 := abs_carathFinsler_sub_le_right hD hxD v v₀
    have h2 := carathFinsler_le_of_ball_subset (half_pos hR) hx_ball (v - v₀)
    have hdiv : (R / 2)⁻¹ = C₁ := by dsimp [C₁]; field_simp [hR.ne']
    exact h1.trans (h2.trans_eq (by rw [hdiv]))
  have htri₂ : |carathFinsler D x v₀ - carathFinsler D x₀ v₀| ≤ C₂ * ‖x - x₀‖ :=
    abs_carathFinsler_sub_le_of_ball hD hR hball hx_half hx₀_half v₀
  have hcomb : |carathFinsler D x v - carathFinsler D x₀ v₀| ≤
      C₁ * ‖v - v₀‖ + C₂ * ‖x - x₀‖ := by
    have hadd := abs_add_le (carathFinsler D x v - carathFinsler D x v₀)
      (carathFinsler D x v₀ - carathFinsler D x₀ v₀)
    rw [sub_add_sub_cancel] at hadd
    exact hadd.trans (add_le_add htri₁ htri₂)
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist_x hdist_v
  have hδ_bound : δ ≤ ε / (2 * (C₁ + C₂ + 1)) := min_le_right _ _
  have h1 : C₁ * ‖v - v₀‖ + C₂ * ‖x - x₀‖ ≤ (C₁ + C₂ + 1) * δ := by
    have ha : C₁ * ‖v - v₀‖ ≤ C₁ * δ := mul_le_mul_of_nonneg_left hdist_v.le (by positivity)
    have hb : C₂ * ‖x - x₀‖ ≤ C₂ * δ := mul_le_mul_of_nonneg_left hdist_x.le (by positivity)
    linarith [hδ.le]
  have h2 : (C₁ + C₂ + 1) * δ < ε := by
    have hden_pos : 0 < C₁ + C₂ + 1 := by positivity
    have hm := mul_le_mul_of_nonneg_left hδ_bound hden_pos.le
    have heq : (C₁ + C₂ + 1) * (ε / (2 * (C₁ + C₂ + 1))) = ε / 2 := by
      field_simp [hden_pos.ne']
    linarith [hm.trans_eq heq]
  exact hcomb.trans_lt (h1.trans_lt h2)

/-- **Schwarz--Pick non-expansiveness of the Carathéodory--Reiffen Finsler seminorm**:
if `f : E → F` is holomorphic on an open set `D` and maps `D` into an open set `D'`, then
`carathFinsler D' (f x) (fderiv ℂ f x v) ≤ carathFinsler D x v` for all `x ∈ D` and `v : E`. -/
theorem carathFinsler_comp_le {D : Set E} {D' : Set F} (hD : IsOpen D) (hD' : IsOpen D')
    {f : E → F} (hf_diff : DifferentiableOn ℂ f D) (hf_maps : Set.MapsTo f D D')
    {x : E} (hx : x ∈ D) (v : E) :
    carathFinsler D' (f x) (fderiv ℂ f x v) ≤ carathFinsler D x v := by
  refine csSup_le (carathSet_nonempty D' (f x) (fderiv ℂ f x v)) ?_
  rintro _ ⟨g, hg_diff, hg_maps, rfl⟩
  have hgf_diff : DifferentiableOn ℂ (g ∘ f) D := hg_diff.comp hf_diff hf_maps
  have hgf_maps : Set.MapsTo (g ∘ f) D (Metric.ball (0 : ℂ) 1) := hg_maps.comp hf_maps
  have hfx : DifferentiableAt ℂ f x := hf_diff.differentiableAt (hD.mem_nhds hx)
  have hgfx : DifferentiableAt ℂ g (f x) := hg_diff.differentiableAt (hD'.mem_nhds (hf_maps hx))
  have hchain : fderiv ℂ (g ∘ f) x v = fderiv ℂ g (f x) (fderiv ℂ f x v) := by
    rw [fderiv_comp x hgfx hfx, ContinuousLinearMap.comp_apply]
  rw [← hchain]
  exact le_csSup (carathFinsler_bddAbove hD hx v) ⟨g ∘ f, hgf_diff, hgf_maps, rfl⟩

/-- **Earle--Hamilton infinitesimal contraction lemma**: if `D` is open and bounded, `f : E → E`
is holomorphic on `D`, and `∀ x ∈ D, Metric.ball (f x) δ ⊆ D` for some `δ > 0`, then for
`t = δ / (2 * (Metric.diam D + 1))` we have `(1 + t)⁻¹ < 1` and
`carathFinsler D (f x) (fderiv ℂ f x v) ≤ (1 + t)⁻¹ * carathFinsler D x v` for all `x ∈ D`,
`v : E`. -/
theorem carathFinsler_fderiv_le_of_ball_subset {D : Set E} (hD : IsOpen D)
    (hDbdd : Bornology.IsBounded D) {δ : ℝ} (hδ : 0 < δ)
    {f : E → E} (hf_diff : DifferentiableOn ℂ f D)
    (hball : ∀ x ∈ D, Metric.ball (f x) δ ⊆ D) {x : E} (hx : x ∈ D) (v : E) :
    carathFinsler D (f x) (fderiv ℂ f x v) ≤
      (1 + δ / (2 * (Metric.diam D + 1)))⁻¹ * carathFinsler D x v := by
  have hdiam_nn : 0 ≤ Metric.diam D := Metric.diam_nonneg
  set t : ℝ := δ / (2 * (Metric.diam D + 1))
  have ht_pos : 0 < t := by positivity
  have h1t_pos : 0 < 1 + t := by linarith
  have hf_maps : Set.MapsTo f D D := fun y hy ↦ hball y hy (Metric.mem_ball_self hδ)
  let φ : E → E := fun y ↦ f y + (t : ℂ) • (f y - f x)
  have hφ_diff : DifferentiableOn ℂ φ D :=
    hf_diff.add ((hf_diff.sub (differentiableOn_const (f x))).const_smul (t : ℂ))
  have hφ_maps : Set.MapsTo φ D D := fun y hy ↦ by
    apply hball y hy
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : φ y - f y = (t : ℂ) • (f y - f x) := by dsimp [φ]; abel
    have hdist : ‖f y - f x‖ ≤ Metric.diam D := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hDbdd (hf_maps hy) (hf_maps hx)
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hden_pos : 0 < Metric.diam D + 1 := by linarith
    calc t * ‖f y - f x‖ ≤ t * Metric.diam D := mul_le_mul_of_nonneg_left hdist ht_pos.le
      _ = (δ / 2) * (Metric.diam D / (Metric.diam D + 1)) := by
          dsimp [t]
          field_simp [hden_pos.ne']
      _ ≤ (δ / 2) * 1 := by
          gcongr
          exact (div_le_one hden_pos).2 (by linarith)
      _ < δ := by linarith
  have hφx : φ x = f x := by simp [φ]
  have hφ_deriv : fderiv ℂ φ x = ((1 + t : ℝ) : ℂ) • fderiv ℂ f x := by
    have hfx : DifferentiableAt ℂ f x := hf_diff.differentiableAt (hD.mem_nhds hx)
    have h1 : HasFDerivAt (fun y : E ↦ f y - f x) (fderiv ℂ f x) x := by
      simpa using hfx.hasFDerivAt.sub_const (f x)
    have h2 : HasFDerivAt φ (fderiv ℂ f x + (t : ℂ) • fderiv ℂ f x) x :=
      hfx.hasFDerivAt.add (h1.const_smul (t : ℂ))
    have hsum : fderiv ℂ f x + (t : ℂ) • fderiv ℂ f x = ((1 + t : ℝ) : ℂ) • fderiv ℂ f x := by
      ext w
      simp [add_smul]
    exact hsum ▸ h2.fderiv
  refine csSup_le (carathSet_nonempty D (f x) (fderiv ℂ f x v)) ?_
  rintro _ ⟨g, hg_diff, hg_maps, rfl⟩
  have hgf_diff : DifferentiableOn ℂ (g ∘ φ) D := hg_diff.comp hφ_diff hφ_maps
  have hgf_maps : Set.MapsTo (g ∘ φ) D (Metric.ball (0 : ℂ) 1) := hg_maps.comp hφ_maps
  have hcomp_le := le_csSup (carathFinsler_bddAbove hD hx v) ⟨g ∘ φ, hgf_diff, hgf_maps, rfl⟩
  have hφ_at : DifferentiableAt ℂ φ x := hφ_diff.differentiableAt (hD.mem_nhds hx)
  have hgfx_at : DifferentiableAt ℂ g (φ x) :=
    hg_diff.differentiableAt (hD.mem_nhds (hφ_maps hx))
  have hchain : fderiv ℂ (g ∘ φ) x v =
      ((1 + t : ℝ) : ℂ) • fderiv ℂ g (f x) (fderiv ℂ f x v) := by
    rw [fderiv_comp x hgfx_at hφ_at, ContinuousLinearMap.comp_apply, hφx, hφ_deriv]
    simp
  rw [hchain, norm_smul, Complex.norm_real, Real.norm_of_nonneg h1t_pos.le] at hcomp_le
  exact (le_inv_mul_iff₀ h1t_pos).mpr hcomp_le

end Complex

end CarathFinsler

end
