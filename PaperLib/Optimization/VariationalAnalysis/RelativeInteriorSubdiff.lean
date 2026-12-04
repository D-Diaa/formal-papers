/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Rockafellar's Relative-Interior Subdifferential Sum Rule

In a finite-dimensional real inner product space `H`, if `f, g : H → EReal` have convex real
epigraphs, never take `-∞`, and the relative (intrinsic) interiors of their effective domains meet,
then the subdifferential of `f + g` at every point equals the Minkowski sum of their
subdifferentials:

$$\partial (f + g)(x) = \partial f(x) + \partial g(x).$$

In particular, when `g = charIndicator C` is the characteristic indicator of a convex subset `C`
whose intrinsic interior meets `ri(dom f)`, constrained minimization `IsMinOn f C x` (`x ∈ C`) is
characterized by `0 ∈ ∂f(x) + ∂δ_C(x)`. All results in this module are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `VariationalAnalysis.intrinsicInterior_sub_nonempty_of_inter`: if the intrinsic interiors of two
  convex sets in a finite-dimensional real normed space meet, `0` lies in the intrinsic interior of
  their Minkowski difference `S - T`.
- `VariationalAnalysis.ne_bot_of_convex_epigraph_of_mem_intrinsicInterior`: a functional with convex
  real epigraph that is finite at an intrinsic interior point of its effective domain never takes
  `-∞`.
- `VariationalAnalysis.subdifferential_add_subdifferential_subset`: unconditional superadditivity
  `∂f(x) + ∂g(x) ⊆ ∂(f + g)(x)` for functionals avoiding `-∞`.
- `VariationalAnalysis.subdifferential_add_eq_of_inter_intrinsicInterior`: Rockafellar's
  relative-interior subdifferential sum rule `∂(f + g)(x) = ∂f(x) + ∂g(x)`.
- `VariationalAnalysis.mem_subdifferential_add_iff_of_inter_intrinsicInterior`: pointwise
  membership characterization of `∂(f + g)(x)`.
- `VariationalAnalysis.subdifferential_add_charIndicator_eq_of_inter_intrinsicInterior`: indicator
  specialization `∂(f + δ_C)(x) = ∂f(x) + ∂δ_C(x)`.
- `VariationalAnalysis.isMinOn_iff_zero_mem_subdifferential_add_subdifferential_charIndicator`:
  first-order optimality equivalence `IsMinOn f C x ↔ ∃ u ∈ ∂f(x), -u ∈ ∂δ_C(x)` under relative
  interior qualification.
- `VariationalAnalysis.exists_nontrivial_subdifferential_add_eq` and
  `VariationalAnalysis.exists_nontrivial_subdifferential_add_ne_of_disjoint_intrinsicInterior`:
  nontrivial positive and sharpness witnesses showing necessity of relative-interior intersection.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 23.8,
  doi:10.1515/9781400873173.
- J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., Springer,
  2006, doi:10.1007/978-0-387-31256-9.
- J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer, 2001,
  doi:10.1007/978-3-642-56468-0.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace VariationalAnalysis

section RelativeInteriorGeometry

private lemma vectorSpan_eq_span_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (h0 : (0 : E) ∈ S) : vectorSpan ℝ S = Submodule.span ℝ S := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun x hx ↦ ?_)
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
  · have hsub := vsub_mem_vectorSpan ℝ hx h0
    rwa [vsub_eq_sub, sub_zero] at hsub

private lemma span_direction_inter_eq_top {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (h0 : (0 : E) ∈ S) :
    let V : Submodule ℝ E := (affineSpan ℝ S).direction
    Submodule.span ℝ {v : V | (v : E) ∈ S} = ⊤ := by
  intro V
  let S_V : Set V := {v : V | (v : E) ∈ S}
  rw [eq_top_iff]
  intro v _
  have hv_dir : (v : E) ∈ vectorSpan ℝ S := by
    simpa only [V, direction_affineSpan] using v.2
  rw [vectorSpan_eq_span_of_zero_mem h0] at hv_dir
  suffices h : ∀ x : E, x ∈ Submodule.span ℝ S →
      ∃ hx : x ∈ V, (⟨x, hx⟩ : V) ∈ Submodule.span ℝ S_V
    from (h v.1 hv_dir).2
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    have hyV : y ∈ V := by
      change y ∈ (affineSpan ℝ S).direction
      rw [direction_affineSpan, vectorSpan_eq_span_of_zero_mem h0]
      exact Submodule.subset_span hy
    exact ⟨hyV, Submodule.subset_span hy⟩
  | zero => exact ⟨zero_mem V, zero_mem _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨hxV, hxS⟩ := ihx
    obtain ⟨hyV, hyS⟩ := ihy
    exact ⟨add_mem hxV hyV, add_mem hxS hyS⟩
  | smul a x _ ihx =>
    obtain ⟨hxV, hxS⟩ := ihx
    exact ⟨Submodule.smul_mem V a hxV, Submodule.smul_mem _ a hxS⟩

private lemma exists_fin_basis_mem_of_span_eq_top {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hspan : Submodule.span ℝ S = ⊤) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) ℝ V), ∀ k : Fin m, b k ∈ S := by
  let hli0 : LinearIndepOn ℝ id (∅ : Set V) := linearIndepOn_empty ℝ id
  let I : Set V := hli0.extend (Set.empty_subset S)
  have hI_sub : I ⊆ S := hli0.extend_subset (Set.empty_subset S)
  have hI_li : LinearIndepOn ℝ id I := hli0.linearIndepOn_extend (Set.empty_subset S)
  have hI_span : Submodule.span ℝ I = ⊤ :=
    (hli0.span_extend_eq_span (Set.empty_subset S)).trans (by simp [hspan])
  have hfin : Finite I := hI_li.finite
  let m : ℕ := Nat.card I
  let e : Fin m ≃ I := (Finite.equivFinOfCardEq rfl).symm
  let vFam : Fin m → V := fun k ↦ (e k : V)
  have hv_li : LinearIndependent ℝ vFam := hI_li.comp e e.injective
  have hv_span : Submodule.span ℝ (Set.range vFam) = ⊤ := by
    have hrange : Set.range vFam = I := by
      ext x
      simp only [vFam, Set.mem_range]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    rwa [hrange]
  let b : Module.Basis (Fin m) ℝ V :=
    (Module.Basis.span hv_li).map (LinearEquiv.ofTop _ hv_span)
  refine ⟨m, b, fun k ↦ ?_⟩
  have hbk : b k = vFam k := by simp [b]
  rw [hbk]
  exact hI_sub (e k).2

private lemma zero_mem_intrinsicInterior_of_convex_neg_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : Convex ℝ S) (h0 : (0 : E) ∈ S)
    (hneg : ∀ w ∈ S, ∃ ε : ℝ, 0 < ε ∧ (-ε) • w ∈ S) :
    (0 : E) ∈ intrinsicInterior ℝ S := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ S h0, ?_⟩
  -- Step 1: Extract a finite basis of the direction subspace `V` contained in `S`.
  let V : Submodule ℝ E := (affineSpan ℝ S).direction
  let S_V : Set V := {v : V | (v : E) ∈ S}
  have hS_V_conv : Convex ℝ S_V := hS.linear_preimage V.subtype
  have h0_V : (0 : V) ∈ S_V := h0
  obtain ⟨m, b, hb_mem⟩ := exists_fin_basis_mem_of_span_eq_top (span_direction_inter_eq_top h0)
  -- Step 2: Obtain a symmetric segment `[-r k, r k] • b k ⊆ S_V` along each basis ray.
  have hray : ∀ k : Fin m, ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → t • b k ∈ S_V := by
    intro k
    obtain ⟨ε, hε, hε_mem⟩ := hneg (b k : E) (hb_mem k)
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun t ht ↦ ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · have ht1 : t ≤ 1 := (le_abs_self t).trans (ht.trans (min_le_left 1 ε))
      have hcomb := hS_V_conv h0_V (hb_mem k) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      rwa [smul_zero, zero_add] at hcomb
    · have htε : -t ≤ ε := (neg_le_abs t).trans (ht.trans (min_le_right 1 ε))
      let a : ℝ := -t / ε
      have ha0 : 0 ≤ a := div_nonneg (neg_nonneg.mpr ht0) hε.le
      have ha1 : a ≤ 1 := (div_le_one hε).mpr htε
      have hcomb := hS_V_conv h0_V (show (-ε) • b k ∈ S_V from hε_mem)
        (sub_nonneg.mpr ha1) ha0 (sub_add_cancel 1 a)
      rwa [smul_zero, zero_add, smul_smul,
        show a * -ε = t by dsimp only [a]; field_simp [hε.ne']] at hcomb
  choose r hr_pos hr_mem using hray
  -- Step 3: Absorb an open coordinate box `U_V` around `0` in `V` using convexity.
  let rad : Option (Fin m) → ℝ := fun o ↦ match o with
    | none => 1
    | some k => r k
  have hrad_pos : ∀ o : Option (Fin m), 0 < rad o := fun o ↦ match o with
    | none => zero_lt_one
    | some k => hr_pos k
  let rMin : ℝ := Finset.univ.inf' ⟨none, Finset.mem_univ none⟩ rad
  have hrMin_pos : 0 < rMin :=
    (Finset.lt_inf'_iff ⟨none, Finset.mem_univ none⟩).2 fun o _ ↦ hrad_pos o
  let d : ℝ := (m : ℝ) + 1
  have hd_pos : 0 < d := by positivity
  let δ : ℝ := rMin / d
  have hδ_pos : 0 < δ := div_pos hrMin_pos hd_pos
  let U_V : Set V := ⋂ k : Fin m, (b.coord k).toContinuousLinearMap ⁻¹' Metric.ball 0 δ
  have hU_V_open : IsOpen U_V := isOpen_iInter_of_finite fun k ↦
    Metric.isOpen_ball.preimage (b.coord k).toContinuousLinearMap.continuous
  have h0_U_V : (0 : V) ∈ U_V := by
    simp only [U_V, mem_iInter, mem_preimage, map_zero, mem_ball_zero_iff, norm_zero]
    exact fun _ ↦ hδ_pos
  have hU_V_sub : U_V ⊆ S_V := by
    intro v hv
    simp only [U_V, mem_iInter, mem_preimage, LinearMap.coe_toContinuousLinearMap',
      mem_ball_zero_iff, Real.norm_eq_abs] at hv
    let p : Option (Fin m) → V := fun o ↦ match o with
      | none => 0
      | some k => (d * b.coord k v) • b k
    let w : Option (Fin m) → ℝ := fun _ ↦ d⁻¹
    have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ w o :=
      fun _ _ ↦ inv_nonneg.mpr hd_pos.le
    have hw1 : ∑ o : Option (Fin m), w o = 1 := by
      rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [w, d]
      field_simp [hd_pos.ne']
      ring
    have hp : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), p o ∈ S_V := fun o _ ↦ match o with
      | none => h0_V
      | some k => hr_mem k (d * b.coord k v) <| by
        rw [abs_mul, abs_of_pos hd_pos]
        have h1 : d * |b.coord k v| ≤ d * δ := mul_le_mul_of_nonneg_left (hv k).le hd_pos.le
        have h2 : d * δ = rMin := by dsimp only [δ]; field_simp [hd_pos.ne']
        exact h1.trans (h2 ▸ Finset.inf'_le rad (Finset.mem_univ (some k)))
    have hsum : ∑ o : Option (Fin m), w o • p o = v := by
      rw [Fintype.sum_option]
      simp only [w, p, smul_zero, zero_add, smul_smul]
      simp_rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul, b.coord_apply]
      exact b.sum_repr v
    rw [← hsum]
    exact hS_V_conv.sum_mem hw0 hw1 hp
  -- Step 4: Lift the open neighborhood `U_V` to an ambient neighborhood of `0` in `E`.
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hU_V_open
  have h0_U : (0 : E) ∈ U := by
    have h0' : (⟨0, zero_mem V⟩ : V) ∈ U_V := h0_U_V
    rwa [← hU_pre] at h0'
  filter_upwards [hU_open.mem_nhds h0_U] with y hy hy_span
  have hy_dir : y ∈ V := by
    have hsub := AffineSubspace.vsub_mem_direction hy_span (subset_affineSpan ℝ S h0)
    simpa only [V, vsub_eq_sub, sub_zero] using hsub
  have hy_U_V : (⟨y, hy_dir⟩ : V) ∈ U_V := hU_pre ▸ hy
  exact hU_V_sub hy_U_V

/-- If the intrinsic interiors of two convex sets `S` and `T` in a finite-dimensional real normed
space intersect, then `0` lies in the intrinsic interior of their Minkowski difference `S - T`. -/
theorem intrinsicInterior_sub_nonempty_of_inter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S T : Set E} (hS : Convex ℝ S) (hT : Convex ℝ T)
    (hinter : (intrinsicInterior ℝ S ∩ intrinsicInterior ℝ T).Nonempty) :
    (0 : E) ∈ intrinsicInterior ℝ (S - T) := by
  obtain ⟨z₀, hz₀S, hz₀T⟩ := hinter
  have h0_mem : (0 : E) ∈ S - T :=
    ⟨z₀, intrinsicInterior_subset hz₀S, z₀, intrinsicInterior_subset hz₀T, sub_self z₀⟩
  refine zero_mem_intrinsicInterior_of_convex_neg_smul (hS.sub hT) h0_mem ?_
  rintro w ⟨a, haS, b, hbT, rfl⟩
  have ha_dir : a - z₀ ∈ (affineSpan ℝ S).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ haS (intrinsicInterior_subset hz₀S)
  have hb_dir : b - z₀ ∈ (affineSpan ℝ T).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hbT (intrinsicInterior_subset hz₀T)
  have hevS := (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz₀S ha_dir).filter_mono
    (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
  have hevT := (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz₀T hb_dir).filter_mono
    (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
  obtain ⟨t, ⟨htS, htT⟩, ht_neg⟩ :=
    ((hevS.and hevT).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  have ht_pos : 0 < -t := neg_pos.mpr (mem_Iio.mp ht_neg)
  refine ⟨-t, ht_pos, z₀ + t • (a - z₀), htS, z₀ + t • (b - z₀), htT, ?_⟩
  rw [neg_neg, smul_sub, smul_sub, smul_sub]
  abel_nf

/-- A functional `φ : E → EReal` on a real normed space with convex real epigraph that is finite at
an intrinsic interior point `x` of its effective domain never takes the value `⊥`. -/
theorem ne_bot_of_convex_epigraph_of_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal}
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) {x : E}
    (hx_ri : x ∈ intrinsicInterior ℝ {w : E | φ w ≠ ⊤})
    (hx_bot : φ x ≠ ⊥) (hx_top : φ x ≠ ⊤) (w : E) : φ w ≠ ⊥ := by
  intro hw_bot
  let D : Set E := {u : E | φ u ≠ ⊤}
  have hw_D : w ∈ D := by simp [D, hw_bot]
  have hv_dir : x - w ∈ (affineSpan ℝ D).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx_ri) hw_D
  obtain ⟨t, ht_mem, ht_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_ri hv_dir).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
  let w' : E := x + t • (x - w)
  have hw'_top : φ w' ≠ ⊤ := ht_mem
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, φ w' ≤ (r' : EReal) := by
    induction h : φ w' with
    | bot => exact ⟨0, bot_le⟩
    | top => exact absurd h hw'_top
    | coe s => exact ⟨s, le_rfl⟩
  let a : ℝ := t / (1 + t)
  let b : ℝ := 1 / (1 + t)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [(by positivity : (1 : ℝ) + t ≠ 0)]
    ring
  let M : ℝ := (φ x).toReal - 1
  let r : ℝ := (M - b * r') / a
  have hr : φ w ≤ (r : EReal) := hw_bot ▸ bot_le
  have hcomb := hφ_conv (x := (w, r)) (y := (w', r')) hr hr' ha_pos.le hb_pos.le hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
  have hx_comb : a • w + b • w' = x := by
    have h1t : (1 : ℝ) + t ≠ 0 := by positivity
    have hwx : (1 + t) • x - t • w = w' := by
      dsimp only [w']
      rw [add_smul, one_smul, smul_sub]
      abel
    rw [← hwx, smul_sub, smul_smul, smul_smul]
    have hc1 : a - b * t = 0 := by dsimp only [a, b]; field_simp [h1t]; ring
    have hc2 : b * (1 + t) = 1 := by dsimp only [b]; field_simp [h1t]
    rw [hc2, one_smul]
    calc a • w + (x - (b * t) • w)
        = (a - b * t) • w + x := by rw [sub_smul]; abel
      _ = x := by rw [hc1, zero_smul, zero_add]
  have hr_comb : a * r + b * r' = M := by
    dsimp only [r]
    field_simp [ha_pos.ne']
    ring
  rw [hx_comb, hr_comb] at hcomb
  have hx_lt : ((M : ℝ) : EReal) < φ x := by
    rw [← EReal.coe_toReal hx_top hx_bot, EReal.coe_lt_coe_iff]
    dsimp only [M]
    linarith
  exact not_le_of_gt hx_lt hcomb

end RelativeInteriorGeometry

section SubdifferentialSumRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Superadditivity of convex subdifferentials: for any `f, g : H → EReal` never taking `⊥`,
`∂f(x) + ∂g(x) ⊆ ∂(f + g)(x)`. -/
theorem subdifferential_add_subdifferential_subset {f g : H → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥) (x : H) :
    TauCeti.subdifferential (innerₗ H) f x + TauCeti.subdifferential (innerₗ H) g x ⊆
      TauCeti.subdifferential (innerₗ H) (fun z ↦ f z + g z) x := by
  rintro y ⟨u, hu, v, hv, rfl⟩
  rw [TauCeti.mem_subdifferential_iff] at hu hv ⊢
  refine ⟨EReal.add_ne_bot_iff.mpr ⟨hu.1, hv.1⟩, EReal.add_ne_top hu.2.1 hv.2.1, fun z ↦ ?_⟩
  rcases eq_or_ne (f z) ⊤ with hfz | hfz
  · rw [hfz, EReal.top_add_of_ne_bot (hg_bot z)]; exact le_top
  rcases eq_or_ne (g z) ⊤ with hgz | hgz
  · rw [hgz, EReal.add_top_of_ne_bot (hf_bot z)]; exact le_top
  have hu' := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    ((TauCeti.mem_subdifferential_iff (innerₗ H)).mpr hu) hfz
  have hv' := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    ((TauCeti.mem_subdifferential_iff (innerₗ H)).mpr hv) hgz
  simp only [innerₗ_apply_apply, inner_add_right] at hu' hv' ⊢
  rw [← EReal.coe_toReal hu.2.1 hu.1, ← EReal.coe_toReal hv.2.1 hv.1,
    ← EReal.coe_toReal hfz (hf_bot z), ← EReal.coe_toReal hgz (hg_bot z),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

private lemma convex_epigraph_tilted_reflect {f : H → EReal} (x y : H)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : H × ℝ | f (x - p.1) + ((⟪p.1, y⟫_ℝ : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  intro ⟨u₁, t₁⟩ h₁ ⟨u₂, t₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hle_coe : ∀ (u : H) (t : ℝ),
      f (x - u) + ((⟪u, y⟫_ℝ : ℝ) : EReal) ≤ (t : EReal) ↔
        f (x - u) ≤ ((t - ⟪u, y⟫_ℝ : ℝ) : EReal) := fun u t ↦ by
    rw [EReal.coe_sub,
      EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
  rw [hle_coe] at h₁ h₂ ⊢
  have hc := hf_conv (x := (x - u₁, t₁ - ⟪u₁, y⟫_ℝ)) (y := (x - u₂, t₂ - ⟪u₂, y⟫_ℝ))
    h₁ h₂ ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  have hx_eq : a • (x - u₁) + b • (x - u₂) = x - (a • u₁ + b • u₂) := by
    rw [smul_sub, smul_sub,
      show a • x - a • u₁ + (b • x - b • u₂) = (a + b) • x - (a • u₁ + b • u₂) by module,
      hab, one_smul]
  have hr_eq : a * (t₁ - ⟪u₁, y⟫_ℝ) + b * (t₂ - ⟪u₂, y⟫_ℝ) =
      a * t₁ + b * t₂ - ⟪a • u₁ + b • u₂, y⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  rwa [hx_eq, hr_eq] at hc

private lemma intrinsicInterior_vadd_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (S : Set E) :
    intrinsicInterior ℝ ((fun w : E ↦ x + w) '' S) =
      (fun w : E ↦ x + w) '' intrinsicInterior ℝ S := by
  let fAff : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ x
  have hfAff_apply : ∀ w : E, fAff w = x + w := fun w ↦ add_comm w x
  have haff : ((fun w : E ↦ x + w) '' S) = fAff '' S := by
    ext z; simp [hfAff_apply]
  have hspan_eq : affineSpan ℝ ((fun w : E ↦ x + w) '' S) =
      (affineSpan ℝ S).map fAff.toAffineMap := by
    rw [haff]
    simpa using (AffineSubspace.map_span fAff.toAffineMap S).symm
  ext z
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  constructor
  · rintro ⟨hz_span, hz_ev⟩
    have hzx_span : z - x ∈ affineSpan ℝ S := by
      rw [hspan_eq] at hz_span
      rcases hz_span with ⟨w, hw, rfl⟩
      simpa [hfAff_apply] using hw
    refine ⟨z - x, ?_, add_sub_cancel x z⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨hzx_span, ?_⟩
    have hcont : Continuous (fun w : E ↦ x + w) := continuous_const.add continuous_id
    filter_upwards [(hcont.tendsto' (z - x) z (add_sub_cancel x z)).eventually hz_ev] with w hw hwS
    have hmem_span : x + w ∈ affineSpan ℝ ((fun u : E ↦ x + u) '' S) := by
      rw [hspan_eq]
      exact ⟨w, hwS, hfAff_apply w⟩
    rcases hw hmem_span with ⟨u, hu, huw⟩
    exact (add_left_cancel huw) ▸ hu
  · rintro ⟨w, hw, rfl⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hw
    refine ⟨by rw [hspan_eq]; exact ⟨w, hw.1, hfAff_apply w⟩, ?_⟩
    have hcont : Continuous (fun z : E ↦ z - x) := continuous_id.sub continuous_const
    filter_upwards [(hcont.tendsto' (x + w) w (add_sub_cancel_left x w)).eventually hw.2] with
      z hz hz_span
    have hzx_span : z - x ∈ affineSpan ℝ S := by
      rw [hspan_eq] at hz_span
      rcases hz_span with ⟨u, hu, rfl⟩
      simpa [hfAff_apply] using hu
    exact ⟨z - x, hz hzx_span, add_sub_cancel x z⟩

private lemma toReal_le_of_le_coe {a : EReal} {r : ℝ} (ha : a ≠ ⊥) (hle : a ≤ (r : EReal)) :
    a.toReal ≤ r :=
  (EReal.toReal_le_toReal hle ha (EReal.coe_ne_top r)).trans_eq (EReal.toReal_coe r)

/-- **Rockafellar's relative-interior subdifferential sum rule**: on a finite-dimensional real inner
product space `H`, if `f, g : H → EReal` have convex real epigraphs, never take `⊥`, and the
intrinsic interiors of their effective domains intersect, then for every `x : H`,
`∂(f + g)(x) = ∂f(x) + ∂g(x)`. -/
theorem subdifferential_add_eq_of_inter_intrinsicInterior [FiniteDimensional ℝ H]
    {f g : H → EReal}
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥)
    (hri : (intrinsicInterior ℝ {z : H | f z ≠ ⊤} ∩
      intrinsicInterior ℝ {z : H | g z ≠ ⊤}).Nonempty) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ f z + g z) x =
      TauCeti.subdifferential (innerₗ H) f x + TauCeti.subdifferential (innerₗ H) g x := by
  refine subset_antisymm ?_ (subdifferential_add_subdifferential_subset hf_bot hg_bot x)
  intro y hy
  -- Step 1: Extract finiteness at `x` and form the infimal convolution `φ = f □ gCheck`.
  have hfx_top : f x ≠ ⊤ := by
    intro htop
    have := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy
    rw [htop, EReal.top_add_of_ne_bot (hg_bot x)] at this
    exact this rfl
  have hgx_top : g x ≠ ⊤ := by
    intro htop
    have := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy
    rw [htop, EReal.add_top_of_ne_bot (hf_bot x)] at this
    exact this rfl
  let gCheck : H → EReal := fun d ↦ g (x - d) + ((⟪d, y⟫_ℝ : ℝ) : EReal)
  have hgCheck_bot : ∀ d, gCheck d ≠ ⊥ := fun d ↦
    EReal.add_ne_bot_iff.mpr ⟨hg_bot (x - d), EReal.coe_ne_bot _⟩
  have hgCheck_conv : Convex ℝ {p : H × ℝ | gCheck p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_tilted_reflect x y hg_conv
  let φ : H → EReal := infConv f gCheck
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_infConv hf_bot hgCheck_bot hf_conv hgCheck_conv
  -- Step 2: Evaluate `φ x = f x + g x` and compute `dom φ = x + (dom f - dom g)`.
  have hφ_x : φ x = f x + g x := by
    refine le_antisymm ?_ (le_infConv_iff.2 fun z ↦ ?_)
    · have hle : φ x ≤ f x + gCheck (x - x) := infConv_le_add f gCheck x x
      have hg0 : gCheck (x - x) = g x := by simp [gCheck]
      exact hle.trans_eq (by rw [hg0])
    · rcases eq_or_ne (f z) ⊤ with hfz | hfz
      · rw [hfz, EReal.top_add_of_ne_bot (hgCheck_bot (x - z))]; exact le_top
      rcases eq_or_ne (g z) ⊤ with hgz | hgz
      · have hgz' : gCheck (x - z) = ⊤ := by
          dsimp only [gCheck]
          rw [sub_sub_cancel, hgz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        rw [hgz', EReal.add_top_of_ne_bot (hf_bot z)]; exact le_top
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy
        (EReal.add_ne_top hfz hgz)
      simp only [innerₗ_apply_apply] at hsub
      have hin : ⟪x - z, y⟫_ℝ = -⟪z - x, y⟫_ℝ := by rw [← inner_neg_left, neg_sub]
      dsimp only [gCheck]
      rw [sub_sub_cancel, hin]
      rw [← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hgx_top (hg_bot x),
        ← EReal.coe_toReal hfz (hf_bot z), ← EReal.coe_toReal hgz (hg_bot z)] at hsub ⊢
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.toReal_coe] at hsub ⊢
      linarith
  have hφ_x_bot : φ x ≠ ⊥ := hφ_x ▸ EReal.add_ne_bot_iff.mpr ⟨hf_bot x, hg_bot x⟩
  have hφ_x_top : φ x ≠ ⊤ := hφ_x ▸ EReal.add_ne_top hfx_top hgx_top
  have hφx_real : (φ x).toReal = (f x).toReal + (g x).toReal := by
    rw [hφ_x, ← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hgx_top (hg_bot x)]
    simp only [← EReal.coe_add, EReal.toReal_coe]
  have hdom_φ : {w : H | φ w ≠ ⊤} =
      (fun d : H ↦ x + d) '' ({z : H | f z ≠ ⊤} - {z : H | g z ≠ ⊤}) := by
    ext w
    simp only [mem_ofPred_eq, mem_image, Set.mem_sub]
    constructor
    · intro hw
      have hlt : φ w < ⊤ := lt_top_iff_ne_top.mpr hw
      dsimp only [φ] at hlt
      rw [infConv_apply] at hlt
      obtain ⟨z, hz⟩ := iInf_lt_iff.mp hlt
      have hfz : f z ≠ ⊤ := fun ht ↦ by
        rw [ht, EReal.top_add_of_ne_bot (hgCheck_bot (w - z))] at hz
        exact not_lt_of_ge le_top hz
      have hgz : g (x - (w - z)) ≠ ⊤ := fun ht ↦ by
        have hgc : gCheck (w - z) = ⊤ := by
          dsimp only [gCheck]
          rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        rw [hgc, EReal.add_top_of_ne_bot (hf_bot z)] at hz
        exact not_lt_of_ge le_top hz
      refine ⟨w - x, ⟨z, hfz, x - (w - z), hgz, ?_⟩, add_sub_cancel x w⟩
      abel
    · rintro ⟨d, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      have hle : φ (x + (a - b)) ≤ f a + gCheck ((x + (a - b)) - a) :=
        infConv_le_add f gCheck (x + (a - b)) a
      have hsub_eq : x - ((x + (a - b)) - a) = b := by abel
      dsimp only [gCheck] at hle
      rw [hsub_eq] at hle
      exact ne_top_of_le_ne_top
        (EReal.add_ne_top ha (EReal.add_ne_top hb (EReal.coe_ne_top _))) hle
  -- Step 3: Place `x ∈ ri(dom φ)`, deduce `φ ≠ ⊥` everywhere, and pick `v ∈ ∂φ(x)`.
  have hx_ri_φ : x ∈ intrinsicInterior ℝ {w : H | φ w ≠ ⊤} := by
    rw [hdom_φ, intrinsicInterior_vadd_right]
    refine ⟨0, intrinsicInterior_sub_nonempty_of_inter
      (TauCeti.convex_setOf_ne_top hf_conv) (TauCeti.convex_setOf_ne_top hg_conv) hri,
      add_zero x⟩
  have hφ_bot : ∀ w, φ w ≠ ⊥ :=
    ne_bot_of_convex_epigraph_of_mem_intrinsicInterior hφ_conv hx_ri_φ hφ_x_bot hφ_x_top
  obtain ⟨v, hv⟩ := intrinsicInterior_effDom_subset_effectiveDomain_subdifferential
    hφ_conv hφ_bot hx_ri_φ
  -- Step 4: Show `v ∈ ∂f(x)` via `φ z ≤ f z + gCheck 0 = f z + g x`.
  have hv_f : v ∈ TauCeti.subdifferential (innerₗ H) f x := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf_bot hfx_top).mpr
      fun z hfz ↦ ?_
    have hle_φ : φ z ≤ f z + gCheck (z - z) := infConv_le_add f gCheck z z
    rw [sub_self] at hle_φ
    have hfz_φ : φ z ≠ ⊤ := by
      have hg0 : gCheck 0 ≠ ⊤ := by simpa [gCheck] using hgx_top
      exact ne_top_of_le_ne_top (EReal.add_ne_top hfz hg0) hle_φ
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hv hfz_φ
    have hle_real : (φ z).toReal ≤ (f z).toReal + (g x).toReal := by
      have hg0 : gCheck 0 = g x := by simp [gCheck]
      rw [hg0] at hle_φ
      refine toReal_le_of_le_coe (hφ_bot z) ?_
      rwa [← EReal.coe_toReal hfz (hf_bot z), ← EReal.coe_toReal hgx_top (hg_bot x),
        ← EReal.coe_add] at hle_φ
    simp only [innerₗ_apply_apply] at hsub ⊢
    linarith
  -- Step 5: Show `y - v ∈ ∂g(x)` via `φ (x + (x - u)) ≤ f x + gCheck (x - u)`.
  have hyv_g : y - v ∈ TauCeti.subdifferential (innerₗ H) g x := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg_bot hgx_top).mpr
      fun u hgu ↦ ?_
    let w : H := x + (x - u)
    have hle_φ : φ w ≤ f x + gCheck (w - x) := infConv_le_add f gCheck w x
    have hwx : x - (w - x) = u := by dsimp only [w]; abel
    have hgc : gCheck (w - x) = g u + ((⟪x - u, y⟫_ℝ : ℝ) : EReal) := by
      dsimp only [gCheck]
      rw [hwx, show w - x = x - u by dsimp only [w]; abel]
    have hfw_φ : φ w ≠ ⊤ := by
      rw [hgc] at hle_φ
      exact ne_top_of_le_ne_top
        (EReal.add_ne_top hfx_top (EReal.add_ne_top hgu (EReal.coe_ne_top _))) hle_φ
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hv hfw_φ
    have hle_real : (φ w).toReal ≤ (f x).toReal + (g u).toReal + ⟪x - u, y⟫_ℝ := by
      rw [hgc] at hle_φ
      refine toReal_le_of_le_coe (hφ_bot w) ?_
      rwa [← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hgu (hg_bot u),
        ← EReal.coe_add, ← EReal.coe_add, ← add_assoc] at hle_φ
    simp only [innerₗ_apply_apply] at hsub ⊢
    have hwx' : w - x = -(u - x) := by dsimp only [w]; abel
    have hxu' : x - u = -(u - x) := by abel
    rw [hwx', inner_neg_left] at hsub
    rw [hxu', inner_neg_left] at hle_real
    rw [inner_sub_right]
    linarith
  exact ⟨v, hv_f, y - v, hyv_g, add_sub_cancel v y⟩

/-- Pointwise membership equivalence for Rockafellar's relative-interior subdifferential sum rule.
-/
theorem mem_subdifferential_add_iff_of_inter_intrinsicInterior [FiniteDimensional ℝ H]
    {f g : H → EReal}
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥)
    (hri : (intrinsicInterior ℝ {z : H | f z ≠ ⊤} ∩
      intrinsicInterior ℝ {z : H | g z ≠ ⊤}).Nonempty) {x y : H} :
    y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ f z + g z) x ↔
      ∃ u ∈ TauCeti.subdifferential (innerₗ H) f x,
        ∃ v ∈ TauCeti.subdifferential (innerₗ H) g x, u + v = y := by
  rw [subdifferential_add_eq_of_inter_intrinsicInterior hf_conv hg_conv hf_bot hg_bot hri x,
    Set.mem_add]

/-- Specialization of Rockafellar's relative-interior subdifferential sum rule to `f + δ_C` for a
convex subset `C` whose intrinsic interior meets `ri(dom f)`. -/
theorem subdifferential_add_charIndicator_eq_of_inter_intrinsicInterior [FiniteDimensional ℝ H]
    {f : H → EReal} (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ z, f z ≠ ⊥) {C : Set H} (hC : Convex ℝ C)
    (hri : (intrinsicInterior ℝ {z : H | f z ≠ ⊤} ∩ intrinsicInterior ℝ C).Nonempty) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ f z + charIndicator C z) x =
      TauCeti.subdifferential (innerₗ H) f x +
        TauCeti.subdifferential (innerₗ H) (charIndicator C) x := by
  refine subdifferential_add_eq_of_inter_intrinsicInterior hf_conv
    (convex_epigraph_charIndicator_iff.mpr hC) hf_bot (charIndicator_ne_bot C) ?_ x
  simpa only [setOf_charIndicator_ne_top] using hri

/-- First-order constrained optimality equivalence on a finite-dimensional real inner product space:
when `ri(dom f) ∩ ri(C)` is nonempty, `x ∈ C` minimizes `f` on `C` if and only if
`0 ∈ ∂f(x) + ∂δ_C(x)`. -/
theorem isMinOn_iff_zero_mem_subdifferential_add_subdifferential_charIndicator
    [FiniteDimensional ℝ H] {f : H → EReal}
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ z, f z ≠ ⊥) {C : Set H} (hC : Convex ℝ C)
    (hri : (intrinsicInterior ℝ {z : H | f z ≠ ⊤} ∩ intrinsicInterior ℝ C).Nonempty)
    {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔
      ∃ u ∈ TauCeti.subdifferential (innerₗ H) f x,
        -u ∈ TauCeti.subdifferential (innerₗ H) (charIndicator C) x := by
  by_cases hx_top : f x = ⊤
  · obtain ⟨z₀, hz₀_f, hz₀_C⟩ := hri
    have hz₀_f' : f z₀ ≠ ⊤ := intrinsicInterior_subset hz₀_f
    have hz₀_C' : z₀ ∈ C := intrinsicInterior_subset hz₀_C
    constructor
    · intro hmin
      have hle : f x ≤ f z₀ := hmin hz₀_C'
      rw [hx_top, top_le_iff] at hle
      exact absurd hle hz₀_f'
    · rintro ⟨u, hu, -⟩
      exact absurd hx_top (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)
  · rw [isMinOn_iff_zero_mem_subdifferential_add_charIndicator (innerₗ H) hx
      (fun z _ ↦ hf_bot z) (hf_bot x) hx_top,
      subdifferential_add_charIndicator_eq_of_inter_intrinsicInterior hf_conv hf_bot hC hri x,
      Set.mem_add]
    refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u, hu, ?_⟩,
      fun ⟨u, hu, hnu⟩ ↦ ⟨u, hu, -u, hnu, add_neg_cancel u⟩⟩
    have hveq : v = -u := eq_neg_of_add_eq_zero_right huv
    rwa [← hveq]

end SubdifferentialSumRule

section Witnesses

/-- Nontrivial positive witness for Rockafellar's relative-interior subdifferential sum rule on any
nontrivial finite-dimensional real inner product space `H`, witnessing both equality of
subdifferentials and a nonzero element in `∂(f + g)(x)`. -/
theorem exists_nontrivial_subdifferential_add_eq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H] :
    ∃ (f g : H → EReal) (x y : H),
      Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
      (∀ z, f z ≠ ⊥) ∧ (∀ z, g z ≠ ⊥) ∧
      (intrinsicInterior ℝ {z : H | f z ≠ ⊤} ∩
        intrinsicInterior ℝ {z : H | g z ≠ ⊤}).Nonempty ∧
      TauCeti.subdifferential (innerₗ H) (fun z ↦ f z + g z) x =
        TauCeti.subdifferential (innerₗ H) f x + TauCeti.subdifferential (innerₗ H) g x ∧
      y ≠ 0 ∧ y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ f z + g z) x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : H → EReal := halfNormSq
  have hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    inGamma0_halfNormSq.convex_epigraph
  have hf_bot : ∀ z, f z ≠ ⊥ := inGamma0_halfNormSq.ne_bot
  have hf_top : ∀ z, f z ≠ ⊤ := fun z ↦ by
    dsimp only [f]
    rw [halfNormSq_apply]
    exact EReal.coe_ne_top _
  have hdom : {z : H | f z ≠ ⊤} = Set.univ := eq_univ_of_forall hf_top
  have hri :
      (intrinsicInterior ℝ {z : H | f z ≠ ⊤} ∩
        intrinsicInterior ℝ {z : H | f z ≠ ⊤}).Nonempty := by
    rw [hdom, TauCeti.intrinsicInterior_univ, Set.inter_self]
    exact ⟨v, Set.mem_univ v⟩
  refine ⟨f, f, v, (2 : ℝ) • v, hf_conv, hf_conv, hf_bot, hf_bot, hri,
    subdifferential_add_eq_of_inter_intrinsicInterior hf_conv hf_conv hf_bot hf_bot hri v,
    smul_ne_zero two_ne_zero hv, ?_⟩
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.add_ne_bot_iff.mpr ⟨hf_bot v, hf_bot v⟩,
    EReal.add_ne_top (hf_top v) (hf_top v), fun z ↦ ?_⟩
  simp only [f, halfNormSq_apply, innerₗ_apply_apply, real_inner_smul_right]
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hdiff :
      2⁻¹ * ‖z‖ ^ 2 + 2⁻¹ * ‖z‖ ^ 2 -
        (2⁻¹ * ‖v‖ ^ 2 + 2⁻¹ * ‖v‖ ^ 2 + 2 * ⟪z - v, v⟫_ℝ) = ‖z - v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  linarith [sq_nonneg ‖z - v‖]

/-- Nontrivial sharpness counterexample (Rockafellar): on any nontrivial real inner product space
`H`, there exist proper convex functionals `f, g : H → EReal` with nonempty domain intersection
`dom f ∩ dom g = {0}` whose relative interiors are disjoint and for which
`∂f(0) + ∂g(0) = ∅ ≠ univ = ∂(f + g)(0)`. -/
theorem exists_nontrivial_subdifferential_add_ne_of_disjoint_intrinsicInterior (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f g : H → EReal),
      Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
      (∀ z, f z ≠ ⊥) ∧ (∀ z, g z ≠ ⊥) ∧
      ({z : H | f z ≠ ⊤} ∩ {z : H | g z ≠ ⊤}).Nonempty ∧
      Disjoint (intrinsicInterior ℝ {z : H | f z ≠ ⊤})
        (intrinsicInterior ℝ {z : H | g z ≠ ⊤}) ∧
      TauCeti.subdifferential (innerₗ H) (fun z ↦ f z + g z) 0 ≠
        TauCeti.subdifferential (innerₗ H) f 0 + TauCeti.subdifferential (innerₗ H) g 0 := by
  classical
  -- Step 1: Construct `f(z) = -√⟨z, u⟩` on the half-space `⟨z, u⟩ ≥ 0` and `g = δ_{0}`.
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let u : H := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  let f : H → EReal := fun z ↦ if 0 ≤ ⟪z, u⟫_ℝ then ((-Real.sqrt ⟪z, u⟫_ℝ : ℝ) : EReal) else ⊤
  let g : H → EReal := charIndicator ({0} : Set H)
  have hf_bot : ∀ z, f z ≠ ⊥ := fun z ↦ by
    dsimp only [f]; split_ifs <;> simp
  have hg_bot : ∀ z, g z ≠ ⊥ := charIndicator_ne_bot _
  have hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    intro ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, f] at h₁ h₂ ⊢
    split_ifs at h₁ with hz₁
    swap
    · exact absurd h₁ (not_le_of_gt (EReal.coe_lt_top _))
    split_ifs at h₂ with hz₂
    swap
    · exact absurd h₂ (not_le_of_gt (EReal.coe_lt_top _))
    rw [EReal.coe_le_coe_iff] at h₁ h₂
    have hin : ⟪a • z₁ + b • z₂, u⟫_ℝ = a * ⟪z₁, u⟫_ℝ + b * ⟪z₂, u⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hnn : 0 ≤ ⟪a • z₁ + b • z₂, u⟫_ℝ :=
      hin ▸ add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)
    rw [ite_eq_left hnn, EReal.coe_le_coe_iff, hin]
    have hconc : a * Real.sqrt ⟪z₁, u⟫_ℝ + b * Real.sqrt ⟪z₂, u⟫_ℝ ≤
        Real.sqrt (a * ⟪z₁, u⟫_ℝ + b * ⟪z₂, u⟫_ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hs₁ : Real.sqrt ⟪z₁, u⟫_ℝ ^ 2 = ⟪z₁, u⟫_ℝ := Real.sq_sqrt hz₁
      have hs₂ : Real.sqrt ⟪z₂, u⟫_ℝ ^ 2 = ⟪z₂, u⟫_ℝ := Real.sq_sqrt hz₂
      have h2ab : 2 * Real.sqrt ⟪z₁, u⟫_ℝ * Real.sqrt ⟪z₂, u⟫_ℝ ≤ ⟪z₁, u⟫_ℝ + ⟪z₂, u⟫_ℝ := by
        nlinarith [sq_nonneg (Real.sqrt ⟪z₁, u⟫_ℝ - Real.sqrt ⟪z₂, u⟫_ℝ)]
      calc (a * Real.sqrt ⟪z₁, u⟫_ℝ + b * Real.sqrt ⟪z₂, u⟫_ℝ) ^ 2
          = a ^ 2 * Real.sqrt ⟪z₁, u⟫_ℝ ^ 2 +
              a * b * (2 * Real.sqrt ⟪z₁, u⟫_ℝ * Real.sqrt ⟪z₂, u⟫_ℝ) +
              b ^ 2 * Real.sqrt ⟪z₂, u⟫_ℝ ^ 2 := by ring
        _ ≤ a ^ 2 * ⟪z₁, u⟫_ℝ + a * b * (⟪z₁, u⟫_ℝ + ⟪z₂, u⟫_ℝ) +
              b ^ 2 * ⟪z₂, u⟫_ℝ := by
            rw [hs₁, hs₂]
            gcongr
        _ = (a + b) * (a * ⟪z₁, u⟫_ℝ + b * ⟪z₂, u⟫_ℝ) := by ring
        _ = a * ⟪z₁, u⟫_ℝ + b * ⟪z₂, u⟫_ℝ := by rw [hab, one_mul]
    nlinarith
  have hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_charIndicator_iff.mpr (convex_singleton 0)
  -- Step 2: Domains meet at `0`, while their intrinsic interiors are disjoint.
  have hdom_inter : ({z : H | f z ≠ ⊤} ∩ {z : H | g z ≠ ⊤}).Nonempty :=
    ⟨0, by simp [f], by simp [g]⟩
  have hdisj : Disjoint (intrinsicInterior ℝ {z : H | f z ≠ ⊤})
      (intrinsicInterior ℝ {z : H | g z ≠ ⊤}) := by
    rw [Set.disjoint_left]
    intro z hzf hzg
    have hzg' : z ∈ ({0} : Set H) := by
      simpa only [g, setOf_charIndicator_ne_top] using intrinsicInterior_subset hzg
    rw [Set.mem_singleton_iff] at hzg'
    subst hzg'
    have hdom_f : {w : H | f w ≠ ⊤} = {w : H | 0 ≤ ⟪w, u⟫_ℝ} := by
      ext w
      by_cases hw : 0 ≤ ⟪w, u⟫_ℝ <;> simp [f, hw]
    rw [hdom_f] at hzf
    have hu_dir : u ∈ (affineSpan ℝ {w : H | 0 ≤ ⟪w, u⟫_ℝ}).direction := by
      rw [direction_affineSpan]
      have hu_mem : u ∈ {w : H | 0 ≤ ⟪w, u⟫_ℝ} := by
        rw [mem_ofPred_eq, real_inner_self_eq_norm_sq, hu_norm]
        norm_num
      have h0_mem : (0 : H) ∈ {w : H | 0 ≤ ⟪w, u⟫_ℝ} := by simp
      simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ hu_mem h0_mem
    obtain ⟨t, ht_mem, ht_neg⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hzf hu_dir).filter_mono
        (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))).and
        (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    replace ht_neg : t < 0 := mem_Iio.mp ht_neg
    simp only [zero_add, mem_ofPred_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hu_norm, one_pow, mul_one] at ht_mem
    linarith
  -- Step 3: Show `∂f(0) = ∅` by testing `z = (|⟨u, y⟩| + 1)⁻² • u`.
  have hsub_f_empty : TauCeti.subdifferential (innerₗ H) f 0 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hy' := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf_bot
      (by simp [f])).1 hy
    have hf0_toReal : (f 0).toReal = 0 := by simp [f]
    rw [hf0_toReal] at hy'
    set R : ℝ := |⟪u, y⟫_ℝ| + 1
    have hR_pos : 0 < R := by positivity
    let z : H := (R⁻¹ ^ 2) • u
    have hz_in : ⟪z, u⟫_ℝ = R⁻¹ ^ 2 := by
      dsimp only [z]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hz_nonneg : 0 ≤ ⟪z, u⟫_ℝ := hz_in ▸ sq_nonneg R⁻¹
    have hz_top : f z ≠ ⊤ := by dsimp only [f]; rw [ite_eq_left hz_nonneg]; simp
    have hle := hy' z hz_top
    have hfz_toReal : (f z).toReal = -R⁻¹ := by
      dsimp only [f]
      rw [ite_eq_left hz_nonneg, EReal.toReal_coe, hz_in, Real.sqrt_sq (inv_nonneg.mpr hR_pos.le)]
    rw [hfz_toReal, innerₗ_apply_apply, sub_zero, real_inner_smul_left] at hle
    have h1 : R⁻¹ ≤ -((R⁻¹ ^ 2) * ⟪u, y⟫_ℝ) := by linarith
    have h2 : -((R⁻¹ ^ 2) * ⟪u, y⟫_ℝ) ≤ (R⁻¹ ^ 2) * |⟪u, y⟫_ℝ| := by
      rw [neg_mul_eq_mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)
    have h3 : R⁻¹ ≤ (R⁻¹ ^ 2) * |⟪u, y⟫_ℝ| := h1.trans h2
    have h4 : R ≤ |⟪u, y⟫_ℝ| := by
      calc R = R ^ 2 * R⁻¹ := by field_simp [hR_pos.ne']
        _ ≤ R ^ 2 * ((R⁻¹ ^ 2) * |⟪u, y⟫_ℝ|) := mul_le_mul_of_nonneg_left h3 (sq_nonneg R)
        _ = |⟪u, y⟫_ℝ| := by field_simp [hR_pos.ne']
    dsimp only [R] at h4
    linarith
  -- Step 4: Since `0 ∈ ∂(f + g)(0)` whereas `∂f(0) + ∂g(0) = ∅`, equality fails.
  have h0_mem_sum : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ f z + g z) 0 := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨by simp [f, g], by simp [f, g], fun z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz; simp [f, g]
    · have hgz : g z = ⊤ := charIndicator_of_notMem (by simpa using hz)
      rw [hgz, EReal.add_top_of_ne_bot (hf_bot z)]
      exact le_top
  refine ⟨f, g, hf_conv, hg_conv, hf_bot, hg_bot, hdom_inter, hdisj, fun heq ↦ ?_⟩
  have h0' := heq ▸ h0_mem_sum
  rw [hsub_f_empty, Set.empty_add] at h0'
  exact Set.notMem_empty 0 h0'

end Witnesses

end VariationalAnalysis
