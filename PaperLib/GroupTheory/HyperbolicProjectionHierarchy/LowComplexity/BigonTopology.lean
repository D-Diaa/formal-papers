module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.TorusCover
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Segment
public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Topology.Homotopy.Isotopy.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Topology.JordanCurve.Path

/-!
# Planar Bigon Topology, Local Strict Crossings, and Sub-Cap Extraction

This helper module collects the elementary planar-topology primitives shared across the three
bigon-reduction stages on the universal cover `ℂ` of the torus:

1. **Local strict crossings** (`HasLocalStrictCrossing`, `hasLocalStrictCrossing_of_hasDerivAt`,
   `finite_crossings_Icc`): derivative-free crossing condition preserved by bigon elimination and
   implying finiteness of crossings on every compact interval.
2. **Half-plane and strip containment of `TauCeti.filledHull`** (`filledHull_subset_ge_im`,
   `filledHull_subset_le_im`, `filledHull_subset_ge_re`, `filledHull_subset_le_re`, and strict
   compact/interior versions) together with lattice-disjoint open thickenings
   (`exists_open_disjoint_translates`).
3. **Sub-cap extraction** (`exists_subcap_of_mem_filledHull_upper`,
   `exists_subcap_of_mem_filledHull_right`, `exists_subcap_of_mem_filledHull_left`): any arc
   disjoint from the curved side of a Jordan bigon that enters its filled hull must cross the
   straight base twice and carve out a strictly narrower sub-cap.
4. **Closure of `IsZ2EquivIsotopy`** under `refl` and `trans`.

## Main declarations

- `LowComplexityTorus.HasLocalStrictCrossing`
- `LowComplexityTorus.hasLocalStrictCrossing_of_hasDerivAt`
- `LowComplexityTorus.finite_crossings_Icc`
- `LowComplexityTorus.exists_open_disjoint_translates`
- `LowComplexityTorus.exists_subcap_of_mem_filledHull_upper`
- `LowComplexityTorus.exists_subcap_of_mem_filledHull_right`
- `LowComplexityTorus.exists_subcap_of_mem_filledHull_left`
-/

public section

noncomputable section

open Set Metric Topology Filter Function Complex
open scoped unitInterval

namespace LowComplexityTorus

open PaperLib.LowComplexityTorus

/-! ### 1. `ℤ²`-Equivariant Isotopy Composition -/

/-- The constant identity isotopy on `ℂ` is `ℤ²`-equivariant. -/
theorem isZ2EquivIsotopy_refl : IsZ2EquivIsotopy (TauCeti.AmbientIsotopy.refl ℂ) := by
  intro t m n z
  simp only [TauCeti.AmbientIsotopy.refl_apply]

/-- Composition of `ℤ²`-equivariant ambient isotopies is `ℤ²`-equivariant. -/
theorem isZ2EquivIsotopy_trans {Φ Ψ : TauCeti.AmbientIsotopy ℂ}
    (hΦ : IsZ2EquivIsotopy Φ) (hΨ : IsZ2EquivIsotopy Ψ) :
    IsZ2EquivIsotopy (Φ.trans Ψ) := by
  intro t m n z
  simp only [TauCeti.AmbientIsotopy.trans_apply]
  rw [hΦ t m n z, hΨ t m n (Φ.toContinuousMap (t, z))]

/-! ### 2. Local Strict Crossings and Finiteness on Compact Intervals -/

/-- A function `f : ℝ → ℝ` has a local strict crossing across level `c` at `t₀` if `f t₀ = c` and
on some punctured symmetric neighborhood `(t₀ - δ, t₀ + δ) \ {t₀}` it lies strictly on opposite
sides of `c` before and after `t₀`. -/
@[expose] def HasLocalStrictCrossing (f : ℝ → ℝ) (t₀ c : ℝ) : Prop :=
  f t₀ = c ∧ ∃ δ > 0,
    ((∀ t ∈ Ico (t₀ - δ) t₀, f t < c) ∧ (∀ t ∈ Ioc t₀ (t₀ + δ), c < f t)) ∨
    ((∀ t ∈ Ico (t₀ - δ) t₀, c < f t) ∧ (∀ t ∈ Ioc t₀ (t₀ + δ), f t < c))

/-- Any non-critical point (`deriv ≠ 0`) is a local strict crossing. -/
theorem hasLocalStrictCrossing_of_hasDerivAt {f : ℝ → ℝ} {t₀ c d : ℝ}
    (hf : f t₀ = c) (hd : HasDerivAt f d t₀) (hne : d ≠ 0) :
    HasLocalStrictCrossing f t₀ c := by
  refine ⟨hf, ?_⟩
  have htend := hasDerivAt_iff_tendsto_slope.mp hd
  have hmem := Metric.tendsto_nhds.mp htend |d| (abs_pos.mpr hne)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨δ, hδ_pos, hδ⟩ := hmem
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have hsign : ∀ t : ℝ, t ≠ t₀ → |t - t₀| < δ →
      0 < d * ((f t - c) / (t - t₀)) := by
    intro t ht_ne hdist
    have ht_mem : t ∈ ball t₀ δ ∩ {t₀}ᶜ :=
      ⟨by rw [mem_ball, Real.dist_eq]; exact hdist, ht_ne⟩
    have hslope : dist (slope f t₀ t) d < |d| := hδ ht_mem
    rw [Real.dist_eq, slope_def_field, hf] at hslope
    have habs := abs_lt.mp hslope
    rcases lt_or_gt_of_ne hne with hd_neg | hd_pos
    · rw [abs_of_neg hd_neg] at habs
      have hq_neg : (f t - c) / (t - t₀) < 0 := by linarith
      exact mul_pos_of_neg_of_neg hd_neg hq_neg
    · rw [abs_of_pos hd_pos] at habs
      have hq_pos : 0 < (f t - c) / (t - t₀) := by linarith
      exact mul_pos hd_pos hq_pos
  rcases lt_or_gt_of_ne hne with hd_neg | hd_pos
  · right
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hdist : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hprod := hsign t ht.2.ne hdist
      have hq_neg : (f t - c) / (t - t₀) < 0 := by nlinarith
      have hden : t - t₀ < 0 := by linarith [ht.2]
      have hnum : 0 < f t - c := by
        have := (div_lt_iff_of_neg hden).mp hq_neg
        linarith
      linarith
    · have hdist : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hprod := hsign t ht.1.ne' hdist
      have hq_neg : (f t - c) / (t - t₀) < 0 := by nlinarith
      have hden : 0 < t - t₀ := by linarith [ht.1]
      have hnum : f t - c < 0 := by
        have := (div_lt_iff₀ hden).mp hq_neg
        linarith
      linarith
  · left
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hdist : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hprod := hsign t ht.2.ne hdist
      have hq_pos : 0 < (f t - c) / (t - t₀) := by nlinarith
      have hden : t - t₀ < 0 := by linarith [ht.2]
      have hnum : f t - c < 0 := by
        have := (lt_div_iff_of_neg hden).mp hq_pos
        linarith
      linarith
    · have hdist : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hprod := hsign t ht.1.ne' hdist
      have hq_pos : 0 < (f t - c) / (t - t₀) := by nlinarith
      have hden : 0 < t - t₀ := by linarith [ht.1]
      have hnum : 0 < f t - c := by
        have := (lt_div_iff₀ hden).mp hq_pos
        linarith
      linarith

/-- Local equality preserves `HasLocalStrictCrossing`. -/
theorem hasLocalStrictCrossing_of_eqOn {f g : ℝ → ℝ} {t₀ c r : ℝ} (hr : 0 < r)
    (heq : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), g t = f t)
    (hf : HasLocalStrictCrossing f t₀ c) :
    HasLocalStrictCrossing g t₀ c := by
  obtain ⟨hf0, δ, hδ, hcases⟩ := hf
  have hgt0 : g t₀ = c := by rw [heq t₀ ⟨by linarith, by linarith⟩, hf0]
  refine ⟨hgt0, min δ (r / 2), lt_min hδ (half_pos hr), ?_⟩
  have hmin1 : min δ (r / 2) ≤ δ := min_le_left _ _
  have hmin2 : min δ (r / 2) ≤ r / 2 := min_le_right _ _
  rcases hcases with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
  · left
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [heq t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact hl t ⟨by linarith [ht.1], ht.2⟩
    · rw [heq t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact hr' t ⟨ht.1, by linarith [ht.2]⟩
  · right
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [heq t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact hl t ⟨by linarith [ht.1], ht.2⟩
    · rw [heq t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact hr' t ⟨ht.1, by linarith [ht.2]⟩

/-- The shifted integer lattice `c + ℤ` is closed in `ℝ`. -/
theorem isClosed_add_int (c : ℝ) : IsClosed {x : ℝ | ∃ k : ℤ, x = c + (k : ℝ)} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists] at hx
  let n : ℤ := ⌊x - c⌋
  have hlt1 : (n : ℝ) < x - c :=
    lt_of_le_of_ne (Int.floor_le (x - c)) fun h => hx n (by linarith)
  have hlt2 : x - c < (n : ℝ) + 1 := Int.lt_floor_add_one (x - c)
  let r : ℝ := min (x - c - (n : ℝ)) ((n : ℝ) + 1 - (x - c))
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [mem_ball, Real.dist_eq] at hy
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists]
  intro k hk
  have hr1 : r ≤ x - c - (n : ℝ) := min_le_left _ _
  have hr2 : r ≤ (n : ℝ) + 1 - (x - c) := min_le_right _ _
  have habs := abs_lt.mp hy
  have hk_gt : (n : ℝ) < (k : ℝ) := by linarith
  have hk_lt : (k : ℝ) < (n : ℝ) + 1 := by linarith
  have hk_gt' : n < k := Int.cast_lt.mp hk_gt
  have hk_lt' : k < n + 1 := Int.cast_lt.mp (by exact_mod_cast hk_lt)
  omega

/-- The punctured integer lattice `ℤ \ {0}` is closed in `ℝ`. -/
theorem isClosed_int_ne_zero : IsClosed {x : ℝ | ∃ k : ℤ, k ≠ 0 ∧ x = (k : ℝ)} := by
  have heq : {x : ℝ | ∃ k : ℤ, k ≠ 0 ∧ x = (k : ℝ)} =
      {x : ℝ | ∃ k : ℤ, x = 0 + (k : ℝ)} ∩ {x : ℝ | (1 / 2 : ℝ) ≤ |x|} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, zero_add]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k, rfl⟩, ?_⟩
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      have h1r : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
      linarith
    · rintro ⟨⟨k, rfl⟩, hge⟩
      refine ⟨k, fun h0 => ?_, rfl⟩
      rw [h0] at hge
      norm_num at hge
  rw [heq]
  exact (isClosed_add_int 0).inter (isClosed_le continuous_const continuous_abs)

/-- A continuous function whose intersections with `c + ℤ` on `[a, b]` are all local strict
crossings hits `c + ℤ` only finitely many times on `[a, b]`. -/
theorem finite_crossings_Icc {f : ℝ → ℝ} (hf : Continuous f) (c a b : ℝ)
    (htrans : ∀ t ∈ Icc a b, ∀ k : ℤ, f t = c + (k : ℝ) →
      HasLocalStrictCrossing f t (c + (k : ℝ))) :
    Set.Finite {t ∈ Icc a b | ∃ k : ℤ, f t = c + (k : ℝ)} := by
  set S : Set ℝ := {t ∈ Icc a b | ∃ k : ℤ, f t = c + (k : ℝ)}
  by_contra hinf
  have hinf' : S.Infinite := hinf
  obtain ⟨t₀, ht₀_mem, ht₀_acc⟩ :=
    hinf'.exists_accPt_of_subset_isCompact isCompact_Icc (fun t ht => ht.1)
  have hS_cl : IsClosed S :=
    isClosed_Icc.inter ((isClosed_add_int c).preimage hf)
  have ht₀_S : t₀ ∈ S := by
    rw [← hS_cl.closure_eq]
    exact ht₀_acc.clusterPt.mem_closure
  obtain ⟨k₀, hk₀⟩ := ht₀_S.2
  obtain ⟨-, δ₁, hδ₁, hcases⟩ := htrans t₀ ht₀_mem k₀ hk₀
  obtain ⟨δ₂, hδ₂, hcont⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (x := t₀)) (1 / 2) (by norm_num)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀, t ∈ S := accPt_iff_frequently_nhdsNE.mp ht₀_acc
  have hev : ∀ᶠ t in 𝓝[≠] t₀, t ∈ ball t₀ δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ)
  have hne_ev : ∀ᶠ t in 𝓝[≠] t₀, t ≠ t₀ := self_mem_nhdsWithin
  obtain ⟨t, htS, ht_ball, ht_ne⟩ := (hfreq.and_eventually (hev.and hne_ev)).exists
  rw [mem_ball, Real.dist_eq] at ht_ball
  obtain ⟨k, hk⟩ := htS.2
  have hclose : |f t - f t₀| < 1 / 2 := by
    have := hcont (lt_of_lt_of_le ht_ball (min_le_right _ _))
    simpa [Real.dist_eq] using this
  have hk_eq : k = k₀ := by
    by_contra hkne
    have h1 : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs (sub_ne_zero.mpr hkne)
    have h1r : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by exact_mod_cast h1
    have hdiff : f t - f t₀ = (k : ℝ) - (k₀ : ℝ) := by rw [hk, hk₀]; ring
    rw [hdiff] at hclose
    linarith
  have hft_eq : f t = c + (k₀ : ℝ) := hk_eq ▸ hk
  have habs := abs_lt.mp (lt_of_lt_of_le ht_ball (min_le_left _ _))
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · have hmem : t ∈ Ico (t₀ - δ₁) t₀ := ⟨by linarith, hlt⟩
    rcases hcases with ⟨hl, -⟩ | ⟨hl, -⟩
    · exact (hl t hmem).ne hft_eq
    · exact (hl t hmem).ne' hft_eq
  · have hmem : t ∈ Ioc t₀ (t₀ + δ₁) := ⟨hgt, by linarith⟩
    rcases hcases with ⟨-, hr⟩ | ⟨-, hr⟩
    · exact (hr t hmem).ne' hft_eq
    · exact (hr t hmem).ne hft_eq

/-! ### 3. Half-Plane and Strip Containment of `TauCeti.filledHull` -/

/-- If a planar set `B` lies in the closed half-plane `{z | c ≤ φ z}` for a nonzero `ℝ`-linear
functional `φ : ℂ →L[ℝ] ℝ`, then so does its filled hull `TauCeti.filledHull B`. -/
theorem filledHull_subset_halfplane (φ : ℂ →L[ℝ] ℝ) {v : ℂ} (hv : φ v < 0)
    {B : Set ℂ} {c : ℝ} (hB : ∀ z ∈ B, c ≤ φ z) :
    ∀ z ∈ TauCeti.filledHull B, c ≤ φ z := by
  intro z hz
  by_contra hlt
  push Not at hlt
  have hv_ne : v ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let R : Set ℂ := (fun t : ℝ => z + t • v) '' Ici (0 : ℝ)
  have hR_conn : IsPreconnected R :=
    isPreconnected_Ici.image _
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hzR : z ∈ R := ⟨0, mem_Ici.mpr le_rfl, by simp⟩
  have hR_compl : R ⊆ Bᶜ := by
    rintro w ⟨t, ht, rfl⟩ hwB
    have h1 : c ≤ φ (z + t • v) := hB _ hwB
    have h2 : φ (z + t • v) = φ z + t * φ v := by rw [map_add, map_smul, smul_eq_mul]
    have h3 : t * φ v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hv.le
    linarith
  have hR_sub : R ⊆ connectedComponentIn Bᶜ z :=
    hR_conn.subset_connectedComponentIn hzR hR_compl
  have hbdd : Bornology.IsBounded (connectedComponentIn Bᶜ z) :=
    TauCeti.mem_filledHull_iff.mp hz
  have hR_bdd : Bornology.IsBounded R := hbdd.subset hR_sub
  obtain ⟨M, hM⟩ := hR_bdd.subset_ball 0
  let t : ℝ := (max M 0 + ‖z‖ + 1) / ‖v‖
  have ht0 : 0 ≤ t := by positivity
  have hmem : z + t • v ∈ ball (0 : ℂ) M := hM ⟨t, ht0, rfl⟩
  rw [mem_ball_zero_iff] at hmem
  have hlow : ‖t • v‖ - ‖z‖ ≤ ‖z + t • v‖ := by
    have htri := norm_sub_le (z + t • v) z
    simpa [add_sub_cancel_left] using htri
  have htv : ‖t • v‖ = max M 0 + ‖z‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    dsimp only [t]
    exact div_mul_cancel₀ _ hv_norm.ne'
  have hMle : M ≤ max M 0 := le_max_left _ _
  linarith

/-- Lower imaginary half-plane containment of `TauCeti.filledHull`. -/
theorem filledHull_subset_ge_im {B : Set ℂ} {y : ℝ} (hB : ∀ z ∈ B, y ≤ z.im) :
    ∀ z ∈ TauCeti.filledHull B, y ≤ z.im :=
  filledHull_subset_halfplane Complex.imCLM (v := -Complex.I) (by simp) hB

/-- Upper imaginary half-plane containment of `TauCeti.filledHull`. -/
theorem filledHull_subset_le_im {B : Set ℂ} {y : ℝ} (hB : ∀ z ∈ B, z.im ≤ y) :
    ∀ z ∈ TauCeti.filledHull B, z.im ≤ y := by
  intro z hz
  have := filledHull_subset_halfplane (-Complex.imCLM) (v := Complex.I) (by simp)
    (c := -y) (fun w hw => by simpa using neg_le_neg (hB w hw)) z hz
  simpa using this

/-- Right real half-plane containment of `TauCeti.filledHull`. -/
theorem filledHull_subset_ge_re {B : Set ℂ} {x : ℝ} (hB : ∀ z ∈ B, x ≤ z.re) :
    ∀ z ∈ TauCeti.filledHull B, x ≤ z.re :=
  filledHull_subset_halfplane Complex.reCLM (v := -1) (by simp) hB

/-- Left real half-plane containment of `TauCeti.filledHull`. -/
theorem filledHull_subset_le_re {B : Set ℂ} {x : ℝ} (hB : ∀ z ∈ B, z.re ≤ x) :
    ∀ z ∈ TauCeti.filledHull B, z.re ≤ x := by
  intro z hz
  have := filledHull_subset_halfplane (-Complex.reCLM) (v := 1) (by simp)
    (c := -x) (fun w hw => by simpa using neg_le_neg (hB w hw)) z hz
  simpa using this

/-- Strict upper imaginary bound for `filledHull` of a compact set. -/
theorem filledHull_subset_lt_im_of_isCompact {B : Set ℂ} (hB : IsCompact B) {y : ℝ}
    (hlt : ∀ z ∈ B, z.im < y) :
    ∀ z ∈ TauCeti.filledHull B, z.im < y := by
  by_cases hBe : B = ∅
  · intro z hz; rw [hBe, TauCeti.filledHull_empty] at hz; exact False.elim hz
  · obtain ⟨w, hwB, hwmax⟩ :=
      hB.exists_isMaxOn (nonempty_iff_ne_empty.mpr hBe) Complex.continuous_im.continuousOn
    intro z hz
    have hle : z.im ≤ w.im := filledHull_subset_le_im (fun u hu => hwmax hu) z hz
    exact lt_of_le_of_lt hle (hlt w hwB)

/-- Strict lower imaginary bound for `filledHull` of a compact set. -/
theorem filledHull_subset_gt_im_of_isCompact {B : Set ℂ} (hB : IsCompact B) {y : ℝ}
    (hgt : ∀ z ∈ B, y < z.im) :
    ∀ z ∈ TauCeti.filledHull B, y < z.im := by
  by_cases hBe : B = ∅
  · intro z hz; rw [hBe, TauCeti.filledHull_empty] at hz; exact False.elim hz
  · obtain ⟨w, hwB, hwmin⟩ :=
      hB.exists_isMinOn (nonempty_iff_ne_empty.mpr hBe) Complex.continuous_im.continuousOn
    intro z hz
    have hge : w.im ≤ z.im := filledHull_subset_ge_im (fun u hu => hwmin hu) z hz
    exact lt_of_lt_of_le (hgt w hwB) hge

/-- Strict upper real bound for `filledHull` of a compact set. -/
theorem filledHull_subset_lt_re_of_isCompact {B : Set ℂ} (hB : IsCompact B) {x : ℝ}
    (hlt : ∀ z ∈ B, z.re < x) :
    ∀ z ∈ TauCeti.filledHull B, z.re < x := by
  by_cases hBe : B = ∅
  · intro z hz; rw [hBe, TauCeti.filledHull_empty] at hz; exact False.elim hz
  · obtain ⟨w, hwB, hwmax⟩ :=
      hB.exists_isMaxOn (nonempty_iff_ne_empty.mpr hBe) Complex.continuous_re.continuousOn
    intro z hz
    have hle : z.re ≤ w.re := filledHull_subset_le_re (fun u hu => hwmax hu) z hz
    exact lt_of_le_of_lt hle (hlt w hwB)

/-- Strict lower real bound for `filledHull` of a compact set. -/
theorem filledHull_subset_gt_re_of_isCompact {B : Set ℂ} (hB : IsCompact B) {x : ℝ}
    (hgt : ∀ z ∈ B, x < z.re) :
    ∀ z ∈ TauCeti.filledHull B, x < z.re := by
  by_cases hBe : B = ∅
  · intro z hz; rw [hBe, TauCeti.filledHull_empty] at hz; exact False.elim hz
  · obtain ⟨w, hwB, hwmin⟩ :=
      hB.exists_isMinOn (nonempty_iff_ne_empty.mpr hBe) Complex.continuous_re.continuousOn
    intro z hz
    have hge : w.re ≤ z.re := filledHull_subset_ge_re (fun u hu => hwmin hu) z hz
    exact lt_of_lt_of_le (hgt w hwB) hge

/-- Every point in the open Jordan inside of a curve in `{im ≥ y}` has strictly larger imaginary
part `y < z.im`. -/
theorem jordanInside_subset_gt_im {B : Set ℂ} (hB : TauCeti.IsJordanCurve B) {y : ℝ}
    (hge : ∀ z ∈ B, y ≤ z.im) :
    ∀ z ∈ TauCeti.jordanInside B, y < z.im := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_jordanInside z hz
  have hw : z - ((r / 2 : ℝ) : ℂ) * Complex.I ∈ ball z r := by
    rw [mem_ball, dist_eq_norm]
    have hsub : z - ((r / 2 : ℝ) : ℂ) * Complex.I - z = -(((r / 2 : ℝ) : ℂ) * Complex.I) := by ring
    rw [hsub, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith
  have hle := filledHull_subset_ge_im hge _ (TauCeti.jordanInside_subset_filledHull B (hball hw))
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at hle
  linarith

/-! ### 4. Open Neighborhood with Pairwise Disjoint `ℤ²`-Translates -/

private lemma exists_pos_thickening_of_isCompact_subset_isOpen {K W : Set ℂ}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ ε > 0, ∀ z : ℂ, (∃ u ∈ K, dist z u ≤ ε) → z ∈ W := by
  by_cases hKe : K = ∅
  · refine ⟨1, one_pos, ?_⟩
    rintro z ⟨u, hu, -⟩
    rw [hKe] at hu
    exact False.elim hu
  · have hrad : ∀ u : ℂ, ∃ r : ℝ, 0 < r ∧ (u ∈ K → ball u (2 * r) ⊆ W) := by
      intro u
      by_cases hu : u ∈ K
      · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW u (hKW hu)
        refine ⟨r / 2, half_pos hr, fun _ => ?_⟩
        simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsub
      · exact ⟨1, one_pos, fun h => False.elim (hu h)⟩
    choose r hr_pos hr_sub using hrad
    have hcov : K ⊆ ⋃ u ∈ K, ball u (r u) := fun u hu =>
      mem_iUnion₂.mpr ⟨u, hu, mem_ball_self (hr_pos u)⟩
    obtain ⟨s, hsK, hs_fin, hscov⟩ :=
      hK.elim_finite_subcover_image (fun u _ => isOpen_ball) hcov
    let sf : Finset ℂ := hs_fin.toFinset
    have hsf_ne : sf.Nonempty := by
      obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hKe
      obtain ⟨v, hv, -⟩ := mem_iUnion₂.mp (hscov hu)
      exact ⟨v, hs_fin.mem_toFinset.mpr hv⟩
    let m : ℝ := sf.inf' hsf_ne r
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hsf_ne).mpr fun v _ => hr_pos v
    refine ⟨m / 2, half_pos hm_pos, ?_⟩
    rintro z ⟨u, hu, hzu⟩
    obtain ⟨v, hvs, huv⟩ := mem_iUnion₂.mp (hscov hu)
    have hmv : m ≤ r v := Finset.inf'_le r (hs_fin.mem_toFinset.mpr hvs)
    have hz_ball : z ∈ ball v (2 * r v) := by
      rw [mem_ball] at huv ⊢
      have htri := dist_triangle z u v
      linarith
    exact hr_sub v (hsK hvs) hz_ball

/-- Given a compact set `K ⊆ W` (`W` open) whose nontrivial `ℤ²`-translates are all disjoint from
`K`, there exists an open neighborhood `U` with `K ⊆ U ⊆ W` whose nontrivial `ℤ²`-translates are
pairwise disjoint. -/
theorem exists_open_disjoint_translates {K W : Set ℂ}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (hdisj : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → Disjoint K ((fun z => z + latticeVec m n) '' K)) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → Disjoint U ((fun z => z + latticeVec m n) '' U) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball 0
  let R : ℝ := max R₀ 1
  have hK_ball : K ⊆ ball (0 : ℂ) R :=
    hR₀.trans (ball_subset_ball (le_max_left _ _))
  let N : ℕ := Nat.ceil (2 * R + 2)
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun p => p.1 ≠ 0 ∨ p.2 ≠ 0)
  let S : Set ℂ := ⋃ p ∈ box, (fun z => z + latticeVec p.1 p.2) '' K
  have hS_cl : IsClosed S :=
    box.finite_toSet.isClosed_biUnion fun p _ =>
      (hK.image (continuous_id.add continuous_const)).isClosed
  have hK_sub : K ⊆ W ∩ Sᶜ := by
    refine subset_inter hKW (fun z hz hzS => ?_)
    obtain ⟨p, hp, u, hu, hzu⟩ := mem_iUnion₂.mp hzS
    have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    exact disjoint_left.mp (hdisj p.1 p.2 hne) hz ⟨u, hu, hzu⟩
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ :=
    exists_pos_thickening_of_isCompact_subset_isOpen hK (hW.inter hS_cl.isOpen_compl) hK_sub
  let ε : ℝ := min (ε₀ / 3) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  let U : Set ℂ := ⋃ u ∈ K, ball u ε
  refine ⟨U, isOpen_biUnion fun _ _ => isOpen_ball, ?_, ?_, ?_⟩
  · intro u hu
    exact mem_iUnion₂.mpr ⟨u, hu, mem_ball_self hε_pos⟩
  · intro z hz
    obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
    rw [mem_ball] at hzu
    have hle : dist z u ≤ ε₀ := by
      have h1 : ε ≤ ε₀ / 3 := min_le_left _ _
      linarith
    exact (hε₀ z ⟨u, hu, hle⟩).1
  · intro m n hmn
    rw [disjoint_left]
    rintro z hzU ⟨w, hwU, hzw⟩
    obtain ⟨u₁, hu₁, hzu₁⟩ := mem_iUnion₂.mp hzU
    obtain ⟨u₂, hu₂, hwu₂⟩ := mem_iUnion₂.mp hwU
    rw [mem_ball] at hzu₁ hwu₂
    have hdist_u : dist (u₂ + latticeVec m n) u₁ < 2 * ε := by
      calc dist (u₂ + latticeVec m n) u₁
          ≤ dist (u₂ + latticeVec m n) z + dist z u₁ := dist_triangle _ z _
        _ = dist u₂ w + dist z u₁ := by
            rw [← hzw, dist_add_right]
        _ = dist w u₂ + dist z u₁ := by rw [dist_comm u₂ w]
        _ < ε + ε := add_lt_add hwu₂ hzu₁
        _ = 2 * ε := by ring
    have hnorm_v : ‖latticeVec m n‖ < 2 * R + 2 := by
      have hu₁R : ‖u₁‖ < R := mem_ball_zero_iff.mp (hK_ball hu₁)
      have hu₂R : ‖u₂‖ < R := mem_ball_zero_iff.mp (hK_ball hu₂)
      have hε1 : ε ≤ 1 / 4 := min_le_right _ _
      have htri : ‖latticeVec m n‖ ≤ ‖u₂ + latticeVec m n - u₁‖ + ‖u₁ - u₂‖ := by
        have heq : latticeVec m n = (u₂ + latticeVec m n - u₁) + (u₁ - u₂) := by ring
        simpa [heq] using norm_add_le (u₂ + latticeVec m n - u₁) (u₁ - u₂)
      have h1 : ‖u₂ + latticeVec m n - u₁‖ < 2 * ε := by rwa [← dist_eq_norm]
      have h2 : ‖u₁ - u₂‖ ≤ ‖u₁‖ + ‖u₂‖ := norm_sub_le u₁ u₂
      linarith
    have hNR : 2 * R + 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hm_abs : |(m : ℝ)| ≤ (N : ℝ) := by
      have hre : (latticeVec m n).re = (m : ℝ) := by simp [latticeVec_apply]
      have hle : |(m : ℝ)| ≤ ‖latticeVec m n‖ := hre ▸ Complex.abs_re_le_norm (latticeVec m n)
      linarith
    have hn_abs : |(n : ℝ)| ≤ (N : ℝ) := by
      have him : (latticeVec m n).im = (n : ℝ) := by simp [latticeVec_apply]
      have hle : |(n : ℝ)| ≤ ‖latticeVec m n‖ := him ▸ Complex.abs_im_le_norm (latticeVec m n)
      linarith
    have hm_box : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      have habs := abs_le.mp hm_abs
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    have hn_box : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      have habs := abs_le.mp hn_abs
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    have hmem_box : (m, n) ∈ box :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm_box, hn_box⟩, hmn⟩
    have hmem_S : u₂ + latticeVec m n ∈ S :=
      mem_iUnion₂.mpr ⟨(m, n), hmem_box, u₂, hu₂, rfl⟩
    have hnot_S : u₂ + latticeVec m n ∈ Sᶜ := by
      have hle : dist (u₂ + latticeVec m n) u₁ ≤ ε₀ := by
        have h1 : ε ≤ ε₀ / 3 := min_le_left _ _
        linarith
      exact (hε₀ (u₂ + latticeVec m n) ⟨u₁, hu₁, hle⟩).2
    exact hnot_S hmem_S

/-! ### 5. Sub-Cap Extraction from Filled-Hull Penetration -/

private lemma isJordanCurve_upperBigon_aux {γ : ℝ → ℂ} (hγ_cont : Continuous γ)
    (hγ_inj : Injective γ) {a b y : ℝ} (hab : a < b)
    (hya : (γ a).im = y) (hyb : (γ b).im = y)
    (harc_gt : ∀ t ∈ Ioo a b, y < (γ t).im) :
    TauCeti.IsJordanCurve (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)) := by
  let α : Path (γ a) (γ b) :=
    { toFun := fun s : I => γ ((1 - (s : ℝ)) * a + (s : ℝ) * b)
      continuous_toFun := hγ_cont.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))
      source' := by simp
      target' := by simp }
  let β : Path (γ a) (γ b) :=
    { toFun := fun s : I => (1 - (s : ℝ)) • γ a + (s : ℝ) • γ b
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp }
  have hα_inj : Injective α := fun s₁ s₂ h => by
    have h1 := hγ_inj h
    apply Subtype.ext
    have hdiff : ((s₁ : ℝ) - (s₂ : ℝ)) * (b - a) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hdiff).resolve_right (by linarith)
    linarith
  have hpq : γ a ≠ γ b := fun h => hab.ne (hγ_inj h)
  have hβ_inj : Injective β := fun s₁ s₂ h => by
    apply Subtype.ext
    have h1 : ((s₁ : ℝ) - (s₂ : ℝ)) • (γ b - γ a) = 0 := by
      have : (1 - (s₁ : ℝ)) • γ a + (s₁ : ℝ) • γ b -
          ((1 - (s₂ : ℝ)) • γ a + (s₂ : ℝ) • γ b) = 0 := sub_eq_zero.mpr h
      calc ((s₁ : ℝ) - (s₂ : ℝ)) • (γ b - γ a)
          = (1 - (s₁ : ℝ)) • γ a + (s₁ : ℝ) • γ b -
              ((1 - (s₂ : ℝ)) • γ a + (s₂ : ℝ) • γ b) := by module
        _ = 0 := this
    rcases smul_eq_zero.mp h1 with hs | hd
    · linarith
    · exact False.elim (hpq (sub_eq_zero.mp hd).symm)
  have hα_range : range α = γ '' Icc a b := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(1 - (s : ℝ)) * a + (s : ℝ) * b,
        ⟨by nlinarith [unitInterval.nonneg s, unitInterval.le_one s],
         by nlinarith [unitInterval.nonneg s, unitInterval.le_one s]⟩, rfl⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      let s : I := ⟨(t - a) / (b - a),
        div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩
      refine ⟨s, ?_⟩
      change γ ((1 - (t - a) / (b - a)) * a + (t - a) / (b - a) * b) = γ t
      congr 1
      have hne : b - a ≠ 0 := by linarith
      field_simp [hne]
      ring
  have hβ_range : range β = segment ℝ (γ a) (γ b) := by
    rw [segment_eq_image]
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(s : ℝ), ⟨unitInterval.nonneg s, unitInterval.le_one s⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  have hinter : range α ∩ range β = {γ a, γ b} := by
    ext z
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨u, hu⟩⟩
      have him_β : (β u).im = y := by simp [β, hya, hyb]; ring
      have him_α : (α s).im = y := by rw [← hu, him_β]
      by_cases hs0 : (s : ℝ) = 0
      · left; change γ ((1 - (s : ℝ)) * a + (s : ℝ) * b) = γ a; simp [hs0]
      · by_cases hs1 : (s : ℝ) = 1
        · right; change γ ((1 - (s : ℝ)) * a + (s : ℝ) * b) = γ b; simp [hs1]
        · have hs0' : 0 < (s : ℝ) := lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm hs0)
          have hs1' : (s : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one s) hs1
          exact False.elim ((harc_gt _ ⟨by nlinarith, by nlinarith⟩).ne' him_α)
    · rintro (rfl | rfl)
      · exact ⟨⟨0, α.source⟩, ⟨0, β.source⟩⟩
      · exact ⟨⟨1, α.target⟩, ⟨1, β.target⟩⟩
  rw [← hα_range, ← hβ_range]
  exact TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα_inj hβ_inj hinter

/-- **Upper sub-cap extraction**: if a continuous curve `η` on `[sL, sR]` avoids the curved arc
`γ([a, b])` of an upper bigon `B = γ([a, b]) ∪ [γ a, γ b]`, has endpoints outside `filledHull B`,
enters `filledHull B` at some `s₀ ∈ (sL, sR)`, and crosses `{im = y}` strictly locally, then
`η` contains an open subinterval `(s₁, s₂) ⊆ (sL, sR)` mapping into `jordanInside B` whose
endpoints lie on the open base segment and are strictly closer in real part than `γ a` and `γ b`. -/
theorem exists_subcap_of_mem_filledHull_upper
    {γ η : ℝ → ℂ} (hγ_cont : Continuous γ) (hγ_inj : Injective γ)
    (hη_cont : Continuous η)
    {a b y : ℝ} (hab : a < b) (hya : (γ a).im = y) (hyb : (γ b).im = y)
    (harc_gt : ∀ t ∈ Ioo a b, y < (γ t).im)
    {sL s₀ sR : ℝ} (hsL : sL < s₀) (hsR : s₀ < sR)
    (hη_mem : η s₀ ∈ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_disj : ∀ s ∈ Icc sL sR, η s ∉ γ '' Icc a b)
    (hη_outL : η sL ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_outR : η sR ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_cross : ∀ s ∈ Ioo sL sR, (η s).im = y →
      HasLocalStrictCrossing (fun t => (η t).im) s y) :
    ∃ s₁ s₂ : ℝ, sL < s₁ ∧ s₁ < s₂ ∧ s₂ < sR ∧
      (η s₁).im = y ∧ (η s₂).im = y ∧
      (∀ s ∈ Ioo s₁ s₂,
        η s ∈ TauCeti.jordanInside (γ '' Icc a b ∪ segment ℝ (γ a) (γ b))) ∧
      |(η s₂).re - (η s₁).re| < |(γ b).re - (γ a).re| := by
  set B : Set ℂ := γ '' Icc a b ∪ segment ℝ (γ a) (γ b)
  have hB : TauCeti.IsJordanCurve B :=
    isJordanCurve_upperBigon_aux hγ_cont hγ_inj hab hya hyb harc_gt
  have hB_ge : ∀ z ∈ B, y ≤ z.im := by
    rintro z (⟨t, ht, rfl⟩ | hseg)
    · by_cases h1 : t = a
      · rw [h1, hya]
      · by_cases h2 : t = b
        · rw [h2, hyb]
        · exact (harc_gt t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩).le
    · rw [segment_eq_image] at hseg
      obtain ⟨u, -, rfl⟩ := hseg
      have him : ((1 - u) • γ a + u • γ b).im = y := by simp [hya, hyb]; ring
      linarith
  have hin_gt : ∀ z ∈ TauCeti.jordanInside B, y < z.im :=
    jordanInside_subset_gt_im hB hB_ge
  have hex_in : ∃ s₀' ∈ Ioo sL sR, η s₀' ∈ TauCeti.jordanInside B := by
    by_cases hin : η s₀ ∈ TauCeti.jordanInside B
    · exact ⟨s₀, ⟨hsL, hsR⟩, hin⟩
    · have hmemB : η s₀ ∈ B := by
        by_contra hnotB
        exact hin (TauCeti.mem_jordanInside_iff.mpr ⟨hη_mem, hnotB⟩)
      have hseg : η s₀ ∈ segment ℝ (γ a) (γ b) :=
        hmemB.resolve_left (hη_disj s₀ ⟨hsL.le, hsR.le⟩)
      have him0 : (η s₀).im = y := by
        rw [segment_eq_image] at hseg
        obtain ⟨u, -, hu⟩ := hseg
        rw [← hu]
        simp [hya, hyb]; ring
      have hcl_arc : IsClosed (γ '' Icc a b) := (isCompact_Icc.image hγ_cont).isClosed
      obtain ⟨r, hr_pos, hr_disj⟩ :=
        Metric.isOpen_iff.mp hcl_arc.isOpen_compl (η s₀) (hη_disj s₀ ⟨hsL.le, hsR.le⟩)
      let Hplus : Set ℂ := ball (η s₀) r ∩ {w : ℂ | y < w.im}
      have hH_conn : IsPreconnected Hplus := by
        have hconv : Convex ℝ Hplus :=
          (convex_ball (η s₀) r).inter (convex_halfSpace_gt Complex.imCLM.isLinear y)
        exact hconv.isPreconnected
      have hH_disj : Disjoint Hplus B := by
        rw [disjoint_left]
        rintro w ⟨hw_ball, hw_im⟩ (hw_arc | hw_seg)
        · exact hr_disj hw_ball hw_arc
        · rw [segment_eq_image] at hw_seg
          obtain ⟨u, -, rfl⟩ := hw_seg
          dsimp only [mem_ofPred_eq] at hw_im
          have him : ((1 - u) • γ a + u • γ b).im = y := by
            simp [hya, hyb]; ring
          linarith
      have hH_in : Hplus ⊆ TauCeti.jordanInside B := by
        rcases hB.subset_jordanInside_or_jordanOutside hH_conn hH_disj with hinH | houtH
        · exact hinH
        · exfalso
          have hcl : η s₀ ∈ closure (TauCeti.jordanInside B) := by
            rw [hB.closure_jordanInside]
            exact hη_mem
          obtain ⟨w, hw_in, hdist⟩ := Metric.mem_closure_iff.mp hcl r hr_pos
          have hw_ball : w ∈ ball (η s₀) r := by rw [mem_ball, dist_comm]; exact hdist
          have hw_H : w ∈ Hplus := ⟨hw_ball, hin_gt w hw_in⟩
          exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside B) hw_in (houtH hw_H)
      obtain ⟨-, δ₁, hδ₁, hcases⟩ := hη_cross s₀ ⟨hsL, hsR⟩ him0
      obtain ⟨δ₂, hδ₂, hcont⟩ :=
        Metric.continuousAt_iff.mp (hη_cont.continuousAt (x := s₀)) r hr_pos
      let ε : ℝ := min (min δ₁ (δ₂ / 2)) (min ((s₀ - sL) / 2) ((sR - s₀) / 2))
      have hε_pos : 0 < ε :=
        lt_min (lt_min hδ₁ (half_pos hδ₂))
          (lt_min (half_pos (by linarith)) (half_pos (by linarith)))
      have hε1 : ε ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      have hε2 : ε ≤ δ₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hεL : ε ≤ (s₀ - sL) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hεR : ε ≤ (sR - s₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      rcases hcases with ⟨-, hright⟩ | ⟨hleft, -⟩
      · refine ⟨s₀ + ε, ⟨by linarith, by linarith⟩, hH_in ⟨?_, ?_⟩⟩
        · rw [mem_ball]
          exact hcont (by
            rw [Real.dist_eq, show s₀ + ε - s₀ = ε by ring, abs_of_pos hε_pos]
            linarith)
        · exact hright (s₀ + ε) ⟨by linarith, by linarith⟩
      · refine ⟨s₀ - ε, ⟨by linarith, by linarith⟩, hH_in ⟨?_, ?_⟩⟩
        · rw [mem_ball]
          exact hcont (by
            rw [Real.dist_eq, show s₀ - ε - s₀ = -ε by ring, abs_neg, abs_of_pos hε_pos]
            linarith)
        · exact hleft (s₀ - ε) ⟨by linarith, by linarith⟩
  obtain ⟨s₀', hs₀'_oo, hs₀'_in⟩ := hex_in
  have hcl_not_in : IsClosed (η ⁻¹' (TauCeti.jordanInside B)ᶜ) :=
    hB.isOpen_jordanInside.isClosed_compl.preimage hη_cont
  let A₁ : Set ℝ := Icc sL s₀' ∩ (η ⁻¹' (TauCeti.jordanInside B)ᶜ)
  let A₂ : Set ℝ := Icc s₀' sR ∩ (η ⁻¹' (TauCeti.jordanInside B)ᶜ)
  have hA₁_cl : IsClosed A₁ := isClosed_Icc.inter hcl_not_in
  have hA₂_cl : IsClosed A₂ := isClosed_Icc.inter hcl_not_in
  have hA₁_ne : A₁.Nonempty := ⟨sL, left_mem_Icc.mpr hs₀'_oo.1.le,
    fun h => hη_outL (TauCeti.jordanInside_subset_filledHull B h)⟩
  have hA₂_ne : A₂.Nonempty := ⟨sR, right_mem_Icc.mpr hs₀'_oo.2.le,
    fun h => hη_outR (TauCeti.jordanInside_subset_filledHull B h)⟩
  have hA₁_bdd : BddAbove A₁ := ⟨s₀', fun s hs => hs.1.2⟩
  have hA₂_bdd : BddBelow A₂ := ⟨s₀', fun s hs => hs.1.1⟩
  let s₁ : ℝ := sSup A₁
  let s₂ : ℝ := sInf A₂
  have hs₁_mem : s₁ ∈ A₁ := hA₁_cl.csSup_mem hA₁_ne hA₁_bdd
  have hs₂_mem : s₂ ∈ A₂ := hA₂_cl.csInf_mem hA₂_ne hA₂_bdd
  have hs₁_lt : s₁ < s₀' := lt_of_le_of_ne hs₁_mem.1.2 fun heq => hs₁_mem.2 (heq ▸ hs₀'_in)
  have hs₂_gt : s₀' < s₂ := lt_of_le_of_ne hs₂_mem.1.1 fun heq => hs₂_mem.2 (heq.symm ▸ hs₀'_in)
  have hoo_in : ∀ s ∈ Ioo s₁ s₂, η s ∈ TauCeti.jordanInside B := by
    intro s hs
    by_contra hnot
    by_cases hle : s ≤ s₀'
    · have hsA₁ : s ∈ A₁ := ⟨⟨le_trans hs₁_mem.1.1 hs.1.le, hle⟩, hnot⟩
      exact hs.1.not_ge (le_csSup hA₁_bdd hsA₁)
    · have hsA₂ : s ∈ A₂ := ⟨⟨le_of_not_ge hle, le_trans hs.2.le hs₂_mem.1.2⟩, hnot⟩
      exact hs.2.not_ge (csInf_le hA₂_bdd hsA₂)
  have hηs₁_cl : η s₁ ∈ TauCeti.filledHull B := by
    rw [← hB.closure_jordanInside]
    have hs₁_in_cl : s₁ ∈ closure (Ioo s₁ s₂) := by
      rw [closure_Ioo (by linarith : s₁ ≠ s₂)]
      exact left_mem_Icc.mpr (by linarith)
    have h1 := mem_closure_image hη_cont.continuousAt hs₁_in_cl
    exact closure_mono (by rintro z ⟨s, hs, rfl⟩; exact hoo_in s hs) h1
  have hηs₂_cl : η s₂ ∈ TauCeti.filledHull B := by
    rw [← hB.closure_jordanInside]
    have hs₂_in_cl : s₂ ∈ closure (Ioo s₁ s₂) := by
      rw [closure_Ioo (by linarith : s₁ ≠ s₂)]
      exact right_mem_Icc.mpr (by linarith)
    have h1 := mem_closure_image hη_cont.continuousAt hs₂_in_cl
    exact closure_mono (by rintro z ⟨s, hs, rfl⟩; exact hoo_in s hs) h1
  have hs₁_gt_L : sL < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun heq => hη_outL (heq ▸ hηs₁_cl)
  have hs₂_lt_R : s₂ < sR := lt_of_le_of_ne hs₂_mem.1.2 fun heq => hη_outR (heq ▸ hηs₂_cl)
  have hηs₁_B : η s₁ ∈ B := by
    by_contra hnotB; exact hs₁_mem.2 (TauCeti.mem_jordanInside_iff.mpr ⟨hηs₁_cl, hnotB⟩)
  have hηs₂_B : η s₂ ∈ B := by
    by_contra hnotB; exact hs₂_mem.2 (TauCeti.mem_jordanInside_iff.mpr ⟨hηs₂_cl, hnotB⟩)
  have hηs₁_seg : η s₁ ∈ segment ℝ (γ a) (γ b) :=
    hηs₁_B.resolve_left (hη_disj s₁ ⟨hs₁_gt_L.le, by linarith⟩)
  have hηs₂_seg : η s₂ ∈ segment ℝ (γ a) (γ b) :=
    hηs₂_B.resolve_left (hη_disj s₂ ⟨by linarith, hs₂_lt_R.le⟩)
  rw [segment_eq_image] at hηs₁_seg hηs₂_seg
  obtain ⟨u₁, hu₁_Icc, hu₁_eq⟩ := hηs₁_seg
  obtain ⟨u₂, hu₂_Icc, hu₂_eq⟩ := hηs₂_seg
  have hu₁_pos : 0 < u₁ := lt_of_le_of_ne hu₁_Icc.1 fun h0 => by
    have heq : η s₁ = γ a := by rw [← hu₁_eq, ← h0]; simp
    exact hη_disj s₁ ⟨hs₁_gt_L.le, by linarith⟩ ⟨a, left_mem_Icc.mpr hab.le, heq.symm⟩
  have hu₁_lt1 : u₁ < 1 := lt_of_le_of_ne hu₁_Icc.2 fun h1 => by
    have heq : η s₁ = γ b := by rw [← hu₁_eq, h1]; simp
    exact hη_disj s₁ ⟨hs₁_gt_L.le, by linarith⟩ ⟨b, right_mem_Icc.mpr hab.le, heq.symm⟩
  have hu₂_pos : 0 < u₂ := lt_of_le_of_ne hu₂_Icc.1 fun h0 => by
    have heq : η s₂ = γ a := by rw [← hu₂_eq, ← h0]; simp
    exact hη_disj s₂ ⟨by linarith, hs₂_lt_R.le⟩ ⟨a, left_mem_Icc.mpr hab.le, heq.symm⟩
  have hu₂_lt1 : u₂ < 1 := lt_of_le_of_ne hu₂_Icc.2 fun h1 => by
    have heq : η s₂ = γ b := by rw [← hu₂_eq, h1]; simp
    exact hη_disj s₂ ⟨by linarith, hs₂_lt_R.le⟩ ⟨b, right_mem_Icc.mpr hab.le, heq.symm⟩
  have him₁ : (η s₁).im = y := by rw [← hu₁_eq]; simp [hya, hyb]; ring
  have him₂ : (η s₂).im = y := by rw [← hu₂_eq]; simp [hya, hyb]; ring
  have hre_diff : (η s₂).re - (η s₁).re = (u₂ - u₁) * ((γ b).re - (γ a).re) := by
    rw [← hu₁_eq, ← hu₂_eq]
    simp
    ring
  have hre_ne : (γ b).re - (γ a).re ≠ 0 := fun h => by
    have heq : γ b = γ a := Complex.ext (by linarith) (by linarith)
    exact hab.ne' (hγ_inj heq)
  have hlt_width : |(η s₂).re - (η s₁).re| < |(γ b).re - (γ a).re| := by
    rw [hre_diff, abs_mul]
    have hpos : 0 < |(γ b).re - (γ a).re| := abs_pos.mpr hre_ne
    have hu_lt : |u₂ - u₁| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc |u₂ - u₁| * |(γ b).re - (γ a).re| < 1 * |(γ b).re - (γ a).re| :=
          mul_lt_mul_of_pos_right hu_lt hpos
      _ = |(γ b).re - (γ a).re| := one_mul _
  exact ⟨s₁, s₂, hs₁_gt_L, by linarith, hs₂_lt_R, him₁, him₂, hoo_in, hlt_width⟩

private lemma image_segment_mul (c p q : ℂ) :
    (fun z : ℂ => c * z) '' segment ℝ p q = segment ℝ (c * p) (c * q) := by
  rw [segment_eq_image, segment_eq_image, ← image_comp]
  congr 1; ext s; simp [Complex.real_smul]; ring

private lemma exists_subcap_of_mem_filledHull_rotated (c : ℂ) (hc : c ≠ 0)
    {γ η : ℝ → ℂ} (hγ_cont : Continuous γ) (hγ_inj : Injective γ)
    (hη_cont : Continuous η)
    {a b y : ℝ} (hab : a < b) (hya : (c * γ a).im = y) (hyb : (c * γ b).im = y)
    (harc_gt : ∀ t ∈ Ioo a b, y < (c * γ t).im)
    {sL s₀ sR : ℝ} (hsL : sL < s₀) (hsR : s₀ < sR)
    (hη_mem : η s₀ ∈ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_disj : ∀ s ∈ Icc sL sR, η s ∉ γ '' Icc a b)
    (hη_outL : η sL ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_outR : η sR ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_cross : ∀ s ∈ Ioo sL sR, (c * η s).im = y →
      HasLocalStrictCrossing (fun t => (c * η t).im) s y) :
    ∃ s₁ s₂ : ℝ, sL < s₁ ∧ s₁ < s₂ ∧ s₂ < sR ∧
      (c * η s₁).im = y ∧ (c * η s₂).im = y ∧
      (∀ s ∈ Ioo s₁ s₂,
        η s ∈ TauCeti.jordanInside (γ '' Icc a b ∪ segment ℝ (γ a) (γ b))) ∧
      |(c * η s₂).re - (c * η s₁).re| < |(c * γ b).re - (c * γ a).re| := by
  let R : ℂ ≃ₜ ℂ :=
    { toFun := fun z => c * z
      invFun := fun z => c⁻¹ * z
      left_inv := fun z => by simp [inv_mul_cancel_left₀ hc]
      right_inv := fun z => by simp [mul_inv_cancel_left₀ hc]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hR_B : (R ∘ γ) '' Icc a b ∪ segment ℝ ((R ∘ γ) a) ((R ∘ γ) b) =
      R '' (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)) := by
    rw [image_union, ← image_comp]
    congr 1; exact (image_segment_mul c (γ a) (γ b)).symm
  have hR_fh :
      TauCeti.filledHull ((R ∘ γ) '' Icc a b ∪ segment ℝ ((R ∘ γ) a) ((R ∘ γ) b)) =
        R '' TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)) := by
    rw [hR_B, TauCeti.image_filledHull_homeomorph]
  have hR_in :
      TauCeti.jordanInside ((R ∘ γ) '' Icc a b ∪ segment ℝ ((R ∘ γ) a) ((R ∘ γ) b)) =
        R '' TauCeti.jordanInside (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)) := by
    rw [hR_B, TauCeti.image_jordanInside_homeomorph]
  obtain ⟨s₁, s₂, h1, h2, h3, h4, h5, h6, h7⟩ := exists_subcap_of_mem_filledHull_upper
    (R.continuous.comp hγ_cont) (R.injective.comp hγ_inj) (R.continuous.comp hη_cont)
    hab hya hyb harc_gt hsL hsR
    (by rw [hR_fh]; exact mem_image_of_mem R hη_mem)
    (fun s hs ⟨t, ht, hteq⟩ => hη_disj s hs ⟨t, ht, R.injective hteq⟩)
    (fun hm => by rw [hR_fh] at hm; exact hη_outL (R.injective.mem_set_image.mp hm))
    (fun hm => by rw [hR_fh] at hm; exact hη_outR (R.injective.mem_set_image.mp hm))
    hη_cross
  refine ⟨s₁, s₂, h1, h2, h3, h4, h5, fun s hs => ?_, h7⟩
  have hm := h6 s hs
  rw [hR_in] at hm
  exact R.injective.mem_set_image.mp hm

/-- **Right sub-cap extraction**: vertical counterpart of `exists_subcap_of_mem_filledHull_upper`
for right bigons over `{re = x}`. -/
theorem exists_subcap_of_mem_filledHull_right
    {γ η : ℝ → ℂ} (hγ_cont : Continuous γ) (hγ_inj : Injective γ)
    (hη_cont : Continuous η)
    {a b x : ℝ} (hab : a < b) (hxa : (γ a).re = x) (hxb : (γ b).re = x)
    (harc_gt : ∀ t ∈ Ioo a b, x < (γ t).re)
    {sL s₀ sR : ℝ} (hsL : sL < s₀) (hsR : s₀ < sR)
    (hη_mem : η s₀ ∈ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_disj : ∀ s ∈ Icc sL sR, η s ∉ γ '' Icc a b)
    (hη_outL : η sL ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_outR : η sR ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_cross : ∀ s ∈ Ioo sL sR, (η s).re = x →
      HasLocalStrictCrossing (fun t => (η t).re) s x) :
    ∃ s₁ s₂ : ℝ, sL < s₁ ∧ s₁ < s₂ ∧ s₂ < sR ∧
      (η s₁).re = x ∧ (η s₂).re = x ∧
      (∀ s ∈ Ioo s₁ s₂,
        η s ∈ TauCeti.jordanInside (γ '' Icc a b ∪ segment ℝ (γ a) (γ b))) ∧
      |(η s₂).im - (η s₁).im| < |(γ b).im - (γ a).im| := by
  obtain ⟨s₁, s₂, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_subcap_of_mem_filledHull_rotated Complex.I Complex.I_ne_zero
      hγ_cont hγ_inj hη_cont hab (by simpa using hxa) (by simpa using hxb)
      (fun t ht => by simpa using harc_gt t ht) hsL hsR hη_mem hη_disj hη_outL hη_outR
      (fun s hs hx => by simpa using hη_cross s hs (by simpa using hx))
  refine ⟨s₁, s₂, h1, h2, h3, by simpa using h4, by simpa using h5, h6, ?_⟩
  have h1' : (Complex.I * η s₂).re - (Complex.I * η s₁).re = -((η s₂).im - (η s₁).im) := by
    simp; ring
  have h2' : (Complex.I * γ b).re - (Complex.I * γ a).re = -((γ b).im - (γ a).im) := by
    simp; ring
  rw [h1', h2', abs_neg, abs_neg] at h7
  exact h7

/-- **Left sub-cap extraction**: vertical counterpart for left bigons to the left of `{re = x}`. -/
theorem exists_subcap_of_mem_filledHull_left
    {γ η : ℝ → ℂ} (hγ_cont : Continuous γ) (hγ_inj : Injective γ)
    (hη_cont : Continuous η)
    {a b x : ℝ} (hab : a < b) (hxa : (γ a).re = x) (hxb : (γ b).re = x)
    (harc_lt : ∀ t ∈ Ioo a b, (γ t).re < x)
    {sL s₀ sR : ℝ} (hsL : sL < s₀) (hsR : s₀ < sR)
    (hη_mem : η s₀ ∈ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_disj : ∀ s ∈ Icc sL sR, η s ∉ γ '' Icc a b)
    (hη_outL : η sL ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_outR : η sR ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_cross : ∀ s ∈ Ioo sL sR, (η s).re = x →
      HasLocalStrictCrossing (fun t => (η t).re) s x) :
    ∃ s₁ s₂ : ℝ, sL < s₁ ∧ s₁ < s₂ ∧ s₂ < sR ∧
      (η s₁).re = x ∧ (η s₂).re = x ∧
      (∀ s ∈ Ioo s₁ s₂,
        η s ∈ TauCeti.jordanInside (γ '' Icc a b ∪ segment ℝ (γ a) (γ b))) ∧
      |(η s₂).im - (η s₁).im| < |(γ b).im - (γ a).im| := by
  have hcross' : ∀ s ∈ Ioo sL sR, (-Complex.I * η s).im = -x →
      HasLocalStrictCrossing (fun t => (-Complex.I * η t).im) s (-x) := by
    intro s hs hx
    have hx' : (η s).re = x := by simpa using hx
    obtain ⟨hf0, δ, hδ, hcases⟩ := hη_cross s hs hx'
    refine ⟨by simpa using hf0, δ, hδ, ?_⟩
    rcases hcases with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · right
      exact ⟨fun t ht => by simpa using hl t ht, fun t ht => by simpa using hr t ht⟩
    · left
      exact ⟨fun t ht => by simpa using hl t ht, fun t ht => by simpa using hr t ht⟩
  obtain ⟨s₁, s₂, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_subcap_of_mem_filledHull_rotated (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
      hγ_cont hγ_inj hη_cont hab (by simpa using hxa) (by simpa using hxb)
      (fun t ht => by simpa using harc_lt t ht) hsL hsR hη_mem hη_disj hη_outL hη_outR hcross'
  refine ⟨s₁, s₂, h1, h2, h3, by simpa using h4, by simpa using h5, h6, ?_⟩
  have h1' : (-Complex.I * η s₂).re - (-Complex.I * η s₁).re = (η s₂).im - (η s₁).im := by simp
  have h2' : (-Complex.I * γ b).re - (-Complex.I * γ a).re = (γ b).im - (γ a).im := by simp
  rw [h1', h2'] at h7
  exact h7

/-- Every planar upper bigon is a Jordan curve. -/
theorem isJordanCurve_upperBigon_of_gt {γ : ℝ → ℂ} (hγ_cont : Continuous γ)
    (hγ_inj : Injective γ) {a b y : ℝ} (hab : a < b)
    (hya : (γ a).im = y) (hyb : (γ b).im = y)
    (harc_gt : ∀ t ∈ Ioo a b, y < (γ t).im) :
    TauCeti.IsJordanCurve (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)) :=
  isJordanCurve_upperBigon_aux hγ_cont hγ_inj hab hya hyb harc_gt

/-- Every planar right or left vertical bigon is a Jordan curve. -/
theorem isJordanCurve_vertBigon_of_ne {γ : ℝ → ℂ} (hγ_cont : Continuous γ)
    (hγ_inj : Injective γ) {a b x : ℝ} (hab : a < b)
    (hxa : (γ a).re = x) (hxb : (γ b).re = x)
    (harc_ne : (∀ t ∈ Ioo a b, x < (γ t).re) ∨ (∀ t ∈ Ioo a b, (γ t).re < x)) :
    TauCeti.IsJordanCurve (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)) := by
  rcases harc_ne with hgt | hlt
  · let R : ℂ ≃ₜ ℂ :=
      { toFun := fun z => Complex.I * z
        invFun := fun z => -Complex.I * z
        left_inv := fun z => by simp [← mul_assoc]
        right_inv := fun z => by simp [← mul_assoc]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hJ := isJordanCurve_upperBigon_aux (R.continuous.comp hγ_cont) (R.injective.comp hγ_inj)
      (y := x) hab (by simpa [R] using hxa) (by simpa [R] using hxb)
      (fun t ht => by simpa [R] using hgt t ht)
    have hB : R.symm '' ((R ∘ γ) '' Icc a b ∪ segment ℝ ((R ∘ γ) a) ((R ∘ γ) b)) =
        γ '' Icc a b ∪ segment ℝ (γ a) (γ b) := by
      rw [image_union, ← image_comp,
        show R.symm ∘ R ∘ γ = γ by ext t; exact R.symm_apply_apply (γ t)]
      congr 1
      change (fun z : ℂ => -Complex.I * z) '' segment ℝ (Complex.I * γ a) (Complex.I * γ b) =
        segment ℝ (γ a) (γ b)
      rw [image_segment_mul]
      simp [← mul_assoc]
    rw [← hB]
    exact hJ.image_homeomorph R.symm
  · let R : ℂ ≃ₜ ℂ :=
      { toFun := fun z => -Complex.I * z
        invFun := fun z => Complex.I * z
        left_inv := fun z => by simp [← mul_assoc]
        right_inv := fun z => by simp [← mul_assoc]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hJ := isJordanCurve_upperBigon_aux (R.continuous.comp hγ_cont) (R.injective.comp hγ_inj)
      (y := -x) hab (by simpa [R] using hxa) (by simpa [R] using hxb)
      (fun t ht => by simpa [R] using hlt t ht)
    have hB : R.symm '' ((R ∘ γ) '' Icc a b ∪ segment ℝ ((R ∘ γ) a) ((R ∘ γ) b)) =
        γ '' Icc a b ∪ segment ℝ (γ a) (γ b) := by
      rw [image_union, ← image_comp,
        show R.symm ∘ R ∘ γ = γ by ext t; exact R.symm_apply_apply (γ t)]
      congr 1
      change (fun z : ℂ => Complex.I * z) '' segment ℝ (-Complex.I * γ a) (-Complex.I * γ b) =
        segment ℝ (γ a) (γ b)
      rw [image_segment_mul]
      simp [← mul_assoc]
    rw [← hB]
    exact hJ.image_homeomorph R.symm

end LowComplexityTorus

end
