module

public import PaperLib.Geometry.SmoothBoundary.Basic
public import PaperLib.Geometry.SmoothBoundary.ChordSantalo

/-!
# Closed-Ray Chord Lengths, Power-Chord Moments, and Compact-Domain Bridges

Standard Lean axioms integral-geometric closed-chord theory, `(α + 1)` power-chord moment
reductions, and
`IsCompactSmoothDomain` bridges on smooth bounded domains in `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`),
building on `PaperLib.Geometry.SmoothBoundary.Basic` and
`PaperLib.Geometry.SmoothBoundary.ChordSantalo`:

1. **Directed closed-ray chord length (`closedChordLength`)**:
   closed-ray chord length `closedChordLength K (x, σ)` of a closed set `K` (matching
   Chodosh–Ruohoniemi's `ℓ(p, v) = sup {t ≥ 0 : p + [0, t] v ⊆ M}`), membership on
   `[0, closedChordLength K u]`, diameter bound, comparison
   `chordLength Ω u ≤ closedChordLength (closure Ω) u`, shift identity along closed rays, upper
   semicontinuity off `σ = 0`, and unconditional Borel measurability.
2. **Closed-vs-open chord almost-everywhere equality and `(α + 1)` power-chord moments**:
   almost-everywhere agreement `closedChordLength (closure Ω) = chordLength Ω` under both
   `(volume.restrict Ω).prod (unitSphereMeasure n)` and `inwardBundleMeasure Ω`, together with the
   `ℝ≥0∞` and Bochner `1`-dimensional Riesz/chord power moment identities (`α > -1`)
   `∫_{Ω × S^{n-1}} d(z, σ)^α = (α + 1)⁻¹ ∫_{U⁺} d(x, σ)^{α + 1} dμ_{U⁺}` and explicit round-ball
   boundary chord evaluations (`chordLength_ball_sphere`, `closedChordLength_closedBall_sphere`).
3. **Compact smooth-boundary domain (`IsCompactSmoothDomain`) bridges**:
   frontier volume nullity `volume (frontier Ω) = 0`, interior almost-everywhere equality
   `interior Ω =ᵐ[volume] Ω`, inward unit normal alignment on `frontier Ω`, and direct
   specializations of Santaló's kinematic, volume, and `(α + 1)` power-chord moment identities to
   `closedChordLength Ω` on `Ω = closure (interior Ω)`.

## Main declarations

* `TauCeti.PDE.closedChordLength`, `TauCeti.PDE.closedChordLength_def`,
  `TauCeti.PDE.closedChordLength_nonneg`, `TauCeti.PDE.closedChordLength_of_notMem`,
  `TauCeti.PDE.closedChordLength_empty`, `TauCeti.PDE.closedChordLength_of_zero_dir`,
  `TauCeti.PDE.mem_of_le_closedChordLength`, `TauCeti.PDE.closedChordLength_le_of_notMem`,
  `TauCeti.PDE.closedChordLength_le_diam`, `TauCeti.PDE.chordLength_le_closedChordLength_closure`,
  `TauCeti.PDE.closedChordLength_shift`, `TauCeti.PDE.upperSemicontinuousOn_closedChordLength`,
  `TauCeti.PDE.measurable_closedChordLength`.
* `TauCeti.PDE.ae_closedChordLength_closure_eq_chordLength`,
  `TauCeti.PDE.ae_inwardBundleMeasure_closedChordLength_eq_chordLength`,
  `TauCeti.PDE.santalo_integral_closedChordLength`,
  `TauCeti.PDE.santalo_lintegral_rpow_chordLength`,
  `TauCeti.PDE.santalo_lintegral_rpow_closedChordLength`,
  `TauCeti.PDE.santalo_integral_rpow_chordLength`,
  `TauCeti.PDE.santalo_integral_rpow_closedChordLength`,
  `TauCeti.PDE.chordLength_ball_sphere`, `TauCeti.PDE.closedChordLength_closedBall_sphere`.
* `TauCeti.PDE.inwardUnitNormal_interior`,
  `TauCeti.PDE.IsCompactSmoothDomain.volume_frontier_eq_zero`,
  `TauCeti.PDE.IsCompactSmoothDomain.ae_interior_eq`,
  `TauCeti.PDE.IsCompactSmoothDomain.volume_restrict_interior_eq`,
  `TauCeti.PDE.IsCompactSmoothDomain.volume_interior_eq`,
  `TauCeti.PDE.IsCompactSmoothDomain.volume_real_interior_eq`,
  `TauCeti.PDE.IsCompactSmoothDomain.inwardUnitNormal_interior_eq`,
  `TauCeti.PDE.IsCompactSmoothDomain.ae_closedChordLength_eq_chordLength_interior`,
  `IsCompactSmoothDomain.ae_inwardBundleMeasure_closedChordLength_eq_chordLength_interior`,
  `TauCeti.PDE.IsCompactSmoothDomain.santalo_integral`,
  `TauCeti.PDE.IsCompactSmoothDomain.santalo_integral_closedChordLength`,
  `TauCeti.PDE.IsCompactSmoothDomain.santalo_volume_eq_integral_closedChordLength`,
  `TauCeti.PDE.IsCompactSmoothDomain.santalo_volume_eq_integral_closedChordLength_three`,
  `TauCeti.PDE.IsCompactSmoothDomain.santalo_lintegral_rpow_closedChordLength`,
  `TauCeti.PDE.IsCompactSmoothDomain.santalo_integral_rpow_closedChordLength`.

## References

* L. A. Santaló, *Integral Geometry and Geometric Probability*, Cambridge University Press (2004).
* O. Chodosh, I. Ruohoniemi, *On minimizers in the liquid drop model*, §4 and Appendix A.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Bornology Function
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

namespace TauCeti.PDE

/-! ### Closed-Ray Forward Chord Length and Borel Measurability -/

section ClosedChordLength

variable {n : ℕ}

/-- **Forward closed chord length** `closedChordLength K (x, σ)` of `K ⊆ EuclideanSpace ℝ (Fin n)`:
supremum of `t ≥ 0` such that `{x + s • σ | s ∈ [0, t]} ⊆ K` (defaulting to `0` when `x ∉ K` or
`σ = 0`). -/
def closedChordLength (K : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ Set.Icc (0 : ℝ) t ⊆ {s | u.1 + s • u.2 ∈ K}}

/-- Definitional unfolding of `closedChordLength`. -/
theorem closedChordLength_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    closedChordLength K u = sSup {t : ℝ | 0 ≤ t ∧ Set.Icc (0 : ℝ) t ⊆ {s | u.1 + s • u.2 ∈ K}} := by
  rw [closedChordLength]

/-- `closedChordLength K u` is always nonnegative. -/
theorem closedChordLength_nonneg (K : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : 0 ≤ closedChordLength K u := by
  rw [closedChordLength_def]
  exact Real.sSup_nonneg fun _ ht ↦ ht.1

/-- Outside `K`, `closedChordLength K (x, σ) = 0`. -/
@[simp]
theorem closedChordLength_of_notMem {K : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (σ : EuclideanSpace ℝ (Fin n)) :
    closedChordLength K (x, σ) = 0 := by
  rw [closedChordLength_def]
  have hempty : {t : ℝ | 0 ≤ t ∧ Set.Icc (0 : ℝ) t ⊆ {s | x + s • σ ∈ K}} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun ht0 hsub ↦ hx (by simpa using hsub (left_mem_Icc.mpr ht0))
  rw [hempty, Real.sSup_empty]

/-- Negative/base witness: the empty set has zero closed chord length everywhere. -/
@[simp, grind =]
theorem closedChordLength_empty (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    closedChordLength (∅ : Set (EuclideanSpace ℝ (Fin n))) u = 0 := by
  rw [← Prod.eta u]
  exact closedChordLength_of_notMem (notMem_empty u.1) u.2

/-- Along the zero direction `σ = 0`, `closedChordLength K (x, 0) = 0`. -/
@[simp, grind =]
theorem closedChordLength_of_zero_dir (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : closedChordLength K (x, 0) = 0 := by
  by_cases hx : x ∈ K
  · rw [closedChordLength_def]
    refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
    have hmem : max M 0 + 1 ∈ {t : ℝ | 0 ≤ t ∧
        Set.Icc (0 : ℝ) t ⊆ {s : ℝ | x + s • (0 : EuclideanSpace ℝ (Fin n)) ∈ K}} :=
      ⟨by positivity, fun _ _ ↦ by simpa using hx⟩
    linarith [hM hmem, le_max_left M 0]
  · exact closedChordLength_of_notMem hx 0

private lemma bddAbove_closedChordSet {K : Set (EuclideanSpace ℝ (Fin n))} (hK_bdd : IsBounded K)
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hu2 : u.2 ≠ 0) :
    BddAbove {t : ℝ | 0 ≤ t ∧ Set.Icc (0 : ℝ) t ⊆ {s | u.1 + s • u.2 ∈ K}} := by
  obtain ⟨R, hR⟩ := hK_bdd.subset_ball u.1
  have hnorm_pos : 0 < ‖u.2‖ := norm_pos_iff.mpr hu2
  refine ⟨max 0 ((|R| + 1) / ‖u.2‖), fun t ht ↦ ?_⟩
  by_contra! hgt
  have ht_pos : 0 < t := (le_max_left 0 _).trans_lt hgt
  have hdist : ‖t • u.2‖ < R := by
    simpa [dist_eq_norm] using hR (ht.2 (right_mem_Icc.mpr ht_pos.le))
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hdist
  have hmul := (div_lt_iff₀ hnorm_pos).mp ((le_max_right 0 _).trans_lt hgt)
  linarith [le_abs_self R]

private lemma zero_mem_closedChordSet {K : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hu1 : u.1 ∈ K) :
    (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ Set.Icc (0 : ℝ) t ⊆ {r | u.1 + r • u.2 ∈ K}} :=
  ⟨le_rfl, fun r hr ↦ by
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    change u.1 + r • u.2 ∈ K
    simpa [hr0] using hu1⟩

/-- When `K` is closed and bounded and `u.1 ∈ K`, `u.1 + s • u.2 ∈ K` for all
`s ∈ [0, closedChordLength K u]`. -/
theorem mem_of_le_closedChordLength {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_bdd : IsBounded K)
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hu1 : u.1 ∈ K)
    {s : ℝ} (hs0 : 0 ≤ s) (hsL : s ≤ closedChordLength K u) : u.1 + s • u.2 ∈ K := by
  have h0_mem := zero_mem_closedChordSet hu1
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simpa using hu1
  · have hu2 : u.2 ≠ 0 := fun h0 ↦ by
      rw [← Prod.eta u, h0, closedChordLength_of_zero_dir] at hsL
      linarith
    rcases lt_or_eq_of_le hsL with hslt | hseq
    · rw [closedChordLength_def] at hslt
      obtain ⟨t, ht_mem, hst⟩ :=
        (lt_csSup_iff (bddAbove_closedChordSet hK_bdd hu2) ⟨0, h0_mem⟩).mp hslt
      exact ht_mem.2 ⟨hs_pos.le, hst.le⟩
    · have hcont : Continuous (fun r : ℝ ↦ u.1 + r • u.2) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hlim : Tendsto (fun k : ℕ ↦ u.1 + (s * (1 - 1 / ((k : ℝ) + 2))) • u.2)
          atTop (𝓝 (u.1 + s • u.2)) := by
        have htend : Tendsto (fun k : ℕ ↦ s * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 s) := by
          have hd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_const_nhds.div_atTop hd
          simpa using
            (tendsto_const_nhds (x := s)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
        exact hcont.continuousAt.tendsto.comp htend
      refine hK_closed.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hnn : 0 ≤ s * (1 - 1 / ((k : ℝ) + 2)) :=
        mul_nonneg hs_pos.le (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hk2.le))
      have hslt' : s * (1 - 1 / ((k : ℝ) + 2)) < closedChordLength K u := by
        rw [← hseq]
        exact mul_lt_of_lt_one_right hs_pos (sub_lt_self 1 (by positivity))
      rw [closedChordLength_def] at hslt'
      obtain ⟨t, ht_mem, hst⟩ :=
        (lt_csSup_iff (bddAbove_closedChordSet hK_bdd hu2) ⟨0, h0_mem⟩).mp hslt'
      exact ht_mem.2 ⟨hnn, hst.le⟩

/-- Upper bound criterion for `closedChordLength K u`: if `u.1 + t • u.2 ∉ K` for `t ≥ 0`, then
`closedChordLength K u ≤ t`. -/
theorem closedChordLength_le_of_notMem {K : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (ht0 : 0 ≤ t) (hnot : u.1 + t • u.2 ∉ K) :
    closedChordLength K u ≤ t := by
  by_cases hu1 : u.1 ∈ K
  · rw [closedChordLength_def]
    refine csSup_le ⟨0, zero_mem_closedChordSet hu1⟩ fun r hr ↦ ?_
    by_contra! htr
    exact hnot (hr.2 ⟨ht0, htr.le⟩)
  · rw [← Prod.eta u, closedChordLength_of_notMem hu1]
    exact ht0

/-- For unit direction `‖u.2‖ = 1` on a closed bounded set `K`, `closedChordLength K u ≤ diam K`. -/
theorem closedChordLength_le_diam {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_bdd : IsBounded K)
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hu2 : ‖u.2‖ = 1) :
    closedChordLength K u ≤ Metric.diam K := by
  by_cases hu1 : u.1 ∈ K
  · have hmem := mem_of_le_closedChordLength hK_closed hK_bdd hu1
      (closedChordLength_nonneg K u) le_rfl
    have hd := Metric.dist_le_diam_of_mem hK_bdd hu1 hmem
    rwa [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu2, mul_one,
      Real.norm_of_nonneg (closedChordLength_nonneg K u)] at hd
  · rw [← Prod.eta u, closedChordLength_of_notMem hu1]
    exact Metric.diam_nonneg

/-- `chordLength Ω u ≤ closedChordLength (closure Ω) u` for every bounded `Ω` and every `u`. -/
theorem chordLength_le_closedChordLength_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : IsBounded Ω) (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chordLength Ω u ≤ closedChordLength (closure Ω) u := by
  by_cases hpos : 0 < chordLength Ω u
  · have hu2 : u.2 ≠ 0 := fun h0 ↦ by
      rw [← Prod.eta u, h0, chordLength_of_zero_dir] at hpos
      linarith
    have hcont : Continuous (fun s : ℝ ↦ u.1 + s • u.2) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hIcc : Set.Icc (0 : ℝ) (chordLength Ω u) ⊆ {s | u.1 + s • u.2 ∈ closure Ω} := by
      rw [← closure_Ioo (ne_of_lt hpos)]
      exact closure_minimal
        (fun s hs ↦ subset_closure (mem_domain_of_lt_chordLength hΩ_bdd hs.1 hs.2))
        (isClosed_closure.preimage hcont)
    rw [closedChordLength_def]
    exact le_csSup (bddAbove_closedChordSet hΩ_bdd.closure hu2) ⟨hpos.le, hIcc⟩
  · linarith [chordLength_nonneg Ω u, closedChordLength_nonneg (closure Ω) u]

/-- **Shift identity along a closed chord**: when `K` is closed and bounded, `x ∈ K`, `σ ≠ 0`, and
`t ∈ [0, closedChordLength K (x, σ)]`,
`closedChordLength K (x + t • σ, σ) = closedChordLength K (x, σ) - t`. -/
theorem closedChordLength_shift {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_bdd : IsBounded K)
    {x σ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) (hσ : σ ≠ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ closedChordLength K (x, σ)) :
    closedChordLength K (x + t • σ, σ) = closedChordLength K (x, σ) - t := by
  have hxt : (x + t • σ, σ).1 ∈ K :=
    mem_of_le_closedChordLength hK_closed hK_bdd (u := (x, σ)) hx ht0 htL
  refine le_antisymm ?_ ?_
  · rw [closedChordLength_def]
    refine csSup_le ⟨0, zero_mem_closedChordSet hxt⟩ fun r hr ↦ ?_
    have hmem_tr : t + r ≤ closedChordLength K (x, σ) := by
      rw [closedChordLength_def]
      refine le_csSup (bddAbove_closedChordSet hK_bdd hσ) ⟨by linarith [hr.1], fun s hs ↦ ?_⟩
      rcases le_or_gt s t with hst | hts
      · exact mem_of_le_closedChordLength hK_closed hK_bdd (u := (x, σ)) hx hs.1 (hst.trans htL)
      · have hsr : s - t ∈ Set.Icc (0 : ℝ) r := ⟨by linarith, by linarith [hs.2]⟩
        have hm : (x + t • σ) + (s - t) • σ ∈ K := hr.2 hsr
        change x + s • σ ∈ K
        rwa [add_assoc, ← add_smul, add_sub_cancel] at hm
    linarith
  · have hsub : Set.Icc (0 : ℝ) (closedChordLength K (x, σ) - t) ⊆
        {s | (x + t • σ) + s • σ ∈ K} := fun s hs ↦ by
      have hts : t + s ≤ closedChordLength K (x, σ) := by linarith [hs.2]
      change (x + t • σ) + s • σ ∈ K
      rw [add_assoc, ← add_smul]
      exact mem_of_le_closedChordLength hK_closed hK_bdd (u := (x, σ)) hx (by linarith [hs.1]) hts
    nth_rw 1 [closedChordLength_def]
    exact le_csSup (bddAbove_closedChordSet hK_bdd hσ) ⟨sub_nonneg.mpr htL, hsub⟩

/-- On `{u | u.2 ≠ 0}`, `closedChordLength K` is upper semicontinuous for every closed bounded
`K`. -/
theorem upperSemicontinuousOn_closedChordLength {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_bdd : IsBounded K) :
    UpperSemicontinuousOn (closedChordLength K) {u | u.2 ≠ 0} := by
  intro u hu2 c hc
  have hc'_gt : closedChordLength K u < (closedChordLength K u + c) / 2 := by linarith
  have hc'_lt : (closedChordLength K u + c) / 2 < c := by linarith
  have hc'_nn : 0 ≤ (closedChordLength K u + c) / 2 :=
    (closedChordLength_nonneg K u).trans hc'_gt.le
  have hnot_sub : ¬ Set.Icc (0 : ℝ) ((closedChordLength K u + c) / 2) ⊆
      {s | u.1 + s • u.2 ∈ K} := fun hsub ↦ by
    have hle : (closedChordLength K u + c) / 2 ≤ closedChordLength K u := by
      rw [closedChordLength_def]
      exact le_csSup (bddAbove_closedChordSet hK_bdd hu2) ⟨hc'_nn, hsub⟩
    linarith
  obtain ⟨s₀, hs₀_Icc, hs₀_not⟩ := Set.not_subset.mp hnot_sub
  have hcont : Continuous
      (fun u' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ u'.1 + s₀ • u'.2) :=
    continuous_fst.add ((continuous_const : Continuous fun _ ↦ s₀).smul continuous_snd)
  have hopen : IsOpen ({u' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | u'.2 ≠ 0} ∩
      (fun u' ↦ u'.1 + s₀ • u'.2) ⁻¹' Kᶜ) :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl.inter
      (hK_closed.isOpen_compl.preimage hcont)
  refine nhdsWithin_le_nhds (Filter.Eventually.mono (hopen.mem_nhds ⟨hu2, hs₀_not⟩) ?_)
  rintro u' ⟨_, hu'not⟩
  exact (closedChordLength_le_of_notMem hs₀_Icc.1 hu'not).trans_lt
    (hs₀_Icc.2.trans_lt hc'_lt)

/-- **Unconditional Borel measurability of `closedChordLength K`** for every closed bounded set
`K ⊆ EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_closedChordLength {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_bdd : IsBounded K) : Measurable (closedChordLength K) := by
  refine measurable_of_Iio fun c ↦ ?_
  have husc := upperSemicontinuousOn_closedChordLength hK_closed hK_bdd
  have hopen_nz : IsOpen {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      u.2 ≠ 0 ∧ closedChordLength K u < c} := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨hu2, huc⟩
    have hev := eventually_nhdsWithin_iff.mp (husc u hu2 c huc)
    exact (hev.and ((isClosed_eq continuous_snd continuous_const).isOpen_compl.mem_nhds hu2)).mono
      fun u' ⟨h1, h2⟩ ↦ ⟨h2, h1 h2⟩
  rcases lt_or_ge 0 c with hc_pos | hc_np
  · have heq : closedChordLength K ⁻¹' Set.Iio c =
        {u | u.2 ≠ 0 ∧ closedChordLength K u < c} ∪ {u | u.2 = 0} := by
      ext ⟨x, σ⟩
      simp only [mem_preimage, mem_Iio, mem_union, mem_ofPred_eq]
      by_cases hσ : σ = 0 <;> simp [hσ, closedChordLength_of_zero_dir, hc_pos]
    rw [heq]
    exact hopen_nz.measurableSet.union (isClosed_eq continuous_snd continuous_const).measurableSet
  · have heq : closedChordLength K ⁻¹' Set.Iio c = {u | u.2 ≠ 0 ∧ closedChordLength K u < c} := by
      ext ⟨x, σ⟩
      simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨fun h0 ↦ ?_, h⟩, And.right⟩
      rw [h0, closedChordLength_of_zero_dir] at h
      linarith
    rw [heq]
    exact hopen_nz.measurableSet

end ClosedChordLength

/-! ### Closed-vs-Open Chord Almost-Everywhere Equality and `(α + 1)` Power-Chord Moments -/

section PowerChordMoments

variable {n : ℕ}

private lemma inner_gradient_nonneg_of_ray_nonneg' {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ) {x σ : EuclideanSpace ℝ (Fin n)} (hx0 : ρ x = 0)
    {δ : ℝ} (hδ : 0 < δ) (hnn : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ (x + s • σ)) :
    0 ≤ ⟪σ, gradient ρ x⟫_ℝ := by
  have hf : HasFDerivAt ρ (fderiv ℝ ρ x) (x + (0 : ℝ) • σ) := by
    rw [zero_smul, add_zero]
    exact (hρ_cd.differentiable (by simp) x).hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ x + s • σ) σ (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const σ).const_add x
  have hfd : fderiv ℝ ρ x σ = ⟪σ, gradient ρ x⟫_ℝ := by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L σ)
      (hasGradientAt_iff_hasFDerivAt.mp (hρ_cd.differentiable (by simp) x).hasGradientAt).fderiv
  have hderiv : HasDerivAt (fun s : ℝ ↦ ρ (x + s • σ)) ⟪σ, gradient ρ x⟫_ℝ 0 :=
    hfd ▸ hf.comp_hasDerivAt (0 : ℝ) hlin
  refine ge_of_tendsto hderiv.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  change 0 ≤ s⁻¹ • (ρ (x + (0 + s) • σ) - ρ (x + (0 : ℝ) • σ))
  simp only [zero_add, zero_smul, add_zero, hx0, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hs.1.le) (hnn s hs)

/-- **Almost-everywhere agreement of closed and open chord lengths on `Ω × S^{n-1}`**: for any
smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), `closedChordLength (closure Ω) p = chordLength Ω p` for
`((volume.restrict Ω).prod (unitSphereMeasure n))`-almost every `p`. -/
theorem ae_closedChordLength_closure_eq_chordLength (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    ∀ᵐ p ∂((volume.restrict Ω).prod (unitSphereMeasure n)),
      closedChordLength (closure Ω) p = chordLength Ω p := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, -, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
  have hρ_cl_nn : ∀ w ∈ closure Ω, 0 ≤ ρ w := fun w hw ↦
    closure_minimal (fun y hy ↦ (hρ_pos y hy).le)
      (isClosed_le continuous_const hρ_cd.continuous) hw
  let D := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    closedChordLength (closure Ω) p ≠ chordLength Ω p}
  have hm_D : MeasurableSet D :=
    (measurableSet_eq_fun (measurable_closedChordLength isClosed_closure hΩ.isBounded.closure)
      (measurable_chordLength hΩ.isOpen hΩ.isBounded)).compl
  let indD : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := D.indicator 1
  have hm_indD : Measurable indD := measurable_const.indicator hm_D
  rw [eventually_iff_exists_mem]
  refine ⟨Dᶜ, ?_, fun _ hp ↦ not_not.mp hp⟩
  rw [mem_ae_iff, compl_compl, ← lintegral_indicator_one hm_D]
  change ∫⁻ p, indD p ∂((volume.restrict Ω).prod (unitSphereMeasure n)) = 0
  rw [lintegral_prod_symm indD hm_indD.aemeasurable]
  have hm_slice : Measurable (fun σ : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ z in Ω, indD (z, σ) ∂volume) := hm_indD.lintegral_prod_left'
  refine (lintegral_eq_zero_iff hm_slice).mpr ?_
  filter_upwards [ae_unitSphereMeasure_norm_eq_one n] with σ hσ
  dsimp only [Pi.zero_apply]
  have hσ_ne : σ ≠ 0 := by intro h0; rw [h0, norm_zero] at hσ; norm_num at hσ
  have hsub : (fun z ↦ (z, σ)) ⁻¹' D ∩ Ω ⊆
      {w : EuclideanSpace ℝ (Fin n) |
        ∃ x ∈ frontier Ω, ∃ s : ℝ, ⟪σ, inwardUnitNormal Ω x⟫_ℝ = 0 ∧ w = x + s • σ} := by
    rintro z ⟨hzD, hzΩ⟩
    have hlt : chordLength Ω (z, σ) < closedChordLength (closure Ω) (z, σ) :=
      lt_of_le_of_ne (chordLength_le_closedChordLength_closure hΩ.isBounded (z, σ)) (Ne.symm hzD)
    let L := chordLength Ω (z, σ)
    have hL_pos : 0 < L := chordLength_pos_of_mem_open hΩ.isOpen hΩ.isBounded hzΩ hσ_ne
    let x := z + L • σ
    have hx_fr : x ∈ frontier Ω :=
      exit_mem_frontier_of_chordLength_pos hΩ.isOpen hΩ.isBounded hL_pos
    have hge0 : 0 ≤ ⟪σ, inwardUnitNormal Ω x⟫_ℝ := by
      rw [inwardUnitNormal_eq_gradient_of_definingFunction hn hΩ hρ_grad hx_fr]
      refine inner_gradient_nonneg_of_ray_nonneg' hρ_cd (hρ_zero x hx_fr) (sub_pos.mpr hlt)
        fun s hs ↦ hρ_cl_nn _ ?_
      rw [show x + s • σ = z + (L + s) • σ by simp [x, add_smul]; abel]
      exact mem_of_le_closedChordLength isClosed_closure hΩ.isBounded.closure
        (u := (z, σ)) (subset_closure hzΩ) (by linarith [hs.1]) (by linarith [hs.2])
    have hle0 : ⟪σ, inwardUnitNormal Ω x⟫_ℝ ≤ 0 := by
      have hge_neg : 0 ≤ ⟪-σ, inwardUnitNormal Ω x⟫_ℝ := by
        rw [inwardUnitNormal_eq_gradient_of_definingFunction hn hΩ hρ_grad hx_fr]
        refine inner_gradient_nonneg_of_ray_nonneg' hρ_cd (hρ_zero x hx_fr) hL_pos
          fun s hs ↦ (hρ_pos _ ?_).le
        rw [show x + s • (-σ) = z + (L - s) • σ by simp [x, sub_smul, smul_neg]; abel]
        exact mem_domain_of_lt_chordLength hΩ.isBounded (sub_pos.mpr hs.2) (by linarith [hs.1])
      rw [inner_neg_left] at hge_neg
      linarith
    exact ⟨x, hx_fr, -L, le_antisymm hle0 hge0, by simp [x]⟩
  have hm_pre : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin n) ↦ (z, σ)) ⁻¹' D) :=
    hm_D.preimage (measurable_id.prodMk measurable_const)
  have hind_pre : ∀ z, indD (z, σ) = ((fun z ↦ (z, σ)) ⁻¹' D).indicator 1 z := fun _ ↦ rfl
  simp_rw [hind_pre]
  rw [lintegral_indicator_one hm_pre, Measure.restrict_apply hm_pre]
  exact measure_mono_null hsub (volume_grazingTube_eq_zero hn hΩ σ)

/-- **Almost-everywhere agreement of closed and open chord lengths on `inwardBundleMeasure Ω`**:
for any smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`),
`closedChordLength (closure Ω) u = chordLength Ω u` for `(inwardBundleMeasure Ω)`-a.e. `u`. -/
theorem ae_inwardBundleMeasure_closedChordLength_eq_chordLength (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    ∀ᵐ u ∂(inwardBundleMeasure Ω), closedChordLength (closure Ω) u = chordLength Ω u := by
  let D := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    closedChordLength (closure Ω) p ≠ chordLength Ω p}
  have hm_D : MeasurableSet D :=
    (measurableSet_eq_fun (measurable_closedChordLength isClosed_closure hΩ.isBounded.closure)
      (measurable_chordLength hΩ.isOpen hΩ.isBounded)).compl
  have hD_null : ((volume.restrict Ω).prod (unitSphereMeasure n)) D = 0 := by
    rw [← compl_compl D, ← mem_ae_iff]
    exact (ae_closedChordLength_closure_eq_chordLength hn hΩ).mono fun _ h ↦ not_not.mpr h
  let indD : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := D.indicator 1
  have hm_indD : Measurable indD := measurable_const.indicator hm_D
  have hlint := santalo_lintegral_of_measurable hn hΩ hm_indD
  have hlhs0 : ∫⁻ z in Ω, ∫⁻ σ, indD (z, σ) ∂(unitSphereMeasure n) ∂volume = 0 := by
    rw [← lintegral_prod indD hm_indD.aemeasurable]
    exact (lintegral_indicator_one hm_D).trans hD_null
  rw [hlhs0] at hlint
  have hm_rhs : Measurable (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ t in Set.Ioo 0 (chordLength Ω u), indD (u.1 + t • u.2, u.2) ∂volume) := by
    have hm_dom : MeasurableSet
        {p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ |
          p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((measurable_chordLength hΩ.isOpen hΩ.isBounded).comp measurable_fst))
    have hm_joint : Measurable
        (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          (Set.Ioo 0 (chordLength Ω p.1)).indicator
            (fun t ↦ indD (p.1.1 + t • p.1.2, p.1.2)) p.2) := by
      have heq : (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          (Set.Ioo 0 (chordLength Ω p.1)).indicator
            (fun t ↦ indD (p.1.1 + t • p.1.2, p.1.2)) p.2) =
          {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)}.indicator
            (fun p ↦ indD (p.1.1 + p.2 • p.1.2, p.1.2)) := by
        ext ⟨u, t⟩
        by_cases ht : t ∈ Set.Ioo 0 (chordLength Ω u)
        · rw [indicator_of_mem ht, indicator_of_mem (by exact ht)]
        · rw [indicator_of_notMem ht, indicator_of_notMem (by exact ht)]
      rw [heq]
      exact (hm_indD.comp ((continuous_fst.fst.add
        (continuous_snd.smul continuous_fst.snd)).prodMk continuous_fst.snd).measurable).indicator
          hm_dom
    rw [show (fun u ↦ ∫⁻ t in Set.Ioo 0 (chordLength Ω u), indD (u.1 + t • u.2, u.2) ∂volume) =
        fun u ↦ ∫⁻ t, (Set.Ioo 0 (chordLength Ω u)).indicator
          (fun t ↦ indD (u.1 + t • u.2, u.2)) t ∂volume from
      funext fun _ ↦ (lintegral_indicator measurableSet_Ioo _).symm]
    exact hm_joint.lintegral_prod_right'
  filter_upwards [ae_inwardBundleMeasure_mem hn hΩ,
    (lintegral_eq_zero_iff hm_rhs).mp hlint.symm] with u hu h0
  by_contra hne
  have hu_pos : 0 < chordLength Ω u := chordLength_pos_of_inwardSphereBundle hn hΩ hu
  rw [mem_inwardSphereBundle_iff] at hu
  have hu2_ne : u.2 ≠ 0 := by
    intro hz
    have hnorm : ‖u.2‖ = 1 := by simpa using hu.2.1
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  have hind_one : ∀ t ∈ Set.Ioo 0 (chordLength Ω u), indD (u.1 + t • u.2, u.2) = 1 := fun t ht ↦ by
    have hmemD : (u.1 + t • u.2, u.2) ∈ D := by
      change closedChordLength (closure Ω) (u.1 + t • u.2, u.2) ≠
        chordLength Ω (u.1 + t • u.2, u.2)
      rw [chordLength_shift hΩ.isOpen hΩ.isBounded ht.1 ht.2,
        closedChordLength_shift isClosed_closure hΩ.isBounded.closure
          (frontier_subset_closure hu.1) hu2_ne ht.1.le
          (ht.2.le.trans (chordLength_le_closedChordLength_closure hΩ.isBounded u))]
      exact fun heq ↦ hne (by linarith)
    simp [indD, hmemD]
  dsimp only [Pi.zero_apply] at h0
  rw [setLIntegral_congr_fun measurableSet_Ioo hind_one, setLIntegral_one,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- **Bochner Santaló formula with `closedChordLength (closure Ω)`**: on any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`), `chordLength Ω` in `santalo_integral` may be replaced verbatim by
`closedChordLength (closure Ω)`. -/
theorem santalo_integral_closedChordLength {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F}
    (hg : Integrable g ((volume.restrict Ω).prod (unitSphereMeasure n))) :
    ∫ z in Ω, ∫ σ, g (z, σ) ∂(unitSphereMeasure n) ∂volume =
      ∫ u, (∫ t in Set.Ioo 0 (closedChordLength (closure Ω) u), g (u.1 + t • u.2, u.2) ∂volume)
        ∂(inwardBundleMeasure Ω) := by
  rw [santalo_integral hn hΩ hg]
  exact integral_congr_ae ((ae_inwardBundleMeasure_closedChordLength_eq_chordLength hn hΩ).mono
    fun u hu ↦ by dsimp only; rw [hu])

private lemma setLIntegral_Ioo_sub_rpow {L α : ℝ} (hL : 0 ≤ L) (hα : -1 < α) :
    ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal ((L - t) ^ α) ∂volume =
      ENNReal.ofReal (L ^ (α + 1) / (α + 1)) := by
  have himg : (fun t : ℝ ↦ L - t) '' Set.Ioo 0 L = Set.Ioo 0 L := by
    ext x
    simp only [mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨t, ht, htx⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hx ↦ ⟨L - x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hsub : ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal ((L - t) ^ α) ∂volume =
      ∫⁻ x in Set.Ioo 0 L, ENNReal.ofReal (x ^ α) ∂volume := by
    have h := (Measure.measurePreserving_sub_left volume L).setLIntegral_comp_emb
      (Homeomorph.subLeft L).isClosedEmbedding.measurableEmbedding
      (fun x : ℝ ↦ ENNReal.ofReal (x ^ α)) (Set.Ioo 0 L)
    simpa [Function.comp_def, himg] using h
  rw [hsub]
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ α) (Set.Ioo 0 L) volume :=
    (intervalIntegral.intervalIntegrable_rpow' hα (a := 0) (b := L)).1.mono_set
      Set.Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ Real.rpow_nonneg hx.1.le α),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]

/-- **`ℝ≥0∞` Santaló `(α + 1)` power-chord moment identity (`chordLength Ω`, `α > -1`)**. -/
theorem santalo_lintegral_rpow_chordLength (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {α : ℝ} (hα : -1 < α) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z in Ω, ∫⁻ σ, w σ * ENNReal.ofReal (chordLength Ω (z, σ) ^ α) ∂(unitSphereMeasure n)
        ∂volume =
      ENNReal.ofReal (α + 1)⁻¹ *
        ∫⁻ u, w u.2 * ENNReal.ofReal (chordLength Ω u ^ (α + 1)) ∂(inwardBundleMeasure Ω) := by
  have hm_F : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      w p.2 * ENNReal.ofReal (chordLength Ω p ^ α)) :=
    (hw.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp ((measurable_chordLength hΩ.isOpen hΩ.isBounded).pow_const α))
  have hm_G : Measurable (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      w u.2 * ENNReal.ofReal (chordLength Ω u ^ (α + 1))) :=
    (hw.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
      ((measurable_chordLength hΩ.isOpen hΩ.isBounded).pow_const (α + 1)))
  rw [santalo_lintegral_of_measurable hn hΩ hm_F,
    ← lintegral_const_mul (ENNReal.ofReal (α + 1)⁻¹) hm_G]
  refine lintegral_congr fun u ↦ ?_
  have hshift : ∀ t ∈ Set.Ioo 0 (chordLength Ω u),
      w u.2 * ENNReal.ofReal (chordLength Ω (u.1 + t • u.2, u.2) ^ α) =
        w u.2 * ENNReal.ofReal ((chordLength Ω u - t) ^ α) := fun t ht ↦ by
    rw [chordLength_shift hΩ.isOpen hΩ.isBounded ht.1 ht.2]
  have hm_sub : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((chordLength Ω u - x) ^ α)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const α)
  dsimp only
  rw [setLIntegral_congr_fun measurableSet_Ioo hshift,
    lintegral_const_mul (w u.2) hm_sub,
    setLIntegral_Ioo_sub_rpow (chordLength_nonneg Ω u) hα, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
  ring

/-- **`ℝ≥0∞` Santaló `(α + 1)` power-chord moment identity (`closedChordLength (closure Ω)`)**. -/
theorem santalo_lintegral_rpow_closedChordLength (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {α : ℝ} (hα : -1 < α) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z in Ω, ∫⁻ σ, w σ * ENNReal.ofReal (closedChordLength (closure Ω) (z, σ) ^ α)
        ∂(unitSphereMeasure n) ∂volume =
      ENNReal.ofReal (α + 1)⁻¹ *
        ∫⁻ u, w u.2 * ENNReal.ofReal (closedChordLength (closure Ω) u ^ (α + 1))
          ∂(inwardBundleMeasure Ω) := by
  let f_cl : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p ↦ w p.2 * ENNReal.ofReal (closedChordLength (closure Ω) p ^ α)
  let f_op : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p ↦ w p.2 * ENNReal.ofReal (chordLength Ω p ^ α)
  have hm_cl : Measurable f_cl := (hw.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
    ((measurable_closedChordLength isClosed_closure hΩ.isBounded.closure).pow_const α))
  have hm_op : Measurable f_op := (hw.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
    ((measurable_chordLength hΩ.isOpen hΩ.isBounded).pow_const α))
  have hlhs : ∫⁻ z in Ω, ∫⁻ σ, f_cl (z, σ) ∂(unitSphereMeasure n) ∂volume =
      ∫⁻ z in Ω, ∫⁻ σ, f_op (z, σ) ∂(unitSphereMeasure n) ∂volume := by
    rw [← lintegral_prod f_cl hm_cl.aemeasurable, ← lintegral_prod f_op hm_op.aemeasurable]
    exact lintegral_congr_ae ((ae_closedChordLength_closure_eq_chordLength hn hΩ).mono
      fun p hp ↦ by dsimp only [f_cl, f_op]; rw [hp])
  change ∫⁻ z in Ω, ∫⁻ σ, f_cl (z, σ) ∂(unitSphereMeasure n) ∂volume = _
  rw [hlhs]
  dsimp only [f_op]
  rw [santalo_lintegral_rpow_chordLength hn hΩ hα hw]
  congr 1
  exact lintegral_congr_ae ((ae_inwardBundleMeasure_closedChordLength_eq_chordLength hn hΩ).mono
    fun u hu ↦ by dsimp only; rw [hu])

/-- **Bochner Santaló `(α + 1)` power-chord moment identity (`chordLength Ω`, `α > -1`)**:
for any smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) and `α > -1`:
1. `(z, σ) ↦ chordLength Ω (z, σ) ^ α` is unconditionally integrable on
   `(volume.restrict Ω).prod (unitSphereMeasure n)`;
2. `u ↦ chordLength Ω u ^ (α + 1)` is integrable on `inwardBundleMeasure Ω`;
3. `∫ z in Ω, ∫ σ, chordLength Ω (z, σ) ^ α = (α + 1)⁻¹ * ∫ u, chordLength Ω u ^ (α + 1)`. -/
theorem santalo_integral_rpow_chordLength (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {α : ℝ} (hα : -1 < α) :
    Integrable (fun p ↦ chordLength Ω p ^ α) ((volume.restrict Ω).prod (unitSphereMeasure n)) ∧
      Integrable (fun u ↦ chordLength Ω u ^ (α + 1)) (inwardBundleMeasure Ω) ∧
      ∫ z in Ω, ∫ σ, chordLength Ω (z, σ) ^ α ∂(unitSphereMeasure n) ∂volume =
        (α + 1)⁻¹ * ∫ u, chordLength Ω u ^ (α + 1) ∂(inwardBundleMeasure Ω) := by
  have : IsFiniteMeasure (inwardBundleMeasure Ω) := isFiniteMeasure_inwardBundleMeasure hn hΩ
  have hm_op := measurable_chordLength hΩ.isOpen hΩ.isBounded
  have hint_rhs : Integrable (fun u ↦ chordLength Ω u ^ (α + 1)) (inwardBundleMeasure Ω) := by
    refine Integrable.of_mem_Icc 0 (Metric.diam (closure Ω) ^ (α + 1))
      (hm_op.pow_const (α + 1)).aemeasurable ?_
    filter_upwards [ae_inwardBundleMeasure_mem hn hΩ] with u hu
    rw [mem_inwardSphereBundle_iff] at hu
    have hu2 : ‖u.2‖ = 1 := by simpa using hu.2.1
    exact ⟨Real.rpow_nonneg (chordLength_nonneg Ω u) _,
      Real.rpow_le_rpow (chordLength_nonneg Ω u)
        (chordLength_le_diam_closure hΩ.isOpen hΩ.isBounded (frontier_subset_closure hu.1) hu2)
        (by linarith)⟩
  have hlint := santalo_lintegral_rpow_chordLength hn hΩ hα (w := fun _ ↦ 1) measurable_const
  simp only [one_mul] at hlint
  have hrhs_lt_top : ∫⁻ u, ENNReal.ofReal (chordLength Ω u ^ (α + 1))
      ∂(inwardBundleMeasure Ω) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs
      (Eventually.of_forall fun u ↦ Real.rpow_nonneg (chordLength_nonneg Ω u) _)]
    exact ENNReal.ofReal_lt_top
  let F_enn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (chordLength Ω p ^ α)
  have hm_F_enn : Measurable F_enn := ENNReal.measurable_ofReal.comp (hm_op.pow_const α)
  have hint_lhs : Integrable (fun p ↦ chordLength Ω p ^ α)
      ((volume.restrict Ω).prod (unitSphereMeasure n)) := by
    refine ⟨(hm_op.pow_const α).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun p ↦ Real.rpow_nonneg (chordLength_nonneg Ω p) _),
      show (∫⁻ p, ENNReal.ofReal (chordLength Ω p ^ α)
        ∂((volume.restrict Ω).prod (unitSphereMeasure n))) =
        ∫⁻ z in Ω, ∫⁻ σ, F_enn (z, σ) ∂(unitSphereMeasure n) ∂volume from
        lintegral_prod F_enn hm_F_enn.aemeasurable]
    dsimp only [F_enn]
    rw [hlint]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrhs_lt_top
  refine ⟨hint_lhs, hint_rhs, ?_⟩
  rw [← integral_prod _ hint_lhs,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun p ↦ Real.rpow_nonneg (chordLength_nonneg Ω p) _)
      hint_lhs.aestronglyMeasurable,
    show (∫⁻ p, ENNReal.ofReal (chordLength Ω p ^ α)
      ∂((volume.restrict Ω).prod (unitSphereMeasure n))) =
      ∫⁻ z in Ω, ∫⁻ σ, F_enn (z, σ) ∂(unitSphereMeasure n) ∂volume from
      lintegral_prod F_enn hm_F_enn.aemeasurable]
  dsimp only [F_enn]
  rw [hlint, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith)),
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun u ↦ Real.rpow_nonneg (chordLength_nonneg Ω u) _)
      hint_rhs.aestronglyMeasurable]

/-- **Bochner Santaló `(α + 1)` power-chord moment identity (`closedChordLength (closure Ω)`)**. -/
theorem santalo_integral_rpow_closedChordLength (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {α : ℝ} (hα : -1 < α) :
    Integrable (fun p ↦ closedChordLength (closure Ω) p ^ α)
        ((volume.restrict Ω).prod (unitSphereMeasure n)) ∧
      Integrable (fun u ↦ closedChordLength (closure Ω) u ^ (α + 1)) (inwardBundleMeasure Ω) ∧
      ∫ z in Ω, ∫ σ, closedChordLength (closure Ω) (z, σ) ^ α ∂(unitSphereMeasure n) ∂volume =
        (α + 1)⁻¹ *
          ∫ u, closedChordLength (closure Ω) u ^ (α + 1) ∂(inwardBundleMeasure Ω) := by
  obtain ⟨hint_op, hint_bd, heq_op⟩ := santalo_integral_rpow_chordLength hn hΩ hα
  have hae_prod : (fun p ↦ chordLength Ω p ^ α)
      =ᵐ[(volume.restrict Ω).prod (unitSphereMeasure n)]
      (fun p ↦ closedChordLength (closure Ω) p ^ α) :=
    (ae_closedChordLength_closure_eq_chordLength hn hΩ).mono fun p hp ↦ by dsimp only; rw [hp]
  have hae_bd : (fun u ↦ chordLength Ω u ^ (α + 1)) =ᵐ[inwardBundleMeasure Ω]
      (fun u ↦ closedChordLength (closure Ω) u ^ (α + 1)) :=
    (ae_inwardBundleMeasure_closedChordLength_eq_chordLength hn hΩ).mono fun u hu ↦ by
      dsimp only
      rw [hu]
  have hint_cl := hint_op.congr hae_prod
  refine ⟨hint_cl, hint_bd.congr hae_bd, ?_⟩
  rw [← integral_prod _ hint_cl, ← integral_congr_ae hae_prod, integral_prod _ hint_op, heq_op,
    integral_congr_ae hae_bd]

private lemma sphere_ray_norm_sub_sq {c x σ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : x ∈ Metric.sphere c R) (hσ : ‖σ‖ = 1) (s : ℝ) :
    ‖x + s • σ - c‖ ^ 2 = R ^ 2 + s * (s - 2 * ⟪c - x, σ⟫_ℝ) := by
  have hx_norm : ‖x - c‖ = R := by simpa [dist_eq_norm] using hx
  rw [show x + s • σ - c = (x - c) + s • σ by abel, norm_add_sq_real, hx_norm,
    real_inner_smul_right, norm_smul, hσ, mul_one, Real.norm_eq_abs, sq_abs,
    show ⟪x - c, σ⟫_ℝ = -⟪c - x, σ⟫_ℝ by rw [← neg_sub c x, inner_neg_left]]
  ring

/-- **Explicit open-ball chord witness**: for a boundary point `x ∈ sphere c R` (`0 < R`) and unit
vector `σ ∈ S^{n-1}`, `chordLength (Metric.ball c R) (x, σ) = max 0 (2 * ⟪c - x, σ⟫_ℝ)`. -/
theorem chordLength_ball_sphere {c x σ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ Metric.sphere c R) (hσ : ‖σ‖ = 1) :
    chordLength (Metric.ball c R) (x, σ) = max 0 (2 * ⟪c - x, σ⟫_ℝ) := by
  have hσ_ne : σ ≠ 0 := by intro h0; rw [h0, norm_zero] at hσ; norm_num at hσ
  have hquad : ∀ s : ℝ, x + s • σ ∈ Metric.ball c R ↔ s * (s - 2 * ⟪c - x, σ⟫_ℝ) < 0 := by
    intro s
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_sq := sphere_ray_norm_sub_sq hx hσ s
    exact ⟨fun hlt ↦ by nlinarith [norm_nonneg (x + s • σ - c)], fun hneg ↦ by
      by_contra! hge
      have hsq : R ^ 2 ≤ ‖x + s • σ - c‖ ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_pos hR, abs_of_nonneg (norm_nonneg _)])
      linarith⟩
  rcases le_or_gt (2 * ⟪c - x, σ⟫_ℝ) 0 with hle | hgt
  · rw [max_eq_left hle]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (chordLength_nonneg _ _)
    rw [zero_add]
    exact chordLength_le_of_notMem Metric.isBounded_ball hε fun hmem ↦
      by nlinarith [(hquad ε).mp hmem]
  · rw [max_eq_right hgt.le]
    refine le_antisymm ?_ ?_
    · refine chordLength_le_of_notMem Metric.isBounded_ball hgt fun hmem ↦ ?_
      have hq := (hquad (2 * ⟪c - x, σ⟫_ℝ)).mp hmem
      linarith [sub_self (2 * ⟪c - x, σ⟫_ℝ)]
    · rw [chordLength_def]
      refine le_csSup ?_
        ⟨hgt.le, fun s hs ↦ (hquad s).mpr (mul_neg_of_pos_of_neg hs.1 (sub_neg.mpr hs.2))⟩
      obtain ⟨M, hM⟩ := (Metric.isBounded_ball (x := c) (r := R)).subset_ball x
      refine ⟨max 0 (2 * (|M| + 1)), fun t ht ↦ ?_⟩
      by_contra! hlt_t
      have ht_pos : 0 < t := (le_max_left 0 _).trans_lt hlt_t
      have hdist : ‖(t / 2) • σ‖ < M := by
        simpa [dist_eq_norm] using hM (ht.2 ⟨half_pos ht_pos, half_lt_self ht_pos⟩)
      rw [norm_smul, hσ, mul_one, Real.norm_of_nonneg (half_pos ht_pos).le] at hdist
      linarith [le_max_right 0 (2 * (|M| + 1)), le_abs_self M]

/-- **Explicit closed-ball chord witness**: for `x ∈ sphere c R` (`0 < R`) and unit vector `σ`,
`closedChordLength (Metric.closedBall c R) (x, σ) = max 0 (2 * ⟪c - x, σ⟫_ℝ)`. -/
theorem closedChordLength_closedBall_sphere {c x σ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ Metric.sphere c R) (hσ : ‖σ‖ = 1) :
    closedChordLength (Metric.closedBall c R) (x, σ) = max 0 (2 * ⟪c - x, σ⟫_ℝ) := by
  have hquad : ∀ s : ℝ, x + s • σ ∈ Metric.closedBall c R ↔ s * (s - 2 * ⟪c - x, σ⟫_ℝ) ≤ 0 := by
    intro s
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hnorm_sq := sphere_ray_norm_sub_sq hx hσ s
    exact ⟨fun hle ↦ by
        have hsq : ‖x + s • σ - c‖ ^ 2 ≤ R ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR])
        linarith,
      fun hle ↦ by
        by_contra! hgt
        have hsq : R ^ 2 < ‖x + s • σ - c‖ ^ 2 :=
          sq_lt_sq.mpr (by rwa [abs_of_pos hR, abs_of_nonneg (norm_nonneg _)])
        linarith⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine closedChordLength_le_of_notMem (by positivity) fun hm ↦ ?_
    have hle := (hquad (max 0 (2 * ⟪c - x, σ⟫_ℝ) + ε)).mp hm
    have h1 : 0 < max 0 (2 * ⟪c - x, σ⟫_ℝ) + ε := by positivity
    have h2 : 0 < max 0 (2 * ⟪c - x, σ⟫_ℝ) + ε - 2 * ⟪c - x, σ⟫_ℝ := by
      linarith [le_max_right 0 (2 * ⟪c - x, σ⟫_ℝ)]
    nlinarith
  · rw [← closure_ball c hR.ne', ← chordLength_ball_sphere hR hx hσ]
    exact chordLength_le_closedChordLength_closure Metric.isBounded_ball (x, σ)

end PowerChordMoments

/-! ### Compact Smooth-Boundary Domain (`IsCompactSmoothDomain`) Bridges -/

section CompactSmoothDomain

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Canonical alignment: `inwardUnitNormal (interior Ω)` coincides identically with
`boundaryInwardUnitNormal Ω` on all of `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem inwardUnitNormal_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    inwardUnitNormal (interior Ω) x = boundaryInwardUnitNormal Ω x := by
  rw [inwardUnitNormal_def, boundaryInwardUnitNormal_def]

/-- The boundary `frontier Ω` of any compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) has
`n`-dimensional Lebesgue measure zero. -/
theorem IsCompactSmoothDomain.volume_frontier_eq_zero (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) :
    volume (frontier Ω) = 0 := by
  have hlt : μHE[n - 1] (frontier (interior Ω)) < ⊤ := by
    simpa [surfaceMeasure_def] using surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain_interior
  rw [← hΩ.frontier_interior, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
  exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : n - 1 < n)
    (frontier (interior Ω))).resolve_right hlt.ne

/-- For any compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), `interior Ω` agrees with `Ω` up to
a `volume`-null set. -/
theorem IsCompactSmoothDomain.ae_interior_eq (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) :
    (interior Ω : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] Ω := by
  rw [ae_eq_set]
  refine ⟨by rw [sdiff_eq_empty.mpr interior_subset, measure_empty], ?_⟩
  rw [← hΩ.frontier_eq_diff]
  exact hΩ.volume_frontier_eq_zero hn

/-- Restricting `volume` to `interior Ω` coincides with restricting `volume` to `Ω` for any
compact smooth-boundary domain (`n ≥ 2`). -/
theorem IsCompactSmoothDomain.volume_restrict_interior_eq (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) :
    volume.restrict (interior Ω) = volume.restrict Ω :=
  Measure.restrict_congr_set (hΩ.ae_interior_eq hn)

/-- `volume (interior Ω) = volume Ω` for any compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem IsCompactSmoothDomain.volume_interior_eq (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) :
    volume (interior Ω) = volume Ω :=
  measure_congr (hΩ.ae_interior_eq hn)

/-- `volume.real (interior Ω) = volume.real Ω` for any compact smooth-boundary domain `Ω ⊆ ℝⁿ`
(`n ≥ 2`). -/
theorem IsCompactSmoothDomain.volume_real_interior_eq (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) :
    volume.real (interior Ω) = volume.real Ω := by
  rw [measureReal_def, measureReal_def, hΩ.volume_interior_eq hn]

/-- On `frontier Ω`, `inwardUnitNormal (interior Ω)` coincides with `boundaryInwardUnitNormal Ω`
for any compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem IsCompactSmoothDomain.inwardUnitNormal_interior_eq (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) :
    ∀ x ∈ frontier Ω, inwardUnitNormal (interior Ω) x = boundaryInwardUnitNormal Ω x := fun _ hx ↦
  inwardUnitNormal_eq_of_hasInwardUnitNormalAt hn hΩ.isSmoothBoundedDomain_interior
    (hasInwardUnitNormalAt_boundaryInwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior
      (hΩ.frontier_interior.symm ▸ hx))

/-- On any compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), `closedChordLength Ω` agrees with
`chordLength (interior Ω)` almost everywhere with respect to
`(volume.restrict Ω).prod (unitSphereMeasure n)`. -/
theorem IsCompactSmoothDomain.ae_closedChordLength_eq_chordLength_interior (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) :
    closedChordLength Ω =ᵐ[(volume.restrict Ω).prod (unitSphereMeasure n)]
      chordLength (interior Ω) := by
  rw [← hΩ.volume_restrict_interior_eq hn]
  have hae := ae_closedChordLength_closure_eq_chordLength hn hΩ.isSmoothBoundedDomain_interior
  rwa [hΩ.closure_interior] at hae

/-- On any compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), `closedChordLength Ω` agrees with
`chordLength (interior Ω)` almost everywhere with respect to `inwardBundleMeasure (interior Ω)`. -/
theorem IsCompactSmoothDomain.ae_inwardBundleMeasure_closedChordLength_eq_chordLength_interior
    (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω) :
    closedChordLength Ω =ᵐ[inwardBundleMeasure (interior Ω)]
      chordLength (interior Ω) := by
  have hae := ae_inwardBundleMeasure_closedChordLength_eq_chordLength hn
    hΩ.isSmoothBoundedDomain_interior
  rwa [hΩ.closure_interior] at hae

/-- **Global Santaló kinematic formula on a compact smooth-boundary domain (`chordLength`)**:
integrating `g` over `Ω × S^{n-1}` equals its iterated open-interior chord integral against
`inwardBundleMeasure (interior Ω)`. -/
theorem IsCompactSmoothDomain.santalo_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F}
    (hg : Integrable g ((volume.restrict Ω).prod (unitSphereMeasure n))) :
    ∫ z in Ω, ∫ σ, g (z, σ) ∂(unitSphereMeasure n) ∂volume =
      ∫ u, (∫ t in Set.Ioo 0 (chordLength (interior Ω) u), g (u.1 + t • u.2, u.2) ∂volume)
        ∂inwardBundleMeasure (interior Ω) := by
  rw [← hΩ.volume_restrict_interior_eq hn] at hg ⊢
  exact TauCeti.PDE.santalo_integral hn hΩ.isSmoothBoundedDomain_interior hg

/-- **Global Santaló kinematic formula on a compact smooth-boundary domain (`closedChordLength`)**:
integrating `g` over `Ω × S^{n-1}` equals its iterated `closedChordLength Ω` integral against
`inwardBundleMeasure (interior Ω)`. -/
theorem IsCompactSmoothDomain.santalo_integral_closedChordLength
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F}
    (hg : Integrable g ((volume.restrict Ω).prod (unitSphereMeasure n))) :
    ∫ z in Ω, ∫ σ, g (z, σ) ∂(unitSphereMeasure n) ∂volume =
      ∫ u, (∫ t in Set.Ioo 0 (closedChordLength Ω u), g (u.1 + t • u.2, u.2) ∂volume)
        ∂inwardBundleMeasure (interior Ω) := by
  rw [← hΩ.volume_restrict_interior_eq hn] at hg ⊢
  have h := TauCeti.PDE.santalo_integral_closedChordLength hn hΩ.isSmoothBoundedDomain_interior hg
  rwa [hΩ.closure_interior] at h

/-- **Crofton–Santaló closed-chord volume identity on a compact smooth-boundary domain**:
for any compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`),
`|S^{n-1}| * volume.real Ω = ∫ u, closedChordLength Ω u ∂inwardBundleMeasure (interior Ω)`. -/
theorem IsCompactSmoothDomain.santalo_volume_eq_integral_closedChordLength
    (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω) :
    (unitSphereMeasure n).real Set.univ * volume.real Ω =
      ∫ u, closedChordLength Ω u ∂inwardBundleMeasure (interior Ω) := by
  rw [← hΩ.volume_real_interior_eq hn,
    ← santalo_volume_eq_integral_chordLength hn hΩ.isSmoothBoundedDomain_interior]
  exact integral_congr_ae
    (hΩ.ae_inwardBundleMeasure_closedChordLength_eq_chordLength_interior hn).symm

/-- In dimension `3`, for any compact smooth-boundary domain `Ω ⊆ ℝ³`,
`4 π * volume.real Ω = ∫ u, closedChordLength Ω u ∂inwardBundleMeasure (interior Ω)`. -/
theorem IsCompactSmoothDomain.santalo_volume_eq_integral_closedChordLength_three
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    4 * Real.pi * volume.real Ω =
      ∫ u, closedChordLength Ω u ∂inwardBundleMeasure (interior Ω) := by
  rw [← hΩ.santalo_volume_eq_integral_closedChordLength (by decide),
    unitSphereMeasure_real_three_univ]

/-- **`ℝ≥0∞` Santaló `(α + 1)` power-chord moment identity on a compact smooth-boundary domain**. -/
theorem IsCompactSmoothDomain.santalo_lintegral_rpow_closedChordLength
    (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω) {α : ℝ} (hα : -1 < α)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z in Ω, ∫⁻ σ, w σ * ENNReal.ofReal (closedChordLength Ω (z, σ) ^ α)
        ∂(unitSphereMeasure n) ∂volume =
      ENNReal.ofReal (α + 1)⁻¹ *
        ∫⁻ u, w u.2 * ENNReal.ofReal (closedChordLength Ω u ^ (α + 1))
          ∂inwardBundleMeasure (interior Ω) := by
  rw [← hΩ.volume_restrict_interior_eq hn]
  have h := TauCeti.PDE.santalo_lintegral_rpow_closedChordLength hn
    hΩ.isSmoothBoundedDomain_interior hα hw
  rwa [hΩ.closure_interior] at h

/-- **Bochner Santaló `(α + 1)` power-chord moment identity on a compact smooth-boundary domain**:
for any compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) and `α > -1`,
`closedChordLength Ω ^ α` is integrable on `(volume.restrict Ω).prod (unitSphereMeasure n)`,
`closedChordLength Ω ^ (α + 1)` is integrable on `inwardBundleMeasure (interior Ω)`, and
`∫ z in Ω, ∫ σ, closedChordLength Ω (z, σ) ^ α =
  (α + 1)⁻¹ * ∫ u, closedChordLength Ω u ^ (α + 1) ∂inwardBundleMeasure (interior Ω)`. -/
theorem IsCompactSmoothDomain.santalo_integral_rpow_closedChordLength
    (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω) {α : ℝ} (hα : -1 < α) :
    Integrable (fun p ↦ closedChordLength Ω p ^ α)
        ((volume.restrict Ω).prod (unitSphereMeasure n)) ∧
      Integrable (fun u ↦ closedChordLength Ω u ^ (α + 1))
        (inwardBundleMeasure (interior Ω)) ∧
      ∫ z in Ω, ∫ σ, closedChordLength Ω (z, σ) ^ α ∂(unitSphereMeasure n) ∂volume =
        (α + 1)⁻¹ *
          ∫ u, closedChordLength Ω u ^ (α + 1) ∂inwardBundleMeasure (interior Ω) := by
  have h := TauCeti.PDE.santalo_integral_rpow_closedChordLength hn
    hΩ.isSmoothBoundedDomain_interior hα
  rwa [hΩ.closure_interior, hΩ.volume_restrict_interior_eq hn] at h

end CompactSmoothDomain

end TauCeti.PDE
